module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2403_04686.BlockEncoding
public import Papers.arxiv_2403_04686.SimplicialHodge

import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum State Evolution, Linear System Extraction, and Complement-Graph Analysis

This module formalizes the core quantum algorithm state preparation and linear-system extraction
of `arXiv:2403.04686` (§2.1–2.2, Eqs. (3)–(14)) together with a formal refutation of the prose
complement-graph claim (`main.tex:245–250`):

* `IsZeroEigenResolventPE`: exact zero-eigenvalue-resolving phase-estimation specification for the
  `k`-th combinatorial Hodge Laplacian `Δ_k` of a simplicial complex `K`, together with a
  constructive realization `idealPhaseEstimationUnitary K k` for every `K` and `k`.
* `lgzMixedState` (`ρ_k`), `lgzZeroPhaseProb` (`p_0`), and `lgzZeroPhaseProb_eq_normalized_betti`
  (Eq. `\label{eqn: p0}`, `main.tex:103`): proves `p_0 = β_k(K) / |S_k|` from the Combinatorial
  Hodge Theorem (`SimplicialHodge.lean`).
* `purificationUnitary` (`U_ρ`), `phi2State` (`|φ₂⟩`, Eq. `\label{eqn: 8}`), and `rhoState`
  (`ρ = Tr_B |φ₂⟩⟨φ₂|`, Eq. `\label{eqn: rho}`, `main.tex:122`), proved to be a valid density
  matrix (`isDensityMatrix_rhoState`) with an exact block encoding via Lemma 1
  (`rhoState_has_blockEncoding`).
* `trace_obs_mul_rhoState` (Eqs. `main.tex:151–153`), `betti_linear_system_eq`
  (Eq. `\label{eqn: 14}`, `main.tex:165–181`), and `normalized_betti_linear_system_eq`
  (`main.tex:273–287`).
* Formal disproofs of the complement-graph claim (`main.tex:245–250`):
  - `complement_nonSimplices_ne_complGraph_simplices`: for `k = 2, n = 3` and `G = K_2 ⊔ K_1`,
    non-2-simplices of `G` do not coincide with 2-simplices of `Gᶜ`.
  - `p1_eq_card_compl_of_idealPE`: for `idealPhaseEstimationUnitary K k` (which acts trivially on
    `S_kᶜ` where `ambientHodgeMatrix K k = 0`), `p_1 = C_{k,n} - |S_k|`.
  - `p1_ne_bettiNumber_complement_graph`: even for `k = 1` (where non-edges equal edges of `Gᶜ`),
    on `G = K_2 ⊔ K_1`, `p_1 = 2 ≠ 0 = β_1(Gᶜ)`.
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped Kronecker

/-! ### Decomposition `AllKSubsets n k ≃ KSimplex K k ⊕ NonKSimplex K k` -/

private theorem mem_kSimplices_iff_simplexOfCard {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) (s : Finset (Fin n)) :
    s ∈ kSimplices K k ↔ s ∈ simplexOfCard K (k + 1) := by
  rw [mem_kSimplices, mem_simplexOfCard]
  exact ⟨fun ⟨hc, hm⟩ ↦ ⟨Nat.succ_pos k, hc, hm⟩, fun ⟨_, hc, hm⟩ ↦ ⟨hc, hm⟩⟩

/-- Candidate `k`-subsets on `Fin n` that do not belong to `S_k = kSimplices K k`. -/
abbrev NonKSimplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) : Type :=
  { s : AllKSubsets n k // s.1 ∉ kSimplices K k }

/-- Canonical inclusion of a `k`-simplex of `K` into `AllKSubsets n k`. -/
def kSimplexToAll {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    (s : KSimplex K k) : AllKSubsets n k :=
  ⟨s.1, kSimplices_subset_allKSubsets K k ((mem_kSimplices_iff_simplexOfCard K k s.1).mpr s.2)⟩

/-- Partition equivalence `AllKSubsets n k ≃ KSimplex K k ⊕ NonKSimplex K k`. -/
noncomputable def allKSubsetsEquivSum {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    AllKSubsets n k ≃ KSimplex K k ⊕ NonKSimplex K k := by
  classical
  exact
    { toFun := fun s ↦
        if hs : s.1 ∈ kSimplices K k then
          Sum.inl ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩
        else Sum.inr ⟨s, hs⟩
      invFun := Sum.elim (kSimplexToAll K k) Subtype.val
      left_inv := fun s ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hmem : s ∈ kSimplices K k := (mem_kSimplices_iff_simplexOfCard K k s).mpr hs
          simp [kSimplexToAll, hmem]
        · simp [hs] }

/-- Embeds a `k`-chain vector `v : ChainSpace K k` into `EuclideanSpace ℂ (AllKSubsets n k)` by
zero-padding on candidate `k`-subsets not in `S_k`. -/
noncomputable def embedSimplexVec {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    (v : ChainSpace K k) : EuclideanSpace ℂ (AllKSubsets n k) := by
  classical
  exact WithLp.toLp 2 fun s ↦
    if hs : s.1 ∈ kSimplices K k then
      v.ofLp ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩
    else 0

/-- Exact zero-eigenvalue-resolving phase estimation unitary `U_PE` for the `k`-th combinatorial
Hodge Laplacian `Δ_k` of `K` with designated zero-phase basis state `p₀ : P`.
On every embedded eigenvector `v_j` of `hodgeMatrix K k`, the probability of measuring phase `p₀`
after applying `U_PE` to `|p₀⟩ ⊗ |v_j⟩` is `1` if `λ_j = 0` (`v_j ∈ ker Δ_k`) and `0` if
`λ_j ≠ 0`. -/
structure IsZeroEigenResolventPE {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) : Prop where
  /-- `U_PE` is unitary on `P × AllKSubsets n k`. -/
  unitary : U_PE ∈ Matrix.unitaryGroup (P × AllKSubsets n k) ℂ
  /-- Measuring `p₀` on `U_PE (|p₀⟩ ⊗ |v_j⟩)` detects `λ_j = 0` exactly. -/
  eigen_zero_prob : ∀ j : KSimplex K k,
    Cslib.Quantum.measureProb
      (U_PE.toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀)
          (embedSimplexVec K k ((hodgeMatrix_isHermitian K k).eigenvectorBasis j))))
      (Finset.univ.filter fun q : P × AllKSubsets n k ↦ q.1 = p₀) =
    if (hodgeMatrix_isHermitian K k).eigenvalues j = 0 then 1 else 0

/-- The number of zero eigenvalues of `hodgeMatrix K k` equals `bettiNumber K k`. -/
theorem card_zero_eigenvalues_hodgeMatrix {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun j : KSimplex K k ↦
      (hodgeMatrix_isHermitian K k).eigenvalues j = 0).card = bettiNumber K k := by
  classical
  rw [bettiNumber_eq_finrank_ker_hodgeLaplacian, ← toEuclideanLin_hodgeMatrix]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toEuclideanLin (hodgeMatrix K k))
  rw [finrank_euclideanSpace] at hrank_null
  have hrank_eq : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (hodgeMatrix K k))) =
      (hodgeMatrix K k).rank := by
    unfold Matrix.rank
    let e : EuclideanSpace ℂ (KSimplex K k) ≃ₗ[ℂ] (KSimplex K k → ℂ) :=
      WithLp.linearEquiv 2 ℂ (KSimplex K k → ℂ)
    have hcomp : Matrix.mulVecLin (hodgeMatrix K k) =
        e.toLinearMap ∘ₗ Matrix.toEuclideanLin (hodgeMatrix K k) ∘ₗ e.symm.toLinearMap := by
      ext v i; rfl
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
  have hrank_nz : (hodgeMatrix K k).rank =
      Fintype.card { j : KSimplex K k // (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0 } :=
    (hodgeMatrix_isHermitian K k).rank_eq_card_non_zero_eigs
  have hpart : (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j = 0).card +
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0).card =
      Fintype.card (KSimplex K k) := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ j : KSimplex K k,
        (if (hodgeMatrix_isHermitian K k).eigenvalues j = 0 then (1 : ℕ) else 0) +
          (if (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0 then 1 else 0) = 1 := by
      intro j; by_cases h : (hodgeMatrix_isHermitian K k).eigenvalues j = 0 <;> simp [h]
    simp_rw [h1]
    simp
  have hnz_card : Fintype.card { j : KSimplex K k // (hodgeMatrix_isHermitian K k).eigenvalues j ≠
    0 } =
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0).card :=
    Fintype.card_subtype _
  have hrange_eq_nz : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (hodgeMatrix K k))) =
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0).card :=
    hrank_eq.trans (hrank_nz.trans hnz_card)
  rw [hrange_eq_nz] at hrank_null
  have hcard_eq : Fintype.card (KSimplex K k) =
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j = 0).card +
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j ≠ 0).card := hpart.symm
  rw [hcard_eq] at hrank_null
  have hker : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (hodgeMatrix K k))) =
      (Finset.univ.filter fun j : KSimplex K k ↦
        (hodgeMatrix_isHermitian K k).eigenvalues j = 0).card :=
    Nat.add_right_cancel ((add_comm _ _).trans hrank_null)
  convert hker.symm

/-- Block-diagonal unitary on `AllKSubsets n k` acting as the eigenvector unitary of
`hodgeMatrix K k` on `S_k` and as the identity outside `S_k`. -/
noncomputable def ambientEigenUnitary {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ := by
  classical
  let V : Matrix (KSimplex K k) (KSimplex K k) ℂ :=
    ((hodgeMatrix_isHermitian K k).eigenvectorUnitary :
      Matrix (KSimplex K k) (KSimplex K k) ℂ)
  exact Matrix.reindex (allKSubsetsEquivSum K k).symm (allKSubsetsEquivSum K k).symm
    (Matrix.fromBlocks V 0 0 (1 : Matrix (NonKSimplex K k) (NonKSimplex K k) ℂ))

/-- `ambientEigenUnitary K k` is unitary on `AllKSubsets n k`. -/
theorem ambientEigenUnitary_mem_unitaryGroup {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    ambientEigenUnitary K k ∈ Matrix.unitaryGroup (AllKSubsets n k) ℂ := by
  classical
  unfold ambientEigenUnitary
  refine reindex_mem_unitaryGroup _ ?_
  rw [Matrix.mem_unitaryGroup_iff]
  set V : Matrix (KSimplex K k) (KSimplex K k) ℂ :=
    ((hodgeMatrix_isHermitian K k).eigenvectorUnitary :
      Matrix (KSimplex K k) (KSimplex K k) ℂ)
  have hV : V * Vᴴ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp (hodgeMatrix_isHermitian K k).eigenvectorUnitary.2
    simpa only [Matrix.star_eq_conjTranspose] using hu
  rw [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, add_zero, zero_add, hV, Matrix.fromBlocks_one]

/-- Constructive exact zero-eigenvalue-resolving phase-estimation unitary on
`Bool × AllKSubsets n k` (with zero phase `false`), acting in the eigenbasis of
`ambientHodgeMatrix K k`: leaves `false` unchanged on `ker Δ_k` and on `S_kᶜ` (where
`ambientHodgeMatrix K k = 0`), and flips `false ↔ true` on nonzero eigenvectors of `Δ_k`. -/
noncomputable def idealPhaseEstimationUnitary {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (Bool × AllKSubsets n k) (Bool × AllKSubsets n k) ℂ := by
  classical
  let D : Matrix (Bool × AllKSubsets n k) (Bool × AllKSubsets n k) ℂ :=
    Matrix.of fun (b', s') (b, s) ↦
      if s' = s then
        let flip : Bool :=
          if hs : s.1 ∈ kSimplices K k then
            decide ((hodgeMatrix_isHermitian K k).eigenvalues
              ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩ ≠ 0)
          else false
        if b' = (if flip then !b else b) then 1 else 0
      else 0
  exact ((1 : Matrix Bool Bool ℂ) ⊗ₖ ambientEigenUnitary K k) * D *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (ambientEigenUnitary K k)ᴴ)

/-- `idealPhaseEstimationUnitary K k` is a genuine exact zero-eigenvalue-resolving phase
estimation unitary for `K` at degree `k` (`IsZeroEigenResolventPE`). -/
theorem isZeroEigenResolventPE_ideal {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    IsZeroEigenResolventPE K k (idealPhaseEstimationUnitary K k) false := by
  classical
  let flipOf : AllKSubsets n k → Bool := fun s ↦
    if hs : s.1 ∈ kSimplices K k then
      decide ((hodgeMatrix_isHermitian K k).eigenvalues
        ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩ ≠ 0)
    else false
  let D : Matrix (Bool × AllKSubsets n k) (Bool × AllKSubsets n k) ℂ :=
    Matrix.of fun (b', s') (b, s) ↦
      if s' = s then (if b' = (if flipOf s then !b else b) then 1 else 0) else 0
  have hD_unit : D ∈ Matrix.unitaryGroup (Bool × AllKSubsets n k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨b₁, s₁⟩ ⟨b₂, s₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      D, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hs : s₁ = s₂
    · subst hs
      have hinner : ∀ b : Bool,
          (∑ s : AllKSubsets n k,
            (if s₁ = s then (if b₁ = (if flipOf s then !b else b) then (1 : ℂ) else 0) else 0) *
            star (if s₁ = s then (if b₂ =
              (if flipOf s then !b else b) then (1 : ℂ) else 0) else 0)) =
          (if b₁ = (if flipOf s₁ then !b else b) then (1 : ℂ) else 0) *
            star (if b₂ = (if flipOf s₁ then !b else b) then (1 : ℂ) else 0) := by
        intro b
        have hterm : ∀ s : AllKSubsets n k,
            (if s₁ = s then (if b₁ = (if flipOf s then !b else b) then (1 : ℂ) else 0) else 0) *
            star (if s₁ = s then (if b₂ =
              (if flipOf s then !b else b) then (1 : ℂ) else 0) else 0) =
            if s = s₁ then
              (if b₁ = (if flipOf s₁ then !b else b) then (1 : ℂ) else 0) *
                star (if b₂ = (if flipOf s₁ then !b else b) then (1 : ℂ) else 0)
            else 0 := by
          intro s
          by_cases h : s = s₁
          · subst h; simp
          · have h' : s₁ ≠ s := Ne.symm h; simp [h, h']
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      cases flipOf s₁ <;> cases b₁ <;> cases b₂ <;> simp
    · have hne : (b₁, s₁) ≠ (b₂, s₂) := fun h ↦ hs (congrArg Prod.snd h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases h1 : s₁ = s
      · subst h1; simp [Ne.symm hs]
      · simp [h1]
  have hUeig := ambientEigenUnitary_mem_unitaryGroup K k
  have hUeig_dag : (ambientEigenUnitary K k)ᴴ ∈ Matrix.unitaryGroup (AllKSubsets n k) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hUeig
  refine ⟨?_, ?_⟩
  · unfold idealPhaseEstimationUnitary
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ hD_unit) ?_
    · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) hUeig
    · exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) hUeig_dag
  · intro j
    set vj := embedSimplexVec K k ((hodgeMatrix_isHermitian K k).eigenvectorBasis j)
    -- Show `(ambientEigenUnitary K k)ᴴ *ᵥ vj = ket (kSimplexToAll K k j)`
    have hUdag_vj : (ambientEigenUnitary K k)ᴴ *ᵥ vj.ofLp =
        (Cslib.Quantum.ket (kSimplexToAll K k j)).ofLp := by
      ext s
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ambientEigenUnitary,
        Matrix.reindex_apply, Matrix.submatrix_apply, allKSubsetsEquivSum,
        Equiv.symm_symm, Equiv.coe_fn_mk, Cslib.Quantum.ket_apply]
      by_cases hs : s.1 ∈ kSimplices K k
      · simp only [hs, ↓reduceDIte]
        have hs' : s.1 ∈ simplexOfCard K (k + 1) :=
          (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs
        let V : Matrix (KSimplex K k) (KSimplex K k) ℂ :=
          ((hodgeMatrix_isHermitian K k).eigenvectorUnitary :
            Matrix (KSimplex K k) (KSimplex K k) ℂ)
        have hsum : (∑ t : AllKSubsets n k,
            star (Matrix.fromBlocks V
              0 0 (1 : Matrix (NonKSimplex K k) (NonKSimplex K k) ℂ)
              (if ht : t.1 ∈ kSimplices K k then
                Sum.inl ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩
              else Sum.inr ⟨t, ht⟩)
              (Sum.inl ⟨s.1, hs'⟩)) * vj.ofLp t) =
            ∑ t : KSimplex K k,
              star (V t ⟨s.1, hs'⟩) *
                ((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp t := by
          have hterm : ∀ t : AllKSubsets n k,
              star (Matrix.fromBlocks V
                0 0 (1 : Matrix (NonKSimplex K k) (NonKSimplex K k) ℂ)
                (if ht : t.1 ∈ kSimplices K k then
                  Sum.inl ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩
                else Sum.inr ⟨t, ht⟩)
                (Sum.inl ⟨s.1, hs'⟩)) * vj.ofLp t =
              if ht : t.1 ∈ kSimplices K k then
                star (V ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩ ⟨s.1, hs'⟩) *
                  ((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp
                    ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩
              else 0 := by
            intro t
            by_cases ht : t.1 ∈ kSimplices K k
            · simp [ht, vj, embedSimplexVec]
            · simp [ht, vj, embedSimplexVec]
          simp_rw [hterm]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun t : AllKSubsets n k ↦ t.1 ∈ kSimplices K k)]
          have hzero : (∑ t ∈ Finset.univ.filter (fun t : AllKSubsets n k ↦
              t.1 ∉ kSimplices K k),
              if ht : t.1 ∈ kSimplices K k then
                star (V ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩ ⟨s.1, hs'⟩) *
                  ((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp
                    ⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht⟩
              else (0 : ℂ)) = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun t ht ↦ (⟨t.1, (mem_kSimplices_iff_simplexOfCard K k t.1).mp
              (Finset.mem_filter.mp ht).2⟩ : KSimplex K k))
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro t₁ h₁ t₂ h₂ heq
            exact Subtype.ext (congrArg (fun x : KSimplex K k ↦ x.1) heq)
          · intro t _
            exact ⟨kSimplexToAll K k t,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (mem_kSimplices_iff_simplexOfCard K k t.1).mpr t.2⟩,
              rfl⟩
          · intro t ht
            simp only [(Finset.mem_filter.mp ht).2, ↓reduceDIte]
        rw [hsum]
        have hstar_mul := congrFun
          ((hodgeMatrix_isHermitian K k).star_eigenvectorUnitary_mulVec j) ⟨s.1, hs'⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Pi.single_apply] at hstar_mul
        convert hstar_mul using 1
        by_cases heq : s = kSimplexToAll K k j
        · subst heq; simp [kSimplexToAll]
        · have hne : (⟨s.1, hs'⟩ : KSimplex K k) ≠ j := fun h ↦
            heq (Subtype.ext (congrArg (fun x : KSimplex K k ↦ x.1) h))
          simp [heq, hne]
      · simp only [hs, ↓reduceDIte]
        have hne : s ≠ kSimplexToAll K k j := fun h ↦
          hs (h ▸ (mem_kSimplices_iff_simplexOfCard K k j.1).mpr j.2)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases ht : t.1 ∈ kSimplices K k
        · simp [ht]
        · simp [ht, vj, embedSimplexVec]
    -- Compute `idealPhaseEstimationUnitary K k (|false⟩ ⊗ |vj⟩) = |flipOf (kSimplexToAll j)⟩ ⊗
    -- |vj⟩`
    have hUeig_ket : ambientEigenUnitary K k *ᵥ
        (Cslib.Quantum.ket (kSimplexToAll K k j)).ofLp = vj.ofLp := by
      have hleft : ambientEigenUnitary K k * (ambientEigenUnitary K k)ᴴ = 1 := by
        have hu := Matrix.mem_unitaryGroup_iff.mp hUeig
        simpa only [Matrix.star_eq_conjTranspose] using hu
      rw [← hUdag_vj, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
    have hPE_apply : (idealPhaseEstimationUnitary K k).toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false) vj) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket (flipOf (kSimplexToAll K k j))) vj := by
      ext ⟨b, s⟩
      change (idealPhaseEstimationUnitary K k *ᵥ
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false) vj).ofLp) (b, s) = _
      unfold idealPhaseEstimationUnitary
      dsimp only
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : (((1 : Matrix Bool Bool ℂ) ⊗ₖ (ambientEigenUnitary K k)ᴴ) *ᵥ
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false) vj).ofLp) =
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
            (Cslib.Quantum.ket (kSimplexToAll K k j))).ofLp := by
        rw [Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, hUdag_vj]
        funext p
        simp only [Cslib.Quantum.prodState_apply]
      rw [h1]
      have h2 : (D *ᵥ (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Cslib.Quantum.ket (kSimplexToAll K k j))).ofLp) =
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (flipOf (kSimplexToAll K k j)))
            (Cslib.Quantum.ket (kSimplexToAll K k j))).ofLp := by
        ext ⟨b', s'⟩
        simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Cslib.Quantum.prodState_apply,
          Cslib.Quantum.ket_apply]
        rw [Fintype.sum_prod_type]
        simp only [↓reduceIte, mul_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
        cases flipOf (kSimplexToAll K k j) <;> cases b' <;> by_cases hs' : s' =
          kSimplexToAll K k j <;>
          simp [hs']
      change (((1 : Matrix Bool Bool ℂ) ⊗ₖ ambientEigenUnitary K k) *ᵥ
          (D *ᵥ (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
            (Cslib.Quantum.ket (kSimplexToAll K k j))).ofLp)) (b, s) = _
      rw [h2, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, hUeig_ket]
      simp only [Cslib.Quantum.prodState_apply]
    rw [hPE_apply]
    have hvj_norm : ‖vj‖ = 1 := by
      have hsq : ‖vj‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : (∑ s : AllKSubsets n k, ‖vj.ofLp s‖ ^ 2) =
            ∑ t : KSimplex K k,
              ‖((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp t‖ ^ 2 := by
          have hterm : ∀ s : AllKSubsets n k, ‖vj.ofLp s‖ ^ 2 =
              if hs : s.1 ∈ kSimplices K k then
                ‖((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp
                  ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩‖ ^ 2
              else 0 := by
            intro s; by_cases hs : s.1 ∈ kSimplices K k <;> simp [vj, embedSimplexVec, hs]
          simp_rw [hterm]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : AllKSubsets n k ↦ s.1 ∈ kSimplices K k)]
          have hzero : (∑ s ∈ Finset.univ.filter (fun s : AllKSubsets n k ↦
              s.1 ∉ kSimplices K k),
              if hs : s.1 ∈ kSimplices K k then
                ‖((hodgeMatrix_isHermitian K k).eigenvectorBasis j).ofLp
                  ⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs⟩‖ ^ 2
              else (0 : ℝ)) = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun s hs ↦ (⟨s.1, (mem_kSimplices_iff_simplexOfCard K k s.1).mp
              (Finset.mem_filter.mp hs).2⟩ : KSimplex K k))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : KSimplex K k ↦ x.1) h))
            (fun t _ ↦ ⟨kSimplexToAll K k t,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (mem_kSimplices_iff_simplexOfCard K k t.1).mpr t.2⟩,
              rfl⟩)
            (fun s hs ↦ by simp only [(Finset.mem_filter.mp hs).2, ↓reduceDIte])
        rw [hsum, ← EuclideanSpace.norm_sq_eq,
          (hodgeMatrix_isHermitian K k).eigenvectorBasis.orthonormal.1 j, one_pow]
      nlinarith [norm_nonneg vj]
    have hprob_prod : Cslib.Quantum.measureProb
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (flipOf (kSimplexToAll K k j))) vj)
        (Finset.univ.filter fun q : Bool × AllKSubsets n k ↦ q.1 = false) =
        if flipOf (kSimplexToAll K k j) = false then 1 else 0 := by
      rw [Cslib.Quantum.measureProb]
      have hbij : (∑ q ∈ Finset.univ.filter (fun q : Bool × AllKSubsets n k ↦ q.1 = false),
          ‖(Cslib.Quantum.prodState
            (Cslib.Quantum.ket (flipOf (kSimplexToAll K k j))) vj).ofLp q‖ ^ 2) =
          ∑ s : AllKSubsets n k,
            ‖(Cslib.Quantum.ket (flipOf (kSimplexToAll K k j))).ofLp false * vj.ofLp s‖ ^ 2 := by
        refine Finset.sum_nbij (fun q ↦ q.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨b₁, s₁⟩ h₁ ⟨b₂, s₂⟩ h₂ hs
          exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hs
        · intro s _
          exact ⟨(false, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro ⟨b, s⟩ hb
          have hbf : b = false := (Finset.mem_filter.mp hb).2
          subst hbf
          simp only [Cslib.Quantum.prodState_apply]
      rw [hbij]
      simp_rw [Cslib.Quantum.ket_apply]
      by_cases hf : flipOf (kSimplexToAll K k j) = false
      · simp only [hf, ↓reduceIte, one_mul]
        rw [← EuclideanSpace.norm_sq_eq, hvj_norm, one_pow]
      · simp [hf]
    rw [hprob_prod]
    have hj_mem : j.1 ∈ kSimplices K k := (mem_kSimplices_iff_simplexOfCard K k j.1).mpr j.2
    simp only [flipOf, kSimplexToAll, hj_mem, ↓reduceDIte]
    by_cases h0 : (hodgeMatrix_isHermitian K k).eigenvalues j = 0 <;> simp [h0]

/-- `idealPhaseEstimationUnitary K k` acts as the identity on `|false⟩ ⊗ |s⟩` for every candidate
`k`-subset `s ∉ S_k` (where `ambientHodgeMatrix K k = 0`). -/
theorem idealPhaseEstimationUnitary_apply_not_mem {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {s : AllKSubsets n k} (hs : s.1 ∉ kSimplices K k) :
    (idealPhaseEstimationUnitary K k).toEuclideanLin (Cslib.Quantum.ket (false, s)) =
      Cslib.Quantum.ket (false, s) := by
  classical
  have hUeig_ket : ambientEigenUnitary K k *ᵥ (Cslib.Quantum.ket s).ofLp =
      (Cslib.Quantum.ket s).ofLp := by
    ext t
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ambientEigenUnitary, Matrix.reindex_apply,
      Matrix.submatrix_apply, allKSubsetsEquivSum, Equiv.symm_symm,
      Equiv.coe_fn_mk, hs, ↓reduceDIte]
    by_cases ht : t.1 ∈ kSimplices K k
    · have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
      simp [ht, hts]
    · simp only [ht, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.mk.injEq]
  have hUdag_ket : (ambientEigenUnitary K k)ᴴ *ᵥ (Cslib.Quantum.ket s).ofLp =
      (Cslib.Quantum.ket s).ofLp := by
    have hu := Matrix.mem_unitaryGroup_iff'.mp (ambientEigenUnitary_mem_unitaryGroup K k)
    rw [Matrix.star_eq_conjTranspose] at hu
    calc (ambientEigenUnitary K k)ᴴ *ᵥ (Cslib.Quantum.ket s).ofLp
        = (ambientEigenUnitary K k)ᴴ *ᵥ (ambientEigenUnitary K k *ᵥ (Cslib.Quantum.ket s).ofLp)
          := by
            rw [hUeig_ket]
      _ = ((ambientEigenUnitary K k)ᴴ * ambientEigenUnitary K k) *ᵥ (Cslib.Quantum.ket s).ofLp := by
            rw [Matrix.mulVec_mulVec]
      _ = (Cslib.Quantum.ket s).ofLp := by rw [hu, Matrix.one_mulVec]
  ext ⟨b, t⟩
  change (idealPhaseEstimationUnitary K k *ᵥ (Cslib.Quantum.ket (false, s)).ofLp) (b, t) = _
  unfold idealPhaseEstimationUnitary
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hprod : Cslib.Quantum.ket (false, s) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket false) (Cslib.Quantum.ket s) :=
    (Cslib.Quantum.prodState_ket false s).symm
  rw [hprod, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, hUdag_ket]
  have hD : (Matrix.of (fun (p' : Bool × AllKSubsets n k) (p : Bool × AllKSubsets n k) ↦
      if p'.2 = p.2 then
        let flip : Bool :=
          if hr : p.2.1 ∈ kSimplices K k then
            decide ((hodgeMatrix_isHermitian K k).eigenvalues
              ⟨p.2.1, (mem_kSimplices_iff_simplexOfCard K k p.2.1).mp hr⟩ ≠ 0)
          else false
        if p'.1 = (if flip then !p.1 else p.1) then (1 : ℂ) else 0
      else 0) *ᵥ (fun p : Bool × AllKSubsets n k ↦
        (Cslib.Quantum.ket false).ofLp p.1 * (Cslib.Quantum.ket s).ofLp p.2)) =
      (Cslib.Quantum.prodState (Cslib.Quantum.ket false) (Cslib.Quantum.ket s)).ofLp := by
    ext ⟨b', t'⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Cslib.Quantum.prodState_apply,
      Cslib.Quantum.ket_apply]
    rw [Fintype.sum_prod_type]
    simp only [↓reduceIte, mul_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, hs,
      ↓reduceDIte]
    cases b' <;> by_cases hts : t' = s <;> simp [hts]
  change (((1 : Matrix Bool Bool ℂ) ⊗ₖ ambientEigenUnitary K k) *ᵥ _) (b, t) = _
  rw [hD, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec, hUeig_ket]
  simp only [Cslib.Quantum.ket_apply]
  cases b <;> by_cases hts : t = s <;> simp [hts]

/-! ### LGZ Mixed State `ρ_k` and Exact Zero-Phase Probability `p_0 =
  β_k / |S_k|` (Eq. `eqn: p0`) -/

/-- The maximally mixed state `ρ_k = |S_k|⁻¹ ∑_{s ∈ S_k} |s⟩⟨s|` embedded in `AllKSubsets n k`
(`main.tex:92`). -/
noncomputable def lgzMixedState {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ := by
  classical
  exact (((kSimplices K k).card : ℂ)⁻¹) •
    ∑ s : KSimplex K k, Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))

/-- The LGZ zero-phase measurement probability
`p_0 = Tr((|p₀⟩⟨p₀| ⊗ I_A)(U_PE (|p₀⟩⟨p₀| ⊗ ρ_k) U_PE†))` (`main.tex:103`). -/
noncomputable def lgzZeroPhaseProb {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) : ℂ :=
  ((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
      (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) *
    (U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ lgzMixedState K k) * U_PEᴴ)).trace

/-- Sum of `|s⟩⟨s|` over `s ∈ S_k` equals the sum of eigenvector projectors `|v_j⟩⟨v_j|`. -/
private theorem sum_pureState_kSimplex_eq_sum_eigenvectors {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (∑ s : KSimplex K k, Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) =
    ∑ j : KSimplex K k,
      Cslib.Quantum.pureState
        (embedSimplexVec K k ((hodgeMatrix_isHermitian K k).eigenvectorBasis j)) := by
  classical
  set V : Matrix (KSimplex K k) (KSimplex K k) ℂ :=
    ((hodgeMatrix_isHermitian K k).eigenvectorUnitary :
      Matrix (KSimplex K k) (KSimplex K k) ℂ)
  have hV : V * Vᴴ = 1 := by
    have hu := Matrix.mem_unitaryGroup_iff.mp (hodgeMatrix_isHermitian K k).eigenvectorUnitary.2
    simpa only [Matrix.star_eq_conjTranspose] using hu
  ext s t
  simp only [Matrix.sum_apply, Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply,
    embedSimplexVec]
  by_cases hs : s.1 ∈ kSimplices K k <;> by_cases ht : t.1 ∈ kSimplices K k
  · simp only [hs, ht, ↓reduceDIte]
    have hs' : s.1 ∈ simplexOfCard K (k + 1) :=
      (mem_kSimplices_iff_simplexOfCard K k s.1).mp hs
    have ht' : t.1 ∈ simplexOfCard K (k + 1) :=
      (mem_kSimplices_iff_simplexOfCard K k t.1).mp ht
    have hlhs : (∑ r : KSimplex K k,
        (if s = kSimplexToAll K k r then (1 : ℂ) else 0) *
          star (if t = kSimplexToAll K k r then (1 : ℂ) else 0)) =
        if s = t then 1 else 0 := by
      have hterm : ∀ r : KSimplex K k,
          (if s = kSimplexToAll K k r then (1 : ℂ) else 0) *
            star (if t = kSimplexToAll K k r then (1 : ℂ) else 0) =
          if r = ⟨s.1, hs'⟩ then (if s = t then 1 else 0) else 0 := by
        intro r
        by_cases hr : r = ⟨s.1, hs'⟩
        · subst hr
          have hs_eq : s = kSimplexToAll K k ⟨s.1, hs'⟩ := Subtype.ext rfl
          by_cases hst : s = t
          · subst hst; simp only [← hs_eq, ↓reduceIte, star_one, mul_one]
          · have hts : t ≠ s := Ne.symm hst
            simp only [← hs_eq, hst, hts, ↓reduceIte, star_zero, mul_zero]
        · have hne : s ≠ kSimplexToAll K k r :=
            fun h ↦ hr (Subtype.ext (congrArg (fun x : AllKSubsets n k ↦ x.1) h.symm))
          simp [hr, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hlhs]
    have hrhs := congrFun (congrFun hV ⟨s.1, hs'⟩) ⟨t.1, ht'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V,
      Matrix.IsHermitian.eigenvectorUnitary_apply] at hrhs
    convert hrhs.symm using 1
    by_cases hst : s = t
    · subst hst; simp
    · have hne : (⟨s.1, hs'⟩ : KSimplex K k) ≠ ⟨t.1, ht'⟩ := fun h ↦
        hst (Subtype.ext (congrArg (fun x : KSimplex K k ↦ x.1) h))
      simp [hst, hne]
  · simp only [hs, ht, ↓reduceDIte, star_zero, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : t ≠ kSimplexToAll K k r := fun h ↦
      ht (h ▸ (mem_kSimplices_iff_simplexOfCard K k r.1).mpr r.2)
    simp [hne]
  · simp only [hs, ht, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : s ≠ kSimplexToAll K k r := fun h ↦
      hs (h ▸ (mem_kSimplices_iff_simplexOfCard K k r.1).mpr r.2)
    simp [hne]
  · simp only [hs, ht, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : s ≠ kSimplexToAll K k r := fun h ↦
      hs (h ▸ (mem_kSimplices_iff_simplexOfCard K k r.1).mpr r.2)
    simp [hne]

/-- Trace of `(|p₀⟩⟨p₀| ⊗ I) · (U_PE |p₀, v⟩⟨p₀, v| U_PE†)` equals the quantum measurement
probability of outcome `p₀` on `U_PE (|p₀⟩ ⊗ |v⟩)`. -/
private theorem trace_proj_conj_pureState {P σ : Type*} [Fintype P] [Fintype σ]
    [DecidableEq P] [DecidableEq σ]
    (U : Matrix (P × σ) (P × σ) ℂ) (p₀ : P) (v : EuclideanSpace ℂ σ) :
    ((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ (1 : Matrix σ σ ℂ)) *
      (U * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        Cslib.Quantum.pureState v) * Uᴴ)).trace =
    ((Cslib.Quantum.measureProb
      (U.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀) v))
      (Finset.univ.filter fun q : P × σ ↦ q.1 = p₀) : ℝ) : ℂ) := by
  let w : EuclideanSpace ℂ (P × σ) :=
    U.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀) v)
  have hpure_kron : Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ Cslib.Quantum.pureState v =
      Cslib.Quantum.pureState (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀) v) := by
    ext ⟨p₁, s₁⟩ ⟨p₂, s₂⟩
    simp only [Matrix.kroneckerMap_apply, Cslib.Quantum.pureState_apply,
      Cslib.Quantum.prodState_apply, star_mul']
    ring
  have hconj : U * Cslib.Quantum.pureState (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀) v) * Uᴴ =
      Cslib.Quantum.pureState w := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply]
    have hw_apply : ∀ q, w.ofLp q = ∑ r : P × σ, U q r *
        (Cslib.Quantum.prodState (Cslib.Quantum.ket p₀) v).ofLp r := fun _ ↦ rfl
    simp_rw [hw_apply, star_sum, Finset.mul_sum, Finset.sum_mul, star_mul']
    refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
    ring
  rw [hpure_kron, hconj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (p : P) (s : σ),
      (∑ q : P × σ,
        ((if p = p₀ then (1 : ℂ) else 0) * star (if q.1 = p₀ then (1 : ℂ) else 0) *
          (if s = q.2 then 1 else 0)) * (w.ofLp q * star (w.ofLp (p, s)))) =
      if p = p₀ then w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) else 0 := by
    intro p s
    rw [Fintype.sum_prod_type]
    by_cases hp : p = p₀
    · rw [hp]
      simp only [↓reduceIte, one_mul]
      have hterm : ∀ (p' : P) (s' : σ),
          (star (if p' = p₀ then (1 : ℂ) else 0) * (if s = s' then (1 : ℂ) else 0)) *
            (w.ofLp (p', s') * star (w.ofLp (p₀, s))) =
          if p' = p₀ ∧ s' = s then w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) else 0 := by
        intro p' s'
        by_cases h1 : p' = p₀
        · subst h1
          by_cases h2 : s' = s
          · subst h2; simp
          · have h2' : s ≠ s' := Ne.symm h2; simp [h2, h2']
        · simp [h1]
      simp_rw [hterm]
      have h1 : ∀ p' : P, (∑ s' : σ, if p' = p₀ ∧ s' = s then
            w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) else 0) =
          if p' = p₀ then w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) else 0 := by
        intro p'; by_cases h : p' = p₀ <;> simp [h]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp [hp]
  simp_rw [hinner]
  have hsum_p : (∑ p : P, ∑ s : σ, if p = p₀ then w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) else 0) =
      ∑ s : σ, w.ofLp (p₀, s) * star (w.ofLp (p₀, s)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hsum_p, Cslib.Quantum.measureProb]
  have hbij : (∑ q ∈ Finset.univ.filter (fun q : P × σ ↦ q.1 = p₀), ‖w.ofLp q‖ ^ 2) =
      ∑ s : σ, ‖w.ofLp (p₀, s)‖ ^ 2 := by
    refine Finset.sum_nbij (fun q ↦ q.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ hs
      exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hs
    · intro s _
      exact ⟨(p₀, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro ⟨p, s⟩ hp
      have hp0 : p = p₀ := (Finset.mem_filter.mp hp).2
      subst hp0; rfl
  rw [hbij, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem kronecker_sum_right {α β γ : Type*} [Fintype γ]
    (A : Matrix α α ℂ) (f : γ → Matrix β β ℂ) :
    A ⊗ₖ (∑ i : γ, f i) = ∑ i : γ, A ⊗ₖ f i := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Core trace sum over `S_k`: for any `IsZeroEigenResolventPE K k U_PE p₀`, the unnormalized
zero-phase trace over `S_k` equals `β_k(K)` identically (even when `|S_k| = 0`). -/
theorem sum_zeroPhase_trace_kSimplices_eq_betti {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE K k U_PE p₀) :
    ((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) *
      (∑ s : KSimplex K k,
        U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
          Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) * U_PEᴴ)).trace =
    (bettiNumber K k : ℂ) := by
  classical
  have hlin : (∑ s : KSimplex K k,
      U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) * U_PEᴴ) =
      U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        ∑ s : KSimplex K k,
          Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) * U_PEᴴ := by
    rw [kronecker_sum_right, Matrix.mul_sum, Matrix.sum_mul]
  rw [hlin, sum_pureState_kSimplex_eq_sum_eigenvectors,
    kronecker_sum_right, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  simp_rw [trace_proj_conj_pureState, hPE.eigen_zero_prob]
  rw [← card_zero_eigenvalues_hodgeMatrix K k, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem kronecker_smul_right {α β : Type*}
    (c : ℂ) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Equation (`eqn: p0`, `main.tex:103`)**: for `|S_k| > 0` and any exact
zero-eigenvalue-resolving phase estimation unitary `U_PE`,
`p_0 = Tr((|p₀⟩⟨p₀| ⊗ I_A)(U_PE (|p₀⟩⟨p₀| ⊗ ρ_k) U_PE†)) = β_k(K) / |S_k|`. -/
theorem lgzZeroPhaseProb_eq_normalized_betti {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE K k U_PE p₀) :
    lgzZeroPhaseProb K k U_PE p₀ = (bettiNumber K k : ℂ) / ((kSimplices K k).card : ℂ) := by
  unfold lgzZeroPhaseProb lgzMixedState
  rw [kronecker_smul_right, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hlin : U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        ∑ s : KSimplex K k,
          Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) * U_PEᴴ =
      ∑ s : KSimplex K k,
        U_PE * (Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
          Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s))) * U_PEᴴ := by
    rw [kronecker_sum_right, Matrix.mul_sum, Matrix.sum_mul]
  rw [hlin, sum_zeroPhase_trace_kSimplices_eq_betti K k hPE, div_eq_inv_mul]

/-! ### State Evolution `|φ⟩ → |φ₁⟩ → |φ₂⟩ → ρ` (Eqs. `eqn: 7`, `eqn: 8`, `eqn: rho`) -/

/-- Auxiliary equivalence `AllKSubsets n k ≃ ZMod C_{k,n}` mapping a chosen base simplex `s₀` to
`0`, used to construct the explicit unitary `purificationUnitary` preparing `|φ₂⟩`. -/
noncomputable def idxEquivZMod {n k : ℕ} (s₀ : AllKSubsets n k) :
    AllKSubsets n k ≃ ZMod (Nat.choose n (k + 1)) := by
  have : Nonempty (AllKSubsets n k) := ⟨s₀⟩
  have hcard : Fintype.card (AllKSubsets n k) = Nat.choose n (k + 1) :=
    fintype_card_allKSubsets n k
  have : NeZero (Nat.choose n (k + 1)) := ⟨by rw [← hcard]; exact Fintype.card_ne_zero⟩
  let e0 : AllKSubsets n k ≃ ZMod (Nat.choose n (k + 1)) :=
    (Fintype.equivFinOfCardEq hcard).trans (ZMod.finEquiv (Nat.choose n (k + 1))).toEquiv
  exact e0.trans (Equiv.subRight (e0 s₀))

@[simp]
theorem idxEquivZMod_base {n k : ℕ} (s₀ : AllKSubsets n k) :
    idxEquivZMod s₀ s₀ = 0 := by
  unfold idxEquivZMod
  simp

/-- The pure quantum state `|φ₂⟩` (`main.tex:116`) on
`AllKSubsets n k × ((P × AllKSubsets n k) × Bool)` (with purifying copy register `B` on the left
so `partialTraceLeft` traces out `B` and matches Lemma 2 directly). -/
noncomputable def phi2State {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) :
    EuclideanSpace ℂ (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) := by
  classical
  exact (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) •
    ∑ s : AllKSubsets n k,
      Cslib.Quantum.prodState (Cslib.Quantum.ket s)
        (Cslib.Quantum.prodState
          (U_PE.toEuclideanLin (Cslib.Quantum.ket (p₀, s)))
          (Cslib.Quantum.ket (decide (s.1 ∈ kSimplices K k))))

/-- Explicit purification unitary `U_ρ` on `AllKSubsets n k × ((P × AllKSubsets n k) × Bool)`
preparing `|φ₂⟩` from `|s₀⟩_B ⊗ |p₀, s₀⟩_{P,A} ⊗ |false⟩_F` in four unitary stages:
(1) uniform superposition on `A` via `Cslib.Quantum.qft C_{k,n}`,
(2) membership oracle `O_f` on `(A, F)`,
(3) CNOT copy `A → B` via modular addition in `ZMod C_{k,n}`, and
(4) phase estimation `U_PE` on `(P, A)`. -/
noncomputable def purificationUnitary {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (s₀ : AllKSubsets n k) :
    Matrix (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))
      (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ := by
  classical
  have : Nonempty (AllKSubsets n k) := ⟨s₀⟩
  have hcard : Fintype.card (AllKSubsets n k) = Nat.choose n (k + 1) :=
    fintype_card_allKSubsets n k
  have : NeZero (Nat.choose n (k + 1)) := ⟨by rw [← hcard]; exact Fintype.card_ne_zero⟩
  let e := idxEquivZMod s₀
  let U_unif : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ :=
    Matrix.reindex e.symm e.symm (Cslib.Quantum.qft (Nat.choose n (k + 1)) : Matrix _ _ ℂ)
  -- Stage 1: `I_B ⊗ I_P ⊗ U_unif_A ⊗ I_F`
  let S1 : Matrix (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))
      (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ :=
    (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
      (((1 : Matrix P P ℂ) ⊗ₖ U_unif) ⊗ₖ (1 : Matrix Bool Bool ℂ))
  -- Stage 2: membership oracle `O_f` on `(A, F)`
  let S2 : Matrix (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))
      (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ :=
    Matrix.of fun (b', (p', a'), f') (b, (p, a), f) ↦
      if b' = b ∧ p' = p ∧ a' = a ∧ f' = (f ^^ decide (a.1 ∈ kSimplices K k)) then 1 else 0
  -- Stage 3: copy `A → B` via `(b, a) ↦ (e⁻¹(e b + e a), a)`
  let S3 : Matrix (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))
      (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ :=
    Matrix.of fun (b', (p', a'), f') (b, (p, a), f) ↦
      if b' = e.symm (e b + e a) ∧ p' = p ∧ a' = a ∧ f' = f then 1 else 0
  -- Stage 4: `I_B ⊗ U_PE_{P,A} ⊗ I_F`
  let S4 : Matrix (AllKSubsets n k × ((P × AllKSubsets n k) × Bool))
      (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ :=
    (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
      (U_PE ⊗ₖ (1 : Matrix Bool Bool ℂ))
  exact S4 * S3 * S2 * S1

/-- Permutation matrix helper: any bijection `π : ι ≃ ι` induces a unitary matrix. -/
private theorem permMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) :
    (Matrix.of fun y x : ι ↦ if y = π x then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ x : ι, (if y₁ = π x then (1 : ℂ) else 0) *
      star (if y₂ = π x then (1 : ℂ) else 0) =
      if x = π.symm y₁ then (if y₁ = y₂ then 1 else 0) else 0 := by
    intro x
    by_cases hx : x = π.symm y₁
    · subst hx
      simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hy : y₁ = y₂
      · subst hy; simp
      · have hy' : y₂ ≠ y₁ := Ne.symm hy; simp [hy, hy']
    · have hne : y₁ ≠ π x := fun h ↦ hx (by rw [h, Equiv.symm_apply_apply])
      simp [hx, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `purificationUnitary K k U_PE s₀` is unitary whenever `U_PE` is unitary. -/
theorem purificationUnitary_mem_unitaryGroup {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ}
    (hU_PE : U_PE ∈ Matrix.unitaryGroup (P × AllKSubsets n k) ℂ)
    (s₀ : AllKSubsets n k) :
    purificationUnitary K k U_PE s₀ ∈
      Matrix.unitaryGroup (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ℂ := by
  classical
  have : Nonempty (AllKSubsets n k) := ⟨s₀⟩
  have hcard : Fintype.card (AllKSubsets n k) = Nat.choose n (k + 1) :=
    fintype_card_allKSubsets n k
  have : NeZero (Nat.choose n (k + 1)) := ⟨by rw [← hcard]; exact Fintype.card_ne_zero⟩
  let e := idxEquivZMod s₀
  unfold purificationUnitary
  have hS1 : ((1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
      (((1 : Matrix P P ℂ) ⊗ₖ Matrix.reindex e.symm e.symm
        (Cslib.Quantum.qft (Nat.choose n (k + 1)) : Matrix _ _ ℂ)) ⊗ₖ
        (1 : Matrix Bool Bool ℂ))) ∈ Matrix.unitaryGroup _ ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (kronecker_mem_unitaryGroup
        (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
          (reindex_mem_unitaryGroup _ (Cslib.Quantum.qft _).2))
        (Submonoid.one_mem _))
  let π2 : Equiv.Perm (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) :=
    { toFun := fun (b, (p, a), f) ↦ (b, (p, a), f ^^ decide (a.1 ∈ kSimplices K k))
      invFun := fun (b, (p, a), f) ↦ (b, (p, a), f ^^ decide (a.1 ∈ kSimplices K k))
      left_inv := fun (b, (p, a), f) ↦ by simp
      right_inv := fun (b, (p, a), f) ↦ by simp }
  have hS2 : (Matrix.of fun (q' q : AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ↦
      if q'.1 = q.1 ∧ q'.2.1.1 = q.2.1.1 ∧ q'.2.1.2 = q.2.1.2 ∧
          q'.2.2 = (q.2.2 ^^ decide (q.2.1.2.1 ∈ kSimplices K k)) then (1 : ℂ) else 0) ∈
      Matrix.unitaryGroup _ ℂ := by
    convert permMatrix_mem_unitaryGroup π2 using 1
    ext ⟨b', ⟨p', a'⟩, f'⟩ ⟨b, ⟨p, a⟩, f⟩
    simp [π2, Prod.mk.injEq, and_assoc]
  let π3 : Equiv.Perm (AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) :=
    { toFun := fun (b, (p, a), f) ↦ (e.symm (e b + e a), (p, a), f)
      invFun := fun (b, (p, a), f) ↦ (e.symm (e b - e a), (p, a), f)
      left_inv := fun (b, (p, a), f) ↦ by simp
      right_inv := fun (b, (p, a), f) ↦ by simp }
  have hS3 : (Matrix.of fun (q' q : AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ↦
      if q'.1 = e.symm (e q.1 + e q.2.1.2) ∧ q'.2.1.1 = q.2.1.1 ∧ q'.2.1.2 = q.2.1.2 ∧
          q'.2.2 = q.2.2 then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup _ ℂ := by
    convert permMatrix_mem_unitaryGroup π3 using 1
    ext ⟨b', ⟨p', a'⟩, f'⟩ ⟨b, ⟨p, a⟩, f⟩
    simp [π3, Prod.mk.injEq, and_assoc]
  have hS4 : ((1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
      (U_PE ⊗ₖ (1 : Matrix Bool Bool ℂ))) ∈ Matrix.unitaryGroup _ ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (kronecker_mem_unitaryGroup hU_PE (Submonoid.one_mem _))
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hS4 hS3) hS2) hS1

/-- Applying `purificationUnitary K k U_PE s₀` to `|s₀, ((p₀, s₀), false)⟩` produces `|φ₂⟩`
identically. -/
theorem purificationUnitary_prepares_phi2 {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ)
    (p₀ : P) (s₀ : AllKSubsets n k) :
    (purificationUnitary K k U_PE s₀).toEuclideanLin
      (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))) =
    phi2State K k U_PE p₀ := by
  classical
  have : Nonempty (AllKSubsets n k) := ⟨s₀⟩
  have hcard : Fintype.card (AllKSubsets n k) = Nat.choose n (k + 1) :=
    fintype_card_allKSubsets n k
  have : NeZero (Nat.choose n (k + 1)) := ⟨by rw [← hcard]; exact Fintype.card_ne_zero⟩
  let e := idxEquivZMod s₀
  ext ⟨b, ⟨p, a⟩, f⟩
  change (purificationUnitary K k U_PE s₀ *ᵥ
    (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))).ofLp) (b, ((p, a), f)) =
    (phi2State K k U_PE p₀).ofLp (b, ((p, a), f))
  unfold purificationUnitary
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- Stage 1 output
  have h1 : ∀ q : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
      (((1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
        (((1 : Matrix P P ℂ) ⊗ₖ Matrix.reindex e.symm e.symm
          (Cslib.Quantum.qft (Nat.choose n (k + 1)) : Matrix _ _ ℂ)) ⊗ₖ
          (1 : Matrix Bool Bool ℂ))) *ᵥ
        (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))).ofLp) q =
      if q.1 = s₀ ∧ q.2.1.1 = p₀ ∧ q.2.2 = false then
        (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ)
      else 0 := by
    intro ⟨b₁, ⟨p₁, a₁⟩, f₁⟩
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [idxEquivZMod_base s₀, Cslib.Quantum.qft_apply_eq_exp (e a₁) 0]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_div,
      ← Complex.ofReal_inv]
    by_cases hb : b₁ = s₀ <;> by_cases hp : p₁ = p₀ <;> by_cases hf : f₁ = false <;>
      simp [hb, hp, hf]
  -- Stage 2 output: flips `f` by `decide (a ∈ S_k)`
  have h1_fun := funext h1
  have h2 : ∀ q : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
      ((Matrix.of fun (q' q₁ : AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ↦
          if q'.1 = q₁.1 ∧ q'.2.1.1 = q₁.2.1.1 ∧ q'.2.1.2 = q₁.2.1.2 ∧
              q'.2.2 = (q₁.2.2 ^^ decide (q₁.2.1.2.1 ∈ kSimplices K k)) then (1 : ℂ) else 0) *ᵥ
        (((1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
          (((1 : Matrix P P ℂ) ⊗ₖ Matrix.reindex e.symm e.symm
            (Cslib.Quantum.qft (Nat.choose n (k + 1)) : Matrix _ _ ℂ)) ⊗ₖ
            (1 : Matrix Bool Bool ℂ))) *ᵥ
          (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))).ofLp)) q =
      if q.1 = s₀ ∧ q.2.1.1 = p₀ ∧ q.2.2 = decide (q.2.1.2.1 ∈ kSimplices K k) then
        (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ)
      else 0 := by
    intro ⟨b₁, ⟨p₁, a₁⟩, f₁⟩
    rw [h1_fun]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hterm : ∀ r : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
        (if b₁ = r.1 ∧ p₁ = r.2.1.1 ∧ a₁ = r.2.1.2 ∧
            f₁ = (r.2.2 ^^ decide (r.2.1.2.1 ∈ kSimplices K k)) then (1 : ℂ) else 0) *
          (if r.1 = s₀ ∧ r.2.1.1 = p₀ ∧ r.2.2 = false then
            (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) else 0) =
        if r = (s₀, ((p₀, a₁), false)) then
          if b₁ = s₀ ∧ p₁ = p₀ ∧ f₁ = decide (a₁.1 ∈ kSimplices K k) then
            (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ)
          else 0
        else 0 := by
      intro ⟨rb, ⟨rp, ra⟩, rf⟩
      by_cases hr : (rb, ((rp, ra), rf)) = (s₀, ((p₀, a₁), false))
      · rcases Prod.mk.inj hr with ⟨hrb, h2'⟩
        rcases Prod.mk.inj h2' with ⟨h3', hrf⟩
        rcases Prod.mk.inj h3' with ⟨hrp, hra⟩
        rw [hrb, hrp, hra, hrf]
        simp only [↓reduceIte, Bool.false_xor, and_true]
        by_cases hcond : b₁ = s₀ ∧ p₁ = p₀ ∧ f₁ = decide (a₁.1 ∈ kSimplices K k)
        · rcases hcond with ⟨rfl, rfl, rfl⟩; simp
        · simp [hcond]
      · simp only [hr, ↓reduceIte]
        by_cases hcond : rb = s₀ ∧ rp = p₀ ∧ rf = false
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          have hne : a₁ ≠ ra := fun h ↦ hr (by subst h; rfl)
          simp [hne]
        · simp [hcond]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Stage 3 output: copies `a` into `b` (`e.symm (0 + e a) = a`)
  have h2_fun := funext h2
  have h3 : ∀ q : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
      ((Matrix.of fun (q' q₁ : AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ↦
          if q'.1 = e.symm (e q₁.1 + e q₁.2.1.2) ∧ q'.2.1.1 = q₁.2.1.1 ∧ q'.2.1.2 = q₁.2.1.2 ∧
              q'.2.2 = q₁.2.2 then (1 : ℂ) else 0) *ᵥ
        ((Matrix.of fun (q' q₁ : AllKSubsets n k × ((P × AllKSubsets n k) × Bool)) ↦
            if q'.1 = q₁.1 ∧ q'.2.1.1 = q₁.2.1.1 ∧ q'.2.1.2 = q₁.2.1.2 ∧
                q'.2.2 = (q₁.2.2 ^^ decide (q₁.2.1.2.1 ∈ kSimplices K k)) then (1 : ℂ) else 0) *ᵥ
          (((1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ) ⊗ₖ
            (((1 : Matrix P P ℂ) ⊗ₖ Matrix.reindex e.symm e.symm
              (Cslib.Quantum.qft (Nat.choose n (k + 1)) : Matrix _ _ ℂ)) ⊗ₖ
              (1 : Matrix Bool Bool ℂ))) *ᵥ
            (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))).ofLp))) q =
      if q.1 = q.2.1.2 ∧ q.2.1.1 = p₀ ∧ q.2.2 = decide (q.2.1.2.1 ∈ kSimplices K k) then
        (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ)
      else 0 := by
    intro ⟨b₁, ⟨p₁, a₁⟩, f₁⟩
    rw [h2_fun]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hterm : ∀ r : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
        (if b₁ = e.symm (e r.1 + e r.2.1.2) ∧ p₁ = r.2.1.1 ∧ a₁ = r.2.1.2 ∧ f₁ = r.2.2 then
            (1 : ℂ) else 0) *
          (if r.1 = s₀ ∧ r.2.1.1 = p₀ ∧ r.2.2 = decide (r.2.1.2.1 ∈ kSimplices K k) then
            (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) else 0) =
        if r = (s₀, ((p₀, a₁), decide (a₁.1 ∈ kSimplices K k))) then
          if b₁ = a₁ ∧ p₁ = p₀ ∧ f₁ = decide (a₁.1 ∈ kSimplices K k) then
            (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ)
          else 0
        else 0 := by
      intro ⟨rb, ⟨rp, ra⟩, rf⟩
      by_cases hr : (rb, ((rp, ra), rf)) = (s₀, ((p₀, a₁), decide (a₁.1 ∈ kSimplices K k)))
      · rcases Prod.mk.inj hr with ⟨hrb, h2'⟩
        rcases Prod.mk.inj h2' with ⟨h3', hrf⟩
        rcases Prod.mk.inj h3' with ⟨hrp, hra⟩
        rw [hrb, hrp, hra, hrf]
        have he0 : e.symm (e s₀ + e a₁) = a₁ := by
          simp [e, idxEquivZMod_base]
        simp only [↓reduceIte, he0, and_true]
        by_cases hcond : b₁ = a₁ ∧ p₁ = p₀ ∧ f₁ = decide (a₁.1 ∈ kSimplices K k)
        · rcases hcond with ⟨rfl, rfl, rfl⟩; simp
        · simp [hcond]
      · simp only [hr, ↓reduceIte]
        by_cases hcond : rb = s₀ ∧ rp = p₀ ∧ rf = decide (ra.1 ∈ kSimplices K k)
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          have hne : a₁ ≠ ra := fun h ↦ hr (by subst h; rfl)
          simp [hne]
        · simp [hcond]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Stage 4 output: applies `I_B ⊗ U_PE ⊗ I_F`
  have h3_fun := funext h3
  rw [h3_fun]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hterm4 : ∀ r : AllKSubsets n k × ((P × AllKSubsets n k) × Bool),
      ((if b = r.1 then (1 : ℂ) else 0) *
        (U_PE (p, a) r.2.1 * (if f = r.2.2 then 1 else 0))) *
        (if r.1 = r.2.1.2 ∧ r.2.1.1 = p₀ ∧ r.2.2 = decide (r.2.1.2.1 ∈ kSimplices K k) then
          (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) else 0) =
      if r = (b, ((p₀, b), decide (b.1 ∈ kSimplices K k))) then
        (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) *
          (U_PE (p, a) (p₀, b) * (if f = decide (b.1 ∈ kSimplices K k) then 1 else 0))
      else 0 := by
    intro ⟨rb, ⟨rp, ra⟩, rf⟩
    by_cases hr : (rb, ((rp, ra), rf)) = (b, ((p₀, b), decide (b.1 ∈ kSimplices K k)))
    · rcases Prod.mk.inj hr with ⟨hrb, h2'⟩
      rcases Prod.mk.inj h2' with ⟨h3', hrf⟩
      rcases Prod.mk.inj h3' with ⟨hrp, hra⟩
      rw [hrb, hrp, hra, hrf]
      simp [mul_comm]
    · simp only [hr, ↓reduceIte]
      by_cases hcond : rb = ra ∧ rp = p₀ ∧ rf = decide (ra.1 ∈ kSimplices K k)
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        have hne : b ≠ rb := fun h ↦ hr (by subst h; rfl)
        simp [hne]
      · simp [hcond]
  simp only [hterm4, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Compare with `phi2State` evaluated at `(b, ((p, a), f))`
  unfold phi2State
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  congr 1
  have hsum_phi2 : ∀ s : AllKSubsets n k,
      (if b = s then (1 : ℂ) else 0) *
        ((U_PE.toEuclideanLin (Cslib.Quantum.ket (p₀, s))).ofLp (p, a) *
          (if f = decide (s.1 ∈ kSimplices K k) then 1 else 0)) =
      if s = b then
        U_PE (p, a) (p₀, b) * (if f = decide (b.1 ∈ kSimplices K k) then 1 else 0)
      else 0 := by
    intro s
    by_cases hs : s = b
    · subst hs
      simp only [↓reduceIte, one_mul]
      congr 1
      change (U_PE *ᵥ (Cslib.Quantum.ket (p₀, s)).ofLp) (p, a) = U_PE (p, a) (p₀, s)
      simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hs' : b ≠ s := Ne.symm hs
      simp [hs, hs']
  simp only [hsum_phi2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The reduced density matrix `ρ = Tr_B |φ₂⟩⟨φ₂|` on `(P × AllKSubsets n k) × Bool`
(`main.tex:122`). -/
noncomputable def rhoState {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) :
    Matrix ((P × AllKSubsets n k) × Bool) ((P × AllKSubsets n k) × Bool) ℂ :=
  Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (phi2State K k U_PE p₀))

/-- Tracing out `B` after `purificationUnitary K k U_PE s₀` yields `rhoState K k U_PE p₀`. -/
theorem partialTraceLeft_pureState_purificationUnitary {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) (s₀ : AllKSubsets n k) :
    Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState
      ((purificationUnitary K k U_PE s₀).toEuclideanLin
        (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))))) = rhoState K k U_PE p₀ := by
  rw [purificationUnitary_prepares_phi2]; rfl

/-- **Equation (`eqn: rho`, `main.tex:122`)**: tracing out register `B` from `|φ₂⟩⟨φ₂|` eliminates
cross-terms between distinct simplices `s` and yields the exact mixture
`ρ = C_{k,n}⁻¹ ∑_s (U_PE |p₀, s⟩⟨p₀, s| U_PE†) ⊗ |1_{s ∈ S_k}⟩⟨1_{s ∈ S_k}|`. -/
theorem rhoState_eq {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) :
    rhoState K k U_PE p₀ =
      (((Nat.choose n (k + 1) : ℂ)⁻¹)) •
        ∑ s : AllKSubsets n k,
          (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s)) * U_PEᴴ) ⊗ₖ
            Cslib.Quantum.pureState (Cslib.Quantum.ket (decide (s.1 ∈ kSimplices K k))) := by
  classical
  ext ⟨q₁, f₁⟩ ⟨q₂, f₂⟩
  simp only [rhoState, Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hphi2_val : ∀ (b : AllKSubsets n k) (q : P × AllKSubsets n k) (f : Bool),
      (phi2State K k U_PE p₀).ofLp (b, (q, f)) =
      (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) *
        (U_PE q (p₀, b) * (if f = decide (b.1 ∈ kSimplices K k) then 1 else 0)) := by
    intro b q f
    unfold phi2State
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    congr 1
    have hterm : ∀ s : AllKSubsets n k,
        (if b = s then (1 : ℂ) else 0) *
          ((U_PE.toEuclideanLin (Cslib.Quantum.ket (p₀, s))).ofLp q *
            (if f = decide (s.1 ∈ kSimplices K k) then 1 else 0)) =
        if s = b then
          U_PE q (p₀, b) * (if f = decide (b.1 ∈ kSimplices K k) then 1 else 0)
        else 0 := by
      intro s
      by_cases hs : s = b
      · subst hs
        simp only [↓reduceIte, one_mul]
        congr 1
        change (U_PE *ᵥ (Cslib.Quantum.ket (p₀, s)).ofLp) q = U_PE q (p₀, s)
        simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have hs' : b ≠ s := Ne.symm hs
        simp [hs, hs']
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hphi2_val]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsq : (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) *
      star (((Real.sqrt (Nat.choose n (k + 1)))⁻¹ : ℝ) : ℂ) =
      ((Nat.choose n (k + 1) : ℂ)⁻¹) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact Cslib.Quantum.sqrt_inv_mul_sqrt_inv (Nat.choose n (k + 1))
  have hconj_s : (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s)) * U_PEᴴ) q₁ q₂ =
      U_PE q₁ (p₀, s) * star (U_PE q₂ (p₀, s)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply,
      Cslib.Quantum.ket_apply]
    have hinner : ∀ r : P × AllKSubsets n k,
        (∑ r' : P × AllKSubsets n k, U_PE q₁ r' *
          ((if r' = (p₀, s) then (1 : ℂ) else 0) * star (if r = (p₀, s) then 1 else 0))) *
          star (U_PE q₂ r) =
        if r = (p₀, s) then U_PE q₁ (p₀, s) * star (U_PE q₂ (p₀, s)) else 0 := by
      intro r
      by_cases hr : r = (p₀, s)
      · subst hr
        simp only [↓reduceIte, star_one, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
      · simp [hr]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hconj_s]
  simp only [Cslib.Quantum.ket_apply, star_mul']
  rw [← hsq]
  ring

/-- `rhoState K k U_PE p₀` is a valid density matrix whenever `C_{k,n} > 0`
(`Nonempty (AllKSubsets n k)`) and `U_PE` is unitary. -/
theorem isDensityMatrix_rhoState {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ}
    (hU_PE : U_PE ∈ Matrix.unitaryGroup (P × AllKSubsets n k) ℂ)
    (p₀ : P) (s₀ : AllKSubsets n k) :
    Cslib.Quantum.IsDensityMatrix (rhoState K k U_PE p₀) := by
  have hprep := purificationUnitary_prepares_phi2 K k U_PE p₀ s₀
  have hunit := purificationUnitary_mem_unitaryGroup K k hU_PE s₀
  have hnorm : ‖phi2State K k U_PE p₀‖ = 1 := by
    let Uu : Matrix.unitaryGroup _ ℂ := ⟨purificationUnitary K k U_PE s₀, hunit⟩
    have h : phi2State K k U_PE p₀ =
        Cslib.Quantum.unitaryEquiv Uu (Cslib.Quantum.ket (s₀, ((p₀, s₀), false))) := by
      rw [← hprep]; ext q; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
    rw [h, (Cslib.Quantum.unitaryEquiv Uu).norm_map, Cslib.Quantum.norm_ket]
  exact (Cslib.Quantum.isDensityMatrix_pureState hnorm).partialTraceLeft

/-- Application of **Lemma 1** (`lemma_improveddme`) to `rhoState`: `gslwBlockEncoding` applied to
`purificationUnitary K k U_PE s₀` gives an exact unitary block encoding of
`rhoState K k U_PE p₀`. -/
theorem rhoState_has_blockEncoding {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ}
    (hU_PE : U_PE ∈ Matrix.unitaryGroup (P × AllKSubsets n k) ℂ)
    (p₀ : P) (s₀ : AllKSubsets n k) :
    IsBlockEncoding (gslwBlockEncoding (purificationUnitary K k U_PE s₀))
      (s₀, ((p₀, s₀), false)) (rhoState K k U_PE p₀) := by
  have h := lemma_improveddme (purificationUnitary K k U_PE s₀)
    (purificationUnitary_mem_unitaryGroup K k hU_PE s₀) s₀ ((p₀, s₀), false)
  rwa [purificationUnitary_prepares_phi2] at h

/-! ### Trace Identity (`main.tex:151–156`) and `2 × 2` Linear System (`eqn: 14`) -/

/-- The unnormalized non-simplex zero-phase trace `p_1` defined in `main.tex:155`:
`p_1 = Tr((|p₀⟩⟨p₀| ⊗ I_A) · ∑_{s ∉ S_k} U_PE |p₀, s⟩⟨p₀, s| U_PE†)`. -/
noncomputable def nonSimplexZeroPhaseTrace {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    (U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ) (p₀ : P) : ℂ := by
  classical
  exact ((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
      (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) *
    ∑ s : NonKSimplex K k,
      U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s.1)) * U_PEᴴ).trace

/-- **Trace Identity (`main.tex:151–153`)**: for any `2 × 2` matrix `M : Matrix Bool Bool ℂ` and
any exact zero-eigenvalue-resolving `U_PE`,
`Tr(((|p₀⟩⟨p₀| ⊗ I_A) ⊗ M) · ρ) =
  β_k(K) · Tr(M |1⟩⟨1|) / C_{k,n} + p_1 · Tr(M |0⟩⟨0|) / C_{k,n}`. -/
theorem trace_obs_mul_rhoState {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE K k U_PE p₀)
    (M : Matrix Bool Bool ℂ) :
    (((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
        (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) ⊗ₖ M) *
      rhoState K k U_PE p₀).trace =
    (bettiNumber K k : ℂ) * ((M * Cslib.Quantum.pureState (Cslib.Quantum.ket true)).trace /
        (Nat.choose n (k + 1) : ℂ)) +
      nonSimplexZeroPhaseTrace K k U_PE p₀ *
        ((M * Cslib.Quantum.pureState (Cslib.Quantum.ket false)).trace /
          (Nat.choose n (k + 1) : ℂ)) := by
  classical
  set Proj : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ :=
    Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
      (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)
  rw [rhoState_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  -- Split the sum over `AllKSubsets n k` into `KSimplex K k` and `NonKSimplex K k`
  have hsplit : (∑ s : AllKSubsets n k,
      ((Proj ⊗ₖ M) * ((U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s)) * U_PEᴴ) ⊗ₖ
        Cslib.Quantum.pureState (Cslib.Quantum.ket (decide (s.1 ∈ kSimplices K k))))).trace) =
      (∑ s : KSimplex K k,
        (Proj * (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, kSimplexToAll K k s)) *
          U_PEᴴ)).trace) * (M * Cslib.Quantum.pureState (Cslib.Quantum.ket true)).trace +
      (∑ s : NonKSimplex K k,
        (Proj * (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s.1)) *
          U_PEᴴ)).trace) * (M * Cslib.Quantum.pureState (Cslib.Quantum.ket false)).trace := by
    rw [← Equiv.sum_comp (allKSubsetsEquivSum K k).symm, Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : ((allKSubsetsEquivSum K k).symm (Sum.inl s)) = kSimplexToAll K k s := rfl
      have hmem : s.1 ∈ kSimplices K k := (mem_kSimplices_iff_simplexOfCard K k s.1).mpr s.2
      rw [hs, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      simp [kSimplexToAll, hmem]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : ((allKSubsetsEquivSum K k).symm (Sum.inr s)) = s.1 := rfl
      rw [hs, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
      simp [s.2]
  rw [hsplit]
  have hleft_sum : (∑ s : KSimplex K k,
      (Proj * (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, kSimplexToAll K k s)) *
        U_PEᴴ)).trace) = (bettiNumber K k : ℂ) := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum]
    have hrewrite : ∀ s : KSimplex K k,
        Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, kSimplexToAll K k s)) =
        Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
          Cslib.Quantum.pureState (Cslib.Quantum.ket (kSimplexToAll K k s)) := by
      intro s
      ext ⟨p₁, s₁⟩ ⟨p₂, s₂⟩
      simp only [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, Matrix.kroneckerMap_apply]
      by_cases h1 : p₁ = p₀ <;> by_cases h2 : p₂ = p₀ <;>
        by_cases h3 : s₁ = kSimplexToAll K k s <;> by_cases h4 : s₂ = kSimplexToAll K k s <;>
        simp [h1, h2, h3, h4]
    simp_rw [hrewrite]
    exact sum_zeroPhase_trace_kSimplices_eq_betti K k hPE
  have hright_sum : (∑ s : NonKSimplex K k,
      (Proj * (U_PE * Cslib.Quantum.pureState (Cslib.Quantum.ket (p₀, s.1)) *
        U_PEᴴ)).trace) = nonSimplexZeroPhaseTrace K k U_PE p₀ := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum]
    rfl
  rw [hleft_sum, hright_sum]
  ring

/-- The unscaled `2 × 2` coefficient matrix `M_coeff` (`main.tex:273–276`) determined by two
`2 × 2` observable matrices `M₁, M₂`: row `i` is `[Tr(M_i |1⟩⟨1|), Tr(M_i |0⟩⟨0|)]`. -/
noncomputable def coeffMatrix (M₁ M₂ : Matrix Bool Bool ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (M₁ * Cslib.Quantum.pureState (Cslib.Quantum.ket true)).trace
    | 0, 1 => (M₁ * Cslib.Quantum.pureState (Cslib.Quantum.ket false)).trace
    | 1, 0 => (M₂ * Cslib.Quantum.pureState (Cslib.Quantum.ket true)).trace
    | 1, 1 => (M₂ * Cslib.Quantum.pureState (Cslib.Quantum.ket false)).trace

/-- The scaled `2 × 2` linear-system matrix `A = C_{k,n}⁻¹ • M_coeff`
(`main.tex:166–169, 224–228`). -/
noncomputable def bettiSystemMatrix (n k : ℕ) (M₁ M₂ : Matrix Bool Bool ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((Nat.choose n (k + 1) : ℝ)⁻¹ : ℝ) : ℂ) • coeffMatrix M₁ M₂

/-- `Matrix.toEuclideanCLM` maps `bettiSystemMatrix n k M₁ M₂` to `C_{k,n}⁻¹ • toEuclideanCLM M`. -/
theorem toEuclideanCLM_bettiSystemMatrix (n k : ℕ) (M₁ M₂ : Matrix Bool Bool ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (bettiSystemMatrix n k M₁ M₂) =
      (((Nat.choose n (k + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂) := by
  unfold bettiSystemMatrix
  rw [map_smul]

/-- For the canonical Hermitian projectors `M₁ = |1⟩⟨1| = diagTwoMatrix 0 1` and
`M₂ = |0⟩⟨0| = diagTwoMatrix 1 0`, `coeffMatrix M₁ M₂ = 1` (the `2 × 2` identity matrix). -/
theorem coeffMatrix_canonical_eq_one :
    coeffMatrix (diagTwoMatrix 0 1) (diagTwoMatrix 1 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coeffMatrix, diagTwoMatrix_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]

/-- **Equation (`eqn: 14`, `main.tex:165–181`)**: the exact `2 × 2` linear system
`A *ᵥ ![β_k, p_1] = ![b_1, b_2]`. -/
theorem betti_linear_system_eq {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE K k U_PE p₀)
    (M₁ M₂ : Matrix Bool Bool ℂ) :
    let b (M : Matrix Bool Bool ℂ) : ℂ :=
      (((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
          (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) ⊗ₖ M) *
        rhoState K k U_PE p₀).trace
    Matrix.toEuclideanCLM (𝕜 := ℂ) (bettiSystemMatrix n k M₁ M₂)
      (WithLp.toLp 2 ![(bettiNumber K k : ℂ), nonSimplexZeroPhaseTrace K k U_PE p₀]) =
    WithLp.toLp 2 ![b M₁, b M₂] := by
  intro b
  ext i
  change (bettiSystemMatrix n k M₁ M₂ *ᵥ ![(bettiNumber K k : ℂ),
    nonSimplexZeroPhaseTrace K k U_PE p₀]) i = ![b M₁, b M₂] i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bettiSystemMatrix, coeffMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [show b M₁ = _ from trace_obs_mul_rhoState K k hPE M₁]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bettiSystemMatrix, coeffMatrix,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [show b M₂ = _ from trace_obs_mul_rhoState K k hPE M₂]
    ring

/-- **Rescaled Normalized-Betti Linear System (`main.tex:273–287`)**:
`M_coeff *ᵥ ![β_k / C_{k,n}, p_1 / C_{k,n}] = ![b_1, b_2]`. -/
theorem normalized_betti_linear_system_eq {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    {P : Type*} [Fintype P] [DecidableEq P]
    {U_PE : Matrix (P × AllKSubsets n k) (P × AllKSubsets n k) ℂ} {p₀ : P}
    (hPE : IsZeroEigenResolventPE K k U_PE p₀)
    (M₁ M₂ : Matrix Bool Bool ℂ) :
    let b (M : Matrix Bool Bool ℂ) : ℂ :=
      (((Cslib.Quantum.pureState (Cslib.Quantum.ket p₀) ⊗ₖ
          (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) ⊗ₖ M) *
        rhoState K k U_PE p₀).trace
    Matrix.toEuclideanCLM (𝕜 := ℂ) (coeffMatrix M₁ M₂)
      (WithLp.toLp 2 ![(bettiNumber K k : ℂ) / (Nat.choose n (k + 1) : ℂ),
        nonSimplexZeroPhaseTrace K k U_PE p₀ / (Nat.choose n (k + 1) : ℂ)]) =
    WithLp.toLp 2 ![b M₁, b M₂] := by
  intro b
  ext i
  change (coeffMatrix M₁ M₂ *ᵥ ![(bettiNumber K k : ℂ) / (Nat.choose n (k + 1) : ℂ),
    nonSimplexZeroPhaseTrace K k U_PE p₀ / (Nat.choose n (k + 1) : ℂ)]) i = ![b M₁, b M₂] i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coeffMatrix, Matrix.of_apply,
      Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show b M₁ = _ from trace_obs_mul_rhoState K k hPE M₁]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coeffMatrix, Matrix.of_apply,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show b M₂ = _ from trace_obs_mul_rhoState K k hPE M₂]
    ring

/-! ### Formal Refutation of the Complement-Graph Claim (`main.tex:245–250` & Abstract) -/

/-- **Refutation 1 (Simplicial Level, `main.tex:245–250`)**: For `k = 2` on `n = 3` vertices with
the 1-edge graph `G = singleEdgeThreeGraph`, the set of non-2-simplices
`allKSubsets 3 2 \ kSimplices (cliqueComplex G) 2` is nonempty (contains `{0, 1, 2}`), whereas the
complement graph `Gᶜ` (the path `P_3`) has no triangles (`kSimplices (cliqueComplex Gᶜ) 2 = ∅`).
Thus non-`k`-simplices of `G` do not in general form the `k`-simplices of `Gᶜ`. -/
theorem complement_nonSimplices_ne_complGraph_simplices :
    allKSubsets 3 2 \ kSimplices (cliqueComplex singleEdgeThreeGraph) 2 ≠
      kSimplices (cliqueComplex singleEdgeThreeGraphᶜ) 2 := by
  rw [kSimplices_singleEdgeThree_compl_two]
  intro h
  have hmem : (Finset.univ : Finset (Fin 3)) ∈
      allKSubsets 3 2 \ kSimplices (cliqueComplex singleEdgeThreeGraph) 2 := by
    rw [Finset.mem_sdiff, mem_allKSubsets, mem_kSimplices, mem_cliqueComplex_iff]
    refine ⟨by decide, ?_⟩
    rintro ⟨_, _, hclq⟩
    have hadj : singleEdgeThreeGraph.Adj 0 2 := hclq (by simp) (by simp) (by decide)
    rw [singleEdgeThreeGraph_adj_iff] at hadj
    simp at hadj
  rw [h] at hmem
  exact Finset.notMem_empty _ hmem

/-- For `idealPhaseEstimationUnitary K k` (which acts trivially on `S_kᶜ` where the ambient Hodge
Laplacian `ambientHodgeMatrix K k` vanishes), the quantity `p_1` equals the number of non-simplices
`C_{k,n} - |S_k|` rather than any homology dimension of the complement graph. -/
theorem p1_eq_card_compl_of_idealPE {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (k : ℕ) :
    nonSimplexZeroPhaseTrace K k (idealPhaseEstimationUnitary K k) false =
      ((Nat.choose n (k + 1) - (kSimplices K k).card : ℕ) : ℂ) := by
  classical
  unfold nonSimplexZeroPhaseTrace
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ s : NonKSimplex K k,
      ((Cslib.Quantum.pureState (Cslib.Quantum.ket false) ⊗ₖ
          (1 : Matrix (AllKSubsets n k) (AllKSubsets n k) ℂ)) *
        (idealPhaseEstimationUnitary K k *
          Cslib.Quantum.pureState (Cslib.Quantum.ket (false, s.1)) *
          (idealPhaseEstimationUnitary K k)ᴴ)).trace = 1 := by
    intro s
    have hkron : Cslib.Quantum.pureState (Cslib.Quantum.ket (false, s.1)) =
        Cslib.Quantum.pureState (Cslib.Quantum.ket false) ⊗ₖ
          Cslib.Quantum.pureState (Cslib.Quantum.ket s.1) := by
      ext ⟨p₁, a₁⟩ ⟨p₂, a₂⟩
      simp only [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, Matrix.kroneckerMap_apply]
      cases p₁ <;> cases p₂ <;> by_cases h1 : a₁ = s.1 <;> by_cases h2 : a₂ = s.1 <;>
        simp [h1, h2]
    rw [hkron, trace_proj_conj_pureState, Cslib.Quantum.prodState_ket,
      idealPhaseEstimationUnitary_apply_not_mem K k s.2, Cslib.Quantum.measureProb_ket]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_sum : Fintype.card (KSimplex K k) + Fintype.card (NonKSimplex K k) =
      Nat.choose n (k + 1) := by
    rw [← Fintype.card_sum, ← Fintype.card_congr (allKSubsetsEquivSum K k),
      fintype_card_allKSubsets]
  have hcard_K : Fintype.card (KSimplex K k) = (kSimplices K k).card := by
    rw [Fintype.card_coe]
    congr 1
    ext s
    exact (mem_kSimplices_iff_simplexOfCard K k s).symm
  have hcard_non : Fintype.card (NonKSimplex K k) =
    Nat.choose n (k + 1) - (kSimplices K k).card := by
    omega
  rw [hcard_non]

/-- **Refutation 2 (Even at `k = 1`, `main.tex:245–250`)**: Even for `k = 1`, where non-edges of
`G` do equal the edges of the complement graph `Gᶜ`, for `G = singleEdgeThreeGraph` on `3` vertices
with `idealPhaseEstimationUnitary`, we have `p_1 = 2` (`= C_{1,3} - |S_1(G)|`), whereas
`β_1(Gᶜ) = 0` (since `Gᶜ` is the 2-edge tree `P_3`). Hence `p_1 ≠ β_1(Gᶜ)`. -/
theorem p1_ne_bettiNumber_complement_graph :
    nonSimplexZeroPhaseTrace (cliqueComplex singleEdgeThreeGraph) 1
        (idealPhaseEstimationUnitary (cliqueComplex singleEdgeThreeGraph) 1) false ≠
      (bettiNumber (cliqueComplex singleEdgeThreeGraphᶜ) 1 : ℂ) := by
  rw [p1_eq_card_compl_of_idealPE, bettiNumber_singleEdgeThree_compl_one,
    card_kSimplices_singleEdgeThree_one]
  norm_num [Nat.choose]

end Papers.arxiv_2403_04686
