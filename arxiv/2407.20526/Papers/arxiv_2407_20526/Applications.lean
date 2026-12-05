module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqi Zhao, Andrew C. Doherty, Isaac H.
   Kim, "On the energy barrier of hypergraph product codes", arXiv:2407.20526v1,
   https://arxiv.org/abs/2407.20526v1, DOI: https://doi.org/10.1103/PhysRevLett.134.180601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20526.MainTheorem
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Expander Code Applications and Intended-Domain Witnesses

This module proves the applications and intended-domain non-vacuity witnesses for
`arXiv:2407.20526`:

* **Classical Code Expansion & Bipartite Vertex Expanders** (`main.tex:242`): both direct
  `(δ, γ)`-code expansion and `Cslib.Bipartite.IsVertexExpander` (from `CslibFrontier`) imply
  linear classical energy barriers.
* **Quantum Expander Code Application & Joint Non-Vacuity Witness** (`main.tex:235-242`): a
  self-contained first-moment construction of two-sided `(8, 8)`-sparse, `(δ, 4)`-code-expanding
  binary matrices `H : Matrix (Fin N) (Fin N) (ZMod 2)` with `0 < k(H)` and `0 < k(Hᵀ)` yields
  quantum expander hypergraph product codes satisfying every hypothesis of Theorem 2 (`ℕ` and
  `ℕ∞`, CSS and generator sparsity) with macroscopic energy barrier exceeding any prescribed `B`.
* **Toric Code Example** (`main.tex:185-192`, Figure 2): hypergraph product of two `L`-bit
  cyclic repetition codes (`L ≥ 3`) encodes `k = 2` logical qubits with `(4, 2)` CSS sparsity,
  parent classical barrier `Δ(H_rep) = 2`, and quantum energy barrier at most `2`.

## Main definitions

* `Papers.«arxiv-2407.20526».IsCodeExpanding`: `(δ, γ)`-code expansion of a binary parity-check
  matrix.
* `Papers.«arxiv-2407.20526».cyclicRepetitionMatrix`: `L × L` parity-check matrix of the 1D
  cyclic repetition code (Figure 2).

## Main results

* `Papers.«arxiv-2407.20526».ClassicalPath.exists_step_hammingNorm_eq`: discrete
  intermediate-value lemma for Hamming weight along classical paths.
* `Papers.«arxiv-2407.20526».classicalEnergyBarrierENat_ge_of_isCodeExpanding`,
  `Papers.«arxiv-2407.20526».classicalEnergyBarrierENat_ge_of_bipartiteVertexExpander`: expansion
  implies a linear classical energy barrier.
* `Papers.«arxiv-2407.20526».exists_twoSided_sparse_expanding_matrix`: deterministic existence of
  two-sided `(8, 8)`-sparse, `(δ, 4)`-code-expanding binary matrices with positive primal and
  dual code dimensions.
* `Papers.«arxiv-2407.20526».exists_thm2_all_four_nontrivial_witness`: joint intended-domain
  quantum expander witness for Theorem 2 (`main.tex:235-242`).
* `Papers.«arxiv-2407.20526».toricCode_witness`: Figure 2 toric code witness.
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

/-! ### 1. Classical code expansion, bipartite expanders, and quantum expander codes -/

section ExpanderCodes

/-- A binary parity-check matrix `H : Matrix m n (ZMod 2)` is `(δ, γ)`-code-expanding when
`0 < δ`, `0 < γ`, and every vector `x` of Hamming weight at most `δ * |n|` satisfies
`γ * hammingNorm x ≤ hammingNorm (H *ᵥ x)`. -/
def IsCodeExpanding {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n (ZMod 2)) (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ x : n → ZMod 2, (hammingNorm x : ℝ) ≤ δ * (Fintype.card n : ℝ) →
      γ * (hammingNorm x : ℝ) ≤ (hammingNorm (H *ᵥ x) : ℝ)

/-- Discrete intermediate-value property for Hamming weight along a classical path starting at `0`:
for any `k ≤ hammingNorm x`, some step along `r : ClassicalPath 0 x` has Hamming weight `k`. -/
theorem ClassicalPath.exists_step_hammingNorm_eq {ι : Type*} [Fintype ι]
    {x : ι → ZMod 2} (r : ClassicalPath 0 x) {k : ℕ} (hk : k ≤ hammingNorm x) :
    ∃ i : Fin (r.length + 1), hammingNorm (r.step i) = k := by
  classical
  have hex : ∃ n : ℕ, ∃ h : n ≤ r.length, k ≤ hammingNorm (r.step ⟨n, Nat.lt_succ_of_le h⟩) :=
    ⟨r.length, le_rfl, by simpa [r.finish_eq] using hk⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀_le, hn₀_ge⟩ := Nat.find_spec hex
  refine ⟨⟨n₀, Nat.lt_succ_of_le hn₀_le⟩, le_antisymm ?_ hn₀_ge⟩
  by_cases h0 : n₀ = 0
  · have hstep0 : r.step ⟨n₀, Nat.lt_succ_of_le hn₀_le⟩ = 0 := by
      have : (⟨n₀, Nat.lt_succ_of_le hn₀_le⟩ : Fin (r.length + 1)) = 0 := by ext; exact h0
      rw [this, r.start_eq]
    rw [hstep0, hammingNorm_zero]
    exact Nat.zero_le k
  · have hpred_lt : n₀ - 1 < n₀ := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
    have hpred_not := Nat.find_min hex hpred_lt
    have hpred_le : n₀ - 1 ≤ r.length := by omega
    have hprev_lt : hammingNorm (r.step ⟨n₀ - 1, Nat.lt_succ_of_le hpred_le⟩) < k := by
      by_contra hge
      push Not at hge
      exact hpred_not ⟨hpred_le, hge⟩
    let j : Fin r.length := ⟨n₀ - 1, by omega⟩
    have hj_cast : j.castSucc = ⟨n₀ - 1, Nat.lt_succ_of_le hpred_le⟩ := by ext; rfl
    have hj_succ : j.succ = ⟨n₀, Nat.lt_succ_of_le hn₀_le⟩ := by ext; dsimp [j]; omega
    have hstep_dist : hammingDist (r.step j.castSucc) (r.step j.succ) ≤ 1 := r.step_dist j
    have htri : hammingNorm (r.step j.succ) ≤
        hammingNorm (r.step j.castSucc) + hammingDist (r.step j.castSucc) (r.step j.succ) := by
      simpa [hammingDist_zero_left] using
        hammingDist_triangle (0 : ι → ZMod 2) (r.step j.castSucc) (r.step j.succ)
    rw [hj_cast, hj_succ] at htri hstep_dist
    omega

/-- Any `(δ, γ)`-code-expanding parity-check matrix `H : Matrix m n (ZMod 2)` has classical energy
barrier at least `⌈γ * ⌊δ * |n|⌋₊⌉₊` (`main.tex:242`). -/
theorem classicalEnergyBarrierENat_ge_of_isCodeExpanding {m n : Type*} [Fintype m] [Fintype n]
    {H : Matrix m n (ZMod 2)} {δ γ : ℝ} (hexp : IsCodeExpanding H δ γ) :
    ((⌈γ * (⌊δ * (Fintype.card n : ℝ)⌋₊ : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ classicalEnergyBarrierENat H := by
  rw [le_classicalEnergyBarrierENat_iff]
  intro x hx hx0
  refine Nat.cast_le.mpr ?_
  obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq H x
  rw [← hr]
  have hgt : δ * (Fintype.card n : ℝ) < (hammingNorm x : ℝ) := by
    by_contra hle
    push Not at hle
    have hbd := hexp.2.2 x hle
    rw [hx, hammingNorm_zero, Nat.cast_zero] at hbd
    have hw_pos : (0 : ℝ) < hammingNorm x := Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hx0)
    linarith [mul_pos hexp.2.1 hw_pos]
  let k : ℕ := ⌊δ * (Fintype.card n : ℝ)⌋₊
  have hk_le_real : (k : ℝ) ≤ δ * (Fintype.card n : ℝ) :=
    Nat.floor_le (mul_nonneg hexp.1.le (Nat.cast_nonneg _))
  have hk_le : k ≤ hammingNorm x := by
    have : (k : ℝ) < (hammingNorm x : ℝ) := lt_of_le_of_lt hk_le_real hgt
    exact Nat.le_of_lt (Nat.cast_lt.mp this)
  obtain ⟨i, hi⟩ := r.exists_step_hammingNorm_eq hk_le
  have hsyn : γ * (k : ℝ) ≤ (classicalEnergy H (r.step i) : ℝ) := by
    rw [classicalEnergy_eq, ← hi]
    exact hexp.2.2 (r.step i) (by rw [hi]; exact hk_le_real)
  have hceil : ⌈γ * (k : ℝ)⌉₊ ≤ classicalEnergy H (r.step i) := Nat.ceil_le.mpr hsyn
  exact hceil.trans (r.energy_le_maxEnergy H i)

/-- **Bipartite Vertex Expander Bridge** (reusing `Cslib.Bipartite.IsVertexExpander`,
`main.tex:242`): if a `c`-left-bounded bipartite Tanner graph `G : ι → κ → Prop` is a
`(k, α)`-vertex expander with `c < 2 * α`, then its binary parity-check matrix
`H j i = if G i j then 1 else 0` has classical energy barrier at least `⌈(2 * α - c) * k⌉₊`. -/
theorem classicalEnergyBarrierENat_ge_of_bipartiteVertexExpander {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (G : ι → κ → Prop) [DecidableRel G] {c k : ℕ} {α : ℝ}
    (hG : Cslib.Bipartite.IsLeftBounded G c)
    (hE : Cslib.Bipartite.IsVertexExpander G k α) (hα : (c : ℝ) < 2 * α) :
    let H : Matrix κ ι (ZMod 2) := Matrix.of fun j i ↦ if G i j then 1 else 0
    ((⌈(2 * α - (c : ℝ)) * (k : ℝ)⌉₊ : ℕ) : ℕ∞) ≤ classicalEnergyBarrierENat H := by
  classical
  intro H
  have huniq_le : ∀ y : ι → ZMod 2,
      #(Cslib.Bipartite.uniqueNeighbors G (Finset.univ.filter fun i ↦ y i ≠ 0)) ≤
        hammingNorm (H *ᵥ y) := by
    intro y
    rw [hammingNorm]
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Cslib.Bipartite.mem_uniqueNeighbors, Finset.card_eq_one] at hj
    obtain ⟨i₀, hi₀⟩ := hj
    have hi₀_mem : i₀ ∈ (Finset.univ.filter fun i ↦ y i ≠ 0).bipartiteBelow G j := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    rw [Finset.mem_bipartiteBelow, Finset.mem_filter] at hi₀_mem
    have hyi₀ : y i₀ = 1 := by
      have hc : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact hc (y i₀) hi₀_mem.1.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    simp only [H, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀_mem.2, hyi₀]
    · intro i _ hne
      by_cases hy0 : y i = 0
      · simp [hy0]
      · by_cases hadj : G i j
        · have hmem : i ∈ (Finset.univ.filter fun u ↦ y u ≠ 0).bipartiteBelow G j := by
            rw [Finset.mem_bipartiteBelow, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ i, hy0⟩, hadj⟩
          rw [hi₀, Finset.mem_singleton] at hmem
          exact absurd hmem hne
        · simp [hadj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [le_classicalEnergyBarrierENat_iff]
  intro x hx hx0
  refine Nat.cast_le.mpr ?_
  obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq H x
  rw [← hr]
  have hk_le : k ≤ hammingNorm x := by
    by_contra hlt
    push Not at hlt
    have hS_le : #(Finset.univ.filter fun i ↦ x i ≠ 0) ≤ k := by
      rw [← hammingNorm]; omega
    have hpos_wt : (0 : ℝ) < #(Finset.univ.filter fun i ↦ x i ≠ 0) :=
      Nat.cast_pos.mpr (by rw [← hammingNorm]; exact hammingNorm_pos_iff.mpr hx0)
    have hbd := hE.le_card_uniqueNeighbors hG hS_le
    have hle0 : (#(Cslib.Bipartite.uniqueNeighbors G (Finset.univ.filter fun i ↦ x i ≠ 0)) : ℝ) ≤
        0 := by
      have h0 : hammingNorm (H *ᵥ x) = 0 := by rw [hx, hammingNorm_zero]
      exact_mod_cast (huniq_le x).trans_eq h0
    have hprod_pos : 0 < (2 * α - (c : ℝ)) * #(Finset.univ.filter fun i ↦ x i ≠ 0) :=
      mul_pos (sub_pos.mpr hα) hpos_wt
    linarith
  obtain ⟨t, ht⟩ := r.exists_step_hammingNorm_eq hk_le
  have hS_eq : #(Finset.univ.filter fun i ↦ r.step t i ≠ 0) = k := by rwa [← hammingNorm]
  have hbd := hE.le_card_uniqueNeighbors hG hS_eq.le
  rw [hS_eq] at hbd
  have hsyn : (2 * α - (c : ℝ)) * (k : ℝ) ≤ (classicalEnergy H (r.step t) : ℝ) := by
    rw [classicalEnergy_eq]
    exact hbd.trans (Nat.cast_le.mpr (huniq_le (r.step t)))
  exact (Nat.ceil_le.mpr hsyn).trans (r.energy_le_maxEnergy H t)

/-! #### Self-contained probabilistic existence of two-sided 8-regular expanding binary matrices -/

private lemma card_perm_image_subset {N : ℕ} (S T : Finset (Fin N)) :
    (#(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π ⊆ T) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
    ((#T).choose #S : ℝ) / (N.choose #S : ℝ) := by
  classical
  have hfiber : ∀ U ∈ (Finset.univ : Finset (Fin N)).powersetCard #S,
      #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = U) =
        #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = S) := by
    intro U hU
    have hUcard : #U = #S := (Finset.mem_powersetCard.mp hU).2
    let e1 : {x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ U} :=
      Fintype.equivOfCardEq (by simp [hUcard])
    let e2 : {x : Fin N // x ∈ Finset.univ \ S} ≃ {x : Fin N // x ∈ Finset.univ \ U} :=
      Fintype.equivOfCardEq (by simp [hUcard])
    let σ : Equiv.Perm (Fin N) :=
      { toFun := fun x ↦
          if hx : x ∈ S then (e1 ⟨x, hx⟩).1
          else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
        invFun := fun y ↦
          if hy : y ∈ U then (e1.symm ⟨y, hy⟩).1
          else (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
        left_inv := fun x ↦ by
          by_cases hx : x ∈ S
          · have hmem : (e1 ⟨x, hx⟩).1 ∈ U := (e1 ⟨x, hx⟩).2
            simp [hx, hmem]
          · have hnot : (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ U :=
              (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
            simp [hx, hnot]
        right_inv := fun y ↦ by
          by_cases hy : y ∈ U
          · have hmem : (e1.symm ⟨y, hy⟩).1 ∈ S := (e1.symm ⟨y, hy⟩).2
            simp [hy, hmem]
          · have hnot : (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ S :=
              (Finset.mem_sdiff.mp
                (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
            simp [hy, hnot] }
    have hσS : S.image σ = U := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp only [σ, Equiv.coe_fn_mk, hx, ↓reduceDIte]
        exact (e1 ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        simp only [σ, Equiv.coe_fn_mk, (e1.symm ⟨y, hy⟩).2, ↓reduceDIte]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      ext y
      simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hπx : π x ∈ U := hπ ▸ Finset.mem_image_of_mem π hx
        rw [← hσS] at hπx
        obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp hπx
        have : σ⁻¹ (π x) = z := by rw [← hz_eq]; exact σ.symm_apply_apply z
        rwa [this]
      · intro hy
        have hσy : σ y ∈ U := hσS ▸ Finset.mem_image_of_mem σ hy
        rw [← hπ] at hσy
        obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp hσy
        refine ⟨x, hx, ?_⟩
        rw [hx_eq]
        exact σ.symm_apply_apply y
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨σ * τ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hσS]
      ext y
      simp only [Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨τ x, hτ ▸ Finset.mem_image_of_mem τ hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [← hτ] at hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨x, hx, rfl⟩
  let c := #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = S)
  have hc_pos : 0 < c := Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have htot : Fintype.card (Equiv.Perm (Fin N)) = N.choose #S * c := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin N))) =
        ((Finset.univ : Finset (Fin N)).powersetCard #S).biUnion
          (fun U ↦ Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = U) := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_filter, true_iff]
      exact ⟨S.image π, Finset.card_image_of_injective S π.injective, rfl⟩
    rw [← Finset.card_univ, hpart, Finset.card_biUnion]
    · calc ∑ U ∈ (Finset.univ : Finset (Fin N)).powersetCard #S,
            #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = U)
          = ∑ _U ∈ (Finset.univ : Finset (Fin N)).powersetCard #S, c :=
            Finset.sum_congr rfl fun U hU ↦ hfiber U hU
        _ = N.choose #S * c := by simp
    · intro U₁ _ U₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsub : #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π ⊆ T) =
      (#T).choose #S * c := by
    have hpart : (Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π ⊆ T) =
        (T.powersetCard #S).biUnion
          (fun U ↦ Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = U) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · intro hsub
        exact ⟨S.image π, ⟨hsub, Finset.card_image_of_injective S π.injective⟩, rfl⟩
      · rintro ⟨U, ⟨hUT, _⟩, rfl⟩; exact hUT
    rw [hpart, Finset.card_biUnion]
    · calc ∑ U ∈ T.powersetCard #S,
            #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π = U)
          = ∑ _U ∈ T.powersetCard #S, c :=
            Finset.sum_congr rfl fun U hU ↦ hfiber U (Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hU).2⟩)
        _ = (#T).choose #S * c := by simp
    · intro U₁ _ U₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hsub, htot]
  push_cast
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [mul_div_mul_right _ _ hc0]

private lemma choose_div_choose_le_pow {t N s : ℕ} (htN : t ≤ N) (hN : 0 < N) :
    (t.choose s : ℝ) / (N.choose s : ℝ) ≤ ((t : ℝ) / (N : ℝ)) ^ s := by
  by_cases hs : N < s
  · rw [Nat.choose_eq_zero_of_lt hs, Nat.choose_eq_zero_of_lt (lt_of_le_of_lt htN hs)]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · push Not at hs
    have hfac : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hdesc : (t.choose s : ℝ) / (N.choose s : ℝ) =
        (t.descFactorial s : ℝ) / (N.descFactorial s : ℝ) := by
      have h1 : (t.descFactorial s : ℝ) = (s.factorial : ℝ) * (t.choose s : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose t s
      have h2 : (N.descFactorial s : ℝ) = (s.factorial : ℝ) * (N.choose s : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N s
      rw [h1, h2, mul_div_mul_left _ _ hfac.ne']
    rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    push_cast
    rw [← Finset.prod_div_distrib]
    have hstep : ∀ i < s, ((t - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ) ≤ (t : ℝ) / (N : ℝ) := by
      intro i hi_lt
      have hNi_pos : (0 : ℝ) < ((N - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_le_div_iff₀ hNi_pos hN_pos]
      by_cases hti : i ≤ t
      · rw [Nat.cast_sub hti, Nat.cast_sub (by omega : i ≤ N)]
        have hht : (t : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr htN
        nlinarith
      · have hzero : t - i = 0 := by omega
        rw [hzero, Nat.cast_zero, zero_mul]
        positivity
    have hprod_le : ∀ m ≤ s,
        ∏ i ∈ Finset.range m, ((t - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ) ≤
          ((t : ℝ) / (N : ℝ)) ^ m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul (ih (by omega)) (hstep m (by omega)) (by positivity) (by positivity)
    exact hprod_le s le_rfl

private lemma choose_le_exp_div_pow {N k : ℕ} (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have hdesc : N.choose k * k.factorial ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    exact_mod_cast hdesc
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) hmem).trans hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at h2
  have hinv : (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hk_pos k), one_mul]
    rwa [div_le_iff₀ hfac_pos] at h2
  calc (N.choose k : ℝ)
      ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = (N : ℝ) ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg (Nat.cast_nonneg N) k)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; congr 1; ring

private lemma geom_half_sum_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hrec : ∑ i ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ i =
        1 + (1 / 2 : ℝ) * ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    rw [hrec]
    linarith

/-- Self-contained probabilistic existence of a two-sided `(8, 8)`-sparse, `(δ, 4)`-code-expanding
binary matrix `H : Matrix (Fin N) (Fin N) (ZMod 2)` with `0 < k(H)` and `0 < k(Hᵀ)` for all
sufficiently large `N`. -/
theorem exists_twoSided_sparse_expanding_matrix :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∃ H : Matrix (Fin N) (Fin N) (ZMod 2),
          0 < Module.finrank (ZMod 2) H.checkedBy ∧
          0 < Module.finrank (ZMod 2) Hᵀ.checkedBy ∧
          (∀ r : Fin N, hammingNorm (H.row r) ≤ 8) ∧
          (∀ c : Fin N, hammingNorm (H.col c) ≤ 8) ∧
          IsCodeExpanding H δ 4 ∧
          IsCodeExpanding Hᵀ δ 4 := by
  classical
  let C : ℝ := 36 * Real.exp 7
  have hC_pos : 0 < C := by positivity
  have hC_gt1 : 1 < C := by
    have he : (1 : ℝ) < Real.exp 7 := Real.one_lt_exp_iff.mpr (by norm_num)
    dsimp [C]; linarith
  let δ : ℝ := 1 / (100 * C)
  have hδ_pos : 0 < δ := by positivity
  have h6δ_le1 : 6 * δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  let N₀ : ℕ := max 2 (⌈10 * C⌉₊ + 1)
  refine ⟨δ, N₀, hδ_pos, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let Ω := Fin 8 → Equiv.Perm (Fin N)
  let mat : Ω → Matrix (Fin N) (Fin N) (ZMod 2) := fun ω ↦
    Matrix.of fun j i ↦ ∑ r : Fin 8, if ω r i = j then (1 : ZMod 2) else 0
  have hmat_T : ∀ ω : Ω, (mat ω)ᵀ = mat (fun r ↦ (ω r)⁻¹) := by
    intro ω
    ext i j
    simp only [mat, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff : (ω r i = j) ↔ ((ω r)⁻¹ j = i) := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
    simp [hiff]
  have hmat_row : ∀ ω : Ω, ∀ j : Fin N, hammingNorm ((mat ω).row j) ≤ 8 := by
    intro ω j
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun i : Fin N ↦ (mat ω).row j i ≠ 0) ⊆
        Finset.univ.image (fun r : Fin 8 ↦ (ω r)⁻¹ j) := by
      intro i hi
      have hi' : (mat ω).row j i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp only [Matrix.row_apply, mat, Matrix.of_apply] at hi'
      by_contra hnot
      apply hi'
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : ω r i ≠ j := fun heq ↦
        hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by rw [← heq]; simp⟩)
      simp [hne]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hmat_col : ∀ ω : Ω, ∀ i : Fin N, hammingNorm ((mat ω).col i) ≤ 8 := by
    intro ω i
    have hcol : (mat ω).col i = (mat (fun r ↦ (ω r)⁻¹)).row i := by
      rw [← hmat_T]; rfl
    rw [hcol]
    exact hmat_row (fun r ↦ (ω r)⁻¹) i
  have hmat_ones : ∀ ω : Ω, mat ω *ᵥ (fun _ : Fin N ↦ (1 : ZMod 2)) = 0 := by
    intro ω
    ext j
    simp only [mat, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin 8, (∑ i : Fin N, if ω r i = j then (1 : ZMod 2) else 0) = 1 := by
      intro r
      rw [Finset.sum_eq_single ((ω r)⁻¹ j)]
      · simp
      · intro i _ hne
        have : ω r i ≠ j := fun heq ↦ hne (by rw [← heq]; simp)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    decide
  have hcard_Ω : (Fintype.card Ω : ℝ) = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ^ 8 := by
    simp [Ω, Fintype.card_pi, Finset.prod_const]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    rw [hcard_Ω]
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 8
  have hbad_sub :
      (Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) ⊆
      (Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊).biUnion fun s ↦
        ((Finset.univ : Finset (Fin N)).powersetCard s).biUnion fun S ↦
          ((Finset.univ : Finset (Fin N)).powersetCard (6 * s)).biUnion fun T ↦
            Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCodeExpanding, hδ_pos,
      (by norm_num : (0 : ℝ) < 4), true_and, not_forall, not_le] at hω
    obtain ⟨x, hx_le, hx_lt⟩ := hω
    rw [Fintype.card_fin] at hx_le
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hScard : #S = hammingNorm x := rfl
    have hS_pos : 1 ≤ #S := by
      by_contra h0
      have hS0 : #S = 0 := by omega
      rw [← hScard, hS0, Nat.cast_zero, mul_zero] at hx_lt
      exact not_lt.mpr (Nat.cast_nonneg _) hx_lt
    have hS_fl : #S ≤ ⌊δ * (N : ℝ)⌋₊ := Nat.le_floor (hScard ▸ hx_le)
    let R : Finset (Fin N) :=
      S.biUnion fun i ↦ Finset.univ.image fun r : Fin 8 ↦ ω r i
    let U : Finset (Fin N) :=
      R.filter fun j ↦ #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) = 1
    have hU_le : #U ≤ hammingNorm (mat ω *ᵥ x) := by
      rw [hammingNorm]
      refine Finset.card_le_card fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      rw [Finset.card_eq_one] at hj
      obtain ⟨⟨i₀, r₀⟩, hp₀⟩ := hj.2
      have hp₀_mem : (i₀, r₀) ∈
          (S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j := by
        rw [hp₀]; exact Finset.mem_singleton_self _
      rw [Finset.mem_filter, Finset.mem_product] at hp₀_mem
      have hxi₀ : x i₀ = 1 := by
        have hc : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact hc _ (Finset.mem_filter.mp hp₀_mem.1.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      simp only [mat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [hxi₀, mul_one, Finset.sum_eq_single r₀]
        · simp [hp₀_mem.2]
        · intro r _ hne
          by_cases hEq : ω r i₀ = j
          · have hmem : (i₀, r) ∈
                (S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hp₀_mem.1.1, Finset.mem_univ r⟩, hEq⟩
            rw [hp₀, Finset.mem_singleton] at hmem
            exact absurd (Prod.mk.inj hmem).2 hne
          · simp [hEq]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · intro i _ hne
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          have hsum0 : (∑ r : Fin 8, if ω r i = j then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            by_cases hEq : ω r i = j
            · have hmem : (i, r) ∈
                  (S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiS, Finset.mem_univ r⟩, hEq⟩
              rw [hp₀, Finset.mem_singleton] at hmem
              exact absurd (Prod.mk.inj hmem).1 hne
            · simp [hEq]
          rw [hsum0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hdouble : 2 * #R ≤ #U + 8 * #S := by
      have htot_fib :
          ∑ j ∈ R, #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) =
            8 * #S := by
        have h1 := Finset.card_eq_sum_card_fiberwise
          (s := S ×ˢ (Finset.univ : Finset (Fin 8))) (t := R)
          (f := fun p : Fin N × Fin 8 ↦ ω p.2 p.1) (by
            intro ⟨i, r⟩ hp
            simp only [Finset.mem_coe, Finset.mem_product] at hp ⊢
            exact Finset.mem_biUnion.mpr
              ⟨i, hp.1, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
        rw [← h1, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hsplit :
          ∑ j ∈ R, #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) =
            (∑ j ∈ U, #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j)) +
            (∑ j ∈ R \ U,
              #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hU_sum :
          ∑ j ∈ U, #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) =
            #U := by
        calc _ = ∑ _j ∈ U, 1 := Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = #U := by simp
      have hRU_sum :
          2 * #(R \ U) ≤
            ∑ j ∈ R \ U,
              #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) := by
        calc 2 * #(R \ U) = ∑ _j ∈ R \ U, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_sdiff] at hj
        obtain ⟨i, hiS, hj_img⟩ := Finset.mem_biUnion.mp hj.1
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj_img
        have hpos : 1 ≤ #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) :=
          Finset.card_pos.mpr ⟨(i, r),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiS, Finset.mem_univ r⟩, hr⟩⟩
        have hne1 : #((S ×ˢ (Finset.univ : Finset (Fin 8))).filter fun p ↦ ω p.2 p.1 = j) ≠ 1 :=
          fun h1 ↦ hj.2 (Finset.mem_filter.mpr ⟨hj.1, h1⟩)
        omega
      have hcard_sdiff : #(R \ U) = #R - #U :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have hU_le_R : #U ≤ #R := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hR_le : #R ≤ 6 * #S := by
      have hU_lt : #U < 4 * #S := by
        have h1 : (#U : ℝ) ≤ (hammingNorm (mat ω *ᵥ x) : ℝ) := Nat.cast_le.mpr hU_le
        have h2 : (#U : ℝ) < (4 * #S : ℕ) := by
          push_cast; rw [hScard]; linarith
        exact Nat.cast_lt.mp h2
      omega
    have h6S_le_N : 6 * #S ≤ N := by
      have hreal : ((6 * #S : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        have h1 : (#S : ℝ) ≤ δ * (N : ℝ) := hScard ▸ hx_le
        calc (6 : ℝ) * (#S : ℝ) ≤ 6 * (δ * (N : ℝ)) := by nlinarith
          _ = (6 * δ) * (N : ℝ) := by ring
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right h6δ_le1 (Nat.cast_nonneg N)
          _ = (N : ℝ) := one_mul _
      exact Nat.cast_le.mp hreal
    obtain ⟨T, hRT, hTcard⟩ :=
      Finset.exists_superset_card_eq hR_le (by simpa using h6S_le_N)
    refine Finset.mem_biUnion.mpr ⟨#S, Finset.mem_Icc.mpr ⟨hS_pos, hS_fl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨T,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, fun r j hj ↦ ?_⟩
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
    exact hRT (Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩)
  have hprob_bad :
      (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) : ℝ) /
        (Fintype.card Ω : ℝ) < 1 / 2 := by
    have hcard_le :
        (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊,
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
              (#(Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) : ℝ) := by
      have hnat :
          #(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) ≤
          ∑ s ∈ Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊,
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
                #(Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) :=
        (Finset.card_le_card hbad_sub).trans <|
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun s _ ↦
            Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun S _ ↦
              Finset.card_biUnion_le
      exact_mod_cast hnat
    have hdiv_le :
        (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) : ℝ) /
          (Fintype.card Ω : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊, (C * ((s : ℝ) / (N : ℝ))) ^ s := by
      rw [div_le_iff₀ hΩ_pos]
      refine hcard_le.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      obtain ⟨hs1, hsM⟩ := Finset.mem_Icc.mp hs
      have hs_real : (s : ℝ) ≤ δ * (N : ℝ) :=
        (Nat.cast_le.mpr hsM).trans (Nat.floor_le (by positivity))
      have h6s_le_N : 6 * s ≤ N := by
        have : ((6 * s : ℕ) : ℝ) ≤ (N : ℝ) := by
          push_cast
          calc (6 : ℝ) * (s : ℝ) ≤ (6 * δ) * (N : ℝ) := by nlinarith
            _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right h6δ_le1 (Nat.cast_nonneg N)
            _ = (N : ℝ) := one_mul _
        exact Nat.cast_le.mp this
      have hinner :
          ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
          (#(Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) : ℝ) /
            (Fintype.card Ω : ℝ) ≤ ((6 * (s : ℝ)) / (N : ℝ)) ^ (8 * s) := by
        intro S hS T hT
        have hSc : #S = s := (Finset.mem_powersetCard.mp hS).2
        have hTc : #T = 6 * s := (Finset.mem_powersetCard.mp hT).2
        have hpi :
            (Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) =
              Fintype.piFinset fun _ : Fin 8 ↦
                Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ S.image π ⊆ T := by
          ext ω; simp [Ω]
        rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_pow, hcard_Ω, ← div_pow, card_perm_image_subset S T, hSc, hTc]
        have hbase := choose_div_choose_le_pow (t := 6 * s) (N := N) (s := s) h6s_le_N hN_pos
        calc (((6 * s).choose s : ℝ) / (N.choose s : ℝ)) ^ 8
            ≤ ((((6 * s : ℕ) : ℝ) / (N : ℝ)) ^ s) ^ 8 :=
              pow_le_pow_left₀ (by positivity) hbase 8
          _ = ((6 * (s : ℝ)) / (N : ℝ)) ^ (8 * s) := by
              rw [← pow_mul, mul_comm s 8]; push_cast; rfl
      have hsum_term :
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
              (#(Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) : ℝ) ≤
          (N.choose s : ℝ) * (N.choose (6 * s) : ℝ) *
            ((6 * (s : ℝ)) / (N : ℝ)) ^ (8 * s) * (Fintype.card Ω : ℝ) := by
        have hle1 :
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
                (#(Finset.univ.filter fun ω : Ω ↦ ∀ r : Fin 8, S.image (ω r) ⊆ T) : ℝ) ≤
            ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              ∑ _T ∈ (Finset.univ : Finset (Fin N)).powersetCard (6 * s),
                (((6 * (s : ℝ)) / (N : ℝ)) ^ (8 * s) * (Fintype.card Ω : ℝ)) := by
          refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦ ?_
          exact (div_le_iff₀ hΩ_pos).mp (hinner S hS T hT)
        refine hle1.trans_eq ?_
        simp [mul_assoc]
      refine hsum_term.trans (mul_le_mul_of_nonneg_right ?_ hΩ_pos.le)
      have hch1 := choose_le_exp_div_pow (N := N) (k := s) hs1
      have hch2 := choose_le_exp_div_pow (N := N) (k := 6 * s) (by omega)
      have hprod := mul_le_mul_of_nonneg_right
        (mul_le_mul hch1 hch2 (by positivity) (by positivity))
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 6 * (s : ℝ) / (N : ℝ)) (8 * s))
      refine hprod.trans_eq ?_
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hexp7 : (Real.exp 1) ^ 7 = Real.exp 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h6s : ((6 * s : ℕ) : ℝ) = 6 * (s : ℝ) := by push_cast; rfl
      rw [h6s, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      dsimp [C]
      rw [← hexp7]
      field_simp [hs_pos.ne', hN_real.ne']
      ring
    refine hdiv_le.trans_lt ?_
    have hsplit_sum :
        ∑ s ∈ Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊, (C * ((s : ℝ) / (N : ℝ))) ^ s ≤
        C / (N : ℝ) + ∑ s ∈ Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊, (C * ((s : ℝ) / (N : ℝ))) ^ s := by
      by_cases h1 : 1 ≤ ⌊δ * (N : ℝ)⌋₊
      · have hIcc : Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊ = insert 1 (Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp [div_eq_mul_inv]
      · have h0 : ⌊δ * (N : ℝ)⌋₊ = 0 := by omega
        simp only [h0, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
          Finset.Icc_eq_empty_of_lt (by omega : 0 < 2), Finset.sum_empty, add_zero]
        positivity
    have hterm1 : C / (N : ℝ) < 1 / 10 := by
      have hN_gt : 10 * C < (N : ℝ) := by
        have h1 : ⌈10 * C⌉₊ < N := by
          have : ⌈10 * C⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
          omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr h1)
      rw [div_lt_iff₀ hN_real]
      linarith
    have htail : ∑ s ∈ Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊, (C * ((s : ℝ) / (N : ℝ))) ^ s ≤ 1 / 50 := by
      have hterm_le : ∀ s ∈ Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊,
          (C * ((s : ℝ) / (N : ℝ))) ^ s ≤ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (s - 2) := by
        intro s hs
        obtain ⟨hs2, hsM⟩ := Finset.mem_Icc.mp hs
        have hs_le : (s : ℝ) ≤ δ * (N : ℝ) :=
          (Nat.cast_le.mpr hsM).trans (Nat.floor_le (by positivity))
        have hbase : C * ((s : ℝ) / (N : ℝ)) ≤ 1 / 100 := by
          have h1 : (s : ℝ) / (N : ℝ) ≤ δ := (div_le_iff₀ hN_real).mpr hs_le
          calc C * ((s : ℝ) / (N : ℝ)) ≤ C * δ := mul_le_mul_of_nonneg_left h1 hC_pos.le
            _ = 1 / 100 := by dsimp [δ]; field_simp [hC_pos.ne']
        have hpow : (C * ((s : ℝ) / (N : ℝ))) ^ s ≤ (1 / 100 : ℝ) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase s
        refine hpow.trans ?_
        have hsplit_pow : (1 / 100 : ℝ) ^ s = (1 / 100 : ℝ) ^ 2 * (1 / 100 : ℝ) ^ (s - 2) := by
          rw [← pow_add, Nat.add_sub_of_le hs2]
        rw [hsplit_pow]
        have h1 : (1 / 100 : ℝ) ^ 2 ≤ 1 / 100 := by norm_num
        have h2 : (1 / 100 : ℝ) ^ (s - 2) ≤ (1 / 2 : ℝ) ^ (s - 2) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) (s - 2)
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      have hgeom : ∑ s ∈ Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊, (1 / 2 : ℝ) ^ (s - 2) ≤ 2 := by
        have himg : (Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊).image (fun s ↦ s - 2) ⊆
            Finset.range (⌊δ * (N : ℝ)⌋₊ + 1) := by
          intro k hk
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          have hsM := (Finset.mem_Icc.mp hs).2
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun s : ℕ ↦ s - 2) (Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊) := by
          intro a ha b hb hab
          have ha2 := (Finset.mem_Icc.mp ha).1
          have hb2 := (Finset.mem_Icc.mp hb).1
          dsimp only at hab
          omega
        have hle : ∑ s ∈ Finset.Icc 2 ⌊δ * (N : ℝ)⌋₊, (1 / 2 : ℝ) ^ (s - 2) ≤
            ∑ k ∈ Finset.range (⌊δ * (N : ℝ)⌋₊ + 1), (1 / 2 : ℝ) ^ k := by
          rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
        exact hle.trans (geom_half_sum_le _)
      linarith
    linarith
  have hbad_T_card :
      #(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω)ᵀ δ 4) =
        #(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) := by
    refine Finset.card_bij (fun ω _ ↦ fun r ↦ (ω r)⁻¹) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rwa [← hmat_T]
    · intro a _ b _ hab
      funext r
      exact inv_injective (congrFun hab r)
    · intro ω hω
      refine ⟨fun r ↦ (ω r)⁻¹, ?_, by ext r x; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simpa [hmat_T] using hω
  have hex_good : ∃ ω : Ω, IsCodeExpanding (mat ω) δ 4 ∧ IsCodeExpanding (mat ω)ᵀ δ 4 := by
    by_contra hall
    push Not at hall
    have hcov : (Finset.univ : Finset Ω) ⊆
        (Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) ∪
          (Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω)ᵀ δ 4) := by
      intro ω _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : IsCodeExpanding (mat ω) δ 4
      · exact .inr ⟨Finset.mem_univ ω, hall ω h1⟩
      · exact .inl ⟨Finset.mem_univ ω, h1⟩
    have hcard_lt : Fintype.card Ω < Fintype.card Ω := by
      have hreal : (Fintype.card Ω : ℝ) < (Fintype.card Ω : ℝ) := by
        have hle : (Fintype.card Ω : ℝ) ≤
            (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) : ℝ) +
              (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω)ᵀ δ 4) : ℝ) := by
          have hnat := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          rw [Finset.card_univ] at hnat
          exact_mod_cast hnat
        rw [hbad_T_card] at hle
        have hlt1 : (#(Finset.univ.filter fun ω : Ω ↦ ¬ IsCodeExpanding (mat ω) δ 4) : ℝ) <
            (Fintype.card Ω : ℝ) / 2 := by
          rwa [div_lt_iff₀ hΩ_pos, mul_comm, ← div_eq_mul_one_div] at hprob_bad
        linarith
      exact Nat.cast_lt.mp hreal
    exact lt_irrefl _ hcard_lt
  obtain ⟨ω, hexpL, hexpR⟩ := hex_good
  have h1ne : (fun _ : Fin N ↦ (1 : ZMod 2)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 ⟨0, hN_pos⟩)
  have hfinL : 0 < Module.finrank (ZMod 2) (mat ω).checkedBy :=
    (exists_nonzero_codeword_iff (mat ω)).mp ⟨fun _ ↦ 1, hmat_ones ω, h1ne⟩
  have hfinR : 0 < Module.finrank (ZMod 2) (mat ω)ᵀ.checkedBy := by
    rw [hmat_T]
    exact (exists_nonzero_codeword_iff _).mp ⟨fun _ ↦ 1, hmat_ones _, h1ne⟩
  exact ⟨mat ω, hfinL, hfinR, hmat_row ω, hmat_col ω, hexpL, hexpR⟩

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 2 & Quantum Expander Application**
(`main.tex:235-242`): for every threshold `B : ℕ`, there exists `N : ℕ` and an `(8, 8)`-sparse
binary parity-check matrix `H : Matrix (Fin N) (Fin N) (ZMod 2)` such that:
* ALL FOUR parent codes `H, H, Hᵀ, Hᵀ` have strictly positive dimension (`0 < k(H), k(Hᵀ)`),
* `hgpCSSCode H H` is `(16, 8)` CSS-sparse and `(16, 16)` generator-sparse with `0 < k`,
* BOTH `Δ(H)` and `Δ(Hᵀ)` strictly exceed `max B (16 * 16)`, and
* Theorem 2 gives the exact finite equality
  `quantumEnergyBarrier (hgpGenerators H H) = min (min (Δ(H)) (Δ(H))) (min (Δ(Hᵀ)) (Δ(Hᵀ))) > B`. -/
theorem exists_thm2_all_four_nontrivial_witness (B : ℕ) :
    ∃ (N : ℕ) (H : Matrix (Fin N) (Fin N) (ZMod 2)),
      0 < Module.finrank (ZMod 2) H.checkedBy ∧
      0 < Module.finrank (ZMod 2) Hᵀ.checkedBy ∧
      IsSparseCSS (hgpCSSCode H H) 16 8 ∧
      IsSparseGenerators (hgpGenerators H H) 16 16 ∧
      0 < (hgpCSSCode H H).toStabilizerCode.numLogicalQubits ∧
      max B (16 * 16) < classicalEnergyBarrier H ∧
      max B (16 * 16) < classicalEnergyBarrier Hᵀ ∧
      quantumEnergyBarrier (hgpGenerators H H) =
        min (min (classicalEnergyBarrier H) (classicalEnergyBarrier H))
          (min (classicalEnergyBarrier Hᵀ) (classicalEnergyBarrier Hᵀ)) := by
  obtain ⟨δ, N₀, hδ0, hEx⟩ := exists_twoSided_sparse_expanding_matrix
  let M : ℕ := max B (16 * 16)
  let N : ℕ := max N₀ (⌈((M : ℝ) + 5) / δ⌉₊ + 1)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  obtain ⟨H, hkH, hkHT, hrow, hcol, hexpH, hexpHT⟩ := hEx N hN_ge
  have hspCSS : IsSparseCSS (hgpCSSCode H H) 16 8 := by
    simpa using isSparseCSS_hgpCSSCode hrow hcol hrow hcol
  have hspGen : IsSparseGenerators (hgpGenerators H H) 16 16 := by
    simpa using isSparseGenerators_hgpGenerators hrow hcol hrow hcol
  have hkQ : 0 < (hgpCSSCode H H).toStabilizerCode.numLogicalQubits := by
    rw [hgp_numLogicalQubits_eq]
    exact Nat.add_pos_left (Nat.mul_pos hkH hkH) _
  have hM_lt_ceil : M < ⌈(4 : ℝ) * (⌊δ * (Fintype.card (Fin N) : ℝ)⌋₊ : ℝ)⌉₊ := by
    have hN_gt : ((M : ℝ) + 5) / δ < (N : ℝ) := by
      have : ⌈((M : ℝ) + 5) / δ⌉₊ < N := by
        have h2 : ⌈((M : ℝ) + 5) / δ⌉₊ + 1 ≤ N := le_max_right _ _
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    have hδN : (M : ℝ) + 5 < δ * (Fintype.card (Fin N) : ℝ) := by
      rw [Fintype.card_fin]
      rwa [div_lt_iff₀ hδ0, mul_comm] at hN_gt
    have hfl : (M : ℝ) + 4 < (⌊δ * (Fintype.card (Fin N) : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (δ * (Fintype.card (Fin N) : ℝ))
      linarith
    have hlt_real : (M : ℝ) < (⌈(4 : ℝ) * (⌊δ * (Fintype.card (Fin N) : ℝ)⌋₊ : ℝ)⌉₊ : ℝ) :=
      lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
    exact Nat.cast_lt.mp hlt_real
  have hbarH : M < classicalEnergyBarrier H := by
    have hge := classicalEnergyBarrierENat_ge_of_isCodeExpanding hexpH
    rw [classicalEnergyBarrierENat_eq_coe H hkH] at hge
    exact lt_of_lt_of_le hM_lt_ceil (Nat.cast_le.mp hge)
  have hbarHT : M < classicalEnergyBarrier Hᵀ := by
    have hge := classicalEnergyBarrierENat_ge_of_isCodeExpanding hexpHT
    rw [classicalEnergyBarrierENat_eq_coe Hᵀ hkHT] at hge
    exact lt_of_lt_of_le hM_lt_ceil (Nat.cast_le.mp hge)
  have hge_thresh : 16 * 8 ≤
      min (min (classicalEnergyBarrier H) (classicalEnergyBarrier H))
        (min (classicalEnergyBarrier Hᵀ) (classicalEnergyBarrier Hᵀ)) := by
    have h1 : 16 * 16 < classicalEnergyBarrier H := lt_of_le_of_lt (le_max_right B (16 * 16)) hbarH
    have h2 : 16 * 16 < classicalEnergyBarrier Hᵀ :=
      lt_of_le_of_lt (le_max_right B (16 * 16)) hbarHT
    omega
  have heq := thm_hypergraph_ldpc_energy_barrier_nat hspCSS hkH hkH hkHT hkHT hge_thresh
  exact ⟨N, H, hkH, hkHT, hspCSS, hspGen, hkQ, hbarH, hbarHT, heq⟩

end ExpanderCodes

/-! ### 2. Toric code example (Figure 2, `main.tex:185-192`) -/

section ToricCode

/-- `L × L` parity-check matrix of the 1D cyclic repetition code with periodic boundary conditions
(`main.tex:185-192`, Figure 2): row `i` checks bits `i` and `i + 1` modulo `L`. -/
def cyclicRepetitionMatrix (L : ℕ) [NeZero L] : Matrix (Fin L) (Fin L) (ZMod 2) :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then 1 else 0

/-- Concrete Toric Code Witness (`main.tex:185-192`, Figure 2): for every `L ≥ 3`, the hypergraph
product of two `L`-bit cyclic repetition codes is a `(4, 2)` CSS-sparse code encoding `2` logical
qubits, with parent classical energy barrier `Δ(H_rep) = 2` and quantum energy barrier at most
`2`. -/
theorem toricCode_witness (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    let H := cyclicRepetitionMatrix L
    Module.finrank (ZMod 2) H.checkedBy = 1 ∧
      Module.finrank (ZMod 2) Hᵀ.checkedBy = 1 ∧
      IsSparseCSS (hgpCSSCode H H) 4 2 ∧
      (hgpCSSCode H H).toStabilizerCode.numLogicalQubits = 2 ∧
      classicalEnergyBarrier H = 2 ∧
      quantumEnergyBarrierENat (hgpGenerators H H) ≤ 2 := by
  intro H
  have hval1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hne_succ : ∀ i : Fin L, i + 1 ≠ i := by
    intro i h
    have hval := congrArg Fin.val h
    simp only [Fin.val_add, hval1] at hval
    have hi := i.2
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.1 + 1 = L := by omega
      rw [heq, Nat.mod_self] at hval; omega
  have hmul_iff : ∀ x : Fin L → ZMod 2, H *ᵥ x = 0 ↔ ∀ i : Fin L, x i = x (i + 1) := by
    intro x
    constructor
    · intro hx i
      have h0 := congrFun hx i
      simp only [H, cyclicRepetitionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at h0
      have hsum : (∑ j : Fin L, (if j = i ∨ j = i + 1 then (1 : ZMod 2) else 0) * x j) =
          x i + x (i + 1) := by
        rw [← Finset.sum_subset (s₁ := {i, i + 1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (hne_succ i).symm]
          simp
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]
      rw [hsum] at h0
      have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h2 (x i) (x (i + 1)) h0
    · intro h
      ext i
      simp only [H, cyclicRepetitionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply]
      rw [← Finset.sum_subset (s₁ := {i, i + 1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair (hne_succ i).symm]
        simp only [true_or, ↓reduceIte, one_mul, or_true, ← h i]
        generalize x i = a; revert a; decide
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
  have hconst_of_ker : ∀ x : Fin L → ZMod 2, H *ᵥ x = 0 → ∀ i : Fin L, x i = x 0 := by
    intro x hx i
    have hstep := (hmul_iff x).mp hx
    have hnat : ∀ k : ℕ, (hk : k < L) → x ⟨k, hk⟩ = x 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : k < L := by omega
        have heq_fin : (⟨k, hlt⟩ : Fin L) + 1 = ⟨k + 1, hk⟩ := by
          ext
          simp only [Fin.val_add, hval1]
          exact Nat.mod_eq_of_lt hk
        rw [← heq_fin, ← hstep ⟨k, hlt⟩, ih hlt]
    exact hnat i.1 i.2
  have hones_ker : H *ᵥ (fun _ : Fin L ↦ (1 : ZMod 2)) = 0 :=
    (hmul_iff _).mpr fun _ ↦ rfl
  have hfinH : Module.finrank (ZMod 2) H.checkedBy = 1 := by
    let e : H.checkedBy ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ x.1 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦
          ⟨fun _ ↦ c, Matrix.mem_checkedBy_iff.mpr ((hmul_iff _).mpr fun _ ↦ rfl)⟩
        left_inv := fun x ↦ by
          ext i
          exact (hconst_of_ker x.1 (Matrix.mem_checkedBy_iff.mp x.2) i).symm
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hfinHT : Module.finrank (ZMod 2) Hᵀ.checkedBy = 1 := by
    rw [Matrix.finrank_checkedBy, Matrix.rank_transpose, ← Matrix.finrank_checkedBy, hfinH]
  have hrow : ∀ i : Fin L, hammingNorm (H.row i) ≤ 2 := by
    intro i
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun j : Fin L ↦ H.row i j ≠ 0) ⊆ {i, i + 1} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.row_apply, H,
        cyclicRepetitionMatrix, Matrix.of_apply] at hj
      by_cases h : j = i ∨ j = i + 1
      · rcases h with rfl | rfl <;> simp
      · simp [h] at hj
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcol : ∀ j : Fin L, hammingNorm (H.col j) ≤ 2 := by
    intro j
    rw [hammingNorm]
    have hsub : (Finset.univ.filter fun i : Fin L ↦ H.col j i ≠ 0) ⊆ {j, j - 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.col_apply, H,
        cyclicRepetitionMatrix, Matrix.of_apply] at hi
      by_cases h : j = i ∨ j = i + 1
      · rcases h with rfl | hEq
        · simp
        · have : i = j - 1 := eq_sub_of_add_eq hEq.symm
          simp [this]
      · simp [h] at hi
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hspCSS : IsSparseCSS (hgpCSSCode H H) 4 2 := by
    simpa using isSparseCSS_hgpCSSCode hrow hcol hrow hcol
  have hkQ : (hgpCSSCode H H).toStabilizerCode.numLogicalQubits = 2 := by
    rw [hgp_numLogicalQubits_eq, hfinH, hfinHT]
  have hbarH : classicalEnergyBarrier H = 2 := by
    refine le_antisymm ?_ ?_
    · have h1ne : (fun _ : Fin L ↦ (1 : ZMod 2)) ≠ 0 := fun h0 ↦
        one_ne_zero (congrFun h0 0)
      refine (classicalEnergyBarrier_le H hones_ker h1ne).trans ?_
      let r : ClassicalPath (0 : Fin L → ZMod 2) (fun _ : Fin L ↦ (1 : ZMod 2)) :=
        { length := L
          step := fun t j ↦ if j.1 < t.1 then 1 else 0
          start_eq := by ext j; simp
          finish_eq := by ext j; simp [j.2]
          step_dist := fun t ↦ by
            rw [hammingDist]
            have hsub :
                (Finset.univ.filter fun j : Fin L ↦
                  (if j.1 < t.castSucc.1 then (1 : ZMod 2) else 0) ≠
                    if j.1 < t.succ.1 then 1 else 0) ⊆ {t} := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
                Fin.val_succ] at hj
              rw [Finset.mem_singleton]
              ext
              by_contra hne
              have hiff : j.1 < t.1 ↔ j.1 < t.1 + 1 := by omega
              simp [hiff] at hj
            exact (Finset.card_le_card hsub).trans (by simp) }
      refine (classicalVecEnergyBarrier_le_maxEnergy H r).trans ?_
      rw [ClassicalPath.maxEnergy_le_iff]
      intro t
      have ht_le : t.1 ≤ L := Nat.le_of_lt_succ t.2
      rw [classicalEnergy_eq, hammingNorm]
      have hsub2 : (Finset.univ.filter fun i : Fin L ↦ (H *ᵥ r.step t) i ≠ 0) ⊆
          {⟨L - 1, by omega⟩, ⟨t.1 - 1, by omega⟩} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hiL : i.1 ≠ L - 1 := fun h ↦ hnot.1 (by ext; exact h)
        have hit : i.1 ≠ t.1 - 1 := fun h ↦ hnot.2 (by ext; exact h)
        have hsucc_val : (i + 1).1 = i.1 + 1 := by
          simp only [Fin.val_add, hval1]
          exact Nat.mod_eq_of_lt (by omega)
        have hsame : r.step t i = r.step t (i + 1) := by
          dsimp [r]
          rw [hsucc_val]
          have hiff : i.1 < t.1 ↔ i.1 + 1 < t.1 := by omega
          simp [hiff]
        have hval0 : (H *ᵥ r.step t) i = 0 := by
          simp only [H, cyclicRepetitionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [← Finset.sum_subset (s₁ := {i, i + 1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (hne_succ i).symm]
            simp only [true_or, ↓reduceIte, one_mul, or_true, hsame]
            generalize r.step t (i + 1) = a; revert a; decide
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2]
        exact hi hval0
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    · have hge_enat : (2 : ℕ∞) ≤ classicalEnergyBarrierENat H := by
        rw [le_classicalEnergyBarrierENat_iff]
        intro x hx hx0
        refine Nat.cast_le.mpr ?_
        obtain ⟨r, hr⟩ := exists_classicalPath_maxEnergy_eq H x
        rw [← hr]
        have hx1 : x = fun _ ↦ 1 := by
          ext i
          rw [hconst_of_ker x hx i]
          have h0ne : x 0 ≠ 0 := fun h0 ↦ hx0 (by ext j; rw [hconst_of_ker x hx j, h0]; rfl)
          have hc : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
          exact hc (x 0) h0ne
        have hwt_x : 1 ≤ hammingNorm x := by
          rw [hx1, hammingNorm]
          have : (Finset.univ.filter fun _ : Fin L ↦ (1 : ZMod 2) ≠ 0) = Finset.univ := by
            ext j; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨t, ht⟩ := r.exists_step_hammingNorm_eq hwt_x
        rw [hammingNorm, Finset.card_eq_one] at ht
        obtain ⟨j₀, hj₀⟩ := ht
        have hval_j₀ : r.step t j₀ = 1 := by
          have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin L ↦ r.step t j ≠ 0) := by
            rw [hj₀]; exact Finset.mem_singleton_self j₀
          have hne := (Finset.mem_filter.mp hmem).2
          have hc : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
          exact hc _ hne
        have hval_other : ∀ j : Fin L, j ≠ j₀ → r.step t j = 0 := by
          intro j hj
          by_contra hne
          have hmem : j ∈ Finset.univ.filter (fun k : Fin L ↦ r.step t k ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hj₀, Finset.mem_singleton] at hmem
          exact hj hmem
        have hne_pred : j₀ - 1 ≠ j₀ := by
          intro h
          have : j₀ = j₀ + 1 := eq_add_of_sub_eq h
          exact hne_succ j₀ this.symm
        have hsyn_j₀ : (H *ᵥ r.step t) j₀ ≠ 0 := by
          simp only [H, cyclicRepetitionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Finset.sum_eq_single j₀]
          · simp [hval_j₀]
          · intro j _ hne; simp [hval_other j hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hsyn_pred : (H *ᵥ r.step t) (j₀ - 1) ≠ 0 := by
          simp only [H, cyclicRepetitionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Finset.sum_eq_single j₀]
          · simp [hval_j₀]
          · intro j _ hne; simp [hval_other j hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hpair : ({j₀, j₀ - 1} : Finset (Fin L)) ⊆
            Finset.univ.filter (fun i : Fin L ↦ (H *ᵥ r.step t) i ≠ 0) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn_j₀⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn_pred⟩
        have h2le : 2 ≤ classicalEnergy H (r.step t) := by
          rw [classicalEnergy_eq, hammingNorm]
          calc 2 = #({j₀, j₀ - 1} : Finset (Fin L)) := (Finset.card_pair hne_pred.symm).symm
            _ ≤ _ := Finset.card_le_card hpair
        exact h2le.trans (r.energy_le_maxEnergy H t)
      rw [classicalEnergyBarrierENat_eq_coe H (by omega)] at hge_enat
      exact Nat.cast_le.mp hge_enat
  have hq_le : quantumEnergyBarrierENat (hgpGenerators H H) ≤ 2 := by
    refine (quantumEnergyBarrierENat_hgp_le_canonical H H).trans ?_
    rw [hgpCanonicalEnergyBarrierENat_eq, hgpCanonicalZBarrierENat_eq]
    refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    have h1 : 0 < Module.finrank (ZMod 2) H.checkedBy := by omega
    simp only [h1, classicalEnergyBarrierENat_eq_coe H h1, hbarH]
    rfl
  exact ⟨hfinH, hfinHT, hspCSS, hkQ, hbarH, hq_le⟩

end ToricCode

end Papers.arxiv_2407_20526
