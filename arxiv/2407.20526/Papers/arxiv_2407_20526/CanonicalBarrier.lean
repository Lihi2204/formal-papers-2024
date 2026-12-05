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

public import Papers.arxiv_2407_20526.HypergraphProduct

import Mathlib.Tactic.FinCases

/-!
# Lower and Upper Bounds for Canonical Logical Operators of Hypergraph Product Codes

This module formalizes Lemma 4 (`\label{lemma:pauli_weight_reduction}`), Lemma 2
(`\label{lemma:path_within_subset}`), Lemma 3
(`\label{lemma:energy_barrier_of_composite_logical}`), Proposition 1
(`\label{proposition:canonical_z_energy_barrier}`), and the matching canonical upper bound
and exact canonical barrier identity (`main.tex:196-230, 275-391`) from `arXiv:2407.20526`.

## Main definitions

* `Papers.«arxiv-2407.20526».PauliPath.IsSupportedOn`: support confinement of a Pauli path to
  a qubit subset `U`.
* `Papers.«arxiv-2407.20526».colSlice`, `Papers.«arxiv-2407.20526».rowSlice`: HGP qubit slices
  `V₁ ⊗ v₂^α` and `c₁^β ⊗ C₂`.
* `Papers.«arxiv-2407.20526».columnSum`: column-sum reduction `z^{1, s}`
  (`\label{eq:prescription_weight_reduction}`, `main.tex:296`).
* `Papers.«arxiv-2407.20526».hgpCanonicalZBarrierENat`: exact canonical logical-`Z` energy
  barrier of `hgpCSSCode H₁ H₂` in `ℕ∞`.

## Main results

* `Papers.«arxiv-2407.20526».lemma_pauli_weight_reduction` (Lemma 4).
* `Papers.«arxiv-2407.20526».lemma_path_within_subset_col`,
  `Papers.«arxiv-2407.20526».lemma_path_within_subset_row` (Lemma 2).
* `Papers.«arxiv-2407.20526».pauliEnergyBarrier_elementary_col`,
  `Papers.«arxiv-2407.20526».pauliEnergyBarrier_elementary_row`: exact elementary barriers.
* `Papers.«arxiv-2407.20526».lemma_energy_barrier_of_composite_logical` (Lemma 3).
* `Papers.«arxiv-2407.20526».proposition_canonical_z_energy_barrier` (Proposition 1).
* `Papers.«arxiv-2407.20526».iInf_canonicalZ_pauliEnergyBarrier_eq`: exact canonical
  logical-`Z` barrier identity.
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

/-! ### 1. Path support predicates and Lemma 4 (weight reduction) -/

section SupportAndWeightReduction

/-- A Pauli path `r` is supported on a qubit subset `U : Set ι` when every operator `r.step i`
has its Pauli support contained in `U` (`main.tex:208`). -/
def PauliPath.IsSupportedOn {ι : Type*} [Fintype ι] [DecidableEq ι] {P₀ P₁ : PauliOp ι}
    (r : PauliPath P₀ P₁) (U : Set ι) : Prop :=
  ∀ (i : Fin (r.length + 1)) (q : ι), q ∈ (r.step i).support → q ∈ U

/-- The qubit slice `V₁ ⊗ v₂^α` inside `(V₁ × V₂) ⊕ (C₁ × C₂)`. -/
def colSlice {V₁ C₁ V₂ C₂ : Type*} (α : V₂) : Set ((V₁ × V₂) ⊕ (C₁ × C₂)) :=
  {q | ∃ v₁ : V₁, q = .inl (v₁, α)}

/-- The qubit slice `c₁^β ⊗ C₂` inside `(V₁ × V₂) ⊕ (C₁ × C₂)`. -/
def rowSlice {V₁ C₁ V₂ C₂ : Type*} (β : C₁) : Set ((V₁ × V₂) ⊕ (C₁ × C₂)) :=
  {q | ∃ c₂ : C₂, q = .inr (β, c₂)}

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]

/-- The column-sum reduction `z^{1, s}_i = ∑_{j ∈ C(L_c)} Z^{(1)}_{i, j}` over the support
`C(L_c) = {j | (L_c)_j = 1}` of a vector `L_c : V₂ → ZMod 2`
(`\label{eq:prescription_weight_reduction}`, `main.tex:296`). -/
def columnSum (Z₁ : Matrix V₁ V₂ (ZMod 2)) (L_c : V₂ → ZMod 2) : V₁ → ZMod 2 :=
  fun v₁ ↦ ∑ j ∈ Finset.univ.filter (fun j : V₂ ↦ L_c j = 1), Z₁ v₁ j

omit [Fintype V₁] in
/-- Over `ZMod 2`, `columnSum Z₁ L_c` equals the matrix-vector product `Z₁ *ᵥ L_c`. -/
theorem columnSum_eq_mulVec (Z₁ : Matrix V₁ V₂ (ZMod 2)) (L_c : V₂ → ZMod 2) :
    columnSum Z₁ L_c = Z₁ *ᵥ L_c := by
  ext v₁
  simp only [columnSum, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V₂ ↦ L_c j = 1)]
  have h1 : (∑ j ∈ Finset.univ.filter fun j : V₂ ↦ L_c j = 1, Z₁ v₁ j * L_c j) =
      ∑ j ∈ Finset.univ.filter fun j : V₂ ↦ L_c j = 1, Z₁ v₁ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2, mul_one]
  have h0 : (∑ j ∈ Finset.univ.filter fun j : V₂ ↦ ¬ L_c j = 1, Z₁ v₁ j * L_c j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : L_c j ≠ 1 := (Finset.mem_filter.mp hj).2
    have hval : L_c j = 0 := by
      have hc : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      exact hc (L_c j) hne
    rw [hval, mul_zero]
  rw [h1, h0, add_zero]

/-- **Lemma 4** (`\label{lemma:pauli_weight_reduction}`, `main.tex:300-321`): for any codeword
`L_c` of `H₂` (`H₂ *ᵥ L_c = 0`) and matrices `Z₁ : Matrix V₁ V₂ (ZMod 2)`,
`Z₂ : Matrix C₁ C₂ (ZMod 2)`,
`wt(H₁ *ᵥ z^{1, s}) ≤ wt(H₁ * Z₁ + Z₂ * H₂)`. -/
theorem lemma_pauli_weight_reduction (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2))
    {L_c : V₂ → ZMod 2} (hLc : H₂ *ᵥ L_c = 0) :
    hammingNorm (H₁ *ᵥ columnSum Z₁ L_c) ≤ hammingNormMatrix (H₁ * Z₁ + Z₂ * H₂) := by
  rw [columnSum_eq_mulVec]
  let M : Matrix C₁ V₂ (ZMod 2) := H₁ * Z₁ + Z₂ * H₂
  have hEq : H₁ *ᵥ (Z₁ *ᵥ L_c) = M *ᵥ L_c := by
    have hZ2 : (Z₂ * H₂) *ᵥ L_c = 0 := by rw [← Matrix.mulVec_mulVec, hLc, Matrix.mulVec_zero]
    simp only [M, Matrix.add_mulVec, Matrix.mulVec_mulVec, hZ2, add_zero]
  rw [hEq, hammingNormMatrix_eq_sum_rows, hammingNorm, Finset.card_filter]
  refine Finset.sum_le_sum fun c₁ _ ↦ ?_
  by_cases hrow : (M *ᵥ L_c) c₁ = 0
  · simp [hrow]
  · simp only [ne_eq, hrow, not_false_eq_true, ↓reduceIte]
    have hne : M.row c₁ ≠ 0 := by
      intro h0
      apply hrow
      change M.row c₁ ⬝ᵥ L_c = 0
      rw [h0, zero_dotProduct]
    exact Nat.pos_of_ne_zero (by rwa [ne_eq, hammingNorm_eq_zero])

end SupportAndWeightReduction

/-! ### 2. Path deformation onto a column slice and Lemma 2 -/

section PathDeformation

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

private def deformStepCol (L_c : V₂ → ZMod 2) (α : V₂)
    (P : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂))) : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂)) :=
  PauliOp.pauliZ (ofSectors (colMatrix (columnSum (sectorOne P.zVec) L_c) α) 0)

omit [Fintype V₁] [Fintype C₁] [Fintype C₂] [DecidableEq V₁] [DecidableEq C₁] [DecidableEq C₂] in
private lemma deformStepCol_one (L_c : V₂ → ZMod 2) (α : V₂) :
    deformStepCol (V₁ := V₁) (C₁ := C₁) (C₂ := C₂) L_c α 1 = 1 := by
  simp only [deformStepCol]
  have hcol : colMatrix (columnSum (sectorOne (1 : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂))).zVec) L_c) α =
      0 := by
    ext v₁ v₂
    rw [colMatrix_apply, columnSum_eq_mulVec, PauliOp.zVec_one, sectorOne_zero, Matrix.zero_mulVec]
    simp
  rw [hcol, ofSectors_zero, PauliOp.pauliZ_zero]

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq C₂] in
private lemma deformStepCol_step_weight (L_c : V₂ → ZMod 2) (α : V₂)
    {P Q : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂))} (hPQ : (P⁻¹ * Q).weight ≤ 1) :
    ((deformStepCol L_c α P)⁻¹ * deformStepCol L_c α Q).weight ≤ 1 := by
  classical
  simp only [deformStepCol, pauliOp_weight_inv_mul_pauliZ]
  set u := columnSum (sectorOne P.zVec) L_c
  set v := columnSum (sectorOne Q.zVec) L_c
  have hdist_eq : hammingDist (ofSectors (colMatrix u α) (0 : Matrix C₁ C₂ (ZMod 2)))
      (ofSectors (colMatrix v α) 0) = hammingDist u v := by
    rw [hammingDist, hammingDist]
    let emb : V₁ ↪ (V₁ × V₂) ⊕ (C₁ × C₂) :=
      ⟨fun v₁ ↦ Sum.inl (v₁, α), fun a b h ↦ by injection h with h'; exact (Prod.mk.inj h').1⟩
    have hemb : ∀ v₁ : V₁, emb v₁ = Sum.inl (v₁, α) := fun _ ↦ rfl
    have hcard :
        #(Finset.univ.filter fun q : (V₁ × V₂) ⊕ (C₁ × C₂) ↦
          ofSectors (colMatrix u α) (0 : Matrix C₁ C₂ (ZMod 2)) q ≠
            ofSectors (colMatrix v α) 0 q) =
        #((Finset.univ.filter fun v₁ : V₁ ↦ u v₁ ≠ v v₁).map emb) := by
      congr 1
      ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofSectors_inl, colMatrix_apply,
          Finset.mem_map, hemb, Sum.inl.injEq, Prod.mk.injEq]
        by_cases hv₂ : v₂ = α
        · subst hv₂; simp
        · simp [hv₂, Ne.symm hv₂]
      · simp [hemb]
    rw [hcard, Finset.card_map]
  rw [hdist_eq]
  have hzdist : hammingDist P.zVec Q.zVec ≤ 1 :=
    (hammingDist_zVec_le_weight_inv_mul P Q).trans hPQ
  rw [hammingDist] at hzdist ⊢
  refine (Finset.card_le_card_of_injOn (fun v₁ ↦ Sum.inl (v₁,
      if h : ∃ v₂ : V₂, P.zVec (.inl (v₁, v₂)) ≠ Q.zVec (.inl (v₁, v₂))
      then h.choose else α)) ?_ ?_).trans hzdist
  · intro v₁ hv₁
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ ⊢
    have hex : ∃ v₂ : V₂, P.zVec (.inl (v₁, v₂)) ≠ Q.zVec (.inl (v₁, v₂)) := by
      by_contra hall
      push Not at hall
      apply hv₁
      simp only [u, v, columnSum, sectorOne_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hall j
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  · intro a _ b _ hab
    injection hab with hab'
    exact (Prod.mk.inj hab').1

private lemma deformStepCol_energy_le (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {L_c : V₂ → ZMod 2} (hLc : H₂ *ᵥ L_c = 0) (α : V₂)
    (P : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂))) :
    pauliEnergy (hgpGenerators H₁ H₂) (deformStepCol L_c α P) ≤
      pauliEnergy (hgpGenerators H₁ H₂) P := by
  calc pauliEnergy (hgpGenerators H₁ H₂) (deformStepCol L_c α P)
      = hammingNormMatrix (H₁ * colMatrix (columnSum (sectorOne P.zVec) L_c) α +
          (0 : Matrix C₁ C₂ (ZMod 2)) * H₂) := by
          simp [deformStepCol, pauliEnergy_hgp_pauliZ]
    _ = hammingNorm (H₁ *ᵥ columnSum (sectorOne P.zVec) L_c) := by
          rw [Matrix.zero_mul, add_zero, mul_colMatrix, hammingNormMatrix_colMatrix]
    _ ≤ hammingNormMatrix (H₁ * sectorOne P.zVec + sectorTwo P.zVec * H₂) :=
          lemma_pauli_weight_reduction H₁ H₂ (sectorOne P.zVec) (sectorTwo P.zVec) hLc
    _ = pauliEnergy (hgpGenerators H₁ H₂) (PauliOp.pauliZ P.zVec) :=
          (pauliEnergy_hgp_pauliZ H₁ H₂ P.zVec).symm
    _ ≤ pauliEnergy (hgpGenerators H₁ H₂) P := by
          rw [hgpGenerators_eq, pauliEnergy_css_pauliZ, pauliEnergy_cssStabilizerGenerators]
          exact Nat.le_add_right _ _

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq C₂] in
private lemma deformStepCol_supportedOn (L_c : V₂ → ZMod 2) (α : V₂)
    (P : PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂))) (q : (V₁ × V₂) ⊕ (C₁ × C₂))
    (hq : q ∈ (deformStepCol L_c α P).support) :
    q ∈ colSlice (V₁ := V₁) (C₁ := C₁) (C₂ := C₂) α := by
  simp only [deformStepCol, PauliOp.mem_support_iff, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
    Pi.zero_apply, ne_eq, not_true_eq_false, false_or] at hq
  rcases q with ⟨v₁, v₂⟩ | ⟨c₁, c₂⟩
  · simp only [ofSectors_inl, colMatrix_apply] at hq
    by_cases hv : v₂ = α
    · subst hv; exact ⟨v₁, rfl⟩
    · simp [hv] at hq
  · simp at hq

private def deformPathCol (L_c : V₂ → ZMod 2) (α : V₂) {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (r : PauliPath 1 (PauliOp.pauliZ z)) :
    PauliPath 1
      (PauliOp.pauliZ
        (ofSectors (colMatrix (columnSum (sectorOne z) L_c) α) (0 : Matrix C₁ C₂ (ZMod 2)))) where
  length := r.length
  step i := deformStepCol L_c α (r.step i)
  start_eq := by rw [r.start_eq, deformStepCol_one]
  finish_eq := by rw [r.finish_eq]; simp [deformStepCol]
  step_weight i := deformStepCol_step_weight L_c α (r.step_weight i)

private lemma deformPathCol_maxEnergy_le (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {L_c : V₂ → ZMod 2} (hLc : H₂ *ᵥ L_c = 0) (α : V₂)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2} (r : PauliPath 1 (PauliOp.pauliZ z)) :
    (deformPathCol L_c α r).maxEnergy (hgpGenerators H₁ H₂) ≤
      r.maxEnergy (hgpGenerators H₁ H₂) := by
  rw [PauliPath.maxEnergy_le_iff]
  intro i
  exact (deformStepCol_energy_le H₁ H₂ hLc α (r.step i)).trans
    (r.pauliEnergy_le_maxEnergy (hgpGenerators H₁ H₂) i)

/-- **Lemma 2 (column slice)** (`\label{lemma:path_within_subset}`, `main.tex:211-214`):
for any elementary canonical logical-`Z` operator `L` supported on `V₁ ⊗ v₂^α`, its energy
barrier is attained by a path supported entirely on `V₁ ⊗ v₂^α`. -/
theorem lemma_path_within_subset_col (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {x : V₁ → ZMod 2} {α : V₂} (hα : Pi.single α (1 : ZMod 2) ∉ H₂.generatedBy) :
    let L := PauliOp.pauliZ (ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2)))
    ∃ r' : PauliPath 1 L,
      r'.IsSupportedOn (colSlice α) ∧
      r'.maxEnergy (hgpGenerators H₁ H₂) = pauliEnergyBarrier (hgpGenerators H₁ H₂) L := by
  dsimp only
  obtain ⟨L_c, hLc, hLcα⟩ := exists_codeword_apply_eq_one hα
  let z := ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2))
  obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (hgpGenerators H₁ H₂) (PauliOp.pauliZ z)
  have hcolSum : columnSum (sectorOne z) L_c = x := by
    rw [columnSum_eq_mulVec]
    ext v₁
    simp only [z, sectorOne_ofSectors, Matrix.mulVec, dotProduct, colMatrix_apply]
    rw [Finset.sum_eq_single α]
    · simp [hLcα]
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ α) h
  let r0 := deformPathCol L_c α r
  let r' : PauliPath 1 (PauliOp.pauliZ z) :=
    { length := r0.length
      step := r0.step
      start_eq := r0.start_eq
      finish_eq := by simpa only [hcolSum] using r0.finish_eq
      step_weight := r0.step_weight }
  have hsupp : r'.IsSupportedOn (colSlice α) := fun i q hq ↦
    deformStepCol_supportedOn L_c α (r.step i) q hq
  have hle : r'.maxEnergy (hgpGenerators H₁ H₂) ≤ r.maxEnergy (hgpGenerators H₁ H₂) := by
    rw [PauliPath.maxEnergy_le_iff]
    intro i
    exact (deformStepCol_energy_le H₁ H₂ hLc α (r.step i)).trans
      (r.pauliEnergy_le_maxEnergy (hgpGenerators H₁ H₂) i)
  have hge : pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) ≤
      r'.maxEnergy (hgpGenerators H₁ H₂) :=
    pauliEnergyBarrier_le_maxEnergy (hgpGenerators H₁ H₂) r'
  exact ⟨r', hsupp, le_antisymm (hle.trans_eq hr) hge⟩

/-- **Lemma 2 (row slice)** (`\label{lemma:path_within_subset}`, `main.tex:211-214, 336`):
for any elementary canonical logical-`Z` operator `L` supported on `c₁^β ⊗ C₂`, its energy
barrier is attained by a path supported entirely on `c₁^β ⊗ C₂`. -/
theorem lemma_path_within_subset_row (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {β : C₁} {b : C₂ → ZMod 2} (hβ : Pi.single β (1 : ZMod 2) ∉ H₁ᵀ.generatedBy) :
    let L := PauliOp.pauliZ (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b))
    ∃ r' : PauliPath 1 L,
      r'.IsSupportedOn (rowSlice β) ∧
      r'.maxEnergy (hgpGenerators H₁ H₂) = pauliEnergyBarrier (hgpGenerators H₁ H₂) L := by
  dsimp only
  obtain ⟨rT, hsuppT, hmaxT⟩ := lemma_path_within_subset_col H₂ᵀ H₁ᵀ (x := b) hβ
  let mapP : PauliOp ((C₂ × C₁) ⊕ (V₂ × V₁)) → PauliOp ((V₁ × V₂) ⊕ (C₁ × C₂)) :=
    fun P ↦ ⟨P.phase, P.xVec ∘ hgpTransposeEquiv, P.zVec ∘ hgpTransposeEquiv⟩
  have hmap_one : mapP 1 = 1 := by
    ext q
    · simp [mapP]
    · simp [mapP]
    · simp [mapP]
  have hmap_end :
      mapP (PauliOp.pauliZ (ofSectors (colMatrix b β) (0 : Matrix V₂ V₁ (ZMod 2)))) =
        PauliOp.pauliZ (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b)) := by
    ext q
    · simp [mapP]
    · simp [mapP]
    · rcases q with ⟨v₁, v₂⟩ | ⟨c₁, c₂⟩ <;> simp [mapP]
  have hmap_weight : ∀ A B : PauliOp ((C₂ × C₁) ⊕ (V₂ × V₁)),
      ((mapP A)⁻¹ * mapP B).weight = (A⁻¹ * B).weight := by
    intro A B
    rw [PauliOp.weight_def, PauliOp.weight_def]
    refine Finset.card_bij (fun q _ ↦ hgpTransposeEquiv q) ?_ ?_ ?_
    · intro q hq
      simpa [mapP, PauliOp.mem_support_iff] using hq
    · intro a _ b _ hab
      exact hgpTransposeEquiv.injective hab
    · intro q' hq'
      refine ⟨hgpTransposeEquiv.symm q', ?_, Equiv.apply_symm_apply _ _⟩
      simpa [mapP, PauliOp.mem_support_iff] using hq'
  have hmap_energy : ∀ P : PauliOp ((C₂ × C₁) ⊕ (V₂ × V₁)),
      pauliEnergy (hgpGenerators H₁ H₂) (mapP P) = pauliEnergy (hgpGenerators H₂ᵀ H₁ᵀ) P := by
    intro P
    rw [hgpGenerators_eq, hgpGenerators_eq, pauliEnergy_cssStabilizerGenerators,
      pauliEnergy_cssStabilizerGenerators]
    have hX : hammingNorm ((hgpCSSCode H₁ H₂).hX *ᵥ (mapP P).zVec) =
        hammingNorm ((hgpCSSCode H₂ᵀ H₁ᵀ).hX *ᵥ P.zVec) := by
      rw [hgpHX_eq_submatrix_hgpHX_transpose H₁ H₂]
      have hmv :
          ((hgpCSSCode H₂ᵀ H₁ᵀ).hX.submatrix (Equiv.prodComm C₁ V₂) hgpTransposeEquiv) *ᵥ
            (P.zVec ∘ hgpTransposeEquiv) =
          ((hgpCSSCode H₂ᵀ H₁ᵀ).hX *ᵥ P.zVec) ∘ Equiv.prodComm C₁ V₂ := by
        ext ⟨c₁, v₂⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
        exact Fintype.sum_equiv hgpTransposeEquiv _ _ fun q ↦ rfl
      change hammingNorm (((hgpCSSCode H₂ᵀ H₁ᵀ).hX.submatrix _ _) *ᵥ
        (P.zVec ∘ hgpTransposeEquiv)) = _
      rw [hmv, hammingNorm, hammingNorm]
      refine Finset.card_bij (fun q _ ↦ Equiv.prodComm C₁ V₂ q) ?_ ?_ ?_
      · intro q hq; simpa using hq
      · intro a _ b _ hab; exact (Equiv.prodComm C₁ V₂).injective hab
      · intro q' hq'
        exact ⟨(Equiv.prodComm C₁ V₂).symm q', by simpa using hq', Equiv.apply_symm_apply _ _⟩
    have hZ : hammingNorm ((hgpCSSCode H₁ H₂).hZ *ᵥ (mapP P).xVec) =
        hammingNorm ((hgpCSSCode H₂ᵀ H₁ᵀ).hZ *ᵥ P.xVec) := by
      rw [hgpHZ_eq_submatrix_hgpHZ_transpose H₁ H₂]
      have hmv :
          ((hgpCSSCode H₂ᵀ H₁ᵀ).hZ.submatrix (Equiv.prodComm V₁ C₂) hgpTransposeEquiv) *ᵥ
            (P.xVec ∘ hgpTransposeEquiv) =
          ((hgpCSSCode H₂ᵀ H₁ᵀ).hZ *ᵥ P.xVec) ∘ Equiv.prodComm V₁ C₂ := by
        ext ⟨v₁, c₂⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
        exact Fintype.sum_equiv hgpTransposeEquiv _ _ fun q ↦ rfl
      change hammingNorm (((hgpCSSCode H₂ᵀ H₁ᵀ).hZ.submatrix _ _) *ᵥ
        (P.xVec ∘ hgpTransposeEquiv)) = _
      rw [hmv, hammingNorm, hammingNorm]
      refine Finset.card_bij (fun q _ ↦ Equiv.prodComm V₁ C₂ q) ?_ ?_ ?_
      · intro q hq; simpa using hq
      · intro a _ b _ hab; exact (Equiv.prodComm V₁ C₂).injective hab
      · intro q' hq'
        exact ⟨(Equiv.prodComm V₁ C₂).symm q', by simpa using hq', Equiv.apply_symm_apply _ _⟩
    rw [hX, hZ]
  let r' : PauliPath 1 (PauliOp.pauliZ (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b))) :=
    { length := rT.length
      step := fun i ↦ mapP (rT.step i)
      start_eq := by rw [rT.start_eq, hmap_one]
      finish_eq := by rw [rT.finish_eq, hmap_end]
      step_weight := fun i ↦ by rw [hmap_weight]; exact rT.step_weight i }
  refine ⟨r', ?_, ?_⟩
  · intro i q hq
    have hqT : hgpTransposeEquiv q ∈ (rT.step i).support := by
      simpa [r', mapP, PauliOp.mem_support_iff] using hq
    obtain ⟨c₂, hc₂⟩ := hsuppT i (hgpTransposeEquiv q) hqT
    have hqeq : q = hgpTransposeEquiv.symm (.inl (c₂, β)) := by
      rw [← hc₂, Equiv.symm_apply_apply]
    exact ⟨c₂, by simpa using hqeq⟩
  · have hbar := pauliEnergyBarrier_hgp_transposeSwap H₁ H₂
      (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b)
    simp only [Matrix.transpose_zero, transpose_rowMatrix] at hbar
    rw [hbar, ← hmaxT]
    refine le_antisymm ?_ ?_
    · rw [PauliPath.maxEnergy_le_iff]
      intro i
      change pauliEnergy (hgpGenerators H₁ H₂) (mapP (rT.step i)) ≤ _
      rw [hmap_energy]
      exact rT.pauliEnergy_le_maxEnergy _ i
    · rw [PauliPath.maxEnergy_le_iff]
      intro i
      rw [← hmap_energy]
      exact r'.pauliEnergy_le_maxEnergy _ i

/-- Exact energy barrier of a column-slice elementary canonical logical-`Z` operator
(`main.tex:196, 225-228`): `Δ(pauliZ (x ⊗ e_α, 0)) = Δ_{H₁}(x)`. -/
theorem pauliEnergyBarrier_elementary_col (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {x : V₁ → ZMod 2} {α : V₂} (hα : Pi.single α (1 : ZMod 2) ∉ H₂.generatedBy) :
    pauliEnergyBarrier (hgpGenerators H₁ H₂)
        (PauliOp.pauliZ (ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2)))) =
      classicalVecEnergyBarrier H₁ x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨rC, hrC⟩ := exists_classicalPath_maxEnergy_eq H₁ x
    let rP : PauliPath 1
        (PauliOp.pauliZ (ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2)))) :=
      { length := rC.length
        step := fun i ↦ PauliOp.pauliZ (ofSectors (colMatrix (rC.step i) α) 0)
        start_eq := by
          rw [rC.start_eq]
          have h0 : colMatrix (0 : V₁ → ZMod 2) α = 0 := by ext v₁ v₂; simp
          rw [h0, ofSectors_zero, PauliOp.pauliZ_zero]
        finish_eq := by rw [rC.finish_eq]
        step_weight := fun i ↦ by
          rw [pauliOp_weight_inv_mul_pauliZ]
          have hdist : hammingDist
              (ofSectors (colMatrix (rC.step i.castSucc) α) (0 : Matrix C₁ C₂ (ZMod 2)))
              (ofSectors (colMatrix (rC.step i.succ) α) 0) =
              hammingDist (rC.step i.castSucc) (rC.step i.succ) := by
            rw [hammingDist, hammingDist]
            let emb : V₁ ↪ (V₁ × V₂) ⊕ (C₁ × C₂) :=
              ⟨fun v₁ ↦ Sum.inl (v₁, α),
                fun a b h ↦ by injection h with h'; exact (Prod.mk.inj h').1⟩
            have hemb : ∀ v₁ : V₁, emb v₁ = Sum.inl (v₁, α) := fun _ ↦ rfl
            have hcard :
                #(Finset.univ.filter fun q : (V₁ × V₂) ⊕ (C₁ × C₂) ↦
                  ofSectors (colMatrix (rC.step i.castSucc) α) (0 : Matrix C₁ C₂ (ZMod 2)) q ≠
                    ofSectors (colMatrix (rC.step i.succ) α) 0 q) =
                #((Finset.univ.filter fun v₁ : V₁ ↦
                    rC.step i.castSucc v₁ ≠ rC.step i.succ v₁).map emb) := by
              congr 1
              ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofSectors_inl,
                  colMatrix_apply, Finset.mem_map, hemb, Sum.inl.injEq, Prod.mk.injEq]
                by_cases hv : v₂ = α
                · subst hv; simp
                · simp [hv, Ne.symm hv]
              · simp [hemb]
            rw [hcard, Finset.card_map]
          rw [hdist]
          exact rC.step_dist i }
    have hmax : rP.maxEnergy (hgpGenerators H₁ H₂) = rC.maxEnergy H₁ := by
      have hstep : ∀ i : Fin (rC.length + 1),
          pauliEnergy (hgpGenerators H₁ H₂) (rP.step i) = classicalEnergy H₁ (rC.step i) := by
        intro i
        change pauliEnergy (hgpGenerators H₁ H₂)
            (PauliOp.pauliZ (ofSectors (colMatrix (rC.step i) α) (0 : Matrix C₁ C₂ (ZMod 2)))) = _
        rw [pauliEnergy_hgp_pauliZ, sectorOne_ofSectors, sectorTwo_ofSectors, Matrix.zero_mul,
          add_zero, mul_colMatrix, hammingNormMatrix_colMatrix, classicalEnergy_eq]
      refine le_antisymm ?_ ?_
      · rw [PauliPath.maxEnergy_le_iff]
        intro i
        rw [hstep i]
        exact rC.energy_le_maxEnergy H₁ i
      · rw [ClassicalPath.maxEnergy_le_iff]
        intro i
        rw [← hstep i]
        exact rP.pauliEnergy_le_maxEnergy (hgpGenerators H₁ H₂) i
    exact (pauliEnergyBarrier_le_maxEnergy _ rP).trans_eq (hmax.trans hrC)
  · obtain ⟨r', hsupp, hmax⟩ := lemma_path_within_subset_col H₁ H₂ (x := x) hα
    let rC : ClassicalPath 0 x :=
      { length := r'.length
        step := fun i v₁ ↦ (r'.step i).zVec (.inl (v₁, α))
        start_eq := by ext v₁; rw [r'.start_eq]; simp
        finish_eq := by ext v₁; rw [r'.finish_eq]; simp
        step_dist := fun i ↦ by
          have hz :=
            (hammingDist_zVec_le_weight_inv_mul (r'.step i.castSucc) (r'.step i.succ)).trans
              (r'.step_weight i)
          rw [hammingDist] at hz ⊢
          have hinj : Set.InjOn (fun v₁ : V₁ ↦ (Sum.inl (v₁, α) : (V₁ × V₂) ⊕ (C₁ × C₂)))
              (Finset.univ.filter fun v₁ : V₁ ↦
                (r'.step i.castSucc).zVec (.inl (v₁, α)) ≠ (r'.step i.succ).zVec (.inl (v₁, α))) :=
            fun a _ b _ h ↦ by injection h with h'; exact (Prod.mk.inj h').1
          refine (Finset.card_le_card_of_injOn
            (fun v₁ : V₁ ↦ (Sum.inl (v₁, α) : (V₁ × V₂) ⊕ (C₁ × C₂))) ?_ hinj).trans hz
          intro v₁ hv₁
          simpa using hv₁ }
    have hle : rC.maxEnergy H₁ ≤ r'.maxEnergy (hgpGenerators H₁ H₂) := by
      rw [ClassicalPath.maxEnergy_le_iff]
      intro i
      have hsec1 : sectorOne (r'.step i).zVec = colMatrix (rC.step i) α := by
        ext v₁ v₂
        by_cases hv : v₂ = α
        · subst hv; simp [rC]
        · simp only [sectorOne_apply, colMatrix_apply, hv, ↓reduceIte]
          by_contra hne
          have hmem : Sum.inl (v₁, v₂) ∈ (r'.step i).support :=
            PauliOp.mem_support_iff.mpr (.inr hne)
          obtain ⟨w₁, hw⟩ := hsupp i _ hmem
          injection hw with hw'
          exact hv (Prod.mk.inj hw').2
      have hsec2 : sectorTwo (r'.step i).zVec = 0 := by
        ext c₁ c₂
        simp only [sectorTwo_apply, Matrix.zero_apply]
        by_contra hne
        have hmem : Sum.inr (c₁, c₂) ∈ (r'.step i).support :=
          PauliOp.mem_support_iff.mpr (.inr hne)
        obtain ⟨w₁, hw⟩ := hsupp i _ hmem
        cases hw
      calc classicalEnergy H₁ (rC.step i)
          = hammingNorm (H₁ *ᵥ rC.step i) := classicalEnergy_eq H₁ _
        _ = hammingNormMatrix
              (H₁ * colMatrix (rC.step i) α + (0 : Matrix C₁ C₂ (ZMod 2)) * H₂) := by
            rw [Matrix.zero_mul, add_zero, mul_colMatrix, hammingNormMatrix_colMatrix]
        _ = pauliEnergy (hgpGenerators H₁ H₂) (PauliOp.pauliZ (r'.step i).zVec) := by
            rw [pauliEnergy_hgp_pauliZ, hsec1, hsec2]
        _ ≤ pauliEnergy (hgpGenerators H₁ H₂) (r'.step i) := by
            rw [hgpGenerators_eq, pauliEnergy_css_pauliZ, pauliEnergy_cssStabilizerGenerators]
            exact Nat.le_add_right _ _
        _ ≤ r'.maxEnergy (hgpGenerators H₁ H₂) := r'.pauliEnergy_le_maxEnergy _ i
    exact (classicalVecEnergyBarrier_le_maxEnergy H₁ rC).trans (hle.trans_eq hmax)

/-- Exact energy barrier of a row-slice elementary canonical logical-`Z` operator
(`main.tex:198, 227`): `Δ(pauliZ (0, e_β ⊗ b)) = Δ_{H₂ᵀ}(b)`. -/
theorem pauliEnergyBarrier_elementary_row (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    {β : C₁} {b : C₂ → ZMod 2} (hβ : Pi.single β (1 : ZMod 2) ∉ H₁ᵀ.generatedBy) :
    pauliEnergyBarrier (hgpGenerators H₁ H₂)
        (PauliOp.pauliZ (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b))) =
      classicalVecEnergyBarrier H₂ᵀ b := by
  have hbar := pauliEnergyBarrier_hgp_transposeSwap H₁ H₂
    (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b)
  simp only [Matrix.transpose_zero, transpose_rowMatrix] at hbar
  rw [hbar]
  exact pauliEnergyBarrier_elementary_col H₂ᵀ H₁ᵀ hβ

end PathDeformation

/-! ### 3. Lemma 3, Proposition 1, and exact canonical logical-`Z` barrier -/

section CompositeAndProposition

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

private lemma exists_col_elementary_le_of_sectorOne_ne_zero
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hZ1 : sectorOne z ≠ 0) :
    ∃ (x' : V₁ → ZMod 2) (α : V₂),
      H₁ *ᵥ x' = 0 ∧ x' ≠ 0 ∧ α ∈ J₂ ∧
      pauliEnergyBarrier (hgpGenerators H₁ H₂)
          (PauliOp.pauliZ (ofSectors (colMatrix x' α) (0 : Matrix C₁ C₂ (ZMod 2)))) ≤
        pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) := by
  obtain ⟨hz1, hz2, hz3, hz4⟩ := (isCanonicalZ_iff _ _ _ _ _).mp hz
  have hex_row : ∃ v₁ : V₁, (sectorOne z).row v₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hZ1
    ext v₁ v₂
    exact congrFun (hall v₁) v₂
  obtain ⟨v₁, hv₁⟩ := hex_row
  obtain ⟨L_c, hLc, hdot⟩ :=
    exists_codeword_dotProduct_ne_zero hJ₂ (fun v₂ hv₂ ↦ hz2 v₁ v₂ hv₂) hv₁
  have hex_α : ∃ α : V₂, (sectorOne z).row v₁ α ≠ 0 ∧ L_c α ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdot
    rw [dotProduct]
    refine Finset.sum_eq_zero fun v₂ _ ↦ ?_
    by_cases h1 : (sectorOne z).row v₁ v₂ = 0
    · change (sectorOne z).row v₁ v₂ * L_c v₂ = 0
      rw [h1, zero_mul]
    · rw [hall v₂ h1, mul_zero]
  obtain ⟨α, hα_row, _⟩ := hex_α
  have hαJ₂ : α ∈ J₂ := by
    by_contra hnot
    exact hα_row (hz2 v₁ α hnot)
  let x' : V₁ → ZMod 2 := columnSum (sectorOne z) L_c
  have hx'ker : H₁ *ᵥ x' = 0 := by
    rw [show x' = sectorOne z *ᵥ L_c from columnSum_eq_mulVec (sectorOne z) L_c,
      Matrix.mulVec_mulVec]
    have hH1Z1 : H₁ * sectorOne z = 0 := by
      ext c₁ v₂
      have := congrFun (hz1 v₂) c₁
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    rw [hH1Z1, Matrix.zero_mulVec]
  have hx'ne : x' ≠ 0 := by
    intro h0
    have hv := congrFun h0 v₁
    rw [show x' = sectorOne z *ᵥ L_c from columnSum_eq_mulVec (sectorOne z) L_c] at hv
    exact hdot hv
  obtain ⟨r, hr⟩ := exists_pauliPath_maxEnergy_eq (hgpGenerators H₁ H₂) (PauliOp.pauliZ z)
  let r' := deformPathCol L_c α r
  have hle : pauliEnergyBarrier (hgpGenerators H₁ H₂)
      (PauliOp.pauliZ (ofSectors (colMatrix x' α) (0 : Matrix C₁ C₂ (ZMod 2)))) ≤
      pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) :=
    (pauliEnergyBarrier_le_maxEnergy (hgpGenerators H₁ H₂) r').trans
      ((deformPathCol_maxEnergy_le H₁ H₂ hLc α r).trans_eq hr)
  exact ⟨x', α, hx'ker, hx'ne, hαJ₂, hle⟩

/-- **Lemma 3** (`\label{lemma:energy_barrier_of_composite_logical}`, `main.tex:217-220, 339-391`):
for any nontrivial canonical logical-`Z` operator `z`, there exists an elementary canonical
logical-`Z` operator `e` with `Δ(e) ≤ Δ(z)`. -/
theorem lemma_energy_barrier_of_composite_logical
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hz0 : z ≠ 0) :
    ∃ e : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2,
      IsElementaryCanonicalZ H₁ H₂ J₂ I₁ e ∧
      pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ e) ≤
        pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) := by
  by_cases hZ1 : sectorOne z ≠ 0
  · obtain ⟨x', α, hx'ker, hx'ne, hαJ₂, hle⟩ :=
      exists_col_elementary_le_of_sectorOne_ne_zero hJ₂ hz hZ1
    exact ⟨ofSectors (colMatrix x' α) 0,
      (isElementaryCanonicalZ_iff _ _ _ _ _).mpr (.inl ⟨x', α, hx'ker, hx'ne, hαJ₂, rfl⟩), hle⟩
  · push Not at hZ1
    have hZ2 : sectorTwo z ≠ 0 := by
      intro h0
      exact hz0 (by rw [← ofSectors_sectors z, hZ1, h0, ofSectors_zero])
    obtain ⟨hz1, hz2, hz3, hz4⟩ := (isCanonicalZ_iff _ _ _ _ _).mp hz
    let zT : (C₂ × C₁) ⊕ (V₂ × V₁) → ZMod 2 := ofSectors (sectorTwo z)ᵀ (sectorOne z)ᵀ
    have hzT_can : IsCanonicalZ H₂ᵀ H₁ᵀ I₁ J₂ zT := by
      rw [isCanonicalZ_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c₁
        have hcol : (sectorOne zT).col c₁ = (sectorTwo z).row c₁ := by ext c₂; simp [zT]
        rw [hcol]; exact hz3 c₁
      · intro c₂ c₁ hc₁; simpa [zT] using hz4 c₁ c₂ hc₁
      · intro v₂
        have hrow : (sectorTwo zT).row v₂ = (sectorOne z).col v₂ := by ext v₁; simp [zT]
        rw [hrow]; exact hz1 v₂
      · intro v₂ v₁ hv₂; simpa [zT] using hz2 v₁ v₂ hv₂
    have hZ1T : sectorOne zT ≠ 0 := by
      intro h0
      apply hZ2
      have : (sectorTwo z)ᵀ = 0 := by simpa [zT] using h0
      exact Matrix.transpose_eq_zero.mp this
    obtain ⟨b', β, hb'ker, hb'ne, hβI₁, hleT⟩ :=
      exists_col_elementary_le_of_sectorOne_ne_zero hI₁ hzT_can hZ1T
    have hbar_z : pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) =
        pauliEnergyBarrier (hgpGenerators H₂ᵀ H₁ᵀ) (PauliOp.pauliZ zT) := by
      conv_lhs => rw [← ofSectors_sectors z]
      exact pauliEnergyBarrier_hgp_transposeSwap H₁ H₂ (sectorOne z) (sectorTwo z)
    have hbar_e :
        pauliEnergyBarrier (hgpGenerators H₁ H₂)
          (PauliOp.pauliZ (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b'))) =
        pauliEnergyBarrier (hgpGenerators H₂ᵀ H₁ᵀ)
          (PauliOp.pauliZ (ofSectors (colMatrix b' β) (0 : Matrix V₂ V₁ (ZMod 2)))) := by
      have h := pauliEnergyBarrier_hgp_transposeSwap H₁ H₂
        (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b')
      simpa only [Matrix.transpose_zero, transpose_rowMatrix] using h
    rw [← hbar_z, ← hbar_e] at hleT
    exact ⟨ofSectors 0 (rowMatrix β b'),
      (isElementaryCanonicalZ_iff _ _ _ _ _).mpr (.inr ⟨β, b', hβI₁, hb'ker, hb'ne, rfl⟩), hleT⟩

/-- Infimum form of Lemma 3 (`\label{lemma:energy_barrier_of_composite_logical}`):
for any nontrivial canonical logical-`Z` operator `z`, `Δ(z)` is at least the infimum over
all elementary canonical logical-`Z` operators. -/
theorem iInf_elementaryCanonicalZ_le_of_canonicalZ
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hz0 : z ≠ 0) :
    (⨅ (e : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) (_ : IsElementaryCanonicalZ H₁ H₂ J₂ I₁ e),
        (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ e) : ℕ∞)) ≤
      (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞) := by
  obtain ⟨e, he, hle⟩ := lemma_energy_barrier_of_composite_logical hJ₂ hI₁ hz hz0
  exact iInf_le_of_le e (iInf_le_of_le he (Nat.cast_le.mpr hle))

/-- **Proposition 1** (`\label{proposition:canonical_z_energy_barrier}`, `main.tex:201-206`):
for any nontrivial canonical logical-`Z` operator `z`,
`min (Δ(H₁)) (Δ(H₂ᵀ)) ≤ Δ(z)` (in `ℕ∞`). -/
theorem proposition_canonical_z_energy_barrier
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hz0 : z ≠ 0) :
    min (classicalEnergyBarrierENat H₁) (classicalEnergyBarrierENat H₂ᵀ) ≤
      (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞) := by
  obtain ⟨e, he, hle⟩ := lemma_energy_barrier_of_composite_logical hJ₂ hI₁ hz hz0
  refine le_trans ?_ (Nat.cast_le.mpr hle)
  rcases (isElementaryCanonicalZ_iff _ _ _ _ _).mp he with
    ⟨x, α, hx, hx0, hα, rfl⟩ | ⟨β, b, hβ, hb, hb0, rfl⟩
  · have hα_not := single_notMem_generatedBy_of_mem_complement hJ₂ hα
    rw [pauliEnergyBarrier_elementary_col H₁ H₂ hα_not]
    exact (min_le_left _ _).trans (classicalEnergyBarrierENat_le H₁ hx hx0)
  · have hβ_not := single_notMem_generatedBy_of_mem_complement hI₁ hβ
    rw [pauliEnergyBarrier_elementary_row H₁ H₂ hβ_not]
    exact (min_le_right _ _).trans (classicalEnergyBarrierENat_le H₂ᵀ hb hb0)

/-- Natural-valued form of Proposition 1 (`\label{proposition:canonical_z_energy_barrier}`)
when both `H₁` and `H₂ᵀ` have positive code dimension. -/
theorem proposition_canonical_z_energy_barrier_nat
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    (hk₁ : 0 < Module.finrank (ZMod 2) H₁.checkedBy)
    (hk₂T : 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hz0 : z ≠ 0) :
    min (classicalEnergyBarrier H₁) (classicalEnergyBarrier H₂ᵀ) ≤
      pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) := by
  have h := proposition_canonical_z_energy_barrier hJ₂ hI₁ hz hz0
  rw [classicalEnergyBarrierENat_eq_coe H₁ hk₁, classicalEnergyBarrierENat_eq_coe H₂ᵀ hk₂T] at h
  rw [min_le_iff] at h ⊢
  exact h.imp Nat.cast_le.mp Nat.cast_le.mp

/-- Exact canonical logical-`Z` energy barrier of `hgpCSSCode H₁ H₂` in `ℕ∞`, accounting for
which sectors `(k₁ > 0 ∧ k₂ > 0)` and `(k₁ᵀ > 0 ∧ k₂ᵀ > 0)` are active. -/
noncomputable def hgpCanonicalZBarrierENat (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) : ℕ∞ :=
  min
    (if 0 < Module.finrank (ZMod 2) H₁.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂.checkedBy
      then classicalEnergyBarrierENat H₁ else ⊤)
    (if 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy
      then classicalEnergyBarrierENat H₂ᵀ else ⊤)

omit [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂] in
/-- Explicit formula for `hgpCanonicalZBarrierENat H₁ H₂`. -/
theorem hgpCanonicalZBarrierENat_eq (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpCanonicalZBarrierENat H₁ H₂ =
      min
        (if 0 < Module.finrank (ZMod 2) H₁.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂.checkedBy
          then classicalEnergyBarrierENat H₁ else ⊤)
        (if 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ∧ 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy
          then classicalEnergyBarrierENat H₂ᵀ else ⊤) := by
  rfl

/-- Exact evaluation of the minimum energy barrier over all nontrivial canonical logical-`Z`
operators (`main.tex:196-230`): equals `hgpCanonicalZBarrierENat H₁ H₂`. -/
theorem iInf_canonicalZ_pauliEnergyBarrier_eq
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    (hcardJ₂ : J₂.ncard = Module.finrank (ZMod 2) H₂.checkedBy)
    (hcardI₁ : I₁.ncard = Module.finrank (ZMod 2) H₁ᵀ.checkedBy) :
    (⨅ (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) (_ : IsCanonicalZ H₁ H₂ J₂ I₁ z) (_ : z ≠ 0),
        (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞)) =
      hgpCanonicalZBarrierENat H₁ H₂ := by
  refine le_antisymm ?_ ?_
  · rw [hgpCanonicalZBarrierENat]
    refine le_min ?_ ?_
    · split_ifs with h12
      · have hJ2_ne : J₂.Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite J₂), hcardJ₂]
          exact h12.2
        obtain ⟨α, hα⟩ := hJ2_ne
        obtain ⟨x, hx, hx0, hbar⟩ := exists_codeword_barrier_eq H₁ h12.1
        have hα_not := single_notMem_generatedBy_of_mem_complement hJ₂ hα
        let e := ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2))
        have he_elem : IsElementaryCanonicalZ H₁ H₂ J₂ I₁ e :=
          (isElementaryCanonicalZ_iff _ _ _ _ _).mpr (.inl ⟨x, α, hx, hx0, hα, rfl⟩)
        obtain ⟨he_can, he_ne⟩ := he_elem.isCanonicalZ
        refine iInf_le_of_le e (iInf_le_of_le he_can (iInf_le_of_le he_ne ?_))
        rw [pauliEnergyBarrier_elementary_col H₁ H₂ hα_not, hbar,
          classicalEnergyBarrierENat_eq_coe H₁ h12.1]
      · exact le_top
    · split_ifs with h12T
      · have hI1_ne : I₁.Nonempty := by
          rw [← Set.ncard_pos (Set.toFinite I₁), hcardI₁]
          exact h12T.1
        obtain ⟨β, hβ⟩ := hI1_ne
        obtain ⟨b, hb, hb0, hbar⟩ := exists_codeword_barrier_eq H₂ᵀ h12T.2
        have hβ_not := single_notMem_generatedBy_of_mem_complement hI₁ hβ
        let e := ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b)
        have he_elem : IsElementaryCanonicalZ H₁ H₂ J₂ I₁ e :=
          (isElementaryCanonicalZ_iff _ _ _ _ _).mpr (.inr ⟨β, b, hβ, hb, hb0, rfl⟩)
        obtain ⟨he_can, he_ne⟩ := he_elem.isCanonicalZ
        refine iInf_le_of_le e (iInf_le_of_le he_can (iInf_le_of_le he_ne ?_))
        rw [pauliEnergyBarrier_elementary_row H₁ H₂ hβ_not, hbar,
          classicalEnergyBarrierENat_eq_coe H₂ᵀ h12T.2]
      · exact le_top
  · refine le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hz0 ↦ ?_
    obtain ⟨e, he, hle⟩ := lemma_energy_barrier_of_composite_logical hJ₂ hI₁ hz hz0
    refine le_trans ?_ (Nat.cast_le.mpr hle)
    rw [hgpCanonicalZBarrierENat]
    rcases (isElementaryCanonicalZ_iff _ _ _ _ _).mp he with
      ⟨x, α, hx, hx0, hα, rfl⟩ | ⟨β, b, hβ, hb, hb0, rfl⟩
    · have hk1 : 0 < Module.finrank (ZMod 2) H₁.checkedBy :=
        (exists_nonzero_codeword_iff H₁).mp ⟨x, hx, hx0⟩
      have hα_not := single_notMem_generatedBy_of_mem_complement hJ₂ hα
      obtain ⟨L_c, hLc, hLcα⟩ := exists_codeword_apply_eq_one hα_not
      have hLc0 : L_c ≠ 0 := fun h0 ↦ by
        have : (1 : ZMod 2) = 0 := by simpa [h0] using hLcα.symm
        exact absurd this (by decide)
      have hk2 : 0 < Module.finrank (ZMod 2) H₂.checkedBy :=
        (exists_nonzero_codeword_iff H₂).mp ⟨L_c, hLc, hLc0⟩
      have hcond : 0 < Module.finrank (ZMod 2) H₁.checkedBy ∧
          0 < Module.finrank (ZMod 2) H₂.checkedBy := ⟨hk1, hk2⟩
      refine (min_le_left _ _).trans ?_
      simp only [hcond, and_self, ↓reduceIte, pauliEnergyBarrier_elementary_col H₁ H₂ hα_not]
      exact classicalEnergyBarrierENat_le H₁ hx hx0
    · have hk2T : 0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy :=
        (exists_nonzero_codeword_iff H₂ᵀ).mp ⟨b, hb, hb0⟩
      have hβ_not := single_notMem_generatedBy_of_mem_complement hI₁ hβ
      obtain ⟨L_c, hLc, hLcβ⟩ := exists_codeword_apply_eq_one hβ_not
      have hLc0 : L_c ≠ 0 := fun h0 ↦ by
        have : (1 : ZMod 2) = 0 := by simpa [h0] using hLcβ.symm
        exact absurd this (by decide)
      have hk1T : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy :=
        (exists_nonzero_codeword_iff H₁ᵀ).mp ⟨L_c, hLc, hLc0⟩
      have hcond : 0 < Module.finrank (ZMod 2) H₁ᵀ.checkedBy ∧
          0 < Module.finrank (ZMod 2) H₂ᵀ.checkedBy := ⟨hk1T, hk2T⟩
      refine (min_le_right _ _).trans ?_
      simp only [hcond, and_self, ↓reduceIte, pauliEnergyBarrier_elementary_row H₁ H₂ hβ_not]
      exact classicalEnergyBarrierENat_le H₂ᵀ hb hb0

/-- Every nontrivial canonical logical-`Z` operator has barrier at least
`hgpCanonicalZBarrierENat H₁ H₂`. -/
theorem hgpCanonicalZBarrierENat_le_of_canonicalZ
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    (hcardJ₂ : J₂.ncard = Module.finrank (ZMod 2) H₂.checkedBy)
    (hcardI₁ : I₁.ncard = Module.finrank (ZMod 2) H₁ᵀ.checkedBy)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2}
    (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) (hz0 : z ≠ 0) :
    hgpCanonicalZBarrierENat H₁ H₂ ≤
      (pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) : ℕ∞) := by
  rw [← iInf_canonicalZ_pauliEnergyBarrier_eq hJ₂ hI₁ hcardJ₂ hcardI₁]
  exact iInf_le_of_le z (iInf_le_of_le hz (iInf_le_of_le hz0 le_rfl))

end CompositeAndProposition

end Papers.arxiv_2407_20526
