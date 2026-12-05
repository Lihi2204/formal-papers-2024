

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Beyond directed hypergraphs: heterogeneous hypergraphs and spectral
   centralities", arXiv:2403.11825, https://arxiv.org/abs/2403.11825, DOI:
   https://doi.org/10.1093/comnet/cnae037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Cyclical Hypergraphs, Reversal Parity, Orientation Blindness, and Strong Connectivity

Formalization of Section 4.1 (`subsec:cyclic-hyperedges`) of Contreras-Aso, Criado, and Romance,
*Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*
(`arXiv:2403.11825`), covering:

1. **Cyclical hyperedges and tensors**: `Papers.arxiv_2403_11825.IsCyclical` requiring mode
   transpositions to depend only on permutation parity, characterized equivalently via equal sign
   and via invariance under `alternatingGroup (Fin m)`, together with the canonical cyclical
   hyperedge indicator tensor `Papers.arxiv_2403_11825.cyclicalHyperedgeTensor`.
2. **Total reversal parity and the `m = 4` erratum**: exact formula
   `Equiv.Perm.sign (Fin.revPerm (n := m)) = (-1 : ℤˣ) ^ (m / 2)` and parity criterion
   `m % 4 = 2 ∨ m % 4 = 3`, with an explicit `m = 4` counterexample
   `Papers.arxiv_2403_11825.cyclicalFourWitness` where total reversal fixes the cyclical tensor
   and fails to symmetrize it.
3. **Orientation blindness and undirected counterpart equivalence (`3 ≤ m`)**: for every cyclical
   tensor of order `3 ≤ m`, vector contraction `Hypermatrix.contract` is invariant under ALL mode
   permutations `σ : Equiv.Perm (Fin m)`. Consequently, adding an odd transposition
   `Papers.arxiv_2403_11825.undirectedCounterpart τ T` yields a symmetric tensor with identical
   eigenvectors, doubled spectral radius, and the exact same unique positive unit-sphere
   H-eigenvector centrality (`Hypermatrix.principalEigenvector`). Sharpness at `m = 2` is witnessed
   by `Hypermatrix.finTwoAsymmIrred`.
4. **Strong connectivity under transposition (`3 ≤ m`)**: at `m = 3`, total reversal reverses
   `bensonDigraph` (witnessed by the directed 3-cycle `cyclicalTripleWitness`); for `4 ≤ m`,
   every mode permutation leaves both `bensonMatrix` and `bensonDigraph` completely unchanged
   (witnessed by `cyclicalFourWitness`, whose `bensonDigraph` is the complete loopless digraph
   `K_4`). Unifying both regimes, strong connectivity of `bensonDigraph` is invariant under every
   mode permutation for all `3 ≤ m`.

## Main declarations

- `Papers.arxiv_2403_11825.IsCyclical`, `Papers.arxiv_2403_11825.isCyclical_iff_same_sign`,
  `Papers.arxiv_2403_11825.isCyclical_iff_alternatingGroup`,
  `Papers.arxiv_2403_11825.IsSymmetric.isCyclical`,
  `Papers.arxiv_2403_11825.IsCyclical.transposeTensor`,
  `Papers.arxiv_2403_11825.cyclicalHyperedgeTensor`,
  `Papers.arxiv_2403_11825.isNonneg_cyclicalHyperedgeTensor`,
  `Papers.arxiv_2403_11825.isCyclical_cyclicalHyperedgeTensor`,
  `Papers.arxiv_2403_11825.not_isSymmetric_cyclicalHyperedgeTensor`.
- `Papers.arxiv_2403_11825.sign_revPerm`, `Papers.arxiv_2403_11825.sign_revPerm_eq_neg_one_iff`,
  `Papers.arxiv_2403_11825.sign_revPerm_four`, `Papers.arxiv_2403_11825.cyclicalFourWitness`,
  `Papers.arxiv_2403_11825.isCyclical_cyclicalFourWitness`,
  `Papers.arxiv_2403_11825.not_isSymmetric_cyclicalFourWitness`,
  `Papers.arxiv_2403_11825.transposeTensor_revPerm_cyclicalFourWitness`,
  `Papers.arxiv_2403_11825.not_isSymmetric_add_revPerm_cyclicalFourWitness`.
- `Papers.arxiv_2403_11825.contract_transposeTensor_of_isCyclical`,
  `Papers.arxiv_2403_11825.undirectedCounterpart`,
  `Papers.arxiv_2403_11825.isSymmetric_undirectedCounterpart`,
  `Papers.arxiv_2403_11825.contract_undirectedCounterpart`,
  `Papers.arxiv_2403_11825.isEigenvector_transposeTensor_iff_of_isCyclical`,
  `Papers.arxiv_2403_11825.isEigenvector_undirectedCounterpart_iff`,
  `Papers.arxiv_2403_11825.spectralRadius_transposeTensor_of_isCyclical`,
  `Papers.arxiv_2403_11825.spectralRadius_undirectedCounterpart`,
  `Papers.arxiv_2403_11825.isEigenvector_transposeTensor_spectralRadius_iff_undirectedCounterpart`,
  `Papers.arxiv_2403_11825.eq_unique_pos_eigenvector_undirectedCounterpart`,
  `Papers.arxiv_2403_11825.isCyclical_finTwoAsymmIrred`,
  `Papers.arxiv_2403_11825.contract_transposeTensor_revPerm_finTwoAsymmIrred_ne`.
- `Papers.arxiv_2403_11825.bensonDigraph_transposeTensor_revPerm_three`,
  `Papers.arxiv_2403_11825.cyclicalTripleWitness`,
  `Papers.arxiv_2403_11825.cyclicalTripleWitness_bensonDigraph_adj`,
  `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_cyclicalTripleWitness`,
  `Papers.arxiv_2403_11825.not_isSymmetric_cyclicalTripleWitness`,
  `Papers.arxiv_2403_11825.not_isSymmetric_bensonDigraph_cyclicalTripleWitness`,
  `Papers.arxiv_2403_11825.bensonMatrix_transposeTensor_of_isCyclical`,
  `Papers.arxiv_2403_11825.bensonDigraph_transposeTensor_of_isCyclical`,
  `Papers.arxiv_2403_11825.cyclicalFourWitness_bensonDigraph_adj`,
  `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_cyclicalFourWitness`,
  `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_transposeTensor_iff_of_isCyclical`.

## Source correspondence

- `Sections/cyclical_hypergraphs.tex`,
  `\label{subsec:cyclic-hyperedges}`:
  - Lines 20–25 (cyclical hyperedge definition): `IsCyclical`, `isCyclical_iff_same_sign`,
    `isCyclical_iff_alternatingGroup`, `IsSymmetric.isCyclical`, `IsCyclical.transposeTensor`,
    `cyclicalHyperedgeTensor`.
  - Lines 31–34 (total reversal transposition): `sign_revPerm`, `sign_revPerm_eq_neg_one_iff`,
    `sign_revPerm_four`, `cyclicalFourWitness`, `transposeTensor_revPerm_cyclicalFourWitness`,
    `not_isSymmetric_add_revPerm_cyclicalFourWitness`.
  - Lines 36–44 (`\label{eq:tensor-apply-cyclic}`, orientation blindness and undirected
    counterpart HEC equivalence): `contract_transposeTensor_of_isCyclical`, `undirectedCounterpart`,
    `isSymmetric_undirectedCounterpart`, `contract_undirectedCounterpart`,
    `isEigenvector_transposeTensor_iff_of_isCyclical`, `isEigenvector_undirectedCounterpart_iff`,
    `spectralRadius_transposeTensor_of_isCyclical`, `spectralRadius_undirectedCounterpart`,
    `eq_unique_pos_eigenvector_undirectedCounterpart`, `isCyclical_finTwoAsymmIrred`,
    `contract_transposeTensor_revPerm_finTwoAsymmIrred_ne`.
  - Line 41 (strong connectivity under transposition):
    `bensonDigraph_transposeTensor_revPerm_three`, `cyclicalTripleWitness`,
    `cyclicalTripleWitness_bensonDigraph_adj`, `bensonMatrix_transposeTensor_of_isCyclical`,
    `bensonDigraph_transposeTensor_of_isCyclical`, `cyclicalFourWitness_bensonDigraph_adj`,
    `isStronglyConnected_bensonDigraph_transposeTensor_iff_of_isCyclical`.
-/

@[expose] public section

namespace Papers.arxiv_2403_11825

/-! ### Section 1: Cyclical hyperedges and cyclical hypermatrices -/

section CyclicalDefinition

/-- An order-`m` hypermatrix `T` is cyclical if all odd mode permutations yield the same
transposed tensor and all even mode permutations yield the same transposed tensor. -/
def IsCyclical {m : ℕ} {V R : Type*} (T : Hypermatrix m V R) : Prop :=
  (∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = -1 → Equiv.Perm.sign σ' = -1 →
    T.transposeTensor σ = T.transposeTensor σ') ∧
  (∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = 1 → Equiv.Perm.sign σ' = 1 →
    T.transposeTensor σ = T.transposeTensor σ')

theorem isCyclical_def {m : ℕ} {V R : Type*} (T : Hypermatrix m V R) :
    IsCyclical T =
      ((∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = -1 → Equiv.Perm.sign σ' = -1 →
        T.transposeTensor σ = T.transposeTensor σ') ∧
      (∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = 1 → Equiv.Perm.sign σ' = 1 →
        T.transposeTensor σ = T.transposeTensor σ')) := rfl

@[grind =] theorem isCyclical_iff {m : ℕ} {V R : Type*} (T : Hypermatrix m V R) :
    IsCyclical T ↔
      (∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = -1 → Equiv.Perm.sign σ' = -1 →
        T.transposeTensor σ = T.transposeTensor σ') ∧
      (∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = 1 → Equiv.Perm.sign σ' = 1 →
        T.transposeTensor σ = T.transposeTensor σ') := .rfl

/-- A hypermatrix `T` is cyclical if and only if any two mode permutations with the same sign
produce the same mode-permuted transposition. -/
theorem isCyclical_iff_same_sign {m : ℕ} {V R : Type*} (T : Hypermatrix m V R) :
    IsCyclical T ↔
      ∀ σ σ' : Equiv.Perm (Fin m), Equiv.Perm.sign σ = Equiv.Perm.sign σ' →
        T.transposeTensor σ = T.transposeTensor σ' := by
  constructor
  · intro h σ σ' hsign
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
    · exact h.2 σ σ' h1 (hsign.symm.trans h1)
    · exact h.1 σ σ' hneg (hsign.symm.trans hneg)
  · intro h
    exact ⟨fun σ σ' h1 h2 ↦ h σ σ' (h1.trans h2.symm),
      fun σ σ' h1 h2 ↦ h σ σ' (h1.trans h2.symm)⟩

/-- A hypermatrix `T` is cyclical if and only if it is invariant under every even permutation
`σ ∈ alternatingGroup (Fin m)`. -/
theorem isCyclical_iff_alternatingGroup {m : ℕ} {V R : Type*} (T : Hypermatrix m V R) :
    IsCyclical T ↔ ∀ σ ∈ alternatingGroup (Fin m), T.transposeTensor σ = T := by
  constructor
  · intro h σ hσ
    rw [Equiv.Perm.mem_alternatingGroup] at hσ
    exact (h.2 σ 1 hσ Equiv.Perm.sign_one).trans (Hypermatrix.transposeTensor_one T)
  · intro h
    rw [isCyclical_iff_same_sign]
    intro σ σ' hsign
    let τ : Equiv.Perm (Fin m) := σ.trans σ'.symm
    have hτ_mem : τ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      dsimp only [τ]
      rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, ← hsign]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
      · simp [h1]
      · simp [hneg]
    have hcomp : τ.trans σ' = σ := by
      ext j
      simp [τ]
    calc T.transposeTensor σ = T.transposeTensor (τ.trans σ') := by rw [hcomp]
      _ = (T.transposeTensor τ).transposeTensor σ' :=
            (Hypermatrix.transposeTensor_trans τ σ' T).symm
      _ = T.transposeTensor σ' := by rw [h τ hτ_mem]

/-- Every symmetric hypermatrix is cyclical. -/
theorem IsSymmetric.isCyclical {m : ℕ} {V R : Type*} {T : Hypermatrix m V R}
    (hSym : T.IsSymmetric) : IsCyclical T :=
  (isCyclical_iff_alternatingGroup T).mpr fun σ _ ↦ hSym.transposeTensor_eq σ

/-- Mode-permutation transposition preserves cyclicity. -/
theorem IsCyclical.transposeTensor {m : ℕ} {V R : Type*} {T : Hypermatrix m V R}
    (hCyc : IsCyclical T) (τ : Equiv.Perm (Fin m)) : IsCyclical (T.transposeTensor τ) := by
  rw [isCyclical_iff_same_sign] at hCyc ⊢
  intro σ σ' hsign
  rw [Hypermatrix.transposeTensor_trans, Hypermatrix.transposeTensor_trans]
  exact hCyc (τ.trans σ) (τ.trans σ') (by rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, hsign])

/-- Indicator hypermatrix of the cyclical hyperedge determined by a tuple `t : Fin m → V`, equal
to `1` on `{t ∘ σ | σ ∈ alternatingGroup (Fin m)}` and `0` elsewhere. -/
noncomputable def cyclicalHyperedgeTensor {m : ℕ} {V : Type*} (t : Fin m → V) :
    Hypermatrix m V ℝ :=
  fun u ↦ by classical exact if ∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ then 1 else 0

theorem cyclicalHyperedgeTensor_def {m : ℕ} {V : Type*} (t : Fin m → V) :
    cyclicalHyperedgeTensor t =
      fun u ↦ by classical exact if ∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ then 1 else 0 := rfl

@[simp, grind =] theorem cyclicalHyperedgeTensor_apply {m : ℕ} {V : Type*} (t : Fin m → V)
    (u : Fin m → V) :
    cyclicalHyperedgeTensor t u =
      by classical exact if ∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ then 1 else 0 := rfl

/-- Characterization of the unit entries of `cyclicalHyperedgeTensor t`. -/
theorem cyclicalHyperedgeTensor_eq_one_iff {m : ℕ} {V : Type*} (t u : Fin m → V) :
    cyclicalHyperedgeTensor t u = 1 ↔ ∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ := by
  classical
  rw [cyclicalHyperedgeTensor_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun h' ↦ (h h').elim⟩

/-- Characterization of the strictly positive entries of `cyclicalHyperedgeTensor t`. -/
theorem cyclicalHyperedgeTensor_pos_iff {m : ℕ} {V : Type*} (t u : Fin m → V) :
    0 < cyclicalHyperedgeTensor t u ↔ ∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ := by
  classical
  rw [cyclicalHyperedgeTensor_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ zero_lt_one⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h' ↦ (h h').elim⟩

/-- Every cyclical hyperedge indicator tensor is entrywise nonnegative. -/
theorem isNonneg_cyclicalHyperedgeTensor {m : ℕ} {V : Type*} (t : Fin m → V) :
    (cyclicalHyperedgeTensor t).IsNonneg := fun u ↦ by
  classical
  rw [cyclicalHyperedgeTensor_apply]
  split_ifs <;> norm_num

/-- Every cyclical hyperedge indicator tensor is cyclical. -/
theorem isCyclical_cyclicalHyperedgeTensor {m : ℕ} {V : Type*} (t : Fin m → V) :
    IsCyclical (cyclicalHyperedgeTensor t) := by
  rw [isCyclical_iff_alternatingGroup]
  intro τ hτ
  funext u
  classical
  simp only [Hypermatrix.transposeTensor_apply, cyclicalHyperedgeTensor_apply]
  have hiff : (∃ σ ∈ alternatingGroup (Fin m), u ∘ τ = t ∘ σ) ↔
      (∃ σ ∈ alternatingGroup (Fin m), u = t ∘ σ) := by
    constructor
    · rintro ⟨σ, hσ, hcomp⟩
      refine ⟨σ * τ⁻¹, mul_mem hσ (inv_mem hτ), ?_⟩
      funext j
      have hj := congrFun hcomp (τ⁻¹ j)
      simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hj
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ * τ, mul_mem hσ hτ, rfl⟩
  simp only [hiff]

/-- For `2 ≤ m` and any injective tuple `t : Fin m → V`, `cyclicalHyperedgeTensor t` is not
symmetric. -/
theorem not_isSymmetric_cyclicalHyperedgeTensor {m : ℕ} {V : Type*} (hm : 2 ≤ m)
    {t : Fin m → V} (ht : Function.Injective t) :
    ¬ (cyclicalHyperedgeTensor t).IsSymmetric := by
  intro hSym
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let τ : Equiv.Perm (Fin m) := Equiv.swap i0 i1
  have heq : cyclicalHyperedgeTensor t (t ∘ τ) = cyclicalHyperedgeTensor t t :=
    (Hypermatrix.isSymmetric_iff _).mp hSym τ t
  have h1 : cyclicalHyperedgeTensor t t = 1 :=
    (cyclicalHyperedgeTensor_eq_one_iff t t).mpr ⟨1, one_mem _, rfl⟩
  have hnot : ¬ ∃ σ ∈ alternatingGroup (Fin m), t ∘ τ = t ∘ σ := by
    rintro ⟨σ, hσ, hcomp⟩
    have hτσ : τ = σ := Equiv.ext fun j ↦ ht (congrFun hcomp j)
    have hsign : Equiv.Perm.sign τ = 1 := hτσ ▸ (Equiv.Perm.mem_alternatingGroup.mp hσ)
    have hneg : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap h01
    have hcontra : (-1 : ℤˣ) = 1 := hneg.symm.trans hsign
    exact absurd hcontra (by decide)
  have h0 : cyclicalHyperedgeTensor t (t ∘ τ) = 0 := by
    classical
    rw [cyclicalHyperedgeTensor_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  rw [h0, h1] at heq
  norm_num at heq

end CyclicalDefinition

/-! ### Section 2: Total reversal transposition and the `m = 4` parity erratum -/

section ReversalParity

private def innerFinEquiv (m : ℕ) :
    Fin m ≃ { j : Fin (m + 2) // j ≠ 0 ∧ j ≠ Fin.last (m + 1) } where
  toFun k := ⟨⟨k.val + 1, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega⟩
  invFun j := ⟨j.1.val - 1, by
    have h0 : j.1.val ≠ 0 := fun h ↦ j.2.1 (Fin.ext h)
    have h1 : j.1.val ≠ m + 1 := fun h ↦ j.2.2 (Fin.ext h)
    omega⟩
  left_inv k := Fin.ext (Nat.add_sub_cancel k.val 1)
  right_inv j := Subtype.ext (Fin.ext (by
    have h0 : j.1.val ≠ 0 := fun h ↦ j.2.1 (Fin.ext h)
    dsimp; omega))

private lemma revPerm_add_two_eq (m : ℕ) :
    Fin.revPerm (n := m + 2) =
      (Fin.revPerm (n := m)).extendDomain (innerFinEquiv m) *
        Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1)) := by
  ext j
  simp only [Fin.revPerm_apply, Equiv.Perm.mul_apply]
  let p : Fin (m + 2) → Prop := fun x ↦ x ≠ 0 ∧ x ≠ Fin.last (m + 1)
  by_cases hj0 : j = 0
  · subst hj0
    have hnot : ¬ p (Fin.last (m + 1)) := fun h ↦ h.2 rfl
    rw [Fin.rev_zero, Equiv.swap_apply_left,
      Equiv.Perm.extendDomain_apply_not_subtype (p := p) (Fin.revPerm (n := m))
        (innerFinEquiv m) hnot]
  · by_cases hjl : j = Fin.last (m + 1)
    · subst hjl
      have hnot : ¬ p 0 := fun h ↦ h.1 rfl
      rw [Fin.rev_last, Equiv.swap_apply_right,
        Equiv.Perm.extendDomain_apply_not_subtype (p := p) (Fin.revPerm (n := m))
          (innerFinEquiv m) hnot]
    · have hj_sub : p j := ⟨hj0, hjl⟩
      rw [Equiv.swap_apply_of_ne_of_ne hj0 hjl,
        Equiv.Perm.extendDomain_apply_subtype (p := p) (Fin.revPerm (n := m))
          (innerFinEquiv m) hj_sub]
      have hval0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hvall : j.val ≠ m + 1 := fun h ↦ hjl (Fin.ext h)
      simp only [Fin.val_rev, innerFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Fin.revPerm_apply]
      omega

/-- Exact parity of the total reversal permutation on `Fin m`:
`Equiv.Perm.sign (Fin.revPerm (n := m)) = (-1 : ℤˣ) ^ (m / 2)`. -/
theorem sign_revPerm : ∀ m : ℕ, Equiv.Perm.sign (Fin.revPerm (n := m)) = (-1 : ℤˣ) ^ (m / 2)
  | 0 => by
      have h1 : Fin.revPerm (n := 0) = 1 := Subsingleton.elim _ _
      simp [h1]
  | 1 => by
      have h1 : Fin.revPerm (n := 1) = 1 := Subsingleton.elim _ _
      simp [h1]
  | m + 2 => by
      have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
      rw [revPerm_add_two_eq m, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain,
        Equiv.Perm.sign_swap hne, sign_revPerm m,
        show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ]

/-- Total reversal `Fin.revPerm` on `Fin m` is an odd permutation if and only if
`m % 4 = 2 ∨ m % 4 = 3`. -/
theorem sign_revPerm_eq_neg_one_iff (m : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := m)) = -1 ↔ m % 4 = 2 ∨ m % 4 = 3 := by
  rw [sign_revPerm m]
  have hpow : ∀ k : ℕ, ((-1 : ℤˣ) ^ k = -1) ↔ k % 2 = 1 := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · simp [pow_mul, Nat.mul_mod_right]
    · simp [pow_succ, pow_mul]
  rw [hpow (m / 2)]
  omega

/-- At `m = 4`, total reversal `Fin.revPerm` is an even permutation (`sign = 1`), disproving the
claim that index reversal swaps even and odd permutations for every order `m`. -/
theorem sign_revPerm_four : Equiv.Perm.sign (Fin.revPerm (n := 4)) = 1 := by
  rw [sign_revPerm 4]
  decide

/-- Canonical order-4 cyclical hyperedge indicator tensor on `Fin 4`, witnessing both the total
reversal parity erratum and 2-transitivity of `alternatingGroup (Fin 4)` in `bensonDigraph`. -/
noncomputable def cyclicalFourWitness : Hypermatrix 4 (Fin 4) ℝ :=
  cyclicalHyperedgeTensor (id : Fin 4 → Fin 4)

theorem cyclicalFourWitness_def :
    cyclicalFourWitness = cyclicalHyperedgeTensor (id : Fin 4 → Fin 4) := rfl

@[simp, grind =] theorem cyclicalFourWitness_apply (u : Fin 4 → Fin 4) :
    cyclicalFourWitness u = cyclicalHyperedgeTensor (id : Fin 4 → Fin 4) u := rfl

/-- `cyclicalFourWitness` is cyclical. -/
theorem isCyclical_cyclicalFourWitness : IsCyclical cyclicalFourWitness :=
  isCyclical_cyclicalHyperedgeTensor (id : Fin 4 → Fin 4)

/-- `cyclicalFourWitness` is not symmetric. -/
theorem not_isSymmetric_cyclicalFourWitness : ¬ cyclicalFourWitness.IsSymmetric :=
  not_isSymmetric_cyclicalHyperedgeTensor (by omega) Function.injective_id

/-- Total reversal fixes `cyclicalFourWitness` instead of swapping its even and odd components. -/
theorem transposeTensor_revPerm_cyclicalFourWitness :
    cyclicalFourWitness.transposeTensor Fin.revPerm = cyclicalFourWitness :=
  (isCyclical_iff_alternatingGroup cyclicalFourWitness).mp isCyclical_cyclicalFourWitness
    Fin.revPerm (Equiv.Perm.mem_alternatingGroup.mpr sign_revPerm_four)

/-- Adding the total-reversal transpose to `cyclicalFourWitness` fails to produce a symmetric
hypermatrix. -/
theorem not_isSymmetric_add_revPerm_cyclicalFourWitness :
    ¬ (cyclicalFourWitness + cyclicalFourWitness.transposeTensor Fin.revPerm).IsSymmetric := by
  rw [transposeTensor_revPerm_cyclicalFourWitness]
  intro hSym
  apply not_isSymmetric_cyclicalFourWitness
  rw [Hypermatrix.isSymmetric_iff] at hSym ⊢
  intro σ u
  have h2 := hSym σ u
  simp only [Pi.add_apply] at h2
  linarith

end ReversalParity

/-! ### Section 3: Orientation blindness and undirected counterpart equivalence -/

section OrientationBlindness

/-- **Orientation blindness of tensor contraction (`3 ≤ m`)**: for any cyclical hypermatrix `T` of
order `3 ≤ m`, contracting `T.transposeTensor σ` against `c` agrees with `Hypermatrix.contract T c`
for every permutation `σ : Equiv.Perm (Fin m)`. -/
theorem contract_transposeTensor_of_isCyclical {m : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (hm : 3 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T)
    (σ : Equiv.Perm (Fin m)) (c : V → R) :
    Hypermatrix.contract (T.transposeTensor σ) c = Hypermatrix.contract T c := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · rw [(isCyclical_iff_alternatingGroup T).mp hCyc σ (Equiv.Perm.mem_alternatingGroup.mpr h1)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h01 : (0 : Fin (k + 2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hv
    let τ₀ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin (k + 3)) := Equiv.swap (Fin.succ 0) (Fin.succ 1)
    have hτ_sign : Equiv.Perm.sign τ = -1 :=
      Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne h01)
    have hTσ : T.transposeTensor σ = T.transposeTensor τ :=
      (isCyclical_iff_same_sign T).mp hCyc σ τ (hneg.trans hτ_sign.symm)
    rw [hTσ]
    have hτ0 : τ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    have hτsucc : ∀ j : Fin (k + 2), τ j.succ = (τ₀ j).succ := fun j ↦ by
      dsimp only [τ, τ₀]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hj0)
              (Fin.succ_injective _ |>.ne hj1)]
    let e : (Fin (k + 2) → V) ≃ (Fin (k + 2) → V) :=
      { toFun := fun t ↦ t ∘ τ₀
        invFun := fun t ↦ t ∘ τ₀.symm
        left_inv := fun t ↦ funext fun j ↦ by simp
        right_inv := fun t ↦ funext fun j ↦ by simp }
    funext i
    rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ]
    calc ∑ t : Fin (k + 2) → V,
          (T.transposeTensor τ) (Fin.cons i t) * ∏ j : Fin (k + 2), c (t j)
        = ∑ t : Fin (k + 2) → V, T (Fin.cons i (e t)) * ∏ j : Fin (k + 2), c (e t j) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hcons : Fin.cons i t ∘ τ = Fin.cons i (e t) := by
              funext l
              refine Fin.cases ?_ (fun j ↦ ?_) l
              · simp [Function.comp_apply, hτ0]
              · simp [Function.comp_apply, hτsucc, e]
            rw [Hypermatrix.transposeTensor_apply, hcons]
            exact congrArg (T (Fin.cons i (e t)) * ·) (Equiv.prod_comp τ₀ (c ∘ t)).symm
      _ = ∑ t : Fin (k + 2) → V, T (Fin.cons i t) * ∏ j : Fin (k + 2), c (t j) :=
            Equiv.sum_comp e (fun t ↦ T (Fin.cons i t) * ∏ j : Fin (k + 2), c (t j))

/-- Undirected counterpart `T + T.transposeTensor τ` obtained by summing a cyclical hypermatrix
with its mode-permuted transpose along `τ`. -/
def undirectedCounterpart {m : ℕ} {V R : Type*} [Add R]
    (τ : Equiv.Perm (Fin m)) (T : Hypermatrix m V R) : Hypermatrix m V R :=
  T + T.transposeTensor τ

theorem undirectedCounterpart_def {m : ℕ} {V R : Type*} [Add R]
    (τ : Equiv.Perm (Fin m)) (T : Hypermatrix m V R) :
    undirectedCounterpart τ T = T + T.transposeTensor τ := rfl

@[simp, grind =] theorem undirectedCounterpart_apply {m : ℕ} {V R : Type*} [Add R]
    (τ : Equiv.Perm (Fin m)) (T : Hypermatrix m V R) (u : Fin m → V) :
    undirectedCounterpart τ T u = T u + T (u ∘ τ) := rfl

/-- For any cyclical hypermatrix `T` and any odd permutation `τ`, `undirectedCounterpart τ T` is
fully symmetric. -/
theorem isSymmetric_undirectedCounterpart {m : ℕ} {V R : Type*} [AddCommMagma R]
    {T : Hypermatrix m V R} (hCyc : IsCyclical T) {τ : Equiv.Perm (Fin m)}
    (hτ : Equiv.Perm.sign τ = -1) : (undirectedCounterpart τ T).IsSymmetric := by
  rw [Hypermatrix.isSymmetric_iff_forall_transposeTensor_eq]
  intro σ
  rw [undirectedCounterpart_def, Hypermatrix.transposeTensor_add, Hypermatrix.transposeTensor_trans]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · have hσ : T.transposeTensor σ = T :=
      (isCyclical_iff_alternatingGroup T).mp hCyc σ (Equiv.Perm.mem_alternatingGroup.mpr h1)
    have hτσ : T.transposeTensor (τ.trans σ) = T.transposeTensor τ :=
      (isCyclical_iff_same_sign T).mp hCyc (τ.trans σ) τ (by
        rw [Equiv.Perm.sign_trans, h1, hτ, one_mul])
    rw [hσ, hτσ]
  · have hσ : T.transposeTensor σ = T.transposeTensor τ :=
      (isCyclical_iff_same_sign T).mp hCyc σ τ (hneg.trans hτ.symm)
    have hτσ : T.transposeTensor (τ.trans σ) = T :=
      (isCyclical_iff_alternatingGroup T).mp hCyc (τ.trans σ)
        (Equiv.Perm.mem_alternatingGroup.mpr (by rw [Equiv.Perm.sign_trans, hneg, hτ]; simp))
    rw [hσ, hτσ, add_comm]

/-- Contracting `undirectedCounterpart τ T` against `c` doubles `Hypermatrix.contract T c` for
every cyclical hypermatrix `T` of order `3 ≤ m`. -/
theorem contract_undirectedCounterpart {m : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (hm : 3 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T)
    (τ : Equiv.Perm (Fin m)) (c : V → R) :
    Hypermatrix.contract (undirectedCounterpart τ T) c = (2 : R) • Hypermatrix.contract T c := by
  rw [undirectedCounterpart_def, Hypermatrix.contract_add,
    contract_transposeTensor_of_isCyclical hm hCyc τ c]
  funext i
  simp [two_mul]

/-- For a cyclical hypermatrix `T` of order `3 ≤ m`, mode-permutation transposition preserves and
reflects every H-eigenpair `(μ, c)`. -/
theorem isEigenvector_transposeTensor_iff_of_isCyclical {m : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (hm : 3 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T)
    (σ : Equiv.Perm (Fin m)) (μ : R) (c : V → R) :
    (T.transposeTensor σ).IsEigenvector μ c ↔ T.IsEigenvector μ c := by
  rw [Hypermatrix.isEigenvector_iff, Hypermatrix.isEigenvector_iff,
    contract_transposeTensor_of_isCyclical hm hCyc σ c]

/-- Over any field of characteristic zero (in particular `ℝ` and `ℂ`), `(2 * μ, c)` is an
H-eigenpair of `undirectedCounterpart τ T` if and only if `(μ, c)` is an H-eigenpair of `T`. -/
theorem isEigenvector_undirectedCounterpart_iff {m : ℕ} {V R : Type*} [Fintype V] [Field R]
    [CharZero R] (hm : 3 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T)
    (τ : Equiv.Perm (Fin m)) (μ : R) (c : V → R) :
    (undirectedCounterpart τ T).IsEigenvector (2 * μ) c ↔ T.IsEigenvector μ c := by
  rw [Hypermatrix.isEigenvector_iff, Hypermatrix.isEigenvector_iff,
    contract_undirectedCounterpart hm hCyc τ c]
  constructor
  · rintro ⟨hc, heq⟩
    refine ⟨hc, funext fun i ↦ ?_⟩
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ (two_ne_zero : (2 : R) ≠ 0) (by rw [hi, mul_assoc])
  · rintro ⟨hc, heq⟩
    refine ⟨hc, ?_⟩
    rw [heq, mul_smul]

private lemma isCyclical_toComplex {m : ℕ} {V : Type*} {T : Hypermatrix m V ℝ}
    (hCyc : IsCyclical T) : IsCyclical T.toComplex :=
  (isCyclical_iff_alternatingGroup T.toComplex).mpr fun σ hσ ↦ by
    rw [← Hypermatrix.toComplex_transposeTensor,
      (isCyclical_iff_alternatingGroup T).mp hCyc σ hσ]

private lemma toComplex_undirectedCounterpart {m : ℕ} {V : Type*} (τ : Equiv.Perm (Fin m))
    (T : Hypermatrix m V ℝ) :
    (undirectedCounterpart τ T).toComplex = undirectedCounterpart τ T.toComplex :=
  funext fun u ↦ by
    simp [undirectedCounterpart_apply, Hypermatrix.toComplex_apply]

/-- For a real cyclical hypermatrix `T` of order `3 ≤ m`, every mode-permuted transpose has the
same spectral radius as `T`. -/
theorem spectralRadius_transposeTensor_of_isCyclical {m : ℕ} {V : Type*} [Fintype V]
    (hm : 3 ≤ m) {T : Hypermatrix m V ℝ} (hCyc : IsCyclical T) (σ : Equiv.Perm (Fin m)) :
    (T.transposeTensor σ).spectralRadius = T.spectralRadius := by
  rw [Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def]
  congr 1
  ext t
  constructor <;> rintro ⟨ν, ⟨z, hz⟩, rfl⟩
  · rw [Hypermatrix.toComplex_transposeTensor,
      isEigenvector_transposeTensor_iff_of_isCyclical hm (isCyclical_toComplex hCyc) σ] at hz
    exact ⟨ν, ⟨z, hz⟩, rfl⟩
  · refine ⟨ν, ⟨z, ?_⟩, rfl⟩
    rw [Hypermatrix.toComplex_transposeTensor,
      isEigenvector_transposeTensor_iff_of_isCyclical hm (isCyclical_toComplex hCyc) σ]
    exact hz

/-- For a real cyclical hypermatrix `T` of order `3 ≤ m`, the undirected counterpart
`undirectedCounterpart τ T` has spectral radius `2 * T.spectralRadius`. -/
theorem spectralRadius_undirectedCounterpart {m : ℕ} {V : Type*} [Fintype V]
    (hm : 3 ≤ m) {T : Hypermatrix m V ℝ} (hCyc : IsCyclical T) (τ : Equiv.Perm (Fin m)) :
    (undirectedCounterpart τ T).spectralRadius = 2 * T.spectralRadius := by
  rw [Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def]
  set S : Set ℝ := { t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue T.toComplex μ ∧ t = ‖μ‖ }
  set S' : Set ℝ :=
    { t : ℝ | ∃ ν : ℂ, Hypermatrix.IsEigenvalue (undirectedCounterpart τ T).toComplex ν ∧ t = ‖ν‖ }
  have hS'_eq : S' = (fun s : ℝ ↦ 2 * s) '' S := by
    ext t
    constructor
    · rintro ⟨ν, ⟨z, hz⟩, rfl⟩
      rw [toComplex_undirectedCounterpart,
        show ν = 2 * (ν / 2) by ring,
        isEigenvector_undirectedCounterpart_iff hm (isCyclical_toComplex hCyc) τ] at hz
      refine ⟨‖ν / 2‖, ⟨ν / 2, ⟨z, hz⟩, rfl⟩, ?_⟩
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      ring
    · rintro ⟨s, ⟨μ, ⟨z, hz⟩, rfl⟩, rfl⟩
      refine ⟨2 * μ, ⟨z, ?_⟩, ?_⟩
      · rw [toComplex_undirectedCounterpart,
          isEigenvector_undirectedCounterpart_iff hm (isCyclical_toComplex hCyc) τ]
        exact hz
      · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [hS'_eq]
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · simp [hS0]
  · have hBdd : BddAbove S := Hypermatrix.bddAbove_norm_eigenvalues (by omega) T
    have hBdd' : BddAbove ((fun s : ℝ ↦ 2 * s) '' S) := by
      obtain ⟨M, hM⟩ := hBdd
      exact ⟨2 * M, by rintro _ ⟨s, hs, rfl⟩; linarith [hM hs]⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hSne.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd hs) (by norm_num)
    · have hle : sSup S ≤ sSup ((fun s : ℝ ↦ 2 * s) '' S) / 2 := by
        refine csSup_le hSne fun s hs ↦ ?_
        have hs2 : 2 * s ≤ sSup ((fun x : ℝ ↦ 2 * x) '' S) :=
          le_csSup hBdd' ⟨s, hs, rfl⟩
        linarith
      linarith

/-- For a real cyclical hypermatrix `T` of order `3 ≤ m`, a vector `c` is a
`spectralRadius`-eigenvector of `T.transposeTensor σ` if and only if it is a
`spectralRadius`-eigenvector of `undirectedCounterpart τ T`. -/
theorem isEigenvector_transposeTensor_spectralRadius_iff_undirectedCounterpart {m : ℕ} {V : Type*}
    [Fintype V] (hm : 3 ≤ m) {T : Hypermatrix m V ℝ} (hCyc : IsCyclical T)
    (τ σ : Equiv.Perm (Fin m)) (c : V → ℝ) :
    (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c ↔
      (undirectedCounterpart τ T).IsEigenvector (undirectedCounterpart τ T).spectralRadius c := by
  rw [spectralRadius_transposeTensor_of_isCyclical hm hCyc σ,
    spectralRadius_undirectedCounterpart hm hCyc τ,
    isEigenvector_transposeTensor_iff_of_isCyclical hm hCyc σ,
    isEigenvector_undirectedCounterpart_iff hm hCyc τ]

/-- **HEC equivalence with the undirected counterpart (`3 ≤ m`)**: for a nonnegative cyclical
hypermatrix `T` of order `3 ≤ m` whose `bensonDigraph` is strongly connected, any odd `τ`, and any
`σ`, a unit-sphere vector `c ∈ unitSphereNonneg m V` is the positive `spectralRadius`-eigenvector
of `T.transposeTensor σ` if and only if it equals `principalEigenvector` (the unique positive
`spectralRadius`-eigenvector) of the symmetric `undirectedCounterpart τ T`. -/
theorem eq_unique_pos_eigenvector_undirectedCounterpart {m : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (hm : 3 ≤ m) {T : Hypermatrix m V ℝ} (hNonneg : T.IsNonneg)
    (hCyc : IsCyclical T) (hConn : T.bensonDigraph.IsStronglyConnected)
    {τ : Equiv.Perm (Fin m)} (hτ : Equiv.Perm.sign τ = -1) (σ : Equiv.Perm (Fin m))
    {c : V → ℝ} (hc_sph : c ∈ Hypermatrix.unitSphereNonneg m V) :
    (c ∈ Hypermatrix.posOrthant V ∧
      (T.transposeTensor σ).IsEigenvector (T.transposeTensor σ).spectralRadius c) ↔
    c = Hypermatrix.principalEigenvector (by omega : 2 ≤ m) (undirectedCounterpart τ T) := by
  let U := undirectedCounterpart τ T
  have hUSym : U.IsSymmetric := isSymmetric_undirectedCounterpart hCyc hτ
  have hUNonneg : U.IsNonneg := hNonneg.add (hNonneg.transposeTensor τ)
  have hle : T.bensonDigraph ≤ U.bensonDigraph := by
    rintro u v ⟨x, hx, h1, hx0, hx1⟩
    have hUx : 0 < U x := by
      dsimp only [U]
      rw [undirectedCounterpart_apply]
      linarith [(Hypermatrix.isNonneg_iff T).mp hNonneg (x ∘ τ)]
    exact ⟨x, hUx, h1, hx0, hx1⟩
  have hUIrr : U.IsWeaklyIrreducible :=
    Hypermatrix.isWeaklyIrreducible_of_isStronglyConnected_bensonDigraph (by omega)
      (hConn.mono hle)
  have heig_iff := isEigenvector_transposeTensor_spectralRadius_iff_undirectedCounterpart
    hm hCyc τ σ
  constructor
  · rintro ⟨_, hc_eig⟩
    exact Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
      (by omega) hUSym hUNonneg hUIrr hc_sph ((heig_iff c).mp hc_eig)
  · rintro rfl
    refine ⟨Hypermatrix.principalEigenvector_mem_posOrthant (by omega) hUNonneg hUIrr, ?_⟩
    exact (heig_iff _).mpr
      (Hypermatrix.isEigenvector_principalEigenvector (by omega) hUSym hUNonneg)

/-- Every order-2 hypermatrix is vacuously cyclical (since `alternatingGroup (Fin 2)` is trivial);
in particular `Hypermatrix.finTwoAsymmIrred` is cyclical. -/
theorem isCyclical_finTwoAsymmIrred : IsCyclical Hypermatrix.finTwoAsymmIrred := by
  rw [isCyclical_iff_alternatingGroup]
  intro σ hσ
  have h1 : σ = 1 := by
    have h0lt : (σ 0).val < 2 := (σ 0).isLt
    have h1lt : (σ 1).val < 2 := (σ 1).isLt
    have hne : (σ 0).val ≠ (σ 1).val := fun h ↦
      absurd (σ.injective (Fin.ext h)) (by decide)
    by_cases h0 : (σ 0).val = 0
    · have h0' : σ 0 = 0 := Fin.ext h0
      have h1' : σ 1 = 1 := Fin.ext (by omega)
      exact Equiv.ext fun i ↦ by fin_cases i <;> simp [h0', h1']
    · have h0' : σ 0 = 1 := Fin.ext (by omega)
      have h1' : σ 1 = 0 := Fin.ext (by omega)
      have hswap : σ = Equiv.swap (0 : Fin 2) 1 :=
        Equiv.ext fun i ↦ by fin_cases i <;> simp [h0', h1']
      have hneg : Equiv.Perm.sign σ = -1 := hswap ▸ Equiv.Perm.sign_swap (by decide)
      have hpos : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
      exact absurd (hneg.symm.trans hpos) (by decide)
  rw [h1, Hypermatrix.transposeTensor_one]

/-- **Sharpness at `m = 2`**: orientation blindness of `Hypermatrix.contract` fails at order `2`,
witnessed by `Hypermatrix.finTwoAsymmIrred` under `Fin.revPerm`. -/
theorem contract_transposeTensor_revPerm_finTwoAsymmIrred_ne :
    Hypermatrix.contract (Hypermatrix.finTwoAsymmIrred.transposeTensor Fin.revPerm) ![1, 2] ≠
      Hypermatrix.contract Hypermatrix.finTwoAsymmIrred ![1, 2] := by
  intro heq
  have h0 := congrFun heq 0
  rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ,
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun j ↦ (Hypermatrix.finTwoAsymmIrred.transposeTensor Fin.revPerm)
        (Fin.cons 0 (fun _ ↦ j)) * ![1, 2] j) (fun _ ↦ by simp),
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun j ↦ Hypermatrix.finTwoAsymmIrred (Fin.cons 0 (fun _ ↦ j)) * ![1, 2] j)
      (fun _ ↦ by simp)] at h0
  simp [Hypermatrix.transposeTensor_apply, Hypermatrix.finTwoAsymmIrred_apply,
    Fin.revPerm_apply] at h0

end OrientationBlindness

/-! ### Section 4: Strong connectivity of cyclical hypergraphs under transposition -/

section StrongConnectivity

/-- At order `m = 3`, total reversal of a cyclical hypermatrix reverses its `bensonDigraph`. -/
theorem bensonDigraph_transposeTensor_revPerm_three {V R : Type*} [Zero R] [LT R]
    {T : Hypermatrix 3 V R} (hCyc : IsCyclical T) :
    (T.transposeTensor Fin.revPerm).bensonDigraph = T.bensonDigraph.reverse := by
  have hrev_sign : Equiv.Perm.sign (Fin.revPerm (n := 3)) = -1 := by
    rw [sign_revPerm 3]; decide
  have hswap_sign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hT : T.transposeTensor Fin.revPerm = T.transposeTensor (Equiv.swap (0 : Fin 3) 1) :=
    (isCyclical_iff_same_sign T).mp hCyc Fin.revPerm (Equiv.swap 0 1)
      (hrev_sign.trans hswap_sign.symm)
  rw [hT]
  ext u v
  rw [Hypermatrix.bensonDigraph_adj, Digraph.reverse_adj, Hypermatrix.bensonDigraph_adj]
  constructor
  · rintro ⟨x, hx, h1, hx0, hx1⟩
    refine ⟨x ∘ Equiv.swap (0 : Fin 3) 1, by simpa using hx, h1, ?_, ?_⟩
    · simpa [Function.comp_apply] using hx1
    · simpa [Function.comp_apply] using hx0
  · rintro ⟨y, hy, h1, hy0, hy1⟩
    refine ⟨y ∘ Equiv.swap (0 : Fin 3) 1, ?_, h1, ?_, ?_⟩
    · have hcomp : (y ∘ Equiv.swap (0 : Fin 3) 1) ∘ Equiv.swap (0 : Fin 3) 1 = y :=
        funext fun j ↦ by simp [Function.comp_apply]
      simpa [Hypermatrix.transposeTensor_apply, hcomp] using hy
    · simpa [Function.comp_apply] using hy1
    · simpa [Function.comp_apply] using hy0

/-- Canonical order-3 cyclical hyperedge indicator tensor on `Fin 3`, whose `bensonDigraph` is the
directed 3-cycle `C_3`. -/
noncomputable def cyclicalTripleWitness : Hypermatrix 3 (Fin 3) ℝ :=
  cyclicalHyperedgeTensor (id : Fin 3 → Fin 3)

theorem cyclicalTripleWitness_def :
    cyclicalTripleWitness = cyclicalHyperedgeTensor (id : Fin 3 → Fin 3) := rfl

@[simp, grind =] theorem cyclicalTripleWitness_apply (u : Fin 3 → Fin 3) :
    cyclicalTripleWitness u = cyclicalHyperedgeTensor (id : Fin 3 → Fin 3) u := rfl

/-- The `bensonDigraph` of `cyclicalTripleWitness` is the directed 3-cycle `0 → 1 → 2 → 0`. -/
theorem cyclicalTripleWitness_bensonDigraph_adj (u v : Fin 3) :
    cyclicalTripleWitness.bensonDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [Hypermatrix.bensonDigraph_adj]
  constructor
  · rintro ⟨x, hx, _, hx0, hx1⟩
    rw [cyclicalTripleWitness_apply, cyclicalHyperedgeTensor_pos_iff] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    have hsign : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.mp hσ
    have h0 : σ 0 = u := hx0
    have h1 : σ 1 = v := hx1
    have hne01 : u ≠ v := fun h ↦ absurd (σ.injective (h0.trans (h.trans h1.symm))) (by decide)
    have hne02 : (σ 2).val ≠ u.val := fun h ↦
      absurd (σ.injective ((Fin.ext h).trans h0.symm)) (by decide)
    have hne12 : (σ 2).val ≠ v.val := fun h ↦
      absurd (σ.injective ((Fin.ext h).trans h1.symm)) (by decide)
    have h2lt : (σ 2).val < 3 := (σ 2).isLt
    fin_cases u <;> fin_cases v
    · exact (hne01 rfl).elim
    · exact .inl ⟨rfl, rfl⟩
    · have h2 : σ 2 = 1 := Fin.ext (by simp at hne02 hne12; omega)
      have hsw : σ = Equiv.swap (1 : Fin 3) 2 :=
        Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
      exact absurd ((hsw ▸ Equiv.Perm.sign_swap (by decide)).symm.trans hsign) (by decide)
    · have h2 : σ 2 = 2 := Fin.ext (by simp at hne02 hne12; omega)
      have hsw : σ = Equiv.swap (0 : Fin 3) 1 :=
        Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
      exact absurd ((hsw ▸ Equiv.Perm.sign_swap (by decide)).symm.trans hsign) (by decide)
    · exact (hne01 rfl).elim
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · have h2 : σ 2 = 0 := Fin.ext (by simp at hne02 hne12; omega)
      have hsw : σ = Equiv.swap (0 : Fin 3) 2 :=
        Equiv.ext fun i ↦ by fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne]
      exact absurd ((hsw ▸ Equiv.Perm.sign_swap (by decide)).symm.trans hsign) (by decide)
    · exact (hne01 rfl).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(1 : Equiv.Perm (Fin 3)),
        (cyclicalHyperedgeTensor_pos_iff _ _).mpr ⟨1, one_mem _, rfl⟩, by omega, rfl, rfl⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hσ : σ ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]; simp [σ]
      exact ⟨σ, (cyclicalHyperedgeTensor_pos_iff _ _).mpr ⟨σ, hσ, rfl⟩, by omega,
        by decide, by decide⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
      have hσ : σ ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]; simp [σ]
      exact ⟨σ, (cyclicalHyperedgeTensor_pos_iff _ _).mpr ⟨σ, hσ, rfl⟩, by omega,
        by decide, by decide⟩

/-- The `bensonDigraph` of `cyclicalTripleWitness` is strongly connected. -/
theorem isStronglyConnected_bensonDigraph_cyclicalTripleWitness :
    cyclicalTripleWitness.bensonDigraph.IsStronglyConnected := fun u v ↦ by
  have h01 : cyclicalTripleWitness.bensonDigraph.Adj 0 1 :=
    (cyclicalTripleWitness_bensonDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)
  have h12 : cyclicalTripleWitness.bensonDigraph.Adj 1 2 :=
    (cyclicalTripleWitness_bensonDigraph_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have h20 : cyclicalTripleWitness.bensonDigraph.Adj 2 0 :=
    (cyclicalTripleWitness_bensonDigraph_adj 2 0).mpr (.inr (.inr ⟨rfl, rfl⟩))
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact .refl
  · exact .single h12
  · exact .single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

/-- `cyclicalTripleWitness` is not symmetric as a hypermatrix. -/
theorem not_isSymmetric_cyclicalTripleWitness : ¬ cyclicalTripleWitness.IsSymmetric :=
  not_isSymmetric_cyclicalHyperedgeTensor (by omega) Function.injective_id

/-- The `bensonDigraph` of `cyclicalTripleWitness` is not symmetric as a digraph. -/
theorem not_isSymmetric_bensonDigraph_cyclicalTripleWitness :
    ¬ cyclicalTripleWitness.bensonDigraph.IsSymmetric := by
  intro hSym
  have h01 : cyclicalTripleWitness.bensonDigraph.Adj 0 1 :=
    (cyclicalTripleWitness_bensonDigraph_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)
  have h10 : cyclicalTripleWitness.bensonDigraph.Adj 1 0 := hSym h01
  rw [cyclicalTripleWitness_bensonDigraph_adj] at h10
  simp at h10

/-- For every cyclical hypermatrix `T` of order `4 ≤ m`, every mode permutation `σ` leaves the
projected Benson matrix `T.bensonMatrix` completely unchanged. -/
theorem bensonMatrix_transposeTensor_of_isCyclical {m : ℕ} {V R : Type*} [Fintype V]
    [AddCommMonoid R] (hm : 4 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T)
    (σ : Equiv.Perm (Fin m)) :
    (T.transposeTensor σ).bensonMatrix = T.bensonMatrix := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · rw [(isCyclical_iff_alternatingGroup T).mp hCyc σ (Equiv.Perm.mem_alternatingGroup.mpr h1)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h01 : (0 : Fin (k + 2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hv
    let τ₀ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin (k + 4)) :=
      Equiv.swap (Fin.succ (Fin.succ 0)) (Fin.succ (Fin.succ 1))
    have hτ_sign : Equiv.Perm.sign τ = -1 :=
      Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne h01))
    have hTσ : T.transposeTensor σ = T.transposeTensor τ :=
      (isCyclical_iff_same_sign T).mp hCyc σ τ (hneg.trans hτ_sign.symm)
    rw [hTσ]
    have hτ0 : τ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    have hτ1 : τ (Fin.succ 0) = Fin.succ 0 :=
      Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _).symm)
        (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _).symm)
    have hτss : ∀ j : Fin (k + 2), τ j.succ.succ = (τ₀ j).succ.succ := fun j ↦ by
      dsimp only [τ, τ₀]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1,
            Equiv.swap_apply_of_ne_of_ne
              (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hj0))
              (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hj1))]
    let e : (Fin (k + 2) → V) ≃ (Fin (k + 2) → V) :=
      { toFun := fun t ↦ t ∘ τ₀
        invFun := fun t ↦ t ∘ τ₀.symm
        left_inv := fun t ↦ funext fun j ↦ by simp
        right_inv := fun t ↦ funext fun j ↦ by simp }
    ext i j
    rw [Hypermatrix.bensonMatrix_apply_succ_succ, Hypermatrix.bensonMatrix_apply_succ_succ]
    calc ∑ t : Fin (k + 2) → V, (T.transposeTensor τ) (Fin.cons i (Fin.cons j t))
        = ∑ t : Fin (k + 2) → V, T (Fin.cons i (Fin.cons j (e t))) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hcons : Fin.cons i (Fin.cons j t) ∘ τ = Fin.cons i (Fin.cons j (e t)) := by
              funext l
              refine Fin.cases ?_ (fun l' ↦ Fin.cases ?_ (fun l'' ↦ ?_) l') l
              · simp [Function.comp_apply, hτ0]
              · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero]
                rw [hτ1]; rfl
              · simp [Function.comp_apply, hτss, e]
            rw [Hypermatrix.transposeTensor_apply, hcons]
      _ = ∑ t : Fin (k + 2) → V, T (Fin.cons i (Fin.cons j t)) :=
            Equiv.sum_comp e (fun t ↦ T (Fin.cons i (Fin.cons j t)))

/-- For every cyclical hypermatrix `T` of order `4 ≤ m`, every mode permutation `σ` leaves
`T.bensonDigraph` completely unchanged. -/
theorem bensonDigraph_transposeTensor_of_isCyclical {m : ℕ} {V R : Type*} [Zero R] [LT R]
    (hm : 4 ≤ m) {T : Hypermatrix m V R} (hCyc : IsCyclical T) (σ : Equiv.Perm (Fin m)) :
    (T.transposeTensor σ).bensonDigraph = T.bensonDigraph := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
  · rw [(isCyclical_iff_alternatingGroup T).mp hCyc σ (Equiv.Perm.mem_alternatingGroup.mpr h1)]
  · let i2 : Fin m := ⟨2, by omega⟩
    let i3 : Fin m := ⟨3, by omega⟩
    have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
    let τ : Equiv.Perm (Fin m) := Equiv.swap i2 i3
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap h23
    have hTσ : T.transposeTensor σ = T.transposeTensor τ :=
      (isCyclical_iff_same_sign T).mp hCyc σ τ (hneg.trans hτ_sign.symm)
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [i2, Fin.ext_iff]) (by simp [i3, Fin.ext_iff])
    have hτ1 : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [i2, Fin.ext_iff]) (by simp [i3, Fin.ext_iff])
    rw [hTσ]
    ext u v
    rw [Hypermatrix.bensonDigraph_adj, Hypermatrix.bensonDigraph_adj]
    constructor
    · rintro ⟨x, hx, h1, hx0, hx1⟩
      refine ⟨x ∘ τ, by simpa [Hypermatrix.transposeTensor_apply] using hx, h1, ?_, ?_⟩
      · simpa [Function.comp_apply, hτ0] using hx0
      · simpa [Function.comp_apply, hτ1] using hx1
    · rintro ⟨y, hy, h1, hy0, hy1⟩
      refine ⟨y ∘ τ, ?_, h1, ?_, ?_⟩
      · have hcomp : (y ∘ τ) ∘ τ = y := funext fun j ↦ by simp [Function.comp_apply, τ]
        simpa [Hypermatrix.transposeTensor_apply, hcomp] using hy
      · simpa [Function.comp_apply, hτ0] using hy0
      · simpa [Function.comp_apply, hτ1] using hy1

/-- The `bensonDigraph` of `cyclicalFourWitness` is the complete loopless digraph `K_4`
(`Adj u v ↔ u ≠ v`), rather than the directed 4-cycle `C_4`. -/
theorem cyclicalFourWitness_bensonDigraph_adj (u v : Fin 4) :
    cyclicalFourWitness.bensonDigraph.Adj u v ↔ u ≠ v := by
  rw [Hypermatrix.bensonDigraph_adj]
  constructor
  · rintro ⟨x, hx, _, rfl, rfl⟩
    rw [cyclicalFourWitness_apply, cyclicalHyperedgeTensor_pos_iff] at hx
    obtain ⟨σ, _, rfl⟩ := hx
    exact fun h ↦ absurd (congrArg Fin.val (σ.injective h)) (by norm_num)
  · intro huv
    let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 u
    let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap (σ₁ 1) v * σ₁
    have hσ₀0 : σ₀ 0 = u := by
      have hu1 : u ≠ σ₁ 1 := by
        intro h
        have h01 : (0 : Fin 4) = 1 := σ₁.injective (by simpa [σ₁] using h)
        exact absurd h01 (by decide)
      simp [σ₀, σ₁, Equiv.swap_apply_of_ne_of_ne hu1 huv]
    have hσ₀1 : σ₀ 1 = v := by simp [σ₀]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | hneg
    · refine ⟨σ₀, ?_, by omega, hσ₀0, hσ₀1⟩
      rw [cyclicalFourWitness_apply, cyclicalHyperedgeTensor_pos_iff]
      exact ⟨σ₀, Equiv.Perm.mem_alternatingGroup.mpr h1, rfl⟩
    · let σ : Equiv.Perm (Fin 4) := σ₀ * Equiv.swap 2 3
      have hσ_mem : σ ∈ alternatingGroup (Fin 4) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        simp [σ, Equiv.Perm.sign_mul, hneg, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
      have hσ0 : σ 0 = u := by
        simpa [σ, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
          (by decide : (0 : Fin 4) ≠ 3)] using hσ₀0
      have hσ1 : σ 1 = v := by
        simpa [σ, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
          (by decide : (1 : Fin 4) ≠ 3)] using hσ₀1
      refine ⟨σ, ?_, by omega, hσ0, hσ1⟩
      rw [cyclicalFourWitness_apply, cyclicalHyperedgeTensor_pos_iff]
      exact ⟨σ, hσ_mem, rfl⟩

/-- The `bensonDigraph` of `cyclicalFourWitness` is strongly connected. -/
theorem isStronglyConnected_bensonDigraph_cyclicalFourWitness :
    cyclicalFourWitness.bensonDigraph.IsStronglyConnected := fun u v ↦ by
  by_cases huv : u = v
  · subst huv; exact .refl
  · exact .single ((cyclicalFourWitness_bensonDigraph_adj u v).mpr huv)

/-- **Unified strong-connectivity invariance (`3 ≤ m`)**: for every cyclical hypermatrix `T` of
order `3 ≤ m` and every mode permutation `σ : Equiv.Perm (Fin m)`, strong connectivity of
`bensonDigraph` is preserved and reflected by `T.transposeTensor σ`. -/
theorem isStronglyConnected_bensonDigraph_transposeTensor_iff_of_isCyclical {m : ℕ}
    {V R : Type*} [Zero R] [LT R] (hm : 3 ≤ m) {T : Hypermatrix m V R}
    (hCyc : IsCyclical T) (σ : Equiv.Perm (Fin m)) :
    (T.transposeTensor σ).bensonDigraph.IsStronglyConnected ↔
      T.bensonDigraph.IsStronglyConnected := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm4
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
    · rw [(isCyclical_iff_alternatingGroup T).mp hCyc σ (Equiv.Perm.mem_alternatingGroup.mpr h1)]
    · have hrev_sign : Equiv.Perm.sign (Fin.revPerm (n := 3)) = -1 := by
        rw [sign_revPerm 3]; decide
      have hT : T.transposeTensor σ = T.transposeTensor Fin.revPerm :=
        (isCyclical_iff_same_sign T).mp hCyc σ Fin.revPerm (hneg.trans hrev_sign.symm)
      rw [hT, bensonDigraph_transposeTensor_revPerm_three hCyc,
        Digraph.isStronglyConnected_reverse_iff]
  · rw [bensonDigraph_transposeTensor_of_isCyclical hm4 hCyc σ]

end StrongConnectivity

end Papers.arxiv_2403_11825
