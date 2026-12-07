module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.SpectralPolytopeEquiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Contraction Conditions for Higher-Order Reduced Density Matrices

Formalization of Section 5.3 (`Eqs. (61)–(63)`) of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordered multi-fermion Fock operators**: `fockCreateList`, `fockAnnihilList`,
   `fockCreateSubset`, `fockAnnihilSubset`, Hilbert adjointness (`inner_fockCreateSubset_eq`),
   Slater basis projector identities, sorted insertion formulas, and
   `oneBody_basisFun_coeff_smul`.
2. **Normalized `p`-particle partial trace and contraction (`Eqs. (61)–(63)`)**:
   `pPartialTraceOp`, `trace_pPartialTraceOp_eq`, Hermiticity
   (`pPartialTraceOp_matrix_isHermitian`), positivity (`pPartialTraceOp_matrix_posSemidef`),
   `pBodyOrbitalRDM`, `relaxedPRDMSet`, `pBodyOrbitalRDM_mem_relaxedOrbitalRDMs`, and
   `pBodyOrbitalRDM_eigenvalues_mem_spectralPolytopeVRep`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 5.3
  (`w-spin-v5quantum.tex:683–705`).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2412_01805

open Finset

section MultiFermionOperators

/-- Ordered product of fermionic creation operators `f_{a_1}^† ⋯ f_{a_p}^†` on Fock space. -/
noncomputable def fockCreateList {d : ℕ} :
    List (SpinOrbital d) → FermionFockSpace d →ₗ[ℂ] FermionFockSpace d
  | [] => LinearMap.id
  | a :: l => fockCreation (ofLex a).1 (ofLex a).2 ∘ₗ fockCreateList l

/-- Definitional unfolding of `fockCreateList`. -/
theorem fockCreateList_def {d : ℕ} (l : List (SpinOrbital d)) :
    fockCreateList l = match l with
      | [] => LinearMap.id
      | a :: t => fockCreation (ofLex a).1 (ofLex a).2 ∘ₗ fockCreateList t := by
  cases l <;> rfl

/-- Evaluation of `fockCreateList` on the empty list. -/
@[simp] theorem fockCreateList_nil {d : ℕ} :
    fockCreateList ([] : List (SpinOrbital d)) = LinearMap.id := by rfl

/-- Evaluation of `fockCreateList` on a cons list. -/
@[simp] theorem fockCreateList_cons {d : ℕ} (a : SpinOrbital d) (l : List (SpinOrbital d)) :
    fockCreateList (a :: l) =
      fockCreation (ofLex a).1 (ofLex a).2 ∘ₗ fockCreateList l := by rfl

/-- Ordered product of fermionic annihilation operators `f_{a_p} ⋯ f_{a_1}` on Fock space. -/
noncomputable def fockAnnihilList {d : ℕ} :
    List (SpinOrbital d) → FermionFockSpace d →ₗ[ℂ] FermionFockSpace d
  | [] => LinearMap.id
  | a :: l => fockAnnihilList l ∘ₗ fockAnnihilation (ofLex a).1 (ofLex a).2

/-- Definitional unfolding of `fockAnnihilList`. -/
theorem fockAnnihilList_def {d : ℕ} (l : List (SpinOrbital d)) :
    fockAnnihilList l = match l with
      | [] => LinearMap.id
      | a :: t => fockAnnihilList t ∘ₗ fockAnnihilation (ofLex a).1 (ofLex a).2 := by
  cases l <;> rfl

/-- Evaluation of `fockAnnihilList` on the empty list. -/
@[simp] theorem fockAnnihilList_nil {d : ℕ} :
    fockAnnihilList ([] : List (SpinOrbital d)) = LinearMap.id := by rfl

/-- Evaluation of `fockAnnihilList` on a cons list. -/
@[simp] theorem fockAnnihilList_cons {d : ℕ} (a : SpinOrbital d) (l : List (SpinOrbital d)) :
    fockAnnihilList (a :: l) =
      fockAnnihilList l ∘ₗ fockAnnihilation (ofLex a).1 (ofLex a).2 := by rfl

/-- Ordered creation word associated to a finite set `s` of spin-orbitals. -/
noncomputable def fockCreateSubset {d : ℕ} (s : Finset (SpinOrbital d)) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  fockCreateList (s.sort (· ≤ ·))

/-- Definitional unfolding of `fockCreateSubset`. -/
theorem fockCreateSubset_def {d : ℕ} (s : Finset (SpinOrbital d)) :
    fockCreateSubset s = fockCreateList (s.sort (· ≤ ·)) := by rfl

/-- Ordered annihilation word associated to a finite set `s` of spin-orbitals. -/
noncomputable def fockAnnihilSubset {d : ℕ} (s : Finset (SpinOrbital d)) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  fockAnnihilList (s.sort (· ≤ ·))

/-- Definitional unfolding of `fockAnnihilSubset`. -/
theorem fockAnnihilSubset_def {d : ℕ} (s : Finset (SpinOrbital d)) :
    fockAnnihilSubset s = fockAnnihilList (s.sort (· ≤ ·)) := by rfl

/-- Exact Hilbert adjointness between `fockCreateList` and `fockAnnihilList`. -/
theorem inner_fockCreateList_eq {d : ℕ} (l : List (SpinOrbital d)) (ψ φ : FermionFockSpace d) :
    ⟪fockCreateList l ψ, φ⟫_ℂ = ⟪ψ, fockAnnihilList l φ⟫_ℂ := by
  induction l generalizing ψ φ with
  | nil => rfl
  | cons a t ih =>
    rw [fockCreateList_cons, fockAnnihilList_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      inner_fockCreation_eq, ih]

/-- Exact Hilbert adjointness between `fockCreateSubset` and `fockAnnihilSubset`. -/
theorem inner_fockCreateSubset_eq {d : ℕ} (s : Finset (SpinOrbital d))
    (ψ φ : FermionFockSpace d) :
    ⟪fockCreateSubset s ψ, φ⟫_ℂ = ⟪ψ, fockAnnihilSubset s φ⟫_ℂ :=
  inner_fockCreateList_eq (s.sort (· ≤ ·)) ψ φ

/-- Exact Hilbert adjointness between `fockAnnihilSubset` and `fockCreateSubset`. -/
theorem inner_fockAnnihilSubset_eq {d : ℕ} (s : Finset (SpinOrbital d))
    (ψ φ : FermionFockSpace d) :
    ⟪fockAnnihilSubset s ψ, φ⟫_ℂ = ⟪ψ, fockCreateSubset s φ⟫_ℂ := by
  rw [← inner_conj_symm (fockAnnihilSubset s ψ) φ, ← inner_fockCreateSubset_eq, inner_conj_symm]

private lemma basisFun_apply_ite_local {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    EuclideanSpace.basisFun ι ℂ a b = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single a (1 : ℂ)).ofLp b = _
  rw [EuclideanSpace.single, PiLp.single_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
  · simp only [hab, Ne.symm hab, ↓reduceIte]

private lemma fockEmbed_basisFun {N d : ℕ} (u : { s : Finset (SpinOrbital d) // s.card = N }) :
    fockEmbed N d (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u) =
      EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ u.1 := by
  ext s
  rw [fockEmbed_apply, basisFun_apply_ite_local]
  by_cases hs : s.card = N
  · simp only [hs, ↓reduceDIte, basisFun_apply_ite_local]
    by_cases hus : u.1 = s
    · have hu : u = ⟨s, hs⟩ := Subtype.ext hus
      simp only [hu, ↓reduceIte]
    · have hu : u ≠ ⟨s, hs⟩ := fun h ↦ hus (congrArg Subtype.val h)
      simp only [hu, hus, ↓reduceIte]
  · simp only [hs, ↓reduceDIte]
    symm
    exact ite_eq_right_iff.mpr fun (h : u.1 = s) ↦ absurd (h ▸ u.2) hs

private lemma fockCreation_basisFun {d : ℕ} (a : SpinOrbital d) (s : Finset (SpinOrbital d)) :
    fockCreation (ofLex a).1 (ofLex a).2
        (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      if a ∈ s then 0
      else (-1 : ℂ) ^ (s.filter (· < a)).card •
        EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (insert a s) := by
  ext t
  rw [fockCreation_apply, toLex_ofLex]
  by_cases has : a ∈ s
  · simp only [has, ↓reduceIte, PiLp.zero_apply]
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte, basisFun_apply_ite_local]
      rw [ite_eq_right_iff.mpr fun (heq : s = t.erase a) ↦
        False.elim (Finset.notMem_erase a t (heq ▸ has)), mul_zero]
    · simp only [hat, ↓reduceIte]
  · simp only [has, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    by_cases hteq : insert a s = t
    · subst hteq
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert has,
        basisFun_apply_ite_local, mul_one, Finset.filter_insert]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl a h)]
    · simp only [basisFun_apply_ite_local, hteq, ↓reduceIte, mul_zero]
      by_cases hat : a ∈ t
      · simp only [hat, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun (h : s = t.erase a) ↦
          False.elim (hteq (by rw [h, Finset.insert_erase hat])), mul_zero]
      · simp only [hat, ↓reduceIte]

private lemma fockAnnihilation_basisFun {d : ℕ} (a : SpinOrbital d) (s : Finset (SpinOrbital d)) :
    fockAnnihilation (ofLex a).1 (ofLex a).2
        (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      if a ∈ s then (-1 : ℂ) ^ ((s.erase a).filter (· < a)).card •
        EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (s.erase a)
      else 0 := by
  ext t
  rw [fockAnnihilation_apply, toLex_ofLex]
  by_cases has : a ∈ s
  · simp only [has, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, basisFun_apply_ite_local]
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte]
      rw [ite_eq_right_iff.mpr fun (heq : s.erase a = t) ↦
        False.elim (Finset.notMem_erase a s (heq ▸ hat)), mul_zero]
    · simp only [hat, ↓reduceIte]
      by_cases hteq : s.erase a = t
      · subst hteq
        simp only [Finset.insert_erase has, ↓reduceIte, mul_one]
      · simp only [hteq, ↓reduceIte, mul_zero]
        rw [ite_eq_right_iff.mpr fun (h : s = insert a t) ↦
          False.elim (hteq (by rw [h, Finset.erase_insert hat])), mul_zero]
  · simp only [has, ↓reduceIte, PiLp.zero_apply]
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte]
    · simp only [hat, ↓reduceIte, basisFun_apply_ite_local]
      rw [ite_eq_right_iff.mpr fun (heq : s = insert a t) ↦
        False.elim (has (heq ▸ Finset.mem_insert_self a t)), mul_zero]

private lemma fockCreateList_comp_fockAnnihilList_basisFun_nodup {d : ℕ}
    {l : List (SpinOrbital d)} (hl : l.Nodup) (s : Finset (SpinOrbital d)) :
    (fockCreateList l ∘ₗ fockAnnihilList l)
        (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      if l.toFinset ⊆ s then EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s else 0 := by
  induction l generalizing s with
  | nil =>
    rw [List.toFinset_nil, fockCreateList_nil, fockAnnihilList_nil, LinearMap.comp_id,
      LinearMap.id_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.empty_subset s) h]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hat, ht⟩ := hl
    simp only [fockCreateList_cons, fockAnnihilList_cons, LinearMap.comp_apply,
      fockAnnihilation_basisFun]
    by_cases has : a ∈ s
    · simp only [has, ↓reduceIte, map_smul]
      rw [← LinearMap.comp_apply (fockCreateList t) (fockAnnihilList t), ih ht (s.erase a)]
      have hsub_iff : t.toFinset ⊆ s.erase a ↔ (a :: t).toFinset ⊆ s := by
        rw [List.toFinset_cons, Finset.insert_subset_iff]
        simp only [has, true_and]
        exact ⟨fun h x hx ↦ Finset.erase_subset a s (h hx),
          fun h x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxa ↦ hat (List.mem_toFinset.mp (hxa ▸ hx)), h hx⟩⟩
      by_cases hsub : t.toFinset ⊆ s.erase a
      · simp only [hsub, ↓reduceIte, hsub_iff.mp hsub, fockCreation_basisFun,
          Finset.notMem_erase a s, Finset.insert_erase has, smul_smul]
        rw [show (-1 : ℂ) ^ ((s.erase a).filter (· < a)).card *
            (-1 : ℂ) ^ ((s.erase a).filter (· < a)).card = 1 by
          rw [← sq, pow_right_comm, neg_one_sq, one_pow], one_smul]
      · have hnot : ¬ (a :: t).toFinset ⊆ s := fun h ↦ hsub (hsub_iff.mpr h)
        simp only [hsub, hnot, ↓reduceIte, map_zero, smul_zero]
    · simp only [has, ↓reduceIte, map_zero]
      symm
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (has (h (List.mem_toFinset.mpr List.mem_cons_self)))

/-- Diagonal projector action of `fockCreateList l ∘ₗ fockAnnihilList l` on Slater basis vectors.
-/
theorem fockCreateList_comp_fockAnnihilList_basisFun {d : ℕ} {l : List (SpinOrbital d)}
    (hl : l.Pairwise (· < ·)) (s : Finset (SpinOrbital d)) :
    (fockCreateList l ∘ₗ fockAnnihilList l)
        (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      if l.toFinset ⊆ s then EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s else 0 :=
  fockCreateList_comp_fockAnnihilList_basisFun_nodup hl.nodup s

/-- Diagonal projector action of `fockCreateSubset t ∘ₗ fockAnnihilSubset t` on Slater basis
vectors. -/
theorem fockCreateSubset_comp_fockAnnihilSubset_basisFun {d : ℕ}
    (t s : Finset (SpinOrbital d)) :
    (fockCreateSubset t ∘ₗ fockAnnihilSubset t)
        (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      if t ⊆ s then EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s else 0 := by
  rw [fockCreateSubset_def, fockAnnihilSubset_def,
    fockCreateList_comp_fockAnnihilList_basisFun_nodup (Finset.sort_nodup t _)]
  congr 2
  exact Finset.sort_toFinset t _

private lemma pairwise_eq_of_perm {α : Type*} [PartialOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) (hp : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    rcases l₂ with _ | ⟨b, t₂⟩
    · exact absurd hp.symm.nil_eq (List.cons_ne_nil a t₁).symm
    · have hab : a = b := by
        have ha : a ∈ b :: t₂ := hp.subset List.mem_cons_self
        have hb : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | hat
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hbt
          · rfl
          · exact le_antisymm ((List.pairwise_cons.mp h₁).1 b hbt)
              ((List.pairwise_cons.mp h₂).1 a hat)
      subst hab
      congr 1
      exact ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2
        ((List.perm_cons a).mp hp)

private def insSorted {α : Type*} [LinearOrder α] (q : α) : List α → List α
  | [] => [q]
  | a :: l => if q ≤ a then q :: a :: l else a :: insSorted q l

private lemma insSorted_perm {α : Type*} [LinearOrder α] (q : α) (l : List α) :
    (insSorted q l).Perm (q :: l) := by
  induction l with
  | nil => exact List.Perm.refl [q]
  | cons a t ih =>
    dsimp only [insSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap q a t)

private lemma insSorted_pairwise {α : Type*} [LinearOrder α] (q : α) {l : List α}
    (hl : l.Pairwise (· ≤ ·)) : (insSorted q l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    dsimp only [insSorted]
    split_ifs with hqa
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hqa
      · exact le_trans hqa (hl.1 x hxt)
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ih hl.2⟩
      have hx' : x ∈ q :: t := (insSorted_perm q t).subset hx
      rcases List.mem_cons.mp hx' with rfl | hxt
      · exact le_of_not_ge hqa
      · exact hl.1 x hxt

private lemma sort_insert_eq_insSorted {d : ℕ} {q : SpinOrbital d} {w : Finset (SpinOrbital d)}
    (hq : q ∉ w) :
    (insert q w).sort (· ≤ ·) = insSorted q (w.sort (· ≤ ·)) := by
  refine pairwise_eq_of_perm (Finset.pairwise_sort _ _)
    (insSorted_pairwise q (Finset.pairwise_sort _ _)) ?_
  have hnd1 : ((insert q w).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hnd2 : (insSorted q (w.sort (· ≤ ·))).Nodup :=
    (insSorted_perm q _).nodup_iff.mpr (List.nodup_cons.mpr
      ⟨by rwa [Finset.mem_sort], Finset.sort_nodup _ _⟩)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  rw [Finset.mem_sort, Finset.mem_insert, (insSorted_perm q _).mem_iff, List.mem_cons,
    Finset.mem_sort]

private lemma filter_lt_length_eq_card {d : ℕ} {l : List (SpinOrbital d)} (hl : l.Nodup)
    (q : SpinOrbital d) :
    (l.filter (fun x ↦ decide (x < q))).length = (l.toFinset.filter (· < q)).card := by
  induction l with
  | nil => simp only [List.filter_nil, List.length_nil, List.toFinset_nil, Finset.filter_empty,
      Finset.card_empty]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have ha_not : a ∉ t.toFinset := fun h ↦ hl.1 (List.mem_toFinset.mp h)
    rw [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
    by_cases haq : a < q
    · have ha_flt : a ∉ t.toFinset.filter (· < q) := fun h ↦
        ha_not (Finset.mem_filter.mp h).1
      simp only [haq, decide_true, ↓reduceIte, List.length_cons,
        Finset.card_insert_of_notMem ha_flt, ih hl.2]
    · simp only [haq, decide_false, Bool.false_eq_true, ↓reduceIte, ih hl.2]

private lemma fockCreateList_insSorted {d : ℕ} (q : SpinOrbital d) {l : List (SpinOrbital d)}
    (hl : l.Pairwise (· ≤ ·)) :
    fockCreateList (insSorted q l) =
      (-1 : ℂ) ^ (l.filter (fun x ↦ decide (x < q))).length •
        (fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ fockCreateList l) := by
  induction l with
  | nil =>
    dsimp only [insSorted]
    rw [fockCreateList_cons, fockCreateList_nil, List.filter_nil, List.length_nil, pow_zero,
      one_smul]
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    dsimp only [insSorted]
    split_ifs with hqa
    · have hflt : (a :: t).filter (fun x ↦ decide (x < q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxq
        have hax : a ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact le_rfl
          · exact hl.1 x hxt
        exact not_le.mpr (of_decide_eq_true hxq) (le_trans hqa hax)
      rw [hflt, List.length_nil, pow_zero, one_smul, fockCreateList_cons]
    · have haq : a < q := lt_of_not_ge hqa
      have hcomm : fockCreation (ofLex a).1 (ofLex a).2 ∘ₗ
          fockCreation (ofLex q).1 (ofLex q).2 =
          -(fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ
            fockCreation (ofLex a).1 (ofLex a).2) :=
        eq_neg_of_add_eq_zero_left (fockCreation_comp_fockCreation_add _ _ _ _)
      rw [fockCreateList_cons, ih hl.2, LinearMap.comp_smul, ← LinearMap.comp_assoc, hcomm,
        LinearMap.neg_comp, smul_neg, ← neg_one_smul ℂ, smul_smul,
        LinearMap.comp_assoc, ← fockCreateList_cons, List.filter_cons,
        ite_eq_left_iff.mpr fun h ↦ absurd (decide_eq_true haq) h, List.length_cons, pow_succ']

/-- Sorted insertion identity for `fockCreateSubset`. -/
theorem fockCreateSubset_insert {d : ℕ} {q : SpinOrbital d} {w : Finset (SpinOrbital d)}
    (hq : q ∉ w) :
    fockCreateSubset (insert q w) =
      (-1 : ℂ) ^ (w.filter (· < q)).card •
        (fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ fockCreateSubset w) := by
  rw [fockCreateSubset_def, sort_insert_eq_insSorted hq,
    fockCreateList_insSorted q (Finset.pairwise_sort w (· ≤ ·)),
    filter_lt_length_eq_card (Finset.sort_nodup w (· ≤ ·)), Finset.sort_toFinset]
  rfl

/-- Sorted insertion identity for `fockAnnihilSubset`. -/
theorem fockAnnihilSubset_insert {d : ℕ} {q : SpinOrbital d} {w : Finset (SpinOrbital d)}
    (hq : q ∉ w) :
    fockAnnihilSubset (insert q w) =
      (-1 : ℂ) ^ (w.filter (· < q)).card •
        (fockAnnihilSubset w ∘ₗ fockAnnihilation (ofLex q).1 (ofLex q).2) := by
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  have hstar : starRingEnd ℂ ((-1 : ℂ) ^ (w.filter (· < q)).card) =
      (-1 : ℂ) ^ (w.filter (· < q)).card := by
    simp only [map_pow, map_neg, map_one]
  rw [← inner_fockCreateSubset_eq, fockCreateSubset_insert hq, LinearMap.smul_apply,
    LinearMap.comp_apply, inner_smul_left, hstar, inner_fockCreation_eq, inner_fockCreateSubset_eq,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right]

/-- Matrix element of `oneBodyFermionOp p d q r` in the standard `p`-particle Slater basis. -/
theorem inner_basisFun_oneBodyFermionOp_basisFun {p d : ℕ} (q r : SpinOrbital d)
    (s t : { s : Finset (SpinOrbital d) // s.card = p }) :
    ⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s,
        oneBodyFermionOp p d q r
          (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t)⟫_ℂ =
      if r ∈ t.1 then
        if q ∈ t.1.erase r then 0
        else if s.1 = insert q (t.1.erase r) then
          (-1 : ℂ) ^ ((t.1.erase r).filter (· < q)).card *
            (-1 : ℂ) ^ ((t.1.erase r).filter (· < r)).card
        else 0
      else 0 := by
  rw [oneBodyFermionOp_basisFun]
  by_cases hrt : r ∈ t.1
  · simp only [hrt, ↓reduceDIte, ↓reduceIte]
    by_cases hqt : q ∈ t.1.erase r
    · simp only [hqt, ↓reduceDIte, ↓reduceIte, inner_zero_right]
    · simp only [hqt, ↓reduceDIte, ↓reduceIte, inner_smul_right,
        orthonormal_iff_ite.mp (EuclideanSpace.basisFun _ ℂ).orthonormal]
      by_cases hst : s.1 = insert q (t.1.erase r)
      · have hs : s = ⟨insert q (t.1.erase r), by
            rw [Finset.card_insert_of_notMem hqt, Finset.card_erase_add_one hrt, t.2]⟩ :=
          Subtype.ext hst
        simp only [hs, ↓reduceIte, mul_one]
      · have hs : s ≠ ⟨insert q (t.1.erase r), by
            rw [Finset.card_insert_of_notMem hqt, Finset.card_erase_add_one hrt, t.2]⟩ :=
          fun h ↦ hst (congrArg Subtype.val h)
        simp only [hs, hst, ↓reduceIte, mul_zero]
  · simp only [hrt, ↓reduceDIte, ↓reduceIte, inner_zero_right]

/-- Exact one-body operator contraction identity relating `p`-particle words to `N`-particle
generators (`1 ≤ p`). -/
theorem oneBody_basisFun_coeff_smul {N p d : ℕ} (hp : 1 ≤ p) (q r : SpinOrbital d) :
    ∑ s : { s : Finset (SpinOrbital d) // s.card = p },
        ∑ t : { s : Finset (SpinOrbital d) // s.card = p },
          ⟪EuclideanSpace.basisFun _ ℂ s,
            oneBodyFermionOp p d q r (EuclideanSpace.basisFun _ ℂ t)⟫_ℂ •
            (fockProject N d ∘ₗ fockCreateSubset s.1 ∘ₗ fockAnnihilSubset t.1 ∘ₗ
              fockEmbed N d) =
      (Nat.choose (N - 1) (p - 1) : ℂ) • oneBodyFermionOp N d q r := by
  have hinner_t (t : { s : Finset (SpinOrbital d) // s.card = p }) :
      ∑ s : { s : Finset (SpinOrbital d) // s.card = p },
          ⟪EuclideanSpace.basisFun _ ℂ s,
            oneBodyFermionOp p d q r (EuclideanSpace.basisFun _ ℂ t)⟫_ℂ •
            (fockProject N d ∘ₗ fockCreateSubset s.1 ∘ₗ fockAnnihilSubset t.1 ∘ₗ
              fockEmbed N d) =
        if r ∈ t.1 ∧ q ∉ t.1.erase r then
          fockProject N d ∘ₗ fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ
            fockCreateSubset (t.1.erase r) ∘ₗ fockAnnihilSubset (t.1.erase r) ∘ₗ
            fockAnnihilation (ofLex r).1 (ofLex r).2 ∘ₗ fockEmbed N d
        else 0 := by
    by_cases hcond : r ∈ t.1 ∧ q ∉ t.1.erase r
    · obtain ⟨hrt, hqt⟩ := hcond
      let w := t.1.erase r
      have hcard : (insert q w).card = p := by
        rw [Finset.card_insert_of_notMem hqt, Finset.card_erase_add_one hrt, t.2]
      let s₀ : { s : Finset (SpinOrbital d) // s.card = p } := ⟨insert q w, hcard⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hrt, hqt⟩ h]
      rw [Finset.sum_eq_single s₀
        (fun s _ hne ↦ by
          rw [inner_basisFun_oneBodyFermionOp_basisFun,
            ite_eq_left_iff.mpr fun h ↦ absurd hrt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hqt,
            ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (Subtype.ext heq)), zero_smul])
        (fun h ↦ absurd (Finset.mem_univ s₀) h)]
      rw [inner_basisFun_oneBodyFermionOp_basisFun,
        ite_eq_left_iff.mpr fun h ↦ absurd hrt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hqt,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have ht_eq : t.1 = insert r w := (Finset.insert_erase hrt).symm
      rw [show s₀.1 = insert q w from rfl,
        show fockAnnihilSubset t.1 = fockAnnihilSubset (insert r w) by rw [ht_eq],
        fockCreateSubset_insert hqt, fockAnnihilSubset_insert (Finset.notMem_erase r t.1)]
      simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
      have hsign : (-1 : ℂ) ^ (w.filter (· < q)).card *
          (-1 : ℂ) ^ (w.filter (· < r)).card *
          ((-1 : ℂ) ^ (w.filter (· < r)).card *
          (-1 : ℂ) ^ (w.filter (· < q)).card) = 1 := by
        calc _ = (((-1 : ℂ) ^ (w.filter (· < q)).card) ^ 2) *
              (((-1 : ℂ) ^ (w.filter (· < r)).card) ^ 2) := by ring
          _ = 1 := by rw [pow_right_comm, neg_one_sq, one_pow, pow_right_comm, neg_one_sq,
              one_pow, one_mul]
      change (((-1 : ℂ) ^ (w.filter (· < q)).card * (-1 : ℂ) ^ (w.filter (· < r)).card) *
          ((-1 : ℂ) ^ (w.filter (· < r)).card * (-1 : ℂ) ^ (w.filter (· < q)).card)) • _ = _
      rw [hsign, one_smul]
      simp only [LinearMap.comp_assoc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [inner_basisFun_oneBodyFermionOp_basisFun]
      by_cases hrt : r ∈ t.1
      · simp only [hrt, ↓reduceIte]
        by_cases hqt : q ∈ t.1.erase r
        · simp only [hqt, ↓reduceIte, zero_smul]
        · exact absurd ⟨hrt, hqt⟩ hcond
      · simp only [hrt, ↓reduceIte, zero_smul]
  rw [Finset.sum_comm]
  simp_rw [hinner_t]
  rw [← Finset.sum_filter]
  let W : Finset (Finset (SpinOrbital d)) :=
    (Finset.univ.powersetCard (p - 1)).filter fun w ↦ q ∉ w ∧ r ∉ w
  have hsum_bij :
      ∑ t ∈ Finset.univ.filter (fun t : { s : Finset (SpinOrbital d) // s.card = p } ↦
          r ∈ t.1 ∧ q ∉ t.1.erase r),
        (fockProject N d ∘ₗ fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ
          fockCreateSubset (t.1.erase r) ∘ₗ fockAnnihilSubset (t.1.erase r) ∘ₗ
          fockAnnihilation (ofLex r).1 (ofLex r).2 ∘ₗ fockEmbed N d) =
      ∑ w ∈ W, (fockProject N d ∘ₗ fockCreation (ofLex q).1 (ofLex q).2 ∘ₗ
        fockCreateSubset w ∘ₗ fockAnnihilSubset w ∘ₗ
        fockAnnihilation (ofLex r).1 (ofLex r).2 ∘ₗ fockEmbed N d) := by
    refine Finset.sum_bij (fun t _ ↦ t.1.erase r) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hrt, hqt⟩ := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        hqt, Finset.notMem_erase r t.1⟩
      rw [Finset.card_erase_of_mem hrt, t.2]
    · obtain ⟨hr1, _⟩ := (Finset.mem_filter.mp ht₁).2
      obtain ⟨hr2, _⟩ := (Finset.mem_filter.mp ht₂).2
      exact Subtype.ext (by rw [← Finset.insert_erase hr1, heq, Finset.insert_erase hr2])
    · obtain ⟨hw_pc, hqw, hrw⟩ := Finset.mem_filter.mp hw
      have hcard : (insert r w).card = p := by
        rw [Finset.card_insert_of_notMem hrw, (Finset.mem_powersetCard.mp hw_pc).2]
        omega
      refine ⟨⟨insert r w, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self r w, ?_⟩, Finset.erase_insert hrw⟩
      rwa [Finset.erase_insert hrw]
  rw [hsum_bij]
  refine (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis.ext
    fun u ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, fockEmbed_basisFun,
    fockAnnihilation_basisFun]
  by_cases hru : r ∈ u.1
  · simp only [hru, ↓reduceIte]
    have hcomp_w (w : Finset (SpinOrbital d)) :
        fockCreateSubset w (fockAnnihilSubset w
          ((-1 : ℂ) ^ ((u.1.erase r).filter (· < r)).card •
            EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (u.1.erase r))) =
        (-1 : ℂ) ^ ((u.1.erase r).filter (· < r)).card •
          if w ⊆ u.1.erase r then
            EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (u.1.erase r)
          else 0 := by
      rw [map_smul, map_smul, ← LinearMap.comp_apply (fockCreateSubset w) (fockAnnihilSubset w),
        fockCreateSubset_comp_fockAnnihilSubset_basisFun]
    simp_rw [hcomp_w]
    by_cases hqu : q ∈ u.1.erase r
    · have hzero_rhs : oneBodyFermionOp N d q r
          (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u) = 0 := by
        rw [oneBodyFermionOp_basisFun]
        simp only [hru, ↓reduceDIte, hqu]
      rw [hzero_rhs, smul_zero]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hsub : w ⊆ u.1.erase r
      · simp only [hsub, ↓reduceIte, map_smul, fockCreation_basisFun, hqu, smul_zero, map_zero]
      · simp only [hsub, ↓reduceIte, smul_zero, map_zero]
    · have hrhs : oneBodyFermionOp N d q r
          (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u) =
          fockProject N d (fockCreation (ofLex q).1 (ofLex q).2
            ((-1 : ℂ) ^ ((u.1.erase r).filter (· < r)).card •
              EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (u.1.erase r))) := by
        rw [oneBodyFermionOp_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          fockEmbed_basisFun, fockAnnihilation_basisFun]
        simp only [hru, ↓reduceIte]
      have hterm : ∀ w ∈ W,
          fockProject N d (fockCreation (ofLex q).1 (ofLex q).2
            ((-1 : ℂ) ^ ((u.1.erase r).filter (· < r)).card •
              if w ⊆ u.1.erase r then
                EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ (u.1.erase r)
              else 0)) =
          if w ⊆ u.1.erase r then oneBodyFermionOp N d q r
            (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u)
          else 0 := fun w _ ↦ by
        by_cases hsub : w ⊆ u.1.erase r
        · simp only [hsub, ↓reduceIte, hrhs]
        · simp only [hsub, ↓reduceIte, smul_zero, map_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const]
      have hflt_eq : W.filter (· ⊆ u.1.erase r) = (u.1.erase r).powersetCard (p - 1) := by
        ext w
        simp only [W, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨fun ⟨⟨hc, _⟩, hsub⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨hc, ?_⟩, hsub⟩⟩
        exact ⟨fun hqw ↦ hqu (hsub hqw), fun hrw ↦ Finset.notMem_erase r u.1 (hsub hrw)⟩
      rw [hflt_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hru, u.2,
        Nat.cast_smul_eq_nsmul]
  · simp only [hru, ↓reduceIte]
    have hzero_rhs : oneBodyFermionOp N d q r
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u) = 0 := by
      rw [oneBodyFermionOp_basisFun]
      simp only [hru, ↓reduceDIte]
    rw [hzero_rhs, smul_zero]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [map_zero, map_zero, map_zero, map_zero]

end MultiFermionOperators

section PartialTraceAndContraction

/-- Exact normalized `p`-particle partial trace `\binom{N}{p} \mathrm{Tr}_{N-p}[\Gamma]`,
mapping `N`-fermion operators to `p`-fermion operators (`Eq. (61)`). -/
noncomputable def pPartialTraceOp (N p d : ℕ) :
    (FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) →ₗ[ℂ]
      (FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) where
  toFun Γ :=
    Matrix.toLin
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (Matrix.of fun s t ↦ LinearMap.trace ℂ (FermionHilbertSpace N d)
        ((fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
          fockEmbed N d) ∘ₗ Γ))
  map_add' Γ₁ Γ₂ := by
    rw [← map_add]
    congr 1
    ext s t
    simp only [Matrix.of_apply, Matrix.add_apply, LinearMap.comp_add, map_add]
  map_smul' c Γ := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext s t
    simp only [Matrix.of_apply, Matrix.smul_apply, LinearMap.comp_smul, map_smul]

/-- Definitional unfolding of `pPartialTraceOp`. -/
theorem pPartialTraceOp_def (N p d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    pPartialTraceOp N p d Γ =
      Matrix.toLin
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (Matrix.of fun s t ↦ LinearMap.trace ℂ (FermionHilbertSpace N d)
          ((fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
            fockEmbed N d) ∘ₗ Γ)) := by
  rfl

/-- Matrix entry representation of `pPartialTraceOp` in the standard `p`-particle Slater basis. -/
@[simp, grind =]
theorem pPartialTraceOp_matrix_apply (N p d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
    (s t : { s : Finset (SpinOrbital d) // s.card = p }) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (pPartialTraceOp N p d Γ) s t =
      LinearMap.trace ℂ (FermionHilbertSpace N d)
        ((fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
          fockEmbed N d) ∘ₗ Γ) := by
  rw [pPartialTraceOp_def, LinearMap.toMatrix_toLin]
  rfl

/-- Basis inner product of `pPartialTraceOp`. -/
theorem inner_pPartialTraceOp_basisFun (N p d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
    (s t : { s : Finset (SpinOrbital d) // s.card = p }) :
    ⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s,
        pPartialTraceOp N p d Γ
          (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t)⟫_ℂ =
      LinearMap.trace ℂ (FermionHilbertSpace N d)
        ((fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
          fockEmbed N d) ∘ₗ Γ) := by
  let bp := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ
  rw [← pPartialTraceOp_matrix_apply N p d Γ s t, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, bp.repr_apply_apply]

private lemma sort_singleton_eq {α : Type*} [LinearOrder α] (a : α) :
    ({a} : Finset α).sort (· ≤ ·) = [a] := by
  have h1 : ({a} : Finset α) = insert a ∅ := rfl
  rw [h1, Finset.sort_insert (· ≤ ·) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    (Finset.notMem_empty a), Finset.sort_empty]

/-- At `p = 1`, `pPartialTraceOp N 1 d Γ` coincides entrywise with `fullOneRDM N d Γ`. -/
theorem inner_pPartialTraceOp_one_eq_fullOneRDM (N d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) (a b : SpinOrbital d) :
    ⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
        ⟨{a}, Finset.card_singleton a⟩,
      pPartialTraceOp N 1 d Γ
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
          ⟨{b}, Finset.card_singleton b⟩)⟫_ℂ =
      fullOneRDM N d Γ a b := by
  rw [inner_pPartialTraceOp_basisFun, fullOneRDM_apply, fockCreateSubset_def,
    fockAnnihilSubset_def, sort_singleton_eq b, sort_singleton_eq a, fockCreateList_cons,
    fockCreateList_nil, fockAnnihilList_cons, fockAnnihilList_nil, LinearMap.comp_id,
    LinearMap.id_comp, oneBodyFermionOp_def]

/-- Trace normalization of the partial trace: `Tr_p[pPartialTraceOp N p d Γ] = C(N, p) Tr_N[Γ]`.
-/
theorem trace_pPartialTraceOp_eq (N p d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    LinearMap.trace ℂ (FermionHilbertSpace p d) (pPartialTraceOp N p d Γ) =
      (Nat.choose N p : ℂ) * LinearMap.trace ℂ (FermionHilbertSpace N d) Γ := by
  let bp := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ
  let bN := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
  have hsum_id :
      ∑ s : { s : Finset (SpinOrbital d) // s.card = p },
          (fockProject N d ∘ₗ fockCreateSubset s.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ fockEmbed N d) =
        (Nat.choose N p : ℂ) • LinearMap.id := by
    refine bN.toBasis.ext fun u ↦ ?_
    rw [OrthonormalBasis.coe_toBasis]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hterm (s : { s : Finset (SpinOrbital d) // s.card = p }) :
        (fockProject N d ∘ₗ fockCreateSubset s.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ fockEmbed N d)
            (bN u) =
          if s.1 ⊆ u.1 then bN u else 0 := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, fockEmbed_basisFun,
        ← LinearMap.comp_apply (fockCreateSubset s.1) (fockAnnihilSubset s.1),
        fockCreateSubset_comp_fockAnnihilSubset_basisFun]
      by_cases hsub : s.1 ⊆ u.1
      · simp only [hsub, ↓reduceIte, ← fockEmbed_basisFun u,
          ← LinearMap.comp_apply (fockProject N d) (fockEmbed N d), fockProject_comp_fockEmbed,
          LinearMap.id_apply]
        rfl
      · simp only [hsub, ↓reduceIte, map_zero]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_filter, Finset.sum_const]
    have hcard :
        (Finset.univ.filter (fun s : { s : Finset (SpinOrbital d) // s.card = p } ↦
          s.1 ⊆ u.1)).card = Nat.choose N p := by
      trans (u.1.powersetCard p).card
      · refine Finset.card_bij (fun s _ ↦ s.1)
          (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hs).2, s.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun t ht ↦ ⟨⟨t, (Finset.mem_powersetCard.mp ht).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp ht).1⟩, rfl⟩)
      · rw [Finset.card_powersetCard, u.2]
    rw [hcard, Nat.cast_smul_eq_nsmul]
  rw [LinearMap.trace_eq_matrix_trace ℂ bp.toBasis]
  change ∑ s : { s : Finset (SpinOrbital d) // s.card = p },
      LinearMap.toMatrix
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (pPartialTraceOp N p d Γ) s s = _
  simp_rw [pPartialTraceOp_matrix_apply]
  rw [← map_sum]
  simp only [← Module.End.mul_eq_comp, ← Finset.sum_mul]
  rw [Module.End.mul_eq_comp, hsum_id, LinearMap.smul_comp, LinearMap.id_comp, map_smul,
    smul_eq_mul]

private lemma pPartialTraceOp_matrix_apply_eq_sum (N p d : ℕ)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
    (s t : { s : Finset (SpinOrbital d) // s.card = p }) :
    LinearMap.toMatrix
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
        (pPartialTraceOp N p d Γ) s t =
      ∑ u : { s : Finset (SpinOrbital d) // s.card = N },
        ∑ v : { s : Finset (SpinOrbital d) // s.card = N },
          ⟪fockAnnihilSubset t.1 (fockEmbed N d
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ u)),
            fockAnnihilSubset s.1 (fockEmbed N d
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ v))⟫_ℂ *
            LinearMap.toMatrix
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
              Γ v u := by
  let bN := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
  rw [pPartialTraceOp_matrix_apply, LinearMap.trace_eq_matrix_trace ℂ bN.toBasis,
    LinearMap.toMatrix_comp bN.toBasis bN.toBasis bN.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hTuv : LinearMap.toMatrix bN.toBasis bN.toBasis
      (fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ fockEmbed N d) u v =
      ⟪fockAnnihilSubset t.1 (fockEmbed N d (bN u)),
        fockAnnihilSubset s.1 (fockEmbed N d (bN v))⟫_ℂ := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, bN.repr_apply_apply]
    simp only [LinearMap.comp_apply]
    rw [← inner_fockEmbed_eq, ← inner_fockAnnihilSubset_eq]
  rw [hTuv]

/-- Hermiticity preservation of `pPartialTraceOp` in the standard Slater basis. -/
theorem pPartialTraceOp_matrix_isHermitian {N p d : ℕ}
    {Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hΓ : (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
      Γ).IsHermitian) :
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (pPartialTraceOp N p d Γ)).IsHermitian := by
  refine Matrix.ext fun s t ↦ ?_
  rw [Matrix.conjTranspose_apply, pPartialTraceOp_matrix_apply_eq_sum,
    pPartialTraceOp_matrix_apply_eq_sum]
  simp only [star_sum, star_mul, RCLike.star_def, inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hAuv : starRingEnd ℂ (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis Γ v u) =
      LinearMap.toMatrix
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis Γ u v := by
    rw [← RCLike.star_def, ← Matrix.conjTranspose_apply]
    exact congrFun (congrFun hΓ.eq u) v
  rw [hAuv, mul_comm]

/-- Positive semidefiniteness preservation of `pPartialTraceOp` in the standard Slater basis. -/
theorem pPartialTraceOp_matrix_posSemidef {N p d : ℕ}
    {Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hΓ : (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ).toBasis
      Γ).PosSemidef) :
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (pPartialTraceOp N p d Γ)).PosSemidef := by
  let bN := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
  let bp := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ
  let A := LinearMap.toMatrix bN.toBasis bN.toBasis Γ
  let M := LinearMap.toMatrix bp.toBasis bp.toBasis (pPartialTraceOp N p d Γ)
  let U : Matrix { s : Finset (SpinOrbital d) // s.card = N }
      { s : Finset (SpinOrbital d) // s.card = N } ℂ := hΓ.isHermitian.eigenvectorUnitary
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pPartialTraceOp_matrix_isHermitian hΓ.1)
    fun x ↦ ?_
  let ψ : { s : Finset (SpinOrbital d) // s.card = N } → FermionHilbertSpace N d := fun k ↦
    ∑ u, U u k • bN u
  let w : { s : Finset (SpinOrbital d) // s.card = N } → FermionFockSpace d := fun k ↦
    ∑ s, star (x s) • fockAnnihilSubset s.1 (fockEmbed N d (ψ k))
  have hnorm_sq (k : { s : Finset (SpinOrbital d) // s.card = N }) :
      ((‖w k‖ ^ 2 : ℝ) : ℂ) =
        ∑ s, ∑ t, ∑ u, ∑ v,
          (star (x s) * x t) * (star (U u k) * U v k) *
            ⟪fockAnnihilSubset t.1 (fockEmbed N d (bN u)),
              fockAnnihilSubset s.1 (fockEmbed N d (bN v))⟫_ℂ := by
    have h1 : ((‖w k‖ ^ 2 : ℝ) : ℂ) = ⟪w k, w k⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      rfl
    have hw_exp : w k = ∑ s, ∑ v, (star (x s) * U v k) •
        fockAnnihilSubset s.1 (fockEmbed N d (bN v)) := by
      simp only [w, ψ, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [h1, hw_exp]
    simp_rw [inner_sum]
    simp_rw [sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply, star_mul, star_star]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hA_exp (v u : { s : Finset (SpinOrbital d) // s.card = N }) :
      A v u = ∑ k, (hΓ.isHermitian.eigenvalues k : ℂ) * U v k * star (U u k) :=
    hΓ.isHermitian.apply_eq_sum_eigenvalues v u
  let F : { s : Finset (SpinOrbital d) // s.card = p } →
      { s : Finset (SpinOrbital d) // s.card = p } →
      { s : Finset (SpinOrbital d) // s.card = N } →
      { s : Finset (SpinOrbital d) // s.card = N } →
      { s : Finset (SpinOrbital d) // s.card = N } → ℂ := fun s t u v k ↦
    (hΓ.isHermitian.eigenvalues k : ℂ) * ((star (x s) * x t) * (star (U u k) * U v k) *
      ⟪fockAnnihilSubset t.1 (fockEmbed N d (bN u)),
        fockAnnihilSubset s.1 (fockEmbed N d (bN v))⟫_ℂ)
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      ((∑ k, hΓ.isHermitian.eigenvalues k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    have hM_expand : ∀ s t, M s t = ∑ u, ∑ v,
        ⟪fockAnnihilSubset t.1 (fockEmbed N d (bN u)),
          fockAnnihilSubset s.1 (fockEmbed N d (bN v))⟫_ℂ * A v u := fun s t ↦
      pPartialTraceOp_matrix_apply_eq_sum N p d Γ s t
    calc ∑ s, star (x s) * ∑ t, M s t * x t
        = ∑ s, ∑ t, ∑ u, ∑ v, ∑ k, F s t u v k := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp_rw [hM_expand s t, hA_exp]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
            Finset.sum_congr rfl fun k _ ↦ by dsimp [F]; ring
      _ = ∑ s, ∑ t, ∑ u, ∑ k, ∑ v, F s t u v k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s, ∑ t, ∑ k, ∑ u, ∑ v, F s t u v k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s, ∑ k, ∑ t, ∑ u, ∑ v, F s t u v k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ s, ∑ t, ∑ u, ∑ v, F s t u v k := Finset.sum_comm
      _ = ∑ k, (hΓ.isHermitian.eigenvalues k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hnorm_sq k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ((∑ k, hΓ.isHermitian.eigenvalues k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_mul]
  rw [hquad, Complex.nonneg_iff]
  exact ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΓ.eigenvalues_nonneg k) (sq_nonneg _),
    (Complex.ofReal_im _).symm⟩

private lemma toMatrix_sectorEmbedOp_eq (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM))
    (M : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    let bN := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
    let b := spinConfigBasis N twoS twoM d hlo hhi hpar
    let B : Matrix { s : Finset (SpinOrbital d) // s.card = N } (SpinConfigState N twoS d) ℂ :=
      Matrix.of fun u k ↦ ⟪bN u, (b k : FermionHilbertSpace N d)⟫_ℂ
    LinearMap.toMatrix bN.toBasis bN.toBasis
      (sectorEmbedOp N twoS twoM d hlo hhi hpar M) = B * M * Bᴴ := by
  intro bN b B
  let K := symmSector N twoS twoM d
  refine Matrix.ext fun u v ↦ ?_
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, bN.repr_apply_apply, sectorEmbedOp_def,
    LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe]
  have hproj : K.orthogonalProjectionOnto (bN v) =
      ∑ l : SpinConfigState N twoS d,
        ⟪(b l : FermionHilbertSpace N d), bN v⟫_ℂ • b l := by
    have hrep := b.sum_repr' (K.orthogonalProjectionOnto (bN v))
    rw [← hrep]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hT (l : SpinConfigState N twoS d) :
      sectorOpOfMatrix N twoS twoM d hlo hhi hpar M (b l) = ∑ k, M k l • b k := by
    have hrep := b.toBasis.sum_repr (sectorOpOfMatrix N twoS twoM d hlo hhi hpar M (b l))
    rw [← hrep]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmat :
        (LinearMap.toMatrix b.toBasis b.toBasis
          (sectorOpOfMatrix N twoS twoM d hlo hhi hpar M)) k l = M k l := by
      rw [sectorOpOfMatrix_def, LinearMap.toMatrix_toLin]
    rw [← hmat, LinearMap.toMatrix_apply]
    rfl
  rw [hproj]
  simp only [map_sum, map_smul, hT, Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum,
    inner_smul_right]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply, RCLike.star_def,
    inner_conj_symm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `pPartialTraceOp` of a Hermitian sector operator has a Hermitian Slater matrix. -/
theorem pPartialTraceOp_sectorEmbedOp_matrix_isHermitian {N twoS : ℕ} {twoM : ℤ} {d p : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {M : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} (hM : M.IsHermitian) :
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar M))).IsHermitian := by
  refine pPartialTraceOp_matrix_isHermitian ?_
  rw [toMatrix_sectorEmbedOp_eq]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]

/-- `pPartialTraceOp` of a positive semidefinite sector operator has a positive semidefinite
Slater matrix. -/
theorem pPartialTraceOp_sectorEmbedOp_matrix_posSemidef {N twoS : ℕ} {twoM : ℤ} {d p : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {M : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ} (hM : M.PosSemidef) :
    (LinearMap.toMatrix
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
      (pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar M))).PosSemidef := by
  refine pPartialTraceOp_matrix_posSemidef ?_
  rw [toMatrix_sectorEmbedOp_eq]
  exact hM.mul_mul_conjTranspose_same _

private lemma spinSzOp_one_basisFun (d : ℕ) (a : SpinOrbital d) :
    spinSzOp 1 d
        (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
          ⟨{a}, Finset.card_singleton a⟩) =
      (if (ofLex a).2 = 0 then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) •
        EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
          ⟨{a}, Finset.card_singleton a⟩ := by
  let b1 := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
  ext s
  rw [spinSzOp_def, LinearMap.smul_apply, PiLp.smul_apply, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [LinearMap.sub_apply, PiLp.sub_apply, oneBodyFermionOp_self_apply]
  by_cases hs : s = ⟨{a}, Finset.card_singleton a⟩
  · subst hs
    have hbasis1 : b1 ⟨{a}, Finset.card_singleton a⟩ ⟨{a}, Finset.card_singleton a⟩ = 1 := by
      rw [basisFun_apply_ite_local]
      simp only [↓reduceIte]
    have hsum0 : ∑ i : Fin d, (if toLex (i, (0 : Fin 2)) ∈ ({a} : Finset (SpinOrbital d)) then
        b1 ⟨{a}, Finset.card_singleton a⟩ ⟨{a}, Finset.card_singleton a⟩ else 0) =
        if (ofLex a).2 = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (ofLex a).1
        (fun i _ hne ↦ ite_eq_right_iff.mpr fun hmem ↦ by
          have := congrArg (fun x ↦ (ofLex x).1) (Finset.mem_singleton.mp hmem)
          exact False.elim (hne this))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases h2 : (ofLex a).2 = 0
      · have ha : toLex ((ofLex a).1, (0 : Fin 2)) = a := by
          rw [← h2, Prod.mk.eta, toLex_ofLex]
        simp only [h2, ha, Finset.mem_singleton, ↓reduceIte, hbasis1]
      · have hne : toLex ((ofLex a).1, (0 : Fin 2)) ≠ a := fun h ↦
          h2 (by have := congrArg (fun x ↦ (ofLex x).2) h; exact this.symm)
        simp only [h2, Finset.mem_singleton, hne, ↓reduceIte]
    have hsum1 : ∑ i : Fin d, (if toLex (i, (1 : Fin 2)) ∈ ({a} : Finset (SpinOrbital d)) then
        b1 ⟨{a}, Finset.card_singleton a⟩ ⟨{a}, Finset.card_singleton a⟩ else 0) =
        if (ofLex a).2 = 1 then 1 else 0 := by
      rw [Finset.sum_eq_single (ofLex a).1
        (fun i _ hne ↦ ite_eq_right_iff.mpr fun hmem ↦ by
          have := congrArg (fun x ↦ (ofLex x).1) (Finset.mem_singleton.mp hmem)
          exact False.elim (hne this))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases h2 : (ofLex a).2 = 1
      · have ha : toLex ((ofLex a).1, (1 : Fin 2)) = a := by
          rw [← h2, Prod.mk.eta, toLex_ofLex]
        simp only [h2, ha, Finset.mem_singleton, ↓reduceIte, hbasis1]
      · have hne : toLex ((ofLex a).1, (1 : Fin 2)) ≠ a := fun h ↦
          h2 (by have := congrArg (fun x ↦ (ofLex x).2) h; exact this.symm)
        simp only [h2, Finset.mem_singleton, hne, ↓reduceIte]
    rw [Finset.sum_sub_distrib, hsum0, hsum1, hbasis1, mul_one]
    have h01 : (ofLex a).2 = 0 ∨ (ofLex a).2 = 1 := by
      have := (ofLex a).2.isLt; omega
    rcases h01 with h | h <;> simp only [h, ↓reduceIte] <;> norm_num
  · have hbasis0 : b1 ⟨{a}, Finset.card_singleton a⟩ s = 0 := by
      rw [basisFun_apply_ite_local]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hs h.symm)
    dsimp only [b1] at hbasis0
    simp only [hbasis0, ite_self, sub_self, Finset.sum_const_zero, mul_zero]

/-- If `Γ` commutes with `spinSzOp N d`, then `pPartialTraceOp N 1 d Γ` commutes with
`spinSzOp 1 d`. -/
theorem pPartialTraceOp_one_comm_spinSz {N d : ℕ}
    {Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d}
    (hcomm : spinSzOp N d ∘ₗ Γ = Γ ∘ₗ spinSzOp N d) :
    spinSzOp 1 d ∘ₗ pPartialTraceOp N 1 d Γ = pPartialTraceOp N 1 d Γ ∘ₗ spinSzOp 1 d := by
  let b1 := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = 1 } ℂ
  refine b1.toBasis.ext fun t ↦ ext_inner_left ℂ fun v ↦ ?_
  suffices hbasis : ∀ s : { s : Finset (SpinOrbital d) // s.card = 1 },
      ⟪b1 s, (spinSzOp 1 d ∘ₗ pPartialTraceOp N 1 d Γ) (b1 t)⟫_ℂ =
        ⟪b1 s, (pPartialTraceOp N 1 d Γ ∘ₗ spinSzOp 1 d) (b1 t)⟫_ℂ by
    have hv := b1.sum_repr' v
    rw [← hv]
    simp only [OrthonormalBasis.coe_toBasis, sum_inner, inner_smul_left]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hbasis s]
  intro s
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp s.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp t.2
  have hs_eq : s = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext ha
  have ht_eq : t = ⟨{b}, Finset.card_singleton b⟩ := Subtype.ext hb
  rw [hs_eq, ht_eq]
  simp only [LinearMap.comp_apply]
  rw [← (isSl2StarRep_fermionSpin 1 d).sz_isSymmetric (b1 ⟨{a}, Finset.card_singleton a⟩) _,
    spinSzOp_one_basisFun d a, spinSzOp_one_basisFun d b, map_smul, inner_smul_left,
    inner_smul_right, inner_pPartialTraceOp_one_eq_fullOneRDM]
  have hstar : ∀ x : SpinOrbital d,
      starRingEnd ℂ (if (ofLex x).2 = 0 then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) =
        if (ofLex x).2 = 0 then (1 / 2 : ℂ) else (-1 / 2 : ℂ) := fun x ↦ by
    split_ifs <;> simp only [map_div₀, map_neg, map_one, map_ofNat]
  rw [hstar a]
  by_cases hspin : (ofLex a).2 = (ofLex b).2
  · rw [hspin]
  · have hfull : fullOneRDM N d Γ a b = 0 := by
      have ha' : a = toLex ((ofLex a).1, (ofLex a).2) := by rw [Prod.mk.eta, toLex_ofLex]
      have hb' : b = toLex ((ofLex b).1, (ofLex b).2) := by rw [Prod.mk.eta, toLex_ofLex]
      rw [ha', hb']
      exact fullOneRDM_eq_zero_of_ne_spin hcomm (ofLex a).1 (ofLex b).1 hspin
    rw [hfull, mul_zero, mul_zero]

/-- Contraction map `\mu^{(p)}` from `p`-fermion operators to `d × d` orbital 1RDMs
(`Eqs. (62)–(63)`). -/
noncomputable def pBodyOrbitalRDM (N p d : ℕ)
    (Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) : Matrix (Fin d) (Fin d) ℂ :=
  ((Nat.choose (N - 1) (p - 1) : ℝ)⁻¹ : ℂ) • orbitalRDM p d Γp

/-- Definitional unfolding of `pBodyOrbitalRDM`. -/
theorem pBodyOrbitalRDM_def (N p d : ℕ)
    (Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) :
    pBodyOrbitalRDM N p d Γp = ((Nat.choose (N - 1) (p - 1) : ℝ)⁻¹ : ℂ) • orbitalRDM p d Γp := by
  rfl

/-- Coordinate evaluation of `pBodyOrbitalRDM`. -/
@[simp, grind =]
theorem pBodyOrbitalRDM_apply (N p d : ℕ)
    (Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) (i j : Fin d) :
    pBodyOrbitalRDM N p d Γp i j =
      ((Nat.choose (N - 1) (p - 1) : ℝ)⁻¹ : ℂ) * orbitalRDM p d Γp i j := by
  rfl

/-- At `p = 1`, `pBodyOrbitalRDM N 1 d` equals `orbitalRDM 1 d`. -/
theorem pBodyOrbitalRDM_one_eq (N d : ℕ) :
    pBodyOrbitalRDM N 1 d = orbitalRDM 1 d := by
  ext Γp i j
  rw [pBodyOrbitalRDM_apply, Nat.sub_self, Nat.choose_zero_right]
  norm_num

/-- Contraction identity (`1 ≤ p ≤ N`): `μ^{(p)} (pPartialTraceOp N p d Γ) = orbitalRDM N d Γ`. -/
theorem pBodyOrbitalRDM_pPartialTraceOp_eq {N p d : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    (Γ : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d) :
    pBodyOrbitalRDM N p d (pPartialTraceOp N p d Γ) = orbitalRDM N d Γ := by
  let bp := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ
  have hone (q r : SpinOrbital d) :
      LinearMap.trace ℂ (FermionHilbertSpace p d)
          (oneBodyFermionOp p d q r ∘ₗ pPartialTraceOp N p d Γ) =
        (Nat.choose (N - 1) (p - 1) : ℂ) *
          LinearMap.trace ℂ (FermionHilbertSpace N d) (oneBodyFermionOp N d q r ∘ₗ Γ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ bp.toBasis,
      LinearMap.toMatrix_comp bp.toBasis bp.toBasis bp.toBasis]
    change ∑ t : { s : Finset (SpinOrbital d) // s.card = p },
        (LinearMap.toMatrix bp.toBasis bp.toBasis (oneBodyFermionOp p d q r) *
          LinearMap.toMatrix
            (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
            (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ).toBasis
            (pPartialTraceOp N p d Γ)) t t = _
    simp only [Matrix.mul_apply, pPartialTraceOp_matrix_apply]
    have hmat (t s : { s : Finset (SpinOrbital d) // s.card = p }) :
        LinearMap.toMatrix bp.toBasis bp.toBasis (oneBodyFermionOp p d q r) t s =
          ⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t,
            oneBodyFermionOp p d q r
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s)⟫_ℂ := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, bp.repr_apply_apply]
    have hterm (t s : { s : Finset (SpinOrbital d) // s.card = p }) :
        ⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t,
            oneBodyFermionOp p d q r
              (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s)⟫_ℂ *
          LinearMap.trace ℂ (FermionHilbertSpace N d)
            ((fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
              fockEmbed N d) ∘ₗ Γ) =
        LinearMap.trace ℂ (FermionHilbertSpace N d)
          ((⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t,
              oneBodyFermionOp p d q r
                (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s)⟫_ℂ •
              (fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
                fockEmbed N d)) ∘ₗ Γ) := by
      rw [LinearMap.smul_comp, map_smul, smul_eq_mul]
    simp_rw [hmat, hterm, ← map_sum]
    have hsum_comp :
        (∑ t : { s : Finset (SpinOrbital d) // s.card = p },
          ∑ s : { s : Finset (SpinOrbital d) // s.card = p },
            (⟪EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ t,
                oneBodyFermionOp p d q r
                  (EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = p } ℂ s)⟫_ℂ •
              (fockProject N d ∘ₗ fockCreateSubset t.1 ∘ₗ fockAnnihilSubset s.1 ∘ₗ
                fockEmbed N d)) ∘ₗ Γ) =
          (Nat.choose (N - 1) (p - 1) : ℂ) • (oneBodyFermionOp N d q r ∘ₗ Γ) := by
      simp only [← Module.End.mul_eq_comp, ← Finset.sum_mul]
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, oneBody_basisFun_coeff_smul hp q r,
        LinearMap.smul_comp]
    rw [hsum_comp, map_smul, smul_eq_mul]
  have hchoose_pos : 0 < Nat.choose (N - 1) (p - 1) := Nat.choose_pos (by omega)
  have hmul : (((Nat.choose (N - 1) (p - 1) : ℝ)⁻¹ : ℂ) *
      (Nat.choose (N - 1) (p - 1) : ℂ)) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hneR : (Nat.choose (N - 1) (p - 1) : ℝ) ≠ 0 := by exact_mod_cast hchoose_pos.ne'
    rw [inv_mul_cancel₀ hneR, Complex.ofReal_one]
  refine Matrix.ext fun i j ↦ ?_
  rw [pBodyOrbitalRDM_apply, orbitalRDM_apply, orbitalRDM_apply, uGenOp_def, uGenOp_def,
    LinearMap.add_comp, LinearMap.add_comp, map_add, map_add, hone, hone, ← mul_add, ← mul_assoc,
    hmul, one_mul]

/-- Relaxed `w`-ensemble `p`-particle RDM set `\overline{\mathcal{E}}^p_{N,S,M}(w)` (`Eq. (61)`).
-/
noncomputable def relaxedPRDMSet (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (p : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Set (FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) :=
  (fun Γ ↦ pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ)) ''
    ensembleSpinStates N twoS d w

/-- Definitional unfolding of `relaxedPRDMSet`. -/
theorem relaxedPRDMSet_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (p : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    relaxedPRDMSet N twoS twoM d hlo hhi hpar p w =
      (fun Γ ↦ pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ)) ''
        ensembleSpinStates N twoS d w := by
  rfl

/-- Membership characterization for `relaxedPRDMSet`. -/
@[simp, grind =]
theorem mem_relaxedPRDMSet_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {p : ℕ} {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d} :
    Γp ∈ relaxedPRDMSet N twoS twoM d hlo hhi hpar p w ↔
      ∃ Γ ∈ ensembleSpinStates N twoS d w,
        pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ) = Γp :=
  Iff.rfl

private noncomputable def sectorPPartialTraceLin (N twoS : ℕ) (twoM : ℤ) (d p : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) :
    Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ →ₗ[ℝ]
      (FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d) where
  toFun Γ := pPartialTraceOp N p d (sectorEmbedOp N twoS twoM d hlo hhi hpar Γ)
  map_add' Γ₁ Γ₂ := by
    have hadd : sectorEmbedOp N twoS twoM d hlo hhi hpar (Γ₁ + Γ₂) =
        sectorEmbedOp N twoS twoM d hlo hhi hpar Γ₁ +
          sectorEmbedOp N twoS twoM d hlo hhi hpar Γ₂ := by
      simp only [sectorEmbedOp_def, sectorOpOfMatrix_def, map_add, LinearMap.add_comp,
        LinearMap.comp_add]
    rw [hadd, map_add]
  map_smul' c Γ := by
    have hc : c • Γ = (c : ℂ) • Γ := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    have hsmul : sectorEmbedOp N twoS twoM d hlo hhi hpar ((c : ℂ) • Γ) =
        (c : ℂ) • sectorEmbedOp N twoS twoM d hlo hhi hpar Γ := by
      simp only [sectorEmbedOp_def, sectorOpOfMatrix_def, map_smul, LinearMap.smul_comp,
        LinearMap.comp_smul]
    rw [hc, hsmul, map_smul, RingHom.id_apply, ← Complex.coe_algebraMap,
      IsScalarTower.algebraMap_smul]

/-- `relaxedPRDMSet` is convex over `ℝ`. -/
theorem convex_relaxedPRDMSet (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (p : ℕ)
    (w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ) :
    Convex ℝ (relaxedPRDMSet N twoS twoM d hlo hhi hpar p w) := by
  change Convex ℝ ((sectorPPartialTraceLin N twoS twoM d p hlo hhi hpar) ''
    ensembleSpinStates N twoS d w)
  exact (convex_ensembleSpinStates N twoS d w).linear_image _

/-- Trace normalization for `p`-particle RDMs in `relaxedPRDMSet`. -/
theorem trace_eq_of_mem_relaxedPRDMSet {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {p : ℕ} {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d}
    (hΓp : Γp ∈ relaxedPRDMSet N twoS twoM d hlo hhi hpar p w) :
    RCLike.re (LinearMap.trace ℂ (FermionHilbertSpace p d) Γp) =
      (Nat.choose N p : ℝ) * ∑ k, w k := by
  rcases mem_relaxedPRDMSet_iff.mp hΓp with ⟨Γ, hΓ, rfl⟩
  rw [ensembleSpinStates_def] at hΓ
  have htr : RCLike.re ((Nat.choose N p : ℂ) * Γ.trace) =
      (Nat.choose N p : ℝ) * RCLike.re Γ.trace := by
    rw [← Complex.ofReal_natCast, ← RCLike.ofReal_eq_complex_ofReal, RCLike.re_ofReal_mul]
  rw [trace_pPartialTraceOp_eq, trace_sectorEmbedOp_eq, htr,
    Matrix.re_trace_eq_of_mem_majorizedHermitianSet hΓ]

/-- Every `1`-particle RDM in `relaxedPRDMSet` commutes with `spinSzOp 1 d`. -/
theorem relaxedPRDMSet_pPartialTrace_one_comm_spinSz {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γ1 : FermionHilbertSpace 1 d →ₗ[ℂ] FermionHilbertSpace 1 d}
    (hΓ1 : Γ1 ∈ relaxedPRDMSet N twoS twoM d hlo hhi hpar 1 w) :
    spinSzOp 1 d ∘ₗ Γ1 = Γ1 ∘ₗ spinSzOp 1 d := by
  rcases mem_relaxedPRDMSet_iff.mp hΓ1 with ⟨Γ, _, rfl⟩
  exact pPartialTraceOp_one_comm_spinSz (sectorEmbedOp_comm_spinSz N twoS twoM d hlo hhi hpar Γ)

/-- **Contraction condition (`Eq. (62)`)**: for `1 ≤ p ≤ N`, the contraction map `μ^{(p)}` sends
every `Γ^{(p)} ∈ \overline{\mathcal{E}}^p_{N,S,M}(w)` into `\overline{\mathcal{L}}^1_{N,S}(w)`.
-/
theorem pBodyOrbitalRDM_mem_relaxedOrbitalRDMs {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d}
    (hΓp : Γp ∈ relaxedPRDMSet N twoS twoM d hlo hhi hpar p w) :
    pBodyOrbitalRDM N p d Γp ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  rcases mem_relaxedPRDMSet_iff.mp hΓp with ⟨Γ, hΓ, rfl⟩
  refine mem_relaxedOrbitalRDMs_iff.mpr ⟨Γ, hΓ, ?_⟩
  rw [sectorOrbitalRDMLin_apply, sectorOrbitalRDM_eq_orbitalRDM,
    pBodyOrbitalRDM_pPartialTraceOp_eq hp hpN]

/-- **Spectral polytope contraction condition (`Eq. (62)`)**: for `1 ≤ p ≤ N` and nonnegative
antitone weights `w`, the ordered eigenvalues of `pBodyOrbitalRDM N p d Γp` for any
`Γp ∈ relaxedPRDMSet ... p (zeroPadWeights hr w)` belong to `spectralPolytopeVRep N twoS d r w`.
-/
theorem pBodyOrbitalRDM_eigenvalues_mem_spectralPolytopeVRep {N twoS : ℕ} {twoM : ℤ} {d r : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (hd_ne : Nonempty (Fin d))
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    {Γp : FermionHilbertSpace p d →ₗ[ℂ] FermionHilbertSpace p d}
    (hΓp : Γp ∈ relaxedPRDMSet N twoS twoM d hlo hhi hpar p (zeroPadWeights hr w)) :
    let γ := pBodyOrbitalRDM N p d Γp
    γ.IsHermitian ∧ ∃ hγ : γ.IsHermitian,
      hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∈
        spectralPolytopeVRep N twoS d r w := by
  intro γ
  have hγ_mem : γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) :=
    pBodyOrbitalRDM_mem_relaxedOrbitalRDMs hp hpN hΓp
  obtain ⟨hγ, hspec⟩ := mem_relaxedOrbitalRDMs_iff_eigenvalues₀.mp hγ_mem
  exact ⟨hγ, hγ, (mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw
    hw0).mp hspec⟩

end PartialTraceAndContraction

end Papers.arxiv_2412_01805
