module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Simple Construction of
   Tournaments with Finite and Uncountable Dichromatic Number", arXiv:2401.00829,
   https://arxiv.org/abs/2401.00829v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Papers.arxiv_2401_00829.Checkerboard

/-!
# Finite Tournaments with Prescribed Dichromatic Number

This module formalizes Section 2.2 of Arpan Sadhukhan, *"A Simple Construction of Tournaments with
Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829`), constructing for every natural
number `k` an explicit tournament `finiteTournament k` on `(2 * k - 1)^2` vertices whose
dichromatic number equals `k`:

- `finiteTournament`: the digraph `T⃗_k` on `Fin (2 * k - 1) × Fin (2 * k - 1)` directing
  same-column pairs forward in `toLex` and different-column pairs backward in `toLex`.
- `isTournament_finiteTournament`: proof that `finiteTournament k` is a tournament.
- `isCSparse_iff_isAcyclic_induce_finiteTournament`: a subset `S` is `c-sparse` iff the induced
  subtournament `(finiteTournament k).induce S` is acyclic (equivalently, transitive).
- `chromaticNumber_finiteTournament`, `echromaticNumber_finiteTournament`: the dichromatic number
  of `finiteTournament k` equals `k`.

## Source correspondence

- `Tournaments_with_fixed_dichromatic_number.tex`
  (`arXiv:2401.00829`), Section 2.2:
  - Construction of `T⃗_k`: `finiteTournament`, `isTournament_finiteTournament`.
  - `\label{triangle}` (tournament acyclicity iff no directed triangles):
    `Digraph.IsTournament.isAcyclic_iff_not_exists_isCyclicTriangle`.
  - `\label{equivalence}`: `isCSparse_iff_isAcyclic_induce_finiteTournament`,
    `isCSparse_iff_isTrans_induce_finiteTournament`.
  - Main theorem of Section 2.2: `chromaticNumber_finiteTournament`,
    `echromaticNumber_finiteTournament`.

## Formalization Notes

None.
-/

@[expose] public section

open Function

namespace Papers.arxiv_2401_00829

section FiniteTournament

/-- The tournament `T⃗_k` on the `(2 * k - 1) × (2 * k - 1)` checkerboard: pairs in the same
column are directed forward (`toLex p < toLex q`), while pairs in different columns are directed
backward (`toLex q < toLex p`). -/
def finiteTournament (k : ℕ) : Digraph (Fin (2 * k - 1) × Fin (2 * k - 1)) where
  Adj p q := (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)

/-- Definitional unfolding of `finiteTournament`. -/
lemma finiteTournament_def (k : ℕ) :
    finiteTournament k =
      ⟨fun p q ↦ (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)⟩ := rfl

@[simp, grind =] theorem finiteTournament_adj (k : ℕ)
    (p q : Fin (2 * k - 1) × Fin (2 * k - 1)) :
    (finiteTournament k).Adj p q ↔
      (p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p) := .rfl

/-- `finiteTournament k` is a tournament for every `k : ℕ`. -/
theorem isTournament_finiteTournament (k : ℕ) : (finiteTournament k).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun p hp ↦ hp.elim (fun h ↦ lt_irrefl _ h.2) (fun h ↦ lt_irrefl _ h.2), ?_⟩
  intro p q hne
  have hlex : toLex p ≠ toLex q := fun h ↦ hne (ofLex.injective h)
  rcases lt_or_gt_of_ne hlex with hlt | hgt <;> by_cases hc : p.2 = q.2
  · simp [hlt, hlt.not_gt, hc]
  · simp [hlt, hlt.not_gt, hc, Ne.symm hc]
  · simp [hgt, hgt.not_gt, hc]
  · simp [hgt, hgt.not_gt, hc, Ne.symm hc]

private lemma not_isCSparse_of_ordered_cyclic_triple {k : ℕ}
    {S : Set (Fin (2 * k - 1) × Fin (2 * k - 1))}
    {p₁ p₂ p₃ : Fin (2 * k - 1) × Fin (2 * k - 1)}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S)
    (h13 : toLex p₁ < toLex p₃) (h23 : toLex p₂ < toLex p₃)
    (h12 : (finiteTournament k).Adj p₁ p₂)
    (h23_adj : (finiteTournament k).Adj p₂ p₃)
    (h31_adj : (finiteTournament k).Adj p₃ p₁) :
    ¬ IsCSparse S := by
  intro hS
  rw [finiteTournament_adj] at h12 h23_adj h31_adj
  have hc23 : p₂.2 = p₃.2 := by
    rcases h23_adj with ⟨hc, _⟩ | ⟨_, hlt⟩
    · exact hc
    · exact False.elim (lt_asymm h23 hlt)
  have hc31 : p₃.2 ≠ p₁.2 := by
    rcases h31_adj with ⟨_, hlt⟩ | ⟨hc, _⟩
    · exact False.elim (lt_asymm h13 hlt)
    · exact hc
  have hc12 : p₁.2 ≠ p₂.2 := fun h ↦ hc31 (hc23.symm.trans h.symm)
  have hlt21 : toLex p₂ < toLex p₁ := by
    rcases h12 with ⟨hc, _⟩ | ⟨_, hlt⟩
    · exact False.elim (hc12 hc)
    · exact hlt
  exact hc12 (hS p₂ hp₂ p₃ hp₃ p₁ hp₁ hc23 hlt21 h13)

/-- **Subset–subtournament correspondence**: a vertex subset `S` of `finiteTournament k` is
`c-sparse` if and only if the induced subtournament `(finiteTournament k).induce S` is acyclic. -/
theorem isCSparse_iff_isAcyclic_induce_finiteTournament (k : ℕ)
    (S : Set (Fin (2 * k - 1) × Fin (2 * k - 1))) :
    IsCSparse S ↔ ((finiteTournament k).induce S).IsAcyclic := by
  have hTind : ((finiteTournament k).induce S).IsTournament :=
    (isTournament_finiteTournament k).induce S
  rw [hTind.isAcyclic_iff_not_exists_isCyclicTriangle]
  constructor
  · rintro hS ⟨C', hC'⟩
    obtain ⟨p₁, p₂, p₃, h12ne, h23ne, h13ne, -, h12, h23, h31⟩ :=
      Digraph.isCyclicTriangle_induce_iff.mp hC'
    have hmem : ∀ x ∈ C', x.1 ∈ S := fun x _ ↦ x.2
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, -, h12', h23', h31'⟩ := hC'
    have hp1 : u₁.1 ∈ S := u₁.2
    have hp2 : u₂.1 ∈ S := u₂.2
    have hp3 : u₃.1 ∈ S := u₃.2
    rw [Digraph.induce_adj] at h12' h23' h31'
    have hne12 : toLex u₁.1 ≠ toLex u₂.1 := fun h ↦ hu₁ (Subtype.ext (ofLex.injective h))
    have hne23 : toLex u₂.1 ≠ toLex u₃.1 := fun h ↦ hu₂ (Subtype.ext (ofLex.injective h))
    have hne13 : toLex u₁.1 ≠ toLex u₃.1 := fun h ↦ hu₃ (Subtype.ext (ofLex.injective h))
    rcases lt_or_gt_of_ne hne13 with h13 | h31_lt <;>
      rcases lt_or_gt_of_ne hne23 with h23 | h32_lt
    · exact not_isCSparse_of_ordered_cyclic_triple hp1 hp2 hp3 h13 h23 h12' h23' h31' hS
    · have h32 : toLex u₃.1 < toLex u₂.1 := h32_lt
      have h12_lt : toLex u₁.1 < toLex u₂.1 := h13.trans h32
      exact not_isCSparse_of_ordered_cyclic_triple hp3 hp1 hp2 h32 h12_lt h31' h12' h23' hS
    · have h31_gt : toLex u₃.1 < toLex u₁.1 := h31_lt
      have h21_lt : toLex u₂.1 < toLex u₁.1 := h23.trans h31_gt
      exact not_isCSparse_of_ordered_cyclic_triple hp2 hp3 hp1 h21_lt h31_gt h23' h31' h12' hS
    · rcases lt_or_gt_of_ne hne12 with h12_lt | h21_lt
      · exact not_isCSparse_of_ordered_cyclic_triple hp3 hp1 hp2 h32_lt h12_lt h31' h12' h23' hS
      · exact not_isCSparse_of_ordered_cyclic_triple hp2 hp3 hp1 h21_lt h31_lt h23' h31' h12' hS
  · intro hnot
    by_contra hnotsp
    rw [isCSparse_iff] at hnotsp
    push Not at hnotsp
    obtain ⟨p₁, hp₁, p₂, hp₂, q, hq, hb, h1, h2, hne⟩ := hnotsp
    have hp₁q_ne : p₁ ≠ q := fun h ↦ (h ▸ h1).false
    have hqp₂_ne : q ≠ p₂ := fun h ↦ (h ▸ h2).false
    have hp₁p₂_ne : p₁ ≠ p₂ := fun h ↦ (h ▸ (h1.trans h2)).false
    have hadj12 : (finiteTournament k).Adj p₁ p₂ :=
      .inl ⟨hb, h1.trans h2⟩
    have hadj2q : (finiteTournament k).Adj p₂ q :=
      .inr ⟨fun h ↦ hne (h.symm.trans hb.symm), h2⟩
    have hadjq1 : (finiteTournament k).Adj q p₁ :=
      .inr ⟨hne, h1⟩
    let u₁ : S := ⟨p₁, hp₁⟩
    let u₂ : S := ⟨p₂, hp₂⟩
    let u₃ : S := ⟨q, hq⟩
    refine hnot ⟨{u₁, u₂, u₃}, u₁, u₂, u₃, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact fun h ↦ hp₁p₂_ne (congrArg Subtype.val h)
    · exact fun h ↦ hqp₂_ne (congrArg Subtype.val h).symm
    · exact fun h ↦ hp₁q_ne (congrArg Subtype.val h)
    · exact Digraph.induce_adj.mpr hadj12
    · exact Digraph.induce_adj.mpr hadj2q
    · exact Digraph.induce_adj.mpr hadjq1

/-- A vertex subset `S` of `finiteTournament k` is `c-sparse` if and only if the induced
subtournament `(finiteTournament k).induce S` is transitive. -/
theorem isCSparse_iff_isTrans_induce_finiteTournament (k : ℕ)
    (S : Set (Fin (2 * k - 1) × Fin (2 * k - 1))) :
    IsCSparse S ↔ IsTrans S ((finiteTournament k).induce S).Adj :=
  (isCSparse_iff_isAcyclic_induce_finiteTournament k S).trans
    ((isTournament_finiteTournament k).induce S).isTrans_iff_isAcyclic.symm

/-- **Main theorem of Section 2.2**: for every `k : ℕ`, the dichromatic number of
`finiteTournament k` equals `k`. -/
theorem chromaticNumber_finiteTournament (k : ℕ) :
    (finiteTournament k).chromaticNumber = k := by
  by_cases hk : k = 0
  · subst hk
    have : IsEmpty (Fin (2 * 0 - 1) × Fin (2 * 0 - 1)) := ⟨fun p ↦ Fin.elim0 p.1⟩
    exact Digraph.chromaticNumber_of_isEmpty (finiteTournament 0)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hn : 1 ≤ 2 * k - 1 := by omega
    rw [(isTournament_finiteTournament k).chromaticNumber_eq_sInf_partition]
    have hset :
        {m : ℕ | ∃ P : Fin m → Set (Fin (2 * k - 1) × Fin (2 * k - 1)),
          Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
          ∀ i, IsTrans (P i) ((finiteTournament k).induce (P i)).Adj} =
        {m : ℕ | ∃ P : Fin m → Set (Fin (2 * k - 1) × Fin (2 * k - 1)),
          IsCSparsePartition (2 * k - 1) (2 * k - 1) P} := by
      ext m
      simp only [Set.mem_ofPred_eq, isCSparsePartition_def,
        isCSparse_iff_isTrans_induce_finiteTournament]
    rw [hset, ← cSparsePartitionNumber_def, cSparsePartitionNumber_self_eq hn]
    omega

/-- Extended (`ℕ∞`) dichromatic number form of `chromaticNumber_finiteTournament`. -/
theorem echromaticNumber_finiteTournament (k : ℕ) :
    (finiteTournament k).echromaticNumber = (k : ℕ∞) := by
  rw [← (isTournament_finiteTournament k).natCast_chromaticNumber_eq_echromaticNumber,
    chromaticNumber_finiteTournament]

end FiniteTournament

end Papers.arxiv_2401_00829
