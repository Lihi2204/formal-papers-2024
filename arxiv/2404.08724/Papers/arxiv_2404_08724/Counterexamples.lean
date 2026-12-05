module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Monochromatic Polynomial
   sumset structures on $\mathbb{N}$: an ultrafilter proof", arXiv:2404.08724,
   https://arxiv.org/abs/2404.08724. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08724.MainTheorem

/-!
# Counterexamples for Statement Discrepancies in Theorem `\ref{2}` and Section 2

Formalizes explicit counterexamples showing why the literal hypotheses in
`main.tex` (`arXiv:2404.08724`, submitted 2024-04-12) require the
repairs proved in `Papers.arxiv_2404_08724.MainTheorem`:

1. **Constant `-1` (`constNegOne`)**: satisfies `(f '' posNat \ posNat).Finite` (and
   `(f '' natSet \ natSet).Finite`), yet fails `IsPartitionRegularImageSumset` on both `posNat`
   and `natSet` even for the trivial 1-part partition.
2. **Almost-everywhere `-1` with positive value at `1` (`oneOnOneElseNegOne`)**: satisfies both
   `(f '' posNat \ posNat).Finite` and `(f '' posNat ∩ posNat).Nonempty`, yet still fails
   `IsPartitionRegularImageSumset posNat f`.
3. **Section 2 nonprincipality and membership counterexamples**: `constOne` sends every
   nonprincipal ultrafilter to the principal ultrafilter `pure 1`, and `evenIdElseNegOne` sends a
   nonprincipal ultrafilter concentrated on odd positive integers to `pure (-1)`, violating both
   nonprincipality and `posNat ∈ p.map f` claimed in Section 2 (line 117).

## Main declarations

- `Papers.arxiv_2404_08724.constNegOne_sdiff_posNat_finite`,
  `Papers.arxiv_2404_08724.not_isPartitionRegularImageSumset_posNat_constNegOne`,
  `Papers.arxiv_2404_08724.not_isPartitionRegularImageSumset_natSet_constNegOne`.
- `Papers.arxiv_2404_08724.oneOnOneElseNegOne_sdiff_posNat_finite`,
  `Papers.arxiv_2404_08724.oneOnOneElseNegOne_inter_posNat_nonempty`,
  `Papers.arxiv_2404_08724.not_isPartitionRegularImageSumset_posNat_oneOnOneElseNegOne`.
- `Papers.arxiv_2404_08724.not_isNonprincipal_map_constOne`,
  `Papers.arxiv_2404_08724.exists_nonprincipal_posNat_map_not_nonprincipal_and_notMem`.

## Source correspondence

Corresponds to the formalization errata documented in `README.md#formalization-notes` for
`main.tex` (`arXiv:2404.08724`, lines 90--92 and 117).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_08724

open Filter Set

section LiteralStatementCounterexamples

private lemma finite_sdiff_of_subset_singleton {f : ℤ → ℤ} {S T : Set ℤ} {a : ℤ}
    (h : ∀ x ∈ S, f x ∈ T ∨ f x = a) : (f '' S \ T).Finite := by
  refine (Set.finite_singleton a).subset ?_
  rintro _ ⟨⟨x, hxS, rfl⟩, hxnot⟩
  rcases h x hxS with hxT | hxa
  · exact False.elim (hxnot hxT)
  · exact hxa

/-- For `f(n) = -1`, `f(posNat) \ posNat` is finite (in fact a subset of `{-1}`). -/
theorem constNegOne_sdiff_posNat_finite :
    ((fun _ : ℤ ↦ (-1 : ℤ)) '' posNat \ posNat).Finite :=
  finite_sdiff_of_subset_singleton fun _ _ ↦ Or.inr rfl

/-- For `f(n) = -1`, `f(natSet) \ natSet` is finite. -/
theorem constNegOne_sdiff_natSet_finite :
    ((fun _ : ℤ ↦ (-1 : ℤ)) '' natSet \ natSet).Finite :=
  finite_sdiff_of_subset_singleton fun _ _ ↦ Or.inr rfl

/-- Counterexample to the literal unguarded statement of Theorem `\ref{2}` on `posNat`:
`f(n) = -1` satisfies `(f '' posNat \ posNat).Finite`, yet fails
`IsPartitionRegularImageSumset posNat f`. -/
theorem not_isPartitionRegularImageSumset_posNat_constNegOne :
    ¬ IsPartitionRegularImageSumset posNat (fun _ : ℤ ↦ (-1 : ℤ)) := by
  rw [isPartitionRegularImageSumset_posNat_iff]
  have hempty : (posNat ∩ (fun _ : ℤ ↦ (-1 : ℤ)) ⁻¹' posNat) = ∅ := by
    ext z
    simp [mem_posNat_iff]
  rw [hempty]
  exact Set.not_infinite.mpr Set.finite_empty

/-- Counterexample to the literal unguarded statement of Theorem `\ref{2}` on `natSet`:
`f(n) = -1` satisfies `(f '' natSet \ natSet).Finite`, yet fails
`IsPartitionRegularImageSumset natSet f`. -/
theorem not_isPartitionRegularImageSumset_natSet_constNegOne :
    ¬ IsPartitionRegularImageSumset natSet (fun _ : ℤ ↦ (-1 : ℤ)) := by
  rw [isPartitionRegularImageSumset_natSet_iff]
  have hempty : (natSet ∩ (fun _ : ℤ ↦ (-1 : ℤ)) ⁻¹' natSet) = ∅ := by
    ext z
    simp [mem_natSet_iff]
  rw [hempty]
  exact Set.not_infinite.mpr Set.finite_empty

/-- For `f(n) = if n = 1 then 1 else -1`, `f(posNat) \ posNat` is finite. -/
theorem oneOnOneElseNegOne_sdiff_posNat_finite :
    ((fun n : ℤ ↦ if n = 1 then (1 : ℤ) else -1) '' posNat \ posNat).Finite := by
  refine finite_sdiff_of_subset_singleton (a := -1) fun x _ ↦ ?_
  by_cases hx : x = 1
  · left
    simp [hx, mem_posNat_iff]
  · right
    simp [hx]

/-- Moreover, `f(n) = if n = 1 then 1 else -1` achieves a positive integer value on `posNat`. -/
theorem oneOnOneElseNegOne_inter_posNat_nonempty :
    ((fun n : ℤ ↦ if n = 1 then (1 : ℤ) else -1) '' posNat ∩ posNat).Nonempty := by
  refine ⟨1, ⟨1, mem_posNat_iff.mpr (by omega), by simp⟩, mem_posNat_iff.mpr (by omega)⟩

/-- Counterexample showing that adding `f(posNat) ∩ posNat ≠ ∅` is still insufficient:
`f(n) = if n = 1 then 1 else -1` fails `IsPartitionRegularImageSumset posNat f`. -/
theorem not_isPartitionRegularImageSumset_posNat_oneOnOneElseNegOne :
    ¬ IsPartitionRegularImageSumset posNat (fun n : ℤ ↦ if n = 1 then (1 : ℤ) else -1) := by
  rw [isPartitionRegularImageSumset_posNat_iff]
  rw [Set.not_infinite]
  refine (Set.finite_singleton (1 : ℤ)).subset ?_
  intro z ⟨_, hz⟩
  rw [Set.mem_singleton_iff]
  by_contra hne
  simp [hne, mem_posNat_iff] at hz

end LiteralStatementCounterexamples

section SectionTwoClaimCounterexamples

/-- Counterexample to the unguarded Section 2 claim (line 117): for the constant function
`f(n) = 1` (which satisfies `f(posNat) \ posNat = ∅`), `p.map f = pure 1` is principal for every
ultrafilter `p`, never nonprincipal. -/
theorem not_isNonprincipal_map_constOne (p : Ultrafilter ℤ) :
    ¬ IsNonprincipal (p.map (fun _ : ℤ ↦ (1 : ℤ))) := by
  intro hnp
  have hmap : p.map (fun _ : ℤ ↦ (1 : ℤ)) = pure (1 : ℤ) := by
    ext s
    rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    by_cases h1 : (1 : ℤ) ∈ s
    · simp only [h1, iff_true]
      exact Filter.univ_mem' fun _ ↦ h1
    · simp only [h1, iff_false]
      have hpre : ((fun _ : ℤ ↦ (1 : ℤ)) ⁻¹' s) = ∅ := by
        ext x
        simp [h1]
      rw [hpre]
      exact Ultrafilter.empty_notMem
  exact (isNonprincipal_iff_forall_ne_pure.mp hnp 1) hmap

/-- For `f(n) = if Even n then n else -1`, `f(posNat) \ posNat` is finite, yet there exists a
nonprincipal ultrafilter `p` with `posNat ∈ p` such that `p.map f = pure (-1)`, so `p.map f` is
neither nonprincipal nor contains `posNat`. -/
theorem exists_nonprincipal_posNat_map_not_nonprincipal_and_notMem :
    let f : ℤ → ℤ := fun n ↦ if Even n then n else -1
    (f '' posNat \ posNat).Finite ∧
    ∃ p : Ultrafilter ℤ, IsNonprincipal p ∧ posNat ∈ p ∧
      ¬ IsNonprincipal (p.map f) ∧ posNat ∉ p.map f := by
  intro f
  refine ⟨?_, ?_⟩
  · refine finite_sdiff_of_subset_singleton (a := -1) fun x hx ↦ ?_
    by_cases he : Even x
    · left
      simpa [f, he] using hx
    · right
      simp [f, he]
  · let S : Set ℤ := Set.range (fun k : ℕ ↦ (2 * (k : ℤ) + 1 : ℤ))
    have hinj : Function.Injective (fun k : ℕ ↦ (2 * (k : ℤ) + 1 : ℤ)) := fun a b h ↦ by
      dsimp only at h
      omega
    have hS_inf : S.Infinite := Set.infinite_range_of_injective hinj
    obtain ⟨p, hp_np, hp_S⟩ := exists_nonprincipal_mem_of_infinite hS_inf
    have hS_pos : S ⊆ posNat := by
      rintro _ ⟨k, rfl⟩
      change 2 * (k : ℤ) + 1 ∈ posNat
      rw [mem_posNat_iff]
      omega
    have hp_pos : posNat ∈ p := Filter.mem_of_superset hp_S hS_pos
    have hmap_pure : p.map f = pure (-1 : ℤ) := by
      ext s
      rw [Ultrafilter.mem_map, Ultrafilter.mem_pure]
      by_cases hneg : (-1 : ℤ) ∈ s
      · simp only [hneg, iff_true]
        refine Filter.mem_of_superset hp_S ?_
        rintro _ ⟨k, rfl⟩
        have hodd : ¬ Even (2 * (k : ℤ) + 1) := by
          intro ⟨m, hm⟩
          omega
        change f (2 * (k : ℤ) + 1) ∈ s
        simpa [f, hodd] using hneg
      · simp only [hneg, iff_false]
        intro hpre
        have hinter := Filter.inter_mem hp_S hpre
        obtain ⟨_, ⟨k, rfl⟩, hfk⟩ := Ultrafilter.nonempty_of_mem hinter
        have hodd : ¬ Even (2 * (k : ℤ) + 1) := by
          intro ⟨m, hm⟩
          omega
        change f (2 * (k : ℤ) + 1) ∈ s at hfk
        have hmem : (-1 : ℤ) ∈ s := by simpa [f, hodd] using hfk
        exact hneg hmem
    refine ⟨p, hp_np, hp_pos, ?_, ?_⟩
    · intro hmap_np
      exact (isNonprincipal_iff_forall_ne_pure.mp hmap_np (-1)) hmap_pure
    · rw [hmap_pure, Ultrafilter.mem_pure, mem_posNat_iff]
      omega

end SectionTwoClaimCounterexamples

end Papers.arxiv_2404_08724
