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

public import PaperLib.Combinatorics.Ramsey.MoreiraSumset
public import Papers.arxiv_2404_08724.StoneCechExtension

/-!
# Cited Density Sumset Background (Moreira--Richter--Robertson)

Formalizes the unlabelled background theorem in Section 1 of
`main.tex` (`arXiv:2404.08724`, submitted 2024-04-12, lines
78--80, citing Moreira--Richter--Robertson 2019, *Ann. of Math.* (2) 189(2), 605--652) inside
`namespace Papers.arxiv_2404_08724`.

These background declarations invoke `Combinatorics.moreira_richter_robertson_sumset` (proved
in `PaperLib.Combinatorics.Ramsey.MoreiraSumset` from the registered `PaperLib` megatheorem
`MeasureTheory.kmrr_exists_folner_progressive_system`) and are isolated from
`MainTheorem`, `PolynomialCorollary`, and `Counterexamples` so the paper's main ultrafilter
results remain strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_08724.moreira_richter_robertson_sumset_intro`: exact background theorem
  from Section 1 (`lines 78--80`) using `Dynamics.upperNaturalDensity`.
- `Papers.arxiv_2404_08724.moreira_richter_robertson_sumset_intro_posNat`: positive-integer
  version on `posNat ⊆ ℤ`.
- `Papers.arxiv_2404_08724.exists_mono_sumset_via_upperDensity`: finite-coloring corollary
  obtained via `Combinatorics.exists_color_pos_upperNaturalDensity_and_infinite_add_subset`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.08724`, submitted
2024-04-12), Section 1 (`lines 76--80`, citing `\cite{M}`).

## Formalization Notes

None in the stated result. (The TeX source has a minor typographical missing brace in
`|A\cap |1,2,\ldots ,N|`, representing $|A \cap \{1, 2, \dots, N\}| =
\mathrm{prefixCardIcc}\, A\, N$.)
-/

public section

namespace Papers.arxiv_2404_08724

open Filter Set
open scoped Pointwise

/-- **Background Theorem (Moreira--Richter--Robertson 2019, `\cite{M}`, `main.tex:78-80`)**:
if `A : Set ℕ` has positive upper natural density `0 < Dynamics.upperNaturalDensity A`, then
`A` contains `B + C` for infinite subsets `B, C ⊆ ℕ` of positive integers.

Note: invokes `Combinatorics.moreira_richter_robertson_sumset`, proved from the registered
`PaperLib` megatheorem `MeasureTheory.kmrr_exists_folner_progressive_system`. -/
theorem moreira_richter_robertson_sumset_intro {A : Set ℕ}
    (hA : 0 < Dynamics.upperNaturalDensity A) :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, 0 < b) ∧ (∀ c ∈ C, 0 < c) ∧ B + C ⊆ A :=
  Combinatorics.moreira_richter_robertson_sumset A hA

/-- Positive-integer `posNat ⊆ ℤ` variant of `moreira_richter_robertson_sumset_intro`. -/
theorem moreira_richter_robertson_sumset_intro_posNat {A : Set ℤ}
    (hA : 0 < Dynamics.upperNaturalDensity {n : ℕ | (n : ℤ) ∈ A}) :
    ∃ B C : Set ℤ, B ⊆ posNat ∧ C ⊆ posNat ∧ B.Infinite ∧ C.Infinite ∧ B + C ⊆ A := by
  obtain ⟨Bℕ, Cℕ, hBinf, hCinf, hBpos, hCpos, hBC⟩ :=
    moreira_richter_robertson_sumset_intro hA
  refine ⟨(fun n : ℕ ↦ (n : ℤ)) '' Bℕ, (fun n : ℕ ↦ (n : ℤ)) '' Cℕ, ?_, ?_,
    hBinf.image Nat.cast_injective.injOn, hCinf.image Nat.cast_injective.injOn, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    rw [mem_posNat_iff]
    exact Int.natCast_pos.mpr (hBpos b hb)
  · rintro _ ⟨c, hc, rfl⟩
    rw [mem_posNat_iff]
    exact Int.natCast_pos.mpr (hCpos c hc)
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    have hmem : b + c ∈ {n : ℕ | (n : ℤ) ∈ A} := hBC ⟨b, hb, c, hc, rfl⟩
    simpa [Int.natCast_add] using hmem

/-- Finite-coloring corollary deduced from `moreira_richter_robertson_sumset_intro`: every finite
coloring of `ℕ` admits a color class of positive upper natural density containing `B + C` for
infinite positive `B, C ⊆ ℕ`. -/
theorem exists_mono_sumset_via_upperDensity {κ : Type*} [Finite κ] [Nonempty κ] (c : ℕ → κ) :
    ∃ col : κ, 0 < Dynamics.upperNaturalDensity {n : ℕ | c n = col} ∧
      ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
        (∀ b ∈ B, 0 < b) ∧ (∀ c' ∈ C, 0 < c') ∧ B + C ⊆ {n : ℕ | c n = col} :=
  Combinatorics.exists_color_pos_upperNaturalDensity_and_infinite_add_subset c

end Papers.arxiv_2404_08724
