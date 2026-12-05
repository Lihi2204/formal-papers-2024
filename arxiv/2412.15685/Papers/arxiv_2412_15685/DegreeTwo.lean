module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.HeffterArrayExistence
public import Papers.arxiv_2412_15685.Defs

/-!
# Degree-Two Integer and Shiftable Heffter Spaces

Formalization of the Heffter-array intersection duality (`main.tex`, lines 122–128) and
Proposition 1.5 (`main.tex`, lines 239–243) from Section 1 of Marco Buratti and Anita Pasotti,
*Shiftable Heffter Spaces* (`arXiv:2412.15685v1`).

Two orthogonal $(nk, k)$ integer Heffter systems $\mathcal{P}_0, \mathcal{P}_1$ on the same
half-set $V \subseteq [-nk, nk]$ correspond via pairwise block intersections $P_i \cap Q_j$ to a
square integer Heffter array $H(n; k)$ (`BlockDesign.IsIntegerHeffterArray`), and shiftability of
the $(nk, k; 2)$ space corresponds to shiftability of the array
(`BlockDesign.IsShiftableHeffterArray`). Combining this duality with the Dinitz–Wanless (2017) and
Archdeacon–Dinitz–Donovan–Yazıcı (2015) existence theorems yields the complete parameter spectrum
for integer and shiftable $(nk, k; 2)$ Heffter spaces.

## Main declarations

- `Papers.arxiv_2412_15685.isIntHeffterSpace_of_isIntegerHeffterArray`,
  `Papers.arxiv_2412_15685.IsIntHeffterSpace.exists_isIntegerHeffterArray`,
  `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_two_iff_exists_heffterArray`: two-way
  correspondence between integer $(nk, k; 2)$ Heffter spaces and square integer Heffter arrays
  $H(n; k)$ under standard Lean axioms.
- `Papers.arxiv_2412_15685.isShiftableHeffterSpace_of_isShiftableHeffterArray`,
  `Papers.arxiv_2412_15685.IsShiftableHeffterSpace.exists_isShiftableHeffterArray`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_two_iff_exists_shiftableHeffterArray`:
  two-way correspondence between shiftable $(nk, k; 2)$ Heffter spaces and shiftable square integer
  Heffter arrays $H(n; k)$ under standard Lean axioms.
- `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_two_iff_of_bounds`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_two_iff_of_bounds`: Proposition 1.5
  under the standing Heffter-array bounds $3 \le k \le n$.
- `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_two_iff`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_two_iff`: unconditional existence
  characterizations for all $n, k \in \mathbb{N}$.
- `Papers.arxiv_2412_15685.prop_1_5_counterexample_three_one`,
  `Papers.arxiv_2412_15685.prop_1_5_counterexample_two_two`,
  `Papers.arxiv_2412_15685.prop_1_5_counterexample_one_four`: counterexamples to the literal
  wording of Proposition 1.5 when $k < 3$, $k < 4$ (shiftable), or $n < k$, proved strictly under
  standard Lean axioms.
- `Papers.arxiv_2412_15685.exists_isIntHeffterSpace_twelve_three_two`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_sixteen_four_two`: concrete $(12, 3; 2)$
  and shiftable $(16, 4; 2)$ witnesses proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 122–128: equivalence between pairs of orthogonal $(nk, k)$ Heffter systems and square
    Heffter arrays $H(n; k)$ (`exists_isIntHeffterSpace_two_iff_exists_heffterArray`,
    `exists_isShiftableHeffterSpace_two_iff_exists_shiftableHeffterArray`).
  - Lines 239–243 (Proposition 1.5): existence spectrum of integer and shiftable $(nk, k; 2)$
    Heffter spaces (`exists_isIntHeffterSpace_two_iff_of_bounds`,
    `exists_isShiftableHeffterSpace_two_iff_of_bounds`, `exists_isIntHeffterSpace_two_iff`,
    `exists_isShiftableHeffterSpace_two_iff`).

## Formalization Notes

- Proposition 1.5 (`arXiv:2412.15685v1`, `main.tex` lines 239–243)
  states existence of an integer $(nk, k; 2)$ Heffter space iff $nk \equiv 0$ or $3 \pmod 4$, and
  of a shiftable $(nk, k; 2)$ Heffter space iff $k$ is even and $nk \equiv 0 \pmod 4$, leaving
  implicit the Heffter-array bounds $3 \le k \le n$ noted on line 126 ($4 \le k \le n$ in the
  shiftable case). For positive integers $(n, k) = (3, 1)$, $(2, 2)$, and $(1, 4)$, the stated
  congruences hold while no corresponding $(nk, k; 2)$ Heffter space exists
  (`prop_1_5_counterexample_three_one`, `prop_1_5_counterexample_two_two`,
  `prop_1_5_counterexample_one_four`). Including $3 \le k \le n$ (or $4 \le k \le n$ unconditionally
  in the shiftable case) yields the exact equivalences proved below; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### Equivalence Between Degree-Two Heffter Spaces and Square Heffter Arrays -/

/-- The row and column sets of a square integer Heffter array $H(n; k)$ form an integer
$(nk, k; 2)$ Heffter space on `heffterEntries A`. -/
theorem isIntHeffterSpace_of_isIntegerHeffterArray {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (hA : IsIntegerHeffterArray n k A) :
    IsIntHeffterSpace (heffterEntries A) (n * k) k 2
      ![univ.image (heffterRowSet A), univ.image (heffterColSet A)] :=
  isIntHeffterSpace_iff.mpr
    ⟨hA.isIntHalfSet, hA.isResolvableSpace, hA.isZeroSumBlocks_classes⟩

/-- Every integer $(nk, k; 2)$ Heffter space induces a square integer Heffter array $H(n; k)$ via
pairwise intersections between its two parallel classes. -/
theorem IsIntHeffterSpace.exists_isIntegerHeffterArray {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)} (h : IsIntHeffterSpace V (n * k) k 2 classes) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A :=
  exists_isIntegerHeffterArray_of_isResolvableSpace
    h.isIntHalfSet h.isResolvableSpace h.isZeroSumBlocks

/-- Existence of an integer $(nk, k; 2)$ Heffter space is equivalent to existence of a square
integer Heffter array $H(n; k)$. -/
theorem exists_isIntHeffterSpace_two_iff_exists_heffterArray (n k : ℕ) :
    (∃ V classes, IsIntHeffterSpace V (n * k) k 2 classes) ↔
      ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨V, classes, h⟩
    exact h.exists_isIntegerHeffterArray
  · rintro ⟨A, hA⟩
    exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
      isIntHeffterSpace_of_isIntegerHeffterArray hA⟩

/-- The row and column sets of a shiftable square integer Heffter array $H(n; k)$ form a shiftable
$(nk, k; 2)$ Heffter space on `heffterEntries A`. -/
theorem isShiftableHeffterSpace_of_isShiftableHeffterArray {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) (Option ℤ)} (hA : IsShiftableHeffterArray n k A) :
    IsShiftableHeffterSpace (heffterEntries A) (n * k) k 2
      ![univ.image (heffterRowSet A), univ.image (heffterColSet A)] := by
  rw [isShiftableHeffterSpace_iff]
  refine ⟨isIntHeffterSpace_of_isIntegerHeffterArray hA.isIntegerHeffterArray,
    hA.even_k, fun idx B hB ↦ ?_⟩
  rw [posPart_def]
  exact hA.card_pos_classes idx hB

/-- Every shiftable $(nk, k; 2)$ Heffter space induces a shiftable square integer Heffter array
$H(n; k)$ via pairwise intersections between its two parallel classes. -/
theorem IsShiftableHeffterSpace.exists_isShiftableHeffterArray {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V (n * k) k 2 classes) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  refine exists_isShiftableHeffterArray_of_isResolvableSpace
    h.isIntHeffterSpace.isIntHalfSet h.isIntHeffterSpace.isResolvableSpace
    h.isIntHeffterSpace.isZeroSumBlocks h.even_k fun idx B hB ↦ ?_
  rw [← posPart_def]
  exact h.card_posPart idx hB

/-- Existence of a shiftable $(nk, k; 2)$ Heffter space is equivalent to existence of a shiftable
square integer Heffter array $H(n; k)$. -/
theorem exists_isShiftableHeffterSpace_two_iff_exists_shiftableHeffterArray (n k : ℕ) :
    (∃ V classes, IsShiftableHeffterSpace V (n * k) k 2 classes) ↔
      ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨V, classes, h⟩
    exact h.exists_isShiftableHeffterArray
  · rintro ⟨A, hA⟩
    exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
      isShiftableHeffterSpace_of_isShiftableHeffterArray hA⟩

/-- Every integer $(nk, k; 2)$ Heffter space satisfies $k \le n$. -/
lemma IsIntHeffterSpace.k_le_n_of_two {n k : ℕ} {V : Finset ℤ}
    {classes : Fin 2 → Finset (Finset ℤ)} (h : IsIntHeffterSpace V (n * k) k 2 classes) :
    k ≤ n := by
  have hsq : k * k ≤ n * k := h.isResolvableSpace.mul_self_le_of_two_le (by decide)
  exact Nat.le_of_mul_le_mul_right hsq h.isResolvableSpace.k_pos

/-! ### Proposition 1.5: Existence Spectrum of Integer and Shiftable `(nk, k; 2)` Heffter Spaces -/

/-- Unconditional existence characterization for integer $(nk, k; 2)$ Heffter spaces across all
$n, k \in \mathbb{N}$. -/
theorem exists_isIntHeffterSpace_two_iff (n k : ℕ) :
    (∃ V classes, IsIntHeffterSpace V (n * k) k 2 classes) ↔
      3 ≤ k ∧ k ≤ n ∧ (4 ∣ n * k ∨ (n * k) % 4 = 3) := by
  rw [exists_isIntHeffterSpace_two_iff_exists_heffterArray, exists_isIntegerHeffterArray_iff]

/-- Unconditional existence characterization for shiftable $(nk, k; 2)$ Heffter spaces across all
$n, k \in \mathbb{N}$. -/
theorem exists_isShiftableHeffterSpace_two_iff (n k : ℕ) :
    (∃ V classes, IsShiftableHeffterSpace V (n * k) k 2 classes) ↔
      4 ≤ k ∧ k ≤ n ∧ Even k ∧ 4 ∣ n * k := by
  rw [exists_isShiftableHeffterSpace_two_iff_exists_shiftableHeffterArray,
    exists_isShiftableHeffterArray_iff]

/-- Proposition 1.5 (first part) under the standing Heffter-array bounds $3 \le k \le n$: an
integer $(nk, k; 2)$ Heffter space exists if and only if $nk \equiv 0$ or $3 \pmod 4$. -/
theorem exists_isIntHeffterSpace_two_iff_of_bounds {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    (∃ V classes, IsIntHeffterSpace V (n * k) k 2 classes) ↔
      4 ∣ n * k ∨ (n * k) % 4 = 3 := by
  rw [exists_isIntHeffterSpace_two_iff]
  exact ⟨fun ⟨_, _, hmod⟩ ↦ hmod, fun hmod ↦ ⟨hk, hkn, hmod⟩⟩

/-- Proposition 1.5 (second part) under the standing Heffter-array bounds $3 \le k \le n$: a
shiftable $(nk, k; 2)$ Heffter space exists if and only if $k$ is even and $nk \equiv 0 \pmod 4$.
-/
theorem exists_isShiftableHeffterSpace_two_iff_of_bounds {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    (∃ V classes, IsShiftableHeffterSpace V (n * k) k 2 classes) ↔
      Even k ∧ 4 ∣ n * k := by
  rw [exists_isShiftableHeffterSpace_two_iff]
  refine ⟨fun ⟨_, _, heven, hmod⟩ ↦ ⟨heven, hmod⟩, fun ⟨heven, hmod⟩ ↦ ⟨?_, hkn, heven, hmod⟩⟩
  rcases heven with ⟨m, rfl⟩
  omega

/-! ### Base Witnesses and Proposition 1.5 Boundary Counterexamples Under Standard Lean Axioms -/

/-- Explicit integer $(12, 3; 2)$ Heffter space witness proved strictly under standard Lean axioms
from `BlockDesign.exists_isIntegerHeffterArray_four_three`. -/
theorem exists_isIntHeffterSpace_twelve_three_two :
    ∃ V classes, IsIntHeffterSpace V 12 3 2 classes := by
  obtain ⟨A, hA⟩ := exists_isIntegerHeffterArray_four_three
  exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
    isIntHeffterSpace_of_isIntegerHeffterArray hA⟩

/-- Explicit shiftable $(16, 4; 2)$ Heffter space witness proved strictly under standard Lean
axioms from `BlockDesign.exists_isShiftableHeffterArray_four_four`. -/
theorem exists_isShiftableHeffterSpace_sixteen_four_two :
    ∃ V classes, IsShiftableHeffterSpace V 16 4 2 classes := by
  obtain ⟨A, hA⟩ := exists_isShiftableHeffterArray_four_four
  exact ⟨heffterEntries A, ![univ.image (heffterRowSet A), univ.image (heffterColSet A)],
    isShiftableHeffterSpace_of_isShiftableHeffterArray hA⟩

/-- Counterexample at $(n, k) = (3, 1)$ to the literal congruence-only wording of Proposition 1.5
(first part), proved strictly under standard Lean axioms: $n, k > 0$ and
$3 \cdot 1 \equiv 3 \pmod 4$, yet no integer $(3, 1; 2)$ Heffter space exists because $k < 3$. -/
theorem prop_1_5_counterexample_three_one :
    0 < 3 ∧ 0 < 1 ∧ (3 * 1) % 4 = 3 ∧
      ¬ ∃ V classes, IsIntHeffterSpace V (3 * 1) 1 2 classes := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨V, classes, h⟩
  have hk := h.three_le_k
  omega

/-- Counterexample at $(n, k) = (2, 2)$ to the literal congruence-only wording of Proposition 1.5
(second part), proved strictly under standard Lean axioms: $n > 0$, $k = 2$ is even, and
$4 \mid 2 \cdot 2$, yet no shiftable $(4, 2; 2)$ Heffter space exists because $k < 4$. -/
theorem prop_1_5_counterexample_two_two :
    0 < 2 ∧ Even 2 ∧ 4 ∣ 2 * 2 ∧
      ¬ ∃ V classes, IsShiftableHeffterSpace V (2 * 2) 2 2 classes := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨V, classes, h⟩
  have hk := h.four_le_k
  omega

/-- Counterexample at $(n, k) = (1, 4)$ to the literal congruence-only wording of both parts of
Proposition 1.5 when $n < k$, proved strictly under standard Lean axioms: $n > 0$, $k = 4 \ge 3$ is
even, and $4 \mid 1 \cdot 4$, yet neither a shiftable nor an integer $(4, 4; 2)$ Heffter space
exists because $k^2 = 16 > 4 = nk$. -/
theorem prop_1_5_counterexample_one_four :
    0 < 1 ∧ 3 ≤ 4 ∧ Even 4 ∧ 4 ∣ 1 * 4 ∧
      (¬ ∃ V classes, IsShiftableHeffterSpace V (1 * 4) 4 2 classes) ∧
      (¬ ∃ V classes, IsIntHeffterSpace V (1 * 4) 4 2 classes) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rintro ⟨V, classes, h⟩
    have hkn := h.isIntHeffterSpace.k_le_n_of_two
    omega
  · rintro ⟨V, classes, h⟩
    have hkn := h.k_le_n_of_two
    omega

end Papers.arxiv_2412_15685
