module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2406_10145.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Sets, Block Decompositions, and Pointwise Sums

Combinatorial and order-theoretic structure of downward-closed multi-index sets in
`\mathbb{N}_0^d` and their mirrored counterparts in `\mathbb{Z}^d` under standard Lean axioms.

We establish the coordinate-decrement characterization of lower sets, block decompositions,
downward closure of standard multi-index families (blocks, crosses, anisotropic and isotropic
simplices, `\ell_2`-balls, and hyperbolic crosses), the characterization of the hyperbolic cross as
the union of all finite lower sets of cardinality at most `N`, stepwise characterizations of
maximal and extremal elements, and closure of lower sets and mirrored sets under Minkowski
addition.

## Main declarations

- `Papers.arxiv_2406_10145.isLowerSet_iff_sub_single`,
  `Papers.arxiv_2406_10145.zero_mem_of_isLowerSet`,
  `Papers.arxiv_2406_10145.biUnion_blockSet_eq`,
  `Papers.arxiv_2406_10145.biUnion_maximalFinset_blockFinset`:
  decrement characterization and block decompositions of lower sets.
- `Papers.arxiv_2406_10145.isLowerSet_blockSet`, `isLowerSet_crossSet`,
  `isLowerSet_simplexSet`, `isLowerSet_isoSimplexSet`, `isLowerSet_l2Ball`,
  `isLowerSet_hyperbolicCross`, `mem_hyperbolicCrossFinset_iff_exists_lower_card_le`,
  `coe_hyperbolicCrossFinset_eq_iUnion`:
  standard lower-set families and the hyperbolic-cross union theorem.
- `Papers.arxiv_2406_10145.mem_maximalSet_iff_add_single_notMem`, `exists_maximalFinset_ge`,
  `zero_mem_extremalSet`, `notMem_extremalSet_of_add_single_notMem`,
  `mem_extremalSet_of_maximal_of_supportCard_eq_one`, `maximal_not_extremal_isoSimplexFinset_two`:
  general properties of maximal and extremal elements.
- `Papers.arxiv_2406_10145.isLowerSet_add`, `mirroredSet_add`, `mirroredFinset_add`,
  `mirroredSet_sub_self`, `maximalSet_add_subset`, `blockSet_add_blockSet`,
  `crossSet_add_crossSet`, `subset_simplexSet_add`, `simplexSet_add_subset`,
  `isoSimplexSet_add`: pointwise sums of lower sets and mirrored sets.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 2.3: coordinate-decrement characterization,
    block unions, standard lower-set families, hyperbolic cross union property, and basic maximal
    and extremal properties including `(1, 1) \in \mathcal{S}_{\mathbf{1},2}`.
  - Appendix A.1 (`\label{appendix:lower sets}`, Proposition A.1 `\label{propSum}`): sum of
    lower sets, `\mathcal{M}(\Lambda \oplus \Lambda') = \mathcal{M}(\Lambda) \oplus
    \mathcal{M}(\Lambda')`, `\mathcal{E}_{\le}(\Lambda \oplus \Lambda') \subseteq
    \mathcal{E}_{\le}(\Lambda) \oplus \mathcal{E}_{\le}(\Lambda')`, and family sum formulas.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Lower-Set Characterizations and Block Decompositions -/

private theorem mem_of_sub_single_aux {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hstep : ∀ k ∈ Λ, ∀ i : Fin d, 1 ≤ k i → k - Pi.single i 1 ∈ Λ) :
    ∀ n : ℕ, ∀ {a b : Fin d → ℕ}, b ≤ a → a ∈ Λ → ∑ j : Fin d, (a j - b j) = n → b ∈ Λ
  | 0, a, b, hba, ha, hsum => by
      have hab : a = b := by
        ext j
        have hj : a j - b j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Nat.zero_le _).mp hsum j (Finset.mem_univ j)
        exact le_antisymm (Nat.le_of_sub_eq_zero hj) (hba j)
      exact hab ▸ ha
  | n + 1, a, b, hba, ha, hsum => by
      have hne : ∑ j : Fin d, (a j - b j) ≠ 0 := by omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hbi : b i < a i := Nat.lt_of_sub_ne_zero hi
      let a' : Fin d → ℕ := a - Pi.single i 1
      have ha' : a' ∈ Λ := hstep a ha i (Nat.one_le_of_lt hbi)
      have hba' : b ≤ a' := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [a', Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [a', Pi.sub_apply, Pi.single_eq_of_ne hji, Nat.sub_zero]; exact hba j
      have hsum' : ∑ j : Fin d, (a' j - b j) = n := by
        have hadd : (∑ j : Fin d, (a' j - b j)) + 1 = ∑ j : Fin d, (a j - b j) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          have heq : ∑ j ∈ Finset.univ.erase i, (a' j - b j) =
              ∑ j ∈ Finset.univ.erase i, (a j - b j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [a', Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
          rw [heq]; simp only [a', Pi.sub_apply, Pi.single_eq_same]; omega
        omega
      exact mem_of_sub_single_aux hstep n hba' ha' hsum'

/-- A subset `Λ ⊆ \mathbb{N}_0^d` is downward closed iff it is closed under `k ↦ k - e_i`. -/
theorem isLowerSet_iff_sub_single {d : ℕ} {Λ : Set (Fin d → ℕ)} :
    IsLowerSet Λ ↔ ∀ k ∈ Λ, ∀ i : Fin d, 1 ≤ k i → k - Pi.single i 1 ∈ Λ :=
  ⟨fun hΛ _ hk _ _ ↦ hΛ (fun _ ↦ Nat.sub_le _ _) hk,
    fun hstep _ _ hba ha ↦ mem_of_sub_single_aux hstep _ hba ha rfl⟩

/-- Coordinate-decrement characterization of `IsLowerSet` for a `Finset`. -/
theorem isLowerSet_coe_iff_sub_single {d : ℕ} {Λ : Finset (Fin d → ℕ)} :
    IsLowerSet (Λ : Set (Fin d → ℕ)) ↔
      ∀ k ∈ Λ, ∀ i : Fin d, 1 ≤ k i → k - Pi.single i 1 ∈ Λ := isLowerSet_iff_sub_single

/-- Every nonempty lower set in `\mathbb{N}_0^d` contains `0`. -/
theorem zero_mem_of_isLowerSet {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) (hne : Λ.Nonempty) : (0 : Fin d → ℕ) ∈ Λ :=
  hne.elim fun _ hk ↦ hΛ (fun _ ↦ Nat.zero_le _) hk

/-- Every nonempty finite lower set in `\mathbb{N}_0^d` contains `0`. -/
theorem zero_mem_finset_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) : (0 : Fin d → ℕ) ∈ Λ :=
  zero_mem_of_isLowerSet hΛ hne

/-- A lower set in `\mathbb{N}_0^d` is nonempty iff it contains `0`. -/
theorem nonempty_iff_zero_mem_of_isLowerSet {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ) :
    Λ.Nonempty ↔ (0 : Fin d → ℕ) ∈ Λ :=
  ⟨zero_mem_of_isLowerSet hΛ, fun h0 ↦ ⟨0, h0⟩⟩

/-- Every lower set `Λ` equals `\bigcup_{k \in \Lambda} \mathcal{B}_k`. -/
theorem biUnion_blockSet_eq {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ) :
    (⋃ k ∈ Λ, blockSet k) = Λ := by
  ext h; simp only [Set.mem_iUnion, mem_blockSet]
  exact ⟨fun ⟨_, hk, hle⟩ ↦ hΛ hle hk, fun hh ↦ ⟨h, hh, le_rfl⟩⟩

/-- Finite block-union identity `\Lambda = \bigcup_{k \in \Lambda} \mathcal{B}_k`. -/
theorem biUnion_blockFinset_eq {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) : Λ.biUnion blockFinset = Λ := by
  ext h; simp only [Finset.mem_biUnion, mem_blockFinset]
  exact ⟨fun ⟨_, hk, hle⟩ ↦ hΛ hle hk, fun hh ↦ ⟨h, hh, le_rfl⟩⟩

/-! ### 2. Standard Lower-Set Families and the Hyperbolic Cross Union Theorem -/

/-- Every block set `\mathcal{B}_k` is a lower set. -/
theorem isLowerSet_blockSet {d : ℕ} (k : Fin d → ℕ) : IsLowerSet (blockSet k) :=
  fun _ _ hba ha ↦ le_trans hba ha

/-- Every cross set `\mathcal{C}_k` is a lower set. -/
theorem isLowerSet_crossSet {d : ℕ} (k : Fin d → ℕ) : IsLowerSet (crossSet k) := by
  intro a b hba ha
  rcases mem_crossSet.mp ha with rfl | ⟨j, m, hm, rfl⟩
  · exact mem_crossSet.mpr (Or.inl (funext fun i ↦ Nat.eq_zero_of_le_zero (hba i)))
  · refine mem_crossSet.mpr
      (Or.inr ⟨j, b j, le_trans (hba j) (by simpa using hm), funext fun i ↦ ?_⟩)
    by_cases hij : i = j
    · subst hij; simp
    · have hbi : b i = 0 := Nat.eq_zero_of_le_zero (by simpa [Pi.single_eq_of_ne hij] using hba i)
      simp [Pi.single_eq_of_ne hij, hbi]

/-- Every weighted simplex `\mathcal{S}_{w,u}` with `w \ge 0` is a lower set. -/
theorem isLowerSet_simplexSet {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 ≤ w j) (u : ℝ) :
    IsLowerSet (simplexSet w u) := fun _ _ hba ha ↦ le_trans (weightedL1NormNat_mono hw hba) ha

/-- For `w > 0`, `simplexFinset w u` defines a lower set. -/
theorem isLowerSet_simplexFinset {d : ℕ} {w : Fin d → ℝ} (hw : ∀ j, 0 < w j) (u : ℝ) :
    IsLowerSet (simplexFinset w u : Set (Fin d → ℕ)) :=
  coe_simplexFinset_of_pos hw u ▸ isLowerSet_simplexSet (fun j ↦ le_of_lt (hw j)) u

/-- Every isotropic simplex `\mathcal{S}_{\mathbf{1},k}` is a lower set. -/
theorem isLowerSet_isoSimplexSet {d : ℕ} (k : ℕ) : IsLowerSet (isoSimplexSet (d := d) k) :=
  (isoSimplexSet_eq_simplexSet k).symm ▸ isLowerSet_simplexSet (fun _ ↦ zero_le_one) (k : ℝ)

/-- Every finite isotropic simplex `isoSimplexFinset k` defines a lower set. -/
theorem isLowerSet_isoSimplexFinset {d : ℕ} (k : ℕ) :
    IsLowerSet (isoSimplexFinset (d := d) k : Set (Fin d → ℕ)) :=
  coe_isoSimplexFinset k ▸ isLowerSet_isoSimplexSet k

/-- The `\ell_2`-ball intersection `\{k \in \mathbb{N}_0^d \mid \sum_j k_j^2 \le r^2\}` is lower. -/
theorem isLowerSet_l2Ball {d : ℕ} (r : ℝ) :
    IsLowerSet { k : Fin d → ℕ | ∑ j : Fin d, (k j : ℝ) ^ 2 ≤ r ^ 2 } := by
  intro a b hba ha
  simp only [Set.mem_ofPred_eq] at ha ⊢
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) ha
  have hle : (b j : ℝ) ≤ (a j : ℝ) := Nat.cast_le.mpr (hba j)
  nlinarith [Nat.cast_nonneg (α := ℝ) (b j)]

/-- Every hyperbolic cross `\mathcal{H}_{d,N}` is a lower set. -/
theorem isLowerSet_hyperbolicCross (d N : ℕ) :
    IsLowerSet (hyperbolicCrossFinset d N : Set (Fin d → ℕ)) := by
  intro a b hba ha
  simp only [Finset.mem_coe, mem_hyperbolicCrossFinset] at ha ⊢
  exact le_trans (Finset.prod_le_prod fun j _ ↦ Nat.add_le_add_right (hba j) 1) ha

/-- A multi-index `k` belongs to `\mathcal{H}_{d,N}` iff `k` lies in some finite lower set of
cardinality at most `N`. -/
theorem mem_hyperbolicCrossFinset_iff_exists_lower_card_le {d N : ℕ} {k : Fin d → ℕ} :
    k ∈ hyperbolicCrossFinset d N ↔
      ∃ Λ : Finset (Fin d → ℕ),
        IsLowerSet (Λ : Set (Fin d → ℕ)) ∧ Λ.card ≤ N ∧ k ∈ Λ := by
  rw [mem_hyperbolicCrossFinset]
  constructor
  · intro hprod
    exact ⟨blockFinset k, coe_blockFinset k ▸ isLowerSet_blockSet k,
      by rwa [card_blockFinset], mem_blockFinset.mpr le_rfl⟩
  · rintro ⟨Λ, hΛ, hcard, hk⟩
    rw [← card_blockFinset]
    exact le_trans (Finset.card_le_card fun _ hh ↦ hΛ (mem_blockFinset.mp hh) hk) hcard

/-- The hyperbolic cross `\mathcal{H}_{d,N}` is the union of all finite lower sets of
cardinality at most `N`. -/
theorem coe_hyperbolicCrossFinset_eq_iUnion (d N : ℕ) :
    (hyperbolicCrossFinset d N : Set (Fin d → ℕ)) =
      ⋃ (Λ : Finset (Fin d → ℕ)) (_ : IsLowerSet (Λ : Set (Fin d → ℕ)))
        (_ : Λ.card ≤ N), (Λ : Set (Fin d → ℕ)) := by
  ext k
  rw [Finset.mem_coe, mem_hyperbolicCrossFinset_iff_exists_lower_card_le, Set.mem_iUnion]
  simp only [Set.mem_iUnion, Finset.mem_coe]
  exact ⟨fun ⟨Λ, h1, h2, h3⟩ ↦ ⟨Λ, h1, h2, h3⟩, fun ⟨Λ, h1, h2, h3⟩ ↦ ⟨Λ, h1, h2, h3⟩⟩

/-! ### 3. General Properties of Maximal and Extremal Elements -/

/-- In a lower set `Λ`, `k` is maximal iff `k ∈ Λ` and `k + e_i ∉ Λ` for every `i`. -/
theorem mem_maximalSet_iff_add_single_notMem {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {k : Fin d → ℕ} :
    k ∈ maximalSet Λ ↔ k ∈ Λ ∧ ∀ i : Fin d, k + Pi.single i 1 ∉ Λ := by
  rw [mem_maximalSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hmax i hmem
    have hi := congr_fun (hmax (k + Pi.single i 1) hmem fun _ ↦ Nat.le_add_right _ _) i
    simp at hi
  · intro hnot h hh hkh
    by_contra hne
    have hex : ∃ i : Fin d, h i ≠ k i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hlt : k i + 1 ≤ h i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (hkh i) (Ne.symm hi))
    refine hnot i (hΛ (fun j ↦ ?_) hh)
    by_cases hji : j = i
    · subst hji; simpa using hlt
    · simpa [Pi.single_eq_of_ne hji] using hkh j

/-- Finite lower-set characterization of `maximalFinset` via unit coordinate increments. -/
theorem mem_maximalFinset_iff_add_single_notMem {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {k : Fin d → ℕ} :
    k ∈ maximalFinset Λ ↔ k ∈ Λ ∧ ∀ i : Fin d, k + Pi.single i 1 ∉ Λ := by
  rw [← Finset.mem_coe, coe_maximalFinset, mem_maximalSet_iff_add_single_notMem hΛ]; simp

/-- Every element `x` of a finite multi-index set `Λ` is dominated by a maximal element of `Λ`. -/
theorem exists_maximalFinset_ge {d : ℕ} {Λ : Finset (Fin d → ℕ)} {x : Fin d → ℕ} (hx : x ∈ Λ) :
    ∃ k ∈ maximalFinset Λ, x ≤ k := by
  let S := Λ.filter fun k ↦ x ≤ k
  obtain ⟨k, hkS, hkmax⟩ :=
    S.exists_max_image (fun k ↦ ∑ i : Fin d, k i) ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
  rcases Finset.mem_filter.mp hkS with ⟨hkΛ, hxk⟩
  refine ⟨k, mem_maximalFinset.mpr ⟨hkΛ, fun h hhΛ hkh ↦ ?_⟩, hxk⟩
  have hsum_le := hkmax h (Finset.mem_filter.mpr ⟨hhΛ, le_trans hxk hkh⟩)
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hkh i).mp
    (le_antisymm (Finset.sum_le_sum fun i _ ↦ hkh i) hsum_le)
  exact funext fun i ↦ (heq i (Finset.mem_univ i)).symm

/-- Every nonempty finite multi-index set has at least one maximal element. -/
theorem maximalFinset_nonempty {d : ℕ} {Λ : Finset (Fin d → ℕ)} (hne : Λ.Nonempty) :
    (maximalFinset Λ).Nonempty :=
  hne.elim fun _ hx ↦ let ⟨k, hk, _⟩ := exists_maximalFinset_ge hx; ⟨k, hk⟩

/-- Block decomposition `\Lambda = \bigcup_{k \in \mathcal{E}_{\le}(\Lambda)} \mathcal{B}_k`. -/
theorem biUnion_maximalFinset_blockFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    (maximalFinset Λ).biUnion blockFinset = Λ := by
  ext x; simp only [Finset.mem_biUnion, mem_blockFinset]
  exact ⟨fun ⟨_, hk, hxk⟩ ↦ hΛ hxk (maximalFinset_subset Λ hk), exists_maximalFinset_ge⟩

/-- Whenever `0 ∈ Λ`, `0` is an extremal element of `Λ`. -/
theorem zero_mem_extremalSet {d : ℕ} {Λ : Set (Fin d → ℕ)} (h0 : (0 : Fin d → ℕ) ∈ Λ) :
    (0 : Fin d → ℕ) ∈ extremalSet Λ := by
  refine ⟨h0, fun h _ h' _ hmid ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩⟩ <;>
    · have hj : 2 * (0 : Fin d → ℕ) j = h j + h' j := congr_fun hmid j
      have h0j : (0 : Fin d → ℕ) j = 0 := rfl
      omega

/-- Finite-set version of `zero_mem_extremalSet`. -/
theorem zero_mem_extremalFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} (h0 : (0 : Fin d → ℕ) ∈ Λ) :
    (0 : Fin d → ℕ) ∈ extremalFinset Λ := by
  rw [← Finset.mem_coe, coe_extremalFinset]; exact zero_mem_extremalSet h0

/-- In a lower set `Λ`, if `k + e_j ∈ Λ` for some `j ∈ \mathrm{supp}(k)`, then `k ∉
\mathcal{E}(\Lambda)`. -/
theorem notMem_extremalSet_of_add_single_mem {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {k : Fin d → ℕ} {j : Fin d}
    (hj : j ∈ coordSupport k) (hadd : k + Pi.single j 1 ∈ Λ) :
    k ∉ extremalSet Λ := by
  rintro ⟨hk, hext⟩
  have hkj : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr (mem_coordSupport.mp hj)
  have hmid : 2 • k = (k - Pi.single j 1) + (k + Pi.single j 1) := by
    ext i; by_cases hij : i = j
    · subst hij; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
        Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hij]; omega
  have heq := congr_fun (hext _ (hΛ (fun _ ↦ Nat.sub_le _ _) hk) _ hadd hmid).2 j
  simp at heq

/-- Finite-set version of `notMem_extremalSet_of_add_single_mem`. -/
theorem notMem_extremalFinset_of_add_single_mem {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {k : Fin d → ℕ} {j : Fin d}
    (hj : j ∈ coordSupport k) (hadd : k + Pi.single j 1 ∈ Λ) :
    k ∉ extremalFinset Λ := by
  rw [← Finset.mem_coe, coe_extremalFinset]; exact notMem_extremalSet_of_add_single_mem hΛ hj hadd

/-- In a lower set `Λ`, any rank-1 element `k ∈ Λ` (`|k|_0 = 1`) with active coordinate
`j ∈ \mathrm{supp}(k)` satisfying `k + e_j ∉ Λ` is extremal in `Λ`. -/
theorem mem_extremalSet_of_supportCard_eq_one_of_add_single_notMem {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {k : Fin d → ℕ} (hk : k ∈ Λ) (h1 : supportCard k = 1)
    {j : Fin d} (hj : j ∈ coordSupport k) (hnot : k + Pi.single j 1 ∉ Λ) :
    k ∈ extremalSet Λ := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hsupp : coordSupport k = {j} := (Finset.mem_singleton.mp (ha ▸ hj)) ▸ ha
  have hzero_off : ∀ i : Fin d, i ≠ j → k i = 0 := fun i hij ↦ by
    by_contra hki; exact hij (Finset.mem_singleton.mp (hsupp ▸ mem_coordSupport.mpr hki))
  refine ⟨hk, fun h hh h' hh' hmid ↦ ?_⟩
  have hle_j : ∀ x ∈ Λ, x j ≤ k j := fun x hx ↦ by
    by_contra hgt
    refine hnot (hΛ (fun i ↦ ?_) hx)
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hij, hzero_off i hij]
  have hoff : ∀ i : Fin d, i ≠ j → h i = 0 ∧ h' i = 0 := fun i hij ↦ by
    have hi : 0 = h i + h' i := by simpa [hzero_off i hij] using congr_fun hmid i
    exact ⟨by omega, by omega⟩
  have hjk := hle_j h hh
  have hjk' := hle_j h' hh'
  have hmid_j : 2 * k j = h j + h' j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hmid j
  constructor <;> ext i <;> by_cases hij : i = j
  · subst hij; omega
  · rw [(hoff i hij).1, hzero_off i hij]
  · subst hij; omega
  · rw [(hoff i hij).2, hzero_off i hij]

/-- In a lower set `Λ`, every maximal element `k` with `|k|_0 = 1` is extremal in `Λ`. -/
theorem mem_extremalSet_of_maximal_of_supportCard_eq_one {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {k : Fin d → ℕ} (hmax : k ∈ maximalSet Λ) (h1 : supportCard k = 1) :
    k ∈ extremalSet Λ := by
  rcases (mem_maximalSet_iff_add_single_notMem hΛ).mp hmax with ⟨hk, hnot⟩
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
  exact mem_extremalSet_of_supportCard_eq_one_of_add_single_notMem hΛ hk h1
    (hj ▸ Finset.mem_singleton_self j) (hnot j)

/-- Finite-set version of `mem_extremalSet_of_maximal_of_supportCard_eq_one`. -/
theorem mem_extremalFinset_of_maximal_of_supportCard_eq_one {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {k : Fin d → ℕ}
    (hmax : k ∈ maximalFinset Λ) (h1 : supportCard k = 1) :
    k ∈ extremalFinset Λ := by
  rw [← Finset.mem_coe, coe_extremalFinset]
  rw [← Finset.mem_coe, coe_maximalFinset] at hmax
  exact mem_extremalSet_of_maximal_of_supportCard_eq_one hΛ hmax h1

/-- Two-dimensional counterexample showing maximal elements need not be extremal: `(1, 1)` is
maximal in `\mathcal{S}_{\mathbf{1},2}` yet is the midpoint of `(2, 0)` and `(0, 2)`. -/
theorem maximal_not_extremal_isoSimplexFinset_two :
    (![1, 1] : Fin 2 → ℕ) ∈ maximalFinset (isoSimplexFinset 2) ∧
      (![1, 1] : Fin 2 → ℕ) ∉ extremalFinset (isoSimplexFinset 2) := by
  constructor
  · rw [mem_maximalFinset_iff_add_single_notMem (isLowerSet_isoSimplexFinset 2)]
    refine ⟨by rw [mem_isoSimplexFinset, Fin.sum_univ_two]; decide, fun i ↦ ?_⟩
    rw [mem_isoSimplexFinset, Fin.sum_univ_two]; fin_cases i <;> decide
  · rw [mem_extremalFinset]; rintro ⟨_, hext⟩
    have h20 : (![2, 0] : Fin 2 → ℕ) ∈ isoSimplexFinset 2 := by
      rw [mem_isoSimplexFinset, Fin.sum_univ_two]; decide
    have h02 : (![0, 2] : Fin 2 → ℕ) ∈ isoSimplexFinset 2 := by
      rw [mem_isoSimplexFinset, Fin.sum_univ_two]; decide
    have hmid : 2 • (![1, 1] : Fin 2 → ℕ) = ![2, 0] + ![0, 2] := by
      ext i; fin_cases i <;> rfl
    have h0 := congr_fun (hext ![2, 0] h20 ![0, 2] h02 hmid).1 0; simp at h0

/-! ### 4. Pointwise Sums of Lower Sets and Mirrored Sets -/

/-- Minkowski sum of block sets: `\mathcal{B}_h \oplus \mathcal{B}_k = \mathcal{B}_{h + k}`. -/
@[simp]
theorem blockSet_add_blockSet {d : ℕ} (h k : Fin d → ℕ) :
    blockSet h + blockSet k = blockSet (h + k) := by
  ext x; simp only [Set.mem_add, mem_blockSet]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact add_le_add ha hb
  · intro hx
    refine ⟨fun j ↦ min (x j) (h j), fun j ↦ min_le_right _ _,
      fun j ↦ x j - min (x j) (h j), fun j ↦ ?_, funext fun j ↦ ?_⟩
    · have hxj : x j ≤ h j + k j := hx j
      simp only [min_def]; split_ifs <;> omega
    · simp only [Pi.add_apply]; exact Nat.add_sub_cancel' (min_le_left (x j) (h j))

/-- Finite `Finset` Minkowski sum `\mathcal{B}_h \oplus \mathcal{B}_k = \mathcal{B}_{h + k}`. -/
@[simp]
theorem blockFinset_add_blockFinset {d : ℕ} (h k : Fin d → ℕ) :
    blockFinset h + blockFinset k = blockFinset (h + k) :=
  Finset.coe_injective <| by
    rw [Finset.coe_add, coe_blockFinset, coe_blockFinset, coe_blockFinset, blockSet_add_blockSet]

/-- The Minkowski sum `\Lambda \oplus \Lambda'` of two lower sets is a lower set. -/
theorem isLowerSet_add {d : ℕ} {Λ Λ' : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) (hΛ' : IsLowerSet Λ') : IsLowerSet (Λ + Λ') := by
  rintro _ x hxy ⟨a, ha, b, hb, rfl⟩
  have hx : x ∈ blockSet a + blockSet b := by rw [blockSet_add_blockSet]; exact hxy
  rcases Set.mem_add.mp hx with ⟨a', ha', b', hb', rfl⟩
  exact ⟨a', hΛ ha' ha, b', hΛ' hb' hb, rfl⟩

/-- Finite-set version of `isLowerSet_add`. -/
theorem isLowerSet_coe_add {d : ℕ} {Λ Λ' : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hΛ' : IsLowerSet (Λ' : Set (Fin d → ℕ))) :
    IsLowerSet ((Λ + Λ' : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) :=
  (Finset.coe_add Λ Λ').symm ▸ isLowerSet_add hΛ hΛ'

/-- Mirrored sets commute with Minkowski sums on lower sets:
`\mathcal{M}(\Lambda \oplus \Lambda') = \mathcal{M}(\Lambda) \oplus \mathcal{M}(\Lambda')`. -/
theorem mirroredSet_add {d : ℕ} {Λ Λ' : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) (hΛ' : IsLowerSet Λ') :
    mirroredSet (Λ + Λ') = mirroredSet Λ + mirroredSet Λ' := by
  ext ℓ; constructor
  · intro hℓ; rcases Set.mem_add.mp (mem_mirroredSet.mp hℓ) with ⟨a, ha, b, hb, hab⟩
    let s := intSign ℓ
    refine ⟨applySign s a, mem_mirroredSet.mpr ?_, applySign s b, mem_mirroredSet.mpr ?_, ?_⟩
    · convert ha using 1; ext j
      simp only [intAbsMulti_apply, applySign_apply, Int.natAbs_mul, s, intSign_apply]
      split_ifs <;> simp
    · convert hb using 1; ext j
      simp only [intAbsMulti_apply, applySign_apply, Int.natAbs_mul, s, intSign_apply]
      split_ifs <;> simp
    · ext j; have hsum := congr_fun (applySign_intSign_intAbsMulti ℓ) j
      rw [← hab] at hsum; simpa [s, applySign_apply, mul_add] using hsum
  · rintro ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, rfl⟩; rw [mem_mirroredSet] at hℓ₁ hℓ₂ ⊢
    exact isLowerSet_add hΛ hΛ' (fun j ↦ Int.natAbs_add_le (ℓ₁ j) (ℓ₂ j))
      ⟨intAbsMulti ℓ₁, hℓ₁, intAbsMulti ℓ₂, hℓ₂, rfl⟩

/-- Finite `Finset` version of `mirroredSet_add`. -/
theorem mirroredFinset_add {d : ℕ} {Λ Λ' : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hΛ' : IsLowerSet (Λ' : Set (Fin d → ℕ))) :
    mirroredFinset (Λ + Λ') = mirroredFinset Λ + mirroredFinset Λ' :=
  Finset.coe_injective <| by
    rw [coe_mirroredFinset, Finset.coe_add, Finset.coe_add, coe_mirroredFinset,
      coe_mirroredFinset, mirroredSet_add hΛ hΛ']

/-- Difference-sum symmetry `\mathcal{M}(\Lambda) - \mathcal{M}(\Lambda) =
\mathcal{M}(\Lambda) + \mathcal{M}(\Lambda)`. -/
@[simp]
theorem mirroredSet_sub_self {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    mirroredSet Λ - mirroredSet Λ = mirroredSet Λ + mirroredSet Λ := by
  ext x
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, -b, neg_mem_mirroredSet hb, h ▸ sub_eq_add_neg a b⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, -b, neg_mem_mirroredSet hb, by simp [h]⟩⟩

/-- Finite `Finset` difference-sum symmetry for `mirroredFinset`. -/
@[simp]
theorem mirroredFinset_sub_self {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    mirroredFinset Λ - mirroredFinset Λ = mirroredFinset Λ + mirroredFinset Λ :=
  Finset.coe_injective <| by
    rw [Finset.coe_sub, Finset.coe_add, coe_mirroredFinset, mirroredSet_sub_self]

/-- Maximal elements satisfy `\mathcal{E}_{\le}(\Lambda \oplus \Lambda') \subseteq
\mathcal{E}_{\le}(\Lambda) \oplus \mathcal{E}_{\le}(\Lambda')`. -/
theorem maximalSet_add_subset {d : ℕ} (Λ Λ' : Set (Fin d → ℕ)) :
    maximalSet (Λ + Λ') ⊆ maximalSet Λ + maximalSet Λ' := by
  rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
  refine ⟨a, ⟨ha, fun a' ha' haa' ↦ funext fun j ↦ Nat.add_right_cancel
      (congr_fun (hmax (a' + b) ⟨a', ha', b, hb, rfl⟩ (add_le_add haa' le_rfl)) j)⟩,
    b, ⟨hb, fun b' hb' hbb' ↦ funext fun j ↦ Nat.add_left_cancel
      (congr_fun (hmax (a + b') ⟨a, ha, b', hb', rfl⟩ (add_le_add le_rfl hbb')) j)⟩, rfl⟩

/-- Finite `Finset` version of `maximalSet_add_subset`. -/
theorem maximalFinset_add_subset {d : ℕ} (Λ Λ' : Finset (Fin d → ℕ)) :
    maximalFinset (Λ + Λ') ⊆ maximalFinset Λ + maximalFinset Λ' := by
  rw [← Finset.coe_subset, coe_maximalFinset, Finset.coe_add, Finset.coe_add,
    coe_maximalFinset, coe_maximalFinset]
  exact maximalSet_add_subset _ _

/-- In positive dimension `d > 0`, `\mathcal{C}_h \oplus \mathcal{C}_k = \bigcup_{i, j}
\mathcal{B}_{h_i e_i + k_j e_j}`. -/
theorem crossSet_add_crossSet {d : ℕ} [NeZero d] (h k : Fin d → ℕ) :
    crossSet h + crossSet k =
      ⋃ (i : Fin d) (j : Fin d), blockSet (Pi.single i (h i) + Pi.single j (k j)) := by
  ext x; simp only [Set.mem_add, Set.mem_iUnion, mem_blockSet]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hdom : ∀ {u v : Fin d → ℕ}, u ∈ crossSet v → ∃ i : Fin d, u ≤ Pi.single i (v i) := by
      intro u v huv
      rcases mem_crossSet.mp huv with rfl | ⟨i, m, hm, rfl⟩
      · exact ⟨0, fun _ ↦ Nat.zero_le _⟩
      · refine ⟨i, fun l ↦ ?_⟩; by_cases hli : l = i
        · subst hli; simpa using hm
        · simp [Pi.single_eq_of_ne hli]
    obtain ⟨i, hi⟩ := hdom ha; obtain ⟨j, hj⟩ := hdom hb; exact ⟨i, j, add_le_add hi hj⟩
  · rintro ⟨i, j, hle⟩
    have hx : x ∈ blockSet (Pi.single i (h i)) + blockSet (Pi.single j (k j)) := by
      rw [blockSet_add_blockSet]; exact hle
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, isLowerSet_crossSet h ha (mem_crossSet.mpr (Or.inr ⟨i, h i, le_rfl, rfl⟩)),
      b, isLowerSet_crossSet k hb (mem_crossSet.mpr (Or.inr ⟨j, k j, le_rfl, rfl⟩)), rfl⟩

/-- Finite `Finset` Minkowski sum formula for cross sets (`d > 0`). -/
theorem crossFinset_add_crossFinset {d : ℕ} [NeZero d] (h k : Fin d → ℕ) :
    crossFinset h + crossFinset k =
      Finset.univ.biUnion fun i : Fin d ↦
        Finset.univ.biUnion fun j : Fin d ↦
          blockFinset (Pi.single i (h i) + Pi.single j (k j)) := by
  apply Finset.coe_injective; ext x
  simpa [Finset.coe_add, coe_crossFinset] using Set.ext_iff.mp (crossSet_add_crossSet h k) x

/-- Upper inclusion `\mathcal{S}_{w, u_1} \oplus \mathcal{S}_{w, u_2} \subseteq
\mathcal{S}_{w, u_1 + u_2}` for weighted simplices. -/
theorem simplexSet_add_subset {d : ℕ} (w : Fin d → ℝ) (u₁ u₂ : ℝ) :
    simplexSet w u₁ + simplexSet w u₂ ⊆ simplexSet w (u₁ + u₂) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩; rw [mem_simplexSet, weightedL1NormNat_add]; exact add_le_add ha hb

/-- Lower inclusion `\mathcal{S}_{w, u_1 + u_2 - \max_i w_i} \subseteq \mathcal{S}_{w, u_1}
\oplus \mathcal{S}_{w, u_2}` for `w > 0` and `u_1, u_2 \ge 0`. -/
theorem subset_simplexSet_add {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    simplexSet w (u₁ + u₂ - Finset.univ.sup' Finset.univ_nonempty w) ⊆
      simplexSet w u₁ + simplexSet w u₂ := by
  intro h hh; rw [mem_simplexSet] at hh
  by_cases hh₁ : weightedL1NormNat w h ≤ u₁
  · exact ⟨h, hh₁, 0, by rwa [mem_simplexSet, weightedL1NormNat_zero], add_zero h⟩
  · push Not at hh₁
    let S := (blockFinset h).filter fun k ↦ weightedL1NormNat w k ≤ u₁
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (weightedL1NormNat w) ⟨0, Finset.mem_filter.mpr
      ⟨mem_blockFinset.mpr fun _ ↦ Nat.zero_le _, by rwa [weightedL1NormNat_zero]⟩⟩
    rcases Finset.mem_filter.mp hkS with ⟨hkh_mem, hku₁⟩
    have hkh : k ≤ h := mem_blockFinset.mp hkh_mem
    have hkne : k ≠ h := fun heq ↦ by subst heq; linarith
    have hex : ∃ i : Fin d, k i < h i := by
      by_contra hall; push Not at hall
      exact hkne (funext fun i ↦ le_antisymm (hkh i) (hall i))
    rcases hex with ⟨i, hi⟩
    have hstep_le : k + Pi.single i 1 ≤ h := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simpa [Pi.single_eq_of_ne hji] using hkh j
    have hgt_u₁ : u₁ < weightedL1NormNat w (k + Pi.single i 1) := by
      by_contra hle; push Not at hle
      have hle_max := hkmax _ (Finset.mem_filter.mpr ⟨mem_blockFinset.mpr hstep_le, hle⟩)
      rw [weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one, mul_one] at hle_max
      linarith [hw i]
    rw [weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one, mul_one] at hgt_u₁
    have hwi_le := Finset.le_sup' w (Finset.mem_univ i)
    have hdecomp : k + (h - k) = h := funext fun j ↦ Nat.add_sub_of_le (hkh j)
    have hnorm : weightedL1NormNat w h =
        weightedL1NormNat w k + weightedL1NormNat w (h - k) := by
      rw [← weightedL1NormNat_add, hdecomp]
    exact ⟨k, hku₁, h - k, by rw [mem_simplexSet]; linarith, hdecomp⟩

/-- Finite `Finset` upper inclusion for weighted simplices (`w > 0`). -/
theorem simplexFinset_add_subset {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) (u₁ u₂ : ℝ) :
    simplexFinset w u₁ + simplexFinset w u₂ ⊆ simplexFinset w (u₁ + u₂) := by
  rw [← Finset.coe_subset, Finset.coe_add, coe_simplexFinset_of_pos hw,
    coe_simplexFinset_of_pos hw, coe_simplexFinset_of_pos hw]
  exact simplexSet_add_subset w u₁ u₂

/-- Finite `Finset` lower inclusion for weighted simplices (`w > 0`, `u_1, u_2 \ge 0`). -/
theorem subset_simplexFinset_add {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    simplexFinset w (u₁ + u₂ - Finset.univ.sup' Finset.univ_nonempty w) ⊆
      simplexFinset w u₁ + simplexFinset w u₂ := by
  rw [← Finset.coe_subset, Finset.coe_add, coe_simplexFinset_of_pos hw,
    coe_simplexFinset_of_pos hw, coe_simplexFinset_of_pos hw]
  exact subset_simplexSet_add hw hu₁ hu₂

/-- Exact Minkowski sum `\mathcal{S}_{\mathbf{1},k_1} \oplus \mathcal{S}_{\mathbf{1},k_2} =
\mathcal{S}_{\mathbf{1},k_1 + k_2}`. -/
@[simp]
theorem isoSimplexSet_add {d : ℕ} (k₁ k₂ : ℕ) :
    isoSimplexSet (d := d) k₁ + isoSimplexSet k₂ = isoSimplexSet (k₁ + k₂) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mem_isoSimplexSet] at ha hb ⊢; simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_le_add ha hb
  · intro h hh; rw [mem_isoSimplexSet] at hh
    by_cases hh₁ : ∑ j : Fin d, h j ≤ k₁
    · exact ⟨h, hh₁, 0, by simp, add_zero h⟩
    · push Not at hh₁
      let S := (blockFinset h).filter fun k ↦ ∑ j : Fin d, k j ≤ k₁
      obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun k ↦ ∑ j : Fin d, k j)
        ⟨0, Finset.mem_filter.mpr ⟨mem_blockFinset.mpr fun _ ↦ Nat.zero_le _, by simp⟩⟩
      rcases Finset.mem_filter.mp hkS with ⟨hkh_mem, hkk₁⟩
      have hkh : k ≤ h := mem_blockFinset.mp hkh_mem
      have hkne : k ≠ h := fun heq ↦ by subst heq; omega
      have hex : ∃ i : Fin d, k i < h i := by
        by_contra hall; push Not at hall
        exact hkne (funext fun i ↦ le_antisymm (hkh i) (hall i))
      rcases hex with ⟨i, hi⟩
      have hstep_le : k + (Pi.single i 1 : Fin d → ℕ) ≤ h := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simpa [Pi.single_eq_of_ne hji] using hkh j
      have hsum_step :
          ∑ j : Fin d, (k + (Pi.single i 1 : Fin d → ℕ)) j = (∑ j : Fin d, k j) + 1 := by
        simp [Pi.add_apply, Finset.sum_add_distrib]
      have hgt : k₁ < (∑ j : Fin d, k j) + 1 := by
        by_contra hle; push Not at hle
        have hle_max := hkmax _ (Finset.mem_filter.mpr
          ⟨mem_blockFinset.mpr hstep_le, by rw [hsum_step]; exact hle⟩)
        omega
      have heq_k₁ : ∑ j : Fin d, k j = k₁ := by omega
      have hdecomp : k + (h - k) = h := funext fun j ↦ Nat.add_sub_of_le (hkh j)
      have hsum_h : ∑ j : Fin d, h j = ∑ j : Fin d, k j + ∑ j : Fin d, (h - k) j := by
        conv_lhs => rw [← hdecomp]
        simp_rw [Pi.add_apply, Finset.sum_add_distrib]
      exact ⟨k, hkk₁, h - k, by rw [mem_isoSimplexSet]; omega, hdecomp⟩

/-- Finite `Finset` Minkowski sum identity for isotropic simplices. -/
@[simp]
theorem isoSimplexFinset_add {d : ℕ} (k₁ k₂ : ℕ) :
    isoSimplexFinset (d := d) k₁ + isoSimplexFinset k₂ = isoSimplexFinset (k₁ + k₂) :=
  Finset.coe_injective <| by
    rw [Finset.coe_add, coe_isoSimplexFinset, coe_isoSimplexFinset, coe_isoSimplexFinset,
      isoSimplexSet_add]

end Papers.arxiv_2406_10145
