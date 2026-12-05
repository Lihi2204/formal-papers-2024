module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory H. Colbert, "Chain Conditions and
   Optimal Elements in Generalized Union-Closed Families of Sets", arXiv:2412.18740,
   https://arxiv.org/abs/2412.18740, DOI: https://doi.org/10.1007/s11083-025-09717-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18740.Basic

/-!
# Chain Conditions and Optimal Elements in Set Families

This module formalizes Sections 3.1 and 3.2 of Cory H. Colbert, *Chain Conditions and Optimal
Elements in Generalized Union-Closed Families of Sets* (`arXiv:2412.18740`), together with the
Section 1 counterexample `Papers.arxiv_2412_18740.poonenRayFamily` and the counterexample
`Papers.arxiv_2412_18740.dccNonCountableFamily` refuting the unnumbered Section 1 preview lemma
when countable union-closure is omitted.

In Section 3.1, we formalize `Papers.arxiv_2412_18740.initialIntervalFamily`, show that under
`WellFoundedGT` on $(\mathcal{F}, \subseteq)$ binary union-closure is equivalent to arbitrary
nonempty union-closure, and deduce greatest elements $\bigcup \mathcal{F}$ for nonempty
union-closed families (and nonempty avoiding subfamilies $\mathcal{F}_x^c$) satisfying ACC.

In Section 3.2, we analyze `Papers.arxiv_2412_18740.poonenRayFamily` (which fails DCC, fails ACC
on `Papers.arxiv_2412_18740.containingSubfamilies`, and has no abundant or optimal elements), and
prove that for a countably union-closed family $\mathcal{F}$, `WellFoundedLT` on
$(\mathcal{F}, \subseteq)$ implies `WellFoundedGT` on $(\mathscr{N}(\mathcal{F}), \subseteq)$,
yielding optimal elements above every $\mathcal{F}_a \in \mathscr{N}(\mathcal{F})$. We construct
the separating binary union-closed DCC family `Papers.arxiv_2412_18740.dccNonCountableFamily`
on `ℕ ⊕ (ℕ × Bool)` showing that countable union-closure cannot be omitted in the Section 1
preview lemma, formalize the $\mathcal{P}(\mathbb{N})$ converse counterexample, and deduce
arbitrary union-closure and optimal elements for finite-dimensional nontrivial union-closed
families.

## Main declarations

- `Papers.arxiv_2412_18740.initialIntervalFamily`,
  `Papers.arxiv_2412_18740.sUnion_notMem_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.not_isArbitrarilyUnionClosed_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_initialIntervalFamily`: initial-interval union-closed
  family failing ACC and arbitrary union-closure.
- `Papers.arxiv_2412_18740.isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT`,
  `Papers.arxiv_2412_18740.sUnion_finite_nonempty_iff_isArbitrarilyUnionClosed_of_wellFoundedGT`:
  equivalence of finite nonempty and arbitrary nonempty union-closure under ACC.
- `Papers.arxiv_2412_18740.sUnion_mem_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.isTop_sUnion_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.sUnion_avoidingSubfamily_mem_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.exists_isTop_avoidingSubfamily_of_wellFoundedGT_of_isUnionClosed`:
  greatest elements in $(\mathcal{F}, \subseteq)$ and $(\mathcal{F}_x^c, \subseteq)$ under ACC.
- `Papers.arxiv_2412_18740.poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedLT_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_isAbundant_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_containingSubfamilies_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_isOptimal_poonenRayFamily`: ray family on `ℕ` failing DCC, ACC on
  neighborhoods, abundance, and optimality.
- `Papers.arxiv_2412_18740.wellFoundedGT_containingSubfamilies_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_isOptimal_superset_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_wellFoundedLT`: ACC on $\mathscr{N}(\mathcal{F})$
  and optimal elements for countably union-closed DCC families.
- `Papers.arxiv_2412_18740.dccNonCountableGen`,
  `Papers.arxiv_2412_18740.dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.wellFoundedLT_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_containingSubfamilies_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_isOptimal_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_optimal_existence_without_countablyUnionClosed`: separating binary
  union-closed DCC family failing ACC on neighborhoods and having no optimal elements.
- `Papers.arxiv_2412_18740.not_wellFoundedLT_univ_nat`,
  `Papers.arxiv_2412_18740.isOptimal_univ_nat`,
  `Papers.arxiv_2412_18740.wellFoundedGT_containingSubfamilies_univ_nat`: failure of the converse
  to the DCC-to-ACC implication on $\mathcal{P}(\mathbb{N})$.
- `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_of_finiteDimensionalOrder`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_finiteDimensionalOrder`: arbitrary union-closure
  and optimal elements in finite-dimensional union-closed families.

## Source correspondence

- `ManuscriptOrder-3.tex`, Section 1 (line 143) and Section 3.2
  (line 218): `Papers.arxiv_2412_18740.poonenRayFamily`,
  `Papers.arxiv_2412_18740.poonenRayFamily_def`, `Papers.arxiv_2412_18740.mem_poonenRayFamily`,
  `Papers.arxiv_2412_18740.sUnion_poonenRayFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_poonenRayFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedLT_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_isAbundant_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_containingSubfamilies_poonenRayFamily`,
  `Papers.arxiv_2412_18740.not_isOptimal_poonenRayFamily`.
- Section 1 `\begin{lem*}` (lines 147–149) and Section 3.2 `\label{optimalsExist}` (lines 220–224):
  `Papers.arxiv_2412_18740.wellFoundedGT_containingSubfamilies_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_isOptimal_superset_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_wellFoundedLT`,
  `Papers.arxiv_2412_18740.dccNonCountableGen`,
  `Papers.arxiv_2412_18740.dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.isSeparatingFamily_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.wellFoundedLT_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_isCountablyUnionClosed_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_containingSubfamilies_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_isOptimal_dccNonCountableFamily`,
  `Papers.arxiv_2412_18740.not_optimal_existence_without_countablyUnionClosed`.
- Section 3.1 (line 201), `\label{accImpliesArbitraryClosure}` (lines 206–212), and
  `\label{hasAGreatestElt}` (lines 213–215):
  `Papers.arxiv_2412_18740.initialIntervalFamily`,
  `Papers.arxiv_2412_18740.initialIntervalFamily_def`,
  `Papers.arxiv_2412_18740.mem_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.sUnion_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.isNontrivialFamily_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.sUnion_notMem_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.not_isArbitrarilyUnionClosed_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.not_wellFoundedGT_initialIntervalFamily`,
  `Papers.arxiv_2412_18740.isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT`,
  `Papers.arxiv_2412_18740.sUnion_finite_nonempty_iff_isArbitrarilyUnionClosed_of_wellFoundedGT`,
  `Papers.arxiv_2412_18740.sUnion_mem_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.isTop_sUnion_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.sUnion_avoidingSubfamily_mem_of_wellFoundedGT_of_isUnionClosed`,
  `Papers.arxiv_2412_18740.exists_isTop_avoidingSubfamily_of_wellFoundedGT_of_isUnionClosed`.
- Section 3.2, `\label{remark1}` (lines 225–227) and Corollary (lines 230–235):
  `Papers.arxiv_2412_18740.not_wellFoundedLT_univ_nat`,
  `Papers.arxiv_2412_18740.isOptimal_univ_nat`,
  `Papers.arxiv_2412_18740.wellFoundedGT_containingSubfamilies_univ_nat`,
  `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_krullDim_ne_top`,
  `Papers.arxiv_2412_18740.isArbitrarilyUnionClosed_of_finiteDimensionalOrder`,
  `Papers.arxiv_2412_18740.exists_isOptimal_of_finiteDimensionalOrder`.

## Formalization Notes

The unnumbered preview lemma in Section 1 (`ManuscriptOrder-3.tex`,
lines 147–149) states that if $(\mathcal{F}, \subseteq)$ satisfies DCC, then
$(\mathscr{N}(\mathcal{F}), \subseteq)$ satisfies ACC and optimal elements exist above every
$\mathcal{F}_a \in \mathscr{N}(\mathcal{F})$, omitting the countable union-closure hypothesis that
is explicitly assumed in Section 3.2 (`\label{optimalsExist}`, lines 220–222). Without countable
union-closure, this discrepancy is witnessed by `Papers.arxiv_2412_18740.dccNonCountableFamily`
via `Papers.arxiv_2412_18740.not_optimal_existence_without_countablyUnionClosed`: a nontrivial
separating binary union-closed family on `ℕ ⊕ (ℕ × Bool)` satisfying `WellFoundedLT` whose
neighborhood collection
`Papers.arxiv_2412_18740.containingSubfamilies Papers.arxiv_2412_18740.dccNonCountableFamily`
fails `WellFoundedGT`
(`Papers.arxiv_2412_18740.not_wellFoundedGT_containingSubfamilies_dccNonCountableFamily`) and
has no optimal element (`Papers.arxiv_2412_18740.not_isOptimal_dccNonCountableFamily`).
-/

public section

universe u

namespace Papers.arxiv_2412_18740

open Set Order

section UnionClosedACC

variable {α : Type u} {ℱ 𝒢 : Set (Set α)}

private lemma wellFoundedGT_of_subset [WellFoundedGT ℱ] (h𝒢 : 𝒢 ⊆ ℱ) : WellFoundedGT 𝒢 :=
  InvImage.wf (Set.inclusion h𝒢) wellFounded_gt

/-- The union-closed family `{[n] : n ∈ ℕ}` of initial intervals `{k : ℕ | k ≤ n}` on `ℕ`. -/
def initialIntervalFamily : Set (Set ℕ) :=
  Set.range fun n : ℕ ↦ {k : ℕ | k ≤ n}

theorem initialIntervalFamily_def :
    initialIntervalFamily = Set.range fun n : ℕ ↦ {k : ℕ | k ≤ n} := by
  rfl

@[simp, grind =]
theorem mem_initialIntervalFamily {A : Set ℕ} :
    A ∈ initialIntervalFamily ↔ ∃ n : ℕ, {k : ℕ | k ≤ n} = A := by
  rfl

@[simp]
theorem sUnion_initialIntervalFamily : ⋃₀ initialIntervalFamily = Set.univ := by
  ext k
  simp only [mem_sUnion, mem_initialIntervalFamily, mem_univ, iff_true]
  exact ⟨{m : ℕ | m ≤ k}, ⟨k, rfl⟩, mem_ofPred.mpr le_rfl⟩

/-- The initial-interval family `initialIntervalFamily` is nontrivial. -/
theorem isNontrivialFamily_initialIntervalFamily : IsNontrivialFamily initialIntervalFamily := by
  rw [isNontrivialFamily_iff, sUnion_initialIntervalFamily]
  exact ⟨0, mem_univ 0⟩

/-- The initial-interval family `initialIntervalFamily` is binary union-closed. -/
theorem isUnionClosed_initialIntervalFamily : IsUnionClosed initialIntervalFamily := by
  rw [isUnionClosed_def]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  refine mem_initialIntervalFamily.mpr ⟨max m n, ?_⟩
  ext k; simp [le_max_iff]

/-- The universe `⋃₀ initialIntervalFamily` does not belong to `initialIntervalFamily`. -/
theorem sUnion_notMem_initialIntervalFamily :
    ⋃₀ initialIntervalFamily ∉ initialIntervalFamily := by
  rw [sUnion_initialIntervalFamily, mem_initialIntervalFamily]
  rintro ⟨n, hn⟩
  have hmem : n + 1 ∈ ({k : ℕ | k ≤ n} : Set ℕ) := hn ▸ mem_univ (n + 1)
  rw [mem_ofPred] at hmem
  lia

/-- The initial-interval family `initialIntervalFamily` is not arbitrarily union-closed. -/
theorem not_isArbitrarilyUnionClosed_initialIntervalFamily :
    ¬ IsArbitrarilyUnionClosed initialIntervalFamily := by
  intro harb
  exact sUnion_notMem_initialIntervalFamily (harb.sUnion_self_mem ⟨{k : ℕ | k ≤ 0}, ⟨0, rfl⟩⟩)

/-- The initial-interval family `(initialIntervalFamily, ⊆)` fails `WellFoundedGT`. -/
theorem not_wellFoundedGT_initialIntervalFamily : ¬ WellFoundedGT initialIntervalFamily := by
  intro hwf
  let f : ℕ → initialIntervalFamily := fun n ↦ ⟨{k : ℕ | k ≤ n}, ⟨n, rfl⟩⟩
  have hf : ∀ n, (fun a b : initialIntervalFamily ↦ b < a) (f (n + 1)) (f n) := by
    intro n
    change {k : ℕ | k ≤ n} ⊂ {k : ℕ | k ≤ n + 1}
    refine ssubset_iff_subset_ne.mpr
      ⟨fun _ hk ↦ mem_ofPred.mpr (by rw [mem_ofPred] at hk; lia), fun heq ↦ by
        have hmem : n + 1 ∈ ({k : ℕ | k ≤ n + 1} : Set ℕ) := mem_ofPred.mpr le_rfl
        rw [← heq, mem_ofPred] at hmem; lia⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- In a family `(ℱ, ⊆)` satisfying `WellFoundedGT`, binary union-closure is equivalent to
closure under arbitrary nonempty unions. -/
theorem isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT [WellFoundedGT ℱ] :
    IsUnionClosed ℱ ↔ IsArbitrarilyUnionClosed ℱ := by
  refine ⟨fun hℱ ↦ isArbitrarilyUnionClosed_def.mpr fun S hS hne ↦ ?_,
    IsArbitrarilyUnionClosed.isUnionClosed⟩
  let ℬ : Set (Set α) := {B | ∃ T, T ⊆ S ∧ T.Finite ∧ T.Nonempty ∧ ⋃₀ T = B}
  have hℬ_sub : ℬ ⊆ ℱ := by
    rintro _ ⟨T, hTS, hTfin, hTne, rfl⟩
    exact isUnionClosed_iff_sUnion_finite_nonempty.mp hℱ (hTS.trans hS) hTfin hTne
  obtain ⟨A₀, hA₀⟩ := hne
  have hA₀_mem : A₀ ∈ ℬ := ⟨{A₀}, singleton_subset_iff.mpr hA₀, finite_singleton A₀,
    singleton_nonempty A₀, sUnion_singleton A₀⟩
  have : WellFoundedGT ℬ := wellFoundedGT_of_subset hℬ_sub
  obtain ⟨B, hBmax⟩ := exists_maximal_mem_of_wellFoundedGT ⟨A₀, hA₀_mem⟩
  obtain ⟨T, hTS, hTfin, -, hTB⟩ := hBmax.prop
  have hEq : ⋃₀ S = B := by
    refine Subset.antisymm (sUnion_subset fun A hA ↦ ?_) (hTB ▸ sUnion_mono hTS)
    have hAB_mem : A ∪ B ∈ ℬ := ⟨insert A T, insert_subset hA hTS, hTfin.insert A,
      insert_nonempty A T, by rw [sUnion_insert, hTB]⟩
    exact subset_union_left.trans (hBmax.2 hAB_mem subset_union_right)
  exact hEq.symm ▸ hℬ_sub hBmax.prop

/-- In a family `(ℱ, ⊆)` satisfying `WellFoundedGT`, finite nonempty union-closure is equivalent
to arbitrary nonempty union-closure. -/
theorem sUnion_finite_nonempty_iff_isArbitrarilyUnionClosed_of_wellFoundedGT
    [WellFoundedGT ℱ] :
    (∀ ⦃S⦄, S ⊆ ℱ → S.Finite → S.Nonempty → ⋃₀ S ∈ ℱ) ↔ IsArbitrarilyUnionClosed ℱ := by
  rw [← isUnionClosed_iff_sUnion_finite_nonempty,
    isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT]

/-- If `(ℱ, ⊆)` satisfies `WellFoundedGT` and `ℱ` is nonempty and union-closed, then `⋃₀ ℱ ∈ ℱ`.
-/
theorem sUnion_mem_of_wellFoundedGT_of_isUnionClosed [WellFoundedGT ℱ]
    (hℱ : IsUnionClosed ℱ) (hne : ℱ.Nonempty) : ⋃₀ ℱ ∈ ℱ :=
  (isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT.mp hℱ).sUnion_self_mem hne

/-- If `(ℱ, ⊆)` satisfies `WellFoundedGT` and `ℱ` is nonempty and union-closed, then `⋃₀ ℱ` is
the greatest element of `(ℱ, ⊆)`. -/
theorem isTop_sUnion_of_wellFoundedGT_of_isUnionClosed [WellFoundedGT ℱ]
    (hℱ : IsUnionClosed ℱ) (hne : ℱ.Nonempty) :
    IsTop (⟨⋃₀ ℱ, sUnion_mem_of_wellFoundedGT_of_isUnionClosed hℱ hne⟩ : ℱ) :=
  fun ⟨_, hA⟩ ↦ subset_sUnion_of_mem hA

/-- If `(ℱ, ⊆)` satisfies `WellFoundedGT`, `ℱ` is union-closed, and `avoidingSubfamily ℱ x` is
nonempty, then `⋃₀ (avoidingSubfamily ℱ x) ∈ avoidingSubfamily ℱ x`. -/
theorem sUnion_avoidingSubfamily_mem_of_wellFoundedGT_of_isUnionClosed [WellFoundedGT ℱ]
    (hℱ : IsUnionClosed ℱ) {x : α} (hne : (avoidingSubfamily ℱ x).Nonempty) :
    ⋃₀ (avoidingSubfamily ℱ x) ∈ avoidingSubfamily ℱ x := by
  have : WellFoundedGT (avoidingSubfamily ℱ x) := wellFoundedGT_of_subset avoidingSubfamily_subset
  exact sUnion_mem_of_wellFoundedGT_of_isUnionClosed (hℱ.avoidingSubfamily x) hne

/-- If `(ℱ, ⊆)` satisfies `WellFoundedGT`, `ℱ` is union-closed, and `avoidingSubfamily ℱ x` is
nonempty, then `(avoidingSubfamily ℱ x, ⊆)` has a greatest element. -/
theorem exists_isTop_avoidingSubfamily_of_wellFoundedGT_of_isUnionClosed [WellFoundedGT ℱ]
    (hℱ : IsUnionClosed ℱ) {x : α} (hne : (avoidingSubfamily ℱ x).Nonempty) :
    ∃ M : avoidingSubfamily ℱ x, IsTop M := by
  have : WellFoundedGT (avoidingSubfamily ℱ x) := wellFoundedGT_of_subset avoidingSubfamily_subset
  exact ⟨_, isTop_sUnion_of_wellFoundedGT_of_isUnionClosed (hℱ.avoidingSubfamily x) hne⟩

end UnionClosedACC

section PoonenRayCounterexample

/-- The ray family `{{n : ℕ | i ≤ n} : i ∈ ℕ}` on `ℕ`, consisting of `Set.univ` for `i = 0` and
the cofinite rays `ℕ \ {0, ..., i - 1}` for `i > 0`. -/
def poonenRayFamily : Set (Set ℕ) :=
  Set.range fun i : ℕ ↦ {n : ℕ | i ≤ n}

theorem poonenRayFamily_def :
    poonenRayFamily = Set.range fun i : ℕ ↦ {n : ℕ | i ≤ n} := by
  rfl

@[simp, grind =]
theorem mem_poonenRayFamily {A : Set ℕ} :
    A ∈ poonenRayFamily ↔ ∃ i : ℕ, {n : ℕ | i ≤ n} = A := by
  rfl

@[simp]
theorem sUnion_poonenRayFamily : ⋃₀ poonenRayFamily = Set.univ := by
  ext n
  simp only [mem_sUnion, mem_poonenRayFamily, mem_univ, iff_true]
  exact ⟨{k : ℕ | 0 ≤ k}, ⟨0, rfl⟩, mem_ofPred.mpr (Nat.zero_le n)⟩

/-- The ray family `poonenRayFamily` is nontrivial. -/
theorem isNontrivialFamily_poonenRayFamily : IsNontrivialFamily poonenRayFamily := by
  rw [isNontrivialFamily_iff, sUnion_poonenRayFamily]
  exact ⟨0, mem_univ 0⟩

/-- The ray family `poonenRayFamily` is binary union-closed. -/
theorem isUnionClosed_poonenRayFamily : IsUnionClosed poonenRayFamily := by
  rw [isUnionClosed_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  refine mem_poonenRayFamily.mpr ⟨min i j, ?_⟩
  ext n; simp [min_le_iff]

/-- The ray family `(poonenRayFamily, ⊆)` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_poonenRayFamily : ¬ WellFoundedLT poonenRayFamily := by
  intro hwf
  let f : ℕ → poonenRayFamily := fun i ↦ ⟨{n : ℕ | i ≤ n}, ⟨i, rfl⟩⟩
  have hf : ∀ i, f (i + 1) < f i := by
    intro i
    change {n : ℕ | i + 1 ≤ n} ⊂ {n : ℕ | i ≤ n}
    refine ssubset_iff_subset_ne.mpr
      ⟨fun _ hn ↦ mem_ofPred.mpr (by rw [mem_ofPred] at hn; lia), fun heq ↦ by
        have hi : i ∈ ({n : ℕ | i ≤ n} : Set ℕ) := mem_ofPred.mpr le_rfl
        rw [← heq, mem_ofPred] at hi; lia⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- No natural number `x : ℕ` is abundant in `poonenRayFamily`. -/
theorem not_isAbundant_poonenRayFamily (x : ℕ) : ¬ IsAbundant poonenRayFamily x := by
  intro hx
  obtain ⟨f⟩ := hx.nonempty_embedding
  have hcont_sub :
      containingSubfamily poonenRayFamily x ⊆ (fun i : ℕ ↦ {n : ℕ | i ≤ n}) '' Set.Iic x := by
    intro A hA
    obtain ⟨hA_mem, hxA⟩ := mem_containingSubfamily.mp hA
    obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hA_mem
    exact ⟨i, hxA, rfl⟩
  have hcont_fin : (containingSubfamily poonenRayFamily x).Finite :=
    ((Set.finite_Iic x).image _).subset hcont_sub
  have hav_inf : (avoidingSubfamily poonenRayFamily x).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ {n : ℕ | x + 1 + k ≤ n}) (fun k₁ k₂ hEq ↦ ?_) (fun k ↦ ?_)
    · dsimp only at hEq
      have h₁ : x + 1 + k₂ ∈ ({n : ℕ | x + 1 + k₁ ≤ n} : Set ℕ) :=
        hEq ▸ mem_ofPred.mpr le_rfl
      have h₂ : x + 1 + k₁ ∈ ({n : ℕ | x + 1 + k₂ ≤ n} : Set ℕ) :=
        hEq.symm ▸ mem_ofPred.mpr le_rfl
      rw [mem_ofPred] at h₁ h₂; lia
    · refine mem_avoidingSubfamily.mpr ⟨mem_poonenRayFamily.mpr ⟨x + 1 + k, rfl⟩, fun hx_mem ↦ ?_⟩
      rw [mem_ofPred] at hx_mem; lia
  have : Finite (containingSubfamily poonenRayFamily x) := hcont_fin.to_subtype
  have : Finite (avoidingSubfamily poonenRayFamily x) := Finite.of_injective f f.injective
  have : Infinite (avoidingSubfamily poonenRayFamily x) := hav_inf.to_subtype
  exact not_finite (avoidingSubfamily poonenRayFamily x)

private lemma containingSubfamily_poonenRayFamily_ssubset_succ (x : ℕ) :
    containingSubfamily poonenRayFamily x ⊂ containingSubfamily poonenRayFamily (x + 1) := by
  refine ssubset_iff_subset_ne.mpr ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hA_mem, hxA⟩ := mem_containingSubfamily.mp hA
    obtain ⟨i, rfl⟩ := mem_poonenRayFamily.mp hA_mem
    refine mem_containingSubfamily.mpr ⟨hA_mem, mem_ofPred.mpr ?_⟩
    rw [mem_ofPred] at hxA; lia
  · have hmem : {n : ℕ | x + 1 ≤ n} ∈ containingSubfamily poonenRayFamily (x + 1) :=
      mem_containingSubfamily.mpr ⟨mem_poonenRayFamily.mpr ⟨x + 1, rfl⟩, mem_ofPred.mpr le_rfl⟩
    rw [← heq] at hmem
    have habs : x + 1 ≤ x := mem_ofPred.mp (mem_containingSubfamily.mp hmem).2
    lia

/-- The neighborhood poset `(containingSubfamilies poonenRayFamily, ⊆)` fails `WellFoundedGT`. -/
theorem not_wellFoundedGT_containingSubfamilies_poonenRayFamily :
    ¬ WellFoundedGT (containingSubfamilies poonenRayFamily) := by
  intro hwf
  have hx_mem : ∀ x : ℕ, x ∈ ⋃₀ poonenRayFamily := fun x ↦
    sUnion_poonenRayFamily ▸ mem_univ x
  let f : ℕ → containingSubfamilies poonenRayFamily := fun x ↦
    ⟨containingSubfamily poonenRayFamily x,
      containingSubfamily_mem_containingSubfamilies (hx_mem x)⟩
  have hf :
      ∀ x, (fun a b : containingSubfamilies poonenRayFamily ↦ b < a) (f (x + 1)) (f x) :=
    fun x ↦ containingSubfamily_poonenRayFamily_ssubset_succ x
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- No natural number `x : ℕ` is optimal in `poonenRayFamily`. -/
theorem not_isOptimal_poonenRayFamily (x : ℕ) : ¬ IsOptimal poonenRayFamily x := by
  intro hx
  have hssub := containingSubfamily_poonenRayFamily_ssubset_succ x
  have hmem : x + 1 ∈ ⋃₀ poonenRayFamily := sUnion_poonenRayFamily ▸ mem_univ _
  exact hssub.ne (hx.containingSubfamily_eq_of_subset hmem hssub.subset)

end PoonenRayCounterexample

section OptimalElementsDCC

variable {α : Type u} {ℱ : Set (Set α)}

/-- If `ℱ` is countably union-closed and `(ℱ, ⊆)` satisfies `WellFoundedLT`, then
`(containingSubfamilies ℱ, ⊆)` satisfies `WellFoundedGT`. -/
theorem wellFoundedGT_containingSubfamilies_of_wellFoundedLT
    (hℱ : IsCountablyUnionClosed ℱ) [WellFoundedLT ℱ] :
    WellFoundedGT (containingSubfamilies ℱ) := by
  by_contra hnot
  have hnot_wf : ¬ WellFounded (fun a b : containingSubfamilies ℱ ↦ b < a) := hnot
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hnot_wf
  obtain ⟨⟨𝒜, h𝒜⟩⟩ := hnot_wf
  have hex : ∀ n, ∃ x ∈ ⋃₀ ℱ, containingSubfamily ℱ x = (𝒜 n).1 :=
    fun n ↦ mem_containingSubfamilies.mp (𝒜 n).2
  let x : ℕ → α := fun n ↦ (hex n).choose
  have hx_mem : ∀ n, x n ∈ ⋃₀ ℱ := fun n ↦ (hex n).choose_spec.1
  have hx_eq : ∀ n, containingSubfamily ℱ (x n) = (𝒜 n).1 := fun n ↦ (hex n).choose_spec.2
  have hsub_lt : ∀ n, containingSubfamily ℱ (x n) ⊂ containingSubfamily ℱ (x (n + 1)) := by
    intro n; rw [hx_eq n, hx_eq (n + 1)]; exact h𝒜 n
  have hmono : StrictMono (fun n ↦ containingSubfamily ℱ (x n)) :=
    strictMono_nat_of_lt_succ hsub_lt
  have hX0 : (containingSubfamily ℱ (x 0)).Nonempty :=
    containingSubfamily_nonempty.mpr (hx_mem 0)
  have hXsucc : ∀ n, ∃ Y ∈ containingSubfamily ℱ (x (n + 1)), Y ∉ containingSubfamily ℱ (x n) :=
    fun n ↦ exists_of_ssubset (hsub_lt n)
  let X : ℕ → Set α
    | 0 => hX0.choose
    | n + 1 => (hXsucc n).choose
  have hX_cont : ∀ k, X k ∈ containingSubfamily ℱ (x k) := by
    intro k; cases k with
    | zero => exact hX0.choose_spec
    | succ n => exact (hXsucc n).choose_spec.1
  have hX_mem : ∀ k, X k ∈ ℱ := fun k ↦ (mem_containingSubfamily.mp (hX_cont k)).1
  have hx_in_X : ∀ k, x k ∈ X k := fun k ↦ (mem_containingSubfamily.mp (hX_cont k)).2
  have hx_not_in_X : ∀ ⦃i k : ℕ⦄, i < k → x i ∉ X k := by
    intro i k hik hxi; cases k with
    | zero => lia
    | succ m =>
        have hmem_i : X (m + 1) ∈ containingSubfamily ℱ (x i) :=
          mem_containingSubfamily.mpr ⟨hX_mem (m + 1), hxi⟩
        exact (hXsucc m).choose_spec.2 (hmono.monotone (by lia : i ≤ m) hmem_i)
  let E : ℕ → Set α := fun j ↦ ⋃ k, X (j + k)
  have hE_mem : ∀ j, E j ∈ ℱ := fun j ↦ hℱ.iUnion_nat_mem fun k ↦ hX_mem (j + k)
  let f : ℕ → ℱ := fun j ↦ ⟨E j, hE_mem j⟩
  have hf : ∀ j, f (j + 1) < f j := by
    intro j
    change E (j + 1) ⊂ E j
    refine ssubset_iff_subset_ne.mpr ⟨iUnion_subset fun k ↦ ?_, fun heq ↦ ?_⟩
    · have hshift : j + 1 + k = j + (k + 1) := by lia
      rw [hshift]; exact subset_iUnion (fun m ↦ X (j + m)) (k + 1)
    · have hxj_in : x j ∈ E j := mem_iUnion.mpr ⟨0, by simpa using hx_in_X j⟩
      rw [← heq, mem_iUnion] at hxj_in
      obtain ⟨k, hk⟩ := hxj_in
      exact hx_not_in_X (by lia : j < j + 1 + k) hk
  exact (wellFounded_iff_isEmpty_descending_chain.mp wellFounded_lt).false ⟨f, hf⟩

/-- If `ℱ` is countably union-closed and `(ℱ, ⊆)` satisfies `WellFoundedLT`, then every
`a ∈ ⋃₀ ℱ` admits an optimal `b ∈ ⋃₀ ℱ` with `containingSubfamily ℱ a ⊆ containingSubfamily ℱ b`.
-/
theorem exists_isOptimal_superset_of_wellFoundedLT (hℱ : IsCountablyUnionClosed ℱ)
    [WellFoundedLT ℱ] {a : α} (ha : a ∈ ⋃₀ ℱ) :
    ∃ b ∈ ⋃₀ ℱ, IsOptimal ℱ b ∧ containingSubfamily ℱ a ⊆ containingSubfamily ℱ b := by
  have : WellFoundedGT (containingSubfamilies ℱ) :=
    wellFoundedGT_containingSubfamilies_of_wellFoundedLT hℱ
  obtain ⟨ℬ, hmax, hsub⟩ :=
    exists_maximal_superset_of_wellFoundedGT (containingSubfamily_mem_containingSubfamilies ha)
  obtain ⟨b, hb, rfl⟩ := mem_containingSubfamilies.mp hmax.prop
  exact ⟨b, hb, isOptimal_def.mpr ⟨hb, hmax⟩, hsub⟩

/-- Every nontrivial countably union-closed family of sets satisfying `WellFoundedLT` has an
optimal element. -/
theorem exists_isOptimal_of_wellFoundedLT (hℱ : IsCountablyUnionClosed ℱ)
    [WellFoundedLT ℱ] (hnt : IsNontrivialFamily ℱ) : ∃ b, IsOptimal ℱ b := by
  obtain ⟨a, ha⟩ := hnt.sUnion_nonempty
  obtain ⟨b, -, hb, -⟩ := exists_isOptimal_superset_of_wellFoundedLT hℱ ha
  exact ⟨b, hb⟩

end OptimalElementsDCC

section DCCNonCountableCounterexample

/-- Generator set `(Sum.inl '' {r : ℕ | p.1 ≤ r}) ∪ {Sum.inr p}` on `ℕ ⊕ (ℕ × Bool)` used to
construct a separating binary union-closed DCC family whose neighborhood poset fails ACC. -/
def dccNonCountableGen (p : ℕ × Bool) : Set (ℕ ⊕ (ℕ × Bool)) :=
  (Sum.inl '' {r : ℕ | p.1 ≤ r}) ∪ {Sum.inr p}

theorem dccNonCountableGen_def (p : ℕ × Bool) :
    dccNonCountableGen p = (Sum.inl '' {r : ℕ | p.1 ≤ r}) ∪ {Sum.inr p} := by
  rfl

@[simp, grind =]
theorem inl_mem_dccNonCountableGen {p : ℕ × Bool} {r : ℕ} :
    Sum.inl r ∈ dccNonCountableGen p ↔ p.1 ≤ r := by
  simp [dccNonCountableGen]

@[simp, grind =]
theorem inr_mem_dccNonCountableGen {p q : ℕ × Bool} :
    Sum.inr q ∈ dccNonCountableGen p ↔ q = p := by
  simp [dccNonCountableGen]

/-- The family of nonempty finite unions of sets `dccNonCountableGen p` on `ℕ ⊕ (ℕ × Bool)`. -/
def dccNonCountableFamily : Set (Set (ℕ ⊕ (ℕ × Bool))) :=
  {A | ∃ S : Finset (ℕ × Bool), S.Nonempty ∧ A = ⋃ p ∈ S, dccNonCountableGen p}

theorem dccNonCountableFamily_def :
    dccNonCountableFamily =
      {A | ∃ S : Finset (ℕ × Bool), S.Nonempty ∧ A = ⋃ p ∈ S, dccNonCountableGen p} := by
  rfl

@[simp, grind =]
theorem mem_dccNonCountableFamily {A : Set (ℕ ⊕ (ℕ × Bool))} :
    A ∈ dccNonCountableFamily ↔
      ∃ S : Finset (ℕ × Bool), S.Nonempty ∧ A = ⋃ p ∈ S, dccNonCountableGen p := by
  rfl

private lemma dccNonCountableGen_mem_dccNonCountableFamily (p : ℕ × Bool) :
    dccNonCountableGen p ∈ dccNonCountableFamily :=
  ⟨{p}, Finset.singleton_nonempty p, by simp⟩

private lemma inr_mem_biUnion_dccNonCountableGen {S : Finset (ℕ × Bool)} {q : ℕ × Bool} :
    Sum.inr q ∈ (⋃ p ∈ S, dccNonCountableGen p) ↔ q ∈ S := by
  simp

private lemma subset_iff_of_biUnion_dccNonCountableGen {S T : Finset (ℕ × Bool)} :
    (⋃ p ∈ S, dccNonCountableGen p) ⊆ (⋃ p ∈ T, dccNonCountableGen p) ↔ S ⊆ T := by
  refine ⟨fun h _ hq ↦ ?_, fun h ↦ biUnion_mono h fun _ _ ↦ Subset.rfl⟩
  exact inr_mem_biUnion_dccNonCountableGen.mp (h (inr_mem_biUnion_dccNonCountableGen.mpr hq))

@[simp]
theorem sUnion_dccNonCountableFamily : ⋃₀ dccNonCountableFamily = Set.univ := by
  ext z
  simp only [mem_sUnion, mem_univ, iff_true]
  cases z with
  | inl r =>
      exact ⟨dccNonCountableGen (0, false), dccNonCountableGen_mem_dccNonCountableFamily _,
        inl_mem_dccNonCountableGen.mpr (Nat.zero_le r)⟩
  | inr p =>
      exact ⟨dccNonCountableGen p, dccNonCountableGen_mem_dccNonCountableFamily p,
        inr_mem_dccNonCountableGen.mpr rfl⟩

/-- The family `dccNonCountableFamily` is nontrivial. -/
theorem isNontrivialFamily_dccNonCountableFamily : IsNontrivialFamily dccNonCountableFamily := by
  rw [isNontrivialFamily_iff, sUnion_dccNonCountableFamily]
  exact ⟨Sum.inl 0, mem_univ _⟩

private lemma inl_gen_mem_containingSubfamily (r : ℕ) (b : Bool) :
    dccNonCountableGen (r, b) ∈ containingSubfamily dccNonCountableFamily (Sum.inl r) :=
  mem_containingSubfamily.mpr
    ⟨dccNonCountableGen_mem_dccNonCountableFamily _, inl_mem_dccNonCountableGen.mpr le_rfl⟩

/-- The family `dccNonCountableFamily` is separating. -/
theorem isSeparatingFamily_dccNonCountableFamily : IsSeparatingFamily dccNonCountableFamily := by
  rw [isSeparatingFamily_iff]
  intro x _ y _ hxy
  cases x with
  | inl r =>
      cases y with
      | inl s =>
          have hmem_r := inl_gen_mem_containingSubfamily r false
          have hmem_s := inl_gen_mem_containingSubfamily s false
          rw [hxy] at hmem_r; rw [← hxy] at hmem_s
          have hrs := inl_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem_r).2
          have hsr := inl_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem_s).2
          exact congrArg Sum.inl (by lia)
      | inr q =>
          have hmem := inl_gen_mem_containingSubfamily r (!q.2)
          rw [hxy] at hmem
          have hbool := congrArg Prod.snd
            (inr_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem).2)
          cases hq2 : q.2 <;> simp [hq2] at hbool
  | inr p =>
      cases y with
      | inl s =>
          have hmem := inl_gen_mem_containingSubfamily s (!p.2)
          rw [← hxy] at hmem
          have hbool := congrArg Prod.snd
            (inr_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem).2)
          cases hp2 : p.2 <;> simp [hp2] at hbool
      | inr q =>
          have hmem :
              dccNonCountableGen p ∈ containingSubfamily dccNonCountableFamily (Sum.inr p) :=
            mem_containingSubfamily.mpr
              ⟨dccNonCountableGen_mem_dccNonCountableFamily p, inr_mem_dccNonCountableGen.mpr rfl⟩
          rw [hxy] at hmem
          exact congrArg Sum.inr
            (inr_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem).2).symm

/-- The family `dccNonCountableFamily` is binary union-closed. -/
theorem isUnionClosed_dccNonCountableFamily : IsUnionClosed dccNonCountableFamily := by
  rw [isUnionClosed_def]
  rintro _ ⟨S, hSne, rfl⟩ _ ⟨T, _, rfl⟩
  classical
  refine ⟨S ∪ T, hSne.mono Finset.subset_union_left, ?_⟩
  ext z; simp [or_and_right, exists_or]

/-- The family `(dccNonCountableFamily, ⊆)` satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_dccNonCountableFamily : WellFoundedLT dccNonCountableFamily := by
  classical
  let idx : dccNonCountableFamily → ℕ := fun A ↦ A.2.choose.card
  have hlt : ∀ {X Y : dccNonCountableFamily}, X < Y → idx X < idx Y := by
    intro X Y hXY
    have hX : X.1 = ⋃ p ∈ X.2.choose, dccNonCountableGen p := X.2.choose_spec.2
    have hY : Y.1 = ⋃ p ∈ Y.2.choose, dccNonCountableGen p := Y.2.choose_spec.2
    have hsub : X.2.choose ⊆ Y.2.choose :=
      subset_iff_of_biUnion_dccNonCountableGen.mp (by rw [← hX, ← hY]; exact hXY.le)
    exact Finset.card_lt_card
      (ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hXY.ne (Subtype.ext (by rw [hX, hY, heq]))⟩)
  exact Subrelation.wf hlt (InvImage.wf idx wellFounded_lt)

/-- The family `dccNonCountableFamily` is not countably union-closed. -/
theorem not_isCountablyUnionClosed_dccNonCountableFamily :
    ¬ IsCountablyUnionClosed dccNonCountableFamily := by
  intro hcnt
  have hmem : (⋃ n : ℕ, dccNonCountableGen (n, false)) ∈ dccNonCountableFamily :=
    hcnt.iUnion_nat_mem fun n ↦ dccNonCountableGen_mem_dccNonCountableFamily (n, false)
  obtain ⟨S, -, hS⟩ := mem_dccNonCountableFamily.mp hmem
  let N : ℕ := (S.image Prod.fst).sup id + 1
  have hin : Sum.inr (N, false) ∈ ⋃ n : ℕ, dccNonCountableGen (n, false) :=
    mem_iUnion.mpr ⟨N, inr_mem_dccNonCountableGen.mpr rfl⟩
  rw [hS, inr_mem_biUnion_dccNonCountableGen] at hin
  have hle : N ≤ (S.image Prod.fst).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hin)
  lia

private lemma containingSubfamily_inl_ssubset_succ (n : ℕ) :
    containingSubfamily dccNonCountableFamily (Sum.inl n) ⊂
      containingSubfamily dccNonCountableFamily (Sum.inl (n + 1)) := by
  refine ssubset_iff_subset_ne.mpr ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨hA_mem, hnA⟩ := mem_containingSubfamily.mp hA
    obtain ⟨S, -, hAS⟩ := mem_dccNonCountableFamily.mp hA_mem
    rw [hAS] at hnA
    simp only [mem_iUnion, inl_mem_dccNonCountableGen] at hnA
    obtain ⟨p, hpS, hpn⟩ := hnA
    refine mem_containingSubfamily.mpr ⟨hA_mem, ?_⟩
    rw [hAS]; exact mem_biUnion hpS (inl_mem_dccNonCountableGen.mpr (by lia))
  · have hmem := inl_gen_mem_containingSubfamily (n + 1) false
    rw [← heq] at hmem
    have habs : n + 1 ≤ n := inl_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem).2
    lia

/-- The neighborhood poset `(containingSubfamilies dccNonCountableFamily, ⊆)` fails
`WellFoundedGT`, even though `(dccNonCountableFamily, ⊆)` satisfies `WellFoundedLT`. -/
theorem not_wellFoundedGT_containingSubfamilies_dccNonCountableFamily :
    ¬ WellFoundedGT (containingSubfamilies dccNonCountableFamily) := by
  intro hwf
  have hinl : ∀ n : ℕ, Sum.inl n ∈ ⋃₀ dccNonCountableFamily := fun n ↦
    sUnion_dccNonCountableFamily ▸ mem_univ _
  let f : ℕ → containingSubfamilies dccNonCountableFamily := fun n ↦
    ⟨containingSubfamily dccNonCountableFamily (Sum.inl n),
      containingSubfamily_mem_containingSubfamilies (hinl n)⟩
  have hf :
      ∀ n, (fun a b : containingSubfamilies dccNonCountableFamily ↦ b < a) (f (n + 1)) (f n) :=
    fun n ↦ containingSubfamily_inl_ssubset_succ n
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- No element of `ℕ ⊕ (ℕ × Bool)` is optimal in `dccNonCountableFamily`. -/
theorem not_isOptimal_dccNonCountableFamily (z : ℕ ⊕ (ℕ × Bool)) :
    ¬ IsOptimal dccNonCountableFamily z := by
  intro hz
  cases z with
  | inl n =>
      have hssub := containingSubfamily_inl_ssubset_succ n
      have hmem : Sum.inl (n + 1) ∈ ⋃₀ dccNonCountableFamily :=
        sUnion_dccNonCountableFamily ▸ mem_univ _
      exact hssub.ne (hz.containingSubfamily_eq_of_subset hmem hssub.subset)
  | inr q =>
      have hsub :
          containingSubfamily dccNonCountableFamily (Sum.inr q) ⊆
            containingSubfamily dccNonCountableFamily (Sum.inl q.1) := by
        intro A hA
        obtain ⟨hA_mem, hqA⟩ := mem_containingSubfamily.mp hA
        obtain ⟨S, -, hAS⟩ := mem_dccNonCountableFamily.mp hA_mem
        rw [hAS] at hqA
        refine mem_containingSubfamily.mpr ⟨hA_mem, ?_⟩
        rw [hAS]
        exact mem_biUnion (inr_mem_biUnion_dccNonCountableGen.mp hqA)
          (inl_mem_dccNonCountableGen.mpr le_rfl)
      have hinl : Sum.inl q.1 ∈ ⋃₀ dccNonCountableFamily :=
        sUnion_dccNonCountableFamily ▸ mem_univ _
      have heq := hz.containingSubfamily_eq_of_subset hinl hsub
      have hmem := inl_gen_mem_containingSubfamily q.1 (!q.2)
      rw [← heq] at hmem
      have hbool := congrArg Prod.snd
        (inr_mem_dccNonCountableGen.mp (mem_containingSubfamily.mp hmem).2)
      cases hq2 : q.2 <;> simp [hq2] at hbool

/-- Refutation of the unnumbered preview lemma when countable union-closure is omitted: there
exists a nontrivial, separating, binary union-closed family `(ℱ, ⊆)` satisfying `WellFoundedLT`
whose neighborhood poset `(containingSubfamilies ℱ, ⊆)` fails `WellFoundedGT` and which admits no
optimal elements. -/
theorem not_optimal_existence_without_countablyUnionClosed :
    ∃ (α : Type) (ℱ : Set (Set α)),
      IsNontrivialFamily ℱ ∧ IsSeparatingFamily ℱ ∧ IsUnionClosed ℱ ∧ WellFoundedLT ℱ ∧
        ¬ WellFoundedGT (containingSubfamilies ℱ) ∧ ∀ x, ¬ IsOptimal ℱ x :=
  ⟨ℕ ⊕ (ℕ × Bool), dccNonCountableFamily, isNontrivialFamily_dccNonCountableFamily,
    isSeparatingFamily_dccNonCountableFamily, isUnionClosed_dccNonCountableFamily,
    wellFoundedLT_dccNonCountableFamily,
    not_wellFoundedGT_containingSubfamilies_dccNonCountableFamily,
    not_isOptimal_dccNonCountableFamily⟩

end DCCNonCountableCounterexample

section PowerSetNatAndFiniteDim

variable {α : Type u} {ℱ : Set (Set α)}

/-- The full power-set family `(Set.univ : Set (Set ℕ))` fails `WellFoundedLT`. -/
theorem not_wellFoundedLT_univ_nat : ¬ WellFoundedLT (Set.univ : Set (Set ℕ)) := by
  intro hwf
  let f : ℕ → (Set.univ : Set (Set ℕ)) := fun i ↦ ⟨{n : ℕ | i ≤ n}, mem_univ _⟩
  have hf : ∀ i, f (i + 1) < f i := by
    intro i
    change {n : ℕ | i + 1 ≤ n} ⊂ {n : ℕ | i ≤ n}
    refine ssubset_iff_subset_ne.mpr
      ⟨fun _ hn ↦ mem_ofPred.mpr (by rw [mem_ofPred] at hn; lia), fun heq ↦ by
        have hi : i ∈ ({n : ℕ | i ≤ n} : Set ℕ) := mem_ofPred.mpr le_rfl
        rw [← heq, mem_ofPred] at hi; lia⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp hwf).false ⟨f, hf⟩

/-- Every `m : ℕ` is optimal in the full power-set family `(Set.univ : Set (Set ℕ))`. -/
theorem isOptimal_univ_nat (m : ℕ) : IsOptimal (Set.univ : Set (Set ℕ)) m := by
  refine isOptimal_iff.mpr ⟨mem_sUnion.mpr ⟨{m}, mem_univ _, mem_singleton m⟩, fun m' _ hsub ↦ ?_⟩
  have hsing : ({m} : Set ℕ) ∈ containingSubfamily (Set.univ : Set (Set ℕ)) m :=
    mem_containingSubfamily.mpr ⟨mem_univ _, mem_singleton m⟩
  have hm' : m' = m := mem_singleton_iff.mp (mem_containingSubfamily.mp (hsub hsing)).2
  rw [hm']

/-- The neighborhood poset `(containingSubfamilies (Set.univ : Set (Set ℕ)), ⊆)` satisfies
`WellFoundedGT`, even though `(Set.univ : Set (Set ℕ))` fails `WellFoundedLT`. -/
theorem wellFoundedGT_containingSubfamilies_univ_nat :
    WellFoundedGT (containingSubfamilies (Set.univ : Set (Set ℕ))) := by
  refine WellFounded.intro fun 𝒜 ↦ ⟨𝒜, fun ℬ h𝒜ℬ ↦ False.elim ?_⟩
  change 𝒜.1 ⊂ ℬ.1 at h𝒜ℬ
  obtain ⟨m, -, hm⟩ := mem_containingSubfamilies.mp 𝒜.2
  obtain ⟨m', hm'_mem, hm'⟩ := mem_containingSubfamilies.mp ℬ.2
  have hsub :
      containingSubfamily (Set.univ : Set (Set ℕ)) m ⊆
        containingSubfamily (Set.univ : Set (Set ℕ)) m' := by
    rw [hm, hm']; exact h𝒜ℬ.subset
  have heq := (isOptimal_univ_nat m).containingSubfamily_eq_of_subset hm'_mem hsub
  rw [hm, hm'] at heq
  exact h𝒜ℬ.ne heq

/-- Any union-closed family `(ℱ, ⊆)` whose Krull dimension is not `⊤` is arbitrarily union-closed.
-/
theorem isArbitrarilyUnionClosed_of_krullDim_ne_top (hdim : Order.krullDim ℱ ≠ ⊤)
    (hℱ : IsUnionClosed ℱ) : IsArbitrarilyUnionClosed ℱ := by
  have : WellFoundedGT ℱ := wellFoundedGT_of_krullDim_ne_top hdim
  exact isUnionClosed_iff_isArbitrarilyUnionClosed_of_wellFoundedGT.mp hℱ

/-- Every nontrivial union-closed family `(ℱ, ⊆)` whose Krull dimension is not `⊤` has an optimal
element. -/
theorem exists_isOptimal_of_krullDim_ne_top (hdim : Order.krullDim ℱ ≠ ⊤)
    (hnt : IsNontrivialFamily ℱ) (hℱ : IsUnionClosed ℱ) : ∃ b, IsOptimal ℱ b := by
  have : WellFoundedLT ℱ := wellFoundedLT_of_krullDim_ne_top hdim
  exact exists_isOptimal_of_wellFoundedLT
    (isArbitrarilyUnionClosed_of_krullDim_ne_top hdim hℱ).isCountablyUnionClosed hnt

/-- Any finite-dimensional union-closed family `(ℱ, ⊆)` is arbitrarily union-closed. -/
theorem isArbitrarilyUnionClosed_of_finiteDimensionalOrder [FiniteDimensionalOrder ℱ]
    (hℱ : IsUnionClosed ℱ) : IsArbitrarilyUnionClosed ℱ :=
  isArbitrarilyUnionClosed_of_krullDim_ne_top Order.krullDim_ne_top_of_finiteDimensionalOrder hℱ

/-- Every finite-dimensional nontrivial union-closed family `(ℱ, ⊆)` has an optimal element. -/
theorem exists_isOptimal_of_finiteDimensionalOrder [FiniteDimensionalOrder ℱ]
    (hnt : IsNontrivialFamily ℱ) (hℱ : IsUnionClosed ℱ) : ∃ b, IsOptimal ℱ b :=
  exists_isOptimal_of_krullDim_ne_top Order.krullDim_ne_top_of_finiteDimensionalOrder hnt hℱ

end PowerSetNatAndFiniteDim

end Papers.arxiv_2412_18740
