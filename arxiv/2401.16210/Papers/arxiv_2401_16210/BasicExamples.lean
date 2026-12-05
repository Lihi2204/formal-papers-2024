module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Amarilli, Mikaël Monet, Dan Suciu, "The Non-Cancelling Intersections Conjecture",
arXiv:2401.16210, https://arxiv.org/abs/2401.16210. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_16210.DotAlgebra
public import Papers.arxiv_2401_16210.IntersectionLattice
public import Papers.arxiv_2401_16210.TightLattice

import Mathlib.Tactic.FinCases

/-!
# Running Toy Dot-Algebras and Intersection Lattices $L_1, L_2, L_3$

This module formalizes the basic examples from `conj.tex`, `preliminaries.tex`, and `tight.tex`
of `arXiv:2401.16210`:

- `expl:dot-algebra` (`conj.tex`, `fig:T0`, `fig:Tp0`):
  - $\mathcal{F}_1 = \{\{a, d\}, \{b, e\}, \{a, b, c\}\}$ with full characterization
    $\bullet(\mathcal{F}_1) = \mathcal{F}_1 \cup \{\emptyset, \{a, b, d, e\}\}$ and
    $\{a, b, c, d, e\} \notin \bullet(\mathcal{F}_1)$.
  - $\mathcal{F}_2 = \{\{a, c\}, \{b, c\}, \{c\}\}$ with
    $\bullet(\mathcal{F}_2) = 2^{\{a, b, c\}}$ and the two witnessing trees $T_0, T'_0$.
- Intersection lattices $L_1, L_2, L_3$ (`preliminaries.tex` `expl:intersection-lattices` and
  `expl:mobius-of-intersection-lattices`, `conj.tex` `expl:conj-expls`, `tight.tex`):
  - $L_1$: full, not tight, $\mu(S_3, \hat{1}) = 0$, and $\hat{1} \in \bullet(\mathrm{NCI}(L_1))$.
  - $L_2$: tight, explicit Möbius values (`figures/L2.tex`), and
    $\hat{1} \in \bullet(\mathrm{NCI}(L_2))$.
  - $L_3$: not full, explicit Möbius values (`figures/L3.tex`),
    $\emptyset \notin \mathrm{NCI}(L_3)$, and explicit failure of `prp:full-multiplicity` on
    `{0} ∪̇ {1} ∪̇ {2} ∪̇ {3}`.

## Source correspondence

- `conj.tex`:
  `Papers.arxiv_2401_16210.explDotAlgebra_F1_mem_and_notMem`,
  `Papers.arxiv_2401_16210.explDotAlgebra_F2_witnesses`.
- `preliminaries.tex` (`\label{expl:intersection-lattices}`, `fig:L1`–`fig:L3`), `conj.tex`,
  `tight.tex`:
  `Papers.arxiv_2401_16210.exampleL1_full_not_tight_and_witness`,
  `Papers.arxiv_2401_16210.exampleL2_tight_and_witness`,
  `Papers.arxiv_2401_16210.exampleL3_not_full_and_multiplicity_failure`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_16210

public section

/-! ### 1. Toy partial dot-algebras (`conj.tex`, `expl:dot-algebra`) -/

/-- **Example `expl:dot-algebra` ($\mathcal{F}_1$)** (`conj.tex`): for $\mathcal{F}_1 =
\{\{0,3\}, \{1,4\}, \{0,1,2\}\}$ on `Fin 5`, $\bullet(\mathcal{F}_1) = \mathcal{F}_1 \cup
\{\emptyset, \{0,1,3,4\}\}$; in particular $\{0,1,3,4\} \in \bullet(\mathcal{F}_1)$ while
`Set.univ` $\notin \bullet(\mathcal{F}_1)$. -/
theorem explDotAlgebra_F1_mem_and_notMem :
    let F₁ : Set (Set (Fin 5)) := {{0, 3}, {1, 4}, {0, 1, 2}}
    (∀ X : Set (Fin 5), MemDotAlgebra F₁ X ↔
        X = ∅ ∨ X = {0, 3} ∨ X = {1, 4} ∨ X = {0, 1, 2} ∨ X = {0, 1, 3, 4}) ∧
      MemDotAlgebra F₁ {0, 1, 3, 4} ∧ ¬ MemDotAlgebra F₁ Set.univ := by
  intro F₁
  have h1 : MemDotAlgebra F₁ {0, 1, 3, 4} := by
    have heq : ({0, 3} : Set (Fin 5)) ∪ {1, 4} = {0, 1, 3, 4} := by
      ext x; fin_cases x <;> decide
    have hd : Disjoint ({0, 3} : Set (Fin 5)) {1, 4} := by
      rw [Set.disjoint_left]; intro x h1 h2; fin_cases x <;> revert h1 h2 <;> decide
    rw [← heq]
    exact .disjUnion (.mem (Or.inl rfl)) (.mem (Or.inr (Or.inl rfl))) hd
  have hiff : ∀ X : Set (Fin 5), MemDotAlgebra F₁ X ↔
      X = ∅ ∨ X = {0, 3} ∨ X = {1, 4} ∨ X = {0, 1, 2} ∨ X = {0, 1, 3, 4} := by
    intro X
    constructor
    · intro hX
      induction hX with
      | empty => exact Or.inl rfl
      | mem h =>
          simp only [F₁, Set.mem_insert_iff, Set.mem_singleton_iff] at h
          rcases h with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | @disjUnion X₁ X₂ _ _ hdisj ih₁ ih₂ =>
          rcases ih₁ with rfl | rfl | rfl | rfl | rfl <;>
          rcases ih₂ with rfl | rfl | rfl | rfl | rfl
          all_goals
            try (simp only [Set.empty_union, Set.union_empty]; tauto)
          all_goals
            try (exfalso; refine Set.disjoint_left.1 hdisj (?_ : (0 : Fin 5) ∈ _) ?_ <;>
              (simp; done))
          all_goals
            try (exfalso; refine Set.disjoint_left.1 hdisj (?_ : (1 : Fin 5) ∈ _) ?_ <;>
              (simp; done))
          · right; right; right; right; ext x; fin_cases x <;> decide
          · right; right; right; right; ext x; fin_cases x <;> decide
      | @sdiff X₁ X₂ _ _ hsub ih₁ ih₂ =>
          rcases ih₁ with rfl | rfl | rfl | rfl | rfl <;>
          rcases ih₂ with rfl | rfl | rfl | rfl | rfl
          all_goals
            first
            | (simp only [Set.sdiff_empty, Set.empty_sdiff, Set.sdiff_self]; tauto)
            | (exfalso; have : _ := hsub; simp_all [Set.subset_def]; done)
            | (right; left; ext x; fin_cases x <;> decide)
            | (right; right; left; ext x; fin_cases x <;> decide)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact .empty
      · exact .mem (Or.inl rfl)
      · exact .mem (Or.inr (Or.inl rfl))
      · exact .mem (Or.inr (Or.inr rfl))
      · exact h1
  have h2 : ¬ MemDotAlgebra F₁ Set.univ := by
    intro hU
    rcases (hiff Set.univ).1 hU with h | h | h | h | h
    · have : (0 : Fin 5) ∈ (∅ : Set (Fin 5)) := h ▸ trivial; exact this
    · have : (2 : Fin 5) ∈ ({0, 3} : Set (Fin 5)) := h ▸ trivial; revert this; decide
    · have : (2 : Fin 5) ∈ ({1, 4} : Set (Fin 5)) := h ▸ trivial; revert this; decide
    · have : (3 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := h ▸ trivial; revert this; decide
    · have : (2 : Fin 5) ∈ ({0, 1, 3, 4} : Set (Fin 5)) := h ▸ trivial; revert this; decide
  exact ⟨hiff, h1, h2⟩

/-- **Example `expl:dot-algebra` ($\mathcal{F}_2$ and trees $T_0, T_0'$)** (`conj.tex`,
`fig:T0`, `fig:Tp0`): for $\mathcal{F}_2 = \{\{0,2\}, \{1,2\}, \{2\}\}$ on `Fin 3`,
$\bullet(\mathcal{F}_2) = 2^{\{0,1,2\}}$ and both $T_0 = (\{0,2\} \minusdot \{2\}) \cupdot \{1,2\}$
and $T_0' = (\{0,2\} \minusdot \{2\}) \cupdot (\{1,2\} \minusdot \{2\}) \cupdot \{2\}$ are valid
witnessing trees evaluating to `Set.univ`. -/
theorem explDotAlgebra_F2_witnesses :
    let F₂ : Set (Set (Fin 3)) := {{0, 2}, {1, 2}, {2}}
    let T₀ : DotTree (Fin 3) :=
      .disjUnion [.sdiff (.leaf {0, 2}) (.leaf {2}), .leaf {1, 2}]
    let T₀' : DotTree (Fin 3) :=
      .disjUnion [.sdiff (.leaf {0, 2}) (.leaf {2}),
        .sdiff (.leaf {1, 2}) (.leaf {2}), .leaf {2}]
    (∀ S : Set (Fin 3), MemDotAlgebra F₂ S) ∧
      T₀.IsValid F₂ ∧ T₀.eval = Set.univ ∧
      T₀'.IsValid F₂ ∧ T₀'.eval = Set.univ := by
  intro F₂ T₀ T₀'
  have hT₀ : T₀.IsValid F₂ ∧ T₀.eval = Set.univ := by
    refine ⟨?_, ?_⟩
    · simp only [T₀, DotTree.isValid_disjUnion, DotTree.isValid_sdiff, DotTree.isValid_leaf,
        DotTree.eval_sdiff, DotTree.eval_leaf, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, List.pairwise_cons,
        List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
      refine ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr rfl), fun x hx ↦ by simp_all⟩,
        Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      fin_cases x <;> simp_all
    · ext x
      simp only [T₀, DotTree.eval_disjUnion, List.map_cons, List.map_nil, DotTree.eval_sdiff,
        DotTree.eval_leaf, List.foldr_cons, List.foldr_nil, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_univ, iff_true]
      fin_cases x <;> simp
  have hT₀' : T₀'.IsValid F₂ ∧ T₀'.eval = Set.univ := by
    refine ⟨?_, ?_⟩
    · simp only [T₀', DotTree.isValid_disjUnion, DotTree.isValid_sdiff, DotTree.isValid_leaf,
        DotTree.eval_sdiff, DotTree.eval_leaf, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, List.pairwise_cons,
        List.Pairwise.nil, IsEmpty.forall_iff, forall_const, and_true]
      refine ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr rfl), fun x hx ↦ by simp_all⟩,
        ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), fun x hx ↦ by simp_all⟩,
        Or.inr (Or.inr rfl)⟩, ?_, ?_⟩
      · refine ⟨?_, ?_⟩ <;>
          (rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all)
      · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
    · ext x
      simp only [T₀', DotTree.eval_disjUnion, List.map_cons, List.map_nil, DotTree.eval_sdiff,
        DotTree.eval_leaf, List.foldr_cons, List.foldr_nil, Set.union_empty, Set.mem_union,
        Set.mem_sdiff, Set.mem_univ, iff_true]
      fin_cases x <;> simp
  have hall : ∀ S : Set (Fin 3), MemDotAlgebra F₂ S := by
    have h0 : MemDotAlgebra F₂ ({0} : Set (Fin 3)) := by
      have heq : ({0, 2} : Set (Fin 3)) \ {2} = {0} := by ext x; fin_cases x <;> decide
      rw [← heq]
      exact .sdiff (.mem (Or.inl rfl)) (.mem (Or.inr (Or.inr rfl))) (fun x hx ↦ by simp_all)
    have h1 : MemDotAlgebra F₂ ({1} : Set (Fin 3)) := by
      have heq : ({1, 2} : Set (Fin 3)) \ {2} = {1} := by ext x; fin_cases x <;> decide
      rw [← heq]
      exact .sdiff (.mem (Or.inr (Or.inl rfl))) (.mem (Or.inr (Or.inr rfl)))
        (fun x hx ↦ by simp_all)
    have h2 : MemDotAlgebra F₂ ({2} : Set (Fin 3)) := .mem (Or.inr (Or.inr rfl))
    have hsing : ∀ i : Fin 3, MemDotAlgebra F₂ ({i} : Set (Fin 3)) := fun i ↦ by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    intro S
    classical
    have hfin : ∃ s : Finset (Fin 3), (s : Set (Fin 3)) = S :=
      ⟨Finset.univ.filter (· ∈ S), by ext x; simp⟩
    obtain ⟨s, rfl⟩ := hfin
    induction s using Finset.induction with
    | empty =>
        rw [Finset.coe_empty]
        exact .empty
    | @insert a t hat ih =>
        rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
        exact .disjUnion ih (hsing a) (Set.disjoint_singleton_right.2 (by simpa))
  exact ⟨hall, hT₀.1, hT₀.2, hT₀'.1, hT₀'.2⟩

/-! ### 2. Intersection lattices $L_1$, $L_2$, and $L_3$ -/

/-- **Example $L_1$** (`preliminaries.tex` `expl:intersection-lattices`, `fig:L1`, `conj.tex`
`expl:conj-expls`, `tight.tex`): for $S_1 = \{n \in \mathbb{N} \mid 2 \mid n\}$,
$S_2 = \{n \in \mathbb{N} \mid 3 \mid n\}$, $S_3 = \{n \in \mathbb{N} \mid 12 \mid n\}$,
the family $\mathcal{F} = \{S_1, S_2, S_3\}$ is non-trivial, full, and not tight (since
$2, 4 \in \mathrm{minFiber}(S_1)$); the Möbius values match Figure `fig:L1`, $S_3$ cancels
($\mu(S_3, \hat{1}) = 0$), and $\hat{1} = (S_1 \minusdot S_6) \cupdot S_2 \in
\bullet(\mathrm{NCI}(L_1))$. -/
theorem exampleL1_full_not_tight_and_witness :
    let S1 : Set ℕ := {n : ℕ | 2 ∣ n}
    let S2 : Set ℕ := {n : ℕ | 3 ∣ n}
    let S3 : Set ℕ := {n : ℕ | 12 ∣ n}
    let S6 : Set ℕ := {n : ℕ | 6 ∣ n}
    let F : Finset (Set ℕ) := {S1, S2, S3}
    IsNonTrivialFamily F ∧ IsFull F ∧ ¬ IsTight F ∧
      (∀ (h1 : S1 ∈ intersectionLatticeCarrier F) (h2 : S2 ∈ intersectionLatticeCarrier F)
        (h6 : S6 ∈ intersectionLatticeCarrier F) (h3 : S3 ∈ intersectionLatticeCarrier F),
        posetMu (⟨S1, h1⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S2, h2⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S6, h6⟩ : IntersectionLattice F) ⊤ = 1 ∧
        posetMu (⟨S3, h3⟩ : IntersectionLattice F) ⊤ = 0) ∧
      S3 ∈ intersectionLatticeCarrier F ∧ S3 ∉ nci F ∧
      MemDotAlgebra (nci F : Set (Set ℕ)) (⋃₀ (F : Set (Set ℕ))) := by
  classical
  intro S1 S2 S3 S6 F
  have hS1 : S1 ∈ F := by simp [F]
  have hS2 : S2 ∈ F := by simp [F]
  have hS3 : S3 ∈ F := by simp [F]
  have hUeq : ⋃₀ (F : Set (Set ℕ)) = {n : ℕ | 2 ∣ n ∨ 3 ∣ n} := by
    ext n
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_sUnion, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, S1, S2, S3, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (dvd_trans ⟨6, rfl⟩ h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨S1, hS1⟩, fun X hX heq ↦ ?_⟩
    rw [hUeq] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · have h3 : (3 : ℕ) ∈ S1 := heq ▸ (Or.inr dvd_rfl : (3 : ℕ) ∈ {n : ℕ | 2 ∣ n ∨ 3 ∣ n})
      revert h3; decide
    · have h2 : (2 : ℕ) ∈ S2 := heq ▸ (Or.inl dvd_rfl : (2 : ℕ) ∈ {n : ℕ | 2 ∣ n ∨ 3 ∣ n})
      revert h2; decide
    · have h2 : (2 : ℕ) ∈ S3 := heq ▸ (Or.inl dvd_rfl : (2 : ℕ) ∈ {n : ℕ | 2 ∣ n ∨ 3 ∣ n})
      revert h2; decide
  have h1c : S1 ∈ intersectionLatticeCarrier F := mem_intersectionLatticeCarrier_of_mem hS1
  have h2c : S2 ∈ intersectionLatticeCarrier F := mem_intersectionLatticeCarrier_of_mem hS2
  have h3c : S3 ∈ intersectionLatticeCarrier F := mem_intersectionLatticeCarrier_of_mem hS3
  have h6eq : S1 ∩ S2 = S6 := by
    ext n
    simp only [Set.mem_inter_iff, S1, S2, S6, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h2, h3⟩; omega
    · intro h6; exact ⟨dvd_trans ⟨3, rfl⟩ h6, dvd_trans ⟨2, rfl⟩ h6⟩
  have h6c : S6 ∈ intersectionLatticeCarrier F := by
    rw [← h6eq]
    exact inter_mem_intersectionLatticeCarrier h1c h2c
  have hmem_L : ∀ U ∈ intersectionLatticeCarrier F,
      U = ⋃₀ (F : Set (Set ℕ)) ∨ U = S1 ∨ U = S2 ∨ U = S6 ∨ U = S3 := by
    intro U hU
    obtain ⟨T, hTF, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
    by_cases h1 : S1 ∈ T <;> by_cases h2 : S2 ∈ T <;> by_cases h3 : S3 ∈ T
    · have hTe : T = {S1, S2, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩]
      ext n
      simp only [Set.mem_sInter, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, S1, S2, S3, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, h12⟩ ↦ h12,
        fun h12 ↦ ⟨dvd_trans ⟨6, rfl⟩ h12, dvd_trans ⟨4, rfl⟩ h12, h12⟩⟩
    · have hTe : T = {S1, S2} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; left
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩, Finset.coe_pair, Set.sInter_pair, h6eq]
    · have hTe : T = {S1, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩]
      ext n
      simp only [Set.mem_sInter, Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, S1, S3, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h12 ↦ ⟨dvd_trans ⟨6, rfl⟩ h12, h12⟩⟩
    · have hTe : T = {S1} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h1
      right; left
      rw [hTe, familyInter_singleton]
    · have hTe : T = {S2, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S2, by simp⟩]
      ext n
      simp only [Set.mem_sInter, Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff,
        forall_eq_or_imp, forall_eq, S2, S3, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h12 ↦ ⟨dvd_trans ⟨4, rfl⟩ h12, h12⟩⟩
    · have hTe : T = {S2} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h2
      right; right; left
      rw [hTe, familyInter_singleton]
    · have hTe : T = {S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h3
      right; right; right; right
      rw [hTe, familyInter_singleton]
    · have hTe : T = ∅ := by
        ext X
        simp only [Finset.notMem_empty, iff_false]
        intro hX
        rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> contradiction
      left
      rw [hTe, familyInter_empty]
  have hmin_2 : minContaining F 2 = ⟨S1, h1c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Or.inl dvd_rfl) ⟨S1, h1c⟩).2 dvd_rfl
    · have hx : (2 : ℕ) ∈ ⋃₀ (F : Set (Set ℕ)) := hUeq ▸ Or.inl dvd_rfl
      have hmem := mem_minContaining hx
      rcases hmem_L _ (minContaining F 2).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt hx (Subtype.ext h)
      · exact h.symm.le
      · rw [h] at hmem; exfalso; have : 3 ∣ (2 : ℕ) := hmem; omega
      · rw [h] at hmem; exfalso; have : 6 ∣ (2 : ℕ) := hmem; omega
      · rw [h] at hmem; exfalso; have : 12 ∣ (2 : ℕ) := hmem; omega
  have hmin_4 : minContaining F 4 = ⟨S1, h1c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Or.inl ⟨2, rfl⟩) ⟨S1, h1c⟩).2 ⟨2, rfl⟩
    · have hx : (4 : ℕ) ∈ ⋃₀ (F : Set (Set ℕ)) := hUeq ▸ Or.inl ⟨2, rfl⟩
      have hmem := mem_minContaining hx
      rcases hmem_L _ (minContaining F 4).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt hx (Subtype.ext h)
      · exact h.symm.le
      · rw [h] at hmem; exfalso; have : 3 ∣ (4 : ℕ) := hmem; omega
      · rw [h] at hmem; exfalso; have : 6 ∣ (4 : ℕ) := hmem; omega
      · rw [h] at hmem; exfalso; have : 12 ∣ (4 : ℕ) := hmem; omega
  have hmin_3 : minContaining F 3 = ⟨S2, h2c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Or.inr dvd_rfl) ⟨S2, h2c⟩).2 dvd_rfl
    · have hx : (3 : ℕ) ∈ ⋃₀ (F : Set (Set ℕ)) := hUeq ▸ Or.inr dvd_rfl
      have hmem := mem_minContaining hx
      rcases hmem_L _ (minContaining F 3).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt hx (Subtype.ext h)
      · rw [h] at hmem; exfalso; have : 2 ∣ (3 : ℕ) := hmem; omega
      · exact h.symm.le
      · rw [h] at hmem; exfalso; have : 6 ∣ (3 : ℕ) := hmem; omega
      · rw [h] at hmem; exfalso; have : 12 ∣ (3 : ℕ) := hmem; omega
  have hmin_6 : minContaining F 6 = ⟨S6, h6c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Or.inl ⟨3, rfl⟩) ⟨S6, h6c⟩).2 dvd_rfl
    · have hx : (6 : ℕ) ∈ ⋃₀ (F : Set (Set ℕ)) := hUeq ▸ Or.inl ⟨3, rfl⟩
      have hle6 : minContaining F 6 ≤ ⟨S6, h6c⟩ :=
        (minContaining_le_iff hx ⟨S6, h6c⟩).2 dvd_rfl
      have hmem := mem_minContaining hx
      rcases hmem_L _ (minContaining F 6).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt hx (Subtype.ext h)
      · have h2S1 : (2 : ℕ) ∈ S1 := dvd_rfl
        have h2in : (2 : ℕ) ∈ (minContaining F 6).1 := h ▸ h2S1
        have h2S6 : (2 : ℕ) ∈ S6 := hle6 h2in
        have : 6 ∣ (2 : ℕ) := h2S6; omega
      · have h3S2 : (3 : ℕ) ∈ S2 := dvd_rfl
        have h3in : (3 : ℕ) ∈ (minContaining F 6).1 := h ▸ h3S2
        have h3S6 : (3 : ℕ) ∈ S6 := hle6 h3in
        have : 6 ∣ (3 : ℕ) := h3S6; omega
      · exact h.symm.le
      · rw [h] at hmem; exfalso; have : 12 ∣ (6 : ℕ) := hmem; omega
  have hmin_12 : minContaining F 12 = ⟨S3, h3c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Or.inl ⟨6, rfl⟩) ⟨S3, h3c⟩).2 dvd_rfl
    · have hx : (12 : ℕ) ∈ ⋃₀ (F : Set (Set ℕ)) := hUeq ▸ Or.inl ⟨6, rfl⟩
      have hle3 : minContaining F 12 ≤ ⟨S3, h3c⟩ :=
        (minContaining_le_iff hx ⟨S3, h3c⟩).2 dvd_rfl
      rcases hmem_L _ (minContaining F 12).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt hx (Subtype.ext h)
      · have h2 : 12 ∣ (2 : ℕ) := hle3 (h ▸ (dvd_rfl : (2 : ℕ) ∈ S1)); omega
      · have h3 : 12 ∣ (3 : ℕ) := hle3 (h ▸ (dvd_rfl : (3 : ℕ) ∈ S2)); omega
      · have h6 : 12 ∣ (6 : ℕ) := hle3 (h ▸ (dvd_rfl : (6 : ℕ) ∈ S6)); omega
      · exact h.symm.le
  have hfull : IsFull F := by
    rw [isFull_def]
    intro U hUne
    rcases hmem_L U.1 U.2 with h | h | h | h | h
    · exfalso; exact hUne (Subtype.ext h)
    · have hUeq1 : U = ⟨S1, h1c⟩ := Subtype.ext h
      exact ⟨2, hUeq1 ▸ mem_minFiber.2 ⟨hUeq ▸ Or.inl dvd_rfl, hmin_2⟩⟩
    · have hUeq2 : U = ⟨S2, h2c⟩ := Subtype.ext h
      exact ⟨3, hUeq2 ▸ mem_minFiber.2 ⟨hUeq ▸ Or.inr dvd_rfl, hmin_3⟩⟩
    · have hUeq6 : U = ⟨S6, h6c⟩ := Subtype.ext h
      exact ⟨6, hUeq6 ▸ mem_minFiber.2 ⟨hUeq ▸ Or.inl ⟨3, rfl⟩, hmin_6⟩⟩
    · have hUeq3 : U = ⟨S3, h3c⟩ := Subtype.ext h
      exact ⟨12, hUeq3 ▸ mem_minFiber.2 ⟨hUeq ▸ Or.inl ⟨6, rfl⟩, hmin_12⟩⟩
  have hnotTight : ¬ IsTight F := by
    rw [isTight_def]
    intro hT
    have h1ne : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⊤ := by
      intro heq
      have hv : S1 = ⋃₀ (F : Set (Set ℕ)) :=
        by simpa [IntersectionLattice.top_val] using congrArg Subtype.val heq
      have h3 : (3 : ℕ) ∈ S1 := hv ▸ (hUeq ▸ (Or.inr dvd_rfl : (3 : ℕ) ∈ {n : ℕ | 2 ∣ n ∨ 3 ∣ n}))
      have : 2 ∣ (3 : ℕ) := h3; omega
    obtain ⟨x, _, huniq⟩ := hT ⟨S1, h1c⟩ h1ne
    have h2 : (2 : ℕ) ∈ minFiber F ⟨S1, h1c⟩ :=
      mem_minFiber.2 ⟨hUeq ▸ Or.inl dvd_rfl, hmin_2⟩
    have h4 : (4 : ℕ) ∈ minFiber F ⟨S1, h1c⟩ :=
      mem_minFiber.2 ⟨hUeq ▸ Or.inl ⟨2, rfl⟩, hmin_4⟩
    have h24 : (2 : ℕ) = 4 := (huniq 2 h2).trans (huniq 4 h4).symm
    omega
  have hne1 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S1 = ⋃₀ (F : Set (Set ℕ)) :=
      by simpa [IntersectionLattice.top_val] using congrArg Subtype.val h
    have h3 : (3 : ℕ) ∈ S1 := by rw [hv, hUeq]; exact Or.inr dvd_rfl
    exact absurd h3 (by decide)
  have hne2 : (⟨S2, h2c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S2 = ⋃₀ (F : Set (Set ℕ)) :=
      by simpa [IntersectionLattice.top_val] using congrArg Subtype.val h
    have h2 : (2 : ℕ) ∈ S2 := by rw [hv, hUeq]; exact Or.inl dvd_rfl
    exact absurd h2 (by decide)
  have hne6 : (⟨S6, h6c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S6 = ⋃₀ (F : Set (Set ℕ)) :=
      by simpa [IntersectionLattice.top_val] using congrArg Subtype.val h
    have h2 : (2 : ℕ) ∈ S6 := by rw [hv, hUeq]; exact Or.inl dvd_rfl
    exact absurd h2 (by decide)
  have hne3 : (⟨S3, h3c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S3 = ⋃₀ (F : Set (Set ℕ)) :=
      by simpa [IntersectionLattice.top_val] using congrArg Subtype.val h
    have h2 : (2 : ℕ) ∈ S3 := by rw [hv, hUeq]; exact Or.inl dvd_rfl
    exact absurd h2 (by decide)
  have h12 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⟨S2, h2c⟩ := fun h ↦ by
    have hv : S1 = S2 := congrArg Subtype.val h
    have h2 : (2 : ℕ) ∈ S2 := by rw [← hv]; exact (dvd_rfl : (2 : ℕ) ∈ S1)
    exact absurd h2 (by decide)
  have h61 : (⟨S6, h6c⟩ : IntersectionLattice F) < ⟨S1, h1c⟩ :=
    lt_of_le_of_ne (fun n hn ↦ dvd_trans ⟨3, rfl⟩ hn) fun h ↦ by
      have hv : S6 = S1 := congrArg Subtype.val h
      have h2 : (2 : ℕ) ∈ S6 := by rw [hv]; exact (dvd_rfl : (2 : ℕ) ∈ S1)
      exact absurd h2 (by decide)
  have h62 : (⟨S6, h6c⟩ : IntersectionLattice F) < ⟨S2, h2c⟩ :=
    lt_of_le_of_ne (fun n hn ↦ dvd_trans ⟨2, rfl⟩ hn) fun h ↦ by
      have hv : S6 = S2 := congrArg Subtype.val h
      have h3 : (3 : ℕ) ∈ S6 := by rw [hv]; exact (dvd_rfl : (3 : ℕ) ∈ S2)
      exact absurd h3 (by decide)
  have h36 : (⟨S3, h3c⟩ : IntersectionLattice F) < ⟨S6, h6c⟩ :=
    lt_of_le_of_ne (fun n hn ↦ dvd_trans ⟨2, rfl⟩ hn) fun h ↦ by
      have hv : S3 = S6 := congrArg Subtype.val h
      have h6 : (6 : ℕ) ∈ S3 := by rw [hv]; exact (dvd_rfl : (6 : ℕ) ∈ S6)
      exact absurd h6 (by decide)
  have hmu1 : posetMu (⟨S1, h1c⟩ : IntersectionLattice F) ⊤ = -1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne1]
    have hIoc : Finset.Ioc (⟨S1, h1c⟩ : IntersectionLattice F) ⊤ = {⊤} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Subtype.ext h
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : ℕ) ∈ S2 := hle (dvd_rfl : (2 : ℕ) ∈ S1)
          revert h2; decide
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : ℕ) ∈ S6 := hle (dvd_rfl : (2 : ℕ) ∈ S1)
          revert h2; decide
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : ℕ) ∈ S3 := hle (dvd_rfl : (2 : ℕ) ∈ S1)
          revert h2; decide
      · rintro rfl
        exact lt_of_le_of_ne le_top hne1
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmu2 : posetMu (⟨S2, h2c⟩ : IntersectionLattice F) ⊤ = -1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne2]
    have hIoc : Finset.Ioc (⟨S2, h2c⟩ : IntersectionLattice F) ⊤ = {⊤} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Subtype.ext h
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h3 : (3 : ℕ) ∈ S1 := hle (dvd_rfl : (3 : ℕ) ∈ S2)
          revert h3; decide
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h3 : (3 : ℕ) ∈ S6 := hle (dvd_rfl : (3 : ℕ) ∈ S2)
          revert h3; decide
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h3 : (3 : ℕ) ∈ S3 := hle (dvd_rfl : (3 : ℕ) ∈ S2)
          revert h3; decide
      · rintro rfl
        exact lt_of_le_of_ne le_top hne2
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmu6 : posetMu (⟨S6, h6c⟩ : IntersectionLattice F) ⊤ = 1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne6]
    have hIoc : Finset.Ioc (⟨S6, h6c⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨S1, h1c⟩, ⟨S2, h2c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S6 ⊆ U.1 := hlt.le; rw [h] at hle
          have h6 : (6 : ℕ) ∈ S3 := hle (dvd_rfl : (6 : ℕ) ∈ S6)
          revert h6; decide
      · rintro (rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top hne6
        · exact h61
        · exact h62
    rw [hIoc, Finset.sum_insert (by simp [hne1.symm, hne2.symm]), Finset.sum_pair h12,
      posetMu_self, hmu1, hmu2]
    norm_num
  have hmu3 : posetMu (⟨S3, h3c⟩ : IntersectionLattice F) ⊤ = 0 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne3]
    have hIoc : Finset.Ioc (⟨S3, h3c⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨S1, h1c⟩, ⟨S2, h2c⟩, ⟨S6, h6c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
        · exfalso; exact hlt.ne' (Subtype.ext h)
      · rintro (rfl | rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top hne3
        · exact h36.trans h61
        · exact h36.trans h62
        · exact h36
    have h16 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⟨S6, h6c⟩ := h61.ne'
    have h26 : (⟨S2, h2c⟩ : IntersectionLattice F) ≠ ⟨S6, h6c⟩ := h62.ne'
    rw [hIoc, Finset.sum_insert (by simp [hne1.symm, hne2.symm, hne6.symm]),
      Finset.sum_insert (by simp [h12, h16]), Finset.sum_pair h26,
      posetMu_self, hmu1, hmu2, hmu6]
    norm_num
  have hmu_all : ∀ (h1 : S1 ∈ intersectionLatticeCarrier F)
      (h2 : S2 ∈ intersectionLatticeCarrier F) (h6 : S6 ∈ intersectionLatticeCarrier F)
      (h3 : S3 ∈ intersectionLatticeCarrier F),
      posetMu (⟨S1, h1⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨S2, h2⟩ : IntersectionLattice F) ⊤ = -1 ∧
      posetMu (⟨S6, h6⟩ : IntersectionLattice F) ⊤ = 1 ∧
      posetMu (⟨S3, h3⟩ : IntersectionLattice F) ⊤ = 0 := by
    intro h1 h2 h6 h3
    exact ⟨hmu1, hmu2, hmu6, hmu3⟩
  have h3not : S3 ∉ nci F := by
    intro hmem
    obtain ⟨hcar, _, hne⟩ := mem_nci_iff.1 hmem
    exact hne hmu3
  have h1n : S1 ∈ nci F := mem_nci_iff.2 ⟨h1c, fun h ↦ hne1 (Subtype.ext h), by rw [hmu1]; decide⟩
  have h2n : S2 ∈ nci F := mem_nci_iff.2 ⟨h2c, fun h ↦ hne2 (Subtype.ext h), by rw [hmu2]; decide⟩
  have h6n : S6 ∈ nci F := mem_nci_iff.2 ⟨h6c, fun h ↦ hne6 (Subtype.ext h), by rw [hmu6]; decide⟩
  have hmemU : MemDotAlgebra (nci F : Set (Set ℕ)) (⋃₀ (F : Set (Set ℕ))) := by
    have heq : (S1 \ S6) ∪ S2 = ⋃₀ (F : Set (Set ℕ)) := by
      rw [hUeq]
      ext n
      simp only [Set.mem_union, Set.mem_sdiff, S1, S6, S2, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h2, _⟩ | h3)
        · exact Or.inl h2
        · exact Or.inr h3
      · rintro (h2 | h3)
        · by_cases h6 : 6 ∣ n
          · exact Or.inr (dvd_trans ⟨2, rfl⟩ h6)
          · exact Or.inl ⟨h2, h6⟩
        · exact Or.inr h3
    have hsub61 : S6 ⊆ S1 := fun n hn ↦ dvd_trans ⟨3, rfl⟩ hn
    have hdisj : Disjoint (S1 \ S6) S2 := by
      rw [Set.disjoint_left]
      intro n hn1 hn2
      apply hn1.2
      have h2 : 2 ∣ n := hn1.1
      have h3 : 3 ∣ n := hn2
      change 6 ∣ n
      omega
    rw [← heq]
    exact .disjUnion (.sdiff (.mem h1n) (.mem h6n) hsub61) (.mem h2n) hdisj
  exact ⟨hFnt, hfull, hnotTight, hmu_all, h3c, h3not, hmemU⟩

/-- **Example $L_2$** (`preliminaries.tex` `expl:intersection-lattices`, `fig:L2`, `conj.tex`
`expl:conj-expls`, `tight.tex`): for $\mathcal{F} = \{\{0,3\}, \{1,3\}, \{2,3\}\}$ on `Fin 4`,
the intersection lattice $L_2$ is non-trivial, tight, and non-distributive, its Möbius values
match `fig:L2`, and $\hat{1} = (\{0,3\} \minusdot \{3\}) \cupdot (\{1,3\} \minusdot \{3\}) \cupdot
\{2,3\} \in \bullet(\mathrm{NCI}(L_2))$. -/
theorem exampleL2_tight_and_witness :
    let S1 : Set (Fin 4) := {0, 3}
    let S2 : Set (Fin 4) := {1, 3}
    let S3 : Set (Fin 4) := {2, 3}
    let Sd : Set (Fin 4) := {3}
    let F : Finset (Set (Fin 4)) := {S1, S2, S3}
    IsNonTrivialFamily F ∧ IsTight F ∧
      (∃ a b c : IntersectionLattice F, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c)) ∧
      (∀ (h1 : S1 ∈ intersectionLatticeCarrier F) (h2 : S2 ∈ intersectionLatticeCarrier F)
        (h3 : S3 ∈ intersectionLatticeCarrier F) (hd : Sd ∈ intersectionLatticeCarrier F),
        posetMu (⟨S1, h1⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S2, h2⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨S3, h3⟩ : IntersectionLattice F) ⊤ = -1 ∧
        posetMu (⟨Sd, hd⟩ : IntersectionLattice F) ⊤ = 2) ∧
      MemDotAlgebra (nci F : Set (Set (Fin 4))) (⋃₀ (F : Set (Set (Fin 4)))) := by
  classical
  intro S1 S2 S3 Sd F
  have hUeq : ⋃₀ (F : Set (Set (Fin 4))) = Set.univ := by
    ext x
    fin_cases x <;> simp [F, S1, S2, S3]
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨S1, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hUeq] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · have : (1 : Fin 4) ∈ S1 := heq ▸ trivial; revert this; decide
    · have : (0 : Fin 4) ∈ S2 := heq ▸ trivial; revert this; decide
    · have : (0 : Fin 4) ∈ S3 := heq ▸ trivial; revert this; decide
  have h1c : S1 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h2c : S2 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h3c : S3 ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have hdc : Sd ∈ intersectionLatticeCarrier F := by
    have heq : S1 ∩ S2 = Sd := by ext x; fin_cases x <;> decide
    rw [← heq]
    exact inter_mem_intersectionLatticeCarrier h1c h2c
  have hmem_L : ∀ U ∈ intersectionLatticeCarrier F,
      U = ⋃₀ (F : Set (Set (Fin 4))) ∨ U = S1 ∨ U = S2 ∨ U = S3 ∨ U = Sd := by
    intro U hU
    obtain ⟨T, hTF, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
    by_cases h1 : S1 ∈ T <;> by_cases h2 : S2 ∈ T <;> by_cases h3 : S3 ∈ T
    · have hTe : T = {S1, S2, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩]
      ext x; fin_cases x <;> simp [S1, S2, S3, Sd]
    · have hTe : T = {S1, S2} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩]
      ext x; fin_cases x <;> simp [S1, S2, Sd]
    · have hTe : T = {S1, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S1, by simp⟩]
      ext x; fin_cases x <;> simp [S1, S3, Sd]
    · have hTe : T = {S1} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h1
      right; left; rw [hTe, familyInter_singleton]
    · have hTe : T = {S2, S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
      right; right; right; right
      rw [hTe, familyInter_of_nonempty _ ⟨S2, by simp⟩]
      ext x; fin_cases x <;> simp [S2, S3, Sd]
    · have hTe : T = {S2} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h2
      right; right; left; rw [hTe, familyInter_singleton]
    · have hTe : T = {S3} := by
        ext X
        refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
        · rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> simp_all
        · simp only [Finset.mem_singleton] at hX; subst hX; exact h3
      right; right; right; left; rw [hTe, familyInter_singleton]
    · have hTe : T = ∅ := by
        ext X; simp only [Finset.notMem_empty, iff_false]; intro hX
        rcases by simpa [F] using hTF hX with rfl | rfl | rfl <;> contradiction
      left; rw [hTe, familyInter_empty]
  have hmin0 : minContaining F 0 = ⟨S1, h1c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Set.mem_univ 0) ⟨S1, h1c⟩).2 (by simp [S1])
    · have hmem := mem_minContaining (F := F) (hUeq ▸ Set.mem_univ 0)
      rcases hmem_L _ (minContaining F 0).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt (hUeq ▸ Set.mem_univ 0) (Subtype.ext h)
      · exact h.symm.le
      · rw [h] at hmem; exfalso; simp [S2] at hmem
      · rw [h] at hmem; exfalso; simp [S3] at hmem
      · rw [h] at hmem; exfalso; simp [Sd] at hmem
  have hmin1 : minContaining F 1 = ⟨S2, h2c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Set.mem_univ 1) ⟨S2, h2c⟩).2 (by simp [S2])
    · have hmem := mem_minContaining (F := F) (hUeq ▸ Set.mem_univ 1)
      rcases hmem_L _ (minContaining F 1).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt (hUeq ▸ Set.mem_univ 1) (Subtype.ext h)
      · rw [h] at hmem; exfalso; simp [S1] at hmem
      · exact h.symm.le
      · rw [h] at hmem; exfalso; simp [S3] at hmem
      · rw [h] at hmem; exfalso; simp [Sd] at hmem
  have hmin2 : minContaining F 2 = ⟨S3, h3c⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Set.mem_univ 2) ⟨S3, h3c⟩).2 (by simp [S3])
    · have hmem := mem_minContaining (F := F) (hUeq ▸ Set.mem_univ 2)
      rcases hmem_L _ (minContaining F 2).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt (hUeq ▸ Set.mem_univ 2) (Subtype.ext h)
      · rw [h] at hmem; exfalso; simp [S1] at hmem
      · rw [h] at hmem; exfalso; simp [S2] at hmem
      · exact h.symm.le
      · rw [h] at hmem; exfalso; simp [Sd] at hmem
  have hmin3 : minContaining F 3 = ⟨Sd, hdc⟩ := by
    apply le_antisymm
    · exact (minContaining_le_iff (hUeq ▸ Set.mem_univ 3) ⟨Sd, hdc⟩).2 (by simp [Sd])
    · have hle : minContaining F 3 ≤ ⟨Sd, hdc⟩ :=
        (minContaining_le_iff (hUeq ▸ Set.mem_univ 3) ⟨Sd, hdc⟩).2 (by simp [Sd])
      rcases hmem_L _ (minContaining F 3).2 with h | h | h | h | h
      · exfalso; exact minContaining_ne_top hFnt (hUeq ▸ Set.mem_univ 3) (Subtype.ext h)
      · have hbad : (0 : Fin 4) ∈ Sd := hle (h ▸ (by simp [S1] : (0 : Fin 4) ∈ S1))
        exfalso; simp [Sd] at hbad
      · have hbad : (1 : Fin 4) ∈ Sd := hle (h ▸ (by simp [S2] : (1 : Fin 4) ∈ S2))
        exfalso; simp [Sd] at hbad
      · have hbad : (2 : Fin 4) ∈ Sd := hle (h ▸ (by simp [S3] : (2 : Fin 4) ∈ S3))
        exfalso; simp [Sd] at hbad
      · exact h.symm.le
  have htight : IsTight F := by
    rw [isTight_def]
    intro U hUne
    rcases hmem_L U.1 U.2 with h | h | h | h | h
    · exfalso; exact hUne (Subtype.ext h)
    · have hUeq1 : U = ⟨S1, h1c⟩ := Subtype.ext h
      refine ⟨0, hUeq1 ▸ mem_minFiber.2 ⟨hUeq ▸ Set.mem_univ 0, hmin0⟩, fun x hx ↦ ?_⟩
      rw [hUeq1, mem_minFiber] at hx
      fin_cases x
      · rfl
      · exfalso
        have hv : S2 = S1 := congrArg Subtype.val (hmin1.symm.trans hx.2)
        have hbad : (1 : Fin 4) ∈ S1 := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
        simp [S1] at hbad
      · exfalso
        have hv : S3 = S1 := congrArg Subtype.val (hmin2.symm.trans hx.2)
        have hbad : (2 : Fin 4) ∈ S1 := hv ▸ (by simp [S3] : (2 : Fin 4) ∈ S3)
        simp [S1] at hbad
      · exfalso
        have hv : S1 = Sd := congrArg Subtype.val (hx.2.symm.trans hmin3)
        have hbad : (0 : Fin 4) ∈ Sd := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
        simp [Sd] at hbad
    · have hUeq2 : U = ⟨S2, h2c⟩ := Subtype.ext h
      refine ⟨1, hUeq2 ▸ mem_minFiber.2 ⟨hUeq ▸ Set.mem_univ 1, hmin1⟩, fun x hx ↦ ?_⟩
      rw [hUeq2, mem_minFiber] at hx
      fin_cases x
      · exfalso
        have hv : S1 = S2 := congrArg Subtype.val (hmin0.symm.trans hx.2)
        have hbad : (0 : Fin 4) ∈ S2 := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
        simp [S2] at hbad
      · rfl
      · exfalso
        have hv : S3 = S2 := congrArg Subtype.val (hmin2.symm.trans hx.2)
        have hbad : (2 : Fin 4) ∈ S2 := hv ▸ (by simp [S3] : (2 : Fin 4) ∈ S3)
        simp [S2] at hbad
      · exfalso
        have hv : S2 = Sd := congrArg Subtype.val (hx.2.symm.trans hmin3)
        have hbad : (1 : Fin 4) ∈ Sd := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
        simp [Sd] at hbad
    · have hUeq3 : U = ⟨S3, h3c⟩ := Subtype.ext h
      refine ⟨2, hUeq3 ▸ mem_minFiber.2 ⟨hUeq ▸ Set.mem_univ 2, hmin2⟩, fun x hx ↦ ?_⟩
      rw [hUeq3, mem_minFiber] at hx
      fin_cases x
      · exfalso
        have hv : S1 = S3 := congrArg Subtype.val (hmin0.symm.trans hx.2)
        have hbad : (0 : Fin 4) ∈ S3 := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
        simp [S3] at hbad
      · exfalso
        have hv : S2 = S3 := congrArg Subtype.val (hmin1.symm.trans hx.2)
        have hbad : (1 : Fin 4) ∈ S3 := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
        simp [S3] at hbad
      · rfl
      · exfalso
        have hv : S3 = Sd := congrArg Subtype.val (hx.2.symm.trans hmin3)
        have hbad : (2 : Fin 4) ∈ Sd := hv ▸ (by simp [S3] : (2 : Fin 4) ∈ S3)
        simp [Sd] at hbad
    · have hUeqd : U = ⟨Sd, hdc⟩ := Subtype.ext h
      refine ⟨3, hUeqd ▸ mem_minFiber.2 ⟨hUeq ▸ Set.mem_univ 3, hmin3⟩, fun x hx ↦ ?_⟩
      rw [hUeqd, mem_minFiber] at hx
      fin_cases x
      · exfalso
        have hv : S1 = Sd := congrArg Subtype.val (hmin0.symm.trans hx.2)
        have hbad : (0 : Fin 4) ∈ Sd := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
        simp [Sd] at hbad
      · exfalso
        have hv : S2 = Sd := congrArg Subtype.val (hmin1.symm.trans hx.2)
        have hbad : (1 : Fin 4) ∈ Sd := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
        simp [Sd] at hbad
      · exfalso
        have hv : S3 = Sd := congrArg Subtype.val (hmin2.symm.trans hx.2)
        have hbad : (2 : Fin 4) ∈ Sd := hv ▸ (by simp [S3] : (2 : Fin 4) ∈ S3)
        simp [Sd] at hbad
      · rfl
  have hne1 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S1 = Set.univ :=
      by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
    have hbad : (1 : Fin 4) ∈ S1 := hv ▸ Set.mem_univ 1
    simp [S1] at hbad
  have hne2 : (⟨S2, h2c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S2 = Set.univ :=
      by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
    have hbad : (0 : Fin 4) ∈ S2 := hv ▸ Set.mem_univ 0
    simp [S2] at hbad
  have hne3 : (⟨S3, h3c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : S3 = Set.univ :=
      by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
    have hbad : (0 : Fin 4) ∈ S3 := hv ▸ Set.mem_univ 0
    simp [S3] at hbad
  have hned : (⟨Sd, hdc⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
    have hv : Sd = Set.univ :=
      by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
    have hbad : (0 : Fin 4) ∈ Sd := hv ▸ Set.mem_univ 0
    simp [Sd] at hbad
  have h12 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⟨S2, h2c⟩ := fun h ↦ by
    have hv : S1 = S2 := congrArg Subtype.val h
    have hbad : (0 : Fin 4) ∈ S2 := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
    simp [S2] at hbad
  have h13 : (⟨S1, h1c⟩ : IntersectionLattice F) ≠ ⟨S3, h3c⟩ := fun h ↦ by
    have hv : S1 = S3 := congrArg Subtype.val h
    have hbad : (0 : Fin 4) ∈ S3 := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
    simp [S3] at hbad
  have h23 : (⟨S2, h2c⟩ : IntersectionLattice F) ≠ ⟨S3, h3c⟩ := fun h ↦ by
    have hv : S2 = S3 := congrArg Subtype.val h
    have hbad : (1 : Fin 4) ∈ S3 := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
    simp [S3] at hbad
  have hd1 : (⟨Sd, hdc⟩ : IntersectionLattice F) < ⟨S1, h1c⟩ :=
    lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem 0 hx) fun h ↦ by
      have hv : Sd = S1 := congrArg Subtype.val h
      have hbad : (0 : Fin 4) ∈ Sd := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
      simp [Sd] at hbad
  have hd2 : (⟨Sd, hdc⟩ : IntersectionLattice F) < ⟨S2, h2c⟩ :=
    lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem 1 hx) fun h ↦ by
      have hv : Sd = S2 := congrArg Subtype.val h
      have hbad : (1 : Fin 4) ∈ Sd := hv ▸ (by simp [S2] : (1 : Fin 4) ∈ S2)
      simp [Sd] at hbad
  have hd3 : (⟨Sd, hdc⟩ : IntersectionLattice F) < ⟨S3, h3c⟩ :=
    lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem 2 hx) fun h ↦ by
      have hv : Sd = S3 := congrArg Subtype.val h
      have hbad : (2 : Fin 4) ∈ Sd := hv ▸ (by simp [S3] : (2 : Fin 4) ∈ S3)
      simp [Sd] at hbad
  have hmu1 : posetMu (⟨S1, h1c⟩ : IntersectionLattice F) ⊤ = -1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne1]
    have hIoc : Finset.Ioc (⟨S1, h1c⟩ : IntersectionLattice F) ⊤ = {⊤} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Subtype.ext h
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 4) ∈ S2 := hle (by simp [S1]); simp [S2] at h0
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 4) ∈ S3 := hle (by simp [S1]); simp [S3] at h0
        · exfalso; have hle : S1 ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 : (0 : Fin 4) ∈ Sd := hle (by simp [S1]); simp [Sd] at h0
      · rintro rfl; exact lt_of_le_of_ne le_top hne1
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmu2 : posetMu (⟨S2, h2c⟩ : IntersectionLattice F) ⊤ = -1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne2]
    have hIoc : Finset.Ioc (⟨S2, h2c⟩ : IntersectionLattice F) ⊤ = {⊤} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Subtype.ext h
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 : (1 : Fin 4) ∈ S1 := hle (by simp [S2]); simp [S1] at h1
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 : (1 : Fin 4) ∈ S3 := hle (by simp [S2]); simp [S3] at h1
        · exfalso; have hle : S2 ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 : (1 : Fin 4) ∈ Sd := hle (by simp [S2]); simp [Sd] at h1
      · rintro rfl; exact lt_of_le_of_ne le_top hne2
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmu3 : posetMu (⟨S3, h3c⟩ : IntersectionLattice F) ⊤ = -1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hne3]
    have hIoc : Finset.Ioc (⟨S3, h3c⟩ : IntersectionLattice F) ⊤ = {⊤} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Subtype.ext h
        · exfalso; have hle : S3 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 4) ∈ S1 := hle (by simp [S3]); simp [S1] at h2
        · exfalso; have hle : S3 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 4) ∈ S2 := hle (by simp [S3]); simp [S2] at h2
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : S3 ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 : (2 : Fin 4) ∈ Sd := hle (by simp [S3]); simp [Sd] at h2
      · rintro rfl; exact lt_of_le_of_ne le_top hne3
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmud : posetMu (⟨Sd, hdc⟩ : IntersectionLattice F) ⊤ = 2 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne hned]
    have hIoc : Finset.Ioc (⟨Sd, hdc⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨S1, h1c⟩, ⟨S2, h2c⟩, ⟨S3, h3c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
        · exfalso; exact hlt.ne' (Subtype.ext h)
      · rintro (rfl | rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top hned
        · exact hd1
        · exact hd2
        · exact hd3
    rw [hIoc, Finset.sum_insert (by simp [hne1.symm, hne2.symm, hne3.symm]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
      posetMu_self, hmu1, hmu2, hmu3]
    norm_num
  have h1n : S1 ∈ nci F := mem_nci_iff.2 ⟨h1c, fun h ↦ hne1 (Subtype.ext h), by rw [hmu1]; decide⟩
  have h2n : S2 ∈ nci F := mem_nci_iff.2 ⟨h2c, fun h ↦ hne2 (Subtype.ext h), by rw [hmu2]; decide⟩
  have h3n : S3 ∈ nci F := mem_nci_iff.2 ⟨h3c, fun h ↦ hne3 (Subtype.ext h), by rw [hmu3]; decide⟩
  have hdn : Sd ∈ nci F := mem_nci_iff.2 ⟨hdc, fun h ↦ hned (Subtype.ext h), by rw [hmud]; decide⟩
  have hmemU : MemDotAlgebra (nci F : Set (Set (Fin 4))) (⋃₀ (F : Set (Set (Fin 4)))) := by
    have heq : ((S1 \ Sd) ∪ (S2 \ Sd)) ∪ S3 = ⋃₀ (F : Set (Set (Fin 4))) := by
      rw [hUeq]; ext x; fin_cases x <;> simp [S1, S2, S3, Sd]
    have hdisj12 : Disjoint (S1 \ Sd) (S2 \ Sd) := by
      rw [Set.disjoint_left]; intro x h1 h2; fin_cases x <;> simp [S1, S2, Sd] at h1 h2
    have hdisj3 : Disjoint ((S1 \ Sd) ∪ (S2 \ Sd)) S3 := by
      rw [Set.disjoint_left]; intro x h1 h2; fin_cases x <;> simp [S1, S2, S3, Sd] at h1 h2
    rw [← heq]
    exact .disjUnion (.disjUnion (.sdiff (.mem h1n) (.mem hdn) (by simp [S1, Sd]))
      (.sdiff (.mem h2n) (.mem hdn) (by simp [S2, Sd])) hdisj12) (.mem h3n) hdisj3
  have hnotDist : ∃ a b c : IntersectionLattice F,
      a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
    refine ⟨⟨S1, h1c⟩, ⟨S2, h2c⟩, ⟨S3, h3c⟩, ?_⟩
    have hsup23 : (⟨S2, h2c⟩ : IntersectionLattice F) ⊔ ⟨S3, h3c⟩ = ⊤ := by
      rcases hmem_L ((⟨S2, h2c⟩ : IntersectionLattice F) ⊔ ⟨S3, h3c⟩).1
          ((⟨S2, h2c⟩ : IntersectionLattice F) ⊔ ⟨S3, h3c⟩).2 with h | h | h | h | h
      · exact Subtype.ext h
      · exfalso
        have hle2 : (⟨S2, h2c⟩ : IntersectionLattice F) ≤ ⟨S2, h2c⟩ ⊔ ⟨S3, h3c⟩ := le_sup_left
        have h1 : (1 : Fin 4) ∈ S1 := h ▸ hle2 (by simp [S2])
        simp [S1] at h1
      · exfalso
        have hle3 : (⟨S3, h3c⟩ : IntersectionLattice F) ≤ ⟨S2, h2c⟩ ⊔ ⟨S3, h3c⟩ := le_sup_right
        have h2 : (2 : Fin 4) ∈ S2 := h ▸ hle3 (by simp [S3])
        simp [S2] at h2
      · exfalso
        have hle2 : (⟨S2, h2c⟩ : IntersectionLattice F) ≤ ⟨S2, h2c⟩ ⊔ ⟨S3, h3c⟩ := le_sup_left
        have h1 : (1 : Fin 4) ∈ S3 := h ▸ hle2 (by simp [S2])
        simp [S3] at h1
      · exfalso
        have hle2 : (⟨S2, h2c⟩ : IntersectionLattice F) ≤ ⟨S2, h2c⟩ ⊔ ⟨S3, h3c⟩ := le_sup_left
        have h1 : (1 : Fin 4) ∈ Sd := h ▸ hle2 (by simp [S2])
        simp [Sd] at h1
    have hinf12 : (⟨S1, h1c⟩ : IntersectionLattice F) ⊓ ⟨S2, h2c⟩ = ⟨Sd, hdc⟩ := by
      apply Subtype.ext
      change S1 ∩ S2 = Sd
      ext x; fin_cases x <;> decide
    have hinf13 : (⟨S1, h1c⟩ : IntersectionLattice F) ⊓ ⟨S3, h3c⟩ = ⟨Sd, hdc⟩ := by
      apply Subtype.ext
      change S1 ∩ S3 = Sd
      ext x; fin_cases x <;> decide
    rw [hsup23, inf_top_eq, hinf12, hinf13, sup_idem]
    intro heq
    have hv : S1 = Sd := congrArg Subtype.val heq
    have h0 : (0 : Fin 4) ∈ Sd := hv ▸ (by simp [S1] : (0 : Fin 4) ∈ S1)
    simp [Sd] at h0
  exact ⟨hFnt, htight, hnotDist, fun _ _ _ _ ↦ ⟨hmu1, hmu2, hmu3, hmud⟩, hmemU⟩

/-- **Example $L_3$ and non-full multiplicity failure** (`preliminaries.tex` `fig:L3`, `conj.tex`
`expl:conj-expls`, `tight.tex` lines 129–133 and 216–218): for $\mathcal{F} = \{\{0,1\}, \{0,2\},
\{1,2\}, \{3\}\}$ on `Fin 4`, $L_3$ is non-trivial and not full ($\mathrm{minFiber}(\{0,1\}) =
\emptyset$), $\emptyset$ cancels ($\mu(\emptyset, \hat{1}) = 0$), and the valid witnessing tree
$T = \{0\} \cupdot \{1\} \cupdot \{2\} \cupdot \{3\}$ over $\mathrm{NCI}(L_3)$ violates
`prp:full-multiplicity` since $\mathrm{mult}_T(\{0,1\}) = 0 \neq 1 = -\mu_{L_3}(\{0,1\}, \hat{1})$.
-/
theorem exampleL3_not_full_and_multiplicity_failure :
    let F : Finset (Set (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}, {3}}
    let T : DotTree (Fin 4) := .disjUnion [.leaf {0}, .leaf {1}, .leaf {2}, .leaf {3}]
    IsNonTrivialFamily F ∧ ¬ IsFull F ∧
      (∅ : Set (Fin 4)) ∈ intersectionLatticeCarrier F ∧ (∅ : Set (Fin 4)) ∉ nci F ∧
      T.IsValid (nci F : Set (Set (Fin 4))) ∧ T.eval = ⋃₀ (F : Set (Set (Fin 4))) ∧
      ∃ h01 : ({0, 1} : Set (Fin 4)) ∈ intersectionLatticeCarrier F,
        posetMu (⟨{0, 1}, h01⟩ : IntersectionLattice F) ⊤ = -1 ∧
        T.mult {0, 1} ≠ -posetMu (⟨{0, 1}, h01⟩ : IntersectionLattice F) ⊤ := by
  classical
  intro F T
  have hUeq : ⋃₀ (F : Set (Set (Fin 4))) = Set.univ := by
    ext x
    fin_cases x <;> simp [F]
  have hFnt : IsNonTrivialFamily F := by
    refine isNonTrivialFamily_iff.2 ⟨⟨{0, 1}, by simp [F]⟩, fun X hX heq ↦ ?_⟩
    rw [hUeq] at heq
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := heq ▸ trivial; simp at this
    · have : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := heq ▸ trivial; simp at this
    · have : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := heq ▸ trivial; simp at this
    · have : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := heq ▸ trivial; simp at this
  have h01c : ({0, 1} : Set (Fin 4)) ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h02c : ({0, 2} : Set (Fin 4)) ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h12c : ({1, 2} : Set (Fin 4)) ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h3c : ({3} : Set (Fin 4)) ∈ intersectionLatticeCarrier F :=
    mem_intersectionLatticeCarrier_of_mem (by simp [F])
  have h0c : ({0} : Set (Fin 4)) ∈ intersectionLatticeCarrier F := by
    have heq : ({0, 1} : Set (Fin 4)) ∩ {0, 2} = {0} := by ext x; fin_cases x <;> simp
    rw [← heq]
    exact inter_mem_intersectionLatticeCarrier h01c h02c
  have h1c : ({1} : Set (Fin 4)) ∈ intersectionLatticeCarrier F := by
    have heq : ({0, 1} : Set (Fin 4)) ∩ {1, 2} = {1} := by ext x; fin_cases x <;> simp
    rw [← heq]
    exact inter_mem_intersectionLatticeCarrier h01c h12c
  have h2c : ({2} : Set (Fin 4)) ∈ intersectionLatticeCarrier F := by
    have heq : ({0, 2} : Set (Fin 4)) ∩ {1, 2} = {2} := by ext x; fin_cases x <;> simp
    rw [← heq]
    exact inter_mem_intersectionLatticeCarrier h02c h12c
  have hempc : (∅ : Set (Fin 4)) ∈ intersectionLatticeCarrier F := by
    have heq : ({0} : Set (Fin 4)) ∩ {3} = ∅ := by ext x; fin_cases x <;> simp
    rw [← heq]
    exact inter_mem_intersectionLatticeCarrier h0c h3c
  have hmem_L : ∀ U ∈ intersectionLatticeCarrier F,
      U = Set.univ ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = {3} ∨
        U = {0} ∨ U = {1} ∨ U = {2} ∨ U = ∅ := by
    intro U hU
    obtain ⟨T', hT'F, rfl⟩ := mem_intersectionLatticeCarrier.1 hU
    by_cases hT'e : T' = ∅
    · subst hT'e; left; rw [familyInter_empty, hUeq]
    · have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.2 hT'e
      rw [familyInter_of_nonempty _ hT'ne]
      have hmem_sInter : ∀ x : Fin 4, x ∈ ⋂₀ (T' : Set (Set (Fin 4))) ↔
          ((({0, 1} : Set (Fin 4)) ∈ T' → x ∈ ({0, 1} : Set (Fin 4))) ∧
           (({0, 2} : Set (Fin 4)) ∈ T' → x ∈ ({0, 2} : Set (Fin 4))) ∧
           (({1, 2} : Set (Fin 4)) ∈ T' → x ∈ ({1, 2} : Set (Fin 4))) ∧
           (({3} : Set (Fin 4)) ∈ T' → x ∈ ({3} : Set (Fin 4)))) := by
        intro x
        simp only [Set.mem_sInter, Finset.mem_coe]
        constructor
        · intro h
          exact ⟨fun ha ↦ h _ ha, fun hb ↦ h _ hb, fun hc ↦ h _ hc, fun hd ↦ h _ hd⟩
        · rintro ⟨ha, hb, hc, hd⟩ X hXT
          rcases by simpa [F] using hT'F hXT with rfl | rfl | rfl | rfl
          · exact ha hXT
          · exact hb hXT
          · exact hc hXT
          · exact hd hXT
      by_cases h3 : ({3} : Set (Fin 4)) ∈ T'
      · by_cases hother : ({0, 1} : Set (Fin 4)) ∈ T' ∨ ({0, 2} : Set (Fin 4)) ∈ T' ∨
            ({1, 2} : Set (Fin 4)) ∈ T'
        · right; right; right; right; right; right; right; right
          ext x
          fin_cases x
          · simp only [Set.mem_empty_iff_false, iff_false, hmem_sInter]
            intro h; simpa using h.2.2.2 h3
          · simp only [Set.mem_empty_iff_false, iff_false, hmem_sInter]
            intro h; simpa using h.2.2.2 h3
          · simp only [Set.mem_empty_iff_false, iff_false, hmem_sInter]
            intro h; simpa using h.2.2.2 h3
          · simp only [Set.mem_empty_iff_false, iff_false, hmem_sInter]; intro h
            rcases hother with ha | hb | hc
            · simpa using h.1 ha
            · simpa using h.2.1 hb
            · simpa using h.2.2.1 hc
        · simp only [not_or] at hother
          rcases hother with ⟨h01, h02, h12⟩
          right; right; right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
      · by_cases h01 : ({0, 1} : Set (Fin 4)) ∈ T' <;>
        by_cases h02 : ({0, 2} : Set (Fin 4)) ∈ T' <;>
        by_cases h12 : ({1, 2} : Set (Fin 4)) ∈ T'
        · right; right; right; right; right; right; right; right
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; right; right; right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; right; right; right; right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; right; right; right; right; right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · right; right; right; left
          ext x; rw [hmem_sInter]; fin_cases x <;> simp [h01, h02, h12, h3]
        · exfalso; obtain ⟨X, hXT⟩ := hT'ne
          rcases by simpa [F] using hT'F hXT with rfl | rfl | rfl | rfl <;> contradiction
  have hnotFull : ¬ IsFull F := by
    rw [isFull_def]
    intro hfull
    have h01ne : (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ≠ ⊤ := fun h ↦ by
      have hv : ({0, 1} : Set (Fin 4)) = Set.univ :=
        by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
      have hbad : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := hv ▸ Set.mem_univ 2
      simp at hbad
    obtain ⟨x, hx⟩ := hfull ⟨{0, 1}, h01c⟩ h01ne
    have hmin_eq := (mem_minFiber.1 hx).2
    have hx01 : x ∈ ({0, 1} : Set (Fin 4)) := minFiber_subset_val _ hx
    fin_cases x
    · have hle : minContaining F 0 ≤ ⟨{0}, h0c⟩ :=
        (minContaining_le_iff (hUeq ▸ Set.mem_univ 0) ⟨{0}, h0c⟩).2 rfl
      have hle' : (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ≤ ⟨{0}, h0c⟩ :=
        le_of_eq_of_le hmin_eq.symm hle
      have hbad : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := hle' (by simp)
      simp at hbad
    · have hle : minContaining F 1 ≤ ⟨{1}, h1c⟩ :=
        (minContaining_le_iff (hUeq ▸ Set.mem_univ 1) ⟨{1}, h1c⟩).2 rfl
      have hle' : (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ≤ ⟨{1}, h1c⟩ :=
        le_of_eq_of_le hmin_eq.symm hle
      have hbad : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := hle' (by simp)
      simp at hbad
    · simp at hx01
    · simp at hx01
  have hne_set : ∀ {A B : Set (Fin 4)} (x : Fin 4), x ∈ A → x ∉ B → A ≠ B :=
    fun x hxA hxB heq ↦ hxB (heq ▸ hxA)
  have hne_of : ∀ {U : Set (Fin 4)} (hU : U ∈ intersectionLatticeCarrier F),
      U ≠ Set.univ → (⟨U, hU⟩ : IntersectionLattice F) ≠ ⊤ := fun _ hne heq ↦
    hne (by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val heq)
  have hne_sub : ∀ {A B : Set (Fin 4)} {hA : A ∈ intersectionLatticeCarrier F}
      {hB : B ∈ intersectionLatticeCarrier F} (x : Fin 4), x ∈ A → x ∉ B →
      (⟨A, hA⟩ : IntersectionLattice F) ≠ ⟨B, hB⟩ :=
    fun x hxA hxB heq ↦ hxB (by have h := congrArg Subtype.val heq; dsimp only at h; rwa [← h])
  have hmu_top_step : ∀ (U : IntersectionLattice F),
      U ≠ ⊤ → (∀ V : IntersectionLattice F, U < V → V = ⊤) → posetMu U ⊤ = -1 := by
    intro U hUne hcover
    rw [posetMu_eq_neg_sum_Ioc_of_ne hUne]
    have hIoc : Finset.Ioc U ⊤ = {⊤} := by
      ext V
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_singleton]
      exact ⟨hcover V, fun h ↦ h ▸ lt_of_le_of_ne le_top hUne⟩
    rw [hIoc, Finset.sum_singleton, posetMu_self]
  have hmu01 : posetMu (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ⊤ = -1 := by
    refine hmu_top_step _ (hne_of h01c (hne_set 2 (Set.mem_univ 2) (by simp)).symm) fun V hlt ↦ ?_
    rcases hmem_L V.1 V.2 with h | h | h | h | h | h | h | h | h
    · exact Subtype.ext (h.trans hUeq.symm)
    · exfalso; exact hlt.ne' (Subtype.ext h)
    all_goals
      exfalso
      have hle : ({0, 1} : Set (Fin 4)) ⊆ V.1 := hlt.le
      rw [h] at hle
      have h0 : (0 : Fin 4) ∈ V.1 := h ▸ hle (Or.inl rfl)
      have h1 : (1 : Fin 4) ∈ V.1 := h ▸ hle (Or.inr rfl)
      rw [h] at h0 h1
      simp at h0 h1
  have hmu02 : posetMu (⟨{0, 2}, h02c⟩ : IntersectionLattice F) ⊤ = -1 := by
    refine hmu_top_step _ (hne_of h02c (hne_set 1 (Set.mem_univ 1) (by simp)).symm) fun V hlt ↦ ?_
    rcases hmem_L V.1 V.2 with h | h | h | h | h | h | h | h | h
    · exact Subtype.ext (h.trans hUeq.symm)
    · exfalso; have hle : ({0, 2} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h2 := hle (Or.inr rfl); simp at h2
    · exfalso; exact hlt.ne' (Subtype.ext h)
    all_goals
      exfalso; have hle : ({0, 2} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h0 := hle (Or.inl rfl)
      have h2 := hle (Or.inr rfl)
      simp at h0 h2
  have hmu12 : posetMu (⟨{1, 2}, h12c⟩ : IntersectionLattice F) ⊤ = -1 := by
    refine hmu_top_step _ (hne_of h12c (hne_set 0 (Set.mem_univ 0) (by simp)).symm) fun V hlt ↦ ?_
    rcases hmem_L V.1 V.2 with h | h | h | h | h | h | h | h | h
    · exact Subtype.ext (h.trans hUeq.symm)
    · exfalso; have hle : ({1, 2} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h2 := hle (Or.inr rfl); simp at h2
    · exfalso; have hle : ({1, 2} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h1 := hle (Or.inl rfl); simp at h1
    · exfalso; exact hlt.ne' (Subtype.ext h)
    all_goals
      exfalso; have hle : ({1, 2} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h1 := hle (Or.inl rfl)
      have h2 := hle (Or.inr rfl)
      simp at h1 h2
  have hmu3 : posetMu (⟨{3}, h3c⟩ : IntersectionLattice F) ⊤ = -1 := by
    refine hmu_top_step _ (hne_of h3c (hne_set 0 (Set.mem_univ 0) (by simp)).symm) fun V hlt ↦ ?_
    rcases hmem_L V.1 V.2 with h | h | h | h | h | h | h | h | h
    · exact Subtype.ext (h.trans hUeq.symm)
    · exfalso; have hle : ({3} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h3 := hle rfl; simp at h3
    · exfalso; have hle : ({3} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h3 := hle rfl; simp at h3
    · exfalso; have hle : ({3} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h3 := hle rfl; simp at h3
    · exfalso; exact hlt.ne' (Subtype.ext h)
    all_goals
      exfalso; have hle : ({3} : Set (Fin 4)) ⊆ V.1 := hlt.le; rw [h] at hle
      have h3 := hle rfl; simp at h3
  have hmu0 : posetMu (⟨{0}, h0c⟩ : IntersectionLattice F) ⊤ = 1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne (hne_of h0c (hne_set 1 (Set.mem_univ 1) (by simp)).symm)]
    have hIoc : Finset.Ioc (⟨{0}, h0c⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨{0, 1}, h01c⟩, ⟨{0, 2}, h02c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hUeq.symm))
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exfalso; have hle : ({0} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 := hle rfl; simp at h0
        · exfalso; have hle : ({0} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 := hle rfl; simp at h0
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : ({0} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 := hle rfl; simp at h0
        · exfalso; have hle : ({0} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 := hle rfl; simp at h0
        · exfalso; have hle : ({0} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h0 := hle rfl; simp at h0
      · rintro (rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top (hne_of h0c (hne_set 1 (Set.mem_univ 1) (by simp)).symm)
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 1 (by simp) (by simp)).symm
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 2 (by simp) (by simp)).symm
    have htop1 : (⊤ : IntersectionLattice F) ≠ ⟨{0, 1}, h01c⟩ :=
      (hne_of h01c (hne_set 2 (Set.mem_univ 2) (by simp)).symm).symm
    have htop2 : (⊤ : IntersectionLattice F) ≠ ⟨{0, 2}, h02c⟩ :=
      (hne_of h02c (hne_set 1 (Set.mem_univ 1) (by simp)).symm).symm
    have h0102 : (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ≠ ⟨{0, 2}, h02c⟩ :=
      hne_sub 1 (by simp) (by simp)
    rw [hIoc, Finset.sum_insert (by simp [htop1, htop2]), Finset.sum_pair h0102,
      posetMu_self, hmu01, hmu02]
    norm_num
  have hmu1 : posetMu (⟨{1}, h1c⟩ : IntersectionLattice F) ⊤ = 1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne (hne_of h1c (hne_set 0 (Set.mem_univ 0) (by simp)).symm)]
    have hIoc : Finset.Ioc (⟨{1}, h1c⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨{0, 1}, h01c⟩, ⟨{1, 2}, h12c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hUeq.symm))
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exfalso; have hle : ({1} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 := hle rfl; simp at h1
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exfalso; have hle : ({1} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 := hle rfl; simp at h1
        · exfalso; have hle : ({1} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 := hle rfl; simp at h1
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : ({1} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 := hle rfl; simp at h1
        · exfalso; have hle : ({1} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h1 := hle rfl; simp at h1
      · rintro (rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top (hne_of h1c (hne_set 0 (Set.mem_univ 0) (by simp)).symm)
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 0 (by simp) (by simp)).symm
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 2 (by simp) (by simp)).symm
    have htop1 : (⊤ : IntersectionLattice F) ≠ ⟨{0, 1}, h01c⟩ :=
      (hne_of h01c (hne_set 2 (Set.mem_univ 2) (by simp)).symm).symm
    have htop2 : (⊤ : IntersectionLattice F) ≠ ⟨{1, 2}, h12c⟩ :=
      (hne_of h12c (hne_set 0 (Set.mem_univ 0) (by simp)).symm).symm
    have h0112 : (⟨{0, 1}, h01c⟩ : IntersectionLattice F) ≠ ⟨{1, 2}, h12c⟩ :=
      hne_sub 0 (by simp) (by simp)
    rw [hIoc, Finset.sum_insert (by simp [htop1, htop2]), Finset.sum_pair h0112,
      posetMu_self, hmu01, hmu12]
    norm_num
  have hmu2 : posetMu (⟨{2}, h2c⟩ : IntersectionLattice F) ⊤ = 1 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne (hne_of h2c (hne_set 0 (Set.mem_univ 0) (by simp)).symm)]
    have hIoc : Finset.Ioc (⟨{2}, h2c⟩ : IntersectionLattice F) ⊤ =
        {⊤, ⟨{0, 2}, h02c⟩, ⟨{1, 2}, h12c⟩} := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlt
        rcases hmem_L U.1 U.2 with h | h | h | h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hUeq.symm))
        · exfalso; have hle : ({2} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 := hle rfl; simp at h2
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
        · exfalso; have hle : ({2} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 := hle rfl; simp at h2
        · exfalso; have hle : ({2} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 := hle rfl; simp at h2
        · exfalso; have hle : ({2} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 := hle rfl; simp at h2
        · exfalso; exact hlt.ne' (Subtype.ext h)
        · exfalso; have hle : ({2} : Set (Fin 4)) ⊆ U.1 := hlt.le; rw [h] at hle
          have h2 := hle rfl; simp at h2
      · rintro (rfl | rfl | rfl)
        · exact lt_of_le_of_ne le_top (hne_of h2c (hne_set 0 (Set.mem_univ 0) (by simp)).symm)
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 0 (by simp) (by simp)).symm
        · exact lt_of_le_of_ne (by rintro _ rfl; simp) (hne_sub 1 (by simp) (by simp)).symm
    have htop1 : (⊤ : IntersectionLattice F) ≠ ⟨{0, 2}, h02c⟩ :=
      (hne_of h02c (hne_set 1 (Set.mem_univ 1) (by simp)).symm).symm
    have htop2 : (⊤ : IntersectionLattice F) ≠ ⟨{1, 2}, h12c⟩ :=
      (hne_of h12c (hne_set 0 (Set.mem_univ 0) (by simp)).symm).symm
    have h0212 : (⟨{0, 2}, h02c⟩ : IntersectionLattice F) ≠ ⟨{1, 2}, h12c⟩ :=
      hne_sub 0 (by simp) (by simp)
    rw [hIoc, Finset.sum_insert (by simp [htop1, htop2]), Finset.sum_pair h0212,
      posetMu_self, hmu02, hmu12]
    norm_num
  have hmuemp : posetMu (⟨∅, hempc⟩ : IntersectionLattice F) ⊤ = 0 := by
    rw [posetMu_eq_neg_sum_Ioc_of_ne
      (hne_of hempc (hne_set 0 (Set.mem_univ 0) (by simp)).symm)]
    have hIoc : Finset.Ioc (⟨∅, hempc⟩ : IntersectionLattice F) ⊤ =
        Finset.univ.erase ⟨∅, hempc⟩ := by
      ext U
      simp only [Finset.mem_Ioc, le_top, and_true, Finset.mem_erase, Finset.mem_univ]
      constructor
      · intro hlt
        exact hlt.ne'
      · intro hne
        exact lt_of_le_of_ne (Set.empty_subset U.1) hne.symm
    have hsub_all : Finset.univ.erase (⟨∅, hempc⟩ : IntersectionLattice F) =
        {⊤, ⟨{0, 1}, h01c⟩, ⟨{0, 2}, h02c⟩, ⟨{1, 2}, h12c⟩, ⟨{3}, h3c⟩,
          ⟨{0}, h0c⟩, ⟨{1}, h1c⟩, ⟨{2}, h2c⟩} := by
      ext U
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hne
        rcases hmem_L U.1 U.2 with h | h | h | h | h | h | h | h | h
        · exact Or.inl (Subtype.ext (h.trans hUeq.symm))
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext h)))))))
        · exact absurd (Subtype.ext h) hne
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact fun h ↦ by
            have hv : (Set.univ : Set (Fin 4)) = ∅ :=
              by simpa [IntersectionLattice.top_val, hUeq] using congrArg Subtype.val h
            have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := hv ▸ Set.mem_univ 0
            exact h0
        · exact hne_sub 0 (by simp) (by simp)
        · exact hne_sub 0 (by simp) (by simp)
        · exact hne_sub 1 (by simp) (by simp)
        · exact hne_sub 3 (by simp) (by simp)
        · exact hne_sub 0 (by simp) (by simp)
        · exact hne_sub 1 (by simp) (by simp)
        · exact hne_sub 2 (by simp) (by simp)
    let L := IntersectionLattice F
    have htop_ne : ∀ {V : Set (Fin 4)} (hV : V ∈ intersectionLatticeCarrier F),
        V ≠ Set.univ → (⊤ : L) ≠ ⟨V, hV⟩ := fun hV hne ↦ (hne_of hV hne).symm
    have htop01 : (⊤ : L) ≠ ⟨{0, 1}, h01c⟩ :=
      htop_ne h01c (hne_set 2 (Set.mem_univ 2) (by simp)).symm
    have htop02 : (⊤ : L) ≠ ⟨{0, 2}, h02c⟩ :=
      htop_ne h02c (hne_set 1 (Set.mem_univ 1) (by simp)).symm
    have htop12 : (⊤ : L) ≠ ⟨{1, 2}, h12c⟩ :=
      htop_ne h12c (hne_set 0 (Set.mem_univ 0) (by simp)).symm
    have htop3 : (⊤ : L) ≠ ⟨{3}, h3c⟩ := htop_ne h3c (hne_set 0 (Set.mem_univ 0) (by simp)).symm
    have htop0 : (⊤ : L) ≠ ⟨{0}, h0c⟩ := htop_ne h0c (hne_set 1 (Set.mem_univ 1) (by simp)).symm
    have htop1 : (⊤ : L) ≠ ⟨{1}, h1c⟩ := htop_ne h1c (hne_set 0 (Set.mem_univ 0) (by simp)).symm
    have htop2 : (⊤ : L) ≠ ⟨{2}, h2c⟩ := htop_ne h2c (hne_set 0 (Set.mem_univ 0) (by simp)).symm
    have h01_02 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{0, 2}, h02c⟩ := hne_sub 1 (by simp) (by simp)
    have h01_12 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{1, 2}, h12c⟩ := hne_sub 0 (by simp) (by simp)
    have h01_3 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{3}, h3c⟩ := hne_sub 0 (by simp) (by simp)
    have h01_0 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{0}, h0c⟩ := hne_sub 1 (by simp) (by simp)
    have h01_1 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{1}, h1c⟩ := hne_sub 0 (by simp) (by simp)
    have h01_2 : (⟨{0, 1}, h01c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 0 (by simp) (by simp)
    have h02_12 : (⟨{0, 2}, h02c⟩ : L) ≠ ⟨{1, 2}, h12c⟩ := hne_sub 0 (by simp) (by simp)
    have h02_3 : (⟨{0, 2}, h02c⟩ : L) ≠ ⟨{3}, h3c⟩ := hne_sub 0 (by simp) (by simp)
    have h02_0 : (⟨{0, 2}, h02c⟩ : L) ≠ ⟨{0}, h0c⟩ := hne_sub 2 (by simp) (by simp)
    have h02_1 : (⟨{0, 2}, h02c⟩ : L) ≠ ⟨{1}, h1c⟩ := hne_sub 0 (by simp) (by simp)
    have h02_2 : (⟨{0, 2}, h02c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 0 (by simp) (by simp)
    have h12_3 : (⟨{1, 2}, h12c⟩ : L) ≠ ⟨{3}, h3c⟩ := hne_sub 1 (by simp) (by simp)
    have h12_0 : (⟨{1, 2}, h12c⟩ : L) ≠ ⟨{0}, h0c⟩ := hne_sub 1 (by simp) (by simp)
    have h12_1 : (⟨{1, 2}, h12c⟩ : L) ≠ ⟨{1}, h1c⟩ := hne_sub 2 (by simp) (by simp)
    have h12_2 : (⟨{1, 2}, h12c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 1 (by simp) (by simp)
    have h3_0 : (⟨{3}, h3c⟩ : L) ≠ ⟨{0}, h0c⟩ := hne_sub 3 (by simp) (by simp)
    have h3_1 : (⟨{3}, h3c⟩ : L) ≠ ⟨{1}, h1c⟩ := hne_sub 3 (by simp) (by simp)
    have h3_2 : (⟨{3}, h3c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 3 (by simp) (by simp)
    have h0_1 : (⟨{0}, h0c⟩ : L) ≠ ⟨{1}, h1c⟩ := hne_sub 0 (by simp) (by simp)
    have h0_2 : (⟨{0}, h0c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 0 (by simp) (by simp)
    have h1_2 : (⟨{1}, h1c⟩ : L) ≠ ⟨{2}, h2c⟩ := hne_sub 1 (by simp) (by simp)
    rw [hIoc, hsub_all,
      Finset.sum_insert (by simp [htop01, htop02, htop12, htop3, htop0, htop1, htop2]),
      Finset.sum_insert (by simp [h01_02, h01_12, h01_3, h01_0, h01_1, h01_2]),
      Finset.sum_insert (by simp [h02_12, h02_3, h02_0, h02_1, h02_2]),
      Finset.sum_insert (by simp [h12_3, h12_0, h12_1, h12_2]),
      Finset.sum_insert (by simp [h3_0, h3_1, h3_2]),
      Finset.sum_insert (by simp [h0_1, h0_2]),
      Finset.sum_pair h1_2,
      posetMu_self, hmu01, hmu02, hmu12, hmu3, hmu0, hmu1, hmu2]
    norm_num
  have hempnot : (∅ : Set (Fin 4)) ∉ nci F := by
    intro hmem
    obtain ⟨_, _, hne⟩ := mem_nci_iff.1 hmem
    exact hne hmuemp
  have h0n : ({0} : Set (Fin 4)) ∈ nci F :=
    mem_nci_iff.2 ⟨h0c, fun h ↦ hne_set 1 (Set.mem_univ 1) (by simp) (hUeq ▸ h).symm,
      by rw [hmu0]; decide⟩
  have h1n : ({1} : Set (Fin 4)) ∈ nci F :=
    mem_nci_iff.2 ⟨h1c, fun h ↦ hne_set 0 (Set.mem_univ 0) (by simp) (hUeq ▸ h).symm,
      by rw [hmu1]; decide⟩
  have h2n : ({2} : Set (Fin 4)) ∈ nci F :=
    mem_nci_iff.2 ⟨h2c, fun h ↦ hne_set 0 (Set.mem_univ 0) (by simp) (hUeq ▸ h).symm,
      by rw [hmu2]; decide⟩
  have h3n : ({3} : Set (Fin 4)) ∈ nci F :=
    mem_nci_iff.2 ⟨h3c, fun h ↦ hne_set 0 (Set.mem_univ 0) (by simp) (hUeq ▸ h).symm,
      by rw [hmu3]; decide⟩
  have hTvalid : T.IsValid (nci F : Set (Set (Fin 4))) := by
    rw [DotTree.isValid_disjUnion]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [h0n, h1n, h2n, h3n]
    · simp
  have hTeval : T.eval = ⋃₀ (F : Set (Set (Fin 4))) := by
    rw [hUeq]
    ext x
    fin_cases x <;> simp [T, DotTree.eval_disjUnion]
  have hTmult : T.mult {0, 1} = 0 := by
    simp only [T, DotTree.mult_disjUnion, DotTree.mult_leaf, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have hn0 : ({0} : Set (Fin 4)) ≠ {0, 1} := (hne_set 1 (by simp) (by simp)).symm
    have hn1 : ({1} : Set (Fin 4)) ≠ {0, 1} := (hne_set 0 (by simp) (by simp)).symm
    have hn2 : ({2} : Set (Fin 4)) ≠ {0, 1} := (hne_set 0 (by simp) (by simp)).symm
    have hn3 : ({3} : Set (Fin 4)) ≠ {0, 1} := (hne_set 0 (by simp) (by simp)).symm
    simp only [hn0, hn1, hn2, hn3, ↓reduceIte]
    norm_num
  refine ⟨hFnt, hnotFull, hempc, hempnot, hTvalid, hTeval, h01c, hmu01, ?_⟩
  rw [hTmult, hmu01]
  decide

end

end Papers.arxiv_2401_16210
