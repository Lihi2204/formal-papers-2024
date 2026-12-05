module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilge İzci, Murad Özkoç, "On $a$-locally
   closed sets", arXiv:2408.03169, https://arxiv.org/abs/2408.03169. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2408_03169.Defs
import Mathlib.Tactic.TFAE

/-!
# Characterizations and Stability of $a$-Locally Closed Sets

This module formalizes the intersection stability, separation, and equivalent characterizations of
$a$-locally closed and $a$-locally open subsets from Section 3 of Bilge İzci and Murad Özkoç,
"On $a$-locally Closed Sets" (`arXiv:2408.03169`).

## Main declarations

- `Papers.arxiv_2408_03169.IsALocallyClosed.inter`: the intersection of two $a$-locally closed
  subsets is $a$-locally closed.
- `Papers.arxiv_2408_03169.isEOpen_inter_of_isAOpen`,
  `Papers.arxiv_2408_03169.isEClosed_union_of_isAClosed`,
  `Papers.arxiv_2408_03169.isEClosed_inter_of_isAClosed`: mixed intersection and union stability
  between $a$-open/$a$-closed sets and $e$-open/$e$-closed sets.
- `Papers.arxiv_2408_03169.IsALocallyClosed.inter_isELocallyClosed`: the intersection of an
  $a$-locally closed set and an $e$-locally closed set is $e$-locally closed.
- `Papers.arxiv_2408_03169.IsALocallyClosed.exists_isAClosed_disjoint`: every $a$-locally closed
  subset is disjoint from some $a$-closed subset.
- `Papers.arxiv_2408_03169.exists_isAOpen_isAClosed_between`: interpolation of an $a$-open set
  $E$ and an $a$-closed set $F$ satisfying $P \cap Q \subseteq F$ and $E \subseteq P \cup Q$ for
  any $a$-open $P$ and $a$-closed $Q$.
- `Papers.arxiv_2408_03169.isALocallyClosed_tfae` and individual equivalences: five equivalent
  characterizations of $a$-locally closed subsets.
- `Papers.arxiv_2408_03169.isALocallyOpen_tfae` and individual equivalences: five dual
  characterizations of $a$-locally open subsets.
- `Papers.arxiv_2408_03169.exists_isALocallyClosed_between`: any subset $W$ of an $a$-locally
  closed set $H$ admits an intermediate $a$-locally closed set $K$ with $W \subseteq K \subseteq H$.

## Source correspondence

- Source preprint: `arXiv:2408.03169`, `main.tex`
- Section 3, Theorem 3.11 (`main.tex`, lines 279–295) and Theorem 3.18 (`main.tex`,
  lines 415–436): `IsALocallyClosed.inter`.
- Section 3, Lemma 3.12 (`\label{aek}`, `main.tex`, lines 298–342):
  `isEOpen_inter_of_isAOpen`, `isEClosed_union_of_isAClosed`, `isEClosed_inter_of_isAClosed`.
- Section 3, Theorem 3.13 (`main.tex`, lines 344–364):
  `IsALocallyClosed.inter_isELocallyClosed`.
- Section 3, Theorem 3.14 (`\label{t3}`, `main.tex`, lines 368–381):
  `IsALocallyClosed.exists_isAClosed_disjoint`.
- Section 3, Theorem 3.17 (`main.tex`, lines 393–408):
  `exists_isAOpen_isAClosed_between`.
- Section 3, Theorem 3.21 (`\label{elck}`, `main.tex`, lines 451–515):
  `isALocallyClosed_tfae`, `isALocallyClosed_iff_exists_isAOpen_inter_aClosure`,
  `isALocallyClosed_iff_isAClosed_sdiff`, `isALocallyClosed_iff_isAOpen_union_compl`,
  `isALocallyClosed_iff_subset_aInterior`.
- Section 3, Corollary 3.22 (`\label{alo}`, `main.tex`, lines 517–524):
  `isALocallyOpen_tfae`, `isALocallyOpen_iff_exists_isAClosed_union_aInterior`,
  `isALocallyOpen_iff_isAOpen_compl_union`, `isALocallyOpen_iff_isAClosed_sdiff`,
  `isALocallyOpen_iff_aClosure_sdiff_subset`.
- Section 3, Theorem 3.23 (`main.tex`, lines 526–544):
  `exists_isALocallyClosed_between`.

## Formalization Notes

- Duplicate theorem statement: Theorem 3.11 (`main.tex`, lines 279–282) and Theorem 3.18
  (`main.tex`, lines 415–419) state and prove the same binary intersection theorem for
  $a$-locally closed subsets. Both are represented by `IsALocallyClosed.inter`.
- Union vs. intersection in Lemma 3.12(b): Lemma 3.12(b) (`main.tex`, line 301) states
  $A \cap B \in eC(X)$ for $A \in aC(X)$ and $B \in eC(X)$, whereas its proof (`main.tex`,
  lines 338–341) applies De Morgan's law to Lemma 3.12(a) and concludes $A \cup B \in eC(X)$,
  while Theorem 3.13 (`main.tex`, line 355) invokes Lemma 3.12 for $V_1 \cap V_2 \in eC(X)$
  (which also holds because $aC(X) \subseteq eC(X)$ and $eC(X)$ is closed under binary
  intersections). We formalize both `isEClosed_union_of_isAClosed` and
  `isEClosed_inter_of_isAClosed`.
- Complement and openness typo in Corollary 3.22(c): Corollary 3.22(c) (`main.tex`, line 521)
  writes `$(\setminus A) \cup a\text{-}int(A)$ is $a$-closed`, omitting `$X$` in `$X \setminus A$`
  and miswriting `$a$-closed` for `$a$-open` (since it is the complement of
  $a\text{-}\mathrm{cl}(X \setminus A) \setminus (X \setminus A)$ from Theorem 3.21(d)). We
  formalize the mathematically sound equivalence with `IsAOpen (Aᶜ ∪ aInterior A)`.
-/

public section

namespace Papers.arxiv_2408_03169

open Set TopologicalSpace

section StabilityProperties

variable {X : Type*} [TopologicalSpace X]

/-- The intersection of two $a$-locally closed subsets of a topological space is $a$-locally
closed. -/
theorem IsALocallyClosed.inter {A B : Set X} (hA : IsALocallyClosed A) (hB : IsALocallyClosed B) :
    IsALocallyClosed (A ∩ B) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, rfl⟩ := hA
  obtain ⟨U₂, V₂, hU₂, hV₂, rfl⟩ := hB
  refine ⟨U₁ ∩ U₂, V₁ ∩ V₂, hU₁.inter hU₂, hV₁.inter hV₂, ?_⟩
  exact inter_inter_inter_comm U₁ V₁ U₂ V₂

/-- The intersection of an $a$-open subset and an $e$-open subset is $e$-open. -/
theorem isEOpen_inter_of_isAOpen {A B : Set X} (hA : IsAOpen A) (hB : IsEOpen B) :
    IsEOpen (A ∩ B) :=
  hA.inter_isEOpen hB

/-- The union of an $a$-closed subset and an $e$-closed subset is $e$-closed. -/
theorem isEClosed_union_of_isAClosed {A B : Set X} (hA : IsAClosed A) (hB : IsEClosed B) :
    IsEClosed (A ∪ B) :=
  hA.union_isEClosed hB

/-- The intersection of an $a$-closed subset and an $e$-closed subset is $e$-closed. -/
theorem isEClosed_inter_of_isAClosed {A B : Set X} (hA : IsAClosed A) (hB : IsEClosed B) :
    IsEClosed (A ∩ B) :=
  hA.inter_isEClosed hB

/-- The intersection of an $a$-locally closed subset and an $e$-locally closed subset is
$e$-locally closed. -/
theorem IsALocallyClosed.inter_isELocallyClosed {A B : Set X}
    (hA : IsALocallyClosed A) (hB : IsELocallyClosed B) :
    IsELocallyClosed (A ∩ B) := by
  obtain ⟨U₁, V₁, hU₁, hV₁, rfl⟩ := hA
  obtain ⟨U₂, V₂, hU₂, hV₂, rfl⟩ := hB
  refine ⟨U₁ ∩ U₂, V₁ ∩ V₂, isEOpen_inter_of_isAOpen hU₁ hU₂,
    isEClosed_inter_of_isAClosed hV₁ hV₂, ?_⟩
  exact inter_inter_inter_comm U₁ V₁ U₂ V₂

/-- Every $a$-locally closed subset $A \subseteq X$ is disjoint from some $a$-closed subset $F$
(explicitly $F = V \setminus U$ when $A = U \cap V$ with $U$ $a$-open and $V$ $a$-closed). -/
theorem IsALocallyClosed.exists_isAClosed_disjoint {A : Set X} (hA : IsALocallyClosed A) :
    ∃ F : Set X, IsAClosed F ∧ Disjoint A F := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hA
  refine ⟨V \ U, ?_, ?_⟩
  · rw [sdiff_eq]
    exact hV.inter (isAClosed_compl_iff.mpr hU)
  · rw [disjoint_left]
    intro x hxUV hxVU
    exact hxVU.2 hxUV.1

/-- Given an $a$-open subset $P$ and an $a$-closed subset $Q$, there exist an $a$-open subset $E$
and an $a$-closed subset $F$ such that $P \cap Q \subseteq F$ and $E \subseteq P \cup Q$. -/
theorem exists_isAOpen_isAClosed_between {P Q : Set X} (hP : IsAOpen P) (hQ : IsAClosed Q) :
    ∃ E F : Set X, IsAOpen E ∧ IsAClosed F ∧ P ∩ Q ⊆ F ∧ E ⊆ P ∪ Q := by
  refine ⟨P ∪ aInterior Q, Q ∩ aClosure P, hP.union isAOpen_aInterior,
    hQ.inter isAClosed_aClosure, ?_, ?_⟩
  · intro x ⟨hxP, hxQ⟩
    exact ⟨hxQ, subset_aClosure hxP⟩
  · exact union_subset_union_right P aInterior_subset

end StabilityProperties

section Characterizations

variable {X : Type*} [TopologicalSpace X]

private theorem isALocallyClosed_imp_exists_isAOpen_inter_aClosure {A : Set X}
    (hA : IsALocallyClosed A) :
    ∃ P : Set X, IsAOpen P ∧ A = P ∩ aClosure A := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := hA
  have hcl : aClosure (P ∩ Q) ⊆ Q := aClosure_minimal inter_subset_right hQ
  refine ⟨P, hP, Subset.antisymm ?_ ?_⟩
  · exact subset_inter inter_subset_left subset_aClosure
  · exact inter_subset_inter_right P hcl

private theorem exists_isAOpen_inter_aClosure_imp_isAClosed_sdiff {A : Set X}
    (h : ∃ P : Set X, IsAOpen P ∧ A = P ∩ aClosure A) :
    IsAClosed (aClosure A \ A) := by
  obtain ⟨P, hP, hAP⟩ := h
  have hdiff : aClosure A \ A = aClosure A ∩ Pᶜ := by
    conv_lhs => rhs; rw [hAP]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  rw [hdiff]
  exact isAClosed_aClosure.inter (isAClosed_compl_iff.mpr hP)

private theorem isAClosed_sdiff_imp_isAOpen_union_compl {A : Set X}
    (h : IsAClosed (aClosure A \ A)) :
    IsAOpen (A ∪ (aClosure A)ᶜ) := by
  have hcompl : (aClosure A \ A)ᶜ = A ∪ (aClosure A)ᶜ := by
    rw [sdiff_eq, compl_inter, compl_compl, union_comm]
  rw [← hcompl]
  exact isAClosed_iff.mp h

private theorem isAOpen_union_compl_imp_subset_aInterior {A : Set X}
    (h : IsAOpen (A ∪ (aClosure A)ᶜ)) :
    A ⊆ aInterior (A ∪ (aClosure A)ᶜ) := by
  rw [h.aInterior_eq]
  exact subset_union_left

private theorem subset_aInterior_imp_isALocallyClosed {A : Set X}
    (h : A ⊆ aInterior (A ∪ (aClosure A)ᶜ)) :
    IsALocallyClosed A := by
  refine ⟨aInterior (A ∪ (aClosure A)ᶜ), aClosure A,
    isAOpen_aInterior, isAClosed_aClosure, Subset.antisymm ?_ ?_⟩
  · exact subset_inter h subset_aClosure
  · calc
      aInterior (A ∪ (aClosure A)ᶜ) ∩ aClosure A
          ⊆ (A ∪ (aClosure A)ᶜ) ∩ aClosure A := inter_subset_inter_left _ aInterior_subset
      _ = (A ∩ aClosure A) ∪ ((aClosure A)ᶜ ∩ aClosure A) := union_inter_distrib_right _ _ _
      _ = A ∩ aClosure A := by rw [compl_inter_self, union_empty]
      _ ⊆ A := inter_subset_left

/-- Five equivalent characterizations of an $a$-locally closed subset $A \subseteq X$:
1. $A$ is $a$-locally closed;
2. $A = P \cap a\text{-}\mathrm{cl}(A)$ for some $a$-open subset $P$;
3. $a\text{-}\mathrm{cl}(A) \setminus A$ is $a$-closed;
4. $A \cup (a\text{-}\mathrm{cl}(A))^c$ is $a$-open;
5. $A \subseteq a\text{-}\mathrm{int}(A \cup (a\text{-}\mathrm{cl}(A))^c)$. -/
theorem isALocallyClosed_tfae (A : Set X) :
    List.TFAE
      [IsALocallyClosed A,
       ∃ P : Set X, IsAOpen P ∧ A = P ∩ aClosure A,
       IsAClosed (aClosure A \ A),
       IsAOpen (A ∪ (aClosure A)ᶜ),
       A ⊆ aInterior (A ∪ (aClosure A)ᶜ)] := by
  tfae_have 1 → 2 := isALocallyClosed_imp_exists_isAOpen_inter_aClosure
  tfae_have 2 → 3 := exists_isAOpen_inter_aClosure_imp_isAClosed_sdiff
  tfae_have 3 → 4 := isAClosed_sdiff_imp_isAOpen_union_compl
  tfae_have 4 → 5 := isAOpen_union_compl_imp_subset_aInterior
  tfae_have 5 → 1 := subset_aInterior_imp_isALocallyClosed
  tfae_finish

/-- A subset $A \subseteq X$ is $a$-locally closed if and only if
$A = P \cap a\text{-}\mathrm{cl}(A)$ for some $a$-open subset $P$. -/
theorem isALocallyClosed_iff_exists_isAOpen_inter_aClosure {A : Set X} :
    IsALocallyClosed A ↔ ∃ P : Set X, IsAOpen P ∧ A = P ∩ aClosure A :=
  (isALocallyClosed_tfae A).out 1 2

/-- A subset $A \subseteq X$ is $a$-locally closed if and only if
$a\text{-}\mathrm{cl}(A) \setminus A$ is $a$-closed. -/
theorem isALocallyClosed_iff_isAClosed_sdiff {A : Set X} :
    IsALocallyClosed A ↔ IsAClosed (aClosure A \ A) :=
  (isALocallyClosed_tfae A).out 1 3

/-- A subset $A \subseteq X$ is $a$-locally closed if and only if
$A \cup (a\text{-}\mathrm{cl}(A))^c$ is $a$-open. -/
theorem isALocallyClosed_iff_isAOpen_union_compl {A : Set X} :
    IsALocallyClosed A ↔ IsAOpen (A ∪ (aClosure A)ᶜ) :=
  (isALocallyClosed_tfae A).out 1 4

/-- A subset $A \subseteq X$ is $a$-locally closed if and only if
$A \subseteq a\text{-}\mathrm{int}(A \cup (a\text{-}\mathrm{cl}(A))^c)$. -/
theorem isALocallyClosed_iff_subset_aInterior {A : Set X} :
    IsALocallyClosed A ↔ A ⊆ aInterior (A ∪ (aClosure A)ᶜ) :=
  (isALocallyClosed_tfae A).out 1 5

private theorem exists_isAOpen_inter_aClosure_compl_iff {A : Set X} :
    (∃ P : Set X, IsAOpen P ∧ Aᶜ = P ∩ aClosure Aᶜ) ↔
      (∃ Q : Set X, IsAClosed Q ∧ A = Q ∪ aInterior A) := by
  constructor
  · rintro ⟨P, hP, hAP⟩
    refine ⟨Pᶜ, isAClosed_compl_iff.mpr hP, ?_⟩
    have hcomp := congrArg compl hAP
    rw [compl_compl, compl_inter, aClosure_compl, compl_compl] at hcomp
    exact hcomp
  · rintro ⟨Q, hQ, hAQ⟩
    refine ⟨Qᶜ, isAClosed_iff.mp hQ, ?_⟩
    have hcomp := congrArg compl hAQ
    rw [compl_union, ← aClosure_compl] at hcomp
    exact hcomp

private theorem isAClosed_sdiff_compl_iff {A : Set X} :
    IsAClosed (aClosure Aᶜ \ Aᶜ) ↔ IsAClosed (A \ aInterior A) := by
  have hset : aClosure Aᶜ \ Aᶜ = A \ aInterior A := by
    rw [sdiff_eq, aClosure_compl, compl_compl, inter_comm, sdiff_eq]
  rw [hset]

private theorem isAOpen_union_compl_compl_iff {A : Set X} :
    IsAOpen (Aᶜ ∪ (aClosure Aᶜ)ᶜ) ↔ IsAOpen (Aᶜ ∪ aInterior A) := by
  rw [aClosure_compl, compl_compl]

private theorem subset_aInterior_compl_iff {A : Set X} :
    Aᶜ ⊆ aInterior (Aᶜ ∪ (aClosure Aᶜ)ᶜ) ↔ aClosure (A \ aInterior A) ⊆ A := by
  have hset : Aᶜ ∪ (aClosure Aᶜ)ᶜ = (A \ aInterior A)ᶜ := by
    rw [aClosure_compl, compl_compl, sdiff_eq, compl_inter, compl_compl]
  rw [hset, aInterior_compl, compl_subset_compl]

/-- Five equivalent characterizations of an $a$-locally open subset $A \subseteq X$:
1. $A$ is $a$-locally open;
2. $A = Q \cup a\text{-}\mathrm{int}(A)$ for some $a$-closed subset $Q$;
3. $A^c \cup a\text{-}\mathrm{int}(A)$ is $a$-open;
4. $A \setminus a\text{-}\mathrm{int}(A)$ is $a$-closed;
5. $a\text{-}\mathrm{cl}(A \setminus a\text{-}\mathrm{int}(A)) \subseteq A$. -/
theorem isALocallyOpen_tfae (A : Set X) :
    List.TFAE
      [IsALocallyOpen A,
       ∃ Q : Set X, IsAClosed Q ∧ A = Q ∪ aInterior A,
       IsAOpen (Aᶜ ∪ aInterior A),
       IsAClosed (A \ aInterior A),
       aClosure (A \ aInterior A) ⊆ A] := by
  have h := isALocallyClosed_tfae Aᶜ
  tfae_have 1 ↔ 2 :=
    isALocallyOpen_iff.trans ((h.out 1 2).trans exists_isAOpen_inter_aClosure_compl_iff)
  tfae_have 1 ↔ 3 :=
    isALocallyOpen_iff.trans ((h.out 1 4).trans isAOpen_union_compl_compl_iff)
  tfae_have 1 ↔ 4 :=
    isALocallyOpen_iff.trans ((h.out 1 3).trans isAClosed_sdiff_compl_iff)
  tfae_have 1 ↔ 5 :=
    isALocallyOpen_iff.trans ((h.out 1 5).trans subset_aInterior_compl_iff)
  tfae_finish

/-- A subset $A \subseteq X$ is $a$-locally open if and only if
$A = Q \cup a\text{-}\mathrm{int}(A)$ for some $a$-closed subset $Q$. -/
theorem isALocallyOpen_iff_exists_isAClosed_union_aInterior {A : Set X} :
    IsALocallyOpen A ↔ ∃ Q : Set X, IsAClosed Q ∧ A = Q ∪ aInterior A :=
  (isALocallyOpen_tfae A).out 1 2

/-- A subset $A \subseteq X$ is $a$-locally open if and only if
$A^c \cup a\text{-}\mathrm{int}(A)$ is $a$-open. -/
theorem isALocallyOpen_iff_isAOpen_compl_union {A : Set X} :
    IsALocallyOpen A ↔ IsAOpen (Aᶜ ∪ aInterior A) :=
  (isALocallyOpen_tfae A).out 1 3

/-- A subset $A \subseteq X$ is $a$-locally open if and only if
$A \setminus a\text{-}\mathrm{int}(A)$ is $a$-closed. -/
theorem isALocallyOpen_iff_isAClosed_sdiff {A : Set X} :
    IsALocallyOpen A ↔ IsAClosed (A \ aInterior A) :=
  (isALocallyOpen_tfae A).out 1 4

/-- A subset $A \subseteq X$ is $a$-locally open if and only if
$a\text{-}\mathrm{cl}(A \setminus a\text{-}\mathrm{int}(A)) \subseteq A$. -/
theorem isALocallyOpen_iff_aClosure_sdiff_subset {A : Set X} :
    IsALocallyOpen A ↔ aClosure (A \ aInterior A) ⊆ A :=
  (isALocallyOpen_tfae A).out 1 5

/-- If $W \subseteq H \subseteq X$ and $H$ is $a$-locally closed, then there exists an $a$-locally
closed subset $K \subseteq X$ such that $W \subseteq K \subseteq H$. -/
theorem exists_isALocallyClosed_between {W H : Set X} (hWH : W ⊆ H) (hH : IsALocallyClosed H) :
    ∃ K : Set X, IsALocallyClosed K ∧ W ⊆ K ∧ K ⊆ H := by
  obtain ⟨P, hP, hHP⟩ := isALocallyClosed_iff_exists_isAOpen_inter_aClosure.mp hH
  have hWP : W ⊆ P := hWH.trans (hHP ▸ inter_subset_left)
  refine ⟨P ∩ aClosure W, ⟨P, aClosure W, hP, isAClosed_aClosure, rfl⟩, ?_, ?_⟩
  · exact subset_inter hWP subset_aClosure
  · rw [hHP]
    exact inter_subset_inter_right P (aClosure_mono hWH)

end Characterizations

end Papers.arxiv_2408_03169
