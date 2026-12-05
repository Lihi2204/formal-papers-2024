module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.MeshExamples

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# The BiSC Pattern-Discovery Algorithm and Main Correctness Theorems

Formalization in Lean under standard Lean axioms of the two-stage `BiSC` mesh-pattern learning
algorithm (`Mine` and `Gen`), its fast kernel-primitive `Bool`/`List` execution engine, its
soundness and completeness theorems on general and classical pattern avoidance sets, and sharp
boundary analysis for classical pattern classes when the pattern search bound exceeds the input
permutation bound.

## Main declarations

- **Stage 1 (`Mine`)**: `rawOccShadings`, `maximalShadings`, `insertMaximalShading`,
  `foldl_insertMaximalShading_eq_maximalShadings`, `mineShadings`, `mine`,
  `exists_mineShading_superset`, `setRestrictLe`,
  `notMem_and_mineShadings_eq_singleton_univ_of_classical`.
- **Stage 2 (`Gen`) and `BiSC`**: `allGridBoxesList`, `IsMinForbiddenShading`, `minForbiddenList`,
  `mem_minForbiddenList_iff`, `minForbiddenShadings`, `genForb`, `mem_genForb_iff_unpruned`,
  `bisc`, `biscOnSet`, `biscGroupsList`, `biscList`, `biscPredList`, `biscList_toFinset_eq_bisc`,
  `biscOnSet_eq_biscPredList_toFinset`.
- **Main correctness and classical boundary analysis**: `subset_avoidsLe_biscOnSet`,
  `eq_avoidsLe_biscOnSet_of_len_le`, `eq_avoidsLe_biscOnSet_of_finite_basis`,
  `isClassicalMesh_of_mem_biscOnSet_of_classical`, `eq_avoidsLe_biscOnSet_of_classical`,
  `biscOnSet_classical_perm21_counterexample`, `biscOnSet_classical_perm231_counterexample`,
  `eq_avoidsSet_biscOnSet_of_classical`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`):
- Section 2.1, `\label{lemma:steincl}` (lines 334–412):
  `mineShadings`, `mine`, `exists_mineShading_superset`,
  `notMem_and_mineShadings_eq_singleton_univ_of_classical`.
- Section 2.1, `\label{thm:classical}`
  (lines 417–492): `minForbiddenList`, `genForb`, `bisc`, `biscOnSet`,
  `subset_avoidsLe_biscOnSet`, `eq_avoidsLe_biscOnSet_of_finite_basis`,
  `isClassicalMesh_of_mem_biscOnSet_of_classical`, `eq_avoidsSet_biscOnSet_of_classical`.

## Formalization Notes

In `bisc_subm.tex` (`arXiv:2411.17778v1`,
lines 487–489), the second sentence states `A = Av(BiSC(A_{≤ n}, m))` for any `n, m ≥ k` when the
longest patterns in `P` have length `k`. When `m > n ≥ k`, permutations in `A` of length in
`[n + 1, m]` have no occurrences in `A_{≤ n}` and are output unshaded by `BiSC(A_{≤ n}, m)`.
Counterexamples are proved on `P = {21}` (`k = n = 2, m = 3`) and `P = {231}` (`k = n = 3, m = 4`),
together with `A_{≤ n} = Av(BiSC(A_{≤ n}, m))_{≤ n}` for all `n, m ≥ k` and
`A = Av(BiSC(A_{≤ n}, m))` whenever `n ≥ m ≥ k`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

/-! ### 1. Stage 1 (`Mine`), Maximal Allowed Shadings, and Classical-Class Lemmas -/

/-- Raw maximal occurrence shadings of a classical pattern `p` (when `p.len ≤ m`) across `A`. -/
def rawOccShadings (A : Finset FinPerm) (m : ℕ) (p : FinPerm) :
    Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1))) :=
  if p.len ≤ m then
    A.biUnion fun π ↦
      ((orderEmbeddings p.len π.len).filter (fun e ↦ π.subpermAt e = p)).image (maxShading π)
  else ∅

@[simp, grind =] theorem mem_rawOccShadings {A : Finset FinPerm} {m : ℕ} {p : FinPerm}
    {R : Finset (Fin (p.len + 1) × Fin (p.len + 1))} :
    R ∈ rawOccShadings A m p ↔
      p.len ≤ m ∧ ∃ π ∈ A, ∃ e : Fin p.len ↪o Fin π.len,
        π.subpermAt e = p ∧ maxShading π e = R := by
  dsimp only [rawOccShadings]; split_ifs with hm
  · simp only [hm, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, mem_orderEmbeddings,
      true_and]
  · simp [hm]

/-- Keep the inclusion-maximal shadings in a finite family `S`. -/
def maximalShadings {k : ℕ} (S : Finset (Finset (Fin (k + 1) × Fin (k + 1)))) :
    Finset (Finset (Fin (k + 1) × Fin (k + 1))) :=
  S.filter fun R ↦ ∀ T ∈ S, R ⊆ T → R = T

@[simp, grind =] theorem mem_maximalShadings {k : ℕ}
    {S : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    {R : Finset (Fin (k + 1) × Fin (k + 1))} :
    R ∈ maximalShadings S ↔ R ∈ S ∧ ∀ T ∈ S, R ⊆ T → R = T := Finset.mem_filter

/-- Every shading in `S` is contained in an inclusion-maximal shading in `maximalShadings S`. -/
theorem exists_maximalShading_superset {k : ℕ}
    {S : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    {R : Finset (Fin (k + 1) × Fin (k + 1))} (hR : R ∈ S) :
    ∃ R' ∈ maximalShadings S, R ⊆ R' := by
  obtain ⟨R', hR'U, hmax⟩ := Finset.exists_max_image (S.filter (R ⊆ ·)) Finset.card
    ⟨R, Finset.mem_filter.mpr ⟨hR, Finset.Subset.refl R⟩⟩
  rcases Finset.mem_filter.mp hR'U with ⟨hR'S, hRR'⟩
  refine ⟨R', mem_maximalShadings.mpr ⟨hR'S, fun T hTS hR'T ↦ ?_⟩, hRR'⟩
  exact Finset.eq_of_subset_of_card_le hR'T (hmax T (Finset.mem_filter.mpr ⟨hTS, hRR'.trans hR'T⟩))

private lemma maximalShadings_eq_of_subset_of_cofinal {k : ℕ}
    {M S : Finset (Finset (Fin (k + 1) × Fin (k + 1)))} (hMS : M ⊆ S)
    (hcof : ∀ X ∈ S, ∃ Y ∈ M, X ⊆ Y) : maximalShadings M = maximalShadings S := by
  ext R; simp only [mem_maximalShadings]
  refine ⟨fun ⟨hRM, hmax⟩ ↦ ⟨hMS hRM, fun T hTS hRT ↦ ?_⟩, fun ⟨hRS, hmax⟩ ↦ ?_⟩
  · obtain ⟨Y, hYM, hTY⟩ := hcof T hTS
    exact Finset.Subset.antisymm hRT (hmax Y hYM (hRT.trans hTY) ▸ hTY)
  · obtain ⟨Y, hYM, hRY⟩ := hcof R hRS
    exact ⟨hmax Y (hMS hYM) hRY ▸ hYM, fun T hTM hRT ↦ hmax T (hMS hTM) hRT⟩

private lemma maximalShadings_union_left {k : ℕ}
    (A B : Finset (Finset (Fin (k + 1) × Fin (k + 1)))) :
    maximalShadings (maximalShadings A ∪ B) = maximalShadings (A ∪ B) := by
  refine maximalShadings_eq_of_subset_of_cofinal
    (Finset.union_subset_union_left fun _ h ↦ (mem_maximalShadings.mp h).1) fun X hX ↦ ?_
  rcases Finset.mem_union.mp hX with hXA | hXB
  · obtain ⟨Y, hY, hXY⟩ := exists_maximalShading_superset hXA
    exact ⟨Y, Finset.mem_union_left _ hY, hXY⟩
  · exact ⟨X, Finset.mem_union_right _ hXB, Finset.Subset.refl X⟩

/-- Imperative single-step update of `sh`, adding `R` and removing subsets of `R` whenever `R` is
not contained in any member of `sh`. -/
def insertMaximalShading {k : ℕ} (sh : Finset (Finset (Fin (k + 1) × Fin (k + 1))))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) : Finset (Finset (Fin (k + 1) × Fin (k + 1))) :=
  if ∀ T ∈ sh, ¬ R ⊆ T then insert R (sh.filter (fun T ↦ ¬ T ⊆ R)) else sh

private lemma foldl_insertMaximalShading_invariants {k : ℕ}
    (L : List (Finset (Fin (k + 1) × Fin (k + 1)))) :
    (L.foldl insertMaximalShading ∅ ⊆ L.toFinset) ∧
      (∀ A ∈ L.foldl insertMaximalShading ∅,
        ∀ B ∈ L.foldl insertMaximalShading ∅, A ⊆ B → A = B) ∧
      (∀ X ∈ L.toFinset, ∃ T ∈ L.foldl insertMaximalShading ∅, X ⊆ T) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton prev R ih =>
    rcases ih with ⟨hsub, hanti, hcof⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton]
    set sh := prev.foldl insertMaximalShading ∅
    dsimp only [insertMaximalShading]; split_ifs with hnot
    · refine ⟨fun X hX ↦ ?_, fun A hA B hB hAB ↦ ?_, fun X hX ↦ ?_⟩
      · rcases Finset.mem_insert.mp hX with hXR | hXf
        · rw [hXR]; exact Finset.mem_insert_self R _
        · exact Finset.mem_insert_of_mem (hsub (Finset.mem_filter.mp hXf).1)
      · rcases Finset.mem_insert.mp hA with hAR | hAf <;>
          rcases Finset.mem_insert.mp hB with hBR | hBf
        · exact hAR.trans hBR.symm
        · rw [hAR] at hAB; exact absurd hAB (hnot B (Finset.mem_filter.mp hBf).1)
        · rw [hBR] at hAB; exact absurd hAB (Finset.mem_filter.mp hAf).2
        · exact hanti A (Finset.mem_filter.mp hAf).1 B (Finset.mem_filter.mp hBf).1 hAB
      · rcases Finset.mem_insert.mp hX with hXR | hXp
        · rw [hXR]; exact ⟨R, Finset.mem_insert_self R _, Finset.Subset.refl R⟩
        · obtain ⟨T₀, hT₀, hXT₀⟩ := hcof X hXp
          by_cases hT₀R : T₀ ⊆ R
          · exact ⟨R, Finset.mem_insert_self R _, hXT₀.trans hT₀R⟩
          · exact ⟨T₀, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hT₀, hT₀R⟩), hXT₀⟩
    · push Not at hnot; rcases hnot with ⟨T₀, hT₀, hRT₀⟩
      refine ⟨hsub.trans (Finset.subset_insert R _), hanti, fun X hX ↦ ?_⟩
      rcases Finset.mem_insert.mp hX with hXR | hXp
      · rw [hXR]; exact ⟨T₀, hT₀, hRT₀⟩
      · exact hcof X hXp

/-- Folding `insertMaximalShading` over any list `L` yields `maximalShadings L.toFinset`. -/
theorem foldl_insertMaximalShading_eq_maximalShadings {k : ℕ}
    (L : List (Finset (Fin (k + 1) × Fin (k + 1)))) :
    L.foldl insertMaximalShading ∅ = maximalShadings L.toFinset := by
  rcases foldl_insertMaximalShading_invariants L with ⟨hsub, hanti, hcof⟩
  rw [← maximalShadings_eq_of_subset_of_cofinal hsub hcof]
  ext R; simp only [mem_maximalShadings]
  exact ⟨fun hR ↦ ⟨hR, fun T hT hRT ↦ hanti R hR T hT hRT⟩, fun ⟨hR, _⟩ ↦ hR⟩

/-- The maximal allowed shadings `sh_p` computed by `Mine(A, m)` for a classical pattern `p`. -/
def mineShadings (A : Finset FinPerm) (m : ℕ) (p : FinPerm) :
    Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1))) :=
  maximalShadings (rawOccShadings A m p)

/-- Stage 1 (`Mine`): pairs `(p, sh_p)` for all classical patterns `p` of length at most `m`. -/
def mine (A : Finset FinPerm) (m : ℕ) :
    Finset (Σ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))) :=
  (permsLe m).map ⟨fun p ↦ ⟨p, mineShadings A m p⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩

@[simp, grind =] theorem mem_mine {A : Finset FinPerm} {m : ℕ}
    {entry : Σ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))} :
    entry ∈ mine A m ↔ entry.1.len ≤ m ∧ entry.2 = mineShadings A m entry.1 := by
  rcases entry with ⟨p, sh⟩; simp only [mine, Finset.mem_map, mem_permsLe]
  refine ⟨fun ⟨q, hqm, hEq⟩ ↦ ?_, fun ⟨hpm, hEq⟩ ↦ ⟨p, hpm, Sigma.ext rfl (heq_of_eq hEq.symm)⟩⟩
  cases hEq; exact ⟨hqm, rfl⟩

/-- Every shading `R' ∈ mineShadings A m p` has `p.len ≤ m` and occurs as `(p, R')` in `A`. -/
theorem containsMesh_of_mem_mineShadings {A : Finset FinPerm} {m : ℕ} {p : FinPerm}
    {R' : Finset (Fin (p.len + 1) × Fin (p.len + 1))} (hR' : R' ∈ mineShadings A m p) :
    p.len ≤ m ∧ ∃ π ∈ A, ContainsMesh π ⟨p, R'⟩ := by
  rcases (mem_maximalShadings.mp hR').1 |> mem_rawOccShadings.mp with ⟨hm, π, hπ, e, hsub, rfl⟩
  exact ⟨hm, π, hπ, e, isMeshOccurrence_iff_subset_maxShading.mpr ⟨hsub, Finset.Subset.refl _⟩⟩

/-- Every mesh pattern `(p, R)` of length `≤ m` occurring in `A` is extended by a superset shading
`R' ∈ mineShadings A m p` (`R ⊆ R'`). -/
theorem exists_mineShading_superset {A : Finset FinPerm} {m : ℕ} {mp : MeshPattern}
    (hm : mp.patt.len ≤ m) (hocc : ∃ π ∈ A, ContainsMesh π mp) :
    ∃ R' ∈ mineShadings A m mp.patt, mp.shading ⊆ R' := by
  rcases hocc with ⟨π, hπ, hcm⟩
  rcases exists_maxShading_superset_of_containsMesh hcm with ⟨e, hsub, hRsub, _⟩
  obtain ⟨R', hR', hmaxSub⟩ :=
    exists_maximalShading_superset (mem_rawOccShadings.mpr ⟨hm, π, hπ, e, hsub, rfl⟩)
  exact ⟨R', hR', hRsub.trans hmaxSub⟩

/-- Characterization of when `mineShadings A m p` is nonempty. -/
theorem mineShadings_nonempty_iff {A : Finset FinPerm} {m : ℕ} {p : FinPerm} :
    (mineShadings A m p).Nonempty ↔ p.len ≤ m ∧ ∃ π ∈ A, ContainsClassical π p := by
  refine ⟨fun ⟨R', hR'⟩ ↦ ?_, fun ⟨hm, π, hπ, e, hsub⟩ ↦ ?_⟩
  · rcases containsMesh_of_mem_mineShadings hR' with ⟨hm, π, hπ, e, hocc⟩
    exact ⟨hm, π, hπ, e, hocc.1⟩
  · obtain ⟨R', hR', _⟩ := exists_mineShading_superset (mp := classicalMesh p) hm
      ⟨π, hπ, containsMesh_classicalMesh_iff.mpr ⟨e, hsub⟩⟩
    exact ⟨R', hR'⟩

/-- Patterns `p` avoiding occurrence in `A` have `mineShadings A m p = ∅`. -/
theorem mineShadings_eq_empty_of_avoidsClassical {A : Finset FinPerm} {m : ℕ} {p : FinPerm}
    (hav : ∀ π ∈ A, AvoidsClassical π p) : mineShadings A m p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro R hR
  rcases mineShadings_nonempty_iff.mp ⟨R, hR⟩ with ⟨_, π, hπ, hc⟩; exact hav π hπ hc

/-- Finite restriction `A_{≤ n}` as a `Finset FinPerm` for any `A : Set FinPerm`. -/
noncomputable def setRestrictLe (A : Set FinPerm) (n : ℕ) : Finset FinPerm := by
  classical exact (permsLe n).filter (· ∈ A)

@[simp, grind =] theorem mem_setRestrictLe {A : Set FinPerm} {n : ℕ} {π : FinPerm} :
    π ∈ setRestrictLe A n ↔ π ∈ A ∧ π.len ≤ n := by classical simp [setRestrictLe, and_comm]

/-- If `A = avoidsSet (classicalMesh '' P)` and `mineShadings (setRestrictLe A n) m q` is nonempty,
then `q ∉ P` and `mineShadings` contains only the full shading `Finset.univ`. -/
theorem notMem_and_mineShadings_eq_singleton_univ_of_classical
    {P : Set FinPerm} {n m : ℕ} {q : FinPerm}
    (hne : (mineShadings (setRestrictLe (avoidsSet (classicalMesh '' P)) n) m q).Nonempty) :
    q ∉ P ∧
      mineShadings (setRestrictLe (avoidsSet (classicalMesh '' P)) n) m q = {Finset.univ} := by
  set A := avoidsSet (classicalMesh '' P)
  rcases mineShadings_nonempty_iff.mp hne with ⟨hqm, π, hπmem, hπq⟩
  rcases mem_setRestrictLe.mp hπmem with ⟨hπA, hπn⟩
  have hcl : IsPermutationClass A := ⟨classicalMesh '' P, fun _ ⟨_, _, h⟩ ↦ h ▸ rfl, rfl⟩
  have hqA : q ∈ A := isPermutationClass_iff_hereditary.mp hcl hπA hπq
  have hqn : q.len ≤ n := (ContainsClassical.len_le hπq).trans hπn
  have hq_notP : q ∉ P := fun hqP ↦
    hqA (classicalMesh q) ⟨q, hqP, rfl⟩
      (containsMesh_classicalMesh_iff.mpr (ContainsClassical.refl q))
  have huniv_raw : Finset.univ ∈ rawOccShadings (setRestrictLe A n) m q :=
    mem_rawOccShadings.mpr ⟨hqm, q, mem_setRestrictLe.mpr ⟨hqA, hqn⟩, FinPerm.reflEmb q.len,
      subpermAt_refl q, maxShading_refl q⟩
  refine ⟨hq_notP, Finset.ext fun R ↦ ?_⟩
  simp only [mineShadings, mem_maximalShadings, Finset.mem_singleton]
  exact ⟨fun ⟨_, hmax⟩ ↦ hmax Finset.univ huniv_raw (Finset.subset_univ R),
    fun hEq ↦ hEq ▸ ⟨huniv_raw, fun T _ hsub ↦ Finset.Subset.antisymm hsub (Finset.subset_univ T)⟩⟩

/-! ### 2. Stage 2 (`Gen`), Fast Minimal Forbidden Shadings, and `BiSC` -/

/-- Canonical list of all `(k + 1) × (k + 1)` grid boxes in `Fin (k + 1) × Fin (k + 1)`. -/
def allGridBoxesList (k : ℕ) : List (Fin (k + 1) × Fin (k + 1)) :=
  (List.finRange (k + 1)).flatMap fun a ↦ (List.finRange (k + 1)).map (a, ·)

@[simp] theorem mem_allGridBoxesList {k : ℕ} (x : Fin (k + 1) × Fin (k + 1)) :
    x ∈ allGridBoxesList k := by rcases x with ⟨a, b⟩; simp [allGridBoxesList]

/-- `R` is an inclusion-minimal shading not contained in any allowed shading `T ∈ sh`. -/
def IsMinForbiddenShading {k : ℕ} (sh : Finset (Finset (Fin (k + 1) × Fin (k + 1))))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) : Prop :=
  (∀ T ∈ sh, ¬ R ⊆ T) ∧ ∀ R', R' ⊂ R → ∃ T ∈ sh, R' ⊆ T

/-- Definitional unfolding of `IsMinForbiddenShading`. -/
theorem isMinForbiddenShading_def {k : ℕ} (sh : Finset (Finset (Fin (k + 1) × Fin (k + 1))))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) :
    IsMinForbiddenShading sh R ↔ (∀ T ∈ sh, ¬ R ⊆ T) ∧ ∀ R', R' ⊂ R → ∃ T ∈ sh, R' ⊆ T := Iff.rfl

@[simp, grind =] theorem isMinForbiddenShading_iff {k : ℕ}
    {sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    {R : Finset (Fin (k + 1) × Fin (k + 1))} :
    IsMinForbiddenShading sh R ↔ (∀ T ∈ sh, ¬ R ⊆ T) ∧ ∀ R', R' ⊂ R → ∃ T ∈ sh, R' ⊆ T := Iff.rfl

/-- Keep the inclusion-minimal elements of a finite list of finsets. -/
def pruneMinList {α : Type*} [DecidableEq α] (L : List (Finset α)) : List (Finset α) :=
  L.dedup.filter fun R ↦ L.all fun R' ↦ decide (R' ⊆ R → R' = R)

private lemma mem_pruneMinList {α : Type*} [DecidableEq α] {L : List (Finset α)} {R : Finset α} :
    R ∈ pruneMinList L ↔ R ∈ L ∧ ∀ R' ∈ L, R' ⊆ R → R' = R := by
  simp only [pruneMinList, List.mem_filter, List.mem_dedup, List.all_eq_true, decide_eq_true_eq]

private lemma exists_pruneMinList_subset {α : Type*} [DecidableEq α] {L : List (Finset α)}
    {X : Finset α} (hX : X ∈ L) : ∃ R ∈ pruneMinList L, R ⊆ X := by
  obtain ⟨R, hRU, hmin⟩ := Finset.exists_min_image (L.toFinset.filter (· ⊆ X)) Finset.card
    ⟨X, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hX, Finset.Subset.refl X⟩⟩
  rcases Finset.mem_filter.mp hRU with ⟨hRL, hRX⟩
  refine ⟨R, mem_pruneMinList.mpr ⟨List.mem_toFinset.mp hRL, fun R' hR'L hR'R ↦ ?_⟩, hRX⟩
  exact Finset.eq_of_subset_of_card_le hR'R
    (hmin R' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hR'L, hR'R.trans hRX⟩))

/-- Single-constraint hitting-set branching step for `minForbiddenList`. -/
def expandHitting {k : ℕ} (H : List (Finset (Fin (k + 1) × Fin (k + 1))))
    (T : Finset (Fin (k + 1) × Fin (k + 1))) : List (Finset (Fin (k + 1) × Fin (k + 1))) :=
  let C := (allGridBoxesList k).filter (· ∉ T)
  pruneMinList <| H.flatMap fun R ↦ if R ⊆ T then C.map (insert · R) else [R]

/-- Computable iterative minimal-hitting-set algorithm returning minimal forbidden shadings. -/
def minForbiddenList {k : ℕ} (sh : List (Finset (Fin (k + 1) × Fin (k + 1)))) :
    List (Finset (Fin (k + 1) × Fin (k + 1))) := sh.foldl expandHitting [∅]

private lemma minForbiddenList_invariants {k : ℕ}
    (sh : List (Finset (Fin (k + 1) × Fin (k + 1)))) :
    (∀ A ∈ minForbiddenList sh, ∀ B ∈ minForbiddenList sh, A ⊆ B → A = B) ∧
      (∀ R ∈ minForbiddenList sh, ∀ T ∈ sh, ¬ R ⊆ T) ∧
      (∀ X : Finset (Fin (k + 1) × Fin (k + 1)),
        (∀ T ∈ sh, ¬ X ⊆ T) → ∃ R ∈ minForbiddenList sh, R ⊆ X) := by
  dsimp only [minForbiddenList]; induction sh using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun _ hA _ hB _ ↦ hA.trans hB.symm, fun X _ ↦ ⟨∅, rfl, Finset.empty_subset X⟩⟩
  | append_singleton prev T ih =>
    rcases ih with ⟨_, hsound, hcomp⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append,
      List.mem_singleton]
    set H := prev.foldl expandHitting [∅]
    let C := (allGridBoxesList k).filter (· ∉ T)
    let raw := H.flatMap fun R ↦ if R ⊆ T then C.map (insert · R) else [R]
    change (∀ A ∈ pruneMinList raw, ∀ B ∈ pruneMinList raw, A ⊆ B → A = B) ∧
      (∀ R ∈ pruneMinList raw, ∀ U, U ∈ prev ∨ U = T → ¬ R ⊆ U) ∧
      (∀ X, (∀ U, U ∈ prev ∨ U = T → ¬ X ⊆ U) → ∃ R ∈ pruneMinList raw, R ⊆ X)
    have hraw : ∀ Y ∈ raw, ∀ U, U ∈ prev ∨ U = T → ¬ Y ⊆ U := by
      intro Y hY U hU; rcases List.mem_flatMap.mp hY with ⟨R, hRH, hYR⟩
      split_ifs at hYR with hRT
      · rcases List.mem_map.mp hYR with ⟨x, hxC, rfl⟩
        have hxT : x ∉ T := by simpa [C] using (List.mem_filter.mp hxC).2
        exact hU.elim (fun hp hs ↦ hsound R hRH U hp ((Finset.subset_insert x R).trans hs))
          fun hEq hs ↦ hxT ((hEq ▸ hs) (Finset.mem_insert_self x R))
      · rw [List.mem_singleton.mp hYR]; exact hU.elim (hsound R hRH U) fun hEq ↦ hEq ▸ hRT
    refine ⟨fun A hA B hB hAB ↦ (mem_pruneMinList.mp hB).2 A (mem_pruneMinList.mp hA).1 hAB,
      fun R hR ↦ hraw R (mem_pruneMinList.mp hR).1, fun X hX ↦ ?_⟩
    obtain ⟨R, hRH, hRX⟩ := hcomp X (fun U hUp ↦ hX U (Or.inl hUp))
    have hmem_raw : ∃ Y ∈ raw, Y ⊆ X := by
      by_cases hRT : R ⊆ T
      · obtain ⟨x, hxX, hxT⟩ := Finset.not_subset.mp (hX T (Or.inr rfl))
        have hxC : x ∈ C := List.mem_filter.mpr ⟨mem_allGridBoxesList x, by simpa using hxT⟩
        refine ⟨insert x R, List.mem_flatMap.mpr ⟨R, hRH, ?_⟩, Finset.insert_subset hxX hRX⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hRT h]; exact List.mem_map.mpr ⟨x, hxC, rfl⟩
      · exact ⟨R, List.mem_flatMap.mpr ⟨R, hRH, by simp [hRT]⟩, hRX⟩
    rcases hmem_raw with ⟨Y, hYraw, hYX⟩
    obtain ⟨Z, hZp, hZY⟩ := exists_pruneMinList_subset hYraw; exact ⟨Z, hZp, hZY.trans hYX⟩

/-- Exact characterization of `minForbiddenList` relative to `sh.toFinset`. -/
theorem mem_minForbiddenList_iff {k : ℕ} (sh : List (Finset (Fin (k + 1) × Fin (k + 1))))
    (R : Finset (Fin (k + 1) × Fin (k + 1))) :
    R ∈ minForbiddenList sh ↔ IsMinForbiddenShading sh.toFinset R := by
  rcases minForbiddenList_invariants sh with ⟨hanti, hsound, hcomp⟩
  simp only [isMinForbiddenShading_iff, List.mem_toFinset]
  refine ⟨fun hR ↦ ⟨hsound R hR, fun R' hR' ↦ ?_⟩, fun ⟨hforb, hmin⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno; obtain ⟨R₀, hR₀, hR₀R'⟩ := hcomp R' hno
    exact hR'.not_subset (hanti R₀ hR₀ R hR (hR₀R'.trans hR'.subset) ▸ hR₀R')
  · obtain ⟨R₀, hR₀, hR₀R⟩ := hcomp R hforb
    by_cases hEq : R₀ = R
    · exact hEq ▸ hR₀
    · obtain ⟨T, hT, hR₀T⟩ := hmin R₀ (Finset.ssubset_iff_subset_ne.mpr ⟨hR₀R, hEq⟩)
      exact absurd hR₀T (hsound R₀ hR₀ T hT)

/-- Integer bitmask encoding of a boolean predicate along a list. -/
def listBitMask {α : Type*} (P : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + 2 * listBitMask P xs

private lemma listBitMask_eq_imp {α : Type*} {P₁ P₂ : α → Bool} {L : List α}
    (h : listBitMask P₁ L = listBitMask P₂ L) : ∀ x ∈ L, P₁ x = P₂ x := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    dsimp only [listBitMask] at h
    have hx : P₁ x = P₂ x ∧ listBitMask P₁ xs = listBitMask P₂ xs := by
      cases h1 : P₁ x <;> cases h2 : P₂ x <;> simp_all <;> omega
    exact fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hx.1) (ih hx.2 y)

/-- Canonical natural-number code of a shading `R` on `(k + 1) × (k + 1)`. -/
def shadingCode {k : ℕ} (R : Finset (Fin (k + 1) × Fin (k + 1))) : ℕ :=
  listBitMask (fun x ↦ decide (x ∈ R)) (allGridBoxesList k)

private lemma shadingCode_injective {k : ℕ} : Function.Injective (@shadingCode k) := by
  intro R₁ R₂ h; ext x; simpa using listBitMask_eq_imp h x (mem_allGridBoxesList x)

/-- Total linear order on shadings induced by `shadingCode`. -/
def shadingLe {k : ℕ} (R₁ R₂ : Finset (Fin (k + 1) × Fin (k + 1))) : Prop :=
  shadingCode R₁ ≤ shadingCode R₂

instance instDecidableRelShadingLe {k : ℕ} : DecidableRel (@shadingLe k) :=
  fun R₁ R₂ ↦ Nat.decLe (shadingCode R₁) (shadingCode R₂)

instance instIsTransShadingLe {k : ℕ} : IsTrans (Finset (Fin (k + 1) × Fin (k + 1))) shadingLe :=
  ⟨fun _ _ _ ↦ Nat.le_trans⟩

instance instAntisymmShadingLe {k : ℕ} : Std.Antisymm (@shadingLe k) :=
  ⟨fun _ _ h₁ h₂ ↦ shadingCode_injective (Nat.le_antisymm h₁ h₂)⟩

instance instTotalShadingLe {k : ℕ} : Std.Total (@shadingLe k) :=
  ⟨fun R₁ R₂ ↦ Nat.le_total (shadingCode R₁) (shadingCode R₂)⟩

/-- Computable finset of inclusion-minimal forbidden shadings relative to `sh`. -/
def minForbiddenShadings {k : ℕ} (sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))) :
    Finset (Finset (Fin (k + 1) × Fin (k + 1))) :=
  (minForbiddenList (sh.sort shadingLe)).toFinset

@[simp, grind =] theorem mem_minForbiddenShadings {k : ℕ}
    {sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    {R : Finset (Fin (k + 1) × Fin (k + 1))} :
    R ∈ minForbiddenShadings sh ↔ IsMinForbiddenShading sh R := by
  rw [minForbiddenShadings, List.mem_toFinset, mem_minForbiddenList_iff, Finset.sort_toFinset]

/-- Every forbidden shading `R` contains a member of `minForbiddenShadings sh`. -/
theorem exists_minForbiddenShading_subset {k : ℕ}
    {sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))}
    {R : Finset (Fin (k + 1) × Fin (k + 1))} (hforb : ∀ T ∈ sh, ¬ R ⊆ T) :
    ∃ R'' ∈ minForbiddenShadings sh, R'' ⊆ R := by
  rcases minForbiddenList_invariants (sh.sort shadingLe) with ⟨_, _, hcomp⟩
  obtain ⟨R'', hR'', hsub⟩ := hcomp R (fun T hT ↦ hforb T ((Finset.mem_sort shadingLe).mp hT))
  exact ⟨R'', List.mem_toFinset.mpr hR'', hsub⟩

@[simp] theorem minForbiddenShadings_empty (k : ℕ) :
    minForbiddenShadings (k := k) ∅ = {∅} := by
  ext R; simp only [mem_minForbiddenShadings, isMinForbiddenShading_iff, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, true_and, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hne
  rcases h ∅ (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset R, Ne.symm hne⟩) with ⟨_, hm, _⟩
  exact hm

/-- If `Finset.univ ∈ sh`, there are no forbidden shadings. -/
theorem minForbiddenShadings_eq_empty_of_univ_mem {k : ℕ}
    {sh : Finset (Finset (Fin (k + 1) × Fin (k + 1)))} (huniv : Finset.univ ∈ sh) :
    minForbiddenShadings sh = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro R hR
  exact (mem_minForbiddenShadings.mp hR).1 Finset.univ huniv (Finset.subset_univ R)

/-- Fuel-bounded structural recursion for `genForb`. -/
def genForbAux (sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))) :
    ℕ → ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))
  | 0, p => minForbiddenShadings (sh p)
  | fuel + 1, p =>
    (minForbiddenShadings (sh p)).filter fun R ↦
      ∀ l ∈ Finset.range p.len, ∀ q ∈ permsOfLen l,
        ∀ Rq ∈ genForbAux sh fuel q, ¬ IsMeshConsequence ⟨q, Rq⟩ ⟨p, R⟩

private lemma genForbAux_eq_of_le
    (sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))) :
    ∀ {fuel₁ fuel₂ : ℕ} {p : FinPerm}, p.len ≤ fuel₁ → p.len ≤ fuel₂ →
      genForbAux sh fuel₁ p = genForbAux sh fuel₂ p
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, p, h1, _ => by simp [genForbAux, Nat.eq_zero_of_le_zero h1]
  | _ + 1, 0, p, _, h2 => by simp [genForbAux, Nat.eq_zero_of_le_zero h2]
  | f₁ + 1, f₂ + 1, p, h1, h2 => by
    dsimp only [genForbAux]
    refine Finset.filter_congr fun R _ ↦ forall₂_congr fun l hl ↦ forall₂_congr fun q hq ↦ ?_
    have hqlt : q.len < p.len := (mem_permsOfLen.mp hq).trans_lt (Finset.mem_range.mp hl)
    rw [genForbAux_eq_of_le sh (fuel₁ := f₁) (fuel₂ := f₂) (p := q) (by omega) (by omega)]

/-- Stage 2 (`Gen`): minimal forbidden shadings of `p` after removing consequences of strictly
shorter patterns' forbidden shadings. -/
def genForb (sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1))))
    (p : FinPerm) : Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1))) :=
  genForbAux sh p.len p

theorem mem_genForb
    {sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))}
    {p : FinPerm} {R : Finset (Fin (p.len + 1) × Fin (p.len + 1))} :
    R ∈ genForb sh p ↔
      R ∈ minForbiddenShadings (sh p) ∧
        ∀ q : FinPerm, q.len < p.len →
          ∀ Rq ∈ genForb sh q, ¬ IsMeshConsequence ⟨q, Rq⟩ ⟨p, R⟩ := by
  dsimp only [genForb]
  rw [genForbAux_eq_of_le sh (fuel₁ := p.len) (fuel₂ := p.len + 1) le_rfl (Nat.le_succ _)]
  simp only [genForbAux, Finset.mem_filter, Finset.mem_range, mem_permsOfLen]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h l hl q hql ↦ ?_⟩
  · rw [← genForbAux_eq_of_le sh (fuel₁ := p.len) (fuel₂ := q.len) hq.le le_rfl]
    exact h q.len hq q rfl
  · have hqp : q.len < p.len := hql ▸ hl
    rw [genForbAux_eq_of_le sh (fuel₁ := p.len) (fuel₂ := q.len) hqp.le le_rfl]; exact h q hqp

/-- Every minimal forbidden shading `R ∈ minForbiddenShadings (sh p)` either survives in
`genForb sh p` or has a mesh-consequence ancestor `(q, Rq)` with `Rq ∈ genForb sh q`. -/
theorem exists_genForb_consequence_of_mem_minForbiddenShadings
    (sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1))))
    {p : FinPerm} {R : Finset (Fin (p.len + 1) × Fin (p.len + 1))}
    (hR : R ∈ minForbiddenShadings (sh p)) :
    ∃ q : FinPerm, q.len ≤ p.len ∧ ∃ Rq ∈ genForb sh q, IsMeshConsequence ⟨q, Rq⟩ ⟨p, R⟩ := by
  by_cases hmem : R ∈ genForb sh p
  · exact ⟨p, le_rfl, R, hmem, IsMeshConsequence.refl ⟨p, R⟩⟩
  · have hnot := mt mem_genForb.mpr hmem; simp only [hR, true_and] at hnot; push Not at hnot
    rcases hnot with ⟨q, hqp, Rq, hRq, hcons⟩; exact ⟨q, hqp.le, Rq, hRq, hcons⟩

/-- Order-independence of pruning in `Gen`: testing consequence against `genForb sh q` is
equivalent to testing against all unpruned `minForbiddenShadings (sh q)` for `q.len < p.len`. -/
theorem mem_genForb_iff_unpruned
    {sh : ∀ p : FinPerm, Finset (Finset (Fin (p.len + 1) × Fin (p.len + 1)))}
    {p : FinPerm} {R : Finset (Fin (p.len + 1) × Fin (p.len + 1))} :
    R ∈ genForb sh p ↔
      R ∈ minForbiddenShadings (sh p) ∧
        ∀ q : FinPerm, q.len < p.len →
          ∀ Rq ∈ minForbiddenShadings (sh q), ¬ IsMeshConsequence ⟨q, Rq⟩ ⟨p, R⟩ := by
  rw [mem_genForb]
  refine and_congr_right fun _ ↦ ⟨fun h q hqp Rq hRq hcons ↦ ?_, fun h q hqp Rq hRq ↦
    h q hqp Rq (mem_genForb.mp hRq).1⟩
  obtain ⟨r, hrq, Rr, hRr, hcons_rq⟩ :=
    exists_genForb_consequence_of_mem_minForbiddenShadings sh hRq
  exact h r (hrq.trans_lt hqp) Rr hRr (hcons_rq.trans hcons)

/-- Computable `BiSC(A, m) = Gen(Mine(A, m))` on a finite input set `A : Finset FinPerm`. -/
def bisc (A : Finset FinPerm) (m : ℕ) : Finset MeshPattern :=
  (permsLe m).biUnion fun p ↦
    (genForb (mineShadings A m) p).map ⟨fun R ↦ ⟨p, R⟩, fun _ _ h ↦ by cases h; rfl⟩

@[simp, grind =] theorem mem_bisc {A : Finset FinPerm} {m : ℕ} {mp : MeshPattern} :
    mp ∈ bisc A m ↔ mp.patt.len ≤ m ∧ mp.shading ∈ genForb (mineShadings A m) mp.patt := by
  rcases mp with ⟨p, R⟩; simp only [bisc, Finset.mem_biUnion, mem_permsLe, Finset.mem_map]
  refine ⟨fun ⟨q, hqm, Rq, hRq, hEq⟩ ↦ ?_, fun ⟨hpm, hR⟩ ↦ ⟨p, hpm, R, hR, rfl⟩⟩
  cases hEq; exact ⟨hqm, hRq⟩

/-- Set-level `BiSC(A_{≤ N}, m)` for any (possibly infinite) set `A : Set FinPerm`. -/
noncomputable def biscOnSet (A : Set FinPerm) (N m : ℕ) : Finset MeshPattern :=
  bisc (setRestrictLe A N) m

@[simp, grind =] theorem mem_biscOnSet {A : Set FinPerm} {N m : ℕ} {mp : MeshPattern} :
    mp ∈ biscOnSet A N m ↔
      mp.patt.len ≤ m ∧ mp.shading ∈ genForb (mineShadings (setRestrictLe A N) m) mp.patt :=
  mem_bisc

/-! #### Fast kernel-primitive `Bool`/`List` execution engine (`biscGroupsList`, `biscList`) -/

/-- Primitive kernel `Bool` strict-less-than on `ℕ` via `Nat.ble`. -/
def natLtBool (a b : ℕ) : Bool := Nat.ble (a + 1) b

/-- Equivalence of `natLtBool a b = true` with `a < b`. -/
theorem natLtBool_eq_true_iff {a b : ℕ} : natLtBool a b = true ↔ a < b := by
  simp [natLtBool, Nat.ble_eq]

/-- Equivalence of `natLtBool a b = false` with `¬ a < b`. -/
theorem natLtBool_eq_false_iff {a b : ℕ} : natLtBool a b = false ↔ ¬ a < b := by
  rw [Bool.eq_false_iff, ne_eq, natLtBool_eq_true_iff]

/-- Equality of `natLtBool` truth values characterizes order equivalence. -/
theorem beq_natLtBool_iff {a b c d : ℕ} :
    (natLtBool a b == natLtBool c d) = true ↔ (a < b ↔ c < d) := by
  cases h1 : natLtBool a b <;> cases h2 : natLtBool c d <;>
    simp_all [natLtBool_eq_true_iff, natLtBool_eq_false_iff]; omega

/-- Direct list of all `Equiv.Perm (Fin n)` via `Equiv.Perm.decomposeFin`. -/
def permsFin : ∀ n : ℕ, List (Equiv.Perm (Fin n))
  | 0 => [1]
  | n + 1 => (permsFin n).flatMap fun σ ↦
      (List.finRange (n + 1)).map fun k ↦ Equiv.Perm.decomposeFin.symm (k, σ)

private lemma mem_permsFin : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), σ ∈ permsFin n
  | 0, σ => by simp [permsFin, Subsingleton.elim σ 1]
  | n + 1, σ => by
    simp only [permsFin, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨(Equiv.Perm.decomposeFin σ).2, mem_permsFin _, (Equiv.Perm.decomposeFin σ).1,
      Equiv.Perm.decomposeFin.symm_apply_apply σ⟩

/-- Direct list of all `FinPerm` of length `n`. -/
def permsOfLenList (n : ℕ) : List FinPerm := (permsFin n).map ofPerm

@[simp] theorem mem_permsOfLenList {n : ℕ} {π : FinPerm} : π ∈ permsOfLenList n ↔ π.len = n := by
  simp only [permsOfLenList, List.mem_map]
  refine ⟨fun ⟨σ, _, hEq⟩ ↦ hEq ▸ rfl, fun hlen ↦ ?_⟩
  cases π with | mk m σ => dsimp only at hlen; subst hlen; exact ⟨σ, mem_permsFin σ, rfl⟩

/-- Computable list of all permutations of length at most `n`, ordered by increasing length. -/
def permsLeList (n : ℕ) : List FinPerm := (List.range (n + 1)).flatMap permsOfLenList

@[simp] theorem mem_permsLeList {n : ℕ} {π : FinPerm} : π ∈ permsLeList n ↔ π.len ≤ n := by
  simp only [permsLeList, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, mem_permsOfLenList]
  exact ⟨fun ⟨_, hl, hEq⟩ ↦ hEq ▸ hl, fun h ↦ ⟨π.len, h, rfl⟩⟩

@[simp] theorem toFinset_permsLeList (n : ℕ) : (permsLeList n).toFinset = permsLe n := by
  ext π; simp

/-- Prepend `0` and shift an order embedding `Fin k ↪o Fin n` to `Fin (k + 1) ↪o Fin (n + 1)`. -/
def consZeroOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) : Fin (k + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun r ↦ (e r).succ)) fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact Fin.succ_pos _
    · exact absurd hij (not_lt_of_gt (Fin.succ_pos i'))
    · exact Fin.succ_lt_succ_iff.mpr (e.strictMono (Fin.succ_lt_succ_iff.mp hij))

/-- Shift an order embedding `Fin k ↪o Fin n` to `Fin k ↪o Fin (n + 1)` via `Fin.succ`. -/
def liftSuccOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) : Fin k ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun r ↦ (e r).succ) fun _ _ hij ↦
    Fin.succ_lt_succ_iff.mpr (e.strictMono hij)

/-- Direct structural list of all order embeddings `Fin k ↪o Fin n` without `Finset` sorting. -/
def orderEmbeddingsList : ∀ (k n : ℕ), List (Fin k ↪o Fin n)
  | 0, _ => [⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun {a} ↦ Fin.elim0 a⟩]
  | _ + 1, 0 => []
  | k + 1, n + 1 =>
    (orderEmbeddingsList k n).map consZeroOrderEmb ++
      (orderEmbeddingsList (k + 1) n).map liftSuccOrderEmb

@[simp] theorem mem_orderEmbeddingsList :
    ∀ {k n : ℕ} (e : Fin k ↪o Fin n), e ∈ orderEmbeddingsList k n
  | 0, _, e => by
    simp only [orderEmbeddingsList, List.mem_singleton]; exact DFunLike.ext _ _ fun i ↦ Fin.elim0 i
  | _ + 1, 0, e => Fin.elim0 (e 0)
  | k + 1, n + 1, e => by
    simp only [orderEmbeddingsList, List.mem_append, List.mem_map]
    by_cases h0 : e 0 = 0
    · left
      have hpos : ∀ r : Fin k, 0 < e r.succ := fun r ↦ h0 ▸ e.strictMono (Fin.succ_pos r)
      let e' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun r ↦ (e r.succ).pred (ne_of_gt (hpos r))) fun r₁ r₂ hr ↦ by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
          exact e.strictMono (Fin.succ_lt_succ_iff.mpr hr)
      refine ⟨e', mem_orderEmbeddingsList e', DFunLike.ext _ _ fun i ↦ ?_⟩
      refine Fin.cases h0.symm (fun r ↦ ?_) i
      change ((e r.succ).pred (ne_of_gt (hpos r))).succ = e r.succ; exact Fin.succ_pred _ _
    · right
      have hne : ∀ i : Fin (k + 1), e i ≠ 0 := fun i ↦
        ne_of_gt ((Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)).trans_le (e.monotone (Fin.zero_le i)))
      let e' : Fin (k + 1) ↪o Fin n := OrderEmbedding.ofStrictMono
        (fun i ↦ (e i).pred (hne i)) fun i₁ i₂ hi ↦ by
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact e.strictMono hi
      refine ⟨e', mem_orderEmbeddingsList e', DFunLike.ext _ _ fun i ↦ ?_⟩
      change ((e i).pred (hne i)).succ = e i; exact Fin.succ_pred _ _

/-- Direct relative-order test for `π.subpermAt e = p` using primitive `natLtBool`. -/
def matchesPatternBool (π p : FinPerm) (e : Fin p.len ↪o Fin π.len) : Bool :=
  (List.finRange p.len).all fun r ↦ (List.finRange p.len).all fun s ↦
    !natLtBool r.val s.val ||
      (natLtBool (π.perm (e r)).val (π.perm (e s)).val == natLtBool (p.perm r).val (p.perm s).val)

/-- `matchesPatternBool π p e = true` iff `π.subpermAt e = p`. -/
theorem matchesPatternBool_eq_true_iff {π p : FinPerm} {e : Fin p.len ↪o Fin π.len} :
    matchesPatternBool π p e = true ↔ π.subpermAt e = p := by
  simp only [matchesPatternBool, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', natLtBool_eq_false_iff, beq_natLtBool_iff, true_implies]
  constructor
  · intro h; symm
    refine flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp e.injective) rfl fun u v ↦ ?_
    change p.perm u < p.perm v ↔ π.perm (e u) < π.perm (e v)
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact ((h u v).resolve_left (not_not.mpr huv)).symm
    · simp
    · have h2 := (h v u).resolve_left (not_not.mpr hvu)
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · rcases lt_trichotomy (π.perm (e u)) (π.perm (e v)) with h' | hEq | h'
        · exact h'
        · exact absurd (e.injective (π.perm.injective hEq)) (ne_of_gt hvu)
        · exact absurd (Fin.lt_def.mpr (h2.mp (Fin.lt_def.mp h'))) (not_lt_of_gt hlt)
      · rcases lt_trichotomy (p.perm u) (p.perm v) with h' | hEq | h'
        · exact h'
        · exact absurd (p.perm.injective hEq) (ne_of_gt hvu)
        · exact absurd (Fin.lt_def.mpr (h2.mpr (Fin.lt_def.mp h'))) (not_lt_of_gt hlt)
  · intro hsub r s; by_cases hrs : r.val < s.val
    · right; exact isOrderIsomorphic_of_subpermAt_eq e hsub r s
    · exact Or.inl hrs

/-- Fast coordinate-list computation of `maxShading π e` using primitive `natLtBool` and `!=`. -/
def maxShadingCoords (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) : List (ℕ × ℕ) :=
  let occ : List (ℕ × ℕ) :=
    ((List.finRange π.len).filter fun i ↦
      (List.finRange k).all fun r ↦ (e r).val != i.val).map fun i ↦
      (((List.finRange k).filter fun r ↦ natLtBool (e r).val i.val).length,
       ((List.finRange k).filter fun r ↦ natLtBool (π.perm (e r)).val (π.perm i).val).length)
  (List.range (k + 1)).flatMap fun a ↦
    ((List.range (k + 1)).filter fun b ↦ occ.all fun ab ↦ a != ab.1 || b != ab.2).map (a, ·)

/-- Convert a bounded coordinate list to `Finset (Fin (k + 1) × Fin (k + 1))`. -/
def coordsToShading (k : ℕ) (coords : List (ℕ × ℕ)) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  (coords.filterMap fun ab ↦
    if h : ab.1 < k + 1 ∧ ab.2 < k + 1 then some (⟨ab.1, h.1⟩, ⟨ab.2, h.2⟩) else none).toFinset

private lemma mem_coordsToShading {k : ℕ} {coords : List (ℕ × ℕ)}
    {xy : Fin (k + 1) × Fin (k + 1)} :
    xy ∈ coordsToShading k coords ↔ (xy.1.val, xy.2.val) ∈ coords := by
  rcases xy with ⟨a, b⟩
  simp only [coordsToShading, List.mem_toFinset, List.mem_filterMap]
  refine ⟨fun ⟨⟨x, y⟩, hmem, hEq⟩ ↦ ?_, fun hmem ↦ ⟨(a.val, b.val), hmem, by simp [a.isLt, b.isLt]⟩⟩
  split_ifs at hEq; rcases Option.some.inj hEq with ⟨rfl, rfl⟩; exact hmem

private lemma card_univ_filter_eq_length_finRange {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (B : Fin k → Bool) (hB : ∀ r, B r = true ↔ P r) :
    (Finset.univ.filter P).card = ((List.finRange k).filter B).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]; congr 1; ext r; simp [hB]

private lemma coordsToShading_maxShadingCoords (π : FinPerm) {k : ℕ} (e : Fin k ↪o Fin π.len) :
    coordsToShading k (maxShadingCoords π e) = maxShading π e := by
  have hf1 : ∀ i : Fin π.len, (gridBox π e i).1.val =
      ((List.finRange k).filter fun r ↦ natLtBool (e r).val i.val).length :=
    fun i ↦ (gridBox_fst_val π e i).trans
      (card_univ_filter_eq_length_finRange _ _ fun _ ↦ natLtBool_eq_true_iff)
  have hf2 : ∀ i : Fin π.len, (gridBox π e i).2.val =
      ((List.finRange k).filter fun r ↦ natLtBool (π.perm (e r)).val (π.perm i).val).length :=
    fun i ↦ (gridBox_snd_val π e i).trans
      (card_univ_filter_eq_length_finRange _ _ fun _ ↦ natLtBool_eq_true_iff)
  ext ⟨a, b⟩; rw [mem_coordsToShading, mem_maxShading]
  simp only [maxShadingCoords, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x, _, hmem⟩ i hi hbox
    simp only [List.mem_map, List.mem_filter, List.all_eq_true, List.mem_finRange, true_and,
      true_implies, bne_iff_ne, Bool.or_eq_true, Prod.mk.injEq] at hmem
    rcases hmem with ⟨y, ⟨_, hall⟩, hx, hy⟩; subst hx hy
    have ha : (gridBox π e i).1.val = a.val := congrArg (fun p ↦ p.1.val) hbox
    have hb : (gridBox π e i).2.val = b.val := congrArg (fun p ↦ p.2.val) hbox
    rcases hall (a.val, b.val) ⟨i, fun r ↦ Fin.val_ne_of_ne (hi r),
      Prod.ext (hf1 i ▸ ha) (hf2 i ▸ hb)⟩ with hne | hne <;> exact hne rfl
  · intro h
    refine ⟨a.val, a.isLt,
      List.mem_map.mpr ⟨b.val, List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, ?_⟩, rfl⟩⟩
    rw [List.all_eq_true]; rintro _ hocc
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, List.all_eq_true, bne_iff_ne,
      true_and, true_implies] at hocc
    rcases hocc with ⟨i, hi, hab⟩; rcases Prod.mk.inj hab with ⟨h1, h2⟩
    rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne]; by_contra hnot; push Not at hnot
    exact h i (fun r hr ↦ hi r (congrArg Fin.val hr))
      (Prod.ext (Fin.ext ((hf1 i).trans (h1.trans hnot.1.symm)))
        (Fin.ext ((hf2 i).trans (h2.trans hnot.2.symm))))

/-- Pure-`Bool` test whether `R` covers all `(k + 1) × (k + 1)` grid boxes (`univ`). -/
def isUnivCoords (k : ℕ) (R : List (ℕ × ℕ)) : Bool :=
  (List.range (k + 1)).all fun a ↦ (List.range (k + 1)).all fun b ↦
    R.any fun cd ↦ a == cd.1 && b == cd.2

private lemma isUnivCoords_eq_true_iff {k : ℕ} {R : List (ℕ × ℕ)} :
    isUnivCoords k R = true ↔ coordsToShading k R = Finset.univ := by
  simp only [isUnivCoords, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Finset.eq_univ_iff_forall, Prod.forall]
  refine ⟨fun h a b ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · rcases h a.val a.isLt b.val b.isLt with ⟨⟨c, d⟩, hcd, rfl, rfl⟩
    exact mem_coordsToShading.mpr hcd
  · exact ⟨(a, b), mem_coordsToShading.mp (h ⟨a, ha⟩ ⟨b, hb⟩), rfl, rfl⟩

/-- Pure-`Bool` subset test on bounded coordinate lists `< k + 1`. -/
def coordSubsetBool (k : ℕ) (R₁ R₂ : List (ℕ × ℕ)) : Bool :=
  R₁.all fun ab ↦ !natLtBool ab.1 (k + 1) || !natLtBool ab.2 (k + 1) ||
    R₂.any fun cd ↦ ab.1 == cd.1 && ab.2 == cd.2

private lemma coordSubsetBool_eq_true_iff {k : ℕ} {R₁ R₂ : List (ℕ × ℕ)} :
    coordSubsetBool k R₁ R₂ = true ↔ coordsToShading k R₁ ⊆ coordsToShading k R₂ := by
  simp only [coordSubsetBool, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    natLtBool_eq_false_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Finset.subset_iff]
  constructor
  · intro h ⟨a, b⟩ hab
    rcases h (a.val, b.val) (mem_coordsToShading.mp hab) with (h1 | h2) | ⟨⟨c, d⟩, hcd, rfl, rfl⟩
    · exact absurd a.isLt h1
    · exact absurd b.isLt h2
    · exact mem_coordsToShading.mpr hcd
  · intro h ⟨x, y⟩ hxy
    by_cases hx : x < k + 1
    · by_cases hy : y < k + 1
      · right
        have hmem1 : ((⟨x, hx⟩, ⟨y, hy⟩) : Fin (k + 1) × Fin (k + 1)) ∈ coordsToShading k R₁ :=
          mem_coordsToShading.mpr hxy
        exact ⟨(x, y), mem_coordsToShading.mp (h hmem1), rfl, rfl⟩
      · exact Or.inl (Or.inr hy)
    · exact Or.inl (Or.inl hx)

/-- Pure-`Bool` maximal-shading insertion on coordinate lists. -/
def insertMaxCoords (k : ℕ) (sh : List (List (ℕ × ℕ))) (R : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  if sh.all (fun T ↦ !coordSubsetBool k R T) then R :: sh.filter (fun T ↦ !coordSubsetBool k T R)
  else sh

private lemma toFinset_insertMaxCoords {k : ℕ} (sh : List (List (ℕ × ℕ))) (R : List (ℕ × ℕ)) :
    ((insertMaxCoords k sh R).map (coordsToShading k)).toFinset =
      insertMaximalShading ((sh.map (coordsToShading k)).toFinset) (coordsToShading k R) := by
  by_cases h : ∀ T ∈ (sh.map (coordsToShading k)).toFinset, ¬ coordsToShading k R ⊆ T
  · have hall : (sh.all fun T ↦ !coordSubsetBool k R T) = true := by
      rw [List.all_eq_true]; intro T hT
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, coordSubsetBool_eq_true_iff]
      exact h _ (List.mem_toFinset.mpr (List.mem_map_of_mem hT))
    rw [insertMaxCoords, insertMaximalShading, ite_eq_left_iff.mpr fun hc ↦ absurd hall hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd h hc]; ext S
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, Finset.mem_filter,
      List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, coordSubsetBool_eq_true_iff]
    exact or_congr_right ⟨fun ⟨T, ⟨hT, hnsub⟩, hEq⟩ ↦ ⟨⟨T, hT, hEq⟩, hEq ▸ hnsub⟩,
      fun ⟨⟨T, hT, hEq⟩, hnsub⟩ ↦ ⟨T, ⟨hT, hEq ▸ hnsub⟩, hEq⟩⟩
  · have hall : (sh.all fun T ↦ !coordSubsetBool k R T) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]; intro hall'; apply h; intro S hS
      rcases List.mem_map.mp (List.mem_toFinset.mp hS) with ⟨T, hT, rfl⟩
      have h1 := hall' T hT
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, coordSubsetBool_eq_true_iff] at h1
      exact h1
    rw [insertMaxCoords, insertMaximalShading, hall,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc Bool.false_ne_true,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

private lemma toFinset_foldl_insertMaxCoords {k : ℕ} (L init : List (List (ℕ × ℕ))) :
    ((L.foldl (insertMaxCoords k) init).map (coordsToShading k)).toFinset =
      (L.map (coordsToShading k)).foldl insertMaximalShading
        ((init.map (coordsToShading k)).toFinset) := by
  induction L generalizing init with
  | nil => rfl
  | cons R rest ih => simp only [List.foldl_cons, List.map_cons, ih, toFinset_insertMaxCoords]

private lemma maximalShadings_eq_singleton_univ {k : ℕ}
    {S : Finset (Finset (Fin (k + 1) × Fin (k + 1)))} (hu : Finset.univ ∈ S) :
    maximalShadings S = {Finset.univ} := by
  ext R; simp only [mem_maximalShadings, Finset.mem_singleton]
  exact ⟨fun ⟨_, hm⟩ ↦ hm Finset.univ hu (Finset.subset_univ R),
    fun h ↦ h ▸ ⟨hu, fun T _ hs ↦ Finset.Subset.antisymm hs (Finset.subset_univ T)⟩⟩

/-- Merge two coordinate-shading lists with immediate `univ` short-circuit. -/
def mergeCoordLists (k : ℕ) (s₁ s₂ : List (List (ℕ × ℕ))) : List (List (ℕ × ℕ)) :=
  if s₁.any (isUnivCoords k) then s₁.filter (isUnivCoords k)
  else if s₂.any (isUnivCoords k) then s₂.filter (isUnivCoords k)
  else (s₁ ++ s₂).foldl (insertMaxCoords k) []

private lemma toFinset_mergeCoordLists (k : ℕ) (s₁ s₂ : List (List (ℕ × ℕ))) :
    ((mergeCoordLists k s₁ s₂).map (coordsToShading k)).toFinset =
      maximalShadings (((s₁.map (coordsToShading k)).toFinset) ∪
        ((s₂.map (coordsToShading k)).toFinset)) := by
  dsimp only [mergeCoordLists]; split_ifs with h1 h2
  · rcases List.any_eq_true.mp h1 with ⟨u, hu, huv⟩
    have huniv : Finset.univ ∈ (s₁.map (coordsToShading k)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, isUnivCoords_eq_true_iff.mp huv⟩)
    rw [maximalShadings_eq_singleton_univ (Finset.mem_union_left _ huniv)]
    ext S; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨R, ⟨_, hR⟩, hEq⟩ ↦ hEq.symm.trans (isUnivCoords_eq_true_iff.mp hR),
      fun hEq ↦ ⟨u, ⟨hu, huv⟩, (isUnivCoords_eq_true_iff.mp huv).trans hEq.symm⟩⟩
  · rcases List.any_eq_true.mp h2 with ⟨u, hu, huv⟩
    have huniv : Finset.univ ∈ (s₂.map (coordsToShading k)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, isUnivCoords_eq_true_iff.mp huv⟩)
    rw [maximalShadings_eq_singleton_univ (Finset.mem_union_right _ huniv)]
    ext S; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨R, ⟨_, hR⟩, hEq⟩ ↦ hEq.symm.trans (isUnivCoords_eq_true_iff.mp hR),
      fun hEq ↦ ⟨u, ⟨hu, huv⟩, (isUnivCoords_eq_true_iff.mp huv).trans hEq.symm⟩⟩
  · rw [toFinset_foldl_insertMaxCoords, List.map_nil, List.toFinset_nil,
      foldl_insertMaximalShading_eq_maximalShadings, List.map_append, List.toFinset_append]

/-- Pairwise tree-reduction step over coordinate-shading lists. -/
def pairwiseCoordStep (k : ℕ) : List (List (List (ℕ × ℕ))) → List (List (List (ℕ × ℕ)))
  | x :: y :: rest => mergeCoordLists k x y :: pairwiseCoordStep k rest
  | l => l

/-- Logarithmic-depth balanced tree merge of coordinate-shading lists. -/
def treeMergeCoords (k : ℕ) : ℕ → List (List (List (ℕ × ℕ))) → List (List (ℕ × ℕ))
  | _, [] => []
  | _, [sh] => sh.foldl (insertMaxCoords k) []
  | 0, l => l.flatten.foldl (insertMaxCoords k) []
  | fuel + 1, l => treeMergeCoords k fuel (pairwiseCoordStep k l)

private lemma pairwiseCoordStep_maximal (k : ℕ) (L : List (List (List (ℕ × ℕ)))) :
    maximalShadings (((pairwiseCoordStep k L).flatten.map (coordsToShading k)).toFinset) =
      maximalShadings ((L.flatten.map (coordsToShading k)).toFinset) := by
  suffices ∀ n : ℕ, ∀ M : List (List (List (ℕ × ℕ))), M.length ≤ n →
      maximalShadings (((pairwiseCoordStep k M).flatten.map (coordsToShading k)).toFinset) =
        maximalShadings ((M.flatten.map (coordsToShading k)).toFinset) from this L.length L le_rfl
  intro n; induction n with
  | zero => intro M hM; cases M with | nil => rfl | cons _ _ => simp at hM
  | succ n ih =>
    intro M hM; rcases M with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · rfl
    · rfl
    · simp only [pairwiseCoordStep, List.flatten_cons, List.map_append, List.toFinset_append,
        toFinset_mergeCoordLists]
      have ihr := ih rest (by simp at hM; omega)
      rw [maximalShadings_union_left, Finset.union_comm, ← maximalShadings_union_left, ihr,
        maximalShadings_union_left, Finset.union_comm, Finset.union_assoc]

private lemma toFinset_treeMergeCoords (k fuel : ℕ) (L : List (List (List (ℕ × ℕ)))) :
    ((treeMergeCoords k fuel L).map (coordsToShading k)).toFinset =
      maximalShadings ((L.flatten.map (coordsToShading k)).toFinset) := by
  induction fuel generalizing L with
  | zero =>
    rcases L with _ | ⟨sh, _ | ⟨sh₂, rest⟩⟩
    · simp [treeMergeCoords, maximalShadings]
    · simp [treeMergeCoords, toFinset_foldl_insertMaxCoords,
        foldl_insertMaximalShading_eq_maximalShadings]
    · change (((sh :: sh₂ :: rest).flatten.foldl (insertMaxCoords k) []).map
          (coordsToShading k)).toFinset = _
      rw [toFinset_foldl_insertMaxCoords, List.map_nil, List.toFinset_nil,
        foldl_insertMaximalShading_eq_maximalShadings]
  | succ fuel ih =>
    rcases L with _ | ⟨sh, _ | ⟨sh₂, rest⟩⟩
    · simp [treeMergeCoords, maximalShadings]
    · simp [treeMergeCoords, toFinset_foldl_insertMaxCoords,
        foldl_insertMaximalShading_eq_maximalShadings]
    · change ((treeMergeCoords k fuel (pairwiseCoordStep k (sh :: sh₂ :: rest))).map
          (coordsToShading k)).toFinset = _
      rw [ih, pairwiseCoordStep_maximal]

/-- Lazy bucketed `Mine` for pattern `p`, short-circuiting later length buckets once `univ`
is found. -/
def mineGroupsCoords (groups : List (List FinPerm)) (m : ℕ) (p : FinPerm) :
    List (Finset (Fin (p.len + 1) × Fin (p.len + 1))) :=
  if p.len ≤ m then
    let shCoords := treeMergeCoords p.len 8 <| groups.map fun g ↦
      treeMergeCoords p.len 8 <| g.map fun π ↦
        ((orderEmbeddingsList p.len π.len).filter (matchesPatternBool π p)).map
          (maxShadingCoords π)
    if shCoords.any (isUnivCoords p.len) then [Finset.univ]
    else shCoords.map (coordsToShading p.len)
  else []

private lemma toFinset_mineGroupsCoords (groups : List (List FinPerm)) (m : ℕ) (p : FinPerm) :
    (mineGroupsCoords groups m p).toFinset = mineShadings groups.flatten.toFinset m p := by
  let perPerm (π : FinPerm) :=
    ((orderEmbeddingsList p.len π.len).filter (matchesPatternBool π p)).map (maxShadingCoords π)
  let perGroup (g : List FinPerm) := treeMergeCoords p.len 8 (g.map perPerm)
  have hgroups :
      maximalShadings (((groups.map perGroup).flatten.map (coordsToShading p.len)).toFinset) =
      maximalShadings (groups.flatten.toFinset.biUnion fun π ↦
        ((orderEmbeddings p.len π.len).filter
          (fun e ↦ π.subpermAt e = p)).image (maxShading π)) := by
    induction groups with
    | nil => simp [maximalShadings]
    | cons g rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.toFinset_append]
      rw [Finset.union_biUnion]
      have hg : ((perGroup g).map (coordsToShading p.len)).toFinset =
          maximalShadings (g.toFinset.biUnion fun π ↦
            ((orderEmbeddings p.len π.len).filter (fun e ↦ π.subpermAt e = p)).image
              (maxShading π)) := by
        rw [toFinset_treeMergeCoords]; congr 1; ext R
        simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_filter, mem_orderEmbeddings, true_and]
        constructor
        · rintro ⟨c, ⟨_, hmap, hc⟩, rfl⟩
          rcases hmap with ⟨π, hπ, rfl⟩
          rcases List.mem_map.mp hc with ⟨e, he, rfl⟩
          exact ⟨π, hπ, e,
            matchesPatternBool_eq_true_iff.mp (List.mem_filter.mp he).2,
            (coordsToShading_maxShadingCoords π e).symm⟩
        · rintro ⟨π, hπ, e, hsub, rfl⟩
          exact ⟨maxShadingCoords π e, ⟨_, ⟨π, hπ, rfl⟩,
            List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem_orderEmbeddingsList e,
              matchesPatternBool_eq_true_iff.mpr hsub⟩, rfl⟩⟩,
            coordsToShading_maxShadingCoords π e⟩
      rw [hg, maximalShadings_union_left, Finset.union_comm, ← maximalShadings_union_left, ih,
        maximalShadings_union_left, Finset.union_comm]
  dsimp only [mineGroupsCoords, mineShadings, rawOccShadings]; split_ifs with hm huv
  · rcases List.any_eq_true.mp huv with ⟨u, hu, hu_univ⟩
    have hmem : Finset.univ ∈ maximalShadings (groups.flatten.toFinset.biUnion fun π ↦
        ((orderEmbeddings p.len π.len).filter
          (fun e ↦ π.subpermAt e = p)).image (maxShading π)) := by
      rw [← hgroups, ← toFinset_treeMergeCoords p.len 8]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, isUnivCoords_eq_true_iff.mp hu_univ⟩)
    rw [maximalShadings_eq_singleton_univ (mem_maximalShadings.mp hmem).1]; simp
  · rw [toFinset_treeMergeCoords, hgroups]
  · simp [maximalShadings]

/-- Fast list-based computation of `boxOfRefinement p e cd`. -/
def boxOfRefinementFast (p : FinPerm) {k : ℕ} (e : Fin k ↪o Fin p.len)
    (cd : Fin (p.len + 1) × Fin (p.len + 1)) : Fin (k + 1) × Fin (k + 1) :=
  (⟨((List.finRange k).filter fun r ↦ natLtBool (e r).val cd.1.val).length,
    Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_finRange)⟩,
   ⟨((List.finRange k).filter fun r ↦ natLtBool (p.perm (e r)).val cd.2.val).length,
    Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_finRange)⟩)

private lemma boxOfRefinementFast_eq (p : FinPerm) {k : ℕ} (e : Fin k ↪o Fin p.len)
    (cd : Fin (p.len + 1) × Fin (p.len + 1)) :
    boxOfRefinementFast p e cd = boxOfRefinement p e cd := by
  ext <;> exact (card_univ_filter_eq_length_finRange _ _ fun _ ↦ natLtBool_eq_true_iff).symm

/-- Fast boolean test for `IsMeshConsequence mq mp`. -/
def isMeshConsequenceBool (mq mp : MeshPattern) : Bool :=
  (orderEmbeddingsList mq.patt.len mp.patt.len).any fun e ↦
    matchesPatternBool mp.patt mq.patt e &&
      decide (mq.shading ⊆ coordsToShading mq.patt.len (maxShadingCoords mp.patt e)) &&
      (allGridBoxesList mp.patt.len).all fun cd ↦
        decide (boxOfRefinementFast mp.patt e cd ∈ mq.shading → cd ∈ mp.shading)

private lemma isMeshConsequenceBool_eq_true_iff {mq mp : MeshPattern} :
    isMeshConsequenceBool mq mp = true ↔ IsMeshConsequence mq mp := by
  simp only [isMeshConsequenceBool, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, mem_allGridBoxesList, mem_orderEmbeddingsList, true_and, true_implies,
    matchesPatternBool_eq_true_iff, coordsToShading_maxShadingCoords, boxOfRefinementFast_eq,
    ← isMeshOccurrence_iff_subset_maxShading]
  rfl

/-- Bucketed pure-`List` `BiSC` skipping `minForbiddenList` whenever `Finset.univ ∈ sh`. -/
def biscGroupsList (groups : List (List FinPerm)) (m : ℕ) : List MeshPattern :=
  (List.range (m + 1)).foldl
    (fun acc l ↦
      acc ++ (permsOfLenList l).flatMap fun p ↦
        let sh := mineGroupsCoords groups m p
        let forb := if sh == [Finset.univ] then [] else minForbiddenList sh
        (forb.filter fun R ↦ acc.all fun mq ↦ !isMeshConsequenceBool mq ⟨p, R⟩).map (⟨p, ·⟩))
    []

/-- Pure-`List` `BiSC(A, m)` on a single input list `A`. -/
def biscList (A : List FinPerm) (m : ℕ) : List MeshPattern := biscGroupsList [A] m

/-- Length-bucketed `BiSC` for a boolean predicate `pred` up to length `N`. -/
def biscPredList (pred : FinPerm → Bool) (N m : ℕ) : List MeshPattern :=
  biscGroupsList ((List.range (N + 1)).map fun l ↦ (permsOfLenList l).filter pred) m

/-- Equivalence of `biscGroupsList` with `bisc` on `groups.flatten.toFinset`. -/
theorem biscGroupsList_toFinset_eq_bisc (groups : List (List FinPerm)) (m : ℕ) :
    (biscGroupsList groups m).toFinset = bisc groups.flatten.toFinset m := by
  have hforb_eq : ∀ p : FinPerm,
      (if mineGroupsCoords groups m p == [Finset.univ] then []
       else minForbiddenList (mineGroupsCoords groups m p)).toFinset =
      minForbiddenShadings (mineShadings groups.flatten.toFinset m p) := by
    intro p; split_ifs with hu
    · rw [beq_iff_eq] at hu
      have hmem : Finset.univ ∈ mineShadings groups.flatten.toFinset m p := by
        rw [← toFinset_mineGroupsCoords, hu]; simp
      simp [minForbiddenShadings_eq_empty_of_univ_mem hmem]
    · ext R; rw [List.mem_toFinset, mem_minForbiddenList_iff, toFinset_mineGroupsCoords,
        mem_minForbiddenShadings]
  suffices ∀ k : ℕ, k ≤ m + 1 →
      ((List.range k).foldl
        (fun acc l ↦
          acc ++ (permsOfLenList l).flatMap fun p ↦
            let sh := mineGroupsCoords groups m p
            let forb := if sh == [Finset.univ] then [] else minForbiddenList sh
            (forb.filter fun R ↦ acc.all fun mq ↦ !isMeshConsequenceBool mq ⟨p, R⟩).map (⟨p, ·⟩))
        []).toFinset =
      (Finset.range k).biUnion fun l ↦
        (permsOfLen l).biUnion fun p ↦
          (genForb (mineShadings groups.flatten.toFinset m) p).map
            ⟨fun R ↦ ⟨p, R⟩, fun _ _ h ↦ by cases h; rfl⟩ by
    rw [biscGroupsList, this (m + 1) le_rfl]; ext ⟨p, R⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, mem_permsOfLen,
      Finset.mem_map, mem_bisc]
    refine ⟨fun ⟨l, hlm, q, hql, Rq, hRq, hEq⟩ ↦ ?_,
      fun ⟨hpm, hR⟩ ↦ ⟨p.len, hpm, p, rfl, R, hR, rfl⟩⟩
    cases hEq; exact ⟨hql ▸ hlm, hRq⟩
  intro k hkm; induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hkm)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.toFinset_append, ihk, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    congr 1; ext ⟨p, R⟩
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_filter,
      mem_permsOfLenList, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      isMeshConsequenceBool_eq_true_iff, Finset.mem_biUnion, mem_permsOfLen, Finset.mem_map]
    constructor
    · rintro ⟨q, hqk, Rq, ⟨hRq_min, hno⟩, hEq⟩; cases hEq
      have hmin : R ∈ minForbiddenShadings (mineShadings groups.flatten.toFinset m p) := by
        rw [← hforb_eq p, List.mem_toFinset]; exact hRq_min
      refine ⟨p, hqk, R, mem_genForb.mpr ⟨hmin, fun r hrp Rr hRr ↦ ?_⟩, rfl⟩
      have hmem_acc : (⟨r, Rr⟩ : MeshPattern) ∈
          ((Finset.range k).biUnion fun l ↦ (permsOfLen l).biUnion fun p' ↦
            (genForb (mineShadings groups.flatten.toFinset m) p').map
              ⟨fun R' ↦ ⟨p', R'⟩, fun _ _ h ↦ by cases h; rfl⟩) := by
        simp only [Finset.mem_biUnion, Finset.mem_range, mem_permsOfLen, Finset.mem_map]
        exact ⟨r.len, hqk ▸ hrp, r, rfl, Rr, hRr, rfl⟩
      rw [← ihk, List.mem_toFinset] at hmem_acc; exact hno ⟨r, Rr⟩ hmem_acc
    · rintro ⟨q, hqk, Rq, hRq_gen, hEq⟩; cases hEq
      rcases mem_genForb.mp hRq_gen with ⟨hmin, hno⟩
      have hR_min : R ∈ (if mineGroupsCoords groups m p == [Finset.univ] then []
          else minForbiddenList (mineGroupsCoords groups m p)) := by
        rwa [← List.mem_toFinset, hforb_eq p]
      refine ⟨p, hqk, R, ⟨hR_min, fun mq hmq ↦ ?_⟩, rfl⟩
      have hmq' : mq ∈ (Finset.range k).biUnion fun l ↦ (permsOfLen l).biUnion fun p' ↦
          (genForb (mineShadings groups.flatten.toFinset m) p').map
            ⟨fun R' ↦ ⟨p', R'⟩, fun _ _ h ↦ by cases h; rfl⟩ := by rwa [← ihk, List.mem_toFinset]
      simp only [Finset.mem_biUnion, Finset.mem_range, mem_permsOfLen, Finset.mem_map] at hmq'
      rcases hmq' with ⟨l, hlk, r, hrl, Rr, hRr, rfl⟩
      exact hno r (hrl ▸ hqk ▸ hlk) Rr hRr

/-- Equivalence of `biscList` with `bisc`. -/
theorem biscList_toFinset_eq_bisc (A : List FinPerm) (m : ℕ) :
    (biscList A m).toFinset = bisc A.toFinset m := by
  simpa [biscList] using biscGroupsList_toFinset_eq_bisc [A] m

/-- Equivalence of `biscPredList pred N m` with `biscOnSet A N m` whenever `pred` decides `A`. -/
theorem biscOnSet_eq_biscPredList_toFinset {A : Set FinPerm} {pred : FinPerm → Bool}
    (hpred : ∀ π : FinPerm, pred π = true ↔ π ∈ A) (N m : ℕ) :
    biscOnSet A N m = (biscPredList pred N m).toFinset := by
  rw [biscPredList, biscGroupsList_toFinset_eq_bisc, biscOnSet]
  congr 1; ext π
  simp only [mem_setRestrictLe, List.mem_toFinset, List.mem_flatten, List.mem_map, List.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨hA, hN⟩ ↦ ⟨_, ⟨π.len, hN, rfl⟩,
      List.mem_filter.mpr ⟨mem_permsOfLenList.mpr rfl, (hpred π).mpr hA⟩⟩,
    fun ⟨_, ⟨l, hlN, rfl⟩, hm⟩ ↦ ⟨(hpred π).mp (List.mem_filter.mp hm).2,
      (mem_permsOfLenList.mp (List.mem_filter.mp hm).1) ▸ hlN⟩⟩

/-- Helper converting `l = [a]` into `l.toFinset = {a}`. -/
theorem toFinset_eq_singleton_of_eq {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (h : l = [a]) : l.toFinset = {a} := by subst h; rfl

/-- Helper converting `l = [a, b] ∨ l = [b, a]` into `l.toFinset = {a, b}`. -/
theorem toFinset_eq_pair_of_eq {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (h : l = [a, b] ∨ l = [b, a]) : l.toFinset = {a, b} := by
  rcases h with rfl | rfl <;> ext x <;> simp [or_comm]

/-! ### 3. Main Correctness Theorems and Classical Pattern-Class Boundary Analysis -/

/-- No permutation in `A` contains any mesh pattern output by `bisc A m`. -/
theorem avoidsMesh_of_mem_bisc {A : Finset FinPerm} {m : ℕ} {π : FinPerm} (hπ : π ∈ A)
    {mp : MeshPattern} (hmp : mp ∈ bisc A m) : AvoidsMesh π mp := by
  rcases mem_bisc.mp hmp with ⟨hm, hgen⟩
  have hmin := (mem_genForb.mp hgen).1
  rw [mem_minForbiddenShadings, isMinForbiddenShading_iff] at hmin
  intro hc; obtain ⟨R', hR', hsub⟩ := exists_mineShading_superset hm ⟨π, hπ, hc⟩
  exact hmin.1 R' hR' hsub

/-- Soundness of `BiSC` (`\label{thm:biscMainThm}`, part 1): for any set `A : Set FinPerm` and any
`n ≤ N` and `m`, `{π ∈ A | π.len ≤ n} ⊆ avoidsLe (biscOnSet A N m) n`. -/
theorem subset_avoidsLe_biscOnSet (A : Set FinPerm) {N n m : ℕ} (hnN : n ≤ N) :
    {π ∈ A | π.len ≤ n} ⊆ avoidsLe (biscOnSet A N m : Set MeshPattern) n := by
  rintro π ⟨hπA, hπn⟩
  exact mem_avoidsLe.mpr ⟨fun _ hmp ↦
    avoidsMesh_of_mem_bisc (mem_setRestrictLe.mpr ⟨hπA, hπn.trans hnN⟩) hmp, hπn⟩

/-- Bounded completeness of `BiSC`: if `A = avoidsSet P` where every pattern in `P` has length at
most `k`, and `n ≤ N` and `k ≤ m`, then `{π ∈ A | π.len ≤ n} = avoidsLe (biscOnSet A N m) n`. -/
theorem eq_avoidsLe_biscOnSet_of_len_le {P : Set MeshPattern} {k N n m : ℕ}
    (hk : ∀ mp ∈ P, mp.patt.len ≤ k) (hnN : n ≤ N) (hkm : k ≤ m) :
    {π ∈ avoidsSet P | π.len ≤ n} =
      avoidsLe (biscOnSet (avoidsSet P) N m : Set MeshPattern) n := by
  set A := avoidsSet P
  refine Set.Subset.antisymm (subset_avoidsLe_biscOnSet A hnN) ?_
  rintro π ⟨hπB, hπn⟩; refine ⟨fun mp hmpP hcm ↦ ?_, hπn⟩
  rcases mp with ⟨p, R⟩
  have hpm : p.len ≤ m := (hk ⟨p, R⟩ hmpP).trans hkm
  have hforb : ∀ R' ∈ mineShadings (setRestrictLe A N) m p, ¬ R ⊆ R' := fun R' hR' hsub ↦ by
    rcases containsMesh_of_mem_mineShadings hR' with ⟨_, σ, hσ, hσc⟩
    exact (mem_setRestrictLe.mp hσ).1 ⟨p, R⟩ hmpP (ContainsMesh.mono_shading hsub hσc)
  obtain ⟨R'', hR'', hR''sub⟩ := exists_minForbiddenShading_subset hforb
  obtain ⟨q, hqp, Rq, hRq, hcons⟩ :=
    exists_genForb_consequence_of_mem_minForbiddenShadings
      (mineShadings (setRestrictLe A N) m) hR''
  exact hπB ⟨q, Rq⟩ (mem_biscOnSet.mpr ⟨hqp.trans hpm, hRq⟩)
    (ContainsMesh.of_isMeshConsequence hcons (ContainsMesh.mono_shading hR''sub hcm))

/-- Finite-basis completeness of `BiSC` (`\label{thm:biscMainThm}`, part 2): if
`P : Finset MeshPattern` has pattern lengths at most `k`, `n ≤ N`, and `k ≤ m`, then
`{π ∈ avoidsSet P | π.len ≤ n} = avoidsLe (biscOnSet ...) n`. -/
theorem eq_avoidsLe_biscOnSet_of_finite_basis (P : Finset MeshPattern) {k N n m : ℕ}
    (hk : ∀ mp ∈ P, mp.patt.len ≤ k) (hnN : n ≤ N) (hkm : k ≤ m) :
    {π ∈ avoidsSet (P : Set MeshPattern) | π.len ≤ n} =
      avoidsLe (biscOnSet (avoidsSet (P : Set MeshPattern)) N m : Set MeshPattern) n :=
  eq_avoidsLe_biscOnSet_of_len_le (fun mp hmp ↦ hk mp hmp) hnN hkm

/-- For any classical pattern class `A = avoidsSet (classicalMesh '' P)` and all `n, m : ℕ`, every
mesh pattern output by `biscOnSet A n m` is an unshaded classical mesh pattern
(`\label{thm:classical}`, part 1). -/
theorem isClassicalMesh_of_mem_biscOnSet_of_classical {P : Set FinPerm} {n m : ℕ}
    {mp : MeshPattern} (hmp : mp ∈ biscOnSet (avoidsSet (classicalMesh '' P)) n m) :
    IsClassicalMesh mp := by
  rcases mp with ⟨q, R⟩
  have hmin := (mem_genForb.mp (mem_biscOnSet.mp hmp).2).1; dsimp only at hmin
  by_cases hne : (mineShadings (setRestrictLe (avoidsSet (classicalMesh '' P)) n) m q).Nonempty
  · rw [(notMem_and_mineShadings_eq_singleton_univ_of_classical hne).2,
      minForbiddenShadings_eq_empty_of_univ_mem (Finset.mem_singleton_self _)] at hmin
    exact absurd hmin (Finset.notMem_empty R)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, minForbiddenShadings_empty] at hmin
    exact Finset.mem_singleton.mp hmin

/-- Bounded equality for classical pattern classes for all `n` and `k ≤ m`:
`{π ∈ A | π.len ≤ n} = avoidsLe (biscOnSet A n m) n`. -/
theorem eq_avoidsLe_biscOnSet_of_classical {P : Set FinPerm} {k n m : ℕ}
    (hk : ∀ p ∈ P, p.len ≤ k) (hkm : k ≤ m) :
    {π ∈ avoidsSet (classicalMesh '' P) | π.len ≤ n} =
      avoidsLe (biscOnSet (avoidsSet (classicalMesh '' P)) n m : Set MeshPattern) n :=
  eq_avoidsLe_biscOnSet_of_len_le (by rintro _ ⟨p, hp, rfl⟩; exact hk p hp) le_rfl hkm

/-- Global equality `A = avoidsSet (biscOnSet A n m)` for a classical pattern class `A` defined by
patterns of length at most `k` whenever `k ≤ m` and `m ≤ n` (`n ≥ m ≥ k`). -/
theorem eq_avoidsSet_biscOnSet_of_classical {P : Set FinPerm} {k n m : ℕ}
    (hk : ∀ p ∈ P, p.len ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    avoidsSet (classicalMesh '' P) =
      avoidsSet (biscOnSet (avoidsSet (classicalMesh '' P)) n m : Set MeshPattern) := by
  let A := avoidsSet (classicalMesh '' P)
  have hcl : IsPermutationClass A := ⟨classicalMesh '' P, fun _ ⟨_, _, h⟩ ↦ h ▸ rfl, rfl⟩
  have hle := eq_avoidsLe_biscOnSet_of_classical hk hkm (n := n)
  ext π; constructor
  · intro hπA mp hmpB hc
    have hmp_cl : mp = classicalMesh mp.patt :=
      isClassicalMesh_iff_eq_classicalMesh.mp (isClassicalMesh_of_mem_biscOnSet_of_classical hmpB)
    have hlen_n : mp.patt.len ≤ n := (mem_biscOnSet.mp hmpB).1.trans hmn
    rw [hmp_cl, containsMesh_classicalMesh_iff] at hc
    have hqA : mp.patt ∈ A := isPermutationClass_iff_hereditary.mp hcl hπA hc
    have hqB : mp.patt ∈ avoidsLe (biscOnSet A n m : Set MeshPattern) n := hle ▸ ⟨hqA, hlen_n⟩
    exact hqB.1 mp hmpB (containsMesh_self mp)
  · rintro hπB mp ⟨p, hpP, rfl⟩ hc
    rw [containsMesh_classicalMesh_iff] at hc
    have hpn : p.len ≤ n := ((hk p hpP).trans hkm).trans hmn
    have hp_notA : p ∉ A := fun hpA ↦
      hpA (classicalMesh p) ⟨p, hpP, rfl⟩
        (containsMesh_classicalMesh_iff.mpr (ContainsClassical.refl p))
    have hp_notB : p ∉ avoidsSet (biscOnSet A n m : Set MeshPattern) := fun hpB ↦ by
      have hp_mem : p ∈ {σ ∈ A | σ.len ≤ n} :=
        hle.symm ▸ (⟨hpB, hpn⟩ : p ∈ avoidsLe (biscOnSet A n m : Set MeshPattern) n)
      exact hp_notA hp_mem.1
    simp only [mem_avoidsSet, avoidsMesh_iff] at hp_notB; push Not at hp_notB
    rcases hp_notB with ⟨mq, hmqB, hpmq⟩
    have hmq_cl : mq = classicalMesh mq.patt :=
      isClassicalMesh_iff_eq_classicalMesh.mp (isClassicalMesh_of_mem_biscOnSet_of_classical hmqB)
    rw [hmq_cl, containsMesh_classicalMesh_iff] at hpmq
    exact hπB mq hmqB (hmq_cl ▸ containsMesh_classicalMesh_iff.mpr (hc.trans hpmq))

/-- Fast boolean checker for `AvoidsClassical π p`. -/
def avoidsClassicalBool (π p : FinPerm) : Bool :=
  !(orderEmbeddingsList p.len π.len).any (matchesPatternBool π p)

/-- Equivalence of `avoidsClassicalBool π p = true` with `AvoidsClassical π p`. -/
theorem avoidsClassicalBool_eq_true_iff {π p : FinPerm} :
    avoidsClassicalBool π p = true ↔ AvoidsClassical π p := by
  simp [avoidsClassicalBool, matchesPatternBool_eq_true_iff, containsClassical_def]

private lemma classical_counterexample_of_witness {p₀ w : FinPerm} {n m : ℕ}
    (hw : avoidsClassicalBool w p₀ = true)
    (hb : classicalMesh w ∈ biscPredList (avoidsClassicalBool · p₀) n m) :
    w ∈ avoidsSet (classicalMesh '' ({p₀} : Set FinPerm)) ∧
      classicalMesh w ∈ biscOnSet (avoidsSet (classicalMesh '' ({p₀} : Set FinPerm))) n m ∧
      avoidsSet (classicalMesh '' ({p₀} : Set FinPerm)) ≠
        avoidsSet (biscOnSet (avoidsSet (classicalMesh '' ({p₀} : Set FinPerm))) n m :
          Set MeshPattern) := by
  have hP : ∀ π : FinPerm, avoidsClassicalBool π p₀ = true ↔
      π ∈ avoidsSet (classicalMesh '' ({p₀} : Set FinPerm)) := fun π ↦ by
    simp [avoidsClassicalBool_eq_true_iff, avoidsSet_def]
  have hwA := (hP w).mp hw
  have hbisc : classicalMesh w ∈
      biscOnSet (avoidsSet (classicalMesh '' ({p₀} : Set FinPerm))) n m := by
    rwa [biscOnSet_eq_biscPredList_toFinset hP, List.mem_toFinset]
  exact ⟨hwA, hbisc, fun hEq ↦ (hEq ▸ hwA) _ hbisc (containsMesh_self _)⟩

/-- Explicit counterexample at `k = 2, n = 2, m = 3` (`m > n ≥ k`) on `P = {perm21}`: `123` avoids
`21`, yet `classicalMesh 123 ∈ biscOnSet (avoidsSet {classicalMesh perm21}) 2 3`. -/
theorem biscOnSet_classical_perm21_counterexample :
    let P : Set FinPerm := {perm21}
    let A : Set FinPerm := avoidsSet (classicalMesh '' P)
    (∀ p ∈ P, p.len = 2) ∧ 2 ≤ 2 ∧ 2 ≤ 3 ∧
      ofPatternPerm PatternPerm.perm123 ∈ A ∧
      classicalMesh (ofPatternPerm PatternPerm.perm123) ∈ biscOnSet A 2 3 ∧
      avoidsSet (classicalMesh '' P) ≠ avoidsSet (biscOnSet A 2 3 : Set MeshPattern) :=
  ⟨by simp, le_rfl, by decide, classical_counterexample_of_witness (by decide) (by decide)⟩

/-- Explicit counterexample at `k = 3, n = 3, m = 4` (`m > n ≥ k`) on the Knuth stack-sortable
class `P = {perm231}`: `1234 ∈ Av(231)` while `classicalMesh 1234 ∈ biscOnSet (Av(231)) 3 4`. -/
theorem biscOnSet_classical_perm231_counterexample :
    let P : Set FinPerm := {perm231}
    let A : Set FinPerm := avoidsSet (classicalMesh '' P)
    (∀ p ∈ P, p.len = 3) ∧ 3 ≤ 3 ∧ 3 ≤ 4 ∧
      perm1234 ∈ A ∧
      classicalMesh perm1234 ∈ biscOnSet A 3 4 ∧
      avoidsSet (classicalMesh '' P) ≠ avoidsSet (biscOnSet A 3 4 : Set MeshPattern) :=
  ⟨by simp, le_rfl, by decide, classical_counterexample_of_witness (by decide) (by decide)⟩

end Papers.arxiv_2411_17778
