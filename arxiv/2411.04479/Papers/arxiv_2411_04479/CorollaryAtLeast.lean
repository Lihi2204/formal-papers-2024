module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2411_04479.MainTheorems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Asymptotics for Subcubes of Dimension at Least $n - m$ (Section 7 Corollary)

This module formalizes the final corollary in Section 7 of Yuriy Tarannikov's preprint
`arXiv:2411.04479`: for fixed integers $q \ge 2$ and $m \ge 1$, the number
$c_q^{\mathrm{coord}\le}(n, m)$ of unordered partitions of $\mathbf{Z}_q^n$ into subcubes of
dimension at least $n - m$ (codimension at most $m$) satisfies
$$c_q^{\mathrm{coord}\le}(n, m) \sim n^{\frac{q^m - 1}{q - 1}} \quad \text{as } n \to \infty.$$

The proof follows the paper's splitting argument: any codimension-$\le m$ partition on
$h = |\mathrm{activeCoords}(P)|$ essential coordinates that has at least one subcube of
codimension strictly less than $m$ can be refined iteratively along new coordinates using the
potential $\sum_{S \in P} \mathrm{geomSum}(q, m - \mathrm{codim}(S))$, yielding an
A-primitive equidimension codimension-$m$ partition on $h + D$ coordinates ($D \ge 1$). Hence
every non-equidimension partition in `cCoordLe q n m` uses at most $N_q^{\mathrm{coord}}(m) - 1$
essential coordinates and contributes
$O(n^{N_q^{\mathrm{coord}}(m) - 1}) = o(n^{N_q^{\mathrm{coord}}(m)})$.

## Main declarations

- `Papers.arxiv_2411_04479.cCoordLe_isEquivalent`:
  $c_q^{\mathrm{coord}\le}(n, m) \sim n^{(q^m - 1)/(q - 1)}$ as $n \to \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`, Section 7,
final corollary on partitions into subcubes of dimension at least $n - m$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

section CorollaryAtLeast

private noncomputable def splitSubcubePart {q h : ℕ} (p : StarPattern q h) :
    StarPattern q (h + 1) :=
  fun j ↦ if hj : j.1 < h then p ⟨j.1, hj⟩ else none

private noncomputable def splitSubcubeAlongLast {q h : ℕ} (S : Finset (Fin h → Fin q))
    (a : Fin q) : Finset (Fin (h + 1) → Fin q) :=
  Finset.univ.filter fun v ↦
    (fun i : Fin h ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ∈ S ∧ v ⟨h, Nat.lt_succ_self h⟩ = a

private noncomputable def liftSubcubeAlongLast {q h : ℕ} (S : Finset (Fin h → Fin q)) :
    Finset (Fin (h + 1) → Fin q) :=
  Finset.univ.filter fun v ↦ (fun i : Fin h ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ∈ S

private lemma fixedCount_splitSubcubePart {q h : ℕ} (p : StarPattern q h) :
    fixedCount (splitSubcubePart p) = fixedCount p := by
  classical
  rw [fixedCount_def, fixedCount_def]
  symm
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [splitSubcubePart, i.2] using hi.2
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hjs := hj.2
    dsimp only [splitSubcubePart] at hjs
    split_ifs at hjs with hlt
    · exact ⟨⟨j.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩, Fin.ext rfl⟩
    · simp at hjs

private lemma fixedCount_update_splitSubcubePart {q h : ℕ} (p : StarPattern q h) (a : Fin q) :
    fixedCount (Function.update (splitSubcubePart p) ⟨h, Nat.lt_succ_self h⟩ (some a)) =
      fixedCount p + 1 := by
  have hnone : splitSubcubePart p ⟨h, Nat.lt_succ_self h⟩ = none := by
    simp [splitSubcubePart]
  rw [fixedCount_update_some_of_none hnone a, fixedCount_splitSubcubePart]

private lemma subcubeFinset_splitSubcubePart {q h : ℕ} (p : StarPattern q h) :
    subcubeFinset (splitSubcubePart p) = liftSubcubeAlongLast (subcubeFinset p) := by
  ext v
  simp only [mem_subcubeFinset_iff, liftSubcubeAlongLast, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hv i b hib
    exact hv ⟨i.1, Nat.lt_succ_of_lt i.2⟩ b (by simp [splitSubcubePart, i.2, hib])
  · intro hv j b hjb
    dsimp only [splitSubcubePart] at hjb
    split_ifs at hjb with hlt
    exact hv ⟨j.1, hlt⟩ b hjb

private lemma subcubeFinset_update_splitSubcubePart {q h : ℕ} (p : StarPattern q h) (a : Fin q) :
    subcubeFinset (Function.update (splitSubcubePart p) ⟨h, Nat.lt_succ_self h⟩ (some a)) =
      splitSubcubeAlongLast (subcubeFinset p) a := by
  have hnone : splitSubcubePart p ⟨h, Nat.lt_succ_self h⟩ = none := by
    simp [splitSubcubePart]
  ext v
  simp only [mem_subcubeFinset_update_iff_of_none hnone a v, subcubeFinset_splitSubcubePart,
    splitSubcubeAlongLast, liftSubcubeAlongLast, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def splitOneSubcube {q h : ℕ} (P : Finset (Finset (Fin h → Fin q)))
    (S₀ : Finset (Fin h → Fin q)) : Finset (Finset (Fin (h + 1) → Fin q)) :=
  ((P.erase S₀).image liftSubcubeAlongLast) ∪
    ((Finset.univ : Finset (Fin q)).image (splitSubcubeAlongLast S₀))

private lemma log_card_subcubeFinset {q h : ℕ} (hq : 2 ≤ q) (p : StarPattern q h) :
    h - Nat.log q (subcubeFinset p).card = fixedCount p := by
  rw [card_subcubeFinset, Nat.log_pow (by omega : 1 < q)]
  have hle := fixedCount_le p
  omega

private noncomputable def subcubeDeficit {q h : ℕ} (m : ℕ) (S : Finset (Fin h → Fin q)) : ℕ :=
  m - (h - Nat.log q S.card)

private lemma subcubeDeficit_lt_codim_ex {q h m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin h → Fin q))} (hP : IsSubcubePartitionLe q h m P)
    {S₀ : Finset (Fin h → Fin q)} (hS₀ : S₀ ∈ P)
    (hdef : 0 < subcubeDeficit (q := q) m S₀) :
    ∃ p₀ : StarPattern q h, fixedCount p₀ < m ∧ S₀ = subcubeFinset p₀ := by
  rcases (isSubcubeOfCodimLe_iff q h m S₀).mp (hP.1 S₀ hS₀) with ⟨p₀, hp₀, rfl⟩
  have hlog := log_card_subcubeFinset hq p₀
  dsimp only [subcubeDeficit] at hdef
  rw [hlog] at hdef
  exact ⟨p₀, by omega, rfl⟩

private lemma liftSubcubeAlongLast_ne_splitSubcubeAlongLast {q h m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin h → Fin q))} (hP : IsSubcubePartitionLe q h m P)
    {S₀ : Finset (Fin h → Fin q)} :
    ∀ S ∈ P.erase S₀, ∀ a : Fin q,
      liftSubcubeAlongLast S ≠ splitSubcubeAlongLast S₀ a := by
  intro S hS a heq
  have hS_mem : S ∈ P := (Finset.mem_erase.mp hS).2
  rcases (isSubcubeOfCodimLe_iff q h m S).mp (hP.1 S hS_mem) with ⟨p, _, rfl⟩
  obtain ⟨w, hw⟩ := nonempty_subcubeFinset (by omega : 1 ≤ q) p
  let b : Fin q := ⟨(a.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
  have hba : b ≠ a := fun h ↦ by
    have := congrArg Fin.val h; simp only [b] at this
    have ha := a.2
    by_cases hlast : a.1 + 1 = q
    · rw [hlast, Nat.mod_self] at this; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  let v : Fin (h + 1) → Fin q := fun j ↦
    if hj : j.1 < h then w ⟨j.1, hj⟩ else b
  have hv_lift : v ∈ liftSubcubeAlongLast (subcubeFinset p) := by
    rw [liftSubcubeAlongLast, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    convert hw using 1
    funext i
    simp [v, i.2]
  rw [heq, splitSubcubeAlongLast, Finset.mem_filter] at hv_lift
  have hv_b : v ⟨h, Nat.lt_succ_self h⟩ = b := by simp [v]
  exact hba (hv_b.symm.trans hv_lift.2.2)

private lemma liftSubcubeAlongLast_injective {q h : ℕ} (hq : 2 ≤ q) :
    Function.Injective (liftSubcubeAlongLast (q := q) (h := h)) := by
  intro S₁ S₂ heq
  ext w
  let v : Fin (h + 1) → Fin q := fun j ↦
    if hj : j.1 < h then w ⟨j.1, hj⟩ else ⟨0, by omega⟩
  have hv_eq : (fun i : Fin h ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = w := by
    funext i; simp [v, i.2]
  have hmem : v ∈ liftSubcubeAlongLast S₁ ↔ v ∈ liftSubcubeAlongLast S₂ := by rw [heq]
  simp only [liftSubcubeAlongLast, Finset.mem_filter, Finset.mem_univ, true_and, hv_eq] at hmem
  exact hmem

private lemma splitSubcubeAlongLast_injective {q h : ℕ} (hq : 2 ≤ q)
    (p₀ : StarPattern q h) :
    Function.Injective (splitSubcubeAlongLast (subcubeFinset p₀)) := by
  intro a₁ a₂ heq
  obtain ⟨w, hw⟩ := nonempty_subcubeFinset (by omega : 1 ≤ q) p₀
  let v : Fin (h + 1) → Fin q := fun j ↦
    if hj : j.1 < h then w ⟨j.1, hj⟩ else a₁
  have hv1 : v ∈ splitSubcubeAlongLast (subcubeFinset p₀) a₁ := by
    rw [splitSubcubeAlongLast, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, by simp [v]⟩
    convert hw using 1
    funext i; simp [v, i.2]
  rw [heq, splitSubcubeAlongLast, Finset.mem_filter] at hv1
  have hva : v ⟨h, Nat.lt_succ_self h⟩ = a₁ := by simp [v]
  exact hva.symm.trans hv1.2.2

private lemma splitOneSubcube_isSubcubePartitionLe {q h m : ℕ}
    {P : Finset (Finset (Fin h → Fin q))} (hP : IsSubcubePartitionLe q h m P)
    {S₀ : Finset (Fin h → Fin q)} (hS₀ : S₀ ∈ P)
    {p₀ : StarPattern q h} (hp₀_lt : fixedCount p₀ < m) (hp₀_eq : S₀ = subcubeFinset p₀) :
    IsSubcubePartitionLe q (h + 1) m (splitOneSubcube P S₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rw [splitOneSubcube, Finset.mem_union] at hT
    rcases hT with h1 | h2
    · rw [Finset.mem_image] at h1
      rcases h1 with ⟨S, hS, rfl⟩
      rcases (isSubcubeOfCodimLe_iff q h m S).mp (hP.1 S (Finset.mem_erase.mp hS).2) with
        ⟨p, hp, rfl⟩
      exact ⟨splitSubcubePart p, (fixedCount_splitSubcubePart p).symm ▸ hp,
        (subcubeFinset_splitSubcubePart p).symm⟩
    · rw [Finset.mem_image] at h2
      rcases h2 with ⟨a, _, rfl⟩
      refine ⟨Function.update (splitSubcubePart p₀) ⟨h, Nat.lt_succ_self h⟩ (some a), ?_, ?_⟩
      · rw [fixedCount_update_splitSubcubePart p₀ a]; omega
      · rw [subcubeFinset_update_splitSubcubePart p₀ a, ← hp₀_eq]
  · intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.mem_coe, splitOneSubcube, Finset.mem_union] at hT₁ hT₂
    rcases hT₁ with h1 | h1 <;> rcases hT₂ with h2 | h2
    · rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨S₁, hS₁, rfl⟩
      rcases h2 with ⟨S₂, hS₂, rfl⟩
      have hS₁₂ : S₁ ≠ S₂ := fun heq ↦ hne (congrArg liftSubcubeAlongLast heq)
      have hd := hP.2.1 (Finset.mem_erase.mp hS₁).2 (Finset.mem_erase.mp hS₂).2 hS₁₂
      change Disjoint (liftSubcubeAlongLast S₁) (liftSubcubeAlongLast S₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [liftSubcubeAlongLast, Finset.mem_filter] at hv₁ hv₂
      exact Finset.disjoint_left.mp hd hv₁.2 hv₂.2
    · rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨S₁, hS₁, rfl⟩
      rcases h2 with ⟨a₂, _, rfl⟩
      have hd := hP.2.1 (Finset.mem_erase.mp hS₁).2 hS₀ (Finset.mem_erase.mp hS₁).1
      change Disjoint (liftSubcubeAlongLast S₁) (splitSubcubeAlongLast S₀ a₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [liftSubcubeAlongLast, Finset.mem_filter] at hv₁
      rw [splitSubcubeAlongLast, Finset.mem_filter] at hv₂
      exact Finset.disjoint_left.mp hd hv₁.2 hv₂.2.1
    · rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨a₁, _, rfl⟩
      rcases h2 with ⟨S₂, hS₂, rfl⟩
      have hd := hP.2.1 hS₀ (Finset.mem_erase.mp hS₂).2 (Finset.mem_erase.mp hS₂).1.symm
      change Disjoint (splitSubcubeAlongLast S₀ a₁) (liftSubcubeAlongLast S₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [splitSubcubeAlongLast, Finset.mem_filter] at hv₁
      rw [liftSubcubeAlongLast, Finset.mem_filter] at hv₂
      exact Finset.disjoint_left.mp hd hv₁.2.1 hv₂.2
    · rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨a₁, _, rfl⟩
      rcases h2 with ⟨a₂, _, rfl⟩
      have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hne (congrArg (splitSubcubeAlongLast S₀) heq)
      change Disjoint (splitSubcubeAlongLast S₀ a₁) (splitSubcubeAlongLast S₀ a₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [splitSubcubeAlongLast, Finset.mem_filter] at hv₁ hv₂
      exact ha₁₂ (hv₁.2.2.symm.trans hv₂.2.2)
  · ext v
    simp only [Finset.mem_biUnion, splitOneSubcube, Finset.mem_union, Finset.mem_image,
      id_eq, Finset.mem_univ, iff_true]
    let w : Fin h → Fin q := fun i ↦ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hw : w ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ _
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨S, hSP, hwS⟩
    by_cases hSS₀ : S = S₀
    · subst hSS₀
      refine ⟨splitSubcubeAlongLast S (v ⟨h, Nat.lt_succ_self h⟩),
        Or.inr ⟨v ⟨h, Nat.lt_succ_self h⟩, trivial, rfl⟩, ?_⟩
      rw [splitSubcubeAlongLast, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwS, rfl⟩
    · refine ⟨liftSubcubeAlongLast S, Or.inl ⟨S, Finset.mem_erase.mpr ⟨hSS₀, hSP⟩, rfl⟩, ?_⟩
      rw [liftSubcubeAlongLast, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwS⟩

private lemma splitOneSubcube_isAPrimitive {q h : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin h → Fin q))} (hprim : IsAPrimitivePartition P)
    (S₀ : Finset (Fin h → Fin q)) :
    IsAPrimitivePartition (splitOneSubcube P S₀) := by
  rw [isAPrimitivePartition_iff]
  intro j
  by_cases hjh : j.1 < h
  · let i : Fin h := ⟨j.1, hjh⟩
    rcases hprim i with ⟨S, hSP, a, ha⟩
    by_cases hSS₀ : S = S₀
    · subst hSS₀
      let c : Fin q := ⟨0, by omega⟩
      refine ⟨splitSubcubeAlongLast S c,
        Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ c))), a,
        fun v hv ↦ ?_⟩
      rw [splitSubcubeAlongLast, Finset.mem_filter] at hv
      exact ha _ hv.2.1
    · refine ⟨liftSubcubeAlongLast S,
        Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hSS₀, hSP⟩))),
        a, fun v hv ↦ ?_⟩
      rw [liftSubcubeAlongLast, Finset.mem_filter] at hv
      exact ha _ hv.2
  · have hj_eq : j = ⟨h, Nat.lt_succ_self h⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.2) (Nat.le_of_not_lt hjh))
    subst hj_eq
    let c : Fin q := ⟨0, by omega⟩
    refine ⟨splitSubcubeAlongLast S₀ c,
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ c))), c,
      fun v hv ↦ (Finset.mem_filter.mp hv).2.2⟩

private lemma splitOneSubcube_potential {q h m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin h → Fin q))} (hP : IsSubcubePartitionLe q h m P)
    {S₀ : Finset (Fin h → Fin q)} (hS₀ : S₀ ∈ P)
    (hdef : 0 < subcubeDeficit (q := q) m S₀)
    {p₀ : StarPattern q h} (hp₀_eq : S₀ = subcubeFinset p₀) :
    (∑ S ∈ splitOneSubcube P S₀, geomSum q (subcubeDeficit (q := q) m S)) + 1 =
      ∑ S ∈ P, geomSum q (subcubeDeficit (q := q) m S) := by
  classical
  have hdisj_union : Disjoint ((P.erase S₀).image liftSubcubeAlongLast)
      ((Finset.univ : Finset (Fin q)).image (splitSubcubeAlongLast S₀)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨S, hS, rfl⟩
    rcases h2 with ⟨a, _, heq⟩
    exact liftSubcubeAlongLast_ne_splitSubcubeAlongLast hq hP S hS a heq.symm
  have hdef_lift : ∀ S ∈ P.erase S₀,
      subcubeDeficit (q := q) m (liftSubcubeAlongLast S) = subcubeDeficit (q := q) m S := by
    intro S hS
    rcases (isSubcubeOfCodimLe_iff q h m S).mp (hP.1 S (Finset.mem_erase.mp hS).2) with
      ⟨p, _, rfl⟩
    rw [← subcubeFinset_splitSubcubePart p]
    simp only [subcubeDeficit, log_card_subcubeFinset hq, fixedCount_splitSubcubePart]
  have hdef_split : ∀ a : Fin q,
      subcubeDeficit (q := q) m (splitSubcubeAlongLast S₀ a) =
        subcubeDeficit (q := q) m S₀ - 1 := by
    intro a
    rw [hp₀_eq, ← subcubeFinset_update_splitSubcubePart p₀ a]
    simp only [subcubeDeficit, log_card_subcubeFinset hq, fixedCount_update_splitSubcubePart]
    omega
  have hsum1 : ∑ T ∈ (P.erase S₀).image liftSubcubeAlongLast,
        geomSum q (subcubeDeficit (q := q) m T) =
      ∑ S ∈ P.erase S₀, geomSum q (subcubeDeficit (q := q) m S) := by
    rw [Finset.sum_image (fun S₁ _ S₂ _ h ↦ liftSubcubeAlongLast_injective hq h)]
    exact Finset.sum_congr rfl fun S hS ↦ congrArg (geomSum q) (hdef_lift S hS)
  have hsum2 : ∑ T ∈ (Finset.univ : Finset (Fin q)).image (splitSubcubeAlongLast S₀),
        geomSum q (subcubeDeficit (q := q) m T) =
      q * geomSum q (subcubeDeficit (q := q) m S₀ - 1) := by
    rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦
      splitSubcubeAlongLast_injective hq p₀ (hp₀_eq ▸ h))]
    calc
      ∑ a : Fin q, geomSum q (subcubeDeficit (q := q) m (splitSubcubeAlongLast S₀ a))
          = ∑ _a : Fin q, geomSum q (subcubeDeficit (q := q) m S₀ - 1) :=
            Finset.sum_congr rfl fun a _ ↦ congrArg (geomSum q) (hdef_split a)
      _ = q * geomSum q (subcubeDeficit (q := q) m S₀ - 1) := by simp
  have hgeom : geomSum q (subcubeDeficit (q := q) m S₀) =
      1 + q * geomSum q (subcubeDeficit (q := q) m S₀ - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : subcubeDeficit (q := q) m S₀ ≠ 0) with
      ⟨d, hd⟩
    rw [hd, geomSum_succ', Nat.succ_sub_one]
  rw [splitOneSubcube, Finset.sum_union hdisj_union, hsum1, hsum2,
    ← Finset.add_sum_erase P _ hS₀]
  omega

private lemma splitOneSubcube_spec {q h m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin h → Fin q))} (hP : IsSubcubePartitionLe q h m P)
    (hprim : IsAPrimitivePartition P)
    {S₀ : Finset (Fin h → Fin q)} (hS₀ : S₀ ∈ P)
    (hdef : 0 < subcubeDeficit (q := q) m S₀) :
    IsSubcubePartitionLe q (h + 1) m (splitOneSubcube P S₀) ∧
      IsAPrimitivePartition (splitOneSubcube P S₀) ∧
      (∑ S ∈ splitOneSubcube P S₀, geomSum q (subcubeDeficit (q := q) m S)) + 1 =
        ∑ S ∈ P, geomSum q (subcubeDeficit (q := q) m S) := by
  obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := subcubeDeficit_lt_codim_ex hq hP hS₀ hdef
  exact ⟨splitOneSubcube_isSubcubePartitionLe hP hS₀ hp₀_lt hp₀_eq,
    splitOneSubcube_isAPrimitive hq hprim S₀,
    splitOneSubcube_potential hq hP hS₀ hdef hp₀_eq⟩

private lemma deficit_split_induction {q m : ℕ} (hq : 2 ≤ q) :
    ∀ D : ℕ, ∀ (h : ℕ) (P : Finset (Finset (Fin h → Fin q))),
      IsSubcubePartitionLe q h m P →
      IsAPrimitivePartition P →
      (∑ S ∈ P, geomSum q (subcubeDeficit (q := q) m S)) = D →
      h + D ≤ nCoord q m := by
  intro D
  induction D with
  | zero =>
    intro h P hP hprim hD
    rw [add_zero]
    have hP_codim : IsSubcubePartition q h m P := by
      refine ⟨fun S hS ↦ ?_, hP.2.1, hP.2.2⟩
      rcases (isSubcubeOfCodimLe_iff q h m S).mp (hP.1 S hS) with ⟨p, hp, rfl⟩
      have hterm : geomSum q (subcubeDeficit (q := q) m (subcubeFinset p)) = 0 :=
        Finset.sum_eq_zero_iff.mp hD (subcubeFinset p) hS
      have hdef0 : subcubeDeficit (q := q) m (subcubeFinset p) = 0 := by
        by_contra hne
        have hpos : 0 < geomSum q (subcubeDeficit (q := q) m (subcubeFinset p)) :=
          geomSum_pos (Nat.pos_of_ne_zero hne)
        omega
      dsimp only [subcubeDeficit] at hdef0
      rw [log_card_subcubeFinset hq p] at hdef0
      exact ⟨p, by omega, rfl⟩
    by_contra hlt
    push Not at hlt
    have hz := cCoordStar_eq_zero_of_nCoord_lt' hq hlt
    have hpos : 0 < cCoordStar q h m := by
      classical
      rw [cCoordStar_def, Finset.card_pos]
      exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_codim, hprim⟩⟩
    omega
  | succ D ih =>
    intro h P hP hprim hD
    have hex : ∃ S₀ ∈ P, 0 < subcubeDeficit (q := q) m S₀ := by
      by_contra hno
      push Not at hno
      have hsum0 : (∑ S ∈ P, geomSum q (subcubeDeficit (q := q) m S)) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          have h0 : subcubeDeficit (q := q) m S = 0 := by have := hno S hS; omega
          simp [h0]
      omega
    rcases hex with ⟨S₀, hS₀, hdef⟩
    obtain ⟨hP', hprim', hsum'⟩ := splitOneSubcube_spec hq hP hprim hS₀ hdef
    have hD' : (∑ S ∈ splitOneSubcube P S₀, geomSum q (subcubeDeficit (q := q) m S)) = D := by
      omega
    have ih' := ih (h + 1) (splitOneSubcube P S₀) hP' hprim' hD'
    omega

private noncomputable def extendLeVec {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) : Fin n → Fin q := fun j ↦ by
  classical
  exact if hj : j ∈ H then w ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) else c

private lemma extendLeVec_apply_mem {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) {j : Fin n} (hj : j ∈ H) :
    extendLeVec H hH c w j = w ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) := by
  classical
  simp [extendLeVec, hj]

private lemma restrictLeVec_extendLeVec {q n h : ℕ} (H : Finset (Fin n)) (hH : H.card = h)
    (c : Fin q) (w : Fin h → Fin q) :
    (fun i ↦ extendLeVec H hH c w (H.orderEmbOfFin hH i)) = w := by
  funext i
  have hi : H.orderEmbOfFin hH i ∈ H := H.orderEmbOfFin_mem hH i
  have hEq : (⟨H.orderEmbOfFin hH i, hi⟩ : H) = H.orderIsoOfFin hH i := by
    ext; simp [Finset.coe_orderIsoOfFin_apply]
  rw [extendLeVec_apply_mem H hH c w hi, hEq, (H.orderIsoOfFin hH).symm_apply_apply i]

private lemma restrictSubcubeLe_none_of_notMem {q n : ℕ} (hq : 2 ≤ q)
    {P₀ : Finset (Finset (Fin n → Fin q))} {H : Finset (Fin n)} (hAct₀ : activeCoords P₀ = H)
    {S : Finset (Fin n → Fin q)} (hSP : S ∈ P₀) {p : StarPattern q n} (hSp : S = subcubeFinset p)
    {j : Fin n} (hj : j ∉ H) : p j = none := by
  by_contra hne
  have hsome : (p j).isSome := Option.isSome_iff_ne_none.mpr hne
  obtain ⟨a, ha⟩ := (exists_forall_mem_subcubeFinset_eq_iff hq p j).mpr hsome
  apply hj
  rw [← hAct₀, mem_activeCoords_iff]
  exact ⟨S, hSP, a, hSp ▸ ha⟩

private lemma restrictSubcubeLe_subcube_eq {q n h : ℕ} (hq : 2 ≤ q)
    {P₀ : Finset (Finset (Fin n → Fin q))} {H : Finset (Fin n)} (hAct₀ : activeCoords P₀ = H)
    (hH : H.card = h) {S : Finset (Fin n → Fin q)} (hSP : S ∈ P₀)
    {p : StarPattern q n} (hSp : S = subcubeFinset p) :
    (S.image fun v i ↦ v (H.orderEmbOfFin hH i)) =
      subcubeFinset (fun i ↦ p (H.orderEmbOfFin hH i)) ∧
    fixedCount (fun i ↦ p (H.orderEmbOfFin hH i)) = fixedCount p := by
  let proj : (Fin n → Fin q) → (Fin h → Fin q) := fun v i ↦ v (H.orderEmbOfFin hH i)
  let rPat : StarPattern q n → StarPattern q h := fun p i ↦ p (H.orderEmbOfFin hH i)
  have hp : ∀ {j}, j ∉ H → p j = none := fun hj ↦
    restrictSubcubeLe_none_of_notMem hq hAct₀ hSP hSp hj
  have hsub : S.image proj = subcubeFinset (rPat p) := by
    ext w
    rw [Finset.mem_image, mem_subcubeFinset_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ i a hia
      rw [hSp] at hv
      exact eq_of_mem_subcubeFinset_of_eq_some hv hia
    · intro hw
      refine ⟨extendLeVec H hH ⟨0, by omega⟩ w, ?_, restrictLeVec_extendLeVec H hH _ w⟩
      rw [hSp, mem_subcubeFinset_iff]
      intro j a hja
      by_cases hj : j ∈ H
      · have hEq : rPat p ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) = some a := by
          rw [← hja]
          dsimp only [rPat]
          rw [← Finset.coe_orderIsoOfFin_apply]
          exact congrArg p (congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩))
        rw [extendLeVec_apply_mem H hH _ w hj]
        exact hw ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) a hEq
      · rw [hp hj] at hja; simp at hja
  have hfix : fixedCount (rPat p) = fixedCount p := by
    rw [fixedCount_def, fixedCount_def]
    refine Finset.card_bij (fun i _ ↦ H.orderEmbOfFin hH i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ heq; exact (H.orderEmbOfFin hH).injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjH : j ∈ H := by
        by_contra hnot
        rw [hp hnot] at hj; simp at hj
      refine ⟨(H.orderIsoOfFin hH).symm ⟨j, hjH⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [rPat]
        rw [← Finset.coe_orderIsoOfFin_apply]
        rwa [congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hjH⟩)]
      · rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hjH⟩)
  exact ⟨hsub, hfix⟩

private lemma restrictSubcubeLe_lift_res {q n m h : ℕ} (hq : 2 ≤ q)
    {P₀ : Finset (Finset (Fin n → Fin q))} (hP₀ : IsSubcubePartitionLe q n m P₀)
    {H : Finset (Fin n)} (hAct₀ : activeCoords P₀ = H) (hH : H.card = h)
    {S : Finset (Fin n → Fin q)} (hSP : S ∈ P₀) :
    (Finset.univ.filter fun v : Fin n → Fin q ↦
      (fun i ↦ v (H.orderEmbOfFin hH i)) ∈
        S.image (fun v i ↦ v (H.orderEmbOfFin hH i))) = S := by
  rcases (isSubcubeOfCodimLe_iff q n m S).mp (hP₀.1 S hSP) with ⟨p, _, hSp⟩
  obtain ⟨hsub, _⟩ := restrictSubcubeLe_subcube_eq hq hAct₀ hH hSP hSp
  rw [hsub, hSp]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subcubeFinset_iff]
  constructor
  · intro hv j a hja
    by_cases hj : j ∈ H
    · have hEq : p (H.orderEmbOfFin hH ((H.orderIsoOfFin hH).symm ⟨j, hj⟩)) = some a := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        rwa [congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩)]
      have hv1 := hv ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) a hEq
      have hjEq : H.orderEmbOfFin hH ((H.orderIsoOfFin hH).symm ⟨j, hj⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((H.orderIsoOfFin hH).apply_symm_apply ⟨j, hj⟩)
      simpa [hjEq] using hv1
    · rw [restrictSubcubeLe_none_of_notMem hq hAct₀ hSP hSp hj] at hja; simp at hja
  · intro hv i a hia
    exact hv (H.orderEmbOfFin hH i) a hia

private lemma restrictSubcubeLe_spec {q n m h : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartitionLe q n m P)
    {H : Finset (Fin n)} (hAct : activeCoords P = H) (hH : H.card = h) :
    IsSubcubePartitionLe q h m (P.image fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH i)) ∧
      IsAPrimitivePartition (P.image fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH i)) ∧
      (∀ P₁ P₂ : Finset (Finset (Fin n → Fin q)),
        IsSubcubePartitionLe q n m P₁ → IsSubcubePartitionLe q n m P₂ →
        activeCoords P₁ = H → activeCoords P₂ = H →
        (P₁.image fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH i)) =
          (P₂.image fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH i)) →
        P₁ = P₂) ∧
      ((∀ S ∈ P, IsSubcubeOfCodim q n m S) ↔
        ∀ S' ∈ P.image (fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH i)),
          IsSubcubeOfCodim q h m S') := by
  classical
  let proj : (Fin n → Fin q) → (Fin h → Fin q) := fun v i ↦ v (H.orderEmbOfFin hH i)
  let resP : Finset (Finset (Fin h → Fin q)) := P.image (Finset.image proj)
  have hpart : IsSubcubePartitionLe q h m resP := by
    refine ⟨?_, ?_, ?_⟩
    · intro S' hS'
      rw [Finset.mem_image] at hS'
      rcases hS' with ⟨S, hSP, rfl⟩
      rcases (isSubcubeOfCodimLe_iff q n m S).mp (hP.1 S hSP) with ⟨p, hp, hSp⟩
      obtain ⟨hsub, hfix⟩ := restrictSubcubeLe_subcube_eq hq hAct hH hSP hSp
      exact ⟨fun i ↦ p (H.orderEmbOfFin hH i), hfix.symm ▸ hp, hsub⟩
    · intro S₁' hS₁' S₂' hS₂' hne
      rw [Finset.mem_coe, Finset.mem_image] at hS₁' hS₂'
      rcases hS₁' with ⟨S₁, hS₁, rfl⟩
      rcases hS₂' with ⟨S₂, hS₂, rfl⟩
      have hd := hP.2.1 hS₁ hS₂ (fun heq ↦ hne (congrArg _ heq))
      change Disjoint (S₁.image proj) (S₂.image proj)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      let v := extendLeVec H hH ⟨0, by omega⟩ w
      have hvEq := restrictLeVec_extendLeVec H hH (⟨0, by omega⟩ : Fin q) w
      have hv₁ : v ∈ S₁ := by
        rw [← restrictSubcubeLe_lift_res hq hP hAct hH hS₁, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [hvEq]⟩
      have hv₂ : v ∈ S₂ := by
        rw [← restrictSubcubeLe_lift_res hq hP hAct hH hS₂, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [hvEq]⟩
      exact Finset.disjoint_left.mp hd hv₁ hv₂
    · ext w
      simp only [Finset.mem_biUnion, resP, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      let v := extendLeVec H hH ⟨0, by omega⟩ w
      have hvEq := restrictLeVec_extendLeVec H hH (⟨0, by omega⟩ : Fin q) w
      have hw : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ _
      rw [Finset.mem_biUnion] at hw
      rcases hw with ⟨S, hSP, hwS⟩
      exact ⟨S.image proj, ⟨S, hSP, rfl⟩, Finset.mem_image.mpr ⟨v, hwS, hvEq⟩⟩
  have hprim : IsAPrimitivePartition resP := by
    rw [isAPrimitivePartition_iff]
    intro i
    have hjH : H.orderEmbOfFin hH i ∈ activeCoords P := by
      rw [hAct]; exact H.orderEmbOfFin_mem hH i
    rw [mem_activeCoords_iff] at hjH
    rcases hjH with ⟨S, hSP, a, ha⟩
    refine ⟨S.image proj, Finset.mem_image_of_mem _ hSP, a, fun w hw ↦ ?_⟩
    rw [Finset.mem_image] at hw
    rcases hw with ⟨v, hvS, rfl⟩
    exact ha v hvS
  have hinj : ∀ P₁ P₂ : Finset (Finset (Fin n → Fin q)),
      IsSubcubePartitionLe q n m P₁ → IsSubcubePartitionLe q n m P₂ →
      activeCoords P₁ = H → activeCoords P₂ = H →
      (P₁.image fun S ↦ S.image proj) = (P₂.image fun S ↦ S.image proj) → P₁ = P₂ := by
    intro P₁ P₂ hP₁ hP₂ hAct₁ hAct₂ heq
    have hrec : ∀ P₀ : Finset (Finset (Fin n → Fin q)),
        IsSubcubePartitionLe q n m P₀ → activeCoords P₀ = H →
        P₀ = (P₀.image fun S ↦ S.image proj).image
          fun S' ↦ Finset.univ.filter fun v : Fin n → Fin q ↦ proj v ∈ S' := by
      intro P₀ hP₀ hAct₀
      ext S
      rw [Finset.mem_image]
      constructor
      · intro hSP
        exact ⟨S.image proj, Finset.mem_image_of_mem _ hSP,
          restrictSubcubeLe_lift_res hq hP₀ hAct₀ hH hSP⟩
      · rintro ⟨S', hS', rfl⟩
        rw [Finset.mem_image] at hS'
        rcases hS' with ⟨T, hTP, rfl⟩
        rwa [restrictSubcubeLe_lift_res hq hP₀ hAct₀ hH hTP]
    rw [hrec P₁ hP₁ hAct₁, hrec P₂ hP₂ hAct₂, heq]
  have hcodim_iff : (∀ S ∈ P, IsSubcubeOfCodim q n m S) ↔
      ∀ S' ∈ resP, IsSubcubeOfCodim q h m S' := by
    constructor
    · intro hall S' hS'
      rw [Finset.mem_image] at hS'
      rcases hS' with ⟨S, hSP, rfl⟩
      rcases (isSubcubeOfCodim_iff q n m S).mp (hall S hSP) with ⟨p, hp, hSp⟩
      obtain ⟨hsub, hfix⟩ := restrictSubcubeLe_subcube_eq hq hAct hH hSP hSp
      exact ⟨fun i ↦ p (H.orderEmbOfFin hH i), hfix.trans hp, hsub⟩
    · intro hall S hSP
      rcases (isSubcubeOfCodimLe_iff q n m S).mp (hP.1 S hSP) with ⟨p, _, hSp⟩
      obtain ⟨hsub, hfix⟩ := restrictSubcubeLe_subcube_eq hq hAct hH hSP hSp
      have hS' := hall (S.image proj) (Finset.mem_image_of_mem _ hSP)
      rcases hS' with ⟨p', hp', hSp'⟩
      have heq_p := subcubeFinset_injective hq (hsub.symm.trans hSp')
      exact ⟨p, hfix.symm.trans (heq_p ▸ hp'), hSp⟩
  exact ⟨hpart, hprim, hinj, hcodim_iff⟩

private lemma cCoordLe_split_strict_card_activeCoords {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartitionLe q n m P)
    (hnot : ¬ IsSubcubePartition q n m P) :
    (activeCoords P).card ≤ nCoord q m - 1 := by
  classical
  let imgP := P.image fun S ↦ S.image fun v i ↦ v ((activeCoords P).orderEmbOfFin rfl i)
  obtain ⟨hP', hprim', _, hcodim⟩ := restrictSubcubeLe_spec hq hP (H := activeCoords P) rfl rfl
  have hnot_codim : ¬ ∀ S' ∈ imgP, IsSubcubeOfCodim q (activeCoords P).card m S' := by
    intro h
    apply hnot
    exact ⟨hcodim.mpr h, hP.2.1, hP.2.2⟩
  push Not at hnot_codim
  rcases hnot_codim with ⟨S₀', hS₀', hnot_S₀'⟩
  have hdef_pos : 0 < subcubeDeficit (q := q) m S₀' := by
    rcases (isSubcubeOfCodimLe_iff q (activeCoords P).card m S₀').mp (hP'.1 S₀' hS₀') with
      ⟨p₀, hp₀, rfl⟩
    dsimp only [subcubeDeficit]
    rw [log_card_subcubeFinset hq p₀]
    by_contra h0
    apply hnot_S₀'
    exact ⟨p₀, by omega, rfl⟩
  let D := ∑ S ∈ imgP, geomSum q (subcubeDeficit (q := q) m S)
  have hD_pos : 1 ≤ D := by
    have h1 : 1 ≤ geomSum q (subcubeDeficit (q := q) m S₀') := geomSum_pos hdef_pos
    have h2 : geomSum q (subcubeDeficit (q := q) m S₀') ≤ D :=
      Finset.single_le_sum (f := fun S ↦ geomSum q (subcubeDeficit (q := q) m S))
        (fun _ _ ↦ Nat.zero_le _) hS₀'
    omega
  have hbound := deficit_split_induction hq D (activeCoords P).card imgP hP' hprim' rfl
  omega

/-- Let $q, m$ be fixed positive integers with $q > 1$. Then as $n \to \infty$,
the number $c_q^{\mathrm{coord}\le}(n, m)$ of partitions of $\mathbf{Z}_q^n$ into subcubes of
dimension at least $n - m$ is asymptotically equal to $n^{(q^m - 1)/(q - 1)}$:
$$c_q^{\mathrm{coord}\le}(n, m) \sim n^{\frac{q^m - 1}{q - 1}}.$$ -/
theorem cCoordLe_isEquivalent {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (cCoordLe q n m : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ ((q ^ m - 1) / (q - 1))) := by
  classical
  have hN_pos : 1 ≤ nCoord q m := by
    rw [nCoord_eq_geomSum hq]
    exact le_trans hm (le_geomSum (by omega) m)
  let N := nCoord q m
  let extraCount : ℕ → ℕ := fun n ↦
    (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
      IsSubcubePartitionLe q n m P ∧ ¬ IsSubcubePartition q n m P).card
  have hc_split : ∀ n : ℕ, cCoordLe q n m = cCoord q n m + extraCount n := fun n ↦ by
    rw [cCoordLe_def, cCoord_def]
    dsimp only [extraCount]
    have hpart : (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
          IsSubcubePartitionLe q n m P) =
        (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
          IsSubcubePartition q n m P) ∪
        (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
          IsSubcubePartitionLe q n m P ∧ ¬ IsSubcubePartition q n m P) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ if hc : IsSubcubePartition q n m P then Or.inl hc else Or.inr ⟨h, hc⟩,
        fun h ↦ h.elim (fun hc ↦ hc.isSubcubePartitionLe) (fun h ↦ h.1)⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
          IsSubcubePartition q n m P)
        (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
          IsSubcubePartitionLe q n m P ∧ ¬ IsSubcubePartition q n m P) := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hextra_bound : ∀ n : ℕ, extraCount n ≤
      ∑ h ∈ Finset.range N, n.choose h * cCoordLeStar q h m := fun n ↦ by
    let extraSet := Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
      IsSubcubePartitionLe q n m P ∧ ¬ IsSubcubePartition q n m P
    have hmem_range : ∀ P ∈ extraSet, (activeCoords P).card ∈ Finset.range N := fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_range]
      have hle := cCoordLe_split_strict_card_activeCoords hq hP.2.1 hP.2.2
      omega
    rw [show extraCount n = extraSet.card from rfl,
      Finset.card_eq_sum_card_fiberwise (f := fun P ↦ (activeCoords P).card)
        (s := extraSet) (t := Finset.range N) hmem_range]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    let fibH := Finset.univ.filter fun H : Finset (Fin n) ↦ H.card = h
    have hfib_card : fibH.card = n.choose h := by
      have hEq : fibH = (Finset.univ : Finset (Fin n)).powersetCard h := by
        ext H; simp [fibH, Finset.mem_powersetCard]
      rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hHmem : ∀ P ∈ extraSet.filter (fun P ↦ (activeCoords P).card = h),
        activeCoords P ∈ fibH := fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := activeCoords)
      (s := extraSet.filter fun P ↦ (activeCoords P).card = h) (t := fibH) hHmem]
    calc
      ∑ H ∈ fibH,
          ((extraSet.filter fun P ↦ (activeCoords P).card = h).filter
            fun P ↦ activeCoords P = H).card
          ≤ ∑ _H ∈ fibH, cCoordLeStar q h m := by
        refine Finset.sum_le_sum fun H hH ↦ ?_
        rw [Finset.mem_filter] at hH
        rw [cCoordLeStar_def]
        refine Finset.card_le_card_of_injOn
          (fun P ↦ P.image fun S ↦ S.image fun v i ↦ v (H.orderEmbOfFin hH.2 i)) ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, extraSet] at hP ⊢
          have hspec := restrictSubcubeLe_spec hq hP.1.1.1 hP.2 hH.2
          exact ⟨hspec.1, hspec.2.1⟩
        · intro P₁ hP₁ P₂ hP₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            extraSet] at hP₁ hP₂
          have hspec := restrictSubcubeLe_spec hq hP₁.1.1.1 hP₁.2 hH.2
          exact hspec.2.2.1 P₁ P₂ hP₁.1.1.1 hP₂.1.1.1 hP₁.2 hP₂.2 heq
      _ = n.choose h * cCoordLeStar q h m := by simp [hfib_card]
  have hmain := th_asymp (q := q) (m := m) hq
  have hdiv : (q ^ m - 1) / (q - 1) = N := by
    rw [← geomSum_eq_div (m := m) hq, ← nCoord_eq_geomSum hq]
  have hextra_o : (fun n : ℕ ↦ (extraCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((q ^ m - 1) / (q - 1))) := by
    rw [hdiv]
    have hsum_o : (fun n : ℕ ↦ ∑ h ∈ Finset.range N,
        (n.choose h : ℝ) * (cCoordLeStar q h m : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ N) := by
      have hsum' : (∑ h ∈ Finset.range N,
          fun n : ℕ ↦ (n.choose h : ℝ) * (cCoordLeStar q h m : ℝ)) =o[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ N) := by
        refine Asymptotics.IsLittleO.sum fun h hh ↦ ?_
        rw [Finset.mem_range] at hh
        have hpow : (fun n : ℕ ↦ (n : ℝ) ^ h) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ N) :=
          (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hh).natCast_atTop
        have hbig : (fun n : ℕ ↦ (n.choose h : ℝ) * (cCoordLeStar q h m : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ h) :=
          ((isTheta_choose h).isBigO.const_mul_left (cCoordLeStar q h m : ℝ)).congr_left
            fun n ↦ mul_comm _ _
        exact hbig.trans_isLittleO hpow
      exact hsum'.congr_left fun n ↦ by simp [Finset.sum_apply]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsum_o
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
    have hnn : 0 ≤ (extraCount n : ℝ) := Nat.cast_nonneg _
    have hle : (extraCount n : ℝ) ≤
        ∑ h ∈ Finset.range N, (n.choose h : ℝ) * (cCoordLeStar q h m : ℝ) := by
      exact_mod_cast hextra_bound n
    have hsum_nn : 0 ≤ ∑ h ∈ Finset.range N, (n.choose h : ℝ) * (cCoordLeStar q h m : ℝ) :=
      Finset.sum_nonneg fun h _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hsum_nn] using hle
  have hfun_eq : (fun n : ℕ ↦ (cCoordLe q n m : ℝ)) =
      (fun n : ℕ ↦ (cCoord q n m : ℝ)) + (fun n : ℕ ↦ (extraCount n : ℝ)) := by
    funext n
    simp only [Pi.add_apply, hc_split n, Nat.cast_add]
  rw [hfun_eq]
  simpa only [add_comm] using hextra_o.add_isEquivalent hmain

end CorollaryAtLeast

end Papers.arxiv_2411_04479
