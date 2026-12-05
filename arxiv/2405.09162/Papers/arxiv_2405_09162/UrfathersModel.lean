module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v1),
   https://arxiv.org/abs/2405.09162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.TableauSoundness
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Powerset

/-!
# Identity Urfathers, Branch Kripke Models, and Model Existence for `TAB_IB`

Formalization of identity urfathers $v_\Theta(i)$ and their domain $\mathrm{dom}(v_\Theta)$ on a
tableau branch, closure and invariance properties of $\mathrm{dom}(v_\Theta)$ and $v_\Theta$, the
finite symmetric Kripke model $\mathcal{M}^\Theta = (W^\Theta, R^\Theta, V^\Theta)$ built from an
open saturated branch of $\mathbf{TAB}_{\mathbf{IB}}$, and the model existence lemma establishing
truth of quasi-subformulas of the root formula at their identity urfathers.

## Main declarations

- `Papers.arxiv_2405_09162.inUrfatherDom`, `Papers.arxiv_2405_09162.identityUrfather`,
  `Papers.arxiv_2405_09162.identityUrfatherComp`, `Papers.arxiv_2405_09162.IsIdentityUrfather`:
  domain $\mathrm{dom}(v_\Theta)$, identity-urfather map $v_\Theta$, computable realization, and
  identity-urfather predicate.
- `Papers.arxiv_2405_09162.inUrfatherDom_of_root`,
  `Papers.arxiv_2405_09162.inUrfatherDom_of_genRel`,
  `Papers.arxiv_2405_09162.mem_items_identityUrfather_of_quasiSubformula`,
  `Papers.arxiv_2405_09162.identityUrfather_eq_of_nom_mem`,
  `Papers.arxiv_2405_09162.isIdentityUrfather_iff`: structural properties of
  $\mathrm{dom}(v_\Theta)$ and $v_\Theta$.
- `Papers.arxiv_2405_09162.UrfatherWorld`, `Papers.arxiv_2405_09162.rootUrfather`,
  `Papers.arxiv_2405_09162.natCard_urfatherWorld_le`, `Papers.arxiv_2405_09162.branchModel`,
  `Papers.arxiv_2405_09162.branchModel_isSymm`: finite symmetric branch model
  $\mathcal{M}^\Theta$ with world-cardinality bound $2^{|\mathrm{QSub}(\varphi_0)|}$.
- `Papers.arxiv_2405_09162.branchModel_satisfies_of_mem`,
  `Papers.arxiv_2405_09162.branchModel_satisfies_rootFormula`: model existence lemma for open
  saturated $\mathbf{TAB}_{\mathbf{IB}}$ branches.

## Source correspondence

- `main.tex` (`\label{subseccomp}`, Definition `defiur` and
  lines 569–579): `inUrfatherDom`, `identityUrfather`, `identityUrfatherComp`,
  `IsIdentityUrfather`, `inUrfatherDom_spec`, `identityUrfather_earliest`,
  `identityUrfather_eq_of_isTwin`.
- `main.tex` (`\label{subseccomp}`, Lemmas `lemrightiur`,
  `lemiursucc`, `lemiurcl`, `lemiureq`, `lemiurid`, lines 582–622): `inUrfatherDom_of_root`,
  `isIdentityUrfather_rootNom`, `inUrfatherDom_of_genRel`,
  `mem_items_identityUrfather_of_quasiSubformula`, `identityUrfather_eq_of_nom_mem`,
  `isIdentityUrfather_iff`,
  `Papers.arxiv_2405_09162.ReachableInv.isIdentityUrfather_iff_eq`.
- `main.tex` (`\label{subseccomp}`, Definition `defIBtableaumodel`,
  lines 624–639): `UrfatherWorld`, `rootUrfather`, `natCard_urfatherWorld_le`, `branchModel`,
  `branchModel_isSymm`.
- `main.tex` (`\label{subseccomp}`, Lemma `lemmodelexistIB`,
  lines 643–663): `branchModel_satisfies_of_mem`, `branchModel_satisfies_rootFormula`.

## Formalization notes

None in this module. (The $\varphi = \neg \diamondsuit \psi$ case of
`branchModel_satisfies_of_mem` uses the general `boxSym` clause of `IsSaturatedIB`; see
`Papers/arxiv_2405_09162/README.md` (`## Formalization Notes`).)
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v

section IdentityUrfathers

variable {P : Type u} {N : Type v}

/-- Domain $\mathrm{dom}(v_\Theta)$ of the identity-urfather map on branch state `s`: nominal `i`
has been introduced on `s` and admits an introduced twin `j` that is a quasi-urfather. -/
def inUrfatherDom (s : BranchState P N) (i : N) : Prop :=
  i ∈ s.introList ∧ ∃ j ∈ s.introList, IsTwin s j i ∧ IsQuasiUrfather s j

/-- Definitional expansion of `inUrfatherDom`. -/
lemma inUrfatherDom_def (s : BranchState P N) (i : N) :
    inUrfatherDom s i =
      (i ∈ s.introList ∧ ∃ j ∈ s.introList, IsTwin s j i ∧ IsQuasiUrfather s j) := rfl

/-- Unfolding characterization of `inUrfatherDom`. -/
@[simp, grind =]
theorem inUrfatherDom_iff {s : BranchState P N} {i : N} :
    inUrfatherDom s i ↔
      i ∈ s.introList ∧ ∃ j ∈ s.introList, IsTwin s j i ∧ IsQuasiUrfather s j := Iff.rfl

/-- Decidability of membership in `inUrfatherDom s` when equality on `P` and `N` is decidable. -/
instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    Decidable (inUrfatherDom s i) :=
  decidable_of_iff ((decide (i ∈ s.introList) &&
    s.introList.any (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))) = true)
    (by simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, inUrfatherDom])

/-- Identity urfather $v_\Theta(i)$ of nominal `i` on branch state `s`: the earliest nominal `j` in
`s.introList` that is both a twin of `i` and a quasi-urfather, defaulting to `s.rootNom` outside
`inUrfatherDom s`. -/
noncomputable def identityUrfather (s : BranchState P N) (i : N) : N := by
  classical
  exact (s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))).getD s.rootNom

/-- Definitional expansion of `identityUrfather`. -/
lemma identityUrfather_def (s : BranchState P N) (i : N) :
    identityUrfather s i = by
      classical
      exact (s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))).getD
        s.rootNom := rfl

/-- Computable realization of `identityUrfather` when equality on `P` and `N` is decidable. -/
def identityUrfatherComp [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) : N :=
  (s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))).getD s.rootNom

/-- Definitional expansion of `identityUrfatherComp`. -/
lemma identityUrfatherComp_def [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    identityUrfatherComp s i =
      (s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))).getD s.rootNom :=
  rfl

/-- `identityUrfatherComp` agrees pointwise with `identityUrfather`. -/
@[simp, grind =]
theorem identityUrfatherComp_eq [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    identityUrfatherComp s i = identityUrfather s i := by
  rw [identityUrfatherComp_def, identityUrfather_def]
  congr 2; ext j; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]

/-- Rewrite `identityUrfather` to `identityUrfatherComp` under decidable equality. -/
theorem identityUrfather_eq_comp [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    identityUrfather s i = identityUrfatherComp s i := (identityUrfatherComp_eq s i).symm

/-- Predicate asserting that `i` is an identity urfather on `s`, i.e., `i = v_Θ(k)` for some
`k ∈ dom(v_Θ)`. -/
def IsIdentityUrfather (s : BranchState P N) (i : N) : Prop :=
  ∃ k : N, inUrfatherDom s k ∧ identityUrfather s k = i

/-- Definitional expansion of `IsIdentityUrfather`. -/
lemma isIdentityUrfather_def (s : BranchState P N) (i : N) :
    IsIdentityUrfather s i = ∃ k : N, inUrfatherDom s k ∧ identityUrfather s k = i := rfl

private theorem find_identityUrfather_eq_some {s : BranchState P N} {i : N}
    (h : inUrfatherDom s i) :
    (by classical
        exact s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j))) =
      some (identityUrfather s i) := by
  classical
  obtain ⟨_, j, hj_mem, hj_twin, hj_qur⟩ := inUrfatherDom_iff.mp h
  have hisSome :
      (s.introList.find? (fun m ↦ decide (IsTwin s m i ∧ IsQuasiUrfather s m))).isSome :=
    List.find?_isSome.mpr ⟨j, hj_mem, decide_eq_true ⟨hj_twin, hj_qur⟩⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hisSome
  have heq : identityUrfather s i = u := by rw [identityUrfather_def, hu]; rfl
  rw [heq, hu]

/-- Whenever `i ∈ dom(v_Θ)`, `identityUrfather s i` belongs to `s.introList`, is a twin of `i`, and
is a quasi-urfather on `s`. -/
theorem inUrfatherDom_spec {s : BranchState P N} {i : N} (h : inUrfatherDom s i) :
    identityUrfather s i ∈ s.introList ∧ IsTwin s (identityUrfather s i) i ∧
      IsQuasiUrfather s (identityUrfather s i) := by
  classical
  have hfind := find_identityUrfather_eq_some h
  have hpred := of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
  exact ⟨List.mem_of_find?_eq_some hfind, hpred.1, hpred.2⟩

/-- If `i ∈ dom(v_Θ)` and `identityUrfather s i = u`, then `u` and `i` are twins on `s`. -/
theorem isTwin_of_identityUrfather_eq {s : BranchState P N} {i u : N}
    (hi : inUrfatherDom s i) (hu : identityUrfather s i = u) : IsTwin s u i :=
  hu ▸ (inUrfatherDom_spec hi).2.1

/-- Earliest-introduction characterization of `identityUrfather s i` via prefix splitting of
`s.introList`. -/
theorem identityUrfather_earliest {s : BranchState P N} {i : N} (h : inUrfatherDom s i) :
    ∃ l₁ l₂ : List N, s.introList = l₁ ++ identityUrfather s i :: l₂ ∧
      ∀ j ∈ l₁, ¬ (IsTwin s j i ∧ IsQuasiUrfather s j) := by
  classical
  obtain ⟨_, l₁, l₂, hlist, hbefore⟩ :=
    List.find?_eq_some_iff_append.mp (find_identityUrfather_eq_some h)
  refine ⟨l₁, l₂, hlist, fun j hj ↦ ?_⟩
  simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hbefore j hj

/-- Twins have identical identity urfathers on `s`. -/
theorem identityUrfather_eq_of_isTwin {s : BranchState P N} {i j : N} (h : IsTwin s i j) :
    identityUrfather s i = identityUrfather s j := by
  classical
  rw [identityUrfather_def, identityUrfather_def]; congr 2; ext m; rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, isTwin_iff, isTwin_iff.mp h]

end IdentityUrfathers

section UrfatherProperties

variable {P : Type u} {N : Type v}

private theorem isQuasiUrfather_of_root {s : BranchState P N} {i : N} (hinv : ReachableInv s)
    (hi : i = s.rootNom ∨ HybridFormula.OccursIn i s.rootFormula) : IsQuasiUrfather s i := by
  rw [isQuasiUrfather_def]; intro j k hne hji hki
  have heq : ∀ {x : N}, Relation.ReflTransGen (GenRel s) x i → x = i := fun hxi ↦ by
    rcases Relation.ReflTransGen.cases_tail hxi with rfl | ⟨_, _, hmi⟩
    · rfl
    · exact absurd hmi (hinv.not_genRel_of_root hi)
  exact absurd ((heq hji).trans (heq hki).symm) hne

/-- Every nominal occurring in the root item `@_{rootNom} rootFormula` belongs to `dom(v_Θ)`. -/
theorem inUrfatherDom_of_root {s : BranchState P N} {i : N} (hinv : ReachableInv s)
    (hi : i = s.rootNom ∨ HybridFormula.OccursIn i s.rootFormula) : inUrfatherDom s i := by
  have hi_mem : i ∈ s.introList :=
    hi.elim (fun h ↦ h ▸ hinv.rootNom_mem_introList) hinv.rootFormula_occurs_mem_introList
  exact ⟨hi_mem, i, hi_mem, isTwin_refl s i, isQuasiUrfather_of_root hinv hi⟩

/-- The root nominal `s.rootNom` is an identity urfather and equals its own identity urfather. -/
theorem isIdentityUrfather_rootNom {s : BranchState P N} (hinv : ReachableInv s) :
    IsIdentityUrfather s s.rootNom ∧ identityUrfather s s.rootNom = s.rootNom := by
  classical
  obtain ⟨tail, hpref⟩ := hinv.introList_prefix
  let pred : N → Bool := fun j ↦ decide (IsTwin s j s.rootNom ∧ IsQuasiUrfather s j)
  have hpred : pred s.rootNom = true :=
    decide_eq_true ⟨isTwin_refl s s.rootNom, isQuasiUrfather_of_root hinv (Or.inl rfl)⟩
  have heq : identityUrfather s s.rootNom = s.rootNom := by
    change (s.introList.find? pred).getD s.rootNom = s.rootNom
    rw [hpref, List.cons_append, List.find?_cons_of_pos hpred]; rfl
  exact ⟨⟨s.rootNom, inUrfatherDom_of_root hinv (Or.inl rfl), heq⟩, heq⟩

private theorem mem_introList_of_reflTransGen {s : BranchState P N} {k i : N}
    (hinv : ReachableInv s) (hki : Relation.ReflTransGen (GenRel s) k i)
    (hi : i ∈ s.introList) : k ∈ s.introList := by
  rcases Relation.ReflTransGen.cases_head hki with rfl | ⟨_, hkm, _⟩
  · exact hi
  · exact hinv.occurs_mem_introList _ (genRel_iff.mp hkm) k (Or.inl rfl)

/-- Every nominal generated in one $\prec_\Theta$-step from a quasi-urfather belongs to
`dom(v_Θ)`. -/
theorem inUrfatherDom_of_genRel {s : BranchState P N} {i j : N} (hinv : ReachableInv s)
    (hi : IsQuasiUrfather s i) (hgen : GenRel s i j) : inUrfatherDom s j := by
  have hi_mem : i ∈ s.introList :=
    hinv.occurs_mem_introList _ (genRel_iff.mp hgen) i (Or.inl rfl)
  have hj_mem : j ∈ s.introList := hinv.occurs_mem_introList _ (genRel_iff.mp hgen) j
    (BranchItem.occursIn_iff.mpr (Or.inr (by simp)))
  classical
  by_cases hj_qur : IsQuasiUrfather s j
  · exact ⟨hj_mem, j, hj_mem, isTwin_refl s j, hj_qur⟩
  · rw [isQuasiUrfather_def] at hj_qur; push Not at hj_qur
    obtain ⟨k₁, k₂, hne, hk₁j, hk₂j, htwin⟩ := hj_qur
    have hsplit : ∀ {x : N}, Relation.ReflTransGen (GenRel s) x j →
        x = j ∨ Relation.ReflTransGen (GenRel s) x i := fun hxj ↦ by
      rcases Relation.ReflTransGen.cases_tail hxj with rfl | ⟨y, hxy, hyj⟩
      · exact Or.inl rfl
      · exact Or.inr (hinv.gen_unique_parent y i j hyj hgen ▸ hxy)
    rcases hsplit hk₁j with rfl | hk₁i
    · rcases hsplit hk₂j with rfl | hk₂i
      · exact absurd rfl hne
      · exact ⟨hj_mem, k₂, mem_introList_of_reflTransGen hinv hk₂i hi_mem,
          htwin.symm, IsQuasiUrfather.of_reflTransGen hk₂i hi⟩
    · rcases hsplit hk₂j with rfl | hk₂i
      · exact ⟨hj_mem, k₁, mem_introList_of_reflTransGen hinv hk₁i hi_mem,
          htwin, IsQuasiUrfather.of_reflTransGen hk₁i hi⟩
      · exact absurd htwin (hi k₁ k₂ hne hk₁i hk₂i)

/-- Quasi-subformulas of `s.rootFormula` true at `i ∈ dom(v_Θ)` transfer to `identityUrfather s i`
with `isAcc = false`. -/
theorem mem_items_identityUrfather_of_quasiSubformula {s : BranchState P N} {i : N}
    {φ : HybridFormula P N} {b : Bool} (hinv : ReachableInv s) (hdom : inUrfatherDom s i)
    (hq : HybridFormula.IsQuasiSubformula φ s.rootFormula) (hmem : ⟨i, φ, b⟩ ∈ s.items) :
    ⟨identityUrfather s i, φ, false⟩ ∈ s.items := by
  have htrue : φ ∈ trueSet s i := mem_trueSet_iff.mpr ⟨⟨b, hmem⟩, hq⟩
  rw [← isTwin_iff.mp (inUrfatherDom_spec hdom).2.1] at htrue
  exact (hinv.mem_trueSet_iff_false.mp htrue).1

/-- On a reachable `IB`-saturated branch state, `@_i j ∈ Θ` implies `v_Θ(i) = v_Θ(j)`. -/
theorem identityUrfather_eq_of_nom_mem {s : BranchState P N} {i j : N} {b : Bool}
    (hinv : ReachableInv s) (hsat : IsSaturatedIB s) (hmem : ⟨i, .nom j, b⟩ ∈ s.items) :
    identityUrfather s i = identityUrfather s j := by
  have hi_mem : i ∈ s.introList := hinv.occurs_mem_introList _ hmem i (Or.inl rfl)
  rw [isSaturatedIB_def] at hsat; obtain ⟨hcom, href, _, _, _⟩ := hsat
  rw [isSaturatedCommon_def] at hcom; obtain ⟨_, _, _, _, _, _, hid⟩ := hcom
  have hji : ⟨j, .nom i, false⟩ ∈ s.items := hid i j (.nom i) b (href i hi_mem) hmem
  refine identityUrfather_eq_of_isTwin (isTwin_iff.mpr (Set.ext fun φ ↦ ?_))
  simp only [hinv.mem_trueSet_iff_false]
  exact ⟨fun ⟨hφ, hq⟩ ↦ ⟨hid i j φ b hφ hmem, hq⟩, fun ⟨hφ, hq⟩ ↦ ⟨hid j i φ false hφ hji, hq⟩⟩

/-- A nominal `i` is an identity urfather on `s` iff `i ∈ dom(v_Θ)` and `v_Θ(i) = i`. -/
theorem isIdentityUrfather_iff {s : BranchState P N} {i : N} :
    IsIdentityUrfather s i ↔ inUrfatherDom s i ∧ identityUrfather s i = i := by
  refine ⟨?_, fun ⟨hi, heq⟩ ↦ ⟨i, hi, heq⟩⟩
  rintro ⟨k, hk, rfl⟩
  obtain ⟨hmem, htwin, hqur⟩ := inUrfatherDom_spec hk
  exact ⟨⟨hmem, identityUrfather s k, hmem, isTwin_refl s _, hqur⟩,
    identityUrfather_eq_of_isTwin htwin⟩

/-- On a reachable branch state `s`, a nominal `i` is an identity urfather iff `v_Θ(i) = i`. -/
theorem ReachableInv.isIdentityUrfather_iff_eq {s : BranchState P N} (hinv : ReachableInv s)
    {i : N} : IsIdentityUrfather s i ↔ identityUrfather s i = i := by
  refine ⟨fun h ↦ (isIdentityUrfather_iff.mp h).2, fun heq ↦ ?_⟩
  classical
  cases hfind :
      s.introList.find? (fun j ↦ decide (IsTwin s j i ∧ IsQuasiUrfather s j)) with
  | none =>
    have hroot : identityUrfather s i = s.rootNom := by
      rw [identityUrfather_def, hfind]; rfl
    exact (hroot.symm.trans heq) ▸ (isIdentityUrfather_rootNom hinv).1
  | some j =>
    have hj_mem : j ∈ s.introList := List.mem_of_find?_eq_some hfind
    have hj_pred := of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
    have hj_eq : identityUrfather s i = j := by
      rw [identityUrfather_def, hfind]; rfl
    have hji : j = i := hj_eq.symm.trans heq
    exact isIdentityUrfather_iff.mpr
      ⟨⟨hji ▸ hj_mem, j, hj_mem, hj_pred.1, hj_pred.2⟩, heq⟩

/-- Decidability of `IsIdentityUrfather s i` when equality on `P` and `N` is decidable. -/
instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    Decidable (IsIdentityUrfather s i) :=
  decidable_of_iff (inUrfatherDom s i ∧ identityUrfatherComp s i = i)
    (by rw [identityUrfatherComp_eq, isIdentityUrfather_iff])

/-- Every identity urfather belongs to `inUrfatherDom s`. -/
theorem IsIdentityUrfather.inUrfatherDom {s : BranchState P N} {i : N}
    (h : IsIdentityUrfather s i) : inUrfatherDom s i := (isIdentityUrfather_iff.mp h).1

/-- Every identity urfather is fixed by `identityUrfather s`. -/
theorem IsIdentityUrfather.identityUrfather_eq {s : BranchState P N} {i : N}
    (h : IsIdentityUrfather s i) : identityUrfather s i = i := (isIdentityUrfather_iff.mp h).2

/-- Every identity urfather is a quasi-urfather on `s`. -/
theorem IsIdentityUrfather.isQuasiUrfather {s : BranchState P N} {i : N}
    (h : IsIdentityUrfather s i) : IsQuasiUrfather s i :=
  h.identityUrfather_eq ▸ (inUrfatherDom_spec h.inUrfatherDom).2.2

/-- Every identity urfather belongs to `s.introList`. -/
theorem IsIdentityUrfather.mem_introList {s : BranchState P N} {i : N}
    (h : IsIdentityUrfather s i) : i ∈ s.introList := h.inUrfatherDom.1

end UrfatherProperties

section BranchModel

variable {P : Type u} {N : Type v}

/-- World carrier $W^\Theta$ of the branch model: nominals that are identity urfathers on `s`. -/
abbrev UrfatherWorld (s : BranchState P N) : Type v := {i : N // IsIdentityUrfather s i}

/-- Root world $i_0 \in W^\Theta$ of the branch model on a reachable state. -/
def rootUrfather {s : BranchState P N} (hinv : ReachableInv s) : UrfatherWorld s :=
  ⟨s.rootNom, (isIdentityUrfather_rootNom hinv).1⟩

/-- Underlying nominal of `rootUrfather hinv`. -/
@[simp, grind =]
theorem rootUrfather_coe {s : BranchState P N} (hinv : ReachableInv s) :
    (rootUrfather hinv : N) = s.rootNom := rfl

/-- `UrfatherWorld s` is finite since every identity urfather belongs to `s.introList`. -/
instance (s : BranchState P N) : Finite (UrfatherWorld s) := by
  have _ : Finite {x : N | x ∈ s.introList} := s.introList.finite_toSet
  exact Finite.of_injective
    (fun u : UrfatherWorld s ↦ (⟨u.1, u.2.mem_introList⟩ : {x : N | x ∈ s.introList}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- The number of identity-urfather worlds on `s` is at most $2^{|\mathrm{QSub}(\varphi_0)|}$. -/
theorem natCard_urfatherWorld_le [DecidableEq P] [DecidableEq N] (s : BranchState P N) :
    Nat.card (UrfatherWorld s) ≤ 2 ^ s.rootFormula.quasiSubformulas.card := by
  let f : UrfatherWorld s →
      {A : Finset (HybridFormula P N) // A ∈ s.rootFormula.quasiSubformulas.powerset} :=
    fun u ↦ ⟨trueFinset s u.1, Finset.mem_powerset.mpr (trueFinset_subset_quasiSubformulas s u.1)⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
    have heq := identityUrfather_eq_of_isTwin (isTwin_iff_trueFinset_eq.mpr (Subtype.mk.inj h))
    rw [u₁.2.identityUrfather_eq, u₂.2.identityUrfather_eq] at heq; exact Subtype.ext heq
  calc
    Nat.card (UrfatherWorld s)
      ≤ Nat.card {A : Finset (HybridFormula P N) // A ∈ s.rootFormula.quasiSubformulas.powerset} :=
      Nat.card_le_card_of_injective f hf_inj
    _ = s.rootFormula.quasiSubformulas.powerset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = 2 ^ s.rootFormula.quasiSubformulas.card := Finset.card_powerset _

/-- Kripke model $\mathcal{M}^\Theta = (W^\Theta, R^\Theta, V^\Theta)$ constructed from a reachable
branch state `s`. -/
noncomputable def branchModel {s : BranchState P N} (hinv : ReachableInv s) :
    HybridModel P N (UrfatherWorld s) where
  R := {p | ∃ i j : N, inUrfatherDom s i ∧ inUrfatherDom s j ∧
    (∃ b : Bool, ⟨i, .dia (.nom j), b⟩ ∈ s.items) ∧
    ((identityUrfather s i = p.1.1 ∧ identityUrfather s j = p.2.1) ∨
      (identityUrfather s j = p.1.1 ∧ identityUrfather s i = p.2.1))}
  val p := {u | ∃ i : N, inUrfatherDom s i ∧ (∃ b : Bool, ⟨i, .var p, b⟩ ∈ s.items) ∧
    identityUrfather s i = u.1}
  nom j := by
    classical
    exact if hj : inUrfatherDom s j then ⟨identityUrfather s j, ⟨j, hj, rfl⟩⟩ else rootUrfather hinv

/-- Characterization of the accessibility relation $R^\Theta$ in `branchModel`. -/
@[simp, grind =]
theorem mem_branchModel_R_iff {s : BranchState P N} (hinv : ReachableInv s)
    {u w : UrfatherWorld s} :
    (u, w) ∈ (branchModel hinv).R ↔
      ∃ i j : N, inUrfatherDom s i ∧ inUrfatherDom s j ∧
        (∃ b : Bool, ⟨i, .dia (.nom j), b⟩ ∈ s.items) ∧
        ((identityUrfather s i = u.1 ∧ identityUrfather s j = w.1) ∨
          (identityUrfather s j = u.1 ∧ identityUrfather s i = w.1)) := Iff.rfl

/-- Characterization of the propositional valuation $V^\Theta(p)$ in `branchModel`. -/
@[simp, grind =]
theorem mem_branchModel_val_iff {s : BranchState P N} (hinv : ReachableInv s)
    {p : P} {u : UrfatherWorld s} :
    u ∈ (branchModel hinv).val p ↔
      ∃ i : N, inUrfatherDom s i ∧ (∃ b : Bool, ⟨i, .var p, b⟩ ∈ s.items) ∧
        identityUrfather s i = u.1 := Iff.rfl

/-- Nominal valuation in `branchModel` for nominals inside `dom(v_Θ)`. -/
theorem branchModel_nom_of_inUrfatherDom {s : BranchState P N} (hinv : ReachableInv s)
    {j : N} (hj : inUrfatherDom s j) :
    (branchModel hinv).nom j = ⟨identityUrfather s j, ⟨j, hj, rfl⟩⟩ := by
  classical simp only [branchModel]; split_ifs; rfl

/-- Nominal valuation in `branchModel` for nominals outside `dom(v_Θ)`. -/
theorem branchModel_nom_of_not_inUrfatherDom {s : BranchState P N} (hinv : ReachableInv s)
    {j : N} (hj : ¬ inUrfatherDom s j) : (branchModel hinv).nom j = rootUrfather hinv := by
  classical simp only [branchModel]; split_ifs; rfl

/-- The accessibility relation $R^\Theta$ of `branchModel` is symmetric. -/
theorem branchModel_isSymm {s : BranchState P N} (hinv : ReachableInv s) :
    (branchModel hinv).R.IsSymm :=
  ⟨fun _ _ h ↦
    let ⟨i, j, hi, hj, hb, hdir⟩ := (mem_branchModel_R_iff hinv).mp h
    (mem_branchModel_R_iff hinv).mpr ⟨i, j, hi, hj, hb, (hdir.imp And.symm And.symm).symm⟩⟩

/-- Decidability of the branch-model accessibility relation `(u, w) ∈ (branchModel hinv).R`. -/
instance [DecidableEq P] [DecidableEq N] {s : BranchState P N} (hinv : ReachableInv s)
    (u w : UrfatherWorld s) : Decidable ((u, w) ∈ (branchModel hinv).R) := by
  refine decidable_of_iff
    (∃ i ∈ s.introList, ∃ j ∈ s.introList, inUrfatherDom s i ∧ inUrfatherDom s j ∧
      (∃ b : Bool, ⟨i, .dia (.nom j), b⟩ ∈ s.items) ∧
      ((identityUrfatherComp s i = u.1 ∧ identityUrfatherComp s j = w.1) ∨
        (identityUrfatherComp s j = u.1 ∧ identityUrfatherComp s i = w.1))) ?_
  rw [mem_branchModel_R_iff]; simp only [identityUrfatherComp_eq]
  exact ⟨fun ⟨i, _, j, _, hi, hj, hb, hdir⟩ ↦ ⟨i, j, hi, hj, hb, hdir⟩,
    fun ⟨i, j, hi, hj, hb, hdir⟩ ↦ ⟨i, hi.1, j, hj.1, hi, hj, hb, hdir⟩⟩

/-- Decidability of the branch-model valuation `u ∈ (branchModel hinv).val p`. -/
instance [DecidableEq P] [DecidableEq N] {s : BranchState P N} (hinv : ReachableInv s)
    (p : P) (u : UrfatherWorld s) : Decidable (u ∈ (branchModel hinv).val p) := by
  refine decidable_of_iff (∃ i ∈ s.introList, inUrfatherDom s i ∧
    (∃ b : Bool, ⟨i, .var p, b⟩ ∈ s.items) ∧ identityUrfatherComp s i = u.1) ?_
  rw [mem_branchModel_val_iff]; simp only [identityUrfatherComp_eq]
  exact ⟨fun ⟨i, _, hi, hb, heq⟩ ↦ ⟨i, hi, hb, heq⟩,
    fun ⟨i, hi, hb, heq⟩ ↦ ⟨i, hi.1, hi, hb, heq⟩⟩

end BranchModel

section ModelExistence

variable {P : Type u} {N : Type v}

private theorem occursIn_of_isQuasiSubformula {j : N} {φ ψ : HybridFormula P N}
    (hq : HybridFormula.IsQuasiSubformula φ ψ) (hocc : HybridFormula.OccursIn j φ) :
    HybridFormula.OccursIn j ψ := by
  rw [HybridFormula.isQuasiSubformula_def] at hq
  rcases hq with hsub | ⟨χ, rfl, hsub⟩
  · exact HybridFormula.OccursIn.of_isSubformula hsub hocc
  · rw [HybridFormula.occursIn_neg] at hocc; exact HybridFormula.OccursIn.of_isSubformula hsub hocc

/-- **Model existence lemma** for $\mathbf{TAB}_{\mathbf{IB}}$: on any reachable, open,
$\mathbf{IB}$-saturated branch state `s`, every quasi-subformula `φ` of `s.rootFormula` occurring at
an identity urfather `u` holds at `u` in `branchModel hinv`. -/
theorem branchModel_satisfies_of_mem {s : BranchState P N}
    (hinv : ReachableInv s) (hopen : IsOpenState s) (hsat : IsSaturatedIB s)
    {u : UrfatherWorld s} {φ : HybridFormula P N} {b : Bool}
    (hq : HybridFormula.IsQuasiSubformula φ s.rootFormula) (hmem : ⟨u.1, φ, b⟩ ∈ s.items) :
    (branchModel hinv).Satisfies u φ := by
  have hsat_ib := hsat; rw [isSaturatedIB_def] at hsat_ib
  obtain ⟨hcom, href, _, hboxSym, hdiaIB⟩ := hsat_ib
  rw [isSaturatedCommon_def] at hcom; obtain ⟨hnn, hand, hnand, hndia, hat, hnat, _⟩ := hcom
  have main : ∀ (n : ℕ) {ψ : HybridFormula P N} {w : UrfatherWorld s} {c : Bool},
      ψ.size ≤ n → HybridFormula.IsQuasiSubformula ψ s.rootFormula →
      ⟨w.1, ψ, c⟩ ∈ s.items → (branchModel hinv).Satisfies w ψ := by
    intro n; induction n with
    | zero => intro ψ _ _ hle _ _; exact absurd hle (not_le_of_gt ψ.size_pos)
    | succ n ih =>
      intro ψ w c hle hqψ hmemψ; cases ψ with
      | var p =>
        rw [HybridModel.satisfies_var, mem_branchModel_val_iff]
        exact ⟨w.1, w.2.inUrfatherDom, ⟨c, hmemψ⟩, w.2.identityUrfather_eq⟩
      | nom j =>
        have hj_dom : inUrfatherDom s j := inUrfatherDom_of_root hinv
          (Or.inr (occursIn_of_isQuasiSubformula hqψ (HybridFormula.occursIn_nom j j |>.mpr rfl)))
        have heq : identityUrfather s w.1 = identityUrfather s j :=
          identityUrfather_eq_of_nom_mem hinv hsat hmemψ
        rw [w.2.identityUrfather_eq] at heq
        rw [HybridModel.satisfies_nom, branchModel_nom_of_inUrfatherDom hinv hj_dom]
        exact Subtype.ext heq
      | and ψ₁ ψ₂ =>
        obtain ⟨h₁, h₂⟩ := hand w.1 ψ₁ ψ₂ c hmemψ
        simp only [HybridFormula.size_and] at hle
        exact (HybridModel.satisfies_and _ _ _ _).mpr
          ⟨ih (by omega) hqψ.and_left h₁, ih (by omega) hqψ.and_right h₂⟩
      | dia θ =>
        have hmem_f : ⟨w.1, θ.dia, false⟩ ∈ s.items :=
          (hinv.mem_trueSet_iff_false.mp (mem_trueSet_iff.mpr ⟨⟨c, hmemψ⟩, hqψ⟩)).1
        obtain ⟨j, hgen_it, hj_θ⟩ := hdiaIB w.1 θ hmem_f w.2.isQuasiUrfather
        have hj_dom : inUrfatherDom s j :=
          inUrfatherDom_of_genRel hinv w.2.isQuasiUrfather (genRel_iff.mpr hgen_it)
        let v : UrfatherWorld s := ⟨identityUrfather s j, ⟨j, hj_dom, rfl⟩⟩
        have hwv : (w, v) ∈ (branchModel hinv).R := (mem_branchModel_R_iff hinv).mpr
          ⟨w.1, j, w.2.inUrfatherDom, hj_dom, ⟨true, hgen_it⟩,
            Or.inl ⟨w.2.identityUrfather_eq, rfl⟩⟩
        have hv_θ : ⟨v.1, θ, false⟩ ∈ s.items :=
          mem_items_identityUrfather_of_quasiSubformula hinv hj_dom hqψ.of_dia hj_θ
        simp only [HybridFormula.size_dia] at hle
        exact (HybridModel.satisfies_dia _ _ _).mpr ⟨v, hwv, ih (by omega) hqψ.of_dia hv_θ⟩
      | «at» j θ =>
        have hj_dom : inUrfatherDom s j := inUrfatherDom_of_root hinv
          (Or.inr (occursIn_of_isQuasiSubformula hqψ
            (HybridFormula.occursIn_at j j θ |>.mpr (Or.inl rfl))))
        let v : UrfatherWorld s := ⟨identityUrfather s j, ⟨j, hj_dom, rfl⟩⟩
        have hv_θ : ⟨v.1, θ, false⟩ ∈ s.items :=
          mem_items_identityUrfather_of_quasiSubformula hinv hj_dom hqψ.of_at (hat w.1 j θ c hmemψ)
        simp only [HybridFormula.size_at] at hle
        rw [HybridModel.satisfies_at, branchModel_nom_of_inUrfatherDom hinv hj_dom]
        exact ih (by omega) hqψ.of_at hv_θ
      | neg χ =>
        cases χ with
        | var p =>
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_var, mem_branchModel_val_iff]
          rintro ⟨i, hi_dom, ⟨_, hi_mem⟩, hi_eq⟩
          have hw_p : ⟨w.1, .var p, false⟩ ∈ s.items :=
            hi_eq ▸ mem_items_identityUrfather_of_quasiSubformula hinv hi_dom hqψ.of_neg hi_mem
          exact isOpenState_iff.mp hopen (isClosedState_of_mem hw_p hmemψ)
        | nom j =>
          have hj_dom : inUrfatherDom s j := inUrfatherDom_of_root hinv
            (Or.inr (occursIn_of_isQuasiSubformula hqψ
              (by simp only [HybridFormula.occursIn_neg, HybridFormula.occursIn_nom])))
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_nom,
            branchModel_nom_of_inUrfatherDom hinv hj_dom]
          intro hweq
          have hw_j : ⟨w.1, .nom j, false⟩ ∈ s.items := (congrArg Subtype.val hweq) ▸
            mem_items_identityUrfather_of_quasiSubformula hinv hj_dom hqψ.of_neg (href j hj_dom.1)
          exact isOpenState_iff.mp hopen (isClosedState_of_mem hw_j hmemψ)
        | neg θ =>
          simp only [HybridFormula.size_neg] at hle
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_neg, not_not]
          exact ih (by omega) hqψ.of_neg.of_neg (hnn w.1 θ c hmemψ)
        | and ψ₁ ψ₂ =>
          have hpos₁ : 0 < ψ₁.size := ψ₁.size_pos
          have hpos₂ : 0 < ψ₂.size := ψ₂.size_pos
          simp only [HybridFormula.size_neg, HybridFormula.size_and] at hle
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_and]
          rcases hnand w.1 ψ₁ ψ₂ c hmemψ with h₁ | h₂
          · have hs₁ := ih (by simp only [HybridFormula.size_neg]; omega) hqψ.neg_and_left h₁
            exact fun h ↦ (HybridModel.satisfies_neg _ _ _).mp hs₁ h.1
          · have hs₂ := ih (by simp only [HybridFormula.size_neg]; omega) hqψ.neg_and_right h₂
            exact fun h ↦ (HybridModel.satisfies_neg _ _ _).mp hs₂ h.2
        | dia θ =>
          simp only [HybridFormula.size_neg, HybridFormula.size_dia] at hle
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_dia]
          rintro ⟨v, hwv, hv_sat⟩
          obtain ⟨i', j', hi'_dom, hj'_dom, ⟨b', hd_mem⟩, hdir⟩ :=
            (mem_branchModel_R_iff hinv).mp hwv
          have hw_true : θ.dia.neg ∈ trueSet s w.1 := mem_trueSet_iff.mpr ⟨⟨c, hmemψ⟩, hqψ⟩
          have hv_nθ : ⟨v.1, θ.neg, false⟩ ∈ s.items := by
            rcases hdir with ⟨hi'_eq, hj'_eq⟩ | ⟨hj'_eq, hi'_eq⟩
            · have htwin_w : IsTwin s w.1 i' := isTwin_of_identityUrfather_eq hi'_dom hi'_eq
              have hi'_ndia : ⟨i', θ.dia.neg, false⟩ ∈ s.items :=
                (hinv.mem_trueSet_iff_false.mp ((isTwin_iff.mp htwin_w) ▸ hw_true)).1
              exact hj'_eq ▸ mem_items_identityUrfather_of_quasiSubformula hinv hj'_dom
                hqψ.of_neg_dia (hndia i' j' θ false b' hi'_ndia hd_mem)
            · have htwin_w : IsTwin s w.1 j' := isTwin_of_identityUrfather_eq hj'_dom hj'_eq
              have hj'_ndia : ⟨j', θ.dia.neg, false⟩ ∈ s.items :=
                (hinv.mem_trueSet_iff_false.mp ((isTwin_iff.mp htwin_w) ▸ hw_true)).1
              exact hi'_eq ▸ mem_items_identityUrfather_of_quasiSubformula hinv hi'_dom
                hqψ.of_neg_dia (hboxSym j' i' θ false b' hj'_ndia hd_mem)
          have hv_neg : (branchModel hinv).Satisfies v θ.neg :=
            ih (by simp only [HybridFormula.size_neg]; omega) hqψ.of_neg_dia hv_nθ
          exact (HybridModel.satisfies_neg _ _ _).mp hv_neg hv_sat
        | «at» j θ =>
          have hj_dom : inUrfatherDom s j := inUrfatherDom_of_root hinv
            (Or.inr (occursIn_of_isQuasiSubformula hqψ
              (by simp only [HybridFormula.occursIn_neg, HybridFormula.occursIn_at, true_or])))
          let v : UrfatherWorld s := ⟨identityUrfather s j, ⟨j, hj_dom, rfl⟩⟩
          have hv_nθ : ⟨v.1, θ.neg, false⟩ ∈ s.items :=
            mem_items_identityUrfather_of_quasiSubformula hinv hj_dom hqψ.of_neg_at
              (hnat w.1 j θ c hmemψ)
          simp only [HybridFormula.size_neg, HybridFormula.size_at] at hle
          have hv_neg : (branchModel hinv).Satisfies v θ.neg :=
            ih (by simp only [HybridFormula.size_neg]; omega) hqψ.of_neg_at hv_nθ
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_at,
            branchModel_nom_of_inUrfatherDom hinv hj_dom]
          exact (HybridModel.satisfies_neg _ _ _).mp hv_neg
  exact main φ.size le_rfl hq hmem

/-- On any reachable, open, $\mathbf{IB}$-saturated branch state `s`, the root formula
`s.rootFormula` holds at `rootUrfather hinv` in `branchModel hinv`. -/
theorem branchModel_satisfies_rootFormula {s : BranchState P N}
    (hinv : ReachableInv s) (hopen : IsOpenState s) (hsat : IsSaturatedIB s) :
    (branchModel hinv).Satisfies (rootUrfather hinv) s.rootFormula :=
  branchModel_satisfies_of_mem hinv hopen hsat
    (HybridFormula.isSubformula_self s.rootFormula).isQuasiSubformula
    hinv.root_mem_items

end ModelExistence

end Papers.arxiv_2405_09162
