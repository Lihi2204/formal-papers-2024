module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sabelli, "A topological reading of
   inductive and coinductive definitions in Dependent Type Theory", arXiv:2404.03494,
   https://arxiv.org/abs/2404.03494. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.OfFn
public import Papers.arxiv_2404_03494.IntensionalMF

/-!
# Topological (Co)Induction and Mutual Encodability with (Co)Inductive Predicates

This module formalizes Section 3.3 of Pietro Sabelli, *A topological reading of
inductive and coinductive definitions in Dependent Type Theory* (`arXiv:2404.03494`), covering
basic topologies (`Definition 4`), inductively generated basic covers and coinductively generated
positivity relations, the Baire space basic topology (`Example 1`), externalized rules (`Lemma
2`), proof-relevant covers and positivity relations, and the mutual encodability
theorem (`Theorem 1`, lines 671–708) in both levels of the Minimalist Foundation.

## Main declarations

- `Papers.arxiv_2404_03494.BasicTopology`: point-free basic topology `(A, ◁, ⋉)` consisting of a
  basic cover and a compatible positivity relation.
- `Papers.arxiv_2404_03494.RuleSet.eCov`, `Papers.arxiv_2404_03494.RuleSet.ePosRel`,
  `Papers.arxiv_2404_03494.RuleSet.ePosPred`,
  `Papers.arxiv_2404_03494.RuleSet.generatedBasicTopology`: extensional inductively generated
  basic cover, coinductively generated positivity relation, positivity predicate `Pos(a)`, and the
  induced basic topology structure.
- `Papers.arxiv_2404_03494.baireRuleSet`, `Papers.arxiv_2404_03494.baireBasicTopology`,
  `Papers.arxiv_2404_03494.mem_baire_ePosRel_iff_exists_spread`: Baire space formal topology on
  `List ℕ` and its spread characterization (`Example 1`).
- `Papers.arxiv_2404_03494.PIndCov`, `Papers.arxiv_2404_03494.PCoIndPos`: proof-relevant
  inductive basic cover and coinductive positivity relation.
- `Papers.arxiv_2404_03494.RuleSet.eInd_eq_eCov_empty`,
  `Papers.arxiv_2404_03494.RuleSet.eCoInd_eq_ePosPred`,
  `Papers.arxiv_2404_03494.RuleSet.eCov_eq_eInd_withReflexivity`,
  `Papers.arxiv_2404_03494.RuleSet.mem_ePosRel_iff_mem_eCoInd_restrict`,
  `Papers.arxiv_2404_03494.pIndCovEquivPIndWithReflexivity`,
  `Papers.arxiv_2404_03494.pIndEquivPIndCovEmpty`,
  `Papers.arxiv_2404_03494.pCoIndEquivPCoIndPosUnit`: mutual encodability between topological
  (co)induction and (co)inductive predicates in both levels (`Theorem 1`).

## Source correspondence

- `main.tex` (Section 3.3):
  - Definition 4 (`BasicTopology`),
    rules `\textsf{F-}\vartriangleleft`–`\textsf{E-}\vartriangleleft` (`RuleSet.eCov`) and
    `\textsf{F-}\ltimes`–`\textsf{I-}\ltimes` (`RuleSet.ePosRel`).
  - Example 1 (`baireRuleSet`, `baireBasicTopology`, `mem_baire_ePosRel_iff_exists_spread`).
  - Lemma 2: `RuleSet.eCov_eq_lfp`, `RuleSet.ePosRel_eq_gfp`.
  - Theorem 1 (lines 671–708): `RuleSet.eInd_eq_eCov_empty`, `RuleSet.eCoInd_eq_ePosPred`,
    `RuleSet.eCov_eq_eInd_withReflexivity`, `RuleSet.mem_ePosRel_iff_mem_eCoInd_restrict`,
    `pIndCovEquivPIndWithReflexivity`, `encodedElCov_rf`, `encodedElCov_tr`,
    `pIndEquivPIndCovEmpty`, `pCoIndEquivPCoIndPosUnit`.

## Formalization Notes

- Definition 4 (`main.tex`, lines 485 and 487) states cotransitivity
  with the reversed implication `x \ltimes V \Rightarrow x \in U`
  (`printed_pos_cotrans_counterexample`) and compatibility with conclusion
  `\exists x \in V, x \ltimes U` rather than `\exists x \in V, x \in U`
  (`printed_compat_counterexample`). `BasicTopology` uses the standard Formal Topology
  formulations under which `RuleSet.generatedBasicTopology` holds for every axiom set. See
  `README.md#formalization-notes`.
-/

@[expose] public section

universe u v w z z'

namespace Papers.arxiv_2404_03494

/-- A point-free basic topology `(A, ◁, ⋉)` on a set `A` of basic opens (`Definition 4`),
consisting of a basic cover relation `cov` and a compatible positivity relation `pos`. -/
structure BasicTopology (A : Type u) where
  /-- Basic cover relation `a ◁ V` between basic opens `a : A` and subsets `V : Set A`. -/
  cov : A → Set A → Prop
  /-- Positivity relation `a ⋉ V` between basic opens `a : A` and subsets `V : Set A`. -/
  pos : A → Set A → Prop
  /-- Reflexivity of basic cover: `a ∈ V → a ◁ V`. -/
  cov_refl : ∀ {a : A} {V : Set A}, a ∈ V → cov a V
  /-- Transitivity of basic cover: `a ◁ U → (∀ x ∈ U, x ◁ V) → a ◁ V`. -/
  cov_trans : ∀ {a : A} {U V : Set A}, cov a U → (∀ x ∈ U, cov x V) → cov a V
  /-- Coreflexivity of positivity: `a ⋉ V → a ∈ V`. -/
  pos_corefl : ∀ {a : A} {V : Set A}, pos a V → a ∈ V
  /-- Cotransitivity of positivity: `a ⋉ U → (∀ x, x ⋉ U → x ∈ V) → a ⋉ V`. -/
  pos_cotrans : ∀ {a : A} {U V : Set A}, pos a U → (∀ x : A, pos x U → x ∈ V) → pos a V
  /-- Compatibility between positivity and basic cover: `a ⋉ V → a ◁ U → ∃ x ∈ V, x ∈ U`. -/
  compat : ∀ {a : A} {U V : Set A}, pos a V → cov a U → ∃ x ∈ V, x ∈ U

namespace RuleSet

section ExtensionalTopology

variable {A : Type u} (R : RuleSet.{u, v} A)

/-- Parameterized derivability operator `Der_{I,C,V}(P) = V ∪ Der_{I,C}(P)`. -/
def derSetWith (V P : Set A) : Set A :=
  V ∪ R.derSet P

/-- Parameterized confutability operator `Conf_{I,C,V}(P) = V ∩ Conf_{I,C}(P)`. -/
def confSetWith (V P : Set A) : Set A :=
  V ∩ R.confSet P

/-- Monotone order endomorphism bundling `derSetWith V`. -/
def derHomWith (V : Set A) : Set A →o Set A where
  toFun := R.derSetWith V
  monotone' _ _ hPQ := Set.union_subset_union_right V (R.derSet_mono hPQ)

/-- Monotone order endomorphism bundling `confSetWith V`. -/
def confHomWith (V : Set A) : Set A →o Set A where
  toFun := R.confSetWith V
  monotone' _ _ hPQ := Set.inter_subset_inter_right V (R.confSet_mono hPQ)

/-- Inductive membership relation for the inductively generated basic cover `a ◁_{I,C} V`. -/
inductive ECovMem (V : Set A) : A → Prop where
  | rf (a : A) (h : a ∈ V) : ECovMem V a
  | tr (a : A) (i : R.I a) (h : ∀ x ∈ R.C a i, ECovMem V x) : ECovMem V a

/-- Extensional inductively generated basic cover `- ◁_{I,C} V : Set A`. -/
def eCov (V : Set A) : Set A :=
  {a | ECovMem R V a}

/-- Extensional coinductively generated positivity relation `- ⋉_{I,C} V : Set A`. -/
def ePosRel (V : Set A) : Set A :=
  (R.confHomWith V).gfp

/-- Coinductively generated positivity predicate `Pos_{I,C}(a) := a ⋉_{I,C} A`. -/
def ePosPred : Set A :=
  R.ePosRel Set.univ

/-- Reflexivity rule `\textsf{I\textsubscript{rf}-}\vartriangleleft`: `a ∈ V → a ∈ eCov V`. -/
theorem eCov_refl {V : Set A} {a : A} (ha : a ∈ V) : a ∈ R.eCov V :=
  ECovMem.rf a ha

/-- Transitivity rule `\textsf{I\textsubscript{tr}-}\vartriangleleft`. -/
theorem eCov_tr {V : Set A} (a : A) (i : R.I a) (h : ∀ x ∈ R.C a i, x ∈ R.eCov V) :
    a ∈ R.eCov V :=
  ECovMem.tr a i h

/-- Elimination rule `\textsf{E-}\vartriangleleft` (`Lemma 2`): `eCov V` is
contained in every `Der_{I,C,V}`-closed predicate `P`. -/
theorem eCov_le_of_derSetWith_le {V P : Set A} (hP : R.derSetWith V P ⊆ P) :
    R.eCov V ⊆ P := by
  intro a ha
  induction ha with
  | rf x hx => exact hP (Or.inl hx)
  | tr x i _ ih => exact hP (Or.inr ⟨i, ih⟩)

/-- Identification of `eCov V` with `(derHomWith V).lfp` (`Lemma 2`). -/
theorem eCov_eq_lfp (V : Set A) : R.eCov V = (R.derHomWith V).lfp := by
  apply Set.Subset.antisymm
  · exact R.eCov_le_of_derSetWith_le (R.derHomWith V).map_lfp.le
  · refine (R.derHomWith V).lfp_le ?_
    rintro x (hxV | ⟨i, hi⟩)
    · exact R.eCov_refl hxV
    · exact R.eCov_tr x i hi

/-- Coreflexivity rule `\textsf{E\textsubscript{corf}-}\ltimes`: `a ∈ ePosRel V → a ∈ V`. -/
theorem ePosRel_corefl {V : Set A} {a : A} (ha : a ∈ R.ePosRel V) : a ∈ V :=
  ((R.confHomWith V).isGreatest_gfp_le.1 ha).1

/-- Cotransitivity rule `\textsf{E\textsubscript{cotr}-}\ltimes`. -/
theorem ePosRel_cotr {V : Set A} {a : A} (ha : a ∈ R.ePosRel V) (i : R.I a) :
    ∃ x ∈ R.C a i, x ∈ R.ePosRel V :=
  ((R.confHomWith V).isGreatest_gfp_le.1 ha).2 i

/-- Coinduction rule `\textsf{I-}\ltimes` (`Lemma 2`). -/
theorem le_ePosRel_of_le_confSetWith {V P : Set A} (hP : P ⊆ R.confSetWith V P) :
    P ⊆ R.ePosRel V :=
  (R.confHomWith V).le_gfp hP

/-- Identification of `ePosRel V` with `(confHomWith V).gfp` (`Lemma 2`). -/
theorem ePosRel_eq_gfp (V : Set A) : R.ePosRel V = (R.confHomWith V).gfp :=
  rfl

/-- Every axiom set `R` generates a point-free `BasicTopology A` via `(R.eCov, R.ePosRel)`. -/
def generatedBasicTopology : BasicTopology A where
  cov a V := a ∈ R.eCov V
  pos a V := a ∈ R.ePosRel V
  cov_refl ha := R.eCov_refl ha
  cov_trans ha hUV := by
    induction ha with
    | rf x hx => exact hUV x hx
    | tr x i _ ih => exact R.eCov_tr x i ih
  pos_corefl ha := R.ePosRel_corefl ha
  pos_cotrans ha hUV := by
    refine R.le_ePosRel_of_le_confSetWith (P := R.ePosRel _) ?_ ha
    intro x hx
    exact ⟨hUV x hx, fun i ↦ R.ePosRel_cotr hx i⟩
  compat {a U V} haV haU := by
    induction haU with
    | rf x hxU => exact ⟨x, R.ePosRel_corefl haV, hxU⟩
    | tr x i _ ih =>
      obtain ⟨z, hzC, hzV⟩ := R.ePosRel_cotr haV i
      exact ih z hzC hzV

end ExtensionalTopology

end RuleSet

/-- Counterexample showing that the reversed cotransitivity implication printed in `Definition 4`
(line 485 of `main.tex`) fails on the single-point empty axiom set over `Unit` with `U = Set.univ`
and `V = ∅`. -/
theorem printed_pos_cotrans_counterexample :
    let R : RuleSet Unit := ⟨fun _ ↦ Empty, fun _ i ↦ Empty.elim i⟩
    (() ∈ R.ePosRel Set.univ) ∧
      (∀ x : Unit, x ∈ R.ePosRel ∅ → x ∈ (Set.univ : Set Unit)) ∧
      (() ∉ R.ePosRel ∅) := by
  intro R
  refine ⟨?_, fun _ _ ↦ trivial, fun h ↦ R.ePosRel_corefl h⟩
  exact R.le_ePosRel_of_le_confSetWith (P := Set.univ)
    (fun _ _ ↦ ⟨trivial, fun i ↦ Empty.elim i⟩) trivial

/-- Counterexample showing that the stronger compatibility conclusion `\exists x \in V, x \ltimes U`
printed in `Definition 4` (line 487 of `main.tex`) fails on the two-state alternating axiom set
`false ↔ true` over `Bool` with `V = Set.univ` and `U = {false}`. -/
theorem printed_compat_counterexample :
    let R : RuleSet Bool := ⟨fun _ ↦ Unit, fun b _ ↦ {!b}⟩
    (false ∈ R.ePosRel Set.univ) ∧
      (false ∈ R.eCov {false}) ∧
      ¬ ∃ x ∈ (Set.univ : Set Bool), x ∈ R.ePosRel {false} := by
  intro R
  refine ⟨?_, R.eCov_refl rfl, ?_⟩
  · exact R.le_ePosRel_of_le_confSetWith (P := Set.univ)
      (fun b _ ↦ ⟨trivial, fun _ ↦ ⟨!b, rfl, trivial⟩⟩) trivial
  · rintro ⟨x, _, hxPos⟩
    have hx0 : x = false := R.ePosRel_corefl hxPos
    subst hx0
    obtain ⟨z, hzC, hzPos⟩ := R.ePosRel_cotr hxPos ()
    change z = true at hzC
    subst hzC
    have hcontra : true = false := R.ePosRel_corefl hzPos
    cases hcontra

section BaireSpaceExample

/-- The Baire space axiom set on `List ℕ` (`Example 1`, lines 504–513): each finite sequence `s`
is covered by its one-step extensions `{s ++ [n] | n : ℕ}` and by each prefix `l` with
`l ++ t = s`. -/
def baireRuleSet : RuleSet (List ℕ) where
  I s := Unit ⊕ Σ l : List ℕ, {t : List ℕ // l ++ t = s}
  C s
    | Sum.inl () => {u | ∃ n : ℕ, u = s ++ [n]}
    | Sum.inr ⟨l, _⟩ => {l}

/-- The Baire space basic topology on `List ℕ` generated by `baireRuleSet` (`Example 1`). -/
def baireBasicTopology : BasicTopology (List ℕ) :=
  baireRuleSet.generatedBasicTopology

private lemma list_ofFn_append_singleton (α : ℕ → ℕ) (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) ↦ α i) =
      List.ofFn (fun i : Fin m ↦ α i) ++ [α m] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn, List.getElem_ofFn]
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by simp), List.getElem_ofFn]
      simp

private lemma list_prefix_eq_ofFn (α : ℕ → ℕ) {m : ℕ} {l t : List ℕ}
    (h : l ++ t = List.ofFn (fun i : Fin m ↦ α i)) :
    List.ofFn (fun i : Fin l.length ↦ α i) = l := by
  have hlen : l.length ≤ m := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_ofFn] at this
    omega
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    have hget := congrArg (fun xs : List ℕ ↦ xs[i]?) h
    have hi_lt : i < (l ++ t).length := by
      simp only [List.length_append]
      omega
    rw [List.getElem?_eq_getElem hi_lt, List.getElem_append_left hi1] at hget
    have hi_m : i < (List.ofFn (fun j : Fin m ↦ α j)).length := by
      simp only [List.length_ofFn]
      omega
    rw [List.getElem?_eq_getElem hi_m] at hget
    simp only [List.getElem_ofFn, Option.some.injEq] at hget
    simp [hget]

/-- Spread characterization of the Baire space positivity relation (`Example 1`, line 512):
`a ⋉ V` holds in `baireRuleSet` iff there exists an infinite sequence `α : ℕ → ℕ` extending `a`
all of whose finite prefixes belong to `V`. -/
theorem mem_baire_ePosRel_iff_exists_spread (a : List ℕ) (V : Set (List ℕ)) :
    a ∈ baireRuleSet.ePosRel V ↔
      ∃ (α : ℕ → ℕ) (k : ℕ),
        List.ofFn (fun i : Fin k ↦ α i) = a ∧
        ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ α i) ∈ V := by
  constructor
  · intro ha
    let S := {s : List ℕ // s ∈ baireRuleSet.ePosRel V}
    have hsucc : ∀ s : S, ∃ n : ℕ, s.1 ++ [n] ∈ baireRuleSet.ePosRel V := by
      intro s
      obtain ⟨z, ⟨n, rfl⟩, hz⟩ := baireRuleSet.ePosRel_cotr s.2 (Sum.inl ())
      exact ⟨n, hz⟩
    let nextS : S → S := fun s ↦
      ⟨s.1 ++ [Classical.choose (hsucc s)], Classical.choose_spec (hsucc s)⟩
    let tower : ℕ → S := fun d ↦ Nat.rec ⟨a, ha⟩ (fun _ cur ↦ nextS cur) d
    let α : ℕ → ℕ := fun i ↦
      if hi : i < a.length then a[i] else Classical.choose (hsucc (tower (i - a.length)))
    have htower : ∀ d : ℕ, (tower d).1 = List.ofFn (fun i : Fin (a.length + d) ↦ α i) := by
      intro d
      induction d with
      | zero =>
        apply List.ext_getElem
        · simp [tower]
        · intro i hi1 hi2
          simp only [tower] at hi1
          simp [tower, α]
      | succ d ih =>
        have hstep : (tower (d + 1)).1 = (tower d).1 ++ [Classical.choose (hsucc (tower d))] := rfl
        rw [hstep, Nat.add_succ, list_ofFn_append_singleton, ← ih]
        congr 2
        have hnotlt : ¬ (a.length + d < a.length) := by omega
        simp [α, hnotlt]
    refine ⟨α, a.length, ?_, ?_⟩
    · have h0 := htower 0
      simpa [tower] using h0.symm
    · intro n
      by_cases hle : a.length ≤ n
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [← htower d]
        exact baireRuleSet.ePosRel_corefl (tower d).2
      · have hlt : n < a.length := Nat.not_le.mp hle
        have hsplit : a.take n ++ a.drop n = a := List.take_append_drop n a
        obtain ⟨z, hzC, hzPos⟩ :=
          baireRuleSet.ePosRel_cotr ha (Sum.inr ⟨a.take n, ⟨a.drop n, hsplit⟩⟩)
        change z = a.take n at hzC
        subst hzC
        have htake : List.ofFn (fun i : Fin n ↦ α i) = a.take n := by
          apply List.ext_getElem
          · simp [Nat.le_of_lt hlt]
          · intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            have hia : i < a.length := Nat.lt_trans hi1 hlt
            simp [α, hia]
        rw [htake]
        exact baireRuleSet.ePosRel_corefl hzPos
  · rintro ⟨α, k, rfl, hV⟩
    let Q : Set (List ℕ) := {s | ∃ m : ℕ, List.ofFn (fun i : Fin m ↦ α i) = s}
    have hQ : Q ⊆ baireRuleSet.confSetWith V Q := by
      intro s ⟨m, hm⟩
      refine ⟨hm ▸ hV m, ?_⟩
      rintro (_ | ⟨l, ⟨t, hlt⟩⟩)
      · refine ⟨s ++ [α m], ⟨α m, rfl⟩, ⟨m + 1, ?_⟩⟩
        rw [list_ofFn_append_singleton, hm]
      · refine ⟨l, rfl, ⟨l.length, ?_⟩⟩
        exact list_prefix_eq_ofFn α (hlt.trans hm.symm)
    exact baireRuleSet.le_ePosRel_of_le_confSetWith hQ ⟨k, rfl⟩

end BaireSpaceExample

section ProofRelevantTopology

variable {A : Type u} (R : PRuleSet.{u, v, w} A)

/-- Proof-relevant inductive basic cover `a ◁_{I,C} V` in `\mathbf{iMF}` and `\mathbf{MLTT_0}`. -/
inductive PIndCov (V : A → Type z) : A → Type (max u v w z) where
  | rf (a : A) (r : V a) : PIndCov V a
  | tr (a : A) (i : R.I a) (p : ∀ x : A, R.C a i x → PIndCov V x) : PIndCov V a

namespace PIndCov

variable {R} {V : A → Type z}

/-- Dependent eliminator `\textsf{E-}\vartriangleleft` for proof-relevant inductive basic
covers. -/
def el (M : ∀ x : A, PIndCov R V x → Sort z')
    (q1 : ∀ (x : A) (y : V x), M x (.rf x y))
    (q2 : ∀ (x : A) (y : R.I x) (h : ∀ u : A, R.C x y u → PIndCov R V u),
      (∀ (u : A) (q : R.C x y u), M u (h u q)) → M x (.tr x y h)) :
    ∀ (a : A) (p : PIndCov R V a), M a p
  | _, .rf a r => q1 a r
  | _, .tr a i p => q2 a i p (fun u q ↦ el M q1 q2 u (p u q))

/-- Definitional computation rule `\textsf{C\textsubscript{rf}-}\vartriangleleft` for `PIndCov.el`.
-/
@[simp, grind =]
theorem el_rf (M : ∀ x : A, PIndCov R V x → Sort z')
    (q1 : ∀ (x : A) (y : V x), M x (.rf x y))
    (q2 : ∀ (x : A) (y : R.I x) (h : ∀ u : A, R.C x y u → PIndCov R V u),
      (∀ (u : A) (q : R.C x y u), M u (h u q)) → M x (.tr x y h))
    (a : A) (r : V a) :
    el M q1 q2 a (.rf a r) = q1 a r :=
  rfl

/-- Definitional computation rule `\textsf{C\textsubscript{tr}-}\vartriangleleft` for `PIndCov.el`.
-/
@[simp, grind =]
theorem el_tr (M : ∀ x : A, PIndCov R V x → Sort z')
    (q1 : ∀ (x : A) (y : V x), M x (.rf x y))
    (q2 : ∀ (x : A) (y : R.I x) (h : ∀ u : A, R.C x y u → PIndCov R V u),
      (∀ (u : A) (q : R.C x y u), M u (h u q)) → M x (.tr x y h))
    (a : A) (i : R.I a) (p : ∀ u : A, R.C a i u → PIndCov R V u) :
    el M q1 q2 a (.tr a i p) = q2 a i p (fun u q ↦ el M q1 q2 u (p u q)) :=
  rfl

end PIndCov

/-- Comprehension restriction `(I^V, C^V)` of a proof-relevant rule set `R` to `Σ w : A, V w`
(`Theorem 1`, lines 691–696). -/
def PRuleSet.restrict (V : A → Type z) : PRuleSet.{max u z, v, w} (Σ w : A, V w) where
  I x := R.I x.1
  C x y q := R.C x.1 y q.1

/-- Proof-relevant coinductive positivity relation `a ⋉_{I,C} V` constructed via comprehension on
`V` and `PCoInd` (`Theorem 1`, line 699). -/
def PCoIndPos (V : A → Type z) (a : A) : Type (max u v w z) :=
  Σ p : V a, PCoInd (R.restrict V) ⟨a, p⟩

namespace PCoIndPos

variable {R} {V : A → Type z}

/-- Coreflexivity destructor `\textsf{E\textsubscript{corf}-}\ltimes` for `PCoIndPos`. -/
def corf {a : A} (p : PCoIndPos R V a) : V a :=
  p.1

/-- Cotransitivity destructor `\textsf{E\textsubscript{cotr}-}\ltimes` for `PCoIndPos`. -/
noncomputable def cotr {a : A} (i : R.I a) (p : PCoIndPos R V a) :
    Σ x : A, R.C a i x × PCoIndPos R V x :=
  let s := PCoInd.des (R := R.restrict V) (a := ⟨a, p.1⟩) i p.2
  ⟨s.1.1, s.2.1, ⟨s.1.2, s.2.2⟩⟩

/-- Coiterator `\textsf{I-}\ltimes` for `PCoIndPos`. -/
def coind (M : A → Type z')
    (q1 : ∀ x : A, M x → V x)
    (q2 : ∀ (x : A) (y : R.I x), M x → Σ u : A, R.C x y u × M u)
    (a : A) (m : M a) : PCoIndPos R V a :=
  ⟨q1 a m,
    PCoInd.coind (R := R.restrict V)
      (fun x : Σ w : A, V w ↦ {mx : M x.1 // q1 x.1 mx = x.2})
      (fun x y ⟨mx, _⟩ ↦
        let ⟨u, c, mu⟩ := q2 x.1 y mx
        ⟨⟨u, q1 u mu⟩, c, ⟨mu, rfl⟩⟩)
      ⟨a, q1 a m⟩ ⟨m, rfl⟩⟩

end PCoIndPos

end ProofRelevantTopology

section MutualEncodabilityTheorem1

variable {A : Type u}

/-- Enlarged extensional rule set `(I_V, C_V)` encoding the reflexivity clause `V` into `R`
(`Theorem 1`, lines 682–686). -/
def RuleSet.withReflexivity (R : RuleSet.{u, v} A) (V : Set A) : RuleSet.{u, v} A where
  I x := PLift (x ∈ V) ⊕ R.I x
  C x
    | Sum.inl _ => ∅
    | Sum.inr y => R.C x y

/-- Comprehension restriction `(I^V, C^V)` of an extensional rule set `R` to `{w : A // w ∈ V}`
(`Theorem 1`, lines 692–695). -/
def RuleSet.restrictSet (R : RuleSet.{u, v} A) (V : Set A) : RuleSet.{u, v} {w : A // w ∈ V} where
  I x := R.I x.1
  C x y := {z | z.1 ∈ R.C x.1 y}

/-- `Theorem 1` (extensional, part 1): `eInd` is encoded by `eCov ∅`. -/
theorem RuleSet.eInd_eq_eCov_empty (R : RuleSet.{u, v} A) :
    R.eInd = R.eCov ∅ := by
  ext a
  constructor
  · intro ha
    induction ha with
    | intro x i _ ih => exact R.eCov_tr x i ih
  · intro ha
    induction ha with
    | rf _ h => exact False.elim h
    | tr x i _ ih => exact RuleSet.EIndMem.intro x i ih

/-- `Theorem 1` (extensional, part 2): `eCoInd` coincides with the positivity predicate
`ePosPred` (`- ⋉_{I,C} A`). -/
theorem RuleSet.eCoInd_eq_ePosPred (R : RuleSet.{u, v} A) :
    R.eCoInd = R.ePosPred := by
  apply Set.Subset.antisymm
  · refine R.le_ePosRel_of_le_confSetWith ?_
    intro x hx
    exact ⟨trivial, R.eCoInd_isConsistent hx⟩
  · refine R.le_eCoInd_of_isConsistent ?_
    intro x hx i
    exact R.ePosRel_cotr hx i

/-- `Theorem 1` (extensional, part 3): `eCov V` is encoded by `(R.withReflexivity V).eInd`. -/
theorem RuleSet.eCov_eq_eInd_withReflexivity (R : RuleSet.{u, v} A) (V : Set A) :
    R.eCov V = (R.withReflexivity V).eInd := by
  ext a
  constructor
  · intro ha
    induction ha with
    | rf x hx =>
      exact RuleSet.EIndMem.intro (R := R.withReflexivity V) x (Sum.inl ⟨hx⟩)
        (fun _ h ↦ False.elim h)
    | tr x i _ ih =>
      exact RuleSet.EIndMem.intro (R := R.withReflexivity V) x (Sum.inr i) ih
  · intro ha
    induction ha with
    | intro x y _ ih =>
      rcases y with ⟨hx⟩ | i
      · exact R.eCov_refl hx.down
      · exact R.eCov_tr x i ih

/-- `Theorem 1` (extensional, part 4): `a ∈ R.ePosRel V` holds iff `a ∈ V` and `⟨a, p⟩` belongs to
the coinductive predicate of `R.restrictSet V`. -/
theorem RuleSet.mem_ePosRel_iff_mem_eCoInd_restrict (R : RuleSet.{u, v} A) (V : Set A) (a : A) :
    a ∈ R.ePosRel V ↔ ∃ p : a ∈ V, ⟨a, p⟩ ∈ (R.restrictSet V).eCoInd := by
  constructor
  · intro ha
    refine ⟨R.ePosRel_corefl ha, ?_⟩
    let Q : Set {w : A // w ∈ V} := {x | x.1 ∈ R.ePosRel V}
    have hQ : (R.restrictSet V).IsConsistent Q := by
      intro x hx i
      obtain ⟨z, hzC, hzPos⟩ := R.ePosRel_cotr hx i
      exact ⟨⟨z, R.ePosRel_corefl hzPos⟩, hzC, hzPos⟩
    exact (R.restrictSet V).le_eCoInd_of_isConsistent hQ ha
  · rintro ⟨p, hp⟩
    let Q : Set A := {x | ∃ hx : x ∈ V, ⟨x, hx⟩ ∈ (R.restrictSet V).eCoInd}
    have hQ : Q ⊆ R.confSetWith V Q := by
      rintro x ⟨hx, hco⟩
      refine ⟨hx, fun i ↦ ?_⟩
      obtain ⟨z, hzC, hzCo⟩ := (R.restrictSet V).eCoInd_isConsistent hco i
      exact ⟨z.1, hzC, ⟨z.2, hzCo⟩⟩
    exact R.le_ePosRel_of_le_confSetWith hQ ⟨p, hp⟩

/-- Enlarged proof-relevant rule set `(I_V, C_V)` encoding the reflexivity clause `V` into `R`
(`Theorem 1`, lines 682–686 & 702–707). -/
def PRuleSet.withReflexivity (R : PRuleSet.{u, v, w} A) (V : A → Type z) :
    PRuleSet.{u, max v z, w} A where
  I x := V x ⊕ R.I x
  C x
    | Sum.inl _ => fun _ ↦ PEmpty.{w + 1}
    | Sum.inr y => R.C x y

/-- `Theorem 1` (intensional, part 1): proof-relevant `PInd R a` is canonically equivalent to
`PIndCov R (fun _ ↦ PEmpty) a`. -/
def pIndEquivPIndCovEmpty (R : PRuleSet.{u, v, w} A) (a : A) :
    PInd R a ≃ PIndCov R (fun _ ↦ PEmpty.{1}) a where
  toFun := PInd.el (fun x _ ↦ PIndCov R (fun _ ↦ PEmpty.{1}) x)
    (fun x y _ ih ↦ PIndCov.tr x y ih) a
  invFun := PIndCov.el (fun x _ ↦ PInd R x)
    (fun _ r ↦ PEmpty.elim r) (fun x y _ ih ↦ PInd.ind x y ih) a
  left_inv p := by
    induction p with
    | ind x y _ ih =>
      simp only [PInd.el_ind, PIndCov.el_tr]
      congr 1
      funext u q
      exact ih u q
  right_inv p := by
    induction p with
    | rf _ r => exact PEmpty.elim r
    | tr x y _ ih =>
      simp only [PIndCov.el_tr, PInd.el_ind]
      congr 1
      funext u q
      exact ih u q

/-- Forward embedding `PCoInd R x → PCoIndPos R (fun _ ↦ PUnit) x` (`Theorem 1`). -/
noncomputable def pCoIndToPos (R : PRuleSet.{u, v, w} A) (x : A) (p : PCoInd R x) :
    PCoIndPos R (fun _ ↦ PUnit.{1}) x :=
  ⟨PUnit.unit, PCoInd.coind (R := R.restrict (fun _ ↦ PUnit.{1}))
    (fun s : Σ _ : A, PUnit.{1} ↦ PCoInd R s.1)
    (fun s y (px : PCoInd R s.1) ↦
      let step := PCoInd.des (R := R) y px
      ⟨⟨step.1, PUnit.unit⟩, step.2.1, step.2.2⟩)
    ⟨x, PUnit.unit⟩ p⟩

/-- Inverse projection `PCoIndPos R (fun _ ↦ PUnit) x → PCoInd R x` (`Theorem 1`). -/
noncomputable def pCoIndOfPos (R : PRuleSet.{u, v, w} A) (x : A)
    (p : PCoIndPos R (fun _ ↦ PUnit.{1}) x) : PCoInd R x :=
  PCoInd.coind (fun u : A ↦ PCoIndPos R (fun _ ↦ PUnit.{1}) u)
    (fun _ y px ↦ PCoIndPos.cotr y px) x p

theorem pCoIndToPos_cotr (R : PRuleSet.{u, v, w} A) (x : A) (i : R.I x) (p : PCoInd R x) :
    PCoIndPos.cotr i (pCoIndToPos R x p) =
      let s := PCoInd.des i p
      ⟨s.1, s.2.1, pCoIndToPos R s.1 s.2.2⟩ := by
  dsimp only [pCoIndToPos, PCoIndPos.cotr]
  rw [PCoInd.des_coind (R := R.restrict (fun _ ↦ PUnit.{1}))
    (a := ⟨x, PUnit.unit⟩) (i := (i : (R.restrict (fun _ ↦ PUnit.{1})).I ⟨x, PUnit.unit⟩))]

theorem pCoIndOfPos_des (R : PRuleSet.{u, v, w} A) (x : A) (i : R.I x)
    (p : PCoIndPos R (fun _ ↦ PUnit.{1}) x) :
    PCoInd.des i (pCoIndOfPos R x p) =
      let s := PCoIndPos.cotr i p
      ⟨s.1, s.2.1, pCoIndOfPos R s.1 s.2.2⟩ := by
  simp only [pCoIndOfPos, PCoInd.des_coind]

theorem pCoIndToPos_snd_des_pCoIndOfPos (R : PRuleSet.{u, v, w} A) (x : A) (i : R.I x)
    (q₂ : PCoInd (R.restrict (fun _ ↦ PUnit.{1})) ⟨x, PUnit.unit⟩) :
    PCoInd.des (R := R.restrict (fun _ ↦ PUnit.{1})) (a := ⟨x, PUnit.unit⟩) i
      (pCoIndToPos R x (pCoIndOfPos R x ⟨PUnit.unit, q₂⟩)).2 =
      let step := PCoInd.des (R := R.restrict (fun _ ↦ PUnit.{1})) (a := ⟨x, PUnit.unit⟩) i q₂
      ⟨step.1, step.2.1,
        (pCoIndToPos R step.1.1 (pCoIndOfPos R step.1.1 ⟨PUnit.unit, step.2.2⟩)).2⟩ := by
  have h1 := PCoInd.des_coind (R := R.restrict (fun _ ↦ PUnit.{1}))
    (fun s : Σ _ : A, PUnit.{1} ↦ PCoInd R s.1)
    (fun s y (px : PCoInd R s.1) ↦
      let step := PCoInd.des (R := R) y px
      ⟨⟨step.1, PUnit.unit⟩, step.2.1, step.2.2⟩)
    ⟨x, PUnit.unit⟩ (i := (i : (R.restrict (fun _ ↦ PUnit.{1})).I ⟨x, PUnit.unit⟩))
    (pCoIndOfPos R x ⟨PUnit.unit, q₂⟩)
  have h2 := PCoInd.des_coind (R := R)
    (fun u : A ↦ PCoIndPos R (fun _ ↦ PUnit.{1}) u)
    (fun _ y px ↦ PCoIndPos.cotr y px)
    x (i := i) ⟨PUnit.unit, q₂⟩
  simp only [pCoIndToPos, h1]
  simp only [pCoIndOfPos]
  rw [h2]
  simp only [PCoIndPos.cotr]

/-- `Theorem 1` (intensional, part 2): proof-relevant `PCoInd R a` is canonically equivalent to
the proof-relevant positivity predicate `PCoIndPos R (fun _ ↦ PUnit) a`. -/
noncomputable def pCoIndEquivPCoIndPosUnit (R : PRuleSet.{u, v, w} A) (a : A) :
    PCoInd R a ≃ PCoIndPos R (fun _ ↦ PUnit.{1}) a where
  toFun := pCoIndToPos R a
  invFun := pCoIndOfPos R a
  left_inv p := PCoInd.bisim (fun x q₁ q₂ ↦ q₁ = pCoIndOfPos R x (pCoIndToPos R x q₂))
    (fun x q₁ q₂ hq i ↦ by
      subst hq
      let step := PCoInd.des (R := R) i q₂
      refine ⟨step.1, step.2.1, pCoIndOfPos R step.1 (pCoIndToPos R step.1 step.2.2),
        step.2.2, ?_, rfl, rfl⟩
      rw [pCoIndOfPos_des, pCoIndToPos_cotr])
    rfl
  right_inv := fun ⟨⟨⟩, p⟩ ↦ by
    refine Sigma.ext rfl ?_
    simp only [heq_eq_eq]
    refine PCoInd.bisim (R := R.restrict (fun _ ↦ PUnit.{1}))
      (fun s q₁ q₂ ↦ q₁ = (pCoIndToPos R s.1 (pCoIndOfPos R s.1 ⟨PUnit.unit, q₂⟩)).2)
      (fun ⟨x, ⟨⟩⟩ q₁ q₂ hq i ↦ by
        subst hq
        dsimp only
        let step := PCoInd.des (R := R.restrict (fun _ ↦ PUnit.{1})) (a := ⟨x, PUnit.unit⟩) i q₂
        refine ⟨step.1, step.2.1,
          (pCoIndToPos R step.1.1 (pCoIndOfPos R step.1.1 ⟨PUnit.unit, step.2.2⟩)).2,
          step.2.2, pCoIndToPos_snd_des_pCoIndOfPos R x (i : R.I x) q₂, rfl, rfl⟩)
      rfl

/-- Explicit encoding of `\mathsf{rf}` via `PInd (R.withReflexivity V)` (`Theorem 1`, line 703). -/
def encodedRf (R : PRuleSet.{u, v, w} A) (V : A → Type z) (a : A) (r : V a) :
    PInd (R.withReflexivity V) a :=
  PInd.ind (R := R.withReflexivity V) a (Sum.inl r) (fun _ y ↦ PEmpty.elim y)

/-- Explicit encoding of `\mathsf{tr}` via `PInd (R.withReflexivity V)` (`Theorem 1`, line 704). -/
def encodedTr (R : PRuleSet.{u, v, w} A) (V : A → Type z) (a : A) (i : R.I a)
    (p : ∀ x : A, R.C a i x → PInd (R.withReflexivity V) x) :
    PInd (R.withReflexivity V) a :=
  PInd.ind (R := R.withReflexivity V) a (Sum.inr i) p

/-- Explicit encoding of `\mathsf{El}_\vartriangleleft` via `PInd.el` (`Theorem 1`, lines 705–707).
-/
def encodedElCov (R : PRuleSet.{u, v, w} A) (V : A → Type z) (P : A → Sort z')
    (q1 : ∀ (x : A) (_ : V x), P x)
    (q2 : ∀ (x : A) (y : R.I x), (∀ u : A, R.C x y u → P u) → P x)
    (a : A) (p : PInd (R.withReflexivity V) a) : P a :=
  PInd.el (R := R.withReflexivity V) (fun x _ ↦ P x)
    (fun x (y : V x ⊕ R.I x) _ ih ↦ match y with
      | Sum.inl u => q1 x u
      | Sum.inr u => q2 x u ih)
    a p

/-- Verification of `\textsf{C\textsubscript{rf}-}\vartriangleleft` for `encodedElCov`
(`Theorem 1`, line 701). -/
theorem encodedElCov_rf (R : PRuleSet.{u, v, w} A) (V : A → Type z) (P : A → Sort z')
    (q1 : ∀ (x : A) (_ : V x), P x)
    (q2 : ∀ (x : A) (y : R.I x), (∀ u : A, R.C x y u → P u) → P x)
    (a : A) (r : V a) :
    encodedElCov R V P q1 q2 a (encodedRf R V a r) = q1 a r :=
  rfl

/-- Verification of `\textsf{C\textsubscript{tr}-}\vartriangleleft` for `encodedElCov`
(`Theorem 1`, line 701). -/
theorem encodedElCov_tr (R : PRuleSet.{u, v, w} A) (V : A → Type z) (P : A → Sort z')
    (q1 : ∀ (x : A) (_ : V x), P x)
    (q2 : ∀ (x : A) (y : R.I x), (∀ u : A, R.C x y u → P u) → P x)
    (a : A) (i : R.I a) (p : ∀ x : A, R.C a i x → PInd (R.withReflexivity V) x) :
    encodedElCov R V P q1 q2 a (encodedTr R V a i p) =
      q2 a i (fun u q ↦ encodedElCov R V P q1 q2 u (p u q)) :=
  rfl

/-- `Theorem 1` (intensional, part 3): proof-relevant `PIndCov R V a` is canonically equivalent to
`PInd (R.withReflexivity V) a`. -/
def pIndCovEquivPIndWithReflexivity (R : PRuleSet.{u, v, w} A) (V : A → Type z) (a : A) :
    PIndCov R V a ≃ PInd (R.withReflexivity V) a where
  toFun := PIndCov.el (fun x _ ↦ PInd (R.withReflexivity V) x)
    (fun x r ↦ encodedRf R V x r) (fun x i _ ih ↦ encodedTr R V x i ih) a
  invFun := encodedElCov R V (PIndCov R V) (fun x r ↦ PIndCov.rf x r)
    (fun x i ih ↦ PIndCov.tr x i ih) a
  left_inv p := by
    induction p with
    | rf x r => rfl
    | tr x i _ ih =>
      simp only [PIndCov.el_tr, encodedElCov_tr]
      congr 1
      funext u q
      exact ih u q
  right_inv p := by
    induction p with
    | ind x y h ih =>
      rcases y with r | i
      · have hh : h = fun _ y ↦ PEmpty.elim y := by
          funext _ y
          exact PEmpty.elim y
        subst hh
        rfl
      · let h' : ∀ u : A, R.C x i u → PInd (R.withReflexivity V) u := h
        change PIndCov.el (fun u _ ↦ PInd (R.withReflexivity V) u)
          (fun u r ↦ encodedRf R V u r) (fun u j _ ih' ↦ encodedTr R V u j ih') x
          (encodedElCov R V (PIndCov R V) (fun u r ↦ PIndCov.rf u r)
            (fun u j ih' ↦ PIndCov.tr u j ih') x (encodedTr R V x i h')) = encodedTr R V x i h'
        rw [encodedElCov_tr, PIndCov.el_tr]
        dsimp only [encodedTr]
        congr 1
        funext u q
        exact ih u q

/-- `Theorem 1` (intensional, part 4): proof-relevant `PCoIndPos R V a` is canonically equivalent
to `Σ p : V a, PCoInd (R.restrict V) ⟨a, p⟩`. -/
def pCoIndPosEquivSigmaPCoInd (R : PRuleSet.{u, v, w} A) (V : A → Type z) (a : A) :
    PCoIndPos R V a ≃ Σ p : V a, PCoInd (R.restrict V) ⟨a, p⟩ :=
  Equiv.refl _

end MutualEncodabilityTheorem1

end Papers.arxiv_2404_03494
