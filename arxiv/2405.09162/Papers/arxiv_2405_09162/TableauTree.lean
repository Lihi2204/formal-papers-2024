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

public import Papers.arxiv_2405_09162.TableauInvariants
public import Mathlib.Data.Finset.Max

/-!
# Well-Founded Tableaux and Maximal Branches

Formalization of well-founded tableaux (`Tableau`) indexed by finite child-address paths from the
root `[]`, maximal branches (`TableauBranch`, supporting both finite and infinite ascending branches
so termination theorems are genuinely non-vacuous), terminal-leaf characterization of finite
branches, infinite-sequence enumeration of infinite branches, and open-branch extraction from
state invariants.

## Main declarations

- `Papers.arxiv_2405_09162.Tableau`: well-founded address-indexed tableau tree starting from a
  root formula $@_{i_0} \varphi_0$ with $i_0$ not occurring in $\varphi_0$.
- `Papers.arxiv_2405_09162.TableauBranch`: maximal path $\Theta$ in a tableau, with branch-level
  `items`, `nominals` ($N^\Theta$), `GenRel` ($\prec_\Theta$), `trueSet` ($T^\Theta(i)$),
  `IsClosed`, `IsOpen`, `IsFinite`, and `IsInfinite`.
- `Papers.arxiv_2405_09162.TableauBranch.exists_terminal_of_finite`,
  `Papers.arxiv_2405_09162.TableauBranch.exists_seq_of_infinite`,
  `Papers.arxiv_2405_09162.TableauBranch.isInfinite_iff_items_infinite`: structural
  characterizations of finite and infinite tableau branches.
- `Papers.arxiv_2405_09162.Tableau.IsClosed`, `Papers.arxiv_2405_09162.Tableau.HasTermination`,
  `Papers.arxiv_2405_09162.Tableau.exists_open_branch_of_invariant`: closed tableaux, the
  termination property, and open-branch construction from step-preserved invariants.

## Source correspondence

- `main.tex` (`\label{secsyntaxK}`, Definitions `deftableau`,
  `defclose`): `Tableau`, `TableauBranch`, `TableauBranch.IsClosed`, `Tableau.IsClosed`.
- `main.tex` (`\label{subsecterm}`, line 421, Definitions `defT`,
  twins, `defgen`, `defqur`): `Tableau.HasTermination`, `TableauBranch.trueSet`,
  `TableauBranch.IsTwin`, `TableauBranch.GenRel`, `TableauBranch.IsQuasiUrfather`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v

section TableauxAndBranches

variable {P : Type u} {N : Type v}

/-- Structural monotonicity class for single-step tableau relations: every step produces a nonempty
child list preserving `rootNom`/`rootFormula` and extending `items` and `introList`. -/
class StepMonotone (step : BranchState P N → List (BranchState P N) → Prop) : Prop where
  /-- Every rule application produces at least one child and extends `items` and `introList`. -/
  children_spec : ∀ {s : BranchState P N} {children : List (BranchState P N)},
    step s children →
      children ≠ [] ∧ ∀ s' ∈ children,
        s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
        s.items <+: s'.items ∧ s.introList <+: s'.introList

instance : StepMonotone (KStep (P := P) (N := N)) := ⟨KStep.children_spec⟩

instance : StepMonotone (IBStep (P := P) (N := N)) := ⟨IBStep.children_spec⟩

/-- A *tableau* for a rule relation `step` is a well-founded tree (indexed by finite child-index
paths `p : List ℕ` from the root `[]`) whose root state is `BranchState.root rootNom rootFormula`
with `rootNom` not occurring in `rootFormula`, and where every occupied node either halts (closed or
saturated) or expands by an `ActiveStep`. -/
structure Tableau (P : Type u) (N : Type v)
    (step : BranchState P N → List (BranchState P N) → Prop) where
  /-- Root nominal $i_0$ of the tableau. -/
  rootNom : N
  /-- Root body formula $\varphi_0$ in $@_{i_0} \varphi_0$. -/
  rootFormula : HybridFormula P N
  /-- Freshness of the root nominal: $i_0$ does not occur in $\varphi_0$. -/
  rootNom_not_occursIn : ¬ HybridFormula.OccursIn rootNom rootFormula
  /-- Partial map assigning branch states to finite child-index paths from `[]`. -/
  nodeAt : List ℕ → Option (BranchState P N)
  /-- The root address `[]` carries `BranchState.root rootNom rootFormula`. -/
  nodeAt_nil : nodeAt [] = some (BranchState.root rootNom rootFormula)
  /-- Prefix-closure of unoccupied subtrees. -/
  nodeAt_none_append : ∀ (p : List ℕ) (c : ℕ),
    nodeAt p = none → nodeAt (p ++ [c]) = none
  /-- Transition specification at every occupied node `p`. -/
  nodeAt_step : ∀ (p : List ℕ) (s : BranchState P N), nodeAt p = some s →
    ((∀ c : ℕ, nodeAt (p ++ [c]) = none) ∧
      (IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children)) ∨
    (∃ children : List (BranchState P N), ActiveStep step s children ∧
      ∀ c : ℕ, nodeAt (p ++ [c]) = children[c]?)

namespace Tableau

variable {step : BranchState P N → List (BranchState P N) → Prop}

/-- Absence of a node propagates to arbitrary address suffixes. -/
theorem nodeAt_none_append_list (T : Tableau P N step) (p q : List ℕ)
    (hp : T.nodeAt p = none) : T.nodeAt (p ++ q) = none := by
  induction q generalizing p with
  | nil => simpa using hp
  | cons c rest ih =>
    have h1 : T.nodeAt (p ++ [c]) = none := T.nodeAt_none_append p c hp
    simpa [List.append_assoc] using ih (p ++ [c]) h1

/-- If `p₁ <+: p₂` and `p₂` is occupied in `T`, then `p₁` is also occupied in `T`. -/
theorem isSome_of_prefix (T : Tableau P N step) {p₁ p₂ : List ℕ} (hpref : p₁ <+: p₂)
    (hp₂ : (T.nodeAt p₂).isSome) : (T.nodeAt p₁).isSome := by
  obtain ⟨q, rfl⟩ := hpref
  cases h : T.nodeAt p₁ with
  | none =>
    rw [T.nodeAt_none_append_list p₁ q h] at hp₂
    cases hp₂
  | some _ => rfl

/-- Single-edge parent-child transition extraction in `T`. -/
theorem edge_spec (T : Tableau P N step) {p : List ℕ} {c : ℕ} {s' : BranchState P N}
    (hs' : T.nodeAt (p ++ [c]) = some s') :
    ∃ (s : BranchState P N) (children : List (BranchState P N)),
      T.nodeAt p = some s ∧ ActiveStep step s children ∧ children[c]? = some s' := by
  have hex : ∃ s : BranchState P N, T.nodeAt p = some s := by
    cases h : T.nodeAt p with
    | none =>
      rw [T.nodeAt_none_append p c h] at hs'
      cases hs'
    | some s => exact ⟨s, rfl⟩
  obtain ⟨s, hp⟩ := hex
  rcases T.nodeAt_step p s hp with ⟨hnone, _⟩ | ⟨children, hact, hch⟩
  · rw [hnone c] at hs'; cases hs'
  · rw [hch c] at hs'
    exact ⟨s, children, hp, hact, hs'⟩

/-- Along any `StepMonotone` tableau, every occupied node preserves `rootNom`/`rootFormula`, and
strictly deeper prefixes strictly increase `items.length`. -/
theorem prefix_spec [StepMonotone step] (T : Tableau P N step) {p₁ p₂ : List ℕ}
    (hpref : p₁ <+: p₂) {s₂ : BranchState P N} (hs₂ : T.nodeAt p₂ = some s₂) :
    ∃ s₁ : BranchState P N, T.nodeAt p₁ = some s₁ ∧
      s₁.rootNom = T.rootNom ∧ s₁.rootFormula = T.rootFormula ∧
      s₂.rootNom = T.rootNom ∧ s₂.rootFormula = T.rootFormula ∧
      s₁.items <+: s₂.items ∧ s₁.introList <+: s₂.introList ∧
      (p₁ ≠ p₂ → s₁.items.length < s₂.items.length) := by
  obtain ⟨q, rfl⟩ := hpref
  induction q using List.reverseRecOn generalizing s₂ with
  | nil =>
    simp only [List.append_nil] at hs₂ ⊢
    have hroot : s₂.rootNom = T.rootNom ∧ s₂.rootFormula = T.rootFormula := by
      induction p₁ using List.reverseRecOn generalizing s₂ with
      | nil =>
        rw [T.nodeAt_nil] at hs₂
        injection hs₂ with hs₂
        subst hs₂
        exact ⟨rfl, rfl⟩
      | append_singleton p c ih =>
        obtain ⟨s, children, hp, hact, hget⟩ := T.edge_spec hs₂
        obtain ⟨hrn, hrf⟩ := ih hp
        have hmem : s₂ ∈ children := List.mem_of_getElem? hget
        obtain ⟨_, hspec⟩ := StepMonotone.children_spec hact.2.1
        obtain ⟨h1, h2, _, _⟩ := hspec s₂ hmem
        exact ⟨h1.trans hrn, h2.trans hrf⟩
    exact ⟨s₂, hs₂, hroot.1, hroot.2, hroot.1, hroot.2, List.prefix_refl _, List.prefix_refl _,
      fun hne ↦ absurd rfl hne⟩
  | append_singleton r c ih =>
    rw [← List.append_assoc] at hs₂
    obtain ⟨s_mid, children, hmid, hact, hget⟩ := T.edge_spec hs₂
    obtain ⟨s₁, hs₁, hrn₁, hrf₁, hrn_m, hrf_m, hitems₁, hintro₁, _⟩ := ih hmid
    have hmem : s₂ ∈ children := List.mem_of_getElem? hget
    obtain ⟨_, hspec⟩ := StepMonotone.children_spec hact.2.1
    obtain ⟨hrn₂, hrf₂, hitems₂, hintro₂⟩ := hspec s₂ hmem
    obtain ⟨newItem, hnew_mem, hnew_not⟩ := hact.2.2 s₂ hmem
    have hlt_mid : s_mid.items.length < s₂.items.length :=
      items_length_lt_of_prefix_of_not_mem hitems₂ hnew_mem hnew_not
    refine ⟨s₁, hs₁, hrn₁, hrf₁, hrn₂.trans hrn_m, hrf₂.trans hrf_m,
      hitems₁.trans hitems₂, hintro₁.trans hintro₂, fun _ ↦ ?_⟩
    exact lt_of_le_of_lt hitems₁.length_le hlt_mid

/-- Every occupied node in a `KStep` tableau satisfies `ReachableInv`. -/
theorem reachableInv_k (T : Tableau P N KStep) {p : List ℕ} {s : BranchState P N}
    (hs : T.nodeAt p = some s) : ReachableInv s := by
  induction p using List.reverseRecOn generalizing s with
  | nil =>
    rw [T.nodeAt_nil] at hs
    injection hs with hs; subst hs
    exact ReachableInv.root T.rootNom T.rootFormula
  | append_singleton p c ih =>
    obtain ⟨_, _, hp, hact, hget⟩ := T.edge_spec hs
    exact (ih hp).of_kStep hact.2.1 (List.mem_of_getElem? hget)

/-- Every occupied node in an `IBStep` tableau satisfies `ReachableInv`. -/
theorem reachableInv_ib (T : Tableau P N IBStep) {p : List ℕ} {s : BranchState P N}
    (hs : T.nodeAt p = some s) : ReachableInv s := by
  induction p using List.reverseRecOn generalizing s with
  | nil =>
    rw [T.nodeAt_nil] at hs
    injection hs with hs; subst hs
    exact ReachableInv.root T.rootNom T.rootFormula
  | append_singleton p c ih =>
    obtain ⟨_, _, hp, hact, hget⟩ := T.edge_spec hs
    exact (ih hp).of_ibStep hact.2.1 (List.mem_of_getElem? hget)

end Tableau

/-- A *branch* $\Theta$ of a tableau `T` is a maximal linearly-ordered prefix-closed path of
occupied node addresses starting at `[]`. -/
structure TableauBranch {step : BranchState P N → List (BranchState P N) → Prop}
    (T : Tableau P N step) where
  /-- Node addresses belonging to the branch. -/
  addrs : Set (List ℕ)
  /-- Root `[]` belongs to the branch. -/
  nil_mem : [] ∈ addrs
  /-- Every address in `addrs` is occupied in `T`. -/
  mem_isSome : ∀ p ∈ addrs, (T.nodeAt p).isSome
  /-- Prefix-closure of `addrs`. -/
  prefix_closed : ∀ ⦃p₁ p₂ : List ℕ⦄, p₁ <+: p₂ → p₂ ∈ addrs → p₁ ∈ addrs
  /-- Any two addresses in `addrs` are comparable under `<+:`. -/
  chain : ∀ ⦃p₁ p₂ : List ℕ⦄, p₁ ∈ addrs → p₂ ∈ addrs → p₁ <+: p₂ ∨ p₂ <+: p₁
  /-- Maximality: if `p ∈ addrs` has an occupied child in `T`, some child belongs to `addrs`. -/
  maximal : ∀ p ∈ addrs, (∃ c : ℕ, (T.nodeAt (p ++ [c])).isSome) →
    ∃ c' : ℕ, p ++ [c'] ∈ addrs

namespace TableauBranch

variable {step : BranchState P N → List (BranchState P N) → Prop} {T : Tableau P N step}

/-- Equal-length addresses on the same branch coincide. -/
theorem eq_of_length_eq (Θ : TableauBranch T) {p₁ p₂ : List ℕ}
    (h₁ : p₁ ∈ Θ.addrs) (h₂ : p₂ ∈ Θ.addrs) (hlen : p₁.length = p₂.length) :
    p₁ = p₂ := by
  rcases Θ.chain h₁ h₂ with hpref | hpref
  · exact hpref.eq_of_length hlen
  · exact (hpref.eq_of_length hlen.symm).symm

/-- Set of all branch items occurring anywhere along $\Theta$. -/
def items (Θ : TableauBranch T) : Set (BranchItem P N) :=
  {item | ∃ p ∈ Θ.addrs, ∃ s : BranchState P N, T.nodeAt p = some s ∧ item ∈ s.items}

@[simp, grind =]
theorem mem_items_iff (Θ : TableauBranch T) {item : BranchItem P N} :
    item ∈ Θ.items ↔
      ∃ p ∈ Θ.addrs, ∃ s : BranchState P N, T.nodeAt p = some s ∧ item ∈ s.items := Iff.rfl

/-- Set $N^\Theta$ of nominals occurring on $\Theta$. -/
def nominals (Θ : TableauBranch T) : Set N :=
  {k | ∃ item ∈ Θ.items, item.occursIn k}

@[simp, grind =]
theorem mem_nominals_iff (Θ : TableauBranch T) {k : N} :
    k ∈ Θ.nominals ↔ ∃ item ∈ Θ.items, item.occursIn k := Iff.rfl

/-- Generating relation $i \prec_\Theta j$ on a branch $\Theta$. -/
def GenRel (Θ : TableauBranch T) (i j : N) : Prop :=
  ⟨i, .dia (.nom j), true⟩ ∈ Θ.items

@[simp, grind =]
theorem genRel_iff (Θ : TableauBranch T) {i j : N} :
    Θ.GenRel i j ↔ ⟨i, .dia (.nom j), true⟩ ∈ Θ.items := Iff.rfl

/-- True quasi-subformula set $T^\Theta(i)$ on a branch $\Theta$. -/
def trueSet (Θ : TableauBranch T) (i : N) : Set (HybridFormula P N) :=
  {φ | (∃ b : Bool, ⟨i, φ, b⟩ ∈ Θ.items) ∧ HybridFormula.IsQuasiSubformula φ T.rootFormula}

@[simp, grind =]
theorem mem_trueSet_iff (Θ : TableauBranch T) {i : N} {φ : HybridFormula P N} :
    φ ∈ Θ.trueSet i ↔
      (∃ b : Bool, ⟨i, φ, b⟩ ∈ Θ.items) ∧ HybridFormula.IsQuasiSubformula φ T.rootFormula :=
  Iff.rfl

/-- Twins on a branch $\Theta$: $T^\Theta(i) = T^\Theta(j)$. -/
def IsTwin (Θ : TableauBranch T) (i j : N) : Prop :=
  Θ.trueSet i = Θ.trueSet j

/-- Quasi-urfather on a branch $\Theta$. -/
def IsQuasiUrfather (Θ : TableauBranch T) (i : N) : Prop :=
  ∀ j k : N, j ≠ k →
    Relation.ReflTransGen Θ.GenRel j i →
    Relation.ReflTransGen Θ.GenRel k i →
    ¬ Θ.IsTwin j k

/-- A branch $\Theta$ is *closed* when both $@_i \varphi$ and $@_i \neg \varphi$ occur in $\Theta$
for some nominal `i` and formula `φ`. -/
def IsClosed (Θ : TableauBranch T) : Prop :=
  ∃ (i : N) (φ : HybridFormula P N) (b₁ b₂ : Bool),
    ⟨i, φ, b₁⟩ ∈ Θ.items ∧ ⟨i, φ.neg, b₂⟩ ∈ Θ.items

/-- A branch $\Theta$ is *open* when it is not closed. -/
def IsOpen (Θ : TableauBranch T) : Prop := ¬ Θ.IsClosed

/-- A branch $\Theta$ is *finite* when its set of tree nodes is finite. -/
def IsFinite (Θ : TableauBranch T) : Prop := Θ.addrs.Finite

/-- A branch $\Theta$ is *infinite* when its set of tree nodes is infinite. -/
def IsInfinite (Θ : TableauBranch T) : Prop := Θ.addrs.Infinite

/-- Every finite branch $\Theta$ terminates at a unique leaf address `p` whose state `s` contains
all items of $\Theta$ and either is closed or admits no non-redundant `step`. -/
theorem exists_terminal_of_finite [StepMonotone step] {Θ : TableauBranch T} (hfin : Θ.IsFinite) :
    ∃ (p : List ℕ) (s : BranchState P N),
      p ∈ Θ.addrs ∧ T.nodeAt p = some s ∧
      (∀ q ∈ Θ.addrs, q <+: p) ∧
      (∀ c : ℕ, T.nodeAt (p ++ [c]) = none) ∧
      Θ.items = {item | item ∈ s.items} ∧
      Θ.GenRel = Papers.arxiv_2405_09162.GenRel s ∧
      Θ.trueSet = Papers.arxiv_2405_09162.trueSet s ∧
      (Θ.IsClosed ↔ IsClosedState s) ∧
      (IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children) := by
  classical
  have hne : hfin.toFinset.Nonempty := ⟨[], hfin.mem_toFinset.mpr Θ.nil_mem⟩
  obtain ⟨p, hp_fin, hp_max⟩ := Finset.exists_max_image hfin.toFinset List.length hne
  have hp : p ∈ Θ.addrs := hfin.mem_toFinset.mp hp_fin
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Θ.mem_isSome p hp)
  have hall_pref : ∀ q ∈ Θ.addrs, q <+: p := by
    intro q hq
    rcases Θ.chain hq hp with hqp | hpq
    · exact hqp
    · have hle : q.length ≤ p.length := hp_max q (hfin.mem_toFinset.mpr hq)
      have heq : p = q := hpq.eq_of_length (le_antisymm hpq.length_le hle)
      subst heq
      exact List.prefix_refl _
  have hleaf : ∀ c : ℕ, T.nodeAt (p ++ [c]) = none := by
    intro c
    by_contra hsome
    have his : (T.nodeAt (p ++ [c])).isSome := Option.ne_none_iff_isSome.mp hsome
    obtain ⟨c', hc'⟩ := Θ.maximal p hp ⟨c, his⟩
    have hlen := (hall_pref (p ++ [c']) hc').length_le
    simp at hlen
  have hhalt : IsClosedState s ∨ ¬ ∃ children, step s children ∧ AddsNewItem s children := by
    rcases T.nodeAt_step p s hs with ⟨_, hh⟩ | ⟨children, hact, hch⟩
    · exact hh
    · obtain ⟨hne_ch, _⟩ := StepMonotone.children_spec hact.2.1
      have h0 : children[0]? ≠ none := by
        cases children with
        | nil => exact absurd rfl hne_ch
        | cons _ _ => simp
      rw [← hch 0] at h0
      exact absurd (hleaf 0) h0
  have hitems_eq : Θ.items = {item | item ∈ s.items} := by
    ext item
    simp only [mem_items_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, hq, sq, hsq, hmem⟩ ↦ ?_, fun hmem ↦ ⟨p, hp, s, hs, hmem⟩⟩
    obtain ⟨sq', hsq', _, _, _, _, hpref_it, _, _⟩ := T.prefix_spec (hall_pref q hq) hs
    rw [hsq] at hsq'
    injection hsq' with hsq'
    subst hsq'
    exact hpref_it.subset hmem
  have hrf : s.rootFormula = T.rootFormula := by
    obtain ⟨_, _, _, _, _, hrf', _, _, _⟩ := T.prefix_spec List.nil_prefix hs
    exact hrf'
  have hgen_eq : Θ.GenRel = Papers.arxiv_2405_09162.GenRel s := by
    ext i j
    simp [GenRel, hitems_eq]
  have htrue_eq : Θ.trueSet = Papers.arxiv_2405_09162.trueSet s := by
    ext i φ
    simp [trueSet, Papers.arxiv_2405_09162.trueSet_def, hitems_eq, hrf]
  have hclosed_iff : Θ.IsClosed ↔ IsClosedState s := by
    simp only [IsClosed, hitems_eq, Set.mem_ofPred_eq, isClosedState_iff, isClosedItems_def]
    refine ⟨fun ⟨i, φ, b₁, b₂, h₁, h₂⟩ ↦ ⟨⟨i, φ, b₁⟩, h₁, ⟨i, φ.neg, b₂⟩, h₂, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨n₁, f₁, b₁⟩, h₁, ⟨n₂, f₂, b₂⟩, h₂, hn, hf⟩
    dsimp only at hn hf
    subst hn; subst hf
    exact ⟨n₁, f₁, b₁, b₂, h₁, h₂⟩
  exact ⟨p, s, hp, hs, hall_pref, hleaf, hitems_eq, hgen_eq, htrue_eq, hclosed_iff, hhalt⟩

/-- Every infinite branch $\Theta$ can be enumerated by an infinite step-by-step sequence of
addresses `addrSeq` and active states `stateSeq`. -/
theorem exists_seq_of_infinite {Θ : TableauBranch T} (hinf : Θ.IsInfinite) :
    ∃ (addrSeq : ℕ → List ℕ) (stateSeq : ℕ → BranchState P N),
      addrSeq 0 = [] ∧
      (∀ n : ℕ, ∃ c : ℕ, addrSeq (n + 1) = addrSeq n ++ [c]) ∧
      (∀ n : ℕ, (addrSeq n).length = n) ∧
      Θ.addrs = Set.range addrSeq ∧
      (∀ n : ℕ, T.nodeAt (addrSeq n) = some (stateSeq n)) ∧
      (∀ n : ℕ,
        ∃ children, ActiveStep step (stateSeq n) children ∧ stateSeq (n + 1) ∈ children) := by
  have hnext : ∀ p : {q : List ℕ // q ∈ Θ.addrs}, ∃ c : ℕ, p.1 ++ [c] ∈ Θ.addrs := by
    rintro ⟨p, hp⟩
    refine Θ.maximal p hp ?_
    by_contra hnone
    push Not at hnone
    have hall_none : ∀ c : ℕ, T.nodeAt (p ++ [c]) = none := fun c ↦
      Option.not_isSome_iff_eq_none.mp (hnone c)
    have hsub : Θ.addrs ⊆ {q : List ℕ | q ∈ p.inits} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, List.mem_inits]
      rcases Θ.chain hq hp with hqp | hpq
      · exact hqp
      · obtain ⟨r, rfl⟩ := hpq
        cases r with
        | nil => simp
        | cons c rest =>
          have h1 : T.nodeAt (p ++ [c]) = none := hall_none c
          have h2 : T.nodeAt (p ++ (c :: rest)) = none := by
            simpa [List.append_assoc] using T.nodeAt_none_append_list (p ++ [c]) rest h1
          have his := Θ.mem_isSome _ hq
          rw [h2] at his; cases his
    exact hinf ((List.finite_toSet p.inits).subset hsub)
  choose nextChild hnextChild using hnext
  let subSeq : ℕ → {q : List ℕ // q ∈ Θ.addrs} := fun n ↦
    Nat.rec ⟨[], Θ.nil_mem⟩ (fun _ cur ↦ ⟨cur.1 ++ [nextChild cur], hnextChild cur⟩) n
  let addrSeq : ℕ → List ℕ := fun n ↦ (subSeq n).1
  have hlen : ∀ n : ℕ, (addrSeq n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [addrSeq, subSeq, ih]
  have hstep_addr : ∀ n : ℕ, ∃ c : ℕ, addrSeq (n + 1) = addrSeq n ++ [c] :=
    fun n ↦ ⟨nextChild (subSeq n), rfl⟩
  have hrange : Θ.addrs = Set.range addrSeq := by
    ext q
    refine ⟨fun hq ↦ ⟨q.length, ?_⟩, fun ⟨n, hqn⟩ ↦ hqn ▸ (subSeq n).2⟩
    exact Θ.eq_of_length_eq (subSeq q.length).2 hq (hlen q.length)
  have hisSome : ∀ n : ℕ, ∃ s : BranchState P N, T.nodeAt (addrSeq n) = some s :=
    fun n ↦ Option.isSome_iff_exists.mp (Θ.mem_isSome _ (subSeq n).2)
  choose stateSeq hstateSeq using hisSome
  refine ⟨addrSeq, stateSeq, rfl, hstep_addr, hlen, hrange, hstateSeq, fun n ↦ ?_⟩
  obtain ⟨c, hc⟩ := hstep_addr n
  have h1 : T.nodeAt (addrSeq n ++ [c]) = some (stateSeq (n + 1)) := by
    rw [← hc]
    exact hstateSeq (n + 1)
  obtain ⟨s, children, hp, hact, hget⟩ := T.edge_spec h1
  rw [hstateSeq n] at hp
  injection hp with hp
  subst hp
  exact ⟨children, hact, List.mem_of_getElem? hget⟩

/-- On any `StepMonotone` tableau, a branch $\Theta$ is infinite iff its set of items is
infinite. -/
theorem isInfinite_iff_items_infinite [StepMonotone step] (Θ : TableauBranch T) :
    Θ.IsInfinite ↔ Θ.items.Infinite := by
  constructor
  · intro hinf
    obtain ⟨addrSeq, stateSeq, _, hstep_addr, _, hrange, hstateSeq, hactSeq⟩ :=
      exists_seq_of_infinite hinf
    have hpref_n : ∀ m n : ℕ, m ≤ n → (stateSeq m).items <+: (stateSeq n).items := by
      intro m n hmn
      have hapref : addrSeq m <+: addrSeq n := by
        induction n, hmn using Nat.le_induction with
        | base => exact List.prefix_refl _
        | succ n _ ihn =>
          obtain ⟨c, hc⟩ := hstep_addr n
          rw [hc]
          exact ihn.trans (List.prefix_append _ _)
      obtain ⟨sm, hsm, _, _, _, _, hpref_it, _, _⟩ := T.prefix_spec hapref (hstateSeq n)
      rw [hstateSeq m] at hsm
      injection hsm with hsm
      subst hsm
      exact hpref_it
    have hnew : ∀ n : ℕ, ∃ item ∈ (stateSeq (n + 1)).items, item ∉ (stateSeq n).items := by
      intro n
      obtain ⟨children, hact, hmem⟩ := hactSeq n
      exact hact.2.2 _ hmem
    choose newItem hnew_mem hnew_not using hnew
    have hmem_Θ : ∀ n : ℕ, newItem n ∈ Θ.items := fun n ↦
      ⟨addrSeq (n + 1), by rw [hrange]; exact ⟨n + 1, rfl⟩, stateSeq (n + 1),
        hstateSeq (n + 1), hnew_mem n⟩
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨newItem n, hmem_Θ n⟩ : Θ.items)) := by
      intro a b hab
      have heq : newItem a = newItem b := congrArg Subtype.val hab
      rcases lt_trichotomy a b with hlt | rfl | hlt
      · have hsub := (hpref_n (a + 1) b (Nat.succ_le_of_lt hlt)).subset (hnew_mem a)
        rw [heq] at hsub
        exact absurd hsub (hnew_not b)
      · rfl
      · have hsub := (hpref_n (b + 1) a (Nat.succ_le_of_lt hlt)).subset (hnew_mem b)
        rw [← heq] at hsub
        exact absurd hsub (hnew_not a)
    have : Infinite Θ.items := Infinite.of_injective _ hinj
    exact Set.infinite_coe_iff.mp this
  · intro hinf_it hfin
    obtain ⟨_, s, _, _, _, _, hitems_eq, _, _, _, _⟩ := exists_terminal_of_finite hfin
    rw [hitems_eq] at hinf_it
    exact hinf_it (List.finite_toSet s.items)

end TableauBranch

namespace Tableau

variable {step : BranchState P N → List (BranchState P N) → Prop}

/-- A tableau is *closed* when every branch in it is closed. -/
def IsClosed (T : Tableau P N step) : Prop :=
  ∀ Θ : TableauBranch T, Θ.IsClosed

/-- Definitional expansion of `Tableau.IsClosed`. -/
lemma isClosed_def (T : Tableau P N step) :
    T.IsClosed = ∀ Θ : TableauBranch T, Θ.IsClosed := rfl

/-- A tableau calculus has the *termination property* when for every tableau, all branches in it
are finite. -/
def HasTermination (step : BranchState P N → List (BranchState P N) → Prop) : Prop :=
  ∀ (T : Tableau P N step) (Θ : TableauBranch T), Θ.IsFinite

/-- Definitional expansion of `Tableau.HasTermination`. -/
lemma hasTermination_def (step : BranchState P N → List (BranchState P N) → Prop) :
    HasTermination step = ∀ (T : Tableau P N step) (Θ : TableauBranch T), Θ.IsFinite := rfl

/-- Given any invariant `Good` on states that holds at the root, forbids closure, and steps to at
least one child across every `ActiveStep`, there exists an open branch of `T`. -/
theorem exists_open_branch_of_invariant [StepMonotone step] (T : Tableau P N step)
    (Good : BranchState P N → Prop)
    (hroot : Good (BranchState.root T.rootNom T.rootFormula))
    (hopen : ∀ s : BranchState P N, Good s → ¬ IsClosedState s)
    (hstep : ∀ (p : List ℕ) (s : BranchState P N) (children : List (BranchState P N)),
      T.nodeAt p = some s → Good s → ActiveStep step s children →
      ∃ c : ℕ, ∃ s' : BranchState P N, children[c]? = some s' ∧ Good s') :
    ∃ Θ : TableauBranch T, Θ.IsOpen := by
  let Node := {ps : List ℕ × BranchState P N // T.nodeAt ps.1 = some ps.2 ∧ Good ps.2}
  have hnext : ∀ x : Node, (∃ c : ℕ, (T.nodeAt (x.1.1 ++ [c])).isSome) →
      ∃ c : ℕ, ∃ s' : BranchState P N, T.nodeAt (x.1.1 ++ [c]) = some s' ∧ Good s' := by
    rintro ⟨⟨p, s⟩, hs, hg⟩ ⟨c₀, hc₀⟩
    rcases T.nodeAt_step p s hs with ⟨hnone, _⟩ | ⟨children, hact, hch⟩
    · rw [hnone c₀] at hc₀; cases hc₀
    · obtain ⟨c, s', hget, hg'⟩ := hstep p s children hs hg hact
      exact ⟨c, s', (hch c).trans hget, hg'⟩
  classical
  let stepFn : Node → Node := fun x ↦
    if h : ∃ c : ℕ, (T.nodeAt (x.1.1 ++ [c])).isSome then
      let c := Classical.choose (hnext x h)
      let spec := Classical.choose_spec (hnext x h)
      ⟨(x.1.1 ++ [c], Classical.choose spec), Classical.choose_spec spec⟩
    else x
  let walk : ℕ → Node := fun n ↦ (stepFn)^[n] ⟨([], BranchState.root T.rootNom T.rootFormula),
    T.nodeAt_nil, hroot⟩
  have hwalk_succ : ∀ n : ℕ, walk (n + 1) = stepFn (walk n) :=
    fun n ↦ Function.iterate_succ_apply' stepFn n _
  have hwalk_pref : ∀ m n : ℕ, m ≤ n → (walk m).1.1 <+: (walk n).1.1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ihn =>
      rw [hwalk_succ n]
      dsimp only [stepFn]
      split_ifs with h
      · exact ihn.trans (List.prefix_append _ _)
      · exact ihn
  let Θ : TableauBranch T :=
    { addrs := {q : List ℕ | ∃ n : ℕ, q <+: (walk n).1.1}
      nil_mem := ⟨0, List.nil_prefix⟩
      mem_isSome := by
        rintro q ⟨n, hq⟩
        exact T.isSome_of_prefix hq (Option.isSome_iff_exists.mpr ⟨_, (walk n).2.1⟩)
      prefix_closed := fun p₁ p₂ hp ⟨n, h₂⟩ ↦ ⟨n, hp.trans h₂⟩
      chain := by
        rintro p₁ p₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
        let N := max n₁ n₂
        have hp₁ : p₁ <+: (walk N).1.1 := h₁.trans (hwalk_pref n₁ N (le_max_left _ _))
        have hp₂ : p₂ <+: (walk N).1.1 := h₂.trans (hwalk_pref n₂ N (le_max_right _ _))
        exact List.prefix_or_prefix_of_prefix hp₁ hp₂
      maximal := by
        rintro p ⟨n, hp⟩ hex
        obtain ⟨r, hr⟩ := hp
        cases r with
        | nil =>
          rw [List.append_nil] at hr
          subst hr
          refine ⟨Classical.choose (hnext (walk n) hex), n + 1, ?_⟩
          rw [hwalk_succ n]
          simp only [stepFn, hex, ↓reduceDIte]
          exact List.prefix_refl _
        | cons c rest =>
          refine ⟨c, n, ?_⟩
          rw [← hr]
          exact ⟨rest, by simp [List.append_assoc]⟩ }
  refine ⟨Θ, ?_⟩
  rintro ⟨i, φ, b₁, b₂, ⟨p₁, ⟨n₁, hp₁⟩, s₁, hs₁, hm₁⟩, ⟨p₂, ⟨n₂, hp₂⟩, s₂, hs₂, hm₂⟩⟩
  let N := max n₁ n₂
  have hq₁ : p₁ <+: (walk N).1.1 := hp₁.trans (hwalk_pref n₁ N (le_max_left _ _))
  have hq₂ : p₂ <+: (walk N).1.1 := hp₂.trans (hwalk_pref n₂ N (le_max_right _ _))
  obtain ⟨s₁', hs₁', _, _, _, _, hit₁, _, _⟩ := T.prefix_spec hq₁ (walk N).2.1
  obtain ⟨s₂', hs₂', _, _, _, _, hit₂, _, _⟩ := T.prefix_spec hq₂ (walk N).2.1
  rw [hs₁] at hs₁'; injection hs₁' with hs₁'; subst hs₁'
  rw [hs₂] at hs₂'; injection hs₂' with hs₂'; subst hs₂'
  exact hopen (walk N).1.2 (walk N).2.2
    (isClosedState_of_mem (hit₁.subset hm₁) (hit₂.subset hm₂))

end Tableau

end TableauxAndBranches

end Papers.arxiv_2405_09162
