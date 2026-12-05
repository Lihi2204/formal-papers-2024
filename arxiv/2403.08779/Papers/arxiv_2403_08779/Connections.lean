module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Calderón, Francisco J. Navarro
   Izquierdo, José M. Sánchez, "Modules over linear spaces admitting a multiplicative basis",
   arXiv:2403.08779, https://arxiv.org/abs/2403.08779v1, DOI:
   https://doi.org/10.1080/03081087.2016.1176985. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08779.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Internal

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Connections in the Index Set and Direct-Sum Decomposition

This module formalizes the connection machinery and direct-sum decomposition results of Section 2
of Calderón, Navarro Izquierdo, and Sánchez, *Modules over linear spaces admitting a
multiplicative basis* (`arXiv:2403.08779`):

1. Using `J ⊕ J` (`Sum J J`) as the disjoint union $J \mathbin{\dot{\cup}} \overline{J}$ equipped
   with the involution `barStep := Sum.swap`, we define `starOp μ v w i s` ($i \star s$) and
   `phiOp μ v w U s` ($\phi(U, s)$).
2. We establish the reversal duality `mem_starOp_iff_mem_starOp_barStep` and
   `mem_phiOp_iff_nonempty_inter` (`lema1` and `lema2`).
3. Using `List (J ⊕ J)` as the finite sequence of connection steps `(j_1, ..., j_n)` (avoiding set
   ambiguity in the order of repeated steps), we define `IsConnectionList μ v w i k l`,
   `IsConnected μ v w i k`, and prove path reversal (`isConnectionList_reverse_map`), equivalence
   relation properties (`isConnected_equivalence`, `connectionSetoid`), and the quotient
   partition `IndexQuotient μ v w`.
4. We construct the component subspaces `componentSubmodule μ v w c` ($V_{[i]}$), prove that
   each is an action submodule admitting an inherited multiplicative basis
   (`isActionSubmodule_component`, `admitsInheritedMultiplicativeBasis_component`), prove the
   internal direct-sum decomposition `directSum_isInternal_components` (`theo1`), and prove that
   simple modules have all index elements connected (`all_isConnected_of_isSimpleActionModule`,
   `coro1`).

## Main declarations

- `Papers.arxiv_2403_08779.barStep`: involutive bar operation on `J ⊕ J`.
- `Papers.arxiv_2403_08779.starOp`, `Papers.arxiv_2403_08779.phiOp`: the index-step operations
  $\star$ and $\phi$.
- `Papers.arxiv_2403_08779.mem_starOp_iff_mem_starOp_barStep`,
  `Papers.arxiv_2403_08779.mem_phiOp_iff_nonempty_inter`: symmetry and duality lemmas.
- `Papers.arxiv_2403_08779.IsConnectionList`, `Papers.arxiv_2403_08779.IsConnected`,
  `Papers.arxiv_2403_08779.connectionSetoid`: connections and the equivalence relation $\sim$.
- `Papers.arxiv_2403_08779.componentSubmodule`,
  `Papers.arxiv_2403_08779.isActionSubmodule_component`,
  `Papers.arxiv_2403_08779.admitsInheritedMultiplicativeBasis_component`: component submodules
  $V_{[i]}$ and their inherited multiplicative bases.
- `Papers.arxiv_2403_08779.directSum_isInternal_components`: direct-sum decomposition
  $V = \bigoplus_{[i] \in I/\sim} V_{[i]}$.
- `Papers.arxiv_2403_08779.all_isConnected_of_isSimpleActionModule`: connectedness of $I$ when
  $V$ is simple.

## Source correspondence

- Section 2 (`main.tex`):
  - $\overline{J}$, $\overline{(\overline{j})} = j$: `barStep`, `barStep_barStep`.
  - $\star$ and $\phi$: `starOp`, `phiOp`.
  - Lemma 1: `mem_starOp_iff_mem_starOp_barStep`.
  - Lemma 2: `mem_phiOp_iff_nonempty_inter`.
  - Definition 3: `IsConnectionList`, `IsConnected`.
  - Lemma 3: `isConnectionList_reverse_map`.
  - Proposition 1 (equivalence relation $\sim$): `isConnected_equivalence`, `connectionSetoid`.
  - Proposition 2: `isActionSubmodule_component`.
  - Theorem 1: `directSum_isInternal_components`,
    `admitsInheritedMultiplicativeBasis_component`.
  - Corollary 1: `all_isConnected_of_isSimpleActionModule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08779

section Connections

variable {F V W I J : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The involution `j ↦ \overline{j}` on the disjoint union `J ⊕ J`, swapping `Sum.inl j` and
`Sum.inr j`. -/
def barStep (s : J ⊕ J) : J ⊕ J :=
  s.swap

@[simp]
theorem barStep_inl (j : J) : barStep (Sum.inl j) = (Sum.inr j : J ⊕ J) :=
  rfl

@[simp]
theorem barStep_inr (j : J) : barStep (Sum.inr j) = (Sum.inl j : J ⊕ J) :=
  rfl

@[simp]
theorem barStep_barStep (s : J ⊕ J) : barStep (barStep s) = s :=
  Sum.swap_swap s

/-- The involution `barStep` is injective on `J ⊕ J`. -/
theorem barStep_injective : Function.Injective (barStep (J := J)) :=
  Function.LeftInverse.injective barStep_barStep

/-- The operation `i ⋆ s` mapping `(i, s) ∈ I × (J ⊕ J)` to a subset of `I`:
- for `s = Sum.inl j`, `k ∈ starOp μ v w i (Sum.inl j)` iff `μ (v i) (w j) ≠ 0` and
  `μ (v i) (w j) ∈ Submodule.span F {v k}`;
- for `s = Sum.inr j`, `k ∈ starOp μ v w i (Sum.inr j)` iff `μ (v k) (w j) ≠ 0` and
  `μ (v k) (w j) ∈ Submodule.span F {v i}`. -/
def starOp (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V) (w : Module.Basis J F W)
    (i : I) : J ⊕ J → Set I
  | Sum.inl j => {k : I | μ (v i) (w j) ≠ 0 ∧ μ (v i) (w j) ∈ Submodule.span F {v k}}
  | Sum.inr j => {k : I | μ (v k) (w j) ≠ 0 ∧ μ (v k) (w j) ∈ Submodule.span F {v i}}

@[simp]
theorem mem_starOp_inl_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) (j : J) :
    k ∈ starOp μ v w i (Sum.inl j) ↔
      μ (v i) (w j) ≠ 0 ∧ μ (v i) (w j) ∈ Submodule.span F {v k} :=
  Iff.rfl

@[simp]
theorem mem_starOp_inr_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) (j : J) :
    k ∈ starOp μ v w i (Sum.inr j) ↔
      μ (v k) (w j) ≠ 0 ∧ μ (v k) (w j) ∈ Submodule.span F {v i} :=
  Iff.rfl

/-- If `μ (v i) (w j) ≠ 0` and `μ (v i) (w j) ∈ Submodule.span F {v k}`, then
`starOp μ v w i (Sum.inl j) = {k}`. -/
theorem starOp_inl_eq_singleton {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V}
    {w : Module.Basis J F W} {i k : I} {j : J} (hne : μ (v i) (w j) ≠ 0)
    (hk : μ (v i) (w j) ∈ Submodule.span F {v k}) :
    starOp μ v w i (Sum.inl j) = {k} := by
  ext t
  rw [mem_starOp_inl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ht⟩
    exact unique_index_of_mem_span_singleton v hne ht hk
  · rintro rfl
    exact ⟨hne, hk⟩

/-- If `μ (v i) (w j) = 0`, then `starOp μ v w i (Sum.inl j)` is empty. -/
theorem starOp_inl_eq_empty {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V}
    {w : Module.Basis J F W} {i : I} {j : J} (h0 : μ (v i) (w j) = 0) :
    starOp μ v w i (Sum.inl j) = ∅ := by
  ext t
  simp [h0]

/-- Reversal symmetry for `starOp`: `a ∈ starOp μ v w b s` if and only if
`b ∈ starOp μ v w a (barStep s)`. -/
theorem mem_starOp_iff_mem_starOp_barStep (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (a b : I) (s : J ⊕ J) :
    a ∈ starOp μ v w b s ↔ b ∈ starOp μ v w a (barStep s) := by
  cases s with
  | inl j => simp
  | inr j => simp

/-- The set-valued step map `phiOp μ v w U s := ⋃ i ∈ U, starOp μ v w i s`. -/
def phiOp (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V) (w : Module.Basis J F W)
    (U : Set I) (s : J ⊕ J) : Set I :=
  ⋃ i ∈ U, starOp μ v w i s

theorem mem_phiOp_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (U : Set I) (s : J ⊕ J) (k : I) :
    k ∈ phiOp μ v w U s ↔ ∃ i ∈ U, k ∈ starOp μ v w i s := by
  simp [phiOp]

@[simp]
theorem phiOp_singleton (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i : I) (s : J ⊕ J) :
    phiOp μ v w {i} s = starOp μ v w i s := by
  ext k
  simp [mem_phiOp_iff]

@[simp]
theorem phiOp_empty (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (s : J ⊕ J) :
    phiOp μ v w ∅ s = ∅ := by
  ext k
  simp [mem_phiOp_iff]

/-- Step duality for `phiOp`: `i ∈ phiOp μ v w U s` if and only if
`(phiOp μ v w {i} (barStep s) ∩ U).Nonempty`. -/
theorem mem_phiOp_iff_nonempty_inter (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (s : J ⊕ J) (U : Set I) (i : I) :
    i ∈ phiOp μ v w U s ↔ (phiOp μ v w {i} (barStep s) ∩ U).Nonempty := by
  rw [phiOp_singleton, mem_phiOp_iff]
  constructor
  · rintro ⟨k, hkU, hik⟩
    exact ⟨k, (mem_starOp_iff_mem_starOp_barStep μ v w i k s).mp hik, hkU⟩
  · rintro ⟨k, hki, hkU⟩
    exact ⟨k, hkU, (mem_starOp_iff_mem_starOp_barStep μ v w i k s).mpr hki⟩

/-- Iterated application of `phiOp` along a list of steps `[s_1, ..., s_n]`. -/
def phiFold (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V) (w : Module.Basis J F W)
    (U : Set I) (l : List (J ⊕ J)) : Set I :=
  l.foldl (phiOp μ v w) U

@[simp]
theorem phiFold_nil (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (U : Set I) :
    phiFold μ v w U [] = U :=
  rfl

@[simp]
theorem phiFold_cons (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (U : Set I) (s : J ⊕ J) (l : List (J ⊕ J)) :
    phiFold μ v w U (s :: l) = phiFold μ v w (phiOp μ v w U s) l :=
  rfl

theorem phiFold_append (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (U : Set I) (l₁ l₂ : List (J ⊕ J)) :
    phiFold μ v w U (l₁ ++ l₂) = phiFold μ v w (phiFold μ v w U l₁) l₂ :=
  List.foldl_append

theorem phiFold_mono (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) {U₁ U₂ : Set I} (hU : U₁ ⊆ U₂) (l : List (J ⊕ J)) :
    phiFold μ v w U₁ l ⊆ phiFold μ v w U₂ l := by
  induction l generalizing U₁ U₂ with
  | nil => exact hU
  | cons s l ih =>
      refine ih ?_
      intro x hx
      rw [mem_phiOp_iff] at hx ⊢
      rcases hx with ⟨y, hy, hxy⟩
      exact ⟨y, hU hy, hxy⟩

theorem nonempty_of_mem_phiOp (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) {U : Set I} {s : J ⊕ J} {k : I}
    (hk : k ∈ phiOp μ v w U s) : U.Nonempty := by
  rw [mem_phiOp_iff] at hk
  rcases hk with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

theorem nonempty_of_mem_phiFold (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) {U : Set I} {l : List (J ⊕ J)} {k : I}
    (hk : k ∈ phiFold μ v w U l) : U.Nonempty := by
  induction l generalizing U with
  | nil => exact ⟨k, hk⟩
  | cons s l ih => exact nonempty_of_mem_phiOp μ v w (ih hk).some_mem

/-- A nonempty list `l : List (J ⊕ J)` is a *connection* from `i` to `k` if every proper prefix
yields a nonempty iterated `phiOp` set starting from `{i}` and `k ∈ phiFold μ v w {i} l`.
(This intermediate prefix nonemptiness follows automatically from `k ∈ phiFold μ v w {i} l`
via `nonempty_of_mem_phiFold`.) -/
def IsConnectionList (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) (l : List (J ⊕ J)) : Prop :=
  l ≠ [] ∧
    (∀ l₁ l₂, l₁ ++ l₂ = l → l₂ ≠ [] → (phiFold μ v w {i} l₁).Nonempty) ∧
    k ∈ phiFold μ v w {i} l

/-- Equivalence between `IsConnectionList` and simply having `l ≠ [] ∧ k ∈ phiFold μ v w {i} l`,
since prefix nonemptiness follows from `k ∈ phiFold μ v w {i} l`. -/
theorem isConnectionList_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) (l : List (J ⊕ J)) :
    IsConnectionList μ v w i k l ↔ l ≠ [] ∧ k ∈ phiFold μ v w {i} l := by
  constructor
  · rintro ⟨hne, _, hk⟩
    exact ⟨hne, hk⟩
  · rintro ⟨hne, hk⟩
    refine ⟨hne, ?_, hk⟩
    intro l₁ l₂ hcat _
    rw [← hcat, phiFold_append] at hk
    exact nonempty_of_mem_phiFold μ v w hk

theorem isConnectionList_singleton (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) {i k : I} {s : J ⊕ J} (hik : k ∈ starOp μ v w i s) :
    IsConnectionList μ v w i k [s] := by
  rw [isConnectionList_iff]
  exact ⟨List.cons_ne_nil s [], by simpa using hik⟩

/-- Inductive path-membership characterization of `phiFold μ v w U l`. -/
theorem mem_phiFold_append_singleton (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (U : Set I) (l : List (J ⊕ J)) (s : J ⊕ J) (k : I) :
    k ∈ phiFold μ v w U (l ++ [s]) ↔ k ∈ phiOp μ v w (phiFold μ v w U l) s := by
  rw [phiFold_append]
  rfl

/-- Reversing a connection list from `i` to `k` and applying `barStep` to each entry gives a
connection list from `k` to `i`. -/
theorem isConnectionList_reverse_map (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) {i k : I} {l : List (J ⊕ J)}
    (hl : IsConnectionList μ v w i k l) :
    IsConnectionList μ v w k i (l.reverse.map barStep) := by
  rw [isConnectionList_iff] at hl ⊢
  rcases hl with ⟨hne, hk⟩
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    have hmap := congr_arg List.length h0
    simpa using hmap
  · induction l using List.reverseRecOn generalizing k with
    | nil => exact absurd rfl hne
    | append_singleton l s ih =>
        rw [mem_phiFold_append_singleton, mem_phiOp_iff_nonempty_inter] at hk
        rcases hk with ⟨h, hhk, hhU⟩
        have hcons : ((l ++ [s]).reverse.map barStep) = barStep s :: (l.reverse.map barStep) := by
          simp
        rw [hcons, phiFold_cons, phiOp_singleton]
        by_cases hl0 : l = []
        · subst hl0
          simp only [phiFold_nil, Set.mem_singleton_iff] at hhU
          subst hhU
          simpa using hhk
        · have hih := ih hl0 hhU
          rw [← phiOp_singleton μ v w k (barStep s)]
          exact phiFold_mono μ v w (Set.singleton_subset_iff.mpr hhk) _ hih

/-- Concatenation of connection lists is a connection list. -/
theorem isConnectionList_append (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) {a b c : I} {l₁ l₂ : List (J ⊕ J)}
    (h₁ : IsConnectionList μ v w a b l₁) (h₂ : IsConnectionList μ v w b c l₂) :
    IsConnectionList μ v w a c (l₁ ++ l₂) := by
  rw [isConnectionList_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hne₁, hb⟩
  rcases h₂ with ⟨_, hc⟩
  refine ⟨List.append_ne_nil_of_left_ne_nil hne₁ l₂, ?_⟩
  rw [phiFold_append]
  exact phiFold_mono μ v w (Set.singleton_subset_iff.mpr hb) l₂ hc

/-- An index `i : I` is *connected* to `k : I` if `i = k` or there exists a connection list from
`i` to `k`. -/
def IsConnected (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) : Prop :=
  i = k ∨ ∃ l : List (J ⊕ J), IsConnectionList μ v w i k l

/-- Definitional unfolding of `IsConnected`. -/
theorem isConnected_def (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) :
    IsConnected μ v w i k ↔ i = k ∨ ∃ l : List (J ⊕ J), IsConnectionList μ v w i k l :=
  Iff.rfl

@[simp]
theorem isConnected_refl (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i : I) :
    IsConnected μ v w i i :=
  Or.inl rfl

theorem isConnected_symm {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V}
    {w : Module.Basis J F W} {i k : I} (h : IsConnected μ v w i k) :
    IsConnected μ v w k i := by
  rcases h with rfl | ⟨l, hl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨l.reverse.map barStep, isConnectionList_reverse_map μ v w hl⟩

theorem isConnected_trans {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V}
    {w : Module.Basis J F W} {a b c : I}
    (hab : IsConnected μ v w a b) (hbc : IsConnected μ v w b c) :
    IsConnected μ v w a c := by
  rcases hab with rfl | ⟨l₁, h₁⟩
  · exact hbc
  · rcases hbc with rfl | ⟨l₂, h₂⟩
    · exact Or.inr ⟨l₁, h₁⟩
    · exact Or.inr ⟨l₁ ++ l₂, isConnectionList_append μ v w h₁ h₂⟩

/-- The connectedness relation `IsConnected μ v w` is an equivalence relation on `I`. -/
theorem isConnected_equivalence (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) :
    Equivalence (IsConnected μ v w) where
  refl := isConnected_refl μ v w
  symm := isConnected_symm
  trans := isConnected_trans

/-- The `Setoid I` induced by the connection equivalence relation. -/
def connectionSetoid (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) : Setoid I where
  r := IsConnected μ v w
  iseqv := isConnected_equivalence μ v w

/-- The quotient set `I / ~` of connected components in the index set `I`. -/
abbrev IndexQuotient (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) : Type _ :=
  Quotient (connectionSetoid μ v w)

/-- The equivalence class `[i] ⊆ I` corresponding to `c : IndexQuotient μ v w`. -/
def componentClass (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) : Set I :=
  {k : I | Quotient.mk (connectionSetoid μ v w) k = c}

@[simp]
theorem mem_componentClass_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) (k : I) :
    k ∈ componentClass μ v w c ↔ Quotient.mk (connectionSetoid μ v w) k = c :=
  Iff.rfl

theorem mem_componentClass_mk_iff (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i k : I) :
    k ∈ componentClass μ v w (Quotient.mk (connectionSetoid μ v w) i) ↔ IsConnected μ v w i k := by
  rw [mem_componentClass_iff, Quotient.eq]
  exact ⟨fun h ↦ isConnected_symm h, fun h ↦ isConnected_symm h⟩

/-- The subspace $V_{[i]} := \bigoplus_{j \in [i]} \mathbb{F} v_j \subseteq V$ associated to each
equivalence class `c : IndexQuotient μ v w`. -/
noncomputable def componentSubmodule (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) : Submodule F V :=
  Submodule.span F (v '' componentClass μ v w c)

/-- Definitional unfolding of `componentSubmodule`. -/
theorem componentSubmodule_def (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) :
    componentSubmodule μ v w c = Submodule.span F (v '' componentClass μ v w c) :=
  rfl

/-- The canonical basis of `componentSubmodule μ v w c` inherited from `v`. -/
noncomputable def componentBasis (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) :
    Module.Basis (componentClass μ v w c) F (componentSubmodule μ v w c) :=
  spanBasis v (componentClass μ v w c)

@[simp]
theorem coe_componentBasis_apply (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (c : IndexQuotient μ v w) (s : componentClass μ v w c) :
    (componentBasis μ v w c s : V) = v s.1 :=
  coe_spanBasis_apply v (componentClass μ v w c) s

theorem basis_mem_componentSubmodule (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) (i : I) :
    v i ∈ componentSubmodule μ v w (Quotient.mk (connectionSetoid μ v w) i) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

/-- The map `c ↦ componentSubmodule μ v w c` is injective on `IndexQuotient μ v w`. -/
theorem componentSubmodule_injective (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V)
    (w : Module.Basis J F W) :
    Function.Injective (componentSubmodule μ v w) := by
  intro c₁ c₂ heq
  obtain ⟨i, hi⟩ := Quotient.exists_rep c₁
  have hmem : v i ∈ componentSubmodule μ v w c₂ := by
    rw [← heq, ← hi]
    exact basis_mem_componentSubmodule μ v w i
  have hsupp : ↑(v.repr (v i)).support ⊆ componentClass μ v w c₂ :=
    (v.mem_span_image).mp hmem
  have hi_supp : i ∈ (v.repr (v i)).support := by
    simp
  have hi_c2 : Quotient.mk (connectionSetoid μ v w) i = c₂ := hsupp hi_supp
  exact hi.symm.trans hi_c2

/-- If `k ∈ componentClass μ v w c` and `μ (v k) (w j) ≠ 0`, then the target index lies in the
same connected component `c`. -/
theorem target_mem_componentClass_of_ne_zero {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w)
    {c : IndexQuotient μ v w} {i₁ : I} (hi₁ : i₁ ∈ componentClass μ v w c) {j : J}
    (hne : μ (v i₁) (w j) ≠ 0) :
    ∃ n ∈ componentClass μ v w c, μ (v i₁) (w j) ∈ Submodule.span F {v n} := by
  rcases hv i₁ j with h0 | ⟨n, _, hn⟩
  · exact absurd h0 hne
  · refine ⟨n, ?_, hn⟩
    rw [mem_componentClass_iff] at hi₁ ⊢
    rw [← hi₁, Quotient.eq]
    exact isConnected_symm (Or.inr ⟨[Sum.inl j], isConnectionList_singleton μ v w ⟨hne, hn⟩⟩)

/-- For every equivalence class `c : IndexQuotient μ v w` under a multiplicative basis `v` with
respect to `w`, `componentSubmodule μ v w c` is an action submodule of `V`. -/
theorem isActionSubmodule_component {μ : V →ₗ[F] W →ₗ[F] V} {v : Module.Basis I F V}
    {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w) (c : IndexQuotient μ v w) :
    IsActionSubmodule μ (componentSubmodule μ v w c) := by
  intro y hy w₀
  have h1 : ∀ z ∈ componentSubmodule μ v w c, ∀ j : J,
      μ z (w j) ∈ componentSubmodule μ v w c := by
    intro z hz j
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i₁, hi₁, rfl⟩
      by_cases h0 : μ (v i₁) (w j) = 0
      · rw [h0]
        exact Submodule.zero_mem _
      · obtain ⟨n, hn_mem, hn_span⟩ := target_mem_componentClass_of_ne_zero hv hi₁ h0
        have hle : Submodule.span F {v n} ≤ componentSubmodule μ v w c :=
          Submodule.span_le.mpr
            (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨n, hn_mem, rfl⟩))
        exact hle hn_span
    · simp
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hx₁ hx₂
    · intro a x _ hx
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ a hx
  have hw0 : Finsupp.linearCombination F w (w.repr w₀) = w₀ := w.linearCombination_repr w₀
  rw [← hw0, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h1 y hy j)

/-- Each `componentSubmodule μ v w c` admits a multiplicative basis inherited from `v`. -/
theorem admitsInheritedMultiplicativeBasis_component {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W} (hv : IsMultiplicativeBasis μ v w)
    (c : IndexQuotient μ v w) :
    AdmitsInheritedMultiplicativeBasis μ v w (componentSubmodule μ v w c) :=
  (admitsInheritedMultiplicativeBasis_iff_exists_span hv _).mpr
    ⟨isActionSubmodule_component hv c, componentClass μ v w c, rfl⟩

/-- The family of component submodules `componentSubmodule μ v w` indexed by `IndexQuotient μ v w`
forms an internal direct-sum decomposition of `V`. -/
theorem directSum_isInternal_components
    (μ : V →ₗ[F] W →ₗ[F] V) (v : Module.Basis I F V) (w : Module.Basis J F W)
    [DecidableEq (IndexQuotient μ v w)] :
    DirectSum.IsInternal (componentSubmodule μ v w) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep]
    intro c
    rw [disjoint_iff_inf_le]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hxc, hxsup⟩
    have hsup_le :
        (⨆ d ≠ c, componentSubmodule μ v w d) ≤
          Submodule.span F (v '' {k : I | Quotient.mk (connectionSetoid μ v w) k ≠ c}) := by
      refine iSup₂_le fun d hdc ↦ Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨k, fun hkq ↦ hdc (hk.symm.trans hkq), rfl⟩
    have hx_ne := hsup_le hxsup
    have hrepr_c : ↑(v.repr x).support ⊆ componentClass μ v w c :=
      (v.mem_span_image).mp hxc
    have hrepr_ne : ↑(v.repr x).support ⊆ {k : I | Quotient.mk (connectionSetoid μ v w) k ≠ c} :=
      (v.mem_span_image).mp hx_ne
    have hsupp : (v.repr x).support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have h1 : k ∈ componentClass μ v w c := hrepr_c hk
      have h2 : Quotient.mk (connectionSetoid μ v w) k ≠ c := hrepr_ne hk
      exact h2 h1
    rw [Submodule.mem_bot]
    exact v.repr.injective (by simp [Finsupp.support_eq_empty.mp hsupp])
  · rw [eq_top_iff]
    intro x _
    have hx_span : x ∈ Submodule.span F (Set.range v) := by
      rw [v.span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_span
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem (Quotient.mk (connectionSetoid μ v w) i)
        (basis_mem_componentSubmodule μ v w i)
    · exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ hx₁ hx₂
      exact Submodule.add_mem _ hx₁ hx₂
    · intro a x₀ _ hx₀
      exact Submodule.smul_mem _ a hx₀

/-- If `v` is a multiplicative basis of `V` with respect to `w`, then `V` is the internal direct sum
of the component submodules `componentSubmodule μ v w c`, and each `componentSubmodule μ v w c` is
an action submodule admitting a multiplicative basis inherited from `v`. -/
theorem decomposition_of_isMultiplicativeBasis {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    [DecidableEq (IndexQuotient μ v w)] (hv : IsMultiplicativeBasis μ v w) :
    DirectSum.IsInternal (componentSubmodule μ v w) ∧
      ∀ c : IndexQuotient μ v w,
        IsActionSubmodule μ (componentSubmodule μ v w c) ∧
          AdmitsInheritedMultiplicativeBasis μ v w (componentSubmodule μ v w c) :=
  ⟨directSum_isInternal_components μ v w,
    fun c ↦ ⟨isActionSubmodule_component hv c,
      admitsInheritedMultiplicativeBasis_component hv c⟩⟩

/-- Every component submodule `componentSubmodule μ v w c` is nonzero (`≠ ⊥`). -/
theorem componentSubmodule_ne_bot (μ : V →ₗ[F] W →ₗ[F] V)
    (v : Module.Basis I F V) (w : Module.Basis J F W) (c : IndexQuotient μ v w) :
    componentSubmodule μ v w c ≠ ⊥ := by
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  intro hbot
  have hmem : v i ∈ (⊥ : Submodule F V) :=
    hbot ▸ basis_mem_componentSubmodule μ v w i
  have hne : v i ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun x ↦ v.repr x i) h0
    simp at h1
  rw [Submodule.mem_bot] at hmem
  exact hne hmem

/-- If `V` is a simple module over `W` admitting a multiplicative basis `v` with respect to `w`,
then any two elements of `I` are connected. -/
theorem all_isConnected_of_isSimpleActionModule {μ : V →ₗ[F] W →ₗ[F] V}
    {v : Module.Basis I F V} {w : Module.Basis J F W}
    (hv : IsMultiplicativeBasis μ v w) (hsimple : IsSimpleActionModule μ) (i k : I) :
    IsConnected μ v w i k := by
  let c : IndexQuotient μ v w := Quotient.mk (connectionSetoid μ v w) i
  have htop : componentSubmodule μ v w c = ⊤ := by
    rcases hsimple (componentSubmodule μ v w c) (isActionSubmodule_component hv c) with hbot | htop
    · exact absurd hbot (componentSubmodule_ne_bot μ v w c)
    · exact htop
  have hvk : v k ∈ componentSubmodule μ v w c := by
    rw [htop]
    exact Submodule.mem_top
  have hsupp : ↑(v.repr (v k)).support ⊆ componentClass μ v w c :=
    (v.mem_span_image).mp hvk
  have hk_supp : k ∈ (v.repr (v k)).support := by
    simp
  have hk_cls : k ∈ componentClass μ v w c := hsupp hk_supp
  exact (mem_componentClass_mk_iff μ v w i k).mp hk_cls

end Connections

end Papers.arxiv_2403_08779
