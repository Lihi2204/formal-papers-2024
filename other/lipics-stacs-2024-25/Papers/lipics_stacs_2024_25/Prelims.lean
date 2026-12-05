module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tameem Choudhury and Karteek Sreenivasaiah,
   "Depth-3 Circuit Lower Bounds for $k$-OV", lipics-stacs-2024-25, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2024.25. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Preliminaries for Depth-3 Circuit Lower Bounds for $k$-OV

This module defines the foundational objects for the formalization of
"Depth-3 Circuit Lower Bounds for $k$-OV" (`lipics-stacs-2024-25`):

* Boolean function classes: monotone functions (Definition 6), unate functions and bounded
  positive/negative unate classes $\mathcal{C}_t^+$ and $\mathcal{C}_t^-$ (Definition 7),
  maximal $0$-inputs / maxterms (Definition 8), $t$-limits and upper $t$-limits (Definition 9),
  and co-disjoint vectors (Definition 14).
* Orthogonal-vectors and intersection problems: $k\text{-}\mathrm{OV}_{n,d}$ (Definition 4),
  $k\text{-}\mathrm{Int}_{n,d}$ (Definition 5), $2\text{-}\mathrm{OV}_{n,d}$,
  $2\text{-}\mathrm{Int}_{n,d}$, and iterated intersection $S_{n,d}$ (Definition 26).
* Layered depth-3 Boolean circuit models (`AndOrGenCircuit`, `OrAndGenCircuit`,
  `AndOrAndCircuit`, `OrAndOrCircuit`), built over `Cslib.Logic.PL.Term` / `Clause` / `CNF`,
  together with De Morgan duality, connections to `List (CNF V)` and `AltFormula`, and Lemma 24
  (upper $t$-limits fool $\mathrm{OR} \circ \mathcal{C}_t^+$ and $\mathrm{OR} \circ \mathrm{AND}$
  circuits of bottom positive fan-in $t$).
* Proposition 10 (Kőnig's theorem for finite bipartite graphs), proved from
  `Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover`.
-/

public section

namespace Papers.lipics_stacs_2024_25

open Cslib.Logic.PL

/-! ### Boolean function classes, maxterms, $t$-limits, and co-disjointness -/

section BooleanFunctions

variable {V : Type*}

/-- **Definition 6 (Monotone Boolean function).** A Boolean function `f : (V → Bool) → Bool` is
monotone if `x ≤ y` pointwise implies `f x ≤ f y`. -/
@[expose] def IsMonotone (f : (V → Bool) → Bool) : Prop :=
  ∀ x y : V → Bool, x ≤ y → f x ≤ f y

/-- **Definition 7 (Unate Boolean function).** A Boolean function `f` is unate if there exist a
monotone function `g` and a polarity string `s` such that `f x = g (x ⊕ s)` for all `x`. -/
@[expose] def IsUnate (f : (V → Bool) → Bool) : Prop :=
  ∃ (g : (V → Bool) → Bool) (s : V → Bool),
    IsMonotone g ∧ ∀ x, f x = g (fun i => xor (x i) (s i))

/-- The class $\mathcal{C}_t^+$ of unate Boolean functions that are positive unate (`s i = false`)
on at most `t` variables. -/
@[expose] def IsPosUnateBounded [Fintype V] (t : ℕ) (f : (V → Bool) → Bool) : Prop :=
  ∃ (g : (V → Bool) → Bool) (s : V → Bool),
    IsMonotone g ∧ (Finset.univ.filter fun i => s i = false).card ≤ t ∧
      ∀ x, f x = g (fun i => xor (x i) (s i))

/-- The class $\mathcal{C}_t^-$ of unate Boolean functions that are negative unate (`s i = true`)
on at most `t` variables. -/
@[expose] def IsNegUnateBounded [Fintype V] (t : ℕ) (f : (V → Bool) → Bool) : Prop :=
  ∃ (g : (V → Bool) → Bool) (s : V → Bool),
    IsMonotone g ∧ (Finset.univ.filter fun i => s i = true).card ≤ t ∧
      ∀ x, f x = g (fun i => xor (x i) (s i))

/-- Monotone functions are unate (with polarity vector all-`false`). -/
theorem IsMonotone.isUnate {f : (V → Bool) → Bool} (hf : IsMonotone f) : IsUnate f :=
  ⟨f, fun _ => false, hf, fun x => by simp⟩

/-- Every function in $\mathcal{C}_t^+$ is unate. -/
theorem IsPosUnateBounded.isUnate [Fintype V] {t : ℕ} {f : (V → Bool) → Bool}
    (hf : IsPosUnateBounded t f) : IsUnate f :=
  let ⟨g, s, hg, _, hfg⟩ := hf
  ⟨g, s, hg, hfg⟩

/-- Every function in $\mathcal{C}_t^-$ is unate. -/
theorem IsNegUnateBounded.isUnate [Fintype V] {t : ℕ} {f : (V → Bool) → Bool}
    (hf : IsNegUnateBounded t f) : IsUnate f :=
  let ⟨g, s, hg, _, hfg⟩ := hf
  ⟨g, s, hg, hfg⟩

/-- Negating a monotone function and its input yields a monotone function. -/
theorem IsMonotone.dual {g : (V → Bool) → Bool} (hg : IsMonotone g) :
    IsMonotone (fun z => !g (fun i => !z i)) := by
  intro x y hxy
  have hle : (fun i => !y i) ≤ (fun i => !x i) := fun i => by
    have hi := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hgle := hg _ _ hle
  cases hy' : g (fun i => !y i) <;> cases hx' : g (fun i => !x i) <;> simp_all

/-- De Morgan duality between $\mathcal{C}_t^+$ and $\mathcal{C}_t^-$: negating a function in
$\mathcal{C}_t^-$ produces a function in $\mathcal{C}_t^+$. -/
theorem isPosUnateBounded_not_iff_isNegUnateBounded [Fintype V] (t : ℕ)
    (f : (V → Bool) → Bool) :
    IsPosUnateBounded t (fun x => !f x) ↔ IsNegUnateBounded t f := by
  constructor
  · rintro ⟨g, s, hg, hcard, hfg⟩
    refine ⟨fun z => !g (fun i => !z i), fun i => !s i, hg.dual, ?_, fun x => ?_⟩
    · simpa [Bool.not_eq_true'] using hcard
    · have hx := congrArg Bool.not (hfg x)
      simp only [Bool.not_not] at hx
      rw [hx]
      congr 1
      apply congrArg g
      funext i
      dsimp only
      cases x i <;> cases s i <;> rfl
  · rintro ⟨g, s, hg, hcard, hfg⟩
    refine ⟨fun z => !g (fun i => !z i), fun i => !s i, hg.dual, ?_, fun x => ?_⟩
    · simpa [Bool.not_eq_false'] using hcard
    · dsimp only
      rw [hfg x]
      congr 1
      apply congrArg g
      funext i
      cases x i <;> cases s i <;> rfl

/-- **Definition 8 (Maximal 0-input / maxterm).** An input `x` is a maximal $0$-input of `f` if
`f x = false` and every strictly larger input `y > x` satisfies `f y = true`. -/
@[expose] def IsMaximalZeroInput (f : (V → Bool) → Bool) (x : V → Bool) : Prop :=
  f x = false ∧ ∀ y : V → Bool, x < y → f y = true

/-- **Definition 9 ($t$-limit).** A vector `y` is a $t$-limit for a set `B` if for every set `T`
of at most `t` coordinates there exists `x ∈ B` with `y ≠ x` agreeing with `y` on `T`.
(When `t ≤ Fintype.card V`, requiring `T.card ≤ t` is equivalent to `T.card = t`.) -/
@[expose] def IsTLimit (t : ℕ) (B : Set (V → Bool)) (y : V → Bool) : Prop :=
  ∀ T : Finset V, T.card ≤ t → ∃ x ∈ B, y ≠ x ∧ ∀ i ∈ T, y i = x i

/-- **Definition 9 (Upper $t$-limit).** A vector `y` is an upper $t$-limit for `B` if for every
set `T` of at most `t` coordinates there exists `x ∈ B` with `y ≠ x`, `x ≤ y`, and `y|_T = x|_T`.
-/
@[expose] def IsUpperTLimit (t : ℕ) (B : Set (V → Bool)) (y : V → Bool) : Prop :=
  ∀ T : Finset V, T.card ≤ t → ∃ x ∈ B, y ≠ x ∧ x ≤ y ∧ ∀ i ∈ T, y i = x i

/-- Every upper $t$-limit is a $t$-limit. -/
theorem IsUpperTLimit.isTLimit {t : ℕ} {B : Set (V → Bool)} {y : V → Bool}
    (hy : IsUpperTLimit t B y) : IsTLimit t B y := fun T hT =>
  let ⟨x, hxB, hne, _, heq⟩ := hy T hT
  ⟨x, hxB, hne, heq⟩

/-- Monotonicity of $t$-limits under set inclusion: if `y` is a $t$-limit for `B` and `B ⊆ B'`,
then `y` is a $t$-limit for `B'`. -/
theorem IsTLimit.mono {t : ℕ} {B B' : Set (V → Bool)} {y : V → Bool}
    (hy : IsTLimit t B y) (hsub : B ⊆ B') : IsTLimit t B' y := fun T hT =>
  let ⟨x, hxB, hne, heq⟩ := hy T hT
  ⟨x, hsub hxB, hne, heq⟩

/-- Monotonicity of upper $t$-limits under set inclusion. -/
theorem IsUpperTLimit.mono {t : ℕ} {B B' : Set (V → Bool)} {y : V → Bool}
    (hy : IsUpperTLimit t B y) (hsub : B ⊆ B') : IsUpperTLimit t B' y := fun T hT =>
  let ⟨x, hxB, hne, hle, heq⟩ := hy T hT
  ⟨x, hsub hxB, hne, hle, heq⟩

/-- When `t ≤ Fintype.card V`, the `T.card ≤ t` formulation of `IsUpperTLimit` is equivalent to
the exact-size `T.card = t` formulation. -/
theorem isUpperTLimit_iff_card_eq [Fintype V] {t : ℕ} (ht : t ≤ Fintype.card V)
    {B : Set (V → Bool)} {y : V → Bool} :
    IsUpperTLimit t B y ↔
      ∀ T : Finset V, T.card = t → ∃ x ∈ B, y ≠ x ∧ x ≤ y ∧ ∀ i ∈ T, y i = x i := by
  constructor
  · intro hy T hT
    exact hy T hT.le
  · intro hy T hT
    obtain ⟨T', hTT', hT'card⟩ := Finset.exists_superset_card_eq hT ht
    obtain ⟨x, hxB, hne, hle, heq⟩ := hy T' hT'card
    exact ⟨x, hxB, hne, hle, fun i hi => heq i (hTT' hi)⟩

/-- **Definition 14 (Co-disjoint vectors).** Two Boolean vectors `u` and `v` are co-disjoint if
there is no coordinate where both are `false`. -/
@[expose] def IsCoDisjoint (u v : V → Bool) : Prop :=
  ∀ i : V, u i = true ∨ v i = true

/-- Co-disjointness is symmetric. -/
theorem IsCoDisjoint.symm {u v : V → Bool} (h : IsCoDisjoint u v) : IsCoDisjoint v u :=
  fun i => (h i).symm

/-- Co-disjointness means no coordinate is `false` in both vectors. -/
theorem isCoDisjoint_iff_not_both_false {u v : V → Bool} :
    IsCoDisjoint u v ↔ ∀ i, ¬(u i = false ∧ v i = false) := by
  constructor
  · intro h i ⟨hu, hv⟩
    rcases h i with h1 | h2 <;> simp_all
  · intro h i
    cases hu : u i <;> cases hv : v i
    · exact absurd ⟨hu, hv⟩ (h i)
    · exact .inr rfl
    · exact .inl rfl
    · exact .inl rfl

/-- An upper $t$-limit of a set on which a $\mathcal{C}_t^+$ function vanishes also makes that
function evaluate to `false`. -/
theorem eval_eq_false_of_isPosUnateBounded_of_isUpperTLimit [Fintype V] {t : ℕ}
    {f : (V → Bool) → Bool} (hf : IsPosUnateBounded t f)
    {B : Set (V → Bool)} {y : V → Bool}
    (hB : ∀ x ∈ B, f x = false) (hy : IsUpperTLimit t B y) :
    f y = false := by
  obtain ⟨g, s, hg, hcard, hfg⟩ := hf
  set P : Finset V := Finset.univ.filter fun i => s i = false
  obtain ⟨x, hxB, -, hxy, hagree⟩ := hy P hcard
  have hle : (fun i => xor (y i) (s i)) ≤ (fun i => xor (x i) (s i)) := by
    intro i
    dsimp only
    by_cases hs : s i = false
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩
      rw [hagree i hiP]
    · have hst : s i = true := Bool.eq_true_of_not_eq_false hs
      have hxi : x i ≤ y i := hxy i
      rw [hst]
      cases hx : x i <;> cases hy' : y i <;> simp_all
  have hgx : g (fun i => xor (x i) (s i)) = false := by
    rw [← hfg x]
    exact hB x hxB
  have hgy : g (fun i => xor (y i) (s i)) ≤ false := (hg _ _ hle).trans_eq hgx
  rw [hfg y]
  exact Bool.eq_false_of_le_false hgy

end BooleanFunctions

/-! ### Orthogonal Vectors and Intersection Problems -/

section Problems

/-- Input variable index type for $k\text{-}\mathrm{OV}_{n,d}$ and $k\text{-}\mathrm{Int}_{n,d}$:
tuple index `Fin k`, vector index `Fin n`, and coordinate `Fin d`. -/
abbrev KOVVar (k n d : ℕ) : Type := Fin k × Fin n × Fin d

/-- **Definition 4 ($k\text{-}\mathrm{OV}_{n,d}$).** Given $k$ tuples of $n$ Boolean vectors of
dimension $d$, decide whether there exist $a_1 \in A_1, \dots, a_k \in A_k$ with empty common
intersection ($a_1 \cap \dots \cap a_k = \emptyset$). -/
def kOV (k n d : ℕ) (x : KOVVar k n d → Bool) : Bool :=
  decide (∃ a : Fin k → Fin n, ∀ l : Fin d, ∃ i : Fin k, x (i, a i, l) = false)

/-- **Definition 5 ($k\text{-}\mathrm{Int}_{n,d}$).** The negation of $k\text{-}\mathrm{OV}_{n,d}$:
every choice of $a_1 \in A_1, \dots, a_k \in A_k$ has non-empty common intersection. -/
def kInt (k n d : ℕ) (x : KOVVar k n d → Bool) : Bool :=
  decide (∀ a : Fin k → Fin n, ∃ l : Fin d, ∀ i : Fin k, x (i, a i, l) = true)

/-- Semantics of `kOV`. -/
theorem kOV_eq_true_iff (k n d : ℕ) (x : KOVVar k n d → Bool) :
    kOV k n d x = true ↔
      ∃ a : Fin k → Fin n, ∀ l : Fin d, ∃ i : Fin k, x (i, a i, l) = false := by
  simp [kOV]

/-- Semantics of `kInt`. -/
theorem kInt_eq_true_iff (k n d : ℕ) (x : KOVVar k n d → Bool) :
    kInt k n d x = true ↔
      ∀ a : Fin k → Fin n, ∃ l : Fin d, ∀ i : Fin k, x (i, a i, l) = true := by
  simp [kInt]

/-- False-value characterization of `kInt`. -/
theorem kInt_eq_false_iff (k n d : ℕ) (x : KOVVar k n d → Bool) :
    kInt k n d x = false ↔
      ∃ a : Fin k → Fin n, ∀ l : Fin d, ∃ i : Fin k, x (i, a i, l) = false := by
  rw [Bool.eq_false_iff, ne_eq, kInt_eq_true_iff]
  push Not
  simp [Bool.not_eq_true]

/-- $k\text{-}\mathrm{OV}_{n,d}$ is the negation of $k\text{-}\mathrm{Int}_{n,d}$. -/
theorem kOV_eq_not_kInt (k n d : ℕ) (x : KOVVar k n d → Bool) :
    kOV k n d x = !kInt k n d x := by
  rw [Bool.eq_iff_iff, kOV_eq_true_iff, Bool.not_eq_true', kInt_eq_false_iff]

/-- $k\text{-}\mathrm{Int}_{n,d}$ is the negation of $k\text{-}\mathrm{OV}_{n,d}$. -/
theorem kInt_eq_not_kOV (k n d : ℕ) (x : KOVVar k n d → Bool) :
    kInt k n d x = !kOV k n d x := by
  rw [kOV_eq_not_kInt, Bool.not_not]

/-- $k\text{-}\mathrm{Int}_{n,d}$ is a monotone Boolean function. -/
theorem isMonotone_kInt (k n d : ℕ) : IsMonotone (kInt k n d) := by
  intro x y hxy
  cases hx : kInt k n d x
  · exact Bool.false_le _
  · have hy : kInt k n d y = true := by
      rw [kInt_eq_true_iff] at hx ⊢
      intro a
      obtain ⟨l, hl⟩ := hx a
      refine ⟨l, fun i => ?_⟩
      have h1 := hxy (i, a i, l)
      rw [hl i] at h1
      exact Bool.eq_true_of_true_le h1
    rw [hy]

/-- Input variable index type for $2\text{-}\mathrm{OV}_{n,d}$, $2\text{-}\mathrm{Int}_{n,d}$,
and iterated intersection $S_{n,d}$: `false` selects tuple $A$ and `true` selects tuple $B$. -/
abbrev TwoOVVar (n d : ℕ) : Type := Bool × Fin n × Fin d

/-- $2\text{-}\mathrm{OV}_{n,d}$ on `TwoOVVar n d`. -/
def twoOV (n d : ℕ) (x : TwoOVVar n d → Bool) : Bool :=
  decide (∃ i j : Fin n, ∀ l : Fin d, x (false, i, l) = false ∨ x (true, j, l) = false)

/-- $2\text{-}\mathrm{Int}_{n,d}$ on `TwoOVVar n d`. -/
def twoInt (n d : ℕ) (x : TwoOVVar n d → Bool) : Bool :=
  decide (∀ i j : Fin n, ∃ l : Fin d, x (false, i, l) = true ∧ x (true, j, l) = true)

/-- **Definition 26 (Iterated Intersection $S_{n,d}$).** Given $A = (a_1, \dots, a_n)$ and
$B = (b_1, \dots, b_n)$ in $\{0,1\}^d$, $S_{n,d}(A, B) = 1$ iff $a_i \cap b_i \neq \emptyset$
for every $i \in [n]$. -/
def iteratedInt (n d : ℕ) (x : TwoOVVar n d → Bool) : Bool :=
  decide (∀ i : Fin n, ∃ l : Fin d, x (false, i, l) = true ∧ x (true, i, l) = true)

/-- Semantics of `twoOV`. -/
theorem twoOV_eq_true_iff (n d : ℕ) (x : TwoOVVar n d → Bool) :
    twoOV n d x = true ↔
      ∃ i j : Fin n, ∀ l : Fin d, x (false, i, l) = false ∨ x (true, j, l) = false := by
  simp [twoOV]

/-- Semantics of `twoInt`. -/
theorem twoInt_eq_true_iff (n d : ℕ) (x : TwoOVVar n d → Bool) :
    twoInt n d x = true ↔
      ∀ i j : Fin n, ∃ l : Fin d, x (false, i, l) = true ∧ x (true, j, l) = true := by
  simp [twoInt]

/-- Semantics of `iteratedInt`. -/
theorem iteratedInt_eq_true_iff (n d : ℕ) (x : TwoOVVar n d → Bool) :
    iteratedInt n d x = true ↔
      ∀ i : Fin n, ∃ l : Fin d, x (false, i, l) = true ∧ x (true, i, l) = true := by
  simp [iteratedInt]

/-- $2\text{-}\mathrm{OV}_{n,d}$ is the negation of $2\text{-}\mathrm{Int}_{n,d}$. -/
theorem twoOV_eq_not_twoInt (n d : ℕ) (x : TwoOVVar n d → Bool) :
    twoOV n d x = !twoInt n d x := by
  rw [Bool.eq_iff_iff, twoOV_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    twoInt_eq_true_iff]
  push Not
  simp [Bool.not_eq_true, or_iff_not_imp_left]

/-- Canonical variable equivalence between `KOVVar 2 n d` and `TwoOVVar n d`. -/
@[expose] def twoOVVarEquiv (n d : ℕ) : KOVVar 2 n d ≃ TwoOVVar n d where
  toFun p := (decide (p.1 = 1), p.2.1, p.2.2)
  invFun q := (if q.1 then 1 else 0, q.2.1, q.2.2)
  left_inv p := by
    rcases p with ⟨i, j, l⟩
    fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨b, j, l⟩
    cases b <;> rfl

/-- `kInt 2 n d` agrees with `twoInt n d` along `twoOVVarEquiv`. -/
theorem kInt_two_eq_twoInt (n d : ℕ) (x : TwoOVVar n d → Bool) :
    kInt 2 n d (x ∘ twoOVVarEquiv n d) = twoInt n d x := by
  rw [Bool.eq_iff_iff, kInt_eq_true_iff, twoInt_eq_true_iff]
  constructor
  · intro h i j
    obtain ⟨l, hl⟩ := h (fun r => if r = 0 then i else j)
    exact ⟨l, hl 0, hl 1⟩
  · intro h a
    obtain ⟨l, hl0, hl1⟩ := h (a 0) (a 1)
    refine ⟨l, fun i => ?_⟩
    fin_cases i
    · exact hl0
    · exact hl1

/-- `kOV 2 n d` agrees with `twoOV n d` along `twoOVVarEquiv`. -/
theorem kOV_two_eq_twoOV (n d : ℕ) (x : TwoOVVar n d → Bool) :
    kOV 2 n d (x ∘ twoOVVarEquiv n d) = twoOV n d x := by
  rw [kOV_eq_not_kInt, kInt_two_eq_twoInt, twoOV_eq_not_twoInt]

end Problems

/-! ### Layered Depth-3 Boolean Circuits -/

section Circuits

variable {V W : Type*}

/-- A layered depth-3 $\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{G}$ circuit whose bottom gates
are arbitrary Boolean functions `bottom : List ((V → Bool) → Bool)`, with gate sharing permitted
between middle OR gates. -/
structure AndOrGenCircuit (V : Type*) where
  /-- The bottom-layer gates. -/
  bottom : List ((V → Bool) → Bool)
  /-- Each middle OR gate is specified by the list of bottom gate indices feeding into it. -/
  middle : List (List (Fin bottom.length))

/-- A layered depth-3 $\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{G}$ circuit whose bottom gates
are arbitrary Boolean functions `bottom : List ((V → Bool) → Bool)`, with gate sharing permitted
between middle AND gates. -/
structure OrAndGenCircuit (V : Type*) where
  /-- The bottom-layer gates. -/
  bottom : List ((V → Bool) → Bool)
  /-- Each middle AND gate is specified by the list of bottom gate indices feeding into it. -/
  middle : List (List (Fin bottom.length))

namespace AndOrGenCircuit

/-- Top fan-in (number of middle OR gates). -/
@[expose] def topFanIn (C : AndOrGenCircuit V) : ℕ := C.middle.length

/-- Number of bottom gates. -/
@[expose] def bottomCount (C : AndOrGenCircuit V) : ℕ := C.bottom.length

/-- Total number of gates (top gate + middle gates + bottom gates). -/
@[expose] def size (C : AndOrGenCircuit V) : ℕ := 1 + C.middle.length + C.bottom.length

/-- Evaluate a single middle OR gate. -/
@[expose] def evalMiddle (C : AndOrGenCircuit V)
    (m : List (Fin C.bottom.length)) (x : V → Bool) : Bool :=
  m.any fun i => C.bottom.get i x

/-- Evaluate the depth-3 $\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{G}$ circuit. -/
@[expose] def eval (C : AndOrGenCircuit V) (x : V → Bool) : Bool :=
  C.middle.all fun m => C.evalMiddle m x

/-- Evaluation of `eval` as universal quantification over middle gates. -/
theorem eval_eq_true_iff (C : AndOrGenCircuit V) (x : V → Bool) :
    C.eval x = true ↔ ∀ m ∈ C.middle, C.evalMiddle m x = true := by
  simp [eval]

/-- False evaluation of `eval` yields a falsified middle gate. -/
theorem eval_eq_false_iff (C : AndOrGenCircuit V) (x : V → Bool) :
    C.eval x = false ↔ ∃ m ∈ C.middle, C.evalMiddle m x = false := by
  simp [eval]

/-- Evaluation of a middle OR gate as existential quantification over its bottom gates. -/
theorem evalMiddle_eq_true_iff (C : AndOrGenCircuit V) (m : List (Fin C.bottom.length))
    (x : V → Bool) :
    C.evalMiddle m x = true ↔ ∃ i ∈ m, C.bottom.get i x = true := by
  simp [evalMiddle]

/-- False evaluation of a middle OR gate. -/
theorem evalMiddle_eq_false_iff (C : AndOrGenCircuit V) (m : List (Fin C.bottom.length))
    (x : V → Bool) :
    C.evalMiddle m x = false ↔ ∀ i ∈ m, C.bottom.get i x = false := by
  simp [evalMiddle]

/-- `C.topFanIn` equals `C.middle.length`. -/
theorem topFanIn_eq (C : AndOrGenCircuit V) : C.topFanIn = C.middle.length := rfl

/-- If `C.middle` is empty, `C.eval x = true` for all `x`. -/
theorem eval_of_middle_nil {C : AndOrGenCircuit V} (hm : C.middle = []) (x : V → Bool) :
    C.eval x = true := by
  simp [eval, hm]

/-- Every bottom gate belongs to $\mathcal{C}_t^+$. -/
@[expose] def HasBottomPosUnate [Fintype V] (C : AndOrGenCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, IsPosUnateBounded t g

/-- **Lemma 24 (unate generalization).** If a middle OR gate of an
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ circuit evaluates to `false` on every
input in `B`, and `y` is an upper $t$-limit for `B`, then that middle gate also evaluates to
`false` on `y`. -/
theorem evalMiddle_eq_false_of_isUpperTLimit [Fintype V] {t : ℕ}
    (C : AndOrGenCircuit V) (hC : C.HasBottomPosUnate t)
    {m : List (Fin C.bottom.length)} {B : Set (V → Bool)} {y : V → Bool}
    (hB : ∀ x ∈ B, C.evalMiddle m x = false) (hy : IsUpperTLimit t B y) :
    C.evalMiddle m y = false := by
  rw [evalMiddle_eq_false_iff]
  intro i hi
  have hg : IsPosUnateBounded t (C.bottom.get i) := hC _ (List.get_mem _ i)
  refine eval_eq_false_of_isPosUnateBounded_of_isUpperTLimit hg (fun x hxB => ?_) hy
  exact (evalMiddle_eq_false_iff C m x).mp (hB x hxB) i hi

end AndOrGenCircuit

namespace OrAndGenCircuit

/-- Top fan-in (number of middle AND gates). -/
@[expose] def topFanIn (C : OrAndGenCircuit V) : ℕ := C.middle.length

/-- Number of bottom gates. -/
@[expose] def bottomCount (C : OrAndGenCircuit V) : ℕ := C.bottom.length

/-- Total number of gates. -/
@[expose] def size (C : OrAndGenCircuit V) : ℕ := 1 + C.middle.length + C.bottom.length

/-- Evaluate a single middle AND gate. -/
@[expose] def evalMiddle (C : OrAndGenCircuit V)
    (m : List (Fin C.bottom.length)) (x : V → Bool) : Bool :=
  m.all fun i => C.bottom.get i x

/-- Evaluate the depth-3 $\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{G}$ circuit. -/
@[expose] def eval (C : OrAndGenCircuit V) (x : V → Bool) : Bool :=
  C.middle.any fun m => C.evalMiddle m x

/-- Every bottom gate belongs to $\mathcal{C}_t^-$. -/
@[expose] def HasBottomNegUnate [Fintype V] (C : OrAndGenCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, IsNegUnateBounded t g

/-- De Morgan dual: negating every bottom gate turns an
$\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{G}$ circuit into an
$\mathrm{AND} \circ \mathrm{OR} \circ \neg\mathcal{G}$ circuit. -/
@[expose] def negate (C : OrAndGenCircuit V) : AndOrGenCircuit V where
  bottom := C.bottom.map fun g x => !g x
  middle := C.middle.map fun m => m.map fun i => ⟨i.val, by simp⟩

@[simp] theorem negate_topFanIn (C : OrAndGenCircuit V) : C.negate.topFanIn = C.topFanIn := by
  simp [negate, AndOrGenCircuit.topFanIn, topFanIn]

@[simp] theorem negate_bottomCount (C : OrAndGenCircuit V) :
    C.negate.bottomCount = C.bottomCount := by
  simp [negate, AndOrGenCircuit.bottomCount, bottomCount]

@[simp] theorem negate_size (C : OrAndGenCircuit V) : C.negate.size = C.size := by
  simp [negate, AndOrGenCircuit.size, size]

/-- De Morgan duality for `OrAndGenCircuit.negate`. -/
@[simp] theorem eval_negate (C : OrAndGenCircuit V) (x : V → Bool) :
    C.negate.eval x = !C.eval x := by
  simp only [negate, AndOrGenCircuit.eval, AndOrGenCircuit.evalMiddle, eval, evalMiddle,
    List.all_map, List.any_map, Function.comp_def]
  rw [Bool.eq_iff_iff]
  simp

/-- Negating an $\mathrm{OR} \circ \mathrm{AND} \circ \mathcal{C}_t^-$ circuit yields an
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ circuit. -/
theorem hasBottomPosUnate_negate [Fintype V] {t : ℕ} {C : OrAndGenCircuit V}
    (hC : C.HasBottomNegUnate t) : C.negate.HasBottomPosUnate t := by
  intro g hg
  simp only [negate, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact (isPosUnateBounded_not_iff_isNegUnateBounded t g₀).mpr (hC g₀ hg₀)

end OrAndGenCircuit

/-- A layered depth-3 $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit on variable
type `V`, with bottom AND gates represented as `Cslib.Logic.PL.Term V` and gate sharing allowed
between middle OR gates. -/
structure AndOrAndCircuit (V : Type*) where
  /-- Bottom AND gates (conjunctions of literals). -/
  bottom : List (Term V)
  /-- Middle OR gates, each taking a list of indices into `bottom`. -/
  middle : List (List (Fin bottom.length))

/-- A layered depth-3 $\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit on variable
type `V`, with bottom OR gates represented as `Cslib.Logic.PL.Clause V` and gate sharing allowed
between middle AND gates. -/
structure OrAndOrCircuit (V : Type*) where
  /-- Bottom OR gates (disjunctions of literals). -/
  bottom : List (Clause V)
  /-- Middle AND gates, each taking a list of indices into `bottom`. -/
  middle : List (List (Fin bottom.length))

namespace AndOrAndCircuit

/-- Top fan-in (number of middle OR gates). -/
@[expose] def topFanIn (C : AndOrAndCircuit V) : ℕ := C.middle.length

/-- Number of bottom AND gates. -/
@[expose] def bottomCount (C : AndOrAndCircuit V) : ℕ := C.bottom.length

/-- Total number of gates (1 top AND + middle ORs + bottom ANDs). -/
@[expose] def size (C : AndOrAndCircuit V) : ℕ := 1 + C.middle.length + C.bottom.length

/-- Evaluate a single middle OR gate (DNF subcircuit). -/
@[expose] def evalMiddle (C : AndOrAndCircuit V)
    (m : List (Fin C.bottom.length)) (x : V → Bool) : Bool :=
  m.any fun i => (C.bottom.get i).eval x

/-- Evaluate the $\mathrm{AND} \circ \mathrm{OR} \circ \mathrm{AND}$ circuit. -/
@[expose] def eval (C : AndOrAndCircuit V) (x : V → Bool) : Bool :=
  C.middle.all fun m => C.evalMiddle m x

/-- Evaluation of `eval`. -/
theorem eval_eq_true_iff (C : AndOrAndCircuit V) (x : V → Bool) :
    C.eval x = true ↔ ∀ m ∈ C.middle, C.evalMiddle m x = true := by
  simp [eval]

/-- False evaluation of `eval`. -/
theorem eval_eq_false_iff (C : AndOrAndCircuit V) (x : V → Bool) :
    C.eval x = false ↔ ∃ m ∈ C.middle, C.evalMiddle m x = false := by
  simp [eval]

/-- Evaluation of a middle OR gate. -/
theorem evalMiddle_eq_true_iff (C : AndOrAndCircuit V) (m : List (Fin C.bottom.length))
    (x : V → Bool) :
    C.evalMiddle m x = true ↔ ∃ i ∈ m, (C.bottom.get i).eval x = true := by
  simp [evalMiddle]

/-- False evaluation of a middle OR gate. -/
theorem evalMiddle_eq_false_iff (C : AndOrAndCircuit V) (m : List (Fin C.bottom.length))
    (x : V → Bool) :
    C.evalMiddle m x = false ↔ ∀ i ∈ m, (C.bottom.get i).eval x = false := by
  simp [evalMiddle]

/-- `C.topFanIn` equals `C.middle.length`. -/
theorem topFanIn_eq (C : AndOrAndCircuit V) : C.topFanIn = C.middle.length := rfl

/-- `C.size` equals `1 + C.middle.length + C.bottom.length`. -/
theorem size_eq (C : AndOrAndCircuit V) : C.size = 1 + C.middle.length + C.bottom.length := rfl

/-- Total size of an `AndOrAndCircuit` is at least `1`. -/
theorem one_le_size (C : AndOrAndCircuit V) : 1 ≤ C.size := by
  simp only [size]
  omega

/-- Every bottom AND gate has total fan-in at most `t`. -/
@[expose] def HasBottomFanIn (C : AndOrAndCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, g.length ≤ t

/-- Every bottom AND gate has at most `t` positive literals. -/
@[expose] def HasBottomPosFanIn (C : AndOrAndCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, (g.filter fun l => l.2).length ≤ t

/-- Bottom fan-in `≤ t` implies bottom positive fan-in `≤ t`. -/
theorem HasBottomFanIn.hasBottomPosFanIn {C : AndOrAndCircuit V} {t : ℕ}
    (h : C.HasBottomFanIn t) : C.HasBottomPosFanIn t :=
  fun g hg => (List.length_filter_le _ g).trans (h g hg)

/-- Embed an `AndOrAndCircuit` into `AndOrGenCircuit`. -/
def toGen (C : AndOrAndCircuit V) : AndOrGenCircuit V where
  bottom := C.bottom.map fun g x => g.eval x
  middle := C.middle.map fun m => m.map fun i => ⟨i.val, by simp⟩

@[simp] theorem toGen_topFanIn (C : AndOrAndCircuit V) : C.toGen.topFanIn = C.topFanIn := by
  simp [toGen, AndOrGenCircuit.topFanIn, topFanIn]

@[simp] theorem toGen_eval (C : AndOrAndCircuit V) (x : V → Bool) :
    C.toGen.eval x = C.eval x := by
  simp [toGen, AndOrGenCircuit.eval, AndOrGenCircuit.evalMiddle, eval, evalMiddle,
    List.all_map, List.any_map, Function.comp_def]

/-- Every conjunction of literals with at most `t` positive literals belongs to $\mathcal{C}_t^+$.
-/
theorem term_isPosUnateBounded [Fintype V] {t : ℕ} (g : Term V)
    (hg : (g.filter fun l => l.2).length ≤ t) :
    IsPosUnateBounded t (fun x => g.eval x) := by
  classical
  by_cases hcontra : ∃ v : V, (v, true) ∈ g ∧ (v, false) ∈ g
  · obtain ⟨v, hvt, hvf⟩ := hcontra
    refine ⟨fun _ => false, fun _ => true, fun _ _ _ => le_rfl, by simp, fun x => ?_⟩
    rw [Bool.eq_false_iff, ne_eq, Term.eval_eq_true_iff]
    intro hall
    have h1 := hall (v, true) hvt
    have h2 := hall (v, false) hvf
    simp_all
  · push Not at hcontra
    let P : Finset V := ((g.filter fun l => l.2).map Prod.fst).toFinset
    let Q : Finset V := ((g.filter fun l => !l.2).map Prod.fst).toFinset
    have hPQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro v hvP hvQ
      simp only [P, Q, List.mem_toFinset, List.mem_map, List.mem_filter] at hvP hvQ
      obtain ⟨⟨v₁, b₁⟩, ⟨hmem1, hb1⟩, rfl⟩ := hvP
      obtain ⟨⟨v₂, b₂⟩, ⟨hmem2, hb2⟩, hv2⟩ := hvQ
      dsimp at hv2
      subst hv2
      have hb1' : b₁ = true := hb1
      have hb2' : b₂ = false := by simpa using hb2
      subst hb1'; subst hb2'
      exact hcontra v₂ hmem1 hmem2
    let s : V → Bool := fun v => !decide (v ∈ P)
    let fmono : (V → Bool) → Bool := fun z => decide (∀ v ∈ P ∪ Q, z v = true)
    refine ⟨fmono, s, ?_, ?_, fun x => ?_⟩
    · intro z₁ z₂ hz
      cases h1 : fmono z₁
      · exact Bool.false_le _
      · have h2 : fmono z₂ = true := by
          simp only [fmono, decide_eq_true_eq] at h1 ⊢
          intro v hv
          exact Bool.eq_true_of_true_le (h1 v hv ▸ hz v)
        rw [h2]
    · have hfilt : (Finset.univ.filter fun i => s i = false) = P := by
        ext v
        simp [s]
      rw [hfilt]
      calc P.card ≤ ((g.filter fun l => l.2).map Prod.fst).length := List.toFinset_card_le _
        _ = (g.filter fun l => l.2).length := List.length_map _
        _ ≤ t := hg
    · rw [Bool.eq_iff_iff, Term.eval_eq_true_iff]
      simp only [fmono, decide_eq_true_eq, Finset.mem_union]
      constructor
      · intro h v hv
        rcases hv with hvP | hvQ
        · simp only [s, hvP, decide_true, Bool.not_true, Bool.xor_false]
          simp only [P, List.mem_toFinset, List.mem_map, List.mem_filter] at hvP
          obtain ⟨⟨v', b⟩, ⟨hmem, hb⟩, rfl⟩ := hvP
          have hb' : b = true := hb
          subst hb'
          exact h (v', true) hmem
        · have hvnotP : v ∉ P := Finset.disjoint_right.mp hPQ hvQ
          simp only [s, hvnotP, decide_false, Bool.not_false, Bool.xor_true]
          simp only [Q, List.mem_toFinset, List.mem_map, List.mem_filter] at hvQ
          obtain ⟨⟨v', b⟩, ⟨hmem, hb⟩, rfl⟩ := hvQ
          have hb' : b = false := by simpa using hb
          subst hb'
          have hxv := h (v', false) hmem
          simp [hxv]
      · intro h ⟨v, b⟩ hmem
        cases b
        · have hvQ : v ∈ Q := by
            simp only [Q, List.mem_toFinset, List.mem_map, List.mem_filter]
            exact ⟨(v, false), ⟨hmem, rfl⟩, rfl⟩
          have hvnotP : v ∉ P := Finset.disjoint_right.mp hPQ hvQ
          have hv := h v (.inr hvQ)
          simp only [s, hvnotP, decide_false, Bool.not_false, Bool.xor_true,
            Bool.not_eq_true'] at hv
          exact hv
        · have hvP : v ∈ P := by
            simp only [P, List.mem_toFinset, List.mem_map, List.mem_filter]
            exact ⟨(v, true), ⟨hmem, rfl⟩, rfl⟩
          have hv := h v (.inl hvP)
          simp only [s, hvP, decide_true, Bool.not_true, Bool.xor_false] at hv
          exact hv

/-- An `AndOrAndCircuit` with bottom positive fan-in `≤ t` embeds into an
$\mathrm{AND} \circ \mathrm{OR} \circ \mathcal{C}_t^+$ circuit. -/
theorem toGen_hasBottomPosUnate [Fintype V] {t : ℕ}
    {C : AndOrAndCircuit V} (hC : C.HasBottomPosFanIn t) :
    C.toGen.HasBottomPosUnate t := by
  intro g hg
  simp only [toGen, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact term_isPosUnateBounded g₀ (hC g₀ hg₀)

/-- **Lemma 24 (for $\mathrm{OR} \circ \mathrm{AND}$ subcircuits).** If a middle OR gate of an
`AndOrAndCircuit` with bottom positive fan-in `≤ t` evaluates to `false` on `B`, and `y` is an
upper $t$-limit for `B`, then it evaluates to `false` on `y`. -/
theorem evalMiddle_eq_false_of_isUpperTLimit [Finite V] {t : ℕ}
    (C : AndOrAndCircuit V) (hC : C.HasBottomPosFanIn t)
    {m : List (Fin C.bottom.length)} {B : Set (V → Bool)} {y : V → Bool}
    (hB : ∀ x ∈ B, C.evalMiddle m x = false) (hy : IsUpperTLimit t B y) :
    C.evalMiddle m y = false := by
  let _ := Fintype.ofFinite V
  let m' : List (Fin C.toGen.bottom.length) := m.map fun i => ⟨i.val, by simp [toGen]⟩
  have hconv : ∀ z, C.toGen.evalMiddle m' z = C.evalMiddle m z := fun z => by
    simp [toGen, m', AndOrGenCircuit.evalMiddle, evalMiddle, List.any_map, Function.comp_def]
  rw [← hconv y]
  exact C.toGen.evalMiddle_eq_false_of_isUpperTLimit (toGen_hasBottomPosUnate hC)
    (fun x hx => (hconv x).trans (hB x hx)) hy

end AndOrAndCircuit

namespace OrAndOrCircuit

/-- Top fan-in (number of middle AND gates). -/
@[expose] def topFanIn (C : OrAndOrCircuit V) : ℕ := C.middle.length

/-- Number of bottom OR gates. -/
@[expose] def bottomCount (C : OrAndOrCircuit V) : ℕ := C.bottom.length

/-- Total number of gates (1 top OR + middle ANDs + bottom ORs). -/
@[expose] def size (C : OrAndOrCircuit V) : ℕ := 1 + C.middle.length + C.bottom.length

/-- Evaluate a single middle AND gate (CNF subcircuit). -/
@[expose] def evalMiddle (C : OrAndOrCircuit V)
    (m : List (Fin C.bottom.length)) (x : V → Bool) : Bool :=
  m.all fun i => (C.bottom.get i).eval x

/-- Evaluate the $\mathrm{OR} \circ \mathrm{AND} \circ \mathrm{OR}$ circuit. -/
@[expose] def eval (C : OrAndOrCircuit V) (x : V → Bool) : Bool :=
  C.middle.any fun m => C.evalMiddle m x

/-- Evaluation of `eval`. -/
theorem eval_eq_true_iff (C : OrAndOrCircuit V) (x : V → Bool) :
    C.eval x = true ↔ ∃ m ∈ C.middle, C.evalMiddle m x = true := by
  simp [eval]

/-- Evaluation of a middle AND gate. -/
theorem evalMiddle_eq_true_iff (C : OrAndOrCircuit V) (m : List (Fin C.bottom.length))
    (x : V → Bool) :
    C.evalMiddle m x = true ↔ ∀ i ∈ m, (C.bottom.get i).eval x = true := by
  simp [evalMiddle]

/-- `C.topFanIn` equals `C.middle.length`. -/
theorem topFanIn_eq (C : OrAndOrCircuit V) : C.topFanIn = C.middle.length := rfl

/-- `C.bottomCount` equals `C.bottom.length`. -/
theorem bottomCount_eq (C : OrAndOrCircuit V) : C.bottomCount = C.bottom.length := rfl

/-- `C.size` equals `1 + C.middle.length + C.bottom.length`. -/
theorem size_eq (C : OrAndOrCircuit V) : C.size = 1 + C.middle.length + C.bottom.length := rfl

/-- Total size of an `OrAndOrCircuit` is at least `1`. -/
theorem one_le_size (C : OrAndOrCircuit V) : 1 ≤ C.size := by
  simp only [size]
  omega

/-- Top fan-in of an `OrAndOrCircuit` is at most its total size. -/
theorem topFanIn_le_size (C : OrAndOrCircuit V) : C.topFanIn ≤ C.size := by
  simp only [size, topFanIn]
  omega

/-- `1 + C.topFanIn ≤ C.size` for any `OrAndOrCircuit`. -/
theorem one_add_topFanIn_le_size (C : OrAndOrCircuit V) : 1 + C.topFanIn ≤ C.size := by
  simp only [size, topFanIn]
  omega

/-- `max C.bottomCount C.topFanIn ≤ C.size` for any `OrAndOrCircuit`. -/
theorem max_bottomCount_topFanIn_le_size (C : OrAndOrCircuit V) :
    max C.bottomCount C.topFanIn ≤ C.size := by
  simp only [size, topFanIn, bottomCount]
  omega

/-- If an `OrAndOrCircuit` evaluates to `true` on some input, its top fan-in is at least `1`. -/
theorem topFanIn_pos_of_eval_eq_true {C : OrAndOrCircuit V} {x : V → Bool}
    (h : C.eval x = true) : 1 ≤ C.topFanIn := by
  obtain ⟨m, hm, -⟩ := (eval_eq_true_iff C x).mp h
  rw [topFanIn_eq]
  exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hm)

/-- Every bottom OR gate has total fan-in at most `t`. -/
@[expose] def HasBottomFanIn (C : OrAndOrCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, g.length ≤ t

/-- Every bottom OR gate has at most `t` negated literals. -/
@[expose] def HasBottomNegFanIn (C : OrAndOrCircuit V) (t : ℕ) : Prop :=
  ∀ g ∈ C.bottom, (g.filter fun l => !l.2).length ≤ t

/-- Bottom fan-in `≤ t` implies bottom negation fan-in `≤ t`. -/
theorem HasBottomFanIn.hasBottomNegFanIn {C : OrAndOrCircuit V} {t : ℕ}
    (h : C.HasBottomFanIn t) : C.HasBottomNegFanIn t :=
  fun g hg => (List.length_filter_le _ g).trans (h g hg)

/-- De Morgan dual: negating every bottom literal turns an `OrAndOrCircuit` into an
`AndOrAndCircuit`. -/
@[expose] def negate (C : OrAndOrCircuit V) : AndOrAndCircuit V where
  bottom := C.bottom.map fun c => c.map fun l => (l.1, !l.2)
  middle := C.middle.map fun m => m.map fun i => ⟨i.val, by simp⟩

@[simp] theorem negate_topFanIn (C : OrAndOrCircuit V) : C.negate.topFanIn = C.topFanIn := by
  simp [negate, AndOrAndCircuit.topFanIn, topFanIn]

@[simp] theorem negate_bottomCount (C : OrAndOrCircuit V) :
    C.negate.bottomCount = C.bottomCount := by
  simp [negate, AndOrAndCircuit.bottomCount, bottomCount]

@[simp] theorem negate_size (C : OrAndOrCircuit V) : C.negate.size = C.size := by
  simp [negate, AndOrAndCircuit.size, size]

private theorem term_eval_negateClause (x : V → Bool) (c : Clause V) :
    Term.eval x (c.map fun l => (l.1, !l.2)) = !Clause.eval x c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.map_cons, Term.eval_cons, Clause.eval_cons, ih, Bool.not_or]
    congr 1
    simp only [Literal.eval]
    cases x l.1 <;> cases l.2 <;> rfl

/-- De Morgan duality for `OrAndOrCircuit.negate`. -/
@[simp] theorem eval_negate (C : OrAndOrCircuit V) (x : V → Bool) :
    C.negate.eval x = !C.eval x := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', AndOrAndCircuit.eval_eq_true_iff, Bool.eq_false_iff,
    ne_eq, eval_eq_true_iff]
  simp only [negate, AndOrAndCircuit.evalMiddle_eq_true_iff,
    evalMiddle_eq_true_iff, List.get_eq_getElem, List.getElem_map, term_eval_negateClause]
  constructor
  · rintro h ⟨m, hm, hmtrue⟩
    have hm' : m.map (fun i : Fin C.bottom.length =>
        (⟨i.val, by simp⟩ : Fin (C.bottom.map fun c => c.map fun l => (l.1, !l.2)).length)) ∈
        C.middle.map (fun m => m.map fun i => ⟨i.val, by simp⟩) :=
      List.mem_map.mpr ⟨m, hm, rfl⟩
    obtain ⟨i, hi, hfalse⟩ := h _ hm'
    simp only [List.mem_map] at hi
    obtain ⟨i₀, hi₀, hi₀eq⟩ := hi
    have h1 := hmtrue i₀ hi₀
    rw [← hi₀eq] at hfalse
    simp [h1] at hfalse
  · intro h m' hm'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    have hmfalse : ¬ ∀ i ∈ m, (C.bottom[i.val]).eval x = true := fun hall => h ⟨m, hm, hall⟩
    push Not at hmfalse
    obtain ⟨i, hi, hne⟩ := hmfalse
    refine ⟨⟨i.val, by simp⟩, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
    simp [Bool.eq_false_of_not_eq_true hne]

/-- Negating an `OrAndOrCircuit` with bottom negation fan-in `≤ t` yields an `AndOrAndCircuit`
with bottom positive fan-in `≤ t`. -/
theorem hasBottomPosFanIn_negate {t : ℕ} {C : OrAndOrCircuit V}
    (hC : C.HasBottomNegFanIn t) : C.negate.HasBottomPosFanIn t := by
  intro g hg
  simp only [negate, List.mem_map] at hg
  obtain ⟨c, hc, rfl⟩ := hg
  have hfilt : ((c.map fun l => (l.1, !l.2)).filter fun l => l.2).length =
      (c.filter fun l => !l.2).length := by
    rw [List.filter_map]
    simp [Function.comp_def]
  rw [hfilt]
  exact hC c hc

/-- Negating an `OrAndOrCircuit` with bottom fan-in `≤ t` yields an `AndOrAndCircuit` with
bottom fan-in `≤ t`. -/
theorem hasBottomFanIn_negate {t : ℕ} {C : OrAndOrCircuit V}
    (hC : C.HasBottomFanIn t) : C.negate.HasBottomFanIn t := by
  intro g hg
  simp only [negate, List.mem_map] at hg
  obtain ⟨c, hc, rfl⟩ := hg
  simpa using hC c hc

/-- Build an `OrAndOrCircuit` from a list of CNFs (disjunction of CNFs), with exact top fan-in
equal to `Fs.length`. -/
def ofCNFList : List (CNF V) → OrAndOrCircuit V
  | [] => ⟨[], []⟩
  | φ :: Fs =>
    let C := ofCNFList Fs
    { bottom := φ ++ C.bottom
      middle :=
        ((List.finRange φ.length).map fun j =>
            ⟨j.val, List.length_append ▸ Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) ::
          C.middle.map fun m => m.map fun i => ⟨φ.length + i.val, by simp⟩ }

/-- The bottom clauses of `ofCNFList Fs` are `Fs.flatten`. -/
@[simp] theorem ofCNFList_bottom (Fs : List (CNF V)) :
    (ofCNFList Fs).bottom = Fs.flatten := by
  induction Fs with
  | nil => rfl
  | cons φ Fs ih => simp [ofCNFList, ih]

/-- The top fan-in of `ofCNFList Fs` is `Fs.length`. -/
@[simp] theorem ofCNFList_topFanIn (Fs : List (CNF V)) :
    (ofCNFList Fs).topFanIn = Fs.length := by
  induction Fs with
  | nil => rfl
  | cons φ Fs ih =>
    simp only [ofCNFList, topFanIn, List.length_cons, List.length_map] at ih ⊢
    omega

/-- The number of bottom clauses of `ofCNFList Fs` is `Fs.flatten.length`. -/
@[simp] theorem ofCNFList_bottomCount (Fs : List (CNF V)) :
    (ofCNFList Fs).bottomCount = Fs.flatten.length := by
  simp [bottomCount]

/-- Evaluating `ofCNFList Fs` is the disjunction of the CNFs in `Fs`. -/
@[simp] theorem ofCNFList_eval (Fs : List (CNF V)) (x : V → Bool) :
    (ofCNFList Fs).eval x = Fs.any fun φ => φ.eval x := by
  induction Fs with
  | nil => rfl
  | cons φ Fs ih =>
    simp only [ofCNFList, eval, evalMiddle, List.any_cons, List.get_eq_getElem]
    congr 1
    · rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
      simp only [List.all_map, Function.comp_def, List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · intro h c hc
        obtain ⟨j, rfl⟩ := List.get_of_mem hc
        have hj := h j
        simp only [List.getElem_append_left j.isLt] at hj
        exact hj
      · intro h j
        simp only [List.getElem_append_left j.isLt]
        exact h _ (List.getElem_mem j.isLt)
    · rw [← ih]
      simp only [eval, evalMiddle, List.any_map, List.all_map, Function.comp_def,
        List.get_eq_getElem]
      congr 1
      funext m
      congr 1
      funext i
      simp [List.getElem_append_right (Nat.le_add_right φ.length i.val)]

/-- If every clause in every CNF of `Fs` has length at most `t`, then `ofCNFList Fs` has bottom
fan-in at most `t`. -/
theorem ofCNFList_hasBottomFanIn {Fs : List (CNF V)} {t : ℕ}
    (h : ∀ φ ∈ Fs, ∀ c ∈ φ, c.length ≤ t) : (ofCNFList Fs).HasBottomFanIn t := by
  intro c hc
  rw [ofCNFList_bottom, List.mem_flatten] at hc
  obtain ⟨φ, hφ, hcφ⟩ := hc
  exact h φ hφ c hcφ

/-- For a depth-3 alternating formula `f : AltFormula n 3` with OR at the root, `ofCNFList f`
evaluates identically to `AltFormula.eval .or f`. -/
theorem ofCNFList_eval_altFormula {n : ℕ} (f : Cslib.Circuits.Boolean.AltFormula n 3)
    (x : Fin n → Bool) :
    (ofCNFList f).eval x = Cslib.Circuits.Boolean.AltFormula.eval .or f x := by
  rw [ofCNFList_eval]
  rfl

private theorem altFormula_size_depth1 {n : ℕ} (c : Cslib.Circuits.Boolean.AltFormula n 1) :
    Cslib.Circuits.Boolean.AltFormula.size (d := 1) c = 1 := by
  have hc0 : (c.map fun l => Cslib.Circuits.Boolean.AltFormula.size (d := 0) l).sum = 0 := by
    induction c with
    | nil => rfl
    | cons _ _ _ => simp [Cslib.Circuits.Boolean.AltFormula.size]
  rw [Cslib.Circuits.Boolean.AltFormula.size, hc0]

private theorem altFormula_size_depth2 {n : ℕ} (φ : Cslib.Circuits.Boolean.AltFormula n 2) :
    Cslib.Circuits.Boolean.AltFormula.size (d := 2) φ = 1 + φ.length := by
  have hφ : (φ.map fun c => Cslib.Circuits.Boolean.AltFormula.size (d := 1) c).sum =
      φ.length := by
    induction φ with
    | nil => rfl
    | cons c rest ihc =>
      rw [List.map_cons, List.sum_cons, List.length_cons, altFormula_size_depth1, ihc]
      omega
  rw [Cslib.Circuits.Boolean.AltFormula.size, hφ]

private theorem ofCNFList_middle_length (Fs : List (CNF V)) :
    (ofCNFList Fs).middle.length = Fs.length :=
  ofCNFList_topFanIn Fs

private theorem ofCNFList_bottom_length (Fs : List (CNF V)) :
    (ofCNFList Fs).bottom.length = Fs.flatten.length := by
  rw [ofCNFList_bottom]

/-- The circuit size of `ofCNFList f` equals `AltFormula.size f` for `f : AltFormula n 3`. -/
theorem ofCNFList_size_eq_altFormula_size {n : ℕ} (f : Cslib.Circuits.Boolean.AltFormula n 3) :
    (ofCNFList f).size = Cslib.Circuits.Boolean.AltFormula.size f := by
  rw [size, ofCNFList_middle_length, ofCNFList_bottom_length]
  induction f with
  | nil => rfl
  | cons φ Fs ih =>
    rw [List.length_cons, List.flatten_cons, List.length_append,
      Cslib.Circuits.Boolean.AltFormula.size, List.map_cons, List.sum_cons,
      altFormula_size_depth2]
    rw [Cslib.Circuits.Boolean.AltFormula.size] at ih
    omega

/-! #### Projection restrictions on `OrAndOrCircuit` -/

/-- Evaluate a variable projection `ρ : V → Bool ⊕ W` on an input `x : W → Bool`: `.inl b` is a
constant bit and `.inr w` reads input bit `w`. -/
@[expose] def evalProj (ρ : V → Bool ⊕ W) (x : W → Bool) (v : V) : Bool :=
  match ρ v with
  | .inl b => b
  | .inr w => x w

/-- Evaluating `evalProj` at a coordinate mapped to constant `.inl b`. -/
@[simp] theorem evalProj_eq_inl {ρ : V → Bool ⊕ W} {v : V} {b : Bool} (h : ρ v = .inl b)
    (x : W → Bool) : evalProj ρ x v = b := by
  simp [evalProj, h]

/-- Evaluating `evalProj` at a coordinate mapped to variable `.inr w`. -/
@[simp] theorem evalProj_eq_inr {ρ : V → Bool ⊕ W} {v : V} {w : W} (h : ρ v = .inr w)
    (x : W → Bool) : evalProj ρ x v = x w := by
  simp [evalProj, h]

/-- Evaluating `evalProj` at an everywhere-variable map `fun u => .inr (f u)`. -/
@[simp] theorem evalProj_inr (f : V → W) (x : W → Bool) (v : V) :
    evalProj (fun u => .inr (f u)) x v = x (f v) :=
  rfl

/-- Restrict a clause along a projection `ρ`: returns `none` if some literal is fixed to `true`,
and `some c'` otherwise. -/
def restrictClause (ρ : V → Bool ⊕ W) : Clause V → Option (Clause W)
  | [] => some []
  | (v, pol) :: c =>
    match ρ v with
    | .inl b => if b == pol then none else restrictClause ρ c
    | .inr w => (restrictClause ρ c).map fun c' => (w, pol) :: c'

theorem restrictClause_eq_none_iff (ρ : V → Bool ⊕ W) (c : Clause V) :
    restrictClause ρ c = none ↔ ∃ l ∈ c, ρ l.1 = .inl l.2 := by
  induction c with
  | nil => simp [restrictClause]
  | cons l c ih =>
    rcases l with ⟨v, pol⟩
    simp only [restrictClause]
    cases hρ : ρ v with
    | inl b =>
      by_cases hbp : (b == pol) = true
      · have hbeq : b = pol := by simpa using hbp
        subst hbeq
        simp only [hbp, ↓reduceIte, true_iff]
        exact ⟨(v, b), List.mem_cons_self, hρ⟩
      · have hne : b ≠ pol := by simpa using hbp
        simp only [hbp, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨l', hl', hl'ρ⟩
          exact ⟨l', List.mem_cons_of_mem _ hl', hl'ρ⟩
        · rintro ⟨l', hl', hl'ρ⟩
          rcases List.mem_cons.mp hl' with rfl | hmem
          · rw [hρ] at hl'ρ
            exact absurd (Sum.inl.inj hl'ρ) hne
          · exact ⟨l', hmem, hl'ρ⟩
    | inr w =>
      simp only [Option.map_eq_none_iff, ih]
      constructor
      · rintro ⟨l', hl', hl'ρ⟩
        exact ⟨l', List.mem_cons_of_mem _ hl', hl'ρ⟩
      · rintro ⟨l', hl', hl'ρ⟩
        rcases List.mem_cons.mp hl' with rfl | hmem
        · simp [hρ] at hl'ρ
        · exact ⟨l', hmem, hl'ρ⟩

theorem restrictClause_eval_of_none {ρ : V → Bool ⊕ W} {c : Clause V}
    (h : restrictClause ρ c = none) (x : W → Bool) :
    c.eval (evalProj ρ x) = true := by
  rw [restrictClause_eq_none_iff] at h
  obtain ⟨l, hl, hρ⟩ := h
  rw [Clause.eval_eq_true_iff]
  exact ⟨l, hl, by simp [evalProj, hρ]⟩

theorem restrictClause_eval_of_some {ρ : V → Bool ⊕ W} {c : Clause V} {c' : Clause W}
    (h : restrictClause ρ c = some c') (x : W → Bool) :
    c'.eval x = c.eval (evalProj ρ x) := by
  induction c generalizing c' with
  | nil =>
    simp only [restrictClause, Option.some.injEq] at h
    subst h
    rfl
  | cons l c ih =>
    rcases l with ⟨v, pol⟩
    simp only [restrictClause] at h
    cases hρ : ρ v with
    | inl b =>
      rw [hρ] at h
      by_cases hbp : (b == pol) = true
      · simp [hbp] at h
      · simp only [hbp, Bool.false_eq_true, ↓reduceIte] at h
        rw [ih h, Clause.eval_cons]
        have hlit : Literal.eval (evalProj ρ x) (v, pol) = false := by
          simp [Literal.eval, evalProj, hρ, hbp]
        rw [hlit, Bool.false_or]
    | inr w =>
      rw [hρ] at h
      cases hrc : restrictClause ρ c with
      | none => simp [hrc] at h
      | some rest =>
        simp only [hrc, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Clause.eval_cons, ih hrc, Literal.eval, evalProj, hρ]

/-- Index transport through `List.filterMap`: maps an index `i` of `l` to the corresponding
index in `l.filterMap f`, or `none` if `f (l.get i) = none`. -/
def filterMapIdx {α β : Type*} (f : α → Option β) :
    (l : List α) → Fin l.length → Option (Fin (l.filterMap f).length)
  | [], i => i.elim0
  | a :: l, ⟨0, _⟩ =>
    match h : f a with
    | none => none
    | some _ => some ⟨0, by simp [h]⟩
  | a :: l, ⟨k + 1, hk⟩ =>
    match h : f a with
    | none =>
      (filterMapIdx f l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).map fun j =>
        ⟨j.val, by simp [h, j.isLt]⟩
    | some _ =>
      (filterMapIdx f l ⟨k, Nat.lt_of_succ_lt_succ hk⟩).map fun j =>
        ⟨j.val + 1, by simp [h, j.isLt]⟩

theorem filterMapIdx_eq_none {α β : Type*} (f : α → Option β) (l : List α) (i : Fin l.length) :
    filterMapIdx f l i = none ↔ f (l.get i) = none := by
  induction l with
  | nil => exact i.elim0
  | cons a l ih =>
    rcases i with ⟨_ | k, hk⟩
    · simp only [filterMapIdx, List.get_eq_getElem, List.getElem_cons_zero]
      split <;> simp_all
    · simp only [filterMapIdx, List.get_eq_getElem, List.getElem_cons_succ]
      split <;> simp_all [ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

theorem filterMapIdx_eq_some {α β : Type*} (f : α → Option β) (l : List α) (i : Fin l.length)
    {j : Fin (l.filterMap f).length} (h : filterMapIdx f l i = some j) :
    f (l.get i) = some ((l.filterMap f).get j) := by
  induction l with
  | nil => exact i.elim0
  | cons a l ih =>
    rcases i with ⟨_ | k, hk⟩
    · simp only [filterMapIdx] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        simp_all [List.get_eq_getElem]
    · simp only [filterMapIdx] at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j', hj', rfl⟩ := h
        have hih := ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hj'
        simp_all [List.get_eq_getElem]
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j', hj', rfl⟩ := h
        have hih := ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hj'
        simp_all [List.get_eq_getElem]

/-- Restrict an `OrAndOrCircuit` along a variable projection `ρ : V → Bool ⊕ W`. -/
def restrictProj (ρ : V → Bool ⊕ W) (C : OrAndOrCircuit V) : OrAndOrCircuit W where
  bottom := C.bottom.filterMap (restrictClause ρ)
  middle := C.middle.map fun m => m.filterMap (filterMapIdx (restrictClause ρ) C.bottom)

/-- Projection restriction preserves top fan-in. -/
@[simp] theorem restrictProj_topFanIn (ρ : V → Bool ⊕ W) (C : OrAndOrCircuit V) :
    (C.restrictProj ρ).topFanIn = C.topFanIn := by
  simp [restrictProj, topFanIn]

/-- Projection restriction does not increase the number of bottom gates. -/
theorem restrictProj_bottomCount_le (ρ : V → Bool ⊕ W) (C : OrAndOrCircuit V) :
    (C.restrictProj ρ).bottomCount ≤ C.bottomCount :=
  List.length_filterMap_le _ _

/-- Projection restriction does not increase total circuit size. -/
theorem restrictProj_size_le (ρ : V → Bool ⊕ W) (C : OrAndOrCircuit V) :
    (C.restrictProj ρ).size ≤ C.size := by
  simp only [size, restrictProj, List.length_map]
  have h := List.length_filterMap_le (restrictClause ρ) C.bottom
  omega

/-- Evaluating `C.restrictProj ρ` on `x` equals evaluating `C` on `evalProj ρ x`. -/
@[simp] theorem restrictProj_eval (ρ : V → Bool ⊕ W) (C : OrAndOrCircuit V) (x : W → Bool) :
    (C.restrictProj ρ).eval x = C.eval (evalProj ρ x) := by
  rw [Bool.eq_iff_iff, eval_eq_true_iff, eval_eq_true_iff]
  simp only [restrictProj]
  constructor
  · rintro ⟨m', hm', hm'eval⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    refine ⟨m, hm, ?_⟩
    rw [evalMiddle_eq_true_iff] at hm'eval ⊢
    intro i hi
    cases hidx : filterMapIdx (restrictClause ρ) C.bottom i with
    | none =>
      exact restrictClause_eval_of_none ((filterMapIdx_eq_none _ _ i).mp hidx) x
    | some j =>
      have hmem : j ∈ m.filterMap (filterMapIdx (restrictClause ρ) C.bottom) :=
        List.mem_filterMap.mpr ⟨i, hi, hidx⟩
      have hjeval := hm'eval j hmem
      have hrc := filterMapIdx_eq_some (restrictClause ρ) C.bottom i hidx
      rw [← restrictClause_eval_of_some hrc x]
      exact hjeval
  · rintro ⟨m, hm, hmeval⟩
    refine ⟨m.filterMap (filterMapIdx (restrictClause ρ) C.bottom),
      List.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
    rw [evalMiddle_eq_true_iff] at hmeval ⊢
    intro j hj
    obtain ⟨i, hi, hidx⟩ := List.mem_filterMap.mp hj
    have hrc := filterMapIdx_eq_some (restrictClause ρ) C.bottom i hidx
    rw [restrictClause_eval_of_some hrc x]
    exact hmeval i hi

end OrAndOrCircuit

end Circuits

/-! ### Proposition 10: Kőnig's Theorem -/

section Konig

/-- **Proposition 10 (Kőnig's theorem).** In any finite bipartite graph `G : L × R → Bool`, there
exist a maximum matching `M` and a minimum vertex cover `C` of equal cardinality. Proved directly
from `Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover`. -/
theorem konig_bipartite_matching_vertexCover {L R : Type*} [Finite L] [Finite R]
    (G : L × R → Bool) :
    ∃ (M : Finset (L × R)) (C : Cslib.Algorithms.Lean.MaxFlow.VertexCover L R),
      Cslib.Algorithms.Lean.MaxFlow.IsMaxMatching G M ∧
      Cslib.Algorithms.Lean.MaxFlow.IsMinVertexCover G C ∧
      M.card = C.size := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  obtain ⟨M, U, -, hmax, hmin, heq⟩ :=
    Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover G
  exact ⟨M, Cslib.Algorithms.Lean.Matroid.separatorCover
    (Cslib.Algorithms.Lean.Matroid.bipartiteEdges G) U, hmax, hmin, heq⟩

end Konig

end Papers.lipics_stacs_2024_25
