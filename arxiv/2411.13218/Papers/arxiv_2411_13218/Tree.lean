module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2411_13218.Minimal

/-!
# CAD Trees and Reduction Rules (Section 5.1 & 5.2 Definitions)

This module formalizes the combinatorial CAD-tree machinery and reduction relations of Sections 5.1
and 5.2 of Michel, Mathonet, and Zénaïdi, *On Minimal and Minimum Cylindrical Algebraic
Decompositions* (`arXiv:2411.13218`):

* `CADTree` (**Definition `\ref{def:CADTREE}`**, `main.tex:523`): odd-ary rooted trees of uniform
  depth `n` with Boolean leaf labels `{0, 1}` and recursive subtree labels `L(I)`.
* `CAD.level`, `CAD.cellFrom`, `CAD.cellAt`, `AdaptedCAD.tree` (**Definition `\ref{def:treeCAD}`**,
  `main.tex:539`): canonical 1-based tuple indexing of cells and the CAD tree `Tree(𝒞, S)`.
* `prefixMap`, `psiMap` (**Definition `\ref{def:auxpsi}`**, `main.tex:572`): the `k`-th prefix map
  `p_k` and tuple relabeling map `ψ_A` for an even tuple `A`, verified against the piecewise
  formula of Definition `\ref{def:auxpsi}` (`psiMap_eq_piecewise`).
* `IsTreeRedRule`, `CADTree.reduce` (**Definition `\ref{def:CADtreeRed}`**, `main.tex:584`):
  CAD tree reduction rules `Ψ_A`, proven equivalent to Condition `\eqref{eqn:L}`
  (`isTreeRedRule_iff_eq_subtree`), with `T' = (ψ_A(T), L ∘ ψ_A⁻¹)`.
* `CADRedRule`, `CADRed` (**Definition `\ref{def:CADRed}`**, `main.tex:594`): lifting of `Ψ_A` to
  a `CAD(S)` reduction rule `Φ_A`, strict coarsening `CADRed S 𝒞 𝒞' → 𝒞' < 𝒞`, and strong
  normalization `cadRed_terminating` (`Relation.Terminating (CADRed S)`).
-/

public section

open Function Set

namespace Papers.arxiv_2411_13218

/-! ### CAD trees (Definition `\ref{def:CADTREE}`) -/

/-- A CAD tree of depth `n` (Definition `\ref{def:CADTREE}`, `main.tex:523`): a rooted odd-ary tree
whose leaves (at depth `n`) carry labels in `{0, 1}` (represented as `Bool`) and where each
internal node has `2 * u + 1` ordered children indexed by `1, …, 2 * u + 1`. -/
inductive CADTree : ℕ → Type
  /-- A leaf of depth `0` carrying Boolean membership label `val`. -/
  | leaf (val : Bool) : CADTree 0
  /-- An internal node of depth `n + 1` with `2 * u + 1` ordered subtrees. -/
  | node {n : ℕ} (u : ℕ) (children : Fin (2 * u + 1) → CADTree n) : CADTree (n + 1)

/-- The recursive label / subtree `L(I)` at a 1-based tuple `I ∈ (ℕ*)^k`, returning `none` if `I`
is not a node of the tree. Two nodes of the same depth have the same recursive label `L` of
Definition `\ref{def:CADTREE}` iff their `subtree?` values agree. -/
def CADTree.subtree? : {n : ℕ} → CADTree n → List ℕ → Option (Sigma CADTree)
  | _, T, [] => some ⟨_, T⟩
  | 0, _, _ :: _ => none
  | _ + 1, .node u ch, i :: rest =>
      if h : 1 ≤ i ∧ i ≤ 2 * u + 1 then
        (ch ⟨i - 1, by omega⟩).subtree? rest
      else
        none

/-- Membership of a 1-based tuple `I` in the node set `T` of a CAD tree. -/
def CADTree.memNodes {n : ℕ} (T : CADTree n) (I : List ℕ) : Prop :=
  (T.subtree? I).isSome

/-- The set of leaves (depth-`n` nodes) of a CAD tree of depth `n`. -/
def CADTree.leaves {n : ℕ} (T : CADTree n) : Set (List ℕ) :=
  {I | T.memNodes I ∧ I.length = n}

/-- Every node in `T` has length at most `n`, and its subtree has depth `n - I.length`. -/
theorem CADTree.subtree?_depth {n : ℕ} {T : CADTree n} {I : List ℕ} {d : ℕ} {sub : CADTree d}
    (h : T.subtree? I = some ⟨d, sub⟩) : I.length + d = n := by
  induction T generalizing I with
  | leaf b =>
    cases I with
    | nil =>
      simp only [CADTree.subtree?, Option.some.injEq, Sigma.mk.injEq] at h
      simpa using h.1.symm
    | cons _ _ => simp [CADTree.subtree?] at h
  | node u ch ih =>
    cases I with
    | nil =>
      simp only [CADTree.subtree?, Option.some.injEq, Sigma.mk.injEq] at h
      simp [h.1]
    | cons i rest =>
      simp only [CADTree.subtree?] at h
      split_ifs at h with hi
      have hlen := ih ⟨i - 1, by omega⟩ h
      simp only [List.length_cons]
      omega

/-- Every leaf `I ∈ T.leaves` has a depth-`0` subtree `.leaf b`. -/
theorem CADTree.subtree?_of_mem_leaves {n : ℕ} {T : CADTree n} {I : List ℕ}
    (hI : I ∈ T.leaves) : ∃ b : Bool, T.subtree? I = some ⟨0, .leaf b⟩ := by
  obtain ⟨hmem, hlen⟩ := hI
  rcases Option.isSome_iff_exists.1 hmem with ⟨⟨d, sub⟩, hsub⟩
  have hd : I.length + d = n := CADTree.subtree?_depth hsub
  have hd0 : d = 0 := by omega
  subst hd0
  cases sub with
  | leaf b => exact ⟨b, hsub⟩

/-- `CADTree.subtree?` on `[]` returns the tree itself. -/
theorem CADTree.subtree?_nil {n : ℕ} (T : CADTree n) : T.subtree? [] = some ⟨n, T⟩ := by
  cases T <;> rfl

/-- `CADTree.subtree?` on a leaf with a nonempty index returns `none`. -/
theorem CADTree.subtree?_leaf_cons (b : Bool) (i : ℕ) (r : List ℕ) :
    (CADTree.leaf b).subtree? (i :: r) = none := by
  rfl

/-- `CADTree.subtree?` on a node with index `i :: r`. -/
theorem CADTree.subtree?_node_cons {n u : ℕ} (ch : Fin (2 * u + 1) → CADTree n)
    (i : ℕ) (r : List ℕ) :
    (CADTree.node u ch).subtree? (i :: r) =
      if hi : 1 ≤ i ∧ i ≤ 2 * u + 1 then (ch ⟨i - 1, by omega⟩).subtree? r else none := by
  rfl

/-- `T.memNodes I` holds iff `T.subtree? I` is `some`. -/
theorem CADTree.memNodes_iff {n : ℕ} {T : CADTree n} {I : List ℕ} :
    T.memNodes I ↔ (T.subtree? I).isSome := by
  rfl

/-- `I ∈ T.leaves` holds iff `T.memNodes I` and `I.length = n`. -/
theorem CADTree.mem_leaves_iff {n : ℕ} {T : CADTree n} {I : List ℕ} :
    I ∈ T.leaves ↔ T.memNodes I ∧ I.length = n := by
  rfl

/-- The root `[]` belongs to every CAD tree. -/
theorem CADTree.nil_memNodes {n : ℕ} (T : CADTree n) : T.memNodes [] := by
  simp [CADTree.memNodes, CADTree.subtree?]

/-- Every CAD tree has a leftmost leaf consisting of `n` ones. -/
theorem CADTree.replicate_one_mem_leaves {n : ℕ} (T : CADTree n) :
    List.replicate n 1 ∈ T.leaves := by
  induction T with
  | leaf b =>
    exact ⟨by simp [CADTree.memNodes, CADTree.subtree?], rfl⟩
  | node u ch ih =>
    refine ⟨?_, by simp⟩
    have h1 : 1 ≤ 1 ∧ 1 ≤ 2 * u + 1 := by omega
    simp only [List.replicate_succ, CADTree.memNodes, CADTree.subtree?, h1]
    exact (ih ⟨0, by omega⟩).1

/-- Composing `subtree?` along list concatenation `I ++ R`. -/
theorem CADTree.subtree?_append {n : ℕ} {T : CADTree n} {I R : List ℕ} {d : ℕ} {sub : CADTree d}
    (h : T.subtree? I = some ⟨d, sub⟩) :
    T.subtree? (I ++ R) = sub.subtree? R := by
  induction T generalizing I with
  | leaf b =>
    cases I with
    | nil =>
      simp only [CADTree.subtree?, Option.some.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hsub⟩
      cases eq_of_heq hsub
      rfl
    | cons _ _ => simp [CADTree.subtree?] at h
  | node u ch ih =>
    cases I with
    | nil =>
      simp only [CADTree.subtree?, Option.some.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hsub⟩
      cases eq_of_heq hsub
      rfl
    | cons i rest =>
      simp only [CADTree.subtree?] at h
      split_ifs at h with hi
      simp only [List.cons_append, CADTree.subtree?, hi]
      exact ih ⟨i - 1, by omega⟩ h

/-- If `T.subtree? (I ++ R)` is `some`, then `T.subtree? I` is also `some`. -/
theorem CADTree.exists_subtree?_of_append {n : ℕ} {T : CADTree n} {I R : List ℕ}
    (h : (T.subtree? (I ++ R)).isSome) :
    ∃ (d : ℕ) (sub : CADTree d), T.subtree? I = some ⟨d, sub⟩ ∧ (sub.subtree? R).isSome := by
  induction T generalizing I with
  | leaf b =>
    cases I with
    | nil => exact ⟨0, .leaf b, rfl, h⟩
    | cons _ _ => simp [CADTree.subtree?] at h
  | node u ch ih =>
    cases I with
    | nil => exact ⟨_, .node u ch, rfl, h⟩
    | cons i rest =>
      simp only [List.cons_append, CADTree.subtree?] at h ⊢
      split_ifs at h with hi
      · simp only [hi]
        exact ih ⟨i - 1, by omega⟩ h
      · simp at h

/-! ### Prefix map `p_k` and relabeling map `ψ_A` (Definition `\ref{def:auxpsi}`) -/

/-- The `k`-th prefix map `p_k` (`main.tex:566`): takes the first `k` coordinates of a tuple `I`
(or all of `I` if `I.length < k`). -/
def prefixMap (k : ℕ) (I : List ℕ) : List ℕ :=
  I.take k

/-- The tuple relabeling map `ψ_A` associated to a tuple `A` (Definition `\ref{def:auxpsi}`,
`main.tex:572`): if `I` has length `≥ A.length` and shares its first `A.length - 1` entries with
`A`, then entry `A.length - 1` is decremented by `1` when equal to `A`'s last entry, decremented
by `2` when strictly greater, and left unchanged otherwise. -/
def psiMap : List ℕ → List ℕ → List ℕ
  | [], I => I
  | [_], [] => []
  | [a], i :: rest =>
      if i = a then (i - 1) :: rest
      else if a < i then (i - 2) :: rest
      else i :: rest
  | _ :: _ :: _, [] => []
  | j :: b :: restA, i :: restI =>
      if i = j then i :: psiMap (b :: restA) restI
      else i :: restI

/-- `psiMap A` leaves the empty list unchanged. -/
@[simp]
theorem psiMap_nil (A : List ℕ) : psiMap A [] = [] := by
  cases A with
  | nil => rfl
  | cons _ r => cases r <;> rfl

/-- Action of `psiMap [a]` on `i :: rest`. -/
theorem psiMap_singleton_cons (a i : ℕ) (rest : List ℕ) :
    psiMap [a] (i :: rest) =
      if i = a then (i - 1) :: rest
      else if a < i then (i - 2) :: rest
      else i :: rest := by
  rfl

/-- Action of `psiMap (j :: b :: restA)` on `i :: restI`. -/
theorem psiMap_cons_cons (j b i : ℕ) (restA restI : List ℕ) :
    psiMap (j :: b :: restA) (i :: restI) =
      if i = j then i :: psiMap (b :: restA) restI else i :: restI := by
  rfl

/-- `psiMap A` preserves tuple length. -/
@[simp]
theorem length_psiMap (A I : List ℕ) : (psiMap A I).length = I.length := by
  induction A generalizing I with
  | nil => rfl
  | cons a restA ih =>
    cases restA with
    | nil =>
      cases I with
      | nil => rfl
      | cons i restI =>
        rw [psiMap_singleton_cons]
        split_ifs <;> simp
    | cons b restA' =>
      cases I with
      | nil => rfl
      | cons i restI =>
        rw [psiMap_cons_cons]
        split_ifs <;> simp [ih]

/-- Verification that `psiMap A I` matches the exact piecewise formula of
Definition `\ref{def:auxpsi}` (`main.tex:575–580`). -/
theorem psiMap_eq_piecewise {A I : List ℕ} {k' : ℕ} (hA : A.length = k' + 1) :
    psiMap A I =
      if hlen : k' < I.length then
        if prefixMap k' I = prefixMap k' A then
          let a := A[k']'(by omega)
          let x := I[k']
          if x = a then I.set k' (x - 1)
          else if a < x then I.set k' (x - 2)
          else I
        else I
      else I := by
  induction k' generalizing A I with
  | zero =>
    cases A with
    | nil => simp at hA
    | cons a restA =>
      cases restA with
      | nil =>
        cases I with
        | nil => simp [psiMap]
        | cons i restI =>
          simp only [psiMap_singleton_cons, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
            prefixMap, List.take_zero, ↓reduceIte, List.getElem_cons_zero, List.set_cons_zero]
      | cons _ _ => simp at hA
  | succ k' ih =>
    cases A with
    | nil => simp at hA
    | cons j restA =>
      cases restA with
      | nil => simp at hA
      | cons b restA' =>
        have hlen' : (b :: restA').length = k' + 1 := by
          simp only [List.length_cons] at hA ⊢; omega
        cases I with
        | nil => simp [psiMap]
        | cons i restI =>
          rw [psiMap_cons_cons]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, ih hlen']
            by_cases hlen : k' < restI.length
            · have hlen1 : k' + 1 < (i :: restI).length := by simp; omega
              simp only [hlen, hlen1, ↓reduceDIte, prefixMap, List.take_succ_cons,
                List.cons.injEq, true_and, List.getElem_cons_succ, List.set_cons_succ]
              by_cases ht : restI.take k' = (b :: restA').take k'
              · simp only [ht, ↓reduceIte]
                split_ifs <;> rfl
              · simp only [ht, ↓reduceIte]
            · have hlen1 : ¬ (k' + 1 < (i :: restI).length) := by simp; omega
              simp only [hlen, hlen1, ↓reduceDIte]
          · simp only [hij, ↓reduceIte]
            by_cases hlen1 : k' + 1 < (i :: restI).length
            · have hne : prefixMap (k' + 1) (i :: restI) ≠
                  prefixMap (k' + 1) (j :: b :: restA') := by
                intro heq
                have h0 := congrArg List.head? heq
                simp only [prefixMap, List.take_succ_cons, List.head?_cons,
                  Option.some.injEq] at h0
                exact hij h0
              simp only [hlen1, ↓reduceDIte, hne, ↓reduceIte]
            · simp only [hlen1, ↓reduceDIte]

/-! ### CAD tree reduction rules `Ψ_A` (Definition `\ref{def:CADtreeRed}`) -/

/-- `IsTreeRedRule T A` asserts that `A` is an even node of `T` satisfying Condition `\eqref{eqn:L}`
(`L(A - e_k) = L(A) = L(A + e_k)`, Definition `\ref{def:CADtreeRed}`, `main.tex:584`). -/
def IsTreeRedRule : {n : ℕ} → CADTree n → List ℕ → Prop
  | 0, _, _ => False
  | _ + 1, _, [] => False
  | _ + 1, .node u ch, [a] =>
      ∃ ha : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1,
        ch ⟨a - 2, by omega⟩ = ch ⟨a - 1, by omega⟩ ∧
        ch ⟨a - 1, by omega⟩ = ch ⟨a, by omega⟩
  | _ + 1, .node u ch, i :: b :: rest =>
      ∃ hi : 1 ≤ i ∧ i ≤ 2 * u + 1,
        IsTreeRedRule (ch ⟨i - 1, by omega⟩) (b :: rest)

/-- Equivalence of `IsTreeRedRule T A` with Condition `\eqref{eqn:L}` (`main.tex:587`):
`A` is a nonempty even node of `T` with `L(A - e_k) = L(A) = L(A + e_k)`. -/
theorem isTreeRedRule_iff_eq_subtree {n : ℕ} {T : CADTree n} {A : List ℕ} :
    IsTreeRedRule T A ↔
      ∃ (k' : ℕ) (hA : A.length = k' + 1),
        let a := A[k']'(by omega)
        2 ≤ a ∧ a % 2 = 0 ∧
        T.memNodes A ∧
        T.subtree? (A.set k' (a - 1)) = T.subtree? A ∧
        T.subtree? A = T.subtree? (A.set k' (a + 1)) := by
  induction T generalizing A with
  | leaf b =>
    constructor
    · intro h; exact h.elim
    · rintro ⟨k', hA, -, -, hmem, -, -⟩
      cases A with
      | nil => simp at hA
      | cons _ _ => simp [CADTree.memNodes, CADTree.subtree?] at hmem
  | node u ch ih =>
    cases A with
    | nil =>
      constructor
      · intro h; exact h.elim
      · rintro ⟨k', hA, -⟩; simp at hA
    | cons a rest =>
      cases rest with
      | nil =>
        constructor
        · rintro ⟨⟨ha2, hae, hbound⟩, h1, h2⟩
          refine ⟨0, rfl, ha2, hae, ?_, ?_, ?_⟩
          · have hhi : 1 ≤ a ∧ a ≤ 2 * u + 1 := by omega
            simp [CADTree.memNodes, CADTree.subtree?, hhi]
          · have hhi1 : 1 ≤ a - 1 ∧ a - 1 ≤ 2 * u + 1 := by omega
            have hhi2 : 1 ≤ a ∧ a ≤ 2 * u + 1 := by omega
            simp only [List.getElem_cons_zero, List.set_cons_zero, CADTree.subtree?, hhi1, hhi2,
              ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
            have heq1 : (⟨a - 1 - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨a - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, h1]
          · have hhi2 : 1 ≤ a ∧ a ≤ 2 * u + 1 := by omega
            have hhi3 : 1 ≤ a + 1 ∧ a + 1 ≤ 2 * u + 1 := by omega
            simp only [List.getElem_cons_zero, List.set_cons_zero, CADTree.subtree?, hhi2, hhi3,
              ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
            have heq3 : (⟨a + 1 - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨a, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq3, h2]
        · rintro ⟨k', hA, ha2, hae, hmem, h1, h2⟩
          have hk0 : k' = 0 := by simp at hA; omega
          subst hk0
          simp only [List.getElem_cons_zero] at ha2 hae
          have hbound : a ≤ 2 * u + 1 := by
            simp only [CADTree.memNodes, CADTree.subtree?] at hmem
            split_ifs at hmem with h
            · exact h.2
            · simp at hmem
          have hhi1 : 1 ≤ a - 1 ∧ a - 1 ≤ 2 * u + 1 := by omega
          have hhi2 : 1 ≤ a ∧ a ≤ 2 * u + 1 := by omega
          have hhi3 : 1 ≤ a + 1 ∧ a + 1 ≤ 2 * u + 1 := by omega
          simp only [List.getElem_cons_zero, List.set_cons_zero, CADTree.subtree?, hhi1, hhi2,
            hhi3, and_self, ↓reduceDIte, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq,
            true_and] at h1 h2
          refine ⟨⟨ha2, hae, hbound⟩, ?_, ?_⟩
          · have heq1 : (⟨a - 2, by omega⟩ : Fin (2 * u + 1)) = ⟨a - 1 - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq1, h1]
          · have heq3 : (⟨a, by omega⟩ : Fin (2 * u + 1)) = ⟨a + 1 - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq3, h2]
      | cons b rest' =>
        constructor
        · rintro ⟨ha, hsub⟩
          obtain ⟨k', hk', ha2, hae, hmem, h1, h2⟩ := (ih ⟨a - 1, by omega⟩).1 hsub
          refine ⟨k' + 1, by simp [hk'], ?_, ?_, ?_, ?_, ?_⟩
          · simpa using ha2
          · simpa using hae
          · simp only [CADTree.memNodes, CADTree.subtree?, ha]
            exact hmem
          · simp only [List.getElem_cons_succ, List.set_cons_succ, CADTree.subtree?, ha]
            exact h1
          · simp only [List.getElem_cons_succ, List.set_cons_succ, CADTree.subtree?, ha]
            exact h2
        · rintro ⟨k', hA, ha2, hae, hmem, h1, h2⟩
          obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := by
            have : 2 ≤ (a :: b :: rest').length := by simp
            exact Nat.exists_eq_succ_of_ne_zero (by omega)
          have ha : 1 ≤ a ∧ a ≤ 2 * u + 1 := by
            simp only [CADTree.memNodes, CADTree.subtree?] at hmem
            split_ifs at hmem with h
            · exact h
            · simp at hmem
          have hk'' : (b :: rest').length = k'' + 1 := by
            simp only [List.length_cons] at hA ⊢; omega
          refine ⟨ha, (ih ⟨a - 1, by omega⟩).2 ⟨k'', hk'', ?_, ?_, ?_, ?_, ?_⟩⟩
          · simpa using ha2
          · simpa using hae
          · simp only [CADTree.memNodes, CADTree.subtree?, ha] at hmem
            exact hmem
          · simp only [List.getElem_cons_succ, List.set_cons_succ, CADTree.subtree?, ha] at h1
            exact h1
          · simp only [List.getElem_cons_succ, List.set_cons_succ, CADTree.subtree?, ha] at h2
            exact h2

/-- The reduced CAD tree `T'` obtained from `T` by applying reduction rule `Ψ_A`
(Definition `\ref{def:CADtreeRed}`, `main.tex:589`). -/
def CADTree.reduce : {n : ℕ} → CADTree n → List ℕ → CADTree n
  | 0, T, _ => T
  | _ + 1, .node u ch, [] => .node u ch
  | _ + 1, .node u ch, [a] =>
      if h : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1 then
        .node (u - 1) fun j ↦
          if hj : j.val + 1 ≤ a - 1 then ch ⟨j.val, by omega⟩
          else ch ⟨j.val + 2, by omega⟩
      else
        .node u ch
  | _ + 1, .node u ch, i :: a :: rest =>
      if hi : 1 ≤ i ∧ i ≤ 2 * u + 1 then
        .node u (Function.update ch ⟨i - 1, by omega⟩
          ((ch ⟨i - 1, by omega⟩).reduce (a :: rest)))
      else
        .node u ch

/-- **Verification of Definition `\ref{def:CADtreeRed}` (nodes)**: when `IsTreeRedRule T A`, the
nodes of `T.reduce A` are precisely `ψ_A(T)`. -/
theorem CADTree.memNodes_reduce_iff {n : ℕ} {T : CADTree n} {A : List ℕ}
    (hrule : IsTreeRedRule T A) (I' : List ℕ) :
    (T.reduce A).memNodes I' ↔ ∃ I, T.memNodes I ∧ psiMap A I = I' := by
  induction T generalizing A I' with
  | leaf b => exact hrule.elim
  | node u ch ih =>
    cases A with
    | nil => exact hrule.elim
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨⟨ha2, hae, hbound⟩, hch1, hch2⟩ := hrule
        have hcond : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1 := ⟨ha2, hae, hbound⟩
        cases I' with
        | nil =>
          exact ⟨fun _ ↦ ⟨[], CADTree.nil_memNodes _, psiMap_nil [a]⟩,
            fun _ ↦ CADTree.nil_memNodes _⟩
        | cons i' rest' =>
          have hred : (CADTree.node u ch).reduce [a] =
              .node (u - 1) fun j ↦
                if _ : j.val + 1 ≤ a - 1 then ch ⟨j.val, by omega⟩
                else ch ⟨j.val + 2, by omega⟩ := by
            simp only [CADTree.reduce, hcond, and_self, ↓reduceDIte]
          rw [hred]
          simp only [CADTree.memNodes, CADTree.subtree?]
          constructor
          · intro hmem
            split_ifs at hmem with hi' hle
            · have hi : 1 ≤ i' ∧ i' ≤ 2 * u + 1 := by omega
              refine ⟨i' :: rest', ?_, ?_⟩
              · simp only [CADTree.subtree?, hi, and_self, ↓reduceDIte]
                exact hmem
              · rw [psiMap_singleton_cons]
                simp only [show i' ≠ a by omega, show ¬ (a < i') by omega, ↓reduceIte]
            · have hi : 1 ≤ i' + 2 ∧ i' + 2 ≤ 2 * u + 1 := by omega
              refine ⟨(i' + 2) :: rest', ?_, ?_⟩
              · simp only [CADTree.subtree?, hi, and_self, ↓reduceDIte]
                have hidx : (⟨i' + 2 - 1, by omega⟩ : Fin (2 * u + 1)) =
                    ⟨i' - 1 + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                rwa [hidx]
              · rw [psiMap_singleton_cons]
                simp only [show i' + 2 ≠ a by omega, show a < i' + 2 by omega, ↓reduceIte,
                  Nat.add_sub_cancel]
            · simp at hmem
          · rintro ⟨I, hI, hpsi⟩
            cases I with
            | nil => simp [psiMap_nil] at hpsi
            | cons i r =>
              rw [psiMap_singleton_cons] at hpsi
              simp only [CADTree.subtree?] at hI
              split_ifs at hI with hi
              · split_ifs at hpsi with heq hgt
                · rcases List.cons.inj hpsi with ⟨rfl, rfl⟩
                  have hi' : 1 ≤ i - 1 ∧ i - 1 ≤ 2 * (u - 1) + 1 := by omega
                  have hle : i - 1 - 1 + 1 ≤ a - 1 := by omega
                  simp only [hi', hle, and_self, ↓reduceDIte]
                  have hidx1 : (⟨i - 1 - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨a - 2, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have hidx2 : (⟨a - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨i - 1, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hidx1, hch1, hidx2]
                  exact hI
                · rcases List.cons.inj hpsi with ⟨rfl, rfl⟩
                  have hi' : 1 ≤ i - 2 ∧ i - 2 ≤ 2 * (u - 1) + 1 := by omega
                  simp only [hi', and_self, ↓reduceDIte]
                  by_cases h1 : i = a + 1
                  · have hle : i - 2 - 1 + 1 ≤ a - 1 := by omega
                    simp only [hle, ↓reduceDIte]
                    have hidx1 : (⟨i - 2 - 1, by omega⟩ : Fin (2 * u + 1)) =
                        ⟨a - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                    have hidx3 : (⟨a, by omega⟩ : Fin (2 * u + 1)) = ⟨i - 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hidx1, hch1, hch2, hidx3]
                    exact hI
                  · have hle : ¬ (i - 2 - 1 + 1 ≤ a - 1) := by omega
                    simp only [hle, ↓reduceDIte]
                    have hidx : (⟨i - 2 - 1 + 2, by omega⟩ : Fin (2 * u + 1)) =
                        ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rwa [hidx]
                · rcases List.cons.inj hpsi with ⟨rfl, rfl⟩
                  have hi' : 1 ≤ i ∧ i ≤ 2 * (u - 1) + 1 := by omega
                  have hle : i - 1 + 1 ≤ a - 1 := by omega
                  simp only [hi', hle, and_self, ↓reduceDIte]
                  exact hI
              · simp at hI
      | cons b rest' =>
        obtain ⟨ha, hsub⟩ := hrule
        cases I' with
        | nil =>
          exact ⟨fun _ ↦ ⟨[], CADTree.nil_memNodes _, psiMap_nil _⟩,
            fun _ ↦ CADTree.nil_memNodes _⟩
        | cons i' r' =>
          have hred : (CADTree.node u ch).reduce (a :: b :: rest') =
              .node u (Function.update ch ⟨a - 1, by omega⟩
                ((ch ⟨a - 1, by omega⟩).reduce (b :: rest'))) := by
            simp only [CADTree.reduce, ha, and_self, ↓reduceDIte]
          rw [hred]
          simp only [CADTree.memNodes, CADTree.subtree?]
          constructor
          · intro hmem
            split_ifs at hmem with hi'
            · by_cases hia : i' = a
              · subst hia
                simp only [Function.update_self] at hmem
                obtain ⟨r, hr, hpsi⟩ := (ih ⟨i' - 1, by omega⟩ hsub r').1 hmem
                refine ⟨i' :: r, ?_, ?_⟩
                · simp only [CADTree.subtree?, hi', and_self, ↓reduceDIte]
                  exact hr
                · rw [psiMap_cons_cons]
                  simp only [↓reduceIte, hpsi]
              · have hne : (⟨i' - 1, by omega⟩ : Fin (2 * u + 1)) ≠ ⟨a - 1, by omega⟩ := by
                  intro h; apply hia; have := congrArg Fin.val h; dsimp only at this; omega
                rw [Function.update_of_ne hne] at hmem
                refine ⟨i' :: r', ?_, ?_⟩
                · simp only [CADTree.subtree?, hi', and_self, ↓reduceDIte]
                  exact hmem
                · rw [psiMap_cons_cons]
                  simp only [hia, ↓reduceIte]
            · simp at hmem
          · rintro ⟨I, hI, hpsi⟩
            cases I with
            | nil => simp [psiMap_nil] at hpsi
            | cons i r =>
              rw [psiMap_cons_cons] at hpsi
              simp only [CADTree.subtree?] at hI
              split_ifs at hI with hi
              · split_ifs at hpsi with hia
                · subst hia
                  rcases List.cons.inj hpsi with ⟨rfl, rfl⟩
                  simp only [hi, and_self, ↓reduceDIte, Function.update_self]
                  exact (ih ⟨i - 1, by omega⟩ hsub _).2 ⟨r, hI, rfl⟩
                · rcases List.cons.inj hpsi with ⟨rfl, rfl⟩
                  simp only [hi, and_self, ↓reduceDIte]
                  have hne : (⟨i - 1, by omega⟩ : Fin (2 * u + 1)) ≠ ⟨a - 1, by omega⟩ := by
                    intro h; apply hia; have := congrArg Fin.val h; dsimp only at this; omega
                  rw [Function.update_of_ne hne]
                  exact hI
              · simp at hI

/-- **Verification of Definition `\ref{def:CADtreeRed}` (leaf labels)**: when `IsTreeRedRule T A`,
the leaf labels of `T.reduce A` satisfy `L' = L ∘ ψ_A⁻¹`. -/
theorem CADTree.subtree?_reduce_of_psiMap {n : ℕ} {T : CADTree n} {A : List ℕ}
    (hrule : IsTreeRedRule T A) {I : List ℕ} (hI : I ∈ T.leaves) :
    (T.reduce A).subtree? (psiMap A I) = T.subtree? I := by
  induction T generalizing A I with
  | leaf b => exact hrule.elim
  | node u ch ih =>
    cases A with
    | nil => exact hrule.elim
    | cons a rest =>
      cases I with
      | nil => exact absurd hI.2 (by simp)
      | cons i r =>
        have hi_mem : 1 ≤ i ∧ i ≤ 2 * u + 1 := by
          have hm := hI.1
          simp only [CADTree.memNodes, CADTree.subtree?] at hm
          split_ifs at hm with h
          · exact h
          · simp at hm
        have hr_leaf : r ∈ (ch ⟨i - 1, by omega⟩).leaves := by
          refine ⟨?_, by simpa using hI.2⟩
          have hm := hI.1
          simp only [CADTree.memNodes, CADTree.subtree?, hi_mem, and_self, ↓reduceDIte] at hm
          exact hm
        cases rest with
        | nil =>
          obtain ⟨⟨ha2, hae, hbound⟩, hch1, hch2⟩ := hrule
          have hcond : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1 := ⟨ha2, hae, hbound⟩
          have hred : (CADTree.node u ch).reduce [a] =
              .node (u - 1) fun j ↦
                if _ : j.val + 1 ≤ a - 1 then ch ⟨j.val, by omega⟩
                else ch ⟨j.val + 2, by omega⟩ := by
            simp only [CADTree.reduce, hcond, and_self, ↓reduceDIte]
          rw [hred, psiMap_singleton_cons]
          split_ifs with heq hgt
          · have hi' : 1 ≤ i - 1 ∧ i - 1 ≤ 2 * (u - 1) + 1 := by omega
            have hle : i - 1 - 1 + 1 ≤ a - 1 := by omega
            simp only [CADTree.subtree?, hi_mem, hi', hle, and_self, ↓reduceDIte]
            have hidx1 : (⟨i - 1 - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨a - 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx2 : (⟨a - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨i - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx1, hch1, hidx2]
          · have hi' : 1 ≤ i - 2 ∧ i - 2 ≤ 2 * (u - 1) + 1 := by omega
            simp only [CADTree.subtree?, hi_mem, hi', and_self, ↓reduceDIte]
            by_cases h1 : i = a + 1
            · have hle : i - 2 - 1 + 1 ≤ a - 1 := by omega
              simp only [hle, ↓reduceDIte]
              have hidx1 : (⟨i - 2 - 1, by omega⟩ : Fin (2 * u + 1)) = ⟨a - 2, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hidx3 : (⟨a, by omega⟩ : Fin (2 * u + 1)) = ⟨i - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx1, hch1, hch2, hidx3]
            · have hle : ¬ (i - 2 - 1 + 1 ≤ a - 1) := by omega
              simp only [hle, ↓reduceDIte]
              have hidx : (⟨i - 2 - 1 + 2, by omega⟩ : Fin (2 * u + 1)) = ⟨i - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx]
          · have hi' : 1 ≤ i ∧ i ≤ 2 * (u - 1) + 1 := by omega
            have hle : i - 1 + 1 ≤ a - 1 := by omega
            simp only [CADTree.subtree?, hi_mem, hi', hle, and_self, ↓reduceDIte]
        | cons b rest' =>
          obtain ⟨ha, hsub⟩ := hrule
          have hred : (CADTree.node u ch).reduce (a :: b :: rest') =
              .node u (Function.update ch ⟨a - 1, by omega⟩
                ((ch ⟨a - 1, by omega⟩).reduce (b :: rest'))) := by
            simp only [CADTree.reduce, ha, and_self, ↓reduceDIte]
          rw [hred, psiMap_cons_cons]
          by_cases hia : i = a
          · subst hia
            simp only [↓reduceIte, CADTree.subtree?, hi_mem, and_self, ↓reduceDIte,
              Function.update_self]
            exact ih ⟨i - 1, by omega⟩ hsub hr_leaf
          · simp only [hia, ↓reduceIte, CADTree.subtree?, hi_mem, and_self, ↓reduceDIte]
            have hne : (⟨i - 1, by omega⟩ : Fin (2 * u + 1)) ≠ ⟨a - 1, by omega⟩ := by
              intro h; apply hia; have := congrArg Fin.val h; dsimp only at this; omega
            rw [Function.update_of_ne hne]

/-- `IsTreeRedRule` on a single-element index `[a]`. -/
theorem isTreeRedRule_singleton_iff {n u : ℕ} {ch : Fin (2 * u + 1) → CADTree n} {a : ℕ} :
    IsTreeRedRule (CADTree.node u ch) [a] ↔
      ∃ ha : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1,
        ch ⟨a - 2, by omega⟩ = ch ⟨a - 1, by omega⟩ ∧
        ch ⟨a - 1, by omega⟩ = ch ⟨a, by omega⟩ := by
  rfl

/-- `IsTreeRedRule` on a multi-element index `i :: b :: rest`. -/
theorem isTreeRedRule_cons_cons_iff {n u : ℕ} {ch : Fin (2 * u + 1) → CADTree n}
    {i b : ℕ} {rest : List ℕ} :
    IsTreeRedRule (CADTree.node u ch) (i :: b :: rest) ↔
      ∃ hi : 1 ≤ i ∧ i ≤ 2 * u + 1,
        IsTreeRedRule (ch ⟨i - 1, by omega⟩) (b :: rest) := by
  rfl

/-- The empty index is never a tree reduction rule. -/
theorem not_isTreeRedRule_nil {n : ℕ} (T : CADTree n) : ¬ IsTreeRedRule T [] := by
  cases T <;> exact id

/-- A leaf tree admits no tree reduction rules. -/
theorem not_isTreeRedRule_leaf (b : Bool) (A : List ℕ) : ¬ IsTreeRedRule (.leaf b) A :=
  id

/-- `CADTree.reduce` on a valid single-element index `[a]`. -/
theorem CADTree.reduce_singleton {n u : ℕ} (ch : Fin (2 * u + 1) → CADTree n) {a : ℕ}
    (ha : 2 ≤ a ∧ a % 2 = 0 ∧ a ≤ 2 * u + 1) :
    (CADTree.node u ch).reduce [a] =
      .node (u - 1) fun j ↦
        if _ : j.val + 1 ≤ a - 1 then ch ⟨j.val, by omega⟩
        else ch ⟨j.val + 2, by omega⟩ := by
  simp only [CADTree.reduce, ha, and_self, ↓reduceDIte]

/-- `CADTree.reduce` on a valid multi-element index `i :: a :: rest`. -/
theorem CADTree.reduce_cons_cons {n u : ℕ} (ch : Fin (2 * u + 1) → CADTree n)
    {i a : ℕ} {rest : List ℕ} (hi : 1 ≤ i ∧ i ≤ 2 * u + 1) :
    (CADTree.node u ch).reduce (i :: a :: rest) =
      .node u (Function.update ch ⟨i - 1, by omega⟩
        ((ch ⟨i - 1, by omega⟩).reduce (a :: rest))) := by
  simp only [CADTree.reduce, hi, and_self, ↓reduceDIte]

/-! ### Level projections, canonical indexing, and `Tree(𝒞, S)` (Definition `\ref{def:treeCAD}`) -/

/-- The level-`k` projection `𝒞_k` of a CAD `𝒞` of `ℝⁿ` (for `k ≤ n`). -/
def CAD.level : {n : ℕ} → CAD n → (k : ℕ) → (hk : k ≤ n) → CAD k
  | 0, 𝒞, 0, _ => 𝒞
  | n + 1, 𝒞, k, hk =>
      if h : k = n + 1 then h ▸ 𝒞
      else 𝒞.project.level k (by omega)

/-- `𝒞.level n le_rfl = 𝒞`. -/
@[simp]
theorem CAD.level_self {n : ℕ} (𝒞 : CAD n) : 𝒞.level n le_rfl = 𝒞 := by
  cases n with
  | zero => rfl
  | succ n => simp [CAD.level]

/-- `𝒞.level k` for `k ≤ n` equals `𝒞.project.level k`. -/
theorem CAD.level_project {n : ℕ} (𝒞 : CAD (n + 1)) (k : ℕ) (hk : k ≤ n) :
    𝒞.level k (by omega) = 𝒞.project.level k hk := by
  have hne : k ≠ n + 1 := by omega
  simp [CAD.level, hne]

/-- Projecting `𝒞.level (k + 1)` yields `𝒞.level k`. -/
theorem CAD.project_level_succ {n : ℕ} (𝒞 : CAD n) (k : ℕ) (hk : k + 1 ≤ n) :
    (𝒞.level (k + 1) hk).project = 𝒞.level k (by omega) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k = n
    · subst hkn
      simp [CAD.level_self, CAD.level_project]
    · rw [CAD.level_project 𝒞 (k + 1) (by omega), CAD.level_project 𝒞 k (by omega)]
      exact ih 𝒞.project (by omega)

/-- Level projection is transitive: `(𝒞.level k hk).level p hp = 𝒞.level p (hp.trans hk)`. -/
theorem CAD.level_level {n : ℕ} (𝒞 : CAD n) {k p : ℕ} (hk : k ≤ n) (hp : p ≤ k) :
    (𝒞.level k hk).level p hp = 𝒞.level p (hp.trans hk) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : p = 0 := by omega
    rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; simp [CAD.level_self]
    · rw [CAD.level_project 𝒞 k (by omega), CAD.level_project 𝒞 p (by omega)]
      exact ih 𝒞.project (by omega)

/-- `𝒞.level 0` is the unique single-cell CAD of `ℝ⁰`. -/
theorem CAD.level_zero_cells {n : ℕ} (𝒞 : CAD n) :
    (𝒞.level 0 (Nat.zero_le n)).cells = {univ} :=
  isCAD_zero_iff.1 (𝒞.level 0 (Nat.zero_le n)).isCAD

/-- Level projection is monotone with respect to the refinement order. -/
theorem CAD.level_mono {n : ℕ} {𝒞 𝒞' : CAD n} (h : 𝒞 ≤ 𝒞') (k : ℕ) (hk : k ≤ n) :
    𝒞.level k hk ≤ 𝒞'.level k hk := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa [CAD.level] using h
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn
      simpa [CAD.level_self] using h
    · rw [CAD.level_project 𝒞 k (by omega), CAD.level_project 𝒞' k (by omega)]
      exact ih (CAD.project_mono h) (by omega)

/-- Coordinate projection `ℝⁿ → ℝᵏ` keeping the first `k` coordinates (`k ≤ n`). -/
def projFirst {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun i ↦ x ⟨i.val, by omega⟩

/-- Pointwise evaluation of `projFirst`. -/
theorem projFirst_apply {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) (i : Fin k) :
    projFirst k hk x i = x ⟨i.val, by omega⟩ := by
  rfl

/-- `projFirst n le_rfl` is the identity. -/
@[simp]
theorem projFirst_self {n : ℕ} (x : Fin n → ℝ) : projFirst n le_rfl x = x := by
  funext i; rfl

/-- `projFirst k` factors through `Fin.init`. -/
theorem projFirst_init {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin (n + 1) → ℝ) :
    projFirst k hk (Fin.init x) = projFirst k (by omega) x := by
  funext i; rfl

/-- Applying `Fin.init` to `projFirst (k + 1)` yields `projFirst k`. -/
theorem init_projFirst_succ {n k : ℕ} (hk : k + 1 ≤ n) (x : Fin n → ℝ) :
    Fin.init (projFirst (k + 1) hk x) = projFirst k (by omega) x := by
  funext i; rfl

/-- `projFirst` projects any cell of `𝒞` onto a cell of `𝒞.level k`. -/
theorem CAD.image_projFirst_mem_level {n : ℕ} (𝒞 : CAD n) (k : ℕ) (hk : k ≤ n)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞.cells) :
    projFirst k hk '' E ∈ (𝒞.level k hk).cells := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa [CAD.level, projFirst_self] using hE
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn
      simpa [CAD.level_self, projFirst_self] using hE
    · rw [CAD.level_project 𝒞 k (by omega)]
      have hinit : Fin.init '' E ∈ 𝒞.project.cells := by
        rw [CAD.project_cells]; exact mem_image_of_mem _ hE
      have hproj : projFirst k (by omega) '' E = projFirst k (by omega) '' (Fin.init '' E) := by
        rw [image_image]; congr 1
      rw [hproj]
      exact ih 𝒞.project (by omega) hinit

/-- The subtree of `Tree(𝒞, S)` rooted at a level-`k` cell `C ∈ (𝒞.toCAD.level k _).cells`,
of remaining depth `d` where `k + d = n`. -/
noncomputable def AdaptedCAD.subtreeFrom {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    {k d : ℕ} → (h : k + d = n) → Set (Fin k → ℝ) → CADTree d
  | _, 0, h, C =>
      have := Classical.dec (h ▸ C ⊆ S)
      CADTree.leaf (decide (h ▸ C ⊆ S))
  | k, d + 1, h, C =>
      let 𝒞₁ : CAD (k + 1) := 𝒞.toCAD.level (k + 1) (by omega)
      CADTree.node (𝒞₁.stackCount C) fun j ↦
        𝒞.subtreeFrom (k := k + 1) (d := d) (by omega) (𝒞₁.stackCell C j)

/-- **Definition `\ref{def:treeCAD}`** (`main.tex:539`): the CAD tree `Tree(𝒞, S)` associated with
an adapted CAD `𝒞 ∈ CAD(S)`. -/
noncomputable def AdaptedCAD.tree {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) : CADTree n :=
  𝒞.subtreeFrom (k := 0) (d := n) (Nat.zero_add n) univ

/-- Base case (`d = 0`) of `AdaptedCAD.subtreeFrom`. -/
theorem AdaptedCAD.subtreeFrom_zero {n k : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S)
    (h : k + 0 = n) (C : Set (Fin k → ℝ)) :
    𝒞.subtreeFrom h C =
      CADTree.leaf (@decide (h ▸ C ⊆ S) (Classical.propDecidable _)) := by
  rfl

/-- Step case (`d + 1`) of `AdaptedCAD.subtreeFrom`. -/
theorem AdaptedCAD.subtreeFrom_succ {n k d : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S)
    (h : k + (d + 1) = n) (C : Set (Fin k → ℝ)) :
    𝒞.subtreeFrom h C =
      CADTree.node ((𝒞.toCAD.level (k + 1) (by omega)).stackCount C) fun j ↦
        𝒞.subtreeFrom (k := k + 1) (d := d) (by omega)
          ((𝒞.toCAD.level (k + 1) (by omega)).stackCell C j) := by
  rfl

/-- `AdaptedCAD.tree` equals `subtreeFrom` starting at `univ ⊆ ℝ⁰`. -/
theorem AdaptedCAD.tree_eq_subtreeFrom {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) :
    𝒞.tree = 𝒞.subtreeFrom (k := 0) (d := n) (Nat.zero_add n) univ := by
  rfl

/-- Navigating from a level-`k` cell `C` down a 1-based suffix tuple `rest` to a top-level cell
of `𝒞 : CAD n`. -/
noncomputable def CAD.cellFrom {n : ℕ} (𝒞 : CAD n) :
    {k d : ℕ} → (h : k + d = n) → Set (Fin k → ℝ) → List ℕ → Option (Set (Fin n → ℝ))
  | _, 0, h, C, [] => some (h ▸ C)
  | _, 0, _, _, _ :: _ => none
  | _, _ + 1, _, _, [] => none
  | k, d + 1, h, C, i :: rest =>
      let 𝒞₁ : CAD (k + 1) := 𝒞.level (k + 1) (by omega)
      if hi : 1 ≤ i ∧ i ≤ 2 * 𝒞₁.stackCount C + 1 then
        𝒞.cellFrom (k := k + 1) (d := d) (by omega)
          (𝒞₁.stackCell C ⟨i - 1, by omega⟩) rest
      else
        none

/-- The cell `C_I` of `𝒞 : CAD n` indexed by a 1-based `n`-tuple `I`. -/
noncomputable def CAD.cellAt {n : ℕ} (𝒞 : CAD n) (I : List ℕ) : Option (Set (Fin n → ℝ)) :=
  𝒞.cellFrom (k := 0) (d := n) (Nat.zero_add n) univ I

/-- `CAD.cellFrom` at `d = 0` on `[]`. -/
theorem CAD.cellFrom_zero_nil {n k : ℕ} (𝒞 : CAD n) (h : k + 0 = n) (C : Set (Fin k → ℝ)) :
    𝒞.cellFrom h C [] = some (h ▸ C) := by
  rfl

/-- `CAD.cellFrom` at `d = 0` on a nonempty list returns `none`. -/
theorem CAD.cellFrom_zero_cons {n k : ℕ} (𝒞 : CAD n) (h : k + 0 = n) (C : Set (Fin k → ℝ))
    (i : ℕ) (rest : List ℕ) : 𝒞.cellFrom h C (i :: rest) = none := by
  rfl

/-- `CAD.cellFrom` at `d + 1` on `[]` returns `none`. -/
theorem CAD.cellFrom_succ_nil {n k d : ℕ} (𝒞 : CAD n) (h : k + (d + 1) = n)
    (C : Set (Fin k → ℝ)) : 𝒞.cellFrom h C [] = none := by
  rfl

/-- `CAD.cellFrom` at `d + 1` on `i :: rest`. -/
theorem CAD.cellFrom_succ_cons {n k d : ℕ} (𝒞 : CAD n) (h : k + (d + 1) = n)
    (C : Set (Fin k → ℝ)) (i : ℕ) (rest : List ℕ) :
    𝒞.cellFrom h C (i :: rest) =
      if hi : 1 ≤ i ∧ i ≤ 2 * (𝒞.level (k + 1) (by omega)).stackCount C + 1 then
        𝒞.cellFrom (k := k + 1) (d := d) (by omega)
          ((𝒞.level (k + 1) (by omega)).stackCell C ⟨i - 1, by omega⟩) rest
      else
        none := by
  rfl

/-- `CAD.cellAt` equals `CAD.cellFrom` starting at `univ ⊆ ℝ⁰`. -/
theorem CAD.cellAt_eq_cellFrom {n : ℕ} (𝒞 : CAD n) (I : List ℕ) :
    𝒞.cellAt I = 𝒞.cellFrom (k := 0) (d := n) (Nat.zero_add n) univ I := by
  rfl

/-- Navigating from a level-`k` cell `C` along a suffix `rest` of length `d` lands in `some E` iff
`rest` is a leaf of `subtreeFrom C`, and the leaf label is `decide (E ⊆ S)`. -/
theorem AdaptedCAD.subtree?_subtreeFrom_iff {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S)
    {k d : ℕ} (h : k + d = n) (C : Set (Fin k → ℝ)) (rest : List ℕ) :
    (rest ∈ (𝒞.subtreeFrom h C).leaves ↔ (𝒞.toCAD.cellFrom h C rest).isSome) ∧
    (∀ E, 𝒞.toCAD.cellFrom h C rest = some E →
      (𝒞.subtreeFrom h C).subtree? rest =
        some ⟨0, .leaf (@decide (E ⊆ S) (Classical.propDecidable _))⟩) := by
  induction d generalizing k C rest with
  | zero =>
    obtain rfl : k = n := by omega
    cases rest with
    | nil =>
      refine ⟨?_, fun E hE ↦ ?_⟩
      · simp [AdaptedCAD.subtreeFrom, CAD.cellFrom, CADTree.leaves, CADTree.memNodes,
          CADTree.subtree?]
      · simp only [CAD.cellFrom, Option.some.injEq] at hE
        subst hE
        simp only [AdaptedCAD.subtreeFrom, CADTree.subtree?]
    | cons _ _ =>
      exact ⟨by simp [AdaptedCAD.subtreeFrom, CAD.cellFrom, CADTree.leaves],
        fun _ hE ↦ by simp [CAD.cellFrom] at hE⟩
  | succ d ih =>
    cases rest with
    | nil =>
      exact ⟨by simp [CAD.cellFrom, CADTree.leaves],
        fun _ hE ↦ by simp [CAD.cellFrom] at hE⟩
    | cons i r =>
      constructor
      · simp only [AdaptedCAD.subtreeFrom, CAD.cellFrom, CADTree.leaves, CADTree.memNodes,
          CADTree.subtree?, mem_ofPred_eq, List.length_cons, Nat.add_right_cancel_iff]
        split_ifs with hi
        · exact (ih (by omega) ((𝒞.toCAD.level (k + 1) (by omega)).stackCell C
            ⟨i - 1, by omega⟩) r).1
        · simp
      · intro E hE
        simp only [CAD.cellFrom] at hE
        split_ifs at hE with hi
        simp only [AdaptedCAD.subtreeFrom, CADTree.subtree?, hi, and_self, ↓reduceDIte]
        exact (ih (by omega) ((𝒞.toCAD.level (k + 1) (by omega)).stackCell C
          ⟨i - 1, by omega⟩) r).2 E hE

/-- `I ∈ 𝒞.tree.leaves ↔ (𝒞.toCAD.cellAt I).isSome`. -/
theorem AdaptedCAD.mem_tree_leaves_iff {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S)
    (I : List ℕ) : I ∈ 𝒞.tree.leaves ↔ (𝒞.toCAD.cellAt I).isSome :=
  (𝒞.subtree?_subtreeFrom_iff (Nat.zero_add n) univ I).1

/-- Every cell returned by `CAD.cellFrom` over `C ∈ (𝒞.level k _).cells` belongs to `𝒞.cells` and
projects onto `C` under `projFirst k`. -/
theorem CAD.cellFrom_spec {n : ℕ} (𝒞 : CAD n) {k d : ℕ} (h : k + d = n)
    {C : Set (Fin k → ℝ)} (hC : C ∈ (𝒞.level k (by omega)).cells)
    {rest : List ℕ} {E : Set (Fin n → ℝ)} (hE : 𝒞.cellFrom h C rest = some E) :
    E ∈ 𝒞.cells ∧ projFirst k (by omega) '' E = C := by
  induction d generalizing k C rest with
  | zero =>
    obtain rfl : k = n := by omega
    cases rest with
    | nil =>
      simp only [CAD.cellFrom, Option.some.injEq] at hE
      subst hE
      refine ⟨by simpa [CAD.level_self] using hC, ?_⟩
      simp [projFirst_self]
    | cons _ _ => simp [CAD.cellFrom] at hE
  | succ d ih =>
    cases rest with
    | nil => simp [CAD.cellFrom] at hE
    | cons i r =>
      simp only [CAD.cellFrom] at hE
      split_ifs at hE with hi
      have hC₁ : C ∈ (𝒞.level (k + 1) (by omega)).project.cells := by
        rwa [CAD.project_level_succ 𝒞 k (by omega)]
      have hcell_mem : (𝒞.level (k + 1) (by omega)).stackCell C ⟨i - 1, by omega⟩ ∈
          (𝒞.level (k + 1) (by omega)).cells :=
        (𝒞.level (k + 1) (by omega)).stackCell_mem hC₁ ⟨i - 1, by omega⟩
      obtain ⟨hE𝒞, hproj₁⟩ := ih (by omega) hcell_mem hE
      refine ⟨hE𝒞, ?_⟩
      have hcomp : projFirst k (by omega) '' E =
          Fin.init '' (projFirst (k + 1) (by omega) '' E) := by
        rw [image_image]
        congr 1
      rw [hcomp, hproj₁]
      exact (𝒞.level (k + 1) (by omega)).image_init_stackCell hC₁ ⟨i - 1, by omega⟩

/-- Every cell of `𝒞` projecting onto `C ∈ (𝒞.level k _).cells` is reached by a unique suffix
`rest` via `CAD.cellFrom`. -/
theorem CAD.existsUnique_cellFrom {n : ℕ} (𝒞 : CAD n) {k d : ℕ} (h : k + d = n)
    {C : Set (Fin k → ℝ)} (hC : C ∈ (𝒞.level k (by omega)).cells)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞.cells) (hproj : projFirst k (by omega) '' E = C) :
    ∃! rest : List ℕ, 𝒞.cellFrom h C rest = some E := by
  induction d generalizing k C with
  | zero =>
    obtain rfl : k = n := by omega
    have hEC : E = C := by simpa [projFirst_self] using hproj
    refine ⟨[], by simp [CAD.cellFrom, hEC], fun rest hrest ↦ ?_⟩
    cases rest with
    | nil => rfl
    | cons _ _ => simp [CAD.cellFrom] at hrest
  | succ d ih =>
    have hC₁ : C ∈ (𝒞.level (k + 1) (by omega)).project.cells := by
      rwa [CAD.project_level_succ 𝒞 k (by omega)]
    let E₁ : Set (Fin (k + 1) → ℝ) := projFirst (k + 1) (by omega) '' E
    have hE₁_mem : E₁ ∈ (𝒞.level (k + 1) (by omega)).cells :=
      𝒞.image_projFirst_mem_level (k + 1) (by omega) hE
    have hE₁_init : Fin.init '' E₁ = C := by
      rw [image_image]
      exact hproj
    have hE₁_stack : E₁ ∈ snocStackCells C ((𝒞.level (k + 1) (by omega)).stackFun C) := by
      rw [← (𝒞.level (k + 1) (by omega)).cells_over_eq_snocStackCells hC₁]
      exact ⟨hE₁_mem, hE₁_init⟩
    rw [← range_snocStackCell] at hE₁_stack
    obtain ⟨j₀, hj₀⟩ := hE₁_stack
    have hcell_eq : (𝒞.level (k + 1) (by omega)).stackCell C j₀ = E₁ := by
      rw [CAD.stackCell_eq_snocStackCell]
      exact hj₀
    have hsub_mem : (𝒞.level (k + 1) (by omega)).stackCell C j₀ ∈
        (𝒞.level (k + 1) (by omega)).cells :=
      (𝒞.level (k + 1) (by omega)).stackCell_mem hC₁ j₀
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := ih (by omega) hsub_mem hcell_eq.symm
    refine ⟨(j₀.val + 1) :: r₀, ?_, fun rest hrest ↦ ?_⟩
    · have hjbound : 1 ≤ j₀.val + 1 ∧
          j₀.val + 1 ≤ 2 * (𝒞.level (k + 1) (by omega)).stackCount C + 1 := by omega
      simp only [CAD.cellFrom, hjbound, and_self, ↓reduceDIte]
      have hidx : (⟨j₀.val + 1 - 1, by omega⟩ :
          Fin (2 * (𝒞.level (k + 1) (by omega)).stackCount C + 1)) = j₀ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      exact hr₀
    · cases rest with
      | nil => simp [CAD.cellFrom] at hrest
      | cons i r =>
        simp only [CAD.cellFrom] at hrest
        split_ifs at hrest with hi
        have hcell_i : (𝒞.level (k + 1) (by omega)).stackCell C ⟨i - 1, by omega⟩ ∈
            (𝒞.level (k + 1) (by omega)).cells :=
          (𝒞.level (k + 1) (by omega)).stackCell_mem hC₁ ⟨i - 1, by omega⟩
        obtain ⟨-, hproj_i⟩ := 𝒞.cellFrom_spec (k := k + 1) (d := d) (by omega) hcell_i hrest
        have hstack_eq :
            snocStackCell C ((𝒞.level (k + 1) (by omega)).stackFun C) ⟨i - 1, by omega⟩ =
              snocStackCell C ((𝒞.level (k + 1) (by omega)).stackFun C) j₀ := by
          rw [← CAD.stackCell_eq_snocStackCell, ← CAD.stackCell_eq_snocStackCell]
          exact hproj_i.symm.trans hcell_eq.symm
        have hj_eq : (⟨i - 1, by omega⟩ :
            Fin (2 * (𝒞.level (k + 1) (by omega)).stackCount C + 1)) = j₀ :=
          snocStackCell_injective ((𝒞.level (k + 1) (by omega)).project.isCAD.nonempty_of_mem hC₁)
            ((𝒞.level (k + 1) (by omega)).isSnocSemialgebraicStack_stackFun hC₁).strictMono
            hstack_eq
        have hi_eq : i = j₀.val + 1 := by
          have := congrArg Fin.val hj_eq
          dsimp only at this
          omega
        subst hi_eq
        have hidx : (⟨j₀.val + 1 - 1, by omega⟩ :
            Fin (2 * (𝒞.level (k + 1) (by omega)).stackCount C + 1)) = j₀ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hrest
        rw [hr₀_uniq r hrest]

/-- Every cell `E ∈ 𝒞.cells` has a unique 1-based index `I` with `𝒞.cellAt I = some E`. -/
theorem CAD.existsUnique_cellAt {n : ℕ} (𝒞 : CAD n) {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞.cells) :
    ∃! I : List ℕ, 𝒞.cellAt I = some E := by
  have huniv : (univ : Set (Fin 0 → ℝ)) ∈ (𝒞.level 0 (Nat.zero_le n)).cells := by
    rw [CAD.level_zero_cells]; exact mem_singleton _
  have hproj : projFirst 0 (Nat.zero_le n) '' E = univ := by
    obtain ⟨x, hx⟩ := 𝒞.isCAD.nonempty_of_mem hE
    exact eq_univ_of_forall fun y ↦ ⟨x, hx, by funext i; exact Fin.elim0 i⟩
  exact 𝒞.existsUnique_cellFrom (Nat.zero_add n) huniv hE hproj

/-- If `𝒞.cellAt I = some E`, then `E ∈ 𝒞.cells`. -/
theorem CAD.cellAt_mem {n : ℕ} (𝒞 : CAD n) {I : List ℕ} {E : Set (Fin n → ℝ)}
    (h : 𝒞.cellAt I = some E) : E ∈ 𝒞.cells := by
  have huniv : (univ : Set (Fin 0 → ℝ)) ∈ (𝒞.level 0 (Nat.zero_le n)).cells := by
    rw [CAD.level_zero_cells]; exact mem_singleton _
  exact (𝒞.cellFrom_spec (Nat.zero_add n) huniv h).1

/-- `CAD.cellAt` is injective on indices returning `some`. -/
theorem CAD.cellAt_inj {n : ℕ} (𝒞 : CAD n) {I₁ I₂ : List ℕ} {E : Set (Fin n → ℝ)}
    (h₁ : 𝒞.cellAt I₁ = some E) (h₂ : 𝒞.cellAt I₂ = some E) : I₁ = I₂ := by
  obtain ⟨_, -, huniq⟩ := 𝒞.existsUnique_cellAt (𝒞.cellAt_mem h₁)
  exact (huniq I₁ h₁).trans (huniq I₂ h₂).symm

/-! ### CAD reductions `Φ_A` and termination (Definition `\ref{def:CADRed}`) -/

/-- The partition obtained from `𝒞` by merging cells according to `ψ_A`
(Definition `\ref{def:CADRed}`, `main.tex:597`). -/
def mergedCellsOfRule {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) (A : List ℕ) :
    Set (Set (Fin n → ℝ)) :=
  {E' | ∃ I' ∈ (𝒞.tree.reduce A).leaves,
    E' = ⋃₀ {E | ∃ I ∈ 𝒞.tree.leaves, psiMap A I = I' ∧ 𝒞.toCAD.cellAt I = some E}}

/-- Membership in `mergedCellsOfRule 𝒞 A`. -/
theorem mem_mergedCellsOfRule {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 : AdaptedCAD S} {A : List ℕ}
    {E' : Set (Fin n → ℝ)} :
    E' ∈ mergedCellsOfRule 𝒞 A ↔
      ∃ I' ∈ (𝒞.tree.reduce A).leaves,
        E' = ⋃₀ {E | ∃ I ∈ 𝒞.tree.leaves, psiMap A I = I' ∧ 𝒞.toCAD.cellAt I = some E} := by
  rfl

/-- **Definition `\ref{def:CADRed}`** (`main.tex:594`): a CAD tree reduction rule `Ψ_A` on
`Tree(𝒞, S)` lifts to a `CAD(S)` reduction rule `Φ_A` from `𝒞` to `𝒞'` when the merged cell family
equals `𝒞'.toCAD.cells`. -/
def CADRedRule {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) (A : List ℕ)
    (𝒞' : AdaptedCAD S) : Prop :=
  IsTreeRedRule 𝒞.tree A ∧ 𝒞'.toCAD.cells = mergedCellsOfRule 𝒞 A

/-- Characterization of `CADRedRule 𝒞 A 𝒞'`. -/
theorem cadRedRule_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} {A : List ℕ} :
    CADRedRule 𝒞 A 𝒞' ↔
      IsTreeRedRule 𝒞.tree A ∧ 𝒞'.toCAD.cells = mergedCellsOfRule 𝒞 A := by
  rfl

/-- The single-step reduction relation `𝒞 → 𝒞'` on `CAD(S)` (Definition `\ref{def:CADRed}`). -/
def CADRed {n : ℕ} (S : Set (Fin n → ℝ)) (𝒞 𝒞' : AdaptedCAD S) : Prop :=
  ∃ A : List ℕ, CADRedRule 𝒞 A 𝒞'

/-- Characterization of `CADRed S 𝒞 𝒞'`. -/
theorem cadRed_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} :
    CADRed S 𝒞 𝒞' ↔ ∃ A : List ℕ, CADRedRule 𝒞 A 𝒞' := by
  rfl

/-- Every CAD reduction rule produces a strictly coarser CAD (`𝒞' < 𝒞`). -/
theorem CADRedRule.lt {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} {A : List ℕ}
    (h : CADRedRule 𝒞 A 𝒞') : 𝒞' < 𝒞 := by
  obtain ⟨hrule, hcells⟩ := h
  have hle : 𝒞'.toCAD ≤ 𝒞.toCAD := by
    rw [CAD.le_iff_exists_sUnion, hcells]
    rintro E' ⟨I', -, rfl⟩
    refine ⟨{E | ∃ I ∈ 𝒞.tree.leaves, psiMap A I = I' ∧ 𝒞.toCAD.cellAt I = some E}, ?_, rfl⟩
    rintro E ⟨I, -, -, hIE⟩
    exact 𝒞.toCAD.cellAt_mem hIE
  refine lt_of_le_of_ne hle ?_
  intro hEq
  obtain ⟨k', hAlen, ha2, hae, hAmem, hsub1, -⟩ := isTreeRedRule_iff_eq_subtree.1 hrule
  set a := A[k']'(by omega)
  rcases Option.isSome_iff_exists.1 hAmem with ⟨⟨d, sub⟩, hAsub⟩
  have hd : A.length + d = n := CADTree.subtree?_depth hAsub
  let R : List ℕ := List.replicate d 1
  have hR_leaf : R ∈ sub.leaves := CADTree.replicate_one_mem_leaves sub
  let I₁ : List ℕ := A.set k' (a - 1) ++ R
  let I₂ : List ℕ := A ++ R
  have hI₁_leaf : I₁ ∈ 𝒞.tree.leaves := by
    refine ⟨?_, by simp [I₁, R, hAlen]; omega⟩
    rw [CADTree.memNodes, CADTree.subtree?_append (hsub1.trans hAsub)]
    exact hR_leaf.1
  have hI₂_leaf : I₂ ∈ 𝒞.tree.leaves := by
    refine ⟨?_, by simp [I₂, R, hAlen]; omega⟩
    rw [CADTree.memNodes, CADTree.subtree?_append hAsub]
    exact hR_leaf.1
  have hpsi_eq : psiMap A I₁ = I₁ ∧ psiMap A I₂ = I₁ := by
    have hlen1 : k' < I₁.length := by
      simp only [I₁, List.length_append, List.length_set, hAlen]; omega
    have hlen2 : k' < I₂.length := by
      simp only [I₂, List.length_append, hAlen]; omega
    have htake1 : prefixMap k' I₁ = prefixMap k' A := by
      have hklen : k' ≤ (A.set k' (a - 1)).length := by simp [hAlen]
      simp only [prefixMap, I₁, List.take_append_of_le_length hklen]
      exact List.take_set_of_le le_rfl
    have htake2 : prefixMap k' I₂ = prefixMap k' A := by
      simp only [prefixMap, I₂, List.take_append_of_le_length (by omega : k' ≤ A.length)]
    have hget1 : I₁[k'] = a - 1 := by
      simp [I₁, List.getElem_append_left (by simp [hAlen] : k' < (A.set k' (a - 1)).length),
        List.getElem_set_self]
    have hget2 : I₂[k'] = a := by
      simp [I₂, List.getElem_append_left (by omega : k' < A.length), a]
    constructor
    · rw [psiMap_eq_piecewise hAlen]
      simp only [hlen1, ↓reduceDIte, htake1, ↓reduceIte, hget1, a,
        show a - 1 ≠ a by omega, show ¬ (a < a - 1) by omega]
    · rw [psiMap_eq_piecewise hAlen]
      simp only [hlen2, ↓reduceDIte, htake2, ↓reduceIte, hget2, a]
      simp [I₂, I₁, hAlen, a]
  have hI₁_ne_I₂ : I₁ ≠ I₂ := by
    intro h
    have hget := congrArg (fun l : List ℕ ↦ l[k']?) h
    have hk1 : k' < I₁.length := by
      simp only [I₁, List.length_append, List.length_set, hAlen]; omega
    have hk2 : k' < I₂.length := by
      simp only [I₂, List.length_append, hAlen]; omega
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hget
    simp only [Option.some.injEq, I₁, I₂,
      List.getElem_append_left (by simp [hAlen] : k' < (A.set k' (a - 1)).length),
      List.getElem_append_left (by omega : k' < A.length), List.getElem_set_self] at hget
    change a - 1 = a at hget
    omega
  have hI₁_red : I₁ ∈ (𝒞.tree.reduce A).leaves :=
    ⟨(CADTree.memNodes_reduce_iff hrule I₁).2 ⟨I₁, hI₁_leaf.1, hpsi_eq.1⟩, hI₁_leaf.2⟩
  obtain ⟨E₁, hE₁⟩ := Option.isSome_iff_exists.1 ((𝒞.mem_tree_leaves_iff I₁).1 hI₁_leaf)
  obtain ⟨E₂, hE₂⟩ := Option.isSome_iff_exists.1 ((𝒞.mem_tree_leaves_iff I₂).1 hI₂_leaf)
  let E' : Set (Fin n → ℝ) :=
    ⋃₀ {E | ∃ I ∈ 𝒞.tree.leaves, psiMap A I = I₁ ∧ 𝒞.toCAD.cellAt I = some E}
  have hE'_mem : E' ∈ 𝒞.toCAD.cells := by
    have hm : E' ∈ 𝒞'.toCAD.cells := hcells ▸ ⟨I₁, hI₁_red, rfl⟩
    rwa [hEq] at hm
  have hE₁_sub : E₁ ⊆ E' := subset_sUnion_of_mem ⟨I₁, hI₁_leaf, hpsi_eq.1, hE₁⟩
  have hE₂_sub : E₂ ⊆ E' := subset_sUnion_of_mem ⟨I₂, hI₂_leaf, hpsi_eq.2, hE₂⟩
  have hE₁_mem : E₁ ∈ 𝒞.toCAD.cells := 𝒞.toCAD.cellAt_mem hE₁
  have hE₂_mem : E₂ ∈ 𝒞.toCAD.cells := 𝒞.toCAD.cellAt_mem hE₂
  obtain ⟨x₁, hx₁⟩ := 𝒞.toCAD.isCAD.nonempty_of_mem hE₁_mem
  obtain ⟨x₂, hx₂⟩ := 𝒞.toCAD.isCAD.nonempty_of_mem hE₂_mem
  have h1 : E₁ = E' := 𝒞.toCAD.isCAD.isPartition.pairwiseDisjoint.elim hE₁_mem hE'_mem
    (not_disjoint_iff.2 ⟨x₁, hx₁, hE₁_sub hx₁⟩)
  have h2 : E₂ = E' := 𝒞.toCAD.isCAD.isPartition.pairwiseDisjoint.elim hE₂_mem hE'_mem
    (not_disjoint_iff.2 ⟨x₂, hx₂, hE₂_sub hx₂⟩)
  exact hI₁_ne_I₂ (𝒞.toCAD.cellAt_inj hE₁ ((h1.trans h2.symm) ▸ hE₂))

/-- Every single CAD reduction strictly decreases the CAD in the refinement order. -/
theorem CADRed.lt {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S}
    (h : CADRed S 𝒞 𝒞') : 𝒞' < 𝒞 := by
  obtain ⟨_, hrule⟩ := h
  exact hrule.lt

/-- The reduction relation `CADRed S` is terminating (strongly normalizing): there is no infinite
sequence of CAD reductions (`main.tex:710`). -/
theorem cadRed_terminating {n : ℕ} (S : Set (Fin n → ℝ)) :
    Relation.Terminating (CADRed S) := by
  have hsub : Subrelation (Function.swap (CADRed S))
      (InvImage (· < ·) fun 𝒞 : AdaptedCAD S ↦ 𝒞.toCAD.cells.ncard) :=
    fun h ↦ CAD.ncard_lt_of_lt h.lt
  exact Subrelation.wf hsub (InvImage.wf _ wellFounded_lt)

end Papers.arxiv_2411_13218
