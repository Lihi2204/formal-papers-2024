module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Muravev, "Optimization of the
   Context-Free Language Reachability Matrix-Based Algorithm", arXiv:2401.11029,
   https://arxiv.org/abs/2401.11029. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11029.Defs
public import Mathlib.Data.Fintype.Basic

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Matrix-Based CFL-Reachability Algorithm (Algorithm 1, `arXiv:2401.11029`)

This module formalizes Algorithm 1 (`main.tex:91-109`) of Ilia Muravev,
*Optimization of the Context-Free Language Reachability Matrix-Based Algorithm*
(`arXiv:2401.11029`).

## Main definitions

* `Papers.arxiv_2401_11029.initMatrixLit`: literal Algorithm 1 initialization (`main.tex:99-102`),
  inserting `{A | (A → x) ∈ P}` for each edge `(i, x, j) ∈ E` without diagonal `ε`-initialization.
* `Papers.arxiv_2401_11029.initMatrix`: repaired initialization including diagonal `ε`-rules
  `{A | (A → ε) ∈ P}` at entries `(i, i)` alongside terminal edge rules.
* `Papers.arxiv_2401_11029.closureStep`, `closureIter`, `closureLimit`: the iterative fixed-point
  closure `M ← M ∪ (M ·_{R_{Gr}} M)` (`main.tex:104-107`).

## Main results

* `Papers.arxiv_2401_11029.literal_algorithm1_incomplete_with_epsilon`: concrete counterexample
  witness showing literal Algorithm 1 (`main.tex:99-107`) misses `ε`-derivations on WCNF grammars
  containing `A → ε` rules (even on a nonempty graph with edges).
* `Papers.arxiv_2401_11029.literal_algorithm1_correct_of_no_epsilon`: literal Algorithm 1 is
  sound and complete for `ε`-free WCNF grammars.
* `Papers.arxiv_2401_11029.matrix_cflr_correct`: repaired Algorithm 1 (`initMatrix`) computes the
  exact CFL-reachability matrix `cflReachable g G` for every WCNF grammar `g` and every graph `G`.
* `Papers.arxiv_2401_11029.exists_closureIter_fixed` and
  `Papers.arxiv_2401_11029.matrix_cflr_terminates_correct`: on any finite vertex type `V`, the
  closure loop reaches a fixed point in at most `|V|² · |P|` iterations and outputs
  `cflReachable g G`.
* `Papers.arxiv_2401_11029.matrix_cflr_nonvacuity_witness`: non-degenerate intended-domain
  witness on a 3-vertex edge-labeled graph and WCNF grammar with terminal, `ε`, and binary rules.
-/

public section

namespace Papers.arxiv_2401_11029

open Cslib

section StepCountedDerivations

variable {T : Type*}

private inductive DerivesN (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | refl (u : List (Symbol T g.NT)) : DerivesN g 0 u u
  | step {n : ℕ} {u v w : List (Symbol T g.NT)} :
      g.Produces u v → DerivesN g n v w → DerivesN g (n + 1) u w

private theorem derivesN_to_derives {g : ContextFreeGrammar T} {n : ℕ}
    {u w : List (Symbol T g.NT)} (h : DerivesN g n u w) : g.Derives u w := by
  induction h with
  | refl u => exact ContextFreeGrammar.Derives.refl u
  | step hp _ ih => exact ContextFreeGrammar.Produces.trans_derives hp ih

private theorem derives_to_exists_derivesN {g : ContextFreeGrammar T}
    {u w : List (Symbol T g.NT)} (h : g.Derives u w) : ∃ n, DerivesN g n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head hp _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hp hn⟩

private theorem derivesN_append_split {g : ContextFreeGrammar T} {n : ℕ}
    {u v w : List (Symbol T g.NT)} (h : DerivesN g n (u ++ v) w) :
    ∃ n₁ n₂ x y, n₁ + n₂ = n ∧ DerivesN g n₁ u x ∧ DerivesN g n₂ v y ∧ w = x ++ y := by
  generalize hs : u ++ v = s at h
  induction h generalizing u v with
  | refl _ =>
    exact ⟨0, 0, u, v, rfl, .refl u, .refl v, hs.symm⟩
  | @step m s₁ s₂ w hp hrest ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, hs₂⟩ := hrw.exists_parts
    rw [← hs] at hpq
    have hsplit : u ++ v = p ++ ([.nonterminal r.input] ++ q) := by
      simpa [List.append_assoc] using hpq
    rcases List.append_eq_append_iff.mp hsplit with ⟨s, hp_eq, hv_eq⟩ | ⟨t, hu_eq, htv⟩
    · have hpv : g.Produces v (s ++ r.output ++ q) := by
        refine ⟨r, hr, ?_⟩
        rw [hv_eq]
        simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r s q
      have hs₂' : s₂ = u ++ (s ++ r.output ++ q) := by
        rw [hs₂, hp_eq]
        simp [List.append_assoc]
      obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
      refine ⟨n₁, n₂ + 1, x, y, by omega, hx, .step hpv hy, hw⟩
    · cases t with
      | nil =>
        simp only [List.append_nil, List.nil_append] at hu_eq htv
        have hpv : g.Produces v (r.output ++ q) := by
          refine ⟨r, hr, ?_⟩
          rw [← htv]
          simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
        have hs₂' : s₂ = u ++ (r.output ++ q) := by
          rw [hs₂, hu_eq]
          simp [List.append_assoc]
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
        refine ⟨n₁, n₂ + 1, x, y, by omega, hx, .step hpv hy, hw⟩
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at htv
        rcases htv with ⟨rfl, hq_eq⟩
        simp only [List.nil_append] at hq_eq
        have hpu : g.Produces u (p ++ r.output ++ tl) := by
          refine ⟨r, hr, ?_⟩
          rw [hu_eq]
          simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p tl
        have hs₂' : s₂ = (p ++ r.output ++ tl) ++ v := by
          rw [hs₂, hq_eq]
          simp [List.append_assoc]
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hw⟩ := ih hs₂'.symm
        refine ⟨n₁ + 1, n₂, x, y, by omega, .step hpu hx, hy, hw⟩

end StepCountedDerivations

section MatrixAlgorithmDefs

variable {V T : Type*}

/-- Literal initialization in Algorithm 1 (`main.tex:99-102`):
`M_{ij} = { A ∈ N | ∃ x, (i, x, j) ∈ E ∧ (A → x) ∈ P }`, omitting diagonal `ε`-rules. -/
def initMatrixLit (g : ContextFreeGrammar T) (G : Cslib.LTS V T) :
    Matrix V V (Set g.NT) :=
  fun i j ↦ { A | ∃ x : T, G.Tr i x j ∧ ⟨A, [.terminal x]⟩ ∈ g.rules }

/-- Repaired initialization for Algorithm 1 on general WCNF grammars: includes both diagonal
`ε`-productions `{ A ∈ N | (A → ε) ∈ P }` on entries `(i, i)` and edge terminal productions
`{ A ∈ N | ∃ x, (i, x, j) ∈ E ∧ (A → x) ∈ P }`. -/
def initMatrix (g : ContextFreeGrammar T) (G : Cslib.LTS V T) :
    Matrix V V (Set g.NT) :=
  fun i j ↦
    { A | (i = j ∧ ⟨A, []⟩ ∈ g.rules) ∨
          (∃ x : T, G.Tr i x j ∧ ⟨A, [.terminal x]⟩ ∈ g.rules) }

/-- Membership characterization for `initMatrixLit`. -/
theorem mem_initMatrixLit_iff {g : ContextFreeGrammar T} {G : Cslib.LTS V T}
    {i j : V} {A : g.NT} :
    A ∈ initMatrixLit g G i j ↔ ∃ x : T, G.Tr i x j ∧ ⟨A, [.terminal x]⟩ ∈ g.rules :=
  Iff.rfl

/-- Membership characterization for `initMatrix`. -/
theorem mem_initMatrix_iff {g : ContextFreeGrammar T} {G : Cslib.LTS V T}
    {i j : V} {A : g.NT} :
    A ∈ initMatrix g G i j ↔
      (i = j ∧ ⟨A, []⟩ ∈ g.rules) ∨
      (∃ x : T, G.Tr i x j ∧ ⟨A, [.terminal x]⟩ ∈ g.rules) :=
  Iff.rfl

/-- When `g` has no `ε`-productions, `initMatrixLit` and `initMatrix` coincide. -/
theorem initMatrixLit_eq_initMatrix_of_no_epsilon {g : ContextFreeGrammar T}
    (hnoeps : ∀ r ∈ g.rules, r.output ≠ []) (G : Cslib.LTS V T) :
    initMatrixLit g G = initMatrix g G := by
  ext i j A
  simp only [mem_initMatrixLit_iff, mem_initMatrix_iff]
  constructor
  · exact Or.inr
  · rintro (⟨_, hr⟩ | h)
    · exact absurd rfl (hnoeps ⟨A, []⟩ hr)
    · exact h

/-- One iteration of the `while` loop in Algorithm 1 (`main.tex:105`):
`M ↦ M ∪ (M ·_{R_{Gr}} M)`. -/
def closureStep (g : ContextFreeGrammar T) (M : Matrix V V (Set g.NT)) :
    Matrix V V (Set g.NT) :=
  matUnion M (reachMatMul g M M)

/-- The `k`-th iterate of Algorithm 1 starting from an initial matrix `M₀`. -/
def closureIter (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    ℕ → Matrix V V (Set g.NT)
  | 0 => M₀
  | k + 1 => closureStep g (closureIter g M₀ k)

/-- The monotone union limit `⋃_{k ∈ ℕ} closureIter g M₀ k`. -/
def closureLimit (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    Matrix V V (Set g.NT) :=
  fun i j ↦ ⋃ k : ℕ, closureIter g M₀ k i j

/-- Characterization of `closureStep` in terms of `matUnion` and `reachMatMul`. -/
theorem closureStep_eq (g : ContextFreeGrammar T) (M : Matrix V V (Set g.NT)) :
    closureStep g M = matUnion M (reachMatMul g M M) := by rfl

@[simp]
theorem closureStep_apply (g : ContextFreeGrammar T) (M : Matrix V V (Set g.NT)) (i j : V) :
    closureStep g M i j = M i j ∪ reachMatMul g M M i j := by
  exact matUnion_apply M (reachMatMul g M M) i j

@[simp]
theorem closureIter_zero (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) :
    closureIter g M₀ 0 = M₀ := by rfl

@[simp]
theorem closureIter_succ (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT)) (k : ℕ) :
    closureIter g M₀ (k + 1) = closureStep g (closureIter g M₀ k) := by rfl

/-- Membership characterization for `closureLimit`. -/
theorem mem_closureLimit_iff {g : ContextFreeGrammar T} {M₀ : Matrix V V (Set g.NT)}
    {i j : V} {A : g.NT} :
    A ∈ closureLimit g M₀ i j ↔ ∃ k : ℕ, A ∈ closureIter g M₀ k i j :=
  Set.mem_iUnion

/-- Each closure step is inflationary: `M ⊆ closureStep g M`. -/
theorem matSub_closureStep (g : ContextFreeGrammar T) (M : Matrix V V (Set g.NT)) :
    matSub M (closureStep g M) :=
  matSub_union_left M (reachMatMul g M M)

/-- `closureStep` is monotone in `M`. -/
theorem closureStep_mono (g : ContextFreeGrammar T) {M₁ M₂ : Matrix V V (Set g.NT)}
    (h : matSub M₁ M₂) : matSub (closureStep g M₁) (closureStep g M₂) := by
  refine matSub_iff.mpr fun i j A hA ↦ ?_
  rw [closureStep_apply] at hA ⊢
  rcases hA with hA | hA
  · exact Or.inl (h.apply i j hA)
  · exact Or.inr ((reachMatMul_mono h h).apply i j hA)

/-- `closureIter` is monotone in the iteration index `k`. -/
theorem closureIter_mono (g : ContextFreeGrammar T) (M₀ : Matrix V V (Set g.NT))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    matSub (closureIter g M₀ k₁) (closureIter g M₀ k₂) := by
  induction hk with
  | refl => exact matSub_refl _
  | @step m _ ih => exact matSub_trans ih (matSub_closureStep g _)

/-- Once `closureStep g (closureIter g M₀ k) = closureIter g M₀ k`, all later iterates stay equal
to `closureIter g M₀ k`. -/
theorem closureIter_eq_of_fixed {g : ContextFreeGrammar T} {M₀ : Matrix V V (Set g.NT)}
    {k : ℕ} (hfix : closureStep g (closureIter g M₀ k) = closureIter g M₀ k) :
    ∀ m ≥ k, closureIter g M₀ m = closureIter g M₀ k := by
  intro m hm
  induction hm with
  | refl => rfl
  | @step m' _ ih =>
    rw [closureIter_succ, ih, hfix]

/-- At any fixed point `k`, `closureIter g M₀ k` equals the full limit `closureLimit g M₀`. -/
theorem closureLimit_eq_of_fixed {g : ContextFreeGrammar T} {M₀ : Matrix V V (Set g.NT)}
    {k : ℕ} (hfix : closureStep g (closureIter g M₀ k) = closureIter g M₀ k) :
    closureLimit g M₀ = closureIter g M₀ k := by
  ext i j A
  rw [mem_closureLimit_iff]
  constructor
  · rintro ⟨m, hm⟩
    rcases le_total m k with hmk | hkm
    · exact (closureIter_mono g M₀ hmk).apply i j hm
    · rwa [closureIter_eq_of_fixed hfix m hkm] at hm
  · intro hA
    exact ⟨k, hA⟩

end MatrixAlgorithmDefs

section SoundnessCompleteness

variable {V T : Type*}

private theorem produces_of_mem_rules {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (h : ⟨A, rhs⟩ ∈ g.rules) :
    g.Produces [.nonterminal A] rhs :=
  ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨A, rhs⟩, h, rfl, rfl⟩

/-- Every nonterminal produced by `initMatrix` belongs to `cflReachable g G`. -/
theorem initMatrix_sub_cflReachable (g : ContextFreeGrammar T) (G : Cslib.LTS V T) :
    matSub (initMatrix g G) (cflReachable g G) := by
  refine matSub_iff.mpr fun i j A hA ↦ ?_
  rw [mem_initMatrix_iff] at hA
  rw [mem_cflReachable_iff]
  rcases hA with ⟨rfl, hr⟩ | ⟨x, htr, hr⟩
  · refine ⟨[], .refl, ?_⟩
    simpa using ContextFreeGrammar.Produces.single (produces_of_mem_rules hr)
  · refine ⟨[x], Cslib.LTS.MTr.single G htr, ?_⟩
    simpa using ContextFreeGrammar.Produces.single (produces_of_mem_rules hr)

/-- Soundness of every iterate `closureIter g M₀ k` whenever `M₀ ⊆ cflReachable g G`. -/
theorem closureIter_sub_cflReachable {g : ContextFreeGrammar T} {G : Cslib.LTS V T}
    {M₀ : Matrix V V (Set g.NT)} (hM₀ : matSub M₀ (cflReachable g G)) (k : ℕ) :
    matSub (closureIter g M₀ k) (cflReachable g G) := by
  induction k with
  | zero => exact hM₀
  | succ k ih =>
    refine matSub_iff.mpr fun i j A hA ↦ ?_
    rw [closureIter_succ, closureStep_apply] at hA
    rcases hA with hprev | hmul
    · exact ih.apply i j hprev
    · rcases mem_reachMatMul_iff.mp hmul with ⟨mid, B, hB, C, hC, hr⟩
      obtain ⟨w₁, hpath₁, hder₁⟩ := mem_cflReachable_iff.mp (ih.apply i mid hB)
      obtain ⟨w₂, hpath₂, hder₂⟩ := mem_cflReachable_iff.mp (ih.apply mid j hC)
      refine mem_cflReachable_iff.mpr ⟨w₁ ++ w₂, Cslib.LTS.MTr.comp G hpath₁ hpath₂, ?_⟩
      rw [List.map_append]
      exact ContextFreeGrammar.Produces.trans_derives (produces_of_mem_rules hr)
        (ContextFreeGrammar.Derives.append
          (u := [.nonterminal B]) (v := [.nonterminal C]) hder₁ hder₂)

/-- Soundness of `closureLimit` for any initial matrix contained in `cflReachable g G`. -/
theorem closureLimit_sub_cflReachable {g : ContextFreeGrammar T} {G : Cslib.LTS V T}
    {M₀ : Matrix V V (Set g.NT)} (hM₀ : matSub M₀ (cflReachable g G)) :
    matSub (closureLimit g M₀) (cflReachable g G) := by
  refine matSub_iff.mpr fun i j A hA ↦ ?_
  rcases mem_closureLimit_iff.mp hA with ⟨k, hk⟩
  exact (closureIter_sub_cflReachable hM₀ k).apply i j hk

private theorem derivesN_mem_closureLimit {g : ContextFreeGrammar T} (hg : IsWCNF g)
    (G : Cslib.LTS V T) :
    ∀ n : ℕ, ∀ {i j : V} {A : g.NT} {w : List T},
      G.MTr i w j →
      DerivesN g n [.nonterminal A] (w.map Symbol.terminal) →
      A ∈ closureLimit g (initMatrix g G) i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j A w hpath hder
    generalize hsrc : ([Symbol.nonterminal A] : List (Symbol T g.NT)) = src at hder
    generalize hdst : w.map Symbol.terminal = dst at hder
    cases hder with
    | refl =>
      exfalso
      have heq : [Symbol.nonterminal A] = w.map Symbol.terminal := hsrc.trans hdst.symm
      cases w <;> simp at heq
    | @step m _ v _ hp hrest =>
      subst hsrc; subst hdst
      obtain ⟨r, hr, hA, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
      rcases isWCNFRule_iff.mp (isWCNF_iff.mp hg r hr) with hnil | ⟨b, hterm⟩ | ⟨B, C, hbin⟩
      · have hr_eq : r = ⟨A, []⟩ := by
          cases r; simp only at hA hnil; subst hA; subst hnil; rfl
        subst hr_eq
        have hmap : w.map (Symbol.terminal : T → Symbol T g.NT) = [].map Symbol.terminal :=
          (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [])).mp
            (derivesN_to_derives hrest)
        have hw : w = [] := by simpa using hmap
        subst hw
        have hij : i = j := hpath.nil_eq
        exact mem_closureLimit_iff.mpr ⟨0, mem_initMatrix_iff.mpr (Or.inl ⟨hij, hr⟩)⟩
      · have hr_eq : r = ⟨A, [.terminal b]⟩ := by
          cases r; simp only at hA hterm; subst hA; subst hterm; rfl
        subst hr_eq
        have hmap : w.map (Symbol.terminal : T → Symbol T g.NT) = [b].map Symbol.terminal :=
          (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [b])).mp
            (derivesN_to_derives hrest)
        have hw : w = [b] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hmap
        subst hw
        have htr : G.Tr i b j := hpath.single_invert
        exact mem_closureLimit_iff.mpr ⟨0, mem_initMatrix_iff.mpr (Or.inr ⟨b, htr, hr⟩)⟩
      · have hr_eq : r = ⟨A, [.nonterminal B, .nonterminal C]⟩ := by
          cases r; simp only at hA hbin; subst hA; subst hbin; rfl
        subst hr_eq
        have hrest' : DerivesN g m ([.nonterminal B] ++ [.nonterminal C])
            (w.map Symbol.terminal) := hrest
        obtain ⟨n₁, n₂, x, y, hsum, hx, hy, hxy⟩ := derivesN_append_split hrest'
        obtain ⟨u, v', hx_eq, hy_eq, rfl⟩ := List.map_eq_append_iff.mp hxy
        subst hx_eq; subst hy_eq
        obtain ⟨mid, hpath₁, hpath₂⟩ := hpath.split
        have hB : B ∈ closureLimit g (initMatrix g G) i mid :=
          ih n₁ (by omega) hpath₁ hx
        have hC : C ∈ closureLimit g (initMatrix g G) mid j :=
          ih n₂ (by omega) hpath₂ hy
        obtain ⟨k₁, hk₁⟩ := mem_closureLimit_iff.mp hB
        obtain ⟨k₂, hk₂⟩ := mem_closureLimit_iff.mp hC
        let k := max k₁ k₂
        have hBk : B ∈ closureIter g (initMatrix g G) k i mid :=
          (closureIter_mono g (initMatrix g G) (le_max_left k₁ k₂)).apply i mid hk₁
        have hCk : C ∈ closureIter g (initMatrix g G) k mid j :=
          (closureIter_mono g (initMatrix g G) (le_max_right k₁ k₂)).apply mid j hk₂
        refine mem_closureLimit_iff.mpr ⟨k + 1, ?_⟩
        rw [closureIter_succ, closureStep_apply]
        exact Or.inr (mem_reachMatMul_iff.mpr ⟨mid, B, hBk, C, hCk, hr⟩)

/-- Main correctness theorem for Algorithm 1 (with diagonal `ε`-initialization): for every WCNF
grammar `g` and every edge-labeled graph `G`, the matrix closure limit equals `cflReachable g G`. -/
theorem matrix_cflr_correct {g : ContextFreeGrammar T} (hg : IsWCNF g) (G : Cslib.LTS V T) :
    closureLimit g (initMatrix g G) = cflReachable g G := by
  refine matSub_antisymm (closureLimit_sub_cflReachable (initMatrix_sub_cflReachable g G)) ?_
  refine matSub_iff.mpr fun i j A hA ↦ ?_
  rcases mem_cflReachable_iff.mp hA with ⟨w, hpath, hder⟩
  obtain ⟨n, hn⟩ := derives_to_exists_derivesN hder
  exact derivesN_mem_closureLimit hg G n hpath hn

/-- Literal Algorithm 1 (`initMatrixLit`, `main.tex:99-107`) is exact for every `ε`-free WCNF
grammar `g` and every edge-labeled graph `G`. -/
theorem literal_algorithm1_correct_of_no_epsilon {g : ContextFreeGrammar T}
    (hg : IsWCNF g) (hnoeps : ∀ r ∈ g.rules, r.output ≠ []) (G : Cslib.LTS V T) :
    closureLimit g (initMatrixLit g G) = cflReachable g G := by
  rw [initMatrixLit_eq_initMatrix_of_no_epsilon hnoeps G]
  exact matrix_cflr_correct hg G

/-- Formalization Note counterexample (`main.tex:95-107`): literal Algorithm 1 omits diagonal
`ε`-initialization and is therefore incomplete for WCNF grammars with `ε`-productions, even on a
non-degenerate 2-vertex graph with a directed edge `0 --()--> 1` where `S → A B`, `A → ()`, `B → ε`
derives the non-empty path word `[()]` from `0` to `1`. -/
theorem literal_algorithm1_incomplete_with_epsilon :
    ∃ (g : ContextFreeGrammar Unit) (G : Cslib.LTS (Fin 2) Unit),
      IsWCNF g ∧
      (∃ i x j, G.Tr i x j) ∧
      g.initial ∈ cflReachable g G 0 1 ∧
      g.initial ∉ closureLimit g (initMatrixLit g G) 0 1 := by
  let rS : ContextFreeRule Unit (Fin 3) := ⟨0, [.nonterminal 1, .nonterminal 2]⟩
  let rA : ContextFreeRule Unit (Fin 3) := ⟨1, [.terminal ()]⟩
  let rB : ContextFreeRule Unit (Fin 3) := ⟨2, []⟩
  let g : ContextFreeGrammar Unit := ⟨Fin 3, 0, {rS, rA, rB}⟩
  let G : Cslib.LTS (Fin 2) Unit := ⟨fun i _ j ↦ i = 0 ∧ j = 1⟩
  refine ⟨g, G, ?_, ⟨0, (), 1, rfl, rfl⟩, ?_, ?_⟩
  · refine isWCNF_iff.mpr fun r hr ↦ ?_
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact isWCNFRule_binary 0 1 2
    · exact isWCNFRule_terminal 1 ()
    · exact isWCNFRule_nil 2
  · refine mem_cflReachable_iff.mpr ⟨[()], Cslib.LTS.MTr.single G ⟨rfl, rfl⟩, ?_⟩
    have h1 : g.Produces [.nonterminal 0] ([.nonterminal 1] ++ [.nonterminal 2]) :=
      produces_of_mem_rules (by simp [g, rS])
    have h2 : g.Derives [.nonterminal 1] [.terminal ()] :=
      ContextFreeGrammar.Produces.single (produces_of_mem_rules (by simp [g, rA]))
    have h3 : g.Derives [.nonterminal 2] [] :=
      ContextFreeGrammar.Produces.single (produces_of_mem_rules (by simp [g, rB]))
    simpa using ContextFreeGrammar.Produces.trans_derives h1
      (ContextFreeGrammar.Derives.append h2 h3)
  · have hno2 : ∀ k : ℕ, ∀ i j : Fin 2, (2 : Fin 3) ∉ closureIter g (initMatrixLit g G) k i j := by
      intro k
      induction k with
      | zero =>
        intro i j h2
        rw [closureIter_zero, mem_initMatrixLit_iff] at h2
        rcases h2 with ⟨x, -, hr⟩
        simp [g, rS, rA, rB] at hr
      | succ k ih =>
        intro i j h2
        rw [closureIter_succ, closureStep_apply] at h2
        rcases h2 with hprev | hmul
        · exact ih i j hprev
        · rcases mem_reachMatMul_iff.mp hmul with ⟨_, _, _, _, _, hr⟩
          simp [g, rS, rA, rB] at hr
    have hno0 : ∀ k : ℕ, ∀ i j : Fin 2, (0 : Fin 3) ∉ closureIter g (initMatrixLit g G) k i j := by
      intro k
      induction k with
      | zero =>
        intro i j h0
        rw [closureIter_zero, mem_initMatrixLit_iff] at h0
        rcases h0 with ⟨x, -, hr⟩
        simp [g, rS, rA, rB] at hr
      | succ k ih =>
        intro i j h0
        rw [closureIter_succ, closureStep_apply] at h0
        rcases h0 with hprev | hmul
        · exact ih i j hprev
        · rcases mem_reachMatMul_iff.mp hmul with ⟨mid, a, _, b, hb, hr⟩
          simp only [g, rS, rA, rB, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with hr | hr | hr
          · simp only [ContextFreeRule.mk.injEq, List.cons.injEq,
              Symbol.nonterminal.injEq] at hr
            rcases hr with ⟨-, rfl, rfl, -⟩
            exact hno2 k mid j hb
          · simp at hr
          · simp at hr
    intro hmem
    rcases mem_closureLimit_iff.mp hmem with ⟨k, hk⟩
    exact hno0 k 0 1 hk

end SoundnessCompleteness

section FiniteTermination

variable {V T : Type*}

private theorem closureIter_mem_lhs {g : ContextFreeGrammar T} {M₀ : Matrix V V (Set g.NT)}
    (hM₀ : ∀ i j A, A ∈ M₀ i j → ∃ r ∈ g.rules, r.input = A) :
    ∀ k i j A, A ∈ closureIter g M₀ k i j → ∃ r ∈ g.rules, r.input = A := by
  intro k
  induction k with
  | zero => exact hM₀
  | succ k ih =>
    intro i j A hA
    rw [closureIter_succ, closureStep_apply] at hA
    rcases hA with hprev | hmul
    · exact ih i j A hprev
    · rcases mem_reachMatMul_iff.mp hmul with ⟨_, a, _, b, _, hr⟩
      exact ⟨⟨A, [.nonterminal a, .nonterminal b]⟩, hr, rfl⟩

/-- Finite termination of Algorithm 1: on any finite vertex type `V`, if all entries of `M₀` come
from rule left-hand sides of `g`, then `closureIter g M₀` reaches a fixed point within at most
`|V|² · |P|` steps. -/
theorem exists_closureIter_fixed [Fintype V] (g : ContextFreeGrammar T)
    (M₀ : Matrix V V (Set g.NT))
    (hM₀ : ∀ i j A, A ∈ M₀ i j → ∃ r ∈ g.rules, r.input = A) :
    ∃ k ≤ Fintype.card V * Fintype.card V * g.rules.card,
      closureStep g (closureIter g M₀ k) = closureIter g M₀ k := by
  classical
  let lhs : Finset g.NT := g.rules.image ContextFreeRule.input
  have hlhs_card : lhs.card ≤ g.rules.card := Finset.card_image_le
  let sz : Matrix V V (Set g.NT) → ℕ :=
    fun M ↦ ∑ i : V, ∑ j : V, (lhs.filter (· ∈ M i j)).card
  have hsz_le : ∀ M, sz M ≤ Fintype.card V * Fintype.card V * lhs.card := by
    intro M
    calc
      sz M ≤ ∑ _i : V, ∑ _j : V, lhs.card := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.card_filter_le _ _
      _ = Fintype.card V * Fintype.card V * lhs.card := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  have hsz_lt : ∀ k, closureStep g (closureIter g M₀ k) ≠ closureIter g M₀ k →
      sz (closureIter g M₀ k) < sz (closureIter g M₀ (k + 1)) := by
    intro k hne
    have hsub : matSub (closureIter g M₀ k) (closureIter g M₀ (k + 1)) :=
      matSub_closureStep g _
    have hex : ∃ i j A, A ∈ closureIter g M₀ (k + 1) i j ∧ A ∉ closureIter g M₀ k i j := by
      by_contra hall
      push Not at hall
      apply hne
      exact matSub_antisymm (matSub_iff.mpr hall) hsub
    obtain ⟨i₀, j₀, A₀, hA_in, hA_not⟩ := hex
    have hA_lhs : A₀ ∈ lhs := by
      obtain ⟨r, hr, rfl⟩ := closureIter_mem_lhs hM₀ (k + 1) i₀ j₀ A₀ hA_in
      exact Finset.mem_image_of_mem _ hr
    have hcell_le : ∀ i j,
        (lhs.filter (· ∈ closureIter g M₀ k i j)).card ≤
        (lhs.filter (· ∈ closureIter g M₀ (k + 1) i j)).card := by
      intro i j
      refine Finset.card_le_card fun A hA ↦ ?_
      simp only [Finset.mem_filter] at hA ⊢
      exact ⟨hA.1, hsub.apply i j hA.2⟩
    have hcell_lt :
        (lhs.filter (· ∈ closureIter g M₀ k i₀ j₀)).card <
        (lhs.filter (· ∈ closureIter g M₀ (k + 1) i₀ j₀)).card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hA ⊢
        exact ⟨hA.1, hsub.apply i₀ j₀ hA.2⟩
      · have : A₀ ∈ lhs.filter (· ∈ closureIter g M₀ k i₀ j₀) := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨hA_lhs, hA_in⟩
        exact hA_not (Finset.mem_filter.mp this).2
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_le i j) ?_
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact Finset.sum_lt_sum (fun j _ ↦ hcell_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hcell_lt⟩
  let B := Fintype.card V * Fintype.card V * lhs.card
  have hmain : ∀ k, (∀ m < k, closureStep g (closureIter g M₀ m) ≠ closureIter g M₀ m) →
      k ≤ sz (closureIter g M₀ k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hne
      have hk : k ≤ sz (closureIter g M₀ k) := ih fun m hm ↦ hne m (Nat.lt_succ_of_lt hm)
      have hlt : sz (closureIter g M₀ k) < sz (closureIter g M₀ (k + 1)) :=
        hsz_lt k (hne k (Nat.lt_succ_self k))
      omega
  by_contra hnone
  push Not at hnone
  have hB1 : B + 1 ≤ sz (closureIter g M₀ (B + 1)) :=
    hmain (B + 1) fun m hm ↦ hnone m (by
      calc m ≤ B := Nat.lt_succ_iff.mp hm
        _ ≤ Fintype.card V * Fintype.card V * g.rules.card := by
          exact Nat.mul_le_mul_left _ hlhs_card)
  have hle := hsz_le (closureIter g M₀ (B + 1))
  omega

/-- Combined termination and exact correctness of repaired Algorithm 1 on any finite graph `G`
and any WCNF grammar `g`. -/
theorem matrix_cflr_terminates_correct [Fintype V] {g : ContextFreeGrammar T} (hg : IsWCNF g)
    (G : Cslib.LTS V T) :
    ∃ k ≤ Fintype.card V * Fintype.card V * g.rules.card,
      closureStep g (closureIter g (initMatrix g G) k) = closureIter g (initMatrix g G) k ∧
      closureIter g (initMatrix g G) k = cflReachable g G := by
  have hM₀ : ∀ i j A, A ∈ initMatrix g G i j → ∃ r ∈ g.rules, r.input = A := by
    intro i j A hA
    rw [mem_initMatrix_iff] at hA
    rcases hA with ⟨_, hr⟩ | ⟨x, _, hr⟩
    · exact ⟨⟨A, []⟩, hr, rfl⟩
    · exact ⟨⟨A, [.terminal x]⟩, hr, rfl⟩
  obtain ⟨k, hk, hfix⟩ := exists_closureIter_fixed g (initMatrix g G) hM₀
  refine ⟨k, hk, hfix, ?_⟩
  rw [← closureLimit_eq_of_fixed hfix]
  exact matrix_cflr_correct hg G

/-- Non-degenerate intended-domain witness for `matrix_cflr_terminates_correct`: on a 3-vertex
edge-labeled graph `0 --false--> 1 --true--> 2` and a WCNF grammar with binary, terminal, and
`ε`-productions (`S → A B`, `S → ε`, `A → false`, `B → true`), the matrix closure terminates at a
fixed point and detects `S`-reachability from `0` to `2` as well as `ε`-reachability at `(0, 0)`. -/
theorem matrix_cflr_nonvacuity_witness :
    ∃ (g : ContextFreeGrammar Bool) (G : Cslib.LTS (Fin 3) Bool) (k : ℕ),
      IsWCNF g ∧
      closureStep g (closureIter g (initMatrix g G) k) = closureIter g (initMatrix g G) k ∧
      closureIter g (initMatrix g G) k = cflReachable g G ∧
      g.initial ∈ closureIter g (initMatrix g G) k 0 2 ∧
      g.initial ∈ closureIter g (initMatrix g G) k 0 0 ∧
      g.initial ∉ closureIter g (initMatrix g G) k 2 0 := by
  let rS : ContextFreeRule Bool (Fin 3) := ⟨0, [.nonterminal 1, .nonterminal 2]⟩
  let rSeps : ContextFreeRule Bool (Fin 3) := ⟨0, []⟩
  let rA : ContextFreeRule Bool (Fin 3) := ⟨1, [.terminal false]⟩
  let rB : ContextFreeRule Bool (Fin 3) := ⟨2, [.terminal true]⟩
  let g : ContextFreeGrammar Bool := ⟨Fin 3, 0, {rS, rSeps, rA, rB}⟩
  let G : Cslib.LTS (Fin 3) Bool :=
    ⟨fun i lbl j ↦ (i = 0 ∧ lbl = false ∧ j = 1) ∨ (i = 1 ∧ lbl = true ∧ j = 2)⟩
  have hg : IsWCNF g := by
    refine isWCNF_iff.mpr fun r hr ↦ ?_
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact isWCNFRule_binary 0 1 2
    · exact isWCNFRule_nil 0
    · exact isWCNFRule_terminal 1 false
    · exact isWCNFRule_terminal 2 true
  obtain ⟨k, _, hfix, hcorr⟩ := matrix_cflr_terminates_correct hg G
  refine ⟨g, G, k, hg, hfix, hcorr, ?_, ?_, ?_⟩
  · rw [hcorr]
    refine mem_cflReachable_iff.mpr ⟨[false, true], ?_, ?_⟩
    · exact Cslib.LTS.MTr.stepL (Or.inl ⟨rfl, rfl, rfl⟩)
        (Cslib.LTS.MTr.single G (Or.inr ⟨rfl, rfl, rfl⟩))
    · have h1 : g.Produces [.nonterminal 0] ([.nonterminal 1] ++ [.nonterminal 2]) :=
        produces_of_mem_rules (by simp [g, rS])
      have h2 : g.Derives [.nonterminal 1] [.terminal false] :=
        ContextFreeGrammar.Produces.single (produces_of_mem_rules (by simp [g, rA]))
      have h3 : g.Derives [.nonterminal 2] [.terminal true] :=
        ContextFreeGrammar.Produces.single (produces_of_mem_rules (by simp [g, rB]))
      simpa using ContextFreeGrammar.Produces.trans_derives h1
        (ContextFreeGrammar.Derives.append h2 h3)
  · rw [hcorr]
    refine mem_cflReachable_iff.mpr ⟨[], .refl, ?_⟩
    simpa using ContextFreeGrammar.Produces.single (produces_of_mem_rules (by simp [g, rSeps]))
  · rw [hcorr]
    intro hmem
    rcases mem_cflReachable_iff.mp hmem with ⟨w, hpath, _⟩
    cases hpath with
    | stepL htr _ =>
      rcases htr with ⟨h20, -, -⟩ | ⟨h21, -, -⟩
      · exact absurd h20 (by decide : (2 : Fin 3) ≠ 0)
      · exact absurd h21 (by decide : (2 : Fin 3) ≠ 1)

end FiniteTermination

end Papers.arxiv_2401_11029
