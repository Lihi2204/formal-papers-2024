module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172v1, https://arxiv.org/abs/2409.19172v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19172.NecessaryCondition
public import Papers.arxiv_2409_19172.RystsovGraph

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Imprimitivity Systems, Cores, Hoffman's Characterization, and Rystsov Graph Symmetry

Formalizes:
- **Section 4.2 (Intermezzo)** of `arXiv:2409.19172v1`:
  - **Proposition 3**: stabilizers of blocks in an
    imprimitivity system of a transitive permutation group are conjugate.
  - **Definition 1**: equivalence between the intersection of
    block stabilizers `Cr(ℬ)` and the normal core `Cr(B)` of any block stabilizer, plus normality.
  - **Proposition 4**: if `Cr(ℬ)` acts transitively on one
    block `B ∈ ℬ`, it acts transitively on every block in `ℬ`.
- **Section 4.1 (Structure of Rystsov graphs)** of `arXiv:2409.19172v1`:
  - **Lemma 1**: `G`-equivariant characterization of `E₁(A)` via `D₁(A)`.
  - **Lemma 2**: `C_e^{[1]}` is a `G`-block of size `≥ 2`.
  - **Theorem 1** (`\cite{hoffman2023primitive}[Theorem 3.1]`): primitivity of `G ≤ S_n` (`n ≥ 3`)
    iff adding every (idempotent) defect-1 transformation yields a completely reachable automaton.
  - **Lemma 3**: `G`-equivariant characterization of `E_{k+1}(A)`.
  - **Lemma 4**: `leaf(C_e^{[k]})` is a `G`-block.
  - **Proposition 2** (`main.tex:446-448`): for every `k ≥ 1`, the foliages of `Γ_k(A)` form a
    system of imprimitivity of `G` over `Q`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2409_19172

section Intermezzo

variable {Q : Type*}

/-- **Proposition 3** (`\label{prop:stabilizers conjugates}`, `main.tex:467-472`): if `G ≤ S_Q`
is transitive and `ℬ` is a system of imprimitivity, then for any `B, C ∈ ℬ` the stabilizers
`St_G(B)` and `St_G(C)` are conjugate subgroups of `G`. -/
theorem stabilizer_conj_of_mem_imprimitivitySystem {G : Subgroup (Equiv.Perm Q)}
    [MulAction.IsPretransitive G Q] {ℬ : Set (Set Q)} (hℬ : IsImprimitivitySystem G ℬ)
    {B C : Set Q} (hB : B ∈ ℬ) (hC : C ∈ ℬ) :
    ∃ g : G, MulAction.stabilizer G C =
      (MulAction.stabilizer G B).map (MulAut.conj g).toMonoidHom := by
  have horb := hℬ.eq_orbit hB
  rw [horb] at hC
  obtain ⟨g, rfl⟩ := hC
  exact ⟨g, MulAction.stabilizer_smul_eq_stabilizer_map_conj g B⟩

/-- For a transitive permutation group `G ≤ S_Q` and a system of imprimitivity `ℬ` containing `B`,
the system core `Cr(ℬ)` equals the normal core `Cr(B)` of `St_G(B)` in `G`. -/
theorem blockSystemCore_eq_blockCore {G : Subgroup (Equiv.Perm Q)}
    [MulAction.IsPretransitive G Q] {ℬ : Set (Set Q)} (hℬ : IsImprimitivitySystem G ℬ)
    {B : Set Q} (hB : B ∈ ℬ) :
    blockSystemCore G ℬ = blockCore G B := by
  ext g
  rw [mem_blockSystemCore_iff, blockCore_eq_normalCore]
  have horb := hℬ.eq_orbit hB
  constructor
  · intro hg τ
    have hmem : g ∈ MulAction.stabilizer G (τ⁻¹ • B) := hg (τ⁻¹ • B) (horb ▸ ⟨τ⁻¹, rfl⟩)
    rw [MulAction.mem_stabilizer_iff] at hmem ⊢
    calc
      (τ * g * τ⁻¹) • B = τ • (g • (τ⁻¹ • B)) := by simp [mul_smul]
      _ = τ • (τ⁻¹ • B) := by rw [hmem]
      _ = B := smul_inv_smul τ B
  · intro hg C hC
    rw [horb] at hC
    obtain ⟨τ, rfl⟩ := hC
    have hmem : τ⁻¹ * g * (τ⁻¹)⁻¹ ∈ MulAction.stabilizer G B := hg τ⁻¹
    rw [MulAction.mem_stabilizer_iff] at hmem ⊢
    calc
      g • (τ • B) = τ • ((τ⁻¹ * g * τ) • B) := by simp [mul_smul]
      _ = τ • B := by rw [inv_inv] at hmem; rw [hmem]

/-- The core `Cr(ℬ)` of an imprimitivity system of a transitive group is normal in `G`. -/
theorem blockSystemCore_normal {G : Subgroup (Equiv.Perm Q)}
    [MulAction.IsPretransitive G Q] {ℬ : Set (Set Q)} (hℬ : IsImprimitivitySystem G ℬ)
    [Nonempty Q] :
    (blockSystemCore G ℬ).Normal := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨B, ⟨hB, _⟩, _⟩ := hℬ.isPartition.2 q₀
  rw [blockSystemCore_eq_blockCore hℬ hB, blockCore_eq_normalCore]
  infer_instance

theorem blockSystemCore_le_stabilizer {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)}
    {B : Set Q} (hB : B ∈ ℬ) :
    blockSystemCore G ℬ ≤ MulAction.stabilizer G B := by
  intro g hg
  exact (mem_blockSystemCore_iff.mp hg) B hB

theorem blockCore_le_stabilizer {G : Subgroup (Equiv.Perm Q)} (B : Set Q) :
    blockCore G B ≤ MulAction.stabilizer G B := by
  rw [blockCore_eq_normalCore]
  exact Subgroup.normalCore_le _

/-- **Proposition 4** (`\label{prop:transitive on one}`, `main.tex:493-498`): if `G ≤ S_Q` is
transitive, `ℬ` is a system of imprimitivity, `B ∈ ℬ`, and `Cr(ℬ)` acts transitively on `B`,
then `Cr(ℬ)` acts transitively on every block `C ∈ ℬ`. -/
theorem actsTransitivelyOn_all_of_mem {G : Subgroup (Equiv.Perm Q)}
    [MulAction.IsPretransitive G Q] {ℬ : Set (Set Q)} (hℬ : IsImprimitivitySystem G ℬ)
    {B : Set Q} (hB : B ∈ ℬ) (htrans : ActsTransitivelyOn (blockSystemCore G ℬ) B) :
    ∀ C ∈ ℬ, ActsTransitivelyOn (blockSystemCore G ℬ) C := by
  intro C hC
  rw [actsTransitivelyOn_iff] at htrans ⊢
  intro p hp q hq
  have horb := hℬ.eq_orbit hC
  have hBin : B ∈ MulAction.orbit G C := horb ▸ hB
  obtain ⟨τ, hτ⟩ := hBin
  have hr : τ • p ∈ B := hτ ▸ Set.smul_mem_smul_set hp
  have hs : τ • q ∈ B := hτ ▸ Set.smul_mem_smul_set hq
  obtain ⟨ρ, hρmem, hρeq⟩ := htrans (τ • p) hr (τ • q) hs
  have : Nonempty Q := ⟨p⟩
  have hnorm : (blockSystemCore G ℬ).Normal := blockSystemCore_normal hℬ
  refine ⟨τ⁻¹ * ρ * τ, ?_, ?_⟩
  · have := hnorm.conj_mem ρ hρmem τ⁻¹
    simpa [mul_assoc] using this
  · rw [mul_smul, mul_smul, hρeq, inv_smul_smul]

/-- For an abelian transitive permutation group `G`, the core `Cr(B)` equals `St_G(B)` and acts
transitively on every block `B`. -/
theorem actsTransitivelyOn_blockCore_of_comm {G : Subgroup (Equiv.Perm Q)}
    [MulAction.IsPretransitive G Q] (hcomm : ∀ g h : G, g * h = h * g)
    {B : Set Q} (hB : MulAction.IsBlock G B) :
    ActsTransitivelyOn (blockCore G B) B := by
  rw [actsTransitivelyOn_iff]
  intro p hp q hq
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G p q
  have hg_stab : g ∈ MulAction.stabilizer G B := hB.smul_eq_of_mem hp (hg ▸ hq)
  refine ⟨g, ?_, hg⟩
  rw [blockCore_eq_normalCore]
  intro τ
  rw [hcomm τ g, mul_inv_cancel_right]
  exact hg_stab

end Intermezzo

section RystsovAlmostGroup

variable {Q : Type*} {α₀ : Type*} [Finite Q]

namespace AlmostPermAutomaton

/-- The set `D₁(A)` of states directly connected from `e` in `Γ₁(A)` (`main.tex:257-259`). -/
def duplFromExclOne (A : AlmostPermAutomaton Q α₀) : Set Q :=
  {p : Q | ∃ w : List (Option α₀),
    defect A.toFLTS w = 1 ∧ exclSet A.toFLTS w = {A.exclState} ∧ duplSet A.toFLTS w = {p}}

theorem mem_duplFromExclOne_iff (A : AlmostPermAutomaton Q α₀) (p : Q) :
    p ∈ A.duplFromExclOne ↔
      ∃ w : List (Option α₀),
        defect A.toFLTS w = 1 ∧ exclSet A.toFLTS w = {A.exclState} ∧ duplSet A.toFLTS w = {p} := by
  rfl

/-- The set `D_k(A)` of states duplicated by words of defect at most `k` whose excluded set
contains `e` and is contained in `leaf(C_e^{[k-1]})` (`main.tex:451-453`). -/
def duplFromExcl (A : AlmostPermAutomaton Q α₀) (k : ℕ) : Set Q :=
  {p : Q | ∃ w : List (Option α₀),
    defect A.toFLTS w ≤ k ∧ A.exclState ∈ exclSet A.toFLTS w ∧
      exclSet A.toFLTS w ⊆ rystsovComp A.toFLTS (k - 1) A.exclState ∧ p ∈ duplSet A.toFLTS w}

theorem mem_duplFromExcl_iff (A : AlmostPermAutomaton Q α₀) (k : ℕ) (p : Q) :
    p ∈ A.duplFromExcl k ↔
      ∃ w : List (Option α₀),
        defect A.toFLTS w ≤ k ∧ A.exclState ∈ exclSet A.toFLTS w ∧
          exclSet A.toFLTS w ⊆ rystsovComp A.toFLTS (k - 1) A.exclState ∧
          p ∈ duplSet A.toFLTS w := by
  rfl

/-- Post-composing a word `w` with a permutation word realizing `g ∈ G` translates both `excl(w)`
and `dupl(w)` by `g` while preserving the defect. -/
theorem exists_word_smul_excl_dupl (A : AlmostPermAutomaton Q α₀) (w : List (Option α₀))
    (g : A.permGroup) :
    ∃ w' : List (Option α₀),
      defect A.toFLTS w' = defect A.toFLTS w ∧
      exclSet A.toFLTS w' = g • exclSet A.toFLTS w ∧
      duplSet A.toFLTS w' = g • duplSet A.toFLTS w := by
  obtain ⟨u, hu⟩ := A.exists_word_of_mem_permGroup g.2
  have hfun : wordAct A.toFLTS (u.map some) = (g : Equiv.Perm Q) := funext hu
  have hbij : Function.Bijective (wordAct A.toFLTS (u.map some)) := by
    rw [hfun]; exact (g : Equiv.Perm Q).bijective
  refine ⟨w ++ u.map some, ?_, ?_, ?_⟩
  · exact defect_append_of_bijective A.toFLTS w (u.map some) hbij
  · rw [exclSet_append_of_bijective A.toFLTS w (u.map some) hbij, hfun]
    rfl
  · rw [duplSet_append_of_bijective A.toFLTS w (u.map some) hbij, hfun]
    rfl

/-- **Lemma 1** (`\label{edges gamma 1}`, `main.tex:263-266`): in an almost-group automaton,
`q → p ∈ E(Γ₁(A))` iff there exist `σ ∈ G` and `d ∈ D₁(A)` with `σ • e = q` and `σ • d = p`. -/
theorem rystsovAdj_one_iff_exists_duplFromExclOne (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) (q p : Q) :
    rystsovAdj A.toFLTS 1 {q} {p} ↔
      ∃ σ : A.permGroup, ∃ d ∈ A.duplFromExclOne, σ • A.exclState = q ∧ σ • d = p := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  rw [rystsovAdj_one_singleton_iff]
  constructor
  · rintro ⟨w, hdef, hex, hdu⟩
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq A.permGroup A.exclState q
    obtain ⟨w', hdef', hex', hdu'⟩ := A.exists_word_smul_excl_dupl w σ⁻¹
    refine ⟨σ, σ⁻¹ • p, ?_, hσ, by simp⟩
    rw [mem_duplFromExclOne_iff]
    refine ⟨w', hdef'.trans hdef, ?_, ?_⟩
    · rw [hex', hex, Set.smul_set_singleton, ← hσ, inv_smul_smul]
    · rw [hdu', hdu, Set.smul_set_singleton]
  · rintro ⟨σ, d, hd, hσe, hσd⟩
    rw [mem_duplFromExclOne_iff] at hd
    obtain ⟨w, hdef, hex, hdu⟩ := hd
    obtain ⟨w', hdef', hex', hdu'⟩ := A.exists_word_smul_excl_dupl w σ
    refine ⟨w', hdef'.trans hdef, ?_, ?_⟩
    · rw [hex', hex, Set.smul_set_singleton, hσe]
    · rw [hdu', hdu, Set.smul_set_singleton, hσd]

/-- Equivalent second formulation of **Lemma 1** (`main.tex:264`):
`q → p ∈ E(Γ₁(A))` iff there is `σ ∈ G` with `σ • e = q` and `σ⁻¹ • p ∈ D₁(A)`. -/
theorem rystsovAdj_one_iff_exists_inv_mem_duplFromExclOne (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) (q p : Q) :
    rystsovAdj A.toFLTS 1 {q} {p} ↔
      ∃ σ : A.permGroup, σ • A.exclState = q ∧ σ⁻¹ • p ∈ A.duplFromExclOne := by
  rw [A.rystsovAdj_one_iff_exists_duplFromExclOne hG]
  constructor
  · rintro ⟨σ, d, hd, hσe, hσd⟩
    refine ⟨σ, hσe, ?_⟩
    rw [← hσd, inv_smul_smul]
    exact hd
  · rintro ⟨σ, hσe, hd⟩
    exact ⟨σ, σ⁻¹ • p, hd, hσe, smul_inv_smul σ p⟩

/-- Simultaneous inductive invariants for all Rystsov levels `k ≥ 1` of an almost-group automaton:
1. `rystsovVerts A.toFLTS k` is an imprimitivity system of `G` over `Q`.
2. `G` acts by digraph automorphisms on `Γ_k(A)`.
3. Every edge of `Γ_k(A)` is a new edge in `E_k(A)` (zero inherited cross-SCC edges).
4. `rystsovComp A.toFLTS k (g • q) = g • rystsovComp A.toFLTS k q`. -/
theorem rystsov_equivariance_invariants (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) :
    ∀ k : ℕ,
      IsImprimitivitySystem A.permGroup (rystsovVerts A.toFLTS (k + 1)) ∧
      (∀ (g : A.permGroup) (C D : Set Q),
        rystsovAdj A.toFLTS (k + 1) C D → rystsovAdj A.toFLTS (k + 1) (g • C) (g • D)) ∧
      (∀ C D : Set Q, rystsovAdj A.toFLTS (k + 1) C D ↔ rystsovNewEdge A.toFLTS (k + 1) C D) ∧
      (∀ (g : A.permGroup) (q : Q),
        rystsovComp A.toFLTS k (g • q) = g • rystsovComp A.toFLTS k q) := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  intro k
  induction k with
  | zero =>
    have himp : IsImprimitivitySystem A.permGroup (rystsovVerts A.toFLTS 1) := by
      refine (isImprimitivitySystem_iff).mpr ⟨isPartition_rystsovVerts A.toFLTS 1, ?_⟩
      intro g B hB
      rw [rystsovVerts_one] at hB ⊢
      obtain ⟨q, rfl⟩ := hB
      exact ⟨g • q, by simp [Set.smul_set_singleton]⟩
    have hnew : ∀ C D : Set Q, rystsovAdj A.toFLTS 1 C D ↔ rystsovNewEdge A.toFLTS 1 C D :=
      rystsovAdj_one_iff A.toFLTS
    have haut : ∀ (g : A.permGroup) (C D : Set Q),
        rystsovAdj A.toFLTS 1 C D → rystsovAdj A.toFLTS 1 (g • C) (g • D) := by
      intro g C D hCD
      rw [hnew, rystsovNewEdge_iff] at hCD ⊢
      obtain ⟨hC, hD, hne, w, hdef, hex, ⟨x, hx1, hx2⟩⟩ := hCD
      obtain ⟨w', hdef', hex', hdu'⟩ := A.exists_word_smul_excl_dupl w g
      refine ⟨himp.smul_mem g hC, himp.smul_mem g hD, ?_, w', hdef'.trans hdef, ?_, ?_⟩
      · intro heq; exact hne (by simpa using congrArg (g⁻¹ • ·) heq)
      · rw [hex']; exact Set.smul_set_mono hex
      · exact ⟨g • x, hdu' ▸ Set.smul_mem_smul_set hx1, Set.smul_mem_smul_set hx2⟩
    have hcomp : ∀ (g : A.permGroup) (q : Q),
        rystsovComp A.toFLTS 0 (g • q) = g • rystsovComp A.toFLTS 0 q := by
      intro g q
      simp [rystsovComp_zero, Set.smul_set_singleton]
    exact ⟨himp, haut, hnew, hcomp⟩
  | succ k ih =>
    obtain ⟨himp_k, haut_k, _, hcomp_k⟩ := ih
    have hreach_aut : ∀ (g : A.permGroup) (C D : Set Q),
        Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1)) C D →
          Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1)) (g • C) (g • D) := by
      intro g C D hCD
      induction hCD with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' => exact ih'.tail (haut_k g _ _ hstep)
    have hcomp_succ : ∀ (g : A.permGroup) (q : Q),
        rystsovComp A.toFLTS (k + 1) (g • q) = g • rystsovComp A.toFLTS (k + 1) q := by
      intro g q
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem, mem_rystsovComp_succ_iff, mem_rystsovComp_succ_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := hreach_aut g⁻¹ _ _ h1
        have h2' := hreach_aut g⁻¹ _ _ h2
        rw [hcomp_k g q, inv_smul_smul, ← hcomp_k g⁻¹ x] at h1' h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        have h1' := hreach_aut g _ _ h1
        have h2' := hreach_aut g _ _ h2
        rw [← hcomp_k g q, ← hcomp_k g (g⁻¹ • x), smul_inv_smul] at h1' h2'
        exact ⟨h1', h2'⟩
    have himp_succ : IsImprimitivitySystem A.permGroup (rystsovVerts A.toFLTS (k + 2)) := by
      refine (isImprimitivitySystem_iff).mpr ⟨isPartition_rystsovVerts A.toFLTS (k + 2), ?_⟩
      intro g B hB
      rw [rystsovVerts_succ_eq_range] at hB ⊢
      obtain ⟨q, rfl⟩ := hB
      exact ⟨g • q, hcomp_succ g q⟩
    -- Prove there are zero inherited edges from `Γ_{k+1}` to `Γ_{k+2}` via vertex-transitivity.
    have hno_inh : ∀ (C D : Set Q), C ∈ rystsovVerts A.toFLTS (k + 2) →
        D ∈ rystsovVerts A.toFLTS (k + 2) → C ≠ D →
        ¬ (∃ U ∈ rystsovVerts A.toFLTS (k + 1), ∃ W ∈ rystsovVerts A.toFLTS (k + 1),
            U ⊆ C ∧ W ⊆ D ∧ rystsovAdj A.toFLTS (k + 1) U W) := by
      rintro C D hC hD hne ⟨U, hU, W, hW, hUC, hWD, hUW⟩
      obtain ⟨u, hu⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
        (isPartition_rystsovVerts A.toFLTS (k + 1)).1 (h ▸ hU)
      obtain ⟨w, hw⟩ : W.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
        (isPartition_rystsovVerts A.toFLTS (k + 1)).1 (h ▸ hW)
      have hUu : U = rystsovComp A.toFLTS k u := eq_rystsovComp_of_mem hU hu
      have hWw : W = rystsovComp A.toFLTS k w := eq_rystsovComp_of_mem hW hw
      have hCu : C = rystsovComp A.toFLTS (k + 1) u := eq_rystsovComp_of_mem hC (hUC hu)
      have hDw : D = rystsovComp A.toFLTS (k + 1) w := eq_rystsovComp_of_mem hD (hWD hw)
      -- Use `G`-transitivity to find `g ∈ G` sending `U` to `W`, giving a cycle in `Γ_{k+1}`.
      obtain ⟨g, hguw⟩ := MulAction.exists_smul_eq A.permGroup u w
      have hgUW : g • U = W := by rw [hUu, ← hcomp_k g u, hguw, hWw]
      have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
      have hpos : 0 < orderOf g := hfin.orderOf_pos
      have hchain : ∀ m : ℕ, Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1))
          (g • U) (g ^ (m + 1) • U) := by
        intro m
        induction m with
        | zero => rw [pow_one]
        | succ m ihm =>
          have hstep : rystsovAdj A.toFLTS (k + 1) (g ^ (m + 1) • U) (g ^ (m + 2) • U) := by
            have h1 := haut_k (g ^ (m + 1)) U W hUW
            rw [← hgUW, ← mul_smul, ← pow_succ] at h1
            exact h1
          exact ihm.tail hstep
      have hWU : Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1)) W U := by
        have hlast := hchain (orderOf g - 1)
        rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_smul, hgUW] at hlast
        exact hlast
      have hw_in_Cu : w ∈ rystsovComp A.toFLTS (k + 1) u := by
        rw [mem_rystsovComp_succ_iff, ← hUu, ← hWw]
        exact ⟨Relation.ReflTransGen.single hUW, hWU⟩
      have hCD_eq : C = D := by
        rw [hCu, hDw]
        exact (rystsovComp_eq_of_mem hw_in_Cu).symm
      exact hne hCD_eq
    have hnew_succ : ∀ C D : Set Q,
        rystsovAdj A.toFLTS (k + 2) C D ↔ rystsovNewEdge A.toFLTS (k + 2) C D := by
      intro C D
      rw [rystsovAdj_succ_iff, rystsovNewEdge_iff]
      constructor
      · rintro ⟨hC, hD, hne, hinh | hnew⟩
        · exact (hno_inh C D hC hD hne hinh).elim
        · exact ⟨hC, hD, hne, hnew⟩
      · rintro ⟨hC, hD, hne, hnew⟩
        exact ⟨hC, hD, hne, Or.inr hnew⟩
    have haut_succ : ∀ (g : A.permGroup) (C D : Set Q),
        rystsovAdj A.toFLTS (k + 2) C D → rystsovAdj A.toFLTS (k + 2) (g • C) (g • D) := by
      intro g C D hCD
      rw [hnew_succ, rystsovNewEdge_iff] at hCD ⊢
      obtain ⟨hC, hD, hne, w, hdef, hex, ⟨x, hx1, hx2⟩⟩ := hCD
      obtain ⟨w', hdef', hex', hdu'⟩ := A.exists_word_smul_excl_dupl w g
      refine ⟨himp_succ.smul_mem g hC, himp_succ.smul_mem g hD, ?_, w', hdef'.trans hdef, ?_, ?_⟩
      · intro heq; exact hne (by simpa using congrArg (g⁻¹ • ·) heq)
      · rw [hex']; exact Set.smul_set_mono hex
      · exact ⟨g • x, hdu' ▸ Set.smul_mem_smul_set hx1, Set.smul_mem_smul_set hx2⟩
    exact ⟨himp_succ, haut_succ, hnew_succ, hcomp_succ⟩

/-- **Proposition 2** (`main.tex:446-448`): for any `k ≥ 1`, the foliages of the vertices of
`Γ_k(A)` form a system of imprimitivity of `G` over `Q`. -/
theorem isImprimitivitySystem_rystsovVerts (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) {k : ℕ} (hk : 1 ≤ k) :
    IsImprimitivitySystem A.permGroup (rystsovVerts A.toFLTS k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (A.rystsov_equivariance_invariants hG m).1

/-- In an almost-group automaton, every edge of `Γ_k(A)` (`k ≥ 1`) belongs to `E_k(A)` (zero
inherited cross-SCC edges). -/
theorem rystsovAdj_iff_rystsovNewEdge (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) {k : ℕ} (hk : 1 ≤ k) (C D : Set Q) :
    rystsovAdj A.toFLTS k C D ↔ rystsovNewEdge A.toFLTS k C D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (A.rystsov_equivariance_invariants hG m).2.2.1 C D

/-- **Lemma 2** (`\label{strongly connected is block 1}`, `main.tex:342-345`): the strongly
connected component `C_e^{[1]}` of `e` in `Γ₁(A)` is a block of imprimitivity of `G` over `Q`
containing both `e` and `dupl(a)`, hence of size at least `2`. -/
theorem isBlock_rystsovComp_one (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) :
    MulAction.IsBlock A.permGroup (rystsovComp A.toFLTS 1 A.exclState) :=
  (A.isImprimitivitySystem_rystsovVerts hG (show 1 ≤ 2 by omega)).isBlock
    (rystsovComp_mem_verts A.toFLTS 1 A.exclState)

theorem duplState_mem_rystsovComp_one (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) :
    A.duplState ∈ rystsovComp A.toFLTS 1 A.exclState := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  rw [mem_rystsovComp_succ_iff, rystsovComp_zero, rystsovComp_zero]
  have hedge : rystsovAdj A.toFLTS 1 {A.exclState} {A.duplState} := by
    rw [rystsovAdj_one_singleton_iff]
    exact ⟨[none], A.defect_defectLetter, A.exclSet_defectLetter, A.duplSet_defectLetter⟩
  have haut := (A.rystsov_equivariance_invariants hG 0).2.1
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq A.permGroup A.exclState A.duplState
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := hfin.orderOf_pos
  have hchain : ∀ m : ℕ, Relation.ReflTransGen (rystsovAdj A.toFLTS 1)
      {σ • A.exclState} {σ ^ (m + 1) • A.exclState} := by
    intro m
    induction m with
    | zero => rw [pow_one]
    | succ m ih =>
      have hstep : rystsovAdj A.toFLTS 1 {σ ^ (m + 1) • A.exclState}
          {σ ^ (m + 2) • A.exclState} := by
        have h1 := haut (σ ^ (m + 1)) {A.exclState} {A.duplState} hedge
        rw [Set.smul_set_singleton, Set.smul_set_singleton, ← hσ, ← mul_smul, ← pow_succ] at h1
        exact h1
      exact ih.tail hstep
  have hback : Relation.ReflTransGen (rystsovAdj A.toFLTS 1) {A.duplState} {A.exclState} := by
    have hlast := hchain (orderOf σ - 1)
    rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_smul, hσ] at hlast
    exact hlast
  exact ⟨Relation.ReflTransGen.single hedge, hback⟩

theorem two_le_ncard_rystsovComp_one (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) :
    2 ≤ (rystsovComp A.toFLTS 1 A.exclState).ncard := by
  have hsub : ({A.exclState, A.duplState} : Set Q) ⊆ rystsovComp A.toFLTS 1 A.exclState := by
    rintro x (rfl | rfl)
    · exact mem_rystsovComp_self A.toFLTS 1 A.exclState
    · exact A.duplState_mem_rystsovComp_one hG
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair A.exclState_ne_duplState] at hcard

/-- **Lemma 4** (`\label{strongly connected is block k}`, `main.tex:434-437`): for every `k ≥ 1`,
the foliage of `C_e^{[k]}` is a `G`-block of size at least `2` (hence non-trivial whenever
`Γ_k(A)` is not strongly connected). -/
theorem isBlock_rystsovComp (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup) (k : ℕ) :
    MulAction.IsBlock A.permGroup (rystsovComp A.toFLTS k A.exclState) :=
  (A.isImprimitivitySystem_rystsovVerts hG (Nat.succ_pos k)).isBlock
    (rystsovComp_mem_verts A.toFLTS k A.exclState)

theorem two_le_ncard_rystsovComp (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ (rystsovComp A.toFLTS k A.exclState).ncard :=
  (A.two_le_ncard_rystsovComp_one hG).trans
    (Set.ncard_le_ncard (rystsovComp_mono A.toFLTS hk A.exclState) (Set.toFinite _))

theorem isNonTrivialBlock_rystsovComp_of_not_stronglyConnected (A : AlmostPermAutomaton Q α₀)
    (hG : A.IsAlmostGroup) {k : ℕ} (hk : 1 ≤ k)
    (hnsc : ¬ IsStronglyConnectedLevel A.toFLTS k) :
    IsNonTrivialBlock A.permGroup (rystsovComp A.toFLTS k A.exclState) := by
  have : Nonempty Q := A.nonempty_state
  rw [isNonTrivialBlock_iff]
  refine ⟨⟨A.exclState, mem_rystsovComp_self A.toFLTS k A.exclState⟩,
    A.isBlock_rystsovComp hG k, ?_, ?_⟩
  · intro hsub
    have hle : (rystsovComp A.toFLTS k A.exclState).ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr hsub
    have hge := A.two_le_ncard_rystsovComp hG hk
    omega
  · intro huniv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact hnsc ((isStronglyConnectedLevel_iff_comp_eq_univ A.toFLTS m A.exclState).mpr huniv)

/-- Every directed edge `C → D` in `Γ_{k+1}(A)` of an almost-group automaton lies on a directed
cycle, so `D` reaches `C` as well. -/
theorem reflTransGen_rev_of_rystsovAdj (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    (k : ℕ) {C D : Set Q} (hCD : rystsovAdj A.toFLTS (k + 1) C D) :
    Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1)) D C := by
  have : MulAction.IsPretransitive A.permGroup Q := (A.isAlmostGroup_iff).mp hG
  have hinv := A.rystsov_equivariance_invariants hG k
  have hC := rystsovAdj_mem_left hCD
  have hD := rystsovAdj_mem_right hCD
  obtain ⟨c, hc⟩ : C.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    (isPartition_rystsovVerts A.toFLTS (k + 1)).1 (h ▸ hC)
  obtain ⟨d, hd⟩ : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    (isPartition_rystsovVerts A.toFLTS (k + 1)).1 (h ▸ hD)
  have hCc : C = rystsovComp A.toFLTS k c := eq_rystsovComp_of_mem hC hc
  have hDd : D = rystsovComp A.toFLTS k d := eq_rystsovComp_of_mem hD hd
  obtain ⟨g, hgcd⟩ := MulAction.exists_smul_eq A.permGroup c d
  have hgCD : g • C = D := by rw [hCc, ← hinv.2.2.2 g c, hgcd, hDd]
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hchain : ∀ m : ℕ, Relation.ReflTransGen (rystsovAdj A.toFLTS (k + 1))
      (g • C) (g ^ (m + 1) • C) := by
    intro m
    induction m with
    | zero => rw [pow_one]
    | succ m ihm =>
      have hstep : rystsovAdj A.toFLTS (k + 1) (g ^ (m + 1) • C) (g ^ (m + 2) • C) := by
        have h1 := hinv.2.1 (g ^ (m + 1)) C D hCD
        rw [← hgCD, ← mul_smul, ← pow_succ] at h1
        exact h1
      exact ihm.tail hstep
  have hlast := hchain (orderOf g - 1)
  rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_smul, hgCD] at hlast
  exact hlast

/-- **Lemma 3** (`\label{edges gamma k}`, `main.tex:415-419`): for every `k ≥ 1`, an edge
`Y → Z` lies in `E_{k+1}(A)` iff there exist `σ ∈ G` and `X ∈ Q_{k+1}` such that
`leaf(Y) = σ • leaf(C_e^{[k]})`, `leaf(Z) = σ • leaf(X)`, and `C_e^{[k]} → X ∈ E_{k+1}(A)`. -/
theorem rystsovNewEdge_succ_iff (A : AlmostPermAutomaton Q α₀) (hG : A.IsAlmostGroup)
    (k : ℕ) (Y Z : Set Q) :
    rystsovNewEdge A.toFLTS (k + 1) Y Z ↔
      ∃ σ : A.permGroup, ∃ X ∈ rystsovVerts A.toFLTS (k + 1),
        Y = σ • rystsovComp A.toFLTS k A.exclState ∧
        Z = σ • X ∧
        rystsovNewEdge A.toFLTS (k + 1) (rystsovComp A.toFLTS k A.exclState) X := by
  have himp := A.isImprimitivitySystem_rystsovVerts hG (Nat.succ_pos k)
  constructor
  · intro hYZ
    obtain ⟨hY, hZ, hne, w, hdef, hex, ⟨q, hqdu, hqZ⟩⟩ := (rystsovNewEdge_iff _ _ _ _).mp hYZ
    rcases word_cases_last_defectLetter w with ⟨s, rfl⟩ | ⟨u, s, rfl⟩
    · exfalso
      have hbij : Function.Bijective (wordAct A.toFLTS (s.map some)) := by
        have heq : wordAct A.toFLTS (s.map some) = A.permOfWord s := funext (A.permOfWord_apply s)
        rw [heq]; exact (A.permOfWord s).bijective
      have h0 : defect A.toFLTS (s.map some) = 0 :=
        (defect_eq_zero_iff_bijective A.toFLTS (s.map some)).mpr hbij
      omega
    · let σ : A.permGroup := ⟨A.permOfWord s, A.permOfWord_mem_permGroup s⟩
      have hfun : wordAct A.toFLTS (s.map some) = (σ : Equiv.Perm Q) :=
        funext (A.permOfWord_apply s)
      have hbij : Function.Bijective (wordAct A.toFLTS (s.map some)) := by
        rw [hfun]; exact (σ : Equiv.Perm Q).bijective
      have hdef_ua : defect A.toFLTS (u ++ [none]) = k + 1 := by
        rw [← defect_append_of_bijective A.toFLTS (u ++ [none]) (s.map some) hbij]
        exact hdef
      have hex_eq : exclSet A.toFLTS (u ++ [none] ++ s.map some) =
          σ • exclSet A.toFLTS (u ++ [none]) := by
        rw [exclSet_append_of_bijective A.toFLTS (u ++ [none]) (s.map some) hbij, hfun]
        rfl
      have hdu_eq : duplSet A.toFLTS (u ++ [none] ++ s.map some) =
          σ • duplSet A.toFLTS (u ++ [none]) := by
        rw [duplSet_append_of_bijective A.toFLTS (u ++ [none]) (s.map some) hbij, hfun]
        rfl
      have hex_sub : exclSet A.toFLTS (u ++ [none]) ⊆ σ⁻¹ • Y := by
        rw [hex_eq] at hex
        have h1 := Set.smul_set_mono (a := σ⁻¹) hex
        rwa [inv_smul_smul] at h1
      have he_in : A.exclState ∈ σ⁻¹ • Y := hex_sub (A.exclSet_concat_defectLetter_mem u)
      have hYinv_mem : σ⁻¹ • Y ∈ rystsovVerts A.toFLTS (k + 1) := himp.smul_mem σ⁻¹ hY
      have hYinv_eq : σ⁻¹ • Y = rystsovComp A.toFLTS k A.exclState :=
        eq_rystsovComp_of_mem hYinv_mem he_in
      have hY_eq : Y = σ • rystsovComp A.toFLTS k A.exclState := by
        rw [← hYinv_eq, smul_inv_smul]
      let X : Set Q := σ⁻¹ • Z
      have hX_mem : X ∈ rystsovVerts A.toFLTS (k + 1) := himp.smul_mem σ⁻¹ hZ
      have hZ_eq : Z = σ • X := by simp [X]
      have hne_CX : rystsovComp A.toFLTS k A.exclState ≠ X := by
        intro heq
        apply hne
        rw [hY_eq, hZ_eq, heq]
      have hdu_inter : (duplSet A.toFLTS (u ++ [none]) ∩ X).Nonempty := by
        refine ⟨σ⁻¹ • q, ?_, Set.smul_mem_smul_set hqZ⟩
        rw [hdu_eq] at hqdu
        have : σ⁻¹ • q ∈ σ⁻¹ • (σ • duplSet A.toFLTS (u ++ [none])) :=
          Set.smul_mem_smul_set hqdu
        rwa [inv_smul_smul] at this
      refine ⟨σ, X, hX_mem, hY_eq, hZ_eq, (rystsovNewEdge_iff _ _ _ _).mpr ?_⟩
      exact ⟨rystsovComp_mem_verts A.toFLTS k A.exclState, hX_mem, hne_CX,
        u ++ [none], hdef_ua, hYinv_eq ▸ hex_sub, hdu_inter⟩
  · rintro ⟨σ, X, _, rfl, rfl, hCX⟩
    obtain ⟨hCe, hX, hne, w, hdef, hex, ⟨q, hq1, hq2⟩⟩ := (rystsovNewEdge_iff _ _ _ _).mp hCX
    obtain ⟨w', hdef', hex', hdu'⟩ := A.exists_word_smul_excl_dupl w σ
    rw [rystsovNewEdge_iff]
    refine ⟨himp.smul_mem σ hCe, himp.smul_mem σ hX, ?_, w', hdef'.trans hdef, ?_, ?_⟩
    · intro heq; exact hne (by simpa using congrArg (σ⁻¹ • ·) heq)
    · rw [hex']; exact Set.smul_set_mono hex
    · exact ⟨σ • q, hdu' ▸ Set.smul_mem_smul_set hq1, Set.smul_mem_smul_set hq2⟩

/-- Primitive-group corollary (`main.tex:395`): if `G` is primitive over `Q`, then `Γ₁(A)` is
strongly connected and `A` is completely reachable. -/
theorem isCompletelyReachable_of_isPreprimitive (A : AlmostPermAutomaton Q α₀)
    [hprim : MulAction.IsPreprimitive A.permGroup Q] :
    IsStronglyConnectedLevel A.toFLTS 1 ∧ IsCompletelyReachable A.toFLTS := by
  have : Nonempty Q := A.nonempty_state
  have hG : A.IsAlmostGroup := (A.isAlmostGroup_iff).mpr hprim.toIsPretransitive
  have hblock := A.isBlock_rystsovComp_one hG
  have htriv := hprim.isTrivialBlock_of_isBlock hblock
  have hcard := A.two_le_ncard_rystsovComp_one hG
  have huniv : rystsovComp A.toFLTS 1 A.exclState = Set.univ := by
    rcases htriv with hsub | huniv
    · have hle : (rystsovComp A.toFLTS 1 A.exclState).ncard ≤ 1 :=
        Set.ncard_le_one_iff_subsingleton.mpr hsub
      omega
    · exact huniv
  have hsc1 : IsStronglyConnectedLevel A.toFLTS 1 :=
    (isStronglyConnectedLevel_iff_comp_eq_univ A.toFLTS 0 A.exclState).mpr huniv
  refine ⟨hsc1, (isCompletelyReachable_iff _).mpr fun P hP ↦ ?_⟩
  obtain ⟨ws, _, hact⟩ :=
    exists_product_defect_le_of_isStronglyConnectedLevel A.toFLTS le_rfl hsc1 P hP
  exact (isReachable_iff _ _).mpr ⟨ws.flatten, hact⟩

end AlmostPermAutomaton

section HoffmanTheorem

/-- Helper constructing the almost-permutation automaton `⟨Fin n, G ∪ {f}⟩` from a permutation
subgroup `G ≤ S_n` and a defect-1 transformation `f : Fin n → Fin n`. -/
def ofSubgroupAndDefectOne {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (f : Fin n → Fin n)
    (hf : (Set.range f)ᶜ.ncard = 1) : AlmostPermAutomaton (Fin n) G where
  permLetter := fun g ↦ (g : Equiv.Perm (Fin n))
  defectLetter := f
  defect_eq_one := hf

theorem permGroup_ofSubgroupAndDefectOne {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (f : Fin n → Fin n) (hf : (Set.range f)ᶜ.ncard = 1) :
    (ofSubgroupAndDefectOne G f hf).permGroup = G := by
  have hrange :
      Set.range (ofSubgroupAndDefectOne G f hf).permLetter = (G : Set (Equiv.Perm (Fin n))) := by
    ext σ
    simp [ofSubgroupAndDefectOne]
  rw [AlmostPermAutomaton.permGroup_eq_closure, hrange, Subgroup.closure_eq]

/-- Constructing an idempotent defect-1 map on `Fin n` sending `e ↦ d` and fixing all other states,
used in the converse of Hoffman–Don Theorem 3.1. -/
private def idempotentCollapse {n : ℕ} (e d : Fin n) : Fin n → Fin n :=
  fun x ↦ if x = e then d else x

private theorem idempotentCollapse_idem {n : ℕ} {e d : Fin n} :
    idempotentCollapse e d ∘ idempotentCollapse e d = idempotentCollapse e d := by
  funext x
  simp only [Function.comp_apply, idempotentCollapse]
  by_cases hx : x = e
  · subst hx
    by_cases hde : d = x <;> simp [hde]
  · simp [hx]

private theorem idempotentCollapse_compl_range {n : ℕ} {e d : Fin n} (hne : e ≠ d) :
    (Set.range (idempotentCollapse e d))ᶜ = {e} := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff, idempotentCollapse]
  constructor
  · intro h
    by_contra hye
    exact h ⟨y, by simp [hye]⟩
  · rintro rfl ⟨x, hx⟩
    split_ifs at hx with hxe
    · exact hne hx.symm
    · exact hxe hx

private theorem idempotentCollapse_defect_one {n : ℕ} {e d : Fin n} (hne : e ≠ d) :
    (Set.range (idempotentCollapse e d))ᶜ.ncard = 1 := by
  rw [idempotentCollapse_compl_range hne, Set.ncard_singleton]

private theorem idempotentCollapse_exclState {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    {e d : Fin n} (hne : e ≠ d) :
    (ofSubgroupAndDefectOne G (idempotentCollapse e d)
      (idempotentCollapse_defect_one hne)).exclState = e := by
  have h1 := (ofSubgroupAndDefectOne G (idempotentCollapse e d)
    (idempotentCollapse_defect_one hne)).compl_range_defectLetter
  change (Set.range (idempotentCollapse e d))ᶜ = _ at h1
  rw [idempotentCollapse_compl_range hne] at h1
  exact (Set.singleton_eq_singleton_iff.mp h1).symm

/-- **Theorem 1** (`\cite{hoffman2023primitive}[Theorem 3.1]`, `main.tex:149-152`, idempotent
version): a permutation group `G ≤ S_n` (`n ≥ 3`) is primitive iff for every idempotent
transformation `f : Fin n → Fin n` of defect 1, every non-empty subset of `Fin n` is reachable
in `⟨G ∪ {f}⟩`. -/
theorem hoffman_isPreprimitive_iff_idempotent_completelyReachable {n : ℕ} (hn : 3 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    MulAction.IsPreprimitive G (Fin n) ↔
      ∀ (f : Fin n → Fin n) (hf : (Set.range f)ᶜ.ncard = 1), f ∘ f = f →
        IsCompletelyReachable (ofSubgroupAndDefectOne G f hf).toFLTS := by
  constructor
  · intro hprim f hf _
    let A := ofSubgroupAndDefectOne G f hf
    have hG : A.permGroup = G := permGroup_ofSubgroupAndDefectOne G f hf
    have : MulAction.IsPreprimitive A.permGroup (Fin n) := by
      rw [hG]; exact hprim
    exact (A.isCompletelyReachable_of_isPreprimitive).2
  · intro hall
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    let A₀ := ofSubgroupAndDefectOne G (idempotentCollapse ⟨0, by omega⟩ ⟨1, by omega⟩)
      (idempotentCollapse_defect_one h01)
    have htransA₀ := A₀.isAlmostGroup_of_isCompletelyReachable
      (hall _ _ idempotentCollapse_idem)
    rw [A₀.isAlmostGroup_iff, permGroup_ofSubgroupAndDefectOne] at htransA₀
    refine @MulAction.IsPreprimitive.mk G (Fin n) _ htransA₀ ?_
    intro B hB
    by_contra hntriv
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hntriv (Or.inl (by simp [hempty]))
    have hBnt : IsNonTrivialBlock G B := by
      rw [isNonTrivialBlock_iff]
      have hnt : ¬ B.Subsingleton ∧ B ≠ Set.univ := by
        simpa [MulAction.IsTrivialBlock, not_or] using hntriv
      exact ⟨hBne, hB, hnt.1, hnt.2⟩
    have hnsub : ¬ B.Subsingleton := (isNonTrivialBlock_iff.mp hBnt).2.2.1
    rw [Set.not_subsingleton_iff] at hnsub
    obtain ⟨e, heB, d, hdB, hed⟩ := hnsub
    let A := ofSubgroupAndDefectOne G (idempotentCollapse e d) (idempotentCollapse_defect_one hed)
    have hcrA := hall (idempotentCollapse e d) (idempotentCollapse_defect_one hed)
      idempotentCollapse_idem
    have hprop1 := (A.isAlmostGroup_and_not_invariant_of_isCompletelyReachable hcrA).2
    have hGeq : A.permGroup = G := permGroup_ofSubgroupAndDefectOne G _ _
    have hBnt' : IsNonTrivialBlock A.permGroup B := by rwa [hGeq]
    have hexcl : A.exclState = e := idempotentCollapse_exclState G hed
    have hinv : IsLetterInvariant A.toFLTS none B := by
      rw [A.isLetterInvariant_none_iff]
      rintro _ ⟨x, hxB, rfl⟩
      change idempotentCollapse e d x ∈ B
      simp only [idempotentCollapse]
      split_ifs
      · exact hdB
      · exact hxB
    exact hprop1 B hBnt' (hexcl ▸ heB) hinv

/-- **Theorem 1** (`\cite{hoffman2023primitive}[Theorem 3.1]`, `main.tex:149-152`, general defect-1
version): a permutation group `G ≤ S_n` (`n ≥ 3`) is primitive iff for every transformation
`f : Fin n → Fin n` of defect 1, every non-empty subset of `Fin n` is reachable in `⟨G ∪ {f}⟩`. -/
theorem hoffman_isPreprimitive_iff_completelyReachable {n : ℕ} (hn : 3 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    MulAction.IsPreprimitive G (Fin n) ↔
      ∀ (f : Fin n → Fin n) (hf : (Set.range f)ᶜ.ncard = 1),
        IsCompletelyReachable (ofSubgroupAndDefectOne G f hf).toFLTS := by
  constructor
  · intro hprim f hf
    let A := ofSubgroupAndDefectOne G f hf
    have hG : A.permGroup = G := permGroup_ofSubgroupAndDefectOne G f hf
    have : MulAction.IsPreprimitive A.permGroup (Fin n) := by
      rw [hG]; exact hprim
    exact (A.isCompletelyReachable_of_isPreprimitive).2
  · intro hall
    exact (hoffman_isPreprimitive_iff_idempotent_completelyReachable hn G).mpr
      fun f hf _ ↦ hall f hf

end HoffmanTheorem

end RystsovAlmostGroup

end Papers.arxiv_2409_19172
