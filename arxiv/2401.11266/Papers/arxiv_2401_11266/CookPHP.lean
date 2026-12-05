module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower bounds for set-blocked
   clauses proofs", arXiv:2401.11266, https://arxiv.org/abs/2401.11266. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11266.ProofSystems
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cook's Polynomial-Size Extended Resolution Proof of `PHP_{m+1, m}`

This module provides resolution-derivation and fresh-extension helpers together with an
unconditional Lean 4 formalization of Cook's polynomial-size extended resolution (`ER`) refutation
of the unary pigeonhole principle `PHP_{m+1, m}` ([Coo76]), used in `BitPigeonholeER` to prove
polynomial-size `ER` refutations of `BPHP_n`.

## Main definitions

* `PHPGrid`: a grid of `(m + 1) × m` propositional literals on pairwise distinct variables.
* `PHPGrid.pigeonClause`, `PHPGrid.holeClause`, `PHPGrid.HasClauses`: the unary pigeonhole clauses.

## Main results

* `cook_php_er`: every `PHP_{m+1, m}` grid (`m ≥ 1`) admits an `ER` refutation with at most
  `3 * m ^ 3` extension clauses and at most `12 * m ^ 4` resolution steps.
-/

public section

namespace Papers.arxiv_2401_11266

open Cslib.Logic.PL Finset

section ResolutionHelpers

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
lemma isNontaut_of_var_inj {C : Finset (Literal V)}
    (h : ∀ l₁ ∈ C, ∀ l₂ ∈ C, l₁.1 = l₂.1 → l₁.2 = l₂.2) : IsNontaut C := by
  rw [isNontaut_iff]
  intro l hl hln
  have hb := h l hl l.negate hln rfl
  rcases l with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate] at hb

lemma isNontaut_union_disjoint_vars {A B : Finset (Literal V)}
    (hA : IsNontaut A) (hB : IsNontaut B) (hdisj : Disjoint (varsClause A) (varsClause B)) :
    IsNontaut (A ∪ B) := by
  rw [isNontaut_iff]
  intro l hl hln
  rcases mem_union.mp hl with hlA | hlB <;> rcases mem_union.mp hln with hlnA | hlnB
  · exact isNontaut_iff.mp hA l hlA hlnA
  · exact Finset.disjoint_left.mp hdisj
      (mem_varsClause.mpr ⟨l.2, hlA⟩) (mem_varsClause.mpr ⟨!l.2, hlnB⟩)
  · exact Finset.disjoint_left.mp hdisj
      (mem_varsClause.mpr ⟨!l.2, hlnA⟩) (mem_varsClause.mpr ⟨l.2, hlB⟩)
  · exact isNontaut_iff.mp hB l hlB hlnB

lemma isResStep_of_lit {Φ : ClauseSet V} {C₁ C₂ R : Finset (Literal V)} {l : Literal V}
    (hC₁ : C₁ ∈ Φ) (hC₂ : C₂ ∈ Φ) (hl₁ : l ∈ C₁) (hl₂ : l.negate ∈ C₂)
    (hnt : IsNontaut R) (hR : R = C₁.erase l ∪ C₂.erase l.negate) :
    IsResStep Φ R := by
  rcases l with ⟨v, b⟩
  cases b
  · have hEq : R = C₂.erase (v, true) ∪ C₁.erase (v, false) := by
      rw [hR, union_comm]; rfl
    exact isResStep_iff.mpr (Or.inl ⟨C₂, hC₂, C₁, hC₁, v,
      isResolvent_iff.mpr ⟨hl₂, hl₁, hEq ▸ hnt, hEq⟩⟩)
  · exact isResStep_iff.mpr (Or.inl ⟨C₁, hC₁, C₂, hC₂, v,
      isResolvent_iff.mpr ⟨hl₁, hl₂, hR ▸ hnt, hR⟩⟩)

lemma isExtensionSeq_append {Γ Λ₁ Λ₂ : ClauseSet V}
    {steps₁ steps₂ : List (V × Literal V × Literal V)}
    (h₁ : IsExtensionSeq Γ steps₁ Λ₁) (h₂ : IsExtensionSeq (Γ ∪ Λ₁) steps₂ Λ₂) :
    IsExtensionSeq Γ (steps₂ ++ steps₁) (Λ₁ ∪ Λ₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | @cons Λ₂ steps₂ x p q _ hfresh hxp hxq hpq ih =>
    rw [List.cons_append, ← union_assoc]
    have hfresh' : x ∉ varsFormula (Γ ∪ (Λ₁ ∪ Λ₂)) := by rwa [← union_assoc]
    exact .cons ih hfresh' hxp hxq hpq

lemma derive_list_collect {α : Type*} {Φ : ClauseSet V}
    (xs : List α) (f : α → Finset (Literal V))
    (hstep : ∀ a ∈ xs, ∃ cs : List (Finset (Literal V)),
      cs.length ≤ 1 ∧ IsClauseDerivation IsResStep Φ cs ∧ f a ∈ Φ ∪ cs.toFinset) :
    ∃ cs : List (Finset (Literal V)),
      cs.length ≤ xs.length ∧ IsClauseDerivation IsResStep Φ cs ∧
        ∀ a ∈ xs, f a ∈ Φ ∪ cs.toFinset := by
  induction xs with
  | nil => exact ⟨[], le_rfl, IsClauseDerivation.nil _ _, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨cs₁, hlen₁, hd₁, hmem₁⟩ := hstep a List.mem_cons_self
    obtain ⟨cs₂, hlen₂, hd₂, hmem₂⟩ := ih fun b hb => hstep b (List.mem_cons_of_mem a hb)
    have hd₂' : IsClauseDerivation IsResStep (Φ ∪ cs₁.toFinset) cs₂ :=
      hd₂.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
    refine ⟨cs₁ ++ cs₂, by simp; omega, hd₁.append hd₂', fun b hb => ?_⟩
    rw [List.toFinset_append]
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [← union_assoc]; exact mem_union_left _ hmem₁
    · rcases mem_union.mp (hmem₂ b hb') with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_union_right _ h)

lemma derive_list_bound {α : Type*} {Φ : ClauseSet V}
    (xs : List α) (B : ℕ) (P : α → ClauseSet V → Prop)
    (hmono : ∀ {Ψ₁ Ψ₂} a, Ψ₁ ⊆ Ψ₂ → P a Ψ₁ → P a Ψ₂)
    (hstep : ∀ a ∈ xs, ∃ cs : List (Finset (Literal V)),
      cs.length ≤ B ∧ IsClauseDerivation IsResStep Φ cs ∧ P a (Φ ∪ cs.toFinset)) :
    ∃ cs : List (Finset (Literal V)),
      cs.length ≤ xs.length * B ∧ IsClauseDerivation IsResStep Φ cs ∧
        ∀ a ∈ xs, P a (Φ ∪ cs.toFinset) := by
  induction xs with
  | nil => exact ⟨[], by simp, IsClauseDerivation.nil _ _, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨cs₁, hlen₁, hd₁, hP₁⟩ := hstep a List.mem_cons_self
    obtain ⟨cs₂, hlen₂, hd₂, hP₂⟩ := ih fun b hb => hstep b (List.mem_cons_of_mem a hb)
    have hd₂' : IsClauseDerivation IsResStep (Φ ∪ cs₁.toFinset) cs₂ :=
      hd₂.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
    refine ⟨cs₁ ++ cs₂, by simp only [List.length_append, List.length_cons, Nat.succ_mul]; omega,
      hd₁.append hd₂', fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · refine hmono b ?_ hP₁
      rw [List.toFinset_append, ← union_assoc]
      exact subset_union_left
    · refine hmono b ?_ (hP₂ b hb')
      rw [List.toFinset_append]
      exact union_subset_union_right subset_union_right

/-- Iterated resolution eliminating literals `f '' xs` from `S ∪ (xs.map f).toFinset` using helper
clauses `insert (f a).negate (g a)`, producing `S ∪ xs.toFinset.biUnion g` in at most `xs.length`
steps. -/
lemma derive_elim_list {α : Type*} [DecidableEq α]
    (xs : List α) {Φ : ClauseSet V} (S : Finset (Literal V))
    (f : α → Literal V) (g : α → Finset (Literal V))
    (hnd : (xs.map fun a => (f a).1).Nodup)
    (hS : ∀ a ∈ xs, (f a).1 ∉ varsClause S)
    (hg : ∀ a ∈ xs, ∀ b ∈ xs, (f a).1 ∉ varsClause (g b))
    (hnt : IsNontaut (S ∪ xs.toFinset.biUnion g))
    (hstart : S ∪ (xs.map f).toFinset ∈ Φ)
    (hhelp : ∀ a ∈ xs, insert (f a).negate (g a) ∈ Φ) :
    ∃ cs : List (Finset (Literal V)),
      cs.length ≤ xs.length ∧ IsClauseDerivation IsResStep Φ cs ∧
        S ∪ xs.toFinset.biUnion g ∈ Φ ∪ cs.toFinset := by
  induction xs generalizing Φ S with
  | nil =>
    refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_⟩
    simpa using hstart
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd_rest⟩ := hnd
    have ha_not_S : (f a).1 ∉ varsClause S := hS a List.mem_cons_self
    have ha_not_ga : (f a).1 ∉ varsClause (g a) :=
      hg a List.mem_cons_self a List.mem_cons_self
    let C₀ := S ∪ ((a :: rest).map f).toFinset
    let H₀ := insert (f a).negate (g a)
    let C₁ := (S ∪ g a) ∪ (rest.map f).toFinset
    have hfa_in_C₀ : f a ∈ C₀ := mem_union_right _ (List.mem_toFinset.mpr (by simp))
    have hfa_not_rest : f a ∉ S ∪ (rest.map f).toFinset := by
      intro hmem
      rcases mem_union.mp hmem with h | h
      · exact ha_not_S (mem_varsClause.mpr ⟨(f a).2, h⟩)
      · obtain ⟨b, hb, hfb⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact ha_not (List.mem_map.mpr ⟨b, hb, congrArg Prod.fst hfb⟩)
    have hC₀_eq : C₀ = insert (f a) (S ∪ (rest.map f).toFinset) := by
      ext l
      simp only [C₀, List.map_cons, List.toFinset_cons, mem_union, mem_insert]
      tauto
    have hC₀_erase : C₀.erase (f a) = S ∪ (rest.map f).toFinset := by
      rw [hC₀_eq, Finset.erase_insert hfa_not_rest]
    have hfan_not_ga : (f a).negate ∉ g a := fun h =>
      ha_not_ga (mem_varsClause.mpr ⟨!(f a).2, h⟩)
    have hH₀_erase : H₀.erase (f a).negate = g a := Finset.erase_insert hfan_not_ga
    have hC₁_eq : C₁ = C₀.erase (f a) ∪ H₀.erase (f a).negate := by
      rw [hC₀_erase, hH₀_erase]
      ext l; simp only [C₁, mem_union]; tauto
    have hSga_sub : S ∪ g a ⊆ S ∪ (a :: rest).toFinset.biUnion g := by
      intro l hl
      rcases mem_union.mp hl with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.mpr ⟨a, by simp, h⟩)
    have hC₁_nt : IsNontaut C₁ := by
      refine isNontaut_union_disjoint_vars (hnt.subset hSga_sub) ?_ ?_
      · refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
        obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl₁)
        obtain ⟨b₂, hb₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl₂)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb₂
        have hij : i = j := by
          have h1 : (rest.map fun b => (f b).1)[i]'(by simp only [List.length_map]; exact hi) =
              (rest.map fun b => (f b).1)[j]'(by simp only [List.length_map]; exact hj) := by
            simpa using hv
          exact (List.Nodup.getElem_inj_iff hnd_rest).mp h1
        subst hij; rfl
      · rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨b, hbv⟩ := mem_varsClause.mp hv₂
        obtain ⟨x, hx, hfx⟩ := List.mem_map.mp (List.mem_toFinset.mp hbv)
        have hv_eq : (f x).1 = v := congrArg Prod.fst hfx
        rw [← hv_eq] at hv₁
        rw [varsClause_union] at hv₁
        rcases mem_union.mp hv₁ with h | h
        · exact hS x (List.mem_cons_of_mem a hx) h
        · exact hg x (List.mem_cons_of_mem a hx) a List.mem_cons_self h
    have hstep₁ : IsResStep Φ C₁ :=
      isResStep_of_lit hstart (hhelp a List.mem_cons_self) hfa_in_C₀ (mem_insert_self _ _)
        hC₁_nt hC₁_eq
    have hgoal_eq : (S ∪ g a) ∪ rest.toFinset.biUnion g = S ∪ (a :: rest).toFinset.biUnion g := by
      ext l
      simp only [List.toFinset_cons, biUnion_insert, mem_union]
      tauto
    have hS'_not : ∀ b ∈ rest, (f b).1 ∉ varsClause (S ∪ g a) := by
      intro b hb hv
      rw [varsClause_union] at hv
      rcases mem_union.mp hv with h | h
      · exact hS b (List.mem_cons_of_mem a hb) h
      · exact hg b (List.mem_cons_of_mem a hb) a List.mem_cons_self h
    obtain ⟨cs₂, hlen₂, hd₂, hmem₂⟩ :=
      ih (Φ := Φ ∪ [C₁].toFinset) (S := S ∪ g a) hnd_rest hS'_not
        (fun b hb c hc => hg b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
        (hgoal_eq ▸ hnt) (mem_union_right _ (by simp [C₁]))
        (fun b hb => mem_union_left _ (hhelp b (List.mem_cons_of_mem a hb)))
    refine ⟨C₁ :: cs₂, by simp; omega,
      (IsClauseDerivation.singleton hstep₁).append hd₂, ?_⟩
    rw [← hgoal_eq]
    simpa [List.toFinset_cons, union_assoc] using hmem₂

end ResolutionHelpers

/-! ### Cook's `ER` Proof of the Unary Pigeonhole Principle `PHP_{m+1, m}` -/

section CookPHP

/-- A pigeonhole principle grid of `(m + 1)` pigeons and `m` holes with pairwise distinct
variables. -/
structure PHPGrid (m : ℕ) where
  /-- Literal encoding that pigeon `i` goes into hole `j`. -/
  lit : Fin (m + 1) → Fin m → Literal ℕ
  /-- Distinct entries of the grid use distinct propositional variables. -/
  var_inj : ∀ i₁ j₁ i₂ j₂, (lit i₁ j₁).1 = (lit i₂ j₂).1 → i₁ = i₂ ∧ j₁ = j₂

/-- The pigeon clause asserting pigeon `i` occupies at least one hole. -/
def PHPGrid.pigeonClause {m : ℕ} (G : PHPGrid m) (i : Fin (m + 1)) : Finset (Literal ℕ) :=
  univ.image fun j : Fin m => G.lit i j

lemma PHPGrid.mem_pigeonClause {m : ℕ} (G : PHPGrid m) {i : Fin (m + 1)} {l : Literal ℕ} :
    l ∈ G.pigeonClause i ↔ ∃ j : Fin m, G.lit i j = l := by
  simp [PHPGrid.pigeonClause]

/-- The hole clause forbidding distinct pigeons `i₁, i₂` from occupying the same hole `j`. -/
def PHPGrid.holeClause {m : ℕ} (G : PHPGrid m) (i₁ i₂ : Fin (m + 1)) (j : Fin m) :
    Finset (Literal ℕ) :=
  {(G.lit i₁ j).negate, (G.lit i₂ j).negate}

lemma PHPGrid.mem_holeClause {m : ℕ} (G : PHPGrid m) {i₁ i₂ : Fin (m + 1)} {j : Fin m}
    {l : Literal ℕ} :
    l ∈ G.holeClause i₁ i₂ j ↔ l = (G.lit i₁ j).negate ∨ l = (G.lit i₂ j).negate := by
  simp [PHPGrid.holeClause]

/-- Predicate asserting that `Φ` contains all pigeon and hole clauses of `G`. -/
def PHPGrid.HasClauses {m : ℕ} (G : PHPGrid m) (Φ : ClauseSet ℕ) : Prop :=
  (∀ i : Fin (m + 1), G.pigeonClause i ∈ Φ) ∧
  (∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → ∀ j : Fin m, G.holeClause i₁ i₂ j ∈ Φ)

lemma PHPGrid.hasClauses_iff {m : ℕ} {G : PHPGrid m} {Φ : ClauseSet ℕ} :
    G.HasClauses Φ ↔
      (∀ i : Fin (m + 1), G.pigeonClause i ∈ Φ) ∧
      (∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → ∀ j : Fin m, G.holeClause i₁ i₂ j ∈ Φ) := Iff.rfl

lemma PHPGrid.HasClauses.mono {m : ℕ} {G : PHPGrid m} {Φ Ψ : ClauseSet ℕ}
    (h : G.HasClauses Φ) (hsub : Φ ⊆ Ψ) : G.HasClauses Ψ :=
  ⟨fun i => hsub (h.1 i), fun i₁ i₂ hne j => hsub (h.2 i₁ i₂ hne j)⟩

/-- Adding a list of fresh extension steps `(x, p, q)` in order produces an `IsExtensionSeq`. -/
lemma build_fresh_extensions_rev {Φ : ClauseSet ℕ}
    (items : List (ℕ × Literal ℕ × Literal ℕ))
    (hnd : (items.map Prod.fst).Nodup)
    (hfresh : ∀ it ∈ items, it.1 ∉ varsFormula Φ)
    (hxp : ∀ it ∈ items, it.1 ≠ it.2.1.1)
    (hxq : ∀ it ∈ items, it.1 ≠ it.2.2.1)
    (hpq : ∀ it ∈ items, it.2.1 ≠ it.2.2.negate)
    (hprior : ∀ (i j : ℕ) (hi : i < items.length) (hj : j < items.length),
      j < i → items[i].1 ≠ items[j].2.1.1 ∧ items[i].1 ≠ items[j].2.2.1) :
    ∃ (steps : List (ℕ × Literal ℕ × Literal ℕ)) (Λ : ClauseSet ℕ),
      IsExtensionSeq Φ steps Λ ∧
      Λ.card ≤ 3 * items.length ∧
      (∀ it ∈ items, extensionClauses it.1 it.2.1 it.2.2 ⊆ Λ) ∧
      (∀ v ∈ varsFormula Λ,
        v ∈ (items.map Prod.fst).toFinset ∨
        ∃ it ∈ items, v = it.2.1.1 ∨ v = it.2.2.1) := by
  induction items using List.reverseRecOn with
  | nil =>
    exact ⟨[], ∅, .nil Φ, by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | append_singleton init hd ih =>
    rcases hd with ⟨x, p, q⟩
    have hnd_init : (init.map Prod.fst).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.1
    have hx_not_init : x ∉ init.map Prod.fst := by
      rw [List.map_append, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 x hmem x (by simp) rfl
    have hprior_init : ∀ (i j : ℕ) (hi : i < init.length) (hj : j < init.length),
        j < i → init[i].1 ≠ init[j].2.1.1 ∧ init[i].1 ≠ init[j].2.2.1 := by
      intro i j hi hj hji
      have h1 := hprior i j (by simp; omega) (by simp; omega) hji
      simpa [List.getElem_append_left hi, List.getElem_append_left hj] using h1
    obtain ⟨steps₁, Λ₁, hext₁, hcard₁, hsub₁, hvars₁⟩ := ih hnd_init
      (fun it hit => hfresh it (by simp [hit]))
      (fun it hit => hxp it (by simp [hit]))
      (fun it hit => hxq it (by simp [hit]))
      (fun it hit => hpq it (by simp [hit]))
      hprior_init
    have hx_not_ΦΛ : x ∉ varsFormula (Φ ∪ Λ₁) := by
      rw [varsFormula_union]
      intro hv
      rcases mem_union.mp hv with hvΦ | hvΛ
      · exact hfresh (x, p, q) (by simp) hvΦ
      · rcases hvars₁ x hvΛ with hx_in | ⟨it, hit, hveq⟩
        · exact hx_not_init (List.mem_toFinset.mp hx_in)
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hit
          have hp := hprior init.length j (by simp) (by simp; omega) hj
          simp only [List.getElem_append_right (le_refl init.length), Nat.sub_self,
            List.getElem_cons_zero, List.getElem_append_left hj] at hp
          rcases hveq with h | h
          · exact hp.1 h
          · exact hp.2 h
    have hcard_ext : (extensionClauses x p q).card ≤ 3 := by
      have heq : extensionClauses x p q =
          {{(x, false), p}, {(x, false), q}, {(x, true), p.negate, q.negate}} := by
        ext C; simp [mem_extensionClauses]
      rw [heq]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    refine ⟨(x, p, q) :: steps₁, Λ₁ ∪ extensionClauses x p q,
      .cons hext₁ hx_not_ΦΛ (hxp (x, p, q) (by simp)) (hxq (x, p, q) (by simp))
        (hpq (x, p, q) (by simp)),
      (Finset.card_union_le _ _).trans (by simp; omega),
      fun it hit => ?_, fun v hv => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hit
      rcases hit with h | rfl
      · exact (hsub₁ it h).trans subset_union_left
      · exact subset_union_right
    · rw [varsFormula_union] at hv
      rcases mem_union.mp hv with hv₁ | hv₂
      · rcases hvars₁ v hv₁ with h | ⟨it, hit, heq⟩
        · exact Or.inl (by simp [List.mem_toFinset.mp h])
        · exact Or.inr ⟨it, by simp [hit], heq⟩
      · obtain ⟨C, hC, hvC⟩ := mem_varsFormula.mp hv₂
        obtain ⟨b, hb⟩ := mem_varsClause.mp hvC
        rw [mem_extensionClauses] at hC
        rcases hC with rfl | rfl | rfl
        · simp only [mem_insert, mem_singleton] at hb
          rcases hb with h | h
          · exact Or.inl (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨(x, p, q), by simp, (congrArg Prod.fst h).symm⟩))
          · exact Or.inr ⟨(x, p, q), by simp, Or.inl (congrArg Prod.fst h)⟩
        · simp only [mem_insert, mem_singleton] at hb
          rcases hb with h | h
          · exact Or.inl (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨(x, p, q), by simp, (congrArg Prod.fst h).symm⟩))
          · exact Or.inr ⟨(x, p, q), by simp, Or.inr (congrArg Prod.fst h)⟩
        · simp only [mem_insert, mem_singleton] at hb
          rcases hb with h | h | h
          · exact Or.inl (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨(x, p, q), by simp, (congrArg Prod.fst h).symm⟩))
          · exact Or.inr ⟨(x, p, q), by simp, Or.inl (by
              simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)⟩
          · exact Or.inr ⟨(x, p, q), by simp, Or.inr (by
              simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)⟩

/-- Helper: Cook's 11-step resolution derivation of `{(b₁, true), (b₂, true)}` from the two
extension blocks and `PHP` hole clauses. -/
private lemma cook_derive_hole_clause {Φ : ClauseSet ℕ}
    {a₁ a₂ b₁ b₂ : ℕ} {e₁ e₂ f₁ f₂ g : Literal ℕ}
    (hdist : ([a₁, a₂, b₁, b₂, e₁.1, e₂.1, f₁.1, f₂.1, g.1] : List ℕ).Nodup)
    (hb₁3 : {(b₁, true), e₁, (a₁, true)} ∈ Φ)
    (hb₂3 : {(b₂, true), e₂, (a₂, true)} ∈ Φ)
    (ha₁1 : {(a₁, false), f₁} ∈ Φ)
    (ha₁2 : {(a₁, false), g} ∈ Φ)
    (ha₂1 : {(a₂, false), f₂} ∈ Φ)
    (ha₂2 : {(a₂, false), g} ∈ Φ)
    (h_e₁e₂ : {e₁.negate, e₂.negate} ∈ Φ)
    (h_e₁g : {e₁.negate, g.negate} ∈ Φ)
    (h_e₂g : {e₂.negate, g.negate} ∈ Φ)
    (h_f₁f₂ : {f₁.negate, f₂.negate} ∈ Φ) :
    ∃ cs : List (Finset (Literal ℕ)),
      cs.length ≤ 11 ∧ IsClauseDerivation IsResStep Φ cs ∧
        {(b₁, true), (b₂, true)} ∈ Φ ∪ cs.toFinset := by
  have hne : ∀ (i j : Fin 9), i ≠ j →
      ([a₁, a₂, b₁, b₂, e₁.1, e₂.1, f₁.1, f₂.1, g.1] : List ℕ)[i.val] ≠
        ([a₁, a₂, b₁, b₂, e₁.1, e₂.1, f₁.1, f₂.1, g.1] : List ℕ)[j.val] := by
    intro i j hij heq
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hdist).mp heq))
  have h_a1_a2 : a₁ ≠ a₂ := hne ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h_a1_b1 : a₁ ≠ b₁ := hne ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h_a1_b2 : a₁ ≠ b₂ := hne ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h_a1_e1 : a₁ ≠ e₁.1 := hne ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h_a1_e2 : a₁ ≠ e₂.1 := hne ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h_a1_f1 : a₁ ≠ f₁.1 := hne ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
  have h_a1_f2 : a₁ ≠ f₂.1 := hne ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
  have h_a1_g : a₁ ≠ g.1 := hne ⟨0, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_a2_b1 : a₂ ≠ b₁ := hne ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h_a2_b2 : a₂ ≠ b₂ := hne ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h_a2_e2 : a₂ ≠ e₂.1 := hne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h_a2_f2 : a₂ ≠ f₂.1 := hne ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
  have h_a2_g : a₂ ≠ g.1 := hne ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_b1_b2 : b₁ ≠ b₂ := hne ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h_b1_e1 : b₁ ≠ e₁.1 := hne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h_b1_e2 : b₁ ≠ e₂.1 := hne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h_b1_g : b₁ ≠ g.1 := hne ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_b2_e2 : b₂ ≠ e₂.1 := hne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h_b2_g : b₂ ≠ g.1 := hne ⟨3, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_e1_e2 : e₁.1 ≠ e₂.1 := hne ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h_e1_g : e₁.1 ≠ g.1 := hne ⟨4, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_e2_g : e₂.1 ≠ g.1 := hne ⟨5, by decide⟩ ⟨8, by decide⟩ (by decide)
  have h_f1_f2 : f₁.1 ≠ f₂.1 := hne ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
  let c1 : Finset (Literal ℕ) := {(b₁, true), (a₁, true), e₂.negate}
  let c2 : Finset (Literal ℕ) := {(b₁, true), (b₂, true), (a₁, true), (a₂, true)}
  let c3 : Finset (Literal ℕ) := {(b₁, true), (a₁, true), g.negate}
  let c4 : Finset (Literal ℕ) := {(b₁, true), (a₁, true), (a₂, false)}
  let c5 : Finset (Literal ℕ) := {(b₁, true), (b₂, true), (a₁, true)}
  let c6 : Finset (Literal ℕ) := {(b₂, true), (a₂, true), g.negate}
  let c7 : Finset (Literal ℕ) := {(b₂, true), (a₂, true), (a₁, false)}
  let c8 : Finset (Literal ℕ) := {(a₁, false), f₂.negate}
  let c9 : Finset (Literal ℕ) := {(a₁, false), (a₂, false)}
  let c10 : Finset (Literal ℕ) := {(b₂, true), (a₁, false)}
  let c11 : Finset (Literal ℕ) := {(b₁, true), (b₂, true)}
  have nt2 : ∀ (l₁ l₂ : Literal ℕ), l₁.1 ≠ l₂.1 → IsNontaut ({l₁, l₂} : Finset (Literal ℕ)) := by
    intro l₁ l₂ hne'
    refine isNontaut_of_var_inj fun x hx y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hxy hne'
    · exact absurd hxy.symm hne'
    · rfl
  have nt3 : ∀ (l₁ l₂ l₃ : Literal ℕ), l₁.1 ≠ l₂.1 → l₁.1 ≠ l₃.1 → l₂.1 ≠ l₃.1 →
      IsNontaut ({l₁, l₂, l₃} : Finset (Literal ℕ)) := by
    intro l₁ l₂ l₃ h12 h13 h23
    refine isNontaut_of_var_inj fun x hx y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy h12 | exact absurd hxy.symm h12 |
        exact absurd hxy h13 | exact absurd hxy.symm h13 |
        exact absurd hxy h23 | exact absurd hxy.symm h23
  have nt4 : ∀ (l₁ l₂ l₃ l₄ : Literal ℕ),
      l₁.1 ≠ l₂.1 → l₁.1 ≠ l₃.1 → l₁.1 ≠ l₄.1 → l₂.1 ≠ l₃.1 → l₂.1 ≠ l₄.1 → l₃.1 ≠ l₄.1 →
      IsNontaut ({l₁, l₂, l₃, l₄} : Finset (Literal ℕ)) := by
    intro l₁ l₂ l₃ l₄ h12 h13 h14 h23 h24 h34
    refine isNontaut_of_var_inj fun x hx y hy hxy => ?_
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hxy h12 | exact absurd hxy.symm h12 |
        exact absurd hxy h13 | exact absurd hxy.symm h13 |
        exact absurd hxy h14 | exact absurd hxy.symm h14 |
        exact absurd hxy h23 | exact absurd hxy.symm h23 |
        exact absurd hxy h24 | exact absurd hxy.symm h24 |
        exact absurd hxy h34 | exact absurd hxy.symm h34
  have ne_of_fst {x y : Literal ℕ} (h : x.1 ≠ y.1) : x ≠ y := fun heq => h (congrArg Prod.fst heq)
  let cs : List (Finset (Literal ℕ)) := [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  have hs1 : IsResStep Φ c1 := by
    refine isResStep_of_lit (l := e₁) hb₁3 h_e₁e₂ (by simp) (by simp)
      (nt3 _ _ _ h_a1_b1.symm h_b1_e2 h_a1_e2) ?_
    ext l
    simp only [c1, mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨ne_of_fst h_b1_e1, Or.inl rfl⟩
      · exact Or.inl ⟨ne_of_fst h_a1_e1, Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨ne_of_fst h_e1_e2.symm, Or.inr rfl⟩
    · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
  have hs_all : IsClauseDerivation IsResStep Φ cs := by
    rw [isClauseDerivation_iff]
    intro idx hidx
    have hidx11 : idx < 11 := hidx
    interval_cases idx
    · simpa [cs] using hs1
    · change IsResStep _ c2
      refine isResStep_of_lit (C₁ := c1) (C₂ := {(b₂, true), e₂, (a₂, true)}) (l := e₂.negate)
        (mem_union_right _ (by simp [cs])) (mem_union_left _ hb₂3)
        (by simp [c1]) (by simp [negate_negate])
        (nt4 _ _ _ _ h_b1_b2 h_a1_b1.symm h_a2_b1.symm h_a1_b2.symm h_a2_b2.symm h_a1_a2) ?_
      ext l
      simp only [c1, c2, negate_negate, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_b1_e2, Or.inl rfl⟩
        · exact Or.inr ⟨ne_of_fst h_b2_e2, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a1_e2, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨ne_of_fst h_a2_e2, Or.inr (Or.inr rfl)⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr (Or.inr rfl))
    · change IsResStep _ c3
      refine isResStep_of_lit (l := e₁)
        (mem_union_left _ hb₁3) (mem_union_left _ h_e₁g) (by simp) (by simp)
        (nt3 _ _ _ h_a1_b1.symm h_b1_g h_a1_g) ?_
      ext l
      simp only [c3, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_b1_e1, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a1_e1, Or.inr (Or.inr rfl)⟩
        · exact Or.inr ⟨ne_of_fst h_e1_g.symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
    · change IsResStep _ c4
      refine isResStep_of_lit (C₁ := c3) (C₂ := {(a₂, false), g}) (l := g.negate)
        (mem_union_right _ (by simp [cs])) (mem_union_left _ ha₂2)
        (by simp [c3]) (by simp [negate_negate])
        (nt3 _ _ _ h_a1_b1.symm h_a2_b1.symm h_a1_a2) ?_
      ext l
      simp only [c3, c4, negate_negate, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_b1_g, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a1_g, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨ne_of_fst h_a2_g, Or.inl rfl⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
    · change IsResStep _ c5
      refine isResStep_of_lit (C₁ := c2) (C₂ := c4) (l := (a₂, true))
        (mem_union_right _ (by simp [cs])) (mem_union_right _ (by simp [cs]))
        (by simp [c2]) (by simp [c4, Std.Sat.Literal.negate])
        (nt3 _ _ _ h_b1_b2 h_a1_b1.symm h_a1_b2.symm) ?_
      ext l
      simp only [c2, c4, c5, Std.Sat.Literal.negate, Bool.not_true,
        mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_a2_b1.symm, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a2_b2.symm, Or.inr (Or.inl rfl)⟩
        · exact Or.inl ⟨ne_of_fst h_a1_a2, Or.inr (Or.inr (Or.inl rfl))⟩
      · rintro (⟨hne, rfl | rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
    · change IsResStep _ c6
      refine isResStep_of_lit (l := e₂)
        (mem_union_left _ hb₂3) (mem_union_left _ h_e₂g) (by simp) (by simp)
        (nt3 _ _ _ h_a2_b2.symm h_b2_g h_a2_g) ?_
      ext l
      simp only [c6, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_b2_e2, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a2_e2, Or.inr (Or.inr rfl)⟩
        · exact Or.inr ⟨ne_of_fst h_e2_g.symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
    · change IsResStep _ c7
      refine isResStep_of_lit (C₁ := c6) (C₂ := {(a₁, false), g}) (l := g.negate)
        (mem_union_right _ (by simp [cs])) (mem_union_left _ ha₁2)
        (by simp [c6]) (by simp [negate_negate])
        (nt3 _ _ _ h_a2_b2.symm h_a1_b2.symm h_a1_a2.symm) ?_
      ext l
      simp only [c6, c7, negate_negate, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_b2_g, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a2_g, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨ne_of_fst h_a1_g, Or.inl rfl⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
    · change IsResStep _ c8
      refine isResStep_of_lit (l := f₁)
        (mem_union_left _ ha₁1) (mem_union_left _ h_f₁f₂) (by simp) (by simp)
        (nt2 _ _ h_a1_f2) ?_
      ext l
      simp only [c8, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_a1_f1, Or.inl rfl⟩
        · exact Or.inr ⟨ne_of_fst h_f1_f2.symm, Or.inr rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact absurd rfl hne
        · exact Or.inr rfl
    · change IsResStep _ c9
      refine isResStep_of_lit (C₁ := c8) (C₂ := {(a₂, false), f₂}) (l := f₂.negate)
        (mem_union_right _ (by simp [cs])) (mem_union_left _ ha₂1)
        (by simp [c8]) (by simp [negate_negate])
        (nt2 _ _ h_a1_a2) ?_
      ext l
      simp only [c8, c9, negate_negate, mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_a1_f2, Or.inl rfl⟩
        · exact Or.inr ⟨ne_of_fst h_a2_f2, Or.inl rfl⟩
      · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
        · exact absurd rfl hne
    · change IsResStep _ c10
      refine isResStep_of_lit (C₁ := c7) (C₂ := c9) (l := (a₂, true))
        (mem_union_right _ (by simp [cs])) (mem_union_right _ (by simp [cs]))
        (by simp [c7]) (by simp [c9, Std.Sat.Literal.negate])
        (nt2 _ _ h_a1_b2.symm) ?_
      ext l
      simp only [c7, c9, c10, Std.Sat.Literal.negate, Bool.not_true,
        mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_a2_b2.symm, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a1_a2, Or.inr (Or.inr rfl)⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
    · change IsResStep _ c11
      refine isResStep_of_lit (C₁ := c5) (C₂ := c10) (l := (a₁, true))
        (mem_union_right _ (by simp [cs])) (mem_union_right _ (by simp [cs]))
        (by simp [c5]) (by simp [c10, Std.Sat.Literal.negate])
        (nt2 _ _ h_b1_b2) ?_
      ext l
      simp only [c5, c10, c11, Std.Sat.Literal.negate, Bool.not_true,
        mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨ne_of_fst h_a1_b1.symm, Or.inl rfl⟩
        · exact Or.inl ⟨ne_of_fst h_a1_b2.symm, Or.inr (Or.inl rfl)⟩
      · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
        · exact absurd rfl hne
  exact ⟨cs, by simp [cs], hs_all, mem_union_right _ (by simp [cs, c11])⟩

private lemma cook_php_card_bound (n : ℕ) :
    6 * ((n + 1) * n) + 3 * n ^ 3 ≤ 3 * (n + 1) ^ 3 := by
  have h : 3 * (n + 1) ^ 3 = 6 * ((n + 1) * n) + 3 * n ^ 3 + (3 * n ^ 2 + 3 * n + 3) := by ring
  omega

private lemma cook_php_len_bound (n : ℕ) :
    (n + 1) * (3 * n + 2) + (n + 1) * ((n + 1) * n) * 11 + 12 * n ^ 4 ≤ 12 * (n + 1) ^ 4 := by
  have h : 12 * (n + 1) ^ 4 =
      (n + 1) * (3 * n + 2) + (n + 1) * ((n + 1) * n) * 11 + 12 * n ^ 4 +
        (37 * n ^ 3 + 47 * n ^ 2 + 32 * n + 10) := by ring
  omega

/-- Single inductive reduction step of Cook's `ER` proof: reduces a `PHP_{n+2, n+1}` grid (`n ≥ 1`)
to a `PHP_{n+1, n}` grid via `≤ 6 * (n + 1) * n` extension clauses and
`≤ (n + 1) * (3 * n + 2) + (n + 1)^2 * n * 11` resolution steps. -/
private lemma cook_php_step {n : ℕ} (hn1 : 1 ≤ n) (Φ : ClauseSet ℕ) (G : PHPGrid (n + 1))
    (hG : G.HasClauses Φ) :
    ∃ (steps₁ : List (ℕ × Literal ℕ × Literal ℕ)) (Λ₁ : ClauseSet ℕ)
        (cs₁ : List (Finset (Literal ℕ))) (G' : PHPGrid n),
      IsExtensionSeq Φ steps₁ Λ₁ ∧
      IsClauseDerivation IsResStep (Φ ∪ Λ₁) cs₁ ∧
      G'.HasClauses ((Φ ∪ Λ₁) ∪ cs₁.toFinset) ∧
      Λ₁.card ≤ 6 * ((n + 1) * n) ∧
      cs₁.length ≤ (n + 1) * (3 * n + 2) + (n + 1) * ((n + 1) * n) * 11 := by
  let M : ℕ := max ((varsFormula Φ).sup id)
    ((univ : Finset (Fin (n + 2) × Fin (n + 1))).sup fun p => (G.lit p.1 p.2).1) + 1
  have hM_Φ : ∀ v ∈ varsFormula Φ, v < M := fun v hv =>
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hv) (le_max_left _ _))
  have hM_G : ∀ i j, (G.lit i j).1 < M := fun i j =>
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun p : Fin (n + 2) × Fin (n + 1) =>
      (G.lit p.1 p.2).1) (mem_univ (i, j))) (le_max_right _ _))
  let lastP : Fin (n + 2) := Fin.last (n + 1)
  let lastH : Fin (n + 1) := Fin.last n
  have hcast_ne_lastP : ∀ x : Fin (n + 1), x.castSucc ≠ lastP := fun x h => by
    have hv := congrArg Fin.val h
    rw [Fin.val_castSucc, Fin.val_last] at hv
    have := x.isLt; omega
  have hcast_ne_lastH : ∀ x : Fin n, x.castSucc ≠ lastH := fun x h => by
    have hv := congrArg Fin.val h
    rw [Fin.val_castSucc, Fin.val_last] at hv
    have := x.isLt; omega
  have hcast_inj_P : ∀ {x₁ x₂ : Fin (n + 1)}, x₁.castSucc = x₂.castSucc → x₁ = x₂ := fun h =>
    Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
  have hcast_inj_H : ∀ {x₁ x₂ : Fin n}, x₁.castSucc = x₂.castSucc → x₁ = x₂ := fun h =>
    Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h)
  let aVar (i : Fin (n + 1)) (j : Fin n) : ℕ := M + 2 * (i.val * n + j.val)
  let bVar (i : Fin (n + 1)) (j : Fin n) : ℕ := M + 2 * (i.val * n + j.val) + 1
  have ha_ge : ∀ i j, M ≤ aVar i j := fun _ _ => by dsimp [aVar]; omega
  have hb_ge : ∀ i j, M ≤ bVar i j := fun _ _ => by dsimp [bVar]; omega
  have hab_inj : ∀ i₁ j₁ i₂ j₂, aVar i₁ j₁ = aVar i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ heq
    have h1 : i₁.val * n + j₁.val = i₂.val * n + j₂.val := by dsimp [aVar] at heq; omega
    have hdiv1 : (i₁.val * n + j₁.val) / n = i₁.val := by
      rw [mul_comm, Nat.mul_add_div hn1, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have hdiv2 : (i₂.val * n + j₂.val) / n = i₂.val := by
      rw [mul_comm, Nat.mul_add_div hn1, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    have hmod1 : (i₁.val * n + j₁.val) % n = j₁.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₁.isLt]
    have hmod2 : (i₂.val * n + j₂.val) % n = j₂.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₂.isLt]
    exact ⟨Fin.ext (by rw [← hdiv1, ← hdiv2, h1]), Fin.ext (by rw [← hmod1, ← hmod2, h1])⟩
  have hbb_inj : ∀ i₁ j₁ i₂ j₂, bVar i₁ j₁ = bVar i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ heq
    exact hab_inj i₁ j₁ i₂ j₂ (by dsimp [aVar, bVar] at *; omega)
  have ha_ne_b : ∀ i₁ j₁ i₂ j₂, aVar i₁ j₁ ≠ bVar i₂ j₂ := fun _ _ _ _ => by
    dsimp [aVar, bVar]; omega
  have hpairs_nd : ((List.finRange (n + 1)).flatMap fun i =>
      (List.finRange n).map fun j => (i, j)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange (n + 1)).imp fun {i₁ i₂} hne => ?_
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨_, -, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm
  let pairs := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange n).map fun j => (i, j)
  have hpairs_len : pairs.length = (n + 1) * n := by
    simp [pairs, List.length_flatMap]
  let itemsA : List (ℕ × Literal ℕ × Literal ℕ) :=
    pairs.map fun p => (aVar p.1 p.2, G.lit p.1.castSucc lastH, G.lit lastP p.2.castSucc)
  let itemsB : List (ℕ × Literal ℕ × Literal ℕ) :=
    pairs.map fun p => (bVar p.1 p.2, (G.lit p.1.castSucc p.2.castSucc).negate,
      (aVar p.1 p.2, false))
  let items := itemsA ++ itemsB
  have hitems_len : items.length = 2 * ((n + 1) * n) := by
    simp [items, itemsA, itemsB, hpairs_len]; ring
  have hitems_nd : (items.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      exact hpairs_nd.map fun p₁ p₂ h => by
        obtain ⟨h1, h2⟩ := hab_inj p₁.1 p₁.2 p₂.1 p₂.2 h
        exact Prod.ext h1 h2
    · rw [List.map_map]
      exact hpairs_nd.map fun p₁ p₂ h => by
        obtain ⟨h1, h2⟩ := hbb_inj p₁.1 p₁.2 p₂.1 p₂.2 h
        exact Prod.ext h1 h2
    · intro v hvA w hvB hvw
      subst hvw
      rw [List.map_map] at hvA hvB
      obtain ⟨p₁, -, rfl⟩ := List.mem_map.mp hvA
      obtain ⟨p₂, -, heq⟩ := List.mem_map.mp hvB
      exact ha_ne_b p₁.1 p₁.2 p₂.1 p₂.2 heq.symm
  have hitems_geM : ∀ it ∈ items, M ≤ it.1 := by
    intro it hit
    rcases List.mem_append.mp hit with h | h <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    · exact ha_ge p.1 p.2
    · exact hb_ge p.1 p.2
  have hitems_prior : ∀ (i j : ℕ) (hi : i < items.length) (hj : j < items.length),
      j < i → items[i].1 ≠ items[j].2.1.1 ∧ items[i].1 ≠ items[j].2.2.1 := by
    intro i j hi hj hji
    by_cases hjA : j < itemsA.length
    · have hj_eq : items[j] = itemsA[j] := List.getElem_append_left hjA
      obtain ⟨p, -, hp⟩ := List.mem_map.mp (hj_eq ▸ List.getElem_mem hjA : items[j] ∈ itemsA)
      have hge := hitems_geM items[i] (List.getElem_mem hi)
      have hl1 := hM_G p.1.castSucc lastH
      have hl2 := hM_G lastP p.2.castSucc
      rw [← hp]
      dsimp only
      exact ⟨by omega, by omega⟩
    · have hiB : itemsA.length ≤ i := by omega
      have hi_mem : items[i] ∈ itemsB := by
        rw [List.getElem_append_right hiB]
        exact List.getElem_mem (by simp [items] at hi; omega)
      have hj_mem : items[j] ∈ itemsB := by
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_mem (by simp [items] at hj; omega)
      obtain ⟨p₁, -, hp₁⟩ := List.mem_map.mp hi_mem
      obtain ⟨p₂, -, hp₂⟩ := List.mem_map.mp hj_mem
      rw [← hp₁, ← hp₂]
      refine ⟨?_, ?_⟩
      · have := hM_G p₂.1.castSucc p₂.2.castSucc
        have := hb_ge p₁.1 p₁.2
        dsimp [Std.Sat.Literal.negate]; omega
      · exact (ha_ne_b p₂.1 p₂.2 p₁.1 p₁.2).symm
  obtain ⟨steps₁, Λ₁, hext₁, hcard₁, hsub₁, -⟩ := build_fresh_extensions_rev items hitems_nd
    (fun it hit hΦ => by have := hM_Φ it.1 hΦ; have := hitems_geM it hit; omega)
    (fun it hit => by
      rcases List.mem_append.mp hit with h | h <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
      · have := hM_G p.1.castSucc lastH; have := ha_ge p.1 p.2; dsimp only; omega
      · have := hM_G p.1.castSucc p.2.castSucc; have := hb_ge p.1 p.2
        dsimp [Std.Sat.Literal.negate]; omega)
    (fun it hit => by
      rcases List.mem_append.mp hit with h | h <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
      · have := hM_G lastP p.2.castSucc; have := ha_ge p.1 p.2; dsimp only; omega
      · exact (ha_ne_b p.1 p.2 p.1 p.2).symm)
    (fun it hit => by
      rcases List.mem_append.mp hit with h | h <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
      · intro heq
        exact hcast_ne_lastP p.1 (G.var_inj p.1.castSucc lastH lastP p.2.castSucc
          (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst heq)).1
      · intro heq
        have h1 := congrArg Prod.fst heq
        have := hM_G p.1.castSucc p.2.castSucc
        have := ha_ge p.1 p.2
        dsimp [Std.Sat.Literal.negate] at h1; omega)
    hitems_prior
  set Φ₁ := Φ ∪ Λ₁
  have hG₁ : G.HasClauses Φ₁ := hG.mono subset_union_left
  have hpairs_mem : ∀ (i : Fin (n + 1)) (j : Fin n), (i, j) ∈ pairs := fun i j =>
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hA_in : ∀ (i : Fin (n + 1)) (j : Fin n),
      extensionClauses (aVar i j) (G.lit i.castSucc lastH) (G.lit lastP j.castSucc) ⊆ Φ₁ :=
    fun i j => (hsub₁ _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(i, j), hpairs_mem i j, rfl⟩))).trans subset_union_right
  have hB_in : ∀ (i : Fin (n + 1)) (j : Fin n),
      extensionClauses (bVar i j) (G.lit i.castSucc j.castSucc).negate (aVar i j, false) ⊆
        Φ₁ :=
    fun i j => (hsub₁ _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(i, j), hpairs_mem i j, rfl⟩))).trans subset_union_right
  let G' : PHPGrid n := { lit := fun i j => (bVar i j, false), var_inj := hbb_inj }
  have hderive_pigeon : ∀ i ∈ List.finRange (n + 1),
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ 3 * n + 2 ∧ IsClauseDerivation IsResStep Φ₁ cs ∧
          G'.pigeonClause i ∈ Φ₁ ∪ cs.toFinset := by
    intro i _
    let f_il := G.lit i.castSucc lastH
    let R1 (j : Fin n) : Finset (Literal ℕ) :=
      {(bVar i j, false), f_il.negate, (G.lit lastP j.castSucc).negate}
    have hR1_list : ∃ csR : List (Finset (Literal ℕ)),
        csR.length ≤ n ∧ IsClauseDerivation IsResStep Φ₁ csR ∧
          ∀ j : Fin n, R1 j ∈ Φ₁ ∪ csR.toFinset := by
      have h1 := derive_list_collect (List.finRange n) R1 fun j _ => by
        have ha3 : {(aVar i j, true), f_il.negate, (G.lit lastP j.castSucc).negate} ∈ Φ₁ :=
          hA_in i j (mem_extensionClauses.mpr (Or.inr (Or.inr rfl)))
        have hb2 : {(bVar i j, false), (aVar i j, false)} ∈ Φ₁ :=
          hB_in i j (mem_extensionClauses.mpr (Or.inr (Or.inl rfl)))
        have hlt1 : f_il.1 < M := hM_G i.castSucc lastH
        have hlt2 := hM_G lastP j.castSucc
        have ha_ge_ij := ha_ge i j
        have hb_ge_ij := hb_ge i j
        have hne_fl : f_il.1 ≠ (G.lit lastP j.castSucc).1 := fun h =>
          hcast_ne_lastP i (G.var_inj i.castSucc lastH lastP j.castSucc h).1
        have hntR : IsNontaut (R1 j) := by
          refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
          simp only [R1, mem_insert, mem_singleton] at hl₁ hl₂
          rcases hl₁ with rfl | rfl | rfl <;> rcases hl₂ with rfl | rfl | rfl <;>
            try rfl
          all_goals dsimp [Std.Sat.Literal.negate] at hv; omega
        have hstep : IsResStep Φ₁ (R1 j) := by
          have hne_ba : ((bVar i j, false) : Literal ℕ) ≠ (aVar i j, false) := fun h =>
            ha_ne_b i j i j (congrArg Prod.fst h).symm
          have hne_fa : f_il.negate ≠ (aVar i j, true) := fun h => by
            have := congrArg Prod.fst h; dsimp [Std.Sat.Literal.negate] at this; omega
          have hne_ga : (G.lit lastP j.castSucc).negate ≠ (aVar i j, true) := fun h => by
            have := congrArg Prod.fst h; dsimp [Std.Sat.Literal.negate] at this; omega
          refine isResStep_of_lit (l := (aVar i j, true)) ha3 hb2 (by simp)
            (by simp [Std.Sat.Literal.negate]) hntR ?_
          ext l
          simp only [R1, Std.Sat.Literal.negate, Bool.not_true, mem_union, mem_erase,
            mem_insert, mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inr ⟨hne_ba, Or.inl rfl⟩
            · exact Or.inl ⟨hne_fa, Or.inr (Or.inl rfl)⟩
            · exact Or.inl ⟨hne_ga, Or.inr (Or.inr rfl)⟩
          · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
            · exact absurd rfl hne
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl
            · exact absurd rfl hne
        exact ⟨[R1 j], le_rfl, IsClauseDerivation.singleton hstep, by simp⟩
      obtain ⟨csR, hlenR, hdR, hmemR⟩ := h1
      exact ⟨csR, by simpa using hlenR, hdR, fun j => hmemR j (List.mem_finRange j)⟩
    obtain ⟨csR, hlenR, hdR, hmemR⟩ := hR1_list
    set ΦR := Φ₁ ∪ csR.toFinset
    let S₁ : Finset (Literal ℕ) := {f_il.negate}
    let C_start₁ := S₁ ∪ ((List.finRange n).map fun j => G.lit lastP j.castSucc).toFinset
    have hstep_b : IsResStep ΦR C_start₁ := by
      have hplast : G.pigeonClause lastP ∈ ΦR := mem_union_left _ (hG₁.1 lastP)
      have hhole : G.holeClause i.castSucc lastP lastH ∈ ΦR :=
        mem_union_left _ (hG₁.2 i.castSucc lastP (hcast_ne_lastP i) lastH)
      have hnt_s1 : IsNontaut C_start₁ := by
        refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
        simp only [C_start₁, S₁, mem_union, mem_singleton, List.mem_toFinset, List.mem_map,
          List.mem_finRange, true_and] at hl₁ hl₂
        rcases hl₁ with rfl | ⟨j₁, rfl⟩ <;> rcases hl₂ with rfl | ⟨j₂, rfl⟩
        · rfl
        · exact absurd (G.var_inj i.castSucc lastH lastP j₂.castSucc hv).1 (hcast_ne_lastP i)
        · exact absurd (G.var_inj lastP j₁.castSucc i.castSucc lastH hv).1.symm
            (hcast_ne_lastP i)
        · have hj' : j₁ = j₂ := hcast_inj_H (G.var_inj lastP j₁.castSucc lastP j₂.castSucc hv).2
          subst hj'; rfl
      refine isResStep_of_lit (l := G.lit lastP lastH) hplast hhole
        (mem_image.mpr ⟨lastH, mem_univ _, rfl⟩) (by simp [PHPGrid.holeClause]) hnt_s1 ?_
      ext l
      simp only [C_start₁, S₁, PHPGrid.pigeonClause, PHPGrid.holeClause, mem_union, mem_erase,
        mem_image, mem_univ, true_and, mem_insert, mem_singleton, List.mem_toFinset,
        List.mem_map, List.mem_finRange]
      constructor
      · rintro (rfl | ⟨j, rfl⟩)
        · refine Or.inr ⟨fun h => ?_, Or.inl rfl⟩
          exact hcast_ne_lastP i (G.var_inj i.castSucc lastH lastP lastH
            (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)).1
        · refine Or.inl ⟨fun h => ?_, j.castSucc, rfl⟩
          exact hcast_ne_lastH j (G.var_inj lastP j.castSucc lastP lastH
            (congrArg Prod.fst h)).2
      · rintro (⟨hne, j, rfl⟩ | ⟨hne, rfl | rfl⟩)
        · by_cases hjl : j = lastH
          · subst hjl; exact absurd rfl hne
          · have hlt : j.val < n := by
              have := j.isLt
              have hne_val : j.val ≠ n := fun h => hjl (Fin.ext (by rwa [Fin.val_last]))
              omega
            exact Or.inr ⟨⟨j.val, hlt⟩, by congr 1⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
    set ΦR1 := ΦR ∪ [C_start₁].toFinset
    have helim1 := derive_elim_list (Φ := ΦR1) (List.finRange n) S₁
      (fun j => G.lit lastP j.castSucc)
      (fun j => {(bVar i j, false), f_il.negate})
      (by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
        intro j₁ _ j₂ _ heq
        exact hcast_inj_H (G.var_inj lastP j₁.castSucc lastP j₂.castSucc heq).2)
      (fun j _ hv => by
        obtain ⟨b, hb⟩ := mem_varsClause.mp hv
        have heq := congrArg Prod.fst (mem_singleton.mp hb)
        exact hcast_ne_lastP i (G.var_inj lastP j.castSucc i.castSucc lastH heq).1.symm)
      (fun j₁ _ j₂ _ hv => by
        obtain ⟨b, hb⟩ := mem_varsClause.mp hv
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with h | h
        · have := congrArg Prod.fst h; have := hM_G lastP j₁.castSucc
          have := hb_ge i j₂; omega
        · have heq := congrArg Prod.fst h
          exact hcast_ne_lastP i (G.var_inj lastP j₁.castSucc i.castSucc lastH heq).1.symm)
      (by
        refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
        simp only [S₁, mem_union, mem_singleton, mem_biUnion, List.mem_toFinset,
          List.mem_finRange, true_and, mem_insert] at hl₁ hl₂
        have hltf : f_il.1 < M := hM_G i.castSucc lastH
        rcases hl₁ with rfl | ⟨j₁, rfl | rfl⟩ <;> rcases hl₂ with rfl | ⟨j₂, rfl | rfl⟩ <;>
          try rfl
        · have := hb_ge i j₂; dsimp [Std.Sat.Literal.negate] at hv; omega
        · have := hb_ge i j₁; dsimp [Std.Sat.Literal.negate] at hv; omega
        · have := hb_ge i j₁; dsimp [Std.Sat.Literal.negate] at hv; omega
        · have := hb_ge i j₂; dsimp [Std.Sat.Literal.negate] at hv; omega)
      (by dsimp only [ΦR1]; exact mem_union_right _ (by simp [C_start₁]))
      (fun j _ => by
        have heq : insert (G.lit lastP j.castSucc).negate {(bVar i j, false), f_il.negate} =
            R1 j := by
          ext l; simp only [R1, mem_insert, mem_singleton]; tauto
        rw [heq]
        exact mem_union_left _ (hmemR j))
    obtain ⟨cs1, hlen1, hd1, hmem1⟩ := helim1
    have hmid_eq : S₁ ∪ (List.finRange n).toFinset.biUnion
        (fun j => {(bVar i j, false), f_il.negate}) = insert f_il.negate (G'.pigeonClause i) := by
      ext l
      simp only [S₁, PHPGrid.pigeonClause, G', mem_union, mem_singleton, mem_biUnion,
        List.mem_toFinset, List.mem_finRange, true_and, mem_insert, mem_image, mem_univ]
      constructor
      · rintro (rfl | ⟨j, rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨j, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨j, Or.inl rfl⟩
    rw [hmid_eq] at hmem1
    set ΦR2 := ΦR1 ∪ cs1.toFinset
    let C_start₂ := G'.pigeonClause i ∪
      ((List.finRange n).map fun j => G.lit i.castSucc j.castSucc).toFinset
    have hstep_d : IsResStep ΦR2 C_start₂ := by
      have hpi : G.pigeonClause i.castSucc ∈ ΦR2 :=
        mem_union_left _ (mem_union_left _ (mem_union_left _ (hG₁.1 i.castSucc)))
      have hnt_s2 : IsNontaut C_start₂ := by
        refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
        simp only [C_start₂, PHPGrid.pigeonClause, G', mem_union, mem_image, mem_univ,
          true_and, List.mem_toFinset, List.mem_map, List.mem_finRange] at hl₁ hl₂
        rcases hl₁ with ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hl₂ with ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
        · obtain ⟨-, hj⟩ := hbb_inj i j₁ i j₂ hv; subst hj; rfl
        · have := hM_G i.castSucc j₂.castSucc; have := hb_ge i j₁; dsimp at hv; omega
        · have := hM_G i.castSucc j₁.castSucc; have := hb_ge i j₂; dsimp at hv; omega
        · have hj' : j₁ = j₂ :=
            hcast_inj_H (G.var_inj i.castSucc j₁.castSucc i.castSucc j₂.castSucc hv).2
          subst hj'; rfl
      refine isResStep_of_lit (l := f_il) hpi hmem1
        (mem_image.mpr ⟨lastH, mem_univ _, rfl⟩) (mem_insert_self _ _) hnt_s2 ?_
      ext l
      simp only [C_start₂, PHPGrid.pigeonClause, G', mem_union, mem_erase, mem_image, mem_univ,
        true_and, mem_insert, List.mem_toFinset, List.mem_map, List.mem_finRange]
      constructor
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · refine Or.inr ⟨fun h => ?_, Or.inr ⟨j, rfl⟩⟩
          have h1 := congrArg Prod.fst h
          simp only [Std.Sat.Literal.negate] at h1
          have : f_il.1 < M := hM_G i.castSucc lastH
          have := hb_ge i j
          omega
        · refine Or.inl ⟨fun h => ?_, j.castSucc, rfl⟩
          exact hcast_ne_lastH j (G.var_inj i.castSucc j.castSucc i.castSucc lastH
            (congrArg Prod.fst h)).2
      · rintro (⟨hne, j, rfl⟩ | ⟨hne, rfl | ⟨j, rfl⟩⟩)
        · by_cases hjl : j = lastH
          · subst hjl; exact absurd rfl hne
          · have hlt : j.val < n := by
              have := j.isLt
              have hne_val : j.val ≠ n := fun h => hjl (Fin.ext (by rwa [Fin.val_last]))
              omega
            exact Or.inr ⟨⟨j.val, hlt⟩, by congr 1⟩
        · exact absurd rfl hne
        · exact Or.inl ⟨j, rfl⟩
    set ΦR3 := ΦR2 ∪ [C_start₂].toFinset
    have helim2 := derive_elim_list (Φ := ΦR3) (List.finRange n) (G'.pigeonClause i)
      (fun j => G.lit i.castSucc j.castSucc)
      (fun j => {(bVar i j, false)})
      (by
        rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
        intro j₁ _ j₂ _ heq
        exact hcast_inj_H (G.var_inj i.castSucc j₁.castSucc i.castSucc j₂.castSucc heq).2)
      (fun j _ hv => by
        obtain ⟨b, hb⟩ := mem_varsClause.mp hv
        obtain ⟨j', -, heq⟩ := mem_image.mp hb
        have h1 := congrArg Prod.fst heq
        dsimp only [G'] at h1
        have := hM_G i.castSucc j.castSucc
        have := hb_ge i j'
        omega)
      (fun j₁ _ j₂ _ hv => by
        obtain ⟨b, hb⟩ := mem_varsClause.mp hv
        have := congrArg Prod.fst (mem_singleton.mp hb)
        have := hM_G i.castSucc j₁.castSucc; have := hb_ge i j₂; omega)
      (by
        refine isNontaut_of_var_inj fun l₁ hl₁ l₂ hl₂ hv => ?_
        simp only [PHPGrid.pigeonClause, G', mem_union, mem_image, mem_univ, true_and,
          mem_biUnion, List.mem_toFinset, List.mem_finRange, mem_singleton] at hl₁ hl₂
        rcases hl₁ with ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases hl₂ with ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩ <;>
          rfl)
      (by dsimp only [ΦR3]; exact mem_union_right _ (by simp [C_start₂]))
      (fun j _ => by
        have hb1 : {(bVar i j, false), (G.lit i.castSucc j.castSucc).negate} ∈ Φ₁ :=
          hB_in i j (mem_extensionClauses.mpr (Or.inl rfl))
        rw [Finset.pair_comm]
        dsimp only [ΦR3, ΦR2, ΦR1, ΦR]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hb1))))
    obtain ⟨cs2, hlen2, hd2, hmem2⟩ := helim2
    have hfin_eq : G'.pigeonClause i ∪ (List.finRange n).toFinset.biUnion
        (fun j => {(bVar i j, false)}) = G'.pigeonClause i := by
      ext l
      simp only [PHPGrid.pigeonClause, G', mem_union, mem_image, mem_univ, true_and,
        mem_biUnion, List.mem_toFinset, List.mem_finRange, mem_singleton]
      constructor
      · rintro (h | ⟨j, rfl⟩)
        · exact h
        · exact ⟨j, rfl⟩
      · exact Or.inl
    rw [hfin_eq] at hmem2
    let cs_all := (((csR ++ [C_start₁]) ++ cs1) ++ [C_start₂]) ++ cs2
    have hd_all : IsClauseDerivation IsResStep Φ₁ cs_all := by
      have hdR1 : IsClauseDerivation IsResStep Φ₁ (csR ++ [C_start₁]) :=
        hdR.append (IsClauseDerivation.singleton hstep_b)
      have hdR2 : IsClauseDerivation IsResStep Φ₁ ((csR ++ [C_start₁]) ++ cs1) :=
        hdR1.append (hd1.mono_axioms (fun hsub h => h.mono hsub) (by
          intro D hD
          simp only [ΦR1, ΦR, List.toFinset_append, mem_union] at hD ⊢
          rcases hD with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)))
      have hdR3 : IsClauseDerivation IsResStep Φ₁ (((csR ++ [C_start₁]) ++ cs1) ++ [C_start₂]) :=
        hdR2.append (IsClauseDerivation.singleton (hstep_d.mono (by
          intro D hD
          simp only [ΦR2, ΦR1, ΦR, List.toFinset_append, mem_union] at hD ⊢
          rcases hD with ((h | h) | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h))))
      exact hdR3.append (hd2.mono_axioms (fun hsub h => h.mono hsub) (by
        intro D hD
        simp only [ΦR3, ΦR2, ΦR1, ΦR, List.toFinset_append, mem_union] at hD ⊢
        rcases hD with (((h | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr h)))
    refine ⟨cs_all, ?_, hd_all, ?_⟩
    · simp only [cs_all, List.length_append, List.length_singleton]
      simp only [List.length_finRange] at hlen1 hlen2
      omega
    · simp only [cs_all, ΦR3, ΦR2, ΦR1, ΦR, List.toFinset_append, mem_union] at hmem2 ⊢
      rcases hmem2 with ((((h | h) | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
  obtain ⟨csP, hlenP, hdP, hmemP⟩ := derive_list_bound (List.finRange (n + 1)) (3 * n + 2)
    (fun i Ψ => G'.pigeonClause i ∈ Ψ) (fun _ hsub h => hsub h) hderive_pigeon
  let triples := (List.finRange (n + 1)).flatMap fun i₁ =>
    (List.finRange (n + 1)).flatMap fun i₂ =>
      (List.finRange n).map fun j => (i₁, i₂, j)
  have htriples_len : triples.length = (n + 1) * ((n + 1) * n) := by
    simp [triples, List.length_flatMap]
  have hderive_hole : ∀ t ∈ triples,
      ∃ cs : List (Finset (Literal ℕ)),
        cs.length ≤ 11 ∧ IsClauseDerivation IsResStep Φ₁ cs ∧
          (t.1 ≠ t.2.1 → G'.holeClause t.1 t.2.1 t.2.2 ∈ Φ₁ ∪ cs.toFinset) := by
    rintro ⟨i₁, i₂, j⟩ _
    by_cases hne : i₁ = i₂
    · exact ⟨[], by simp, IsClauseDerivation.nil _ _, fun h => absurd hne h⟩
    · have hdist : ([aVar i₁ j, aVar i₂ j, bVar i₁ j, bVar i₂ j,
          (G.lit i₁.castSucc j.castSucc).1, (G.lit i₂.castSucc j.castSucc).1,
          (G.lit i₁.castSucc lastH).1, (G.lit i₂.castSucc lastH).1,
          (G.lit lastP j.castSucc).1] : List ℕ).Nodup := by
        have hM1 := hM_G i₁.castSucc j.castSucc
        have hM2 := hM_G i₂.castSucc j.castSucc
        have hM3 := hM_G i₁.castSucc lastH
        have hM4 := hM_G i₂.castSucc lastH
        have hM5 := hM_G lastP j.castSucc
        have ha1 := ha_ge i₁ j
        have ha2 := ha_ge i₂ j
        have hb1 := hb_ge i₁ j
        have hb2 := hb_ge i₂ j
        have h12 : (G.lit i₁.castSucc j.castSucc).1 ≠ (G.lit i₂.castSucc j.castSucc).1 :=
          fun h => hne (hcast_inj_P (G.var_inj _ _ _ _ h).1)
        have h13 : (G.lit i₁.castSucc j.castSucc).1 ≠ (G.lit i₁.castSucc lastH).1 :=
          fun h => hcast_ne_lastH j (G.var_inj _ _ _ _ h).2
        have h14 : (G.lit i₁.castSucc j.castSucc).1 ≠ (G.lit i₂.castSucc lastH).1 :=
          fun h => hne (hcast_inj_P (G.var_inj _ _ _ _ h).1)
        have h15 : (G.lit i₁.castSucc j.castSucc).1 ≠ (G.lit lastP j.castSucc).1 :=
          fun h => hcast_ne_lastP i₁ (G.var_inj _ _ _ _ h).1
        have h23 : (G.lit i₂.castSucc j.castSucc).1 ≠ (G.lit i₁.castSucc lastH).1 :=
          fun h => hne (hcast_inj_P (G.var_inj _ _ _ _ h).1).symm
        have h24 : (G.lit i₂.castSucc j.castSucc).1 ≠ (G.lit i₂.castSucc lastH).1 :=
          fun h => hcast_ne_lastH j (G.var_inj _ _ _ _ h).2
        have h25 : (G.lit i₂.castSucc j.castSucc).1 ≠ (G.lit lastP j.castSucc).1 :=
          fun h => hcast_ne_lastP i₂ (G.var_inj _ _ _ _ h).1
        have h34 : (G.lit i₁.castSucc lastH).1 ≠ (G.lit i₂.castSucc lastH).1 :=
          fun h => hne (hcast_inj_P (G.var_inj _ _ _ _ h).1)
        have h35 : (G.lit i₁.castSucc lastH).1 ≠ (G.lit lastP j.castSucc).1 :=
          fun h => hcast_ne_lastP i₁ (G.var_inj _ _ _ _ h).1
        have h45 : (G.lit i₂.castSucc lastH).1 ≠ (G.lit lastP j.castSucc).1 :=
          fun h => hcast_ne_lastP i₂ (G.var_inj _ _ _ _ h).1
        have ha12 : aVar i₁ j ≠ aVar i₂ j := fun h => hne (hab_inj i₁ j i₂ j h).1
        have hb12 : bVar i₁ j ≠ bVar i₂ j := fun h => hne (hbb_inj i₁ j i₂ j h).1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨ha12, ha_ne_b _ _ _ _, ha_ne_b _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨ha_ne_b _ _ _ _, ha_ne_b _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨hb12, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ <;> omega
      have hne_c : i₁.castSucc ≠ i₂.castSucc := fun h => hne (hcast_inj_P h)
      have hne_1l : i₁.castSucc ≠ lastP := hcast_ne_lastP i₁
      have hne_2l : i₂.castSucc ≠ lastP := hcast_ne_lastP i₂
      have hb₁3 : {(bVar i₁ j, true), G.lit i₁.castSucc j.castSucc, (aVar i₁ j, true)} ∈ Φ₁ := by
        simpa [negate_negate, Std.Sat.Literal.negate] using
          hB_in i₁ j (mem_extensionClauses.mpr (Or.inr (Or.inr rfl)))
      have hb₂3 : {(bVar i₂ j, true), G.lit i₂.castSucc j.castSucc, (aVar i₂ j, true)} ∈ Φ₁ := by
        simpa [negate_negate, Std.Sat.Literal.negate] using
          hB_in i₂ j (mem_extensionClauses.mpr (Or.inr (Or.inr rfl)))
      obtain ⟨cs, hlen, hd, hmem⟩ := cook_derive_hole_clause hdist hb₁3 hb₂3
        (hA_in i₁ j (mem_extensionClauses.mpr (Or.inl rfl)))
        (hA_in i₁ j (mem_extensionClauses.mpr (Or.inr (Or.inl rfl))))
        (hA_in i₂ j (mem_extensionClauses.mpr (Or.inl rfl)))
        (hA_in i₂ j (mem_extensionClauses.mpr (Or.inr (Or.inl rfl))))
        (hG₁.2 i₁.castSucc i₂.castSucc hne_c j.castSucc)
        (hG₁.2 i₁.castSucc lastP hne_1l j.castSucc)
        (hG₁.2 i₂.castSucc lastP hne_2l j.castSucc)
        (hG₁.2 i₁.castSucc i₂.castSucc hne_c lastH)
      exact ⟨cs, hlen, hd, fun _ => by simpa [PHPGrid.holeClause, G', Std.Sat.Literal.negate]
        using hmem⟩
  obtain ⟨csH, hlenH, hdH, hmemH⟩ := derive_list_bound triples 11
    (fun t Ψ => t.1 ≠ t.2.1 → G'.holeClause t.1 t.2.1 t.2.2 ∈ Ψ)
    (fun _ hsub h hne => hsub (h hne)) hderive_hole
  have hdH' : IsClauseDerivation IsResStep (Φ₁ ∪ csP.toFinset) csH :=
    hdH.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
  have hdPH : IsClauseDerivation IsResStep Φ₁ (csP ++ csH) := hdP.append hdH'
  have hG' : G'.HasClauses (Φ₁ ∪ (csP ++ csH).toFinset) := by
    refine ⟨fun i => ?_, fun i₁ i₂ hne j => ?_⟩
    · have hi := hmemP i (List.mem_finRange i)
      rw [List.toFinset_append, ← union_assoc]
      exact mem_union_left _ hi
    · have ht : (i₁, i₂, j) ∈ triples := List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
        List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩
      have hh := hmemH (i₁, i₂, j) ht hne
      rw [List.toFinset_append]
      rcases mem_union.mp hh with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_union_right _ h)
  refine ⟨steps₁, Λ₁, csP ++ csH, G', hext₁, hdPH, hG', ?_, ?_⟩
  · rw [hitems_len] at hcard₁; omega
  · simp only [List.length_append]
    rw [List.length_finRange] at hlenP
    rw [htriples_len] at hlenH
    omega

/-- Cook's polynomial-size `ER` refutation of any `PHP_{m+1, m}` grid (`m ≥ 1`). -/
theorem cook_php_er :
    ∀ (m : ℕ), 1 ≤ m → ∀ (Φ : ClauseSet ℕ) (G : PHPGrid m),
      G.HasClauses Φ →
      ∃ (steps : List (ℕ × Literal ℕ × Literal ℕ)) (Λ : ClauseSet ℕ)
          (cs : List (Finset (Literal ℕ))),
        IsExtensionSeq Φ steps Λ ∧
        IsClauseDerivation IsResStep (Φ ∪ Λ) cs ∧
        (∅ : Finset (Literal ℕ)) ∈ (Φ ∪ Λ) ∪ cs.toFinset ∧
        Λ.card ≤ 3 * m ^ 3 ∧
        cs.length ≤ 12 * m ^ 4 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ Φ G hG
    cases m with
    | zero =>
      let e0 := G.lit 0 0
      let e1 := G.lit 1 0
      have hne : e0.1 ≠ e1.1 := fun heq => by
        have := (G.var_inj 0 0 1 0 heq).1
        exact absurd this (by decide)
      have hp0 : {e0} ∈ Φ := by
        simpa [PHPGrid.pigeonClause, Fin.univ_succ, e0] using hG.1 0
      have hp1 : {e1} ∈ Φ := by
        simpa [PHPGrid.pigeonClause, Fin.univ_succ, e1] using hG.1 1
      have hh01 : {e0.negate, e1.negate} ∈ Φ := hG.2 0 1 (by decide) 0
      have hs1 : IsResStep Φ {e1.negate} := by
        refine isResStep_of_lit hp0 hh01 (mem_singleton_self _) (by simp)
          (isNontaut_singleton _) ?_
        ext l
        simp only [mem_union, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro rfl
          exact Or.inr ⟨fun h => hne (by simpa [Std.Sat.Literal.negate] using
            (congrArg Prod.fst h).symm), Or.inr rfl⟩
        · rintro (⟨h, rfl⟩ | ⟨h, rfl | rfl⟩)
          · exact absurd rfl h
          · exact absurd rfl h
          · rfl
      have hs2 : IsResStep (Φ ∪ [{e1.negate}].toFinset) ∅ := by
        refine isResStep_of_lit (mem_union_left _ hp1) (mem_union_right _ (by simp))
          (mem_singleton_self _) (mem_singleton_self _) isNontaut_empty ?_
        simp
      refine ⟨[], ∅, [{e1.negate}, ∅], .nil Φ, ?_, by simp, by norm_num, by norm_num⟩
      rw [union_empty]
      exact (IsClauseDerivation.singleton hs1).append (IsClauseDerivation.singleton hs2)
    | succ m' =>
      have hn1 : 1 ≤ m' + 1 := by omega
      obtain ⟨steps₁, Λ₁, cs₁, G', hext₁, hd₁, hG', hcard₁, hlen₁⟩ := cook_php_step hn1 Φ G hG
      obtain ⟨steps₂, Λ₂, cs₂, hext₂, hd₂, hbot₂, hcard₂, hlen₂⟩ :=
        ih hn1 ((Φ ∪ Λ₁) ∪ cs₁.toFinset) G' hG'
      have hext₂_on_Φ₁ : IsExtensionSeq (Φ ∪ Λ₁) steps₂ Λ₂ := by
        have hsub : Φ ∪ Λ₁ ⊆ (Φ ∪ Λ₁) ∪ cs₁.toFinset := subset_union_left
        clear hG' hd₂ hbot₂ hcard₂ hlen₂ ih hd₁ hcard₁ hlen₁
        induction hext₂ with
        | nil => exact .nil (Φ ∪ Λ₁)
        | @cons Λ steps x p q _ hfresh hxp hxq hpq ih_ext =>
          have hfresh' : x ∉ varsFormula ((Φ ∪ Λ₁) ∪ Λ) := fun hv =>
            hfresh (varsFormula_mono (union_subset_union_left hsub) hv)
          exact .cons ih_ext hfresh' hxp hxq hpq
      have hext_all : IsExtensionSeq Φ (steps₂ ++ steps₁) (Λ₁ ∪ Λ₂) :=
        isExtensionSeq_append hext₁ hext₂_on_Φ₁
      have hd₁' : IsClauseDerivation IsResStep (Φ ∪ (Λ₁ ∪ Λ₂)) cs₁ :=
        hd₁.mono_axioms (fun hsub h => h.mono hsub) (by rw [← union_assoc]; exact subset_union_left)
      have hd₂' : IsClauseDerivation IsResStep ((Φ ∪ (Λ₁ ∪ Λ₂)) ∪ cs₁.toFinset) cs₂ :=
        hd₂.mono_axioms (fun hsub h => h.mono hsub) (by
          intro C hC
          simp only [mem_union] at hC ⊢
          rcases hC with ((h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inr h)))
      have hbot_all : (∅ : Finset (Literal ℕ)) ∈
          (Φ ∪ (Λ₁ ∪ Λ₂)) ∪ (cs₁ ++ cs₂).toFinset := by
        simp only [List.toFinset_append, mem_union] at hbot₂ ⊢
        rcases hbot₂ with (((h | h) | h) | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
      refine ⟨steps₂ ++ steps₁, Λ₁ ∪ Λ₂, cs₁ ++ cs₂, hext_all, hd₁'.append hd₂',
        hbot_all, ?_, ?_⟩
      · have hc_sum : (Λ₁ ∪ Λ₂).card ≤ Λ₁.card + Λ₂.card := Finset.card_union_le _ _
        have hpoly := cook_php_card_bound (m' + 1)
        omega
      · simp only [List.length_append]
        have hpoly := cook_php_len_bound (m' + 1)
        omega

end CookPHP

end Papers.arxiv_2401_11266
