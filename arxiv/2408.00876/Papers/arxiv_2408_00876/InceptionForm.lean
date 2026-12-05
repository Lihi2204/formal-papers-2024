module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2408_00876.AugmentedPC
public import Papers.arxiv_2408_00876.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_00876.ComplexProduct
import Papers.arxiv_2408_00876.Factorization

/-!
# Bilinear Inception Form and Recurrences (Theorem 3 Preparation)

This module establishes the latent-variable equivalence combinatorics and the exact bilinear
recurrences for the InceptionPC form `∑_u (∑_w f_{C_aug}(x, u, w)) * conj(∑_w f_{C_aug}(x, u, w))`
over sub-scopes of a smooth, structured-decomposable, alternating complex PC `C`, preparing for
the quadratic-size circuit construction of Theorem 3 (`thm:tract_model`, `main.tex:338-344`).

## Main definitions

- `piInsertEquiv`, `extLat`: partial-assignment splitting and default extension on latent scopes.
- `latLe`, `latLt`: latent sum-scope subsets weakly and strictly below a scope `S`.
- `inceptionForm`: bilinear form over a latent subset `A : Finset (SumScope C)` for node pairs
  `(u₁, u₂)`.

## Main results

- `latLt_prod_decomp`: pairwise-disjoint decomposition of strict sub-scopes at a product node.
- `inceptionForm_univ_root`: identification of `inceptionForm` at `(C.root, C.root)` with
  `inceptionUnnorm C K_U K_W x`.
- `inceptionForm_sum_sum`, `inceptionForm_sum_input`, `inceptionForm_input_sum`,
  `inceptionForm_input_input`, `inceptionForm_prod_prod`: exact bottom-up recurrences driving the
  `O(|C|^2)` InceptionPC construction.
-/

public section

namespace Papers.arxiv_2408_00876

universe u

section LatentEquivs

/-- Splitting a function on `insert s A` (`s ∉ A`) into its value at `s` and its restriction to
`A`. -/
def piInsertEquiv {ι : Type*} [DecidableEq ι] {A : Finset ι} {s : ι} (hs : s ∉ A)
    (α : Type*) : (↥(insert s A) → α) ≃ α × (↥A → α) where
  toFun f := (f ⟨s, Finset.mem_insert_self s A⟩, fun a => f ⟨a.1, Finset.mem_insert_of_mem a.2⟩)
  invFun p x :=
    if h : x.1 = s then p.1
    else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv f := by
    funext ⟨x, hx⟩
    dsimp only
    by_cases h : x = s
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i a
      have hne : a.1 ≠ s := fun h => hs (h ▸ a.2)
      simp [hne]

/-- Splitting a function on a pairwise-disjoint `Finset.biUnion` into a dependent tuple of
functions on each piece. -/
private noncomputable def piBiUnionEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset κ) (F : κ → Finset ι) (hdisj : Set.PairwiseDisjoint (I : Set κ) F) (α : Type*) :
    (↥(I.biUnion F) → α) ≃ ∀ k : I, (↥(F k.1) → α) where
  toFun f k a := f ⟨a.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, a.2⟩⟩
  invFun g x :=
    let hk := Finset.mem_biUnion.mp x.2
    g ⟨Classical.choose hk, (Classical.choose_spec hk).1⟩
      ⟨x.1, (Classical.choose_spec hk).2⟩
  left_inv f := by
    funext ⟨x, hx⟩
    rfl
  right_inv g := by
    funext ⟨k, hk⟩ ⟨a, ha⟩
    dsimp only
    have hsub : ∀ {b : κ} (hb : b ∈ I) (hab : a ∈ F b), b = k →
        g ⟨b, hb⟩ ⟨a, hab⟩ = g ⟨k, hk⟩ ⟨a, ha⟩ := by
      rintro b hb hab rfl; rfl
    apply hsub
    by_contra hne
    have hspec := Classical.choose_spec
      (Finset.mem_biUnion.mp (Finset.mem_biUnion.mpr ⟨k, hk, ha⟩))
    exact Finset.disjoint_left.mp (hdisj hspec.1 hk hne) hspec.2 ha

private theorem piBiUnionEquiv_symm_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset κ) (F : κ → Finset ι) (hdisj : Set.PairwiseDisjoint (I : Set κ) F)
    (α : Type*) (g : ∀ k : I, ↥(F k.1) → α) {k : κ} (hk : k ∈ I) {a : ι} (ha : a ∈ F k)
    (hu : a ∈ I.biUnion F) :
    (piBiUnionEquiv I F hdisj α).symm g ⟨a, hu⟩ = g ⟨k, hk⟩ ⟨a, ha⟩ := by
  dsimp only [piBiUnionEquiv, Equiv.coe_fn_symm_mk]
  have hsub : ∀ {b : κ} (hb : b ∈ I) (hab : a ∈ F b), b = k →
      g ⟨b, hb⟩ ⟨a, hab⟩ = g ⟨k, hk⟩ ⟨a, ha⟩ := by
    rintro b hb hab rfl; rfl
  apply hsub
  by_contra hne
  have hspec := Classical.choose_spec (Finset.mem_biUnion.mp hu)
  exact Finset.disjoint_left.mp (hdisj hspec.1 hk hne) hspec.2 ha

private noncomputable def biUnionPiEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : Finset ι} {I : Finset κ} {F : κ → Finset ι}
    (hbiU : A = I.biUnion F) (hdisj : Set.PairwiseDisjoint (I : Set κ) F) (α : Type*) :
    (↥A → α) ≃ ∀ k : I, (↥(F k.1) → α) :=
  (Equiv.arrowCongr (Equiv.subtypeEquivRight (fun x => by rw [hbiU])) (Equiv.refl α)).trans
    (piBiUnionEquiv I F hdisj α)

private theorem biUnionPiEquiv_symm_apply {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {A : Finset ι} {I : Finset κ} {F : κ → Finset ι}
    (hbiU : A = I.biUnion F) (hdisj : Set.PairwiseDisjoint (I : Set κ) F) (α : Type*)
    (g : ∀ k : I, ↥(F k.1) → α) {k : κ} (hk : k ∈ I) {a : ι} (ha : a ∈ F k)
    (hA : a ∈ A) :
    (biUnionPiEquiv hbiU hdisj α).symm g ⟨a, hA⟩ = g ⟨k, hk⟩ ⟨a, ha⟩ := by
  change (piBiUnionEquiv I F hdisj α).symm g ⟨a, hbiU ▸ hA⟩ = g ⟨k, hk⟩ ⟨a, ha⟩
  exact piBiUnionEquiv_symm_apply I F hdisj α g hk ha (hbiU ▸ hA)

/-- Extending a partial latent assignment on `A : Finset ι` by a default value `d`. -/
def extLat {ι α : Type*} [DecidableEq ι] {A : Finset ι} (f : ↥A → α) (d : α) : ι → α :=
  fun T => if h : T ∈ A then f ⟨T, h⟩ else d

/-- Evaluation of `extLat` at an element belonging to `A`. -/
theorem extLat_apply_of_mem {ι α : Type*} [DecidableEq ι] {A : Finset ι} (f : ↥A → α) (d : α)
    {T : ι} (h : T ∈ A) : extLat f d T = f ⟨T, h⟩ := by
  simp [extLat, h]

end LatentEquivs

section InceptionForm

variable {V : Type*} [DecidableEq V] {Dom : V → Type u}

/-- Latent sum scopes `T ∈ SumScope C` with `T ⊆ S`. -/
noncomputable def latLe (C : ProbabilisticCircuit ℂ Dom) (S : Finset V) :
    Finset (SumScope C) :=
  Finset.univ.filter (fun T : SumScope C => T.1 ⊆ S)

/-- Latent sum scopes `T ∈ SumScope C` with strict inclusion `T ⊂ S`. -/
noncomputable def latLt (C : ProbabilisticCircuit ℂ Dom) (S : Finset V) :
    Finset (SumScope C) :=
  Finset.univ.filter (fun T : SumScope C => T.1 ⊂ S)

private theorem mem_latLe_iff (C : ProbabilisticCircuit ℂ Dom) (S : Finset V) (T : SumScope C) :
    T ∈ latLe C S ↔ T.1 ⊆ S := by
  simp [latLe]

private theorem mem_latLt_iff (C : ProbabilisticCircuit ℂ Dom) (S : Finset V) (T : SumScope C) :
    T ∈ latLt C S ↔ T.1 ⊂ S := by
  simp [latLt]

/-- All latent sum scopes of `C` lie below `C.scope`. -/
theorem latLe_root (C : ProbabilisticCircuit ℂ Dom) :
    latLe C C.scope = Finset.univ := by
  ext T
  simp [latLe, sumScope_subset_root C T]

/-- When `S ∈ sumScopeFinset C`, `latLe C S` splits cleanly as `insert ⟨S, hS⟩ (latLt C S)`. -/
theorem latLe_eq_insert_latLt (C : ProbabilisticCircuit ℂ Dom) (S : Finset V)
    (hS : S ∈ sumScopeFinset C) :
    latLe C S = insert ⟨S, hS⟩ (latLt C S) ∧ (⟨S, hS⟩ : SumScope C) ∉ latLt C S := by
  refine ⟨?_, by simp [latLt]⟩
  ext T
  simp only [mem_latLe_iff, Finset.mem_insert, mem_latLt_iff]
  constructor
  · intro hsub
    by_cases heq : T.1 = S
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
  · rintro (rfl | hss)
    · exact Finset.Subset.refl _
    · exact le_of_lt hss

/-- When `S ∉ sumScopeFinset C`, `latLe C S` coincides with `latLt C S`. -/
theorem latLe_eq_latLt_of_notMem (C : ProbabilisticCircuit ℂ Dom) (S : Finset V)
    (hS : S ∉ sumScopeFinset C) :
    latLe C S = latLt C S := by
  ext T
  simp only [mem_latLe_iff, mem_latLt_iff]
  constructor
  · intro hsub
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hS (heq ▸ T.2)⟩
  · exact le_of_lt

/-- No latent sum scope is strictly contained in a singleton scope. -/
theorem latLt_eq_empty_of_card_one (C : ProbabilisticCircuit ℂ Dom)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (S : Finset V) (hcard : S.card = 1) :
    latLt C S = ∅ := by
  ext T
  simp only [mem_latLt_iff, Finset.notMem_empty, iff_false]
  intro hss
  have hlt := Finset.card_lt_card hss
  have hpos := Finset.card_pos.mpr (sumScope_nonempty C hproper hne_in T)
  omega

/-- Every reachable product node has strictly smaller child scopes than itself. -/
private theorem prod_child_scope_ssub (C : ProbabilisticCircuit ℂ Dom)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    {p : Fin C.numNodes} {cs : List (Fin p.1)} (hrp : C.IsReachable p) (hn : C.nodes p = .prod cs)
    {c : Fin p.1} (hc : c ∈ cs) :
    C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊂ C.scopeNode p := by
  have hsub : C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ C.scopeNode p :=
    C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  have hlen : 2 ≤ cs.length :=
    (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).2 p cs hn
  have hpw := hdec.apply hn
  obtain ⟨c', hc', hdisj⟩ : ∃ c' ∈ cs,
      Disjoint (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩)
        (C.scopeNode ⟨c'.1, lt_trans c'.2 p.2⟩) := by
    cases cs with
    | nil => simp at hlen
    | cons a tail =>
      cases tail with
      | nil => simp at hlen
      | cons b rest =>
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp hc with rfl | hc_tail
        · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hpw.1 b List.mem_cons_self⟩
        · exact ⟨a, List.mem_cons_self, (hpw.1 c hc_tail).symm⟩
  have hsub' : C.scopeNode ⟨c'.1, lt_trans c'.2 p.2⟩ ⊆ C.scopeNode p :=
    C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨c', hc', rfl⟩)
  rw [← heq] at hsub'
  have hrc' : C.IsReachable ⟨c'.1, lt_trans c'.2 p.2⟩ :=
    C.isReachable_tail hrp ((C.isChild_prod_iff hn).mpr ⟨c', hc', rfl⟩)
  obtain ⟨v, hv⟩ := reachable_scopeNode_nonempty C hproper hne_in _ hrc'
  exact Finset.disjoint_left.mp hdisj (hsub' hv) hv

/-- A reachable product node has scope cardinality at least `2`. -/
private theorem prod_scope_card_ge_two (C : ProbabilisticCircuit ℂ Dom)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    {p : Fin C.numNodes} {cs : List (Fin p.1)} (hrp : C.IsReachable p) (hn : C.nodes p = .prod cs) :
    2 ≤ (C.scopeNode p).card := by
  have hlen : 2 ≤ cs.length :=
    (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).2 p cs hn
  cases cs with
  | nil => simp at hlen
  | cons a tail =>
    cases tail with
    | nil => simp at hlen
    | cons b rest =>
      have hpw := hdec.apply hn
      rw [List.pairwise_cons] at hpw
      have hdisj := hpw.1 b List.mem_cons_self
      have ha_sub : C.scopeNode ⟨a.1, lt_trans a.2 p.2⟩ ⊆ C.scopeNode p :=
        C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨a, List.mem_cons_self, rfl⟩)
      have hb_sub : C.scopeNode ⟨b.1, lt_trans b.2 p.2⟩ ⊆ C.scopeNode p :=
        C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr
          ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      have hra : C.IsReachable ⟨a.1, lt_trans a.2 p.2⟩ :=
        C.isReachable_tail hrp ((C.isChild_prod_iff hn).mpr ⟨a, List.mem_cons_self, rfl⟩)
      have hrb : C.IsReachable ⟨b.1, lt_trans b.2 p.2⟩ :=
        C.isReachable_tail hrp ((C.isChild_prod_iff hn).mpr
          ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
      have hca : 1 ≤ (C.scopeNode ⟨a.1, lt_trans a.2 p.2⟩).card :=
        Finset.card_pos.mpr (reachable_scopeNode_nonempty C hproper hne_in _ hra)
      have hcb : 1 ≤ (C.scopeNode ⟨b.1, lt_trans b.2 p.2⟩).card :=
        Finset.card_pos.mpr (reachable_scopeNode_nonempty C hproper hne_in _ hrb)
      have hunion : (C.scopeNode ⟨a.1, lt_trans a.2 p.2⟩ ∪
          C.scopeNode ⟨b.1, lt_trans b.2 p.2⟩).card ≤ (C.scopeNode p).card :=
        Finset.card_le_card (Finset.union_subset ha_sub hb_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hunion
      omega

/-- A reachable product node cannot share a scope with a reachable univariate input node. -/
theorem prod_ne_input_scope (C : ProbabilisticCircuit ℂ Dom)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    {p i : Fin C.numNodes} {cs : List (Fin p.1)} {sc : Finset V} {fn : (∀ v : sc, Dom v.1) → ℂ}
    (hrp : C.IsReachable p) (hnp : C.nodes p = .prod cs) (hni : C.nodes i = .input sc fn) :
    C.scopeNode p ≠ C.scopeNode i := by
  have hne_in : ∀ j sc' fn', C.IsReachable j → C.nodes j = .input sc' fn' → sc'.Nonempty :=
    fun j sc' fn' _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  intro heq
  have hge := prod_scope_card_ge_two C hdec hproper hne_in hrp hnp
  rw [heq, C.scopeNode_input i sc fn hni, huniv.apply hni] at hge
  omega

/-- If `C.root` is a product node, then `C.scope ∉ sumScopeFinset C`. -/
theorem root_scope_notMem_sumScope_of_prod (C : ProbabilisticCircuit ℂ Dom)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    {cs : List (Fin C.root.1)} (hn : C.nodes C.root = .prod cs) :
    C.scope ∉ sumScopeFinset C := by
  intro hmem
  rcases mem_sumScopeFinset_iff.mp hmem with ⟨s, hrs, ⟨cs_s, hns⟩, hs_eq⟩
  rw [ProbabilisticCircuit.isReachable_iff] at hrs
  cases hrs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [hn] at hns; cases hns
  | @head a b hab hbs _ =>
    rcases (C.isChild_prod_iff hn).mp hab with ⟨c, hc, hcb⟩
    have hbeq : b = ⟨c.1, lt_trans c.2 C.root.2⟩ := Fin.ext hcb.symm
    have hsub1 : C.scopeNode s ⊆ C.scopeNode b :=
      C.scopeNode_subset_of_isReachableFrom (ProbabilisticCircuit.isReachableFrom_iff.mpr hbs)
    have hss2 : C.scopeNode b ⊂ C.scope := by
      rw [ProbabilisticCircuit.scope_eq_scopeNode_root, hbeq]
      exact prod_child_scope_ssub C hdec hproper hne_in C.isReachable_root hn hc
    have hss : C.scopeNode s ⊂ C.scope := lt_of_le_of_lt hsub1 hss2
    rw [hs_eq] at hss
    exact lt_irrefl _ hss

/-- Decomposition of `latLt C (C.scopeNode p)` into the pairwise-disjoint `biUnion` of
`latLe C (C.scopeNode c)` over the children `c ∈ cs` of a reachable product node `p`. -/
theorem latLt_prod_decomp (C : ProbabilisticCircuit ℂ Dom)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    {p : Fin C.numNodes} {cs : List (Fin p.1)} (hrp : C.IsReachable p) (hn : C.nodes p = .prod cs) :
    latLt C (C.scopeNode p) =
      cs.toFinset.biUnion (fun c => latLe C (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩)) ∧
    Set.PairwiseDisjoint (cs.toFinset : Set (Fin p.1))
      (fun c => latLe C (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩)) := by
  constructor
  · ext T
    simp only [mem_latLt_iff, Finset.mem_biUnion, List.mem_toFinset, mem_latLe_iff]
    constructor
    · intro hss
      rcases mem_sumScopeFinset_iff.mp T.2 with ⟨s, hrs, _, hTs⟩
      rcases C.strong_laminar hstruct hrs hrp hn with hsub | hdisj | ⟨c, hc, hsc⟩
      · rw [hTs] at hsub; exact ((not_le_of_gt hss) hsub).elim
      · rw [hTs] at hdisj
        obtain ⟨v, hv⟩ := sumScope_nonempty C hproper hne_in T
        exact (Finset.disjoint_left.mp hdisj (hss.1 hv) hv).elim
      · rw [hTs] at hsc; exact ⟨c, hc, hsc⟩
    · rintro ⟨c, hc, hsub⟩
      exact lt_of_le_of_lt hsub
        (prod_child_scope_ssub C hstruct.decomposable hproper hne_in hrp hn hc)
  · intro c₁ hc₁ c₂ hc₂ hne
    have hpw := hstruct.decomposable.apply hn
    have hdisj_sc : Disjoint (C.scopeNode ⟨c₁.1, lt_trans c₁.2 p.2⟩)
        (C.scopeNode ⟨c₂.1, lt_trans c₂.2 p.2⟩) := by
      have hmem₁ : c₁ ∈ cs := List.mem_toFinset.mp hc₁
      have hmem₂ : c₂ ∈ cs := List.mem_toFinset.mp hc₂
      have haux : ∀ l : List (Fin p.1),
          l.Pairwise (fun a b => Disjoint (C.scopeNode ⟨a.1, lt_trans a.2 p.2⟩)
            (C.scopeNode ⟨b.1, lt_trans b.2 p.2⟩)) →
          ∀ a ∈ l, ∀ b ∈ l, a ≠ b →
            Disjoint (C.scopeNode ⟨a.1, lt_trans a.2 p.2⟩)
              (C.scopeNode ⟨b.1, lt_trans b.2 p.2⟩) := by
        intro l hl
        induction l with
        | nil => intro a ha; simp at ha
        | cons x xs ih =>
          rw [List.pairwise_cons] at hl
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;>
            rcases List.mem_cons.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hl.1 b hb'
          · exact (hl.1 a ha').symm
          · exact ih hl.2 a ha' b hb' hab
      exact haux cs hpw c₁ hmem₁ c₂ hmem₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rw [mem_latLe_iff] at hT₁ hT₂
    obtain ⟨v, hv⟩ := sumScope_nonempty C hproper hne_in T
    exact Finset.disjoint_left.mp hdisj_sc (hT₁ hv) (hT₂ hv)

/-- Bilinear Inception form over a latent subset `A : Finset (SumScope C)` for a pair of nodes
`(u₁, u₂)`. -/
noncomputable def inceptionForm (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (A : Finset (SumScope C)) (u₁ u₂ : Fin C.numNodes) (x : ∀ v : V, Dom v) : ℂ :=
  ∑ uA : ↥A → Fin K_U,
    (∑ wA : ↥A → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u₁)) *
    starRingEnd ℂ (∑ wA : ↥A → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u₂))

/-- At `(C.root, C.root)` over `Finset.univ`, `inceptionForm` equals `inceptionUnnorm`. -/
theorem inceptionForm_univ_root (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W) (x : ∀ v : V, Dom v) :
    inceptionForm C K_U K_W hKU hKW Finset.univ C.root C.root x =
      ((inceptionUnnorm C K_U K_W x : ℝ) : ℂ) := by
  unfold inceptionForm
  rw [inceptionUnnorm_eq, Complex.ofReal_sum]
  let eU : (↥(Finset.univ : Finset (SumScope C)) → Fin K_U) ≃ (SumScope C → Fin K_U) :=
    { toFun := fun f T => f ⟨T, Finset.mem_univ T⟩
      invFun := fun g a => g a.1
      left_inv := fun f => by funext ⟨T, hT⟩; rfl
      right_inv := fun g => rfl }
  let eW : (↥(Finset.univ : Finset (SumScope C)) → Fin K_W) ≃ (SumScope C → Fin K_W) :=
    { toFun := fun f T => f ⟨T, Finset.mem_univ T⟩
      invFun := fun g a => g a.1
      left_inv := fun f => by funext ⟨T, hT⟩; rfl
      right_inv := fun g => rfl }
  refine Fintype.sum_equiv eU _ _ (fun uA => ?_)
  have hinner :
      (∑ wA : ↥(Finset.univ : Finset (SumScope C)) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W C.root)) =
      ∑ wA : SumScope C → Fin K_W,
        (augmentedCircuit C K_U K_W).eval (augAssign C x (eU uA) wA) := by
    refine Fintype.sum_equiv eW _ _ (fun wA => ?_)
    rw [ProbabilisticCircuit.eval_eq_evalNode_root, ← augOrigIdx_root]
    have hu_eq : extLat uA ⟨0, hKU⟩ = eU uA := by
      funext T; exact extLat_apply_of_mem uA ⟨0, hKU⟩ (Finset.mem_univ T)
    have hw_eq : extLat wA ⟨0, hKW⟩ = eW wA := by
      funext T; exact extLat_apply_of_mem wA ⟨0, hKW⟩ (Finset.mem_univ T)
    rw [hu_eq, hw_eq]
  rw [hinner, Complex.mul_conj', Complex.ofReal_pow]

/-- Congruence lemma: if `u` is reachable and the extended partial assignments agree on all
relevant latent sum scopes beneath `u`, then `augmentedCircuit.evalNode` agrees at `u`. -/
private theorem augEval_extLat_congr (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hdec : C.IsDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (u : Fin C.numNodes) (hru : C.IsReachable u) (x : ∀ v : V, Dom v)
    {AU AW BU BW : Finset (SumScope C)}
    {uA : ↥AU → Fin K_U} {wA : ↥AW → Fin K_W}
    {uB : ↥BU → Fin K_U} {wB : ↥BW → Fin K_W}
    (hsubU : ∀ T : SumScope C, T.1 ⊆ C.scopeNode u →
      ((∀ cs, C.nodes u ≠ .sum cs) → T.1 ⊂ C.scopeNode u) →
      ∃ (hA : T ∈ AU) (hB : T ∈ BU), uA ⟨T, hA⟩ = uB ⟨T, hB⟩)
    (hsubW : ∀ T : SumScope C, T.1 ⊆ C.scopeNode u →
      ((∀ cs, C.nodes u ≠ .sum cs) → T.1 ⊂ C.scopeNode u) →
      ∃ (hA : T ∈ AW) (hB : T ∈ BW), wA ⟨T, hA⟩ = wB ⟨T, hB⟩) :
    (augmentedCircuit C K_U K_W).evalNode
      (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u) =
    (augmentedCircuit C K_U K_W).evalNode
      (augAssign C x (extLat uB ⟨0, hKU⟩) (extLat wB ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u) := by
  apply augmentedCircuit_evalNode_congr C K_U K_W hKU hKW hdec hproper hne_in hdeg u hru
    (fun _ _ => rfl)
  · intro T hT hns
    obtain ⟨hA, hB, hu⟩ := hsubU T hT hns
    simp [extLat, hA, hB, hu]
  · intro T hT hns
    obtain ⟨hA, hB, hw⟩ := hsubW T hT hns
    simp [extLat, hA, hB, hw]

/-- Helper evaluating a sum over `insert S A` by splitting off `S ∉ A` when node `u` is a sum node
of scope `S` and `latLt C S ⊆ A`. -/
theorem sum_w_insert_sum (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u : Fin C.numNodes} {cs : List (ℂ × Fin u.1)} (hru : C.IsReachable u)
    (hn : C.nodes u = .sum cs) (x : ∀ v : V, Dom v)
    (iU : Fin K_U) (uRest : ↥(latLt C (C.scopeNode u)) → Fin K_U) :
    let hS : C.scopeNode u ∈ sumScopeFinset C := mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩
    let S : SumScope C := ⟨C.scopeNode u, hS⟩
    let hnot : S ∉ latLt C (C.scopeNode u) := (latLe_eq_insert_latLt C _ hS).2
    let uFull : ↥(insert S (latLt C (C.scopeNode u))) → Fin K_U :=
      (piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)
    have hlen : cs.length = K_U * K_W := hdeg.apply hru hn
    (∑ wFull : ↥(insert S (latLt C (C.scopeNode u))) → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uFull ⟨0, hKU⟩) (extLat wFull ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u)) =
    ∑ jW : Fin K_W,
      let t0 : Fin (K_U * K_W) := ⟨iU.1 * K_W + jW.1, by
        have h1 : (iU.1 + 1) * K_W ≤ K_U * K_W := Nat.mul_le_mul_right K_W iU.2
        linarith [jW.2]⟩
      let c : Fin C.numNodes := ⟨(cs[t0.1]'(by have := t0.2; omega)).2.1,
        lt_trans (cs[t0.1]'(by have := t0.2; omega)).2.2 u.2⟩
      (cs[t0.1]'(by have := t0.2; omega)).1 *
        ∑ wRest : ↥(latLt C (C.scopeNode u)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W c) := by
  intro hS S hnot uFull hlen
  refine (Fintype.sum_equiv (piInsertEquiv hnot (Fin K_W)) _
    (fun p =>
      let t0 : Fin (K_U * K_W) := ⟨iU.1 * K_W + p.1.1, by
        have h1 : (iU.1 + 1) * K_W ≤ K_U * K_W := Nat.mul_le_mul_right K_W iU.2
        linarith [p.1.2]⟩
      let c : Fin C.numNodes := ⟨(cs[t0.1]'(by have := t0.2; omega)).2.1,
        lt_trans (cs[t0.1]'(by have := t0.2; omega)).2.2 u.2⟩
      (cs[t0.1]'(by have := t0.2; omega)).1 *
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat p.2 ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W c)) ?_).trans ?_
  · intro wFull
    rw [augmentedCircuit_evalNode_sum C K_U K_W hKU hKW x _ _ u hru cs hn hlen]
    have huS : extLat uFull ⟨0, hKU⟩ S = iU := by
      simp [extLat, uFull, piInsertEquiv]
    have hwS : extLat wFull ⟨0, hKW⟩ S = (piInsertEquiv hnot (Fin K_W) wFull).1 := by
      simp [extLat, piInsertEquiv]
    have ht_eq : (⟨(extLat uFull ⟨0, hKU⟩ S).1 * K_W + (extLat wFull ⟨0, hKW⟩ S).1, by
        have h1 : ((extLat uFull ⟨0, hKU⟩ S).1 + 1) * K_W ≤ K_U * K_W :=
          Nat.mul_le_mul_right K_W (extLat uFull ⟨0, hKU⟩ S).2
        linarith [(extLat wFull ⟨0, hKW⟩ S).2]⟩ : Fin (K_U * K_W)) =
        ⟨iU.1 * K_W + (piInsertEquiv hnot (Fin K_W) wFull).1.1, by
          have h1 : (iU.1 + 1) * K_W ≤ K_U * K_W := Nat.mul_le_mul_right K_W iU.2
          linarith [(piInsertEquiv hnot (Fin K_W) wFull).1.2]⟩ := by
      apply Fin.ext; dsimp only; rw [huS, hwS]
    let t0 : Fin (K_U * K_W) := ⟨iU.1 * K_W + (piInsertEquiv hnot (Fin K_W) wFull).1.1, by
      have h1 : (iU.1 + 1) * K_W ≤ K_U * K_W := Nat.mul_le_mul_right K_W iU.2
      linarith [(piInsertEquiv hnot (Fin K_W) wFull).1.2]⟩
    have hval_eq : (extLat uFull ⟨0, hKU⟩ S).1 * K_W + (extLat wFull ⟨0, hKW⟩ S).1 = t0.1 :=
      congrArg Fin.val ht_eq
    have hget_eq : cs[(extLat uFull ⟨0, hKU⟩ S).1 * K_W + (extLat wFull ⟨0, hKW⟩ S).1]'(by
        have := ht_eq; omega) = cs[t0.1]'(by have := t0.2; omega) := by
      congr 1
    dsimp only
    rw [hget_eq]
    congr 1
    let c : Fin C.numNodes := ⟨(cs[t0.1]'(by have := t0.2; omega)).2.1,
      lt_trans (cs[t0.1]'(by have := t0.2; omega)).2.2 u.2⟩
    have hcmem : cs[t0.1]'(by have := t0.2; omega) ∈ cs := List.getElem_mem _
    have hrc : C.IsReachable c :=
      C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
    have hns : ∀ cs', C.nodes c ≠ .sum cs' :=
      (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn _ hcmem
    have hsc_c : C.scopeNode c = C.scopeNode u := hsm.apply hn hcmem
    apply augEval_extLat_congr C K_U K_W hKU hKW hdec hproper hne_in hdeg c hrc x
    · intro T _ hnsT
      have hss : T.1 ⊂ C.scopeNode u := hsc_c ▸ hnsT hns
      have hT_lt : T ∈ latLt C (C.scopeNode u) := (mem_latLt_iff C _ T).mpr hss
      have hT_ne : T ≠ S := fun h => hnot (h ▸ hT_lt)
      refine ⟨Finset.mem_insert_of_mem hT_lt, hT_lt, ?_⟩
      simp [uFull, piInsertEquiv, hT_ne]
    · intro T _ hnsT
      have hss : T.1 ⊂ C.scopeNode u := hsc_c ▸ hnsT hns
      have hT_lt : T ∈ latLt C (C.scopeNode u) := (mem_latLt_iff C _ T).mpr hss
      refine ⟨Finset.mem_insert_of_mem hT_lt, hT_lt, ?_⟩
      simp [piInsertEquiv]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro jW _
    rw [Finset.mul_sum]

/-- Helper evaluating a sum over `insert S A` when node `u` is an input node of scope `S`
(so `augEvalNode u` is independent of `uA, wA`). -/
private theorem sum_w_insert_input (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    {u : Fin C.numNodes} {sc : Finset V} {fn : (∀ v : sc, Dom v.1) → ℂ}
    (hru : C.IsReachable u) (hn : C.nodes u = .input sc fn) (x : ∀ v : V, Dom v)
    {A : Finset (SumScope C)} {S : SumScope C} (hnot : S ∉ A)
    (uFull : ↥(insert S A) → Fin K_U) (uRest : ↥A → Fin K_U) :
    (∑ wFull : ↥(insert S A) → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uFull ⟨0, hKU⟩) (extLat wFull ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u)) =
    (K_W : ℂ) * ∑ wRest : ↥A → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u) := by
  simp only [augmentedCircuit_evalNode_input C K_U K_W x _ _ u hru sc fn hn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_insert_of_notMem hnot, pow_succ', nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    mul_assoc]

/-- Bilinear recurrence for `inceptionForm` at `(sum, sum)`. -/
theorem inceptionForm_sum_sum (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u₁ u₂ : Fin C.numNodes} {cs₁ : List (ℂ × Fin u₁.1)} {cs₂ : List (ℂ × Fin u₂.1)}
    (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂) (hsc : C.scopeNode u₁ = C.scopeNode u₂)
    (hn₁ : C.nodes u₁ = .sum cs₁) (hn₂ : C.nodes u₂ = .sum cs₂) (x : ∀ v : V, Dom v) :
    have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hr₁ hn₁
    have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hr₂ hn₂
    inceptionForm C K_U K_W hKU hKW (latLe C (C.scopeNode u₁)) u₁ u₂ x =
    ∑ iU : Fin K_U, ∑ j₁ : Fin K_W, ∑ j₂ : Fin K_W,
      let t₁ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₁.1, by
        have := Nat.mul_le_mul_right K_W iU.2; linarith [j₁.2]⟩
      let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
        have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
      ((cs₁[t₁.1]'(by have := t₁.2; omega)).1 *
        starRingEnd ℂ (cs₂[t₂.1]'(by have := t₂.2; omega)).1) *
      inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁))
        ⟨(cs₁[t₁.1]'(by have := t₁.2; omega)).2.1,
          lt_trans (cs₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩
        ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
          lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩ x := by
  intro hlen₁ hlen₂
  have hS : C.scopeNode u₁ ∈ sumScopeFinset C :=
    mem_sumScopeFinset_iff.mpr ⟨u₁, hr₁, ⟨cs₁, hn₁⟩, rfl⟩
  obtain ⟨hins, hnot⟩ := latLe_eq_insert_latLt C (C.scopeNode u₁) hS
  unfold inceptionForm
  rw [hins]
  rw [← (Fintype.sum_equiv (piInsertEquiv hnot (Fin K_U)).symm _ _ (fun _ => rfl))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro iU _
  have hsum_step : ∀ uRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_U,
      (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
            (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₁)) *
      starRingEnd ℂ (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
            (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂)) =
      ∑ j₁ : Fin K_W, ∑ j₂ : Fin K_W,
        let t₁ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₁.1, by
          have := Nat.mul_le_mul_right K_W iU.2; linarith [j₁.2]⟩
        let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
          have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
        ((cs₁[t₁.1]'(by have := t₁.2; omega)).1 *
          starRingEnd ℂ (cs₂[t₂.1]'(by have := t₂.2; omega)).1) *
        ((∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W ⟨(cs₁[t₁.1]'(by have := t₁.2; omega)).2.1,
              lt_trans (cs₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩)) *
         starRingEnd ℂ (∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
              lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩))) := by
    intro uRest
    have h1 := sum_w_insert_sum C K_U K_W hKU hKW hsm hdec halt hproper hne_in hdeg hr₁ hn₁ x
      iU uRest
    have h2 :
        (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
              (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂)) =
        ∑ j₂ : Fin K_W,
          let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
            have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
          (cs₂[t₂.1]'(by have := t₂.2; omega)).1 *
            ∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
              (augmentedCircuit C K_U K_W).evalNode
                (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
                (augOrigIdx C K_U K_W ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
                  lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩) := by
      have h2' := sum_w_insert_sum C K_U K_W hKU hKW hsm hdec halt hproper hne_in hdeg hr₂ hn₂ x
        iU (fun T => uRest ⟨T.1, by rw [hsc]; exact T.2⟩)
      let eL : ↥(latLt C (C.scopeNode u₁)) ≃ ↥(latLt C (C.scopeNode u₂)) :=
        Equiv.subtypeEquivRight (fun T => by rw [hsc])
      let eI : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) ≃
          ↥(insert ⟨C.scopeNode u₂, mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩⟩
            (latLt C (C.scopeNode u₂))) :=
        Equiv.subtypeEquivRight (fun T => by
          have hSe : (⟨C.scopeNode u₁, hS⟩ : SumScope C) =
              ⟨C.scopeNode u₂, mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩⟩ :=
            Subtype.ext hsc
          rw [hSe, hsc])
      have hlhs :
          (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
                (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂)) =
          (∑ wFull : ↥(insert ⟨C.scopeNode u₂,
              mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩⟩
              (latLt C (C.scopeNode u₂))) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat ((piInsertEquiv (latLe_eq_insert_latLt C (C.scopeNode u₂)
                (mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩)).2 (Fin K_U)).symm
                (iU, fun T => uRest ⟨T.1, by rw [hsc]; exact T.2⟩)) ⟨0, hKU⟩)
                (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂)) := by
        refine Fintype.sum_equiv (Equiv.arrowCongr eI (Equiv.refl (Fin K_W))) _ _ (fun wFull => ?_)
        apply augEval_extLat_congr C K_U K_W hKU hKW hdec hproper hne_in hdeg u₂ hr₂ x
        · intro T hT _
          have hT1 : T ∈ insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁)) := by
            rw [← hins, mem_latLe_iff, hsc]; exact hT
          have hT2 : T ∈ insert ⟨C.scopeNode u₂,
              mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩⟩ (latLt C (C.scopeNode u₂)) :=
            (eI ⟨T, hT1⟩).2
          refine ⟨hT1, hT2, ?_⟩
          dsimp only [piInsertEquiv, Equiv.coe_fn_symm_mk]
          by_cases hTs : T.1 = C.scopeNode u₁
          · simp [Subtype.ext_iff, hTs, ← hsc]
          · simp [Subtype.ext_iff, hTs, ← hsc]
        · intro T hT _
          have hT1 : T ∈ insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁)) := by
            rw [← hins, mem_latLe_iff, hsc]; exact hT
          have hT2 : T ∈ insert ⟨C.scopeNode u₂,
              mem_sumScopeFinset_iff.mpr ⟨u₂, hr₂, ⟨cs₂, hn₂⟩, rfl⟩⟩ (latLt C (C.scopeNode u₂)) :=
            (eI ⟨T, hT1⟩).2
          exact ⟨hT1, hT2, rfl⟩
      rw [hlhs, h2']
      apply Finset.sum_congr rfl
      intro j₂ _
      dsimp only
      congr 1
      apply Fintype.sum_equiv (Equiv.arrowCongr eL.symm (Equiv.refl (Fin K_W)))
      intro wRest
      let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
        have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
      let c₂ : Fin C.numNodes := ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
        lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩
      have hcmem : cs₂[t₂.1]'(by have := t₂.2; omega) ∈ cs₂ := List.getElem_mem _
      have hrc₂ : C.IsReachable c₂ :=
        C.isReachable_tail hr₂ ((C.isChild_sum_iff hn₂).mpr ⟨_, hcmem, rfl⟩)
      have hns₂ : ∀ cs', C.nodes c₂ ≠ .sum cs' :=
        (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ cs₂ hn₂ _ hcmem
      have hsc_c₂ : C.scopeNode c₂ = C.scopeNode u₂ := hsm.apply hn₂ hcmem
      apply augEval_extLat_congr C K_U K_W hKU hKW hdec hproper hne_in hdeg c₂ hrc₂ x
      · intro T _ hnsT
        have hss : T.1 ⊂ C.scopeNode u₁ := by rw [hsc, ← hsc_c₂]; exact hnsT hns₂
        exact ⟨(mem_latLt_iff C _ T).mpr (hsc ▸ hss), (mem_latLt_iff C _ T).mpr hss, rfl⟩
      · intro T _ hnsT
        have hss : T.1 ⊂ C.scopeNode u₁ := by rw [hsc, ← hsc_c₂]; exact hnsT hns₂
        exact ⟨(mem_latLt_iff C _ T).mpr (hsc ▸ hss), (mem_latLt_iff C _ T).mpr hss, rfl⟩
    rw [h1, h2, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j₂ _
    rw [map_mul]
    ring
  calc ∑ uRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_U, _
      = ∑ uRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_U,
          ∑ j₁ : Fin K_W, ∑ j₂ : Fin K_W,
            let t₁ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₁.1, by
              have := Nat.mul_le_mul_right K_W iU.2; linarith [j₁.2]⟩
            let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
              have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
            ((cs₁[t₁.1]'(by have := t₁.2; omega)).1 *
              starRingEnd ℂ (cs₂[t₂.1]'(by have := t₂.2; omega)).1) *
            ((∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
              (augmentedCircuit C K_U K_W).evalNode
                (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
                (augOrigIdx C K_U K_W ⟨(cs₁[t₁.1]'(by have := t₁.2; omega)).2.1,
                  lt_trans (cs₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩)) *
             starRingEnd ℂ (∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
              (augmentedCircuit C K_U K_W).evalNode
                (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
                (augOrigIdx C K_U K_W ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
                  lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩))) :=
        Finset.sum_congr rfl (fun uRest _ => hsum_step uRest)
    _ = ∑ j₁ : Fin K_W, ∑ j₂ : Fin K_W, _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j₂ _
        rw [← Finset.mul_sum]

/-- Bilinear recurrence for `inceptionForm` at `(sum, input)`. -/
theorem inceptionForm_sum_input (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u₁ u₂ : Fin C.numNodes} {cs₁ : List (ℂ × Fin u₁.1)} {sc₂ : Finset V}
    {fn₂ : (∀ v : sc₂, Dom v.1) → ℂ}
    (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂) (hn₁ : C.nodes u₁ = .sum cs₁)
    (hn₂ : C.nodes u₂ = .input sc₂ fn₂) (x : ∀ v : V, Dom v) :
    have hlen₁ : cs₁.length = K_U * K_W := hdeg.apply hr₁ hn₁
    inceptionForm C K_U K_W hKU hKW (latLe C (C.scopeNode u₁)) u₁ u₂ x =
    ∑ iU : Fin K_U, ∑ j₁ : Fin K_W,
      let t₁ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₁.1, by
        have := Nat.mul_le_mul_right K_W iU.2; linarith [j₁.2]⟩
      ((cs₁[t₁.1]'(by have := t₁.2; omega)).1 * (K_W : ℂ)) *
      inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁))
        ⟨(cs₁[t₁.1]'(by have := t₁.2; omega)).2.1,
          lt_trans (cs₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩ u₂ x := by
  intro hlen₁
  have hS : C.scopeNode u₁ ∈ sumScopeFinset C :=
    mem_sumScopeFinset_iff.mpr ⟨u₁, hr₁, ⟨cs₁, hn₁⟩, rfl⟩
  obtain ⟨hins, hnot⟩ := latLe_eq_insert_latLt C (C.scopeNode u₁) hS
  unfold inceptionForm
  rw [hins, ← (Fintype.sum_equiv (piInsertEquiv hnot (Fin K_U)).symm _ _ (fun _ => rfl)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro iU _
  have hstep : ∀ uRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_U,
      (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
            (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₁)) *
      starRingEnd ℂ (∑ wFull : ↥(insert ⟨C.scopeNode u₁, hS⟩ (latLt C (C.scopeNode u₁))) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat ((piInsertEquiv hnot (Fin K_U)).symm (iU, uRest)) ⟨0, hKU⟩)
            (extLat wFull ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂)) =
      ∑ j₁ : Fin K_W,
        let t₁ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₁.1, by
          have := Nat.mul_le_mul_right K_W iU.2; linarith [j₁.2]⟩
        ((cs₁[t₁.1]'(by have := t₁.2; omega)).1 * (K_W : ℂ)) *
        ((∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W ⟨(cs₁[t₁.1]'(by have := t₁.2; omega)).2.1,
              lt_trans (cs₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩)) *
         starRingEnd ℂ (∑ wRest : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat uRest ⟨0, hKU⟩) (extLat wRest ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W u₂))) := by
    intro uRest
    rw [sum_w_insert_sum C K_U K_W hKU hKW hsm hdec halt hproper hne_in hdeg hr₁ hn₁ x iU uRest,
      sum_w_insert_input C K_U K_W hKU hKW hr₂ hn₂ x hnot _ uRest, map_mul, map_natCast,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j₁ _
    ring
  rw [Finset.sum_congr rfl (fun uRest _ => hstep uRest), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j₁ _
  rw [← Finset.mul_sum]

/-- Symmetry of `inceptionForm` under swapping `u₁, u₂` and taking complex conjugate. -/
private theorem inceptionForm_conj_swap (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (A : Finset (SumScope C)) (u₁ u₂ : Fin C.numNodes) (x : ∀ v : V, Dom v) :
    inceptionForm C K_U K_W hKU hKW A u₁ u₂ x =
      starRingEnd ℂ (inceptionForm C K_U K_W hKU hKW A u₂ u₁ x) := by
  unfold inceptionForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro uA _
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Bilinear recurrence for `inceptionForm` at `(input, sum)`. -/
theorem inceptionForm_input_sum (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u₁ u₂ : Fin C.numNodes} {sc₁ : Finset V} {fn₁ : (∀ v : sc₁, Dom v.1) → ℂ}
    {cs₂ : List (ℂ × Fin u₂.1)}
    (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂) (hsc : C.scopeNode u₁ = C.scopeNode u₂)
    (hn₁ : C.nodes u₁ = .input sc₁ fn₁) (hn₂ : C.nodes u₂ = .sum cs₂) (x : ∀ v : V, Dom v) :
    have hlen₂ : cs₂.length = K_U * K_W := hdeg.apply hr₂ hn₂
    inceptionForm C K_U K_W hKU hKW (latLe C (C.scopeNode u₁)) u₁ u₂ x =
    ∑ iU : Fin K_U, ∑ j₂ : Fin K_W,
      let t₂ : Fin (K_U * K_W) := ⟨iU.1 * K_W + j₂.1, by
        have := Nat.mul_le_mul_right K_W iU.2; linarith [j₂.2]⟩
      ((K_W : ℂ) * starRingEnd ℂ (cs₂[t₂.1]'(by have := t₂.2; omega)).1) *
      inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁)) u₁
        ⟨(cs₂[t₂.1]'(by have := t₂.2; omega)).2.1,
          lt_trans (cs₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩ x := by
  intro hlen₂
  rw [hsc, inceptionForm_conj_swap,
    inceptionForm_sum_input C K_U K_W hKU hKW hsm hdec halt hproper hne_in hdeg hr₂ hr₁ hn₂ hn₁ x,
    map_sum]
  apply Finset.sum_congr rfl
  intro iU _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j₂ _
  rw [map_mul, map_mul, map_natCast, mul_comm (starRingEnd ℂ _ : ℂ) (K_W : ℂ),
    ← inceptionForm_conj_swap]

/-- Closed form of `inceptionForm` at `(input, input)` for `latLt` (always `f₁ * star f₂`) and
`latLe` (multiplied by `K_U * K_W^2` iff `sc₁ ∈ sumScopeFinset C`). -/
theorem inceptionForm_input_input (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    {u₁ u₂ : Fin C.numNodes} {sc₁ sc₂ : Finset V}
    {fn₁ : (∀ v : sc₁, Dom v.1) → ℂ} {fn₂ : (∀ v : sc₂, Dom v.1) → ℂ}
    (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂)
    (hn₁ : C.nodes u₁ = .input sc₁ fn₁) (hn₂ : C.nodes u₂ = .input sc₂ fn₂) (x : ∀ v : V, Dom v) :
    inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁)) u₁ u₂ x =
      fn₁ (fun v => x v.1) * starRingEnd ℂ (fn₂ (fun v => x v.1)) ∧
    inceptionForm C K_U K_W hKU hKW (latLe C (C.scopeNode u₁)) u₁ u₂ x =
      (if C.scopeNode u₁ ∈ sumScopeFinset C then (K_U : ℂ) * (K_W : ℂ) ^ 2 else 1) *
        (fn₁ (fun v => x v.1) * starRingEnd ℂ (fn₂ (fun v => x v.1))) := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  have hcard1 : (C.scopeNode u₁).card = 1 := by
    rw [C.scopeNode_input u₁ sc₁ fn₁ hn₁]; exact huniv.apply hn₁
  have hlt_empty : latLt C (C.scopeNode u₁) = ∅ :=
    latLt_eq_empty_of_card_one C hproper hne_in _ hcard1
  have hlt_eval : ∀ A : Finset (SumScope C),
      inceptionForm C K_U K_W hKU hKW A u₁ u₂ x =
        ((K_U : ℂ) ^ A.card * (K_W : ℂ) ^ (2 * A.card)) *
          (fn₁ (fun v => x v.1) * starRingEnd ℂ (fn₂ (fun v => x v.1))) := by
    intro A
    unfold inceptionForm
    simp only [augmentedCircuit_evalNode_input C K_U K_W x _ _ u₁ hr₁ sc₁ fn₁ hn₁,
      augmentedCircuit_evalNode_input C K_U K_W x _ _ u₂ hr₂ sc₂ fn₂ hn₂,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow, map_natCast, two_mul, pow_add]
    ring
  constructor
  · rw [hlt_eval, hlt_empty, Finset.card_empty]
    simp
  · rw [hlt_eval]
    by_cases hS : C.scopeNode u₁ ∈ sumScopeFinset C
    · obtain ⟨hins, _⟩ := latLe_eq_insert_latLt C (C.scopeNode u₁) hS
      rw [hins, hlt_empty, Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
      simp [hS]
    · rw [latLe_eq_latLt_of_notMem C _ hS, hlt_empty, Finset.card_empty]
      simp [hS]

/-- Product-of-sums factorization over a pairwise-disjoint `Finset.biUnion` for a single
reachable product node `u`. -/
theorem sum_w_prod_biUnion (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u : Fin C.numNodes} {cs : List (Fin u.1)} (hru : C.IsReachable u) (hn : C.nodes u = .prod cs)
    (hnd : cs.Nodup) (x : ∀ v : V, Dom v)
    (uA : ↥(latLt C (C.scopeNode u)) → Fin K_U) :
    let F : Fin u.1 → Finset (SumScope C) := fun c => latLe C (C.scopeNode ⟨c.1, lt_trans c.2 u.2⟩)
    (∑ wA : ↥(latLt C (C.scopeNode u)) → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u)) =
    ∏ c ∈ cs.toFinset,
      ∑ wC : ↥(F c) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W ⟨c.1, lt_trans c.2 u.2⟩) := by
  intro F
  obtain ⟨hbiU, hdisj⟩ := latLt_prod_decomp C hstruct hproper hne_in hru hn
  let eW := biUnionPiEquiv hbiU hdisj (Fin K_W)
  rw [← Fintype.sum_equiv eW.symm _ _ (fun _ => rfl)]
  have hterm : ∀ g : (∀ k : cs.toFinset, ↥(F k.1) → Fin K_W),
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat (eW.symm g) ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W u) =
      ∏ k : cs.toFinset,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat (g k) ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W ⟨k.1.1, lt_trans k.1.2 u.2⟩) := by
    intro g
    rw [augmentedCircuit_evalNode_prod C K_U K_W x _ _ u hru cs hn,
      ← List.prod_toFinset _ hnd, ← Finset.prod_coe_sort cs.toFinset]
    apply Finset.prod_congr rfl
    intro k _
    have hcmem : k.1 ∈ cs := List.mem_toFinset.mp k.2
    have hrc : C.IsReachable ⟨k.1.1, lt_trans k.1.2 u.2⟩ :=
      C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨k.1, hcmem, rfl⟩)
    apply augEval_extLat_congr C K_U K_W hKU hKW hstruct.decomposable hproper hne_in hdeg _ hrc x
    · intro T hT _
      have hTF : T ∈ F k.1 := (mem_latLe_iff C _ T).mpr hT
      have hTlt : T ∈ latLt C (C.scopeNode u) := by
        rw [hbiU]; exact Finset.mem_biUnion.mpr ⟨k.1, k.2, hTF⟩
      exact ⟨hTlt, hTlt, rfl⟩
    · intro T hT _
      have hTF : T ∈ F k.1 := (mem_latLe_iff C _ T).mpr hT
      have hTlt : T ∈ latLt C (C.scopeNode u) := by
        rw [hbiU]; exact Finset.mem_biUnion.mpr ⟨k.1, k.2, hTF⟩
      exact ⟨hTlt, hTF, biUnionPiEquiv_symm_apply hbiU hdisj (Fin K_W) g k.2 hTF hTlt⟩
  let termFn : ∀ c : Fin u.1, (↥(F c) → Fin K_W) → ℂ := fun c wC =>
    (augmentedCircuit C K_U K_W).evalNode
      (augAssign C x (extLat uA ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
      (augOrigIdx C K_U K_W ⟨c.1, lt_trans c.2 u.2⟩)
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  exact (Fintype.prod_sum (fun k : cs.toFinset => termFn k.1)).symm.trans
    (Finset.prod_coe_sort cs.toFinset (fun c => ∑ wC : ↥(F c) → Fin K_W, termFn c wC))

/-- Product-of-sums factorization for `inceptionForm` at `(prod, prod)` over `latLt`. -/
theorem inceptionForm_prod_prod (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    {u₁ u₂ : Fin C.numNodes} {cs₁ : List (Fin u₁.1)} {cs₂ : List (Fin u₂.1)}
    (hr₁ : C.IsReachable u₁) (hr₂ : C.IsReachable u₂) (hsc : C.scopeNode u₁ = C.scopeNode u₂)
    (hn₁ : C.nodes u₁ = .prod cs₁) (hn₂ : C.nodes u₂ = .prod cs₂)
    (hnd₁ : cs₁.Nodup) (hnd₂ : cs₂.Nodup) (matchFn : Fin u₁.1 → Fin u₂.1)
    (hmatch : ∀ c₁ ∈ cs₁, matchFn c₁ ∈ cs₂ ∧
      C.scopeNode ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ =
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩)
    (hbij : ∀ c₂ ∈ cs₂, ∃! c₁, c₁ ∈ cs₁ ∧ matchFn c₁ = c₂)
    (x : ∀ v : V, Dom v) :
    inceptionForm C K_U K_W hKU hKW (latLt C (C.scopeNode u₁)) u₁ u₂ x =
    (cs₁.map (fun c₁ =>
      inceptionForm C K_U K_W hKU hKW (latLe C (C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩))
        ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
        ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ x)).prod := by
  let F : Fin u₁.1 → Finset (SumScope C) := fun c => latLe C (C.scopeNode ⟨c.1, lt_trans c.2 u₁.2⟩)
  obtain ⟨hbiU, hdisj⟩ := latLt_prod_decomp C hstruct hproper hne_in hr₁ hn₁
  let eU := biUnionPiEquiv hbiU hdisj (Fin K_U)
  unfold inceptionForm
  rw [← Fintype.sum_equiv eU.symm _ _ (fun _ => rfl)]
  have hterm : ∀ g : (∀ k : cs₁.toFinset, ↥(F k.1) → Fin K_U),
      (∑ wA : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W u₁)) *
      starRingEnd ℂ (∑ wA : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
        (augmentedCircuit C K_U K_W).evalNode
          (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
          (augOrigIdx C K_U K_W u₂)) =
      ∏ k : cs₁.toFinset,
        ((∑ wC : ↥(F k.1) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat (g k) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W ⟨k.1.1, lt_trans k.1.2 u₁.2⟩)) *
         starRingEnd ℂ (∑ wC : ↥(F k.1) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat (g k) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W ⟨(matchFn k.1).1, lt_trans (matchFn k.1).2 u₂.2⟩))) := by
    intro g
    have h1 := sum_w_prod_biUnion C K_U K_W hKU hKW hstruct hproper hne_in hdeg hr₁ hn₁ hnd₁ x
      (eU.symm g)
    have h2_equiv :
        (∑ wA : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W u₂)) =
        ∏ c₂ ∈ cs₂.toFinset,
          ∑ wC : ↥(latLe C (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩)) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
              (augOrigIdx C K_U K_W ⟨c₂.1, lt_trans c₂.2 u₂.2⟩) := by
      let eL : ↥(latLt C (C.scopeNode u₁)) ≃ ↥(latLt C (C.scopeNode u₂)) :=
        Equiv.subtypeEquivRight (fun T => by rw [hsc])
      have hl :
          (∑ wA : ↥(latLt C (C.scopeNode u₁)) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wA ⟨0, hKW⟩))
              (augOrigIdx C K_U K_W u₂)) =
          ∑ wA : ↥(latLt C (C.scopeNode u₂)) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat (fun T => eU.symm g (eL.symm T)) ⟨0, hKU⟩)
                (extLat wA ⟨0, hKW⟩)) (augOrigIdx C K_U K_W u₂) := by
        refine Fintype.sum_equiv (Equiv.arrowCongr eL (Equiv.refl (Fin K_W))) _ _ (fun wA => ?_)
        apply augEval_extLat_congr C K_U K_W hKU hKW hstruct.decomposable hproper hne_in hdeg
          u₂ hr₂ x
        · intro T _ hnsT
          have hss2 : T.1 ⊂ C.scopeNode u₂ := hnsT (fun cs' h => by rw [hn₂] at h; cases h)
          have hT2 : T ∈ latLt C (C.scopeNode u₂) := (mem_latLt_iff C _ T).mpr hss2
          have hT1 : T ∈ latLt C (C.scopeNode u₁) := (mem_latLt_iff C _ T).mpr (hsc ▸ hss2)
          exact ⟨hT1, hT2, rfl⟩
        · intro T _ hnsT
          have hss2 : T.1 ⊂ C.scopeNode u₂ := hnsT (fun cs' h => by rw [hn₂] at h; cases h)
          have hT2 : T ∈ latLt C (C.scopeNode u₂) := (mem_latLt_iff C _ T).mpr hss2
          have hT1 : T ∈ latLt C (C.scopeNode u₁) := (mem_latLt_iff C _ T).mpr (hsc ▸ hss2)
          exact ⟨hT1, hT2, rfl⟩
      rw [hl, sum_w_prod_biUnion C K_U K_W hKU hKW hstruct hproper hne_in hdeg hr₂ hn₂ hnd₂ x]
      apply Finset.prod_congr rfl
      intro c₂ hc₂
      apply Finset.sum_congr rfl
      intro wC _
      have hrc₂ : C.IsReachable ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ :=
        C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨c₂, List.mem_toFinset.mp hc₂, rfl⟩)
      apply augEval_extLat_congr C K_U K_W hKU hKW hstruct.decomposable hproper hne_in hdeg
        _ hrc₂ x
      · intro T hT _
        have hss2 : T.1 ⊂ C.scopeNode u₂ := lt_of_le_of_lt hT
          (prod_child_scope_ssub C hstruct.decomposable hproper hne_in hr₂ hn₂
            (List.mem_toFinset.mp hc₂))
        have hT2 : T ∈ latLt C (C.scopeNode u₂) := (mem_latLt_iff C _ T).mpr hss2
        have hT1 : T ∈ latLt C (C.scopeNode u₁) := (mem_latLt_iff C _ T).mpr (hsc ▸ hss2)
        exact ⟨hT2, hT1, rfl⟩
      · intro T hT _
        have hTc : T ∈ latLe C (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩) :=
          (mem_latLe_iff C _ T).mpr hT
        exact ⟨hTc, hTc, rfl⟩
    have h2_match :
        (∏ c₂ ∈ cs₂.toFinset,
          ∑ wC : ↥(latLe C (C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩)) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
              (augOrigIdx C K_U K_W ⟨c₂.1, lt_trans c₂.2 u₂.2⟩)) =
        ∏ c₁ ∈ cs₁.toFinset,
          ∑ wC : ↥(F c₁) → Fin K_W,
            (augmentedCircuit C K_U K_W).evalNode
              (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
              (augOrigIdx C K_U K_W ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) := by
      refine (Finset.prod_bij (fun c₁ _ => matchFn c₁) ?_ ?_ ?_ (fun c₁ hc₁ => ?_)).symm
      · intro c₁ hc₁; exact List.mem_toFinset.mpr (hmatch c₁ (List.mem_toFinset.mp hc₁)).1
      · intro a₁ ha₁ a₂ ha₂ heq
        have ha₁' := List.mem_toFinset.mp ha₁
        have ha₂' := List.mem_toFinset.mp ha₂
        obtain ⟨c, _, huniq⟩ := hbij (matchFn a₁) (hmatch a₁ ha₁').1
        exact (huniq a₁ ⟨ha₁', rfl⟩).trans (huniq a₂ ⟨ha₂', heq.symm⟩).symm
      · intro c₂ hc₂
        obtain ⟨c₁, ⟨hc₁, hm⟩, _⟩ := hbij c₂ (List.mem_toFinset.mp hc₂)
        exact ⟨c₁, List.mem_toFinset.mpr hc₁, hm⟩
      · obtain ⟨hm₂, hmsc⟩ := hmatch c₁ (List.mem_toFinset.mp hc₁)
        let eC : ↥(F c₁) ≃
            ↥(latLe C (C.scopeNode ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩)) :=
          Equiv.subtypeEquivRight (fun T => by dsimp [F]; rw [hmsc])
        refine Fintype.sum_equiv (Equiv.arrowCongr eC (Equiv.refl (Fin K_W))) _ _ (fun wC => ?_)
        have hrc₂ : C.IsReachable ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩ :=
          C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨matchFn c₁, hm₂, rfl⟩)
        apply augEval_extLat_congr C K_U K_W hKU hKW hstruct.decomposable hproper hne_in hdeg
          _ hrc₂ x
        · intro T hT _
          have hTF : T ∈ F c₁ := (mem_latLe_iff C _ T).mpr (hmsc ▸ hT)
          have hTlt : T ∈ latLt C (C.scopeNode u₁) := by
            rw [hbiU]; exact Finset.mem_biUnion.mpr ⟨c₁, hc₁, hTF⟩
          exact ⟨hTlt, hTlt, rfl⟩
        · intro T hT _
          have hTF : T ∈ F c₁ := (mem_latLe_iff C _ T).mpr (hmsc ▸ hT)
          have hTF2 : T ∈ latLe C (C.scopeNode ⟨(matchFn c₁).1, lt_trans (matchFn c₁).2 u₂.2⟩) :=
            (mem_latLe_iff C _ T).mpr hT
          exact ⟨hTF, hTF2, rfl⟩
    rw [h1, h2_equiv, h2_match, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort cs₁.toFinset]
    apply Finset.prod_congr rfl
    intro k _
    have hcmem : k.1 ∈ cs₁ := List.mem_toFinset.mp k.2
    obtain ⟨hm₂, hmsc⟩ := hmatch k.1 hcmem
    have hrc₁ : C.IsReachable ⟨k.1.1, lt_trans k.1.2 u₁.2⟩ :=
      C.isReachable_tail hr₁ ((C.isChild_prod_iff hn₁).mpr ⟨k.1, hcmem, rfl⟩)
    have hrc₂ : C.IsReachable ⟨(matchFn k.1).1, lt_trans (matchFn k.1).2 u₂.2⟩ :=
      C.isReachable_tail hr₂ ((C.isChild_prod_iff hn₂).mpr ⟨matchFn k.1, hm₂, rfl⟩)
    have hcongr_u : ∀ (v : Fin C.numNodes), C.IsReachable v →
        C.scopeNode v = C.scopeNode ⟨k.1.1, lt_trans k.1.2 u₁.2⟩ →
        ∀ wC : ↥(F k.1) → Fin K_W,
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat (eU.symm g) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W v) =
          (augmentedCircuit C K_U K_W).evalNode
            (augAssign C x (extLat (g k) ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
            (augOrigIdx C K_U K_W v) := by
      intro v hrv hv_sc wC
      apply augEval_extLat_congr C K_U K_W hKU hKW hstruct.decomposable hproper hne_in hdeg
        v hrv x
      · intro T hT _
        have hTF : T ∈ F k.1 := (mem_latLe_iff C _ T).mpr (hv_sc ▸ hT)
        have hTlt : T ∈ latLt C (C.scopeNode u₁) := by
          rw [hbiU]; exact Finset.mem_biUnion.mpr ⟨k.1, k.2, hTF⟩
        exact ⟨hTlt, hTF, biUnionPiEquiv_symm_apply hbiU hdisj (Fin K_U) g k.2 hTF hTlt⟩
      · intro T hT _
        have hTF : T ∈ F k.1 := (mem_latLe_iff C _ T).mpr (hv_sc ▸ hT)
        exact ⟨hTF, hTF, rfl⟩
    refine congrArg₂ (· * ·)
      (Finset.sum_congr rfl (fun wC _ => hcongr_u _ hrc₁ rfl wC))
      (congrArg (starRingEnd ℂ) (Finset.sum_congr rfl (fun wC _ => hcongr_u _ hrc₂ hmsc wC)))
  let termFn : ∀ c : Fin u₁.1, (↥(F c) → Fin K_U) → ℂ := fun c uC =>
    (∑ wC : ↥(F c) → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uC ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W ⟨c.1, lt_trans c.2 u₁.2⟩)) *
    starRingEnd ℂ (∑ wC : ↥(F c) → Fin K_W,
      (augmentedCircuit C K_U K_W).evalNode
        (augAssign C x (extLat uC ⟨0, hKU⟩) (extLat wC ⟨0, hKW⟩))
        (augOrigIdx C K_U K_W ⟨(matchFn c).1, lt_trans (matchFn c).2 u₂.2⟩))
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  exact (Fintype.prod_sum (fun k : cs₁.toFinset => termFn k.1)).symm.trans
    ((Finset.prod_coe_sort cs₁.toFinset (fun c => ∑ uC : ↥(F c) → Fin K_U, termFn c uC)).trans
      (List.prod_toFinset _ hnd₁))

end InceptionForm

end Papers.arxiv_2408_00876

end
