module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "Obligatory hypergraphs",
   arXiv:2403.11223, https://arxiv.org/abs/2403.11223v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Papers.arxiv_2403_11223.Defs
public import Papers.arxiv_2403_11223.ShiftGraphOddGirth

import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Erdős–Hajnal Characterization of Obligatory Graphs

This module formalizes the Erdős–Hajnal characterization of obligatory `2`-uniform hypergraphs
(finite simple graphs) from Christian Reiher's *"Obligatory hypergraphs"* (`arXiv:2403.11223v1`),
stated on canonical `Mathlib` and `PaperLib` carriers:

1. **Countable colorability of `K_{n,n}`-free graphs**
   (`countable_chromatic_of_completeBipartite_free`): for every `n ≥ 1`, every `K_{n,n}`-free
   simple graph `G : SimpleGraph V` satisfies `cardinalChromaticNumber G.toHypergraph ≤ ℵ₀`,
   proved by strong cardinal induction on `#V` using a continuous Skolem elementary substructure
   filtration and bounded back-degree `Fin n`-coloring across layers.
2. **Obligatoriness of finite bipartite graphs** (`completeBipartite_toHypergraph_isObligatory`,
   `completeBipartite_two_isObligatory`, `isBipartite_isObligatory`,
   `isBipartite_graphExpansion_two_isObligatory`): every finite bipartite simple graph `F` is
   `2`-obligatory, both as `F.toHypergraph` and as `graphExpansion F 2`.
3. **Erdős–Hajnal characterization** (`erdos_hajnal_obligatory_iff`,
   `erdos_hajnal_graphExpansion_two_obligatory_iff`): a finite simple graph `F` is `2`-obligatory
   if and only if `F` is bipartite, combining the bipartite direction with the shift-graph odd-girth
   obstruction (`ShiftGraphOddGirth.lean`).

## Main declarations

- `Papers.arxiv_2403_11223.countable_chromatic_of_completeBipartite_free`
- `Papers.arxiv_2403_11223.completeBipartite_toHypergraph_isObligatory`,
  `Papers.arxiv_2403_11223.completeBipartite_two_isObligatory`
- `Papers.arxiv_2403_11223.isBipartite_isObligatory`,
  `Papers.arxiv_2403_11223.isBipartite_graphExpansion_two_isObligatory`
- `Papers.arxiv_2403_11223.erdos_hajnal_obligatory_iff`,
  `Papers.arxiv_2403_11223.erdos_hajnal_graphExpansion_two_obligatory_iff`

## Source correspondence

- `main.tex` L344–349 (`\label{thm:11}`, Erdős–Hajnal):
  `countable_chromatic_of_completeBipartite_free`, `completeBipartite_toHypergraph_isObligatory`,
  `completeBipartite_two_isObligatory`, `isBipartite_isObligatory`,
  `isBipartite_graphExpansion_two_isObligatory`, `erdos_hajnal_obligatory_iff`,
  `erdos_hajnal_graphExpansion_two_obligatory_iff`.

## Formalization Notes

None.
-/

public section

open Cardinal FirstOrder FirstOrder.Language Order Ordinal Set SimpleGraph
open scoped Cardinal Hypergraph

namespace Papers.arxiv_2403_11223

/-! ### 1. Continuous Skolem Elementary Substructure Filtration and `K_{n,n}`-Free Graphs -/

section KnnFreeCountableChromatic

universe u

private abbrev skolemGraphLang : Language.{0, 0} :=
  Language.graph.sum Language.graph.skolem₁

private lemma card_language_graph_le_aleph0 : Language.graph.card ≤ ℵ₀ := by
  rw [Language.card_eq_card_functions_add_card_relations]
  have hfun : (Cardinal.sum fun l : ℕ ↦ Cardinal.lift.{0} #(Language.graph.Functions l)) = 0 := by
    simp [Language.graph]
  have hrel_le : (Cardinal.sum fun l : ℕ ↦ Cardinal.lift.{0} #(Language.graph.Relations l)) ≤
      Cardinal.sum fun _ : ℕ ↦ (1 : Cardinal.{0}) := by
    refine Cardinal.sum_le_sum _ _ fun l ↦ ?_
    rw [Cardinal.lift_id, Cardinal.le_one_iff_subsingleton]
    infer_instance
  rw [hfun, zero_add]
  exact hrel_le.trans (by simp)

private lemma card_functions_skolemGraphLang_le_aleph0 :
    #(Σ i, skolemGraphLang.Functions i) ≤ ℵ₀ := by
  refine Language.card_functions_sum_skolem₁_le.trans ?_
  exact max_le le_rfl card_language_graph_le_aleph0

@[instance_reducible]
private noncomputable def skolemGraphStructure (V : Type u) [Nonempty V] (G : SimpleGraph V) :
    skolemGraphLang.Structure V :=
  let _ : Language.graph.Structure V := G.structure
  let _ : Language.graph.skolem₁.Structure V := Language.skolem₁Structure
  { funMap := fun f xs ↦
      match f with
      | Sum.inl f₀ => isEmptyElim f₀
      | Sum.inr φ => Structure.funMap φ xs
    RelMap := fun r xs ↦
      match r with
      | Sum.inl r₀ => @Structure.RelMap Language.graph V G.structure _ r₀ xs
      | Sum.inr r₁ => Empty.elim r₁ }

private lemma skolem_closure_card_le {V : Type u} [skolemGraphLang.Structure V]
    (s : Set V) : #(Substructure.closure skolemGraphLang s) ≤ max ℵ₀ #s := by
  have hle := Substructure.lift_card_closure_le (L := skolemGraphLang) (s := s)
  simp only [Cardinal.lift_uzero] at hle ⊢
  refine hle.trans (max_le (le_max_left ℵ₀ #s) ?_)
  have hfn : Cardinal.lift.{u, 0} #(Σ i, skolemGraphLang.Functions i) ≤ ℵ₀ := by
    rw [← Cardinal.lift_aleph0.{u, 0}, Cardinal.lift_le]
    exact card_functions_skolemGraphLang_le_aleph0
  calc #s + Cardinal.lift.{u, 0} #(Σ i, skolemGraphLang.Functions i)
      ≤ max ℵ₀ #s + max ℵ₀ #s := add_le_add (le_max_right ℵ₀ #s) (hfn.trans (le_max_left ℵ₀ #s))
    _ = max ℵ₀ #s := Cardinal.add_eq_self (le_max_left ℵ₀ #s)

private lemma skolem_substructure_exists_witness {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (S : @Language.Substructure skolemGraphLang V (skolemGraphStructure V G))
    {m : ℕ} (φ : Language.graph.BoundedFormula Empty (m + 1)) (x : Fin m → S)
    {v : V} (hv : @BoundedFormula.Realize Language.graph V G.structure Empty (m + 1) φ
      default (Fin.snoc (Subtype.val ∘ x) v)) :
    ∃ b : S, @BoundedFormula.Realize Language.graph V G.structure Empty (m + 1) φ
      default (Fin.snoc (Subtype.val ∘ x) (b : V)) := by
  let _ : Language.graph.Structure V := G.structure
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  exact ⟨⟨@Structure.funMap skolemGraphLang V (skolemGraphStructure V G) m (Sum.inr φ)
      (Subtype.val ∘ x), S.fun_mem (Sum.inr φ) (Subtype.val ∘ x) fun i ↦ (x i).2⟩,
    Classical.epsilon_spec
      (p := fun a ↦ @BoundedFormula.Realize Language.graph V G.structure Empty (m + 1) φ
        default (Fin.snoc (Subtype.val ∘ x) a)) ⟨v, hv⟩⟩

/-- Formula over `Language.graph` in `n + m` parameters `(a_0, ..., a_{n-1}, b_0, ..., b_{m-1})`
and `1` bound variable `y` (`&(n + m)`) asserting that `y` is distinct from all `b_s` and adjacent
to all `a_r`. -/
private noncomputable def commonNeighborAvoidFormula (n m : ℕ) :
    Language.graph.BoundedFormula Empty (n + m + 1) :=
  let yTerm : Language.graph.Term (Empty ⊕ Fin (n + m + 1)) := Term.var (Sum.inr (Fin.last (n + m)))
  let aTerm (r : Fin n) : Language.graph.Term (Empty ⊕ Fin (n + m + 1)) :=
    Term.var (Sum.inr (Fin.castSucc (Fin.castAdd m r)))
  let bTerm (s : Fin m) : Language.graph.Term (Empty ⊕ Fin (n + m + 1)) :=
    Term.var (Sum.inr (Fin.castSucc (Fin.natAdd n s)))
  BoundedFormula.iInf (fun r : Fin n ↦ Language.adj.boundedFormula₂ yTerm (aTerm r)) ⊓
    BoundedFormula.iInf (fun s : Fin m ↦ (yTerm.bdEqual (bTerm s)).not)

private lemma realize_commonNeighborAvoidFormula {V : Type u} (G : SimpleGraph V)
    {n m : ℕ} (a : Fin n → V) (b : Fin m → V) (y : V) :
    @BoundedFormula.Realize Language.graph V G.structure Empty (n + m + 1)
      (commonNeighborAvoidFormula n m) default (Fin.snoc (Fin.append a b) y) ↔
      (∀ r : Fin n, G.Adj y (a r)) ∧ (∀ s : Fin m, y ≠ b s) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [commonNeighborAvoidFormula, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    BoundedFormula.realize_rel₂, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left,
    Fin.append_right]
  rfl

private lemma skolem_substructure_exists_common_neighbors {V : Type u} [Nonempty V]
    (G : SimpleGraph V) (S : @Language.Substructure skolemGraphLang V (skolemGraphStructure V G))
    {n : ℕ} (a : Fin n → S) {v : V} (hv : v ∉ (S : Set V))
    (hva : ∀ r : Fin n, G.Adj v (a r : V)) :
    ∀ m : ℕ, ∃ b : Fin m ↪ S, ∀ s : Fin m, ∀ r : Fin n, G.Adj (b s : V) (a r : V)
  | 0 => ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun s ↦ Fin.elim0 s⟩
  | m + 1 => by
    obtain ⟨b, hb⟩ := skolem_substructure_exists_common_neighbors G S a hv hva m
    let x : Fin (n + m) → S := Fin.append a b
    have hcomp : Subtype.val ∘ x = Fin.append (Subtype.val ∘ a) (Subtype.val ∘ b) := by
      ext i
      simp only [Function.comp_apply, x]
      refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) i
      · simp
      · simp
    have hv_real : @BoundedFormula.Realize Language.graph V G.structure Empty (n + m + 1)
        (commonNeighborAvoidFormula n m) default (Fin.snoc (Subtype.val ∘ x) v) := by
      rw [hcomp, realize_commonNeighborAvoidFormula]
      exact ⟨hva, fun s hEq ↦ hv (hEq ▸ (b s).2)⟩
    obtain ⟨bm, hbm⟩ :=
      skolem_substructure_exists_witness G S (commonNeighborAvoidFormula n m) x hv_real
    rw [hcomp, realize_commonNeighborAvoidFormula] at hbm
    let b' : Fin (m + 1) → S := Fin.snoc b bm
    have hb'_inj : Function.Injective b' := by
      intro i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ hj ↦ ?_) j
        simp only [b', Fin.snoc_last, Fin.snoc_castSucc] at hj
        exact (hbm.2 j₀ (congrArg Subtype.val hj)).elim
      · refine Fin.lastCases (fun hj ↦ ?_) (fun j₀ hj ↦ ?_) j
        · simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at hj
          exact (hbm.2 i₀ (congrArg Subtype.val hj.symm)).elim
        · simp only [b', Fin.snoc_castSucc] at hj
          exact congrArg Fin.castSucc (b.injective hj)
    refine ⟨⟨b', hb'_inj⟩, fun s r ↦ ?_⟩
    refine Fin.lastCases ?_ (fun s₀ ↦ ?_) s
    · simpa [b'] using hbm.1 r
    · simpa [b'] using hb s₀ r

private lemma skolem_substructure_back_degree_lt {V : Type u} [Nonempty V] (G : SimpleGraph V)
    {n : ℕ} (hfree : IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G))
    (S : @Language.Substructure skolemGraphLang V (skolemGraphStructure V G))
    {v : V} (hv : v ∉ (S : Set V)) :
    {w ∈ (S : Set V) | G.Adj v w}.Finite ∧ {w ∈ (S : Set V) | G.Adj v w}.ncard < n := by
  by_contra hnot
  set N := {w ∈ (S : Set V) | G.Adj v w}
  have hn_le : (n : ℕ∞) ≤ N.encard := by
    by_cases hfin : N.Finite
    · have hge : n ≤ N.ncard := by
        by_contra hlt
        exact hnot ⟨hfin, Nat.lt_of_not_ge hlt⟩
      rw [← hfin.cast_ncard_eq]
      exact ENat.natCast_le_natCast.mpr hge
    · rw [Set.Infinite.encard_eq hfin]
      exact le_top
  obtain ⟨a₀, ha₀_mem, ha₀_inj⟩ := (Set.le_encard_iff_exists_fin_injective N n).mp hn_le
  let a : Fin n → S := fun r ↦ ⟨a₀ r, (ha₀_mem r).1⟩
  have ha_inj : Function.Injective a := fun r₁ r₂ h ↦ ha₀_inj (congrArg Subtype.val h)
  have hva : ∀ r : Fin n, G.Adj v (a r : V) := fun r ↦ (ha₀_mem r).2
  obtain ⟨b, hb⟩ := skolem_substructure_exists_common_neighbors G S a hv hva n
  let f : Fin n ⊕ Fin n → V := Sum.elim (Subtype.val ∘ a) (Subtype.val ∘ b)
  have hf_inj : Function.Injective f := by
    rintro (r₁ | s₁) (r₂ | s₂) hEq
    · exact congrArg Sum.inl (ha_inj (Subtype.ext hEq))
    · exact (G.ne_of_adj (hb s₂ r₁) hEq.symm).elim
    · exact (G.ne_of_adj (hb s₁ r₂) hEq).elim
    · exact congrArg Sum.inr (b.injective (Subtype.ext hEq))
  let c : SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G :=
    { toHom :=
        { toFun := f
          map_rel' := by
            rintro (r | s) (r' | s') hadj
            · simp at hadj
            · exact (hb s' r).symm
            · exact hb s r'
            · simp at hadj }
      injective' := hf_inj }
  exact hfree.false c

/-- Continuous Skolem substructure chain indexed by ordinals `i`, built by adding the `i`-th vertex
of `e` at each successor stage and taking the directed supremum at limit stages. -/
private noncomputable def skolemChain {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (o : Ordinal.{u}) :
    @Language.Substructure skolemGraphLang V (skolemGraphStructure V G) :=
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  let elem (i : Ordinal.{u}) : Set V :=
    if hi : i < (#V).ord then {e (Ordinal.ToType.mk ⟨i, hi⟩)} else ∅
  Ordinal.limitRecOn o
    ⊥
    (fun i Si ↦ Substructure.closure skolemGraphLang ((Si : Set V) ∪ elem i))
    (fun j _ rec ↦ ⨆ i : Set.Iio j, rec i.1 i.2)

private lemma skolemChain_zero {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) : skolemChain G e 0 = ⊥ := by
  unfold skolemChain
  exact Ordinal.limitRecOn_zero _ _ _

private lemma skolemChain_succ {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (i : Ordinal.{u}) :
    skolemChain G e (i + 1) =
      @Substructure.closure skolemGraphLang V (skolemGraphStructure V G)
        ((skolemChain G e i : Set V) ∪
          if hi : i < (#V).ord then {e (Ordinal.ToType.mk ⟨i, hi⟩)} else ∅) := by
  unfold skolemChain
  exact Ordinal.limitRecOn_add_one i _ _ _

private lemma skolemChain_limit {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) {j : Ordinal.{u}} (hj : Order.IsSuccLimit j) :
    skolemChain G e j = ⨆ i : Set.Iio j, skolemChain G e i.1 := by
  unfold skolemChain
  exact Ordinal.limitRecOn_limit j _ _ _ hj

private lemma skolemChain_mono {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) : Monotone (skolemChain G e) := by
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  have hle : ∀ b a : Ordinal.{u}, a ≤ b → skolemChain G e a ≤ skolemChain G e b := by
    intro b
    induction b using Ordinal.limitRecOn with
    | zero =>
      intro a ha
      rw [nonpos_iff_eq_zero.mp ha]
    | add_one i ih =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · have hai : a ≤ i := Order.lt_add_one_iff.mp hlt
        refine (ih a hai).trans ?_
        rw [skolemChain_succ]
        exact fun x hx ↦ Substructure.subset_closure (Or.inl hx)
    | limit j hj _ =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · rw [skolemChain_limit G e hj]
        exact le_iSup (fun i : Set.Iio j ↦ skolemChain G e i.1) ⟨a, hlt⟩
  exact fun a b hab ↦ hle b a hab

private lemma skolemChain_coe_limit {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) {j : Ordinal.{u}} (hj : Order.IsSuccLimit j) :
    (skolemChain G e j : Set V) = ⋃ i < j, (skolemChain G e i : Set V) := by
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  have hne : Nonempty (Set.Iio j) := ⟨⟨0, hj.bot_lt⟩⟩
  have hdir : Directed (· ≤ ·) (fun i : Set.Iio j ↦ skolemChain G e i.1) := fun a b ↦
    ⟨⟨max a.1 b.1, Set.mem_Iio.mpr (max_lt (Set.mem_Iio.mp a.2) (Set.mem_Iio.mp b.2))⟩,
      skolemChain_mono G e (le_max_left _ _), skolemChain_mono G e (le_max_right _ _)⟩
  ext x
  rw [SetLike.mem_coe, skolemChain_limit G e hj, Substructure.mem_iSup_of_directed hdir]
  simp only [Set.mem_iUnion, SetLike.mem_coe, Subtype.exists, Set.mem_Iio, exists_prop]

private lemma skolemChain_card_le {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (i : Ordinal.{u}) :
    #(skolemChain G e i : Set V) ≤ max ℵ₀ i.card := by
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  induction i using Ordinal.limitRecOn with
  | zero =>
    rw [skolemChain_zero, Ordinal.card_zero, max_eq_left (zero_le (a := (ℵ₀ : Cardinal.{u}))),
      ← Substructure.closure_empty]
    simpa using skolem_closure_card_le (∅ : Set V)
  | add_one i ih =>
    rw [skolemChain_succ]
    let s₀ : Set V := (skolemChain G e i : Set V)
    let elem : Set V :=
      if hi : i < (#V).ord then {e (Ordinal.ToType.mk ⟨i, hi⟩)} else ∅
    have helem_le : #elem ≤ 1 := by
      dsimp only [elem]
      split_ifs <;> simp
    have hunion_le : #((s₀ ∪ elem : Set V)) ≤ max ℵ₀ (i + 1).card := by
      calc #((s₀ ∪ elem : Set V))
          ≤ #s₀ + #elem := Cardinal.mk_union_le s₀ elem
        _ ≤ max ℵ₀ i.card + 1 := add_le_add ih helem_le
        _ ≤ max ℵ₀ (i + 1).card + max ℵ₀ (i + 1).card :=
            add_le_add (max_le_max le_rfl (Ordinal.card_le_card (Order.le_succ i)))
              (one_le_aleph0.trans (le_max_left _ _))
        _ = max ℵ₀ (i + 1).card := Cardinal.add_eq_self (le_max_left _ _)
    exact (skolem_closure_card_le (s₀ ∪ elem)).trans (max_le (le_max_left _ _) hunion_le)
  | limit j hj ih =>
    rw [skolemChain_coe_limit G e hj]
    exact Cardinal.mk_biUnion_le_of_le (le_max_right ℵ₀ j.card) (le_max_left ℵ₀ j.card)
      (fun i ↦ (skolemChain G e i : Set V))
      (fun i hij ↦ (ih i hij).trans (max_le_max le_rfl (Ordinal.card_le_card hij.le)))

/-- Continuous set filtration starting at `∅` (`0`) and agreeing with `skolemChain` for `1 ≤ i`. -/
private noncomputable def skolemFiltration {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (i : Ordinal.{u}) : Set V :=
  if i = 0 then ∅ else (skolemChain G e i : Set V)

private lemma skolemFiltration_zero {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) : skolemFiltration G e 0 = ∅ := by
  simp [skolemFiltration]

private lemma skolemFiltration_of_ne_zero {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) {i : Ordinal.{u}} (hi : i ≠ 0) :
    skolemFiltration G e i = (skolemChain G e i : Set V) := by
  simp [skolemFiltration, hi]

private lemma skolemFiltration_mono {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) : Monotone (skolemFiltration G e) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; simp [skolemFiltration]
  · have hb : b ≠ 0 := fun hb0 ↦ ha (nonpos_iff_eq_zero.mp (hb0 ▸ hab))
    rw [skolemFiltration_of_ne_zero G e ha, skolemFiltration_of_ne_zero G e hb]
    exact skolemChain_mono G e hab

private lemma skolemFiltration_limit {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) {j : Ordinal.{u}} (hj : Order.IsSuccLimit j) :
    skolemFiltration G e j = ⋃ i < j, skolemFiltration G e i := by
  have hj1 : 1 < j := Ordinal.one_lt_of_isSuccLimit hj
  have hj0 : j ≠ 0 := hj.bot_lt.ne'
  rw [skolemFiltration_of_ne_zero G e hj0, skolemChain_coe_limit G e hj]
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hij, hx⟩
    by_cases hi0 : i = 0
    · refine ⟨1, hj1, ?_⟩
      rw [skolemFiltration_of_ne_zero G e one_ne_zero]
      exact skolemChain_mono G e (hi0 ▸ zero_le (a := (1 : Ordinal.{u}))) hx
    · refine ⟨i, hij, ?_⟩
      rwa [skolemFiltration_of_ne_zero G e hi0]
  · rintro ⟨i, hij, hx⟩
    by_cases hi0 : i = 0
    · subst hi0; simp [skolemFiltration] at hx
    · rw [skolemFiltration_of_ne_zero G e hi0] at hx
      exact ⟨i, hij, hx⟩

private lemma skolemFiltration_mem_succ_enum {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (v : V) :
    ∃ i < (#V).ord, v ∈ skolemFiltration G e (i + 1) := by
  let _ : skolemGraphLang.Structure V := skolemGraphStructure V G
  let p := Ordinal.ToType.mk.symm (e.symm v)
  have hp1_ne : (p.1 + 1 : Ordinal.{u}) ≠ 0 := (Order.lt_add_one_iff.mpr (zero_le (a := p.1))).ne'
  refine ⟨p.1, p.2, ?_⟩
  rw [skolemFiltration_of_ne_zero G e hp1_ne, skolemChain_succ]
  apply Substructure.subset_closure
  right
  have hp_lt : p.1 < (#V).ord := p.2
  have hp_eq : (⟨p.1, hp_lt⟩ : Set.Iio (#V).ord) = p := rfl
  simp only [hp_lt, ↓reduceDIte, Set.mem_singleton_iff, hp_eq]
  simp [p]

private lemma skolemFiltration_card_lt {V : Type u} [Nonempty V] (G : SimpleGraph V)
    (e : (#V).ord.ToType ≃ V) (hV : ℵ₀ < #V) {i : Ordinal.{u}} (hi : i < (#V).ord) :
    #(skolemFiltration G e i) < #V := by
  by_cases hi0 : i = 0
  · subst hi0
    simpa [skolemFiltration] using Cardinal.aleph0_pos.trans hV
  · rw [skolemFiltration_of_ne_zero G e hi0]
    exact (skolemChain_card_le G e i).trans_lt (max_lt hV (Cardinal.lt_ord.mp hi))

private lemma skolemFiltration_back_degree_lt {V : Type u} [Nonempty V] (G : SimpleGraph V)
    {n : ℕ} (hn : 1 ≤ n)
    (hfree : IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G))
    (e : (#V).ord.ToType ≃ V) (i : Ordinal.{u}) {v : V}
    (hv : v ∈ skolemFiltration G e (i + 1) \ skolemFiltration G e i) :
    {w ∈ skolemFiltration G e i | G.Adj v w}.Finite ∧
      {w ∈ skolemFiltration G e i | G.Adj v w}.ncard < n := by
  by_cases hi0 : i = 0
  · subst hi0
    simpa [skolemFiltration] using Nat.pos_of_ne_zero (by omega)
  · rw [skolemFiltration_of_ne_zero G e hi0] at hv ⊢
    exact skolem_substructure_back_degree_lt G hfree (skolemChain G e i) hv.2

/-- **Erdős–Hajnal countable colorability of `K_{n,n}`-free graphs**: for every `1 ≤ n` and every
simple graph `G : SimpleGraph V` containing no copy of `completeBipartiteGraph (Fin n) (Fin n)`,
`cardinalChromaticNumber G.toHypergraph ≤ ℵ₀`. -/
theorem countable_chromatic_of_completeBipartite_free {V : Type u} (G : SimpleGraph V)
    {n : ℕ} (hn : 1 ≤ n)
    (hfree : IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G)) :
    cardinalChromaticNumber G.toHypergraph ≤ (ℵ₀ : Cardinal.{u}) := by
  suffices ∀ (κ : Cardinal.{u}) (W : Type u), #W = κ →
      ∀ (G' : SimpleGraph W),
        IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G') →
        Nonempty (G'.Coloring ℕ) by
    exact simpleGraph_cardinalChromaticNumber_le_aleph0_iff.mpr (this #V V rfl G hfree)
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro W hW G' hfree'
    classical
    rcases le_or_gt κ ℵ₀ with hle | hgt
    · have hcnt : Countable W := Cardinal.mk_le_aleph0_iff.mp (hW ▸ hle)
      obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
      exact ⟨Coloring.mk f fun hadj ↦ fun hEq ↦ G'.ne_of_adj hadj (hf hEq)⟩
    · subst hW
      have hneW : Nonempty W := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans hgt).ne'
      obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #W)
      let M : Ordinal.{u} → Set W := skolemFiltration G' e
      have hex_succ : ∀ v : W, ∃ i < (#W).ord, v ∈ M (i + 1) :=
        skolemFiltration_mem_succ_enum G' e
      let kOrd (v : W) : Ordinal.{u} :=
        wellFounded_lt.min {k | v ∈ M k}
          (let ⟨i, _, hi⟩ := hex_succ v; ⟨i + 1, hi⟩)
      have hk_mem : ∀ v : W, v ∈ M (kOrd v) := fun v ↦
        wellFounded_lt.min_mem {k | v ∈ M k} _
      have hk_not_lt : ∀ (v : W) {j : Ordinal.{u}}, j < kOrd v → v ∉ M j := fun v _ hj hvj ↦
        wellFounded_lt.not_lt_min {k | v ∈ M k} hvj hj
      have hk_succ : ∀ v : W, ∃ i < (#W).ord, kOrd v = i + 1 := fun v ↦ by
        rcases Ordinal.zero_or_succ_or_isSuccLimit (kOrd v) with h0 | ⟨i, hi⟩ | hlim
        · have hv0 : v ∈ M 0 := h0 ▸ hk_mem v
          simp [M, skolemFiltration_zero] at hv0
        · have hi_eq : kOrd v = i + 1 := hi.symm
          obtain ⟨i₀, hi₀_lt, hvi₀⟩ := hex_succ v
          have hk_le : kOrd v ≤ i₀ + 1 :=
            not_lt.mp fun hlt ↦ hk_not_lt v hlt hvi₀
          have hi1_le : i + 1 ≤ i₀ + 1 := hi_eq ▸ hk_le
          have hi_le : i ≤ i₀ := Order.lt_add_one_iff.mp ((Order.lt_succ i).trans_le hi1_le)
          exact ⟨i, hi_le.trans_lt hi₀_lt, hi_eq⟩
        · have hvlim : v ∈ skolemFiltration G' e (kOrd v) := hk_mem v
          rw [skolemFiltration_limit G' e hlim, Set.mem_iUnion₂] at hvlim
          obtain ⟨i, hi_lt, hvi⟩ := hvlim
          exact (hk_not_lt v hi_lt hvi).elim
      let idx (v : W) : Ordinal.{u} := (hk_succ v).choose
      have hidx_lt : ∀ v : W, idx v < (#W).ord := fun v ↦ (hk_succ v).choose_spec.1
      have hk_eq : ∀ v : W, kOrd v = idx v + 1 := fun v ↦ (hk_succ v).choose_spec.2
      have hv_layer : ∀ v : W, v ∈ M (idx v + 1) \ M (idx v) := fun v ↦
        ⟨hk_eq v ▸ hk_mem v, hk_not_lt v (hk_eq v ▸ Order.lt_succ (idx v))⟩
      let layer (i : Ordinal.{u}) : Set W := M (i + 1) \ M i
      have hlayer_col : ∀ i < (#W).ord, Nonempty ((G'.induce (layer i)).Coloring ℕ) := by
        intro i hi
        have hi1_lt : i + 1 < (#W).ord := by
          rw [Cardinal.lt_ord] at hi ⊢
          have hsucc : (i + 1).card ≤ max ℵ₀ i.card := by
            rw [Ordinal.card_add_one]
            rcases lt_or_ge i.card ℵ₀ with hfin | hinf_i
            · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
              rw [hm, ← Nat.cast_one, ← Nat.cast_add]
              exact (Cardinal.natCast_lt_aleph0.le).trans (le_max_left _ _)
            · rw [Cardinal.add_one_eq hinf_i]
              exact le_max_right _ _
          exact hsucc.trans_lt (max_lt hgt hi)
        have hcard_lt : #(layer i) < #W :=
          (Cardinal.mk_subtype_mono Set.sdiff_subset).trans_lt
            (skolemFiltration_card_lt G' e hgt hi1_lt)
        have hfree_layer :
            IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n))
              (G'.induce (layer i))) :=
          ⟨fun c ↦ hfree'.false ((Embedding.induce (layer i)).toCopy.comp c)⟩
        exact ih #(layer i) hcard_lt (layer i) rfl (G'.induce (layer i)) hfree_layer
      let cLayer (i : Ordinal.{u}) : (G'.induce (layer i)).Coloring ℕ :=
        if hi : i < (#W).ord then (hlayer_col i hi).some
        else Coloring.mk (fun _ ↦ 0) (fun {u _} _ _ ↦ by
          exfalso
          have hu : u.1 ∈ M (i + 1) \ M i := u.2
          have hex := hv_layer u.1
          have hlt2 : i < idx u.1 + 1 := by
            by_contra! hge
            exact hu.2 (skolemFiltration_mono G' e hge hex.1)
          have hle_idx : i ≤ idx u.1 := Order.lt_add_one_iff.mp hlt2
          exact hi (hle_idx.trans_lt (hidx_lt u.1)))
      let wfIdx : WellFounded (fun u v : W ↦ idx u < idx v) :=
        InvImage.wf idx wellFounded_lt
      let stepFn : ∀ v : W, (∀ w : W, idx w < idx v → Fin n) → Fin n := fun v rec ↦
        let N : Set W := {w ∈ M (idx v) | G'.Adj v w}
        have hN : N.Finite ∧ N.ncard < n :=
          skolemFiltration_back_degree_lt G' hn hfree' e (idx v) (hv_layer v)
        let used : Finset (Fin n) :=
          hN.1.toFinset.attach.image fun w ↦
            rec w.1 (by
              have hwM : w.1 ∈ M (idx v) := (hN.1.mem_toFinset.mp w.2).1
              by_contra! hge
              exact (hv_layer w.1).2 (skolemFiltration_mono G' e hge hwM))
        have hcard_lt : used.card < Fintype.card (Fin n) := by
          calc used.card
              ≤ hN.1.toFinset.attach.card := Finset.card_image_le
            _ = hN.1.toFinset.card := Finset.card_attach
            _ = N.ncard := (Set.ncard_eq_toFinset_card N hN.1).symm
            _ < n := hN.2
            _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
        have hex : (Finset.univ \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ used :=
            Finset.sdiff_eq_empty_iff_subset.mp hemp
          exact not_le_of_gt hcard_lt (Finset.card_le_card hsub)
        hex.choose
      let g : W → Fin n := wfIdx.fix stepFn
      have hg_ne : ∀ {u v : W}, G'.Adj v u → u ∈ M (idx v) → g v ≠ g u := by
        intro u v hadj huM
        have hgev : g v = stepFn v (fun w _ ↦ g w) := wfIdx.fix_eq stepFn v
        rw [hgev]
        dsimp only [stepFn]
        let N : Set W := {w ∈ M (idx v) | G'.Adj v w}
        let hN : N.Finite ∧ N.ncard < n :=
          skolemFiltration_back_degree_lt G' hn hfree' e (idx v) (hv_layer v)
        let used : Finset (Fin n) :=
          hN.1.toFinset.attach.image fun w ↦ g w.1
        have hcard_lt : used.card < Fintype.card (Fin n) :=
          Finset.card_image_le.trans_lt (by
            rw [Finset.card_attach, ← Set.ncard_eq_toFinset_card N hN.1, Fintype.card_fin]
            exact hN.2)
        have hex : (Finset.univ \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact not_le_of_gt hcard_lt
            (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        have hnotMem : hex.choose ∉ used := (Finset.mem_sdiff.mp hex.choose_spec).2
        intro hEq
        apply hnotMem
        rw [Finset.mem_image]
        exact ⟨⟨u, hN.1.mem_toFinset.mpr ⟨huM, hadj⟩⟩, Finset.mem_attach _ _, hEq.symm⟩
      have hcnt_pair : Countable (ℕ × Fin n) := inferInstance
      obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (ℕ × Fin n)
      let col (v : W) : ℕ := enc (cLayer (idx v) ⟨v, hv_layer v⟩, g v)
      refine ⟨Coloring.mk col fun {u v} hadj ↦ ?_⟩
      intro hEq
      obtain ⟨hc_eq, hg_eq⟩ := Prod.ext_iff.mp (henc hEq)
      rcases lt_trichotomy (idx u) (idx v) with hlt | heq | hgt_idx
      · have huM : u ∈ M (idx v) :=
          skolemFiltration_mono G' e (Order.add_one_le_iff.mpr hlt) (hv_layer u).1
        exact hg_ne hadj.symm huM hg_eq.symm
      · have hv_in' : v ∈ layer (idx u) := heq ▸ hv_layer v
        have hadj_ind : (G'.induce (layer (idx u))).Adj ⟨u, hv_layer u⟩ ⟨v, hv_in'⟩ := hadj
        have hc_rhs : ∀ (i j : Ordinal.{u}) (hij : i = j) (hvj : v ∈ layer j),
            cLayer j ⟨v, hvj⟩ = cLayer i ⟨v, hij ▸ hvj⟩ := by
          rintro i _ rfl _
          rfl
        exact (cLayer (idx u)).valid hadj_ind
          (hc_eq.trans (hc_rhs (idx u) (idx v) heq (hv_layer v)))
      · have hvM : v ∈ M (idx u) :=
          skolemFiltration_mono G' e (Order.add_one_le_iff.mpr hgt_idx) (hv_layer v).1
        exact hg_ne hadj hvM hg_eq

end KnnFreeCountableChromatic

/-! ### 2. Obligatoriness of Finite Bipartite Graphs -/

section BipartiteObligatory

universe u

/-- For every `1 ≤ n`, `(completeBipartiteGraph (Fin n) (Fin n)).toHypergraph` is `2`-obligatory. -/
theorem completeBipartite_toHypergraph_isObligatory (n : ℕ) (hn : 1 ≤ n) :
    IsObligatory.{u} 2 (completeBipartiteGraph (Fin n) (Fin n)).toHypergraph := by
  intro V H hu hχ
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Set V) ∈ E(H)
      symm := ⟨fun _ _ ⟨hne, he⟩ ↦ ⟨hne.symm, by rwa [Set.pair_comm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hE : E(H) = E(G.toHypergraph) := by
    ext e
    rw [SimpleGraph.mem_toHypergraph_edgeSet_iff]
    refine ⟨fun he ↦ ?_, ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp (hu.ncard_eq he)
      exact ⟨u, v, ⟨huv, he⟩, rfl⟩
    · rintro ⟨u, v, ⟨_, he⟩, rfl⟩
      exact he
  have hnot_free : ¬ IsEmpty (SimpleGraph.Copy (completeBipartiteGraph (Fin n) (Fin n)) G) := by
    intro hfree
    have hle0 := countable_chromatic_of_completeBipartite_free G hn hfree
    obtain ⟨c⟩ := simpleGraph_cardinalChromaticNumber_le_aleph0_iff.mp hle0
    have hprop : H.IsProperColoring c := by
      intro e he
      obtain ⟨u, v, hadj, rfl⟩ := SimpleGraph.mem_toHypergraph_edgeSet_iff.mp (hE ▸ he)
      exact ⟨u, by simp, v, by simp, c.valid hadj⟩
    exact ((hasTwoLeEdges_of_isUniform hu le_rfl).aleph_one_le_cardinalChromaticNumber_iff.mp hχ)
      ⟨c, hprop⟩
  obtain ⟨c⟩ := not_isEmpty_iff.mp hnot_free
  let i₀ : Fin n := ⟨0, hn⟩
  have hrange_sub : Set.range c ⊆ V(H) := by
    rintro _ ⟨w, rfl⟩
    cases w with
    | inl r =>
      have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl r) (Sum.inr i₀) := by simp
      exact H.mem_vertexSet_of_mem_edgeSet (c.toHom.map_adj hadj).2 (by simp)
    | inr s =>
      have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl i₀) (Sum.inr s) := by simp
      exact H.mem_vertexSet_of_mem_edgeSet (c.toHom.map_adj hadj).2 (by simp)
  let H' : Hypergraph V :=
    { vertexSet := Set.range c
      edgeSet := (fun p : Fin n × Fin n ↦ ({c (Sum.inl p.1), c (Sum.inr p.2)} : Set V)) '' Set.univ
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨⟨r, s⟩, -, rfl⟩ x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨Sum.inl r, rfl⟩
        · exact ⟨Sum.inr s, rfl⟩ }
  have hsub : H'.IsSubhypergraph H :=
    Hypergraph.isSubhypergraph_iff.mpr
      ⟨hrange_sub, by
        rintro _ ⟨⟨r, s⟩, -, rfl⟩
        have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl r) (Sum.inr s) := by simp
        exact (c.toHom.map_adj hadj).2⟩
  let toEquiv : V((completeBipartiteGraph (Fin n) (Fin n)).toHypergraph) ≃ V(H') :=
    (Equiv.Set.univ _).trans (Equiv.ofInjective c c.injective)
  refine ⟨H', hsub, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext s
  simp only [Hypergraph.mapSet_def, Set.mem_image, SimpleGraph.mem_toHypergraph_edgeSet_iff, H',
    Set.mem_univ, true_and]
  have hpair : ∀ u v : Fin n ⊕ Fin n,
      (Subtype.val '' (toEquiv '' (Subtype.val ⁻¹' ({u, v} : Set (Fin n ⊕ Fin n)) :
        Set V((completeBipartiteGraph (Fin n) (Fin n)).toHypergraph)))) =
        ({c u, c v} : Set V) := by
    intro u v
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨a, _⟩, (rfl | rfl), rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨toEquiv ⟨u, Set.mem_univ u⟩, ⟨⟨u, Set.mem_univ u⟩, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨toEquiv ⟨v, Set.mem_univ v⟩, ⟨⟨v, Set.mem_univ v⟩, Or.inr rfl, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, v, hadj, rfl⟩, rfl⟩
    rw [hpair u v]
    rcases u with r | s₀ <;> rcases v with r' | s'
    · simp at hadj
    · exact ⟨(r, s'), rfl⟩
    · exact ⟨(r', s₀), Set.pair_comm _ _⟩
    · simp at hadj
  · rintro ⟨⟨r, s₀⟩, rfl⟩
    exact ⟨{Sum.inl r, Sum.inr s₀}, ⟨Sum.inl r, Sum.inr s₀, by simp, rfl⟩,
      hpair (Sum.inl r) (Sum.inr s₀)⟩

/-- For every `1 ≤ n`, the `2`-uniform expansion `completeBipartiteExpansion n 2` is
`2`-obligatory. -/
theorem completeBipartite_two_isObligatory (n : ℕ) (hn : 1 ≤ n) :
    IsObligatory.{u} 2 (completeBipartiteExpansion n 2) :=
  (isObligatory_congr (graphExpansionTwoIso (completeBipartiteGraph (Fin n) (Fin n)))).mpr
    (completeBipartite_toHypergraph_isObligatory n hn)

/-- Every finite bipartite graph `F` embeds as a `SimpleGraph.Copy` into
`completeBipartiteGraph (Fin m) (Fin m)` for `m = max 1 (Nat.card W)`. -/
private lemma exists_copy_completeBipartite_of_isBipartite {W : Type*} [Finite W]
    {F : SimpleGraph W} (hbip : F.IsBipartite) :
    ∃ m : ℕ, 1 ≤ m ∧ Nonempty (SimpleGraph.Copy F (completeBipartiteGraph (Fin m) (Fin m))) := by
  obtain ⟨c⟩ := hbip
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFinOfCardEq rfl
  let m : ℕ := max 1 (Nat.card W)
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hmW : Nat.card W ≤ m := le_max_right 1 _
  let embFin : W ↪ Fin m := eW.toEmbedding.trans (Fin.castLEOrderEmb hmW).toEmbedding
  let f : W → Fin m ⊕ Fin m := fun w ↦
    if (c w : Fin 2).1 = 0 then Sum.inl (embFin w) else Sum.inr (embFin w)
  have hf_inj : Function.Injective f := by
    intro u v hEq
    dsimp only [f] at hEq
    by_cases hu : (c u : Fin 2).1 = 0 <;> by_cases hv : (c v : Fin 2).1 = 0
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact embFin.injective (Sum.inl.inj hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact (Sum.inl_ne_inr hEq).elim
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact (Sum.inr_ne_inl hEq).elim
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact embFin.injective (Sum.inr.inj hEq)
  refine ⟨m, hm1, ⟨{ toHom := ⟨f, fun {u v} hadj ↦ ?_⟩, injective' := hf_inj }⟩⟩
  have hne : c u ≠ c v := c.valid hadj
  have hval_ne : (c u : Fin 2).1 ≠ (c v : Fin 2).1 := fun h ↦ hne (Fin.ext h)
  have hlt_u : (c u : Fin 2).1 < 2 := (c u).2
  have hlt_v : (c v : Fin 2).1 < 2 := (c v).2
  dsimp only [f]
  by_cases hu0 : (c u : Fin 2).1 = 0
  · have hv1 : (c v : Fin 2).1 ≠ 0 := fun hv0 ↦ hval_ne (hu0.trans hv0.symm)
    simp [hu0, hv1]
  · have hv0 : (c v : Fin 2).1 = 0 := by omega
    simp [hu0, hv0]

/-- Every finite bipartite simple graph `F` has `2`-obligatory `graphExpansion F 2`. -/
theorem isBipartite_graphExpansion_two_isObligatory {W : Type*} [Finite W] {F : SimpleGraph W}
    (hbip : F.IsBipartite) : IsObligatory.{u} 2 (graphExpansion F 2) := by
  obtain ⟨m, hm1, ⟨c⟩⟩ := exists_copy_completeBipartite_of_isBipartite hbip
  exact IsObligatory.of_simpleGraph_copy c 2 (completeBipartite_two_isObligatory m hm1)

/-- Every finite bipartite simple graph `F` is `2`-obligatory as `F.toHypergraph`. -/
theorem isBipartite_isObligatory {W : Type*} [Finite W] {F : SimpleGraph W}
    (hbip : F.IsBipartite) : IsObligatory.{u} 2 F.toHypergraph :=
  (isObligatory_congr (graphExpansionTwoIso F)).mp
    (isBipartite_graphExpansion_two_isObligatory hbip)

end BipartiteObligatory

/-! ### 3. Erdős–Hajnal Characterization of Obligatory Graphs (Theorem 1.1) -/

section ErdosHajnalCharacterization

universe u

/-- **Erdős–Hajnal characterization of obligatory graphs**: a finite simple graph `F` is
`2`-obligatory (`IsObligatory.{u} 2 F.toHypergraph`) if and only if `F` is bipartite. -/
theorem erdos_hajnal_obligatory_iff {W : Type*} [Finite W] (F : SimpleGraph W) :
    IsObligatory.{u} 2 F.toHypergraph ↔ F.IsBipartite := by
  refine ⟨fun hobl ↦ ?_, isBipartite_isObligatory⟩
  by_contra hnbip
  have hfin : Fintype W := Fintype.ofFinite W
  obtain ⟨u₀, c₀, _, hodd, hlen_eq⟩ := F.exists_oddGirth_eq_length hnbip
  let k : ℕ := max 1 (Nat.card W)
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hlen_le : c₀.length ≤ Nat.card W := by
    rw [← hlen_eq, Nat.card_eq_fintype_card]
    exact F.oddGirth_le_card hnbip
  have hlen_lt : c₀.length < 2 * k + 1 := by
    have hkW : Nat.card W ≤ k := le_max_right 1 _
    omega
  let α : Type u := (Order.succ (Cardinal.beth ((k - 1 : ℕ) : Ordinal.{u}))).ord.ToType
  have hα : Order.succ (Cardinal.beth ((k - 1 : ℕ) : Ordinal.{u})) ≤ #α :=
    (Cardinal.mk_ord_toType _).ge
  have hχ : Cardinal.aleph 1 ≤ cardinalChromaticNumber (shiftGraph k α).toHypergraph :=
    aleph_one_le_chromaticNumber_shiftGraph hk1 hα
  obtain ⟨H', hH'sub, ⟨ψ⟩⟩ := hobl _ (shiftGraph k α).toHypergraph
    (shiftGraph k α).toHypergraph_isUniform hχ
  let emb : W → {x : Fin k → α // StrictMono x} :=
    fun w ↦ (ψ.toEquiv ⟨w, Set.mem_univ w⟩).1
  have hemb_inj : Function.Injective emb := by
    intro w₁ w₂ hEq
    have hsub_eq : ψ.toEquiv ⟨w₁, Set.mem_univ w₁⟩ = ψ.toEquiv ⟨w₂, Set.mem_univ w₂⟩ :=
      Subtype.ext hEq
    exact congrArg Subtype.val (ψ.toEquiv.injective hsub_eq)
  let hom : F →g shiftGraph k α :=
    { toFun := emb
      map_rel' := by
        intro w₁ w₂ hadj
        have he_mem : ({w₁, w₂} : Set W) ∈ E(F.toHypergraph) :=
          SimpleGraph.mem_toHypergraph_edgeSet_iff.mpr ⟨w₁, w₂, hadj, rfl⟩
        have hmap_mem : Hypergraph.mapSet ψ.toEquiv {w₁, w₂} ∈ E(H') :=
          ψ.map_edgeSet ▸ Set.mem_image_of_mem _ he_mem
        have hpair_eq : Hypergraph.mapSet ψ.toEquiv {w₁, w₂} = {emb w₁, emb w₂} := by
          ext z
          simp only [Hypergraph.mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨a, _⟩, (rfl | rfl), rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨w₁, Set.mem_univ w₁⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨w₂, Set.mem_univ w₂⟩, Or.inr rfl, rfl⟩
        have he_shift : ({emb w₁, emb w₂} : Set _) ∈ E((shiftGraph k α).toHypergraph) :=
          hH'sub.2 (hpair_eq ▸ hmap_mem)
        obtain ⟨x, y, hxy, hpair⟩ := SimpleGraph.mem_toHypergraph_edgeSet_iff.mp he_shift
        have hmem₁ : emb w₁ ∈ ({x, y} : Set _) := hpair ▸ Set.mem_insert _ _
        have hmem₂ : emb w₂ ∈ ({x, y} : Set _) :=
          hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        have hne_emb : emb w₁ ≠ emb w₂ := fun h ↦ F.ne_of_adj hadj (hemb_inj h)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂
        rcases hmem₁ with h₁ | h₁ <;> rcases hmem₂ with h₂ | h₂
        · exact (hne_emb (h₁.trans h₂.symm)).elim
        · exact h₁ ▸ h₂ ▸ hxy
        · exact h₁ ▸ h₂ ▸ hxy.symm
        · exact (hne_emb (h₁.trans h₂.symm)).elim }
  let p : (shiftGraph k α).Walk (hom u₀) (hom u₀) := c₀.map hom
  have hp_odd : Odd p.length := by simpa [p] using hodd
  have hp_ge := shiftGraph_odd_walk_length_ge hk1 p hp_odd
  simp only [p, SimpleGraph.Walk.length_map] at hp_ge
  omega

/-- Expansion form of the **Erdős–Hajnal characterization**: for every finite simple graph `F`,
`IsObligatory.{u} 2 (graphExpansion F 2) ↔ F.IsBipartite`. -/
theorem erdos_hajnal_graphExpansion_two_obligatory_iff {W : Type*} [Finite W] (F : SimpleGraph W) :
    IsObligatory.{u} 2 (graphExpansion F 2) ↔ F.IsBipartite :=
  (isObligatory_congr (graphExpansionTwoIso F)).trans (erdos_hajnal_obligatory_iff F)

end ErdosHajnalCharacterization

end Papers.arxiv_2403_11223
