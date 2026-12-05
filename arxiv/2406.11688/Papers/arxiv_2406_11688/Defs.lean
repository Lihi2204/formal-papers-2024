module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.Domination.Roman
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Independent `[k]`-Roman Domination: Definitions and Foundational Properties

Formalization of Section 1 of Atílio G. Luiz and Francisco Anderson
Silva Vieira, *Independent `[k]`-Roman Domination on Graphs* (`arXiv:2406.11688v1`), together with
the shared predicate `IsIndepKRomanGraph` from Section 3: ordered level sets
$V_i = \{u \in V(G) : f(u) = i\}$, independent `[k]`-Roman dominating functions (`[k]`-IRDFs) and
$i_{[kR]}(G)$ built on `SimpleGraph.IsIndepDominatingSet` and `SimpleGraph.indepDominationNumber`,
comparison with $\gamma_{[kR]}(G)$, reduced $(V_0, V_k, V_{k + 1})$ partition and weight formulas,
the inactive neighbor dichotomy for $2 \le k$, and introductory witnesses on $P_2$ and $C_6$.

## Main declarations

- **Ordered level sets**: `levelFinset`, `disjoint_levelFinset`, `biUnion_levelFinset_eq_univ`,
  `sum_card_levelFinset_eq_card`, `kRomanWeight_eq_sum_levelFinset`.
- **Independent `[k]`-Roman domination**: `IsIndepKRomanDomFn`, `decidableIsIndepKRomanDomFn`,
  `indepSetKRomanFn`, `isIndepKRomanDomFn_indepSetKRomanFn`, `exists_isIndepKRomanDomFn`,
  `indepKRomanDomNum`, `IsMinIndepKRomanDomFn`, `exists_isMinIndepKRomanDomFn`,
  `IsIndepKRomanDomFn.isIndepDominatingSet_activeSet`, `indepKRomanDomNum_bot`.
- **Foundational inequalities & partition collapse**: `kRomanDomNum_le_indepKRomanDomNum`,
  `levelFinset_eq_empty_of_isIndepKRomanDomFn`,
  `apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn`, `card_levelFinset_zero_add_k_add_succ`,
  `activeFinset_eq_union_levelFinset`, `card_activeFinset_eq_add`,
  `kRomanWeight_eq_of_isIndepKRomanDomFn`, `exists_adj_succ_or_two_le_card_inter_levelFinset_k`.
- **Independent `[k]`-Roman graphs & witnesses**: `IsIndepKRomanGraph`,
  `indepDomNum_pathGraph_two`, `indepKRomanDomNum_pathGraph_two`, `indepDomNum_cycleGraph_six`,
  `indepKRomanDomNum_cycleGraph_six`.

## Source correspondence

- `main.tex`, Section 1, lines 70–79,
  122–125: `levelFinset`, `IsIndepKRomanDomFn`, `indepKRomanDomNum`, `IsMinIndepKRomanDomFn`,
  `IsIndepKRomanDomFn.isIndepDominatingSet_activeSet` (reusing canonical
  `SimpleGraph.IsIndepDominatingSet` and `SimpleGraph.indepDominationNumber`).
- Figures 2a and 2c:
  `indepKRomanDomNum_pathGraph_two`, `indepKRomanDomNum_cycleGraph_six`.
- Proposition 1 (`\label{prop:easyIneqGamma}`, line 179): `kRomanDomNum_le_indepKRomanDomNum`.
- Proposition 2 (`\label{prop:emptyV1idR}`, line 184) and line 189:
  `levelFinset_eq_empty_of_isIndepKRomanDomFn`,
  `apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn`, `card_levelFinset_zero_add_k_add_succ`,
  `activeFinset_eq_union_levelFinset`, `card_activeFinset_eq_add`,
  `kRomanWeight_eq_of_isIndepKRomanDomFn`, `exists_adj_succ_or_two_le_card_inter_levelFinset_k`.
- Section 3 (`\label{sec:bounds}`, line 376): `IsIndepKRomanGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Ordered Level Sets -/

section LevelFinset

variable {V W : Type*}

/-- The **level finset** $V_i = \{u \in V : f(u) = i\}$ of vertices assigned label `i` by `f`. -/
def levelFinset [Fintype V] (f : V → ℕ) (i : ℕ) : Finset V := Finset.univ.filter (f · = i)

lemma levelFinset_def [Fintype V] (f : V → ℕ) (i : ℕ) :
    levelFinset f i = Finset.univ.filter (f · = i) := rfl
@[simp, grind =] lemma mem_levelFinset [Fintype V] {f : V → ℕ} {i : ℕ} {v : V} :
    v ∈ levelFinset f i ↔ f v = i := by simp [levelFinset]
@[simp, norm_cast] lemma coe_levelFinset [Fintype V] (f : V → ℕ) (i : ℕ) :
    (levelFinset f i : Set V) = {v : V | f v = i} := by ext v; simp
lemma levelFinset_eq_empty_iff [Fintype V] {f : V → ℕ} {i : ℕ} :
    levelFinset f i = ∅ ↔ ∀ v : V, f v ≠ i := by simp [Finset.eq_empty_iff_forall_notMem]

/-- Distinct labels determine disjoint level finsets. -/
theorem disjoint_levelFinset [Fintype V] (f : V → ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (levelFinset f i) (levelFinset f j) :=
  Finset.disjoint_left.mpr fun _ hvi hvj ↦
    hij ((mem_levelFinset.mp hvi).symm.trans (mem_levelFinset.mp hvj))

/-- When `∀ v, f v ≤ k + 1`, the level finsets $V_0, \dots, V_{k + 1}$ cover `Finset.univ`. -/
theorem biUnion_levelFinset_eq_univ [Fintype V] [DecidableEq V] {f : V → ℕ} {k : ℕ}
    (hf : ∀ v : V, f v ≤ k + 1) :
    (Finset.range (k + 2)).biUnion (levelFinset f) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelFinset, Finset.mem_univ,
    iff_true]
  exact ⟨f v, Nat.lt_succ_of_le (hf v), rfl⟩

/-- When `∀ v, f v ≤ k + 1`, the sizes of $V_0, \dots, V_{k + 1}$ sum to `Fintype.card V`. -/
theorem sum_card_levelFinset_eq_card [Fintype V] {f : V → ℕ} {k : ℕ} (hf : ∀ v : V, f v ≤ k + 1) :
    ∑ i ∈ Finset.range (k + 2), (levelFinset f i).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ hij ↦ disjoint_levelFinset f hij),
    biUnion_levelFinset_eq_univ hf, Finset.card_univ]

/-- Ordered-partition weight identity $\omega(f) = \sum_{i = 0}^{k + 1} i \, |V_i|$. -/
theorem kRomanWeight_eq_sum_levelFinset [Fintype V] {f : V → ℕ} {k : ℕ}
    (hf : ∀ v : V, f v ≤ k + 1) :
    kRomanWeight f = ∑ i ∈ Finset.range (k + 2), i * (levelFinset f i).card :=
  kRomanWeight_eq_sum_range_mul_card_filter hf

/-- Reindexing along an equivalence preserves level-finset cardinalities. -/
@[simp] theorem card_levelFinset_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℕ)
    (i : ℕ) : (levelFinset (f ∘ e) i).card = (levelFinset f i).card := by
  have hmap : (levelFinset (f ∘ e) i).map e.toEmbedding = levelFinset f i := by
    ext w; simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_levelFinset, Function.comp_apply]
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ hv,
      fun hw ↦ ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩⟩
  rw [← hmap, Finset.card_map]

end LevelFinset

/-! ### 2. Independent `[k]`-Roman Dominating Functions and Domination Number -/

section IndepKRoman

variable {V W : Type*}

/-- A function `f : V → ℕ` is an **independent `[k]`-Roman dominating function** (`[k]`-IRDF) on a
finite simple graph `G` if `f` is a `[k]`-RDF of `G` and `activeSet f` is independent in `G`. -/
def IsIndepKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  G.IsKRomanDomFn k f ∧ G.IsIndepSet (activeSet f)

lemma isIndepKRomanDomFn_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsIndepKRomanDomFn G k f = (G.IsKRomanDomFn k f ∧ G.IsIndepSet (activeSet f)) := rfl
@[grind =] lemma isIndepKRomanDomFn_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsIndepKRomanDomFn G k f ↔ G.IsKRomanDomFn k f ∧ G.IsIndepSet (activeSet f) := Iff.rfl
lemma IsIndepKRomanDomFn.isKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsIndepKRomanDomFn G k f) : G.IsKRomanDomFn k f := hf.1
lemma IsIndepKRomanDomFn.isIndepSet_activeSet [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsIndepKRomanDomFn G k f) : G.IsIndepSet (activeSet f) := hf.2

/-- Decidability of `IsIndepKRomanDomFn` on a finite decidable simple graph. -/
instance decidableIsIndepKRomanDomFn [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (f : V → ℕ) : Decidable (IsIndepKRomanDomFn G k f) :=
  decidable_of_iff (G.IsKRomanDomFn k f ∧ ∀ u v : V, 1 ≤ f u → 1 ≤ f v → ¬ G.Adj u v) (by
    rw [isIndepKRomanDomFn_iff]; refine and_congr_right' ⟨?_, ?_⟩
    · rintro h u hu v hv - hadj; exact h u v hu hv hadj
    · rintro h u v hu hv hadj; exact h hu hv hadj.ne hadj)

/-- Precomposing with a graph isomorphism preserves and reflects `[k]`-IRDFs. -/
theorem Iso.isIndepKRomanDomFn_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {f : W → ℕ} :
    IsIndepKRomanDomFn G k (f ∘ e) ↔ IsIndepKRomanDomFn H k f := by
  refine and_congr e.isKRomanDomFn_comp_iff ⟨?_, ?_⟩
  · rintro h a ha b hb hab hadj
    exact h (by simpa using ha) (by simpa using hb) (e.symm.injective.ne hab)
      (e.symm.map_adj_iff.mpr hadj)
  · rintro h u hu v hv huv hadj; exact h hu hv (e.injective.ne huv) (e.map_adj_iff.mpr hadj)

/-- For `1 ≤ k`, the active set of any `[k]`-IRDF is an independent dominating set of `G`. -/
theorem IsIndepKRomanDomFn.isIndepDominatingSet_activeSet [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    G.IsIndepDominatingSet (activeSet f) :=
  ⟨hf.isIndepSet_activeSet, hf.isKRomanDomFn.isDominatingSet_activeSet hk⟩

lemma IsIndepKRomanDomFn.isIndepDominatingSet_activeFinset [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    G.IsIndepDominatingSet (activeFinset f : Set V) :=
  (coe_activeFinset f).symm ▸ hf.isIndepDominatingSet_activeSet hk

/-- The `(0, k + 1)`-labeling assigning `k + 1` on `S : Finset V` and `0` outside `S`. -/
noncomputable def indepSetKRomanFn (k : ℕ) (S : Finset V) : V → ℕ := by
  classical exact fun v ↦ if v ∈ S then k + 1 else 0

lemma indepSetKRomanFn_def [DecidableEq V] (k : ℕ) (S : Finset V) (v : V) :
    indepSetKRomanFn k S v = if v ∈ S then k + 1 else 0 := by
  unfold indepSetKRomanFn; split_ifs <;> rfl
@[simp] lemma indepSetKRomanFn_of_mem {k : ℕ} {S : Finset V} {v : V} (hv : v ∈ S) :
    indepSetKRomanFn k S v = k + 1 := by unfold indepSetKRomanFn; simp [hv]
@[simp] lemma indepSetKRomanFn_of_notMem {k : ℕ} {S : Finset V} {v : V} (hv : v ∉ S) :
    indepSetKRomanFn k S v = 0 := by unfold indepSetKRomanFn; simp [hv]
@[simp] lemma activeSet_indepSetKRomanFn (k : ℕ) (S : Finset V) :
    activeSet (indepSetKRomanFn k S) = (S : Set V) := by ext v; by_cases hv : v ∈ S <;> simp [hv]
@[simp] lemma levelFinset_indepSetKRomanFn_succ [Fintype V] (k : ℕ) (S : Finset V) :
    levelFinset (indepSetKRomanFn k S) (k + 1) = S := by ext v; by_cases hv : v ∈ S <;> simp [hv]
@[simp] lemma levelFinset_indepSetKRomanFn_of_pos_of_le [Fintype V] {k i : ℕ} (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ k) (S : Finset V) : levelFinset (indepSetKRomanFn k S) i = ∅ := by
  ext v; by_cases hv : v ∈ S <;> simp [hv] <;> omega

/-- Assigning `k + 1` on an independent dominating finset `S` and `0` elsewhere gives a `[k]`-IRDF
for every `k : ℕ`. -/
theorem isIndepKRomanDomFn_indepSetKRomanFn [Fintype V] {G : SimpleGraph V} (k : ℕ)
    {S : Finset V} (hS : G.IsIndepDominatingSet (S : Set V)) :
    IsIndepKRomanDomFn G k (indepSetKRomanFn k S) := by
  refine ⟨isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
  · by_cases hmem : v ∈ S
    · rw [indepSetKRomanFn_of_mem hmem]
    · rw [indepSetKRomanFn_of_notMem hmem]; omega
  · have hvnot : v ∉ S := fun hmem ↦ by rw [indepSetKRomanFn_of_mem hmem] at hv; omega
    obtain ⟨w, hwS, hadj⟩ := hS.isDominatingSet v hvnot
    have hpos : 1 ≤ (G.activeNeighborFinset (indepSetKRomanFn k S) v).card :=
      Finset.card_pos.mpr ⟨w, mem_activeNeighborFinset.mpr
        ⟨hadj, by rw [indepSetKRomanFn_of_mem hwS]; omega⟩⟩
    have hsum : ∑ u ∈ G.activeNeighborFinset (indepSetKRomanFn k S) v, indepSetKRomanFn k S u =
        (G.activeNeighborFinset (indepSetKRomanFn k S) v).card * (k + 1) := by
      rw [Finset.sum_congr rfl fun u hu ↦ ?_, Finset.sum_const, smul_eq_mul]
      have hu_pos := (mem_activeNeighborFinset.mp hu).2
      by_cases huS : u ∈ S
      · exact indepSetKRomanFn_of_mem huS
      · rw [indepSetKRomanFn_of_notMem huS] at hu_pos; omega
    rw [indepSetKRomanFn_of_notMem hvnot, zero_add, hsum]; nlinarith
  · rw [activeSet_indepSetKRomanFn]; exact hS.isIndepSet

/-- The weight of `indepSetKRomanFn k S` equals `(k + 1) * S.card`. -/
@[simp] theorem kRomanWeight_indepSetKRomanFn [Fintype V] (k : ℕ) (S : Finset V) :
    kRomanWeight (indepSetKRomanFn k S) = (k + 1) * S.card := by
  classical
  rw [kRomanWeight_def, Finset.sum_congr rfl fun v _ ↦ indepSetKRomanFn_def k S v,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- Every finite simple graph admits an independent `[k]`-Roman dominating function. -/
theorem exists_isIndepKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, IsIndepKRomanDomFn G k f :=
  let ⟨S, hS, _⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  ⟨indepSetKRomanFn k S, isIndepKRomanDomFn_indepSetKRomanFn k hS⟩

/-- The **independent `[k]`-Roman domination number** $i_{[kR]}(G)$ of a finite simple graph `G`:
the minimum total weight among all `[k]`-IRDFs on `G`. -/
noncomputable def indepKRomanDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {w | ∃ f : V → ℕ, IsIndepKRomanDomFn G k f ∧ kRomanWeight f = w}

lemma indepKRomanDomNum_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    indepKRomanDomNum G k =
      sInf {w | ∃ f : V → ℕ, IsIndepKRomanDomFn G k f ∧ kRomanWeight f = w} := rfl

/-- A `[k]`-IRDF `f` is **minimum** (`IsMinIndepKRomanDomFn`, an $i_{[kR]}(G)$-function) if its
weight attains `indepKRomanDomNum G k`. -/
def IsMinIndepKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  IsIndepKRomanDomFn G k f ∧ kRomanWeight f = indepKRomanDomNum G k

lemma isMinIndepKRomanDomFn_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) :
    IsMinIndepKRomanDomFn G k f =
      (IsIndepKRomanDomFn G k f ∧ kRomanWeight f = indepKRomanDomNum G k) := rfl
@[grind =] lemma isMinIndepKRomanDomFn_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} :
    IsMinIndepKRomanDomFn G k f ↔
      IsIndepKRomanDomFn G k f ∧ kRomanWeight f = indepKRomanDomNum G k := Iff.rfl
lemma IsMinIndepKRomanDomFn.isIndepKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsMinIndepKRomanDomFn G k f) : IsIndepKRomanDomFn G k f := hf.1
lemma IsMinIndepKRomanDomFn.kRomanWeight_eq [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsMinIndepKRomanDomFn G k f) : kRomanWeight f = indepKRomanDomNum G k := hf.2

/-- Every finite simple graph admits a minimum independent `[k]`-Roman dominating function. -/
theorem exists_isMinIndepKRomanDomFn [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, IsMinIndepKRomanDomFn G k f :=
  let ⟨f, hf⟩ := exists_isIndepKRomanDomFn G k
  Nat.sInf_mem (s := {w | ∃ g : V → ℕ, IsIndepKRomanDomFn G k g ∧ kRomanWeight g = w})
    ⟨kRomanWeight f, f, hf, rfl⟩

/-- The independent `[k]`-Roman domination number is at most the weight of any `[k]`-IRDF. -/
theorem indepKRomanDomNum_le_of_isIndepKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) : indepKRomanDomNum G k ≤ kRomanWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

lemma IsMinIndepKRomanDomFn.le_kRomanWeight [Fintype V] {G : SimpleGraph V} {k : ℕ} {f g : V → ℕ}
    (hf : IsMinIndepKRomanDomFn G k f) (hg : IsIndepKRomanDomFn G k g) :
    kRomanWeight f ≤ kRomanWeight g :=
  hf.kRomanWeight_eq.trans_le (indepKRomanDomNum_le_of_isIndepKRomanDomFn hg)

/-- Graph-isomorphism invariance of $i_{[kR]}(G)$. -/
theorem Iso.indepKRomanDomNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : indepKRomanDomNum G k = indepKRomanDomNum H k := by
  rw [indepKRomanDomNum_def, indepKRomanDomNum_def]; congr 1; ext w
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ⟨f ∘ e.symm, (Iso.isIndepKRomanDomFn_comp_iff e.symm).mpr hf,
      (kRomanWeight_comp_equiv e.symm.toEquiv f).trans hw⟩,
    fun ⟨g, hg, hw⟩ ↦ ⟨g ∘ e, (Iso.isIndepKRomanDomFn_comp_iff e).mpr hg,
      (kRomanWeight_comp_equiv e.toEquiv g).trans hw⟩⟩

/-- Precomposing with a graph isomorphism preserves minimum `[k]`-IRDFs. -/
theorem Iso.isMinIndepKRomanDomFn_comp_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {f : W → ℕ} :
    IsMinIndepKRomanDomFn G k (f ∘ e) ↔ IsMinIndepKRomanDomFn H k f := by
  rw [isMinIndepKRomanDomFn_iff, isMinIndepKRomanDomFn_iff, Iso.isIndepKRomanDomFn_comp_iff e,
    Iso.indepKRomanDomNum_eq e k,
    show kRomanWeight (f ∘ e) = kRomanWeight f from kRomanWeight_comp_equiv e.toEquiv f]

@[simp] theorem indepKRomanDomNum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    indepKRomanDomNum G k = 0 :=
  let ⟨_, hf⟩ := exists_isIndepKRomanDomFn G k
  Nat.eq_zero_of_le_zero
    ((indepKRomanDomNum_le_of_isIndepKRomanDomFn hf).trans_eq (by simp [kRomanWeight_def]))

@[simp] theorem indepKRomanDomNum_zero [Fintype V] (G : SimpleGraph V) :
    indepKRomanDomNum G 0 = 0 :=
  Nat.eq_zero_of_le_zero ((indepKRomanDomNum_le_of_isIndepKRomanDomFn (f := fun _ ↦ 0)
    ⟨isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun _ ↦ by omega, fun _ hv ↦ by omega⟩,
      fun _ hu ↦ by simp at hu⟩).trans_eq (by simp [kRomanWeight_def]))

end IndepKRoman

/-! ### 4. Comparison with `[k]`-Roman Domination -/

section Comparison

variable {V : Type*}

/-- Every `[k]`-IRDF is a `[k]`-RDF, so $\gamma_{[kR]}(G) \le i_{[kR]}(G)$ on every finite simple
graph `G`. -/
theorem kRomanDomNum_le_indepKRomanDomNum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kRomanDomNum k ≤ indepKRomanDomNum G k := by
  obtain ⟨f, hf, hwf⟩ := exists_isMinIndepKRomanDomFn G k
  exact (G.kRomanDomNum_le_of_isKRomanDomFn hf.isKRomanDomFn).trans_eq hwf

/-- On an edgeless finite graph `⊥`, $i_{[kR]}(\bot) = k |V|$. -/
@[simp] theorem indepKRomanDomNum_bot [Fintype V] (k : ℕ) :
    indepKRomanDomNum (⊥ : SimpleGraph V) k = k * Fintype.card V :=
  le_antisymm
    ((indepKRomanDomNum_le_of_isIndepKRomanDomFn (f := fun _ ↦ k)
      ⟨isKRomanDomFn_iff_activeNeighborFinset.mpr ⟨fun _ ↦ by omega, fun _ hv ↦ by omega⟩,
        fun _ _ _ _ _ hadj ↦ hadj⟩).trans_eq (by simp [kRomanWeight_def, mul_comm]))
    ((kRomanDomNum_bot (V := V) k).symm.trans_le
      (kRomanDomNum_le_indepKRomanDomNum (⊥ : SimpleGraph V) k))

end Comparison

/-! ### 5. Ordered-Partition Collapse and Weight Formulas -/

section PartitionCollapse

variable {V : Type*}

/-- Any active vertex under a `[k]`-IRDF has empty active open neighborhood. -/
theorem activeNeighborFinset_eq_empty_of_pos [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) {v : V} (hv : 1 ≤ f v) :
    G.activeNeighborFinset f v = ∅ := by
  ext w; simp only [mem_activeNeighborFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hadj hfw ↦ hf.isIndepSet_activeSet hv hfw hadj.ne hadj

/-- Under any `[k]`-IRDF `f`, all intermediate level sets $V_1, \dots, V_{k - 1}$ are empty. -/
theorem levelFinset_eq_empty_of_isIndepKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i < k) :
    levelFinset f i = ∅ := by
  rw [levelFinset_eq_empty_iff]; intro v hfv
  have hemp := activeNeighborFinset_eq_empty_of_pos hf (hfv ▸ hi₁)
  have hb : k ≤ i := by
    simpa [hemp, hfv] using hf.isKRomanDomFn.bound_activeNeighborFinset_of_lt (v := v) (hfv ▸ hi₂)
  omega

/-- Every vertex under a `[k]`-IRDF receives label `0`, `k`, or `k + 1`. -/
theorem apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) (v : V) :
    f v = 0 ∨ f v = k ∨ f v = k + 1 := by
  have hle := hf.isKRomanDomFn.le_add_one v
  rcases eq_zero_or_pos (f v) with hv0 | hvpos
  · exact Or.inl hv0
  · by_cases hlt : f v < k
    · exact absurd (mem_levelFinset.mpr rfl)
        (levelFinset_eq_empty_of_isIndepKRomanDomFn hf hvpos hlt ▸ Finset.notMem_empty v)
    · omega

/-- For `1 ≤ k` and any `[k]`-IRDF `f`, $|V_0| + |V_k| + |V_{k + 1}| = |V|$. -/
theorem card_levelFinset_zero_add_k_add_succ [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    (levelFinset f 0).card + (levelFinset f k).card + (levelFinset f (k + 1)).card =
      Fintype.card V := by
  classical
  have hd0k : Disjoint (levelFinset f 0) (levelFinset f k) := disjoint_levelFinset f (by omega)
  have hd01 : Disjoint (levelFinset f (0 : ℕ) ∪ levelFinset f k) (levelFinset f (k + 1)) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_levelFinset f (by omega), disjoint_levelFinset f (by omega)⟩
  rw [← Finset.card_union_of_disjoint hd0k, ← Finset.card_union_of_disjoint hd01]
  have huniv : levelFinset f 0 ∪ levelFinset f k ∪ levelFinset f (k + 1) = Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_levelFinset, Finset.mem_univ, iff_true]
    exact (apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf v).elim (Or.inl ∘ Or.inl)
      fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr
  rw [huniv, Finset.card_univ]

/-- For `1 ≤ k` and any `[k]`-IRDF `f`, the active finset decomposes as $V_k \cup V_{k + 1}$. -/
theorem activeFinset_eq_union_levelFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    activeFinset f = levelFinset f k ∪ levelFinset f (k + 1) := by
  ext v; simp only [mem_activeFinset, Finset.mem_union, mem_levelFinset]
  rcases apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf v with h | h | h <;> omega

/-- For `1 ≤ k` and any `[k]`-IRDF `f`, $|V_k \cup V_{k + 1}| = |V_k| + |V_{k + 1}|$. -/
theorem card_activeFinset_eq_add [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    (activeFinset f).card = (levelFinset f k).card + (levelFinset f (k + 1)).card := by
  classical
  rw [activeFinset_eq_union_levelFinset hk hf,
    Finset.card_union_of_disjoint (disjoint_levelFinset f (by omega))]

/-- Reduced ordered-partition weight formula $\omega(f) = k |V_k| + (k + 1) |V_{k + 1}|$ for any
`[k]`-IRDF with `1 ≤ k`. -/
theorem kRomanWeight_eq_of_isIndepKRomanDomFn [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    kRomanWeight f = k * (levelFinset f k).card + (k + 1) * (levelFinset f (k + 1)).card := by
  classical
  rw [kRomanWeight_eq_sum_activeFinset, activeFinset_eq_union_levelFinset hk hf,
    Finset.sum_union (disjoint_levelFinset f (by omega))]
  have hsum (m : ℕ) : ∑ v ∈ levelFinset f m, f v = m * (levelFinset f m).card := by
    rw [Finset.sum_congr rfl fun _ hv ↦ mem_levelFinset.mp hv, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [hsum k, hsum (k + 1)]

/-- Active-set weight formula $\omega(f) = k |V_k \cup V_{k + 1}| + |V_{k + 1}|$ for `1 ≤ k`. -/
theorem kRomanWeight_eq_mul_card_activeFinset_add [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hk : 1 ≤ k) (hf : IsIndepKRomanDomFn G k f) :
    kRomanWeight f = k * (activeFinset f).card + (levelFinset f (k + 1)).card := by
  rw [kRomanWeight_eq_of_isIndepKRomanDomFn hk hf, card_activeFinset_eq_add hk hf]; ring

/-- Decidability-free neighbor dichotomy for inactive vertices when `2 ≤ k`: if `f v = 0` under a
`[k]`-IRDF, either `v` has a neighbor labeled `k + 1` or two distinct neighbors labeled `k`. -/
theorem exists_adj_succ_or_exists_ne_adj_eq_k [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} (hf : IsIndepKRomanDomFn G k f) (hk : 2 ≤ k) {v : V} (hv : f v = 0) :
    (∃ w : V, G.Adj v w ∧ f w = k + 1) ∨
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ f u₁ = k ∧ f u₂ = k := by
  by_cases hsucc : ∃ w : V, G.Adj v w ∧ f w = k + 1
  · exact Or.inl hsucc
  · push Not at hsucc; right
    have hall_k : ∀ w ∈ G.activeNeighborFinset f v, f w = k := fun w hw ↦ by
      have ⟨hadj, hpos⟩ := mem_activeNeighborFinset.mp hw
      have hne := hsucc w hadj
      rcases apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf w with h | h | h <;> omega
    have hbound : k + (G.activeNeighborFinset f v).card ≤
        (G.activeNeighborFinset f v).card * k := by
      have hb := hf.isKRomanDomFn.bound_activeNeighborFinset_of_lt (v := v) (by omega)
      have hsum : ∑ w ∈ G.activeNeighborFinset f v, f w =
          (G.activeNeighborFinset f v).card * k := by
        rw [Finset.sum_congr rfl hall_k, Finset.sum_const, smul_eq_mul]
      omega
    have htwo : 1 < (G.activeNeighborFinset f v).card := by
      by_contra! hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc | hc <;> rw [hc] at hbound <;> omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp htwo
    exact ⟨u₁, u₂, hne, (mem_activeNeighborFinset.mp hu₁).1, (mem_activeNeighborFinset.mp hu₂).1,
      hall_k u₁ hu₁, hall_k u₂ hu₂⟩

/-- Finset-intersection neighbor dichotomy for inactive vertices when `2 ≤ k`: if `f v = 0` under
a `[k]`-IRDF, `v` is adjacent either to a vertex in $V_{k + 1}$ or to at least two in $V_k$. -/
theorem exists_adj_succ_or_two_le_card_inter_levelFinset_k [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {f : V → ℕ}
    (hf : IsIndepKRomanDomFn G k f) (hk : 2 ≤ k) {v : V} (hv : f v = 0) :
    (∃ w : V, G.Adj v w ∧ f w = k + 1) ∨ 2 ≤ (G.neighborFinset v ∩ levelFinset f k).card := by
  rcases exists_adj_succ_or_exists_ne_adj_eq_k hf hk hv with hsucc |
      ⟨u₁, u₂, hne, hadj₁, hadj₂, hfu₁, hfu₂⟩
  · exact Or.inl hsucc
  · exact Or.inr (Finset.one_lt_card.mpr
      ⟨u₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u₁).mpr hadj₁, mem_levelFinset.mpr hfu₁⟩,
       u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u₂).mpr hadj₂, mem_levelFinset.mpr hfu₂⟩,
       hne⟩)

end PartitionCollapse

/-! ### 5. Independent `[k]`-Roman Graphs -/

section IndepKRomanGraph

variable {V W : Type*}

/-- A finite simple graph `G` is **independent `[k]`-Roman** if $i_{[kR]}(G) = (k + 1) \, i(G)$. -/
def IsIndepKRomanGraph [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  indepKRomanDomNum G k = (k + 1) * G.indepDominationNumber

lemma isIndepKRomanGraph_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsIndepKRomanGraph G k = (indepKRomanDomNum G k = (k + 1) * G.indepDominationNumber) := rfl
@[grind =] lemma isIndepKRomanGraph_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    IsIndepKRomanGraph G k ↔ indepKRomanDomNum G k = (k + 1) * G.indepDominationNumber := Iff.rfl

/-- Graph isomorphisms preserve the independent `[k]`-Roman property. -/
theorem Iso.isIndepKRomanGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : IsIndepKRomanGraph G k ↔ IsIndepKRomanGraph H k := by
  simp only [isIndepKRomanGraph_def, Iso.indepKRomanDomNum_eq e k, e.indepDominationNumber_eq]

end IndepKRomanGraph

/-! ### 6. Introductory Graph Witnesses -/

section Witnesses

private lemma isIndepDominatingSet_pathGraph_two_zero :
    (pathGraph 2).IsIndepDominatingSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
  refine ⟨by simp [Set.subsingleton_singleton.pairwise], fun u hu ↦ ?_⟩
  fin_cases u
  · simp at hu
  · exact ⟨0, by simp, by simp [pathGraph_adj]⟩

/-- The two-vertex path $P_2 = \mathrm{pathGraph}\; 2$ has independent domination number `1`. -/
theorem indepDomNum_pathGraph_two : (pathGraph 2).indepDominationNumber = 1 :=
  le_antisymm
    ((pathGraph 2).indepDominationNumber_le_of_isIndepDominatingSet
      isIndepDominatingSet_pathGraph_two_zero)
    ((pathGraph 2).one_le_dominationNumber_of_nonempty.trans
      (pathGraph 2).dominationNumber_le_indepDominationNumber)

/-- For every `1 ≤ k`, $i_{[kR]}(P_2) = k + 1$. -/
theorem indepKRomanDomNum_pathGraph_two {k : ℕ} (hk : 1 ≤ k) :
    indepKRomanDomNum (pathGraph 2) k = k + 1 :=
  le_antisymm
    ((indepKRomanDomNum_le_of_isIndepKRomanDomFn
      (isIndepKRomanDomFn_indepSetKRomanFn k isIndepDominatingSet_pathGraph_two_zero)).trans_eq
      (by simp))
    ((kRomanDomNum_pathGraph_two hk).symm.trans_le
      (kRomanDomNum_le_indepKRomanDomNum (pathGraph 2) k))

/-- The two-vertex path $P_2$ is an independent `[k]`-Roman graph for every `1 ≤ k`. -/
theorem isIndepKRomanGraph_pathGraph_two {k : ℕ} (hk : 1 ≤ k) :
    IsIndepKRomanGraph (pathGraph 2) k := by
  rw [isIndepKRomanGraph_iff, indepKRomanDomNum_pathGraph_two hk, indepDomNum_pathGraph_two,
    mul_one]

private lemma isIndepDominatingSet_cycleGraph_six_pair :
    (cycleGraph 6).IsIndepDominatingSet (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
  refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
  · revert u v; decide
  · revert u; decide

private lemma closedNeighborFinset_cycleGraph_six_sum (f : Fin 6 → ℕ) (v : Fin 6) :
    ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u = f v + f (v - 1) + f (v + 1) := by
  have h1 : v ∉ ({v - 1, v + 1} : Finset (Fin 6)) := by fin_cases v <;> decide
  have h2 : v - 1 ≠ v + 1 := by fin_cases v <;> decide
  rw [closedNeighborFinset_def, cycleGraph_neighborFinset, Finset.sum_insert h1,
    Finset.sum_pair h2, add_assoc]

/-- The `6`-cycle $C_6 = \mathrm{cycleGraph}\; 6$ has independent domination number `2`. -/
theorem indepDomNum_cycleGraph_six : (cycleGraph 6).indepDominationNumber = 2 := by
  apply le_antisymm
  · exact ((cycleGraph 6).indepDominationNumber_le_of_isIndepDominatingSet
      isIndepDominatingSet_cycleGraph_six_pair).trans_eq (by decide)
  · obtain ⟨S, hS, hcard⟩ :=
      (cycleGraph 6).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have huniv := ((cycleGraph 6).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp
      hS.isDominatingSet
    have h6 : 6 ≤ ∑ u ∈ S, ((cycleGraph 6).closedNeighborFinset u).card := by
      have hc := Finset.card_biUnion_le (s := S) (t := (cycleGraph 6).closedNeighborFinset)
      rwa [← finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset, huniv] at hc
    have h3 (u : Fin 6) : ((cycleGraph 6).closedNeighborFinset u).card = 3 := by
      simpa using closedNeighborFinset_cycleGraph_six_sum (fun _ ↦ 1) u
    rw [Finset.sum_congr rfl fun u _ ↦ h3 u, Finset.sum_const, smul_eq_mul] at h6
    omega

/-- For every `1 ≤ k`, $i_{[kR]}(C_6) = 2(k + 1)$. -/
theorem indepKRomanDomNum_cycleGraph_six {k : ℕ} (hk : 1 ≤ k) :
    indepKRomanDomNum (cycleGraph 6) k = 2 * (k + 1) := by
  apply le_antisymm
  · have hpair : ({1, 4} : Finset (Fin 6)).card = 2 := by decide
    exact (indepKRomanDomNum_le_of_isIndepKRomanDomFn
      (isIndepKRomanDomFn_indepSetKRomanFn k isIndepDominatingSet_cycleGraph_six_pair)).trans_eq
      (by rw [kRomanWeight_indepSetKRomanFn, hpair, mul_comm])
  · obtain ⟨f, hf, hwf⟩ := exists_isMinIndepKRomanDomFn (cycleGraph 6) k
    rw [← hwf]
    by_cases hcard : 3 ≤ (activeFinset f).card
    · rw [kRomanWeight_eq_mul_card_activeFinset_add hk hf]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hnot01 : ¬ ((0 : Fin 6) ∈ activeFinset f ∧ (1 : Fin 6) ∈ activeFinset f) :=
          fun ⟨h0, h1⟩ ↦ hf.isIndepSet_activeSet (mem_activeFinset.mp h0)
            (mem_activeFinset.mp h1) (by decide) (by decide)
        obtain ⟨u, hu0⟩ : ∃ u : Fin 6, f u = 0 :=
          if h0 : (0 : Fin 6) ∈ activeFinset f then
            ⟨1, by simpa using fun h1 ↦ hnot01 ⟨h0, mem_activeFinset.mpr h1⟩⟩
          else ⟨0, by simpa using h0⟩
        obtain ⟨v, -, hfv2⟩ := (isKRomanDomFn_one_iff.mp hf.isKRomanDomFn).2 u hu0
        have : 1 ≤ (levelFinset f 2).card :=
          Finset.card_pos.mpr ⟨v, mem_levelFinset.mpr hfv2⟩
        change 2 * (1 + 1) ≤ 1 * (activeFinset f).card + (levelFinset f 2).card
        omega
      · nlinarith
    · have htriple : ∑ v : Fin 6, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u =
          3 * kRomanWeight f := by
        simp only [closedNeighborFinset_cycleGraph_six_sum, kRomanWeight_def, Fin.sum_univ_six]
        change (f 0 + f 5 + f 1) + (f 1 + f 0 + f 2) + (f 2 + f 1 + f 3) + (f 3 + f 2 + f 4) +
            (f 4 + f 3 + f 5) + (f 5 + f 4 + f 0) = 3 * (f 0 + f 1 + f 2 + f 3 + f 4 + f 5)
        omega
      have hpart : (levelFinset f 0).card + (activeFinset f).card = 6 := by
        have := card_levelFinset_zero_add_k_add_succ hk hf
        have := card_activeFinset_eq_add hk hf
        have : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6; omega
      have hsplit : ∑ v : Fin 6, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u =
          (∑ v ∈ levelFinset f 0, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u) +
            ∑ v ∈ activeFinset f, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u := by
        have hunion : levelFinset f 0 ∪ activeFinset f = Finset.univ := by ext v; simp; omega
        rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun v hv0 hvA ↦ by
          have := mem_levelFinset.mp hv0; have := mem_activeFinset.mp hvA; omega)]
      have hsum0 : (levelFinset f 0).card * (k + 1) ≤
          ∑ v ∈ levelFinset f 0, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u := by
        rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun v hv0 ↦ ?_
        have hfv0 := mem_levelFinset.mp hv0
        obtain ⟨w, hwA, hadj⟩ := (hf.isIndepDominatingSet_activeSet hk).isDominatingSet v
          (by simp [hfv0])
        have := Finset.card_pos.mpr ⟨w, mem_activeNeighborFinset.mpr ⟨hadj, hwA⟩⟩
        have := hf.isKRomanDomFn.bound_of_lt (v := v) (by omega); omega
      have hsumA : (activeFinset f).card * k ≤
          ∑ v ∈ activeFinset f, ∑ u ∈ (cycleGraph 6).closedNeighborFinset v, f u := by
        rw [← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun v hvA ↦ ?_
        have hpos := mem_activeFinset.mp hvA
        have hkv : k ≤ f v := by
          rcases apply_eq_zero_or_eq_or_eq_succ_of_isIndepKRomanDomFn hf v with h | h | h <;> omega
        rw [closedNeighborFinset_cycleGraph_six_sum]; omega
      nlinarith

/-- The `6`-cycle $C_6$ is an independent `[k]`-Roman graph for every `1 ≤ k`. -/
theorem isIndepKRomanGraph_cycleGraph_six {k : ℕ} (hk : 1 ≤ k) :
    IsIndepKRomanGraph (cycleGraph 6) k := by
  rw [isIndepKRomanGraph_iff, indepKRomanDomNum_cycleGraph_six hk, indepDomNum_cycleGraph_six,
    mul_comm]

end Witnesses

end Papers.arxiv_2406_11688
