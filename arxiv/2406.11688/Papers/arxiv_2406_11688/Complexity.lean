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

public import PaperLib.Computability.Complexity.PlanarVertexCover
public import Papers.arxiv_2406_11688.GadgetDomination

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Sort

/-!
# Parameterized Decision Languages and $\mathrm{NP}$-Completeness of `[k]`-Roman Domination

Formalization of the decision problems `[k]-ROM-DOM` and `[k]-IROM-DOM` and Theorem 9 from
Section 2 of Atílio G. Luiz and
Francisco Anderson Silva Vieira, *Independent `[k]`-Roman Domination on Graphs*
(`arXiv:2406.11688v1`).

We define the unrestricted decision languages `kRomanDomLanguage k` and `indepKRomanDomLanguage k`
over `SimpleGraph.FinGraph × ℕ` (with `Computability.encodeIndependentSet`) together with their
restrictions to planar bipartite graphs of maximum degree `3` (`IsPlanarBipartiteMaxDegThree`) and
graphs of maximum degree `3` (`IsMaxDegThree`). Using a fixed-width `(k + 1)`-bit unary block
certificate representation, we prove `InNP` membership for every `k : ℕ` under standard Lean
axioms. We then construct the explicit `Fin`-indexed edge-gadget graph `finGadgetGraph` and the
polynomial-time many-one reduction `gadgetReduction k` from
`Computability.twoConnectedPlanarCubicVertexCoverLanguage` under standard Lean axioms, and compose
with Mohar's (2001, Corollary 3.3) planar cubic Vertex Cover reduction
(`Computability.polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover`) to establish
$\mathrm{NP}$-completeness for all `3 ≤ k` (and more generally `2 ≤ k`). Concrete yes- and
no-instances on the `64`-vertex $K_4$ gadget graph certify intended-domain non-vacuity under
standard Lean axioms.

## Main declarations

- **Decision languages & graph-class restrictions**: `kRomanDomLanguage`,
  `mem_kRomanDomLanguage_iff_kRomanDomNum_le`, `indepKRomanDomLanguage`,
  `mem_indepKRomanDomLanguage_iff_indepKRomanDomNum_le`, `IsPlanarBipartiteMaxDegThree`,
  `IsMaxDegThree`, `planarBipartiteMaxDegThreeKRomanDomLanguage`,
  `planarBipartiteMaxDegThreeIndepKRomanDomLanguage`, `maxDegThreeKRomanDomLanguage`,
  `maxDegThreeIndepKRomanDomLanguage`.
- **$\mathrm{NP}$ membership**: `kRomanDomLanguage_inNP`, `indepKRomanDomLanguage_inNP`,
  `planarBipartiteMaxDegThreeKRomanDomLanguage_inNP`,
  `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_inNP`,
  `maxDegThreeKRomanDomLanguage_inNP`, `maxDegThreeIndepKRomanDomLanguage_inNP`.
- **Polynomial-time gadget reduction**: `upperPairs`, `card_upperPairs`, `finGadgetEquiv`,
  `finGadgetGraph`, `finGadgetGraphIso`, `isPlanarBipartiteMaxDegThree_finGadgetGraph`,
  `kRomanDomNum_finGadgetGraph`, `indepKRomanDomNum_finGadgetGraph`, `gadgetReduction`,
  `gadgetReduction_mem_kRomanDom_iff`, `gadgetReduction_mem_indepKRomanDom_iff`,
  `computableInPolyTime_gadgetReduction`,
  `polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_kRomanDom`,
  `polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_indepKRomanDom`.
- **$\mathrm{NP}$-completeness & witnesses**:
  `planarBipartiteMaxDegThreeKRomanDomLanguage_isNPHard`,
  `planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete`,
  `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPHard`,
  `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete`,
  `maxDegThreeKRomanDomLanguage_isNPComplete`, `maxDegThreeIndepKRomanDomLanguage_isNPComplete`,
  `kRomanDomLanguage_isNPComplete`, `indepKRomanDomLanguage_isNPComplete`,
  `k4GadgetYesWitness`, `k4GadgetNoWitness`,
  `exists_mem_and_not_mem_planarBipartiteMaxDegThreeKRomanDomLanguage`,
  `exists_mem_and_not_mem_planarBipartiteMaxDegThreeIndepKRomanDomLanguage`.

## Source correspondence

- `main.tex`, Section 2:
  - Decision problems `[k]-ROM-DOM` and `[k]-IROM-DOM` (lines 209–226): `kRomanDomLanguage`,
    `indepKRomanDomLanguage`, `IsPlanarBipartiteMaxDegThree`, `IsMaxDegThree`,
    `planarBipartiteMaxDegThreeKRomanDomLanguage`,
    `planarBipartiteMaxDegThreeIndepKRomanDomLanguage`.
  - Polynomial-time gadget construction $G \mapsto F$ (lines 225–226, 351–353): `finGadgetGraph`,
    `isPlanarBipartiteMaxDegThree_finGadgetGraph`, `gadgetReduction`,
    `computableInPolyTime_gadgetReduction`.
  - Theorem 9 (`\label{thm:npcompleteness}`, lines 346–354):
    `planarBipartiteMaxDegThreeKRomanDomLanguage_inNP`,
    `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_inNP`,
    `planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete`,
    `planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete`,
    `maxDegThreeKRomanDomLanguage_isNPComplete`,
    `maxDegThreeIndepKRomanDomLanguage_isNPComplete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11688

open SimpleGraph Computability

/-! ### 1. Decision Languages (`[k]-ROM-DOM` and `[k]-IROM-DOM`) and Graph-Class Restrictions -/

section Languages

/-- The **`[k]`-Roman Domination decision language** (`[k]-ROM-DOM`): pairs `I = (⟨n, G⟩, ℓ)` such
that `G` admits a `[k]`-Roman dominating function of total weight at most `ℓ`. -/
@[expose] def kRomanDomLanguage (k : ℕ) : Set (SimpleGraph.FinGraph × ℕ) :=
  {I | ∃ f : Fin I.1.1 → ℕ, I.1.2.IsKRomanDomFn k f ∧ SimpleGraph.kRomanWeight f ≤ I.2}

lemma kRomanDomLanguage_def (k : ℕ) :
    kRomanDomLanguage k =
      {I : SimpleGraph.FinGraph × ℕ |
        ∃ f : Fin I.1.1 → ℕ, I.1.2.IsKRomanDomFn k f ∧ SimpleGraph.kRomanWeight f ≤ I.2} := rfl

@[simp, grind =]
lemma mem_kRomanDomLanguage_iff {k : ℕ} {I : SimpleGraph.FinGraph × ℕ} :
    I ∈ kRomanDomLanguage k ↔
      ∃ f : Fin I.1.1 → ℕ, I.1.2.IsKRomanDomFn k f ∧ SimpleGraph.kRomanWeight f ≤ I.2 :=
  Iff.rfl

/-- Characterization of `kRomanDomLanguage k` via `SimpleGraph.kRomanDomNum`: `(G, ℓ)` belongs to
`kRomanDomLanguage k` if and only if `G.kRomanDomNum k ≤ ℓ`. -/
theorem mem_kRomanDomLanguage_iff_kRomanDomNum_le (k : ℕ) (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ kRomanDomLanguage k ↔ I.1.2.kRomanDomNum k ≤ I.2 := by
  refine ⟨fun ⟨f, hf, hw⟩ ↦ (I.1.2.kRomanDomNum_le_of_isKRomanDomFn hf).trans hw, fun hle ↦ ?_⟩
  obtain ⟨f, hf, hwf⟩ := I.1.2.exists_isMinKRomanDomFn k
  exact ⟨f, hf, hwf.trans_le hle⟩

/-- The **Independent `[k]`-Roman Domination decision language** (`[k]-IROM-DOM`): pairs
`I = (⟨n, G⟩, ℓ)` such that `G` admits an independent `[k]`-Roman dominating function of total
weight at most `ℓ`. -/
@[expose] def indepKRomanDomLanguage (k : ℕ) : Set (SimpleGraph.FinGraph × ℕ) :=
  {I | ∃ f : Fin I.1.1 → ℕ, IsIndepKRomanDomFn I.1.2 k f ∧ SimpleGraph.kRomanWeight f ≤ I.2}

lemma indepKRomanDomLanguage_def (k : ℕ) :
    indepKRomanDomLanguage k =
      {I : SimpleGraph.FinGraph × ℕ |
        ∃ f : Fin I.1.1 → ℕ, IsIndepKRomanDomFn I.1.2 k f ∧ SimpleGraph.kRomanWeight f ≤ I.2} :=
  rfl

@[simp, grind =]
lemma mem_indepKRomanDomLanguage_iff {k : ℕ} {I : SimpleGraph.FinGraph × ℕ} :
    I ∈ indepKRomanDomLanguage k ↔
      ∃ f : Fin I.1.1 → ℕ, IsIndepKRomanDomFn I.1.2 k f ∧ SimpleGraph.kRomanWeight f ≤ I.2 :=
  Iff.rfl

/-- Characterization of `indepKRomanDomLanguage k` via `indepKRomanDomNum`: `(G, ℓ)` belongs to
`indepKRomanDomLanguage k` if and only if `indepKRomanDomNum G k ≤ ℓ`. -/
theorem mem_indepKRomanDomLanguage_iff_indepKRomanDomNum_le (k : ℕ)
    (I : SimpleGraph.FinGraph × ℕ) :
    I ∈ indepKRomanDomLanguage k ↔ indepKRomanDomNum I.1.2 k ≤ I.2 := by
  refine ⟨fun ⟨f, hf, hw⟩ ↦ (indepKRomanDomNum_le_of_isIndepKRomanDomFn hf).trans hw, fun hle ↦ ?_⟩
  obtain ⟨f, hf, hwf⟩ := exists_isMinIndepKRomanDomFn I.1.2 k
  exact ⟨f, hf, hwf.trans_le hle⟩

/-- Structural predicate on `SimpleGraph.FinGraph` selecting Wagner-planar bipartite graphs of
exact maximum degree `3`. -/
@[expose] def IsPlanarBipartiteMaxDegThree (I : SimpleGraph.FinGraph) : Prop :=
  let _ := Classical.decRel I.2.Adj
  I.2.IsWagnerPlanar ∧ I.2.IsBipartite ∧ I.2.maxDegree = 3

lemma isPlanarBipartiteMaxDegThree_def (I : SimpleGraph.FinGraph) :
    IsPlanarBipartiteMaxDegThree I =
      (let _ := Classical.decRel I.2.Adj
       I.2.IsWagnerPlanar ∧ I.2.IsBipartite ∧ I.2.maxDegree = 3) := rfl

@[simp, grind =]
theorem isPlanarBipartiteMaxDegThree_iff (I : SimpleGraph.FinGraph) [inst : DecidableRel I.2.Adj] :
    IsPlanarBipartiteMaxDegThree I ↔ I.2.IsWagnerPlanar ∧ I.2.IsBipartite ∧ I.2.maxDegree = 3 := by
  have h : Classical.decRel I.2.Adj = inst := Subsingleton.elim _ _
  unfold IsPlanarBipartiteMaxDegThree; rw [h]

/-- Structural predicate on `SimpleGraph.FinGraph` selecting graphs of exact maximum degree `3`. -/
@[expose] def IsMaxDegThree (I : SimpleGraph.FinGraph) : Prop :=
  let _ := Classical.decRel I.2.Adj
  I.2.maxDegree = 3

lemma isMaxDegThree_def (I : SimpleGraph.FinGraph) :
    IsMaxDegThree I = (let _ := Classical.decRel I.2.Adj; I.2.maxDegree = 3) := rfl

@[simp, grind =]
theorem isMaxDegThree_iff (I : SimpleGraph.FinGraph) [inst : DecidableRel I.2.Adj] :
    IsMaxDegThree I ↔ I.2.maxDegree = 3 := by
  have h : Classical.decRel I.2.Adj = inst := Subsingleton.elim _ _
  unfold IsMaxDegThree; rw [h]

/-- Every graph satisfying `IsPlanarBipartiteMaxDegThree` has maximum degree `3`. -/
theorem IsPlanarBipartiteMaxDegThree.isMaxDegThree {I : SimpleGraph.FinGraph}
    (hI : IsPlanarBipartiteMaxDegThree I) : IsMaxDegThree I := hI.2.2

/-- `[k]-ROM-DOM` restricted to planar bipartite graphs of maximum degree `3`. -/
abbrev planarBipartiteMaxDegThreeKRomanDomLanguage (k : ℕ) :
    Set (Computability.RestrictedGraphParam IsPlanarBipartiteMaxDegThree) :=
  Computability.restrictGraphLanguage IsPlanarBipartiteMaxDegThree (kRomanDomLanguage k)

/-- `[k]-IROM-DOM` restricted to planar bipartite graphs of maximum degree `3`. -/
abbrev planarBipartiteMaxDegThreeIndepKRomanDomLanguage (k : ℕ) :
    Set (Computability.RestrictedGraphParam IsPlanarBipartiteMaxDegThree) :=
  Computability.restrictGraphLanguage IsPlanarBipartiteMaxDegThree (indepKRomanDomLanguage k)

/-- `[k]-ROM-DOM` restricted to graphs of maximum degree `3`. -/
abbrev maxDegThreeKRomanDomLanguage (k : ℕ) :
    Set (Computability.RestrictedGraphParam IsMaxDegThree) :=
  Computability.restrictGraphLanguage IsMaxDegThree (kRomanDomLanguage k)

/-- `[k]-IROM-DOM` restricted to graphs of maximum degree `3`. -/
abbrev maxDegThreeIndepKRomanDomLanguage (k : ℕ) :
    Set (Computability.RestrictedGraphParam IsMaxDegThree) :=
  Computability.restrictGraphLanguage IsMaxDegThree (indepKRomanDomLanguage k)

end Languages

/-! ### 2. Polynomial-Time Combinators and $\mathrm{NP}$ Membership for All `k : ℕ` -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

section NPMembership

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (i j : ℕ), j < m →
    (L.flatMap f)[i * m + j]? = (L[i]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, i + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (i + 1) * m + j - (f a).length = i * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as i j hj

private lemma length_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ L : List α, (L.flatMap f).length = L.length * m
  | [] => by simp
  | a :: as => by
    simp only [List.flatMap_cons, List.length_append, hf a, length_flatMap_const hf as,
      List.length_cons]
    ring

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private lemma count_range_lt_eq (n m : ℕ) (hmn : m ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < m))).length = m := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
    by_cases h : m ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < m) = false by simp; omega]; simpa using ih h
    · obtain rfl : m = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private def labelAt (k : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
  ((List.range (k + 1)).filter fun b ↦ w.getD (u * (k + 1) + b) false).length

private lemma labelAt_le (k : ℕ) (w : List Bool) (u : ℕ) : labelAt k w u ≤ k + 1 :=
  (List.length_filter_le _ _).trans (by simp)

private lemma poly_labelAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} {fu : α → ℕ} (k : ℕ)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) fw)
    (hu : ComputableInPolyTime ea unaryUnit fu) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ labelAt k (fw x) (fu x)) :=
  (pconst (k + 1)).count_lt
    (pgetD (pfst.comp hw) (padd (pmul (pfst.comp hu) (pconst (k + 1))) psnd))

private def encodeLabelFn {n : ℕ} (k : ℕ) (f : Fin n → ℕ) : List Bool :=
  (List.finRange n).flatMap fun u ↦
    List.replicate (f u) true ++ List.replicate (k + 1 - f u) false

private lemma length_encodeLabelFn {n : ℕ} (k : ℕ) {f : Fin n → ℕ} (hf : ∀ u, f u ≤ k + 1) :
    (encodeLabelFn k f).length = n * (k + 1) := by
  unfold encodeLabelFn
  rw [length_flatMap_const (m := k + 1) (fun u ↦ by simp; have := hf u; omega),
    List.length_finRange]

private lemma labelAt_encodeLabelFn {n : ℕ} (k : ℕ) {f : Fin n → ℕ}
    (hf : ∀ u, f u ≤ k + 1) (u : Fin n) :
    labelAt k (encodeLabelFn k f) u.1 = f u := by
  have hchunk : ∀ a : Fin n,
      (List.replicate (f a) true ++ List.replicate (k + 1 - f a) false).length = k + 1 :=
    fun a ↦ by simp; have := hf a; omega
  have hfin : (List.finRange n)[u.1]? = some u := by
    rw [List.getElem?_eq_getElem (by simp)]; simp
  have hflt : (List.range (k + 1)).filter
      (fun b ↦ (encodeLabelFn k f).getD (u.1 * (k + 1) + b) false) =
      (List.range (k + 1)).filter (fun b ↦ decide (b < f u)) := by
    refine List.filter_congr fun b hb ↦ ?_
    have hblt : b < k + 1 := List.mem_range.mp hb
    rw [List.getD_eq_getElem?_getD]
    unfold encodeLabelFn
    rw [getElem?_flatMap_const hchunk (List.finRange n) u.1 b hblt, hfin, Option.bind_some]
    by_cases hbf : b < f u
    · rw [List.getElem?_append_left (by simpa using hbf), List.getElem?_replicate]; simp [hbf]
    · have hge : f u ≤ b := Nat.le_of_not_lt hbf
      have hsub : b - f u < k + 1 - f u := by omega
      rw [List.getElem?_append_right (by simpa using hge), List.getElem?_replicate]
      simp [hsub, hbf]
  unfold labelAt; rw [hflt]
  exact count_range_lt_eq (k + 1) (f u) (hf u)

private lemma count_blocks_eq_sum (n k : ℕ) (w : List Bool) (Q : ℕ → Bool) :
    ((List.range (n * (k + 1))).filter
      fun idx ↦ Q (idx / (k + 1)) && w.getD idx false).length =
      ∑ u : Fin n, if Q u.1 then labelAt k w u.1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_one_mul, List.range_add, List.filter_append, List.length_append, ih,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    rw [List.filter_map, List.length_map]
    have hcongr : List.filter
        ((fun idx ↦ Q (idx / (k + 1)) && w.getD idx false) ∘ fun x ↦ n * (k + 1) + x)
        (List.range (k + 1)) =
        List.filter (fun b ↦ Q n && w.getD (n * (k + 1) + b) false) (List.range (k + 1)) := by
      refine List.filter_congr fun b hb ↦ ?_
      have hblt : b < k + 1 := List.mem_range.mp hb
      dsimp only [Function.comp_apply]
      rw [show n * (k + 1) + b = b + (k + 1) * n by ring,
        Nat.add_mul_div_left b n (Nat.succ_pos k), Nat.div_eq_of_lt hblt, zero_add]
    rw [hcongr]
    cases Q n <;> simp [labelAt]

private noncomputable def verifyKRomanDom (k : ℕ)
    (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : Bool :=
  let n := p.1.1.1
  let bits := SimpleGraph.encodeFinGraph p.1.1
  let w := p.2
  let tot := ((List.range (n * (k + 1))).filter fun idx ↦
    true && w.getD idx false).length
  decide (tot ≤ p.1.2) &&
    (List.range n).all fun u ↦
      let fu := labelAt k w u
      let act := ((List.range n).filter fun v ↦
        bits.getD (u * n + v) false && decide (1 ≤ labelAt k w v)).length
      let csum := ((List.range (n * (k + 1))).filter fun idx ↦
        (decide (idx / (k + 1) = u) || bits.getD (u * n + idx / (k + 1)) false) &&
          w.getD idx false).length
      decide (k ≤ fu) || decide (k + act ≤ csum)

private lemma poly_verifyKRomanDom (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList encodeIndependentSet (id : List Bool → List Bool)) encodeBool
      (verifyKRomanDom k) := by
  let enc := encodeProdList encodeIndependentSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_independentSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_independentSet
  have htarget : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_independentSet
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hnk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1 * (k + 1)) :=
    pmul hn (pconst (k + 1))
  have htot : ComputableInPolyTime enc unaryUnit
      (fun p ↦ ((List.range (p.1.1.1 * (k + 1))).filter fun idx ↦
        true && p.2.getD idx false).length) :=
    hnk.count_lt ((pconst true).and (pgetD (pfst.comp hw) psnd))
  have hchkTot := ple htot htarget
  have hnU : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hn
  have hnkU : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.1.1.1 * (k + 1)) := pfst.comp hnk
  have hwU : ComputableInPolyTime encU (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have huU : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  have hfu := poly_labelAt k hwU huU
  have hbitsUV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwUV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp hw
  have huUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hvUV : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
  have hadjUV := pgetD hbitsUV (padd (pmul huUV hnUV) hvUV)
  have hactPred := hadjUV.and (ple (pconst 1) (poly_labelAt k hwUV hvUV))
  have hact := hnU.count_lt hactPred
  have hqIdx := pdiv hvUV (pconst (k + 1))
  have hclosedQ := (peq hqIdx huUV).or (pgetD hbitsUV (padd (pmul huUV hnUV) hqIdx))
  have hcsum := hnkU.count_lt (hclosedQ.and (pgetD hwUV hvUV))
  have hdomU := (ple (pconst k) hfu).or (ple (padd (pconst k) hact) hcsum)
  exact hchkTot.and (hn.forall_lt hdomU)

private lemma verifyKRomanDom_eq_true_iff (k : ℕ) (I : SimpleGraph.FinGraph × ℕ) (w : List Bool) :
    verifyKRomanDom k (I, w) = true ↔
      I.1.2.IsKRomanDomFn k (fun u : Fin I.1.1 ↦ labelAt k w u.1) ∧
        SimpleGraph.kRomanWeight (fun u : Fin I.1.1 ↦ labelAt k w u.1) ≤ I.2 := by
  let _ := Classical.decRel I.1.2.Adj
  let f : Fin I.1.1 → ℕ := fun u ↦ labelAt k w u.1
  have htot : ((List.range (I.1.1 * (k + 1))).filter fun idx ↦
      true && w.getD idx false).length = SimpleGraph.kRomanWeight f := by
    rw [count_blocks_eq_sum I.1.1 k w (fun _ ↦ true), SimpleGraph.kRomanWeight_def]; simp [f]
  have hact_eq : ∀ u : Fin I.1.1,
      ((List.range I.1.1).filter fun v ↦
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v) false &&
          decide (1 ≤ labelAt k w v)).length =
        (I.1.2.activeNeighborFinset f u).card := fun u ↦ by
    have hflt : (List.range I.1.1).filter (fun v ↦
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v) false &&
          decide (1 ≤ labelAt k w v)) =
        (List.range I.1.1).filter (fun v ↦
          if hv : v < I.1.1 then decide (I.1.2.Adj u ⟨v, hv⟩) && decide (1 ≤ f ⟨v, hv⟩)
          else false) := by
      refine List.filter_congr fun v hv_mem ↦ ?_
      have hv : v < I.1.1 := List.mem_range.mp hv_mem
      have hbit := encodeFinGraph_getD_entry I.1 u ⟨v, hv⟩
      change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v) false =
        decide (I.1.2.Adj u ⟨v, hv⟩) at hbit
      simp only [hbit, hv, ↓reduceDIte]; rfl
    rw [hflt, count_range_finset_filter I.1.1
      (fun x ↦ decide (I.1.2.Adj u x) && decide (1 ≤ f x))]
    congr 1; ext x; simp
  have hcsum_eq : ∀ u : Fin I.1.1,
      ((List.range (I.1.1 * (k + 1))).filter fun idx ↦
        (decide (idx / (k + 1) = u.1) ||
          (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + idx / (k + 1)) false) &&
          w.getD idx false).length =
        ∑ x ∈ I.1.2.closedNeighborFinset u, f x := fun u ↦ by
    rw [count_blocks_eq_sum I.1.1 k w (fun v ↦
      decide (v = u.1) || (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v) false)]
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun x : Fin I.1.1 ↦ (decide (x.1 = u.1) ||
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + x.1) false) = true)]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_closedNeighborFinset]
    have hbit := encodeFinGraph_getD_entry I.1 u x
    change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + x.1) false =
      decide (I.1.2.Adj u x) at hbit
    rw [hbit]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  unfold verifyKRomanDom
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, htot]
  rw [SimpleGraph.isKRomanDomFn_iff, and_comm]
  refine and_congr_left' ⟨fun hdom ↦ ⟨fun u ↦ labelAt_le k w u.1, fun u hlt ↦ ?_⟩,
    fun ⟨_, hdom⟩ u hu ↦ ?_⟩
  · have h := hdom u.1 u.2
    rw [hact_eq u, hcsum_eq u] at h
    exact h.resolve_left (Nat.not_le.mpr hlt)
  · rw [hact_eq ⟨u, hu⟩, hcsum_eq ⟨u, hu⟩]
    exact (le_or_gt k (labelAt k w u)).imp_right fun hlt ↦ hdom ⟨u, hu⟩ hlt

/-- Unrestricted `[k]-ROM-DOM` (`kRomanDomLanguage k`) belongs to
`InNP encodeIndependentSet` for every `k : ℕ`. -/
theorem kRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP Computability.encodeIndependentSet (kRomanDomLanguage k) := by
  refine inNP_iff.mpr
    ⟨Polynomial.C (k + 1) * Polynomial.X, verifyKRomanDom k, poly_verifyKRomanDom k, fun I ↦ ?_⟩
  simp only [mem_kRomanDomLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    verifyKRomanDom_eq_true_iff]
  refine ⟨fun ⟨f, hf, hw⟩ ↦ ?_, fun ⟨w, _, hf, hw⟩ ↦ ⟨_, hf, hw⟩⟩
  let w := encodeLabelFn k f
  have hfeq : (fun u : Fin I.1.1 ↦ labelAt k w u.1) = f :=
    funext fun u ↦ labelAt_encodeLabelFn k hf.le_add_one u
  refine ⟨w, ?_, ?_⟩
  · rw [length_encodeLabelFn k hf.le_add_one, length_encodeIndependentSet]
    have := Nat.le_mul_self I.1.1; nlinarith
  · rw [hfeq]; exact ⟨hf, hw⟩

/-- Unrestricted `[k]-IROM-DOM` (`indepKRomanDomLanguage k`) belongs to
`InNP encodeIndependentSet` for every `k : ℕ`. -/
theorem indepKRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP Computability.encodeIndependentSet (indepKRomanDomLanguage k) := by
  let enc := encodeProdList encodeIndependentSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_independentSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_independentSet
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hbitsUV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwUV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp hw
  have huUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hvUV : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
  have hadjUV := pgetD hbitsUV (padd (pmul huUV hnUV) hvUV)
  have hactU := ple (pconst 1) (poly_labelAt k hwUV huUV)
  have hactV := ple (pconst 1) (poly_labelAt k hwUV hvUV)
  have hchkIndep := hn.forall_lt ((pfst.comp hn).forall_lt (((hadjUV.and hactU).and hactV).not))
  refine inNP_iff.mpr
    ⟨Polynomial.C (k + 1) * Polynomial.X, _, (poly_verifyKRomanDom k).and hchkIndep, fun I ↦ ?_⟩
  let _ := Classical.decRel I.1.2.Adj
  simp only [mem_indepKRomanDomLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Bool.and_eq_true, verifyKRomanDom_eq_true_iff, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Function.comp_apply]
  constructor
  · rintro ⟨f, ⟨hf, hind⟩, hw⟩
    let w := encodeLabelFn k f
    have hfeq : (fun u : Fin I.1.1 ↦ labelAt k w u.1) = f :=
      funext fun u ↦ labelAt_encodeLabelFn k hf.le_add_one u
    refine ⟨w, ?_, ?_, fun u hu v hv ↦ ?_⟩
    · rw [length_encodeLabelFn k hf.le_add_one, length_encodeIndependentSet]
      have := Nat.le_mul_self I.1.1; nlinarith
    · rw [hfeq]; exact ⟨hf, hw⟩
    · by_cases hadj : I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
      · by_cases hfu : 1 ≤ labelAt k w u
        · right; intro hfv
          have hfu' : 1 ≤ f ⟨u, hu⟩ := by
            simpa [w, labelAt_encodeLabelFn k hf.le_add_one ⟨u, hu⟩] using hfu
          have hfv' : 1 ≤ f ⟨v, hv⟩ := by
            simpa [w, labelAt_encodeLabelFn k hf.le_add_one ⟨v, hv⟩] using hfv
          exact hind hfu' hfv' hadj.ne hadj
        · left; right; exact hfu
      · left; left
        have hbit := encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false =
          decide (I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) at hbit
        rw [hbit]; exact decide_eq_false hadj
  · rintro ⟨w, _, ⟨hf, hw⟩, hind⟩
    refine ⟨fun u ↦ labelAt k w u.1, ⟨hf, fun u hu v hv _ hadj ↦ ?_⟩, hw⟩
    have hbit := encodeFinGraph_getD_entry I.1 u v
    change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false =
      decide (I.1.2.Adj u v) at hbit
    have hadj_bit : (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true := by
      rw [hbit]; exact decide_eq_true hadj
    rcases hind u.1 u.2 v.1 v.2 with (h | h) | h
    · exact Bool.noConfusion (h.symm.trans hadj_bit)
    · exact h hu
    · exact h hv

/-- `planarBipartiteMaxDegThreeKRomanDomLanguage k` belongs to `InNP` for every `k : ℕ`. -/
theorem planarBipartiteMaxDegThreeKRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP (Computability.encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  (kRomanDomLanguage_inNP k).restrictGraphLanguage

/-- `planarBipartiteMaxDegThreeIndepKRomanDomLanguage k` belongs to `InNP` for every `k : ℕ`. -/
theorem planarBipartiteMaxDegThreeIndepKRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP (Computability.encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  (indepKRomanDomLanguage_inNP k).restrictGraphLanguage

/-- `maxDegThreeKRomanDomLanguage k` belongs to `InNP` for every `k : ℕ`. -/
theorem maxDegThreeKRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP (Computability.encodeRestrictedGraphParam IsMaxDegThree)
      (maxDegThreeKRomanDomLanguage k) :=
  (kRomanDomLanguage_inNP k).restrictGraphLanguage

/-- `maxDegThreeIndepKRomanDomLanguage k` belongs to `InNP` for every `k : ℕ`. -/
theorem maxDegThreeIndepKRomanDomLanguage_inNP (k : ℕ) :
    Computability.InNP (Computability.encodeRestrictedGraphParam IsMaxDegThree)
      (maxDegThreeIndepKRomanDomLanguage k) :=
  (indepKRomanDomLanguage_inNP k).restrictGraphLanguage

end NPMembership

/-! ### 3. Polynomial-Time Gadget Reduction from Planar Cubic Vertex Cover -/

section GadgetReduction

private lemma pos_of_fin_sq {n : ℕ} (p : Fin (n * n)) : 0 < n :=
  Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_lt_zero p.1 p.2

private def rowIdx {n : ℕ} (p : Fin (n * n)) : Fin n :=
  ⟨p.1 / n, (Nat.div_lt_iff_lt_mul (pos_of_fin_sq p)).mpr p.2⟩

private def colIdx {n : ℕ} (p : Fin (n * n)) : Fin n :=
  ⟨p.1 % n, Nat.mod_lt p.1 (pos_of_fin_sq p)⟩

private def finSqEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun q := ⟨q.1.1 * n + q.2.1, by nlinarith [q.1.2, q.2.2]⟩
  invFun p := (rowIdx p, colIdx p)
  left_inv q := by
    have hn : 0 < n := Nat.zero_lt_of_lt q.1.2
    ext <;> dsimp only [rowIdx, colIdx]
    · rw [show q.1.1 * n + q.2.1 = q.2.1 + n * q.1.1 by ring,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt q.2.2, zero_add]
    · rw [show q.1.1 * n + q.2.1 = q.2.1 + n * q.1.1 by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2.2]
  right_inv p := by
    ext; dsimp only [rowIdx, colIdx]; have := Nat.div_add_mod p.1 n; nlinarith

/-- Upper-triangular adjacency indices `p : Fin (n * n)` (`p / n < p % n` and
`I.2.Adj ⟨p / n, _⟩ ⟨p % n, _⟩`), enumerating the undirected edges of `I : SimpleGraph.FinGraph`
in canonical lexicographic order. -/
noncomputable def upperPairs (I : SimpleGraph.FinGraph) : Finset (Fin (I.1 * I.1)) :=
  let _ := Classical.decRel I.2.Adj
  Finset.univ.filter fun p ↦ rowIdx p < colIdx p ∧ I.2.Adj (rowIdx p) (colIdx p)

private lemma mem_upperPairs_iff {I : SimpleGraph.FinGraph} {p : Fin (I.1 * I.1)} :
    p ∈ upperPairs I ↔ rowIdx p < colIdx p ∧ I.2.Adj (rowIdx p) (colIdx p) := by
  let _ := Classical.decRel I.2.Adj
  unfold upperPairs
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

private def upperDart {I : SimpleGraph.FinGraph} (p : upperPairs I) : I.2.Dart :=
  ⟨(rowIdx p.1, colIdx p.1), (mem_upperPairs_iff.mp p.2).2⟩

private def upperEdge {I : SimpleGraph.FinGraph} (p : upperPairs I) : I.2.edgeSet :=
  ⟨(upperDart p).edge, (upperDart p).edge_mem⟩

private lemma bijective_upperEdge (I : SimpleGraph.FinGraph) :
    Function.Bijective (@upperEdge I) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have heq : s(rowIdx p₁.1, colIdx p₁.1) = s(rowIdx p₂.1, colIdx p₂.1) :=
      congrArg Subtype.val h
    have hlt₁ := (mem_upperPairs_iff.mp p₁.2).1
    have hlt₂ := (mem_upperPairs_iff.mp p₂.2).1
    rcases Sym2.eq_iff.mp heq with ⟨hr, hc⟩ | ⟨hrc, hcr⟩
    · exact Subtype.ext ((finSqEquiv I.1).symm.injective (Prod.ext hr hc))
    · exact absurd (hlt₁.trans (hcr ▸ hlt₂)) (by rw [hrc]; exact lt_irrefl _)
  · induction s using Sym2.ind with
    | _ u v =>
      rcases lt_or_gt_of_ne (I.2.ne_of_adj hs) with hlt | hgt
      · let p := finSqEquiv I.1 (u, v)
        have hp_inv := (finSqEquiv I.1).left_inv (u, v)
        have hrow : rowIdx p = u := congrArg Prod.fst hp_inv
        have hcol : colIdx p = v := congrArg Prod.snd hp_inv
        exact ⟨⟨p, mem_upperPairs_iff.mpr ⟨by rwa [hrow, hcol], by rwa [hrow, hcol]⟩⟩,
          Subtype.ext (show s(rowIdx p, colIdx p) = s(u, v) by rw [hrow, hcol])⟩
      · let p := finSqEquiv I.1 (v, u)
        have hp_inv := (finSqEquiv I.1).left_inv (v, u)
        have hrow : rowIdx p = v := congrArg Prod.fst hp_inv
        have hcol : colIdx p = u := congrArg Prod.snd hp_inv
        exact ⟨⟨p, mem_upperPairs_iff.mpr ⟨by rwa [hrow, hcol],
            by rw [hrow, hcol]; exact hs.symm⟩⟩,
          Subtype.ext (show s(rowIdx p, colIdx p) = s(u, v) by rw [hrow, hcol, Sym2.eq_swap])⟩

/-- Upper-triangular adjacency pairs match the undirected edge count of `I.2`. -/
theorem card_upperPairs (I : SimpleGraph.FinGraph) [DecidableRel I.2.Adj] :
    (upperPairs I).card = I.2.edgeFinset.card := by
  rw [← Fintype.card_coe (upperPairs I),
    Fintype.card_congr (Equiv.ofBijective (@upperEdge I) (bijective_upperEdge I)),
    ← I.2.edgeFinset_card]

private noncomputable def dartOfRank (I : SimpleGraph.FinGraph)
    (r : Fin (upperPairs I).card) : I.2.Dart :=
  upperDart ((upperPairs I).orderIsoOfFin rfl r)

private lemma dartOfRank_edge_injective (I : SimpleGraph.FinGraph) :
    Function.Injective (fun r : Fin (upperPairs I).card ↦
      (⟨(dartOfRank I r).edge, (dartOfRank I r).edge_mem⟩ : I.2.edgeSet)) :=
  (bijective_upperEdge I).1.comp ((upperPairs I).orderIsoOfFin rfl).injective

private noncomputable def finGadgetFun (I : SimpleGraph.FinGraph)
    (u : Fin (I.1 + 10 * (upperPairs I).card)) : GadgetVert I.2 :=
  if hu : u.1 < I.1 then .orig ⟨u.1, hu⟩
  else gadgetTenEmb (dartOfRank I ⟨(u.1 - I.1) / 10, by omega⟩) ⟨(u.1 - I.1) % 10, by omega⟩

private lemma injective_finGadgetFun (I : SimpleGraph.FinGraph) :
    Function.Injective (finGadgetFun I) := by
  let _ := Classical.decRel I.2.Adj
  have hmem_emb : ∀ (d : I.2.Dart) (s : Fin 10),
      gadgetTenEmb d s ∈ internalGadgetFinset ⟨d.edge, d.edge_mem⟩ := fun d s ↦ by
    rw [← map_gadgetTenEmb_eq_internalGadgetFinset d]
    exact Finset.mem_map_of_mem (gadgetTenEmb d) (Finset.mem_univ s)
  intro u v hEq
  dsimp only [finGadgetFun] at hEq
  split_ifs at hEq with hu hv hv
  · have hsub : (⟨u.1, hu⟩ : Fin I.1) = ⟨v.1, hv⟩ := GadgetVert.orig.inj hEq
    exact Fin.ext (Fin.mk.inj hsub)
  · exact False.elim (orig_notMem_internalGadgetFinset
      ⟨(dartOfRank I ⟨(v.1 - I.1) / 10, by omega⟩).edge,
       (dartOfRank I ⟨(v.1 - I.1) / 10, by omega⟩).edge_mem⟩
      ⟨u.1, hu⟩ (hEq ▸ hmem_emb _ _))
  · exact False.elim (orig_notMem_internalGadgetFinset
      ⟨(dartOfRank I ⟨(u.1 - I.1) / 10, by omega⟩).edge,
       (dartOfRank I ⟨(u.1 - I.1) / 10, by omega⟩).edge_mem⟩
      ⟨v.1, hv⟩ (hEq.symm ▸ hmem_emb _ _))
  · let r₁ : Fin (upperPairs I).card := ⟨(u.1 - I.1) / 10, by omega⟩
    let s₁ : Fin 10 := ⟨(u.1 - I.1) % 10, by omega⟩
    let r₂ : Fin (upperPairs I).card := ⟨(v.1 - I.1) / 10, by omega⟩
    let s₂ : Fin 10 := ⟨(v.1 - I.1) % 10, by omega⟩
    have hm₁ := hmem_emb (dartOfRank I r₁) s₁
    have hm₂ : gadgetTenEmb (dartOfRank I r₁) s₁ ∈
        internalGadgetFinset ⟨(dartOfRank I r₂).edge, (dartOfRank I r₂).edge_mem⟩ :=
      hEq ▸ hmem_emb (dartOfRank I r₂) s₂
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      have he_ne : (⟨(dartOfRank I r₁).edge, (dartOfRank I r₁).edge_mem⟩ : I.2.edgeSet) ≠
          ⟨(dartOfRank I r₂).edge, (dartOfRank I r₂).edge_mem⟩ :=
        fun he ↦ hne (dartOfRank_edge_injective I he)
      exact Finset.disjoint_left.mp (disjoint_internalGadgetFinset he_ne) hm₁ hm₂
    have hEq2 : gadgetTenEmb (dartOfRank I r₂) s₁ = gadgetTenEmb (dartOfRank I r₂) s₂ :=
      (congrArg (fun r ↦ gadgetTenEmb (dartOfRank I r) s₁) hr_eq.symm).trans hEq
    have hs_eq : s₁ = s₂ := (gadgetTenEmb (dartOfRank I r₂)).injective hEq2
    have hr_val : (u.1 - I.1) / 10 = (v.1 - I.1) / 10 := congrArg Fin.val hr_eq
    have hs_val : (u.1 - I.1) % 10 = (v.1 - I.1) % 10 := congrArg Fin.val hs_eq
    exact Fin.ext (by omega)

/-- Canonical vertex equivalence between `Fin (I.1 + 10 * (upperPairs I).card)` and
`GadgetVert I.2`, sending `0, …, I.1 - 1` to original vertices and each `10`-vertex block to the
corresponding edge gadget along `upperPairs I`. -/
noncomputable def finGadgetEquiv (I : SimpleGraph.FinGraph) :
    Fin (I.1 + 10 * (upperPairs I).card) ≃ GadgetVert I.2 :=
  Equiv.ofBijective (finGadgetFun I)
    (by
      let _ := Classical.decRel I.2.Adj
      exact (Fintype.bijective_iff_injective_and_card (finGadgetFun I)).mpr
        ⟨injective_finGadgetFun I, by
          rw [Fintype.card_fin, card_gadgetVert I.2, Fintype.card_fin, card_upperPairs I]⟩)

private lemma finGadgetEquiv_apply (I : SimpleGraph.FinGraph)
    (u : Fin (I.1 + 10 * (upperPairs I).card)) :
    finGadgetEquiv I u = finGadgetFun I u := rfl

/-- The `Fin`-indexed edge-replacement gadget graph `finGadgetGraph I : SimpleGraph.FinGraph` on
`I.1 + 10 * (upperPairs I).card` vertices, isomorphic to `gadgetGraph I.2`. -/
@[expose] noncomputable def finGadgetGraph (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨I.1 + 10 * (upperPairs I).card, (gadgetGraph I.2).comap (finGadgetEquiv I)⟩

lemma finGadgetGraph_def (I : SimpleGraph.FinGraph) :
    finGadgetGraph I =
      ⟨I.1 + 10 * (upperPairs I).card, (gadgetGraph I.2).comap (finGadgetEquiv I)⟩ := rfl

/-- Canonical graph isomorphism `(finGadgetGraph I).2 ≃g gadgetGraph I.2`. -/
@[expose] noncomputable def finGadgetGraphIso (I : SimpleGraph.FinGraph) :
    (finGadgetGraph I).2 ≃g gadgetGraph I.2 :=
  SimpleGraph.Iso.comap (finGadgetEquiv I) (gadgetGraph I.2)

private lemma iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : G.degree v = H.degree (e v) := by
  rw [← G.card_neighborSet_eq_degree v, ← H.card_neighborSet_eq_degree (e v)]
  exact Fintype.card_congr (e.mapNeighborSet v)

private lemma iso_maxDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.maxDegree = H.maxDegree := by
  apply le_antisymm
  · exact G.maxDegree_le_of_forall_degree_le H.maxDegree fun v ↦ by
      rw [iso_degree_eq e v]; exact H.degree_le_maxDegree (e v)
  · exact H.maxDegree_le_of_forall_degree_le G.maxDegree fun w ↦ by
      rw [← e.apply_symm_apply w, ← iso_degree_eq e (e.symm w)]
      exact G.degree_le_maxDegree (e.symm w)

/-- Whenever `I` is `2`-connected, Wagner-planar, and cubic, `finGadgetGraph I` is Wagner-planar,
bipartite, and has exact maximum degree `3`. -/
theorem isPlanarBipartiteMaxDegThree_finGadgetGraph {I : SimpleGraph.FinGraph}
    (hI : SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic I) :
    IsPlanarBipartiteMaxDegThree (finGadgetGraph I) := by
  let _ := Classical.decRel I.2.Adj
  let _ := Classical.decRel (finGadgetGraph I).2.Adj
  rw [isPlanarBipartiteMaxDegThree_iff]
  have hI' : I.2.IsTwoConnectedPlanarCubic := FinGraph.isTwoConnectedPlanarCubic_iff.mp hI
  have hne : Nonempty (Fin I.1) := (hI'.isVertexConnected.connected (by decide)).nonempty
  refine ⟨(finGadgetGraphIso I).isWagnerPlanar_iff.mpr
      ((isWagnerPlanar_gadgetGraph_iff I.2).mpr hI'.isWagnerPlanar),
    (iso_isBipartite_iff (finGadgetGraphIso I)).mpr (isBipartite_gadgetGraph I.2), ?_⟩
  rw [iso_maxDegree_eq (finGadgetGraphIso I)]
  exact @maxDegree_gadgetGraph (Fin I.1) _ _ hne I.2 _ hI'.isRegularOfDegree

/-- Exact `[k]`-Roman domination number of `finGadgetGraph I` for `2 ≤ k`. -/
theorem kRomanDomNum_finGadgetGraph (I : SimpleGraph.FinGraph) {k : ℕ} (hk : 2 ≤ k) :
    (finGadgetGraph I).2.kRomanDomNum k =
      I.2.vertexCoverNum.toNat + k * I.1 + (3 * k + 2) * (upperPairs I).card := by
  let _ := Classical.decRel I.2.Adj
  rw [(finGadgetGraphIso I).kRomanDomNum_eq k, kRomanDomNum_gadgetGraph I.2 hk, Fintype.card_fin,
    card_upperPairs I]

/-- Exact independent `[k]`-Roman domination number of `finGadgetGraph I` for `2 ≤ k`. -/
theorem indepKRomanDomNum_finGadgetGraph (I : SimpleGraph.FinGraph) {k : ℕ} (hk : 2 ≤ k) :
    indepKRomanDomNum (finGadgetGraph I).2 k =
      I.2.vertexCoverNum.toNat + k * I.1 + (3 * k + 2) * (upperPairs I).card := by
  let _ := Classical.decRel I.2.Adj
  rw [Iso.indepKRomanDomNum_eq (finGadgetGraphIso I) k, indepKRomanDomNum_gadgetGraph I.2 hk,
    Fintype.card_fin, card_upperPairs I]

/-- Polynomial-time gadget reduction mapping a `2`-connected planar cubic Vertex Cover instance
`(G, ℓ)` to `(finGadgetGraph G, ℓ + k|V(G)| + (3k + 2)|E(G)|)` inside
`RestrictedGraphParam IsPlanarBipartiteMaxDegThree`. -/
@[expose] noncomputable def gadgetReduction (k : ℕ)
    (x : Computability.RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) :
    Computability.RestrictedGraphParam IsPlanarBipartiteMaxDegThree :=
  ⟨(finGadgetGraph x.1.1,
      x.1.2 + k * x.1.1.1 + (3 * k + 2) * (upperPairs x.1.1).card),
    isPlanarBipartiteMaxDegThree_finGadgetGraph x.2⟩

lemma gadgetReduction_def (k : ℕ)
    (x : Computability.RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) :
    gadgetReduction k x =
      ⟨(finGadgetGraph x.1.1,
          x.1.2 + k * x.1.1.1 + (3 * k + 2) * (upperPairs x.1.1).card),
        isPlanarBipartiteMaxDegThree_finGadgetGraph x.2⟩ := rfl

private lemma vertexCoverNum_toNat_le_iff (I : SimpleGraph.FinGraph) (ℓ : ℕ) :
    I.2.vertexCoverNum.toNat ≤ ℓ ↔ I.2.vertexCoverNum ≤ (ℓ : ℕ∞) := by
  rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat I.2.vertexCoverNum_ne_top_of_finite]

/-- Exact soundness and completeness of `gadgetReduction k` for `[k]-ROM-DOM` (`2 ≤ k`). -/
theorem gadgetReduction_mem_kRomanDom_iff {k : ℕ} (hk : 2 ≤ k)
    (x : Computability.RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) :
    gadgetReduction k x ∈ planarBipartiteMaxDegThreeKRomanDomLanguage k ↔
      x ∈ Computability.twoConnectedPlanarCubicVertexCoverLanguage := by
  rw [mem_restrictGraphLanguage_iff, mem_kRomanDomLanguage_iff_kRomanDomNum_le,
    mem_restrictGraphLanguage_iff, mem_vertexCoverLanguage_iff_vertexCoverNum_le,
    gadgetReduction_def]
  dsimp only
  rw [kRomanDomNum_finGadgetGraph x.1.1 hk, ← vertexCoverNum_toNat_le_iff]
  omega

/-- Exact soundness and completeness of `gadgetReduction k` for `[k]-IROM-DOM` (`2 ≤ k`). -/
theorem gadgetReduction_mem_indepKRomanDom_iff {k : ℕ} (hk : 2 ≤ k)
    (x : Computability.RestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic) :
    gadgetReduction k x ∈ planarBipartiteMaxDegThreeIndepKRomanDomLanguage k ↔
      x ∈ Computability.twoConnectedPlanarCubicVertexCoverLanguage := by
  rw [mem_restrictGraphLanguage_iff, mem_indepKRomanDomLanguage_iff_indepKRomanDomNum_le,
    mem_restrictGraphLanguage_iff, mem_vertexCoverLanguage_iff_vertexCoverNum_le,
    gadgetReduction_def]
  dsimp only
  rw [indepKRomanDomNum_finGadgetGraph x.1.1 hk, ← vertexCoverNum_toNat_le_iff]
  omega

private def isUpperEdgeBit (n : ℕ) (bits : List Bool) (q : ℕ) : Bool :=
  decide (q / n < q % n) && bits.getD q false

private def upperEdgeRank (n : ℕ) (bits : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (isUpperEdgeBit n bits)).length

private def origGadgetAdjNat (n : ℕ) (bits : List Bool) (origIdx gadIdx : ℕ) : Bool :=
  let r := (gadIdx - n) / 10
  let s := (gadIdx - n) % 10
  (List.range (n * n)).any fun p ↦
    isUpperEdgeBit n bits p && decide (upperEdgeRank n bits p = r) &&
      ((decide (s = 0) && decide (p / n = origIdx)) ||
        (decide (s = 4) && decide (p % n = origIdx)))

private def gadgetDirEdgeNat (a b : ℕ) : Bool :=
  (decide (a = 0) && decide (b = 1)) || (decide (a = 1) && decide (b = 2)) ||
    (decide (a = 2) && decide (b = 3)) || (decide (a = 3) && decide (b = 4)) ||
    (decide (a = 5) && decide (b = 6)) || (decide (a = 6) && decide (b = 7)) ||
    (decide (a = 7) && decide (b = 8)) || (decide (a = 8) && decide (b = 9)) ||
    (decide (a = 1) && decide (b = 6)) || (decide (a = 3) && decide (b = 8))

private def gadgetInternalAdjNat (a b : ℕ) : Bool :=
  gadgetDirEdgeNat a b || gadgetDirEdgeNat b a

private def gadgetAdjNat (n : ℕ) (bits : List Bool) (u v : ℕ) : Bool :=
  if decide (u < n) then
    if decide (v < n) then false else origGadgetAdjNat n bits u v
  else
    if decide (v < n) then origGadgetAdjNat n bits v u
    else decide ((u - n) / 10 = (v - n) / 10) &&
      gadgetInternalAdjNat ((u - n) % 10) ((v - n) % 10)

private lemma isUpperEdgeBit_encodeFinGraph (I : SimpleGraph.FinGraph) (p : Fin (I.1 * I.1)) :
    isUpperEdgeBit I.1 (SimpleGraph.encodeFinGraph I) p.1 = decide (p ∈ upperPairs I) := by
  let _ := Classical.decRel I.2.Adj
  have hbit := encodeFinGraph_getD_entry I (rowIdx p) (colIdx p)
  have hidx : (rowIdx p).1 * I.1 + (colIdx p).1 = p.1 := by
    dsimp only [rowIdx, colIdx]; have := Nat.div_add_mod p.1 I.1; nlinarith
  change (SimpleGraph.encodeFinGraph I).getD ((rowIdx p).1 * I.1 + (colIdx p).1) false =
    decide (I.2.Adj (rowIdx p) (colIdx p)) at hbit
  rw [hidx] at hbit
  unfold isUpperEdgeBit; rw [hbit]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, mem_upperPairs_iff, Fin.lt_def]
  rfl

private lemma count_isUpperEdgeBit_encodeFinGraph (I : SimpleGraph.FinGraph) :
    ((List.range (I.1 * I.1)).filter
      (isUpperEdgeBit I.1 (SimpleGraph.encodeFinGraph I))).length = (upperPairs I).card := by
  have hflt : (List.range (I.1 * I.1)).filter
      (isUpperEdgeBit I.1 (SimpleGraph.encodeFinGraph I)) =
      (List.range (I.1 * I.1)).filter (fun q ↦
        if h : q < I.1 * I.1 then decide (⟨q, h⟩ ∈ upperPairs I) else false) := by
    refine List.filter_congr fun q hq ↦ ?_
    have hlt : q < I.1 * I.1 := List.mem_range.mp hq
    simp [hlt, isUpperEdgeBit_encodeFinGraph I ⟨q, hlt⟩]
  rw [hflt, count_range_finset_filter (I.1 * I.1) (fun p ↦ decide (p ∈ upperPairs I))]
  congr 1; ext p; simp

private lemma card_fin_lt (m : ℕ) (r : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter (· < r)).card = r.1 := by
  have h : ((List.range m).filter (fun i ↦
      if hi : i < m then decide ((⟨i, hi⟩ : Fin m) < r) else false)).length =
      ((List.range m).filter (fun i ↦ decide (i < r.1))).length := by
    congr 1; refine List.filter_congr fun i hi_mem ↦ ?_
    simp [List.mem_range.mp hi_mem, Fin.lt_def]
  have hc := count_range_finset_filter m (fun x ↦ decide (x < r))
  simp only [decide_eq_true_eq] at hc
  rw [← hc, h, count_range_lt_eq m r.1 r.2.le]

private lemma orderIsoOfFin_rank_eq {α : Type*} [LinearOrder α] (S : Finset α)
    (r : Fin S.card) :
    (S.filter (· < (S.orderIsoOfFin rfl r).1)).card = r.1 := by
  let e := S.orderIsoOfFin rfl
  let emb : Fin S.card ↪ α := ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩
  have hmap : ((Finset.univ : Finset (Fin S.card)).filter (· < r)).map emb =
      S.filter (· < (e r).1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ ?_, fun ⟨hxS, hlt⟩ ↦ ?_⟩
    · subst hEq; exact ⟨(e i).2, e.strictMono hi⟩
    · refine ⟨e.symm ⟨x, hxS⟩, ?_, ?_⟩
      · exact (e.lt_iff_lt).mp (show e (e.symm ⟨x, hxS⟩) < e r by
          rw [e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hlt)
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
  rw [← hmap, Finset.card_map, card_fin_lt]

private lemma upperEdgeRank_encodeFinGraph (I : SimpleGraph.FinGraph) (p : Fin (I.1 * I.1)) :
    upperEdgeRank I.1 (SimpleGraph.encodeFinGraph I) p.1 =
      ((upperPairs I).filter (· < p)).card := by
  have hflt : (List.range p.1).filter (isUpperEdgeBit I.1 (SimpleGraph.encodeFinGraph I)) =
      (List.range (I.1 * I.1)).filter (fun q ↦
        if h : q < I.1 * I.1 then decide (⟨q, h⟩ ∈ upperPairs I ∧ (⟨q, h⟩ : Fin _) < p)
        else false) := by
    let m := I.1 * I.1 - p.1
    have hsplit : List.range (I.1 * I.1) =
        List.range p.1 ++ (List.range m).map (fun x ↦ p.1 + x) := by
      rw [congrArg List.range (show I.1 * I.1 = p.1 + m by omega), List.range_add]
    rw [hsplit, List.filter_append]
    have hright : ((List.range m).map (fun x ↦ p.1 + x)).filter (fun q ↦
        if h : q < I.1 * I.1 then decide (⟨q, h⟩ ∈ upperPairs I ∧ (⟨q, h⟩ : Fin _) < p)
        else false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      split_ifs <;> simp [Fin.lt_def]
    rw [hright, List.append_nil]
    refine List.filter_congr fun q hq ↦ ?_
    have hqp : q < p.1 := List.mem_range.mp hq
    have hqsq : q < I.1 * I.1 := hqp.trans p.2
    rw [isUpperEdgeBit_encodeFinGraph I ⟨q, hqsq⟩]
    simp [hqsq, Fin.lt_def, hqp]
  unfold upperEdgeRank
  rw [hflt, count_range_finset_filter (I.1 * I.1) (fun x ↦ decide (x ∈ upperPairs I ∧ x < p))]
  congr 1; ext x; simp

private lemma isUpperEdgeBit_and_rank_iff (I : SimpleGraph.FinGraph)
    (r : Fin (upperPairs I).card) (p : Fin (I.1 * I.1)) :
    (isUpperEdgeBit I.1 (SimpleGraph.encodeFinGraph I) p.1 = true ∧
      upperEdgeRank I.1 (SimpleGraph.encodeFinGraph I) p.1 = r.1) ↔
      p = ((upperPairs I).orderIsoOfFin rfl r).1 := by
  rw [isUpperEdgeBit_encodeFinGraph, decide_eq_true_eq, upperEdgeRank_encodeFinGraph]
  let e := (upperPairs I).orderIsoOfFin rfl
  refine ⟨fun ⟨hp, hrank⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · let r' := e.symm ⟨p, hp⟩
    have hp_eq : (e r').1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
    have hr' : r'.1 = r.1 := by rw [← orderIsoOfFin_rank_eq (upperPairs I) r', hp_eq, hrank]
    exact hp_eq.symm.trans (congrArg (fun x ↦ (e x).1) (Fin.ext hr'))
  · subst hEq; exact ⟨(e r).2, orderIsoOfFin_rank_eq (upperPairs I) r⟩

section
variable {V : Type*} {G : SimpleGraph V}
private lemma gFun0 (d : G.Dart) : gadgetTenFun d 0 = .side d 0 := rfl
private lemma gFun1 (d : G.Dart) : gadgetTenFun d 1 = .side d 1 := rfl
private lemma gFun2 (d : G.Dart) : gadgetTenFun d 2 = .mid ⟨d.edge, d.edge_mem⟩ false := rfl
private lemma gFun3 (d : G.Dart) : gadgetTenFun d 3 = .side d.symm 1 := rfl
private lemma gFun4 (d : G.Dart) : gadgetTenFun d 4 = .side d.symm 0 := rfl
private lemma gFun5 (d : G.Dart) : gadgetTenFun d 5 = .side d 3 := rfl
private lemma gFun6 (d : G.Dart) : gadgetTenFun d 6 = .side d 2 := rfl
private lemma gFun7 (d : G.Dart) : gadgetTenFun d 7 = .mid ⟨d.edge, d.edge_mem⟩ true := rfl
private lemma gFun8 (d : G.Dart) : gadgetTenFun d 8 = .side d.symm 2 := rfl
private lemma gFun9 (d : G.Dart) : gadgetTenFun d 9 = .side d.symm 3 := rfl

private def gadgetVertEdge? : GadgetVert G → Option (Sym2 V)
  | .orig _ => none
  | .side d _ => some d.edge
  | .mid e _ => some e.1

private lemma gadgetVertEdge?_gadgetTenEmb (d : G.Dart) (s : Fin 10) :
    gadgetVertEdge? (gadgetTenEmb d s) = some d.edge := by
  fin_cases s <;>
    simp [gadgetVertEdge?, gFun0, gFun1, gFun2, gFun3, gFun4, gFun5, gFun6, gFun7, gFun8, gFun9]

private lemma gadgetVertEdge?_eq_of_adj {x y : GadgetVert G}
    (hx : gadgetVertEdge? x ≠ none) (hy : gadgetVertEdge? y ≠ none)
    (hadj : (gadgetGraph G).Adj x y) :
    gadgetVertEdge? x = gadgetVertEdge? y := by
  cases x <;> cases y <;> simp_all [gadgetVertEdge?]
end

private lemma gadgetGraph_adj_orig_gadgetTenEmb_iff {V : Type*} {G : SimpleGraph V}
    (u : V) (d : G.Dart) (s : Fin 10) :
    (gadgetGraph G).Adj (.orig u) (gadgetTenEmb d s) ↔
      (s.1 = 0 ∧ d.fst = u) ∨ (s.1 = 4 ∧ d.snd = u) := by
  fin_cases s <;> simp [gFun0, gFun1, gFun2, gFun3, gFun4, gFun5, gFun6, gFun7, gFun8, gFun9]

private lemma gadgetGraph_adj_gadgetTenEmb_iff {V : Type*} {G : SimpleGraph V}
    (d₁ d₂ : G.Dart) (h_inj : d₁.edge = d₂.edge → d₁ = d₂) (s₁ s₂ : Fin 10) :
    (gadgetGraph G).Adj (gadgetTenEmb d₁ s₁) (gadgetTenEmb d₂ s₂) ↔
      d₁ = d₂ ∧ gadgetInternalAdjNat s₁.1 s₂.1 = true := by
  by_cases hEq : d₁ = d₂
  · subst hEq
    simp only [true_and]
    have hds : d₁ ≠ d₁.symm := d₁.symm_ne.symm
    have hsd : d₁.symm ≠ d₁ := d₁.symm_ne
    fin_cases s₁ <;> fin_cases s₂ <;>
      simp [gFun0, gFun1, gFun2, gFun3, gFun4, gFun5, gFun6, gFun7, gFun8, gFun9,
        gadgetInternalAdjNat, gadgetDirEdgeNat, hds, hsd]
  · refine ⟨fun hadj ↦ False.elim (hEq (h_inj ?_)), fun ⟨h, _⟩ ↦ False.elim (hEq h)⟩
    have he := gadgetVertEdge?_eq_of_adj
      (by rw [gadgetVertEdge?_gadgetTenEmb]; simp)
      (by rw [gadgetVertEdge?_gadgetTenEmb]; simp) hadj
    rwa [gadgetVertEdge?_gadgetTenEmb, gadgetVertEdge?_gadgetTenEmb, Option.some.injEq] at he

private lemma origGadgetAdjNat_encodeFinGraph_iff (I : SimpleGraph.FinGraph)
    (u : Fin I.1) {gadIdx : ℕ} (hlo : ¬ gadIdx < I.1)
    (hhi : gadIdx < I.1 + 10 * (upperPairs I).card) :
    origGadgetAdjNat I.1 (SimpleGraph.encodeFinGraph I) u.1 gadIdx = true ↔
      (gadgetGraph I.2).Adj (.orig u)
        (gadgetTenEmb (dartOfRank I ⟨(gadIdx - I.1) / 10, by omega⟩)
          ⟨(gadIdx - I.1) % 10, by omega⟩) := by
  let r : Fin (upperPairs I).card := ⟨(gadIdx - I.1) / 10, by omega⟩
  let s : Fin 10 := ⟨(gadIdx - I.1) % 10, by omega⟩
  let p₀ := ((upperPairs I).orderIsoOfFin rfl r).1
  rw [gadgetGraph_adj_orig_gadgetTenEmb_iff u (dartOfRank I r) s]
  unfold origGadgetAdjNat
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨fun ⟨p, hp, ⟨hub, hrk⟩, hend⟩ ↦ ?_, fun hend ↦ ?_⟩
  · have hp_eq : (⟨p, hp⟩ : Fin (I.1 * I.1)) = p₀ :=
      (isUpperEdgeBit_and_rank_iff I r ⟨p, hp⟩).mp ⟨hub, hrk⟩
    have hp_val : p = p₀.1 := congrArg Fin.val hp_eq
    subst hp_val
    exact hend.imp (fun ⟨hs0, hdiv⟩ ↦ ⟨hs0, Fin.ext hdiv⟩) (fun ⟨hs4, hmod⟩ ↦ ⟨hs4, Fin.ext hmod⟩)
  · refine ⟨p₀.1, p₀.2, (isUpperEdgeBit_and_rank_iff I r p₀).mpr rfl, ?_⟩
    exact hend.imp (fun ⟨hs0, hfst⟩ ↦ ⟨hs0, congrArg Fin.val hfst⟩)
      (fun ⟨hs4, hsnd⟩ ↦ ⟨hs4, congrArg Fin.val hsnd⟩)

private lemma decide_comap_gadgetGraph_adj_eq (I : SimpleGraph.FinGraph)
    (u v : Fin (I.1 + 10 * (upperPairs I).card)) :
    (let _ := Classical.decRel ((gadgetGraph I.2).comap (finGadgetEquiv I)).Adj
     decide (((gadgetGraph I.2).comap (finGadgetEquiv I)).Adj u v)) =
      gadgetAdjNat I.1 (SimpleGraph.encodeFinGraph I) u.1 v.1 := by
  let _ := Classical.decRel ((gadgetGraph I.2).comap (finGadgetEquiv I)).Adj
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, SimpleGraph.comap_adj, finGadgetEquiv_apply, finGadgetEquiv_apply]
  dsimp only [finGadgetFun, gadgetAdjNat]
  by_cases hu : u.1 < I.1 <;> by_cases hv : v.1 < I.1
  · simp [hu, hv]
  · simp only [hu, hv, decide_true, decide_false, ↓reduceDIte, ↓reduceIte]
    exact (origGadgetAdjNat_encodeFinGraph_iff I ⟨u.1, hu⟩ hv v.2).symm
  · simp only [hu, hv, decide_true, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rw [(gadgetGraph I.2).adj_comm]
    exact (origGadgetAdjNat_encodeFinGraph_iff I ⟨v.1, hv⟩ hu u.2).symm
  · simp only [hu, hv, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq]
    let r₁ : Fin (upperPairs I).card := ⟨(u.1 - I.1) / 10, by omega⟩
    let r₂ : Fin (upperPairs I).card := ⟨(v.1 - I.1) / 10, by omega⟩
    rw [gadgetGraph_adj_gadgetTenEmb_iff (dartOfRank I r₁) (dartOfRank I r₂)
      (fun he ↦ dartOfRank_edge_injective I (Subtype.ext he) ▸ rfl)]
    refine and_congr_left' ⟨fun hd ↦ ?_, fun hr_val ↦ congrArg (dartOfRank I) (Fin.ext hr_val)⟩
    exact congrArg Fin.val
      (dartOfRank_edge_injective I (Subtype.ext (congrArg SimpleGraph.Dart.edge hd)))

private lemma poly_gadgetDirEdgeNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fa fb : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit fa)
    (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ gadgetDirEdgeNat (fa x) (fb x)) :=
  ((((((((((peq ha (pconst 0)).and (peq hb (pconst 1))).or
    ((peq ha (pconst 1)).and (peq hb (pconst 2)))).or
    ((peq ha (pconst 2)).and (peq hb (pconst 3)))).or
    ((peq ha (pconst 3)).and (peq hb (pconst 4)))).or
    ((peq ha (pconst 5)).and (peq hb (pconst 6)))).or
    ((peq ha (pconst 6)).and (peq hb (pconst 7)))).or
    ((peq ha (pconst 7)).and (peq hb (pconst 8)))).or
    ((peq ha (pconst 8)).and (peq hb (pconst 9)))).or
    ((peq ha (pconst 1)).and (peq hb (pconst 6)))).or
    ((peq ha (pconst 3)).and (peq hb (pconst 8)))

private lemma poly_isUpperEdgeBit {α αΓ : Type} {ea : α → List αΓ}
    {fn fq : α → ℕ} {fbits : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool) fbits)
    (hq : ComputableInPolyTime ea unaryUnit fq) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isUpperEdgeBit (fn x) (fbits x) (fq x)) :=
  (plt (pdiv hq hn) (pmod hq hn)).and (pgetD hbits hq)

private lemma poly_upperEdgeRank {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fp : α → ℕ} {fbits : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool) fbits)
    (hp : ComputableInPolyTime ea unaryUnit fp) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ upperEdgeRank (fn x) (fbits x) (fp x)) :=
  hp.count_lt (poly_isUpperEdgeBit
    ((pfst (eb := unaryUnit)).comp hn) ((pfst (eb := unaryUnit)).comp hbits) psnd)

private lemma poly_origGadgetAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fo fg : α → ℕ} {fbits : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hbits : ComputableInPolyTime ea (id : List Bool → List Bool) fbits)
    (ho : ComputableInPolyTime ea unaryUnit fo)
    (hg : ComputableInPolyTime ea unaryUnit fg) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ origGadgetAdjNat (fn x) (fbits x) (fo x) (fg x)) := by
  let encP := encodeProdList ea unaryUnit
  have hr := pdiv (psub hg hn) (pconst 10)
  have hs := pmod (psub hg hn) (pconst 10)
  have hnP : ComputableInPolyTime encP unaryUnit (fun p ↦ fn p.1) := pfst.comp hn
  have hbitsP : ComputableInPolyTime encP (id : List Bool → List Bool) (fun p ↦ fbits p.1) :=
    pfst.comp hbits
  have hoP : ComputableInPolyTime encP unaryUnit (fun p ↦ fo p.1) := pfst.comp ho
  have hrP : ComputableInPolyTime encP unaryUnit (fun p ↦ (fg p.1 - fn p.1) / 10) := pfst.comp hr
  have hsP : ComputableInPolyTime encP unaryUnit (fun p ↦ (fg p.1 - fn p.1) % 10) := pfst.comp hs
  have hpP : ComputableInPolyTime encP unaryUnit Prod.snd := psnd
  have hub := poly_isUpperEdgeBit hnP hbitsP hpP
  have hrk := peq (poly_upperEdgeRank hnP hbitsP hpP) hrP
  have hend := ((peq hsP (pconst 0)).and (peq (pdiv hpP hnP) hoP)).or
    ((peq hsP (pconst 4)).and (peq (pmod hpP hnP) hoP))
  exact (pmul hn hn).exists_lt ((hub.and hrk).and hend)

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `gadgetReduction k` is computable in polynomial time for every `k : ℕ`. -/
theorem computableInPolyTime_gadgetReduction (k : ℕ) :
    Computability.ComputableInPolyTime
      (Computability.encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      (Computability.encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (gadgetReduction k) := by
  let P₀ := SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic
  let enc0 := Computability.encodeRestrictedGraphParam P₀
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1.1) :=
    (computableInPolyTime_graph_restrictedGraphParam P₀).comp hbits0
  have hn : ComputableInPolyTime enc0 unaryUnit (fun x ↦ x.1.1.1) :=
    computableInPolyTime_numVertices_restrictedGraphParam P₀
  have htarget : ComputableInPolyTime enc0 unaryUnit (fun x ↦ x.1.2) :=
    computableInPolyTime_target_restrictedGraphParam P₀
  have hm : ComputableInPolyTime enc0 unaryUnit
      (fun x ↦ ((List.range (x.1.1.1 * x.1.1.1)).filter
        (isUpperEdgeBit x.1.1.1 (SimpleGraph.encodeFinGraph x.1.1))).length) :=
    (pmul hn hn).count_lt (poly_isUpperEdgeBit
      ((pfst (eb := unaryUnit)).comp hn) ((pfst (eb := unaryUnit)).comp hbits) psnd)
  have hN := padd hn (pmul (pconst 10) hm)
  have hnewTgt := padd (padd htarget (pmul (pconst k) hn)) (pmul (pconst (3 * k + 2)) hm)
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) :=
    (pfst.comp pfst).comp hbits
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hsu := pmod (psub hu2 hn2) (pconst 10)
  have hsv := pmod (psub hv2 hn2) (pconst 10)
  have hint := (poly_gadgetDirEdgeNat hsu hsv).or (poly_gadgetDirEdgeNat hsv hsu)
  have hbothGad := (peq (pdiv (psub hu2 hn2) (pconst 10))
    (pdiv (psub hv2 hn2) (pconst 10))).and hint
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ gadgetAdjNat q.1.1.1.1.1 (SimpleGraph.encodeFinGraph q.1.1.1.1) q.1.2 q.2) :=
    ComputableInPolyTime.ite (plt hu2 hn2)
      (ComputableInPolyTime.ite (plt hv2 hn2) (pconst false)
        (poly_origGadgetAdjNat hn2 hbits2 hu2 hv2))
      (ComputableInPolyTime.ite (plt hv2 hn2)
        (poly_origGadgetAdjNat hn2 hbits2 hv2 hu2) hbothGad)
  have hrow := ((pfst (eb := unaryUnit)).comp hN).build_bool_list hedge
  have houtBits := hN.build_flatMap_bool hrow
  have hg : ComputableInPolyTime enc0
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun x ↦
        (let N := x.1.1.1 + 10 * ((List.range (x.1.1.1 * x.1.1.1)).filter
            (isUpperEdgeBit x.1.1.1 (SimpleGraph.encodeFinGraph x.1.1))).length
         ((List.range N).flatMap fun u ↦ (List.range N).map fun v ↦
            gadgetAdjNat x.1.1.1 (SimpleGraph.encodeFinGraph x.1.1) u v)).map Sum.inl ++
        (unaryUnit (x.1.2 + k * x.1.1.1 + (3 * k + 2) *
          ((List.range (x.1.1.1 * x.1.1.1)).filter
            (isUpperEdgeBit x.1.1.1 (SimpleGraph.encodeFinGraph x.1.1))).length)).map
          Sum.inr) := by
    rcases computableInPolyTime_iff.mp (houtBits.prodMk hnewTgt) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun x ↦ by
           simpa [encodeProdList_apply] using M.outputsFun x }⟩
  refine hg.of_encode_eq fun x ↦ ?_
  dsimp only
  rw [count_isUpperEdgeBit_encodeFinGraph x.1.1, encodeRestrictedGraphParam_apply,
    gadgetReduction_def, encodeIndependentSet_apply]
  congr 2
  rw [finGadgetGraph_def, SimpleGraph.encodeFinGraph_def]
  dsimp only
  refine flatMap_finRange_eq_range (x.1.1.1 + 10 * (upperPairs x.1.1).card) _ _ fun u ↦ ?_
  refine map_finRange_eq_range (x.1.1.1 + 10 * (upperPairs x.1.1).card) _ _ fun v ↦ ?_
  exact decide_comap_gadgetGraph_adj_eq x.1.1 u v

/-- Polynomial-time many-one reduction from `twoConnectedPlanarCubicVertexCoverLanguage` to
`planarBipartiteMaxDegThreeKRomanDomLanguage k` for every `2 ≤ k`. -/
theorem polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_kRomanDom
    {k : ℕ} (hk : 2 ≤ k) :
    Computability.PolyTimeManyOneReducible
      (Computability.encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      (Computability.encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      Computability.twoConnectedPlanarCubicVertexCoverLanguage
      (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨gadgetReduction k, computableInPolyTime_gadgetReduction k,
      fun x ↦ (gadgetReduction_mem_kRomanDom_iff hk x).symm⟩

/-- Polynomial-time many-one reduction from `twoConnectedPlanarCubicVertexCoverLanguage` to
`planarBipartiteMaxDegThreeIndepKRomanDomLanguage k` for every `2 ≤ k`. -/
theorem polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_indepKRomanDom
    {k : ℕ} (hk : 2 ≤ k) :
    Computability.PolyTimeManyOneReducible
      (Computability.encodeRestrictedGraphParam SimpleGraph.FinGraph.IsTwoConnectedPlanarCubic)
      (Computability.encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      Computability.twoConnectedPlanarCubicVertexCoverLanguage
      (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨gadgetReduction k, computableInPolyTime_gadgetReduction k,
      fun x ↦ (gadgetReduction_mem_indepKRomanDom_iff hk x).symm⟩

end GadgetReduction

/-! ### 4. $\mathrm{NP}$-Completeness Results and Concrete Intended-Domain Witnesses -/

section NPCompleteness

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`planarBipartiteMaxDegThreeKRomanDomLanguage k` for every `2 ≤ k`. -/
theorem polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeKRomanDom {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeManyOneReducible encodeThreeSAT
      (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      threeSATLanguage (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover.trans
    (polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_kRomanDom hk)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`planarBipartiteMaxDegThreeIndepKRomanDomLanguage k` for every `2 ≤ k`. -/
theorem polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeIndepKRomanDom
    {k : ℕ} (hk : 2 ≤ k) :
    PolyTimeManyOneReducible encodeThreeSAT
      (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      threeSATLanguage (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  polyTimeManyOneReducible_threeSAT_twoConnectedPlanarCubicVertexCover.trans
    (polyTimeManyOneReducible_twoConnectedPlanarCubicVertexCover_indepKRomanDom hk)

/-- `[k]-ROM-DOM` restricted to planar bipartite graphs of maximum degree `3` is
$\mathrm{NP}$-complete for every `2 ≤ k`. -/
theorem planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  IsNPComplete.of_threeSAT_reducible (planarBipartiteMaxDegThreeKRomanDomLanguage_inNP k)
    (polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeKRomanDom hk)

/-- `[k]-IROM-DOM` restricted to planar bipartite graphs of maximum degree `3` is
$\mathrm{NP}$-complete for every `2 ≤ k`. -/
theorem planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete_of_two_le
    {k : ℕ} (hk : 2 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  IsNPComplete.of_threeSAT_reducible (planarBipartiteMaxDegThreeIndepKRomanDomLanguage_inNP k)
    (polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeIndepKRomanDom hk)

/-- For every integer `3 ≤ k`, `[k]-ROM-DOM` restricted to planar bipartite graphs of maximum
degree `3` is $\mathrm{NP}$-hard. -/
theorem planarBipartiteMaxDegThreeKRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeKRomanDom (by omega))

/-- For every integer `3 ≤ k`, `[k]-ROM-DOM` restricted to planar bipartite graphs of maximum
degree `3` is $\mathrm{NP}$-complete. -/
theorem planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeKRomanDomLanguage k) :=
  planarBipartiteMaxDegThreeKRomanDomLanguage_isNPComplete_of_two_le (by omega)

/-- For every integer `3 ≤ k`, `[k]-IROM-DOM` restricted to planar bipartite graphs of maximum
degree `3` is $\mathrm{NP}$-hard. -/
theorem planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeIndepKRomanDom (by omega))

/-- For every integer `3 ≤ k`, `[k]-IROM-DOM` restricted to planar bipartite graphs of maximum
degree `3` is $\mathrm{NP}$-complete. -/
theorem planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsPlanarBipartiteMaxDegThree)
      (planarBipartiteMaxDegThreeIndepKRomanDomLanguage k) :=
  planarBipartiteMaxDegThreeIndepKRomanDomLanguage_isNPComplete_of_two_le (by omega)

/-- For every integer `3 ≤ k`, `[k]-ROM-DOM` restricted to graphs of maximum degree `3` is
$\mathrm{NP}$-hard. -/
theorem maxDegThreeKRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard (encodeRestrictedGraphParam IsMaxDegThree) (maxDegThreeKRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeKRomanDom (by omega)).trans
      (polyTimeManyOneReducible_restrictGraphLanguage_of_imp
        (fun _ h ↦ h.isMaxDegThree) (kRomanDomLanguage k)))

/-- For every integer `3 ≤ k`, `[k]-ROM-DOM` restricted to graphs of maximum degree `3` is
$\mathrm{NP}$-complete. -/
theorem maxDegThreeKRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsMaxDegThree) (maxDegThreeKRomanDomLanguage k) :=
  isNPComplete_iff.mpr
    ⟨maxDegThreeKRomanDomLanguage_inNP k, maxDegThreeKRomanDomLanguage_isNPHard hk⟩

/-- For every integer `3 ≤ k`, `[k]-IROM-DOM` restricted to graphs of maximum degree `3` is
$\mathrm{NP}$-hard. -/
theorem maxDegThreeIndepKRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard (encodeRestrictedGraphParam IsMaxDegThree) (maxDegThreeIndepKRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeIndepKRomanDom (by omega)).trans
      (polyTimeManyOneReducible_restrictGraphLanguage_of_imp
        (fun _ h ↦ h.isMaxDegThree) (indepKRomanDomLanguage k)))

/-- For every integer `3 ≤ k`, `[k]-IROM-DOM` restricted to graphs of maximum degree `3` is
$\mathrm{NP}$-complete. -/
theorem maxDegThreeIndepKRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete (encodeRestrictedGraphParam IsMaxDegThree) (maxDegThreeIndepKRomanDomLanguage k) :=
  isNPComplete_iff.mpr
    ⟨maxDegThreeIndepKRomanDomLanguage_inNP k, maxDegThreeIndepKRomanDomLanguage_isNPHard hk⟩

/-- For every integer `3 ≤ k`, unrestricted `[k]-ROM-DOM` is $\mathrm{NP}$-hard. -/
theorem kRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard encodeIndependentSet (kRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeKRomanDom (by omega)).trans
      (polyTimeManyOneReducible_restrictGraphLanguage (kRomanDomLanguage k)))

/-- For every integer `3 ≤ k`, unrestricted `[k]-ROM-DOM` is $\mathrm{NP}$-complete. -/
theorem kRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete encodeIndependentSet (kRomanDomLanguage k) :=
  isNPComplete_iff.mpr ⟨kRomanDomLanguage_inNP k, kRomanDomLanguage_isNPHard hk⟩

/-- For every integer `3 ≤ k`, unrestricted `[k]-IROM-DOM` is $\mathrm{NP}$-hard. -/
theorem indepKRomanDomLanguage_isNPHard {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard encodeIndependentSet (indepKRomanDomLanguage k) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_planarBipartiteMaxDegThreeIndepKRomanDom (by omega)).trans
      (polyTimeManyOneReducible_restrictGraphLanguage (indepKRomanDomLanguage k)))

/-- For every integer `3 ≤ k`, unrestricted `[k]-IROM-DOM` is $\mathrm{NP}$-complete. -/
theorem indepKRomanDomLanguage_isNPComplete {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete encodeIndependentSet (indepKRomanDomLanguage k) :=
  isNPComplete_iff.mpr ⟨indepKRomanDomLanguage_inNP k, indepKRomanDomLanguage_isNPHard hk⟩

/-- Concrete intended-domain positive witness in
`RestrictedGraphParam IsPlanarBipartiteMaxDegThree` obtained by applying `gadgetReduction k` to
`Computability.k4YesRestrictedWitness` (a `64`-vertex planar bipartite graph of maximum degree
`3`). -/
@[expose] noncomputable def k4GadgetYesWitness (k : ℕ) :
    RestrictedGraphParam IsPlanarBipartiteMaxDegThree :=
  gadgetReduction k k4YesRestrictedWitness

/-- Concrete intended-domain negative witness in
`RestrictedGraphParam IsPlanarBipartiteMaxDegThree` obtained by applying `gadgetReduction k` to
`Computability.k4NoRestrictedWitness`. -/
@[expose] noncomputable def k4GadgetNoWitness (k : ℕ) :
    RestrictedGraphParam IsPlanarBipartiteMaxDegThree :=
  gadgetReduction k k4NoRestrictedWitness

/-- `k4GadgetYesWitness k` belongs to `planarBipartiteMaxDegThreeKRomanDomLanguage k` (`2 ≤ k`). -/
theorem k4GadgetYesWitness_mem_kRomanDom {k : ℕ} (hk : 2 ≤ k) :
    k4GadgetYesWitness k ∈ planarBipartiteMaxDegThreeKRomanDomLanguage k :=
  (gadgetReduction_mem_kRomanDom_iff hk Computability.k4YesRestrictedWitness).mpr
    Computability.k4YesRestrictedWitness_mem

/-- `k4GadgetNoWitness k` does not belong to `planarBipartiteMaxDegThreeKRomanDomLanguage k`
(`2 ≤ k`). -/
theorem k4GadgetNoWitness_not_mem_kRomanDom {k : ℕ} (hk : 2 ≤ k) :
    k4GadgetNoWitness k ∉ planarBipartiteMaxDegThreeKRomanDomLanguage k :=
  fun h ↦ Computability.k4NoRestrictedWitness_not_mem
    ((gadgetReduction_mem_kRomanDom_iff hk Computability.k4NoRestrictedWitness).mp h)

/-- `k4GadgetYesWitness k` belongs to `planarBipartiteMaxDegThreeIndepKRomanDomLanguage k`
(`2 ≤ k`). -/
theorem k4GadgetYesWitness_mem_indepKRomanDom {k : ℕ} (hk : 2 ≤ k) :
    k4GadgetYesWitness k ∈ planarBipartiteMaxDegThreeIndepKRomanDomLanguage k :=
  (gadgetReduction_mem_indepKRomanDom_iff hk Computability.k4YesRestrictedWitness).mpr
    Computability.k4YesRestrictedWitness_mem

/-- `k4GadgetNoWitness k` does not belong to `planarBipartiteMaxDegThreeIndepKRomanDomLanguage k`
(`2 ≤ k`). -/
theorem k4GadgetNoWitness_not_mem_indepKRomanDom {k : ℕ} (hk : 2 ≤ k) :
    k4GadgetNoWitness k ∉ planarBipartiteMaxDegThreeIndepKRomanDomLanguage k :=
  fun h ↦ Computability.k4NoRestrictedWitness_not_mem
    ((gadgetReduction_mem_indepKRomanDom_iff hk Computability.k4NoRestrictedWitness).mp h)

/-- Non-vacuity under standard Lean axioms: `planarBipartiteMaxDegThreeKRomanDomLanguage k`
contains both yes- and no-instances inside the planar bipartite maximum-degree-`3` domain for
every `2 ≤ k`. -/
theorem exists_mem_and_not_mem_planarBipartiteMaxDegThreeKRomanDomLanguage {k : ℕ} (hk : 2 ≤ k) :
    ∃ x₁ x₂ : Computability.RestrictedGraphParam IsPlanarBipartiteMaxDegThree,
      x₁ ∈ planarBipartiteMaxDegThreeKRomanDomLanguage k ∧
        x₂ ∉ planarBipartiteMaxDegThreeKRomanDomLanguage k :=
  ⟨k4GadgetYesWitness k, k4GadgetNoWitness k,
    k4GadgetYesWitness_mem_kRomanDom hk, k4GadgetNoWitness_not_mem_kRomanDom hk⟩

/-- Non-vacuity under standard Lean axioms: `planarBipartiteMaxDegThreeIndepKRomanDomLanguage k`
contains both yes- and no-instances inside the planar bipartite maximum-degree-`3` domain for
every `2 ≤ k`. -/
theorem exists_mem_and_not_mem_planarBipartiteMaxDegThreeIndepKRomanDomLanguage
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ x₁ x₂ : Computability.RestrictedGraphParam IsPlanarBipartiteMaxDegThree,
      x₁ ∈ planarBipartiteMaxDegThreeIndepKRomanDomLanguage k ∧
        x₂ ∉ planarBipartiteMaxDegThreeIndepKRomanDomLanguage k :=
  ⟨k4GadgetYesWitness k, k4GadgetNoWitness k,
    k4GadgetYesWitness_mem_indepKRomanDom hk, k4GadgetNoWitness_not_mem_indepKRomanDom hk⟩

end NPCompleteness

end Papers.arxiv_2406_11688
