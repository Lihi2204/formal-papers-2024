module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Mirabel
   Mendoza-Cadena, "On Mixed Cages of Girth 6", arXiv:2401.14768,
   https://arxiv.org/abs/2401.14768v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.MixedCage
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Core Definitions for Mixed Cages of Girth 6 (`arXiv:2401.14768v3`)

This module defines the paper-specific foundational objects from Sections 1–2 of
Gabriela Araujo-Pardo and Mirabel Mendoza-Cadena, *On Mixed Cages of Girth 6*
(`arXiv:2401.14768v3`), built on the canonical `PaperLib` carriers `MixedGraph`,
`MixedGraph.IsMixedRegular`, `MixedGraph.IsMixedRegularOfGirth`, `MixedGraph.mixedCageOrder`,
`MixedGraph.IsMixedCage`, `Digraph`, `Digraph.IsRegularOfDegree`, `Digraph.egirth`, and
`SimpleGraph.mooreBoundOdd`:

- `IsDigraphParam`, `HasDigraphParamOfOrder`, `digraphCageOrder`, `circulantDigraph`, and
  `BehzadChartrandWallConjecture` (Section 2: `n[z, g]`, circulant digraphs
  $\vec{C}_q(i_1, \dots, i_k)$, and Conjecture 1);
- `ahmBound` (Section 2, Theorem 2: the Araujo-Pardo–Hernández-Cruz–Montellano-Ballesteros
  lower bound $n_{\mathrm{AHM}}[1, r; g]$, defined via `SimpleGraph.mooreBoundOdd`);
- `BiaffineVertex`, `biaffineGraph` ($B_q$), `ProjPlaneVertex`, `projPlaneGraph`
  ($G_{(2, q)}$), `projPlaneGraphIso`, and `biaffineGraphIsoInduceProjPlane` over any field `K`
  (Section 2).
-/

public section

namespace Papers.arxiv_2401_14768

open Finset Function

/-! ### 1. Regular Digraphs, Circulant Digraphs, and the Behzad–Chartrand–Wall Conjecture -/

/-- A finite loopless `z`-regular digraph of extended directed girth equal to `g`. -/
def IsDigraphParam {V : Type*} [Fintype V] (D : Digraph V) (z g : ℕ) : Prop :=
  Nonempty V ∧ D.IsLoopless ∧ D.IsRegularOfDegree z ∧ D.egirth = (g : ℕ∞)

/-- Definitional unfolding of `IsDigraphParam`. -/
lemma isDigraphParam_def {V : Type*} [Fintype V] (D : Digraph V) (z g : ℕ) :
    IsDigraphParam D z g =
      (Nonempty V ∧ D.IsLoopless ∧ D.IsRegularOfDegree z ∧ D.egirth = (g : ℕ∞)) := by rfl

/-- Characterization of `IsDigraphParam`. -/
theorem isDigraphParam_iff {V : Type*} [Fintype V] {D : Digraph V} {z g : ℕ} :
    IsDigraphParam D z g ↔
      Nonempty V ∧ D.IsLoopless ∧ D.IsRegularOfDegree z ∧ D.egirth = (g : ℕ∞) := by rfl

/-- Existence of a loopless `z`-regular digraph of girth `g` and exact order `n`. -/
def HasDigraphParamOfOrder (z g n : ℕ) : Prop :=
  ∃ D : Digraph (Fin n), IsDigraphParam D z g

/-- Definitional unfolding of `HasDigraphParamOfOrder`. -/
lemma hasDigraphParamOfOrder_def (z g n : ℕ) :
    HasDigraphParamOfOrder z g n = (∃ D : Digraph (Fin n), IsDigraphParam D z g) := by rfl

/-- Any finite loopless `z`-regular digraph of girth `g` on `V` witnesses
`HasDigraphParamOfOrder` at `Fintype.card V`. -/
theorem hasDigraphParamOfOrder_of_digraph {V : Type*} [Fintype V]
    {D : Digraph V} {z g : ℕ} (hD : IsDigraphParam D z g) :
    HasDigraphParamOfOrder z g (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Digraph (Fin (Fintype.card V)) := ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩
  let φ : D.Iso E :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change D.Adj (e.symm (e u)) (e.symm (e v)) ↔ D.Adj u v
        simp }
  refine ⟨E, ⟨φ hD.1.some⟩, (φ.isLoopless_iff).mp hD.2.1, ?_, ?_⟩
  · exact (Digraph.Iso.isRegularOfDegree_iff φ).mp hD.2.2.1
  · rw [φ.egirth_eq, hD.2.2.2]

/-- The minimum order `n[z, g]` of a `z`-regular loopless digraph of girth `g` (`0` if none
exists). -/
noncomputable def digraphCageOrder (z g : ℕ) : ℕ :=
  sInf {n : ℕ | HasDigraphParamOfOrder z g n}

/-- Definitional unfolding of `digraphCageOrder`. -/
lemma digraphCageOrder_def (z g : ℕ) :
    digraphCageOrder z g = sInf {n : ℕ | HasDigraphParamOfOrder z g n} := by rfl

/-- Any loopless `z`-regular digraph of girth `g` gives an upper bound on `digraphCageOrder z g`.
-/
theorem digraphCageOrder_le_card {V : Type*} [Fintype V] {D : Digraph V} {z g : ℕ}
    (hD : IsDigraphParam D z g) : digraphCageOrder z g ≤ Fintype.card V :=
  Nat.sInf_le (hasDigraphParamOfOrder_of_digraph hD)

/-- If every loopless `z`-regular digraph of girth `g` has at least `m` vertices and at least one
exists, then `m ≤ digraphCageOrder z g`. -/
theorem le_digraphCageOrder_of_forall {z g m : ℕ}
    (hex : ∃ n, HasDigraphParamOfOrder z g n)
    (hlb : ∀ (n : ℕ) (D : Digraph (Fin n)), IsDigraphParam D z g → m ≤ n) :
    m ≤ digraphCageOrder z g :=
  le_csInf hex fun n ⟨D, hD⟩ ↦ hlb n D hD

/-- The circulant digraph $\vec{C}_n(S)$ on `ZMod n` with connection set `S : Finset (ZMod n)`:
an arc `(a, b)` exists iff `b - a ∈ S`. -/
def circulantDigraph (n : ℕ) (S : Finset (ZMod n)) : Digraph (ZMod n) :=
  ⟨fun a b ↦ b - a ∈ S⟩

/-- Definitional unfolding of `circulantDigraph`. -/
lemma circulantDigraph_def (n : ℕ) (S : Finset (ZMod n)) :
    circulantDigraph n S = ⟨fun a b ↦ b - a ∈ S⟩ := by rfl

/-- Adjacency characterization in `circulantDigraph`. -/
@[simp]
theorem circulantDigraph_adj (n : ℕ) (S : Finset (ZMod n)) (a b : ZMod n) :
    (circulantDigraph n S).Adj a b ↔ b - a ∈ S := by rfl

/-- Decidability of adjacency in `circulantDigraph`. -/
instance instDecidableRelCirculantDigraph (n : ℕ) (S : Finset (ZMod n)) :
    DecidableRel (circulantDigraph n S).Adj :=
  fun a b ↦ decidable_of_iff (b - a ∈ S) (circulantDigraph_adj n S a b).symm

/-- The circulant digraph on `ZMod n` with connection set `S` is loopless and `S.card`-regular
whenever `0 ∉ S` and `n ≥ 1`. -/
theorem isRegularDigraph_circulantDigraph {n : ℕ} [NeZero n] {S : Finset (ZMod n)}
    (h0 : (0 : ZMod n) ∉ S) :
    (circulantDigraph n S).IsLoopless ∧ (circulantDigraph n S).IsRegularOfDegree S.card := by
  refine ⟨fun v hv ↦ h0 (by simpa using hv), fun v ↦ ⟨?_, ?_⟩⟩
  · rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w - v) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj] at hw
      exact hw
    · exact sub_left_injective h
    · refine ⟨v + s, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj]
      simpa using hs
  · rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ v - u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj] at hu
      exact hu
    · exact sub_right_injective h
    · refine ⟨v - s, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj]
      simpa using hs

/-- Conjecture 1 (Behzad–Chartrand–Wall, 1970, `arxiv-OnMixedCages.tex:147-149`): for all
`z ≥ 1` and `g ≥ 2`, the minimum order of a `z`-regular loopless digraph of girth `g` is
`z * (g - 1) + 1`. -/
def BehzadChartrandWallConjecture : Prop :=
  ∀ z g : ℕ, 1 ≤ z → 2 ≤ g → digraphCageOrder z g = z * (g - 1) + 1

/-- Definitional unfolding of `BehzadChartrandWallConjecture`. -/
lemma behzadChartrandWallConjecture_def :
    BehzadChartrandWallConjecture =
      (∀ z g : ℕ, 1 ≤ z → 2 ≤ g → digraphCageOrder z g = z * (g - 1) + 1) := by rfl

/-! ### 2. The AHM Lower Bound Function -/

/-- The AHM lower bound $n_{\mathrm{AHM}}[1, r; g]$ from Equation (1)
(`arxiv-OnMixedCages.tex:169-177`), expressed via `SimpleGraph.mooreBoundOdd`:
- for even girth `g = 2k`: $2 \left(1 + \sum_{i=1}^{k-1} n_0[r, 2i+1]\right)$,
- for odd girth `g = 2k + 1`: $2 \left(1 + \sum_{i=1}^{k-1} n_0[r, 2i+1]\right) + n_0[r, 2k+1]$. -/
def ahmBound (r g : ℕ) : ℕ :=
  if g % 2 = 0 then
    2 * (1 + ∑ i ∈ Finset.Ico 1 (g / 2), SimpleGraph.mooreBoundOdd r i)
  else
    2 * (1 + ∑ i ∈ Finset.Ico 1 (g / 2), SimpleGraph.mooreBoundOdd r i) +
      SimpleGraph.mooreBoundOdd r (g / 2)

/-- Definitional unfolding of `ahmBound`. -/
lemma ahmBound_def (r g : ℕ) :
    ahmBound r g =
      if g % 2 = 0 then
        2 * (1 + ∑ i ∈ Finset.Ico 1 (g / 2), SimpleGraph.mooreBoundOdd r i)
      else
        2 * (1 + ∑ i ∈ Finset.Ico 1 (g / 2), SimpleGraph.mooreBoundOdd r i) +
          SimpleGraph.mooreBoundOdd r (g / 2) := by rfl

/-- Even-girth formula for `ahmBound`. -/
theorem ahmBound_two_mul (r k : ℕ) :
    ahmBound r (2 * k) =
      2 * (1 + ∑ i ∈ Finset.Ico 1 k, SimpleGraph.mooreBoundOdd r i) := by
  simp [ahmBound]

/-- Odd-girth formula for `ahmBound`. -/
theorem ahmBound_two_mul_add_one (r k : ℕ) :
    ahmBound r (2 * k + 1) =
      2 * (1 + ∑ i ∈ Finset.Ico 1 k, SimpleGraph.mooreBoundOdd r i) +
        SimpleGraph.mooreBoundOdd r k := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [ahmBound, hmod, hdiv]

/-- Concrete evaluation $n_{\mathrm{AHM}}[1, 3; 6] = 30$ (Section 5). -/
@[simp] theorem ahmBound_three_six : ahmBound 3 6 = 30 := by
  rw [ahmBound_def]; simp only [SimpleGraph.mooreBoundOdd_def]; decide

/-- Concrete evaluation $n_{\mathrm{AHM}}[1, 1; 4] = 6$. -/
@[simp] theorem ahmBound_one_four : ahmBound 1 4 = 6 := by
  rw [ahmBound_def]; simp only [SimpleGraph.mooreBoundOdd_def]; decide

/-- Concrete evaluation $n_{\mathrm{AHM}}[1, 2; 4] = 8$. -/
@[simp] theorem ahmBound_two_four : ahmBound 2 4 = 8 := by
  rw [ahmBound_def]; simp only [SimpleGraph.mooreBoundOdd_def]; decide

/-- Concrete evaluation $n_{\mathrm{AHM}}[1, 5; 6] = 66$ (Section 4, Figure 3). -/
@[simp] theorem ahmBound_five_six : ahmBound 5 6 = 66 := by
  rw [ahmBound_def]; simp only [SimpleGraph.mooreBoundOdd_def]; decide

/-! ### 3. Incidence Graphs $B_q$ (Biaffine Plane) and $G_{(2, q)}$ (Projective Plane) -/

/-- Vertices of the biaffine plane incidence graph $B_q$ over a field `K`:
`Sum.inl (x, y)` is the point `(x, y)` and `Sum.inr (m, b)` is the line `[m, b]`. -/
abbrev BiaffineVertex (K : Type*) := (K × K) ⊕ (K × K)

/-- The incidence graph $B_q$ of the biaffine plane over a field `K`
(`arxiv-OnMixedCages.tex:141`): point `(x, y)` is adjacent to line `[m, b]` iff `y = m * x + b`. -/
def biaffineGraph (K : Type*) [Field K] : SimpleGraph (BiaffineVertex K) where
  Adj u v :=
    match u, v with
    | Sum.inl (x, y), Sum.inr (m, b) => y = m * x + b
    | Sum.inr (m, b), Sum.inl (x, y) => y = m * x + b
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Adjacency between a point and a line in `biaffineGraph K`. -/
@[simp]
theorem biaffineGraph_adj_inl_inr {K : Type*} [Field K] (x y m b : K) :
    (biaffineGraph K).Adj (Sum.inl (x, y)) (Sum.inr (m, b)) ↔ y = m * x + b := by rfl

/-- Adjacency between a line and a point in `biaffineGraph K`. -/
@[simp]
theorem biaffineGraph_adj_inr_inl {K : Type*} [Field K] (m b x y : K) :
    (biaffineGraph K).Adj (Sum.inr (m, b)) (Sum.inl (x, y)) ↔ y = m * x + b := by rfl

/-- No two points are adjacent in `biaffineGraph K`. -/
@[simp]
theorem biaffineGraph_adj_inl_inl {K : Type*} [Field K] (p₁ p₂ : K × K) :
    (biaffineGraph K).Adj (Sum.inl p₁) (Sum.inl p₂) ↔ False := by rfl

/-- No two lines are adjacent in `biaffineGraph K`. -/
@[simp]
theorem biaffineGraph_adj_inr_inr {K : Type*} [Field K] (l₁ l₂ : K × K) :
    (biaffineGraph K).Adj (Sum.inr l₁) (Sum.inr l₂) ↔ False := by rfl

/-- Decidability of adjacency in `biaffineGraph K`. -/
instance instDecidableRelBiaffineGraph {K : Type*} [Field K] [DecidableEq K] :
    DecidableRel (biaffineGraph K).Adj := fun u v ↦ by
  cases u with
  | inl p =>
    cases v with
    | inl q => exact isFalse (by simp)
    | inr l =>
      exact decidable_of_iff (p.2 = l.1 * p.1 + l.2)
        (biaffineGraph_adj_inl_inr p.1 p.2 l.1 l.2).symm
  | inr l =>
    cases v with
    | inl p =>
      exact decidable_of_iff (p.2 = l.1 * p.1 + l.2)
        (biaffineGraph_adj_inr_inl l.1 l.2 p.1 p.2).symm
    | inr m => exact isFalse (by simp)

/-- Vertices of the projective plane incidence graph $G_{(2, q)}$ over a field `K`
(`arxiv-OnMixedCages.tex:129-139`):
- `pInf` ($P_\infty$), `lInf` ($L_\infty$),
- `pClass i` ($P_i$), `lClass i` ($L_i$) for `i : K`,
- `pt x y` ($(x, y)$), `ln m b` ($[m, b]$) for `x, y, m, b : K`. -/
inductive ProjPlaneVertex (K : Type*) where
  | pInf
  | lInf
  | pClass (i : K)
  | lClass (i : K)
  | pt (x y : K)
  | ln (m b : K)
  deriving DecidableEq

/-- Equivalence between `ProjPlaneVertex K` and a standard sum type, yielding `Fintype`. -/
def projPlaneVertexEquiv (K : Type*) :
    ProjPlaneVertex K ≃ (Unit ⊕ Unit) ⊕ (K ⊕ K) ⊕ ((K × K) ⊕ (K × K)) where
  toFun
    | .pInf => Sum.inl (Sum.inl ())
    | .lInf => Sum.inl (Sum.inr ())
    | .pClass i => Sum.inr (Sum.inl (Sum.inl i))
    | .lClass i => Sum.inr (Sum.inl (Sum.inr i))
    | .pt x y => Sum.inr (Sum.inr (Sum.inl (x, y)))
    | .ln m b => Sum.inr (Sum.inr (Sum.inr (m, b)))
  invFun
    | Sum.inl (Sum.inl ()) => .pInf
    | Sum.inl (Sum.inr ()) => .lInf
    | Sum.inr (Sum.inl (Sum.inl i)) => .pClass i
    | Sum.inr (Sum.inl (Sum.inr i)) => .lClass i
    | Sum.inr (Sum.inr (Sum.inl (x, y))) => .pt x y
    | Sum.inr (Sum.inr (Sum.inr (m, b))) => .ln m b
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (⟨⟩ | ⟨⟩) | (i | i) | (⟨x, y⟩ | ⟨m, b⟩) <;> rfl

/-- `Fintype` instance on `ProjPlaneVertex K`. -/
instance instFintypeProjPlaneVertex (K : Type*) [Fintype K] : Fintype (ProjPlaneVertex K) :=
  Fintype.ofEquiv _ (projPlaneVertexEquiv K).symm

/-- Order of $G_{(2, q)}$ is $2 q^2 + 2 q + 2$ (`arxiv-OnMixedCages.tex:139`). -/
theorem card_projPlaneVertex (K : Type*) [Fintype K] :
    Fintype.card (ProjPlaneVertex K) = 2 * Fintype.card K ^ 2 + 2 * Fintype.card K + 2 := by
  rw [Fintype.card_congr (projPlaneVertexEquiv K)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
  ring

/-- The incidence graph $G_{(2, q)}$ of the projective plane $PG(2, K)$
(`arxiv-OnMixedCages.tex:129-139`). -/
def projPlaneGraph (K : Type*) [Field K] : SimpleGraph (ProjPlaneVertex K) where
  Adj u v :=
    match u, v with
    | .pInf, .lInf | .lInf, .pInf => True
    | .lInf, .pClass _ | .pClass _, .lInf => True
    | .pInf, .lClass _ | .lClass _, .pInf => True
    | .lClass i, .pt x _ | .pt x _, .lClass i => x = i
    | .pClass i, .ln m _ | .ln m _, .pClass i => m = i
    | .pt x y, .ln m b | .ln m b, .pt x y => y = m * x + b
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Definitional adjacency formula for `projPlaneGraph K`. -/
theorem projPlaneGraph_adj_iff {K : Type*} [Field K] (u v : ProjPlaneVertex K) :
    (projPlaneGraph K).Adj u v ↔
      match u, v with
      | .pInf, .lInf | .lInf, .pInf => True
      | .lInf, .pClass _ | .pClass _, .lInf => True
      | .pInf, .lClass _ | .lClass _, .pInf => True
      | .lClass i, .pt x _ | .pt x _, .lClass i => x = i
      | .pClass i, .ln m _ | .ln m _, .pClass i => m = i
      | .pt x y, .ln m b | .ln m b, .pt x y => y = m * x + b
      | _, _ => False := by rfl

/-- Decidability of adjacency in `projPlaneGraph K`. -/
instance instDecidableRelProjPlaneGraph (K : Type*) [Field K] [DecidableEq K] :
    DecidableRel (projPlaneGraph K).Adj := fun u v ↦ by
  cases u <;> cases v <;>
    exact decidable_of_iff _ (projPlaneGraph_adj_iff _ _).symm

/-- A ring isomorphism `e : K₁ ≃+* K₂` induces a graph isomorphism between `projPlaneGraph K₁`
and `projPlaneGraph K₂`, preserving `pInf`, `lInf`, `pClass`, `lClass`, `pt`, and `ln` via `e`. -/
def projPlaneGraphIso {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    projPlaneGraph K₁ ≃g projPlaneGraph K₂ where
  toFun
    | .pInf => .pInf
    | .lInf => .lInf
    | .pClass i => .pClass (e i)
    | .lClass i => .lClass (e i)
    | .pt x y => .pt (e x) (e y)
    | .ln m b => .ln (e m) (e b)
  invFun
    | .pInf => .pInf
    | .lInf => .lInf
    | .pClass i => .pClass (e.symm i)
    | .lClass i => .lClass (e.symm i)
    | .pt x y => .pt (e.symm x) (e.symm y)
    | .ln m b => .ln (e.symm m) (e.symm b)
  left_inv v := by cases v <;> simp
  right_inv v := by cases v <;> simp
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;>
      simp [projPlaneGraph_adj_iff, ← map_mul, ← map_add]

/-- `projPlaneGraphIso e` fixes `pInf`. -/
@[simp]
theorem projPlaneGraphIso_pInf {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    projPlaneGraphIso e .pInf = .pInf := by rfl

/-- `projPlaneGraphIso e` fixes `lInf`. -/
@[simp]
theorem projPlaneGraphIso_lInf {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    projPlaneGraphIso e .lInf = .lInf := by rfl

/-- `projPlaneGraphIso e` maps `pClass i` to `pClass (e i)`. -/
@[simp]
theorem projPlaneGraphIso_pClass {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂)
    (i : K₁) :
    projPlaneGraphIso e (.pClass i) = .pClass (e i) := by rfl

/-- `projPlaneGraphIso e` maps `lClass i` to `lClass (e i)`. -/
@[simp]
theorem projPlaneGraphIso_lClass {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂)
    (i : K₁) :
    projPlaneGraphIso e (.lClass i) = .lClass (e i) := by rfl

/-- `projPlaneGraphIso e` maps `pt x y` to `pt (e x) (e y)`. -/
@[simp]
theorem projPlaneGraphIso_pt {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂)
    (x y : K₁) :
    projPlaneGraphIso e (.pt x y) = .pt (e x) (e y) := by rfl

/-- `projPlaneGraphIso e` maps `ln m b` to `ln (e m) (e b)`. -/
@[simp]
theorem projPlaneGraphIso_ln {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂)
    (m b : K₁) :
    projPlaneGraphIso e (.ln m b) = .ln (e m) (e b) := by rfl

/-- The inverse of `projPlaneGraphIso e` equals `projPlaneGraphIso e.symm`. -/
@[simp]
theorem projPlaneGraphIso_symm {K₁ K₂ : Type*} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    (projPlaneGraphIso e).symm = projPlaneGraphIso e.symm := by
  ext v
  cases v <;> rfl

/-- The biaffine plane incidence graph `biaffineGraph K` ($B_q$) is isomorphic to the induced
subgraph of `projPlaneGraph K` ($G_{(2, q)}$) obtained by deleting $P_\infty$, $L_\infty$, and
all classes $P_i, L_i$ (`arxiv-OnMixedCages.tex:141`). -/
def biaffineGraphIsoInduceProjPlane (K : Type*) [Field K] :
    biaffineGraph K ≃g
      (projPlaneGraph K).induce
        {v : ProjPlaneVertex K | (∃ x y, v = .pt x y) ∨ (∃ m b, v = .ln m b)} where
  toFun
    | Sum.inl (x, y) => ⟨.pt x y, Or.inl ⟨x, y, rfl⟩⟩
    | Sum.inr (m, b) => ⟨.ln m b, Or.inr ⟨m, b, rfl⟩⟩
  invFun
    | ⟨.pt x y, _⟩ => Sum.inl (x, y)
    | ⟨.ln m b, _⟩ => Sum.inr (m, b)
    | ⟨.pInf, h⟩ | ⟨.lInf, h⟩ | ⟨.pClass _, h⟩ | ⟨.lClass _, h⟩ =>
      False.elim (by rcases h with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq)
  left_inv v := by rcases v with ⟨x, y⟩ | ⟨m, b⟩ <;> rfl
  right_inv v := by
    rcases v with ⟨⟨⟩ | ⟨⟩ | i | i | ⟨x, y⟩ | ⟨m, b⟩, hv⟩
    · exact False.elim (by rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    · exact False.elim (by rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    · exact False.elim (by rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    · exact False.elim (by rcases hv with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    · rfl
    · rfl
  map_rel_iff' := by
    intro u v
    rcases u with ⟨x, y⟩ | ⟨m, b⟩ <;> rcases v with ⟨x', y'⟩ | ⟨m', b'⟩ <;>
      simp [projPlaneGraph_adj_iff]

/-- `biaffineGraphIsoInduceProjPlane K` sends point `Sum.inl (x, y)` to `.pt x y`. -/
@[simp]
theorem biaffineGraphIsoInduceProjPlane_inl {K : Type*} [Field K] (x y : K) :
    biaffineGraphIsoInduceProjPlane K (Sum.inl (x, y)) =
      ⟨.pt x y, Or.inl ⟨x, y, rfl⟩⟩ := by rfl

/-- `biaffineGraphIsoInduceProjPlane K` sends line `Sum.inr (m, b)` to `.ln m b`. -/
@[simp]
theorem biaffineGraphIsoInduceProjPlane_inr {K : Type*} [Field K] (m b : K) :
    biaffineGraphIsoInduceProjPlane K (Sum.inr (m, b)) =
      ⟨.ln m b, Or.inr ⟨m, b, rfl⟩⟩ := by rfl

/-- Inverse evaluation of `biaffineGraphIsoInduceProjPlane K` on a point vertex `.pt x y`. -/
@[simp]
theorem biaffineGraphIsoInduceProjPlane_symm_pt {K : Type*} [Field K] (x y : K)
    (h : (∃ x' y', ProjPlaneVertex.pt x y = .pt x' y') ∨
      (∃ m b, ProjPlaneVertex.pt x y = .ln m b)) :
    (biaffineGraphIsoInduceProjPlane K).symm ⟨.pt x y, h⟩ = Sum.inl (x, y) := by rfl

/-- Inverse evaluation of `biaffineGraphIsoInduceProjPlane K` on a line vertex `.ln m b`. -/
@[simp]
theorem biaffineGraphIsoInduceProjPlane_symm_ln {K : Type*} [Field K] (m b : K)
    (h : (∃ x y, ProjPlaneVertex.ln m b = .pt x y) ∨
      (∃ m' b', ProjPlaneVertex.ln m b = .ln m' b')) :
    (biaffineGraphIsoInduceProjPlane K).symm ⟨.ln m b, h⟩ = Sum.inr (m, b) := by rfl

end Papers.arxiv_2401_14768
