module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumi Basu, Bedanta Bose, "Zero-Set
   Intersection Graph On C+(X)", arXiv:2407.08235, https://arxiv.org/abs/2407.08235. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.ZeroSetGraph.Rigidity
public import Papers.arxiv_2407_08235.PreliminariesAndCliques
public import Papers.arxiv_2407_08235.PrimeCliquesAndNeighbourhood

/-!
# Graph Isomorphisms of $\Gamma(C_+(X))$ and Realcompact Rigidity

This module formalizes Section 4 of Soumi Basu and Bedanta Bose, *Zero-Set Intersection Graph On
$C_+(X)$* (`arXiv:2407.08235`), establishing the equivalence among graph isomorphisms of
$\Gamma(C_+(X))$, graph isomorphisms of $\Gamma(C(X))$, semiring isomorphisms of
$C(X, \mathbb{R}_{\ge 0})$, ring isomorphisms of $C(X, \mathbb{R})$, and homeomorphisms of
realcompact spaces in Lean with standard axioms:

1. **Semiring and $\Gamma(C(X))$-induced graph isomorphisms**: any semiring isomorphism
   $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$ induces a graph isomorphism
   $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ (`nnrealZeroSetGraphIso_of_ringEquiv`),
   and for realcompact spaces $X$ and $Y$, any $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$
   yields $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$
   (`nnrealZeroSetGraphIso_of_zeroSetGraphIso`).
2. **Jordan decomposition of nonunits**: every nonunit $f \in C(X, \mathbb{R})$ splits into
   nonunit parts `posPartNonunit f` and `negPartNegNonunit f` in $\Gamma(C_+(X))$ whose closed
   neighbourhoods cover $\Gamma(C_+(X))$, together with uniqueness of orthogonal nonnegative and
   nonpositive decompositions (`eq_posPart_negPart_of_add_mul_eq_zero`).
3. **Extension $\bar{\varphi}$ from $\Gamma(C_+(X))$ to $\Gamma(C(X))$**: every graph
   isomorphism $\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ preserves the
   zero vertex (`map_zero_of_nnrealZeroSetGraph_iso`) and extends constructively via
   `extendFun φ f := ι(φ(f^+)) - ι(φ((-f)^+))` to a graph isomorphism
   `extendGraphIsoOfNNRealGraphIso φ : zeroSetGraph X ≃g zeroSetGraph Y`.
4. **Full equivalence and realcompact rigidity**: for arbitrary topological spaces $X$ and $Y$,
   $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ if and only if
   $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$
   (`nonempty_nnrealZeroSetGraph_iso_iff_nonempty_zeroSetGraph_iso`); for realcompact spaces $X$
   and $Y$, all five structures $X \simeq_{\mathrm{t}} Y$,
   $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$,
   $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$,
   $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$, and
   $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ are equivalent (`tfae_realcompact_zeroSetGraph`).

## Main declarations

- `Papers.«arxiv-2407.08235».nnrealZeroSetGraphIso_of_ringEquiv`
- `Papers.«arxiv-2407.08235».nonempty_nnrealZeroSetGraph_iso_of_nonempty_nnrealRingEquiv`
- `Papers.«arxiv-2407.08235».nnrealZeroSetGraphIso_of_zeroSetGraphIso`
- `Papers.«arxiv-2407.08235».nonempty_nnrealZeroSetGraph_iso_of_nonempty_zeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».posPartNonunit`
- `Papers.«arxiv-2407.08235».negPartNegNonunit`
- `Papers.«arxiv-2407.08235».closedNeighborSet_posPartNonunit_union_negPartNegNonunit`
- `Papers.«arxiv-2407.08235».eq_posPart_negPart_of_add_mul_eq_zero`
- `Papers.«arxiv-2407.08235».map_zero_of_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».extendFun`
- `Papers.«arxiv-2407.08235».extend_pos_mul_neg_eq_zero`
- `Papers.«arxiv-2407.08235».extendVertex`
- `Papers.«arxiv-2407.08235».extendGraphIsoOfNNRealGraphIso`
- `Papers.«arxiv-2407.08235».nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».nonempty_nnrealZeroSetGraph_iso_iff_nonempty_zeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».nonempty_homeomorph_iff_nonempty_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».tfae_realcompact_zeroSetGraph`

## Source correspondence

- `main.tex` (Section 4, lines 394--543):
  - `\label{5.10}`: `nnrealZeroSetGraphIso_of_ringEquiv`,
    `nonempty_nnrealZeroSetGraph_iso_of_nonempty_nnrealRingEquiv`.
  - `\label{big graph to small}`: `nnrealZeroSetGraphIso_of_zeroSetGraphIso`,
    `nonempty_nnrealZeroSetGraph_iso_of_nonempty_zeroSetGraph_iso`.
  - `\label{obs 1}`: `posPartNonunit`, `negPartNegNonunit`, `nnrealZeroSet_posPartNonunit`,
    `nnrealZeroSet_negPartNegNonunit`, `closedNeighborSet_posPartNonunit_union_negPartNegNonunit`,
    `nnrealZeroSet_posPartNonunit_union_negPartNegNonunit`,
    `posPartNonunit_mul_negPartNegNonunit`.
  - `\label{prop obs}`: `eq_posPart_negPart_of_add_mul_eq_zero`.
  - `\label{obs 2}`: `closedNeighborSet_extend_union`, `extend_pos_mul_neg_eq_zero` (resolving
    the source sign typo `f^-` for `-f^-` in item (ii)), `posPartNNReal_extendFun`,
    `neg_posPartNNReal_extendFun`, `nnrealZeroSet_extend_union`.
  - `\label{bijection}`, `\label{graph homo}`, `\label{small graph to big}`:
    `extendVertex`, `extendGraphIsoOfNNRealGraphIso`,
    `extendGraphIsoOfNNRealGraphIso_bijective`, `extendGraphIsoOfNNRealGraphIso_map_adj_iff`,
    `nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso`.
  - `\label{small iff big graph isomorphism}`:
    `nonempty_nnrealZeroSetGraph_iso_iff_nonempty_zeroSetGraph_iso`.
  - `\label{homeomorphic iff graph isomorphic}`:
    `nonempty_homeomorph_iff_nonempty_nnrealZeroSetGraph_iso`.
  - `\label{combined main result}` and TikZ pentagon: `tfae_realcompact_zeroSetGraph`.
-/

@[expose] public section

open Set Topology
open scoped Cardinal NNReal

namespace Papers.arxiv_2407_08235

/-! ### 1. Semiring isomorphisms and realcompact graph transfer -/

section SemiringAndBigGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A semiring isomorphism $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$ induces a
graph isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def nnrealZeroSetGraphIso_of_ringEquiv (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :
    ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y :=
  e.nnrealZeroSetGraphIso

/-- Definitional unfolding of `nnrealZeroSetGraphIso_of_ringEquiv`. -/
lemma nnrealZeroSetGraphIso_of_ringEquiv_def (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :
    nnrealZeroSetGraphIso_of_ringEquiv e = e.nnrealZeroSetGraphIso :=
  rfl

/-- Evaluation of `nnrealZeroSetGraphIso_of_ringEquiv`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIso_of_ringEquiv_apply (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (nnrealZeroSetGraphIso_of_ringEquiv e u).1 = e u.1 :=
  rfl

/-- Evaluation of `(nnrealZeroSetGraphIso_of_ringEquiv e).symm`. -/
@[simp, grind =]
theorem nnrealZeroSetGraphIso_of_ringEquiv_symm_apply (e : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0))
    (v : {g : C(Y, ℝ≥0) // ¬ IsUnit g}) :
    ((nnrealZeroSetGraphIso_of_ringEquiv e).symm v).1 = e.symm v.1 :=
  rfl

/-- Existence of a semiring isomorphism $C(X, \mathbb{R}_{\ge 0}) \simeq+*
C(Y, \mathbb{R}_{\ge 0})$ implies existence of a graph isomorphism
$\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
theorem nonempty_nnrealZeroSetGraph_iso_of_nonempty_nnrealRingEquiv :
    Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) →
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
  | ⟨e⟩ => ⟨nnrealZeroSetGraphIso_of_ringEquiv e⟩

/-- For realcompact spaces $X$ and $Y$, any graph isomorphism
$\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$ induces a graph isomorphism
$\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
noncomputable def nnrealZeroSetGraphIso_of_zeroSetGraphIso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (φ : ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y) :
    ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y :=
  nnrealZeroSetGraphIso_of_ringEquiv
    (ContinuousMap.ringEquivToNNReal (ContinuousMap.realRingEquivOfZeroSetGraphIso hX hY φ))

/-- For realcompact spaces $X$ and $Y$, if $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$, then
$\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
theorem nonempty_nnrealZeroSetGraph_iso_of_nonempty_zeroSetGraph_iso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y) →
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
  | ⟨φ⟩ => ⟨nnrealZeroSetGraphIso_of_zeroSetGraphIso hX hY φ⟩

end SemiringAndBigGraph

/-! ### 2. Jordan decomposition of nonunits and orthogonal uniqueness -/

section JordanDecomposition

variable {X : Type*} [TopologicalSpace X]

/-- Positive part $f^+ = \max(f, 0) \in C(X, \mathbb{R}_{\ge 0})$ of a nonunit
$f \in C(X, \mathbb{R})$, bundled as a vertex of $\Gamma(C_+(X))$. -/
def posPartNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) : {g : C(X, ℝ≥0) // ¬ IsUnit g} :=
  ⟨f.1.posPartNNReal, by
    rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (ContinuousMap.isUnit_iff_zeroSet_eq_empty f.1).mpr f.2)
    refine Set.nonempty_iff_ne_empty.mp ⟨x, ?_⟩
    rw [ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.posPartNNReal_apply,
      Real.toNNReal_eq_zero]
    exact (ContinuousMap.mem_zeroSet_iff.mp hx).le⟩

/-- Negative part $(-f)^+ = \max(-f, 0) \in C(X, \mathbb{R}_{\ge 0})$ of a nonunit
$f \in C(X, \mathbb{R})$, bundled as a vertex of $\Gamma(C_+(X))$. -/
def negPartNegNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) : {g : C(X, ℝ≥0) // ¬ IsUnit g} :=
  ⟨(-f.1).posPartNNReal, by
    rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (ContinuousMap.isUnit_iff_zeroSet_eq_empty f.1).mpr f.2)
    refine Set.nonempty_iff_ne_empty.mp ⟨x, ?_⟩
    rw [ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.posPartNNReal_apply,
      ContinuousMap.neg_apply, Real.toNNReal_eq_zero, neg_nonpos]
    exact (ContinuousMap.mem_zeroSet_iff.mp hx).ge⟩

/-- The underlying function of `posPartNonunit f` is `f.1.posPartNNReal`. -/
@[simp, grind =]
theorem val_posPartNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (posPartNonunit f).1 = f.1.posPartNNReal :=
  rfl

/-- The underlying function of `negPartNegNonunit f` is `(-f.1).posPartNNReal`. -/
@[simp, grind =]
theorem val_negPartNegNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (negPartNegNonunit f).1 = (-f.1).posPartNNReal :=
  rfl

/-- Zero set of `f.posPartNNReal` in $C(X, \mathbb{R}_{\ge 0})$. -/
@[simp, grind =]
theorem nnrealZeroSet_posPartNNReal (f : C(X, ℝ)) :
    f.posPartNNReal.nnrealZeroSet = {x : X | f x ≤ 0} := by
  ext x
  simp [Real.toNNReal_eq_zero]

/-- Zero set of `posPartNonunit f`: $\{x \in X \mid f(x) \le 0\}$. -/
theorem nnrealZeroSet_posPartNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (posPartNonunit f).1.nnrealZeroSet = {x : X | f.1 x ≤ 0} := by
  simp

/-- Zero set of `negPartNegNonunit f`: $\{x \in X \mid 0 \le f(x)\}$. -/
theorem nnrealZeroSet_negPartNegNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (negPartNegNonunit f).1.nnrealZeroSet = {x : X | 0 ≤ f.1 x} := by
  simp

/-- The zero sets of `posPartNonunit f` and `negPartNegNonunit f` cover $X$. -/
theorem nnrealZeroSet_posPartNonunit_union_negPartNegNonunit
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (posPartNonunit f).1.nnrealZeroSet ∪ (negPartNegNonunit f).1.nnrealZeroSet = Set.univ := by
  ext x
  simp only [Set.mem_union, nnrealZeroSet_posPartNonunit, nnrealZeroSet_negPartNegNonunit,
    Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact le_total (f.1 x) 0

/-- The closed neighbourhoods of `posPartNonunit f` and `negPartNegNonunit f` cover the vertex
set of $\Gamma(C_+(X))$. -/
theorem closedNeighborSet_posPartNonunit_union_negPartNegNonunit
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet (posPartNonunit f) ∪
      (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet (negPartNegNonunit f) =
      Set.univ := by
  ext g
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨x, hx⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty g.1).mp g.2
  rcases le_total (f.1 x) 0 with hle | hge
  · left
    rw [SimpleGraph.mem_closedNeighborSet]
    rcases eq_or_ne g (posPartNonunit f) with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ⟨hne.symm, ⟨x, ?_, hx⟩⟩
      rw [nnrealZeroSet_posPartNonunit]
      exact hle
  · right
    rw [SimpleGraph.mem_closedNeighborSet]
    rcases eq_or_ne g (negPartNegNonunit f) with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ⟨hne.symm, ⟨x, ?_, hx⟩⟩
      rw [nnrealZeroSet_negPartNegNonunit]
      exact hge

/-- Product orthogonality of the positive and negative parts of a nonunit $f \in C(X, \mathbb{R})$:
$f^+ \cdot (-f)^+ = 0$. -/
theorem posPartNonunit_mul_negPartNegNonunit (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (posPartNonunit f).1 * (negPartNegNonunit f).1 = 0 :=
  ContinuousMap.posPartNNReal_mul_neg f.1

/-- Uniqueness of orthogonal nonnegative/nonpositive decomposition: if $f = g + h$ in
$C(X, \mathbb{R})$ with $g \ge 0$, $h \le 0$, and $g \cdot h = 0$, then $g = f^+$ and
$h = -(-f)^+$. -/
theorem eq_posPart_negPart_of_add_mul_eq_zero {f g h : C(X, ℝ)} (hadd : f = g + h)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, h x ≤ 0) (hmul : g * h = 0) :
    g = ContinuousMap.nnrealToRealHom f.posPartNNReal ∧
      h = -ContinuousMap.nnrealToRealHom (-f).posPartNNReal := by
  refine ⟨ContinuousMap.ext fun x ↦ ?_, ContinuousMap.ext fun x ↦ ?_⟩
  · have hmulx : g x * h x = 0 := DFunLike.congr_fun hmul x
    have hfx : f x = g x + h x := DFunLike.congr_fun hadd x
    rw [ContinuousMap.nnrealToRealHom_apply, ContinuousMap.posPartNNReal_apply,
      Real.coe_toNNReal']
    rcases mul_eq_zero.mp hmulx with hg0 | hh0
    · have hle : f x ≤ 0 := by linarith [hh x]
      rw [hg0, max_eq_right hle]
    · have hge : 0 ≤ f x := by linarith [hg x]
      rw [hh0, add_zero] at hfx
      rw [hfx] at hge ⊢
      rw [max_eq_left hge]
  · have hmulx : g x * h x = 0 := DFunLike.congr_fun hmul x
    have hfx : f x = g x + h x := DFunLike.congr_fun hadd x
    rw [ContinuousMap.neg_apply, ContinuousMap.nnrealToRealHom_apply,
      ContinuousMap.posPartNNReal_apply, ContinuousMap.neg_apply, Real.coe_toNNReal']
    rcases mul_eq_zero.mp hmulx with hg0 | hh0
    · have hle : f x ≤ 0 := by linarith [hh x]
      have hneg : 0 ≤ -f x := neg_nonneg.mpr hle
      rw [hg0, zero_add] at hfx
      rw [max_eq_left hneg, neg_neg, hfx]
    · have hge : 0 ≤ f x := by linarith [hg x]
      have hneg : -f x ≤ 0 := neg_nonpos.mpr hge
      rw [hh0, max_eq_right hneg, neg_zero]

end JordanDecomposition

/-! ### 3. Extending a graph isomorphism from $\Gamma(C_+(X))$ to $\Gamma(C(X))$ -/

section ExtensionOfGraphIso

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every graph isomorphism $\Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ between nonempty
spaces maps the zero vertex $0 \in \Gamma(C_+(X))$ to the zero vertex $0 \in \Gamma(C_+(Y))$. -/
theorem map_zero_of_nnrealZeroSetGraph_iso [Nonempty X] [Nonempty Y]
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :
    φ (nnrealZeroSetGraphZero X) = nnrealZeroSetGraphZero Y := by
  have hsub : (φ.symm (nnrealZeroSetGraphZero Y)).1.nnrealZeroSet ⊆
      (nnrealZeroSetGraphZero X).1.nnrealZeroSet := fun x _ ↦ by simp
  rw [nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso φ, φ.apply_symm_apply] at hsub
  refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
  exact hsub (by simp)

/-- The extended continuous map $\bar{\varphi}(f) := \iota(\varphi(f^+)) - \iota(\varphi((-f)^+))$
in $C(Y, \mathbb{R})$ associated to a graph isomorphism
$\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def extendFun
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) : C(Y, ℝ) :=
  ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1 -
    ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1

/-- Definitional unfolding of `extendFun`. -/
lemma extendFun_def
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    extendFun φ f = ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1 -
      ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1 :=
  rfl

/-- Pointwise evaluation of `extendFun`. -/
@[simp, grind =]
theorem extendFun_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) (y : Y) :
    extendFun φ f y = ((φ (posPartNonunit f)).1 y : ℝ) - ((φ (negPartNegNonunit f)).1 y : ℝ) :=
  rfl

/-- Closed neighbourhoods of $\varphi(f^+)$ and $\varphi((-f)^+)$ cover the vertex set of
$\Gamma(C_+(Y))$. -/
theorem closedNeighborSet_extend_union
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (ContinuousMap.nnrealZeroSetGraph Y).closedNeighborSet (φ (posPartNonunit f)) ∪
      (ContinuousMap.nnrealZeroSetGraph Y).closedNeighborSet (φ (negPartNegNonunit f)) =
      Set.univ := by
  rw [← φ.image_closedNeighborSet, ← φ.image_closedNeighborSet, ← Set.image_union,
    closedNeighborSet_posPartNonunit_union_negPartNegNonunit,
    Set.image_univ_of_surjective φ.surjective]

/-- Product orthogonality of the images $\varphi(f^+)$ and $\varphi((-f)^+)$ in
$C(Y, \mathbb{R}_{\ge 0})$: $\varphi(f^+) \cdot \varphi((-f)^+) = 0$. -/
theorem extend_pos_mul_neg_eq_zero
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (φ (posPartNonunit f)).1 * (φ (negPartNegNonunit f)).1 = 0 := by
  by_contra hne
  let a := (φ (posPartNonunit f)).1
  let b := (φ (negPartNegNonunit f)).1
  let k : C(Y, ℝ≥0) := a * b
  have hk_ex : ∃ y₀ : Y, k y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousMap.ext hall)
  obtain ⟨y₀, hy₀⟩ := hk_ex
  have hk_pos : (0 : ℝ) < (k y₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy₀)
  have ha0 : a y₀ ≠ 0 := left_ne_zero_of_mul hy₀
  have hb0 : b y₀ ≠ 0 := right_ne_zero_of_mul hy₀
  let w0 : C(Y, ℝ≥0) :=
    ⟨fun y ↦ Real.toNNReal ((k y₀ : ℝ) / 2 - (k y : ℝ)),
      continuous_real_toNNReal.comp
        (continuous_const.sub (NNReal.continuous_coe.comp k.continuous))⟩
  have hw0_y₀ : w0 y₀ = 0 := Real.toNNReal_of_nonpos (by linarith)
  have hw0_nu : ¬ IsUnit w0 :=
    (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty w0).mpr ⟨y₀, hw0_y₀⟩
  let w : {g : C(Y, ℝ≥0) // ¬ IsUnit g} := ⟨w0, hw0_nu⟩
  have hw_mem : w ∈ (ContinuousMap.nnrealZeroSetGraph Y).closedNeighborSet
      (φ (posPartNonunit f)) ∪
      (ContinuousMap.nnrealZeroSetGraph Y).closedNeighborSet (φ (negPartNegNonunit f)) := by
    rw [closedNeighborSet_extend_union φ f]
    trivial
  have hw_disj : k.nnrealZeroSet ∩ w0.nnrealZeroSet = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, ContinuousMap.mem_nnrealZeroSet_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hky hwy
    have h0 : Real.toNNReal ((k y₀ : ℝ) / 2 - (k y : ℝ)) = 0 := hwy
    rw [hky, NNReal.coe_zero, sub_zero, Real.toNNReal_eq_zero] at h0
    linarith
  rcases hw_mem with hw_pos | hw_neg
  · rcases ((ContinuousMap.nnrealZeroSetGraph Y).mem_closedNeighborSet _ _).mp hw_pos with
      heq | hadj
    · have hwy₀ : (φ (posPartNonunit f)).1 y₀ = 0 := by
        change a y₀ = 0
        have := congrArg (fun z : {g : C(Y, ℝ≥0) // ¬ IsUnit g} ↦ z.1 y₀) heq
        exact this.symm.trans hw0_y₀
      exact ha0 hwy₀
    · obtain ⟨y, hay, hwy⟩ := hadj.2
      have hky : y ∈ k.nnrealZeroSet := by
        change a y * b y = 0
        rw [show a y = 0 from hay, zero_mul]
      have : y ∈ k.nnrealZeroSet ∩ w0.nnrealZeroSet := ⟨hky, hwy⟩
      rw [hw_disj] at this
      exact this
  · rcases ((ContinuousMap.nnrealZeroSetGraph Y).mem_closedNeighborSet _ _).mp hw_neg with
      heq | hadj
    · have hwy₀ : (φ (negPartNegNonunit f)).1 y₀ = 0 := by
        change b y₀ = 0
        have := congrArg (fun z : {g : C(Y, ℝ≥0) // ¬ IsUnit g} ↦ z.1 y₀) heq
        exact this.symm.trans hw0_y₀
      exact hb0 hwy₀
    · obtain ⟨y, hby, hwy⟩ := hadj.2
      have hky : y ∈ k.nnrealZeroSet := by
        change a y * b y = 0
        rw [show b y = 0 from hby, mul_zero]
      have : y ∈ k.nnrealZeroSet ∩ w0.nnrealZeroSet := ⟨hky, hwy⟩
      rw [hw_disj] at this
      exact this

/-- The zero sets of $\varphi(f^+)$ and $\varphi((-f)^+)$ cover $Y$. -/
theorem nnrealZeroSet_extend_union
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (φ (posPartNonunit f)).1.nnrealZeroSet ∪ (φ (negPartNegNonunit f)).1.nnrealZeroSet =
      Set.univ := by
  rw [← ContinuousMap.nnrealZeroSet_mul, extend_pos_mul_neg_eq_zero]
  ext y
  simp

/-- For every nonunit $f \in C(X, \mathbb{R})$, `extendFun φ f` is a nonunit of
$C(Y, \mathbb{R})$. -/
theorem not_isUnit_extendFun
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) : ¬ IsUnit (extendFun φ f) := by
  by_cases hf0 : f.1 = 0
  · have hpos_eq : posPartNonunit f = negPartNegNonunit f := Subtype.ext (by ext x; simp [hf0])
    have hext0 : extendFun φ f = 0 := by simp [extendFun, hpos_eq]
    obtain ⟨y₀, _⟩ :=
      (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty (φ (posPartNonunit f)).1).mp
        (φ (posPartNonunit f)).2
    have : Nonempty Y := ⟨y₀⟩
    rw [hext0]
    exact ContinuousMap.not_isUnit_zero_of_nonempty
  · have hne_parts : posPartNonunit f ≠ negPartNegNonunit f := fun heq ↦ hf0 <| by
      have hval : (posPartNonunit f).1 = (negPartNegNonunit f).1 := congrArg Subtype.val heq
      have hsq : (posPartNonunit f).1 * (posPartNonunit f).1 = 0 := by
        calc (posPartNonunit f).1 * (posPartNonunit f).1
            = (posPartNonunit f).1 * (negPartNegNonunit f).1 := by rw [hval]
          _ = 0 := posPartNonunit_mul_negPartNegNonunit f
      have hpos0 : f.1.posPartNNReal = 0 := ContinuousMap.ext fun x ↦ by
        have hx := congrArg (fun k : C(X, ℝ≥0) ↦ k x) hsq
        exact mul_self_eq_zero.mp hx
      have hneg0 : (-f.1).posPartNNReal = 0 := by
        simpa [val_posPartNonunit, val_negPartNegNonunit, hpos0] using hval.symm
      simpa [hpos0, hneg0] using (ContinuousMap.posPartNNReal_sub_neg f.1).symm
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (ContinuousMap.isUnit_iff_zeroSet_eq_empty f.1).mpr f.2)
    have hadj_X : (ContinuousMap.nnrealZeroSetGraph X).Adj
        (posPartNonunit f) (negPartNegNonunit f) := by
      refine ⟨hne_parts, ⟨x₀, ?_, ?_⟩⟩
      · rw [nnrealZeroSet_posPartNonunit]
        exact (ContinuousMap.mem_zeroSet_iff.mp hx₀).le
      · rw [nnrealZeroSet_negPartNegNonunit]
        exact (ContinuousMap.mem_zeroSet_iff.mp hx₀).ge
    have hadj_Y : (ContinuousMap.nnrealZeroSetGraph Y).Adj
        (φ (posPartNonunit f)) (φ (negPartNegNonunit f)) := φ.map_rel_iff.mpr hadj_X
    obtain ⟨y₀, hy₀_pos, hy₀_neg⟩ := hadj_Y.2
    rw [ContinuousMap.isUnit_iff_zeroSet_eq_empty]
    refine Set.nonempty_iff_ne_empty.mp ⟨y₀, ?_⟩
    rw [ContinuousMap.mem_zeroSet_iff, extendFun_apply,
      NNReal.coe_eq_zero.mpr hy₀_pos, NNReal.coe_eq_zero.mpr hy₀_neg, sub_zero]

/-- Vertex image $\bar{\varphi}(f) \in V(\Gamma(C(Y)))$ of $f \in V(\Gamma(C(X)))$ under a
graph isomorphism $\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$. -/
def extendVertex
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) : {h : C(Y, ℝ) // ¬ IsUnit h} :=
  ⟨extendFun φ f, not_isUnit_extendFun φ f⟩

/-- Definitional unfolding of `extendVertex`. -/
lemma extendVertex_def
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    extendVertex φ f = ⟨extendFun φ f, not_isUnit_extendFun φ f⟩ :=
  rfl

/-- Underlying continuous function of `extendVertex φ f`. -/
@[simp, grind =]
theorem val_extendVertex
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (extendVertex φ f).1 = extendFun φ f :=
  rfl

/-- Positive part of `extendFun φ f`: $(\bar{\varphi}(f))^+ = \varphi(f^+)$. -/
theorem posPartNNReal_extendFun
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (extendFun φ f).posPartNNReal = (φ (posPartNonunit f)).1 := by
  let g := ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1
  let h := -ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1
  have hdecomp := eq_posPart_negPart_of_add_mul_eq_zero (f := extendFun φ f) (g := g) (h := h)
    (sub_eq_add_neg _ _) (fun y ↦ ((φ (posPartNonunit f)).1 y).2)
    (fun y ↦ neg_nonpos.mpr ((φ (negPartNegNonunit f)).1 y).2) (by
      change ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1 *
          (-ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1) = 0
      rw [mul_neg, ← map_mul, extend_pos_mul_neg_eq_zero, map_zero, neg_zero])
  exact ContinuousMap.nnrealToRealHom_injective hdecomp.1.symm

/-- Negative part of `extendFun φ f`: $(-\bar{\varphi}(f))^+ = \varphi((-f)^+)$. -/
theorem neg_posPartNNReal_extendFun
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    (-extendFun φ f).posPartNNReal = (φ (negPartNegNonunit f)).1 := by
  let g := ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1
  let h := -ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1
  have hdecomp := eq_posPart_negPart_of_add_mul_eq_zero (f := extendFun φ f) (g := g) (h := h)
    (sub_eq_add_neg _ _) (fun y ↦ ((φ (posPartNonunit f)).1 y).2)
    (fun y ↦ neg_nonpos.mpr ((φ (negPartNegNonunit f)).1 y).2) (by
      change ContinuousMap.nnrealToRealHom (φ (posPartNonunit f)).1 *
          (-ContinuousMap.nnrealToRealHom (φ (negPartNegNonunit f)).1) = 0
      rw [mul_neg, ← map_mul, extend_pos_mul_neg_eq_zero, map_zero, neg_zero])
  exact ContinuousMap.nnrealToRealHom_injective (neg_injective hdecomp.2.symm)

/-- Positive part vertex of `extendVertex φ f` equals `φ (posPartNonunit f)`. -/
@[simp, grind =]
theorem posPartNonunit_extendVertex
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    posPartNonunit (extendVertex φ f) = φ (posPartNonunit f) :=
  Subtype.ext (posPartNNReal_extendFun φ f)

/-- Negative part vertex of `extendVertex φ f` equals `φ (negPartNegNonunit f)`. -/
@[simp, grind =]
theorem negPartNegNonunit_extendVertex
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    negPartNegNonunit (extendVertex φ f) = φ (negPartNegNonunit f) :=
  Subtype.ext (neg_posPartNNReal_extendFun φ f)

/-- Left inverse property for `extendVertex`. -/
@[simp]
theorem extendVertex_symm_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    extendVertex φ.symm (extendVertex φ f) = f := by
  refine Subtype.ext ?_
  change extendFun φ.symm (extendVertex φ f) = f.1
  rw [extendFun, posPartNonunit_extendVertex, negPartNegNonunit_extendVertex,
    φ.symm_apply_apply, φ.symm_apply_apply, val_posPartNonunit, val_negPartNegNonunit]
  exact ContinuousMap.posPartNNReal_sub_neg f.1

/-- Right inverse property for `extendVertex`. -/
@[simp]
theorem extendVertex_apply_symm
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (g : {h : C(Y, ℝ) // ¬ IsUnit h}) :
    extendVertex φ (extendVertex φ.symm g) = g :=
  extendVertex_symm_apply φ.symm g

private lemma extendVertex_inter_nonempty_of_inter_nonempty
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (ψ : ContinuousMap.nnrealZeroSetGraph A ≃g ContinuousMap.nnrealZeroSetGraph B)
    (f g : {h : C(A, ℝ) // ¬ IsUnit h})
    (hne : (f.1.zeroSet ∩ g.1.zeroSet).Nonempty) :
    ((extendVertex ψ f).1.zeroSet ∩ (extendVertex ψ g).1.zeroSet).Nonempty := by
  let s0 : C(A, ℝ≥0) := f.1.absToNNReal ^ 2 + g.1.absToNNReal ^ 2
  have hs0_zero : s0.nnrealZeroSet = f.1.zeroSet ∩ g.1.zeroSet := by
    ext x
    simp only [s0, ContinuousMap.nnrealZeroSet_add, Set.mem_inter_iff,
      ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.pow_apply, pow_eq_zero_iff two_ne_zero,
      ← NNReal.coe_eq_zero, ContinuousMap.absToNNReal_apply, abs_eq_zero,
      ContinuousMap.mem_zeroSet_iff]
  have hs0_nu : ¬ IsUnit s0 :=
    (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty s0).mpr (hs0_zero ▸ hne)
  let s : {h : C(A, ℝ≥0) // ¬ IsUnit h} := ⟨s0, hs0_nu⟩
  have hsub_fpos : s.1.nnrealZeroSet ⊆ (posPartNonunit f).1.nnrealZeroSet := fun x hx ↦ by
    have hfx : f.1 x = 0 := ((hs0_zero ▸ hx : x ∈ f.1.zeroSet ∩ g.1.zeroSet).1)
    rw [nnrealZeroSet_posPartNonunit]
    exact hfx.le
  have hsub_fneg : s.1.nnrealZeroSet ⊆ (negPartNegNonunit f).1.nnrealZeroSet := fun x hx ↦ by
    have hfx : f.1 x = 0 := ((hs0_zero ▸ hx : x ∈ f.1.zeroSet ∩ g.1.zeroSet).1)
    rw [nnrealZeroSet_negPartNegNonunit]
    exact hfx.ge
  have hsub_gpos : s.1.nnrealZeroSet ⊆ (posPartNonunit g).1.nnrealZeroSet := fun x hx ↦ by
    have hgx : g.1 x = 0 := ((hs0_zero ▸ hx : x ∈ f.1.zeroSet ∩ g.1.zeroSet).2)
    rw [nnrealZeroSet_posPartNonunit]
    exact hgx.le
  have hsub_gneg : s.1.nnrealZeroSet ⊆ (negPartNegNonunit g).1.nnrealZeroSet := fun x hx ↦ by
    have hgx : g.1 x = 0 := ((hs0_zero ▸ hx : x ∈ f.1.zeroSet ∩ g.1.zeroSet).2)
    rw [nnrealZeroSet_negPartNegNonunit]
    exact hgx.ge
  rw [nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso ψ] at hsub_fpos
  rw [nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso ψ] at hsub_fneg
  rw [nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso ψ] at hsub_gpos
  rw [nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso ψ] at hsub_gneg
  obtain ⟨y₀, hy₀⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty (ψ s).1).mp (ψ s).2
  refine ⟨y₀, ?_, ?_⟩
  · rw [ContinuousMap.mem_zeroSet_iff, val_extendVertex, extendFun_apply,
      NNReal.coe_eq_zero.mpr (hsub_fpos hy₀), NNReal.coe_eq_zero.mpr (hsub_fneg hy₀), sub_zero]
  · rw [ContinuousMap.mem_zeroSet_iff, val_extendVertex, extendFun_apply,
      NNReal.coe_eq_zero.mpr (hsub_gpos hy₀), NNReal.coe_eq_zero.mpr (hsub_gneg hy₀), sub_zero]

/-- Nonempty intersection of zero sets is preserved and reflected by `extendVertex φ`. -/
theorem zeroSet_extendVertex_subset_iff
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f g : {h : C(X, ℝ) // ¬ IsUnit h}) :
    ((extendVertex φ f).1.zeroSet ∩ (extendVertex φ g).1.zeroSet).Nonempty ↔
      (f.1.zeroSet ∩ g.1.zeroSet).Nonempty := by
  refine ⟨fun hne ↦ ?_, extendVertex_inter_nonempty_of_inter_nonempty φ f g⟩
  have hback := extendVertex_inter_nonempty_of_inter_nonempty φ.symm
    (extendVertex φ f) (extendVertex φ g) hne
  rwa [extendVertex_symm_apply, extendVertex_symm_apply] at hback

/-- Constructive extension of a graph isomorphism
$\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$ to a graph isomorphism
$\bar{\varphi} \colon \Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$. -/
def extendGraphIsoOfNNRealGraphIso
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :
    ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y where
  toFun := extendVertex φ
  invFun := extendVertex φ.symm
  left_inv := extendVertex_symm_apply φ
  right_inv := extendVertex_apply_symm φ
  map_rel_iff' {f g} := by
    rw [ContinuousMap.zeroSetGraph_adj, ContinuousMap.zeroSetGraph_adj]
    simp only [Equiv.coe_fn_mk]
    rw [zeroSet_extendVertex_subset_iff]
    refine and_congr_left' (not_congr ?_)
    exact ⟨fun h ↦ by
        have h' := congrArg (extendVertex φ.symm) h
        simpa using h',
      fun h ↦ h ▸ rfl⟩

/-- Evaluation of `extendGraphIsoOfNNRealGraphIso`. -/
@[simp, grind =]
theorem extendGraphIsoOfNNRealGraphIso_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (f : {h : C(X, ℝ) // ¬ IsUnit h}) :
    extendGraphIsoOfNNRealGraphIso φ f = extendVertex φ f :=
  rfl

/-- Evaluation of `(extendGraphIsoOfNNRealGraphIso φ).symm`. -/
@[simp, grind =]
theorem extendGraphIsoOfNNRealGraphIso_symm_apply
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (g : {h : C(Y, ℝ) // ¬ IsUnit h}) :
    (extendGraphIsoOfNNRealGraphIso φ).symm g = extendVertex φ.symm g :=
  rfl

/-- The extended map $\bar{\varphi}$ is a bijection between the vertex sets of $\Gamma(C(X))$ and
$\Gamma(C(Y))$. -/
theorem extendGraphIsoOfNNRealGraphIso_bijective
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :
    Function.Bijective (extendGraphIsoOfNNRealGraphIso φ) :=
  (extendGraphIsoOfNNRealGraphIso φ).bijective

/-- The extended map $\bar{\varphi}$ preserves and reflects adjacency between $\Gamma(C(X))$ and
$\Gamma(C(Y))$. -/
theorem extendGraphIsoOfNNRealGraphIso_map_adj_iff
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    {f g : {h : C(X, ℝ) // ¬ IsUnit h}} :
    (ContinuousMap.zeroSetGraph Y).Adj (extendGraphIsoOfNNRealGraphIso φ f)
        (extendGraphIsoOfNNRealGraphIso φ g) ↔
      (ContinuousMap.zeroSetGraph X).Adj f g :=
  (extendGraphIsoOfNNRealGraphIso φ).map_rel_iff

end ExtensionOfGraphIso

/-! ### 4. Main equivalences and combined realcompact rigidity -/

section MainEquivalences

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $\Gamma(C_+(X))$ and $\Gamma(C_+(Y))$ are graph isomorphic, then $\Gamma(C(X))$ and
$\Gamma(C(Y))$ are graph isomorphic (for arbitrary topological spaces $X$ and $Y$). -/
theorem nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso :
    Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) →
      Nonempty (ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y)
  | ⟨φ⟩ => ⟨extendGraphIsoOfNNRealGraphIso φ⟩

private lemma nnrealFiberEquivRealFiber_nonempty {Z : Type*} [TopologicalSpace Z]
    (A : ContinuousMap.NonemptyZeroSet Z) :
    Nonempty ({u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)} ≃
      {u : {f : C(Z, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set Z)}) := by
  classical
  by_cases hA : (A : Set Z) = Set.univ
  · obtain ⟨z₀, _⟩ := A.nonempty
    have : Nonempty Z := ⟨z₀⟩
    let u0 : {u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)} :=
      ⟨nnrealZeroSetGraphZero Z, by ext z; simp [hA]⟩
    let v0 : {u : {f : C(Z, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set Z)} :=
      ⟨ContinuousMap.zeroSetGraphZero Z, by ext z; simp [hA]⟩
    have hu : ∀ u : {u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)},
        u = u0 := fun ⟨u, huA⟩ ↦ Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦ by
      have hz : z ∈ u.1.nnrealZeroSet := by rw [huA, hA]; trivial
      exact hz
    have hv : ∀ v : {u : {f : C(Z, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set Z)},
        v = v0 := fun ⟨v, hvA⟩ ↦ Subtype.ext <| Subtype.ext <| ContinuousMap.ext fun z ↦ by
      have hz : z ∈ v.1.zeroSet := by rw [hvA, hA]; trivial
      exact hz
    exact ⟨
      { toFun := fun _ ↦ v0
        invFun := fun _ ↦ u0
        left_inv := fun u ↦ (hu u).symm
        right_inv := fun v ↦ (hv v).symm }⟩
  · have hz₀_ex : ∃ z₀ : Z, z₀ ∉ (A : Set Z) := by
      by_contra hall
      push Not at hall
      exact hA (Set.eq_univ_of_forall hall)
    obtain ⟨z₀, hz₀⟩ := hz₀_ex
    obtain ⟨u₀, hu₀⟩ := A.exists_nonunit
    let w₀Fun : C(Z, ℝ≥0) := u₀.1.absToNNReal
    have hw₀_zero : w₀Fun.nnrealZeroSet = (A : Set Z) := by
      rw [← hu₀]
      ext z
      rw [ContinuousMap.mem_nnrealZeroSet_iff, ← NNReal.coe_eq_zero,
        ContinuousMap.absToNNReal_apply, abs_eq_zero, ContinuousMap.mem_zeroSet_iff]
    have hw₀_nu : ¬ IsUnit w₀Fun :=
      (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty w₀Fun).mpr (hw₀_zero ▸ A.nonempty)
    let w₀ : {f : C(Z, ℝ≥0) // ¬ IsUnit f} := ⟨w₀Fun, hw₀_nu⟩
    have hw₀_z₀ : w₀.1 z₀ ≠ 0 := by
      intro h0
      have hz : z₀ ∈ w₀.1.nnrealZeroSet := h0
      rw [hw₀_zero] at hz
      exact hz₀ hz
    let Fpos := {u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)}
    let Freal := {u : {f : C(Z, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set Z)}
    let seq : ℕ → Fpos := fun n ↦
      ⟨⟨ContinuousMap.const Z ((n : ℝ≥0) + 1) * w₀.1, by
        rw [not_isUnit_nnreal_iff_nnrealZeroSet_nonempty]
        obtain ⟨z₁, hz₁⟩ := A.nonempty
        refine ⟨z₁, ?_⟩
        change ((n : ℝ≥0) + 1) * w₀.1 z₁ = 0
        have hw₁ : w₀.1 z₁ = 0 := by
          rw [← ContinuousMap.mem_nnrealZeroSet_iff, hw₀_zero]
          exact hz₁
        rw [hw₁, mul_zero]⟩, by
        ext z
        simp only [ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.mul_apply,
          ContinuousMap.const_apply, mul_eq_zero]
        have hpos : (n : ℝ≥0) + 1 ≠ 0 := (Nat.cast_add_one_pos n).ne'
        rw [← hw₀_zero, ContinuousMap.mem_nnrealZeroSet_iff]
        simp [hpos, w₀]⟩
    have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
      have hval := congrArg (fun x : Fpos ↦ x.1.1 z₀) hmn
      change ((m : ℝ≥0) + 1) * w₀.1 z₀ = ((n : ℝ≥0) + 1) * w₀.1 z₀ at hval
      have heq := add_right_cancel (mul_right_cancel₀ hw₀_z₀ hval)
      exact Nat.cast_injective heq
    have : Infinite Fpos := Infinite.of_injective seq hseq_inj
    let e₁ : Fpos ↪ Freal :=
      { toFun := fun u ↦
          ⟨ContinuousMap.nnrealToRealGraphEmb Z u.1, by
            rw [ContinuousMap.nnrealToRealGraphEmb_apply, ContinuousMap.zeroSet_nnrealToRealHom]
            exact u.2⟩
        inj' := fun u v h ↦ Subtype.ext
          ((ContinuousMap.nnrealToRealGraphEmb Z).injective (congrArg Subtype.val h)) }
    let e₂ : Freal ↪ Fpos × Fpos :=
      { toFun := fun u ↦
          (⟨⟨w₀.1 + u.1.1.posPartNNReal, by
              rw [not_isUnit_nnreal_iff_nnrealZeroSet_nonempty, ContinuousMap.nnrealZeroSet_add,
                hw₀_zero, nnrealZeroSet_posPartNNReal]
              obtain ⟨z₁, hz₁⟩ := A.nonempty
              refine ⟨z₁, hz₁, ?_⟩
              have hu1 : u.1.1 z₁ = 0 := by
                rw [← ContinuousMap.mem_zeroSet_iff, u.2]
                exact hz₁
              exact hu1.le⟩, by
              rw [ContinuousMap.nnrealZeroSet_add, hw₀_zero, nnrealZeroSet_posPartNNReal]
              refine Set.inter_eq_left.mpr fun z hz ↦ ?_
              have huz : u.1.1 z = 0 := by
                rw [← ContinuousMap.mem_zeroSet_iff, u.2]
                exact hz
              exact huz.le⟩,
            ⟨⟨w₀.1 + (-u.1.1).posPartNNReal, by
              rw [not_isUnit_nnreal_iff_nnrealZeroSet_nonempty, ContinuousMap.nnrealZeroSet_add,
                hw₀_zero, nnrealZeroSet_posPartNNReal]
              obtain ⟨z₁, hz₁⟩ := A.nonempty
              refine ⟨z₁, hz₁, ?_⟩
              have hu1 : u.1.1 z₁ = 0 := by
                rw [← ContinuousMap.mem_zeroSet_iff, u.2]
                exact hz₁
              simp [hu1]⟩, by
              rw [ContinuousMap.nnrealZeroSet_add, hw₀_zero, nnrealZeroSet_posPartNNReal]
              refine Set.inter_eq_left.mpr fun z hz ↦ ?_
              have huz : u.1.1 z = 0 := by
                rw [← ContinuousMap.mem_zeroSet_iff, u.2]
                exact hz
              simp [huz]⟩)
        inj' := fun u v h ↦ by
          have h1 : w₀.1 + u.1.1.posPartNNReal = w₀.1 + v.1.1.posPartNNReal :=
            congrArg (fun p : Fpos × Fpos ↦ p.1.1.1) h
          have h2 : w₀.1 + (-u.1.1).posPartNNReal = w₀.1 + (-v.1.1).posPartNNReal :=
            congrArg (fun p : Fpos × Fpos ↦ p.2.1.1) h
          have hp : u.1.1.posPartNNReal = v.1.1.posPartNNReal :=
            ContinuousMap.ext fun z ↦ add_left_cancel (DFunLike.congr_fun h1 z)
          have hn : (-u.1.1).posPartNNReal = (-v.1.1).posPartNNReal :=
            ContinuousMap.ext fun z ↦ add_left_cancel (DFunLike.congr_fun h2 z)
          refine Subtype.ext (Subtype.ext ?_)
          rw [← ContinuousMap.posPartNNReal_sub_neg u.1.1,
            ← ContinuousMap.posPartNNReal_sub_neg v.1.1, hp, hn] }
    have hcard : #(Fpos × Fpos) = #Fpos := by simp
    obtain ⟨eProd⟩ := Cardinal.eq.mp hcard
    exact Function.Embedding.antisymm e₁ (e₂.trans eProd.toEmbedding)

private noncomputable def nnrealFiberEquivRealFiber {Z : Type*} [TopologicalSpace Z]
    (A : ContinuousMap.NonemptyZeroSet Z) :
    {u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)} ≃
      {u : {f : C(Z, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set Z)} :=
  Classical.choice (nnrealFiberEquivRealFiber_nonempty A)

private def sigmaEquivNNReal (Z : Type*) [TopologicalSpace Z] :
    {f : C(Z, ℝ≥0) // ¬ IsUnit f} ≃
      Σ A : ContinuousMap.NonemptyZeroSet Z,
        {u : {f : C(Z, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set Z)} where
  toFun u :=
    ⟨ContinuousMap.NonemptyZeroSet.ofNonunit (ContinuousMap.nnrealToRealGraphEmb Z u),
      ⟨u, by simp⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨A, ⟨u, hu⟩⟩
    have hA : ContinuousMap.NonemptyZeroSet.ofNonunit
        (ContinuousMap.nnrealToRealGraphEmb Z u) = A := by
      apply SetLike.coe_injective
      simpa using hu
    refine Sigma.ext hA ?_
    cases hA
    exact heq_of_eq (Subtype.ext rfl)

/-- For arbitrary topological spaces $X$ and $Y$, $\Gamma(C_+(X)) \simeq_{\mathrm{g}}
\Gamma(C_+(Y))$ if and only if $\Gamma(C(X)) \simeq_{\mathrm{g}} \Gamma(C(Y))$. -/
theorem nonempty_nnrealZeroSetGraph_iso_iff_nonempty_zeroSetGraph_iso :
    Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) ↔
      Nonempty (ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y) := by
  refine ⟨nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso, ?_⟩
  rintro ⟨φ⟩
  let Ψ := ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso φ
  let φFiber (A : ContinuousMap.NonemptyZeroSet X) :
      {u : {f : C(X, ℝ) // ¬ IsUnit f} // u.1.zeroSet = (A : Set X)} ≃
        {v : {g : C(Y, ℝ) // ¬ IsUnit g} // v.1.zeroSet = (Ψ A : Set Y)} :=
    { toFun := fun ⟨u, hu⟩ ↦
        ⟨φ u, by
          have hA : ContinuousMap.NonemptyZeroSet.ofNonunit u = A := SetLike.coe_injective hu
          have h := congrArg SetLike.coe
            (ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit φ u)
          simpa [Ψ, hA] using h.symm⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨φ.symm v, by
          have hB : ContinuousMap.NonemptyZeroSet.ofNonunit v = Ψ A := SetLike.coe_injective hv
          have h := congrArg SetLike.coe
            (ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_ofNonunit φ.symm v)
          rw [ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_symm] at h
          simpa [Ψ, hB] using h.symm⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (φ.symm_apply_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (φ.apply_symm_apply v) }
  let θ (A : ContinuousMap.NonemptyZeroSet X) :
      {u : {f : C(X, ℝ≥0) // ¬ IsUnit f} // u.1.nnrealZeroSet = (A : Set X)} ≃
        {v : {g : C(Y, ℝ≥0) // ¬ IsUnit g} // v.1.nnrealZeroSet = (Ψ A : Set Y)} :=
    (nnrealFiberEquivRealFiber A).trans
      ((φFiber A).trans (nnrealFiberEquivRealFiber (Ψ A)).symm)
  let e : {f : C(X, ℝ≥0) // ¬ IsUnit f} ≃ {g : C(Y, ℝ≥0) // ¬ IsUnit g} :=
    (sigmaEquivNNReal X).trans ((Equiv.sigmaCongr Ψ.toEquiv θ).trans (sigmaEquivNNReal Y).symm)
  have he_zero : ∀ u : {f : C(X, ℝ≥0) // ¬ IsUnit f},
      (e u).1.nnrealZeroSet =
        (Ψ (ContinuousMap.NonemptyZeroSet.ofNonunit
          (ContinuousMap.nnrealToRealGraphEmb X u)) : Set Y) := fun u ↦
    (θ (ContinuousMap.NonemptyZeroSet.ofNonunit
      (ContinuousMap.nnrealToRealGraphEmb X u)) ⟨u, by simp⟩).2
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  rw [ContinuousMap.nnrealZeroSetGraph_adj, ContinuousMap.nnrealZeroSetGraph_adj,
    he_zero u, he_zero v]
  have he_ne : e u ≠ e v ↔ u ≠ v := not_congr e.injective.eq_iff
  have hinter : ((Ψ (ContinuousMap.NonemptyZeroSet.ofNonunit
      (ContinuousMap.nnrealToRealGraphEmb X u)) : Set Y) ∩
      (Ψ (ContinuousMap.NonemptyZeroSet.ofNonunit
        (ContinuousMap.nnrealToRealGraphEmb X v)) : Set Y)).Nonempty ↔
      (u.1.nnrealZeroSet ∩ v.1.nnrealZeroSet).Nonempty := by
    have h := (ContinuousMap.nonemptyZeroSetOrderIsoOfGraphIso_inter_nonempty_iff φ
      (ContinuousMap.NonemptyZeroSet.ofNonunit (ContinuousMap.nnrealToRealGraphEmb X u))
      (ContinuousMap.NonemptyZeroSet.ofNonunit (ContinuousMap.nnrealToRealGraphEmb X v))).symm
    simpa [Ψ] using h
  exact and_congr he_ne hinter

/-- For realcompact spaces $X$ and $Y$, $X$ and $Y$ are homeomorphic if and only if
$\Gamma(C_+(X))$ and $\Gamma(C_+(Y))$ are graph isomorphic. -/
theorem nonempty_homeomorph_iff_nonempty_nnrealZeroSetGraph_iso
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (X ≃ₜ Y) ↔
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y) :=
  (ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_homeomorph hX hY).symm.trans
    nonempty_nnrealZeroSetGraph_iso_iff_nonempty_zeroSetGraph_iso.symm

/-- Combined five-way equivalence for realcompact spaces $X$ and $Y$: homeomorphism of spaces,
semiring isomorphism of $C_+(X)$ and $C_+(Y)$, graph isomorphism of $\Gamma(C_+(X))$ and
$\Gamma(C_+(Y))$, graph isomorphism of $\Gamma(C(X))$ and $\Gamma(C(Y))$, and ring isomorphism
of $C(X)$ and $C(Y)$ are all equivalent. -/
theorem tfae_realcompact_zeroSetGraph
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    [ Nonempty (X ≃ₜ Y),
      Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)),
      Nonempty (ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y),
      Nonempty (ContinuousMap.zeroSetGraph X ≃g ContinuousMap.zeroSetGraph Y),
      Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) ].TFAE := by
  tfae_have 1 → 2 :=
    (ContinuousMap.nonempty_homeomorph_iff_nonempty_nnrealRingEquiv hX hY).mp
  tfae_have 2 → 3 :=
    nonempty_nnrealZeroSetGraph_iso_of_nonempty_nnrealRingEquiv
  tfae_have 3 → 4 :=
    nonempty_zeroSetGraph_iso_of_nonempty_nnrealZeroSetGraph_iso
  tfae_have 4 → 5 :=
    (ContinuousMap.nonempty_zeroSetGraph_iso_iff_nonempty_realRingEquiv hX hY).mp
  tfae_have 5 → 1 :=
    (ContinuousMap.nonempty_homeomorph_iff_nonempty_realRingEquiv hX hY).mpr
  tfae_finish

end MainEquivalences

end Papers.arxiv_2407_08235
