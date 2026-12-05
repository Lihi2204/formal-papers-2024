module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Van Laer, Simon Vandevelde, Joost
   Vennekens, "Efficiently grounding FOL using bit vectors", arXiv:2408.07980,
   https://arxiv.org/abs/2408.07980. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07980.TypedFO

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Image

/-!
# Computing Satisfying Sets

Formalizes Section 3 (`Computing Satisfying Sets`, `main.tex:155-260`) of Van Laer, Vandevelde,
and Vennekens, "Efficiently grounding FOL using bit vectors" (`arXiv:2408.07980`).

## Main definitions

- `Papers.arxiv_2408_07980.satSet`: the satisfying set $[\phi :: \vec{x}]_S \subseteq
  \tau_{x_1}^S \times \dots \times \tau_{x_n}^S$ (`main.tex:161-163`).
- `Papers.arxiv_2408_07980.naiveSatSet`: Algorithm 1 (`alg:naive`, `main.tex:168-185`),
  enumerating all tuples in $\prod_{i=1}^n \tau_{x_i}^S$ and filtering by satisfaction.

## Main results

- `Papers.arxiv_2408_07980.coe_naiveSatSet`: correctness of Algorithm 1 (`alg:naive`).
- `Papers.arxiv_2408_07980.satSet_inf`, `Papers.arxiv_2408_07980.satSet_sup`,
  `Papers.arxiv_2408_07980.satSet_not`, `Papers.arxiv_2408_07980.satSet_rel`:
  Proposition 1 (`prop:satsetops`, `main.tex:199-208`).
- `Papers.arxiv_2408_07980.satSet_insertLayout` and
  `Papers.arxiv_2408_07980.satSet_insertLayout_eq_image`:
  Proposition 2 (`prop:varadd`, `main.tex:234-239`).
- `Papers.arxiv_2408_07980.satSet_swapLayout`:
  Proposition 3 (`prop:varswap`, `main.tex:241-247`).
- `Papers.arxiv_2408_07980.satSet_typedAll` and `Papers.arxiv_2408_07980.satSet_typedEx`:
  Proposition 4 (`prop:quant`, `main.tex:253-260`).
-/

public section

namespace Papers.arxiv_2408_07980

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w u' u''

section Definitions

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]

/-- The satisfying set $[\phi :: \vec{x}]_S \subseteq \tau_{x_1}^S \times \dots \times \tau_{x_n}^S$
of a formula `φ` with covering variable layout `xs : Fin n ↪ V` in structure `S`
(`main.tex:157-163`). -/
def satSet {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs) :
    Set (Fin n → D) :=
  { d : Fin n → D | d ∈ tupleDomain T varType D xs ∧ (restrictToLayout φ xs hfree).Realize d }

/-- Membership characterization for `satSet`. -/
theorem mem_satSet_iff {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V}
    {hfree : LayoutCovers φ xs} {d : Fin n → D} :
    d ∈ satSet T varType D φ xs hfree ↔
      d ∈ tupleDomain T varType D xs ∧ (restrictToLayout φ xs hfree).Realize d := by
  rfl

/-- Every satisfying set is a subset of the Cartesian product $\prod_i \tau_{x_i}^S$. -/
theorem satSet_subset_tupleDomain {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) :
    satSet T varType D φ xs hfree ⊆ tupleDomain T varType D xs :=
  fun _ hd ↦ hd.1

/-- Membership in `satSet` agrees with `φ.Realize ρ` for any valuation `ρ : V → D` extending `d`
along `xs`. -/
theorem mem_satSet_iff_realize {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V}
    {hfree : LayoutCovers φ xs} {d : Fin n → D} {ρ : V → D}
    (hρ : ∀ i : Fin n, ρ (xs i) = d i) :
    d ∈ satSet T varType D φ xs hfree ↔ d ∈ tupleDomain T varType D xs ∧ φ.Realize ρ := by
  rw [mem_satSet_iff, realize_restrictToLayout_iff φ xs hfree hρ]

/-- `satSet` is independent of the proof of `LayoutCovers`. -/
theorem satSet_proof_irrel {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (h₁ h₂ : LayoutCovers φ xs) :
    satSet T varType D φ xs h₁ = satSet T varType D φ xs h₂ :=
  rfl

/-- Computable decidability of `BoundedFormula.Realize` on a finite domain with decidable equality
and decidable relations. -/
def decidableBoundedFormulaRealize {α : Type*} [Fintype D] [DecidableEq D]
    (hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → D), Decidable (RelMap R xs)) :
    ∀ {l : ℕ} (φ : L.BoundedFormula α l) (v : α → D) (xs : Fin l → D),
      Decidable (φ.Realize v xs)
  | _, .falsum, _, _ => isFalse id
  | _, .equal _ _, _, _ => inferInstanceAs (Decidable (_ = _))
  | _, .rel R ts, v, xs => hrel R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .imp φ₁ φ₂, v, xs =>
    let _ := decidableBoundedFormulaRealize hrel φ₁ v xs
    let _ := decidableBoundedFormulaRealize hrel φ₂ v xs
    inferInstanceAs (Decidable (_ → _))
  | _, .all φ, v, xs =>
    let _ : ∀ a : D, Decidable (φ.Realize v (Fin.snoc xs a)) :=
      fun a ↦ decidableBoundedFormulaRealize hrel φ v (Fin.snoc xs a)
    inferInstanceAs (Decidable (∀ a : D, φ.Realize v (Fin.snoc xs a)))

/-- Algorithm 1 (`alg:naive`, `main.tex:168-185`): naive computation of $[\phi :: \vec{x}]_S$ by
iterating over all tuples $\vec{d} \in \prod_{i=1}^n \tau_{x_i}^S$ and testing satisfaction. -/
def naiveSatSet [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs)
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize d] :
    Finset (Fin n → D) :=
  (tupleFinset T varType D xs).filter fun d ↦ (restrictToLayout φ xs hfree).Realize d

/-- Membership characterization for `naiveSatSet`. -/
@[simp]
theorem mem_naiveSatSet_iff [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} {φ : L.Formula V} {xs : Fin n ↪ V} {hfree : LayoutCovers φ xs}
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize d]
    {d : Fin n → D} :
    d ∈ naiveSatSet T varType D φ xs hfree ↔ d ∈ satSet T varType D φ xs hfree := by
  simp [naiveSatSet, satSet]

/-- Correctness of Algorithm 1 (`alg:naive`, `main.tex:168-185`): `naiveSatSet` computes the exact
satisfying set $[\phi :: \vec{x}]_S$. -/
theorem coe_naiveSatSet [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs)
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize d] :
    (naiveSatSet T varType D φ xs hfree : Set (Fin n → D)) = satSet T varType D φ xs hfree := by
  ext d
  simp

/-- Cardinality upper bound for Algorithm 1 (`main.tex:188`): the number of tuples checked (and
hence the size of `naiveSatSet`) is bounded by $k^n$, where $k$ bounds every $|\tau_{x_i}^S|$. -/
theorem card_naiveSatSet_le [Fintype D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])]
    {n k : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V) (hfree : LayoutCovers φ xs)
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize d]
    (hk : ∀ i : Fin n, (T.typeFinset D (varType (xs i))).card ≤ k) :
    (naiveSatSet T varType D φ xs hfree).card ≤ k ^ n :=
  (Finset.card_filter_le _ _).trans (card_tupleFinset_le T varType D xs hk)

end Definitions

/-! ### Proposition 1: Boolean connectives and atomic formulas (`prop:satsetops`) -/

section PropSatSetOps

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]

/-- Proposition 1, bullet 1 (`prop:satsetops`, `main.tex:203`):
$[\psi_1 \land \psi_2 :: \vec{x}]_S = [\psi_1 :: \vec{x}]_S \cap [\psi_2 :: \vec{x}]_S$. -/
theorem satSet_inf {n : ℕ} (ψ₁ ψ₂ : L.Formula V) (xs : Fin n ↪ V)
    (h : LayoutCovers (ψ₁ ⊓ ψ₂) xs) :
    satSet T varType D (ψ₁ ⊓ ψ₂) xs h =
      satSet T varType D ψ₁ xs (layoutCovers_inf_iff.mp h).1 ∩
      satSet T varType D ψ₂ xs (layoutCovers_inf_iff.mp h).2 := by
  ext d
  simp only [mem_satSet_iff, Set.mem_inter_iff, realize_restrictToLayout_inf]
  tauto

/-- Proposition 1, bullet 2 (`prop:satsetops`, `main.tex:204`):
$[\psi_1 \lor \psi_2 :: \vec{x}]_S = [\psi_1 :: \vec{x}]_S \cup [\psi_2 :: \vec{x}]_S$. -/
theorem satSet_sup {n : ℕ} (ψ₁ ψ₂ : L.Formula V) (xs : Fin n ↪ V)
    (h : LayoutCovers (ψ₁ ⊔ ψ₂) xs) :
    satSet T varType D (ψ₁ ⊔ ψ₂) xs h =
      satSet T varType D ψ₁ xs (layoutCovers_sup_iff.mp h).1 ∪
      satSet T varType D ψ₂ xs (layoutCovers_sup_iff.mp h).2 := by
  ext d
  simp only [mem_satSet_iff, Set.mem_union, realize_restrictToLayout_sup]
  tauto

/-- Proposition 1, bullet 3 (`prop:satsetops`, `main.tex:205`):
$[\neg \psi :: \vec{x}]_S = (\tau_{x_1}^S \times \dots \times \tau_{x_n}^S) \setminus
[\psi :: \vec{x}]_S$. -/
theorem satSet_not {n : ℕ} (ψ : L.Formula V) (xs : Fin n ↪ V)
    (h : LayoutCovers ψ.not xs) :
    satSet T varType D ψ.not xs h =
      tupleDomain T varType D xs \ satSet T varType D ψ xs (layoutCovers_not_iff.mp h) := by
  ext d
  simp only [mem_satSet_iff, Set.mem_sdiff, realize_restrictToLayout_not]
  tauto

/-- Proposition 1, bullet 4 (`prop:satsetops`, `main.tex:206`):
for a relational atom $A = P(t_1, \dots, t_m)$, $[A :: \vec{x}]_S$ consists of all typed $n$-tuples
$\vec{d} \in \prod_i \tau_{x_i}^S$ such that $\vec{t}^{S[\vec{x}/\vec{d}]} \in P^S$. -/
theorem satSet_rel {n m : ℕ} (R : L.Relations m) (ts : Fin m → L.Term V) (xs : Fin n ↪ V)
    (h : LayoutCovers (R.formula ts) xs) :
    satSet T varType D (R.formula ts) xs h =
      { d ∈ tupleDomain T varType D xs |
        RelMap R fun j ↦ evalTerm (ts j) xs (layoutCovers_rel_iff.mp h j) d } := by
  ext d
  simp only [mem_satSet_iff, Set.mem_ofPred_eq, realize_restrictToLayout_rel]

/-- Equality atom companion to Proposition 1 (`main.tex:206`, `main.tex:670`):
$[t_1 = t_2 :: \vec{x}]_S = \{ \vec{d} \in \prod_i \tau_{x_i}^S \mid
t_1^{S[\vec{x}/\vec{d}]} = t_2^{S[\vec{x}/\vec{d}]} \}$. -/
theorem satSet_equal {n : ℕ} (t₁ t₂ : L.Term V) (xs : Fin n ↪ V)
    (h : LayoutCovers (t₁.equal t₂) xs) :
    satSet T varType D (t₁.equal t₂) xs h =
      { d ∈ tupleDomain T varType D xs |
        evalTerm t₁ xs (layoutCovers_equal_iff.mp h).1 d =
        evalTerm t₂ xs (layoutCovers_equal_iff.mp h).2 d } := by
  ext d
  simp only [mem_satSet_iff, Set.mem_ofPred_eq, realize_restrictToLayout_equal]

/-- Satisfying set of `⊥` is empty. -/
@[simp]
theorem satSet_bot {n : ℕ} (xs : Fin n ↪ V) (h : LayoutCovers (⊥ : L.Formula V) xs) :
    satSet T varType D (⊥ : L.Formula V) xs h = ∅ := by
  ext d
  simp [mem_satSet_iff]

/-- Satisfying set of `⊤` is the full tuple domain $\prod_i \tau_{x_i}^S$. -/
@[simp]
theorem satSet_top {n : ℕ} (xs : Fin n ↪ V) (h : LayoutCovers (⊤ : L.Formula V) xs) :
    satSet T varType D (⊤ : L.Formula V) xs h = tupleDomain T varType D xs := by
  ext d
  simp [mem_satSet_iff]

/-- Satisfying set of an implication $\psi_1 \Rightarrow \psi_2$ (`main.tex:132`). -/
theorem satSet_imp {n : ℕ} (ψ₁ ψ₂ : L.Formula V) (xs : Fin n ↪ V)
    (h : LayoutCovers (ψ₁.imp ψ₂) xs) :
    satSet T varType D (ψ₁.imp ψ₂) xs h =
      (tupleDomain T varType D xs \ satSet T varType D ψ₁ xs (layoutCovers_imp_iff.mp h).1) ∪
      satSet T varType D ψ₂ xs (layoutCovers_imp_iff.mp h).2 := by
  ext d
  simp only [mem_satSet_iff, Set.mem_union, Set.mem_sdiff, realize_restrictToLayout_imp]
  tauto

end PropSatSetOps

/-! ### Proposition 2: Adding a free variable to a layout (`prop:varadd`) -/

section PropVarAdd

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]

/-- Proposition 2 (`prop:varadd`, `main.tex:234-239`), membership form:
inserting a fresh variable $y \notin \vec{x}$ at position $i : \mathrm{Fin}\ (n + 1)$ gives
$\vec{d}' \in [\phi :: \vec{x}']_S \iff \mathrm{removeNth}_i(\vec{d}') \in [\phi :: \vec{x}]_S
\land d'_i \in \tau_y^S$. -/
theorem satSet_insertLayout {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (i : Fin (n + 1)) (y : V) (hy : y ∉ Set.range xs) :
    satSet T varType D φ (insertLayout xs i y hy) (hfree.insertLayout i y hy) =
      { d' : Fin (n + 1) → D |
        Fin.removeNth i d' ∈ satSet T varType D φ xs hfree ∧
        d' i ∈ T.typeInterp D (varType y) } := by
  ext d'
  simp only [mem_satSet_iff, Set.mem_ofPred_eq, mem_tupleDomain_iff]
  have hdom : (∀ k : Fin (n + 1), d' k ∈ T.typeInterp D (varType (insertLayout xs i y hy k))) ↔
      (∀ k : Fin n, Fin.removeNth i d' k ∈ T.typeInterp D (varType (xs k))) ∧
      d' i ∈ T.typeInterp D (varType y) := by
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, by simpa using h i⟩
      simpa [Fin.removeNth] using h (i.succAbove k)
    · rintro ⟨hrem, hi⟩ k
      by_cases hk : k = i
      · subst hk
        simpa using hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simpa [Fin.removeNth] using hrem j
  have hreal : (restrictToLayout φ (insertLayout xs i y hy)
        (hfree.insertLayout i y hy)).Realize d' ↔
      (restrictToLayout φ xs hfree).Realize (Fin.removeNth i d') := by
    refine realize_restrictToLayout_relabel φ _ _ fun v hv ↦ ?_
    set k := layoutIndex xs v (hfree v hv)
    have hk : xs k = v := layoutIndex_spec xs (hfree v hv)
    have hidx : layoutIndex (insertLayout xs i y hy) v (hfree.insertLayout i y hy v hv) =
        i.succAbove k := by
      apply (insertLayout xs i y hy).injective
      rw [layoutIndex_spec, insertLayout_apply_succAbove, hk]
    rw [hidx]
    rfl
  rw [hdom, hreal]
  tauto

/-- Proposition 2 (`prop:varadd`, `main.tex:237`), exact set-builder image form:
$[\phi :: \vec{x}']_S = \{ (d_1, \dots, d_i, e, d_{i+1}, \dots, d_n) \mid
(d_1, \dots, d_n) \in [\phi :: \vec{x}]_S \text{ and } e \in \tau_y^S \}$. -/
theorem satSet_insertLayout_eq_image {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (i : Fin (n + 1)) (y : V) (hy : y ∉ Set.range xs) :
    satSet T varType D φ (insertLayout xs i y hy) (hfree.insertLayout i y hy) =
      { d' : Fin (n + 1) → D |
        ∃ d ∈ satSet T varType D φ xs hfree,
        ∃ e ∈ T.typeInterp D (varType y),
          d' = Fin.insertNth i e d } := by
  rw [satSet_insertLayout T varType D φ xs hfree i y hy]
  ext d'
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, he⟩
    exact ⟨Fin.removeNth i d', hd, d' i, he, (Fin.insertNth_self_removeNth i d').symm⟩
  · rintro ⟨d, hd, e, he, rfl⟩
    simpa [Fin.removeNth_insertNth, Fin.insertNth_apply_same] using And.intro hd he

end PropVarAdd

/-! ### Proposition 3: Swapping and permuting layout variables (`prop:varswap`) -/

section PropVarSwap

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]

/-- Permuting a layout by any `σ : Equiv.Perm (Fin n)` transforms the satisfying set by
precomposing tuples with `σ`. -/
theorem mem_satSet_permLayout_iff {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (σ : Equiv.Perm (Fin n)) (d' : Fin n → D) :
    d' ∈ satSet T varType D φ (permLayout xs σ) (hfree.permLayout σ) ↔
      d' ∘ σ.symm ∈ satSet T varType D φ xs hfree := by
  simp only [mem_satSet_iff, mem_tupleDomain_iff, permLayout_apply, Function.comp_apply]
  have hdom : (∀ k : Fin n, d' k ∈ T.typeInterp D (varType (xs (σ k)))) ↔
      (∀ k : Fin n, d' (σ.symm k) ∈ T.typeInterp D (varType (xs k))) :=
    ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ by simpa using h (σ k)⟩
  have hreal : (restrictToLayout φ (permLayout xs σ) (hfree.permLayout σ)).Realize d' ↔
      (restrictToLayout φ xs hfree).Realize (d' ∘ σ.symm) := by
    refine realize_restrictToLayout_relabel φ _ _ fun v hv ↦ ?_
    set k := layoutIndex xs v (hfree v hv)
    have hk : xs k = v := layoutIndex_spec xs (hfree v hv)
    have hidx : layoutIndex (permLayout xs σ) v (hfree.permLayout σ v hv) = σ.symm k := by
      apply (permLayout xs σ).injective
      simp [hk]
    rw [hidx]
    rfl
  rw [hdom, hreal]

/-- Set-image characterization for arbitrary layout permutations. -/
theorem satSet_permLayout {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (σ : Equiv.Perm (Fin n)) :
    satSet T varType D φ (permLayout xs σ) (hfree.permLayout σ) =
      (fun d : Fin n → D ↦ d ∘ σ) '' satSet T varType D φ xs hfree := by
  ext d'
  rw [mem_satSet_permLayout_iff T varType D φ xs hfree σ d', Set.mem_image]
  constructor
  · intro hd'
    refine ⟨d' ∘ σ.symm, hd', ?_⟩
    ext k
    simp
  · rintro ⟨d, hd, rfl⟩
    have hcomp : (d ∘ σ) ∘ σ.symm = d := by
      ext k
      simp
    rwa [hcomp]

/-- Proposition 3 (`prop:varswap`, `main.tex:241-247`), membership form:
swapping $x_i$ and $x_j$ in $\vec{x}$ swaps positions $i$ and $j$ in satisfying tuples. -/
theorem mem_satSet_swapLayout_iff {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (i j : Fin n) (d' : Fin n → D) :
    d' ∈ satSet T varType D φ (swapLayout xs i j) (hfree.swapLayout i j) ↔
      d' ∘ Equiv.swap i j ∈ satSet T varType D φ xs hfree := by
  have heq : satSet T varType D φ (swapLayout xs i j) (hfree.swapLayout i j) =
      satSet T varType D φ (permLayout xs (Equiv.swap i j))
        (hfree.permLayout (Equiv.swap i j)) := by
    simp only [swapLayout_eq_permLayout]
  rw [heq]
  simpa using mem_satSet_permLayout_iff T varType D φ xs hfree (Equiv.swap i j) d'

/-- Proposition 3 (`prop:varswap`, `main.tex:241-247`), exact set-image form:
$[\phi :: \vec{x}']_S = \{ (\dots, d_j, \dots, d_i, \dots) \mid
(\dots, d_i, \dots, d_j, \dots) \in [\phi :: \vec{x}]_S \}$. -/
theorem satSet_swapLayout {n : ℕ} (φ : L.Formula V) (xs : Fin n ↪ V)
    (hfree : LayoutCovers φ xs) (i j : Fin n) :
    satSet T varType D φ (swapLayout xs i j) (hfree.swapLayout i j) =
      (fun d : Fin n → D ↦ d ∘ Equiv.swap i j) '' satSet T varType D φ xs hfree := by
  have heq : satSet T varType D φ (swapLayout xs i j) (hfree.swapLayout i j) =
      satSet T varType D φ (permLayout xs (Equiv.swap i j))
        (hfree.permLayout (Equiv.swap i j)) := by
    simp only [swapLayout_eq_permLayout]
  rw [heq]
  exact satSet_permLayout T varType D φ xs hfree (Equiv.swap i j)

/-- General layout alignment along any embedding `e : Fin n₁ ↪ Fin n₂` such that `xs₁ = e.trans xs₂`
reconciles layouts while preserving membership of the projected tuple. -/
theorem mem_satSet_align_iff {n₁ n₂ : ℕ} (φ : L.Formula V)
    (xs₁ : Fin n₁ ↪ V) (xs₂ : Fin n₂ ↪ V) (e : Fin n₁ ↪ Fin n₂)
    (he : ∀ k : Fin n₁, xs₂ (e k) = xs₁ k)
    (h₁ : LayoutCovers φ xs₁) (h₂ : LayoutCovers φ xs₂) (d₂ : Fin n₂ → D) :
    d₂ ∈ satSet T varType D φ xs₂ h₂ ↔
      d₂ ∈ tupleDomain T varType D xs₂ ∧ d₂ ∘ e ∈ satSet T varType D φ xs₁ h₁ := by
  simp only [mem_satSet_iff, mem_tupleDomain_iff, Function.comp_apply]
  have hreal : (restrictToLayout φ xs₂ h₂).Realize d₂ ↔
      (restrictToLayout φ xs₁ h₁).Realize (d₂ ∘ e) := by
    refine realize_restrictToLayout_relabel φ h₂ h₁ fun v hv ↦ ?_
    set k := layoutIndex xs₁ v (h₁ v hv)
    have hk : xs₁ k = v := layoutIndex_spec xs₁ (h₁ v hv)
    have hidx : layoutIndex xs₂ v (h₂ v hv) = e k := by
      apply xs₂.injective
      rw [layoutIndex_spec, he k, hk]
    rw [hidx]
    rfl
  constructor
  · rintro ⟨hd₂, hφ⟩
    refine ⟨hd₂, ⟨fun k ↦ ?_, hreal.mp hφ⟩⟩
    rw [← he k]
    exact hd₂ (e k)
  · rintro ⟨hd₂, ⟨_, hφ⟩⟩
    exact ⟨hd₂, hreal.mpr hφ⟩

end PropVarSwap

/-! ### Proposition 4: Universal and existential quantification (`prop:quant`) -/

section PropQuant

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable (T : TypeSignature L ι) (varType : V → ι) (D : Type w) [L.Structure D]

/-- Proposition 4, bullet 1 (`prop:quant`, `main.tex:257`):
for $\phi = \forall x_i : \psi$ with $\psi :: \vec{x}$,
$[\phi :: \vec{x}_{-i}]_S = \{ \vec{d} \in \prod_{k \ne i} \tau_{x_k}^S \mid
\forall e \in \tau_{x_i}^S,\; \mathrm{insert}_i(e, \vec{d}) \in [\psi :: \vec{x}]_S \}$. -/
theorem satSet_typedAll {n : ℕ} (ψ : L.Formula V) (xs : Fin (n + 1) ↪ V)
    (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) :
    satSet T varType D (typedAll T varType (xs i) ψ) (removeLayout xs i)
      (hfree.typedAll T varType i) =
      { d ∈ tupleDomain T varType D (removeLayout xs i) |
        ∀ e ∈ T.typeInterp D (varType (xs i)),
          Fin.insertNth i e d ∈ satSet T varType D ψ xs hfree } := by
  ext d
  simp only [mem_satSet_iff, Set.mem_ofPred_eq]
  rw [realize_restrictToLayout_typedAll T varType ψ xs hfree i d]
  refine and_congr_right fun hd ↦ ?_
  refine forall_congr' fun e ↦ imp_congr_right fun he ↦ ?_
  have hins : Fin.insertNth i e d ∈ tupleDomain T varType D xs := by
    rw [mem_tupleDomain_iff]
    intro k
    by_cases hk : k = i
    · subst hk
      simpa using he
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simpa using (mem_tupleDomain_iff.mp hd) j
  exact (and_iff_right hins).symm

/-- Proposition 4, bullet 2 (`prop:quant`, `main.tex:258`):
for $\phi = \exists x_i : \psi$ with $\psi :: \vec{x}$,
$[\phi :: \vec{x}_{-i}]_S = \{ \vec{d} \in \prod_{k \ne i} \tau_{x_k}^S \mid
\exists e \in \tau_{x_i}^S,\; \mathrm{insert}_i(e, \vec{d}) \in [\psi :: \vec{x}]_S \}$. -/
theorem satSet_typedEx {n : ℕ} (ψ : L.Formula V) (xs : Fin (n + 1) ↪ V)
    (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) :
    satSet T varType D (typedEx T varType (xs i) ψ) (removeLayout xs i)
      (hfree.typedEx T varType i) =
      { d ∈ tupleDomain T varType D (removeLayout xs i) |
        ∃ e ∈ T.typeInterp D (varType (xs i)),
          Fin.insertNth i e d ∈ satSet T varType D ψ xs hfree } := by
  ext d
  simp only [mem_satSet_iff, Set.mem_ofPred_eq]
  rw [realize_restrictToLayout_typedEx T varType ψ xs hfree i d]
  refine and_congr_right fun hd ↦ ?_
  refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
  have hins : Fin.insertNth i e d ∈ tupleDomain T varType D xs := by
    rw [mem_tupleDomain_iff]
    intro k
    by_cases hk : k = i
    · subst hk
      simpa using he
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simpa using (mem_tupleDomain_iff.mp hd) j
  exact (and_iff_right hins).symm

/-- Projection form of Proposition 4, bullet 2: for existential quantification, the outer
`tupleDomain` constraint is implied by membership of `Fin.insertNth i e d` in `satSet`. -/
theorem satSet_typedEx_eq_proj {n : ℕ} (ψ : L.Formula V) (xs : Fin (n + 1) ↪ V)
    (hfree : LayoutCovers ψ xs) (i : Fin (n + 1)) :
    satSet T varType D (typedEx T varType (xs i) ψ) (removeLayout xs i)
      (hfree.typedEx T varType i) =
      { d : Fin n → D |
        ∃ e ∈ T.typeInterp D (varType (xs i)),
          Fin.insertNth i e d ∈ satSet T varType D ψ xs hfree } := by
  rw [satSet_typedEx T varType D ψ xs hfree i]
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact And.right
  · rintro ⟨e, he, hins⟩
    refine ⟨?_, ⟨e, he, hins⟩⟩
    rw [mem_tupleDomain_iff]
    intro j
    have := (mem_tupleDomain_iff.mp hins.1) (i.succAbove j)
    simpa using this

end PropQuant

end Papers.arxiv_2408_07980

end
