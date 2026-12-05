module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.PatternLagrangian
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2403_16319.Basic
public import Papers.arxiv_2403_16319.MatrixRankAndBasis.BasisProbability

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Lagrangians and Optimal Low-Order Code Densities

This module formalizes Section 2.4 ("Lagrangians") and the optimal density bounds for
`(1, 1, n)`, `(2, 2, n)`, `(2, 3, m)`, `γ_2 = 1 / 3`, and `(3, 3, n)` erasure list-decodable
codes from Sections 1.1–1.2 and Section 3 of Noga Alon, *Erasure codes and Turán hypercube
problems* (`arXiv:2403.16319`), under standard Lean axioms:

1. **Hypergraph Lagrangians and basis hypergraphs (§2.4)**: `hypergraphLagrangianPoly`,
   `stdSimplexOn`, `hypergraphLagrangian`, the bridge
   `factorial_mul_hypergraphLagrangianPoly_eq_lagrangianPoly` to
   `TauCeti.UniformPattern.lagrangianPoly`, the linear-independence basis hypergraph
   `basisHypergraph`, exact identity
   `factorial_mul_hypergraphLagrangianPoly_basisHypergraph_eq_indepBasisProb`, evaluations
   `hypergraphLagrangian_basisHypergraph`, `hypergraphLagrangian_basisHypergraph_one`, and
   `hypergraphLagrangian_basisHypergraph_two`, and asymptotic convergence to `basisProbLim / t!`.
2. **Optimal `(1, 1, n)` and `(2, 2, n)` codes (§3)**: `evenWeightCode`, `card_evenWeightCode`,
   `isErasureListDecodable_evenWeightCode_one`, `isErasureListDecodable_evenWeightCode_two`,
   `card_le_of_isErasureListDecodable_one`, and `card_le_of_isErasureListDecodable_two`.
3. **Bounds on `(2, 3, m)`-codes and unconditional proof of `γ_2 = 1 / 3` (§1.1–1.2)**:
   `exists_isErasureListDecodable_two_three_card_ge`, `subcubeHittingNumber_two_le`,
   the algebraic double-counting upper bound `mul_card_le_of_isErasureListDecodable_two_three`,
   exact equality `card_le_ceil_of_isErasureListDecodable_two_three_le_five` for `m ≤ 5`, and
   `gamma_two`.
4. **Asymptotic `1 / 3`-optimality of `(3, 3, n)`-codes (§3)**:
   `exists_isErasureListDecodable_three_three_card_ge`,
   `card_le_of_isErasureListDecodable_three_three`, and
   `tendsto_isErasureListDecodable_three_three_upper`.

## Main declarations

* `Papers.«arxiv-2403.16319».hypergraphLagrangianPoly`
* `Papers.«arxiv-2403.16319».stdSimplexOn`
* `Papers.«arxiv-2403.16319».hypergraphLagrangian`
* `Papers.«arxiv-2403.16319».factorial_mul_hypergraphLagrangianPoly_eq_lagrangianPoly`
* `Papers.«arxiv-2403.16319».basisHypergraph`
* `Papers.«arxiv-2403.16319».hypergraphLagrangian_basisHypergraph`
* `factorial_mul_hypergraphLagrangianPoly_basisHypergraph_eq_indepBasisProb`
  (in `Papers.«arxiv-2403.16319»`)
* `Papers.«arxiv-2403.16319».hypergraphLagrangian_basisHypergraph_one`
* `Papers.«arxiv-2403.16319».hypergraphLagrangian_basisHypergraph_two`
* `Papers.«arxiv-2403.16319».tendsto_factorial_mul_hypergraphLagrangian_basisHypergraph`
* `Papers.«arxiv-2403.16319».hypergraphLagrangian_basisHypergraph_sub_isLittleO`
* `Papers.«arxiv-2403.16319».evenWeightCode`
* `Papers.«arxiv-2403.16319».card_evenWeightCode`
* `Papers.«arxiv-2403.16319».isErasureListDecodable_evenWeightCode_one`
* `Papers.«arxiv-2403.16319».isErasureListDecodable_evenWeightCode_two`
* `Papers.«arxiv-2403.16319».card_le_of_isErasureListDecodable_one`
* `Papers.«arxiv-2403.16319».card_le_of_isErasureListDecodable_two`
* `Papers.«arxiv-2403.16319».exists_isErasureListDecodable_two_three_card_ge`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_two_le`
* `Papers.«arxiv-2403.16319».mul_card_le_of_isErasureListDecodable_two_three`
* `Papers.«arxiv-2403.16319».card_le_ceil_of_isErasureListDecodable_two_three_le_five`
* `Papers.«arxiv-2403.16319».gamma_two`
* `Papers.«arxiv-2403.16319».exists_isErasureListDecodable_three_three_card_ge`
* `Papers.«arxiv-2403.16319».card_le_of_isErasureListDecodable_three_three`
* `Papers.«arxiv-2403.16319».tendsto_isErasureListDecodable_three_three_upper`

## Source correspondence

* `main.tex` (Section 2.4, lines 766–798):
  `hypergraphLagrangianPoly`, `stdSimplexOn`, `hypergraphLagrangian`, `basisHypergraph`,
  `hypergraphLagrangian_basisHypergraph`, `hypergraphLagrangian_basisHypergraph_one`,
  `hypergraphLagrangian_basisHypergraph_two`,
  `tendsto_factorial_mul_hypergraphLagrangian_basisHypergraph`,
  `hypergraphLagrangian_basisHypergraph_sub_isLittleO`.
* `main.tex` (Sections 1.1–1.2, lines 92–111):
  `exists_isErasureListDecodable_two_three_card_ge`, `subcubeHittingNumber_two_le`,
  `mul_card_le_of_isErasureListDecodable_two_three`,
  `card_le_ceil_of_isErasureListDecodable_two_three_le_five`, `gamma_two`.
* `main.tex` (Section 3, lines 847–868):
  `evenWeightCode`, `card_evenWeightCode`, `isErasureListDecodable_evenWeightCode_one`,
  `isErasureListDecodable_evenWeightCode_two`, `card_le_of_isErasureListDecodable_one`,
  `card_le_of_isErasureListDecodable_two`, `exists_isErasureListDecodable_three_three_card_ge`,
  `card_le_of_isErasureListDecodable_three_three`,
  `tendsto_isErasureListDecodable_three_three_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset Filter Asymptotics

/-! ### 1. Hypergraph Lagrangians and basis hypergraphs -/

section HypergraphLagrangians

/-- The Lagrangian polynomial of a `t`-uniform hypergraph `H` on vertex type `V`, defined by
`P_H(x) = ∑ e ∈ H.edges, ∏ j ∈ e, x j`. -/
noncomputable def hypergraphLagrangianPoly {t : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph t V) (x : V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, ∏ j ∈ e, x j

/-- Definitional unfolding of `hypergraphLagrangianPoly`. -/
lemma hypergraphLagrangianPoly_def {t : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph t V) (x : V → ℝ) :
    hypergraphLagrangianPoly H x = ∑ e ∈ H.edges, ∏ j ∈ e, x j := rfl

/-- The hypergraph Lagrangian polynomial `hypergraphLagrangianPoly H` is continuous. -/
theorem continuous_hypergraphLagrangianPoly {t : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph t V) :
    Continuous (hypergraphLagrangianPoly H) := by
  unfold hypergraphLagrangianPoly
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd _ fun j _ ↦ continuous_apply j

/-- The standard probability simplex on a finite vertex type `V`. -/
def stdSimplexOn (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

/-- Definitional unfolding of `stdSimplexOn`. -/
lemma stdSimplexOn_def (V : Type*) [Fintype V] :
    stdSimplexOn V = {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1} := rfl

/-- Membership characterization for `stdSimplexOn`. -/
@[simp, grind =]
theorem mem_stdSimplexOn_iff {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ stdSimplexOn V ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 := Iff.rfl

/-- The standard probability simplex `stdSimplexOn V` is compact in `V → ℝ`. -/
theorem isCompact_stdSimplexOn (V : Type*) [Fintype V] : IsCompact (stdSimplexOn V) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : (Fin (Fintype.card V) → ℝ) ≃ₜ (V → ℝ) :=
    { toFun := fun y v ↦ y (φ v)
      invFun := fun x i ↦ x (φ.symm i)
      left_inv := fun _ ↦ funext fun i ↦ by simp
      right_inv := fun _ ↦ funext fun v ↦ by simp
      continuous_toFun := continuous_pi fun v ↦ continuous_apply (φ v)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (φ.symm i) }
  have himage : e '' TauCeti.UniformPattern.stdSimplexSet (Fintype.card V) = stdSimplexOn V := by
    ext x
    simp only [Set.mem_image, TauCeti.UniformPattern.mem_stdSimplexSet_iff, mem_stdSimplexOn_iff]
    constructor
    · rintro ⟨y, ⟨hy₀, hy₁⟩, rfl⟩
      refine ⟨fun v ↦ hy₀ (φ v), ?_⟩
      change ∑ v : V, y (φ v) = 1
      rw [Fintype.sum_equiv φ _ y (fun _ ↦ rfl), hy₁]
    · rintro ⟨hx₀, hx₁⟩
      refine ⟨fun i ↦ x (φ.symm i), ⟨fun i ↦ hx₀ (φ.symm i), ?_⟩, funext fun v ↦ by simp [e]⟩
      rw [Fintype.sum_equiv φ.symm _ x (fun _ ↦ rfl), hx₁]
  rw [← himage]
  exact (TauCeti.UniformPattern.isCompact_stdSimplexSet (Fintype.card V)).image e.continuous

/-- The Lagrangian `λ(H)` of a `t`-uniform hypergraph `H` on a finite vertex type `V`:
the supremum of `hypergraphLagrangianPoly H` over the standard simplex `stdSimplexOn V`. -/
noncomputable def hypergraphLagrangian {t : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph t V) : ℝ :=
  sSup (hypergraphLagrangianPoly H '' stdSimplexOn V)

/-- Definitional unfolding of `hypergraphLagrangian`. -/
lemma hypergraphLagrangian_def {t : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph t V) :
    hypergraphLagrangian H = sSup (hypergraphLagrangianPoly H '' stdSimplexOn V) := rfl

/-- Every simplex point evaluates at most `hypergraphLagrangian H`. -/
theorem hypergraphLagrangianPoly_le_hypergraphLagrangian {t : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph t V) {x : V → ℝ} (hx : x ∈ stdSimplexOn V) :
    hypergraphLagrangianPoly H x ≤ hypergraphLagrangian H := by
  have hbdd : BddAbove (hypergraphLagrangianPoly H '' stdSimplexOn V) :=
    ((isCompact_stdSimplexOn V).image (continuous_hypergraphLagrangianPoly H)).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- On a nonempty finite vertex type, the hypergraph Lagrangian is attained on the simplex. -/
theorem exists_hypergraphLagrangianPoly_eq_hypergraphLagrangian {t : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] (H : TauCeti.UniformHypergraph t V) :
    ∃ x ∈ stdSimplexOn V, hypergraphLagrangianPoly H x = hypergraphLagrangian H := by
  classical
  let v₀ : V := Classical.arbitrary V
  let x₀ : V → ℝ := fun v ↦ if v = v₀ then 1 else 0
  have hx₀ : x₀ ∈ stdSimplexOn V := by
    refine ⟨fun v ↦ by dsimp only [x₀]; split_ifs <;> norm_num, ?_⟩
    simp [x₀]
  obtain ⟨x, hx, hisMax⟩ := (isCompact_stdSimplexOn V).exists_isMaxOn ⟨x₀, hx₀⟩
    (continuous_hypergraphLagrangianPoly H).continuousOn
  refine ⟨x, hx, ?_⟩
  rw [hypergraphLagrangian_def]
  exact (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hx, by
    rintro _ ⟨y, hy, rfl⟩
    exact hisMax hy⟩).symm

/-- Bridge between `hypergraphLagrangianPoly H` and `TauCeti.UniformPattern.lagrangianPoly` via
`ofHypergraph (H.mapEquiv (Fintype.equivFin V))`. -/
theorem factorial_mul_hypergraphLagrangianPoly_eq_lagrangianPoly {t : ℕ} {V : Type*}
    [Fintype V] (H : TauCeti.UniformHypergraph t V) (x : V → ℝ) :
    (t.factorial : ℝ) * hypergraphLagrangianPoly H x =
      (TauCeti.UniformPattern.ofHypergraph (H.mapEquiv (Fintype.equivFin V))).lagrangianPoly
        (x ∘ (Fintype.equivFin V).symm) := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let P := TauCeti.UniformPattern.ofHypergraph (H.mapEquiv φ)
  rw [TauCeti.UniformPattern.lagrangianPoly_def, hypergraphLagrangianPoly_def]
  congr 1
  refine Finset.sum_bij (fun e _ ↦ (e.map φ.toEmbedding).val) ?_ ?_ ?_ ?_
  · intro e he
    rw [TauCeti.UniformPattern.mem_edges_ofHypergraph_iff]
    exact ⟨e.map φ.toEmbedding,
      TauCeti.UniformHypergraph.map_mem_mapEquiv_edges_iff.mpr he, rfl⟩
  · intro e₁ _ e₂ _ hEq
    exact Finset.map_injective φ.toEmbedding (Finset.val_injective hEq)
  · intro Y hY
    rw [TauCeti.UniformPattern.mem_edges_ofHypergraph_iff] at hY
    obtain ⟨f, hf, rfl⟩ := hY
    have he : f.map φ.symm.toEmbedding ∈ H.edges :=
      TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff.mp hf
    refine ⟨f.map φ.symm.toEmbedding, he, ?_⟩
    congr 1
    ext i
    simp
  · intro e _
    let e' : Finset (Fin (Fintype.card V)) := e.map φ.toEmbedding
    have hprod :
        ∏ i : Fin (Fintype.card V),
            ((x ∘ φ.symm) i) ^ (e'.val.count i) / ((e'.val.count i).factorial : ℝ) =
          ∏ i : Fin (Fintype.card V), if i ∈ e' then x (φ.symm i) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ e'
      · have hle : e'.val.count i ≤ 1 := Multiset.nodup_iff_count_le_one.mp e'.nodup i
        have hpos : 0 < e'.val.count i := Multiset.count_pos.mpr hi
        have h1 : e'.val.count i = 1 := by omega
        simp [hi, h1]
      · simp [hi]
    rw [hprod, Finset.prod_ite_mem, Finset.univ_inter]
    change ∏ j ∈ e, x j = ∏ i ∈ e.map φ.toEmbedding, x (φ.symm i)
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp

/-- The `t`-uniform basis hypergraph on `𝔽₂^t \ {0}`, whose hyperedges are the `t`-element
bases of `𝔽₂^t`. -/
noncomputable def basisHypergraph (t : ℕ) :
    TauCeti.UniformHypergraph t (TauCeti.NonzeroBitVec t) :=
  linearIndepHypergraph t 0

/-- Definitional unfolding of `basisHypergraph`. -/
lemma basisHypergraph_def (t : ℕ) : basisHypergraph t = linearIndepHypergraph t 0 := rfl

/-- Membership characterization for edges of `basisHypergraph t`. -/
@[simp, grind =]
theorem mem_edges_basisHypergraph_iff {t : ℕ}
    {e : Finset (TauCeti.NonzeroBitVec t)} :
    e ∈ (basisHypergraph t).edges ↔
      e.card = t ∧ LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1) :=
  mem_edges_linearIndepHypergraph_iff

private lemma sigma_equiv_ext {α : Type*} {β : α → Type*}
    {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h₁ : a₁ = a₂) (h₂ : HEq b₁ b₂) : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst h₁
  subst h₂
  rfl

private noncomputable def basisTupleEquivEdges (t : ℕ) :
    {f : Fin t → TauCeti.NonzeroBitVec t //
        LinearIndependent (ZMod 2) (fun i ↦ (f i).1)} ≃
      (Σ e : (basisHypergraph t).edges, Fin t ≃ e.1) :=
  { toFun := fun ⟨f, hf⟩ ↦
      let hf_inj : Function.Injective f := fun i j hij ↦
        hf.injective (congrArg Subtype.val hij)
      let e : Finset (TauCeti.NonzeroBitVec t) := Finset.univ.image f
      let he_card : e.card = t := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      let φ : Fin t ≃ e :=
        { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
          invFun := fun v ↦ Classical.choose (Finset.mem_image.mp v.2)
          left_inv := fun i ↦ hf_inj
            (Classical.choose_spec
              (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
          right_inv := fun v ↦ Subtype.ext
            (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
      let he_li : LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1) := by
        have hcomp : (fun v : e ↦ v.1.1) = (fun i ↦ (f i).1) ∘ φ.symm := funext fun v ↦
          congrArg Subtype.val (Classical.choose_spec (Finset.mem_image.mp v.2)).2.symm
        rw [hcomp]
        exact hf.comp φ.symm φ.symm.injective
      ⟨⟨e, mem_edges_basisHypergraph_iff.mpr ⟨he_card, he_li⟩⟩, φ⟩
    invFun := fun ⟨⟨e, he⟩, φ⟩ ↦
      ⟨fun i ↦ (φ i).1, (mem_edges_basisHypergraph_iff.mp he).2.comp φ φ.injective⟩
    left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl
    right_inv := fun ⟨⟨e, he⟩, φ⟩ ↦ by
      dsimp only
      let f : Fin t → TauCeti.NonzeroBitVec t := fun i ↦ (φ i).1
      have he_eq : Finset.univ.image f = e := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2,
          fun hv ↦ ⟨φ.symm ⟨v, hv⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)⟩⟩
      refine sigma_equiv_ext (Subtype.ext he_eq) ?_
      have hheq : ∀ (e' : Finset (TauCeti.NonzeroBitVec t))
          (h : e' = e) (ψ : Fin t ≃ e'), (∀ i, (ψ i).1 = (φ i).1) → HEq ψ φ := by
        intro e' h ψ hψ
        subst h
        exact heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (hψ i))
      exact hheq _ he_eq _ fun _ ↦ rfl }

/-- Exact identity `(t! : ℝ) * P_{B_t}(p) = indepBasisProb p` linking the Lagrangian polynomial
of `basisHypergraph t` to the i.i.d. basis probability. -/
theorem factorial_mul_hypergraphLagrangianPoly_basisHypergraph_eq_indepBasisProb
    {t : ℕ} (p : TauCeti.NonzeroBitVec t → ℝ) :
    (t.factorial : ℝ) * hypergraphLagrangianPoly (basisHypergraph t) p = indepBasisProb p := by
  classical
  rw [indepBasisProb_eq_sum]
  let S : Finset (Fin t → TauCeti.NonzeroBitVec t) :=
    Finset.univ.filter (fun f ↦ LinearIndependent (ZMod 2) (fun i ↦ (f i).1))
  have hsum_filt :
      (∑ f : Fin t → TauCeti.NonzeroBitVec t,
          if LinearIndependent (ZMod 2) (fun i ↦ (f i).1) then ∏ i, p (f i) else 0) =
        ∑ f ∈ S, ∏ i, p (f i) := by
    rw [← Finset.sum_filter]
  have heq_sub :
      (∑ f ∈ S, ∏ i, p (f i)) =
        ∑ x : {f : Fin t → TauCeti.NonzeroBitVec t //
            LinearIndependent (ZMod 2) (fun i ↦ (f i).1)}, ∏ i, p (x.1 i) := by
    rw [← Finset.sum_coe_sort S (fun f ↦ ∏ i, p (f i))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [S])) _ _ fun x ↦ rfl
  have heq_sigma :
      (∑ x : {f : Fin t → TauCeti.NonzeroBitVec t //
          LinearIndependent (ZMod 2) (fun i ↦ (f i).1)}, ∏ i, p (x.1 i)) =
        ∑ q : (Σ e : (basisHypergraph t).edges, Fin t ≃ e.1), ∏ v ∈ q.1.1, p v := by
    refine Fintype.sum_equiv (basisTupleEquivEdges t) _ _ fun ⟨f, hf⟩ ↦ ?_
    dsimp only [basisTupleEquivEdges]
    let hf_inj : Function.Injective f := fun i j hij ↦ hf.injective (congrArg Subtype.val hij)
    let e : Finset (TauCeti.NonzeroBitVec t) := Finset.univ.image f
    let φ : Fin t ≃ e :=
      { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
        invFun := fun v ↦ Classical.choose (Finset.mem_image.mp v.2)
        left_inv := fun i ↦ hf_inj
          (Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
        right_inv := fun v ↦ Subtype.ext
          (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
    change (∏ i : Fin t, p (f i)) = ∏ v ∈ e, p v
    rw [← Finset.prod_coe_sort e p]
    exact Fintype.prod_equiv φ (fun i ↦ p (f i)) (fun v ↦ p v.1) fun _ ↦ rfl
  rw [hsum_filt, heq_sub, heq_sigma, Fintype.sum_sigma]
  have hinner :
      (∑ e : (basisHypergraph t).edges, ∑ _φ : Fin t ≃ e.1, ∏ v ∈ e.1, p v) =
        ∑ e : (basisHypergraph t).edges, (t.factorial : ℝ) * ∏ v ∈ e.1, p v := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have he_card : e.1.card = t := (mem_edges_basisHypergraph_iff.mp e.2).1
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin t)) (e.1.equivFinOfCardEq he_card)),
      Fintype.card_perm, Fintype.card_fin]
  rw [hinner, ← Finset.mul_sum,
    Finset.sum_coe_sort (basisHypergraph t).edges (fun e ↦ ∏ v ∈ e, p v),
    hypergraphLagrangianPoly_def]

/-- Exact evaluation `λ(B_t) = P(t) / t!` for all `1 ≤ t`. -/
theorem hypergraphLagrangian_basisHypergraph {t : ℕ} (ht : 1 ≤ t) :
    hypergraphLagrangian (basisHypergraph t) = basisProb t / (t.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by positivity
  have hgt : (1 : ℝ) < (2 : ℝ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hden : (2 : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  let u : TauCeti.NonzeroBitVec t → ℝ := fun _ ↦ ((2 : ℝ) ^ t - 1)⁻¹
  have hu_mem : u ∈ stdSimplexOn (TauCeti.NonzeroBitVec t) := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TauCeti.card_nonzeroBitVec,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact mul_inv_cancel₀ hden
  have hu_val :
      hypergraphLagrangianPoly (basisHypergraph t) u = basisProb t / (t.factorial : ℝ) := by
    have hmul := factorial_mul_hypergraphLagrangianPoly_basisHypergraph_eq_indepBasisProb u
    rw [indepBasisProb_uniform ht] at hmul
    exact (eq_div_iff hfac_pos.ne').mpr (by simpa [mul_comm] using hmul)
  rw [hypergraphLagrangian_def]
  refine IsGreatest.csSup_eq ⟨⟨u, hu_mem, hu_val⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hmul := factorial_mul_hypergraphLagrangianPoly_basisHypergraph_eq_indepBasisProb p
  have hle : indepBasisProb p ≤ basisProb t := indepBasisProb_le_basisProb p hp.1 hp.2
  rw [← hmul] at hle
  exact (le_div_iff₀ hfac_pos).mpr (by simpa [mul_comm] using hle)

/-- `λ(B_1) = 1`. -/
theorem hypergraphLagrangian_basisHypergraph_one :
    hypergraphLagrangian (basisHypergraph 1) = 1 := by
  rw [hypergraphLagrangian_basisHypergraph le_rfl, basisProb_one]
  norm_num

/-- `λ(B_2) = 1 / 3`. -/
theorem hypergraphLagrangian_basisHypergraph_two :
    hypergraphLagrangian (basisHypergraph 2) = 1 / 3 := by
  rw [hypergraphLagrangian_basisHypergraph (by omega), basisProb_two]
  norm_num

/-- As `t → ∞`, `t! * λ(B_t)` converges to `basisProbLim`. -/
theorem tendsto_factorial_mul_hypergraphLagrangian_basisHypergraph :
    Tendsto (fun t : ℕ ↦ (t.factorial : ℝ) * hypergraphLagrangian (basisHypergraph t))
      atTop (nhds basisProbLim) := by
  refine tendsto_basisProb_basisProbLim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [hypergraphLagrangian_basisHypergraph ht]
  have hf : (t.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hf]

/-- Asymptotic form `λ(B_t) = (c + o(1)) / t!` as `t → ∞`. -/
theorem hypergraphLagrangian_basisHypergraph_sub_isLittleO :
    (fun t : ℕ ↦ hypergraphLagrangian (basisHypergraph t) - basisProbLim / (t.factorial : ℝ))
      =o[atTop] (fun t : ℕ ↦ ((t.factorial : ℝ)⁻¹)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub :
        Tendsto (fun t : ℕ ↦ (t.factorial : ℝ) * hypergraphLagrangian (basisHypergraph t) -
            basisProbLim) atTop (nhds 0) := by
      simpa using tendsto_factorial_mul_hypergraphLagrangian_basisHypergraph.sub
        (tendsto_const_nhds (x := basisProbLim))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t _
    have hf : (t.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf]
  · filter_upwards [eventually_ge_atTop 1] with t _ h0
    have hf : ((t.factorial : ℝ)⁻¹) ≠ 0 := by positivity
    exact absurd h0 hf

end HypergraphLagrangians

/-! ### 2. Optimal `(1, 1, n)` and `(2, 2, n)` codes -/

section EvenWeightCodes

private def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

private lemma flipBit_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool ↦ flipBit x i) := by
  intro x
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipBit]
  · simp [flipBit, hj]

private lemma flipBit_ne_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) : flipBit x i ≠ x := by
  intro h
  have hi := congrFun h i
  cases hxi : x i <;> simp [flipBit, hxi] at hi

private lemma flipBit_injective {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (flipBit x) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  cases hxi : x i <;> simp [flipBit, hne, hxi] at hi

private def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

private lemma hammingWeight_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hammingWeight (flipBit x i) =
      if x i = true then hammingWeight x - 1 else hammingWeight x + 1 := by
  let A := Finset.univ.filter fun j : Fin n ↦ x j = true
  let B := Finset.univ.filter fun j : Fin n ↦ flipBit x i j = true
  have hB : B = if x i = true then A.erase i else insert i A := by
    ext j
    by_cases hj : j = i
    · subst hj
      cases hx : x j <;> simp [A, B, flipBit, hx]
    · cases hx : x i <;> simp [A, B, flipBit, hx, hj]
  change B.card = if x i = true then A.card - 1 else A.card + 1
  rw [hB]
  cases hx : x i
  · have hni : i ∉ A := by simp [A, hx]
    simp [Finset.card_insert_of_notMem hni]
  · have hiA : i ∈ A := by simp [A, hx]
    simp [Finset.card_erase_of_mem hiA]

private lemma hammingWeight_flipBit_pos {n : ℕ} {x : Fin n → Bool} {i : Fin n}
    (hx : x i = true) : 1 ≤ hammingWeight x :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

/-- The even-weight binary code of length `n`: all vectors of even Hamming weight. -/
def evenWeightCode (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card % 2 = 0

/-- Definitional unfolding of `evenWeightCode`. -/
lemma evenWeightCode_def (n : ℕ) :
    evenWeightCode n =
      Finset.univ.filter fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card % 2 = 0 := rfl

/-- Membership characterization for `evenWeightCode`. -/
@[simp, grind =]
theorem mem_evenWeightCode_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ evenWeightCode n ↔ (Finset.univ.filter (fun i ↦ x i = true)).card % 2 = 0 := by
  simp [evenWeightCode_def]

private lemma flipBit_notMem_evenWeightCode {n : ℕ} {x : Fin n → Bool} (i : Fin n) :
    flipBit x i ∈ evenWeightCode n ↔ x ∉ evenWeightCode n := by
  simp only [mem_evenWeightCode_iff]
  change hammingWeight (flipBit x i) % 2 = 0 ↔ hammingWeight x % 2 ≠ 0
  rw [hammingWeight_flipBit]
  cases hx : x i
  · simp; omega
  · have hpos := hammingWeight_flipBit_pos hx
    simp; omega

/-- For `1 ≤ n`, `evenWeightCode n` has cardinality `2 ^ (n - 1)`. -/
theorem card_evenWeightCode {n : ℕ} (hn : 1 ≤ n) :
    (evenWeightCode n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcompl : (evenWeightCode n).card = (Finset.univ \ evenWeightCode n).card := by
    refine Finset.card_bij (fun x _ ↦ flipBit x i₀) ?_ ?_ ?_
    · intro x hx
      have hx_not : flipBit x i₀ ∉ evenWeightCode n :=
        fun h ↦ ((flipBit_notMem_evenWeightCode i₀).mp h) hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩
    · intro x₁ _ x₂ _ h
      exact (flipBit_involutive i₀).injective h
    · intro y hy
      rw [Finset.mem_sdiff] at hy
      exact ⟨flipBit y i₀, (flipBit_notMem_evenWeightCode i₀).mpr hy.2,
        flipBit_involutive i₀ y⟩
  have hsum : (evenWeightCode n).card + (Finset.univ \ evenWeightCode n).card = 2 ^ n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle : (evenWeightCode n).card ≤ 2 ^ n := by
      simpa using Finset.card_le_univ (evenWeightCode n)
    omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

/-- `evenWeightCode n` is `(1, 1)`-erasure list-decodable for every `n`. -/
theorem isErasureListDecodable_evenWeightCode_one (n : ℕ) :
    IsErasureListDecodable (evenWeightCode n) 1 1 := by
  rw [isErasureListDecodable_iff]
  intro w hw I hI
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  have hsub : (evenWeightCode n).filter (fun u ↦ ∀ j, j ∉ ({i} : Finset (Fin n)) → u j = w j) ⊆
      {w} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_singleton]
    by_cases hui : u i = w i
    · ext j
      by_cases hj : j = i
      · exact hj ▸ hui
      · exact hu.2 j (by simp [hj])
    · exfalso
      have hu_flip : u = flipBit w i := by
        ext j
        by_cases hj : j = i
        · subst hj
          cases hwi : w j <;> cases hui' : u j <;> simp [flipBit, hwi, hui'] at hui ⊢
        · exact (hu.2 j (by simp [hj])).trans (by simp [flipBit, hj])
      rw [hu_flip] at hu
      exact ((flipBit_notMem_evenWeightCode i).mp hu.1) hw
  exact (Finset.card_le_card hsub).trans (by simp)

/-- `evenWeightCode n` is `(2, 2)`-erasure list-decodable for every `n`. -/
theorem isErasureListDecodable_evenWeightCode_two (n : ℕ) :
    IsErasureListDecodable (evenWeightCode n) 2 2 := by
  rw [isErasureListDecodable_iff]
  intro w hw I hI
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
  have hsub : (evenWeightCode n).filter
      (fun u ↦ ∀ k, k ∉ ({i, j} : Finset (Fin n)) → u k = w k) ⊆
      {w, flipBit (flipBit w j) i} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases huj : u j = w j
    · left
      by_cases hui : u i = w i
      · ext k
        by_cases hki : k = i
        · exact hki ▸ hui
        · by_cases hkj : k = j
          · exact hkj ▸ huj
          · exact hu.2 k (by simp [hki, hkj])
      · exfalso
        have hu_flip : u = flipBit w i := by
          ext k
          by_cases hki : k = i
          · subst hki
            cases hwi : w k <;> cases hui' : u k <;> simp [flipBit, hwi, hui'] at hui ⊢
          · by_cases hkj : k = j
            · exact (hkj ▸ huj).trans (by simp [flipBit, hki])
            · exact (hu.2 k (by simp [hki, hkj])).trans (by simp [flipBit, hki])
        rw [hu_flip] at hu
        exact ((flipBit_notMem_evenWeightCode i).mp hu.1) hw
    · right
      by_cases hui : u i = w i
      · exfalso
        have hu_flip : u = flipBit w j := by
          ext k
          by_cases hkj : k = j
          · subst hkj
            cases hwj : w k <;> cases huj' : u k <;> simp [flipBit, hwj, huj'] at huj ⊢
          · by_cases hki : k = i
            · exact (hki ▸ hui).trans (by simp [flipBit, hkj])
            · exact (hu.2 k (by simp [hki, hkj])).trans (by simp [flipBit, hkj])
        rw [hu_flip] at hu
        exact ((flipBit_notMem_evenWeightCode j).mp hu.1) hw
      · ext k
        by_cases hki : k = i
        · subst hki
          simp only [flipBit, Function.update_self]
          rw [Function.update_of_ne hij]
          cases hwi : w k <;> cases hui' : u k <;> simp_all
        · by_cases hkj : k = j
          · subst hkj
            simp only [flipBit, Function.update_of_ne hki, Function.update_self]
            cases hwj : w k <;> cases huj' : u k <;> simp_all
          · exact (hu.2 k (by simp [hki, hkj])).trans (by simp [flipBit, hki, hkj])
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Any `(1, 1, n)`-erasure list-decodable code with `1 ≤ n` has size at most `2 ^ (n - 1)`. -/
theorem card_le_of_isErasureListDecodable_one {n : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin n → Bool)} (hC : IsErasureListDecodable C 1 1) :
    C.card ≤ 2 ^ (n - 1) := by
  let M : Set ℕ :=
    {m | ∃ D : Finset (Fin n → Bool), D.card = m ∧ IsErasureListDecodable D 1 (2 ^ 1 - 1)}
  have hM_bdd : BddAbove M := ⟨2 ^ n, by
    rintro m ⟨D, rfl, _⟩
    simpa using Finset.card_le_univ D⟩
  have hC_mem : C.card ∈ M := ⟨C, rfl, by simpa using hC⟩
  have hle : C.card ≤ sSup M := le_csSup hM_bdd hC_mem
  have hadd := subcubeHittingNumber_add_max_erasureCode n 1
  rw [subcubeHittingNumber_one hn] at hadd
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  change 2 ^ (n - 1) + sSup M = 2 ^ n at hadd
  omega

/-- Any `(2, 2, n)`-erasure list-decodable code with `2 ≤ n` has size at most `2 ^ (n - 1)`. -/
theorem card_le_of_isErasureListDecodable_two {n : ℕ} (hn : 2 ≤ n)
    {C : Finset (Fin n → Bool)} (hC : IsErasureListDecodable C 2 2) :
    C.card ≤ 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  let S₀₀ : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y ↦ y i₀ = false ∧ y i₁ = false
  let π : (Fin n → Bool) → (Fin n → Bool) :=
    fun x ↦ Function.update (Function.update x i₀ false) i₁ false
  have hS00_card : S₀₀.card = 2 ^ (n - 2) := by
    let e : (Fin n → Bool) ≃ Bool × Bool × S₀₀ :=
      { toFun := fun x ↦
          (x i₀, x i₁, ⟨π x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [π, hi01], by simp [π]⟩⟩)
        invFun := fun ⟨b₀, b₁, ⟨y, _⟩⟩ ↦ Function.update (Function.update y i₀ b₀) i₁ b₁
        left_inv := fun x ↦ by
          ext j
          by_cases hj1 : j = i₁
          · subst hj1; simp
          · by_cases hj0 : j = i₀
            · subst hj0; simp [hj1]
            · simp [π, hj0, hj1]
        right_inv := fun ⟨b₀, b₁, ⟨y, hy⟩⟩ ↦ by
          have hy' := (Finset.mem_filter.mp hy).2
          refine Prod.ext (by simp [hi01]) (Prod.ext (by simp) (Subtype.ext ?_))
          ext j
          by_cases hj1 : j = i₁
          · subst hj1; simpa [π] using hy'.2.symm
          · by_cases hj0 : j = i₀
            · subst hj0; simpa [π, hj1] using hy'.1.symm
            · simp [π, hj0, hj1] }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_coe] at hcard
    have hpow : 2 ^ n = 2 * (2 * 2 ^ (n - 2)) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    omega
  have hmaps : (C : Set (Fin n → Bool)).MapsTo π S₀₀ := fun x _ ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π, hi01], by simp [π]⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ S₀₀, (C.filter (fun x ↦ π x = y)).card ≤ 2 := by
    intro y _
    by_cases hne : (C.filter (fun x ↦ π x = y)).Nonempty
    · obtain ⟨w, hw⟩ := hne
      rw [Finset.mem_filter] at hw
      have hsub : C.filter (fun x ↦ π x = y) ⊆
          C.filter (fun u ↦ ∀ j, j ∉ ({i₀, i₁} : Finset (Fin n)) → u j = w j) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, fun j hj ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hπ := congrFun (hu.2.trans hw.2.symm) j
        simpa [π, hj.1, hj.2] using hπ
      exact (Finset.card_le_card hsub).trans (hC w hw.1 {i₀, i₁} (Finset.card_pair hi01))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le 2
  calc ∑ y ∈ S₀₀, (C.filter (fun x ↦ π x = y)).card
      ≤ ∑ _y ∈ S₀₀, 2 := Finset.sum_le_sum hfib
    _ = S₀₀.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ (n - 1) := by
        rw [hS00_card]
        conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]

end EvenWeightCodes

/-! ### 3. Bounds on `(2, 3, m)`-codes and unconditional proof of `γ_2 = 1 / 3` -/

section TwoThreeCodesAndGammaTwo

private def modThreeClass (n : ℕ) (r : Fin 3) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ hammingWeight x % 3 = r.1

private lemma sum_card_modThree (n : ℕ) :
    (modThreeClass n 0).card + (modThreeClass n 1).card + (modThreeClass n 2).card = 2 ^ n := by
  have hpart : modThreeClass n 0 ∪ modThreeClass n 1 ∪ modThreeClass n 2 = Finset.univ := by
    ext x
    simp only [modThreeClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have h01 : Disjoint (modThreeClass n 0) (modThreeClass n 1) := Finset.disjoint_left.mpr
    fun x h0 h1 ↦ by rw [modThreeClass, Finset.mem_filter] at h0 h1; omega
  have h02 : Disjoint (modThreeClass n 0) (modThreeClass n 2) := Finset.disjoint_left.mpr
    fun x h0 h2 ↦ by rw [modThreeClass, Finset.mem_filter] at h0 h2; omega
  have h12 : Disjoint (modThreeClass n 1) (modThreeClass n 2) := Finset.disjoint_left.mpr
    fun x h1 h2 ↦ by rw [modThreeClass, Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint h01,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma exists_hitsAllSubcubes_two_card_le (m : ℕ) :
    ∃ S : Finset (Fin m → Bool), S.card ≤ 2 ^ m / 3 ∧ HitsAllSubcubes S 2 := by
  have hsum := sum_card_modThree m
  have hle : ∃ r : Fin 3, (modThreeClass m r).card ≤ 2 ^ m / 3 := by
    by_contra hnone
    push Not at hnone
    have h0 := hnone 0
    have h1 := hnone 1
    have h2 := hnone 2
    omega
  obtain ⟨r₀, hr₀⟩ := hle
  refine ⟨modThreeClass m r₀, hr₀, ?_⟩
  intro c hc
  have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hfree2 : hcfin.freeFinset.card = 2 := hcfin.card_freeFinset.trans hc
  obtain ⟨i, j, hij, hfree_eq⟩ := Finset.card_eq_two.mp hfree2
  have hci : c i = none := (Subcube.mem_freeFinset_iff hcfin).mp (by simp [hfree_eq])
  have hcj : c j = none := (Subcube.mem_freeFinset_iff hcfin).mp (by simp [hfree_eq])
  let x₀ : Fin m → Bool := c.lowerVertex
  let x₁ : Fin m → Bool := flipBit x₀ i
  let x₂ : Fin m → Bool := flipBit x₁ j
  have hx0_mem : x₀ ∈ c.verts := c.lowerVertex_mem_verts
  have hx1_mem : x₁ ∈ c.verts := by
    intro k b hck
    have hki : k ≠ i := fun h ↦ by rw [h, hci] at hck; cases hck
    simpa [x₁, flipBit, hki] using hx0_mem k b hck
  have hx2_mem : x₂ ∈ c.verts := by
    intro k b hck
    have hkj : k ≠ j := fun h ↦ by rw [h, hcj] at hck; cases hck
    simpa [x₂, flipBit, hkj] using hx1_mem k b hck
  have hx0i : x₀ i = false := by simp [x₀, hci]
  have hx0j : x₀ j = false := by simp [x₀, hcj]
  have hx1j : x₁ j = false := by simp [x₁, flipBit, hij.symm, hx0j]
  have hw1 : hammingWeight x₁ = hammingWeight x₀ + 1 := by
    rw [hammingWeight_flipBit x₀ i, hx0i]
    simp
  have hw2 : hammingWeight x₂ = hammingWeight x₀ + 2 := by
    rw [hammingWeight_flipBit x₁ j, hx1j, hw1]
    simp
  have hr_cases : hammingWeight x₀ % 3 = r₀.1 ∨
      hammingWeight x₁ % 3 = r₀.1 ∨ hammingWeight x₂ % 3 = r₀.1 := by
    have hrlt : r₀.1 < 3 := r₀.2
    omega
  rcases hr_cases with h | h | h
  · exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hx0_mem⟩
  · exact ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hx1_mem⟩
  · exact ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hx2_mem⟩

/-- Every `m` admits a `(2, 3, m)`-code of cardinality at least
`⌈2^(m + 1) / 3⌉ = (2^(m + 1) + 2) / 3`. -/
theorem exists_isErasureListDecodable_two_three_card_ge (m : ℕ) :
    ∃ C : Finset (Fin m → Bool),
      IsErasureListDecodable C 2 3 ∧ (2 ^ (m + 1) + 2) / 3 ≤ C.card := by
  obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_two_card_le m
  refine ⟨Finset.univ \ S, ?_, ?_⟩
  · have h := (hitsAllSubcubes_iff_compl_isErasureListDecodable S).mp hShits
    simpa using h
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega

/-- Upper bound `g(m, 2) ≤ ⌊2^m / 3⌋` for every `m`. -/
theorem subcubeHittingNumber_two_le (m : ℕ) : subcubeHittingNumber m 2 ≤ 2 ^ m / 3 := by
  obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_two_card_le m
  exact (subcubeHittingNumber_le_card_of_hitsAllSubcubes hShits).trans hScard

/-- Unconditional algebraic upper bound `(3m - 1) * |C| ≤ 2m * 2^m` for any `(2, 3, m)`-code
with `1 ≤ m`. -/
theorem mul_card_le_of_isErasureListDecodable_two_three {m : ℕ} (hm : 1 ≤ m)
    {C : Finset (Fin m → Bool)} (hC : IsErasureListDecodable C 2 3) :
    (3 * m - 1) * C.card ≤ 2 * m * 2 ^ m := by
  classical
  let degC : (Fin m → Bool) → ℕ := fun x ↦
    (Finset.univ.filter fun i : Fin m ↦ flipBit x i ∈ C).card
  have hpair_le : ∀ x ∈ C, ∀ i : Fin m, flipBit x i ∈ C →
      degC x + degC (flipBit x i) ≤ m + 1 := by
    intro x hx i hxi
    have hnot_both : ∀ j ∈ Finset.univ.erase i,
        ¬ (flipBit x j ∈ C ∧ flipBit (flipBit x i) j ∈ C) := by
      intro j hj ⟨hxj, hxij⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      let c : Subcube (Fin m) := Subcube.ofVertexFinset x {i, j}
      have hdim : c.dim = 2 := by rw [Subcube.dim_ofVertexFinset, Finset.card_pair hji.symm]
      have h3 := (isErasureListDecodable_iff_forall_subcube C).mp hC c hdim
      let S₄ : Finset (Fin m → Bool) := {x, flipBit x i, flipBit x j, flipBit (flipBit x i) j}
      have hS₄_sub : S₄ ⊆ C.filter (· ∈ c.verts) := by
        intro z hz
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter, Subcube.mem_verts_ofVertexFinset_iff]
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨hx, fun _ _ ↦ rfl⟩
        · refine ⟨hxi, fun k hk ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [flipBit, hk.1]
        · refine ⟨hxj, fun k hk ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [flipBit, hk.2]
        · refine ⟨hxij, fun k hk ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [flipBit, hk.1, hk.2]
      have hne1 : x ≠ flipBit x i := (flipBit_ne_self x i).symm
      have hne2 : x ≠ flipBit x j := (flipBit_ne_self x j).symm
      have hne3 : x ≠ flipBit (flipBit x i) j := fun h ↦ by
        have := congrFun h i
        cases hxi' : x i <;> simp [flipBit, hji.symm, hxi'] at this
      have hne4 : flipBit x i ≠ flipBit x j := fun h ↦ by
        have := congrFun h i
        cases hxi' : x i <;> simp [flipBit, hji.symm, hxi'] at this
      have hne5 : flipBit x i ≠ flipBit (flipBit x i) j := (flipBit_ne_self (flipBit x i) j).symm
      have hne6 : flipBit x j ≠ flipBit (flipBit x i) j := fun h ↦ by
        have := congrFun h i
        cases hxi' : x i <;> simp [flipBit, hji.symm, hxi'] at this
      have hS₄_card : S₄.card = 4 := by
        dsimp only [S₄]
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne4, hne5]), Finset.card_pair hne6]
      have hle4 : 4 ≤ (C.filter (· ∈ c.verts)).card := hS₄_card ▸ Finset.card_le_card hS₄_sub
      omega
    have hsum_er :
        (∑ j ∈ Finset.univ.erase i, if flipBit x j ∈ C then 1 else 0) +
          (∑ j ∈ Finset.univ.erase i, if flipBit (flipBit x i) j ∈ C then 1 else 0) ≤ m - 1 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j ∈ Finset.univ.erase i,
              ((if flipBit x j ∈ C then 1 else 0) +
                (if flipBit (flipBit x i) j ∈ C then 1 else 0))
          ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j hj ↦ by
              have hnb := hnot_both j hj
              by_cases h1 : flipBit x j ∈ C <;> by_cases h2 : flipBit (flipBit x i) j ∈ C <;>
                simp_all
        _ = m - 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_one]
    have hdegx :
        degC x = 1 + ∑ j ∈ Finset.univ.erase i, if flipBit x j ∈ C then 1 else 0 := by
      rw [show degC x = ∑ j : Fin m, if flipBit x j ∈ C then 1 else 0 by
        dsimp only [degC]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left hxi]
    have hdegxi :
        degC (flipBit x i) =
          1 + ∑ j ∈ Finset.univ.erase i, if flipBit (flipBit x i) j ∈ C then 1 else 0 := by
      rw [show degC (flipBit x i) = ∑ j : Fin m, if flipBit (flipBit x i) j ∈ C then 1 else 0 by
        dsimp only [degC]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left (by simpa [flipBit_involutive i x] using hx)]
    omega
  let E : Finset ((Fin m → Bool) × Fin m) :=
    (C ×ˢ Finset.univ).filter fun p ↦ flipBit p.1 p.2 ∈ C
  have hE_card : E.card = ∑ x ∈ C, degC x := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [degC]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hE_sum1 : ∑ p ∈ E, degC p.1 = ∑ x ∈ C, degC x ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (∑ i : Fin m, if flipBit x i ∈ C then degC x else 0)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ flipBit x i ∈ C), degC x :=
          (Finset.sum_filter _ _).symm
      _ = degC x * degC x := by rw [Finset.sum_const, smul_eq_mul]
      _ = degC x ^ 2 := (sq _).symm
  have hE_sum2 : ∑ p ∈ E, degC (flipBit p.1 p.2) = ∑ p ∈ E, degC p.1 := by
    refine Finset.sum_bij (fun p _ ↦ (flipBit p.1 p.2, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.2, Finset.mem_univ _⟩, by simpa [flipBit_involutive p.2 p.1] using hp.1.1⟩
    · intro p₁ _ p₂ _ h
      rcases Prod.ext_iff.mp h with ⟨hx, hi⟩
      rw [← hi] at hx
      exact Prod.ext ((flipBit_involutive p₁.2).injective hx) hi
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(flipBit q.1 q.2, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hq.2, Finset.mem_univ _⟩, by simpa [flipBit_involutive q.2 q.1] using hq.1.1⟩, ?_⟩
      simp [flipBit_involutive q.2 q.1]
    · intro _ _; rfl
  have hsum_sq : 2 * ∑ x ∈ C, degC x ^ 2 ≤ (m + 1) * ∑ x ∈ C, degC x := by
    calc 2 * ∑ x ∈ C, degC x ^ 2
        = ∑ p ∈ E, degC p.1 + ∑ p ∈ E, degC (flipBit p.1 p.2) := by
            rw [hE_sum2, hE_sum1]; ring
      _ = ∑ p ∈ E, (degC p.1 + degC (flipBit p.1 p.2)) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _p ∈ E, (m + 1) := Finset.sum_le_sum fun p hp ↦ by
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact hpair_le p.1 hp.1.1 p.2 hp.2
      _ = (m + 1) * ∑ x ∈ C, degC x := by rw [Finset.sum_const, hE_card, smul_eq_mul, mul_comm]
  have hsum_deg : 2 * ∑ x ∈ C, degC x ≤ (m + 1) * C.card := by
    by_cases h0 : ∑ x ∈ C, degC x = 0
    · rw [h0]; omega
    · have hcs : (∑ x ∈ C, (degC x : ℝ)) ^ 2 ≤ (C.card : ℝ) * ∑ x ∈ C, (degC x : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq (s := C) (f := fun x ↦ (degC x : ℝ))
      have hsum_sq_r : 2 * ∑ x ∈ C, (degC x : ℝ) ^ 2 ≤
          ((m : ℝ) + 1) * ∑ x ∈ C, (degC x : ℝ) := by exact_mod_cast hsum_sq
      have hpos : (0 : ℝ) < ∑ x ∈ C, (degC x : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      have hmul : 2 * (∑ x ∈ C, (degC x : ℝ)) ^ 2 ≤
          ((m : ℝ) + 1) * (C.card : ℝ) * ∑ x ∈ C, (degC x : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ C.card by positivity]
      have hreal : 2 * ∑ x ∈ C, (degC x : ℝ) ≤ ((m : ℝ) + 1) * (C.card : ℝ) := by
        nlinarith
      exact_mod_cast hreal
  let F : Finset ((Fin m → Bool) × Fin m) :=
    (C ×ˢ Finset.univ).filter fun p ↦ flipBit p.1 p.2 ∉ C
  have hEF_disj : Disjoint E F := Finset.disjoint_left.mpr fun p hpE hpF ↦
    (Finset.mem_filter.mp hpF).2 (Finset.mem_filter.mp hpE).2
  have hEF_union : E ∪ F = C ×ˢ Finset.univ := by
    ext p
    simp only [E, F, Finset.mem_union, Finset.mem_filter]
    tauto
  have hF_le : F.card ≤ (2 ^ m - C.card) * m := by
    calc F.card ≤ ((Finset.univ \ C) ×ˢ (Finset.univ : Finset (Fin m))).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (flipBit p.1 p.2, p.2)) ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.2⟩, Finset.mem_univ _⟩)
          · intro p₁ _ p₂ _ h
            dsimp only at h
            rcases Prod.ext_iff.mp h with ⟨hx, hi⟩
            rw [← hi] at hx
            exact Prod.ext ((flipBit_involutive p₁.2).injective hx) hi
      _ = (2 ^ m - C.card) * m := by
          rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ C),
            Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
  have hcross : C.card * m ≤ (∑ x ∈ C, degC x) + (2 ^ m - C.card) * m := by
    have hprod : E.card + F.card = C.card * m := by
      rw [← Finset.card_union_of_disjoint hEF_disj, hEF_union, Finset.card_product,
        Finset.card_univ, Fintype.card_fin]
    omega
  have hCle : C.card ≤ 2 ^ m := by simpa using Finset.card_le_univ C
  have hz : ((3 * m - 1 : ℕ) : ℤ) * (C.card : ℤ) ≤ 2 * (m : ℤ) * (2 ^ m : ℤ) := by
    have h1 : (C.card : ℤ) * (m : ℤ) ≤
        ∑ x ∈ C, (degC x : ℤ) + ((2 ^ m : ℤ) - (C.card : ℤ)) * (m : ℤ) := by
      have hcross' := hcross
      zify [hCle] at hcross'
      exact hcross'
    have h2 : 2 * ∑ x ∈ C, (degC x : ℤ) ≤ ((m : ℤ) + 1) * (C.card : ℤ) := by
      exact_mod_cast hsum_deg
    have h3m : ((3 * m - 1 : ℕ) : ℤ) = 3 * (m : ℤ) - 1 := by
      omega
    rw [h3m]
    nlinarith
  exact_mod_cast hz

/-- For `m ≤ 5`, every `(2, 3, m)`-code has size at most
`⌈2^(m + 1) / 3⌉ = (2^(m + 1) + 2) / 3`. -/
theorem card_le_ceil_of_isErasureListDecodable_two_three_le_five {m : ℕ} (hm : m ≤ 5)
    {C : Finset (Fin m → Bool)} (hC : IsErasureListDecodable C 2 3) :
    C.card ≤ (2 ^ (m + 1) + 2) / 3 := by
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hle : C.card ≤ 1 := by simpa using Finset.card_le_univ C
    omega
  · have h := mul_card_le_of_isErasureListDecodable_two_three (m := 1) le_rfl hC
    omega
  · have h := mul_card_le_of_isErasureListDecodable_two_three (m := 2) (by omega) hC
    omega
  · have h := mul_card_le_of_isErasureListDecodable_two_three (m := 3) (by omega) hC
    omega
  · have h := mul_card_le_of_isErasureListDecodable_two_three (m := 4) (by omega) hC
    omega
  · have h := mul_card_le_of_isErasureListDecodable_two_three (m := 5) (by omega) hC
    omega

/-- Exact asymptotic `2`-subcube hitting density: `γ_2 = 1 / 3`. -/
theorem gamma_two : gamma 2 = 1 / 3 := by
  have hupper : gamma 2 ≤ 1 / 3 := by
    refine le_of_tendsto (tendsto_subcubeHittingNumber_div_two_pow 2) ?_
    filter_upwards with m
    have hle : (subcubeHittingNumber m 2 : ℝ) ≤ (2 : ℝ) ^ m / 3 := by
      have h1 : (subcubeHittingNumber m 2 : ℝ) ≤ ((2 ^ m / 3 : ℕ) : ℝ) := by
        exact_mod_cast subcubeHittingNumber_two_le m
      have h2 : ((2 ^ m / 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m / 3 := by
        have hnat : 3 * (2 ^ m / 3) ≤ 2 ^ m := Nat.mul_div_le (2 ^ m) 3
        have hreal : (3 : ℝ) * ((2 ^ m / 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat
        linarith
      exact h1.trans h2
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr (by linarith)
  have hlower : 1 / 3 ≤ gamma 2 := by
    have hlb_tend : Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1) / (3 * (m : ℝ) - 1))
        atTop (nhds (1 / 3 : ℝ)) := by
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hquot : Tendsto (fun m : ℕ ↦ (1 - (1 : ℝ) / (m : ℝ)) / (3 - (1 : ℝ) / (m : ℝ)))
          atTop (nhds ((1 - 0) / (3 - 0))) :=
        (tendsto_const_nhds.sub hinv).div (tendsto_const_nhds.sub hinv) (by norm_num)
      rw [sub_zero, sub_zero] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hden0 : 3 * (m : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp [hm0, hden0]
    refine le_of_tendsto_of_tendsto hlb_tend (tendsto_subcubeHittingNumber_div_two_pow 2) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_card_eq_subcubeHittingNumber m 2
    have hCdec : IsErasureListDecodable (Finset.univ \ S) 2 3 := by
      simpa using (hitsAllSubcubes_iff_compl_isErasureListDecodable S).mp hShits
    have hmul := mul_card_le_of_isErasureListDecodable_two_three hm hCdec
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hScard] at hmul
    have hSle : subcubeHittingNumber m 2 ≤ 2 ^ m := subcubeHittingNumber_le_two_pow m 2
    have hmul_r : (3 * (m : ℝ) - 1) * ((2 : ℝ) ^ m - (subcubeHittingNumber m 2 : ℝ)) ≤
        2 * (m : ℝ) * (2 : ℝ) ^ m := by
      have hcast : ((3 * m - 1 : ℕ) : ℝ) * ((2 ^ m - subcubeHittingNumber m 2 : ℕ) : ℝ) ≤
          2 * (m : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hmul
      rwa [Nat.cast_sub (by omega : 1 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_sub hSle, Nat.cast_pow, Nat.cast_ofNat] at hcast
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden_pos : (0 : ℝ) < 3 * (m : ℝ) - 1 := by linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_div_iff₀ hden_pos hpow_pos]
    nlinarith
  exact le_antisymm hupper hlower

end TwoThreeCodesAndGammaTwo

/-! ### 4. Asymptotic `1 / 3`-optimality of `(3, 3, n)`-codes -/

section ThreeThreeCodes

/-- Every `n` admits a `(3, 3, n)`-code of cardinality at least `⌈2^n / 3⌉ = (2^n + 2) / 3`. -/
theorem exists_isErasureListDecodable_three_three_card_ge (n : ℕ) :
    ∃ C : Finset (Fin n → Bool),
      IsErasureListDecodable C 3 3 ∧ (2 ^ n + 2) / 3 ≤ C.card := by
  classical
  have hsum := sum_card_modThree n
  have hex : ∃ r : Fin 3, (2 ^ n + 2) / 3 ≤ (modThreeClass n r).card := by
    by_contra hnone
    push Not at hnone
    have h0 := hnone 0
    have h1 := hnone 1
    have h2 := hnone 2
    omega
  obtain ⟨r₀, hr₀⟩ := hex
  refine ⟨modThreeClass n r₀, ?_, hr₀⟩
  rw [isErasureListDecodable_iff_forall_subcube]
  intro c hc
  have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hfree3 : hcfin.freeFinset.card = 3 := hcfin.card_freeFinset.trans hc
  let φ : hcfin.freeFinset ≃ Fin 3 := hcfin.freeFinset.equivFinOfCardEq hfree3
  let x₀ : Fin n → Bool := c.lowerVertex
  have hx₀_free : ∀ t ∈ hcfin.freeFinset, x₀ t = false := fun t ht ↦ by
    have hct : c t = none := (Subcube.mem_freeFinset_iff hcfin).mp ht
    simp [x₀, hct]
  let supp : (Fin n → Bool) → Finset (Fin 3) := fun x ↦
    Finset.univ.filter fun a : Fin 3 ↦ x (φ.symm a).1 = true
  have hweight : ∀ x ∈ c.verts,
      hammingWeight x = hammingWeight x₀ + (supp x).card := by
    intro x hx
    let A := Finset.univ.filter fun t : Fin n ↦ x t = true
    let A₀ := Finset.univ.filter fun t : Fin n ↦ x₀ t = true
    have hA_outside : A \ hcfin.freeFinset = A₀ := by
      ext t
      simp only [A, A₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxt, ht_not⟩
        have hct : c t ≠ none := by simpa [Subcube.mem_freeFinset_iff hcfin] using ht_not
        cases hct_eq : c t with
        | none => exact absurd hct_eq hct
        | some b =>
          have hxb := hx t b hct_eq
          have hx0b : x₀ t = b := by simp [x₀, hct_eq]
          rw [hxb] at hxt
          rwa [hx0b]
      · intro hx0t
        have ht_not : t ∉ hcfin.freeFinset := fun ht ↦ by
          have := hx₀_free t ht
          simp [this] at hx0t
        have hct : c t ≠ none := by simpa [Subcube.mem_freeFinset_iff hcfin] using ht_not
        cases hct_eq : c t with
        | none => exact absurd hct_eq hct
        | some b =>
          have hxb := hx t b hct_eq
          have hx0b : x₀ t = b := by simp [x₀, hct_eq]
          rw [hx0b] at hx0t
          exact ⟨hxb.trans hx0t, ht_not⟩
    have hA_inside : (A ∩ hcfin.freeFinset).card = (supp x).card := by
      refine Finset.card_bij (fun t ht ↦ φ ⟨t, (Finset.mem_inter.mp ht).2⟩) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_inter, Finset.mem_filter] at ht
        simp only [supp, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
        exact ht.1.2
      · intro t₁ _ t₂ _ hEq
        exact congrArg Subtype.val (φ.injective hEq)
      · intro a ha
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(φ.symm a).1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ha⟩, (φ.symm a).2⟩, by simp⟩
    have hcard_split := Finset.card_sdiff_add_card_inter A hcfin.freeFinset
    change A.card = A₀.card + (supp x).card
    rw [← hA_outside, ← hA_inside, hcard_split]
  let w₀ : Fin 3 := ⟨hammingWeight x₀ % 3, Nat.mod_lt _ (by omega)⟩
  let T : Finset (Finset (Fin 3)) :=
    (Finset.univ : Finset (Finset (Fin 3))).filter fun S ↦ (w₀.1 + S.card) % 3 = r₀.1
  have hT_card : T.card ≤ 3 := by
    have hfin3 : ∀ w r : Fin 3,
        ((Finset.univ : Finset (Finset (Fin 3))).filter
          fun S ↦ (w.1 + S.card) % 3 = r.1).card ≤ 3 := by
      decide
    exact hfin3 w₀ r₀
  calc ((modThreeClass n r₀).filter (· ∈ c.verts)).card
      ≤ T.card := by
        refine Finset.card_le_card_of_injOn supp ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hxR := (Finset.mem_filter.mp hx.1).2
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hw := hweight x hx.2
          change (w₀.1 + (supp x).card) % 3 = r₀.1
          have hwmod : (hammingWeight x₀ % 3 + (supp x).card) % 3 =
              (hammingWeight x₀ + (supp x).card) % 3 := by omega
          exact hwmod.trans (hw ▸ hxR)
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          ext t
          by_cases ht : t ∈ hcfin.freeFinset
          · have hmem : φ ⟨t, ht⟩ ∈ supp x ↔ φ ⟨t, ht⟩ ∈ supp y := by rw [hxy]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply,
              true_and] at hmem
            cases hxt : x t <;> cases hyt : y t <;> simp_all
          · have hct : c t ≠ none := by simpa [Subcube.mem_freeFinset_iff hcfin] using ht
            cases hct_eq : c t with
            | none => exact absurd hct_eq hct
            | some b => exact (hx.2 t b hct_eq).trans (hy.2 t b hct_eq).symm
    _ ≤ 3 := hT_card

private lemma eq_last_or_castSucc {m : ℕ} (k : Fin (m + 1)) :
    k = Fin.last m ∨ ∃ i : Fin m, k = i.castSucc := by
  by_cases hk : k = Fin.last m
  · exact Or.inl hk
  · refine Or.inr ⟨⟨k.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hk (Fin.ext h))⟩,
      Fin.ext rfl⟩

private def snocBit {m : ℕ} (v : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) v b

private lemma snocBit_last {m : ℕ} (v : Fin m → Bool) (b : Bool) :
    snocBit v b (Fin.last m) = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b v

private lemma snocBit_castSucc {m : ℕ} (v : Fin m → Bool) (b : Bool) (i : Fin m) :
    snocBit v b i.castSucc = v i :=
  Fin.snoc_castSucc (α := fun _ ↦ Bool) b v i

private lemma init_snocBit {m : ℕ} (v : Fin m → Bool) (b : Bool) :
    Fin.init (snocBit v b) = v := by
  ext i
  simp [Fin.init, snocBit_castSucc]

private lemma card_filter_snoc_eq {m : ℕ} (C : Finset (Fin (m + 1) → Bool)) (b : Bool) :
    (Finset.univ.filter fun v : Fin m → Bool ↦ snocBit v b ∈ C).card =
      (C.filter fun x ↦ x (Fin.last m) = b).card := by
  refine Finset.card_bij (fun v _ ↦ snocBit v b) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Finset.mem_filter.mpr ⟨hv.2, snocBit_last v b⟩
  · intro v₁ _ v₂ _ h
    ext i
    simpa [snocBit_castSucc] using congrFun h i.castSucc
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hsnoc : snocBit (Fin.init x) b = x := by
      ext j
      rcases eq_last_or_castSucc j with rfl | ⟨i, rfl⟩
      · rw [snocBit_last, hx.2]
      · simp [Fin.init, snocBit_castSucc]
    exact ⟨Fin.init x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnoc.symm ▸ hx.1⟩, hsnoc⟩

/-- Unconditional upper bound `|C| ≤ (1 / 3 + 1 / n) * 2^n` for every `(3, 3, n)`-code with
`3 ≤ n`. -/
theorem card_le_of_isErasureListDecodable_three_three {n : ℕ} (hn : 3 ≤ n)
    {C : Finset (Fin n → Bool)} (hC : IsErasureListDecodable C 3 3) :
    (C.card : ℝ) ≤ ((1 / 3 : ℝ) + 1 / (n : ℝ)) * (2 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  let P : Finset (Fin m → Bool) := C.image Fin.init
  let C₀ : Finset (Fin m → Bool) := Finset.univ.filter fun v ↦ snocBit v false ∈ C
  let C₁ : Finset (Fin m → Bool) := Finset.univ.filter fun v ↦ snocBit v true ∈ C
  let D : Finset (Fin m → Bool) := C₀ ∩ C₁
  have hC_split : C.card = C₀.card + C₁.card := by
    let Q₀ := C.filter fun x ↦ x (Fin.last m) = false
    let Q₁ := C.filter fun x ↦ x (Fin.last m) = true
    have hdisj : Disjoint Q₀ Q₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
      rw [Finset.mem_filter] at hx₀ hx₁
      exact Bool.false_ne_true (hx₀.2.symm.trans hx₁.2)
    have hunion : Q₀ ∪ Q₁ = C := by
      ext x
      simp only [Q₀, Q₁, Finset.mem_union, Finset.mem_filter]
      cases x (Fin.last m) <;> simp
    rw [card_filter_snoc_eq C false, card_filter_snoc_eq C true,
      ← Finset.card_union_of_disjoint hdisj, hunion]
  have hP_eq : P = C₀ ∪ C₁ := by
    ext v
    simp only [P, C₀, C₁, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hsnoc : snocBit (Fin.init x) (x (Fin.last m)) = x := by
        ext j
        rcases eq_last_or_castSucc j with rfl | ⟨i, rfl⟩
        · exact snocBit_last _ _
        · simp [Fin.init, snocBit_castSucc]
      cases hxl : x (Fin.last m)
      · left; rwa [← hxl, hsnoc]
      · right; rwa [← hxl, hsnoc]
    · rintro (h0 | h1)
      · exact ⟨snocBit v false, h0, init_snocBit v false⟩
      · exact ⟨snocBit v true, h1, init_snocBit v true⟩
  have hCD : P.card + D.card = C.card := by
    change P.card + (C₀ ∩ C₁).card = C.card
    rw [hP_eq, Finset.card_union_add_card_inter, hC_split]
  have hP_dec : IsErasureListDecodable P 2 3 := by
    rw [isErasureListDecodable_iff]
    intro v hv I hI
    have hv' : v ∈ C₀ ∪ C₁ := hP_eq ▸ hv
    let b₀ : Bool := if snocBit v false ∈ C then false else true
    have hw₀ : snocBit v b₀ ∈ C := by
      rcases Finset.mem_union.mp hv' with h0 | h1
      · have h0' : snocBit v false ∈ C := (Finset.mem_filter.mp h0).2
        simp [b₀, h0']
      · have h1' : snocBit v true ∈ C := (Finset.mem_filter.mp h1).2
        dsimp only [b₀]
        split_ifs with hf
        · exact hf
        · exact h1'
    let I' : Finset (Fin (m + 1)) := insert (Fin.last m) (I.map Fin.castSuccEmb)
    have hlast_not : Fin.last m ∉ I.map Fin.castSuccEmb := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      exact Fin.castSucc_ne_last i hi
    have hI' : I'.card = 3 := by
      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, hI]
    let lift : (Fin m → Bool) → (Fin (m + 1) → Bool) := fun u ↦
      snocBit u (if snocBit u false ∈ C then false else true)
    have hle_filt : (P.filter (fun u ↦ ∀ j, j ∉ I → u j = v j)).card ≤
        (C.filter (fun w ↦ ∀ k, k ∉ I' → w k = snocBit v b₀ k)).card := by
      refine Finset.card_le_card_of_injOn lift ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        have hu' : u ∈ C₀ ∪ C₁ := hP_eq ▸ hu.1
        have hlift_mem : lift u ∈ C := by
          rcases Finset.mem_union.mp hu' with h0 | h1
          · have h0' : snocBit u false ∈ C := (Finset.mem_filter.mp h0).2
            simp [lift, h0']
          · have h1' : snocBit u true ∈ C := (Finset.mem_filter.mp h1).2
            dsimp only [lift]
            split_ifs with hf
            · exact hf
            · exact h1'
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hlift_mem, fun k hk ↦ ?_⟩)
        rcases eq_last_or_castSucc k with rfl | ⟨i, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hk
        · have hiI : i ∉ I :=
            fun hiI ↦ hk (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiI, rfl⟩))
          dsimp only [lift]
          rw [snocBit_castSucc, snocBit_castSucc]
          exact hu.2 i hiI
      · intro u₁ _ u₂ _ h
        ext i
        simpa [lift, snocBit_castSucc] using congrFun h i.castSucc
    exact hle_filt.trans (hC (snocBit v b₀) hw₀ I' hI')
  have hP_bound : (3 * m - 1) * P.card ≤ 2 * m * 2 ^ m :=
    mul_card_le_of_isErasureListDecodable_two_three (by omega : 1 ≤ m) hP_dec
  let B : (Fin m → Bool) → Finset (Fin m → Bool) := fun v ↦
    insert v (Finset.univ.image (flipBit v))
  have hB_card : ∀ v : Fin m → Bool, (B v).card = m + 1 := fun v ↦ by
    have hnot : v ∉ Finset.univ.image (flipBit v) := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact flipBit_ne_self v i hi
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (flipBit_injective v), Finset.card_univ, Fintype.card_fin]
  have hB_disj : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → Disjoint (B v) (B w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro u huv huw
    let diff : (Fin m → Bool) → (Fin m → Bool) → Finset (Fin m) := fun a b ↦
      Finset.univ.filter fun i ↦ a i ≠ b i
    have hdiff_ball : ∀ a b : Fin m → Bool, b ∈ B a → (diff a b).card ≤ 1 := by
      intro a b hb
      simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hb
      rcases hb with rfl | ⟨i, rfl⟩
      · have hemp : diff b b = ∅ := by ext j; simp [diff]
        simp [hemp]
      · have hsub : diff a (flipBit a i) ⊆ {i} := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_singleton]
          by_contra hji
          exact hj.2 (by simp [flipBit, hji])
        exact (Finset.card_le_card hsub).trans (by simp)
    have hdiff_sub : diff v w ⊆ diff v u ∪ diff w u := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hvu : v i = u i
      · right; exact ⟨Finset.mem_univ _, fun hwu ↦ hi.2 (hvu.trans hwu.symm)⟩
      · left; exact ⟨Finset.mem_univ _, hvu⟩
    have hdiff_le2 : (diff v w).card ≤ 2 := by
      calc (diff v w).card ≤ (diff v u ∪ diff w u).card := Finset.card_le_card hdiff_sub
        _ ≤ (diff v u).card + (diff w u).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hdiff_ball v u huv) (hdiff_ball w u huw)
        _ = 2 := rfl
    have hI_ex : ∃ I : Finset (Fin m), diff v w ⊆ I ∧ I.card = 2 := by
      have hcard_c : 2 - (diff v w).card ≤ (Finset.univ \ diff v w).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hcard_c
      refine ⟨diff v w ∪ J, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint (diff v w) J :=
        Finset.disjoint_left.mpr fun i hi hJ ↦ (Finset.mem_sdiff.mp (hJsub hJ)).2 hi
      rw [Finset.card_union_of_disjoint hdisj, hJcard]
      omega
    obtain ⟨I, hsubI, hI⟩ := hI_ex
    let I' : Finset (Fin (m + 1)) := insert (Fin.last m) (I.map Fin.castSuccEmb)
    have hlast_not : Fin.last m ∉ I.map Fin.castSuccEmb := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      exact Fin.castSucc_ne_last i hi
    have hI' : I'.card = 3 := by
      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, hI]
    have hv0 : snocBit v false ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    have hv1 : snocBit v true ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    have hw0 : snocBit w false ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
    have hw1 : snocBit w true ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
    have hC_three := hC (snocBit v false) hv0 I' hI'
    let S₄ : Finset (Fin (m + 1) → Bool) :=
      {snocBit v false, snocBit v true, snocBit w false, snocBit w true}
    have hvw_out : ∀ b : Bool, ∀ k, k ∉ I' → snocBit w b k = snocBit v false k := by
      intro b k hk
      rcases eq_last_or_castSucc k with rfl | ⟨i, rfl⟩
      · exact absurd (Finset.mem_insert_self _ _) hk
      · have hiI : i ∉ I :=
          fun hiI ↦ hk (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hiI, rfl⟩))
        have hidiff : i ∉ diff v w := fun hmem ↦ hiI (hsubI hmem)
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hidiff
        rw [snocBit_castSucc, snocBit_castSucc, hidiff]
    have hv1_out : ∀ k, k ∉ I' → snocBit v true k = snocBit v false k := by
      intro k hk
      rcases eq_last_or_castSucc k with rfl | ⟨i, rfl⟩
      · exact absurd (Finset.mem_insert_self _ _) hk
      · rw [snocBit_castSucc, snocBit_castSucc]
    have hS₄_sub : S₄ ⊆ C.filter (fun u ↦ ∀ k, k ∉ I' → u k = snocBit v false k) := by
      intro x hx
      simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hv0, fun _ _ ↦ rfl⟩
      · exact ⟨hv1, hv1_out⟩
      · exact ⟨hw0, hvw_out false⟩
      · exact ⟨hw1, hvw_out true⟩
    have hne_last : ∀ z : Fin m → Bool, snocBit z false ≠ snocBit z true := fun z h ↦ by
      have := congrFun h (Fin.last m)
      simp [snocBit_last] at this
    have hne_vw : ∀ a b : Bool, snocBit v a ≠ snocBit w b := fun a b h ↦ hvw (by
      ext i; simpa [snocBit_castSucc] using congrFun h i.castSucc)
    have hS₄_card : S₄.card = 4 := by
      dsimp only [S₄]
      rw [Finset.card_insert_of_notMem (by simp [hne_last v, hne_vw]),
        Finset.card_insert_of_notMem (by simp [hne_vw]), Finset.card_pair (hne_last w)]
    have h4 : 4 ≤ (C.filter (fun u ↦ ∀ k, k ∉ I' → u k = snocBit v false k)).card :=
      hS₄_card ▸ Finset.card_le_card hS₄_sub
    omega
  have hD_bound : (m + 1) * D.card ≤ 2 ^ m := by
    have hbi : (D.biUnion B).card = ∑ v ∈ D, (B v).card :=
      Finset.card_biUnion (fun v hv w hw hne ↦ hB_disj v hv w hw hne)
    have hsum_B : ∑ v ∈ D, (B v).card = D.card * (m + 1) := by
      rw [Finset.sum_congr rfl (fun v _ ↦ hB_card v), Finset.sum_const, smul_eq_mul]
    have hle_univ : (D.biUnion B).card ≤ 2 ^ m := by
      calc (D.biUnion B).card ≤ (Finset.univ : Finset (Fin m → Bool)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ m := by simp
    calc (m + 1) * D.card = D.card * (m + 1) := Nat.mul_comm _ _
      _ = (D.biUnion B).card := by rw [hbi, hsum_B]
      _ ≤ 2 ^ m := hle_univ
  have hP_r : (P.card : ℝ) ≤ (m : ℝ) / (3 * (m : ℝ) - 1) * (2 : ℝ) ^ (m + 1) := by
    have hcast : ((3 * m - 1 : ℕ) : ℝ) * (P.card : ℝ) ≤ 2 * (m : ℝ) * (2 : ℝ) ^ m := by
      exact_mod_cast hP_bound
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hden : (0 : ℝ) < 3 * (m : ℝ) - 1 := by linarith
    rw [pow_succ', div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have hD_r : (D.card : ℝ) ≤ 1 / (2 * ((m : ℝ) + 1)) * (2 : ℝ) ^ (m + 1) := by
    have hcast : ((m : ℝ) + 1) * (D.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hD_bound
    have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    rw [pow_succ', one_div, inv_mul_eq_div, le_div_iff₀ hden]
    linarith
  have hcoeff : (m : ℝ) / (3 * (m : ℝ) - 1) + 1 / (2 * ((m : ℝ) + 1)) ≤
      (1 / 3 : ℝ) + 1 / ((m : ℝ) + 1) := by
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h1 : (0 : ℝ) < 3 * (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have h3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by linarith
    rw [← sub_nonneg]
    have hid : ((1 / 3 : ℝ) + 1 / ((m : ℝ) + 1)) -
        ((m : ℝ) / (3 * (m : ℝ) - 1) + 1 / (2 * ((m : ℝ) + 1))) =
        (7 * (m : ℝ) - 5) / (6 * (3 * (m : ℝ) - 1) * ((m : ℝ) + 1)) := by
      field_simp [h1.ne', h2.ne', h3.ne']
      ring
    rw [hid]
    exact div_nonneg (by linarith) (by positivity)
  have hC_r : (C.card : ℝ) = (P.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hCD.symm
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
  push_cast
  calc (C.card : ℝ) = (P.card : ℝ) + (D.card : ℝ) := hC_r
    _ ≤ ((m : ℝ) / (3 * (m : ℝ) - 1) + 1 / (2 * ((m : ℝ) + 1))) * (2 : ℝ) ^ (m + 1) := by
        linarith
    _ ≤ ((1 / 3 : ℝ) + 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hcoeff hpow_pos

/-- Asymptotic `1 / 3` density upper bound for `(3, 3, n)`-erasure list-decodable codes. -/
theorem tendsto_isErasureListDecodable_three_three_upper :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ C : Finset (Fin n → Bool),
      IsErasureListDecodable C 3 3 → (C.card : ℝ) ≤ (1 / 3 + ε) * (2 : ℝ) ^ n := by
  intro ε hε
  refine ⟨max 3 (Nat.ceil (1 / ε)), fun n hn C hC ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hceil : (1 / ε : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right 3 _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hinv_le : 1 / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have hmul := (div_le_iff₀ hε).mp hceil
    linarith
  have hbound := card_le_of_isErasureListDecodable_three_three hn3 hC
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end ThreeThreeCodes

end Papers.arxiv_2403_16319
