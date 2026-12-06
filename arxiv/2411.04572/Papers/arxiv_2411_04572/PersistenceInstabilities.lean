module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import Papers.arxiv_2411_04572.CompleteDigraphHomology
public import Papers.arxiv_2411_04572.PathHomotopy
public import Papers.arxiv_2411_04572.SubdivisionPaths
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interleaving Distance, Persistent Digraph Homology, and Instabilities

This module formalizes Section 6.1 (interleaving distance on `(ℝ, ≤)` and `(ℝ≥0, ≤)` and Lemma 6.2),
Section 6.3 (Propositions 6.11–6.12 on subdivision and appendage instabilities of persistent
directed flag homology vs. allowed-path invariance), and source counterexamples for Section 6.2
(`ms.tex` L2595), Section 6.3 (`ms.tex` L2919), and Appendix B.1 (`ms.tex` L3143) of Chaplin,
Harrington, and Tillmann (`arXiv:2411.04572v1`) under standard Lean axioms.

## Formalization notes
- Section 6.2, Proposition 6.10 (`arXiv:2411.04572v1`, `ms.tex` L2595): over `ℝ`, subdividing a DAG
  adds isolated vertices on `(-∞, 0]`, raising `dim H_0` so `d_I = ∞`
  (`subdiv_dag_homologyZero_realInterleavingDist_eq_top`).
- Section 6.3, Appendage invariance note (`arXiv:2411.04572v1`, `ms.tex` L2919): on Figure
  `fig:instability_1` (`instabilityReciprocalWDgr`, `appendageWeightedDigraph`), `SP(G)_t = ⊥` and
  `SP(G')_t = ⊥` for `t < 1`, so `¬ sysWkRPC.ObjHomotopyEquiv` (`t < 1`), `realInterleavingDist = ⊤`
  over `(ℝ, ≤)` in `k = 0` and graded `H ∘ 𝒜`, and `1 / 2 ≤ nnrealInterleavingDist` (`≠ 0`) over
  `(ℝ≥0, ≤)` in `k = 0` and graded `H ∘ 𝒜`; the sharp `0`-interleaving holds for `1 ≤ t`
  (`sysWkRPC_objHomotopyEquiv_appendage_of_one_le`) and positive degrees `k + 1`
  (`realInterleavingDist_persistentAllowedHomology_appendage_succ`).
- Appendix B.1, Definition B.1 note (`arXiv:2411.04572v1`, `ms.tex` L3130–3143): for infinite
  `V(H)`, a contraction `f : V(G) → V(H)` need not induce a weak map `SP(G)_t → SP(H)_t`
  (`exists_isContraction_not_isWeakDigraphMap_shortestPathDigraph`).
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory PaperLib.CategoryTheory PaperLib.CategoryTheory.Preorder Limits Relation
open scoped NNReal ENNReal

universe u v

/-! ### Section 6.1: Interleaving distance on `ℝ` and `ℝ≥0` (`ms.tex` lines 2357–2416) -/

section InterleavingFoundations
/-- Canonical additive shift ray `δ ↦ (δ : ℝ)` embedding `ℝ≥0` into `ℝ`. -/
@[expose] def realShiftRay : ℝ≥0 →+ ℝ := ⟨⟨fun δ ↦ (δ : ℝ), NNReal.coe_zero⟩, NNReal.coe_add⟩
lemma realShiftRay_def :
    realShiftRay = ⟨⟨fun δ : ℝ≥0 ↦ (δ : ℝ), NNReal.coe_zero⟩, NNReal.coe_add⟩ := rfl
@[simp, grind =] theorem realShiftRay_apply (δ : ℝ≥0) : realShiftRay δ = (δ : ℝ) := rfl
theorem monotone_realShiftRay : Monotone realShiftRay := fun _ _ h ↦ NNReal.coe_le_coe.mpr h
theorem monotone_nnrealIdRay : Monotone (AddMonoidHom.id ℝ≥0) := fun _ _ h ↦ h

section Distances
variable {C D : Type*} [Category* C] [Category* D]
/-- Extended interleaving distance `d_I(M, N) ∈ [0, ∞]` on `(ℝ, ≤)`-indexed diagrams. -/
@[expose] noncomputable def realInterleavingDist (M N : Diagram ℝ C) : ℝ≥0∞ :=
  interleavingDist realShiftRay monotone_realShiftRay M N
lemma realInterleavingDist_def (M N : Diagram ℝ C) :
    realInterleavingDist M N = interleavingDist realShiftRay monotone_realShiftRay M N := rfl
theorem realInterleavingDist_le_of_interleaving {M N : Diagram ℝ C} {δ : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg monotone_realShiftRay δ)) :
    realInterleavingDist M N ≤ (δ : ℝ≥0∞) := interleavingDist_le_of_interleaving I
theorem realInterleavingDist_eq_zero_of_iso {M N : Diagram ℝ C} (e : M ≅ N) :
    realInterleavingDist M N = 0 :=
  interleavingDist_eq_zero_of_iso realShiftRay monotone_realShiftRay e
@[simp] theorem realInterleavingDist_self (M : Diagram ℝ C) : realInterleavingDist M M = 0 :=
  interleavingDist_self realShiftRay monotone_realShiftRay M
theorem realInterleavingDist_comm (M N : Diagram ℝ C) :
    realInterleavingDist M N = realInterleavingDist N M :=
  interleavingDist_comm realShiftRay monotone_realShiftRay M N
theorem realInterleavingDist_triangle (M N P : Diagram ℝ C) :
    realInterleavingDist M P ≤ realInterleavingDist M N + realInterleavingDist N P :=
  interleavingDist_triangle realShiftRay monotone_realShiftRay M N P
theorem realInterleavingDist_eq_top_iff {M N : Diagram ℝ C} : realInterleavingDist M N = ⊤ ↔
    ∀ δ : ℝ≥0, IsEmpty (Interleaving M N (monotone_shift_nonneg monotone_realShiftRay δ)) :=
  interleavingDist_eq_top_iff
/-- Extended interleaving distance `d_I(M, N) ∈ [0, ∞]` on `(ℝ≥0, ≤)`-indexed diagrams. -/
@[expose] noncomputable def nnrealInterleavingDist (M N : Diagram ℝ≥0 C) : ℝ≥0∞ :=
  interleavingDist (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M N
lemma nnrealInterleavingDist_def (M N : Diagram ℝ≥0 C) : nnrealInterleavingDist M N =
    interleavingDist (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M N := rfl
theorem nnrealInterleavingDist_le_of_interleaving {M N : Diagram ℝ≥0 C} {δ : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg monotone_nnrealIdRay δ)) :
    nnrealInterleavingDist M N ≤ (δ : ℝ≥0∞) := interleavingDist_le_of_interleaving I
theorem nnrealInterleavingDist_eq_zero_of_iso {M N : Diagram ℝ≥0 C} (e : M ≅ N) :
    nnrealInterleavingDist M N = 0 :=
  interleavingDist_eq_zero_of_iso (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay e
@[simp] theorem nnrealInterleavingDist_self (M : Diagram ℝ≥0 C) : nnrealInterleavingDist M M = 0 :=
  interleavingDist_self (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M
theorem nnrealInterleavingDist_comm (M N : Diagram ℝ≥0 C) :
    nnrealInterleavingDist M N = nnrealInterleavingDist N M :=
  interleavingDist_comm (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M N
theorem nnrealInterleavingDist_triangle (M N P : Diagram ℝ≥0 C) :
    nnrealInterleavingDist M P ≤ nnrealInterleavingDist M N + nnrealInterleavingDist N P :=
  interleavingDist_triangle (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M N P
theorem nnrealInterleavingDist_eq_top_iff {M N : Diagram ℝ≥0 C} : nnrealInterleavingDist M N = ⊤ ↔
    ∀ δ : ℝ≥0, IsEmpty (Interleaving M N (monotone_shift_nonneg monotone_nnrealIdRay δ)) :=
  interleavingDist_eq_top_iff
/-- Monotone poset inclusion functor `(ℝ≥0, ≤) ⥤ (ℝ, ≤)`. -/
@[expose] def nnrealToRealFunctor : ℝ≥0 ⥤ ℝ :=
  Monotone.functor fun ⦃_ _ : ℝ≥0⦄ h ↦ Subtype.coe_le_coe.mpr h
/-- Restricting a `δ`-interleaving over `ℝ` along `nnrealToRealFunctor` yields one over `ℝ≥0`. -/
def restrictInterleavingNNReal {M N : Diagram ℝ C} {δ : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg monotone_realShiftRay δ)) :
    Interleaving (nnrealToRealFunctor ⋙ M) (nnrealToRealFunctor ⋙ N)
      (monotone_shift_nonneg monotone_nnrealIdRay δ) :=
  ⟨fun p ↦ I.φ p, fun p ↦ I.ψ p, fun h ↦ I.naturality_φ (NNReal.coe_le_coe.mpr h),
    fun h ↦ I.naturality_ψ (NNReal.coe_le_coe.mpr h), fun p ↦ I.φ_ψ p, fun p ↦ I.ψ_φ p⟩
theorem nnrealInterleavingDist_le_realInterleavingDist (M N : Diagram ℝ C) :
    nnrealInterleavingDist (nnrealToRealFunctor ⋙ M) (nnrealToRealFunctor ⋙ N) ≤
      realInterleavingDist M N := by
  rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]; rintro _ ⟨δ, ⟨I⟩, rfl⟩
  exact nnrealInterleavingDist_le_of_interleaving (restrictInterleavingNNReal I)
/-- Post-composition by any functor is `1`-Lipschitz for `realInterleavingDist`. -/
theorem realInterleavingDist_whiskerRight_le (M N : Diagram ℝ C) (F : C ⥤ D) :
    realInterleavingDist (M ⋙ F) (N ⋙ F) ≤ realInterleavingDist M N :=
  interleavingDist_whiskerRight_le realShiftRay monotone_realShiftRay M N F
/-- Post-composition by any functor is `1`-Lipschitz for `nnrealInterleavingDist`. -/
theorem nnrealInterleavingDist_whiskerRight_le (M N : Diagram ℝ≥0 C) (F : C ⥤ D) :
    nnrealInterleavingDist (M ⋙ F) (N ⋙ F) ≤ nnrealInterleavingDist M N :=
  interleavingDist_whiskerRight_le (AddMonoidHom.id ℝ≥0) monotone_nnrealIdRay M N F
theorem realInterleavingDist_eq_top_of_nnreal_eq_top {M N : Diagram ℝ C}
    (h : nnrealInterleavingDist (nnrealToRealFunctor ⋙ M) (nnrealToRealFunctor ⋙ N) = ⊤) :
    realInterleavingDist M N = ⊤ :=
  top_unique (h ▸ nnrealInterleavingDist_le_realInterleavingDist M N)
end Distances
section PersistentDiagrams
variable (𝔽 : Type v) [Field 𝔽] {V : Type u}
/-- Degree-`k` persistent directed flag homology `(H_k ∘ dFl)(F)` over `ℝ`. -/
@[expose] noncomputable def persistentDFlHomology (F : DigraphFiltration V) (k : ℕ) :
    Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  F.toTcDgrDiagram ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k
/-- Graded persistent directed flag homology `(H ∘ dFl)(F)` over `ℝ`. -/
@[expose] noncomputable def persistentDFlGradedHomology (F : DigraphFiltration V) :
    Diagram ℝ (GradedObject ℕ (ModuleCat.{max u v} 𝔽)) :=
  F.toTcDgrDiagram ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽
/-- Degree-`k` persistent directed flag homology `(H_k ∘ dFl)(F)` restricted to `ℝ≥0`. -/
@[expose] noncomputable def nnrealPersistentDFlHomology (F : DigraphFiltration V) (k : ℕ) :
    Diagram ℝ≥0 (ModuleCat.{max u v} 𝔽) :=
  F.toNNRealTcDgrDiagram ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 k
/-- Graded persistent directed flag homology `(H ∘ dFl)(F)` restricted to `ℝ≥0`. -/
@[expose] noncomputable def nnrealPersistentDFlGradedHomology (F : DigraphFiltration V) :
    Diagram ℝ≥0 (GradedObject ℕ (ModuleCat.{max u v} 𝔽)) :=
  F.toNNRealTcDgrDiagram ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ gradedPathHomologyFunctor 𝔽
/-- Degree-`k` persistent allowed-path homology `(H_k ∘ 𝒜)(F)` over `ℝ`. -/
@[expose] noncomputable def persistentAllowedHomology (F : DigraphFiltration V) (k : ℕ) :
    Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  F.toStDgrDiagram ⋙ stDgrToWkDgr ⋙ allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k
/-- Graded persistent allowed-path homology `(H ∘ 𝒜)(F)` over `ℝ`. -/
@[expose] noncomputable def persistentAllowedGradedHomology (F : DigraphFiltration V) :
    Diagram ℝ (GradedObject ℕ (ModuleCat.{max u v} 𝔽)) :=
  F.toStDgrDiagram ⋙ stDgrToWkDgr ⋙ allowedWkFunctor ⋙ gradedPathHomologyFunctor 𝔽
/-- Degree-`k` persistent allowed-path homology `(H_k ∘ 𝒜)(F)` restricted to `ℝ≥0`. -/
@[expose] noncomputable def nnrealPersistentAllowedHomology (F : DigraphFiltration V) (k : ℕ) :
    Diagram ℝ≥0 (ModuleCat.{max u v} 𝔽) :=
  F.toNNRealStDgrDiagram ⋙ stDgrToWkDgr ⋙ allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 k
/-- Graded persistent allowed-path homology `(H ∘ 𝒜)(F)` restricted to `ℝ≥0`. -/
@[expose] noncomputable def nnrealPersistentAllowedGradedHomology (F : DigraphFiltration V) :
    Diagram ℝ≥0 (GradedObject ℕ (ModuleCat.{max u v} 𝔽)) :=
  F.toNNRealStDgrDiagram ⋙ stDgrToWkDgr ⋙ allowedWkFunctor ⋙ gradedPathHomologyFunctor 𝔽
@[simp] theorem nnrealToReal_comp_persistentDFlHomology (F : DigraphFiltration V) (k : ℕ) :
    nnrealToRealFunctor ⋙ persistentDFlHomology 𝔽 F k = nnrealPersistentDFlHomology 𝔽 F k := rfl
@[simp] theorem nnrealToReal_comp_persistentDFlGradedHomology (F : DigraphFiltration V) :
    nnrealToRealFunctor ⋙ persistentDFlGradedHomology 𝔽 F =
      nnrealPersistentDFlGradedHomology 𝔽 F := rfl
@[simp] theorem nnrealToReal_comp_persistentAllowedHomology (F : DigraphFiltration V) (k : ℕ) :
    nnrealToRealFunctor ⋙ persistentAllowedHomology 𝔽 F k =
      nnrealPersistentAllowedHomology 𝔽 F k := rfl
@[simp] theorem nnrealToReal_comp_persistentAllowedGradedHomology (F : DigraphFiltration V) :
    nnrealToRealFunctor ⋙ persistentAllowedGradedHomology 𝔽 F =
      nnrealPersistentAllowedGradedHomology 𝔽 F := rfl
@[simp] theorem persistentDFlGradedHomology_eval (F : DigraphFiltration V) (k : ℕ) :
    persistentDFlGradedHomology 𝔽 F ⋙ GradedObject.eval k = persistentDFlHomology 𝔽 F k := rfl
@[simp] theorem nnrealPersistentDFlGradedHomology_eval (F : DigraphFiltration V) (k : ℕ) :
    nnrealPersistentDFlGradedHomology 𝔽 F ⋙ GradedObject.eval k =
      nnrealPersistentDFlHomology 𝔽 F k := rfl
@[simp] theorem persistentAllowedGradedHomology_eval (F : DigraphFiltration V) (k : ℕ) :
    persistentAllowedGradedHomology 𝔽 F ⋙ GradedObject.eval k =
      persistentAllowedHomology 𝔽 F k := rfl
@[simp] theorem nnrealPersistentAllowedGradedHomology_eval (F : DigraphFiltration V) (k : ℕ) :
    nnrealPersistentAllowedGradedHomology 𝔽 F ⋙ GradedObject.eval k =
      nnrealPersistentAllowedHomology 𝔽 F k := rfl
theorem realInterleavingDist_persistentDFlHomology_le_graded {V₁ V₂ : Type u}
    (F₁ : DigraphFiltration V₁) (F₂ : DigraphFiltration V₂) (k : ℕ) :
    realInterleavingDist (persistentDFlHomology 𝔽 F₁ k) (persistentDFlHomology 𝔽 F₂ k) ≤
      realInterleavingDist (persistentDFlGradedHomology 𝔽 F₁)
        (persistentDFlGradedHomology 𝔽 F₂) :=
  realInterleavingDist_whiskerRight_le (persistentDFlGradedHomology 𝔽 F₁)
    (persistentDFlGradedHomology 𝔽 F₂) (GradedObject.eval k)
theorem nnrealInterleavingDist_persistentDFlHomology_le_graded {V₁ V₂ : Type u}
    (F₁ : DigraphFiltration V₁) (F₂ : DigraphFiltration V₂) (k : ℕ) :
    nnrealInterleavingDist (nnrealPersistentDFlHomology 𝔽 F₁ k)
        (nnrealPersistentDFlHomology 𝔽 F₂ k) ≤
      nnrealInterleavingDist (nnrealPersistentDFlGradedHomology 𝔽 F₁)
        (nnrealPersistentDFlGradedHomology 𝔽 F₂) :=
  nnrealInterleavingDist_whiskerRight_le (nnrealPersistentDFlGradedHomology 𝔽 F₁)
    (nnrealPersistentDFlGradedHomology 𝔽 F₂) (GradedObject.eval k)
theorem realInterleavingDist_persistentAllowedHomology_le_graded {V₁ V₂ : Type u}
    (F₁ : DigraphFiltration V₁) (F₂ : DigraphFiltration V₂) (k : ℕ) :
    realInterleavingDist (persistentAllowedHomology 𝔽 F₁ k) (persistentAllowedHomology 𝔽 F₂ k) ≤
      realInterleavingDist (persistentAllowedGradedHomology 𝔽 F₁)
        (persistentAllowedGradedHomology 𝔽 F₂) :=
  realInterleavingDist_whiskerRight_le (persistentAllowedGradedHomology 𝔽 F₁)
    (persistentAllowedGradedHomology 𝔽 F₂) (GradedObject.eval k)
theorem nnrealInterleavingDist_persistentAllowedHomology_le_graded {V₁ V₂ : Type u}
    (F₁ : DigraphFiltration V₁) (F₂ : DigraphFiltration V₂) (k : ℕ) :
    nnrealInterleavingDist (nnrealPersistentAllowedHomology 𝔽 F₁ k)
        (nnrealPersistentAllowedHomology 𝔽 F₂ k) ≤
      nnrealInterleavingDist (nnrealPersistentAllowedGradedHomology 𝔽 F₁)
        (nnrealPersistentAllowedGradedHomology 𝔽 F₂) :=
  nnrealInterleavingDist_whiskerRight_le (nnrealPersistentAllowedGradedHomology 𝔽 F₁)
    (nnrealPersistentAllowedGradedHomology 𝔽 F₂) (GradedObject.eval k)
end PersistentDiagrams
theorem DigraphFiltration.isIso_toStDgrDiagram_map_of_eq {V : Type u} (F : DigraphFiltration V)
    {s t : ℝ} (hst : s ≤ t) (heq : F.digraph s = F.digraph t) :
    IsIso (F.toStDgrDiagram.map (homOfLE hst)) :=
  ⟨⟨⟨id, fun x y h ↦ by change (F.digraph s).Adj x y; rwa [heq]⟩,
    StDgr.Hom.ext rfl, StDgr.Hom.ext rfl⟩⟩
/-- Eventual monomorphism/vanishing obstruction forcing `nnrealInterleavingDist M N = ⊤`. -/
theorem nnrealInterleavingDist_eq_top_of_eventually_id_and_isZero {C : Type*} [Category* C]
    [HasZeroMorphisms C] {M N : Diagram ℝ≥0 C} (T : ℝ≥0) (hM0 : ¬ IsZero (M.obj T))
    (hMmono : ∀ ⦃t : ℝ≥0⦄ (ht : T ≤ t), Mono (M.map (homOfLE ht)))
    (hN0 : ∀ ⦃t : ℝ≥0⦄, T ≤ t → IsZero (N.obj t)) : nnrealInterleavingDist M N = ⊤ := by
  rw [nnrealInterleavingDist_eq_top_iff]; refine fun δ ↦ ⟨fun I ↦ hM0 ?_⟩
  have hT : T ≤ T + δ := le_self_add; have hT2 : T ≤ T + δ + δ := hT.trans le_self_add
  have hmap0 : M.map (homOfLE hT2) = 0 := by
    have htri := I.φ_ψ T; dsimp [monotone_shift_nonneg] at htri
    rw [(hN0 hT).eq_of_tgt (I.φ T) 0, zero_comp] at htri; exact htri.symm
  have : Mono (M.map (homOfLE hT2)) := hMmono hT2
  exact (IsZero.iff_id_eq_zero _).mpr ((cancel_mono (M.map (homOfLE hT2))).mp (by simp [hmap0]))
/-- Dual finite-rank obstruction on `(-∞, 0]` forcing `realInterleavingDist M N = ⊤`. -/
theorem realInterleavingDist_eq_top_of_nonpos_isIso_finrank_lt (𝔽 : Type v) [Field 𝔽]
    {M N : Diagram ℝ (ModuleCat.{u} 𝔽)}
    (hN_iso : ∀ ⦃s t : ℝ⦄ (hst : s ≤ t), t ≤ 0 → IsIso (N.map (homOfLE hst)))
    (hM_fin : ∀ ⦃t : ℝ⦄, t ≤ 0 → Module.Finite 𝔽 (M.obj t))
    (hrank : ∀ ⦃t : ℝ⦄, t ≤ 0 → Module.finrank 𝔽 (M.obj t) < Module.finrank 𝔽 (N.obj t)) :
    realInterleavingDist M N = ⊤ := by
  rw [realInterleavingDist_eq_top_iff]; refine fun δ ↦ ⟨fun I ↦ ?_⟩
  let s : ℝ := -(δ : ℝ) - (δ : ℝ)
  let t₁ : ℝ := s + realShiftRay δ; let t₂ : ℝ := t₁ + realShiftRay δ
  have hs1 : t₁ ≤ 0 := by dsimp [t₁, s]; linarith [δ.coe_nonneg]
  have hs2 : t₂ ≤ 0 := by dsimp [t₂, t₁, s]; linarith [δ.coe_nonneg]
  have hle12 : t₁ ≤ t₂ := le_add_of_nonneg_right δ.coe_nonneg
  have hle02 : s ≤ t₂ := (le_add_of_nonneg_right δ.coe_nonneg).trans hle12
  have : IsIso (N.map (homOfLE hle02)) := hN_iso hle02 hs2
  have : IsIso (N.map (homOfLE hle12)) := hN_iso hle12 hs2
  have : Module.Finite 𝔽 (M.obj t₁) := hM_fin hs1
  have hcomp : (inv (N.map (homOfLE hle02)) ≫ I.ψ s) ≫ I.φ t₁ = 𝟙 _ := by
    rw [Category.assoc, I.ψ_φ s, IsIso.inv_hom_id]
  have hsurj : Function.Surjective (I.φ t₁).hom := fun y ↦
    ⟨(inv (N.map (homOfLE hle02)) ≫ I.ψ s).hom y, congr($(hcomp) y)⟩
  have hle : Module.finrank 𝔽 (N.obj t₂) ≤ Module.finrank 𝔽 (M.obj t₁) := by
    rw [← finrank_top 𝔽 (N.obj t₂), ← LinearMap.range_eq_top.mpr hsurj]
    exact LinearMap.finrank_range_le (I.φ t₁).hom
  exact not_lt_of_ge (((asIso (N.map (homOfLE hle12))).toLinearEquiv.finrank_eq).trans_le hle)
    (hrank hs1)
end InterleavingFoundations
private lemma shortestPathDigraph_eq_bot_of_lt_weight {V : Type u} (G : WeightedDigraph V)
    {c t : ℝ} (ht : t < c) (hw : ∀ {u v : V} (h : G.digraph.Adj u v), c ≤ G.weight h) :
    G.shortestPathDigraph t = ⊥ := by
  ext i j; simp only [WeightedDigraph.shortestPathDigraph_adj, Digraph.bot_adj, iff_false, not_and,
    not_exists]; intro hne p hpt; cases p with
  | nil => exact hne rfl
  | cons h q => linarith [hw h, q.length_nonneg, show G.weight h + q.length ≤ t from hpt]
/-! ### Section 6.3: Proposition 6.11 — Subdivision instability (`ms.tex` lines 2796–2814) -/
section SubdivisionInstability
/-- Midpoint barycentric coordinates `(1/2, 1/2) ∈ int(Δ¹)`. -/
@[expose] noncomputable def midpointSimplexInterior : SimplexInterior 1 :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
@[simp] theorem midpointSimplexInterior_coords (i : Fin 2) :
    midpointSimplexInterior.coords i = 1 / 2 := rfl
/-- Two-vertex reciprocal weighted digraph `G` (`0 ↔ 1`, both weights `1`). -/
@[expose] def instabilityReciprocalWDgr : WeightedDigraph (Fin 2) :=
  ⟨completeDigraph (Fin 2), isLoopless_completeDigraph (Fin 2), fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
@[simp] theorem instabilityReciprocalWDgr_digraph :
    instabilityReciprocalWDgr.digraph = completeDigraph (Fin 2) := rfl
@[simp] theorem instabilityReciprocalWDgr_weight {u v : Fin 2}
    (h : instabilityReciprocalWDgr.digraph.Adj u v) : instabilityReciprocalWDgr.weight h = 1 := rfl
/-- Midpoint subdivision `S(0, 1) = S(1, 0) = (1/2, 1/2)` of `instabilityReciprocalWDgr`. -/
noncomputable def instabilityMidpointSubdiv :
    EdgeSubdivision instabilityReciprocalWDgr Set.univ :=
  ⟨fun _ ↦ 1, fun _ ↦ midpointSimplexInterior⟩
theorem instabilityReciprocalWDgr_shortestPathDigraph_of_lt_one {t : ℝ} (ht : t < 1) :
    instabilityReciprocalWDgr.shortestPathDigraph t = ⊥ :=
  shortestPathDigraph_eq_bot_of_lt_weight _ ht fun _ ↦ le_rfl
theorem instabilityReciprocalWDgr_shortestPathDigraph_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    instabilityReciprocalWDgr.shortestPathDigraph t = completeDigraph (Fin 2) := by
  ext i j; simp only [WeightedDigraph.shortestPathDigraph_adj, completeDigraph_adj]
  refine ⟨And.left, fun hne ↦ ?_⟩; have hadj : instabilityReciprocalWDgr.digraph.Adj i j := hne
  exact ⟨hne, WeightedWalk.single hadj, by rw [WeightedWalk.length_single]; exact ht⟩
private lemma instabilityMidpointSubdiv_prefixBarySum
    (e : (Set.univ : Set (DirEdge instabilityReciprocalWDgr.digraph)))
    (i : Fin (instabilityMidpointSubdiv.dim e)) :
    instabilityMidpointSubdiv.prefixBarySum e i = 1 / 2 := by
  obtain ⟨iv, hi⟩ := i; obtain rfl : iv = 0 := Nat.lt_one_iff.mp hi
  exact (instabilityMidpointSubdiv.prefixBarySum_zero e Nat.zero_lt_one).trans rfl
theorem instabilityReciprocalWDgr_subdivide_shortestPathDigraph_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    (instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv).shortestPathDigraph t =
      completeDigraph (SubdivVertex instabilityReciprocalWDgr instabilityMidpointSubdiv) := by
  let G' := instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv
  ext x y; simp only [WeightedDigraph.shortestPathDigraph_adj, completeDigraph_adj]
  refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
  have hstart : ∃ (u : Fin 2) (p₁ : WeightedWalk G' x (.inl u)), p₁.length ≤ 1 / 2 := by
    rcases x with u | ⟨e, i⟩; · exact ⟨u, .nil, by norm_num⟩
    refine ⟨e.1.fn, interiorSuffixWalk _ _ e i, ?_⟩
    rw [length_interiorSuffixWalk, instabilityMidpointSubdiv_prefixBarySum,
      instabilityReciprocalWDgr_weight]; norm_num
  have hend : ∃ (v : Fin 2) (p₃ : WeightedWalk G' (.inl v) y), p₃.length ≤ 1 / 2 := by
    rcases y with v | ⟨e', j⟩; · exact ⟨v, .nil, by norm_num⟩
    refine ⟨e'.1.st, interiorPrefixWalk _ _ e' j, ?_⟩
    rw [length_interiorPrefixWalk, instabilityMidpointSubdiv_prefixBarySum,
      instabilityReciprocalWDgr_weight]; norm_num
  obtain ⟨u, p₁, hp₁⟩ := hstart; obtain ⟨v, p₃, hp₃⟩ := hend
  have hmid : ∃ p₂ : WeightedWalk G' (.inl u) (.inl v), p₂.length ≤ 1 := by
    by_cases huv : u = v; · subst huv; exact ⟨.nil, by norm_num⟩
    have hadj : instabilityReciprocalWDgr.digraph.Adj u v := huv
    exact ⟨liftEdgeWalk _ _ hadj, by rw [length_liftEdgeWalk, instabilityReciprocalWDgr_weight]⟩
  obtain ⟨p₂, hp₂⟩ := hmid; refine ⟨p₁.append (p₂.append p₃), ?_⟩
  rw [WeightedWalk.length_append, WeightedWalk.length_append]; linarith
/-- Explicit bijection between the subdivided vertices of `instabilityReciprocalWDgr` and
`Fin 4`. -/
def instabilitySubdivVertexEquivFinFour :
    SubdivVertex instabilityReciprocalWDgr instabilityMidpointSubdiv ≃ Fin 4 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1
    | .inr ⟨⟨⟨0, 1, _⟩, _⟩, _⟩ => 2 | .inr ⟨⟨⟨1, 0, _⟩, _⟩, _⟩ => 3
    | .inr ⟨⟨⟨0, 0, h⟩, _⟩, _⟩ => (h rfl).elim | .inr ⟨⟨⟨1, 1, h⟩, _⟩, _⟩ => (h rfl).elim
  invFun
    | 0 => .inl 0 | 1 => .inl 1
    | 2 => .inr ⟨⟨⟨0, 1, Fin.zero_ne_one⟩, trivial⟩, ⟨0, Nat.zero_lt_one⟩⟩
    | 3 => .inr ⟨⟨⟨1, 0, Fin.zero_ne_one.symm⟩, trivial⟩, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv x := by
    rcases x with u | ⟨⟨⟨a, b, hab⟩, _⟩, ⟨iv, hi⟩⟩; · fin_cases u <;> rfl
    obtain rfl : iv = 0 := Nat.lt_one_iff.mp hi
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | rfl
  right_inv k := by fin_cases k <;> rfl
private def completeDigraphTcIsoOfEquiv {V W : Type u} (e : V ≃ W) :
    (⟨V, completeDigraph V, isLoopless_completeDigraph V⟩ : TcDgr.{u}) ≅
      ⟨W, completeDigraph W, isLoopless_completeDigraph W⟩ :=
  ⟨⟨e, IsStrongDigraphMap.isTriangleCollapsingDigraphMap (fun _ _ h ↦ e.injective.ne h)
      (isLoopless_completeDigraph W)⟩,
    ⟨e.symm, IsStrongDigraphMap.isTriangleCollapsingDigraphMap (fun _ _ h ↦ e.symm.injective.ne h)
      (isLoopless_completeDigraph V)⟩,
    TcDgr.Hom.ext (funext e.symm_apply_apply), TcDgr.Hom.ext (funext e.apply_symm_apply)⟩
section HomologyResults
variable (𝔽 : Type v) [Field 𝔽]
private lemma not_isZero_instabilityReciprocal_at_two :
    ¬ IsZero ((nnrealPersistentDFlHomology 𝔽
      instabilityReciprocalWDgr.shortestPathFiltration 1).obj (2 : ℝ≥0)) := by
  change ¬ IsZero ((omegaChainComplex 𝔽 (dFl
    (instabilityReciprocalWDgr.shortestPathDigraph ((2 : ℝ≥0) : ℝ))).toPathComplex).homology 1)
  rw [instabilityReciprocalWDgr_shortestPathDigraph_of_one_le (by norm_num)]
  exact not_isZero_dFl_completeDigraph_finTwo_homology_one 𝔽
private lemma mono_instabilityReciprocal_from_two {t : ℝ≥0} (ht : (2 : ℝ≥0) ≤ t) :
    Mono ((nnrealPersistentDFlHomology 𝔽
      instabilityReciprocalWDgr.shortestPathFiltration 1).map (homOfLE ht)) := by
  have h2 : (1 : ℝ) ≤ ((2 : ℝ≥0) : ℝ) := by norm_num
  have h2t : ((2 : ℝ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
  have heq := (instabilityReciprocalWDgr_shortestPathDigraph_of_one_le h2).trans
    (instabilityReciprocalWDgr_shortestPathDigraph_of_one_le (h2.trans h2t)).symm
  have : IsIso
      (instabilityReciprocalWDgr.shortestPathFiltration.toStDgrDiagram.map (homOfLE h2t)) :=
    instabilityReciprocalWDgr.shortestPathFiltration.isIso_toStDgrDiagram_map_of_eq h2t heq
  change Mono ((stDgrToTcDgr ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 1).map
    (instabilityReciprocalWDgr.shortestPathFiltration.toStDgrDiagram.map (homOfLE h2t)))
  infer_instance
theorem nnrealInterleavingDist_instabilityReciprocal_subdivide_one : nnrealInterleavingDist
    (nnrealPersistentDFlHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 1)
    (nnrealPersistentDFlHomology 𝔽
      (instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv).shortestPathFiltration 1) =
    ⊤ := by
  refine nnrealInterleavingDist_eq_top_of_eventually_id_and_isZero (2 : ℝ≥0)
    (not_isZero_instabilityReciprocal_at_two 𝔽)
    (fun _ ht ↦ mono_instabilityReciprocal_from_two 𝔽 ht) fun t ht ↦ ?_
  change IsZero ((omegaChainComplex 𝔽 (dFl ((instabilityReciprocalWDgr.subdivide
    instabilityMidpointSubdiv).shortestPathDigraph (t : ℝ))).toPathComplex).homology 1)
  rw [instabilityReciprocalWDgr_subdivide_shortestPathDigraph_of_two_le (by exact_mod_cast ht)]
  exact IsZero.of_iso (isZero_dFl_completeDigraph_homology_one 𝔽 (by omega : 3 ≤ 4))
    ((dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 1).mapIso
      (completeDigraphTcIsoOfEquiv instabilitySubdivVertexEquivFinFour))
theorem realInterleavingDist_instabilityReciprocal_subdivide_one : realInterleavingDist
    (persistentDFlHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 1)
    (persistentDFlHomology 𝔽
      (instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv).shortestPathFiltration 1) =
    ⊤ := realInterleavingDist_eq_top_of_nnreal_eq_top
  (nnrealInterleavingDist_instabilityReciprocal_subdivide_one 𝔽)
theorem nnrealInterleavingDist_instabilityReciprocal_subdivide_graded : nnrealInterleavingDist
    (nnrealPersistentDFlGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
    (nnrealPersistentDFlGradedHomology 𝔽
      (instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv).shortestPathFiltration) =
    ⊤ := top_unique (nnrealInterleavingDist_instabilityReciprocal_subdivide_one 𝔽 ▸
  nnrealInterleavingDist_persistentDFlHomology_le_graded 𝔽 _ _ 1)
theorem realInterleavingDist_instabilityReciprocal_subdivide_graded : realInterleavingDist
    (persistentDFlGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
    (persistentDFlGradedHomology 𝔽
      (instabilityReciprocalWDgr.subdivide instabilityMidpointSubdiv).shortestPathFiltration) =
    ⊤ := top_unique (realInterleavingDist_instabilityReciprocal_subdivide_one 𝔽 ▸
  realInterleavingDist_persistentDFlHomology_le_graded 𝔽 _ _ 1)
/-- Existence of a finite weighted digraph and subdivision at infinite `d_I` on `H ∘ dFl`. -/
theorem exists_weightedDigraph_subdivide_interleavingDist_eq_top :
    ∃ (V : Type) (_ : Fintype V) (G : WeightedDigraph V) (S : EdgeSubdivision G Set.univ),
      nnrealInterleavingDist (nnrealPersistentDFlHomology 𝔽 G.shortestPathFiltration 1)
          (nnrealPersistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration 1) = ⊤ ∧
        realInterleavingDist (persistentDFlHomology 𝔽 G.shortestPathFiltration 1)
          (persistentDFlHomology 𝔽 (G.subdivide S).shortestPathFiltration 1) = ⊤ ∧
        nnrealInterleavingDist (nnrealPersistentDFlGradedHomology 𝔽 G.shortestPathFiltration)
          (nnrealPersistentDFlGradedHomology 𝔽 (G.subdivide S).shortestPathFiltration) = ⊤ ∧
        realInterleavingDist (persistentDFlGradedHomology 𝔽 G.shortestPathFiltration)
          (persistentDFlGradedHomology 𝔽 (G.subdivide S).shortestPathFiltration) = ⊤ :=
  ⟨Fin 2, inferInstance, instabilityReciprocalWDgr, instabilityMidpointSubdiv,
    nnrealInterleavingDist_instabilityReciprocal_subdivide_one 𝔽,
    realInterleavingDist_instabilityReciprocal_subdivide_one 𝔽,
    nnrealInterleavingDist_instabilityReciprocal_subdivide_graded 𝔽,
    realInterleavingDist_instabilityReciprocal_subdivide_graded 𝔽⟩
end HomologyResults
end SubdivisionInstability
/-! ### Section 6.3: Proposition 6.12 — Appendage instability (`ms.tex` lines 2900–2920) -/
section AppendageInstability
/-- Boolean adjacency predicate of the 3-node appendage digraph `G'` (`0 → 1`, `1 ↔ 2`). -/
@[expose] def appendageAdjBool : Fin 3 → Fin 3 → Bool
  | 0, 1 | 1, 2 | 2, 1 => true
  | _, _ => false
/-- Three-vertex weighted digraph `G'` (`1 ↔ 2` plus appendage edge `0 → 1`, all weight `1`). -/
@[expose] def appendageWeightedDigraph : WeightedDigraph (Fin 3) :=
  ⟨{ Adj x y := appendageAdjBool x y = true }, fun x ↦ by fin_cases x <;> decide,
    fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
/-- Decidability of adjacency in `appendageWeightedDigraph.digraph`. -/
instance instDecidableRelAppendageAdj : DecidableRel appendageWeightedDigraph.digraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (appendageAdjBool x y = true))
@[simp] theorem appendageWeightedDigraph_weight {x y : Fin 3}
    (h : appendageWeightedDigraph.digraph.Adj x y) : appendageWeightedDigraph.weight h = 1 := rfl
theorem appendageWeightedDigraph_adj_iff (x y : Fin 3) :
    appendageWeightedDigraph.digraph.Adj x y ↔
      (∃ u v : Fin 2, x = u.succ ∧ y = v.succ ∧ instabilityReciprocalWDgr.digraph.Adj u v) ∨
        (x = 0 ∧ y = 1) := by
  let : DecidableRel instabilityReciprocalWDgr.digraph.Adj :=
    fun a b ↦ inferInstanceAs (Decidable (a ≠ b))
  fin_cases x <;> fin_cases y <;> decide
private lemma appendageWeightedDigraph_walk_to_zero_aux {u w : Fin 3}
    (p : WeightedWalk appendageWeightedDigraph u w) (hw : w = 0) : u = 0 := by
  induction p with | nil => exact hw | @cons a _ _ h _ ih =>
    obtain rfl := ih hw; fin_cases a <;> exact absurd h (by decide)
theorem appendageWeightedDigraph_shortestPathDigraph_of_lt_one {t : ℝ} (ht : t < 1) :
    appendageWeightedDigraph.shortestPathDigraph t = ⊥ :=
  shortestPathDigraph_eq_bot_of_lt_weight _ ht fun _ ↦ le_rfl
theorem appendageWeightedDigraph_shortestPathDigraph_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    appendageWeightedDigraph.shortestPathDigraph t = conedReciprocalDigraph := by
  ext x y; simp only [WeightedDigraph.shortestPathDigraph_adj]
  by_cases hxy : x = y; · subst hxy; simp [isLoopless_conedReciprocalDigraph x]
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨fun ⟨hne, p, _⟩ ↦ (hne (appendageWeightedDigraph_walk_to_zero_aux p rfl)).elim,
      fun h ↦ absurd h (by fin_cases x <;> decide)⟩
  refine ⟨fun _ ↦ by revert hxy hy0; fin_cases x <;> fin_cases y <;> decide, fun _ ↦ ⟨hxy, ?_⟩⟩
  by_cases hadj : appendageWeightedDigraph.digraph.Adj x y
  · refine ⟨WeightedWalk.single hadj, ?_⟩
    rw [WeightedWalk.length_single, appendageWeightedDigraph_weight]; linarith
  have hx0 : x = 0 ∧ y = 2 := by revert hxy hy0 hadj; fin_cases x <;> fin_cases y <;> decide
  rcases hx0 with ⟨rfl, rfl⟩
  have h01 : appendageWeightedDigraph.digraph.Adj 0 1 := by decide
  have h12 : appendageWeightedDigraph.digraph.Adj 1 2 := by decide
  refine ⟨WeightedWalk.cons h01 (WeightedWalk.single h12), ?_⟩
  rw [WeightedWalk.length_cons, WeightedWalk.length_single, appendageWeightedDigraph_weight,
    appendageWeightedDigraph_weight]; linarith
/-- Retraction `Fin 3 → Fin 2` (`0 ↦ 0`, `1 ↦ 0`, `2 ↦ 1`) collapsing the appendage vertex `0`. -/
@[expose] def appendageRetract : Fin 3 → Fin 2 := Fin.cases 0 id
@[simp] theorem appendageRetract_zero : appendageRetract 0 = 0 := rfl
@[simp] theorem appendageRetract_succ (i : Fin 2) : appendageRetract i.succ = i := Fin.cases_succ i

private lemma isZero_allowed_homology_succ_bot (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) :
    IsZero ((omegaChainComplex 𝔽 (allowedPathComplex (⊥ : Digraph V))).homology (k + 1)) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  refine ModuleCat.isZero_of_iff_subsingleton.mpr ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun p ↦ ?_)⟩
  exact ((mem_allowedSubmodule_iff 𝔽).mp x.2.1 p fun hp ↦ hp 0).trans
    ((mem_allowedSubmodule_iff 𝔽).mp y.2.1 p fun hp ↦ hp 0).symm
private lemma isStrongDigraphMap_succ_appendage {t : ℝ} (ht : 1 ≤ t) :
    IsStrongDigraphMap (instabilityReciprocalWDgr.shortestPathDigraph t)
      (appendageWeightedDigraph.shortestPathDigraph t) Fin.succ := by
  intro u v huv
  rw [instabilityReciprocalWDgr_shortestPathDigraph_of_one_le ht, completeDigraph_adj] at huv
  refine ⟨(Fin.succ_injective _).ne huv, ?_⟩
  fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim |
    (refine ⟨WeightedWalk.single (by decide), ?_⟩;
      rwa [WeightedWalk.length_single, appendageWeightedDigraph_weight])
private lemma isWeakDigraphMap_appendageRetract {t : ℝ} (ht : 1 ≤ t) :
    IsWeakDigraphMap (appendageWeightedDigraph.shortestPathDigraph t)
      (instabilityReciprocalWDgr.shortestPathDigraph t) appendageRetract := by
  intro x y _; rw [instabilityReciprocalWDgr_shortestPathDigraph_of_one_le ht]
  exact em (appendageRetract x = appendageRetract y)
private abbrev allowedSP {V : Type u} (G : WeightedDigraph V) (t : ℝ) : WkRPC.{u} :=
  (stDgrToWkDgr ⋙ allowedWkFunctor).obj (G.shortestPathFiltration.toStDgrDiagram.obj t)
private def appendageInclHom {t : ℝ} (ht : 1 ≤ t) :
    allowedSP instabilityReciprocalWDgr t ⟶ allowedSP appendageWeightedDigraph t :=
  ⟨Fin.succ,
    (isStrongDigraphMap_succ_appendage ht).isWeakDigraphMap.isWeakPathMorphism_allowedPathComplex⟩
private def appendageRetractHom {t : ℝ} (ht : 1 ≤ t) :
    allowedSP appendageWeightedDigraph t ⟶ allowedSP instabilityReciprocalWDgr t :=
  ⟨appendageRetract,
    (isWeakDigraphMap_appendageRetract ht).isWeakPathMorphism_allowedPathComplex⟩
private def appendageHomotopyFun (p : Fin 3 × Fin 2) : Fin 3 :=
  if p.2 = 0 then p.1 else (appendageRetract p.1).succ
private lemma isWeakPathMorphism_appendageHomotopyFun {t : ℝ} (ht : 1 ≤ t) :
    IsWeakPathMorphism
      (allowedPathComplex (appendageWeightedDigraph.shortestPathDigraph t)).cylinder
      (allowedPathComplex (appendageWeightedDigraph.shortestPathDigraph t))
      appendageHomotopyFun := by
  let D := appendageWeightedDigraph.shortestPathDigraph t
  have hstep : ∀ x : Fin 3, appendageHomotopyFun (x, 0) = appendageHomotopyFun (x, 1) ∨
      D.Adj (appendageHomotopyFun (x, 0)) (appendageHomotopyFun (x, 1)) := fun x ↦ by
    fin_cases x
    · refine .inr ⟨by decide, WeightedWalk.single (by decide), ?_⟩
      rwa [WeightedWalk.length_single, appendageWeightedDigraph_weight]
    · exact .inl rfl
    · exact .inl rfl
  have hwk1 : IsWeakDigraphMap D D (Fin.succ ∘ appendageRetract) :=
    (isStrongDigraphMap_succ_appendage ht).isWeakDigraphMap.comp
      (isWeakDigraphMap_appendageRetract ht)
  intro k q hq; by_cases hreg : (q.map appendageHomotopyFun).IsRegular
  · refine .inr fun j ↦ ?_
    have hne : appendageHomotopyFun (q j.castSucc) ≠ appendageHomotopyFun (q j.succ) :=
      ElementaryPath.isRegular_iff_forall_fin.mp hreg j
    change D.Adj (appendageHomotopyFun (q j.castSucc)) (appendageHomotopyFun (q j.succ))
    cases hq with
    | left hp => exact hp j
    | right hp => exact (hwk1 (hp j)).resolve_left hne
    | @step m p hp i =>
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · have h0 : j.castSucc.1 ≤ i.1 := hlt.le; have h1 : j.succ.1 ≤ i.1 := hlt
        rw [ElementaryPath.cylStep_apply, ElementaryPath.cylStep_apply]
        simp only [h0, h1, ↓reduceIte]
        exact hp ⟨j.1, Nat.lt_of_succ_lt_succ (lt_of_le_of_lt h1 i.isLt)⟩
      · obtain rfl : j = i := Fin.ext heq
        rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self] at hne ⊢
        exact (hstep (p j)).resolve_left hne
      · have h0 : ¬ j.castSucc.1 ≤ i.1 := Nat.not_le.mpr hgt
        have h1 : ¬ j.succ.1 ≤ i.1 := Nat.not_le.mpr (Nat.lt_succ_of_lt hgt)
        let a : Fin m := ⟨j.1 - 1, by have := j.isLt; omega⟩
        have hc : p.cylStep i j.castSucc = (p a.castSucc, 1) := Prod.ext
          (congrArg p (Fin.ext (ite_eq_right_iff.mpr fun h ↦ (h0 h).elim)))
          (ite_eq_right_iff.mpr fun h ↦ (h0 h).elim)
        have hs : p.cylStep i j.succ = (p a.succ, 1) := Prod.ext
          (congrArg p (Fin.ext ((ite_eq_right_iff.mpr fun h ↦ (h1 h).elim).trans
            (by dsimp [a]; omega)))) (ite_eq_right_iff.mpr fun h ↦ (h1 h).elim)
        rw [hc, hs] at hne ⊢; exact (hwk1 (hp a)).resolve_left hne
  · exact .inl (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)
private lemma appendage_retract_id {t : ℝ} (ht : 1 ≤ t) :
    appendageInclHom ht ≫ appendageRetractHom ht = 𝟙 _ :=
  WkRPC.Hom.ext (funext appendageRetract_succ)
private lemma appendage_homotopic {t : ℝ} (ht : 1 ≤ t) :
    sysWkRPC.Homotopic (appendageRetractHom ht ≫ appendageInclHom ht) (𝟙 _) := by
  have h1 : sysWkRPC.OneStep (𝟙 _) (appendageRetractHom ht ≫ appendageInclHom ht) :=
    ⟨⟨appendageHomotopyFun, isWeakPathMorphism_appendageHomotopyFun ht⟩,
      WkRPC.Hom.ext (funext fun _ ↦ rfl), WkRPC.Hom.ext (funext fun _ ↦ rfl)⟩
  exact h1.homotopic.symm
/-- For `1 ≤ t`, `𝒜(SP(instabilityReciprocalWDgr)_t)` and `𝒜(SP(appendageWeightedDigraph)_t)` are
`sysWkRPC`-homotopy equivalent. -/
theorem sysWkRPC_objHomotopyEquiv_appendage_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    sysWkRPC.ObjHomotopyEquiv
      ((stDgrToWkDgr ⋙ allowedWkFunctor).obj
        (instabilityReciprocalWDgr.shortestPathFiltration.toStDgrDiagram.obj t))
      ((stDgrToWkDgr ⋙ allowedWkFunctor).obj
        (appendageWeightedDigraph.shortestPathFiltration.toStDgrDiagram.obj t)) :=
  ⟨appendageInclHom ht, appendageRetractHom ht, appendage_retract_id ht ▸ .refl _,
    appendage_homotopic ht⟩

section AppendageHomology
variable (𝔽 : Type v) [Field 𝔽]
theorem nnrealInterleavingDist_appendage_one : nnrealInterleavingDist
    (nnrealPersistentDFlHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 1)
    (nnrealPersistentDFlHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 1) = ⊤ := by
  refine nnrealInterleavingDist_eq_top_of_eventually_id_and_isZero (2 : ℝ≥0)
    (not_isZero_instabilityReciprocal_at_two 𝔽)
    (fun _ ht ↦ mono_instabilityReciprocal_from_two 𝔽 ht) fun t ht ↦ ?_
  change IsZero ((omegaChainComplex 𝔽
    (dFl (appendageWeightedDigraph.shortestPathDigraph (t : ℝ))).toPathComplex).homology 1)
  rw [appendageWeightedDigraph_shortestPathDigraph_of_two_le (by exact_mod_cast ht)]
  exact isZero_dFl_conedReciprocalDigraph_homology_one 𝔽
theorem realInterleavingDist_appendage_one : realInterleavingDist
    (persistentDFlHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 1)
    (persistentDFlHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 1) = ⊤ :=
  realInterleavingDist_eq_top_of_nnreal_eq_top (nnrealInterleavingDist_appendage_one 𝔽)
theorem nnrealInterleavingDist_appendage_graded : nnrealInterleavingDist
    (nnrealPersistentDFlGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
    (nnrealPersistentDFlGradedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration) = ⊤ :=
  top_unique (nnrealInterleavingDist_appendage_one 𝔽 ▸
    nnrealInterleavingDist_persistentDFlHomology_le_graded 𝔽 _ _ 1)
theorem realInterleavingDist_appendage_graded : realInterleavingDist
    (persistentDFlGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
    (persistentDFlGradedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration) = ⊤ :=
  top_unique (realInterleavingDist_appendage_one 𝔽 ▸
    realInterleavingDist_persistentDFlHomology_le_graded 𝔽 _ _ 1)
/-- Existence of finite weighted digraphs `G` and `G'` differing by a single appendage edge whose
persistent directed flag homology modules lie at infinite interleaving distance. -/
theorem exists_appendage_interleavingDist_eq_top :
    ∃ (G : WeightedDigraph (Fin 2)) (G' : WeightedDigraph (Fin 3)) (ι : Fin 2 → Fin 3),
      Function.Injective ι ∧ 0 ∉ Set.range ι ∧ 1 ∈ Set.range ι ∧
        (∀ x y : Fin 3, G'.digraph.Adj x y ↔
          (∃ u v : Fin 2, x = ι u ∧ y = ι v ∧ G.digraph.Adj u v) ∨ (x = 0 ∧ y = 1)) ∧
        (∀ u v (h : G.digraph.Adj u v) (h' : G'.digraph.Adj (ι u) (ι v)),
          G'.weight h' = G.weight h) ∧
        nnrealInterleavingDist (nnrealPersistentDFlHomology 𝔽 G.shortestPathFiltration 1)
          (nnrealPersistentDFlHomology 𝔽 G'.shortestPathFiltration 1) = ⊤ ∧
        realInterleavingDist (persistentDFlHomology 𝔽 G.shortestPathFiltration 1)
          (persistentDFlHomology 𝔽 G'.shortestPathFiltration 1) = ⊤ ∧
        nnrealInterleavingDist (nnrealPersistentDFlGradedHomology 𝔽 G.shortestPathFiltration)
          (nnrealPersistentDFlGradedHomology 𝔽 G'.shortestPathFiltration) = ⊤ ∧
        realInterleavingDist (persistentDFlGradedHomology 𝔽 G.shortestPathFiltration)
          (persistentDFlGradedHomology 𝔽 G'.shortestPathFiltration) = ⊤ :=
  ⟨instabilityReciprocalWDgr, appendageWeightedDigraph, Fin.succ, Fin.succ_injective _,
    fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi, ⟨0, rfl⟩, appendageWeightedDigraph_adj_iff,
    fun _ _ _ _ ↦ rfl, nnrealInterleavingDist_appendage_one 𝔽,
    realInterleavingDist_appendage_one 𝔽, nnrealInterleavingDist_appendage_graded 𝔽,
    realInterleavingDist_appendage_graded 𝔽⟩

private lemma isZero_persistentAllowed_of_bot {V : Type u} (F : DigraphFiltration V) (k : ℕ)
    {t : ℝ} (hbot : F.digraph t = ⊥) : IsZero ((persistentAllowedHomology 𝔽 F (k + 1)).obj t) := by
  change IsZero ((omegaChainComplex 𝔽 (allowedPathComplex (F.digraph t))).homology (k + 1))
  rw [hbot]; exact isZero_allowed_homology_succ_bot 𝔽 V k
private noncomputable def persistentAllowedHomologyAppendageSuccIso (k : ℕ) :
    persistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration (k + 1) ≅
      persistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration (k + 1) := by
  classical
  let Hk := pathHomologyFunctor.{0, v} 𝔽 (k + 1)
  let M := persistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration (k + 1)
  let N := persistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration (k + 1)
  have hZM : ∀ {t : ℝ}, ¬ 1 ≤ t → IsZero (M.obj t) := fun ht ↦ isZero_persistentAllowed_of_bot 𝔽 _ k
    (instabilityReciprocalWDgr_shortestPathDigraph_of_lt_one (lt_of_not_ge ht))
  have hZN : ∀ {t : ℝ}, ¬ 1 ≤ t → IsZero (N.obj t) := fun ht ↦ isZero_persistentAllowed_of_bot 𝔽 _ k
    (appendageWeightedDigraph_shortestPathDigraph_of_lt_one (lt_of_not_ge ht))
  let isoGe {t : ℝ} (ht : 1 ≤ t) : M.obj t ≅ N.obj t :=
    ⟨Hk.map (appendageInclHom ht), Hk.map (appendageRetractHom ht),
      (Hk.map_comp _ _).symm.trans
        ((congrArg Hk.map (appendage_retract_id ht)).trans (Hk.map_id _)),
      (Hk.map_comp _ _).symm.trans
        ((pathHomologyFunctor_map_eq_of_homotopic 𝔽 (appendage_homotopic ht) (k + 1)).trans
          (Hk.map_id _))⟩
  refine NatIso.ofComponents (fun t ↦ if ht : 1 ≤ t then isoGe ht else (hZM ht).iso (hZN ht))
    fun {s t} h ↦ ?_
  by_cases hs : 1 ≤ s
  · have ht : 1 ≤ t := hs.trans h.le; simp only [isoGe, hs, ht, ↓reduceDIte]
    change Hk.map _ ≫ Hk.map (appendageInclHom ht) = Hk.map (appendageInclHom hs) ≫ Hk.map _
    rw [← Hk.map_comp, ← Hk.map_comp]; rfl
  · exact (hZM hs).eq_of_src _ _
/-- In every positive degree `k + 1`, `realInterleavingDist = 0` on `H_{k+1} ∘ 𝒜`. -/
theorem realInterleavingDist_persistentAllowedHomology_appendage_succ (k : ℕ) :
    realInterleavingDist
      (persistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration (k + 1))
      (persistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration (k + 1)) = 0 :=
  realInterleavingDist_eq_zero_of_iso (persistentAllowedHomologyAppendageSuccIso 𝔽 k)
/-- Over `ℝ≥0`, `nnrealInterleavingDist = 0` on `H_{k+1} ∘ 𝒜` in every positive degree `k + 1`. -/
theorem nnrealInterleavingDist_persistentAllowedHomology_appendage_succ (k : ℕ) :
    nnrealInterleavingDist
      (nnrealPersistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration (k + 1))
      (nnrealPersistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration
        (k + 1)) = 0 :=
  le_zero_iff.mp <| (nnrealInterleavingDist_le_realInterleavingDist
    (persistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration (k + 1))
    (persistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration (k + 1))).trans_eq
    (realInterleavingDist_persistentAllowedHomology_appendage_succ 𝔽 k)

private lemma finrank_allowed_homology_zero_bot (V : Type u) [Fintype V] :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (allowedPathComplex (⊥ : Digraph V))).homology 0) =
      Fintype.card V := by
  have hbot : (⊥ : Digraph V).IsLoopless := fun _ h ↦ h
  have heq : Function.Bijective (⊥ : Digraph V).toWCC := by
    refine ⟨fun u v huv ↦ ?_, (⊥ : Digraph V).toWCC_surjective⟩
    rw [Digraph.toWCC_eq_iff_reachable] at huv; obtain ⟨w⟩ := huv
    cases w with | nil => rfl | cons hadj _ => rcases hadj.2 with h | h <;> cases h
  let e := Equiv.ofBijective _ heq
  let : Fintype (⊥ : Digraph V).WCC := Fintype.ofEquiv V e
  rw [(allowedHomologyZeroLinearEquivWCC 𝔽 (⊥ : Digraph V) hbot).finrank_eq,
    Module.finrank_finsupp_self]
  exact Fintype.card_congr e.symm

private lemma finrank_allowed_homology_zero_le_card {V : Type u} [Fintype V] (G : Digraph V)
    (hG : G.IsLoopless) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (allowedPathComplex G)).homology 0) ≤
      Fintype.card V := by
  classical
  have : Finite G.WCC := Finite.of_surjective _ G.toWCC_surjective
  let : Fintype G.WCC := Fintype.ofFinite G.WCC
  rw [(allowedHomologyZeroLinearEquivWCC 𝔽 G hG).finrank_eq, Module.finrank_finsupp_self]
  exact Fintype.card_le_of_surjective G.toWCC G.toWCC_surjective

/-- For `t < 1`, `𝒜(SP(instabilityReciprocalWDgr)_t)` and `𝒜(SP(appendageWeightedDigraph)_t)`
are not `sysWkRPC`-homotopy equivalent (`H_0` dimensions are `2` vs `3`). -/
theorem not_sysWkRPC_objHomotopyEquiv_appendage_of_lt_one {t : ℝ} (ht : t < 1) :
    ¬ sysWkRPC.ObjHomotopyEquiv
      ((stDgrToWkDgr ⋙ allowedWkFunctor).obj
        (instabilityReciprocalWDgr.shortestPathFiltration.toStDgrDiagram.obj t))
      ((stDgrToWkDgr ⋙ allowedWkFunctor).obj
        (appendageWeightedDigraph.shortestPathFiltration.toStDgrDiagram.obj t)) := by
  intro heq
  obtain ⟨e⟩ := pathHomologyFunctor_iso_of_objHomotopyEquiv ℚ heq 0
  have hrank := e.toLinearEquiv.finrank_eq
  change Module.finrank ℚ ((omegaChainComplex ℚ (allowedPathComplex
      (instabilityReciprocalWDgr.shortestPathDigraph t))).homology 0) =
    Module.finrank ℚ ((omegaChainComplex ℚ (allowedPathComplex
      (appendageWeightedDigraph.shortestPathDigraph t))).homology 0) at hrank
  rw [instabilityReciprocalWDgr_shortestPathDigraph_of_lt_one ht,
    appendageWeightedDigraph_shortestPathDigraph_of_lt_one ht,
    finrank_allowed_homology_zero_bot ℚ (Fin 2),
    finrank_allowed_homology_zero_bot ℚ (Fin 3)] at hrank
  norm_num at hrank

/-- Over `(ℝ, ≤)`, degree-`0` persistent allowed homology of `(G, G')` from Figure
`fig:instability_1` lies at infinite interleaving distance `⊤`. -/
theorem realInterleavingDist_persistentAllowedHomology_appendage_zero :
    realInterleavingDist
      (persistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 0)
      (persistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 0) = ⊤ := by
  let G := instabilityReciprocalWDgr; let G' := appendageWeightedDigraph
  refine realInterleavingDist_eq_top_of_nonpos_isIso_finrank_lt 𝔽 ?_ (fun t _ ↦ ?_) ?_
  · intro s t hst ht
    have heq := (appendageWeightedDigraph_shortestPathDigraph_of_lt_one
      ((hst.trans ht).trans_lt zero_lt_one)).trans
      (appendageWeightedDigraph_shortestPathDigraph_of_lt_one (ht.trans_lt zero_lt_one)).symm
    have : IsIso (G'.shortestPathFiltration.toStDgrDiagram.map (homOfLE hst)) :=
      G'.shortestPathFiltration.isIso_toStDgrDiagram_map_of_eq hst heq
    change IsIso ((stDgrToWkDgr ⋙ allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 0).map
      (G'.shortestPathFiltration.toStDgrDiagram.map (homOfLE hst)))
    infer_instance
  · have : Finite (G.shortestPathDigraph t).WCC :=
      Finite.of_surjective _ (G.shortestPathDigraph t).toWCC_surjective
    exact Module.Finite.equiv (allowedHomologyZeroLinearEquivWCC 𝔽 (G.shortestPathDigraph t)
      (G.isLoopless_shortestPathDigraph t)).symm
  · intro t ht
    change Module.finrank 𝔽 ((omegaChainComplex 𝔽
        (allowedPathComplex (G.shortestPathDigraph t))).homology 0) <
      Module.finrank 𝔽 ((omegaChainComplex 𝔽
        (allowedPathComplex (G'.shortestPathDigraph t))).homology 0)
    rw [instabilityReciprocalWDgr_shortestPathDigraph_of_lt_one (ht.trans_lt zero_lt_one),
      appendageWeightedDigraph_shortestPathDigraph_of_lt_one (ht.trans_lt zero_lt_one),
      finrank_allowed_homology_zero_bot 𝔽 (Fin 2),
      finrank_allowed_homology_zero_bot 𝔽 (Fin 3)]
    decide

/-- Over `(ℝ, ≤)`, graded persistent allowed homology `(H ∘ 𝒜)(SP(-))` of `(G, G')` from Figure
`fig:instability_1` lies at infinite interleaving distance `⊤`. -/
theorem realInterleavingDist_persistentAllowedGradedHomology_appendage :
    realInterleavingDist
      (persistentAllowedGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
      (persistentAllowedGradedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration) = ⊤ :=
  top_unique (realInterleavingDist_persistentAllowedHomology_appendage_zero 𝔽 ▸
    realInterleavingDist_persistentAllowedHomology_le_graded 𝔽 _ _ 0)

/-- Over `(ℝ≥0, ≤)`, degree-`0` persistent allowed homology of `(G, G')` has interleaving
distance at least `1 / 2`. -/
theorem one_half_le_nnrealInterleavingDist_persistentAllowedHomology_appendage_zero :
    (1 / 2 : ℝ≥0∞) ≤ nnrealInterleavingDist
      (nnrealPersistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 0)
      (nnrealPersistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 0) := by
  rw [nnrealInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  by_contra! hδ
  have hlt : δ < 2⁻¹ :=
    ENNReal.coe_lt_coe.mp (by simpa only [one_div, ENNReal.coe_inv_two] using hδ)
  have hltR : (δ : ℝ) < 1 / 2 := by
    have h1 := NNReal.coe_lt_coe.mpr hlt
    push_cast at h1; norm_num at h1; exact h1
  have h2δ : ((0 + δ + δ : ℝ≥0) : ℝ) < 1 := by
    simp only [zero_add, NNReal.coe_add]; linarith
  let M := nnrealPersistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 0
  let N := nnrealPersistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 0
  have heqN : appendageWeightedDigraph.shortestPathDigraph 0 =
      appendageWeightedDigraph.shortestPathDigraph ((0 + δ + δ : ℝ≥0) : ℝ) :=
    (appendageWeightedDigraph_shortestPathDigraph_of_lt_one zero_lt_one).trans
      (appendageWeightedDigraph_shortestPathDigraph_of_lt_one h2δ).symm
  have hle : (0 : ℝ≥0) ≤ 0 + δ + δ := zero_le
  have : IsIso (appendageWeightedDigraph.shortestPathFiltration.toStDgrDiagram.map
      (homOfLE (NNReal.coe_le_coe.mpr hle))) :=
    appendageWeightedDigraph.shortestPathFiltration.isIso_toStDgrDiagram_map_of_eq _ heqN
  have : IsIso (N.map (homOfLE hle)) := by
    change IsIso ((stDgrToWkDgr ⋙ allowedWkFunctor ⋙ pathHomologyFunctor 𝔽 0).map
      (appendageWeightedDigraph.shortestPathFiltration.toStDgrDiagram.map
        (homOfLE (NNReal.coe_le_coe.mpr hle))))
    infer_instance
  have hcomp : (inv (N.map (homOfLE hle)) ≫ I.ψ 0) ≫ I.φ (0 + δ) = 𝟙 _ := by
    have htri := I.ψ_φ 0
    dsimp [monotone_shift_nonneg] at htri
    rw [Category.assoc, htri, IsIso.inv_hom_id]
  have hsurj : Function.Surjective (I.φ (0 + δ)).hom := fun y ↦
    ⟨(inv (N.map (homOfLE hle)) ≫ I.ψ 0).hom y, congr($(hcomp) y)⟩
  have : Finite (instabilityReciprocalWDgr.shortestPathDigraph ((0 + δ : ℝ≥0) : ℝ)).WCC :=
    Finite.of_surjective _
      (instabilityReciprocalWDgr.shortestPathDigraph ((0 + δ : ℝ≥0) : ℝ)).toWCC_surjective
  have : Module.Finite 𝔽 (M.obj (0 + δ)) := Module.Finite.equiv
    (allowedHomologyZeroLinearEquivWCC 𝔽
      (instabilityReciprocalWDgr.shortestPathDigraph ((0 + δ : ℝ≥0) : ℝ))
      (instabilityReciprocalWDgr.isLoopless_shortestPathDigraph _)).symm
  have hle_rank : Module.finrank 𝔽 (N.obj (0 + δ + δ)) ≤ Module.finrank 𝔽 (M.obj (0 + δ)) := by
    rw [← finrank_top 𝔽 (N.obj (0 + δ + δ)), ← LinearMap.range_eq_top.mpr hsurj]
    exact LinearMap.finrank_range_le (I.φ (0 + δ)).hom
  have hN3 : Module.finrank 𝔽 (N.obj (0 + δ + δ)) = 3 := by
    change Module.finrank 𝔽 ((omegaChainComplex 𝔽 (allowedPathComplex
      (appendageWeightedDigraph.shortestPathDigraph ((0 + δ + δ : ℝ≥0) : ℝ)))).homology 0) = 3
    rw [appendageWeightedDigraph_shortestPathDigraph_of_lt_one h2δ,
      finrank_allowed_homology_zero_bot 𝔽 (Fin 3), Fintype.card_fin]
  have hM2 : Module.finrank 𝔽 (M.obj (0 + δ)) ≤ 2 :=
    (finrank_allowed_homology_zero_le_card 𝔽
      (instabilityReciprocalWDgr.shortestPathDigraph ((0 + δ : ℝ≥0) : ℝ))
      (instabilityReciprocalWDgr.isLoopless_shortestPathDigraph _)).trans_eq (Fintype.card_fin 2)
  omega

/-- Over `(ℝ≥0, ≤)`, degree-`0` persistent allowed homology of `(G, G')` does not admit a
`0`-interleaving (`d_I ≠ 0`). -/
theorem nnrealInterleavingDist_persistentAllowedHomology_appendage_zero_ne_zero :
    nnrealInterleavingDist
      (nnrealPersistentAllowedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration 0)
      (nnrealPersistentAllowedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration 0) ≠ 0 :=
  fun h0 ↦ by
    have hle := one_half_le_nnrealInterleavingDist_persistentAllowedHomology_appendage_zero 𝔽
    rw [h0] at hle
    exact absurd hle (not_le_of_gt (by
      simp only [one_div, ENNReal.inv_pos, ne_eq, ENNReal.ofNat_ne_top, not_false_eq_true]))

/-- Over `(ℝ≥0, ≤)`, graded persistent allowed homology `(H ∘ 𝒜)(SP(-))` of `(G, G')` has
interleaving distance at least `1 / 2`. -/
theorem one_half_le_nnrealInterleavingDist_persistentAllowedGradedHomology_appendage :
    (1 / 2 : ℝ≥0∞) ≤ nnrealInterleavingDist
      (nnrealPersistentAllowedGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
      (nnrealPersistentAllowedGradedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration) :=
  (one_half_le_nnrealInterleavingDist_persistentAllowedHomology_appendage_zero 𝔽).trans
    (nnrealInterleavingDist_persistentAllowedHomology_le_graded 𝔽 _ _ 0)

/-- Over `(ℝ≥0, ≤)`, graded persistent allowed homology `(H ∘ 𝒜)(SP(-))` of `(G, G')` does not
admit a `0`-interleaving (`d_I ≠ 0`). -/
theorem nnrealInterleavingDist_persistentAllowedGradedHomology_appendage_ne_zero :
    nnrealInterleavingDist
      (nnrealPersistentAllowedGradedHomology 𝔽 instabilityReciprocalWDgr.shortestPathFiltration)
      (nnrealPersistentAllowedGradedHomology 𝔽 appendageWeightedDigraph.shortestPathFiltration) ≠
      0 := by
  intro h0
  have hle := one_half_le_nnrealInterleavingDist_persistentAllowedGradedHomology_appendage 𝔽
  rw [h0] at hle
  exact absurd hle (not_le_of_gt (by
    simp only [one_div, ENNReal.inv_pos, ne_eq, ENNReal.ofNat_ne_top, not_false_eq_true]))
end AppendageHomology
end AppendageInstability
/-! ### Source counterexamples: Section 6.2 (`ms.tex` L2595) & Appendix B.1 (`ms.tex` L3143) -/
section SourceCounterexamples
/-- Single-edge weighted DAG `0 → 1` of weight `1` on `Fin 2`. -/
@[expose] def singleEdgeWDgr : WeightedDigraph (Fin 2) :=
  ⟨{ Adj x y := x = 0 ∧ y = 1 }, fun _ h ↦ Fin.zero_ne_one (h.1.symm.trans h.2),
    fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
@[simp] theorem singleEdgeWDgr_weight {x y : Fin 2} (h : singleEdgeWDgr.digraph.Adj x y) :
    singleEdgeWDgr.weight h = 1 := rfl
theorem isDAG_singleEdgeWDgr : singleEdgeWDgr.IsDAG := by
  have hlt : ∀ {u v : Fin 2}, TransGen singleEdgeWDgr.digraph.Adj u v → u.1 < v.1 := fun h ↦ by
    induction h with
    | single hadj => obtain ⟨rfl, rfl⟩ := hadj; exact Nat.zero_lt_one
    | tail _ hadj ih => obtain ⟨rfl, rfl⟩ := hadj; exact absurd ih (Nat.not_lt_zero _)
  exact fun v hvv ↦ Nat.lt_irrefl v.1 (hlt hvv)
/-- Midpoint subdivision `S(0, 1) = (1/2, 1/2)` of the unique edge of `singleEdgeWDgr`. -/
noncomputable def singleEdgeMidpointSubdiv : EdgeSubdivision singleEdgeWDgr Set.univ :=
  ⟨fun _ ↦ 1, fun _ ↦ midpointSimplexInterior⟩
/-- Explicit bijection between the subdivided vertices of `singleEdgeWDgr` and `Fin 3`. -/
def singleEdgeSubdivVertexEquivFinThree :
    SubdivVertex singleEdgeWDgr singleEdgeMidpointSubdiv ≃ Fin 3 where
  toFun | .inl 0 => 0 | .inl 1 => 1 | .inr _ => 2
  invFun
    | 0 => .inl 0 | 1 => .inl 1
    | 2 => .inr ⟨⟨⟨0, 1, ⟨rfl, rfl⟩⟩, trivial⟩, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv x := by
    rcases x with u | ⟨⟨⟨a, b, hab⟩, _⟩, ⟨iv, hi⟩⟩; · fin_cases u <;> rfl
    obtain rfl : iv = 0 := Nat.lt_one_iff.mp hi
    fin_cases a <;> fin_cases b <;>
      first | exact (Fin.zero_ne_one hab.2).elim | exact (Fin.zero_ne_one hab.1.symm).elim | rfl
  right_inv k := by fin_cases k <;> rfl
/-- Local `3`-element `Fintype` instance on the subdivided vertices of `singleEdgeWDgr`. -/
private noncomputable local instance instFintypeSingleEdgeSubdivVertex :
    Fintype (SubdivVertex singleEdgeWDgr singleEdgeMidpointSubdiv) :=
  Fintype.ofEquiv (Fin 3) singleEdgeSubdivVertexEquivFinThree.symm
/-- Subdividing the weighted DAG `singleEdgeWDgr` yields `realInterleavingDist = ⊤` in degree `0`
because the added interior vertex raises `finrank H_0` from `2` to `3` on `(-∞, 0]`. -/
theorem subdiv_dag_homologyZero_realInterleavingDist_eq_top (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist (persistentDFlHomology 𝔽 singleEdgeWDgr.shortestPathFiltration 0)
      (persistentDFlHomology 𝔽
        (singleEdgeWDgr.subdivide singleEdgeMidpointSubdiv).shortestPathFiltration 0) = ⊤ := by
  let G := singleEdgeWDgr; let G' := G.subdivide singleEdgeMidpointSubdiv
  refine realInterleavingDist_eq_top_of_nonpos_isIso_finrank_lt 𝔽 ?_ (fun t _ ↦ ?_) ?_
  · intro s t hst ht
    have heq := (G'.shortestPathDigraph_eq_bot_of_nonpos (hst.trans ht)).trans
      (G'.shortestPathDigraph_eq_bot_of_nonpos ht).symm
    have : IsIso (G'.shortestPathFiltration.toStDgrDiagram.map (homOfLE hst)) :=
      G'.shortestPathFiltration.isIso_toStDgrDiagram_map_of_eq hst heq
    change IsIso ((stDgrToTcDgr ⋙ dFlTcFunctor ⋙ tcOSCToWkRPC ⋙ pathHomologyFunctor 𝔽 0).map
      (G'.shortestPathFiltration.toStDgrDiagram.map (homOfLE hst)))
    infer_instance
  · have : Finite (G.shortestPathDigraph t).WCC :=
      Finite.of_surjective _ (G.shortestPathDigraph t).toWCC_surjective
    exact Module.Finite.equiv (dFlHomologyZeroLinearEquivWCC 𝔽 (G.shortestPathDigraph t)).symm
  · intro t ht
    have hcard := Fintype.card_congr singleEdgeSubdivVertexEquivFinThree
    change Module.finrank 𝔽 ((omegaChainComplex 𝔽
        (dFl (G.shortestPathDigraph t)).toPathComplex).homology 0) <
      Module.finrank 𝔽 ((omegaChainComplex 𝔽
        (dFl (G'.shortestPathDigraph t)).toPathComplex).homology 0)
    rw [G.shortestPathDigraph_eq_bot_of_nonpos ht, G'.shortestPathDigraph_eq_bot_of_nonpos ht,
      finrank_dFl_homology_zero_bot 𝔽 (Fin 2), finrank_dFl_homology_zero_bot 𝔽 _, hcard]; decide
theorem subdiv_dag_gradedHomology_realInterleavingDist_eq_top (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist (persistentDFlGradedHomology 𝔽 singleEdgeWDgr.shortestPathFiltration)
      (persistentDFlGradedHomology 𝔽
        (singleEdgeWDgr.subdivide singleEdgeMidpointSubdiv).shortestPathFiltration) = ⊤ :=
  top_unique (subdiv_dag_homologyZero_realInterleavingDist_eq_top 𝔽 ▸
    realInterleavingDist_persistentDFlHomology_le_graded 𝔽 _ _ 0)
/-- Infinite-vertex weighted digraph on `ℕ` with `2`-step paths `0 → (n + 2) → 1` of total weight
`1 + 1 / (n + 1)` whose infimum shortest-path distance `d(0, 1) = 1` is unattained. -/
noncomputable def infUnattainedWDgr : WeightedDigraph ℕ where
  digraph := { Adj u v := (u = 0 ∧ 2 ≤ v) ∨ (2 ≤ u ∧ v = 1) }
  isLoopless u h := by omega
  weight {u _} _ := if u = 0 then 1 / 2 else 1 / 2 + 1 / ((u - 1 : ℕ) : ℝ)
  weight_pos {u _} h := by
    split_ifs with hu; · norm_num
    rcases h with ⟨rfl, _⟩ | ⟨_, _⟩; · exact (hu rfl).elim
    have : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
@[simp] private lemma infUnattainedWDgr_weight {u v : ℕ}
    (h : infUnattainedWDgr.digraph.Adj u v) :
    infUnattainedWDgr.weight h = if u = 0 then 1 / 2 else 1 / 2 + 1 / ((u - 1 : ℕ) : ℝ) := rfl
private lemma singleEdgeWDgr_walk_to_zero_aux {u w : Fin 2}
    (p : WeightedWalk singleEdgeWDgr u w) (hw : w = 0) : u = 0 := by
  induction p with
  | nil => exact hw
  | cons h _ ih => exact (Fin.zero_ne_one.symm (h.2.symm.trans (ih hw))).elim
private lemma singleEdgeWDgr_shortestPathDist_zero_one :
    singleEdgeWDgr.shortestPathDist 0 1 = 1 := by
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · have hadj : singleEdgeWDgr.digraph.Adj 0 1 := ⟨rfl, rfl⟩
    simpa [WeightedWalk.length_single] using
      singleEdgeWDgr.shortestPathDist_le_of_walk (WeightedWalk.single hadj)
  · cases p with | @cons _ w _ h q =>
      have hw : w = 1 := h.2; subst hw; cases q with
      | nil => simp
      | cons h' _ => exact (Fin.zero_ne_one h'.1.symm).elim
private lemma infUnattainedWDgr_shortestPathDist_zero_one_le_one :
    infUnattainedWDgr.shortestPathDist 0 1 ≤ 1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have h0w : infUnattainedWDgr.digraph.Adj 0 (n + 2) := .inl ⟨rfl, by omega⟩
  have hw1 : infUnattainedWDgr.digraph.Adj (n + 2) 1 := .inr ⟨by omega, rfl⟩
  let p : WeightedWalk infUnattainedWDgr 0 1 := WeightedWalk.cons h0w (WeightedWalk.single hw1)
  have hp : p.length = 1 + 1 / ((n : ℝ) + 1) := by
    have hsub : ((n + 2 - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
    rw [WeightedWalk.length_cons, WeightedWalk.length_single, infUnattainedWDgr_weight,
      infUnattainedWDgr_weight, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      ite_eq_right_iff.mpr fun h ↦ by omega, hsub]; ring
  have hle1 : ENNReal.ofReal p.length ≤ ENNReal.ofReal (1 + (ε : ℝ)) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact (infUnattainedWDgr.shortestPathDist_le_of_walk p).trans (hle1.trans_eq (by
    rw [ENNReal.ofReal_add zero_le_one ε.coe_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_coe_nnreal]))
private lemma not_infUnattainedWDgr_shortestPathDigraph_one_adj_zero_one :
    ¬ (infUnattainedWDgr.shortestPathDigraph 1).Adj 0 1 := by
  rintro ⟨_, p, hp⟩; cases p with | @cons _ w _ h₁ q =>
    have hw2 : 2 ≤ w := (h₁.resolve_right fun ⟨h2, _⟩ ↦ by omega).2
    cases q with
    | nil => omega
    | @cons _ _ _ h₂ r =>
      have hw_ne : w ≠ 0 := by omega
      have hpos : (0 : ℝ) < 1 / ((w - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      rw [WeightedWalk.length_cons, WeightedWalk.length_cons,
        show infUnattainedWDgr.weight h₁ = 1 / 2 by simp,
        show infUnattainedWDgr.weight h₂ = 1 / 2 + 1 / ((w - 1 : ℕ) : ℝ) by simp [hw_ne]] at hp
      linarith [r.length_nonneg]
/-- Existence of weighted digraphs `G` (on `Fin 2`) and `H` (on `ℕ`) and a contraction
`f : Fin 2 → ℕ` failing to induce a weak digraph map `SP(G)_1 → SP(H)_1`. -/
theorem exists_isContraction_not_isWeakDigraphMap_shortestPathDigraph :
    ∃ (G : WeightedDigraph (Fin 2)) (H : WeightedDigraph ℕ) (f : Fin 2 → ℕ),
      IsContraction G H f ∧
        ¬ IsWeakDigraphMap (G.shortestPathDigraph 1) (H.shortestPathDigraph 1) f := by
  refine ⟨singleEdgeWDgr, infUnattainedWDgr, Fin.val, fun i j ↦ ?_, fun hwk ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp
    · simp
    · exact infUnattainedWDgr_shortestPathDist_zero_one_le_one.trans_eq
        singleEdgeWDgr_shortestPathDist_zero_one.symm
    · have htop : singleEdgeWDgr.shortestPathDist 1 0 = ⊤ := eq_top_iff.mpr
        (le_iInf fun p ↦ absurd (singleEdgeWDgr_walk_to_zero_aux p rfl) Fin.zero_ne_one.symm)
      rw [htop]; exact le_top
    · simp
  · have h01 : singleEdgeWDgr.digraph.Adj 0 1 := ⟨rfl, rfl⟩
    have hadj : (singleEdgeWDgr.shortestPathDigraph 1).Adj 0 1 :=
      ⟨Fin.zero_ne_one, WeightedWalk.single h01, by rw [WeightedWalk.length_single]; rfl⟩
    exact (hwk hadj).elim (fun h ↦ absurd h (by decide))
      not_infUnattainedWDgr_shortestPathDigraph_one_adj_zero_one
end SourceCounterexamples
end Papers.arxiv_2411_04572
