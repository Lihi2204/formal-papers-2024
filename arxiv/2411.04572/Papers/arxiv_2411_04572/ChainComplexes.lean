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

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Isomorphisms
public import Papers.arxiv_2411_04572.PathCategories

/-!
# Regular Path Chain Complexes and Path Homology Functors

Free `𝔽`-vector spaces of elementary, regular, irregular, and allowed paths (`Λ_k`, `ℛ_k`, `ℐ_k`,
`C_k(P)`), their direct-sum decomposition, non-regular and regular boundary operators, the regular
path chain complex `Ω(P)` and induced functors on `WkRPC` and `WkPathC`, the non-regular chain
complex functor on `StPathC`, and the canonical simplex basis of `Ω(K)` on ordered simplicial
complexes, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_04572.allPathSpace`, `Papers.arxiv_2411_04572.pathBasis`,
  `Papers.arxiv_2411_04572.regPathSubmodule`, `Papers.arxiv_2411_04572.irregPathSubmodule`,
  `Papers.arxiv_2411_04572.allowedSubmodule`, `Papers.arxiv_2411_04572.regProj`,
  `Papers.arxiv_2411_04572.quotIrregEquivReg`.
- `Papers.arxiv_2411_04572.nonRegBoundary`, `Papers.arxiv_2411_04572.quotNonRegBoundary`,
  `Papers.arxiv_2411_04572.regBoundary`.
- `Papers.arxiv_2411_04572.omegaSubmodule`, `Papers.arxiv_2411_04572.omegaBoundary`,
  `Papers.arxiv_2411_04572.omegaChainComplex`, `Papers.arxiv_2411_04572.regPushforward`,
  `Papers.arxiv_2411_04572.omegaFunctor`, `Papers.arxiv_2411_04572.wkPathCOmegaFunctor`,
  `Papers.arxiv_2411_04572.pathHomologyFunctor`,
  `Papers.arxiv_2411_04572.wkPathCHomologyFunctor`,
  `Papers.arxiv_2411_04572.gradedPathHomologyFunctor`,
  `Papers.arxiv_2411_04572.wkPathCGradedHomologyFunctor`.
- `Papers.arxiv_2411_04572.nonRegOmegaSubmodule`,
  `Papers.arxiv_2411_04572.nonRegOmegaChainComplex`,
  `Papers.arxiv_2411_04572.nonRegOmegaFunctor`,
  `Papers.arxiv_2411_04572.exists_same_regularize_ne_nonRegOmegaSubmodule`.
- `Papers.arxiv_2411_04572.omegaSubmodule_toPathComplex`,
  `Papers.arxiv_2411_04572.regBoundary_single_of_mem_simplices`,
  `Papers.arxiv_2411_04572.oscOmegaEquiv`, `Papers.arxiv_2411_04572.oscOmegaBasis`,
  `Papers.arxiv_2411_04572.omegaBoundary_oscOmegaBasis`.

## Source correspondence

- `arXiv:2411.04572v1`, Section 2.3 (Eq. (2.8), Lemma 2.24, Eq. (2.11)).
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u v w

/-! ### Free `𝔽`-vector spaces on elementary paths -/

/-- The free `𝔽`-vector space `Λ_k(V)` spanned by all elementary `k`-paths on `V`. -/
abbrev allPathSpace (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) : Type (max u v) :=
  ElementaryPath V k →₀ 𝔽

/-- Standard basis generator in `Λ_k(V)` corresponding to an elementary `k`-path `p`. -/
@[expose] noncomputable def pathBasis (𝔽 : Type v) [Field 𝔽] {V : Type u} {k : ℕ}
    (p : ElementaryPath V k) : ElementaryPath V k →₀ 𝔽 :=
  Finsupp.single p 1

lemma pathBasis_def (𝔽 : Type v) [Field 𝔽] {V : Type u} {k : ℕ} (p : ElementaryPath V k) :
    pathBasis 𝔽 p = Finsupp.single p 1 := rfl

/-- Subspace `ℛ_k(V) ⊆ Λ_k(V)` spanned by all regular elementary `k`-paths on `V`. -/
@[expose] noncomputable def regPathSubmodule (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) :
    Submodule 𝔽 (ElementaryPath V k →₀ 𝔽) :=
  Finsupp.supported 𝔽 𝔽 {p : ElementaryPath V k | p.IsRegular}

/-- Subspace `ℐ_k(V) ⊆ Λ_k(V)` spanned by all irregular elementary `k`-paths on `V`. -/
@[expose] noncomputable def irregPathSubmodule (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) :
    Submodule 𝔽 (ElementaryPath V k →₀ 𝔽) :=
  Finsupp.supported 𝔽 𝔽 {p : ElementaryPath V k | p.IsIrregular}

/-- Subspace `C_k(P) ⊆ Λ_k(V)` spanned by the elementary `k`-paths belonging to `P`. -/
@[expose] noncomputable def allowedSubmodule (𝔽 : Type v) [Field 𝔽] {V : Type u}
    (P : PathComplex V) (k : ℕ) : Submodule 𝔽 (ElementaryPath V k →₀ 𝔽) :=
  Finsupp.supported 𝔽 𝔽 (P.paths k)

section PathSpaces
variable (𝔽 : Type v) [Field 𝔽] {V : Type u}

lemma mem_regPathSubmodule_iff {k : ℕ} {x : ElementaryPath V k →₀ 𝔽} :
    x ∈ regPathSubmodule 𝔽 V k ↔ ∀ p : ElementaryPath V k, ¬ p.IsRegular → x p = 0 :=
  Finsupp.mem_supported' 𝔽 x
lemma mem_irregPathSubmodule_iff {k : ℕ} {x : ElementaryPath V k →₀ 𝔽} :
    x ∈ irregPathSubmodule 𝔽 V k ↔ ∀ p : ElementaryPath V k, ¬ p.IsIrregular → x p = 0 :=
  Finsupp.mem_supported' 𝔽 x
lemma mem_allowedSubmodule_iff {P : PathComplex V} {k : ℕ} {x : ElementaryPath V k →₀ 𝔽} :
    x ∈ allowedSubmodule 𝔽 P k ↔ ∀ p : ElementaryPath V k, p ∉ P.paths k → x p = 0 :=
  Finsupp.mem_supported' 𝔽 x

lemma single_mem_regPathSubmodule {k : ℕ} {p : ElementaryPath V k} (hp : p.IsRegular) (c : 𝔽) :
    Finsupp.single p c ∈ regPathSubmodule 𝔽 V k := Finsupp.single_mem_supported 𝔽 c hp
lemma single_mem_irregPathSubmodule {k : ℕ} {p : ElementaryPath V k} (hp : p.IsIrregular)
    (c : 𝔽) : Finsupp.single p c ∈ irregPathSubmodule 𝔽 V k :=
  Finsupp.single_mem_supported 𝔽 c hp
lemma single_mem_allowedSubmodule {P : PathComplex V} {k : ℕ} {p : ElementaryPath V k}
    (hp : p ∈ P.paths k) (c : 𝔽) : Finsupp.single p c ∈ allowedSubmodule 𝔽 P k :=
  Finsupp.single_mem_supported 𝔽 c hp
private lemma finsupp_lhom_ext_one {α M : Type*} [AddCommGroup M] [Module 𝔽 M]
    {f g : (α →₀ 𝔽) →ₗ[𝔽] M} (h : ∀ a : α, f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f = g := Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (h a)

/-- Direct-sum decomposition `Λ_k(V) = ℛ_k(V) ⊕ ℐ_k(V)`. -/
theorem isCompl_regPathSubmodule_irregPathSubmodule (V : Type u) (k : ℕ) :
    IsCompl (regPathSubmodule 𝔽 V k) (irregPathSubmodule 𝔽 V k) := by
  refine ⟨Finsupp.disjoint_supported_supported ?_, Finsupp.codisjoint_supported_supported ?_⟩
  · exact Set.disjoint_left.mpr fun _ hreg hirr ↦
      ElementaryPath.not_isRegular_iff_isIrregular.mpr hirr hreg
  · rw [codisjoint_iff]; ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.top_eq_univ, Set.mem_univ, iff_true]
    rw [← ElementaryPath.not_isRegular_iff_isIrregular]; exact Classical.em p.IsRegular

/-- Linear projection `Λ_k(V) →ₗ[𝔽] Λ_k(V)` retaining regular basis paths and annihilating
irregular basis paths. -/
@[expose] noncomputable def regProj (V : Type u) (k : ℕ) :
    (ElementaryPath V k →₀ 𝔽) →ₗ[𝔽] (ElementaryPath V k →₀ 𝔽) :=
  Finsupp.lsum 𝔽 fun p : ElementaryPath V k ↦
    have := Classical.propDecidable p.IsRegular
    if p.IsRegular then Finsupp.lsingle p else 0

@[simp] lemma regProj_single_of_isRegular {k : ℕ} {p : ElementaryPath V k}
    (hp : p.IsRegular) (c : 𝔽) :
    regProj 𝔽 V k (Finsupp.single p c) = Finsupp.single p c := by simp [regProj, hp]
@[simp] lemma regProj_single_of_isIrregular {k : ℕ} {p : ElementaryPath V k}
    (hp : p.IsIrregular) (c : 𝔽) : regProj 𝔽 V k (Finsupp.single p c) = 0 := by
  simp [regProj, ElementaryPath.not_isRegular_iff_isIrregular.mpr hp]

lemma regProj_apply {k : ℕ} (x : ElementaryPath V k →₀ 𝔽) (p : ElementaryPath V k)
    [Decidable p.IsRegular] : regProj 𝔽 V k x p = if p.IsRegular then x p else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hy hz => simp [hy, hz]; split_ifs <;> simp
  | single q c =>
    by_cases hq : q.IsRegular
    · rw [regProj_single_of_isRegular 𝔽 hq]; split_ifs with hp
      · rfl
      · exact Finsupp.single_eq_of_ne fun h : p = q ↦ hp (h ▸ hq)
    · rw [regProj_single_of_isIrregular 𝔽 (ElementaryPath.not_isRegular_iff_isIrregular.mp hq),
        Finsupp.zero_apply]; split_ifs with hp
      · exact (Finsupp.single_eq_of_ne fun h : p = q ↦ hq (h ▸ hp)).symm
      · rfl

@[simp] lemma regProj_comp_regProj (V : Type u) (k : ℕ) :
    (regProj 𝔽 V k).comp (regProj 𝔽 V k) = regProj 𝔽 V k := by
  refine finsupp_lhom_ext_one 𝔽 fun p ↦ ?_
  by_cases hp : p.IsRegular
  · simp [hp]
  · simp [ElementaryPath.not_isRegular_iff_isIrregular.mp hp]

lemma regProj_mem_regPathSubmodule {k : ℕ} (x : ElementaryPath V k →₀ 𝔽) :
    regProj 𝔽 V k x ∈ regPathSubmodule 𝔽 V k :=
  (mem_regPathSubmodule_iff 𝔽).mpr fun p hp ↦ by
    classical rw [regProj_apply, ite_eq_right hp]

lemma regProj_eq_self_of_mem {k : ℕ} {x : ElementaryPath V k →₀ 𝔽}
    (hx : x ∈ regPathSubmodule 𝔽 V k) : regProj 𝔽 V k x = x := by
  ext p; classical rw [regProj_apply]; split_ifs with hp
  · rfl
  · exact ((mem_regPathSubmodule_iff 𝔽).mp hx p hp).symm

lemma regProj_eq_zero_of_mem {k : ℕ} {x : ElementaryPath V k →₀ 𝔽}
    (hx : x ∈ irregPathSubmodule 𝔽 V k) : regProj 𝔽 V k x = 0 := by
  ext p; classical rw [regProj_apply, Finsupp.zero_apply]; split_ifs with hp
  · exact (mem_irregPathSubmodule_iff 𝔽).mp hx p
      (ElementaryPath.not_isIrregular_iff_isRegular.mpr hp)
  · rfl

/-- The kernel of `regProj 𝔽 V k` is `ℐ_k(V)`. -/
@[simp] theorem ker_regProj (V : Type u) (k : ℕ) :
    LinearMap.ker (regProj 𝔽 V k) = irregPathSubmodule 𝔽 V k := by
  ext x; simp only [LinearMap.mem_ker, mem_irregPathSubmodule_iff,
    ElementaryPath.not_isIrregular_iff_isRegular]
  refine ⟨fun hx p hp ↦ ?_, fun hx ↦ regProj_eq_zero_of_mem 𝔽 ?_⟩
  · classical simpa [regProj_apply, hp] using congrArg (· p) hx
  · rw [mem_irregPathSubmodule_iff]; simpa [ElementaryPath.not_isIrregular_iff_isRegular] using hx

/-- The range of `regProj 𝔽 V k` is `ℛ_k(V)`. -/
@[simp] theorem range_regProj (V : Type u) (k : ℕ) :
    LinearMap.range (regProj 𝔽 V k) = regPathSubmodule 𝔽 V k := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ regProj_mem_regPathSubmodule 𝔽 y,
    fun hx ↦ ⟨x, regProj_eq_self_of_mem 𝔽 hx⟩⟩

/-- Canonical quotient isomorphism `(Λ_k(V) ⧸ ℐ_k(V)) ≃ₗ[𝔽] ℛ_k(V)` induced by `regProj`. -/
@[expose] noncomputable def quotIrregEquivReg (V : Type u) (k : ℕ) :
    ((ElementaryPath V k →₀ 𝔽) ⧸ irregPathSubmodule 𝔽 V k) ≃ₗ[𝔽] regPathSubmodule 𝔽 V k :=
  ((Submodule.quotEquivOfEq _ _ (ker_regProj 𝔽 V k).symm).trans
    (regProj 𝔽 V k).quotKerEquivRange).trans (LinearEquiv.ofEq _ _ (range_regProj 𝔽 V k))

@[simp] lemma quotIrregEquivReg_apply_mk (V : Type u) (k : ℕ) (x : ElementaryPath V k →₀ 𝔽) :
    (quotIrregEquivReg 𝔽 V k (Submodule.Quotient.mk x) : ElementaryPath V k →₀ 𝔽) =
      regProj 𝔽 V k x := rfl

/-- For a regular path complex `P`, `C_k(P) ⊆ ℛ_k(V)`. -/
theorem allowedSubmodule_le_regPathSubmodule {P : PathComplex V} (hP : P.IsRegular) (k : ℕ) :
    allowedSubmodule 𝔽 P k ≤ regPathSubmodule 𝔽 V k :=
  Finsupp.supported_mono fun _ hp ↦ hP hp

end PathSpaces

/-! ### Non-regular and regular boundary operators -/

/-- Non-regular alternating vertex-deletion boundary
`∂^{nreg}_{k+1} : Λ_{k+1}(V) →ₗ[𝔽] Λ_k(V)`. -/
@[expose] noncomputable def nonRegBoundary (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) :
    (ElementaryPath V (k + 1) →₀ 𝔽) →ₗ[𝔽] (ElementaryPath V k →₀ 𝔽) :=
  Finsupp.lsum 𝔽 fun p : ElementaryPath V (k + 1) ↦
    ∑ i : Fin (k + 2), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.lsingle (p.deleteVertex i)

section Boundary

variable (𝔽 : Type v) [Field 𝔽]

@[simp] lemma nonRegBoundary_single_one {V : Type u} {k : ℕ} (p : ElementaryPath V (k + 1)) :
    nonRegBoundary 𝔽 V k (Finsupp.single p 1) =
      ∑ i : Fin (k + 2), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.single (p.deleteVertex i) 1 := by
  simp [nonRegBoundary]

private lemma deleteVertex_deleteVertex_of_le {V : Type u} {k : ℕ}
    (p : ElementaryPath V (k + 2)) {i : Fin (k + 3)} {j : Fin (k + 2)} (hij : i.1 ≤ j.1) :
    (p.deleteVertex ⟨j.1 + 1, by omega⟩).deleteVertex ⟨i.1, by omega⟩ =
      (p.deleteVertex i).deleteVertex j := by
  ext m; simp only [ElementaryPath.deleteVertex_apply]
  refine congrArg p (Fin.ext ?_)
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> dsimp at * <;> omega

/-- The square of the non-regular boundary operator vanishes: `∂^{nreg} ∘ ∂^{nreg} = 0`. -/
@[simp] theorem nonRegBoundary_comp_nonRegBoundary (V : Type u) (k : ℕ) :
    (nonRegBoundary 𝔽 V k).comp (nonRegBoundary 𝔽 V (k + 1)) = 0 := by
  refine finsupp_lhom_ext_one 𝔽 fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, nonRegBoundary_single_one,
    map_sum, map_smul, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  let term : Fin ((k + 1) + 2) × Fin (k + 2) → (ElementaryPath V k →₀ 𝔽) := fun x ↦
    ((-1 : 𝔽) ^ (x.1 : ℕ) * (-1 : 𝔽) ^ (x.2 : ℕ)) •
      Finsupp.single ((p.deleteVertex x.1).deleteVertex x.2) 1
  change ∑ x ∈ (Finset.univ : Finset (Fin ((k + 1) + 2) × Fin (k + 2))), term x = 0
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin ((k + 1) + 2) × Fin (k + 2)))) (p := fun x ↦ x.1.1 ≤ x.2.1)]
  have hbij : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ x.1.1 ≤ x.2.1), term x =
      ∑ y ∈ Finset.univ.filter (fun y ↦ y.1.1 ≤ y.2.1), (-term y) := by
    refine Finset.sum_bij (fun x _ ↦ (⟨x.2.1, by omega⟩, ⟨x.1.1 - 1, by omega⟩))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have h1 := congrArg (fun q ↦ q.1.1) h; have h2 := congrArg (fun q ↦ q.2.1) h
      dsimp at h1 h2; ext <;> omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨(⟨y.2.1 + 1, by omega⟩, ⟨y.1.1, by omega⟩),
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext <;> rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hdel := deleteVertex_deleteVertex_of_le p (i := ⟨x.2.1, by omega⟩)
        (j := ⟨x.1.1 - 1, by omega⟩) (by dsimp; omega)
      have h1 : (⟨x.1.1 - 1 + 1, by omega⟩ : Fin ((k + 1) + 2)) = x.1 := Fin.ext (by dsimp; omega)
      rw [h1] at hdel
      simp only [term, ← pow_add, ← hdel, ← neg_smul]; congr 1
      rw [show x.1.1 + x.2.1 = (x.2.1 + (x.1.1 - 1)) + 1 by omega, pow_succ]; ring
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Irregular chains are preserved: `∂^{nreg}_{k+1}(ℐ_{k+1}(V)) ⊆ ℐ_k(V)`. -/
theorem nonRegBoundary_mem_irregPathSubmodule {V : Type u} {k : ℕ}
    {x : ElementaryPath V (k + 1) →₀ 𝔽} (hx : x ∈ irregPathSubmodule 𝔽 V (k + 1)) :
    nonRegBoundary 𝔽 V k x ∈ irregPathSubmodule 𝔽 V k := by
  rw [irregPathSubmodule, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | mem _ hy =>
    rcases hy with ⟨p, ⟨i, hi, hp⟩, rfl⟩; rw [nonRegBoundary_single_one]
    let i₀ : Fin (k + 2) := ⟨i, by omega⟩; let i₁ : Fin (k + 2) := ⟨i + 1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hdel_eq : p.deleteVertex i₀ = p.deleteVertex i₁ := by
      ext m; simp only [ElementaryPath.deleteVertex_apply, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exfalso; dsimp [i₀, i₁] at h₁ h₂; omega
      · have hmi : m.1 = i := by dsimp [i₀, i₁] at h₁ h₂; omega
        rw [show m.succ = ⟨i + 1, by omega⟩ from Fin.ext (by simp [hmi]),
          show m.castSucc = ⟨i, by omega⟩ from Fin.ext (by simp [hmi])]; exact hp.symm
      · rfl
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (k + 2)))) (p := fun j ↦ j = i₀ ∨ j = i₁)]
    have hcancel : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) ↦ j = i₀ ∨ j = i₁),
        (-1 : 𝔽) ^ (j : ℕ) • Finsupp.single (p.deleteVertex j) (1 : 𝔽) = 0 := by
      rw [show Finset.univ.filter (fun j : Fin (k + 2) ↦ j = i₀ ∨ j = i₁) = {i₀, i₁}
          by ext j; simp, Finset.sum_pair hi01, hdel_eq, ← add_smul,
        show (-1 : 𝔽) ^ (i₀ : ℕ) + (-1 : 𝔽) ^ (i₁ : ℕ) = 0 by
          change (-1 : 𝔽) ^ i + (-1 : 𝔽) ^ (i + 1) = 0; rw [pow_succ]; ring, zero_smul]
    rw [hcancel, zero_add]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (single_mem_irregPathSubmodule 𝔽 ?_ 1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
    have hj0 : j.1 ≠ i := fun h ↦ hj.1 (Fin.ext h)
    have hj1 : j.1 ≠ i + 1 := fun h ↦ hj.2 (Fin.ext h)
    rcases lt_or_gt_of_ne hj0 with hlt | hgt
    · refine ⟨i - 1, by omega, ?_⟩
      simp only [ElementaryPath.deleteVertex_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      rw [ite_eq_right (by omega : ¬ (i - 1 < j.1)),
        ite_eq_right (by omega : ¬ (i - 1 + 1 < j.1)),
        show (⟨i - 1, by omega⟩ : Fin (k + 1)).succ = ⟨i, by omega⟩ from Fin.ext (by simp; omega),
        show (⟨i - 1 + 1, by omega⟩ : Fin (k + 1)).succ = ⟨i + 1, by omega⟩ from
          Fin.ext (by simp; omega)]; exact hp
    · refine ⟨i, by omega, ?_⟩
      simp only [ElementaryPath.deleteVertex_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      rw [ite_eq_left (by omega : i < j.1), ite_eq_left (by omega : i + 1 < j.1)]; exact hp

/-- Quotient boundary map `(Λ_{k+1}(V) ⧸ ℐ_{k+1}(V)) →ₗ[𝔽] (Λ_k(V) ⧸ ℐ_k(V))`. -/
@[expose] noncomputable def quotNonRegBoundary (V : Type u) (k : ℕ) :
    ((ElementaryPath V (k + 1) →₀ 𝔽) ⧸ irregPathSubmodule 𝔽 V (k + 1)) →ₗ[𝔽]
      ((ElementaryPath V k →₀ 𝔽) ⧸ irregPathSubmodule 𝔽 V k) :=
  Submodule.mapQ (irregPathSubmodule 𝔽 V (k + 1)) (irregPathSubmodule 𝔽 V k)
    (nonRegBoundary 𝔽 V k) fun _ hx ↦ nonRegBoundary_mem_irregPathSubmodule 𝔽 hx

/-- Regular boundary operator `∂_{k+1} = regProj ∘ ∂^{nreg}_{k+1} : Λ_{k+1}(V) →ₗ[𝔽] Λ_k(V)`. -/
@[expose] noncomputable def regBoundary (V : Type u) (k : ℕ) :
    (ElementaryPath V (k + 1) →₀ 𝔽) →ₗ[𝔽] (ElementaryPath V k →₀ 𝔽) :=
  (regProj 𝔽 V k).comp (nonRegBoundary 𝔽 V k)
lemma regBoundary_apply {V : Type u} {k : ℕ} (x : ElementaryPath V (k + 1) →₀ 𝔽) :
    regBoundary 𝔽 V k x = regProj 𝔽 V k (nonRegBoundary 𝔽 V k x) := rfl
lemma regBoundary_mem_regPathSubmodule {V : Type u} {k : ℕ} (x : ElementaryPath V (k + 1) →₀ 𝔽) :
    regBoundary 𝔽 V k x ∈ regPathSubmodule 𝔽 V k := regProj_mem_regPathSubmodule 𝔽 _

/-- Compatibility of `regBoundary` with the quotient boundary operator on `Λ / ℐ`. -/
@[simp] theorem quotIrregEquivReg_quotNonRegBoundary (V : Type u) (k : ℕ)
    (x : ElementaryPath V (k + 1) →₀ 𝔽) :
    (quotIrregEquivReg 𝔽 V k (quotNonRegBoundary 𝔽 V k (Submodule.Quotient.mk x)) :
        ElementaryPath V k →₀ 𝔽) = regBoundary 𝔽 V k x := rfl

/-- Precomposing `regBoundary` with `regProj` gives `regProj ∘ ∂^{nreg} ∘ regProj = ∂`. -/
@[simp] theorem regProj_comp_nonRegBoundary_comp_regProj (V : Type u) (k : ℕ) :
    (regProj 𝔽 V k).comp ((nonRegBoundary 𝔽 V k).comp (regProj 𝔽 V (k + 1))) =
      regBoundary 𝔽 V k := by
  refine finsupp_lhom_ext_one 𝔽 fun p ↦ ?_
  by_cases hp : p.IsRegular
  · simp [regBoundary, hp]
  · have hpi := ElementaryPath.not_isRegular_iff_isIrregular.mp hp
    simp only [LinearMap.comp_apply, regProj_single_of_isIrregular 𝔽 hpi, map_zero,
      regBoundary_apply]
    exact (regProj_eq_zero_of_mem 𝔽
      (nonRegBoundary_mem_irregPathSubmodule 𝔽 (single_mem_irregPathSubmodule 𝔽 hpi 1))).symm

/-- The square of the regular boundary operator vanishes: `∂ ∘ ∂ = 0`. -/
@[simp] theorem regBoundary_comp_regBoundary (V : Type u) (k : ℕ) :
    (regBoundary 𝔽 V k).comp (regBoundary 𝔽 V (k + 1)) = 0 :=
  calc (regBoundary 𝔽 V k).comp (regBoundary 𝔽 V (k + 1))
      = ((regProj 𝔽 V k).comp ((nonRegBoundary 𝔽 V k).comp (regProj 𝔽 V (k + 1)))).comp
          (nonRegBoundary 𝔽 V (k + 1)) := rfl
    _ = (regProj 𝔽 V k).comp ((nonRegBoundary 𝔽 V k).comp (nonRegBoundary 𝔽 V (k + 1))) := by
          rw [regProj_comp_nonRegBoundary_comp_regProj]; rfl
    _ = 0 := by rw [nonRegBoundary_comp_nonRegBoundary, LinearMap.comp_zero]

end Boundary

/-! ### Regular chain complex `Ω(P)` and functoriality on `WkRPC` -/

/-- The `∂`-invariant allowed `k`-chain subspace `Ω_k(P) = {c ∈ C_k(P) | ∂_k c ∈ C_{k-1}(P)}`
(with `Ω_0(P) = C_0(P)`). -/
@[expose] noncomputable def omegaSubmodule (𝔽 : Type v) [Field 𝔽] {V : Type u}
    (P : PathComplex V) : ∀ k : ℕ, Submodule 𝔽 (ElementaryPath V k →₀ 𝔽)
  | 0 => allowedSubmodule 𝔽 P 0
  | k + 1 => allowedSubmodule 𝔽 P (k + 1) ⊓ (allowedSubmodule 𝔽 P k).comap (regBoundary 𝔽 V k)

section OmegaComplex
variable (𝔽 : Type v) [Field 𝔽] {V : Type u} {V₁ : Type u} {V₂ : Type w}

@[simp, grind =] lemma omegaSubmodule_zero (P : PathComplex V) :
    omegaSubmodule 𝔽 P 0 = allowedSubmodule 𝔽 P 0 := rfl
@[simp, grind =] lemma mem_omegaSubmodule_succ {P : PathComplex V} {k : ℕ}
    {c : ElementaryPath V (k + 1) →₀ 𝔽} :
    c ∈ omegaSubmodule 𝔽 P (k + 1) ↔
      c ∈ allowedSubmodule 𝔽 P (k + 1) ∧ regBoundary 𝔽 V k c ∈ allowedSubmodule 𝔽 P k := Iff.rfl

lemma omegaSubmodule_le_allowedSubmodule (P : PathComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 P k ≤ allowedSubmodule 𝔽 P k := by
  let _ := P.paths
  cases k with | zero => exact le_rfl | succ _ => exact inf_le_left

lemma regBoundary_mem_omegaSubmodule (P : PathComplex V) {k : ℕ}
    {c : ElementaryPath V (k + 1) →₀ 𝔽} (hc : c ∈ omegaSubmodule 𝔽 P (k + 1)) :
    regBoundary 𝔽 V k c ∈ omegaSubmodule 𝔽 P k := by
  cases k with
  | zero => exact hc.2
  | succ m =>
    refine ⟨hc.2, ?_⟩
    change (regBoundary 𝔽 V m).comp (regBoundary 𝔽 V (m + 1)) c ∈ allowedSubmodule 𝔽 P m
    simp

/-- Restriction `∂_{k+1} : Ω_{k+1}(P) →ₗ[𝔽] Ω_k(P)` of the regular boundary map. -/
@[expose] noncomputable def omegaBoundary (P : PathComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 P (k + 1) →ₗ[𝔽] omegaSubmodule 𝔽 P k :=
  LinearMap.restrict (regBoundary 𝔽 V k) fun _ hc ↦ regBoundary_mem_omegaSubmodule 𝔽 P hc

@[simp, grind =] lemma coe_omegaBoundary_apply (P : PathComplex V) (k : ℕ)
    (c : omegaSubmodule 𝔽 P (k + 1)) :
    (omegaBoundary 𝔽 P k c : ElementaryPath V k →₀ 𝔽) = regBoundary 𝔽 V k c.1 := rfl
@[simp] lemma omegaBoundary_comp_omegaBoundary (P : PathComplex V) (k : ℕ) :
    (omegaBoundary 𝔽 P k).comp (omegaBoundary 𝔽 P (k + 1)) = 0 :=
  LinearMap.ext fun (c : omegaSubmodule 𝔽 P (k + 2)) ↦ Subtype.ext <|
    LinearMap.congr_fun (regBoundary_comp_regBoundary 𝔽 V k) c.1

/-- The regular path chain complex `Ω(P)` in `ChainComplex (ModuleCat.{max u v} 𝔽) ℕ`. -/
@[expose] noncomputable def omegaChainComplex (P : PathComplex V) :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of 𝔽 (omegaSubmodule 𝔽 P k))
    (fun k ↦ ModuleCat.ofHom (omegaBoundary 𝔽 P k))
    (fun k ↦ by rw [← ModuleCat.ofHom_comp, omegaBoundary_comp_omegaBoundary]; rfl)

lemma omegaChainComplex_d (P : PathComplex V) (k : ℕ) :
    (omegaChainComplex 𝔽 P).d (k + 1) k = ModuleCat.ofHom (omegaBoundary 𝔽 P k) := by
  let _ := P.paths; dsimp [omegaChainComplex]; exact ChainComplex.of_d _ _ k

/-- Regularized pushforward `ℛ_k(f) : Λ_k(V₁) →ₗ[𝔽] Λ_k(V₂)` sending a path `p` to `f(p)` when
`f(p)` is regular and to `0` otherwise. -/
@[expose] noncomputable def regPushforward (f : V₁ → V₂) (k : ℕ) :
    (ElementaryPath V₁ k →₀ 𝔽) →ₗ[𝔽] (ElementaryPath V₂ k →₀ 𝔽) :=
  (regProj 𝔽 V₂ k).comp (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f))

@[simp] lemma regPushforward_single_of_isRegular (f : V₁ → V₂) {k : ℕ}
    {p : ElementaryPath V₁ k} (hp : (p.map f).IsRegular) (c : 𝔽) :
    regPushforward 𝔽 f k (Finsupp.single p c) = Finsupp.single (p.map f) c := by
  simp [regPushforward, hp]
@[simp] lemma regPushforward_single_of_isIrregular (f : V₁ → V₂) {k : ℕ}
    {p : ElementaryPath V₁ k} (hp : (p.map f).IsIrregular) (c : 𝔽) :
    regPushforward 𝔽 f k (Finsupp.single p c) = 0 := by simp [regPushforward, hp]

lemma regPushforward_single_ite (f : V₁ → V₂) {k : ℕ} (p : ElementaryPath V₁ k)
    [Decidable (p.map f).IsRegular] :
    regPushforward 𝔽 f k (Finsupp.single p 1) =
      if (p.map f).IsRegular then Finsupp.single (p.map f) 1 else 0 := by
  split_ifs with hp
  · exact regPushforward_single_of_isRegular 𝔽 f hp 1
  · exact regPushforward_single_of_isIrregular 𝔽 f
      (ElementaryPath.not_isRegular_iff_isIrregular.mp hp) 1

@[simp] lemma regPushforward_comp_regProj (f : V₁ → V₂) (k : ℕ) :
    (regPushforward 𝔽 f k).comp (regProj 𝔽 V₁ k) = regPushforward 𝔽 f k := by
  refine finsupp_lhom_ext_one 𝔽 fun p ↦ ?_
  by_cases hp : p.IsRegular
  · simp [hp]
  · have hpi := ElementaryPath.not_isRegular_iff_isIrregular.mp hp; simp [hpi, hpi.map f]

lemma nonRegBoundary_comp_lmapDomain (f : V₁ → V₂) (k : ℕ) :
    (nonRegBoundary 𝔽 V₂ k).comp (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) =
      (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)).comp (nonRegBoundary 𝔽 V₁ k) :=
  finsupp_lhom_ext_one 𝔽 fun p ↦ by simp [map_sum]

/-- `regPushforward` commutes with `regBoundary`: `∂ ∘ ℛ_{k+1}(f) = ℛ_k(f) ∘ ∂`. -/
theorem regBoundary_comp_regPushforward (f : V₁ → V₂) (k : ℕ) :
    (regBoundary 𝔽 V₂ k).comp (regPushforward 𝔽 f (k + 1)) =
      (regPushforward 𝔽 f k).comp (regBoundary 𝔽 V₁ k) :=
  calc (regBoundary 𝔽 V₂ k).comp (regPushforward 𝔽 f (k + 1))
      = ((regProj 𝔽 V₂ k).comp ((nonRegBoundary 𝔽 V₂ k).comp (regProj 𝔽 V₂ (k + 1)))).comp
          (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) := rfl
    _ = (regBoundary 𝔽 V₂ k).comp (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) := by
          rw [regProj_comp_nonRegBoundary_comp_regProj]
    _ = (regProj 𝔽 V₂ k).comp ((nonRegBoundary 𝔽 V₂ k).comp
          (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f))) := rfl
    _ = (regProj 𝔽 V₂ k).comp ((Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)).comp
          (nonRegBoundary 𝔽 V₁ k)) := by rw [nonRegBoundary_comp_lmapDomain]
    _ = ((regPushforward 𝔽 f k).comp (regProj 𝔽 V₁ k)).comp (nonRegBoundary 𝔽 V₁ k) := by
          rw [regPushforward_comp_regProj]; rfl
    _ = (regPushforward 𝔽 f k).comp (regBoundary 𝔽 V₁ k) := rfl

lemma regPushforward_mem_allowedSubmodule {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) {k : ℕ} {x : ElementaryPath V₁ k →₀ 𝔽}
    (hx : x ∈ allowedSubmodule 𝔽 P₁ k) : regPushforward 𝔽 f k x ∈ allowedSubmodule 𝔽 P₂ k := by
  rw [allowedSubmodule, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | mem _ hy =>
    rcases hy with ⟨p, hp, rfl⟩
    rcases hf k p hp with hirr | hmem
    · rw [regPushforward_single_of_isIrregular 𝔽 f hirr]; exact Submodule.zero_mem _
    · by_cases hreg : (p.map f).IsRegular
      · rw [regPushforward_single_of_isRegular 𝔽 f hreg]
        exact single_mem_allowedSubmodule 𝔽 hmem 1
      · rw [regPushforward_single_of_isIrregular 𝔽 f
          (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)]; exact Submodule.zero_mem _

lemma regPushforward_mem_omegaSubmodule {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}
    (hf : IsWeakPathMorphism P₁ P₂ f) {k : ℕ} {c : ElementaryPath V₁ k →₀ 𝔽}
    (hc : c ∈ omegaSubmodule 𝔽 P₁ k) : regPushforward 𝔽 f k c ∈ omegaSubmodule 𝔽 P₂ k := by
  cases k with
  | zero => exact regPushforward_mem_allowedSubmodule 𝔽 hf hc
  | succ m =>
    refine ⟨regPushforward_mem_allowedSubmodule 𝔽 hf hc.1, ?_⟩
    change (regBoundary 𝔽 V₂ m).comp (regPushforward 𝔽 f (m + 1)) c ∈ allowedSubmodule 𝔽 P₂ m
    rw [regBoundary_comp_regPushforward]; exact regPushforward_mem_allowedSubmodule 𝔽 hf hc.2

/-- Degree-`k` linear map `Ω_k(P₁) →ₗ[𝔽] Ω_k(P₂)` induced by a weak path morphism `f`. -/
@[expose] noncomputable def omegaComponentMap {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) (k : ℕ) :
    omegaSubmodule 𝔽 P₁ k →ₗ[𝔽] omegaSubmodule 𝔽 P₂ k :=
  LinearMap.restrict (regPushforward 𝔽 f k) fun _ hc ↦ regPushforward_mem_omegaSubmodule 𝔽 hf hc

@[simp, grind =] lemma coe_omegaComponentMap_apply {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) (k : ℕ) (c : omegaSubmodule 𝔽 P₁ k) :
    (omegaComponentMap 𝔽 hf k c : ElementaryPath V₂ k →₀ 𝔽) = regPushforward 𝔽 f k c.1 := rfl
lemma omegaBoundary_comp_omegaComponentMap {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) (k : ℕ) :
    (omegaBoundary 𝔽 P₂ k).comp (omegaComponentMap 𝔽 hf (k + 1)) =
      (omegaComponentMap 𝔽 hf k).comp (omegaBoundary 𝔽 P₁ k) :=
  LinearMap.ext fun c ↦ Subtype.ext <|
    LinearMap.congr_fun (regBoundary_comp_regPushforward 𝔽 f k) c.1

@[simp] lemma regPushforward_id (V : Type u) (k : ℕ) :
    regPushforward 𝔽 (id : V → V) k = regProj 𝔽 V k :=
  finsupp_lhom_ext_one 𝔽 fun p ↦ by simp [regPushforward]
lemma regPushforward_id_apply_of_mem {k : ℕ} {x : ElementaryPath V k →₀ 𝔽}
    (hx : x ∈ regPathSubmodule 𝔽 V k) : regPushforward 𝔽 (id : V → V) k x = x := by
  rw [regPushforward_id]; exact regProj_eq_self_of_mem 𝔽 hx

@[simp] lemma regPushforward_comp {V₃ : Type*} (g : V₂ → V₃) (f : V₁ → V₂) (k : ℕ) :
    (regPushforward 𝔽 g k).comp (regPushforward 𝔽 f k) = regPushforward 𝔽 (g ∘ f) k :=
  calc (regPushforward 𝔽 g k).comp (regPushforward 𝔽 f k)
      = ((regPushforward 𝔽 g k).comp (regProj 𝔽 V₂ k)).comp
          (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) := rfl
    _ = (regPushforward 𝔽 g k).comp (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) := by
          rw [regPushforward_comp_regProj]
    _ = regPushforward 𝔽 (g ∘ f) k := finsupp_lhom_ext_one 𝔽 fun p ↦ by simp [regPushforward]

lemma omegaComponentMap_id {P : PathComplex V} (hP : P.IsRegular) (k : ℕ) :
    omegaComponentMap 𝔽 (isWeakPathMorphism_id P) k = LinearMap.id :=
  LinearMap.ext fun c ↦ Subtype.ext <| regPushforward_id_apply_of_mem 𝔽
    (allowedSubmodule_le_regPathSubmodule 𝔽 hP k (omegaSubmodule_le_allowedSubmodule 𝔽 P k c.2))
lemma omegaComponentMap_comp {V₃ : Type*} {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {P₃ : PathComplex V₃} {g : V₂ → V₃} {f : V₁ → V₂}
    (hg : IsWeakPathMorphism P₂ P₃ g) (hf : IsWeakPathMorphism P₁ P₂ f) (k : ℕ) :
    (omegaComponentMap 𝔽 hg k).comp (omegaComponentMap 𝔽 hf k) =
      omegaComponentMap 𝔽 (hg.comp hf) k :=
  LinearMap.ext fun c ↦ Subtype.ext <| LinearMap.congr_fun (regPushforward_comp 𝔽 g f k) c.1

/-- Induced chain map `f_* : Ω(P₁) ⟶ Ω(P₂)` for a weak path morphism in the same universe. -/
@[expose] noncomputable def omegaChainMap {V₁ V₂ : Type u}
    {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) :
    omegaChainComplex 𝔽 P₁ ⟶ omegaChainComplex 𝔽 P₂ :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (omegaComponentMap 𝔽 hf k)) fun k ↦ by
    dsimp [omegaChainComplex]
    rw [ChainComplex.of_d, ChainComplex.of_d, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom (omegaBoundary_comp_omegaComponentMap 𝔽 hf k)

/-- Regular chain complex functor `Ω : WkRPC ⥤ ChainComplex (ModuleCat 𝔽) ℕ`. -/
@[expose] noncomputable def omegaFunctor :
    WkRPC.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ where
  obj X := omegaChainComplex 𝔽 X.complex
  map f := omegaChainMap 𝔽 f.isWeakPathMorphism
  map_id X := by
    ext k : 2; dsimp [omegaChainComplex, omegaChainMap]
    exact omegaComponentMap_id 𝔽 X.isRegular k
  map_comp f g := by
    ext k : 2; dsimp [omegaChainComplex, omegaChainMap]
    exact (omegaComponentMap_comp 𝔽 g.isWeakPathMorphism f.isWeakPathMorphism k).symm

/-- Regularized chain complex functor `WkPathC ⥤ ChainComplex (ModuleCat 𝔽) ℕ`. -/
@[expose] noncomputable def wkPathCOmegaFunctor :
    WkPathC.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  wkRegularizeFunctor ⋙ omegaFunctor 𝔽
/-- Degree-`k` path homology functor `H_k ∘ Ω : WkRPC ⥤ ModuleCat 𝔽`. -/
@[expose] noncomputable def pathHomologyFunctor (k : ℕ) :
    WkRPC.{u} ⥤ ModuleCat.{max u v} 𝔽 :=
  omegaFunctor 𝔽 ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ) k
/-- Degree-`k` regularized path homology functor `WkPathC ⥤ ModuleCat 𝔽`. -/
@[expose] noncomputable def wkPathCHomologyFunctor (k : ℕ) :
    WkPathC.{u} ⥤ ModuleCat.{max u v} 𝔽 :=
  wkRegularizeFunctor ⋙ pathHomologyFunctor 𝔽 k
/-- Graded path homology functor `H ∘ Ω : WkRPC ⥤ GradedObject ℕ (ModuleCat 𝔽)`. -/
@[expose] noncomputable def gradedPathHomologyFunctor :
    WkRPC.{u} ⥤ GradedObject ℕ (ModuleCat.{max u v} 𝔽) :=
  omegaFunctor 𝔽 ⋙
    HomologicalComplex.gradedHomologyFunctor (ModuleCat.{max u v} 𝔽) (ComplexShape.down ℕ)
/-- Graded regularized path homology functor `WkPathC ⥤ GradedObject ℕ (ModuleCat 𝔽)`. -/
@[expose] noncomputable def wkPathCGradedHomologyFunctor :
    WkPathC.{u} ⥤ GradedObject ℕ (ModuleCat.{max u v} 𝔽) :=
  wkRegularizeFunctor ⋙ gradedPathHomologyFunctor 𝔽

end OmegaComplex

/-! ### Non-regular path chain complex functor on `StPathC` -/

/-- The `∂^{nreg}`-invariant allowed `k`-chain subspace of an arbitrary path complex `P`. -/
@[expose] noncomputable def nonRegOmegaSubmodule (𝔽 : Type v) [Field 𝔽] {V : Type u}
    (P : PathComplex V) : ∀ k : ℕ, Submodule 𝔽 (ElementaryPath V k →₀ 𝔽)
  | 0 => allowedSubmodule 𝔽 P 0
  | k + 1 => allowedSubmodule 𝔽 P (k + 1) ⊓
      (allowedSubmodule 𝔽 P k).comap (nonRegBoundary 𝔽 V k)

section NonRegOmega
variable (𝔽 : Type v) [Field 𝔽] {V : Type u} {V₁ : Type u} {V₂ : Type w}

@[simp, grind =] lemma nonRegOmegaSubmodule_zero (P : PathComplex V) :
    nonRegOmegaSubmodule 𝔽 P 0 = allowedSubmodule 𝔽 P 0 := rfl
@[simp, grind =] lemma mem_nonRegOmegaSubmodule_succ {P : PathComplex V} {k : ℕ}
    {c : ElementaryPath V (k + 1) →₀ 𝔽} :
    c ∈ nonRegOmegaSubmodule 𝔽 P (k + 1) ↔
      c ∈ allowedSubmodule 𝔽 P (k + 1) ∧
        nonRegBoundary 𝔽 V k c ∈ allowedSubmodule 𝔽 P k := Iff.rfl

lemma nonRegBoundary_mem_nonRegOmegaSubmodule (P : PathComplex V) {k : ℕ}
    {c : ElementaryPath V (k + 1) →₀ 𝔽} (hc : c ∈ nonRegOmegaSubmodule 𝔽 P (k + 1)) :
    nonRegBoundary 𝔽 V k c ∈ nonRegOmegaSubmodule 𝔽 P k := by
  cases k with
  | zero => exact hc.2
  | succ m =>
    refine ⟨hc.2, ?_⟩
    change (nonRegBoundary 𝔽 V m).comp (nonRegBoundary 𝔽 V (m + 1)) c ∈ allowedSubmodule 𝔽 P m
    simp

/-- Restricted non-regular boundary map on `nonRegOmegaSubmodule 𝔽 P`. -/
noncomputable def nonRegOmegaBoundary (P : PathComplex V) (k : ℕ) :
    nonRegOmegaSubmodule 𝔽 P (k + 1) →ₗ[𝔽] nonRegOmegaSubmodule 𝔽 P k :=
  LinearMap.restrict (nonRegBoundary 𝔽 V k) fun _ hc ↦
    nonRegBoundary_mem_nonRegOmegaSubmodule 𝔽 P hc
@[simp] lemma nonRegOmegaBoundary_comp_nonRegOmegaBoundary (P : PathComplex V) (k : ℕ) :
    (nonRegOmegaBoundary 𝔽 P k).comp (nonRegOmegaBoundary 𝔽 P (k + 1)) = 0 :=
  LinearMap.ext fun (c : nonRegOmegaSubmodule 𝔽 P (k + 2)) ↦ Subtype.ext <|
    LinearMap.congr_fun (nonRegBoundary_comp_nonRegBoundary 𝔽 V k) c.1

/-- The non-regular path chain complex of an arbitrary path complex `P`. -/
noncomputable def nonRegOmegaChainComplex (P : PathComplex V) :
    ChainComplex (ModuleCat.{max u v} 𝔽) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of 𝔽 (nonRegOmegaSubmodule 𝔽 P k))
    (fun k ↦ ModuleCat.ofHom (nonRegOmegaBoundary 𝔽 P k))
    (fun k ↦ by rw [← ModuleCat.ofHom_comp, nonRegOmegaBoundary_comp_nonRegOmegaBoundary]; rfl)

lemma lmapDomain_mem_allowedSubmodule {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {f : V₁ → V₂}
    (hf : IsStrongPathMorphism P₁ P₂ f) {k : ℕ} {x : ElementaryPath V₁ k →₀ 𝔽}
    (hx : x ∈ allowedSubmodule 𝔽 P₁ k) :
    Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f) x ∈ allowedSubmodule 𝔽 P₂ k := by
  rw [allowedSubmodule, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  | mem _ hy =>
    rcases hy with ⟨p, hp, rfl⟩; simpa using single_mem_allowedSubmodule 𝔽 (hf k p hp) 1

lemma lmapDomain_mem_nonRegOmegaSubmodule {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) {k : ℕ} {c : ElementaryPath V₁ k →₀ 𝔽}
    (hc : c ∈ nonRegOmegaSubmodule 𝔽 P₁ k) :
    Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f) c ∈ nonRegOmegaSubmodule 𝔽 P₂ k := by
  cases k with
  | zero => exact lmapDomain_mem_allowedSubmodule 𝔽 hf hc
  | succ m =>
    refine ⟨lmapDomain_mem_allowedSubmodule 𝔽 hf hc.1, ?_⟩
    change (nonRegBoundary 𝔽 V₂ m).comp (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) c ∈
      allowedSubmodule 𝔽 P₂ m
    rw [nonRegBoundary_comp_lmapDomain]; exact lmapDomain_mem_allowedSubmodule 𝔽 hf hc.2

/-- Degree-`k` linear map on `nonRegOmegaSubmodule` induced by a strong path morphism. -/
noncomputable def nonRegOmegaComponentMap {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) (k : ℕ) :
    nonRegOmegaSubmodule 𝔽 P₁ k →ₗ[𝔽] nonRegOmegaSubmodule 𝔽 P₂ k :=
  LinearMap.restrict (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f)) fun _ hc ↦
    lmapDomain_mem_nonRegOmegaSubmodule 𝔽 hf hc

/-- Induced non-regular chain map for a strong path morphism in the same universe. -/
noncomputable def nonRegOmegaChainMap {V₁ V₂ : Type u} {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}
    {f : V₁ → V₂} (hf : IsStrongPathMorphism P₁ P₂ f) :
    nonRegOmegaChainComplex 𝔽 P₁ ⟶ nonRegOmegaChainComplex 𝔽 P₂ :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (nonRegOmegaComponentMap 𝔽 hf k)) fun k ↦ by
    dsimp [nonRegOmegaChainComplex]
    rw [ChainComplex.of_d, ChainComplex.of_d, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    refine congrArg ModuleCat.ofHom (LinearMap.ext fun c ↦ Subtype.ext ?_)
    exact LinearMap.congr_fun (nonRegBoundary_comp_lmapDomain 𝔽 f k) c.1

/-- Non-regular path chain complex functor `StPathC ⥤ ChainComplex (ModuleCat 𝔽) ℕ`. -/
noncomputable def nonRegOmegaFunctor :
    StPathC.{u} ⥤ ChainComplex (ModuleCat.{max u v} 𝔽) ℕ where
  obj X := nonRegOmegaChainComplex 𝔽 X.complex
  map f := nonRegOmegaChainMap 𝔽 f.isStrongPathMorphism
  map_id X := by
    ext k : 2; dsimp [nonRegOmegaChainComplex, nonRegOmegaChainMap]
    refine LinearMap.ext fun c ↦ Subtype.ext ?_
    change Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map id) c.1 = c.1
    rw [show (ElementaryPath.map (id : X.V → X.V) : ElementaryPath X.V k → ElementaryPath X.V k) =
      id from funext ElementaryPath.map_id, Finsupp.lmapDomain_id, LinearMap.id_apply]
  map_comp {X Y Z} f g := by
    ext k : 2; dsimp [nonRegOmegaChainComplex, nonRegOmegaChainMap]
    refine LinearMap.ext fun c ↦ Subtype.ext ?_
    change Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map (g.toFun ∘ f.toFun)) c.1 =
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map g.toFun)
        (Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map f.toFun) c.1)
    rw [show (ElementaryPath.map (g.toFun ∘ f.toFun) :
        ElementaryPath X.V k → ElementaryPath Z.V k) =
        ElementaryPath.map g.toFun ∘ ElementaryPath.map f.toFun from rfl,
      Finsupp.lmapDomain_comp, LinearMap.comp_apply]

/-- Non-regular path complexes can share the same regularization while having distinct non-regular
chain spaces. -/
theorem exists_same_regularize_ne_nonRegOmegaSubmodule :
    ∃ P₁ P₂ : PathComplex PUnit.{u + 1},
      P₁.regularize = P₂.regularize ∧
        nonRegOmegaSubmodule 𝔽 P₁ 1 ≠ nonRegOmegaSubmodule 𝔽 P₂ 1 := by
  let P₁ : PathComplex PUnit.{u + 1} :=
    { paths := fun | 0 => Set.univ | _ + 1 => ∅, singleton_mem := fun _ ↦ trivial,
      dropFirst_mem := fun {k _} h ↦ by cases k <;> simp at h ⊢,
      dropLast_mem := fun {k _} h ↦ by cases k <;> simp at h ⊢ }
  let P₂ : PathComplex PUnit.{u + 1} :=
    { paths := fun _ ↦ Set.univ, singleton_mem := fun _ ↦ trivial,
      dropFirst_mem := fun _ ↦ trivial, dropLast_mem := fun _ ↦ trivial }
  refine ⟨P₁, P₂, PathComplex.ext fun k p ↦ ?_, fun hEq ↦ ?_⟩
  · cases k with
    | zero => simp [P₁, P₂]
    | succ m =>
      have hnr : ¬ p.IsRegular := fun hr ↦ hr 0 (by omega) (Subsingleton.elim _ _)
      simp [P₁, P₂, hnr]
  · let q : ElementaryPath PUnit.{u + 1} 1 := ElementaryPath.pair PUnit.unit PUnit.unit
    have hmem₁ : Finsupp.single q (1 : 𝔽) ∈ nonRegOmegaSubmodule 𝔽 P₁ 1 :=
      hEq ▸ (by simp [P₂, mem_allowedSubmodule_iff] :
        Finsupp.single q (1 : 𝔽) ∈ nonRegOmegaSubmodule 𝔽 P₂ 1)
    have h0 := (mem_allowedSubmodule_iff 𝔽).mp hmem₁.1 q (by simp [P₁])
    simp at h0

end NonRegOmega

/-! ### Ordered simplicial complexes: `Ω_k(K) = C_k(K)` and canonical simplex basis -/

section OrderedSimplicial
variable (𝔽 : Type v) [Field 𝔽] {V : Type u}

/-- On an ordered simplicial complex `K`, every face of a `(k + 1)`-simplex is regular, so the
regular boundary of `p ∈ K.simplices (k + 1)` coincides with the alternating sum of its faces. -/
theorem regBoundary_single_of_mem_simplices (K : OrderedSimplicialComplex V)
    {k : ℕ} {p : ElementaryPath V (k + 1)} (hp : p ∈ K.simplices (k + 1)) :
    regBoundary 𝔽 V k (Finsupp.single p 1) =
      ∑ i : Fin (k + 2), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.single (p.deleteVertex i) 1 := by
  rw [regBoundary_apply, nonRegBoundary_single_one, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,
    regProj_single_of_isRegular 𝔽 (K.isSimplicial (K.deleteVertex_mem i hp)).isRegular]

/-- For an ordered simplicial complex `K`, `Ω_k(K) = C_k(K)` in every degree `k`. -/
theorem omegaSubmodule_toPathComplex (K : OrderedSimplicialComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 K.toPathComplex k = allowedSubmodule 𝔽 K.toPathComplex k := by
  cases k with
  | zero => rfl
  | succ m =>
    refine le_antisymm inf_le_left ?_
    rw [allowedSubmodule, OrderedSimplicialComplex.toPathComplex_paths,
      Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩; refine ⟨single_mem_allowedSubmodule 𝔽 hp 1, ?_⟩
    change regBoundary 𝔽 V m (Finsupp.single p 1) ∈ allowedSubmodule 𝔽 K.toPathComplex m
    rw [regBoundary_single_of_mem_simplices 𝔽 K hp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (single_mem_allowedSubmodule 𝔽 (K.deleteVertex_mem i hp) 1)

lemma omegaSubmodule_toPathComplex_eq_supported (K : OrderedSimplicialComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 K.toPathComplex k = Finsupp.supported 𝔽 𝔽 (K.simplices k) :=
  omegaSubmodule_toPathComplex 𝔽 K k

/-- Linear equivalence `Ω_k(K) ≃ₗ[𝔽] (K.simplices k →₀ 𝔽)` for an ordered simplicial complex. -/
noncomputable def oscOmegaEquiv (K : OrderedSimplicialComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 K.toPathComplex k ≃ₗ[𝔽] (K.simplices k →₀ 𝔽) :=
  (LinearEquiv.ofEq _ _ (omegaSubmodule_toPathComplex_eq_supported 𝔽 K k)).trans
    (Finsupp.supportedEquivFinsupp (K.simplices k))

@[simp] lemma oscOmegaEquiv_symm_single (K : OrderedSimplicialComplex V) (k : ℕ)
    (p : K.simplices k) (c : 𝔽) :
    ((oscOmegaEquiv 𝔽 K k).symm (Finsupp.single p c) : ElementaryPath V k →₀ 𝔽) =
      Finsupp.single p.1 c := by
  let _ := K.simplices
  rw [oscOmegaEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, Finsupp.supportedEquivFinsupp_symm_single]

/-- Canonical `𝔽`-basis of `Ω_k(K)` indexed by `K.simplices k`. -/
noncomputable def oscOmegaBasis (K : OrderedSimplicialComplex V) (k : ℕ) :
    Module.Basis (K.simplices k) 𝔽 (omegaSubmodule 𝔽 K.toPathComplex k) :=
  Module.Basis.ofRepr (oscOmegaEquiv 𝔽 K k)

@[simp] lemma coe_oscOmegaBasis_apply (K : OrderedSimplicialComplex V) (k : ℕ)
    (p : K.simplices k) :
    (oscOmegaBasis 𝔽 K k p : ElementaryPath V k →₀ 𝔽) = Finsupp.single p.1 1 := by
  let _ := K.simplices; rw [oscOmegaBasis, Module.Basis.coe_ofRepr, oscOmegaEquiv_symm_single]

/-- Action of `omegaBoundary` on the canonical simplex basis of `Ω(K)`. -/
theorem omegaBoundary_oscOmegaBasis (K : OrderedSimplicialComplex V) (k : ℕ)
    (p : K.simplices (k + 1)) :
    omegaBoundary 𝔽 K.toPathComplex k (oscOmegaBasis 𝔽 K (k + 1) p) =
      ∑ i : Fin (k + 2), (-1 : 𝔽) ^ (i : ℕ) •
        oscOmegaBasis 𝔽 K k ⟨p.1.deleteVertex i, K.deleteVertex_mem i p.2⟩ := by
  apply Subtype.ext; simp [regBoundary_single_of_mem_simplices 𝔽 K p.2]

end OrderedSimplicial

end Papers.arxiv_2411_04572
