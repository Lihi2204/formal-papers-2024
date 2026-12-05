module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.WeightedFissionTree
public import TauCeti.Data.Multiset.Sort
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tame Fission Trees and Extended Fission Trees (§5)

This module formalizes Definitions 11 & 13 and Lemmas 12 & 14 of §5 (`Extended fission trees`,
`lines 1589–1673`) of Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs*
(`arXiv:2410.23358v3`):

1. **Definition 11 (`TameFissionTree`) & Lemma 12 (`ofComplexAut`, `ofGradedComplexAut`)**:
   a surjective map $\pi : J_{-1} \twoheadrightarrow J_0$ of finite sets equipped with Jordan
   block sizes $\mu : J_{-1} \to \mathbb{Z}_{>0}$, constructed canonically from generalized
   eigenspaces and `Module.End.jordanPartition` of automorphisms of finite-dimensional
   $\mathbb{C}$-vector spaces and $\mathbb{R}$-graded $\mathbb{C}$-vector spaces.
2. **Definition 13 (`ExtendedFissionTree`)**: an untwisted weighted fission tree equipped with a
   tame fission tree $\tau_i$ of rank $n_i = \mathrm{mult}(i)$ at each leaf $i \in J_1$.
3. **Lemma 14 (`extendedFissionTreeClassEquivWeightedFissionTreeClass`)**: explicit bijection
   between isomorphism classes of rank-$n$ untwisted extended fission trees and rank-$n$ untwisted
   weighted fission trees via shifting heights
   $(-1, 0, 1, 2, \dots) \leftrightarrow (1, 2, 3, 4, \dots)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Definition 11 & Lemma 12: Tame fission trees -/

/-- **Definition 11 (`counting.tex:1613–1620`)**: a tame fission tree $\tau$ consists of a
surjective map $\pi : J_{-1} \twoheadrightarrow J_0$ of finite sets (residual eigenspaces $J_0$
and Jordan blocks $J_{-1}$) equipped with a Jordan block size map
$\mu : J_{-1} \to \mathbb{Z}_{>0}$. -/
structure TameFissionTree where
  /-- Residual eigenspaces at height $0$. -/
  J₀ : Type
  /-- Jordan blocks at height $-1$. -/
  JNeg1 : Type
  finiteJ₀ : Finite J₀
  finiteJNeg1 : Finite JNeg1
  /-- Projection from Jordan blocks to residual eigenspaces. -/
  π : JNeg1 → J₀
  surjective_π : Function.Surjective π
  /-- Positive size of each Jordan block. -/
  μ : JNeg1 → ℕ+

instance (τ : TameFissionTree) : Finite τ.J₀ := τ.finiteJ₀
instance (τ : TameFissionTree) : Finite τ.JNeg1 := τ.finiteJNeg1

namespace TameFissionTree

/-- Rank $\sum_{j \in J_{-1}} \mu(j)$ of a tame fission tree (`counting.tex:1618`). -/
noncomputable def rank (τ : TameFissionTree) : ℕ :=
  let _ := Fintype.ofFinite τ.JNeg1
  ∑ j : τ.JNeg1, (τ.μ j : ℕ)

theorem rank_eq_sum (τ : TameFissionTree) [Fintype τ.JNeg1] :
    τ.rank = ∑ j : τ.JNeg1, (τ.μ j : ℕ) := by
  unfold rank; convert rfl

/-- A tame fission tree is *semisimple* if every Jordan block has size $1$
(`counting.tex:1624–1625`). -/
def IsSemisimple (τ : TameFissionTree) : Prop :=
  ∀ j : τ.JNeg1, τ.μ j = 1

/-- Isomorphism of tame fission trees. -/
structure Iso (τ₁ τ₂ : TameFissionTree) where
  /-- Bijection on residual eigenspaces `J₀`. -/
  equiv₀ : τ₁.J₀ ≃ τ₂.J₀
  /-- Bijection on Jordan blocks `JNeg1`. -/
  equivNeg1 : τ₁.JNeg1 ≃ τ₂.JNeg1
  comm : equiv₀ ∘ τ₁.π = τ₂.π ∘ equivNeg1
  μ_comm : ∀ j : τ₁.JNeg1, τ₂.μ (equivNeg1 j) = τ₁.μ j

/-- Identity isomorphism of a tame fission tree. -/
def Iso.refl (τ : TameFissionTree) : Iso τ τ where
  equiv₀ := Equiv.refl _
  equivNeg1 := Equiv.refl _
  comm := rfl
  μ_comm _ := rfl

/-- Isomorphism induced by propositional equality of tame fission trees. -/
def Iso.ofEq {τ₁ τ₂ : TameFissionTree} (h : τ₁ = τ₂) : Iso τ₁ τ₂ := by
  subst h
  exact Iso.refl τ₁

/-- Symmetry of tame fission tree isomorphisms. -/
def Iso.symm {τ₁ τ₂ : TameFissionTree} (e : Iso τ₁ τ₂) : Iso τ₂ τ₁ where
  equiv₀ := e.equiv₀.symm
  equivNeg1 := e.equivNeg1.symm
  comm := by
    ext j
    apply e.equiv₀.injective
    have hc := congrFun e.comm (e.equivNeg1.symm j)
    dsimp only [Function.comp_apply] at hc ⊢
    rw [Equiv.apply_symm_apply] at hc ⊢
    exact hc.symm
  μ_comm j := by
    have h := e.μ_comm (e.equivNeg1.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of tame fission tree isomorphisms. -/
def Iso.trans {τ₁ τ₂ τ₃ : TameFissionTree} (e₁ : Iso τ₁ τ₂) (e₂ : Iso τ₂ τ₃) : Iso τ₁ τ₃ where
  equiv₀ := e₁.equiv₀.trans e₂.equiv₀
  equivNeg1 := e₁.equivNeg1.trans e₂.equivNeg1
  comm := by
    ext j
    have h1 : e₁.equiv₀ (τ₁.π j) = τ₂.π (e₁.equivNeg1 j) := congrFun e₁.comm j
    have h2 : e₂.equiv₀ (τ₂.π (e₁.equivNeg1 j)) = τ₃.π (e₂.equivNeg1 (e₁.equivNeg1 j)) :=
      congrFun e₂.comm (e₁.equivNeg1 j)
    exact (congrArg e₂.equiv₀ h1).trans h2
  μ_comm j := (e₂.μ_comm (e₁.equivNeg1 j)).trans (e₁.μ_comm j)

theorem Iso.rank_eq {τ₁ τ₂ : TameFissionTree} (e : Iso τ₁ τ₂) : τ₁.rank = τ₂.rank := by
  let _ := Fintype.ofFinite τ₁.JNeg1
  let _ := Fintype.ofFinite τ₂.JNeg1
  rw [τ₁.rank_eq_sum, τ₂.rank_eq_sum]
  exact Fintype.sum_equiv e.equivNeg1 _ _ fun j ↦ congrArg PNat.val (e.μ_comm j).symm

theorem Iso.isSemisimple_iff {τ₁ τ₂ : TameFissionTree} (e : Iso τ₁ τ₂) :
    τ₁.IsSemisimple ↔ τ₂.IsSemisimple := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hm := e.μ_comm (e.equivNeg1.symm j)
    rw [Equiv.apply_symm_apply] at hm
    exact hm.trans (h _)
  · exact (e.μ_comm j).symm.trans (h _)

theorem mem_maxGenEigenspace_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (ev : ℂ) {v : V} (hv : v ∈ f.maxGenEigenspace ev) :
    (f - ev • (1 : Module.End ℂ V)) v ∈ f.maxGenEigenspace ev := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  change ((f - ev • (1 : Module.End ℂ V)) ^ k) ((f - ev • (1 : Module.End ℂ V)) v) = 0
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]

/-- Restriction of `f - ev • 1` to the maximal generalized eigenspace `f.maxGenEigenspace ev`. -/
def shiftedMaxGenEnd {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (ev : ℂ) : Module.End ℂ (f.maxGenEigenspace ev) :=
  (f - ev • (1 : Module.End ℂ V)).restrict fun _ hv ↦ mem_maxGenEigenspace_shift f ev hv

theorem isNilpotent_shiftedMaxGenEnd {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (ev : ℂ) :
    IsNilpotent (shiftedMaxGenEnd f ev) := by
  have hpow : ∀ (m : ℕ) (x : f.maxGenEigenspace ev),
      ((shiftedMaxGenEnd f ev) ^ m) x =
        ⟨((f - ev • (1 : Module.End ℂ V)) ^ m) x.1, by
          induction m with
          | zero => exact x.2
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp]
            exact mem_maxGenEigenspace_shift f ev ih⟩ := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      ext
      simp [shiftedMaxGenEnd, LinearMap.restrict_apply, pow_succ']
  refine ⟨Module.finrank ℂ V, ?_⟩
  ext ⟨v, hv⟩
  rw [hpow]
  simp only [LinearMap.zero_apply]
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace] at hv
  obtain ⟨l, hl, hlv⟩ := hv
  rw [LinearMap.mem_ker] at hlv
  have hle : l ≤ Module.finrank ℂ V := Nat.cast_le.mp hl
  have hsplit : Module.finrank ℂ V = (Module.finrank ℂ V - l) + l :=
    (Nat.sub_add_cancel hle).symm
  rw [hsplit, pow_add, mul_apply_eq_comp, hlv, map_zero]
  rfl

private theorem finrank_pos_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : W ≠ ⊥) :
    0 < Module.finrank ℂ W := by
  by_contra h0
  have heq : Module.finrank ℂ W = 0 := by omega
  exact hW (Submodule.finrank_eq_zero.mp heq)

private theorem finrank_biSup_eq_sum {ι : Type*} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {p : ι → Submodule ℂ V}
    (hind : iSupIndep p) (s : Finset ι) :
    Module.finrank ℂ (⨆ i ∈ s, p i : Submodule ℂ V) = ∑ i ∈ s, Module.finrank ℂ (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hdisj : Disjoint (p a) (⨆ i ∈ s, p i : Submodule ℂ V) := hind.disjoint_biSup ha
    have h := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ s, p i : Submodule ℂ V)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h
    exact h

theorem finite_of_iSupIndep_ne_bot {ι : Type*} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {p : ι → Submodule ℂ V}
    (hind : iSupIndep p) (hne : ∀ i : ι, p i ≠ ⊥) : Finite ι := by
  by_contra hinf
  have huniv : (Set.univ : Set ι).Infinite :=
    Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp hinf)
  obtain ⟨s, _, hcard⟩ := huniv.exists_subset_card_eq (Module.finrank ℂ V + 1)
  have hsum := finrank_biSup_eq_sum hind s
  have hle : Module.finrank ℂ (⨆ i ∈ s, p i : Submodule ℂ V) ≤ Module.finrank ℂ V :=
    Submodule.finrank_le _
  have hge : s.card ≤ ∑ i ∈ s, Module.finrank ℂ (p i) := by
    calc s.card = ∑ _ ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, Module.finrank ℂ (p i) :=
        Finset.sum_le_sum fun i _ ↦ finrank_pos_of_ne_bot (hne i)
  omega

private theorem finrank_eq_sum_of_iSupIndep_eq_top {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {p : ι → Submodule ℂ V}
    (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) :
    Module.finrank ℂ V = ∑ i : ι, Module.finrank ℂ (p i) := by
  have hsum := finrank_biSup_eq_sum hind Finset.univ
  have hbi : (⨆ i ∈ (Finset.univ : Finset ι), p i : Submodule ℂ V) = ⊤ := by
    simpa using htop
  rw [hbi, finrank_top] at hsum
  exact hsum

theorem finite_nontrivial_maxGenEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    Finite {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥} :=
  finite_of_iSupIndep_ne_bot (f.independent_maxGenEigenspace.comp Subtype.val_injective)
    fun e ↦ e.2

/-- **Lemma 12 (`counting.tex:1637–1643`, matrix automorphism realization)**:
any automorphism $A \in \mathrm{GL}(V)$ of a finite-dimensional $\mathbb{C}$-vector space $V$
determines a tame fission tree of rank $\dim_{\mathbb{C}} V$ whose residual eigenspaces $J_0$ are
the nontrivial generalized eigenspaces of $A$ and whose Jordan block sizes $\mu$ are the parts of
`Module.End.jordanPartition` on each generalized eigenspace. -/
noncomputable def ofComplexAut {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : V ≃ₗ[ℂ] V) : TameFissionTree :=
  let f : Module.End ℂ V := A.toLinearMap
  { J₀ := {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥}
    JNeg1 := Σ e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥},
      Fin ((shiftedMaxGenEnd f e.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f e.1)).parts.card
    finiteJ₀ := finite_nontrivial_maxGenEigenspace f
    finiteJNeg1 := @Finite.instSigma _ _ (finite_nontrivial_maxGenEigenspace f)
      (fun _ ↦ Finite.of_fintype _)
    π := Sigma.fst
    surjective_π e := by
      let p : Nat.Partition _ := (shiftedMaxGenEnd f e.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f e.1)
      have hpos : 0 < Module.finrank ℂ (f.maxGenEigenspace e.1) := finrank_pos_of_ne_bot e.2
      have hne : p.parts ≠ 0 := by
        intro hz
        have hsum := p.parts_sum
        rw [hz, Multiset.sum_zero] at hsum
        omega
      exact ⟨⟨e, ⟨0, Multiset.card_pos.mpr hne⟩⟩, rfl⟩
    μ := fun ⟨e, j⟩ ↦
      let p : Nat.Partition _ := (shiftedMaxGenEnd f e.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f e.1)
      ⟨p.parts.toList[j.val]'(by rw [Multiset.length_toList]; exact j.isLt),
        p.parts_pos (Multiset.mem_toList.mp (List.getElem_mem _))⟩ }

theorem rank_ofComplexAut {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : V ≃ₗ[ℂ] V) :
    (ofComplexAut A).rank = Module.finrank ℂ V := by
  let f : Module.End ℂ V := A.toLinearMap
  let _ := finite_nontrivial_maxGenEigenspace f
  let _ := Fintype.ofFinite {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥}
  let _ : ∀ e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥},
      Fintype (Fin ((shiftedMaxGenEnd f e.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f e.1)).parts.card) := fun _ ↦ inferInstance
  let _ : Fintype (ofComplexAut A).JNeg1 := Sigma.instFintype
  rw [(ofComplexAut A).rank_eq_sum]
  change (∑ q : Σ e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥},
      Fin ((shiftedMaxGenEnd f e.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f e.1)).parts.card,
      ((shiftedMaxGenEnd f q.1.1).jordanPartition
        (isNilpotent_shiftedMaxGenEnd f q.1.1)).parts.toList[q.2.val]'(by
          rw [Multiset.length_toList]; exact q.2.isLt)) = Module.finrank ℂ V
  rw [Fintype.sum_sigma]
  have hfiber : ∀ e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥},
      (∑ j : Fin ((shiftedMaxGenEnd f e.1).jordanPartition
          (isNilpotent_shiftedMaxGenEnd f e.1)).parts.card,
        ((shiftedMaxGenEnd f e.1).jordanPartition
          (isNilpotent_shiftedMaxGenEnd f e.1)).parts.toList[j.val]'(by
            rw [Multiset.length_toList]; exact j.isLt)) =
        Module.finrank ℂ (f.maxGenEigenspace e.1) := by
    intro e
    let p : Nat.Partition _ :=
      (shiftedMaxGenEnd f e.1).jordanPartition (isNilpotent_shiftedMaxGenEnd f e.1)
    have h1 : (∑ j : Fin p.parts.card,
        p.parts.toList[j.val]'(by rw [Multiset.length_toList]; exact j.isLt)) =
        p.parts.toList.sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp
    rw [h1, Multiset.sum_toList, p.parts_sum]
  simp_rw [hfiber]
  have htop : (⨆ e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥}, f.maxGenEigenspace e.1) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← f.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun ev ↦ ?_
    by_cases hbot : f.maxGenEigenspace ev = ⊥
    · simp [hbot]
    · exact le_iSup (fun e : {ev : ℂ // f.maxGenEigenspace ev ≠ ⊥} ↦ f.maxGenEigenspace e.1)
        ⟨ev, hbot⟩
  exact (finrank_eq_sum_of_iSupIndep_eq_top
    (f.independent_maxGenEigenspace.comp Subtype.val_injective) htop).symm

/-- Restriction of a grading-preserving automorphism `A` to the graded piece `Vgr r`. -/
noncomputable def gradedAutRestrict {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Vgr : ℝ → Submodule ℂ V)
    (A : V ≃ₗ[ℂ] V) (hA : ∀ r : ℝ, ∀ v ∈ Vgr r, A v ∈ Vgr r) (r : ℝ) :
    Vgr r ≃ₗ[ℂ] Vgr r where
  toFun x := ⟨A x.1, hA r x.1 x.2⟩
  invFun x := ⟨A.symm x.1, by
    have hsurj : Function.Surjective (A.toLinearMap.restrict (hA r)) :=
      LinearMap.surjective_of_injective
        (fun x y hxy ↦ Subtype.ext (A.injective (congrArg Subtype.val hxy)))
    obtain ⟨y, hy⟩ := hsurj x
    have hy' : A y.1 = x.1 := congrArg Subtype.val hy
    have hy2 : y.1 = A.symm x.1 := (A.symm_apply_eq.mpr hy'.symm).symm
    exact hy2 ▸ y.2⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x.1)
  right_inv x := Subtype.ext (A.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add A x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul A c x.1)

/-- **Lemma 12 (`counting.tex:1639–1643`, $\mathbb{R}$-graded automorphism realization)**: any
grading-preserving automorphism $A$ of a finite-dimensional $\mathbb{R}$-graded
$\mathbb{C}$-vector space $V = \bigoplus_{r \in \mathbb{R}} V_r$ determines a tame fission tree
of rank $\dim_{\mathbb{C}} V$ indexed by $(r, \lambda) \in \mathbb{R} \times \mathbb{C}^\times$. -/
noncomputable def ofGradedComplexAut {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Vgr : ℝ → Submodule ℂ V) [DirectSum.Decomposition Vgr]
    (A : V ≃ₗ[ℂ] V) (hA : ∀ r : ℝ, ∀ v ∈ Vgr r, A v ∈ Vgr r) : TameFissionTree :=
  have hfinR : Finite {r : ℝ // Vgr r ≠ ⊥} :=
    finite_of_iSupIndep_ne_bot
      ((DirectSum.Decomposition.isInternal Vgr).submodule_iSupIndep.comp Subtype.val_injective)
      fun r ↦ r.2
  { J₀ := Σ r : {r : ℝ // Vgr r ≠ ⊥}, (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).J₀
    JNeg1 := Σ r : {r : ℝ // Vgr r ≠ ⊥}, (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).JNeg1
    finiteJ₀ := @Finite.instSigma _ _ hfinR
      (fun r ↦ (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).finiteJ₀)
    finiteJNeg1 := @Finite.instSigma _ _ hfinR
      (fun r ↦ (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).finiteJNeg1)
    π := fun ⟨r, j⟩ ↦ ⟨r, (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).π j⟩
    surjective_π := fun ⟨r, x⟩ ↦ by
      obtain ⟨j, hj⟩ := (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).surjective_π x
      exact ⟨⟨r, j⟩, by simp [hj]⟩
    μ := fun ⟨r, j⟩ ↦ (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).μ j }

/-- **Lemma 12 (`counting.tex:1639–1642`)**: the tame fission tree associated to a
grading-preserving automorphism of a finite-dimensional $\mathbb{R}$-graded $\mathbb{C}$-vector
space $V$ has rank $\dim_{\mathbb{C}} V$. -/
theorem rank_ofGradedComplexAut {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Vgr : ℝ → Submodule ℂ V) [DirectSum.Decomposition Vgr]
    (A : V ≃ₗ[ℂ] V) (hA : ∀ r : ℝ, ∀ v ∈ Vgr r, A v ∈ Vgr r) :
    (ofGradedComplexAut Vgr A hA).rank = Module.finrank ℂ V := by
  classical
  have hint : DirectSum.IsInternal (fun r : {r : ℝ // Vgr r ≠ ⊥} ↦ Vgr r.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr (DirectSum.Decomposition.isInternal Vgr)
  have _ : Finite {r : ℝ // Vgr r ≠ ⊥} :=
    finite_of_iSupIndep_ne_bot hint.submodule_iSupIndep fun r ↦ r.2
  let _ : Fintype {r : ℝ // Vgr r ≠ ⊥} := Fintype.ofFinite _
  let _ : ∀ r : {r : ℝ // Vgr r ≠ ⊥},
      Fintype (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).JNeg1 :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (ofGradedComplexAut Vgr A hA).JNeg1 := Sigma.instFintype
  rw [(ofGradedComplexAut Vgr A hA).rank_eq_sum]
  change (∑ q : Σ r : {r : ℝ // Vgr r ≠ ⊥},
      (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).JNeg1,
      ((ofComplexAut (gradedAutRestrict Vgr A hA q.1.1)).μ q.2 : ℕ)) = Module.finrank ℂ V
  rw [Fintype.sum_sigma]
  have hpiece : ∀ r : {r : ℝ // Vgr r ≠ ⊥},
      (∑ j : (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).JNeg1,
        ((ofComplexAut (gradedAutRestrict Vgr A hA r.1)).μ j : ℕ)) =
        Module.finrank ℂ (Vgr r.1) := fun r ↦ by
    rw [← (ofComplexAut (gradedAutRestrict Vgr A hA r.1)).rank_eq_sum, rank_ofComplexAut]
  simp_rw [hpiece]
  exact (finrank_eq_sum_of_iSupIndep_eq_top hint.submodule_iSupIndep
    hint.submodule_iSup_eq_top).symm

/-- **Lemma 12 (`counting.tex:1635–1636`, tame fission tree from indexed partitions)**:
given a finite set `J₀` and a nonzero integer partition `P i` for each `i : J₀`, constructs the
tame fission tree whose fiber over `i` has Jordan block sizes equal to the sorted parts of
`(P i).2`. -/
noncomputable def ofIndexedPartitions (J₀ : Type) [Finite J₀]
    (P : J₀ → Σ m : ℕ+, (m : ℕ).Partition) : TameFissionTree where
  J₀ := J₀
  JNeg1 := Σ i : J₀, Fin (P i).2.parts.card
  finiteJ₀ := inferInstance
  finiteJNeg1 := inferInstance
  π := Sigma.fst
  surjective_π i := by
    have hne : (P i).2.parts ≠ 0 := by
      intro hz
      have hsum := (P i).2.parts_sum
      have hpos := (P i).1.pos
      rw [hz, Multiset.sum_zero] at hsum
      omega
    exact ⟨⟨i, ⟨0, Multiset.card_pos.mpr hne⟩⟩, rfl⟩
  μ := fun ⟨i, k⟩ ↦
    ⟨((P i).2.parts.sort (· ≤ ·))[k.val]'(by rw [Multiset.length_sort]; exact k.isLt),
      (P i).2.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))⟩

/-- The rank of `ofIndexedPartitions J₀ P` equals $\sum_{i \in J_0} m_i$. -/
theorem rank_ofIndexedPartitions (J₀ : Type) [Fintype J₀]
    (P : J₀ → Σ m : ℕ+, (m : ℕ).Partition) :
    (ofIndexedPartitions J₀ P).rank = ∑ i : J₀, ((P i).1 : ℕ) := by
  let _ : Fintype (ofIndexedPartitions J₀ P).JNeg1 := Sigma.instFintype
  rw [(ofIndexedPartitions J₀ P).rank_eq_sum]
  change (∑ q : Σ i : J₀, Fin (P i).2.parts.card,
    ((P q.1).2.parts.sort (· ≤ ·))[q.2.val]'(by rw [Multiset.length_sort]; exact q.2.isLt)) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ k : Fin (P i).2.parts.card,
      ((P i).2.parts.sort (· ≤ ·))[k.val]'(by rw [Multiset.length_sort]; exact k.isLt)) =
      ((P i).2.parts.sort (· ≤ ·)).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [h1, ← Multiset.sum_coe, Multiset.sort_eq, (P i).2.parts_sum]

/-- Multiset of Jordan block sizes in the fiber $\pi^{-1}(i)$ over $i \in J_0$. -/
noncomputable def fiberMultiset (τ : TameFissionTree) (i : τ.J₀) : Multiset ℕ :=
  let _ := Fintype.ofFinite {j : τ.JNeg1 // τ.π j = i}
  (Finset.univ : Finset {j : τ.JNeg1 // τ.π j = i}).val.map fun j ↦ (τ.μ j.1 : ℕ)

/-- Explicit formula for `fiberMultiset` given any `Fintype` instance on the fiber. -/
theorem fiberMultiset_eq_of_fintype (τ : TameFissionTree) (i : τ.J₀)
    [Fintype {j : τ.JNeg1 // τ.π j = i}] :
    τ.fiberMultiset i =
      (Finset.univ : Finset {j : τ.JNeg1 // τ.π j = i}).val.map fun j ↦ (τ.μ j.1 : ℕ) := by
  unfold fiberMultiset
  convert rfl

theorem fiberMultiset_sum_pos (τ : TameFissionTree) (i : τ.J₀) :
    0 < (τ.fiberMultiset i).sum := by
  let _ := Fintype.ofFinite {j : τ.JNeg1 // τ.π j = i}
  rw [τ.fiberMultiset_eq_of_fintype i]
  obtain ⟨j₀, hj₀⟩ := τ.surjective_π i
  have hmem : (τ.μ j₀ : ℕ) ∈
      (Finset.univ : Finset {j : τ.JNeg1 // τ.π j = i}).val.map (fun j ↦ (τ.μ j.1 : ℕ)) :=
    Multiset.mem_map.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_univ _, rfl⟩
  exact lt_of_lt_of_le (τ.μ j₀).pos (Multiset.le_sum_of_mem hmem)

/-- Nonzero integer partition formed by the Jordan block sizes in the fiber $\pi^{-1}(i)$ over
$i \in J_0$ (`counting.tex:1635–1636`). -/
noncomputable def fiberPartition (τ : TameFissionTree) (i : τ.J₀) :
    Σ m : ℕ+, (m : ℕ).Partition :=
  ⟨⟨(τ.fiberMultiset i).sum, τ.fiberMultiset_sum_pos i⟩,
    Nat.Partition.ofSums (τ.fiberMultiset i).sum (τ.fiberMultiset i) rfl⟩

@[simp] theorem fiberPartition_parts (τ : TameFissionTree) (i : τ.J₀) :
    (τ.fiberPartition i).2.parts = τ.fiberMultiset i := by
  dsimp only [fiberPartition]
  rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  let _ := Fintype.ofFinite {j : τ.JNeg1 // τ.π j = i}
  rw [τ.fiberMultiset_eq_of_fintype i]
  intro x hx
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
  exact (τ.μ j.1).ne_zero

private theorem multiset_univ_map_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → γ) :
    (Finset.univ : Finset β).val.map g = (Finset.univ : Finset α).val.map (g ∘ e) := by
  have hu : (Finset.univ : Finset β) = (Finset.univ : Finset α).map e.toEmbedding :=
    (Finset.map_univ_equiv e).symm
  rw [hu, Finset.map_val, Multiset.map_map]
  rfl

private theorem fin_univ_val_eq_finRange (m : ℕ) :
    (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := by
  have h1 : (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  rw [← h1, List.toFinset_val, (List.nodup_finRange m).dedup]

/-- Recovering the fiber partitions of `ofIndexedPartitions J₀ P` gives back `P` identically. -/
@[simp] theorem fiberPartition_ofIndexedPartitions (J₀ : Type) [Finite J₀]
    (P : J₀ → Σ m : ℕ+, (m : ℕ).Partition) (i : J₀) :
    (ofIndexedPartitions J₀ P).fiberPartition i = P i := by
  let τ := ofIndexedPartitions J₀ P
  let _ := Fintype.ofFinite {q : τ.JNeg1 // τ.π q = i}
  let e : Fin (P i).2.parts.card ≃ {q : τ.JNeg1 // τ.π q = i} :=
    { toFun := fun k ↦ ⟨⟨i, k⟩, rfl⟩
      invFun := fun ⟨⟨i', k⟩, h⟩ ↦ by dsimp only [τ, ofIndexedPartitions] at h; subst h; exact k
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl }
  have hmult : τ.fiberMultiset i = (P i).2.parts := by
    rw [τ.fiberMultiset_eq_of_fintype i, multiset_univ_map_equiv e, fin_univ_val_eq_finRange,
      Multiset.map_coe]
    have hfn : ((List.finRange (P i).2.parts.card).map
        ((fun j : {q : τ.JNeg1 // τ.π q = i} ↦ (τ.μ j.1 : ℕ)) ∘ e)) =
        (P i).2.parts.sort (· ≤ ·) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
        rfl
    rw [hfn, Multiset.sort_eq]
  have hm_eq : (τ.fiberPartition i).1 = (P i).1 :=
    Subtype.ext ((congrArg Multiset.sum hmult).trans (P i).2.parts_sum)
  refine Sigma.ext hm_eq ?_
  have hheq : ∀ (a b : ℕ+) (hab : a = b) (Pa : (a : ℕ).Partition) (Pb : (b : ℕ).Partition),
      Pa.parts = Pb.parts → HEq Pa Pb := by
    intro a b hab Pa Pb hp; subst hab; exact heq_of_eq (Nat.Partition.ext hp)
  exact hheq _ _ hm_eq _ _ ((τ.fiberPartition_parts i).trans hmult)

/-- Isomorphisms of tame fission trees preserve fiber partitions along `equiv₀`. -/
theorem Iso.fiberPartition_eq {τ₁ τ₂ : TameFissionTree} (e : Iso τ₁ τ₂) (i : τ₁.J₀) :
    τ₂.fiberPartition (e.equiv₀ i) = τ₁.fiberPartition i := by
  let _ := Fintype.ofFinite {j : τ₁.JNeg1 // τ₁.π j = i}
  let _ := Fintype.ofFinite {j : τ₂.JNeg1 // τ₂.π j = e.equiv₀ i}
  let ef : {j : τ₁.JNeg1 // τ₁.π j = i} ≃ {j : τ₂.JNeg1 // τ₂.π j = e.equiv₀ i} :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨e.equivNeg1 j, by
        have hc := congrFun e.comm j
        dsimp only [Function.comp_apply] at hc
        rw [← hc, hj]⟩
      invFun := fun ⟨j', hj'⟩ ↦ ⟨e.equivNeg1.symm j', e.equiv₀.injective (by
        have hc := congrFun e.comm (e.equivNeg1.symm j')
        dsimp only [Function.comp_apply] at hc
        rw [Equiv.apply_symm_apply] at hc
        exact hc.trans hj')⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.equivNeg1.symm_apply_apply j)
      right_inv := fun ⟨j', _⟩ ↦ Subtype.ext (e.equivNeg1.apply_symm_apply j') }
  have hmult : τ₂.fiberMultiset (e.equiv₀ i) = τ₁.fiberMultiset i := by
    rw [τ₂.fiberMultiset_eq_of_fintype, τ₁.fiberMultiset_eq_of_fintype, multiset_univ_map_equiv ef]
    refine Multiset.map_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
    dsimp only [ef, Function.comp_apply]
    exact congrArg PNat.val (e.μ_comm j)
  have hm_eq : (τ₂.fiberPartition (e.equiv₀ i)).1 = (τ₁.fiberPartition i).1 :=
    Subtype.ext (by dsimp only [fiberPartition]; rw [hmult])
  refine Sigma.ext hm_eq ?_
  have hheq : ∀ (a b : ℕ+) (hab : a = b) (Pa : (a : ℕ).Partition) (Pb : (b : ℕ).Partition),
      Pa.parts = Pb.parts → HEq Pa Pb := by
    intro a b hab Pa Pb hp; subst hab; exact heq_of_eq (Nat.Partition.ext hp)
  exact hheq _ _ hm_eq _ _ (by rw [fiberPartition_parts, fiberPartition_parts, hmult])

/-- Any list permutation induces an index bijection preserving elements. -/
theorem exists_finEquiv_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _ :: _, _ :: _, .cons _ h => by
    obtain ⟨e, he⟩ := exists_finEquiv_of_perm h
    refine ⟨{ toFun := Fin.cases 0 fun j ↦ (e j).succ
              invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
              left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
              right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i },
      fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | _ :: _ :: _, _ :: _ :: _, .swap _ _ _ =>
    ⟨{ toFun := fun ⟨i, hi⟩ ↦ match i with
         | 0 => ⟨1, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | 1 => ⟨0, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | k + 2 => ⟨k + 2, hi⟩
       invFun := fun ⟨i, hi⟩ ↦ match i with
         | 0 => ⟨1, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | 1 => ⟨0, by dsimp only [List.length_cons] at hi ⊢; omega⟩
         | k + 2 => ⟨k + 2, hi⟩
       left_inv := fun ⟨i, _⟩ ↦ by rcases i with _ | _ | _ <;> rfl
       right_inv := fun ⟨i, _⟩ ↦ by rcases i with _ | _ | _ <;> rfl },
      fun ⟨i, _⟩ ↦ by rcases i with _ | _ | _ <;> rfl⟩
  | _, _, .trans h₁ h₂ => by
    obtain ⟨e₁, he₁⟩ := exists_finEquiv_of_perm h₁
    obtain ⟨e₂, he₂⟩ := exists_finEquiv_of_perm h₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- **Lemma 12 (`counting.tex:1635–1636`, round-trip isomorphism)**: every tame fission tree `τ`
is canonically isomorphic to `ofIndexedPartitions τ.J₀ τ.fiberPartition`. -/
noncomputable def isoOfIndexedPartitions (τ : TameFissionTree) :
    Iso (ofIndexedPartitions τ.J₀ τ.fiberPartition) τ := by
  classical
  have hfiber_equiv : ∀ i : τ.J₀,
      ∃ e : Fin (τ.fiberPartition i).2.parts.card ≃ {j : τ.JNeg1 // τ.π j = i},
        ∀ k : Fin (τ.fiberPartition i).2.parts.card,
          τ.μ (e k).1 = (ofIndexedPartitions τ.J₀ τ.fiberPartition).μ ⟨i, k⟩ := by
    intro i
    let _ := Fintype.ofFinite {j : τ.JNeg1 // τ.π j = i}
    let Lf : List {j : τ.JNeg1 // τ.π j = i} :=
      (Finset.univ : Finset {j : τ.JNeg1 // τ.π j = i}).toList
    have hLf_nodup : Lf.Nodup := Finset.nodup_toList _
    have hLf_mem : ∀ x : {j : τ.JNeg1 // τ.π j = i}, x ∈ Lf :=
      fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x)
    let eLf : Fin Lf.length ≃ {j : τ.JNeg1 // τ.π j = i} :=
      Equiv.ofBijective (fun k : Fin Lf.length ↦ Lf[k])
        ⟨fun a b hab ↦ (List.nodup_iff_injective_getElem.mp hLf_nodup) hab,
         fun x ↦ by
           obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (hLf_mem x)
           exact ⟨⟨k, hk⟩, hkx⟩⟩
    have hperm : ((τ.fiberPartition i).2.parts.sort (· ≤ ·)).Perm
        (Lf.map fun j ↦ (τ.μ j.1 : ℕ)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, fiberPartition_parts,
        τ.fiberMultiset_eq_of_fintype i]
      dsimp only [Lf]
      rw [← Multiset.map_coe, Finset.coe_toList]
    obtain ⟨eP, heP⟩ := exists_finEquiv_of_perm hperm
    have hlen1 : ((τ.fiberPartition i).2.parts.sort (· ≤ ·)).length =
        (τ.fiberPartition i).2.parts.card := Multiset.length_sort _
    have hlen2 : (Lf.map fun j ↦ (τ.μ j.1 : ℕ)).length = Lf.length := List.length_map _
    let σ : Fin (τ.fiberPartition i).2.parts.card ≃ Fin Lf.length :=
      (finCongr hlen1.symm).trans (eP.trans (finCongr hlen2))
    refine ⟨σ.trans eLf, fun k ↦ Subtype.ext ?_⟩
    have hk_lt : k.val < ((τ.fiberPartition i).2.parts.sort (· ≤ ·)).length := by
      rw [hlen1]; exact k.isLt
    have hstep : ((τ.fiberPartition i).2.parts.sort (· ≤ ·))[k.val]'hk_lt =
        (Lf.map fun j ↦ (τ.μ j.1 : ℕ))[(eP ⟨k.val, hk_lt⟩).val] := heP ⟨k.val, hk_lt⟩
    dsimp only [σ, eLf, Equiv.trans_apply]
    change (τ.μ Lf[(eP ⟨k.val, hk_lt⟩).val].1 : ℕ) =
      ((τ.fiberPartition i).2.parts.sort (· ≤ ·))[k.val]'hk_lt
    rw [hstep, List.getElem_map]
  choose ef hef using hfiber_equiv
  let eTotal : (Σ i : τ.J₀, Fin (τ.fiberPartition i).2.parts.card) ≃ τ.JNeg1 :=
    (Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv τ.π)
  exact
    { equiv₀ := Equiv.refl τ.J₀
      equivNeg1 := eTotal
      comm := by
        ext ⟨i, k⟩
        exact ((ef i k).2).symm
      μ_comm := fun ⟨i, k⟩ ↦ hef i k }

/-- Canonical representative of a tame fission tree on `Fin size₀` and `Fin sizeNeg1`. -/
structure CanonicalTameFissionTree where
  /-- Number of residual eigenspaces. -/
  size₀ : ℕ
  /-- Number of Jordan blocks. -/
  sizeNeg1 : ℕ
  /-- Surjective parent map from Jordan blocks to residual eigenspaces. -/
  π : Fin sizeNeg1 → Fin size₀
  surjective_π : Function.Surjective π
  /-- Positive Jordan block sizes. -/
  μ : Fin sizeNeg1 → ℕ+

/-- Realize a `CanonicalTameFissionTree` as a `TameFissionTree`. -/
def CanonicalTameFissionTree.toTameFissionTree
    (C : CanonicalTameFissionTree) : TameFissionTree where
  J₀ := Fin C.size₀
  JNeg1 := Fin C.sizeNeg1
  finiteJ₀ := Finite.of_fintype _
  finiteJNeg1 := Finite.of_fintype _
  π := C.π
  surjective_π := C.surjective_π
  μ := C.μ

/-- Canonize a `TameFissionTree`. -/
noncomputable def toCanonical (τ : TameFissionTree) : CanonicalTameFissionTree :=
  let _ := Fintype.ofFinite τ.J₀
  let _ := Fintype.ofFinite τ.JNeg1
  let e₀ := Fintype.equivFin τ.J₀
  let eNeg1 := Fintype.equivFin τ.JNeg1
  { size₀ := Fintype.card τ.J₀
    sizeNeg1 := Fintype.card τ.JNeg1
    π := e₀ ∘ τ.π ∘ eNeg1.symm
    surjective_π := e₀.surjective.comp (τ.surjective_π.comp eNeg1.symm.surjective)
    μ := τ.μ ∘ eNeg1.symm }

/-- Canonical isomorphism `τ ≃ τ.toCanonical.toTameFissionTree`. -/
noncomputable def isoToCanonical (τ : TameFissionTree) :
    Iso τ τ.toCanonical.toTameFissionTree :=
  let _ := Fintype.ofFinite τ.J₀
  let _ := Fintype.ofFinite τ.JNeg1
  let e₀ := Fintype.equivFin τ.J₀
  let eNeg1 := Fintype.equivFin τ.JNeg1
  { equiv₀ := e₀
    equivNeg1 := eNeg1
    comm := by
      ext j
      change e₀ (τ.π j) = (e₀ ∘ τ.π ∘ eNeg1.symm) (eNeg1 j)
      simp
    μ_comm := fun j ↦ by
      change (τ.μ ∘ eNeg1.symm) (eNeg1 j) = τ.μ j
      simp }

end TameFissionTree

/-- Setoid of isomorphism on `TameFissionTree.CanonicalTameFissionTree`. -/
def canonicalTameFissionTreeSetoid :
    Setoid TameFissionTree.CanonicalTameFissionTree where
  r C₁ C₂ := Nonempty (TameFissionTree.Iso C₁.toTameFissionTree C₂.toTameFissionTree)
  iseqv :=
    { refl := fun C ↦ ⟨TameFissionTree.Iso.refl C.toTameFissionTree⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of tame fission trees. -/
abbrev TameFissionTreeClass : Type := Quotient canonicalTameFissionTreeSetoid

namespace TameFissionTreeClass

/-- Quotient class of a tame fission tree. -/
noncomputable def of (τ : TameFissionTree) : TameFissionTreeClass :=
  Quotient.mk canonicalTameFissionTreeSetoid τ.toCanonical

theorem of_eq_iff {τ₁ τ₂ : TameFissionTree} :
    of τ₁ = of τ₂ ↔ Nonempty (TameFissionTree.Iso τ₁ τ₂) := by
  rw [of, of, Quotient.eq]
  change Nonempty (TameFissionTree.Iso _ _) ↔ Nonempty (TameFissionTree.Iso τ₁ τ₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨(τ₁.isoToCanonical.trans e).trans τ₂.isoToCanonical.symm⟩,
    fun ⟨e⟩ ↦ ⟨(τ₁.isoToCanonical.symm.trans e).trans τ₂.isoToCanonical⟩⟩

theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  refine ⟨C.toTameFissionTree, Quotient.sound (s := canonicalTameFissionTreeSetoid) ?_⟩
  exact ⟨C.toTameFissionTree.isoToCanonical.symm⟩

/-- Rank of a tame fission tree isomorphism class. -/
noncomputable def rank (c : TameFissionTreeClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toTameFissionTree.rank) fun _ _ ⟨e⟩ ↦ e.rank_eq

/-- Whether a tame fission tree isomorphism class is semisimple. -/
def IsSemisimple (c : TameFissionTreeClass) : Prop :=
  Quotient.liftOn c (fun C ↦ C.toTameFissionTree.IsSemisimple)
    fun _ _ ⟨e⟩ ↦ propext e.isSemisimple_iff

@[simp] theorem rank_of (τ : TameFissionTree) : (of τ).rank = τ.rank :=
  τ.isoToCanonical.rank_eq.symm

@[simp] theorem isSemisimple_of (τ : TameFissionTree) : (of τ).IsSemisimple ↔ τ.IsSemisimple :=
  τ.isoToCanonical.isSemisimple_iff.symm

end TameFissionTreeClass

/-! ### Definition 13 & Lemma 14: Extended fission trees and height shift by 2 -/

/-- **Definition 13 (`counting.tex:1646–1655`)**: an untwisted extended fission tree $\widehat{\cT}$
consists of an untwisted weighted fission tree $\cT$ together with a tame fission tree $\tau_i$ of
rank $n_i = \mathrm{mult}(i)$ at each leaf $i \in J_1$. -/
structure ExtendedFissionTree extends WeightedFissionTree where
  /-- Tame fission tree attached to each leaf `i : J 1`. -/
  tame : J 1 → TameFissionTree
  /-- Compatibility of leaf multiplicity and tame fission tree rank (`n_i = rank(τ_i)`). -/
  rank_tame : ∀ i : J 1, (tame i).rank = (mult i : ℕ)

instance (E : ExtendedFissionTree) (h : ℕ+) : Finite (E.J h) := E.finiteJ h

namespace ExtendedFissionTree

/-- An extended fission tree is *semisimple* if each leaf tame fission tree $\tau_i$ is semisimple
(`counting.tex:1652`). -/
def IsSemisimple (E : ExtendedFissionTree) : Prop :=
  ∀ i : E.J 1, (E.tame i).IsSemisimple

/-- Isomorphism of extended fission trees. -/
structure Iso (E₁ E₂ : ExtendedFissionTree) where
  /-- Isomorphism of underlying weighted fission trees. -/
  toWeightedIso : WeightedFissionTree.Iso E₁.toWeightedFissionTree E₂.toWeightedFissionTree
  /-- Isomorphism between corresponding leaf tame fission trees. -/
  tameIso : ∀ i : E₁.J 1,
    TameFissionTree.Iso (E₁.tame i) (E₂.tame (toWeightedIso.levelEquiv 1 i))

/-- Identity isomorphism of an extended fission tree. -/
def Iso.refl (E : ExtendedFissionTree) : Iso E E where
  toWeightedIso := WeightedFissionTree.Iso.refl E.toWeightedFissionTree
  tameIso i := TameFissionTree.Iso.refl (E.tame i)

/-- Symmetry of extended fission tree isomorphisms. -/
def Iso.symm {E₁ E₂ : ExtendedFissionTree} (e : Iso E₁ E₂) : Iso E₂ E₁ where
  toWeightedIso := e.toWeightedIso.symm
  tameIso j :=
    let i := (e.toWeightedIso.levelEquiv 1).symm j
    (TameFissionTree.Iso.ofEq (congrArg E₂.tame (Equiv.apply_symm_apply _ j)).symm).trans
      (e.tameIso i).symm

/-- Transitivity of extended fission tree isomorphisms. -/
def Iso.trans {E₁ E₂ E₃ : ExtendedFissionTree} (e₁ : Iso E₁ E₂) (e₂ : Iso E₂ E₃) : Iso E₁ E₃ where
  toWeightedIso := e₁.toWeightedIso.trans e₂.toWeightedIso
  tameIso i := (e₁.tameIso i).trans (e₂.tameIso (e₁.toWeightedIso.levelEquiv 1 i))

theorem Iso.isSemisimple_iff {E₁ E₂ : ExtendedFissionTree} (e : Iso E₁ E₂) :
    E₁.IsSemisimple ↔ E₂.IsSemisimple := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · let i := (e.toWeightedIso.levelEquiv 1).symm j
    have hij : e.toWeightedIso.levelEquiv 1 i = j := Equiv.apply_symm_apply _ _
    rw [← hij]
    exact (e.tameIso i).isSemisimple_iff.mp (h i)
  · exact (e.tameIso i).isSemisimple_iff.mpr (h (e.toWeightedIso.levelEquiv 1 i))

/-- Canonical representative of an extended fission tree. -/
structure CanonicalExtendedFissionTree extends
    WeightedFissionTree.CanonicalWeightedFissionTree where
  /-- Canonical tame fission tree attached to each leaf. -/
  tame : Fin (size 1) → TameFissionTree.CanonicalTameFissionTree
  rank_tame : ∀ i : Fin (size 1), (tame i).toTameFissionTree.rank = (mult i : ℕ)

/-- Realize a `CanonicalExtendedFissionTree` as an `ExtendedFissionTree`. -/
def CanonicalExtendedFissionTree.toExtendedFissionTree
    (C : CanonicalExtendedFissionTree) : ExtendedFissionTree where
  toWeightedFissionTree := C.toWeightedFissionTree
  tame i := (C.tame i).toTameFissionTree
  rank_tame := C.rank_tame

/-- Canonize an `ExtendedFissionTree`. -/
noncomputable def toCanonical (E : ExtendedFissionTree) : CanonicalExtendedFissionTree where
  toCanonicalWeightedFissionTree := E.toWeightedFissionTree.toCanonical
  tame i :=
    let e : E.toWeightedFissionTree.toCanonical.toWeightedFissionTree.J 1 ≃
        E.toWeightedFissionTree.J 1 := E.toWeightedFissionTree.isoToCanonical.levelEquiv 1
    (E.tame (e i)).toCanonical
  rank_tame i := by
    let e : E.toWeightedFissionTree.toCanonical.toWeightedFissionTree.J 1 ≃
        E.toWeightedFissionTree.J 1 := E.toWeightedFissionTree.isoToCanonical.levelEquiv 1
    rw [← TameFissionTree.Iso.rank_eq (TameFissionTree.isoToCanonical (E.tame (e i)))]
    exact E.rank_tame (e i)

/-- Canonical isomorphism `E.toCanonical.toExtendedFissionTree ≃ E`. -/
noncomputable def isoToCanonical (E : ExtendedFissionTree) :
    Iso E.toCanonical.toExtendedFissionTree E where
  toWeightedIso := E.toWeightedFissionTree.isoToCanonical
  tameIso i := by
    dsimp only [toCanonical, CanonicalExtendedFissionTree.toExtendedFissionTree]
    exact (TameFissionTree.isoToCanonical _).symm

end ExtendedFissionTree

/-- Setoid of isomorphism on `ExtendedFissionTree.CanonicalExtendedFissionTree`. -/
def canonicalExtendedFissionTreeSetoid :
    Setoid ExtendedFissionTree.CanonicalExtendedFissionTree where
  r C₁ C₂ := Nonempty (ExtendedFissionTree.Iso C₁.toExtendedFissionTree C₂.toExtendedFissionTree)
  iseqv :=
    { refl := fun C ↦ ⟨ExtendedFissionTree.Iso.refl C.toExtendedFissionTree⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of untwisted extended fission trees. -/
abbrev ExtendedFissionTreeClass : Type := Quotient canonicalExtendedFissionTreeSetoid

namespace ExtendedFissionTreeClass

/-- Quotient class of an extended fission tree. -/
noncomputable def of (E : ExtendedFissionTree) : ExtendedFissionTreeClass :=
  Quotient.mk canonicalExtendedFissionTreeSetoid E.toCanonical

theorem of_eq_iff {E₁ E₂ : ExtendedFissionTree} :
    of E₁ = of E₂ ↔ Nonempty (ExtendedFissionTree.Iso E₁ E₂) := by
  rw [of, of, Quotient.eq]
  change Nonempty (ExtendedFissionTree.Iso _ _) ↔ Nonempty (ExtendedFissionTree.Iso E₁ E₂)
  exact ⟨fun ⟨e⟩ ↦ ⟨(E₁.isoToCanonical.symm.trans e).trans E₂.isoToCanonical⟩,
    fun ⟨e⟩ ↦ ⟨(E₁.isoToCanonical.trans e).trans E₂.isoToCanonical.symm⟩⟩

theorem surjective_of : Function.Surjective of := by
  intro c
  obtain ⟨C, rfl⟩ := Quotient.exists_rep c
  refine ⟨C.toExtendedFissionTree, Quotient.sound (s := canonicalExtendedFissionTreeSetoid) ?_⟩
  exact ⟨C.toExtendedFissionTree.isoToCanonical⟩

/-- Slope of an extended fission tree isomorphism class (`counting.tex:1653–1654`). -/
noncomputable def slope (c : ExtendedFissionTreeClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toFissionTree.slope)
    fun _ _ ⟨e⟩ ↦ e.toWeightedIso.toIso.slope_eq

/-- Rank of an extended fission tree isomorphism class. -/
noncomputable def rank (c : ExtendedFissionTreeClass) : ℕ :=
  Quotient.liftOn c (fun C ↦ C.toWeightedFissionTree.rank)
    fun _ _ ⟨e⟩ ↦ e.toWeightedIso.rank_eq

/-- Whether an extended fission tree isomorphism class is semisimple. -/
def IsSemisimple (c : ExtendedFissionTreeClass) : Prop :=
  Quotient.liftOn c (fun C ↦ C.toExtendedFissionTree.IsSemisimple)
    fun _ _ ⟨e⟩ ↦ propext e.isSemisimple_iff

@[simp] theorem slope_of (E : ExtendedFissionTree) : (of E).slope = E.slope :=
  E.isoToCanonical.toWeightedIso.toIso.slope_eq

@[simp] theorem rank_of (E : ExtendedFissionTree) : (of E).rank = E.rank :=
  E.isoToCanonical.toWeightedIso.rank_eq

@[simp] theorem isSemisimple_of (E : ExtendedFissionTree) :
    (of E).IsSemisimple ↔ E.IsSemisimple :=
  E.isoToCanonical.isSemisimple_iff

end ExtendedFissionTreeClass

/-- **Lemma 14 (`counting.tex:1662–1672`, forward height-shift-by-$2$ map)**:
shifts levels `-1, 0, 1, 2, ...` of an extended fission tree `E` to levels `1, 2, 3, 4, ...`
of an ordinary rank-$n$ untwisted weighted fission tree. -/
def shiftHeightByTwo (E : ExtendedFissionTree) : WeightedFissionTree where
  J h := match h with
    | ⟨1, _⟩ => Σ i : E.J 1, (E.tame i).JNeg1
    | ⟨2, _⟩ => Σ i : E.J 1, (E.tame i).J₀
    | ⟨h' + 3, _⟩ => E.J ⟨h' + 1, Nat.succ_pos h'⟩
  finiteJ h := by
    rcases h with ⟨_ | _ | _ | h', hp⟩
    · omega
    · exact @Finite.instSigma _ _ (E.finiteJ 1) (fun i ↦ (E.tame i).finiteJNeg1)
    · exact @Finite.instSigma _ _ (E.finiteJ 1) (fun i ↦ (E.tame i).finiteJ₀)
    · exact E.finiteJ ⟨h' + 1, Nat.succ_pos h'⟩
  π h := match h with
    | ⟨1, _⟩ => fun ⟨i, j⟩ ↦ ⟨i, (E.tame i).π j⟩
    | ⟨2, _⟩ => fun p ↦ p.1
    | ⟨h' + 3, _⟩ => E.π ⟨h' + 1, Nat.succ_pos h'⟩
  surjective_π h := by
    rcases h with ⟨_ | _ | _ | h', hp⟩
    · omega
    · rintro ⟨i, x⟩
      obtain ⟨j, hj⟩ := (E.tame i).surjective_π x
      exact ⟨⟨i, j⟩, Sigma.ext rfl (heq_of_eq hj)⟩
    · intro i
      have hpos : 0 < (E.tame i).rank := by rw [E.rank_tame i]; exact (E.mult i).pos
      let _ := Fintype.ofFinite (E.tame i).JNeg1
      have hne : Nonempty (E.tame i).JNeg1 := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        rw [(E.tame i).rank_eq_sum, Fintype.sum_empty] at hpos
        omega
      obtain ⟨j⟩ := hne
      exact ⟨⟨i, (E.tame i).π j⟩, rfl⟩
    · exact E.surjective_π ⟨h' + 1, Nat.succ_pos h'⟩
  eventually_card_one := by
    obtain ⟨N, hN⟩ := E.eventually_card_one
    refine ⟨N + 2, fun h hh ↦ ?_⟩
    rcases h with ⟨_ | _ | _ | h', hp⟩
    · omega
    · change (N : ℕ) + 2 ≤ 1 at hh; have := N.pos; omega
    · change (N : ℕ) + 2 ≤ 2 at hh; have := N.pos; omega
    · change Nat.card (E.J ⟨h' + 1, Nat.succ_pos h'⟩) = 1
      refine hN ⟨h' + 1, Nat.succ_pos h'⟩ ?_
      change (N : ℕ) ≤ h' + 1
      change (N : ℕ) + 2 ≤ h' + 3 at hh
      omega
  mult p := (E.tame p.1).μ p.2

theorem rank_shiftHeightByTwo (E : ExtendedFissionTree) :
    (shiftHeightByTwo E).rank = E.rank := by
  let _ := Fintype.ofFinite (E.J 1)
  let _ : ∀ i : E.J 1, Fintype (E.tame i).JNeg1 := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype ((shiftHeightByTwo E).J 1) := Sigma.instFintype
  rw [(shiftHeightByTwo E).rank_eq_sum, E.rank_eq_sum]
  change (∑ p : Σ i : E.J 1, (E.tame i).JNeg1, ((E.tame p.1).μ p.2 : ℕ)) =
    ∑ i : E.J 1, (E.mult i : ℕ)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (E.tame i).rank_eq_sum, E.rank_tame i]

theorem slope_shiftHeightByTwo_of_pos {E : ExtendedFissionTree} (hs : 1 ≤ E.slope) :
    (shiftHeightByTwo E).slope = E.slope + 2 := by
  rw [FissionTree.slope_eq_iff]
  refine ⟨?_, fun h hh ↦ ?_⟩
  · have heq : (E.slope + 2).succPNat = ⟨E.slope + 3, Nat.succ_pos _⟩ :=
      Subtype.ext (by change E.slope + 2 + 1 = E.slope + 3; omega)
    rw [heq]
    change Nat.card (E.J E.slope.succPNat) = 1
    exact ((E.toFissionTree.slope_eq_iff E.slope).mp rfl).1
  · rcases h with ⟨_ | _ | _ | h', hp⟩
    · omega
    · change 1 < Nat.card (Σ i : E.J 1, (E.tame i).JNeg1)
      let _ := Fintype.ofFinite (E.J 1)
      let _ : ∀ i : E.J 1, Fintype (E.tame i).JNeg1 := fun _ ↦ Fintype.ofFinite _
      let _ : Fintype (Σ i : E.J 1, (E.tame i).JNeg1) := Sigma.instFintype
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hsum : Fintype.card (E.J 1) ≤ ∑ i : E.J 1, Fintype.card (E.tame i).JNeg1 := by
        calc Fintype.card (E.J 1) = ∑ _ : E.J 1, 1 := by simp
          _ ≤ ∑ i : E.J 1, Fintype.card (E.tame i).JNeg1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hr := E.rank_tame i
            have hp' := (E.mult i).pos
            rw [(E.tame i).rank_eq_sum] at hr
            by_contra h0
            have hemp : IsEmpty (E.tame i).JNeg1 := Fintype.card_eq_zero_iff.mp (by omega)
            rw [Fintype.sum_empty] at hr
            omega
      have h2 := E.toFissionTree.two_le_card_J_of_le_slope (h := 1) (by change 1 ≤ E.slope; omega)
      rw [Nat.card_eq_fintype_card] at h2
      omega
    · change 1 < Nat.card (Σ i : E.J 1, (E.tame i).J₀)
      let _ := Fintype.ofFinite (E.J 1)
      let _ : ∀ i : E.J 1, Fintype (E.tame i).J₀ := fun _ ↦ Fintype.ofFinite _
      let _ : Fintype (Σ i : E.J 1, (E.tame i).J₀) := Sigma.instFintype
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hsum : Fintype.card (E.J 1) ≤ ∑ i : E.J 1, Fintype.card (E.tame i).J₀ := by
        calc Fintype.card (E.J 1) = ∑ _ : E.J 1, 1 := by simp
          _ ≤ ∑ i : E.J 1, Fintype.card (E.tame i).J₀ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hr := E.rank_tame i
            have hp' := (E.mult i).pos
            let _ := Fintype.ofFinite (E.tame i).JNeg1
            rw [(E.tame i).rank_eq_sum] at hr
            have hneNeg : Nonempty (E.tame i).JNeg1 := by
              by_contra hemp; rw [not_nonempty_iff] at hemp; rw [Fintype.sum_empty] at hr; omega
            obtain ⟨x⟩ := hneNeg
            exact Fintype.card_pos_iff.mpr ⟨(E.tame i).π x⟩
      have h2 := E.toFissionTree.two_le_card_J_of_le_slope (h := 1) (by change 1 ≤ E.slope; omega)
      rw [Nat.card_eq_fintype_card] at h2
      omega
    · change 1 < Nat.card (E.J ⟨h' + 1, Nat.succ_pos h'⟩)
      refine ((E.toFissionTree.slope_eq_iff E.slope).mp rfl).2 ⟨h' + 1, Nat.succ_pos h'⟩ ?_
      change h' + 1 ≤ E.slope
      change h' + 3 ≤ E.slope + 2 at hh
      omega

theorem slope_shiftHeightByTwo_le_two_of_zero {E : ExtendedFissionTree} (hs : E.slope = 0) :
    (shiftHeightByTwo E).slope ≤ 2 := by
  rw [FissionTree.slope_le_iff]
  change Nat.card (E.J 1) = 1
  exact E.toFissionTree.slope_eq_zero_iff.mp hs

/-- Total leaf multiplicity in the fiber above `i : W.J 3`. -/
noncomputable def fiberMultSum (W : WeightedFissionTree) (i : W.J 3) : ℕ+ :=
  let _ := Fintype.ofFinite {p : W.J 1 // W.π 2 (W.π 1 p) = i}
  ⟨∑ p : {p : W.J 1 // W.π 2 (W.π 1 p) = i}, (W.mult p.1 : ℕ), by
    obtain ⟨y, hy⟩ := W.surjective_π 2 i
    obtain ⟨p, hp⟩ := W.surjective_π 1 y
    have hmem : (⟨p, by rw [hp, hy]⟩ : {p : W.J 1 // W.π 2 (W.π 1 p) = i}) ∈ Finset.univ :=
      Finset.mem_univ _
    exact lt_of_lt_of_le (W.mult p).pos
      (Finset.single_le_sum (f := fun q : {p : W.J 1 // W.π 2 (W.π 1 p) = i} ↦ (W.mult q.1 : ℕ))
        (fun _ _ ↦ Nat.zero_le _) hmem)⟩

/-- **Lemma 14 (`counting.tex:1662–1672`, inverse height-shift-by-$2$ map)**:
chops off levels `1` and `2` of a weighted fission tree `W` to recover an extended fission tree
whose underlying tree is `W` at heights `≥ 3` and whose leaf tame fission trees are the fibers
of `W.π 1 : W.J 1 ↠ W.J 2` over `W.π 2 : W.J 2 ↠ W.J 3`. -/
noncomputable def unShiftHeightByTwo (W : WeightedFissionTree) : ExtendedFissionTree where
  J h := W.J (h + 2)
  finiteJ h := W.finiteJ (h + 2)
  π h x := W.π (h + 2) x
  surjective_π h := W.surjective_π (h + 2)
  eventually_card_one := by
    obtain ⟨N, hN⟩ := W.eventually_card_one
    refine ⟨N, fun h hh ↦ hN (h + 2) ?_⟩
    change (N : ℕ) ≤ (h : ℕ) + 2; change (N : ℕ) ≤ (h : ℕ) at hh; omega
  mult i := fiberMultSum W i
  tame i :=
    { J₀ := {y : W.J 2 // W.π 2 y = i}
      JNeg1 := {p : W.J 1 // W.π 2 (W.π 1 p) = i}
      finiteJ₀ := Subtype.finite
      finiteJNeg1 := Subtype.finite
      π := fun ⟨p, hp⟩ ↦ ⟨W.π 1 p, hp⟩
      surjective_π := fun ⟨y, hy⟩ ↦ by
        obtain ⟨p, hp⟩ := W.surjective_π 1 y
        exact ⟨⟨p, by rw [hp, hy]⟩, Subtype.ext hp⟩
      μ := fun ⟨p, _⟩ ↦ W.mult p }
  rank_tame i := by
    let _ := Fintype.ofFinite {p : W.J 1 // W.π 2 (W.π 1 p) = i}
    rw [TameFissionTree.rank_eq_sum]
    rfl

theorem shiftHeightByTwo_J_add_two (E : ExtendedFissionTree) (h : ℕ+) :
    (shiftHeightByTwo E).J (h + 2) = E.J h := by
  have heq : h + 2 = ⟨(h : ℕ) - 1 + 3, Nat.succ_pos _⟩ :=
    Subtype.ext (by change (h : ℕ) + 2 = (h : ℕ) - 1 + 3; have := h.pos; omega)
  have hidx : (⟨(h : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = h :=
    Subtype.ext (by change (h : ℕ) - 1 + 1 = (h : ℕ); have := h.pos; omega)
  change (shiftHeightByTwo E).J (h + 2) = E.J h
  rw [heq]; dsimp only [shiftHeightByTwo]; rw [hidx]

theorem sigmaFiberSubtype_left_inv {α : Type*} {β : α → Type*} (i : α)
    (p : {q : Σ a : α, β a // q.1 = i}) :
    (⟨⟨i, p.2 ▸ p.1.2⟩, rfl⟩ : {q : Σ a : α, β a // q.1 = i}) = p := by
  rcases p with ⟨⟨j, x⟩, hj⟩
  subst hj
  rfl

/-- Equivalence between the fiber over `i` in `Σ a, β a` and `β i`. -/
def sigmaFiberSubtypeEquiv {α : Type*} (β : α → Type*) (i : α) :
    {q : Σ a : α, β a // q.1 = i} ≃ β i where
  toFun p := p.2 ▸ p.1.2
  invFun x := ⟨⟨i, x⟩, rfl⟩
  left_inv := sigmaFiberSubtype_left_inv i
  right_inv _ := rfl

theorem mult_unShift_shift_one (E : ExtendedFissionTree)
    (i : (shiftHeightByTwo E).J (1 + 2)) :
    E.mult ((shiftHeightByTwo_J_add_two E 1) ▸ i) =
      (unShiftHeightByTwo (shiftHeightByTwo E)).mult i := by
  have hcast : ((shiftHeightByTwo_J_add_two E 1) ▸ i : E.J 1) = i := rfl
  apply Subtype.ext
  change (E.mult ((shiftHeightByTwo_J_add_two E 1) ▸ i) : ℕ) =
    ((unShiftHeightByTwo (shiftHeightByTwo E)).mult i : ℕ)
  rw [hcast]
  have hr1 := (unShiftHeightByTwo (shiftHeightByTwo E)).rank_tame i
  have hr2 := E.rank_tame i
  rw [← hr1, ← hr2]
  let _ := Fintype.ofFinite ((unShiftHeightByTwo (shiftHeightByTwo E)).tame i).JNeg1
  let _ := Fintype.ofFinite (E.tame i).JNeg1
  let _ := Fintype.ofFinite {q : Σ j : E.J 1, (E.tame j).JNeg1 // q.1 = i}
  rw [TameFissionTree.rank_eq_sum, TameFissionTree.rank_eq_sum]
  refine (Fintype.sum_equiv (sigmaFiberSubtypeEquiv (fun j ↦ (E.tame j).JNeg1) i) _ _
    fun ⟨⟨j, x⟩, hj⟩ ↦ ?_).symm
  subst hj; rfl

/-- Round-trip isomorphism `unShiftHeightByTwo (shiftHeightByTwo E) ≃ E`. -/
noncomputable def isoUnShiftShift (E : ExtendedFissionTree) :
    ExtendedFissionTree.Iso (unShiftHeightByTwo (shiftHeightByTwo E)) E where
  toWeightedIso :=
    { levelEquiv := fun h ↦ Equiv.cast (shiftHeightByTwo_J_add_two E h)
      comm := fun h x ↦ by
        rcases h with ⟨_ | h', hp⟩
        · omega
        · rfl
      mult_comm := fun i ↦ mult_unShift_shift_one E i }
  tameIso i :=
    { equiv₀ := sigmaFiberSubtypeEquiv (fun j ↦ (E.tame j).J₀) i
      equivNeg1 := sigmaFiberSubtypeEquiv (fun j ↦ (E.tame j).JNeg1) i
      comm := by
        ext ⟨⟨j, x⟩, hj⟩
        subst hj; rfl
      μ_comm := fun ⟨⟨j, x⟩, hj⟩ ↦ by
        subst hj; rfl }

theorem W_J_succ_add_two (W : WeightedFissionTree) (h' : ℕ) (hp : 0 < h' + 3) :
    W.J (⟨h' + 1, Nat.succ_pos h'⟩ + (2 : ℕ+)) = W.J ⟨h' + 3, hp⟩ :=
  congrArg W.J (Subtype.ext rfl)

/-- Equivalence between the total space of fibers of `f : α → β` and `α`. -/
def totalFiberEquiv {α β : Type*} (f : α → β) :
    (Σ b : β, {a : α // f a = b}) ≃ α where
  toFun p := p.2.1
  invFun a := ⟨f a, ⟨a, rfl⟩⟩
  left_inv p := by rcases p with ⟨b, ⟨a, ha⟩⟩; subst ha; rfl
  right_inv _ := rfl

/-- Round-trip isomorphism `shiftHeightByTwo (unShiftHeightByTwo W) ≃ W`. -/
noncomputable def isoShiftUnShift (W : WeightedFissionTree) :
    WeightedFissionTree.Iso (shiftHeightByTwo (unShiftHeightByTwo W)) W where
  levelEquiv h := match h with
    | ⟨1, _⟩ => totalFiberEquiv (fun p : W.J 1 ↦ W.π 2 (W.π 1 p))
    | ⟨2, _⟩ => totalFiberEquiv (W.π 2)
    | ⟨h' + 3, hp⟩ => Equiv.cast (W_J_succ_add_two W h' hp)
  comm h x := by
    rcases h with ⟨_ | _ | _ | h', hp⟩
    · omega
    · rcases x with ⟨i, ⟨p, hp⟩⟩; rfl
    · rcases x with ⟨i, ⟨y, hy⟩⟩; exact hy.symm
    · rfl
  mult_comm x := by
    rcases x with ⟨i, ⟨p, hp⟩⟩; rfl

/-- Quotient-level height-shift-by-$2$ map. -/
noncomputable def shiftHeightByTwoClass (c : ExtendedFissionTreeClass) :
    WeightedFissionTreeClass :=
  WeightedFissionTreeClass.of
    (shiftHeightByTwo
      (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c).toExtendedFissionTree)

/-- Quotient-level inverse height-shift-by-$2$ map. -/
noncomputable def unShiftHeightByTwoClass (c : WeightedFissionTreeClass) :
    ExtendedFissionTreeClass :=
  ExtendedFissionTreeClass.of
    (unShiftHeightByTwo
      (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c).toWeightedFissionTree)

private theorem shiftHeightByTwoClass_of (E : ExtendedFissionTree) :
    shiftHeightByTwoClass (ExtendedFissionTreeClass.of E) =
      WeightedFissionTreeClass.of (shiftHeightByTwo E) := by
  unfold shiftHeightByTwoClass
  let E' := (Quotient.out (s := canonicalExtendedFissionTreeSetoid)
    (ExtendedFissionTreeClass.of E)).toExtendedFissionTree
  have hE : ExtendedFissionTreeClass.of E' = ExtendedFissionTreeClass.of E :=
    (Quotient.sound (s := canonicalExtendedFissionTreeSetoid) ⟨E'.isoToCanonical⟩).trans
      (Quotient.out_eq (s := canonicalExtendedFissionTreeSetoid) _)
  obtain ⟨eE⟩ := ExtendedFissionTreeClass.of_eq_iff.mp hE
  exact (WeightedFissionTreeClass.of_eq_iff
    (T₁ := shiftHeightByTwo E') (T₂ := shiftHeightByTwo E)).mpr
    (Nonempty.intro {
    levelEquiv := fun h ↦ match h with
      | ⟨1, _⟩ => Equiv.sigmaCongr (eE.toWeightedIso.levelEquiv 1) fun i ↦
          (eE.tameIso i).equivNeg1
      | ⟨2, _⟩ => Equiv.sigmaCongr (eE.toWeightedIso.levelEquiv 1) fun i ↦
          (eE.tameIso i).equiv₀
      | ⟨h' + 3, _⟩ => eE.toWeightedIso.levelEquiv ⟨h' + 1, Nat.succ_pos h'⟩
    comm := fun h x ↦ by
      rcases h with ⟨_ | _ | _ | h', hp⟩
      · omega
      · rcases x with ⟨i, j⟩
        dsimp only [shiftHeightByTwo]
        refine Sigma.ext rfl ?_
        exact heq_of_eq (congrFun (eE.tameIso i).comm j)
      · rcases x with ⟨i, y⟩; rfl
      · exact eE.toWeightedIso.comm ⟨h' + 1, Nat.succ_pos h'⟩ x
    mult_comm := fun ⟨i, j⟩ ↦ (eE.tameIso i).μ_comm j })

private def isoFiber2 {W' W : WeightedFissionTree} (eW : WeightedFissionTree.Iso W' W)
    (i : W'.J 3) :
    {p : W'.J 1 // W'.π 2 (W'.π 1 p) = i} ≃ {p : W.J 1 // W.π 2 (W.π 1 p) = eW.levelEquiv 3 i} where
  toFun := fun ⟨p, hp⟩ ↦ ⟨eW.levelEquiv 1 p, by
    have hc1 : eW.levelEquiv 2 (W'.π 1 p) = W.π 1 (eW.levelEquiv 1 p) := eW.comm 1 p
    have hc2 : eW.levelEquiv 3 (W'.π 2 (W'.π 1 p)) =
        W.π 2 (eW.levelEquiv 2 (W'.π 1 p)) := eW.comm 2 _
    rw [← hc1, ← hc2, hp]⟩
  invFun := fun ⟨q, hq⟩ ↦ ⟨(eW.levelEquiv 1).symm q, by
    apply (eW.levelEquiv 3).injective
    have hc1 : eW.levelEquiv 2 (W'.π 1 ((eW.levelEquiv 1).symm q)) =
        W.π 1 (eW.levelEquiv 1 ((eW.levelEquiv 1).symm q)) := eW.comm 1 _
    have hc2 : eW.levelEquiv 3 (W'.π 2 (W'.π 1 ((eW.levelEquiv 1).symm q))) =
        W.π 2 (eW.levelEquiv 2 (W'.π 1 ((eW.levelEquiv 1).symm q))) := eW.comm 2 _
    rw [Equiv.apply_symm_apply] at hc1
    rw [hc1] at hc2
    exact hc2.trans hq⟩
  left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _)

private theorem unShiftHeightByTwoClass_of (W : WeightedFissionTree) :
    unShiftHeightByTwoClass (WeightedFissionTreeClass.of W) =
      ExtendedFissionTreeClass.of (unShiftHeightByTwo W) := by
  unfold unShiftHeightByTwoClass
  let W' := (Quotient.out (s := canonicalWeightedFissionTreeSetoid)
    (WeightedFissionTreeClass.of W)).toWeightedFissionTree
  have hW : WeightedFissionTreeClass.of W' = WeightedFissionTreeClass.of W :=
    (Quotient.sound (s := canonicalWeightedFissionTreeSetoid) ⟨W'.isoToCanonical⟩).trans
      (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) _)
  obtain ⟨eW⟩ := WeightedFissionTreeClass.of_eq_iff.mp hW
  exact (ExtendedFissionTreeClass.of_eq_iff
    (E₁ := unShiftHeightByTwo W') (E₂ := unShiftHeightByTwo W)).mpr
    (Nonempty.intro {
    toWeightedIso :=
      { levelEquiv := fun h ↦ eW.levelEquiv (h + 2)
        comm := fun h x ↦ eW.comm (h + 2) x
        mult_comm := fun (i : (unShiftHeightByTwo W').J 1) ↦ by
          apply Subtype.ext
          change ((unShiftHeightByTwo W).mult (eW.levelEquiv (1 + 2) i) : ℕ) =
            ((unShiftHeightByTwo W').mult i : ℕ)
          rw [← (unShiftHeightByTwo W').rank_tame i,
            ← (unShiftHeightByTwo W).rank_tame (eW.levelEquiv (1 + 2) i)]
          let _ : Fintype ((unShiftHeightByTwo W').tame i).JNeg1 := Fintype.ofFinite _
          let _ : Fintype ((unShiftHeightByTwo W).tame (eW.levelEquiv (1 + 2) i)).JNeg1 :=
            Fintype.ofFinite _
          let _ := Fintype.ofFinite {p : W'.J 1 // W'.π 2 (W'.π 1 p) = i}
          let _ := Fintype.ofFinite {p : W.J 1 // W.π 2 (W.π 1 p) = eW.levelEquiv 3 i}
          rw [TameFissionTree.rank_eq_sum, TameFissionTree.rank_eq_sum]
          exact (Fintype.sum_equiv (isoFiber2 eW i)
            (fun p ↦ (W'.mult p.1 : ℕ)) (fun q ↦ (W.mult q.1 : ℕ))
            fun ⟨p, _⟩ ↦ congrArg PNat.val (eW.mult_comm p).symm).symm }
    tameIso := fun (i : W'.J 3) ↦
      { equiv₀ :=
          { toFun := fun ⟨y, hy⟩ ↦ ⟨eW.levelEquiv 2 y, by
              have hc2 : eW.levelEquiv 3 (W'.π 2 y) = W.π 2 (eW.levelEquiv 2 y) := eW.comm 2 y
              rw [← hc2, hy]
              exact rfl⟩
            invFun := fun ⟨z, hz⟩ ↦ ⟨(eW.levelEquiv 2).symm z, by
              apply (eW.levelEquiv 3).injective
              have hc2 : eW.levelEquiv 3 (W'.π 2 ((eW.levelEquiv 2).symm z)) =
                  W.π 2 (eW.levelEquiv 2 ((eW.levelEquiv 2).symm z)) := eW.comm 2 _
              rw [Equiv.apply_symm_apply] at hc2
              exact hc2.trans hz⟩
            left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
            right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
        equivNeg1 := isoFiber2 eW i
        comm := by
          ext ⟨p, _⟩
          apply Subtype.ext
          exact eW.comm 1 p
        μ_comm := fun ⟨p, _⟩ ↦ eW.mult_comm p } })

/-- **Lemma 14 (`counting.tex:1662–1672`)**: the height-shift-by-$2$ operation gives a bijection
between isomorphism classes of rank-$n$ untwisted extended fission trees and isomorphism classes
of rank-$n$ untwisted weighted fission trees. -/
noncomputable def extendedFissionTreeClassEquivWeightedFissionTreeClass (n : ℕ) :
    {c : ExtendedFissionTreeClass // c.rank = n} ≃
      {c : WeightedFissionTreeClass // c.rank = n} where
  toFun c :=
    ⟨shiftHeightByTwoClass c.1, by
      obtain ⟨E, hE⟩ := ExtendedFissionTreeClass.surjective_of c.1
      have hr : E.rank = n := by rw [← ExtendedFissionTreeClass.rank_of, hE]; exact c.2
      rw [← hE, shiftHeightByTwoClass_of, WeightedFissionTreeClass.rank_of,
        rank_shiftHeightByTwo, hr]⟩
  invFun c :=
    ⟨unShiftHeightByTwoClass c.1, by
      obtain ⟨W, hW⟩ := WeightedFissionTreeClass.surjective_of c.1
      have hr : W.rank = n := by rw [← WeightedFissionTreeClass.rank_of, hW]; exact c.2
      rw [← hW, unShiftHeightByTwoClass_of, ExtendedFissionTreeClass.rank_of]
      have hrs := rank_shiftHeightByTwo (unShiftHeightByTwo W)
      have hiso := (isoShiftUnShift W).rank_eq
      omega⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨E, hE⟩ := ExtendedFissionTreeClass.surjective_of c.1
    rw [← hE, shiftHeightByTwoClass_of, unShiftHeightByTwoClass_of]
    exact ExtendedFissionTreeClass.of_eq_iff.mpr ⟨isoUnShiftShift E⟩
  right_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨W, hW⟩ := WeightedFissionTreeClass.surjective_of c.1
    rw [← hW, unShiftHeightByTwoClass_of, shiftHeightByTwoClass_of]
    exact WeightedFissionTreeClass.of_eq_iff.mpr ⟨isoShiftUnShift W⟩

end Papers.arxiv_2410_23358
