module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2404_07881.Classification

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Asymptotic Gaussian Probability Space $\Omega$ and the $+, -$ Operators

Formalizes the asymptotic Gaussian probability space $\Omega$, the orthogonal Hermite tree basis
$(Z^\infty_\tau)_{\tau \in \mathcal{T}}$, the root extension/contraction linear operators
$+$ and $-$, their adjointness, and Gaussian Stein/Taylor contraction (`lem:taylor-expand`) from
`asymptotic-operations-new.tex` and `results-statement.tex` of Jones and Pesenti, *"Fourier
Analysis of Iterative Algorithms"* (`arXiv:2404.07881`).

## Main definitions

- `OmegaSpace`, `E_Omega`, `ZInf`, `omegaCoeff`, `omegaExpand`
- `plusOp`, `minusOp` (Definition `def:plus-minus-operators` extended linearly to $\Omega$)
- `IsGaussianState`

## Main results

- `rootedTree_autCard_eq_prod_branches`: exact automorphism count of a rooted tree from branches
- `E_Omega_ZInf_mul`: orthogonality $\mathbb{E}[Z^\infty_{\tau_1} Z^\infty_{\tau_2}] =
  \mathbf{1}_{\tau_1 = \tau_2} |\mathrm{Aut}(\tau_1)|$
- `sum_omegaExpand_smul_ZInf`: every $X \in \Omega$ expands uniquely in the $Z^\infty_\tau$ basis
- `minusOp_plusOp`, `plusOp_minusOp_orthog` (Fact `cor:pm-cancel`)
- `E_Omega_plusOp_mul` (Lemma `lem:adjoint`)
- `E_Omega_plusOp_mul_plusOp`, `E_Omega_minusOp_sq_le` (Lemma `cor:adjoint`)
- `minusOp_aeval_gaussian` (Lemma `lem:taylor-expand`)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Nat Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 0: Small Algebraic and Tree Helpers -/

private lemma mapDomain_apply_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (d : α →₀ ℕ) (a : α) : Finsupp.mapDomain f d (f a) = d a := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  by_cases ha : a ∈ d.support
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hne
      rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hne (hf h))]
    · intro h; exact absurd ha h
  · have h0 : d a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [h0]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
    rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hne (hf h))]

private lemma support_mapDomain_inj {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (d : α →₀ ℕ) :
    (Finsupp.mapDomain f d).support = d.support.image f := by
  ext y
  simp only [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    have h0 : Finsupp.mapDomain f d y = 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finsupp.single_apply, ite_eq_right (hnot x (Finsupp.mem_support_iff.mp hx))]
    exact hne h0
  · rintro ⟨x, hx, rfl⟩
    rw [mapDomain_apply_inj hf d x]
    exact hx

private lemma aeval_eq_of_vars {R σ S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f g : σ → S) (p : MvPolynomial σ R)
    (h : ∀ x ∈ p.vars, f x = g x) :
    MvPolynomial.aeval f p = MvPolynomial.aeval g p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hxvars : x ∈ p.vars :=
    (MvPolynomial.mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩
  dsimp only
  rw [h x hxvars]

private lemma vars_prod_subset {ι σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion (fun i ↦ (f i).vars) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)

/-- Every `OneBranchTree` is in particular a `RootedTree`. -/
theorem OneBranchTree.isTree (σ : OneBranchTree) : σ.1.IsTree := by
  rcases σ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a => exact hq.1

/-- Canonical coercion from `OneBranchTree` to `RootedTree`. -/
@[expose] def OneBranchTree.toRootedTree (σ : OneBranchTree) : RootedTree :=
  ⟨σ.1, σ.isTree⟩

theorem RootedTree.isProper (τ : RootedTree) : τ.1.IsProper := by
  rcases τ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a => exact hq.1

theorem RootedTree.isForest (τ : RootedTree) : τ.1.IsForest := by
  rcases τ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a => exact ⟨hq.1, hq.2.isAcyclic⟩

private lemma vectorDiagram_floating_empty_of_isTree {a : VectorDiagram} (ha : a.IsTree) :
    a.floatingVertsSet = ∅ := by
  ext v
  simp only [VectorDiagram.floatingVertsSet_eq, VectorDiagram.rootComponentSet_eq, Finset.mem_sdiff,
    Finset.mem_univ, true_and, mem_compOf_iff, Finset.notMem_empty, iff_false, not_not]
  exact ha.2.1 0 v

theorem RootedTree.numFloatingComponents_eq_zero (τ : RootedTree) :
    τ.1.numFloatingComponents = 0 := by
  classical
  rcases τ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a =>
    change (FourierDiagram.mk a).numFloatingComponents = 0
    rw [FourierDiagram.numFloatingComponents_mk]
    have hempty := vectorDiagram_floating_empty_of_isTree hq
    have hnv : a.floatingPart.numVerts = 0 := by
      change a.floatingVertsSet.card = 0; rw [hempty, Finset.card_empty]
    simp only [VectorDiagram.numFloatingComponents_eq, ScalarDiagram.numComponents_eq,
      componentsFinset_eq]
    rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro v; exact absurd v.isLt (by omega)

theorem RootedTree.numFloatingIsolatedComponents_eq_zero (τ : RootedTree) :
    τ.1.numFloatingIsolatedComponents = 0 := by
  classical
  rcases τ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a =>
    change (FourierDiagram.mk a).numFloatingIsolatedComponents = 0
    rw [FourierDiagram.numFloatingIsolatedComponents_mk]
    have hempty := vectorDiagram_floating_empty_of_isTree hq
    have hnv : a.floatingPart.numVerts = 0 := by
      change a.floatingVertsSet.card = 0; rw [hempty, Finset.card_empty]
    simp only [VectorDiagram.numFloatingIsolatedComponents_eq,
      ScalarDiagram.numIsolatedComponents_eq,
      componentsFinset_eq]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    obtain ⟨v, _, _⟩ := Finset.mem_image.mp hS
    exact absurd v.isLt (by omega)

theorem RootedTree.edgeWeight_eq_numNonRoot (τ : RootedTree) :
    τ.1.edgeWeight = τ.1.numNonRoot := by
  classical
  rcases τ with ⟨q, hq⟩
  induction q using Quotient.ind with
  | _ a =>
    change a.edgeWeight = a.numNonRoot
    have hcard_e := hq.2.card_edgeFinset
    have h1 : a.edgeWeight = a.edges1.card := by
      simp [VectorDiagram.edgeWeight_eq, hq.1.1]
    have h2 : a.edges1.card = a.underlyingGraph.edgeFinset.card := by
      have hnd : a.edges1.Nodup := hq.1.2.1
      have htoF : a.edges1.toFinset = a.underlyingGraph.edgeFinset := by
        ext e
        simp only [Multiset.mem_toFinset, SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with | _ u v =>
        have hall : a.allEdges = a.edges1 := by simp [VectorDiagram.allEdges_eq, hq.1.1]
        simp only [SimpleGraph.mem_edgeSet, VectorDiagram.underlyingGraph_adj_eq, hall]
        exact ⟨fun hmem ↦ ⟨fun heq ↦ hq.1.2.2 s(u, v) hmem
            (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl), hmem⟩,
          fun h ↦ h.2⟩
      rw [← htoF, Multiset.toFinset_card_of_nodup hnd]
    rw [h1, h2]
    have hcard_v : Fintype.card (Fin (a.numNonRoot + 1)) = a.numNonRoot + 1 := Fintype.card_fin _
    omega

/-- For any rooted tree $\tau \in \mathcal{T}$, `ZInfVectorPoly τ.1 i = ZInfRootedTreePoly τ i`. -/
theorem ZInfVectorPoly_rootedTree {ι : Type*} (τ : RootedTree) (i : ι) :
    ZInfVectorPoly τ.1 i = ZInfRootedTreePoly τ i := by
  classical
  let α : RootedForest := ⟨τ.1, τ.isForest⟩
  rw [ZInfVectorPoly_rootedForest α i]
  have hroot : RootedForest.rootComponent α = τ := by
    apply Subtype.ext
    rw [RootedForest.rootComponent_val]
    obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
    have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
    change τ.1.rootComponent = τ.1
    rw [← ha]
    change (FourierDiagram.mk a).rootComponent = FourierDiagram.mk a
    rw [FourierDiagram.rootComponent_mk]
    refine Quotient.sound ⟨?_⟩
    have hall : ∀ v : Fin (a.numNonRoot + 1), v ∈ a.rootComponentSet := fun v ↦
      mem_compOf_iff.mpr (ha_tree.2.1 0 v)
    let eSub : { v // v ∈ a.rootComponentSet } ≃ Fin (a.numNonRoot + 1) :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hall v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eTot : Fin ((a.rootComponentSet.card - 1) + 1) ≃ Fin (a.numNonRoot + 1) :=
      a.rootCompEquiv.symm.trans eSub
    have hmap : ∀ E : Multiset (Sym2 (Fin (a.numNonRoot + 1))),
        ((edgesIn a.rootComponentSet E).map (Sym2.map
          (fun v ↦ if hv : v ∈ a.rootComponentSet then a.rootCompEquiv ⟨v, hv⟩ else 0))).map
            (Sym2.map eTot) = E := by
      intro E
      have hedge_all : edgesIn a.rootComponentSet E = E := by
        ext e
        exact count_edgesIn_of_mem (fun u _ ↦ hall u)
      rw [hedge_all, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' E]
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      simp only [Function.comp_apply, Sym2.map_mk, hall x, hall y, ↓reduceDIte]
      have hpt : ∀ z, eTot (a.rootCompEquiv ⟨z, hall z⟩) = z := fun z ↦ by
        change (a.rootCompEquiv.symm (a.rootCompEquiv ⟨z, hall z⟩)).1 = z
        rw [a.rootCompEquiv.symm_apply_apply]
      rw [hpt x, hpt y]
    exact {
      toEquiv := eTot
      map_root := by
        change (a.rootCompEquiv.symm 0).1 = 0
        have h0 := a.rootCompEquiv_zero
        have : a.rootCompEquiv.symm 0 = ⟨0, hall 0⟩ := by
          apply a.rootCompEquiv.injective; rw [a.rootCompEquiv.apply_symm_apply]; exact h0.symm
        rw [this]
      map_edges1 := hmap a.edges1
      map_edges2 := hmap a.edges2 }
  have hfloat : (RootedForest.floatingPart α).components = 0 := by
    obtain ⟨a, ha⟩ := Quotient.exists_rep τ.1
    have ha_tree : a.IsTree := by have h := τ.2; rwa [← ha] at h
    have hempty : (RootedForest.floatingPart α).1 = ScalarFourierDiagram.empty := by
      rw [RootedForest.floatingPart_val]
      change τ.1.floatingPart = ScalarFourierDiagram.empty
      rw [← ha]
      change (FourierDiagram.mk a).floatingPart = ScalarFourierDiagram.mk ScalarDiagram.empty
      rw [FourierDiagram.floatingPart_mk]
      refine Quotient.sound ⟨?_⟩
      have h0 := vectorDiagram_floating_empty_of_isTree ha_tree
      have hc0 : a.floatingPart.numVerts = 0 := by
        change a.floatingVertsSet.card = 0; rw [h0, Finset.card_empty]
      exact {
        toEquiv := finCongr hc0
        map_edges1 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ x _ => exact Fin.elim0 x
        map_edges2 := Multiset.eq_zero_iff_forall_notMem.mpr fun e _ ↦ by
          induction e using Sym2.ind with | _ x _ => exact Fin.elim0 x }
    have hcard : (RootedForest.floatingPart α).components.card = 0 := by
      rw [UnlabeledForest.components_card, hempty]
      change (componentsFinset ScalarDiagram.empty.allEdges).card = 0
      rw [componentsFinset_eq, Finset.card_eq_zero, Finset.image_eq_empty,
        Finset.univ_eq_empty_iff]
      exact Fin.isEmpty
    exact Multiset.card_eq_zero.mp hcard
  rw [hroot, ZInfUnlabeledForestPoly_eq, hfloat]
  simp

/-! ### Section 1: The Asymptotic Gaussian Space $\Omega$ and Expectation `E_Omega` -/

/-- The asymptotic Gaussian probability space $\Omega$, represented algebraically as polynomials
in the independent centered Gaussian variables $(Z^\infty_\sigma)_{\sigma \in \mathcal{S}}$
(`asymptotic-operations-new.tex`). -/
abbrev OmegaSpace : Type := MvPolynomial OneBranchTree ℝ

/-- Canonical embedding of `OmegaSpace` into the full diagram polynomial algebra at a single
coordinate `()`. -/
@[expose] noncomputable def embedOmega :
    OmegaSpace →ₐ[ℝ] MvPolynomial ((OneBranchTree × Unit) ⊕ UnlabeledTree) ℝ :=
  MvPolynomial.rename (fun σ ↦ Sum.inl (σ, ()))

theorem embedOmega_eq :
    embedOmega = MvPolynomial.rename (fun σ : OneBranchTree ↦ Sum.inl (σ, ())) := rfl

/-- Expectation functional $\mathbb{E}_\Omega[\cdot]$ on `OmegaSpace`, sending each monomial to
the product of independent centered Gaussian moments with variances $|\mathrm{Aut}(\sigma)|$. -/
@[expose] noncomputable def E_Omega (X : OmegaSpace) : ℝ :=
  gaussianExpect (embedOmega X)

theorem E_Omega_eq (X : OmegaSpace) : E_Omega X = gaussianExpect (embedOmega X) := rfl

@[simp] theorem E_Omega_zero : E_Omega 0 = 0 := by
  simp [E_Omega, gaussianExpect_zero]

@[simp] theorem E_Omega_C (c : ℝ) : E_Omega (MvPolynomial.C c) = c := by
  simp [E_Omega, embedOmega, gaussianExpect_C]

@[simp] theorem E_Omega_one : E_Omega 1 = 1 := by
  simpa using E_Omega_C 1

theorem E_Omega_add (X Y : OmegaSpace) : E_Omega (X + Y) = E_Omega X + E_Omega Y := by
  simp [E_Omega, gaussianExpect_add]

theorem E_Omega_sub (X Y : OmegaSpace) : E_Omega (X - Y) = E_Omega X - E_Omega Y := by
  have h := E_Omega_add (X - Y) Y
  rw [sub_add_cancel] at h
  linarith

theorem E_Omega_neg (X : OmegaSpace) : E_Omega (-X) = -E_Omega X := by
  have h := E_Omega_add X (-X)
  rw [add_neg_cancel, E_Omega_zero] at h
  linarith

theorem E_Omega_smul (c : ℝ) (X : OmegaSpace) : E_Omega (c • X) = c * E_Omega X := by
  simp [E_Omega, gaussianExpect_smul]

theorem E_Omega_sum {α : Type*} (s : Finset α) (f : α → OmegaSpace) :
    E_Omega (∑ a ∈ s, f a) = ∑ a ∈ s, E_Omega (f a) := by
  simp [E_Omega, map_sum, gaussianExpect_sum]

/-- `E_Omega` packaged as an `ℝ`-linear functional on `OmegaSpace`. -/
@[expose] noncomputable def E_OmegaLin : OmegaSpace →ₗ[ℝ] ℝ where
  toFun := E_Omega
  map_add' := E_Omega_add
  map_smul' := E_Omega_smul

theorem E_Omega_monomial (d : OneBranchTree →₀ ℕ) (c : ℝ) :
    E_Omega (MvPolynomial.monomial d c) =
      c * ∏ σ ∈ d.support,
        ∫ z : ℝ, z ^ (d σ) ∂gaussianReal 0 (σ.1.autCard : ℝ≥0) := by
  classical
  have hinj : Function.Injective (fun σ : OneBranchTree ↦
      (Sum.inl (σ, ()) : (OneBranchTree × Unit) ⊕ UnlabeledTree)) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
  rw [E_Omega, embedOmega, MvPolynomial.rename_monomial, gaussianExpect_monomial]
  congr 1
  rw [support_mapDomain_inj hinj, Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [mapDomain_apply_inj hinj]
  rfl

/-- Genuine product-Gaussian integral realization of `E_Omega` on any finite set `S` of
one-branch trees containing `X.vars`. -/
theorem E_Omega_eq_integral_pi (X : OmegaSpace) (S : Finset OneBranchTree)
    (hS : X.vars ⊆ S) :
    E_Omega X =
      ∫ z : S → ℝ,
        MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) X
        ∂(Measure.pi fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0)) := by
  let emb : OneBranchTree → (OneBranchTree × Unit) ⊕ UnlabeledTree := fun σ ↦ Sum.inl (σ, ())
  have hinj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
  let S' : Finset ((OneBranchTree × Unit) ⊕ UnlabeledTree) := S.image emb
  have hS' : (embedOmega X).vars ⊆ S' := by
    intro v hv
    have hv' := MvPolynomial.vars_rename emb X hv
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv'
    exact Finset.mem_image.mpr ⟨σ, hS hσ, rfl⟩
  rw [E_Omega, gaussianExpect_eq_integral_pi (embedOmega X) S' hS']
  let e : S ≃ S' :=
    { toFun := fun σ ↦ ⟨emb σ.1, Finset.mem_image_of_mem emb σ.2⟩
      invFun := fun v ↦
        let h := Finset.mem_image.mp v.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        exact hinj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb σ.2))).2
      right_inv := fun v ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : S' ↦ ℝ) e)
      (Measure.pi fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0))
      (Measure.pi fun v : S' ↦ gaussianReal 0 (gaussVarOf v.1)) := by
    have hmp0 := MeasureTheory.measurePreserving_piCongrLeft
      (fun v : S' ↦ gaussianReal 0 (gaussVarOf v.1)) e
    have hmeas_eq : (fun σ : S ↦ gaussianReal 0 (gaussVarOf (e σ).1)) =
        fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0) := by
      funext σ; rfl
    rwa [hmeas_eq] at hmp0
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [embedOmega]
  rw [MvPolynomial.aeval_rename]
  refine aeval_eq_of_vars _ _ X (fun σ hσ ↦ ?_)
  have hσS : σ ∈ S := hS hσ
  have hσS' : emb σ ∈ S' := Finset.mem_image_of_mem emb hσS
  dsimp only [emb] at hσS'
  simp only [Function.comp_apply, dite_eq_left hσS, dite_eq_left hσS']
  change (MeasurableEquiv.piCongrLeft (fun _ : S' ↦ ℝ) e z) (e ⟨σ, hσS⟩) = z ⟨σ, hσS⟩
  simp [MeasurableEquiv.piCongrLeft]

theorem E_Omega_sq_nonneg (X : OmegaSpace) : 0 ≤ E_Omega (X ^ 2) := by
  classical
  rw [E_Omega_eq_integral_pi (X ^ 2) (X ^ 2).vars (Finset.Subset.refl _)]
  refine integral_nonneg fun z ↦ ?_
  rw [map_pow]
  exact sq_nonneg _

/-! ### Section 2: The Orthogonal Hermite Tree Basis $(Z^\infty_\tau)_{\tau \in \mathcal{T}}$ -/

/-- The asymptotic Hermite tree basis element $Z^\infty_\tau \in \Omega$ associated with a rooted
tree $\tau \in \mathcal{T}$: if $\tau$ decomposes into $d_\sigma$ copies of each one-branch tree
$\sigma \in \mathcal{S}$, then $Z^\infty_\tau = \prod_\sigma h_{d_\sigma}(Z^\infty_\sigma;
|\mathrm{Aut}(\sigma)|)$ (`asymptotic-operations-new.tex`). -/
@[expose] noncomputable def ZInf (τ : RootedTree) : OmegaSpace :=
  ∏ σ ∈ τ.branches.toFinset,
    Polynomial.aeval (MvPolynomial.X σ)
      (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))

theorem ZInf_eq (τ : RootedTree) :
    ZInf τ = ∏ σ ∈ τ.branches.toFinset,
      Polynomial.aeval (MvPolynomial.X σ)
        (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)) := rfl

theorem embedOmega_ZInf (τ : RootedTree) :
    embedOmega (ZInf τ) = ZInfRootedTreePoly τ () := by
  classical
  simp only [ZInf, ZInfRootedTreePoly_eq, embedOmega, map_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]

theorem ZInf_vars_subset (τ : RootedTree) :
    (ZInf τ).vars ⊆ τ.branches.toFinset := by
  classical
  intro v hv
  unfold ZInf at hv
  have hprod := vars_prod_subset τ.branches.toFinset
    (fun σ ↦ Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
      (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))) hv
  obtain ⟨σ, hσ, hvσ⟩ := Finset.mem_biUnion.mp hprod
  have hsub : (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
      (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))).vars ⊆ {σ} := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    rw [Finset.biUnion_subset]
    intro k _
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · simp
    · refine (MvPolynomial.vars_pow _ _).trans ?_
      simp
  have hv_eq : v = σ := Finset.mem_singleton.mp (hsub hvσ)
  rwa [hv_eq]

/-- For a one-branch tree $\sigma \in \mathcal{S}$, $Z^\infty_\sigma$ is the Gaussian generator
`MvPolynomial.X σ`. -/
theorem ZInf_oneBranch (σ : OneBranchTree) :
    ZInf σ.toRootedTree = MvPolynomial.X σ := by
  classical
  have hinj : Function.Injective (fun s : OneBranchTree ↦
      (Sum.inl (s, ()) : (OneBranchTree × Unit) ⊕ UnlabeledTree)) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
  apply MvPolynomial.rename_injective _ hinj
  change embedOmega (ZInf σ.toRootedTree) = embedOmega (MvPolynomial.X σ)
  rw [embedOmega_ZInf, embedOmega, MvPolynomial.rename_X,
    ← ZInfVectorPoly_rootedTree σ.toRootedTree ()]
  exact ZInfVectorPoly_oneBranch σ ()

/-- The singleton rooted tree $\bullet \in \mathcal{T}$. -/
@[expose] def RootedTree.singleton : RootedTree :=
  ⟨FourierDiagram.singleton, by
    change VectorDiagram.singleton.IsTree
    refine ⟨⟨rfl, by simp [VectorDiagram.singleton_edges1],
      fun e he ↦ absurd he (Multiset.notMem_zero e)⟩, ?_⟩
    refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, fun v p hp ↦ ?_⟩
    · have hu : u = 0 := Fin.ext (Nat.lt_one_iff.mp u.isLt)
      have hv : v = 0 := Fin.ext (Nat.lt_one_iff.mp v.isLt)
      subst hu; subst hv; exact SimpleGraph.Reachable.refl 0
    · rcases p with _ | ⟨hadj, _⟩
      · exact hp.ne_nil rfl
      · simp only [VectorDiagram.underlyingGraph_adj_eq, VectorDiagram.allEdges_eq,
          VectorDiagram.singleton_edges1, VectorDiagram.singleton_edges2] at hadj
        rcases Multiset.mem_add.mp hadj.2 with h1 | h1 <;> exact Multiset.notMem_zero _ h1⟩

theorem RootedTree.branches_singleton : RootedTree.singleton.branches = 0 := by
  classical
  have h0 : graftOneBranchMultiset (0 : Multiset OneBranchTree) = RootedTree.singleton := by
    apply Subtype.ext
    rw [show (0 : Multiset OneBranchTree) = (([] : List OneBranchTree) : Multiset OneBranchTree)
      from rfl]
    rw [graftOneBranchMultiset_coe, graftOneBranchFamily_val]
    refine Quotient.sound ⟨{
      toEquiv := Equiv.ofBijective (fun _ ↦ (0 : Fin 1)) ⟨fun a b _ ↦ by
          have ha := a.isLt; have hb := b.isLt
          simp [VectorDiagram.graftFamily_numNonRoot] at ha hb; exact Fin.ext (by omega),
        fun b ↦ ⟨0, Fin.ext (by have : b.val < 1 := b.isLt; omega)⟩⟩
      map_root := rfl
      map_edges1 := by simp [VectorDiagram.singleton_edges1]
      map_edges2 := by simp [VectorDiagram.singleton_edges2] }⟩
  rw [← h0, branches_graftOneBranchMultiset]

@[simp] theorem ZInf_singleton : ZInf RootedTree.singleton = 1 := by
  classical
  simp [ZInf, RootedTree.branches_singleton]

/-- Raw product-Hermite orthogonality of `ZInf`:
`E_Omega (ZInf τ₁ * ZInf τ₂) = if τ₁ = τ₂ then ∏ σ, d_σ! * |Aut(σ)|^{d_σ} else 0`. -/
theorem E_Omega_ZInf_mul_raw (τ₁ τ₂ : RootedTree) :
    E_Omega (ZInf τ₁ * ZInf τ₂) =
      if τ₁ = τ₂ then
        ∏ σ ∈ τ₁.branches.toFinset,
          ((τ₁.branches.count σ).factorial : ℝ) * (σ.1.autCard : ℝ) ^ (τ₁.branches.count σ)
      else 0 := by
  classical
  let S : Finset OneBranchTree := τ₁.branches.toFinset ∪ τ₂.branches.toFinset
  have hS : (ZInf τ₁ * ZInf τ₂).vars ⊆ S := by
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (ZInf_vars_subset τ₁).trans Finset.subset_union_left
    · exact (ZInf_vars_subset τ₂).trans Finset.subset_union_right
  rw [E_Omega_eq_integral_pi (ZInf τ₁ * ZInf τ₂) S hS]
  have heval_tree : ∀ (τ : RootedTree) (hsub : τ.branches.toFinset ⊆ S) (z : S → ℝ),
      MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) (ZInf τ) =
        ∏ σ : S, (genHermitePoly (τ.branches.count σ.1)
          ((σ.1.1.autCard : ℝ≥0) : ℝ)).eval (z σ) := by
    intro τ hsub z
    unfold ZInf
    rw [map_prod]
    have hfactor : ∀ σ ∈ τ.branches.toFinset,
        MvPolynomial.aeval (fun s ↦ if h : s ∈ S then z ⟨s, h⟩ else 0)
          (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace)
            (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ))) =
          (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval
            (if h : σ ∈ S then z ⟨σ, h⟩ else 0) := by
      intro σ _
      let ev : OmegaSpace →ₐ[ℝ] ℝ :=
        MvPolynomial.aeval (fun s : OneBranchTree ↦ if h : s ∈ S then z ⟨s, h⟩ else 0)
      change ev (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) _) = _
      rw [← Polynomial.aeval_algHom_apply ev (MvPolynomial.X σ : OmegaSpace)]
      simp [ev, Polynomial.aeval_def]
    rw [Finset.prod_congr rfl hfactor]
    have hprod_S : (∏ σ : S, (genHermitePoly (τ.branches.count σ.1)
        ((σ.1.1.autCard : ℝ≥0) : ℝ)).eval (z σ)) =
        ∏ σ ∈ S, (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval
          (if h : σ ∈ S then z ⟨σ, h⟩ else 0) := by
      rw [← Finset.prod_coe_sort S (fun σ ↦
        (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval
          (if h : σ ∈ S then z ⟨σ, h⟩ else 0))]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      simp [σ.2]
    rw [hprod_S]
    refine Finset.prod_subset hsub fun σ _ hnot ↦ ?_
    have h0 : τ.branches.count σ = 0 := by
      rw [Multiset.count_eq_zero]
      exact fun hmem ↦ hnot (Multiset.mem_toFinset.mpr hmem)
    simp [h0]
  have hfun : (fun z : S → ℝ ↦
      MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) (ZInf τ₁ * ZInf τ₂)) =
      fun z : S → ℝ ↦
        (∏ σ : S, (genHermitePoly (τ₁.branches.count σ.1) ((σ.1.1.autCard : ℝ≥0) : ℝ)).eval (z σ)) *
        (∏ σ : S, (genHermitePoly (τ₂.branches.count σ.1) ((σ.1.1.autCard : ℝ≥0) : ℝ)).eval (z σ))
          := by
    funext z
    rw [map_mul, heval_tree τ₁ Finset.subset_union_left z,
      heval_tree τ₂ Finset.subset_union_right z]
  rw [hfun, integral_prod_genHermitePoly_mul
    (v := fun σ : S ↦ (σ.1.1.autCard : ℝ≥0))
    (a := fun σ : S ↦ τ₁.branches.count σ.1)
    (b := fun σ : S ↦ τ₂.branches.count σ.1)]
  have hiff : (fun σ : S ↦ τ₁.branches.count σ.1) = (fun σ : S ↦ τ₂.branches.count σ.1) ↔
      τ₁ = τ₂ := by
    constructor
    · intro hfun_eq
      have hbr_eq : τ₁.branches = τ₂.branches := by
        ext σ
        by_cases hσ : σ ∈ S
        · exact congrFun hfun_eq ⟨σ, hσ⟩
        · have h1 : σ ∉ τ₁.branches := fun hm ↦
            hσ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hm))
          have h2 : σ ∉ τ₂.branches := fun hm ↦
            hσ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hm))
          rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
      rw [← graftOneBranchMultiset_branches τ₁, ← graftOneBranchMultiset_branches τ₂, hbr_eq]
    · rintro rfl; rfl
  by_cases h12 : τ₁ = τ₂
  · rw [ite_eq_left (hiff.mpr h12), ite_eq_left h12]
    subst h12
    have hS1 : S = τ₁.branches.toFinset := Finset.union_idempotent _
    simp_rw [NNReal.coe_natCast]
    rw [Finset.prod_coe_sort S (fun σ ↦
      ((τ₁.branches.count σ).factorial : ℝ) * (σ.1.autCard : ℝ) ^ (τ₁.branches.count σ)), hS1]
  · rw [ite_eq_right (mt hiff.mp h12), ite_eq_right h12]

/-- Exact automorphism formula for a rooted tree in terms of its branch multiset:
$|\mathrm{Aut}(\tau)| = \prod_{\sigma} d_\sigma! \, |\mathrm{Aut}(\sigma)|^{d_\sigma}$.
Proved by comparing the $n \to \infty$ limit of the exact second moment (`lem:variance`) against
the diagram classification (`all-moments`) on a standard Gaussian Wigner sequence. -/
theorem rootedTree_autCard_eq_prod_branches (τ : RootedTree) :
    (τ.1.autCard : ℝ) =
      ∏ σ ∈ τ.branches.toFinset,
        ((τ.branches.count σ).factorial : ℝ) * (σ.1.autCard : ℝ) ^ (τ.branches.count σ) := by
  classical
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by simp
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := integral_pow_gaussianReal_even (1 : ℝ≥0) 1
    simpa using h
  obtain ⟨Ω, mΩ, P, A, hA⟩ := exists_isWignerSequence
    isSubgaussianDist_gaussianReal_zero_one isSubgaussianDist_dirac_zero hmean hvar
  have hprop : τ.1.IsProper := τ.isProper
  have hfloat0 : τ.1.numFloatingComponents = 0 := τ.numFloatingComponents_eq_zero
  have hiso0 : τ.1.numFloatingIsolatedComponents = 0 := τ.numFloatingIsolatedComponents_eq_zero
  have hedge : τ.1.edgeWeight = τ.1.numNonRoot := τ.edgeWeight_eq_numNonRoot
  obtain ⟨C, hCnn, hC⟩ := all_diagrams_joint_moments_bound hA
    (k := 2) (l := 0) (fun _ ↦ τ.1) Fin.elim0
  have hlim1 : Tendsto (fun n : ℕ ↦
      if h : 0 < n then ∫ ω, τ.1.evalVector (A n ω) ⟨0, h⟩ ^ 2 ∂P else 0)
      atTop (nhds (τ.1.autCard : ℝ)) := by
    have hdesc : Tendsto (fun n : ℕ ↦
        (((n - 1).descFactorial τ.1.numNonRoot : ℕ) : ℝ) / (n : ℝ) ^ τ.1.numNonRoot)
        atTop (nhds 1) :=
      descFactorial_div_pow_tendsto_one (fun _ : ℕ ↦ τ.1.numNonRoot) (by
        have h1 : Tendsto (fun n : ℕ ↦ ((τ.1.numNonRoot : ℝ) ^ 2) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using h1)
    have hmul : Tendsto (fun n : ℕ ↦
        (τ.1.autCard : ℝ) *
          (((n - 1).descFactorial τ.1.numNonRoot : ℕ) : ℝ) / (n : ℝ) ^ τ.1.numNonRoot)
        atTop (nhds (τ.1.autCard : ℝ)) := by
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := (τ.1.autCard : ℝ))).mul hdesc
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < n := hn
    rw [dite_eq_left hpos, fourierDiagram_second_moment hpos (hA n) hprop ⟨0, hpos⟩, hedge]
  have hge_eq : ∀ (n : ℕ) (hn : 0 < n),
      gaussianExpect
        ((∏ _j : Fin 2, ZInfVectorPoly τ.1 (⟨0, hn⟩ : Fin n)) *
          (∏ r : Fin 0, ZInfScalarPoly (Fin.elim0 r))) =
        E_Omega (ZInf τ ^ 2) := by
    intro n hn
    simp only [Fin.prod_univ_zero, mul_one, Fin.prod_univ_two, ZInfVectorPoly_rootedTree, sq]
    let ψ : ((OneBranchTree × Unit) ⊕ UnlabeledTree) →
        ((OneBranchTree × Fin n) ⊕ UnlabeledTree) :=
      Sum.map (Prod.map id (fun _ : Unit ↦ (⟨0, hn⟩ : Fin n))) id
    have hren : MvPolynomial.rename ψ (embedOmega (ZInf τ * ZInf τ)) =
        ZInfRootedTreePoly τ ⟨0, hn⟩ * ZInfRootedTreePoly τ ⟨0, hn⟩ := by
      rw [map_mul, embedOmega_ZInf, map_mul]
      congr 1 <;>
      · simp only [ZInfRootedTreePoly_eq, map_prod]
        refine Finset.prod_congr rfl fun σ _ ↦ ?_
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]; rfl
    rw [← hren, E_Omega]
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      cases x with
      | inl p =>
        cases y with
        | inl q =>
          have h1 := Sum.inl.inj hxy
          have h2 : p.1 = q.1 := (Prod.mk.inj h1).1
          exact congrArg Sum.inl (Prod.ext h2 (Subsingleton.elim _ _))
        | inr _ => simp [ψ] at hxy
      | inr τx =>
        cases y with
        | inl _ => simp [ψ] at hxy
        | inr τy => exact congrArg Sum.inr (Sum.inr.inj hxy)
    have hge_ren : ∀ p : MvPolynomial ((OneBranchTree × Unit) ⊕ UnlabeledTree) ℝ,
        gaussianExpect (MvPolynomial.rename ψ p) = gaussianExpect p := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, gaussianExpect_add, gaussianExpect_add, hp, hq]
      | monomial d c =>
        rw [MvPolynomial.rename_monomial, gaussianExpect_monomial, gaussianExpect_monomial]
        congr 1
        rw [support_mapDomain_inj hψ_inj, Finset.prod_image (fun _ _ _ _ h ↦ hψ_inj h)]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [mapDomain_apply_inj hψ_inj]
        cases v <;> rfl
    exact hge_ren _
  have hlim2 : Tendsto (fun n : ℕ ↦
      if h : 0 < n then ∫ ω, τ.1.evalVector (A n ω) ⟨0, h⟩ ^ 2 ∂P else 0)
      atTop (nhds (E_Omega (ZInf τ ^ 2))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hzero : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hpos : 0 < n := hn1
    rw [Real.dist_eq, dite_eq_left hpos]
    have hbound := hC n hn1 (fun _ ↦ ⟨0, hpos⟩)
    rw [hge_eq n hpos] at hbound
    simp only [hfloat0, hiso0, add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      one_mul, Fin.prod_univ_zero, mul_one, Fin.prod_univ_two, ← sq] at hbound
    have hsmall := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCnn
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))] at hsmall
    exact hbound.trans_lt hsmall
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [sq, E_Omega_ZInf_mul_raw, ite_eq_left rfl] at heq
  exact heq

/-- **Orthogonality of the asymptotic Hermite tree basis** (`results-statement.tex`,
Section `sec:asymptotic-space`):
$$\mathbb{E}_\Omega[Z^\infty_{\tau_1} Z^\infty_{\tau_2}]
  = \mathbf{1}_{\tau_1 = \tau_2}\, |\mathrm{Aut}(\tau_1)|.$$ -/
theorem E_Omega_ZInf_mul (τ₁ τ₂ : RootedTree) :
    E_Omega (ZInf τ₁ * ZInf τ₂) = if τ₁ = τ₂ then (τ₁.1.autCard : ℝ) else 0 := by
  classical
  rw [E_Omega_ZInf_mul_raw, rootedTree_autCard_eq_prod_branches]

theorem E_Omega_ZInf_eq_zero_of_ne_singleton (τ : RootedTree) (hτ : τ ≠ RootedTree.singleton) :
    E_Omega (ZInf τ) = 0 := by
  classical
  have h := E_Omega_ZInf_mul τ RootedTree.singleton
  simpa [ZInf_singleton, hτ] using h

/-! ### Section 3: Unique Basis Expansion in $(Z^\infty_\tau)_{\tau \in \mathcal{T}}$ -/

/-- Exact Hermite coordinate of $X \in \Omega$ along $Z^\infty_\tau$:
$c_\tau(X) = \mathbb{E}_\Omega[X Z^\infty_\tau] / |\mathrm{Aut}(\tau)|$. -/
@[expose] noncomputable def omegaCoeff (X : OmegaSpace) (τ : RootedTree) : ℝ :=
  E_Omega (X * ZInf τ) / (τ.1.autCard : ℝ)

theorem omegaCoeff_eq (X : OmegaSpace) (τ : RootedTree) :
    omegaCoeff X τ = E_Omega (X * ZInf τ) / (τ.1.autCard : ℝ) := rfl

theorem autCard_pos_real (τ : RootedTree) : (0 : ℝ) < (τ.1.autCard : ℝ) := by
  exact_mod_cast FourierDiagram.autCard_pos τ.1

theorem omegaCoeff_zero (τ : RootedTree) : omegaCoeff 0 τ = 0 := by
  simp [omegaCoeff]

theorem omegaCoeff_add (X Y : OmegaSpace) (τ : RootedTree) :
    omegaCoeff (X + Y) τ = omegaCoeff X τ + omegaCoeff Y τ := by
  simp only [omegaCoeff, add_mul, E_Omega_add, add_div]

theorem omegaCoeff_smul (c : ℝ) (X : OmegaSpace) (τ : RootedTree) :
    omegaCoeff (c • X) τ = c * omegaCoeff X τ := by
  simp only [omegaCoeff, smul_mul_assoc, E_Omega_smul, mul_div_assoc]

theorem omegaCoeff_ZInf (τ₁ τ₂ : RootedTree) :
    omegaCoeff (ZInf τ₁) τ₂ = if τ₁ = τ₂ then 1 else 0 := by
  classical
  unfold omegaCoeff
  rw [E_Omega_ZInf_mul]
  split_ifs with h
  · subst h; exact div_self (autCard_pos_real τ₁).ne'
  · simp

theorem omegaCoeff_sum {α : Type*} (s : Finset α) (f : α → OmegaSpace) (τ : RootedTree) :
    omegaCoeff (∑ a ∈ s, f a) τ = ∑ a ∈ s, omegaCoeff (f a) τ := by
  simp only [omegaCoeff, Finset.sum_mul, E_Omega_sum, Finset.sum_div]

/-- Every $X \in \Omega$ lies in the linear span of $(Z^\infty_\tau)_{\tau \in \mathcal{T}}$
(proved directly from the generalized Hermite three-term recurrence `genHermitePoly_add_two`). -/
theorem mem_span_ZInf (X : OmegaSpace) :
    X ∈ Submodule.span ℝ (Set.range ZInf) := by
  classical
  induction X using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.C c = c • ZInf RootedTree.singleton := by
      rw [ZInf_singleton, MvPolynomial.smul_eq_C_mul, mul_one]
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨RootedTree.singleton, rfl⟩)
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | mul_X p σ hp =>
    suffices hmul : ∀ τ : RootedTree,
        ZInf τ * MvPolynomial.X σ ∈ Submodule.span ℝ (Set.range ZInf) by
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hp
      obtain ⟨τ, rfl⟩ := hy
      exact hmul τ
    intro τ
    let k : ℕ := τ.branches.count σ
    let v : ℝ := (σ.1.autCard : ℝ)
    let M_plus : Multiset OneBranchTree := σ ::ₘ τ.branches
    let τ_plus : RootedTree := graftOneBranchMultiset M_plus
    have hbr_plus : τ_plus.branches = M_plus := branches_graftOneBranchMultiset M_plus
    -- Factor out `σ` from `ZInf τ` and `ZInf τ_plus`
    have hrest_eq : ∀ (M : Multiset OneBranchTree),
        ZInf (graftOneBranchMultiset M) =
          Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly (M.count σ) v) *
          ∏ s ∈ M.toFinset.erase σ,
            Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
              (genHermitePoly (M.count s) (s.1.autCard : ℝ)) := by
      intro M
      unfold ZInf
      rw [branches_graftOneBranchMultiset]
      by_cases hmem : σ ∈ M.toFinset
      · exact (Finset.mul_prod_erase M.toFinset _ hmem).symm
      · have h0 : M.count σ = 0 := Multiset.count_eq_zero.mpr (by simpa using hmem)
        rw [h0, genHermitePoly_zero, map_one, one_mul, Finset.erase_eq_of_notMem hmem]
    have hτ_eq : ZInf τ =
        Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly k v) *
        ∏ s ∈ τ.branches.toFinset.erase σ,
          Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
            (genHermitePoly (τ.branches.count s) (s.1.autCard : ℝ)) := by
      have h := hrest_eq τ.branches
      rwa [graftOneBranchMultiset_branches] at h
    have herase_plus : M_plus.toFinset.erase σ = τ.branches.toFinset.erase σ := by
      ext s
      simp only [Finset.mem_erase, Multiset.mem_toFinset, M_plus, Multiset.mem_cons]
      constructor
      · rintro ⟨hne, rfl | hm⟩
        · exact absurd rfl hne
        · exact ⟨hne, hm⟩
      · rintro ⟨hne, hm⟩; exact ⟨hne, Or.inr hm⟩
    have hprod_plus : ∏ s ∈ M_plus.toFinset.erase σ,
          Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
            (genHermitePoly (M_plus.count s) (s.1.autCard : ℝ)) =
        ∏ s ∈ τ.branches.toFinset.erase σ,
          Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
            (genHermitePoly (τ.branches.count s) (s.1.autCard : ℝ)) := by
      rw [herase_plus]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hne : s ≠ σ := (Finset.mem_erase.mp hs).1
      rw [show M_plus.count s = τ.branches.count s from by
        simp [M_plus, Multiset.count_cons_of_ne hne]]
    have hcnt_plus : M_plus.count σ = k + 1 := by simp [M_plus, k]
    let R : OmegaSpace := ∏ s ∈ τ.branches.toFinset.erase σ,
      Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
        (genHermitePoly (τ.branches.count s) (s.1.autCard : ℝ))
    have hZ_plus : ZInf τ_plus =
        Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly (k + 1) v) * R := by
      have h := hrest_eq M_plus
      rw [hcnt_plus, hprod_plus] at h
      exact h
    cases hk : k with
    | zero =>
      have hmul_eq : ZInf τ * MvPolynomial.X σ = ZInf τ_plus := by
        rw [hτ_eq, hZ_plus, hk, genHermitePoly_zero, genHermitePoly_one, map_one, one_mul,
          Polynomial.aeval_X]
        ring
      rw [hmul_eq]
      exact Submodule.subset_span ⟨τ_plus, rfl⟩
    | succ m =>
      have hmem_σ : σ ∈ τ.branches := Multiset.count_pos.mp (by
        dsimp only [k] at hk; rw [hk]; omega)
      let M_minus : Multiset OneBranchTree := τ.branches.erase σ
      let τ_minus : RootedTree := graftOneBranchMultiset M_minus
      have hcnt_minus : M_minus.count σ = m := by
        simp [M_minus, Multiset.count_erase_self, k, hk]
      have herase_minus : M_minus.toFinset.erase σ = τ.branches.toFinset.erase σ := by
        ext s
        simp only [Finset.mem_erase, Multiset.mem_toFinset, M_minus]
        constructor
        · rintro ⟨hne, hm⟩; exact ⟨hne, Multiset.mem_of_mem_erase hm⟩
        · rintro ⟨hne, hm⟩; exact ⟨hne, (Multiset.mem_erase_of_ne hne).mpr hm⟩
      have hprod_minus : ∏ s ∈ M_minus.toFinset.erase σ,
            Polynomial.aeval (MvPolynomial.X s : OmegaSpace)
              (genHermitePoly (M_minus.count s) (s.1.autCard : ℝ)) = R := by
        rw [herase_minus]
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hne : s ≠ σ := (Finset.mem_erase.mp hs).1
        rw [show M_minus.count s = τ.branches.count s from Multiset.count_erase_of_ne hne _]
      have hZ_minus : ZInf τ_minus =
          Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly m v) * R := by
        have h := hrest_eq M_minus
        rw [hcnt_minus, hprod_minus] at h
        exact h
      have hrec := congrArg (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace))
        (genHermitePoly_add_two m v)
      simp only [map_sub, map_mul, Polynomial.aeval_X, map_smul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at hrec
      have hmul_eq : ZInf τ * MvPolynomial.X σ =
          ZInf τ_plus + (((m + 1 : ℕ) : ℝ) * v) • ZInf τ_minus := by
        rw [hτ_eq, hZ_plus, hZ_minus, hk]
        change (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly (m + 1) v) * R) *
            MvPolynomial.X σ =
          Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly (m + 2) v) * R +
            (((m + 1 : ℕ) : ℝ) * v) •
              (Polynomial.aeval (MvPolynomial.X σ : OmegaSpace) (genHermitePoly m v) * R)
        rw [hrec]
        simp only [MvPolynomial.smul_eq_C_mul, map_mul]
        ring
      rw [hmul_eq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨τ_plus, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ_minus, rfl⟩))

/-- Every $X \in \Omega$ is a finite linear combination of `ZInf τ` with coefficients
`omegaCoeff X τ`. -/
theorem exists_finset_eq_sum_ZInf (X : OmegaSpace) :
    ∃ S : Finset RootedTree, X = ∑ τ ∈ S, omegaCoeff X τ • ZInf τ := by
  classical
  have hmem := mem_span_ZInf X
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c.support, ?_⟩
  rw [← hc, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  congr 1
  rw [omegaCoeff_sum, Finset.sum_eq_single τ]
  · rw [omegaCoeff_smul, omegaCoeff_ZInf, ite_eq_left rfl, mul_one]
  · intro τ' _ hne
    rw [omegaCoeff_smul, omegaCoeff_ZInf, ite_eq_right hne, mul_zero]
  · intro h; exact absurd hτ h

theorem omegaCoeff_support_finite (X : OmegaSpace) :
    {τ : RootedTree | omegaCoeff X τ ≠ 0}.Finite := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_eq_sum_ZInf X
  refine S.finite_toSet.subset fun τ hτ ↦ ?_
  by_contra hnot
  apply hτ
  rw [hS, omegaCoeff_sum]
  refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
  have hne : τ' ≠ τ := fun h ↦ hnot (h ▸ hτ')
  rw [omegaCoeff_smul, omegaCoeff_ZInf, ite_eq_right hne, mul_zero]

/-- Finitely supported Hermite expansion `omegaExpand X : RootedTree →₀ ℝ` of $X \in \Omega$. -/
noncomputable def omegaExpand (X : OmegaSpace) : RootedTree →₀ ℝ :=
  Finsupp.ofSupportFinite (omegaCoeff X) (omegaCoeff_support_finite X)

@[simp] theorem omegaExpand_apply (X : OmegaSpace) (τ : RootedTree) :
    omegaExpand X τ = omegaCoeff X τ := by
  rfl

theorem sum_omegaExpand_smul_ZInf (X : OmegaSpace) :
    (omegaExpand X).sum (fun τ c ↦ c • ZInf τ) = X := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_eq_sum_ZInf X
  have hsub : (omegaExpand X).support ⊆ S := by
    intro τ hτ
    have hne : omegaCoeff X τ ≠ 0 := by
      have h := Finsupp.mem_support_iff.mp hτ
      rwa [omegaExpand_apply] at h
    by_contra hnot
    apply hne
    rw [hS, omegaCoeff_sum]
    refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
    have hne' : τ' ≠ τ := fun h ↦ hnot (h ▸ hτ')
    rw [omegaCoeff_smul, omegaCoeff_ZInf, ite_eq_right hne', mul_zero]
  rw [Finsupp.sum]
  calc ∑ τ ∈ (omegaExpand X).support, omegaExpand X τ • ZInf τ
      = ∑ τ ∈ S, omegaExpand X τ • ZInf τ := by
        refine Finset.sum_subset hsub fun τ _ hnot ↦ ?_
        have h0 : omegaExpand X τ = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0]
    _ = X := hS.symm

theorem omegaExpand_ext {X Y : OmegaSpace} (h : ∀ τ : RootedTree, omegaCoeff X τ = omegaCoeff Y τ) :
    X = Y := by
  have heq : omegaExpand X = omegaExpand Y := Finsupp.ext h
  rw [← sum_omegaExpand_smul_ZInf X, ← sum_omegaExpand_smul_ZInf Y, heq]

theorem omegaExpand_zero : omegaExpand 0 = 0 := by
  ext τ; exact omegaCoeff_zero τ

theorem omegaExpand_add (X Y : OmegaSpace) :
    omegaExpand (X + Y) = omegaExpand X + omegaExpand Y := by
  ext τ; exact omegaCoeff_add X Y τ

theorem omegaExpand_smul (c : ℝ) (X : OmegaSpace) :
    omegaExpand (c • X) = c • omegaExpand X := by
  ext τ; exact omegaCoeff_smul c X τ

theorem omegaExpand_ZInf (τ : RootedTree) :
    omegaExpand (ZInf τ) = Finsupp.single τ 1 := by
  classical
  ext τ'
  rw [omegaExpand_apply, omegaCoeff_ZInf, Finsupp.single_apply]

/-- Parseval identity on `OmegaSpace`:
$\mathbb{E}_\Omega[X Y] = \sum_\tau c_\tau(X) c_\tau(Y) |\mathrm{Aut}(\tau)|$. -/
theorem E_Omega_mul_eq_sum_omegaCoeff (X Y : OmegaSpace) :
    E_Omega (X * Y) =
      (omegaExpand X).sum fun τ c ↦ c * omegaCoeff Y τ * (τ.1.autCard : ℝ) := by
  classical
  conv_lhs => rw [← sum_omegaExpand_smul_ZInf X, ← sum_omegaExpand_smul_ZInf Y]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul, E_Omega_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum, E_Omega_sum]
  by_cases hτ : τ ∈ (omegaExpand Y).support
  · rw [Finset.sum_eq_single τ]
    · rw [smul_mul_assoc, mul_smul_comm, E_Omega_smul, E_Omega_smul, E_Omega_ZInf_mul,
        ite_eq_left rfl]
      simp only [omegaExpand_apply]; ring
    · intro τ' _ hne
      rw [smul_mul_assoc, mul_smul_comm, E_Omega_smul, E_Omega_smul, E_Omega_ZInf_mul,
        ite_eq_right (Ne.symm hne)]
      ring
    · intro h; exact absurd hτ h
  · have h0 : omegaCoeff Y τ = 0 := Finsupp.notMem_support_iff.mp hτ
    rw [h0, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
    have hne : τ ≠ τ' := fun h ↦ hτ (h ▸ hτ')
    rw [smul_mul_assoc, mul_smul_comm, E_Omega_smul, E_Omega_smul, E_Omega_ZInf_mul,
      ite_eq_right hne]
    ring

theorem E_Omega_sq_eq_zero_iff (X : OmegaSpace) : E_Omega (X ^ 2) = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [sq, E_Omega_mul_eq_sum_omegaCoeff, Finsupp.sum] at h
    have hnn : ∀ τ ∈ (omegaExpand X).support,
        0 ≤ omegaExpand X τ * omegaCoeff X τ * (τ.1.autCard : ℝ) := by
      intro τ _
      have hsq : omegaExpand X τ * omegaCoeff X τ = omegaCoeff X τ ^ 2 := by
        simp [sq]
      rw [hsq]
      exact mul_nonneg (sq_nonneg _) (autCard_pos_real τ).le
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
    refine omegaExpand_ext fun τ ↦ ?_
    rw [omegaCoeff_zero]
    by_cases hτ : τ ∈ (omegaExpand X).support
    · have h0 := hall τ hτ
      have hpos := autCard_pos_real τ
      have hsq0 : omegaCoeff X τ ^ 2 = 0 := by
        have h1 : omegaCoeff X τ ^ 2 * (τ.1.autCard : ℝ) = 0 := by
          simpa [omegaExpand_apply, sq] using h0
        exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
      exact sq_eq_zero_iff.mp hsq0
    · exact Finsupp.notMem_support_iff.mp hτ
  · rintro rfl; simp

/-! ### Section 4: The Linear $+$ and $-$ Operators and Adjointness
(`lem:adjoint`, `cor:adjoint`) -/

private lemma finsupp_sum_add_fn {α M : Type*} [AddCommMonoid M]
    (f : α → ℝ → M) (hf0 : ∀ a, f a 0 = 0)
    (hfadd : ∀ a r s, f a (r + s) = f a r + f a s) (u v : α →₀ ℝ) :
    (u + v).sum f = u.sum f + v.sum f := by
  classical
  let S : Finset α := u.support ∪ v.support
  have hS : (u + v).support ⊆ S := Finsupp.support_add
  have h1 : (u + v).sum f = ∑ a ∈ S, f a (u a + v a) := by
    rw [Finsupp.sum]
    calc ∑ a ∈ (u + v).support, f a ((u + v) a)
        = ∑ a ∈ S, f a ((u + v) a) := by
          refine Finset.sum_subset hS fun a _ ha ↦ ?_
          have h0 : (u + v) a = 0 := Finsupp.notMem_support_iff.mp ha
          rw [h0, hf0]
      _ = ∑ a ∈ S, f a (u a + v a) := Finset.sum_congr rfl fun a _ ↦ rfl
  have h2 : u.sum f = ∑ a ∈ S, f a (u a) := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left fun a _ ha ↦ ?_
    rw [Finsupp.notMem_support_iff.mp ha, hf0]
  have h3 : v.sum f = ∑ a ∈ S, f a (v a) := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right fun a _ ha ↦ ?_
    rw [Finsupp.notMem_support_iff.mp ha, hf0]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ hfadd a (u a) (v a)

private lemma finsupp_sum_smul_fn {α M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f : α → ℝ → M) (hf0 : ∀ a, f a 0 = 0)
    (hfsmul : ∀ a r s, f a (r * s) = r • f a s) (r : ℝ) (u : α →₀ ℝ) :
    (r • u).sum f = r • u.sum f := by
  classical
  have hsub : (r • u).support ⊆ u.support := Finsupp.support_smul
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  calc ∑ a ∈ (r • u).support, f a ((r • u) a)
      = ∑ a ∈ u.support, f a (r * u a) := by
        refine Finset.sum_subset hsub fun a _ ha ↦ ?_
        have h0 : (r • u) a = 0 := Finsupp.notMem_support_iff.mp ha
        simpa [Finsupp.smul_apply, smul_eq_mul, hf0] using congrArg (f a) h0
    _ = ∑ a ∈ u.support, r • f a (u a) :=
        Finset.sum_congr rfl fun a _ ↦ hfsmul a r (u a)

/-- The linear root-extension operator $+ : \Omega \to \Omega$ sending
$Z^\infty_\tau \mapsto Z^\infty_{\tau^+} = X_{\tau^+}$ (`def:plus-minus-operators`). -/
noncomputable def plusOp : OmegaSpace →ₗ[ℝ] OmegaSpace where
  toFun X := (omegaExpand X).sum fun τ c ↦ c • MvPolynomial.X (extendRootEquiv τ)
  map_add' X Y := by
    rw [omegaExpand_add]
    exact finsupp_sum_add_fn (fun τ c ↦ c • MvPolynomial.X (extendRootEquiv τ))
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _) _ _
  map_smul' r X := by
    rw [omegaExpand_smul, RingHom.id_apply]
    exact finsupp_sum_smul_fn (fun τ c ↦ c • MvPolynomial.X (extendRootEquiv τ))
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ mul_smul _ _ _) r _

/-- The linear root-contraction operator $- : \Omega \to \Omega$ sending
$Z^\infty_\sigma \mapsto Z^\infty_{\sigma^-}$ for $\sigma \in \mathcal{S}$ and
$Z^\infty_\tau \mapsto 0$ for $\tau \in \mathcal{T} \setminus \mathcal{S}$
(`def:plus-minus-operators`). -/
noncomputable def minusOp : OmegaSpace →ₗ[ℝ] OmegaSpace where
  toFun X :=
    (omegaExpand X).sum fun τ c ↦
      if h : τ.1.IsOneBranchTree then c • ZInf (extendRootEquiv.symm ⟨τ.1, h⟩) else 0
  map_add' X Y := by
    classical
    rw [omegaExpand_add]
    exact finsupp_sum_add_fn
      (fun (τ : RootedTree) (c : ℝ) ↦
        if h : τ.1.IsOneBranchTree then c • ZInf (extendRootEquiv.symm ⟨τ.1, h⟩) else 0)
      (fun τ ↦ by split_ifs <;> simp)
      (fun τ c₁ c₂ ↦ by split_ifs <;> simp [add_smul]) _ _
  map_smul' r X := by
    classical
    rw [omegaExpand_smul, RingHom.id_apply]
    exact finsupp_sum_smul_fn
      (fun (τ : RootedTree) (c : ℝ) ↦
        if h : τ.1.IsOneBranchTree then c • ZInf (extendRootEquiv.symm ⟨τ.1, h⟩) else 0)
      (fun τ ↦ by split_ifs <;> simp)
      (fun τ a b ↦ by split_ifs <;> simp [mul_smul]) r _

theorem plusOp_ZInf (τ : RootedTree) :
    plusOp (ZInf τ) = MvPolynomial.X (extendRootEquiv τ) := by
  simp [plusOp, omegaExpand_ZInf]

theorem minusOp_ZInf (τ : RootedTree) :
    minusOp (ZInf τ) =
      if h : τ.1.IsOneBranchTree then ZInf (extendRootEquiv.symm ⟨τ.1, h⟩) else 0 := by
  classical
  simp [minusOp, omegaExpand_ZInf]

theorem minusOp_X (σ : OneBranchTree) :
    minusOp (MvPolynomial.X σ) = ZInf (extendRootEquiv.symm σ) := by
  classical
  rw [← ZInf_oneBranch σ, minusOp_ZInf]
  change (if h : σ.1.IsOneBranchTree then ZInf (extendRootEquiv.symm ⟨σ.1, h⟩) else 0) = _
  rw [dite_eq_left σ.2]

theorem minusOp_C (c : ℝ) : minusOp (MvPolynomial.C c) = 0 := by
  classical
  have hC : MvPolynomial.C c = c • ZInf RootedTree.singleton := by
    rw [ZInf_singleton, MvPolynomial.smul_eq_C_mul, mul_one]
  rw [hC, map_smul, minusOp_ZInf]
  have hnot : ¬RootedTree.singleton.1.IsOneBranchTree := by
    intro h
    have hdeg : VectorDiagram.singleton.underlyingGraph.degree 0 = 1 := h.2
    have hne : VectorDiagram.singleton.underlyingGraph.neighborFinset 0 = ∅ := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [VectorDiagram.underlyingGraph_adj_eq, VectorDiagram.allEdges_eq,
        VectorDiagram.singleton_edges1, VectorDiagram.singleton_edges2]
      exact ⟨fun h0 ↦ by
        rcases Multiset.mem_add.mp h0.2 with h1 | h1 <;> exact absurd h1 (Multiset.notMem_zero _),
        fun h0 ↦ absurd h0 (Finset.notMem_empty v)⟩
    rw [SimpleGraph.degree, hne, Finset.card_empty] at hdeg
    omega
  rw [dite_eq_right hnot, smul_zero]

/-- **Fact `cor:pm-cancel` (part 1)**: $(X^+)^- = X$ for all $X \in \Omega$. -/
theorem minusOp_plusOp (X : OmegaSpace) : minusOp (plusOp X) = X := by
  conv_rhs => rw [← sum_omegaExpand_smul_ZInf X]
  dsimp only [plusOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, minusOp_X, Equiv.symm_apply_apply]

/-- Predicate that $W \in \Omega$ is a centered Gaussian state (i.e., in the linear span of
$(Z^\infty_\sigma)_{\sigma \in \mathcal{S}}$). -/
@[expose] def IsGaussianState (W : OmegaSpace) : Prop :=
  ∃ S : Finset OneBranchTree, ∃ c : OneBranchTree → ℝ, W = ∑ σ ∈ S, c σ • MvPolynomial.X σ

theorem isGaussianState_plusOp (X : OmegaSpace) : IsGaussianState (plusOp X) := by
  classical
  refine ⟨(omegaExpand X).support.image extendRootEquiv,
    fun σ ↦ omegaExpand X (extendRootEquiv.symm σ), ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ extendRootEquiv.injective h)]
  dsimp only [plusOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Equiv.symm_apply_apply]

theorem plusOp_minusOp_of_isGaussianState {W : OmegaSpace} (hW : IsGaussianState W) :
    plusOp (minusOp W) = W := by
  obtain ⟨S, c, rfl⟩ := hW
  simp only [map_sum, map_smul, minusOp_X, plusOp_ZInf, Equiv.apply_symm_apply]

theorem isGaussianState_iff_plusOp_minusOp (W : OmegaSpace) :
    IsGaussianState W ↔ plusOp (minusOp W) = W :=
  ⟨plusOp_minusOp_of_isGaussianState, fun h ↦ h ▸ isGaussianState_plusOp (minusOp W)⟩

private theorem omegaCoeff_X_oneBranch (σ₁ σ₂ : OneBranchTree) :
    omegaCoeff (MvPolynomial.X σ₁) σ₂.toRootedTree = if σ₁ = σ₂ then 1 else 0 := by
  classical
  rw [← ZInf_oneBranch σ₁, omegaCoeff_ZInf]
  by_cases h : σ₁ = σ₂
  · subst h; simp
  · have hne : σ₁.toRootedTree ≠ σ₂.toRootedTree := fun heq ↦
      h (Subtype.ext (congrArg (Subtype.val : RootedTree → FourierDiagram) heq))
    rw [ite_eq_right hne, ite_eq_right h]

/-- **Fact `cor:pm-cancel` (part 2)**: $(X^-)^+$ is the orthogonal projection of $X$ onto the
subspace spanned by $\mathcal{S}$. -/
theorem plusOp_minusOp_orthog (X : OmegaSpace) (σ : OneBranchTree) :
    E_Omega ((X - plusOp (minusOp X)) * MvPolynomial.X σ) = 0 := by
  classical
  have h1 : omegaCoeff (plusOp (minusOp X)) σ.toRootedTree = omegaCoeff X σ.toRootedTree := by
    have hpm : plusOp (minusOp X) =
        (omegaExpand X).sum fun τ c ↦
          if h : τ.1.IsOneBranchTree then c • MvPolynomial.X ⟨τ.1, h⟩ else 0 := by
      dsimp only [minusOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs with h
      · rw [map_smul, plusOp_ZInf, Equiv.apply_symm_apply]
      · simp
    rw [hpm, Finsupp.sum, omegaCoeff_sum]
    by_cases hmem : σ.toRootedTree ∈ (omegaExpand X).support
    · rw [Finset.sum_eq_single σ.toRootedTree]
      · have hσ1 : σ.toRootedTree.1.IsOneBranchTree := σ.2
        have hσeq : (⟨σ.toRootedTree.1, hσ1⟩ : OneBranchTree) = σ := Subtype.ext rfl
        rw [dite_eq_left hσ1, omegaCoeff_smul, omegaCoeff_X_oneBranch,
          ite_eq_left hσeq, mul_one, omegaExpand_apply]
      · intro τ _ hne
        split_ifs with h
        · rw [omegaCoeff_smul, omegaCoeff_X_oneBranch]
          have hne' : (⟨τ.1, h⟩ : OneBranchTree) ≠ σ := fun heq ↦
            hne (Subtype.ext (congrArg (Subtype.val : OneBranchTree → FourierDiagram) heq))
          rw [ite_eq_right hne', mul_zero]
        · exact omegaCoeff_zero _
      · intro h; exact absurd hmem h
    · have h0 : omegaCoeff X σ.toRootedTree = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have hne : τ ≠ σ.toRootedTree := fun h ↦ hmem (h ▸ hτ)
      split_ifs with h
      · rw [omegaCoeff_smul, omegaCoeff_X_oneBranch]
        have hne' : (⟨τ.1, h⟩ : OneBranchTree) ≠ σ := fun heq ↦
          hne (Subtype.ext (congrArg (Subtype.val : OneBranchTree → FourierDiagram) heq))
        rw [ite_eq_right hne', mul_zero]
      · exact omegaCoeff_zero _
  rw [← ZInf_oneBranch σ]
  have hpos := autCard_pos_real σ.toRootedTree
  have hsub : omegaCoeff (X - plusOp (minusOp X)) σ.toRootedTree = 0 := by
    have h := omegaCoeff_add (X - plusOp (minusOp X)) (plusOp (minusOp X)) σ.toRootedTree
    rw [sub_add_cancel, h1] at h; linarith
  unfold omegaCoeff at hsub
  exact (div_eq_zero_iff.mp hsub).resolve_right hpos.ne'

/-- **Lemma `lem:adjoint`**: $+$ and $-$ are adjoint operators on $\Omega$:
$\mathbb{E}_\Omega[X^+ Y] = \mathbb{E}_\Omega[X Y^-]$ for all $X, Y \in \Omega$. -/
theorem E_Omega_plusOp_mul (X Y : OmegaSpace) :
    E_Omega (plusOp X * Y) = E_Omega (X * minusOp Y) := by
  classical
  have hbasis : ∀ τ ρ : RootedTree,
      E_Omega (plusOp (ZInf τ) * ZInf ρ) = E_Omega (ZInf τ * minusOp (ZInf ρ)) := by
    intro τ ρ
    rw [plusOp_ZInf, ← ZInf_oneBranch (extendRootEquiv τ), E_Omega_ZInf_mul, minusOp_ZInf]
    by_cases hρ : ρ.1.IsOneBranchTree
    · rw [dite_eq_left hρ, E_Omega_ZInf_mul]
      have hiff : (extendRootEquiv τ).toRootedTree = ρ ↔
          τ = extendRootEquiv.symm ⟨ρ.1, hρ⟩ := by
        constructor
        · intro h
          have h1 : extendRootEquiv τ = ⟨ρ.1, hρ⟩ :=
            Subtype.ext (congrArg (Subtype.val : RootedTree → FourierDiagram) h)
          exact (Equiv.eq_symm_apply extendRootEquiv).mpr h1
        · intro h
          have h1 : extendRootEquiv τ = ⟨ρ.1, hρ⟩ := (Equiv.eq_symm_apply extendRootEquiv).mp h
          exact Subtype.ext (congrArg (Subtype.val : OneBranchTree → FourierDiagram) h1)
      by_cases h1 : (extendRootEquiv τ).toRootedTree = ρ
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        exact_mod_cast extendRootEquiv_autCard τ
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
    · rw [dite_eq_right hρ, mul_zero, E_Omega_zero]
      have hne : (extendRootEquiv τ).toRootedTree ≠ ρ := by
        intro h
        have h1 : (extendRootEquiv τ).1 = ρ.1 :=
          congrArg (Subtype.val : RootedTree → FourierDiagram) h
        exact hρ (h1 ▸ (extendRootEquiv τ).2)
      rw [ite_eq_right hne]
  conv_lhs => rw [← sum_omegaExpand_smul_ZInf X, ← sum_omegaExpand_smul_ZInf Y]
  conv_rhs => rw [← sum_omegaExpand_smul_ZInf X, ← sum_omegaExpand_smul_ZInf Y]
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
    E_Omega_sum, E_Omega_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, E_Omega_sum, E_Omega_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    E_Omega_smul, E_Omega_smul, E_Omega_smul, E_Omega_smul, hbasis τ ρ]

/-- **Lemma `cor:adjoint` (part 1)**: $+$ is an isometry on $\Omega$:
$\mathbb{E}_\Omega[X^+ Y^+] = \mathbb{E}_\Omega[X Y]$. -/
theorem E_Omega_plusOp_mul_plusOp (X Y : OmegaSpace) :
    E_Omega (plusOp X * plusOp Y) = E_Omega (X * Y) := by
  rw [E_Omega_plusOp_mul, minusOp_plusOp]

/-- **Lemma `cor:adjoint` (part 2)**: $-$ is a contraction in $L^2(\Omega)$:
$\mathbb{E}_\Omega[(X^-)^2] \le \mathbb{E}_\Omega[X^2]$. -/
theorem E_Omega_minusOp_sq_le (X : OmegaSpace) :
    E_Omega (minusOp X ^ 2) ≤ E_Omega (X ^ 2) := by
  have h1 : E_Omega (minusOp X ^ 2) = E_Omega (plusOp (minusOp X) ^ 2) := by
    rw [sq, sq, E_Omega_plusOp_mul_plusOp]
  have horth : E_Omega ((X - plusOp (minusOp X)) * plusOp (minusOp X)) = 0 := by
    obtain ⟨S, c, hW⟩ := isGaussianState_plusOp (minusOp X)
    conv_lhs => arg 1; arg 2; rw [hW]
    rw [Finset.mul_sum, E_Omega_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [mul_smul_comm, E_Omega_smul, plusOp_minusOp_orthog, mul_zero]
  have hpyth : E_Omega (X ^ 2) =
      E_Omega ((X - plusOp (minusOp X)) ^ 2) + E_Omega (plusOp (minusOp X) ^ 2) := by
    have hid : X ^ 2 = (X - plusOp (minusOp X)) ^ 2 +
        (2 : ℝ) • ((X - plusOp (minusOp X)) * plusOp (minusOp X)) +
        plusOp (minusOp X) ^ 2 := by
      rw [MvPolynomial.smul_eq_C_mul]; simp only [map_ofNat]; ring
    rw [hid, E_Omega_add, E_Omega_add, E_Omega_smul, horth, mul_zero, add_zero]
  rw [h1, hpyth]
  linarith [E_Omega_sq_nonneg (X - plusOp (minusOp X))]

/-! ### Section 5: Stein's Lemma on $\Omega$ and Lemma `lem:taylor-expand` -/

/-- Coordinatewise Gaussian integration by parts on `OmegaSpace`:
$\mathbb{E}_\Omega[Z^\infty_\sigma \cdot g] = |\mathrm{Aut}(\sigma)| \cdot
\mathbb{E}_\Omega[\partial_\sigma g]$. -/
theorem E_Omega_X_mul_eq_autCard_mul_pderiv (σ : OneBranchTree) (g : OmegaSpace) :
    E_Omega (MvPolynomial.X σ * g) = (σ.1.autCard : ℝ) * E_Omega (MvPolynomial.pderiv σ g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, E_Omega_add, map_add, E_Omega_add, mul_add, hp, hq]
  | monomial d c =>
    let : DecidableEq OneBranchTree := Classical.decEq OneBranchTree
    have hXmon : MvPolynomial.X σ * MvPolynomial.monomial d c =
        MvPolynomial.monomial (d + Finsupp.single σ (1 : ℕ)) c := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_comm, one_mul]
    rw [hXmon, E_Omega_monomial, MvPolynomial.pderiv_monomial]
    have hstein : ∀ (k : ℕ) (v : ℝ≥0),
        ∫ z : ℝ, z ^ (k + 1) ∂gaussianReal 0 v =
          (v : ℝ) * ((k : ℝ) * ∫ z : ℝ, z ^ (k - 1) ∂gaussianReal 0 v) := by
      intro k v
      have h := integral_eval_genHermitePoly_succ_mul 0 v (Polynomial.X ^ k)
      simp only [Nat.zero_add, genHermitePoly_one, genHermitePoly_zero, eval_X, eval_one, one_mul,
        eval_pow, derivative_X_pow, eval_mul, eval_C] at h
      have hL : (fun x : ℝ ↦ x * x ^ k) = fun x : ℝ ↦ x ^ (k + 1) := by
        funext x; rw [pow_succ']
      rw [hL, integral_const_mul] at h
      exact h
    let d1 : OneBranchTree →₀ ℕ := d + Finsupp.single σ 1
    change c * ∏ τ ∈ d1.support, ∫ z : ℝ, z ^ (d1 τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) = _
    by_cases h0 : d σ = 0
    · rw [h0, Nat.cast_zero, mul_zero, map_zero, E_Omega_zero, mul_zero]
      have hmem : σ ∈ d1.support := by
        rw [Finsupp.mem_support_iff]; simp [d1, h0]
      have hfactor0 : ∫ z : ℝ, z ^ (d1 σ) ∂gaussianReal 0 (σ.1.autCard : ℝ≥0) = 0 := by
        simp [d1, h0]
      rw [Finset.prod_eq_zero hmem hfactor0, mul_zero]
    · rw [E_Omega_monomial]
      have hmem1 : σ ∈ d1.support := by
        rw [Finsupp.mem_support_iff]; dsimp only [d1]
        rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
      rw [← Finset.mul_prod_erase d1.support
        (fun τ ↦ ∫ z : ℝ, z ^ (d1 τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0)) hmem1]
      have hstep : d1 σ = d σ + 1 := by
        dsimp only [d1]; rw [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [hstep, hstein (d σ) (σ.1.autCard : ℝ≥0), NNReal.coe_natCast]
      have herase1 : d1.support.erase σ = d.support.erase σ := by
        ext τ
        simp only [Finset.mem_erase, Finsupp.mem_support_iff, d1, Finsupp.add_apply]
        constructor
        · rintro ⟨hne, hne0⟩; exact ⟨hne, by rwa [Finsupp.single_eq_of_ne hne, add_zero] at hne0⟩
        · rintro ⟨hne, hne0⟩; exact ⟨hne, by rwa [Finsupp.single_eq_of_ne hne, add_zero]⟩
      have hprod_erase1 : ∏ τ ∈ d1.support.erase σ,
            ∫ z : ℝ, z ^ (d1 τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) =
          ∏ τ ∈ d.support.erase σ,
            ∫ z : ℝ, z ^ (d τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) := by
        rw [herase1]
        refine Finset.prod_congr rfl fun τ hτ ↦ ?_
        have hne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
        simp only [d1, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
      rw [hprod_erase1]
      let d' : OneBranchTree →₀ ℕ := d - Finsupp.single σ 1
      have hd'_at : d' σ = d σ - 1 := by simp [d']
      have hd'_ne : ∀ τ ≠ σ, d' τ = d τ := by
        intro τ hne; simp [d', Finsupp.single_eq_of_ne hne]
      by_cases h1 : d σ = 1
      · have hnot : σ ∉ d'.support := by
          rw [Finsupp.mem_support_iff, hd'_at, h1]; simp
        have hsupp_eq : d'.support = d.support.erase σ := by
          ext τ
          by_cases hτσ : τ = σ
          · subst hτσ; simp [hnot]
          · simp [Finset.mem_erase, hτσ, Finsupp.mem_support_iff, hd'_ne τ hτσ]
        rw [hsupp_eq]
        have hprod_eq : ∏ τ ∈ d.support.erase σ,
              ∫ z : ℝ, z ^ (d' τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) =
            ∏ τ ∈ d.support.erase σ,
              ∫ z : ℝ, z ^ (d τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) :=
          Finset.prod_congr rfl fun τ hτ ↦ by rw [hd'_ne τ (Finset.mem_erase.mp hτ).1]
        rw [hprod_eq, h1]
        simp only [Nat.cast_one, tsub_self, pow_zero, integral_const, probReal_univ, one_smul,
          one_mul]
        ring
      · have hmem' : σ ∈ d'.support := by
          rw [Finsupp.mem_support_iff, hd'_at]; omega
        rw [← Finset.mul_prod_erase d'.support
          (fun τ ↦ ∫ z : ℝ, z ^ (d' τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0)) hmem', hd'_at]
        have herase' : d'.support.erase σ = d.support.erase σ := by
          ext τ
          simp only [Finset.mem_erase, Finsupp.mem_support_iff]
          constructor
          · rintro ⟨hne, hne0⟩; exact ⟨hne, by rwa [hd'_ne τ hne] at hne0⟩
          · rintro ⟨hne, hne0⟩; exact ⟨hne, by rwa [hd'_ne τ hne]⟩
        rw [herase']
        have hprod_eq : ∏ τ ∈ d.support.erase σ,
              ∫ z : ℝ, z ^ (d' τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) =
            ∏ τ ∈ d.support.erase σ,
              ∫ z : ℝ, z ^ (d τ) ∂gaussianReal 0 (τ.1.autCard : ℝ≥0) :=
          Finset.prod_congr rfl fun τ hτ ↦ by rw [hd'_ne τ (Finset.mem_erase.mp hτ).1]
        rw [hprod_eq]
        ring

/-- Algebraic chain rule for `MvPolynomial.pderiv` composed with `MvPolynomial.aeval`. -/
theorem pderiv_aeval {t : ℕ} (σ : OneBranchTree) (W : Fin t → OmegaSpace)
    (f : MvPolynomial (Fin t) ℝ) :
    MvPolynomial.pderiv σ (MvPolynomial.aeval W f) =
      ∑ s : Fin t,
        MvPolynomial.aeval W (MvPolynomial.pderiv s f) * MvPolynomial.pderiv σ (W s) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    have h1 : (∑ i : Fin t,
        W s * (MvPolynomial.aeval W (MvPolynomial.pderiv i p) * MvPolynomial.pderiv σ (W i))) =
        ∑ i : Fin t,
          (W s * MvPolynomial.aeval W (MvPolynomial.pderiv i p)) * MvPolynomial.pderiv σ (W i) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : MvPolynomial.aeval W p * MvPolynomial.pderiv σ (W s) =
        ∑ i : Fin t,
          MvPolynomial.aeval W p *
            MvPolynomial.aeval W
              ((Pi.single i (1 : MvPolynomial (Fin t) ℝ) : Fin t → MvPolynomial (Fin t) ℝ) s) *
            MvPolynomial.pderiv σ (W i) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [h1, h2]

/-- **Lemma `lem:taylor-expand`** (`results-statement.tex`):
If $W_1, \dots, W_t \in \Omega$ are Gaussian states (in the span of $(Z^\infty_\sigma)_{\sigma \in
\mathcal{S}}$) and $f : \mathbb{R}^t \to \mathbb{R}$ is a polynomial, then
$$f(W_1, \dots, W_t)^- = \sum_{s=1}^t \mathbb{E}_\Omega\!\left[\frac{\partial f}{\partial W_s}
  (W_1, \dots, W_t)\right] W_s^-.$$ -/
theorem minusOp_aeval_gaussian {t : ℕ} (W : Fin t → OmegaSpace)
    (hW : ∀ s : Fin t, IsGaussianState (W s)) (f : MvPolynomial (Fin t) ℝ) :
    minusOp (MvPolynomial.aeval W f) =
      ∑ s : Fin t, E_Omega (MvPolynomial.aeval W (MvPolynomial.pderiv s f)) • minusOp (W s) := by
  classical
  have hpderiv_gauss : ∀ (s : Fin t) (σ : OneBranchTree),
      MvPolynomial.pderiv σ (W s) =
        MvPolynomial.C (E_Omega (MvPolynomial.X σ * W s) / (σ.1.autCard : ℝ)) := by
    intro s σ
    obtain ⟨S, c, hWs⟩ := hW s
    have hpd : MvPolynomial.pderiv σ (W s) =
        MvPolynomial.C (if σ ∈ S then c σ else 0) := by
      rw [hWs, map_sum]
      by_cases hσ : σ ∈ S
      · rw [ite_eq_left hσ, Finset.sum_eq_single σ]
        · rw [(MvPolynomial.pderiv σ).map_smul, MvPolynomial.pderiv_X_self,
            MvPolynomial.smul_eq_C_mul, mul_one]
        · intro σ' _ hne
          rw [(MvPolynomial.pderiv σ).map_smul, MvPolynomial.pderiv_X_of_ne hne, smul_zero]
        · intro h; exact absurd hσ h
      · rw [ite_eq_right hσ, map_zero]
        refine Finset.sum_eq_zero fun σ' hσ' ↦ ?_
        have hne : σ' ≠ σ := fun h ↦ hσ (h ▸ hσ')
        rw [(MvPolynomial.pderiv σ).map_smul, MvPolynomial.pderiv_X_of_ne hne, smul_zero]
    rw [hpd]
    congr 1
    rw [E_Omega_X_mul_eq_autCard_mul_pderiv, hpd, E_Omega_C]
    have hpos : (0 : ℝ) < (σ.1.autCard : ℝ) := autCard_pos_real σ.toRootedTree
    exact (mul_div_cancel_left₀ _ hpos.ne').symm
  refine omegaExpand_ext fun τ ↦ ?_
  let σ : OneBranchTree := extendRootEquiv τ
  have hL : E_Omega (minusOp (MvPolynomial.aeval W f) * ZInf τ) =
      E_Omega (MvPolynomial.X σ * MvPolynomial.aeval W f) := by
    rw [mul_comm (minusOp _), ← E_Omega_plusOp_mul (ZInf τ), plusOp_ZInf]
  have hR : E_Omega ((∑ s : Fin t,
        E_Omega (MvPolynomial.aeval W (MvPolynomial.pderiv s f)) • minusOp (W s)) * ZInf τ) =
      ∑ s : Fin t, E_Omega (MvPolynomial.aeval W (MvPolynomial.pderiv s f)) *
        E_Omega (MvPolynomial.X σ * W s) := by
    rw [Finset.sum_mul, E_Omega_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_assoc, E_Omega_smul, mul_comm (minusOp _), ← E_Omega_plusOp_mul (ZInf τ),
      plusOp_ZInf]
  unfold omegaCoeff
  congr 1
  rw [hL, hR, E_Omega_X_mul_eq_autCard_mul_pderiv, pderiv_aeval, E_Omega_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hpderiv_gauss s σ, mul_comm _ (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul, E_Omega_smul]
  have hpos : (0 : ℝ) < (σ.1.autCard : ℝ) := autCard_pos_real σ.toRootedTree
  field_simp [hpos.ne']

end Papers.arxiv_2404_07881
