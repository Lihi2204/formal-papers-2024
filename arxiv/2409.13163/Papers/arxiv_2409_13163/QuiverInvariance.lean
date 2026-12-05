module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13163.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Quiver Factorization and Isomorphism Invariance for Neural Networks

This module formalizes the knowledge-map factorization, path-contraction matrix factorization,
morphism/isomorphism equivariance, and gauge-invariance theorems of Leblanc, Rasolomanana, and
Armenta (`arXiv:2409.13163v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
under standard Lean axioms:

- `linearNetwork_knowledgeMap_activation`, `thm_netfunc`, and
  `networkFunction_eq_evalRepOnes_knowledgeMap`: factorization of the logit network function
  $\Psi(W, f)$ through the knowledge map $\varphi(W, f)$ and linear evaluation
  $\mathrm{ev}_{1_d}$ on `ValidInput` inputs;
- `linearNetwork_activation_ones_eq_sum_pathSum`, `evalRepOnes_eq_evalMatOnes_contractMatrix`,
  and `networkFunction_eq_evalMatOnes_inducedMatrix`: path-contraction reduction of a linear
  neural network on $1_d$ to `contractMatrix` and `evalMatOnes`, yielding
  $\Psi(W, f) = \mathrm{ev}_1 \circ \mathrm{M}(W, f)$;
- `NeuralNetworkHom.activation_eq`, `NeuralNetworkHom.preActivation_eq`,
  `cor_iso_activation_preActivation`, `thm_networkFunction_eq_of_isIsomorphic`,
  `NeuralNetworkIso.validInput_iff`, and `IsIsomorphic.validInput_iff`: vertex-wise
  equivariance of activations and pre-activations under neural network morphisms and
  isomorphisms, and unconditional invariance of `networkFunction` and `ValidInput`;
- `NeuralNetworkIso.gauge_smul_knowledgeMap`, `NeuralNetworkIso.knowledgeMapIso`,
  `thm_inducedQuivReps`, `contractMatrix_smul_of_source_sink`, and `thm_sameMatrices`: gauge
  equivariance of the knowledge map, isomorphism of induced quiver representations
  $\varphi(W, f)(x) \cong \varphi(V, g)(x)$, double-framed gauge invariance of
  `contractMatrix`, and equality of induced matrices $\mathrm{M}(W, f)(x) = \mathrm{M}(V, g)(x)$.

## Main declarations

- `Papers.arxiv_2409_13163.linearNetwork_knowledgeMap_activation`
- `Papers.arxiv_2409_13163.thm_netfunc`
- `Papers.arxiv_2409_13163.networkFunction_eq_evalRepOnes_knowledgeMap`
- `Papers.arxiv_2409_13163.linearNetwork_activation_ones_eq_sum_pathSum`
- `Papers.arxiv_2409_13163.evalRepOnes_eq_evalMatOnes_contractMatrix`
- `Papers.arxiv_2409_13163.networkFunction_eq_evalMatOnes_inducedMatrix`
- `Papers.arxiv_2409_13163.NeuralNetworkHom.activation_eq`
- `Papers.arxiv_2409_13163.NeuralNetworkHom.preActivation_eq`
- `Papers.arxiv_2409_13163.cor_iso_activation_preActivation`
- `Papers.arxiv_2409_13163.thm_networkFunction_eq_of_isIsomorphic`
- `Papers.arxiv_2409_13163.NeuralNetworkIso.validInput_iff`
- `Papers.arxiv_2409_13163.IsIsomorphic.validInput_iff`
- `Papers.arxiv_2409_13163.NeuralNetworkIso.gauge_smul_knowledgeMap`
- `Papers.arxiv_2409_13163.NeuralNetworkIso.knowledgeMapIso`
- `Papers.arxiv_2409_13163.thm_inducedQuivReps`
- `Papers.arxiv_2409_13163.contractMatrix_smul_of_source_sink`
- `Papers.arxiv_2409_13163.thm_sameMatrices`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 3 (lines 186--212),
  Section 4 (lines 217--234), and Appendix B (lines 1220--1259).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open CategoryTheory
open scoped BigOperators Matrix

section Factorization

variable {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] {d k : ℕ}
variable {arch : NetworkQuiver Q d k}

/-! ### Knowledge-map factorization -/

/-- The neuron activations of the linear network `(N.knowledgeMap x, 1)` evaluated at `1_d`
coincide with the pre-activations of `N` at `x` whenever `N.ValidInput x` holds. -/
theorem linearNetwork_knowledgeMap_activation (N : NeuralNetwork arch) {x : Fin d → ℝ}
    (hx : N.ValidInput x) (q : Q) :
    (linearNetwork arch (N.knowledgeMap x)).activation q 1 = N.preActivation q x := by
  refine arch.induction (P := fun v ↦
    (linearNetwork arch (N.knowledgeMap x)).activation v 1 = N.preActivation v x)
    (fun v ih ↦ ?_) q
  by_cases hs : TauCeti.Quiver.IsSource v
  · rw [(linearNetwork arch (N.knowledgeMap x)).activation_of_isSource hs 1,
      N.preActivation_of_isSource hs x, Pi.one_apply]
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [linearNetwork_activation_of_not_isSource arch _ hs 1,
      (linearNetwork arch (N.knowledgeMap x)).preActivation_of_not_isSource hs 1,
      N.preActivation_of_not_isSource hs x]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [linearNetwork_weights, ih u α, N.knowledgeMap_apply x α, LinearMap.smul_apply,
      ← map_smul (N.weights u v α), smul_eq_mul,
      div_mul_cancel₀ _ (hx.preActivation_ne_zero_of_hom α)]

/-- On any input `x` in the valid domain of `N`, the network function of `N` equals the network
function of the linear network `(N.knowledgeMap x, 1)` evaluated at `1_d`. -/
theorem thm_netfunc (N : NeuralNetwork arch) {x : Fin d → ℝ} (hx : N.ValidInput x) :
    N.networkFunction x = (linearNetwork arch (N.knowledgeMap x)).networkFunction 1 := by
  funext j
  rw [N.networkFunction_apply, (linearNetwork arch (N.knowledgeMap x)).networkFunction_apply,
    N.activation_outVertex, linearNetwork_knowledgeMap_activation N hx (arch.outVertex j)]

/-- On any input `x` in the valid domain of `N`, the network function factors as
`evalRepOnes arch (N.knowledgeMap x)`. -/
theorem networkFunction_eq_evalRepOnes_knowledgeMap (N : NeuralNetwork arch)
    {x : Fin d → ℝ} (hx : N.ValidInput x) :
    N.networkFunction x = evalRepOnes arch (N.knowledgeMap x) := by
  rw [evalRepOnes_def]
  exact thm_netfunc N hx

/-! ### Path-contraction factorization -/

private lemma pathSum_self (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q) (q : Q) :
    pathSum arch V q q = 1 := by
  have : Finite (Quiver.Path q q) := arch.finite_path q q
  let _ : Fintype (Quiver.Path q q) := Fintype.ofFinite (Quiver.Path q q)
  rw [pathSum_eq_sum]
  have hEq : (Finset.univ : Finset (Quiver.Path q q)) = {.nil} := by
    ext γ
    simp [arch.isAcyclic.eq_nil γ]
  rw [hEq, Finset.sum_singleton, TauCeti.RepSpace.evalPath_nil, LinearMap.id_apply]

private lemma pathSum_of_isSource_of_ne (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q)
    {s q : Q} (hq : TauCeti.Quiver.IsSource q) (hsq : s ≠ q) :
    pathSum arch V s q = 0 := by
  have : IsEmpty (Quiver.Path s q) := ⟨fun γ ↦ hsq (hq.eq_of_path γ)⟩
  have : Finite (Quiver.Path s q) := arch.finite_path s q
  let _ : Fintype (Quiver.Path s q) := Fintype.ofFinite (Quiver.Path s q)
  rw [pathSum_eq_sum, Fintype.sum_empty]

private def pathEquivSigmaOfNe {s q : Q} (hsq : s ≠ q) :
    Quiver.Path s q ≃ Σ u : Q, Quiver.Path s u × (u ⟶ q) where
  toFun γ := match γ with
    | .nil => False.elim (hsq rfl)
    | .cons p α => ⟨_, p, α⟩
  invFun x := x.2.1.cons x.2.2
  left_inv γ := by
    cases γ with
    | nil => exact False.elim (hsq rfl)
    | cons p α => rfl
  right_inv x := by
    rcases x with ⟨u, p, α⟩
    rfl

private lemma pathSum_of_ne (arch : NetworkQuiver Q d k) (V : ThinQuiverRep Q)
    {s q : Q} (hsq : s ≠ q) :
    pathSum arch V s q =
      let _ : Fintype Q := Fintype.ofFinite Q
      let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
      ∑ u : Q, ∑ α : (u ⟶ q), V u q α (pathSum arch V s u) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
  have : Finite (Quiver.Path s q) := arch.finite_path s q
  let _ : Fintype (Quiver.Path s q) := Fintype.ofFinite (Quiver.Path s q)
  have : ∀ u : Q, Finite (Quiver.Path s u) := fun u ↦ arch.finite_path s u
  let _ : ∀ u : Q, Fintype (Quiver.Path s u) := fun u ↦ Fintype.ofFinite (Quiver.Path s u)
  rw [pathSum_eq_sum]
  rw [Fintype.sum_equiv (pathEquivSigmaOfNe hsq)
    (fun γ ↦ V.evalPath γ 1)
    (fun x ↦ V.evalPath (x.2.1.cons x.2.2) 1)
    (fun γ ↦ by
      cases γ with
      | nil => exact False.elim (hsq rfl)
      | cons p α => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply]
  rw [← map_sum (V u q α), ← pathSum_eq_sum]

/-- At every vertex `q`, the activation of the linear network `(V, 1)` on `1_d` equals the sum of
all directed path weights from the input vertices to `q`. -/
theorem linearNetwork_activation_ones_eq_sum_pathSum (arch : NetworkQuiver Q d k)
    (V : ThinQuiverRep Q) (q : Q) :
    (linearNetwork arch V).activation q 1 =
      ∑ i : Fin d, pathSum arch V (arch.inVertex i) q := by
  refine arch.induction (P := fun v ↦
    (linearNetwork arch V).activation v 1 =
      ∑ i : Fin d, pathSum arch V (arch.inVertex i) v) (fun v ih ↦ ?_) q
  by_cases hs : TauCeti.Quiver.IsSource v
  · rw [(linearNetwork arch V).activation_of_isSource hs 1, Pi.one_apply]
    let i₀ : Fin d := arch.inEquiv.symm ⟨v, hs⟩
    have hi₀ : arch.inVertex i₀ = v := arch.inVertex_inEquiv_symm hs
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [hi₀, pathSum_self]
    · intro i _ hne
      have hne' : arch.inVertex i ≠ v := by
        intro hEq
        exact hne (arch.inVertex_injective (hEq.trans hi₀.symm))
      exact pathSum_of_isSource_of_ne arch V hs hne'
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [linearNetwork_activation_of_not_isSource arch V hs 1,
      (linearNetwork arch V).preActivation_of_not_isSource hs 1]
    have hne : ∀ i : Fin d, arch.inVertex i ≠ v := fun i hEq ↦
      hs (hEq ▸ arch.isSource_inVertex i)
    calc
      ∑ u : Q, ∑ α : (u ⟶ v), (linearNetwork arch V).weights u v α
          ((linearNetwork arch V).activation u 1)
          = ∑ u : Q, ∑ α : (u ⟶ v), V u v α
              (∑ i : Fin d, pathSum arch V (arch.inVertex i) u) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            rw [linearNetwork_weights, ih u α]
      _ = ∑ u : Q, ∑ α : (u ⟶ v), ∑ i : Fin d,
            V u v α (pathSum arch V (arch.inVertex i) u) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            exact map_sum (V u v α) _ _
      _ = ∑ u : Q, ∑ i : Fin d, ∑ α : (u ⟶ v),
            V u v α (pathSum arch V (arch.inVertex i) u) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ u : Q, ∑ α : (u ⟶ v),
            V u v α (pathSum arch V (arch.inVertex i) u) := Finset.sum_comm
      _ = ∑ i : Fin d, pathSum arch V (arch.inVertex i) v := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (pathSum_of_ne arch V (hne i)).symm

/-- Linear evaluation `evalRepOnes` of a thin quiver representation `V` equals matrix evaluation
`evalMatOnes` applied to its path-contraction matrix `contractMatrix arch V`. -/
theorem evalRepOnes_eq_evalMatOnes_contractMatrix (arch : NetworkQuiver Q d k)
    (V : ThinQuiverRep Q) :
    evalRepOnes arch V = evalMatOnes (contractMatrix arch V) := by
  funext j
  rw [evalRepOnes_apply, evalMatOnes_apply, linearNetwork_activation_ones_eq_sum_pathSum]
  simp only [contractMatrix_apply]

/-- On any input `x` in the valid domain of `N`, the network function factors through the
induced matrix as `evalMatOnes (N.inducedMatrix x)`. -/
theorem networkFunction_eq_evalMatOnes_inducedMatrix (N : NeuralNetwork arch)
    {x : Fin d → ℝ} (hx : N.ValidInput x) :
    N.networkFunction x = evalMatOnes (N.inducedMatrix x) := by
  rw [networkFunction_eq_evalRepOnes_knowledgeMap N hx,
    evalRepOnes_eq_evalMatOnes_contractMatrix arch (N.knowledgeMap x),
    ← N.inducedMatrix_def x]

/-! ### Morphism and isomorphism equivariance -/

/-- Any morphism of neural networks intertwines neuron activations at every vertex `q` and every
input `x`. -/
theorem NeuralNetworkHom.activation_eq {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (q : Q) (x : Fin d → ℝ) :
    N₂.activation q x = τ.vertexMap q (N₁.activation q x) := by
  refine arch.induction (P := fun v ↦ N₂.activation v x = τ.vertexMap v (N₁.activation v x))
    (fun v ih ↦ ?_) q
  by_cases hs : TauCeti.Quiver.IsSource v
  · rw [N₂.activation_of_isSource hs x, N₁.activation_of_isSource hs x,
      τ.vertexMap_of_isSource hs, LinearMap.id_apply]
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [N₂.activation_of_not_isSource hs x, N₂.preActivation_of_not_isSource hs x,
      N₁.activation_of_not_isSource hs x, N₁.preActivation_of_not_isSource hs x]
    have hsum :
        (∑ u : Q, ∑ α : (u ⟶ v), N₂.weights u v α (N₂.activation u x)) =
          τ.vertexMap v (∑ u : Q, ∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) := by
      calc
        (∑ u : Q, ∑ α : (u ⟶ v), N₂.weights u v α (N₂.activation u x))
            = ∑ u : Q, ∑ α : (u ⟶ v), τ.vertexMap v (N₁.weights u v α (N₁.activation u x)) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
              rw [ih u α, ← τ.vertexMap_weights_apply α (N₁.activation u x)]
        _ = ∑ u : Q, τ.vertexMap v (∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              exact (map_sum (τ.vertexMap v) _ _).symm
        _ = τ.vertexMap v (∑ u : Q, ∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) :=
              (map_sum (τ.vertexMap v) _ _).symm
    rw [hsum, ← τ.vertexMap_act v _]

/-- Any morphism of neural networks intertwines neuron pre-activations at every vertex `q` and
every input `x`. -/
theorem NeuralNetworkHom.preActivation_eq {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkHom N₁ N₂) (q : Q) (x : Fin d → ℝ) :
    N₂.preActivation q x = τ.vertexMap q (N₁.preActivation q x) := by
  by_cases hs : TauCeti.Quiver.IsSource q
  · rw [N₂.preActivation_of_isSource hs x, N₁.preActivation_of_isSource hs x,
      τ.vertexMap_of_isSource hs, LinearMap.id_apply]
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [N₂.preActivation_of_not_isSource hs x, N₁.preActivation_of_not_isSource hs x]
    calc
      (∑ u : Q, ∑ α : (u ⟶ q), N₂.weights u q α (N₂.activation u x))
          = ∑ u : Q, ∑ α : (u ⟶ q), τ.vertexMap q (N₁.weights u q α (N₁.activation u x)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            rw [τ.activation_eq u x, ← τ.vertexMap_weights_apply α (N₁.activation u x)]
      _ = ∑ u : Q, τ.vertexMap q (∑ α : (u ⟶ q), N₁.weights u q α (N₁.activation u x)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            exact (map_sum (τ.vertexMap q) _ _).symm
      _ = τ.vertexMap q (∑ u : Q, ∑ α : (u ⟶ q), N₁.weights u q α (N₁.activation u x)) :=
            (map_sum (τ.vertexMap q) _ _).symm

/-- An isomorphism of neural networks `τ : NeuralNetworkIso N₁ N₂` intertwines both neuron
activations and pre-activations at every vertex `q` and every input `x`. -/
theorem cor_iso_activation_preActivation {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (q : Q) (x : Fin d → ℝ) :
    N₂.activation q x = τ.toHom.vertexMap q (N₁.activation q x) ∧
      N₂.preActivation q x = τ.toHom.vertexMap q (N₁.preActivation q x) :=
  ⟨τ.toHom.activation_eq q x, τ.toHom.preActivation_eq q x⟩

/-- Isomorphic neural networks induce the exact same network function on all inputs
`x : Fin d → ℝ`. -/
theorem thm_networkFunction_eq_of_isIsomorphic {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) (x : Fin d → ℝ) :
    N₁.networkFunction x = N₂.networkFunction x := by
  rw [isIsomorphic_iff] at hIso
  rcases hIso with ⟨τ⟩
  funext j
  rw [N₁.networkFunction_apply, N₂.networkFunction_apply,
    τ.toHom.activation_eq (arch.outVertex j) x,
    τ.toHom.vertexMap_outVertex j, LinearMap.id_apply]

/-- An isomorphism of neural networks preserves the valid input domain `ValidInput`. -/
theorem NeuralNetworkIso.validInput_iff {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) (x : Fin d → ℝ) :
    N₁.ValidInput x ↔ N₂.ValidInput x := by
  simp only [NeuralNetwork.validInput_iff]
  refine forall₂_congr fun q _ ↦ ?_
  rw [τ.toHom.preActivation_eq q x, ← τ.vertexEquiv_apply q]
  exact (map_ne_zero_iff (τ.vertexEquiv q) (τ.vertexEquiv q).injective).symm

/-- Isomorphic neural networks have the exact same valid input domain `ValidInput`. -/
theorem IsIsomorphic.validInput_iff {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) (x : Fin d → ℝ) :
    N₁.ValidInput x ↔ N₂.ValidInput x := by
  rw [isIsomorphic_iff] at hIso
  rcases hIso with ⟨τ⟩
  exact τ.validInput_iff x

/-! ### Gauge invariance of induced quiver representations and matrices -/

private lemma gauge_eq_gaugeOfIso {N₁ N₂ : NeuralNetwork arch} (τ : NeuralNetworkIso N₁ N₂) :
    τ.gauge = TauCeti.RepSpace.gaugeOfIso τ.iso := by
  refine TauCeti.GaugeGroup.ext fun q z ↦ ?_
  rw [τ.gauge_apply q, TauCeti.RepSpace.gaugeOfIso_apply]

private lemma gauge_apply_eq_iso_hom {N₁ N₂ : NeuralNetwork arch} (τ : NeuralNetworkIso N₁ N₂)
    (q : Q) (z : ℝ) :
    τ.gauge q z = (τ.iso.hom.app ((Paths.of Q).obj q)).hom z := by
  rw [τ.gauge_apply q]
  rfl

private lemma gauge_weights_apply {N₁ N₂ : NeuralNetwork arch} (τ : NeuralNetworkIso N₁ N₂)
    {u v : Q} (α : u ⟶ v) (z : ℝ) :
    τ.gauge v (N₁.weights u v α z) = N₂.weights u v α (τ.gauge u z) := by
  have hsmul : τ.gauge • N₁.weights = N₂.weights := by
    rw [gauge_eq_gaugeOfIso τ, TauCeti.RepSpace.gaugeOfIso_smul]
  have h1 := LinearMap.congr_fun (congrArg (fun R ↦ R u v α) hsmul) (τ.gauge u z)
  rw [TauCeti.RepSpace.gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, (τ.gauge u).symm_apply_apply] at h1
  exact h1

private lemma gauge_activation_eq {N₁ N₂ : NeuralNetwork arch} (τ : NeuralNetworkIso N₁ N₂)
    (q : Q) (x : Fin d → ℝ) :
    N₂.activation q x = τ.gauge q (N₁.activation q x) := by
  refine arch.induction (P := fun v ↦ N₂.activation v x = τ.gauge v (N₁.activation v x))
    (fun v ih ↦ ?_) q
  by_cases hs : TauCeti.Quiver.IsSource v
  · rw [N₂.activation_of_isSource hs x, N₁.activation_of_isSource hs x,
      τ.gauge_of_isSource hs, LinearEquiv.refl_apply]
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [N₂.activation_of_not_isSource hs x, N₂.preActivation_of_not_isSource hs x,
      N₁.activation_of_not_isSource hs x, N₁.preActivation_of_not_isSource hs x]
    have hsum :
        (∑ u : Q, ∑ α : (u ⟶ v), N₂.weights u v α (N₂.activation u x)) =
          τ.gauge v (∑ u : Q, ∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) := by
      calc
        (∑ u : Q, ∑ α : (u ⟶ v), N₂.weights u v α (N₂.activation u x))
            = ∑ u : Q, ∑ α : (u ⟶ v), τ.gauge v (N₁.weights u v α (N₁.activation u x)) := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
              rw [ih u α, ← gauge_weights_apply τ α (N₁.activation u x)]
        _ = ∑ u : Q, τ.gauge v (∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              exact (map_sum (τ.gauge v) _ _).symm
        _ = τ.gauge v (∑ u : Q, ∑ α : (u ⟶ v), N₁.weights u v α (N₁.activation u x)) :=
              (map_sum (τ.gauge v) _ _).symm
    rw [hsum, gauge_apply_eq_iso_hom, ← τ.comm_act v _, ← gauge_apply_eq_iso_hom]

private lemma gauge_preActivation_eq {N₁ N₂ : NeuralNetwork arch} (τ : NeuralNetworkIso N₁ N₂)
    (q : Q) (x : Fin d → ℝ) :
    N₂.preActivation q x = τ.gauge q (N₁.preActivation q x) := by
  by_cases hs : TauCeti.Quiver.IsSource q
  · rw [N₂.preActivation_of_isSource hs x, N₁.preActivation_of_isSource hs x,
      τ.gauge_of_isSource hs, LinearEquiv.refl_apply]
  · let _ : Fintype Q := Fintype.ofFinite Q
    let _ : ∀ u w : Q, Fintype (u ⟶ w) := fun u w ↦ Fintype.ofFinite (u ⟶ w)
    rw [N₂.preActivation_of_not_isSource hs x, N₁.preActivation_of_not_isSource hs x]
    calc
      (∑ u : Q, ∑ α : (u ⟶ q), N₂.weights u q α (N₂.activation u x))
          = ∑ u : Q, ∑ α : (u ⟶ q), τ.gauge q (N₁.weights u q α (N₁.activation u x)) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            rw [gauge_activation_eq τ u x, ← gauge_weights_apply τ α (N₁.activation u x)]
      _ = ∑ u : Q, τ.gauge q (∑ α : (u ⟶ q), N₁.weights u q α (N₁.activation u x)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            exact (map_sum (τ.gauge q) _ _).symm
      _ = τ.gauge q (∑ u : Q, ∑ α : (u ⟶ q), N₁.weights u q α (N₁.activation u x)) :=
            (map_sum (τ.gauge q) _ _).symm

/-- On valid inputs, the gauge group element associated with an isomorphism
`τ : NeuralNetworkIso N₁ N₂` transports the knowledge-map representation of `N₁` to that of
`N₂`. -/
theorem NeuralNetworkIso.gauge_smul_knowledgeMap {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) :
    τ.gauge • N₁.knowledgeMap x = N₂.knowledgeMap x := by
  refine TauCeti.RepSpace.ext fun u v α ↦ LinearMap.ext fun z ↦ ?_
  have hsmul : τ.gauge • N₁.weights = N₂.weights := by
    rw [gauge_eq_gaugeOfIso τ, TauCeti.RepSpace.gaugeOfIso_smul]
  have hw : τ.gauge v (N₁.weights u v α ((τ.gauge u).symm z)) = N₂.weights u v α z := by
    have h1 := LinearMap.congr_fun (congrArg (fun R ↦ R u v α) hsmul) z
    rw [TauCeti.RepSpace.gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h1
    exact h1
  have hne1 : τ.gauge u 1 ≠ 0 :=
    (map_ne_zero_iff (τ.gauge u) (τ.gauge u).injective).mpr one_ne_zero
  have hp : N₁.preActivation u x ≠ 0 := hx.preActivation_ne_zero_of_hom α
  have hscalar : ∀ r : ℝ, τ.gauge u r = r * τ.gauge u 1 := fun r ↦ by
    calc
      τ.gauge u r = τ.gauge u (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = r • τ.gauge u 1 := map_smul (τ.gauge u) r 1
      _ = r * τ.gauge u 1 := smul_eq_mul r (τ.gauge u 1)
  have hratio :
      N₂.activation u x / N₂.preActivation u x = N₁.activation u x / N₁.preActivation u x := by
    rw [gauge_activation_eq τ u x, gauge_preActivation_eq τ u x,
      hscalar (N₁.activation u x), hscalar (N₁.preActivation u x)]
    exact (div_eq_div_iff (mul_ne_zero hp hne1) hp).mpr (by ring)
  rw [TauCeti.RepSpace.gaugeSmul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, N₁.knowledgeMap_apply, N₂.knowledgeMap_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hw, hratio]

omit [Finite Q] [∀ u v : Q, Finite (u ⟶ v)] in
private lemma eqToIso_trans_toQuiverRep_hom_app
    {x₁ x₂ y₁ y₂ : ThinQuiverRep Q} (h₁ : x₁ = y₁) (h₂ : x₂ = y₂)
    (e : y₁.toQuiverRep ≅ y₂.toQuiverRep) (q : Q) :
    ((eqToIso (congrArg TauCeti.RepSpace.toQuiverRep h₁) ≪≫ e ≪≫
      eqToIso (congrArg TauCeti.RepSpace.toQuiverRep h₂.symm)).hom.app
      ((Paths.of Q).obj q)).hom = (e.hom.app ((Paths.of Q).obj q)).hom := by
  subst h₁ h₂
  simp
  rfl

/-- An isomorphism `τ : NeuralNetworkIso N₁ N₂` induces an isomorphism of the associated linear
knowledge-map networks on any valid input `x`. -/
noncomputable def NeuralNetworkIso.knowledgeMapIso {N₁ N₂ : NeuralNetwork arch}
    (τ : NeuralNetworkIso N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) :
    NeuralNetworkIso (linearNetwork arch (N₁.knowledgeMap x))
      (linearNetwork arch (N₂.knowledgeMap x)) where
  iso :=
    eqToIso (congrArg TauCeti.RepSpace.toQuiverRep
      (linearNetwork_weights arch (N₁.knowledgeMap x))) ≪≫
    TauCeti.RepSpace.isoOfSmulEq τ.gauge (τ.gauge_smul_knowledgeMap hx) ≪≫
    eqToIso (congrArg TauCeti.RepSpace.toQuiverRep
      (linearNetwork_weights arch (N₂.knowledgeMap x)).symm)
  hom_source q hq := by
    rw [eqToIso_trans_toQuiverRep_hom_app
      (linearNetwork_weights arch (N₁.knowledgeMap x))
      (linearNetwork_weights arch (N₂.knowledgeMap x)),
      TauCeti.RepSpace.isoOfSmulEq_hom_app, τ.gauge_of_isSource hq]
    rfl
  hom_sink q hq := by
    rw [eqToIso_trans_toQuiverRep_hom_app
      (linearNetwork_weights arch (N₁.knowledgeMap x))
      (linearNetwork_weights arch (N₂.knowledgeMap x)),
      TauCeti.RepSpace.isoOfSmulEq_hom_app, τ.gauge_of_isSink hq]
    rfl
  comm_act q z := by
    rw [linearNetwork_act, linearNetwork_act]
    rfl

/-- For isomorphic neural networks `N₁` and `N₂` and any valid input `x`, the induced quiver
representations `N₁.knowledgeMap x` and `N₂.knowledgeMap x` are isomorphic. -/
theorem thm_inducedQuivReps {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) :
    Nonempty ((N₁.knowledgeMap x).toQuiverRep ≅ (N₂.knowledgeMap x).toQuiverRep) := by
  rw [isIsomorphic_iff] at hIso
  rcases hIso with ⟨τ⟩
  exact ⟨TauCeti.RepSpace.isoOfSmulEq τ.gauge (τ.gauge_smul_knowledgeMap hx)⟩

/-- Double-framed gauge invariance of `contractMatrix`: a gauge transformation fixing every
source and sink vertex preserves the path-contraction matrix. -/
theorem contractMatrix_smul_of_source_sink (arch : NetworkQuiver Q d k)
    (V : ThinQuiverRep Q) (g : TauCeti.GaugeGroup ℝ (fun _ : Q ↦ ℝ))
    (hSource : ∀ q : Q, TauCeti.Quiver.IsSource q → g q = LinearEquiv.refl ℝ ℝ)
    (hSink : ∀ q : Q, TauCeti.Quiver.IsSink q → g q = LinearEquiv.refl ℝ ℝ) :
    contractMatrix arch (g • V) = contractMatrix arch V := by
  ext j i
  rw [contractMatrix_apply, contractMatrix_apply]
  have : Finite (Quiver.Path (arch.inVertex i) (arch.outVertex j)) :=
    arch.finite_path (arch.inVertex i) (arch.outVertex j)
  let _ : Fintype (Quiver.Path (arch.inVertex i) (arch.outVertex j)) :=
    Fintype.ofFinite (Quiver.Path (arch.inVertex i) (arch.outVertex j))
  rw [pathSum_eq_sum, pathSum_eq_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [TauCeti.RepSpace.evalPath_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, hSource _ (arch.isSource_inVertex i),
    hSink _ (arch.isSink_outVertex j)]
  rfl

/-- Isomorphic neural networks induce the exact same matrix on every valid input `x`. -/
theorem thm_sameMatrices {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) :
    N₁.inducedMatrix x = N₂.inducedMatrix x := by
  rw [isIsomorphic_iff] at hIso
  rcases hIso with ⟨τ⟩
  rw [N₁.inducedMatrix_def, N₂.inducedMatrix_def, ← τ.gauge_smul_knowledgeMap hx]
  exact (contractMatrix_smul_of_source_sink arch (N₁.knowledgeMap x) τ.gauge
    (fun _ hq ↦ τ.gauge_of_isSource hq) (fun _ hq ↦ τ.gauge_of_isSink hq)).symm

end Factorization

end Papers.arxiv_2409_13163
