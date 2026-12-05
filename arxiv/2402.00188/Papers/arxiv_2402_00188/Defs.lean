module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stochastic Block Models, Homomorphism Densities, and Subgraph Patterns

Canonical setup for the graph pencil method (`arXiv:2402.00188v1`): a stochastic block model
`SBM(π, B)` on `K` blocks realized as the finite-matrix graphon
`TauCeti.DenseGraphLimits.Graphon.ofMatrix` over a discrete probability measure on `Fin K`,
together with its finite-sum homomorphism density formula, block normalized degrees, star
patterns, and `(ℓ, c, r)` birooted tootsie-roll / bistar patterns.

## Main declarations

- `Papers.arxiv_2402_00188.sbmMeasure`: discrete probability measure on `Fin K` with atom weights
  `π`.
- `Papers.arxiv_2402_00188.sbmGraphon`: the SBM realized as a `TauCeti.DenseGraphLimits.Graphon`.
- `Papers.arxiv_2402_00188.sym2EdgeWeight`: edge weight `B (φ u) (φ v)` on unordered pairs.
- `Papers.arxiv_2402_00188.sbmHomDensity`: algebraic homomorphism density of a simple graph in
  `(π, B)`.
- `Papers.arxiv_2402_00188.homDensity_sbmGraphon`: bridges `TauCeti.DenseGraphLimits.homDensity`
  of `sbmGraphon` to `sbmHomDensity`.
- `Papers.arxiv_2402_00188.blockDegree`: normalized block degree `d k = ∑ j, π j * B j k`.
- `Papers.arxiv_2402_00188.starPattern`, `Papers.arxiv_2402_00188.tootsieRollGraph`,
  `Papers.arxiv_2402_00188.bistarPattern`: star, tootsie-roll, and bistar pattern graphs.

## Source correspondence

- `050problemsetupandnotation.tex:28-36`: `sbmMeasure`,
  `sbmGraphon`.
- `050problemsetupandnotation.tex:112-146`: `sbmHomDensity`,
  `homDensity_sbmGraphon`.
- `060themethodSubgraphToSBM.tex:114`: `blockDegree`.
- `060themethodSubgraphToSBM.tex:125,663-687`, `070themethodDataToSBM.tex:18-43`:
  `starPattern`, `tootsieRollGraph`, `bistarPattern`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_00188

open MeasureTheory SimpleGraph TauCeti.DenseGraphLimits

/-! ### Discrete probability measure and graphon for `SBM(π, B)` -/

section SBMMeasure

variable {K : ℕ}

/-- The probability mass function on `Fin K` with weights `π`. -/
noncomputable def sbmPMF (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) : PMF (Fin K) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (π k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hπ₀ k), hπ₁, ENNReal.ofReal_one])

/-- The discrete probability measure on `Fin K` with block probabilities `π`. -/
noncomputable def sbmMeasure (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) : Measure (Fin K) :=
  (sbmPMF π hπ₀ hπ₁).toMeasure

/-- Definitional characterization of `sbmMeasure`. -/
theorem sbmMeasure_def (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k) (hπ₁ : ∑ k, π k = 1) :
    sbmMeasure π hπ₀ hπ₁ = (sbmPMF π hπ₀ hπ₁).toMeasure := (rfl)

/-- `sbmMeasure` is a probability measure on `Fin K`. -/
instance instIsProbabilityMeasureSbmMeasure (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) : IsProbabilityMeasure (sbmMeasure π hπ₀ hπ₁) := by
  rw [sbmMeasure_def]
  infer_instance

/-- The measure of a singleton `{k}` under `sbmMeasure` is `ENNReal.ofReal (π k)`. -/
@[simp]
theorem sbmMeasure_singleton (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) (k : Fin K) :
    sbmMeasure π hπ₀ hπ₁ {k} = ENNReal.ofReal (π k) := by
  rw [sbmMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    sbmPMF, PMF.ofFintype_apply]

/-- The real-valued measure of `{k}` under `sbmMeasure` equals `π k`. -/
@[simp]
theorem sbmMeasure_real_singleton (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) (k : Fin K) :
    (sbmMeasure π hπ₀ hπ₁).real {k} = π k := by
  rw [measureReal_def, sbmMeasure_singleton, ENNReal.toReal_ofReal (hπ₀ k)]

/-- Realizes `SBM(π, B)` as a `TauCeti.DenseGraphLimits.Graphon` via `Graphon.ofMatrix`. -/
noncomputable def sbmGraphon (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) :
    Graphon (Fin K) (sbmMeasure π hπ₀ hπ₁) :=
  Graphon.ofMatrix (sbmMeasure π hπ₀ hπ₁) (fun i j ↦ ⟨B i j, hB₀₁ i j⟩)
    fun i j ↦ Subtype.ext (hB.apply j i)

/-- Definitional characterization of `sbmGraphon`. -/
theorem sbmGraphon_def (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k) (hπ₁ : ∑ k, π k = 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) :
    sbmGraphon π hπ₀ hπ₁ B hB hB₀₁ =
      Graphon.ofMatrix (sbmMeasure π hπ₀ hπ₁) (fun i j ↦ ⟨B i j, hB₀₁ i j⟩)
        (fun i j ↦ Subtype.ext (hB.apply j i)) := (rfl)

/-- Evaluating `sbmGraphon` at blocks `(i, j)` yields `B i j`. -/
@[simp]
theorem sbmGraphon_apply (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k) (hπ₁ : ∑ k, π k = 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) (i j : Fin K) :
    sbmGraphon π hπ₀ hπ₁ B hB hB₀₁ i j = B i j := by
  rw [sbmGraphon_def, Graphon.ofMatrix_apply]

end SBMMeasure

/-! ### Algebraic homomorphism density of an SBM -/

section HomomorphismDensity

/-- Edge weight `B (φ u) (φ v)` on an unordered pair `s(u, v) : Sym2 V` for a symmetric matrix
`B`. -/
def sym2EdgeWeight {K : ℕ} {V : Type*} (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (φ : V → Fin K) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ B (φ i) (φ j), fun i j ↦ hB.apply (φ j) (φ i)⟩ e

/-- Definitional unfolding of `sym2EdgeWeight`. -/
theorem sym2EdgeWeight_def {K : ℕ} {V : Type*} (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (φ : V → Fin K) (e : Sym2 V) :
    sym2EdgeWeight B hB φ e =
      Sym2.lift ⟨fun i j ↦ B (φ i) (φ j), fun i j ↦ hB.apply (φ j) (φ i)⟩ e := (rfl)

/-- Evaluating `sym2EdgeWeight` on `s(u, v)` yields `B (φ u) (φ v)`. -/
@[simp]
theorem sym2EdgeWeight_mk {K : ℕ} {V : Type*} (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (φ : V → Fin K) (u v : V) :
    sym2EdgeWeight B hB φ s(u, v) = B (φ u) (φ v) := (rfl)

/-- Mapping an edge along `f : V → V'` composes the assignment with `f`. -/
@[simp]
theorem sym2EdgeWeight_map {K : ℕ} {V V' : Type*} (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (f : V → V') (φ : V' → Fin K) (e : Sym2 V) :
    sym2EdgeWeight B hB φ (Sym2.map f e) = sym2EdgeWeight B hB (φ ∘ f) e := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- On `sbmGraphon`, `TauCeti.DenseGraphLimits.edgeFactor` coincides with `sym2EdgeWeight`. -/
@[simp]
theorem edgeFactor_sbmGraphon {K : ℕ} {V : Type*} (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) (φ : V → Fin K) (e : Sym2 V) :
    edgeFactor (sbmGraphon π hπ₀ hπ₁ B hB hB₀₁) φ e = sym2EdgeWeight B hB φ e := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- The finite-sum homomorphism density of a finite simple graph `F` in `SBM(π, B)`, defined for
any block weight vector `π` and symmetric matrix `B` over `ℝ`. -/
def sbmHomDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] : ℝ :=
  ∑ φ : V → Fin K, (∏ i : V, π (φ i)) * ∏ e ∈ F.edgeFinset, sym2EdgeWeight B hB φ e

/-- Definitional unfolding of `sbmHomDensity`. -/
theorem sbmHomDensity_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    sbmHomDensity π B hB F =
      ∑ φ : V → Fin K, (∏ i : V, π (φ i)) * ∏ e ∈ F.edgeFinset, sym2EdgeWeight B hB φ e := (rfl)

private theorem sbmMeasure_pi_real_singleton {K : ℕ} {V : Type*} [Fintype V]
    (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k) (hπ₁ : ∑ k, π k = 1) (φ : V → Fin K) :
    (Measure.pi fun _ : V ↦ sbmMeasure π hπ₀ hπ₁).real {φ} = ∏ i : V, π (φ i) := by
  classical
  have hpi : (Measure.pi fun _ : V ↦ sbmMeasure π hπ₀ hπ₁) {φ} =
      ∏ i : V, sbmMeasure π hπ₀ hπ₁ {φ i} := Measure.pi_singleton _ φ
  rw [measureReal_def, hpi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, sbmMeasure_real_singleton]

/-- `TauCeti.DenseGraphLimits.homDensity` evaluated at `sbmGraphon` equals the explicit finite
sum `sbmHomDensity` over block assignments `V → Fin K`. -/
theorem homDensity_sbmGraphon {K : ℕ} (π : Fin K → ℝ) (hπ₀ : ∀ k, 0 ≤ π k)
    (hπ₁ : ∑ k, π k = 1) (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm)
    (hB₀₁ : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    homDensity F (sbmGraphon π hπ₀ hπ₁ B hB hB₀₁) = sbmHomDensity π B hB F := by
  classical
  rw [homDensity_def, integral_fintype (integrable_homDensity_integrand F _), sbmHomDensity_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [smul_eq_mul, sbmMeasure_pi_real_singleton]
  congr 1
  exact Finset.prod_congr rfl fun e _ ↦ edgeFactor_sbmGraphon π hπ₀ hπ₁ B hB hB₀₁ φ e

/-- `sbmHomDensity` is invariant under graph isomorphisms. -/
theorem sbmHomDensity_eq_of_iso {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (e : F₁ ≃g F₂) :
    sbmHomDensity π B hB F₁ = sbmHomDensity π B hB F₂ := by
  classical
  rw [sbmHomDensity_def, sbmHomDensity_def]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K))) _ _ fun φ ↦ ?_
  have hprodV : (∏ i : V₁, π (φ i)) =
      ∏ j : V₂, π ((Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) φ) j) := by
    symm
    exact Fintype.prod_equiv e.toEquiv.symm _ _ fun j ↦ by
      simp [Equiv.arrowCongr_apply]
  have hprodE : (∏ c ∈ F₁.edgeFinset, sym2EdgeWeight B hB φ c) =
      ∏ d ∈ F₂.edgeFinset,
        sym2EdgeWeight B hB (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) φ) d := by
    rw [Finset.prod_subtype F₁.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset),
      Finset.prod_subtype F₂.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)]
    refine Fintype.prod_equiv e.mapEdgeSet _ _ fun c ↦ ?_
    change sym2EdgeWeight B hB φ (c : Sym2 V₁) =
      sym2EdgeWeight B hB (φ ∘ e.symm) (Sym2.map e (c : Sym2 V₁))
    rw [sym2EdgeWeight_map]
    congr 1
    funext x
    simp
  rw [hprodV, hprodE]

/-- Permuting the blocks of an SBM leaves every `sbmHomDensity` invariant. -/
theorem sbmHomDensity_reindex {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (σ : Equiv.Perm (Fin K)) {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    sbmHomDensity (π ∘ σ) (B.submatrix σ σ) (hB.submatrix σ) F = sbmHomDensity π B hB F := by
  rw [sbmHomDensity_def, sbmHomDensity_def]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) σ) _ _ fun φ ↦ ?_
  rfl

/-- When `∑ k, π k = 1`, the edgeless graph on `V` has `sbmHomDensity` equal to `1`. -/
@[simp]
theorem sbmHomDensity_bot {K : ℕ} (π : Fin K → ℝ) (hπ₁ : ∑ k, π k = 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V] :
    sbmHomDensity π B hB (⊥ : SimpleGraph V) = 1 := by
  rw [sbmHomDensity_def]
  have hempty : ∀ (inst : Fintype (⊥ : SimpleGraph V).edgeSet),
      @SimpleGraph.edgeFinset V ⊥ inst = ∅ := fun inst ↦ by
    rw [Subsingleton.elim inst fintypeEdgeSetBot, edgeFinset_bot]
  simp_rw [hempty, Finset.prod_empty, mul_one]
  rw [← Fintype.prod_sum (fun (_ : V) (k : Fin K) ↦ π k)]
  simp only [hπ₁, Finset.prod_const_one]

/-- `sbmHomDensity` is multiplicative over disjoint unions `F₁ ⊕g F₂`. -/
@[simp]
theorem sbmHomDensity_sum {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂) [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] :
    sbmHomDensity π B hB (F₁ ⊕g F₂) = sbmHomDensity π B hB F₁ * sbmHomDensity π B hB F₂ := by
  classical
  rw [sbmHomDensity_def, sbmHomDensity_def, sbmHomDensity_def]
  let eMap : (V₁ ⊕ V₂ → Fin K) ≃ (V₁ → Fin K) × (V₂ → Fin K) :=
    Equiv.sumArrowEquivProdArrow V₁ V₂ (Fin K)
  rw [Fintype.sum_equiv eMap _ (fun p ↦
    ((∏ i : V₁, π (p.1 i)) * ∏ c ∈ F₁.edgeFinset, sym2EdgeWeight B hB p.1 c) *
      ((∏ j : V₂, π (p.2 j)) * ∏ d ∈ F₂.edgeFinset, sym2EdgeWeight B hB p.2 d))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
    rw [Finset.mul_sum]
  · intro φ
    have hV : (∏ i : V₁ ⊕ V₂, π (φ i)) =
        (∏ i : V₁, π (φ (Sum.inl i))) * ∏ j : V₂, π (φ (Sum.inr j)) :=
      Fintype.prod_sum_type (fun x ↦ π (φ x))
    have key : ∀ s : F₁.edgeSet ⊕ F₂.edgeSet,
        Sum.elim (fun c : F₁.edgeSet ↦ sym2EdgeWeight B hB (φ ∘ Sum.inl) (c : Sym2 V₁))
            (fun d : F₂.edgeSet ↦ sym2EdgeWeight B hB (φ ∘ Sum.inr) (d : Sym2 V₂)) s =
          sym2EdgeWeight B hB φ
            ((edgeSetSumEquiv.symm s : (F₁ ⊕g F₂).edgeSet) : Sym2 (V₁ ⊕ V₂)) := by
      rintro (⟨c, hc⟩ | ⟨d, hd⟩)
      · induction c using Sym2.ind with
        | _ u v =>
          simp only [Sum.elim_inl]
          rw [← sym2EdgeWeight_map]
          rfl
      · induction d using Sym2.ind with
        | _ u v =>
          simp only [Sum.elim_inr]
          rw [← sym2EdgeWeight_map]
          rfl
    have hE : (∏ d ∈ (F₁ ⊕g F₂).edgeFinset, sym2EdgeWeight B hB φ d) =
        (∏ c ∈ F₁.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inl) c) *
          ∏ d ∈ F₂.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inr) d := by
      calc ∏ d ∈ (F₁ ⊕g F₂).edgeFinset, sym2EdgeWeight B hB φ d
          = ∏ d : (F₁ ⊕g F₂).edgeSet, sym2EdgeWeight B hB φ (d : Sym2 (V₁ ⊕ V₂)) :=
            Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _
        _ = ∏ s : F₁.edgeSet ⊕ F₂.edgeSet,
              Sum.elim (fun c : F₁.edgeSet ↦ sym2EdgeWeight B hB (φ ∘ Sum.inl) (c : Sym2 V₁))
                (fun d : F₂.edgeSet ↦ sym2EdgeWeight B hB (φ ∘ Sum.inr) (d : Sym2 V₂)) s :=
            (Fintype.prod_equiv edgeSetSumEquiv.symm _ _ key).symm
        _ = (∏ c : F₁.edgeSet, sym2EdgeWeight B hB (φ ∘ Sum.inl) (c : Sym2 V₁)) *
              ∏ d : F₂.edgeSet, sym2EdgeWeight B hB (φ ∘ Sum.inr) (d : Sym2 V₂) :=
            Fintype.prod_sum_type ..
        _ = _ := by
            congr 1 <;>
              exact (Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _).symm
    rw [hV, hE]
    change ((∏ i : V₁, π (φ (Sum.inl i))) * ∏ j : V₂, π (φ (Sum.inr j))) *
        ((∏ c ∈ F₁.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inl) c) *
          ∏ d ∈ F₂.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inr) d) =
      ((∏ i : V₁, π (φ (Sum.inl i))) *
        ∏ c ∈ F₁.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inl) c) *
        ((∏ j : V₂, π (φ (Sum.inr j))) *
          ∏ d ∈ F₂.edgeFinset, sym2EdgeWeight B hB (φ ∘ Sum.inr) d)
    ring

end HomomorphismDensity

/-! ### Normalized block degrees and canonical subgraph patterns -/

section Patterns

/-- The normalized degree `d_k = ∑ j, π_j B_{jk}` of block `k` in `SBM(π, B)`. -/
def blockDegree {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin K, π j * B j k

/-- Definitional unfolding of `blockDegree`. -/
theorem blockDegree_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ) :
    blockDegree π B = fun k ↦ ∑ j : Fin K, π j * B j k := (rfl)

/-- Evaluation formula for `blockDegree`. -/
theorem blockDegree_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (k : Fin K) :
    blockDegree π B k = ∑ j : Fin K, π j * B j k := (rfl)

/-- Under a block permutation `σ`, `blockDegree` transforms by composition with `σ`. -/
@[simp]
theorem blockDegree_reindex {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    blockDegree (π ∘ σ) (B.submatrix σ σ) k = blockDegree π B (σ k) := by
  simp only [blockDegree_apply, Function.comp_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- The `r`-edge star graph `K_{1,r}` on `Fin (r + 1)` centered at `0`. -/
def starPattern (r : ℕ) : SimpleGraph (Fin (r + 1)) :=
  SimpleGraph.starGraph (0 : Fin (r + 1))

/-- Definitional characterization of `starPattern`. -/
theorem starPattern_def (r : ℕ) :
    starPattern r = SimpleGraph.starGraph (0 : Fin (r + 1)) := (rfl)

/-- Adjacency characterization of `starPattern`. -/
@[simp]
theorem starPattern_adj {r : ℕ} {u v : Fin (r + 1)} :
    (starPattern r).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  rw [starPattern_def, SimpleGraph.starGraph_adj]

/-- Decidable adjacency instance for `starPattern`. -/
instance instDecidableRelStarPatternAdj (r : ℕ) : DecidableRel (starPattern r).Adj := by
  rw [starPattern_def]
  infer_instance

private def tootsieAdj (hasEdge : Bool) {ℓ c r : ℕ} :
    (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) → (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) → Prop
  | Sum.inl false, Sum.inl true => hasEdge = true
  | Sum.inl true, Sum.inl false => hasEdge = true
  | Sum.inl false, Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl false => True
  | Sum.inl false, Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl false => True
  | Sum.inl true, Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl true => True
  | Sum.inl true, Sum.inr (Sum.inr (Sum.inr _)) => True
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl true => True
  | _, _ => False

/-- Boolean decision predicate for adjacency in `tootsieRollGraph`. -/
@[expose] def tootsieAdjBool (hasEdge : Bool) {ℓ c r : ℕ} :
    (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) → (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) → Bool
  | Sum.inl false, Sum.inl true => hasEdge
  | Sum.inl true, Sum.inl false => hasEdge
  | Sum.inl false, Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inl _), Sum.inl false => true
  | Sum.inl false, Sum.inr (Sum.inr (Sum.inl _)) => true
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl false => true
  | Sum.inl true, Sum.inr (Sum.inr (Sum.inl _)) => true
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl true => true
  | Sum.inl true, Sum.inr (Sum.inr (Sum.inr _)) => true
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl true => true
  | _, _ => false

private lemma tootsieAdj_symm (hasEdge : Bool) {ℓ c r : ℕ} :
    Std.Symm (tootsieAdj hasEdge (ℓ := ℓ) (c := c) (r := r)) where
  symm := by
    rintro (a | a | a | a) (b | b | b | b) h
    · cases a <;> cases b <;> exact h
    all_goals first | exact h | cases a <;> exact h | cases b <;> exact h

private lemma tootsieAdj_loopless (hasEdge : Bool) {ℓ c r : ℕ} :
    Std.Irrefl (tootsieAdj hasEdge (ℓ := ℓ) (c := c) (r := r)) where
  irrefl x h := by
    rcases x with (b | x | x | x)
    · cases b <;> simp [tootsieAdj] at h
    · simp [tootsieAdj] at h
    · simp [tootsieAdj] at h
    · simp [tootsieAdj] at h

/-- The birooted `(ℓ, c, r)` tootsie-roll graph with `ℓ` left leaves on `Sum.inl false`,
`r` right leaves on `Sum.inl true`, `c` common two-hop neighbors, and optional central edge
`hasEdge`. -/
def tootsieRollGraph (hasEdge : Bool) (ℓ c r : ℕ) :
    SimpleGraph (Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) where
  Adj := tootsieAdj hasEdge
  symm := tootsieAdj_symm hasEdge
  loopless := tootsieAdj_loopless hasEdge

private lemma tootsieRollGraph_adj_eq (hasEdge : Bool) (ℓ c r : ℕ)
    (x y : Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) :
    (tootsieRollGraph hasEdge ℓ c r).Adj x y = tootsieAdj hasEdge x y := rfl

/-- Adjacency in `tootsieRollGraph` holds iff the Boolean predicate `tootsieAdjBool` returns
`true`. -/
theorem tootsieRollGraph_adj_iff_bool (hasEdge : Bool) (ℓ c r : ℕ)
    (x y : Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) :
    (tootsieRollGraph hasEdge ℓ c r).Adj x y ↔ tootsieAdjBool hasEdge x y = true := by
  rw [tootsieRollGraph_adj_eq]
  rcases x with (b₁ | x₁ | x₁ | x₁) <;> rcases y with (b₂ | y₂ | y₂ | y₂)
  · cases b₁ <;> cases b₂ <;> simp [tootsieAdj, tootsieAdjBool]
  · cases b₁ <;> simp [tootsieAdj, tootsieAdjBool]
  · cases b₁ <;> simp [tootsieAdj, tootsieAdjBool]
  · cases b₁ <;> simp [tootsieAdj, tootsieAdjBool]
  · cases b₂ <;> simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · cases b₂ <;> simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · cases b₂ <;> simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]
  · simp [tootsieAdj, tootsieAdjBool]

/-- Explicit adjacency rules for `tootsieRollGraph`. -/
@[simp]
theorem tootsieRollGraph_adj_roots (hasEdge : Bool) (ℓ c r : ℕ) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl false) (Sum.inl true) ↔ hasEdge = true := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem tootsieRollGraph_adj_roots_symm (hasEdge : Bool) (ℓ c r : ℕ) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl true) (Sum.inl false) ↔ hasEdge = true := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem tootsieRollGraph_adj_leftLeaf (hasEdge : Bool) (ℓ c r : ℕ) (i : Fin ℓ) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl false) (Sum.inr (Sum.inl i)) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_leftLeaf_symm (hasEdge : Bool) (ℓ c r : ℕ) (i : Fin ℓ) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inl i)) (Sum.inl false) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_common_left (hasEdge : Bool) (ℓ c r : ℕ) (w : Fin c) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl false) (Sum.inr (Sum.inr (Sum.inl w))) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_common_left_symm (hasEdge : Bool) (ℓ c r : ℕ) (w : Fin c) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inr (Sum.inl w))) (Sum.inl false) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_common_right (hasEdge : Bool) (ℓ c r : ℕ) (w : Fin c) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl true) (Sum.inr (Sum.inr (Sum.inl w))) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_common_right_symm (hasEdge : Bool) (ℓ c r : ℕ) (w : Fin c) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inr (Sum.inl w))) (Sum.inl true) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_rightLeaf (hasEdge : Bool) (ℓ c r : ℕ) (j : Fin r) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl true) (Sum.inr (Sum.inr (Sum.inr j))) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

@[simp]
theorem tootsieRollGraph_adj_rightLeaf_symm (hasEdge : Bool) (ℓ c r : ℕ) (j : Fin r) :
    (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inr (Sum.inr j))) (Sum.inl true) := by
  rw [tootsieRollGraph_adj_eq, tootsieAdj]; trivial

/-- Non-adjacency rules for `tootsieRollGraph`. -/
@[simp]
theorem not_tootsieRollGraph_adj_true_leftLeaf (hasEdge : Bool) (ℓ c r : ℕ) (i : Fin ℓ) :
    ¬ (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl true) (Sum.inr (Sum.inl i)) := by
  simp [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem not_tootsieRollGraph_adj_leftLeaf_true (hasEdge : Bool) (ℓ c r : ℕ) (i : Fin ℓ) :
    ¬ (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inl i)) (Sum.inl true) := by
  simp [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem not_tootsieRollGraph_adj_false_rightLeaf (hasEdge : Bool) (ℓ c r : ℕ) (j : Fin r) :
    ¬ (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inl false) (Sum.inr (Sum.inr (Sum.inr j))) := by
  simp [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem not_tootsieRollGraph_adj_rightLeaf_false (hasEdge : Bool) (ℓ c r : ℕ) (j : Fin r) :
    ¬ (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr (Sum.inr (Sum.inr j))) (Sum.inl false) := by
  simp [tootsieRollGraph_adj_eq, tootsieAdj]

@[simp]
theorem not_tootsieRollGraph_adj_inr_inr (hasEdge : Bool) (ℓ c r : ℕ)
    (u v : Fin ℓ ⊕ Fin c ⊕ Fin r) :
    ¬ (tootsieRollGraph hasEdge ℓ c r).Adj (Sum.inr u) (Sum.inr v) := by
  rw [tootsieRollGraph_adj_eq]
  rcases u with (u | u | u) <;> rcases v with (v | v | v) <;> simp [tootsieAdj]

/-- Complete `iff` characterization of adjacency in `tootsieRollGraph`. -/
theorem tootsieRollGraph_adj_iff (hasEdge : Bool) (ℓ c r : ℕ)
    (x y : Bool ⊕ Fin ℓ ⊕ Fin c ⊕ Fin r) :
    (tootsieRollGraph hasEdge ℓ c r).Adj x y ↔
      (hasEdge = true ∧
        ((x = Sum.inl false ∧ y = Sum.inl true) ∨ (x = Sum.inl true ∧ y = Sum.inl false))) ∨
      (∃ i, (x = Sum.inl false ∧ y = Sum.inr (Sum.inl i)) ∨
        (x = Sum.inr (Sum.inl i) ∧ y = Sum.inl false)) ∨
      (∃ w, (x = Sum.inl false ∧ y = Sum.inr (Sum.inr (Sum.inl w))) ∨
        (x = Sum.inr (Sum.inr (Sum.inl w)) ∧ y = Sum.inl false) ∨
        (x = Sum.inl true ∧ y = Sum.inr (Sum.inr (Sum.inl w))) ∨
        (x = Sum.inr (Sum.inr (Sum.inl w)) ∧ y = Sum.inl true)) ∨
      (∃ j, (x = Sum.inl true ∧ y = Sum.inr (Sum.inr (Sum.inr j))) ∨
        (x = Sum.inr (Sum.inr (Sum.inr j)) ∧ y = Sum.inl true)) := by
  rw [tootsieRollGraph_adj_eq]
  rcases x with (b₁ | x₁ | x₁ | x₁) <;> rcases y with (b₂ | y₂ | y₂ | y₂)
  · cases b₁ <;> cases b₂ <;> simp [tootsieAdj]
  · cases b₁ <;> simp [tootsieAdj]
  · cases b₁ <;> simp [tootsieAdj]
  · cases b₁ <;> simp [tootsieAdj]
  · cases b₂ <;> simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]
  · cases b₂ <;> simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]
  · cases b₂ <;> simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]
  · simp [tootsieAdj]

/-- Decidable adjacency instance for `tootsieRollGraph`. -/
instance instDecidableRelTootsieRollGraphAdj (hasEdge : Bool) (ℓ c r : ℕ) :
    DecidableRel (tootsieRollGraph hasEdge ℓ c r).Adj := fun x y ↦
  decidable_of_iff (tootsieAdjBool hasEdge x y = true)
    (tootsieRollGraph_adj_iff_bool hasEdge ℓ c r x y).symm

/-- The bistar graph with a central edge, `a` leaves at the left endpoint, and `b` leaves at
the right endpoint. -/
def bistarPattern (a b : ℕ) : SimpleGraph (Bool ⊕ Fin a ⊕ Fin 0 ⊕ Fin b) :=
  tootsieRollGraph true a 0 b

/-- Definitional unfolding of `bistarPattern`. -/
theorem bistarPattern_def (a b : ℕ) :
    bistarPattern a b = tootsieRollGraph true a 0 b := (rfl)

/-- Adjacency equivalence between `bistarPattern a b` and `tootsieRollGraph true a 0 b`. -/
@[simp]
theorem bistarPattern_adj (a b : ℕ) (x y : Bool ⊕ Fin a ⊕ Fin 0 ⊕ Fin b) :
    (bistarPattern a b).Adj x y ↔ (tootsieRollGraph true a 0 b).Adj x y := by
  rw [bistarPattern_def]

/-- Decidable adjacency instance for `bistarPattern`. -/
instance instDecidableRelBistarPatternAdj (a b : ℕ) :
    DecidableRel (bistarPattern a b).Adj := fun x y ↦
  decidable_of_iff ((tootsieRollGraph true a 0 b).Adj x y) (bistarPattern_adj a b x y).symm

/-- Left-root degree of `bistarPattern a b` is `a + 1`. -/
@[simp]
theorem bistarPattern_degree_left (a b : ℕ) :
    (bistarPattern a b).degree (Sum.inl false) = a + 1 := by
  have hnb : (bistarPattern a b).neighborFinset (Sum.inl false) =
      insert (Sum.inl true) (Finset.univ.map ⟨fun i ↦ Sum.inr (Sum.inl i), by
        intro x y h; simpa using h⟩) := by
    ext z
    rw [mem_neighborFinset, bistarPattern_adj]
    rcases z with (b₁ | x | x | x)
    · cases b₁ <;> simp
    · simpa using ⟨x, rfl⟩
    · exact Fin.elim0 x
    · simp only [not_tootsieRollGraph_adj_false_rightLeaf, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, true_and, false_iff, not_or]
      refine ⟨by simp, ?_⟩
      rintro ⟨y, hy⟩
      cases hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem]
  · simp
  · simp

/-- Right-root degree of `bistarPattern a b` is `b + 1`. -/
@[simp]
theorem bistarPattern_degree_right (a b : ℕ) :
    (bistarPattern a b).degree (Sum.inl true) = b + 1 := by
  have hnb : (bistarPattern a b).neighborFinset (Sum.inl true) =
      insert (Sum.inl false) (Finset.univ.map ⟨fun j ↦ Sum.inr (Sum.inr (Sum.inr j)), by
        intro x y h; simpa using h⟩) := by
    ext z
    rw [mem_neighborFinset, bistarPattern_adj]
    rcases z with (b₁ | x | x | x)
    · cases b₁ <;> simp
    · simp only [not_tootsieRollGraph_adj_true_leftLeaf, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, true_and, false_iff, not_or]
      refine ⟨by simp, ?_⟩
      rintro ⟨y, hy⟩
      cases hy
    · exact Fin.elim0 x
    · simpa using ⟨x, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem]
  · simp
  · simp

/-- The vertex degree of any vertex in `bistarPattern a b` is at most `max a b + 1`. -/
theorem bistarPattern_degree_le (a b : ℕ) (v : Bool ⊕ Fin a ⊕ Fin 0 ⊕ Fin b) :
    (bistarPattern a b).degree v ≤ max a b + 1 := by
  rcases v with (b₀ | x | x | x)
  · cases b₀
    · rw [bistarPattern_degree_left]; omega
    · rw [bistarPattern_degree_right]; omega
  · have hnb : (bistarPattern a b).neighborFinset (Sum.inr (Sum.inl x)) = {Sum.inl false} := by
      ext z
      rw [mem_neighborFinset, bistarPattern_adj]
      rcases z with (b₁ | y | y | y)
      · cases b₁ <;> simp
      · simp
      · exact Fin.elim0 y
      · simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    omega
  · exact Fin.elim0 x
  · have hnb : (bistarPattern a b).neighborFinset
        (Sum.inr (Sum.inr (Sum.inr x))) = {Sum.inl true} := by
      ext z
      rw [mem_neighborFinset, bistarPattern_adj]
      rcases z with (b₁ | y | y | y)
      · cases b₁ <;> simp
      · simp
      · exact Fin.elim0 y
      · simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
    omega

end Patterns

end Papers.arxiv_2402_00188
