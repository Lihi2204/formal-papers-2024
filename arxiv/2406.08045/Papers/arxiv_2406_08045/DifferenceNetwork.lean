module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Bocchi, Massimo Ferri, Patrizio
   Frosini, "A novel approach to graph distinction through GENEOs and permutants",
   arXiv:2406.08045 (v1), https://arxiv.org/abs/2406.08045, DOI:
   https://doi.org/10.1038/s41598-025-90152-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2406_08045.SubgraphPermutants

/-!
# Difference Operators, Subgraph GENEO Networks, and Regular Graph Distinction

Formalization of the difference operator `F^d_Λ`, non-isomorphism scores `χ_Λ`, aggregated
Subgraph GENEO Networks `F_{1,...,p}`, Theorem 1 (`thm:iso`), classification accuracy (`eqn:acc`),
and the greedy Forward Selection algorithm (`alg:forw`) from Bocchi, Ferri, and Frosini
(`arXiv:2406.08045v1`), instantiated on `r`-regular graphs.

## Main declarations

- `PairEdgeDomain`, `pairFunc`, `binaryGraphPairSpace`: disjoint-sum edge domain representing
  `Φ × Φ` with the max-norm under the product permutation group `Equiv.Perm V × Equiv.Perm V`.
- `subgraphDiffOp`, `subgraphDiffOp_isGeneo`: difference operator `F^d_Λ` (`def:diffop`,
  `eqn:diffop`) and proof that it is a GENEO (`sections/methods.tex:157-207`).
- `nonIsoScore`, `nonIsoScoreOp`, `nonIsoScoreOp_isGeneo`: subgraph non-isomorphism score `χ_Λ`
  and its closed-form expression (`sections/methods.tex:209`).
- `nonIsoScoreVec`, `subgraphGeneoNetwork`, `subgraphGeneoNetworkOp`,
  `subgraphGeneoNetworkOp_isGeneo`: stacked score vector `χ_{1,...,p}` and aggregated GENEO
  `F_{1,...,p}` (`sections/methods.tex:213-228`).
- `graph_iso_network_eq_zero`, `graph_not_iso_of_network_ne_zero`: isomorphism invariance and
  non-isomorphism detection (`thm:iso`, `sections/methods.tex:232-242`).
- `classificationAccuracy`, `forwardSelection`: accuracy metric (`eqn:acc`) and greedy Forward
  Selection algorithm (`alg:forw`) with zero-false-positive soundness and local optimality.
- `twoTrianglesGraph`, `cycleSixGraph`: concrete `2`-regular graphs on `6` vertices distinguished
  by `Λ = K_3`.

## Source correspondence

- `def:diffop`, `eqn:diffop` (`sections/methods.tex:150-155`)
- Proposition on `F^d_Λ` (`sections/methods.tex:157-207`)
- Non-isomorphism score `χ_Λ` (`sections/methods.tex:209`)
- Proposition on `F_{1,...,p}` (`sections/methods.tex:220-228`)
- `thm:iso` (`sections/methods.tex:232-242`)
- `eqn:acc` (`sections/methods.tex:262-265`)
- `alg:forw` (`sections/methods.tex:270-280`)
-/

public section

namespace Papers.arxiv_2406_08045

open BoundedContinuousFunction SimpleGraph

universe u v w

section PairDomain

/-- Disjoint union `EdgeDomain V ⊕ EdgeDomain V`, whose bounded functions `PairEdgeDomain V →ᵇ ℝ`
represent pairs `(φ₁, φ₂) ∈ Φ × Φ` endowed with the max-norm (`sections/methods.tex:199-201`). -/
abbrev PairEdgeDomain (V : Type u) : Type u :=
  EdgeDomain V ⊕ EdgeDomain V

/-- Componentwise permutation map on `PairEdgeDomain V` induced by `(σ₁, σ₂)`. -/
@[expose]
def pairPermSmul {V : Type u} (σ : Equiv.Perm V × Equiv.Perm V) :
    PairEdgeDomain V → PairEdgeDomain V
  | Sum.inl e => Sum.inl (σ.1 • e)
  | Sum.inr e => Sum.inr (σ.2 • e)

/-- Product group action of `Equiv.Perm V × Equiv.Perm V` on `PairEdgeDomain V`. -/
scoped instance {V : Type u} :
    MulAction (Equiv.Perm V × Equiv.Perm V) (PairEdgeDomain V) where
  smul := pairPermSmul
  one_smul x := by
    cases x with
    | inl e => exact congr_arg Sum.inl (one_smul _ e)
    | inr e => exact congr_arg Sum.inr (one_smul _ e)
  mul_smul σ₁ σ₂ x := by
    cases x with
    | inl e => exact congr_arg Sum.inl (mul_smul σ₁.1 σ₂.1 e)
    | inr e => exact congr_arg Sum.inr (mul_smul σ₁.2 σ₂.2 e)

@[simp]
theorem pairPermSmul_inl {V : Type u} (σ : Equiv.Perm V × Equiv.Perm V) (e : EdgeDomain V) :
    (σ • (Sum.inl e : PairEdgeDomain V)) = Sum.inl (σ.1 • e) := rfl

@[simp]
theorem pairPermSmul_inr {V : Type u} (σ : Equiv.Perm V × Equiv.Perm V) (e : EdgeDomain V) :
    (σ • (Sum.inr e : PairEdgeDomain V)) = Sum.inr (σ.2 • e) := rfl

/-- Bundle a pair `(φ₁, φ₂)` of edge functions into a function on `PairEdgeDomain V`. -/
@[expose]
noncomputable def pairFunc {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    PairEdgeDomain V →ᵇ ℝ :=
  mkOfDiscrete (Sum.elim φ₁ φ₂) (2 * max ‖φ₁‖ ‖φ₂‖) fun x₁ x₂ ↦ by
    have hbound : ∀ x : PairEdgeDomain V, ‖Sum.elim φ₁ φ₂ x‖ ≤ max ‖φ₁‖ ‖φ₂‖ := fun x ↦ by
      cases x with
      | inl e => exact (norm_coe_le_norm φ₁ e).trans (le_max_left _ _)
      | inr e => exact (norm_coe_le_norm φ₂ e).trans (le_max_right _ _)
    calc
      dist (Sum.elim φ₁ φ₂ x₁) (Sum.elim φ₁ φ₂ x₂) ≤
          ‖Sum.elim φ₁ φ₂ x₁‖ + ‖Sum.elim φ₁ φ₂ x₂‖ := dist_le_norm_add_norm _ _
      _ ≤ max ‖φ₁‖ ‖φ₂‖ + max ‖φ₁‖ ‖φ₂‖ := add_le_add (hbound x₁) (hbound x₂)
      _ = 2 * max ‖φ₁‖ ‖φ₂‖ := (two_mul _).symm

/-- First component `φ₁` of `Φ : PairEdgeDomain V →ᵇ ℝ`. -/
@[expose]
noncomputable def pairLeft {V : Type u} (Φ : PairEdgeDomain V →ᵇ ℝ) : EdgeDomain V →ᵇ ℝ :=
  compDiscrete Φ Sum.inl

/-- Second component `φ₂` of `Φ : PairEdgeDomain V →ᵇ ℝ`. -/
@[expose]
noncomputable def pairRight {V : Type u} (Φ : PairEdgeDomain V →ᵇ ℝ) : EdgeDomain V →ᵇ ℝ :=
  compDiscrete Φ Sum.inr

@[simp]
theorem pairFunc_inl {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) (e : EdgeDomain V) :
    pairFunc φ₁ φ₂ (Sum.inl e) = φ₁ e := rfl

@[simp]
theorem pairFunc_inr {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) (e : EdgeDomain V) :
    pairFunc φ₁ φ₂ (Sum.inr e) = φ₂ e := rfl

@[simp]
theorem pairLeft_pairFunc {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    pairLeft (pairFunc φ₁ φ₂) = φ₁ := by
  ext e
  rfl

@[simp]
theorem pairRight_pairFunc {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    pairRight (pairFunc φ₁ φ₂) = φ₂ := by
  ext e
  rfl

@[simp]
theorem pairFunc_pairLeft_pairRight {V : Type u} (Φ : PairEdgeDomain V →ᵇ ℝ) :
    pairFunc (pairLeft Φ) (pairRight Φ) = Φ := by
  ext x
  cases x <;> rfl

theorem pullbackAction_pairFunc {V : Type u} (σ : Equiv.Perm V × Equiv.Perm V)
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    pullbackAction σ (pairFunc φ₁ φ₂) =
      pairFunc (pullbackAction σ.1 φ₁) (pullbackAction σ.2 φ₂) := by
  ext x
  cases x <;> rfl

theorem norm_pairFunc {V : Type u} (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    ‖pairFunc φ₁ φ₂‖ = max ‖φ₁‖ ‖φ₂‖ := by
  apply le_antisymm
  · rw [norm_le (le_max_of_le_left (norm_nonneg φ₁))]
    intro x
    cases x with
    | inl e => exact (norm_coe_le_norm φ₁ e).trans (le_max_left _ _)
    | inr e => exact (norm_coe_le_norm φ₂ e).trans (le_max_right _ _)
  · apply max_le
    · rw [norm_le (norm_nonneg _)]
      intro e
      exact norm_coe_le_norm (pairFunc φ₁ φ₂) (Sum.inl e)
    · rw [norm_le (norm_nonneg _)]
      intro e
      exact norm_coe_le_norm (pairFunc φ₁ φ₂) (Sum.inr e)

theorem pairFunc_sub_pairFunc {V : Type u} (φ₁ φ₂ φ₃ φ₄ : EdgeDomain V →ᵇ ℝ) :
    pairFunc φ₁ φ₂ - pairFunc φ₃ φ₄ = pairFunc (φ₁ - φ₃) (φ₂ - φ₄) := by
  ext x
  cases x <;> rfl

theorem norm_pairFunc_sub {V : Type u} (φ₁ φ₂ φ₃ φ₄ : EdgeDomain V →ᵇ ℝ) :
    ‖pairFunc φ₁ φ₂ - pairFunc φ₃ φ₄‖ = max ‖φ₁ - φ₃‖ ‖φ₂ - φ₄‖ := by
  rw [pairFunc_sub_pairFunc, norm_pairFunc]

/-- The product domain `Φ × Φ` of pairs of binary graph edge functions on `V`. -/
@[expose]
def binaryGraphPairSpace (V : Type u) : Set (PairEdgeDomain V →ᵇ ℝ) :=
  {Φ | pairLeft Φ ∈ binaryGraphSpace V ∧ pairRight Φ ∈ binaryGraphSpace V}

theorem pairFunc_mem_binaryGraphPairSpace {V : Type u} {φ₁ φ₂ : EdgeDomain V →ᵇ ℝ}
    (hφ₁ : φ₁ ∈ binaryGraphSpace V) (hφ₂ : φ₂ ∈ binaryGraphSpace V) :
    pairFunc φ₁ φ₂ ∈ binaryGraphPairSpace V := by
  simp [binaryGraphPairSpace, hφ₁, hφ₂]

end PairDomain

section DifferenceOperator

variable {W : Type u} {V : Type v}

/-- The difference operator `F^d_Λ(φ₁, φ₂) = (1 / 2) |F_Λ(φ₁) - F_Λ(φ₂)|` (`def:diffop`,
`eqn:diffop`, `sections/methods.tex:150-155`). -/
@[expose]
noncomputable def subgraphDiffOp [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (Φ : PairEdgeDomain V →ᵇ ℝ) : EdgeDomain W →ᵇ ℝ :=
  mkOfDiscrete
    (fun e ↦ (1 / 2 : ℝ) *
      |subgraphGeneo Λ V (pairLeft Φ) e - subgraphGeneo Λ V (pairRight Φ) e|)
    (2 * (‖subgraphGeneo Λ V (pairLeft Φ)‖ + ‖subgraphGeneo Λ V (pairRight Φ)‖))
    fun e₁ e₂ ↦ by
      have hbound : ∀ e : EdgeDomain W,
          ‖(1 / 2 : ℝ) *
            |subgraphGeneo Λ V (pairLeft Φ) e - subgraphGeneo Λ V (pairRight Φ) e|‖ ≤
            ‖subgraphGeneo Λ V (pairLeft Φ)‖ + ‖subgraphGeneo Λ V (pairRight Φ)‖ := by
        intro e
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_abs]
        have htri : |subgraphGeneo Λ V (pairLeft Φ) e - subgraphGeneo Λ V (pairRight Φ) e| ≤
            ‖subgraphGeneo Λ V (pairLeft Φ)‖ + ‖subgraphGeneo Λ V (pairRight Φ)‖ :=
          (abs_sub _ _).trans (add_le_add
            (norm_coe_le_norm (subgraphGeneo Λ V (pairLeft Φ)) e)
            (norm_coe_le_norm (subgraphGeneo Λ V (pairRight Φ)) e))
        linarith [norm_nonneg (subgraphGeneo Λ V (pairLeft Φ)),
          norm_nonneg (subgraphGeneo Λ V (pairRight Φ))]
      calc
        dist _ _ ≤ _ + _ := dist_le_norm_add_norm _ _
        _ ≤ _ := add_le_add (hbound e₁) (hbound e₂)
        _ = _ := (two_mul _).symm

@[simp]
theorem subgraphDiffOp_apply [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) (e : EdgeDomain W) :
    subgraphDiffOp Λ V (pairFunc φ₁ φ₂) e =
      (1 / 2 : ℝ) * |subgraphGeneo Λ V φ₁ e - subgraphGeneo Λ V φ₂ e| := rfl

/-- Proposition (`sections/methods.tex:157-207`): `F^d_Λ` is a GENEO from `(Φ × Φ, G × G)` to
`(Ψ, {id_Y})` with respect to the trivial homomorphism `1 : G × G →* Unit`. -/
theorem subgraphDiffOp_isGeneo [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V) :
    IsGeneo (binaryGraphPairSpace V) (unitIntervalSpace W)
      (1 : Equiv.Perm V × Equiv.Perm V →* Unit) (subgraphDiffOp Λ V) where
  maps_to Φ hΦ e := by
    have hF := subgraphGeneo_isGeneo Λ V hWV
    have h1 := hF.maps_to (pairLeft Φ) hΦ.1 e
    have h2 := hF.maps_to (pairRight Φ) hΦ.2 e
    rw [← pairFunc_pairLeft_pairRight Φ, subgraphDiffOp_apply]
    refine ⟨mul_nonneg (by norm_num) (abs_nonneg _), ?_⟩
    rw [Set.mem_Icc] at h1 h2
    have habs : |subgraphGeneo Λ V (pairLeft Φ) e - subgraphGeneo Λ V (pairRight Φ) e| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    linarith
  equivariant σ Φ hΦ := by
    have hF := subgraphGeneo_isGeneo Λ V hWV
    rw [← pairFunc_pairLeft_pairRight Φ, pullbackAction_pairFunc]
    ext e
    simp only [pullbackAction_apply, subgraphDiffOp_apply]
    rw [hF.equivariant σ.1 (pairLeft Φ) hΦ.1, hF.equivariant σ.2 (pairRight Φ) hΦ.2]
    rfl
  nonexpansive Φ₁ hΦ₁ Φ₂ hΦ₂ := by
    have hF := subgraphGeneo_isGeneo Λ V hWV
    rw [← pairFunc_pairLeft_pairRight Φ₁, ← pairFunc_pairLeft_pairRight Φ₂]
    rw [norm_pairFunc_sub, norm_le (le_max_of_le_left (norm_nonneg _))]
    intro e
    simp only [sub_apply, subgraphDiffOp_apply, Real.norm_eq_abs]
    have h1 : |subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairLeft Φ₂) e| ≤
        ‖pairLeft Φ₁ - pairLeft Φ₂‖ :=
      (norm_coe_le_norm (subgraphGeneo Λ V (pairLeft Φ₁) - subgraphGeneo Λ V (pairLeft Φ₂)) e).trans
        (hF.nonexpansive (pairLeft Φ₁) hΦ₁.1 (pairLeft Φ₂) hΦ₂.1)
    have h2 : |subgraphGeneo Λ V (pairRight Φ₁) e - subgraphGeneo Λ V (pairRight Φ₂) e| ≤
        ‖pairRight Φ₁ - pairRight Φ₂‖ :=
      (norm_coe_le_norm
        (subgraphGeneo Λ V (pairRight Φ₁) - subgraphGeneo Λ V (pairRight Φ₂)) e).trans
        (hF.nonexpansive (pairRight Φ₁) hΦ₁.2 (pairRight Φ₂) hΦ₂.2)
    have hdiff : abs ((1 / 2 : ℝ) *
        |subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairRight Φ₁) e| -
        (1 / 2 : ℝ) *
        |subgraphGeneo Λ V (pairLeft Φ₂) e - subgraphGeneo Λ V (pairRight Φ₂) e|) ≤
        (1 / 2 : ℝ) *
          (|subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairLeft Φ₂) e| +
           |subgraphGeneo Λ V (pairRight Φ₁) e - subgraphGeneo Λ V (pairRight Φ₂) e|) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      calc
        abs (|subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairRight Φ₁) e| -
            |subgraphGeneo Λ V (pairLeft Φ₂) e - subgraphGeneo Λ V (pairRight Φ₂) e|) ≤
            |(subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairRight Φ₁) e) -
             (subgraphGeneo Λ V (pairLeft Φ₂) e - subgraphGeneo Λ V (pairRight Φ₂) e)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        _ = |(subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairLeft Φ₂) e) -
             (subgraphGeneo Λ V (pairRight Φ₁) e - subgraphGeneo Λ V (pairRight Φ₂) e)| := by
          ring_nf
        _ ≤ |subgraphGeneo Λ V (pairLeft Φ₁) e - subgraphGeneo Λ V (pairLeft Φ₂) e| +
            |subgraphGeneo Λ V (pairRight Φ₁) e - subgraphGeneo Λ V (pairRight Φ₂) e| :=
          abs_sub _ _
    have hmax : (1 / 2 : ℝ) * (‖pairLeft Φ₁ - pairLeft Φ₂‖ + ‖pairRight Φ₁ - pairRight Φ₂‖) ≤
        max ‖pairLeft Φ₁ - pairLeft Φ₂‖ ‖pairRight Φ₁ - pairRight Φ₂‖ := by
      have hm1 : ‖pairLeft Φ₁ - pairLeft Φ₂‖ ≤
          max ‖pairLeft Φ₁ - pairLeft Φ₂‖ ‖pairRight Φ₁ - pairRight Φ₂‖ := le_max_left _ _
      have hm2 : ‖pairRight Φ₁ - pairRight Φ₂‖ ≤
          max ‖pairLeft Φ₁ - pairLeft Φ₂‖ ‖pairRight Φ₁ - pairRight Φ₂‖ := le_max_right _ _
      linarith
    linarith

/-- The scalar-valued GENEO `χ_Λ = R ∘ F^d_Λ : (Φ × Φ, G × G) → (ℝ, {id_S})`
(`sections/methods.tex:209, 225-227`). -/
noncomputable def nonIsoScoreOp [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V] :
    (PairEdgeDomain V →ᵇ ℝ) → (Unit →ᵇ ℝ) :=
  supNormObserver ∘ subgraphDiffOp Λ V

/-- `χ_Λ` is a GENEO from `(Φ × Φ, G × G)` to `(ℝ, {id_S})` (`sections/methods.tex:226-227`). -/
theorem nonIsoScoreOp_isGeneo [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V) :
    IsGeneo (binaryGraphPairSpace V) Set.univ
      (1 : Equiv.Perm V × Equiv.Perm V →* Unit) (nonIsoScoreOp Λ V) := by
  have hcomp :=
    (subgraphDiffOp_isGeneo Λ V hWV).comp (supNormObserver_isGeneo (unitIntervalSpace W))
  simpa [nonIsoScoreOp] using hcomp

/-- The non-isomorphism score `χ_Λ(φ₁, φ₂) = ‖F^d_Λ(φ₁, φ₂)‖_∞ ∈ [0, 1]`
(`sections/methods.tex:209`). -/
noncomputable def nonIsoScore [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) : ℝ :=
  ‖subgraphDiffOp Λ V (pairFunc φ₁ φ₂)‖

theorem nonIsoScore_nonneg [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    0 ≤ nonIsoScore Λ V φ₁ φ₂ :=
  norm_nonneg _

theorem nonIsoScore_le_one [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V)
    {φ₁ φ₂ : EdgeDomain V →ᵇ ℝ} (hφ₁ : φ₁ ∈ binaryGraphSpace V) (hφ₂ : φ₂ ∈ binaryGraphSpace V) :
    nonIsoScore Λ V φ₁ φ₂ ≤ 1 := by
  rw [nonIsoScore, norm_le zero_le_one]
  intro e
  have hmem := (subgraphDiffOp_isGeneo Λ V hWV).maps_to (pairFunc φ₁ φ₂)
    (pairFunc_mem_binaryGraphPairSpace hφ₁ hφ₂) e
  rw [Set.mem_Icc] at hmem
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
  exact hmem.2

/-- Closed-form expression for `χ_Λ(φ₁, φ₂)` when `Λ` has at least one edge
(`sections/methods.tex:209`). -/
theorem nonIsoScore_eq_of_edgeSet_nonempty [Fintype W] (Λ : SimpleGraph W) (V : Type v) [Fintype V]
    {φ₁ φ₂ : EdgeDomain V →ᵇ ℝ} (hφ₁ : φ₁ ∈ binaryGraphSpace V) (hφ₂ : φ₂ ∈ binaryGraphSpace V)
    (hedge : ∃ e : EdgeDomain W, e.1 ∈ Λ.edgeSet) :
    nonIsoScore Λ V φ₁ φ₂ =
      (1 / 2 : ℝ) *
        |((subgraphPermutant Λ (ofBinaryAdj φ₁)).card : ℝ) / normConst W V -
         ((subgraphPermutant Λ (ofBinaryAdj φ₂)).card : ℝ) / normConst W V| := by
  let c : ℝ := (1 / 2 : ℝ) *
    |((subgraphPermutant Λ (ofBinaryAdj φ₁)).card : ℝ) / normConst W V -
     ((subgraphPermutant Λ (ofBinaryAdj φ₂)).card : ℝ) / normConst W V|
  have hc_nonneg : 0 ≤ c := mul_nonneg (by norm_num) (abs_nonneg _)
  apply le_antisymm
  · rw [nonIsoScore, norm_le hc_nonneg]
    intro e
    rw [subgraphDiffOp_apply, subgraphGeneo_apply Λ V hφ₁ e, subgraphGeneo_apply Λ V hφ₂ e,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))]
    by_cases he : e.1 ∈ Λ.edgeSet
    · simp [he, c]
    · simp [he, hc_nonneg]
  · rcases hedge with ⟨e₀, he₀⟩
    have heval : subgraphDiffOp Λ V (pairFunc φ₁ φ₂) e₀ = c := by
      rw [subgraphDiffOp_apply, subgraphGeneo_apply Λ V hφ₁ e₀, subgraphGeneo_apply Λ V hφ₂ e₀]
      simp [he₀, c]
    calc
      c = |subgraphDiffOp Λ V (pairFunc φ₁ φ₂) e₀| := by rw [heval, abs_of_nonneg hc_nonneg]
      _ ≤ nonIsoScore Λ V φ₁ φ₂ :=
        norm_coe_le_norm (subgraphDiffOp Λ V (pairFunc φ₁ φ₂)) e₀

/-- When `Λ` has no edges, `χ_Λ(φ₁, φ₂) = 0`. -/
theorem nonIsoScore_eq_zero_of_edgeSet_empty [Fintype W] (Λ : SimpleGraph W) (V : Type v)
    [Fintype V] {φ₁ φ₂ : EdgeDomain V →ᵇ ℝ}
    (hφ₁ : φ₁ ∈ binaryGraphSpace V) (hφ₂ : φ₂ ∈ binaryGraphSpace V)
    (hempty : ∀ e : EdgeDomain W, e.1 ∉ Λ.edgeSet) :
    nonIsoScore Λ V φ₁ φ₂ = 0 := by
  apply le_antisymm
  · rw [nonIsoScore, norm_le le_rfl]
    intro e
    rw [subgraphDiffOp_apply, subgraphGeneo_apply Λ V hφ₁ e, subgraphGeneo_apply Λ V hφ₂ e]
    simp [hempty e]
  · exact nonIsoScore_nonneg Λ V φ₁ φ₂

end DifferenceOperator

section SubgraphNetwork

variable {ι : Type*}

/-- The `p`-dimensional vector of non-isomorphism scores `χ_{1,...,p}(φ₁, φ₂)`
(`sections/methods.tex:215`). -/
noncomputable def nonIsoScoreVec (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) (i : ι) : ℝ :=
  nonIsoScore (Λ i) V φ₁ φ₂

/-- The aggregated Subgraph GENEO Network operator `F_{1,...,p}` taking `(φ₁, φ₂)` to
`max_{i ∈ s} χ_{Λ_i}(φ₁, φ₂)` (`sections/methods.tex:220-222`). -/
noncomputable def subgraphGeneoNetworkOp (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (Φ : PairEdgeDomain V →ᵇ ℝ) : Unit →ᵇ ℝ :=
  const Unit (s.sup' hs fun i ↦ nonIsoScoreOp (Λ i) V Φ ())

/-- Scalar value `F_{1,...,p}(φ₁, φ₂) = max_{i ∈ s} χ_{Λ_i}(φ₁, φ₂)` of the Subgraph GENEO
Network (`sections/methods.tex:221`). -/
noncomputable def subgraphGeneoNetwork (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) : ℝ :=
  s.sup' hs fun i ↦ nonIsoScore (Λ i) V φ₁ φ₂

/-- Proposition (`sections/methods.tex:220-228`): `F_{1,...,p}` is a GENEO from `(Φ × Φ, G × G)` to
`(ℝ, {id_S})` with respect to the trivial homomorphism `1 : G × G →* Unit`. -/
theorem subgraphGeneoNetworkOp_isGeneo (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (hWV : ∀ i ∈ s, Fintype.card (W i) ≤ Fintype.card V) :
    IsGeneo (binaryGraphPairSpace V) Set.univ
      (1 : Equiv.Perm V × Equiv.Perm V →* Unit) (subgraphGeneoNetworkOp s hs W Λ V) :=
  IsGeneo.finsetSup s hs (binaryGraphPairSpace V) 1
    (fun i ↦ nonIsoScoreOp (Λ i) V)
    fun i hi ↦ nonIsoScoreOp_isGeneo (Λ i) V (hWV i hi)

theorem subgraphGeneoNetwork_nonneg (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    0 ≤ subgraphGeneoNetwork s hs W Λ V φ₁ φ₂ := by
  rcases hs with ⟨i₀, hi₀⟩
  exact (nonIsoScore_nonneg (Λ i₀) V φ₁ φ₂).trans
    (Finset.le_sup' (fun i ↦ nonIsoScore (Λ i) V φ₁ φ₂) hi₀)

theorem subgraphGeneoNetwork_eq_zero_iff (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    (φ₁ φ₂ : EdgeDomain V →ᵇ ℝ) :
    subgraphGeneoNetwork s hs W Λ V φ₁ φ₂ = 0 ↔
      ∀ i ∈ s, nonIsoScore (Λ i) V φ₁ φ₂ = 0 := by
  constructor
  · intro h0 i hi
    apply le_antisymm _ (nonIsoScore_nonneg (Λ i) V φ₁ φ₂)
    calc
      nonIsoScore (Λ i) V φ₁ φ₂ ≤ subgraphGeneoNetwork s hs W Λ V φ₁ φ₂ :=
        Finset.le_sup' (fun j ↦ nonIsoScore (Λ j) V φ₁ φ₂) hi
      _ = 0 := h0
  · intro hall
    apply le_antisymm _ (subgraphGeneoNetwork_nonneg s hs W Λ V φ₁ φ₂)
    rw [subgraphGeneoNetwork, Finset.sup'_le_iff]
    intro i hi
    exact (hall i hi).le

/-- Theorem 1, Part 1 (`thm:iso`, `sections/methods.tex:232-238`): if `Γ₁` and `Γ₂` are
isomorphic, then every component `χ_{Λ_i}(φ₁, φ₂)` vanishes. -/
theorem graph_iso_nonIsoScoreVec_eq_zero
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) {V : Type v} [Fintype V]
    {Γ₁ Γ₂ : SimpleGraph V} (hiso : Nonempty (Γ₁ ≃g Γ₂)) (i : ι) :
    nonIsoScoreVec W Λ V (graphAdjacency Γ₁) (graphAdjacency Γ₂) i = 0 := by
  rcases hiso with ⟨e⟩
  have hcomap : Γ₂ = Γ₁.comap e.symm.toEquiv := by
    ext a b
    simp only [comap_adj]
    exact e.symm.map_rel_iff.symm
  have hcard : (subgraphPermutant (Λ i) (ofBinaryAdj (graphAdjacency Γ₁))).card =
      (subgraphPermutant (Λ i) (ofBinaryAdj (graphAdjacency Γ₂))).card := by
    rw [ofBinaryAdj_graphAdjacency, ofBinaryAdj_graphAdjacency, hcomap,
      subgraphPermutant_comap_card]
  rw [nonIsoScoreVec, nonIsoScore]
  apply le_antisymm _ (norm_nonneg _)
  rw [norm_le le_rfl]
  intro ed
  rw [subgraphDiffOp_apply,
    subgraphGeneo_apply (Λ i) V (graphAdjacency_mem_binaryGraphSpace Γ₁) ed,
    subgraphGeneo_apply (Λ i) V (graphAdjacency_mem_binaryGraphSpace Γ₂) ed, hcard]
  simp

/-- Theorem 1, Part 1 (`thm:iso`, `sections/methods.tex:236`): if `Γ₁` and `Γ₂` are isomorphic,
then `F_{1,...,p}(φ₁, φ₂) = 0`. -/
theorem graph_iso_network_eq_zero (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) {V : Type v} [Fintype V]
    {Γ₁ Γ₂ : SimpleGraph V} (hiso : Nonempty (Γ₁ ≃g Γ₂)) :
    subgraphGeneoNetwork s hs W Λ V (graphAdjacency Γ₁) (graphAdjacency Γ₂) = 0 :=
  (subgraphGeneoNetwork_eq_zero_iff s hs W Λ V _ _).mpr fun i _ ↦
    graph_iso_nonIsoScoreVec_eq_zero W Λ hiso i

/-- Theorem 1, Part 2 (`thm:iso`, `sections/methods.tex:237`): if `χ_{1,...,p}(φ₁, φ₂) ≠ 0`,
then `Γ₁` and `Γ₂` are not isomorphic. -/
theorem graph_not_iso_of_nonIsoScoreVec_ne_zero
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) {V : Type v} [Fintype V]
    {Γ₁ Γ₂ : SimpleGraph V}
    (hne : ∃ i : ι, nonIsoScoreVec W Λ V (graphAdjacency Γ₁) (graphAdjacency Γ₂) i ≠ 0) :
    IsEmpty (Γ₁ ≃g Γ₂) := by
  refine ⟨fun e ↦ ?_⟩
  rcases hne with ⟨i, hi⟩
  exact hi (graph_iso_nonIsoScoreVec_eq_zero W Λ ⟨e⟩ i)

/-- Theorem 1, Part 2 (`thm:iso`, `sections/methods.tex:237`): if `F_{1,...,p}(φ₁, φ₂) ≠ 0`,
then `Γ₁` and `Γ₂` are not isomorphic. -/
theorem graph_not_iso_of_network_ne_zero (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) {V : Type v} [Fintype V]
    {Γ₁ Γ₂ : SimpleGraph V}
    (hne : subgraphGeneoNetwork s hs W Λ V (graphAdjacency Γ₁) (graphAdjacency Γ₂) ≠ 0) :
    IsEmpty (Γ₁ ≃g Γ₂) :=
  ⟨fun e ↦ hne (graph_iso_network_eq_zero s hs W Λ ⟨e⟩)⟩

end SubgraphNetwork

section ClassificationAndForwardSelection

variable {ι : Type*}

/-- Binary isomorphism ground truth `d_G(φ₁, φ₂) ∈ {0, 1}`, equal to `0` iff `Γ₁ ≃g Γ₂`
(`sections/methods.tex:54-59, 264`). -/
noncomputable def isIsoGroundTruth {V : Type v} (Γ₁ Γ₂ : SimpleGraph V) : ℝ :=
  @ite _ (Nonempty (Γ₁ ≃g Γ₂)) (Classical.propDecidable _) 0 1

/-- Real sign function `sgn : ℝ → ℝ` taking values in `{-1, 0, 1}` (`eqn:acc`,
`sections/methods.tex:264`). -/
noncomputable def scoreSign (x : ℝ) : ℝ :=
  @ite _ (x = 0) (Classical.propDecidable _) 0
    (@ite _ (0 < x) (Classical.propDecidable _) 1 (-1))

@[simp]
theorem scoreSign_zero : scoreSign 0 = 0 := by
  simp [scoreSign]

theorem scoreSign_of_pos {x : ℝ} (hx : 0 < x) : scoreSign x = 1 := by
  simp [scoreSign, hx.ne', hx]

/-- Classification accuracy `A(F_s)` of the Subgraph GENEO Network over a dataset of `m` graph
pairs (`eqn:acc`, `sections/methods.tex:262-265`). -/
noncomputable def classificationAccuracy (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) : ℝ := by
  classical
  exact ((Finset.univ.filter fun l : Fin m ↦
    scoreSign (subgraphGeneoNetwork s hs W Λ V
      (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2)) =
      isIsoGroundTruth (dataset l).1 (dataset l).2).card : ℝ) / (m : ℝ)

theorem classificationAccuracy_nonneg (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    0 ≤ classificationAccuracy s hs W Λ V dataset := by
  classical
  rw [classificationAccuracy]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem classificationAccuracy_le_one (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    classificationAccuracy s hs W Λ V dataset ≤ 1 := by
  classical
  rw [classificationAccuracy]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_one hm_pos]
    have hcard : (Finset.univ.filter fun l : Fin m ↦
        scoreSign (subgraphGeneoNetwork s hs W Λ V
          (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2)) =
          isIsoGroundTruth (dataset l).1 (dataset l).2).card ≤ m := by
      calc
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := Finset.card_fin m
    exact Nat.cast_le.mpr hcard

/-- Every isomorphic pair in the dataset is classified with zero false positives
(`thm:iso`, `eqn:acc`). -/
theorem classificationAccuracy_zero_false_positives (s : Finset ι) (hs : s.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {Γ₁ Γ₂ : SimpleGraph V} (hiso : Nonempty (Γ₁ ≃g Γ₂)) :
    scoreSign (subgraphGeneoNetwork s hs W Λ V (graphAdjacency Γ₁) (graphAdjacency Γ₂)) =
      isIsoGroundTruth Γ₁ Γ₂ := by
  rw [graph_iso_network_eq_zero s hs W Λ hiso, scoreSign_zero, isIsoGroundTruth]
  simp [hiso]

/-- Enlarging the pattern set `s ⊆ s'` monotonically increases classification accuracy because
isomorphic pairs always score `0` while non-isomorphic pairs can only become strictly positive. -/
theorem classificationAccuracy_mono {s s' : Finset ι} (hs : s.Nonempty) (hsub : s ⊆ s')
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    classificationAccuracy s hs W Λ V dataset ≤
      classificationAccuracy s' (hs.mono hsub) W Λ V dataset := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp [classificationAccuracy]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [classificationAccuracy, classificationAccuracy, div_le_div_iff_of_pos_right hm_pos,
      Nat.cast_le]
    refine Finset.card_le_card ?_
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    refine ⟨hl.1, ?_⟩
    by_cases hiso : Nonempty ((dataset l).1 ≃g (dataset l).2)
    · exact classificationAccuracy_zero_false_positives s' (hs.mono hsub) W Λ V hiso
    · have hgt : isIsoGroundTruth (dataset l).1 (dataset l).2 = 1 := by
        simp [isIsoGroundTruth, hiso]
      have hsc : scoreSign (subgraphGeneoNetwork s hs W Λ V
          (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2)) = 1 :=
        hl.2.trans hgt
      have hpos_s : 0 < subgraphGeneoNetwork s hs W Λ V
          (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2) := by
        by_contra hle
        push Not at hle
        have h0 : subgraphGeneoNetwork s hs W Λ V
            (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2) = 0 :=
          le_antisymm hle (subgraphGeneoNetwork_nonneg s hs W Λ V _ _)
        rw [h0, scoreSign_zero] at hsc
        norm_num at hsc
      have hle_net : subgraphGeneoNetwork s hs W Λ V
          (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2) ≤
          subgraphGeneoNetwork s' (hs.mono hsub) W Λ V
            (graphAdjacency (dataset l).1) (graphAdjacency (dataset l).2) :=
        Finset.sup'_le _ _ fun i hi ↦
          Finset.le_sup' (fun j ↦ nonIsoScore (Λ j) V _ _) (hsub hi)
      rw [scoreSign_of_pos (lt_of_lt_of_le hpos_s hle_net), hgt]

/-- Single-pattern maximizer `i₁ = argmax_{t ∈ candidates} A(F_{t})` initializing Forward
Selection (`alg:forw`, `sections/methods.tex:275`). -/
noncomputable def bestSingleCandidate (candidates : Finset ι) (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) : ι := by
  classical
  exact Classical.choose (Finset.exists_max_image candidates
    (fun t ↦ classificationAccuracy {t} ⟨t, Finset.mem_singleton_self t⟩ W Λ V dataset) hcand)

theorem bestSingleCandidate_mem (candidates : Finset ι) (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    bestSingleCandidate candidates hcand W Λ V dataset ∈ candidates := by
  classical
  exact (Classical.choose_spec (Finset.exists_max_image candidates
    (fun t ↦ classificationAccuracy {t} ⟨t, Finset.mem_singleton_self t⟩ W Λ V dataset) hcand)).1

/-- Greedy Forward Selection recursion (`alg:forw`, `sections/methods.tex:270-280`), repeatedly
adjoining a candidate `t ∈ candidates \ s` maximizing `A(F_{s ∪ {t}})` while accuracy strictly
improves. -/
noncomputable def forwardSelectionAux [DecidableEq ι] (candidates : Finset ι)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    ℕ → Finset ι → Finset ι
  | 0, s => s
  | fuel + 1, s => by
      classical
      by_cases hs : s.Nonempty
      · let rem := candidates \ s
        by_cases hrem : rem.Nonempty
        · let tStar := Classical.choose (Finset.exists_max_image rem
            (fun t ↦ classificationAccuracy (insert t s) ⟨t, Finset.mem_insert_self t s⟩
              W Λ V dataset) hrem)
          by_cases himp : classificationAccuracy s hs W Λ V dataset <
              classificationAccuracy (insert tStar s) ⟨tStar, Finset.mem_insert_self tStar s⟩
                W Λ V dataset
          · exact forwardSelectionAux candidates W Λ V dataset fuel (insert tStar s)
          · exact s
        · exact s
      · exact s

/-- Output subset `S ⊆ candidates` returned by Forward Selection (`alg:forw`). -/
noncomputable def forwardSelection [DecidableEq ι] (candidates : Finset ι)
    (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) : Finset ι :=
  let i₁ := bestSingleCandidate candidates hcand W Λ V dataset
  forwardSelectionAux candidates W Λ V dataset candidates.card {i₁}

theorem forwardSelectionAux_subset [DecidableEq ι] (candidates : Finset ι)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    ∀ fuel : ℕ, ∀ {s : Finset ι}, s ⊆ candidates →
      forwardSelectionAux candidates W Λ V dataset fuel s ⊆ candidates
  | 0, _, hsub => hsub
  | fuel + 1, s, hsub => by
      classical
      simp only [forwardSelectionAux]
      split_ifs with hs hrem himp
      · apply forwardSelectionAux_subset
        have ht_mem : Classical.choose (Finset.exists_max_image (candidates \ s)
            (fun t ↦ classificationAccuracy (insert t s) ⟨t, Finset.mem_insert_self t s⟩
              W Λ V dataset) hrem) ∈ candidates \ s :=
          (Classical.choose_spec (Finset.exists_max_image (candidates \ s)
            (fun t ↦ classificationAccuracy (insert t s) ⟨t, Finset.mem_insert_self t s⟩
              W Λ V dataset) hrem)).1
        exact Finset.insert_subset (Finset.mem_sdiff.mp ht_mem).1 hsub
      · exact hsub
      · exact hsub
      · exact hsub

theorem forwardSelectionAux_superset [DecidableEq ι] (candidates : Finset ι)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    ∀ fuel : ℕ, ∀ s : Finset ι,
      s ⊆ forwardSelectionAux candidates W Λ V dataset fuel s
  | 0, _ => Finset.Subset.refl _
  | fuel + 1, s => by
      classical
      simp only [forwardSelectionAux]
      split_ifs with hs hrem himp
      · exact (Finset.subset_insert _ _).trans
          (forwardSelectionAux_superset candidates W Λ V dataset fuel _)
      · exact Finset.Subset.refl _
      · exact Finset.Subset.refl _
      · exact Finset.Subset.refl _

theorem forwardSelection_subset [DecidableEq ι] (candidates : Finset ι)
    (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    forwardSelection candidates hcand W Λ V dataset ⊆ candidates :=
  forwardSelectionAux_subset candidates W Λ V dataset candidates.card
    (Finset.singleton_subset_iff.mpr (bestSingleCandidate_mem candidates hcand W Λ V dataset))

theorem forwardSelection_nonempty [DecidableEq ι] (candidates : Finset ι)
    (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    (forwardSelection candidates hcand W Λ V dataset).Nonempty := by
  let i₁ := bestSingleCandidate candidates hcand W Λ V dataset
  exact ⟨i₁, forwardSelectionAux_superset candidates W Λ V dataset candidates.card {i₁}
    (Finset.mem_singleton_self i₁)⟩

theorem forwardSelection_locally_optimal [DecidableEq ι] (candidates : Finset ι)
    (hcand : candidates.Nonempty)
    (W : ι → Type u) [∀ i, Fintype (W i)]
    (Λ : ∀ i, SimpleGraph (W i)) (V : Type v) [Fintype V]
    {m : ℕ} (dataset : Fin m → SimpleGraph V × SimpleGraph V) :
    let S := forwardSelection candidates hcand W Λ V dataset
    ∀ t ∈ candidates \ S,
      classificationAccuracy (insert t S) ⟨t, Finset.mem_insert_self t S⟩ W Λ V dataset ≤
        classificationAccuracy S (forwardSelection_nonempty candidates hcand W Λ V dataset)
          W Λ V dataset := by
  classical
  have haux : ∀ fuel : ℕ, ∀ {s : Finset ι} (hs : s.Nonempty),
      s ⊆ candidates → (candidates \ s).card ≤ fuel →
      let S := forwardSelectionAux candidates W Λ V dataset fuel s
      ∀ hS : S.Nonempty, ∀ t ∈ candidates \ S,
        classificationAccuracy (insert t S) ⟨t, Finset.mem_insert_self t S⟩ W Λ V dataset ≤
          classificationAccuracy S hS W Λ V dataset := by
    intro fuel
    induction fuel with
    | zero =>
        intro s _ _ hcard S _ t ht
        dsimp only [S, forwardSelectionAux] at ht
        have hempty : candidates \ s = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        rw [hempty] at ht
        simp at ht
    | succ fuel ih =>
        intro s hs hsub hcard S hS t ht
        dsimp only [S] at hS ht ⊢
        simp only [forwardSelectionAux, hs, ↓reduceDIte] at hS ht ⊢
        split_ifs at hS ht ⊢ with hrem himp
        · let tStar := Classical.choose (Finset.exists_max_image (candidates \ s)
            (fun u ↦ classificationAccuracy (insert u s) ⟨u, Finset.mem_insert_self u s⟩
              W Λ V dataset) hrem)
          have htStar_mem : tStar ∈ candidates \ s :=
            (Classical.choose_spec (Finset.exists_max_image (candidates \ s)
              (fun u ↦ classificationAccuracy (insert u s) ⟨u, Finset.mem_insert_self u s⟩
                W Λ V dataset) hrem)).1
          have hsub' : insert tStar s ⊆ candidates :=
            Finset.insert_subset (Finset.mem_sdiff.mp htStar_mem).1 hsub
          have hcard' : (candidates \ insert tStar s).card ≤ fuel := by
            have hlt : (candidates \ insert tStar s).card < (candidates \ s).card := by
              refine Finset.card_lt_card ⟨?_, ?_⟩
              · intro x hx
                rw [Finset.mem_sdiff] at hx ⊢
                exact ⟨hx.1, fun hxs ↦ hx.2 (Finset.mem_insert_of_mem hxs)⟩
              · intro hsub_rev
                have hmem := hsub_rev htStar_mem
                rw [Finset.mem_sdiff] at hmem
                exact hmem.2 (Finset.mem_insert_self tStar s)
            omega
          exact ih ⟨tStar, Finset.mem_insert_self tStar s⟩ hsub' hcard' hS t ht
        · have hmax := (Classical.choose_spec (Finset.exists_max_image (candidates \ s)
            (fun u ↦ classificationAccuracy (insert u s) ⟨u, Finset.mem_insert_self u s⟩
              W Λ V dataset) hrem)).2 t ht
          have hnot : ¬(classificationAccuracy s hs W Λ V dataset <
              classificationAccuracy (insert _ s) _ W Λ V dataset) := himp
          linarith
        · simp [Finset.not_nonempty_iff_eq_empty.mp hrem] at ht
  intro S t ht
  let i₁ := bestSingleCandidate candidates hcand W Λ V dataset
  have hsub0 : ({i₁} : Finset ι) ⊆ candidates :=
    Finset.singleton_subset_iff.mpr (bestSingleCandidate_mem candidates hcand W Λ V dataset)
  have hcard0 : (candidates \ {i₁}).card ≤ candidates.card :=
    Finset.card_le_card Finset.sdiff_subset
  exact haux candidates.card ⟨i₁, Finset.mem_singleton_self i₁⟩ hsub0 hcard0
    (forwardSelection_nonempty candidates hcand W Λ V dataset) t ht

end ClassificationAndForwardSelection

section RegularGraphWitness

/-- Disjoint union `2K_3` of two triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6`, which is
`2`-regular (`sections/methods.tex:256`). -/
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel twoTrianglesGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val))))

/-- The `6`-cycle `C_6` on `Fin 6`, which is also `2`-regular (`sections/methods.tex:256`). -/
def cycleSixGraph : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val)
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel cycleSixGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable
    (a ≠ b ∧ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val)))

theorem twoTrianglesGraph_regular : twoTrianglesGraph.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

theorem cycleSixGraph_regular : cycleSixGraph.IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- The triangle pattern `Λ = K_3` strictly distinguishes the two `2`-regular graphs `2K_3` and
`C_6` on `6` vertices, certifying non-isomorphism via `thm:iso`. -/
theorem twoTriangles_vs_cycleSix_distinguished :
    nonIsoScore (⊤ : SimpleGraph (Fin 3)) (Fin 6)
        (graphAdjacency twoTrianglesGraph) (graphAdjacency cycleSixGraph) ≠ 0 ∧
      IsEmpty (twoTrianglesGraph ≃g cycleSixGraph) := by
  have hempty : (subgraphPermutant (⊤ : SimpleGraph (Fin 3)) cycleSixGraph).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro h hh
    rcases mem_subgraphPermutant_iff.mp hh with ⟨ι, _⟩
    have h01 : cycleSixGraph.Adj (ι 0) (ι 1) := ι.map_rel_iff.mpr (by decide)
    have h12 : cycleSixGraph.Adj (ι 1) (ι 2) := ι.map_rel_iff.mpr (by decide)
    have h02 : cycleSixGraph.Adj (ι 0) (ι 2) := ι.map_rel_iff.mpr (by decide)
    revert h01 h12 h02
    generalize ι 0 = a, ι 1 = b, ι 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hnonempty : (subgraphPermutant (⊤ : SimpleGraph (Fin 3)) twoTrianglesGraph).Nonempty := by
    let ι : (⊤ : SimpleGraph (Fin 3)) ↪g twoTrianglesGraph :=
      { toEmbedding := Fin.castAddEmb 3
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;> decide }
    refine ⟨embToEdgeMap ι, mem_subgraphPermutant_iff.mpr ⟨ι, rfl⟩⟩
  have hpos_card : 0 < (subgraphPermutant (⊤ : SimpleGraph (Fin 3)) twoTrianglesGraph).card :=
    Finset.card_pos.mpr hnonempty
  have hscore : nonIsoScore (⊤ : SimpleGraph (Fin 3)) (Fin 6)
      (graphAdjacency twoTrianglesGraph) (graphAdjacency cycleSixGraph) ≠ 0 := by
    rw [nonIsoScore_eq_of_edgeSet_nonempty (⊤ : SimpleGraph (Fin 3)) (Fin 6)
      (graphAdjacency_mem_binaryGraphSpace twoTrianglesGraph)
      (graphAdjacency_mem_binaryGraphSpace cycleSixGraph)
      ⟨mkEdge 0 1 (by decide), by simp⟩]
    rw [ofBinaryAdj_graphAdjacency, ofBinaryAdj_graphAdjacency, hempty]
    have hC : 0 < normConst (Fin 3) (Fin 6) := normConst_pos (by decide)
    have hnum : (0 : ℝ) < (subgraphPermutant (⊤ : SimpleGraph (Fin 3)) twoTrianglesGraph).card :=
      Nat.cast_pos.mpr hpos_card
    have hdiv : 0 < ((subgraphPermutant (⊤ : SimpleGraph (Fin 3)) twoTrianglesGraph).card : ℝ) /
        normConst (Fin 3) (Fin 6) := div_pos hnum hC
    simp [abs_of_pos hdiv, hdiv.ne']
  refine ⟨hscore, ?_⟩
  exact graph_not_iso_of_network_ne_zero {()} ⟨(), Finset.mem_singleton_self ()⟩
    (fun _ ↦ Fin 3) (fun _ ↦ (⊤ : SimpleGraph (Fin 3))) hscore

end RegularGraphWitness

end Papers.arxiv_2406_08045
