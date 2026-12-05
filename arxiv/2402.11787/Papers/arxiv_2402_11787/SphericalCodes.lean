module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, "Spherical two-distance sets
   and graph eigenvalues", arXiv:2402.11787, https://arxiv.org/abs/2402.11787. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Matrix.GramFactorization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spherical Two-Distance Sets and Associated Graphs

Foundational definitions and basic structural results for spherical two-distance sets, spherical
`{α, β}`-codes, Gram matrices, code ranks, the quadratic-polynomial finiteness bound, maximum code
sizes, associated `α`-graphs and `β`-graphs, and induced neighborhood subgraphs, formalized under
standard Lean axioms.

## Main declarations

* `IsSphericalTwoDistanceSet`, `IsSphericalCode`: unit-vector sets in `ℝᵈ` with at most two
  distinct pairwise inner products.
* `coordMatrix`, `gramMatrix`, `codeRank`: the coordinate matrix `U`, Gram matrix `Uᵀ * U`, and
  dimension of the linear span of a finite spherical set, with `codeRank_eq_rank_gramMatrix`.
* `card_le_of_isSphericalCode`, `maxSphericalCodeSize`: the polynomial-space finiteness bound
  `S.card ≤ 1 + d + d * d` for `α < 1, β < 1` and attainment of the maximum size `N_{α,β}(d)`.
* `alphaGraph`, `betaGraph`: the associated `α`-graph `Γ_α(S)` and `β`-graph `Γ_β(S)`.
* `openNeighborhood`, `closedNeighborhood`, `neighborhoodSubgraph`, `nonNeighborSubgraph`: vertex
  neighborhoods and induced subgraphs `G_u` and `G - N_G[u]`.
* `exists_isSphericalCode_of_posSemidef`: reconstruction of a spherical code from a positive
  semidefinite matrix of bounded rank.
* `exists_pentagon_sphericalCode`, `exists_octahedron_sphericalCode`: non-degenerate spherical
  two-distance sets in `ℝ²` and `ℝ³`.
-/

@[expose] public section

namespace Papers.arxiv_2402_11787

open scoped InnerProductSpace Matrix

section SphericalCodes

/-- A finite set `S` of unit vectors in `ℝᵈ` is a spherical two-distance set if the inner products
of distinct vectors in `S` take values in some two-element set `{α, β}` with `α ≠ β`. -/
def IsSphericalTwoDistanceSet {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧
    ∃ α β : ℝ, α ≠ β ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β

/-- Definitional characterization of `IsSphericalTwoDistanceSet`. -/
theorem isSphericalTwoDistanceSet_def {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    IsSphericalTwoDistanceSet S ↔
      (∀ x ∈ S, ‖x‖ = 1) ∧
        ∃ α β : ℝ, α ≠ β ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β :=
  Iff.rfl

/-- A finite set `S` of unit vectors in `ℝᵈ` is a spherical `{α, β}`-code if `⟪x, y⟫ = α` or
`⟪x, y⟫ = β` for all distinct `x, y ∈ S`. No order or range restriction is placed on `α, β` here;
bounds such as `-1 ≤ β < α < 1` are supplied as explicit theorem hypotheses where needed. -/
def IsSphericalCode {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α β : ℝ) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β

/-- Definitional characterization of `IsSphericalCode`. -/
theorem isSphericalCode_def {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α β : ℝ) :
    IsSphericalCode S α β ↔
      (∀ x ∈ S, ‖x‖ = 1) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β :=
  Iff.rfl

/-- Every vector in a spherical `{α, β}`-code has unit norm. -/
theorem IsSphericalCode.norm_eq_one {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hS : IsSphericalCode S α β) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) : ‖x‖ = 1 :=
  hS.1 x hx

/-- Every vector in a spherical `{α, β}`-code has self inner product `1`. -/
theorem IsSphericalCode.inner_self_eq_one {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β : ℝ} (hS : IsSphericalCode S α β) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    ⟪x, x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hS.norm_eq_one hx, one_pow]

/-- Pairwise inner products of distinct elements of a spherical `{α, β}`-code equal `α` or `β`. -/
theorem IsSphericalCode.inner_eq_or {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hS : IsSphericalCode S α β) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β :=
  hS.2 x hx y hy hxy

/-- Symmetry of the `{α, β}` parameters in `IsSphericalCode`. -/
theorem IsSphericalCode.symm {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hS : IsSphericalCode S α β) : IsSphericalCode S β α :=
  ⟨hS.1, fun x hx y hy hxy ↦ (hS.2 x hx y hy hxy).symm⟩

/-- Every subset of a spherical `{α, β}`-code is again a spherical `{α, β}`-code. -/
theorem IsSphericalCode.subset {d : ℕ} {S T : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hTS : T ⊆ S) (hS : IsSphericalCode S α β) : IsSphericalCode T α β :=
  ⟨fun x hx ↦ hS.1 x (hTS hx), fun x hx y hy hxy ↦ hS.2 x (hTS hx) y (hTS hy) hxy⟩

/-- The empty finset is trivially a spherical `{α, β}`-code for any `α, β`. -/
theorem isSphericalCode_empty (d : ℕ) (α β : ℝ) :
    IsSphericalCode (∅ : Finset (EuclideanSpace ℝ (Fin d))) α β :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- A spherical `{α, β}`-code with `α ≠ β` is a spherical two-distance set. -/
theorem IsSphericalCode.isSphericalTwoDistanceSet {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hS : IsSphericalCode S α β) (hαβ : α ≠ β) :
    IsSphericalTwoDistanceSet S :=
  ⟨hS.1, α, β, hαβ, hS.2⟩

end SphericalCodes

section GramAndRank

/-- The `d × |S|` matrix whose columns are the coordinate vectors of the elements of `S`. -/
def coordMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) S ℝ :=
  Matrix.of fun i u ↦ (u : EuclideanSpace ℝ (Fin d)).ofLp i

/-- Entrywise evaluation of `coordMatrix`. -/
@[simp]
theorem coordMatrix_apply {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (i : Fin d) (u : S) :
    coordMatrix S i u = (u : EuclideanSpace ℝ (Fin d)).ofLp i :=
  rfl

/-- The Gram matrix of a finite set `S` in `ℝᵈ`, with `(u, v)`-entry `⟪u, v⟫`. -/
noncomputable def gramMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : Matrix S S ℝ :=
  Matrix.of fun u v ↦ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (u v : S) :
    gramMatrix S u v = ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ :=
  rfl

/-- Factorization of the Gram matrix as `Uᵀ * U` in terms of `coordMatrix`. -/
theorem gramMatrix_eq_transpose_mul_self {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    gramMatrix S = (coordMatrix S)ᵀ * coordMatrix S := by
  ext u v
  rw [gramMatrix_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [coordMatrix_apply, mul_comm]

/-- The Gram matrix of a finite spherical set `S` is Hermitian. -/
theorem isHermitian_gramMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (gramMatrix S).IsHermitian := by
  ext u v
  simp [real_inner_comm]

/-- The Gram matrix of a finite spherical set `S` is symmetric. -/
theorem isSymm_gramMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (gramMatrix S).IsSymm := by
  ext u v
  simp [real_inner_comm]

/-- The Gram matrix of a finite spherical set `S` is positive semidefinite. -/
theorem posSemidef_gramMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (gramMatrix S).PosSemidef := by
  rw [gramMatrix_eq_transpose_mul_self, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (coordMatrix S)

/-- The rank of a finite set `S` in `ℝᵈ`, defined as the dimension of its linear span. -/
noncomputable def codeRank {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))))

/-- The rank of a finite set `S` in `ℝᵈ` equals the rank of its Gram matrix. -/
theorem codeRank_eq_rank_gramMatrix {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    codeRank S = (gramMatrix S).rank := by
  rw [gramMatrix_eq_transpose_mul_self, Matrix.rank_transpose_mul_self,
    Matrix.rank_eq_finrank_span_cols, codeRank]
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have hrange :
      Set.range (coordMatrix S).col = e '' (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext f
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hspan :
      Submodule.span ℝ (e '' (S : Set (EuclideanSpace ℝ (Fin d)))) =
        Submodule.map e.toLinearMap (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Submodule.map_span e.toLinearMap (S : Set (EuclideanSpace ℝ (Fin d)))).symm
  rw [hrange, hspan]
  exact (e.finrank_map_eq (Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).symm

/-- The code rank of any finite subset of `ℝᵈ` is at most the ambient dimension `d`. -/
theorem codeRank_le_dim {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) : codeRank S ≤ d := by
  have hle : codeRank S ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
  rwa [finrank_euclideanSpace_fin] at hle

/-- Every nonempty spherical `{α, β}`-code has code rank at least `1`. -/
theorem codeRank_pos_of_isSphericalCode_nonempty {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {α β : ℝ}
    (hne : S.Nonempty) (hS : IsSphericalCode S α β) : 1 ≤ codeRank S := by
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≠ 0 := by
    intro h0
    have hnorm := hS.norm_eq_one hx
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hsub : Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d))) ≤
      Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr hx)
  have hfin : 1 = Module.finrank ℝ (Submodule.span ℝ ({x} : Set (EuclideanSpace ℝ (Fin d)))) :=
    (finrank_span_singleton hx0).symm
  rw [hfin]
  exact Submodule.finrank_mono hsub

end GramAndRank

section FinitenessAndMaxSize

/-- Every spherical `{α, β}`-code in `ℝᵈ` with `α < 1` and `β < 1` has cardinality at most
`1 + d + d * d`, proved by factoring the diagonal matrix `((⟪u, v⟫ - α)(⟪u, v⟫ - β))_{u,v}`
through `1 + d + d * d` coordinates. -/
theorem card_le_of_isSphericalCode {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β : ℝ} (hα : α < 1) (hβ : β < 1) (hS : IsSphericalCode S α β) :
    S.card ≤ 1 + d + d * d := by
  classical
  let ι := Unit ⊕ Fin d ⊕ (Fin d × Fin d)
  let M : Matrix S S ℝ := Matrix.of fun u v ↦
    (⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ - α) *
      (⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ - β)
  let L : Matrix S ι ℝ := Matrix.of fun u k ↦ match k with
    | Sum.inl () => α * β
    | Sum.inr (Sum.inl i) => -(α + β) * (u : EuclideanSpace ℝ (Fin d)).ofLp i
    | Sum.inr (Sum.inr p) =>
        (u : EuclideanSpace ℝ (Fin d)).ofLp p.1 * (u : EuclideanSpace ℝ (Fin d)).ofLp p.2
  let R : Matrix ι S ℝ := Matrix.of fun k v ↦ match k with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl i) => (v : EuclideanSpace ℝ (Fin d)).ofLp i
    | Sum.inr (Sum.inr p) =>
        (v : EuclideanSpace ℝ (Fin d)).ofLp p.1 * (v : EuclideanSpace ℝ (Fin d)).ofLp p.2
  have hM_diag : M = Matrix.diagonal (fun _ : S ↦ (1 - α) * (1 - β)) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [M, hS.norm_eq_one u.2]
    · have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ v := fun h ↦ huv (Subtype.ext h)
      rcases hS.inner_eq_or u.2 v.2 hne with h | h <;> simp [M, huv, h]
  have hM_fac : M = L * R := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    have hinner :
        ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ =
          ∑ i : Fin d,
            (u : EuclideanSpace ℝ (Fin d)).ofLp i *
              (v : EuclideanSpace ℝ (Fin d)).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    have hquad :
        ∑ i : Fin d, ∑ j : Fin d,
            (u : EuclideanSpace ℝ (Fin d)).ofLp i * (u : EuclideanSpace ℝ (Fin d)).ofLp j *
              ((v : EuclideanSpace ℝ (Fin d)).ofLp i *
                (v : EuclideanSpace ℝ (Fin d)).ofLp j) =
          ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ * ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ := by
      rw [hinner, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hlin :
        ∑ i : Fin d,
            (-(α + β) * (u : EuclideanSpace ℝ (Fin d)).ofLp i) *
              (v : EuclideanSpace ℝ (Fin d)).ofLp i =
          -(α + β) * ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ := by
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [M, L, R, Matrix.of_apply]
    rw [hlin, hquad]
    ring
  have hpos : (1 - α) * (1 - β) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hα.ne') (sub_ne_zero.mpr hβ.ne')
  have hrank_M : M.rank = S.card := by
    rw [hM_diag, Matrix.rank_diagonal]
    simp [hpos]
  have hrank_le : M.rank ≤ Fintype.card ι := by
    rw [hM_fac]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  have hcard_ι : Fintype.card ι = 1 + d + d * d := by
    simp only [ι, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
    omega
  omega

/-- The maximum size `N_{α,β}(d)` of a spherical `{α, β}`-code in `ℝᵈ`. -/
noncomputable def maxSphericalCodeSize (α β : ℝ) (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n ∧ IsSphericalCode S α β}

/-- The set of cardinalities of spherical `{α, β}`-codes in `ℝᵈ` is bounded above whenever
`α < 1` and `β < 1`. -/
theorem bddAbove_card_isSphericalCode {α β : ℝ} (hα : α < 1) (hβ : β < 1) (d : ℕ) :
    BddAbove {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card = n ∧ IsSphericalCode S α β} := by
  refine ⟨1 + d + d * d, ?_⟩
  rintro n ⟨S, rfl, hS⟩
  exact card_le_of_isSphericalCode hα hβ hS

/-- Any spherical `{α, β}`-code in `ℝᵈ` with `α < 1` and `β < 1` has cardinality at most
`maxSphericalCodeSize α β d`. -/
theorem card_le_maxSphericalCodeSize {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β : ℝ} (hα : α < 1) (hβ : β < 1) (hS : IsSphericalCode S α β) :
    S.card ≤ maxSphericalCodeSize α β d :=
  le_csSup (bddAbove_card_isSphericalCode hα hβ d) ⟨S, rfl, hS⟩

/-- Upper bound `maxSphericalCodeSize α β d ≤ 1 + d + d * d` when `α < 1` and `β < 1`. -/
theorem maxSphericalCodeSize_le_bound {α β : ℝ} (hα : α < 1) (hβ : β < 1) (d : ℕ) :
    maxSphericalCodeSize α β d ≤ 1 + d + d * d := by
  have hne : {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card = n ∧ IsSphericalCode S α β}.Nonempty :=
    ⟨0, ∅, rfl, isSphericalCode_empty d α β⟩
  refine csSup_le hne ?_
  rintro n ⟨S, rfl, hS⟩
  exact card_le_of_isSphericalCode hα hβ hS

/-- Whenever `α < 1` and `β < 1`, there exists a spherical `{α, β}`-code in `ℝᵈ` attaining the
maximum size `maxSphericalCodeSize α β d`. -/
theorem exists_isSphericalCode_card_eq_maxSphericalCodeSize {α β : ℝ}
    (hα : α < 1) (hβ : β < 1) (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card = maxSphericalCodeSize α β d ∧ IsSphericalCode S α β := by
  have hne : {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card = n ∧ IsSphericalCode S α β}.Nonempty :=
    ⟨0, ∅, rfl, isSphericalCode_empty d α β⟩
  exact Nat.sSup_mem hne (bddAbove_card_isSphericalCode hα hβ d)

/-- In dimension `0`, no unit vectors exist, so `maxSphericalCodeSize α β 0 = 0`. -/
@[simp]
theorem maxSphericalCodeSize_zero (α β : ℝ) : maxSphericalCodeSize α β 0 = 0 := by
  have hset :
      {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 0)),
        S.card = n ∧ IsSphericalCode S α β} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl, hS⟩
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := hS.norm_eq_one hx
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, norm_zero] at h1
      norm_num at h1
    · rintro rfl
      exact ⟨∅, rfl, isSphericalCode_empty 0 α β⟩
  rw [maxSphericalCodeSize, hset, csSup_singleton]

end FinitenessAndMaxSize

section AssociatedGraphs

/-- The associated `α`-graph `Γ_α(S)` of a spherical set `S`, where distinct vertices `u, v ∈ S`
are adjacent if and only if `⟪u, v⟫ = α`. -/
def alphaGraph {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) : SimpleGraph S where
  Adj u v := u ≠ v ∧ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = α
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The associated `β`-graph `Γ_β(S)` of a spherical set `S`, where distinct vertices `u, v ∈ S`
are adjacent if and only if `⟪u, v⟫ = β`. -/
def betaGraph {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (β : ℝ) : SimpleGraph S where
  Adj u v := u ≠ v ∧ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = β
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical `DecidableRel` instance for adjacency in `alphaGraph S α`. -/
noncomputable instance instDecidableRelAlphaGraphAdj {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    DecidableRel (alphaGraph S α).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Classical `DecidableRel` instance for adjacency in `betaGraph S β`. -/
noncomputable instance instDecidableRelBetaGraphAdj {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (β : ℝ) :
    DecidableRel (betaGraph S β).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Adjacency characterization for `alphaGraph S α`. -/
@[simp]
theorem alphaGraph_adj {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (α : ℝ) (u v : S) :
    (alphaGraph S α).Adj u v ↔ u ≠ v ∧ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = α :=
  Iff.rfl

/-- Adjacency characterization for `betaGraph S β`. -/
@[simp]
theorem betaGraph_adj {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (β : ℝ) (u v : S) :
    (betaGraph S β).Adj u v ↔ u ≠ v ∧ ⟪(u : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = β :=
  Iff.rfl

/-- For a spherical `{α, β}`-code with `α ≠ β`, `betaGraph S β` is the graph complement of
`alphaGraph S α`. -/
theorem betaGraph_eq_compl_alphaGraph {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {α β : ℝ} (hS : IsSphericalCode S α β) (hαβ : α ≠ β) :
    betaGraph S β = (alphaGraph S α)ᶜ := by
  ext u v
  simp only [betaGraph_adj, SimpleGraph.compl_adj, alphaGraph_adj, not_and]
  constructor
  · rintro ⟨huv, hinner⟩
    refine ⟨huv, fun _ ↦ ?_⟩
    rw [hinner]
    exact hαβ.symm
  · rintro ⟨huv, hnot⟩
    refine ⟨huv, ?_⟩
    have hne : (u : EuclideanSpace ℝ (Fin d)) ≠ v := fun h ↦ huv (Subtype.ext h)
    rcases hS.inner_eq_or u.2 v.2 hne with hα | hβ
    · exact (hnot huv hα).elim
    · exact hβ

/-- The open neighborhood `N_G(u)` of a vertex `u` in a simple graph `G`. -/
abbrev openNeighborhood {V : Type*} (G : SimpleGraph V) (u : V) : Set V :=
  G.neighborSet u

/-- The closed neighborhood `N_G[u] = N_G(u) ∪ {u}` of a vertex `u` in a simple graph `G`. -/
abbrev closedNeighborhood {V : Type*} (G : SimpleGraph V) (u : V) : Set V :=
  insert u (G.neighborSet u)

/-- The vertices of `G` outside the closed neighborhood `N_G[u]`. -/
abbrev nonNeighborSet {V : Type*} (G : SimpleGraph V) (u : V) : Set V :=
  {v | v ≠ u ∧ ¬ G.Adj u v}

/-- The subgraph `G_u` of `G` induced by the open neighborhood `N_G(u)`. -/
abbrev neighborhoodSubgraph {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph (openNeighborhood G u) :=
  G.induce (openNeighborhood G u)

/-- The subgraph `G - N_G[u]` of `G` induced by deleting the closed neighborhood `N_G[u]`. -/
abbrev nonNeighborSubgraph {V : Type*} (G : SimpleGraph V) (u : V) :
    SimpleGraph (nonNeighborSet G u) :=
  G.induce (nonNeighborSet G u)

/-- Membership in `openNeighborhood G u` is adjacency to `u`. -/
theorem mem_openNeighborhood {V : Type*} {G : SimpleGraph V} {u v : V} :
    v ∈ openNeighborhood G u ↔ G.Adj u v :=
  Iff.rfl

/-- Membership in `closedNeighborhood G u` is equality or adjacency to `u`. -/
theorem mem_closedNeighborhood {V : Type*} {G : SimpleGraph V} {u v : V} :
    v ∈ closedNeighborhood G u ↔ v = u ∨ G.Adj u v :=
  Iff.rfl

/-- The non-neighbor set outside `N_G[u]` is the complement of `closedNeighborhood G u`. -/
theorem nonNeighborSet_eq_compl_closedNeighborhood {V : Type*} (G : SimpleGraph V) (u : V) :
    nonNeighborSet G u = (closedNeighborhood G u)ᶜ := by
  ext v
  simp [closedNeighborhood, not_or]

/-- The cardinality of `openNeighborhood G u` equals the degree of `u`. -/
theorem card_openNeighborhood_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Fintype.card (openNeighborhood G u) = G.degree u :=
  G.card_neighborSet_eq_degree u

/-- The cardinality of `closedNeighborhood G u` equals `G.degree u + 1`. -/
theorem card_closedNeighborhood_eq_degree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Fintype.card (closedNeighborhood G u) = G.degree u + 1 := by
  dsimp only [closedNeighborhood]
  rw [← G.card_neighborSet_eq_degree u]
  have hmem : u ∉ G.neighborSet u := G.notMem_neighborSet_self
  let s : Finset V := (G.neighborSet u).toFinset
  have hcard1 : Fintype.card ↥(insert u (G.neighborSet u)) = (insert u s).card := by
    rw [← Set.toFinset_card]
    congr 1
    ext v
    simp [s]
  have hcard2 : Fintype.card ↥(G.neighborSet u) = s.card := by
    rw [← Set.toFinset_card]
  rw [hcard1, hcard2, Finset.card_insert_of_notMem (by simp [s])]

/-- Vertex partition identity `|N_G(u)| + |V \ N_G[u]| + 1 = |V|`. -/
theorem card_openNeighborhood_add_card_nonNeighborSet_add_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Fintype.card (openNeighborhood G u) + Fintype.card (nonNeighborSet G u) + 1 =
      Fintype.card V := by
  have hcompl :
      Fintype.card (nonNeighborSet G u) = Fintype.card ↥(closedNeighborhood G u)ᶜ :=
    Fintype.card_congr
      (Equiv.subtypeEquivRight fun v ↦ by simp [nonNeighborSet, closedNeighborhood, not_or])
  rw [hcompl, Fintype.card_compl_set]
  have hle : Fintype.card (closedNeighborhood G u) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  rw [card_closedNeighborhood_eq_degree_add_one] at hle
  rw [card_openNeighborhood_eq_degree, card_closedNeighborhood_eq_degree_add_one]
  omega

end AssociatedGraphs

section Reconstruction

/-- Any `V × V` positive semidefinite real matrix `B` of rank at most `d`, with diagonal entries
`1` and off-diagonal entries in `{α, β}` for `α, β < 1`, is realized as the Gram matrix of a
spherical `{α, β}`-code `S` in `ℝᵈ` of cardinality `|V|` and rank `B.rank`. -/
theorem exists_isSphericalCode_of_posSemidef {V : Type*} [Fintype V]
    {d : ℕ} {α β : ℝ} (hα : α < 1) (hβ : β < 1) (B : Matrix V V ℝ)
    (hB : B.PosSemidef) (hr : B.rank ≤ d) (hdiag : ∀ v, B v v = 1)
    (hoff : ∀ u v, u ≠ v → B u v = α ∨ B u v = β) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (e : V ≃ S),
      IsSphericalCode S α β ∧ S.card = Fintype.card V ∧ codeRank S = B.rank ∧
      ∀ u v, ⟪(e u : EuclideanSpace ℝ (Fin d)), e v⟫_ℝ = B u v := by
  classical
  obtain ⟨U, hU⟩ :=
    hB.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin d) (by simpa using hr)
  let vec : V → EuclideanSpace ℝ (Fin d) := fun v ↦ WithLp.toLp 2 (U.col v)
  have hinner : ∀ u v : V, ⟪vec u, vec v⟫_ℝ = B u v := by
    intro u v
    have hUv := congrFun (congrFun hU u) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hUv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [vec, mul_comm]
  have hinj : Function.Injective vec := by
    intro u v huv
    by_contra hne
    have h1 : ⟪vec u, vec v⟫_ℝ = 1 := by
      rw [huv, hinner, hdiag]
    rw [hinner] at h1
    rcases hoff u v hne with h | h <;> linarith
  let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image vec
  let e : V ≃ S :=
    Equiv.ofBijective (fun v ↦ ⟨vec v, Finset.mem_image_of_mem vec (Finset.mem_univ v)⟩)
      ⟨fun u v huv ↦ hinj (congrArg Subtype.val huv), by
        rintro ⟨x, hx⟩
        rw [Finset.mem_image] at hx
        obtain ⟨v, -, rfl⟩ := hx
        exact ⟨v, rfl⟩⟩
  have he_val : ∀ v, (e v : EuclideanSpace ℝ (Fin d)) = vec v := fun _ ↦ rfl
  refine ⟨S, e, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, -, rfl⟩ := hx
      have hsq : ‖vec v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner, hdiag]
      nlinarith [norm_nonneg (vec v)]
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, rfl⟩ := hy
      have huv : u ≠ v := fun h ↦ hxy (congrArg vec h)
      rw [hinner]
      exact hoff u v huv
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · rw [codeRank_eq_rank_gramMatrix]
    have hsub1 : (gramMatrix S).submatrix e e = B := by
      ext u v
      simp [he_val, hinner]
    have hsub2 : B.submatrix e.symm e.symm = gramMatrix S := by
      ext u v
      simp only [Matrix.submatrix_apply, gramMatrix_apply,
        ← hinner (e.symm u) (e.symm v), ← he_val, Equiv.apply_symm_apply]
    refine le_antisymm ?_ ?_
    · rw [← hsub2]
      exact Matrix.rank_submatrix_le B e.symm e.symm
    · rw [← hsub1]
      exact Matrix.rank_submatrix_le (gramMatrix S) e e
  · intro u v
    rw [he_val, he_val, hinner]

end Reconstruction

section Witnesses

private theorem cos_pentagon_cases (n : ℤ) (hlo : -4 ≤ n) (hhi : n ≤ 4) (hne : n ≠ 0) :
    Real.cos ((n : ℝ) * (2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) ∨
      Real.cos ((n : ℝ) * (2 * Real.pi / 5)) = Real.cos (4 * Real.pi / 5) := by
  rcases (by omega :
      n = 1 ∨ n = -1 ∨ n = 4 ∨ n = -4 ∨ n = 2 ∨ n = -2 ∨ n = 3 ∨ n = -3) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp
  · left; rw [Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg]
  · left
    have h : (4 : ℝ) * (2 * Real.pi / 5) - 2 * Real.pi = -(2 * Real.pi / 5) := by ring
    rw [← Real.cos_sub_two_pi, Int.cast_ofNat, h, Real.cos_neg]
  · left
    have h : ((-4 : ℤ) : ℝ) * (2 * Real.pi / 5) = -(4 * (2 * Real.pi / 5)) := by norm_num
    have h2 : (4 : ℝ) * (2 * Real.pi / 5) - 2 * Real.pi = -(2 * Real.pi / 5) := by ring
    rw [h, Real.cos_neg, ← Real.cos_sub_two_pi, h2, Real.cos_neg]
  · right; ring_nf
  · right
    have h : ((-2 : ℤ) : ℝ) * (2 * Real.pi / 5) = -(4 * Real.pi / 5) := by norm_num; ring
    rw [h, Real.cos_neg]
  · right
    have h : (3 : ℝ) * (2 * Real.pi / 5) - 2 * Real.pi = -(4 * Real.pi / 5) := by ring
    rw [← Real.cos_sub_two_pi, Int.cast_ofNat, h, Real.cos_neg]
  · right
    have h : ((-3 : ℤ) : ℝ) * (2 * Real.pi / 5) = -(3 * (2 * Real.pi / 5)) := by norm_num
    have h2 : (3 : ℝ) * (2 * Real.pi / 5) - 2 * Real.pi = -(4 * Real.pi / 5) := by ring
    rw [h, Real.cos_neg, ← Real.cos_sub_two_pi, h2, Real.cos_neg]

/-- The five vertices of a regular pentagon on the unit circle in `ℝ²` form a spherical
`{α, β}`-code of size `5` and rank `2` with `-1 ≤ β < 0 < α < 1`, realizing both distances. -/
theorem exists_pentagon_sphericalCode :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 2))) (α β : ℝ),
      -1 ≤ β ∧ β < 0 ∧ 0 < α ∧ α < 1 ∧
      S.card = 5 ∧ codeRank S = 2 ∧ IsSphericalCode S α β ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ⟪x, y⟫_ℝ = α) ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ⟪x, y⟫_ℝ = β) := by
  let θ : Fin 5 → ℝ := fun k ↦ (k : ℝ) * (2 * Real.pi / 5)
  let u : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 ![Real.cos (θ k), Real.sin (θ k)]
  let α : ℝ := Real.cos (2 * Real.pi / 5)
  let β : ℝ := Real.cos (4 * Real.pi / 5)
  have hpi := Real.pi_pos
  have hα_pos : 0 < α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hα_lt : α < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    nlinarith
  have hβ_neg : β < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hβ_ge : -1 ≤ β := Real.neg_one_le_cos _
  have hnorm : ∀ k : Fin 5, ‖u k‖ = 1 := by
    intro k
    have hsq : ‖u k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, ← sq]
      linarith [Real.cos_sq_add_sin_sq (θ k)]
    nlinarith [norm_nonneg (u k)]
  have hinner : ∀ k l : Fin 5,
      ⟪u k, u l⟫_ℝ = Real.cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi / 5)) := by
    intro k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    have hdiff : θ l - θ k = -((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi / 5)) := by
      simp only [θ, Int.cast_sub, Int.cast_natCast]
      ring
    calc
      Real.cos (θ l) * Real.cos (θ k) + Real.sin (θ l) * Real.sin (θ k)
          = Real.cos (θ l - θ k) := (Real.cos_sub (θ l) (θ k)).symm
      _ = Real.cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi / 5)) := by
          rw [hdiff, Real.cos_neg]
  have hcases : ∀ k l : Fin 5, k ≠ l → ⟪u k, u l⟫_ℝ = α ∨ ⟪u k, u l⟫_ℝ = β := by
    intro k l hkl
    rw [hinner k l]
    exact cos_pentagon_cases ((k.1 : ℤ) - (l.1 : ℤ)) (by omega) (by omega)
      (fun h ↦ hkl (Fin.ext (by omega)))
  have hinj : Function.Injective u := by
    intro k l huv
    by_contra hne
    have h1 : ⟪u k, u l⟫_ℝ = 1 := by
      rw [huv, real_inner_self_eq_norm_sq, hnorm l, one_pow]
    rcases hcases k l hne with h | h <;> linarith
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image u
  have hS_code : IsSphericalCode S α β := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact hnorm k
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨k, -, rfl⟩ := hx
      obtain ⟨l, -, rfl⟩ := hy
      exact hcases k l (fun h ↦ hxy (congrArg u h))
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hrank : codeRank S = 2 := by
    refine le_antisymm (codeRank_le_dim S) ?_
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u 0, u 1]
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
      have hc1 := congrFun (congrArg WithLp.ofLp hc) 1
      simp only [Fin.sum_univ_two, f, u, θ, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero,
        Nat.cast_one, zero_mul, one_mul, Real.cos_zero, Real.sin_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hc0 hc1
      have h1 : c 1 = 0 := by
        have : c 1 * Real.sin (2 * Real.pi / 5) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hsin_pos.ne'
      have h0 : c 0 = 0 := by
        rw [h1, zero_mul, add_zero, mul_one] at hc0
        exact hc0
      intro i
      fin_cases i <;> assumption
    have hsub : Submodule.span ℝ (Set.range f) ≤
        Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ 0))
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem u (Finset.mem_univ 1))
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    calc
      2 = Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := hdim.symm
      _ ≤ codeRank S := Submodule.finrank_mono hsub
  have hu01 : u 0 ≠ u 1 := hinj.ne (by decide)
  have hu02 : u 0 ≠ u 2 := hinj.ne (by decide)
  have hinner01 : ⟪u 0, u 1⟫_ℝ = α := by
    rw [hinner 0 1]
    have h : ((0 : Fin 5).1 : ℤ) - ((1 : Fin 5).1 : ℤ) = -1 := by decide
    rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg]
  have hinner02 : ⟪u 0, u 2⟫_ℝ = β := by
    rw [hinner 0 2]
    have h : ((0 : Fin 5).1 : ℤ) - ((2 : Fin 5).1 : ℤ) = -2 := by decide
    have h2 : ((-2 : ℤ) : ℝ) * (2 * Real.pi / 5) = -(4 * Real.pi / 5) := by norm_num; ring
    rw [h, h2, Real.cos_neg]
  refine ⟨S, α, β, hβ_ge, hβ_neg, hα_pos, hα_lt, hS_card, hrank, hS_code,
    ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0),
     u 1, Finset.mem_image_of_mem u (Finset.mem_univ 1), hu01, hinner01⟩,
    ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0),
     u 2, Finset.mem_image_of_mem u (Finset.mem_univ 2), hu02, hinner02⟩⟩

/-- The six signed standard basis vectors `{±e₀, ±e₁, ±e₂}` in `ℝ³` form a spherical
`{0, -1}`-code of size `6` and rank `3`, realizing both distances `0` and `-1`. -/
theorem exists_octahedron_sphericalCode :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)),
      S.card = 6 ∧ codeRank S = 3 ∧ IsSphericalCode S 0 (-1) ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ⟪x, y⟫_ℝ = 0) ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ⟪x, y⟫_ℝ = -1) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ WithLp.toLp 2 (Pi.single i 1)
  let v : Fin 3 × Bool → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ if p.2 then e p.1 else -e p.1
  have he_inner : ∀ i j : Fin 3, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [e, star_trivial]
    split_ifs with hij
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp
    · rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
      simp [Pi.single_eq_of_ne hij]
  have hv_inner : ∀ p q : Fin 3 × Bool,
      ⟪v p, v q⟫_ℝ = if p.1 = q.1 then (if p.2 = q.2 then 1 else -1) else 0 := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [v, inner_neg_left, inner_neg_right, he_inner] <;>
      by_cases hij : i = j <;> simp [hij]
  have hv_norm : ∀ p : Fin 3 × Bool, ‖v p‖ = 1 := by
    intro p
    have hsq : ‖v p‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hv_inner]
      simp
    nlinarith [norm_nonneg (v p)]
  have hinj : Function.Injective v := by
    intro p q hpq
    by_contra hne
    have h1 : ⟪v p, v q⟫_ℝ = 1 := by
      rw [hpq, real_inner_self_eq_norm_sq, hv_norm q, one_pow]
    rw [hv_inner] at h1
    by_cases h11 : p.1 = q.1
    · have h22 : p.2 ≠ q.2 := fun h ↦ hne (Prod.ext h11 h)
      simp [h11, h22] at h1
      norm_num at h1
    · simp [h11] at h1
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image v
  have hS_code : IsSphericalCode S 0 (-1) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, -, rfl⟩ := hx
      exact hv_norm p
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      obtain ⟨p, -, rfl⟩ := hx
      obtain ⟨q, -, rfl⟩ := hy
      have hpq : p ≠ q := fun h ↦ hxy (congrArg v h)
      rw [hv_inner]
      by_cases h11 : p.1 = q.1
      · have h22 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h11 h)
        simp [h11, h22]
      · simp [h11]
  have hS_card : S.card = 6 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
  have hrank : codeRank S = 3 := by
    refine le_antisymm (codeRank_le_dim S) ?_
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hci := congrFun (congrArg WithLp.ofLp hc) i
      simpa [e, Pi.single_apply] using hci
    have hsub : Submodule.span ℝ (Set.range e) ≤
        Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ (i, true)))
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    calc
      3 = Module.finrank ℝ (Submodule.span ℝ (Set.range e)) := hdim.symm
      _ ≤ codeRank S := Submodule.finrank_mono hsub
  refine ⟨S, hS_card, hrank, hS_code, ?_, ?_⟩
  · refine ⟨v (0, true), Finset.mem_image_of_mem v (Finset.mem_univ _),
      v (1, true), Finset.mem_image_of_mem v (Finset.mem_univ _),
      hinj.ne (by decide), ?_⟩
    simp [hv_inner]
  · refine ⟨v (0, true), Finset.mem_image_of_mem v (Finset.mem_univ _),
      v (0, false), Finset.mem_image_of_mem v (Finset.mem_univ _),
      hinj.ne (by decide), ?_⟩
    simp [hv_inner]

end Witnesses

end Papers.arxiv_2402_11787
