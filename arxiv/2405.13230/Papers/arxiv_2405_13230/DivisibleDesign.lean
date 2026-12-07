module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Deza
public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.StronglyRegular
public import PaperLib.LinearAlgebra.Projectivization.Spread

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Bridges and $q$-Analogs of Divisible Design Graphs

Section 1 (classical DDG, Deza, and $q$-SRG bridges) and Section 2 ($q$-DDGs, `IsQDDGWith` /
`IsQDDG`, classical DDG bridge, trivial examples, parameter equation, and classification for
$2 \le n \le v$) of Crnković, De Boeck, Pavese, and Švob
(`main.tex`, lines 150–418), under standard Lean axioms.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2405_13230
open PaperLib.SubspaceGraph Projectivization
open Module (finrank)

section SectionOneBridges
open SimpleGraph Configuration PaperLib.SimpleGraph PaperLib.Configuration
section DDGAndDesign
variable {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {g : V → ι}
  {v k lam₁ lam₂ m n : ℕ}
/-- Neighborhood design of a DDG (with explicit partition) is a symmetric divisible design. -/
theorem isSymmetricDivisibleDesign_neighborhoodBlock_of_isDDGWith
    (h : IsDDGWith G g v k lam₁ lam₂ m n) : IsSymmetricDivisibleDesign V (NeighborhoodBlock G)
      v k lam₁ lam₂ m n := h.isSymmetricDivisibleDesign_neighborhoodBlock
/-- Vertex-count relation `v = m * n` for a divisible design graph (`lem:ddgcounting`). -/
theorem ddg_card_eq_mul (h : IsDDGWith G g v k lam₁ lam₂ m n) : v = m * n := h.card_eq_mul
/-- Standard counting equation for a nonempty divisible design graph (`lem:ddgcounting`). -/
theorem ddg_param_eq (h : IsDDGWith G g v k lam₁ lam₂ m n) (hv : 1 ≤ v) :
    k ^ 2 = k + lam₁ * (n - 1) + lam₂ * n * (m - 1) := h.param_eq hv
end DDGAndDesign
/-- Neighborhood design of a divisible design graph is a symmetric divisible design. -/
theorem isSymmetricDivisibleDesign_neighborhoodBlock_of_isDDG {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v k lam₁ lam₂ m n : ℕ} (h : IsDDG G v k lam₁ lam₂ m n) :
    IsSymmetricDivisibleDesign V (NeighborhoodBlock G) v k lam₁ lam₂ m n :=
  h.isSymmetricDivisibleDesign_neighborhoodBlock
section PolarityBridges
variable {P B : Type*} [Membership P B] [Fintype P] [Fintype B] {v k lam₁ lam₂ m n : ℕ}
  (π : Iso P B (Dual B) (Dual P)) (hπ : IsPolarity π) (hno : ∀ p : P, ¬ IsAbsolutePoint π p)
/-- A divisible design (with explicit partition) with a loopless polarity induces a DDG. -/
theorem isDDGWith_graphOfPolarity {ι : Type*} [Fintype ι] {g : P → ι}
    (h : IsDivisibleDesignWith P B g v k lam₁ lam₂ m n) :
    IsDDGWith (graphOfPolarity π hπ hno) g v k lam₁ lam₂ m n :=
  h.isDDGWith_graphOfPolarity π hπ hno
/-- A divisible design admitting a loopless polarity induces a divisible design graph. -/
theorem isDDG_graphOfPolarity (h : IsDivisibleDesign P B v k lam₁ lam₂ m n) :
    IsDDG (graphOfPolarity π hπ hno) v k lam₁ lam₂ m n := h.isDDG_graphOfPolarity π hπ hno
end PolarityBridges
section DezaBridges
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v k b a : ℕ}
/-- Multiplicity of `x ≠ u` sharing `b` common neighbors with `u` in a Deza graph. -/
theorem deza_commonNeighborMultiplicity_hi_eq (h : IsDezaGraph G v k b a) (u : V) :
    commonNeighborMultiplicity G u b = (k * (k - 1) - a * (v - 1)) / (b - a) :=
  h.commonNeighborMultiplicity_hi_eq u
/-- Multiplicity of `x ≠ u` sharing `a` common neighbors with `u` in a Deza graph. -/
theorem deza_commonNeighborMultiplicity_lo_eq (h : IsDezaGraph G v k b a) (u : V) :
    commonNeighborMultiplicity G u a = (b * (v - 1) - k * (k - 1)) / (b - a) :=
  h.commonNeighborMultiplicity_lo_eq u
/-- When `b < k`, vertices sharing `b` common neighbors with `u` equals the multiplicity. -/
theorem deza_ncard_commonNeighbors_eq_b_of_lt (h : IsDezaGraph G v k b a) (hbk : b < k) (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = b}).ncard = commonNeighborMultiplicity G u b :=
  h.ncard_commonNeighbors_eq_b_of_lt hbk u
/-- When `b = k`, vertices sharing `b` common neighbors with `u` adds `1` for `u` itself. -/
theorem deza_ncard_commonNeighbors_eq_b_of_eq (h : IsDezaGraph G v k b a) (hbk : b = k) (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = b}).ncard = commonNeighborMultiplicity G u b + 1 :=
  h.ncard_commonNeighbors_eq_b_of_eq hbk u
/-- Vertices sharing `a` common neighbors with `u` equals the excluding-`u` multiplicity. -/
theorem deza_ncard_commonNeighbors_eq_a (h : IsDezaGraph G v k b a) (u : V) :
    ({x : V | (G.commonNeighbors u x).ncard = a}).ncard = commonNeighborMultiplicity G u a :=
  h.ncard_commonNeighbors_eq_a u
end DezaBridges
section SubspaceEdges
variable {K W : Type*} [DivisionRing K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {E : Set (Submodule K W)} {k : ℕ}
/-- Incidence counting for the number of edges in a $k$-regular $q$-ary graph. -/
theorem subspaceGraph_mul_ncard_edges_eq (hreg : IsRegular E k) :
    qBinom (Fintype.card K) 2 1 * E.ncard = qBinom (Fintype.card K) (finrank K W) 1 *
      qBinom (Fintype.card K) k 1 := hreg.mul_ncard_edges_eq
/-- Exact division formula for the number of edges in a $k$-regular $q$-ary graph. -/
theorem subspaceGraph_ncard_edges_eq_div (hreg : IsRegular E k) : E.ncard = (qBinom
    (Fintype.card K) (finrank K W) 1 * qBinom (Fintype.card K) k 1) /
    qBinom (Fintype.card K) 2 1 := hreg.ncard_edges_eq_div
end SubspaceEdges
/-- Classification of strongly regular $q$-ary graphs (`th:srgclass`). -/
theorem subspaceGraph_isSRG_classification {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (hv : 1 ≤ finrank K W) {E : Set (Submodule K W)}
    {k ℓ μ : ℕ} (hE : IsSRG E k ℓ μ) :
    (∃ S : Set (Submodule K W), IsSpread (k + 1) S ∧ E = spreadCompleteUnion S) ∨
      (Even (finrank K W) ∧ 4 ≤ finrank K W ∧ k = finrank K W - 2 ∧
        μ = qBinom (Fintype.card K) (finrank K W - 2) 1 ∧
        ℓ = qBinom (Fintype.card K) (finrank K W - 2) 1 - 2 ∧ ∃ B : LinearMap.BilinForm K W,
          B.IsAlt ∧ B.Nondegenerate ∧ E = symplecticGraph B) := hE.classification hv
end SectionOneBridges

section QDDGDefs
section SegreSpread
variable {K W : Type*} [Field K] [Finite K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- Segre spread divisibility: an $n$-spread ($1 \le n$) implies $n \mid \dim_K W$. -/
theorem isSpread_dvd_finrank {n : ℕ} {S : Set (Submodule K W)} (hn : 1 ≤ n) (hS : IsSpread n S) :
    n ∣ finrank K W := hS.dvd_finrank hn
/-- Segre spread existence: $n \mid \dim_K W$ ($1 \le n$) implies an $n$-spread exists. -/
theorem exists_isSpread_of_dvd {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ finrank K W) :
    ∃ S : Set (Submodule K W), IsSpread n S := Projectivization.exists_isSpread_of_dvd hn hdvd
/-- Segre spread existence criterion: an $n$-spread ($1 \le n$) exists iff $n \mid \dim_K W$. -/
theorem exists_isSpread_iff_dvd_finrank {n : ℕ} (hn : 1 ≤ n) :
    (∃ S : Set (Submodule K W), IsSpread n S) ↔ n ∣ finrank K W :=
  Projectivization.exists_isSpread_iff_dvd_finrank hn
end SegreSpread
section QDDGCore
/-- A $q$-ary subspace graph `E` on `W` is a $q$-DDG with respect to an $n$-spread `S` (`1 ≤ n`)
and parameters `(k, lam₁, lam₂, n)` if `E` is `k`-regular and distinct vertices `X ≠ Y` have
`lam₁` common neighbors when in a common member of `S` and `lam₂` otherwise. -/
structure IsQDDGWith {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (E S : Set (Submodule K W)) (k lam₁ lam₂ n : ℕ) : Prop where
  /-- `S` is an `n`-spread of `W`. -/
  isSpread : IsSpread n S
  /-- The spread dimension `n` satisfies `1 ≤ n`. -/
  one_le : 1 ≤ n
  /-- `E` is a `k`-regular subspace graph. -/
  isRegular : IsRegular E k
  /-- Distinct vertices in a common spread member have `lam₁` common neighbors. -/
  same_spread_pair : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) →
    ((simpleGraph E).commonNeighbors X Y).ncard = lam₁
  /-- Distinct vertices not in a common spread member have `lam₂` common neighbors. -/
  diff_spread : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) →
    ((simpleGraph E).commonNeighbors X Y).ncard = lam₂
section QDDGAPI
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {k lam₁ lam₂ n : ℕ}
/-- `E` is a *$q$-ary divisible design graph* with parameters `(k, lam₁, lam₂, n)`. -/
def IsQDDG (E : Set (Submodule K W)) (k lam₁ lam₂ n : ℕ) : Prop :=
  ∃ S : Set (Submodule K W), IsQDDGWith E S k lam₁ lam₂ n
/-- Definitional unfolding of `IsQDDG`. -/
theorem isQDDG_def (E : Set (Submodule K W)) (k lam₁ lam₂ n : ℕ) : IsQDDG E k lam₁ lam₂ n =
    ∃ S : Set (Submodule K W), IsQDDGWith E S k lam₁ lam₂ n := by unfold IsQDDG; rfl
/-- Logical characterization of `IsQDDGWith`. -/
@[simp, grind =] theorem isQDDGWith_iff {E S : Set (Submodule K W)} :
    IsQDDGWith E S k lam₁ lam₂ n ↔ IsSpread n S ∧ 1 ≤ n ∧ IsRegular E k ∧
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) →
        ((simpleGraph E).commonNeighbors X Y).ncard = lam₁) ∧
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) →
        ((simpleGraph E).commonNeighbors X Y).ncard = lam₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩⟩
/-- Existential characterization of `IsQDDG`. -/
@[simp, grind =] theorem isQDDG_iff {E : Set (Submodule K W)} : IsQDDG E k lam₁ lam₂ n ↔
    ∃ S : Set (Submodule K W), IsQDDGWith E S k lam₁ lam₂ n := by unfold IsQDDG; rfl
/-- Forget the witness spread `S` to obtain `IsQDDG`. -/
theorem IsQDDGWith.isQDDG {E S : Set (Submodule K W)} (h : IsQDDGWith E S k lam₁ lam₂ n) :
    IsQDDG E k lam₁ lam₂ n := ⟨S, h⟩
/-- Underlying subspace-graph property of a `q`-DDG. -/
theorem IsQDDGWith.isSubspaceGraph {E S : Set (Submodule K W)}
    (h : IsQDDGWith E S k lam₁ lam₂ n) : IsSubspaceGraph E := h.isRegular.isSubspaceGraph
/-- Common-neighbor count for distinct vertices in an explicit spread member `G ∈ S`. -/
theorem IsQDDGWith.same_spread {E S : Set (Submodule K W)} (h : IsQDDGWith E S k lam₁ lam₂ n)
    {X Y : Vertex K W} (hne : X ≠ Y) {G : Submodule K W} (hGS : G ∈ S) (hXG : X.1 ≤ G)
    (hYG : Y.1 ≤ G) : ((simpleGraph E).commonNeighbors X Y).ncard = lam₁ :=
  h.same_spread_pair hne ⟨G, hGS, hXG, hYG⟩
/-- Piecewise common-neighbor count for distinct vertices in a `q`-DDG. -/
theorem IsQDDGWith.commonNeighbors_eq {E S : Set (Submodule K W)}
    (h : IsQDDGWith E S k lam₁ lam₂ n) {X Y : Vertex K W} (hne : X ≠ Y)
    [Decidable (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G)] : ((simpleGraph E).commonNeighbors X Y).ncard =
      if (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) then lam₁ else lam₂ := by
  split_ifs with hex; exacts [h.same_spread_pair hne hex, h.diff_spread hne hex]
private lemma ncard_commonNeighbors_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (x y : V₁) :
    (G₂.commonNeighbors (e x) (e y)).ncard = (G₁.commonNeighbors x y).ncard := by
  have h : G₂.commonNeighbors (e x) (e y) = e '' G₁.commonNeighbors x y := by
    ext z; exact ⟨fun ⟨hx, hy⟩ ↦ ⟨e.symm z, ⟨by simpa using e.symm.map_rel_iff.mpr hx,
      by simpa using e.symm.map_rel_iff.mpr hy⟩, e.apply_symm_apply z⟩,
      fun ⟨w, ⟨hx, hy⟩, hw⟩ ↦ hw ▸ ⟨e.map_rel_iff.mpr hx, e.map_rel_iff.mpr hy⟩⟩
  rw [h, Set.ncard_image_of_injective _ e.injective]
/-- Remark (L275–277): if `n = dim_K W` or `lam₁ = lam₂` (`1 ≤ dim_K W`), `E` is a `q`-SRG. -/
theorem IsQDDGWith.isSRG {E S : Set (Submodule K W)} (h : IsQDDGWith E S k lam₁ lam₂ n)
    (_hv : 1 ≤ finrank K W) (hnv : n = finrank K W ∨ lam₁ = lam₂) : IsSRG E k lam₁ lam₁ := by
  classical
  have hcn (X Y : Vertex K W) (hne : X ≠ Y) :
      ((simpleGraph E).commonNeighbors X Y).ncard = lam₁ := by
    rcases hnv with hn | rfl
    · obtain ⟨G, hGS, -⟩ := (exists_unique_mem_spread_of_vertex h.isSpread X).exists
      have ht : G = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h.isSpread.1.1 G hGS, hn])
      exact h.same_spread hne hGS (ht ▸ le_top) (ht ▸ le_top)
    · simp [h.commonNeighbors_eq hne]
  exact isSRG_iff.mpr ⟨h.isRegular, fun _ _ hadj ↦ hcn _ _ hadj.ne, fun _ _ hne _ ↦ hcn _ _ hne⟩
/-- Existential form of the `q`-SRG remark (L275–277). -/
theorem IsQDDG.isSRG {E : Set (Submodule K W)} (h : IsQDDG E k lam₁ lam₂ n)
    (hv : 1 ≤ finrank K W) (hnv : n = finrank K W ∨ lam₁ = lam₂) :
    IsSRG E k lam₁ lam₁ := by obtain ⟨S, hS⟩ := h; exact hS.isSRG hv hnv
end QDDGAPI
section QDDGTransport
variable {K W₁ W₂ : Type*} [Field K] [Fintype K] [AddCommGroup W₁] [Module K W₁]
  [FiniteDimensional K W₁] [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
/-- Transport of `IsQDDGWith` along a `K`-linear equivalence carrying `E₁` onto `E₂`. -/
theorem IsQDDGWith.map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    {S : Set (Submodule K W₁)} {k lam₁ lam₂ n : ℕ} (h : IsQDDGWith E₁ S k lam₁ lam₂ n)
    (e : W₁ ≃ₗ[K] W₂) (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) :
    IsQDDGWith E₂ ((Submodule.map e.toLinearMap) '' S) k lam₁ lam₂ n := by
  let φ := simpleGraphIsoOfLinearEquiv e he
  have hsym (Z : Vertex K W₂) (G : Submodule K W₁) :
      Z.1 ≤ G.map e.toLinearMap ↔ (φ.symm Z).1 ≤ G := by
    rw [simpleGraphIsoOfLinearEquiv_symm_apply, coe_mapVertex_symm]
    exact ⟨fun hs _ ⟨y, hy, hyx⟩ ↦ by
        subst hyx; obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp (hs hy); simpa using hu,
      fun hs x hx ↦ ⟨e.symm x, by simpa using hs (Submodule.mem_map_of_mem hx),
        e.apply_symm_apply x⟩⟩
  have hcn (X Y : Vertex K W₂) : ((simpleGraph E₂).commonNeighbors X Y).ncard =
      ((simpleGraph E₁).commonNeighbors (φ.symm X) (φ.symm Y)).ncard := by
    simpa using ncard_commonNeighbors_eq_of_iso φ (φ.symm X) (φ.symm Y)
  refine ⟨h.isSpread.map e, h.one_le, h.isRegular.map e he, fun _ _ hne ⟨_, ⟨G, hGS, rfl⟩,
      hX, hY⟩ ↦ (hcn _ _).trans <| h.same_spread_pair (φ.symm.injective.ne hne)
      ⟨G, hGS, (hsym _ G).mp hX, (hsym _ G).mp hY⟩, fun _ _ hne hdf ↦ (hcn _ _).trans <|
      h.diff_spread (φ.symm.injective.ne hne) fun ⟨G, hGS, hX, hY⟩ ↦
      hdf ⟨_, ⟨G, hGS, rfl⟩, (hsym _ G).mpr hX, (hsym _ G).mpr hY⟩⟩
/-- Transport of `IsQDDG` along a `K`-linear equivalence carrying `E₁` onto `E₂`. -/
theorem IsQDDG.map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E₁ k lam₁ lam₂ n) (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) : IsQDDG E₂ k lam₁ lam₂ n := by
  obtain ⟨S, hS⟩ := h; exact ⟨_, hS.map e he⟩
/-- Projective equivalence preserves `IsQDDG`. -/
theorem ProjEquiv.isQDDG_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    {k lam₁ lam₂ n : ℕ} (h : ProjEquiv E₁ E₂) :
    IsQDDG E₁ k lam₁ lam₂ n ↔ IsQDDG E₂ k lam₁ lam₂ n :=
  ⟨fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h; exact hE.map e he,
    fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h.symm; exact hE.map e he⟩
end QDDGTransport
end QDDGCore
end QDDGDefs

section SpreadClassAPI
variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]
/-- Partition map sending each vertex `X` to the unique member of `S` containing `X`. -/
noncomputable def spreadClass {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S)
    (X : Vertex K W) : S := ⟨(exists_unique_mem_spread_of_vertex hS X).choose,
  (exists_unique_mem_spread_of_vertex hS X).choose_spec.1.1⟩
/-- Definitional unfolding of `spreadClass`. -/
theorem spreadClass_def {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S) (X : Vertex K W) :
    spreadClass hS X = ⟨(exists_unique_mem_spread_of_vertex hS X).choose,
      (exists_unique_mem_spread_of_vertex hS X).choose_spec.1.1⟩ := by unfold spreadClass; rfl
/-- The underlying subspace of `spreadClass hS X` lies in `S`. -/
theorem spreadClass_val_mem {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S)
    (X : Vertex K W) : (spreadClass hS X).1 ∈ S := (spreadClass hS X).2
/-- Every vertex `X` is contained in its spread class `spreadClass hS X`. -/
@[simp] theorem le_spreadClass {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S)
    (X : Vertex K W) : X.1 ≤ (spreadClass hS X).1 :=
  (exists_unique_mem_spread_of_vertex hS X).choose_spec.1.2
/-- Characterization of `spreadClass hS X = G`. -/
theorem spreadClass_eq_iff {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S)
    {X : Vertex K W} {G : S} : spreadClass hS X = G ↔ X.1 ≤ G.1 :=
  ⟨fun h ↦ h ▸ le_spreadClass hS X, fun hXG ↦ Subtype.ext ((exists_unique_mem_spread_of_vertex
    hS X).unique ⟨spreadClass_val_mem hS X, le_spreadClass hS X⟩ ⟨G.2, hXG⟩)⟩
/-- Two vertices share a spread class iff they lie in a common member of `S`. -/
theorem spreadClass_eq_spreadClass_iff {n : ℕ} {S : Set (Submodule K W)} (hS : IsSpread n S)
    {X Y : Vertex K W} : spreadClass hS X = spreadClass hS Y ↔ ∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G :=
  ⟨fun h ↦ ⟨_, spreadClass_val_mem hS X, le_spreadClass hS X, h ▸ le_spreadClass hS Y⟩,
    fun ⟨G, hGS, hXG, hYG⟩ ↦ ((spreadClass_eq_iff hS (G := ⟨G, hGS⟩)).mpr hXG).trans
      ((spreadClass_eq_iff hS (G := ⟨G, hGS⟩)).mpr hYG).symm⟩
private def mapSubVertex (U : Submodule K W) (X : Vertex K U) : Vertex K W := ⟨X.1.map U.subtype,
  (Submodule.equivMapOfInjective U.subtype U.injective_subtype X.1).symm.finrank_eq.trans X.2⟩
private lemma coe_mapSubVertex (U : Submodule K W) (X : Vertex K U) :
    (mapSubVertex (K := K) U X).1 = X.1.map U.subtype := rfl
private lemma mapSubVertex_inj {U : Submodule K W} :
    Function.Injective (mapSubVertex (K := K) U) := fun _ _ h ↦ Subtype.ext <|
  Submodule.map_injective_of_injective U.injective_subtype <| congrArg Subtype.val h
private lemma commonNeighbors_emptyGraph (X Y : Vertex K W) :
    (simpleGraph (emptyGraph K W)).commonNeighbors X Y = ∅ := by
  ext Z; simp only [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, adj_emptyGraph_iff,
    Set.mem_empty_iff_false, and_self]
private lemma exists_not_mem_of_ne_top (U : Submodule K W) (hU : U ≠ ⊤) : ∃ w : W, w ∉ U := by
  by_contra hm; exact hU (eq_top_iff.mpr fun w _ ↦ by_contra fun hn ↦ hm ⟨w, hn⟩)
private lemma exists_vertex_le_of_finrank_eq_two {e : Submodule K W} (hdim : finrank K e = 2) :
    ∃ X : Vertex K W, X.1 ≤ e := by
  have hne : e ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
  obtain ⟨w, _, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨lineVertex K hw0, by rwa [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]⟩
private lemma exists_pair_ne_vertex_of_two_le (hW : 2 ≤ finrank K W) :
    ∃ X₁ X₂ : Vertex K W, X₁ ≠ X₂ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (by omega)
  obtain ⟨u₁, hu₁⟩ := exists_ne (0 : W)
  obtain ⟨u₂, hu₂⟩ := exists_not_mem_of_ne_top (K ∙ u₁) fun ht ↦ by
    have hd := (lineVertex K hu₁).2; rw [coe_lineVertex, ht, finrank_top] at hd; omega
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ hu₂ (h0 ▸ Submodule.zero_mem _)
  exact ⟨lineVertex K hu₁, lineVertex K hu₂0, fun h ↦ hu₂ (by
    have hm : u₂ ∈ (lineVertex K hu₂0).1 :=
      coe_lineVertex (K := K) hu₂0 ▸ Submodule.mem_span_singleton_self u₂
    rwa [← h, coe_lineVertex] at hm)⟩
private lemma mem_spread_eq_of_le {S : Set (Submodule K W)} {n : ℕ} (hS : IsSpread n S)
    {X : Vertex K W} {G : Submodule K W} (hGS : G ∈ S) (hXG : X.1 ≤ G) :
    G = (spreadClass hS X).1 :=
  congrArg Subtype.val ((spreadClass_eq_iff hS (G := ⟨G, hGS⟩)).mpr hXG).symm
private lemma completeGraph_of_nhdSubspace_eq_top {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) (ht : ∀ X : Vertex K W, hreg.nhdSubspace X = ⊤) :
    E = completeGraph K W := by
  ext e; rw [mem_completeGraph_iff]
  refine ⟨fun he ↦ hreg.isSubspaceGraph.finrank_eq he, fun hdim ↦ ?_⟩
  obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
  exact (hreg.mem_iff_le_nhdSubspace hdim hXe).mpr (ht X ▸ le_top)
private lemma emptyGraph_of_zero_le_finrank_nhd [FiniteDimensional K W]
    {E : Set (Submodule K W)} (hreg : IsRegular E 0) : E = emptyGraph K W := by
  ext e; rw [mem_emptyGraph_iff, iff_false]; intro he
  have hdim := hreg.isSubspaceGraph.finrank_eq he
  obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
  have hm := Submodule.finrank_mono ((hreg.mem_iff_le_nhdSubspace hdim hXe).mp he)
  rw [hdim, hreg.finrank_nhdSubspace] at hm; omega
end SpreadClassAPI

section BridgeExamplesAndEquation
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- Bridge from $q$-DDGs to classical DDGs. -/
theorem IsQDDGWith.isDDGWith_simpleGraph {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (_hv : 1 ≤ finrank K W) [Fintype (Vertex K W)]
    [Fintype S] : PaperLib.SimpleGraph.IsDDGWith (simpleGraph E) (spreadClass h.isSpread)
      (qBinom (Fintype.card K) (finrank K W) 1) (qBinom (Fintype.card K) (k + 1) 1 - 1)
      lam₁ lam₂ (qBinom (Fintype.card K) (finrank K W) 1 / qBinom (Fintype.card K) n 1)
      (qBinom (Fintype.card K) n 1) := by
  classical
  have hfib (i : S) : Nat.card {X : Vertex K W // spreadClass h.isSpread X = i} =
      qBinom (Fintype.card K) n 1 := by
    have heq : Nat.card {X : Vertex K W // spreadClass h.isSpread X = i} =
        Nat.card ↥{X : Vertex K W | X.1 ≤ i.1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ spreadClass_eq_iff h.isSpread)
    rw [heq, Nat.card_coe_set_eq, ncard_vertex_le i.1, h.isSpread.1.1 i.1 i.2]
  have hmul : Fintype.card (Vertex K W) = Fintype.card S * qBinom (Fintype.card K) n 1 :=
    Matrix.card_eq_mul_of_card_fiber (g := spreadClass h.isSpread) fun i ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hfib i
  exact {
    card_verts := card_vertex, card_fiber := hfib, regular := h.isRegular.ncard_neighborSet_eq
    card_groups := by rw [← card_vertex, hmul,
      Nat.mul_div_left _ (Nat.qBinom_pos (Fintype.card K) h.one_le)]
    same_group := fun X Y hne hXY ↦ h.same_spread hne (spreadClass_val_mem h.isSpread X)
      (le_spreadClass h.isSpread X) (hXY ▸ le_spreadClass h.isSpread Y)
    diff_group := fun X Y hXY ↦ h.diff_spread (fun heq ↦ hXY (congrArg _ heq))
      fun hex ↦ hXY ((spreadClass_eq_spreadClass_iff h.isSpread).mpr hex) }
/-- Existential bridge from `IsQDDGWith` to classical `SimpleGraph.IsDDG`. -/
theorem IsQDDGWith.isDDG_simpleGraph {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hv : 1 ≤ finrank K W) [Fintype (Vertex K W)] :
    PaperLib.SimpleGraph.IsDDG (simpleGraph E) (qBinom (Fintype.card K) (finrank K W) 1)
      (qBinom (Fintype.card K) (k + 1) 1 - 1) lam₁ lam₂
      (qBinom (Fintype.card K) (finrank K W) 1 / qBinom (Fintype.card K) n 1)
      (qBinom (Fintype.card K) n 1) :=
  have : Finite W := Module.finite_of_finite K; have : Fintype S := Fintype.ofFinite _
  (h.isDDGWith_simpleGraph hv).isDDG
/-- Bridge from `IsQDDG` to classical `SimpleGraph.IsDDG`. -/
theorem IsQDDG.isDDG_simpleGraph {E : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E k lam₁ lam₂ n) (hv : 1 ≤ finrank K W) [Fintype (Vertex K W)] :
    PaperLib.SimpleGraph.IsDDG (simpleGraph E) (qBinom (Fintype.card K) (finrank K W) 1)
      (qBinom (Fintype.card K) (k + 1) 1 - 1) lam₁ lam₂
      (qBinom (Fintype.card K) (finrank K W) 1 / qBinom (Fintype.card K) n 1)
      (qBinom (Fintype.card K) n 1) := by obtain ⟨S, hS⟩ := h; exact hS.isDDG_simpleGraph hv
/-- Trivial example 1 (L291): complete subspace graph is a `q`-DDG. -/
theorem isQDDGWith_completeGraph {n : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ finrank K W)
    {S : Set (Submodule K W)} (hS : IsSpread n S) :
    IsQDDGWith (completeGraph K W) S (finrank K W - 1)
      (qBinom (Fintype.card K) (finrank K W) 1 - 2)
      (qBinom (Fintype.card K) (finrank K W) 1 - 2) n :=
  have hsrg := isSRG_completeGraph (K := K) (W := W) hv 0
  ⟨hS, hn, hsrg.isRegular,
    fun _ _ hne _ ↦ hsrg.ncard_commonNeighbors_of_adj (adj_completeGraph_iff.mpr hne),
    fun _ _ hne _ ↦ hsrg.ncard_commonNeighbors_of_adj (adj_completeGraph_iff.mpr hne)⟩
/-- Existential form of Trivial example 1 (L291) whenever `n ∣ dim_K W`. -/
theorem isQDDG_completeGraph {n : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ finrank K W)
    (hdvd : n ∣ finrank K W) : IsQDDG (completeGraph K W) (finrank K W - 1)
      (qBinom (Fintype.card K) (finrank K W) 1 - 2)
      (qBinom (Fintype.card K) (finrank K W) 1 - 2) n :=
  (isQDDGWith_completeGraph hn hv (exists_isSpread_of_dvd hn hdvd).choose_spec).isQDDG
/-- Trivial example 2 (L292): `spreadCompleteUnion S` is a `q`-DDG. -/
theorem isQDDGWith_spreadCompleteUnion {n : ℕ} (hn : 1 ≤ n) {S : Set (Submodule K W)}
    (hS : IsSpread n S) :
    IsQDDGWith (spreadCompleteUnion S) S (n - 1) (qBinom (Fintype.card K) n 1 - 2) 0 n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsp := spreadCompleteUnion_of_isSpread_one (K := K) (W := W) hS
    refine ⟨hS, le_rfl, by rw [hsp]; exact isRegular_emptyGraph,
      fun X Y hne ⟨G, hGS, hX, hY⟩ ↦ absurd (Subtype.ext ((Submodule.eq_of_le_of_finrank_eq hX
        (X.2.trans (hS.1.1 G hGS).symm)).trans (Submodule.eq_of_le_of_finrank_eq hY
        (Y.2.trans (hS.1.1 G hGS).symm)).symm)) hne,
      fun _ _ _ _ ↦ by rw [hsp, commonNeighbors_emptyGraph, Set.ncard_empty]⟩
  · have hsrg := isSRG_spreadCompleteUnion (K := K) (W := W) hn2 hS
    exact ⟨hS, hn, hsrg.isRegular, fun _ _ hne hex ↦ hsrg.ncard_commonNeighbors_of_adj
      (adj_spreadCompleteUnion_iff.mpr ⟨hne, hex⟩), fun _ _ hne hdf ↦
      hsrg.ncard_commonNeighbors_of_not_adj hne fun ha ↦
        hdf (adj_spreadCompleteUnion_iff.mp ha).2⟩
/-- Existential form of Trivial example 2 (L292). -/
theorem isQDDG_spreadCompleteUnion {n : ℕ} (hn : 1 ≤ n) {S : Set (Submodule K W)}
    (hS : IsSpread n S) : IsQDDG (spreadCompleteUnion S) (n - 1)
      (qBinom (Fintype.card K) n 1 - 2) 0 n := (isQDDGWith_spreadCompleteUnion hn hS).isQDDG
/-- Trivial example 3 (L293): the empty subspace graph is a `q`-DDG with `(0, 0, 0, n)`. -/
theorem isQDDGWith_emptyGraph {n : ℕ} (hn : 1 ≤ n) {S : Set (Submodule K W)} (hS : IsSpread n S) :
    IsQDDGWith (emptyGraph K W) S 0 0 0 n :=
  ⟨hS, hn, isRegular_emptyGraph,
    fun _ _ _ _ ↦ by rw [commonNeighbors_emptyGraph, Set.ncard_empty],
    fun _ _ _ _ ↦ by rw [commonNeighbors_emptyGraph, Set.ncard_empty]⟩
/-- Existential form of Trivial example 3 (L293) whenever `n ∣ dim_K W`. -/
theorem isQDDG_emptyGraph {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ finrank K W) : IsQDDG (emptyGraph K W)
    0 0 0 n := (isQDDGWith_emptyGraph hn (exists_isSpread_of_dvd hn hdvd).choose_spec).isQDDG
/-- Standard parameter equation of a `q`-DDG. -/
theorem IsQDDGWith.param_eq_sub {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hv : 1 ≤ finrank K W) :
    (qBinom (Fintype.card K) (k + 1) 1 - 1) ^ 2 = (qBinom (Fintype.card K) (k + 1) 1 - 1) +
      lam₁ * (qBinom (Fintype.card K) n 1 - 1) +
        lam₂ * (qBinom (Fintype.card K) (finrank K W) 1 - qBinom (Fintype.card K) n 1) :=
  have : Finite W := Module.finite_of_finite K
  have : Fintype (Vertex K W) := Fintype.ofFinite _; have : Fintype S := Fintype.ofFinite _
  (h.isDDGWith_simpleGraph hv).param_eq_sub <|
    Nat.qBinom_pos (Fintype.card K) (le_trans (by decide) hv)
/-- Existential form of `\label{th:ddgstandardequation}`. -/
theorem IsQDDG.param_eq_sub {E : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E k lam₁ lam₂ n) (hv : 1 ≤ finrank K W) :
    (qBinom (Fintype.card K) (k + 1) 1 - 1) ^ 2 = (qBinom (Fintype.card K) (k + 1) 1 - 1) +
      lam₁ * (qBinom (Fintype.card K) n 1 - 1) +
        lam₂ * (qBinom (Fintype.card K) (finrank K W) 1 - qBinom (Fintype.card K) n 1) := by
  obtain ⟨S, hS⟩ := h; exact hS.param_eq_sub hv
/-- Quotient-form parameter equation of a `q`-DDG. -/
theorem IsQDDGWith.param_eq {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hv : 1 ≤ finrank K W) :
    (qBinom (Fintype.card K) (k + 1) 1 - 1) ^ 2 = (qBinom (Fintype.card K) (k + 1) 1 - 1) +
      lam₁ * (qBinom (Fintype.card K) n 1 - 1) + lam₂ * qBinom (Fintype.card K) n 1 *
        (qBinom (Fintype.card K) (finrank K W) 1 / qBinom (Fintype.card K) n 1 - 1) :=
  have : Finite W := Module.finite_of_finite K
  have : Fintype (Vertex K W) := Fintype.ofFinite _; have : Fintype S := Fintype.ofFinite _
  (h.isDDGWith_simpleGraph hv).param_eq <|
    Nat.qBinom_pos (Fintype.card K) (le_trans (by decide) hv)
end BridgeExamplesAndEquation

section Classification
variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]
/-- Lemma `\label{lem:lambda=mu}`: any `q`-DDG with `n = dim_K W ≥ 1` is empty or complete. -/
theorem IsQDDGWith.eq_empty_or_complete_of_finrank {E S : Set (Submodule K W)}
    {k lam₁ lam₂ : ℕ} (h : IsQDDGWith E S k lam₁ lam₂ (finrank K W)) (hv : 1 ≤ finrank K W) :
    E = emptyGraph K W ∨ E = completeGraph K W :=
  (h.isSRG hv (Or.inl rfl)).eq_empty_or_complete_of_eq hv
/-- Existential form of Lemma `\label{lem:lambda=mu}`. -/
theorem IsQDDG.eq_empty_or_complete_of_finrank {E : Set (Submodule K W)} {k lam₁ lam₂ : ℕ}
    (h : IsQDDG E k lam₁ lam₂ (finrank K W)) (hv : 1 ≤ finrank K W) :
    E = emptyGraph K W ∨ E = completeGraph K W := by
  obtain ⟨S, hS⟩ := h; exact hS.eq_empty_or_complete_of_finrank hv
private lemma commonNeighbors_eq_one_and_card_two {E : Set (Submodule K W)} {k : ℕ}
    (hreg : IsRegular E k) {X₁ Y₁ X₂ Y₂ : Vertex K W} (hadj : Adj E X₁ Y₁) (hne₂ : X₂ ≠ Y₂)
    (hnadj : ¬ Adj E X₂ Y₂) (heq : ((simpleGraph E).commonNeighbors X₁ Y₁).ncard =
      ((simpleGraph E).commonNeighbors X₂ Y₂).ncard) :
    ((simpleGraph E).commonNeighbors X₁ Y₁).ncard = 1 ∧ Fintype.card K = 2 := by
  have h1 := hreg.ncard_commonNeighbors_of_adj hadj
  have h2 := hreg.ncard_commonNeighbors_of_not_adj hne₂ hnadj
  generalize hq_eq : Fintype.card K = q at *
  generalize hb_eq : finrank K ↥(hreg.nhdSubspace X₂ ⊓ hreg.nhdSubspace Y₂) = b at *
  generalize ha_eq : finrank K ↥(hreg.nhdSubspace X₁ ⊓ hreg.nhdSubspace Y₁) = a at *
  have hq : 2 ≤ q := hq_eq ▸ Fintype.one_lt_card
  have ha3 : 3 ≤ qBinom q a 1 := qBinom_one_ge_three hq
    (ha_eq ▸ hreg.two_le_finrank_nhdSubspace_inf_of_adj hadj)
  have hqb : qBinom q a 1 - 2 = qBinom q b 1 := by rw [← h1, ← h2, heq]
  have hba : b < a := by
    by_contra hn; have := (qBinom_one_strictMono (by omega : 1 ≤ q)).monotone (by omega : a ≤ b)
    omega
  have hmul : q ^ b * qBinom q (a - b) 1 = 2 := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1)
    have h1' : q ^ b * qBinom q (a - b) 1 * (q - 1) = q ^ a - q ^ b := by
      rw [mul_assoc, qBinom_one_right_mul_sub_one, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
        Nat.add_sub_of_le hba.le]
    have h2' : (qBinom q a 1 - qBinom q b 1) * (q - 1) = q ^ a - q ^ b := by
      have := Nat.one_le_pow b q (by omega)
      have := Nat.pow_le_pow_right (n := q) (by omega) hba.le
      rw [Nat.sub_mul, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]; omega
    rw [h1', ← h2', show qBinom q a 1 - qBinom q b 1 = 2 by omega]
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, one_mul, Nat.sub_zero] at hmul; omega
  have hq2 : q = 2 := by
    have := Nat.le_of_dvd (by decide) (dvd_trans (dvd_pow_self q hb0) ⟨_, hmul.symm⟩); omega
  have hb1 : b = 1 := by
    have hle := Nat.le_mul_of_pos_right (q ^ b) (Nat.qBinom_pos q (by omega : 1 ≤ a - b))
    rw [hmul, hq2] at hle
    by_contra hne1; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ b); omega
  exact ⟨by rw [h1, hqb, hb1, hq2]; simp, hq2⟩
private lemma trichotomy_of_const {E : Set (Submodule K W)} {k c : ℕ} (hreg : IsRegular E k)
    (P : Vertex K W → Vertex K W → Prop)
    (hP : ∀ ⦃X Y⦄, X ≠ Y → P X Y → ((simpleGraph E).commonNeighbors X Y).ncard = c) :
    (∀ ⦃X Y⦄, X ≠ Y → P X Y → Adj E X Y) ∨ (∀ ⦃X Y⦄, X ≠ Y → P X Y → ¬ Adj E X Y) ∨
      (c = 1 ∧ Fintype.card K = 2) := by
  classical
  by_cases h1 : ∀ ⦃X Y⦄, X ≠ Y → P X Y → Adj E X Y; · exact Or.inl h1
  by_cases h2 : ∀ ⦃X Y⦄, X ≠ Y → P X Y → ¬ Adj E X Y; · exact Or.inr (Or.inl h2)
  push Not at h1 h2; rcases h1 with ⟨X₂, Y₂, hne₂, hp₂, hnadj⟩
  rcases h2 with ⟨X₁, Y₁, _, hp₁, hadj⟩; have hc1 := hP hadj.ne hp₁
  simpa [hc1] using Or.inr (Or.inr
    (commonNeighbors_eq_one_and_card_two hreg hadj hne₂ hnadj (hc1.trans (hP hne₂ hp₂).symm)))
/-- Lemma `\label{lem:ddgnumbers1}`: pairs in a common spread member are all adjacent, none
adjacent, or `lam₁ = 1 ∧ Fintype.card K = 2`. -/
theorem IsQDDGWith.same_spread_trichotomy {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) :
    (∀ G ∈ S, ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → X.1 ≤ G → Y.1 ≤ G → Adj E X Y) ∨
      (∀ G ∈ S, ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → X.1 ≤ G → Y.1 ≤ G → ¬ Adj E X Y) ∨
      (lam₁ = 1 ∧ Fintype.card K = 2) :=
  (trichotomy_of_const h.isRegular (fun X Y ↦ ∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G)
    h.same_spread_pair).elim (fun ha ↦ Or.inl fun G hG _ _ hne hX hY ↦ ha hne ⟨G, hG, hX, hY⟩)
    (fun r ↦ r.elim (fun hn ↦ Or.inr (Or.inl fun G hG _ _ hne hX hY ↦ hn hne ⟨G, hG, hX, hY⟩))
      (Or.inr ∘ Or.inr))
/-- Existential form of Lemma `\label{lem:ddgnumbers1}`. -/
theorem IsQDDG.same_spread_trichotomy {E : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E k lam₁ lam₂ n) : (∃ S : Set (Submodule K W), IsSpread n S ∧
      ((∀ G ∈ S, ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → X.1 ≤ G → Y.1 ≤ G → Adj E X Y) ∨
        (∀ G ∈ S, ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → X.1 ≤ G → Y.1 ≤ G → ¬ Adj E X Y))) ∨
      (lam₁ = 1 ∧ Fintype.card K = 2) := by
  obtain ⟨S, hS⟩ := h; exact hS.same_spread_trichotomy.elim (fun ha ↦ Or.inl ⟨S, hS.isSpread,
    Or.inl ha⟩) (fun r ↦ r.elim (fun hn ↦ Or.inl ⟨S, hS.isSpread, Or.inr hn⟩) Or.inr)
/-- Lemma `\label{lem:ddgnumbers2}`: pairs in distinct spread members are all adjacent, none
adjacent, or `lam₂ = 1 ∧ Fintype.card K = 2`. -/
theorem IsQDDGWith.diff_spread_trichotomy {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) :
    (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → Adj E X Y) ∨
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → ¬ Adj E X Y) ∨
      (lam₂ = 1 ∧ Fintype.card K = 2) :=
  trichotomy_of_const h.isRegular (fun X Y ↦ ¬ ∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) h.diff_spread
/-- Existential form of Lemma `\label{lem:ddgnumbers2}`. -/
theorem IsQDDG.diff_spread_trichotomy {E : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E k lam₁ lam₂ n) : (∃ S : Set (Submodule K W), IsSpread n S ∧
      ((∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → Adj E X Y) ∨
        (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → ¬ Adj E X Y))) ∨
      (lam₂ = 1 ∧ Fintype.card K = 2) := by
  obtain ⟨S, hS⟩ := h; exact hS.diff_spread_trichotomy.elim (fun ha ↦ Or.inl ⟨S, hS.isSpread,
    Or.inl ha⟩) (fun r ↦ r.elim (fun hn ↦ Or.inl ⟨S, hS.isSpread, Or.inr hn⟩) Or.inr)
private lemma classification_case_all_diff_adj {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hnv : n < finrank K W)
    (hall : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → Adj E X Y) :
    E = completeGraph K W := by
  refine completeGraph_of_nhdSubspace_eq_top h.isRegular fun X ↦ ?_
  let U := (spreadClass h.isSpread X).1
  obtain ⟨w₀, hw₀⟩ := exists_not_mem_of_ne_top U fun ht ↦ by
    have hd := h.isSpread.1.1 U (spreadClass_val_mem h.isSpread X)
    rw [ht, finrank_top] at hd; omega
  have hmem (z : W) (hz : z ∉ U) : z ∈ h.isRegular.nhdSubspace X :=
    let hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ U.zero_mem)
    let Z := lineVertex K hz0
    have hzZ : z ∈ Z.1 := coe_lineVertex (K := K) hz0 ▸ Submodule.mem_span_singleton_self z
    have hXZ : X ≠ Z := fun hEq ↦ hz (le_spreadClass h.isSpread X (hEq ▸ hzZ))
    (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mp (hall hXZ fun ⟨G, hGS, hXG, hZG⟩ ↦
      hz ((mem_spread_eq_of_le h.isSpread hGS hXG ▸ hZG) hzZ))).2 hzZ
  exact eq_top_iff.mpr fun z _ ↦ by
    by_cases hzU : z ∈ U
    · simpa using (h.isRegular.nhdSubspace X).sub_mem
        (hmem (z + w₀) fun hs ↦ hw₀ (by simpa using U.sub_mem hs hzU)) (hmem w₀ hw₀)
    · exact hmem z hzU
private lemma classification_case_none_diff_adj {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hn2 : 2 ≤ n)
    (hnone : ∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ (∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G) → ¬ Adj E X Y) :
    E = emptyGraph K W ∨ E = spreadCompleteUnion S := by
  have hnhd_le (X : Vertex K W) : h.isRegular.nhdSubspace X ≤ (spreadClass h.isSpread X).1 := by
    intro y hy; by_cases hy0 : y = 0; · exact hy0 ▸ Submodule.zero_mem _
    let Y := lineVertex K hy0
    have hyY : y ∈ Y.1 := coe_lineVertex (K := K) hy0 ▸ Submodule.mem_span_singleton_self y
    by_cases hYX : Y = X
    · exact le_spreadClass h.isSpread X (hYX ▸ hyY)
    obtain ⟨G, hGS, hXG, hYG⟩ : ∃ G ∈ S, X.1 ≤ G ∧ Y.1 ≤ G := by
      by_contra hd; exact hnone (Ne.symm hYX) hd (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mpr
        ⟨Ne.symm hYX, by rwa [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]⟩)
    exact (mem_spread_eq_of_le h.isSpread hGS hXG ▸ hYG) hyY
  let F (U : Submodule K W) : Set (Submodule K U) := {e' | e'.map U.subtype ∈ E}
  have hnhd_sub {U : Submodule K W} (hUS : U ∈ S) (X_U : Vertex K U) :
      h.isRegular.nhdSubspace (mapSubVertex U X_U) ≤ U := (hnhd_le _).trans
    (mem_spread_eq_of_le h.isSpread hUS (Submodule.map_subtype_le U _)).symm.le
  have hadj_F {U : Submodule K W} {X_U Y_U : Vertex K U} : Adj (F U) X_U Y_U ↔
      Adj E (mapSubVertex U X_U) (mapSubVertex U Y_U) := by
    simp only [adj_iff, ne_eq, F, Set.mem_ofPred_eq, Submodule.map_sup, ← coe_mapSubVertex,
      mapSubVertex_inj.eq_iff]
  have hsub_cn {U : Submodule K W} (hUS : U ∈ S) {X_U Y_U : Vertex K U} (hneU : X_U ≠ Y_U) :
      ((simpleGraph (F U)).commonNeighbors X_U Y_U).ncard = lam₁ := by
    have himg : (simpleGraph E).commonNeighbors (mapSubVertex U X_U) (mapSubVertex U Y_U) =
        mapSubVertex U '' (simpleGraph (F U)).commonNeighbors X_U Y_U := by
      ext Z; refine ⟨fun hZ ↦ ?_, fun ⟨_, hZ, hEq⟩ ↦ hEq ▸ ⟨simpleGraph_adj.mpr (hadj_F.mp
        (simpleGraph_adj.mp hZ.1)), simpleGraph_adj.mpr (hadj_F.mp (simpleGraph_adj.mp hZ.2))⟩⟩
      have hZU := (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mp
        (simpleGraph_adj.mp hZ.1)).2.trans (hnhd_sub hUS _)
      let Z_U : Vertex K U :=
        ⟨Z.1.comap U.subtype, (Submodule.comapSubtypeEquivOfLe hZU).finrank_eq.trans Z.2⟩
      have hZeq : mapSubVertex U Z_U = Z := Subtype.ext
        (by rw [coe_mapSubVertex, Submodule.map_comap_subtype, inf_eq_right.mpr hZU])
      exact ⟨Z_U, ⟨simpleGraph_adj.mpr (hadj_F.mpr (hZeq ▸ simpleGraph_adj.mp hZ.1)),
        simpleGraph_adj.mpr (hadj_F.mpr (hZeq ▸ simpleGraph_adj.mp hZ.2))⟩, hZeq⟩
    rw [← Set.ncard_image_of_injective _ mapSubVertex_inj, ← himg]
    exact h.same_spread (mapSubVertex_inj.ne hneU) hUS (Submodule.map_subtype_le U _)
      (Submodule.map_subtype_le U _)
  have hF_dich (U : Submodule K W) (hUS : U ∈ S) :
      F U = emptyGraph K U ∨ F U = completeGraph K U :=
    IsSRG.eq_empty_or_complete_of_eq (by rw [h.isSpread.1.1 U hUS]; omega)
      (isSRG_iff.mpr ⟨isRegular_iff.mpr ⟨isSubspaceGraph_iff.mpr fun e' he' ↦ by
        have hdim := h.isSubspaceGraph.finrank_eq he'
        rwa [(Submodule.equivMapOfInjective U.subtype U.injective_subtype e').symm.finrank_eq]
          at hdim, fun X_U ↦ ⟨(h.isRegular.nhdSubspace (mapSubVertex U X_U)).comap U.subtype, by
        have hfin := (Submodule.equivMapOfInjective U.subtype U.injective_subtype
          ((h.isRegular.nhdSubspace (mapSubVertex U X_U)).comap U.subtype)).finrank_eq
        rwa [Submodule.map_comap_subtype, inf_eq_right.mpr (hnhd_sub hUS X_U),
          h.isRegular.finrank_nhdSubspace] at hfin, fun Y_U ↦ by
        rw [mem_closedNhd_iff, hadj_F, ← (mapSubVertex_inj (U := U)).eq_iff, ← mem_closedNhd_iff,
          h.isRegular.mem_closedNhd_iff_le_nhdSubspace, coe_mapSubVertex,
          Submodule.map_le_iff_le_comap]⟩⟩,
        fun _ _ hadj ↦ hsub_cn hUS hadj.ne, fun _ _ hne _ ↦ hsub_cn hUS hne⟩)
  have hE_sub (e : Submodule K W) (he : e ∈ E) : ∃ U ∈ S, e ≤ U ∧ finrank K e = 2 := by
    have hdim := h.isSubspaceGraph.finrank_eq he
    obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
    exact ⟨_, spreadClass_val_mem h.isSpread X,
      ((h.isRegular.mem_iff_le_nhdSubspace hdim hXe).mp he).trans (hnhd_le X), hdim⟩
  have heF {e U} (heU : e ≤ U) : e.comap U.subtype ∈ F U ↔ e ∈ E := by
    change (e.comap U.subtype).map U.subtype ∈ E ↔ e ∈ E
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr heU]
  by_cases hlam0 : lam₁ = 0
  · left; ext e; rw [mem_emptyGraph_iff, iff_false]; intro he
    obtain ⟨U, hUS, heU, _⟩ := hE_sub e he; rcases hF_dich U hUS with hemp | hcomp
    · exact absurd ((heF heU).mpr he) (by rw [hemp, mem_emptyGraph_iff]; exact id)
    · have hdimU := h.isSpread.1.1 U hUS
      obtain ⟨_, _, hneU⟩ := exists_pair_ne_vertex_of_two_le (K := K) (W := U) (by omega)
      have hcnC := (isSRG_completeGraph (K := K) (W := U) (by omega) 0)
        |>.ncard_commonNeighbors_of_adj (adj_completeGraph_iff.mpr hneU)
      rw [← hcomp, hsub_cn hUS hneU, hlam0] at hcnC
      have := qBinom_one_ge_three (Fintype.one_lt_card (α := K)) (by omega : 2 ≤ finrank K U)
      omega
  · right; ext e; rw [mem_spreadCompleteUnion_iff]
    refine ⟨hE_sub e, fun ⟨U, hUS, heU, hdim⟩ ↦ ?_⟩
    rcases hF_dich U hUS with hemp | hcomp
    · obtain ⟨_, _, hneU⟩ := exists_pair_ne_vertex_of_two_le (K := K) (W := U)
        (by rw [h.isSpread.1.1 U hUS]; exact hn2)
      have hc := hsub_cn hUS hneU; rw [hemp, commonNeighbors_emptyGraph, Set.ncard_empty] at hc
      exact absurd hc.symm hlam0
    · apply (heF heU).mp; rw [hcomp, mem_completeGraph_iff]
      rwa [(Submodule.comapSubtypeEquivOfLe heU).finrank_eq]
private def p2Sum : List (ℤ × ℕ) → ℤ | [] => 0 | p :: ps => p.1 * (2 : ℤ) ^ p.2 + p2Sum ps
private def p2Lt (m : ℕ) : List (ℤ × ℕ) → Prop | [] => True | p :: ps => m < p.2 ∧ p2Lt m ps
private lemma p2_dvd (m : ℕ) : ∀ l, p2Lt m l → (2 : ℤ) ^ (m + 1) ∣ p2Sum l
  | [], _ => dvd_zero _
  | _ :: ps, h => dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow 2 h.1) _) (p2_dvd m ps h.2)
private lemma p2Fail (m : ℕ) (ts : List (ℤ × ℕ))
    (hlt : p2Lt m ts := by simp only [p2Lt]; repeat (first | exact trivial | refine ⟨by omega, ?_⟩))
    (heq : (2 : ℤ) ^ m = p2Sum ts) : False := by
  have hle := Int.le_of_dvd (pow_pos (by decide : (0 : ℤ) < 2) m) (heq ▸ p2_dvd m ts hlt)
  rw [pow_succ] at hle; linarith [pow_pos (by decide : (0 : ℤ) < 2) m]
private lemma oddPowFail (c m e : ℕ) (hc1 : 1 < c) (hco : c % 2 = 1)
    (heq : (c : ℤ) * (2 : ℤ) ^ m = (2 : ℤ) ^ e) : False := by
  have hd : c ∣ 1 * 2 ^ e := ⟨2 ^ m, by rw [one_mul]; exact_mod_cast heq.symm⟩
  have := Nat.le_of_dvd (by decide)
    (((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hco)).pow_right e).dvd_of_dvd_mul_right hd)
  omega
private lemma threePowFail (k v : ℕ) (hk : 3 ≤ k) (hv : k + 1 ≤ v - 1)
    (heq : 3 * (2 : ℤ) ^ (2 * k - 1) = (2 : ℤ) ^ (v - 1) + (2 : ℤ) ^ (k + 1)) : False := by
  rcases eq_or_lt_of_le hv with hvk | hv_gt
  · rw [← hvk] at heq; have h2 : (3 : ℤ) * 2 ^ (2 * k - 1) = (2 : ℤ) ^ (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; linarith
    exact oddPowFail 3 (2 * k - 1) (k + 2) (by decide) (by decide) h2
  · exact p2Fail (k + 1) [(3, 2 * k - 1), (-1, v - 1)] (heq := by dsimp [p2Sum]; linarith)
private lemma two_mul_le_of_dvd_of_lt {n v : ℕ} (hdvd : n ∣ v) (hvn : n < v) : 2 * n ≤ v := by
  obtain ⟨_ | _ | q, rfl⟩ := hdvd <;> [simp at hvn; simp at hvn; nlinarith]
private lemma two_pow_geval3_1_false {k v n a : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) (hkv : k + 2 ≤ v)
    (hna : n ≤ a) (hak : a ≤ k + 1) (hdvd : n ∣ v) (hvn : n < v)
    (heq : (2 : ℤ) ^ (2 * k + 1) - 2 ^ (k + 2) - 2 ^ k =
      2 ^ (v - 1) + 2 ^ (a + n - 1) - 2 ^ a - 2 ^ (n + 1)) : False := by
  have h2nv := two_mul_le_of_dvd_of_lt hdvd hvn
  rcases eq_or_lt_of_le hna with ha_n | han1
  · rw [← ha_n, show n + n - 1 = 2 * n - 1 by omega] at heq
    rcases eq_or_lt_of_le hnk with hkn | hnk_lt
    · rw [← hkn] at heq
      have h2k : (2 : ℤ) ^ (2 * n + 1) = 4 * 2 ^ (2 * n - 1) := by
        rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]; ring
      have hk2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
      have h3 : 3 * (2 : ℤ) ^ (2 * n - 1) = 2 ^ (v - 1) + 2 ^ (n + 1) := by linarith
      rcases eq_or_lt_of_le hn2 with rfl | hn3
      · have h16 : 2 ^ (v - 1) = 2 ^ 4 := by exact_mod_cast (by norm_num at h3 ⊢; linarith)
        have hv5 : v = 5 := by have := Nat.pow_right_injective (by decide : 2 ≤ 2) h16; omega
        rw [hv5] at hdvd; exact absurd hdvd (by decide)
      · exact threePowFail n v hn3 (by omega) h3
    · exact p2Fail n [(1, v - 1), (1, 2 * n - 1), (-1, n + 1), (-1, 2 * k + 1), (1, k + 2),
        (1, k)] (heq := by dsimp [p2Sum]; linarith)
  · rcases eq_or_lt_of_le (by omega : n + 1 ≤ a) with ha1 | ha2
    · rw [← ha1, show n + 1 + n - 1 = 2 * n by omega] at heq
      have h2np : (2 : ℤ) ^ (n + 1) + 2 ^ (n + 1) = 2 ^ (n + 2) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
      rcases eq_or_lt_of_le hn2 with rfl | hn3
      · exact p2Fail k [(1, 2 * k + 1), (-1, k + 2), (-1, v - 1)]
          (heq := by dsimp [p2Sum]; linarith [show (2 : ℤ) ^ (2 * 2) = 2 ^ (2 + 2) by norm_num])
      · by_cases hk1 : k ≤ n + 1
        · exact p2Fail k [(1, 2 * k + 1), (-1, k + 2), (-1, v - 1), (-1, 2 * n), (1, n + 2)]
            (heq := by dsimp [p2Sum]; linarith)
        · by_cases hk2 : k = n + 2
          · have heq5 : (2 : ℤ) ^ (2 * k + 1) - 2 ^ (2 * k - 4) - 2 ^ (k + 2) = 2 ^ (v - 1) := by
              rw [show 2 * k - 4 = 2 * n by omega]
              linarith [show (2 : ℤ) ^ (n + 2) = 2 ^ k by rw [hk2]]
            have h31 : (2 : ℤ) ^ (2 * k + 1) - 2 ^ (2 * k - 4) = 31 * 2 ^ (2 * k - 4) := by
              rw [show 2 * k + 1 = (2 * k - 4) + 5 by omega, pow_add]; ring
            rcases (by omega : k = 5 ∨ k = 6 ∨ 7 ≤ k) with rfl | rfl | hk7
            · exact oddPowFail 29 6 (v - 1) (by decide) (by decide)
                (by norm_num at heq5 ⊢; linarith)
            · exact oddPowFail 15 9 (v - 1) (by decide) (by decide)
                (by norm_num at heq5 ⊢; linarith)
            · rcases lt_trichotomy (v - 1) (k + 2) with hv_lt | hv_eq | hv_gt
              · exact p2Fail (v - 1) [(31, 2 * k - 4), (-1, k + 2)]
                  (heq := by dsimp [p2Sum]; linarith)
              · rw [hv_eq] at heq5
                have h2k3 : (2 : ℤ) ^ (k + 2) + 2 ^ (k + 2) = 2 ^ (k + 3) := by
                  rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
                exact oddPowFail 31 (2 * k - 4) (k + 3) (by decide) (by decide)
                  (by push_cast; linarith)
              · exact p2Fail (k + 2) [(31, 2 * k - 4), (-1, v - 1)]
                  (heq := by dsimp [p2Sum]; linarith)
          · exact p2Fail (n + 2) [(1, v - 1), (1, 2 * n), (-1, 2 * k + 1), (1, k + 2), (1, k)]
              (heq := by dsimp [p2Sum]; linarith)
    · by_cases hkn2 : n + 2 ≤ k
      · exact p2Fail (n + 1) [(1, v - 1), (1, a + n - 1), (-1, a), (-1, 2 * k + 1), (1, k + 2),
          (1, k)] (heq := by dsimp [p2Sum]; linarith)
      · have hk_eq : k = n + 1 := (by omega); have ha_eq : a = k + 1 := (by omega)
        rw [ha_eq, show k + 1 + n - 1 = 2 * k - 1 by omega,
          show (2 : ℤ) ^ (n + 1) = 2 ^ k by rw [hk_eq]] at heq
        have h2k : (2 : ℤ) ^ (2 * k + 1) = 4 * 2 ^ (2 * k - 1) := by
          rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
        have hk2 : (2 : ℤ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
        exact threePowFail k v (by omega) (by omega) (by linarith)
private lemma two_pow_geval3_2_false {k v n a : ℕ} (hk1 : 1 ≤ k) (hn2 : 2 ≤ n) (hkv : k + 2 ≤ v)
    (hdvd : n ∣ v) (hvn : n < v) (heq : (2 : ℤ) ^ (2 * k + 1) - 2 ^ (k + 2) - 2 ^ k + 2 =
      2 ^ (v - 1) + 2 ^ (a + n - 1) - 2 ^ a - 2 ^ n) : False := by
  have h2nv := two_mul_le_of_dvd_of_lt hdvd hvn
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
  · rw [pow_zero, zero_add] at heq
    exact p2Fail 0 [(1, v - 1), (1, n - 1), (-1, n), (-1, 2 * k + 1), (1, k + 2), (1, k), (-1, 1)]
      (heq := by dsimp [p2Sum]; linarith [show (2 : ℤ) ^ 0 = 1 by norm_num,
        show (2 : ℤ) ^ 1 = 2 by norm_num])
  · by_cases hboth : 2 ≤ a ∧ 2 ≤ k
    · exact p2Fail 1 [(1, v - 1), (1, a + n - 1), (-1, a), (-1, n), (-1, 2 * k + 1), (1, k + 2),
        (1, k)] (heq := by dsimp [p2Sum]; linarith [show (2 : ℤ) ^ 1 = 2 by norm_num])
    · rcases (by omega : a = 1 ∨ k = 1) with rfl | rfl
      · rw [pow_one, show 1 + n - 1 = n by omega] at heq
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega : 3 ≤ v - 1)
          norm_num at heq this; linarith
        · by_cases hk2_eq : k = 2
          · rw [hk2_eq] at heq; norm_num at heq
            have hv5 : v = 5 := by
              have h16 : 2 ^ (v - 1) = 2 ^ 4 := by
                exact_mod_cast (by linarith : (2 : ℤ) ^ (v - 1) = 2 ^ 4)
              have := Nat.pow_right_injective (by decide : 2 ≤ 2) h16; omega
            rw [hv5] at hdvd; have := Nat.le_of_dvd (by decide) hdvd
            rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl <;>
              exact absurd hdvd (by decide)
          · exact p2Fail 2 [(1, v - 1), (-1, 2 * k + 1), (1, k + 2), (1, k)]
              (heq := by dsimp [p2Sum]; linarith [show (2 : ℤ) ^ 2 = 4 by norm_num])
      · norm_num at heq
        have h1 : (2 : ℤ) ^ n ≤ 2 ^ (v - 1) := pow_le_pow_right₀ (by decide) (by omega)
        have h2 : (2 : ℤ) ^ a < 2 ^ (a + n - 1) :=
          pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) (by omega)
        linarith
private lemma geval3_eq {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hk1 : 1 ≤ k) (hn1 : 1 ≤ n) (hnv : n < finrank K W)
    (hlam2 : lam₂ = 1) (hq2 : Fintype.card K = 2) :
    (2 : ℤ) ^ (2 * k + 1) - 2 ^ (k + 2) - 2 ^ k + 3 =
      (lam₁ : ℤ) * (2 ^ (n - 1) - 1) + 2 ^ (finrank K W - 1) - 2 ^ (n - 1) := by
  let v := finrank K W
  have h21 (m : ℕ) : qBinom 2 m 1 = 2 ^ m - 1 := by simpa using qBinom_one_right_mul_sub_one 2 m
  have hpar := h.param_eq_sub (by omega : 1 ≤ v); rw [hq2, hlam2, one_mul, h21, h21, h21] at hpar
  have hz : ((2 ^ (k + 1) - 2 : ℕ) : ℤ) ^ 2 = ((2 ^ (k + 1) - 2 : ℕ) : ℤ) + (lam₁ : ℤ) *
      ((2 ^ n - 2 : ℕ) : ℤ) + ((2 ^ v - 1 - (2 ^ n - 1) : ℕ) : ℤ) := by exact_mod_cast hpar
  have hpow {a b : ℕ} (hm : a ≤ b) : (2 ^ a : ℕ) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hm
  rw [Nat.cast_sub (by have := hpow (by omega : 1 ≤ k + 1); omega),
    Nat.cast_sub (by have := hpow hn1; omega),
    Nat.cast_sub (Nat.sub_le_sub_right (hpow hnv.le) 1),
    Nat.cast_sub (Nat.one_le_pow v 2 (by decide)),
    Nat.cast_sub (Nat.one_le_pow n 2 (by decide))] at hz; push_cast at hz
  have hsq : ((2 : ℤ) ^ (k + 1) - 2) ^ 2 - (2 ^ (k + 1) - 2) = 2 * (2 ^ (2 * k + 1) -
      2 ^ (k + 2) - 2 ^ k + 3) := by
    rw [show 2 * k + 1 = (k + 1) + k by omega, show k + 2 = (k + 1) + 1 by omega,
      pow_add, pow_succ', pow_succ']; ring
  have hp4 : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hp5 : (2 : ℤ) ^ v = 2 * 2 ^ (v - 1) := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
  have hlam : (lam₁ : ℤ) * (2 ^ n - 2) = 2 * ((lam₁ : ℤ) * (2 ^ (n - 1) - 1)) := by rw [hp4]; ring
  linarith
private lemma classification_case_lam2_one_card_two {E S : Set (Submodule K W)}
    {k lam₁ lam₂ n : ℕ} (h : IsQDDGWith E S k lam₁ lam₂ n) (hn2 : 2 ≤ n) (hnv : n < finrank K W)
    (hlam2 : lam₂ = 1) (hq2 : Fintype.card K = 2) :
    E = emptyGraph K W ∨ E = completeGraph K W := by
  let v := finrank K W; have hkv : k + 1 ≤ v := h.isRegular.le_finrank (by omega)
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl (emptyGraph_of_zero_le_finrank_nhd h.isRegular)
  by_cases hkv_top : k + 1 = v
  · exact Or.inr (completeGraph_of_nhdSubspace_eq_top h.isRegular fun X ↦
      Submodule.eq_top_of_finrank_eq (by rw [h.isRegular.finrank_nhdSubspace, hkv_top]))
  exfalso; have : Finite W := Module.finite_of_finite K
  have hk1 : 1 ≤ k := (by omega); have hk2v : k + 2 ≤ v := (by omega)
  have h21 (m : ℕ) : qBinom 2 m 1 = 2 ^ m - 1 := by simpa using qBinom_one_right_mul_sub_one 2 m
  have hgeval3 := geval3_eq h hk1 h.one_le hnv hlam2 hq2
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W); let X₀ := lineVertex K hw₀
  let G := (spreadClass h.isSpread X₀).1; have hGS := spreadClass_val_mem h.isSpread X₀
  have hdimG := h.isSpread.1.1 G hGS
  obtain ⟨X₁U, X₂U, hneU⟩ := exists_pair_ne_vertex_of_two_le (K := K) (W := G) (by omega)
  let X₁ := mapSubVertex G X₁U; let X₂ := mapSubVertex G X₂U
  have hne12 : X₁ ≠ X₂ := mapSubVertex_inj.ne hneU
  have hX₁G : X₁.1 ≤ G := Submodule.map_subtype_le G _
  have hX₂G : X₂.1 ≤ G := Submodule.map_subtype_le G _
  have hdvd := h.isSpread.dvd_finrank h.one_le
  have han (a : ℕ) : (2 : ℤ) ^ a * (2 ^ (n - 1) - 1) = 2 ^ (a + n - 1) - 2 ^ a := by
    rw [mul_sub, mul_one, ← pow_add, show a + (n - 1) = a + n - 1 by omega]
  rcases h.same_spread_trichotomy with hsame | hnone_or_one
  · have hle_nhd {X : Vertex K W} (hXG : X.1 ≤ G) : G ≤ h.isRegular.nhdSubspace X := by
      intro y hy; by_cases hy0 : y = 0; · exact hy0 ▸ Submodule.zero_mem _
      let Y := lineVertex K hy0
      have hyY : y ∈ Y.1 := coe_lineVertex (K := K) hy0 ▸ Submodule.mem_span_singleton_self y
      have hYG : Y.1 ≤ G := by rwa [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]
      by_cases hXY : X = Y
      · exact h.isRegular.le_nhdSubspace_self X (hXY ▸ hyY)
      · exact (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mp (hsame G hGS hXY hXG hYG)).2 hyY
    let a := finrank K ↥(h.isRegular.nhdSubspace X₁ ⊓ h.isRegular.nhdSubspace X₂)
    have hna : n ≤ a := hdimG ▸ Submodule.finrank_mono (le_inf (hle_nhd hX₁G) (hle_nhd hX₂G))
    have hak : a ≤ k + 1 := (Submodule.finrank_mono
      (inf_le_left : h.isRegular.nhdSubspace X₁ ⊓ _ ≤ _)).trans_eq
      (h.isRegular.finrank_nhdSubspace X₁)
    have hlam1_eq : lam₁ = 2 ^ a - 3 := by
      have h1 := h.same_spread hne12 hGS hX₁G hX₂G
      have h2 := h.isRegular.ncard_commonNeighbors_of_adj (hsame G hGS hne12 hX₁G hX₂G)
      rw [h1, hq2, h21] at h2; omega
    have hnk : n ≤ k := by
      by_contra hlt
      have hnhd_eq {X : Vertex K W} (hXG : X.1 ≤ G) : h.isRegular.nhdSubspace X = G :=
        (Submodule.eq_of_le_of_finrank_eq (hle_nhd hXG)
          (by rw [hdimG, h.isRegular.finrank_nhdSubspace]; omega)).symm
      obtain ⟨w₁, hw₁G⟩ := exists_not_mem_of_ne_top G fun ht ↦ by
        rw [ht, finrank_top] at hdimG; omega
      have hw₁0 : w₁ ≠ 0 := fun h0 ↦ hw₁G (h0 ▸ G.zero_mem)
      let Y := lineVertex K hw₁0
      have hw₁Y : w₁ ∈ Y.1 := coe_lineVertex (K := K) hw₁0 ▸ Submodule.mem_span_singleton_self w₁
      have hdiff : ¬ ∃ G' ∈ S, X₀.1 ≤ G' ∧ Y.1 ≤ G' := fun ⟨G', hG'S, hXG', hYG'⟩ ↦ hw₁G
        ((mem_spread_eq_of_le h.isSpread hG'S hXG' ▸ hYG') hw₁Y)
      have hXY : X₀ ≠ Y := fun hEq ↦ hw₁G (le_spreadClass h.isSpread X₀ (hEq ▸ hw₁Y))
      have hc1 := h.diff_spread hXY hdiff; rw [hlam2] at hc1
      obtain ⟨Z, hZ⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hc1]; decide : 0 < _)
      have hZG : Z.1 ≤ G := (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mp
        (simpleGraph_adj.mp hZ.1)).2.trans (hnhd_eq (le_spreadClass h.isSpread X₀)).le
      have hZY := (h.isRegular.adj_iff_ne_and_le_nhdSubspace.mp (simpleGraph_adj.mp hZ.2).symm).2
      rw [hnhd_eq hZG] at hZY; exact hw₁G (hZY hw₁Y)
    have h3a : 3 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ a); omega
    rw [hlam1_eq, Nat.cast_sub h3a] at hgeval3; push_cast at hgeval3
    have hn1 : (2 : ℤ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
    exact two_pow_geval3_1_false hn2 hnk hk2v hna hak hdvd hnv
      (by linarith [han a, show ((2 : ℤ) ^ a - 3) * (2 ^ (n - 1) - 1) =
        2 ^ (a + n - 1) - 2 ^ a - 3 * 2 ^ (n - 1) + 3 by linarith [han a]])
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, lam₁ = 2 ^ a - 1 := by
      rcases hnone_or_one with hnone | ⟨hlam1, _⟩
      · have h1 := h.same_spread hne12 hGS hX₁G hX₂G
        have h2 := h.isRegular.ncard_commonNeighbors_of_not_adj
          hne12 (hnone G hGS hne12 hX₁G hX₂G)
        exact ⟨_, by rw [← h1, h2, hq2, h21]⟩
      · exact ⟨1, by rw [hlam1]; decide⟩
    rw [ha, Nat.cast_sub (Nat.one_le_pow a 2 (by decide))] at hgeval3; push_cast at hgeval3
    have hn2p : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    exact two_pow_geval3_2_false (a := a) hk1 hn2 hk2v hdvd hnv
      (by linarith [han a, show ((2 : ℤ) ^ a - 1) * (2 ^ (n - 1) - 1) =
        2 ^ (a + n - 1) - 2 ^ a - 2 ^ (n - 1) + 1 by linarith [han a]])
/-- **Classification theorem for $q$-DDGs (`lines 363–418`)**: any $q$-DDG with respect to an
$n$-spread `S` satisfying `2 ≤ n < dim_K W` is empty, complete, or `spreadCompleteUnion S`. -/
theorem IsQDDGWith.classification {E S : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDGWith E S k lam₁ lam₂ n) (hn2 : 2 ≤ n) (hnv : n < finrank K W) :
    E = emptyGraph K W ∨ E = completeGraph K W ∨ E = spreadCompleteUnion S := by
  rcases h.diff_spread_trichotomy with hall | hnone | ⟨hlam2, hq2⟩
  · exact Or.inr (Or.inl (classification_case_all_diff_adj h hnv hall))
  · exact (classification_case_none_diff_adj h hn2 hnone).elim Or.inl (Or.inr ∘ Or.inr)
  · exact (classification_case_lam2_one_card_two h hn2 hnv hlam2 hq2).elim
      Or.inl (Or.inr ∘ Or.inl)
/-- Existential form of the $q$-DDG classification theorem (`lines 363–418`). -/
theorem IsQDDG.classification {E : Set (Submodule K W)} {k lam₁ lam₂ n : ℕ}
    (h : IsQDDG E k lam₁ lam₂ n) (hn2 : 2 ≤ n) (hnv : n < finrank K W) :
    E = emptyGraph K W ∨ E = completeGraph K W ∨
      ∃ S : Set (Submodule K W), IsSpread n S ∧ E = spreadCompleteUnion S := by
  obtain ⟨S, hS⟩ := h; exact (hS.classification hn2 hnv).elim Or.inl
    (fun r ↦ r.elim (Or.inr ∘ Or.inl) (fun hsp ↦ Or.inr (Or.inr ⟨S, hS.isSpread, hsp⟩)))
/-- Non-vacuity witness on $\mathbb{F}_2^4$ with $n = 2 < 4$: `spreadCompleteUnion S` is a genuine
nontrivial `(1, 1, 0, 2)` $2$-DDG. -/
theorem exists_isQDDGWith_spreadCompleteUnion_zmod_two_fin_four :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      IsQDDGWith (spreadCompleteUnion S) S 1 1 0 2 ∧
        spreadCompleteUnion S ≠ emptyGraph (ZMod 2) (Fin 4 → ZMod 2) ∧
        spreadCompleteUnion S ≠ completeGraph (ZMod 2) (Fin 4 → ZMod 2) := by
  have hdiv : 2 ∣ finrank (ZMod 2) (Fin 4 → ZMod 2) := by rw [Module.finrank_fin_fun]; decide
  obtain ⟨S, hS⟩ := exists_isSpread_of_dvd (K := ZMod 2) (W := Fin 4 → ZMod 2) (by decide) hdiv
  have hq : IsQDDGWith (spreadCompleteUnion S) S 1 1 0 2 := by
    simpa [ZMod.card, qBinom_two_one_nat] using isQDDGWith_spreadCompleteUnion (by decide : 1 ≤
      2) hS
  have hX : Nonempty (Vertex (ZMod 2) (Fin 4 → ZMod 2)) :=
    ⟨lineVertex (ZMod 2) (by decide : (![(1 : ZMod 2), 0, 0, 0] : Fin 4 → ZMod 2) ≠ 0)⟩
  refine ⟨S, hq, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hreg := hq.isRegular; rw [heq] at hreg
    have := hreg.param_eq isRegular_emptyGraph hX; omega
  · have hreg := hq.isRegular; rw [heq] at hreg
    have hp := hreg.param_eq (isRegular_completeGraph
      (by rw [Module.finrank_fin_fun]; decide : 1 ≤ finrank (ZMod 2) (Fin 4 → ZMod 2))) hX
    rw [Module.finrank_fin_fun] at hp; omega
end Classification
end Papers.arxiv_2405_13230
