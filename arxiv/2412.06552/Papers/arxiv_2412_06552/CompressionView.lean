module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.SkewExtractor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Views, Rank Invariant, and Bounded-Bias Compression (`Algorithm 3`)

Formalization of Section 6.0 and the correctness half of Section 6.1 of `arXiv:2412.06552`:
three-valued partial views `p ∈ {0, ★, ?}^n` (`TriState`, `PartialView`), coordinate-restricted
rank (`coordRank`), the rank invariant (`lemma:rank_invariant`), the conditional partial fixing
distribution `ℛ_μ^x` (`condPartialFixing`), the bounded-bias compression algorithm
(`algorithm:compressed_bounded_bias`, `compressedBoundedTree`), and zero-error correctness
(`lemma:correctness_converted_alg`).

## Main definitions

* `TriState`, `PartialView`, `viewStar`, `viewZero`, `viewUnknown`, `viewNeZero`: `{0, ★, ?}`
  partial views and index sets `S(p, ★)`, `S(p, 0)`, `S(p, ?)`, `S(p, ≠ 0)`.
* `coordRank`, `RankInvariant`, `activeCoords`: coordinate-restricted rank and `D^{v, p}`.
* `condPartialFixing`: conditional partial fixing distribution `ℛ_μ^x`.
* `compressedBoundedTree`: `Algorithm 3` (`algorithm:compressed_bounded_bias`).

## Main results

* `rank_invariant`: preservation of `rank(Q_{S(p, ≠ 0)}) = rank(Q_{S(p, ★)}) = |S(p, ★)|`
  (`lemma:rank_invariant`).
* `joint_mu_condPartialFixing`: `(μ x) · (ℛ_μ^x ρ) = (ℛ_μ ρ) · (𝒰_ρ x)`.
* `correctness_converted_alg`: `Algorithm 3` computes `T` with zero error
  (`lemma:correctness_converted_alg`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-! ### Three-Valued Partial Views `{0, ★, ?}` and Coordinate-Restricted Rank -/

/-- Entry of a partial view `p ∈ {0, ★, ?}^n` maintained during compression. -/
inductive TriState : Type
  | zero
  | star
  | unknown
  deriving DecidableEq

instance : Fintype TriState where
  elems := {TriState.zero, TriState.star, TriState.unknown}
  complete v := by cases v <;> simp

/-- Partial view `p ∈ {0, ★, ?}^ι` of a partial fixing `ρ ∈ {0, ★}^ι`. -/
abbrev PartialView (ι : Type*) := ι → TriState

section CompressionCore

variable {ι β : Type*} [Fintype ι]

/-- Set `S(p, ★) = {j | p j = .star}`. -/
@[expose] def viewStar (p : PartialView ι) : Finset ι :=
  Finset.univ.filter fun j => p j = .star

theorem mem_viewStar {p : PartialView ι} {j : ι} : j ∈ viewStar p ↔ p j = .star := by
  simp [viewStar]

/-- Set `S(p, 0) = {j | p j = .zero}`. -/
@[expose] def viewZero (p : PartialView ι) : Finset ι :=
  Finset.univ.filter fun j => p j = .zero

theorem mem_viewZero {p : PartialView ι} {j : ι} : j ∈ viewZero p ↔ p j = .zero := by
  simp [viewZero]

/-- Set `S(p, ?) = {j | p j = .unknown}`. -/
@[expose] def viewUnknown (p : PartialView ι) : Finset ι :=
  Finset.univ.filter fun j => p j = .unknown

theorem mem_viewUnknown {p : PartialView ι} {j : ι} : j ∈ viewUnknown p ↔ p j = .unknown := by
  simp [viewUnknown]

/-- Set `S(p, ≠ 0) = {j | p j ≠ .zero} = S(p, ★) ∪ S(p, ?)`. -/
@[expose] def viewNeZero (p : PartialView ι) : Finset ι :=
  Finset.univ.filter fun j => p j ≠ .zero

theorem mem_viewNeZero {p : PartialView ι} {j : ι} : j ∈ viewNeZero p ↔ p j ≠ .zero := by
  simp [viewNeZero]

/-- Consistency `ρ ~ p` between a partial fixing `ρ ∈ {0, ★}^ι` and a view `p ∈ {0, ★, ?}^ι`. -/
@[expose] def FixingConsistent (ρ : PartialFixing ι) (p : PartialView ι) : Prop :=
  ∀ j : ι, (p j = .zero → ρ j = .zero) ∧ (p j = .star → ρ j = .star)

omit [Fintype ι] in
theorem fixingConsistent_iff {ρ : PartialFixing ι} {p : PartialView ι} :
    FixingConsistent ρ p ↔
      ∀ j : ι, (p j = .zero → ρ j = .zero) ∧ (p j = .star → ρ j = .star) :=
  Iff.rfl

/-- Set `S(ρ, ★) = {j | ρ j = .star}` of a partial fixing `ρ`. -/
@[expose] def fixingStarSet (ρ : PartialFixing ι) : Finset ι :=
  Finset.univ.filter fun j => ρ j = .star

theorem mem_fixingStarSet {ρ : PartialFixing ι} {j : ι} :
    j ∈ fixingStarSet ρ ↔ ρ j = .star := by
  simp [fixingStarSet]

/-- Linear projection zeroing coordinates outside `S : Finset ι`. -/
@[expose] def restrictCoords [DecidableEq ι] (S : Finset ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun a j := if j ∈ S then a j else 0
  map_add' a b := by ext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype ι] in
theorem restrictCoords_apply [DecidableEq ι] (S : Finset ι) (a : ι → ZMod 2) (j : ι) :
    restrictCoords S a j = if j ∈ S then a j else 0 :=
  rfl

/-- Subspace of vectors supported on `S : Finset ι`. -/
@[expose] def coordSubspace (S : Finset ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | ∀ j, j ∉ S → v j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha j hj := by simp [ha j hj]

omit [Fintype ι] in
private noncomputable def coordSubspaceEquiv (S : Finset ι) :
    coordSubspace S ≃ₗ[ZMod 2] (S → ZMod 2) :=
  let _ := Classical.propDecidable
  { toFun := fun v j => v.1 j.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun w => ⟨fun j => if h : j ∈ S then w ⟨j, h⟩ else 0, fun j hj => by simp [hj]⟩
    left_inv := fun v => by
      apply Subtype.ext; ext j
      by_cases hj : j ∈ S
      · simp [hj]
      · simp [hj, v.2 j hj]
    right_inv := fun w => by ext ⟨j, hj⟩; simp [hj] }

omit [Fintype ι] in
theorem finrank_coordSubspace (S : Finset ι) :
    Module.finrank (ZMod 2) (coordSubspace S) = S.card := by
  rw [(coordSubspaceEquiv S).finrank_eq, Module.finrank_pi_fintype, Module.finrank_self]
  simp

/-- Rank `rank(M_S)` of a subspace `M ≤ (ι → ZMod 2)` restricted to coordinates `S`. -/
@[expose] noncomputable def coordRank (S : Finset ι) (M : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  Module.finrank (ZMod 2) (Submodule.map (restrictCoords S) M)

omit [Fintype ι] in
theorem coordRank_eq_finrank [DecidableEq ι] (S : Finset ι)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) :
    coordRank S M = Module.finrank (ZMod 2) (Submodule.map (restrictCoords S) M) := by
  unfold coordRank
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    Module.finrank (ZMod 2) (Submodule.map (restrictCoords S) M)) (Subsingleton.elim _ _)

omit [Fintype ι] in
theorem coordRank_bot (S : Finset ι) :
    coordRank S (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = 0 := by
  classical
  rw [coordRank_eq_finrank, Submodule.map_bot, finrank_bot]

theorem coordRank_eq_finrank_maskByFixing (ρ : PartialFixing ι) (Q : Set (ι → ZMod 2)) :
    coordRank (fixingStarSet ρ) (Submodule.span (ZMod 2) Q) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) := by
  classical
  rw [coordRank_eq_finrank]
  have hmap : restrictCoords (fixingStarSet ρ) = maskByFixingLinear ρ := by
    ext a j
    simp [restrictCoords_apply, mem_fixingStarSet, maskByFixingLinear_apply, maskByFixing_apply]
  rw [hmap, Submodule.map_span]
  rfl

omit [Fintype ι] in
theorem coordRank_le_card (S : Finset ι) (M : Submodule (ZMod 2) (ι → ZMod 2)) :
    coordRank S M ≤ S.card := by
  classical
  rw [coordRank_eq_finrank, ← finrank_coordSubspace S]
  have hle : Submodule.map (restrictCoords S) M ≤ coordSubspace S := by
    rintro _ ⟨v, _, rfl⟩ j hj
    simp [restrictCoords, hj]
  have hfin : Module.Finite (ZMod 2) (coordSubspace S) :=
    Module.Finite.equiv (coordSubspaceEquiv S).symm
  exact Submodule.finrank_mono hle

omit [Fintype ι] in
theorem coordRank_mono_sub {S : Finset ι} {M₁ M₂ : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : M₁ ≤ M₂) : coordRank S M₁ ≤ coordRank S M₂ := by
  classical
  rw [coordRank_eq_finrank, coordRank_eq_finrank]
  have hle : Submodule.map (restrictCoords S) M₂ ≤ coordSubspace S := by
    rintro _ ⟨v, _, rfl⟩ j hj
    simp [restrictCoords, hj]
  have hfinC : Module.Finite (ZMod 2) (coordSubspace S) :=
    Module.Finite.equiv (coordSubspaceEquiv S).symm
  have : Module.Finite (ZMod 2) (Submodule.map (restrictCoords S) M₂) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Submodule.finrank_mono (Submodule.map_mono h)

omit [Fintype ι] in
theorem coordRank_mono_set {S T : Finset ι} (hST : S ⊆ T)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) : coordRank S M ≤ coordRank T M := by
  classical
  rw [coordRank_eq_finrank, coordRank_eq_finrank]
  have hcomp : Submodule.map (restrictCoords S) M =
      Submodule.map (restrictCoords S) (Submodule.map (restrictCoords T) M) := by
    rw [← Submodule.map_comp]
    congr 1
    ext v j
    simp only [LinearMap.comp_apply, restrictCoords, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hjS : j ∈ S
    · simp [hjS, hST hjS]
    · simp [hjS]
  rw [hcomp]
  have hle : Submodule.map (restrictCoords T) M ≤ coordSubspace T := by
    rintro _ ⟨v, _, rfl⟩ j hj
    simp [restrictCoords, hj]
  have hfinC : Module.Finite (ZMod 2) (coordSubspace T) :=
    Module.Finite.equiv (coordSubspaceEquiv T).symm
  have : Module.Finite (ZMod 2) (Submodule.map (restrictCoords T) M) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Submodule.finrank_map_le _ _

omit [Fintype ι] in
theorem coordRank_sup_singleton_le (S : Finset ι) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (a : ι → ZMod 2) :
    coordRank S (M ⊔ Submodule.span (ZMod 2) {a}) ≤ coordRank S M + 1 := by
  classical
  rw [coordRank_eq_finrank, coordRank_eq_finrank, Submodule.map_sup, Submodule.map_span,
    Set.image_singleton]
  have hleM : Submodule.map (restrictCoords S) M ≤ coordSubspace S := by
    rintro _ ⟨v, _, rfl⟩ j hj; simp [restrictCoords, hj]
  have hfinC : Module.Finite (ZMod 2) (coordSubspace S) :=
    Module.Finite.equiv (coordSubspaceEquiv S).symm
  have : Module.Finite (ZMod 2) (Submodule.map (restrictCoords S) M) :=
    Module.Finite.of_injective (Submodule.inclusion hleM) (Submodule.inclusion_injective hleM)
  have : Module.Finite (ZMod 2)
      (Submodule.span (ZMod 2) ({restrictCoords S a} : Set (ι → ZMod 2))) :=
    Module.Finite.span_of_finite (ZMod 2) (Set.finite_singleton _)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.map (restrictCoords S) M)
    (Submodule.span (ZMod 2) ({restrictCoords S a} : Set (ι → ZMod 2)))
  have h1 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ({restrictCoords S a} : Set (ι → ZMod 2))) ≤ 1 := by
    simpa using finrank_span_le_card (R := ZMod 2)
      ({restrictCoords S a} : Set (ι → ZMod 2))
  omega

omit [Fintype ι] in
theorem coordRank_insert_le [Finite ι] [DecidableEq ι] (S : Finset ι) (j : ι)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) :
    coordRank (insert j S) M ≤ coordRank S M + 1 := by
  classical
  rw [coordRank_eq_finrank, coordRank_eq_finrank]
  -- Consider `restrictCoords S` restricted to `N := Submodule.map (restrictCoords (insert j S)) M`
  set N := Submodule.map (restrictCoords (insert j S)) M
  let φ : N →ₗ[ZMod 2] (ι → ZMod 2) := (restrictCoords S).domRestrict N
  have hrange : LinearMap.range φ = Submodule.map (restrictCoords S) M := by
    ext v
    simp only [LinearMap.mem_range, φ, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_map, N]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨m, hm, ?_⟩
      ext k
      simp only [restrictCoords, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert]
      by_cases hkS : k ∈ S <;> simp [hkS]
    · rintro ⟨m, hm, rfl⟩
      refine ⟨restrictCoords (insert j S) m, ⟨m, hm, rfl⟩, ?_⟩
      ext k
      simp only [restrictCoords, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert]
      by_cases hkS : k ∈ S <;> simp [hkS]
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ 1 := by
    let ψ : LinearMap.ker φ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => v.1.1 j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ψ := by
      intro u v huv
      apply Subtype.ext; apply Subtype.ext; ext k
      have hu_ker : restrictCoords S u.1.1 = 0 := u.2
      have hv_ker : restrictCoords S v.1.1 = 0 := v.2
      obtain ⟨mu, _, hmu⟩ := u.1.2
      obtain ⟨mv, _, hmv⟩ := v.1.2
      by_cases hkj : k = j
      · subst hkj; exact huv
      · by_cases hkS : k ∈ S
        · have hu0 := congr_fun hu_ker k
          have hv0 := congr_fun hv_ker k
          simp only [restrictCoords, LinearMap.coe_mk, AddHom.coe_mk, hkS, ↓reduceIte,
            Pi.zero_apply] at hu0 hv0
          exact hu0.trans hv0.symm
        · rw [← hmu, ← hmv]
          simp [restrictCoords, hkj, hkS]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_self] using hle
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at hrn
  omega

omit [Fintype ι] in
/-- Key rank stability lemma: for `S ⊆ T`, `coordRank T M = coordRank S M` iff adding any single
coordinate `j ∈ T \ S` leaves `coordRank` unchanged. -/
theorem coordRank_eq_iff_forall_insert [Finite ι] [DecidableEq ι] {S T : Finset ι} (hST : S ⊆ T)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) :
    coordRank T M = coordRank S M ↔
      ∀ j ∈ T \ S, coordRank (insert j S) M = coordRank S M := by
  classical
  have hker_iff : ∀ {U : Finset ι}, S ⊆ U →
      (coordRank U M = coordRank S M ↔
        ∀ m ∈ M, (∀ i ∈ S, m i = 0) → ∀ j ∈ U, m j = 0) := by
    intro U hSU
    let fS : M →ₗ[ZMod 2] (ι → ZMod 2) := (restrictCoords S).domRestrict M
    let fU : M →ₗ[ZMod 2] (ι → ZMod 2) := (restrictCoords U).domRestrict M
    have hrS : LinearMap.range fS = Submodule.map (restrictCoords S) M :=
      LinearMap.range_domRestrict _ _
    have hrU : LinearMap.range fU = Submodule.map (restrictCoords U) M :=
      LinearMap.range_domRestrict _ _
    have hle_ker : LinearMap.ker fU ≤ LinearMap.ker fS := by
      intro m hm
      rw [LinearMap.mem_ker] at hm ⊢
      ext i
      by_cases hiS : i ∈ S
      · have := congr_fun hm i
        simpa [fU, fS, restrictCoords, hiS, hSU hiS] using this
      · simp [fS, restrictCoords, hiS]
    have hrnS := LinearMap.finrank_range_add_finrank_ker fS
    have hrnU := LinearMap.finrank_range_add_finrank_ker fU
    rw [hrS] at hrnS; rw [hrU] at hrnU
    have hker_eq : coordRank U M = coordRank S M ↔ LinearMap.ker fU = LinearMap.ker fS := by
      rw [coordRank_eq_finrank, coordRank_eq_finrank]
      constructor
      · intro heq
        exact Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)
      · intro hkeq
        rw [hkeq] at hrnU; omega
    rw [hker_eq]
    constructor
    · intro hkeq m hm hzero j hjU
      have hmS : (⟨m, hm⟩ : M) ∈ LinearMap.ker fS := by
        rw [LinearMap.mem_ker]; ext i
        by_cases hiS : i ∈ S
        · simp [fS, restrictCoords, hiS, hzero i hiS]
        · simp [fS, restrictCoords, hiS]
      have hmU : (⟨m, hm⟩ : M) ∈ LinearMap.ker fU := hkeq ▸ hmS
      have := congr_fun hmU j
      simpa [fU, restrictCoords, hjU] using this
    · intro hall
      apply le_antisymm hle_ker
      intro ⟨m, hm⟩ hmS
      rw [LinearMap.mem_ker] at hmS ⊢
      ext j
      by_cases hjU : j ∈ U
      · simp only [fU, LinearMap.domRestrict_apply, restrictCoords, LinearMap.coe_mk,
          AddHom.coe_mk, hjU, ↓reduceIte, Pi.zero_apply]
        refine hall m hm (fun i hiS => ?_) j hjU
        have := congr_fun hmS i
        simpa [fS, restrictCoords, hiS] using this
      · simp [fU, restrictCoords, hjU]
  rw [hker_iff hST]
  constructor
  · intro h j hj
    have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
    rw [hker_iff (Finset.subset_insert j S)]
    intro m hm hzero k hk
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · exact h m hm hzero k hjT
    · exact hzero k hkS
  · intro hall m hm hzero j hjT
    by_cases hjS : j ∈ S
    · exact hzero j hjS
    · have hstep := (hker_iff (Finset.subset_insert j S)).mp
        (hall j (Finset.mem_sdiff.mpr ⟨hjT, hjS⟩))
      exact hstep m hm hzero j (Finset.mem_insert_self j S)

omit [Fintype ι] in
/-- If `coordRank S (M ⊔ span {a}) = coordRank S M`, then `restrictCoords S a` lies in
`map (restrictCoords S) M`. -/
theorem restrictCoords_mem_of_coordRank_eq {S : Finset ι} {M : Submodule (ZMod 2) (ι → ZMod 2)}
    {a : ι → ZMod 2} (h : coordRank S (M ⊔ Submodule.span (ZMod 2) {a}) = coordRank S M) :
    ∃ u ∈ M, ∀ j ∈ S, u j = a j := by
  classical
  rw [coordRank_eq_finrank, coordRank_eq_finrank] at h
  have hle : Submodule.map (restrictCoords S) M ≤
      Submodule.map (restrictCoords S) (M ⊔ Submodule.span (ZMod 2) {a}) :=
    Submodule.map_mono le_sup_left
  have hleC : Submodule.map (restrictCoords S) (M ⊔ Submodule.span (ZMod 2) {a}) ≤
      coordSubspace S := by
    rintro _ ⟨v, _, rfl⟩ j hj; simp [restrictCoords, hj]
  have hfinC : Module.Finite (ZMod 2) (coordSubspace S) :=
    Module.Finite.equiv (coordSubspaceEquiv S).symm
  have : Module.Finite (ZMod 2)
      (Submodule.map (restrictCoords S) (M ⊔ Submodule.span (ZMod 2) {a})) :=
    Module.Finite.of_injective (Submodule.inclusion hleC) (Submodule.inclusion_injective hleC)
  have heq : Submodule.map (restrictCoords S) M =
      Submodule.map (restrictCoords S) (M ⊔ Submodule.span (ZMod 2) {a}) :=
    Submodule.eq_of_le_of_finrank_eq hle h.symm
  have ha_mem : restrictCoords S a ∈ Submodule.map (restrictCoords S) M := by
    rw [heq]
    exact Submodule.mem_map_of_mem (Submodule.mem_sup_right (Submodule.subset_span rfl))
  obtain ⟨u, huM, hua⟩ := Submodule.mem_map.mp ha_mem
  refine ⟨u, huM, fun j hj => ?_⟩
  have := congr_fun hua j
  simpa [restrictCoords, hj] using this

/-- The rank invariant of `lemma:rank_invariant`:
`rank(M_{S(p, ≠ 0)}) = rank(M_{S(p, ★)}) = |S(p, ★)|`. -/
@[expose] def RankInvariant (M : Submodule (ZMod 2) (ι → ZMod 2)) (p : PartialView ι) : Prop :=
  coordRank (viewNeZero p) M = coordRank (viewStar p) M ∧
    coordRank (viewStar p) M = (viewStar p).card

theorem rankInvariant_root :
    RankInvariant (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) (fun _ : ι => TriState.unknown) := by
  have hstar : viewStar (fun _ : ι => TriState.unknown) = ∅ := by
    ext j; simp [viewStar]
  rw [RankInvariant, coordRank_bot, coordRank_bot, hstar, Finset.card_empty]
  exact ⟨rfl, rfl⟩

/-- Active unknown coordinates `D^{v, p}` at node with query `a` and ancestor span `M`. -/
@[expose] noncomputable def activeCoords (M : Submodule (ZMod 2) (ι → ZMod 2)) (a : ι → ZMod 2)
    (p : PartialView ι) : Finset ι :=
  let _ : DecidableEq ι := Classical.decEq ι
  let M' := M ⊔ Submodule.span (ZMod 2) {a}
  Finset.univ.filter fun j =>
    p j = .unknown ∧ coordRank (insert j (viewStar p)) M' = coordRank (viewStar p) M' + 1

theorem mem_activeCoords [DecidableEq ι] {M : Submodule (ZMod 2) (ι → ZMod 2)}
    {a : ι → ZMod 2} {p : PartialView ι} {j : ι} :
    j ∈ activeCoords M a p ↔
      p j = .unknown ∧
        coordRank (insert j (viewStar p)) (M ⊔ Submodule.span (ZMod 2) {a}) =
          coordRank (viewStar p) (M ⊔ Submodule.span (ZMod 2) {a}) + 1 := by
  unfold activeCoords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Eq.to_iff (congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    p j = .unknown ∧
      coordRank (insert j (viewStar p)) (M ⊔ Submodule.span (ZMod 2) {a}) =
        coordRank (viewStar p) (M ⊔ Submodule.span (ZMod 2) {a}) + 1)
    (Subsingleton.elim _ _))

theorem activeCoords_subset_unknown (M : Submodule (ZMod 2) (ι → ZMod 2)) (a : ι → ZMod 2)
    (p : PartialView ι) : activeCoords M a p ⊆ viewUnknown p := by
  classical
  intro j hj
  simp [mem_viewUnknown, (mem_activeCoords.mp hj).1]

/-- **Lemma (`lemma:rank_invariant`)**: All three transitions of `Algorithm 3` preserve
`RankInvariant`:
1. `D = ∅` with `p' = p`;
2. all `j ∈ D` set to `0` (`p' j = 0` for `j ∈ D`);
3. some prefix of `D` set to `0` and one `j* ∈ D` set to `★`. -/
theorem rank_invariant [DecidableEq ι] {M : Submodule (ZMod 2) (ι → ZMod 2)} {a : ι → ZMod 2}
    {p : PartialView ι} (hinv : RankInvariant M p) :
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := activeCoords M a p
    (D = ∅ → RankInvariant M' p ∧ coordRank (viewNeZero p) M' = coordRank (viewNeZero p) M) ∧
    (∀ p' : PartialView ι,
      viewStar p' = viewStar p →
      viewNeZero p' = viewNeZero p \ D →
      RankInvariant M' p') ∧
    (∀ (j_star : ι) (p' : PartialView ι),
      j_star ∈ D →
      viewStar p' = insert j_star (viewStar p) →
      viewNeZero p' ⊆ viewNeZero p →
      RankInvariant M' p') := by
  classical
  set M' := M ⊔ Submodule.span (ZMod 2) {a}
  set D := activeCoords M a p
  have hstar_M' : coordRank (viewStar p) M' = (viewStar p).card := by
    have h1 : (viewStar p).card ≤ coordRank (viewStar p) M' :=
      hinv.2 ▸ coordRank_mono_sub le_sup_left
    have h2 : coordRank (viewStar p) M' ≤ (viewStar p).card := coordRank_le_card _ _
    omega
  have hstar_sub_ne0 : viewStar p ⊆ viewNeZero p := fun j hj => by
    simp only [viewStar, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [viewNeZero, hj]
  have hnot_in_D : ∀ j ∈ viewNeZero p \ viewStar p, j ∉ D →
      coordRank (insert j (viewStar p)) M' = coordRank (viewStar p) M' := by
    intro j hj hjD
    have hj_unk : p j = .unknown := by
      have hne0 : p j ≠ .zero := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      have hnes : p j ≠ .star := fun hs =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      cases h : p j <;> simp_all
    have h1 : coordRank (viewStar p) M' ≤ coordRank (insert j (viewStar p)) M' :=
      coordRank_mono_set (Finset.subset_insert j _) M'
    have h2 : coordRank (insert j (viewStar p)) M' ≤ coordRank (viewStar p) M' + 1 :=
      coordRank_insert_le _ _ _
    have hne : coordRank (insert j (viewStar p)) M' ≠ coordRank (viewStar p) M' + 1 := fun heq =>
      hjD (mem_activeCoords.mpr ⟨hj_unk, heq⟩)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hD0
    have hne0_eq : coordRank (viewNeZero p) M' = coordRank (viewStar p) M' := by
      rw [coordRank_eq_iff_forall_insert hstar_sub_ne0 M']
      intro j hj
      exact hnot_in_D j hj (by simp [hD0])
    exact ⟨⟨hne0_eq, hstar_M'⟩, by rw [hne0_eq, hstar_M', ← hinv.2, ← hinv.1]⟩
  · intro p' hstar' hne0'
    have hsub : viewStar p' ⊆ viewNeZero p' := by
      rw [hstar', hne0']
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨hstar_sub_ne0 hj, fun hjD => ?_⟩
      have hunk := (Finset.mem_filter.mp (activeCoords_subset_unknown M a p hjD)).2
      have hst := (Finset.mem_filter.mp hj).2
      rw [hunk] at hst; exact TriState.noConfusion hst
    have hne0_eq : coordRank (viewNeZero p') M' = coordRank (viewStar p') M' := by
      rw [coordRank_eq_iff_forall_insert hsub M']
      intro j hj
      rw [hstar'] at hj ⊢
      rw [hne0'] at hj
      have hj1 := (Finset.mem_sdiff.mp hj).1
      have hj2 := (Finset.mem_sdiff.mp hj).2
      exact hnot_in_D j (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj1).1, hj2⟩)
        (Finset.mem_sdiff.mp hj1).2
    exact ⟨hne0_eq, by rw [hstar', hstar_M']⟩
  · intro j_star p' hjD hstar' hne0_sub
    have hj_unk : p j_star = .unknown := (mem_activeCoords.mp hjD).1
    have hj_not_star : j_star ∉ viewStar p := fun hs => by
      have := (Finset.mem_filter.mp hs).2; rw [hj_unk] at this; exact TriState.noConfusion this
    have hj_inc : coordRank (insert j_star (viewStar p)) M' = coordRank (viewStar p) M' + 1 :=
      (mem_activeCoords.mp hjD).2
    have hcard' : (viewStar p').card = (viewStar p).card + 1 := by
      rw [hstar', Finset.card_insert_of_notMem hj_not_star]
    have hstar_rk : coordRank (viewStar p') M' = (viewStar p').card := by
      calc coordRank (viewStar p') M'
        = coordRank (insert j_star (viewStar p)) M' := by rw [hstar']
      _ = (viewStar p).card + 1 := by rw [hj_inc, hstar_M']
      _ = (viewStar p').card := hcard'.symm
    have hsub : viewStar p' ⊆ viewNeZero p' := fun j hj => by
      simp only [viewStar, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [viewNeZero, hj]
    have hlow : coordRank (viewStar p') M' ≤ coordRank (viewNeZero p') M' :=
      coordRank_mono_set hsub M'
    have hhigh : coordRank (viewNeZero p') M' ≤ (viewStar p').card := by
      calc
        coordRank (viewNeZero p') M' ≤ coordRank (viewNeZero p) M' :=
          coordRank_mono_set hne0_sub M'
        _ ≤ coordRank (viewNeZero p) M + 1 := coordRank_sup_singleton_le _ _ _
        _ = (viewStar p).card + 1 := by rw [hinv.1, hinv.2]
        _ = (viewStar p').card := hcard'.symm
    exact ⟨by omega, hstar_rk⟩

/-- Bijection lemma for `claim:cX_equiv`: under `RankInvariant M p`, if `A` has direction
`orthSub M` and contains at least one point `x₀` vanishing on `viewZero p`, then the restriction
to `viewUnknown p` is a bijection from `{x ∈ A | ∀ j ∈ viewZero p, x j = 0}` onto
`viewUnknown p → ZMod 2`. -/
theorem equiv_unknown_of_rankInvariant {M : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} {p : PartialView ι}
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hne : ∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0) :
    Function.Bijective
      (fun x : {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0} =>
        fun j : viewUnknown p => x.1 j.1) := by
  classical
  have hstar_full : Submodule.map (restrictCoords (viewStar p)) M = coordSubspace (viewStar p) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨m, _, rfl⟩ j hj; simp [restrictCoords, hj]
    · rw [finrank_coordSubspace]; exact hinv.2
  -- Step 1: Injectivity — any `d ∈ orthSub M ⊓ coordSubspace (viewStar p)` is `0`.
  have hker0 : ∀ d : ι → ZMod 2, d ∈ orthSub M → d ∈ coordSubspace (viewStar p) → d = 0 := by
    intro d hdM hdS
    ext j
    by_cases hj : j ∈ viewStar p
    · have he : Pi.single j (1 : ZMod 2) ∈ coordSubspace (viewStar p) := fun k hk => by
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [Pi.single_eq_of_ne hkj]
      rw [← hstar_full] at he
      obtain ⟨m, hmM, hm_eq⟩ := Submodule.mem_map.mp he
      have hdot : dotProduct d m = 0 := hdM m hmM
      have hdot_eq : dotProduct d m = dotProduct d (restrictCoords (viewStar p) m) := by
        simp only [dotProduct, restrictCoords, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ viewStar p
        · simp [hk]
        · simp [hk, hdS k hk]
      rw [hdot_eq, hm_eq, dotProduct_single, mul_one] at hdot
      exact hdot
    · exact hdS j hj
  constructor
  · intro x₁ x₂ hEq
    apply Subtype.ext
    have hdM : x₁.1 - x₂.1 ∈ orthSub M := by
      rw [← hdir]; exact AffineSubspace.vsub_mem_direction x₁.2.1 x₂.2.1
    have hdS : x₁.1 - x₂.1 ∈ coordSubspace (viewStar p) := by
      intro j hj
      simp only [Pi.sub_apply]
      cases hp : p j
      · rw [x₁.2.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩),
          x₂.2.2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩), sub_self]
      · exact (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).elim
      · have h := congr_fun hEq ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        dsimp only at h
        rw [h, sub_self]
    exact sub_eq_zero.mp (hker0 (x₁.1 - x₂.1) hdM hdS)
  · -- Step 2: Surjectivity — `Ψ_star` and `Ψ_ne0` have the same range in `M →ₗ ZMod 2`!
    obtain ⟨x₀, hx₀A, hx₀z⟩ := hne
    let Ψ : coordSubspace (viewNeZero p) →ₗ[ZMod 2] (M →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun v =>
          { toFun := fun m => dotProduct m.1 v.1
            map_add' := fun m₁ m₂ => add_dotProduct m₁.1 m₂.1 v.1
            map_smul' := fun c m => by simp [smul_dotProduct] }
        map_add' := fun u v => by ext m; exact dotProduct_add m.1 u.1 v.1
        map_smul' := fun c v => by ext m; simp [dotProduct_smul] }
    let Ψstar : coordSubspace (viewStar p) →ₗ[ZMod 2] (M →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun v =>
          { toFun := fun m => dotProduct m.1 v.1
            map_add' := fun m₁ m₂ => add_dotProduct m₁.1 m₂.1 v.1
            map_smul' := fun c m => by simp [smul_dotProduct] }
        map_add' := fun u v => by ext m; exact dotProduct_add m.1 u.1 v.1
        map_smul' := fun c v => by ext m; simp [dotProduct_smul] }
    have hrange_sub : LinearMap.range Ψstar ≤ LinearMap.range Ψ := by
      rintro _ ⟨v, rfl⟩
      refine ⟨⟨v.1, fun j hj => v.2 j fun hst => hj ?_⟩, rfl⟩
      have hp := (Finset.mem_filter.mp hst).2
      simp [viewNeZero, hp]
    have hstar_inj : Function.Injective Ψstar := by
      intro u v huv
      apply Subtype.ext
      have hdM : u.1 - v.1 ∈ orthSub M := by
        intro m hm
        have h := congr_arg (fun f => f ⟨m, hm⟩) huv
        change dotProduct m u.1 = dotProduct m v.1 at h
        rw [dotProduct_comm, dotProduct_sub, h, sub_self]
      have hdS : u.1 - v.1 ∈ coordSubspace (viewStar p) := (coordSubspace _).sub_mem u.2 v.2
      exact sub_eq_zero.mp (hker0 (u.1 - v.1) hdM hdS)
    have hdim_star : Module.finrank (ZMod 2) (LinearMap.range Ψstar) = (viewStar p).card := by
      rw [LinearMap.finrank_range_of_inj hstar_inj, finrank_coordSubspace]
    -- Bound `finrank (range Ψ) ≤ coordRank (viewNeZero p) M = (viewStar p).card`
    have hdim_ne0 : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤ (viewStar p).card := by
      let R : M →ₗ[ZMod 2] ↥(Submodule.map (restrictCoords (viewNeZero p)) M) :=
        (restrictCoords (viewNeZero p)).restrict fun m hm => Submodule.mem_map_of_mem hm
      let dualMap :
          (↥(Submodule.map (restrictCoords (viewNeZero p)) M) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2]
            (M →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp R
          map_add' := fun _ _ => by ext _; rfl
          map_smul' := fun _ _ => by ext _; rfl }
      have hle_dual : LinearMap.range Ψ ≤ LinearMap.range dualMap := by
        rintro _ ⟨v, rfl⟩
        refine ⟨{ toFun := fun w => dotProduct w.1 v.1
                  map_add' := fun w₁ w₂ => add_dotProduct w₁.1 w₂.1 v.1
                  map_smul' := fun c w => by simp [smul_dotProduct] }, ?_⟩
        ext ⟨m, hm⟩
        change dotProduct (restrictCoords (viewNeZero p) m) v.1 = dotProduct m v.1
        simp only [dotProduct, restrictCoords, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ viewNeZero p
        · simp [hj]
        · simp [hj, v.2 j hj]
      calc
        Module.finrank (ZMod 2) (LinearMap.range Ψ)
          ≤ Module.finrank (ZMod 2) (LinearMap.range dualMap) := Submodule.finrank_mono hle_dual
        _ ≤ Module.finrank (ZMod 2)
              (↥(Submodule.map (restrictCoords (viewNeZero p)) M) →ₗ[ZMod 2] ZMod 2) :=
            LinearMap.finrank_range_le dualMap
        _ = coordRank (viewNeZero p) M := by
            rw [coordRank_eq_finrank]; exact Subspace.dual_finrank_eq
        _ = (viewStar p).card := hinv.1.trans hinv.2
    have hrange_eq : LinearMap.range Ψstar = LinearMap.range Ψ :=
      Submodule.eq_of_le_of_finrank_eq hrange_sub (by
        have := Submodule.finrank_mono hrange_sub; omega)
    intro w
    let v_unk : coordSubspace (viewNeZero p) :=
      ⟨fun j => if h : j ∈ viewUnknown p then w ⟨j, h⟩ - x₀ j else 0, fun j hj => by
        have hnu : j ∉ viewUnknown p := fun hu =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hu).2; simp [this]⟩)
        simp [hnu]⟩
    have hmem : Ψ v_unk ∈ LinearMap.range Ψstar := hrange_eq ▸ ⟨v_unk, rfl⟩
    obtain ⟨v_star, hv_star⟩ := hmem
    let x : ι → ZMod 2 := (v_star.1 + v_unk.1) + x₀
    have hx_dir : v_star.1 + v_unk.1 ∈ A.direction := by
      rw [hdir]
      intro m hm
      have h := congr_arg (fun f => f ⟨m, hm⟩) hv_star
      change dotProduct m v_star.1 = dotProduct m v_unk.1 at h
      rw [dotProduct_comm, dotProduct_add, h]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one (dotProduct m v_unk.1) with h0 | h1
      · simp [h0]
      · simp [h1, h11]
    have hxA : x ∈ A := AffineSubspace.vadd_mem_of_mem_direction hx_dir hx₀A
    have hxz : ∀ j ∈ viewZero p, x j = 0 := fun j hj => by
      have hp0 : p j = .zero := (Finset.mem_filter.mp hj).2
      have hns : j ∉ viewStar p := fun hs => by
        have := (Finset.mem_filter.mp hs).2; rw [hp0] at this; exact TriState.noConfusion this
      have hne0 : j ∉ viewNeZero p := fun h => (Finset.mem_filter.mp h).2 hp0
      simp only [x, Pi.add_apply, v_star.2 j hns, v_unk.2 j hne0, hx₀z j hj, add_zero]
    refine ⟨⟨x, hxA, hxz⟩, ?_⟩
    ext ⟨j, hj⟩
    have hp_unk : p j = .unknown := (Finset.mem_filter.mp hj).2
    have hns : j ∉ viewStar p := fun hs => by
      have := (Finset.mem_filter.mp hs).2; rw [hp_unk] at this; exact TriState.noConfusion this
    simp only [x, Pi.add_apply, v_star.2 j hns, zero_add, v_unk, hj, ↓reduceDIte, sub_add_cancel]

/-! ### Conditional Partial Fixing `ℛ_μ^x` and Alternative View of `sq(T, μ)` -/

/-- Probability `δ_j / (2 - δ_j) ∈ [0, 1]` that `ρ_j = ★` given `x_j = 0` under `ℛ_μ^x`. -/
@[expose] noncomputable def condStarProb (μ : PMF (ι → ZMod 2)) (j : ι) : ℝ :=
  coordDelta μ j / (2 - coordDelta μ j)

omit [Fintype ι] in
theorem condStarProb_eq (μ : PMF (ι → ZMod 2)) (j : ι) :
    condStarProb μ j = coordDelta μ j / (2 - coordDelta μ j) :=
  rfl

omit [Fintype ι] in
theorem condStarProb_nonneg (μ : PMF (ι → ZMod 2)) (j : ι) : 0 ≤ condStarProb μ j := by
  have h0 := coordDelta_nonneg μ j
  have h1 := coordDelta_le_one μ j
  exact div_nonneg h0 (by linarith)

omit [Fintype ι] in
theorem condStarProb_le_one (μ : PMF (ι → ZMod 2)) (j : ι) : condStarProb μ j ≤ 1 := by
  have h1 := coordDelta_le_one μ j
  rw [condStarProb, div_le_one (by linarith)]
  linarith

/-- Conditional partial fixing distribution `ℛ_μ^x` over `{0, ★}^ι`
(`equation:distribution_R_x`). -/
noncomputable def condPartialFixing (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2) :
    PMF (PartialFixing ι) :=
  PMF.pi fun j =>
    if x j = 1 then PMF.pure FixingVal.star
    else (bernoulliZMod2 ⟨condStarProb μ j, condStarProb_nonneg μ j⟩
      (by exact_mod_cast condStarProb_le_one μ j)).map fun b =>
        if b = 1 then FixingVal.star else FixingVal.zero

theorem condPartialFixing_apply_toReal (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    (condPartialFixing μ x ρ).toReal =
      ∏ j : ι,
        if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
        else (if ρ j = .star then condStarProb μ j else 1 - condStarProb μ j) := by
  rw [condPartialFixing, PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hxj : x j = 1
  · simp only [hxj, ↓reduceIte, PMF.pure_apply]
    cases hρ : ρ j <;> simp
  · simp only [hxj, ↓reduceIte, PMF.map_apply, tsum_fintype,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      show (0 : ZMod 2) ≠ 1 by decide]
    cases hρ : ρ j
    · simp only [show FixingVal.zero ≠ FixingVal.star by decide, ↓reduceIte, add_zero]
      exact bernoulliZMod2_zero_toReal (⟨condStarProb μ j, condStarProb_nonneg μ j⟩ : ℝ≥0) _
    · simp only [show FixingVal.star ≠ FixingVal.zero by decide, ↓reduceIte, zero_add]
      exact bernoulliZMod2_one_toReal (⟨condStarProb μ j, condStarProb_nonneg μ j⟩ : ℝ≥0) _

/-- **Exact joint distribution equivalence**: for every `0`-biased product distribution `μ`,
`(μ x) · (ℛ_μ^x ρ) = (ℛ_μ ρ) · (𝒰_ρ x)`. -/
theorem joint_mu_condPartialFixing {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ)
    (hzb : IsZeroBiased μ) (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    (μ x).toReal * (condPartialFixing μ x ρ).toReal =
      (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ x).toReal := by
  obtain ⟨q, rfl⟩ := hprod
  rw [PMF.pi_apply, ENNReal.toReal_prod, condPartialFixing_apply_toReal,
    randPartialFixing_apply_toReal, uniformSubcubeDist_apply, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hδ := coordDelta_eq_of_isZeroBiased hzb j
  rw [map_eval_pi] at hδ
  have hsum : (q j 0).toReal + (q j 1).toReal = 1 := by
    have h := PMF.sum_toReal (q j)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  have hδ1 := coordDelta_le_one (PMF.pi q) j
  have hden : 2 - coordDelta (PMF.pi q) j ≠ 0 := by linarith
  have hq1 : (q j 1).toReal = coordDelta (PMF.pi q) j / 2 := by linarith
  have hq0 : (q j 0).toReal = 1 - coordDelta (PMF.pi q) j / 2 := by linarith
  rcases zmod2_eq_zero_or_one (x j) with hx0 | hx1 <;> cases hρ : ρ j
  · simp only [hx0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte,
      show FixingVal.zero ≠ FixingVal.star by decide, ENNReal.toReal_one, hq0, condStarProb]
    field_simp [hden]; ring
  · simp only [hx0, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, hq0, condStarProb]
    field_simp [hden]
  · simp only [hx1, ↓reduceIte, show FixingVal.zero ≠ FixingVal.star by decide,
      show (1 : ZMod 2) ≠ 0 by decide, ENNReal.toReal_zero, mul_zero]
  · simp only [hx1, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, hq1, mul_one]
    ring

/-- **Alternative view of `sq(T, μ)` (`equation:alternative_view_sq`)**:
`sq(T, μ) = E_{x ~ μ, ρ ~ ℛ_μ^x}[q(T_ρ, x)]`. -/
theorem skewAvgCostZB_eq_expect_condPartialFixing [DecidableEq ι] (T : ParityTree ι β)
    {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) (hzb : IsZeroBiased μ) :
    skewAvgCostZB T μ =
      ∑ x : ι → ZMod 2, (μ x).toReal *
        ∑ ρ : PartialFixing ι, (condPartialFixing μ x ρ).toReal *
          ((pruneWithFixing ρ T).queriesMade x : ℝ) := by
  classical
  rw [skewAvgCostZB_eq]
  simp_rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← mul_assoc, ← mul_assoc, joint_mu_condPartialFixing hprod hzb x ρ]

/-! ### `Algorithm 3` (`compressedBoundedTree`) and `Algorithm 4` (`altAlgQueries`) -/

/-- Inferred parity `a ⬝ᵥ x` when `D^{v, p} = ∅`, using an arbitrary witness `y ∈ A` vanishing on
`viewZero p`. -/
@[expose] noncomputable def inferredBit (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (a : ι → ZMod 2) : ZMod 2 :=
  let _ := Classical.propDecidable
  if h : ∃ y : ι → ZMod 2, y ∈ A ∧ ∀ j ∈ viewZero p, y j = 0 then
    dotProduct a h.choose
  else 0

theorem inferredBit_eq_dotProduct {M : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} {p : PartialView ι} {a : ι → ZMod 2}
    (hdir : A.direction = orthSub M)
    (hcr : coordRank (viewNeZero p) (M ⊔ Submodule.span (ZMod 2) {a}) =
      coordRank (viewNeZero p) M)
    {x : ι → ZMod 2} (hxA : x ∈ A) (hxz : ∀ j ∈ viewZero p, x j = 0) :
    inferredBit A p a = dotProduct a x := by
  classical
  have hex : ∃ y : ι → ZMod 2, y ∈ A ∧ ∀ j ∈ viewZero p, y j = 0 := ⟨x, hxA, hxz⟩
  simp only [inferredBit, hex, ↓reduceDIte]
  set y := hex.choose
  have hyA : y ∈ A := hex.choose_spec.1
  have hyz : ∀ j ∈ viewZero p, y j = 0 := hex.choose_spec.2
  obtain ⟨u, huM, hua⟩ := restrictCoords_mem_of_coordRank_eq hcr
  have hdiff_M : y - x ∈ orthSub M := by
    rw [← hdir]; exact AffineSubspace.vsub_mem_direction hyA hxA
  have hdot_u : dotProduct u (y - x) = 0 := by
    rw [dotProduct_comm]; exact hdiff_M u huM
  have hdot_eq : dotProduct a (y - x) = dotProduct u (y - x) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ viewNeZero p
    · rw [hua j hj]
    · have hj0 : j ∈ viewZero p := by
        simp only [viewNeZero, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [viewZero, hj]
      simp [hyz j hj0, hxz j hj0]
  have hsub : dotProduct a y - dotProduct a x = 0 := by
    rw [← dotProduct_sub]; exact hdot_eq.trans hdot_u
  exact sub_eq_zero.mp hsub

omit [Fintype ι] in
/-- Biased coin mixture `p · cT₁ + (1 - p) · cT₀` of two randomized parity trees. -/
noncomputable def biasedMixRandTree (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (cT₁ cT₀ : RandParityTree ι β) : RandParityTree ι β :=
  (RandParityTree.ofPMF (bernoulliZMod2 (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1))
    (fun b => (ParityTree.leaf b : ParityTree Unit (ZMod 2)))).bind fun T =>
      if T.eval 0 = 1 then cT₁ else cT₀

omit [Fintype ι] in
theorem biasedMixRandTree_expect (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (cT₁ cT₀ : RandParityTree ι β) (G : ParityTree ι β → ℝ) :
    ∑ T ∈ (biasedMixRandTree q hq0 hq1 cT₁ cT₀).supportFinset,
        ((biasedMixRandTree q hq0 hq1 cT₁ cT₀).toPMF T).toReal * G T =
      q * (∑ T ∈ cT₁.supportFinset, (cT₁.toPMF T).toReal * G T) +
        (1 - q) * (∑ T ∈ cT₀.supportFinset, (cT₀.toPMF T).toReal * G T) := by
  classical
  have hpt : ∀ T : ParityTree ι β,
      ((biasedMixRandTree q hq0 hq1 cT₁ cT₀).toPMF T).toReal =
        q * (cT₁.toPMF T).toReal + (1 - q) * (cT₀.toPMF T).toReal := fun T => by
    rw [biasedMixRandTree, RandParityTree.toPMF_bind, RandParityTree.toPMF_ofPMF, PMF.bind_map,
      PMF.bind_apply, tsum_fintype,
      show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
      ENNReal.toReal_add
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have h0 : (bernoulliZMod2 (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1) 0).toReal = 1 - q :=
      bernoulliZMod2_zero_toReal (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1)
    have h1 : (bernoulliZMod2 (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1) 1).toReal = q :=
      bernoulliZMod2_one_toReal (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1)
    change (bernoulliZMod2 (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1) 0).toReal *
        (cT₀.toPMF T).toReal +
      (bernoulliZMod2 (⟨q, hq0⟩ : ℝ≥0) (by exact_mod_cast hq1) 1).toReal *
        (cT₁.toPMF T).toReal = _
    rw [h0, h1]
    ring
  simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have heq1 :
      q * (∑ T ∈ (biasedMixRandTree q hq0 hq1 cT₁ cT₀).supportFinset, (cT₁.toPMF T).toReal * G T) =
        q * (∑ T ∈ cT₁.supportFinset, (cT₁.toPMF T).toReal * G T) := by
    by_cases hqz : q = 0
    · simp [hqz]
    · congr 1; symm
      refine Finset.sum_subset (fun T hT => ?_) fun T _ hT => ?_
      · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff] at hT ⊢
        intro h0
        have hr := hpt T
        rw [h0, ENNReal.toReal_zero] at hr
        have hp1 : 0 < q * (cT₁.toPMF T).toReal :=
          mul_pos (lt_of_le_of_ne hq0 (Ne.symm hqz)) (ENNReal.toReal_pos hT (PMF.apply_ne_top _ _))
        have hp0 : 0 ≤ (1 - q) * (cT₀.toPMF T).toReal :=
          mul_nonneg (by linarith) ENNReal.toReal_nonneg
        linarith
      · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
        simp [hT]
  have heq0 :
      (1 - q) * (∑ T ∈ (biasedMixRandTree q hq0 hq1 cT₁ cT₀).supportFinset,
          (cT₀.toPMF T).toReal * G T) =
        (1 - q) * (∑ T ∈ cT₀.supportFinset, (cT₀.toPMF T).toReal * G T) := by
    by_cases hq1e : q = 1
    · simp [hq1e]
    · congr 1; symm
      refine Finset.sum_subset (fun T hT => ?_) fun T _ hT => ?_
      · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff] at hT ⊢
        intro h0
        have hr := hpt T
        rw [h0, ENNReal.toReal_zero] at hr
        have hp0 : 0 < (1 - q) * (cT₀.toPMF T).toReal :=
          mul_pos (by exact sub_pos.mpr (lt_of_le_of_ne hq1 hq1e))
            (ENNReal.toReal_pos hT (PMF.apply_ne_top _ _))
        have hp1 : 0 ≤ q * (cT₁.toPMF T).toReal := mul_nonneg hq0 ENNReal.toReal_nonneg
        linarith
      · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
        simp [hT]
  rw [heq1, heq0]

end CompressionCore

section CoordOrder

/-- Canonical deterministic enumeration of `ι` used for the `for j ∈ D^{v, p}` loop. -/
@[expose] noncomputable def coordOrder (ι : Type*) [Fintype ι] : List ι :=
  (List.finRange (Fintype.card ι)).map (Fintype.equivFin ι).symm

end CoordOrder

section CompressionAlg

variable {ι β : Type*} [Fintype ι]

theorem nodup_coordOrder : (coordOrder ι).Nodup :=
  (List.nodup_finRange _).map (Fintype.equivFin ι).symm.injective

theorem mem_coordOrder (j : ι) : j ∈ coordOrder ι := by
  simp only [coordOrder, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin ι j, by simp⟩

/-- Inner `for j ∈ D` loop of `Algorithm 3` (`algorithm:compressed_bounded_bias`). -/
@[expose] noncomputable def forLoopBounded (μ : PMF (ι → ZMod 2))
    (cont : PartialView ι → RandParityTree ι β) :
    PartialView ι → List ι → RandParityTree ι β
  | p, [] => cont p
  | p, j :: js =>
    let _ : DecidableEq ι := Classical.decEq ι
    let pStar := Function.update p j TriState.star
    let pZero := Function.update p j TriState.zero
    nodeRandTree (Pi.single j 1)
      (biasedMixRandTree (condStarProb μ j) (condStarProb_nonneg μ j) (condStarProb_le_one μ j)
        (cont pStar) (forLoopBounded μ cont pZero js))
      (cont pStar)

omit [Fintype ι] in
theorem forLoopBounded_nil (μ : PMF (ι → ZMod 2))
    (cont : PartialView ι → RandParityTree ι β) (p : PartialView ι) :
    forLoopBounded μ cont p [] = cont p :=
  rfl

omit [Fintype ι] in
theorem forLoopBounded_cons [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (cont : PartialView ι → RandParityTree ι β) (p : PartialView ι) (j : ι) (js : List ι) :
    forLoopBounded μ cont p (j :: js) =
      nodeRandTree (Pi.single j 1)
        (biasedMixRandTree (condStarProb μ j) (condStarProb_nonneg μ j) (condStarProb_le_one μ j)
          (cont (Function.update p j TriState.star))
          (forLoopBounded μ cont (Function.update p j TriState.zero) js))
        (cont (Function.update p j TriState.star)) := by
  conv_lhs => unfold forLoopBounded
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    nodeRandTree (Pi.single j 1)
      (biasedMixRandTree (condStarProb μ j) (condStarProb_nonneg μ j) (condStarProb_le_one μ j)
        (cont (Function.update p j TriState.star))
        (forLoopBounded μ cont (Function.update p j TriState.zero) js))
      (cont (Function.update p j TriState.star)))
    (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- Recursive core of `Algorithm 3` (`algorithm:compressed_bounded_bias`). -/
@[expose] noncomputable def compressedBoundedAux (μ : PMF (ι → ZMod 2)) :
    ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) →
    AffineSubspace (ZMod 2) (ι → ZMod 2) → PartialView ι → RandParityTree ι β
  | .leaf b, _, _, _ => RandParityTree.pure (.leaf b)
  | .node a t₀ t₁, M, A, p =>
    let _ : DecidableEq ι := Classical.decEq ι
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    if D = [] then
      let b := inferredBit A p a
      if b = 0 then
        compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p
      else
        compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p
    else
      forLoopBounded μ (fun p' =>
        nodeRandTree a
          (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
          (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p')) p D

theorem compressedBoundedAux_leaf (μ : PMF (ι → ZMod 2)) (b : β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) :
    compressedBoundedAux μ (.leaf b) M A p = RandParityTree.pure (.leaf b) :=
  rfl

theorem compressedBoundedAux_node [DecidableEq ι] (μ : PMF (ι → ZMod 2)) (a : ι → ZMod 2)
    (t₀ t₁ : ParityTree ι β) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (p : PartialView ι) :
    compressedBoundedAux μ (.node a t₀ t₁) M A p =
      let M' := M ⊔ Submodule.span (ZMod 2) {a}
      let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
      if D = [] then
        if inferredBit A p a = 0 then
          compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p
        else
          compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p
      else
        forLoopBounded μ (fun p' =>
          nodeRandTree a
            (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
            (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p')) p D := by
  conv_lhs => unfold compressedBoundedAux
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    if D = [] then
      if inferredBit A p a = 0 then
        compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p
      else
        compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p
    else
      forLoopBounded μ (fun p' =>
        nodeRandTree a
          (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
          (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p')) p D)
    (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- `Algorithm 3` (`algorithm:compressed_bounded_bias`): converts a deterministic parity tree `T`
into a randomized parity tree with the same output on every input `x`. -/
@[expose] noncomputable def compressedBoundedTree (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β) :
    RandParityTree ι β :=
  compressedBoundedAux μ T ⊥ ⊤ (fun _ => TriState.unknown)

theorem compressedBoundedTree_eq (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β) :
    compressedBoundedTree μ T = compressedBoundedAux μ T ⊥ ⊤ (fun _ => TriState.unknown) :=
  rfl

/-- **Lemma (`lemma:correctness_converted_alg`)**: For every `x`, every tree in the support of
`compressedBoundedTree μ T` agrees with `T` on `x` (hence zero error against `T`). -/
private theorem compressedBoundedAux_eval_eq (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β) :
    ∀ (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
      (p : PartialView ι) (x : ι → ZMod 2),
      RankInvariant M p → A.direction = orthSub M →
      x ∈ A → (∀ j ∈ viewZero p, x j = 0) →
      ∀ T' ∈ (compressedBoundedAux μ T M A p).toPMF.support, T'.eval x = T.eval x := by
  classical
  induction T with
  | leaf b =>
    intro M A p x _ _ _ _ T' hT'
    rw [compressedBoundedAux, RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT'
    rw [hT']
  | node a t₀ t₁ ih₀ ih₁ =>
    intro M A p x hinv hdir hxA hxz T' hT'
    set M' := M ⊔ Submodule.span (ZMod 2) {a}
    set D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    have hdir_b : ∀ (b : ZMod 2) (hb : dotProduct a x = b),
        (A ⊓ ParityTree.parityHyperplane a b).direction = orthSub M' := by
      intro b hb
      have hxH : x ∈ ParityTree.parityHyperplane a b :=
        (ParityTree.mem_parityHyperplane a b x).mpr hb
      rw [AffineSubspace.direction_inf_of_mem hxA hxH, hdir, direction_parityHyperplane hxH,
        ← orthSub_sup]
    have hnode_eval : ∀ (p' : PartialView ι),
        RankInvariant M' p' → (∀ j ∈ viewZero p', x j = 0) →
        ∀ T'' ∈ (nodeRandTree a
          (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
          (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p')).toPMF.support,
          T''.eval x = (ParityTree.node a t₀ t₁).eval x := by
      intro p' hinv' hxz' T'' hT''
      rw [nodeRandTree_eq, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT''
      obtain ⟨T₀, hT₀, hT''⟩ := hT''
      rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT''
      obtain ⟨T₁, hT₁, rfl⟩ := hT''
      simp only [ParityTree.eval_node]
      by_cases hax : dotProduct a x = 0
      · simp only [hax, ↓reduceIte]
        exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p' x hinv' (hdir_b 0 hax)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 0 x).mpr hax⟩ hxz' T₀ hT₀
      · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
        simp only [hax, ↓reduceIte]
        exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p' x hinv' (hdir_b 1 hax1)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 1 x).mpr hax1⟩ hxz' T₁ hT₁
    simp only [compressedBoundedAux_node] at hT'
    by_cases hD : D = []
    · have hD' := hD
      dsimp only [D] at hD'
      simp only [hD', ↓reduceIte] at hT'
      have hD_empty : activeCoords M a p = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj
        have hmem : j ∈ D := List.mem_filter.mpr ⟨mem_coordOrder j, decide_eq_true hj⟩
        rw [hD] at hmem; simp at hmem
      obtain ⟨hinv', hcr⟩ := (rank_invariant hinv).1 hD_empty
      have hinf := inferredBit_eq_dotProduct hdir hcr hxA hxz
      simp only [ParityTree.eval_node]
      by_cases hax : dotProduct a x = 0
      · have hb : inferredBit A p a = 0 := hinf.trans hax
        simp only [hb, hax, ↓reduceIte] at hT' ⊢
        exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p x hinv' (hdir_b 0 hax)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 0 x).mpr hax⟩ hxz T' hT'
      · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
        have hb : inferredBit A p a ≠ 0 := by rw [hinf]; exact hax
        simp only [hb, hax, ↓reduceIte] at hT' ⊢
        exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p x hinv' (hdir_b 1 hax1)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 1 x).mpr hax1⟩ hxz T' hT'
    · have hD' := hD
      dsimp only [D] at hD'
      simp only [hD', ↓reduceIte] at hT'
      -- Induct along `L ⊆ D` preserving `viewStar`, `viewNeZero`, and `x = 0` on `viewZero`.
      have hloop : ∀ (L : List ι) (q : PartialView ι),
          (∀ j ∈ L, j ∈ activeCoords M a p) →
          L.Nodup →
          viewStar q = viewStar p →
          viewNeZero q ⊆ viewNeZero p →
          (viewNeZero q \ {j | j ∈ L}.toFinset = viewNeZero p \ activeCoords M a p) →
          (∀ j ∈ viewZero q, x j = 0) →
          ∀ T'' ∈ (forLoopBounded μ (fun p' =>
            nodeRandTree a
              (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
              (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p'))
            q L).toPMF.support,
            T''.eval x = (ParityTree.node a t₀ t₁).eval x := by
        intro L
        induction L with
        | nil =>
          intro q _ _ hstar _ hdiff hxzq T'' hT''
          have hne0' : viewNeZero q = viewNeZero p \ activeCoords M a p := by
            simpa using hdiff
          exact hnode_eval q ((rank_invariant hinv).2.1 q hstar hne0') hxzq T'' hT''
        | cons j js ihL =>
          intro q hLsub hLnd hstar hne0_sub hdiff hxzq T'' hT''
          simp only [forLoopBounded_cons] at hT''
          rw [nodeRandTree_eq, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT''
          obtain ⟨T₀, hT₀, hT''⟩ := hT''
          rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT''
          obtain ⟨T₁, hT₁, rfl⟩ := hT''
          have hjD : j ∈ activeCoords M a p := hLsub j (by simp)
          have hj_star_inv : RankInvariant M' (Function.update q j TriState.star) := by
            refine (rank_invariant hinv).2.2 j (Function.update q j TriState.star) hjD ?_ ?_
            · ext k
              simp only [viewStar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hkj : k = j
              · subst hkj; simp
              · have hqk : q k = .star ↔ p k = .star := by
                  simpa [viewStar] using congr_arg (k ∈ ·) hstar
                simp [hkj, hqk]
            · intro k hk
              simp only [viewNeZero, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              by_cases hkj : k = j
              · subst hkj
                have hu := (Finset.mem_filter.mp (activeCoords_subset_unknown M a p hjD)).2
                simp [viewNeZero, hu]
              · simp only [Function.update_of_ne hkj] at hk
                exact hne0_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          have hxz_star : ∀ k ∈ viewZero (Function.update q j TriState.star), x k = 0 := by
            intro k hk
            simp only [viewZero, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            by_cases hkj : k = j
            · subst hkj; simp at hk
            · simp only [Function.update_of_ne hkj] at hk
              exact hxzq k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          simp only [ParityTree.eval_node, single_dotProduct, one_mul]
          by_cases hxj : x j = 0
          · simp only [hxj, ↓reduceIte]
            rw [biasedMixRandTree, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT₀
            obtain ⟨Tb, _, hT₀⟩ := hT₀
            by_cases hTb : Tb.eval 0 = 1
            · simp only [hTb, ↓reduceIte] at hT₀
              exact hnode_eval _ hj_star_inv hxz_star T₀ hT₀
            · simp only [hTb, ↓reduceIte] at hT₀
              have hj_not_js : j ∉ js := (List.nodup_cons.mp hLnd).1
              refine ihL (Function.update q j TriState.zero)
                (fun k hk => hLsub k (List.mem_cons_of_mem j hk)) (List.nodup_cons.mp hLnd).2
                ?_ ?_ ?_ ?_ T₀ hT₀
              · ext k
                simp only [viewStar, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hkj : k = j
                · subst hkj
                  have hu := (Finset.mem_filter.mp (activeCoords_subset_unknown M a p hjD)).2
                  simp [hu]
                · have hqk : q k = .star ↔ p k = .star := by
                    simpa [viewStar] using congr_arg (k ∈ ·) hstar
                  simp [Function.update_of_ne hkj, hqk]
              · intro k hk
                simp only [viewNeZero, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                by_cases hkj : k = j
                · subst hkj; simp at hk
                · simp only [Function.update_of_ne hkj] at hk
                  exact hne0_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
              · rw [← hdiff]
                ext k
                simp only [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_ofPred_eq, viewNeZero,
                  Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
                by_cases hkj : k = j
                · subst hkj; simp
                · simp [hkj]
              · intro k hk
                simp only [viewZero, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                by_cases hkj : k = j
                · subst hkj; exact hxj
                · simp only [Function.update_of_ne hkj] at hk
                  exact hxzq k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          · simp only [hxj, ↓reduceIte]
            exact hnode_eval _ hj_star_inv hxz_star T₁ hT₁
      exact hloop D p (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
        (nodup_coordOrder.filter _) rfl Finset.Subset.rfl (by
          ext j
          simp only [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_ofPred_eq, D, List.mem_filter,
            mem_coordOrder, true_and, decide_eq_true_eq]) hxz T' hT'

theorem correctness_converted_alg (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β)
    (x : ι → ZMod 2) :
    (compressedBoundedTree μ T).pointwiseErr T.eval x = 0 := by
  classical
  rw [RandParityTree.pointwiseErr_eq_sum]
  refine Finset.sum_eq_zero fun T' hT' => ?_
  have hmem := (RandParityTree.mem_supportFinset _ T').mp hT'
  have hev := compressedBoundedAux_eval_eq μ T ⊥ ⊤ (fun _ => TriState.unknown) x
    rankInvariant_root (by simp) trivial (fun j hj => by simp [viewZero] at hj) T' hmem
  simp [hev]

theorem errProb_compressedBoundedTree (μ : PMF (ι → ZMod 2)) (T : ParityTree ι β)
    (f : (ι → ZMod 2) → β) :
    (compressedBoundedTree μ T).errProb μ f = T.errProb μ f := by
  classical
  rw [RandParityTree.errProb_eq, ParityTree.errProb_eq_sum]
  calc
    ∑ T' ∈ (compressedBoundedTree μ T).supportFinset,
        ((compressedBoundedTree μ T).toPMF T').toReal * T'.errProb μ f
      = ∑ T' ∈ (compressedBoundedTree μ T).supportFinset,
          ((compressedBoundedTree μ T).toPMF T').toReal * T.errProb μ f := by
        refine Finset.sum_congr rfl fun T' hT' => ?_
        congr 1
        rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hev := compressedBoundedAux_eval_eq μ T ⊥ ⊤ (fun _ => TriState.unknown) x
          rankInvariant_root (by simp) trivial (fun j hj => by simp [viewZero] at hj) T'
          ((RandParityTree.mem_supportFinset _ T').mp hT')
        rw [hev]
    _ = (∑ T' ∈ (compressedBoundedTree μ T).supportFinset,
          ((compressedBoundedTree μ T).toPMF T').toReal) * T.errProb μ f := by rw [Finset.sum_mul]
    _ = T.errProb μ f := by rw [RandParityTree.sum_supportFinset_toReal, one_mul]
    _ = ∑ x : ι → ZMod 2, (μ x).toReal * if T.eval x = f x then 0 else 1 :=
        ParityTree.errProb_eq_sum T μ f


end CompressionAlg

end Papers.arxiv_2412_06552
