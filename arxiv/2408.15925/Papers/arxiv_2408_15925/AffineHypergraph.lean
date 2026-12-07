module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Geometric Agreement Hypergraphs, Affine Dimension, and Hyperedge Loss

This module formalizes the geometric agreement hypergraph framework (`def:agr_graph`),
hyperedge and hypergraph weights, affine dimension of finite sets of vectors
(`fact:transform_tildedim`), and the hyperedge loss function from Chen and Zhang
(`arXiv:2408.15925v3`).
-/

namespace Papers.arxiv_2408_15925

public section

/-! ### Geometric agreement hypergraphs and restriction -/

/-- The `i`-th hyperedge of the geometric agreement hypergraph of a vertex set `S` with respect
to an encoding map `enc` and received word `y`. -/
def agreementEdge {V ι α : Type*} [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) (S : Finset V) (i : ι) : Finset V :=
  S.filter fun v ↦ enc v i = y i

theorem agreementEdge_def {V ι α : Type*} [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) (S : Finset V) (i : ι) :
    agreementEdge enc y S i = S.filter fun v ↦ enc v i = y i := by
  rw [agreementEdge]

@[simp, grind =]
theorem mem_agreementEdge {V ι α : Type*} [DecidableEq α]
    {enc : V → ι → α} {y : ι → α} {S : Finset V} {i : ι} {v : V} :
    v ∈ agreementEdge enc y S i ↔ v ∈ S ∧ enc v i = y i := by
  simp [agreementEdge_def]

theorem agreementEdge_subset {V ι α : Type*} [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) (S : Finset V) (i : ι) :
    agreementEdge enc y S i ⊆ S := by
  intro v hv
  exact (mem_agreementEdge.mp hv).1

@[simp]
theorem agreementEdge_inter_subset {V ι α : Type*} [DecidableEq V] [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) {S H : Finset V} (hHS : H ⊆ S) (i : ι) :
    agreementEdge enc y S i ∩ H = agreementEdge enc y H i := by
  ext v
  simp only [Finset.mem_inter, mem_agreementEdge]
  exact ⟨fun ⟨⟨_, heq⟩, hvH⟩ ↦ ⟨hvH, heq⟩, fun ⟨hvH, heq⟩ ↦ ⟨⟨hHS hvH, heq⟩, hvH⟩⟩

/-- Restriction of a hyperedge family `E` to a subset of vertices `H`. -/
def restrictEdges {V ι : Type*} [DecidableEq V]
    (E : ι → Finset V) (H : Finset V) (i : ι) : Finset V :=
  E i ∩ H

theorem restrictEdges_def {V ι : Type*} [DecidableEq V]
    (E : ι → Finset V) (H : Finset V) (i : ι) :
    restrictEdges E H i = E i ∩ H := by
  rw [restrictEdges]

@[simp, grind =]
theorem mem_restrictEdges {V ι : Type*} [DecidableEq V]
    {E : ι → Finset V} {H : Finset V} {i : ι} {v : V} :
    v ∈ restrictEdges E H i ↔ v ∈ E i ∧ v ∈ H := by
  simp [restrictEdges_def]

theorem restrictEdges_subset_left {V ι : Type*} [DecidableEq V]
    (E : ι → Finset V) (H : Finset V) (i : ι) :
    restrictEdges E H i ⊆ E i := by
  intro v hv
  exact (mem_restrictEdges.mp hv).1

theorem restrictEdges_subset_right {V ι : Type*} [DecidableEq V]
    (E : ι → Finset V) (H : Finset V) (i : ι) :
    restrictEdges E H i ⊆ H := by
  intro v hv
  exact (mem_restrictEdges.mp hv).2

theorem restrictEdges_eq_self {V ι : Type*} [DecidableEq V]
    {E : ι → Finset V} {S : Finset V} (hES : ∀ i, E i ⊆ S) :
    restrictEdges E S = E := by
  funext i
  ext v
  simp only [mem_restrictEdges]
  exact ⟨And.left, fun hv ↦ ⟨hv, hES i hv⟩⟩

theorem restrictEdges_restrictEdges_of_subset {V ι : Type*} [DecidableEq V]
    (E : ι → Finset V) {H₁ H₂ : Finset V} (h : H₂ ⊆ H₁) :
    restrictEdges (restrictEdges E H₁) H₂ = restrictEdges E H₂ := by
  funext i
  ext v
  simp only [mem_restrictEdges]
  exact ⟨fun ⟨⟨hvE, _⟩, hv2⟩ ↦ ⟨hvE, hv2⟩, fun ⟨hvE, hv2⟩ ↦ ⟨⟨hvE, h hv2⟩, hv2⟩⟩

theorem restrictEdges_agreementEdge {V ι α : Type*} [DecidableEq V] [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) {S H : Finset V} (hHS : H ⊆ S) (i : ι) :
    restrictEdges (agreementEdge enc y S) H i = agreementEdge enc y H i :=
  agreementEdge_inter_subset enc y hHS i

/-- Translation invariance of agreement hyperedges for linear encoders. -/
theorem agreementEdge_image_sub {F V ι α : Type*}
    [Semiring F] [AddCommGroup V] [AddCommGroup α] [Module F V] [Module F α]
    [DecidableEq V] [DecidableEq α]
    (enc : V →ₗ[F] (ι → α)) (y : ι → α) (S : Finset V) (v₀ : V) (i : ι) :
    agreementEdge enc (y - enc v₀) (S.image (· - v₀)) i =
      (agreementEdge enc y S i).image (· - v₀) := by
  ext w
  simp only [mem_agreementEdge, Finset.mem_image, Pi.sub_apply]
  constructor
  · rintro ⟨⟨v, hvS, rfl⟩, heq⟩
    refine ⟨v, ⟨hvS, ?_⟩, rfl⟩
    have hsub : enc (v - v₀) i = enc v i - enc v₀ i := by
      simp [map_sub]
    rw [hsub] at heq
    exact sub_left_inj.mp heq
  · rintro ⟨v, ⟨hvS, heq⟩, rfl⟩
    refine ⟨⟨v, hvS, rfl⟩, ?_⟩
    simp [map_sub, heq]

/-! ### Hyperedge weight and hypergraph weight -/

/-- The weight of a hyperedge `e`, defined as `max (|e| - 1) 0` in `ℕ`. -/
def hyperedgeWeight {V : Type*} (e : Finset V) : ℕ :=
  e.card - 1

theorem hyperedgeWeight_def {V : Type*} (e : Finset V) :
    hyperedgeWeight e = e.card - 1 := by
  rw [hyperedgeWeight]

@[simp]
theorem hyperedgeWeight_empty {V : Type*} :
    hyperedgeWeight (∅ : Finset V) = 0 := by
  simp [hyperedgeWeight_def]

@[simp]
theorem hyperedgeWeight_singleton {V : Type*} (v : V) :
    hyperedgeWeight ({v} : Finset V) = 0 := by
  simp [hyperedgeWeight_def]

theorem hyperedgeWeight_eq_zero_of_card_le_one {V : Type*} {e : Finset V} (h : e.card ≤ 1) :
    hyperedgeWeight e = 0 := by
  rw [hyperedgeWeight_def]
  omega

theorem hyperedgeWeight_mono {V : Type*} {e₁ e₂ : Finset V} (h : e₁ ⊆ e₂) :
    hyperedgeWeight e₁ ≤ hyperedgeWeight e₂ := by
  rw [hyperedgeWeight_def, hyperedgeWeight_def]
  exact Nat.sub_le_sub_right (Finset.card_le_card h) 1

theorem hyperedgeWeight_image_of_injective {V W : Type*} [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (e : Finset V) :
    hyperedgeWeight (e.image f) = hyperedgeWeight e := by
  rw [hyperedgeWeight_def, hyperedgeWeight_def, Finset.card_image_of_injective e hf]

theorem card_le_hyperedgeWeight_add_one {V : Type*} (e : Finset V) :
    e.card ≤ hyperedgeWeight e + 1 := by
  rw [hyperedgeWeight_def]
  omega

/-- The total weight of a hypergraph `E` indexed by `ι`. -/
def hypergraphWeight {V ι : Type*} [Fintype ι] (E : ι → Finset V) : ℕ :=
  ∑ i : ι, hyperedgeWeight (E i)

theorem hypergraphWeight_def {V ι : Type*} [Fintype ι] (E : ι → Finset V) :
    hypergraphWeight E = ∑ i : ι, hyperedgeWeight (E i) := by
  rw [hypergraphWeight]

theorem hypergraphWeight_mono {V ι : Type*} [Fintype ι]
    {E₁ E₂ : ι → Finset V} (h : ∀ i, E₁ i ⊆ E₂ i) :
    hypergraphWeight E₁ ≤ hypergraphWeight E₂ := by
  rw [hypergraphWeight_def, hypergraphWeight_def]
  exact Finset.sum_le_sum fun i _ ↦ hyperedgeWeight_mono (h i)

theorem hypergraphWeight_restrict_le {V ι : Type*} [Fintype ι] [DecidableEq V]
    (E : ι → Finset V) (H : Finset V) :
    hypergraphWeight (restrictEdges E H) ≤ hypergraphWeight E :=
  hypergraphWeight_mono fun i ↦ restrictEdges_subset_left E H i

theorem hypergraphWeight_restrict_singleton {V ι : Type*} [Fintype ι] [DecidableEq V]
    (E : ι → Finset V) {H : Finset V} (hH : H.card ≤ 1) :
    hypergraphWeight (restrictEdges E H) = 0 := by
  rw [hypergraphWeight_def]
  apply Finset.sum_eq_zero
  intro i _
  exact hyperedgeWeight_eq_zero_of_card_le_one
    ((Finset.card_le_card (restrictEdges_subset_right E H i)).trans hH)

theorem hypergraphWeight_image_of_injective {V W ι : Type*} [Fintype ι] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (E : ι → Finset V) :
    hypergraphWeight (fun i ↦ (E i).image f) = hypergraphWeight E := by
  rw [hypergraphWeight_def, hypergraphWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ hyperedgeWeight_image_of_injective hf (E i)

theorem hypergraphWeight_restrict_image_sub {V ι : Type*} [Fintype ι] [AddCommGroup V]
    [DecidableEq V] (E : ι → Finset V) (v₀ : V) (H : Finset V) :
    hypergraphWeight (restrictEdges (fun i ↦ (E i).image (· - v₀)) H) =
      hypergraphWeight (restrictEdges E (H.image (· + v₀))) := by
  have hsub : Function.Injective (fun v : V ↦ v - v₀) := sub_left_injective
  have hEq : restrictEdges (fun i ↦ (E i).image (· - v₀)) H =
      fun i ↦ (restrictEdges E (H.image (· + v₀)) i).image (· - v₀) := by
    funext i
    ext w
    simp only [mem_restrictEdges, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hvE, rfl⟩, hvwH⟩
      exact ⟨v, ⟨hvE, ⟨v - v₀, hvwH, sub_add_cancel v v₀⟩⟩, rfl⟩
    · rintro ⟨v, ⟨hvE, ⟨u, huH, rfl⟩⟩, rfl⟩
      refine ⟨⟨u + v₀, hvE, rfl⟩, ?_⟩
      simpa [add_sub_cancel_right] using huH
  rw [hEq, hypergraphWeight_image_of_injective hsub]

/-- Double-counting upper bound on total codeword agreements via hypergraph weight. -/
theorem sum_card_agreement_le_hypergraphWeight_add {V ι α : Type*} [Fintype ι] [DecidableEq α]
    (enc : V → ι → α) (y : ι → α) (S : Finset V) :
    ∑ v ∈ S, (Finset.univ.filter fun i ↦ enc v i = y i).card ≤
      hypergraphWeight (agreementEdge enc y S) + Fintype.card ι := by
  have hswap :
      ∑ v ∈ S, (Finset.univ.filter fun i ↦ enc v i = y i).card =
        ∑ i : ι, (agreementEdge enc y S i).card := by
    simp_rw [agreementEdge_def, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, hypergraphWeight_def]
  calc
    ∑ i : ι, (agreementEdge enc y S i).card
        ≤ ∑ i : ι, (hyperedgeWeight (agreementEdge enc y S i) + 1) :=
          Finset.sum_le_sum fun i _ ↦ card_le_hyperedgeWeight_add_one _
    _ = (∑ i : ι, hyperedgeWeight (agreementEdge enc y S i)) + Fintype.card ι := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-! ### Affine dimension of finite sets of vectors -/

/-- The affine dimension of a finite set of vectors `S`, defined as the vector-space dimension
of the direction `vectorSpan F (S : Set V)` of its affine span. -/
noncomputable def affineDim (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (S : Finset V) : ℕ :=
  Module.finrank F (vectorSpan F (S : Set V))

theorem affineDim_def (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (S : Finset V) :
    affineDim F S = Module.finrank F (vectorSpan F (S : Set V)) := by
  rw [affineDim]

private theorem vectorSpan_finset_eq_span_sub (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {S : Finset V} {x : V} (hx : x ∈ S) :
    vectorSpan F (S : Set V) = Submodule.span F ((fun y ↦ y - x) '' (S : Set V)) := by
  simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right F (p := x) (s := (S : Set V)) hx

/-- The direction of the affine span of any finite set is finite-dimensional. -/
theorem finite_vectorSpan_finset (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (S : Finset V) :
    Module.Finite F (vectorSpan F (S : Set V)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Finset.coe_empty, vectorSpan_empty]
    infer_instance
  · rw [vectorSpan_finset_eq_span_sub F hx]
    exact Module.Finite.span_of_finite F (S.finite_toSet.image (fun y ↦ y - x))

/-- Monotonicity of `Module.finrank` for submodules when the larger submodule is finite. -/
theorem finrank_le_of_le_of_finite {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} [Module.Finite F q] (hpq : p ≤ q) :
    Module.finrank F p ≤ Module.finrank F q := by
  let p' : Submodule F q := p.comap q.subtype
  have e : p' ≃ₗ[F] p :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hpq x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq]
  exact Submodule.finrank_le p'

/-- Strict monotonicity of `Module.finrank` for submodules when the larger submodule is finite. -/
private theorem finrank_lt_of_lt_of_finite {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} [Module.Finite F q] (hpq : p < q) :
    Module.finrank F p < Module.finrank F q := by
  let p' : Submodule F q := p.comap q.subtype
  have e : p' ≃ₗ[F] p :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hpq.le x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq]
  have hne : p' ≠ ⊤ := by
    intro htop
    rcases IsConcreteLE.exists_of_lt hpq with ⟨x, hxq, hxp⟩
    have hxtop : (⟨x, hxq⟩ : q) ∈ (⊤ : Submodule F q) := trivial
    rw [← htop] at hxtop
    exact hxp hxtop
  exact Submodule.finrank_lt hne

/-- Equality of submodules from inclusion and equal `finrank` when the larger is finite. -/
private theorem eq_of_le_of_finrank_eq_of_finite {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V]
    {p q : Submodule F V} [Module.Finite F q]
    (hpq : p ≤ q) (hdim : Module.finrank F p = Module.finrank F q) :
    p = q := by
  by_contra hne
  exact (finrank_lt_of_lt_of_finite (lt_of_le_of_ne hpq hne)).ne hdim

@[simp]
theorem affineDim_empty (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] :
    affineDim F (∅ : Finset V) = 0 := by
  rw [affineDim_def, Finset.coe_empty, vectorSpan_empty, finrank_bot]

@[simp]
theorem affineDim_singleton (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (x : V) :
    affineDim F ({x} : Finset V) = 0 := by
  rw [affineDim_def, Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

theorem affineDim_mono (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {T S : Finset V} (hTS : T ⊆ S) :
    affineDim F T ≤ affineDim F S := by
  rw [affineDim_def, affineDim_def]
  have : Module.Finite F (vectorSpan F (S : Set V)) := finite_vectorSpan_finset F S
  exact finrank_le_of_le_of_finite (vectorSpan_mono F (Finset.coe_subset.mpr hTS))

/-- The affine dimension of a finite set equals the dimension of the linear span of differences
relative to any base point in the set. -/
theorem affineDim_eq_finrank_span_sub (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {S : Finset V} {x : V} (hx : x ∈ S) :
    affineDim F S = Module.finrank F (Submodule.span F ((fun y ↦ y - x) '' (S : Set V))) := by
  rw [affineDim_def, vectorSpan_finset_eq_span_sub F hx]

theorem affineDim_eq_finrank_span_of_zero_mem (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {S : Finset V} (h0 : (0 : V) ∈ S) :
    affineDim F S = Module.finrank F (Submodule.span F (S : Set V)) := by
  rw [affineDim_eq_finrank_span_sub F h0]
  have himg : (fun y : V ↦ y - 0) '' (S : Set V) = (S : Set V) := by
    ext v
    simp
  rw [himg]

theorem affineDim_le_card_sub_one (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (S : Finset V) :
    affineDim F S ≤ S.card - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [affineDim_eq_finrank_span_sub F hx]
    have hspan :
        Submodule.span F ((fun y ↦ y - x) '' (S : Set V)) =
          Submodule.span F (((S.erase x).image (· - x) : Finset V) : Set V) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨y, hyS, rfl⟩
        by_cases hyx : y = x
        · subst hyx
          simp
        · apply Submodule.subset_span
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hyS⟩, rfl⟩)
      · apply Submodule.span_mono
        rintro _ hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
        exact ⟨y, Finset.mem_of_mem_erase hy, rfl⟩
    rw [hspan]
    calc
      Module.finrank F (Submodule.span F (((S.erase x).image (· - x) : Finset V) : Set V))
          ≤ ((S.erase x).image (· - x)).card := finrank_span_finset_le_card _
      _ ≤ (S.erase x).card := Finset.card_image_le
      _ = S.card - 1 := Finset.card_erase_of_mem hx

/-- Helper extracting a finite linearly independent spanning subset from a finite set. -/
theorem exists_finset_linearIndependent_span (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (A : Finset V) :
    ∃ B : Finset V, B ⊆ A ∧ LinearIndependent F (fun b : B ↦ (b : V)) ∧
      Submodule.span F (B : Set V) = Submodule.span F (A : Set V) ∧
      B.card = Module.finrank F (Submodule.span F (A : Set V)) := by
  classical
  rcases exists_linearIndependent F (A : Set V) with ⟨s, hsA, hspan, hli⟩
  have hsfin : s.Finite := A.finite_toSet.subset hsA
  let B : Finset V := hsfin.toFinset
  have hBcoe : (B : Set V) = s := hsfin.coe_toFinset
  have hBA : B ⊆ A := by
    intro v hv
    exact Finset.mem_coe.mp (hsA (hBcoe ▸ Finset.mem_coe.mpr hv))
  have hliB : LinearIndependent F (fun b : B ↦ (b : V)) :=
    hli.comp (fun b ↦ ⟨b.1, hBcoe ▸ Finset.mem_coe.mpr b.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hspanB : Submodule.span F (B : Set V) = Submodule.span F (A : Set V) := by
    rw [hBcoe, hspan]
  have hcard : B.card = Module.finrank F (Submodule.span F (A : Set V)) := by
    rw [← hspanB]
    have hfin := finrank_span_eq_card hliB
    have hr : Set.range (fun b : B ↦ (b : V)) = (B : Set V) := by
      ext v
      simp
    rw [hr, Fintype.card_coe] at hfin
    exact hfin.symm
  exact ⟨B, hBA, hliB, hspanB, hcard⟩

/-- Equivalence of `affineDim` with the minimum cardinality minus one of an affinely spanning
subset. -/
theorem affineDim_eq_sInf_card_sub_one (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {S : Finset V} (hS : S.Nonempty) :
    affineDim F S =
      sInf {d : ℕ | ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ T.card - 1 = d ∧
        (S : Set V) ⊆ (affineSpan F (T : Set V) : Set V)} := by
  classical
  set A : Set ℕ :=
    {d : ℕ | ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ T.card - 1 = d ∧
      (S : Set V) ⊆ (affineSpan F (T : Set V) : Set V)}
  have hA_ne : A.Nonempty :=
    ⟨S.card - 1, S, Finset.Subset.rfl, hS, rfl, subset_affineSpan F (S : Set V)⟩
  apply le_antisymm
  · refine le_csInf hA_ne ?_
    rintro d ⟨T, _, _, rfl, hST⟩
    have haff : affineSpan F (S : Set V) ≤ affineSpan F (T : Set V) :=
      affineSpan_le.mpr hST
    have hdir : vectorSpan F (S : Set V) ≤ vectorSpan F (T : Set V) := by
      simpa [direction_affineSpan] using AffineSubspace.direction_le haff
    have : Module.Finite F (vectorSpan F (T : Set V)) := finite_vectorSpan_finset F T
    exact (finrank_le_of_le_of_finite hdir).trans (affineDim_le_card_sub_one F T)
  · apply Nat.sInf_le
    rcases hS with ⟨x, hx⟩
    let D : Finset V := S.image (· - x)
    rcases exists_finset_linearIndependent_span F D with ⟨B, hBD, hliB, hspanB, hcardB⟩
    let T₀ : Finset V := B.image (· + x)
    let T : Finset V := insert x T₀
    have h0notB : (0 : V) ∉ B := by
      intro h0
      exact hliB.ne_zero ⟨0, h0⟩ rfl
    have hxnotT₀ : x ∉ T₀ := by
      intro hxT₀
      rcases Finset.mem_image.mp hxT₀ with ⟨b, hbB, hbx⟩
      have hb0 : b = 0 := by
        simpa using congrArg (· - x) hbx
      exact h0notB (hb0 ▸ hbB)
    have hTS : T ⊆ S := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvT₀
      · exact hx
      · rcases Finset.mem_image.mp hvT₀ with ⟨b, hbB, rfl⟩
        rcases Finset.mem_image.mp (hBD hbB) with ⟨y, hyS, rfl⟩
        simpa [sub_add_cancel] using hyS
    have hTcard : T.card - 1 = affineDim F S := by
      rw [Finset.card_insert_of_notMem hxnotT₀,
        Finset.card_image_of_injective B (add_left_injective x), Nat.add_sub_cancel, hcardB,
        affineDim_eq_finrank_span_sub F hx]
      dsimp only [D]
      rw [Finset.coe_image]
    have hST : (S : Set V) ⊆ (affineSpan F (T : Set V) : Set V) := by
      intro y hyS
      have hyD : y - x ∈ D := Finset.mem_image.mpr ⟨y, hyS, rfl⟩
      have hySpanB : y - x ∈ Submodule.span F (B : Set V) := by
        rw [hspanB]
        exact Submodule.subset_span hyD
      have hBsub : (B : Set V) ⊆ (fun z ↦ z - x) '' (T : Set V) := by
        intro b hbB
        refine ⟨b + x, ?_, add_sub_cancel_right b x⟩
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hbB))
      have hyDir : y -ᵥ x ∈ (affineSpan F (T : Set V)).direction := by
        rw [direction_affineSpan, vectorSpan_finset_eq_span_sub F (Finset.mem_insert_self x T₀)]
        exact Submodule.span_mono hBsub hySpanB
      have hxAff : x ∈ affineSpan F (T : Set V) :=
        subset_affineSpan F (T : Set V) (Finset.mem_coe.mpr (Finset.mem_insert_self x T₀))
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hyDir hxAff
    exact ⟨T, hTS, ⟨x, Finset.mem_insert_self x T₀⟩, hTcard, hST⟩

theorem affineDim_insert_le (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (x : V) (S : Finset V) :
    affineDim F (insert x S) ≤ affineDim F S + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  · have hy' : y ∈ insert x S := Finset.mem_insert_of_mem hy
    rw [affineDim_eq_finrank_span_sub F hy', affineDim_eq_finrank_span_sub F hy]
    have hEq :
        Submodule.span F ((fun z ↦ z - y) '' ((insert x S : Finset V) : Set V)) =
          (F ∙ (x - y)) ⊔ Submodule.span F ((fun z ↦ z - y) '' (S : Set V)) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
    rw [hEq]
    have hfin1 : Module.Finite F (F ∙ (x - y)) := inferInstance
    have hfin2 : Module.Finite F (Submodule.span F ((fun z ↦ z - y) '' (S : Set V))) :=
      Module.Finite.span_of_finite F (S.finite_toSet.image (fun z ↦ z - y))
    have hsup :
        Module.finrank F
            ↥((F ∙ (x - y)) ⊔ Submodule.span F ((fun z ↦ z - y) '' (S : Set V))) ≤
          Module.finrank F ↥(F ∙ (x - y)) +
            Module.finrank F ↥(Submodule.span F ((fun z ↦ z - y) '' (S : Set V))) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (F ∙ (x - y)) (Submodule.span F ((fun z ↦ z - y) '' (S : Set V)))
      omega
    have hline : Module.finrank F ↥(F ∙ (x - y)) ≤ 1 := by
      by_cases hxy : x - y = 0
      · rw [hxy, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · rw [finrank_span_singleton hxy]
    omega

theorem affineDim_union_le (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (A B : Finset V) :
    affineDim F (A ∪ B) ≤ affineDim F A + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem hb]
    exact (affineDim_insert_le F b (A ∪ B)).trans (by omega)

/-- Translation invariance of affine dimension. -/
theorem affineDim_image_sub (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (S : Finset V) (v₀ : V) :
    affineDim F (S.image (· - v₀)) = affineDim F S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hx' : x - v₀ ∈ S.image (· - v₀) := Finset.mem_image_of_mem _ hx
    rw [affineDim_eq_finrank_span_sub F hx', affineDim_eq_finrank_span_sub F hx]
    have himg : (fun y ↦ y - (x - v₀)) '' ((S.image (· - v₀) : Finset V) : Set V) =
        (fun y ↦ y - x) '' (S : Set V) := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
        exact ⟨y, hyS, by abel⟩
      · rintro ⟨y, hyS, rfl⟩
        exact ⟨y - v₀, ⟨y, hyS, rfl⟩, by abel⟩
    rw [himg]

/-- Extraction of `t` linearly independent differences from a nonempty finite set of affine
dimension `t`. -/
theorem exists_linearIndependent_sub_of_affineDim (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] {S : Finset V} {t : ℕ}
    (hS : S.Nonempty) (ht : affineDim F S = t) :
    ∃ g₀ ∈ S, ∃ g : Fin t → V, (∀ u, g u ∈ S) ∧ LinearIndependent F (fun u ↦ g u - g₀) := by
  classical
  rcases hS with ⟨g₀, hg₀⟩
  let D : Finset V := S.image (· - g₀)
  rcases exists_finset_linearIndependent_span F D with ⟨B, hBD, hliB, _, hcardB⟩
  have hBt : B.card = t := by
    rw [hcardB, ← ht, affineDim_eq_finrank_span_sub F hg₀, ← Finset.coe_image]
  let e : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hBt)).symm
  refine ⟨g₀, hg₀, fun u ↦ (e u : V) + g₀, ?_, ?_⟩
  · intro u
    rcases Finset.mem_image.mp (hBD (e u).2) with ⟨y, hyS, hy⟩
    dsimp only
    rw [← hy, sub_add_cancel]
    exact hyS
  · have hfn : (fun u : Fin t ↦ ((e u : V) + g₀) - g₀) = fun u ↦ (e u : V) := by
      funext u
      exact add_sub_cancel_right _ _
    rw [hfn]
    exact hliB.comp e e.injective

/-! ### Hyperedge loss function -/

/-- The geometric loss of a hyperedge `e`, measuring the deficit of its affine dimension below
its hyperedge weight. -/
noncomputable def hyperedgeLoss (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (e : Finset V) : ℕ :=
  hyperedgeWeight e - affineDim F e

theorem hyperedgeLoss_def (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (e : Finset V) :
    hyperedgeLoss F e = hyperedgeWeight e - affineDim F e := by
  rw [hyperedgeLoss]

@[simp]
theorem hyperedgeLoss_empty (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] :
    hyperedgeLoss F (∅ : Finset V) = 0 := by
  simp [hyperedgeLoss_def]

@[simp]
theorem hyperedgeLoss_singleton (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (v : V) :
    hyperedgeLoss F ({v} : Finset V) = 0 := by
  simp [hyperedgeLoss_def]

theorem affineDim_add_hyperedgeLoss (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (e : Finset V) :
    affineDim F e + hyperedgeLoss F e = hyperedgeWeight e := by
  rw [hyperedgeLoss_def]
  exact Nat.add_sub_of_le (affineDim_le_card_sub_one F e)

theorem hyperedgeLoss_eq_max_int (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] (e : Finset V) :
    (hyperedgeLoss F e : ℤ) = max 0 ((e.card : ℤ) - 1 - (affineDim F e : ℤ)) := by
  rcases e.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : 1 ≤ e.card := Finset.card_pos.mpr hne
    have hle : affineDim F e ≤ e.card - 1 := affineDim_le_card_sub_one F e
    rw [hyperedgeLoss_def, hyperedgeWeight_def]
    omega

theorem hyperedgeLoss_image_sub (F : Type*) {V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [DecidableEq V] (e : Finset V) (v₀ : V) :
    hyperedgeLoss F (e.image (· - v₀)) = hyperedgeLoss F e := by
  rw [hyperedgeLoss_def, hyperedgeLoss_def,
    hyperedgeWeight_image_of_injective sub_left_injective, affineDim_image_sub]

end

end Papers.arxiv_2408_15925
