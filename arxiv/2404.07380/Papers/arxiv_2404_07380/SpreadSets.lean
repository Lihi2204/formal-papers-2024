module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.Additive.BohrDilationBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Papers.arxiv_2404_07380.Defs

/-!
# Spread Sets, Simultaneous Spreadness, and $L^\infty$ Convolution Bounds

This module formalizes Section 2.2 (`ostuni_2025.tex`, lines 258–260) and Section 2.3
(`ostuni_2025.tex`, lines 314–384) of `arXiv:2404.07380`:

- Sub-Bohr dilation preservation (`obs:subbohrdil`): `subBohr_dilate_le_and_subset`.
- `(r, λ)`-spread sets in $\mathbb{F}_q^n$ (`def:og_spread`): `IsSpreadFF`.
- `(r, λ)`-simultaneously spread collections in $\mathbb{F}_q^n$ (`def:sim_spread_ff`):
  `IsSimSpreadFF` (and relative to an ambient subspace `W`, `ostuni_2025.tex:333`).
- `(r, δ, λ)`-simultaneously spread collections in a regular Bohr set `B` (`def:sim_spread_int`):
  `IsSimSpreadBohr`.
- $L^\infty$-norm convolution bounds for simultaneously spread collections (`lem:inftospread_ff`,
  `lem:inftospread`): `expectLinfNorm_expectConv_le_of_isSimSpreadFF` and
  `expectLinfNorm_expectConv_le_of_isSimSpreadBohr`.

## Main declarations

- `Papers.arxiv_2404_07380.subBohr_dilate_le_and_subset`
- `Papers.arxiv_2404_07380.IsSpreadFF`
- `Papers.arxiv_2404_07380.IsSimSpreadFF`, `IsSimSpreadSubspace`,
  `isSimSpreadSubspace_iff_isSimSpreadFF`
- `Papers.arxiv_2404_07380.IsSimSpreadBohr`
- `Papers.arxiv_2404_07380.expectLinfNorm_expectConv_le_of_isSimSpreadFF`
- `Papers.arxiv_2404_07380.expectLinfNorm_expectConv_le_of_isSimSpreadBohr`
- Concrete finite-field and Bohr witnesses (`zmodTwoFinThree_univ_isSpreadFF`,
  `zmodElevenRegularBohr_isSimSpreadBohr`)

## Source correspondence

- Observation `\label{obs:subbohrdil}` (`ostuni_2025.tex:258-260`):
  `subBohr_dilate_le_and_subset`
- Definition `\label{def:og_spread}` (`ostuni_2025.tex:317-323`): `IsSpreadFF`
- Definition `\label{def:sim_spread_ff}` (`ostuni_2025.tex:326-332`): `IsSimSpreadFF`
- Definition `\label{def:sim_spread_int}` (`ostuni_2025.tex:337-344`): `IsSimSpreadBohr`
- Lemma `\label{lem:inftospread_ff}` (`ostuni_2025.tex:348-353`):
  `expectLinfNorm_expectConv_le_of_isSimSpreadFF`
- Lemma `\label{lem:inftospread}` (`ostuni_2025.tex:367-372`):
  `expectLinfNorm_expectConv_le_of_isSimSpreadBohr`

## Formalization notes

- Lemma `\label{lem:inftospread}` (`ostuni_2025.tex:368`) writes `\eps \in (0,1)` instead of
  `\delta \in (0,1)` for the parameter `δ` referenced in `\mu(B') \ge \delta \mu(B)`.
  We formalize `expectLinfNorm_expectConv_le_of_isSimSpreadBohr` with `0 < δ`, `δ < 1`
  (and `0 < ∑ i ∈ S, (|A_i| / |G|)^2` since `α⁻¹` multiplies `F'` in the statement).
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Sub-Bohr Dilation Observation (`obs:subbohrdil`) -/

section SubBohrDil

/-- Sub-Bohr dilation inclusion (`obs:subbohrdil`): if `B' ≤ B` are Bohr specifications on `G` and
`0 < ρ`, then `B'.dilate ρ ≤ B.dilate ρ` and `(B'.dilate ρ).toFinset ⊆ (B.dilate ρ).toFinset`. -/
theorem subBohr_dilate_le_and_subset {G : Type*} [AddCommGroup G] [Fintype G]
    {B' B : BohrSpec G} (h : B' ≤ B) {ρ : ℝ} (hρ : 0 < ρ) :
    B'.dilate ρ ≤ B.dilate ρ ∧ (B'.dilate ρ).toFinset ⊆ (B.dilate ρ).toFinset :=
  ⟨BohrSpec.subBohr_dilate h hρ.le,
    BohrSpec.subBohr_toFinset_subset (BohrSpec.subBohr_dilate h hρ.le)⟩

end SubBohrDil

/-! ### Spreadness Definitions (`def:og_spread`, `def:sim_spread_ff`, `def:sim_spread_int`) -/

section SpreadDefs

/-- A subset `A ⊆ E` of a finite-dimensional vector space `E` over a field `F` is
`(r, lam)`-spread (`def:og_spread`) if for every subspace `V ≤ E` of codimension
`dim_F(E / V) ≤ r` and every shift `x ∈ E`, `|(A - x) ∩ V| / |V| ≤ lam * |A| / |E|`. -/
def IsSpreadFF {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
    [DecidableEq E] (r : ℕ) (lam : ℝ) (A : Finset E) : Prop :=
  ∀ V : Submodule F E, Module.finrank F (E ⧸ V) ≤ r → ∀ x : E,
    let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
    (#((-x +ᵥ A) ∩ Vf) : ℝ) / (#Vf : ℝ) ≤ lam * ((#A : ℝ) / (Fintype.card E : ℝ))

theorem isSpreadFF_def {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [Fintype E] [DecidableEq E] (r : ℕ) (lam : ℝ) (A : Finset E) :
    IsSpreadFF (F := F) r lam A ↔
      ∀ V : Submodule F E, Module.finrank F (E ⧸ V) ≤ r → ∀ x : E,
        let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
        (#((-x +ᵥ A) ∩ Vf) : ℝ) / (#Vf : ℝ) ≤ lam * ((#A : ℝ) / (Fintype.card E : ℝ)) := by
  rfl

/-- A collection `{A_i}_{i ∈ S}` of subsets of `E` is `(r, lam)`-simultaneously spread
(`def:sim_spread_ff`) if for every subspace `V ≤ E` of codimension `≤ r` and all shifts
`{x_i}_{i ∈ S}`,
`∑ i ∈ S, (|(A_i - x_i) ∩ V| / |V|)^2 ≤ lam * ∑ i ∈ S, (|A_i| / |E|)^2`. -/
def IsSimSpreadFF {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
    [DecidableEq E] {ι : Type*} (S : Finset ι) (r : ℕ) (lam : ℝ) (col : ι → Finset E) : Prop :=
  ∀ V : Submodule F E, Module.finrank F (E ⧸ V) ≤ r → ∀ x : ι → E,
    let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
    ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ Vf) : ℝ) / (#Vf : ℝ)) ^ 2 ≤
      lam * ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card E : ℝ)) ^ 2

theorem isSimSpreadFF_def {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [Fintype E] [DecidableEq E] {ι : Type*} (S : Finset ι) (r : ℕ) (lam : ℝ)
    (col : ι → Finset E) :
    IsSimSpreadFF (F := F) S r lam col ↔
      ∀ V : Submodule F E, Module.finrank F (E ⧸ V) ≤ r → ∀ x : ι → E,
        let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
        ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ Vf) : ℝ) / (#Vf : ℝ)) ^ 2 ≤
          lam * ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card E : ℝ)) ^ 2 := by
  rfl

/-- Relative version of `(r, lam)`-simultaneous spreadness for a collection `{A_i}_{i ∈ S}` of
subsets of a subspace `W ≤ E` (`ostuni_2025.tex:333`), stated intrinsically via `W`. -/
def IsSimSpreadSubspace {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [Fintype E] [DecidableEq E] (W : Submodule F E) {ι : Type*} (S : Finset ι) (r : ℕ)
    (lam : ℝ) (col : ι → Finset E) : Prop :=
  ∀ U : Submodule F W, Module.finrank F (W ⧸ U) ≤ r → ∀ x : ι → W,
    let Uf : Finset E := ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset
    ∑ i ∈ S, ((#((- (x i : E) +ᵥ col i) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 ≤
      lam * ∑ i ∈ S, ((#(col i) : ℝ) / (Nat.card W : ℝ)) ^ 2

theorem isSimSpreadSubspace_def {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    [Fintype E] [DecidableEq E] (W : Submodule F E) {ι : Type*} (S : Finset ι) (r : ℕ)
    (lam : ℝ) (col : ι → Finset E) :
    IsSimSpreadSubspace W S r lam col ↔
      ∀ U : Submodule F W, Module.finrank F (W ⧸ U) ≤ r → ∀ x : ι → W,
        let Uf : Finset E := ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset
        ∑ i ∈ S, ((#((- (x i : E) +ᵥ col i) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 ≤
          lam * ∑ i ∈ S, ((#(col i) : ℝ) / (Nat.card W : ℝ)) ^ 2 := by
  rfl

/-- Equivalence between `IsSimSpreadSubspace W` and `IsSimSpreadFF` on `W` when every
`col i ⊆ W` (`ostuni_2025.tex:333`). -/
theorem isSimSpreadSubspace_iff_isSimSpreadFF {F : Type*} [Field F]
    {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
    (W : Submodule F E) [Fintype W] {ι : Type*} (S : Finset ι) (r : ℕ) (lam : ℝ)
    (col : ι → Finset E) (hsub : ∀ i ∈ S, ∀ y ∈ col i, y ∈ W) :
    IsSimSpreadSubspace W S r lam col ↔
      IsSimSpreadFF (F := F) (E := W) S r lam fun i ↦
        (col i).preimage Subtype.val (Subtype.val_injective.injOn) := by
  classical
  let projCol : ι → Finset W :=
    fun i ↦ (col i).preimage Subtype.val (Subtype.val_injective.injOn)
  have hcol_card : ∀ i ∈ S, #(projCol i) = #(col i) := by
    intro i hi
    have hmap : (projCol i).image Subtype.val = col i := by
      ext y
      simp only [projCol, Finset.mem_image, Finset.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hsub i hi y hy, hy⟩⟩
    rw [← hmap, Finset.card_image_of_injective _ Subtype.val_injective]
  have hinter_card : ∀ (U : Submodule F W) (x : W) (i : ι),
      #((-x +ᵥ projCol i) ∩ (Set.toFinite (U : Set W)).toFinset) =
        #((- (x : E) +ᵥ col i) ∩ ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset) := by
    intro U x i
    let UfW : Finset W := (Set.toFinite (U : Set W)).toFinset
    let UfE : Finset E := ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset
    have hmap : ((-x +ᵥ projCol i) ∩ UfW).image Subtype.val = (- (x : E) +ᵥ col i) ∩ UfE := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_vadd_finset, projCol,
        Finset.mem_preimage, UfW, UfE, Set.Finite.mem_toFinset, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨w, ⟨⟨a, ha, ha_eq⟩, hwU⟩, rfl⟩
        refine ⟨⟨(a : E), ha, ?_⟩, w, hwU, rfl⟩
        have hval : (a : E) - (x : E) = (w : E) := by
          have := congr_arg Subtype.val ha_eq
          simpa [vadd_eq_add, sub_eq_add_neg, add_comm] using this
        rw [vadd_eq_add, ← hval]
        abel
      · rintro ⟨⟨a, ha, ha_eq⟩, w, hwU, rfl⟩
        have haW : a ∈ W := by
          rw [vadd_eq_add] at ha_eq
          have : a = (x : E) + (w : E) := by
            calc
              a = (x : E) + (-(x : E) + a) := by abel
              _ = (x : E) + (w : E) := by rw [ha_eq]
          rw [this]
          exact W.add_mem x.2 w.2
        refine ⟨w, ⟨⟨⟨a, haW⟩, ha, ?_⟩, hwU⟩, rfl⟩
        apply Subtype.ext
        simpa [vadd_eq_add] using ha_eq
    rw [← hmap, Finset.card_image_of_injective _ Subtype.val_injective]
  have hU_card : ∀ U : Submodule F W,
      #((Set.toFinite (U : Set W)).toFinset) =
        #(((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset) := by
    intro U
    have hmap : ((Set.toFinite (U : Set W)).toFinset).image Subtype.val =
        ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset := by
      ext y
      simp [SetLike.mem_coe]
    rw [← hmap, Finset.card_image_of_injective _ Subtype.val_injective]
  have hrhs_eq :
      ∑ i ∈ S, ((#(projCol i) : ℝ) / (Fintype.card W : ℝ)) ^ 2 =
        ∑ i ∈ S, ((#(col i) : ℝ) / (Nat.card W : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hcol_card i hi, Nat.card_eq_fintype_card]
  have hlhs_eq : ∀ (U : Submodule F W) (x : ι → W),
      ∑ i ∈ S, ((#((-x i +ᵥ projCol i) ∩ (Set.toFinite (U : Set W)).toFinset) : ℝ) /
          (#((Set.toFinite (U : Set W)).toFinset) : ℝ)) ^ 2 =
        ∑ i ∈ S, ((#((-(x i : E) +ᵥ col i) ∩
            ((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset) : ℝ) /
          (#(((Subtype.val '' (U : Set W)) |> Set.toFinite).toFinset) : ℝ)) ^ 2 := by
    intro U x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinter_card U (x i) i, hU_card U]
  rw [isSimSpreadSubspace_def, isSimSpreadFF_def]
  constructor <;> intro h U hU x
  · dsimp only at *
    dsimp only [projCol] at hlhs_eq hrhs_eq
    rw [hlhs_eq U x, hrhs_eq]
    exact h U hU x
  · dsimp only at *
    dsimp only [projCol] at hlhs_eq hrhs_eq
    rw [← hlhs_eq U x, ← hrhs_eq]
    exact h U hU x

/-- A collection `{A_i}_{i ∈ S}` of subsets of a regular Bohr set `B` is
`(r, δ, lam)`-simultaneously spread in `B` (`def:sim_spread_int`) if for every regular sub-Bohr
specification `B' ≤ B` of rank `≤ B.rank + r` and cardinality `|B'| ≥ δ * |B|`, and every choice
of shifts `{x_i}_{i ∈ S}`,
`∑ i ∈ S, (|(A_i - x_i) ∩ B'| / |B'|)^2 ≤ lam * ∑ i ∈ S, (|A_i| / |B|)^2`. -/
def IsSimSpreadBohr {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : BohrSpec G) {ι : Type*} (S : Finset ι) (r : ℕ) (δ lam : ℝ)
    (col : ι → Finset G) : Prop :=
  ∀ B' : BohrSpec G, B'.IsRegular → B' ≤ B → B'.rank ≤ B.rank + r →
    δ * (#B.toFinset : ℝ) ≤ (#B'.toFinset : ℝ) → ∀ x : ι → G,
      ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2 ≤
        lam * ∑ i ∈ S, ((#(col i) : ℝ) / (#B.toFinset : ℝ)) ^ 2

theorem isSimSpreadBohr_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : BohrSpec G) {ι : Type*} (S : Finset ι) (r : ℕ) (δ lam : ℝ)
    (col : ι → Finset G) :
    IsSimSpreadBohr B S r δ lam col ↔
      ∀ B' : BohrSpec G, B'.IsRegular → B' ≤ B → B'.rank ≤ B.rank + r →
        δ * (#B.toFinset : ℝ) ≤ (#B'.toFinset : ℝ) → ∀ x : ι → G,
          ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2 ≤
            lam * ∑ i ∈ S, ((#(col i) : ℝ) / (#B.toFinset : ℝ)) ^ 2 := by
  rfl

end SpreadDefs

/-! ### $L^\infty$ Convolution Bounds (`lem:inftospread_ff`, `lem:inftospread`) -/

section LinfToSpread

private lemma neg_mem_of_neg_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {V : Finset G} (hV_sym : -V = V) {x : G} (hx : x ∈ V) : -x ∈ V := by
  rw [← hV_sym]
  exact Finset.mem_neg.mpr ⟨x, hx, rfl⟩

private lemma expectConv_indicatorFun_normalizedIndicator_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A V : Finset G) (hV_sym : -V = V) (z : G) :
    expectConv (indicatorFun A) (normalizedIndicator V) z =
      (#((-z +ᵥ A) ∩ V) : ℝ) / (#V : ℝ) := by
  classical
  by_cases hV : V = ∅
  · simp [hV, expectConv_apply, normalizedIndicator_apply]
  have hV_ne : (#V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hV))
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
  have hcard : (#((-z +ᵥ A) ∩ V) : ℝ) =
      ∑ y : G, indicatorFun A y * (if z - y ∈ V then (1 : ℝ) else 0) := by
    have hfilt : (-z +ᵥ A) ∩ V = (Finset.univ.filter fun y : G ↦ y ∈ A ∧ z - y ∈ V).image
        (fun y ↦ -z + y) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, vadd_eq_add]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hv⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        have hneg_v : -(-z + a) ∈ V := neg_mem_of_neg_eq hV_sym hv
        have heq : z - a = -(-z + a) := by abel
        rwa [heq]
      · rintro ⟨a, ⟨ha, hza⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        have hneg_v : -(z - a) ∈ V := neg_mem_of_neg_eq hV_sym hza
        have heq : -z + a = -(z - a) := by abel
        rwa [heq]
    rw [hfilt, Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ by simpa using h)]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> by_cases hzy : z - y ∈ V <;> simp [indicatorFun_apply, hy, hzy]
  have hsum :
      ∑ y : G, indicatorFun A y * normalizedIndicator V (z - y) =
        ((Fintype.card G : ℝ) / (#V : ℝ)) *
          ∑ y : G, indicatorFun A y * (if z - y ∈ V then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hzy : z - y ∈ V
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hzy)),
        normalizedIndicator_eq_of_mem hzy, mul_one]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hzy h)),
        normalizedIndicator_eq_zero_of_notMem hzy, mul_zero, mul_zero]
  rw [hsum, ← hcard]
  field_simp [hG_ne, hV_ne]

private lemma expectInner_diffConv_self_normalizedIndicator_vadd_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A V : Finset G) (hV_sym : -V = V) (z x_opt : G)
    (hmax : ∀ w : G, (#((-w +ᵥ A) ∩ V) : ℝ) / (#V : ℝ) ≤
      (#((-x_opt +ᵥ A) ∩ V) : ℝ) / (#V : ℝ)) :
    expectInner (diffConv (indicatorFun A) (indicatorFun A))
        (fun y ↦ normalizedIndicator V (z - y)) ≤
      ((#A : ℝ) / (Fintype.card G : ℝ)) *
        ((#((-x_opt +ᵥ A) ∩ V) : ℝ) / (#V : ℝ)) := by
  have hneg_V : ∀ w : G, normalizedIndicator V (z - w) =
      normalizedIndicator (z +ᵥ V) w := by
    intro w
    have hw : z - w ∈ V ↔ w ∈ z +ᵥ V := by
      rw [Finset.mem_vadd_finset]
      constructor
      · intro hzw
        have hmem : -(z - w) ∈ V := neg_mem_of_neg_eq hV_sym hzw
        refine ⟨-(z - w), hmem, ?_⟩
        rw [vadd_eq_add]
        abel
      · rintro ⟨v, hv, hveq⟩
        rw [vadd_eq_add] at hveq
        have heq : z - w = -v := by
          calc
            z - w = z - (z + v) := by rw [hveq]
            _ = -v := by abel
        rw [heq]
        exact neg_mem_of_neg_eq hV_sym hv
    have hcard : #(z +ᵥ V) = #V := Finset.card_vadd_finset z V
    by_cases hmem : z - w ∈ V
    · rw [normalizedIndicator_eq_of_mem hmem, normalizedIndicator_eq_of_mem (hw.mp hmem), hcard]
    · rw [normalizedIndicator_eq_zero_of_notMem hmem,
        normalizedIndicator_eq_zero_of_notMem (fun h' ↦ hmem (hw.mpr h'))]
  simp_rw [hneg_V]
  have hcomm :
      expectInner (diffConv (indicatorFun A) (indicatorFun A))
          (normalizedIndicator (z +ᵥ V)) =
        expectInner (indicatorFun A)
          (expectConv (indicatorFun A) (normalizedIndicator (z +ᵥ V))) := by
    have hadj := expectInner_expectConv_right (indicatorFun A)
      (normalizedIndicator (z +ᵥ V)) (indicatorFun A)
    rw [expectConv_comm] at hadj
    exact hadj.symm
  rw [hcomm]
  have hnorm_le : ∀ w : G,
      expectConv (indicatorFun A) (normalizedIndicator (z +ᵥ V)) w ≤
        (#((-x_opt +ᵥ A) ∩ V) : ℝ) / (#V : ℝ) := by
    intro w
    have hshift :
        expectConv (indicatorFun A) (normalizedIndicator (z +ᵥ V)) w =
          expectConv (indicatorFun A) (normalizedIndicator V) (w - z) := by
      rw [expectConv_apply, expectConv_apply]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      congr 1
      have hmem : (w - y) ∈ z +ᵥ V ↔ (w - z) - y ∈ V := by
        rw [Finset.mem_vadd_finset]
        constructor
        · rintro ⟨v, hv, hveq⟩
          rw [vadd_eq_add] at hveq
          have heq : (w - z) - y = v := by
            calc
              (w - z) - y = (w - y) - z := by abel
              _ = (z + v) - z := by rw [hveq]
              _ = v := by abel
          rwa [heq]
        · rintro hmem
          refine ⟨(w - z) - y, hmem, ?_⟩
          rw [vadd_eq_add]
          abel
      have hcard : #(z +ᵥ V) = #V := Finset.card_vadd_finset z V
      by_cases hm : w - y ∈ z +ᵥ V
      · rw [normalizedIndicator_eq_of_mem hm, normalizedIndicator_eq_of_mem (hmem.mp hm), hcard]
      · rw [normalizedIndicator_eq_zero_of_notMem hm,
          normalizedIndicator_eq_zero_of_notMem (fun h' ↦ hm (hmem.mpr h'))]
    rw [hshift, expectConv_indicatorFun_normalizedIndicator_eq A V hV_sym (w - z)]
    exact hmax (w - z)
  calc
    expectInner (indicatorFun A)
        (expectConv (indicatorFun A) (normalizedIndicator (z +ᵥ V)))
      ≤ expectInner (indicatorFun A)
          (fun _ ↦ (#((-x_opt +ᵥ A) ∩ V) : ℝ) / (#V : ℝ)) := by
          rw [expectInner_comm, expectInner_comm (indicatorFun A)]
          exact expectInner_mono_left hnorm_le (indicatorFun_nonneg A)
    _ = ((#A : ℝ) / (Fintype.card G : ℝ)) *
          ((#((-x_opt +ᵥ A) ∩ V) : ℝ) / (#V : ℝ)) := by
          rw [expectInner_def, ← Finset.expect_mul, expect_indicatorFun]

private lemma expectLinfNorm_expectConv_sum_diffConv_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} (S : Finset ι) (col : ι → Finset G)
    (V : Finset G) (hV_ne : V.Nonempty) (hV_sym : -V = V)
    {α lam normDen : ℝ} (hα : 0 < α) (hnormDen : 0 < normDen)
    (hcard_rel : ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) ^ 2 = α)
    (hspread : ∃ x : ι → G,
      (∀ i ∈ S, ∀ z : G,
        (#((-z +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ) ≤
          (#((-x i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ)) ∧
      ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ)) ^ 2 ≤
        lam * ∑ i ∈ S, ((#(col i) : ℝ) / normDen) ^ 2)
    (hlam : 0 ≤ lam) :
    expectLinfNorm
        (expectConv (fun z ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
          (indicatorFun (col i)) z) (normalizedIndicator V)) ≤
      Real.sqrt lam * ((Fintype.card G : ℝ) / normDen) := by
  classical
  obtain ⟨x_opt, hmax, hsp⟩ := hspread
  have hpoint : ∀ z : G,
      |expectConv (fun w ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
          (indicatorFun (col i)) w) (normalizedIndicator V) z| ≤
        Real.sqrt lam * ((Fintype.card G : ℝ) / normDen) := by
    intro z
    have hnn : 0 ≤ expectConv (fun w ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
        (indicatorFun (col i)) w) (normalizedIndicator V) z := by
      refine expectConv_nonneg (fun w ↦ ?_) (normalizedIndicator_nonneg V) z
      exact mul_nonneg (inv_nonneg.mpr hα.le) (Finset.sum_nonneg fun i _ ↦
        diffConv_nonneg (indicatorFun_nonneg _) (indicatorFun_nonneg _) w)
    rw [abs_of_nonneg hnn]
    have hconv_eq :
        expectConv (fun w ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
            (indicatorFun (col i)) w) (normalizedIndicator V) z =
          α⁻¹ * ∑ i ∈ S,
            expectInner (diffConv (indicatorFun (col i)) (indicatorFun (col i)))
              (fun y ↦ normalizedIndicator V (z - y)) := by
      rw [expectConv_apply]
      have h1 :
          𝔼 y : G, (α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
              (indicatorFun (col i)) y) * normalizedIndicator V (z - y) =
            α⁻¹ * 𝔼 y : G, ∑ i ∈ S, diffConv (indicatorFun (col i)) (indicatorFun (col i)) y *
              normalizedIndicator V (z - y) := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun y _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [h1]
      congr 1
      simp only [Fintype.expect_eq_sum_div_card, Finset.sum_div, expectInner_def]
      rw [Finset.sum_comm]
    have hsum_le :
        ∑ i ∈ S, expectInner (diffConv (indicatorFun (col i)) (indicatorFun (col i)))
            (fun y ↦ normalizedIndicator V (z - y)) ≤
          ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) *
            ((#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ)) :=
      Finset.sum_le_sum fun i hi ↦
        expectInner_diffConv_self_normalizedIndicator_vadd_le (col i) V hV_sym z
          (x_opt i) (hmax i hi)
    have hCS :
        (∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) *
            ((#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ))) ^ 2 ≤
          α * (lam * ∑ i ∈ S, ((#(col i) : ℝ) / normDen) ^ 2) := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun i ↦ (#(col i) : ℝ) / (Fintype.card G : ℝ))
        (fun i ↦ (#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ))
      rw [hcard_rel] at hcs0
      exact hcs0.trans (mul_le_mul_of_nonneg_left hsp hα.le)
    have hsp_rhs :
        ∑ i ∈ S, ((#(col i) : ℝ) / normDen) ^ 2 =
          ((Fintype.card G : ℝ) / normDen) ^ 2 * α := by
      rw [← hcard_rel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hG_ne : (Fintype.card G : ℝ) ≠ 0 := by
        obtain ⟨v⟩ := hV_ne
        exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨v⟩)
      field_simp [hG_ne, hnormDen.ne']
    have hsq :
        (∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) *
            ((#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ))) ^ 2 ≤
          (α * (Real.sqrt lam * ((Fintype.card G : ℝ) / normDen))) ^ 2 := by
      calc
        (∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) *
            ((#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ))) ^ 2
          ≤ α * (lam * ∑ i ∈ S, ((#(col i) : ℝ) / normDen) ^ 2) := hCS
        _ = α * (lam * (((Fintype.card G : ℝ) / normDen) ^ 2 * α)) := by rw [hsp_rhs]
        _ = (α * (Real.sqrt lam * ((Fintype.card G : ℝ) / normDen))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hlam]
            ring
    have hroot :
        ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) *
            ((#((-x_opt i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ)) ≤
          α * (Real.sqrt lam * ((Fintype.card G : ℝ) / normDen)) :=
      le_of_sq_le_sq hsq (mul_nonneg hα.le (mul_nonneg (Real.sqrt_nonneg lam)
        (div_nonneg (Nat.cast_nonneg _) hnormDen.le)))
    calc
      expectConv (fun w ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
          (indicatorFun (col i)) w) (normalizedIndicator V) z
        = α⁻¹ * ∑ i ∈ S,
            expectInner (diffConv (indicatorFun (col i)) (indicatorFun (col i)))
              (fun y ↦ normalizedIndicator V (z - y)) := hconv_eq
      _ ≤ α⁻¹ * (α * (Real.sqrt lam * ((Fintype.card G : ℝ) / normDen))) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans hroot) (inv_nonneg.mpr hα.le)
      _ = Real.sqrt lam * ((Fintype.card G : ℝ) / normDen) := by
            field_simp [hα.ne']
  rw [expectLinfNorm_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ hpoint z

private lemma exists_max_shift_inter {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {ι : Type*} (S : Finset ι) (col : ι → Finset G) (V : Finset G) :
    ∃ x : ι → G, ∀ i ∈ S, ∀ z : G,
      (#((-z +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ) ≤ (#((-x i +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ) := by
  classical
  let instF : Fintype G := Fintype.ofFinite G
  have hmem : ∀ i : ι, ∃ x₀ : G, ∀ z : G,
      (#((-z +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ) ≤ (#((-x₀ +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ) := by
    intro i
    have hne : (@Finset.univ G instF).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (@Finset.univ G instF)
      (fun z ↦ (#((-z +ᵥ col i) ∩ V) : ℝ) / (#V : ℝ)) hne
    exact ⟨x₀, fun z ↦ hx₀ z (@Finset.mem_univ G instF z)⟩
  choose x hx using hmem
  exact ⟨x, fun i _ z ↦ hx i z⟩

/-- **Finite-field $L^\infty$ spreadness bound** (`lem:inftospread_ff`): if `{A_i}_{i ∈ S}` is
`(r, lam)`-simultaneously spread in `E` with `α = ∑ i ∈ S, (|A_i| / |E|)^2 > 0` (`r ≥ 1`,
`lam > 1`), then for every subspace `V ≤ E` of codimension `≤ r`,
`‖(α⁻¹ * ∑ i ∈ S, 1_{A_i} ∘ 1_{A_i}) * μ_V‖_∞ ≤ √lam`. -/
theorem expectLinfNorm_expectConv_le_of_isSimSpreadFF
    {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
    [DecidableEq E] {ι : Type*} {S : Finset ι} {r : ℕ} (hr : 1 ≤ r) {lam : ℝ} (hlam : 1 < lam)
    {col : ι → Finset E} (hsp : IsSimSpreadFF (F := F) S r lam col)
    {α : ℝ} (hα : α = ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card E : ℝ)) ^ 2) (hα_pos : 0 < α)
    (V : Submodule F E) (hV : Module.finrank F (E ⧸ V) ≤ r) :
    let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
    expectLinfNorm
        (expectConv (fun z ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
          (indicatorFun (col i)) z) (normalizedIndicator Vf)) ≤
      Real.sqrt lam := by
  classical
  have hr_pos : 0 < r := hr
  intro Vf
  have hV_ne : Vf.Nonempty := ⟨0, by simp [Vf]⟩
  have hV_sym : -Vf = Vf := by
    ext x
    simp [Vf]
  have hG_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr (@Fintype.card_pos E _ ⟨0⟩)
  obtain ⟨x_opt, hmax⟩ := exists_max_shift_inter S col Vf
  have hspread : ∃ x : ι → E,
      (∀ i ∈ S, ∀ z : E,
        (#((-z +ᵥ col i) ∩ Vf) : ℝ) / (#Vf : ℝ) ≤
          (#((-x i +ᵥ col i) ∩ Vf) : ℝ) / (#Vf : ℝ)) ∧
      ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ Vf) : ℝ) / (#Vf : ℝ)) ^ 2 ≤
        lam * ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card E : ℝ)) ^ 2 :=
    ⟨x_opt, hmax, hsp V hV x_opt⟩
  have hbound := expectLinfNorm_expectConv_sum_diffConv_le S col Vf hV_ne hV_sym hα_pos hG_pos
    hα.symm hspread (by linarith : 0 ≤ lam)
  rw [div_self hG_pos.ne', mul_one] at hbound
  exact hbound

/-- **Bohr-set $L^\infty$ spreadness bound** (`lem:inftospread`): if `{A_i}_{i ∈ S}` is
`(r, δ, lam)`-simultaneously spread in a regular Bohr set `B` with `0 < δ < 1`, `r ≥ 1`, `lam > 1`,
and `α = ∑ i ∈ S, (|A_i| / |G|)^2 > 0`, then for every regular sub-Bohr set `B' ≤ B` of rank
`≤ B.rank + r` and cardinality `|B'| ≥ δ * |B|`,
`‖(α⁻¹ * ∑ i ∈ S, 1_{A_i} ∘ 1_{A_i}) * μ_{B'}‖_∞ ≤ √lam * (|G| / |B|)`. -/
theorem expectLinfNorm_expectConv_le_of_isSimSpreadBohr
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : BohrSpec G} {ι : Type*} {S : Finset ι} {r : ℕ} (hr : 1 ≤ r)
    {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 1 < lam)
    {col : ι → Finset G} (hsp : IsSimSpreadBohr B S r δ lam col)
    {α : ℝ} (hα : α = ∑ i ∈ S, ((#(col i) : ℝ) / (Fintype.card G : ℝ)) ^ 2) (hα_pos : 0 < α)
    {B' : BohrSpec G} (hB' : B'.IsRegular) (hle : B' ≤ B) (hrk : B'.rank ≤ B.rank + r)
    (hsize : δ * (#B.toFinset : ℝ) ≤ (#B'.toFinset : ℝ)) :
    expectLinfNorm
        (expectConv (fun z ↦ α⁻¹ * ∑ i ∈ S, diffConv (indicatorFun (col i))
          (indicatorFun (col i)) z) (normalizedIndicator B'.toFinset)) ≤
      Real.sqrt lam * ((Fintype.card G : ℝ) / (#B.toFinset : ℝ)) := by
  classical
  have hr_pos : 0 < r := hr
  have hδ_lt : 0 < 1 - δ := sub_pos.mpr hδ1
  have hδ_pos : 0 < δ := hδ0
  have hB_pos : (0 : ℝ) < #B.toFinset := Nat.cast_pos.mpr B.card_toFinset_pos
  have hB'_ne : B'.toFinset.Nonempty := B'.toFinset_nonempty
  have hB'_sym : -B'.toFinset = B'.toFinset := B'.neg_toFinset
  obtain ⟨x_opt, hmax⟩ := exists_max_shift_inter S col B'.toFinset
  have hspread : ∃ x : ι → G,
      (∀ i ∈ S, ∀ z : G,
        (#((-z +ᵥ col i) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ) ≤
          (#((-x i +ᵥ col i) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ∧
      ∑ i ∈ S, ((#((-x i +ᵥ col i) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2 ≤
        lam * ∑ i ∈ S, ((#(col i) : ℝ) / (#B.toFinset : ℝ)) ^ 2 :=
    ⟨x_opt, hmax, hsp B' hB' hle hrk hsize x_opt⟩
  exact expectLinfNorm_expectConv_sum_diffConv_le S col B'.toFinset hB'_ne hB'_sym hα_pos hB_pos
    hα.symm hspread (by linarith : 0 ≤ lam)

end LinfToSpread

/-! ### Non-Degenerate Spreadness Witnesses -/

section Witnesses

/-- Non-degenerate Bohr simultaneous spreadness witness on `G = ZMod 11`: taking
`B = AddChar.zmodElevenRegularBohr` (`|B| = 3`) and a singleton collection `col 0 = {0}`,
every regular sub-Bohr set `B' ≤ B` has `0 ∈ B'`, so
`|(-x +ᵥ {0}) ∩ B'| / |B'| ≤ 1 / |B'|`, giving `(1, 1/2, 9)`-simultaneous spreadness in `B`
since `(|{0}| / |B|)^2 = 1/9`. -/
theorem zmodElevenRegularBohr_isSimSpreadBohr :
    IsSimSpreadBohr zmodElevenRegularBohr ({0} : Finset (ZMod 11)) 1 (1 / 2) 9 (fun _ ↦ {0}) := by
  intro B' _ _ _ _ x
  simp only [Finset.sum_singleton, card_singleton, Nat.cast_one]
  have hB'_pos : (1 : ℝ) ≤ #B'.toFinset := Nat.one_le_cast.mpr B'.card_toFinset_pos
  have hnum_le : (#((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) : ℝ) ≤ 1 := by
    have hcard : #((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) ≤
        #(-x 0 +ᵥ ({0} : Finset (ZMod 11))) := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_vadd_finset, Finset.card_singleton] at hcard
    exact_mod_cast hcard
  have hleft_le :
      ((#((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2 ≤
        1 := by
    have hdiv_le :
        (#((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr (hnum_le.trans hB'_pos)
    have hdiv_nn :
        0 ≤ (#((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (by linarith)
    calc
      ((#((-x 0 +ᵥ ({0} : Finset (ZMod 11))) ∩ B'.toFinset) : ℝ) / (#B'.toFinset : ℝ)) ^ 2
        ≤ 1 ^ 2 := pow_le_pow_left₀ hdiv_nn hdiv_le 2
      _ = 1 := one_pow 2
  have hnine : (9 : ℝ) * ((1 : ℝ) / (3 : ℝ)) ^ 2 = 1 := by norm_num
  rw [card_zmodElevenRegularBohr_toFinset]
  push_cast
  rw [hnine]
  exact hleft_le

/-- Non-degenerate finite-field spreadness witness on `(Fin 3 → ZMod 2)`: the full space
`Finset.univ` is `(1, 2)`-spread in `(Fin 3 → ZMod 2)` (`|univ| / |E| = 1`,
`|(univ - x) ∩ V| / |V| = 1`). -/
theorem zmodTwoFinThree_univ_isSpreadFF :
    @IsSpreadFF (ZMod 2) (@ZMod.instField 2 ⟨Nat.prime_two⟩) (Fin 3 → ZMod 2) _ _ _ _
      1 2 (Finset.univ : Finset (Fin 3 → ZMod 2)) := by
  intro V _ x
  have hsub : (-x +ᵥ (Finset.univ : Finset (Fin 3 → ZMod 2))) ∩
      (Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset =
      (Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset := by
    ext y
    simp
  dsimp only
  rw [hsub]
  have hpos : (0 : ℝ) < #((Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨0, by simp⟩)
  have hcardE : (Fintype.card (Fin 3 → ZMod 2) : ℝ) ≠ 0 := by norm_num
  rw [div_self hpos.ne', Finset.card_univ, div_self hcardE]
  norm_num

end Witnesses

end Papers.arxiv_2404_07380
