module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubh N. Singh, Ranjan K. Ram, "On Isolated
   Gaps of Numerical Semigroups of embedding dimension two", arXiv:2406.09848,
   https://arxiv.org/abs/2406.09848v1, DOI: https://doi.org/10.1080/00927872.2024.2439500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09848.DiophantineLeastSolution
public import Papers.arxiv_2406_09848.SemigroupPreliminaries

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Combinatorial Results for Isolated Gaps of Embedding-Dimension-Two Numerical Semigroups

This module formalizes Section 3 of Shubh N. Singh and Ranjan K. Ram,
*On Isolated Gaps of Numerical Semigroups of embedding dimension two* (`arXiv:2406.09848v1`),
together with Moreno-Frías and Rosales's non-perfection corollary for embedding dimension two
and Smith's uniformity theorem for the residue partition modulo `a`, all proved in Lean with
standard axioms:

1. **Gap reflection bijection `α : T(S) ≃ I(S)`**: `gapReflect`, the bijection
   `AddSubmonoid.isolatedDualEquivIsolatedGaps`, and the cardinality equality
   `#I(S) = #T(S)` for any symmetric numerical semigroup `S`.
2. **Rectangle parameterization of `T(⟨a, b⟩)` and exact count `#I(⟨a, b⟩) = |u * v|`**:
   injectivity and exact image characterization of `(k₁, k₂) ↦ a * k₁ + b * k₂` on
   `[0, |u|) × [0, |v|)`, yielding `#T(⟨a, b⟩) = |u * v|`, `#I(⟨a, b⟩) = |u * v|`, and
   non-perfection of every numerical semigroup of embedding dimension two.
3. **Residue partitions modulo `m` and modulo `a`**: the partitions `isolatedGapBlocks` of `I(S)`
   and `isolatedDualBlocks` of `T(S)`, congruence within each preimage cell, the explicit fiber
   decomposition of `isolatedGapBlocks a` on `⟨a, b⟩` indexed by `k₂ < |v|`, the exact cell count
   `|v|`, uniformity of the partition, and the exact block cardinality `|u|`.
4. **Concrete examples**: verified evaluations for `⟨9, 13⟩`, `⟨8, 13⟩`, and `⟨7, 16⟩`.

## Main declarations

- `gapReflect`, `gapReflect_def`, `gapReflect_eq_toNat_sub`,
  `coe_gapReflect`, `gapReflect_involutive`,
  `AddSubmonoid.bijOn_gapReflect_isolatedDualElements`,
  `AddSubmonoid.isolatedDualEquivIsolatedGaps`,
  `isolatedDualEquivIsolatedGaps_apply`,
  `isolatedDualEquivIsolatedGaps_symm_apply`,
  `AddSubmonoid.ncard_isolatedGaps_eq_ncard_isolatedDualElements`:
  reflection bijection `α : T(S) ≃ I(S)` and `#I(S) = #T(S)`.
- `injOn_linearComb_Iio_prod`,
  `isolatedDualElements_closure_pair_eq_image`,
  `mem_isolatedDualElements_closure_pair_iff`,
  `ncard_isolatedDualElements_closure_pair`,
  `ncard_isolatedDualElements_closure_pair_int`,
  `ncard_isolatedGaps_closure_pair`,
  `ncard_isolatedGaps_closure_pair_int`,
  `ncard_isolatedGaps_closure_pair_dls`,
  `not_isPerfectNumerical_closure_pair`,
  `AddSubmonoid.not_isPerfectNumerical_of_embeddingDimension_eq_two`:
  exact rectangle characterization and cardinality of `T(⟨a, b⟩)` and `I(⟨a, b⟩)`.
- `isolatedGapBlocks`, `isolatedDualPreimageMod`,
  `isolatedDualBlocks`, `isPartitionOn_isolatedGapBlocks`,
  `AddSubmonoid.isPartitionOn_isolatedDualBlocks`,
  `AddSubmonoid.modEq_of_mem_isolatedDualPreimageMod`,
  `isolatedGapBlocks_closure_pair_eq_image`,
  `existsUnique_lt_snd_of_mem_isolatedGapBlocks`,
  `isolatedGapsMod_eq_gapReflect_image_of_nonempty`,
  `ncard_isolatedDualBlocks_closure_pair`,
  `ncard_isolatedDualBlocks_closure_pair_int`,
  `ncard_isolatedGapBlocks_closure_pair`,
  `ncard_isolatedGapBlocks_closure_pair_int`,
  `isUniformPartitionOn_isolatedGapBlocks_closure_pair`,
  `ncard_mem_isolatedGapBlocks_closure_pair`,
  `ncard_isolatedGapsMod_closure_pair`,
  `ncard_isolatedGapsMod_closure_pair_int`:
  residue-class partition, block count `|v|`, uniformity, and block cardinality `|u|`.
- Concrete examples for `⟨9, 13⟩`, `⟨8, 13⟩`, and `⟨7, 16⟩`.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.09848v1`).

- Section 1 (line 78, citing Moreno-Frías & Rosales `[3, Corollary 4]`):
  `not_isPerfectNumerical_closure_pair`,
  `AddSubmonoid.not_isPerfectNumerical_of_embeddingDimension_eq_two`.
- `\label{pr_card-of-IS-NS-are-same}` (lines 152–169, including Notation for `α`):
  `gapReflect`,
  `AddSubmonoid.bijOn_gapReflect_isolatedDualElements`,
  `AddSubmonoid.isolatedDualEquivIsolatedGaps`,
  `AddSubmonoid.ncard_isolatedGaps_eq_ncard_isolatedDualElements`.
- `\label{le_card-of-the-subset-of-NS}` (lines 176–207):
  `injOn_linearComb_Iio_prod`,
  `isolatedDualElements_closure_pair_eq_image`,
  `mem_isolatedDualElements_closure_pair_iff`,
  `ncard_isolatedDualElements_closure_pair`,
  `ncard_isolatedDualElements_closure_pair_int`.
- `\label{th_card-of-iso-gaps-set}` (lines 213–215):
  `ncard_isolatedGaps_closure_pair`,
  `ncard_isolatedGaps_closure_pair_int`,
  `ncard_isolatedGaps_closure_pair_dls`.
- `\label{ex-1_card-of-IS}` (lines 220–222):
  `ncard_isolatedGaps_closure_9_13`, `isolatedGaps_closure_9_13`.
- Example after `\label{ex-1_card-of-IS}` (lines 226–228, for `⟨8, 13⟩` and `8 * x + 13 * y = 1`):
  `ncard_isolatedGaps_closure_8_13`, `isolatedGaps_closure_8_13`.
- Section 3 (lines 233–234, citing Smith `[7, Theorem 2.7]`):
  `isolatedGapBlocks`, `isPartitionOn_isolatedGapBlocks`,
  `isUniformPartitionOn_isolatedGapBlocks_closure_pair`.
- `\label{le_partition-of-TS}` (lines 242–260):
  `isolatedDualPreimageMod`, `isolatedDualBlocks`,
  `AddSubmonoid.isPartitionOn_isolatedDualBlocks`,
  `AddSubmonoid.modEq_of_mem_isolatedDualPreimageMod`.
- `\label{le_no-of-cells-in TS}` (lines 267–304):
  `ncard_isolatedDualBlocks_closure_pair`,
  `ncard_isolatedDualBlocks_closure_pair_int`.
- `\label{pr_no-of-cells-in IS}` (lines 309–314):
  `ncard_isolatedGapBlocks_closure_pair`,
  `ncard_isolatedGapBlocks_closure_pair_int`.
- `\label{ex_no-of-blocks}` (lines 320–331):
  `ncard_isolatedGapBlocks_closure_7_16`, `isolatedGaps_closure_7_16`,
  `isolatedGapsMod_closure_7_16_1` through
  `isolatedGapsMod_closure_7_16_6`.
- `\label{pr_card-of-cells-in IS}` (lines 337–339):
  `ncard_mem_isolatedGapBlocks_closure_pair`,
  `ncard_isolatedGapsMod_closure_pair`,
  `ncard_isolatedGapsMod_closure_pair_int`.
- `\label{ex_three-blocks-elements}` (lines 344–346):
  `ncard_mem_isolatedGapBlocks_closure_7_16`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_09848

open AddSubmonoid

/-! ### Reflection bijection `α : T(S) ≃ I(S)` -/

section GapReflection

/-- The Frobenius reflection map `α(x) = F(S) - x = c(S) - 1 - x` on `ℕ`. -/
noncomputable def gapReflect (S : AddSubmonoid ℕ) (x : ℕ) : ℕ :=
  S.numericalConductor - 1 - x

/-- Definitional unfolding of `gapReflect`. -/
theorem gapReflect_def (S : AddSubmonoid ℕ) (x : ℕ) :
    gapReflect S x = S.numericalConductor - 1 - x := by rfl

/-- On any additive submonoid `S ≤ ℕ`, `gapReflect S x = S.numericalFrobenius.toNat - x`. -/
theorem gapReflect_eq_toNat_sub (S : AddSubmonoid ℕ) (x : ℕ) :
    gapReflect S x = S.numericalFrobenius.toNat - x := by
  have hadd := numericalFrobenius_add_one S
  rw [gapReflect_def]
  omega

/-- Over `ℤ`, for a proper numerical semigroup `S ≠ ⊤` and `x ≤ F(S)`, the reflection satisfies
`(gapReflect S x : ℤ) = S.numericalFrobenius - x`. -/
theorem coe_gapReflect {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {x : ℕ} (hx : (x : ℤ) ≤ S.numericalFrobenius) :
    (gapReflect S x : ℤ) = S.numericalFrobenius - x := by
  have hc : 0 < S.numericalConductor := numericalConductor_pos hS hne
  have hadd := numericalFrobenius_add_one S
  rw [gapReflect_def]
  omega

/-- Reflection `gapReflect S` is involutive on `{x : ℕ | x < S.numericalConductor}`. -/
theorem gapReflect_involutive {S : AddSubmonoid ℕ} {x : ℕ} (hx : x < S.numericalConductor) :
    gapReflect S (gapReflect S x) = x := by
  rw [gapReflect_def, gapReflect_def]
  omega

/-- For a symmetric numerical semigroup `S`, the Frobenius reflection `gapReflect S` is a
bijection from `isolatedDualElements S` onto `isolatedGaps S`. -/
theorem bijOn_gapReflect_isolatedDualElements {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) :
    Set.BijOn (gapReflect S) (isolatedDualElements S) (isolatedGaps S) := by
  by_cases htop : S = ⊤
  · subst htop
    rw [isolatedDualElements_top, isolatedGaps_top]
    exact Set.bijOn_empty _
  · have hNum : S.IsNumericalSemigroup := (isSymmetricNumerical_iff S).mp hS |>.1
    have hadd := numericalFrobenius_add_one S
    have hc : 0 < S.numericalConductor := numericalConductor_pos hNum htop
    have hdual : ∀ z : ℤ, z ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ↔
        S.numericalFrobenius - z ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) :=
      mem_coe_image_iff_sub_notMem hS
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [mem_isolatedDualElements_iff_int, mem_sporadicElements_iff] at hx
      obtain ⟨⟨hxS, hxLt⟩, hxSub, hxAdd⟩ := hx
      have hcoe : (gapReflect S x : ℤ) = S.numericalFrobenius - x :=
        coe_gapReflect hNum htop (le_of_lt hxLt)
      rw [isolatedGaps_def, Set.mem_ofPred_eq, isIsolatedGap_iff_int, hcoe]
      refine ⟨?_, ?_, ?_⟩
      · exact (hdual (x : ℤ)).mp ⟨x, hxS, rfl⟩
      · have heq : S.numericalFrobenius - (x : ℤ) - 1 = S.numericalFrobenius - ((x : ℤ) + 1) := by
          ring
        rw [heq]
        by_contra hnot
        exact hxAdd ((hdual ((x : ℤ) + 1)).mpr hnot)
      · have heq : S.numericalFrobenius - (x : ℤ) + 1 = S.numericalFrobenius - ((x : ℤ) - 1) := by
          ring
        rw [heq]
        by_contra hnot
        exact hxSub ((hdual ((x : ℤ) - 1)).mpr hnot)
    · intro x hx y hy hxy
      have hxLt : x < S.numericalConductor := by
        have hlt := ((mem_sporadicElements_iff).mp ((mem_isolatedDualElements_iff).mp hx).1).2
        omega
      have hyLt : y < S.numericalConductor := by
        have hlt := ((mem_sporadicElements_iff).mp ((mem_isolatedDualElements_iff).mp hy).1).2
        omega
      rw [gapReflect_def, gapReflect_def] at hxy
      omega
    · intro y hy
      have hyLt : y < S.numericalConductor :=
        numericalGaps_subset_Iio_numericalConductor hNum (isolatedGaps_subset_numericalGaps S hy)
      have hy_iso : IsIsolatedGap S y := by
        rwa [isolatedGaps_def, Set.mem_ofPred_eq] at hy
      have hypos : 0 < y := IsIsolatedGap.pos hy_iso
      have hy_int := isIsolatedGap_iff_int.mp hy_iso
      obtain ⟨hyNot, hySub, hyAdd⟩ := hy_int
      have hcoe : (gapReflect S y : ℤ) = S.numericalFrobenius - y :=
        coe_gapReflect hNum htop (by omega)
      refine ⟨gapReflect S y, ?_, gapReflect_involutive hyLt⟩
      rw [mem_isolatedDualElements_iff_int, mem_sporadicElements_iff]
      have hmemImg : (gapReflect S y : ℤ) ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
        rw [hcoe]
        by_contra hnot
        exact hyNot ((hdual (y : ℤ)).mpr hnot)
      obtain ⟨m, hmS, hmeq⟩ := hmemImg
      have hm : m = gapReflect S y := Int.ofNat.inj hmeq
      refine ⟨⟨hm ▸ hmS, by omega⟩, ?_, ?_⟩
      · rw [hcoe]
        have heq : S.numericalFrobenius - (y : ℤ) - 1 = S.numericalFrobenius - ((y : ℤ) + 1) := by
          ring
        rw [heq]
        exact (hdual ((y : ℤ) + 1)).mp hyAdd
      · rw [hcoe]
        have heq : S.numericalFrobenius - (y : ℤ) + 1 = S.numericalFrobenius - ((y : ℤ) - 1) := by
          ring
        rw [heq]
        exact (hdual ((y : ℤ) - 1)).mp hySub

/-- For a symmetric numerical semigroup `S`, the explicit bijection
`α : isolatedDualElements S ≃ isolatedGaps S` induced by `gapReflect S`. -/
noncomputable def isolatedDualEquivIsolatedGaps {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) : isolatedDualElements S ≃ isolatedGaps S :=
  (bijOn_gapReflect_isolatedDualElements hS).equiv (gapReflect S)

/-- The forward action of `isolatedDualEquivIsolatedGaps` is `gapReflect S`. -/
@[simp, grind =]
theorem isolatedDualEquivIsolatedGaps_apply {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) (x : isolatedDualElements S) :
    ((isolatedDualEquivIsolatedGaps hS x : isolatedGaps S) : ℕ) = gapReflect S x := by rfl

/-- The inverse action of `isolatedDualEquivIsolatedGaps` is also `gapReflect S`. -/
@[simp, grind =]
theorem isolatedDualEquivIsolatedGaps_symm_apply {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) (y : isolatedGaps S) :
    (((isolatedDualEquivIsolatedGaps hS).symm y : isolatedDualElements S) : ℕ) = gapReflect S y
        := by
  have hhy := (isolatedDualEquivIsolatedGaps hS).apply_symm_apply y
  have hval : gapReflect S ((isolatedDualEquivIsolatedGaps hS).symm y : ℕ) = (y : ℕ) :=
    congrArg Subtype.val hhy
  have hxLt : ((isolatedDualEquivIsolatedGaps hS).symm y : ℕ) < S.numericalConductor := by
    have hlt := ((mem_sporadicElements_iff).mp
      ((mem_isolatedDualElements_iff).mp ((isolatedDualEquivIsolatedGaps hS).symm y).2).1).2
    have hadd := numericalFrobenius_add_one S
    omega
  calc
    (((isolatedDualEquivIsolatedGaps hS).symm y : isolatedDualElements S) : ℕ)
        = gapReflect S (gapReflect S ((isolatedDualEquivIsolatedGaps hS).symm y : ℕ)) :=
          (gapReflect_involutive hxLt).symm
    _ = gapReflect S y := by rw [hval]

/-- For every symmetric numerical semigroup `S`, `I(S)` and `T(S)` have the same cardinality. -/
theorem ncard_isolatedGaps_eq_ncard_isolatedDualElements {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) :
    (isolatedGaps S).ncard = (isolatedDualElements S).ncard :=
  (bijOn_gapReflect_isolatedDualElements hS).ncard_eq.symm

end GapReflection

/-! ### Rectangle characterization and exact cardinality of `T(⟨a, b⟩)` and `I(⟨a, b⟩)` -/

section RectangleAndCardinality

/-- On the rectangle `[0, |u|) × [0, |v|)` determined by the definitely least solution `(u, v)`
of `a * x + b * y = 1` (with `1 < a < b` and `a.Coprime b`), the linear combination map
`(k₁, k₂) ↦ a * k₁ + b * k₂` is injective. -/
theorem injOn_linearComb_Iio_prod {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    Set.InjOn (fun p : ℕ × ℕ ↦ a * p.1 + b * p.2) (Set.Iio u.natAbs ×ˢ Set.Iio v.natAbs) := by
  have hb : 1 < b := ha.trans hab
  have hu_lt : u.natAbs < b := huv.fst_natAbs_lt ha hb
  have hv_lt : v.natAbs < a := huv.snd_natAbs_lt ha hb
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ heq
  dsimp only at heq
  rw [Set.mem_Iio] at hx₁ hy₁ hx₂ hy₂
  have hmod : y₁ * b ≡ y₂ * b [MOD a] := by
    change (y₁ * b) % a = (y₂ * b) % a
    have h1 : (a * x₁ + y₁ * b) % a = (y₁ * b) % a := by
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    have h2 : (a * x₂ + y₂ * b) % a = (y₂ * b) % a := by
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    have heq' : a * x₁ + y₁ * b = a * x₂ + y₂ * b := by linarith
    rw [← h1, heq', h2]
  have hy_mod : y₁ ≡ y₂ [MOD a] := by
    rw [mul_comm y₁ b, mul_comm y₂ b] at hmod
    exact Nat.ModEq.cancel_left_of_coprime hcop hmod
  have hy_eq : y₁ = y₂ := by
    have h1 : y₁ % a = y₁ := Nat.mod_eq_of_lt (lt_trans hy₁ hv_lt)
    have h2 : y₂ % a = y₂ := Nat.mod_eq_of_lt (lt_trans hy₂ hv_lt)
    rw [← h1, ← h2]
    exact hy_mod
  subst hy_eq
  have hx_eq : x₁ = x₂ := by
    have hmul : a * x₁ = a * x₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  exact Prod.ext hx_eq rfl

private lemma mem_closure_pair_of_linearComb {a b k₁ k₂ : ℕ} :
    a * k₁ + b * k₂ ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
  (mem_closure_pair _ _ _).mpr ⟨k₁, k₂, by simp [smul_eq_mul, mul_comm]⟩

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
`T(⟨a, b⟩)` is precisely the image of `[0, |u|) × [0, |v|)` under `(k₁, k₂) ↦ a * k₁ + b * k₂`. -/
theorem isolatedDualElements_closure_pair_eq_image {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (fun p : ℕ × ℕ ↦ a * p.1 + b * p.2) '' (Set.Iio u.natAbs ×ˢ Set.Iio v.natAbs) := by
  have hb : 1 < b := ha.trans hab
  have hsol : (a : ℤ) * u + (b : ℤ) * v = 1 := huv.eq_one
  have hu2 : 2 * u.natAbs ≤ b := huv.two_mul_fst_natAbs_le ha hb
  have hv2 : 2 * v.natAbs ≤ a := huv.two_mul_snd_natAbs_le ha hb
  have hFrob := numericalFrobenius_closure_pair_int ha hb hcop
  ext s
  constructor
  · intro hs
    rw [mem_isolatedDualElements_iff_int, mem_sporadicElements_iff] at hs
    obtain ⟨⟨hsMem, _⟩, hsSub, hsAdd⟩ := hs
    rw [mem_closure_pair] at hsMem
    obtain ⟨k₁, k₂, rfl⟩ := hsMem
    simp only [smul_eq_mul] at hsSub hsAdd ⊢
    rcases huv.neg_and_pos_or_pos_and_neg ha hb with ⟨hu_neg, hv_pos⟩ | ⟨hu_pos, hv_neg⟩
    · have hk₁ : k₁ < u.natAbs := by
        by_contra hge
        push Not at hge
        apply hsAdd
        refine ⟨a * (k₁ - u.natAbs) + b * (k₂ + v.natAbs), mem_closure_pair_of_linearComb, ?_⟩
        zify [hge]
        rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
        linarith
      have hk₂ : k₂ < v.natAbs := by
        by_contra hge
        push Not at hge
        apply hsSub
        refine ⟨a * (k₁ + u.natAbs) + b * (k₂ - v.natAbs), mem_closure_pair_of_linearComb, ?_⟩
        zify [hge]
        rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
        linarith
      exact ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, by ring⟩
    · have hk₁ : k₁ < u.natAbs := by
        by_contra hge
        push Not at hge
        apply hsSub
        refine ⟨a * (k₁ - u.natAbs) + b * (k₂ + v.natAbs), mem_closure_pair_of_linearComb, ?_⟩
        zify [hge]
        rw [abs_of_pos hu_pos, abs_of_neg hv_neg]
        linarith
      have hk₂ : k₂ < v.natAbs := by
        by_contra hge
        push Not at hge
        apply hsAdd
        refine ⟨a * (k₁ + u.natAbs) + b * (k₂ - v.natAbs), mem_closure_pair_of_linearComb, ?_⟩
        zify [hge]
        rw [abs_of_pos hu_pos, abs_of_neg hv_neg]
        linarith
      exact ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, by ring⟩
  · rintro ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
    dsimp only
    rw [Set.mem_Iio] at hk₁ hk₂
    have hsLt : ((a * k₁ + b * k₂ : ℕ) : ℤ) < (AddSubmonoid.closure ({a, b} : Set
        ℕ)).numericalFrobenius := by
      rw [hFrob]
      have hk1_le : 2 * (k₁ + 1) ≤ b := by omega
      have hk2_le : 2 * (k₂ + 1) ≤ a := by omega
      have h1 : (2 : ℤ) * ((k₁ : ℤ) + 1) ≤ (b : ℤ) := by exact_mod_cast hk1_le
      have h2 : (2 : ℤ) * ((k₂ : ℤ) + 1) ≤ (a : ℤ) := by exact_mod_cast hk2_le
      have hsum : (a : ℤ) * ((k₁ : ℤ) + 1) + (b : ℤ) * ((k₂ : ℤ) + 1) ≤ (a : ℤ) * b := by
        nlinarith
      have hne : (a : ℤ) * ((k₁ : ℤ) + 1) + (b : ℤ) * ((k₂ : ℤ) + 1) ≠ (a : ℤ) * b := by
        intro heq
        have hnat : (k₁ + 1) * a + (k₂ + 1) * b = a * b := by
          have : (((k₁ + 1) * a + (k₂ + 1) * b : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) := by
            push_cast; linarith
          exact Nat.cast_injective this
        exact hcop.mul_add_mul_ne_mul (Nat.succ_ne_zero k₁) (Nat.succ_ne_zero k₂) hnat
      have hstrict : (a : ℤ) * ((k₁ : ℤ) + 1) + (b : ℤ) * ((k₂ : ℤ) + 1) < (a : ℤ) * b :=
        lt_of_le_of_ne hsum hne
      push_cast
      linarith
    rw [mem_isolatedDualElements_iff_int, mem_sporadicElements_iff]
    refine ⟨⟨mem_closure_pair_of_linearComb, hsLt⟩, ?_, ?_⟩
    · rw [notMem_coe_closure_pair_iff_pos ha hb hcop]
      rcases huv.neg_and_pos_or_pos_and_neg ha hb with ⟨hu_neg, hv_pos⟩ | ⟨hu_pos, hv_neg⟩
      · have hlt1 : k₁ + u.natAbs < b := by omega
        refine ⟨b - (k₁ + u.natAbs), by omega, v.natAbs - k₂, by omega, ?_⟩
        zify [le_of_lt hlt1, le_of_lt hk₂]
        rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
        linarith
      · have hlt2 : k₂ + v.natAbs < a := by omega
        refine ⟨u.natAbs - k₁, by omega, a - (k₂ + v.natAbs), by omega, ?_⟩
        zify [le_of_lt hk₁, le_of_lt hlt2]
        rw [abs_of_pos hu_pos, abs_of_neg hv_neg]
        linarith
    · rw [notMem_coe_closure_pair_iff_pos ha hb hcop]
      rcases huv.neg_and_pos_or_pos_and_neg ha hb with ⟨hu_neg, hv_pos⟩ | ⟨hu_pos, hv_neg⟩
      · have hlt2 : k₂ + v.natAbs < a := by omega
        refine ⟨u.natAbs - k₁, by omega, a - (k₂ + v.natAbs), by omega, ?_⟩
        zify [le_of_lt hk₁, le_of_lt hlt2]
        rw [abs_of_neg hu_neg, abs_of_pos hv_pos]
        linarith
      · have hlt1 : k₁ + u.natAbs < b := by omega
        refine ⟨b - (k₁ + u.natAbs), by omega, v.natAbs - k₂, by omega, ?_⟩
        zify [le_of_lt hlt1, le_of_lt hk₂]
        rw [abs_of_pos hu_pos, abs_of_neg hv_neg]
        linarith

/-- Membership characterization of `T(⟨a, b⟩)` in terms of the definitely least solution `(u, v)`:
`s ∈ T(⟨a, b⟩)` iff `s = a * k₁ + b * k₂` with `k₁ < u.natAbs` and `k₂ < v.natAbs`. -/
theorem mem_isolatedDualElements_closure_pair_iff {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) {s : ℕ} :
    s ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) ↔
      ∃ k₁ < u.natAbs, ∃ k₂ < v.natAbs, s = a * k₁ + b * k₂ := by
  rw [isolatedDualElements_closure_pair_eq_image ha hab hcop huv]
  constructor
  · rintro ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, rfl⟩
    exact ⟨k₁, hk₁, k₂, hk₂, rfl⟩
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    exact ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, rfl⟩

private lemma ncard_Iio_nat (n : ℕ) : (Set.Iio n).ncard = n := by
  have hcoe : (Finset.range n : Set ℕ) = Set.Iio n := Finset.coe_range n
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
`#T(⟨a, b⟩) = (u * v).natAbs`. -/
theorem ncard_isolatedDualElements_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ))).ncard = (u * v).natAbs := by
  rw [isolatedDualElements_closure_pair_eq_image ha hab hcop huv,
    (injOn_linearComb_Iio_prod ha hab hcop huv).ncard_image, Set.ncard_prod,
    ncard_Iio_nat, ncard_Iio_nat, Int.natAbs_mul]

/-- Integer-valued form of `#T(⟨a, b⟩) = |u * v|`. -/
theorem ncard_isolatedDualElements_closure_pair_int {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    ((isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ))).ncard : ℤ) = |u * v| := by
  rw [ncard_isolatedDualElements_closure_pair ha hab hcop huv, Int.natCast_natAbs]

/-- Exact formula for the number of isolated gaps of `⟨a, b⟩`:
for coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
`#I(⟨a, b⟩) = (u * v).natAbs`. -/
theorem ncard_isolatedGaps_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ))).ncard = (u * v).natAbs := by
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  rw [ncard_isolatedGaps_eq_ncard_isolatedDualElements hSym,
    ncard_isolatedDualElements_closure_pair ha hab hcop huv]

/-- Integer-valued form of the exact isolated-gap count:
`(#I(⟨a, b⟩) : ℤ) = |u * v|`. -/
theorem ncard_isolatedGaps_closure_pair_int {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    ((isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ))).ncard : ℤ) = |u * v| := by
  rw [ncard_isolatedGaps_closure_pair ha hab hcop huv, Int.natCast_natAbs]

/-- Direct `definitelyLeastSolution` version of the exact isolated-gap count:
`#I(⟨a, b⟩) = ((definitelyLeastSolution a b).1 * (definitelyLeastSolution a b).2).natAbs`. -/
theorem ncard_isolatedGaps_closure_pair_dls {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    (isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ))).ncard =
      ((definitelyLeastSolution a b).1 * (definitelyLeastSolution a b).2).natAbs :=
  ncard_isolatedGaps_closure_pair ha hab hcop
    (definitelyLeastSolution_spec ha (ha.trans hab) hcop)

/-- No two-generator numerical semigroup `closure {a, b}` with `1 < a < b` and `a.Coprime b` is
perfect. -/
theorem not_isPerfectNumerical_closure_pair {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    ¬ IsPerfectNumerical (AddSubmonoid.closure ({a, b} : Set ℕ)) := by
  intro hperf
  have hemp : isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) = ∅ :=
      (isPerfectNumerical_iff.mp hperf).2
  have hcard := ncard_isolatedGaps_closure_pair_dls ha hab hcop
  rw [hemp, Set.ncard_empty] at hcard
  have hdls := definitelyLeastSolution_spec ha (ha.trans hab) hcop
  have hu : 0 < (definitelyLeastSolution a b).1.natAbs := hdls.fst_natAbs_pos (ha.trans hab)
  have hv : 0 < (definitelyLeastSolution a b).2.natAbs := hdls.snd_natAbs_pos ha
  rw [Int.natAbs_mul] at hcard
  have hpos : 0 < (definitelyLeastSolution a b).1.natAbs *
      (definitelyLeastSolution a b).2.natAbs := Nat.mul_pos hu hv
  omega

/-- Every numerical semigroup of embedding dimension `2` is not perfect. -/
theorem not_isPerfectNumerical_of_embeddingDimension_eq_two
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hemb : embeddingDimension S = 2) :
    ¬ IsPerfectNumerical S := by
  obtain ⟨a, b, ha, hab, hcop, rfl⟩ :=
    isNumericalSemigroup_and_embeddingDimension_eq_two_iff.mp ⟨hS, hemb⟩
  exact not_isPerfectNumerical_closure_pair ha hab hcop

end RectangleAndCardinality

/-! ### Residue partitions of `I(S)` and `T(S)` -/

section ResiduePartitions

/-- The collection of nonempty residue classes `{I_{i,m}(S) | I_{i,m}(S) ≠ ∅, i ∈ [1, m - 1]}`
partitioning `I(S)`. -/
def isolatedGapBlocks (S : AddSubmonoid ℕ) (m : ℕ) : Set (Set ℕ) :=
  {B : Set ℕ | ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧ B = isolatedGapsMod S i m}

/-- Definitional unfolding of `isolatedGapBlocks`. -/
theorem isolatedGapBlocks_def (S : AddSubmonoid ℕ) (m : ℕ) :
    isolatedGapBlocks S m =
      {B : Set ℕ | ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧
        B = isolatedGapsMod S i m} := by rfl

/-- Membership characterization of `isolatedGapBlocks`. -/
@[simp, grind =]
theorem mem_isolatedGapBlocks_iff {S : AddSubmonoid ℕ} {m : ℕ} {B : Set ℕ} :
    B ∈ isolatedGapBlocks S m ↔
      ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧ B = isolatedGapsMod S i m := by rfl

/-- The pullback `α⁻¹(I_{i,m}(S)) = T(S) ∩ gapReflect⁻¹(I_{i,m}(S))` of the residue cell
`I_{i,m}(S)` into `T(S)`. -/
noncomputable def isolatedDualPreimageMod (S : AddSubmonoid ℕ) (i m : ℕ) : Set ℕ :=
  isolatedDualElements S ∩ gapReflect S ⁻¹' (isolatedGapsMod S i m)

/-- Definitional unfolding of `isolatedDualPreimageMod`. -/
theorem isolatedDualPreimageMod_def (S : AddSubmonoid ℕ) (i m : ℕ) :
    isolatedDualPreimageMod S i m =
      isolatedDualElements S ∩ gapReflect S ⁻¹' (isolatedGapsMod S i m) := by rfl

/-- Membership characterization of `isolatedDualPreimageMod`. -/
@[simp, grind =]
theorem mem_isolatedDualPreimageMod_iff {S : AddSubmonoid ℕ} {i m s : ℕ} :
    s ∈ isolatedDualPreimageMod S i m ↔
      s ∈ isolatedDualElements S ∧ gapReflect S s ∈ isolatedGapsMod S i m := by rfl

/-- Subtype-preimage bridge: restricting `isolatedDualPreimageMod S i m` to
`↥isolatedDualElements S` coincides with the preimage of `isolatedGapsMod S i m` under
`isolatedDualEquivIsolatedGaps`. -/
theorem preimage_val_isolatedDualPreimageMod {S : AddSubmonoid ℕ} (hS : S.IsSymmetricNumerical)
    (i m : ℕ) :
    (Subtype.val : isolatedDualElements S → ℕ) ⁻¹' (isolatedDualPreimageMod S i m) =
      isolatedDualEquivIsolatedGaps hS ⁻¹'
        ((Subtype.val : isolatedGaps S → ℕ) ⁻¹' (isolatedGapsMod S i m)) := by
  ext ⟨s, hs⟩
  simp [mem_isolatedDualPreimageMod_iff, hs]

/-- The collection `{α⁻¹(I_{i,m}(S)) | I_{i,m}(S) ≠ ∅, i ∈ [1, m - 1]}` partitioning `T(S)`. -/
noncomputable def isolatedDualBlocks (S : AddSubmonoid ℕ) (m : ℕ) : Set (Set ℕ) :=
  {B : Set ℕ | ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧
    B = isolatedDualPreimageMod S i m}

/-- Definitional unfolding of `isolatedDualBlocks`. -/
theorem isolatedDualBlocks_def (S : AddSubmonoid ℕ) (m : ℕ) :
    isolatedDualBlocks S m =
      {B : Set ℕ | ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧
        B = isolatedDualPreimageMod S i m} := by rfl

/-- Membership characterization of `isolatedDualBlocks`. -/
@[simp, grind =]
theorem mem_isolatedDualBlocks_iff {S : AddSubmonoid ℕ} {m : ℕ} {B : Set ℕ} :
    B ∈ isolatedDualBlocks S m ↔
      ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧
        B = isolatedDualPreimageMod S i m := by rfl

/-- `isolatedDualBlocks S m` is the image of `isolatedGapBlocks S m` under the pullback map
`B ↦ isolatedDualElements S ∩ gapReflect S ⁻¹' B`. -/
theorem isolatedDualBlocks_eq_image (S : AddSubmonoid ℕ) (m : ℕ) :
    isolatedDualBlocks S m =
      (fun B ↦ isolatedDualElements S ∩ gapReflect S ⁻¹' B) '' (isolatedGapBlocks S m) := by
  ext C
  simp only [mem_isolatedDualBlocks_iff, Set.mem_image, mem_isolatedGapBlocks_iff]
  constructor
  · rintro ⟨i, hi, hne, rfl⟩
    exact ⟨isolatedGapsMod S i m, ⟨i, hi, hne, rfl⟩, (isolatedDualPreimageMod_def S i m).symm⟩
  · rintro ⟨B, ⟨i, hi, hne, rfl⟩, rfl⟩
    exact ⟨i, hi, hne, (isolatedDualPreimageMod_def S i m).symm⟩

/-- For any nonzero element `m ∈ S`, the nonempty residue classes `{I_{i,m}(S)}` with
`i ∈ [1, m - 1]` form a partition of `I(S)`. -/
theorem isPartitionOn_isolatedGapBlocks {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S) (hm0 : m ≠ 0) :
    IsPartitionOn (isolatedGapBlocks S m) (isolatedGaps S) := by
  rw [isPartitionOn_iff_existsUnique]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, _, hne, hEq⟩
    exact hne hEq.symm
  · rintro B ⟨i, _, _, rfl⟩
    exact isolatedGapsMod_subset_isolatedGaps S i m
  · intro x hx
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hrem_lt : x % m < m := Nat.mod_lt x hmpos
    have hrem_ne : x % m ≠ 0 := by
      intro h0
      have hx0 : x ∈ isolatedGapsMod S 0 m :=
        mem_isolatedGapsMod_iff.mpr ⟨hx, by change x % m = 0 % m; simpa using h0⟩
      rw [isolatedGapsMod_zero_of_mem hm] at hx0
      exact hx0
    have hi_mem : x % m ∈ Set.Icc 1 (m - 1) := by
      rw [Set.mem_Icc]
      omega
    have hx_mod : x ∈ isolatedGapsMod S (x % m) m :=
      mem_isolatedGapsMod_iff.mpr ⟨hx, (Nat.mod_modEq x m).symm⟩
    have hne : isolatedGapsMod S (x % m) m ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨x, hx_mod⟩
    refine ⟨isolatedGapsMod S (x % m) m, ⟨⟨x % m, hi_mem, hne, rfl⟩, hx_mod⟩, ?_⟩
    rintro B ⟨⟨j, hj, _, rfl⟩, hxB⟩
    have hmod_j : x ≡ j [MOD m] := (mem_isolatedGapsMod_iff.mp hxB).2
    rw [Set.mem_Icc] at hj
    have hj_eq : j = x % m := by
      have hj_lt : j < m := by omega
      have h1 : j % m = j := Nat.mod_eq_of_lt hj_lt
      change x % m = j % m at hmod_j
      omega
    subst hj_eq
    rfl

/-- For a symmetric numerical semigroup `S` and nonzero `m ∈ S`, the pullback collection
`isolatedDualBlocks S m` forms a partition of `T(S)`. -/
theorem isPartitionOn_isolatedDualBlocks {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) {m : ℕ} (hm : m ∈ S) (hm0 : m ≠ 0) :
    IsPartitionOn (isolatedDualBlocks S m) (isolatedDualElements S) := by
  rw [isolatedDualBlocks_eq_image]
  exact (isPartitionOn_isolatedGapBlocks hm hm0).preimage_bijOn
    (bijOn_gapReflect_isolatedDualElements hS)

/-- Any two elements of `α⁻¹(I_{i,m}(S))` are congruent modulo `m`. -/
theorem modEq_of_mem_isolatedDualPreimageMod {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) {i m x y : ℕ}
    (hx : x ∈ isolatedDualPreimageMod S i m) (hy : y ∈ isolatedDualPreimageMod S i m) :
    x ≡ y [MOD m] := by
  have hNum : S.IsNumericalSemigroup := (isSymmetricNumerical_iff S).mp hS |>.1
  rw [mem_isolatedDualPreimageMod_iff] at hx hy
  have hne : S ≠ ⊤ := by
    intro htop
    have hxT := hx.1
    rw [htop, isolatedDualElements_top] at hxT
    exact hxT
  have hxLt : (x : ℤ) ≤ S.numericalFrobenius :=
    le_of_lt (mem_sporadicElements_iff.mp (mem_isolatedDualElements_iff.mp hx.1).1).2
  have hyLt : (y : ℤ) ≤ S.numericalFrobenius :=
    le_of_lt (mem_sporadicElements_iff.mp (mem_isolatedDualElements_iff.mp hy.1).1).2
  have hmod_ref : gapReflect S x ≡ gapReflect S y [MOD m] :=
    (mem_isolatedGapsMod_iff.mp hx.2).2.trans (mem_isolatedGapsMod_iff.mp hy.2).2.symm
  have hmod_int : (gapReflect S x : ℤ) ≡ (gapReflect S y : ℤ) [ZMOD (m : ℤ)] :=
    Int.natCast_modEq_iff.mpr hmod_ref
  rw [coe_gapReflect hNum hne hxLt, coe_gapReflect hNum hne hyLt, Int.modEq_iff_dvd] at hmod_int
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hdiff : (y : ℤ) - (x : ℤ) =
      -((S.numericalFrobenius - (y : ℤ)) - (S.numericalFrobenius - (x : ℤ))) := by ring
  rw [hdiff]
  exact dvd_neg.mpr hmod_int

/-! ### Explicit fiber structure and block counts for `⟨a, b⟩` -/

private lemma gapReflect_linearComb_modEq {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {k₁ k₂ : ℕ} (hk₁ : k₁ < u.natAbs) (hk₂ : k₂ < v.natAbs) :
    gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) ≡
      (a - 1 - k₂) * b [MOD a] := by
  have hb : 1 < b := ha.trans hab
  have hv_lt : v.natAbs < a := huv.snd_natAbs_lt ha hb
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hNum : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isSymmetricNumerical_iff _).mp hSym |>.1
  have hne : AddSubmonoid.closure ({a, b} : Set ℕ) ≠ ⊤ := closure_pair_ne_top ha hb
  have hsMem : a * k₁ + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
    (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩
  have hsLt : ((a * k₁ + b * k₂ : ℕ) : ℤ) < (AddSubmonoid.closure ({a, b} : Set
      ℕ)).numericalFrobenius :=
    (mem_sporadicElements_iff.mp (mem_isolatedDualElements_iff.mp hsMem).1).2
  have hcoe : (gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) : ℤ) =
      (a : ℤ) * b - a - b - (a * k₁ + b * k₂) := by
    rw [coe_gapReflect hNum hne (le_of_lt hsLt), numericalFrobenius_closure_pair_int ha hb hcop]
    push_cast
    ring
  rw [← Int.natCast_modEq_iff, hcoe]
  have hk2_le : k₂ + 1 ≤ a := by omega
  have hdiff : ((a : ℤ) * b - a - b - (a * k₁ + b * k₂)) -
      (((a - 1 - k₂) * b : ℕ) : ℤ) = (a : ℤ) * (-1 - (k₁ : ℤ)) := by
    zify [hk2_le]
    have h1 : (a - 1 - k₂ : ℕ) = a - (k₂ + 1) := by omega
    rw [h1]
    zify [hk2_le]
    ring
  rw [Int.modEq_iff_dvd]
  refine ⟨1 + (k₁ : ℤ), ?_⟩
  linarith

private lemma mod_eq_of_gapReflect_linearComb {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {k₁ k₂ k₁' k₂' : ℕ} (hk₁ : k₁ < u.natAbs) (hk₂ : k₂ < v.natAbs)
    (hk₁' : k₁' < u.natAbs) (hk₂' : k₂' < v.natAbs)
    (hmod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) ≡
      gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁' + b * k₂') [MOD a]) :
    k₂ = k₂' := by
  have hb : 1 < b := ha.trans hab
  have hv_lt : v.natAbs < a := huv.snd_natAbs_lt ha hb
  have h1 := gapReflect_linearComb_modEq ha hab hcop huv hk₁ hk₂
  have h2 := gapReflect_linearComb_modEq ha hab hcop huv hk₁' hk₂'
  have hmul : (a - 1 - k₂) * b ≡ (a - 1 - k₂') * b [MOD a] :=
    (h1.symm.trans hmod).trans h2
  have hsub : a - 1 - k₂ ≡ a - 1 - k₂' [MOD a] := by
    rw [mul_comm (a - 1 - k₂) b, mul_comm (a - 1 - k₂') b] at hmul
    exact Nat.ModEq.cancel_left_of_coprime hcop hmul
  have hl1 : a - 1 - k₂ < a := by omega
  have hl2 : a - 1 - k₂' < a := by omega
  have heq : a - 1 - k₂ = a - 1 - k₂' := by
    have m1 : (a - 1 - k₂) % a = a - 1 - k₂ := Nat.mod_eq_of_lt hl1
    have m2 : (a - 1 - k₂') % a = a - 1 - k₂' := Nat.mod_eq_of_lt hl2
    change (a - 1 - k₂) % a = (a - 1 - k₂') % a at hsub
    omega
  omega

/-- Explicit fiber description of the residue partition `isolatedGapBlocks a` on `⟨a, b⟩`:
the nonempty blocks are precisely the images of `Set.Iio u.natAbs` under
`k₁ ↦ gapReflect (a * k₁ + b * k₂)` as `k₂` ranges over `Set.Iio v.natAbs`. -/
theorem isolatedGapBlocks_closure_pair_eq_image {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a =
      (fun k₂ ↦ (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
        Set.Iio u.natAbs) '' Set.Iio v.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hbij := bijOn_gapReflect_isolatedDualElements hSym
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hv_lt : v.natAbs < a := huv.snd_natAbs_lt ha hb
  have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := subset_closure (by simp)
  have hpart := isPartitionOn_isolatedGapBlocks ha_mem (by omega : a ≠ 0)
  ext B
  constructor
  · intro hB
    obtain ⟨y, hyB⟩ := hpart.nonempty_of_mem hB
    have hyI : y ∈ isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
        hpart.subset_of_mem hB hyB
    obtain ⟨s, hsT, rfl⟩ := hbij.surjOn hyI
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ :=
      (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mp hsT
    refine ⟨k₂, hk₂, ?_⟩
    obtain ⟨i, hi, _, hB_eq⟩ := mem_isolatedGapBlocks_iff.mp hB
    subst hB_eq
    have hy_mod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) ≡ i [MOD
        a] :=
      (mem_isolatedGapsMod_iff.mp hyB).2
    ext z
    constructor
    · rintro ⟨k₁', hk₁', rfl⟩
      have hs' : a * k₁' + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
        (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁', hk₁', k₂, hk₂, rfl⟩
      refine mem_isolatedGapsMod_iff.mpr ⟨hbij.mapsTo hs', ?_⟩
      have h1 := gapReflect_linearComb_modEq ha hab hcop huv hk₁' hk₂
      have h2 := gapReflect_linearComb_modEq ha hab hcop huv hk₁ hk₂
      exact (h1.trans h2.symm).trans hy_mod
    · intro hz
      have hzI : z ∈ isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
        (mem_isolatedGapsMod_iff.mp hz).1
      obtain ⟨s', hs'T, rfl⟩ := hbij.surjOn hzI
      obtain ⟨k₁', hk₁', k₂', hk₂', rfl⟩ :=
        (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mp hs'T
      have hz_mod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁' + b * k₂') ≡
          gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) [MOD a] :=
        (mem_isolatedGapsMod_iff.mp hz).2.trans hy_mod.symm
      have hk2_eq : k₂' = k₂ :=
        mod_eq_of_gapReflect_linearComb ha hab hcop huv hk₁' hk₂' hk₁ hk₂ hz_mod
      subst hk2_eq
      exact ⟨k₁', hk₁', rfl⟩
  · rintro ⟨k₂, hk₂, rfl⟩
    have hs0 : a * 0 + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
      (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨0, hu_pos, k₂, hk₂, rfl⟩
    have hy0 : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂) ∈
        isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) := hbij.mapsTo hs0
    obtain ⟨B, ⟨hB_mem, hy0B⟩, _⟩ := hpart.existsUnique_mem hy0
    have hB_eq : B = (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b *
        k₂)) ''
        Set.Iio u.natAbs := by
      obtain ⟨i, hi, _, rfl⟩ := mem_isolatedGapBlocks_iff.mp hB_mem
      have hy_mod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂) ≡ i
          [MOD a] :=
        (mem_isolatedGapsMod_iff.mp hy0B).2
      ext z
      constructor
      · intro hz
        obtain ⟨s', hs'T, rfl⟩ := hbij.surjOn (mem_isolatedGapsMod_iff.mp hz).1
        obtain ⟨k₁', hk₁', k₂', hk₂', rfl⟩ :=
          (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mp hs'T
        have hz_mod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁' + b * k₂') ≡
            gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂) [MOD a] :=
          (mem_isolatedGapsMod_iff.mp hz).2.trans hy_mod.symm
        have hk2_eq : k₂' = k₂ :=
          mod_eq_of_gapReflect_linearComb ha hab hcop huv hk₁' hk₂' hu_pos hk₂ hz_mod
        subst hk2_eq
        exact ⟨k₁', hk₁', rfl⟩
      · rintro ⟨k₁', hk₁', rfl⟩
        have hs' : a * k₁' + b * k₂
            ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
          (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁', hk₁', k₂, hk₂, rfl⟩
        refine mem_isolatedGapsMod_iff.mpr ⟨hbij.mapsTo hs', ?_⟩
        have h1 := gapReflect_linearComb_modEq ha hab hcop huv hk₁' hk₂
        have h2 := gapReflect_linearComb_modEq ha hab hcop huv hu_pos hk₂
        exact (h1.trans h2.symm).trans hy_mod
    dsimp only
    rw [← hB_eq]
    exact hB_mem

/-- Every block `B ∈ (closure {a, b}).isolatedGapBlocks a` corresponds to a unique index
`k₂ < v.natAbs` such that `B = (fun k₁ ↦ gapReflect (a * k₁ + b * k₂)) '' Set.Iio u.natAbs`. -/
theorem existsUnique_lt_snd_of_mem_isolatedGapBlocks {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {B : Set ℕ} (hB : B ∈ isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a) :
    ∃! k₂ : ℕ, k₂ < v.natAbs ∧
      B = (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
        Set.Iio u.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  have hB' := hB
  rw [isolatedGapBlocks_closure_pair_eq_image ha hab hcop huv] at hB'
  obtain ⟨k₂, hk₂, hEq⟩ := hB'
  dsimp only at hEq
  refine ⟨k₂, ⟨hk₂, hEq.symm⟩, ?_⟩
  rintro k₂' ⟨hk₂', hEq'⟩
  have hmem : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂') ∈ B := by
    rw [hEq']
    exact ⟨0, hu_pos, rfl⟩
  rw [← hEq] at hmem
  obtain ⟨k₁, hk₁, heq_ref⟩ := hmem
  dsimp only at heq_ref
  have hmod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂) ≡
      gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂') [MOD a] := by
    rw [heq_ref]
  exact (mod_eq_of_gapReflect_linearComb ha hab hcop huv hk₁ hk₂ hu_pos hk₂' hmod).symm

/-- Whenever `i ∈ [1, a - 1]` has a nonempty residue cell `I_{i,a}(⟨a, b⟩)`, there is a unique
`k₂ < v.natAbs` such that `I_{i,a}(⟨a, b⟩)` is the reflection image of `{a * k₁ + b * k₂}` for
`k₁ < u.natAbs`. -/
theorem isolatedGapsMod_eq_gapReflect_image_of_nonempty {a b i : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    ∃! k₂ : ℕ, k₂ < v.natAbs ∧
      isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a =
        (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
          Set.Iio u.natAbs :=
  existsUnique_lt_snd_of_mem_isolatedGapBlocks ha hab hcop huv
    (mem_isolatedGapBlocks_iff.mpr ⟨i, hi, hne, rfl⟩)

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
the residue partition `isolatedGapBlocks a` of `I(⟨a, b⟩)` has exactly `v.natAbs` blocks. -/
theorem ncard_isolatedGapBlocks_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard = v.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hu_pos : 0 < u.natAbs := huv.fst_natAbs_pos hb
  rw [isolatedGapBlocks_closure_pair_eq_image ha hab hcop huv]
  have hinj : Set.InjOn
      (fun k₂ ↦ (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) ''
        Set.Iio u.natAbs) (Set.Iio v.natAbs) := by
    intro k₂ hk₂ k₂' hk₂' hEq
    dsimp only at hEq
    have hmem : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂) ∈
        (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂')) ''
          Set.Iio u.natAbs := by
      rw [← hEq]
      exact ⟨0, hu_pos, rfl⟩
    obtain ⟨k₁', hk₁', heq_ref⟩ := hmem
    dsimp only at heq_ref
    have hmod : gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁' + b * k₂') ≡
        gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * 0 + b * k₂) [MOD a] := by
      rw [heq_ref]
    exact (mod_eq_of_gapReflect_linearComb ha hab hcop huv hk₁' hk₂' hu_pos hk₂ hmod).symm
  rw [hinj.ncard_image, ncard_Iio_nat]

/-- Integer-valued form of `#isolatedGapBlocks = |v|`. -/
theorem ncard_isolatedGapBlocks_closure_pair_int {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    ((isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard : ℤ) = |v| := by
  rw [ncard_isolatedGapBlocks_closure_pair ha hab hcop huv, Int.natCast_natAbs]

/-- For coprime `1 < a < b` with definitely least solution `(u, v)` of `a * x + b * y = 1`,
the pullback partition `isolatedDualBlocks a` of `T(⟨a, b⟩)` has exactly `v.natAbs` blocks. -/
theorem ncard_isolatedDualBlocks_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    (isolatedDualBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard = v.natAbs := by
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := subset_closure (by simp)
  have hpart := isPartitionOn_isolatedGapBlocks ha_mem (by omega : a ≠ 0)
  rw [isolatedDualBlocks_eq_image,
    hpart.ncard_preimage_bijOn (bijOn_gapReflect_isolatedDualElements hSym),
    ncard_isolatedGapBlocks_closure_pair ha hab hcop huv]

/-- Integer-valued form of `#isolatedDualBlocks = |v|`. -/
theorem ncard_isolatedDualBlocks_closure_pair_int {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    ((isolatedDualBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a).ncard : ℤ) = |v| := by
  rw [ncard_isolatedDualBlocks_closure_pair ha hab hcop huv, Int.natCast_natAbs]

/-- Every block `B ∈ (closure {a, b}).isolatedGapBlocks a` has cardinality `u.natAbs`. -/
theorem ncard_mem_isolatedGapBlocks_closure_pair {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    {B : Set ℕ} (hB : B ∈ isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a) :
    B.ncard = u.natAbs := by
  have hb : 1 < b := ha.trans hab
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hbij := bijOn_gapReflect_isolatedDualElements hSym
  obtain ⟨k₂, ⟨hk₂, hEq⟩, _⟩ := existsUnique_lt_snd_of_mem_isolatedGapBlocks ha hab hcop huv hB
  rw [hEq]
  have hinj : Set.InjOn
      (fun k₁ ↦ gapReflect (AddSubmonoid.closure ({a, b} : Set ℕ)) (a * k₁ + b * k₂)) (Set.Iio
          u.natAbs) := by
    intro k₁ hk₁ k₁' hk₁' heq_ref
    have hs1 : a * k₁ + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
      (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    have hs2 : a * k₁' + b * k₂ ∈ isolatedDualElements (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
      (mem_isolatedDualElements_closure_pair_iff ha hab hcop huv).mpr ⟨k₁', hk₁', k₂, hk₂, rfl⟩
    have hlin : a * k₁ + b * k₂ = a * k₁' + b * k₂ := hbij.injOn hs1 hs2 heq_ref
    exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : a * k₁ = a * k₁')
  rw [hinj.ncard_image, ncard_Iio_nat]

/-- **Smith's uniformity theorem**: for coprime `1 < a < b`, the residue partition
`isolatedGapBlocks a` of `I(⟨a, b⟩)` is uniform. -/
theorem isUniformPartitionOn_isolatedGapBlocks_closure_pair {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) :
    IsUniformPartitionOn (isolatedGapBlocks (AddSubmonoid.closure ({a, b} : Set ℕ)) a)
      (isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ))) := by
  have hNum : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have ha_mem : a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := subset_closure (by simp)
  have hdls := definitelyLeastSolution_spec ha (ha.trans hab) hcop
  rw [isUniformPartitionOn_iff_ncard_eq (finite_isolatedGaps hNum)]
  refine ⟨isPartitionOn_isolatedGapBlocks ha_mem (by omega : a ≠ 0), fun B₁ h₁ B₂ h₂ ↦ ?_⟩
  rw [ncard_mem_isolatedGapBlocks_closure_pair ha hab hcop hdls h₁,
    ncard_mem_isolatedGapBlocks_closure_pair ha hab hcop hdls h₂]

/-- For every nonempty residue cell `I_{i,a}(⟨a, b⟩)` with `i ∈ [1, a - 1]`,
`#I_{i,a}(⟨a, b⟩) = u.natAbs`. -/
theorem ncard_isolatedGapsMod_closure_pair {a b i : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    (isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a).ncard = u.natAbs :=
  ncard_mem_isolatedGapBlocks_closure_pair ha hab hcop huv
    (mem_isolatedGapBlocks_iff.mpr ⟨i, hi, hne, rfl⟩)

/-- Integer-valued form of `#I_{i,a}(⟨a, b⟩) = |u|`. -/
theorem ncard_isolatedGapsMod_closure_pair_int {a b i : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v))
    (hi : i ∈ Set.Icc 1 (a - 1))
        (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    ((isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a).ncard : ℤ) = |u| := by
  rw [ncard_isolatedGapsMod_closure_pair ha hab hcop huv hi hne, Int.natCast_natAbs]

end ResiduePartitions

/-! ### Concrete Examples -/

section ConcreteExamples

private lemma isolatedGaps_closure_pair_eq_image_finset {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (hab : a < b) (hcop : a.Coprime b) (huv : IsDefinitelyLeastSolution a b (u, v)) :
    isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (((Finset.range u.natAbs ×ˢ Finset.range v.natAbs).image
        (fun p : ℕ × ℕ ↦ (a - 1) * (b - 1) - 1 - (a * p.1 + b * p.2)) : Finset ℕ) : Set ℕ) := by
  have hb : 1 < b := ha.trans hab
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hcond : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = (a - 1) * (b - 1) :=
    numericalConductor_closure_pair ha hb hcop
  have himg := (bijOn_gapReflect_isolatedDualElements hSym).image_eq
  rw [← himg, isolatedDualElements_closure_pair_eq_image ha hab hcop huv]
  ext y
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Iio, Finset.mem_coe, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, gapReflect_def, hcond]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨a * p.1 + b * p.2, ⟨p, hp, rfl⟩, rfl⟩

/-- Concrete example `⟨9, 13⟩`: `I(⟨9, 13⟩)` has cardinality `6`. -/
theorem ncard_isolatedGaps_closure_9_13 :
    (isolatedGaps (AddSubmonoid.closure ({9, 13} : Set ℕ))).ncard = 6 := by
  have hdls : IsDefinitelyLeastSolution 9 13 (3, -2) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_9_13]
  simpa using ncard_isolatedGaps_closure_pair (a := 9) (b := 13) (by decide) (by decide)
    (by decide) hdls

/-- Concrete example `⟨9, 13⟩`: `I(⟨9, 13⟩) = {64, 73, 77, 82, 86, 95}`. -/
theorem isolatedGaps_closure_9_13 :
    isolatedGaps (AddSubmonoid.closure ({9, 13} : Set ℕ)) = {64, 73, 77, 82, 86, 95} := by
  have hdls : IsDefinitelyLeastSolution 9 13 (3, -2) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_9_13]
  rw [isolatedGaps_closure_pair_eq_image_finset (a := 9) (b := 13) (by decide) (by decide)
    (by decide) hdls]
  have hfin : (Finset.range (3 : ℤ).natAbs ×ˢ Finset.range (-2 : ℤ).natAbs).image
      (fun p : ℕ × ℕ ↦ (9 - 1) * (13 - 1) - 1 - (9 * p.1 + 13 * p.2)) =
      ({64, 73, 77, 82, 86, 95} : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨8, 13⟩`: `I(⟨8, 13⟩)` has cardinality `15`. -/
theorem ncard_isolatedGaps_closure_8_13 :
    (isolatedGaps (AddSubmonoid.closure ({8, 13} : Set ℕ))).ncard = 15 := by
  have hdls : IsDefinitelyLeastSolution 8 13 (5, -3) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_8_13]
  simpa using ncard_isolatedGaps_closure_pair (a := 8) (b := 13) (by decide) (by decide)
    (by decide) hdls

/-- Concrete example `⟨8, 13⟩`:
`I(⟨8, 13⟩) = {25, 33, 38, 41, 46, 49, 51, 54, 57, 59, 62, 67, 70, 75, 83}`. -/
theorem isolatedGaps_closure_8_13 :
    isolatedGaps (AddSubmonoid.closure ({8, 13} : Set ℕ)) =
      {25, 33, 38, 41, 46, 49, 51, 54, 57, 59, 62, 67, 70, 75, 83} := by
  have hdls : IsDefinitelyLeastSolution 8 13 (5, -3) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_8_13]
  rw [isolatedGaps_closure_pair_eq_image_finset (a := 8) (b := 13) (by decide) (by decide)
    (by decide) hdls]
  have hfin : (Finset.range (5 : ℤ).natAbs ×ˢ Finset.range (-3 : ℤ).natAbs).image
      (fun p : ℕ × ℕ ↦ (8 - 1) * (13 - 1) - 1 - (8 * p.1 + 13 * p.2)) =
      ({25, 33, 38, 41, 46, 49, 51, 54, 57, 59, 62, 67, 70, 75, 83} : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: the residue partition modulo `7` has `3` blocks. -/
theorem ncard_isolatedGapBlocks_closure_7_16 :
    (isolatedGapBlocks (AddSubmonoid.closure ({7, 16} : Set ℕ)) 7).ncard = 3 := by
  have hdls : IsDefinitelyLeastSolution 7 16 (7, -3) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_7_16]
  simpa using ncard_isolatedGapBlocks_closure_pair (a := 7) (b := 16) (by decide) (by decide)
    (by decide) hdls

/-- Concrete example `⟨7, 16⟩`: exact 21-element isolated-gap set. -/
theorem isolatedGaps_closure_7_16 :
    isolatedGaps (AddSubmonoid.closure ({7, 16} : Set ℕ)) =
      {15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75, 82, 89} := by
  have hdls : IsDefinitelyLeastSolution 7 16 (7, -3) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_7_16]
  rw [isolatedGaps_closure_pair_eq_image_finset (a := 7) (b := 16) (by decide) (by decide)
    (by decide) hdls]
  have hfin : (Finset.range (7 : ℤ).natAbs ×ˢ Finset.range (-3 : ℤ).natAbs).image
      (fun p : ℕ × ℕ ↦ (7 - 1) * (16 - 1) - 1 - (7 * p.1 + 16 * p.2)) =
      ({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75, 82, 89} :
        Finset ℕ) := by decide
  rw [hfin]
  simp

private lemma isolatedGapsMod_eq_filter_coe {S : AddSubmonoid ℕ} {F : Finset ℕ}
    (hI : isolatedGaps S = (F : Set ℕ)) (i m : ℕ) :
    isolatedGapsMod S i m = ((F.filter fun s ↦ s % m = i % m : Finset ℕ) : Set ℕ) := by
  ext s
  simp [mem_isolatedGapsMod_iff, hI, Nat.ModEq]

private lemma isolatedGaps_closure_7_16_finset :
    isolatedGaps (AddSubmonoid.closure ({7, 16} : Set ℕ)) =
      (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75, 82, 89} :
        Finset ℕ) : Set ℕ) := by
  rw [isolatedGaps_closure_7_16]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{1,7}(⟨7, 16⟩) = {15, 22, 29, 36, 43, 50, 57}`. -/
theorem isolatedGapsMod_closure_7_16_1 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 1 7
        = {15, 22, 29, 36, 43, 50, 57} := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 1 % 7) =
      ({15, 22, 29, 36, 43, 50, 57} : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{2,7}(⟨7, 16⟩) = ∅`. -/
theorem isolatedGapsMod_closure_7_16_2 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 2 7 = ∅ := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 2 % 7) = (∅ : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{3,7}(⟨7, 16⟩) = {31, 38, 45, 52, 59, 66, 73}`. -/
theorem isolatedGapsMod_closure_7_16_3 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 3 7
        = {31, 38, 45, 52, 59, 66, 73} := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 3 % 7) =
      ({31, 38, 45, 52, 59, 66, 73} : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{4,7}(⟨7, 16⟩) = ∅`. -/
theorem isolatedGapsMod_closure_7_16_4 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 4 7 = ∅ := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 4 % 7) = (∅ : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{5,7}(⟨7, 16⟩) = {47, 54, 61, 68, 75, 82, 89}`. -/
theorem isolatedGapsMod_closure_7_16_5 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 5 7
        = {47, 54, 61, 68, 75, 82, 89} := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 5 % 7) =
      ({47, 54, 61, 68, 75, 82, 89} : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: `I_{6,7}(⟨7, 16⟩) = ∅`. -/
theorem isolatedGapsMod_closure_7_16_6 :
    isolatedGapsMod (AddSubmonoid.closure ({7, 16} : Set ℕ)) 6 7 = ∅ := by
  rw [isolatedGapsMod_eq_filter_coe isolatedGaps_closure_7_16_finset]
  have hfin : (({15, 22, 29, 31, 36, 38, 43, 45, 47, 50, 52, 54, 57, 59, 61, 66, 68, 73, 75,
      82, 89} : Finset ℕ).filter fun s ↦ s % 7 = 6 % 7) = (∅ : Finset ℕ) := by decide
  rw [hfin]
  simp

/-- Concrete example `⟨7, 16⟩`: every block of the residue partition modulo `7` has cardinality
`7`. -/
theorem ncard_mem_isolatedGapBlocks_closure_7_16 {B : Set ℕ}
    (hB : B ∈ isolatedGapBlocks (AddSubmonoid.closure ({7, 16} : Set ℕ)) 7) :
    B.ncard = 7 := by
  have hdls : IsDefinitelyLeastSolution 7 16 (7, -3) := by
    rw [isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
      (by decide), definitelyLeastSolution_7_16]
  simpa using ncard_mem_isolatedGapBlocks_closure_pair (a := 7) (b := 16) (by decide) (by decide)
    (by decide) hdls hB

end ConcreteExamples

end Papers.arxiv_2406_09848
