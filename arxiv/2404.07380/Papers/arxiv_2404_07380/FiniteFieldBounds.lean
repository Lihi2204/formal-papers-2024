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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2404_07380.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2404_07380.FiniteField
import Papers.arxiv_2404_07380.SpreadSets

/-!
# Finite-Field Skew-Corner-Free Bounds and Section 3 Witnesses

This module completes the Section 3 finite-field formalization of `arXiv:2404.07380`:

- `Papers.arxiv_2404_07380.skewCornerFree_card_le_rpow_ff` (`thm:corners_bounds_ff`,
  `ostuni_2025.tex:129-131, 444-454`): every skew-corner-free subset `A ⊆ E × E` of a
  finite-dimensional vector space `E` over a finite field `F` satisfies
  `|A| ≤ 2 ^ (-c₀ * (dim_F E) ^ (1/9)) * |E|^2` for a universal constant `c₀ > 0`.
- `Papers.arxiv_2404_07380.skewCornerFree_card_le_q_pow_ff`: reformulates the bound in base
  `q = |F|` with exponent `2 * n - (c₀ / log₂ q) * n ^ (1 / 9)`.
- Explicit Section 3 counterexamples and boundary witnesses (under standard Lean axioms):
  - `Papers.arxiv_2404_07380.decoupling_ff_odd_counterexample` (`lem:decoupling_ff` at `p = 1`)
  - `Papers.arxiv_2404_07380.corners_bounds_ff_universal_const_counterexample` (necessity of
    `q`-dependence in the `q^{2n - Ω(n^{1/9})}` phrasing of `thm:corners_bounds_ff`)
  - `Papers.arxiv_2404_07380.sifting_zero_norm_counterexample` (boundary witness for `0 < L`
    in `lem:sifting`)

`skewCornerFree_card_le_rpow_ff` and `skewCornerFree_card_le_q_pow_ff` depend on
`AddChar.finiteFieldAlmostPeriodicity_pillar` (via `strucvspseudo_ff`). All three counterexamples
and boundary witnesses use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Elementary Bound and Spread-Subspace Bridges -/

section Helpers

private lemma card_le_half_sq_of_isSkewCornerFree
    {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset (G × G)) (hG : 2 ≤ Fintype.card G)
    (hA : IsSkewCornerFree (A : Set (G × G))) :
    (#A : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card G : ℝ) ^ 2 := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hG2 : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG
  have huniv_ne : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  obtain ⟨x₀, _, hx₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G) (fun x ↦ #(columnSlice A x)) huniv_ne
  set k : ℕ := #(columnSlice A x₀)
  by_cases hk : k ≤ 1
  · have hsum : #A ≤ Fintype.card G * k := by
      rw [← sum_card_columnSlice_eq A]
      calc
        ∑ x : G, #(columnSlice A x) ≤ ∑ _x : G, k :=
          Finset.sum_le_sum fun x _ ↦ hx₀_max x (Finset.mem_univ x)
        _ = Fintype.card G * k := by simp
    have hA_le_G : (#A : ℝ) ≤ Fintype.card G := by
      have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have hsumR : (#A : ℝ) ≤ (Fintype.card G : ℝ) * (k : ℝ) := by exact_mod_cast hsum
      nlinarith
    nlinarith
  · have hk2 : 2 ≤ k := by omega
    have hcol_ne : (columnSlice A x₀).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀⟩ := hcol_ne
    let E : Finset G := ((columnSlice A x₀).erase y₀).image fun y ↦ x₀ + (y - y₀)
    have hE_card : #E = k - 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_erase_of_mem hy₀
      · intro y₁ y₂ h
        exact sub_left_injective (add_left_cancel h)
    have hE_empty : ∀ x ∈ E, columnSlice A x = ∅ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_erase] at hy
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y' hy'
      have hmem1 : (x₀, y₀) ∈ (A : Set (G × G)) := (mem_columnSlice_iff A x₀ y₀).mp hy₀
      have hmem2 : (x₀, y₀ + (y - y₀)) ∈ (A : Set (G × G)) := by
        rw [add_sub_cancel]
        exact (mem_columnSlice_iff A x₀ y).mp hy.2
      have hmem3 : (x₀ + (y - y₀), y') ∈ (A : Set (G × G)) :=
        (mem_columnSlice_iff A (x₀ + (y - y₀)) y').mp hy'
      rw [isSkewCornerFree_def] at hA
      have hc : IsSkewCorner (A : Set (G × G)) x₀ y₀ y' (y - y₀) :=
        (isSkewCorner_def (A : Set (G × G)) x₀ y₀ y' (y - y₀)).mpr ⟨hmem1, hmem2, hmem3⟩
      exact hy.1 (sub_eq_zero.mp (hA x₀ y₀ y' (y - y₀) hc))
    have hk_le_G : k ≤ Fintype.card G := Finset.card_le_univ (columnSlice A x₀)
    have hE_sub : E ⊆ Finset.univ := Finset.subset_univ E
    have hsum_A : #A ≤ (Fintype.card G - (k - 1)) * k := by
      rw [← sum_card_columnSlice_eq A, ← Finset.sum_sdiff hE_sub]
      have hsumE : ∑ x ∈ E, #(columnSlice A x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hE_empty x hx, Finset.card_empty]
      rw [hsumE, add_zero]
      calc
        ∑ x ∈ Finset.univ \ E, #(columnSlice A x)
          ≤ ∑ _x ∈ Finset.univ \ E, k :=
            Finset.sum_le_sum fun x _ ↦ hx₀_max x (Finset.mem_univ x)
        _ = #(Finset.univ \ E) * k := by simp
        _ = (Fintype.card G - #E) * k := by
            rw [Finset.card_sdiff_of_subset hE_sub, Finset.card_univ]
        _ = (Fintype.card G - (k - 1)) * k := by rw [hE_card]
    have hA_real : (#A : ℝ) ≤ ((Fintype.card G : ℝ) - ((k : ℝ) - 1)) * (k : ℝ) := by
      have hk1_le : 1 ≤ k := by omega
      have hk1_le_G : k - 1 ≤ Fintype.card G := by omega
      have hnat : (#A : ℝ) ≤ (((Fintype.card G - (k - 1) : ℕ) : ℝ)) * (k : ℝ) := by
        exact_mod_cast hsum_A
      rwa [Nat.cast_sub hk1_le_G, Nat.cast_sub hk1_le, Nat.cast_one] at hnat
    have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hsq_nonneg : 0 ≤ ((Fintype.card G : ℝ) - (k : ℝ)) ^ 2 + (k : ℝ) * ((k : ℝ) - 2) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (by linarith))
    nlinarith

private lemma isSimSpreadFF_of_isSimSpreadSubspace_vadd
    {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
    (V : Submodule F E) [Fintype V] (w : E) (x : E → E)
    (col : E → Finset E) (r : ℕ) (lam : ℝ)
    (hsp : IsSimSpreadSubspace V
      (w +ᵥ (Set.toFinite (V : Set E)).toFinset) r lam
      (fun g ↦ (-x g +ᵥ col g) ∩ (Set.toFinite (V : Set E)).toFinset)) :
    IsSimSpreadFF (F := F) (E := V) Finset.univ r lam
      (fun v : V ↦ ((-x (w + (v : E)) +ᵥ col (w + (v : E))) ∩
        (Set.toFinite (V : Set E)).toFinset).preimage
          Subtype.val Subtype.val_injective.injOn) := by
  let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
  let colE : E → Finset E := fun g ↦ (-x g +ᵥ col g) ∩ Vf
  have hsub : ∀ g ∈ w +ᵥ Vf, ∀ y ∈ colE g, y ∈ V := by
    intro g _ y hy
    exact (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hy).2
  have hsp' := (isSimSpreadSubspace_iff_isSimSpreadFF V (w +ᵥ Vf) r lam colE hsub).mp hsp
  rw [isSimSpreadFF_def] at hsp' ⊢
  intro U hU z
  have ⟨z', hz'⟩ : ∃ z' : E → V, ∀ v : V, z' (w + (v : E)) = z v := by
    classical
    refine ⟨fun g ↦ if hg : g - w ∈ V then z ⟨g - w, hg⟩ else 0, fun v ↦ ?_⟩
    have hv : (w + (v : E)) - w ∈ V := by simp
    dsimp only
    split_ifs
    congr 1
    ext
    simp
  have hbij : ∀ φ : E → ℝ, ∑ v ∈ (Finset.univ : Finset V), φ (w + (v : E)) = ∑ g ∈ w +ᵥ Vf, φ g :=
    fun φ ↦ Finset.sum_bij (fun (v : V) _ ↦ w + (v : E))
      (fun v _ ↦ Finset.mem_vadd_finset.mpr
        ⟨(v : E), (Set.Finite.mem_toFinset _).mpr v.2, vadd_eq_add _ _⟩)
      (fun v₁ _ v₂ _ h ↦ Subtype.ext (add_left_cancel h))
      (fun g hg ↦ by
        rcases Finset.mem_vadd_finset.mp hg with ⟨u, hu, rfl⟩
        exact ⟨⟨u, (Set.Finite.mem_toFinset _).mp hu⟩, Finset.mem_univ _, vadd_eq_add _ _⟩)
      (fun _ _ ↦ rfl)
  let colV : E → Finset V :=
    fun g ↦ (colE g).preimage (Subtype.val : V → E) Subtype.val_injective.injOn
  let Uf : Finset V := (Set.toFinite (U : Set V)).toFinset
  have hlhs :
      ∑ v : V, ((#((-z v +ᵥ colV (w + (v : E))) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 =
      ∑ g ∈ w +ᵥ Vf, ((#((-z' g +ᵥ colV g) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 := by
    have hcongr :
        ∑ v : V, ((#((-z v +ᵥ colV (w + (v : E))) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 =
        ∑ v : V, ((#((-z' (w + (v : E)) +ᵥ colV (w + (v : E))) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hz' v]
    exact hcongr.trans (hbij fun g ↦ ((#((-z' g +ᵥ colV g) ∩ Uf) : ℝ) / (#Uf : ℝ)) ^ 2)
  have hrhs :
      ∑ v : V, ((#(colV (w + (v : E))) : ℝ) / (Fintype.card V : ℝ)) ^ 2 =
      ∑ g ∈ w +ᵥ Vf, ((#(colV g) : ℝ) / (Fintype.card V : ℝ)) ^ 2 :=
    hbij fun g ↦ ((#(colV g) : ℝ) / (Fintype.card V : ℝ)) ^ 2
  have hgoal := hsp' U hU z'
  dsimp only [colV, colE, Vf, Uf] at hlhs hrhs hgoal ⊢
  rw [hlhs, hrhs]
  exact hgoal

private lemma card_preimage_inter_subFinset
    {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [Finite E] [DecidableEq E]
    (V : Submodule F E) (S : Finset E) :
    #((S ∩ (Set.toFinite (V : Set E)).toFinset).preimage (Subtype.val : V → E)
        Subtype.val_injective.injOn) =
      #(S ∩ (Set.toFinite (V : Set E)).toFinset) := by
  classical
  have himg : ((S ∩ (Set.toFinite (V : Set E)).toFinset).preimage (Subtype.val : V → E)
      Subtype.val_injective.injOn).image (Subtype.val : V → E) =
      S ∩ (Set.toFinite (V : Set E)).toFinset := by
    ext y
    simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_inter, Set.Finite.mem_toFinset,
      SetLike.mem_coe]
    constructor
    · rintro ⟨⟨z, _⟩, ⟨hzS, hzV⟩, rfl⟩
      exact ⟨hzS, hzV⟩
    · rintro ⟨hyS, hyV⟩
      exact ⟨⟨y, hyV⟩, ⟨hyS, hyV⟩, rfl⟩
  conv_rhs => rw [← himg]
  rw [Finset.card_image_of_injective _ Subtype.val_injective]

private lemma isSkewCornerFree_subspace_slice
    {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E] [Finite E] [DecidableEq E]
    (A : Finset (E × E)) (hA : IsSkewCornerFree (A : Set (E × E)))
    (V : Submodule F E) [Fintype V] (w : E) (x : E → E) :
    let Vf := (Set.toFinite (V : Set E)).toFinset
    let colV : V → Finset V := fun v ↦
      ((-x (w + (v : E)) +ᵥ columnSlice A (w + (v : E))) ∩ Vf).preimage Subtype.val
        Subtype.val_injective.injOn
    let A' : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.2 ∈ colV p.1
    IsSkewCornerFree (A' : Set (V × V)) := by
  intro Vf colV A'
  let B : Finset (E × E) := vShift (hShift A (-w)) (fun g ↦ -x (g + w))
  have hB : IsSkewCornerFree (B : Set (E × E)) :=
    isSkewCornerFree_vShift _ (isSkewCornerFree_hShift (-w) hA)
  have hmem_B : ∀ v y : V, (v, y) ∈ A' → ((v : E), (y : E)) ∈ B := by
    intro v y hvy
    have hycol : y ∈ colV v := (Finset.mem_filter.mp hvy).2
    have hyE : (y : E) ∈ (-x (w + (v : E)) +ᵥ columnSlice A (w + (v : E))) ∩ Vf :=
      Finset.mem_preimage.mp hycol
    obtain ⟨c, hc, hce⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp hyE).1
    rw [vadd_eq_add] at hce
    have hc_eq : c = (y : E) + x (w + (v : E)) := by
      calc
        c = x (w + (v : E)) + (-x (w + (v : E)) + c) := by abel
        _ = x (w + (v : E)) + (y : E) := by rw [hce]
        _ = (y : E) + x (w + (v : E)) := add_comm _ _
    have hcA : (w + (v : E), (y : E) + x (w + (v : E))) ∈ A :=
      (mem_columnSlice_iff A _ _).mp (hc_eq ▸ hc)
    simp only [B, mem_vShift_iff, mem_hShift_iff, sub_neg_eq_add]
    simpa [add_comm (v : E) w, add_assoc] using hcA
  rw [isSkewCornerFree_def]
  intro v y y' h hc
  rw [isSkewCorner_def] at hc
  simp only [Finset.mem_coe] at hc
  have hB_corner : IsSkewCorner (B : Set (E × E)) (v : E) (y : E) (y' : E) (h : E) := by
    rw [isSkewCorner_def]
    exact ⟨hmem_B v y hc.1, by simpa using hmem_B v (y + h) hc.2.1,
      by simpa using hmem_B (v + h) y' hc.2.2⟩
  exact Subtype.ext ((isSkewCornerFree_def (B : Set (E × E))).mp hB _ _ _ _ hB_corner)

private lemma ff_dim_contradiction (C_sp d : ℝ) (hC_sp : 0 < C_sp) (hd_ge1 : 1 ≤ d)
    {n q_dim q_codim : ℕ} (hn1 : 1 ≤ n) (hsum : q_codim + q_dim = n)
    (hcodim : q_codim ≤ (⌈C_sp * (2 * d + 1) ^ 8⌉₊ + 1) * ⌈2 * (2 * d) / (1 / 128 : ℝ)⌉₊)
    (hdim : (q_dim : ℝ) ≤ 6 * d + 1)
    (hd_lt : d < (1 / ((513 * (6561 * C_sp + 2) + 7) + 1)) * (n : ℝ) ^ (1 / 9 : ℝ)) : False := by
  set K₀ : ℝ := 513 * (6561 * C_sp + 2) + 7
  set c₀ : ℝ := 1 / (K₀ + 1)
  have hK₀_ge : 1 ≤ K₀ := by dsimp only [K₀]; linarith
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hd_nn : 0 ≤ d := by linarith
  have hd8 : 1 ≤ d ^ 8 := one_le_pow₀ hd_ge1
  have hr_le : ((⌈C_sp * (2 * d + 1) ^ 8⌉₊ + 1 : ℕ) : ℝ) ≤ (6561 * C_sp + 2) * d ^ 8 := by
    have hceil : (⌈C_sp * (2 * d + 1) ^ 8⌉₊ : ℝ) < C_sp * (2 * d + 1) ^ 8 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpow8 : (2 * d + 1) ^ 8 ≤ (3 * d) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    have h38 : (3 * d) ^ 8 = 6561 * d ^ 8 := by ring
    push_cast
    nlinarith
  have hk_le : (⌈2 * (2 * d) / (1 / 128 : ℝ)⌉₊ : ℝ) ≤ 513 * d := by
    have hceil : (⌈2 * (2 * d) / (1 / 128 : ℝ)⌉₊ : ℝ) < 2 * (2 * d) / (1 / 128 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hcodim_real : (q_codim : ℝ) ≤ 513 * (6561 * C_sp + 2) * d ^ 9 := by
    have h1 : (q_codim : ℝ) ≤ ((⌈C_sp * (2 * d + 1) ^ 8⌉₊ + 1 : ℕ) : ℝ) *
        (⌈2 * (2 * d) / (1 / 128 : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast hcodim
    have h2 : ((⌈C_sp * (2 * d + 1) ^ 8⌉₊ + 1 : ℕ) : ℝ) *
        (⌈2 * (2 * d) / (1 / 128 : ℝ)⌉₊ : ℝ) ≤ ((6561 * C_sp + 2) * d ^ 8) * (513 * d) :=
      mul_le_mul hr_le hk_le (Nat.cast_nonneg _) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  have hdim_le : (q_dim : ℝ) ≤ 7 * d ^ 9 := by
    have hd9 : d ≤ d ^ 9 := by
      calc
        d = d * 1 := (mul_one d).symm
        _ ≤ d * d ^ 8 := mul_le_mul_of_nonneg_left hd8 hd_nn
        _ = d ^ 9 := by ring
    linarith
  have hn_le : (n : ℝ) ≤ K₀ * d ^ 9 := by
    have hsum_real : (n : ℝ) = (q_codim : ℝ) + (q_dim : ℝ) := by exact_mod_cast hsum.symm
    calc
      (n : ℝ) = (q_codim : ℝ) + (q_dim : ℝ) := hsum_real
      _ ≤ 513 * (6561 * C_sp + 2) * d ^ 9 + 7 * d ^ 9 := add_le_add hcodim_real hdim_le
      _ = K₀ * d ^ 9 := by dsimp only [K₀]; ring
  have hd9_lt : d ^ 9 < c₀ ^ 9 * (n : ℝ) := by
    have hpow9 : d ^ 9 < (c₀ * (n : ℝ) ^ (1 / 9 : ℝ)) ^ 9 :=
      pow_lt_pow_left₀ hd_lt hd_nn (by norm_num)
    have hn9 : ((n : ℝ) ^ (1 / 9 : ℝ)) ^ (9 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rwa [mul_pow, hn9] at hpow9
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp only [c₀]
    rw [div_le_one (by linarith)]
    linarith
  have hc₀9_lt : c₀ ^ 9 < 1 / K₀ := by
    have hc₀9_le : c₀ ^ 9 ≤ c₀ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hc₀_pos.le hc₀_le1 (by norm_num : 1 ≤ 9)
    have hc₀_lt : c₀ < 1 / K₀ := by
      dsimp only [c₀]
      exact div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
    exact hc₀9_le.trans_lt hc₀_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcontra : d ^ 9 < (1 / K₀) * (n : ℝ) :=
    hd9_lt.trans (mul_lt_mul_of_pos_right hc₀9_lt hn_pos)
  have hle_d9 : (1 / K₀) * (n : ℝ) ≤ d ^ 9 := by
    have hmul := mul_le_mul_of_nonneg_left hn_le (show (0 : ℝ) ≤ 1 / K₀ by positivity)
    rwa [← mul_assoc, one_div_mul_cancel (by linarith), one_mul] at hmul
  exact hcontra.not_ge hle_d9

end Helpers

/-! ### Main Finite-Field Bounds (`thm:corners_bounds_ff`) -/

section MainFF

/-- **Finite-field skew-corner-free bound** (`thm:corners_bounds_ff`,
`ostuni_2025.tex:129-131, 444-454`): there exists an absolute constant `c₀ > 0` such that any
skew-corner-free subset `A ⊆ E × E` of a finite-dimensional vector space `E` over a finite field
`F` satisfies `|A| ≤ 2 ^ (-c₀ * (dim_F E) ^ (1 / 9)) * |E| ^ 2`.
Depends on `AddChar.finiteFieldAlmostPeriodicity_pillar`. -/
theorem skewCornerFree_card_le_rpow_ff :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
      (A : Finset (E × E)), IsSkewCornerFree (A : Set (E × E)) →
        (#A : ℝ) ≤ (2 : ℝ) ^ (-c₀ * (Module.finrank F E : ℝ) ^ (1 / 9 : ℝ)) *
          (Fintype.card E : ℝ) ^ 2 := by
  obtain ⟨C_sp, hC_sp_pos, hStruc⟩ :=
    strucvspseudo_ff (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  let c₀ : ℝ := 1 / ((513 * (6561 * C_sp + 2) + 7) + 1)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro F _ _ E _ _ _ _ A hA
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have : Module.Finite F E := Module.Finite.of_finite
  set n : ℕ := Module.finrank F E
  have hE_card : Fintype.card E = Fintype.card F ^ n := Module.card_eq_pow_finrank
  by_cases hA0 : A = ∅
  · subst hA0
    simp only [card_empty, Nat.cast_zero]
    positivity
  by_cases hn0 : n = 0
  · have hE1 : Fintype.card E = 1 := by rw [hE_card, hn0, pow_zero]
    have hA1 : #A ≤ 1 := by
      have := Finset.card_le_univ A
      simpa [Fintype.card_prod, hE1] using this
    have hnR : (n : ℝ) = 0 := by exact_mod_cast hn0
    rw [hnR, Real.zero_rpow (by norm_num : (1 / 9 : ℝ) ≠ 0), mul_zero, Real.rpow_zero, one_mul,
      hE1, Nat.cast_one, one_pow]
    exact_mod_cast hA1
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hE2 : 2 ≤ Fintype.card E := by
    rw [hE_card]
    calc
      2 ≤ Fintype.card F := hF2
      _ = Fintype.card F ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card F ^ n := Nat.pow_le_pow_right (by omega) hn1
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0).card_pos
  have hE_pos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr (by omega)
  have hhalf : (#A : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card E : ℝ) ^ 2 :=
    card_le_half_sq_of_isSkewCornerFree A hE2 hA
  by_cases hsmall : c₀ * (n : ℝ) ^ (1 / 9 : ℝ) ≤ 1
  · have hexp : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-c₀ * (n : ℝ) ^ (1 / 9 : ℝ)) := by
      calc
        (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (-c₀ * (n : ℝ) ^ (1 / 9 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact hhalf.trans (mul_le_mul_of_nonneg_right hexp (sq_nonneg _))
  push Not at hsmall
  by_contra hgt
  push Not at hgt
  set d : ℝ := Real.logb 2 ((Fintype.card E : ℝ) ^ 2 / (#A : ℝ))
  have hratio_ge : 2 ≤ (Fintype.card E : ℝ) ^ 2 / (#A : ℝ) := by
    rw [le_div_iff₀ hA_pos]
    linarith
  have hd_ge1 : 1 ≤ d := by
    dsimp only [d]
    rw [← Real.logb_self_eq_one (show (1 : ℝ) < 2 by norm_num)]
    exact Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num) hratio_ge
  have hA_dens : (#A : ℝ) = (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 2 := by
    have h2d : (2 : ℝ) ^ d = (Fintype.card E : ℝ) ^ 2 / (#A : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos (sq_pos_of_pos hE_pos) hA_pos)
    rw [Real.rpow_neg (by norm_num), h2d, inv_div, div_mul_cancel₀ _ (sq_pos_of_pos hE_pos).ne']
  have hd_lt : d < c₀ * (n : ℝ) ^ (1 / 9 : ℝ) := by
    have h2lt : (2 : ℝ) ^ (-c₀ * (n : ℝ) ^ (1 / 9 : ℝ)) < (2 : ℝ) ^ (-d) := by
      have h1 : (2 : ℝ) ^ (-c₀ * (n : ℝ) ^ (1 / 9 : ℝ)) * (Fintype.card E : ℝ) ^ 2 <
          (2 : ℝ) ^ (-d) * (Fintype.card E : ℝ) ^ 2 := by
        rwa [← hA_dens]
      exact lt_of_mul_lt_mul_right h1 (sq_nonneg _)
    by_contra hle
    push Not at hle
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (by linarith : -d ≤ -c₀ * (n : ℝ) ^ (1 / 9 : ℝ))
    linarith
  let col : E → Finset E := columnSlice A
  have hcol_sum : ∑ g : E, (#(col g) : ℝ) = (#A : ℝ) := by
    exact_mod_cast sum_card_columnSlice_eq A
  have hCS : (#A : ℝ) ^ 2 ≤ (Fintype.card E : ℝ) * ∑ g : E, (#(col g) : ℝ) ^ 2 := by
    rw [← hcol_sum]
    simpa [Finset.card_univ] using (sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset E)) (f := fun g : E ↦ (#(col g) : ℝ)))
  have hcol_sq :
      (2 : ℝ) ^ (-(2 * d)) * (Fintype.card E : ℝ) ^ 3 ≤ ∑ g : E, (#(col g) : ℝ) ^ 2 := by
    have h2_2d : (2 : ℝ) ^ (-(2 * d)) = ((2 : ℝ) ^ (-d)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have hsq_A : (#A : ℝ) ^ 2 = (2 : ℝ) ^ (-(2 * d)) * (Fintype.card E : ℝ) ^ 4 := by
      rw [hA_dens, mul_pow, ← h2_2d]
      ring
    have hmul : (Fintype.card E : ℝ) * ((2 : ℝ) ^ (-(2 * d)) * (Fintype.card E : ℝ) ^ 3) ≤
        (Fintype.card E : ℝ) * ∑ g : E, (#(col g) : ℝ) ^ 2 := by
      calc
        (Fintype.card E : ℝ) * ((2 : ℝ) ^ (-(2 * d)) * (Fintype.card E : ℝ) ^ 3)
          = (#A : ℝ) ^ 2 := by rw [hsq_A]; ring
        _ ≤ (Fintype.card E : ℝ) * ∑ g : E, (#(col g) : ℝ) ^ 2 := hCS
    exact le_of_mul_le_mul_left hmul hE_pos
  set r : ℕ := ⌈C_sp * (2 * d + 1) ^ 8⌉₊ + 1
  have hr1 : 1 ≤ r := by omega
  obtain ⟨V, x, w, hV_codim, hV_sp, hV_dens⟩ := exists_subspace_isSimSpreadSubspace (F := F)
    (show (0 : ℝ) < 1 / 128 by norm_num) (show (1 / 128 : ℝ) < 1 by norm_num) r
    (show 0 ≤ 2 * d by linarith) col hcol_sq
  let Vf : Finset E := (Set.toFinite (V : Set E)).toFinset
  have : Fintype V := Fintype.ofFinite V
  have : Module.Finite F V := Module.Finite.of_finite
  let colV : V → Finset V := fun v ↦
    ((-x (w + (v : E)) +ᵥ col (w + (v : E))) ∩ Vf).preimage
      Subtype.val Subtype.val_injective.injOn
  let A' : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ p.2 ∈ colV p.1
  have hcolSliceA' : columnSlice A' = colV := by
    ext v y
    simp [A', mem_columnSlice_iff]
  have hA'_card : (#A' : ℝ) = ∑ v : V, (#(colV v) : ℝ) := by
    have hsum := (sum_card_columnSlice_eq A').symm
    rw [hcolSliceA'] at hsum
    exact_mod_cast hsum
  have hVf_card : #Vf = Fintype.card V := by
    rw [← Fintype.card_coe Vf]
    exact Fintype.card_congr
      ⟨fun z ↦ ⟨z.1, (Set.Finite.mem_toFinset _).mp z.2⟩,
       fun z ↦ ⟨z.1, (Set.Finite.mem_toFinset _).mpr z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (@Fintype.card_pos V _ ⟨0⟩)
  have hcolV_sq_sum : (2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 3 ≤
      ∑ v : V, (#(colV v) : ℝ) ^ 2 := by
    have hbij :
        ∑ v : V, (#(colV v) : ℝ) ^ 2 =
          ∑ g ∈ w +ᵥ Vf, (#((-x g +ᵥ col g) ∩ Vf) : ℝ) ^ 2 :=
      Finset.sum_bij (fun (v : V) _ ↦ w + (v : E))
        (fun v _ ↦ Finset.mem_vadd_finset.mpr
          ⟨(v : E), (Set.Finite.mem_toFinset _).mpr v.2, vadd_eq_add _ _⟩)
        (fun v₁ _ v₂ _ h ↦ Subtype.ext (add_left_cancel h))
        (fun g hg ↦ by
          rcases Finset.mem_vadd_finset.mp hg with ⟨u, hu, rfl⟩
          exact ⟨⟨u, (Set.Finite.mem_toFinset _).mp hu⟩, Finset.mem_univ _, vadd_eq_add _ _⟩)
        (fun v _ ↦ by
          dsimp only [colV]
          rw [card_preimage_inter_subFinset V (-x (w + (v : E)) +ᵥ col (w + (v : E)))])
    rw [hbij, ← hVf_card]
    exact hV_dens
  have hcolV_sum :
      (2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 2 ≤ ∑ v : V, (#(colV v) : ℝ) := by
    have hsq_le : ∑ v : V, (#(colV v) : ℝ) ^ 2 ≤
        (Fintype.card V : ℝ) * ∑ v : V, (#(colV v) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hv_le : (#(colV v) : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hv_le (Nat.cast_nonneg _)
    have hmul : (Fintype.card V : ℝ) * ((2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 2) ≤
        (Fintype.card V : ℝ) * ∑ v : V, (#(colV v) : ℝ) := by
      calc
        (Fintype.card V : ℝ) * ((2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 2)
          = (2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 3 := by ring
        _ ≤ ∑ v : V, (#(colV v) : ℝ) ^ 2 := hcolV_sq_sum
        _ ≤ (Fintype.card V : ℝ) * ∑ v : V, (#(colV v) : ℝ) := hsq_le
    exact le_of_mul_le_mul_left hmul hV_pos
  have hA'_free : IsSkewCornerFree (A' : Set (V × V)) :=
    isSkewCornerFree_subspace_slice A hA V w x
  rcases hStruc (F := F) (E := V) colV (show 0 ≤ 2 * d by linarith) hcolV_sum with hinner | hU
  · have hinner_ge : (1 / 2 : ℝ) ≤
        expectInner (normalizedDensity (skewConvSum (columnSlice A') Finset.univ))
          (normalizedDensity (columnSize A')) := by
      rw [hcolSliceA']
      have hsub := (abs_sub_le_iff.mp hinner).2
      have hD : (fun y : V ↦ (#(colV y) : ℝ)) = columnSize A' := by
        ext y
        simp [columnSize_apply, hcolSliceA']
      rw [← hD]
      linarith
    have hcount_lb := normalized_corners_count A' (by norm_num : (0 : ℝ) ≤ 1 / 2) hinner_ge
    have hcount_ub : (skewCornerCount A' : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      exact_mod_cast skewCornerCount_le_card_cube_of_isSkewCornerFree hA'_free
    have hA'_dens : (2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 2 ≤ (#A' : ℝ) := by
      rw [hA'_card]
      exact hcolV_sum
    have hpow_A' : (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 6 ≤ (#A' : ℝ) ^ 3 := by
      have h2_6d : (2 : ℝ) ^ (-(6 * d)) = ((2 : ℝ) ^ (-(2 * d))) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        ring_nf
      calc
        (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 6
          = ((2 : ℝ) ^ (-(2 * d)) * (Fintype.card V : ℝ) ^ 2) ^ 3 := by
              rw [mul_pow, ← h2_6d]; ring
        _ ≤ (#A' : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hA'_dens 3
    have hV4_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 4 ≤
        (Fintype.card V : ℝ) ^ 3 := by
      have h1 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 6) /
          (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ 3 :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_A' (by norm_num))
          (sq_nonneg _)).trans (hcount_lb.trans hcount_ub)
      have hEq : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 6) /
          (Fintype.card V : ℝ) ^ 2 =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 4 := by
        field_simp [hV_pos.ne']
      linarith
    have hV_le_2 : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ (6 * d + 1) := by
      have h2pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (6 * d) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hV4_le h2pos.le
      have hlhs : 2 * (2 : ℝ) ^ (6 * d) *
          ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 4) =
          (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 3 := by
        have h2zero : (2 : ℝ) ^ (6 * d) * (2 : ℝ) ^ (-(6 * d)) = 1 := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        calc
          2 * (2 : ℝ) ^ (6 * d) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(6 * d)) * (Fintype.card V : ℝ) ^ 4)
            = ((2 : ℝ) ^ (6 * d) * (2 : ℝ) ^ (-(6 * d))) * (Fintype.card V : ℝ) ^ 4 := by ring
          _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 3 := by rw [h2zero]; ring
      have hrhs : 2 * (2 : ℝ) ^ (6 * d) * (Fintype.card V : ℝ) ^ 3 =
          (2 : ℝ) ^ (6 * d + 1) * (Fintype.card V : ℝ) ^ 3 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      rw [hlhs, hrhs] at hmul
      exact le_of_mul_le_mul_right hmul (pow_pos hV_pos 3)
    have hV_card_eq : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
      Module.card_eq_pow_finrank
    have hV_log : (Module.finrank F V : ℝ) ≤ 6 * d + 1 := by
      have hF_real : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF2
      have hpow_le : (Fintype.card F : ℝ) ^ (Module.finrank F V) ≤ (2 : ℝ) ^ (6 * d + 1) := by
        have hcast : ((Fintype.card F ^ Module.finrank F V : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast hV_card_eq.symm
        push_cast at hcast
        rwa [hcast]
      have hlog_le : Real.log ((Fintype.card F : ℝ) ^ (Module.finrank F V)) ≤
          Real.log ((2 : ℝ) ^ (6 * d + 1)) :=
        Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card F : ℝ) :=
        Real.log_le_log (by norm_num) hF_real
      have hmul_le : (Module.finrank F V : ℝ) * Real.log 2 ≤
          (Module.finrank F V : ℝ) * Real.log (Fintype.card F : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right (hmul_le.trans hlog_le) hlog2_pos
    exact ff_dim_contradiction C_sp d hC_sp_pos hd_ge1 hn1
      (Submodule.finrank_quotient_add_finrank V) hV_codim hV_log hd_lt
  · obtain ⟨U, hU_codim, hU_linf⟩ := hU
    have hspV := isSimSpreadFF_of_isSimSpreadSubspace_vadd V w x col r (1 + 1 / 128) hV_sp
    set α : ℝ := ∑ v : V, ((#(colV v) : ℝ) / (Fintype.card V : ℝ)) ^ 2
    have hα_pos : 0 < α := by
      have hsum_pos : 0 < ∑ v : V, (#(colV v) : ℝ) ^ 2 :=
        lt_of_lt_of_le (by positivity) hcolV_sq_sum
      have hα_eq : α = (∑ v : V, (#(colV v) : ℝ) ^ 2) / (Fintype.card V : ℝ) ^ 2 := by
        dsimp only [α]
        simp_rw [div_pow, ← Finset.sum_div]
      rw [hα_eq]
      exact div_pos hsum_pos (pow_pos hV_pos 2)
    have hU_rk : Module.finrank F (V ⧸ U) ≤ r := by
      have hmono : ⌈C_sp * (2 * d) ^ 8⌉₊ ≤ ⌈C_sp * (2 * d + 1) ^ 8⌉₊ :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (by linarith) 8) hC_sp_pos.le)
      exact hU_codim.trans (hmono.trans (Nat.le_succ _))
    have hlinf_ub := expectLinfNorm_expectConv_le_of_isSimSpreadFF (F := F) (E := V)
      (S := (Finset.univ : Finset V)) hr1 (by norm_num : (1 : ℝ) < 1 + 1 / 128) hspV rfl hα_pos
      U hU_rk
    have hfn_eq :
        normalizedDensity (diagConvSum colV Finset.univ) =
          fun z : V ↦ α⁻¹ * ∑ i ∈ (Finset.univ : Finset V),
            diffConv (indicatorFun (colV i)) (indicatorFun (colV i)) z := by
      ext z
      rw [normalizedDensity_apply, diagConvSum_apply, expect_diagConvSum, div_eq_inv_mul]
    rw [← hfn_eq] at hlinf_ub
    have hsqrt_lt : Real.sqrt (1 + 1 / 128 : ℝ) < 1 + (1 / 2 : ℝ) / 32 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- **Finite-field skew-corner-free bound in base `q = |F|`** (`thm:corners_bounds_ff`,
`ostuni_2025.tex:129-131`): any skew-corner-free subset `A ⊆ E × E` over a finite field `F` has size
at most `|F| ^ (2 * dim_F E - (c₀ / log₂ |F|) * (dim_F E) ^ (1 / 9))` for a universal `c₀ > 0`.
Depends on `AddChar.finiteFieldAlmostPeriodicity_pillar`. -/
theorem skewCornerFree_card_le_q_pow_ff :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E] [DecidableEq E]
      (A : Finset (E × E)), IsSkewCornerFree (A : Set (E × E)) →
        (#A : ℝ) ≤ (Fintype.card F : ℝ) ^
          (2 * (Module.finrank F E : ℝ) -
            (c₀ / Real.logb 2 (Fintype.card F : ℝ)) *
              (Module.finrank F E : ℝ) ^ (1 / 9 : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hff⟩ := skewCornerFree_card_le_rpow_ff
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro F _ _ E _ _ _ _ A hA
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hbound := hff (F := F) A hA
  have hF_real : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF2
  have hF_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogF_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by linarith)
  have hE_card : (Fintype.card E : ℝ) = (Fintype.card F : ℝ) ^ (Module.finrank F E) := by
    exact_mod_cast Module.card_eq_pow_finrank (K := F) (V := E)
  have hrhs_eq :
      (2 : ℝ) ^ (-c₀ * (Module.finrank F E : ℝ) ^ (1 / 9 : ℝ)) * (Fintype.card E : ℝ) ^ 2 =
        (Fintype.card F : ℝ) ^
          (2 * (Module.finrank F E : ℝ) -
            (c₀ / Real.logb 2 (Fintype.card F : ℝ)) *
              (Module.finrank F E : ℝ) ^ (1 / 9 : ℝ)) := by
    rw [hE_card, ← pow_mul, ← Real.rpow_natCast (Fintype.card F : ℝ),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hF_pos,
      Real.rpow_def_of_pos hF_pos, ← Real.exp_add, Real.logb]
    congr 1
    push_cast
    field_simp [hlog2_pos.ne', hlogF_pos.ne']
    ring
  rwa [hrhs_eq] at hbound

end MainFF

/-! ### Section 3 Counterexamples and Boundary Witnesses (Standard Lean Axioms) -/

section Counterexamples

/-- **Counterexample to `lem:decoupling_ff` for odd `p = 1`** (`ostuni_2025.tex:494-500`):
on `G = ZMod 4` with `S = {0, 1}`, explicit real-valued `f 0 = 1_{{0, 1}}` and
`f 1 = 1_{{0}} - 1_{{1}}` satisfy `‖∑ g ∈ S, f_g ∘ f_g‖₁ = 1/4 < 3/8 = ‖∑ g ∈ S, f_g ∘ f_g^g‖₁`,
showing that `Even p` is necessary for general real-valued functions in `lem:decoupling_ff`. -/
theorem decoupling_ff_odd_counterexample :
    ∃ (S : Finset (ZMod 4)) (f : ZMod 4 → ZMod 4 → ℝ),
      expectLpNorm 1 (fun x ↦ ∑ g ∈ S, diffConv (f g) (f g) x) <
        expectLpNorm 1 (fun x ↦ ∑ g ∈ S, diffConv (f g) (translateFun (f g) g) x) := by
  let c : ZMod 4 → ZMod 4 → ℤ := fun g x ↦
    if g = 0 then (if x = 0 ∨ x = 1 then 1 else 0)
    else if g = 1 then (if x = 0 then 1 else if x = 1 then -1 else 0)
    else 0
  let f : ZMod 4 → ZMod 4 → ℝ := fun g x ↦ (c g x : ℝ)
  refine ⟨({0, 1} : Finset (ZMod 4)), f, ?_⟩
  have hcalc : ∀ s : ZMod 4 → ZMod 4,
      expectLpNorm 1 (fun x ↦ ∑ g ∈ ({0, 1} : Finset (ZMod 4)),
        diffConv (f g) (translateFun (f g) (s g)) x) =
      ((∑ x : ZMod 4, |∑ y : ZMod 4, c 0 y * c 0 (x + y - s 0) +
          ∑ y : ZMod 4, c 1 y * c 1 (x + y - s 1)| : ℤ) : ℝ) / 16 := by
    intro s
    have hpt : ∀ x : ZMod 4,
        |∑ g ∈ ({0, 1} : Finset (ZMod 4)), diffConv (f g) (translateFun (f g) (s g)) x| =
          ((|∑ y : ZMod 4, c 0 y * c 0 (x + y - s 0) +
            ∑ y : ZMod 4, c 1 y * c 1 (x + y - s 1)| : ℤ) : ℝ) / 4 := by
      intro x
      have hsum2 : (∑ g ∈ ({0, 1} : Finset (ZMod 4)),
          diffConv (f g) (translateFun (f g) (s g)) x) =
          ((∑ y : ZMod 4, c 0 y * c 0 (x + y - s 0) +
            ∑ y : ZMod 4, c 1 y * c 1 (x + y - s 1) : ℤ) : ℝ) / 4 := by
        rw [Finset.sum_pair (by decide : (0 : ZMod 4) ≠ 1)]
        simp only [diffConv_apply, translateFun_apply, Fintype.expect_eq_sum_div_card,
          ZMod.card, f]
        push_cast
        ring
      rw [hsum2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Int.cast_abs]
    rw [expectLpNorm_one, Fintype.expect_eq_sum_div_card, ZMod.card]
    simp_rw [hpt, ← Finset.sum_div]
    push_cast
    ring
  have hL_int : (∑ x : ZMod 4, |∑ y : ZMod 4, c 0 y * c 0 (x + y - 0) +
      ∑ y : ZMod 4, c 1 y * c 1 (x + y - 0)| : ℤ) = 4 := by decide
  have hR_int : (∑ x : ZMod 4, |∑ y : ZMod 4, c 0 y * c 0 (x + y - 0) +
      ∑ y : ZMod 4, c 1 y * c 1 (x + y - 1)| : ℤ) = 6 := by decide
  have hL : expectLpNorm 1 (fun x ↦ ∑ g ∈ ({0, 1} : Finset (ZMod 4)), diffConv (f g) (f g) x) =
      1 / 4 := by
    have htr : (fun x ↦ ∑ g ∈ ({0, 1} : Finset (ZMod 4)), diffConv (f g) (f g) x) =
        fun x ↦ ∑ g ∈ ({0, 1} : Finset (ZMod 4)),
          diffConv (f g) (translateFun (f g) ((fun _ ↦ 0) g)) x := by
      ext x
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      ext y
      simp [translateFun_apply]
    rw [htr, hcalc (fun _ ↦ 0), hL_int]
    norm_num
  have hR : expectLpNorm 1
      (fun x ↦ ∑ g ∈ ({0, 1} : Finset (ZMod 4)), diffConv (f g) (translateFun (f g) g) x) =
      3 / 8 := by
    rw [hcalc (fun g ↦ g), hR_int]
    norm_num
  linarith

/-- **Counterexample to `lem:sifting` without `0 < L`** (`ostuni_2025.tex:535-544`):
on `G = ZMod 3` with `A = {0}`, `B₁ = {0}`, `B₂ = {1}`, and `p = 1`, all three sets are nonempty
yet `L = ‖μ_A ∘ μ_A‖_{1(μ_{B₁} ∘ μ_{B₂})} = 0` (since `μ_A ∘ μ_A` is supported on `{0}` while
`μ_{B₁} ∘ μ_{B₂}` is supported on `{1}`), so for `ε = δ = 1 / 2`, no `M₁ ⊆ B₁, M₂ ⊆ B₂` satisfies
`1 - δ ≤ ⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩`. -/
theorem sifting_zero_norm_counterexample :
    let A : Finset (ZMod 3) := {0}
    let B₁ : Finset (ZMod 3) := {0}
    let B₂ : Finset (ZMod 3) := {1}
    let ν := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
    let f := diffConv (normalizedIndicator A) (normalizedIndicator A)
    let L := expectLpNormWeighted ν 1 f
    let S := Finset.univ.filter fun x : ZMod 3 ↦ (1 - (1 / 2 : ℝ)) * L < f x
    A.Nonempty ∧ B₁.Nonempty ∧ B₂.Nonempty ∧ L = 0 ∧
      ∀ M₁ ⊆ B₁, ∀ M₂ ⊆ B₂,
        ¬ ((1 - (1 / 2 : ℝ)) ≤
          expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
            (indicatorFun S)) := by
  intro A B₁ B₂ ν f L S
  have hnorm_single : ∀ a y : ZMod 3,
      normalizedIndicator ({a} : Finset (ZMod 3)) y = if y = a then 3 else 0 := fun a y ↦ by
    by_cases hy : y = a
    · subst hy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        normalizedIndicator_eq_of_mem (Finset.mem_singleton_self y), ZMod.card,
        Finset.card_singleton]
      norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
        normalizedIndicator_eq_zero_of_notMem (Finset.notMem_singleton.mpr hy)]
  have hdiff_single : ∀ a b x : ZMod 3,
      diffConv (normalizedIndicator ({a} : Finset (ZMod 3)))
        (normalizedIndicator ({b} : Finset (ZMod 3))) x =
        if x + a = b then 3 else 0 := fun a b x ↦ by
    rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card]
    rw [Finset.sum_eq_single a
      (fun y _ hy ↦ by
        rw [normalizedIndicator_eq_zero_of_notMem (Finset.notMem_singleton.mpr hy), zero_mul])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [hnorm_single a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hnorm_single b (x + a)]
    split_ifs <;> norm_num
  have hν_val : ∀ x : ZMod 3, ν x = if x = 1 then 3 else 0 := fun x ↦ by
    simpa [ν, B₁, B₂] using hdiff_single 0 1 x
  have hf_val : ∀ x : ZMod 3, f x = if x = 0 then 3 else 0 := fun x ↦ by
    simpa [f, A] using hdiff_single 0 0 x
  have hL0 : L = 0 := by
    have hzero : ∀ x : ZMod 3, ν x * |f x| = 0 := fun x ↦ by
      rw [hν_val x, hf_val x]
      split_ifs with hx1 hx0
      · exact absurd (hx1.symm.trans hx0) (by decide)
      · simp
      · simp
      · simp
    simp only [L, expectLpNormWeighted_def, Fintype.expect_eq_sum_div_card, pow_one, hzero,
      Finset.sum_const_zero, zero_div]
    norm_num
  refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, hL0, ?_⟩
  intro M₁ hM₁ M₂ hM₂ hle
  have hM₁_cases : M₁ = ∅ ∨ M₁ = {0} := Finset.subset_singleton_iff.mp hM₁
  have hM₂_cases : M₂ = ∅ ∨ M₂ = {1} := Finset.subset_singleton_iff.mp hM₂
  have hS_eq : S = ({0} : Finset (ZMod 3)) := by
    ext x
    simp only [S, hL0, mul_zero, Finset.mem_filter, Finset.mem_univ, true_and, hf_val,
      Finset.mem_singleton]
    split_ifs with hx <;> simp [hx]
  have hinner0 :
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)) (indicatorFun S) =
        0 := by
    rcases hM₁_cases with rfl | rfl
    · simp [expectInner_def, diffConv_apply, normalizedIndicator_apply, indicatorFun_apply]
    rcases hM₂_cases with rfl | rfl
    · simp [expectInner_def, diffConv_apply, normalizedIndicator_apply, indicatorFun_apply]
    · rw [hS_eq, expectInner_def, Fintype.expect_eq_sum_div_card]
      have hprod0 : ∀ x : ZMod 3, ν x * indicatorFun ({0} : Finset (ZMod 3)) x = 0 := fun x ↦ by
        by_cases hx0 : x = 0
        · subst hx0
          rw [hν_val 0, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_mul]
        · rw [indicatorFun_eq_zero_of_notMem (Finset.notMem_singleton.mpr hx0), mul_zero]
      change (∑ x : ZMod 3, ν x * indicatorFun ({0} : Finset (ZMod 3)) x) /
        Fintype.card (ZMod 3) = 0
      rw [Finset.sum_congr rfl fun x _ ↦ hprod0 x, Finset.sum_const_zero, zero_div]
  rw [hinner0] at hle
  norm_num at hle

private lemma base_sum_lt (B : ℕ) (hB : 0 < B) :
    ∀ {k : ℕ} (u : Fin k → ℕ), (∀ i, u i < B) → ∑ i : Fin k, u i * B ^ i.val < B ^ k
  | 0, _, _ => by simp
  | k + 1, u, hu => by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
      have htail : ∑ i : Fin k, u i.succ * B ^ i.val < B ^ k :=
        base_sum_lt B hB (fun i ↦ u i.succ) (fun i ↦ hu i.succ)
      have hfactor : ∑ i : Fin k, u i.succ * B ^ (i.succ : ℕ) =
          B * ∑ i : Fin k, u i.succ * B ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ']
        ring
      rw [hfactor]
      have hlt0 : u 0 < B := hu 0
      have hle1 : (∑ i : Fin k, u i.succ * B ^ i.val) + 1 ≤ B ^ k := htail
      calc
        u 0 + B * ∑ i : Fin k, u i.succ * B ^ i.val
          < B + B * ∑ i : Fin k, u i.succ * B ^ i.val := by omega
        _ = B * ((∑ i : Fin k, u i.succ * B ^ i.val) + 1) := by ring
        _ ≤ B * B ^ k := Nat.mul_le_mul_left B hle1
        _ = B ^ (k + 1) := (pow_succ' B k).symm

private lemma base_sum_inj (B : ℕ) (hB : 0 < B) :
    ∀ {k : ℕ} (u v : Fin k → ℕ), (∀ i, u i < B) → (∀ i, v i < B) →
      ∑ i : Fin k, u i * B ^ i.val = ∑ i : Fin k, v i * B ^ i.val → u = v
  | 0, u, v, _, _, _ => Subsingleton.elim u v
  | k + 1, u, v, hu, hv, heq => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, mul_one] at heq
      have hfac : ∀ w : Fin (k + 1) → ℕ,
          ∑ i : Fin k, w i.succ * B ^ (i.succ : ℕ) =
            B * ∑ i : Fin k, w i.succ * B ^ i.val := fun w ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ']
        ring
      rw [hfac u, hfac v] at heq
      have h0 : u 0 = v 0 := by
        have hmod := congr_arg (· % B) heq
        simp only [Nat.add_mul_mod_self_left] at hmod
        rwa [Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at hmod
      have htail : ∑ i : Fin k, u i.succ * B ^ i.val = ∑ i : Fin k, v i.succ * B ^ i.val := by
        have h1 : B * ∑ i : Fin k, u i.succ * B ^ i.val =
            B * ∑ i : Fin k, v i.succ * B ^ i.val := by omega
        exact Nat.mul_left_cancel hB h1
      have hsucc := base_sum_inj B hB (fun i ↦ u i.succ) (fun i ↦ v i.succ)
        (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) htail
      ext i
      refine Fin.cases h0 (fun j ↦ ?_) i
      exact congrFun hsucc j

private lemma exists_skewCornerFree_zmod_of_grid (k m p : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hN_lt_p : (2 * m) ^ k < p) :
    ∃ A : Finset (ZMod p × ZMod p),
      IsSkewCornerFree (A : Set (ZMod p × ZMod p)) ∧
      m ^ (2 * k) ≤ #A * (k * m ^ 2 + 1) ^ 2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ : (Fin k → Fin m) → ℕ := fun x ↦ ∑ i : Fin k, (x i : ℕ) * (2 * m) ^ i.val
  let φMod : (Fin k → Fin m) → ZMod p := fun x ↦ (φ x : ZMod p)
  have hφ_lt : ∀ x : Fin k → Fin m, φ x < (2 * m) ^ k := fun x ↦
    base_sum_lt (2 * m) (by omega) (fun i ↦ (x i : ℕ))
      (fun i ↦ lt_of_lt_of_le (x i).isLt (by omega))
  have hφMod_inj : Function.Injective φMod := by
    intro x y hxy
    have hval := congr_arg ZMod.val hxy
    simp only [φMod, ZMod.val_natCast, Nat.mod_eq_of_lt ((hφ_lt x).trans hN_lt_p),
      Nat.mod_eq_of_lt ((hφ_lt y).trans hN_lt_p)] at hval
    have hfun : (fun i : Fin k ↦ (x i : ℕ)) = fun i : Fin k ↦ (y i : ℕ) :=
      base_sum_inj (2 * m) (by omega) _ _
        (fun i ↦ lt_of_lt_of_le (x i).isLt (by omega))
        (fun i ↦ lt_of_lt_of_le (y i).isLt (by omega)) hval
    ext i
    exact congrFun hfun i
  let normSq : (Fin k → Fin m) → ℕ := fun x ↦ ∑ i : Fin k, (x i : ℕ) ^ 2
  let dotProd : (Fin k → Fin m) → (Fin k → Fin m) → ℕ :=
    fun x y ↦ ∑ i : Fin k, (x i : ℕ) * (y i : ℕ)
  have hnorm_le : ∀ x : Fin k → Fin m, normSq x ≤ k * m ^ 2 := fun x ↦ by
    calc
      normSq x = ∑ i : Fin k, (x i : ℕ) ^ 2 := rfl
      _ ≤ ∑ _i : Fin k, m ^ 2 := Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (x i).isLt.le 2
      _ = k * m ^ 2 := by simp
  have hdot_le : ∀ x y : Fin k → Fin m, dotProd x y ≤ k * m ^ 2 := fun x y ↦ by
    calc
      dotProd x y = ∑ i : Fin k, (x i : ℕ) * (y i : ℕ) := rfl
      _ ≤ ∑ _i : Fin k, m ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hx := (x i).isLt.le; have hy := (y i).isLt.le
          calc (x i : ℕ) * (y i : ℕ) ≤ m * m := Nat.mul_le_mul hx hy
            _ = m ^ 2 := (sq m).symm
      _ = k * m ^ 2 := by simp
  let Dom : Finset ((Fin k → Fin m) × (Fin k → Fin m)) := Finset.univ
  let Pairs : Finset (ℕ × ℕ) := Finset.range (k * m ^ 2 + 1) ×ˢ Finset.range (k * m ^ 2 + 1)
  have hDom_card : #Dom = m ^ (2 * k) := by
    simp [Dom, Fintype.card_prod, ← pow_add, two_mul]
  have hPairs_card : #Pairs = (k * m ^ 2 + 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_range, ← sq]
  have hPairs_pos : 0 < #Pairs := by
    rw [hPairs_card]
    positivity
  have hsum_fib :
      ∑ rt ∈ Pairs, #(Dom.filter fun q ↦ (normSq q.1, dotProd q.1 q.2) = rt) = m ^ (2 * k) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := fun q : (Fin k → Fin m) × (Fin k → Fin m) ↦ (normSq q.1, dotProd q.1 q.2))
      (s := Dom) (t := Pairs) fun q _ ↦
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hnorm_le q.1)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hdot_le q.1 q.2))⟩
    rw [← hDom_card]
    exact hcard.symm
  have hex_fib :
      ∃ rt ∈ Pairs, m ^ (2 * k) ≤
        #(Dom.filter fun q ↦ (normSq q.1, dotProd q.1 q.2) = rt) * #Pairs := by
    by_contra hlt
    push Not at hlt
    have hPairs_ne : Pairs.Nonempty := Finset.card_pos.mp hPairs_pos
    have hsum_lt :
        ∑ rt ∈ Pairs, #(Dom.filter fun q ↦ (normSq q.1, dotProd q.1 q.2) = rt) * #Pairs <
          ∑ _rt ∈ Pairs, m ^ (2 * k) :=
      Finset.sum_lt_sum_of_nonempty hPairs_ne fun rt hrt ↦ hlt rt hrt
    rw [← Finset.sum_mul, hsum_fib, Finset.sum_const, smul_eq_mul] at hsum_lt
    exact (Nat.mul_comm _ _ ▸ hsum_lt).false
  obtain ⟨⟨R, T⟩, _, hRT_card⟩ := hex_fib
  let D := Dom.filter fun q ↦ (normSq q.1, dotProd q.1 q.2) = (R, T)
  let A : Finset (ZMod p × ZMod p) := D.image fun q ↦ (φMod q.1, φMod q.2)
  have hA_card : #A = #D := by
    refine Finset.card_image_of_injective D fun q₁ q₂ hq ↦ ?_
    rcases Prod.mk.inj hq with ⟨h1, h2⟩
    exact Prod.ext (hφMod_inj h1) (hφMod_inj h2)
  have hA_free : IsSkewCornerFree (A : Set (ZMod p × ZMod p)) := by
    rw [isSkewCornerFree_def]
    intro a b b' h hc
    rw [isSkewCorner_def] at hc
    simp only [Finset.mem_coe, A, Finset.mem_image, Prod.exists] at hc
    obtain ⟨⟨x₁, y₁, hD1, hab1⟩, ⟨x₂, y₂, hD2, hab2⟩, ⟨x₃, y₃, hD3, hab3⟩⟩ := hc
    obtain ⟨ha1, hb1⟩ := Prod.mk.inj hab1
    obtain ⟨ha2, hb2⟩ := Prod.mk.inj hab2
    obtain ⟨ha3, _⟩ := Prod.mk.inj hab3
    have hx₂ : x₂ = x₁ := hφMod_inj (ha2.trans ha1.symm)
    have hmod_eq : ((φ x₁ + φ y₂ : ℕ) : ZMod p) = ((φ x₃ + φ y₁ : ℕ) : ZMod p) := by
      push_cast
      change φMod x₁ + φMod y₂ = φMod x₃ + φMod y₁
      rw [ha1, hb2, ha3, hb1]
      ring
    have hsum12_lt : φ x₁ + φ y₂ < (2 * m) ^ k := by
      have heq : φ x₁ + φ y₂ = ∑ i : Fin k, ((x₁ i : ℕ) + (y₂ i : ℕ)) * (2 * m) ^ i.val := by
        dsimp only [φ]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_mul _ _ _).symm
      rw [heq]
      exact base_sum_lt (2 * m) (by omega) (fun i ↦ (x₁ i : ℕ) + (y₂ i : ℕ))
        (fun i ↦ by have := (x₁ i).isLt; have := (y₂ i).isLt; omega)
    have hsum31_lt : φ x₃ + φ y₁ < (2 * m) ^ k := by
      have heq : φ x₃ + φ y₁ = ∑ i : Fin k, ((x₃ i : ℕ) + (y₁ i : ℕ)) * (2 * m) ^ i.val := by
        dsimp only [φ]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (Nat.add_mul _ _ _).symm
      rw [heq]
      exact base_sum_lt (2 * m) (by omega) (fun i ↦ (x₃ i : ℕ) + (y₁ i : ℕ))
        (fun i ↦ by have := (x₃ i).isLt; have := (y₁ i).isLt; omega)
    have hnat_eq : φ x₁ + φ y₂ = φ x₃ + φ y₁ := by
      have hval := congr_arg ZMod.val hmod_eq
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hsum12_lt.trans hN_lt_p),
        Nat.mod_eq_of_lt (hsum31_lt.trans hN_lt_p)] at hval
    have hdig_sum : ∑ i : Fin k, ((x₁ i : ℕ) + (y₂ i : ℕ)) * (2 * m) ^ i.val =
        ∑ i : Fin k, ((x₃ i : ℕ) + (y₁ i : ℕ)) * (2 * m) ^ i.val := by
      dsimp only [φ] at hnat_eq
      simpa only [← Finset.sum_add_distrib, ← Nat.add_mul] using hnat_eq
    have hdig := base_sum_inj (2 * m) (by omega) (fun i ↦ (x₁ i : ℕ) + (y₂ i : ℕ))
      (fun i ↦ (x₃ i : ℕ) + (y₁ i : ℕ))
      (fun i ↦ by have := (x₁ i).isLt; have := (y₂ i).isLt; omega)
      (fun i ↦ by have := (x₃ i).isLt; have := (y₁ i).isLt; omega) hdig_sum
    let d : Fin k → ℤ := fun i ↦ (y₂ i : ℤ) - (y₁ i : ℤ)
    have hy₂Z : ∀ i : Fin k, (y₂ i : ℤ) = (y₁ i : ℤ) + d i := fun i ↦ by dsimp [d]; ring
    have hx₃Z : ∀ i : Fin k, (x₃ i : ℤ) = (x₁ i : ℤ) + d i := fun i ↦ by
      have hi : (x₁ i : ℕ) + (y₂ i : ℕ) = (x₃ i : ℕ) + (y₁ i : ℕ) := congrFun hdig i
      have hiZ : (x₁ i : ℤ) + (y₂ i : ℤ) = (x₃ i : ℤ) + (y₁ i : ℤ) := by exact_mod_cast hi
      dsimp [d]
      linarith
    have hfib1 := (Finset.mem_filter.mp hD1).2
    have hfib2 := (Finset.mem_filter.mp hD2).2
    rw [hx₂] at hfib2
    have hfib3 := (Finset.mem_filter.mp hD3).2
    have hdot1 : ∑ i : Fin k, (x₁ i : ℤ) * (y₁ i : ℤ) = (T : ℤ) := by
      exact_mod_cast (Prod.mk.inj hfib1).2
    have hdot2 : ∑ i : Fin k, (x₁ i : ℤ) * ((y₁ i : ℤ) + d i) = (T : ℤ) := by
      have h2 : ∑ i : Fin k, (x₁ i : ℤ) * (y₂ i : ℤ) = (T : ℤ) := by
        exact_mod_cast (Prod.mk.inj hfib2).2
      simpa only [hy₂Z] using h2
    have hperp : ∑ i : Fin k, (x₁ i : ℤ) * d i = 0 := by
      have hsum : ∑ i : Fin k, (x₁ i : ℤ) * ((y₁ i : ℤ) + d i) =
          (∑ i : Fin k, (x₁ i : ℤ) * (y₁ i : ℤ)) + ∑ i : Fin k, (x₁ i : ℤ) * d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ mul_add _ _ _
      linarith
    have hnorm1 : ∑ i : Fin k, (x₁ i : ℤ) ^ 2 = (R : ℤ) := by
      exact_mod_cast (Prod.mk.inj hfib1).1
    have hnorm3 : ∑ i : Fin k, ((x₁ i : ℤ) + d i) ^ 2 = (R : ℤ) := by
      have h3 : ∑ i : Fin k, (x₃ i : ℤ) ^ 2 = (R : ℤ) := by
        exact_mod_cast (Prod.mk.inj hfib3).1
      simpa only [hx₃Z] using h3
    have hd_sq_sum : ∑ i : Fin k, d i ^ 2 = 0 := by
      have hexp : ∑ i : Fin k, ((x₁ i : ℤ) + d i) ^ 2 =
          (∑ i : Fin k, (x₁ i : ℤ) ^ 2) + 2 * (∑ i : Fin k, (x₁ i : ℤ) * d i) +
            ∑ i : Fin k, d i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hd_zero : ∀ i : Fin k, d i = 0 := fun i ↦ by
      have hsq : d i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (d j)).mp
        hd_sq_sum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hy_eq : y₂ = y₁ := by
      ext i
      have hiZ : (y₂ i : ℤ) = (y₁ i : ℤ) := by
        have := hy₂Z i
        rw [hd_zero i, add_zero] at this
        exact this
      exact_mod_cast hiZ
    subst hy_eq
    have hbh : b + h = b := hb2.symm.trans hb1
    exact add_eq_left.mp hbh
  refine ⟨A, hA_free, ?_⟩
  rwa [hA_card, ← hPairs_card]

/-- **Counterexample to uniform constant in `q^{2n - Ω(n^{1/9})}` (`thm:corners_bounds_ff`)**:
there is no universal `c > 0` independent of `p` such that every skew-corner-free subset
`A ⊆ ZMod p × ZMod p` (`n = 1`) satisfies `|A| ≤ p ^ (2 - c * 1 ^ (1 / 9))`. Proved by
embedding a `{0, …, m-1}^k` sphere-and-inner-product Behrend/Beker fiber in base `2m` into a
Bertrand prime `p ∈ ((2m)^k, 2(2m)^k]`. -/
theorem corners_bounds_ff_universal_const_counterexample :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p × ZMod p)),
      IsSkewCornerFree (A : Set (ZMod p × ZMod p)) →
        (#A : ℝ) ≤ (p : ℝ) ^ (2 - c * (1 : ℝ) ^ (1 / 9 : ℝ)) := by
  rintro ⟨c, hc_pos, hbound⟩
  let k : ℕ := ⌈5 / c⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hck : 5 ≤ c * (k : ℝ) := by
    have h1 : 5 / c ≤ (k : ℝ) := by
      have : 5 / c ≤ (⌈5 / c⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [k]; push_cast; linarith
    have hmul := (div_le_iff₀ hc_pos).mp h1
    linarith
  let m : ℕ := 16 * 4 ^ k * k ^ 2 + 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let N : ℕ := (2 * m) ^ k
  have hN_ne : N ≠ 0 := pow_ne_zero k (by omega)
  obtain ⟨p, hp_prime, hN_lt_p, hp_le_twoN⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  obtain ⟨A, hA_free, hA_lb⟩ :=
    exists_skewCornerFree_zmod_of_grid k m p hk1 hm1 hp_prime hN_lt_p
  have hPairs_le : (k * m ^ 2 + 1) ^ 2 ≤ 4 * k ^ 2 * m ^ 4 := by
    have hkm1 : 1 ≤ k * m ^ 2 := Nat.mul_pos hk1 (pow_pos hm_pos 2)
    have h1 : k * m ^ 2 + 1 ≤ 2 * (k * m ^ 2) := by omega
    calc
      (k * m ^ 2 + 1) ^ 2 ≤ (2 * (k * m ^ 2)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * k ^ 2 * m ^ 4 := by ring
  have hp2_le : p ^ 2 ≤ 4 * 4 ^ k * m ^ (2 * k) := by
    have h4pow : (2 ^ k) ^ 2 = 4 ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    calc
      p ^ 2 ≤ (2 * (2 * m) ^ k) ^ 2 := Nat.pow_le_pow_left hp_le_twoN 2
      _ = 4 * ((2 ^ k) ^ 2) * (m ^ k) ^ 2 := by rw [mul_pow, mul_pow]; ring
      _ = 4 * 4 ^ k * m ^ (2 * k) := by rw [h4pow, ← pow_mul, mul_comm k 2]
  have hp2_le_A : (p : ℝ) ^ 2 ≤ (16 * 4 ^ k * k ^ 2 * m ^ 4 : ℝ) * (#A : ℝ) := by
    have hnat : p ^ 2 ≤ 16 * 4 ^ k * k ^ 2 * m ^ 4 * #A := by
      calc
        p ^ 2 ≤ 4 * 4 ^ k * m ^ (2 * k) := hp2_le
        _ ≤ 4 * 4 ^ k * (#A * (k * m ^ 2 + 1) ^ 2) := Nat.mul_le_mul_left _ hA_lb
        _ ≤ 4 * 4 ^ k * (#A * (4 * k ^ 2 * m ^ 4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPairs_le)
        _ = 16 * 4 ^ k * k ^ 2 * m ^ 4 * #A := by ring
    exact_mod_cast hnat
  have hA_pos : (0 : ℝ) < #A := by
    have hpos_nat : 0 < #A := by
      have : 0 < #A * (k * m ^ 2 + 1) ^ 2 := lt_of_lt_of_le (pow_pos hm_pos (2 * k)) hA_lb
      exact Nat.pos_of_mul_pos_right this
    exact Nat.cast_pos.mpr hpos_nat
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hcoeff_lt : (16 * 4 ^ k * k ^ 2 * m ^ 4 : ℝ) < (p : ℝ) ^ c := by
    have hm5 : (16 * 4 ^ k * k ^ 2 * m ^ 4 : ℝ) < (m : ℝ) ^ 5 := by
      have h16 : (16 * 4 ^ k * k ^ 2 : ℝ) < (m : ℝ) := by
        have hcast : (m : ℝ) = (16 * 4 ^ k * k ^ 2 : ℝ) + 1 := by
          dsimp only [m]; push_cast; rfl
        linarith
      calc
        (16 * 4 ^ k * k ^ 2 * m ^ 4 : ℝ)
          = (16 * 4 ^ k * k ^ 2 : ℝ) * (m : ℝ) ^ 4 := rfl
        _ < (m : ℝ) * (m : ℝ) ^ 4 :=
          mul_lt_mul_of_pos_right h16 (pow_pos (by linarith : (0 : ℝ) < m) 4)
        _ = (m : ℝ) ^ 5 := by ring
    have hm_rpow : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (c * (k : ℝ)) := by
      rw [← Real.rpow_natCast (m : ℝ) 5]
      exact Real.rpow_le_rpow_of_exponent_le hm_real hck
    have h2m_rpow : (m : ℝ) ^ (c * (k : ℝ)) ≤ (2 * (m : ℝ)) ^ (c * (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hp_rpow : (2 * (m : ℝ)) ^ (c * (k : ℝ)) < (p : ℝ) ^ c := by
      have hNp : ((N : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hN_lt_p
      have hN_cast : (N : ℝ) = (2 * (m : ℝ)) ^ k := by dsimp only [N]; push_cast; rfl
      rw [mul_comm c (k : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast, ← hN_cast]
      exact Real.rpow_lt_rpow (by positivity) hNp hc_pos
    exact lt_of_lt_of_le hm5 (le_trans hm_rpow (le_trans h2m_rpow hp_rpow.le))
  have hcontra : (p : ℝ) ^ (2 - c * (1 : ℝ) ^ (1 / 9 : ℝ)) < (#A : ℝ) := by
    have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    have hlt_mul : (p : ℝ) ^ 2 < (p : ℝ) ^ c * (#A : ℝ) :=
      hp2_le_A.trans_lt (mul_lt_mul_of_pos_right hcoeff_lt hA_pos)
    have hmul_neg := mul_lt_mul_of_pos_left hlt_mul (Real.rpow_pos_of_pos hp_real (-c))
    have hlhs : (p : ℝ) ^ (-c) * (p : ℝ) ^ 2 = (p : ℝ) ^ (2 - c * (1 : ℝ) ^ (1 / 9 : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_add hp_real, Real.one_rpow, mul_one]
      congr 1
      norm_num
      ring
    have hrhs : (p : ℝ) ^ (-c) * ((p : ℝ) ^ c * (#A : ℝ)) = (#A : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hp_real, neg_add_cancel, Real.rpow_zero, one_mul]
    linarith
  linarith [hbound p A hA_free]

end Counterexamples

end Papers.arxiv_2404_07380
