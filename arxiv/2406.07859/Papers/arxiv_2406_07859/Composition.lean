module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Algebra.BigOperators.Field

/-!
# Composition Laws for Monotone Boolean Complexity Measures

This module formalizes the composition lemmas and hitting-set vs. monotone-block-sensitivity bound
from Appendices A and B of Byramji, Jha, Kayal, and Mittal (`arXiv:2406.07859`).

## Main results

* `fractionalBlockSensitivityAt_blockCompose_ge`: Tal's composition lower bound
  `fbs(f ∘ g, z^{nm}) ≥ fbs(f, z^n) fbs(g, z^m)` (Lemma `tal's`, Appendix A).
* `fractionalMonotoneBlockSensitivityFor_false_blockCompose_ge`:
  `fmbs^0(f ∘ g) ≥ fmbs^0(f) fmbs^0(g)` (Lemma `fmbs composes`, Appendix A).
* `monotoneBlockSensitivityFor_blockCompose_ge`,
  `fractionalMonotoneBlockSensitivityFor_blockCompose_ge`:
  for non-monotone `f`, `mbs^z(f ∘ g) ≥ mbs(g)` and `fmbs^z(f ∘ g) ≥ fmbs(g)`
  (Lemma `mbs and fmbs of composition`, Appendix A / B).
* `monotoneBlockSensitivityFor_blockCompose_ge_max`:
  `mbs^z(f ∘ g) ≥ max(mbs^z(f) mbs^0(g), bs^z(f) min(mbs^0(g), mbs^1(g)))`
  (Lemma `monotonicity under composition`, Appendix A / B).
* `monotoneBlockSensitivityFor_iterComp_mono`,
  `two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp`,
  `tendsto_monotoneBlockSensitivityFor_iterComp`:
  monotonicity and divergence of `mbs^z(f^l)` (Corollary `lemma: fmbs monotone increasing`).
* `monotoneCertificateFor_le_mul_monotoneSensitivityFor_comp_not`:
  `MCC^z(f) ≤ mbs^z(f) ms^{1-z}(f̃)` (Theorem `HSC vs mbs and s`, Appendix B).
* `monotoneBlockSensitivity_blockCompose_le`:
  `mbs(f ∘ g) ≤ fbs(f) mbs(g)` (Theorem `theo: mbs of composition`, Appendix B).
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Filter Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Block slicing and fractional weight composition helper -/

/-- The `i`-th inner slice `{j | (i, j) ∈ W}` of a block `W ⊆ Fin (n * m)`. -/
def blockSlice {n m : ℕ} (W : Block (n * m)) (i : Fin n) : Block m :=
  Finset.univ.filter fun j : Fin m ↦ finProdFinEquiv (i, j) ∈ W

/-- The outer support `{i | (blockSlice W i).Nonempty}` of a block `W ⊆ Fin (n * m)`. -/
def blockOuter {n m : ℕ} (W : Block (n * m)) : Block n :=
  Finset.univ.filter fun i : Fin n ↦ (blockSlice W i).Nonempty

@[simp]
theorem mem_blockSlice {n m : ℕ} {W : Block (n * m)} {i : Fin n} {j : Fin m} :
    j ∈ blockSlice W i ↔ finProdFinEquiv (i, j) ∈ W := by
  simp [blockSlice]

@[simp]
theorem mem_blockOuter {n m : ℕ} {W : Block (n * m)} {i : Fin n} :
    i ∈ blockOuter W ↔ (blockSlice W i).Nonempty := by
  simp [blockOuter]

/-- Equivalence `Block (n * m) ≃ (Fin n → Block m)` given by taking slices. -/
def blockSliceEquiv (n m : ℕ) : Block (n * m) ≃ (Fin n → Block m) where
  toFun := blockSlice
  invFun D := Finset.univ.filter fun p : Fin (n * m) ↦
    (finProdFinEquiv.symm p).2 ∈ D (finProdFinEquiv.symm p).1
  left_inv W := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSlice,
      Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv D := by
    funext i
    ext j
    simp only [mem_blockSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply]

/-- `blockSliceEquiv` acts by `blockSlice`. -/
theorem blockSliceEquiv_apply (n m : ℕ) (W : Block (n * m)) :
    blockSliceEquiv n m W = blockSlice W := by
  rfl

theorem unpackBlocks_flipBlock {n m : ℕ} (W : Block (n * m)) (x : BitString (n * m)) (i : Fin n) :
    unpackBlocks (flipBlock W x) i = flipBlock (blockSlice W i) (unpackBlocks x i) := by
  funext j
  by_cases h : finProdFinEquiv (i, j) ∈ W
  · have h' : j ∈ blockSlice W i := mem_blockSlice.mpr h
    rw [unpackBlocks_apply, flipBlock_apply_of_mem h, flipBlock_apply_of_mem h', unpackBlocks_apply]
  · have h' : j ∉ blockSlice W i := by rwa [mem_blockSlice]
    rw [unpackBlocks_apply, flipBlock_apply_of_notMem h, flipBlock_apply_of_notMem h',
      unpackBlocks_apply]

/-- Composed fractional weight assignment on `Block (n * m)` from outer weights `a : Block n → ℝ`
and inner weights `c : Block m → ℝ`. -/
noncomputable def blockWeightCompose {n m : ℕ} (a : Block n → ℝ) (c : Block m → ℝ)
    (W : Block (n * m)) : ℝ :=
  let G := ∑ E : Block m, c E
  if (blockOuter W).Nonempty then
    a (blockOuter W) * G * ∏ i ∈ blockOuter W, (c (blockSlice W i) / G)
  else 0

/-- Helper: summing `∏ i ∈ B, f (D i)` over functions `D : Fin n → Block m` supported on `B`. -/
private theorem sum_pi_support {n m : ℕ} (B : Block n) (f : Block m → ℝ) (hf0 : f ∅ = 0) :
    ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = B),
      ∏ i ∈ B, f (D i) = ∏ _i ∈ B, ∑ E : Block m, f E := by
  classical
  -- Biject `{D | support D = B}` with `D' : {i // i ∈ B} → {E : Block m // E.Nonempty}`, then
  -- extend the sum over `E` by including `∅` where `f ∅ = 0`.
  have hsum_ne : ∑ E : {E : Block m // E.Nonempty}, f E.1 = ∑ E : Block m, f E := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun E : Block m ↦ E.Nonempty)
      (fun E ↦ by simp)]
    refine Finset.sum_subset (Finset.subset_univ _) fun E _ hE ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, hf0]
  rw [← Finset.prod_coe_sort B, ← hsum_ne, Fintype.prod_sum]
  refine Finset.sum_bij
    (fun D hD i ↦ ⟨D i.1, by
      have hB := (Finset.mem_filter.mp hD).2
      have hi : i.1 ∈ Finset.univ.filter fun j ↦ (D j).Nonempty := hB.symm ▸ i.2
      exact (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro D₁ hD₁ D₂ hD₂ hEq
    have hB₁ := (Finset.mem_filter.mp hD₁).2
    have hB₂ := (Finset.mem_filter.mp hD₂).2
    funext i
    by_cases hi : i ∈ B
    · exact congrArg Subtype.val (congrFun hEq ⟨i, hi⟩)
    · have h1 : ¬(D₁ i).Nonempty := by
        intro hne; exact hi (hB₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h2 : ¬(D₂ i).Nonempty := by
        intro hne; exact hi (hB₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2]
  · intro g _
    let D : Fin n → Block m := fun i ↦ if hi : i ∈ B then (g ⟨i, hi⟩).1 else ∅
    refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ (g ⟨i, hi⟩).2⟩
      · exact ⟨fun h ↦ absurd h Finset.not_nonempty_empty, fun h ↦ absurd h hi⟩
    · funext ⟨i, hi⟩
      apply Subtype.ext
      simp [D, hi]
  · intro D _
    exact (Finset.prod_coe_sort B fun i ↦ f (D i)).symm

/-- Helper for coordinate sums of `blockWeightCompose`. -/
private theorem sum_pi_support_mem {n m : ℕ} (B : Block n) {i₀ : Fin n} (hi₀ : i₀ ∈ B)
    (j₀ : Fin m) (f : Block m → ℝ) (hf0 : f ∅ = 0) :
    ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = B ∧ j₀ ∈ D i₀),
      ∏ i ∈ B, f (D i) =
      (∑ E ∈ Finset.univ.filter (fun E : Block m ↦ j₀ ∈ E), f E) *
        ∏ _i ∈ B.erase i₀, ∑ E : Block m, f E := by
  classical
  let T : Finset (Fin n) := B.erase i₀
  have hsum_ne : ∑ E : {E : Block m // E.Nonempty}, f E.1 = ∑ E : Block m, f E := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun E : Block m ↦ E.Nonempty)
      (fun E ↦ by simp)]
    refine Finset.sum_subset (Finset.subset_univ _) fun E _ hE ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, hf0]
  rw [← Finset.prod_coe_sort T, ← hsum_ne, Fintype.prod_sum, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_bij
    (fun D hD ↦ (D i₀, fun i : T ↦ ⟨D i.1, by
      have hB := (Finset.mem_filter.mp hD).2.1
      have hi : i.1 ∈ Finset.univ.filter fun k ↦ (D k).Nonempty :=
        hB.symm ▸ Finset.mem_of_mem_erase i.2
      exact (Finset.mem_filter.mp hi).2⟩))
    ?_ ?_ ?_ ?_
  · intro D hD
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hD).2.2⟩, Finset.mem_univ _⟩
  · intro D₁ hD₁ D₂ hD₂ hEq
    have hB₁ := (Finset.mem_filter.mp hD₁).2.1
    have hB₂ := (Finset.mem_filter.mp hD₂).2.1
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    funext i
    by_cases hi : i = i₀
    · subst hi; exact h1
    · by_cases hiB : i ∈ B
      · have hiT : i ∈ T := Finset.mem_erase.mpr ⟨hi, hiB⟩
        exact congrArg Subtype.val (congrFun h2 ⟨i, hiT⟩)
      · have hn1 : ¬(D₁ i).Nonempty := fun h ↦
          hiB (hB₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hn2 : ¬(D₂ i).Nonempty := fun h ↦
          hiB (hB₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp hn1, Finset.not_nonempty_iff_eq_empty.mp hn2]
  · rintro ⟨E₀, g⟩ hEg
    rw [Finset.mem_product, Finset.mem_filter] at hEg
    let D : Fin n → Block m := fun i ↦
      if h1 : i = i₀ then E₀ else if h2 : i ∈ T then (g ⟨i, h2⟩).1 else ∅
    refine ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
      split_ifs with h1 h2
      · subst h1; exact ⟨fun _ ↦ hi₀, fun _ ↦ ⟨j₀, hEg.1.2⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_of_mem_erase h2, fun _ ↦ (g ⟨i, h2⟩).2⟩
      · constructor
        · intro h; exact absurd h Finset.not_nonempty_empty
        · intro hiB; exact absurd (Finset.mem_erase.mpr ⟨h1, hiB⟩) h2
    · simp [D, hEg.1.2]
    · ext : 1
      · simp [D]
      · funext ⟨i, hi⟩
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        apply Subtype.ext
        simp [D, hne, hi]
  · intro D _
    rw [← Finset.mul_prod_erase B (fun i ↦ f (D i)) hi₀, Finset.prod_coe_sort T fun i ↦ f (D i)]

/-- Total weight of `blockWeightCompose a c` equals `(∑ B, a B) * (∑ E, c E)`. -/
theorem sum_blockWeightCompose {n m : ℕ} {a : Block n → ℝ} {c : Block m → ℝ}
    (ha0 : a ∅ = 0) (hc0 : c ∅ = 0) (hG : 0 < ∑ E : Block m, c E) :
    ∑ W : Block (n * m), blockWeightCompose a c W =
      (∑ B : Block n, a B) * ∑ E : Block m, c E := by
  classical
  set G := ∑ E : Block m, c E
  rw [← Equiv.sum_comp (blockSliceEquiv n m).symm]
  have hgroup : ∑ D : Fin n → Block m, blockWeightCompose a c ((blockSliceEquiv n m).symm D) =
      ∑ B : Block n, ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = B),
        blockWeightCompose a c ((blockSliceEquiv n m).symm D) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun D : Fin n → Block m ↦
      Finset.univ.filter fun i ↦ (D i).Nonempty) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hgroup, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hB : B.Nonempty
  · have hcongr : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = B),
        blockWeightCompose a c ((blockSliceEquiv n m).symm D) =
          a B * G * ∏ i ∈ B, (c (D i) / G) := fun D hD ↦ by
      have houter : blockOuter ((blockSliceEquiv n m).symm D) = B := by
        have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D :=
          (blockSliceEquiv n m).apply_symm_apply D
        simpa [blockOuter, hslice] using (Finset.mem_filter.mp hD).2
      have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D :=
        (blockSliceEquiv n m).apply_symm_apply D
      simp only [blockWeightCompose, houter, hB, ↓reduceIte, hslice, G]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    rw [sum_pi_support B (fun E ↦ c E / G) (by rw [hc0, zero_div])]
    have h1 : ∑ E : Block m, c E / G = 1 := by
      rw [← Finset.sum_div, div_self hG.ne']
    simp [h1]
  · have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    subst hBe
    have hzero : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = ∅),
        blockWeightCompose a c ((blockSliceEquiv n m).symm D) = 0 := fun D hD ↦ by
      have houter : blockOuter ((blockSliceEquiv n m).symm D) = ∅ := by
        have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D :=
          (blockSliceEquiv n m).apply_symm_apply D
        simpa [blockOuter, hslice] using (Finset.mem_filter.mp hD).2
      simp [blockWeightCompose, houter]
    rw [Finset.sum_eq_zero hzero, ha0, zero_mul]

/-- Coordinate sum of `blockWeightCompose a c` at `(i₀, j₀)` equals the product of the
corresponding coordinate sums of `a` at `i₀` and `c` at `j₀`. -/
theorem sum_filter_mem_blockWeightCompose {n m : ℕ} {a : Block n → ℝ} {c : Block m → ℝ}
    (hc0 : c ∅ = 0) (hG : 0 < ∑ E : Block m, c E) (i₀ : Fin n) (j₀ : Fin m) :
    ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ finProdFinEquiv (i₀, j₀) ∈ W),
        blockWeightCompose a c W =
      (∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i₀ ∈ B), a B) *
        (∑ E ∈ Finset.univ.filter (fun E : Block m ↦ j₀ ∈ E), c E) := by
  classical
  set G := ∑ E : Block m, c E
  have hbij : ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ finProdFinEquiv (i₀, j₀) ∈ W),
      blockWeightCompose a c W =
      ∑ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦ j₀ ∈ D i₀),
        blockWeightCompose a c ((blockSliceEquiv n m).symm D) := by
    refine Finset.sum_bij (fun W _ ↦ blockSliceEquiv n m W) ?_ ?_ ?_ ?_
    · intro W hW
      rw [Finset.mem_filter] at hW ⊢
      exact ⟨Finset.mem_univ _, mem_blockSlice.mpr hW.2⟩
    · intro _ _ _ _ h; exact (blockSliceEquiv n m).injective h
    · intro D hD
      rw [Finset.mem_filter] at hD
      refine ⟨(blockSliceEquiv n m).symm D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (blockSliceEquiv n m).apply_symm_apply D⟩
      rw [← mem_blockSlice]
      change j₀ ∈ (blockSliceEquiv n m ((blockSliceEquiv n m).symm D)) i₀
      rw [(blockSliceEquiv n m).apply_symm_apply]
      exact hD.2
    · intro W _; simp
  rw [hbij]
  have hmaps : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦ j₀ ∈ D i₀),
      (Finset.univ.filter fun i ↦ (D i).Nonempty) ∈
        Finset.univ.filter (fun B : Block n ↦ i₀ ∈ B) := by
    intro D hD
    rw [Finset.mem_filter] at hD ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j₀, hD.2⟩⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hi₀B : i₀ ∈ B := (Finset.mem_filter.mp hB).2
  have hBne : B.Nonempty := ⟨i₀, hi₀B⟩
  have hfilt : (Finset.univ.filter fun D : Fin n → Block m ↦ j₀ ∈ D i₀).filter
      (fun D ↦ (Finset.univ.filter fun i ↦ (D i).Nonempty) = B) =
      Finset.univ.filter fun D : Fin n → Block m ↦
        (Finset.univ.filter fun i ↦ (D i).Nonempty) = B ∧ j₀ ∈ D i₀ := by
    ext D; simp [and_comm]
  rw [hfilt]
  have hcongr : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Block m ↦
      (Finset.univ.filter fun i ↦ (D i).Nonempty) = B ∧ j₀ ∈ D i₀),
      blockWeightCompose a c ((blockSliceEquiv n m).symm D) =
        a B * G * ∏ i ∈ B, (c (D i) / G) := fun D hD ↦ by
    have hslice : blockSlice ((blockSliceEquiv n m).symm D) = D :=
      (blockSliceEquiv n m).apply_symm_apply D
    have houter : blockOuter ((blockSliceEquiv n m).symm D) = B := by
      simpa [blockOuter, hslice] using (Finset.mem_filter.mp hD).2.1
    simp only [blockWeightCompose, houter, hBne, ↓reduceIte, hslice, G]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  rw [sum_pi_support_mem B hi₀B j₀ (fun E ↦ c E / G) (by rw [hc0, zero_div])]
  have h1 : ∑ E : Block m, c E / G = 1 := by
    rw [← Finset.sum_div, div_self hG.ne']
  rw [Finset.prod_const, h1, one_pow, mul_one, ← Finset.sum_div]
  field_simp [hG.ne']

/-! ### Lemma `tal's` and Lemma `fmbs composes` -/

/-- **Lemma `tal's`** ([Tal13], cited in `arXiv:2406.07859`, Appendix A):
if `f(z^n) = g(z^m) = z`, then `fbs(f ∘ g, z^{nm}) ≥ fbs(f, z^n) · fbs(g, z^m)`. -/
theorem fractionalBlockSensitivityAt_blockCompose_ge {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) (z : Bool)
    (hf : f (fun _ ↦ z) = z) (hg : g (fun _ ↦ z) = z) :
    fractionalBlockSensitivityAt f (fun _ ↦ z) * fractionalBlockSensitivityAt g (fun _ ↦ z) ≤
      fractionalBlockSensitivityAt (blockCompose f g) (fun _ ↦ z) := by
  obtain ⟨a, ha, ha_opt⟩ := exists_optimal_fractionalBlockWeight f (fun _ ↦ z)
  obtain ⟨c, hc, hc_opt⟩ := exists_optimal_fractionalBlockWeight g (fun _ ↦ z)
  set G := ∑ E : Block m, c E
  by_cases hG0 : G = 0
  · rw [← ha_opt, ← hc_opt, hG0, mul_zero]
    exact fractionalBlockSensitivityAt_nonneg _ _
  have hGpos : 0 < G := lt_of_le_of_ne (Finset.sum_nonneg fun E _ ↦ hc.1 E) (Ne.symm hG0)
  have ha_empty : a ∅ = 0 := ha.2.2.1 ∅ (by simp [isSensitiveBlock_iff, flipBlock_empty])
  have hc_empty : c ∅ = 0 := hc.2.2.1 ∅ (by simp [isSensitiveBlock_iff, flipBlock_empty])
  let w := blockWeightCompose a c
  have hw0 : ∀ W, 0 ≤ w W := fun W ↦ by
    dsimp [w, blockWeightCompose]
    split_ifs
    · exact mul_nonneg (mul_nonneg (ha.1 _) hGpos.le)
        (Finset.prod_nonneg fun i _ ↦ div_nonneg (hc.1 _) hGpos.le)
    · exact le_rfl
  have hwsupp : ∀ W, ¬IsSensitiveBlock (blockCompose f g) (fun _ ↦ z) W → w W = 0 := by
    intro W hW
    by_contra hne
    dsimp [w, blockWeightCompose] at hne
    split_ifs at hne with hneB
    · have ha_ne : a (blockOuter W) ≠ 0 := by
        intro h; apply hne; simp [h]
      have hBsens : IsSensitiveBlock f (fun _ ↦ z) (blockOuter W) := by
        by_contra hnot; exact ha_ne (ha.2.2.1 _ hnot)
      have hslice_sens : ∀ i ∈ blockOuter W, IsSensitiveBlock g (fun _ ↦ z) (blockSlice W i) := by
        intro i hi
        by_contra hnot
        have hc0 : c (blockSlice W i) = 0 := hc.2.2.1 _ hnot
        have hprod0 : ∏ k ∈ blockOuter W, c (blockSlice W k) / G = 0 :=
          Finset.prod_eq_zero hi (by rw [hc0, zero_div])
        apply hne
        rw [hprod0, mul_zero]
      apply hW
      rw [isSensitiveBlock_iff, blockCompose_apply, blockCompose_apply]
      have hvec : (fun i : Fin n ↦ g (unpackBlocks (flipBlock W fun _ ↦ z) i)) =
          flipBlock (blockOuter W) (fun _ ↦ z) := by
        funext i
        rw [unpackBlocks_flipBlock]
        have hunp : unpackBlocks (fun _ : Fin (n * m) ↦ z) i = fun _ ↦ z :=
          funext fun j ↦ unpackBlocks_apply _ _ _
        rw [hunp]
        by_cases hi : i ∈ blockOuter W
        · rw [flipBlock_apply_of_mem hi]
          have hs := hslice_sens i hi
          rw [isSensitiveBlock_iff, hg] at hs
          cases hval : g (flipBlock (blockSlice W i) fun _ ↦ z) <;> cases z <;> simp_all
        · rw [flipBlock_apply_of_notMem hi]
          have hemp : blockSlice W i = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp (by rwa [← mem_blockOuter])
          rw [hemp, flipBlock_empty, hg]
      have hvec0 : (fun i : Fin n ↦ g (unpackBlocks (fun _ : Fin (n * m) ↦ z) i)) =
          fun _ ↦ z := funext fun i ↦ by
        have hunp : unpackBlocks (fun _ : Fin (n * m) ↦ z) i = fun _ ↦ z :=
          funext fun j ↦ unpackBlocks_apply _ _ _
        rw [hunp, hg]
      rw [hvec, hvec0]
      exact hBsens
    · exact hne rfl
  have hwcap : ∀ p : Fin (n * m),
      ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ p ∈ W), w W ≤ 1 := by
    intro p
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [sum_filter_mem_blockWeightCompose hc_empty hGpos i₀ j₀]
    nlinarith [ha.2.2.2 i₀, hc.2.2.2 j₀,
      Finset.sum_nonneg (s := Finset.univ.filter (fun E : Block m ↦ j₀ ∈ E)) fun E _ ↦ hc.1 E]
  have hw : IsFractionalBlockWeight (blockCompose f g) (fun _ ↦ z) w :=
    isFractionalBlockWeight_of_coord_le hw0 hwsupp hwcap
  rw [← ha_opt, ← hc_opt, ← sum_blockWeightCompose ha_empty hc_empty hGpos]
  exact sum_le_fractionalBlockSensitivityAt hw

/-- **Lemma `fmbs composes`** (`arXiv:2406.07859`, Appendix A):
`fmbs^0(f ∘ g) ≥ fmbs^0(f) · fmbs^0(g)`. -/
theorem fractionalMonotoneBlockSensitivityFor_false_blockCompose_ge {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) :
    fractionalMonotoneBlockSensitivityFor f false *
        fractionalMonotoneBlockSensitivityFor g false ≤
      fractionalMonotoneBlockSensitivityFor (blockCompose f g) false := by
  by_cases hf0 : ∃ x, f x = false
  · by_cases hg0 : ∃ y, g y = false
    · by_cases hg1 : ∃ z, g z = true
      · obtain ⟨x, hfx, hx_opt⟩ := exists_fractionalMonotoneBlockSensitivityFor_eq hf0
        obtain ⟨y, hgy, hy_opt⟩ := exists_fractionalMonotoneBlockSensitivityFor_eq hg0
        obtain ⟨z, hgz⟩ := hg1
        obtain ⟨a, ha, ha_opt⟩ := exists_optimal_fractionalMonotoneBlockWeight f x
        obtain ⟨c, hc, hc_opt⟩ := exists_optimal_fractionalMonotoneBlockWeight g y
        set G := ∑ E : Block m, c E
        by_cases hG0 : G = 0
        · rw [← hx_opt, ← hy_opt, ← ha_opt, ← hc_opt, hG0, mul_zero]
          exact fractionalMonotoneBlockSensitivityFor_nonneg _ _
        have hGpos : 0 < G := lt_of_le_of_ne (Finset.sum_nonneg fun E _ ↦ hc.1 E) (Ne.symm hG0)
        have ha_empty : a ∅ = 0 := ha.2.2.1 ∅ fun h ↦ by
          simpa [isSensitiveBlock_iff, flipBlock_empty] using h.2
        have hc_empty : c ∅ = 0 := hc.2.2.1 ∅ fun h ↦ by
          simpa [isSensitiveBlock_iff, flipBlock_empty] using h.2
        let γ : BitString (n * m) := packBlocks fun i ↦ if x i then z else y
        have hγ_eval : blockCompose f g γ = false := by
          rw [blockCompose_packBlocks]
          convert hfx using 2
          funext i
          cases x i <;> simp [hgy, hgz]
        let w := blockWeightCompose a c
        have hw0 : ∀ W, 0 ≤ w W := fun W ↦ by
          dsimp [w, blockWeightCompose]
          split_ifs
          · exact mul_nonneg (mul_nonneg (ha.1 _) hGpos.le)
              (Finset.prod_nonneg fun i _ ↦ div_nonneg (hc.1 _) hGpos.le)
          · exact le_rfl
        have hwsupp : ∀ W, ¬IsMonotoneSensitiveBlock (blockCompose f g) γ W → w W = 0 := by
          intro W hW
          by_contra hne
          dsimp [w, blockWeightCompose] at hne
          split_ifs at hne with hneB
          · have ha_ne : a (blockOuter W) ≠ 0 := by intro h; apply hne; simp [h]
            have hBmon : IsMonotoneSensitiveBlock f x (blockOuter W) := by
              by_contra hnot; exact ha_ne (ha.2.2.1 _ hnot)
            have hslice_mon : ∀ i ∈ blockOuter W,
                IsMonotoneSensitiveBlock g y (blockSlice W i) := by
              intro i hi
              by_contra hnot
              have h0 : c (blockSlice W i) = 0 := hc.2.2.1 _ hnot
              have hprod0 : ∏ k ∈ blockOuter W, c (blockSlice W k) / G = 0 :=
                Finset.prod_eq_zero hi (by rw [h0, zero_div])
              apply hne; rw [hprod0, mul_zero]
            apply hW
            refine ⟨fun p hp ↦ ?_, ?_⟩
            · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
              have hj : j ∈ blockSlice W i := mem_blockSlice.mpr hp
              have hi : i ∈ blockOuter W := mem_blockOuter.mpr ⟨j, hj⟩
              have hxi : x i = false := hBmon.1 i hi
              have hyj : y j = false := (hslice_mon i hi).1 j hj
              simp only [γ, packBlocks_apply, Equiv.symm_apply_apply, hxi, Bool.false_eq_true,
                ↓reduceIte, hyj]
            · rw [isSensitiveBlock_iff, blockCompose_apply, hγ_eval]
              have hvec : (fun i : Fin n ↦ g (unpackBlocks (flipBlock W γ) i)) =
                  flipBlock (blockOuter W) x := by
                funext i
                rw [unpackBlocks_flipBlock]
                have hunp : unpackBlocks γ i = if x i then z else y := by
                  simp [γ]
                rw [hunp]
                by_cases hi : i ∈ blockOuter W
                · have hxi : x i = false := hBmon.1 i hi
                  rw [flipBlock_apply_of_mem hi, hxi, Bool.not_false]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hs := (hslice_mon i hi).2
                  rw [isSensitiveBlock_iff, hgy] at hs
                  cases hv : g (flipBlock (blockSlice W i) y) <;> simp_all
                · rw [flipBlock_apply_of_notMem hi]
                  have hemp : blockSlice W i = ∅ :=
                    Finset.not_nonempty_iff_eq_empty.mp (by rwa [← mem_blockOuter])
                  rw [hemp, flipBlock_empty]
                  cases x i <;> simp [hgy, hgz]
              rw [hvec, ← hfx]
              exact hBmon.2
          · exact hne rfl
        have hwcap : ∀ p : Fin (n * m),
            ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ p ∈ W), w W ≤ 1 := by
          intro p
          obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective p
          rw [sum_filter_mem_blockWeightCompose hc_empty hGpos i₀ j₀]
          nlinarith [ha.2.2.2 i₀, hc.2.2.2 j₀,
            Finset.sum_nonneg (s := Finset.univ.filter (fun E : Block m ↦ j₀ ∈ E)) fun E _ ↦ hc.1 E]
        have hw1 : ∀ W, w W ≤ 1 := fun W ↦ by
          by_cases hW : IsMonotoneSensitiveBlock (blockCompose f g) γ W
          · obtain ⟨p, hp⟩ := hW.2.nonempty
            exact (Finset.single_le_sum (fun V _ ↦ hw0 V)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).trans (hwcap p)
          · rw [hwsupp W hW]; exact zero_le_one
        have hw : IsFractionalMonotoneBlockWeight (blockCompose f g) γ w :=
          ⟨hw0, hw1, hwsupp, hwcap⟩
        rw [← hx_opt, ← hy_opt, ← ha_opt, ← hc_opt,
          ← sum_blockWeightCompose ha_empty hc_empty hGpos]
        exact (sum_le_fractionalMonotoneBlockSensitivityAt hw).trans
          (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hγ_eval)
      · -- `g` is constant `false`, so `fmbs^0(g) = 0`.
        have hgconst : g = fun _ ↦ false := funext fun u ↦
          Bool.eq_false_iff.mpr fun hu ↦ hg1 ⟨u, hu⟩
        have hgm : fractionalMonotoneBlockSensitivityFor g false = 0 := by
          refine le_antisymm ?_ (fractionalMonotoneBlockSensitivityFor_nonneg g false)
          calc fractionalMonotoneBlockSensitivityFor g false
              ≤ (monotoneCertificate g : ℝ) :=
                (fractionalMonotoneBlockSensitivityFor_le_fractionalMonotoneBlockSensitivity g
                  false).trans (fractionalMonotoneBlockSensitivity_le_monotoneCertificate g)
            _ = (monotoneCertificate (fun _ : BitString m ↦ false) : ℝ) := by rw [hgconst]
            _ = 0 := by rw [monotoneCertificate_const]; norm_num
        rw [hgm, mul_zero]
        exact fractionalMonotoneBlockSensitivityFor_nonneg _ _
    · push Not at hg0
      rw [fractionalMonotoneBlockSensitivityFor_eq_zero_of_forall_ne hg0, mul_zero]
      exact fractionalMonotoneBlockSensitivityFor_nonneg _ _
  · push Not at hf0
    rw [fractionalMonotoneBlockSensitivityFor_eq_zero_of_forall_ne hf0, zero_mul]
    exact fractionalMonotoneBlockSensitivityFor_nonneg _ _

/-! ### Lemma `mbs and fmbs of composition` (Appendix A / B) -/

/-- Helper: given a non-monotone `f`, any `g`, any input `x` of `g`, and target output `z`,
if `g` takes the value `!g x` somewhere, there exists an input `y` for `f ∘ g` with
`(f ∘ g) y = z` and a coordinate `k` such that every monotone-sensitive block `B` of `g` at `x`
lifts to a monotone-sensitive block `{k} × B` of `f ∘ g` at `y`. -/
private theorem exists_lift_input_of_nonMonotone {n m : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (g : BooleanFunction m) (x : BitString m)
    (hother : ∃ α : BitString m, g α = !g x) (z : Bool) :
    ∃ (y : BitString (n * m)) (k : Fin n),
      blockCompose f g y = z ∧
      unpackBlocks y k = x ∧
      ∀ B : Block m, IsMonotoneSensitiveBlock g x B →
        IsMonotoneSensitiveBlock (blockCompose f g) y
          (B.map ⟨fun j ↦ finProdFinEquiv (k, j), fun _ _ h ↦ (Prod.ext_iff.mp
            (finProdFinEquiv.injective h)).2⟩) := by
  obtain ⟨α, hα⟩ := hother
  obtain ⟨⟨u0, i0, hu0i, hfu0, hfu0'⟩, ⟨u1, i1, hu1i, hfu1, hfu1'⟩⟩ :=
    (isNonMonotoneBool_iff_exists_edges f).mp hf
  -- Pick `(v, k)` such that `f v = z`, `v k = g x`, and flipping `k` in `v` flips `f`.
  have hvk : ∃ (v : BitString n) (k : Fin n),
      f v = z ∧ v k = g x ∧ f (Function.update v k (!g x)) = !z := by
    cases hgx : g x <;> cases z
    · exact ⟨u0, i0, hfu0, hu0i, by simpa using hfu0'⟩
    · exact ⟨u1, i1, hfu1, hu1i, by simpa using hfu1'⟩
    · refine ⟨Function.update u1 i1 true, i1, hfu1', by simp, ?_⟩
      have hback : Function.update (Function.update u1 i1 true) i1 false = u1 := by
        funext r
        by_cases hr : r = i1
        · subst hr; simp [hu1i]
        · simp [hr]
      simpa [hback] using hfu1
    · refine ⟨Function.update u0 i0 true, i0, hfu0', by simp, ?_⟩
      have hback : Function.update (Function.update u0 i0 true) i0 false = u0 := by
        funext r
        by_cases hr : r = i0
        · subst hr; simp [hu0i]
        · simp [hr]
      simpa [hback] using hfu0
  obtain ⟨v, k, hfv, hvk_eq, hfv'⟩ := hvk
  let y : BitString (n * m) := packBlocks fun i ↦ if v i = g x then x else α
  refine ⟨y, k, ?_, ?_, ?_⟩
  · rw [blockCompose_packBlocks]
    convert hfv using 2
    funext i
    split_ifs with hi
    · exact hi.symm
    · rw [hα]
      cases hv : v i <;> cases hgx : g x <;> simp_all
  · simp [y, hvk_eq]
  · intro B hB
    let emb : Fin m ↪ Fin (n * m) :=
      ⟨fun j ↦ finProdFinEquiv (k, j),
        fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
    have hemb : ∀ j : Fin m, emb j = finProdFinEquiv (k, j) := fun _ ↦ rfl
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
      rw [hemb]
      simp only [y, packBlocks_apply, Equiv.symm_apply_apply, hvk_eq, ↓reduceIte, hB.1 j hj]
    · rw [isSensitiveBlock_iff, blockCompose_apply, blockCompose_apply]
      have hvec0 : (fun i : Fin n ↦ g (unpackBlocks y i)) = v := by
        funext i
        simp only [y, unpackBlocks_packBlocks]
        split_ifs with hi
        · exact hi.symm
        · rw [hα]; cases hv : v i <;> cases hgx : g x <;> simp_all
      have hvec1 : (fun i : Fin n ↦ g (unpackBlocks (flipBlock (B.map emb) y) i)) =
          Function.update v k (!g x) := by
        funext i
        rw [unpackBlocks_flipBlock]
        by_cases hi : i = k
        · subst hi
          have hslice : blockSlice (B.map emb) i = B := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, true_and, exists_eq_right]
          have hunp : unpackBlocks y i = x := by simp [y, hvk_eq]
          rw [hslice, hunp, Function.update_self]
          have hs := hB.2
          rw [isSensitiveBlock_iff] at hs
          cases hg1 : g (flipBlock B x) <;> cases hgx : g x <;> simp_all
        · have hslice : blockSlice (B.map emb) i = ∅ := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, Finset.notMem_empty, iff_false]
            rintro ⟨_, -, hki, -⟩
            exact hi hki.symm
          rw [hslice, flipBlock_empty, Function.update_of_ne hi]
          exact congrFun hvec0 i
      rw [hvec0, hvec1, hfv, hfv']
      cases z <;> decide

/-- **Lemma `mbs and fmbs of composition`, part 1** (`arXiv:2406.07859`, Appendix A / B):
if `f` is non-monotone and `z ∈ {0, 1}`, then `mbs^z(f ∘ g) ≥ mbs(g)`. -/
theorem monotoneBlockSensitivityFor_blockCompose_ge {n m : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (g : BooleanFunction m) (z : Bool) :
    monotoneBlockSensitivity g ≤ monotoneBlockSensitivityFor (blockCompose f g) z := by
  by_cases hg0 : monotoneBlockSensitivity g = 0
  · rw [hg0]; exact Nat.zero_le _
  have hnc : ∃ u v, g u ≠ g v := by
    by_contra hall
    push Not at hall
    exact hg0 ((monotoneBlockSensitivity_eq_zero_iff g).mpr hall)
  obtain ⟨x, hx_opt⟩ := exists_monotoneBlockSensitivityAt_eq g
  have hother : ∃ α : BitString m, g α = !g x := by
    obtain ⟨u, v, huv⟩ := hnc
    by_cases hxu : g u = g x
    · refine ⟨v, ?_⟩; cases h1 : g x <;> cases h2 : g v <;> simp_all
    · refine ⟨u, ?_⟩; cases h1 : g x <;> cases h2 : g u <;> simp_all
  obtain ⟨y, k, hyz, _, hlift⟩ := exists_lift_input_of_nonMonotone hf g x hother z
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq g x
  let emb : Fin m ↪ Fin (n * m) :=
    ⟨fun j ↦ finProdFinEquiv (k, j), fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  let mapEmb : Block m ↪ Block (n * m) :=
    ⟨fun B ↦ B.map emb, fun _ _ h ↦ Finset.map_injective emb h⟩
  have hF' : IsMonotoneSensitiveFamily (blockCompose f g) y (F.map mapEmb) := by
    refine ⟨fun W hW ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hW
      exact hlift B (hF.1 B hB)
    · obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
      change Disjoint (mapEmb A') (mapEmb B')
      rw [Finset.disjoint_left]
      intro p hpA hpB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hpA
      obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hpB
      exact Finset.disjoint_left.mp (hF.2 hA' hB' fun h ↦ hne (congrArg mapEmb h))
        ha (emb.injective heq ▸ hb)
  calc monotoneBlockSensitivity g
      = monotoneBlockSensitivityAt g x := hx_opt.symm
    _ = F.card := hFcard.symm
    _ = (F.map mapEmb).card := (Finset.card_map mapEmb).symm
    _ ≤ monotoneBlockSensitivityAt (blockCompose f g) y := card_le_monotoneBlockSensitivityAt hF'
    _ ≤ monotoneBlockSensitivityFor (blockCompose f g) z :=
        monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hyz

/-- **Lemma `mbs and fmbs of composition`, part 2** (`arXiv:2406.07859`, Appendix A / B):
if `f` is non-monotone and `z ∈ {0, 1}`, then `fmbs^z(f ∘ g) ≥ fmbs(g)`. -/
theorem fractionalMonotoneBlockSensitivityFor_blockCompose_ge {n m : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (g : BooleanFunction m) (z : Bool) :
    fractionalMonotoneBlockSensitivity g ≤
      fractionalMonotoneBlockSensitivityFor (blockCompose f g) z := by
  classical
  by_cases hgconst : ∀ u v, g u = g v
  · have hgm : fractionalMonotoneBlockSensitivity g = 0 := by
      refine le_antisymm ?_ (fractionalMonotoneBlockSensitivity_nonneg g)
      have h0 : g = fun _ ↦ g (fun _ ↦ false) := funext fun u ↦ hgconst u _
      calc fractionalMonotoneBlockSensitivity g
          ≤ (monotoneCertificate g : ℝ) :=
            fractionalMonotoneBlockSensitivity_le_monotoneCertificate g
        _ = (monotoneCertificate (fun _ : BitString m ↦ g (fun _ ↦ false)) : ℝ) := by rw [h0]
        _ = 0 := by rw [monotoneCertificate_const]; norm_num
    rw [hgm]
    exact fractionalMonotoneBlockSensitivityFor_nonneg _ _
  push Not at hgconst
  obtain ⟨x, hx_opt⟩ := exists_fractionalMonotoneBlockSensitivityAt_eq g
  have hother : ∃ α : BitString m, g α = !g x := by
    obtain ⟨u, v, huv⟩ := hgconst
    by_cases hxu : g u = g x
    · refine ⟨v, ?_⟩; cases h1 : g x <;> cases h2 : g v <;> simp_all
    · refine ⟨u, ?_⟩; cases h1 : g x <;> cases h2 : g u <;> simp_all
  obtain ⟨y, k, hyz, _, hlift⟩ := exists_lift_input_of_nonMonotone hf g x hother z
  obtain ⟨c, hc, hc_opt⟩ := exists_optimal_fractionalMonotoneBlockWeight g x
  let emb : Fin m ↪ Fin (n * m) :=
    ⟨fun j ↦ finProdFinEquiv (k, j), fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  let mapEmb : Block m ↪ Block (n * m) :=
    ⟨fun B ↦ B.map emb, fun _ _ h ↦ Finset.map_injective emb h⟩
  have hemb : ∀ j : Fin m, emb j = finProdFinEquiv (k, j) := fun _ ↦ rfl
  have hmapEmb : ∀ B : Block m, mapEmb B = B.map emb := fun _ ↦ rfl
  let w : Block (n * m) → ℝ := fun W ↦
    if W = (blockSlice W k).map emb then c (blockSlice W k) else 0
  have hw0 : ∀ W, 0 ≤ w W := fun W ↦ by dsimp [w]; split_ifs; exacts [hc.1 _, le_rfl]
  have hw1 : ∀ W, w W ≤ 1 := fun W ↦ by dsimp [w]; split_ifs; exacts [hc.2.1 _, zero_le_one]
  have hwsupp : ∀ W, ¬IsMonotoneSensitiveBlock (blockCompose f g) y W → w W = 0 := by
    intro W hW
    dsimp [w]
    split_ifs with hEq
    · apply hc.2.2.1
      intro hB
      exact hW (hEq ▸ hlift (blockSlice W k) hB)
    · rfl
  have hwcap : ∀ p : Fin (n * m),
      ∑ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ p ∈ W), w W ≤ 1 := by
    intro p
    obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective p
    by_cases hi : i₀ = k
    · subst hi
      have hsub : (Finset.univ.filter fun B : Block m ↦ j₀ ∈ B).map mapEmb ⊆
          Finset.univ.filter fun W : Block (n * m) ↦ finProdFinEquiv (i₀, j₀) ∈ W := by
        intro W hW
        obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hW
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨j₀, hB.2, rfl⟩⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hcongr : ∀ B ∈ Finset.univ.filter (fun B : Block m ↦ j₀ ∈ B),
            w (mapEmb B) = c B := fun B _ ↦ by
          have hsl : blockSlice (B.map emb) i₀ = B := by
            ext j
            simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
              Prod.mk.injEq, true_and, exists_eq_right]
          dsimp only [w]
          rw [hmapEmb, hsl]
          simp only [↓reduceIte]
        rw [Finset.sum_congr rfl hcongr]
        exact hc.2.2.2 j₀
      · intro W hW hWnot
        dsimp [w]
        split_ifs with hEq
        · exfalso
          apply hWnot
          rw [Finset.mem_map]
          refine ⟨blockSlice W i₀, ?_, hEq.symm⟩
          rw [Finset.mem_filter] at hW ⊢
          exact ⟨Finset.mem_univ _, mem_blockSlice.mpr hW.2⟩
        · rfl
    · have hzero : ∀ W ∈ Finset.univ.filter (fun W : Block (n * m) ↦ finProdFinEquiv (i₀, j₀) ∈ W),
          w W = 0 := by
        intro W hW
        rw [Finset.mem_filter] at hW
        dsimp [w]
        split_ifs with hEq
        · exfalso
          have hmem : finProdFinEquiv (i₀, j₀) ∈ (blockSlice W k).map emb := hEq ▸ hW.2
          obtain ⟨j', -, hj'⟩ := Finset.mem_map.mp hmem
          exact hi ((Prod.ext_iff.mp (finProdFinEquiv.injective hj')).1).symm
        · rfl
      rw [Finset.sum_eq_zero hzero]
      exact zero_le_one
  have hsum : ∑ W : Block (n * m), w W = ∑ B : Block m, c B := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map mapEmb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hsl : blockSlice (B.map emb) k = B := by
        ext j
        simp only [mem_blockSlice, Finset.mem_map, hemb, finProdFinEquiv.injective.eq_iff,
          Prod.mk.injEq, true_and, exists_eq_right]
      dsimp only [w]
      rw [hmapEmb, hsl]
      simp only [↓reduceIte]
    · intro W _ hWnot
      dsimp [w]
      split_ifs with hEq
      · exfalso; exact hWnot (Finset.mem_map.mpr ⟨blockSlice W k, Finset.mem_univ _, hEq.symm⟩)
      · rfl
  rw [← hx_opt, ← hc_opt, ← hsum]
  exact (sum_le_fractionalMonotoneBlockSensitivityAt ⟨hw0, hw1, hwsupp, hwcap⟩).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityFor hyz)

/-! ### Lemma `monotonicity under composition` and Corollary `lemma: fmbs monotone increasing` -/

/-- Helper constructing `r * s` pairwise disjoint monotone-sensitive blocks for `f ∘ g` from
a disjoint sensitive family `F` for `f` at `y` and disjoint monotone-sensitive families `G₀, G₁`
for `g` at `p₀ ∈ g⁻¹(0)`, `p₁ ∈ g⁻¹(1)`. -/
private theorem card_mul_le_monotoneBlockSensitivityAt_blockCompose {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) (y : BitString n)
    {p : Bool → BitString m} (hp : ∀ b, g (p b) = b)
    {F : Finset (Block n)} (hF : IsSensitiveFamily f y F)
    {G : Bool → Finset (Block m)} (hG : ∀ b, IsMonotoneSensitiveFamily g (p b) (G b))
    {s : ℕ} (hs : ∀ B ∈ F, ∀ i ∈ B, s ≤ (G (y i)).card) :
    F.card * s ≤ monotoneBlockSensitivityAt (blockCompose f g) (packBlocks fun i ↦ p (y i)) := by
  classical
  -- Index the first `s` blocks of `G b` whenever `s ≤ (G b).card`.
  let idxBlock (b : Bool) (t : Fin s) : Block m :=
    if h : s ≤ (G b).card then
      ((G b).equivFin.symm ⟨t.1, lt_of_lt_of_le t.2 h⟩).1
    else ∅
  have hidx_mem : ∀ {b : Bool} (hb : s ≤ (G b).card) (t : Fin s), idxBlock b t ∈ G b := by
    intro b hb t
    simp only [idxBlock, hb, ↓reduceDIte]
    exact ((G b).equivFin.symm ⟨t.1, lt_of_lt_of_le t.2 hb⟩).2
  have hidx_inj : ∀ {b : Bool} (hb : s ≤ (G b).card) {t₁ t₂ : Fin s},
      idxBlock b t₁ = idxBlock b t₂ → t₁ = t₂ := by
    intro b hb t₁ t₂ heq
    simp only [idxBlock, hb, ↓reduceDIte] at heq
    have hsub : (G b).equivFin.symm ⟨t₁.1, lt_of_lt_of_le t₁.2 hb⟩ =
        (G b).equivFin.symm ⟨t₂.1, lt_of_lt_of_le t₂.2 hb⟩ := Subtype.ext heq
    have hfin := (G b).equivFin.symm.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  let mkBlock : Block n × Fin s → Block (n * m) := fun ⟨B, t⟩ ↦
    Finset.univ.filter fun q : Fin (n * m) ↦
      (finProdFinEquiv.symm q).1 ∈ B ∧
      (finProdFinEquiv.symm q).2 ∈ idxBlock (y (finProdFinEquiv.symm q).1) t
  let x : BitString (n * m) := packBlocks fun i ↦ p (y i)
  have hmk_mon : ∀ B ∈ F, ∀ t : Fin s,
      IsMonotoneSensitiveBlock (blockCompose f g) x (mkBlock (B, t)) := by
    intro B hB t
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rw [Finset.mem_filter] at hq
      obtain ⟨hiB, hjD⟩ := hq.2
      have hDmem := hidx_mem (hs B hB _ hiB) t
      have hDmon := (hG (y _)).1 _ hDmem
      simp only [x, packBlocks_apply]
      exact hDmon.1 _ hjD
    · rw [isSensitiveBlock_iff, blockCompose_apply, blockCompose_packBlocks]
      have hvec : (fun i : Fin n ↦ g (unpackBlocks (flipBlock (mkBlock (B, t)) x) i)) =
          flipBlock B y := by
        funext i
        rw [unpackBlocks_flipBlock]
        have hunp : unpackBlocks x i = p (y i) := by simp [x]
        rw [hunp]
        by_cases hi : i ∈ B
        · have hsl : blockSlice (mkBlock (B, t)) i = idxBlock (y i) t := by
            ext j
            simp only [mem_blockSlice, mkBlock, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, hi]
          rw [hsl, flipBlock_apply_of_mem hi]
          have hsens := ((hG (y i)).1 _ (hidx_mem (hs B hB i hi) t)).2
          rw [isSensitiveBlock_iff, hp (y i)] at hsens
          cases hv : g (flipBlock (idxBlock (y i) t) (p (y i))) <;> cases hyi : y i <;> simp_all
        · have hsl : blockSlice (mkBlock (B, t)) i = ∅ := by
            ext j
            simp only [mem_blockSlice, mkBlock, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply, hi, false_and, Finset.notMem_empty]
          rw [hsl, flipBlock_empty, flipBlock_apply_of_notMem hi, hp (y i)]
      have hvec0 : (fun i : Fin n ↦ g (p (y i))) = y := funext fun i ↦ hp (y i)
      rw [hvec, hvec0]
      exact hF.1 B hB
  have hmk_disj : ∀ a ∈ F ×ˢ (Finset.univ : Finset (Fin s)),
      ∀ b ∈ F ×ˢ (Finset.univ : Finset (Fin s)), a ≠ b → Disjoint (mkBlock a) (mkBlock b) := by
    rintro ⟨B₁, t₁⟩ h1 ⟨B₂, t₂⟩ h2 hne
    rw [Finset.mem_product] at h1 h2
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    set i := (finProdFinEquiv.symm q).1
    set j := (finProdFinEquiv.symm q).2
    by_cases hB : B₁ = B₂
    · subst hB
      have ht : t₁ ≠ t₂ := fun h ↦ hne (Prod.ext rfl h)
      have hneIdx : idxBlock (y i) t₁ ≠ idxBlock (y i) t₂ :=
        fun h ↦ ht (hidx_inj (hs B₁ h1.1 i hq1.2.1) h)
      exact Finset.disjoint_left.mp
        ((hG (y i)).2 (hidx_mem (hs B₁ h1.1 i hq1.2.1) t₁) (hidx_mem (hs B₁ h2.1 i hq2.2.1) t₂)
          hneIdx) hq1.2.2 hq2.2.2
    · exact Finset.disjoint_left.mp (hF.2 h1.1 h2.1 hB) hq1.2.1 hq2.2.1
  let dom : Finset (Block n × Fin s) := F ×ˢ Finset.univ
  have hmk_inj : Set.InjOn mkBlock (dom : Set (Block n × Fin s)) := by
    intro a ha b hb heq
    by_contra hne
    have hdisj := hmk_disj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
    rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
    have hnonempty := (hmk_mon b.1 (Finset.mem_product.mp (Finset.mem_coe.mp hb)).1 b.2).2.nonempty
    exact hnonempty.ne_empty hdisj
  let fam := dom.image mkBlock
  have hfam_card : fam.card = F.card * s := by
    rw [Finset.card_image_of_injOn hmk_inj]
    simp [dom, Finset.card_product]
  have hfam : IsMonotoneSensitiveFamily (blockCompose f g) x fam := by
    refine ⟨fun W hW ↦ ?_, fun A hA B hB hne ↦ ?_⟩
    · obtain ⟨⟨B, t⟩, hBt, rfl⟩ := Finset.mem_image.mp hW
      exact hmk_mon B (Finset.mem_product.mp hBt).1 t
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      exact hmk_disj a ha b hb fun h ↦ hne (congrArg mkBlock h)
  rw [← hfam_card]
  exact card_le_monotoneBlockSensitivityAt hfam

/-- **Lemma `monotonicity under composition`** (`arXiv:2406.07859`, Appendix A / B):
`mbs^z(f ∘ g) ≥ max(mbs^z(f) · mbs^0(g), bs^z(f) · min(mbs^0(g), mbs^1(g)))`. -/
theorem monotoneBlockSensitivityFor_blockCompose_ge_max {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) (z : Bool) :
    max (monotoneBlockSensitivityFor f z * monotoneBlockSensitivityFor g false)
        (blockSensitivityFor f z *
          min (monotoneBlockSensitivityFor g false) (monotoneBlockSensitivityFor g true)) ≤
      monotoneBlockSensitivityFor (blockCompose f g) z := by
  refine max_le ?_ ?_
  · -- First branch: `mbs^z(f) * mbs^0(g) ≤ mbs^z(f ∘ g)`.
    by_cases hfz : ∃ y, f y = z
    · by_cases hg0 : ∃ u, g u = false
      · by_cases hg1 : ∃ v, g v = true
        · obtain ⟨y, hfy, hy_opt⟩ := exists_monotoneBlockSensitivityFor_eq hfz
          obtain ⟨p0, hgp0, hp0_opt⟩ := exists_monotoneBlockSensitivityFor_eq hg0
          obtain ⟨p1, hgp1⟩ := hg1
          obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq f y
          obtain ⟨G0, hG0, hG0card⟩ := exists_isMonotoneSensitiveFamily_card_eq g p0
          let p : Bool → BitString m := fun b ↦ if b then p1 else p0
          let G : Bool → Finset (Block m) := fun b ↦ if b then ∅ else G0
          have hp : ∀ b, g (p b) = b := fun b ↦ by cases b <;> simp [p, hgp0, hgp1]
          have hGfam : ∀ b, IsMonotoneSensitiveFamily g (p b) (G b) := fun b ↦ by
            cases b
            · simpa [p, G] using hG0
            · exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [G]⟩
          have hs : ∀ B ∈ F, ∀ i ∈ B, G0.card ≤ (G (y i)).card := by
            intro B hB i hi
            have hyi : y i = false := (hF.1 B hB).1 i hi
            simp [G, hyi]
          have hmain := card_mul_le_monotoneBlockSensitivityAt_blockCompose f g y hp
            ⟨fun B hB ↦ (hF.1 B hB).2, hF.2⟩ hGfam hs
          have hval : blockCompose f g (packBlocks fun i ↦ p (y i)) = z := by
            rw [blockCompose_packBlocks]
            simpa [hp] using hfy
          rw [← hy_opt, ← hp0_opt, ← hFcard, ← hG0card]
          exact hmain.trans (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hval)
        · have hgconst : g = fun _ ↦ false := funext fun u ↦
            Bool.eq_false_iff.mpr fun hu ↦ hg1 ⟨u, hu⟩
          have h0 : monotoneBlockSensitivityFor g false = 0 := Nat.eq_zero_of_le_zero <|
            (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity g false).trans <|
              (monotoneBlockSensitivity_le_monotoneCertificate g).trans_eq
                (hgconst ▸ monotoneCertificate_const false)
          rw [h0, mul_zero]; exact Nat.zero_le _
      · push Not at hg0
        rw [monotoneBlockSensitivityFor_eq_zero_of_forall_ne hg0, mul_zero]
        exact Nat.zero_le _
    · push Not at hfz
      rw [monotoneBlockSensitivityFor_eq_zero_of_forall_ne hfz, zero_mul]
      exact Nat.zero_le _
  · -- Second branch: `bs^z(f) * min(mbs^0(g), mbs^1(g)) ≤ mbs^z(f ∘ g)`.
    by_cases hfz : ∃ y, f y = z
    · by_cases hg0 : ∃ u, g u = false
      · by_cases hg1 : ∃ v, g v = true
        · have hne_f : (Finset.univ.filter fun y : BitString n ↦ f y = z).Nonempty := by
            obtain ⟨y0, hy0⟩ := hfz
            exact ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
          obtain ⟨y, hy_mem, hy_opt⟩ := Finset.exists_mem_eq_sup _ hne_f (blockSensitivityAt f)
          have hfy : f y = z := (Finset.mem_filter.mp hy_mem).2
          have hne_sf : (sensitiveFamilies f y).Nonempty :=
            ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
          obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne_sf Finset.card
          have hF : IsSensitiveFamily f y F := mem_sensitiveFamilies.mp hFmem
          obtain ⟨p0, hgp0, hp0_opt⟩ := exists_monotoneBlockSensitivityFor_eq hg0
          obtain ⟨p1, hgp1, hp1_opt⟩ := exists_monotoneBlockSensitivityFor_eq hg1
          obtain ⟨G0, hG0, hG0card⟩ := exists_isMonotoneSensitiveFamily_card_eq g p0
          obtain ⟨G1, hG1, hG1card⟩ := exists_isMonotoneSensitiveFamily_card_eq g p1
          let p : Bool → BitString m := fun b ↦ if b then p1 else p0
          let G : Bool → Finset (Block m) := fun b ↦ if b then G1 else G0
          have hp : ∀ b, g (p b) = b := fun b ↦ by cases b <;> simp [p, hgp0, hgp1]
          have hGfam : ∀ b, IsMonotoneSensitiveFamily g (p b) (G b) := fun b ↦ by
            cases b <;> simpa [p, G] using (by first | exact hG0 | exact hG1)
          set s := min (monotoneBlockSensitivityFor g false) (monotoneBlockSensitivityFor g true)
          have hs : ∀ B ∈ F, ∀ i ∈ B, s ≤ (G (y i)).card := by
            intro B _ i _
            cases hyi : y i
            · simp only [G, Bool.false_eq_true, ↓reduceIte, hG0card, hp0_opt]; exact min_le_left _ _
            · simp only [G, ↓reduceIte, hG1card, hp1_opt]; exact min_le_right _ _
          have hmain := card_mul_le_monotoneBlockSensitivityAt_blockCompose f g y hp hF hGfam hs
          have hval : blockCompose f g (packBlocks fun i ↦ p (y i)) = z := by
            rw [blockCompose_packBlocks]; simpa [hp] using hfy
          have hbs : blockSensitivityFor f z = F.card := hy_opt.trans hFcard
          rw [hbs]
          exact hmain.trans (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hval)
        · push Not at hg1
          rw [monotoneBlockSensitivityFor_eq_zero_of_forall_ne hg1, min_eq_right (Nat.zero_le _),
            mul_zero]
          exact Nat.zero_le _
      · push Not at hg0
        rw [monotoneBlockSensitivityFor_eq_zero_of_forall_ne hg0, min_eq_left (Nat.zero_le _),
          mul_zero]
        exact Nat.zero_le _
    · have hemp : (Finset.univ.filter fun y : BitString n ↦ f y = z) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact fun h ↦ hfz ⟨y, h⟩
      simp [blockSensitivityFor, hemp]

/-- For every non-monotone Boolean function `f`, `mbs(f^2) ≥ 2` (even when `mbs(f) = 1`). -/
theorem two_le_monotoneBlockSensitivity_iterComp_two {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) : 2 ≤ monotoneBlockSensitivity (iterComp f 2) := by
  obtain ⟨e, he⟩ := exists_equiv_iterComp_add f 1 1
  rw [show (2 : ℕ) = 1 + 1 from rfl, he, monotoneBlockSensitivity_reindexFun]
  have h1_0 : 1 ≤ monotoneBlockSensitivityFor (iterComp f 1) false := by
    rw [iterComp_one_eq_reindex, monotoneBlockSensitivityFor_reindexFun]
    exact one_le_monotoneBlockSensitivityFor_of_nonMonotone hf false
  have h1_1 : 1 ≤ monotoneBlockSensitivityFor (iterComp f 1) true := by
    rw [iterComp_one_eq_reindex, monotoneBlockSensitivityFor_reindexFun]
    exact one_le_monotoneBlockSensitivityFor_of_nonMonotone hf true
  have hmin : 1 ≤ min (monotoneBlockSensitivityFor (iterComp f 1) false)
      (monotoneBlockSensitivityFor (iterComp f 1) true) := le_min h1_0 h1_1
  have hbs2 : 2 ≤ blockSensitivity f := two_le_blockSensitivity_of_isNonMonotoneBool hf
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  have hbs_for : 2 ≤ blockSensitivityFor f (f x) :=
    hbs2.trans (hx.trans_le (blockSensitivityAt_le_blockSensitivityFor rfl))
  have hbs_iter : 2 ≤ blockSensitivityFor (iterComp f 1) (f x) := by
    -- `iterComp f 1` is `f` reindexed by `finCongr (pow_one n)`.
    rw [iterComp_one_eq_reindex]
    have hne : (sensitiveFamilies f x).Nonempty :=
      ⟨∅, mem_sensitiveFamilies.mpr ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
    obtain ⟨F, hFmem, hFcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
    have hF := mem_sensitiveFamilies.mp hFmem
    let e1 : Fin (n ^ 1) ≃ Fin n := finCongr (pow_one n)
    let x' : BitString (n ^ 1) := fun j ↦ x (e1 j)
    let mapEmb : Block n ↪ Block (n ^ 1) :=
      ⟨fun B ↦ B.map e1.symm.toEmbedding, fun _ _ h ↦ Finset.map_injective _ h⟩
    have hmapEmb : ∀ B : Block n, mapEmb B = B.map e1.symm.toEmbedding := fun _ ↦ rfl
    have hF' : IsSensitiveFamily (reindexFun e1 f) x' (F.map mapEmb) := by
      refine ⟨fun B hB ↦ ?_, fun A hA B hB hne ↦ ?_⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
        rw [isSensitiveBlock_reindexFun_iff, hmapEmb]
        have hx' : (fun i ↦ x' (e1.symm i)) = x := funext fun i ↦ by simp [x']
        have hm : (B₀.map e1.symm.toEmbedding).map e1.toEmbedding = B₀ := by ext i; simp
        rw [hx', hm]
        exact hF.1 B₀ hB₀
      · obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
        change Disjoint (mapEmb A₀) (mapEmb B₀)
        rw [Finset.disjoint_left]
        intro j hjA hjB
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hjA
        obtain ⟨b, hb, heq⟩ := Finset.mem_map.mp hjB
        exact Finset.disjoint_left.mp (hF.2 hA₀ hB₀ fun h ↦ hne (congrArg mapEmb h))
          ha (e1.symm.injective heq ▸ hb)
    have hfx' : reindexFun e1 f x' = f x := by
      simp [reindexFun_apply, x']
    calc 2 ≤ blockSensitivity f := hbs2
      _ = F.card := hx.trans hFcard
      _ = (F.map mapEmb).card := (Finset.card_map mapEmb).symm
      _ ≤ blockSensitivityAt (reindexFun e1 f) x' := card_le_blockSensitivityAt hF'
      _ ≤ blockSensitivityFor (reindexFun e1 f) (f x) :=
          blockSensitivityAt_le_blockSensitivityFor hfx'
  have hstep := (le_max_right _ _).trans
    (monotoneBlockSensitivityFor_blockCompose_ge_max (iterComp f 1) (iterComp f 1) (f x))
  exact (by nlinarith : 2 ≤ blockSensitivityFor (iterComp f 1) (f x) *
      min (monotoneBlockSensitivityFor (iterComp f 1) false)
        (monotoneBlockSensitivityFor (iterComp f 1) true)).trans
    (hstep.trans (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity _ _))

/-- **Corollary `lemma: fmbs monotone increasing`, part 1** (`arXiv:2406.07859`, Appendix A / B):
for non-monotone `f`, the sequence `l ↦ mbs^z(f^l)` is monotone increasing. -/
theorem monotoneBlockSensitivityFor_iterComp_mono {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (z : Bool) {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    monotoneBlockSensitivityFor (iterComp f l₁) z ≤
      monotoneBlockSensitivityFor (iterComp f l₂) z := by
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [iterComp_succ_eq_reindex, monotoneBlockSensitivityFor_reindexFun]
    exact (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity (iterComp f k) z).trans
      (monotoneBlockSensitivityFor_blockCompose_ge hf (iterComp f k) z)

/-- **Corollary `lemma: fmbs monotone increasing`, exponential lower bound**
(`arXiv:2406.07859`, Appendix B): if `f` is non-monotone and `mbs(f) ≥ 2`, then
`mbs^z(f^l) ≥ 2 ^ (l / 2)` for all `l ≥ 2` and `z ∈ {0, 1}`. -/
theorem two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (hmbs : 2 ≤ monotoneBlockSensitivity f) :
    ∀ l : ℕ, 2 ≤ l → ∀ z : Bool, 2 ^ (l / 2) ≤ monotoneBlockSensitivityFor (iterComp f l) z := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl z
    by_cases hl4 : l < 4
    · have hdiv : l / 2 = 1 := by omega
      rw [hdiv, pow_one]
      have h2 : 2 ≤ monotoneBlockSensitivityFor (iterComp f 2) z := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iterComp_succ_eq_reindex,
          monotoneBlockSensitivityFor_reindexFun]
        calc 2 ≤ monotoneBlockSensitivity f := hmbs
          _ = monotoneBlockSensitivity (iterComp f 1) := by
              rw [iterComp_one_eq_reindex, monotoneBlockSensitivity_reindexFun]
          _ ≤ monotoneBlockSensitivityFor (blockCompose f (iterComp f 1)) z :=
              monotoneBlockSensitivityFor_blockCompose_ge hf (iterComp f 1) z
      exact h2.trans (monotoneBlockSensitivityFor_iterComp_mono hf z hl)
    · have h2 : 2 ≤ monotoneBlockSensitivityFor (iterComp f 2) z := by
        simpa using ih 2 (by omega) le_rfl z
      have hprev : 2 ^ ((l - 2) / 2) ≤ monotoneBlockSensitivityFor (iterComp f (l - 2)) false :=
        ih (l - 2) (by omega) (by omega) false
      have hsum : l = 2 + (l - 2) := by omega
      obtain ⟨e, he⟩ := exists_equiv_iterComp_add f 2 (l - 2)
      have hcomp : monotoneBlockSensitivityFor (iterComp f l) z =
          monotoneBlockSensitivityFor (blockCompose (iterComp f 2) (iterComp f (l - 2))) z := by
        rw [iterComp_congr f hsum, monotoneBlockSensitivityFor_reindexFun, he,
          monotoneBlockSensitivityFor_reindexFun]
      rw [hcomp]
      have hdiv : l / 2 = 1 + (l - 2) / 2 := by omega
      rw [hdiv, pow_add, pow_one]
      exact (Nat.mul_le_mul h2 hprev).trans ((le_max_left _ _).trans
        (monotoneBlockSensitivityFor_blockCompose_ge_max _ _ z))

/-- **Corollary `lemma: fmbs monotone increasing`, divergence** (`arXiv:2406.07859`,
Appendix A / B): if `f` is non-monotone and `mbs(f) ≥ 2`, then `mbs^z(f^l) → ∞` as `l → ∞`. -/
theorem tendsto_monotoneBlockSensitivityFor_iterComp {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonMonotoneBool f) (hmbs : 2 ≤ monotoneBlockSensitivity f) (z : Bool) :
    Tendsto (fun l ↦ monotoneBlockSensitivityFor (iterComp f l) z) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨2 * M + 2, fun l hl ↦ ?_⟩
  have h1 : M ≤ l / 2 := by omega
  have h2 : M ≤ 2 ^ (l / 2) :=
    h1.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  exact h2.trans (two_pow_div_two_le_monotoneBlockSensitivityFor_iterComp hf hmbs l (by omega) z)

/-- Even without `mbs(f) ≥ 2`, every non-monotone `f` has `mbs(f^l) → ∞` (since `mbs(f^2) ≥ 2`). -/
theorem tendsto_monotoneBlockSensitivity_iterComp_of_isNonMonotoneBool {n : ℕ}
    {f : BooleanFunction n} (hf : IsNonMonotoneBool f) :
    Tendsto (fun l ↦ monotoneBlockSensitivity (iterComp f l)) atTop atTop := by
  have hf2 : IsNonMonotoneBool (iterComp f 2) := isNonMonotoneBool_iterComp hf (by omega)
  have hmbs2 : 2 ≤ monotoneBlockSensitivity (iterComp f 2) :=
    two_le_monotoneBlockSensitivity_iterComp_two hf
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp
    (tendsto_monotoneBlockSensitivityFor_iterComp hf2 hmbs2 false) M
  refine ⟨2 * K + 2, fun l hl ↦ ?_⟩
  have hq : K ≤ l / 2 := by omega
  have hstep : M ≤ monotoneBlockSensitivityFor (iterComp (iterComp f 2) (l / 2)) false :=
    hK (l / 2) hq
  obtain ⟨e, he⟩ := exists_equiv_iterComp_mul f 2 (l / 2)
  rw [he, monotoneBlockSensitivityFor_reindexFun] at hstep
  have hle : monotoneBlockSensitivityFor (iterComp f (2 * (l / 2))) false ≤
      monotoneBlockSensitivityFor (iterComp f l) false :=
    monotoneBlockSensitivityFor_iterComp_mono hf false (by omega)
  exact (hstep.trans hle).trans (monotoneBlockSensitivityFor_le_monotoneBlockSensitivity _ _)

/-! ### Theorem `HSC vs mbs and s` (Appendix B) -/

/-- **Theorem `HSC vs mbs and s`** (`arXiv:2406.07859`, Appendix B):
`MCC^z(f) ≤ mbs^z(f) · ms^{1-z}(f̃)` where `f̃(x) := f(1 - x₁, ..., 1 - x_n)`. -/
theorem monotoneCertificateFor_le_mul_monotoneSensitivityFor_comp_not {n : ℕ}
    (f : BooleanFunction n) (z : Bool) :
    monotoneCertificateFor f z ≤
      monotoneBlockSensitivityFor f z *
        monotoneSensitivityFor (fun x ↦ f fun i ↦ !x i) (!z) := by
  classical
  refine monotoneCertificateFor_le_iff.mpr fun x hfx ↦ ?_
  -- Choose a family `F` of pairwise disjoint minimal monotone-sensitive blocks of max cardinality.
  let minFams : Finset (Finset (Block n)) :=
    Finset.univ.filter fun F ↦
      (∀ B ∈ F, IsMinimalMonotoneSensitiveBlock f x B) ∧
        (F : Set (Block n)).PairwiseDisjoint id
  have hne : minFams.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image minFams Finset.card hne
  have hF := (Finset.mem_filter.mp hFmem).2
  -- Step 1: `⋃_{B ∈ F} B` is a monotone certificate for `f` at `x`.
  have hcert : IsMonotoneCertificate f x (F.biUnion id) := by
    refine ⟨fun i hi ↦ ?_, fun y hxy hy ↦ ?_⟩
    · obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
      exact (hF.1 B hB).1.1 i hiB
    · by_contra hne_fy
      let D : Block n := Finset.univ.filter fun i ↦ y i = true ∧ x i = false
      have hDmon : IsMonotoneSensitiveBlock f x D := by
        refine ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2.2, ?_⟩
        have hflip : flipBlock D x = y := by
          funext i
          cases hxi : x i <;> cases hyi : y i
          · rw [flipBlock_apply_of_notMem (by simp [D, hyi]), hxi]
          · rw [flipBlock_apply_of_mem (by simp [D, hxi, hyi]), hxi]; rfl
          · have := hxy i; rw [hxi, hyi] at this
            exact absurd this (show ¬(true ≤ false) by decide)
          · rw [flipBlock_apply_of_notMem (by simp [D, hxi]), hxi]
        rw [isSensitiveBlock_iff, hflip]
        exact hne_fy
      have hDdisj : ∀ B ∈ F, Disjoint D B := by
        intro B hB
        rw [Finset.disjoint_left]
        intro i hiD hiB
        have hyi : y i = false := hy i (Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩)
        have hyi1 : y i = true := (Finset.mem_filter.mp hiD).2.1
        exact Bool.false_ne_true (hyi.symm.trans hyi1)
      obtain ⟨C, hCD, hCmin⟩ := exists_isMinimalMonotoneSensitiveBlock_subset hDmon
      have hCdisj : ∀ B ∈ F, Disjoint C B := fun B hB ↦ Disjoint.mono_left hCD (hDdisj B hB)
      have hCnot : C ∉ F := fun hCF ↦ by
        have := hCdisj C hCF
        rw [disjoint_self, Finset.bot_eq_empty] at this
        exact hCmin.1.2.nonempty.ne_empty this
      have hF'mem : insert C F ∈ minFams := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · exact hCmin
          · exact hF.1 B hB
        · intro P hP Q hQ hPQ
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hP) with rfl | hP' <;>
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hQ) with rfl | hQ'
          · exact absurd rfl hPQ
          · exact hCdisj Q hQ'
          · exact (hCdisj P hP').symm
          · exact hF.2 hP' hQ' hPQ
      have hle := hFmax (insert C F) hF'mem
      rw [Finset.card_insert_of_notMem hCnot] at hle
      omega
  -- Step 2: Every `B ∈ F` satisfies `#B ≤ ms^{!z}(f̃)`.
  have hBcard : ∀ B ∈ F, B.card ≤ monotoneSensitivityFor (fun y ↦ f fun i ↦ !y i) (!z) := by
    intro B hB
    have hBmin := hF.1 B hB
    let u := flipBlock B x
    let u' : BitString n := fun i ↦ !u i
    have hfu' : f (fun i ↦ !u' i) = !z := by
      have hnn : (fun i ↦ !u' i) = u := funext fun i ↦ Bool.not_not _
      rw [hnn]
      have hne_u : f u ≠ z := by simpa [isSensitiveBlock_iff, u, hfx] using hBmin.1.2
      cases hval : f u <;> cases z <;> simp_all
    have hsens : ∀ j ∈ B, IsMonotoneSensitiveCoord (fun y ↦ f fun i ↦ !y i) u' j := by
      intro j hj
      have hxj : x j = false := hBmin.1.1 j hj
      have huj : u j = true := by dsimp only [u]; rw [flipBlock_apply_of_mem hj, hxj]; rfl
      have hu'j : u' j = false := by simp [u', huj]
      refine ⟨hu'j, ?_⟩
      rw [isSensitiveCoord_iff, hu'j, Bool.not_false]
      have hback : (fun i ↦ !(Function.update u' j true) i) = flipBlock (B.erase j) x := by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, Bool.not_true,
            flipBlock_apply_of_notMem (Finset.notMem_erase i B), hxj]
        · rw [Function.update_of_ne hij]
          dsimp only [u', u]
          rw [Bool.not_not]
          by_cases hiB : i ∈ B
          · rw [flipBlock_apply_of_mem hiB,
              flipBlock_apply_of_mem (Finset.mem_erase.mpr ⟨hij, hiB⟩)]
          · rw [flipBlock_apply_of_notMem hiB,
              flipBlock_apply_of_notMem (fun h ↦ hiB (Finset.mem_of_mem_erase h))]
      rw [hback]
      have herase_not : ¬IsMonotoneSensitiveBlock f x (B.erase j) :=
        hBmin.2 (B.erase j) (Finset.erase_ssubset hj)
      have herase_eq : f (flipBlock (B.erase j) x) = f x := by
        by_contra hne_e
        exact herase_not ⟨fun i hi ↦ hBmin.1.1 i (Finset.mem_of_mem_erase hi), hne_e⟩
      rw [herase_eq, hfx, hfu']
      cases z <;> decide
    exact (card_le_monotoneSensitivityAt hsens).trans
      (monotoneSensitivityAt_le_monotoneSensitivityFor hfu')
  -- Step 3: Sum over `B ∈ F`.
  have hFmbs : F.card ≤ monotoneBlockSensitivityFor f z :=
    (card_le_monotoneBlockSensitivityAt ⟨fun B hB ↦ (hF.1 B hB).1, hF.2⟩).trans
      (monotoneBlockSensitivityAt_le_monotoneBlockSensitivityFor hfx)
  calc monotoneCertificateAt f x
      ≤ (F.biUnion id).card := monotoneCertificateAt_le hcert
    _ ≤ ∑ B ∈ F, B.card := Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ F, monotoneSensitivityFor (fun y ↦ f fun i ↦ !y i) (!z) :=
        Finset.sum_le_sum hBcard
    _ = F.card * monotoneSensitivityFor (fun y ↦ f fun i ↦ !y i) (!z) := by simp
    _ ≤ monotoneBlockSensitivityFor f z *
          monotoneSensitivityFor (fun y ↦ f fun i ↦ !y i) (!z) :=
        Nat.mul_le_mul_right _ hFmbs

/-! ### Theorem `theo: mbs of composition` (Appendix B) -/

/-- For a monotone-sensitive block `W` of `f ∘ g` at `x`, the set of outer coordinates whose
`g`-output flips is a sensitive block of `f` at `y_i = g(x^i)`. -/
theorem outerFlipSet_isSensitiveBlock {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (x : BitString (n * m)) {W : Block (n * m)}
    (hW : IsSensitiveBlock (blockCompose f g) x W) :
    IsSensitiveBlock f (fun i ↦ g (unpackBlocks x i))
      (Finset.univ.filter fun i : Fin n ↦
        g (flipBlock (blockSlice W i) (unpackBlocks x i)) ≠ g (unpackBlocks x i)) := by
  let y : BitString n := fun i ↦ g (unpackBlocks x i)
  let S : Block n := Finset.univ.filter fun i : Fin n ↦
    g (flipBlock (blockSlice W i) (unpackBlocks x i)) ≠ y i
  have hflip : flipBlock S y = fun i ↦ g (unpackBlocks (flipBlock W x) i) := by
    funext i
    rw [unpackBlocks_flipBlock]
    by_cases hi : i ∈ S
    · rw [flipBlock_apply_of_mem hi]
      have hne : g (flipBlock (blockSlice W i) (unpackBlocks x i)) ≠ y i :=
        (Finset.mem_filter.mp hi).2
      cases h1 : g (flipBlock (blockSlice W i) (unpackBlocks x i)) <;>
        cases h2 : y i <;> simp_all
    · rw [flipBlock_apply_of_notMem hi]
      have heq : g (flipBlock (blockSlice W i) (unpackBlocks x i)) = y i := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact heq.symm
  rw [isSensitiveBlock_iff, hflip]
  simpa [isSensitiveBlock_iff, blockCompose_apply] using hW

/-- **Theorem `theo: mbs of composition`** (`arXiv:2406.07859`, Appendix B):
`mbs(f ∘ g) ≤ fbs(f) · mbs(g)`. -/
theorem monotoneBlockSensitivity_blockCompose_le {n m : ℕ}
    (f : BooleanFunction n) (g : BooleanFunction m) :
    (monotoneBlockSensitivity (blockCompose f g) : ℝ) ≤
      fractionalBlockSensitivity f * (monotoneBlockSensitivity g : ℝ) := by
  classical
  by_cases hg0 : monotoneBlockSensitivity g = 0
  · have hconst := (monotoneBlockSensitivity_eq_zero_iff g).mp hg0
    have hcomp_const : ∀ x y : BitString (n * m), blockCompose f g x = blockCompose f g y := by
      intro x y
      simp only [blockCompose_apply]
      congr 1; funext i; exact hconst _ _
    have hm0 : monotoneBlockSensitivity (blockCompose f g) = 0 :=
      (monotoneBlockSensitivity_eq_zero_iff _).mpr hcomp_const
    rw [hm0, hg0]; simp
  have hg_pos : (0 : ℝ) < (monotoneBlockSensitivity g : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
  obtain ⟨x, hx_opt⟩ := exists_monotoneBlockSensitivityAt_eq (blockCompose f g)
  obtain ⟨F, hF, hFcard⟩ := exists_isMonotoneSensitiveFamily_card_eq (blockCompose f g) x
  let y : BitString n := fun i ↦ g (unpackBlocks x i)
  -- Assign to each `W ∈ F` a minimal sensitive block `pickB W` of `f` at `y` inside its flip set.
  have hpick : ∀ W : Block (n * m), W ∈ F →
      ∃ B : Block n, IsMinimalSensitiveBlock f y B ∧
        ∀ i ∈ B, IsMonotoneSensitiveBlock g (unpackBlocks x i) (blockSlice W i) := by
    intro W hW
    have hS := outerFlipSet_isSensitiveBlock f g x (hF.1 W hW).2
    obtain ⟨B, hBS, hBmin⟩ := hS.exists_isMinimalSensitiveBlock_subset
    refine ⟨B, hBmin, fun i hi ↦ ?_⟩
    have hiS := (Finset.mem_filter.mp (hBS hi)).2
    refine ⟨fun j hj ↦ ?_, hiS⟩
    rw [unpackBlocks_apply]
    exact (hF.1 W hW).1 (finProdFinEquiv (i, j)) (mem_blockSlice.mp hj)
  let pickB (W : Block (n * m)) : Block n :=
    if hW : W ∈ F then (hpick W hW).choose else ∅
  let countB (B : Block n) : ℕ := (F.filter fun W ↦ pickB W = B).card
  let b : Block n → ℝ := fun B ↦ (countB B : ℝ) / (monotoneBlockSensitivity g : ℝ)
  have hcount_sum : ∑ B : Block n, countB B = F.card := by
    simpa [countB] using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ pickB
  have hcoord_le : ∀ i : Fin n,
      ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), countB B ≤
        monotoneBlockSensitivity g := by
    intro i
    -- Every `W ∈ F` with `i ∈ pickB W` yields a nonempty monotone-sensitive block `blockSlice W i`,
    -- and distinct `W`'s yield disjoint (hence distinct) slices.
    let Fi := F.filter fun W ↦ i ∈ pickB W
    have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), countB B = Fi.card := by
      simp only [countB, Fi]
      rw [← Finset.card_biUnion]
      · congr 1
        ext W
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨B, hiB, hWF, heq⟩ ↦ ⟨hWF, heq ▸ hiB⟩,
          fun ⟨hWF, hiW⟩ ↦ ⟨pickB W, hiW, hWF, rfl⟩⟩
      · intro B₁ _ B₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro W h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum_eq]
    have hslice_mon : ∀ W ∈ Fi, IsMonotoneSensitiveBlock g (unpackBlocks x i) (blockSlice W i) := by
      intro W hW
      have hWF := (Finset.mem_filter.mp hW).1
      have hiB := (Finset.mem_filter.mp hW).2
      have hspec := (hpick W hWF).choose_spec
      simp only [pickB, hWF, ↓reduceDIte] at hiB
      exact hspec.2 i hiB
    have hslice_disj : ∀ W₁ ∈ Fi, ∀ W₂ ∈ Fi, W₁ ≠ W₂ →
        Disjoint (blockSlice W₁ i) (blockSlice W₂ i) := by
      intro W₁ h1 W₂ h2 hne
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact Finset.disjoint_left.mp (hF.2 (Finset.mem_filter.mp h1).1
        (Finset.mem_filter.mp h2).1 hne) (mem_blockSlice.mp hj1) (mem_blockSlice.mp hj2)
    have hslice_inj : Set.InjOn (fun W ↦ blockSlice W i) (Fi : Set (Block (n * m))) := by
      intro W₁ h1 W₂ h2 heq
      dsimp only at heq
      by_contra hne
      have hd := hslice_disj W₁ (Finset.mem_coe.mp h1) W₂ (Finset.mem_coe.mp h2) hne
      rw [heq, disjoint_self, Finset.bot_eq_empty] at hd
      exact (hslice_mon W₂ (Finset.mem_coe.mp h2)).2.nonempty.ne_empty hd
    have hfam :
        IsMonotoneSensitiveFamily g (unpackBlocks x i) (Fi.image fun W ↦ blockSlice W i) := by
      refine ⟨fun D hD ↦ ?_, fun D₁ h1 D₂ h2 hne ↦ ?_⟩
      · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hD
        exact hslice_mon W hW
      · obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp h2
        exact hslice_disj W₁ hW₁ W₂ hW₂ fun h ↦ hne (congrArg (fun W ↦ blockSlice W i) h)
    calc Fi.card = (Fi.image fun W ↦ blockSlice W i).card :=
          (Finset.card_image_of_injOn hslice_inj).symm
      _ ≤ monotoneBlockSensitivityAt g (unpackBlocks x i) := card_le_monotoneBlockSensitivityAt hfam
      _ ≤ monotoneBlockSensitivity g := monotoneBlockSensitivityAt_le_monotoneBlockSensitivity g _
  have hb : IsFractionalBlockWeight f y b := by
    refine isFractionalBlockWeight_of_coord_le (fun B ↦ by positivity) (fun B hB ↦ ?_) (fun i ↦ ?_)
    · have hc0 : countB B = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro W hWF heq
        have hspec := (hpick W hWF).choose_spec
        simp only [pickB, hWF, ↓reduceDIte] at heq
        exact hB (heq ▸ hspec.1.1)
      simp [b, hc0]
    · simp only [b, ← Finset.sum_div]
      rw [div_le_one hg_pos]
      exact_mod_cast hcoord_le i
  have hdiv : (monotoneBlockSensitivity (blockCompose f g) : ℝ) /
      (monotoneBlockSensitivity g : ℝ) ≤ fractionalBlockSensitivity f := by
    calc (monotoneBlockSensitivity (blockCompose f g) : ℝ) / (monotoneBlockSensitivity g : ℝ)
        = (F.card : ℝ) / (monotoneBlockSensitivity g : ℝ) := by rw [← hx_opt, ← hFcard]
      _ = ∑ B : Block n, b B := by
          simp only [b, ← Finset.sum_div]
          rw [← Nat.cast_sum, hcount_sum]
      _ ≤ fractionalBlockSensitivityAt f y := sum_le_fractionalBlockSensitivityAt hb
      _ ≤ fractionalBlockSensitivity f :=
          fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f y
  exact (div_le_iff₀ hg_pos).mp hdiv

end Papers.arxiv_2406_07859
