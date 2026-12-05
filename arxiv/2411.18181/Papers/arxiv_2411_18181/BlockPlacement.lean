module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18181.BoundaryAndSaturation
public import Papers.arxiv_2411_18181.DefinabilitySpaces
public import Papers.arxiv_2411_18181.SystemicDefs

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import all Papers.arxiv_2411_18181.SystemicDefs

/-!
# Block Decomposition, Placement, and Lemma 4 (`ss`)

Formalizes the counterexamples `HBPlus` and `H0` refuting the literal statement of Lemma 4 (`ss`)
for arbitrary pointwise-closed supergroups of `shiftSubgroup`, establishes the vertical block
decomposition and `m`-indistinguishable block-placement lemmas on `ℚ ×ₗ ℤ`, and proves both the
relation-preservation form (`lemma4_ss_i_rel`, `lemma4_ss_ii_rel`) and the definability-space
automorphism form (`lemma4_ss_i`, `lemma4_ss_ii`) of Lemma 4 (`ss`) from Semenov and Soprunov
(*On a lattice of relational spaces (reducts) for the order of integers*, `arXiv:2411.18181`).

## Main declarations

- `HBPlus`, `isPointwiseClosed_HBPlus`, `shiftSubgroup_le_HBPlus`, `HBPlus_lt_autSuccQZ`,
  `exists_pos_reversesFour_in_HBPlus`: closed supergroup of `shiftSubgroup` strictly inside
  `autSuccQZ` satisfying literal `(i)` of Lemma 4 (`ss`).
- `H0`, `isPointwiseClosed_H0`, `shiftSubgroup_le_H0`, `H0_lt_autCodir1QZ`,
  `exists_neg_preservesFour_in_H0`: closed supergroup of `shiftSubgroup` strictly inside
  `autCodir1QZ` satisfying literal `(ii)` of Lemma 4 (`ss`).
- `numBlocks`, `blockRat`, `blockIdx`, `fourGroupCut`, `placeBlocks_exists_monotone`,
  `placeBlocks_exists`, `placeBlocks_single_exists`: maximal same-vertical block decomposition and
  `m`-indistinguishable placement onto 4 verticals or a single vertical.
- `lemma4_ss_i_rel`, `lemma4_ss_ii_rel`, `lemma4_ss_i`, `lemma4_ss_ii`: sharp relational and
  `autGroupSpace` forms of Lemma 4 (`ss`), plus `initSubgroup` surjectivity onto `⊤`.

## Source correspondence

- `main.tex:361-434`: Lemma 4 (`ss`) and block-placement proof.

## Formalization Notes

- Literal `Lemma 4 (ss)(i)-(ii)` (`main.tex:361-376`) fails for arbitrary pointwise-closed
  supergroups of `shiftSubgroup` (`HBPlus` and `H0` are counterexamples); it holds for
  `H`-invariant relations with finite boundary (in particular for `autGroupSpace 𝒟`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set

/-! ### 1. Systemic Characterizations and Counterexamples `HBPlus`, `H0` -/

section Counterexamples

private def liftRatQZ (π : Equiv.Perm ℚ) : Equiv.Perm (ℚ ×ₗ ℤ) where
  toFun x := qzMk (π (qzFst x)) (qzSnd x)
  invFun x := qzMk (π.symm (qzFst x)) (qzSnd x)
  left_inv x := by simp
  right_inv x := by simp

private lemma liftRatQZ_apply (π : Equiv.Perm ℚ) (x : ℚ ×ₗ ℤ) :
    liftRatQZ π x = qzMk (π (qzFst x)) (qzSnd x) := rfl

private lemma initFun_liftRatQZ (π : Equiv.Perm ℚ) (q : ℚ) :
    initFun (liftRatQZ π) q = π q := by
  simp [initFun_apply, liftRatQZ_apply]

private lemma isPositive_liftRatQZ (π : Equiv.Perm ℚ) : IsPositive (liftRatQZ π) := by
  refine ⟨fun q ↦ ⟨π q, ?_, Or.inl fun z₁ z₂ hz ↦ ?_⟩, fun q z₁ z₂ hz ↦ ?_⟩
  · ext x
    simp only [mem_image, mem_vertical_iff, liftRatQZ_apply]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simp [hw],
      fun hx ↦ ⟨qzMk q (qzSnd x), qzFst_qzMk q _, by simp [← hx]⟩⟩
  · simp [liftRatQZ_apply, qzMk_lt_iff, hz]
  · simp [liftRatQZ_apply, qzMk_lt_iff, hz]

private def negFlipQZ : Equiv.Perm (ℚ ×ₗ ℤ) where
  toFun x := qzMk (qzFst x) (-qzSnd x)
  invFun x := qzMk (qzFst x) (-qzSnd x)
  left_inv x := by simp
  right_inv x := by simp

private lemma negFlipQZ_apply (x : ℚ ×ₗ ℤ) :
    negFlipQZ x = qzMk (qzFst x) (-qzSnd x) := rfl

private lemma initFun_negFlipQZ (q : ℚ) : initFun negFlipQZ q = q := by
  simp [initFun_apply, negFlipQZ_apply]

private lemma isNegative_negFlipQZ : IsNegative negFlipQZ := by
  refine ⟨fun q ↦ ⟨q, ?_, Or.inr fun z₁ z₂ hz ↦ ?_⟩, fun q z₁ z₂ hz ↦ ?_⟩
  · ext x
    simp only [mem_image, mem_vertical_iff, negFlipQZ_apply]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simp [hw],
      fun hx ↦ ⟨qzMk q (-qzSnd x), qzFst_qzMk q _, by simp [← hx]⟩⟩
  · simp [negFlipQZ_apply, qzMk_lt_iff]; omega
  · simp [negFlipQZ_apply, qzMk_lt_iff]; omega

private lemma int_strictMono_bijective_eq {f : ℤ → ℤ} (hf : StrictMono f)
    (hsurj : Function.Surjective f) (z : ℤ) : f z = z + f 0 := by
  have hsucc : ∀ w : ℤ, f (w + 1) = f w + 1 := fun w ↦ by
    have h1 : f w + 1 ≤ f (w + 1) := by have := hf (lt_add_one w); omega
    by_contra hne
    obtain ⟨u, hu⟩ := hsurj (f w + 1)
    have hlt : f w + 1 < f (w + 1) := lt_of_le_of_ne h1 (Ne.symm hne)
    have hw1 : w < u := hf.lt_iff_lt.mp (by omega)
    have hw2 : u < w + 1 := hf.lt_iff_lt.mp (by omega)
    omega
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hsucc n, ih]; omega
  | pred n ih => have hs := hsucc (-(n : ℤ) - 1); have : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
                 rw [this, ih] at hs; omega

private lemma IsVerticalMap.image_vertical {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsVerticalMap g)
    (q : ℚ) : g '' vertical q = vertical (initFun g q) := by
  obtain ⟨b, hb⟩ := hg q
  have hmem : g (qzMk q 0) ∈ vertical b := by
    rw [← hb]; exact ⟨qzMk q 0, mem_vertical_iff.mpr (qzFst_qzMk q 0), rfl⟩
  rw [mem_vertical_iff] at hmem
  rwa [initFun_apply, hmem]

private lemma IsPositive.qzMk_apply {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsPositive g)
    (q : ℚ) (z : ℤ) :
    g (qzMk q z) = qzMk (initFun g q) (z + qzSnd (g (qzMk q 0))) := by
  let f : ℤ → ℤ := fun w ↦ qzSnd (g (qzMk q w))
  have hfst : ∀ w, qzFst (g (qzMk q w)) = initFun g q := hg.1.isVerticalMap.qzFst_apply q
  have hf_sm : StrictMono f := fun w₁ w₂ hw ↦ by
    have hlt := hg.2 q w₁ w₂ hw
    rw [qz_lt_iff, hfst w₁, hfst w₂] at hlt
    exact hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
  have hf_surj : Function.Surjective f := fun y ↦ by
    have himg : qzMk (initFun g q) y ∈ g '' vertical q := by
      rw [hg.1.isVerticalMap.image_vertical q, mem_vertical_iff, qzFst_qzMk]
    obtain ⟨x, hx, hgx⟩ := himg
    exact ⟨qzSnd x, by dsimp [f]; rw [← mem_vertical_iff.mp hx, qzMk_eta, hgx, qzSnd_qzMk]⟩
  have heq := int_strictMono_bijective_eq hf_sm hf_surj z
  rw [← qzMk_eta (g (qzMk q z)), hfst z]
  exact congrArg (qzMk (initFun g q)) heq

private lemma IsNegative.qzMk_apply {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsNegative g)
    (q : ℚ) (z : ℤ) :
    g (qzMk q z) = qzMk (initFun g q) (qzSnd (g (qzMk q 0)) - z) := by
  let f : ℤ → ℤ := fun w ↦ -qzSnd (g (qzMk q w))
  have hfst : ∀ w, qzFst (g (qzMk q w)) = initFun g q := hg.1.isVerticalMap.qzFst_apply q
  have hf_sm : StrictMono f := fun w₁ w₂ hw ↦ by
    have hlt := hg.2 q w₁ w₂ hw
    rw [qz_lt_iff, hfst w₂, hfst w₁] at hlt
    have h := hlt.elim (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ h.2)
    dsimp [f]; omega
  have hf_surj : Function.Surjective f := fun y ↦ by
    have himg : qzMk (initFun g q) (-y) ∈ g '' vertical q := by
      rw [hg.1.isVerticalMap.image_vertical q, mem_vertical_iff, qzFst_qzMk]
    obtain ⟨x, hx, hgx⟩ := himg
    exact ⟨qzSnd x, by dsimp [f]; rw [← mem_vertical_iff.mp hx, qzMk_eta, hgx, qzSnd_qzMk]; omega⟩
  have heq := int_strictMono_bijective_eq hf_sm hf_surj z
  dsimp [f] at heq
  rw [← qzMk_eta (g (qzMk q z)), hfst z]
  exact congrArg (qzMk (initFun g q)) (by omega)

private lemma vertical_image_of_step {g : Equiv.Perm (ℚ ×ₗ ℤ)}
    (hfst : ∀ a : ℚ, ∀ z : ℤ, qzFst (g (qzMk a z)) = initFun g a)
    (hinv : ∀ b : ℚ, ∀ w : ℤ, qzFst (g⁻¹ (qzMk b w)) = initFun g⁻¹ b)
    (a : ℚ) : g '' vertical a = vertical (initFun g a) := by
  ext y
  simp only [mem_image, mem_vertical_iff]
  refine ⟨by rintro ⟨x, hx, rfl⟩; conv_lhs => rw [← qzMk_eta x, hx]; exact hfst a _, fun hy ↦ ?_⟩
  refine ⟨g⁻¹ y, ?_, g.apply_symm_apply y⟩
  have h0 : g⁻¹ (qzMk (initFun g a) (qzSnd (g (qzMk a 0)))) = qzMk a 0 := by
    rw [← hfst a 0, qzMk_eta, Equiv.Perm.inv_def, g.symm_apply_apply]
  have hy' := hinv (initFun g a) (qzSnd y)
  have h0' := hinv (initFun g a) (qzSnd (g (qzMk a 0)))
  conv_lhs at hy' => rw [← hy, qzMk_eta]
  rw [h0, qzFst_qzMk] at h0'
  exact hy'.trans h0'.symm

private lemma qzFst_eq_initFun_of_step {h : Equiv.Perm (ℚ ×ₗ ℤ)} (a : ℚ)
    (hstep : ∀ w : ℤ, qzFst (h (qzMk a w)) = qzFst (h (qzMk a (w + 1)))) (z : ℤ) :
    qzFst (h (qzMk a z)) = initFun h a := by
  induction z using Int.induction_on with
  | zero => rw [initFun_apply]
  | succ n ih => exact (hstep n).symm.trans ih
  | pred n ih =>
    have hs := hstep (-(n : ℤ) - 1)
    have heq : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    rw [heq] at hs; exact hs.trans ih

private lemma qzSnd_linear_of_step {h : Equiv.Perm (ℚ ×ₗ ℤ)} (a : ℚ) (d : ℤ)
    (hstep : ∀ w : ℤ, qzSnd (h (qzMk a w)) - qzSnd (h (qzMk a (w + 1))) = d) (z : ℤ) :
    qzSnd (h (qzMk a z)) = qzSnd (h (qzMk a 0)) - d * z := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => have hs := hstep n; linarith
  | pred n ih =>
    have hs := hstep (-(n : ℤ) - 1)
    have heq : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    rw [heq] at hs; linarith

private lemma IsPositive.apply_eq {h : Equiv.Perm (ℚ ×ₗ ℤ)} (hh : IsPositive h)
    (x : ℚ ×ₗ ℤ) :
    h x = qzMk (initFun h (qzFst x)) (qzSnd x + qzSnd (h (qzMk (qzFst x) 0))) := by
  conv_lhs => rw [← qzMk_eta x, hh.qzMk_apply]

private lemma IsNegative.apply_eq {h : Equiv.Perm (ℚ ×ₗ ℤ)} (hh : IsNegative h)
    (x : ℚ ×ₗ ℤ) :
    h x = qzMk (initFun h (qzFst x)) (qzSnd (h (qzMk (qzFst x) 0)) - qzSnd x) := by
  conv_lhs => rw [← qzMk_eta x, hh.qzMk_apply]

private lemma mem_autSuccQZ_of_isPositive {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : IsPositive g) :
    g ∈ autSuccQZ := by
  have hinv : IsPositive g⁻¹ := mem_positiveSubgroup_iff.mp
    (positiveSubgroup.inv_mem (mem_positiveSubgroup_iff.mpr hg))
  have hfw : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, IsPositive h → ∀ x y : ℚ ×ₗ ℤ,
      qzFst x = qzFst y ∧ qzSnd y = qzSnd x + 1 →
      qzFst (h x) = qzFst (h y) ∧ qzSnd (h y) = qzSnd (h x) + 1 := by
    intro h hh x y ⟨hf, hs⟩
    rw [hh.apply_eq x, hh.apply_eq y, hf]
    simp only [qzFst_qzMk, qzSnd_qzMk, true_and]
    omega
  rw [mem_autSuccQZ_iff]
  exact fun x y ↦ ⟨fun hxy ↦ by simpa using hfw hinv (g x) (g y) hxy, hfw hg x y⟩

private lemma isPositive_of_mem_autSuccQZ {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : g ∈ autSuccQZ) :
    IsPositive g := by
  have hstep : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, h ∈ autSuccQZ → ∀ a : ℚ, ∀ w : ℤ,
      qzFst (h (qzMk a w)) = qzFst (h (qzMk a (w + 1))) ∧
        qzSnd (h (qzMk a (w + 1))) = qzSnd (h (qzMk a w)) + 1 := fun hh a w ↦
    (mem_autSuccQZ_iff.mp hh (qzMk a w) (qzMk a (w + 1))).mpr (by simp)
  have hfst : ∀ a z, qzFst (g (qzMk a z)) = initFun g a := fun a z ↦
    qzFst_eq_initFun_of_step a (fun w ↦ (hstep hg a w).1) z
  have hinv_fst : ∀ b w, qzFst (g⁻¹ (qzMk b w)) = initFun g⁻¹ b := fun b w ↦
    qzFst_eq_initFun_of_step b (fun u ↦ (hstep (autSuccQZ.inv_mem hg) b u).1) w
  have hsnd : ∀ a z, qzSnd (g (qzMk a z)) = qzSnd (g (qzMk a 0)) - (-1) * z := fun a z ↦
    qzSnd_linear_of_step a (-1) (fun w ↦ by have := (hstep hg a w).2; omega) z
  have himg := vertical_image_of_step hfst hinv_fst
  refine ⟨fun a ↦ ⟨initFun g a, himg a, Or.inl fun z₁ z₂ hz ↦ ?_⟩, fun a z₁ z₂ hz ↦ ?_⟩ <;>
    · rw [qz_lt_iff, hfst a z₁, hfst a z₂, hsnd a z₁, hsnd a z₂]
      exact Or.inr ⟨rfl, by omega⟩

private lemma mem_autCodir1QZ_of_isPosOrNeg {g : Equiv.Perm (ℚ ×ₗ ℤ)}
    (hg : IsPositive g ∨ IsNegative g) : g ∈ autCodir1QZ := by
  have hinv : IsPositive g⁻¹ ∨ IsNegative g⁻¹ :=
    mem_posOrNegSubgroup_iff.mp (posOrNegSubgroup.inv_mem (mem_posOrNegSubgroup_iff.mpr hg))
  have hfw : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, IsPositive h ∨ IsNegative h → ∀ x y z t : ℚ ×ₗ ℤ,
      ![x, y, z, t] ∈ codirQZSet 1 → ![h x, h y, h z, h t] ∈ codirQZSet 1 := by
    intro h hh x y z t hmem
    simp only [mem_codirQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hmem ⊢
    obtain ⟨hxy, hzt, hdiff, habs⟩ := hmem
    rcases hh with hp | hn
    · rw [hp.apply_eq x, hp.apply_eq y, hp.apply_eq z, hp.apply_eq t, hxy, hzt]
      simp only [qzFst_qzMk, qzSnd_qzMk, true_and]
      exact ⟨by omega, by omega⟩
    · rw [hn.apply_eq x, hn.apply_eq y, hn.apply_eq z, hn.apply_eq t, hxy, hzt]
      simp only [qzFst_qzMk, qzSnd_qzMk, true_and]
      exact ⟨by omega, by omega⟩
  rw [mem_autCodir1QZ_iff]
  exact fun x y z t ↦
    ⟨fun hxy ↦ by simpa using hfw hinv (g x) (g y) (g z) (g t) hxy, hfw hg x y z t⟩

private lemma isPosOrNeg_of_mem_autCodir1QZ {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hg : g ∈ autCodir1QZ) :
    IsPositive g ∨ IsNegative g := by
  let x₀ := qzMk 0 0; let x₁ := qzMk 0 1
  have h01 : ![g x₀, g x₁, g x₀, g x₁] ∈ codirQZSet 1 :=
    (mem_autCodir1QZ_iff.mp hg x₀ x₁ x₀ x₁).mpr (by simp [x₀, x₁])
  simp only [mem_codirQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  let d₀ : ℤ := qzSnd (g x₀) - qzSnd (g x₁)
  have hd₀ : d₀ = 1 ∨ d₀ = -1 := by dsimp [d₀]; omega
  have hstep : ∀ {h : Equiv.Perm (ℚ ×ₗ ℤ)}, h ∈ autCodir1QZ → ∀ a : ℚ, ∀ w : ℤ,
      qzFst (h (qzMk a w)) = qzFst (h (qzMk a (w + 1))) ∧
        qzSnd (h (qzMk a w)) - qzSnd (h (qzMk a (w + 1))) =
          qzSnd (h x₀) - qzSnd (h x₁) := fun hh a w ↦ by
    have hm := (mem_autCodir1QZ_iff.mp hh (qzMk a w) (qzMk a (w + 1)) x₀ x₁).mpr
      (by simp [x₀, x₁])
    simp only [mem_codirQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hm
    exact ⟨hm.1, hm.2.2.1⟩
  have hfst : ∀ a z, qzFst (g (qzMk a z)) = initFun g a := fun a z ↦
    qzFst_eq_initFun_of_step a (fun w ↦ (hstep hg a w).1) z
  have hinv_fst : ∀ b w, qzFst (g⁻¹ (qzMk b w)) = initFun g⁻¹ b := fun b w ↦
    qzFst_eq_initFun_of_step b (fun u ↦ (hstep (autCodir1QZ.inv_mem hg) b u).1) w
  have hsnd : ∀ a z, qzSnd (g (qzMk a z)) = qzSnd (g (qzMk a 0)) - d₀ * z := fun a z ↦
    qzSnd_linear_of_step a d₀ (fun w ↦ (hstep hg a w).2) z
  have himg := vertical_image_of_step hfst hinv_fst
  rcases hd₀ with hd | hd
  · refine Or.inr ⟨fun a ↦ ⟨initFun g a, himg a, Or.inr fun z₁ z₂ hz ↦ ?_⟩,
        fun a z₁ z₂ hz ↦ ?_⟩ <;>
      · rw [qz_lt_iff, hfst a z₂, hfst a z₁, hsnd a z₂, hsnd a z₁, hd]
        exact Or.inr ⟨rfl, by omega⟩
  · refine Or.inl ⟨fun a ↦ ⟨initFun g a, himg a, Or.inl fun z₁ z₂ hz ↦ ?_⟩,
        fun a z₁ z₂ hz ↦ ?_⟩ <;>
      · rw [qz_lt_iff, hfst a z₁, hfst a z₂, hsnd a z₁, hsnd a z₂, hd]
        exact Or.inr ⟨rfl, by omega⟩

/-- Counterexample subgroup `H_B^+` for literal `Lemma 4 (ss)(i)`: permutations in `autSuccQZ`
whose initiated action on `ℚ` preserves betweenness `B`. -/
def HBPlus : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | g ∈ autSuccQZ ∧
    ∀ a b c : ℚ, betweenRel (initFun g a) (initFun g b) (initFun g c) ↔ betweenRel a b c }
  one_mem' := ⟨autSuccQZ.one_mem, fun a b c ↦ by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨autSuccQZ.mul_mem h₁.1 h₂.1, fun a b c ↦ ?_⟩
    have hv₁ := (isPositive_of_mem_autSuccQZ h₁.1).1.isVerticalMap
    have hv₂ := (isPositive_of_mem_autSuccQZ h₂.1).1.isVerticalMap
    rw [hv₁.initFun_mul hv₂ a, hv₁.initFun_mul hv₂ b, hv₁.initFun_mul hv₂ c]
    exact (h₁.2 _ _ _).trans (h₂.2 a b c)
  inv_mem' {g} hg := by
    refine ⟨autSuccQZ.inv_mem hg.1, fun a b c ↦ ?_⟩
    let π := initPerm (isPositive_of_mem_autSuccQZ hg.1).1.isVerticalMap
    have h := (hg.2 (initFun g⁻¹ a) (initFun g⁻¹ b) (initFun g⁻¹ c)).symm
    have ha : initFun g (initFun g⁻¹ a) = a := π.apply_symm_apply a
    have hb : initFun g (initFun g⁻¹ b) = b := π.apply_symm_apply b
    have hc : initFun g (initFun g⁻¹ c) = c := π.apply_symm_apply c
    rwa [ha, hb, hc] at h

/-- Membership characterization for `HBPlus`. -/
@[simp] theorem mem_HBPlus_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ HBPlus ↔ g ∈ autSuccQZ ∧
      ∀ a b c : ℚ, betweenRel (initFun g a) (initFun g b) (initFun g c) ↔ betweenRel a b c :=
  Iff.rfl

/-- `HBPlus` is pointwise closed. -/
theorem isPointwiseClosed_HBPlus : IsPointwiseClosed HBPlus := by
  rw [isPointwiseClosed_iff_forall_finset]
  intro σ hσ
  have hsucc : σ ∈ autSuccQZ :=
    isPointwiseClosed_iff_forall_finset.mp isPointwiseClosed_autSuccQZ σ fun F ↦
      let ⟨g, hg, hEq⟩ := hσ F; ⟨g, hg.1, hEq⟩
  refine ⟨hsucc, fun a b c ↦ ?_⟩
  obtain ⟨g, hg, hEq⟩ := hσ {qzMk a 0, qzMk b 0, qzMk c 0}
  have ha : initFun g a = initFun σ a := congrArg qzFst (hEq (Finset.mem_coe.mpr (by simp)))
  have hb : initFun g b = initFun σ b := congrArg qzFst (hEq (Finset.mem_coe.mpr (by simp)))
  have hc : initFun g c = initFun σ c := congrArg qzFst (hEq (Finset.mem_coe.mpr (by simp)))
  rw [← ha, ← hb, ← hc]; exact hg.2 a b c

/-- `shiftSubgroup ≤ HBPlus`. -/
theorem shiftSubgroup_le_HBPlus : shiftSubgroup ≤ HBPlus := by
  intro g hg
  have hs := mem_shiftSubgroup_iff.mp hg
  refine ⟨mem_autSuccQZ_of_isPositive hs.1, fun a b c ↦ ?_⟩
  simp only [betweenRel_iff, hs.2.lt_iff_lt]

/-- `HBPlus` is a strict subgroup of `autSuccQZ`. -/
theorem HBPlus_lt_autSuccQZ : HBPlus < autSuccQZ := by
  refine lt_of_le_of_ne (fun _ hg ↦ hg.1) fun heq ↦ ?_
  let g := liftRatQZ (Equiv.swap 0 1)
  have hg_hb : g ∈ HBPlus := heq ▸ mem_autSuccQZ_of_isPositive (isPositive_liftRatQZ _)
  have hbtw := (hg_hb.2 0 1 2).mpr (betweenRel_iff.mpr (Or.inl ⟨zero_lt_one, one_lt_two⟩))
  simp only [g, initFun_liftRatQZ, betweenRel_iff] at hbtw
  norm_num [Equiv.swap_apply_def] at hbtw

/-- `HBPlus` contains a positive permutation reversing four rational verticals `0 < 1 < 2 < 3`,
refuting literal `Lemma 4 (ss)(i)`. -/
theorem exists_pos_reversesFour_in_HBPlus :
    ∃ g ∈ HBPlus, IsPositive g ∧ ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
      initFun g δ < initFun g γ ∧ initFun g γ < initFun g β ∧ initFun g β < initFun g α := by
  let g := liftRatQZ (Equiv.neg ℚ)
  refine ⟨g, ⟨mem_autSuccQZ_of_isPositive (isPositive_liftRatQZ _), fun a b c ↦ ?_⟩,
    isPositive_liftRatQZ _, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  · simp only [g, initFun_liftRatQZ, Equiv.neg_apply, betweenRel_iff, neg_lt_neg_iff]; tauto
  · simp only [g, initFun_liftRatQZ, Equiv.neg_apply]; norm_num

/-- Counterexample subgroup `H_0` for literal `Lemma 4 (ss)(ii)`: permutations in `autCodir1QZ`
whose initiated action on `ℚ` preserves `<`. -/
def H0 : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ)) where
  carrier := { g | g ∈ autCodir1QZ ∧ ∀ a b : ℚ, a < b → initFun g a < initFun g b }
  one_mem' := ⟨autCodir1QZ.one_mem, fun a b hab ↦ by simpa using hab⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨autCodir1QZ.mul_mem h₁.1 h₂.1, fun a b hab ↦ ?_⟩
    have hv₁ := (isPosOrNeg_of_mem_autCodir1QZ h₁.1).elim (fun h ↦ h.1.isVerticalMap)
      (fun h ↦ h.1.isVerticalMap)
    have hv₂ := (isPosOrNeg_of_mem_autCodir1QZ h₂.1).elim (fun h ↦ h.1.isVerticalMap)
      (fun h ↦ h.1.isVerticalMap)
    rw [hv₁.initFun_mul hv₂ a, hv₁.initFun_mul hv₂ b]
    exact h₁.2 _ _ (h₂.2 a b hab)
  inv_mem' {g} hg := by
    refine ⟨autCodir1QZ.inv_mem hg.1, fun a b hab ↦ ?_⟩
    have hv := (isPosOrNeg_of_mem_autCodir1QZ hg.1).elim (fun h ↦ h.1.isVerticalMap)
      (fun h ↦ h.1.isVerticalMap)
    let π := initPerm hv
    have hsm : StrictMono π := hg.2
    have ha : π (initFun g⁻¹ a) = a := π.apply_symm_apply a
    have hb : π (initFun g⁻¹ b) = b := π.apply_symm_apply b
    exact hsm.lt_iff_lt.mp (by rwa [ha, hb])

/-- Membership characterization for `H0`. -/
@[simp] theorem mem_H0_iff {g : Equiv.Perm (ℚ ×ₗ ℤ)} :
    g ∈ H0 ↔ g ∈ autCodir1QZ ∧ ∀ a b : ℚ, a < b → initFun g a < initFun g b :=
  Iff.rfl

/-- `H0` is pointwise closed. -/
theorem isPointwiseClosed_H0 : IsPointwiseClosed H0 := by
  rw [isPointwiseClosed_iff_forall_finset]
  intro σ hσ
  have hcodir : σ ∈ autCodir1QZ :=
    isPointwiseClosed_iff_forall_finset.mp isPointwiseClosed_autCodir1QZ σ fun F ↦
      let ⟨g, hg, hEq⟩ := hσ F; ⟨g, hg.1, hEq⟩
  refine ⟨hcodir, fun a b hab ↦ ?_⟩
  obtain ⟨g, hg, hEq⟩ := hσ {qzMk a 0, qzMk b 0}
  have ha : initFun g a = initFun σ a := congrArg qzFst (hEq (Finset.mem_coe.mpr (by simp)))
  have hb : initFun g b = initFun σ b := congrArg qzFst (hEq (Finset.mem_coe.mpr (by simp)))
  rw [← ha, ← hb]; exact hg.2 a b hab

/-- `shiftSubgroup ≤ H0`. -/
theorem shiftSubgroup_le_H0 : shiftSubgroup ≤ H0 := by
  intro g hg
  have hs := mem_shiftSubgroup_iff.mp hg
  exact ⟨mem_autCodir1QZ_of_isPosOrNeg (Or.inl hs.1), fun _ _ hab ↦ hs.2 hab⟩

/-- `H0` is a strict subgroup of `autCodir1QZ`. -/
theorem H0_lt_autCodir1QZ : H0 < autCodir1QZ := by
  refine lt_of_le_of_ne (fun _ hg ↦ hg.1) fun heq ↦ ?_
  let g := liftRatQZ (Equiv.neg ℚ)
  have hg_h0 : g ∈ H0 := heq ▸ mem_autCodir1QZ_of_isPosOrNeg (Or.inl (isPositive_liftRatQZ _))
  have hlt := hg_h0.2 0 1 zero_lt_one
  simp only [g, initFun_liftRatQZ, Equiv.neg_apply] at hlt
  norm_num at hlt

/-- `H0` contains a negative permutation preserving four rational verticals `0 < 1 < 2 < 3`,
refuting literal `Lemma 4 (ss)(ii)`. -/
theorem exists_neg_preservesFour_in_H0 :
    ∃ g ∈ H0, IsNegative g ∧ ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
      initFun g α < initFun g β ∧ initFun g β < initFun g γ ∧ initFun g γ < initFun g δ :=
  ⟨negFlipQZ, ⟨mem_autCodir1QZ_of_isPosOrNeg (Or.inr isNegative_negFlipQZ),
      fun a b hab ↦ by rwa [initFun_negFlipQZ, initFun_negFlipQZ]⟩,
    isNegative_negFlipQZ, 0, 1, 2, 3, by norm_num, by norm_num, by norm_num,
    by simp only [initFun_negFlipQZ]; norm_num⟩

end Counterexamples

/-! ### 2. Block Decomposition and `m`-Indistinguishable Placement -/

section BlockPlacement

/-- Number of distinct verticals (`qzFst`) appearing in a tuple `a : Fin p → ℚ ×ₗ ℤ`. -/
def numBlocks {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) : ℕ :=
  (Finset.univ.image (fun i ↦ qzFst (a i))).card

/-- Sorted enumeration of the distinct rational verticals appearing in `a`. -/
def blockRat {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) : Fin (numBlocks a) → ℚ :=
  fun k ↦ ((Finset.univ.image (fun i ↦ qzFst (a i))).orderIsoOfFin rfl k).1

/-- `blockRat a` is strictly monotone. -/
theorem blockRat_strictMono {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) : StrictMono (blockRat a) :=
  fun _ _ h ↦ ((Finset.univ.image (fun i ↦ qzFst (a i))).orderIsoOfFin rfl).strictMono h

/-- Index of the maximal same-vertical block containing `a i`. -/
def blockIdx {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) (i : Fin p) : Fin (numBlocks a) :=
  ((Finset.univ.image (fun j ↦ qzFst (a j))).orderIsoOfFin rfl).symm
    ⟨qzFst (a i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- `blockRat a (blockIdx a i)` recovers `qzFst (a i)`. -/
@[simp] theorem blockRat_blockIdx {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) (i : Fin p) :
    blockRat a (blockIdx a i) = qzFst (a i) :=
  congrArg Subtype.val
    (((Finset.univ.image (fun j ↦ qzFst (a j))).orderIsoOfFin rfl).apply_symm_apply
      ⟨qzFst (a i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Two indices belong to the same block iff their `qzFst` coordinates agree. -/
theorem blockIdx_eq_iff {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) (i j : Fin p) :
    blockIdx a i = blockIdx a j ↔ qzFst (a i) = qzFst (a j) :=
  ⟨fun h ↦ by rw [← blockRat_blockIdx a i, ← blockRat_blockIdx a j, h],
   fun h ↦ (blockRat_strictMono a).injective (by simpa [blockRat_blockIdx] using h)⟩

/-- Block order agrees strictly with horizontal `qzFst` order. -/
theorem blockIdx_lt_iff {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) (i j : Fin p) :
    blockIdx a i < blockIdx a j ↔ qzFst (a i) < qzFst (a j) := by
  rw [← (blockRat_strictMono a).lt_iff_lt, blockRat_blockIdx, blockRat_blockIdx]

/-- Every block index is inhabited by some coordinate of `a`. -/
theorem blockIdx_surjective {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ) : Function.Surjective (blockIdx a) := by
  intro b
  have hmem : blockRat a b ∈ Finset.univ.image (fun i ↦ qzFst (a i)) :=
    ((Finset.univ.image (fun i ↦ qzFst (a i))).orderIsoOfFin rfl b).2
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, (blockRat_strictMono a).injective (by rw [blockRat_blockIdx, hi])⟩

/-- Four-segment partition of `Fin r` determined by cut indices `k, l, t : ℕ`. -/
def fourGroupCut (k l t : ℕ) {r : ℕ} (b : Fin r) : Fin 4 :=
  if (b : ℕ) < k then 0 else if (b : ℕ) < l then 1 else if (b : ℕ) < t then 2 else 3

/-- `fourGroupCut k l t` is monotone in `b : Fin r`. -/
theorem fourGroupCut_monotone (k l t r : ℕ) : Monotone (fourGroupCut k l t (r := r)) := by
  intro b₁ b₂ hb
  dsimp [fourGroupCut]
  have hb' : (b₁ : ℕ) ≤ (b₂ : ℕ) := hb
  split_ifs <;> first | exact le_rfl | omega

private lemma qzIndist_of_blockPerm {p : ℕ} (m : ℕ) (u : Fin p → ℕ) (x y : Fin p → ℚ ×ₗ ℤ)
    (h_same_fst : ∀ i j, u i = u j → qzFst (x i) = qzFst (x j) ∧ qzFst (y i) = qzFst (y j))
    (h_same_diff : ∀ i j, u i = u j →
      qzSnd (x i) - qzSnd (x j) = qzSnd (y i) - qzSnd (y j))
    (h_lt : ∀ i j, u i < u j →
      x i < x j ∧ ¬ qzAbsDiff (x i) (x j) ≤ (m : ℕ) ∧
      y i < y j ∧ ¬ qzAbsDiff (y i) (y j) ≤ (m : ℕ)) :
    qzIndist m x y := by
  rw [qzIndist_iff]
  intro i j
  rcases lt_trichotomy (u i) (u j) with hij | hij | hji
  · obtain ⟨hx, hnx, hy, hny⟩ := h_lt i j hij
    exact ⟨⟨fun _ ↦ hy, fun _ ↦ hx⟩, fun hor ↦
      hor.elim (fun h ↦ absurd h hnx) (fun h ↦ absurd h hny)⟩
  · have hfx := (h_same_fst i j hij).1; have hfy := (h_same_fst i j hij).2
    have hdz := h_same_diff i j hij
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [qz_lt_iff, qz_lt_iff, hfx, hfy]
      simp only [lt_self_iff_false, true_and, false_or]; omega
    · rw [qzDiff_eq_some_iff.mpr ⟨hfx, hdz⟩, qzDiff_eq_some_iff.mpr ⟨hfy, rfl⟩]
  · obtain ⟨hx, hnx, hy, hny⟩ := h_lt j i hji
    rw [qzAbsDiff_symm (x i) (x j), qzAbsDiff_symm (y i) (y j)]
    exact ⟨⟨fun h ↦ absurd (hx.trans h) (lt_irrefl _),
        fun h ↦ absurd (hy.trans h) (lt_irrefl _)⟩,
      fun hor ↦ hor.elim (fun h ↦ absurd h hnx) (fun h ↦ absurd h hny)⟩

private def blockStep {p : ℕ} (m : ℕ) (a : Fin p → ℚ ×ₗ ℤ) : ℤ :=
  2 * ((Finset.univ.sup (fun k : Fin p ↦ Int.natAbs (qzSnd (a k))) : ℕ) : ℤ) +
    2 * (m : ℤ) + 3

private lemma blockStep_gap {p : ℕ} (m : ℕ) (a : Fin p → ℚ ×ₗ ℤ)
    (u : Fin p → Fin (numBlocks a)) {i j : Fin p} (hij : (u i : ℕ) < (u j : ℕ)) :
    (2 * m + 1 : ℤ) <
      (qzSnd (a j) + (u j : ℤ) * blockStep m a) -
        (qzSnd (a i) + (u i : ℤ) * blockStep m a) := by
  let M : ℕ := Finset.univ.sup (fun k : Fin p ↦ Int.natAbs (qzSnd (a k)))
  have hi : Int.natAbs (qzSnd (a i)) ≤ M :=
    Finset.le_sup (f := fun k : Fin p ↦ Int.natAbs (qzSnd (a k))) (Finset.mem_univ i)
  have hj : Int.natAbs (qzSnd (a j)) ≤ M :=
    Finset.le_sup (f := fun k : Fin p ↦ Int.natAbs (qzSnd (a k))) (Finset.mem_univ j)
  have hbi : (u i : ℤ) + 1 ≤ (u j : ℤ) := by omega
  have hstep_pos : 0 ≤ blockStep m a := by dsimp [blockStep]; omega
  have hmul : blockStep m a ≤ ((u j : ℤ) - (u i : ℤ)) * blockStep m a := by nlinarith
  have hstep : blockStep m a = 2 * (M : ℤ) + 2 * (m : ℤ) + 3 := rfl
  have hdif : -(2 * (M : ℤ)) ≤ qzSnd (a j) - qzSnd (a i) := by omega
  have heq : (u j : ℤ) * blockStep m a - (u i : ℤ) * blockStep m a =
      ((u j : ℤ) - (u i : ℤ)) * blockStep m a := by ring
  linarith

/-- General monotone block placement: for any monotone target-vertical assignment
`f : Fin (numBlocks a) → ℚ`, there is an `m`-indistinguishable tuple `a'` sitting on `f` with
intra-block vertical differences preserved and inter-block vertical spacing `> 2 * m + 1`. -/
theorem placeBlocks_exists_monotone {p : ℕ} (m : ℕ) (a : Fin p → ℚ ×ₗ ℤ)
    {f : Fin (numBlocks a) → ℚ} (hf : Monotone f) :
    ∃ a' : Fin p → ℚ ×ₗ ℤ, qzIndist m a a' ∧
      (∀ i : Fin p, qzFst (a' i) = f (blockIdx a i)) ∧
      (∀ i j : Fin p, blockIdx a i = blockIdx a j →
        qzSnd (a' i) - qzSnd (a' j) = qzSnd (a i) - qzSnd (a j)) ∧
      (∀ i j : Fin p, blockIdx a i < blockIdx a j →
        (2 * m + 1 : ℤ) < qzSnd (a' j) - qzSnd (a' i)) := by
  let a' : Fin p → ℚ ×ₗ ℤ :=
    fun i ↦ qzMk (f (blockIdx a i)) (qzSnd (a i) + (blockIdx a i : ℤ) * blockStep m a)
  have hgap : ∀ i j : Fin p, blockIdx a i < blockIdx a j →
      (2 * m + 1 : ℤ) < qzSnd (a' j) - qzSnd (a' i) := fun i j hij ↦ by
    simpa only [a', qzSnd_qzMk] using blockStep_gap m a (blockIdx a) hij
  refine ⟨a', qzIndist_of_blockPerm m (fun i ↦ (blockIdx a i : ℕ)) a a'
    (fun i j hij ↦ ⟨(blockIdx_eq_iff a i j).mp (Fin.ext hij), by simp [a', Fin.ext hij]⟩)
    (fun i j hij ↦ by simp [a', Fin.ext hij])
    (fun i j hij ↦ ?_), fun i ↦ qzFst_qzMk _ _,
    fun i j hij ↦ by simp [a', hij], hgap⟩
  have hbij : blockIdx a i < blockIdx a j := hij
  have ha_lt : a i < a j := qz_lt_iff.mpr (Or.inl ((blockIdx_lt_iff a i j).mp hbij))
  have ha_far : ¬ qzAbsDiff (a i) (a j) ≤ (m : ℕ) := by
    rw [qzAbsDiff_le_coe_iff]; rintro ⟨hfeq, _⟩
    exact hbij.ne ((blockIdx_eq_iff a i j).mpr hfeq)
  have hgp := hgap i j hbij
  have ha'_lt : a' i < a' j := by
    rcases eq_or_lt_of_le (hf hbij.le) with hfeq | hflt
    · rw [qz_lt_iff, qzFst_qzMk, qzFst_qzMk, hfeq]; exact Or.inr ⟨rfl, by omega⟩
    · exact qz_lt_iff.mpr (Or.inl (by simpa [a'] using hflt))
  have ha'_far : ¬ qzAbsDiff (a' i) (a' j) ≤ (m : ℕ) := by
    rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hdz⟩; omega
  exact ⟨ha_lt, ha_far, ha'_lt, ha'_far⟩

/-- Four-group block placement onto `v : Fin 4 → ℚ` (`StrictMono v`). -/
theorem placeBlocks_exists {p : ℕ} (m : ℕ) (a : Fin p → ℚ ×ₗ ℤ) (v : Fin 4 → ℚ)
    (hv : StrictMono v) (k l t : ℕ) :
    ∃ a' : Fin p → ℚ ×ₗ ℤ, qzIndist m a a' ∧
      (∀ i : Fin p, qzFst (a' i) = v (fourGroupCut k l t (blockIdx a i))) ∧
      (∀ i j : Fin p, blockIdx a i = blockIdx a j →
        qzSnd (a' i) - qzSnd (a' j) = qzSnd (a i) - qzSnd (a j)) ∧
      (∀ i j : Fin p, blockIdx a i < blockIdx a j →
        fourGroupCut k l t (blockIdx a i) = fourGroupCut k l t (blockIdx a j) →
        (2 * m + 1 : ℤ) < qzSnd (a' j) - qzSnd (a' i)) := by
  obtain ⟨a', hind, hfst, hsame, hgap⟩ :=
    placeBlocks_exists_monotone m a (hv.monotone.comp (fourGroupCut_monotone k l t (numBlocks a)))
  exact ⟨a', hind, hfst, hsame, fun i j hij _ ↦ hgap i j hij⟩

/-- Single-vertical block placement placing all blocks onto vertical `α : ℚ` with inter-block
vertical spacing `> 2 * m + 1`. -/
theorem placeBlocks_single_exists {p : ℕ} (m : ℕ) (a : Fin p → ℚ ×ₗ ℤ) (α : ℚ) :
    ∃ a' : Fin p → ℚ ×ₗ ℤ, qzIndist m a a' ∧
      (∀ i : Fin p, qzFst (a' i) = α) ∧
      (∀ i j : Fin p, blockIdx a i = blockIdx a j →
        qzSnd (a' i) - qzSnd (a' j) = qzSnd (a i) - qzSnd (a j)) ∧
      (∀ i j : Fin p, blockIdx a i < blockIdx a j →
        (2 * m + 1 : ℤ) < qzSnd (a' j) - qzSnd (a' i)) :=
  placeBlocks_exists_monotone m a (f := fun _ ↦ α) monotone_const

end BlockPlacement

/-! ### 3. Block Reversals and Sharp Lemma 4 (`ss`) -/

section Lemma4SS

private def blockRev4Val (k l t r : ℕ) (b : Fin r) : ℕ :=
  if (b : ℕ) < k then (r - k) + b
  else if (b : ℕ) < l then (r - l) + (b - k)
  else if (b : ℕ) < t then (r - t) + (b - l)
  else b - t

private lemma blockRev4Val_lt {k l t r : ℕ} (b : Fin r) : blockRev4Val k l t r b < r := by
  dsimp [blockRev4Val]; split_ifs <;> omega

private lemma blockRev4Val_lt_iff {k l t r : ℕ} (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (b₁ b₂ : Fin r) :
    blockRev4Val k l t r b₁ < blockRev4Val k l t r b₂ ↔
      fourGroupCut k l t b₂ < fourGroupCut k l t b₁ ∨
        (fourGroupCut k l t b₁ = fourGroupCut k l t b₂ ∧ b₁ < b₂) := by
  dsimp [blockRev4Val, fourGroupCut]
  have hb₁ : (b₁ : ℕ) < r := b₁.2; have hb₂ : (b₂ : ℕ) < r := b₂.2
  have hlr : l ≤ r := hlt.trans htr; have hkr : k ≤ r := hkl.trans hlr
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff,
    show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  all_goals (try simp only [lt_self_iff_false, false_or, true_and, Nat.add_lt_add_iff_left])
  all_goals omega

private noncomputable def blockRev4 (k l t r : ℕ) (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ r) :
    Equiv.Perm (Fin r) :=
  let f : Fin r → Fin r := fun b ↦ ⟨blockRev4Val k l t r b, blockRev4Val_lt b⟩
  have hinj : Function.Injective f := fun b₁ b₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases eq_or_lt_of_le (fourGroupCut_monotone k l t r h.le) with hc | hc
      · exact ((blockRev4Val_lt_iff hkl hlt htr b₁ b₂).mpr (Or.inr ⟨hc, h⟩)).ne
          (congrArg Fin.val heq)
      · exact ((blockRev4Val_lt_iff hkl hlt htr b₂ b₁).mpr (Or.inl hc)).ne
          (congrArg Fin.val heq).symm
    · rcases eq_or_lt_of_le (fourGroupCut_monotone k l t r h.le) with hc | hc
      · exact ((blockRev4Val_lt_iff hkl hlt htr b₂ b₁).mpr (Or.inr ⟨hc, h⟩)).ne
          (congrArg Fin.val heq).symm
      · exact ((blockRev4Val_lt_iff hkl hlt htr b₁ b₂).mpr (Or.inl hc)).ne
          (congrArg Fin.val heq)
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)

private lemma blockRev4_lt_iff {k l t r : ℕ} (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ r)
    (b₁ b₂ : Fin r) :
    blockRev4 k l t r hkl hlt htr b₁ < blockRev4 k l t r hkl hlt htr b₂ ↔
      fourGroupCut k l t b₂ < fourGroupCut k l t b₁ ∨
        (fourGroupCut k l t b₁ = fourGroupCut k l t b₂ ∧ b₁ < b₂) :=
  blockRev4Val_lt_iff hkl hlt htr b₁ b₂

private lemma perm_eq_top_of_blockRev4 {r : ℕ} (K : Subgroup (Equiv.Perm (Fin r)))
    (hK : ∀ k l t (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ r),
      blockRev4 k l t r hkl hlt htr ∈ K) :
    K = ⊤ := by
  by_cases hr : r < 2
  · refine eq_top_iff.mpr fun σ _ ↦ ?_
    have : Subsingleton (Fin r) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [Subsingleton.elim σ 1]; exact K.one_mem
  · push Not at hr
    let rot := blockRev4 (r - 1) (r - 1) (r - 1) r le_rfl le_rfl (Nat.sub_le r 1)
    have hrotK : rot ∈ K := hK (r - 1) (r - 1) (r - 1) le_rfl le_rfl (Nat.sub_le r 1)
    have hrot_apply : ∀ i : ℕ, ∀ _ : i < r - 1,
        rot ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := fun i hi ↦ by
      ext; change blockRev4Val (r - 1) (r - 1) (r - 1) r ⟨i, by omega⟩ = i + 1
      dsimp [blockRev4Val]; split_ifs; omega
    have hrot_pow : ∀ k i : ℕ, ∀ hki : k + i < r,
        (rot ^ k) ⟨i, by omega⟩ = ⟨k + i, hki⟩ := fun k ↦ by
      induction k with
      | zero => intro i _; ext; simp
      | succ k ih =>
        intro i hk
        rw [pow_succ', Equiv.Perm.mul_apply, ih i (by omega), hrot_apply (k + i) (by omega)]
        ext; simp; omega
    let s₁ := blockRev4 0 1 2 r (by omega) (by omega) hr
    let s₂ := blockRev4 (r - 2) (r - 2) (r - 2) r le_rfl le_rfl (Nat.sub_le r 2)
    have hsw01 : Equiv.swap (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ = s₂ * s₁ := by
      ext i; rw [Equiv.Perm.mul_apply]
      change _ = blockRev4Val (r - 2) (r - 2) (r - 2) r
        ⟨blockRev4Val 0 1 2 r i, blockRev4Val_lt i⟩
      dsimp [blockRev4Val]; simp only [Equiv.swap_apply_def]
      have hi : (i : ℕ) < r := i.2
      split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    have hsw01K : Equiv.swap (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ ∈ K :=
      hsw01 ▸ K.mul_mem (hK (r - 2) (r - 2) (r - 2) le_rfl le_rfl (Nat.sub_le r 2))
        (hK 0 1 2 (by omega) (by omega) hr)
    have hadj : ∀ k : ℕ, ∀ hk : k + 1 < r,
        Equiv.swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩ ∈ K := fun k hk ↦ by
      have hconj : (rot ^ k) * Equiv.swap (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ * (rot ^ k)⁻¹ =
          Equiv.swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩ := by
        have h0 : (rot ^ k) ⟨0, by omega⟩ = ⟨k, by omega⟩ :=
          (hrot_pow k 0 (by omega)).trans (Fin.ext (Nat.add_zero k))
        have h1 := hrot_pow k 1 hk
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
        by_cases hx0 : (rot ^ k).symm x = ⟨0, by omega⟩
        · have hxk : x = ⟨k, by omega⟩ := ((Equiv.symm_apply_eq _).mp hx0).trans h0
          rw [hx0, ite_eq_left rfl, h1, hxk, ite_eq_left rfl]
        · by_cases hx1 : (rot ^ k).symm x = ⟨1, by omega⟩
          · have hxk1 : x = ⟨k + 1, hk⟩ := ((Equiv.symm_apply_eq _).mp hx1).trans h1
            have hne : (⟨k + 1, hk⟩ : Fin r) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]
            rw [ite_eq_right hx0, hx1, ite_eq_left rfl, h0, hxk1,
              ite_eq_right hne, ite_eq_left rfl]
          · have hne0 : x ≠ ⟨k, by omega⟩ :=
              fun h ↦ hx0 ((Equiv.symm_apply_eq _).mpr (h.trans h0.symm))
            have hne1 : x ≠ ⟨k + 1, hk⟩ :=
              fun h ↦ hx1 ((Equiv.symm_apply_eq _).mpr (h.trans h1.symm))
            rw [ite_eq_right hx0, ite_eq_right hx1, Equiv.apply_symm_apply,
              ite_eq_right hne0, ite_eq_right hne1]
      rw [← hconj]
      exact K.mul_mem (K.mul_mem (K.pow_mem hrotK k) hsw01K) (K.inv_mem (K.pow_mem hrotK k))
    have hswap_lt : ∀ d i : ℕ, ∀ hid : i + d + 1 < r,
        Equiv.swap (⟨i, by omega⟩ : Fin r) ⟨i + d + 1, hid⟩ ∈ K := fun d ↦ by
      induction d with
      | zero => intro i hid; exact hadj i hid
      | succ d ih =>
        intro i hid
        have h1 := ih i (by omega)
        let a₀ : Fin r := ⟨i, by omega⟩
        let a₁ : Fin r := ⟨i + d + 1, by omega⟩
        let a₂ : Fin r := ⟨i + (d + 1) + 1, hid⟩
        have h2 : Equiv.swap a₁ a₂ ∈ K := by convert hadj (i + d + 1) hid using 2
        have h01 : a₀ ≠ a₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [a₀, a₁] at this; omega
        have h02 : a₀ ≠ a₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [a₀, a₂] at this; omega
        have h12 : a₁ ≠ a₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [a₁, a₂] at this; omega
        have hconj : Equiv.swap a₁ a₂ * Equiv.swap a₀ a₁ * Equiv.swap a₁ a₂ =
            Equiv.swap a₀ a₂ := by
          ext x
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
          by_cases hx0 : x = a₀
          · subst hx0
            rw [ite_eq_right h01, ite_eq_right h02, ite_eq_left rfl, ite_eq_left rfl,
              ite_eq_left rfl]
          · by_cases hx1 : x = a₁
            · subst hx1
              rw [ite_eq_left rfl, ite_eq_right h02.symm, ite_eq_right h12.symm,
                ite_eq_right h12.symm, ite_eq_left rfl, ite_eq_right h01.symm, ite_eq_right h12]
            · by_cases hx2 : x = a₂
              · subst hx2
                rw [ite_eq_right h12.symm, ite_eq_left rfl, ite_eq_right h01.symm,
                  ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02, ite_eq_right h02.symm,
                  ite_eq_left rfl]
              · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx0, ite_eq_right hx1,
                  ite_eq_right hx1, ite_eq_right hx2, ite_eq_right hx0, ite_eq_right hx2]
        rw [← hconj]; exact K.mul_mem (K.mul_mem h2 h1) h2
    have hswap_all : ∀ x y : Fin r, Equiv.swap x y ∈ K := fun x y ↦ by
      rcases lt_trichotomy (x : ℕ) (y : ℕ) with h | h | h
      · have heq := hswap_lt (y - x - 1) x (by omega)
        convert heq using 2; ext; simp; omega
      · rw [Fin.ext h, Equiv.swap_self]; exact K.one_mem
      · have heq := hswap_lt (x - y - 1) y (by omega)
        rw [Equiv.swap_comm]; convert heq using 2; ext; simp; omega
    have hclos : Subgroup.closure { s : Equiv.Perm (Fin r) | s.IsSwap } ≤ K := by
      rw [Subgroup.closure_le]; rintro s ⟨x, y, _, rfl⟩; exact hswap_all x y
    rw [Equiv.Perm.closure_isSwap] at hclos
    exact eq_top_iff.mpr (hclos.trans' le_rfl)

private noncomputable def sortRatPerm {r : ℕ} (f : Fin r → ℚ) (hf : Function.Injective f) :
    Equiv.Perm (Fin r) :=
  let s : Finset ℚ := Finset.univ.image f
  have hs : s.card = r :=
    (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin r)
  let iso : Fin r ≃o s := s.orderIsoOfFin hs
  let toFun : Fin r → Fin r := fun b ↦
    iso.symm ⟨f b, Finset.mem_image_of_mem f (Finset.mem_univ b)⟩
  have hinj : Function.Injective toFun := fun _ _ heq ↦
    hf (congrArg Subtype.val (iso.symm.injective heq))
  Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)

private lemma sortRatPerm_lt_iff {r : ℕ} {f : Fin r → ℚ} (hf : Function.Injective f)
    (b₁ b₂ : Fin r) : sortRatPerm f hf b₁ < sortRatPerm f hf b₂ ↔ f b₁ < f b₂ := by
  let s : Finset ℚ := Finset.univ.image f
  have hs : s.card = r :=
    (Finset.card_image_of_injective Finset.univ hf).trans (Finset.card_fin r)
  let iso : Fin r ≃o s := s.orderIsoOfFin hs
  change iso.symm ⟨f b₁, _⟩ < iso.symm ⟨f b₂, _⟩ ↔ f b₁ < f b₂
  rw [iso.symm.lt_iff_lt]; rfl

private def permuteBlocks {p : ℕ} (a : Fin p → ℚ ×ₗ ℤ)
    (σ : Equiv.Perm (Fin (numBlocks a))) : Fin p → ℚ ×ₗ ℤ :=
  fun i ↦ qzMk ((σ (blockIdx a i) : ℕ) : ℚ) (qzSnd (a i))

private lemma exists_shift_strictMono_rat_map {p : ℕ} (x y : Fin p → ℚ ×ₗ ℤ)
    (hord : ∀ i j : Fin p, qzFst (x i) < qzFst (x j) → qzFst (y i) < qzFst (y j))
    (hsame : ∀ i j : Fin p, qzFst (x i) = qzFst (x j) → qzFst (y i) = qzFst (y j))
    (hsnd : ∀ i : Fin p, qzSnd (y i) = qzSnd (x i)) :
    ∃ s ∈ shiftSubgroup, ∀ i : Fin p, s (x i) = y i := by
  classical
  let S : Finset ℚ := Finset.univ.image (fun i ↦ qzFst (x i))
  let f : ℚ → ℚ := fun q ↦ if hq : ∃ i, qzFst (x i) = q then qzFst (y hq.choose) else q
  have hf_eq : ∀ i : Fin p, f (qzFst (x i)) = qzFst (y i) := fun i ↦ by
    dsimp [f]; split_ifs with hq
    · exact hsame hq.choose i hq.choose_spec
    · exact absurd ⟨i, rfl⟩ hq
  have hf : ∀ u ∈ S, ∀ v ∈ S, u < v → f u < f v := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hf_eq i, hf_eq j]; exact hord i j huv
  obtain ⟨π, hπ⟩ := exists_orderIso_rat_of_strictMonoOn_finset S.card S rfl f hf
  refine ⟨liftRatQZ π.toEquiv, mem_shiftSubgroup_iff.mpr
    ⟨isPositive_liftRatQZ π.toEquiv, fun u v huv ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [initFun_liftRatQZ, initFun_liftRatQZ]; exact π.strictMono huv
  · have hpi : π (qzFst (x i)) = qzFst (y i) :=
      (hπ (qzFst (x i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (hf_eq i)
    rw [liftRatQZ_apply]
    change qzMk (π (qzFst (x i))) (qzSnd (x i)) = y i
    rw [hpi, ← hsnd i, qzMk_eta]

private lemma qzIndist_permuteBlocks_place {p m : ℕ} (a : Fin p → ℚ ×ₗ ℤ)
    (τ : Equiv.Perm (Fin (numBlocks a))) {f : Fin (numBlocks a) → ℚ} (hf : Monotone f) :
    qzIndist m (permuteBlocks a τ)
      (fun i ↦ qzMk (f (τ (blockIdx a i)))
        (qzSnd (a i) + (τ (blockIdx a i) : ℤ) * blockStep m a)) := by
  let u : Fin p → Fin (numBlocks a) := fun i ↦ τ (blockIdx a i)
  refine qzIndist_of_blockPerm m (fun i ↦ (u i : ℕ)) (permuteBlocks a τ) _
    (fun i j hij ↦ ⟨by simp [permuteBlocks, u, hij], by simp [u, Fin.ext hij]⟩)
    (fun i j hij ↦ by simp [permuteBlocks, u, Fin.ext hij])
    (fun i j hij ↦ ?_)
  have hlt_a : permuteBlocks a τ i < permuteBlocks a τ j :=
    qz_lt_iff.mpr (Or.inl (by
      simpa [permuteBlocks, u] using
        Nat.cast_lt (α := ℚ).mpr (show (u i : ℕ) < (u j : ℕ) from hij)))
  have hfar_a : ¬ qzAbsDiff (permuteBlocks a τ i) (permuteBlocks a τ j) ≤ (m : ℕ) := by
    rw [qzAbsDiff_le_coe_iff]; rintro ⟨hfeq, _⟩
    simp only [permuteBlocks, qzFst_qzMk, Nat.cast_inj] at hfeq; exact hij.ne hfeq
  have hgp := blockStep_gap m a u hij
  have hmono := hf (Fin.le_def.mpr (Nat.le_of_lt hij))
  have hx_lt : qzMk (f (u i)) (qzSnd (a i) + (u i : ℤ) * blockStep m a) <
      qzMk (f (u j)) (qzSnd (a j) + (u j : ℤ) * blockStep m a) := by
    rcases eq_or_lt_of_le hmono with hfeq | hflt
    · rw [qzMk_lt_iff]; exact Or.inr ⟨hfeq, by omega⟩
    · exact qzMk_lt_iff.mpr (Or.inl hflt)
  have hx_far : ¬ qzAbsDiff (qzMk (f (u i)) (qzSnd (a i) + (u i : ℤ) * blockStep m a))
      (qzMk (f (u j)) (qzSnd (a j) + (u j : ℤ) * blockStep m a)) ≤ (m : ℕ) := by
    rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hdz⟩
    simp only [qzSnd_qzMk] at hdz; omega
  exact ⟨hlt_a, hfar_a, hx_lt, hx_far⟩

private lemma qzIndist_out_permuteBlocks {p m : ℕ} (a : Fin p → ℚ ×ₗ ℤ)
    (τ σ : Equiv.Perm (Fin (numBlocks a))) (x : Fin p → ℚ ×ₗ ℤ)
    (hsame_fst : ∀ i j, σ (τ (blockIdx a i)) = σ (τ (blockIdx a j)) → qzFst (x i) = qzFst (x j))
    (hsame_diff : ∀ i j, σ (τ (blockIdx a i)) = σ (τ (blockIdx a j)) →
      qzSnd (x i) - qzSnd (x j) = qzSnd (a i) - qzSnd (a j))
    (h_lt : ∀ i j, (σ (τ (blockIdx a i)) : ℕ) < (σ (τ (blockIdx a j)) : ℕ) →
      x i < x j ∧ ¬ qzAbsDiff (x i) (x j) ≤ (m : ℕ)) :
    qzIndist m x (permuteBlocks a (σ * τ)) := by
  refine qzIndist_of_blockPerm m (fun i ↦ (σ (τ (blockIdx a i)) : ℕ)) x
    (permuteBlocks a (σ * τ))
    (fun i j hij ↦ ⟨hsame_fst i j (Fin.ext hij), by simp [permuteBlocks, hij]⟩)
    (fun i j hij ↦ by simp [permuteBlocks, hsame_diff i j (Fin.ext hij), Fin.ext hij])
    (fun i j hij ↦ ?_)
  have hb_lt : permuteBlocks a (σ * τ) i < permuteBlocks a (σ * τ) j :=
    qz_lt_iff.mpr (Or.inl (by
      simpa [permuteBlocks, Equiv.Perm.mul_apply] using
        Nat.cast_lt (α := ℚ).mpr (show (σ (τ (blockIdx a i)) : ℕ) < _ from hij)))
  have hb_far : ¬ qzAbsDiff (permuteBlocks a (σ * τ) i)
      (permuteBlocks a (σ * τ) j) ≤ (m : ℕ) := by
    rw [qzAbsDiff_le_coe_iff]; rintro ⟨hfeq, _⟩
    simp only [permuteBlocks, Equiv.Perm.mul_apply, qzFst_qzMk, Nat.cast_inj] at hfeq
    exact hij.ne hfeq
  exact ⟨(h_lt i j hij).1, (h_lt i j hij).2, hb_lt, hb_far⟩

private lemma permuteBlocks_blockRev4_i {p m : ℕ} {R : Set (Fin p → ℚ ×ₗ ℤ)}
    (hR : IsBoundary R m) {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hgR : preservesRel R g)
    (hgPos : IsPositive g) {v : Fin 4 → ℚ} (hv : StrictMono v)
    (hgv : ∀ u₁ u₂ : Fin 4, u₁ < u₂ → initFun g (v u₂) < initFun g (v u₁))
    (a : Fin p → ℚ ×ₗ ℤ) (τ : Equiv.Perm (Fin (numBlocks a)))
    (k l t : ℕ) (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ numBlocks a) :
    permuteBlocks a τ ∈ R ↔
      permuteBlocks a (blockRev4 k l t (numBlocks a) hkl hlt htr * τ) ∈ R := by
  let r := numBlocks a
  let u : Fin p → Fin r := fun i ↦ τ (blockIdx a i)
  let x₁ : Fin p → ℚ ×ₗ ℤ :=
    fun i ↦ qzMk (v (fourGroupCut k l t (u i))) (qzSnd (a i) + (u i : ℤ) * blockStep m a)
  have hind₁ : qzIndist m (permuteBlocks a τ) x₁ :=
    qzIndist_permuteBlocks_place (m := m) a τ (hv.monotone.comp (fourGroupCut_monotone k l t r))
  let σ := blockRev4 k l t r hkl hlt htr
  have hx₂_eq : ∀ i : Fin p, g (x₁ i) = qzMk (initFun g (v (fourGroupCut k l t (u i))))
      (qzSnd (a i) + (u i : ℤ) * blockStep m a +
        qzSnd (g (qzMk (v (fourGroupCut k l t (u i))) 0))) :=
    fun i ↦ by dsimp [x₁]; rw [hgPos.qzMk_apply]
  have hind₂ : qzIndist m (g ∘ x₁) (permuteBlocks a (σ * τ)) := by
    refine qzIndist_out_permuteBlocks a τ σ (g ∘ x₁)
      (fun i j hij ↦ by
        have hueq : u i = u j := σ.injective hij
        change qzFst (g (x₁ i)) = qzFst (g (x₁ j))
        rw [hx₂_eq i, hx₂_eq j]; simp [hueq])
      (fun i j hij ↦ by
        have hueq : u i = u j := σ.injective hij
        change qzSnd (g (x₁ i)) - qzSnd (g (x₁ j)) = _
        rw [hx₂_eq i, hx₂_eq j]; simp only [qzSnd_qzMk, hueq]; ring)
      (fun i j hij ↦ ?_)
    have hrev := (blockRev4_lt_iff hkl hlt htr (u i) (u j)).mp hij
    change g (x₁ i) < g (x₁ j) ∧ ¬ qzAbsDiff (g (x₁ i)) (g (x₁ j)) ≤ (m : ℕ)
    rw [hx₂_eq i, hx₂_eq j]
    rcases hrev with hcut | ⟨hcut_eq, hu_lt⟩
    · have hflt := hgv _ _ hcut
      refine ⟨qzMk_lt_iff.mpr (Or.inl hflt), ?_⟩
      rw [qzAbsDiff_le_coe_iff]; rintro ⟨hfeq, _⟩
      simp only [qzFst_qzMk] at hfeq; exact hflt.ne hfeq
    · have hgp := blockStep_gap m a u hu_lt
      refine ⟨qzMk_lt_iff.mpr (Or.inr ⟨by rw [hcut_eq], by rw [hcut_eq]; omega⟩), ?_⟩
      rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hdz⟩
      simp only [qzSnd_qzMk, hcut_eq] at hdz; omega
  exact (isBoundary_iff.mp hR _ _ hind₁).trans
    ((preservesRel_iff.mp hgR x₁).symm.trans (isBoundary_iff.mp hR _ _ hind₂))

private lemma permuteBlocks_blockRev4_ii {p m : ℕ} {R : Set (Fin p → ℚ ×ₗ ℤ)}
    (hR : IsBoundary R m) {g : Equiv.Perm (ℚ ×ₗ ℤ)} (hgR : preservesRel R g)
    (hgNeg : IsNegative g) {v : Fin 4 → ℚ} (hv : StrictMono v)
    (hgv : ∀ u₁ u₂ : Fin 4, u₁ < u₂ → initFun g (v u₁) < initFun g (v u₂))
    (a : Fin p → ℚ ×ₗ ℤ) (τ : Equiv.Perm (Fin (numBlocks a)))
    (k l t : ℕ) (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ numBlocks a) :
    permuteBlocks a τ ∈ R ↔
      permuteBlocks a (blockRev4 k l t (numBlocks a) hkl hlt htr * τ) ∈ R := by
  let r := numBlocks a
  let u : Fin p → Fin r := fun i ↦ τ (blockIdx a i)
  let x₁ : Fin p → ℚ ×ₗ ℤ := fun i ↦ qzMk (v 0) (qzSnd (a i) + (u i : ℤ) * blockStep m a)
  have hind₁ : qzIndist m (permuteBlocks a τ) x₁ :=
    qzIndist_permuteBlocks_place (m := m) a τ (f := fun _ ↦ v 0) monotone_const
  let x₂ : Fin p → ℚ ×ₗ ℤ := g ∘ x₁
  have hx₂_eq : ∀ i : Fin p,
      x₂ i = qzMk (initFun g (v 0))
        (qzSnd (g (qzMk (v 0) 0)) - (qzSnd (a i) + (u i : ℤ) * blockStep m a)) := fun i ↦ by
    change g (x₁ i) = _; dsimp [x₁]; exact hgNeg.qzMk_apply (v 0) _
  let revCut : Fin r → Fin 4 := fun b ↦ ⟨3 - (fourGroupCut k l t b : ℕ), by omega⟩
  have hrevCut_anti : Antitone revCut := fun b₁ b₂ hb ↦ by
    have hm : (fourGroupCut k l t b₁ : ℕ) ≤ (fourGroupCut k l t b₂ : ℕ) :=
      fourGroupCut_monotone k l t r hb
    change (3 - (fourGroupCut k l t b₂ : ℕ)) ≤ (3 - (fourGroupCut k l t b₁ : ℕ)); omega
  let x₂' : Fin p → ℚ ×ₗ ℤ := fun i ↦ qzMk (v (revCut (u i))) (qzSnd (x₂ i))
  have hind₂ : qzIndist m x₂ x₂' := by
    refine qzIndist_of_blockPerm m (fun i ↦ r - 1 - (u i : ℕ)) x₂ x₂'
      (fun i j hij ↦ by
        have hui : (u i : ℕ) < r := (u i).2; have huj : (u j : ℕ) < r := (u j).2
        exact ⟨by simp [hx₂_eq], by simp [x₂', Fin.ext (by omega : (u i : ℕ) = u j)]⟩)
      (fun i j _ ↦ by simp [x₂'])
      (fun i j hij ↦ ?_)
    have hui : (u i : ℕ) < r := (u i).2; have huj : (u j : ℕ) < r := (u j).2
    have huji : (u j : ℕ) < (u i : ℕ) := by omega
    have hgp := blockStep_gap m a u huji
    have hx₂_lt : x₂ i < x₂ j := by
      rw [hx₂_eq i, hx₂_eq j, qzMk_lt_iff]; exact Or.inr ⟨rfl, by omega⟩
    have hx₂_far : ¬ qzAbsDiff (x₂ i) (x₂ j) ≤ (m : ℕ) := by
      rw [qzAbsDiff_le_coe_iff, hx₂_eq i, hx₂_eq j]; rintro ⟨_, hdz⟩
      simp only [qzSnd_qzMk] at hdz; omega
    have hmono := hv.monotone (hrevCut_anti (Fin.le_def.mpr huji.le))
    have hx₂'_lt : x₂' i < x₂' j := by
      rcases eq_or_lt_of_le hmono with hfeq | hflt
      · dsimp only [x₂']; rw [qzMk_lt_iff, hfeq, hx₂_eq i, hx₂_eq j, qzSnd_qzMk, qzSnd_qzMk]
        exact Or.inr ⟨rfl, by omega⟩
      · exact qzMk_lt_iff.mpr (Or.inl hflt)
    have hx₂'_far : ¬ qzAbsDiff (x₂' i) (x₂' j) ≤ (m : ℕ) := by
      rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hdz⟩
      simp only [x₂', hx₂_eq i, hx₂_eq j, qzSnd_qzMk] at hdz; omega
    exact ⟨hx₂_lt, hx₂_far, hx₂'_lt, hx₂'_far⟩
  let σ := blockRev4 k l t r hkl hlt htr
  have hx₃_eq : ∀ i : Fin p, g (x₂' i) = qzMk (initFun g (v (revCut (u i))))
      (qzSnd (g (qzMk (v (revCut (u i))) 0)) - qzSnd (g (qzMk (v 0) 0)) +
        (qzSnd (a i) + (u i : ℤ) * blockStep m a)) := fun i ↦ by
    dsimp [x₂']; rw [hgNeg.qzMk_apply, hx₂_eq i, qzSnd_qzMk, qzMk_inj]
    exact ⟨rfl, by ring⟩
  have hind₃ : qzIndist m (g ∘ x₂') (permuteBlocks a (σ * τ)) := by
    refine qzIndist_out_permuteBlocks a τ σ (g ∘ x₂')
      (fun i j hij ↦ by
        have hueq : u i = u j := σ.injective hij
        change qzFst (g (x₂' i)) = qzFst (g (x₂' j))
        rw [hx₃_eq i, hx₃_eq j]; simp [hueq])
      (fun i j hij ↦ by
        have hueq : u i = u j := σ.injective hij
        change qzSnd (g (x₂' i)) - qzSnd (g (x₂' j)) = _
        rw [hx₃_eq i, hx₃_eq j]; simp only [qzSnd_qzMk, hueq]; ring)
      (fun i j hij ↦ ?_)
    have hrev := (blockRev4_lt_iff hkl hlt htr (u i) (u j)).mp hij
    change g (x₂' i) < g (x₂' j) ∧ ¬ qzAbsDiff (g (x₂' i)) (g (x₂' j)) ≤ (m : ℕ)
    rw [hx₃_eq i, hx₃_eq j]
    rcases hrev with hcut | ⟨hcut_eq, hu_lt⟩
    · have hrc : revCut (u i) < revCut (u j) := by
        simp only [revCut, Fin.lt_def] at hcut ⊢; omega
      have hflt := hgv _ _ hrc
      refine ⟨qzMk_lt_iff.mpr (Or.inl hflt), ?_⟩
      rw [qzAbsDiff_le_coe_iff]; rintro ⟨hfeq, _⟩
      simp only [qzFst_qzMk] at hfeq; exact hflt.ne hfeq
    · have hgp := blockStep_gap m a u hu_lt
      have hrceq : revCut (u i) = revCut (u j) := by ext; simp [revCut, hcut_eq]
      refine ⟨qzMk_lt_iff.mpr (Or.inr ⟨by rw [hrceq], by rw [hrceq]; omega⟩), ?_⟩
      rw [qzAbsDiff_le_coe_iff]; rintro ⟨_, hdz⟩
      simp only [qzSnd_qzMk, hrceq] at hdz; omega
  exact (isBoundary_iff.mp hR _ _ hind₁).trans
    ((preservesRel_iff.mp hgR x₁).symm.trans
      ((isBoundary_iff.mp hR _ _ hind₂).trans
        ((preservesRel_iff.mp hgR x₂').symm.trans (isBoundary_iff.mp hR _ _ hind₃))))

private lemma preservesRel_positive_of_blockRev4 {p : ℕ} {R : Set (Fin p → ℚ ×ₗ ℤ)}
    {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))} (hshift : shiftSubgroup ≤ H)
    (hH : ∀ g ∈ H, preservesRel R g)
    (hrev4 : ∀ a : Fin p → ℚ ×ₗ ℤ, ∀ τ : Equiv.Perm (Fin (numBlocks a)),
      ∀ k l t (hkl : k ≤ l) (hlt : l ≤ t) (htr : t ≤ numBlocks a),
        permuteBlocks a τ ∈ R ↔
          permuteBlocks a (blockRev4 k l t (numBlocks a) hkl hlt htr * τ) ∈ R) :
    ∀ h ∈ positiveSubgroup, preservesRel R h := by
  intro h hh
  have hhPos := mem_positiveSubgroup_iff.mp hh
  rw [preservesRel_iff]
  intro a
  let r := numBlocks a; let πh := initPerm hhPos.1.isVerticalMap
  let f : Fin r → ℚ := fun b ↦ πh (blockRat a b)
  have hf_inj : Function.Injective f := πh.injective.comp (blockRat_strictMono a).injective
  let σ := sortRatPerm f hf_inj
  let K : Subgroup (Equiv.Perm (Fin r)) :=
    { carrier := { π | ∀ τ : Equiv.Perm (Fin r),
        permuteBlocks a (π * τ) ∈ R ↔ permuteBlocks a τ ∈ R }
      one_mem' := fun τ ↦ by simp
      mul_mem' := fun {π₁ π₂} h₁ h₂ τ ↦ by rw [mul_assoc]; exact (h₁ (π₂ * τ)).trans (h₂ τ)
      inv_mem' := fun {π} hπ τ ↦ by have h := hπ (π⁻¹ * τ); simpa using h.symm }
  have hK : K = ⊤ := perm_eq_top_of_blockRev4 K fun k l t hkl hlt htr τ ↦
    (hrev4 a τ k l t hkl hlt htr).symm
  have hσ_iff : permuteBlocks a σ ∈ R ↔ permuteBlocks a 1 ∈ R := by
    have hmem : σ ∈ K := hK ▸ Subgroup.mem_top _; simpa using hmem 1
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_shift_strictMono_rat_map a (permuteBlocks a 1)
    (fun i j hij ↦ by
      simp only [permuteBlocks, Equiv.Perm.one_apply, qzFst_qzMk, Nat.cast_lt]
      exact (blockIdx_lt_iff a i j).mpr hij)
    (fun i j hij ↦ by
      simp only [permuteBlocks, Equiv.Perm.one_apply, qzFst_qzMk, Nat.cast_inj]
      exact congrArg Fin.val ((blockIdx_eq_iff a i j).mpr hij))
    (fun _ ↦ qzSnd_qzMk _ _)
  let b_mid : Fin p → ℚ ×ₗ ℤ := fun i ↦ qzMk (πh (qzFst (a i))) (qzSnd (a i))
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_shift_strictMono_rat_map (permuteBlocks a σ) b_mid
    (fun i j hij ↦ by
      simp only [permuteBlocks, qzFst_qzMk, Nat.cast_lt] at hij
      have h1 := (sortRatPerm_lt_iff hf_inj (blockIdx a i) (blockIdx a j)).mp hij
      simpa [b_mid, f, blockRat_blockIdx] using h1)
    (fun i j hij ↦ by
      simp only [permuteBlocks, qzFst_qzMk, Nat.cast_inj] at hij
      simp [b_mid, (blockIdx_eq_iff a i j).mp (σ.injective (Fin.ext hij))])
    (fun _ ↦ by dsimp [b_mid, permuteBlocks]; rw [qzSnd_qzMk, qzSnd_qzMk])
  let s₂ : Equiv.Perm (ℚ ×ₗ ℤ) :=
    { toFun := fun x ↦ qzMk (qzFst x) (qzSnd x + qzSnd (h (qzMk (πh.symm (qzFst x)) 0)))
      invFun := fun x ↦ qzMk (qzFst x) (qzSnd x - qzSnd (h (qzMk (πh.symm (qzFst x)) 0)))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  have hs₂_shift : s₂ ∈ shiftSubgroup := by
    apply verticalShiftSubgroup_le_shiftSubgroup
    rw [mem_verticalShiftSubgroup_iff]
    refine ⟨⟨fun q ↦ ⟨q, ?_, Or.inl fun z₁ z₂ hz ↦ ?_⟩, fun q z₁ z₂ hz ↦ ?_⟩, fun q ↦ ?_⟩
    · ext x; simp only [mem_image, mem_vertical_iff]
      exact ⟨by rintro ⟨w, hw, rfl⟩; simp [s₂, hw],
        fun hx ↦ ⟨qzMk q (qzSnd x - qzSnd (h (qzMk (πh.symm q) 0))), qzFst_qzMk q _,
          by simp [s₂, ← hx]⟩⟩
    · simp only [s₂, Equiv.coe_fn_mk, qzFst_qzMk, qzSnd_qzMk, qzMk_lt_iff,
        lt_self_iff_false, true_and, false_or]; omega
    · simp only [s₂, Equiv.coe_fn_mk, qzFst_qzMk, qzSnd_qzMk, qzMk_lt_iff,
        lt_self_iff_false, true_and, false_or]; omega
    · simp [initFun_apply, s₂]
  have hs₂_eq : ∀ i : Fin p, s₂ (b_mid i) = h (a i) := fun i ↦ by
    dsimp [s₂, b_mid]
    rw [qzFst_qzMk, qzSnd_qzMk, πh.symm_apply_apply]
    conv_rhs => rw [← qzMk_eta (a i), hhPos.qzMk_apply]
    simp only [πh, initPerm_apply]
  have ha_comp : permuteBlocks a 1 = s₀ ∘ a := (funext hs₀_eq).symm
  have ha_step : a ∈ R ↔ permuteBlocks a 1 ∈ R := by
    rw [ha_comp]; exact (preservesRel_iff.mp (hH s₀ (hshift hs₀)) a).symm
  have hb_comp : h ∘ a = s₂ ∘ (s₁ ∘ permuteBlocks a σ) :=
    funext fun i ↦ (hs₂_eq i).symm.trans (congrArg s₂ (hs₁_eq i).symm)
  have hb_step : permuteBlocks a σ ∈ R ↔ h ∘ a ∈ R := by
    rw [hb_comp]
    exact (preservesRel_iff.mp (hH s₁ (hshift hs₁)) _).symm.trans
      (preservesRel_iff.mp (hH s₂ (hshift hs₂_shift)) (s₁ ∘ permuteBlocks a σ)).symm
  exact ((ha_step.trans hσ_iff.symm).trans hb_step).symm

/-- Form A (`Lemma 4 (ss)(i)`): if `R` has a finite boundary `m` and is preserved by a supergroup
`H` of `shiftSubgroup` containing a positive permutation reversing four rational verticals, then
`R` is preserved by all permutations in `positiveSubgroup`. -/
theorem lemma4_ss_i_rel {p m : ℕ} {R : Set (Fin p → ℚ ×ₗ ℤ)} (hR : IsBoundary R m)
    {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))} (hshift : shiftSubgroup ≤ H)
    (hH : ∀ g ∈ H, preservesRel R g)
    (hi : ∃ g ∈ H, IsPositive g ∧ ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
      initFun g δ < initFun g γ ∧ initFun g γ < initFun g β ∧ initFun g β < initFun g α) :
    ∀ h ∈ positiveSubgroup, preservesRel R h := by
  obtain ⟨g, hgH, hgPos, α, β, γ, δ, hab, hbc, hcd, hdγ, hγβ, hβα⟩ := hi
  let v : Fin 4 → ℚ := ![α, β, γ, δ]
  have hv : StrictMono v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v] <;> linarith
  have hgv : ∀ u₁ u₂ : Fin 4, u₁ < u₂ → initFun g (v u₂) < initFun g (v u₁) := fun u₁ u₂ hu ↦ by
    fin_cases u₁ <;> fin_cases u₂ <;> simp_all [v] <;> linarith
  exact preservesRel_positive_of_blockRev4 hshift hH fun a τ k l t hkl hlt htr ↦
    permuteBlocks_blockRev4_i hR (hH g hgH) hgPos hv hgv a τ k l t hkl hlt htr

/-- Form A (`Lemma 4 (ss)(ii)`): if `R` has a finite boundary `m` and is preserved by a supergroup
`H` of `shiftSubgroup` containing a negative permutation preserving four rational verticals, then
`R` is preserved by all permutations in `posOrNegSubgroup`. -/
theorem lemma4_ss_ii_rel {p m : ℕ} {R : Set (Fin p → ℚ ×ₗ ℤ)} (hR : IsBoundary R m)
    {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))} (hshift : shiftSubgroup ≤ H)
    (hH : ∀ g ∈ H, preservesRel R g)
    (hii : ∃ g ∈ H, IsNegative g ∧ ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
      initFun g α < initFun g β ∧ initFun g β < initFun g γ ∧ initFun g γ < initFun g δ) :
    ∀ h ∈ posOrNegSubgroup, preservesRel R h := by
  obtain ⟨g, hgH, hgNeg, α, β, γ, δ, hab, hbc, hcd, haβ, hβγ, hγδ⟩ := hii
  let v : Fin 4 → ℚ := ![α, β, γ, δ]
  have hv : StrictMono v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v] <;> linarith
  have hgv : ∀ u₁ u₂ : Fin 4, u₁ < u₂ → initFun g (v u₁) < initFun g (v u₂) := fun u₁ u₂ hu ↦ by
    fin_cases u₁ <;> fin_cases u₂ <;> simp_all [v] <;> linarith
  have hpos := preservesRel_positive_of_blockRev4 hshift hH fun a τ k l t hkl hlt htr ↦
    permuteBlocks_blockRev4_ii hR (hH g hgH) hgNeg hv hgv a τ k l t hkl hlt htr
  intro h hh
  rcases mem_posOrNegSubgroup_iff.mp hh with hp | hn
  · exact hpos h (mem_positiveSubgroup_iff.mpr hp)
  · have hg_mem : g ∈ posOrNegSubgroup := mem_posOrNegSubgroup_iff.mpr (Or.inr hgNeg)
    have hprod_mem : g⁻¹ * h ∈ posOrNegSubgroup :=
      posOrNegSubgroup.mul_mem (posOrNegSubgroup.inv_mem hg_mem) hh
    have hprod_pos : g⁻¹ * h ∈ positiveSubgroup := by
      rw [mem_positiveSubgroup_iff]
      rcases mem_posOrNegSubgroup_iff.mp hprod_mem with hp | hn'
      · exact hp
      · exfalso
        have hlt_gh := hn'.2 0 0 1 zero_lt_one
        have hf0 := hn'.1.isVerticalMap.qzFst_apply 0 0
        have hf1 := hn'.1.isVerticalMap.qzFst_apply 0 1
        rw [qz_lt_iff, hf1, hf0] at hlt_gh
        have hzs := hlt_gh.elim (fun hc ↦ absurd hc (lt_irrefl _)) (fun hc ↦ hc.2)
        have hlt_g := hgNeg.2 (initFun (g⁻¹ * h) 0) _ _ hzs
        have hq0 : qzMk (initFun (g⁻¹ * h) 0) (qzSnd ((g⁻¹ * h) (qzMk 0 0))) =
            (g⁻¹ * h) (qzMk 0 0) := by rw [← hf0, qzMk_eta]
        have hq1 : qzMk (initFun (g⁻¹ * h) 0) (qzSnd ((g⁻¹ * h) (qzMk 0 1))) =
            (g⁻¹ * h) (qzMk 0 1) := by rw [← hf1, qzMk_eta]
        have hgh : ∀ x, g ((g⁻¹ * h) x) = h x := fun x ↦ by
          rw [← Equiv.Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hq0, hq1, hgh, hgh] at hlt_g
        exact hlt_g.asymm (hn.2 0 0 1 zero_lt_one)
    have hg_aut : g ∈ relAutSubgroup R :=
      mem_relAutSubgroup_iff.mpr (preservesRel_iff.mp (hH g hgH))
    have hp_aut : g⁻¹ * h ∈ relAutSubgroup R :=
      mem_relAutSubgroup_iff.mpr (preservesRel_iff.mp (hpos _ hprod_pos))
    have hh_aut : g * (g⁻¹ * h) ∈ relAutSubgroup R := (relAutSubgroup R).mul_mem hg_aut hp_aut
    simpa [mul_assoc] using preservesRel_iff.mpr (mem_relAutSubgroup_iff.mp hh_aut)

/-- Every shift in `shiftSubgroup` is an order automorphism of `ℚ ×ₗ ℤ`. -/
theorem shiftSubgroup_le_autOrder_qz : shiftSubgroup ≤ autOrder (ℚ ×ₗ ℤ) :=
  fun _ hg ↦ mem_autOrder_iff.mpr fun _ _ hxy ↦ isShift_strictMono hg hxy

section SpaceFormB

attribute [local instance] strictOrderStructure

/-- If `𝒟 ≤ qzSpaceOrder`, then `shiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟`. -/
theorem shiftSubgroup_le_autGroupSpace (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (h𝒟 : 𝒟 ≤ qzSpaceOrder) : shiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟 := by
  have h1 := DefinabilitySpace.autGroupSpace_anti h𝒟
  rw [autGroupSpace_qzSpaceOrder] at h1
  exact shiftSubgroup_le_autOrder_qz.trans h1

/-- General `autGroupSpace` form of `Lemma 4 (ss)(i)` assuming `shiftSubgroup ≤ autGroupSpace 𝒟`.
-/
theorem lemma4_ss_i_of_shiftSubgroup_le (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (hshift : shiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟)
    (hi : ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟, IsPositive g ∧
      ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
        initFun g δ < initFun g γ ∧ initFun g γ < initFun g β ∧ initFun g β < initFun g α) :
    positiveSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟 := by
  intro h hh
  rw [DefinabilitySpace.mem_autGroupSpace_iff]
  intro p R hR
  obtain ⟨m, hm⟩ := lemma3_m (𝒟.definable_of_mem hR)
  exact lemma4_ss_i_rel hm hshift
    (fun g hg ↦ DefinabilitySpace.mem_autGroupSpace_iff.mp hg p R hR) hi h hh

/-- Form B (`Lemma 4 (ss)(i)`): for any definability space `𝒟 ≤ qzSpaceOrder`, if
`autGroupSpace 𝒟` contains a positive permutation reversing four rational verticals, then
`positiveSubgroup ≤ autGroupSpace 𝒟`. -/
theorem lemma4_ss_i (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (h𝒟 : 𝒟 ≤ qzSpaceOrder)
    (hi : ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟, IsPositive g ∧
      ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
        initFun g δ < initFun g γ ∧ initFun g γ < initFun g β ∧ initFun g β < initFun g α) :
    positiveSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟 :=
  lemma4_ss_i_of_shiftSubgroup_le 𝒟 (shiftSubgroup_le_autGroupSpace 𝒟 h𝒟) hi

/-- General `autGroupSpace` form of `Lemma 4 (ss)(ii)` assuming `shiftSubgroup ≤ autGroupSpace 𝒟`.
-/
theorem lemma4_ss_ii_of_shiftSubgroup_le (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (hshift : shiftSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟)
    (hii : ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟, IsNegative g ∧
      ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
        initFun g α < initFun g β ∧ initFun g β < initFun g γ ∧ initFun g γ < initFun g δ) :
    posOrNegSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟 := by
  intro h hh
  rw [DefinabilitySpace.mem_autGroupSpace_iff]
  intro p R hR
  obtain ⟨m, hm⟩ := lemma3_m (𝒟.definable_of_mem hR)
  exact lemma4_ss_ii_rel hm hshift
    (fun g hg ↦ DefinabilitySpace.mem_autGroupSpace_iff.mp hg p R hR) hii h hh

/-- Form B (`Lemma 4 (ss)(ii)`): for any definability space `𝒟 ≤ qzSpaceOrder`, if
`autGroupSpace 𝒟` contains a negative permutation preserving four rational verticals, then
`posOrNegSubgroup ≤ autGroupSpace 𝒟`. -/
theorem lemma4_ss_ii (𝒟 : DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ))
    (h𝒟 : 𝒟 ≤ qzSpaceOrder)
    (hii : ∃ g ∈ DefinabilitySpace.autGroupSpace 𝒟, IsNegative g ∧
      ∃ α β γ δ : ℚ, α < β ∧ β < γ ∧ γ < δ ∧
        initFun g α < initFun g β ∧ initFun g β < initFun g γ ∧ initFun g γ < initFun g δ) :
    posOrNegSubgroup ≤ DefinabilitySpace.autGroupSpace 𝒟 :=
  lemma4_ss_ii_of_shiftSubgroup_le 𝒟 (shiftSubgroup_le_autGroupSpace 𝒟 h𝒟) hii

end SpaceFormB

/-- Any supergroup of `positiveSubgroup` initiates all of `Equiv.Perm ℚ`. -/
theorem initSubgroup_eq_top_of_positiveSubgroup_le {H : Subgroup (Equiv.Perm (ℚ ×ₗ ℤ))}
    (h : positiveSubgroup ≤ H) : initSubgroup H = ⊤ := by
  refine eq_top_iff.mpr fun π _ ↦ mem_initSubgroup_iff.mpr ?_
  have hp := isPositive_liftRatQZ π
  refine ⟨⟨liftRatQZ π, hp.1⟩, h (mem_positiveSubgroup_iff.mpr hp), ?_⟩
  ext q; rw [initHom_apply, initFun_liftRatQZ]

end Lemma4SS

end Papers.arxiv_2411_18181
