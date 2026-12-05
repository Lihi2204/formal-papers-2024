/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Perletti, Ian A. B. Strachan, "Regular
   F -manifolds with eventual identities", arXiv:2407.06368v1, https://arxiv.org/abs/2407.06368,
   DOI: https://doi.org/10.1088/1751-8121/ad8793. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06368.SingleBlockModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Regular `F`-Manifolds in Generalized Canonical Coordinates

Multi-block Jordan canonical `F`-manifold `multiBlockFManifold k U` with block sizes `k : Fin m → ℕ`
on open domains `U ⊆ ℝ^{∑ α, k α}`, its multiplicative unit `e = ∑ α, ∂_{α,0}`, canonical Euler
vector field `E = ∑ p, u^p ∂_p`, explicit smooth blockwise Toeplitz inverse `X⁻¹`, and exact
pointwise, open-locus, and generic regularity characterizations (`x_{α,1} ≠ 0` and pairwise
distinct eigenvalues `x_{α,0} ≠ x_{β,0}`).

## Main declarations

* `Papers.arxiv_2407_06368.multiBlockFlatIndex`,
  `Papers.arxiv_2407_06368.val_multiBlockFlatIndex_apply`:
  canonical flattening `(α : Fin m) × Fin (k α) ≃ Fin (∑ α, k α)`.
* `Papers.arxiv_2407_06368.multiBlockFManifold`,
  `Papers.arxiv_2407_06368.compFun_multiBlock_mul`:
  canonical multi-block Jordan `F`-manifold on `U ⊆ EuclideanSpace ℝ (Fin (∑ α, k α))`.
* `Papers.arxiv_2407_06368.multiBlockUnit`,
  `Papers.arxiv_2407_06368.multiBlockUnit_isIdentitySection`:
  multiplicative identity section `∑ α, ∂_{α,0}`.
* `Papers.arxiv_2407_06368.multiBlockEuler`,
  `Papers.arxiv_2407_06368.multiBlockEuler_isEulerField`:
  canonical Euler vector field `∑ p, u^p ∂_p`.
* `Papers.arxiv_2407_06368.multiBlockInv`,
  `Papers.arxiv_2407_06368.multiBlock_exists_inv_iff`:
  explicit smooth blockwise Toeplitz inverse and exact invertibility criterion `(X_{α,0})(x) ≠ 0`.
* `Papers.arxiv_2407_06368.multiBlock_isRegularAt_iff`,
  `Papers.arxiv_2407_06368.multiBlockRegularLocus`,
  `Papers.arxiv_2407_06368.multiBlock_isRegular_of_subset_locus`,
  `Papers.arxiv_2407_06368.multiBlock_isGenericallyRegular`,
  `Papers.arxiv_2407_06368.multiBlockRegularLocus_nonempty`:
  pointwise, open-locus, generic regularity, and non-vacuity theorems.

## Source correspondence

* `main.tex` (`arXiv:2407.06368v1`), Section 1 (`$F$-manifolds`,
  lines 110–196):
  * Definition 1.1: `multiBlockFManifold`, `multiBlockUnit`,
    and re-exported `singleBlockFManifold`, `singleBlockUnit`.
  * Definition 1.2 (Euler vector field, eq. (1.2)): `multiBlockEuler_isEulerField`,
    and re-exported `singleBlockEuler_isEulerField`.
  * Definition 1.3 & Theorem 1.4:
    `multiBlockInv`, `multiBlock_exists_inv_iff`, `singleBlockInv`, `singleBlock_exists_inv_iff`.
  * Definition 1.5 & generalized canonical coordinates (lines 175–190):
    `multiBlockFlatIndex`, `val_multiBlockFlatIndex_apply`, `multiBlock_isRegularAt_iff`,
    `multiBlock_isGenericallyRegular`, `multiBlockRegularLocus`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Bundle FiberBundle Manifold Polynomial TauCeti TopologicalSpace
open PaperLib.Manifold PaperLib.Manifold.FManifold
open scoped ContDiff Topology

namespace Papers.arxiv_2407_06368

section MultiBlockFManifold


/-- Equivalence flattening block-indexed coordinates `(α : Fin m) × Fin (k α)` into a single
coordinate index `Fin (∑ α : Fin m, k α)` in lexicographic block order. -/
def multiBlockFlatIndex {m : ℕ} (k : Fin m → ℕ) :
    ((α : Fin m) × Fin (k α)) ≃ Fin (∑ α : Fin m, k α) :=
  finSigmaFinEquiv

/-- Value formula for `multiBlockFlatIndex`. -/
theorem val_multiBlockFlatIndex_apply {m : ℕ} (k : Fin m → ℕ) (p : (α : Fin m) × Fin (k α)) :
    (multiBlockFlatIndex k p : ℕ) = ∑ α : Fin p.1, k (Fin.castLE p.1.2.le α) + p.2 :=
  finSigmaFinEquiv_apply p

/-- Block-coordinate notation `(multiBlockFlatIndex k ⟨α, i⟩)` shortcut inside the section. -/
private abbrev mbIdx {m : ℕ} (k : Fin m → ℕ) (α : Fin m) (i : Fin (k α)) : Fin (∑ β : Fin m, k β) :=
  multiBlockFlatIndex k ⟨α, i⟩

private theorem mbIdx_inj {m : ℕ} {k : Fin m → ℕ} {α β : Fin m} {i : Fin (k α)} {j : Fin (k β)}
    (h : mbIdx k α i = mbIdx k β j) : α = β ∧ HEq i j := by
  have heq := (multiBlockFlatIndex k).injective h
  exact ⟨congrArg Sigma.fst heq, (Sigma.ext_iff.1 heq).2⟩

private def multiBlockMulAux {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin
    m, k α)))))
    (X Y : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯) :
    Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
        α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ :=
  ∑ α : Fin m, ∑ i : Fin (k α),
    (∑ j : Fin (k α), ∑ s : Fin (k α),
      if j.1 + s.1 = i.1 then compFun X (mbIdx k α j) * compFun Y (mbIdx k α s) else 0) •
        coordField U (mbIdx k α i)

private theorem compFun_multiBlockMulAux {m : ℕ} (k : Fin m → ℕ)
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    (X Y : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (i : Fin (k α)) :
    compFun (multiBlockMulAux k U X Y) (mbIdx k α i) =
      ∑ j : Fin (k α), ∑ s : Fin (k α),
        if j.1 + s.1 = i.1 then compFun X (mbIdx k α j) * compFun Y (mbIdx k α s) else 0 := by
  let blockTerm : Fin m →
      Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
          α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ := fun β ↦
    ∑ i' : Fin (k β),
      (∑ j : Fin (k β), ∑ s : Fin (k β),
        if j.1 + s.1 = i'.1 then compFun X (mbIdx k β j) * compFun Y (mbIdx k β s) else 0) •
          coordField U (mbIdx k β i')
  change compFun (∑ β : Fin m, blockTerm β) (mbIdx k α i) = _
  rw [compFun_sum]
  have hsingle : (∑ β : Fin m, compFun (blockTerm β) (mbIdx k α i)) =
      compFun (blockTerm α) (mbIdx k α i) := by
    refine Finset.sum_eq_single α (fun β _ hβ ↦ ?_) (fun hα ↦ absurd (Finset.mem_univ α) hα)
    dsimp only [blockTerm]; rw [compFun_sum]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hβ (mbIdx_inj h).1.symm), mul_zero]
  rw [hsingle]
  dsimp only [blockTerm]; rw [compFun_sum]
  refine (Finset.sum_eq_single i (fun i' _ hi' ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦
      hi' (eq_of_heq (mbIdx_inj h).2).symm), mul_zero]
  · rw [compFun_smul, compFun_coordField_self, mul_one]

private theorem multiBlock_triple_assoc_aux {m : ℕ} (k : Fin m → ℕ)
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))} (α : Fin m) (i : Fin (k α))
    (A B C : Fin (k α) → C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))), U; ℝ⟯) :
    (∑ j : Fin (k α), ∑ s : Fin (k α),
      if j.1 + s.1 = i.1 then (∑ a : Fin (k α), ∑ b : Fin (k α),
        if a.1 + b.1 = j.1 then A a * B b else 0) * C s else 0) =
      ∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α),
        if a.1 + b.1 + s.1 = i.1 then A a * B b * C s else 0 := by
  have hexp (j s : Fin (k α)) :
      (if j.1 + s.1 = i.1 then (∑ a : Fin (k α), ∑ b : Fin (k α),
          if a.1 + b.1 = j.1 then A a * B b else 0) * C s else 0) =
        ∑ a : Fin (k α), ∑ b : Fin (k α),
          if a.1 + b.1 = j.1 ∧ j.1 + s.1 = i.1 then A a * B b * C s else 0 := by
    split_ifs with hjs
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a.1 + b.1 = j.1
      · rw [ite_eq_left hab, ite_eq_left ⟨hab, hjs⟩]
      · rw [ite_eq_right hab, zero_mul, ite_eq_right (fun h ↦ hab h.1)]
    · simp [hjs]
  simp_rw [hexp]; rw [Finset.sum_comm]
  calc (∑ s : Fin (k α), ∑ j : Fin (k α), ∑ a : Fin (k α), ∑ b : Fin (k α),
          if a.1 + b.1 = j.1 ∧ j.1 + s.1 = i.1 then A a * B b * C s else 0)
    _ = ∑ s : Fin (k α), ∑ a : Fin (k α), ∑ j : Fin (k α), ∑ b : Fin (k α),
          if a.1 + b.1 = j.1 ∧ j.1 + s.1 = i.1 then A a * B b * C s else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : Fin (k α), ∑ a : Fin (k α), ∑ b : Fin (k α), ∑ j : Fin (k α),
          if a.1 + b.1 = j.1 ∧ j.1 + s.1 = i.1 then A a * B b * C s else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α), ∑ j : Fin (k α),
          if a.1 + b.1 = j.1 ∧ j.1 + s.1 = i.1 then A a * B b * C s else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α),
          if a.1 + b.1 + s.1 = i.1 then A a * B b * C s else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsum : a.1 + b.1 + s.1 = i.1
      · let j₀ : Fin (k α) := ⟨a.1 + b.1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀, hsum]
        · intro j _ hj; rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.1.symm) hj
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hsum)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff]; intro h; exact absurd (by omega : a.1 + b.1 + s.1 = i.1) hsum

private theorem multiBlock_mul_comm_coord {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))
    (X Y : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯) :
    multiBlockMulAux k U X Y = multiBlockMulAux k U Y X := by
  rw [coordSection_ext_iff]; intro p
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_multiBlockMulAux, compFun_multiBlockMulAux, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd : j.1 + s.1 = s.1 + j.1 := Nat.add_comm j.1 s.1
  rw [hadd, mul_comm]

private theorem multiBlock_mul_assoc_coord {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))
    (X Y Z : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α :
        Fin m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯) :
    multiBlockMulAux k U (multiBlockMulAux k U X Y) Z =
      multiBlockMulAux k U X (multiBlockMulAux k U Y Z) := by
  rw [coordSection_ext_iff]; intro p
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  rw [compFun_multiBlockMulAux, compFun_multiBlockMulAux]
  simp_rw [compFun_multiBlockMulAux]
  have h1 := multiBlock_triple_assoc_aux k α i (fun j ↦ compFun X (mbIdx k α j))
    (fun j ↦ compFun Y (mbIdx k α j)) (fun j ↦ compFun Z (mbIdx k α j))
  have hrhs_swap :
      (∑ a : Fin (k α), ∑ j : Fin (k α),
        if a.1 + j.1 = i.1 then compFun X (mbIdx k α a) * (∑ b : Fin (k α), ∑ s : Fin (k α),
          if b.1 + s.1 = j.1 then compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) else 0)
        else 0) =
        ∑ j : Fin (k α), ∑ a : Fin (k α),
          if j.1 + a.1 = i.1 then (∑ b : Fin (k α), ∑ s : Fin (k α),
            if b.1 + s.1 = j.1 then compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) else 0) *
              compFun X (mbIdx k α a) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hcomm_nat : a.1 + j.1 = j.1 + a.1 := Nat.add_comm a.1 j.1
    rw [hcomm_nat, mul_comm (compFun X (mbIdx k α a))]
  have h2 := hrhs_swap.trans (multiBlock_triple_assoc_aux k α i
    (fun j ↦ compFun Y (mbIdx k α j)) (fun j ↦ compFun Z (mbIdx k α j))
    (fun j ↦ compFun X (mbIdx k α j)))
  rw [h1, h2]
  have hswap1 :
      (∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α),
        if a.1 + b.1 + s.1 = i.1 then
          compFun X (mbIdx k α a) * compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) else 0) =
        ∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α),
          if b.1 + s.1 + a.1 = i.1 then
            compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) * compFun X (mbIdx k α a)
          else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun s _ ↦ ?_
    have hsum_eq : a.1 + b.1 + s.1 = b.1 + s.1 + a.1 := by omega
    rw [hsum_eq]; split_ifs <;> ring
  rw [hswap1]
  have hswap2 :
      (∑ a : Fin (k α), ∑ b : Fin (k α), ∑ s : Fin (k α),
        if b.1 + s.1 + a.1 = i.1 then
          compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) * compFun X (mbIdx k α a) else 0) =
        ∑ b : Fin (k α), ∑ a : Fin (k α), ∑ s : Fin (k α),
          if b.1 + s.1 + a.1 = i.1 then
            compFun Y (mbIdx k α b) * compFun Z (mbIdx k α s) * compFun X (mbIdx k α a)
          else 0 := Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

private def multiBlockCommAssoc {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α :
    Fin m, k α))))) :
    CommAssocAlgebroid ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) ((EuclideanSpace ℝ (Fin
        (∑ α : Fin m, k α))))
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _) where
  mul := LinearMap.mk₂ C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))), U; ℝ⟯
      (multiBlockMulAux k U)
    (fun X₁ X₂ Y ↦ by
      rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
      simp only [compFun_multiBlockMulAux, compFun_add, add_mul]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring)
    (fun f X Y ↦ by
      rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
      simp only [compFun_multiBlockMulAux, compFun_smul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring)
    (fun X Y₁ Y₂ ↦ by
      rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
      simp only [compFun_multiBlockMulAux, compFun_add, mul_add]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring)
    (fun f X Y ↦ by
      rw [coordSection_ext_iff]; intro p
      obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
      simp only [compFun_multiBlockMulAux, compFun_smul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring)
  mul_comm := multiBlock_mul_comm_coord k U
  mul_assoc := multiBlock_mul_assoc_coord k U

private theorem multiBlock_coordField_mul_const {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) (p₁ p₂ : Fin (∑ α : Fin m, k α)) :
    ∃ c : Fin (∑ α : Fin m, k α) → ℝ,
      (multiBlockCommAssoc k U).mul (coordField U p₁) (coordField U p₂) =
        ∑ p : Fin (∑ α : Fin m, k α), c p • coordField U p := by
  obtain ⟨⟨α, j⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p₁
  obtain ⟨⟨β, s⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p₂
  refine ⟨fun p ↦ if h : ∃ i : Fin (k α), p = mbIdx k α i ∧ β = α ∧ j.1 + s.1 = i.1 then 1
    else 0, ?_⟩
  rw [coordSection_ext_iff]; intro p
  obtain ⟨⟨γ, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  change compFun (multiBlockMulAux k U (coordField U (mbIdx k α j))
    (coordField U (mbIdx k β s))) (mbIdx k γ i) = _
  rw [compFun_multiBlockMulAux, compFun_sum]
  have hR :
      (∑ q : Fin (∑ δ : Fin m, k δ), compFun ((if h : ∃ i' : Fin (k α), q = mbIdx k α i' ∧
          β = α ∧ j.1 + s.1 = i'.1 then (1 : ℝ) else 0) • coordField U q) (mbIdx k γ i)) =
        if h : γ = α ∧ β = α ∧ j.1 + s.1 = i.1 then 1 else 0 := by
    rw [Finset.sum_eq_single (mbIdx k γ i)]
    · rw [compFun_const_smul, compFun_coordField_self]
      ext x
      rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.coe_one, Pi.one_apply,
        mul_one]
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨i', hi', hβα, hjs⟩ := h1
        have hγα : γ = α := (mbIdx_inj hi').1
        have hi_eq : j.1 + s.1 = i.1 := by
          have hii' : HEq i i' := (mbIdx_inj hi').2
          have : i.1 = i'.1 := by
            cases hγα
            exact congrArg Fin.val (eq_of_heq hii')
          omega
        exact absurd ⟨hγα, hβα, hi_eq⟩ h2
      · obtain ⟨hγα, hβα, hjs⟩ := h2
        have h' : ∃ i' : Fin (k α), mbIdx k γ i = mbIdx k α i' ∧ β = α ∧ j.1 + s.1 = i'.1 := by
          subst hγα; exact ⟨i, rfl, hβα, hjs⟩
        exact absurd h' h1
      · rfl
    · intro q _ hq; rw [compFun_const_smul, compFun_coordField_of_ne U hq.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [hR]
  by_cases hγα : γ = α
  · subst hγα
    by_cases hβα : β = γ
    · subst hβα
      have hL :
          (∑ j' : Fin (k β), ∑ s' : Fin (k β),
            if j'.1 + s'.1 = i.1 then
              compFun (coordField U (mbIdx k β j)) (mbIdx k β j') *
                compFun (coordField U (mbIdx k β s)) (mbIdx k β s')
            else 0) = if j.1 + s.1 = i.1 then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'
            rw [compFun_coordField_of_ne U (fun h ↦ hs' (eq_of_heq (mbIdx_inj h).2)),
              mul_zero, ite_self]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro j' _ hj'; refine Finset.sum_eq_zero fun s' _ ↦ ?_
          rw [compFun_coordField_of_ne U (fun h ↦ hj' (eq_of_heq (mbIdx_inj h).2)),
            zero_mul, ite_self]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hL]; by_cases hjs : j.1 + s.1 = i.1 <;> simp [hjs]
    · have hL :
          (∑ j' : Fin (k γ), ∑ s' : Fin (k γ),
            if j'.1 + s'.1 = i.1 then
              compFun (coordField U (mbIdx k γ j)) (mbIdx k γ j') *
                compFun (coordField U (mbIdx k β s)) (mbIdx k γ s')
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
        rw [compFun_coordField_of_ne U (fun h ↦ hβα (mbIdx_inj h).1.symm), mul_zero, ite_self]
      rw [hL]; simp [hβα]
  · have hL :
        (∑ j' : Fin (k γ), ∑ s' : Fin (k γ),
          if j'.1 + s'.1 = i.1 then
            compFun (coordField U (mbIdx k α j)) (mbIdx k γ j') *
              compFun (coordField U (mbIdx k β s)) (mbIdx k γ s')
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [compFun_coordField_of_ne U (fun h ↦ hγα (mbIdx_inj h).1), zero_mul, ite_self]
    rw [hL]; simp [hγα]

/-- The canonical multi-block Jordan `F`-manifold with block sizes `k : Fin m → ℕ` on an open
domain `U ⊆ EuclideanSpace ℝ (Fin (∑ α, k α))`: blocks are orthogonal and block `α` multiplies via
`∂_{α,i} ∘ ∂_{α,j} = ∂_{α, i+j}` (`0` if `i + j ≥ k α`). -/
def multiBlockFManifold {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k
    α))))) :
    FManifold ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) U where
  toCommAssocAlgebroid := multiBlockCommAssoc k U
  hertlingManin X Y Z W := fManifold_hertlingManin_of_const_coordField (multiBlockCommAssoc k U)
    (multiBlock_coordField_mul_const k U) X Y Z W

/-- Coordinate component formula for multiplication in `multiBlockFManifold` within block `α`. -/
theorem compFun_multiBlock_mul {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin
    m, k α)))))
    (X Y : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (i : Fin (k α)) :
    compFun ((multiBlockFManifold k U).mul X Y) (multiBlockFlatIndex k ⟨α, i⟩) =
      ∑ j : Fin (k α), ∑ s : Fin (k α),
        if j.1 + s.1 = i.1 then
          compFun X (multiBlockFlatIndex k ⟨α, j⟩) * compFun Y (multiBlockFlatIndex k ⟨α, s⟩)
        else 0 :=
  compFun_multiBlockMulAux k X Y α i

/-- Identity vector field `e = ∑ α, ∂_{α,0}` (sum over positive blocks) of
`multiBlockFManifold k U`. -/
def multiBlockUnit {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))
    :
    Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
        α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ :=
  ∑ α : Fin m, ∑ i : Fin (k α), if i.1 = 0 then coordField U (mbIdx k α i) else 0

/-- Definitional unfolding of `multiBlockUnit`. -/
theorem multiBlockUnit_def {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m,
    k α))))) :
    multiBlockUnit k U =
      ∑ α : Fin m, ∑ i : Fin (k α),
        if i.1 = 0 then coordField U (multiBlockFlatIndex k ⟨α, i⟩) else 0 := (rfl)

/-- Coordinate components of `multiBlockUnit k U` in block `α`. -/
@[simp]
theorem compFun_multiBlockUnit {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin
    m, k α)))))
    (α : Fin m) (i : Fin (k α)) :
    compFun (multiBlockUnit k U) (multiBlockFlatIndex k ⟨α, i⟩) = if i.1 = 0 then 1 else 0 := by
  let blockUnit : Fin m →
      Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
          α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ := fun β ↦
    ∑ j : Fin (k β), if j.1 = 0 then coordField U (mbIdx k β j) else 0
  change compFun (∑ β : Fin m, blockUnit β) (mbIdx k α i) = _
  rw [compFun_sum]
  have hsingle : (∑ β : Fin m, compFun (blockUnit β) (mbIdx k α i)) =
      compFun (blockUnit α) (mbIdx k α i) := by
    refine Finset.sum_eq_single α (fun β _ hβ ↦ ?_) (fun hα ↦ absurd (Finset.mem_univ α) hα)
    dsimp only [blockUnit]; rw [compFun_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · exact compFun_coordField_of_ne U (fun h ↦ hβ (mbIdx_inj h).1.symm)
    · exact compFun_zero U _
  rw [hsingle]; dsimp only [blockUnit]; rw [compFun_sum]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · split_ifs
    · exact compFun_coordField_of_ne U (fun h ↦ hj (eq_of_heq (mbIdx_inj h).2).symm)
    · exact compFun_zero U _
  · split_ifs with h
    · exact compFun_coordField_self U _
    · exact compFun_zero U _

/-- `multiBlockUnit k U` is the multiplicative unit of `multiBlockFManifold k U`. -/
theorem multiBlockUnit_isIdentitySection {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) :
    (multiBlockFManifold k U).IsIdentitySection (multiBlockUnit k U) := by
  rw [CommAssocAlgebroid.isIdentitySection_iff]; intro X
  rw [coordSection_ext_iff]; intro p
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  have hkpos : 0 < k α := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [compFun_multiBlock_mul, Finset.sum_eq_single (⟨0, hkpos⟩ : Fin (k α))]
  · simp only [compFun_multiBlockUnit, ↓reduceIte, one_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs; have hne : s.1 ≠ i.1 := fun h ↦ hs (Fin.ext h); simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hj0]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hkpos⟩ : Fin (k α))) h

/-- Canonical Euler vector field `E = ∑ p, u^p ∂_p` of `multiBlockFManifold k U`. -/
def multiBlockEuler {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k
    α))))) :
    Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
        α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ :=
  ∑ p : Fin (∑ α : Fin m, k α), coordFun U p • coordField U p

/-- Definitional unfolding of `multiBlockEuler`. -/
theorem multiBlockEuler_def {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m,
    k α))))) :
    multiBlockEuler k U = ∑ p : Fin (∑ α : Fin m, k α), coordFun U p • coordField U p := (rfl)

/-- Coordinate components of `multiBlockEuler k U`. -/
@[simp]
theorem compFun_multiBlockEuler {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α :
    Fin m, k α)))))
    (p : Fin (∑ α : Fin m, k α)) :
    compFun (multiBlockEuler k U) p = coordFun U p := by
  dsimp only [multiBlockEuler]; rw [compFun_sum, Finset.sum_eq_single p]
  · simp
  · intro q _ hq; rw [compFun_smul, compFun_coordField_of_ne U hq.symm, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- `multiBlockEuler k U` is an Euler vector field of `multiBlockFManifold k U`. -/
theorem multiBlockEuler_isEulerField {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) :
    (multiBlockFManifold k U).IsEulerField (multiBlockEuler k U) :=
  isEulerField_coordEuler_of_const_coordField (multiBlockFManifold k U)
    (multiBlock_coordField_mul_const k U)

/-- `[e, E] = e` on `multiBlockFManifold k U`. -/
theorem bracket_multiBlockUnit_euler {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) :
    (LieAlgebroid.tangent ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) U).bracket
        (multiBlockUnit k U) (multiBlockEuler k U) = multiBlockUnit k U :=
  (multiBlockEuler_isEulerField k U).bracket_identity (multiBlockUnit_isIdentitySection k U)

/-! #### Blockwise Lower-Triangular Toeplitz Inverse -/

private def multiBlockInv0 {m : ℕ} {k : Fin m → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m,
    k α))))}
    (X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (hα : 0 < k α)
    (hX : ∀ x : U, compFun X (mbIdx k α ⟨0, hα⟩) x ≠ 0) :
    C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))), U; ℝ⟯ :=
  ⟨fun x ↦ (compFun X (mbIdx k α ⟨0, hα⟩) x)⁻¹,
    (compFun X (mbIdx k α ⟨0, hα⟩)).contMDiff.inv₀ hX⟩

private def multiBlockInvComp {m : ℕ} {k : Fin m → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin
    m, k α))))}
    (X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (hα : 0 < k α)
    (hX : ∀ x : U, compFun X (mbIdx k α ⟨0, hα⟩) x ≠ 0) :
    ℕ → C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))), U; ℝ⟯
  | 0 => multiBlockInv0 X α hα hX
  | r + 1 =>
    (-multiBlockInv0 X α hα hX) *
      Finset.sum (Finset.Icc 1 (r + 1)).attach fun s ↦
        if hs : s.1 < k α then
          compFun X (mbIdx k α ⟨s.1, hs⟩) * multiBlockInvComp X α hα hX (r + 1 - s.1)
        else 0
termination_by r => r
decreasing_by
  have hs_ge : 1 ≤ s.1 := (Finset.mem_Icc.1 s.2).1
  omega

private theorem multiBlockInvComp_zero_eq {m : ℕ} {k : Fin m → ℕ}
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    (X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (hα : 0 < k α) (hX : ∀ x : U, compFun X (mbIdx k α ⟨0, hα⟩) x ≠ 0) :
    multiBlockInvComp X α hα hX 0 = multiBlockInv0 X α hα hX := by
  rw [multiBlockInvComp]

private theorem multiBlockInvComp_succ_eq {m : ℕ} {k : Fin m → ℕ}
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    (X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯)
    (α : Fin m) (hα : 0 < k α) (hX : ∀ x : U, compFun X (mbIdx k α ⟨0, hα⟩) x ≠ 0) (r : ℕ) :
    multiBlockInvComp X α hα hX (r + 1) =
      (-multiBlockInv0 X α hα hX) *
        ∑ s ∈ Finset.Icc 1 (r + 1),
          if hs : s < k α then
            compFun X (mbIdx k α ⟨s, hs⟩) * multiBlockInvComp X α hα hX (r + 1 - s)
          else 0 := by
  conv_lhs => rw [multiBlockInvComp]
  rw [Finset.sum_attach (Finset.Icc 1 (r + 1)) (fun s : ℕ ↦
    if hs : s < k α then
      compFun X (mbIdx k α ⟨s, hs⟩) * multiBlockInvComp X α hα hX (r + 1 - s)
    else 0)]

/-- Explicit smooth blockwise Toeplitz inverse `X⁻¹` in `multiBlockFManifold k U` whenever each
positive block's leading component `(X_{α,0})(x)` vanishes nowhere on `U`. -/
def multiBlockInv {m : ℕ} {k : Fin m → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    {X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯}
    (hX : ∀ (α : Fin m) (hα : 0 < k α) (x : U),
      compFun X (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) x ≠ 0) :
    Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
        α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ :=
  ∑ α : Fin m, ∑ i : Fin (k α),
    multiBlockInvComp X α (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
      (hX α (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)) i.1 • coordField U (mbIdx k α i)

private theorem compFun_multiBlockInv_eq {m : ℕ} {k : Fin m → ℕ}
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    {X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯}
    (hX : ∀ (α : Fin m) (hα : 0 < k α) (x : U),
      compFun X (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) x ≠ 0)
    (α : Fin m) (i : Fin (k α)) :
    compFun (multiBlockInv hX) (mbIdx k α i) =
      multiBlockInvComp X α (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)
        (hX α (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)) i.1 := by
  let blockInv : Fin m →
      Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
          α))),
        (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯ := fun β ↦
    ∑ j : Fin (k β),
      multiBlockInvComp X β (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2)
        (hX β (Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2)) j.1 • coordField U (mbIdx k β j)
  change compFun (∑ β : Fin m, blockInv β) (mbIdx k α i) = _
  rw [compFun_sum]
  have hsingle : (∑ β : Fin m, compFun (blockInv β) (mbIdx k α i)) =
      compFun (blockInv α) (mbIdx k α i) := by
    refine Finset.sum_eq_single α (fun β _ hβ ↦ ?_) (fun hα ↦ absurd (Finset.mem_univ α) hα)
    dsimp only [blockInv]; rw [compFun_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hβ (mbIdx_inj h).1.symm), mul_zero]
  rw [hsingle]; dsimp only [blockInv]; rw [compFun_sum]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [compFun_smul, compFun_coordField_of_ne U (fun h ↦ hj (eq_of_heq (mbIdx_inj h).2).symm),
      mul_zero]
  · rw [compFun_smul, compFun_coordField_self, mul_one]

/-- Right inverse identity `X ∘ X⁻¹ = multiBlockUnit k U` in `multiBlockFManifold k U`. -/
@[simp]
theorem mul_multiBlockInv {m : ℕ} {k : Fin m → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k
    α))))}
    {X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯}
    (hX : ∀ (α : Fin m) (hα : 0 < k α) (x : U),
      compFun X (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) x ≠ 0) :
    (multiBlockFManifold k U).mul X (multiBlockInv hX) = multiBlockUnit k U := by
  rw [coordSection_ext_iff]; intro p
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  have hα : 0 < k α := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  rw [compFun_multiBlock_mul, compFun_multiBlockUnit]
  have hinner (j : Fin (k α)) :
      (∑ s : Fin (k α), if j.1 + s.1 = i.1 then
        compFun X (mbIdx k α j) * compFun (multiBlockInv hX) (mbIdx k α s) else 0) =
        if hj : j.1 ≤ i.1 then
          compFun X (mbIdx k α j) *
            multiBlockInvComp X α hα (hX α hα) (i.1 - j.1)
        else 0 := by
    split_ifs with hj
    · let s₀ : Fin (k α) := ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩
      rw [Finset.sum_eq_single s₀]
      · rw [ite_eq_left (by dsimp [s₀]; omega), compFun_multiBlockInv_eq]
      · intro s _ hs; rw [ite_eq_right_iff]; intro heq
        exact absurd (Fin.ext (by dsimp [s₀]; omega)) hs
      · intro hs; exact absurd (Finset.mem_univ s₀) hs
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [ite_eq_right_iff]; intro heq; exact absurd (by omega) hj
  simp_rw [hinner]
  have hinv0 : compFun X (mbIdx k α ⟨0, hα⟩) * multiBlockInv0 X α hα (hX α hα) = 1 := by
    ext x; rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_one, Pi.one_apply]
    exact mul_inv_cancel₀ (hX α hα x)
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [ite_eq_left hi0, Finset.sum_eq_single (⟨0, hα⟩ : Fin (k α))]
    · rw [dite_eq_left (by change (0 : ℕ) ≤ i.1; omega), show i.1 - (⟨0, hα⟩ : Fin (k α)).1 = 0 by
        change i.1 - 0 = 0; omega, multiBlockInvComp_zero_eq, hinv0]
    · intro j _ hj; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      exact dite_eq_right (by omega)
    · intro h0; exact absurd (Finset.mem_univ (⟨0, hα⟩ : Fin (k α))) h0
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hri : r + 1 = i.1 := hr.symm
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hipos.ne')]
    have hfilt :
        (∑ j : Fin (k α), if hj : j.1 ≤ i.1 then
          compFun X (mbIdx k α j) * multiBlockInvComp X α hα (hX α hα) (i.1 - j.1) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k α) ↦ j.1 ≤ i.1),
            compFun X (mbIdx k α j) * multiBlockInvComp X α hα (hX α hα) (i.1 - j.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (k α) ↦ j.1 ≤ i.1)]
      have h0 :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (k α) ↦ ¬j.1 ≤ i.1),
            if hj : j.1 ≤ i.1 then
              compFun X (mbIdx k α j) * multiBlockInvComp X α hα (hX α hα) (i.1 - j.1)
            else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ dite_eq_right (Finset.mem_filter.1 hj).2
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ dite_eq_left (Finset.mem_filter.1 hj).2
    rw [hfilt]
    have hbij :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k α) ↦ j.1 ≤ i.1),
          compFun X (mbIdx k α j) * multiBlockInvComp X α hα (hX α hα) (i.1 - j.1)) =
          ∑ s : Fin (i.1 + 1),
            compFun X (mbIdx k α ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) i.2⟩) *
              multiBlockInvComp X α hα (hX α hα) (i.1 - s.1) := by
      symm
      refine Finset.sum_bij (fun s _ ↦ ⟨s.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.2) i.2⟩)
        (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ s.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij, Fin.sum_univ_succ]
    have hfirst :
        compFun X (mbIdx k α ⟨(0 : Fin (i.1 + 1)).1,
            Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (0 : Fin (i.1 + 1)).2) i.2⟩) *
            multiBlockInvComp X α hα (hX α hα) (i.1 - (0 : Fin (i.1 + 1)).1) =
          compFun X (mbIdx k α ⟨0, hα⟩) * multiBlockInvComp X α hα (hX α hα) (r + 1) := by
      have hi0 : i.1 - (0 : Fin (i.1 + 1)).1 = r + 1 := by change i.1 - 0 = r + 1; omega
      rw [hi0]; rfl
    have htail :
        (∑ s : Fin i.1,
          compFun X (mbIdx k α ⟨s.succ.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.succ.2) i.2⟩) *
            multiBlockInvComp X α hα (hX α hα) (i.1 - s.succ.1)) =
          ∑ s ∈ Finset.Icc 1 (r + 1),
            if hs : s < k α then
              compFun X (mbIdx k α ⟨s, hs⟩) * multiBlockInvComp X α hα (hX α hα) (r + 1 - s)
            else 0 := by
      refine Finset.sum_bij (fun s _ ↦ s.1 + 1)
        (fun s _ ↦ Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun s hs ↦ ?_) fun s _ ↦ ?_
      · have h1 := (Finset.mem_Icc.1 hs).1; have h2 := (Finset.mem_Icc.1 hs).2
        refine ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · have hs_n : s.1 + 1 < k α := by omega
        rw [dite_eq_left hs_n]
        have his : i.1 - s.succ.1 = r + 1 - (s.1 + 1) := by change i.1 - (s.1 + 1) = _; omega
        rw [his]; rfl
    rw [hfirst, htail, multiBlockInvComp_succ_eq, neg_mul, mul_neg, ← mul_assoc, hinv0, one_mul,
      neg_add_cancel]

/-- Left inverse identity `X⁻¹ ∘ X = multiBlockUnit k U` in `multiBlockFManifold k U`. -/
@[simp]
theorem multiBlockInv_mul {m : ℕ} {k : Fin m → ℕ} {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k
    α))))}
    {X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯}
    (hX : ∀ (α : Fin m) (hα : 0 < k α) (x : U),
      compFun X (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) x ≠ 0) :
    (multiBlockFManifold k U).mul (multiBlockInv hX) X = multiBlockUnit k U := by
  rw [(multiBlockFManifold k U).mul_comm, mul_multiBlockInv hX]

/-- Exact multiplicative invertibility criterion on `multiBlockFManifold k U`:
`X` is invertible iff for every positive block `α` (`0 < k α`), `(X_{α,0})(x)` vanishes nowhere on
`U`. -/
theorem multiBlock_exists_inv_iff {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α :
    Fin m, k α)))))
    (X : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))); (EuclideanSpace ℝ (Fin (∑ α : Fin
        m, k α))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) : U → Type _)⟯) :
    (∃ Y, (multiBlockFManifold k U).mul Y X = multiBlockUnit k U) ↔
      ∀ (α : Fin m) (hα : 0 < k α) (x : U),
        compFun X (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) x ≠ 0 := by
  refine ⟨fun ⟨Y, hY⟩ α hα x hx ↦ ?_, fun hX ↦ ⟨multiBlockInv hX, multiBlockInv_mul hX⟩⟩
  have h0 := congrArg (fun Z ↦ compFun Z (mbIdx k α ⟨0, hα⟩) x) hY
  rw [compFun_multiBlock_mul, compFun_multiBlockUnit] at h0
  simp only [↓reduceIte, ContMDiffMap.coe_sum, Finset.sum_apply, apply_ite, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_zero, ContMDiffMap.coe_one, Pi.one_apply] at h0
  have hzero :
      (∑ j : Fin (k α), ∑ s : Fin (k α),
        (if j.1 + s.1 = 0 then compFun Y (mbIdx k α j) x * compFun X (mbIdx k α s) x else 0)) =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hjs
    · have hs0 : s = ⟨0, hα⟩ := Fin.ext (by
        have h1 : j.1 + s.1 = 0 := hjs
        change s.1 = 0; omega)
      rw [hs0, hx, mul_zero]
    · rfl
  have h0' :
      (∑ j : Fin (k α), ∑ s : Fin (k α),
        (if j.1 + s.1 = 0 then compFun Y (mbIdx k α j) x * compFun X (mbIdx k α s) x else 0)) =
        1 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> rfl
  rw [hzero] at h0'; exact zero_ne_one h0'

/-! #### Pointwise, Open-Locus, and Generic Regularity on Multi-Block Canonical Coordinates -/

private def multiBlockShiftOp {m : ℕ} (k : Fin m → ℕ) (u : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k
    α)))) :
    Module.End ℝ ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) where
  toFun v := (WithLp.equiv 2 (Fin (∑ α : Fin m, k α) → ℝ)).symm fun p ↦
    let ⟨α, i⟩ := (multiBlockFlatIndex k).symm p
    ∑ j : Fin (k α), ∑ s : Fin (k α),
      if j.1 + s.1 = i.1 then u (mbIdx k α j) * v (mbIdx k α s) else 0
  map_add' v w := by
    ext p; simp only [WithLp.equiv_symm_apply, PiLp.add_apply, mul_add]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  map_smul' r v := by
    ext p; simp only [WithLp.equiv_symm_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring

private theorem multiBlockShiftOp_apply {m : ℕ} (k : Fin m → ℕ) (u v : (EuclideanSpace ℝ (Fin (∑ α :
    Fin m, k α))))
    (α : Fin m) (i : Fin (k α)) :
    multiBlockShiftOp k u v (mbIdx k α i) =
      ∑ j : Fin (k α), ∑ s : Fin (k α),
        if j.1 + s.1 = i.1 then u (mbIdx k α j) * v (mbIdx k α s) else 0 := by
  dsimp [multiBlockShiftOp]
  change (match (multiBlockFlatIndex k).symm (mbIdx k α i) with
    | ⟨α, i⟩ => ∑ j : Fin (k α), ∑ s : Fin (k α),
        if j.1 + s.1 = i.1 then u (mbIdx k α j) * v (mbIdx k α s) else 0) = _
  rw [(multiBlockFlatIndex k).symm_apply_apply]

private theorem multiBlock_bundleMul_eq_conj {m : ℕ} (k : Fin m → ℕ)
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))} (x : U) :
    (tangentOpenEuclEquiv x).conj
        ((multiBlockFManifold k U).bundleMul x (multiBlockEuler k U x)).toLinearMap =
      multiBlockShiftOp k (x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) := by
  ext v p
  obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
  let B : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))); (EuclideanSpace ℝ (Fin (∑ β : Fin
      m, k β))),
      (TangentSpace ((𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))))) : U → Type _)⟯ :=
    ∑ q : Fin (∑ β : Fin m, k β),
      (ContMDiffMap.const (v q) : C^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))), U; ℝ⟯) •
          coordField U q
  have hBx : tangentOpenEuclEquiv x (B x) = v := by
    ext q; rw [tangentOpenEuclEquiv_apply, ← compFun_apply B q x]; dsimp [B]
    rw [compFun_sum, Finset.sum_eq_single q]
    · rw [compFun_smul, compFun_coordField_self, mul_one]; rfl
    · intro r _ hr; rw [compFun_smul, compFun_coordField_of_ne U hr.symm, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hLHS :
      ((tangentOpenEuclEquiv x).conj
          ((multiBlockFManifold k U).bundleMul x (multiBlockEuler k U x)).toLinearMap) v
          (mbIdx k α i) =
        ∑ j : Fin (k α), ∑ s : Fin (k α),
          if j.1 + s.1 = i.1 then
            compFun (multiBlockEuler k U) (mbIdx k α j) x * compFun B (mbIdx k α s) x
          else 0 := by
    change tangentOpenEuclEquiv x
        ((multiBlockFManifold k U).bundleMul x (multiBlockEuler k U x)
          ((tangentOpenEuclEquiv x).symm v)) (mbIdx k α i) = _
    rw [← hBx, LinearEquiv.symm_apply_apply, (multiBlockFManifold k U).bundleMul_apply,
      tangentOpenEuclEquiv_apply, ← compFun_apply _ (mbIdx k α i) x, compFun_multiBlock_mul]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, apply_ite, ContMDiffMap.coe_mul,
      ContMDiffMap.coe_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> rfl
  rw [hLHS, multiBlockShiftOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hBs : compFun B (mbIdx k α s) x = v (mbIdx k α s) := by
    have h' := congrArg (fun w : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) ↦ w (mbIdx k α s)) hBx
    rw [tangentOpenEuclEquiv_apply, ← compFun_apply B (mbIdx k α s) x] at h'; exact h'
  rw [compFun_multiBlockEuler, coordFun_apply, hBs]

private def multiBlockProjectEucl {m : ℕ} (k : Fin m → ℕ) (α : Fin m) :
    (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (k α))) where
  toFun v := (WithLp.equiv 2 (Fin (k α) → ℝ)).symm fun i ↦ v (mbIdx k α i)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private theorem multiBlockProjectEucl_apply {m : ℕ} (k : Fin m → ℕ) (α : Fin m)
    (v : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (i : Fin (k α)) :
    multiBlockProjectEucl k α v i = v (mbIdx k α i) := rfl

private def multiBlockEmbedEucl {m : ℕ} (k : Fin m → ℕ) (α : Fin m) :
    (EuclideanSpace ℝ (Fin (k α))) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) where
  toFun w := (WithLp.equiv 2 (Fin (∑ β : Fin m, k β) → ℝ)).symm fun p ↦
    let ⟨β, i⟩ := (multiBlockFlatIndex k).symm p
    if h : β = α then w (h ▸ i) else 0
  map_add' w₁ w₂ := by
    ext p; simp only [WithLp.equiv_symm_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' r w := by
    ext p; simp only [WithLp.equiv_symm_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private theorem multiBlockEmbedEucl_apply_same {m : ℕ} (k : Fin m → ℕ) (α : Fin m)
    (w : (EuclideanSpace ℝ (Fin (k α)))) (i : Fin (k α)) :
    multiBlockEmbedEucl k α w (mbIdx k α i) = w i := by
  dsimp [multiBlockEmbedEucl]
  change (match (multiBlockFlatIndex k).symm (mbIdx k α i) with
    | ⟨β, j⟩ => if h : β = α then w (h ▸ j) else 0) = w i
  rw [(multiBlockFlatIndex k).symm_apply_apply]; simp

private theorem multiBlockEmbedEucl_apply_ne {m : ℕ} (k : Fin m → ℕ) {α β : Fin m} (h : β ≠ α)
    (w : (EuclideanSpace ℝ (Fin (k α)))) (i : Fin (k β)) :
    multiBlockEmbedEucl k α w (mbIdx k β i) = 0 := by
  dsimp [multiBlockEmbedEucl]
  change (match (multiBlockFlatIndex k).symm (mbIdx k β i) with
    | ⟨γ, j⟩ => if h' : γ = α then w (h' ▸ j) else 0) = 0
  rw [(multiBlockFlatIndex k).symm_apply_apply]; simp [h]

private def multiBlockProdEquiv {m : ℕ} (k : Fin m → ℕ) :
    (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) ≃ₗ[ℝ] (α : Fin m) → (EuclideanSpace ℝ (Fin (k α)))
        where
  toFun v α := multiBlockProjectEucl k α v
  invFun w := ∑ α : Fin m, multiBlockEmbedEucl k α (w α)
  map_add' _ _ := by ext α i; rfl
  map_smul' _ _ := by ext α i; rfl
  left_inv v := by
    ext p; obtain ⟨⟨α, i⟩, rfl⟩ := (multiBlockFlatIndex k).surjective p
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single α]
    · exact multiBlockEmbedEucl_apply_same k α _ i
    · intro β _ hβ; exact multiBlockEmbedEucl_apply_ne k hβ.symm _ i
    · intro hα; exact absurd (Finset.mem_univ α) hα
  right_inv w := by
    ext α i; rw [multiBlockProjectEucl_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single α]
    · exact multiBlockEmbedEucl_apply_same k α (w α) i
    · intro β _ hβ; exact multiBlockEmbedEucl_apply_ne k hβ.symm (w β) i
    · intro hα; exact absurd (Finset.mem_univ α) hα

private theorem multiBlockProjectEucl_intertwine {m : ℕ} (k : Fin m → ℕ)
    (u : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (α : Fin m) (v : (EuclideanSpace ℝ (Fin (∑ β :
        Fin m, k β)))) :
    multiBlockProjectEucl k α (multiBlockShiftOp k u v) =
      singleBlockShiftOp (k α) (multiBlockProjectEucl k α u) (multiBlockProjectEucl k α v) := by
  ext i; rw [multiBlockProjectEucl_apply, multiBlockShiftOp_apply, singleBlockShiftOp_apply]; rfl

private theorem multiBlockProjectEucl_pow_aeval {m : ℕ} (k : Fin m → ℕ)
    (u : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (α : Fin m) (p : ℝ[X]) (v : (EuclideanSpace ℝ
        (Fin (∑ β : Fin m, k β)))) :
    multiBlockProjectEucl k α (aeval (multiBlockShiftOp k u) p v) =
      aeval (singleBlockShiftOp (k α) (multiBlockProjectEucl k α u)) p
        (multiBlockProjectEucl k α v) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, map_smul]
    congr 1
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
        multiBlockProjectEucl_intertwine, ih]

/-- **Pointwise regularity characterization on `multiBlockFManifold k U`**:
`multiBlockEuler k U` is regular at `x` iff:
1. every block `α` with `1 < k α` has nonzero subdiagonal coordinate `x_{α,1} ≠ 0`, and
2. all positive-size blocks have pairwise distinct diagonal eigenvalues `x_{α,0} ≠ x_{β,0}`. -/
theorem multiBlock_isRegularAt_iff {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) (x : U) :
    (multiBlockFManifold k U).IsRegularAt (multiBlockEuler k U) x ↔
      (∀ (α : Fin m) (h2 : 1 < k α),
        (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (multiBlockFlatIndex k ⟨α, ⟨1, h2⟩⟩) ≠ 0)
            ∧
      (∀ {α β : Fin m} (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
        (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (multiBlockFlatIndex k ⟨α, ⟨0, hα⟩⟩) ≠
          (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (multiBlockFlatIndex k ⟨β, ⟨0, hβ⟩⟩)) :=
              by
  rw [(multiBlockFManifold k U).isRegularAt_iff_isCyclicVector
      (multiBlockUnit_isIdentitySection k U)]
  let eqv := tangentOpenEuclEquiv x
  let L := ((multiBlockFManifold k U).bundleMul x (multiBlockEuler k U x)).toLinearMap
  have hconj : eqv.conj L = multiBlockShiftOp k (x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) :=
    multiBlock_bundleMul_eq_conj k x
  rw [← eqv.isCyclicVector_conj_iff (f := L) (v := multiBlockUnit k U x), hconj]
  let S := multiBlockShiftOp k (x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))
  let e₀ : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) := eqv (multiBlockUnit k U x)
  have he₀_block (α : Fin m) (i : Fin (k α)) :
      multiBlockProjectEucl k α e₀ i = if i.1 = 0 then 1 else 0 := by
    rw [multiBlockProjectEucl_apply, show e₀ = eqv (multiBlockUnit k U x) from rfl,
      tangentOpenEuclEquiv_apply, ← compFun_apply (multiBlockUnit k U) (mbIdx k α i) x,
      compFun_multiBlockUnit]
    split_ifs <;> rfl
  let S_blk (α : Fin m) := singleBlockShiftOp (k α) (multiBlockProjectEucl k α
    (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))))
  let e_blk (α : Fin m) := multiBlockProjectEucl k α e₀
  have hfin_eq : Module.finrank ℝ ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) = ∑ α : Fin m, k α
      :=
    finrank_euclideanSpace_fin
  refine ⟨fun hCyc ↦ ⟨fun α h2 ↦ ?_, fun {α β} hα hβ hne heq ↦ ?_⟩, fun ⟨hsub, hdist⟩ ↦ ?_⟩
  · have hinter : multiBlockProjectEucl k α ∘ₗ S = S_blk α ∘ₗ multiBlockProjectEucl k α := by
      ext v i
      exact congrArg (fun w : (EuclideanSpace ℝ (Fin (k α))) ↦ w i)
        (multiBlockProjectEucl_intertwine k (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) α v)
    have hsurj : Function.Surjective (multiBlockProjectEucl k α) := fun w ↦
      ⟨multiBlockEmbedEucl k α w, by ext i; exact multiBlockEmbedEucl_apply_same k α w i⟩
    have hblk_cyc : (S_blk α).IsCyclicVector (e_blk α) :=
      hCyc.map_of_surjective hinter hsurj
    have hα0 : 0 < k α := lt_trans zero_lt_one h2
    intro hx1
    let T_α := S_blk α - (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨0, hα0⟩) •
      (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k α)))))
    have hT_sub : T_α.krylovSubmodule (e_blk α) ≤
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨1, h2⟩ : Fin (k α))) := by
      rw [Module.End.krylovSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]; change (((T_α ^ r) (e_blk α)) ⟨1, h2⟩) = 0
      rcases r with _ | r
      · rw [pow_zero, one_apply_eq_self, he₀_block]; simp
      · rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · subst hr0
          have h := singleBlockShiftOp_sub_smul_pow_basis_zero (k α) hα0
            (multiBlockProjectEucl k α (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))))) h2 (e_blk
                α)
            (he₀_block α) 1 ⟨1, h2⟩ h2
          rw [ite_eq_left rfl, multiBlockProjectEucl_apply] at h
          change ((T_α ^ (0 + 1)) (e_blk α)) ⟨1, h2⟩ =
            ((x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (multiBlockFlatIndex k ⟨α, ⟨1, h2⟩⟩))
                ^ 1 at h
          rw [hx1, zero_pow one_ne_zero] at h; exact h
        · exact singleBlockShiftOp_sub_smul_pow_coord (k α) hα0
            (multiBlockProjectEucl k α (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))))) (e_blk α)
                (r + 1)
            ⟨1, h2⟩ (by dsimp; omega)
    have hS_le : (S_blk α).krylovSubmodule (e_blk α) ≤ T_α.krylovSubmodule (e_blk α) := by
      rw [Module.End.krylovSubmodule_def, Submodule.span_le]; rintro _ ⟨r, rfl⟩
      have hcomm : Commute T_α ((x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨0,
          hα0⟩) •
          (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k α)))))) := by
        rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right _ _
      have hS_eq : S_blk α = T_α + (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨0,
          hα0⟩) •
          (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k α))))) := by
        dsimp [T_α]; abel
      change ((S_blk α) ^ r) (e_blk α) ∈ T_α.krylovSubmodule (e_blk α)
      rw [hS_eq, hcomm.add_pow, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, _root_.smul_pow, one_pow, LinearMap.smul_apply,
        one_apply_eq_self, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [natCast_apply_eq_smul, map_nsmul]
      exact nsmul_mem (Module.End.pow_apply_mem_krylovSubmodule _ _ _) _
    have hker := (Module.End.isCyclicVector_def _ _).1 hblk_cyc ▸ hS_le.trans hT_sub
    have hmem : EuclideanSpace.basisFun (Fin (k α)) ℝ ⟨1, h2⟩ ∈
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (⟨1, h2⟩ : Fin (k α))) :=
      hker Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (EuclideanSpace.basisFun (Fin (k α)) ℝ ⟨1, h2⟩) ⟨1, h2⟩ = 0 at hmem
    rw [EuclideanSpace.basisFun_apply, PiLp.single_eq_same] at hmem; exact one_ne_zero hmem
  · let lam0 := (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩)
    let q : ℝ[X] := (X - C lam0) ^ (max (k α) (k β))
    have hq_nilp_α : aeval (S_blk α) q (e_blk α) = 0 := by
      have hnil : (S_blk α - lam0 • (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k α)))))) ^ (k α) = 0
          :=
        singleBlockShiftOp_sub_smul_pow_eq_zero (k α) hα _
      have hpow : (S_blk α - lam0 • (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k α)))))) ^ max (k α)
          (k β) = 0 := by
        rw [← Nat.add_sub_of_le (le_max_left (k α) (k β)), pow_add, hnil, zero_mul]
      dsimp [q]; rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hpow,
        LinearMap.zero_apply]
    have hq_nilp_β : aeval (S_blk β) q (e_blk β) = 0 := by
      have hnil : (S_blk β - lam0 • (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k β)))))) ^ (k β) = 0
          := by
        have hlam :
            lam0 = (multiBlockProjectEucl k β (x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ))))) ⟨0,
                hβ⟩ := heq
        have hnil0 := singleBlockShiftOp_sub_smul_pow_eq_zero (k β) hβ
          (multiBlockProjectEucl k β (x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))))
        change (S_blk β -
            ((multiBlockProjectEucl k β (x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ))))) ⟨0, hβ⟩)
                •
              (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k β)))))) ^ (k β) = 0 at hnil0
        rwa [← hlam] at hnil0
      have hpow : (S_blk β - lam0 • (1 : Module.End ℝ ((EuclideanSpace ℝ (Fin (k β)))))) ^ max (k α)
          (k β) = 0 := by
        rw [← Nat.add_sub_of_le (le_max_right (k α) (k β)), pow_add, hnil, zero_mul]
      dsimp [q]; rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hpow,
        LinearMap.zero_apply]
    let Q_prod : ℝ[X] := ∏ γ : Fin m,
      if hγ : 0 < k γ ∧ γ ≠ α ∧ γ ≠ β then
        (X - C ((x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))) (mbIdx k γ ⟨0, hγ.1⟩))) ^ k γ
      else 1
    have hQ_ann : aeval S (q * Q_prod) e₀ = 0 := by
      apply (multiBlockProdEquiv k).injective
      ext γ i'
      have hproj : multiBlockProjectEucl k γ (aeval S (q * Q_prod) e₀) = 0 := by
        rw [multiBlockProjectEucl_pow_aeval]
        by_cases hγ0 : k γ = 0
        · have : IsEmpty (Fin (k γ)) := Fin.isEmpty_iff.2 hγ0
          have hsub : Subsingleton ((EuclideanSpace ℝ (Fin (k γ)))) := inferInstance
          exact hsub.elim _ _
        · have hγpos : 0 < k γ := Nat.pos_of_ne_zero hγ0
          by_cases hγα : γ = α
          · subst hγα; rw [mul_comm q Q_prod, map_mul, mul_apply_eq_comp, hq_nilp_α, map_zero]
          · by_cases hγβ : γ = β
            · subst hγβ; rw [mul_comm q Q_prod, map_mul, mul_apply_eq_comp, hq_nilp_β, map_zero]
            · have hdvd : (X - C ((x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))) (mbIdx k γ ⟨0,
                hγpos⟩))) ^
                  k γ ∣ Q_prod := by
                have hmem := Finset.dvd_prod_of_mem (fun δ : Fin m ↦
                  if hδ : 0 < k δ ∧ δ ≠ α ∧ δ ≠ β then
                    (X - C ((x : (EuclideanSpace ℝ (Fin (∑ ε : Fin m, k ε)))) (mbIdx k δ ⟨0,
                        hδ.1⟩))) ^ k δ
                  else 1) (Finset.mem_univ γ)
                rwa [dite_eq_left ⟨hγpos, hγα, hγβ⟩] at hmem
              obtain ⟨R, hR⟩ := hdvd
              rw [hR, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp]
              have hnil := singleBlockShiftOp_sub_smul_pow_eq_zero (k γ) hγpos
                (multiBlockProjectEucl k γ (x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))))
              have haev : aeval (S_blk γ)
                  ((X - C ((x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))) (mbIdx k γ ⟨0,
                      hγpos⟩))) ^ k γ) =
                  0 := by
                rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]; exact hnil
              rw [haev, LinearMap.zero_apply, map_zero]
      exact congrArg (fun w : (EuclideanSpace ℝ (Fin (k γ))) ↦ w i') hproj
    have hmem_ann : q * Q_prod ∈ S.krylovAnnihilator e₀ :=
      Module.End.mem_krylovAnnihilator_iff.2 hQ_ann
    have hdeg_le : (q * Q_prod).natDegree < ∑ γ : Fin m, k γ := by
      have hdeg_q : q.natDegree = max (k α) (k β) := by
        dsimp [q]; rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      have hdeg_prod : Q_prod.natDegree ≤ ∑ γ ∈ (Finset.univ.erase α).erase β, k γ := by
        dsimp [Q_prod]
        calc (∏ γ : Fin m, if hγ : 0 < k γ ∧ γ ≠ α ∧ γ ≠ β then
                (X - C ((x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))) (mbIdx k γ ⟨0, hγ.1⟩))) ^
                    k γ
                else 1).natDegree
          _ ≤ ∑ γ : Fin m, (if hγ : 0 < k γ ∧ γ ≠ α ∧ γ ≠ β then
                (X - C ((x : (EuclideanSpace ℝ (Fin (∑ δ : Fin m, k δ)))) (mbIdx k γ ⟨0, hγ.1⟩))) ^
                    k γ
                else 1).natDegree := natDegree_prod_le _ _
          _ = ∑ γ : Fin m, if 0 < k γ ∧ γ ≠ α ∧ γ ≠ β then k γ else 0 := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            split_ifs with hγ
            · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
            · simp
          _ ≤ ∑ γ ∈ (Finset.univ.erase α).erase β, k γ := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun γ : Fin m ↦ 0 < k γ ∧ γ ≠ α ∧ γ ≠ β)]
            have h0 : (∑ γ ∈ Finset.univ.filter (fun γ : Fin m ↦ ¬(0 < k γ ∧ γ ≠ α ∧ γ ≠ β)),
                if 0 < k γ ∧ γ ≠ α ∧ γ ≠ β then k γ else 0) = 0 :=
              Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right (Finset.mem_filter.1 hγ).2
            rw [h0, add_zero]
            refine le_trans (Finset.sum_le_sum fun γ hγ ↦ ?_)
              (Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ ↦ by
                  have h := (Finset.mem_filter.1 hγ).2
                  exact Finset.mem_erase.2 ⟨h.2.2, Finset.mem_erase.2 ⟨h.2.1, Finset.mem_univ _⟩⟩)
                fun _ _ _ ↦ Nat.zero_le _)
            rw [ite_eq_left (Finset.mem_filter.1 hγ).2]
      have hmon_q : q.Monic := (monic_X_sub_C lam0).pow _
      have hmon_prod : Q_prod.Monic := monic_prod_of_monic _ _ fun γ _ ↦ by
        split_ifs
        · exact (monic_X_sub_C _).pow _
        · exact monic_one
      have hdeg_mul : (q * Q_prod).natDegree = q.natDegree + Q_prod.natDegree :=
        natDegree_mul' (by
          rw [hmon_q.leadingCoeff, hmon_prod.leadingCoeff, mul_one]; exact one_ne_zero)
      have hsum_split :
          ∑ γ : Fin m, k γ = k α + k β + ∑ γ ∈ (Finset.univ.erase α).erase β, k γ := by
        rw [← Finset.add_sum_erase Finset.univ k (Finset.mem_univ α),
          ← Finset.add_sum_erase (Finset.univ.erase α) k
            (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ β⟩)]
        ring
      have hmin_pos : 0 < min (k α) (k β) := lt_min hα hβ
      have hmax_lt : max (k α) (k β) < k α + k β := by omega
      rw [hdeg_mul, hdeg_q, hsum_split]; omega
    have hdiv_minpoly : minpoly ℝ S ∣ q * Q_prod := by
      refine minpoly.dvd ℝ S ?_
      rw [← RingHom.mem_ker, ← hCyc.krylovAnnihilator_eq_ker_aeval]
      exact hmem_ann
    have hq_ne_zero : q * Q_prod ≠ 0 := by
      have hmon : (q * Q_prod).Monic := ((monic_X_sub_C lam0).pow _).mul
        (monic_prod_of_monic _ _ fun γ _ ↦ by
          split_ifs
          · exact (monic_X_sub_C _).pow _
          · exact monic_one)
      exact hmon.ne_zero
    have hmin_le := natDegree_le_of_dvd hdiv_minpoly hq_ne_zero
    have hmin_eq : (minpoly ℝ S).natDegree = ∑ γ : Fin m, k γ :=
      hCyc.natDegree_minpoly_eq_finrank.trans hfin_eq
    omega
  · let q_blk : Fin m → ℝ[X] := fun α ↦
      if hα : 0 < k α then
        (X - C ((x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩))) ^ k α
      else 1
    let Q : ℝ[X] := ∏ α : Fin m, q_blk α
    have hann_le : S.krylovAnnihilator e₀ ≤ Ideal.span {Q} := by
      intro p hp
      rw [Module.End.mem_krylovAnnihilator_iff] at hp; rw [Ideal.mem_span_singleton]
      have hdvd_all : ∀ α : Fin m, q_blk α ∣ p := fun α ↦ by
        dsimp [q_blk]; split_ifs with hα
        · have hp_blk : aeval (S_blk α) p (e_blk α) = 0 := by
            have h0 := congrArg (multiBlockProjectEucl k α) hp
            rwa [multiBlockProjectEucl_pow_aeval, map_zero] at h0
          have hann := singleBlockShiftOp_krylovAnnihilator hα
            (multiBlockProjectEucl k α (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))))
            (e_blk α) (he₀_block α) fun h2 ↦ hsub α h2
          have hmem : p ∈ (S_blk α).krylovAnnihilator (e_blk α) :=
            Module.End.mem_krylovAnnihilator_iff.2 hp_blk
          rw [hann, Ideal.mem_span_singleton] at hmem; exact hmem
        · exact one_dvd p
      have hpair : Pairwise (fun α β ↦ IsCoprime (q_blk α) (q_blk β)) := fun α β hne ↦ by
        dsimp [q_blk]; split_ifs with hα hβ hβ
        · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (hdist hα hβ hne)).isUnit).pow
        · exact isCoprime_one_right
        · exact isCoprime_one_left
        · exact isCoprime_one_right
      exact Finset.prod_dvd_of_coprime (hpair.set_pairwise _) fun α _ ↦ hdvd_all α
    have hQ_ann : Q ∈ S.krylovAnnihilator e₀ := by
      rw [Module.End.mem_krylovAnnihilator_iff]
      apply (multiBlockProdEquiv k).injective; ext α i'
      have hproj : multiBlockProjectEucl k α (aeval S Q e₀) = 0 := by
        rw [multiBlockProjectEucl_pow_aeval]
        by_cases hα0 : k α = 0
        · have : IsEmpty (Fin (k α)) := Fin.isEmpty_iff.2 hα0
          have hsub : Subsingleton ((EuclideanSpace ℝ (Fin (k α)))) := inferInstance
          exact hsub.elim _ _
        · have hα : 0 < k α := Nat.pos_of_ne_zero hα0
          have hdvd : q_blk α ∣ Q := Finset.dvd_prod_of_mem q_blk (Finset.mem_univ α)
          obtain ⟨R, hR⟩ := hdvd; rw [hR, map_mul, mul_apply_eq_comp]
          dsimp [q_blk]; rw [dite_eq_left hα]
          have haev : aeval (S_blk α)
              ((X - C ((x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩))) ^ k
                  α) = 0 := by
            rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
            exact singleBlockShiftOp_sub_smul_pow_eq_zero (k α) hα _
          rw [haev, LinearMap.zero_apply]
      exact congrArg (fun w : (EuclideanSpace ℝ (Fin (k α))) ↦ w i') hproj
    have hann_eq : S.krylovAnnihilator e₀ = Ideal.span {Q} :=
      le_antisymm hann_le (Ideal.span_le.2 (Set.singleton_subset_iff.2 hQ_ann))
    have hQ_deg : Q.natDegree = ∑ α : Fin m, k α := by
      have hmon : ∀ α ∈ (Finset.univ : Finset (Fin m)), (q_blk α).Monic := fun α _ ↦ by
        dsimp [q_blk]; split_ifs
        · exact (monic_X_sub_C _).pow _
        · exact monic_one
      rw [natDegree_prod_of_monic (f := q_blk) (s := Finset.univ) hmon]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp [q_blk]; split_ifs with hα
      · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      · simp; omega
    have hfin : Module.finrank ℝ (S.krylovSubmodule e₀) =
        Module.finrank ℝ ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) := by
      rw [← (S.krylovQuotientEquiv e₀).finrank_eq,
        ((Submodule.quotEquivOfEq _ _ hann_eq).restrictScalars ℝ).finrank_eq,
        _root_.finrank_quotient_span_eq_natDegree, hQ_deg, hfin_eq]
    exact (Module.End.isCyclicVector_def S e₀).2 (Submodule.eq_top_of_finrank_eq hfin)

/-- Open regularity locus inside `U ⊆ EuclideanSpace ℝ (Fin (∑ α, k α))` for
`multiBlockFManifold k U`: nonvanishing of each `x_{α,1}` (`1 < k α`) and pairwise distinctness
of eigenvalues `x_{α,0}` (`0 < k α`). -/
def multiBlockRegularLocus {m : ℕ} (k : Fin m → ℕ) (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m,
    k α))))) :
    Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) where
  carrier := {x ∈ (U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) |
    (∀ (α : Fin m) (h2 : 1 < k α), x (mbIdx k α ⟨1, h2⟩) ≠ 0) ∧
    (∀ {α β : Fin m} (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
      x (mbIdx k α ⟨0, hα⟩) ≠ x (mbIdx k β ⟨0, hβ⟩))}
  is_open' := by
    have h1 : IsOpen {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
        ∀ (α : Fin m) (h2 : 1 < k α), x (mbIdx k α ⟨1, h2⟩) ≠ 0} := by
      have heq : {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
            ∀ (α : Fin m) (h2 : 1 < k α), x (mbIdx k α ⟨1, h2⟩) ≠ 0} =
          ⋂ α : Fin m, {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
            ∀ h2 : 1 < k α, x (mbIdx k α ⟨1, h2⟩) ≠ 0} := by ext x; simp
      rw [heq]; refine isOpen_iInter_of_finite fun α ↦ ?_
      by_cases h2 : 1 < k α
      · have heq' : {x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) |
              ∀ h2 : 1 < k α, x (mbIdx k α ⟨1, h2⟩) ≠ 0} =
            {x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) |
              x (mbIdx k α ⟨1, h2⟩) ≠ 0} := by
          ext x; simp [h2]
        rw [heq']
        exact isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k α ⟨1, h2⟩)).continuous
      · have heq' : {x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) |
              ∀ h2 : 1 < k α, x (mbIdx k α ⟨1, h2⟩) ≠ 0} = Set.univ := by ext x; simp [h2]
        rw [heq']; exact isOpen_univ
    have h2 : IsOpen {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
        ∀ {α β : Fin m} (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
          x (mbIdx k α ⟨0, hα⟩) ≠ x (mbIdx k β ⟨0, hβ⟩)} := by
      have heq : {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
            ∀ {α β : Fin m} (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
              x (mbIdx k α ⟨0, hα⟩) ≠ x (mbIdx k β ⟨0, hβ⟩)} =
          ⋂ p : Fin m × Fin m, {x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))) |
            ∀ (hα : 0 < k p.1) (hβ : 0 < k p.2), p.1 ≠ p.2 →
              x (mbIdx k p.1 ⟨0, hα⟩) ≠ x (mbIdx k p.2 ⟨0, hβ⟩)} := by
        ext x; simp [Prod.forall]
      rw [heq]; refine isOpen_iInter_of_finite fun ⟨α, β⟩ ↦ ?_
      by_cases hcond : 0 < k α ∧ 0 < k β ∧ α ≠ β
      · rcases hcond with ⟨hα, hβ, hne⟩
        have heq' : {x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ))) |
              ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
                x (mbIdx k α ⟨0, hα⟩) ≠ x (mbIdx k β ⟨0, hβ⟩)} =
            {x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ))) |
              x (mbIdx k α ⟨0, hα⟩) - x (mbIdx k β ⟨0, hβ⟩) ≠ 0} := by
          ext x; simp [hα, hβ, hne, sub_ne_zero]
        rw [heq']
        exact isOpen_ne.preimage
          ((EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k α ⟨0, hα⟩)).continuous.sub
            (EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k β ⟨0, hβ⟩)).continuous)
      · have heq' : {x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ))) |
              ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
                x (mbIdx k α ⟨0, hα⟩) ≠ x (mbIdx k β ⟨0, hβ⟩)} = Set.univ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro hα hβ hne; exact absurd ⟨hα, hβ, hne⟩ hcond
        rw [heq']; exact isOpen_univ
    exact U.isOpen.inter (h1.inter h2)

/-- Membership in `multiBlockRegularLocus` characterizes pointwise regularity of
`(multiBlockFManifold k U, multiBlockEuler k U)`. -/
theorem mem_multiBlockRegularLocus_iff {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) (x : U) :
    (x : (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ∈ multiBlockRegularLocus k U ↔
      (multiBlockFManifold k U).IsRegularAt (multiBlockEuler k U) x := by
  rw [multiBlock_isRegularAt_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩

/-- When `U` satisfies the open regularity conditions on every point, `(multiBlockFManifold k U,
multiBlockEuler k U)` is everywhere regular on `U`. -/
theorem multiBlock_isRegular_of_subset_locus {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) (hU : U ≤ multiBlockRegularLocus k U)
        :
    (multiBlockFManifold k U).IsRegular (multiBlockEuler k U) := by
  rw [FManifold.isRegular_iff]; intro x
  exact (mem_multiBlockRegularLocus_iff k U x).1 (hU x.2)

private theorem dense_iInter_of_isOpen_finite {X : Type*} [TopologicalSpace X] {α : Type*}
    [Finite α] (A : α → Set X) (ho : ∀ a, IsOpen (A a)) (hd : ∀ a, Dense (A a)) :
    Dense (⋂ a, A a) := by
  classical
  have hfin : ∀ s : Finset α, Dense (⋂ a ∈ s, A a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dense_univ]
    | insert a s ha ih =>
      rw [Finset.set_biInter_insert]
      exact (hd a).inter_of_isOpen_left ih (ho a)
  have : Fintype α := Fintype.ofFinite α
  convert hfin Finset.univ
  ext x; simp

/-- For any open `U ⊆ EuclideanSpace ℝ (Fin (∑ α, k α))`, `(multiBlockFManifold k U,
multiBlockEuler k U)` is generically regular: the regular points form a dense open subset of `U`. -/
theorem multiBlock_isGenericallyRegular {m : ℕ} (k : Fin m → ℕ)
    (U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) :
    (multiBlockFManifold k U).IsGenericallyRegular (multiBlockEuler k U) := by
  rw [isGenericallyRegular_iff]
  let S_reg : Set U := {x : U | (multiBlockFManifold k U).IsRegularAt (multiBlockEuler k U) x}
  have hS_eq : S_reg = (Subtype.val : U → (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ⁻¹'
      (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) := by
    ext x; exact (mem_multiBlockRegularLocus_iff k U x).symm
  have hS_open : IsOpen S_reg := by
    rw [hS_eq]; exact (multiBlockRegularLocus k U).isOpen.preimage continuous_subtype_val
  rw [hS_open.interior_eq, hS_eq]
  have hsub_dense (α : Fin m) (h2 : 1 < k α) :
      Dense {x : U | (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} :=
          by
    rw [Metric.dense_iff]; intro x ε hε
    by_cases hx : (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0
    · exact ⟨x, Metric.mem_ball_self hε, hx⟩
    · push Not at hx
      obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.1 U.isOpen (x : (EuclideanSpace ℝ (Fin (∑ β : Fin
          m, k β)))) x.2
      let r := min (ε / 2) (δ / 2); have hrpos : 0 < r := lt_min (half_pos hε) (half_pos hδpos)
      let y_vec : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β))) :=
        (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) + r • EuclideanSpace.single (mbIdx k α ⟨1,
            h2⟩) 1
      have hdist_y : dist y_vec (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) = r := by
        dsimp [y_vec]; rw [add_comm, dist_add_self_left, norm_smul,
          Real.norm_of_nonneg hrpos.le, PiLp.norm_single, norm_one, mul_one]
      have hyU : y_vec ∈ U := hδU (by
        rw [Metric.mem_ball, hdist_y]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδpos))
      refine ⟨⟨y_vec, hyU⟩, ?_, ?_⟩
      · change dist y_vec (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) < ε
        rw [hdist_y]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · have hy_val : y_vec (mbIdx k α ⟨1, h2⟩) = r := by
          dsimp [y_vec]
          change (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) +
            r * (Pi.single (mbIdx k α ⟨1, h2⟩) (1 : ℝ) : Fin (∑ β : Fin m, k β) → ℝ)
              (mbIdx k α ⟨1, h2⟩) = r
          rw [Pi.single_eq_same, hx, zero_add, mul_one]
        change y_vec (mbIdx k α ⟨1, h2⟩) ≠ 0; rw [hy_val]; exact hrpos.ne'
  have hdiff_dense {α β : Fin m} (hα : 0 < k α) (hβ : 0 < k β) (hne : α ≠ β) :
      Dense {x : U | (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
        (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} := by
    rw [Metric.dense_iff]; intro x ε hε
    by_cases hx : (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
        (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)
    · exact ⟨x, Metric.mem_ball_self hε, hx⟩
    · push Not at hx
      obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.1 U.isOpen (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin
          m, k γ)))) x.2
      let r := min (ε / 2) (δ / 2); have hrpos : 0 < r := lt_min (half_pos hε) (half_pos hδpos)
      let y_vec : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ))) :=
        (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) + r • EuclideanSpace.single (mbIdx k α ⟨0,
            hα⟩) 1
      have hdist_y : dist y_vec (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) = r := by
        dsimp [y_vec]; rw [add_comm, dist_add_self_left, norm_smul,
          Real.norm_of_nonneg hrpos.le, PiLp.norm_single, norm_one, mul_one]
      have hyU : y_vec ∈ U := hδU (by
        rw [Metric.mem_ball, hdist_y]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδpos))
      have hidx_ne : mbIdx k β ⟨0, hβ⟩ ≠ mbIdx k α ⟨0, hα⟩ := fun h ↦ hne (mbIdx_inj h).1.symm
      refine ⟨⟨y_vec, hyU⟩, ?_, ?_⟩
      · change dist y_vec (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) < ε
        rw [hdist_y]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · have hyα : y_vec (mbIdx k α ⟨0, hα⟩) =
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) + r := by
          dsimp [y_vec]
          change (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) +
            r * (Pi.single (mbIdx k α ⟨0, hα⟩) (1 : ℝ) : Fin (∑ γ : Fin m, k γ) → ℝ)
              (mbIdx k α ⟨0, hα⟩) = _
          rw [Pi.single_eq_same, mul_one]
        have hyβ : y_vec (mbIdx k β ⟨0, hβ⟩) =
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩) := by
          dsimp [y_vec]
          change (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩) +
            r * (Pi.single (mbIdx k α ⟨0, hα⟩) (1 : ℝ) : Fin (∑ γ : Fin m, k γ) → ℝ)
              (mbIdx k β ⟨0, hβ⟩) = _
          rw [Pi.single_eq_of_ne hidx_ne, mul_zero, add_zero]
        change y_vec (mbIdx k α ⟨0, hα⟩) ≠ y_vec (mbIdx k β ⟨0, hβ⟩)
        rw [hyα, hyβ, hx]; exact fun h ↦ hrpos.ne' (add_eq_left.1 (by linarith))
  let A : Fin m → Set U := fun α ↦
    {x : U | ∀ h2 : 1 < k α, (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠
        0}
  let B : Fin m × Fin m → Set U := fun p ↦
    {x : U | ∀ (hα : 0 < k p.1) (hβ : 0 < k p.2), p.1 ≠ p.2 →
      (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k p.1 ⟨0, hα⟩) ≠
        (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k p.2 ⟨0, hβ⟩)}
  have hAo : ∀ α, IsOpen (A α) := fun α ↦ by
    dsimp [A]; by_cases h2 : 1 < k α
    · have hset : {x : U | ∀ h2 : 1 < k α,
            (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} =
          {x : U | (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} := by
              ext x; simp [h2]
      rw [hset]
      exact isOpen_ne.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k α ⟨1, h2⟩)).continuous.comp continuous_subtype_val)
    · have hset : {x : U | ∀ h2 : 1 < k α,
            (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} = Set.univ :=
                by
        ext x; simp [h2]
      rw [hset]; exact isOpen_univ
  have hAd : ∀ α, Dense (A α) := fun α ↦ by
    dsimp [A]; by_cases h2 : 1 < k α
    · have hset : {x : U | ∀ h2 : 1 < k α,
            (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} =
          {x : U | (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} := by
              ext x; simp [h2]
      rw [hset]; exact hsub_dense α h2
    · have hset : {x : U | ∀ h2 : 1 < k α,
            (x : (EuclideanSpace ℝ (Fin (∑ β : Fin m, k β)))) (mbIdx k α ⟨1, h2⟩) ≠ 0} = Set.univ :=
                by
        ext x; simp [h2]
      rw [hset]; exact dense_univ
  have hBo : ∀ p, IsOpen (B p) := fun ⟨α, β⟩ ↦ by
    dsimp [B]; by_cases hcond : 0 < k α ∧ 0 < k β ∧ α ≠ β
    · rcases hcond with ⟨hα, hβ, hne⟩
      have hset : {x : U | ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
              (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} =
          {x : U | (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) -
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩) ≠ 0} := by
        ext x; simp [hα, hβ, hne, sub_ne_zero]
      rw [hset]
      exact isOpen_ne.preimage
        (((EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k α ⟨0, hα⟩)).continuous.comp
            continuous_subtype_val).sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (mbIdx k β ⟨0, hβ⟩)).continuous.comp
            continuous_subtype_val))
    · have hset : {x : U | ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
              (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} = Set.univ :=
                  by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro hα hβ hne; exact absurd ⟨hα, hβ, hne⟩ hcond
      rw [hset]; exact isOpen_univ
  have hBd : ∀ p, Dense (B p) := fun ⟨α, β⟩ ↦ by
    dsimp [B]; by_cases hcond : 0 < k α ∧ 0 < k β ∧ α ≠ β
    · rcases hcond with ⟨hα, hβ, hne⟩
      have hset : {x : U | ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
              (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} =
          {x : U | (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} := by
        ext x; simp [hα, hβ, hne]
      rw [hset]; exact hdiff_dense hα hβ hne
    · have hset : {x : U | ∀ (hα : 0 < k α) (hβ : 0 < k β), α ≠ β →
            (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k α ⟨0, hα⟩) ≠
              (x : (EuclideanSpace ℝ (Fin (∑ γ : Fin m, k γ)))) (mbIdx k β ⟨0, hβ⟩)} = Set.univ :=
                  by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro hα hβ hne; exact absurd ⟨hα, hβ, hne⟩ hcond
      rw [hset]; exact dense_univ
  have hpre :
      ((Subtype.val : U → (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ⁻¹'
          (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))) =
        (⋂ α, A α) ∩ (⋂ p, B p) := by
    ext x; simp [multiBlockRegularLocus, A, B, Prod.forall]
  rw [hpre]
  exact (dense_iInter_of_isOpen_finite A hAo hAd).inter_of_isOpen_left
    (dense_iInter_of_isOpen_finite B hBo hBd) (isOpen_iInter_of_finite hAo)

/-- Whenever `U` is nonempty (e.g., `⊤`), its open regularity locus `multiBlockRegularLocus k U`
is nonempty, yielding a non-vacuous everywhere-regular multi-block `F`-manifold on
`multiBlockRegularLocus k U`. -/
theorem multiBlockRegularLocus_nonempty {m : ℕ} (k : Fin m → ℕ)
    {U : Opens ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))}
    (hU : (U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))).Nonempty) :
    (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))).Nonempty := by
  have hd : Dense ((Subtype.val : U → (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ⁻¹'
      (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))) := by
    have hgen := (isGenericallyRegular_iff _ _).1 (multiBlock_isGenericallyRegular k U)
    have hS_eq : {x : U | (multiBlockFManifold k U).IsRegularAt (multiBlockEuler k U) x} =
        (Subtype.val : U → (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ⁻¹'
          (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α))))) := by
      ext x; exact (mem_multiBlockRegularLocus_iff k U x).symm
    have hS_open : IsOpen ((Subtype.val : U → (EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))) ⁻¹'
        (multiBlockRegularLocus k U : Set ((EuclideanSpace ℝ (Fin (∑ α : Fin m, k α)))))) :=
      (multiBlockRegularLocus k U).isOpen.preimage continuous_subtype_val
    rwa [hS_eq, hS_open.interior_eq] at hgen
  have : Nonempty U := hU.to_subtype
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨x.1, hx⟩

end MultiBlockFManifold

end Papers.arxiv_2407_06368
