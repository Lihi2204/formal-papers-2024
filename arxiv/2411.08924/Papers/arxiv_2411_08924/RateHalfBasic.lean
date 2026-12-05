module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v1),
   https://arxiv.org/abs/2411.08924v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_08924.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Structural and Coding Properties of the Rate-$1/2$ Point Family $\mathcal{G}_k$

Algebraic, geometric, and coding-theoretic properties of the rate-$1/2$ point family
$\mathcal{G}_k \subseteq \mathrm{PG}(k-1, F)$ from Section 5 (`\label{sec:conj}`, Definition 5.4
`\label{def:daniella}`, `main.tex:938-958`) of Anina Gruica, Maria Montanucci, and Ferdinando
Zullo, *The Geometry of Codes for Random Access in DNA Storage* (`arXiv:2411.08924v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08924.fundIdx`, `Papers.arxiv_2411_08924.cycIdx`,
  `Papers.arxiv_2411_08924.rateHalfVec`, `Papers.arxiv_2411_08924.cyclicShift`
* `Papers.arxiv_2411_08924.hasFullProjectiveRank_rateHalfFamily`,
  `Papers.arxiv_2411_08924.rateHalfFamily_injective`
* `Papers.arxiv_2411_08924.isFundamentalBalanced_rateHalfFamily`,
  `Papers.arxiv_2411_08924.isNonFundamentalBalanced_rateHalfFamily`
* `Papers.arxiv_2411_08924.projectiveSpan_rateHalfFamily_image_eq_univ`,
  `Papers.arxiv_2411_08924.finrank_codeOfPoints_rateHalfFamily`,
  `Papers.arxiv_2411_08924.hammingMinDist_codeOfPoints_rateHalfFamily`
* `Papers.arxiv_2411_08924.mem_span_image_finset_zmod2_iff`,
  `Papers.arxiv_2411_08924.betaFRateHalf_zmod2_eq_card_filter`,
  `Papers.arxiv_2411_08924.betaNRateHalf_zmod2_eq_card_filter`

## Source correspondence

* Section 5: Definition 5.4 (`\label{def:daniella}`, `main.tex:938-945`),
  parameters $\alpha_F, \alpha_N, \beta_F, \beta_N$ (`main.tex:955-958`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

section RateHalfStructure

variable {F : Type*} [DivisionRing F] {k : ℕ}

/-- The index in $\mathrm{Fin}(2k)$ of the $i$-th fundamental point $E_i$ in $\mathcal{G}_k$. -/
def fundIdx (i : Fin k) : Fin (2 * k) := ⟨i.val, by omega⟩
theorem fundIdx_def (i : Fin k) : fundIdx i = ⟨i.val, by omega⟩ := by rfl

/-- The index in $\mathrm{Fin}(2k)$ of the $i$-th cyclic sum point $E_{i, i+1}$ in
$\mathcal{G}_k$. -/
def cycIdx (i : Fin k) : Fin (2 * k) := ⟨i.val + k, by omega⟩
theorem cycIdx_def (i : Fin k) : cycIdx i = ⟨i.val + k, by omega⟩ := by rfl

@[simp] theorem val_fundIdx (i : Fin k) : (fundIdx i).val = i.val := by rfl
@[simp] theorem val_cycIdx (i : Fin k) : (cycIdx i).val = i.val + k := by rfl

theorem fundIdx_injective : Function.Injective (fundIdx (k := k)) := fun _ _ h ↦
  Fin.ext (congr_arg (fun x : Fin (2 * k) ↦ x.val) h)

theorem cycIdx_injective : Function.Injective (cycIdx (k := k)) := fun i j h ↦ by
  have hval : i.val + k = j.val + k := congr_arg (fun x : Fin (2 * k) ↦ x.val) h
  exact Fin.ext (by omega)

@[simp] theorem fundIdx_eq_iff {i j : Fin k} : fundIdx i = fundIdx j ↔ i = j :=
  fundIdx_injective.eq_iff
@[simp] theorem cycIdx_eq_iff {i j : Fin k} : cycIdx i = cycIdx j ↔ i = j :=
  cycIdx_injective.eq_iff

theorem fundIdx_ne_cycIdx (i j : Fin k) : fundIdx i ≠ cycIdx j := fun h ↦ by
  have hval : i.val = j.val + k := congr_arg (fun x : Fin (2 * k) ↦ x.val) h; omega
theorem cycIdx_ne_fundIdx (i j : Fin k) : cycIdx i ≠ fundIdx j := (fundIdx_ne_cycIdx j i).symm

/-- Every index in $\mathrm{Fin}(2k)$ is either `fundIdx i` or `cycIdx i`. -/
theorem eq_fundIdx_or_eq_cycIdx (j : Fin (2 * k)) :
    (∃ i : Fin k, j = fundIdx i) ∨ (∃ i : Fin k, j = cycIdx i) :=
  if h : j.val < k then Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨j.val - k, by omega⟩, Fin.ext (by simp; omega)⟩

theorem rateHalfFamily_fundIdx (i : Fin k) :
    rateHalfFamily F k (fundIdx i) = fundamentalPoint F i := by simp

theorem rateHalfFamily_cycIdx (i : Fin k) :
    rateHalfFamily F k (cycIdx i) = cyclicSumPoint F i := by simp

variable (F k) in
/-- The explicit representative vector in $F^k$ of the $j$-th point of $\mathcal{G}_k$. -/
def rateHalfVec (j : Fin (2 * k)) : Fin k → F :=
  if h : j.val < k then Pi.single ⟨j.val, h⟩ (1 : F)
  else if 2 ≤ k then
    Pi.single ⟨j.val - k, by omega⟩ (1 : F) + Pi.single (cyclicSucc ⟨j.val - k, by omega⟩) (1 : F)
  else Pi.single ⟨j.val - k, by omega⟩ (1 : F)

variable (F k) in
theorem rateHalfVec_def (j : Fin (2 * k)) :
    rateHalfVec F k j = if h : j.val < k then Pi.single ⟨j.val, h⟩ (1 : F) else if 2 ≤ k then
      Pi.single ⟨j.val - k, by omega⟩ (1 : F) +
        Pi.single (cyclicSucc ⟨j.val - k, by omega⟩) (1 : F)
    else Pi.single ⟨j.val - k, by omega⟩ (1 : F) := by rfl

@[simp] theorem rateHalfVec_fundIdx (i : Fin k) :
    rateHalfVec F k (fundIdx i) = Pi.single i (1 : F) := by rw [rateHalfVec_def]; simp [i.is_lt]

theorem rateHalfVec_cycIdx (hk : 2 ≤ k) (i : Fin k) :
    rateHalfVec F k (cycIdx i) = Pi.single i (1 : F) + Pi.single (cyclicSucc i) (1 : F) := by
  rw [rateHalfVec_def]; simp only [hk, ↓reduceIte]; split_ifs with h₁
  · simp at h₁
  · congr 2 <;> { ext; simp }

theorem rateHalfVec_cycIdx_of_lt_two (hk : k < 2) (i : Fin k) :
    rateHalfVec F k (cycIdx i) = Pi.single i (1 : F) := by
  rw [rateHalfVec_def]; simp only [not_le_of_gt hk, ↓reduceIte]; split_ifs with h₁
  · simp at h₁
  · congr 1; ext; simp

theorem submodule_rateHalfFamily (j : Fin (2 * k)) :
    (rateHalfFamily F k j).submodule = F ∙ rateHalfVec F k j := by
  rw [rateHalfFamily_def, rateHalfVec_def]; split_ifs with h hk
  · exact submodule_fundamentalPoint ⟨j.val, h⟩
  · rw [cyclicSumPoint_of_two_le hk, submodule_sumFundamentalPoint]
  · rw [cyclicSumPoint_of_lt_two (lt_of_not_ge hk), submodule_fundamentalPoint]

theorem biSup_submodule_rateHalfFamily (S : Finset (Fin (2 * k))) :
    (⨆ Q ∈ rateHalfFamily F k '' (S : Set (Fin (2 * k))), Q.submodule) =
      Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))) := by
  rw [iSup_image]; refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [submodule_rateHalfFamily, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    refine le_biSup (fun x : Fin (2 * k) ↦ (rateHalfFamily F k x).submodule) hj ?_
    rw [submodule_rateHalfFamily]; exact Submodule.subset_span rfl

theorem fundamentalPoint_mem_projectiveSpan_rateHalfFamily_iff
    (i : Fin k) (S : Finset (Fin (2 * k))) :
    fundamentalPoint F i ∈ projectiveSpan (rateHalfFamily F k '' (S : Set (Fin (2 * k)))) ↔
      Pi.single i (1 : F) ∈ Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))) := by
  rw [mem_projectiveSpan_iff, biSup_submodule_rateHalfFamily, submodule_fundamentalPoint,
    Submodule.span_singleton_le_iff_mem]

theorem cyclicSumPoint_mem_projectiveSpan_rateHalfFamily_iff
    (i : Fin k) (S : Finset (Fin (2 * k))) :
    cyclicSumPoint F i ∈ projectiveSpan (rateHalfFamily F k '' (S : Set (Fin (2 * k)))) ↔
      rateHalfVec F k (cycIdx i) ∈
        Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))) := by
  rw [mem_projectiveSpan_iff, biSup_submodule_rateHalfFamily, ← rateHalfFamily_cycIdx,
    submodule_rateHalfFamily, Submodule.span_singleton_le_iff_mem]

variable (F k) in
/-- The rate-$1/2$ point family $\mathcal{G}_k$ has full projective rank $k$. -/
theorem hasFullProjectiveRank_rateHalfFamily : HasFullProjectiveRank (rateHalfFamily F k) := by
  rw [hasFullProjectiveRank_def, ← Set.univ_subset_iff,
    ← projectiveSpan_range_fundamentalPoint (F := F) (k := k)]
  refine projectiveSpan_mono ?_; rintro _ ⟨i, rfl⟩; exact ⟨fundIdx i, rateHalfFamily_fundIdx i⟩

/-- For distinct $i \ne j$ in $\mathrm{Fin}\ k$, the sum point $E_{i, j}$ is non-fundamental. -/
theorem isNonFundamentalPoint_sumFundamentalPoint {i j : Fin k} (hij : i ≠ j) :
    IsNonFundamentalPoint (sumFundamentalPoint F i j hij) := by
  rw [isNonFundamentalPoint_iff, isFundamentalPoint_iff]; rintro ⟨m, hm⟩
  rw [sumFundamentalPoint_def, fundamentalPoint_def, Projectivization.mk_eq_mk_iff'] at hm
  rcases hm with ⟨c, hc⟩; by_cases hmi : i = m
  · have hj := congr_fun hc j
    simp [Pi.single_eq_of_ne hij.symm, Pi.single_eq_same,
      Pi.single_eq_of_ne (fun h : j = m ↦ hij (hmi.trans h.symm))] at hj
  · have hi := congr_fun hc i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hmi] at hi

/-- For $k \ge 2$ and $i \in \mathrm{Fin}\ k$, $E_{i, i+1}$ is non-fundamental. -/
theorem isNonFundamentalPoint_cyclicSumPoint (hk : 2 ≤ k) (i : Fin k) :
    IsNonFundamentalPoint (cyclicSumPoint F i) := by
  rw [cyclicSumPoint_of_two_le hk]
  exact isNonFundamentalPoint_sumFundamentalPoint (F := F) (cyclicSucc_ne_self hk i).symm

theorem isFundamentalPoint_rateHalfFamily_iff (hk : 2 ≤ k) (j : Fin (2 * k)) :
    IsFundamentalPoint (rateHalfFamily F k j) ↔ j.val < k := by
  rw [rateHalfFamily_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ isFundamentalPoint_fundamentalPoint _⟩
  · exact ⟨fun hF ↦ absurd hF
      (isNonFundamentalPoint_iff.mp (isNonFundamentalPoint_cyclicSumPoint hk _)),
      fun hlt ↦ absurd hlt h⟩

theorem isNonFundamentalPoint_rateHalfFamily_iff (hk : 2 ≤ k) (j : Fin (2 * k)) :
    IsNonFundamentalPoint (rateHalfFamily F k j) ↔ k ≤ j.val := by
  rw [isNonFundamentalPoint_iff, isFundamentalPoint_rateHalfFamily_iff hk, not_lt]

private lemma sumFundamentalPoint_eq_iff {i₁ j₁ i₂ j₂ : Fin k}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    sumFundamentalPoint F i₁ j₁ h₁ = sumFundamentalPoint F i₂ j₂ h₂ ↔
      (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sumFundamentalPoint_def, sumFundamentalPoint_def, Projectivization.mk_eq_mk_iff'] at h
    rcases h with ⟨c, hc⟩
    have hmem (x : Fin k) (hx : x = i₁ ∨ x = j₁) : x = i₂ ∨ x = j₂ := by
      by_contra hnot; push Not at hnot; have hval := congr_fun hc x
      rcases hx with rfl | rfl
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne hnot.1,
          Pi.single_eq_of_ne hnot.2] at hval
      · simp [Pi.single_eq_of_ne h₁.symm, Pi.single_eq_same, Pi.single_eq_of_ne hnot.1,
          Pi.single_eq_of_ne hnot.2] at hval
    rcases hmem i₁ (Or.inl rfl) with rfl | rfl <;>
      rcases hmem j₁ (Or.inr rfl) with hEq | hEq
    · exact absurd hEq.symm h₁
    · exact Or.inl ⟨rfl, hEq⟩
    · exact Or.inr ⟨rfl, hEq⟩
    · exact absurd hEq.symm h₁
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [sumFundamentalPoint_def, sumFundamentalPoint_def]; congr 1; exact add_comm _ _

private lemma cyclicSucc_eq_and_eq_imp (hk : 3 ≤ k) {i j : Fin k}
    (h1 : i = cyclicSucc j) (h2 : cyclicSucc i = j) : False := by
  have hv1 := congr_arg (fun x : Fin k ↦ x.val) h1
  have hv2 := congr_arg (fun x : Fin k ↦ x.val) h2
  simp only [val_cyclicSucc] at hv1 hv2; have hi := i.is_lt; have hj := j.is_lt
  by_cases hj1 : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hj1] at hv1; by_cases hi1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi1] at hv2; omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv2; omega
  · rw [show j.val + 1 = k by omega, Nat.mod_self] at hv1
    rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k)] at hv2; omega

/-- For $k \ge 3$, the consecutive sum points $E_{1,2}, \dots, E_{k,1}$ are pairwise distinct. -/
theorem cyclicSumPoint_injective (hk : 3 ≤ k) :
    Function.Injective (cyclicSumPoint F (k := k)) := by
  have hk2 : 2 ≤ k := by omega
  intro i j h
  rw [cyclicSumPoint_of_two_le hk2, cyclicSumPoint_of_two_le hk2, sumFundamentalPoint_eq_iff] at h
  exact h.elim And.left fun ⟨h1, h2⟩ ↦ False.elim (cyclicSucc_eq_and_eq_imp hk h1 h2)

/-- For $k \ge 3$, the $2k$ points of $\mathcal{G}_k$ are pairwise distinct. -/
theorem rateHalfFamily_injective (hk : 3 ≤ k) :
    Function.Injective (rateHalfFamily F k) := by
  have hk2 : 2 ≤ k := by omega
  intro j₁ j₂ hEq; by_cases h₁ : j₁.val < k <;> by_cases h₂ : j₂.val < k
  · rw [rateHalfFamily_of_lt h₁, rateHalfFamily_of_lt h₂] at hEq
    exact Fin.ext (congr_arg (fun x : Fin k ↦ x.val) (fundamentalPoint_injective hEq))
  · exact absurd ((isFundamentalPoint_rateHalfFamily_iff hk2 j₂).mp
      (hEq ▸ (isFundamentalPoint_rateHalfFamily_iff (F := F) hk2 j₁).mpr h₁)) h₂
  · exact absurd ((isFundamentalPoint_rateHalfFamily_iff hk2 j₁).mp
      (hEq.symm ▸ (isFundamentalPoint_rateHalfFamily_iff (F := F) hk2 j₂).mpr h₂)) h₁
  · rw [rateHalfFamily_of_ge (not_lt.mp h₁), rateHalfFamily_of_ge (not_lt.mp h₂)] at hEq
    have hval := congr_arg (fun x : Fin k ↦ x.val) (cyclicSumPoint_injective hk hEq)
    exact Fin.ext (by dsimp at hval; omega)

/-- Cyclic shift permutation $j \mapsto (j + m) \bmod k$ on $\mathrm{Fin}\ k$. -/
def cyclicShift (m : Fin k) : Equiv.Perm (Fin k) where
  toFun j := ⟨(j.val + m.val) % k, Nat.mod_lt _ (Fin.pos m)⟩
  invFun j := ⟨(j.val + (k - m.val)) % k, Nat.mod_lt _ (Fin.pos m)⟩
  left_inv j := by
    ext; dsimp; have hm := m.is_lt
    rw [Nat.mod_add_mod, show j.val + m.val + (k - m.val) = j.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.is_lt]
  right_inv j := by
    ext; dsimp; have hm := m.is_lt
    rw [Nat.mod_add_mod, show j.val + (k - m.val) + m.val = j.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.is_lt]

@[simp] theorem val_cyclicShift (m j : Fin k) :
    (cyclicShift m j).val = (j.val + m.val) % k := by rfl

@[simp] theorem cyclicShift_zero (m : Fin k) : cyclicShift m ⟨0, Fin.pos m⟩ = m := by
  ext; rw [val_cyclicShift, Nat.zero_add, Nat.mod_eq_of_lt m.is_lt]

theorem cyclicShift_cyclicSucc (m j : Fin k) :
    cyclicShift m (cyclicSucc j) = cyclicSucc (cyclicShift m j) := by
  ext; simp only [val_cyclicShift, val_cyclicSucc, Nat.mod_add_mod]
  rw [show j.val + 1 + m.val = j.val + m.val + 1 by omega]

private def blockPermMap (σ : Equiv.Perm (Fin k)) (j : Fin (2 * k)) : Fin (2 * k) :=
  if h : j.val < k then fundIdx (σ ⟨j.val, h⟩) else cycIdx (σ ⟨j.val - k, by omega⟩)

private lemma blockPermMap_comp (σ τ : Equiv.Perm (Fin k)) (j : Fin (2 * k)) :
    blockPermMap σ (blockPermMap τ j) = blockPermMap (τ.trans σ) j := by
  dsimp only [blockPermMap]
  split_ifs with h₁ h₂ h₃
  · rfl
  · simp only [val_fundIdx] at h₂; exact absurd (τ ⟨j.val, h₁⟩).is_lt h₂
  · simp only [val_cycIdx] at h₃; omega
  · congr 1; apply congr_arg σ; ext; simp

private lemma blockPermMap_refl (j : Fin (2 * k)) : blockPermMap (Equiv.refl (Fin k)) j = j := by
  dsimp only [blockPermMap]; split_ifs with h
  · ext; simp
  · ext; simp; omega

/-- The permutation on $\mathrm{Fin}(2k)$ induced by `cyclicShift m` on $[0, k)$ and $[k, 2k)$. -/
def cyclicShiftRateHalf (m : Fin k) : Equiv.Perm (Fin (2 * k)) where
  toFun := blockPermMap (cyclicShift m)
  invFun := blockPermMap (cyclicShift m).symm
  left_inv j := by rw [blockPermMap_comp, Equiv.self_trans_symm, blockPermMap_refl]
  right_inv j := by rw [blockPermMap_comp, Equiv.symm_trans_self, blockPermMap_refl]

theorem cyclicShiftRateHalf_apply (m : Fin k) (j : Fin (2 * k)) :
    cyclicShiftRateHalf m j = if h : j.val < k then fundIdx (cyclicShift m ⟨j.val, h⟩)
      else cycIdx (cyclicShift m ⟨j.val - k, by omega⟩) := by rfl

@[simp] theorem cyclicShiftRateHalf_fundIdx (m i : Fin k) :
    cyclicShiftRateHalf m (fundIdx i) = fundIdx (cyclicShift m i) := by
  rw [cyclicShiftRateHalf_apply]; simp [i.is_lt]

@[simp] theorem cyclicShiftRateHalf_cycIdx (m i : Fin k) :
    cyclicShiftRateHalf m (cycIdx i) = cycIdx (cyclicShift m i) := by
  rw [cyclicShiftRateHalf_apply]; split_ifs with h
  · simp at h
  · congr 1; apply congr_arg (cyclicShift m); ext; simp

/-- Coordinate permutation linear equivalence on $R^k$ induced by $\sigma$. -/
def permLinearEquiv (R : Type*) [Semiring R] (σ : Equiv.Perm (Fin k)) :
    (Fin k → R) ≃ₗ[R] (Fin k → R) where
  toFun v i := v (σ.symm i)
  invFun v i := v (σ i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem permLinearEquiv_apply {R : Type*} [Semiring R] (σ : Equiv.Perm (Fin k))
    (v : Fin k → R) (i : Fin k) : permLinearEquiv R σ v i = v (σ.symm i) := by rfl

@[simp] theorem permLinearEquiv_single (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : F) :
    permLinearEquiv F σ (Pi.single i c) = Pi.single (σ i) c := by
  ext j; rw [permLinearEquiv_apply]; by_cases h : σ.symm j = i
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hEq ↦ h (by rw [hEq, σ.symm_apply_apply]))]

theorem permLinearEquiv_rateHalfVec (m : Fin k) (j : Fin (2 * k)) :
    permLinearEquiv F (cyclicShift m) (rateHalfVec F k j) =
      rateHalfVec F k (cyclicShiftRateHalf m j) := by
  rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [rateHalfVec_fundIdx, cyclicShiftRateHalf_fundIdx, rateHalfVec_fundIdx,
      permLinearEquiv_single]
  · rw [cyclicShiftRateHalf_cycIdx]; by_cases hk : 2 ≤ k
    · rw [rateHalfVec_cycIdx hk, rateHalfVec_cycIdx hk, map_add, permLinearEquiv_single,
        permLinearEquiv_single, cyclicShift_cyclicSucc]
    · rw [rateHalfVec_cycIdx_of_lt_two (lt_of_not_ge hk),
        rateHalfVec_cycIdx_of_lt_two (lt_of_not_ge hk), permLinearEquiv_single]

private lemma mem_span_rateHalfVec_image_cyclicShiftRateHalf_iff
    (m : Fin k) (S : Finset (Fin (2 * k))) (v : Fin k → F) :
    permLinearEquiv F (cyclicShift m) v ∈ Submodule.span F
      (rateHalfVec F k '' ((Finset.image (cyclicShiftRateHalf m) S : Finset _) : Set _)) ↔
      v ∈ Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))) := by
  have hspan : Submodule.span F
      (rateHalfVec F k '' ((Finset.image (cyclicShiftRateHalf m) S : Finset _) : Set _)) =
      (Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k))))).map
        (permLinearEquiv F (cyclicShift m)).toLinearMap := by
    rw [Finset.coe_image, ← Set.image_comp, LinearMap.map_span]
    congr 1; ext w; simp only [Set.mem_image, Function.comp_apply]
    exact ⟨fun ⟨j, hj, hw⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, (permLinearEquiv_rateHalfVec m j).trans hw⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hw⟩ ↦ ⟨j, hj, (permLinearEquiv_rateHalfVec m j).symm.trans hw⟩⟩
  rw [hspan, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ (permLinearEquiv F (cyclicShift m)).injective heq ▸ hw,
    fun hv ↦ ⟨v, hv, rfl⟩⟩

private lemma card_powersetCard_span_eq_of_cyclicShift (m : Fin k) (s : ℕ) (v : Fin k → F)
    [DecidablePred (fun S : Finset (Fin (2 * k)) ↦ permLinearEquiv F (cyclicShift m) v ∈
      Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))))]
    [DecidablePred (fun S : Finset (Fin (2 * k)) ↦
      v ∈ Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))))] :
    (((Finset.univ : Finset (Fin (2 * k))).powersetCard s).filter
      (fun S : Finset (Fin (2 * k)) ↦ permLinearEquiv F (cyclicShift m) v ∈
        Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))))).card =
    (((Finset.univ : Finset (Fin (2 * k))).powersetCard s).filter
      (fun S : Finset (Fin (2 * k)) ↦
        v ∈ Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))))).card := by
  classical
  symm; refine Finset.card_bij (fun S _ ↦ Finset.image (cyclicShiftRateHalf m) S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_image_of_injective _ (cyclicShiftRateHalf m).injective, hS.1,
      mem_span_rateHalfVec_image_cyclicShiftRateHalf_iff]; exact ⟨rfl, hS.2⟩
  · intro S₁ _ S₂ _ hEq; exact Finset.image_injective (cyclicShiftRateHalf m).injective hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨Finset.image (cyclicShiftRateHalf m).symm T, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_image_of_injective _ (cyclicShiftRateHalf m).symm.injective, hT.1]
    have hmap : Finset.image (cyclicShiftRateHalf m)
        (Finset.image (cyclicShiftRateHalf m).symm T) = T := by ext x; simp
    rw [← mem_span_rateHalfVec_image_cyclicShiftRateHalf_iff m, hmap]; exact ⟨rfl, hT.2⟩

/-- Every fundamental point $E_i$ satisfies
$\alpha_{E_i}(\mathcal{G}_k, s) = \alpha_F(\mathcal{G}_k, s)$. -/
theorem alpha_rateHalfFamily_fundamentalPoint_eq (i : Fin k) (s : ℕ) :
    alpha (rateHalfFamily F k) (fundamentalPoint F i) s = alphaFRateHalf F k s := by
  classical
  have hk : 0 < k := Fin.pos i
  rw [alphaFRateHalf_of_pos hk, alpha_def, alpha_def]
  simp_rw [fundamentalPoint_mem_projectiveSpan_rateHalfFamily_iff]
  have hv : Pi.single i (1 : F) =
      permLinearEquiv F (cyclicShift i) (Pi.single ⟨0, hk⟩ (1 : F)) := by
    rw [permLinearEquiv_single, cyclicShift_zero]
  conv_lhs => simp only [hv]
  exact card_powersetCard_span_eq_of_cyclicShift i s (Pi.single ⟨0, hk⟩ (1 : F))

/-- Every cyclic sum point $E_{i, i+1}$ satisfies
$\alpha_{E_{i,i+1}}(\mathcal{G}_k, s) = \alpha_N(\mathcal{G}_k, s)$. -/
theorem alpha_rateHalfFamily_cyclicSumPoint_eq (i : Fin k) (s : ℕ) :
    alpha (rateHalfFamily F k) (cyclicSumPoint F i) s = alphaNRateHalf F k s := by
  classical
  have hk : 0 < k := Fin.pos i
  rw [alphaNRateHalf_of_pos hk, alpha_def, alpha_def]
  simp_rw [cyclicSumPoint_mem_projectiveSpan_rateHalfFamily_iff]
  have hv : rateHalfVec F k (cycIdx i) =
      permLinearEquiv F (cyclicShift i) (rateHalfVec F k (cycIdx ⟨0, hk⟩)) := by
    rw [permLinearEquiv_rateHalfVec, cyclicShiftRateHalf_cycIdx, cyclicShift_zero]
  conv_lhs => simp only [hv]
  exact card_powersetCard_span_eq_of_cyclicShift i s (rateHalfVec F k (cycIdx ⟨0, hk⟩))

variable (F k) in
/-- $\mathcal{G}_k$ is balanced within the set of fundamental points. -/
theorem isFundamentalBalanced_rateHalfFamily : IsFundamentalBalanced (rateHalfFamily F k) := by
  rw [isFundamentalBalanced_def]; intro E E' hE hE' s _
  rcases isFundamentalPoint_iff.mp hE with ⟨i, rfl⟩
  rcases isFundamentalPoint_iff.mp hE' with ⟨j, rfl⟩
  rw [alpha_rateHalfFamily_fundamentalPoint_eq, alpha_rateHalfFamily_fundamentalPoint_eq]

variable (F) in
/-- For $k \ge 2$, $\mathcal{G}_k$ is balanced within its non-fundamental points. -/
theorem isNonFundamentalBalanced_rateHalfFamily (hk : 2 ≤ k) :
    IsNonFundamentalBalanced (rateHalfFamily F k) := by
  rw [isNonFundamentalBalanced_def]; intro i j hi hj s _
  rw [rateHalfFamily_of_ge ((isNonFundamentalPoint_rateHalfFamily_iff hk i).mp hi),
    rateHalfFamily_of_ge ((isNonFundamentalPoint_rateHalfFamily_iff hk j).mp hj),
    alpha_rateHalfFamily_cyclicSumPoint_eq, alpha_rateHalfFamily_cyclicSumPoint_eq]

/-- Cyclic predecessor $i \mapsto (i + k - 1) \bmod k$ on $\mathrm{Fin}\ k$. -/
def cyclicPred (i : Fin k) : Fin k := ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (Fin.pos i)⟩
theorem cyclicPred_def (i : Fin k) :
    cyclicPred i = ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (Fin.pos i)⟩ := by rfl
@[simp] theorem val_cyclicPred (i : Fin k) :
    (cyclicPred i).val = (i.val + (k - 1)) % k := by rfl

@[simp] theorem cyclicSucc_cyclicPred (i : Fin k) : cyclicSucc (cyclicPred i) = i := by
  have hk : 1 ≤ k := Fin.pos i; ext; simp only [val_cyclicSucc, val_cyclicPred, Nat.mod_add_mod]
  rw [show i.val + (k - 1) + 1 = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.is_lt]
@[simp] theorem cyclicPred_cyclicSucc (i : Fin k) : cyclicPred (cyclicSucc i) = i := by
  have hk : 1 ≤ k := Fin.pos i; ext; simp only [val_cyclicPred, val_cyclicSucc, Nat.mod_add_mod]
  rw [show i.val + 1 + (k - 1) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.is_lt]

theorem cyclicPred_ne_self (hk : 2 ≤ k) (i : Fin k) : cyclicPred i ≠ i := fun h ↦
  cyclicSucc_ne_self hk i ((cyclicSucc_cyclicPred i).symm.trans (congr_arg cyclicSucc h)).symm
theorem cyclicPred_ne_cyclicSucc (hk : 3 ≤ k) (i : Fin k) : cyclicPred i ≠ cyclicSucc i := fun h ↦
  cyclicSucc_eq_and_eq_imp hk ((cyclicSucc_cyclicPred i).symm.trans (congr_arg cyclicSucc h)) rfl

/-- For $k \ge 3$, every $S \subseteq \mathrm{Fin}(2k)$ with $|S| \ge 2k - 2$ spans
$\mathrm{PG}(k-1, F)$. -/
theorem projectiveSpan_rateHalfFamily_image_eq_univ (hk : 3 ≤ k)
    {S : Finset (Fin (2 * k))} (hS : 2 * k - 2 ≤ S.card) :
    projectiveSpan (rateHalfFamily F k '' (S : Set (Fin (2 * k)))) = Set.univ := by
  classical
  have hk2 : 2 ≤ k := by omega
  rw [← Set.univ_subset_iff, ← projectiveSpan_range_fundamentalPoint (F := F) (k := k),
    ← projectiveSpan_idem (rateHalfFamily F k '' (S : Set (Fin (2 * k))))]
  refine projectiveSpan_mono ?_; rintro _ ⟨i, rfl⟩
  rw [fundamentalPoint_mem_projectiveSpan_rateHalfFamily_iff]
  let W := Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k))))
  change Pi.single i (1 : F) ∈ W
  by_cases ha : fundIdx i ∈ S
  · rw [← rateHalfVec_fundIdx (F := F) i]; exact Submodule.subset_span ⟨fundIdx i, ha, rfl⟩
  · have hcompl_card : Sᶜ.card ≤ 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hpair : (cycIdx i ∈ S ∧ fundIdx (cyclicSucc i) ∈ S) ∨
        (cycIdx (cyclicPred i) ∈ S ∧ fundIdx (cyclicPred i) ∈ S) := by
      by_contra hnot; push Not at hnot
      obtain ⟨x, hx_pair, hxS⟩ : ∃ x, (x = cycIdx i ∨ x = fundIdx (cyclicSucc i)) ∧ x ∉ S :=
        if hb : cycIdx i ∈ S then ⟨_, Or.inr rfl, hnot.1 hb⟩ else ⟨_, Or.inl rfl, hb⟩
      obtain ⟨y, hy_pair, hyS⟩ : ∃ y,
          (y = cycIdx (cyclicPred i) ∨ y = fundIdx (cyclicPred i)) ∧ y ∉ S :=
        if hc : cycIdx (cyclicPred i) ∈ S then ⟨_, Or.inr rfl, hnot.2 hc⟩ else ⟨_, Or.inl rfl, hc⟩
      have hax : fundIdx i ≠ x := hx_pair.elim (fun h ↦ h ▸ fundIdx_ne_cycIdx i i)
        (fun h ↦ h ▸ fundIdx_injective.ne (cyclicSucc_ne_self hk2 i).symm)
      have hay : fundIdx i ≠ y := hy_pair.elim (fun h ↦ h ▸ fundIdx_ne_cycIdx i (cyclicPred i))
        (fun h ↦ h ▸ fundIdx_injective.ne (cyclicPred_ne_self hk2 i).symm)
      have hxy : x ≠ y := by
        rcases hx_pair with rfl | rfl <;> rcases hy_pair with rfl | rfl
        · exact cycIdx_injective.ne (cyclicPred_ne_self hk2 i).symm
        · exact (fundIdx_ne_cycIdx (cyclicPred i) i).symm
        · exact fundIdx_ne_cycIdx (cyclicSucc i) (cyclicPred i)
        · exact fundIdx_injective.ne (cyclicPred_ne_cyclicSucc hk i).symm
      have hsub : ({fundIdx i, x, y} : Finset (Fin (2 * k))) ⊆ Sᶜ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_compl]; rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({fundIdx i, x, y} : Finset (Fin (2 * k))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hax, hay]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      exact absurd (hcard3 ▸ Finset.card_le_card hsub) (by omega)
    rcases hpair with ⟨hb₁, hb₂⟩ | ⟨hc₁, hc₂⟩
    · have h1 : Pi.single i (1 : F) + Pi.single (cyclicSucc i) (1 : F) ∈ W := by
        rw [← rateHalfVec_cycIdx hk2 i]; exact Submodule.subset_span ⟨_, hb₁, rfl⟩
      have h2 : Pi.single (cyclicSucc i) (1 : F) ∈ W := by
        rw [← rateHalfVec_fundIdx (F := F)]; exact Submodule.subset_span ⟨_, hb₂, rfl⟩
      simpa using Submodule.sub_mem W h1 h2
    · have h1 : Pi.single (cyclicPred i) (1 : F) + Pi.single i (1 : F) ∈ W := by
        have hcyc := rateHalfVec_cycIdx (F := F) hk2 (cyclicPred i)
        rw [cyclicSucc_cyclicPred] at hcyc; rw [← hcyc]; exact Submodule.subset_span ⟨_, hc₁, rfl⟩
      have h2 : Pi.single (cyclicPred i) (1 : F) ∈ W := by
        rw [← rateHalfVec_fundIdx (F := F)]; exact Submodule.subset_span ⟨_, hc₂, rfl⟩
      simpa using Submodule.sub_mem W h1 h2

/-- For $k \ge 3$ and $s \ge 2k - 2$, every $P \in \mathrm{PG}(k-1, F)$ is recovered by all
$s$-subsets of $\mathcal{G}_k$. -/
theorem alpha_rateHalfFamily_eq_choose_of_ge {s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s)
    (P : PG k F) : alpha (rateHalfFamily F k) P s = Nat.choose (2 * k) s := by
  classical
  rw [alpha_def, Finset.filter_eq_self.mpr fun S hS ↦ ?_,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mem_powersetCard] at hS
  rw [projectiveSpan_rateHalfFamily_image_eq_univ hk (by omega)]; exact Set.mem_univ P

variable (F) in
/-- For $k \ge 3$ and $s \ge 2k - 2$, $\alpha_F(\mathcal{G}_k, s) = \binom{2k}{s}$. -/
theorem alphaFRateHalf_eq_choose_of_ge {s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    alphaFRateHalf F k s = Nat.choose (2 * k) s := by
  rw [alphaFRateHalf_of_pos (by omega)]; exact alpha_rateHalfFamily_eq_choose_of_ge hk hs _
variable (F) in
/-- For $k \ge 3$ and $s \ge 2k - 2$, $\alpha_N(\mathcal{G}_k, s) = \binom{2k}{s}$. -/
theorem alphaNRateHalf_eq_choose_of_ge {s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    alphaNRateHalf F k s = Nat.choose (2 * k) s := by
  rw [alphaNRateHalf_of_pos (by omega)]; exact alpha_rateHalfFamily_eq_choose_of_ge hk hs _
variable (F) in
/-- For $k \ge 3$ and $s \ge 2k - 2$, $\beta_F(\mathcal{G}_k, s) = 0$. -/
theorem betaFRateHalf_eq_zero_of_ge {s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    betaFRateHalf F k s = 0 := by
  rw [betaFRateHalf_def, alphaFRateHalf_eq_choose_of_ge F hk hs, Nat.sub_self]
variable (F) in
/-- For $k \ge 3$ and $s \ge 2k - 2$, $\beta_N(\mathcal{G}_k, s) = 0$. -/
theorem betaNRateHalf_eq_zero_of_ge {s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    betaNRateHalf F k s = 0 := by
  rw [betaNRateHalf_def, alphaNRateHalf_eq_choose_of_ge F hk hs, Nat.sub_self]

end RateHalfStructure

section RateHalfCode

private lemma exists_unit_smul_rateHalfVec {F : Type*} [DivisionRing F] {k : ℕ}
    (j : Fin (2 * k)) : ∃ u : F, u ≠ 0 ∧ (rateHalfFamily F k j).rep = u • rateHalfVec F k j := by
  have hmem : (rateHalfFamily F k j).rep ∈ F ∙ rateHalfVec F k j := by
    rw [← submodule_rateHalfFamily, Projectivization.submodule_eq]
    exact Submodule.subset_span rfl
  rcases Submodule.mem_span_singleton.mp hmem with ⟨u, hu⟩
  exact ⟨u, fun h0 ↦ (rateHalfFamily F k j).rep_ne_zero (by simpa [h0] using hu.symm), hu.symm⟩

private lemma vecMulLinear_rateHalfFamily_injective (F : Type*) [Field F] (k : ℕ) :
    Function.Injective (generatorMatrixOfPoints (rateHalfFamily F k)).vecMulLinear := by
  rw [injective_iff_map_eq_zero]; intro a ha; ext i
  rcases exists_unit_smul_rateHalfVec (F := F) (fundIdx i) with ⟨u, hu, hrep⟩
  have hcol := congr_fun ha (fundIdx i)
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, generatorMatrixOfPoints_apply,
    Pi.zero_apply, hrep, rateHalfVec_fundIdx, Pi.smul_apply, smul_eq_mul] at hcol
  rw [Finset.sum_eq_single i (fun m _ hmi ↦ by simp [Pi.single_eq_of_ne hmi])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hcol
  simpa [hu] using hcol

/-- Over any field $F$, $\mathcal{C}(\mathcal{G}_k) \le F^{2k}$ has dimension $k$. -/
theorem finrank_codeOfPoints_rateHalfFamily (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (codeOfPoints (rateHalfFamily F k)) = k := by
  rw [codeOfPoints_def, Matrix.generatedBy_def,
    ← (LinearEquiv.ofInjective _ (vecMulLinear_rateHalfFamily_injective F k)).finrank_eq,
    Module.finrank_fin_fun]

/-- For $k \ge 3$, $\mathcal{C}(\mathcal{G}_k)$ has minimum Hamming distance $3$. -/
theorem hammingMinDist_codeOfPoints_rateHalfFamily (F : Type*) [Field F] [DecidableEq F]
    {k : ℕ} (hk : 3 ≤ k) :
    Set.hammingMinDist (codeOfPoints (rateHalfFamily F k) : Set (Fin (2 * k) → F)) = 3 := by
  have hk2 : 2 ≤ k := by omega
  have hC_ne_bot : (codeOfPoints (rateHalfFamily F k)).toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hC0 : codeOfPoints (rateHalfFamily F k) = ⊥ :=
      SetLike.ext fun x ↦ by simpa using SetLike.ext_iff.mp hbot x
    have hdim := finrank_codeOfPoints_rateHalfFamily F k; rw [hC0, finrank_bot] at hdim; omega
  refine le_antisymm ?_ ?_
  · let i₀ : Fin k := ⟨0, by omega⟩
    let c : Fin (2 * k) → F := fun j ↦ ∑ i : Fin k,
      (Pi.single i₀ (1 : F) : Fin k → F) i * (rateHalfFamily F k j).rep i
    have hc_mem : c ∈ (codeOfPoints (rateHalfFamily F k) : Set (Fin (2 * k) → F)) :=
      mem_codeOfPoints_iff.mpr ⟨Pi.single i₀ 1, rfl⟩
    have hc_nz_iff (j : Fin (2 * k)) : c j ≠ 0 ↔ rateHalfVec F k j i₀ ≠ 0 := by
      have hc_eq : c j = (rateHalfFamily F k j).rep i₀ := by
        dsimp [c]; rw [Finset.sum_eq_single i₀ (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp
      rcases exists_unit_smul_rateHalfVec (F := F) j with ⟨u, hu, hrep⟩
      rw [hc_eq, hrep, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      exact ⟨And.right, fun h ↦ ⟨hu, h⟩⟩
    have hsupp : Finset.univ.filter (fun j : Fin (2 * k) ↦ c j ≠ 0) =
        {fundIdx i₀, cycIdx i₀, cycIdx (cyclicPred i₀)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc_nz_iff, Finset.mem_insert,
        Finset.mem_singleton]
      rcases eq_fundIdx_or_eq_cycIdx j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp only [rateHalfVec_fundIdx, fundIdx_eq_iff, fundIdx_ne_cycIdx, or_false]
        by_cases hm : i₀ = m
        · subst hm; simp
        · rw [Pi.single_eq_of_ne hm]; simp [Ne.symm hm]
      · simp only [rateHalfVec_cycIdx hk2, Pi.add_apply, cycIdx_ne_fundIdx, cycIdx_eq_iff,
          false_or]
        by_cases hm0 : m = i₀
        · subst hm0; rw [Pi.single_eq_same, Pi.single_eq_of_ne (cyclicSucc_ne_self hk2 i₀).symm]
          simp
        · by_cases hmp : m = cyclicPred i₀
          · subst hmp; rw [cyclicSucc_cyclicPred, Pi.single_eq_same,
              Pi.single_eq_of_ne (cyclicPred_ne_self hk2 i₀).symm]; simp
          · rw [Pi.single_eq_of_ne (Ne.symm hm0), Pi.single_eq_of_ne (fun hEq ↦
              hmp (by rw [hEq, cyclicPred_cyclicSucc]))]; simp [hm0, hmp]
    have hcard : hammingNorm c = 3 := by
      change (Finset.univ.filter (fun j : Fin (2 * k) ↦ c j ≠ 0)).card = 3
      rw [hsupp, Finset.card_insert_of_notMem (by simp [fundIdx_ne_cycIdx]),
        Finset.card_insert_of_notMem (by simp [(cyclicPred_ne_self hk2 i₀).symm]),
        Finset.card_singleton]
    exact (Set.hammingMinDist_le_hammingNorm (codeOfPoints (rateHalfFamily F k)).zero_mem hc_mem
      (fun hc0 ↦ by rw [hc0, hammingNorm_zero] at hcard; omega)).trans_eq hcard
  · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC_ne_bot]
    intro c hc hc0; rcases mem_codeOfPoints_iff.mp hc with ⟨a, rfl⟩; by_contra hlt
    let S : Finset (Fin (2 * k)) := Finset.univ.filter
      (fun j : Fin (2 * k) ↦ (∑ i : Fin k, a i * (rateHalfFamily F k j).rep i) = 0)
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k))))
      (p := fun j : Fin (2 * k) ↦ (∑ i : Fin k, a i * (rateHalfFamily F k j).rep i) = 0)
    have hnorm : (Finset.univ.filter
        (fun j : Fin (2 * k) ↦ ¬(∑ i : Fin k, a i * (rateHalfFamily F k j).rep i) = 0)).card =
        hammingNorm (fun j : Fin (2 * k) ↦ ∑ i : Fin k, a i * (rateHalfFamily F k j).rep i) :=
      rfl
    rw [Finset.card_univ, Fintype.card_fin, hnorm] at hpart
    have hspan := projectiveSpan_rateHalfFamily_image_eq_univ (F := F) hk (S := S)
      (by dsimp [S]; omega)
    let φ : (Fin k → F) →ₗ[F] F :=
      { toFun := fun v ↦ ∑ i : Fin k, a i * v i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    have hle_ker : Submodule.span F (rateHalfVec F k '' (S : Set (Fin (2 * k)))) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
      have hj0 : φ (rateHalfFamily F k j).rep = 0 := (Finset.mem_filter.mp hj).2
      rcases exists_unit_smul_rateHalfVec (F := F) j with ⟨u, hu, hrep⟩
      rw [hrep, map_smul, smul_eq_mul, mul_eq_zero] at hj0; exact hj0.resolve_left hu
    apply hc0; ext j; suffices ha_zero : ∀ i : Fin k, a i = 0 by simp [ha_zero]
    intro i
    have hmem : fundamentalPoint F i ∈
        projectiveSpan (rateHalfFamily F k '' (S : Set (Fin (2 * k)))) := by
      rw [hspan]; exact Set.mem_univ _
    have hker : Pi.single i (1 : F) ∈ LinearMap.ker φ :=
      hle_ker ((fundamentalPoint_mem_projectiveSpan_rateHalfFamily_iff i S).mp hmem)
    change (∑ m : Fin k, a m * (Pi.single i (1 : F) : Fin k → F) m) = 0 at hker
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
      (fun h ↦ absurd (Finset.mem_univ i) h)] at hker
    simpa using hker

end RateHalfCode

section ZMod2Helpers

private lemma zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $v \in \mathrm{span}(f(S))$ iff $v = \sum_{i \in T} f(i)$ for
some $T \subseteq S$. -/
theorem mem_span_image_finset_zmod2_iff {α M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] (f : α → M) (S : Finset α) (v : M) :
    v ∈ Submodule.span (ZMod 2) (f '' (S : Set α)) ↔
      ∃ T ∈ S.powerset, ∑ i ∈ T, f i = v := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => simp [eq_comm]
  | @insert a S ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert]; refine ⟨?_, ?_⟩
    · rintro ⟨c, w, hw, rfl⟩
      rcases (ih w).mp hw with ⟨T, hT, rfl⟩; rw [Finset.mem_powerset] at hT
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact ⟨T, Finset.mem_powerset.mpr (hT.trans (Finset.subset_insert a S)), by simp⟩
      · refine ⟨insert a T, Finset.mem_powerset.mpr (Finset.insert_subset_insert a hT), ?_⟩
        rw [Finset.sum_insert (fun h ↦ ha (hT h)), one_smul]
    · rintro ⟨T, hT, rfl⟩; rw [Finset.mem_powerset] at hT; by_cases haT : a ∈ T
      · refine ⟨1, ∑ i ∈ T.erase a, f i, (ih _).mpr ⟨T.erase a, Finset.mem_powerset.mpr fun x hx ↦
          (Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx), rfl⟩, ?_⟩
        rw [one_smul, Finset.add_sum_erase _ _ haT]
      · exact ⟨0, ∑ i ∈ T, f i, (ih _).mpr ⟨T, Finset.mem_powerset.mpr fun x hx ↦
          (Finset.mem_insert.mp (hT hx)).resolve_left (fun hEq ↦ haT (hEq ▸ hx)), rfl⟩, by simp⟩

/-- Parity obstruction for $\mathbb{Z}/2\mathbb{Z}$-linear spans. -/
theorem not_mem_span_of_sum_coords_eq_zero {k n : ℕ}
    (f : Fin n → Fin k → ZMod 2) (S : Finset (Fin n)) (v : Fin k → ZMod 2) (C : Finset (Fin k))
    (hS : ∀ j ∈ S, ∑ c ∈ C, f j c = 0) (hv : ∑ c ∈ C, v c ≠ 0) :
    v ∉ Submodule.span (ZMod 2) (f '' (S : Set (Fin n))) := by
  rw [mem_span_image_finset_zmod2_iff]; rintro ⟨T, hT, rfl⟩; rw [Finset.mem_powerset] at hT
  refine hv ?_; simp only [Finset.sum_apply]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j hj ↦ hS j (hT hj)

private lemma choose_sub_alpha_eq_card_filter {k s : ℕ} (P : PG k (ZMod 2)) (v : Fin k → ZMod 2)
    (hPv : ∀ S : Finset (Fin (2 * k)),
      P ∈ projectiveSpan (rateHalfFamily (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
        v ∈ Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))
    [DecidablePred (fun S : Finset (Fin (2 * k)) ↦
      v ∉ Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))] :
    Nat.choose (2 * k) s - alpha (rateHalfFamily (ZMod 2) k) P s =
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦ v ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))).card := by
  classical
  rw [alpha_def]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard s)
    (p := fun S : Finset (Fin (2 * k)) ↦
      P ∈ projectiveSpan (rateHalfFamily (ZMod 2) k '' (S : Set (Fin (2 * k)))))
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.filter_congr (fun S _ ↦ not_congr (hPv S))] at hpart
  omega

/-- Over $\mathbb{Z}/2\mathbb{Z}$ ($k > 0$), $\beta_F(\mathcal{G}_k, s)$ counts $s$-subsets not
spanning $e_1$. -/
theorem betaFRateHalf_zmod2_eq_card_filter {k s : ℕ} (hk : 0 < k)
    [DecidablePred (fun S : Finset (Fin (2 * k)) ↦ Pi.single ⟨0, hk⟩ (1 : ZMod 2) ∉
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))] :
    betaFRateHalf (ZMod 2) k s = ((Finset.univ.powersetCard s).filter
      (fun S : Finset (Fin (2 * k)) ↦ Pi.single ⟨0, hk⟩ (1 : ZMod 2) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))).card := by
  rw [betaFRateHalf_def, alphaFRateHalf_of_pos hk]
  exact choose_sub_alpha_eq_card_filter _ _
    (fundamentalPoint_mem_projectiveSpan_rateHalfFamily_iff ⟨0, hk⟩)

/-- Over $\mathbb{Z}/2\mathbb{Z}$ ($k > 0$), $\beta_N(\mathcal{G}_k, s)$ counts $s$-subsets not
spanning the representative of $E_{1,2}$. -/
theorem betaNRateHalf_zmod2_eq_card_filter {k s : ℕ} (hk : 0 < k)
    [DecidablePred (fun S : Finset (Fin (2 * k)) ↦ rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk⟩) ∉
      Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))] :
    betaNRateHalf (ZMod 2) k s = ((Finset.univ.powersetCard s).filter
      (fun S : Finset (Fin (2 * k)) ↦ rateHalfVec (ZMod 2) k (cycIdx ⟨0, hk⟩) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))).card := by
  rw [betaNRateHalf_def, alphaNRateHalf_of_pos hk]
  exact choose_sub_alpha_eq_card_filter _ _
    (cyclicSumPoint_mem_projectiveSpan_rateHalfFamily_iff ⟨0, hk⟩)

end ZMod2Helpers

end Papers.arxiv_2411_08924

end
