module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19026.Defs

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot

/-!
# Linear Cauchy–Davenport Descent for Critical Subspace Pairs

Helper subspace-product, linear Cauchy–Davenport, trace-duality descent, and coprime-extension
irreducibility infrastructure for `teo:bachocserrazemorclass` Part 1 (`arXiv:2406.19026`,
`mainnew2.tex` L354–361).

## Source correspondence

* `mainnew2.tex`, Subsection 2.2 (L354–361): descent helpers for
  `bachocSerraZemor_criticalPair_part1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_19026

open Module Submodule Polynomial

/-! ### 1. Basic Subspace Product, Left Multiplication, and Stabilizer Helpers -/

section SubspaceBasics

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma lmul_zero (U : Submodule F E) : leftMulSubspace (0 : E) U = ⊥ := by
  ext x; simp only [mem_leftMulSubspace_iff, zero_mul, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, U.zero_mem, h.symm⟩⟩

private lemma lmul_one (U : Submodule F E) : leftMulSubspace (1 : E) U = U := by
  ext x; simp [mem_leftMulSubspace_iff]

private lemma lmul_mul (c₁ c₂ : E) (U : Submodule F E) :
    leftMulSubspace (c₁ * c₂) U = leftMulSubspace c₁ (leftMulSubspace c₂ U) := by
  ext x; simp only [mem_leftMulSubspace_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨c₂ * u, ⟨u, hu, rfl⟩, by rw [← mul_assoc, h]⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, by rw [mul_assoc, h]⟩⟩

private lemma lmul_inf {c : E} (hc : c ≠ 0) (U₁ U₂ : Submodule F E) :
    leftMulSubspace c (U₁ ⊓ U₂) = leftMulSubspace c U₁ ⊓ leftMulSubspace c U₂ := by
  ext x; simp only [mem_leftMulSubspace_iff, mem_inf]
  exact ⟨fun ⟨u, ⟨h₁, h₂⟩, h⟩ ↦ ⟨⟨u, h₁, h⟩, ⟨u, h₂, h⟩⟩, fun ⟨⟨u₁, h₁, hx₁⟩, ⟨_, h₂, hx₂⟩⟩ ↦
    ⟨u₁, ⟨h₁, (mul_left_cancel₀ hc (hx₁.trans hx₂.symm)) ▸ h₂⟩, hx₁⟩⟩

private lemma mem_lmul_inv {c : E} (hc : c ≠ 0) {U : Submodule F E} {x : E} :
    x ∈ leftMulSubspace c⁻¹ U ↔ c * x ∈ U := by
  rw [mem_leftMulSubspace_iff]
  exact ⟨fun ⟨_, hu, h⟩ ↦ by rwa [← h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul],
    fun hx ↦ ⟨c * x, hx, by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩⟩

private lemma lmul_mul_inv {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    leftMulSubspace c (leftMulSubspace c⁻¹ U) = U := by
  rw [← lmul_mul, mul_inv_cancel₀ hc, lmul_one]

private lemma lmul_le_iff {c : E} (hc : c ≠ 0) {U₁ U₂ : Submodule F E} :
    leftMulSubspace c U₁ ≤ U₂ ↔ U₁ ≤ leftMulSubspace c⁻¹ U₂ :=
  ⟨fun h x hx ↦ (mem_lmul_inv hc).mpr (h (mem_leftMulSubspace_iff.mpr ⟨x, hx, rfl⟩)),
    fun h _ hx ↦ by
      rcases mem_leftMulSubspace_iff.mp hx with ⟨_, hu, rfl⟩; exact (mem_lmul_inv hc).mp (h hu)⟩

private lemma finrank_lmul {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    finrank F (leftMulSubspace c U) = finrank F U :=
  leftMulSubspace_def c U ▸ (equivMapOfInjective (LinearMap.mulLeft F c)
    (fun _ _ h ↦ mul_left_cancel₀ hc h) U).finrank_eq.symm

private lemma smul_comm (U₁ U₂ : Submodule F E) : subspaceMul U₁ U₂ = subspaceMul U₂ U₁ := by
  apply le_antisymm <;> rw [Submodule.subspaceMul_le] <;> intro a ha b hb
  · rw [mul_comm]; exact mul_mem_subspaceMul hb ha
  · rw [mul_comm]; exact mul_mem_subspaceMul hb ha

private lemma lmul_le_smul {U₁ U₂ : Submodule F E} {a₁ : E} (ha₁ : a₁ ∈ U₁) :
    leftMulSubspace a₁ U₂ ≤ subspaceMul U₁ U₂ := fun _ hx ↦ by
  rcases mem_leftMulSubspace_iff.mp hx with ⟨a₂, ha₂, rfl⟩; exact mul_mem_subspaceMul ha₁ ha₂

private lemma mul_mem_span {c : E} {S : Set E} {W : Submodule F E} {x : E} (hx : x ∈ span F S)
    (hS : ∀ s ∈ S, c * s ∈ W) : c * x ∈ W :=
  span_induction (p := fun z _ ↦ c * z ∈ W) hS (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact W.add_mem h₁ h₂)
    (fun r _ _ h ↦ by rw [mul_smul_comm]; exact W.smul_mem r h) hx

private lemma smul_lmul_left (c : E) (U₁ U₂ : Submodule F E) :
    subspaceMul (leftMulSubspace c U₁) U₂ = leftMulSubspace c (subspaceMul U₁ U₂) := by
  refine le_antisymm (Submodule.subspaceMul_le.mpr fun _ hx a₂ ha₂ ↦ ?_) (fun _ hy ↦ ?_)
  · rcases mem_leftMulSubspace_iff.mp hx with ⟨a₁, ha₁, rfl⟩
    exact mem_leftMulSubspace_iff.mpr ⟨a₁ * a₂, mul_mem_subspaceMul ha₁ ha₂, (mul_assoc _ _ _).symm⟩
  · rcases mem_leftMulSubspace_iff.mp hy with ⟨x, hx, rfl⟩
    refine Submodule.subspaceMul_induction_on hx (fun a₁ ha₁ a₂ ha₂ ↦ ?_) (by simp)
      (fun x y h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r x h ↦ by rw [mul_smul_comm]; exact smul_mem _ r h)
    rw [← mul_assoc]
    exact mul_mem_subspaceMul (mem_leftMulSubspace_iff.mpr ⟨a₁, ha₁, rfl⟩) ha₂

private lemma smul_span_one (U : Submodule F E) : subspaceMul (span F ({1} : Set E)) U = U := by
  refine le_antisymm (Submodule.subspaceMul_le.mpr fun a ha b hb ↦ ?_) (fun b hb ↦ by
    simpa only [one_mul] using mul_mem_subspaceMul (subset_span (Set.mem_singleton 1)) hb)
  rcases mem_span_singleton.mp ha with ⟨r, rfl⟩
  rw [Algebra.smul_mul_assoc, one_mul]; exact U.smul_mem r hb

private lemma eTransform_facts [Finite E] {A B : Submodule F E} {e : E} (he0 : e ≠ 0) :
    subspaceMul (A ⊔ leftMulSubspace e B) (B ⊓ leftMulSubspace e⁻¹ A) ≤ subspaceMul A B ∧
      finrank F ↥(A ⊔ leftMulSubspace e B) + finrank F ↥(B ⊓ leftMulSubspace e⁻¹ A) =
        finrank F A + finrank F B := by
  have _ : FiniteDimensional F E := Finite.of_finite
  refine ⟨Submodule.subspaceMul_le.mpr fun _ hx y hy ↦ ?_, ?_⟩
  · rcases mem_sup.mp hx with ⟨a, ha, z, hz, rfl⟩
    rcases mem_leftMulSubspace_iff.mp hz with ⟨b, hb, rfl⟩; rw [add_mul]
    exact Submodule.add_mem _ (mul_mem_subspaceMul ha hy.1) (by
      rw [show e * b * y = e * y * b by ring]
      exact mul_mem_subspaceMul ((mem_lmul_inv he0).mp hy.2) hb)
  · have hdim : finrank F ↥(B ⊓ leftMulSubspace e⁻¹ A) = finrank F ↥(A ⊓ leftMulSubspace e B) := by
      rw [← finrank_lmul he0, lmul_inf he0, lmul_mul_inv he0, inf_comm]
    rw [hdim, finrank_sup_add_finrank_inf_eq, finrank_lmul he0]

private lemma gp_one (lam : E) : geomProgSubspace F lam 1 = span F ({1} : Set E) := by
  rw [geomProgSubspace_def]; congr 1; ext x
  simp only [Set.mem_range, geomProgVec_apply, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, h⟩ ↦ by rw [show (j : ℕ) = 0 by omega, pow_zero] at h; exact h.symm,
    fun h ↦ ⟨⟨0, by omega⟩, by simp [h]⟩⟩

private lemma gp_two (lam : E) : geomProgSubspace F lam 2 = span F ({1, lam} : Set E) := by
  rw [geomProgSubspace_def]; congr 1; ext x
  simp only [Set.mem_range, geomProgVec_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, h⟩ ↦ by rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj | hj <;>
      [left; right] <;> (rw [hj] at h; simpa using h.symm),
    fun h ↦ by rcases h with rfl | rfl; exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨1, by omega⟩, by simp⟩]⟩

private lemma pow_mem_gp (lam : E) {k i : ℕ} (hi : i < k) : lam ^ i ∈ geomProgSubspace F lam k :=
  geomProgSubspace_def F lam k ▸ subset_span ⟨⟨i, hi⟩, geomProgVec_apply lam k ⟨i, hi⟩⟩

private lemma gp_mono (lam : E) {a b : ℕ} (hab : a ≤ b) :
    geomProgSubspace F lam a ≤ geomProgSubspace F lam b := by
  rw [geomProgSubspace_def, span_le]; rintro _ ⟨j, rfl⟩
  rw [geomProgVec_apply]; exact pow_mem_gp lam (lt_of_lt_of_le j.isLt hab)

private lemma gp_succ (lam : E) {k : ℕ} (hk : 1 ≤ k) :
    geomProgSubspace F lam (k + 1) =
      geomProgSubspace F lam k ⊔ leftMulSubspace lam (geomProgSubspace F lam k) := by
  refine le_antisymm ?_ (sup_le (gp_mono lam (Nat.le_succ k)) ?_)
  · rw [geomProgSubspace_def, span_le]; rintro _ ⟨j, rfl⟩; simp only [geomProgVec_apply]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [hj]; exact mem_sup_left (pow_mem_gp lam (by omega))
    · rw [show lam ^ (j : ℕ) = lam * lam ^ ((j : ℕ) - 1) by rw [← pow_succ', Nat.sub_add_cancel hj]]
      exact mem_sup_right (mem_leftMulSubspace_iff.mpr ⟨_, pow_mem_gp lam (by omega), rfl⟩)
  · intro _ hy; rcases mem_leftMulSubspace_iff.mp hy with ⟨x, hx, rfl⟩
    rw [geomProgSubspace_def] at hx
    exact mul_mem_span hx fun _ ⟨j, hj⟩ ↦ by
      rw [← hj, geomProgVec_apply, ← pow_succ']; exact pow_mem_gp lam (by omega)

private lemma smul_gp (lam : E) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    subspaceMul (geomProgSubspace F lam a) (geomProgSubspace F lam b) =
      geomProgSubspace F lam (a + b - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · rw [gp_one, smul_span_one]; congr 1; omega
    · rw [gp_succ lam ha', Submodule.sup_subspaceMul, smul_lmul_left, ih ha',
        ← gp_succ lam (by omega)]
      congr 1; omega

private lemma smul_lmul_gp (c₁ c₂ lam : E) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    subspaceMul (leftMulSubspace c₁ (geomProgSubspace F lam a))
        (leftMulSubspace c₂ (geomProgSubspace F lam b)) =
      leftMulSubspace (c₁ * c₂) (geomProgSubspace F lam (a + b - 1)) := by
  rw [smul_lmul_left, smul_comm, smul_lmul_left, smul_comm, ← lmul_mul, smul_gp lam ha hb]

private lemma notMem_range_of_gp_ge_two {c lam : E} {k : ℕ}
    (h : 2 ≤ finrank F (leftMulSubspace c (geomProgSubspace F lam k))) :
    lam ∉ Set.range (algebraMap F E) := by
  rintro ⟨r, rfl⟩
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0, lmul_zero, finrank_bot] at h; omega
  rw [finrank_lmul hc] at h
  have h1 := finrank_mono (show geomProgSubspace F (algebraMap F E r) k ≤
      LinearMap.range (Algebra.linearMap F E) by
    rw [geomProgSubspace_def, span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨r ^ (j : ℕ), by simp [geomProgVec_apply, map_pow]⟩)
  rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, finrank_self] at h1; omega

private lemma exists_ne0 {U : Submodule F E} (hU : 1 ≤ finrank F U) : ∃ u ∈ U, u ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot fun h ↦ by rw [h, finrank_bot] at hU; omega

private lemma exists_pair_not_prop {U : Submodule F E} (hU : 2 ≤ finrank F U) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁⁻¹ * u₂ ∉ Set.range (algebraMap F E) := by
  obtain ⟨u₁, hu₁, hu₁0⟩ := exists_ne0 (by omega : 1 ≤ finrank F U)
  have hnot : ∃ y ∈ leftMulSubspace u₁⁻¹ U, y ∉ Set.range (algebraMap F E) := by
    by_contra h; push Not at h
    have h1 := finrank_mono (show leftMulSubspace u₁⁻¹ U ≤ LinearMap.range (Algebra.linearMap F E)
      from h)
    rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, finrank_self,
      finrank_lmul (inv_ne_zero hu₁0)] at h1; omega
  obtain ⟨y, hy, hyF⟩ := hnot; rcases mem_leftMulSubspace_iff.mp hy with ⟨u₂, hu₂, rfl⟩
  exact ⟨u₁, hu₁, u₂, hu₂, hu₁0, fun h0 ↦ hyF ⟨0, by simp [h0]⟩, hyF⟩

private lemma pair_not_prop [Finite E] {U : Submodule F E} {u₁ u₂ : E}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₁0 : u₁ ≠ 0) (hnp : u₁⁻¹ * u₂ ∉ Set.range (algebraMap F E)) :
    leftMulSubspace u₁ (geomProgSubspace F (u₁⁻¹ * u₂) 2) ≤ U ∧
      2 ≤ finrank F (leftMulSubspace u₁ (geomProgSubspace F (u₁⁻¹ * u₂) 2)) := by
  refine ⟨?_, ?_⟩
  · rw [gp_two]; intro _ hy; rcases mem_leftMulSubspace_iff.mp hy with ⟨x, hx, rfl⟩
    exact mul_mem_span hx fun _ hz ↦ by
      rcases hz with rfl | rfl; · simpa using hu₁
      · rwa [← mul_assoc, mul_inv_cancel₀ hu₁0, one_mul]
  · have hlt : span F ({1} : Set E) < geomProgSubspace F (u₁⁻¹ * u₂) 2 := by
      rw [gp_two]; refine lt_of_le_of_ne (span_mono (by simp)) fun hEq ↦ ?_
      rcases mem_span_singleton.mp
        (hEq ▸ subset_span (by simp) : u₁⁻¹ * u₂ ∈ span F ({1} : Set E)) with ⟨r, hr⟩
      exact hnp ⟨r, by rw [Algebra.algebraMap_eq_smul_one]; exact hr⟩
    have := finrank_span_singleton (K := F) (one_ne_zero (α := E))
    have := finrank_lt_finrank_of_lt hlt; rw [finrank_lmul hu₁0]; omega

private lemma eq_gp_two [Finite E] {U : Submodule F E} (hU : finrank F U = 2) :
    ∃ c lam : E, c ≠ 0 ∧ lam ∉ Set.range (algebraMap F E) ∧
      U = leftMulSubspace c (geomProgSubspace F lam 2) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁0, _, hnp⟩ := exists_pair_not_prop (by omega : 2 ≤ finrank F U)
  have ⟨hle, h2⟩ := pair_not_prop hu₁ hu₂ hu₁0 hnp
  have _ : FiniteDimensional F E := Finite.of_finite
  exact ⟨u₁, u₁⁻¹ * u₂, hu₁0, hnp, (eq_of_le_of_finrank_eq hle
    (by have := finrank_mono hle; omega)).symm⟩

private lemma ifield_bot_of_one [Finite E] {K : IntermediateField F E} (h1 : finrank F K = 1) :
    K = ⊥ := by
  have _ : FiniteDimensional F E := Finite.of_finite
  have hsub : (⊥ : IntermediateField F E).toSubmodule = K.toSubmodule :=
    eq_of_le_of_finrank_eq (fun _ hx ↦ (bot_le : (⊥ : IntermediateField F E) ≤ K) hx)
      (by change finrank F (⊥ : IntermediateField F E) = finrank F K
          rw [IntermediateField.finrank_bot, h1])
  ext x; exact (SetLike.ext_iff.mp hsub x).symm

private lemma mem_range_of_lmul_le [Finite E] (hm : (finrank F E).Prime) {U : Submodule F E}
    (hU0 : 1 ≤ finrank F U) (hUtop : finrank F U < finrank F E) {c : E}
    (hc : leftMulSubspace c U ≤ U) : c ∈ Set.range (algebraMap F E) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  let S : Subalgebra F E := subspaceStabSubalgebra F U
  let K : IntermediateField F E := S.toIntermediateField fun x hx ↦ by
    by_cases hx0 : x = 0; · rw [hx0, inv_zero]; exact S.zero_mem
    · obtain ⟨⟨y, hy⟩, hxy⟩ := S.isField_of_algebraic.mul_inv_cancel
        (show (⟨x, hx⟩ : S) ≠ 0 from fun h ↦ hx0 (congrArg Subtype.val h))
      exact (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hxy)) ▸ hy
  have hcK : c ∈ K := (mem_subspaceStabSubalgebra_iff F).mpr fun u hu ↦
    hc (mem_leftMulSubspace_iff.mpr ⟨u, hu, rfl⟩)
  rcases hm.eq_one_or_self_of_dvd _ ⟨finrank K E, (finrank_mul_finrank F K E).symm⟩ with h1 | hmK
  · exact IntermediateField.mem_bot.mp ((ifield_bot_of_one h1) ▸ hcK)
  · have hKtop : K = ⊤ := by
      have hsub : K.toSubmodule = ⊤ := eq_of_le_of_finrank_eq le_top
        (by change finrank F K = finrank F (⊤ : Submodule F E); rw [finrank_top, hmK])
      ext x; exact SetLike.ext_iff.mp hsub x
    obtain ⟨u, hu, hu0⟩ := exists_ne0 hU0
    have hUtop' : U = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hmem := (mem_subspaceStabSubalgebra_iff F).mp
        (show x * u⁻¹ ∈ K by rw [hKtop]; trivial) u hu
      rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at hmem
    rw [hUtop', finrank_top] at hUtop; omega

private lemma finrank_gp [Finite E] (hm : (finrank F E).Prime) {lam : E}
    (hlam : lam ∉ Set.range (algebraMap F E)) {d : ℕ} (hd : d ≤ finrank F E) :
    finrank F (geomProgSubspace F lam d) = d := by
  have _ : FiniteDimensional F E := Finite.of_finite
  let K : IntermediateField F E := IntermediateField.adjoin F {lam}
  have hKgt : 1 < finrank F K := by
    by_contra hle; have := finrank_pos (R := F) (M := K)
    exact hlam (IntermediateField.mem_bot.mp
      ((ifield_bot_of_one (by omega : finrank F K = 1)) ▸
        IntermediateField.mem_adjoin_simple_self F lam))
  have hKm : finrank F K = finrank F E :=
    (hm.eq_one_or_self_of_dvd _ ⟨finrank K E, (finrank_mul_finrank F K E).symm⟩).resolve_left
      (by omega)
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) lam)
  have hdim : pb.dim = finrank F E := by rw [← pb.finrank, hKm]
  have hlin : LinearIndependent F (geomProgVec lam d) := by
    have h1 := (pb.basis.linearIndependent.map' K.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr K.val.injective)).comp
      (Fin.castLE (by omega : d ≤ pb.dim)) (Fin.castLE_injective _)
    rwa [show geomProgVec lam d = (K.val.toLinearMap ∘ pb.basis) ∘ Fin.castLE (by omega) from
      funext fun j ↦ by simp [geomProgVec_apply, pb, IntermediateField.adjoin.powerBasis_gen]]
  rw [geomProgSubspace_def, finrank_span_eq_card hlin, Fintype.card_fin]

end SubspaceBasics

/-! ### 2. Linear Cauchy–Davenport, Shift-by-1, and Trace-Duality Descent -/

section LinearCauchyDavenportAndDescent

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma finrank_tdOne_add (W : Submodule F E) :
    finrank F (traceDualOne F W) + finrank F W = finrank F E := by
  have _ : FiniteDimensional F E := Finite.of_finite
  obtain ⟨_, ht⟩ := FiniteField.trace_surjective (K := F) (L := E) (1 : F)
  have htr : Algebra.trace F E ≠ 0 := fun h ↦ one_ne_zero (ht.symm.trans (by rw [h]; rfl))
  have hnd : (LinearMap.mul E E).Nondegenerate :=
    ⟨fun _ ha ↦ by simpa using ha 1, fun _ hb ↦ by simpa using hb 1⟩
  have hEq : traceDualOne F W = W.orthogonalBilin
      (LinearMap.traceComposeSesqForm F (ρF := RingHom.id F) (LinearMap.mul E E)
        (fun _ ↦ rfl)) := by ext b; simp [mem_traceDualOne_iff, mem_orthogonalBilin]
  have h := LinearMap.finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq (F := F) (E := E)
    (V := E) (ρ := RingHom.id E) (ρF := RingHom.id F) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id hnd W
  rwa [← hEq, finrank_self, one_mul] at h

private lemma tdOne_tdOne (W : Submodule F E) : traceDualOne F (traceDualOne F W) = W := by
  have _ : FiniteDimensional F E := Finite.of_finite
  refine (eq_of_le_of_finrank_eq (fun a ha ↦ ?_) ?_).symm
  · rw [mem_traceDualOne_iff]; intro b hb; rw [mul_comm]
    exact (mem_traceDualOne_iff (F := F)).mp hb a ha
  · have := finrank_tdOne_add (F := F) W
    have := finrank_tdOne_add (F := F) (traceDualOne F W); omega

/-- **Linear Cauchy–Davenport inequality**: for a prime-degree finite field extension `E / F` and
nonzero `F`-subspaces `A, B ≤ E` with `dim_F (A B) < [E : F]`,
`dim_F A + dim_F B - 1 ≤ dim_F (A B)`. -/
theorem linear_cauchy_davenport (hm : (finrank F E).Prime) :
    ∀ n : ℕ, ∀ A B : Submodule F E, finrank F B = n → 1 ≤ finrank F A → 1 ≤ finrank F B →
      finrank F (subspaceMul A B) < finrank F E →
      finrank F A + finrank F B - 1 ≤ finrank F (subspaceMul A B) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hBn hA hB hlt; have _ : FiniteDimensional F E := Finite.of_finite
    have hA_le : finrank F A ≤ finrank F (subspaceMul A B) := by
      obtain ⟨b, _, hb0⟩ := exists_ne0 hB
      have := finrank_mono (smul_comm A B ▸ lmul_le_smul (by assumption : b ∈ B))
      rwa [finrank_lmul hb0] at this
    by_cases hB1 : finrank F B = 1; · omega
    obtain ⟨b₀, hb₀, b₁, hb₁, hb₀0, _, hb₁F⟩ := exists_pair_not_prop (by omega : 2 ≤ finrank F B)
    have hnotle : ¬ leftMulSubspace (b₀⁻¹ * b₁) A ≤ A :=
      fun hle ↦ hb₁F (mem_range_of_lmul_le hm hA (by omega) hle)
    obtain ⟨x, hx, hxA⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    rcases mem_leftMulSubspace_iff.mp hx with ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hxA (by simp [h])
    let e : E := a * b₀⁻¹; have he0 : e ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb₀0)
    have ⟨hmul_le, hsum⟩ := eTransform_facts (A := A) (B := B) he0
    have hb₀B' : b₀ ∈ B ⊓ leftMulSubspace e⁻¹ A :=
      ⟨hb₀, (mem_lmul_inv he0).mpr (by simpa [e, mul_assoc, inv_mul_cancel₀ hb₀0] using ha)⟩
    have hB'1 : 1 ≤ finrank F ↥(B ⊓ leftMulSubspace e⁻¹ A) :=
      Nat.pos_of_ne_zero fun h0 ↦ hb₀0 (by simpa [finrank_eq_zero.mp h0] using hb₀B')
    have hB'_lt : finrank F ↥(B ⊓ leftMulSubspace e⁻¹ A) < finrank F B := by
      refine finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun hEq ↦ ?_)
      have hmem : e * b₁ ∈ A := (mem_lmul_inv he0).mp (hEq.symm ▸ hb₁).2
      exact hxA (by simpa [e, mul_comm, mul_left_comm, mul_assoc] using hmem)
    have hmul_fin_le := finrank_mono hmul_le
    have hih := ih _ (hBn ▸ hB'_lt) (A ⊔ leftMulSubspace e B) (B ⊓ leftMulSubspace e⁻¹ A) rfl
      (le_trans hA (finrank_mono le_sup_left)) hB'1 (lt_of_le_of_lt hmul_fin_le hlt)
    omega

/-- **Shift-by-1 geometric progression characterization**: in a prime-degree finite field extension
`E / F`, if `lam ∉ F` and `dim_F (B ⊔ lam B) = dim_F B + 1` with `1 ≤ dim_F B ≤ [E : F] - 1`, then
`B = c ⟨1, lam, ..., lam^{s-1}⟩_F` for some `c ≠ 0`. -/
theorem eq_gp_of_sup (hm : (finrank F E).Prime) {lam : E}
    (hlam : lam ∉ Set.range (algebraMap F E)) :
    ∀ s : ℕ, ∀ B : Submodule F E, finrank F B = s → 1 ≤ s → s ≤ finrank F E - 1 →
      finrank F ↥(B ⊔ leftMulSubspace lam B) = s + 1 →
      ∃ c : E, c ≠ 0 ∧ B = leftMulSubspace c (geomProgSubspace F lam s) := by
  intro s; induction s with
  | zero => intro _ _ h1; omega
  | succ s ih =>
    intro B hBs _ hs_le hsup; have _ : FiniteDimensional F E := Finite.of_finite
    have hlam0 : lam ≠ 0 := fun h ↦ hlam ⟨0, by rw [h, map_zero]⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · obtain ⟨c, hcB, hc0⟩ := exists_ne0 (by omega : 1 ≤ finrank F B)
      refine ⟨c, hc0, (eq_of_le_of_finrank_eq ?_ ?_).symm⟩
      · rw [gp_one]; intro _ hy; rcases mem_leftMulSubspace_iff.mp hy with ⟨x, hx, rfl⟩
        rcases mem_span_singleton.mp hx with ⟨r, rfl⟩
        rw [mul_smul_comm, mul_one]; exact B.smul_mem r hcB
      · rw [finrank_lmul hc0, gp_one, finrank_span_singleton one_ne_zero, hBs]
    · let B₁ : Submodule F E := B ⊓ leftMulSubspace lam⁻¹ B
      have hlamB₁ : leftMulSubspace lam B₁ = leftMulSubspace lam B ⊓ B := by
        rw [lmul_inf hlam0, lmul_mul_inv hlam0]
      have hdimB₁ : finrank F B₁ = s := by
        have hgr := finrank_sup_add_finrank_inf_eq B (leftMulSubspace lam B)
        rw [finrank_lmul hlam0, hBs, hsup] at hgr
        have : finrank F B₁ = finrank F ↥(B ⊓ leftMulSubspace lam B) := by
          rw [← finrank_lmul hlam0 B₁, hlamB₁, inf_comm]
        omega
      have hle_B : B₁ ⊔ leftMulSubspace lam B₁ ≤ B := sup_le inf_le_left (hlamB₁ ▸ inf_le_right)
      have hge_B : finrank F B₁ + 1 ≤ finrank F ↥(B₁ ⊔ leftMulSubspace lam B₁) :=
        finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun hEq ↦
          hlam (mem_range_of_lmul_le hm (by omega) (by omega) (le_sup_right.trans hEq.symm.le)))
      have hEq_B : B₁ ⊔ leftMulSubspace lam B₁ = B :=
        eq_of_le_of_finrank_eq hle_B (by have := finrank_mono hle_B; omega)
      obtain ⟨c, hc0, hB₁eq⟩ := ih B₁ hdimB₁ hs_pos (by omega) (by rw [hEq_B, hBs])
      refine ⟨c, hc0, ?_⟩
      rw [← hEq_B, hB₁eq, ← lmul_mul, mul_comm lam c, lmul_mul, leftMulSubspace_def,
        leftMulSubspace_def, ← Submodule.map_sup, ← leftMulSubspace_def, ← gp_succ lam hs_pos]

/-- **One-sided critical pair lemma**: if `(U₁, U₂)` is critical with `2 ≤ dim_F U₁` and `U₁` is a
twisted geometric progression with ratio `lam`, then so is `U₂` with the same ratio `lam`. -/
theorem eq_gp_right_of_left (hm : (finrank F E).Prime) {U₁ U₂ : Submodule F E} {c₁ lam : E}
    (hU₁_ge : 2 ≤ finrank F U₁) (hU₂_ge : 1 ≤ finrank F U₂)
    (hprod_le : finrank F (subspaceMul U₁ U₂) ≤ finrank F E - 1)
    (hcrit : finrank F (subspaceMul U₁ U₂) = finrank F U₁ + finrank F U₂ - 1)
    (hU₁_eq : U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (finrank F U₁))) :
    c₁ ≠ 0 ∧ lam ∉ Set.range (algebraMap F E) ∧
      ∃ c₂ : E, c₂ ≠ 0 ∧ U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (finrank F U₂)) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by
    rw [h0, lmul_zero] at hU₁_eq; rw [hU₁_eq, finrank_bot] at hU₁_ge; omega
  have hlam : lam ∉ Set.range (algebraMap F E) := notMem_range_of_gp_ge_two (hU₁_eq ▸ hU₁_ge)
  refine ⟨hc₁0, hlam, ?_⟩
  let B : ℕ → Submodule F E := fun k ↦ subspaceMul (geomProgSubspace F lam (k + 1)) U₂
  have hB0 : B 0 = U₂ := by simp only [B, zero_add, gp_one, smul_span_one]
  have hBsucc : ∀ k : ℕ, B (k + 1) = B k ⊔ leftMulSubspace lam (B k) :=
    fun k ↦ by simp only [B]; rw [gp_succ lam (by omega), Submodule.sup_subspaceMul, smul_lmul_left]
  have hBmono : ∀ {a b : ℕ}, a ≤ b → B a ≤ B b := fun hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => rw [hBsucc k]; exact ih.trans le_sup_left
  have hBr_dim : finrank F (B (finrank F U₁ - 1)) = finrank F U₁ + finrank F U₂ - 1 := by
    have hmul : subspaceMul U₁ U₂ = leftMulSubspace c₁ (B (finrank F U₁ - 1)) := by
      simp only [B, Nat.sub_add_cancel (by omega : 1 ≤ finrank F U₁)]
      conv_lhs => rw [hU₁_eq]; exact smul_lmul_left c₁ _ _
    rw [hmul, finrank_lmul hc₁0] at hcrit; exact hcrit
  have hstep : ∀ k : ℕ, k + 1 ≤ finrank F U₁ - 1 → finrank F (B k) + 1 ≤ finrank F (B (k + 1)) :=
    fun k hk ↦ by
      rw [hBsucc k]
      have hlt := finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (le_sup_left : B k ≤ B k ⊔ leftMulSubspace lam (B k)) fun hEq ↦ by
          have := finrank_mono (hB0 ▸ hBmono (Nat.zero_le k))
          have := finrank_mono (hBmono (by omega : k ≤ finrank F U₁ - 1))
          exact hlam (mem_range_of_lmul_le hm (by omega) (by omega)
            (le_sup_right.trans hEq.symm.le)))
      omega
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ finrank F U₁ - 1 →
      finrank F (B 1) + (k - 1) ≤ finrank F (B k) := fun k hk1 hkle ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos; · simp
      · have := ih hkpos (by omega); have := hstep k hkle; omega
  have := hchain (finrank F U₁ - 1) (by omega) le_rfl
  have h0 : finrank F U₂ + 1 ≤ finrank F (B 1) := by have h := hstep 0 (by omega); rwa [hB0] at h
  have hsup : finrank F ↥(U₂ ⊔ leftMulSubspace lam U₂) = finrank F U₂ + 1 := by
    have hB1 : U₂ ⊔ leftMulSubspace lam U₂ = B 1 := by rw [hBsucc 0, hB0]
    have := finrank_mono (hBmono (by omega : 1 ≤ finrank F U₁ - 1)); rw [hB1]; omega
  exact eq_gp_of_sup hm hlam (finrank F U₂) U₂ rfl hU₂_ge (by omega) hsup

/-- **Trace-duality descent for critical pairs**: if `U₁ U₂` is a twisted geometric progression
of dimension `dim_F U₁ + dim_F U₂ - 1 ≤ [E : F] - 2`, then both factors `U₁` and `U₂` are
twisted geometric progressions with the same ratio `lam`. -/
theorem factors_eq_gp (hm : (finrank F E).Prime) {U₁ U₂ : Submodule F E} {c lam : E}
    (hU₁ : 2 ≤ finrank F U₁) (hU₂ : 2 ≤ finrank F U₂)
    (hprod_le : finrank F (subspaceMul U₁ U₂) ≤ finrank F E - 2)
    (hcrit : finrank F (subspaceMul U₁ U₂) = finrank F U₁ + finrank F U₂ - 1)
    (hc0 : c ≠ 0) (hlam : lam ∉ Set.range (algebraMap F E))
    (hmul : subspaceMul U₁ U₂ =
      leftMulSubspace c (geomProgSubspace F lam (finrank F (subspaceMul U₁ U₂)))) :
    ∃ c₁ c₂ : E, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (finrank F U₁)) ∧
      U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (finrank F U₂)) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  have hlam0 : lam ≠ 0 := fun h ↦ hlam ⟨0, by rw [h, map_zero]⟩
  set W : Submodule F E := subspaceMul U₁ U₂ with hW_def
  set k : ℕ := finrank F W with hk_def; set C : Submodule F E := traceDualOne F W with hC_def
  have hC_dim : finrank F C = finrank F E - k := by
    have hadd := finrank_tdOne_add (F := F) W; rw [← hC_def, ← hk_def] at hadd; omega
  have hW_inf_ge : k - 1 ≤ finrank F ↥(W ⊓ leftMulSubspace lam⁻¹ W) := by
    have hle : leftMulSubspace c (geomProgSubspace F lam (k - 1)) ≤
        W ⊓ leftMulSubspace lam⁻¹ W := by
      refine le_inf ?_ ?_
      · rw [hmul, leftMulSubspace_def, leftMulSubspace_def]
        exact map_mono (gp_mono lam (Nat.sub_le k 1))
      · rw [← lmul_le_iff hlam0, ← lmul_mul, mul_comm lam c, lmul_mul, hmul]
        have hsucc := gp_succ (F := F) lam (k := k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hsucc
        intro _ hy; rcases mem_leftMulSubspace_iff.mp hy with ⟨v, hv, rfl⟩
        rcases mem_leftMulSubspace_iff.mp hv with ⟨u, hu, rfl⟩
        exact mem_leftMulSubspace_iff.mpr
          ⟨lam * u, hsucc ▸ mem_sup_right (mem_leftMulSubspace_iff.mpr ⟨u, hu, rfl⟩), rfl⟩
    have hmono := finrank_mono hle
    rwa [finrank_lmul hc0, finrank_gp hm hlam (by omega)] at hmono
  have hW_inf_lt : finrank F ↥(W ⊓ leftMulSubspace lam⁻¹ W) < k :=
    finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun hEq ↦
      hlam (mem_range_of_lmul_le hm (by rw [← hk_def]; omega) (by rw [← hk_def]; omega)
        ((lmul_le_iff hlam0).mpr fun x hx ↦ by rw [← hEq] at hx; exact hx.2)))
  have hC_sup : finrank F ↥(C ⊔ leftMulSubspace lam C) = finrank F C + 1 := by
    have hdual : C ⊔ leftMulSubspace lam C = traceDualOne F (W ⊓ leftMulSubspace lam⁻¹ W) := by
      have hsup : ∀ A B : Submodule F E,
          traceDualOne F (A ⊔ B) = traceDualOne F A ⊓ traceDualOne F B := fun A B ↦ by
        ext b; simp only [mem_traceDualOne_iff, mem_inf]
        refine ⟨fun h ↦ ⟨fun a ha ↦ h a (mem_sup_left ha), fun a ha ↦ h a (mem_sup_right ha)⟩,
          fun ⟨h₁, h₂⟩ a ha ↦ ?_⟩
        rcases mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        rw [add_mul, map_add, h₁ a₁ ha₁, h₂ a₂ ha₂, add_zero]
      have hl : traceDualOne F (leftMulSubspace lam⁻¹ W) = leftMulSubspace lam C := by
        ext b; rw [mem_traceDualOne_iff, mem_leftMulSubspace_iff]
        refine ⟨fun h ↦ ⟨lam⁻¹ * b, (mem_traceDualOne_iff (F := F)).mpr fun w hw ↦ ?_,
            by rw [← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]⟩, fun ⟨z, hz, hb⟩ x hx ↦ ?_⟩
        · have h1 := h (lam⁻¹ * w) (mem_leftMulSubspace_iff.mpr ⟨w, hw, rfl⟩)
          rwa [show lam⁻¹ * w * b = w * (lam⁻¹ * b) by ring] at h1
        · rcases mem_leftMulSubspace_iff.mp hx with ⟨w, hw, rfl⟩
          rw [← hb, show lam⁻¹ * w * (lam * z) = w * (lam⁻¹ * lam * z) by ring,
            inv_mul_cancel₀ hlam0, one_mul]
          exact (mem_traceDualOne_iff (F := F)).mp hz w hw
      have h := hsup C (leftMulSubspace lam C)
      rw [← hl, tdOne_tdOne, tdOne_tdOne, hl] at h
      exact (tdOne_tdOne _).symm.trans (congrArg (traceDualOne F) h)
    rw [hdual]; have := finrank_tdOne_add (F := F) (W ⊓ leftMulSubspace lam⁻¹ W); omega
  obtain ⟨_, _, hC_eq⟩ := eq_gp_of_sup hm hlam (finrank F C) C rfl (by omega) (by omega) hC_sup
  have hCA_fin_le : finrank F (subspaceMul C U₁) ≤ finrank F E - finrank F U₂ := by
    have hle : subspaceMul C U₁ ≤ traceDualOne F U₂ := by
      rw [Submodule.subspaceMul_le]; intro x hx a ha; rw [mem_traceDualOne_iff]; intro b hb
      have h1 := (mem_traceDualOne_iff (F := F)).mp hx (a * b) (mul_mem_subspaceMul ha hb)
      rwa [show b * (x * a) = a * b * x by ring]
    have := finrank_mono hle; have := finrank_tdOne_add (F := F) U₂; omega
  have hCA_fin_ge :=
    linear_cauchy_davenport hm (finrank F U₁) C U₁ rfl (by omega) (by omega) (by omega)
  obtain ⟨_, _, c₁, hc₁0, hU₁_eq⟩ :=
    eq_gp_right_of_left hm (U₂ := U₁) (by omega) (by omega) (by omega) (by omega) hC_eq
  obtain ⟨_, _, c₂, hc₂0, hU₂_eq⟩ := eq_gp_right_of_left hm (U₂ := U₂) hU₁ (by omega)
    (by rw [← hW_def, ← hk_def]; omega) hcrit hU₁_eq
  exact ⟨c₁, c₂, hc₁0, hc₂0, hU₁_eq, hU₂_eq⟩

end LinearCauchyDavenportAndDescent

/-! ### 3. Coprime Base Extension, Frobenius Automorphism, and Galois Descent -/

universe u v

section CoprimeExtension

variable {F E : Type v} [Field F] [Field E] [Algebra F E]

private lemma coprime_lt {m d : ℕ} (hm : m.Prime) (hd0 : 0 < d) (hdlt : d < m) : Nat.Coprime m d :=
  hm.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd hd0 h; omega

/-- An irreducible monic polynomial `P : Polynomial F` of degree `2 ≤ deg P < [E : F]` remains
irreducible over `E` when `[E : F]` is prime. -/
theorem irred_map_coprime [Finite E] (hm : (finrank F E).Prime) {P : Polynomial F}
    (hP_monic : P.Monic) (hP_irr : Irreducible P) (hd_ge : 2 ≤ P.natDegree)
    (hd_lt : P.natDegree < finrank F E) : Irreducible (P.map (algebraMap F E)) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  set PE : Polynomial E := P.map (algebraMap F E) with hPE_def
  have hPE_monic : PE.Monic := hP_monic.map (algebraMap F E)
  have hPE_deg : PE.natDegree = P.natDegree := hP_monic.natDegree_map (algebraMap F E)
  obtain ⟨Q, hQ_irr, hQ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega) hPE_monic.ne_zero
  have _ : Fact (Irreducible Q) := ⟨hQ_irr⟩
  let L := AdjoinRoot Q; let pbL := AdjoinRoot.powerBasis hQ_irr.ne_zero
  have _ : FiniteDimensional E L := pbL.finite
  have _ : FiniteDimensional F L := FiniteDimensional.trans F E L
  have hfinEL : finrank E L = Q.natDegree := by rw [pbL.finrank, AdjoinRoot.powerBasis_dim]
  let β : L := AdjoinRoot.root Q
  have hβ_root : aeval β P = 0 := by
    rw [← aeval_map_algebraMap E β P, ← hPE_def]; rcases hQ_dvd with ⟨R, hR⟩
    rw [hR, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  let K₀ : IntermediateField F L := IntermediateField.adjoin F ({β} : Set L)
  have hfinK₀ : finrank F K₀ = P.natDegree := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β),
      (minpoly.eq_of_irreducible_of_monic hP_irr hβ_root hP_monic).symm]
  have hdvd_mul : P.natDegree * finrank F E ∣ finrank F L :=
    (coprime_lt hm (by omega) hd_lt).symm.mul_dvd_of_dvd_of_dvd
      ⟨finrank K₀ L, by rw [← hfinK₀, finrank_mul_finrank]⟩
      ⟨finrank E L, (finrank_mul_finrank F E L).symm⟩
  have hle1 : P.natDegree * finrank F E ≤ finrank F E * Q.natDegree := by
    rw [← hfinEL, finrank_mul_finrank]; exact Nat.le_of_dvd finrank_pos hdvd_mul
  have hQ_ge : P.natDegree ≤ Q.natDegree := by have := hm.pos; nlinarith
  rcases hQ_dvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := fun h0 ↦ hPE_monic.ne_zero (by rw [hR, h0, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have := natDegree_mul hQ_irr.ne_zero hR_ne; rw [← hR, hPE_deg] at this; omega
  have hR_eq : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hR_deg
  have hR_unit : IsUnit R := isUnit_iff.mpr ⟨R.coeff 0,
    isUnit_iff_ne_zero.mpr fun h0 ↦ hR_ne (by rw [hR_eq, h0, map_zero]), hR_eq.symm⟩
  exact (Associated.irreducible_iff ⟨hR_unit.unit, hR.symm⟩).mp hQ_irr

end CoprimeExtension

end Papers.arxiv_2406_19026
