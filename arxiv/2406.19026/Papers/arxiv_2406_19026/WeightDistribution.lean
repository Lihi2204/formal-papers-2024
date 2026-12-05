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

public import Papers.arxiv_2406_19026.DirectSumDecomp
public import Papers.arxiv_2406_19026.DualSubspaces
public import Papers.arxiv_2406_19026.RankCodesGeometry

import all Papers.arxiv_2406_19026.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Weight Distribution and Minimum-Weight Codewords of Completely Decomposable Codes

Formalization of Subsection 4.1 (`mainnew2.tex` L758–998) of Paolo Santonastaso,
*"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`):

1. **Weight bounds and non-MRD property**: codeword weight lower bound `prop:boundweightcompl` /
   `eq:boundweightcompl`, minimum distance `n_{k-1}`, Singleton-like specialization
   `eq:singletoncompletely`, and the non-MRD proposition (`L806–808`) for `n > k > 1`.
2. **Shortened and punctured codes (`L823–834`)**: parameters and complete decomposability of
   `shortenedBlockCode us t` and `puncturedBlockCode us t`.
3. **Minimum-weight codeword count (`lm:numberpointsweightcomplementary`,
   `th:numberpointsweightcomplementary`, `cor:boundminimumnonprime`)**: exact characterization of
   minimum-weight codewords in `Σ(C, t) \ Σ(C, t + 1)` via `(U_t^{⊥*} U_h)^{⊥*}`, exact formula
   for `A_{n_k}(C)`, and sharp lower/upper bounds for general extensions.

## Source correspondence

* `mainnew2.tex`:
  * Section 4 (`prop:boundweightcompl`, `eq:boundweightcompl`, L784–790):
    `rankWeight_vecMul_blockDiag_ge_of_ne_zero`, `sup_rankWeight_le_vecMul_blockDiag`,
    `rankMinDist_eq_last_of_hasWeightComplementaryForm`,
    `rankMinDist_eq_last_of_isCompletelyDecomposableType`.
  * Section 4 (`eq:singletoncompletely`, L799–802):
    `delsarte_singleton_bound_of_isCompletelyDecomposableType`.
  * Section 4 (Proposition L806–808): `not_isMRDCode_of_isCompletelyDecomposableType`.
  * Section 4 (Definition & Note L823–834): `finrank_shortenedBlockCode`,
    `rankMinDist_shortenedBlockCode`, `isCompletelyDecomposableType_puncturedBlockCode`.
  * Section 4.1 (`lm:numberpointsweightcomplementary`, L840–914):
    `mem_traceDualOne_subspaceMul_traceDualOne_iff`,
    `mem_shortenedBlockCode_sdiff_rankWeight_eq_iff`.
  * Section 4.1 (`th:numberpointsweightcomplementary`, L920–931):
    `codeWeightCount_min_eq_sum_shortened`, `codeWeightCount_min_of_blockDiagMatrix`,
    `codeWeightCount_min_of_isCompletelyDecomposableType`.
  * Section 4.1 (`cor:boundminimumnonprime`, L979–986):
    `codeWeightCount_min_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Submodule TauCeti

/-! ### 1. Equivalence Invariance and Block-Diagonal Weight Bounds -/

section WeightBounds

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

private lemma vecMul_blockDiag_apply' {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i, Fin (ns i) → E)
    (α : Fin k → E) (i : Fin k) (j : Fin (ns i)) :
    (α ᵥ* blockDiagMatrix us) (finSigmaFinEquiv ⟨i, j⟩) = α i * us i j := by
  simp only [vecMul, dotProduct, blockDiagMatrix_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by rw [blockEmbed_apply_of_ne ns h.symm, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), blockEmbed_apply_self]

private lemma vecMul_blockDiag_eq_sum {k : ℕ} {ns : Fin k → ℕ} (us : ∀ i, Fin (ns i) → E)
    (α : Fin k → E) :
    α ᵥ* blockDiagMatrix us = ∑ i : Fin k, α i • blockEmbed ns i (us i) := by
  ext idx; obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [vecMul_blockDiag_apply', Finset.sum_apply, Finset.sum_eq_single i
    (fun l _ hli ↦ by simp [blockEmbed_apply_of_ne ns hli.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _))), Pi.smul_apply, blockEmbed_apply_self,
    smul_eq_mul]

private lemma vecMul_blockDiag_injective {k : ℕ} {ns : Fin k → ℕ} {us : ∀ i, Fin (ns i) → E}
    (hu0 : ∀ i, us i ≠ 0) :
    Function.Injective (fun α : Fin k → E ↦ α ᵥ* blockDiagMatrix us) :=
  fun α₁ α₂ h ↦ funext fun i ↦ sub_eq_zero.mp <| by
    by_contra hne
    have h0 : ∀ j, ((α₁ - α₂) ᵥ* blockDiagMatrix us) (finSigmaFinEquiv ⟨i, j⟩) = 0 := fun j ↦ by
      rw [Matrix.sub_vecMul, show α₁ ᵥ* blockDiagMatrix us = α₂ ᵥ* blockDiagMatrix us from h,
        sub_self, Pi.zero_apply]
    exact hu0 i <| funext fun j ↦
      (mul_eq_zero.mp (by simpa [vecMul_blockDiag_apply'] using h0 j)).resolve_left hne

private lemma gl_map_vecMul_inj {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (fun c : Fin n → E ↦ c ᵥ* A.1.map (algebraMap F E)) := fun _ _ hxy ↦ by
  have h := congrArg (· ᵥ* A⁻¹.1.map (algebraMap F E)) hxy
  simp only [Matrix.vecMul_vecMul, ← Matrix.map_mul] at h; simpa using h

/-- Permuting coordinates by an equivalence preserves `rankWeight`. -/
theorem rankWeight_comp_equiv {n m : ℕ} (e : Fin m ≃ Fin n) (v : Fin n → E) :
    rankWeight F (v ∘ e) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, Set.range_comp, e.range_eq_univ, Set.image_univ]

private lemma funCongrLeft_eq_comp {n m : ℕ} (e : Fin m ≃ Fin n) (v : Fin n → E) :
    (LinearEquiv.funCongrLeft E E e) v = v ∘ e := rfl

/-- Mapping a code by `LinearEquiv.funCongrLeft E E e` preserves `rankMinDist`. -/
theorem rankMinDist_map_funCongrLeft {n m : ℕ} (e : Fin m ≃ Fin n)
    (C : TauCeti.LinearCode E (Fin n)) :
    rankMinDist F (C.map (LinearEquiv.funCongrLeft E E e).toLinearMap) = rankMinDist F C := by
  rw [rankMinDist_eq_sInf_weight, rankMinDist_eq_sInf_weight]
  congr 1; ext d; simp only [Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨fun ⟨_, ⟨c, hc, rfl⟩, hc0, hd⟩ ↦ ⟨c, hc, fun h0 ↦ hc0 (by simp [h0]), ?_⟩,
    fun ⟨c, hc, hc0, hd⟩ ↦ ⟨_, ⟨c, hc, rfl⟩,
      fun h0 ↦ hc0 ((LinearEquiv.funCongrLeft E E e).map_eq_zero_iff.mp h0), ?_⟩⟩
  · rwa [funCongrLeft_eq_comp, rankWeight_comp_equiv] at hd
  · rwa [funCongrLeft_eq_comp, rankWeight_comp_equiv]

/-- Mapping a code by `LinearEquiv.funCongrLeft E E e` preserves `codeWeightCount`. -/
theorem codeWeightCount_map_funCongrLeft {n m : ℕ} (e : Fin m ≃ Fin n)
    (C : TauCeti.LinearCode E (Fin n)) (w : ℕ) :
    codeWeightCount F (C.map (LinearEquiv.funCongrLeft E E e).toLinearMap) w =
      codeWeightCount F C w := by
  rw [codeWeightCount_def, codeWeightCount_def, weightCount_def, weightCount_def]
  let f : (Fin n → E) ≃ (Fin m → E) := (LinearEquiv.funCongrLeft E E e).toEquiv
  refine Set.ncard_congr (fun v _ ↦ f.symm v)
    (fun v hv ↦ by
      rcases hv with ⟨⟨c, hc, hcv⟩, hw⟩
      have hv_eq : v = f c := hcv.symm
      rw [hv_eq, f.symm_apply_apply]
      refine ⟨hc, ?_⟩
      rw [hv_eq] at hw
      change rankWeight F ((LinearEquiv.funCongrLeft E E e) c) = w at hw
      rwa [funCongrLeft_eq_comp, rankWeight_comp_equiv] at hw)
    (fun _ _ _ _ h ↦ f.symm.injective h)
    (fun c ⟨hc, hw⟩ ↦ ⟨f c, ⟨⟨c, hc, rfl⟩, by
      change rankWeight F ((LinearEquiv.funCongrLeft E E e) c) = w
      rwa [funCongrLeft_eq_comp, rankWeight_comp_equiv]⟩, f.symm_apply_apply c⟩)

/-- Equivalent rank-metric codes have the same weight distribution counts `codeWeightCount`. -/
theorem codeWeightCount_eq_of_areRankCodeEquiv {n : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} (heq : AreRankCodeEquiv F C C') (w : ℕ) :
    codeWeightCount F C' w = codeWeightCount F C w := by
  obtain ⟨A, rfl⟩ := heq
  rw [codeWeightCount_def, codeWeightCount_def, weightCount_def, weightCount_def]
  refine Set.ncard_congr (fun v _ ↦ v ᵥ* A⁻¹.1.map (algebraMap F E))
    (fun v ⟨hv, hw⟩ ↦ by
      rcases (mem_codeMulMatrix_iff F).mp hv with ⟨c, hc, rfl⟩
      refine ⟨by rw [Matrix.vecMul_vecMul, ← Matrix.map_mul]; simpa using hc, ?_⟩
      simpa [← rankWeight_vecMul_gl F c A] using hw)
    (fun _ _ _ _ h ↦ gl_map_vecMul_inj F A⁻¹ h)
    (fun c ⟨hc, hw⟩ ↦ ⟨c ᵥ* A.1.map (algebraMap F E),
      ⟨(mem_codeMulMatrix_iff F).mpr ⟨c, hc, rfl⟩, (rankWeight_vecMul_gl F c A).trans hw⟩,
      by rw [Matrix.vecMul_vecMul, ← Matrix.map_mul]; simp⟩)

/-- **`prop:boundweightcompl` (first part, L785–788)**: in a block-diagonal generator matrix
`G = blockDiagMatrix us` with `rankWeight F (us i) = ns i`, if `α j ≠ 0`, then
`ns j ≤ rankWeight F (α ᵥ* G)`. -/
theorem rankWeight_vecMul_blockDiag_ge_of_ne_zero {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} (hus : ∀ i, rankWeight F (us i) = ns i)
    (α : Fin k → E) {j : Fin k} (hj : α j ≠ 0) :
    ns j ≤ rankWeight F (α ᵥ* blockDiagMatrix us) := by
  have _ : Module.Finite F (span F (Set.range (α ᵥ* blockDiagMatrix us))) := by
    rw [← range_evalVec]; infer_instance
  rw [← hus j, ← rankWeight_smul_of_ne_zero F hj (us j), rankWeight_def, rankWeight_def]
  refine Submodule.finrank_mono (span_le.mpr ?_)
  rintro _ ⟨r, rfl⟩
  exact subset_span ⟨finSigmaFinEquiv ⟨j, r⟩, by rw [vecMul_blockDiag_apply']; rfl⟩

/-- **`prop:boundweightcompl` / `eq:boundweightcompl` (supremum form)**:
`(Finset.univ.filter fun j ↦ α j ≠ 0).sup ns ≤ rankWeight F (α ᵥ* G)`. -/
theorem sup_rankWeight_le_vecMul_blockDiag [DecidableEq E] {k : ℕ} {ns : Fin k → ℕ}
    {G : Matrix (Fin k) (Fin (∑ i, ns i)) E} (hG : HasWeightComplementaryForm F ns G)
    (α : Fin k → E) :
    (Finset.univ.filter fun j ↦ α j ≠ 0).sup ns ≤ rankWeight F (α ᵥ* G) := by
  obtain ⟨us, hus, rfl⟩ := hG
  exact Finset.sup_le fun j hj ↦
    rankWeight_vecMul_blockDiag_ge_of_ne_zero F hus α (Finset.mem_filter.mp hj).2

/-- **`prop:boundweightcompl` (minimum distance, L789)**: for `k ≥ 1`, any code generated by a
weight-complementary matrix `G` of type `ns` (`Antitone ns`, `1 ≤ ns i`) has minimum rank
distance `ns ⟨k - 1, _⟩`. -/
theorem rankMinDist_eq_last_of_hasWeightComplementaryForm {k : ℕ} (hk : 1 ≤ k) {ns : Fin k → ℕ}
    (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i) {G : Matrix (Fin k) (Fin (∑ i, ns i)) E}
    (hG : HasWeightComplementaryForm F ns G) :
    rankMinDist F G.generatedBy = ns ⟨k - 1, by omega⟩ := by
  classical
  obtain ⟨us, hus, rfl⟩ := hG
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  have hle : rankMinDist F (blockDiagMatrix us).generatedBy ≤ ns ⟨k - 1, by omega⟩ := by
    let last : Fin k := ⟨k - 1, by omega⟩
    let c₀ : Fin (∑ i, ns i) → E := blockEmbed ns last (us last)
    have hc₀_mem : c₀ ∈ (blockDiagMatrix us).generatedBy := by
      rw [generatedBy_blockDiagMatrix, mem_piDirectSum_iff]; intro i
      rcases eq_or_ne i last with rfl | hne
      · refine mem_span_singleton.mpr ⟨1, funext fun j ↦ ?_⟩
        simp [c₀, blockEmbed_apply_self]
      · refine mem_span_singleton.mpr ⟨0, funext fun j ↦ ?_⟩
        simp [c₀, blockEmbed_apply_of_ne ns hne]
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hu0 last <| funext fun j ↦ by
      simpa [c₀] using congrFun h0 (finSigmaFinEquiv ⟨last, j⟩)
    exact (rankMinDist_le_rankWeight F hc₀_mem hc₀_ne).trans_eq
      ((rankWeight_blockEmbed F ns last (us last)).trans (hus last))
  have hge_d : ns ⟨k - 1, by omega⟩ ≤ rankMinDist F (blockDiagMatrix us).generatedBy := by
    rw [rankMinDist_eq_sInf_weight]
    refine le_csInf ⟨_, (blockDiagMatrix us).row ⟨0, by omega⟩,
      Matrix.row_mem_generatedBy (blockDiagMatrix us) ⟨0, by omega⟩, fun h0 ↦ hu0 ⟨0, by omega⟩ <|
      funext fun j ↦ by
        simpa [Matrix.row_apply', blockDiagMatrix_apply] using
          congrFun h0 (finSigmaFinEquiv ⟨⟨0, by omega⟩, j⟩), rfl⟩ ?_
    rintro d ⟨c, hc, hc0, rfl⟩
    obtain ⟨α, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    obtain ⟨j, hj⟩ : ∃ j : Fin k, α j ≠ 0 := by
      by_contra! hall; exact hc0 (by have h0 : α = 0 := funext hall; rw [h0, zero_vecMul])
    exact (hant (Fin.le_def.mpr (by dsimp; omega))).trans
      (rankWeight_vecMul_blockDiag_ge_of_ne_zero F hus α hj)
  exact le_antisymm hle hge_d

/-- **`prop:boundweightcompl` (equivalence-invariant form, L789)**: a completely decomposable
`[n, k]` code `C` of type `ns` (`k ≥ 1`) has `E`-dimension `k` and minimum distance `n_k`. -/
theorem rankMinDist_eq_last_of_isCompletelyDecomposableType [FiniteDimensional F E]
    {n k : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) :
    Module.finrank E C = k ∧ rankMinDist F C = ns ⟨k - 1, by omega⟩ := by
  refine ⟨(isNondegenerateCode_of_isCompletelyDecomposableType F hC).2, ?_⟩
  obtain ⟨hant, hge, _, hn, us, hus, heq⟩ := hC
  have hd₁ := rankMinDist_eq_of_areRankCodeEquiv F heq
  rw [rankMinDist_map_funCongrLeft, ← generatedBy_blockDiagMatrix] at hd₁
  exact hd₁.symm.trans
    (rankMinDist_eq_last_of_hasWeightComplementaryForm F hk hant hge ⟨us, hus, rfl⟩)

/-- **`eq:singletoncompletely` (L799–802)**: Singleton-like bound specialized to a completely
decomposable `[n, k]` code `C` of type `ns` (`k ≥ 1`). -/
theorem delsarte_singleton_bound_of_isCompletelyDecomposableType [FiniteDimensional F E]
    {n k : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) :
    Module.finrank F E * k ≤
      max (Module.finrank F E) n *
        (min n (Module.finrank F E) - ns ⟨k - 1, by omega⟩ + 1) := by
  obtain ⟨hdim, hd⟩ := rankMinDist_eq_last_of_isCompletelyDecomposableType F hk hC
  exact (delsarte_singleton_bound F hdim hk hd).2.2

/-- **Non-MRD Proposition (`L806–808`)**: a completely decomposable `[n, k]_{E/F}` code `C` of
type `ns` with `1 < k < n` is never an MRD code (holds over any field `F` and finite-dimensional
extension `E / F`). -/
theorem not_isMRDCode_of_isCompletelyDecomposableType [FiniteDimensional F E]
    {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) (hk : 1 < k) (hkn : k < n) (d : ℕ) :
    ¬ IsMRDCode F E n k d C := by
  rintro ⟨_, _, hd, _, heq⟩
  have hmin := (rankMinDist_eq_last_of_isCompletelyDecomposableType F (by omega) hC).2
  set nk := ns ⟨k - 1, by omega⟩; set m := Module.finrank F E
  have hnk_ge : 1 ≤ nk := hC.2.1 ⟨k - 1, by omega⟩
  have hnk_lt : nk < m := hC.2.2.1 ⟨k - 1, by omega⟩
  have hn_ge : k * nk ≤ n := by
    rw [hC.2.2.2.1]
    calc k * nk = ∑ _ : Fin k, nk := by simp
      _ ≤ ∑ i : Fin k, ns i := Finset.sum_le_sum fun i _ ↦
        hC.1 (Fin.le_def.mpr (by dsimp; omega))
  have hd_eq : d = nk := hd ▸ hmin
  rw [hd_eq] at heq
  by_cases hnm : n ≤ m
  · rw [max_eq_left hnm, min_eq_left hnm] at heq
    have hm0 : 0 < m := Module.finrank_pos
    have hkeq : k = n - nk + 1 := Nat.eq_of_mul_eq_mul_left hm0 heq
    have hnk_le_n : nk ≤ n := le_trans (Nat.le_mul_of_pos_left nk (by omega)) hn_ge
    zify [hnk_le_n] at hkeq
    have hnk1 : nk = 1 := by nlinarith
    have := hC.2.2.2.1; omega
  · have hmn : m ≤ n := le_of_not_ge hnm
    rw [max_eq_right hmn, min_eq_right hmn] at heq
    by_cases hnk1 : nk = 1
    · rw [hnk1, Nat.sub_add_cancel (by exact Module.finrank_pos)] at heq
      have hm0 : 0 < m := Module.finrank_pos
      have : k = n := Nat.eq_of_mul_eq_mul_left hm0 (by nlinarith)
      omega
    · have hprod : m + (nk - 1) * (m - nk) = nk * (m - nk + 1) := by
        zify [show 1 ≤ nk by omega, show nk ≤ m by omega]; ring
      have hpos : 0 < k * ((nk - 1) * (m - nk)) := Nat.mul_pos (by omega)
        (Nat.mul_pos (by omega) (by omega))
      have hlt_rhs : m * k < n * (m - nk + 1) := by
        calc m * k < k * m + k * ((nk - 1) * (m - nk)) := by nlinarith
          _ = k * (m + (nk - 1) * (m - nk)) := by ring
          _ = (k * nk) * (m - nk + 1) := by rw [hprod, mul_assoc]
          _ ≤ n * (m - nk + 1) := Nat.mul_le_mul_right _ hn_ge
      omega

end WeightBounds

/-! ### 2. Shortened and Punctured Codes (`L823–834`) -/

section ShortenPuncture

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- `shortenedBlockCode us t` is nested antitonely in `t`: `t₁ ≤ t₂ → Σ(C, t₂) ≤ Σ(C, t₁)`. -/
theorem shortenedBlockCode_antitone {k : ℕ} {ns : Fin k → ℕ}
    (us : ∀ i : Fin k, Fin (ns i) → E) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    shortenedBlockCode us t₂ ≤ shortenedBlockCode us t₁ := by
  rintro c hc
  obtain ⟨α, hα, rfl⟩ := mem_shortenedBlockCode_iff.mp hc
  exact mem_shortenedBlockCode_iff.mpr ⟨α, fun i hi ↦ hα i (lt_of_lt_of_le hi ht), rfl⟩

/-- The `t`-shortened code `shortenedBlockCode us t` (`t ≤ k`) has `E`-dimension `k - t`. -/
theorem finrank_shortenedBlockCode {k : ℕ} {ns : Fin k → ℕ}
    {us : ∀ i : Fin k, Fin (ns i) → E} (hge : ∀ i, 1 ≤ ns i)
    (hus : ∀ i, rankWeight F (us i) = ns i) {t : ℕ} (ht : t ≤ k) :
    Module.finrank E (shortenedBlockCode us t) = k - t := by
  classical
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  let eIdx : {i : Fin k // t ≤ (i : ℕ)} ≃ Fin (k - t) :=
    { toFun := fun i ↦ ⟨i.1.1 - t, by omega⟩
      invFun := fun j ↦ ⟨⟨t + j.1, by omega⟩, Nat.le_add_right t j.1⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  let lift : (Fin (k - t) → E) → Fin k → E := fun g i ↦
    if hi : t ≤ (i : ℕ) then g (eIdx ⟨i, hi⟩) else 0
  have hsum : ∀ g : Fin (k - t) → E,
      (∑ i : Fin k, lift g i • blockEmbed ns i (us i)) =
        ∑ j : Fin (k - t), g j • blockEmbed ns ⟨t + j.1, by omega⟩ (us ⟨t + j.1, by omega⟩) := by
    intro g
    have hsplit : (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun (i : Fin k) ↦ t ≤ i.1),
          lift g i • blockEmbed ns i (us i)) +
        ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun (i : Fin k) ↦ ¬ t ≤ i.1),
          lift g i • blockEmbed ns i (us i) =
        ∑ i : Fin k, lift g i • blockEmbed ns i (us i) :=
      Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun (i : Fin k) ↦ t ≤ i.1) (fun i ↦ lift g i • blockEmbed ns i (us i))
    have hzero : ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun (i : Fin k) ↦ ¬ t ≤ i.1),
        lift g i • blockEmbed ns i (us i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [lift, (Finset.mem_filter.mp hi).2]
    rw [← hsplit, hzero, add_zero]
    refine Finset.sum_bij (fun (i : Fin k) hi ↦ eIdx ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ congrArg Subtype.val (eIdx.injective h))
      (fun j _ ↦ ⟨⟨t + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right t j.1⟩,
        Fin.ext (by dsimp [eIdx]; omega)⟩)
      (fun i hi ↦ by
        have hti : t ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        have heq : (⟨t + (eIdx ⟨i, hti⟩).1, by omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp [eIdx]; omega)
        simp only [lift, dite_eq_left hti]
        exact congrArg (fun x : Fin k ↦ g (eIdx ⟨i, hti⟩) • blockEmbed ns x (us x)) heq.symm)
  let Φ : (Fin (k - t) → E) →ₗ[E] shortenedBlockCode us t :=
    { toFun := fun g ↦
        ⟨∑ j : Fin (k - t), g j • blockEmbed ns ⟨t + j.1, by omega⟩ (us ⟨t + j.1, by omega⟩),
          mem_shortenedBlockCode_iff.mpr
            ⟨lift g, fun i hi ↦ by simp [lift, show ¬ t ≤ i.1 by omega], (hsum g).symm⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun g hg ↦ by
    have h0 : lift g ᵥ* blockDiagMatrix us = 0 :=
      (vecMul_blockDiag_eq_sum us (lift g)).trans ((hsum g).trans (congrArg Subtype.val hg))
    have hlift0 : lift g = 0 := vecMul_blockDiag_injective hu0 (h0.trans (zero_vecMul _).symm)
    ext j; have h := congrFun hlift0 ⟨t + j.1, by omega⟩
    simpa [lift, eIdx] using h
  have hsurj : Function.Surjective Φ := fun ⟨c, hc⟩ ↦ by
    obtain ⟨α, hα, rfl⟩ := mem_shortenedBlockCode_iff.mp hc
    let g : Fin (k - t) → E := fun j ↦ α ⟨t + j.1, by omega⟩
    refine ⟨g, Subtype.ext ?_⟩
    change (∑ j : Fin (k - t), g j • blockEmbed ns ⟨t + j.1, by omega⟩ (us ⟨t + j.1, by omega⟩)) =
      ∑ i : Fin k, α i • blockEmbed ns i (us i)
    rw [← hsum g]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hti : t ≤ (i : ℕ)
    · have heq : (⟨t + (eIdx ⟨i, hti⟩).1, by omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp [eIdx]; omega)
      simp only [lift, dite_eq_left hti]; dsimp only [g]; rw [heq]
    · simp [lift, hti, hα i (by omega)]
  rw [← (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

/-- For `t < k`, the `t`-shortened code `shortenedBlockCode us t` has minimum rank distance
`ns ⟨k - 1, _⟩`. -/
theorem rankMinDist_shortenedBlockCode {k : ℕ} {ns : Fin k → ℕ}
    (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i) {us : ∀ i : Fin k, Fin (ns i) → E}
    (hus : ∀ i, rankWeight F (us i) = ns i) {t : ℕ} (ht : t < k) :
    rankMinDist F (shortenedBlockCode us t) = ns ⟨k - 1, by omega⟩ := by
  classical
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  let last : Fin k := ⟨k - 1, by omega⟩
  let c₀ : Fin (∑ i, ns i) → E := blockEmbed ns last (us last)
  have hc₀_mem : c₀ ∈ shortenedBlockCode us t := mem_shortenedBlockCode_iff.mpr
    ⟨Pi.single (M := fun _ : Fin k ↦ E) last 1, fun (i : Fin k) hi ↦ by
      rw [Pi.single_eq_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (by change i.1 < k - 1; omega)))], by
      have hs : (∑ i : Fin k, Pi.single (M := fun _ : Fin k ↦ E) last (1 : E) i •
          blockEmbed ns i (us i)) = c₀ := by
        calc (∑ i : Fin k, Pi.single (M := fun _ : Fin k ↦ E) last (1 : E) i •
                blockEmbed ns i (us i))
            = Pi.single (M := fun _ : Fin k ↦ E) last (1 : E) last • blockEmbed ns last (us last) :=
                Finset.sum_eq_single last (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
                  (fun h ↦ False.elim (h (Finset.mem_univ _)))
          _ = c₀ := by simp [c₀]
      exact hs.symm⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hu0 last <| funext fun j ↦ by
    simpa [c₀] using congrFun h0 (finSigmaFinEquiv ⟨last, j⟩)
  have hle : rankMinDist F (shortenedBlockCode us t) ≤ ns last :=
    (rankMinDist_le_rankWeight F hc₀_mem hc₀_ne).trans_eq
      ((rankWeight_blockEmbed F ns last (us last)).trans (hus last))
  have hge_d : ns last ≤ rankMinDist F (shortenedBlockCode us t) := by
    rw [rankMinDist_eq_sInf_weight]
    refine le_csInf ⟨_, c₀, hc₀_mem, hc₀_ne, rfl⟩ ?_
    rintro d ⟨c, hc, hc0, rfl⟩
    obtain ⟨α, _, rfl⟩ := mem_shortenedBlockCode_iff.mp hc
    rw [← vecMul_blockDiag_eq_sum] at hc0 ⊢
    obtain ⟨j, hj⟩ : ∃ j : Fin k, α j ≠ 0 := by
      by_contra! hall; exact hc0 (by rw [show α = 0 from funext hall, zero_vecMul])
    exact (hant (Fin.le_def.mpr (by dsimp [last]; omega))).trans
      (rankWeight_vecMul_blockDiag_ge_of_ne_zero F hus α hj)
  exact le_antisymm hle hge_d

/-- For `t < k`, `puncturedBlockCode us t` is completely decomposable of type
`fun j ↦ ns (puncturedBlockIdx k t j)` with `E`-dimension `k - t` and minimum distance
`ns ⟨k - 1, _⟩`. -/
theorem isCompletelyDecomposableType_puncturedBlockCode [FiniteDimensional F E] {k : ℕ}
    {ns : Fin k → ℕ} (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i)
    (hlt : ∀ i, ns i < Module.finrank F E) {us : ∀ i : Fin k, Fin (ns i) → E}
    (hus : ∀ i, rankWeight F (us i) = ns i) {t : ℕ} (ht : t < k) :
    IsCompletelyDecomposableType F (puncturedBlockCode us t)
        (fun j : Fin (k - t) ↦ ns (puncturedBlockIdx k t j)) ∧
      Module.finrank E (puncturedBlockCode us t) = k - t ∧
      rankMinDist F (puncturedBlockCode us t) = ns ⟨k - 1, by omega⟩ := by
  let ns' : Fin (k - t) → ℕ := fun j ↦ ns (puncturedBlockIdx k t j)
  let us' : ∀ j : Fin (k - t), Fin (ns' j) → E := fun j ↦ us (puncturedBlockIdx k t j)
  have hmap : (puncturedBlockCode us t).map
      (LinearEquiv.funCongrLeft E E (finCongr rfl).symm).toLinearMap =
      puncturedBlockCode us t := by ext; simp
  have hcomp : IsCompletelyDecomposableType F (puncturedBlockCode us t) ns' :=
    ⟨fun i j h ↦ hant (Fin.le_def.mpr (by
      simp only [val_puncturedBlockIdx]; have : (i : ℕ) ≤ j := Fin.le_def.mp h; omega)),
      fun j ↦ hge _, fun j ↦ hlt _, rfl, us', fun j ↦ hus _, by
      rw [hmap]; exact areRankCodeEquiv_refl F (puncturedBlockCode us t)⟩
  obtain ⟨hdim, hd⟩ := rankMinDist_eq_last_of_isCompletelyDecomposableType F (by omega) hcomp
  have hlast : ns' ⟨k - t - 1, by omega⟩ = ns ⟨k - 1, by omega⟩ := by
    dsimp [ns']; congr 1; apply Fin.ext; rw [val_puncturedBlockIdx]; dsimp; omega
  exact ⟨hcomp, hdim, hlast ▸ hd⟩

end ShortenPuncture

/-! ### 3. Minimum-Weight Codewords in Shortened Layers (`lm:numberpointsweightcomplementary`,
`th:numberpointsweightcomplementary`, `cor:boundminimumnonprime`) -/

section MinWeightCount

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- Dual-multiplier identity `(U₁^{⊥*} U₂)^{⊥*} = {x ∈ E | x U₂ ⊆ U₁}` for any finite
extension `E / F` with nonvanishing trace. -/
theorem mem_traceDualOne_subspaceMul_traceDualOne_iff [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) (U₁ U₂ : Submodule F E) (x : E) :
    x ∈ traceDualOne F (subspaceMul (traceDualOne F U₁) U₂) ↔ ∀ b ∈ U₂, x * b ∈ U₁ := by
  rw [mem_traceDualOne_iff]; refine ⟨fun hx b hb ↦ ?_, fun hx z hz ↦ ?_⟩
  · rw [← traceDualOne_traceDualOne htr U₁, mem_traceDualOne_iff]
    intro a ha; rw [show a * (x * b) = a * b * x by ring]
    exact hx (a * b) (mul_mem_subspaceMul ha hb)
  · refine Submodule.subspaceMul_induction_on hz (fun a ha b hb ↦ ?_) (by simp)
      (fun u v hu hv ↦ by rw [add_mul, map_add, hu, hv, add_zero])
      (fun r u hu ↦ by rw [smul_mul_assoc, map_smul, hu, smul_zero])
    rw [show a * b * x = (x * b) * a by ring]
    exact (mem_traceDualOne_iff F).mp ha (x * b) (hx b hb)

/-- **`lm:numberpointsweightcomplementary` (L840–914)**: characterization of codewords of weight
`n_t` in `Σ(C, t) \ Σ(C, t + 1)`. -/
theorem mem_shortenedBlockCode_sdiff_rankWeight_eq_iff [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {k : ℕ} {ns : Fin k → ℕ}
    (hge : ∀ i, 1 ≤ ns i) {us : ∀ i : Fin k, Fin (ns i) → E}
    (hus : ∀ i, rankWeight F (us i) = ns i) (t : Fin k) (c : Fin (∑ i, ns i) → E) :
    (c ∈ (shortenedBlockCode us t.1 : Set _) \ (shortenedBlockCode us (t.1 + 1) : Set _) ∧
        rankWeight F c = ns t) ↔
      ∃ (β : E) (ξ : Fin k → E), β ≠ 0 ∧ (∀ i : Fin k, i < t → ξ i = 0) ∧ ξ t = 1 ∧
        (∀ h : Fin k, t < h →
          ξ h ∈ traceDualOne F (subspaceMul (traceDualOne F (span F (Set.range (us t))))
            (span F (Set.range (us h))))) ∧
        c = β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i) := by
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  let U : Fin k → Submodule F E := fun i ↦ span F (Set.range (us i))
  refine ⟨fun ⟨⟨hc_in, hc_not⟩, hw⟩ ↦ ?_, ?_⟩
  · obtain ⟨α, hα, rfl⟩ := mem_shortenedBlockCode_iff.mp hc_in
    have hαt : α t ≠ 0 := fun ht0 ↦ hc_not <| mem_shortenedBlockCode_iff.mpr
      ⟨α, fun i hi ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact hα i hlt
        · exact (Fin.ext heq : i = t) ▸ ht0, rfl⟩
    let β := α t; let ξ : Fin k → E := fun i ↦ β⁻¹ * α i
    have hβ0 : β ≠ 0 := hαt
    have hc_eq : (∑ i : Fin k, α i • blockEmbed ns i (us i)) =
        β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, show β * ξ i = α i by simp [ξ, mul_inv_cancel_left₀ hβ0]]
    refine ⟨β, ξ, hβ0, fun i hi ↦ by simp [ξ, hα i hi],
      by simp [ξ, β, inv_mul_cancel₀ hαt],
      fun h hth ↦ (mem_traceDualOne_subspaceMul_traceDualOne_iff F htr (U t) (U h) (ξ h)).mpr
        ?_, hc_eq⟩
    let c' : Fin (∑ i, ns i) → E := β⁻¹ • (∑ i : Fin k, α i • blockEmbed ns i (us i))
    have hUt_le : U t ≤ span F (Set.range c') := span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸
      subset_span ⟨finSigmaFinEquiv ⟨t, r⟩, by
        simp [c', ← vecMul_blockDiag_eq_sum, vecMul_blockDiag_apply', β, inv_mul_cancel_left₀ hβ0]⟩
    have hc'w : rankWeight F c' = ns t :=
      (rankWeight_smul_of_ne_zero F (inv_ne_zero hβ0) _).trans hw
    have hUt_eq : U t = span F (Set.range c') := eq_of_le_of_finrank_eq hUt_le <| by
      rw [← rankWeight_def, hus t, ← hc'w, rankWeight_def]
    intro b hb
    refine span_induction (p := fun y _ ↦ ξ h * y ∈ U t) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact (U t).add_mem ha hb)
      (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact (U t).smul_mem r ha) hb
    rintro _ ⟨r, rfl⟩
    rw [hUt_eq]; refine subset_span ⟨finSigmaFinEquiv ⟨h, r⟩, ?_⟩
    simp [c', ← vecMul_blockDiag_eq_sum, vecMul_blockDiag_apply', ξ, mul_assoc]
  · rintro ⟨β, ξ, hβ0, hξ_lt, hξt, hξ_dual, rfl⟩
    let α : Fin k → E := fun i ↦ β * ξ i
    have hc_eq : β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i) =
        ∑ i : Fin k, α i • blockEmbed ns i (us i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]
    have hc_in : (β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i)) ∈ shortenedBlockCode us t.1 :=
      hc_eq ▸ mem_shortenedBlockCode_iff.mpr
        ⟨α, fun i hi ↦ by simp [α, hξ_lt i hi], rfl⟩
    have hc_not : (β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i)) ∉
        shortenedBlockCode us (t.1 + 1) := by
      intro hmem
      obtain ⟨α', hα', hsum'⟩ := mem_shortenedBlockCode_iff.mp hmem
      have hα_eq : α' = α := vecMul_blockDiag_injective hu0 <| by
        dsimp only; rw [vecMul_blockDiag_eq_sum, vecMul_blockDiag_eq_sum, ← hsum', ← hc_eq]
      have h0 : α t = 0 := hα_eq ▸ hα' t (by omega)
      simp [α, hξt, hβ0] at h0
    have hw_ge : ns t ≤ rankWeight F (β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i)) := by
      rw [hc_eq, ← vecMul_blockDiag_eq_sum]
      exact rankWeight_vecMul_blockDiag_ge_of_ne_zero F hus α (by simp [α, hξt, hβ0])
    have hw_le : rankWeight F (β • ∑ i : Fin k, ξ i • blockEmbed ns i (us i)) ≤ ns t := by
      rw [← rankWeight_smul_of_ne_zero F (inv_ne_zero hβ0), inv_smul_smul₀ hβ0, ← hus t,
        rankWeight_def, rankWeight_def]
      refine Submodule.finrank_mono (span_le.mpr ?_)
      rintro _ ⟨idx, rfl⟩; obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
      have heval : (∑ l : Fin k, ξ l • blockEmbed ns l (us l)) (finSigmaFinEquiv ⟨i, r⟩) =
          ξ i * us i r := by
        rw [← vecMul_blockDiag_eq_sum, vecMul_blockDiag_apply']
      rw [heval]
      rcases lt_trichotomy i t with hlt | rfl | hgt
      · rw [hξ_lt i hlt, zero_mul]; exact zero_mem _
      · rw [hξt, one_mul]; exact subset_span (Set.mem_range_self r)
      · exact (mem_traceDualOne_subspaceMul_traceDualOne_iff F htr (U t) (U i) (ξ i)).mp
          (hξ_dual i hgt) (us i r) (subset_span (Set.mem_range_self r))
    exact ⟨⟨hc_in, hc_not⟩, le_antisymm hw_le hw_ge⟩

private lemma choose_shortened_eq {k : ℕ} {ns : Fin k → ℕ} {us : ∀ i : Fin k, Fin (ns i) → E}
    (hu0 : ∀ i, us i ≠ 0) {t : ℕ} {c : Fin (∑ i, ns i) → E} (hc : c ∈ shortenedBlockCode us t)
    (α : Fin k → E) (hα : c = ∑ i : Fin k, α i • blockEmbed ns i (us i)) :
    Classical.choose (mem_shortenedBlockCode_iff.mp hc) = α :=
  vecMul_blockDiag_injective hu0 <| by
    dsimp only
    rw [vecMul_blockDiag_eq_sum, vecMul_blockDiag_eq_sum,
      ← (Classical.choose_spec (mem_shortenedBlockCode_iff.mp hc)).2, hα]

private lemma ncard_biUnion_finset {ι α : Type*} (s : Finset ι) {f : ι → Set α}
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert] at hdisj
    have hdisj' : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_right]; intro x hx hfa
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      exact (Set.disjoint_left.mp (hdisj (Set.mem_insert a _)
        (Set.mem_insert_of_mem a hi) (fun h ↦ ha (h ▸ hi)))) hfa hxi
    have hfin_s : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [show (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i by
        ext x; simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ hi.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr ⟨i, h, hx⟩),
          fun h ↦ h.elim (fun hx ↦ ⟨a, Or.inl rfl, hx⟩) (fun ⟨i, hi, hx⟩ ↦ ⟨i, Or.inr hi, hx⟩)⟩,
      Finset.sum_insert ha,
      Set.ncard_union_eq hdisj' (hfin a (Finset.mem_insert_self a s)) hfin_s,
      ih (hdisj.subset (Set.subset_insert _ _)) fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]

private lemma weightCount_shortened_sdiff [Finite E] {k : ℕ} {ns : Fin k → ℕ}
    (hge : ∀ i, 1 ≤ ns i) {us : ∀ i : Fin k, Fin (ns i) → E}
    (hus : ∀ i, rankWeight F (us i) = ns i) (t : Fin k) :
    weightCount F
        ((shortenedBlockCode us t.1 : Set (Fin (∑ i, ns i) → E)) \
          (shortenedBlockCode us (t.1 + 1) : Set (Fin (∑ i, ns i) → E)))
        (ns t) =
      (Nat.card E - 1) *
        ∏ h ∈ (Finset.Ioo (t : ℕ) k).attach,
          Nat.card F ^ (Module.finrank F E -
            Module.finrank F (subspaceMul (traceDualOne F (span F (Set.range (us t))))
              (span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩))))) := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by have := hus i; simp [h0] at this; have := hge i; omega
  let htr := trace_ne_zero_of_finite (F := F) (E := E)
  let U : Fin k → Submodule F E := fun i ↦ span F (Set.range (us i))
  let W : Fin k → Submodule F E := fun h ↦ traceDualOne F (subspaceMul (traceDualOne F (U t)) (U h))
  let S : Set (Fin (∑ i, ns i) → E) :=
    {c | c ∈ (shortenedBlockCode us t.1 : Set _) \ (shortenedBlockCode us (t.1 + 1) : Set _) ∧
      rankWeight F c = ns t}
  let idxSet := Finset.Ioo (t : ℕ) k
  let Dom := Eˣ × ((h : idxSet) → W ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)
  let ξf (ξ : (h : idxSet) → W ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩) (i : Fin k) : E :=
    if hti : t < i then (ξ ⟨i.1, Finset.mem_Ioo.mpr ⟨hti, i.2⟩⟩ : E)
    else if i = t then 1 else 0
  let e : Dom ≃ S :=
    { toFun := fun ⟨u, ξ⟩ ↦
        ⟨(u : E) • ∑ i : Fin k, ξf ξ i • blockEmbed ns i (us i),
          (mem_shortenedBlockCode_sdiff_rankWeight_eq_iff F htr hge hus t _).mpr
            ⟨(u : E), ξf ξ, u.ne_zero, fun i hi ↦ by simp [ξf, not_lt.mpr hi.le, hi.ne],
              by simp [ξf], fun h hth ↦ by
                dsimp only [ξf]; rw [dite_eq_left hth]
                exact (ξ ⟨h.1, Finset.mem_Ioo.mpr ⟨hth, h.2⟩⟩).2, rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦
        let hdiff := (Set.mem_sdiff c).mp hc.1
        let α := Classical.choose (mem_shortenedBlockCode_iff.mp hdiff.1)
        let hα := Classical.choose_spec (mem_shortenedBlockCode_iff.mp hdiff.1)
        have hαt : α t ≠ 0 := fun ht0 ↦ hdiff.2 <| mem_shortenedBlockCode_iff.mpr
          ⟨α, fun i hi ↦ by
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
            · exact hα.1 i hlt
            · exact (Fin.ext heq : i = t) ▸ ht0, hα.2⟩
        let u := Units.mk0 (α t) hαt
        have hmem_ex := (mem_shortenedBlockCode_sdiff_rankWeight_eq_iff F htr hge hus t c).mp hc
        let ξ : (h : idxSet) → W ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩ := fun h ↦
          ⟨(u : E)⁻¹ * α ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩, by
            obtain ⟨β, ξ₀, hβ0, hξ0_lt, hξ0_t, hξ0_d, hc0⟩ := hmem_ex
            have hα_eq : (fun i ↦ β * ξ₀ i) = α := vecMul_blockDiag_injective hu0 <| by
              dsimp only; rw [vecMul_blockDiag_eq_sum, vecMul_blockDiag_eq_sum, ← hα.2]
              rw [Finset.smul_sum] at hc0
              exact (Finset.sum_congr rfl fun i _ ↦ (smul_smul β (ξ₀ i) _).symm).trans hc0.symm
            have hβ_eq : β = (u : E) := by
              have h := congrFun hα_eq t; simpa [u, hξ0_t] using h
            have hξ_eq : ξ₀ ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩ =
                (u : E)⁻¹ * α ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩ := by
              have h1 := congrFun hα_eq ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩
              rw [← h1, hβ_eq, inv_mul_cancel_left₀ u.ne_zero]
            rw [← hξ_eq]; exact hξ0_d _ (Finset.mem_Ioo.mp h.2).1⟩
        ⟨u, ξ⟩
      left_inv := fun ⟨u, ξ⟩ ↦ by
        have hc_eq : (u : E) • ∑ i : Fin k, ξf ξ i • blockEmbed ns i (us i) =
            ∑ i : Fin k, ((u : E) * ξf ξ i) • blockEmbed ns i (us i) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        have hc_mem : (u : E) • ∑ i : Fin k, ξf ξ i • blockEmbed ns i (us i) ∈
            shortenedBlockCode us t.1 := mem_shortenedBlockCode_iff.mpr
          ⟨fun i ↦ (u : E) * ξf ξ i, fun i hi ↦ by
            have hlt : i < t := Fin.lt_def.mpr hi
            simp [ξf, not_lt.mpr hlt.le, hlt.ne], hc_eq⟩
        have hα_eq := choose_shortened_eq hu0 hc_mem (fun i ↦ (u : E) * ξf ξ i) hc_eq
        refine Prod.ext (Units.ext ?_) (funext fun h ↦ Subtype.ext ?_)
        · dsimp only [Units.val_mk0]
          change Classical.choose (mem_shortenedBlockCode_iff.mp hc_mem) t = (u : E)
          rw [hα_eq]; simp [ξf]
        · dsimp only [Units.val_mk0]
          change (Classical.choose (mem_shortenedBlockCode_iff.mp hc_mem) t)⁻¹ *
            Classical.choose (mem_shortenedBlockCode_iff.mp hc_mem)
              ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩ = (ξ h : E)
          rw [hα_eq]
          have hth : t < ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩ := (Finset.mem_Ioo.mp h.2).1
          simp [ξf, hth]
      right_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        dsimp only
        set hdiff := (Set.mem_sdiff c).mp hc.1
        set α := Classical.choose (mem_shortenedBlockCode_iff.mp hdiff.1)
        have hα := Classical.choose_spec (mem_shortenedBlockCode_iff.mp hdiff.1)
        rw [Finset.smul_sum]; conv_rhs => rw [hα.2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]; congr 1
        by_cases hti : t < i
        · dsimp only [ξf]; rw [dite_eq_left hti]
          exact mul_inv_cancel_left₀ (Units.ne_zero _) _
        · by_cases hit : i = t
          · subst hit; dsimp only [ξf]; simp
          · have hlt : i.1 < t.1 := lt_of_le_of_ne (not_lt.mp hti) (Fin.val_ne_of_ne hit)
            dsimp only [ξf]; simp [hti, hit, hα.1 i hlt] }
  rw [weightCount_def, show {v : Fin (∑ i, ns i) → E | _} = S from rfl,
    ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod]
  congr 1
  · let _ : Fintype E := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  · rw [Nat.card_pi, Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [Module.natCard_eq_pow_finrank (K := F)]
    congr 1
    have hcod := finrank_traceDualOne_add_finrank htr
      (subspaceMul (traceDualOne F (U t)) (U ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩))
    dsimp only [W, U] at hcod ⊢
    omega

/-- Partition of minimum-weight codewords across the shortened layers `Σ(C, t) \ Σ(C, t + 1)`. -/
theorem codeWeightCount_min_eq_sum_shortened [Finite E] {k : ℕ} (hk : 1 ≤ k)
    {ns : Fin k → ℕ} (_hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i)
    {us : ∀ i : Fin k, Fin (ns i) → E} (hus : ∀ i, rankWeight F (us i) = ns i) {l : ℕ}
    (_hl : l < k) (_hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    codeWeightCount F (blockDiagMatrix us).generatedBy (ns ⟨k - 1, by omega⟩) =
      ∑ t ∈ Finset.Ico (k - 1 - l) k,
        weightCount F
          ((shortenedBlockCode us t : Set (Fin (∑ i, ns i) → E)) \
            (shortenedBlockCode us (t + 1) : Set (Fin (∑ i, ns i) → E)))
          (ns ⟨k - 1, by omega⟩) := by
  classical
  set nk := ns ⟨k - 1, by omega⟩
  have hdisj : (Finset.Ico (k - 1 - l) k : Set ℕ).PairwiseDisjoint fun t ↦
      {v : Fin (∑ i, ns i) → E |
        v ∈ (shortenedBlockCode us t : Set (Fin (∑ i, ns i) → E)) \
          (shortenedBlockCode us (t + 1) : Set (Fin (∑ i, ns i) → E)) ∧ rankWeight F v = nk} := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hv₁.1.2 (shortenedBlockCode_antitone us (Nat.succ_le_of_lt hlt) hv₂.1.1)
    · exact hv₂.1.2 (shortenedBlockCode_antitone us (Nat.succ_le_of_lt hgt) hv₁.1.1)
  have hset : {v : Fin (∑ i, ns i) → E |
        v ∈ ((blockDiagMatrix us).generatedBy : Set (Fin (∑ i, ns i) → E)) ∧
          rankWeight F v = nk} =
      ⋃ t ∈ Finset.Ico (k - 1 - l) k, {v |
        v ∈ (shortenedBlockCode us t : Set (Fin (∑ i, ns i) → E)) \
          (shortenedBlockCode us (t + 1) : Set (Fin (∑ i, ns i) → E)) ∧ rankWeight F v = nk} := by
    ext v; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_iUnion, Finset.mem_Ico]
    refine ⟨fun ⟨hv, hw⟩ ↦ ?_, fun ⟨t, ⟨_, htk⟩, ⟨hv, _⟩, hw⟩ ↦ ?_⟩
    · obtain ⟨α, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
      have hex : ∃ i : ℕ, ∃ hi : i < k, α ⟨i, hi⟩ ≠ 0 := by
        by_contra! hall
        have h0 : α = 0 := funext fun i ↦ hall i.1 i.2
        have hnk0 : nk = 0 := by simpa [h0] using hw.symm
        have := hge ⟨k - 1, by omega⟩; omega
      let t₀ := Nat.find hex
      have ht₀_spec := Nat.find_spec hex
      have ht₀_lt : t₀ < k := ht₀_spec.1
      have hmin_le : k - 1 - l ≤ t₀ := by
        by_contra hlt
        have hlt_ns : nk < ns ⟨t₀, ht₀_lt⟩ :=
          hprev ⟨t₀, ht₀_lt⟩ (by change t₀ < k - 1 - l; omega)
        have hge_w := rankWeight_vecMul_blockDiag_ge_of_ne_zero F hus α ht₀_spec.2
        change rankWeight F (α ᵥ* blockDiagMatrix us) = nk at hw
        dsimp only [t₀] at hlt_ns hge_w
        omega
      refine ⟨t₀, ⟨hmin_le, ht₀_lt⟩, ⟨⟨mem_shortenedBlockCode_iff.mpr ⟨α, fun i hi ↦ by
          by_contra hnz; exact Nat.find_min hex hi ⟨i.2, hnz⟩,
          vecMul_blockDiag_eq_sum us α⟩, fun hmem ↦ ?_⟩, hw⟩⟩
      obtain ⟨α', hα', hsum⟩ := mem_shortenedBlockCode_iff.mp hmem
      have hu0 : ∀ i, us i ≠ 0 := fun i h0 ↦ by
        have := hus i; simp [h0] at this; have := hge i; omega
      have hα_eq := vecMul_blockDiag_injective hu0 <|
        (vecMul_blockDiag_eq_sum us α').trans hsum.symm
      have h0 : α ⟨t₀, ht₀_lt⟩ = 0 := hα_eq ▸ hα' ⟨t₀, ht₀_lt⟩ (by change t₀ < t₀ + 1; omega)
      exact ht₀_spec.2 h0
    · obtain ⟨α, _, rfl⟩ := mem_shortenedBlockCode_iff.mp hv
      exact ⟨Matrix.mem_generatedBy_iff.mpr ⟨α, vecMul_blockDiag_eq_sum us α⟩, hw⟩
  rw [codeWeightCount_def, weightCount_def, hset,
    ncard_biUnion_finset (Finset.Ico (k - 1 - l) k) hdisj (fun _ _ ↦ Set.toFinite _)]
  exact Finset.sum_congr rfl fun t _ ↦ (weightCount_def F _ nk).symm

/-- **`th:numberpointsweightcomplementary` (block-diagonal form, L920–931)**: exact count of
minimum-weight codewords of `(blockDiagMatrix us).generatedBy`. -/
theorem codeWeightCount_min_of_blockDiagMatrix [Finite E] {k : ℕ} (hk : 1 ≤ k)
    {ns : Fin k → ℕ} (hant : Antitone ns) (hge : ∀ i, 1 ≤ ns i)
    {us : ∀ i : Fin k, Fin (ns i) → E} (hus : ∀ i, rankWeight F (us i) = ns i) {l : ℕ}
    (hl : l < k) (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    codeWeightCount F (blockDiagMatrix us).generatedBy (ns ⟨k - 1, by omega⟩) =
      if l = 0 then Nat.card E - 1
      else (Nat.card E - 1) *
        ((∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
            ∏ h ∈ (Finset.Ioo i.1 k).attach,
              Nat.card F ^ (Module.finrank F E -
                Module.finrank F (subspaceMul
                  (traceDualOne F (span F (Set.range (us ⟨i.1,
                    by have := (Finset.mem_Ico.mp i.2).2; omega⟩))))
                  (span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) + 1) := by
  classical
  rw [codeWeightCount_min_eq_sum_shortened F hk hant hge hus hl hconst hprev]
  have hterm : ∀ (t : ℕ) (ht : t ∈ Finset.Ico (k - 1 - l) k),
      weightCount F
          ((shortenedBlockCode us t : Set (Fin (∑ i, ns i) → E)) \
            (shortenedBlockCode us (t + 1) : Set (Fin (∑ i, ns i) → E)))
          (ns ⟨k - 1, by omega⟩) =
        (Nat.card E - 1) * ∏ h ∈ (Finset.Ioo t k).attach,
          Nat.card F ^ (Module.finrank F E -
            Module.finrank F (subspaceMul
              (traceDualOne F (span F (Set.range (us ⟨t, (Finset.mem_Ico.mp ht).2⟩))))
              (span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩))))) := fun t ht ↦ by
    have htk : t < k := (Finset.mem_Ico.mp ht).2
    have hnst : ns ⟨t, htk⟩ = ns ⟨k - 1, by omega⟩ :=
      hconst ⟨t, htk⟩ (Finset.mem_Ico.mp ht).1
    simpa [hnst] using weightCount_shortened_sdiff F hge hus ⟨t, htk⟩
  have hprod1 : (∏ h ∈ (Finset.Ioo (k - 1) k).attach,
      Nat.card F ^ (Module.finrank F E -
        Module.finrank F (subspaceMul
          (traceDualOne F (span F (Set.range (us ⟨k - 1, by omega⟩))))
          (span F (Set.range (us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))))) = 1 :=
    Finset.prod_eq_one fun h _ ↦ by have := Finset.mem_Ioo.mp h.2; omega
  split_ifs with hl0
  · subst hl0; simp only [Nat.sub_zero]
    rw [show Finset.Ico (k - 1) k = {k - 1} by ext x; simp; omega, Finset.sum_singleton,
      hterm (k - 1) (by simp; omega), hprod1, mul_one]
  · rw [show Finset.Ico (k - 1 - l) k = insert (k - 1) (Finset.Ico (k - 1 - l) (k - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), hterm (k - 1) (by simp; omega), hprod1, mul_one, add_comm,
      ← Finset.sum_attach (Finset.Ico (k - 1 - l) (k - 1)),
      mul_add, Finset.mul_sum, mul_one]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hterm i.1 (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp i.2).1,
      by have := (Finset.mem_Ico.mp i.2).2; omega⟩)

/-- **`th:numberpointsweightcomplementary` (general form, L920–931)**: for any completely
decomposable code `C` of type `ns` (`k ≥ 1`), there exist subspaces `Us i` of dimension `ns i`
determining `A_{n_k}(C)` via the complementary-product formula. -/
theorem codeWeightCount_min_of_isCompletelyDecomposableType [Finite E] {n k : ℕ}
    (hk : 1 ≤ k) {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) {l : ℕ} (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    ∃ Us : Fin k → Submodule F E, (∀ i, Module.finrank F (Us i) = ns i) ∧
      codeWeightCount F C (ns ⟨k - 1, by omega⟩) =
        if l = 0 then Nat.card E - 1
        else (Nat.card E - 1) *
          ((∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
              ∏ h ∈ (Finset.Ioo i.1 k).attach,
                Nat.card F ^ (Module.finrank F E -
                  Module.finrank F (subspaceMul
                    (traceDualOne F (Us ⟨i.1,
                      by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
                    (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))) + 1) := by
  obtain ⟨hant, hge, _, hn, us, hus, heq⟩ := hC
  refine ⟨fun i ↦ span F (Set.range (us i)),
    fun i ↦ (rankWeight_def F (us i)).symm.trans (hus i), ?_⟩
  rw [← codeWeightCount_map_funCongrLeft F (finCongr hn).symm C,
    ← codeWeightCount_eq_of_areRankCodeEquiv F heq, ← generatedBy_blockDiagMatrix]
  exact codeWeightCount_min_of_blockDiagMatrix F hk hant hge hus hl hconst hprev

private lemma geom_sum_mul_sub_one (x n : ℕ) (hx : 1 ≤ x) :
    (x - 1) * ∑ r ∈ Finset.range n, x ^ r = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    have h2 : 1 ≤ x ^ (n + 1) := Nat.one_le_pow (n + 1) x hx
    zify [hx, h1, h2]
    rw [pow_succ']
    ring

/-- **`cor:boundminimumnonprime` (L979–986)**: for any completely decomposable `[n, k]` code `C`
with trailing block multiplicity `l + 1`,
`(q^m - 1)(l + 1) ≤ A_{n_k}(C) ≤ (q^m - 1) (q^{(l+1)(m - n_k)} - 1) / (q^{m - n_k} - 1)`. -/
theorem codeWeightCount_min_bounds [Finite F] [Finite E] {n k : ℕ} (hk : 1 ≤ k)
    {C : TauCeti.LinearCode E (Fin n)} {ns : Fin k → ℕ}
    (hC : IsCompletelyDecomposableType F C ns) {l : ℕ} (hl : l < k)
    (hconst : ∀ i : Fin k, k - 1 - l ≤ i.1 → ns i = ns ⟨k - 1, by omega⟩)
    (hprev : ∀ i : Fin k, i.1 < k - 1 - l → ns ⟨k - 1, by omega⟩ < ns i) :
    let q := Nat.card F
    let m := Module.finrank F E
    let nk := ns ⟨k - 1, by omega⟩
    (q ^ m - 1) * (l + 1) ≤ codeWeightCount F C nk ∧
      codeWeightCount F C nk ≤ (q ^ m - 1) * ((q ^ ((l + 1) * (m - nk)) - 1) / (q ^ (m - nk) - 1)) ∧
      (q ^ (m - nk) - 1) ∣ (q ^ ((l + 1) * (m - nk)) - 1) := by
  dsimp only
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let q := Nat.card F; let m := Module.finrank F E; let nk := ns ⟨k - 1, by omega⟩
  have hq : 2 ≤ q := Finite.one_lt_card
  have hnk_lt : nk < m := hC.2.2.1 ⟨k - 1, by omega⟩
  have hqpow : 2 ≤ q ^ (m - nk) := hq.trans (Nat.le_self_pow (by omega) q)
  have hdiv : (q ^ (m - nk) - 1) ∣ (q ^ ((l + 1) * (m - nk)) - 1) := by
    refine ⟨∑ r ∈ Finset.range (l + 1), (q ^ (m - nk)) ^ r, ?_⟩
    rw [geom_sum_mul_sub_one (q ^ (m - nk)) (l + 1) (by omega), ← pow_mul, mul_comm (m - nk)]
  have hgeom : (q ^ ((l + 1) * (m - nk)) - 1) / (q ^ (m - nk) - 1) =
      ∑ r ∈ Finset.range (l + 1), (q ^ (m - nk)) ^ r := by
    rw [mul_comm (l + 1), pow_mul, ← geom_sum_mul_sub_one (q ^ (m - nk)) (l + 1) (by omega),
      Nat.mul_div_cancel_left _ (by omega)]
  have hE : Nat.card E = q ^ m := Module.natCard_eq_pow_finrank (K := F) (V := E)
  obtain ⟨Us, hUs, hcount⟩ :=
    codeWeightCount_min_of_isCompletelyDecomposableType F hk hC hl hconst hprev
  rw [hcount, hE, hgeom]
  refine ⟨?_, ?_, hdiv⟩
  · split_ifs with hl0
    · subst hl0; dsimp only [q, m]; simp only [Nat.zero_add, mul_one]; exact le_rfl
    · refine Nat.mul_le_mul_left _ ?_
      have hge1 : ∀ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
          1 ≤ ∏ h ∈ (Finset.Ioo i.1 k).attach, q ^ (m - Module.finrank F (subspaceMul
            (traceDualOne F (Us ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
            (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩))) :=
        fun _ _ ↦ Finset.one_le_prod fun _ _ ↦ Nat.one_le_pow _ q (by omega)
      calc l + 1 = (Finset.Ico (k - 1 - l) (k - 1)).attach.card + 1 := by
            rw [Finset.card_attach, Nat.card_Ico]; omega
        _ = ∑ _ ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach, 1 + 1 := by simp
        _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum hge1) 1
  · split_ifs with hl0
    · subst hl0; dsimp only [q, m]
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one]
      exact le_rfl
    · refine Nat.mul_le_mul_left _ ?_
      have hhtr := trace_ne_zero_of_finite (F := F) (E := E)
      have hj_le : ∀ (i h : Fin k), k - 1 - l ≤ i.1 → k - 1 - l ≤ h.1 →
          m - Module.finrank F (subspaceMul (traceDualOne F (Us i)) (Us h)) ≤ m - nk := by
        intro i h hi hh
        have hdual_pos : 1 ≤ Module.finrank F (traceDualOne F (Us i)) := by
          have := finrank_traceDualOne_add_finrank hhtr (Us i)
          have := hUs i; have := hconst i hi; omega
        obtain ⟨a, _, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := traceDualOne F (Us i))
          (fun h0 ↦ by rw [h0, finrank_bot] at hdual_pos; omega)
        have hle_mul : leftMulSubspace a (Us h) ≤ subspaceMul (traceDualOne F (Us i)) (Us h) := by
          intro _ hx; rcases mem_leftMulSubspace_iff.mp hx with ⟨b, hb, rfl⟩
          exact mul_mem_subspaceMul (by assumption) hb
        have hmono := Submodule.finrank_mono hle_mul
        rw [finrank_leftMulSubspace ha0, hUs h, hconst h hh] at hmono
        omega
      have hterm_le : ∀ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
          (∏ h ∈ (Finset.Ioo i.1 k).attach, q ^ (m - Module.finrank F (subspaceMul
            (traceDualOne F (Us ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
            (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))) ≤ (q ^ (m - nk)) ^ (k - 1 - i.1) := by
        intro i _
        have hi_ico := Finset.mem_Ico.mp i.2
        calc _ ≤ ∏ _ ∈ (Finset.Ioo i.1 k).attach, q ^ (m - nk) := Finset.prod_le_prod fun h _ ↦
              Nat.pow_le_pow_right (by omega) (hj_le _ _ (by dsimp only; omega) (by
                have := (Finset.mem_Ioo.mp h.2).1; dsimp only; omega))
          _ = (q ^ (m - nk)) ^ (k - 1 - i.1) := by
              rw [Finset.prod_const, Finset.card_attach, Nat.card_Ioo, Nat.sub_right_comm]
      have hsum_le : (∑ i ∈ (Finset.Ico (k - 1 - l) (k - 1)).attach,
            ∏ h ∈ (Finset.Ioo i.1 k).attach, q ^ (m - Module.finrank F (subspaceMul
              (traceDualOne F (Us ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩))
              (Us ⟨h.1, (Finset.mem_Ioo.mp h.2).2⟩)))) + 1 ≤
          (∑ r ∈ Finset.Ico 1 (l + 1), (q ^ (m - nk)) ^ r) + (q ^ (m - nk)) ^ 0 := by
        refine Nat.add_le_add ((Finset.sum_le_sum hterm_le).trans_eq ?_) (by simp)
        refine Finset.sum_bij (fun i _ ↦ k - 1 - i.1)
          (fun i _ ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp i.2).2; omega,
            by have := (Finset.mem_Ico.mp i.2).1; omega⟩)
          (fun i₁ _ i₂ _ h ↦ Subtype.ext (by
            have h1 := (Finset.mem_Ico.mp i₁.2).2; have h2 := (Finset.mem_Ico.mp i₂.2).2; omega))
          (fun r hr ↦ ⟨⟨k - 1 - r, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hr).2; omega,
              by have := (Finset.mem_Ico.mp hr).1; omega⟩⟩, Finset.mem_univ _, by
            have := (Finset.mem_Ico.mp hr).2; dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      refine hsum_le.trans_eq ?_
      rw [show Finset.range (l + 1) = insert 0 (Finset.Ico 1 (l + 1)) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), add_comm]

end MinWeightCount

end Papers.arxiv_2406_19026
