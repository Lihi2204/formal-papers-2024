/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.MainConstruction

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Properties of the Main Functional Hungarian Construction

Probabilistic and algebraic properties of Section 5.2.3 (lines 1221–1296 of
`main.tex`): `lemma_CNSTR`, nondegeneracy
and dyadic block bridges, `prop_P_Q3`, `mainConstructed` (`\eqref{BC.d1}`),
`prop_P_BC1`, and `prop_P_R1`.
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Private Independence and Product-Measure Helpers -/

section Helpers

private lemma indepFun_of_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν] {X : Ω → α} {Y : Ω → β}
    (h : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) : IndepFun X Y P :=
  (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.hasLaw.comp h)
    (measurePreserving_snd.hasLaw.comp h)).mpr h

private lemma iIndepFun_of_all_eq {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (hsub : ∀ a b : ι, a = b) (f : ∀ i, Ω₀ → β i) : iIndepFun f μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
  · simp
  · have hS : S = {i₀} := by ext j; simp [hsub j i₀, hi₀]
    subst hS; simp

private lemma iIndepFun_uncurry_dep {Ω₀ α : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] [Finite α] {κ : α → Type*} [∀ a, Finite (κ a)]
    {𝓧 : (a : α) → κ a → Type*} [∀ a j, MeasurableSpace (𝓧 a j)]
    {X : (a : α) → (j : κ a) → Ω₀ → 𝓧 a j} (mX : ∀ a j, Measurable (X a j))
    (h1 : iIndepFun (fun a ω j ↦ X a j ω) μ) (h2 : ∀ a, iIndepFun (X a) μ) :
    iIndepFun (fun (p : (a : α) × κ a) ω ↦ X p.1 p.2 ω) μ := by
  let _ := Fintype.ofFinite α; let _ a := Fintype.ofFinite (κ a)
  let ν a j := μ.map (X a j)
  have _ a j : IsProbabilityMeasure (ν a j) :=
    (Measure.isProbabilityMeasure_map_iff (mX a j).aemeasurable).mpr inferInstance
  have hflat : HasLaw (fun ω (p : (a : α) × κ a) ↦ X p.1 p.2 ω)
      (Measure.pi fun p : (a : α) × κ a ↦ ν p.1 p.2) μ := by
    have hcomp := (TauCeti.measurePreserving_piCurry ν).symm.hasLaw.comp
      (h1.hasLaw_pi fun a ↦ (h2 a).hasLaw_pi fun j ↦ ⟨(mX a j).aemeasurable, rfl⟩)
    rwa [show (MeasurableEquiv.piCurry 𝓧).symm ∘ (fun ω a j ↦ X a j ω) =
      fun ω (p : (a : α) × κ a) ↦ X p.1 p.2 ω from by ext ω ⟨a, j⟩; rfl] at hcomp
  exact (iIndepFun_iff_hasLaw_pi_pi fun p ↦ (measurePreserving_eval _ p).hasLaw.comp hflat).mpr
    hflat

private def piLastEquiv {k : ℕ} (β : Fin (k + 2) → Type*) [∀ m, MeasurableSpace (β m)] :
    (∀ m : Fin (k + 2), β m) ≃ᵐ β (Fin.last (k + 1)) × (∀ j : Fin (k + 1), β j.castSucc) :=
  let e : (∀ m : Fin (k + 2), β m) ≃
      β (Fin.last (k + 1)) × (∀ j : Fin (k + 1), β j.castSucc) :=
    { toFun := fun f ↦ (f (Fin.last (k + 1)), fun j ↦ f j.castSucc)
      invFun := fun p ↦ Fin.lastCases p.1 p.2
      left_inv := fun _ ↦ funext <| Fin.lastCases (by simp) (fun _ ↦ by simp)
      right_inv := fun _ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp) }
  ⟨e, (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _),
    measurable_pi_iff.mpr <| Fin.lastCases (by simpa [e] using measurable_fst) fun j ↦ by
      have h2 : Measurable (fun p :
          β (Fin.last (k + 1)) × (∀ i : Fin (k + 1), β i.castSucc) ↦ p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      simpa only [e, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc] using h2⟩

private lemma measurePreserving_piLastEquiv {k : ℕ} (β : Fin (k + 2) → Type*)
    [∀ m, MeasurableSpace (β m)] (μ : ∀ m, Measure (β m)) [∀ m, IsProbabilityMeasure (μ m)] :
    MeasurePreserving (piLastEquiv β) (Measure.pi μ)
      ((μ (Fin.last (k + 1))).prod (Measure.pi fun j ↦ μ j.castSucc)) := by
  refine MeasurePreserving.symm _
    ⟨(piLastEquiv β).symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : (piLastEquiv β).symm ⁻¹' Set.univ.pi s =
      s (Fin.last (k + 1)) ×ˢ Set.univ.pi fun j : Fin (k + 1) ↦ s j.castSucc := by
    ext ⟨a, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    change (∀ m, Fin.lastCases a g m ∈ s m) ↔
      a ∈ s (Fin.last (k + 1)) ∧ ∀ j : Fin (k + 1), g j ∈ s j.castSucc
    exact ⟨fun h ↦ ⟨by simpa using h (Fin.last (k + 1)), fun j ↦ by simpa using h j.castSucc⟩,
      fun ⟨ha, hg⟩ ↦ Fin.lastCases (by simpa only [Fin.lastCases_last] using ha)
        fun j ↦ by simpa only [Fin.lastCases_castSucc] using hg j⟩
  rw [MeasurableEquiv.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, mul_comm,
    ← Fin.prod_univ_castSucc (fun i ↦ μ i (s i))]

end Helpers

/-! ### Lemma CNSTR -/

section LemmaCNSTR

private lemma two_mul_pow_sub_succ {M m i : ℕ} (hm : m < M) :
    2 * i * 2 ^ (M - (m + 1)) = i * 2 ^ (M - m) := by
  rw [show 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) by
    rw [← pow_succ', show M - (m + 1) + 1 = M - m by omega]]; ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
  {n nMin M : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
include hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law

/-- **Lemma CNSTR**: for every resolution level `m ≤ M`,
(a) `W_i^m` (`mainGaussElem`) are measurable, mutually independent on `J_m`, and Gaussian with
variance `v (i * 2 ^ (M - m))`; and
(b) `Ỹ_i^m` (`mainCoupledElem`) are measurable, mutually independent on `J_m`, match `Y_i^m`
(`X_{i * 2 ^ (M - m)}` on `J_m^1`, Gaussian on `J_m^2`), and depend Borel-measurably on
`(W_j^m)_{j ∈ J_m}`. -/
theorem lemma_CNSTR {m : ℕ} (hm : m ≤ M) :
    ((∀ i ∈ blockIndices n M m, Measurable (mainGaussElem P' P n M v X N m i)) ∧
      iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainGaussElem P' P n M v X N m i.1) P ∧
      ∀ i ∈ blockIndices n M m, HasLaw (mainGaussElem P' P n M v X N m i)
        (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) ∧
    ((∀ i ∈ blockIndices n M m, Measurable (mainCoupledElem P' P n M v X N m i)) ∧
      iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainCoupledElem P' P n M v X N m i.1) P ∧
      (∀ i ∈ blockIndices n M m,
        HasLaw (mainCoupledElem P' P n M v X N m i)
          ((P'.prod P).map (mainSmoothedElem P' P n M v X N m i)) P ∧
        HasLaw (mainCoupledElem P' P n M v X N m i) (if i ∈ blockOddIndices n M m then
          P'.map (X (i * 2 ^ (M - m))) else gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) ∧
      ∃ Φ : (↥(blockIndices n M m) → ℝ) → (↥(blockIndices n M m) → ℝ), Measurable Φ ∧
        ∀ (ω : Ω) (i : ↥(blockIndices n M m)), mainCoupledElem P' P n M v X N m i.1 ω =
          Φ (fun j ↦ mainGaussElem P' P n M v X N m j.1 ω) i) := by
  let Q (m : ℕ) : Prop :=
    ((∀ i ∈ blockIndices n M m, Measurable (mainGaussElem P' P n M v X N m i)) ∧
      iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainGaussElem P' P n M v X N m i.1) P ∧
      ∀ i ∈ blockIndices n M m, HasLaw (mainGaussElem P' P n M v X N m i)
        (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) ∧
    ((∀ i ∈ blockIndices n M m, Measurable (mainCoupledElem P' P n M v X N m i)) ∧
      iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainCoupledElem P' P n M v X N m i.1) P ∧
      (∀ i ∈ blockIndices n M m, HasLaw (mainCoupledElem P' P n M v X N m i)
          ((P'.prod P).map (mainSmoothedElem P' P n M v X N m i)) P ∧
        HasLaw (mainCoupledElem P' P n M v X N m i) (if i ∈ blockOddIndices n M m then
          P'.map (X (i * 2 ^ (M - m))) else gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) ∧
      ∃ Φ : (↥(blockIndices n M m) → ℝ) → (↥(blockIndices n M m) → ℝ), Measurable Φ ∧
        ∀ (ω : Ω) (i : ↥(blockIndices n M m)), mainCoupledElem P' P n M v X N m i.1 ω =
          Φ (fun j ↦ mainGaussElem P' P n M v X N m j.1 ω) i)
  have hwrap {m : ℕ} (hm : m ≤ M)
      (hW_m : ∀ i ∈ blockIndices n M m, Measurable (mainGaussElem P' P n M v X N m i))
      (hW_i : iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainGaussElem P' P n M v X N m i.1) P)
      (hW_l : ∀ i ∈ blockIndices n M m, HasLaw (mainGaussElem P' P n M v X N m i)
        (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) := by
    have hstep := mainStep_cnstr hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas hW_m hW_i
      hW_l
    rwa [show mainStepElem P' P n M m v X (mainGaussElem P' P n M v X N m) =
        mainCoupledElem P' P n M v X N m from
        funext₂ fun i ω ↦ (mainCoupledElem_def P' P n M v X N m i ω).symm,
      show mainSourceElem n M m X (mainGaussElem P' P n M v X N m) =
        mainSmoothedElem P' P n M v X N m from
        funext₂ fun i ω'' ↦ (mainSmoothedElem_def P' P n M v X N m i ω'').symm] at hstep
  suffices h : ∀ (d m : ℕ), m ≤ M → M - m = d → Q m from h (M - m) m hm rfl
  intro d; induction d with
  | zero =>
    intro m hm hd; have hmeq : m = M := (by omega); subst m
    have hW_m i (hi : i ∈ blockIndices n M M) : Measurable (mainGaussElem P' P n M v X N M i) :=
      (funext (mainGaussElem_max P' P n M v X N i)).symm ▸ hN_meas i (blockIndices_max n M ▸ hi)
    have hW_i : iIndepFun (fun i : ↥(blockIndices n M M) ↦
        mainGaussElem P' P n M v X N M i.1) P := by
      have hpre := hN_indep.precomp (g := fun i : ↥(blockIndices n M M) ↦
        (⟨i.1, blockIndices_max n M ▸ i.2⟩ : ↥(Finset.Icc 1 n)))
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(Finset.Icc 1 n) → ℕ) h)
      simpa only [Function.comp_def, show (fun i : ↥(blockIndices n M M) ↦ N i.1) =
        fun i ↦ mainGaussElem P' P n M v X N M i.1 from
        funext₂ fun i ω ↦ (mainGaussElem_max P' P n M v X N i.1 ω).symm] using hpre
    have hW_l i (hi : i ∈ blockIndices n M M) : HasLaw (mainGaussElem P' P n M v X N M i)
        (gaussianReal 0 (v (i * 2 ^ (M - M))).toNNReal) P := by
      rw [Nat.sub_self, pow_zero, mul_one]
      exact (funext (mainGaussElem_max P' P n M v X N i)).symm ▸
        hN_law i (blockIndices_max n M ▸ hi)
    exact ⟨⟨hW_m, hW_i, hW_l⟩, hwrap hm hW_m hW_i hW_l⟩
  | succ d ih =>
    intro m hm hd; have hm_lt : m < M := by omega
    have ih' := ih (m + 1) (Nat.succ_le_of_lt hm_lt) (by omega)
    have hW_eq (i : ℕ) : mainGaussElem P' P n M v X N m i =
        mainCoupledElem P' P n M v X N (m + 1) (2 * i) :=
      funext fun ω ↦ mainGaussElem_of_lt P' P hm_lt v X N i ω
    have h2mem {i : ℕ} (hi : i ∈ blockIndices n M m) : 2 * i ∈ blockIndices n M (m + 1) :=
      (mem_blockIndices_succ_iff hm_lt).mp hi
    have hW_m i (hi : i ∈ blockIndices n M m) : Measurable (mainGaussElem P' P n M v X N m i) :=
      (hW_eq i).symm ▸ ih'.2.1 (2 * i) (h2mem hi)
    have hW_i : iIndepFun (fun i : ↥(blockIndices n M m) ↦
        mainGaussElem P' P n M v X N m i.1) P := by
      have hinj : Function.Injective (fun i : ↥(blockIndices n M m) ↦
          (⟨2 * i.1, h2mem i.2⟩ : ↥(blockIndices n M (m + 1)))) := fun _ _ h ↦
        Subtype.ext (Nat.mul_left_cancel two_pos
          (congrArg (Subtype.val : ↥(blockIndices n M (m + 1)) → ℕ) h))
      simpa only [Function.comp_def, ← hW_eq] using ih'.2.2.1.precomp hinj
    have hW_l i (hi : i ∈ blockIndices n M m) : HasLaw (mainGaussElem P' P n M v X N m i)
        (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P := by
      have hl := (ih'.2.2.2.1 (2 * i) (h2mem hi)).2
      have hnot : 2 * i ∉ blockOddIndices n M (m + 1) := Finset.disjoint_right.mp
        (disjoint_blockOddIndices_blockEvenIndices n M (m + 1))
        ((mem_blockIndices_iff_two_mul_mem_even hm_lt).mp hi)
      simp only [hnot, ↓reduceIte, two_mul_pow_sub_succ hm_lt, ← hW_eq] at hl; exact hl
    exact ⟨⟨hW_m, hW_i, hW_l⟩, hwrap hm hW_m hW_i hW_l⟩

lemma hasLaw_mainGaussElem_eq_map_N {m : ℕ} (hm : m ≤ M) {i : ℕ} (hi : i ∈ blockIndices n M m) :
    HasLaw (mainGaussElem P' P n M v X N m i) (P.map (N (i * 2 ^ (M - m)))) P := by
  have hL := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
    hm).1.2.2 i hi
  rwa [← (hN_law _ (mem_Icc_of_mem_blockIndices hi)).map_eq] at hL

lemma hasLaw_mainCoupledElem_split_N {m : ℕ} (hm : m ≤ M) {i : ℕ} (hi : i ∈ blockIndices n M m) :
    HasLaw (mainCoupledElem P' P n M v X N m i) (if i ∈ blockOddIndices n M m then
      P'.map (X (i * 2 ^ (M - m))) else P.map (N (i * 2 ^ (M - m)))) P := by
  have h2 := ((lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
    hm).2.2.2.1 i hi).2
  rwa [← (hN_law _ (mem_Icc_of_mem_blockIndices hi)).map_eq] at h2

lemma map_mainSmoothedElem_eq {m : ℕ} (hm : m ≤ M) {i : ℕ} (hi : i ∈ blockIndices n M m) :
    (P'.prod P).map (mainSmoothedElem P' P n M v X N m i) = if i ∈ blockOddIndices n M m then
      P'.map (X (i * 2 ^ (M - m))) else gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal := by
  have hW := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law hm
  have hl := (hasLaw_mainSourceElem (P' := P') (P := P) (n := n) (M := M) (m := m) (i := i)
    (X := X) (W := mainGaussElem P' P n M v X N m)
    (fun _ ↦ hX_meas _ (mem_Icc_of_mem_blockIndices hi)) fun _ ↦ hW.1.1 i hi).map_eq
  rw [show mainSmoothedElem P' P n M v X N m i = mainSourceElem n M m X
    (mainGaussElem P' P n M v X N m) i from funext (mainSmoothedElem_def P' P n M v X N m i)]
  by_cases hodd : i ∈ blockOddIndices n M m <;>
    [simpa [hodd] using hl; simpa [hodd, (hW.1.2.2 i hi).map_eq] using hl]

end LemmaCNSTR

/-! ### Nondegeneracy and Dyadic Block-Level Bridges -/

section BlockBridges

section Nondegeneracy
variable {n nMin M m : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin) (hm : m ≤ M)
  (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
include hCmin hC hr hnMin hn hM hm hvl hvu

lemma mainLeafVar_pos (q : Fin (2 ^ m)) : 0 < mainLeafVar n M m v q :=
  mainLeafVar_def n M m v q ▸ blockVarSum_pos hCmin hC hr hnMin hn hM hm le_rfl q.2
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)

lemma mainLeafCard_ge_two (q : Fin (2 ^ m)) : 2 ≤ mainLeafCard n M m v q :=
  mainLeafCard_def n M m v q ▸ prop_IMKJ hCmin hC hr hnMin hn hM hm le_rfl q.2
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)

lemma mainLeafCard_pos (q : Fin (2 ^ m)) : 0 < mainLeafCard n M m v q :=
  lt_of_lt_of_le (by norm_num) (mainLeafCard_ge_two hCmin hC hr hnMin hn hM hm hvl hvu q)

end Nondegeneracy

section DyadicBridges
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
  {n nMin M m : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}

private lemma mainSourceBlock_eq_dyadic {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    mainSourceBlock P' P n M v X N m k j = dyadicSourceSum m
      (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by
    rw [mainSourceBlock_def, mainSourceBlockSum_def,
      sum_dyadicBlockIdx_eq_dyadicSourceSum v _ hk hj]; simp_rw [← mainLeafSource_def]

private lemma mainGaussBlock_eq_dyadic {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    mainGaussBlock P' P n M v X N m k j = dyadicGaussSum m
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by
    rw [mainGaussBlock_def, mainGaussBlockSum_def,
      sum_dyadicBlockIdx_eq_dyadicSourceSum v _ hk hj]; simp_rw [← mainLeafGauss_def]; rfl

private lemma mainCoupledBlock_eq_dyadic {k j : ℕ} :
    mainCoupledBlock P' P n M v X N m k j = dyadicCoupledSum (P'.prod P) m (mainLeafVar n M m v)
      (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v)
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by rw [mainCoupledBlock_def, mainStepBlock_def]

private lemma mainCoupledDiff_eq_dyadic {k j : ℕ} :
    mainCoupledDiff P' P n M v X N m k j = dyadicCoupledDiff (P'.prod P) m (mainLeafVar n M m v)
      (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v)
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by rw [mainCoupledDiff_def, mainStepDiff_def]

private lemma mainGaussDiff_eq_dyadic {k j : ℕ} :
    mainGaussDiff P' P n M v X N m k j = dyadicGaussDiff m (mainLeafVar n M m v)
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by rw [mainGaussDiff_def, mainStepGaussDiff_def]

private lemma blockVarSum_eq_dyadicBlockVar_leaf {n M m k j : ℕ} (v : ℕ → ℝ) (hk : k ≤ m)
    (hj : j < 2 ^ k) : blockVarSum n M m k j v = dyadicBlockVar m (mainLeafVar n M m v) k j :=
  (blockVarSum_eq_dyadicBlockVar v hk hj).trans
    (congrArg (dyadicBlockVar m · k j) (funext fun q ↦ (mainLeafVar_def n M m v q).symm))

section WithStanding
variable (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r)
  (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hm : m ≤ M) (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
include hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law

private lemma mainDyadicHyps :
    let W := mainGaussElem P' P n M v X N m
    iIndepFun (mainLeafSource n M m X W v) (P'.prod P) ∧
      (∀ q, Measurable (mainLeafSource n M m X W v q)) ∧
      iIndepFun (mainLeafGauss n M m W v) P ∧ (∀ q, Measurable (mainLeafGauss n M m W v q)) ∧
      (∀ q, 0 < mainLeafVar n M m v q) ∧
      ∀ q, HasLaw (mainLeafGauss n M m W v q)
        (gaussianReal 0 (mainLeafVar n M m v q).toNNReal) P := by
  have hW := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
    hm
  exact ⟨mainLeafSource_iIndepFun v hX_indep hX_meas hW.1.2.1 hW.1.1,
    measurable_mainLeafSource v hX_meas hW.1.1, mainLeafGauss_iIndepFun v hW.1.2.1 hW.1.1,
    measurable_mainLeafGauss v hW.1.1, mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu,
    fun q ↦ hasLaw_mainLeafGauss (mainLeafCard_pos hCmin hC hr hnMin hn hM hm hvl hvu q)
      (fun _ hi ↦ (by positivity : 0 < r ^ 2 * Cmin).trans_le
        (hvl _ (mem_Icc_of_mem_blockIndices hi))) hW.1.2.1 hW.1.1 hW.1.2.2⟩

/-- Nondegenerate Gaussian law `gaussianReal 0 (blockVarSum n M m k j v).toNNReal` of
`mainGaussBlock P' P n M v X N m k j` for `k ≤ m ≤ M`, `j < 2 ^ k` (`Remark`). -/
theorem mainGaussBlock_hasLaw {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    HasLaw (mainGaussBlock P' P n M v X N m k j)
      (gaussianReal 0 (blockVarSum n M m k j v).toNNReal) P := by
  obtain ⟨_, _, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  rw [mainGaussBlock_eq_dyadic hk hj, blockVarSum_eq_dyadicBlockVar_leaf v hk hj]
  exact hasLaw_dyadicGaussSum hGi hGm (fun q ↦ (hv_l q).le) hGl k j

/-- Nondegenerate Gaussian law `gaussianReal 0 (blockVarSum n M m k j v).toNNReal` of
`mainGaussDiff P' P n M v X N m k j` for `k < m ≤ M`, `j < 2 ^ k` (`Remark`). -/
theorem mainGaussDiff_hasLaw {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k) :
    HasLaw (mainGaussDiff P' P n M v X N m k j)
      (gaussianReal 0 (blockVarSum n M m k j v).toNNReal) P := by
  obtain ⟨_, _, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  rw [mainGaussDiff_eq_dyadic, blockVarSum_eq_dyadicBlockVar_leaf v hk.le hj]
  exact hasLaw_dyadicGaussDiff hGi hGm hv_l hGl hk hj

theorem mainCoupledBlock_iIndepFun {k : ℕ} (hk : k ≤ m) :
    iIndepFun (fun j : Fin (2 ^ k) ↦ mainCoupledBlock P' P n M v X N m k j.1) P := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  simp_rw [mainCoupledBlock_eq_dyadic]; exact dyadicCoupledSum_iIndepFun hSi hSm hGi hGm hv_l hGl hk

theorem mainCoupledBlock_hasLaw {k j : ℕ} (hk : k ≤ m) (hj : j < 2 ^ k) :
    HasLaw (mainCoupledBlock P' P n M v X N m k j)
      ((P'.prod P).map (mainSourceBlock P' P n M v X N m k j)) P := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  have hl := hasLaw_dyadicCoupledSum hSi hSm hGi hGm hv_l hGl hk hj
  rwa [← mainCoupledBlock_eq_dyadic, ← mainSourceBlock_eq_dyadic hk hj] at hl

theorem mainCoupledDiff_sub_gaussDiff_iIndepFun {k : ℕ} (hk : k < m) :
    iIndepFun (fun (j : Fin (2 ^ k)) (ω : Ω) ↦
      mainCoupledDiff P' P n M v X N m k j.1 ω - mainGaussDiff P' P n M v X N m k j.1 ω) P := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  simp_rw [mainCoupledDiff_eq_dyadic, mainGaussDiff_eq_dyadic]
  exact lemma_L_B2 hSi hSm hGi hGm hv_l hGl hk

theorem hasLaw_pair_mainCoupledBlock_diff {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k) :
    HasLaw (fun ω ↦ (mainCoupledBlock P' P n M v X N m k j ω,
        mainCoupledDiff P' P n M v X N m k j ω))
      ((P'.prod P).map (fun ω'' ↦ (mainSourceBlock P' P n M v X N m k j ω'',
        dyadicSourceDiff m (mainLeafVar n M m v)
          (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v) k j ω''))) P := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  simpa only [← mainCoupledBlock_eq_dyadic, ← mainCoupledDiff_eq_dyadic,
    ← mainSourceBlock_eq_dyadic hk.le hj] using
    hasLaw_pair_dyadicCoupledSum_dyadicCoupledDiff hSi hSm hGi hGm hv_l hGl hk hj

theorem mainCoupledBlock_and_gaussDiff_joint_iIndepFun {k : ℕ} (hk : k < m) :
    iIndepFun (fun (p : Fin (2 ^ k) × Bool) ω ↦ if p.2 then mainGaussDiff P' P n M v X N m k p.1.1 ω
      else mainCoupledBlock P' P n M v X N m k p.1.1 ω) P := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  simp_rw [mainCoupledBlock_eq_dyadic, mainGaussDiff_eq_dyadic]
  exact dyadicCoupledSum_and_gaussDiff_joint_iIndepFun hSi hSm hGi hGm hv_l hGl hk

theorem mainCoupledDiff_ae_eq_smoothCondKernel_map {k j : ℕ} (hk : k < m) (hj : j < 2 ^ k)
    (hcf₁ : Integrable (charFun ((P'.prod P).map (mainSourceBlock P' P n M v X N m (k + 1)
      (2 * j)))) volume)
    (hcf₂ : Integrable (charFun ((P'.prod P).map (mainSourceBlock P' P n M v X N m (k + 1)
      (2 * j + 1)))) volume) :
    mainCoupledDiff P' P n M v X N m k j =ᵐ[P] fun ω ↦ condQuantileMap (smoothCondKernel
      ((P'.prod P).map (mainSourceBlock P' P n M v X N m (k + 1) (2 * j)))
      ((P'.prod P).map (mainSourceBlock P' P n M v X N m (k + 1) (2 * j + 1)))
      (dyadicAlphaLeft m (mainLeafVar n M m v) k j)
      (dyadicAlphaRight m (mainLeafVar n M m v) k j)) (blockVarSum n M m k j v).toNNReal
      (mainCoupledBlock P' P n M v X N m k j ω) (mainGaussDiff P' P n M v X N m k j ω) := by
  obtain ⟨hSi, hSm, hGi, hGm, hv_l, hGl⟩ := mainDyadicHyps hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law
  have hjL : 2 * j < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hjR : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [mainSourceBlock_eq_dyadic hk hjL] at hcf₁; rw [mainSourceBlock_eq_dyadic hk hjR] at hcf₂
  have hae := dyadicCoupledDiff_ae_eq_smoothCondKernel_map hSi hSm hGi hGm hv_l hGl hk hj hcf₁ hcf₂
  rwa [← mainSourceBlock_eq_dyadic hk hjL, ← mainSourceBlock_eq_dyadic hk hjR,
    ← blockVarSum_eq_dyadicBlockVar_leaf v hk.le hj, ← mainCoupledDiff_eq_dyadic,
    ← mainCoupledBlock_eq_dyadic, ← mainGaussDiff_eq_dyadic] at hae

/-- `finsetSumLaw` representation of `mainSourceBlock P' P n M v X N m k j` under `P'.prod P`. -/
theorem mainSourceBlock_hasLaw_finsetSumLaw (k j : ℕ) :
    HasLaw (mainSourceBlock P' P n M v X N m k j) (finsetSumLaw
      (fun s : Fin (dyadicBlockIdx n M m k j v).card ↦ (P'.prod P).map (mainSmoothedElem P' P n
        M v X N m ((dyadicBlockIdx n M m k j v).orderIsoOfFin rfl s).1))) (P'.prod P) := by
  have hW := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
    hm
  let S := dyadicBlockIdx n M m k j v; let e := S.orderIsoOfFin rfl
  let g (s : Fin S.card) : ↥(blockIndices n M m) :=
    ⟨(e s).1, dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ (e s).2⟩
  have hginj : Function.Injective g := fun _ _ h ↦
    e.injective (Subtype.ext (congrArg (Subtype.val : ↥(blockIndices n M m) → ℕ) h))
  have hsm : mainSmoothedElem P' P n M v X N m =
      mainSourceElem n M m X (mainGaussElem P' P n M v X N m) :=
    funext₂ fun i ω'' ↦ mainSmoothedElem_def P' P n M v X N m i ω''
  have hmeas : ∀ s : Fin S.card, Measurable (mainSmoothedElem P' P n M v X N m (e s).1) :=
    hsm ▸ fun s ↦ measurable_mainSourceElem
      (fun _ ↦ hX_meas _ (mem_Icc_of_mem_blockIndices (g s).2)) fun _ ↦ hW.1.1 _ (g s).2
  have hind : iIndepFun (fun s : Fin S.card ↦ mainSmoothedElem P' P n M v X N m (e s).1)
      (P'.prod P) :=
    hsm ▸ (mainSourceElem_iIndepFun hX_indep hX_meas hW.1.2.1 hW.1.1).precomp hginj
  rw [show mainSourceBlock P' P n M v X N m k j = fun ω'' ↦ ∑ s : Fin S.card,
      mainSmoothedElem P' P n M v X N m (e s).1 ω'' from funext fun ω'' ↦ by
    rw [mainSourceBlock_def, mainSourceBlockSum_def, hsm]
    exact ((Finset.sum_coe_sort S _).symm).trans (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm]
  exact hasLaw_sum_of_iIndepFun hmeas hind

theorem mainLeafSource_hasLaw_finsetSumLaw (q : Fin (2 ^ m)) :
    HasLaw (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v q) (finsetSumLaw
      (fun s : Fin (dyadicBlockIdx n M m m q.1 v).card ↦ (P'.prod P).map (mainSmoothedElem P' P n
        M v X N m ((dyadicBlockIdx n M m m q.1 v).orderIsoOfFin rfl s).1))) (P'.prod P) := by
  rw [show mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v q =
      mainSourceBlock P' P n M v X N m m q.1 from
    funext fun _ ↦ by rw [mainLeafSource_def, mainSourceBlock_def, mainSourceBlockSum_def]]
  exact mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law m q.1

end WithStanding

end DyadicBridges

end BlockBridges

/-! ### Output Sequence (`\eqref{BC.d1}`), `prop_P_Q3`, `prop_P_BC1`, and `prop_P_R1` -/

section MainConstructedAndProps

section MainConstructedDefs

/-- Constructed coupled output sequence `X̃_k` (`\eqref{BC.d1}`) for `k ∈ 1..n`. -/
noncomputable def mainConstructed {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if hk : k ∈ Finset.Icc 1 n then
    let p := Classical.choose (existsUnique_blockOddIndices_of_mem_Icc (M := M) hk).exists
    mainCoupledElem P' P n M v X N p.1 p.2 ω
  else 0

lemma mainConstructed_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    mainConstructed P' P n M v X N k ω = if hk : k ∈ Finset.Icc 1 n then
      let p := Classical.choose (existsUnique_blockOddIndices_of_mem_Icc (M := M) hk).exists
      mainCoupledElem P' P n M v X N p.1 p.2 ω else 0 := by rfl

lemma mainConstructed_eq_zero_of_notMem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    {n M k : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hk : k ∉ Finset.Icc 1 n) (ω : Ω) : mainConstructed P' P n M v X N k ω = 0 := by
  simp only [mainConstructed_def, hk, ↓reduceDIte]

/-- Equation `\eqref{BC.d1}`: `X̃_{i * 2 ^ (M - m)} = Ỹ_i^m` for `m ≤ M` and `i ∈ J_m^1`. -/
theorem mainConstructed_eq_mainCoupledElem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    {n M m i : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hm : m ≤ M) (hi : i ∈ blockOddIndices n M m) (ω : Ω) :
    mainConstructed P' P n M v X N (i * 2 ^ (M - m)) ω = mainCoupledElem P' P n M v X N m i ω := by
  have hk : i * 2 ^ (M - m) ∈ Finset.Icc 1 n :=
    mem_Icc_of_mem_blockIndices (mem_blockOddIndices_iff.mp hi).1
  simp only [mainConstructed_def, hk, ↓reduceDIte]
  have hu := existsUnique_blockOddIndices_of_mem_Icc (M := M) hk
  rw [hu.unique (y₂ := (m, i)) (Classical.choose_spec hu.exists) ⟨hm, hi, rfl⟩]

end MainConstructedDefs

section StandingProps
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
  {n nMin M : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
include hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law

private lemma prop_P_Q3_strong {k : ℕ} (hk : k ≤ M) :
    iIndepFun (fun (m : Fin (k + 1)) (ω : Ω) (i : ↥(blockOddIndices n M m.1)) ↦
        mainCoupledElem P' P n M v X N m.1 i.1 ω) P ∧
      ∃ Ψ : (↥(blockIndices n M k) → ℝ) → (∀ m : Fin (k + 1), ↥(blockOddIndices n M m.1) → ℝ),
        Measurable Ψ ∧ ∀ (ω : Ω) (m : Fin (k + 1)) (i : ↥(blockOddIndices n M m.1)),
          mainCoupledElem P' P n M v X N m.1 i.1 ω =
            Ψ (fun j ↦ mainGaussElem P' P n M v X N k j.1 ω) m i := by
  induction k with
  | zero =>
    obtain ⟨Φ₀, hΦ₀_meas, hΦ₀_eq⟩ := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep
      hX_meas hN_indep hN_meas hN_law (Nat.zero_le M)).2.2.2.2
    have hmem (m : Fin 1) (i : ↥(blockOddIndices n M m.1)) : i.1 ∈ blockIndices n M 0 := by
      rw [← blockOddIndices_zero n M, ← Fin.val_eq_zero m]; exact i.2
    refine ⟨iIndepFun_of_all_eq (fun a b ↦ Fin.ext (by omega)) _, fun w m i ↦ Φ₀ w ⟨i.1,
      hmem m i⟩, measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply _).comp hΦ₀_meas, fun ω m i ↦ ?_⟩
    obtain rfl : m = 0 := Fin.eq_zero m; exact hΦ₀_eq ω ⟨i.1, hmem 0 i⟩
  | succ k ih =>
    obtain ⟨ih_indep, Ψ, hΨ_meas, hΨ_eq⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hY_meas, hY_indep, _, Φ, hΦ_meas, hΦ_eq⟩ := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl
      hvu hX_indep hX_meas hN_indep hN_meas hN_law hk).2
    let J := blockIndices n M (k + 1); let p (i : ↥J) := i.1 ∈ blockOddIndices n M (k + 1)
    let oddSub (i : ↥(blockOddIndices n M (k + 1))) : ↥J :=
      ⟨i.1, (mem_blockOddIndices_iff.mp i.2).1⟩
    let evenSub (j : ↥(blockIndices n M k)) : ↥J :=
      ⟨2 * j.1, (mem_blockIndices_succ_iff hk).mp j.2⟩
    let β : Fin (k + 2) → Type _ := fun m ↦ ↥(blockOddIndices n M m.1) → ℝ
    let Ψ₁ : (↥J → ℝ) → (∀ m : Fin (k + 2), ↥(blockOddIndices n M m.1) → ℝ) := fun w ↦
      (piLastEquiv β).symm (fun i ↦ Φ w (oddSub i), Ψ (fun j ↦ Φ w (evenSub j)))
    have hΨ₁_meas : Measurable Ψ₁ := (piLastEquiv β).symm.measurable.comp
      (((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comp hΦ_meas).prodMk
        (hΨ_meas.comp ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comp hΦ_meas)))
    have hW_lt (ω : Ω) (j : ↥(blockIndices n M k)) : mainGaussElem P' P n M v X N k j.1 ω =
        mainCoupledElem P' P n M v X N (k + 1) (evenSub j).1 ω :=
      mainGaussElem_of_lt P' P hk v X N j.1 ω
    have hΨ₁_eq (ω : Ω) (m : Fin (k + 2)) (i : ↥(blockOddIndices n M m.1)) :
        mainCoupledElem P' P n M v X N m.1 i.1 ω =
          Ψ₁ (fun j ↦ mainGaussElem P' P n M v X N (k + 1) j.1 ω) m i := by
      have he_eq : piLastEquiv β (fun m i ↦ mainCoupledElem P' P n M v X N m.1 i.1 ω) =
          (fun i ↦ Φ (fun j ↦ mainGaussElem P' P n M v X N (k + 1) j.1 ω) (oddSub i),
            Ψ (fun j ↦ Φ (fun l ↦ mainGaussElem P' P n M v X N (k + 1) l.1 ω) (evenSub j))) :=
        Prod.ext (funext fun i ↦ hΦ_eq ω (oddSub i)) (funext₂ fun m₀ i₀ ↦
          (hΨ_eq ω m₀ i₀).trans (congrArg (fun w ↦ Ψ w m₀ i₀)
            (funext fun j ↦ (hW_lt ω j).trans (hΦ_eq ω (evenSub j)))))
      exact congrArg (fun (f : ∀ m : Fin (k + 2), β m) ↦ f m i)
        ((piLastEquiv β).eq_symm_apply.mpr he_eq)
    classical
    let μ (i : ↥J) : Measure ℝ := P.map (mainCoupledElem P' P n M v X N (k + 1) i.1)
    have _ (i : ↥J) : IsProbabilityMeasure (μ i) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas i.1 i.2).aemeasurable).mpr inferInstance
    have h_even_notOdd (j : ↥(blockIndices n M k)) : ¬ p (evenSub j) :=
      Finset.disjoint_right.mp (disjoint_blockOddIndices_blockEvenIndices n M (k + 1))
        ((mem_blockIndices_iff_two_mul_mem_even hk).mp j.2)
    have h_BA : IndepFun (fun ω (i : ↥(blockOddIndices n M (k + 1))) ↦
          mainCoupledElem P' P n M v X N (k + 1) i.1 ω)
        (fun ω (m : Fin (k + 1)) (i : ↥(blockOddIndices n M m.1)) ↦
          mainCoupledElem P' P n M v X N m.1 i.1 ω) P := by
      let f_odd (y : {i : ↥J // p i} → ℝ) (i : ↥(blockOddIndices n M (k + 1))) := y ⟨oddSub i, i.2⟩
      let f_even (y : {i : ↥J // ¬ p i} → ℝ) := Ψ fun j ↦ y ⟨evenSub j, h_even_notOdd j⟩
      have hc := (indepFun_of_hasLaw_prod ((measurePreserving_piEquivPiSubtypeProd μ p).hasLaw.comp
        (hY_indep.hasLaw_pi fun i ↦ ⟨(hY_meas i.1 i.2).aemeasurable, rfl⟩))).comp
        (φ := f_odd) (ψ := f_even) (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
        (hΨ_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      rwa [show f_odd ∘ _ = (fun ω (i : ↥(blockOddIndices n M (k + 1))) ↦
          mainCoupledElem P' P n M v X N (k + 1) i.1 ω) from rfl,
        show f_even ∘ _ = (fun ω (m : Fin (k + 1)) (i : ↥(blockOddIndices n M m.1)) ↦
          mainCoupledElem P' P n M v X N m.1 i.1 ω) from funext fun ω ↦ funext₂ fun m i ↦ by
          dsimp only [Function.comp_def, f_even]
          rw [hΨ_eq ω m i]; congr 1; ext j; exact (hW_lt ω j).symm] at hc
    let ν (m : Fin (k + 2)) : Measure (β m) :=
      P.map (fun ω i ↦ mainCoupledElem P' P n M v X N m.1 i.1 ω)
    have hm_row (m : Fin (k + 2)) : Measurable (fun ω (i : ↥(blockOddIndices n M m.1)) ↦
        mainCoupledElem P' P n M v X N m.1 i.1 ω) :=
      measurable_pi_iff.mpr fun i ↦ (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
        hN_indep hN_meas hN_law (by omega : m.1 ≤ M)).2.1 i.1 (mem_blockOddIndices_iff.mp i.2).1
    have _ (m : Fin (k + 2)) : IsProbabilityMeasure (ν m) :=
      (Measure.isProbabilityMeasure_map_iff (hm_row m).aemeasurable).mpr inferInstance
    have h_all_law : HasLaw (fun ω (m : Fin (k + 2)) (i : ↥(blockOddIndices n M m.1)) ↦
        mainCoupledElem P' P n M v X N m.1 i.1 ω) (Measure.pi ν) P := by
      have hp := (measurePreserving_piLastEquiv β ν).symm.hasLaw.comp (h_BA.hasLaw_prod
        ⟨(hm_row (Fin.last (k + 1))).aemeasurable, rfl⟩
        (ih_indep.hasLaw_pi fun j ↦ ⟨(hm_row j.castSucc).aemeasurable, rfl⟩))
      rwa [show ((piLastEquiv β).symm ∘ fun ω ↦ (fun i ↦ mainCoupledElem P' P n M v X N
          (Fin.last (k + 1)).1 i.1 ω, fun (j : Fin (k + 1)) i ↦ mainCoupledElem P' P n M v X N
          j.castSucc.1 i.1 ω)) = fun ω (m : Fin (k + 2)) (i : ↥(blockOddIndices n M m.1)) ↦
            mainCoupledElem P' P n M v X N m.1 i.1 ω from
        funext fun ω ↦ (piLastEquiv β).symm_apply_apply
          fun m i ↦ mainCoupledElem P' P n M v X N m.1 i.1 ω] at hp
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi fun m ↦ (measurePreserving_eval _ m).hasLaw.comp
      h_all_law).mpr h_all_law, Ψ₁, hΨ₁_meas, hΨ₁_eq⟩

/-- **Proposition Q.3**: the levelwise odd-index coupled vectors
`{Ỹ_i^m : i ∈ J_m^1}` (`m = 0, ..., M`) are mutually independent under `P`. -/
theorem prop_P_Q3 : iIndepFun (fun (m : Fin (M + 1)) (ω : Ω) (i : ↥(blockOddIndices n M m.1)) ↦
      mainCoupledElem P' P n M v X N m.1 i.1 ω) P :=
  (prop_P_Q3_strong hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
    (le_rfl : M ≤ M)).1

lemma measurable_mainConstructed (k : ℕ) : Measurable (mainConstructed P' P n M v X N k) := by
  by_cases hk : k ∈ Finset.Icc 1 n
  · obtain ⟨hm, hi, _⟩ :=
      Classical.choose_spec (existsUnique_blockOddIndices_of_mem_Icc (M := M) hk).exists
    rw [show mainConstructed P' P n M v X N k = mainCoupledElem P' P n M v X N _ _ from
      funext fun ω ↦ by simp only [mainConstructed_def, hk, ↓reduceDIte]; rfl]
    exact (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
      hN_law hm).2.1 _ (mem_blockOddIndices_iff.mp hi).1
  · exact (funext (mainConstructed_eq_zero_of_notMem P' P hk)) ▸ measurable_const

/-- Deterministic Borel-measurable dependence of `(X̃_k)_{k ∈ 1..n}` on `(N_j)_{j ∈ 1..n}`. -/
theorem mainConstructed_eq_map_gauss :
    ∃ Φ : (↥(Finset.Icc 1 n) → ℝ) → (↥(Finset.Icc 1 n) → ℝ), Measurable Φ ∧
      ∀ (ω : Ω) (k : ↥(Finset.Icc 1 n)),
        mainConstructed P' P n M v X N k.1 ω = Φ (fun j ↦ N j.1 ω) k := by
  obtain ⟨_, Ψ, hΨ_meas, hΨ_eq⟩ := prop_P_Q3_strong hCmin hC hr hnMin hn hM hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law (le_rfl : M ≤ M)
  let p (k : ↥(Finset.Icc 1 n)) :=
    Classical.choose (existsUnique_blockOddIndices_of_mem_Icc (M := M) k.2).exists
  have hp (k : ↥(Finset.Icc 1 n)) :=
    Classical.choose_spec (existsUnique_blockOddIndices_of_mem_Icc (M := M) k.2).exists
  let Φ (w : ↥(Finset.Icc 1 n) → ℝ) (k : ↥(Finset.Icc 1 n)) : ℝ :=
    Ψ (fun j ↦ w ⟨j.1, blockIndices_max n M ▸ j.2⟩) ⟨(p k).1, Nat.lt_succ_of_le (hp k).1⟩
      ⟨(p k).2, (hp k).2.1⟩
  refine ⟨Φ, Measurable.of_eval fun k ↦ (measurable_pi_apply _).comp ((measurable_pi_apply _).comp
    (hΨ_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))), fun ω k ↦ ?_⟩
  simp only [mainConstructed_def, k.2, ↓reduceDIte]
  simpa only [Φ, mainGaussElem_max] using
    hΨ_eq ω ⟨(p k).1, Nat.lt_succ_of_le (hp k).1⟩ ⟨(p k).2, (hp k).2.1⟩

/-- **Proposition BC.1**: `X̃_1, ..., X̃_n` are mutually independent under `P`
and satisfy `X̃_k \overset{d}{=} X_k` for every `k ∈ 1..n`. -/
theorem prop_P_BC1 :
    iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ mainConstructed P' P n M v X N k.1) P ∧
      ∀ k ∈ Finset.Icc 1 n, HasLaw (mainConstructed P' P n M v X N k) (P'.map (X k)) P := by
  have hQ3 := prop_P_Q3 hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law
  have hCm (m : Fin (M + 1)) := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law (Nat.lt_succ_iff.mp m.2)
  have hflat := iIndepFun_uncurry_dep
    (fun (m : Fin (M + 1)) (i : ↥(blockOddIndices n M m.1)) ↦
      (hCm m).2.1 i.1 (mem_blockOddIndices_iff.mp i.2).1) hQ3
    fun m ↦ ((hCm m).2.2.1).precomp (g := fun i : ↥(blockOddIndices n M m.1) ↦
      (⟨i.1, (mem_blockOddIndices_iff.mp i.2).1⟩ : ↥(blockIndices n M m.1))) fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ↥(blockIndices n M m.1) → ℕ) h)
  let p (k : ↥(Finset.Icc 1 n)) :=
    Classical.choose (existsUnique_blockOddIndices_of_mem_Icc (M := M) k.2).exists
  have hp (k : ↥(Finset.Icc 1 n)) :
      (p k).1 ≤ M ∧ (p k).2 ∈ blockOddIndices n M (p k).1 ∧ k.1 = (p k).2 * 2 ^ (M - (p k).1) :=
    Classical.choose_spec (existsUnique_blockOddIndices_of_mem_Icc (M := M) k.2).exists
  let g (k : ↥(Finset.Icc 1 n)) : (m : Fin (M + 1)) × ↥(blockOddIndices n M m.1) :=
    ⟨⟨(p k).1, Nat.lt_succ_of_le (hp k).1⟩, ⟨(p k).2, (hp k).2.1⟩⟩
  have hginj : Function.Injective g := fun k₁ k₂ heq ↦ Subtype.ext <|
    (hp k₁).2.2.trans ((congrArg (fun q : (m : Fin (M + 1)) × ↥(blockOddIndices n M m.1) ↦
      q.2.1 * 2 ^ (M - q.1.1)) heq).trans (hp k₂).2.2.symm)
  refine ⟨by simpa only [Function.comp_def, show (fun k : ↥(Finset.Icc 1 n) ↦ mainCoupledElem P'
        P n M v X N (g k).1.1 (g k).2.1) = fun k ↦ mainConstructed P' P n M v X N k.1 from
      funext₂ fun k ω ↦ by simp only [mainConstructed_def, k.2, ↓reduceDIte]; rfl]
      using hflat.precomp hginj, fun k hk ↦ ?_⟩
  obtain ⟨hm, hi, hkeq⟩ := hp ⟨k, hk⟩
  have h2 := ((lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).2.2.2.1 (p ⟨k, hk⟩).2 (mem_blockOddIndices_iff.mp hi).1).2
  simp only [hi, ↓reduceIte, ← hkeq] at h2
  rwa [show mainConstructed P' P n M v X N k =
      mainCoupledElem P' P n M v X N (p ⟨k, hk⟩).1 (p ⟨k, hk⟩).2 from
    funext fun ω ↦ by simp only [mainConstructed_def, hk, ↓reduceDIte]; rfl]

end StandingProps

/-- **Proposition R.1**: telescoping representation
`∑ i ∈ 1..n, f(t_i)(X̃_i - N_i) = ∑ m=0..M ∑ j ∈ J_m, f(t_j^m)(Ỹ_j^m - W_j^m)`. -/
theorem prop_P_R1 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * (mainConstructed P' P n M v X N i ω - N i ω) =
      ∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockIndices n M m,
        f (blockDesignPoint n M m j) *
          (mainCoupledElem P' P n M v X N m j ω - mainGaussElem P' P n M v X N m j ω) := by
  let c m j := f (blockDesignPoint n M m j) * mainCoupledElem P' P n M v X N m j ω
  let g m j := f (blockDesignPoint n M m j) * mainGaussElem P' P n M v X N m j ω
  have hodd : ∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockOddIndices n M m, c m j =
      ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * mainConstructed P' P n M v X N i ω := by
    rw [sum_Icc_eq_sum_blockOddIndices n M]
    exact Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun j hj ↦ by
      simp only [c, blockDesignPoint_def, mainConstructed_eq_mainCoupledElem P' P
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hj ω]
  have heven : ∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockEvenIndices n M m, c m j =
      ∑ m ∈ Finset.range M, ∑ i ∈ blockIndices n M m, g m i := by
    rw [Finset.sum_range_succ', blockEvenIndices_zero, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ (Finset.sum_bij (fun i _ ↦ 2 * i)
      (fun _ hi ↦ (mem_blockIndices_iff_two_mul_mem_even (Finset.mem_range.mp hm)).mp hi)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by
        obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (mem_blockEvenIndices_iff.mp hj).2.2
        exact ⟨q, (mem_blockIndices_iff_two_mul_mem_even
          (Finset.mem_range.mp hm)).mpr (hq ▸ hj), hq.symm⟩) fun i _ ↦ by
        simp only [c, g, blockDesignPoint_succ_level (Finset.mem_range.mp hm),
          mainGaussElem_of_lt P' P (Finset.mem_range.mp hm) v X N i ω]).symm
  have hgauss_top : ∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockIndices n M m, g m j =
      (∑ m ∈ Finset.range M, ∑ j ∈ blockIndices n M m, g m j) +
      ∑ i ∈ Finset.Icc 1 n, f (designPoint n i) * N i ω := by
    rw [Finset.sum_range_succ, blockIndices_max]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [g, blockDesignPoint_max, mainGaussElem_max]
  have hsplit (m : ℕ) : ∑ j ∈ blockIndices n M m, c m j =
      (∑ j ∈ blockOddIndices n M m, c m j) + ∑ j ∈ blockEvenIndices n M m, c m j := by
    rw [← blockIndices_disjUnion_odd_even n M m, Finset.sum_disjUnion]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  change _ = (∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockIndices n M m, c m j) -
    ∑ m ∈ Finset.range (M + 1), ∑ j ∈ blockIndices n M m, g m j
  simp_rw [hsplit, Finset.sum_add_distrib, hodd, heven, hgauss_top]; ring

end MainConstructedAndProps

end Papers.arxiv_2412_15043
