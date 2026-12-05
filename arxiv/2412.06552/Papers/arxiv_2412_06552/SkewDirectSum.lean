module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.SkewExtractor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum Theorem for the Skew Measure `S`

Formalization of the main direct-sum theorems of Section 5 of `arXiv:2412.06552`: the extracted
single-copy randomized parity tree `𝒯_i` (`extractedTreeZB`), error preservation (`lemma:error_Ti`),
skew-cost subadditivity (`lemma:depth_Ti`), the perfect direct sum for the skew measure
(`theorem:ds_for_M`), and the uniform average-case direct-sum corollary (`theorem:uniform`).

## Main definitions

* `extractedTreeZB`: the randomized single-copy tree `𝒯_i` extracted from `𝒯` on `f^k`.

## Main results

* `error_Ti`: `err_f(𝒯_i, μ) ≤ err_{f^k}(𝒯, μ^k)` (`lemma:error_Ti`).
* `depth_Ti`: `∑ i, sq(𝒯_i, μ) ≤ sq(𝒯, μ^k)` (`lemma:depth_Ti`).
* `direct_sum_skew`: `S_ε(f^k, μ^k) ≥ k · S_ε(f, μ)` (`theorem:ds_for_M`).
* `direct_sum_uniform_avgD`: `D̄_ε(f^k, 𝒰^k) ≥ k · D̄_ε(f, 𝒰)` (`theorem:uniform`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section SkewDirectSum

variable {ι β : Type*} [Fintype ι]

/-- Extracted randomized single-copy tree `𝒯_i` from `cT` on `f^k` under a `0`-biased product
distribution `μ`: sample `T ~ cT` and `ρ ~ ℛ_{μ^k}`, set `ρ̃ = insertStarCopy i ρ`, and return
`Ext(T, i)` over `C_{ρ̃}`. -/
noncomputable def extractedTreeZB {k : ℕ} (i : Fin k) (μ : PMF (ι → ZMod 2))
    (cT : RandParityTree (Fin k × ι) (Fin k → β)) : RandParityTree ι β :=
  let _ : DecidableEq ι := Classical.decEq ι
  cT.bind fun T =>
    (RandParityTree.ofPMF (randPartialFixing (prodPowDist k μ))
      (fun ρ => (ParityTree.leaf ρ : ParityTree Unit (PartialFixing (Fin k × ι))))).bind fun Tρ =>
        extractorUni i (insertStarCopy i (Tρ.eval 0)) T

/-- Helper: expectation of any functional `G` over `extractedTreeZB i μ cT`. -/
private theorem extractedTreeZB_expect [DecidableEq ι] {k : ℕ} (i : Fin k) (μ : PMF (ι → ZMod 2))
    (cT : RandParityTree (Fin k × ι) (Fin k → β)) (G : ParityTree ι β → ℝ) :
    ∑ T' ∈ (extractedTreeZB i μ cT).supportFinset,
        ((extractedTreeZB i μ cT).toPMF T').toReal * G T' =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
        ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
          ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
            ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * G T' := by
  classical
  have hpt : ∀ T' : ParityTree ι β,
      ((extractedTreeZB i μ cT).toPMF T').toReal =
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal := by
    intro T'
    rw [extractedTreeZB, RandParityTree.toPMF_bind, PMF.bind_apply,
      tsum_eq_sum (s := cT.supportFinset)]
    · rw [ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [RandParityTree.toPMF_bind, RandParityTree.toPMF_ofPMF, PMF.bind_map, PMF.bind_apply,
        tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [ENNReal.toReal_mul]
    · intro T hT
      rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      simp [hT]
  simp_rw [hpt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  by_cases hρ0 : randPartialFixing (prodPowDist k μ) ρ = 0
  · simp [hρ0]
  · congr 1
    by_cases hT0 : cT.toPMF T = 0
    · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff] at hT
      exact (hT hT0).elim
    · symm
      refine Finset.sum_subset ?_ fun T' _ hT' => ?_
      · intro T' hT'
        rw [RandParityTree.mem_supportFinset, extractedTreeZB, RandParityTree.toPMF_bind,
          PMF.mem_support_bind_iff]
        refine ⟨T, (cT.mem_supportFinset T).mp hT, ?_⟩
        rw [RandParityTree.toPMF_bind, PMF.mem_support_bind_iff]
        refine ⟨(ParityTree.leaf ρ : ParityTree Unit (PartialFixing (Fin k × ι))), ?_, ?_⟩
        · rw [RandParityTree.toPMF_ofPMF, PMF.mem_support_map_iff]
          exact ⟨ρ, (PMF.mem_support_iff _ _).mpr hρ0, rfl⟩
        · exact (RandParityTree.mem_supportFinset _ _).mp hT'
      · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT'
        simp [hT']

/-- **Lemma (`lemma:error_Ti`)**: For every `i : Fin k` and every `0`-biased product distribution
`μ`, `err_f(𝒯_i, μ) ≤ err_{f^k}(𝒯, μ^k)`. -/
theorem error_Ti {k : ℕ} (i : Fin k) (f : (ι → ZMod 2) → β) {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ)
    (cT : RandParityTree (Fin k × ι) (Fin k → β)) :
    (extractedTreeZB i μ cT).errProb μ f ≤ cT.errProb (prodPowDist k μ) (directSumFun k f) := by
  classical
  rw [RandParityTree.errProb_eq, extractedTreeZB_expect, RandParityTree.errProb_eq]
  refine Finset.sum_le_sum fun T _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hstep :
      (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
          ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
            ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * T'.errProb μ f) =
        ∑ x : Fin k × ι → ZMod 2, (prodPowDist k μ x).toReal *
          if T.eval x i = f (projCopy i x) then (0 : ℝ) else 1 := by
    have hinner : ∀ ρ : PartialFixing (Fin k × ι),
        (∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
            ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * T'.errProb μ f) =
          ∑ x : Fin k × ι → ZMod 2,
            (μ (projCopy i x)).toReal *
              (∏ m ∈ Finset.univ.erase i,
                (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) *
              if T.eval x i = f (projCopy i x) then (0 : ℝ) else 1 := by
      intro ρ
      simp_rw [ParityTree.errProb_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hy_term : ∀ y : ι → ZMod 2,
          (∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
              ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal *
                ((μ y).toReal * if T'.eval y = f y then (0 : ℝ) else 1)) =
            (μ y).toReal * ∑ x : Fin k × ι → ZMod 2,
              if projCopy i x = y then
                (∏ m ∈ Finset.univ.erase i,
                    (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) *
                  if T.eval x i = f y then (0 : ℝ) else 1
              else 0 := by
        intro y
        have hpull :
            (∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
                ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal *
                  ((μ y).toReal * if T'.eval y = f y then (0 : ℝ) else 1)) =
              (μ y).toReal *
                ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
                  ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal *
                    if T'.eval y = f y then (0 : ℝ) else 1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, uniform_simulation i ρ T y (fun b => if b = f y then (0 : ℝ) else 1)]
      simp_rw [hy_term, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (projCopy i x)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcoeff :
        (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ((μ (projCopy i x)).toReal *
              ∏ m ∈ Finset.univ.erase i,
                (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal)) =
          (prodPowDist k μ x).toReal := by
      have hfactor :
          (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
              ((μ (projCopy i x)).toReal *
                ∏ m ∈ Finset.univ.erase i,
                  (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal)) =
            (μ (projCopy i x)).toReal *
              ∑ ρs : Fin k → PartialFixing ι,
                ∏ m : Fin k,
                  if m = i then (randPartialFixing μ (ρs m)).toReal
                  else (randPartialFixing μ (ρs m)).toReal *
                    (uniformSubcubeDist (ρs m) (fun j => x (m, j))).toReal := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.curry (Fin k) ι FixingVal) _ _ fun ρ => ?_
        rw [randPartialFixing_prodPowDist, ENNReal.toReal_prod]
        have hmul := Finset.mul_prod_erase Finset.univ
          (fun m : Fin k => (randPartialFixing μ (fun j => ρ (m, j))).toReal) (Finset.mem_univ i)
        have hmul2 := Finset.mul_prod_erase Finset.univ
          (fun m : Fin k =>
            if m = i then (randPartialFixing μ (Equiv.curry (Fin k) ι FixingVal ρ m)).toReal
            else (randPartialFixing μ (Equiv.curry (Fin k) ι FixingVal ρ m)).toReal *
              (uniformSubcubeDist (Equiv.curry (Fin k) ι FixingVal ρ m) (fun j => x (m, j))).toReal)
          (Finset.mem_univ i)
        rw [← hmul, ← hmul2]
        simp only [↓reduceIte]
        have hprod_eq :
            (∏ m ∈ Finset.univ.erase i,
                if m = i then (randPartialFixing μ (Equiv.curry (Fin k) ι FixingVal ρ m)).toReal
                else (randPartialFixing μ (Equiv.curry (Fin k) ι FixingVal ρ m)).toReal *
                  (uniformSubcubeDist (Equiv.curry (Fin k) ι FixingVal ρ m)
                    (fun j => x (m, j))).toReal) =
              (∏ m ∈ Finset.univ.erase i, (randPartialFixing μ (fun j => ρ (m, j))).toReal) *
                (∏ m ∈ Finset.univ.erase i,
                  (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp only [hmi, ↓reduceIte]
          rfl
        rw [hprod_eq]
        have hcur : Equiv.curry (Fin k) ι FixingVal ρ i = fun j => ρ (i, j) := rfl
        rw [hcur]
        ring
      rw [hfactor, ← Fintype.prod_sum
        (fun (m : Fin k) (ρm : PartialFixing ι) =>
          if m = i then (randPartialFixing μ ρm).toReal
          else (randPartialFixing μ ρm).toReal *
            (uniformSubcubeDist ρm (fun j => x (m, j))).toReal)]
      have hbind := bind_randPartialFixing_uniformSubcubeDist hprod hzb
      have hcoord : ∀ m : Fin k,
          (∑ ρm : PartialFixing ι, (randPartialFixing μ ρm).toReal *
            (uniformSubcubeDist ρm (fun j => x (m, j))).toReal) =
            (μ (fun j => x (m, j))).toReal := by
        intro m
        have h := congr_arg (fun p : PMF (ι → ZMod 2) => (p (fun j => x (m, j))).toReal) hbind
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))] at h
        simpa [ENNReal.toReal_mul] using h
      have hmul := Finset.mul_prod_erase Finset.univ
        (fun m : Fin k => (μ (fun j => x (m, j))).toReal) (Finset.mem_univ i)
      rw [prodPowDist_apply_toReal, ← hmul]
      have hmul2 := Finset.mul_prod_erase Finset.univ
        (fun m : Fin k => ∑ ρm : PartialFixing ι,
          if m = i then (randPartialFixing μ ρm).toReal
          else (randPartialFixing μ ρm).toReal *
            (uniformSubcubeDist ρm (fun j => x (m, j))).toReal)
        (Finset.mem_univ i)
      rw [← hmul2]
      simp only [↓reduceIte, PMF.sum_toReal, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      simp only [hmi, ↓reduceIte]
      exact hcoord m
    calc
      (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
          ((μ (projCopy i x)).toReal *
            (∏ m ∈ Finset.univ.erase i,
              (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) *
            if T.eval x i = f (projCopy i x) then (0 : ℝ) else 1))
        = (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ((μ (projCopy i x)).toReal *
              ∏ m ∈ Finset.univ.erase i,
                (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal)) *
            if T.eval x i = f (projCopy i x) then (0 : ℝ) else 1 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = (prodPowDist k μ x).toReal *
            if T.eval x i = f (projCopy i x) then (0 : ℝ) else 1 := by
              rw [hcoeff]
  rw [hstep, ParityTree.errProb_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases h1 : T.eval x i = f (projCopy i x) <;>
    by_cases h2 : T.eval x = directSumFun k f x
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso; exact h1 (congr_fun h2 i)
  · simp [h1, h2]

/-- **Lemma (`lemma:depth_Ti`)**: For any `0`-biased product distribution `μ` and any randomized
parity tree `cT` on `Fin k × ι`, `∑ i, sq(𝒯_i, μ) ≤ sq(𝒯, μ^k)`. -/
theorem depth_Ti {k : ℕ} {μ : PMF (ι → ZMod 2)}
    (cT : RandParityTree (Fin k × ι) (Fin k → β)) :
    ∑ i : Fin k, skewAvgCostZBRand (extractedTreeZB i μ cT) μ ≤
      skewAvgCostZBRand cT (prodPowDist k μ) := by
  classical
  have hterm : ∀ (i : Fin k),
      skewAvgCostZBRand (extractedTreeZB i μ cT) μ ≤
        ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ x : Fin k × ι → ZMod 2, (uniformSubcubeDist ρ x).toReal *
              (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ) := by
    intro i
    rw [skewAvgCostZBRand_eq, extractedTreeZB_expect]
    refine Finset.sum_le_sum fun T _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    -- Swap copy-`i` fixing `ρᵢ` inside `skewAvgCostZB` with copy `i` of `ρ`
    have hreidx :
        (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
              ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * skewAvgCostZB T' μ) =
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
              ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal *
                (pruneWithFixing (fun j => ρ (i, j)) T').avgQueries
                  (uniformSubcubeDist (fun j => ρ (i, j))) := by
      set G : PartialFixing (Fin k × ι) → PartialFixing ι → ℝ := fun ρ ρᵢ =>
        ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
          ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal *
            (pruneWithFixing ρᵢ T').avgQueries (uniformSubcubeDist ρᵢ)
      have hG_inv : ∀ (ρ : PartialFixing (Fin k × ι)) (ρᵢ : PartialFixing ι),
          G (updateCopyFixing i ρ ρᵢ) ρᵢ = G ρ ρᵢ := fun ρ ρᵢ => by
        have hst : insertStarCopy i (updateCopyFixing i ρ ρᵢ) = insertStarCopy i ρ := by
          ext ⟨m, j⟩; by_cases hmi : m = i <;>
            simp [insertStarCopy_apply, updateCopyFixing_apply, hmi]
        simp [G, hst]
      have hlhs :
          (∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
              ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
                ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * skewAvgCostZB T' μ) =
            ∑ ρ : PartialFixing (Fin k × ι), ∑ ρᵢ : PartialFixing ι,
              (randPartialFixing (prodPowDist k μ) ρ).toReal * (randPartialFixing μ ρᵢ).toReal *
                G ρ ρᵢ := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp_rw [skewAvgCostZB_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρᵢ _ => ?_
        simp only [G, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T' _ => by ring
      rw [hlhs]
      let swapE : (PartialFixing (Fin k × ι) × PartialFixing ι) ≃
          (PartialFixing (Fin k × ι) × PartialFixing ι) :=
        { toFun := fun p => (updateCopyFixing i p.1 p.2, fun j => p.1 (i, j))
          invFun := fun p => (updateCopyFixing i p.1 p.2, fun j => p.1 (i, j))
          left_inv := fun ⟨ρ, ρᵢ⟩ => by
            apply Prod.ext
            · ext ⟨m, j⟩; by_cases hmi : m = i <;> simp [updateCopyFixing_apply, hmi]
            · ext j; simp [updateCopyFixing_apply]
          right_inv := fun ⟨ρ, ρᵢ⟩ => by
            apply Prod.ext
            · ext ⟨m, j⟩; by_cases hmi : m = i <;> simp [updateCopyFixing_apply, hmi]
            · ext j; simp [updateCopyFixing_apply] }
      have hswap :
          (∑ ρ : PartialFixing (Fin k × ι), ∑ ρᵢ : PartialFixing ι,
              (randPartialFixing (prodPowDist k μ) ρ).toReal * (randPartialFixing μ ρᵢ).toReal *
                G ρ ρᵢ) =
            ∑ ρ : PartialFixing (Fin k × ι), ∑ ρᵢ : PartialFixing ι,
              (randPartialFixing (prodPowDist k μ) ρ).toReal * (randPartialFixing μ ρᵢ).toReal *
                G ρ (fun j => ρ (i, j)) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv swapE _ _ fun ⟨ρ, ρᵢ⟩ => ?_
        change (randPartialFixing (prodPowDist k μ) ρ).toReal * (randPartialFixing μ ρᵢ).toReal *
            G ρ ρᵢ =
          (randPartialFixing (prodPowDist k μ) (updateCopyFixing i ρ ρᵢ)).toReal *
            (randPartialFixing μ (fun j => ρ (i, j))).toReal *
            G (updateCopyFixing i ρ ρᵢ) (fun j => updateCopyFixing i ρ ρᵢ (i, j))
        have hup_i : (fun j => updateCopyFixing i ρ ρᵢ (i, j)) = ρᵢ := by
          ext j; simp [updateCopyFixing_apply]
        rw [hup_i, hG_inv]
        congr 1
        rw [randPartialFixing_prodPowDist, randPartialFixing_prodPowDist, ENNReal.toReal_prod,
          ENNReal.toReal_prod]
        have h1 := Finset.mul_prod_erase Finset.univ
          (fun m : Fin k => (randPartialFixing μ (fun j => ρ (m, j))).toReal) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase Finset.univ
          (fun m : Fin k =>
            (randPartialFixing μ (fun j => updateCopyFixing i ρ ρᵢ (m, j))).toReal)
          (Finset.mem_univ i)
        rw [← h1, ← h2]
        have hrest :
            (∏ m ∈ Finset.univ.erase i,
                (randPartialFixing μ fun j => updateCopyFixing i ρ ρᵢ (m, j)).toReal) =
              ∏ m ∈ Finset.univ.erase i, (randPartialFixing μ fun j => ρ (m, j)).toReal := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          congr 2; ext j; simp [updateCopyFixing_apply, hmi]
        rw [hrest, hup_i]
        ring
      rw [hswap]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hpull :
          (∑ ρᵢ : PartialFixing ι,
              (randPartialFixing (prodPowDist k μ) ρ).toReal * (randPartialFixing μ ρᵢ).toReal *
                G ρ (fun j => ρ (i, j))) =
            (∑ ρᵢ : PartialFixing ι, (randPartialFixing μ ρᵢ).toReal) *
              ((randPartialFixing (prodPowDist k μ) ρ).toReal * G ρ (fun j => ρ (i, j))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρᵢ _ => by ring
      rw [hpull, PMF.sum_toReal, one_mul]
    rw [hreidx]
    refine Finset.sum_le_sum fun ρ _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set ρᵢ : PartialFixing ι := fun j => ρ (i, j)
    set ρtilde := insertStarCopy i ρ
    have hinner :
        (∑ T' ∈ (extractorUni i ρtilde T).supportFinset,
            ((extractorUni i ρtilde T).toPMF T').toReal *
              (pruneWithFixing ρᵢ T').avgQueries (uniformSubcubeDist ρᵢ)) =
          ∑ y : ι → ZMod 2, (uniformSubcubeDist ρᵢ y).toReal *
            ∑ T' ∈ (extractorUni i ρtilde T).supportFinset,
              ((extractorUni i ρtilde T).toPMF T').toReal *
                ((pruneWithFixing ρᵢ T').queriesMade y : ℝ) := by
      simp_rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun T' _ => by ring
    rw [hinner]
    have hbound_y : ∀ y : ι → ZMod 2,
        (uniformSubcubeDist ρᵢ y).toReal *
            (∑ T' ∈ (extractorUni i ρtilde T).supportFinset,
              ((extractorUni i ρtilde T).toPMF T').toReal *
                ((pruneWithFixing ρᵢ T').queriesMade y : ℝ)) ≤
          ∑ x : Fin k × ι → ZMod 2,
            if projCopy i x = y then
              (uniformSubcubeDist ρ x).toReal *
                (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ)
            else 0 := by
      intro y
      by_cases hyC : y ∈ fixSubcube ρᵢ
      · have hq_eq : ∀ T' : ParityTree ι β,
            ((pruneWithFixing ρᵢ T').queriesMade y : ℝ) =
              (Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' (∅ ∪ pathQuerySet T' y))) : ℝ) := by
          intro T'
          rw [Set.empty_union, queriesMade_pruneWithFixing_eq_finrank T' hyC]
        simp_rw [hq_eq]
        have hyS : ∃ x ∈ fixSubcubeAffine ρtilde, projCopy i x = y := by
          refine ⟨embCopy i y, ?_, ?_⟩
          · rw [mem_fixSubcubeAffine]
            intro ⟨m, j⟩ hm
            have hmi : m ≠ i := fun h => by subst h; simp [ρtilde, insertStarCopy_apply] at hm
            simp [embCopy_apply, hmi]
          · ext j; simp [projCopy_apply, embCopy_apply]
        have hle := extractorUniAux_skew_queries_le i ρ T y (fixSubcubeAffine ρtilde) ∅ ∅ hyS
          (by rw [fixSubcubeAffine_direction]; simp [ρtilde]) (fun _ hw => hw.elim)
        have hprob_F :
            ((Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
                x ∈ fixSubcubeAffine ρtilde ∧ projCopy i x = y).card : ℝ)⁻¹ *
              ∑ x ∈ Finset.univ.filter (fun x : Fin k × ι → ZMod 2 =>
                  x ∈ fixSubcubeAffine ρtilde ∧ projCopy i x = y),
                (pureRank (Submodule.span (ZMod 2)
                  (maskByFixing ρ '' (∅ ∪ pathQuerySet T x))) i : ℝ) =
              ∑ x : Fin k × ι → ZMod 2,
                if projCopy i x = y then
                  (∏ m ∈ Finset.univ.erase i,
                      (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) *
                    (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ)
                else 0 := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxy : projCopy i x = y
          · rw [prod_erase_uniformSubcubeDist_eq i ρ y x hxy, Set.empty_union]
            by_cases hxS : x ∈ fixSubcubeAffine ρtilde <;> simp [hxy, hxS, ρtilde]
          · simp [hxy]
        rw [extractorUni_eq]
        calc
          (uniformSubcubeDist ρᵢ y).toReal *
              ∑ T' ∈ (extractorUniAux i (fixSubcubeAffine ρtilde) T).supportFinset,
                ((extractorUniAux i (fixSubcubeAffine ρtilde) T).toPMF T').toReal *
                  (Module.finrank (ZMod 2)
                    (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' (∅ ∪ pathQuerySet T' y))) : ℝ)
            ≤ (uniformSubcubeDist ρᵢ y).toReal *
                (((Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
                    x ∈ fixSubcubeAffine ρtilde ∧ projCopy i x = y).card : ℝ)⁻¹ *
                  ∑ x ∈ Finset.univ.filter (fun x : Fin k × ι → ZMod 2 =>
                      x ∈ fixSubcubeAffine ρtilde ∧ projCopy i x = y),
                    (pureRank (Submodule.span (ZMod 2)
                      (maskByFixing ρ '' (∅ ∪ pathQuerySet T x))) i : ℝ)) :=
                mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
          _ = ∑ x : Fin k × ι → ZMod 2,
                if projCopy i x = y then
                  (uniformSubcubeDist ρ x).toReal *
                    (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ)
                else 0 := by
                rw [hprob_F, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hxy : projCopy i x = y
                · simp only [hxy, ↓reduceIte]
                  rw [← mul_assoc]
                  congr 1
                  rw [uniformSubcubeDist_prodPow, ENNReal.toReal_prod]
                  have hmul := Finset.mul_prod_erase Finset.univ
                    (fun m : Fin k =>
                      (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal)
                    (Finset.mem_univ i)
                  rw [← hmul]
                  have hxi : (fun j => x (i, j)) = y := hxy
                  rw [hxi]
                · simp [hxy]
      · rw [uniformSubcubeDist_eq_zero_of_not_mem hyC, ENNReal.toReal_zero, zero_mul]
        refine Finset.sum_nonneg fun x _ => ?_
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
        · exact le_rfl
    calc
      ∑ y : ι → ZMod 2, (uniformSubcubeDist ρᵢ y).toReal *
          ∑ T' ∈ (extractorUni i ρtilde T).supportFinset,
            ((extractorUni i ρtilde T).toPMF T').toReal *
              ((pruneWithFixing ρᵢ T').queriesMade y : ℝ)
        ≤ ∑ y : ι → ZMod 2, ∑ x : Fin k × ι → ZMod 2,
            if projCopy i x = y then
              (uniformSubcubeDist ρ x).toReal *
                (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ)
            else 0 := Finset.sum_le_sum fun y _ => hbound_y y
      _ = ∑ x : Fin k × ι → ZMod 2, (uniformSubcubeDist ρ x).toReal *
            (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by simp
  calc
    ∑ i : Fin k, skewAvgCostZBRand (extractedTreeZB i μ cT) μ
      ≤ ∑ i : Fin k, ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ x : Fin k × ι → ZMod 2, (uniformSubcubeDist ρ x).toReal *
              (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) i : ℝ) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ x : Fin k × ι → ZMod 2, (uniformSubcubeDist ρ x).toReal *
              ∑ i : Fin k,
                (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x))
                  i : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
    _ ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
          ∑ ρ : PartialFixing (Fin k × ι), (randPartialFixing (prodPowDist k μ) ρ).toReal *
            ∑ x : Fin k × ι → ZMod 2, (uniformSubcubeDist ρ x).toReal *
              ((pruneWithFixing ρ T).queriesMade x : ℝ) := by
        refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ fixSubcube ρ
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [queriesMade_pruneWithFixing_eq_finrank T hx]
          exact_mod_cast sum_pureRank_le_finrank
            (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x))
        · rw [uniformSubcubeDist_eq_zero_of_not_mem hx]; simp
    _ = skewAvgCostZBRand cT (prodPowDist k μ) := by
        rw [skewAvgCostZBRand_eq]
        refine Finset.sum_congr rfl fun T _ => ?_
        congr 1
        rw [skewAvgCostZB_eq]
        refine Finset.sum_congr (by ext; simp) fun ρ _ => ?_
        rw [ParityTree.avgQueries_eq_sum]

/-- **Theorem (`theorem:ds_for_M`)**: Perfect direct sum for the skew measure: for every function
`f : (ι → ZMod 2) → β`, every product distribution `μ`, every `ε ≥ 0`, and every `k : ℕ`,
`S_ε(f^k, μ^k) ≥ k · S_ε(f, μ)`. -/
theorem direct_sum_skew {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) (k : ℕ) :
    (k : ℝ) * skewComplexity ε f μ ≤
      skewComplexity ε (directSumFun k f) (prodPowDist k μ) := by
  set s := flipVec μ
  have hflip_k : flipVec (prodPowDist k μ) = fun p => s p.2 := flipVec_prodPowDist k μ
  have hshift_dist :
      shiftDist (fun p => s p.2) (prodPowDist k μ) = prodPowDist k (shiftDist s μ) := by
    ext x
    rw [shiftDist_apply, prodPowDist_apply, prodPowDist_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [shiftDist_apply]
    rfl
  have hshift_fun :
      shiftFunc (fun p => s p.2) (directSumFun k f) = directSumFun k (shiftFunc s f) := by
    ext x i; rfl
  rw [← skewComplexity_shift_flipVec ε (directSumFun k f) (prodPowDist k μ),
    hflip_k, hshift_dist, hshift_fun, ← skewComplexity_shift_flipVec ε f μ]
  set f' := shiftFunc s f
  set μ' := shiftDist s μ
  have hprod' : IsProductDist μ' := isProductDist_shiftDist s hprod
  have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
  have hzb'_k : IsZeroBiased (prodPowDist k μ') := by
    rw [← hshift_dist, ← hflip_k]
    exact isZeroBiased_shiftDist_flipVec (prodPowDist k μ)
  rw [le_skewComplexity_iff hε]
  intro cT hcT
  rw [skewAvgCost_eq_of_isZeroBiased cT hzb'_k]
  calc
    (k : ℝ) * skewComplexity ε f' μ'
      = ∑ _i : Fin k, skewComplexity ε f' μ' := by simp
    _ ≤ ∑ i : Fin k, skewAvgCost (extractedTreeZB i μ' cT) μ' := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact skewComplexity_le_skewAvgCost ((error_Ti i f' hprod' hzb' cT).trans hcT)
    _ = ∑ i : Fin k, skewAvgCostZBRand (extractedTreeZB i μ' cT) μ' := by
        refine Finset.sum_congr rfl fun i _ => skewAvgCost_eq_of_isZeroBiased _ hzb'
    _ ≤ skewAvgCostZBRand cT (prodPowDist k μ') := depth_Ti cT

/-- **Corollary (`theorem:uniform`)**: Perfect direct sum for average-case distributional parity
query complexity under the uniform distribution:
`D̄_ε(f^k, 𝒰^k) ≥ k · D̄_ε(f, 𝒰)` for every `f`, `ε ≥ 0`, and `k : ℕ`. -/
theorem direct_sum_uniform_avgD {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) (k : ℕ) :
    (k : ℝ) * avgDistComplexity ε f (uniformDist ι) ≤
      avgDistComplexity ε (directSumFun k f) (prodPowDist k (uniformDist ι)) := by
  have hunif_k : prodPowDist k (uniformDist ι) = uniformDist (Fin k × ι) := by
    ext x
    rw [prodPowDist_apply, uniformDist_apply]
    simp only [uniformDist_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, ← ENNReal.inv_pow, ← pow_mul, mul_comm]
  rw [hunif_k, ← skewComplexity_uniformDist_eq hε f,
    ← skewComplexity_uniformDist_eq hε (directSumFun k f), ← hunif_k]
  exact direct_sum_skew hε f (isProductDist_uniformDist ι) k

end SkewDirectSum

end Papers.arxiv_2412_06552
