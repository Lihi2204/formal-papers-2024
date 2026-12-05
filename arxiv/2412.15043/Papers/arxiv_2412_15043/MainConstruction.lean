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

public import Papers.arxiv_2412_15043.AuxConstruction

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Main Functional Hungarian Construction

Section 5.2.3 (`\label{sec: CONSTR}`, `\eqref{BC.1}`–`\eqref{YYY}`) of Grama and Nussbaum:
product source variables `Y_i^m`, depth-indexed Gaussian and coupled arrays `W_i^m`, `Ỹ_i^m`
(`d = M - m`), block sums, and `Papers.arxiv_2412_15043.mainStep_cnstr`.

## Source correspondence

* `main.tex`: Section 5.2.3 (lines 1058–1220).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Smoothed Product Source Variables and Leaf Indexing -/

section SourceAndLeaves
section LeafDefs
variable {Ω Ω' : Type*} (n M m : ℕ) (X : ℕ → Ω' → ℝ) (W : ℕ → Ω → ℝ) (v : ℕ → ℝ)
/-- Smoothed source element `Y_i^m` (`\eqref{BC.4a}`) on `Ω' × Ω`. -/
def mainSourceElem (i : ℕ) (ω'' : Ω' × Ω) : ℝ :=
  if i ∈ blockOddIndices n M m then X (i * 2 ^ (M - m)) ω''.1 else W i ω''.2
lemma mainSourceElem_def (i : ℕ) (ω'' : Ω' × Ω) : mainSourceElem n M m X W i ω'' =
    if i ∈ blockOddIndices n M m then X (i * 2 ^ (M - m)) ω''.1 else W i ω''.2 := by rfl
/-- Smoothed source dyadic block sum `Y_{k, j}^m = ∑ i ∈ I_{k, j}^m, Y_i^m`. -/
noncomputable def mainSourceBlockSum (k j : ℕ) (ω'' : Ω' × Ω) : ℝ :=
  ∑ i ∈ dyadicBlockIdx n M m k j v, mainSourceElem n M m X W i ω''
lemma mainSourceBlockSum_def (k j : ℕ) (ω'' : Ω' × Ω) : mainSourceBlockSum n M m X W v k j ω'' =
    ∑ i ∈ dyadicBlockIdx n M m k j v, mainSourceElem n M m X W i ω'' := by rfl
/-- Gaussian dyadic block sum `W_{k, j}^m = ∑ i ∈ I_{k, j}^m, W_i`. -/
noncomputable def mainGaussBlockSum (k j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ dyadicBlockIdx n M m k j v, W i ω
lemma mainGaussBlockSum_def (k j : ℕ) (ω : Ω) :
    mainGaussBlockSum n M m W v k j ω = ∑ i ∈ dyadicBlockIdx n M m k j v, W i ω := by rfl
/-- Leaf block variance `B_{m, r}^m` for `r : Fin (2 ^ m)`. -/
noncomputable def mainLeafVar (r : Fin (2 ^ m)) : ℝ := blockVarSum n M m m r.1 v
lemma mainLeafVar_def (r : Fin (2 ^ m)) :
    mainLeafVar n M m v r = blockVarSum n M m m r.1 v := by rfl
/-- Leaf block smoothed source sum `Y_{m, r}^m` for `r : Fin (2 ^ m)`. -/
noncomputable def mainLeafSource (r : Fin (2 ^ m)) (ω'' : Ω' × Ω) : ℝ :=
  ∑ i ∈ dyadicBlockIdx n M m m r.1 v, mainSourceElem n M m X W i ω''
lemma mainLeafSource_def (r : Fin (2 ^ m)) (ω'' : Ω' × Ω) : mainLeafSource n M m X W v r ω'' =
    ∑ i ∈ dyadicBlockIdx n M m m r.1 v, mainSourceElem n M m X W i ω'' := by rfl
/-- Leaf block Gaussian sum `W_{m, r}^m` for `r : Fin (2 ^ m)`. -/
noncomputable def mainLeafGauss (r : Fin (2 ^ m)) (ω : Ω) : ℝ :=
  ∑ i ∈ dyadicBlockIdx n M m m r.1 v, W i ω
lemma mainLeafGauss_def (r : Fin (2 ^ m)) (ω : Ω) :
    mainLeafGauss n M m W v r ω = ∑ i ∈ dyadicBlockIdx n M m m r.1 v, W i ω := by rfl
/-- Cardinality `#I_{m, r}^m` of the `r`-th leaf block. -/
noncomputable def mainLeafCard (r : Fin (2 ^ m)) : ℕ := (dyadicBlockIdx n M m m r.1 v).card
lemma mainLeafCard_def (r : Fin (2 ^ m)) :
    mainLeafCard n M m v r = (dyadicBlockIdx n M m m r.1 v).card := by rfl
/-- Order-preserving index `s ↦ i ∈ I_{m, r}^m` for leaf `r : Fin (2 ^ m)`. -/
noncomputable def mainLeafIdx (r : Fin (2 ^ m)) (s : Fin ((mainLeafCard n M m v r - 1) + 1)) :
    ℕ := if h : 0 < mainLeafCard n M m v r then ((dyadicBlockIdx n M m m r.1 v).orderIsoOfFin
  (mainLeafCard_def n M m v r).symm (Fin.cast (Nat.sub_add_cancel h) s)).1 else 0
lemma mainLeafIdx_def (r : Fin (2 ^ m)) (s : Fin ((mainLeafCard n M m v r - 1) + 1)) :
    mainLeafIdx n M m v r s = if h : 0 < mainLeafCard n M m v r then ((dyadicBlockIdx n M m m r.1
      v).orderIsoOfFin (mainLeafCard_def n M m v r).symm (Fin.cast (Nat.sub_add_cancel h) s)).1
      else 0 := by rfl
/-- Variances ordered inside leaf block `r`. -/
noncomputable def mainLeafInnerVar (r : Fin (2 ^ m)) :
    Fin ((mainLeafCard n M m v r - 1) + 1) → ℝ :=
  fun s ↦ v (mainLeafIdx n M m v r s * 2 ^ (M - m))
lemma mainLeafInnerVar_def (r : Fin (2 ^ m)) (s : Fin ((mainLeafCard n M m v r - 1) + 1)) :
    mainLeafInnerVar n M m v r s = v (mainLeafIdx n M m v r s * 2 ^ (M - m)) := by rfl
/-- Smoothed source elements ordered inside leaf block `r`. -/
noncomputable def mainLeafInnerSource (r : Fin (2 ^ m)) :
    Fin ((mainLeafCard n M m v r - 1) + 1) → (Ω' × Ω) → ℝ :=
  fun s ↦ mainSourceElem n M m X W (mainLeafIdx n M m v r s)
lemma mainLeafInnerSource_def (r : Fin (2 ^ m)) (s : Fin ((mainLeafCard n M m v r - 1) + 1))
    (ω'' : Ω' × Ω) : mainLeafInnerSource n M m X W v r s ω'' =
      mainSourceElem n M m X W (mainLeafIdx n M m v r s) ω'' := by rfl
/-- Gaussian elements ordered inside leaf block `r`. -/
noncomputable def mainLeafInnerGauss (r : Fin (2 ^ m)) :
    Fin ((mainLeafCard n M m v r - 1) + 1) → Ω → ℝ := fun s ↦ W (mainLeafIdx n M m v r s)
lemma mainLeafInnerGauss_def (r : Fin (2 ^ m)) (s : Fin ((mainLeafCard n M m v r - 1) + 1))
    (ω : Ω) : mainLeafInnerGauss n M m W v r s ω = W (mainLeafIdx n M m v r s) ω := by rfl
/-- Gram–Schmidt orthogonalized Gaussian variances inside leaf block `r`. -/
noncomputable def mainLeafOrthVar (r : Fin (2 ^ m)) : Fin (mainLeafCard n M m v r - 1) → ℝ :=
  fun s ↦ auxOrthGaussVar (mainLeafInnerVar n M m v r) s.succ
lemma mainLeafOrthVar_def (r : Fin (2 ^ m)) (s : Fin (mainLeafCard n M m v r - 1)) :
    mainLeafOrthVar n M m v r s = auxOrthGaussVar (mainLeafInnerVar n M m v r) s.succ := by rfl
end LeafDefs
/-- Gram–Schmidt orthogonalized Gaussians inside leaf block `r`. -/
noncomputable def mainLeafOrthGauss {Ω : Type*} (n M m : ℕ) (v : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r : Fin (2 ^ m)) : Fin (mainLeafCard n M m v r - 1) → Ω → ℝ :=
  fun s ↦ auxOrthGauss (mainLeafInnerVar n M m v r) (mainLeafInnerGauss n M m W v r) s.succ
lemma mainLeafOrthGauss_def {Ω : Type*} (n M m : ℕ) (v : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r : Fin (2 ^ m)) (s : Fin (mainLeafCard n M m v r - 1)) (ω : Ω) : mainLeafOrthGauss n M m v W
      r s ω = auxOrthGauss (mainLeafInnerVar n M m v r) (mainLeafInnerGauss n M m W v r) s.succ
      ω := by rfl
variable {Ω Ω' : Type*}
@[simp] lemma mainSourceElem_of_mem_odd {n M m i : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hi : i ∈ blockOddIndices n M m) (ω'' : Ω' × Ω) :
    mainSourceElem n M m X W i ω'' = X (i * 2 ^ (M - m)) ω''.1 := by simp [mainSourceElem_def, hi]
@[simp] lemma mainSourceElem_of_notMem_odd {n M m i : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hi : i ∉ blockOddIndices n M m) (ω'' : Ω' × Ω) :
    mainSourceElem n M m X W i ω'' = W i ω''.2 := by simp [mainSourceElem_def, hi]
lemma mainSourceElem_of_mem_even {n M m i : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hi : i ∈ blockEvenIndices n M m) (ω'' : Ω' × Ω) :
    mainSourceElem n M m X W i ω'' = W i ω''.2 :=
  mainSourceElem_of_notMem_odd (Finset.disjoint_right.mp
    (disjoint_blockOddIndices_blockEvenIndices n M m) hi) ω''
lemma measurable_mainSourceElem [MeasurableSpace Ω] [MeasurableSpace Ω'] {n M m i : ℕ}
    {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hX : i ∈ blockOddIndices n M m → Measurable (X (i * 2 ^ (M - m))))
    (hW : i ∉ blockOddIndices n M m → Measurable (W i)) :
    Measurable (mainSourceElem n M m X W i) := by
  by_cases hi : i ∈ blockOddIndices n M m
  · exact (funext (mainSourceElem_of_mem_odd hi)) ▸ (hX hi).comp measurable_fst
  · exact (funext (mainSourceElem_of_notMem_odd hi)) ▸ (hW hi).comp measurable_snd
lemma measurable_mainSourceBlockSum [MeasurableSpace Ω] [MeasurableSpace Ω'] {n M m k j : ℕ}
    {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hX : ∀ i ∈ blockOddIndices n M m, Measurable (X (i * 2 ^ (M - m))))
    (hW : ∀ i ∈ blockEvenIndices n M m, Measurable (W i)) :
    Measurable (mainSourceBlockSum n M m X W v k j) := Finset.measurable_sum _ fun i hi ↦
  measurable_mainSourceElem (hX i) fun hno ↦ hW i ((Finset.mem_disjUnion.mp
    (blockIndices_disjUnion_odd_even n M m ▸ dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _
      hi)).resolve_left hno)
lemma measurable_mainGaussBlockSum [MeasurableSpace Ω] {n M m k j : ℕ} {W : ℕ → Ω → ℝ}
    {v : ℕ → ℝ} (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) :
    Measurable (mainGaussBlockSum n M m W v k j) :=
  Finset.measurable_sum _ fun _ hi ↦ hW _ (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi)
lemma measurable_mainLeafGauss [MeasurableSpace Ω] {n M m : ℕ} {W : ℕ → Ω → ℝ} (v : ℕ → ℝ)
    (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) (r : Fin (2 ^ m)) :
    Measurable (mainLeafGauss n M m W v r) :=
  Finset.measurable_sum _ fun _ hi ↦ hW _ (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi)
lemma mainLeafCard_pos_of_mem {n M m i : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)}
    (hi : i ∈ dyadicBlockIdx n M m m r.1 v) : 0 < mainLeafCard n M m v r :=
  Finset.card_pos.mpr ⟨i, hi⟩
lemma mainLeafIdx_mem {n M m : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)} (h : 0 < mainLeafCard n M m v r)
    (s : Fin ((mainLeafCard n M m v r - 1) + 1)) :
    mainLeafIdx n M m v r s ∈ dyadicBlockIdx n M m m r.1 v := by
  simpa only [mainLeafIdx_def, h, ↓reduceDIte] using
    ((dyadicBlockIdx n M m m r.1 v).orderIsoOfFin _ _).2
lemma mainLeafIdx_mem_blockIndices {n M m : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)}
    (h : 0 < mainLeafCard n M m v r) (s : Fin ((mainLeafCard n M m v r - 1) + 1)) :
    mainLeafIdx n M m v r s ∈ blockIndices n M m :=
  dyadicBlockIdx_subset_blockIndices n M m m r.1 v (mainLeafIdx_mem h s)
lemma mainLeafIdx_injective {n M m : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)}
    (h : 0 < mainLeafCard n M m v r) : Function.Injective (mainLeafIdx n M m v r) :=
  fun _ _ e ↦ Fin.cast_injective _ (((dyadicBlockIdx n M m m r.1 v).orderIsoOfFin _).injective
    (Subtype.ext (by simpa only [mainLeafIdx_def, h, ↓reduceDIte] using e)))
lemma mainLeafIdx_surjective_mem {n M m : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)} {i : ℕ}
    (hi : i ∈ dyadicBlockIdx n M m m r.1 v) :
    ∃ s : Fin ((mainLeafCard n M m v r - 1) + 1), mainLeafIdx n M m v r s = i :=
  have h := mainLeafCard_pos_of_mem hi
  ⟨Fin.cast (Nat.sub_add_cancel h).symm (((dyadicBlockIdx n M m m r.1 v).orderIsoOfFin
    (mainLeafCard_def n M m v r).symm).symm ⟨i, hi⟩), by simp [mainLeafIdx_def, h]⟩
lemma sum_fin_comp_mainLeafIdx {α : Type*} [AddCommMonoid α] {n M m : ℕ} {v : ℕ → ℝ}
    {r : Fin (2 ^ m)} (h : 0 < mainLeafCard n M m v r) (f : ℕ → α) : (∑ s : Fin ((mainLeafCard n M
      m v r - 1) + 1), f (mainLeafIdx n M m v r s)) = ∑ i ∈ dyadicBlockIdx n M m m r.1 v, f i :=
  Finset.sum_bij (fun s _ ↦ mainLeafIdx n M m v r s) (fun s _ ↦ mainLeafIdx_mem h s)
    (fun _ _ _ _ e ↦ mainLeafIdx_injective h e) (fun _ hi ↦
      (mainLeafIdx_surjective_mem hi).casesOn fun s hs ↦ ⟨s, Finset.mem_univ s, hs⟩) fun _ _ ↦ rfl
lemma sum_mainLeafInnerSource {n M m : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    {r : Fin (2 ^ m)} (h : 0 < mainLeafCard n M m v r) (ω'' : Ω' × Ω) :
    (∑ s, mainLeafInnerSource n M m X W v r s ω'') = mainLeafSource n M m X W v r ω'' :=
  sum_fin_comp_mainLeafIdx h (fun i ↦ mainSourceElem n M m X W i ω'')
lemma sum_mainLeafInnerGauss {n M m : ℕ} {W : ℕ → Ω → ℝ} {v : ℕ → ℝ} {r : Fin (2 ^ m)}
    (h : 0 < mainLeafCard n M m v r) (ω : Ω) :
    (∑ s, mainLeafInnerGauss n M m W v r s ω) = mainLeafGauss n M m W v r ω :=
  sum_fin_comp_mainLeafIdx h (W · ω)
lemma sum_mainLeafInnerVar {n M m : ℕ} {v : ℕ → ℝ} {r : Fin (2 ^ m)}
    (h : 0 < mainLeafCard n M m v r) :
    (∑ s, mainLeafInnerVar n M m v r s) = mainLeafVar n M m v r :=
  sum_fin_comp_mainLeafIdx h (fun i ↦ v (i * 2 ^ (M - m)))
private lemma sigma_leaf_ext {n M m : ℕ} {v : ℕ → ℝ} {r r' : Fin (2 ^ m)}
    (hc : 0 < mainLeafCard n M m v r) {s : Fin ((mainLeafCard n M m v r - 1) + 1)}
    {s' : Fin ((mainLeafCard n M m v r' - 1) + 1)} (hr' : mainLeafIdx n M m v r s ∈
      dyadicBlockIdx n M m m r'.1 v) (hs' : mainLeafIdx n M m v r' s' = mainLeafIdx n M m v r s) :
    (⟨r', s'⟩ : (q : Fin (2 ^ m)) × Fin ((mainLeafCard n M m v q - 1) + 1)) = ⟨r, s⟩ := by
  obtain rfl : r' = r := by_contra fun h ↦ Finset.disjoint_left.mp
    (dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne h)) hr' (mainLeafIdx_mem hc s)
  rw [mainLeafIdx_injective hc hs']
end SourceAndLeaves
/-! ### One-Step Dyadic and Backward Coupling Construction -/
section OneStepCoupling
/-- One-step Gaussian weighted difference `V_{k, j}^m` constructed from `W`. -/
noncomputable def mainStepGaussDiff {Ω : Type*} (n M m : ℕ) (v : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (k j : ℕ) (ω : Ω) : ℝ :=
  dyadicGaussDiff m (mainLeafVar n M m v) (mainLeafGauss n M m W v) k j ω
lemma mainStepGaussDiff_def {Ω : Type*} (n M m : ℕ) (v : ℕ → ℝ) (W : ℕ → Ω → ℝ) (k j : ℕ)
    (ω : Ω) : mainStepGaussDiff n M m v W k j ω =
      dyadicGaussDiff m (mainLeafVar n M m v) (mainLeafGauss n M m W v) k j ω := by rfl
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
section StepDefs
variable (n M m : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (W : ℕ → Ω → ℝ)
/-- One-step dyadic coupled block sum `Ỹ_{k, j}^m` constructed from `W`. -/
noncomputable def mainStepBlock (k j : ℕ) (ω : Ω) : ℝ := dyadicCoupledSum (P'.prod P) m
  (mainLeafVar n M m v) (mainLeafSource n M m X W v) (mainLeafGauss n M m W v) k j ω
lemma mainStepBlock_def (k j : ℕ) (ω : Ω) : mainStepBlock P' P n M m v X W k j ω =
    dyadicCoupledSum (P'.prod P) m (mainLeafVar n M m v) (mainLeafSource n M m X W v)
      (mainLeafGauss n M m W v) k j ω := by rfl
/-- One-step dyadic conditional quantile difference `T̃_{k, j}^m` constructed from `W`. -/
noncomputable def mainStepDiff (k j : ℕ) (ω : Ω) : ℝ := dyadicCoupledDiff (P'.prod P) m
  (mainLeafVar n M m v) (mainLeafSource n M m X W v) (mainLeafGauss n M m W v) k j ω
lemma mainStepDiff_def (k j : ℕ) (ω : Ω) : mainStepDiff P' P n M m v X W k j ω =
    dyadicCoupledDiff (P'.prod P) m (mainLeafVar n M m v) (mainLeafSource n M m X W v)
      (mainLeafGauss n M m W v) k j ω := by rfl
/-- One-step backward-coupled element `Ỹ_i^m` constructed from `W`. -/
noncomputable def mainStepElem (i : ℕ) (ω : Ω) : ℝ :=
  if hi : ∃ r : Fin (2 ^ m), i ∈ dyadicBlockIdx n M m m r.1 v then
    auxBackwardTuple (P'.prod P) (mainLeafInnerSource n M m X W v hi.choose)
      (mainLeafOrthVar n M m v hi.choose) (mainStepBlock P' P n M m v X W m hi.choose.1)
      (mainLeafOrthGauss n M m v W hi.choose)
      (Classical.choose (mainLeafIdx_surjective_mem hi.choose_spec)) ω else 0
lemma mainStepElem_def (i : ℕ) (ω : Ω) : mainStepElem P' P n M m v X W i ω =
    if hi : ∃ r : Fin (2 ^ m), i ∈ dyadicBlockIdx n M m m r.1 v then
      auxBackwardTuple (P'.prod P) (mainLeafInnerSource n M m X W v hi.choose)
        (mainLeafOrthVar n M m v hi.choose) (mainStepBlock P' P n M m v X W m hi.choose.1)
        (mainLeafOrthGauss n M m v W hi.choose)
        (Classical.choose (mainLeafIdx_surjective_mem hi.choose_spec)) ω else 0 := by rfl
end StepDefs
lemma mainStepElem_eq_zero_of_notMem {n M m i : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hi : ¬ ∃ r : Fin (2 ^ m), i ∈ dyadicBlockIdx n M m m r.1 v) (ω : Ω) :
    mainStepElem P' P n M m v X W i ω = 0 :=
  mainStepElem_def P' P n M m v X W i ω ▸ dite_eq_right_iff.mpr fun hex ↦ absurd hex hi
lemma mainStepElem_mainLeafIdx {n M m : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    {r : Fin (2 ^ m)} (hc : 0 < mainLeafCard n M m v r)
    (s : Fin ((mainLeafCard n M m v r - 1) + 1)) (ω : Ω) :
    mainStepElem P' P n M m v X W (mainLeafIdx n M m v r s) ω = auxBackwardTuple (P'.prod P)
      (mainLeafInnerSource n M m X W v r) (mainLeafOrthVar n M m v r) (mainStepBlock P' P n M m v
      X W m r.1) (mainLeafOrthGauss n M m v W r) s ω := by
  rw [mainStepElem_def]; split_ifs with hex
  · exact congrArg (fun p : (q : Fin (2 ^ m)) × _ ↦ auxBackwardTuple (P'.prod P)
      (mainLeafInnerSource n M m X W v p.1) (mainLeafOrthVar n M m v p.1) (mainStepBlock P' P n
      M m v X W m p.1.1) (mainLeafOrthGauss n M m v W p.1) p.2 ω) (sigma_leaf_ext hc
      hex.choose_spec (Classical.choose_spec (mainLeafIdx_surjective_mem hex.choose_spec)))
  · exact absurd ⟨r, mainLeafIdx_mem hc s⟩ hex
/-- Equation `\eqref{YWmm-sum}`: summing `mainStepElem` over `I_{m, r}^m` yields
`mainStepBlock ... m r.1`. -/
theorem sum_dyadicBlockIdx_mainStepElem_eq_block {n M m : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ}
    {W : ℕ → Ω → ℝ} {r : Fin (2 ^ m)} (hc : 0 < mainLeafCard n M m v r) (ω : Ω) :
    (∑ i ∈ dyadicBlockIdx n M m m r.1 v, mainStepElem P' P n M m v X W i ω) =
      mainStepBlock P' P n M m v X W m r.1 ω := by
  rw [← sum_fin_comp_mainLeafIdx hc]; simp_rw [mainStepElem_mainLeafIdx P' P hc]
  exact auxBackwardTuple_sum (P'.prod P) _ _ _ _ ω
/-- Block-sum expansion for `mainStepBlock P' P n M m v X W k j`. -/
theorem mainStepBlock_eq_sum_elems {n M m k j : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ}
    {W : ℕ → Ω → ℝ} (hv_pos : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r)
    (hc : ∀ r : Fin (2 ^ m), 0 < mainLeafCard n M m v r) (hk : k ≤ m) (hj : j < 2 ^ k) (ω : Ω) :
    mainStepBlock P' P n M m v X W k j ω =
      ∑ i ∈ dyadicBlockIdx n M m k j v, mainStepElem P' P n M m v X W i ω := by
  rw [mainStepBlock_def, dyadicCoupledSum_eq_sum_leaves (P'.prod P) hv_pos _ _ hk hj ω,
    dyadicBlockIdx_eq_biUnion_dyadicTreeIndices v hk hj,
    Finset.sum_biUnion fun _ _ _ _ h ↦ dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne h)]
  exact Finset.sum_congr rfl fun r _ ↦ (sum_dyadicBlockIdx_mainStepElem_eq_block P' P (hc r) ω).symm
lemma measurable_mainStepBlock {n M m k j : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hv : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r)
    (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) (hk : k ≤ m) :
    Measurable (mainStepBlock P' P n M m v X W k j) :=
  measurable_dyadicCoupledSum (P'.prod P) hv _ (measurable_mainLeafGauss v hW) hk j
lemma measurable_mainStepDiff {n M m k j : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hv : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r)
    (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) (hk : k < m) (hj : j < 2 ^ k) :
    Measurable (mainStepDiff P' P n M m v X W k j) :=
  measurable_dyadicCoupledDiff (P'.prod P) hv _ (measurable_mainLeafGauss v hW) hk hj
lemma measurable_mainStepGaussDiff {n M m k j : ℕ} {v : ℕ → ℝ} {W : ℕ → Ω → ℝ}
    (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) :
    Measurable (mainStepGaussDiff n M m v W k j) :=
  measurable_dyadicGaussDiff m (mainLeafVar n M m v) (measurable_mainLeafGauss v hW) k j
lemma measurable_mainStepElem {n M m i : ℕ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hv_pos : ∀ j ∈ blockIndices n M m, 0 < v (j * 2 ^ (M - m)))
    (hv_leaf : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r)
    (hW : ∀ j ∈ blockIndices n M m, Measurable (W j)) :
    Measurable (mainStepElem P' P n M m v X W i) := by
  by_cases hi : ∃ r : Fin (2 ^ m), i ∈ dyadicBlockIdx n M m m r.1 v
  · obtain ⟨r, hr⟩ := hi; have hc := mainLeafCard_pos_of_mem hr
    obtain ⟨s, hs⟩ := mainLeafIdx_surjective_mem hr
    rw [show mainStepElem P' P n M m v X W i = _ from funext fun ω ↦ by
      rw [← hs, mainStepElem_mainLeafIdx P' P hc s ω]]
    exact measurable_auxBackwardTuple (P'.prod P) _ (fun t ↦ auxOrthGaussVar_succ_pos (fun u ↦
      hv_pos _ (mainLeafIdx_mem_blockIndices hc u)) t) (measurable_mainStepBlock P' P hv_leaf hW
      le_rfl) (fun t ↦ measurable_auxOrthGauss _ (fun u ↦ hW _ (mainLeafIdx_mem_blockIndices hc u))
      t.succ) s
  · exact (funext (mainStepElem_eq_zero_of_notMem P' P hi)) ▸ measurable_const
end OneStepCoupling

/-! ### Depth Recursion and Level-`m` Aliases -/

section DepthRecursion
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
section ExplicitParams
variable (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
/-- Levelwise Gaussian elements `W_i^m` indexed by depth `d = M - m` (`\eqref{BC.1}`,
`\eqref{BC.4}`). -/
noncomputable def mainGaussByDepth : ℕ → ℕ → Ω → ℝ
  | 0, i, ω => N i ω
  | d + 1, i, ω => mainStepElem P' P n M (M - d) v X (mainGaussByDepth d) (2 * i) ω
@[simp] lemma mainGaussByDepth_zero (i : ℕ) (ω : Ω) :
    mainGaussByDepth P' P n M v X N 0 i ω = N i ω := by rfl
lemma mainGaussByDepth_succ (d i : ℕ) (ω : Ω) : mainGaussByDepth P' P n M v X N (d + 1) i ω =
    mainStepElem P' P n M (M - d) v X (mainGaussByDepth P' P n M v X N d) (2 * i) ω := by rfl
/-- Coupled elements `Ỹ_i^m` indexed by depth `d = M - m`. -/
noncomputable def mainCoupledByDepth (d i : ℕ) (ω : Ω) : ℝ :=
  mainStepElem P' P n M (M - d) v X (mainGaussByDepth P' P n M v X N d) i ω
lemma mainCoupledByDepth_def (d i : ℕ) (ω : Ω) : mainCoupledByDepth P' P n M v X N d i ω =
    mainStepElem P' P n M (M - d) v X (mainGaussByDepth P' P n M v X N d) i ω := by rfl
/-- Level-`m` Gaussian element `W_i^m` (`m ≤ M`). -/
noncomputable def mainGaussElem (m i : ℕ) (ω : Ω) : ℝ :=
  mainGaussByDepth P' P n M v X N (M - m) i ω
lemma mainGaussElem_def (m i : ℕ) (ω : Ω) :
    mainGaussElem P' P n M v X N m i ω = mainGaussByDepth P' P n M v X N (M - m) i ω := by rfl
/-- Level-`m` coupled element `Ỹ_i^m` (`m ≤ M`). -/
noncomputable def mainCoupledElem (m i : ℕ) (ω : Ω) : ℝ :=
  mainStepElem P' P n M m v X (mainGaussElem P' P n M v X N m) i ω
lemma mainCoupledElem_def (m i : ℕ) (ω : Ω) : mainCoupledElem P' P n M v X N m i ω =
    mainStepElem P' P n M m v X (mainGaussElem P' P n M v X N m) i ω := by rfl
/-- Level-`m` smoothed source element `Y_i^m` on `Ω' × Ω`. -/
noncomputable def mainSmoothedElem (m i : ℕ) (ω'' : Ω' × Ω) : ℝ :=
  mainSourceElem n M m X (mainGaussElem P' P n M v X N m) i ω''
lemma mainSmoothedElem_def (m i : ℕ) (ω'' : Ω' × Ω) : mainSmoothedElem P' P n M v X N m i ω'' =
    mainSourceElem n M m X (mainGaussElem P' P n M v X N m) i ω'' := by rfl
/-- Level-`m` coupled block sum `Ỹ_{k, j}^m`. -/
noncomputable def mainCoupledBlock (m k j : ℕ) (ω : Ω) : ℝ :=
  mainStepBlock P' P n M m v X (mainGaussElem P' P n M v X N m) k j ω
lemma mainCoupledBlock_def (m k j : ℕ) (ω : Ω) : mainCoupledBlock P' P n M v X N m k j ω =
    mainStepBlock P' P n M m v X (mainGaussElem P' P n M v X N m) k j ω := by rfl
/-- Level-`m` conditional quantile difference `T̃_{k, j}^m`. -/
noncomputable def mainCoupledDiff (m k j : ℕ) (ω : Ω) : ℝ :=
  mainStepDiff P' P n M m v X (mainGaussElem P' P n M v X N m) k j ω
lemma mainCoupledDiff_def (m k j : ℕ) (ω : Ω) : mainCoupledDiff P' P n M v X N m k j ω =
    mainStepDiff P' P n M m v X (mainGaussElem P' P n M v X N m) k j ω := by rfl
/-- Level-`m` Gaussian weighted difference `V_{k, j}^m`. -/
noncomputable def mainGaussDiff (m k j : ℕ) (ω : Ω) : ℝ :=
  mainStepGaussDiff n M m v (mainGaussElem P' P n M v X N m) k j ω
lemma mainGaussDiff_def (m k j : ℕ) (ω : Ω) : mainGaussDiff P' P n M v X N m k j ω =
    mainStepGaussDiff n M m v (mainGaussElem P' P n M v X N m) k j ω := by rfl
/-- Level-`m` smoothed source block sum `Y_{k, j}^m` on `Ω' × Ω`. -/
noncomputable def mainSourceBlock (m k j : ℕ) (ω'' : Ω' × Ω) : ℝ :=
  mainSourceBlockSum n M m X (mainGaussElem P' P n M v X N m) v k j ω''
lemma mainSourceBlock_def (m k j : ℕ) (ω'' : Ω' × Ω) : mainSourceBlock P' P n M v X N m k j ω'' =
    mainSourceBlockSum n M m X (mainGaussElem P' P n M v X N m) v k j ω'' := by rfl
/-- Level-`m` Gaussian block sum `W_{k, j}^m`. -/
noncomputable def mainGaussBlock (m k j : ℕ) (ω : Ω) : ℝ :=
  mainGaussBlockSum n M m (mainGaussElem P' P n M v X N m) v k j ω
lemma mainGaussBlock_def (m k j : ℕ) (ω : Ω) : mainGaussBlock P' P n M v X N m k j ω =
    mainGaussBlockSum n M m (mainGaussElem P' P n M v X N m) v k j ω := by rfl
/-- Base equation `\eqref{BC.1}`: `W_i^M = N_i`. -/
@[simp] theorem mainGaussElem_max (i : ℕ) (ω : Ω) :
    mainGaussElem P' P n M v X N M i ω = N i ω := by rw [mainGaussElem_def, Nat.sub_self]; rfl
/-- Root quantile relation `\eqref{CNS-mm01}` for `mainCoupledBlock P' P n M v X N m 0 0`. -/
theorem mainCoupledBlock_zero (m : ℕ) (ω : Ω) :
    mainCoupledBlock P' P n M v X N m 0 0 ω = ((P'.prod P).map (dyadicSourceSum m (mainLeafSource
      n M m X (mainGaussElem P' P n M v X N m) v) 0 0)).quantile (cdf (gaussianReal 0
      (dyadicBlockVar m (mainLeafVar n M m v) 0 0).toNNReal) (dyadicGaussSum m
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) 0 0 ω)) :=
  dyadicCoupledSum_zero (P'.prod P) _ _ _ _ ω
end ExplicitParams
/-- Recursive equation `\eqref{BC.4}`: for `m < M`, `W_i^m = Ỹ_{2 * i}^{m + 1}`. -/
theorem mainGaussElem_of_lt {n M m : ℕ} (hm : m < M) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ)
    (N : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    mainGaussElem P' P n M v X N m i ω = mainCoupledElem P' P n M v X N (m + 1) (2 * i) ω := by
  rw [mainGaussElem_def, show M - m = (M - (m + 1)) + 1 by omega, mainGaussByDepth_succ,
    show M - (M - (m + 1)) = m + 1 by omega, mainCoupledElem_def]; congr 2
/-- Left dyadic linear reconstruction `\eqref{SYST-mm}` for `mainCoupledBlock`. -/
theorem mainCoupledBlock_succ_even {n M m k j : ℕ} (hj : j < 2 ^ k) (v : ℕ → ℝ)
    (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (ω : Ω) :
    mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω = linearReconstructLeft
      (dyadicAlphaLeft m (mainLeafVar n M m v) k j) (dyadicAlphaRight m (mainLeafVar n M m v) k j)
      (mainCoupledBlock P' P n M v X N m k j ω) (mainCoupledDiff P' P n M v X N m k j ω) :=
  dyadicCoupledSum_succ_even _ _ _ _ _ hj ω
/-- Right dyadic linear reconstruction `\eqref{SYST-mm}` for `mainCoupledBlock`. -/
theorem mainCoupledBlock_succ_odd {n M m k j : ℕ} (hj : j < 2 ^ k) (v : ℕ → ℝ)
    (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (ω : Ω) :
    mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω = linearReconstructRight
      (dyadicAlphaLeft m (mainLeafVar n M m v) k j) (dyadicAlphaRight m (mainLeafVar n M m v) k j)
      (mainCoupledBlock P' P n M v X N m k j ω) (mainCoupledDiff P' P n M v X N m k j ω) :=
  dyadicCoupledSum_succ_odd _ _ _ _ _ hj ω
/-- Additivity `Ỹ_{k+1, 2j}^m + Ỹ_{k+1, 2j+1}^m = Ỹ_{k, j}^m` for `mainCoupledBlock`. -/
theorem mainCoupledBlock_children_add {n M m k j : ℕ} {v : ℕ → ℝ}
    (hv : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k < m) (hj : j < 2 ^ k) (ω : Ω) : mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω
      + mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω =
        mainCoupledBlock P' P n M v X N m k j ω :=
  dyadicCoupledSum_children_add (P'.prod P) hv _ _ hk hj ω
/-- Weighted child difference identity recovering `mainCoupledDiff` from `mainCoupledBlock`. -/
theorem mainCoupledBlock_children_weightedDiff {n M m k j : ℕ} {v : ℕ → ℝ}
    (hv : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k < m) (hj : j < 2 ^ k) (ω : Ω) : dyadicAlphaRight m (mainLeafVar n M m v) k j *
      mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω - dyadicAlphaLeft m (mainLeafVar n M m v)
      k j * mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω =
        mainCoupledDiff P' P n M v X N m k j ω :=
  dyadicCoupledSum_children_weightedDiff (P'.prod P) hv _ _ hk hj ω
/-- Equation `\eqref{YYY}`: `Ỹ_{k, j}^m = ∑ i ∈ I_{k, j}^m, Ỹ_i^m` for `k ≤ m`, `j < 2 ^ k`. -/
theorem mainCoupledBlock_eq_sum_elems {n M m k j : ℕ} {v : ℕ → ℝ}
    (hv : ∀ r : Fin (2 ^ m), 0 < mainLeafVar n M m v r)
    (hc : ∀ r : Fin (2 ^ m), 0 < mainLeafCard n M m v r) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k ≤ m) (hj : j < 2 ^ k) (ω : Ω) : mainCoupledBlock P' P n M v X N m k j ω =
      ∑ i ∈ dyadicBlockIdx n M m k j v, mainCoupledElem P' P n M v X N m i ω :=
  mainStepBlock_eq_sum_elems P' P hv hc hk hj ω
end DepthRecursion

/-! ### One-Step Coupling Theorem (`mainStep_cnstr`) -/

section MainStepCnstr
lemma mem_Icc_of_mem_blockIndices {n M m i : ℕ} (hi : i ∈ blockIndices n M m) :
    i * 2 ^ (M - m) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (mem_blockIndices_iff_mul.mp hi)
lemma two_pow_sub_le_of_hyp {n nMin M m : ℕ} {Cmin Cmax : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin) :
    2 ^ (M - m) ≤ n :=
  have : 3 ≤ nMin := Nat.succ_le_of_lt (by exact_mod_cast
    ((le_div_iff₀ hCmin).mpr (by linarith) : (2 : ℝ) ≤ _).trans_lt hnMin : 2 < nMin)
  (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le M m)).trans
    ((Nat.le_mul_of_pos_left _ (by omega)).trans (hM ▸ (blockMaxLevel_bounds (by omega) hn).1))
private lemma iIndepFun_curry {Ω₀ α : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] [Finite α] {κ : α → Type*} [∀ a, Finite (κ a)]
    {𝓧 : (a : α) → κ a → Type*} [∀ a j, MeasurableSpace (𝓧 a j)]
    {X : (a : α) → (j : κ a) → Ω₀ → 𝓧 a j} (mX : ∀ a j, Measurable (X a j))
    (h : iIndepFun (fun (p : (a : α) × κ a) ω ↦ X p.1 p.2 ω) μ) :
    iIndepFun (fun a ω j ↦ X a j ω) μ := by
  let _ := Fintype.ofFinite α; let _ a := Fintype.ofFinite (κ a)
  have _ a j : IsProbabilityMeasure (μ.map (X a j)) :=
    (Measure.isProbabilityMeasure_map_iff (mX a j).aemeasurable).mpr inferInstance
  have hc := (TauCeti.measurePreserving_piCurry fun a j ↦ μ.map (X a j)).hasLaw.comp
    (h.hasLaw_pi fun p ↦ ⟨(mX p.1 p.2).aemeasurable, rfl⟩)
  exact (iIndepFun_iff_hasLaw_pi_pi fun a ↦ (measurePreserving_eval _ a).hasLaw.comp hc).mpr hc
private lemma iIndepFun_finsetSum_of_subset_disjoint {Ω₀ α : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Finite α] {J : Finset ℕ} {Z : ℕ → Ω₀ → ℝ}
    (hZ_ind : iIndepFun (fun i : ↥J ↦ Z i.1) μ) (hZ_meas : ∀ i ∈ J, Measurable (Z i))
    {S : α → Finset ℕ} (hsub : ∀ a, S a ⊆ J) (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun a ω ↦ ∑ i ∈ S a, Z i ω) μ := by
  have hinj : Function.Injective (fun p : (a : α) × ↥(S a) ↦ (⟨p.2.1, hsub p.1 p.2.2⟩ : ↥J)) :=
    fun ⟨_, _, hi₁⟩ ⟨_, _, hi₂⟩ e ↦ by
      obtain rfl : _ = _ := congrArg Subtype.val e
      obtain rfl : _ = _ := by_contra fun h ↦ Finset.disjoint_left.mp (hdisj h) hi₁ hi₂; rfl
  simpa only [comp_def, show (fun (a : α) ω ↦ ∑ j : ↥(S a), Z j.1 ω) = fun a ω ↦ ∑ i ∈ S a, Z i ω
    from funext₂ fun a ω ↦ Finset.sum_coe_sort (S a) (Z · ω)] using (iIndepFun_curry (fun a j ↦
    hZ_meas j.1 (hsub a j.2)) (hZ_ind.precomp hinj)).comp (fun (a : α) (u : ↥(S a) → ℝ) ↦
      ∑ j : ↥(S a), u j) fun _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
private def piProdEquivProdPi {ι : Type*} (α β : ι → Type*) [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] : (∀ i, α i × β i) ≃ᵐ (∀ i, α i) × (∀ i, β i) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2); invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl; right_inv _ := Prod.ext rfl rfl
  measurable_toFun := (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply
    i)).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
private lemma measurePreserving_piProdEquivProdPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] (μ₁ : ∀ i, Measure (α i))
    (μ₂ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ i, IsProbabilityMeasure (μ₂ i)] : MeasurePreserving (piProdEquivProdPi α β)
      (Measure.pi fun i ↦ (μ₁ i).prod (μ₂ i)) ((Measure.pi μ₁).prod (Measure.pi μ₂)) := by
  refine ⟨(piProdEquivProdPi α β).measurable, ext_of_generate_finite _ (generateFrom_eq_prod
    generateFrom_pi generateFrom_pi (.pi fun _ ↦ isCountablySpanning_measurableSet)
    (.pi fun _ ↦ isCountablySpanning_measurableSet)).symm (isPiSystem_pi.prod isPiSystem_pi) ?_
    (by simp)⟩
  rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  rw [Measure.map_apply (piProdEquivProdPi α β).measurable ((MeasurableSet.univ_pi fun i ↦ hA i
    (mem_univ i)).prod (.univ_pi fun i ↦ hB i (mem_univ i))), show (piProdEquivProdPi α β) ⁻¹'
    (univ.pi A ×ˢ univ.pi B) = univ.pi fun i ↦ A i ×ˢ B i by ext f; simp [piProdEquivProdPi,
    forall_and], Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)
private lemma indepFun_of_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν] {X : Ω → α} {Y : Ω → β}
    (h : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) : IndepFun X Y P :=
  (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.hasLaw.comp h)
    (measurePreserving_snd.hasLaw.comp h)).mpr h
/-- Marginal law of a smoothed product source element `mainSourceElem n M m X W i` under
`P'.prod P`. -/
theorem hasLaw_mainSourceElem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n M m i : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hX : i ∈ blockOddIndices n M m → Measurable (X (i * 2 ^ (M - m))))
    (hW : i ∉ blockOddIndices n M m → Measurable (W i)) : HasLaw (mainSourceElem n M m X W i)
      (if i ∈ blockOddIndices n M m then P'.map (X (i * 2 ^ (M - m))) else P.map (W i))
      (P'.prod P) := by
  by_cases hi : i ∈ blockOddIndices n M m <;> simp only [hi, ↓reduceIte]
  · exact (funext (mainSourceElem_of_mem_odd hi)) ▸ HasLaw.comp ⟨(hX hi).aemeasurable, rfl⟩
      measurePreserving_fst.hasLaw
  · exact (funext (mainSourceElem_of_notMem_odd hi)) ▸ HasLaw.comp ⟨(hW hi).aemeasurable, rfl⟩
      measurePreserving_snd.hasLaw
/-- Mutual independence of `mainSourceElem n M m X W i` over `i ∈ J_m` under `P'.prod P`. -/
theorem mainSourceElem_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n M m : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hW_indep : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hW_meas : ∀ i ∈ blockIndices n M m, Measurable (W i)) :
    iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainSourceElem n M m X W i.1) (P'.prod P) := by
  classical
  let J := blockIndices n M m; let p (i : ↥J) := i.1 ∈ blockOddIndices n M m
  let μ (i : ↥J) := if p i then P'.map (X (i.1 * 2 ^ (M - m))) else P.map (W i.1)
  have _ i : IsProbabilityMeasure (μ i) := by
    by_cases hi : p i <;> simp only [μ, hi, ↓reduceIte] <;> exact
      (Measure.isProbabilityMeasure_map_iff (by first
        | exact (hX_meas _ (mem_Icc_of_mem_blockIndices i.2)).aemeasurable
        | exact (hW_meas _ i.2).aemeasurable)).mpr inferInstance
  have hmX (i : {i : ↥J // p i}) := hX_meas _ (mem_Icc_of_mem_blockIndices i.1.2)
  have hmW (i : {i : ↥J // ¬ p i}) := hW_meas _ i.1.2
  let fX ω' (i : {i : ↥J // p i}) := X (i.1.1 * 2 ^ (M - m)) ω'
  let fW ω (i : {i : ↥J // ¬ p i}) := W i.1.1 ω
  have hfX : Measurable fX := measurable_pi_iff.mpr hmX
  have hfW : Measurable fW := measurable_pi_iff.mpr hmW
  have h_pi := (measurePreserving_piEquivPiSubtypeProd μ p).symm.hasLaw.comp
    (⟨(hfX.prodMap hfW).aemeasurable, by
      rw [← Measure.map_prod_map _ _ hfX hfW, ((hX_indep.precomp (g := fun i : {i : ↥J // p i} ↦
        (⟨i.1.1 * 2 ^ (M - m), mem_Icc_of_mem_blockIndices i.1.2⟩ : ↥(Finset.Icc 1 n))) fun _ _ h ↦
        Subtype.ext (Subtype.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _)
        (congrArg Subtype.val h)))).hasLaw_pi (μ := fun i ↦ μ i.1) fun i ↦
        ⟨(hmX i).aemeasurable, by simp [μ, i.2]⟩).map_eq, ((hW_indep.precomp (g := Subtype.val)
        fun _ _ h ↦ Subtype.ext h).hasLaw_pi (μ := fun i ↦ μ i.1) fun i ↦
        ⟨(hmW i).aemeasurable, by simp [μ, i.2]⟩).map_eq]⟩ : HasLaw (Prod.map fX fW) _ (P'.prod P))
  rw [show ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥J ↦ ℝ) p).symm ∘ Prod.map fX fW) =
      fun ω'' (i : ↥J) ↦ mainSourceElem n M m X W i.1 ω'' from funext₂ fun ω'' i ↦ by
    by_cases hi : p i <;> simp [p, hi, fX, fW]] at h_pi
  exact (iIndepFun_iff_hasLaw_pi_pi fun i ↦ (measurePreserving_eval μ i).hasLaw.comp h_pi).mpr h_pi
lemma measurable_mainLeafSource {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n M m : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ} (v : ℕ → ℝ) (hX : ∀ k ∈ Finset.Icc 1 n,
      Measurable (X k)) (hW : ∀ i ∈ blockIndices n M m, Measurable (W i)) (r : Fin (2 ^ m)) :
    Measurable (mainLeafSource n M m X W v r) := Finset.measurable_sum _ fun _ hi ↦
  let h := dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi
  measurable_mainSourceElem (fun _ ↦ hX _ (mem_Icc_of_mem_blockIndices h)) fun _ ↦ hW _ h
lemma mainLeafSource_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n M m : ℕ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ} (v : ℕ → ℝ)
    (hX_i : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_m : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hW_i : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hW_m : ∀ i ∈ blockIndices n M m, Measurable (W i)) :
    iIndepFun (fun r : Fin (2 ^ m) ↦ mainLeafSource n M m X W v r) (P'.prod P) :=
  iIndepFun_finsetSum_of_subset_disjoint (mainSourceElem_iIndepFun hX_i hX_m hW_i hW_m)
    (fun _ hi ↦ measurable_mainSourceElem (fun _ ↦ hX_m _ (mem_Icc_of_mem_blockIndices hi))
      fun _ ↦ hW_m _ hi) (fun r ↦ dyadicBlockIdx_subset_blockIndices n M m m r.1 v)
    fun _ _ h ↦ dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne h)
lemma mainLeafGauss_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n M m : ℕ} {W : ℕ → Ω → ℝ} (v : ℕ → ℝ)
    (hW_i : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hW_m : ∀ i ∈ blockIndices n M m, Measurable (W i)) :
    iIndepFun (fun r : Fin (2 ^ m) ↦ mainLeafGauss n M m W v r) P :=
  iIndepFun_finsetSum_of_subset_disjoint hW_i hW_m (fun r ↦
    dyadicBlockIdx_subset_blockIndices n M m m r.1 v) fun _ _ h ↦
    dyadicBlockIdx_disjoint v (Fin.val_ne_of_ne h)
private lemma mainLeafInnerGauss_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n M m : ℕ} {v : ℕ → ℝ} {W : ℕ → Ω → ℝ} {q : Fin (2 ^ m)}
    (hc : 0 < mainLeafCard n M m v q) (hWi : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hWm : ∀ i ∈ blockIndices n M m, Measurable (W i)) (hWl : ∀ i ∈ blockIndices n M m,
      HasLaw (W i) (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) :
    iIndepFun (mainLeafInnerGauss n M m W v q) P ∧ (∀ s, Measurable (mainLeafInnerGauss n M m W v
      q s)) ∧ (∀ s, HasLaw (mainLeafInnerGauss n M m W v q s) (gaussianReal 0 (mainLeafInnerVar n M
      m v q s).toNNReal) P) :=
  ⟨hWi.precomp (g := fun s ↦ (⟨mainLeafIdx n M m v q s, mainLeafIdx_mem_blockIndices hc s⟩ :
    ↥(blockIndices n M m))) (fun _ _ h ↦ mainLeafIdx_injective hc (congrArg Subtype.val h)),
    fun s ↦ hWm _ (mainLeafIdx_mem_blockIndices hc s),
    fun s ↦ hWl _ (mainLeafIdx_mem_blockIndices hc s)⟩
lemma hasLaw_mainLeafGauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n M m : ℕ} {v : ℕ → ℝ} {W : ℕ → Ω → ℝ} {r : Fin (2 ^ m)}
    (hc : 0 < mainLeafCard n M m v r) (hv : ∀ i ∈ blockIndices n M m, 0 < v (i * 2 ^ (M - m)))
    (hW_i : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hW_m : ∀ i ∈ blockIndices n M m, Measurable (W i)) (hW_l : ∀ i ∈ blockIndices n M m,
      HasLaw (W i) (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) :
    HasLaw (mainLeafGauss n M m W v r) (gaussianReal 0 (mainLeafVar n M m v r).toNNReal) P := by
  obtain ⟨hi, hm, hl⟩ := mainLeafInnerGauss_spec hc hW_i hW_m hW_l
  exact (funext (sum_mainLeafInnerGauss hc)) ▸ (sum_mainLeafInnerVar hc) ▸ hasLaw_sum_gaussian
    (v := mainLeafInnerVar n M m v r) (fun s ↦ hv _ (mainLeafIdx_mem_blockIndices hc s)) hi hm hl
private noncomputable def leafSigmaEquiv {n M m : ℕ} {v : ℕ → ℝ} (hnm : 2 ^ (M - m) ≤ n)
    (hv : ∀ i ∈ blockIndices n M m, 0 ≤ v (i * 2 ^ (M - m)))
    (hc : ∀ r : Fin (2 ^ m), 0 < mainLeafCard n M m v r) :
    ((r : Fin (2 ^ m)) × Fin ((mainLeafCard n M m v r - 1) + 1)) ≃ ↥(blockIndices n M m) :=
  let ex (i : ↥(blockIndices n M m)) : ∃ r : Fin (2 ^ m), i.1 ∈ dyadicBlockIdx n M m m r.1 v :=
    let ⟨r, hr, hm⟩ := Finset.mem_biUnion.mp ((biUnion_dyadicBlockIdx m hnm hv).symm ▸ i.2 :
      i.1 ∈ (Finset.range (2 ^ m)).biUnion fun j ↦ dyadicBlockIdx n M m m j v)
    ⟨⟨r, Finset.mem_range.mp hr⟩, hm⟩
  { toFun := fun p ↦ ⟨mainLeafIdx n M m v p.1 p.2, mainLeafIdx_mem_blockIndices (hc p.1) p.2⟩
    invFun := fun i ↦ ⟨(ex i).choose, (mainLeafIdx_surjective_mem (ex i).choose_spec).choose⟩
    left_inv := fun ⟨r, _⟩ ↦ sigma_leaf_ext (hc r) (ex _).choose_spec
      (Classical.choose_spec (mainLeafIdx_surjective_mem (ex _).choose_spec))
    right_inv := fun i ↦ Subtype.ext (Classical.choose_spec
      (mainLeafIdx_surjective_mem (ex i).choose_spec)) }
private noncomputable def mainLeafPairMap (n M m : ℕ) (v : ℕ → ℝ) (q : Fin (2 ^ m))
    (u : Fin ((mainLeafCard n M m v q - 1) + 1) → ℝ) :
    ℝ × (Fin (mainLeafCard n M m v q - 1) → ℝ) :=
  (∑ s, u s, fun t ↦ auxPrefixVar (mainLeafInnerVar n M m v q) t.succ * u t.succ -
    mainLeafInnerVar n M m v q t.succ * ∑ j, if j.1 < t.succ.1 then u j else 0)
private lemma measurable_mainLeafPairMap (n M m : ℕ) (v : ℕ → ℝ) (q : Fin (2 ^ m)) :
    Measurable (mainLeafPairMap n M m v q) := (Finset.measurable_sum _ fun s _ ↦
  measurable_pi_apply s).prodMk (Measurable.of_eval fun t ↦ (measurable_const.mul
  (measurable_pi_apply t.succ)).sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ by
  split_ifs <;> [exact measurable_pi_apply j; exact measurable_const])))
private lemma mainLeafPairMap_apply_innerGauss {Ω : Type*} {n M m : ℕ} {v : ℕ → ℝ}
    {W : ℕ → Ω → ℝ} {q : Fin (2 ^ m)} (hc : 0 < mainLeafCard n M m v q) (ω : Ω) :
    mainLeafPairMap n M m v q (fun s ↦ mainLeafInnerGauss n M m W v q s ω) =
      (mainLeafGauss n M m W v q ω, fun t ↦ mainLeafOrthGauss n M m v W q t ω) :=
  Prod.ext (sum_mainLeafInnerGauss hc ω) (funext fun t ↦ by
    dsimp only [mainLeafPairMap]; rw [mainLeafOrthGauss_def, auxOrthGauss_def])
/-- One-step soundness and independence theorem for Section 5.2.3: given level-`m` independent
centered Gaussians `W` with variances `v (i * 2 ^ (M - m))`, the one-step coupled elements
`mainStepElem P' P n M m v X W` are measurable, mutually independent on `blockIndices n M m`,
match the smoothed source marginals `Y_i^m` (and explicitly `X_{i * 2 ^ (M - m)}` on `J_m^1`,
Gaussian on `J_m^2`), and depend Borel-measurably on `W|_{J_m}`. -/
theorem mainStep_cnstr {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M m : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {W : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
    (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin) (hm : m ≤ M)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hW_meas : ∀ i ∈ blockIndices n M m, Measurable (W i))
    (hW_indep : iIndepFun (fun i : ↥(blockIndices n M m) ↦ W i.1) P)
    (hW_law : ∀ i ∈ blockIndices n M m,
      HasLaw (W i) (gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) :
    (∀ i ∈ blockIndices n M m, Measurable (mainStepElem P' P n M m v X W i)) ∧
      iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainStepElem P' P n M m v X W i.1) P ∧
      (∀ i ∈ blockIndices n M m, HasLaw (mainStepElem P' P n M m v X W i)
        ((P'.prod P).map (mainSourceElem n M m X W i)) P ∧
        HasLaw (mainStepElem P' P n M m v X W i) (if i ∈ blockOddIndices n M m then
          P'.map (X (i * 2 ^ (M - m))) else gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P) ∧
      ∃ Φ : (↥(blockIndices n M m) → ℝ) → (↥(blockIndices n M m) → ℝ), Measurable Φ ∧
        ∀ (ω : Ω) (i : ↥(blockIndices n M m)),
          mainStepElem P' P n M m v X W i.1 ω = Φ (fun j ↦ W j.1 ω) i := by
  have hvl' i (hi : i ∈ blockIndices n M m) := hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hv_pos i (hi : i ∈ blockIndices n M m) : 0 < v (i * 2 ^ (M - m)) :=
    (by positivity : 0 < r ^ 2 * Cmin).trans_le (hvl' i hi)
  have hvu' i (hi : i ∈ blockIndices n M m) := hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hv_leaf (q : Fin (2 ^ m)) : 0 < mainLeafVar n M m v q :=
    blockVarSum_pos hCmin hC hr hnMin hn hM hm le_rfl q.2 hvl' hvu'
  have hc (q : Fin (2 ^ m)) : 0 < mainLeafCard n M m v q := Nat.lt_of_lt_of_le (by norm_num)
    (prop_IMKJ hCmin hC hr hnMin hn hM hm le_rfl q.2 hvl' hvu')
  have hstep_meas i (_ : i ∈ blockIndices n M m) :=
    measurable_mainStepElem P' P (X := X) hv_pos hv_leaf hW_meas (i := i)
  have hLS_ind := mainLeafSource_iIndepFun v hX_indep hX_meas hW_indep hW_meas
  have hLS_meas := measurable_mainLeafSource (X := X) (W := W) v hX_meas hW_meas
  have hLG_law q := hasLaw_mainLeafGauss (hc q) hv_pos hW_indep hW_meas hW_law
  have hinner q := mainLeafInnerGauss_spec (hc q) hW_indep hW_meas hW_law
  let Z q ω t := mainLeafOrthGauss n M m v W q t ω
  let γ₂ q := Measure.pi fun t ↦ gaussianReal 0 (mainLeafOrthVar n M m v q t).toNNReal
  let ν₁ q := (P'.prod P).map (mainLeafSource n M m X W v q)
  have _ q : IsProbabilityMeasure (ν₁ q) :=
    (Measure.isProbabilityMeasure_map_iff (hLS_meas q).aemeasurable).mpr inferInstance
  let e_sig := leafSigmaEquiv (two_pow_sub_le_of_hyp (m := m) hCmin hC hnMin hn hM)
    (fun i hi ↦ (hv_pos i hi).le) hc
  let idx q s : ↥(blockIndices n M m) :=
    ⟨mainLeafIdx n M m v q s, mainLeafIdx_mem_blockIndices (hc q) s⟩
  have h_prod_SW_Z : HasLaw (fun ω ↦ (fun q ↦ mainLeafGauss n M m W v q ω, fun q ↦ Z q ω))
      ((Measure.pi fun q ↦ gaussianReal 0 (mainLeafVar n M m v q).toNNReal).prod (Measure.pi γ₂))
      P := (measurePreserving_piProdEquivProdPi _ γ₂).hasLaw.comp (iIndepFun.hasLaw_pi (fun q ↦ by
    obtain ⟨hq_i, hq_m, hq_l⟩ := hinner q; have hq_iv s := hv_pos _ (idx q s).2
    exact ((show (fun ω ↦ ∑ s, mainLeafInnerGauss n M m W v q s ω) = mainLeafGauss n M m W v q
      from funext (sum_mainLeafInnerGauss (hc q))) ▸ indepFun_sum_auxOrthGauss hq_iv hq_i hq_m
      hq_l).hasLaw_prod (hLG_law q) ((iIndepFun_auxOrthGauss hq_iv hq_i hq_m hq_l).hasLaw_pi
      fun t ↦ hasLaw_auxOrthGauss hq_iv hq_i hq_m hq_l t))
    ((funext₂ fun q ω ↦ mainLeafPairMap_apply_innerGauss (hc q) ω) ▸ (iIndepFun_curry
      (fun q s ↦ (hinner q).2.1 s) (hW_indep.precomp e_sig.injective)).comp _
      (measurable_mainLeafPairMap n M m v)))
  obtain ⟨_, h_blk_law, Φ_dyad, hΦ_dyad_meas, hΦ_dyad_eq⟩ := dyadicCoupledSum_leaves_spec hLS_ind
    hLS_meas (mainLeafGauss_iIndepFun v hW_indep hW_meas) (measurable_mainLeafGauss v hW_meas)
    hv_leaf hLG_law
  have h_joint_pi : HasLaw (fun ω q ↦ (mainStepBlock P' P n M m v X W m q.1 ω, Z q ω))
      (Measure.pi fun q ↦ (ν₁ q).prod (γ₂ q)) P :=
    (measurePreserving_piProdEquivProdPi ν₁ γ₂).symm.hasLaw.comp ((((funext₂ fun ω q ↦
      (hΦ_dyad_eq ω q).symm) ▸ (indepFun_of_hasLaw_prod h_prod_SW_Z).comp hΦ_dyad_meas
      measurable_id) : IndepFun (fun ω (q : Fin (2 ^ m)) ↦ mainStepBlock P' P n M m v X W m q.1
      ω) (fun ω q ↦ Z q ω) P).hasLaw_prod ((dyadicCoupledSum_iIndepFun hLS_ind hLS_meas
      (mainLeafGauss_iIndepFun v hW_indep hW_meas) (measurable_mainLeafGauss v hW_meas) hv_leaf
      hLG_law le_rfl).hasLaw_pi h_blk_law) (measurePreserving_snd.hasLaw.comp h_prod_SW_Z))
  let g q s ω := mainStepElem P' P n M m v X W (idx q s).1 ω
  have h_aux q : iIndepFun (g q) P ∧ (∀ s, HasLaw (g q s) ((P'.prod P).map (mainSourceElem n M m X
      W (idx q s).1)) P) ∧ ∃ Ψ : ℝ × (Fin (mainLeafCard n M m v q - 1) → ℝ) → Fin ((mainLeafCard
      n M m v q - 1) + 1) → ℝ, Measurable Ψ ∧ ∀ ω s, g q s ω = Ψ (mainStepBlock P' P n M m v X W
      m q.1 ω, Z q ω) s := by
    obtain ⟨hq_i, hq_m, hq_l⟩ := hinner q; have hq_iv s := hv_pos _ (idx q s).2
    have heq : auxBackwardTuple (P'.prod P) (mainLeafInnerSource n M m X W v q) (mainLeafOrthVar n
      M m v q) (mainStepBlock P' P n M m v X W m q.1) (mainLeafOrthGauss n M m v W q) = g q :=
      funext₂ fun s ω ↦ (mainStepElem_mainLeafIdx P' P (hc q) s ω).symm
    have hL := lemma_AUX_CNSTR (ξ := mainLeafInnerSource n M m X W v q) (w := mainLeafOrthVar n M m
      v q) (Stilde := mainStepBlock P' P n M m v X W m q.1) (ζ := mainLeafOrthGauss n M m v W q)
      ((mainSourceElem_iIndepFun hX_indep hX_meas hW_indep hW_meas).precomp (g := idx q) fun _ _ e ↦
        mainLeafIdx_injective (hc q) (congrArg Subtype.val e)) (fun s ↦ measurable_mainSourceElem
        (fun _ ↦ hX_meas _ (mem_Icc_of_mem_blockIndices (idx q s).2)) fun _ ↦ hW_meas _
        (idx q s).2) (fun t ↦ auxOrthGaussVar_succ_pos hq_iv t) (iIndepFun_auxOrthGauss hq_iv hq_i
      hq_m hq_l) (fun t ↦ measurable_auxOrthGauss _ hq_m t.succ) (fun t ↦ hasLaw_auxOrthGauss
      hq_iv hq_i hq_m hq_l t) ((show (fun ω'' ↦ ∑ s, mainLeafInnerSource n M m X W v q s ω'') =
      mainLeafSource n M m X W v q from funext (sum_mainLeafInnerSource (hc q))).symm ▸ h_blk_law q)
      (indepFun_of_hasLaw_prod ((measurePreserving_eval _ q).hasLaw.comp h_joint_pi))
    rw [heq] at hL; exact ⟨hL.1, hL.2.1, hL.2.2.2⟩
  choose Ψ_leaf hΨ_leaf_meas hΨ_leaf_eq using fun q ↦ (h_aux q).2.2
  have he_sym (j : ↥(blockIndices n M m)) : (idx (e_sig.symm j).1 (e_sig.symm j).2).1 = j.1 :=
    congrArg Subtype.val (e_sig.apply_symm_apply j)
  have h_all_indep : iIndepFun (fun i : ↥(blockIndices n M m) ↦ mainStepElem P' P n M m v X W i.1)
      P := (funext₂ fun i ω ↦ congrArg (mainStepElem P' P n M m v X W · ω) (he_sym i)) ▸
    (iIndepFun_uncurry (fun q s ↦ hstep_meas _ (idx q s).2) ((funext₂ fun q ω ↦ funext fun s ↦
      (hΨ_leaf_eq q ω s).symm) ▸ ((iIndepFun_iff_hasLaw_pi_pi fun q ↦
      (measurePreserving_eval _ q).hasLaw.comp h_joint_pi).mpr h_joint_pi).comp Ψ_leaf
      hΨ_leaf_meas) fun q ↦ (h_aux q).1).precomp e_sig.symm.injective
  have h_all_law i (hi : i ∈ blockIndices n M m) : HasLaw (mainStepElem P' P n M m v X W i)
      ((P'.prod P).map (mainSourceElem n M m X W i)) P ∧ HasLaw (mainStepElem P' P n M m v X W i)
      (if i ∈ blockOddIndices n M m then P'.map (X (i * 2 ^ (M - m))) else
        gaussianReal 0 (v (i * 2 ^ (M - m))).toNNReal) P := by
    have hl1 : HasLaw (mainStepElem P' P n M m v X W i) ((P'.prod P).map (mainSourceElem n M m X W
        i)) P := by simpa only [g, he_sym ⟨i, hi⟩] using
      (h_aux (e_sig.symm ⟨i, hi⟩).1).2.1 (e_sig.symm ⟨i, hi⟩).2
    have hl2 := (hasLaw_mainSourceElem (fun _ ↦ hX_meas _ (mem_Icc_of_mem_blockIndices hi))
      (fun _ ↦ hW_meas _ hi) : HasLaw (mainSourceElem n M m X W i) _ (P'.prod P)).map_eq
    refine ⟨hl1, ⟨hl1.aemeasurable, hl1.map_eq.trans ?_⟩⟩
    by_cases hodd : i ∈ blockOddIndices n M m <;>
      [simpa [hodd] using hl2; simpa [hodd, (hW_law i hi).map_eq] using hl2]
  let leafPair (w : ↥(blockIndices n M m) → ℝ) q := mainLeafPairMap n M m v q fun s ↦ w (idx q s)
  have hleafPair_meas q : Measurable (fun w ↦ leafPair w q) :=
    (measurable_mainLeafPairMap n M m v q).comp (Measurable.of_eval fun s ↦ measurable_pi_apply _)
  let Φ (w : ↥(blockIndices n M m) → ℝ) i : ℝ := let p := e_sig.symm i
    Ψ_leaf p.1 (Φ_dyad (fun q ↦ (leafPair w q).1) p.1, (leafPair w p.1).2) p.2
  refine ⟨hstep_meas, h_all_indep, h_all_law, Φ, Measurable.of_eval fun i ↦ (measurable_pi_apply
    _).comp ((hΨ_leaf_meas _).comp (((measurable_pi_apply _).comp (hΦ_dyad_meas.comp
    (Measurable.of_eval fun q ↦ measurable_fst.comp (hleafPair_meas q)))).prodMk
    (measurable_snd.comp (hleafPair_meas _)))), fun ω i ↦ ?_⟩
  let p := e_sig.symm i; have hL q := mainLeafPairMap_apply_innerGauss (W := W) (hc q) ω
  have hΨ := hΨ_leaf_eq p.1 ω p.2; dsimp only [g] at hΨ; rw [← he_sym i]; dsimp only [Φ]
  rw [hΨ, show (leafPair (fun j ↦ W j.1 ω) p.1).2 = Z p.1 ω from congrArg Prod.snd (hL p.1),
    show (fun q ↦ (leafPair (fun j ↦ W j.1 ω) q).1) = fun q ↦ mainLeafGauss n M m W v q ω from
      funext fun q ↦ congrArg Prod.fst (hL q), ← hΦ_dyad_eq ω p.1, mainStepBlock_def]
end MainStepCnstr
end Papers.arxiv_2412_15043
