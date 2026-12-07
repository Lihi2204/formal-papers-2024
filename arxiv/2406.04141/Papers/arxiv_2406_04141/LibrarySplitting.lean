module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Sokolovskii, Parv Agarwal, Luis
   Alberto Croquevielle, Zijian Zhou, Thomas Heinis, "Coding Over Coupon Collector Channels for
   Combinatorial Motif-Based DNA Storage", arXiv:2406.04141 (v3),
   https://arxiv.org/abs/2406.04141v3, DOI: https://doi.org/10.1109/TCOMM.2024.3506938. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04141.DecodersAndSCLDPC

import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Library-Splitting Channel and Binomial-Averaged Capacity

Formalizes the Section 4.4 (`coupon.tex:831-852`) library-splitting channel model and capacity
theorem over `SplitSymbol a n_tilde k_tilde`:
- Compatibility predicate `SplitCompatible`, read-to-group projection `splitGroups`, per-group
  observed motif sets `splitGroupMotifs` and counts `splitGroupUniqueCount`.
- Uniform-over-compatible-sequences discrete memoryless channel `splitChannel`.
- Channel symmetry (`isSymmetricChannel_splitChannel`) via the output block partition induced by
  `(splitGroups y, splitGroupUniqueCount y)` and `isSymmetricBlock_of_twoValued`.
- Exact uniform mutual information (`channelMutualInfo_uniformFintype_splitChannel`), capacity
  (`infoCapacity_splitChannel`), and single-group specialization (`splitChannelCapacity_one`).

## Main declarations

- `Papers.arxiv_2406_04141.SplitCompatible`, `Papers.arxiv_2406_04141.splitGroups`,
  `Papers.arxiv_2406_04141.splitGroupMotifs`, `Papers.arxiv_2406_04141.splitGroupUniqueCount`,
  `Papers.arxiv_2406_04141.splitCompatible_iff_subset`.
- `Papers.arxiv_2406_04141.nonempty_splitSymbol`, `Papers.arxiv_2406_04141.splitChannel`,
  `Papers.arxiv_2406_04141.isSymmetricChannel_splitChannel`,
  `Papers.arxiv_2406_04141.channelMutualInfo_uniformFintype_splitChannel`,
  `Papers.arxiv_2406_04141.infoCapacity_splitChannel`,
  `Papers.arxiv_2406_04141.splitChannelCapacity_one`.
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2406_04141

section LibrarySplittingChannel

/-- Compatibility between a library-splitting symbol `x : SplitSymbol a n_tilde k_tilde` and an
`R`-read output sequence `y : ReadSequence (Fin a × Fin n_tilde) R`: every read `(g_i, m_i)`
belongs to the selected `k_tilde`-subset `(x g_i).1` of group `g_i` (Section 4.4). -/
@[expose] def SplitCompatible {a n_tilde k_tilde R : ℕ} (x : SplitSymbol a n_tilde k_tilde)
    (y : ReadSequence (Fin a × Fin n_tilde) R) : Prop :=
  ∀ i : Fin R, (y i).2 ∈ (x (y i).1).1

/-- Definitional unfolding of `SplitCompatible`. -/
lemma splitCompatible_def {a n_tilde k_tilde R : ℕ} (x : SplitSymbol a n_tilde k_tilde)
    (y : ReadSequence (Fin a × Fin n_tilde) R) :
    SplitCompatible x y = ∀ i : Fin R, (y i).2 ∈ (x (y i).1).1 := by rfl

instance instDecidableSplitCompatible {a n_tilde k_tilde R : ℕ}
    (x : SplitSymbol a n_tilde k_tilde) (y : ReadSequence (Fin a × Fin n_tilde) R) :
    Decidable (SplitCompatible x y) :=
  Fintype.decidableForallFintype

/-- Group-index sequence `i ↦ (y i).1` of the `R` reads in `y`. -/
def splitGroups {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R) : Fin R → Fin a :=
  fun i ↦ (y i).1

/-- Definitional unfolding of `splitGroups`. -/
lemma splitGroups_def {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R) :
    splitGroups y = fun i ↦ (y i).1 := by rfl

/-- Distinct motifs observed in group `j : Fin a` across the `R` reads of `y`. -/
def splitGroupMotifs {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R)
    (j : Fin a) : Finset (Fin n_tilde) :=
  (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j).image fun i ↦ (y i).2

/-- Definitional unfolding of `splitGroupMotifs`. -/
lemma splitGroupMotifs_def {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R)
    (j : Fin a) : splitGroupMotifs y j =
      (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j).image fun i ↦ (y i).2 := by rfl

/-- Number of distinct motifs observed in group `j : Fin a` in `y`. -/
def splitGroupUniqueCount {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R)
    (j : Fin a) : ℕ :=
  (splitGroupMotifs y j).card

/-- Definitional unfolding of `splitGroupUniqueCount`. -/
lemma splitGroupUniqueCount_def {a n_tilde R : ℕ} (y : ReadSequence (Fin a × Fin n_tilde) R)
    (j : Fin a) : splitGroupUniqueCount y j = (splitGroupMotifs y j).card := by rfl

/-- Equivalence `SplitCompatible x y ↔ ∀ j : Fin a, splitGroupMotifs y j ⊆ (x j).1`. -/
@[simp]
theorem splitCompatible_iff_subset {a n_tilde k_tilde R : ℕ}
    (x : SplitSymbol a n_tilde k_tilde) (y : ReadSequence (Fin a × Fin n_tilde) R) :
    SplitCompatible x y ↔ ∀ j : Fin a, splitGroupMotifs y j ⊆ (x j).1 := by
  simp only [splitCompatible_def, splitGroupMotifs_def, Finset.image_subset_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h j i hij ↦ hij ▸ h i, fun h i ↦ h (y i).1 i rfl⟩

/-- Nonemptiness of `SplitSymbol a n_tilde k_tilde` whenever `k_tilde ≤ n_tilde`. -/
theorem nonempty_splitSymbol (a n_tilde k_tilde : ℕ) (hkn : k_tilde ≤ n_tilde) :
    Nonempty (SplitSymbol a n_tilde k_tilde) :=
  ⟨fun _ ↦ Classical.choice (nonempty_combinatorialSymbol (Fin n_tilde) (by simpa using hkn))⟩

private lemma card_splitCompatibleOutputs {a n_tilde k_tilde R : ℕ}
    (x : SplitSymbol a n_tilde k_tilde) :
    #{y : ReadSequence (Fin a × Fin n_tilde) R | SplitCompatible x y} = (a * k_tilde) ^ R := by
  have hbij : #{y : ReadSequence (Fin a × Fin n_tilde) R | SplitCompatible x y} =
      Fintype.card (Fin R → Σ j : Fin a, (x j).1) :=
    Finset.card_bij (fun y hy i ↦ ⟨(y i).1, ⟨(y i).2, (Finset.mem_filter.1 hy).2 i⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦ funext fun i ↦ Prod.ext (congrArg Sigma.fst (congrFun hEq i))
        (congrArg (fun p : Σ j : Fin a, (x j).1 ↦ (p.2.1 : Fin n_tilde)) (congrFun hEq i)))
      (fun g _ ↦ ⟨fun i ↦ ((g i).1, (g i).2.1),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i ↦ (g i).2.2⟩,
        funext fun i ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))⟩)
  rw [hbij, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin]
  simp_rw [Fintype.card_coe, fun j ↦ (x j).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Row-sum normalization for `splitChannel`. -/
lemma sum_splitChannel_row_eq_one (a n_tilde k_tilde R : ℕ) (ha : 0 < a)
    (hk : 0 < k_tilde) (x : SplitSymbol a n_tilde k_tilde) :
    ∑ y : ReadSequence (Fin a × Fin n_tilde) R,
      (if SplitCompatible x y then ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R else 0) = 1 := by
  have hak_ne : (a * k_tilde : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero]
    exact not_or.2 ⟨ha.ne', hk.ne'⟩
  have hak_top : (a * k_tilde : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (ENNReal.natCast_ne_top k_tilde)
  rw [← Finset.sum_filter, Finset.sum_const, card_splitCompatibleOutputs x, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_mul, ← mul_pow, ENNReal.mul_inv_cancel hak_ne hak_top, one_pow]

/-- Library-splitting channel over `SplitSymbol a n_tilde k_tilde`: each compatible `R`-read
sequence `y : ReadSequence (Fin a × Fin n_tilde) R` receives uniform probability
`((a * k_tilde)⁻¹)^R`, and incompatible sequences receive `0`. -/
noncomputable def splitChannel (a n_tilde k_tilde R : ℕ) (ha : 0 < a) (hk : 0 < k_tilde) :
    DiscreteChannel (SplitSymbol a n_tilde k_tilde) (ReadSequence (Fin a × Fin n_tilde) R) :=
  fun x ↦ PMF.ofFintype
    (fun y : ReadSequence (Fin a × Fin n_tilde) R ↦
      if SplitCompatible x y then ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R else 0)
    (sum_splitChannel_row_eq_one a n_tilde k_tilde R ha hk x)

/-- Definitional unfolding of `splitChannel`. -/
lemma splitChannel_def (a n_tilde k_tilde R : ℕ) (ha : 0 < a) (hk : 0 < k_tilde) :
    splitChannel a n_tilde k_tilde R ha hk = fun x ↦ PMF.ofFintype
      (fun y : ReadSequence (Fin a × Fin n_tilde) R ↦
        if SplitCompatible x y then ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R else 0)
      (sum_splitChannel_row_eq_one a n_tilde k_tilde R ha hk x) := by rfl

/-- Pointwise evaluation of `splitChannel`. -/
@[simp, grind =]
theorem splitChannel_apply (a n_tilde k_tilde R : ℕ) (ha : 0 < a) (hk : 0 < k_tilde)
    (x : SplitSymbol a n_tilde k_tilde) (y : ReadSequence (Fin a × Fin n_tilde) R) :
    splitChannel a n_tilde k_tilde R ha hk x y =
      if SplitCompatible x y then ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R else 0 := by rfl

/-- Real-valued pointwise transition probability of `splitChannel`. -/
theorem toReal_splitChannel_apply (a n_tilde k_tilde R : ℕ) (ha : 0 < a) (hk : 0 < k_tilde)
    (x : SplitSymbol a n_tilde k_tilde) (y : ReadSequence (Fin a × Fin n_tilde) R) :
    (splitChannel a n_tilde k_tilde R ha hk x y).toReal =
      if SplitCompatible x y then ((a * k_tilde : ℝ)) ^ (-(R : ℤ)) else 0 := by
  rw [splitChannel_apply]
  split_ifs
  · rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_pow, _root_.zpow_neg, zpow_natCast]
  · simp

private lemma card_combinatorialSymbol_containing {n k : ℕ} (S : Finset (Fin n)) :
    #{c : CombinatorialSymbol (Fin n) k | S ⊆ c.1} =
      if S.card ≤ k then (n - S.card).choose (k - S.card) else 0 := by
  classical
  split_ifs with hSk
  · have hbij : #{c : CombinatorialSymbol (Fin n) k | S ⊆ c.1} =
        ((Finset.univ \ S).powersetCard (k - S.card)).card := by
      refine Finset.card_bij (fun c _ ↦ c.1 \ S) (fun c hc ↦ ?_)
        (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_) (fun T hT ↦ ?_)
      · rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_filter.1 hc).2, c.2]
        exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl S), rfl⟩
      · apply Subtype.ext
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hc₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.1 hc₂).2, hEq]
      · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.1 hT
        have hdisj : Disjoint S T :=
          Finset.disjoint_left.2 fun m hmS hmT ↦ (Finset.mem_sdiff.1 (hTsub hmT)).2 hmS
        refine ⟨⟨S ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hTcard,
          Nat.add_sub_of_le hSk]⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left hdisj⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c _ hsub ↦ hSk ((Finset.card_le_card hsub).trans_eq c.2)

private lemma card_splitCompatibleSymbols {a n_tilde k_tilde R : ℕ}
    (y : ReadSequence (Fin a × Fin n_tilde) R) :
    #{x : SplitSymbol a n_tilde k_tilde | SplitCompatible x y} =
      ∏ j : Fin a,
        if splitGroupUniqueCount y j ≤ k_tilde then
          (n_tilde - splitGroupUniqueCount y j).choose (k_tilde - splitGroupUniqueCount y j)
        else 0 := by
  classical
  have heq : #{x : SplitSymbol a n_tilde k_tilde | SplitCompatible x y} =
      Fintype.card ((j : Fin a) →
        {c : CombinatorialSymbol (Fin n_tilde) k_tilde // splitGroupMotifs y j ⊆ c.1}) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x j ↦ ⟨x.1 j, (splitCompatible_iff_subset x.1 y).1 x.2 j⟩
        invFun := fun f ↦ ⟨fun j ↦ (f j).1,
          (splitCompatible_iff_subset (fun j ↦ (f j).1) y).2 fun j ↦ (f j).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_subtype, splitGroupUniqueCount_def, card_combinatorialSymbol_containing]

private lemma card_fun_image_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n k : ℕ}
    (c : CombinatorialSymbol (Fin n) k) (ℓ : ℕ) :
    #{f : ι → c.1 | (Finset.univ.image fun t ↦ (f t).1).card = ℓ} =
      k.choose ℓ * (Fintype.card ι).stirlingSecond ℓ * ℓ.factorial := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hr0 | hr
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hr0
    cases ℓ with
    | zero =>
      rw [hr0, Finset.card_eq_one.2 ⟨default, by
        ext f; simp [Subsingleton.elim f default, Finset.eq_empty_of_isEmpty]⟩]; simp
    | succ ℓ' =>
      rw [hr0, Nat.stirlingSecond_zero_succ, Finset.card_eq_zero.2 (by
        rw [Finset.filter_eq_empty_iff]; intro f _; simp [Finset.eq_empty_of_isEmpty])]; simp
  · set r := Fintype.card ι
    let e : ι ≃ Fin r := Fintype.equivFin ι
    rw [← card_compatibleOutputsWithUniqueCount hr c ℓ]
    refine Finset.card_bij
      (fun f _ ↦ ⟨fun i ↦ (f (e.symm i)).1, compatible_mem_validOutput hr fun i ↦ (f (e.symm i)).2⟩)
      (fun f hf ↦ ?_) (fun _ _ _ _ hEq ↦ funext fun t ↦ Subtype.ext (by
        simpa using congrFun (congrArg Subtype.val hEq) (e t))) (fun y hy ↦ ?_)
    · rw [compatibleOutputsWithUniqueCount_def]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i ↦ (f (e.symm i)).2, ?_⟩
      have himg : uniqueMotifs (fun i ↦ (f (e.symm i)).1) =
          Finset.univ.image (fun t : ι ↦ (f t).1) := by
        ext m; simp only [uniqueMotifs_def, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨t, ht⟩ ↦ ⟨e t, by simpa using ht⟩⟩
      rw [uniqueMotifCount_def, himg, (Finset.mem_filter.1 hf).2]
    · rw [compatibleOutputsWithUniqueCount_def] at hy
      have hy' := Finset.mem_filter.1 hy
      refine ⟨fun t ↦ ⟨y.1 (e t), hy'.2.1 (e t)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (funext fun i ↦ by simp)⟩
      have himg : (Finset.univ.image fun t : ι ↦ y.1 (e t)) = uniqueMotifs y.1 := by
        ext m; simp only [uniqueMotifs_def, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨e t, ht⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
      rw [himg, ← uniqueMotifCount_def, hy'.2.2]

private lemma card_splitCompatibleOutputs_fiber {a n_tilde k_tilde R : ℕ}
    (x : SplitSymbol a n_tilde k_tilde) (g : Fin R → Fin a) (ℓ : Fin a → ℕ) :
    #{y : ReadSequence (Fin a × Fin n_tilde) R |
        splitGroups y = g ∧ splitGroupUniqueCount y = ℓ ∧ SplitCompatible x y} =
      ∏ j : Fin a,
        k_tilde.choose (ℓ j) * (#{i : Fin R | g i = j}).stirlingSecond (ℓ j) *
          (ℓ j).factorial := by
  classical
  let Fib (j : Fin a) := {i : Fin R // g i = j}
  let Map (j : Fin a) :=
    {f : Fib j → (x j).1 // (Finset.univ.image fun t ↦ (f t).1).card = ℓ j}
  have heq : #{y : ReadSequence (Fin a × Fin n_tilde) R |
      splitGroups y = g ∧ splitGroupUniqueCount y = ℓ ∧ SplitCompatible x y} =
      Fintype.card ((j : Fin a) → Map j) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun y j ↦
          ⟨fun t ↦ ⟨(y.1 t.1).2, by
            have hij : (y.1 t.1).1 = j := (congrFun y.2.1 t.1).trans t.2
            simpa [hij] using y.2.2.2 t.1⟩, by
            have hmot : (Finset.univ.image fun t : Fib j ↦ (y.1 t.1).2) =
                splitGroupMotifs y.1 j := by
              ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, splitGroupMotifs_def,
                Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rintro ⟨⟨i, hi⟩, hm⟩
                exact ⟨i, (congrFun y.2.1 i).trans hi, hm⟩
              · rintro ⟨i, hi, hm⟩
                exact ⟨⟨i, (congrFun y.2.1 i).symm.trans hi⟩, hm⟩
            rw [hmot, ← splitGroupUniqueCount_def, y.2.2.1]⟩
        invFun := fun F ↦
          ⟨fun i ↦ (g i, ((F (g i)).1 ⟨i, rfl⟩).1), rfl, funext fun j ↦ by
            rw [splitGroupUniqueCount_def]
            have hmot : splitGroupMotifs (fun i ↦ (g i, ((F (g i)).1 ⟨i, rfl⟩).1)) j =
                Finset.univ.image fun t : Fib j ↦ ((F j).1 t).1 := by
              ext m; simp only [splitGroupMotifs_def, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              refine ⟨?_, ?_⟩
              · rintro ⟨i, hi, hm⟩
                refine ⟨⟨i, hi⟩, ?_⟩
                subst hi
                exact hm
              · rintro ⟨⟨i, hi⟩, hm⟩
                refine ⟨i, hi, ?_⟩
                subst hi
                exact hm
            rw [hmot, (F j).2], fun i ↦ ((F (g i)).1 ⟨i, rfl⟩).2⟩
        left_inv := fun y ↦ Subtype.ext (funext fun i ↦ Prod.ext (congrFun y.2.1 i).symm rfl)
        right_inv := fun F ↦ funext fun j ↦ Subtype.ext (funext fun ⟨i, hi⟩ ↦ by subst hi; rfl) }
  rw [heq, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_subtype, card_fun_image_card_eq, Fintype.card_subtype]

/-- Symmetry of the library-splitting channel `splitChannel a n_tilde k_tilde R ha hk` via the
output partition induced by `(splitGroups y, splitGroupUniqueCount y)` and
`isSymmetricBlock_of_twoValued`. -/
theorem isSymmetricChannel_splitChannel {a n_tilde k_tilde R : ℕ}
    (ha : 0 < a) (hk : 0 < k_tilde) (hkn : k_tilde ≤ n_tilde) :
    IsSymmetricChannel (splitChannel a n_tilde k_tilde R ha hk) := by
  classical
  have : Nonempty (SplitSymbol a n_tilde k_tilde) := nonempty_splitSymbol a n_tilde k_tilde hkn
  let Y := ReadSequence (Fin a × Fin n_tilde) R
  let key : Y → (Fin R → Fin a) × (Fin a → ℕ) := fun y ↦ (splitGroups y, splitGroupUniqueCount y)
  let fiber : (Fin R → Fin a) × (Fin a → ℕ) → Finset Y := fun k ↦
    Finset.univ.filter fun y : Y ↦ key y = k
  let P : Finset (Finset Y) := (Finset.univ : Finset Y).image fun y₀ ↦ fiber (key y₀)
  have hp0 : (((a * k_tilde : ℝ≥0∞)⁻¹) ^ R) ≠ 0 := by
    rw [ne_eq, pow_eq_zero_iff']; rintro ⟨hinv, _⟩; rw [ENNReal.inv_eq_zero] at hinv
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (ENNReal.natCast_ne_top k_tilde) hinv
  refine ⟨P, fun B hB ↦ ?_, ?_, fun y ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hB
    exact ⟨y₀, Finset.mem_filter.2 ⟨Finset.mem_univ y₀, rfl⟩⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact Finset.disjoint_left.2 fun y hy₁ hy₂ ↦
      hne (congrArg fiber ((Finset.mem_filter.1 hy₁).2.symm.trans (Finset.mem_filter.1 hy₂).2))
  · exact ⟨fiber (key y), Finset.mem_image_of_mem _ (Finset.mem_univ y),
      Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩⟩
  · obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hB
    refine isSymmetricBlock_of_twoValued (splitChannel a n_tilde k_tilde R ha hk) (fiber (key y₀))
      (((a * k_tilde : ℝ≥0∞)⁻¹) ^ R) (fun x y _ ↦ ?_) (fun x₁ x₂ ↦ ?_) (fun y₁ hy₁ y₂ hy₂ ↦ ?_)
    · rw [splitChannel_apply]; split_ifs <;> simp
    · have hfilt : ∀ x : SplitSymbol a n_tilde k_tilde,
          (fiber (key y₀)).filter
            (fun y ↦ splitChannel a n_tilde k_tilde R ha hk x y = ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R) =
            Finset.univ.filter (fun y : Y ↦ splitGroups y = splitGroups y₀ ∧
              splitGroupUniqueCount y = splitGroupUniqueCount y₀ ∧ SplitCompatible x y) :=
          fun x ↦ by
        ext y
        simp only [fiber, key, Finset.mem_filter, Finset.mem_univ, true_and, splitChannel_apply,
          ite_eq_left_iff, hp0.symm, imp_false, Classical.not_not, Prod.ext_iff]
        tauto
      rw [hfilt x₁, hfilt x₂, card_splitCompatibleOutputs_fiber x₁,
        card_splitCompatibleOutputs_fiber x₂]
    · have hfilt : ∀ y : Y, Finset.univ.filter (fun x : SplitSymbol a n_tilde k_tilde ↦
          splitChannel a n_tilde k_tilde R ha hk x y = ((a * k_tilde : ℝ≥0∞)⁻¹) ^ R) =
          Finset.univ.filter (fun x : SplitSymbol a n_tilde k_tilde ↦ SplitCompatible x y) :=
          fun y ↦ by ext x; simp [splitChannel_apply, hp0.symm]
      have hy₁' : splitGroupUniqueCount y₁ = splitGroupUniqueCount y₀ :=
        (Prod.ext_iff.1 (Finset.mem_filter.1 hy₁).2).2
      have hy₂' : splitGroupUniqueCount y₂ = splitGroupUniqueCount y₀ :=
        (Prod.ext_iff.1 (Finset.mem_filter.1 hy₂).2).2
      rw [hfilt y₁, hfilt y₂, card_splitCompatibleSymbols y₁, card_splitCompatibleSymbols y₂,
        hy₁', hy₂']

private lemma ccCapacityFormula_eq_sum_sub {n k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    ccCapacityFormula n k r =
      (k : ℝ) ^ (-(r : ℤ)) *
        ∑ ℓ ∈ Finset.Icc 1 (min k r),
          (k.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
            (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hsum_kr : (∑ ℓ ∈ Finset.Icc 1 (min k r),
      (k.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) = (k : ℝ) ^ r := by
    exact_mod_cast sum_Icc_choose_mul_stirlingSecond_mul_factorial k hr
  have hcancel : (k : ℝ) ^ (-(r : ℤ)) * (k : ℝ) ^ r = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hk_pos.ne')]
  rw [ccCapacityFormula_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_kr, mul_sub,
    ← mul_assoc, hcancel, one_mul]

private lemma card_split_group_slice {a n_tilde k_tilde R : ℕ}
    (x : SplitSymbol a n_tilde k_tilde) (j : Fin a) (S : Finset (Fin R))
    (r ℓ : ℕ) (hS_card : S.card = r) :
    #{y : ReadSequence (Fin a × Fin n_tilde) R |
        (SplitCompatible x y ∧ (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j) = S) ∧
          splitGroupUniqueCount y j = ℓ} =
      (k_tilde.choose ℓ * r.stirlingSecond ℓ * ℓ.factorial) * ((a - 1) * k_tilde) ^ (R - r) := by
  classical
  let Y := ReadSequence (Fin a × Fin n_tilde) R
  let Out := (j' : {j' : Fin a // j' ≠ j}) × (x j'.1).1
  let P1 := {m : S → (x j).1 // (Finset.univ.image fun t ↦ (m t).1).card = ℓ}
  let P2 := {i : Fin R // i ∉ S} → Out
  let fibL := Finset.univ.filter fun y : Y ↦
    (SplitCompatible x y ∧ (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j) = S) ∧
      splitGroupUniqueCount y j = ℓ
  have heq : #fibL = Fintype.card (P1 × P2) := by
    rw [← Fintype.card_coe fibL]
    refine Fintype.card_congr
      { toFun := fun y ↦
          (⟨fun t ↦ ⟨(y.1 t.1).2, by
            have hy := Finset.mem_filter.1 y.2
            have htS : (y.1 t.1).1 = j := by
              have hm : t.1 ∈ Finset.univ.filter fun i : Fin R ↦ (y.1 i).1 = j :=
                hy.2.1.2.symm ▸ t.2
              exact (Finset.mem_filter.1 hm).2
            simpa [htS] using hy.2.1.1 t.1⟩, by
            have hy := Finset.mem_filter.1 y.2
            have hS_eq : ∀ i : Fin R, (y.1 i).1 = j ↔ i ∈ S := fun i ↦ by
              rw [← hy.2.1.2]; simp
            have hmot : (Finset.univ.image fun t : S ↦ (y.1 t.1).2) = splitGroupMotifs y.1 j := by
              ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, splitGroupMotifs_def,
                Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · rintro ⟨⟨i, hi⟩, hm⟩
                exact ⟨i, (hS_eq i).2 hi, hm⟩
              · rintro ⟨i, hi, hm⟩
                exact ⟨⟨i, (hS_eq i).1 hi⟩, hm⟩
            rw [hmot, ← splitGroupUniqueCount_def, hy.2.2]⟩,
           fun t ↦
             have hy := Finset.mem_filter.1 y.2
             have hne : (y.1 t.1).1 ≠ j := fun hgrp ↦ by
               have hm : t.1 ∈ Finset.univ.filter fun i : Fin R ↦ (y.1 i).1 = j :=
                 Finset.mem_filter.2 ⟨Finset.mem_univ _, hgrp⟩
               have htS : t.1 ∈ S := (Finset.ext_iff.1 hy.2.1.2 t.1).1 hm
               exact t.2 htS
             ⟨⟨(y.1 t.1).1, hne⟩, ⟨(y.1 t.1).2, hy.2.1.1 t.1⟩⟩)
        invFun := fun p ↦
          ⟨fun i ↦ if hi : i ∈ S then (j, (p.1.1 ⟨i, hi⟩).1)
              else ((p.2 ⟨i, hi⟩).1.1, (p.2 ⟨i, hi⟩).2.1),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun i ↦ by
              by_cases hi : i ∈ S
              · simp only [hi, ↓reduceDIte]
                exact (p.1.1 ⟨i, hi⟩).2
              · simp only [hi, ↓reduceDIte]
                exact (p.2 ⟨i, hi⟩).2.2, by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi, (p.2 ⟨i, hi⟩).1.2]⟩, by
              rw [splitGroupUniqueCount_def]
              have hmot : splitGroupMotifs (fun i ↦ if hi : i ∈ S then (j, (p.1.1 ⟨i, hi⟩).1)
                  else ((p.2 ⟨i, hi⟩).1.1, (p.2 ⟨i, hi⟩).2.1)) j =
                  Finset.univ.image fun t : S ↦ (p.1.1 t).1 := by
                ext m; simp only [splitGroupMotifs_def, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                refine ⟨?_, fun ⟨⟨i, hi⟩, hm⟩ ↦ ⟨i, by simp [hi], by simpa [hi] using hm⟩⟩
                rintro ⟨i, hi_eq, hm⟩
                by_cases hi : i ∈ S
                · simp only [hi, ↓reduceDIte] at hm
                  exact ⟨⟨i, hi⟩, hm⟩
                · simp only [hi, ↓reduceDIte] at hi_eq
                  exact False.elim ((p.2 ⟨i, hi⟩).1.2 hi_eq)
              rw [hmot, p.1.2]⟩⟩
        left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by
          have hy := Finset.mem_filter.1 y.2
          by_cases hi : i ∈ S
          · have h1 : j = (y.1 i).1 := by
              have hm : i ∈ Finset.univ.filter fun t : Fin R ↦ (y.1 t).1 = j := by
                rw [hy.2.1.2]
                exact hi
              exact (Finset.mem_filter.1 hm).2.symm
            exact Prod.ext (by simp [hi, h1]) (by simp [hi])
          · simp [hi])
        right_inv := fun p ↦ Prod.ext
          (Subtype.ext (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by simp [hi])))
          (funext fun ⟨i, hi⟩ ↦ by
            have aux : ∀ (z : Fin a × Fin n_tilde) (hne : z.1 ≠ j) (hz_mem : z.2 ∈ (x z.1).1),
                z = ((p.2 ⟨i, hi⟩).1.1, (p.2 ⟨i, hi⟩).2.1) →
                (⟨⟨z.1, hne⟩, ⟨z.2, hz_mem⟩⟩ : Out) = p.2 ⟨i, hi⟩ := by
              rintro ⟨a', b'⟩ hne hb' hEq
              cases hEq
              rfl
            exact aux _ _ _ (dite_eq_right hi)) }
  have hP1 : Fintype.card P1 = k_tilde.choose ℓ * r.stirlingSecond ℓ * ℓ.factorial := by
    rw [Fintype.card_subtype, card_fun_image_card_eq, Fintype.card_coe, hS_card]
  have hP2 : Fintype.card P2 = ((a - 1) * k_tilde) ^ (R - r) := by
    have hOut : Fintype.card Out = (a - 1) * k_tilde := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_coe, fun (j' : {j' : Fin a // j' ≠ j}) ↦ (x j'.1).2,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype_compl,
        Fintype.card_fin]
      simp
    rw [Fintype.card_fun, hOut, Fintype.card_subtype_compl, Fintype.card_fin]
    simp [hS_card]
  rw [heq, Fintype.card_prod, hP1, hP2]

private lemma sum_splitCompatible_log_diff {a n_tilde k_tilde R : ℕ}
    (ha : 0 < a) (hk : 0 < k_tilde) (x : SplitSymbol a n_tilde k_tilde) (j : Fin a) :
    ((a * k_tilde : ℝ) ^ (-(R : ℤ))) *
      ∑ y ∈ Finset.univ.filter (fun y : ReadSequence (Fin a × Fin n_tilde) R ↦
        SplitCompatible x y),
        (Real.logb 2 (n_tilde.choose k_tilde) -
          Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
            (k_tilde - splitGroupUniqueCount y j))) =
      ∑ r ∈ Finset.Icc 1 R,
        ccCapacityFormula n_tilde k_tilde r * (R.choose r : ℝ) *
          (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) := by
  classical
  let Y := ReadSequence (Fin a × Fin n_tilde) R
  let f : Y → ℝ := fun y ↦ Real.logb 2 (n_tilde.choose k_tilde) -
    Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
      (k_tilde - splitGroupUniqueCount y j))
  let fibS (S : Finset (Fin R)) : Finset Y := Finset.univ.filter fun y : Y ↦
    SplitCompatible x y ∧ (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j) = S
  have hpartS : Finset.univ.filter (fun y : Y ↦ SplitCompatible x y) =
      (Finset.univ : Finset (Fin R)).powerset.biUnion fibS := by
    ext y; simp only [fibS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisjS :
      ((Finset.univ : Finset (Fin R)).powerset : Set (Finset (Fin R))).PairwiseDisjoint fibS :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ hy₁ hy₂ ↦
      hne ((Finset.mem_filter.1 hy₁).2.2.symm.trans (Finset.mem_filter.1 hy₂).2.2)
  have hpartR : (Finset.univ : Finset (Fin R)).powerset =
      (Finset.range (R + 1)).biUnion fun r ↦ (Finset.univ : Finset (Fin R)).powersetCard r := by
    ext S; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin R)), rfl⟩
  have hdisjR : ((Finset.range (R + 1) : Set ℕ).PairwiseDisjoint
      fun r ↦ (Finset.univ : Finset (Fin R)).powersetCard r) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ hS₁ hS₂ ↦
      hne ((Finset.mem_powersetCard.1 hS₁).2.symm.trans (Finset.mem_powersetCard.1 hS₂).2)
  have hzero : ∀ S ∈ (Finset.univ : Finset (Fin R)).powersetCard 0, ∑ y ∈ fibS S, f y = 0 := by
    intro S hS; refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hfilt0 : (Finset.univ.filter fun i : Fin R ↦ (y i).1 = j) = ∅ :=
      (Finset.mem_filter.1 hy).2.2.trans (Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 hS).2)
    simp [f, splitGroupUniqueCount_def, splitGroupMotifs_def, hfilt0]
  have hfib_sum : ∀ r ∈ Finset.Icc 1 R, ∀ S ∈ (Finset.univ : Finset (Fin R)).powersetCard r,
      ((a * k_tilde : ℝ) ^ (-(R : ℤ))) * ∑ y ∈ fibS S, f y =
        ccCapacityFormula n_tilde k_tilde r * (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) := by
    intro r hr S hS
    have hr_pos : 0 < r := (Finset.mem_Icc.1 hr).1
    have hr_le : r ≤ R := (Finset.mem_Icc.1 hr).2
    have hS_card : S.card = r := (Finset.mem_powersetCard.1 hS).2
    let fibL (ℓ : ℕ) : Finset Y := (fibS S).filter fun y : Y ↦ splitGroupUniqueCount y j = ℓ
    have hpartL : fibS S = (Finset.Icc 1 (min k_tilde r)).biUnion fibL := by
      ext y; simp only [fibL, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      refine ⟨fun hy ↦ ⟨splitGroupUniqueCount y j, ⟨?_, le_min ?_ ?_⟩, hy, rfl⟩,
        fun ⟨_, _, hy, _⟩ ↦ hy⟩
      · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (hS_card.symm ▸ hr_pos)
        have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin R ↦ (y i).1 = j) :=
          (Finset.mem_filter.1 hy).2.2.symm ▸ hi₀
        have hi₀' : (y i₀).1 = j := (Finset.mem_filter.1 hi₀_mem).2
        rw [splitGroupUniqueCount_def, splitGroupMotifs_def]
        exact Finset.card_pos.2
          ⟨(y i₀).2, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀'⟩)⟩
      · exact (Finset.card_le_card ((splitCompatible_iff_subset x y).1
          (Finset.mem_filter.1 hy).2.1 j)).trans_eq (x j).2
      · rw [← hS_card, ← (Finset.mem_filter.1 hy).2.2, splitGroupUniqueCount_def,
          splitGroupMotifs_def]
        exact Finset.card_image_le
    have hdisjL : ((Finset.Icc 1 (min k_tilde r) : Set ℕ).PairwiseDisjoint fibL) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ hy₁ hy₂ ↦
        hne ((Finset.mem_filter.1 hy₁).2.symm.trans (Finset.mem_filter.1 hy₂).2)
    have hcardL : ∀ ℓ : ℕ, #(fibL ℓ) = (k_tilde.choose ℓ * r.stirlingSecond ℓ * ℓ.factorial) *
        ((a - 1) * k_tilde) ^ (R - r) := fun ℓ ↦ by
      simpa [fibL, fibS, Finset.filter_filter] using card_split_group_slice x j S r ℓ hS_card
    have hℓ_sum : ∀ ℓ ∈ Finset.Icc 1 (min k_tilde r),
        ∑ y ∈ fibL ℓ, f y =
          ((k_tilde.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) *
            ((a - 1 : ℝ) * (k_tilde : ℝ)) ^ (R - r) *
            (Real.logb 2 (n_tilde.choose k_tilde) -
              Real.logb 2 ((n_tilde - ℓ).choose (k_tilde - ℓ))) := fun ℓ _ ↦ by
      have hconst : ∑ y ∈ fibL ℓ, f y = ∑ _y ∈ fibL ℓ,
          (Real.logb 2 (n_tilde.choose k_tilde) -
            Real.logb 2 ((n_tilde - ℓ).choose (k_tilde - ℓ))) :=
        Finset.sum_congr rfl fun y hy ↦ by simp only [f, (Finset.mem_filter.1 hy).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcardL ℓ]
      have ha1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by simpa using Nat.cast_sub ha
      push_cast; rw [ha1]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
    have hk_ne : (k_tilde : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have hpow_fac : ((a * k_tilde : ℝ) ^ (-(R : ℤ))) * ((a - 1 : ℝ) * (k_tilde : ℝ)) ^ (R - r) =
        (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) * (k_tilde : ℝ) ^ (-(r : ℤ)) := by
      have hR_split : (R : ℤ) = (r : ℤ) + ((R - r : ℕ) : ℤ) := by
        exact_mod_cast (Nat.add_sub_of_le hr_le).symm
      rw [mul_zpow, mul_pow, _root_.zpow_neg, _root_.zpow_neg, hR_split, zpow_add₀ ha_ne,
        zpow_add₀ hk_ne, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      have ha_sub : ((a : ℝ) ^ (R - r))⁻¹ * ((a : ℝ) - 1) ^ (R - r) =
          (1 - 1 / (a : ℝ)) ^ (R - r) := by
        rw [← inv_pow, ← mul_pow, inv_mul_eq_div, sub_div, div_self ha_ne, one_div]
      have hk_cancel : ((k_tilde : ℝ) ^ (R - r))⁻¹ * (k_tilde : ℝ) ^ (R - r) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero _ hk_ne)
      rw [mul_inv, mul_inv]
      calc (((a : ℝ) ^ r)⁻¹ * ((a : ℝ) ^ (R - r))⁻¹ *
            (((k_tilde : ℝ) ^ r)⁻¹ * ((k_tilde : ℝ) ^ (R - r))⁻¹)) *
            (((a : ℝ) - 1) ^ (R - r) * (k_tilde : ℝ) ^ (R - r))
          = ((a : ℝ) ^ r)⁻¹ * (((a : ℝ) ^ (R - r))⁻¹ * ((a : ℝ) - 1) ^ (R - r)) *
              ((k_tilde : ℝ) ^ r)⁻¹ * (((k_tilde : ℝ) ^ (R - r))⁻¹ * (k_tilde : ℝ) ^ (R - r)) := by
            ring
        _ = (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) * (k_tilde : ℝ) ^ (-(r : ℤ)) := by
            rw [ha_sub, hk_cancel, one_div, inv_pow, mul_one, _root_.zpow_neg, zpow_natCast]
    rw [hpartL, Finset.sum_biUnion hdisjL, Finset.sum_congr rfl hℓ_sum]
    have hfact : ((a * k_tilde : ℝ) ^ (-(R : ℤ))) * ∑ ℓ ∈ Finset.Icc 1 (min k_tilde r),
          ((k_tilde.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) *
            ((a - 1 : ℝ) * (k_tilde : ℝ)) ^ (R - r) *
            (Real.logb 2 (n_tilde.choose k_tilde) -
              Real.logb 2 ((n_tilde - ℓ).choose (k_tilde - ℓ))) =
        (((a * k_tilde : ℝ) ^ (-(R : ℤ))) * ((a - 1 : ℝ) * (k_tilde : ℝ)) ^ (R - r)) *
          ∑ ℓ ∈ Finset.Icc 1 (min k_tilde r),
            (k_tilde.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n_tilde.choose k_tilde) -
                Real.logb 2 ((n_tilde - ℓ).choose (k_tilde - ℓ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hfact, hpow_fac, mul_assoc]
    calc (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) *
          ((k_tilde : ℝ) ^ (-(r : ℤ)) * ∑ ℓ ∈ Finset.Icc 1 (min k_tilde r),
            (k_tilde.choose ℓ : ℝ) * (r.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n_tilde.choose k_tilde) -
                Real.logb 2 ((n_tilde - ℓ).choose (k_tilde - ℓ))))
        = (1 / (a : ℝ)) ^ r * (1 - 1 / (a : ℝ)) ^ (R - r) *
            ccCapacityFormula n_tilde k_tilde r := by
          rw [← ccCapacityFormula_eq_sum_sub hk hr_pos]
      _ = ccCapacityFormula n_tilde k_tilde r * (1 / (a : ℝ)) ^ r *
            (1 - 1 / (a : ℝ)) ^ (R - r) := by
          ring
  have hrange0 : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hpartS, Finset.sum_biUnion hdisjS, hpartR, Finset.sum_biUnion hdisjR, hrange0,
    Finset.sum_insert (by simp), Finset.sum_eq_zero hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl (hfib_sum r hr), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Mutual information of `splitChannel a n_tilde k_tilde R ha hk` under the uniform input
distribution `PMF.uniformFintype (SplitSymbol a n_tilde k_tilde)` equals
`splitChannelCapacity a n_tilde k_tilde R` (Section 4.4, `coupon.tex:845-851`). -/
theorem channelMutualInfo_uniformFintype_splitChannel {a n_tilde k_tilde R : ℕ}
    (ha : 0 < a) (hk : 0 < k_tilde) (hkn : k_tilde ≤ n_tilde) :
    channelMutualInfo
      (@PMF.uniformFintype (SplitSymbol a n_tilde k_tilde) _
        (nonempty_splitSymbol a n_tilde k_tilde hkn))
      (splitChannel a n_tilde k_tilde R ha hk) = splitChannelCapacity a n_tilde k_tilde R := by
  have : Nonempty (SplitSymbol a n_tilde k_tilde) := nonempty_splitSymbol a n_tilde k_tilde hkn
  set X := SplitSymbol a n_tilde k_tilde
  set Y := ReadSequence (Fin a × Fin n_tilde) R
  set W := splitChannel a n_tilde k_tilde R ha hk
  set u := PMF.uniformFintype X
  have hcardX : (Fintype.card X : ℝ) = ((n_tilde.choose k_tilde : ℝ) ^ a) := by
    exact_mod_cast card_splitSymbol a n_tilde k_tilde
  have hch_pos : (0 : ℝ) < (n_tilde.choose k_tilde : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hcardX_pos : (0 : ℝ) < ((n_tilde.choose k_tilde : ℝ) ^ a) := pow_pos hch_pos a
  have hu_apply : ∀ x : X, (u x).toReal = 1 / ((n_tilde.choose k_tilde : ℝ) ^ a) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX, one_div]
  have hq_apply : ∀ y : Y,
      (channelOutputPMF u W y).toReal =
        (#{x : X | SplitCompatible x y} : ℝ) * ((a * k_tilde : ℝ) ^ (-(R : ℤ))) /
          ((n_tilde.choose k_tilde : ℝ) ^ a) := fun y ↦ by
    rw [toReal_channelOutputPMF_apply]; dsimp only [W]
    simp_rw [hu_apply, toReal_splitChannel_apply]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [channelMutualInfo_eq_sum]
  have hterm : ∀ x : X, ∀ y : Y,
      (u x).toReal * (W x y).toReal *
        Real.logb 2 ((W x y).toReal / (channelOutputPMF u W y).toReal) =
        if SplitCompatible x y then
          (1 / ((n_tilde.choose k_tilde : ℝ) ^ a)) * ((a * k_tilde : ℝ) ^ (-(R : ℤ))) *
            ∑ j : Fin a,
              (Real.logb 2 (n_tilde.choose k_tilde) -
                Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
                  (k_tilde - splitGroupUniqueCount y j)))
        else 0 := fun x y ↦ by
    dsimp only [W]; rw [hu_apply, toReal_splitChannel_apply, hq_apply]
    split_ifs with hxy
    · have hle : ∀ j : Fin a, splitGroupUniqueCount y j ≤ k_tilde := fun j ↦
        (Finset.card_le_card ((splitCompatible_iff_subset x y).1 hxy j)).trans_eq (x j).2
      set P : ℝ := ∏ j : Fin a,
        (((n_tilde - splitGroupUniqueCount y j).choose (k_tilde - splitGroupUniqueCount y j)) : ℝ)
      have hcnt : (#{x' : X | SplitCompatible x' y} : ℝ) = P := by
        rw [card_splitCompatibleSymbols]; push_cast
        exact Finset.prod_congr rfl fun j _ ↦ by rw [ite_eq_left (hle j)]
      have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦
        Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn _))
      have hakr_ne : (a * k_tilde : ℝ) ^ (-(R : ℤ)) ≠ 0 := by
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha
        have hk_pos : (0 : ℝ) < k_tilde := Nat.cast_pos.2 hk
        positivity
      have hdiv : ((a * k_tilde : ℝ) ^ (-(R : ℤ))) /
          ((#{x' : X | SplitCompatible x' y} : ℝ) * ((a * k_tilde : ℝ) ^ (-(R : ℤ))) /
            ((n_tilde.choose k_tilde : ℝ) ^ a)) =
          ∏ j : Fin a, ((n_tilde.choose k_tilde : ℝ) /
            (((n_tilde - splitGroupUniqueCount y j).choose
              (k_tilde - splitGroupUniqueCount y j)) : ℝ)) := by
        rw [hcnt, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [P] at hP_pos ⊢
        field_simp [hakr_ne, hP_pos.ne', hcardX_pos.ne']
      rw [hdiv, Real.logb_prod _ _ fun j _ ↦ ?_]
      · refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ Real.logb_div hch_pos.ne' ?_)
        exact (Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn _))).ne'
      · exact (div_pos hch_pos
          (Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn _)))).ne'
    · simp
  simp_rw [hterm]
  have houter : ∀ x : X,
      (∑ y : Y, if SplitCompatible x y then
          (1 / ((n_tilde.choose k_tilde : ℝ) ^ a)) * ((a * k_tilde : ℝ) ^ (-(R : ℤ))) *
            ∑ j : Fin a, (Real.logb 2 (n_tilde.choose k_tilde) -
              Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
                (k_tilde - splitGroupUniqueCount y j)))
        else 0) =
        splitChannelCapacity a n_tilde k_tilde R * (1 / ((n_tilde.choose k_tilde : ℝ) ^ a)) :=
      fun x ↦ by
    rw [← Finset.sum_filter]
    have hswap : (∑ y ∈ Finset.univ.filter (fun y : Y ↦ SplitCompatible x y),
          (1 / ((n_tilde.choose k_tilde : ℝ) ^ a)) * ((a * k_tilde : ℝ) ^ (-(R : ℤ))) *
            ∑ j : Fin a, (Real.logb 2 (n_tilde.choose k_tilde) -
              Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
                (k_tilde - splitGroupUniqueCount y j)))) =
        (1 / ((n_tilde.choose k_tilde : ℝ) ^ a)) * ∑ j : Fin a,
          ((a * k_tilde : ℝ) ^ (-(R : ℤ))) *
            ∑ y ∈ Finset.univ.filter (fun y : Y ↦ SplitCompatible x y),
              (Real.logb 2 (n_tilde.choose k_tilde) -
                Real.logb 2 ((n_tilde - splitGroupUniqueCount y j).choose
                  (k_tilde - splitGroupUniqueCount y j))) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap, Finset.sum_congr rfl fun j _ ↦ sum_splitCompatible_log_diff ha hk x j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, splitChannelCapacity_def]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ houter x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcardX]
  field_simp [hcardX_pos.ne']

/-- **Information capacity of the library-splitting channel (Section 4.4, `coupon.tex:845-851`)**:
for `0 < a` and `0 < k_tilde ≤ n_tilde`,
`infoCapacity (splitChannel a n_tilde k_tilde R ha hk) = splitChannelCapacity a n_tilde k_tilde R`.
-/
theorem infoCapacity_splitChannel {a n_tilde k_tilde R : ℕ}
    (ha : 0 < a) (hk : 0 < k_tilde) (hkn : k_tilde ≤ n_tilde) :
    infoCapacity (splitChannel a n_tilde k_tilde R ha hk) =
      splitChannelCapacity a n_tilde k_tilde R := by
  have : Nonempty (SplitSymbol a n_tilde k_tilde) := nonempty_splitSymbol a n_tilde k_tilde hkn
  rw [(isSymmetricChannel_splitChannel ha hk hkn).infoCapacity_eq_channelMutualInfo_uniformFintype,
    channelMutualInfo_uniformFintype_splitChannel ha hk hkn]

/-- Specialization of `splitChannelCapacity` to `a = 1` (single unsplit group) for `0 < R`:
`splitChannelCapacity 1 n_tilde k_tilde R = ccCapacityFormula n_tilde k_tilde R`. -/
theorem splitChannelCapacity_one {n_tilde k_tilde R : ℕ} (hR : 0 < R) :
    splitChannelCapacity 1 n_tilde k_tilde R = ccCapacityFormula n_tilde k_tilde R := by
  rw [splitChannelCapacity_def]
  have hR_mem : R ∈ Finset.Icc 1 R := Finset.mem_Icc.2 ⟨hR, le_rfl⟩
  rw [Finset.sum_eq_single R]
  · simp
  · intro r hr hne
    have hsub : R - r ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Finset.mem_Icc.1 hr).2 hne)
    simp [hsub]
  · intro hmem
    exact False.elim (hmem hR_mem)

end LibrarySplittingChannel

end Papers.arxiv_2406_04141

end
