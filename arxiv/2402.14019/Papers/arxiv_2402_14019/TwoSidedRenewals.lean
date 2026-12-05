module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.TwoSidedTheorem

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Intrinsic Two-Sided Renewal Times and Bidirectional Divergence

Defines the intrinsic two-sided renewal sequence $(S^X_n : n \in \mathbb{Z})$ of visits to the
visible set $I$ for paths in `ℤ → I ⊕ E`, identifies it almost surely with the Palm spliced renewal
times `twoSidedRenewalTime` under `palmStageMeasure`, provides the event-transfer bridge
`twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet`, and establishes bidirectional divergence.

## Main declarations

* `Papers.arxiv_2402_14019.goodTwoSidedXSet`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_goodTwoSidedXSet_compl`: almost-sure recurrence of
  the visible set $I$ in both past and future under `twoSidedChainLaw`.
* `Papers.arxiv_2402_14019.posRenewalX`, `Papers.arxiv_2402_14019.negRenewalX`,
  `Papers.arxiv_2402_14019.twoSidedRenewalTimeX`,
  `Papers.arxiv_2402_14019.twoSidedRenewalTime_eq_twoSidedRenewalTimeX`,
  `Papers.arxiv_2402_14019.measurable_twoSidedRenewalTimeX`: intrinsic two-sided renewal times
  and almost-sure identification with `twoSidedRenewalTime`.
* `Papers.arxiv_2402_14019.twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet`: probability
  transfer between `twoSidedChainLaw` and `palmStageMeasure`.
* `Papers.arxiv_2402_14019.palmStageMeasure_renewalTime_tendsto_eq_one`,
  `Papers.arxiv_2402_14019.twoSidedChainLaw_renewalTimeX_tendsto_eq_one`: bidirectional
  divergence.

## Source correspondence

* Section 4.2, intrinsic renewal times $\mathcal{S}^X = \{S^X_n : n \in \mathbb{Z}\}$ and
  Equation in Pierre Collet and Servet Martínez, `obsres6.7.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section IntrinsicTwoSidedRenewals

variable {I E : Type*}

private lemma inr_getRight_eq {α β : Type*} {x : α ⊕ β} (hx : x.isRight) :
    Sum.inr (x.getRight hx) = x := by cases x <;> [simp at hx; rfl]

private lemma not_isLeft_and_isRight {α β : Type*} {x : α ⊕ β} (hl : x.isLeft)
    (hr : x.isRight) : False := by cases x <;> simp at hl hr

/-- Full-measure event on `ℤ → I ⊕ E` where the chain visits `I` infinitely often in both the
future and the past. -/
@[expose] def goodTwoSidedXSet (I E : Type*) : Set (ℤ → I ⊕ E) :=
  {x | (∀ M : ℤ, ∃ t : ℤ, M ≤ t ∧ (x t).isLeft) ∧
    (∀ M : ℤ, ∃ t : ℤ, t ≤ M ∧ (x t).isLeft)}

theorem goodTwoSidedXSet_def (I E : Type*) :
    goodTwoSidedXSet I E =
      {x | (∀ M : ℤ, ∃ t : ℤ, M ≤ t ∧ (x t).isLeft) ∧
        (∀ M : ℤ, ∃ t : ℤ, t ≤ M ∧ (x t).isLeft)} := rfl

@[simp]
theorem mem_goodTwoSidedXSet_iff {x : ℤ → I ⊕ E} :
    x ∈ goodTwoSidedXSet I E ↔
      (∀ M : ℤ, ∃ t : ℤ, M ≤ t ∧ (x t).isLeft) ∧
      (∀ M : ℤ, ∃ t : ℤ, t ≤ M ∧ (x t).isLeft) := Iff.rfl

theorem measurableSet_goodTwoSidedXSet [Countable I] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] :
    MeasurableSet (goodTwoSidedXSet I E) := by
  have hleft : ∀ t : ℤ, MeasurableSet {x : ℤ → I ⊕ E | (x t).isLeft} := fun t ↦
    ((show {a : I ⊕ E | a.isLeft} = ⋃ i : I, {(.inl i : I ⊕ E)} from by
      ext a; cases a <;> simp) ▸
      MeasurableSet.iUnion fun i ↦ measurableSet_singleton (.inl i : I ⊕ E)).preimage
      (measurable_pi_apply t)
  rw [show goodTwoSidedXSet I E =
      (⋂ M : ℤ, ⋃ t : ℤ, ⋃ (_ : M ≤ t), {x | (x t).isLeft}) ∩
        (⋂ M : ℤ, ⋃ t : ℤ, ⋃ (_ : t ≤ M), {x | (x t).isLeft}) by ext x; simp [goodTwoSidedXSet_def]]
  exact (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun t ↦
      MeasurableSet.iUnion fun _ ↦ hleft t).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun t ↦
      MeasurableSet.iUnion fun _ ↦ hleft t)

/-- Lower bound `f 0 + m ≤ f m` for a strictly monotone integer sequence. -/
theorem strictMono_int_pos_bound {f : ℤ → ℤ} (hf : StrictMono f) (m : ℕ) :
    f 0 + m ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih => have := hf (show (m : ℤ) < (m + 1 : ℕ) by omega); omega

/-- Upper bound `f (-m) ≤ f 0 - m` for a strictly monotone integer sequence. -/
theorem strictMono_int_neg_bound {f : ℤ → ℤ} (hf : StrictMono f) (m : ℕ) :
    f (-m) ≤ f 0 - m := by
  induction m with
  | zero => simp
  | succ m ih => have := hf (show -((m + 1 : ℕ) : ℤ) < -(m : ℤ) by omega); omega

private theorem twoSidedProcess_mem_goodTwoSidedXSet {ω : ℕ × (ℤ → RenewalStage I E)} :
    (fun t : ℤ ↦ twoSidedProcess t ω) ∈ goodTwoSidedXSet I E := by
  have hf := twoSidedRenewalTime_strictMono ω.2 ω.1
  refine ⟨fun M ↦ ?_, fun M ↦ ?_⟩
  · have hb := strictMono_int_pos_bound hf (M - twoSidedRenewalTime 0 ω.2 ω.1).natAbs
    refine ⟨twoSidedRenewalTime (M - twoSidedRenewalTime 0 ω.2 ω.1).natAbs ω.2 ω.1, by omega, ?_⟩
    dsimp only; rw [twoSidedProcess_renewalTime]; simp
  · have hb := strictMono_int_neg_bound hf (twoSidedRenewalTime 0 ω.2 ω.1 - M).natAbs
    refine ⟨twoSidedRenewalTime (-(twoSidedRenewalTime 0 ω.2 ω.1 - M).natAbs) ω.2 ω.1, by omega, ?_⟩
    dsimp only; rw [twoSidedProcess_renewalTime]; simp

/-- Under `twoSidedChainLaw`, almost every path visits `I` infinitely often in both directions. -/
theorem twoSidedChainLaw_goodTwoSidedXSet_compl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    twoSidedChainLaw hP hstat hpi.isProbDist (goodTwoSidedXSet I E)ᶜ = 0 := by
  let Φ : ℕ × (ℤ → RenewalStage I E) → (ℤ → I ⊕ E) := fun ω t ↦ twoSidedProcess t ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess t
  rw [← (twoSidedProcess_hasLaw_twoSidedChainLaw hP hstat hpi hH1 hH2).map_eq,
    Measure.map_apply hΦ measurableSet_goodTwoSidedXSet.compl]
  have hemp : Φ ⁻¹' (goodTwoSidedXSet I E)ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact twoSidedProcess_mem_goodTwoSidedXSet
  rw [hemp, measure_empty]

private noncomputable def natFindGe {α : Type*} (a : ℕ) (P : α → ℕ → Prop) (x : α) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, a ≤ k ∧ P x k then Nat.find h else a

private theorem le_natFindGe {α : Type*} (a : ℕ) (P : α → ℕ → Prop) (x : α) :
    a ≤ natFindGe a P x := by
  classical
  rw [natFindGe]; split_ifs with h <;> [exact (Nat.find_spec h).1; exact le_rfl]

private theorem natFindGe_spec {α : Type*} {a : ℕ} {P : α → ℕ → Prop} {x : α}
    (h : ∃ k : ℕ, a ≤ k ∧ P x k) : P x (natFindGe a P x) := by
  classical
  rw [natFindGe, dite_eq_left_of_eq_true (eq_true h)]; exact (Nat.find_spec h).2

private theorem natFindGe_min {α : Type*} {a k : ℕ} {P : α → ℕ → Prop} {x : α}
    (hak : a ≤ k) (hk : P x k) : natFindGe a P x ≤ k := by
  classical
  have h : ∃ j : ℕ, a ≤ j ∧ P x j := ⟨k, hak, hk⟩
  rw [natFindGe, dite_eq_left_of_eq_true (eq_true h)]; exact Nat.find_min' h ⟨hak, hk⟩

private theorem natFindGe_congr {α : Type*} {a : ℕ} {P₁ P₂ : α → ℕ → Prop} {x : α}
    (h : ∀ k, P₁ x k ↔ P₂ x k) : natFindGe a P₁ x = natFindGe a P₂ x := by
  classical
  simp only [natFindGe, h]

/-- Ordered nonnegative visit times `0 ≤ S^X_0 < S^X_1 < ...` of `x : ℤ → I ⊕ E` to `I`. -/
noncomputable def posRenewalX (x : ℤ → I ⊕ E) : ℕ → ℕ
  | 0 => natFindGe 0 (fun y t ↦ (y (t : ℤ)).isLeft) x
  | m + 1 => posRenewalX x m + natFindGe 1 (fun y k ↦ (y ((posRenewalX x m + k : ℕ) : ℤ)).isLeft) x

/-- Negated ordered negative visit times `1 ≤ -S^X_{-1} < -S^X_{-2} < ...` of `x` to `I`. -/
noncomputable def negRenewalX (x : ℤ → I ⊕ E) : ℕ → ℕ
  | 0 => natFindGe 1 (fun y k ↦ (y (-(k : ℤ))).isLeft) x
  | m + 1 =>
    negRenewalX x m + natFindGe 1 (fun y k ↦ (y (-((negRenewalX x m + k : ℕ) : ℤ))).isLeft) x

/-- Intrinsic two-sided renewal sequence `(S^X_n : n ∈ ℤ)` recording the ordered visits of
`x : ℤ → I ⊕ E` to the visible set `I`. -/
noncomputable def twoSidedRenewalTimeX (n : ℤ) (x : ℤ → I ⊕ E) : ℤ :=
  if 0 ≤ n then (posRenewalX x n.toNat : ℤ) else -(negRenewalX x ((-n - 1).toNat) : ℤ)

theorem twoSidedRenewalTimeX_def (n : ℤ) (x : ℤ → I ⊕ E) :
    twoSidedRenewalTimeX n x =
      if 0 ≤ n then (posRenewalX x n.toNat : ℤ)
      else -(negRenewalX x ((-n - 1).toNat) : ℤ) := by rw [twoSidedRenewalTimeX]

private theorem posRenewalX_strictMono (x : ℤ → I ⊕ E) : StrictMono (posRenewalX x) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    change posRenewalX x m < posRenewalX x m + natFindGe 1 _ x
    have := le_natFindGe 1 (fun (y : ℤ → I ⊕ E) k ↦ (y ((posRenewalX x m + k : ℕ) : ℤ)).isLeft) x
    omega

private theorem one_le_negRenewalX (x : ℤ → I ⊕ E) (m : ℕ) : 1 ≤ negRenewalX x m := by
  induction m with
  | zero => exact le_natFindGe 1 _ x
  | succ m _ =>
    change 1 ≤ negRenewalX x m + natFindGe 1 _ x
    have := le_natFindGe 1
      (fun (y : ℤ → I ⊕ E) k ↦ (y (-((negRenewalX x m + k : ℕ) : ℤ))).isLeft) x
    omega

private theorem negRenewalX_strictMono (x : ℤ → I ⊕ E) : StrictMono (negRenewalX x) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    change negRenewalX x m < negRenewalX x m + natFindGe 1 _ x
    have := le_natFindGe 1
      (fun (y : ℤ → I ⊕ E) k ↦ (y (-((negRenewalX x m + k : ℕ) : ℤ))).isLeft) x
    omega

theorem twoSidedRenewalTimeX_zero_le (x : ℤ → I ⊕ E) :
    0 ≤ twoSidedRenewalTimeX 0 x := by rw [twoSidedRenewalTimeX_def]; simp

theorem twoSidedRenewalTimeX_neg_one_le (x : ℤ → I ⊕ E) :
    twoSidedRenewalTimeX (-1) x ≤ -1 := by
  rw [twoSidedRenewalTimeX_def]
  simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, neg_neg, sub_self, Int.toNat_zero]
  have := one_le_negRenewalX x 0; omega

theorem twoSidedRenewalTimeX_strictMono (x : ℤ → I ⊕ E) :
    StrictMono fun n : ℤ ↦ twoSidedRenewalTimeX n x := by
  refine strictMono_int_of_lt_succ fun n ↦ ?_
  rw [twoSidedRenewalTimeX_def, twoSidedRenewalTimeX_def]
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [hn, hn1, ↓reduceIte]
    exact Int.ofNat_lt.mpr (posRenewalX_strictMono x (by omega))
  · by_cases hne : n = -1
    · subst hne
      simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, show (-1 : ℤ) + 1 = 0 by omega,
        le_refl, neg_neg, sub_self, Int.toNat_zero]
      have := one_le_negRenewalX x 0; omega
    · have hn1 : ¬ (0 ≤ n + 1) := by omega
      simp only [hn, hn1, ↓reduceIte]
      have hlt := negRenewalX_strictMono x (show (-(n + 1) - 1).toNat < (-n - 1).toNat by omega)
      omega

private theorem posRenewalX_isLeft {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E) (m : ℕ) :
    (x (posRenewalX x m : ℤ)).isLeft := by
  cases m with
  | zero =>
    obtain ⟨t, ht0, htl⟩ := hx.1 0
    exact natFindGe_spec (a := 0) (P := fun (y : ℤ → I ⊕ E) t ↦ (y (t : ℤ)).isLeft)
      ⟨t.toNat, Nat.zero_le _, by rwa [Int.toNat_of_nonneg ht0]⟩
  | succ m =>
    obtain ⟨t, ht1, htl⟩ := hx.1 ((posRenewalX x m : ℤ) + 1)
    exact natFindGe_spec (a := 1)
      (P := fun (y : ℤ → I ⊕ E) k ↦ (y ((posRenewalX x m + k : ℕ) : ℤ)).isLeft)
      ⟨(t - posRenewalX x m).toNat, by omega, by
        rwa [show ((posRenewalX x m + (t - posRenewalX x m).toNat : ℕ) : ℤ) = t by
          push_cast; omega]⟩

private theorem negRenewalX_isLeft {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E) (m : ℕ) :
    (x (-(negRenewalX x m : ℤ))).isLeft := by
  cases m with
  | zero =>
    obtain ⟨t, ht0, htl⟩ := hx.2 (-1)
    exact natFindGe_spec (a := 1) (P := fun (y : ℤ → I ⊕ E) k ↦ (y (-(k : ℤ))).isLeft)
      ⟨(-t).toNat, by omega, by rwa [show -((-t).toNat : ℤ) = t by omega]⟩
  | succ m =>
    obtain ⟨t, ht1, htl⟩ := hx.2 (-((negRenewalX x m : ℤ) + 1))
    exact natFindGe_spec (a := 1)
      (P := fun (y : ℤ → I ⊕ E) k ↦ (y (-((negRenewalX x m + k : ℕ) : ℤ))).isLeft)
      ⟨((-t) - negRenewalX x m).toNat, by omega, by
        rwa [show -((negRenewalX x m + ((-t) - negRenewalX x m).toNat : ℕ) : ℤ) = t by
          push_cast; omega]⟩

theorem twoSidedRenewalTimeX_isLeft {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E) (n : ℤ) :
    (x (twoSidedRenewalTimeX n x)).isLeft := by
  rw [twoSidedRenewalTimeX_def]
  split_ifs <;> [exact posRenewalX_isLeft hx _; exact negRenewalX_isLeft hx _]

private theorem isRight_of_not_isLeft {a : I ⊕ E} (h : ¬ a.isLeft) : a.isRight := by
  cases a <;> simp at h ⊢

theorem twoSidedRenewalTimeX_isRight_between {x : ℤ → I ⊕ E} (_hx : x ∈ goodTwoSidedXSet I E)
    {n t : ℤ} (ht1 : twoSidedRenewalTimeX n x < t) (ht2 : t < twoSidedRenewalTimeX (n + 1) x) :
    (x t).isRight := by
  refine isRight_of_not_isLeft fun htl ↦ ?_
  rw [twoSidedRenewalTimeX_def] at ht1; rw [twoSidedRenewalTimeX_def] at ht2
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    simp only [hn, hn1, ↓reduceIte] at ht1 ht2
    set m := n.toNat
    rw [show (n + 1).toNat = m + 1 by omega, posRenewalX] at ht2
    have hle := natFindGe_min (a := 1) (k := (t - posRenewalX x m).toNat) (by omega)
      (P := fun (y : ℤ → I ⊕ E) k ↦ (y ((posRenewalX x m + k : ℕ) : ℤ)).isLeft) (x := x)
      (by rwa [show ((posRenewalX x m + (t - posRenewalX x m).toNat : ℕ) : ℤ) = t by
        push_cast; omega])
    omega
  · by_cases hne : n = -1
    · subst hne
      simp only [show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, show (-1 : ℤ) + 1 = 0 by omega,
        le_refl, neg_neg, sub_self, Int.toNat_zero] at ht1 ht2
      by_cases ht0 : 0 ≤ t
      · have hle := natFindGe_min (a := 0) (k := t.toNat) (Nat.zero_le _)
          (P := fun (y : ℤ → I ⊕ E) u ↦ (y (u : ℤ)).isLeft) (x := x)
          (by rwa [Int.toNat_of_nonneg ht0])
        rw [posRenewalX] at ht2; omega
      · have hle := natFindGe_min (a := 1) (k := (-t).toNat) (by omega)
          (P := fun (y : ℤ → I ⊕ E) k ↦ (y (-(k : ℤ))).isLeft) (x := x)
          (by rwa [show -((-t).toNat : ℤ) = t by omega])
        rw [negRenewalX] at ht1; omega
    · have hn1 : ¬ (0 ≤ n + 1) := by omega
      simp only [hn, hn1, ↓reduceIte] at ht1 ht2
      set m := (-(n + 1) - 1).toNat
      rw [show (-n - 1).toNat = m + 1 by omega, negRenewalX] at ht1
      have h1 := one_le_negRenewalX x m
      have hle := natFindGe_min (a := 1) (k := ((-t) - negRenewalX x m).toNat) (by omega)
        (P := fun (y : ℤ → I ⊕ E) k ↦ (y (-((negRenewalX x m + k : ℕ) : ℤ))).isLeft) (x := x)
        (by rwa [show -((negRenewalX x m + ((-t) - negRenewalX x m).toNat : ℕ) : ℤ) = t by
          push_cast; omega])
      omega

theorem twoSidedRenewalTimeX_zero_eq_iff {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E)
    (r : ℕ) :
    twoSidedRenewalTimeX 0 x = r ↔ (∀ t : ℕ, t < r → (x t).isRight) ∧ (x r).isLeft := by
  constructor
  · intro hr
    refine ⟨fun t ht ↦ twoSidedRenewalTimeX_isRight_between hx (n := -1) ?_ ?_,
      hr ▸ twoSidedRenewalTimeX_isLeft hx 0⟩
    · have := twoSidedRenewalTimeX_neg_one_le x; omega
    · rw [show (-1 : ℤ) + 1 = 0 by omega, hr]; omega
  · rintro ⟨hr, hl⟩
    have h0 := twoSidedRenewalTimeX_zero_le x
    rcases lt_trichotomy (twoSidedRenewalTimeX 0 x) (r : ℤ) with hlt | heq | hgt
    · have hrt := hr (twoSidedRenewalTimeX 0 x).toNat (by omega)
      rw [Int.toNat_of_nonneg h0] at hrt
      exact False.elim (not_isLeft_and_isRight (twoSidedRenewalTimeX_isLeft hx 0) hrt)
    · exact heq
    · exact False.elim (not_isLeft_and_isRight hl
        (twoSidedRenewalTimeX_isRight_between hx (n := -1) (t := (r : ℤ))
          (by have := twoSidedRenewalTimeX_neg_one_le x; omega)
          (by rw [show (-1 : ℤ) + 1 = 0 by omega]; exact hgt)))

theorem twoSidedRenewalTimeX_neg_one_eq_iff {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E)
    {k : ℕ} (hk : 1 ≤ k) :
    twoSidedRenewalTimeX (-1) x = -(k : ℤ) ↔
      (∀ j : ℕ, 1 ≤ j → j < k → (x (-j)).isRight) ∧ (x (-k)).isLeft := by
  constructor
  · intro hk_eq
    refine ⟨fun j hj1 hj2 ↦ twoSidedRenewalTimeX_isRight_between hx (n := -1)
      (by rw [hk_eq]; omega) ?_, hk_eq ▸ twoSidedRenewalTimeX_isLeft hx (-1)⟩
    have := twoSidedRenewalTimeX_zero_le x; rw [show (-1 : ℤ) + 1 = 0 by omega]; omega
  · rintro ⟨hr, hl⟩
    have h1 := twoSidedRenewalTimeX_neg_one_le x
    rcases lt_trichotomy (twoSidedRenewalTimeX (-1) x) (-(k : ℤ)) with hlt | heq | hgt
    · exact False.elim (not_isLeft_and_isRight hl
        (twoSidedRenewalTimeX_isRight_between hx (n := -1) (t := -(k : ℤ)) hlt
          (by have := twoSidedRenewalTimeX_zero_le x; rw [show (-1 : ℤ) + 1 = 0 by omega]; omega)))
    · exact heq
    · have hrt := hr (-twoSidedRenewalTimeX (-1) x).toNat (by omega) (by omega)
      rw [show -((-twoSidedRenewalTimeX (-1) x).toNat : ℤ) =
        twoSidedRenewalTimeX (-1) x by omega] at hrt
      exact False.elim (not_isLeft_and_isRight (twoSidedRenewalTimeX_isLeft hx (-1)) hrt)

theorem twoSidedRenewalTimeX_eq_of_isLeft {x : ℤ → I ⊕ E} (hx : x ∈ goodTwoSidedXSet I E)
    {n s : ℤ} (hs : twoSidedRenewalTimeX n x = s) {m : ℕ} (hm : 1 ≤ m)
    (hright : ∀ j : ℕ, 1 ≤ j → j < m → (x (s + j)).isRight) (hleft : (x (s + m)).isLeft) :
    twoSidedRenewalTimeX (n + 1) x - twoSidedRenewalTimeX n x = m := by
  have hlt_step : twoSidedRenewalTimeX n x < twoSidedRenewalTimeX (n + 1) x :=
    twoSidedRenewalTimeX_strictMono x (show n < n + 1 by omega)
  rcases lt_trichotomy (twoSidedRenewalTimeX (n + 1) x) (s + m) with hlt | heq | hgt
  · have hrt := hright (twoSidedRenewalTimeX (n + 1) x - s).toNat (by omega) (by omega)
    rw [show s + ((twoSidedRenewalTimeX (n + 1) x - s).toNat : ℤ) =
      twoSidedRenewalTimeX (n + 1) x by omega] at hrt
    exact False.elim (not_isLeft_and_isRight (twoSidedRenewalTimeX_isLeft hx (n + 1)) hrt)
  · omega
  · exact False.elim (not_isLeft_and_isRight hleft
      (twoSidedRenewalTimeX_isRight_between hx (by omega) hgt))

private theorem twoSidedRenewalTimeX_sub_eq_of_isLeft {x : ℤ → I ⊕ E}
    (hx : x ∈ goodTwoSidedXSet I E) {n s : ℤ} (hs : twoSidedRenewalTimeX (n + 1) x = s)
    {m : ℕ} (hm : 1 ≤ m) (hright : ∀ j : ℕ, 1 ≤ j → j < m → (x (s - j)).isRight)
    (hleft : (x (s - m)).isLeft) :
    twoSidedRenewalTimeX n x = s - m := by
  have hlt_step : twoSidedRenewalTimeX n x < twoSidedRenewalTimeX (n + 1) x :=
    twoSidedRenewalTimeX_strictMono x (show n < n + 1 by omega)
  rcases lt_trichotomy (twoSidedRenewalTimeX n x) (s - m) with hlt | heq | hgt
  · exact False.elim (not_isLeft_and_isRight hleft
      (twoSidedRenewalTimeX_isRight_between hx hlt (by omega)))
  · exact heq
  · have hrt := hright (s - twoSidedRenewalTimeX n x).toNat (by omega) (by omega)
    rw [show s - ((s - twoSidedRenewalTimeX n x).toNat : ℤ) =
      twoSidedRenewalTimeX n x by omega] at hrt
    exact False.elim (not_isLeft_and_isRight (twoSidedRenewalTimeX_isLeft hx n) hrt)

/-- Almost-sure identification of the Palm spliced renewal times `twoSidedRenewalTime` with the
intrinsic renewal sequence `twoSidedRenewalTimeX` of `twoSidedProcess`. -/
theorem twoSidedRenewalTime_eq_twoSidedRenewalTimeX {ω : ℕ × (ℤ → RenewalStage I E)}
    (hω : ω ∈ goodPalmSet I E) (n : ℤ) :
    twoSidedRenewalTime n ω.2 ω.1 = twoSidedRenewalTimeX n (fun t ↦ twoSidedProcess t ω) := by
  let x : ℤ → I ⊕ E := fun t ↦ twoSidedProcess t ω
  have hx : x ∈ goodTwoSidedXSet I E := twoSidedProcess_mem_goodTwoSidedXSet
  have hisRight_bt : ∀ (m t : ℤ),
      twoSidedRenewalTime m ω.2 ω.1 < t → t < twoSidedRenewalTime (m + 1) ω.2 ω.1 →
      (x t).isRight := fun m t h1 h2 ↦ isRight_of_not_isLeft fun htl ↦ by
    obtain ⟨m', hm'⟩ := (twoSidedProcess_isLeft_iff hω t).mp htl
    rw [hm'] at h1 h2
    have hlt1 := (twoSidedRenewalTime_strictMono ω.2 ω.1).lt_iff_lt.mp h1
    have hlt2 := (twoSidedRenewalTime_strictMono ω.2 ω.1).lt_iff_lt.mp h2
    omega
  have h0 : twoSidedRenewalTime 0 ω.2 ω.1 = twoSidedRenewalTimeX 0 x := by
    have h0_nn : 0 ≤ twoSidedRenewalTime 0 ω.2 ω.1 := by
      rw [twoSidedRenewalTime_zero]; have := hω.2.1; omega
    let r : ℕ := (twoSidedRenewalTime 0 ω.2 ω.1).toNat
    have hr_eq : (r : ℤ) = twoSidedRenewalTime 0 ω.2 ω.1 := Int.toNat_of_nonneg h0_nn
    rw [← hr_eq]; symm
    refine (twoSidedRenewalTimeX_zero_eq_iff hx r).mpr ⟨fun t ht ↦ ?_, ?_⟩
    · refine hisRight_bt (-1) t ?_ (by rw [show (-1 : ℤ) + 1 = 0 by omega, ← hr_eq]; omega)
      rw [twoSidedRenewalTime_neg_one]; have := hω.1; omega
    · rw [hr_eq]; exact (twoSidedProcess_isLeft_iff hω _).mpr ⟨0, rfl⟩
  have hneg1 : twoSidedRenewalTime (-1) ω.2 ω.1 = twoSidedRenewalTimeX (-1) x := by
    rw [twoSidedRenewalTime_neg_one]; symm
    refine (twoSidedRenewalTimeX_neg_one_eq_iff hx hω.1).mpr ⟨fun j hj1 hj2 ↦ ?_, ?_⟩
    · refine hisRight_bt (-1) (-(j : ℤ)) (by rw [twoSidedRenewalTime_neg_one]; omega) ?_
      rw [show (-1 : ℤ) + 1 = 0 by omega, twoSidedRenewalTime_zero]; have := hω.2.1; omega
    · rw [← twoSidedRenewalTime_neg_one ω.2 ω.1]
      exact (twoSidedProcess_isLeft_iff hω _).mpr ⟨-1, rfl⟩
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
    clear hn
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
      have heq := twoSidedRenewalTimeX_eq_of_isLeft hx ih.symm (one_le_stageGap (ω.2 (k : ℤ)))
        (fun j hj1 hj2 ↦ hisRight_bt (k : ℤ) (twoSidedRenewalTime (k : ℤ) ω.2 ω.1 + j)
          (by omega) (by rw [twoSidedRenewalTime_add_one]; omega))
        (by rw [← twoSidedRenewalTime_add_one]
            exact (twoSidedProcess_isLeft_iff hω _).mpr ⟨(k : ℤ) + 1, rfl⟩)
      dsimp only [x] at heq
      rw [twoSidedRenewalTime_add_one, ih, ← heq]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, -1 - (k : ℤ) = n := ⟨(-n - 1).toNat, by omega⟩
    clear hn
    induction k with
    | zero => simpa using hneg1
    | succ k ih =>
      have hsucc : (-1 - ((k + 1 : ℕ) : ℤ)) + 1 = -1 - (k : ℤ) := by push_cast; ring
      have hrt := twoSidedRenewalTime_add_one ω.2 ω.1 (-1 - ((k + 1 : ℕ) : ℤ))
      rw [hsucc] at hrt
      have heq := twoSidedRenewalTimeX_sub_eq_of_isLeft hx (n := -1 - ((k + 1 : ℕ) : ℤ))
        (by rw [hsucc]; exact ih.symm) (one_le_stageGap (ω.2 (-1 - ((k + 1 : ℕ) : ℤ))))
        (fun j hj1 hj2 ↦ hisRight_bt (-1 - ((k + 1 : ℕ) : ℤ))
          (twoSidedRenewalTime (-1 - (k : ℤ)) ω.2 ω.1 - j)
          (by rw [hrt]; omega) (by rw [hsucc]; omega))
        (by rw [show twoSidedRenewalTime (-1 - (k : ℤ)) ω.2 ω.1 -
              (stageGap (ω.2 (-1 - ((k + 1 : ℕ) : ℤ))) : ℤ) =
              twoSidedRenewalTime (-1 - ((k + 1 : ℕ) : ℤ)) ω.2 ω.1 by omega]
            exact (twoSidedProcess_isLeft_iff hω _).mpr ⟨-1 - ((k + 1 : ℕ) : ℤ), rfl⟩)
      dsimp only [x] at heq
      rw [heq, hrt]; ring

private theorem measurableSet_isLeft_at [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (t : ℤ) :
    MeasurableSet {x : ℤ → I ⊕ E | (x t).isLeft} := by
  have hp : ((fun x : ℤ → I ⊕ E ↦ (x t).isLeft) ⁻¹' {true}) = {x | (x t).isLeft} := by ext x; simp
  rw [← hp]; exact (measurableSet_singleton true).preimage
    ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply t))

private theorem measurable_natFindGe {α : Type*} [MeasurableSpace α] (a : ℕ)
    (P : α → ℕ → Prop) (hP : ∀ k, MeasurableSet {x | P x k}) :
    Measurable (natFindGe a P) := by
  classical
  refine measurable_to_countable fun x₀ ↦ ?_
  let r := natFindGe a P x₀
  have har : a ≤ r := le_natFindGe a P x₀
  change MeasurableSet {x | natFindGe a P x = r}
  rcases eq_or_lt_of_le har with hEq | hLt
  · rw [← hEq]
    have heq : {x | natFindGe a P x = a} =
        {x | P x a} ∪ (⋃ k ∈ Set.Ici a, {x | P x k})ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_Ici]
      rw [natFindGe]; split_ifs with h
      · exact ⟨fun h0 ↦ Or.inl (h0 ▸ (Nat.find_spec h).2), fun h1 ↦ h1.elim
          (fun ha ↦ le_antisymm (Nat.find_min' h ⟨le_rfl, ha⟩) (Nat.find_spec h).1)
          (fun hno ↦ absurd h fun ⟨k, hk, hpk⟩ ↦ hno ⟨k, hk, hpk⟩)⟩
      · exact ⟨fun _ ↦ Or.inr fun ⟨k, hk, hpk⟩ ↦ h ⟨k, hk, hpk⟩, fun _ ↦ rfl⟩
    rw [heq]
    exact (hP a).union (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hP k).compl
  · have heq : {x | natFindGe a P x = r} =
        (⋂ j ∈ Finset.Ico a r, {x | P x j}ᶜ) ∩ {x | P x r} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
        Set.mem_compl_iff]
      constructor
      · intro hr; rw [natFindGe] at hr; split_ifs at hr with h
        · exact ⟨fun j hj hpj ↦ Nat.find_min h (by omega) ⟨hj.1, hpj⟩, hr ▸ (Nat.find_spec h).2⟩
        · omega
      · rintro ⟨hr, hPr⟩
        have h : ∃ k, a ≤ k ∧ P x k := ⟨r, by omega, hPr⟩
        rw [natFindGe]; split_ifs
        refine le_antisymm (Nat.find_min' h ⟨by omega, hPr⟩) ?_
        by_contra hlt
        exact hr (Nat.find h) ⟨(Nat.find_spec h).1, not_le.mp hlt⟩ (Nat.find_spec h).2
    rw [heq]; exact (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl).inter (hP r)

private theorem measurable_natFindGe_step {α : Type*} [MeasurableSpace α] {g : α → ℕ}
    (hg : Measurable g) (Q : α → ℕ → ℕ → Prop) (hQ : ∀ s k, MeasurableSet {x | Q x s k}) :
    Measurable fun x ↦ g x + natFindGe 1 (fun y k ↦ Q y (g y) k) x := by
  refine measurable_to_countable fun x₀ ↦ ?_
  let r := g x₀ + natFindGe 1 (fun y k ↦ Q y (g y) k) x₀
  change MeasurableSet {x | g x + natFindGe 1 (fun y k ↦ Q y (g y) k) x = r}
  have heq : {x | g x + natFindGe 1 (fun y k ↦ Q y (g y) k) x = r} =
      ⋃ s ∈ Finset.range r,
        ({x | g x = s} ∩ {x | natFindGe 1 (fun y k ↦ Q y s k) x = r - s}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    constructor
    · intro hx
      have h1 := le_natFindGe 1 (fun y k ↦ Q y (g y) k) x
      refine ⟨g x, by omega, rfl, ?_⟩
      rw [natFindGe_congr (P₂ := fun y k ↦ Q y (g x) k) (fun _ ↦ Iff.rfl)] at hx; omega
    · rintro ⟨s, hsr, rfl, hbody⟩
      rw [natFindGe_congr (P₂ := fun y k ↦ Q y (g x) k) (fun _ ↦ Iff.rfl)]; omega
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun s _ ↦ ((measurableSet_singleton s).preimage hg).inter
    ((measurableSet_singleton (r - s)).preimage (measurable_natFindGe 1 _ (hQ s)))

private theorem measurable_posRenewalX [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (m : ℕ) :
    Measurable fun x : ℤ → I ⊕ E ↦ posRenewalX x m := by
  induction m with
  | zero =>
    exact (show (fun x : ℤ → I ⊕ E ↦ posRenewalX x 0) =
      natFindGe 0 (fun y t ↦ (y (t : ℤ)).isLeft) from rfl) ▸
      measurable_natFindGe 0 _ fun t ↦ measurableSet_isLeft_at (t : ℤ)
  | succ m ih =>
    exact (show (fun x : ℤ → I ⊕ E ↦ posRenewalX x (m + 1)) = fun x ↦ posRenewalX x m +
      natFindGe 1 (fun y k ↦ (y ((posRenewalX y m + k : ℕ) : ℤ)).isLeft) x from rfl) ▸
      measurable_natFindGe_step ih (fun y s k ↦ (y ((s + k : ℕ) : ℤ)).isLeft)
        fun s k ↦ measurableSet_isLeft_at ((s + k : ℕ) : ℤ)

private theorem measurable_negRenewalX [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (m : ℕ) :
    Measurable fun x : ℤ → I ⊕ E ↦ negRenewalX x m := by
  induction m with
  | zero =>
    exact (show (fun x : ℤ → I ⊕ E ↦ negRenewalX x 0) =
      natFindGe 1 (fun y k ↦ (y (-(k : ℤ))).isLeft) from rfl) ▸
      measurable_natFindGe 1 _ fun k ↦ measurableSet_isLeft_at (-(k : ℤ))
  | succ m ih =>
    exact (show (fun x : ℤ → I ⊕ E ↦ negRenewalX x (m + 1)) = fun x ↦ negRenewalX x m +
      natFindGe 1 (fun y k ↦ (y (-((negRenewalX y m + k : ℕ) : ℤ))).isLeft) x from rfl) ▸
      measurable_natFindGe_step ih (fun y s k ↦ (y (-((s + k : ℕ) : ℤ))).isLeft)
        fun s k ↦ measurableSet_isLeft_at (-((s + k : ℕ) : ℤ))

/-- Measurability of the intrinsic two-sided renewal times `twoSidedRenewalTimeX n`. -/
theorem measurable_twoSidedRenewalTimeX [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] (n : ℤ) :
    Measurable (twoSidedRenewalTimeX (I := I) (E := E) n) := by
  by_cases hn : 0 ≤ n
  · have heq : twoSidedRenewalTimeX (I := I) (E := E) n =
        fun x ↦ (posRenewalX x n.toNat : ℤ) := funext fun x ↦ by
      simp [twoSidedRenewalTimeX_def, hn]
    rw [heq]; exact measurable_from_top.comp (measurable_posRenewalX (I := I) (E := E) n.toNat)
  · have heq : twoSidedRenewalTimeX (I := I) (E := E) n =
        fun x ↦ -(negRenewalX x ((-n - 1).toNat) : ℤ) := funext fun x ↦ by
      simp [twoSidedRenewalTimeX_def, hn]
    rw [heq]; exact (measurable_from_top.comp
      (measurable_negRenewalX (I := I) (E := E) ((-n - 1).toNat))).neg

end IntrinsicTwoSidedRenewals

section TwoSidedPalmDivergence

variable {I E : Type*}

private theorem measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S A : Set α} (hS : μ Sᶜ = 0) : μ (S ∩ A) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc
    μ A ≤ μ ((S ∩ A) ∪ Sᶜ) := measure_mono fun x hx ↦ by by_cases hs : x ∈ S <;> simp [hs, hx]
    _ ≤ μ (S ∩ A) + μ Sᶜ := measure_union_le _ _
    _ = μ (S ∩ A) := by rw [hS, add_zero]

/-- Measurability of `{x | x (twoSidedRenewalTimeX n x + c) = a}`. -/
theorem measurableSet_eval_twoSidedRenewalTimeX [Finite I] [Finite E]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (n : ℤ) (c : ℤ) (a : I ⊕ E) :
    MeasurableSet {x : ℤ → I ⊕ E | x (twoSidedRenewalTimeX n x + c) = a} := by
  have heq : {x : ℤ → I ⊕ E | x (twoSidedRenewalTimeX n x + c) = a} =
      ⋃ s : ℤ, ({x : ℤ → I ⊕ E | twoSidedRenewalTimeX n x = s} ∩ {x | x (s + c) = a}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨twoSidedRenewalTimeX n x, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦
    ((measurableSet_singleton s).preimage (measurable_twoSidedRenewalTimeX n)).inter
      ((measurableSet_singleton a).preimage (measurable_pi_apply (s + c)))

/-- Measurability of `{ω | twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + c) ω = a}`. -/
theorem measurableSet_eval_twoSidedRenewalTime [Finite I] [Finite E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    (n : ℤ) (c : ℤ) (a : I ⊕ E) :
    MeasurableSet {ω : ℕ × (ℤ → RenewalStage I E) |
      twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + c) ω = a} := by
  have heq : {ω : ℕ × (ℤ → RenewalStage I E) |
        twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1 + c) ω = a} =
      ⋃ s : ℤ, ({ω | twoSidedRenewalTime n ω.2 ω.1 = s} ∩
        {ω | twoSidedProcess (s + c) ω = a}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨twoSidedRenewalTime n ω.2 ω.1, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦
    ((measurableSet_singleton s).preimage (measurable_twoSidedRenewalTime n)).inter
      ((measurableSet_singleton a).preimage (measurable_twoSidedProcess (s + c)))

/-- Bridge transferring measurable renewal/process event probabilities between `twoSidedChainLaw`
and `palmStageMeasure` via `twoSidedProcess_hasLaw_twoSidedChainLaw` on `goodPalmSet`. -/
theorem twoSidedChainLaw_eq_palmStageMeasure_of_goodPalmSet [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    {A : Set (ℤ → I ⊕ E)} (hA : MeasurableSet A)
    {B : Set (ℕ × (ℤ → RenewalStage I E))}
    (hiff : ∀ ω ∈ goodPalmSet I E, (fun t ↦ twoSidedProcess t ω) ∈ A ↔ ω ∈ B) :
    twoSidedChainLaw hP hstat hpi.isProbDist A = palmStageMeasure hP hstat hpi hH1 B := by
  let Φ : ℕ × (ℤ → RenewalStage I E) → (ℤ → I ⊕ E) := fun ω t ↦ twoSidedProcess t ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun t ↦ measurable_twoSidedProcess t
  rw [← (twoSidedProcess_hasLaw_twoSidedChainLaw hP hstat hpi hH1 hH2).map_eq,
    Measure.map_apply hΦ hA]
  conv_lhs => rw [← measure_inter_eq_of_compl_null (palmStageMeasure_good_compl hP hstat hpi hH1)]
  conv_rhs => rw [← measure_inter_eq_of_compl_null (palmStageMeasure_good_compl hP hstat hpi hH1)]
  congr 1; ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun ⟨hg, hA'⟩ ↦ ⟨hg, (hiff ω hg).mp hA'⟩, fun ⟨hg, hB'⟩ ↦ ⟨hg, (hiff ω hg).mpr hB'⟩⟩

private theorem strictMono_tendsto_atTop {f : ℤ → ℤ} (hf : StrictMono f) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨((B - f 0).natAbs : ℤ), fun n hn ↦ by
      have hb := strictMono_int_pos_bound hf (B - f 0).natAbs
      have hm := hf.monotone hn
      omega⟩

private theorem strictMono_tendsto_atBot {f : ℤ → ℤ} (hf : StrictMono f) :
    Filter.Tendsto f Filter.atBot Filter.atBot :=
  Filter.tendsto_atBot_atBot.mpr fun B ↦
    ⟨-((f 0 - B).natAbs : ℤ), fun n hn ↦ by
      have hb := strictMono_int_neg_bound hf (f 0 - B).natAbs
      have hm := hf.monotone hn
      omega⟩

/-- Bidirectional divergence `S_n → +∞` as `n → +∞` and `S_n → -∞` as `n → -∞`
for the Palm spliced renewal sequence. -/
theorem twoSidedRenewalTime_tendsto_atTop (ω : ℕ × (ℤ → RenewalStage I E)) :
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) Filter.atTop Filter.atTop :=
  strictMono_tendsto_atTop (twoSidedRenewalTime_strictMono ω.2 ω.1)

/-- Bidirectional divergence `S_n → -∞` as `n → -∞`. -/
theorem twoSidedRenewalTime_tendsto_atBot (ω : ℕ × (ℤ → RenewalStage I E)) :
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) Filter.atBot Filter.atBot :=
  strictMono_tendsto_atBot (twoSidedRenewalTime_strictMono ω.2 ω.1)

/-- Bidirectional divergence `S^X_n → +∞` as `n → +∞`. -/
theorem twoSidedRenewalTimeX_tendsto_atTop (x : ℤ → I ⊕ E) :
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atTop Filter.atTop :=
  strictMono_tendsto_atTop (twoSidedRenewalTimeX_strictMono x)

/-- Bidirectional divergence `S^X_n → -∞` as `n → -∞`. -/
theorem twoSidedRenewalTimeX_tendsto_atBot (x : ℤ → I ⊕ E) :
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atBot Filter.atBot :=
  strictMono_tendsto_atBot (twoSidedRenewalTimeX_strictMono x)

/-- Equation: `ℙ(lim_{n → ∞} S_n = ∞, lim_{n → -∞} S_n = -∞) = 1` on
`goodPalmSet I E`, where `S_n` genuinely enumerates all visits of `twoSidedProcess` to `I`. -/
theorem palmStageMeasure_renewalTime_tendsto_eq_one [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    palmStageMeasure hP hstat hpi hH1
      {ω | ω ∈ goodPalmSet I E ∧
        (∀ n : ℤ, (twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1) ω).isLeft) ∧
        StrictMono (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) ∧
        Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1)
          Filter.atBot Filter.atBot} = 1 := by
  let S : Set (ℕ × (ℤ → RenewalStage I E)) := {ω | ω ∈ goodPalmSet I E ∧
    (∀ n : ℤ, (twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1) ω).isLeft) ∧
    StrictMono (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) ∧
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTime n ω.2 ω.1) Filter.atBot Filter.atBot}
  have hsub : goodPalmSet I E ⊆ S := fun ω hω ↦
    ⟨hω, fun n ↦ by rw [twoSidedProcess_renewalTime]; simp, twoSidedRenewalTime_strictMono ω.2 ω.1,
      twoSidedRenewalTime_tendsto_atTop ω, twoSidedRenewalTime_tendsto_atBot ω⟩
  have hgood_one : palmStageMeasure hP hstat hpi hH1 (goodPalmSet I E) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_goodPalmSet).mp
      (palmStageMeasure_good_compl hP hstat hpi hH1)
  exact le_antisymm prob_le_one (hgood_one ▸ measure_mono hsub)

/-- Equation for the intrinsic renewal times `twoSidedRenewalTimeX` under
`twoSidedChainLaw`, verifying that `twoSidedRenewalTimeX` genuinely enumerates the visible visit
times of `x` in `goodTwoSidedXSet I E` on an event of probability `1`. -/
theorem twoSidedChainLaw_renewalTimeX_tendsto_eq_one [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    twoSidedChainLaw hP hstat hpi.isProbDist
      {x | x ∈ goodTwoSidedXSet I E ∧
        (∀ n : ℤ, (x (twoSidedRenewalTimeX n x)).isLeft) ∧
        StrictMono (fun n : ℤ ↦ twoSidedRenewalTimeX n x) ∧
        Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atBot Filter.atBot} = 1 := by
  let S : Set (ℤ → I ⊕ E) := {x | x ∈ goodTwoSidedXSet I E ∧
    (∀ n : ℤ, (x (twoSidedRenewalTimeX n x)).isLeft) ∧
    StrictMono (fun n : ℤ ↦ twoSidedRenewalTimeX n x) ∧
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℤ ↦ twoSidedRenewalTimeX n x) Filter.atBot Filter.atBot}
  have hsub : goodTwoSidedXSet I E ⊆ S := fun x hx ↦
    ⟨hx, fun n ↦ twoSidedRenewalTimeX_isLeft hx n, twoSidedRenewalTimeX_strictMono x,
      twoSidedRenewalTimeX_tendsto_atTop x, twoSidedRenewalTimeX_tendsto_atBot x⟩
  have hgood_one : twoSidedChainLaw hP hstat hpi.isProbDist (goodTwoSidedXSet I E) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_goodTwoSidedXSet).mp
      (twoSidedChainLaw_goodTwoSidedXSet_compl hP hstat hpi hH1 hH2)
  exact le_antisymm prob_le_one (hgood_one ▸ measure_mono hsub)

end TwoSidedPalmDivergence

end Papers.arxiv_2402_14019
