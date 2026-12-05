module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some properties of selectively
   star-ccc spaces", arXiv:2409.15726, https://arxiv.org/abs/2409.15726. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.LinearContinuum
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2409_15726.SarkhelTopology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational

/-!
# Lexicographic-Square Witnesses and Long-Ray / Long-Line Sarkhel Examples

This module instantiates the general Sarkhel refinement topologies of
`Papers/arxiv_2409_15726/SarkhelTopology.lean` on `TopologicalSpace.LexUnitSquare`,
`OpenLongRay`, and `ClosedLongLine` to formalize Section 3 of Yuan Sun, *Some properties of
selectively star-ccc spaces* (`arXiv:2409.15726`).

## Main declarations

- `exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one` and
  `exists_t2Space_firstCountable_isStarLindelof_two_counterexample`:
  unconditional constructions on `TopologicalSpace.LexUnitSquare` ($[0, 1] \times_{\mathrm{lex}}
  [0, 1]$) of a Hausdorff first-countable $1$-SL (hence selectively $2$-star-ccc) space that is not
  selectively $1$-star-ccc, and of a Hausdorff first-countable $2$-SL (hence selectively
  $3$-star-ccc) space that is neither selectively $2$-star-ccc, nor weakly strongly
  $1$-star-Lindelöf, nor DCCC.
- `Papers.arxiv_2409_15726.OpenLongRay`, `Papers.arxiv_2409_15726.ClosedLongLine`,
  `Papers.arxiv_2409_15726.IsLongRaySarkhelPartition`,
  `Papers.arxiv_2409_15726.IsLongLineSarkhelPartition`,
  `Papers.arxiv_2409_15726.not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne`,
  `Papers.arxiv_2409_15726.isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne`,
  `Papers.arxiv_2409_15726.not_ssl_and_not_starCCC_one_closedLongLine_sarkhelPrimeOne`,
  `Papers.arxiv_2409_15726.not_isStarLindelof_one_openLongRay_sarkhelOne`,
  `Papers.arxiv_2409_15726.not_isStarLindelof_two_openLongRay_sarkhelTwo`: the open long ray
  $[0, \omega_1) \times_{\mathrm{lex}} [0, 1)$ and compact closed long line $[0, \omega_1]$ with
  their order topologies, existence of admissible dense partitions, and analysis of $(X, \tau_1')$,
  $(Y, \tau_1)$, and $(Y, \tau_2)$.

## Source correspondence

- Section 3 (`main.tex`, lines 242–291):
  - Example 3.3 (, `lines 246–262`): `ClosedLongLine`,
    `exists_isLongLineSarkhelPartition`, `t2Space_closedLongLine_sarkhelPrimeOne`,
    `not_isSelectivelyStarCCC_one_closedLongLine_sarkhelPrimeOne`,
    `not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne`,
    `isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne`,
    `not_ssl_and_not_starCCC_one_closedLongLine_sarkhelPrimeOne`.
  - Example 3.4 (, `lines 266–290`):
    `exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one`,
    `exists_t2Space_firstCountable_isStarLindelof_two_counterexample`.

## Formalization Notes

- In Example 3.3 (, `main.tex`, lines 246–262, `arXiv:2409.15726`), the closed long
  line $(X, \tau)$ is partitioned into dense pieces with $0$ and limit ordinals placed in $A_2$,
  and the $2$-piece refinement $(X, \tau_1')$ is shown not to be selectively $1$-star-ccc via the
  open cover $\mathcal{U} = \{E_2\} \cup \{(x_\alpha, y_\alpha) : \alpha < \omega_1\}$. Placing $0$
  and limit ordinals in $A_2$ also refutes $1$-SSL via the same cover $\mathcal{U}$
  (`not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne`), and for *every* $2$-piece
  dense partition `IsDensePartition A`, $1$-SSL implies selectively $1$-star-ccc on
  `(ClosedLongLine, τ_1')` (`isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne`,
  `not_ssl_and_not_starCCC_one_closedLongLine_sarkhelPrimeOne`).
- In Example 3.4 (, `main.tex`, lines 266–288, `arXiv:2409.15726`), the proof applies
  the Sarkhel constructions $\tau_1$ and $\tau_2$ to the open long ray $Y$ built on $[0, \omega_1)$
  and argues in Claims 2 and 3 that $(Y, \tau_1)$ is $1$-SL and $(Y, \tau_2)$ is $2$-SL because
  $(Y, \tau)$ is $1$-SL. In fact, for every admissible dense partition of `OpenLongRay`,
  `(OpenLongRay, τ_1)` is not $1$-SL (`not_isStarLindelof_one_openLongRay_sarkhelOne`) and
  `(OpenLongRay, τ_2)` is not $2$-SL (`not_isStarLindelof_two_openLongRay_sarkhelTwo`). Replacing
  the base $(Y, \tau)$ by `TopologicalSpace.LexUnitSquare` makes the covering argument go through
  verbatim while preserving the uncountable vertical interval family.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

open scoped Function

namespace Papers.arxiv_2409_15726

/-! ### Euclidean dense $\mathbb{Q} + k\sqrt{2}$ partitions and `LexUnitSquare` counterexamples -/

section LexSquareWitnesses

private def ratSqrtTwoCoset (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ q : ℚ, x = (q : ℝ) + (k : ℝ) * Real.sqrt 2}

private lemma pairwise_disjoint_ratSqrtTwoCoset :
    Pairwise (Disjoint on ratSqrtTwoCoset) := by
  intro k₁ k₂ hne
  refine disjoint_left.mpr fun x (hq₁ : x ∈ ratSqrtTwoCoset k₁) (hq₂ : x ∈ ratSqrtTwoCoset k₂) ↦ ?_
  obtain ⟨q₁, hq₁⟩ := hq₁
  obtain ⟨q₂, hq₂⟩ := hq₂
  let d : ℚ := (k₁ : ℚ) - (k₂ : ℚ)
  have hd : (d : ℝ) ≠ 0 := by
    rw [Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, sub_ne_zero]
    exact Nat.cast_injective.ne hne
  have hmul : (d : ℝ) * Real.sqrt 2 = ((q₂ - q₁ : ℚ) : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_sub]
    linarith [hq₁, hq₂]
  have hsqrt : Real.sqrt 2 = (((q₂ - q₁) / d : ℚ) : ℝ) := by
    rw [Rat.cast_div, eq_div_iff hd]
    linarith [hmul]
  exact irrational_sqrt_two.ne_rat ((q₂ - q₁) / d) hsqrt

private lemma dense_ratSqrtTwoCoset (k : ℕ) : Dense (ratSqrtTwoCoset k) := by
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  let c : ℝ := (k : ℝ) * Real.sqrt 2
  have hpre : IsOpen ((fun y : ℝ ↦ y + c) ⁻¹' U) := hUo.preimage (continuous_add_const c)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hpre ⟨x - c, by simpa [c] using hxU⟩
  exact ⟨(q : ℝ) + c, hq, ⟨q, rfl⟩⟩

private def realDensePartition (m : ℕ) (k : Fin (m + 1)) : Set ℝ :=
  if k = Fin.last m then (⋃ j : Fin m, ratSqrtTwoCoset j.1)ᶜ else ratSqrtTwoCoset k.1

private lemma iUnion_realDensePartition (m : ℕ) :
    (⋃ k : Fin (m + 1), realDensePartition m k) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : ∃ j : Fin m, x ∈ ratSqrtTwoCoset j.1
  · obtain ⟨j, hxj⟩ := hx
    refine ⟨j.castSucc, ?_⟩
    have hne : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
    simpa [realDensePartition, hne] using hxj
  · refine ⟨Fin.last m, ?_⟩
    simpa [realDensePartition] using hx

private lemma pairwise_disjoint_realDensePartition (m : ℕ) :
    Pairwise (Disjoint on realDensePartition m) := by
  have hlast : ∀ k : Fin (m + 1), k ≠ Fin.last m →
      Disjoint (realDensePartition m (Fin.last m)) (realDensePartition m k) := fun k hne ↦ by
    have hklt : k.1 < m := Nat.lt_of_le_of_ne (Fin.le_last k) (Fin.val_ne_of_ne hne)
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hx₁' : x ∉ ⋃ j : Fin m, ratSqrtTwoCoset j.1 := by simpa [realDensePartition] using hx₁
    have hx₂' : x ∈ ratSqrtTwoCoset k.1 := by simpa [realDensePartition, hne] using hx₂
    exact hx₁' (mem_iUnion.mpr ⟨⟨k.1, hklt⟩, hx₂'⟩)
  intro k₁ k₂ hne
  by_cases h₁ : k₁ = Fin.last m
  · subst h₁; exact hlast k₂ hne.symm
  · by_cases h₂ : k₂ = Fin.last m
    · subst h₂; exact (hlast k₁ hne).symm
    · refine disjoint_left.mpr fun x hx₁ hx₂ ↦
        (pairwise_disjoint_ratSqrtTwoCoset (Fin.val_ne_of_ne hne)).le_bot
          ⟨by simpa [realDensePartition, h₁] using hx₁,
           by simpa [realDensePartition, h₂] using hx₂⟩

private lemma dense_realDensePartition (m : ℕ) (k : Fin (m + 1)) :
    Dense (realDensePartition m k) := by
  by_cases hk : k = Fin.last m
  · subst hk
    refine (dense_ratSqrtTwoCoset m).mono fun x hx ↦ ?_
    simp only [realDensePartition, ↓reduceIte, mem_compl_iff, mem_iUnion, not_exists]
    intro j
    exact (pairwise_disjoint_ratSqrtTwoCoset (Nat.ne_of_lt j.2).symm).notMem_of_mem_left hx
  · simpa [realDensePartition, hk] using dense_ratSqrtTwoCoset k.1

/-- Concrete $2$-piece partition of $\mathbb{R}$ into $\mathbb{Q}$ and $\mathbb{R} \setminus
\mathbb{Q}$. -/
def ratIrratPartition (k : Fin 2) : Set ℝ :=
  if k = 0 then Set.range ((↑) : ℚ → ℝ) else (Set.range ((↑) : ℚ → ℝ))ᶜ

/-- The partition of $\mathbb{R}$ into rationals and irrationals is a dense partition. -/
theorem isDensePartition_ratIrratPartition : IsDensePartition ratIrratPartition := by
  refine ⟨eq_univ_iff_forall.mpr fun x ↦ ?_, fun k₁ k₂ hne ↦ ?_, fun k ↦ ?_⟩
  · by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
    · exact mem_iUnion.mpr ⟨0, by simpa [ratIrratPartition] using hx⟩
    · exact mem_iUnion.mpr ⟨1, by simpa [ratIrratPartition] using hx⟩
  · fin_cases k₁ <;> fin_cases k₂
    · exact (hne rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hne rfl).elim
  · fin_cases k
    · exact Rat.denseRange_cast
    · refine (dense_ratSqrtTwoCoset 1).mono fun x hx ⟨q, hq⟩ ↦
        (pairwise_disjoint_ratSqrtTwoCoset (by decide : 0 ≠ 1)).le_bot
          ⟨⟨q, by simpa using hq.symm⟩, hx⟩

/-- Every $m + 1 \ge 1$ admits a dense $(m + 1)$-piece partition of $\mathbb{R}$. -/
theorem exists_isDensePartition_real (m : ℕ) :
    ∃ (A : Fin (m + 1) → Set ℝ), IsDensePartition A :=
  ⟨realDensePartition m, iUnion_realDensePartition m,
    pairwise_disjoint_realDensePartition m, dense_realDensePartition m⟩

private def lexSquarePartition (m : ℕ) (k : Fin (m + 1)) : Set LexUnitSquare :=
  if k = Fin.last m then
    {p | (p.snd : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∨ (p.snd : ℝ) ∈ realDensePartition m (Fin.last m)}
  else
    {p | (p.snd : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p.snd : ℝ) ∈ realDensePartition m k}

private lemma isDensePartition_lexSquarePartition (m : ℕ) :
    IsDensePartition (lexSquarePartition m) := by
  rw [isDensePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hp : (p.snd : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨k, hpk⟩ := mem_iUnion.mp (iUnion_realDensePartition m ▸ mem_univ (p.snd : ℝ))
      by_cases hk : k = Fin.last m
      · subst hk
        exact ⟨Fin.last m, by simp [lexSquarePartition, hpk]⟩
      · refine ⟨k, ?_⟩
        simp only [lexSquarePartition, hk, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hp, hpk⟩
    · refine ⟨Fin.last m, ?_⟩
      simp only [lexSquarePartition, ↓reduceIte, mem_ofPred_eq]
      exact Or.inl hp
  · have hlast : ∀ k : Fin (m + 1), k ≠ Fin.last m →
        Disjoint (lexSquarePartition m (Fin.last m)) (lexSquarePartition m k) := fun k hne ↦
      disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        have hp₂' : (p.snd : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (p.snd : ℝ) ∈ realDensePartition m k := by
          simpa [lexSquarePartition, hne] using hp₂
        rcases (by simpa [lexSquarePartition] using hp₁ :
            (p.snd : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∨
              (p.snd : ℝ) ∈ realDensePartition m (Fin.last m)) with hnot | hmem
        · exact hnot hp₂'.1
        · exact (pairwise_disjoint_realDensePartition m hne.symm).le_bot ⟨hmem, hp₂'.2⟩
    intro k₁ k₂ hne
    by_cases h₁ : k₁ = Fin.last m
    · subst h₁; exact hlast k₂ hne.symm
    · by_cases h₂ : k₂ = Fin.last m
      · subst h₂; exact (hlast k₁ hne).symm
      · refine disjoint_left.mpr fun p hp₁ hp₂ ↦
          (pairwise_disjoint_realDensePartition m hne).le_bot
            ⟨(by simpa [lexSquarePartition, h₁] using hp₁ : _ ∧ _).2,
             (by simpa [lexSquarePartition, h₂] using hp₂ : _ ∧ _).2⟩
  · intro k
    rw [dense_iff_inter_open]
    intro U hUo ⟨p, hpU⟩
    by_cases hy : p.snd < 1
    · have hp_top : p < LexUnitSquare.mk p.fst 1 := LexUnitSquare.lt_iff.2 (.inr ⟨rfl, hy⟩)
      obtain ⟨q, hpq, hqU⟩ := (nhdsGE_basis_of_exists_gt ⟨_, hp_top⟩).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hpU))
      let q' : LexUnitSquare := min q (LexUnitSquare.mk p.fst 1)
      have hpq' : p < q' := lt_min hpq hp_top
      have hfst : q'.fst = p.fst := le_antisymm
        ((LexUnitSquare.le_iff.1 (min_le_right q _)).elim (·.le) (·.1.le))
        ((LexUnitSquare.lt_iff.1 hpq').elim (·.le) fun h ↦ by change p.fst ≤ q'.fst; exact h.1.le)
      have hsnd : (p.snd : ℝ) < (q'.snd : ℝ) :=
        (LexUnitSquare.lt_iff.1 hpq').elim (fun h ↦ absurd hfst h.ne')
          fun h ↦ Subtype.coe_lt_coe.mpr h.2
      obtain ⟨r, ⟨hr1, hr2⟩, hrk⟩ := (dense_realDensePartition m k).inter_open_nonempty
        (Set.Ioo (p.snd : ℝ) (q'.snd : ℝ)) isOpen_Ioo
        ⟨((p.snd : ℝ) + (q'.snd : ℝ)) / 2, by linarith, by linarith⟩
      have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt p.snd.2.1 hr1, lt_of_lt_of_le hr2 q'.snd.2.2⟩
      let pt : LexUnitSquare := LexUnitSquare.mk p.fst ⟨r, hr01.1.le, hr01.2.le⟩
      have hpt_gt : p < pt := LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hr1⟩)
      have hpt_lt : pt < q' :=
        LexUnitSquare.lt_iff.2 (.inr ⟨hfst.symm, Subtype.mk_lt_mk.mpr hr2⟩)
      refine ⟨pt, hqU ⟨hpt_gt.le, lt_of_lt_of_le hpt_lt (min_le_left _ _)⟩, ?_⟩
      by_cases hk : k = Fin.last m
      · subst hk; simp [lexSquarePartition, pt, hrk]
      · simp only [lexSquarePartition, hk, ↓reduceIte, mem_ofPred_eq, pt, LexUnitSquare.snd_mk]
        exact ⟨hr01, hrk⟩
    · have hy1 : (p.snd : ℝ) = 1 := le_antisymm p.snd.2.2 (not_lt.mp hy)
      have hp_bot : LexUnitSquare.mk p.fst 0 < p :=
        LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.coe_lt_coe.mp (by simp [hy1])⟩)
      obtain ⟨q, hqp, hqU⟩ := (nhdsLE_basis_of_exists_lt ⟨_, hp_bot⟩).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hpU))
      let q' : LexUnitSquare := max (LexUnitSquare.mk p.fst 0) q
      have hq'p : q' < p := max_lt hp_bot hqp
      have hfst : q'.fst = p.fst := le_antisymm
        ((LexUnitSquare.lt_iff.1 hq'p).elim (·.le) (·.1.le))
        ((LexUnitSquare.le_iff.1 (le_max_left _ q)).elim (·.le)
          fun h ↦ by change (LexUnitSquare.mk p.fst 0).fst ≤ q'.fst; exact h.1.le)
      have hsnd : (q'.snd : ℝ) < (p.snd : ℝ) :=
        (LexUnitSquare.lt_iff.1 hq'p).elim (fun h ↦ absurd hfst h.ne)
          fun h ↦ Subtype.coe_lt_coe.mpr h.2
      obtain ⟨r, ⟨hr1, hr2⟩, hrk⟩ := (dense_realDensePartition m k).inter_open_nonempty
        (Set.Ioo (q'.snd : ℝ) (p.snd : ℝ)) isOpen_Ioo
        ⟨((q'.snd : ℝ) + (p.snd : ℝ)) / 2, by linarith, by linarith⟩
      have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt q'.snd.2.1 hr1, lt_of_lt_of_le hr2 p.snd.2.2⟩
      let pt : LexUnitSquare := LexUnitSquare.mk p.fst ⟨r, hr01.1.le, hr01.2.le⟩
      have hpt_gt : q' < pt := LexUnitSquare.lt_iff.2 (.inr ⟨hfst, Subtype.mk_lt_mk.mpr hr1⟩)
      have hpt_lt : pt < p := LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hr2⟩)
      refine ⟨pt, hqU ⟨lt_of_le_of_lt (le_max_right _ _) hpt_gt, hpt_lt.le⟩, ?_⟩
      by_cases hk : k = Fin.last m
      · subst hk; simp [lexSquarePartition, pt, hrk]
      · simp only [lexSquarePartition, hk, ↓reduceIte, mem_ofPred_eq, pt, LexUnitSquare.snd_mk]
        exact ⟨hr01, hrk⟩

private noncomputable def lexVerticalFiber (s : Set.Icc (0 : ℝ) 1) : Set LexUnitSquare :=
  Set.Ioo (LexUnitSquare.mk s 0) (LexUnitSquare.mk s 1)

private lemma not_countable_unitInterval : ¬ Countable (Set.Icc (0 : ℝ) 1) := by
  intro hcnt
  have hset : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.mpr hcnt
  exact absurd (Cardinal.Real.Icc_countable_iff.mp hset) (by norm_num)

private lemma lexVerticalFiber_open_nonempty (s : Set.Icc (0 : ℝ) 1) :
    IsOpen (lexVerticalFiber s) ∧ (lexVerticalFiber s).Nonempty := by
  refine ⟨isOpen_Ioo, ⟨LexUnitSquare.mk s ⟨1 / 2, by norm_num⟩, ?_, ?_⟩⟩
  · exact LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr (by norm_num)⟩)
  · exact LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr (by norm_num)⟩)

private lemma pairwise_disjoint_lexVerticalFiber :
    Pairwise (Disjoint on lexVerticalFiber) := by
  intro s₁ s₂ hne
  refine disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
  have hfst : ∀ {s : Set.Icc (0 : ℝ) 1}, p ∈ lexVerticalFiber s → p.fst = s := by
    intro s hp
    rcases LexUnitSquare.lt_iff.1 hp.1 with hlt | ⟨heq, _⟩
    · rcases LexUnitSquare.lt_iff.1 hp.2 with hlt' | ⟨heq', _⟩
      · exact absurd (hlt.trans hlt') (lt_irrefl _)
      · exact absurd (heq' ▸ hlt) (lt_irrefl _)
    · exact heq.symm
  exact (hfst hp₁).symm.trans (hfst hp₂)

private lemma compl_lexSquarePartition_last_subset (m : ℕ) :
    (lexSquarePartition m (Fin.last m))ᶜ ⊆ ⋃ s, lexVerticalFiber s := by
  intro p hp
  have hp01 : (p.snd : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    by_contra hnot
    refine hp ?_
    simp only [lexSquarePartition, ↓reduceIte, mem_ofPred_eq]
    exact Or.inl hnot
  refine mem_iUnion.mpr ⟨p.fst, ?_, ?_⟩
  · exact LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.coe_lt_coe.mp hp01.1⟩)
  · exact LexUnitSquare.lt_iff.2 (.inr ⟨rfl, Subtype.coe_lt_coe.mp hp01.2⟩)

/-- Unconditional separation witness: there exists a nonempty Hausdorff first-countable topological
space that is $1$-star-Lindelöf (and hence selectively $2$-star-ccc) but not selectively
$1$-star-ccc, constructed via the $3$-piece Sarkhel topology on `TopologicalSpace.LexUnitSquare`. -/
theorem exists_t2Space_firstCountable_isStarLindelof_one_not_isSelectivelyStarCCC_one :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ FirstCountableTopology X ∧ Nonempty X ∧
      IsStarLindelof 1 X ∧ IsSelectivelyStarCCC 2 X ∧ ¬ IsSelectivelyStarCCC 1 X := by
  have hA := isDensePartition_lexSquarePartition 2
  refine ⟨SarkhelSpace 1 LexUnitSquare (lexSquarePartition 2), inferInstance,
    t2Space_sarkhelSpace hA.iUnion_eq_univ,
    firstCountableTopology_sarkhelSpace hA.iUnion_eq_univ hA.pairwiseDisjoint,
    inferInstance,
    isStarLindelof_one_sarkhelSpace_of_compactSpace hA,
    isSelectivelyStarCCC_two_sarkhelSpace hA,
    not_isSelectivelyStarCCC_one_sarkhelSpace hA not_countable_unitInterval
      lexVerticalFiber_open_nonempty pairwise_disjoint_lexVerticalFiber
      (compl_lexSquarePartition_last_subset 2)⟩

/-- Unconditional separation witness: there exists a nonempty Hausdorff first-countable topological
space that is $2$-star-Lindelöf (and hence selectively $3$-star-ccc) but is neither selectively
$2$-star-ccc, nor weakly strongly $1$-star-Lindelöf, nor DCCC, constructed via the $5$-piece Sarkhel
topology on `TopologicalSpace.LexUnitSquare`. -/
theorem exists_t2Space_firstCountable_isStarLindelof_two_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ FirstCountableTopology X ∧ Nonempty X ∧
      IsStarLindelof 2 X ∧ IsSelectivelyStarCCC 3 X ∧
      ¬ IsSelectivelyStarCCC 2 X ∧ ¬ IsWeaklyStronglyStarLindelof 1 X ∧ ¬ HasDCCC X := by
  have hA := isDensePartition_lexSquarePartition 4
  refine ⟨SarkhelSpace 2 LexUnitSquare (lexSquarePartition 4), inferInstance,
    t2Space_sarkhelSpace hA.iUnion_eq_univ,
    firstCountableTopology_sarkhelSpace hA.iUnion_eq_univ hA.pairwiseDisjoint,
    inferInstance,
    isStarLindelof_two_sarkhelSpace_of_compactSpace hA,
    isSelectivelyStarCCC_three_sarkhelSpace hA,
    not_isSelectivelyStarCCC_two_sarkhelSpace hA not_countable_unitInterval
      lexVerticalFiber_open_nonempty pairwise_disjoint_lexVerticalFiber
      (compl_lexSquarePartition_last_subset 4),
    not_isWeaklyStronglyStarLindelof_one_sarkhelSpace hA not_countable_unitInterval
      lexVerticalFiber_open_nonempty pairwise_disjoint_lexVerticalFiber
      (compl_lexSquarePartition_last_subset 4),
    not_hasDCCC_sarkhelSpace hA not_countable_unitInterval
      lexVerticalFiber_open_nonempty pairwise_disjoint_lexVerticalFiber
      (compl_lexSquarePartition_last_subset 4)⟩

end LexSquareWitnesses

/-! ### The open long ray $[0, \omega_1) \times_{\mathrm{lex}} [0, 1)$ and closed long line -/

/-- The **open long ray** $[0, \omega_1) \times_{\mathrm{lex}} [0, 1)$, defined as the lexicographic
product of `TopologicalSpace.FirstUncountableOrdinal` and `Set.Ico (0 : ℝ) 1` equipped with its
intrinsic order topology. -/
def OpenLongRay : Type 1 :=
  TopologicalSpace.FirstUncountableOrdinal ×ₗ Set.Ico (0 : ℝ) 1

/-- Definitional equation for `OpenLongRay`. -/
theorem openLongRay_def :
    OpenLongRay = (TopologicalSpace.FirstUncountableOrdinal ×ₗ Set.Ico (0 : ℝ) 1) := rfl

namespace OpenLongRay

/-- Construct a point of `OpenLongRay` from an ordinal coordinate $< \omega_1$ and a fractional
coordinate in $[0, 1)$. -/
def mk (α : TopologicalSpace.FirstUncountableOrdinal) (t : Set.Ico (0 : ℝ) 1) : OpenLongRay :=
  toLex (α, t)

/-- Definitional equation for `OpenLongRay.mk`. -/
theorem mk_def (α : TopologicalSpace.FirstUncountableOrdinal) (t : Set.Ico (0 : ℝ) 1) :
    mk α t = toLex (α, t) := rfl

/-- Ordinal coordinate projection `OpenLongRay → TopologicalSpace.FirstUncountableOrdinal`. -/
def ord (p : OpenLongRay) : TopologicalSpace.FirstUncountableOrdinal := (ofLex p).1

/-- Definitional equation for `OpenLongRay.ord`. -/
theorem ord_def (p : OpenLongRay) : p.ord = (ofLex p).1 := rfl

/-- Fractional coordinate projection `OpenLongRay → Set.Ico (0 : ℝ) 1`. -/
def frac (p : OpenLongRay) : Set.Ico (0 : ℝ) 1 := (ofLex p).2

/-- Definitional equation for `OpenLongRay.frac`. -/
theorem frac_def (p : OpenLongRay) : p.frac = (ofLex p).2 := rfl

/-- The ordinal coordinate of `OpenLongRay.mk α t` is `α`. -/
@[simp, grind =]
theorem ord_mk (α : TopologicalSpace.FirstUncountableOrdinal) (t : Set.Ico (0 : ℝ) 1) :
    (mk α t).ord = α := rfl

/-- The fractional coordinate of `OpenLongRay.mk α t` is `t`. -/
@[simp, grind =]
theorem frac_mk (α : TopologicalSpace.FirstUncountableOrdinal) (t : Set.Ico (0 : ℝ) 1) :
    (mk α t).frac = t := rfl

/-- Reconstructing a point of `OpenLongRay` from its coordinates recovers the point. -/
@[simp, grind =]
theorem mk_ord_frac (p : OpenLongRay) : mk p.ord p.frac = p := rfl

/-- Coordinatewise extensionality on `OpenLongRay`. -/
@[ext]
theorem ext {p q : OpenLongRay} (h₁ : p.ord = q.ord) (h₂ : p.frac = q.frac) : p = q :=
  Prod.ext h₁ h₂

/-- Lexicographic linear order on `OpenLongRay`. -/
noncomputable instance instLinearOrder : LinearOrder OpenLongRay :=
  inferInstanceAs (LinearOrder (TopologicalSpace.FirstUncountableOrdinal ×ₗ Set.Ico (0 : ℝ) 1))

/-- Coordinate characterization of `≤` on `OpenLongRay`. -/
@[simp, grind =]
theorem le_iff {p q : OpenLongRay} :
    p ≤ q ↔ p.ord < q.ord ∨ p.ord = q.ord ∧ p.frac ≤ q.frac :=
  Prod.Lex.le_iff

/-- Coordinate characterization of `<` on `OpenLongRay`. -/
@[simp, grind =]
theorem lt_iff {p q : OpenLongRay} :
    p < q ↔ p.ord < q.ord ∨ p.ord = q.ord ∧ p.frac < q.frac :=
  Prod.Lex.lt_iff

private lemma zero_lt_aleph_one_ord :
    (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]
  exact Ordinal.omega_pos 1

/-- Bottom element `(0, 0)` on `OpenLongRay`. -/
noncomputable instance instOrderBot : OrderBot OpenLongRay where
  bot := mk ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩ ⟨0, le_rfl, zero_lt_one⟩
  bot_le p := by
    rw [le_iff]
    rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{0}) ≤ (p.ord : Ordinal.{0})) with heq | hlt
    · exact Or.inr ⟨Subtype.ext heq, p.frac.2.1⟩
    · exact Or.inl hlt

/-- Default inhabitant `⊥` on `OpenLongRay`. -/
noncomputable instance instInhabited : Inhabited OpenLongRay := ⟨⊥⟩

/-- `OpenLongRay` is nontrivial. -/
instance instNontrivial : Nontrivial OpenLongRay :=
  ⟨⟨⊥, mk ⟨0, zero_lt_aleph_one_ord⟩ ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by
      have hfrac : (0 : ℝ) = 1 / 2 := congrArg (fun p : OpenLongRay ↦ (p.frac : ℝ)) h
      norm_num at hfrac⟩⟩

/-- Order topology on `OpenLongRay` induced by its lexicographic linear order. -/
noncomputable instance instTopologicalSpace : TopologicalSpace OpenLongRay :=
  Preorder.topology OpenLongRay

/-- `OpenLongRay` carries the order topology of its lexicographic order. -/
instance instOrderTopology : OrderTopology OpenLongRay := ⟨rfl⟩

/-- `OpenLongRay` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space OpenLongRay := inferInstance

private lemma isCountablyGenerated_nhdsGE (p : OpenLongRay) :
    (𝓝[≥] p).IsCountablyGenerated := by
  let mid : Set.Ico (0 : ℝ) 1 :=
    ⟨((p.frac : ℝ) + 1) / 2, by linarith [p.frac.2.1], by linarith [p.frac.2.2]⟩
  have hp_mid : p < mk p.ord mid :=
    lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr (by
      change (p.frac : ℝ) < ((p.frac : ℝ) + 1) / 2
      linarith [p.frac.2.2])⟩)
  let seq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
    ⟨(p.frac : ℝ) + (1 - (p.frac : ℝ)) / (n + 2 : ℝ),
      by linarith [p.frac.2.1, div_pos (sub_pos.mpr p.frac.2.2) (by positivity : (0 : ℝ) < n + 2)],
      by linarith [div_lt_self (sub_pos.mpr p.frac.2.2) (by linarith : (1 : ℝ) < (n : ℝ) + 2)]⟩
  have hbasis : (𝓝[≥] p).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ Set.Ico p (mk p.ord (seq n))) := by
    refine (nhdsGE_basis_of_exists_gt ⟨_, hp_mid⟩).to_hasBasis (fun u hpu ↦ ?_)
      (fun n _ ↦ ⟨mk p.ord (seq n), lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr <| by
        change (p.frac : ℝ) < (p.frac : ℝ) + (1 - (p.frac : ℝ)) / (n + 2 : ℝ)
        linarith [div_pos (sub_pos.mpr p.frac.2.2) (by positivity : (0 : ℝ) < n + 2)]⟩),
        Subset.rfl⟩)
    rcases lt_iff.1 hpu with hlt | ⟨heq, hlt⟩
    · exact ⟨0, trivial, Ico_subset_Ico_right (le_iff.2 (.inl hlt))⟩
    · have hgap : 0 < (u.frac : ℝ) - (p.frac : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
      obtain ⟨n, hn⟩ := exists_nat_gt ((1 - (p.frac : ℝ)) / ((u.frac : ℝ) - (p.frac : ℝ)))
      have hn' : (1 - (p.frac : ℝ)) / (n + 2 : ℝ) < (u.frac : ℝ) - (p.frac : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have hn2 : (1 - (p.frac : ℝ)) / ((u.frac : ℝ) - (p.frac : ℝ)) < (n : ℝ) + 2 := by
          linarith
        have hmul := (div_lt_iff₀ hgap).mp hn2
        linarith
      refine ⟨n, trivial, Ico_subset_Ico_right (le_iff.2 (.inr ⟨heq, Subtype.mk_le_mk.mpr ?_⟩))⟩
      change (p.frac : ℝ) + (1 - (p.frac : ℝ)) / (n + 2 : ℝ) ≤ (u.frac : ℝ)
      linarith
  exact HasCountableBasis.isCountablyGenerated ⟨hbasis, to_countable _⟩

private lemma countable_Iio_firstUncountableOrdinal
    (α : TopologicalSpace.FirstUncountableOrdinal) :
    Countable ↥(Set.Iio α) := by
  have hcard : (α : Ordinal.{0}).card ≤ Cardinal.aleph0 := by
    have hlt : (α : Ordinal.{0}).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp α.2
    exact Cardinal.lt_aleph_one_iff.mp hlt
  have hmk : Cardinal.mk ↥(Set.Iio (α : Ordinal.{0})) ≤
      Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]
    exact hcard
  let emb : ↥(Set.Iio α) → ↥(Set.Iio (α : Ordinal.{0})) := fun β ↦ ⟨β.1.1, β.2⟩
  have hinj : Function.Injective emb := fun β₁ β₂ h ↦ by
    have hval : (β₁.1 : Ordinal.{0}) = (β₂.1 : Ordinal.{0}) := congrArg (fun x ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have : Countable ↥(Set.Iio (α : Ordinal.{0})) :=
    Cardinal.mk_le_aleph0_iff.mp (hmk.trans_eq Cardinal.lift_aleph0)
  exact Function.Injective.countable hinj

private lemma isCountablyGenerated_nhdsLE (p : OpenLongRay) :
    (𝓝[≤] p).IsCountablyGenerated := by
  by_cases ht : (0 : ℝ) < (p.frac : ℝ)
  · have hp_bot : mk p.ord ⟨0, le_rfl, zero_lt_one⟩ < p :=
      lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr ht⟩)
    let seq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
      ⟨(p.frac : ℝ) - (p.frac : ℝ) / (n + 2 : ℝ),
        by linarith [div_le_self p.frac.2.1 (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
        by linarith [p.frac.2.2, div_pos ht (by positivity : (0 : ℝ) < n + 2)]⟩
    have hbasis : (𝓝[≤] p).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ Set.Ioc (mk p.ord (seq n)) p) := by
      refine (nhdsLE_basis_of_exists_lt ⟨_, hp_bot⟩).to_hasBasis (fun u hup ↦ ?_)
        (fun n _ ↦ ⟨mk p.ord (seq n), lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr <| by
          change (p.frac : ℝ) - (p.frac : ℝ) / (n + 2 : ℝ) < (p.frac : ℝ)
          linarith [div_pos ht (by positivity : (0 : ℝ) < n + 2)]⟩), Subset.rfl⟩)
      rcases lt_iff.1 hup with hlt | ⟨heq, hlt⟩
      · exact ⟨0, trivial, Ioc_subset_Ioc_left (le_iff.2 (.inl hlt))⟩
      · have hgap : 0 < (p.frac : ℝ) - (u.frac : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
        obtain ⟨n, hn⟩ := exists_nat_gt ((p.frac : ℝ) / ((p.frac : ℝ) - (u.frac : ℝ)))
        have hn' : (p.frac : ℝ) / (n + 2 : ℝ) < (p.frac : ℝ) - (u.frac : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          have hn2 : (p.frac : ℝ) / ((p.frac : ℝ) - (u.frac : ℝ)) < (n : ℝ) + 2 := by linarith
          have hmul := (div_lt_iff₀ hgap).mp hn2
          linarith
        refine ⟨n, trivial, Ioc_subset_Ioc_left (le_iff.2 (.inr ⟨?_, Subtype.mk_le_mk.mpr ?_⟩))⟩
        · exact heq
        · change (u.frac : ℝ) ≤ (p.frac : ℝ) - (p.frac : ℝ) / (n + 2 : ℝ)
          linarith
    exact HasCountableBasis.isCountablyGenerated ⟨hbasis, to_countable _⟩
  · have ht0 : p.frac = ⟨0, le_rfl, zero_lt_one⟩ :=
      Subtype.ext (le_antisymm (not_lt.mp ht) p.frac.2.1)
    by_cases hα : (0 : Ordinal.{0}) < (p.ord : Ordinal.{0})
    · have hp_bot : ⊥ < p := lt_iff.2 (.inl hα)
      have : Countable ↥(Set.Iio p.ord) := countable_Iio_firstUncountableOrdinal p.ord
      let fracSeq : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
        ⟨1 - 1 / (n + 2 : ℝ),
          by linarith [div_le_self (zero_le_one' ℝ) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
          by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
      have hbasis : (𝓝[≤] p).HasBasis (fun _ : ↥(Set.Iio p.ord) × ℕ ↦ True)
          (fun q ↦ Set.Ioc (mk q.1.1 (fracSeq q.2)) p) := by
        refine (nhdsLE_basis_of_exists_lt ⟨⊥, hp_bot⟩).to_hasBasis (fun u hup ↦ ?_)
          (fun q _ ↦ ⟨mk q.1.1 (fracSeq q.2), lt_iff.2 (.inl q.1.2), Subset.rfl⟩)
        rcases lt_iff.1 hup with hlt | ⟨_, hlt⟩
        · have hgap : 0 < 1 - (u.frac : ℝ) := sub_pos.mpr u.frac.2.2
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (u.frac : ℝ)))
          have hn' : 1 / ((n : ℝ) + 2) < 1 - (u.frac : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            have hn2 : 1 / (1 - (u.frac : ℝ)) < (n : ℝ) + 2 := by linarith
            have hmul := (div_lt_iff₀ hgap).mp hn2
            linarith
          refine ⟨(⟨u.ord, hlt⟩, n), trivial,
            Ioc_subset_Ioc_left (le_iff.2 (.inr ⟨rfl, Subtype.mk_le_mk.mpr ?_⟩))⟩
          change (u.frac : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)
          linarith
        · rw [ht0] at hlt
          exact absurd (Subtype.coe_lt_coe.mpr hlt) (not_lt_of_ge u.frac.2.1)
      exact HasCountableBasis.isCountablyGenerated ⟨hbasis, to_countable _⟩
    · have hp_eq_bot : p = ⊥ :=
        ext (Subtype.ext (le_antisymm (not_lt.mp hα) (bot_le : (0 : Ordinal.{0}) ≤ _))) ht0
      rw [hp_eq_bot, Iic_bot, nhdsWithin_singleton]
      exact isCountablyGenerated_pure ⊥

/-- `OpenLongRay` is first-countable (`FirstCountableTopology`). -/
instance instFirstCountableTopology : FirstCountableTopology OpenLongRay where
  nhds_generated_countable p := by
    rw [← nhdsLE_sup_nhdsGE]
    have := isCountablyGenerated_nhdsLE p
    have := isCountablyGenerated_nhdsGE p
    infer_instance

end OpenLongRay

/-- Explicit theorem alias: `OpenLongRay` is Hausdorff (`T2Space`). -/
theorem t2Space_openLongRay : T2Space OpenLongRay := inferInstance

/-- Explicit theorem alias: `OpenLongRay` is first-countable (`FirstCountableTopology`). -/
theorem firstCountableTopology_openLongRay : FirstCountableTopology OpenLongRay := inferInstance

/-- The **closed long line** $[0, \omega_1]$ obtained by adjoining a top point $\omega_1$ (`⊤`) to
`OpenLongRay` and equipping the resulting linear order with its intrinsic order topology. -/
def ClosedLongLine : Type 1 := WithTop OpenLongRay

/-- Definitional equation for `ClosedLongLine`. -/
theorem closedLongLine_def : ClosedLongLine = WithTop OpenLongRay := rfl

namespace ClosedLongLine

/-- Canonical order-preserving embedding `OpenLongRay → ClosedLongLine`. -/
def ofRay (p : OpenLongRay) : ClosedLongLine := (p : WithTop OpenLongRay)

/-- Definitional equation for `ClosedLongLine.ofRay`. -/
theorem ofRay_def (p : OpenLongRay) : ofRay p = (p : WithTop OpenLongRay) := rfl

/-- Linear order on `ClosedLongLine`. -/
noncomputable instance instLinearOrder : LinearOrder ClosedLongLine :=
  inferInstanceAs (LinearOrder (WithTop OpenLongRay))

/-- Bounded order on `ClosedLongLine` with bottom `(0, 0)` and top `ω₁`. -/
noncomputable instance instBoundedOrder : BoundedOrder ClosedLongLine :=
  inferInstanceAs (BoundedOrder (WithTop OpenLongRay))

/-- Default inhabitant `⊥` on `ClosedLongLine`. -/
noncomputable instance instInhabited : Inhabited ClosedLongLine := ⟨⊥⟩

/-- `ClosedLongLine` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial ClosedLongLine :=
  ⟨⟨ofRay ⊥, ⊤, WithTop.coe_ne_top⟩⟩

/-- Injectivity of `ClosedLongLine.ofRay`. -/
@[simp, grind =]
theorem ofRay_inj {p q : OpenLongRay} : ofRay p = ofRay q ↔ p = q := WithTop.coe_inj

/-- Order-embedding `≤` characterization for `ClosedLongLine.ofRay`. -/
@[simp, grind =]
theorem ofRay_le_ofRay {p q : OpenLongRay} : ofRay p ≤ ofRay q ↔ p ≤ q := WithTop.coe_le_coe

/-- Strict order-embedding `<` characterization for `ClosedLongLine.ofRay`. -/
@[simp, grind =]
theorem ofRay_lt_ofRay {p q : OpenLongRay} : ofRay p < ofRay q ↔ p < q := WithTop.coe_lt_coe

/-- No point of `OpenLongRay` maps to `⊤ : ClosedLongLine`. -/
@[simp]
theorem ofRay_ne_top (p : OpenLongRay) : ofRay p ≠ (⊤ : ClosedLongLine) := WithTop.coe_ne_top

/-- Every point in the image of `ofRay` is strictly below `⊤ : ClosedLongLine`. -/
@[simp]
theorem ofRay_lt_top (p : OpenLongRay) : ofRay p < (⊤ : ClosedLongLine) := WithTop.coe_lt_top p

/-- Order topology on `ClosedLongLine`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace ClosedLongLine :=
  Preorder.topology ClosedLongLine

/-- `ClosedLongLine` carries the order topology of its linear order. -/
instance instOrderTopology : OrderTopology ClosedLongLine := ⟨rfl⟩

/-- `ClosedLongLine` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space ClosedLongLine := inferInstance

private lemma forall_exists_isGLB (S : Set ClosedLongLine) :
    ∃ i : ClosedLongLine, IsGLB S i := by
  let S₀ : Set OpenLongRay := {p : OpenLongRay | ofRay p ∈ S}
  by_cases hS₀ : S₀.Nonempty
  · let O : Set TopologicalSpace.FirstUncountableOrdinal := OpenLongRay.ord '' S₀
    have hOne : O.Nonempty := hS₀.image OpenLongRay.ord
    let α₀ : TopologicalSpace.FirstUncountableOrdinal := WellFounded.min wellFounded_lt O hOne
    have hα₀_mem : α₀ ∈ O := WellFounded.min_mem wellFounded_lt O hOne
    have hα₀_le : ∀ β ∈ O, α₀ ≤ β := fun β hβ ↦
      not_lt.mp (WellFounded.not_lt_min (r := (· < ·)) wellFounded_lt O hβ)
    let F : Set ℝ := {r : ℝ | ∃ t : Set.Ico (0 : ℝ) 1, (t : ℝ) = r ∧ OpenLongRay.mk α₀ t ∈ S₀}
    obtain ⟨p₀, hp₀S, hp₀ord⟩ := hα₀_mem
    have hFne : F.Nonempty := ⟨(p₀.frac : ℝ), p₀.frac, rfl, by rwa [← hp₀ord, p₀.mk_ord_frac]⟩
    have hFbdd : BddBelow F := ⟨0, fun _ ⟨t, hr, _⟩ ↦ hr ▸ t.2.1⟩
    let r₀ : ℝ := sInf F
    have hr₀_ge : 0 ≤ r₀ := le_csInf hFne fun _ ⟨t, hr, _⟩ ↦ hr ▸ t.2.1
    have hr₀_lt : r₀ < 1 :=
      lt_of_le_of_lt (csInf_le hFbdd ⟨p₀.frac, rfl, by rwa [← hp₀ord, p₀.mk_ord_frac]⟩) p₀.frac.2.2
    let i₀ : OpenLongRay := OpenLongRay.mk α₀ ⟨r₀, hr₀_ge, hr₀_lt⟩
    refine ⟨ofRay i₀, fun x hxS ↦ ?_, fun b hb ↦ ?_⟩
    · cases x using WithTop.recTopCoe with
      | top => exact le_top
      | coe p =>
        change ofRay i₀ ≤ ofRay p
        rw [ofRay_le_ofRay, OpenLongRay.le_iff]
        rcases (hα₀_le p.ord ⟨p, hxS, rfl⟩).lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, Subtype.mk_le_mk.mpr (csInf_le hFbdd ⟨p.frac, rfl, ?_⟩)⟩
          rwa [heq, p.mk_ord_frac]
    · cases b using WithTop.recTopCoe with
      | top =>
        exfalso
        exact not_lt_of_ge (hb hp₀S) (ofRay_lt_top p₀)
      | coe q =>
        change ofRay q ≤ ofRay i₀
        rw [ofRay_le_ofRay, OpenLongRay.le_iff]
        have hqp₀ : q ≤ p₀ := ofRay_le_ofRay.mp (hb hp₀S)
        have hqord : q.ord ≤ α₀ := hp₀ord ▸ (Prod.Lex.monotone_fst _ _ hqp₀)
        rcases hqord.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, Subtype.mk_le_mk.mpr (le_csInf hFne fun r ⟨t, hr, htS⟩ ↦ ?_)⟩
          subst hr
          have hqt : q ≤ OpenLongRay.mk α₀ t := ofRay_le_ofRay.mp (hb htS)
          rcases OpenLongRay.le_iff.1 hqt with hlt' | ⟨_, hle'⟩
          · exact absurd hlt' heq.not_lt
          · exact Subtype.coe_le_coe.mpr hle'
  · refine ⟨⊤, fun x hxS ↦ ?_, fun _ _ ↦ le_top⟩
    cases x using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe p => exact False.elim (hS₀ ⟨p, hxS⟩)

/-- `ClosedLongLine` is compact by the Haar--König compactness theorem. -/
instance instCompactSpace : CompactSpace ClosedLongLine :=
  OrderTopology.compactSpace_iff_forall_exists_isGLB.mpr forall_exists_isGLB

end ClosedLongLine

/-- Explicit theorem alias: `ClosedLongLine` is Hausdorff (`T2Space`). -/
theorem t2Space_closedLongLine : T2Space ClosedLongLine := inferInstance

/-- Explicit theorem alias: `ClosedLongLine` is compact (`CompactSpace`). -/
theorem compactSpace_closedLongLine : CompactSpace ClosedLongLine := inferInstance

/-! ### Admissible Sarkhel partitions and counterexamples on the long line and long ray -/

section LongRayCounterexamples

/-- A $(m + 1)$-piece partition `A : Fin (m + 1) → Set OpenLongRay` is an **admissible Sarkhel
partition** of `OpenLongRay` if it is a dense partition and places $(0, 0)$ as well as every limit
ordinal $(\lambda, 0)$ into the last piece `A (Fin.last m)`. -/
def IsLongRaySarkhelPartition {m : ℕ} (A : Fin (m + 1) → Set OpenLongRay) : Prop :=
  IsDensePartition A ∧
    ∀ α : TopologicalSpace.FirstUncountableOrdinal,
      ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
        OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩ ∈ A (Fin.last m)

/-- Definitional equation for `IsLongRaySarkhelPartition`. -/
theorem isLongRaySarkhelPartition_def {m : ℕ} (A : Fin (m + 1) → Set OpenLongRay) :
    IsLongRaySarkhelPartition A =
      (IsDensePartition A ∧
        ∀ α : TopologicalSpace.FirstUncountableOrdinal,
          ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
            OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩ ∈ A (Fin.last m)) := rfl

/-- Logical characterization of `IsLongRaySarkhelPartition`. -/
@[simp, grind =]
theorem isLongRaySarkhelPartition_iff {m : ℕ} {A : Fin (m + 1) → Set OpenLongRay} :
    IsLongRaySarkhelPartition A ↔
      IsDensePartition A ∧
        ∀ α : TopologicalSpace.FirstUncountableOrdinal,
          ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
            OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩ ∈ A (Fin.last m) := Iff.rfl

/-- A $(m + 1)$-piece partition `A : Fin (m + 1) → Set ClosedLongLine` is an **admissible Sarkhel
partition** of `ClosedLongLine` if it is a dense partition and places $(0, 0)$, every countable
limit ordinal $(\lambda, 0)$, and the top limit ordinal $\omega_1$ (`⊤`) into `A (Fin.last m)`. -/
def IsLongLineSarkhelPartition {m : ℕ} (A : Fin (m + 1) → Set ClosedLongLine) : Prop :=
  IsDensePartition A ∧
    ⊤ ∈ A (Fin.last m) ∧
    ∀ α : TopologicalSpace.FirstUncountableOrdinal,
      ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
        ClosedLongLine.ofRay (OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩) ∈ A (Fin.last m)

/-- Definitional equation for `IsLongLineSarkhelPartition`. -/
theorem isLongLineSarkhelPartition_def {m : ℕ} (A : Fin (m + 1) → Set ClosedLongLine) :
    IsLongLineSarkhelPartition A =
      (IsDensePartition A ∧
        ⊤ ∈ A (Fin.last m) ∧
        ∀ α : TopologicalSpace.FirstUncountableOrdinal,
          ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
            ClosedLongLine.ofRay
              (OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩) ∈ A (Fin.last m)) := rfl

/-- Logical characterization of `IsLongLineSarkhelPartition`. -/
@[simp, grind =]
theorem isLongLineSarkhelPartition_iff {m : ℕ} {A : Fin (m + 1) → Set ClosedLongLine} :
    IsLongLineSarkhelPartition A ↔
      IsDensePartition A ∧
        ⊤ ∈ A (Fin.last m) ∧
        ∀ α : TopologicalSpace.FirstUncountableOrdinal,
          ((α : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (α : Ordinal.{0})) →
            ClosedLongLine.ofRay (OpenLongRay.mk α ⟨0, le_rfl, zero_lt_one⟩) ∈ A (Fin.last m) :=
  Iff.rfl

/-- Every admissible Sarkhel partition of `OpenLongRay` is a dense partition. -/
theorem IsLongRaySarkhelPartition.isDensePartition {m : ℕ}
    {A : Fin (m + 1) → Set OpenLongRay} (hA : IsLongRaySarkhelPartition A) :
    IsDensePartition A := hA.1

/-- Every admissible Sarkhel partition of `ClosedLongLine` is a dense partition. -/
theorem IsLongLineSarkhelPartition.isDensePartition {m : ℕ}
    {A : Fin (m + 1) → Set ClosedLongLine} (hA : IsLongLineSarkhelPartition A) :
    IsDensePartition A := hA.1

private def longRaySamplePartition (m : ℕ) (k : Fin (m + 1)) : Set OpenLongRay :=
  if k = Fin.last m then
    {p | (p.frac : ℝ) = 0 ∨ (p.frac : ℝ) ∈ realDensePartition m (Fin.last m)}
  else
    {p | (p.frac : ℝ) ≠ 0 ∧ (p.frac : ℝ) ∈ realDensePartition m k}

private lemma exists_frac_gt_Ico_subset {U : Set OpenLongRay} (hUo : IsOpen U) {p : OpenLongRay}
    (hpU : p ∈ U) :
    ∃ t₀ : Set.Ico (0 : ℝ) 1, (p.frac : ℝ) < (t₀ : ℝ) ∧
      Set.Ico p (OpenLongRay.mk p.ord t₀) ⊆ U := by
  let mid : Set.Ico (0 : ℝ) 1 :=
    ⟨((p.frac : ℝ) + 1) / 2, by linarith [p.frac.2.1], by linarith [p.frac.2.2]⟩
  have hp_mid : p < OpenLongRay.mk p.ord mid :=
    OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr
      (by change (p.frac : ℝ) < ((p.frac : ℝ) + 1) / 2; linarith [p.frac.2.2])⟩)
  obtain ⟨q, hpq, hqU⟩ := (nhdsGE_basis_of_exists_gt ⟨_, hp_mid⟩).mem_iff.mp
    (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hpU))
  let q' : OpenLongRay := min q (OpenLongRay.mk p.ord mid)
  have hpq' : p < q' := lt_min hpq hp_mid
  have hord : q'.ord = p.ord := le_antisymm
    ((OpenLongRay.le_iff.1 (min_le_right q _)).elim (·.le) (·.1.le))
    ((OpenLongRay.lt_iff.1 hpq').elim (·.le) fun h ↦ by change p.ord ≤ q'.ord; exact h.1.le)
  have hfrac : (p.frac : ℝ) < (q'.frac : ℝ) :=
    (OpenLongRay.lt_iff.1 hpq').elim (fun h ↦ absurd hord h.ne') fun h ↦ Subtype.coe_lt_coe.mpr h.2
  refine ⟨q'.frac, hfrac, ?_⟩
  have hmk : OpenLongRay.mk p.ord q'.frac = q' := hord ▸ q'.mk_ord_frac
  rw [hmk]
  exact (Ico_subset_Ico_right (min_le_left _ _)).trans hqU

/-- Every $(m + 1)$ admits an admissible dense Sarkhel partition on `OpenLongRay`. -/
theorem exists_isLongRaySarkhelPartition (m : ℕ) :
    ∃ (A : Fin (m + 1) → Set OpenLongRay), IsLongRaySarkhelPartition A := by
  refine ⟨longRaySamplePartition m, ⟨?_, ?_, ?_⟩, fun α _ ↦ ?_⟩
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hp : (p.frac : ℝ) = 0
    · refine ⟨Fin.last m, ?_⟩
      simp only [longRaySamplePartition, ↓reduceIte, mem_ofPred_eq]
      exact Or.inl hp
    · obtain ⟨k, hpk⟩ := mem_iUnion.mp (iUnion_realDensePartition m ▸ mem_univ (p.frac : ℝ))
      by_cases hk : k = Fin.last m
      · subst hk
        exact ⟨Fin.last m, by simp [longRaySamplePartition, hpk]⟩
      · refine ⟨k, ?_⟩
        simp only [longRaySamplePartition, hk, ↓reduceIte, mem_ofPred_eq]
        exact ⟨hp, hpk⟩
  · have hlast : ∀ k : Fin (m + 1), k ≠ Fin.last m →
        Disjoint (longRaySamplePartition m (Fin.last m)) (longRaySamplePartition m k) :=
      fun k hne ↦ disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        have hp₂' : (p.frac : ℝ) ≠ 0 ∧ (p.frac : ℝ) ∈ realDensePartition m k := by
          simpa [longRaySamplePartition, hne] using hp₂
        rcases (by simpa [longRaySamplePartition] using hp₁ :
            (p.frac : ℝ) = 0 ∨ (p.frac : ℝ) ∈ realDensePartition m (Fin.last m)) with h0 | hmem
        · exact hp₂'.1 h0
        · exact (pairwise_disjoint_realDensePartition m hne.symm).le_bot ⟨hmem, hp₂'.2⟩
    intro k₁ k₂ hne
    by_cases h₁ : k₁ = Fin.last m
    · subst h₁; exact hlast k₂ hne.symm
    · by_cases h₂ : k₂ = Fin.last m
      · subst h₂; exact (hlast k₁ hne).symm
      · refine disjoint_left.mpr fun p hp₁ hp₂ ↦
          (pairwise_disjoint_realDensePartition m hne).le_bot
            ⟨(by simpa [longRaySamplePartition, h₁] using hp₁ : _ ∧ _).2,
             (by simpa [longRaySamplePartition, h₂] using hp₂ : _ ∧ _).2⟩
  · intro k
    rw [dense_iff_inter_open]
    intro U hUo ⟨p, hpU⟩
    obtain ⟨t₀, hfrac, ht₀U⟩ := exists_frac_gt_Ico_subset hUo hpU
    obtain ⟨r, ⟨hr1, hr2⟩, hrk⟩ := (dense_realDensePartition m k).inter_open_nonempty
      (Set.Ioo (p.frac : ℝ) (t₀ : ℝ)) isOpen_Ioo ⟨((p.frac : ℝ) + (t₀ : ℝ)) / 2,
        by linarith, by linarith⟩
    have hrpos : 0 < r := lt_of_le_of_lt p.frac.2.1 hr1
    let pt : OpenLongRay := OpenLongRay.mk p.ord ⟨r, hrpos.le, hr2.trans t₀.2.2⟩
    have hpt_gt : p < pt := OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hr1⟩)
    have hpt_lt : pt < OpenLongRay.mk p.ord t₀ :=
      OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hr2⟩)
    refine ⟨pt, ht₀U ⟨hpt_gt.le, hpt_lt⟩, ?_⟩
    by_cases hk : k = Fin.last m
    · subst hk; simp [longRaySamplePartition, pt, hrk]
    · simp only [longRaySamplePartition, hk, ↓reduceIte, mem_ofPred_eq, pt, OpenLongRay.frac_mk]
      exact ⟨hrpos.ne', hrk⟩
  · simp only [longRaySamplePartition, ↓reduceIte, mem_ofPred_eq, OpenLongRay.frac_mk, true_or]

private lemma continuous_ofRay : Continuous ClosedLongLine.ofRay := by
  have heq := OrderTopology.topology_eq_generate_intervals (α := ClosedLongLine)
  rw [heq, continuous_generateFrom_iff]
  rintro _ ⟨a, rfl | rfl⟩
  · cases a using WithTop.recTopCoe with
    | top =>
      have hemp : ClosedLongLine.ofRay ⁻¹' Set.Ioi (⊤ : ClosedLongLine) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun p (hp : (⊤ : ClosedLongLine) < ClosedLongLine.ofRay p) ↦
          not_top_lt hp
      change IsOpen (ClosedLongLine.ofRay ⁻¹' Set.Ioi (⊤ : ClosedLongLine))
      rw [hemp]; exact isOpen_empty
    | coe q =>
      have hpre : ClosedLongLine.ofRay ⁻¹' Set.Ioi (ClosedLongLine.ofRay q) = Set.Ioi q := by
        ext p; simp [ClosedLongLine.ofRay_lt_ofRay]
      change IsOpen (ClosedLongLine.ofRay ⁻¹' Set.Ioi (ClosedLongLine.ofRay q))
      rw [hpre]; exact isOpen_Ioi
  · cases a using WithTop.recTopCoe with
    | top =>
      have huniv : ClosedLongLine.ofRay ⁻¹' Set.Iio (⊤ : ClosedLongLine) = Set.univ :=
        eq_univ_iff_forall.mpr fun p ↦ ClosedLongLine.ofRay_lt_top p
      change IsOpen (ClosedLongLine.ofRay ⁻¹' Set.Iio (⊤ : ClosedLongLine))
      rw [huniv]; exact isOpen_univ
    | coe q =>
      have hpre : ClosedLongLine.ofRay ⁻¹' Set.Iio (ClosedLongLine.ofRay q) = Set.Iio q := by
        ext p; simp [ClosedLongLine.ofRay_lt_ofRay]
      change IsOpen (ClosedLongLine.ofRay ⁻¹' Set.Iio (ClosedLongLine.ofRay q))
      rw [hpre]; exact isOpen_Iio

/-- Every $(m + 1)$ admits a dense $(m + 1)$-piece partition on `OpenLongRay`. -/
theorem exists_isDensePartition_openLongRay (m : ℕ) :
    ∃ (A : Fin (m + 1) → Set OpenLongRay), IsDensePartition A :=
  let ⟨A, hA⟩ := exists_isLongRaySarkhelPartition m
  ⟨A, hA.isDensePartition⟩

/-- Every $(m + 1)$ admits an admissible dense Sarkhel partition on `ClosedLongLine`. -/
theorem exists_isLongLineSarkhelPartition (m : ℕ) :
    ∃ (A : Fin (m + 1) → Set ClosedLongLine), IsLongLineSarkhelPartition A := by
  obtain ⟨B, hBd, hBlim⟩ := exists_isLongRaySarkhelPartition m
  let A : Fin (m + 1) → Set ClosedLongLine := fun k ↦
    if k = Fin.last m then insert ⊤ (ClosedLongLine.ofRay '' B (Fin.last m))
    else ClosedLongLine.ofRay '' B k
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_, fun α hα ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    cases x using WithTop.recTopCoe with
    | top => exact ⟨Fin.last m, by change (⊤ : ClosedLongLine) ∈ A (Fin.last m); simp [A]⟩
    | coe p =>
      obtain ⟨k, hpk⟩ := hBd.exists_mem p
      by_cases hk : k = Fin.last m
      · subst hk
        exact ⟨Fin.last m, by change ClosedLongLine.ofRay p ∈ A (Fin.last m); simp [A, hpk]⟩
      · exact ⟨k, by simpa [A, hk] using ⟨p, hpk, rfl⟩⟩
  · have hlast : ∀ k : Fin (m + 1), k ≠ Fin.last m →
        Disjoint (A (Fin.last m)) (A k) := fun k hne ↦
      disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨p₂, hp₂B, rfl⟩ : ∃ p₂ ∈ B k, ClosedLongLine.ofRay p₂ = x := by
          simpa [A, hne] using hx₂
        rcases (by simpa [A] using hx₁ :
            ClosedLongLine.ofRay p₂ = ⊤ ∨ ∃ p₁ ∈ B (Fin.last m), ClosedLongLine.ofRay p₁ =
              ClosedLongLine.ofRay p₂) with htop | ⟨p₁, hp₁B, hp₁₂⟩
        · exact ClosedLongLine.ofRay_ne_top p₂ htop
        · exact (hBd.pairwiseDisjoint hne.symm).le_bot
            ⟨ClosedLongLine.ofRay_inj.mp hp₁₂ ▸ hp₁B, hp₂B⟩
    intro k₁ k₂ hne
    by_cases h₁ : k₁ = Fin.last m
    · subst h₁; exact hlast k₂ hne.symm
    · by_cases h₂ : k₂ = Fin.last m
      · subst h₂; exact (hlast k₁ hne).symm
      · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        obtain ⟨p₁, hp₁B, rfl⟩ : ∃ p₁ ∈ B k₁, ClosedLongLine.ofRay p₁ = x := by
          simpa [A, h₁] using hx₁
        obtain ⟨p₂, hp₂B, hp₂₁⟩ :
            ∃ p₂ ∈ B k₂, ClosedLongLine.ofRay p₂ = ClosedLongLine.ofRay p₁ := by
          simpa [A, h₂] using hx₂
        exact (hBd.pairwiseDisjoint hne).le_bot
          ⟨hp₁B, ClosedLongLine.ofRay_inj.mp hp₂₁ ▸ hp₂B⟩
  · intro k
    rw [dense_iff_inter_open]
    intro U hUo ⟨x, hxU⟩
    have hpre_ne : (ClosedLongLine.ofRay ⁻¹' U).Nonempty := by
      cases x using WithTop.recTopCoe with
      | coe p => exact ⟨p, hxU⟩
      | top =>
        have hbot_lt : ClosedLongLine.ofRay ⊥ < (⊤ : ClosedLongLine) :=
          ClosedLongLine.ofRay_lt_top ⊥
        obtain ⟨b, hb, hbU⟩ := (nhdsLE_basis_of_exists_lt ⟨_, hbot_lt⟩).mem_iff.mp
          (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
        cases b using WithTop.recTopCoe with
        | top => exact absurd hb (lt_irrefl ⊤)
        | coe q =>
          let q' : OpenLongRay :=
            OpenLongRay.mk q.ord ⟨((q.frac : ℝ) + 1) / 2, by linarith [q.frac.2.1],
              by linarith [q.frac.2.2]⟩
          have hqq' : q < q' := OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr
            (by change (q.frac : ℝ) < ((q.frac : ℝ) + 1) / 2; linarith [q.frac.2.2])⟩)
          exact ⟨q', hbU ⟨ClosedLongLine.ofRay_lt_ofRay.mpr hqq', le_top⟩⟩
    obtain ⟨pt, hptU, hptB⟩ :=
      (hBd.dense k).inter_open_nonempty _ (hUo.preimage continuous_ofRay) hpre_ne
    refine ⟨ClosedLongLine.ofRay pt, hptU, ?_⟩
    by_cases hk : k = Fin.last m
    · subst hk; simp only [A, ↓reduceIte, mem_insert_iff]; exact Or.inr ⟨pt, hptB, rfl⟩
    · simp only [A, hk, ↓reduceIte]; exact ⟨pt, hptB, rfl⟩
  · simp only [A, ↓reduceIte, mem_insert_iff, true_or]
  · simp only [A, ↓reduceIte, mem_insert_iff]; exact Or.inr ⟨_, hBlim α hα, rfl⟩

private lemma not_countable_firstUncountableOrdinal :
    ¬ Countable FirstUncountableOrdinal := by
  intro hcnt
  let b : Ordinal.{0} := ⨆ α : FirstUncountableOrdinal, (α : Ordinal.{0})
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun α ↦ by rw [← Cardinal.ord_aleph]; exact α.2
  have hsucc_lt : Order.succ b < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hb_lt
  exact not_lt_of_ge
    (le_ciSup Ordinal.bddAbove_of_small (⟨Order.succ b, hsucc_lt⟩ : FirstUncountableOrdinal))
    (Order.lt_succ b)

private lemma succ_lt_aleph_one_ord {o : Ordinal.{0}}
    (ho : o < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Order.succ o < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ho

private lemma omega0_mul_lt_aleph_one_ord {o : Ordinal.{0}}
    (ho : o < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Ordinal.omega0 * o < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_mul, Ordinal.card_omega0]
  have hcard : o.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp ho)
  have hmul : Cardinal.aleph0 * o.card ≤ Cardinal.aleph0 * Cardinal.aleph0 :=
    mul_le_mul_right hcard Cardinal.aleph0
  rw [Cardinal.mul_eq_self (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)] at hmul
  exact lt_of_le_of_lt hmul (by simp)

private noncomputable def limitEndpoint (ξ : FirstUncountableOrdinal) : OpenLongRay :=
  OpenLongRay.mk ⟨Ordinal.omega0 * (ξ : Ordinal.{0}), omega0_mul_lt_aleph_one_ord ξ.2⟩
    ⟨0, le_rfl, zero_lt_one⟩

private noncomputable def succLimitEndpoint (ξ : FirstUncountableOrdinal) : OpenLongRay :=
  OpenLongRay.mk ⟨Ordinal.omega0 * Order.succ (ξ : Ordinal.{0}),
    omega0_mul_lt_aleph_one_ord (succ_lt_aleph_one_ord ξ.2)⟩ ⟨0, le_rfl, zero_lt_one⟩

private noncomputable def openLongRayBlock (ξ : FirstUncountableOrdinal) : Set OpenLongRay :=
  Set.Ioo (limitEndpoint ξ) (succLimitEndpoint ξ)

private lemma openLongRayBlock_open_nonempty
    (ξ : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen (openLongRayBlock ξ) ∧ (openLongRayBlock ξ).Nonempty := by
  refine ⟨isOpen_Ioo, ⟨OpenLongRay.mk ⟨Ordinal.omega0 * (ξ : Ordinal.{0}),
    omega0_mul_lt_aleph_one_ord ξ.2⟩ ⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_⟩⟩
  · exact OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr (by norm_num)⟩)
  · refine OpenLongRay.lt_iff.2 (.inl ?_)
    change Ordinal.omega0 * (ξ : Ordinal.{0}) < Ordinal.omega0 * Order.succ (ξ : Ordinal.{0})
    rw [Ordinal.mul_succ]
    exact lt_add_of_pos_right _ Ordinal.omega0_pos

private lemma pairwise_disjoint_openLongRayBlock :
    Pairwise (Disjoint on openLongRayBlock) := by
  intro ξ₁ ξ₂ hne
  wlog hlt : ξ₁ < ξ₂ generalizing ξ₁ ξ₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have hsucc : Order.succ (ξ₁ : Ordinal.{0}) ≤ (ξ₂ : Ordinal.{0}) := Order.succ_le_of_lt hlt
  have hmul : Ordinal.omega0 * Order.succ (ξ₁ : Ordinal.{0}) ≤
      Ordinal.omega0 * (ξ₂ : Ordinal.{0}) :=
    (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone hsucc
  have hend : succLimitEndpoint ξ₁ ≤ limitEndpoint ξ₂ := by
    rw [OpenLongRay.le_iff]
    rcases hmul.lt_or_eq with hmullt | hmuleq
    · exact Or.inl hmullt
    · exact Or.inr ⟨Subtype.ext hmuleq, le_rfl⟩
  exact not_lt_of_ge (hend.trans hp₂.1.le) hp₁.2

private lemma mem_openLongRayBlock_or_prelimit (p : OpenLongRay) :
    (∃ ξ, p ∈ openLongRayBlock ξ) ∨
      ((p.ord : Ordinal.{0}) = 0 ∨ Order.IsSuccLimit (p.ord : Ordinal.{0})) ∧
        p.frac = ⟨0, le_rfl, zero_lt_one⟩ := by
  let q : Ordinal.{0} := (p.ord : Ordinal.{0}) / Ordinal.omega0
  have hmul_le : Ordinal.omega0 * q ≤ (p.ord : Ordinal.{0}) := Ordinal.mul_div_le _ _
  have hq_le : q ≤ Ordinal.omega0 * q := Ordinal.le_mul_right q Ordinal.omega0_pos
  have hq_lt : q < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    lt_of_le_of_lt (hq_le.trans hmul_le) p.ord.2
  let ξ : TopologicalSpace.FirstUncountableOrdinal := ⟨q, hq_lt⟩
  have hge : limitEndpoint ξ ≤ p := by
    rw [OpenLongRay.le_iff]
    rcases hmul_le.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨Subtype.ext heq, p.frac.2.1⟩
  have hlt_succ : p < succLimitEndpoint ξ := by
    refine OpenLongRay.lt_iff.2 (.inl ?_)
    change (p.ord : Ordinal.{0}) < Ordinal.omega0 * Order.succ q
    rw [Ordinal.mul_succ]
    calc
      (p.ord : Ordinal.{0}) = Ordinal.omega0 * q + (p.ord : Ordinal.{0}) % Ordinal.omega0 :=
        (Ordinal.div_add_mod (p.ord : Ordinal.{0}) Ordinal.omega0).symm
      _ < Ordinal.omega0 * q + Ordinal.omega0 :=
        (add_lt_add_iff_left _).mpr (Ordinal.mod_lt _ Ordinal.omega0_ne_zero)
  rcases hge.lt_or_eq with hgt | heq
  · exact Or.inl ⟨ξ, hgt, hlt_succ⟩
  · right
    have hord : (p.ord : Ordinal.{0}) = Ordinal.omega0 * q :=
      congrArg (fun x : OpenLongRay ↦ (x.ord : Ordinal.{0})) heq.symm
    have hpre : Order.IsSuccPrelimit (p.ord : Ordinal.{0}) :=
      hord ▸ Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
    refine ⟨?_, congrArg OpenLongRay.frac heq.symm⟩
    rcases eq_or_ne (p.ord : Ordinal.{0}) 0 with h0 | hne0
    · exact Or.inl h0
    · exact Or.inr (Ordinal.isSuccLimit_iff.mpr ⟨hne0, hpre⟩)

private lemma compl_isLongRaySarkhelPartition_subset {m : ℕ}
    {A : Fin (m + 1) → Set OpenLongRay} (hA : IsLongRaySarkhelPartition A) :
    (A (Fin.last m))ᶜ ⊆ ⋃ ξ, openLongRayBlock ξ := by
  intro p hp
  rcases mem_openLongRayBlock_or_prelimit p with ⟨ξ, hpξ⟩ | ⟨hlim, hfrac⟩
  · exact mem_iUnion.mpr ⟨ξ, hpξ⟩
  · have hp_eq : p = OpenLongRay.mk p.ord ⟨0, le_rfl, zero_lt_one⟩ := OpenLongRay.ext rfl hfrac
    exact ((hp_eq ▸ hp) (hA.2 p.ord hlim)).elim

private noncomputable def closedLongLineBlock
    (ξ : TopologicalSpace.FirstUncountableOrdinal) : Set ClosedLongLine :=
  Set.Ioo (ClosedLongLine.ofRay (limitEndpoint ξ)) (ClosedLongLine.ofRay (succLimitEndpoint ξ))

private lemma closedLongLineBlock_open_nonempty
    (ξ : TopologicalSpace.FirstUncountableOrdinal) :
    IsOpen (closedLongLineBlock ξ) ∧ (closedLongLineBlock ξ).Nonempty := by
  obtain ⟨_, ⟨p, hp1, hp2⟩⟩ := openLongRayBlock_open_nonempty ξ
  exact ⟨isOpen_Ioo, ⟨ClosedLongLine.ofRay p,
    ClosedLongLine.ofRay_lt_ofRay.mpr hp1, ClosedLongLine.ofRay_lt_ofRay.mpr hp2⟩⟩

private lemma pairwise_disjoint_closedLongLineBlock :
    Pairwise (Disjoint on closedLongLineBlock) := by
  intro ξ₁ ξ₂ hne
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  cases x using WithTop.recTopCoe with
  | top => exact absurd hx₁.2 not_top_lt
  | coe p =>
    exact (pairwise_disjoint_openLongRayBlock hne).le_bot
      ⟨⟨ClosedLongLine.ofRay_lt_ofRay.mp hx₁.1, ClosedLongLine.ofRay_lt_ofRay.mp hx₁.2⟩,
        ⟨ClosedLongLine.ofRay_lt_ofRay.mp hx₂.1, ClosedLongLine.ofRay_lt_ofRay.mp hx₂.2⟩⟩

private lemma compl_isLongLineSarkhelPartition_subset {m : ℕ}
    {A : Fin (m + 1) → Set ClosedLongLine} (hA : IsLongLineSarkhelPartition A) :
    (A (Fin.last m))ᶜ ⊆ ⋃ ξ, closedLongLineBlock ξ := by
  intro x hx
  cases x using WithTop.recTopCoe with
  | top => exact False.elim (hx hA.2.1)
  | coe p =>
    rcases mem_openLongRayBlock_or_prelimit p with ⟨ξ, hpξ⟩ | ⟨hlim, hfrac⟩
    · exact mem_iUnion.mpr ⟨ξ,
        ClosedLongLine.ofRay_lt_ofRay.mpr hpξ.1, ClosedLongLine.ofRay_lt_ofRay.mpr hpξ.2⟩
    · exfalso
      have hp_eq : p = OpenLongRay.mk p.ord ⟨0, le_rfl, zero_lt_one⟩ :=
        OpenLongRay.ext rfl hfrac
      change ClosedLongLine.ofRay p ∉ A (Fin.last m) at hx
      rw [hp_eq] at hx
      exact hx (hA.2.2 p.ord hlim)

/-- For every admissible $2$-piece Sarkhel partition `A` of `ClosedLongLine`, the space
`SarkhelPrimeOneSpace ClosedLongLine A` is Hausdorff (`T2Space`). -/
theorem t2Space_closedLongLine_sarkhelPrimeOne {A : Fin 2 → Set ClosedLongLine}
    (hA : IsLongLineSarkhelPartition A) : T2Space (SarkhelPrimeOneSpace ClosedLongLine A) :=
  t2Space_sarkhelPrimeOneSpace hA.1.iUnion_eq_univ

/-- For every admissible $2$-piece Sarkhel partition `A` of `ClosedLongLine`, the space
`SarkhelPrimeOneSpace ClosedLongLine A` is not selectively $1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_closedLongLine_sarkhelPrimeOne
    {A : Fin 2 → Set ClosedLongLine} (hA : IsLongLineSarkhelPartition A) :
    ¬ IsSelectivelyStarCCC 1 (SarkhelPrimeOneSpace ClosedLongLine A) :=
  not_isSelectivelyStarCCC_one_sarkhelPrimeOneSpace hA.1 not_countable_firstUncountableOrdinal
    closedLongLineBlock_open_nonempty pairwise_disjoint_closedLongLineBlock
    (compl_isLongLineSarkhelPartition_subset hA)

/-- For every admissible $2$-piece Sarkhel partition `A` of `ClosedLongLine`, the space
`SarkhelPrimeOneSpace ClosedLongLine A` is not strongly $1$-star-Lindelöf
(`¬ IsStronglyStarLindelof 1`). -/
theorem not_isStronglyStarLindelof_one_closedLongLine_sarkhelPrimeOne
    {A : Fin 2 → Set ClosedLongLine} (hA : IsLongLineSarkhelPartition A) :
    ¬ IsStronglyStarLindelof 1 (SarkhelPrimeOneSpace ClosedLongLine A) :=
  not_isStronglyStarLindelof_one_sarkhelPrimeOneSpace hA.1 not_countable_firstUncountableOrdinal
    closedLongLineBlock_open_nonempty pairwise_disjoint_closedLongLineBlock
    (compl_isLongLineSarkhelPartition_subset hA)

/-- For *every* $2$-piece dense partition `A` of `ClosedLongLine`, if
`SarkhelPrimeOneSpace ClosedLongLine A` is strongly $1$-star-Lindelöf, then it is selectively
$1$-star-ccc. -/
theorem isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne
    {A : Fin 2 → Set ClosedLongLine} (hA : IsDensePartition A)
    (hssl : IsStronglyStarLindelof 1 (SarkhelPrimeOneSpace ClosedLongLine A)) :
    IsSelectivelyStarCCC 1 (SarkhelPrimeOneSpace ClosedLongLine A) := by
  refine isSelectivelyStarCCC_one_of_ssl_sarkhelPrimeOneSpace hA ⊤ (fun C₀ hC₀cnt hC₀sub ↦ ?_) hssl
  let S : Set OpenLongRay := ClosedLongLine.ofRay ⁻¹' C₀
  have : Countable S :=
    (hC₀cnt.preimage fun _ _ h ↦ ClosedLongLine.ofRay_inj.mp h).to_subtype
  let γ : Ordinal.{0} := ⨆ s : S, (s.1.ord : Ordinal.{0})
  have hγ_lt : γ < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    Cardinal.ord_aleph 1 ▸ Ordinal.iSup_lt_omega_one fun s ↦ Cardinal.ord_aleph 1 ▸ s.1.ord.2
  let β₁ : TopologicalSpace.FirstUncountableOrdinal := ⟨Order.succ γ, succ_lt_aleph_one_ord hγ_lt⟩
  have := OpenLongRay.countable_Iio_firstUncountableOrdinal β₁
  let Q := {q : ℚ × ℚ // (0 : ℚ) < q.1 ∧ q.1 < q.2 ∧ q.2 < 1}
  have : Nonempty (↥(Set.Iio β₁) × Q) :=
    ⟨(⟨⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩,
        lt_of_le_of_lt (bot_le : (0 : Ordinal.{0}) ≤ γ) (Order.lt_succ γ)⟩,
      ⟨(1 / 3, 2 / 3), by norm_num⟩)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (↥(Set.Iio β₁) × Q)
  let mkRay (α : TopologicalSpace.FirstUncountableOrdinal) (q : ℚ)
      (h0 : (0 : ℚ) < q) (h1 : q < 1) : OpenLongRay :=
    OpenLongRay.mk α ⟨q, by exact_mod_cast h0.le, by exact_mod_cast h1⟩
  have hmk_lt : ∀ {α} (a b : ℚ) (ha0) (ha1) (hb0) (hb1), a < b →
      ClosedLongLine.ofRay (mkRay α a ha0 ha1) < ClosedLongLine.ofRay (mkRay α b hb0 hb1) :=
    fun _ _ _ _ _ _ hab ↦ ClosedLongLine.ofRay_lt_ofRay.mpr
      (OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr (by exact_mod_cast hab)⟩))
  let intervalOf : ↥(Set.Iio β₁) × Q → Set ClosedLongLine := fun ⟨α, ⟨(q₁, q₂), h0, h12, h2⟩⟩ ↦
    Set.Ioo (ClosedLongLine.ofRay (mkRay α.1 q₁ h0 (h12.trans h2)))
      (ClosedLongLine.ofRay (mkRay α.1 q₂ (h0.trans h12) h2))
  refine ⟨fun n ↦ intervalOf (enum n), fun n ↦ ?_, fun c hcC₀ V hVo hcV ↦ ?_⟩
  · dsimp only
    rcases enum n with ⟨α, ⟨⟨q₁, q₂⟩, h0, h12, h2⟩⟩
    dsimp only [intervalOf] at h0 h12 h2 ⊢
    have hm1 : q₁ < (q₁ + q₂) / 2 := by linarith
    have hm2 : (q₁ + q₂) / 2 < q₂ := by linarith
    exact ⟨isOpen_Ioo, ⟨ClosedLongLine.ofRay
        (mkRay α.1 ((q₁ + q₂) / 2) (h0.trans hm1) (hm2.trans h2)),
      hmk_lt q₁ ((q₁ + q₂) / 2) h0 (h12.trans h2) (h0.trans hm1) (hm2.trans h2) hm1,
      hmk_lt ((q₁ + q₂) / 2) q₂ (h0.trans hm1) (hm2.trans h2) (h0.trans h12) h2 hm2⟩⟩
  · cases c using WithTop.recTopCoe with
    | top => exact absurd rfl (hC₀sub hcC₀)
    | coe p =>
      have hp_lt : p.ord < β₁ := show (p.ord : Ordinal.{0}) < Order.succ γ from
        lt_of_le_of_lt (le_ciSup (f := fun s : S ↦ (s.1.ord : Ordinal.{0}))
          Ordinal.bddAbove_of_small ⟨p, hcC₀⟩) (Order.lt_succ γ)
      obtain ⟨t₀, hpt₀, ht₀V⟩ := exists_frac_gt_Ico_subset (hVo.preimage continuous_ofRay) hcV
      obtain ⟨q₁, hpq₁, hq₁t₀⟩ := exists_rat_btwn hpt₀
      obtain ⟨q₂, hq₁₂, hq₂t₀⟩ := exists_rat_btwn hq₁t₀
      have h0 : (0 : ℚ) < q₁ := by exact_mod_cast lt_of_le_of_lt p.frac.2.1 hpq₁
      have h12 : q₁ < q₂ := by exact_mod_cast hq₁₂
      have h2 : q₂ < 1 := by exact_mod_cast hq₂t₀.trans t₀.2.2
      obtain ⟨n, hn⟩ := henum (⟨p.ord, hp_lt⟩, ⟨(q₁, q₂), h0, h12, h2⟩)
      refine ⟨n, ?_⟩
      dsimp only
      rw [hn]
      intro x ⟨hx1, hx2⟩
      cases x using WithTop.recTopCoe with
      | top => exact absurd hx2 not_top_lt
      | coe w =>
        have hp1 : p < mkRay p.ord q₁ h0 (h12.trans h2) :=
          OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hpq₁⟩)
        have hp2 : mkRay p.ord q₂ (h0.trans h12) h2 < OpenLongRay.mk p.ord t₀ :=
          OpenLongRay.lt_iff.2 (.inr ⟨rfl, Subtype.mk_lt_mk.mpr hq₂t₀⟩)
        exact ht₀V ⟨(hp1.trans (ClosedLongLine.ofRay_lt_ofRay.mp hx1)).le,
          (ClosedLongLine.ofRay_lt_ofRay.mp hx2).trans hp2⟩

/-- No $2$-piece dense partition `A` of `ClosedLongLine` can make
`SarkhelPrimeOneSpace ClosedLongLine A` strongly $1$-star-Lindelöf without also making it
selectively $1$-star-ccc. -/
theorem not_ssl_and_not_starCCC_one_closedLongLine_sarkhelPrimeOne
    {A : Fin 2 → Set ClosedLongLine} (hA : IsDensePartition A) :
    ¬ (IsStronglyStarLindelof 1 (SarkhelPrimeOneSpace ClosedLongLine A) ∧
      ¬ IsSelectivelyStarCCC 1 (SarkhelPrimeOneSpace ClosedLongLine A)) :=
  fun ⟨hssl, hnot⟩ ↦ hnot (isSelectivelyStarCCC_one_of_ssl_closedLongLine_sarkhelPrimeOne hA hssl)

/-- For every admissible $(2n + 1)$-piece Sarkhel partition `A` of `OpenLongRay`, the space
`SarkhelSpace n OpenLongRay A` is Hausdorff and first-countable. -/
theorem t2Space_and_firstCountable_openLongRay_sarkhel {n : ℕ}
    {A : Fin (2 * n + 1) → Set OpenLongRay} (hA : IsLongRaySarkhelPartition A) :
    T2Space (SarkhelSpace n OpenLongRay A) ∧
      FirstCountableTopology (SarkhelSpace n OpenLongRay A) :=
  ⟨t2Space_sarkhelSpace hA.1.iUnion_eq_univ,
    firstCountableTopology_sarkhelSpace hA.1.iUnion_eq_univ hA.1.pairwiseDisjoint⟩

private lemma exists_limitEndpoint_bound_of_countable {X : Type 1} {f : X → OpenLongRay}
    {𝒰' : Set (Set X)} (hcnt : 𝒰'.Countable)
    (hbdd : ∀ U ∈ 𝒰', ∃ β : TopologicalSpace.FirstUncountableOrdinal,
      f '' U ⊆ Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩)) :
    ∃ ξ₀ : TopologicalSpace.FirstUncountableOrdinal,
      f '' (⋃₀ 𝒰') ⊆ Set.Iio (limitEndpoint ξ₀) := by
  have : Countable 𝒰' := hcnt.to_subtype
  have hbdd' : ∀ u : 𝒰', ∃ β : TopologicalSpace.FirstUncountableOrdinal,
      f '' u.1 ⊆ Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩) := fun u ↦ hbdd u.1 u.2
  choose β hβ using hbdd'
  let γ : Ordinal.{0} := ⨆ u : 𝒰', (β u : Ordinal.{0})
  have hγ_lt : γ < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun u ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact (β u).2
  let ξ₀ : TopologicalSpace.FirstUncountableOrdinal := ⟨γ, hγ_lt⟩
  have hγ_le_mul : γ ≤ Ordinal.omega0 * γ := Ordinal.le_mul_right γ Ordinal.omega0_pos
  refine ⟨ξ₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp hx
  have hlt : f x < OpenLongRay.mk (β ⟨U, hU⟩) ⟨0, le_rfl, zero_lt_one⟩ :=
    hβ ⟨U, hU⟩ ⟨x, hxU, rfl⟩
  have hle_γ : (β ⟨U, hU⟩ : Ordinal.{0}) ≤ Ordinal.omega0 * γ :=
    (le_ciSup Ordinal.bddAbove_of_small (⟨U, hU⟩ : 𝒰')).trans hγ_le_mul
  refine lt_of_lt_of_le hlt ?_
  rw [OpenLongRay.le_iff]
  rcases hle_γ.lt_or_eq with hlt' | heq'
  · exact Or.inl hlt'
  · exact Or.inr ⟨Subtype.ext heq', le_rfl⟩

/-- For every admissible $3$-piece Sarkhel partition `A` of `OpenLongRay`, the space
`SarkhelSpace 1 OpenLongRay A` is not $1$-star-Lindelöf (`¬ IsStarLindelof 1`). -/
theorem not_isStarLindelof_one_openLongRay_sarkhelOne {A : Fin 3 → Set OpenLongRay}
    (hA : IsLongRaySarkhelPartition A) :
    ¬ IsStarLindelof 1 (SarkhelSpace 1 OpenLongRay A) := by
  intro hsl
  rw [@isStarLindelof_iff 1 (SarkhelSpace 1 OpenLongRay A) _] at hsl
  let 𝒰 : Set (Set (SarkhelSpace 1 OpenLongRay A)) :=
    {S | (∃ ξ, S = WithTopology.ofTopology ⁻¹' (openLongRayBlock ξ ∩ sarkhelEnvelope 1 A 0)) ∨
      (∃ β, S = WithTopology.ofTopology ⁻¹'
        (Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩) ∩ sarkhelEnvelope 1 A 2))}
  have h𝒰 : @Topology.IsOpenCover (SarkhelSpace 1 OpenLongRay A) _ 𝒰 := by
    rw [@Topology.isOpenCover_iff (SarkhelSpace 1 OpenLongRay A) _]
    refine ⟨?_, ?_⟩
    · rintro S (⟨ξ, rfl⟩ | ⟨β, rfl⟩)
      · rw [WithTopology.isOpen_iff]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem OpenLongRay (sarkhelBasis 1 A) _
          ⟨openLongRayBlock ξ, 0, (openLongRayBlock_open_nonempty ξ).1, rfl⟩
      · rw [WithTopology.isOpen_iff]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem OpenLongRay (sarkhelBasis 1 A) _
          ⟨Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩), 2,
            @isOpen_Iio OpenLongRay OpenLongRay.instTopologicalSpace _ _ _, rfl⟩
    · rw [eq_univ_iff_forall]
      intro y
      obtain ⟨k, hyk⟩ := hA.1.exists_mem y.ofTopology
      fin_cases k
      · have hnot2 : y.ofTopology ∉ A 2 := fun hy2 ↦
          (hA.1.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨hyk, hy2⟩
        obtain ⟨ξ, hyξ⟩ := mem_iUnion.mp (compl_isLongRaySarkhelPartition_subset hA hnot2)
        exact mem_sUnion.mpr ⟨_, Or.inl ⟨ξ, rfl⟩, hyξ, subset_sarkhelEnvelope_self 1 A 0 hyk⟩
      · let β : TopologicalSpace.FirstUncountableOrdinal :=
          ⟨Order.succ (y.ofTopology.ord : Ordinal.{0}), succ_lt_aleph_one_ord y.ofTopology.ord.2⟩
        have hlt : y.ofTopology < OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩ := by
          refine OpenLongRay.lt_iff.2 (.inl ?_)
          exact Order.lt_succ (y.ofTopology.ord : Ordinal.{0})
        exact mem_sUnion.mpr ⟨_, Or.inr ⟨β, rfl⟩, hlt, subset_sarkhelEnvelope_one A 2 hyk⟩
      · let β : TopologicalSpace.FirstUncountableOrdinal :=
          ⟨Order.succ (y.ofTopology.ord : Ordinal.{0}), succ_lt_aleph_one_ord y.ofTopology.ord.2⟩
        have hlt : y.ofTopology < OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩ := by
          refine OpenLongRay.lt_iff.2 (.inl ?_)
          exact Order.lt_succ (y.ofTopology.ord : Ordinal.{0})
        exact mem_sUnion.mpr ⟨_, Or.inr ⟨β, rfl⟩, hlt, subset_sarkhelEnvelope_self 1 A 2 hyk⟩
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hsl 𝒰 h𝒰
  obtain ⟨ξ₀, hξ₀⟩ := exists_limitEndpoint_bound_of_countable (f := WithTopology.ofTopology)
    h𝒰'cnt fun U hU ↦ by
      rcases h𝒰'sub hU with ⟨ξ, rfl⟩ | ⟨β, rfl⟩
      · refine ⟨⟨Ordinal.omega0 * Order.succ (ξ : Ordinal.{0}),
          omega0_mul_lt_aleph_one_ord (succ_lt_aleph_one_ord ξ.2)⟩, ?_⟩
        rintro _ ⟨w, ⟨⟨_, hw2⟩, _⟩, rfl⟩
        exact hw2
      · refine ⟨β, ?_⟩
        rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
        exact hw
  obtain ⟨a, haB0, ha0⟩ :=
    @Dense.inter_open_nonempty OpenLongRay OpenLongRay.instTopologicalSpace (A 0) (hA.1.dense 0)
      (openLongRayBlock ξ₀) (openLongRayBlock_open_nonempty ξ₀).1
      (openLongRayBlock_open_nonempty ξ₀).2
  have ha_mem : WithTopology.toTopology (sarkhelTopology 1 A) a ∈ iteratedStar 1 (⋃₀ 𝒰') 𝒰 :=
    hcov.symm ▸ mem_univ _
  rw [@iteratedStar_one (SarkhelSpace 1 OpenLongRay A),
    @Topology.mem_starOf (SarkhelSpace 1 OpenLongRay A)] at ha_mem
  obtain ⟨V, hV𝒰, ⟨w, hwV, hwU⟩, haV⟩ := ha_mem
  rcases hV𝒰 with ⟨ξ, rfl⟩ | ⟨β, rfl⟩
  · have hξ : ξ = ξ₀ := by
      by_contra hne
      exact (pairwise_disjoint_openLongRayBlock hne).le_bot ⟨haV.1, haB0⟩
    rw [hξ] at hwV
    have hw_lt : w.ofTopology < limitEndpoint ξ₀ := hξ₀ ⟨w, hwU, rfl⟩
    exact not_lt_of_ge hwV.1.1.le hw_lt
  · have ha12 : a ∈ A 1 ∪ A 2 := by simpa [sarkhelEnvelope_one_two] using haV.2
    rcases ha12 with ha1 | ha2
    · exact (hA.1.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1)).le_bot ⟨ha0, ha1⟩
    · exact (hA.1.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨ha0, ha2⟩

/-- For every admissible $5$-piece Sarkhel partition `A` of `OpenLongRay`, the space
`SarkhelSpace 2 OpenLongRay A` is not $2$-star-Lindelöf (`¬ IsStarLindelof 2`). -/
theorem not_isStarLindelof_two_openLongRay_sarkhelTwo {A : Fin 5 → Set OpenLongRay}
    (hA : IsLongRaySarkhelPartition A) :
    ¬ IsStarLindelof 2 (SarkhelSpace 2 OpenLongRay A) := by
  intro hsl
  rw [@isStarLindelof_iff 2 (SarkhelSpace 2 OpenLongRay A) _] at hsl
  let 𝒰 : Set (Set (SarkhelSpace 2 OpenLongRay A)) :=
    {S | (∃ (ξ : TopologicalSpace.FirstUncountableOrdinal) (k : Fin 5), k ≠ 4 ∧
        S = WithTopology.ofTopology ⁻¹' (openLongRayBlock ξ ∩ sarkhelEnvelope 2 A k)) ∨
      (∃ β, S = WithTopology.ofTopology ⁻¹'
        (Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩) ∩ sarkhelEnvelope 2 A 4))}
  have h𝒰 : @Topology.IsOpenCover (SarkhelSpace 2 OpenLongRay A) _ 𝒰 := by
    rw [@Topology.isOpenCover_iff (SarkhelSpace 2 OpenLongRay A) _]
    refine ⟨?_, ?_⟩
    · rintro S (⟨ξ, k, _, rfl⟩ | ⟨β, rfl⟩)
      · rw [WithTopology.isOpen_iff]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem OpenLongRay (sarkhelBasis 2 A) _
          ⟨openLongRayBlock ξ, k, (openLongRayBlock_open_nonempty ξ).1, rfl⟩
      · rw [WithTopology.isOpen_iff]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem OpenLongRay (sarkhelBasis 2 A) _
          ⟨Set.Iio (OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩), 4,
            @isOpen_Iio OpenLongRay OpenLongRay.instTopologicalSpace _ _ _, rfl⟩
    · rw [eq_univ_iff_forall]
      intro y
      obtain ⟨k, hyk⟩ := hA.1.exists_mem y.ofTopology
      by_cases hk4 : k = 4
      · subst hk4
        let β : TopologicalSpace.FirstUncountableOrdinal :=
          ⟨Order.succ (y.ofTopology.ord : Ordinal.{0}), succ_lt_aleph_one_ord y.ofTopology.ord.2⟩
        have hlt : y.ofTopology < OpenLongRay.mk β ⟨0, le_rfl, zero_lt_one⟩ := by
          refine OpenLongRay.lt_iff.2 (.inl ?_)
          exact Order.lt_succ (y.ofTopology.ord : Ordinal.{0})
        exact mem_sUnion.mpr ⟨_, Or.inr ⟨β, rfl⟩, hlt, subset_sarkhelEnvelope_self 2 A 4 hyk⟩
      · have hnot4 : y.ofTopology ∉ A 4 := fun hy4 ↦ hk4 (hA.1.eq_of_mem hyk hy4)
        obtain ⟨ξ, hyξ⟩ := mem_iUnion.mp (compl_isLongRaySarkhelPartition_subset hA hnot4)
        exact mem_sUnion.mpr ⟨_, Or.inl ⟨ξ, k, hk4, rfl⟩,
          hyξ, subset_sarkhelEnvelope_self 2 A k hyk⟩
  obtain ⟨𝒰', h𝒰'sub, h𝒰'cnt, hcov⟩ := hsl 𝒰 h𝒰
  obtain ⟨ξ₀, hξ₀⟩ := exists_limitEndpoint_bound_of_countable (f := WithTopology.ofTopology)
    h𝒰'cnt fun U hU ↦ by
      rcases h𝒰'sub hU with ⟨ξ, k, _, rfl⟩ | ⟨β, rfl⟩
      · refine ⟨⟨Ordinal.omega0 * Order.succ (ξ : Ordinal.{0}),
          omega0_mul_lt_aleph_one_ord (succ_lt_aleph_one_ord ξ.2)⟩, ?_⟩
        rintro _ ⟨w, ⟨⟨_, hw2⟩, _⟩, rfl⟩
        exact hw2
      · refine ⟨β, ?_⟩
        rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
        exact hw
  have hst1_disj : Disjoint (iteratedStar 1 (⋃₀ 𝒰') 𝒰)
      (WithTopology.ofTopology ⁻¹' (openLongRayBlock ξ₀ ∩ sarkhelEnvelope 2 A 0)) := by
    refine disjoint_left.mpr fun y hy1 ⟨hyB0, hyE0⟩ ↦ ?_
    rw [@iteratedStar_one (SarkhelSpace 2 OpenLongRay A),
      @Topology.mem_starOf (SarkhelSpace 2 OpenLongRay A)] at hy1
    obtain ⟨V, hV𝒰, ⟨w, hwV, hwU⟩, hyV⟩ := hy1
    have hy01 : y.ofTopology ∈ A 0 ∪ A 1 := by simpa [sarkhelEnvelope_two_zero] using hyE0
    rcases hV𝒰 with ⟨ξ, k, _, rfl⟩ | ⟨β, rfl⟩
    · have hξ : ξ = ξ₀ := by
        by_contra hne
        exact (pairwise_disjoint_openLongRayBlock hne).le_bot ⟨hyV.1, hyB0⟩
      rw [hξ] at hwV
      have hw_lt : w.ofTopology < limitEndpoint ξ₀ := hξ₀ ⟨w, hwU, rfl⟩
      exact not_lt_of_ge hwV.1.1.le hw_lt
    · have hy34 : y.ofTopology ∈ A 3 ∪ A 4 := by simpa [sarkhelEnvelope_two_four] using hyV.2
      rcases hy01 with h0 | h1 <;> rcases hy34 with h3 | h4
      · exact (hA.1.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 3)).le_bot ⟨h0, h3⟩
      · exact (hA.1.pairwiseDisjoint (by decide : (0 : Fin 5) ≠ 4)).le_bot ⟨h0, h4⟩
      · exact (hA.1.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 3)).le_bot ⟨h1, h3⟩
      · exact (hA.1.pairwiseDisjoint (by decide : (1 : Fin 5) ≠ 4)).le_bot ⟨h1, h4⟩
  obtain ⟨a, haB0, ha0⟩ :=
    @Dense.inter_open_nonempty OpenLongRay OpenLongRay.instTopologicalSpace (A 0) (hA.1.dense 0)
      (openLongRayBlock ξ₀) (openLongRayBlock_open_nonempty ξ₀).1
      (openLongRayBlock_open_nonempty ξ₀).2
  have ha_mem : WithTopology.toTopology (sarkhelTopology 2 A) a ∈ iteratedStar 2 (⋃₀ 𝒰') 𝒰 :=
    hcov.symm ▸ mem_univ _
  rw [@mem_iteratedStar_succ (SarkhelSpace 2 OpenLongRay A)] at ha_mem
  obtain ⟨V, hV𝒰, ⟨y, hyV, hyst1⟩, haV⟩ := ha_mem
  rcases hV𝒰 with ⟨ξ, k, _, rfl⟩ | ⟨β, rfl⟩
  · have hξ : ξ = ξ₀ := by
      by_contra hne
      exact (pairwise_disjoint_openLongRayBlock hne).le_bot ⟨haV.1, haB0⟩
    have hk0 : k = 0 := by
      by_contra hne
      exact not_mem_sarkhelEnvelope_two_of_mem_zero hA.1 ha0 hne haV.2
    subst hξ hk0
    exact hst1_disj.le_bot ⟨hyst1, hyV⟩
  · exact not_mem_sarkhelEnvelope_two_of_mem_zero hA.1 ha0 (by decide : (4 : Fin 5) ≠ 0) haV.2

/-- Negative half of Claim 2 (`main.tex:279`) on `OpenLongRay`: for every admissible $3$-piece
Sarkhel partition `A`, `SarkhelSpace 1 OpenLongRay A` is not selectively $1$-star-ccc. -/
theorem not_isSelectivelyStarCCC_one_openLongRay_sarkhelOne {A : Fin 3 → Set OpenLongRay}
    (hA : IsLongRaySarkhelPartition A) :
    ¬ IsSelectivelyStarCCC 1 (SarkhelSpace 1 OpenLongRay A) :=
  not_isSelectivelyStarCCC_one_sarkhelSpace hA.1 not_countable_firstUncountableOrdinal
    openLongRayBlock_open_nonempty pairwise_disjoint_openLongRayBlock
    (compl_isLongRaySarkhelPartition_subset hA)

/-- Negative half of Claim 3 (`main.tex:284-287`) on `OpenLongRay`: for every admissible $5$-piece
Sarkhel partition `A`, `SarkhelSpace 2 OpenLongRay A` fails selectively $2$-star-ccc, weakly
strongly $1$-star-Lindelöf, and DCCC. -/
theorem not_starCCC_two_and_not_wssl_and_not_dccc_openLongRay_sarkhelTwo
    {A : Fin 5 → Set OpenLongRay} (hA : IsLongRaySarkhelPartition A) :
    ¬ IsSelectivelyStarCCC 2 (SarkhelSpace 2 OpenLongRay A) ∧
      ¬ IsWeaklyStronglyStarLindelof 1 (SarkhelSpace 2 OpenLongRay A) ∧
      ¬ HasDCCC (SarkhelSpace 2 OpenLongRay A) :=
  ⟨not_isSelectivelyStarCCC_two_sarkhelSpace hA.1 not_countable_firstUncountableOrdinal
     openLongRayBlock_open_nonempty pairwise_disjoint_openLongRayBlock
     (compl_isLongRaySarkhelPartition_subset hA),
   not_isWeaklyStronglyStarLindelof_one_sarkhelSpace hA.1 not_countable_firstUncountableOrdinal
     openLongRayBlock_open_nonempty pairwise_disjoint_openLongRayBlock
     (compl_isLongRaySarkhelPartition_subset hA),
   not_hasDCCC_sarkhelSpace hA.1 not_countable_firstUncountableOrdinal
     openLongRayBlock_open_nonempty pairwise_disjoint_openLongRayBlock
     (compl_isLongRaySarkhelPartition_subset hA)⟩

end LongRayCounterexamples

end Papers.arxiv_2409_15726
