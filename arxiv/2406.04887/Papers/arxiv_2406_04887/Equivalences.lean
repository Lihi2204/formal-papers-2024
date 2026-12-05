module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Xiangzhou Liu, Fei Peng, "A
   variable version of the quasi-kernel conjecture", arXiv:2406.04887,
   https://arxiv.org/abs/2406.04887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.KernelPerfectNumber
public import PaperLib.Combinatorics.Digraph.QuasiKernelConjecture

/-!
# Variable Quasi-Kernel Conjecture Equivalences and Sharpness Families (arXiv:2406.04887)

This module formalizes Section 1 (Conjecture 1.1 boundary remarks and Question 1.5) and Section 2
(Proposition 1.4 equivalences and weighted-blowup reductions) of Ai, Liu, and Peng,
*A variable version of the quasi-kernel conjecture* (`v2.tex`), on
genuine `Digraph V` carriers over `PaperLib.Combinatorics.Digraph`:

1. **Conjecture 1.1 boundary remarks**:
   - Sink-free necessity: for every `n ≥ 1`, `(⊥ : Digraph (Fin n))` is loopless yet admits no
     quasi-kernel `Q` with `(Q.ncard : ℝ) ≤ (1 / 2 : ℝ) * n`.
   - Sharpness of `1 / 2` via disjoint unions of directed `2`-cycles (`disjointUnionTwoCycle m`
     on `Fin m × Fin 2`) and directed `4`-cycles (`disjointUnionFourCycle m` on `Fin m × Fin 4`),
     each loopless, sink-free, satisfying `HasSmallQuasiKernel (1 / 2)`, with exact size `m` on
     `C₂` and minimum size `m * 2` on `C₄` (achieved by `{0, 2}` per copy), and refuting
     `HasSmallQuasiKernel α` for all `1 / 2 < α` whenever `m ≥ 1`.
2. **Weighted-blowup `III → II` reduction (`trimSourcesToSingleOut`)**:
   - Trimming each non-sink source `s ∈ D.nonSinkSourceSet` to a single chosen out-neighbor `f s`
     while preserving all arcs on `D.nonSinkSourceSetᶜ`, together with looplessness, non-sink-source
     monotone inclusion `D.nonSinkSourceSet ⊆ (D.trimSourcesToSingleOut f).nonSinkSourceSet` (and
     a `Fin 3` witness showing strict growth can occur), induced equality on
     `D.nonSinkSourceSetᶜ`, quasi-kernel trimming `Q ⊆ Q₁`, and the reusable reduction theorem
     `hasSourceSmallQuasiKernel_of_weightedBlowup`.
3. **Proposition 1.4 (Equivalences of Conjecture Scheme 1.3 parts I–III)**:
   - Full cycle of implications `I → IIsf → IIIsf → III → II` across all `α : ℝ`, yielding the
     equivalences `II ↔ III`, `IIsf ↔ IIIsf`, `II ↔ IIsf`, `III ↔ IIIsf`, and `I → III`.
   - The converse bound `II(α) → I(α / (1 + α))` and `III(α) → I(α / (1 + α))` for all `-1 < α`,
     specializing at `α = 1 / 2` to
     `LargeQuasiKernelConjecture → SmallQuasiKernelConjectureAt (1 / 3)`.
4. **Question 1.5 (Equivalence of parts III and I)**:
   - `EquivLargeSmallQuestion`, `smallQuasiKernelConjecture_imp_equivLargeSmallQuestion`, and
     `not_both_fail_hasSmall_and_hasLarge`.

## Main declarations

- `Papers.arxiv_2406_04887.bot_isQuasiKernel_iff`,
  `Papers.arxiv_2406_04887.not_exists_isQuasiKernel_card_le_half_bot`
- `Papers.arxiv_2406_04887.disjointUnionTwoCycle`,
  `Papers.arxiv_2406_04887.isLoopless_disjointUnionTwoCycle`,
  `Papers.arxiv_2406_04887.isSinkFree_disjointUnionTwoCycle`,
  `Papers.arxiv_2406_04887.disjointUnionTwoCycle_ncard_eq_of_isQuasiKernel`,
  `Papers.arxiv_2406_04887.hasSmallQuasiKernel_disjointUnionTwoCycle_half`,
  `Papers.arxiv_2406_04887.not_hasSmallQuasiKernel_disjointUnionTwoCycle_of_half_lt`
- `Papers.arxiv_2406_04887.disjointUnionFourCycle`,
  `Papers.arxiv_2406_04887.isLoopless_disjointUnionFourCycle`,
  `Papers.arxiv_2406_04887.isSinkFree_disjointUnionFourCycle`,
  `Papers.arxiv_2406_04887.disjointUnionFourCycleEvenSet`,
  `Papers.arxiv_2406_04887.isQuasiKernel_disjointUnionFourCycleEvenSet`,
  `Papers.arxiv_2406_04887.ncard_disjointUnionFourCycleEvenSet`,
  `Papers.arxiv_2406_04887.hasSmallQuasiKernel_disjointUnionFourCycle_half`,
  `Papers.arxiv_2406_04887.mul_two_le_ncard_of_isQuasiKernel_disjointUnionFourCycle`,
  `Papers.arxiv_2406_04887.not_hasSmallQuasiKernel_disjointUnionFourCycle_of_half_lt`
- `Papers.arxiv_2406_04887.trimSourcesToSingleOut`,
  `Papers.arxiv_2406_04887.trimSourcesToSingleOut_le`,
  `Papers.arxiv_2406_04887.IsLoopless.trimSourcesToSingleOut`,
  `Papers.arxiv_2406_04887.nonSinkSourceSet_subset_trimSourcesToSingleOut`,
  `Papers.arxiv_2406_04887.exists_fin_three_trimSourcesToSingleOut_nonSinkSourceSet_ne`,
  `Papers.arxiv_2406_04887.induce_trimSourcesToSingleOut_compl_nonSinkSourceSet`,
  `Papers.arxiv_2406_04887.exists_isQuasiKernel_subset_of_trimSourcesToSingleOut`,
  `Papers.arxiv_2406_04887.hasSourceSmallQuasiKernel_of_weightedBlowup`
- `smallQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelSinkFreeConjectureAt`,
  `Papers.arxiv_2406_04887.sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt`,
  `Papers.arxiv_2406_04887.largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt`,
  `Papers.arxiv_2406_04887.sourceSmallQuasiKernelConjectureAt_iff_largeQuasiKernelConjectureAt`,
  `Papers.arxiv_2406_04887.sourceSmallSinkFreeConjectureAt_iff_largeSinkFreeConjectureAt`,
  `Papers.arxiv_2406_04887.sourceSmallQuasiKernelConjectureAt_iff_sinkFree`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjectureAt_iff_sinkFree`,
  `Papers.arxiv_2406_04887.smallQuasiKernelConjectureAt_imp_largeQuasiKernelConjectureAt`,
  `sourceSmallQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add`,
  `largeQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add`,
  `Papers.arxiv_2406_04887.largeQuasiKernelConjecture_imp_smallQuasiKernelConjectureAt_one_third`
- `Papers.arxiv_2406_04887.EquivLargeSmallQuestion`,
  `Papers.arxiv_2406_04887.smallQuasiKernelConjecture_imp_equivLargeSmallQuestion`,
  `Papers.arxiv_2406_04887.not_both_fail_hasSmall_and_hasLarge`

## Source correspondence

- `v2.tex`:
  - Section 1 (Conjecture 1.1, lines 108–114): sink-free necessity on `(⊥ : Digraph (Fin n))`
    and sharpness of `1 / 2` via `disjointUnionTwoCycle` and `disjointUnionFourCycle`.
  - Section 1 (Proposition 1.4, lines 142–144) & Section 2 (lines 205–214): Proposition 1.4
    implications, equivalences, `trimSourcesToSingleOut`, and
    `hasSourceSmallQuasiKernel_of_weightedBlowup`.
  - Section 1 (Question 1.5, lines 146–150): `EquivLargeSmallQuestion`,
    `smallQuasiKernelConjecture_imp_equivLargeSmallQuestion`, and
    `not_both_fail_hasSmall_and_hasLarge`.
-/

@[expose] public section

open Finset Function Digraph

namespace Papers.arxiv_2406_04887

/-! ### 1. Section 1 Boundary Remarks and Sharpness Families -/

section SectionOneBoundaries

/-- In the empty digraph `(⊥ : Digraph V)`, every vertex is a sink, so `Set.univ` is the unique
quasi-kernel. -/
theorem bot_isQuasiKernel_iff {V : Type*} {Q : Set V} :
    (⊥ : Digraph V).IsQuasiKernel Q ↔ Q = Set.univ := by
  refine ⟨fun hQ ↦ Set.eq_univ_iff_forall.mpr fun v ↦ hQ.isSink_mem (isSink_bot v), ?_⟩
  rintro rfl
  refine isQuasiKernel_iff_forall.mpr ⟨fun _ _ _ _ h ↦ h, fun u ↦ .inl (Set.mem_univ u)⟩

/-- Necessity of sink-freeness for small quasi-kernels: for every `n ≥ 1`, `(⊥ : Digraph (Fin n))`
is loopless yet admits no quasi-kernel `Q` with `(Q.ncard : ℝ) ≤ (1 / 2 : ℝ) * n`. -/
theorem not_exists_isQuasiKernel_card_le_half_bot {n : ℕ} (hn : 1 ≤ n) :
    (⊥ : Digraph (Fin n)).IsLoopless ∧
      ¬ ∃ Q : Set (Fin n), (⊥ : Digraph (Fin n)).IsQuasiKernel Q ∧
        (Q.ncard : ℝ) ≤ (1 / 2 : ℝ) * n := by
  refine ⟨isLoopless_bot, ?_⟩
  rintro ⟨Q, hQ, hcard⟩
  rw [bot_isQuasiKernel_iff.mp hQ, Set.ncard_univ, Nat.card_fin] at hcard
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Disjoint union of `m` copies of the directed `2`-cycle `C₂` on `Fin m × Fin 2`. -/
def disjointUnionTwoCycle (m : ℕ) : Digraph (Fin m × Fin 2) where
  Adj u v := u.1 = v.1 ∧ twoCycleFinTwo.Adj u.2 v.2

/-- Definitional unfolding of `disjointUnionTwoCycle`. -/
lemma disjointUnionTwoCycle_def (m : ℕ) :
    disjointUnionTwoCycle m =
      ⟨fun u v : Fin m × Fin 2 ↦ u.1 = v.1 ∧ twoCycleFinTwo.Adj u.2 v.2⟩ := rfl

/-- Adjacency characterization for `disjointUnionTwoCycle`. -/
@[simp, grind =] theorem disjointUnionTwoCycle_adj (m : ℕ) (u v : Fin m × Fin 2) :
    (disjointUnionTwoCycle m).Adj u v ↔ u.1 = v.1 ∧ twoCycleFinTwo.Adj u.2 v.2 := .rfl

/-- `disjointUnionTwoCycle m` is loopless for every `m : ℕ`. -/
theorem isLoopless_disjointUnionTwoCycle (m : ℕ) : (disjointUnionTwoCycle m).IsLoopless :=
  fun u ⟨_, h⟩ ↦ isLoopless_twoCycleFinTwo u.2 h

/-- `disjointUnionTwoCycle m` is sink-free for every `m : ℕ`. -/
theorem isSinkFree_disjointUnionTwoCycle (m : ℕ) : (disjointUnionTwoCycle m).IsSinkFree := by
  rw [isSinkFree_iff]
  rintro ⟨i, a⟩
  obtain ⟨b, hb⟩ := isSinkFree_iff.mp isSinkFree_twoCycleFinTwo a
  exact ⟨(i, b), rfl, hb⟩

/-- Every quasi-kernel of `disjointUnionTwoCycle m` has cardinality `m` (picking one vertex per
`2`-cycle copy). -/
theorem disjointUnionTwoCycle_ncard_eq_of_isQuasiKernel (m : ℕ) {Q : Set (Fin m × Fin 2)}
    (hQ : (disjointUnionTwoCycle m).IsQuasiKernel Q) : Q.ncard = m := by
  have huniq : ∀ i : Fin m, ∃! a : Fin 2, (i, a) ∈ Q := by
    intro i
    have hex : (i, (0 : Fin 2)) ∈ Q ∨ (i, (1 : Fin 2)) ∈ Q := by
      rcases (isQuasiKernel_iff_forall.mp hQ).2 (i, 0) with h0 | ⟨v, hv, h0v⟩ |
          ⟨w, h0w, v, hv, hwv⟩
      · exact .inl h0
      · rcases v with ⟨v1, v2⟩
        rcases h0v with ⟨hi, h02⟩
        have hv1 : v2 = 1 := by fin_cases v2 <;> simp_all
        have hveq : (v1, v2) = (i, 1) := Prod.ext hi.symm hv1
        exact .inr (hveq ▸ hv)
      · rcases w with ⟨w1, w2⟩
        rcases v with ⟨v1, v2⟩
        rcases h0w with ⟨hiw, h02⟩
        rcases hwv with ⟨hwv1, hw2⟩
        have hw1 : w2 = 1 := by fin_cases w2 <;> simp_all
        have hv0 : v2 = 0 := by fin_cases v2 <;> simp_all
        have hveq : (v1, v2) = (i, 0) := Prod.ext (hiw.trans hwv1).symm hv0
        exact .inl (hveq ▸ hv)
    rcases hex with h0 | h1
    · refine ⟨0, h0, fun a ha ↦ ?_⟩
      fin_cases a
      · rfl
      · exact (hQ.isIndepSet h0 ha ⟨rfl, by simp⟩).elim
    · refine ⟨1, h1, fun a ha ↦ ?_⟩
      fin_cases a
      · exact (hQ.isIndepSet h1 ha ⟨rfl, by simp⟩).elim
      · rfl
  choose f hf using fun i ↦ (huniq i).exists
  have hQ_eq : Q = Set.range fun i : Fin m ↦ (i, f i) := by
    ext ⟨i, a⟩
    refine ⟨fun h ↦ ⟨i, Prod.ext rfl ((huniq i).unique (hf i) h)⟩, ?_⟩
    rintro ⟨j, hj⟩
    rw [← hj]
    exact hf j
  have hinj : Injective (fun i : Fin m ↦ (i, f i)) := fun i j hij ↦ congrArg Prod.fst hij
  rw [hQ_eq, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- For every `m : ℕ`, `disjointUnionTwoCycle m` satisfies `HasSmallQuasiKernel (1 / 2)`. -/
theorem hasSmallQuasiKernel_disjointUnionTwoCycle_half (m : ℕ) :
    (disjointUnionTwoCycle m).HasSmallQuasiKernel (1 / 2) := fun _ ↦ by
  let Q : Set (Fin m × Fin 2) := Set.range fun i : Fin m ↦ (i, (0 : Fin 2))
  have hQ : (disjointUnionTwoCycle m).IsQuasiKernel Q := by
    refine isQuasiKernel_iff_forall.mpr ⟨?_, fun ⟨i, a⟩ ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨-, h⟩
      exact h rfl
    · fin_cases a
      · exact .inl ⟨i, rfl⟩
      · exact .inr (.inl ⟨(i, 0), ⟨i, rfl⟩, rfl, by simp⟩)
  refine ⟨Q, hQ, ?_⟩
  rw [disjointUnionTwoCycle_ncard_eq_of_isQuasiKernel m hQ, Nat.card_prod, Nat.card_fin,
    Nat.card_fin]
  push_cast
  linarith

/-- For every `m ≥ 1` and `1 / 2 < α`, `disjointUnionTwoCycle m` fails `HasSmallQuasiKernel α`. -/
theorem not_hasSmallQuasiKernel_disjointUnionTwoCycle_of_half_lt {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα : 1 / 2 < α) : ¬ (disjointUnionTwoCycle m).HasSmallQuasiKernel α := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h (isSinkFree_disjointUnionTwoCycle m)
  rw [disjointUnionTwoCycle_ncard_eq_of_isQuasiKernel m hQ, Nat.card_prod, Nat.card_fin,
    Nat.card_fin] at hcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : (m : ℝ) ≤ (1 - α) * ((m : ℝ) * 2) := by exact_mod_cast hcard
  nlinarith

/-- Disjoint union of `m` copies of the directed `4`-cycle `C₄` on `Fin m × Fin 4`. -/
def disjointUnionFourCycle (m : ℕ) : Digraph (Fin m × Fin 4) where
  Adj u v := u.1 = v.1 ∧ fourCycleFinFour.Adj u.2 v.2

/-- Definitional unfolding of `disjointUnionFourCycle`. -/
lemma disjointUnionFourCycle_def (m : ℕ) :
    disjointUnionFourCycle m =
      ⟨fun u v : Fin m × Fin 4 ↦ u.1 = v.1 ∧ fourCycleFinFour.Adj u.2 v.2⟩ := rfl

/-- Adjacency characterization for `disjointUnionFourCycle`. -/
@[simp, grind =] theorem disjointUnionFourCycle_adj (m : ℕ) (u v : Fin m × Fin 4) :
    (disjointUnionFourCycle m).Adj u v ↔ u.1 = v.1 ∧ fourCycleFinFour.Adj u.2 v.2 := .rfl

/-- `disjointUnionFourCycle m` is loopless for every `m : ℕ`. -/
theorem isLoopless_disjointUnionFourCycle (m : ℕ) : (disjointUnionFourCycle m).IsLoopless :=
  fun u ⟨_, h⟩ ↦ isLoopless_fourCycleFinFour u.2 h

/-- `disjointUnionFourCycle m` is sink-free for every `m : ℕ`. -/
theorem isSinkFree_disjointUnionFourCycle (m : ℕ) : (disjointUnionFourCycle m).IsSinkFree := by
  rw [isSinkFree_iff]
  rintro ⟨i, a⟩
  obtain ⟨b, hb⟩ := isSinkFree_iff.mp isSinkFree_fourCycleFinFour a
  exact ⟨(i, b), rfl, hb⟩

/-- Canonical quasi-kernel `{0, 2}` per copy in `disjointUnionFourCycle m`. -/
def disjointUnionFourCycleEvenSet (m : ℕ) : Set (Fin m × Fin 4) :=
  {p | p.2 = 0 ∨ p.2 = 2}

/-- Definitional unfolding of `disjointUnionFourCycleEvenSet`. -/
lemma disjointUnionFourCycleEvenSet_def (m : ℕ) :
    disjointUnionFourCycleEvenSet m = {p : Fin m × Fin 4 | p.2 = 0 ∨ p.2 = 2} := rfl

/-- Membership characterization for `disjointUnionFourCycleEvenSet`. -/
@[simp, grind =] theorem mem_disjointUnionFourCycleEvenSet_iff {m : ℕ} {p : Fin m × Fin 4} :
    p ∈ disjointUnionFourCycleEvenSet m ↔ p.2 = 0 ∨ p.2 = 2 := .rfl

/-- `disjointUnionFourCycleEvenSet m` is a quasi-kernel of `disjointUnionFourCycle m`. -/
theorem isQuasiKernel_disjointUnionFourCycleEvenSet (m : ℕ) :
    (disjointUnionFourCycle m).IsQuasiKernel (disjointUnionFourCycleEvenSet m) := by
  refine isQuasiKernel_iff_forall.mpr ⟨?_, fun ⟨i, a⟩ ↦ ?_⟩
  · rintro ⟨i, a⟩ ha ⟨j, b⟩ hb ⟨-, hab⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab <;> simp at hab
  · fin_cases a
    · exact .inl (.inl rfl)
    · exact .inr (.inl ⟨(i, 2), .inr rfl, rfl, by simp⟩)
    · exact .inl (.inr rfl)
    · exact .inr (.inl ⟨(i, 0), .inl rfl, rfl, by simp⟩)

/-- `disjointUnionFourCycleEvenSet m` has cardinality `m * 2`. -/
theorem ncard_disjointUnionFourCycleEvenSet (m : ℕ) :
    (disjointUnionFourCycleEvenSet m).ncard = m * 2 := by
  let g : Fin m × Fin 2 → Fin m × Fin 4 := fun p ↦ (p.1, if p.2 = 0 then 0 else 2)
  have hrange : disjointUnionFourCycleEvenSet m = Set.range g := by
    ext ⟨i, a⟩
    simp only [mem_disjointUnionFourCycleEvenSet_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(i, 0), rfl⟩
      · exact ⟨(i, 1), rfl⟩
    · rintro ⟨⟨j, b⟩, hjb⟩
      have ha : a = if b = 0 then (0 : Fin 4) else 2 := (congrArg Prod.snd hjb).symm
      fin_cases b <;> simp [ha]
  have hinj : Injective g := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi : i₁ = i₂ := congrArg Prod.fst h
    have hb : (if b₁ = 0 then (0 : Fin 4) else 2) = if b₂ = 0 then 0 else 2 :=
      congrArg Prod.snd h
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- For every `m : ℕ`, `disjointUnionFourCycle m` satisfies `HasSmallQuasiKernel (1 / 2)`. -/
theorem hasSmallQuasiKernel_disjointUnionFourCycle_half (m : ℕ) :
    (disjointUnionFourCycle m).HasSmallQuasiKernel (1 / 2) := fun _ ↦ by
  refine ⟨disjointUnionFourCycleEvenSet m, isQuasiKernel_disjointUnionFourCycleEvenSet m, ?_⟩
  rw [ncard_disjointUnionFourCycleEvenSet m, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  push_cast
  linarith

private lemma fourCycleFinFour_two_le_ncard {S : Set (Fin 4)}
    (hS : fourCycleFinFour.IsQuasiKernel S) : 2 ≤ S.ncard := by
  obtain ⟨a, ha⟩ := hS.nonempty
  have hex : ∃ b ∈ S, b ≠ a := by
    rcases (isQuasiKernel_iff_forall.mp hS).2 (a + 1) with h0 | ⟨b, hb, h1⟩ |
        ⟨w, hw, b, hb, h2⟩
    · refine ⟨a + 1, h0, ?_⟩
      fin_cases a <;> decide
    · refine ⟨b, hb, ?_⟩
      intro hba; subst hba
      fin_cases b <;> simp at h1
    · refine ⟨b, hb, ?_⟩
      intro hba; subst hba
      fin_cases b <;> fin_cases w <;> simp at hw h2
  obtain ⟨b, hb, hne⟩ := hex
  have hsub : ({a, b} : Set (Fin 4)) ⊆ S := by
    rintro x (rfl | rfl)
    exacts [ha, hb]
  calc
    2 = ({a, b} : Set (Fin 4)).ncard := (Set.ncard_pair hne.symm).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)

/-- Every quasi-kernel of `disjointUnionFourCycle m` has cardinality at least `m * 2`. -/
theorem mul_two_le_ncard_of_isQuasiKernel_disjointUnionFourCycle (m : ℕ)
    {Q : Set (Fin m × Fin 4)} (hQ : (disjointUnionFourCycle m).IsQuasiKernel Q) :
    m * 2 ≤ Q.ncard := by
  classical
  have hslice : ∀ i : Fin m, fourCycleFinFour.IsQuasiKernel {a : Fin 4 | (i, a) ∈ Q} := by
    intro i
    refine isQuasiKernel_iff_forall.mpr ⟨fun a ha b hb hab ↦ hQ.isIndepSet ha hb ⟨rfl, hab⟩,
      fun a ↦ ?_⟩
    rcases (isQuasiKernel_iff_forall.mp hQ).2 (i, a) with h0 | ⟨v, hv, hiv, hv2⟩ |
        ⟨w, ⟨hiw, hw2⟩, v, hv, hwv, hv2⟩
    · exact .inl h0
    · have hvi : (i, v.2) = v := Prod.ext hiv rfl
      exact .inr (.inl ⟨v.2, hvi ▸ hv, hv2⟩)
    · have hvi : (i, v.2) = v := Prod.ext (hiw.trans hwv) rfl
      exact .inr (.inr ⟨w.2, hw2, v.2, hvi ▸ hv, hv2⟩)
  have htwo : ∀ i : Fin m, 2 ≤ ({a : Fin 4 | (i, a) ∈ Q}).ncard :=
    fun i ↦ fourCycleFinFour_two_le_ncard (hslice i)
  have hcardQ : Q.ncard = ∑ i : Fin m, ({a : Fin 4 | (i, a) ∈ Q}).ncard := by
    have heq : (Finset.univ.filter fun p : Fin m × Fin 4 ↦ p ∈ Q : Set (Fin m × Fin 4)) = Q := by
      ext p; simp
    have hsum : ∑ i : Fin m, ({a : Fin 4 | (i, a) ∈ Q}).ncard =
        ∑ i : Fin m, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ Q).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Set.ncard_coe_finset]
      congr 1; ext a; simp
    have hprod : (Finset.univ.filter fun p : Fin m × Fin 4 ↦ p ∈ Q).card =
        ∑ i : Fin m, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ Q).card := by
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    calc
      Q.ncard = (Finset.univ.filter fun p : Fin m × Fin 4 ↦ p ∈ Q).card := by
        conv_lhs => rw [← heq]
        rw [Set.ncard_coe_finset]
      _ = ∑ i : Fin m, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ Q).card := hprod
      _ = ∑ i : Fin m, ({a : Fin 4 | (i, a) ∈ Q}).ncard := hsum.symm
  calc
    m * 2 = ∑ _i : Fin m, 2 := by simp
    _ ≤ ∑ i : Fin m, ({a : Fin 4 | (i, a) ∈ Q}).ncard := Finset.sum_le_sum fun i _ ↦ htwo i
    _ = Q.ncard := hcardQ.symm

/-- For every `m ≥ 1` and `1 / 2 < α`, `disjointUnionFourCycle m` fails `HasSmallQuasiKernel α`.
-/
theorem not_hasSmallQuasiKernel_disjointUnionFourCycle_of_half_lt {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα : 1 / 2 < α) : ¬ (disjointUnionFourCycle m).HasSmallQuasiKernel α := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h (isSinkFree_disjointUnionFourCycle m)
  have hle : (m * 2 : ℝ) ≤ (Q.ncard : ℝ) := by
    exact_mod_cast mul_two_le_ncard_of_isQuasiKernel_disjointUnionFourCycle m hQ
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hcard
  have hcard' : (m * 2 : ℝ) ≤ (1 - α) * ((m : ℝ) * 4) := by
    refine hle.trans (hcard.trans_eq ?_)
    push_cast; ring
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

end SectionOneBoundaries

/-! ### 2. Trimming Non-Sink Sources and Weighted-Blowup `III → II` Reduction -/

section WeightedBlowupReduction

/-- Trim every non-sink source `s ∈ D.nonSinkSourceSet` to keep only its chosen out-neighbor
`f s`, while keeping all arcs inside `D.nonSinkSourceSetᶜ`. -/
def trimSourcesToSingleOut {V : Type*} (D : Digraph V) (f : V → V) : Digraph V where
  Adj u v :=
    (u ∈ D.nonSinkSourceSet ∧ v = f u ∧ D.Adj u v) ∨
      (u ∉ D.nonSinkSourceSet ∧ v ∉ D.nonSinkSourceSet ∧ D.Adj u v)

/-- Definitional unfolding of `trimSourcesToSingleOut`. -/
lemma trimSourcesToSingleOut_def {V : Type*} (D : Digraph V) (f : V → V) :
    trimSourcesToSingleOut D f =
      ⟨fun u v ↦ (u ∈ D.nonSinkSourceSet ∧ v = f u ∧ D.Adj u v) ∨
        (u ∉ D.nonSinkSourceSet ∧ v ∉ D.nonSinkSourceSet ∧ D.Adj u v)⟩ := rfl

/-- Adjacency characterization for `trimSourcesToSingleOut`. -/
@[simp, grind =] theorem trimSourcesToSingleOut_adj {V : Type*} (D : Digraph V) (f : V → V)
    (u v : V) :
    (trimSourcesToSingleOut D f).Adj u v ↔
      (u ∈ D.nonSinkSourceSet ∧ v = f u ∧ D.Adj u v) ∨
        (u ∉ D.nonSinkSourceSet ∧ v ∉ D.nonSinkSourceSet ∧ D.Adj u v) := .rfl

/-- `trimSourcesToSingleOut D f` is a spanning subdigraph of `D`. -/
theorem trimSourcesToSingleOut_le {V : Type*} (D : Digraph V) (f : V → V) :
    trimSourcesToSingleOut D f ≤ D := by
  rintro u v (⟨-, -, huv⟩ | ⟨-, -, huv⟩) <;> exact huv

/-- Trimming non-sink sources preserves looplessness. -/
theorem IsLoopless.trimSourcesToSingleOut {V : Type*} {D : Digraph V} (hD : D.IsLoopless)
    (f : V → V) : (trimSourcesToSingleOut D f).IsLoopless :=
  hD.anti (trimSourcesToSingleOut_le D f)

/-- Every non-sink source of `D` remains a non-sink source of `trimSourcesToSingleOut D f`
whenever `f s` is an out-neighbor of `s` for every `s ∈ D.nonSinkSourceSet`. -/
theorem nonSinkSourceSet_subset_trimSourcesToSingleOut {V : Type*} {D : Digraph V} {f : V → V}
    (hf : ∀ s ∈ D.nonSinkSourceSet, D.Adj s (f s)) :
    D.nonSinkSourceSet ⊆ (trimSourcesToSingleOut D f).nonSinkSourceSet := by
  intro s hs
  rw [mem_nonSinkSourceSet_iff]
  refine ⟨(mem_nonSinkSourceSet_iff.mp hs).1.anti (trimSourcesToSingleOut_le D f), ?_⟩
  rw [isSink_iff]; push Not
  exact ⟨f s, .inl ⟨hs, rfl, hf s hs⟩⟩

/-- Witness on `Fin 3` (`0 → 1`, `0 → 2`, `1 → 2`, choosing `f 0 = 2`) showing that trimming
non-sink sources can strictly enlarge `nonSinkSourceSet`. -/
theorem exists_fin_three_trimSourcesToSingleOut_nonSinkSourceSet_ne :
    ∃ (D : Digraph (Fin 3)) (f : Fin 3 → Fin 3),
      D.IsLoopless ∧
      (∀ s ∈ D.nonSinkSourceSet, f s ∈ D.nonSinkSourceSetᶜ ∧ D.Adj s (f s)) ∧
      (trimSourcesToSingleOut D f).nonSinkSourceSet ≠ D.nonSinkSourceSet := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩
  let f : Fin 3 → Fin 3 := fun _ ↦ 2
  have hD : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have h0 : (0 : Fin 3) ∈ D.nonSinkSourceSet := by
    refine mem_nonSinkSourceSet_iff.mpr ⟨fun u hu ↦ by fin_cases u <;> simp [D] at hu, ?_⟩
    rw [isSink_iff]; push Not; exact ⟨2, by simp [D]⟩
  have h1_not : (1 : Fin 3) ∉ D.nonSinkSourceSet := by
    intro h1
    exact (mem_nonSinkSourceSet_iff.mp h1).1 0 (by simp [D])
  have h2_not : (2 : Fin 3) ∉ D.nonSinkSourceSet := by
    intro h2
    exact (mem_nonSinkSourceSet_iff.mp h2).1 0 (by simp [D])
  have hf : ∀ s ∈ D.nonSinkSourceSet, f s ∈ D.nonSinkSourceSetᶜ ∧ D.Adj s (f s) := by
    intro s hs
    have hs0 : s = 0 := by fin_cases s <;> simp_all
    subst hs0
    exact ⟨h2_not, by simp [D, f]⟩
  have h1_in : (1 : Fin 3) ∈ (trimSourcesToSingleOut D f).nonSinkSourceSet := by
    refine mem_nonSinkSourceSet_iff.mpr ⟨fun u hu ↦ ?_, ?_⟩
    · rcases trimSourcesToSingleOut_adj D f u 1 |>.mp hu with ⟨_, h1, _⟩ |
          ⟨hu_not, _, hu1⟩
      · simp [f] at h1
      · fin_cases u <;> simp [D] at hu1
        exact hu_not h0
    · rw [isSink_iff]; push Not
      exact ⟨2, .inr ⟨h1_not, h2_not, by simp [D]⟩⟩
  refine ⟨D, f, hD, hf, fun heq ↦ ?_⟩
  rw [heq] at h1_in
  exact h1_not h1_in

/-- Restricting `trimSourcesToSingleOut D f` to `D.nonSinkSourceSetᶜ` agrees with
`D.induce D.nonSinkSourceSetᶜ`. -/
theorem induce_trimSourcesToSingleOut_compl_nonSinkSourceSet {V : Type*} (D : Digraph V)
    (f : V → V) :
    (trimSourcesToSingleOut D f).induce D.nonSinkSourceSetᶜ = D.induce D.nonSinkSourceSetᶜ := by
  ext x y
  simp only [induce_adj, trimSourcesToSingleOut_adj]
  have hx : x.1 ∉ D.nonSinkSourceSet := x.2
  have hy : y.1 ∉ D.nonSinkSourceSet := y.2
  exact ⟨fun h ↦ h.elim (fun ⟨hxs, _⟩ ↦ (hx hxs).elim) (fun ⟨_, _, hxy⟩ ↦ hxy),
    fun hxy ↦ .inr ⟨hx, hy, hxy⟩⟩

/-- Every quasi-kernel `Q₁` of `trimSourcesToSingleOut D f` trims to a quasi-kernel `Q ⊆ Q₁` of
`D` (dropping any non-sink source `s ∈ Q₁ ∩ D.nonSinkSourceSet` having a `D`-out-neighbor in
`Q₁`). -/
theorem exists_isQuasiKernel_subset_of_trimSourcesToSingleOut {V : Type*} {D : Digraph V}
    (f : V → V) {Q₁ : Set V} (hQ₁ : (trimSourcesToSingleOut D f).IsQuasiKernel Q₁) :
    ∃ Q : Set V, Q ⊆ Q₁ ∧ D.IsQuasiKernel Q := by
  let Q : Set V := Q₁ \ {s : V | s ∈ D.nonSinkSourceSet ∧ ∃ a ∈ Q₁, D.Adj s a}
  have hQ_sub : Q ⊆ Q₁ := Set.sdiff_subset
  have hcompl_sub : Q₁ ∩ D.nonSinkSourceSetᶜ ⊆ Q := fun a ⟨haQ₁, haA⟩ ↦
    ⟨haQ₁, fun ⟨haS, _⟩ ↦ haA haS⟩
  have hnot_src_of_adj : ∀ {u v : V}, D.Adj u v → v ∉ D.nonSinkSourceSet :=
    fun {_ _} huv hvS ↦ (mem_nonSinkSourceSet_iff.mp hvS).1 _ huv
  refine ⟨Q, hQ_sub, isQuasiKernel_iff_forall.mpr ⟨?_, fun u ↦ ?_⟩⟩
  · intro u hu v hv huv
    have hvA : v ∉ D.nonSinkSourceSet := hnot_src_of_adj huv
    have huA : u ∉ D.nonSinkSourceSet := fun huS ↦ hu.2 ⟨huS, v, hQ_sub hv, huv⟩
    exact hQ₁.isIndepSet (hQ_sub hu) (hQ_sub hv) (.inr ⟨huA, hvA, huv⟩)
  · rcases (isQuasiKernel_iff_forall.mp hQ₁).2 u with huQ₁ | ⟨v, hvQ₁, huv⟩ |
        ⟨w, huw, v, hvQ₁, hwv⟩
    · by_cases huQ : u ∈ Q
      · exact .inl huQ
      · have hnot : ¬ (u ∈ D.nonSinkSourceSet ∧ ∃ a ∈ Q₁, D.Adj u a) → u ∈ Q :=
          fun h ↦ ⟨huQ₁, h⟩
        have hex : u ∈ D.nonSinkSourceSet ∧ ∃ a ∈ Q₁, D.Adj u a := by
          by_contra hc; exact huQ (hnot hc)
        obtain ⟨-, a, haQ₁, hua⟩ := hex
        exact .inr (.inl ⟨a, hcompl_sub ⟨haQ₁, hnot_src_of_adj hua⟩, hua⟩)
    · have huvD : D.Adj u v := trimSourcesToSingleOut_le D f huv
      exact .inr (.inl ⟨v, hcompl_sub ⟨hvQ₁, hnot_src_of_adj huvD⟩, huvD⟩)
    · have huwD : D.Adj u w := trimSourcesToSingleOut_le D f huw
      have hwvD : D.Adj w v := trimSourcesToSingleOut_le D f hwv
      exact .inr (.inr ⟨w, huwD, v, hcompl_sub ⟨hvQ₁, hnot_src_of_adj hwvD⟩, hwvD⟩)

private lemma blowup_saturate_isQuasiKernel {W : Type*} {D₀ : Digraph W} {w : W → ℕ}
    (hw : ∀ a, 1 ≤ w a) {Q_B₀ : Set (Σ a : W, Fin (w a))}
    (hQ_B₀ : (D₀.weightedBlowup w).IsQuasiKernel Q_B₀) :
    let Q_A : Set W := Sigma.fst '' Q_B₀
    let Q_B : Set (Σ a : W, Fin (w a)) := Sigma.fst ⁻¹' Q_A
    (D₀.weightedBlowup w).IsQuasiKernel Q_B ∧
      D₀.IsQuasiKernel Q_A ∧
      (D₀.weightedBlowup w).closedInNeighborSet Q_B₀ ⊆
        (D₀.weightedBlowup w).closedInNeighborSet Q_B ∧
      ∀ x : Σ a : W, Fin (w a),
        x ∈ (D₀.weightedBlowup w).closedInNeighborSet Q_B ↔
          x.1 ∈ D₀.closedInNeighborSet Q_A := by
  intro Q_A Q_B
  have hQ_B₀_sub : Q_B₀ ⊆ Q_B := fun x hx ↦ ⟨x, hx, rfl⟩
  have hQ_A_indep : D₀.IsIndepSet Q_A := by
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ hab
    exact hQ_B₀.isIndepSet hx hy ((weightedBlowup_adj D₀ w x y).mpr hab)
  have hQ_B_indep : (D₀.weightedBlowup w).IsIndepSet Q_B := fun x hx y hy hxy ↦
    hQ_A_indep hx hy ((weightedBlowup_adj D₀ w x y).mp hxy)
  have hQ_B_qk : (D₀.weightedBlowup w).IsQuasiKernel Q_B :=
    isQuasiKernel_iff.mpr ⟨hQ_B_indep, Set.eq_univ_of_univ_subset
      (hQ_B₀.2 ▸ (D₀.weightedBlowup w).closedTwoStepInNeighborSet_mono hQ_B₀_sub)⟩
  have hQ_A_qk : D₀.IsQuasiKernel Q_A := by
    refine isQuasiKernel_iff_forall.mpr ⟨hQ_A_indep, fun a ↦ ?_⟩
    let x₀ : Σ b : W, Fin (w b) := ⟨a, ⟨0, hw a⟩⟩
    rcases (isQuasiKernel_iff_forall.mp hQ_B₀).2 x₀ with hx₀ | ⟨y, hy, hx₀y⟩ |
        ⟨z, hx₀z, y, hy, hzy⟩
    · exact .inl ⟨x₀, hx₀, rfl⟩
    · exact .inr (.inl ⟨y.1, ⟨y, hy, rfl⟩, (weightedBlowup_adj D₀ w x₀ y).mp hx₀y⟩)
    · exact .inr (.inr ⟨z.1, (weightedBlowup_adj D₀ w x₀ z).mp hx₀z, y.1, ⟨y, hy, rfl⟩,
        (weightedBlowup_adj D₀ w z y).mp hzy⟩)
  have hcl_sub : (D₀.weightedBlowup w).closedInNeighborSet Q_B₀ ⊆
      (D₀.weightedBlowup w).closedInNeighborSet Q_B :=
    (D₀.weightedBlowup w).closedInNeighborSet_mono hQ_B₀_sub
  have hcl_iff : ∀ x : Σ a : W, Fin (w a),
      x ∈ (D₀.weightedBlowup w).closedInNeighborSet Q_B ↔
        x.1 ∈ D₀.closedInNeighborSet Q_A := by
    intro x
    simp only [mem_closedInNeighborSet_iff, weightedBlowup_adj]
    constructor
    · rintro (hx | ⟨y, hy, hxy⟩)
      exacts [.inl hx, .inr ⟨y.1, hy, hxy⟩]
    · rintro (hx | ⟨b, hb, hxb⟩)
      · exact .inl hx
      · exact .inr ⟨⟨b, ⟨0, hw b⟩⟩, hb, hxb⟩
  exact ⟨hQ_B_qk, hQ_A_qk, hcl_sub, hcl_iff⟩

private lemma trimmed_lift_isQuasiKernel {V : Type*} {D : Digraph V} {f : V → V}
    (hf : ∀ s ∈ D.nonSinkSourceSet, D.Adj s (f s))
    (hfA : ∀ s ∈ D.nonSinkSourceSet, f s ∈ D.nonSinkSourceSetᶜ)
    {Q_A : Set (D.nonSinkSourceSetᶜ : Set V)}
    (hQ_A : (D.induce D.nonSinkSourceSetᶜ).IsQuasiKernel Q_A) :
    let A' : Set (D.nonSinkSourceSetᶜ : Set V) :=
      ((D.induce D.nonSinkSourceSetᶜ).closedInNeighborSet Q_A)ᶜ
    let Q₁ : Set V :=
      (Subtype.val '' Q_A) ∪
        {s : V | ∃ hs : s ∈ D.nonSinkSourceSet,
          (⟨f s, hfA s hs⟩ : (D.nonSinkSourceSetᶜ : Set V)) ∈ A'}
    (trimSourcesToSingleOut D f).IsQuasiKernel Q₁ := by
  intro A' Q₁
  let D₁ := trimSourcesToSingleOut D f
  have hQ_A_indep : D₁.IsIndepSet (Subtype.val '' Q_A) := by
    rw [← induce_trimSourcesToSingleOut_compl_nonSinkSourceSet D f] at hQ_A
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hQ_A.isIndepSet hx hy (induce_adj.mpr hxy)
  refine isQuasiKernel_iff_forall.mpr ⟨?_, fun u ↦ ?_⟩
  · intro x hx y hy hxy
    rcases hx with ⟨x', hx', rfl⟩ | ⟨hxS, hxA'⟩ <;> rcases hy with ⟨y', hy', rfl⟩ | ⟨hyS, hyA'⟩
    · exact hQ_A_indep ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩ hxy
    · exact (mem_nonSinkSourceSet_iff.mp hyS).1 x'.1 (trimSourcesToSingleOut_le D f hxy)
    · rcases trimSourcesToSingleOut_adj D f x y'.1 |>.mp hxy with ⟨-, hy_eq, _⟩ | ⟨hx_not, _⟩
      · apply hxA'
        have hy_sub : (⟨f x, hfA x hxS⟩ : (D.nonSinkSourceSetᶜ : Set V)) = y' :=
          Subtype.ext hy_eq.symm
        exact mem_closedInNeighborSet_iff.mpr (.inl (hy_sub ▸ hy'))
      · exact hx_not hxS
    · exact (mem_nonSinkSourceSet_iff.mp hyS).1 x (trimSourcesToSingleOut_le D f hxy)
  · by_cases hu : u ∈ D.nonSinkSourceSet
    · let a : (D.nonSinkSourceSetᶜ : Set V) := ⟨f u, hfA u hu⟩
      have hua : D₁.Adj u a.1 := .inl ⟨hu, rfl, hf u hu⟩
      by_cases haA' : a ∈ A'
      · exact .inl (.inr ⟨hu, haA'⟩)
      · have ha_cl : a ∈ (D.induce D.nonSinkSourceSetᶜ).closedInNeighborSet Q_A := not_not.mp haA'
        rw [mem_closedInNeighborSet_iff] at ha_cl
        rcases ha_cl with haQ | ⟨b, hbQ, hab⟩
        · exact .inr (.inl ⟨a.1, .inl ⟨a, haQ, rfl⟩, hua⟩)
        · have hab₁ : D₁.Adj a.1 b.1 := .inr ⟨a.2, b.2, induce_adj.mp hab⟩
          exact .inr (.inr ⟨a.1, hua, b.1, .inl ⟨b, hbQ, rfl⟩, hab₁⟩)
    · have hu_reach := (isQuasiKernel_iff_forall.mp hQ_A).2 ⟨u, hu⟩
      rcases hu_reach with huQ | ⟨b, hbQ, hub⟩ | ⟨z, huz, b, hbQ, hzb⟩
      · exact .inl (.inl ⟨⟨u, hu⟩, huQ, rfl⟩)
      · exact .inr (.inl ⟨b.1, .inl ⟨b, hbQ, rfl⟩, .inr ⟨hu, b.2, induce_adj.mp hub⟩⟩)
      · exact .inr (.inr ⟨z.1, .inr ⟨hu, z.2, induce_adj.mp huz⟩, b.1, .inl ⟨b, hbQ, rfl⟩,
          .inr ⟨z.2, b.2, induce_adj.mp hzb⟩⟩)

private lemma blowup_compl_ncard {A S : Type*} [Finite A] [Finite S] {D₀ : Digraph A}
    (g : S → A) (C : ℕ) (w : A → ℕ)
    (hw_eq : ∀ a : A, w a = C * ({s : S | g s = a}).ncard + 1)
    {Q_A : Set A} {Q_B : Set (Σ a : A, Fin (w a))}
    (hcl_iff : ∀ x, x ∈ (D₀.weightedBlowup w).closedInNeighborSet Q_B ↔
      x.1 ∈ D₀.closedInNeighborSet Q_A) :
    let A' : Set A := (D₀.closedInNeighborSet Q_A)ᶜ
    (((D₀.weightedBlowup w).closedInNeighborSet Q_B)ᶜ).ncard =
      C * ({s : S | g s ∈ A'}).ncard + A'.ncard := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype S
  intro A'
  let B := D₀.weightedBlowup w
  have hw_fin : ∀ a : A, w a = C * #{s : S | g s = a} + 1 := fun a ↦ by
    rw [hw_eq a, ← Set.ncard_coe_finset (Finset.univ.filter fun s : S ↦ g s = a)]
    have heq_a : (Finset.univ.filter fun s : S ↦ g s = a : Set S) = {s : S | g s = a} := by
      ext s; simp
    rw [heq_a]
  have heq_set : (Finset.univ.filter fun x : Σ a : A, Fin (w a) ↦
      x ∉ B.closedInNeighborSet Q_B : Set (Σ a : A, Fin (w a))) =
      (B.closedInNeighborSet Q_B)ᶜ := by ext x; simp
  have hcard_filt : (Finset.univ.filter fun x : Σ a : A, Fin (w a) ↦
      x ∉ B.closedInNeighborSet Q_B).card =
      ∑ a : A, if a ∈ A' then w a else 0 := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : ∀ j : Fin (w a), (⟨a, j⟩ ∉ B.closedInNeighborSet Q_B ↔ a ∈ A') := fun j ↦ by
      rw [hcl_iff ⟨a, j⟩]; rfl
    simp_rw [hmem]
    by_cases ha : a ∈ A' <;> simp [ha]
  have hcard_S : ({s : S | g s ∈ A'}).ncard =
      ∑ a : A, if a ∈ A' then #{s : S | g s = a} else 0 := by
    have heq_s : (Finset.univ.filter fun s : S ↦ g s ∈ A' : Set S) = {s : S | g s ∈ A'} := by
      ext s; simp
    have hite : ∀ s : S, (if g s ∈ A' then 1 else 0) =
        ∑ a : A, if a ∈ A' then (if g s = a then 1 else 0) else 0 := fun s ↦ by
      split_ifs with hg
      · rw [Finset.sum_eq_single (g s)]
        · simp [hg]
        · intro a _ hne; simp [hne.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        intro a _
        split_ifs with ha hga
        · exact (hg (hga ▸ ha)).elim
        · rfl
        · rfl
    calc
      ({s : S | g s ∈ A'}).ncard = (Finset.univ.filter fun s : S ↦ g s ∈ A').card := by
        conv_lhs => rw [← heq_s]
        rw [Set.ncard_coe_finset]
      _ = ∑ s : S, if g s ∈ A' then 1 else 0 := Finset.card_filter _ _
      _ = ∑ s : S, ∑ a : A, if a ∈ A' then (if g s = a then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun s _ ↦ hite s
      _ = ∑ a : A, ∑ s : S, if a ∈ A' then (if g s = a then 1 else 0) else 0 :=
        Finset.sum_comm
      _ = ∑ a : A, if a ∈ A' then #{s : S | g s = a} else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_filter]
        by_cases ha : a ∈ A' <;> simp [ha]
  have hcard_A' : A'.ncard = ∑ a : A, if a ∈ A' then 1 else 0 := by
    have heq_a : (Finset.univ.filter fun a : A ↦ a ∈ A' : Set A) = A' := by ext a; simp
    conv_lhs => rw [← heq_a]
    rw [Set.ncard_coe_finset, Finset.card_filter]
  have hfin_eq : (Finset.univ.filter fun x : Σ a : A, Fin (w a) ↦
      x ∉ B.closedInNeighborSet Q_B).card = C * ({s : S | g s ∈ A'}).ncard + A'.ncard := by
    rw [hcard_filt, hcard_S, hcard_A', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ A' <;> simp [ha, hw_fin a]
  conv_lhs => rw [← heq_set]
  rwa [Set.ncard_coe_finset]

private lemma hasSourceSmallQuasiKernel_of_weightedBlowup_at_C {V : Type*} [Finite V]
    {D : Digraph V} {α : ℝ} (f : V → V) (hf : ∀ s ∈ D.nonSinkSourceSet, D.Adj s (f s))
    (hfA : ∀ s ∈ D.nonSinkSourceSet, f s ∈ D.nonSinkSourceSetᶜ)
    (hB : ∀ w : (D.nonSinkSourceSetᶜ : Set V) → ℕ, (∀ a, 1 ≤ w a) →
      ((D.induce D.nonSinkSourceSetᶜ).weightedBlowup w).HasLargeQuasiKernel α)
    {C : ℕ} (hC : 1 ≤ C) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧
      (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ) +
        (1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / (C : ℝ) := by
  classical
  cases nonempty_fintype V
  let S : Set V := D.nonSinkSourceSet
  let A : Set V := Sᶜ
  let g : S → A := fun s ↦ ⟨f s.1, hfA s.1 s.2⟩
  let w : A → ℕ := fun a ↦ C * #{s : S | g s = a} + 1
  have hw : ∀ a, 1 ≤ w a := fun a ↦ by dsimp [w]; omega
  let B := (D.induce A).weightedBlowup w
  obtain ⟨Q_B₀, hQ_B₀, hbound⟩ := hB w hw
  obtain ⟨hQ_B, hQ_A, hcl_sub, hcl_iff⟩ := blowup_saturate_isQuasiKernel hw hQ_B₀
  let Q_A : Set A := Sigma.fst '' Q_B₀
  let Q_B : Set (Σ a : A, Fin (w a)) := Sigma.fst ⁻¹' Q_A
  let A' : Set A := ((D.induce A).closedInNeighborSet Q_A)ᶜ
  let Q₁ : Set V := (Subtype.val '' Q_A) ∪ {s : V | ∃ hs : s ∈ S, g ⟨s, hs⟩ ∈ A'}
  have hQ₁ : (trimSourcesToSingleOut D f).IsQuasiKernel Q₁ :=
    trimmed_lift_isQuasiKernel hf hfA hQ_A
  obtain ⟨Q, hQ_sub, hQ⟩ := exists_isQuasiKernel_subset_of_trimSourcesToSingleOut f hQ₁
  have hV_B : Nat.card (Σ a : A, Fin (w a)) = C * S.ncard + A.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    have hsum : ∑ a : A, w a = C * ∑ a : A, #{s : S | g s = a} + Fintype.card A := by
      simp only [w, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_one]
    have hfib : ∑ a : A, #{s : S | g s = a} = Fintype.card S := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    rw [hsum, hfib, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  have hw_eq : ∀ a : A, w a = C * ({s : S | g s = a}).ncard + 1 := fun a ↦ by
    dsimp [w]
    rw [← Set.ncard_coe_finset (Finset.univ.filter fun s : S ↦ g s = a)]
    have heq_a : (Finset.univ.filter fun s : S ↦ g s = a : Set S) = {s : S | g s = a} := by
      ext s; simp
    rw [heq_a]
  have hB_compl : ((B.closedInNeighborSet Q_B)ᶜ).ncard =
      C * ({s : S | g s ∈ A'}).ncard + A'.ncard :=
    blowup_compl_ncard g C w hw_eq hcl_iff
  have hQ₁_le : Q₁.ncard ≤ A.ncard + ({s : S | g s ∈ A'}).ncard := by
    have h1 : (Subtype.val '' Q_A).ncard ≤ A.ncard := by
      rw [Set.ncard_image_of_injective Q_A Subtype.val_injective, ← Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard (Set.subset_univ Q_A) Set.finite_univ).trans_eq
        (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    have h2 : ({s : V | ∃ hs : s ∈ S, g ⟨s, hs⟩ ∈ A'}).ncard = ({s : S | g s ∈ A'}).ncard := by
      have him : Subtype.val '' {s : S | g s ∈ A'} = {s : V | ∃ hs : s ∈ S, g ⟨s, hs⟩ ∈ A'} := by
        ext v; exact ⟨fun ⟨s, hs, hsv⟩ ↦ ⟨hsv ▸ s.2, by subst hsv; exact hs⟩,
          fun ⟨hv, hg⟩ ↦ ⟨⟨v, hv⟩, hg, rfl⟩⟩
      rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h1 h2.le)
  have hQ_le : Q.ncard ≤ Q₁.ncard := Set.ncard_le_ncard hQ_sub (Set.toFinite Q₁)
  have hbound' : α * (Nat.card (Σ a : A, Fin (w a)) : ℝ) ≤
      ((B.closedInNeighborSet Q_B).ncard : ℝ) := by
    refine hbound.trans ?_
    exact_mod_cast Set.ncard_le_ncard hcl_sub (Set.toFinite _)
  have hpart_B : (B.closedInNeighborSet Q_B).ncard + ((B.closedInNeighborSet Q_B)ᶜ).ncard =
      Nat.card (Σ a : A, Fin (w a)) := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hpart_V : S.ncard + A.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hC_mul : (C : ℝ) * (({s : S | g s ∈ A'}).ncard : ℝ) ≤
      (1 - α) * ((C : ℝ) * (S.ncard : ℝ) + (A.ncard : ℝ)) := by
    have hV_BR : (Nat.card (Σ a : A, Fin (w a)) : ℝ) =
        (C : ℝ) * (S.ncard : ℝ) + (A.ncard : ℝ) := by exact_mod_cast hV_B
    have h1 : (((B.closedInNeighborSet Q_B)ᶜ).ncard : ℝ) ≤
        (1 - α) * ((C : ℝ) * (S.ncard : ℝ) + (A.ncard : ℝ)) := by
      have hpartR : ((B.closedInNeighborSet Q_B).ncard : ℝ) +
          (((B.closedInNeighborSet Q_B)ᶜ).ncard : ℝ) =
          (Nat.card (Σ a : A, Fin (w a)) : ℝ) := by exact_mod_cast hpart_B
      rw [hV_BR] at hpartR hbound'
      linarith
    have h2 : (C : ℝ) * (({s : S | g s ∈ A'}).ncard : ℝ) ≤
        (((B.closedInNeighborSet Q_B)ᶜ).ncard : ℝ) := by
      rw [hB_compl]; push_cast; linarith [show (0 : ℝ) ≤ (A'.ncard : ℝ) from Nat.cast_nonneg _]
    linarith
  have hdiv : (({s : S | g s ∈ A'}).ncard : ℝ) ≤
      (1 - α) * (S.ncard : ℝ) + (1 - α) * (A.ncard : ℝ) / (C : ℝ) := by
    have hC_ne : (C : ℝ) ≠ 0 := hC_pos.ne'
    have hdiv' : (C : ℝ) * (({s : S | g s ∈ A'}).ncard : ℝ) / (C : ℝ) ≤
        ((1 - α) * ((C : ℝ) * (S.ncard : ℝ) + (A.ncard : ℝ))) / (C : ℝ) :=
      div_le_div_of_nonneg_right hC_mul hC_pos.le
    calc
      (({s : S | g s ∈ A'}).ncard : ℝ)
          = (C : ℝ) * (({s : S | g s ∈ A'}).ncard : ℝ) / (C : ℝ) := by
            field_simp
      _ ≤ ((1 - α) * ((C : ℝ) * (S.ncard : ℝ) + (A.ncard : ℝ))) / (C : ℝ) := hdiv'
      _ = (1 - α) * (S.ncard : ℝ) + (1 - α) * (A.ncard : ℝ) / (C : ℝ) := by
            field_simp
  have hQ_real : (Q.ncard : ℝ) ≤ (A.ncard : ℝ) + (({s : S | g s ∈ A'}).ncard : ℝ) := by
    exact_mod_cast hQ_le.trans hQ₁_le
  have hV_real : (Nat.card V : ℝ) = (S.ncard : ℝ) + (A.ncard : ℝ) := by exact_mod_cast hpart_V.symm
  refine ⟨Q, hQ, ?_⟩
  linarith

/-- **Weighted-blowup large-to-source-small reduction**: if every positive weighted blowup of
`D.induce D.nonSinkSourceSetᶜ` satisfies `HasLargeQuasiKernel α`, then `D` satisfies
`HasSourceSmallQuasiKernel α`. -/
theorem hasSourceSmallQuasiKernel_of_weightedBlowup {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ}
    (hB : ∀ w : (D.nonSinkSourceSetᶜ : Set V) → ℕ, (∀ a, 1 ≤ w a) →
      ((D.induce D.nonSinkSourceSetᶜ).weightedBlowup w).HasLargeQuasiKernel α) :
    D.HasSourceSmallQuasiKernel α := by
  classical
  by_cases hα0 : α ≤ 0
  · exact hD.hasSourceSmallQuasiKernel_of_nonpos hα0
  have hex : ∀ s ∈ D.nonSinkSourceSet, ∃ v : V, D.Adj s v := fun s hs ↦ by
    have hns := (mem_nonSinkSourceSet_iff.mp hs).2
    rw [isSink_iff] at hns
    push Not at hns
    exact hns
  let f : V → V := fun s ↦ if hs : s ∈ D.nonSinkSourceSet then (hex s hs).choose else s
  have hf : ∀ s ∈ D.nonSinkSourceSet, D.Adj s (f s) := fun s hs ↦ by
    dsimp only [f]
    split_ifs
    exact (hex s hs).choose_spec
  have hfA : ∀ s ∈ D.nonSinkSourceSet, f s ∈ D.nonSinkSourceSetᶜ := fun s hs hfs ↦
    (mem_nonSinkSourceSet_iff.mp hfs).1 s (hf s hs)
  by_cases hα1 : 1 ≤ α
  · obtain ⟨Q, hQ, hbound⟩ := hasSourceSmallQuasiKernel_of_weightedBlowup_at_C f hf hfA hB
      (C := 1) le_rfl
    have hnonpos : (1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / (1 : ℝ) ≤ 0 := by
      have h1 : 1 - α ≤ 0 := by linarith
      have h2 : (0 : ℝ) ≤ ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact ⟨Q, hQ, by linarith⟩
  · have hα_pos : 0 < α := not_le.mp hα0
    have hα_lt : α < 1 := not_le.mp hα1
    let M : ℝ := (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ)
    have hS_le : D.nonSinkSourceSet.ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hS_leR : (D.nonSinkSourceSet.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hS_le
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      nlinarith [show (0 : ℝ) ≤ (D.nonSinkSourceSet.ncard : ℝ) from Nat.cast_nonneg _]
    let k : ℕ := ⌊M⌋₊
    let δ : ℝ := (k + 1 : ℝ) - M
    have hδ_pos : 0 < δ := by
      dsimp [δ, k]
      linarith [Nat.lt_floor_add_one M]
    obtain ⟨C₀, hC₀⟩ := exists_nat_gt ((1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / δ)
    let C : ℕ := max 1 C₀
    have hC_ge : 1 ≤ C := le_max_left 1 C₀
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_ge
    have hC_gt : (1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / δ < (C : ℝ) :=
      hC₀.trans_le (by exact_mod_cast le_max_right 1 C₀)
    have herr_lt : (1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / (C : ℝ) < δ := by
      rw [div_lt_iff₀ hC_pos]
      rw [div_lt_iff₀ hδ_pos] at hC_gt
      linarith
    obtain ⟨Q, hQ, hbound⟩ := hasSourceSmallQuasiKernel_of_weightedBlowup_at_C f hf hfA hB hC_ge
    have hlt_succ : (Q.ncard : ℝ) < (k : ℝ) + 1 := by
      change (Q.ncard : ℝ) ≤ M + (1 - α) * ((D.nonSinkSourceSetᶜ : Set V).ncard : ℝ) / (C : ℝ)
        at hbound
      dsimp [δ] at herr_lt
      linarith
    have hQ_lt : Q.ncard < k + 1 := by exact_mod_cast hlt_succ
    have hQ_le_k : (Q.ncard : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hQ_lt
    exact ⟨Q, hQ, hQ_le_k.trans (Nat.floor_le hM_nonneg)⟩

end WeightedBlowupReduction

/-! ### 3. Proposition 1.4: Variable Conjecture Equivalences -/

section Equivalences

/-- For every `α : ℝ`, `SmallQuasiKernelConjectureAt α` implies
`SourceSmallQuasiKernelSinkFreeConjectureAt α`. -/
theorem smallQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelSinkFreeConjectureAt (α : ℝ) :
    SmallQuasiKernelConjectureAt α → SourceSmallQuasiKernelSinkFreeConjectureAt α :=
  SmallQuasiKernelConjectureAt.sourceSmallQuasiKernelSinkFreeConjectureAt

private lemma sourceSmallSinkFree_to_largeSinkFree_pos {α : ℝ} (hα : 0 < α)
    (h : SourceSmallQuasiKernelSinkFreeConjectureAt α) :
    LargeQuasiKernelSinkFreeConjectureAt α := by
  rw [largeQuasiKernelSinkFreeConjectureAt_iff_finite.{0}]
  intro V _ D hD hs
  classical
  by_cases hem : IsEmpty V
  · exact hasLargeQuasiKernel_of_isEmpty D α
  · rw [not_isEmpty_iff] at hem
    cases nonempty_fintype V
    let n : ℕ := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos
    have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα (by exact_mod_cast hn_pos)
    let m : ℕ := ⌈α * (n : ℝ)⌉₊
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hαn_pos
    have hm_sub : ((m - 1 : ℕ) : ℝ) < α * (n : ℝ) :=
      Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)
    let ε : ℝ := α * (n : ℝ) - ((m - 1 : ℕ) : ℝ)
    have hε_pos : 0 < ε := sub_pos.mpr hm_sub
    obtain ⟨C₀, hC₀⟩ := exists_nat_gt ((n : ℝ) / ε)
    let C : ℕ := max 1 C₀
    have hC_ge : 1 ≤ C := le_max_left 1 C₀
    have hC_pos : 0 < C := hC_ge
    have hC_gt : (n : ℝ) < (C : ℝ) * ε := by
      have h1 : (n : ℝ) / ε < (C : ℝ) := hC₀.trans_le (by exact_mod_cast le_max_right 1 C₀)
      rwa [div_lt_iff₀ hε_pos] at h1
    let D' : Digraph (V ⊕ (V × Fin C)) :=
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inl v => D.Adj u v
          | .inr (v, _), .inl w => v = w
          | _, _ => False }
    have hD' : D'.IsLoopless := by
      rintro (u | ⟨v, i⟩) hadj
      · exact hD u hadj
      · exact hadj
    have hs' : D'.IsSinkFree := by
      rw [isSinkFree_iff]
      rintro (u | ⟨v, i⟩)
      · obtain ⟨w, huw⟩ := isSinkFree_iff.mp hs u
        exact ⟨.inl w, huw⟩
      · exact ⟨.inl v, rfl⟩
    have hns' : D'.nonSinkSourceSet = Set.range Sum.inr := by
      ext (u | ⟨v, i⟩)
      · simp only [mem_nonSinkSourceSet_iff, isSource_iff, Set.mem_range, reduceCtorEq,
          exists_false, iff_false, not_and]
        intro hsrc _
        exact hsrc (.inr (u, ⟨0, hC_pos⟩)) rfl
      · simp only [mem_nonSinkSourceSet_iff, Set.mem_range, exists_apply_eq_apply, iff_true]
        refine ⟨fun x hx ↦ ?_, fun hsk ↦ hsk (.inl v) rfl⟩
        rcases x with u | ⟨w, j⟩ <;> exact hx
    have hns_card : D'.nonSinkSourceSet.ncard = C * n := by
      rw [hns', Set.ncard_range_of_injective Sum.inr_injective, Nat.card_prod, Nat.card_fin,
        Nat.card_eq_fintype_card, mul_comm]
    have hcard_V' : Nat.card (V ⊕ (V × Fin C)) = (C + 1) * n := by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
      change n + n * C = (C + 1) * n
      ring
    obtain ⟨Q', hQ', hQ'_card⟩ :=
      (sourceSmallQuasiKernelSinkFreeConjectureAt_iff_finite.{0} α).mp h _ D' hD' hs'
    let Q : Set V := Sum.inl ⁻¹' Q'
    have hQ : D.IsQuasiKernel Q := by
      refine isQuasiKernel_iff_forall.mpr ⟨fun u hu v hv huv ↦ hQ'.isIndepSet hu hv huv,
        fun u ↦ ?_⟩
      rcases (isQuasiKernel_iff_forall.mp hQ').2 (.inl u) with hu | ⟨y, hy, huy⟩ |
          ⟨z, huz, y, hy, hzy⟩
      · exact .inl hu
      · rcases y with v | ⟨v, j⟩
        · exact .inr (.inl ⟨v, hy, huy⟩)
        · exact huy.elim
      · rcases z with w | ⟨w, j⟩
        · rcases y with v | ⟨v, k⟩
          · exact .inr (.inr ⟨w, huz, v, hy, hzy⟩)
          · exact hzy.elim
        · exact huz.elim
    have hinr_mem : ∀ v ∉ D.closedInNeighborSet Q, ∀ i : Fin C, Sum.inr (v, i) ∈ Q' := by
      intro v hv i
      rcases (isQuasiKernel_iff_forall.mp hQ').2 (.inr (v, i)) with hvQ' | ⟨y, hy, hvy⟩ |
          ⟨z, hvz, y, hy, hzy⟩
      · exact hvQ'
      · rcases y with w | ⟨w, j⟩
        · obtain rfl : v = w := hvy
          exact (hv (mem_closedInNeighborSet_iff.mpr (.inl hy))).elim
        · exact hvy.elim
      · rcases z with w | ⟨w, j⟩
        · obtain rfl : v = w := hvz
          rcases y with u | ⟨u, k⟩
          · exact (hv (mem_closedInNeighborSet_iff.mpr (.inr ⟨u, hy, hzy⟩))).elim
          · exact hzy.elim
        · exact hvz.elim
    let T : Set (V ⊕ (V × Fin C)) :=
      Set.range fun p : ((D.closedInNeighborSet Q)ᶜ : Set V) × Fin C ↦ Sum.inr (p.1.1, p.2)
    have hT_sub : T ⊆ Q' := by
      rintro _ ⟨⟨⟨v, hv⟩, i⟩, rfl⟩
      exact hinr_mem v hv i
    have hT_card : T.ncard = ((D.closedInNeighborSet Q)ᶜ).ncard * C := by
      have hinj : Injective fun p : ((D.closedInNeighborSet Q)ᶜ : Set V) × Fin C ↦
          (Sum.inr (p.1.1, p.2) : V ⊕ (V × Fin C)) := by
        rintro ⟨⟨v₁, _⟩, i₁⟩ ⟨⟨v₂, _⟩, i₂⟩ h
        have h' := Sum.inr_injective h
        have hf1 : v₁ = v₂ := congrArg Prod.fst h'
        have hf2 : i₁ = i₂ := congrArg Prod.snd h'
        exact Prod.ext (Subtype.ext hf1) hf2
      rw [Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
    have hpart : (D.closedInNeighborSet Q).ncard + ((D.closedInNeighborSet Q)ᶜ).ncard = n := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hQ'_ge : ((n - (D.closedInNeighborSet Q).ncard) * C : ℕ) ≤ Q'.ncard := by
      have h1 : ((D.closedInNeighborSet Q)ᶜ).ncard = n - (D.closedInNeighborSet Q).ncard := by omega
      rw [← h1, ← hT_card]
      exact Set.ncard_le_ncard hT_sub (Set.toFinite Q')
    let k : ℕ := (D.closedInNeighborSet Q).ncard
    have hk_le : k ≤ n := by omega
    have hQ'_geR : ((n : ℝ) - (k : ℝ)) * (C : ℝ) ≤ (Q'.ncard : ℝ) := by
      have hcast : (((n - k) * C : ℕ) : ℝ) ≤ (Q'.ncard : ℝ) := by exact_mod_cast hQ'_ge
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      rwa [Nat.cast_mul, hsub] at hcast
    rw [hcard_V', hns_card] at hQ'_card
    have hQ'_cardR : (Q'.ncard : ℝ) ≤ ((C : ℝ) + 1) * (n : ℝ) - α * ((C : ℝ) * (n : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hQ'_card
    have hmul_le : (C : ℝ) * (α * (n : ℝ) - (k : ℝ)) ≤ (n : ℝ) := by linarith
    have hk_ge : α * (n : ℝ) ≤ (k : ℝ) := by
      by_contra hlt
      have hk_lt_m : k < m := Nat.lt_ceil.mpr (not_le.mp hlt)
      have hk_le_m : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt hk_lt_m
      have hε_le : ε ≤ α * (n : ℝ) - (k : ℝ) := by dsimp [ε]; linarith
      have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      have hcontra : (C : ℝ) * ε ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hε_le hC_nonneg).trans hmul_le
      linarith
    exact ⟨Q, hQ, by rwa [Nat.card_eq_fintype_card]⟩

/-- For every `α : ℝ`, `SourceSmallQuasiKernelSinkFreeConjectureAt α` implies
`LargeQuasiKernelSinkFreeConjectureAt α`. -/
theorem sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt
    (α : ℝ) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α → LargeQuasiKernelSinkFreeConjectureAt α := by
  intro h
  by_cases hα : α ≤ 0
  · exact fun _ _ hD _ ↦ hD.hasLargeQuasiKernel_of_nonpos hα
  · exact sourceSmallSinkFree_to_largeSinkFree_pos (not_le.mp hα) h

private lemma not_largeSinkFree_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ LargeQuasiKernelSinkFreeConjectureAt α := by
  intro h
  obtain ⟨Q, -, hbound⟩ := h 2 twoCycleFinTwo isLoopless_twoCycleFinTwo isSinkFree_twoCycleFinTwo
  have hle : (twoCycleFinTwo.closedInNeighborSet Q).ncard ≤ 2 :=
    (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (by simp)
  have hleR : ((twoCycleFinTwo.closedInNeighborSet Q).ncard : ℝ) ≤ 2 := by exact_mod_cast hle
  rw [Nat.card_fin] at hbound
  norm_num at hbound
  linarith

private lemma largeSinkFree_to_large_le_one {α : ℝ} (hα : α ≤ 1)
    (h : LargeQuasiKernelSinkFreeConjectureAt α) : LargeQuasiKernelConjectureAt α := by
  rw [largeQuasiKernelConjectureAt_iff_finite.{0}]
  intro V _ D hD
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V D with
  | ind n ih =>
    by_cases hem : IsEmpty V
    · exact hasLargeQuasiKernel_of_isEmpty D α
    · rw [not_isEmpty_iff] at hem
      by_cases hs : D.IsSinkFree
      · exact (largeQuasiKernelSinkFreeConjectureAt_iff_finite.{0} α).mp h V D hD hs
      · rw [isSinkFree_iff] at hs
        push Not at hs
        obtain ⟨v, hv⟩ := hs
        let B : Set V := D.closedInNeighborSet {v}
        let A : Set V := Bᶜ
        have hvB : v ∈ B := mem_closedInNeighborSet_iff.mpr (.inl rfl)
        have hcardA : Nat.card A < n := by
          subst hn
          rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hA ↦
            (hA ▸ Set.mem_univ v : v ∈ A) hvB)
        obtain ⟨Q_A, hQ_A, hbound_A⟩ := ih (Nat.card A) hcardA A (D.induce A) (hD.induce A) rfl
        let Q : Set V := insert v (Subtype.val '' Q_A)
        have hQ : D.IsQuasiKernel Q := hQ_A.insert_isSink (hD v) hv
        let L : Set V := Subtype.val '' ((D.induce A).closedInNeighborSet Q_A)
        have hdisj : Disjoint B L := by
          refine Set.disjoint_left.mpr fun x hxB hxL ↦ ?_
          obtain ⟨y, -, rfl⟩ := hxL
          exact y.2 hxB
        have hsub : B ∪ L ⊆ D.closedInNeighborSet Q := by
          rintro u (huB | ⟨y, hy, rfl⟩)
          · exact D.closedInNeighborSet_mono (Set.singleton_subset_iff.mpr (Set.mem_insert v _))
              huB
          · rw [mem_closedInNeighborSet_iff] at hy ⊢
            rcases hy with hyQ | ⟨z, hzQ, hyz⟩
            · exact .inl (.inr ⟨y, hyQ, rfl⟩)
            · exact .inr ⟨z.1, .inr ⟨z, hzQ, rfl⟩, induce_adj.mp hyz⟩
        have hL_card : L.ncard = ((D.induce A).closedInNeighborSet Q_A).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        have hpart : B.ncard + A.ncard = Nat.card V := by
          rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
            Set.union_compl_self, Set.ncard_univ]
        have hle_Q : B.ncard + ((D.induce A).closedInNeighborSet Q_A).ncard ≤
            (D.closedInNeighborSet Q).ncard := by
          rw [← hL_card, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hle_QR : (B.ncard : ℝ) + (((D.induce A).closedInNeighborSet Q_A).ncard : ℝ) ≤
            ((D.closedInNeighborSet Q).ncard : ℝ) := by exact_mod_cast hle_Q
        have hpartR : (B.ncard : ℝ) + (A.ncard : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast hpart
        have hA_eq : (Nat.card A : ℝ) = (A.ncard : ℝ) := by
          rw [Nat.card_coe_set_eq]
        rw [hA_eq] at hbound_A
        have hB_nonneg : (0 : ℝ) ≤ (B.ncard : ℝ) := Nat.cast_nonneg _
        have hmul_B : α * (B.ncard : ℝ) ≤ (B.ncard : ℝ) := by nlinarith
        have hmul_V : α * (Nat.card V : ℝ) = α * (B.ncard : ℝ) + α * (A.ncard : ℝ) := by
          rw [← hpartR, mul_add]
        refine ⟨Q, hQ, ?_⟩
        linarith

/-- For every `α : ℝ`, `LargeQuasiKernelSinkFreeConjectureAt α` implies
`LargeQuasiKernelConjectureAt α`. -/
theorem largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt (α : ℝ) :
    LargeQuasiKernelSinkFreeConjectureAt α → LargeQuasiKernelConjectureAt α := by
  intro h
  by_cases hα : α ≤ 1
  · exact largeSinkFree_to_large_le_one hα h
  · exact (not_largeSinkFree_of_one_lt (not_le.mp hα) h).elim

/-- For every `α : ℝ`, `LargeQuasiKernelConjectureAt α` implies
`SourceSmallQuasiKernelConjectureAt α`. -/
theorem largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt (α : ℝ) :
    LargeQuasiKernelConjectureAt α → SourceSmallQuasiKernelConjectureAt α := by
  intro h n D hD
  refine hasSourceSmallQuasiKernel_of_weightedBlowup hD fun w _ ↦ ?_
  exact (largeQuasiKernelConjectureAt_iff_finite.{0} α).mp h _
    ((D.induce D.nonSinkSourceSetᶜ).weightedBlowup w) ((hD.induce _).weightedBlowup w)

/-- For every `α : ℝ`, `SourceSmallQuasiKernelConjectureAt α` is equivalent to
`LargeQuasiKernelConjectureAt α`. -/
theorem sourceSmallQuasiKernelConjectureAt_iff_largeQuasiKernelConjectureAt (α : ℝ) :
    SourceSmallQuasiKernelConjectureAt α ↔ LargeQuasiKernelConjectureAt α :=
  ⟨fun h ↦ largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α
      (sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt α h.sinkFree),
    largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt α⟩

/-- For every `α : ℝ`, `SourceSmallQuasiKernelSinkFreeConjectureAt α` is equivalent to
`LargeQuasiKernelSinkFreeConjectureAt α`. -/
theorem sourceSmallSinkFreeConjectureAt_iff_largeSinkFreeConjectureAt
    (α : ℝ) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α ↔ LargeQuasiKernelSinkFreeConjectureAt α :=
  ⟨sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt α,
    fun h ↦ (largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt α
      (largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α h)).sinkFree⟩

/-- For every `α : ℝ`, `SourceSmallQuasiKernelConjectureAt α` is equivalent to its sink-free
specialization `SourceSmallQuasiKernelSinkFreeConjectureAt α`. -/
theorem sourceSmallQuasiKernelConjectureAt_iff_sinkFree (α : ℝ) :
    SourceSmallQuasiKernelConjectureAt α ↔ SourceSmallQuasiKernelSinkFreeConjectureAt α :=
  ⟨SourceSmallQuasiKernelConjectureAt.sinkFree,
    fun h ↦ largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt α
      (largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α
        (sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt α h))⟩

/-- For every `α : ℝ`, `LargeQuasiKernelConjectureAt α` is equivalent to its sink-free
specialization `LargeQuasiKernelSinkFreeConjectureAt α`. -/
theorem largeQuasiKernelConjectureAt_iff_sinkFree (α : ℝ) :
    LargeQuasiKernelConjectureAt α ↔ LargeQuasiKernelSinkFreeConjectureAt α :=
  ⟨LargeQuasiKernelConjectureAt.sinkFree,
    largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α⟩

/-- For every `α : ℝ`, `SmallQuasiKernelConjectureAt α` implies `LargeQuasiKernelConjectureAt α`. -/
theorem smallQuasiKernelConjectureAt_imp_largeQuasiKernelConjectureAt (α : ℝ) :
    SmallQuasiKernelConjectureAt α → LargeQuasiKernelConjectureAt α :=
  fun h ↦ largeQuasiKernelSinkFreeConjectureAt_imp_largeQuasiKernelConjectureAt α
    (sourceSmallSinkFreeConjectureAt_imp_largeSinkFreeConjectureAt α
      (smallQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelSinkFreeConjectureAt α h))

private lemma exists_maximal_directed_matching {V : Type*} [Finite V] (D : Digraph V)
    (N Q : Set V) :
    ∃ E : Finset (V × V),
      (∀ p ∈ E, p.1 ∈ N ∧ p.2 ∈ Q ∧ D.Adj p.1 p.2) ∧
      Set.InjOn Prod.fst (E : Set (V × V)) ∧
      Set.InjOn Prod.snd (E : Set (V × V)) ∧
      ∀ x ∈ N, ∀ q ∈ Q, D.Adj x q →
        (∃ q₁, (x, q₁) ∈ E) ∨ (∃ x₁, (x₁, q) ∈ E) := by
  classical
  cases nonempty_fintype V
  let valid : Finset (V × V) → Prop := fun E ↦
    (∀ p ∈ E, p.1 ∈ N ∧ p.2 ∈ Q ∧ D.Adj p.1 p.2) ∧
      Set.InjOn Prod.fst (E : Set (V × V)) ∧ Set.InjOn Prod.snd (E : Set (V × V))
  let family : Finset (Finset (V × V)) := Finset.univ.powerset.filter valid
  have hfam : family.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim,
      fun _ h ↦ (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image family Finset.card hfam
  rw [Finset.mem_filter] at hE
  rcases hE.2 with ⟨hmem, hfst, hsnd⟩
  refine ⟨E, hmem, hfst, hsnd, fun x hxN q hqQ hxq ↦ ?_⟩
  by_contra hno
  push Not at hno
  rcases hno with ⟨hno_x, hno_q⟩
  have hxq_not : (x, q) ∉ E := fun h ↦ hno_x q h
  let E' : Finset (V × V) := insert (x, q) E
  have hE'_valid : valid E' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpE
      exacts [⟨hxN, hqQ, hxq⟩, hmem p hpE]
    · intro p₁ hp₁ p₂ hp₂ h1
      rw [Finset.coe_insert] at hp₁ hp₂
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · rfl
      · have heq : (x, p₂.2) = p₂ := Prod.ext h1 rfl
        exact (hno_x p₂.2 (heq ▸ hp₂)).elim
      · have heq : (x, p₁.2) = p₁ := Prod.ext h1.symm rfl
        exact (hno_x p₁.2 (heq ▸ hp₁)).elim
      · exact hfst hp₁ hp₂ h1
    · intro p₁ hp₁ p₂ hp₂ h2
      rw [Finset.coe_insert] at hp₁ hp₂
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · rfl
      · have heq : (p₂.1, q) = p₂ := Prod.ext rfl h2
        exact (hno_q p₂.1 (heq ▸ hp₂)).elim
      · have heq : (p₁.1, q) = p₁ := Prod.ext rfl h2.symm
        exact (hno_q p₁.1 (heq ▸ hp₁)).elim
      · exact hsnd hp₁ hp₂ h2
  have hE'_mem : E' ∈ family :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hE'_valid⟩
  have hlt : E.card < E'.card := by simp [E', Finset.card_insert_of_notMem hxq_not]
  exact (Nat.not_lt_of_ge (hmax E' hE'_mem)) hlt

private lemma not_sourceSmall_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ SourceSmallQuasiKernelConjectureAt α := by
  intro h
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hD : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  obtain ⟨Q, hQ, hcard⟩ := h 2 D hD
  have h1 : (1 : Fin 2) ∈ Q := hQ.isSink_mem fun w hw ↦ by simp [D] at hw
  have h0_in : (0 : Fin 2) ∈ D.nonSinkSourceSet := by
    refine mem_nonSinkSourceSet_iff.mpr ⟨fun u hu ↦ by simp [D] at hu, ?_⟩
    rw [isSink_iff]; push Not; exact ⟨1, rfl, rfl⟩
  have h1_not : (1 : Fin 2) ∉ D.nonSinkSourceSet := fun h ↦
    (mem_nonSinkSourceSet_iff.mp h).1 0 ⟨rfl, rfl⟩
  have hns : D.nonSinkSourceSet = {0} := by
    ext v; fin_cases v <;> simp [h0_in, h1_not]
  have hQ_pos : 1 ≤ Q.ncard := (Set.ncard_pos (Set.toFinite Q)).mpr ⟨1, h1⟩
  have hQ_posR : (1 : ℝ) ≤ (Q.ncard : ℝ) := by exact_mod_cast hQ_pos
  rw [hns, Set.ncard_singleton, Nat.card_fin] at hcard
  norm_num at hcard
  linarith

private lemma isQuasiKernel_union_matching {V : Type*} {D : Digraph V} {Q Q₁ : Set V}
    (hQ : D.IsQuasiKernel Q) (hQ₁_sub : Q₁ ⊆ Q)
    (hN_cov : ∀ x ∈ D.openInNeighborSet Q, ∃ q₁ ∈ Q₁, D.Adj x q₁)
    {Q' : Set ((Q \ Q₁ ∪ D.twoStepInNeighborSet Q : Set V))}
    (hQ' : (D.induce (Q \ Q₁ ∪ D.twoStepInNeighborSet Q)).IsQuasiKernel Q') :
    D.IsQuasiKernel ((Subtype.val '' Q') ∪ (Q₁ \ D.openInNeighborSet (Subtype.val '' Q'))) := by
  let Q₂ : Set V := Q \ Q₁
  let N : Set V := D.openInNeighborSet Q
  let M : Set V := D.twoStepInNeighborSet Q
  let Q'_V : Set V := Subtype.val '' Q'
  have hQ'_V_sub : Q'_V ⊆ Q₂ ∪ M := by rintro _ ⟨x, -, rfl⟩; exact x.2
  refine isQuasiKernel_iff_forall.mpr ⟨?_, fun u ↦ ?_⟩
  · intro u hu v hv huv
    rcases hu with hu' | hu₁ <;> rcases hv with hv' | hv₁
    · obtain ⟨x, hx, rfl⟩ := hu'; obtain ⟨y, hy, rfl⟩ := hv'
      exact hQ'.isIndepSet hx hy (induce_adj.mpr huv)
    · have hvQ : v ∈ Q := hQ₁_sub hv₁.1
      rcases hQ'_V_sub hu' with huQ₂ | huM
      · exact hQ.isIndepSet huQ₂.1 hvQ huv
      · exact (mem_twoStepInNeighborSet_iff.mp huM).1
          (mem_closedInNeighborSet_iff.mpr (.inr ⟨v, hvQ, huv⟩))
    · have hu_not : u ∉ Q'_V := fun huQ' ↦ by
        rcases hQ'_V_sub huQ' with huQ₂ | huM
        · exact huQ₂.2 hu₁.1
        · exact (mem_twoStepInNeighborSet_iff.mp huM).1
            (mem_closedInNeighborSet_iff.mpr (.inl (hQ₁_sub hu₁.1)))
      exact hu₁.2 (mem_openInNeighborSet_iff.mpr ⟨hu_not, v, hv', huv⟩)
    · exact hQ.isIndepSet (hQ₁_sub hu₁.1) (hQ₁_sub hv₁.1) huv
  · have hu_univ : u ∈ Q ∪ N ∪ M := hQ.union_eq_univ ▸ Set.mem_univ u
    by_cases hu₂M : u ∈ Q₂ ∪ M
    · rcases (isQuasiKernel_iff_forall.mp hQ').2 ⟨u, hu₂M⟩ with huQ' | ⟨y, hy, huy⟩ |
          ⟨z, huz, y, hy, hzy⟩
      · exact .inl (.inl ⟨⟨u, hu₂M⟩, huQ', rfl⟩)
      · exact .inr (.inl ⟨y.1, .inl ⟨y, hy, rfl⟩, induce_adj.mp huy⟩)
      · exact .inr (.inr ⟨z.1, induce_adj.mp huz, y.1, .inl ⟨y, hy, rfl⟩, induce_adj.mp hzy⟩)
    · have huQ₁N : u ∈ Q₁ ∨ u ∈ N := by
        rcases hu_univ with (huQ | huN) | huM
        · by_cases huQ₁ : u ∈ Q₁
          · exact .inl huQ₁
          · exact (hu₂M (.inl ⟨huQ, huQ₁⟩)).elim
        · exact .inr huN
        · exact (hu₂M (.inr huM)).elim
      rcases huQ₁N with huQ₁ | huN
      · by_cases huN' : u ∈ D.openInNeighborSet Q'_V
        · obtain ⟨y, hy, huy⟩ := (mem_openInNeighborSet_iff.mp huN').2
          exact .inr (.inl ⟨y, .inl hy, huy⟩)
        · exact .inl (.inr ⟨huQ₁, huN'⟩)
      · obtain ⟨q₁, hq₁, huq₁⟩ := hN_cov u huN
        by_cases hq₁N' : q₁ ∈ D.openInNeighborSet Q'_V
        · obtain ⟨y, hy, hq₁y⟩ := (mem_openInNeighborSet_iff.mp hq₁N').2
          exact .inr (.inr ⟨q₁, huq₁, y, .inl hy, hq₁y⟩)
        · exact .inr (.inl ⟨q₁, .inr ⟨hq₁, hq₁N'⟩, huq₁⟩)

private lemma sourceSmall_to_small_pos_le_one {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (h : SourceSmallQuasiKernelConjectureAt α) :
    SmallQuasiKernelConjectureAt (α / (1 + α)) := by
  classical
  intro n D hD hs
  by_cases hn0 : n = 0
  · subst hn0; exact hasSmallQuasiKernel_of_isEmpty D (α / (1 + α)) hs
  obtain ⟨Q, hQ⟩ := hD.exists_isMinimalQuasiKernel
  let N : Set (Fin n) := D.openInNeighborSet Q
  let M : Set (Fin n) := D.twoStepInNeighborSet Q
  obtain ⟨E, hEmem, hEfst, hEsnd, hEmax⟩ := exists_maximal_directed_matching D N Q
  let Q₁ : Set (Fin n) := Prod.snd '' (E : Set (Fin n × Fin n))
  let Q₂ : Set (Fin n) := Q \ Q₁
  have hQ₁_sub : Q₁ ⊆ Q := by rintro q ⟨p, hp, rfl⟩; exact (hEmem p hp).2.1
  have hQ₁_le_N : Q₁.ncard ≤ N.ncard := by
    have hE1 : (Prod.fst '' (E : Set (Fin n × Fin n))).ncard = E.card := by
      rw [← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hEfst]
    have hE2 : Q₁.ncard = E.card := by
      dsimp [Q₁]
      rw [← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hEsnd]
    have hfst_sub : Prod.fst '' (E : Set (Fin n × Fin n)) ⊆ N := by
      rintro x ⟨p, hp, rfl⟩; exact (hEmem p hp).1
    rw [hE2, ← hE1]
    exact Set.ncard_le_ncard hfst_sub (Set.toFinite N)
  have hN_cov : ∀ x ∈ N, ∃ q₁ ∈ Q₁, D.Adj x q₁ := by
    intro x hxN
    obtain ⟨q, hqQ, hxq⟩ := (mem_openInNeighborSet_iff.mp hxN).2
    rcases hEmax x hxN q hqQ hxq with ⟨q₁, hmem⟩ | ⟨x₁, hmem⟩
    · exact ⟨q₁, ⟨(x, q₁), hmem, rfl⟩, (hEmem (x, q₁) hmem).2.2⟩
    · exact ⟨q, ⟨(x₁, q), hmem, rfl⟩, hxq⟩
  have hQ₂_no_N : ∀ q ∈ Q₂, ∀ x ∈ N, ¬ D.Adj q x := fun q hqQ₂ x hxN ↦
    hQ.not_adj_openInNeighborSet_of_covered hqQ₂.1 (fun y hyN ↦ by
      obtain ⟨q₁, hq₁, hyq₁⟩ := hN_cov y hyN
      exact ⟨q₁, ⟨hQ₁_sub hq₁, fun heq ↦ hqQ₂.2 (heq ▸ hq₁)⟩, hyq₁⟩) hxN
  let D₂ : Digraph (Q₂ ∪ M : Set (Fin n)) := D.induce (Q₂ ∪ M)
  have hQ₂_ns : (Subtype.val ⁻¹' Q₂) ⊆ D₂.nonSinkSourceSet := by
    rintro ⟨q, hq⟩ hqQ₂
    change q ∈ Q₂ at hqQ₂
    refine mem_nonSinkSourceSet_iff.mpr ⟨fun ⟨u, hu⟩ huq ↦ ?_, fun hsk ↦ ?_⟩
    · have huqD : D.Adj u q := induce_adj.mp huq
      rcases hu with huQ₂ | huM
      · exact hQ.isQuasiKernel.isIndepSet huQ₂.1 hqQ₂.1 huqD
      · exact (mem_twoStepInNeighborSet_iff.mp huM).1
          (mem_closedInNeighborSet_iff.mpr (.inr ⟨q, hqQ₂.1, huqD⟩))
    · obtain ⟨w, hqw⟩ := isSinkFree_iff.mp hs q
      have hwQ : w ∉ Q := fun hwQ ↦ hQ.isQuasiKernel.isIndepSet hqQ₂.1 hwQ hqw
      have hwN : w ∉ N := fun hwN ↦ hQ₂_no_N q hqQ₂ w hwN hqw
      have hw_univ : w ∈ Q ∪ N ∪ M := hQ.isQuasiKernel.union_eq_univ ▸ Set.mem_univ w
      have hwM : w ∈ M := by
        rcases hw_univ with (hw1 | hw2) | hw3
        exacts [(hwQ hw1).elim, (hwN hw2).elim, hw3]
      exact hsk ⟨w, .inr hwM⟩ (induce_adj.mpr hqw)
  obtain ⟨Q', hQ', hQ'_card⟩ :=
    (sourceSmallQuasiKernelConjectureAt_iff_finite.{0} α).mp h _ D₂ (hD.induce _)
  let Q'_V : Set (Fin n) := Subtype.val '' Q'
  let Q_new : Set (Fin n) := Q'_V ∪ (Q₁ \ D.openInNeighborSet Q'_V)
  have hQ_new : D.IsQuasiKernel Q_new :=
    isQuasiKernel_union_matching hQ.isQuasiKernel hQ₁_sub hN_cov hQ'
  let r : ℕ := Q₁.ncard
  let s : ℕ := Q₂.ncard
  let p : ℕ := N.ncard
  let m : ℕ := M.ncard
  have hQ_eq : Q.ncard = r + s := by
    have heq : Q₁ ∪ Q₂ = Q := Set.union_sdiff_cancel hQ₁_sub
    have hdisj : Disjoint Q₁ Q₂ := disjoint_sdiff_self_right
    rw [← heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hQ₂M_disj : Disjoint Q₂ M := Set.disjoint_left.mpr fun x hxQ₂ hxM ↦
    (mem_twoStepInNeighborSet_iff.mp hxM).1 (mem_closedInNeighborSet_iff.mpr (.inl hxQ₂.1))
  have hQN_disj : Disjoint Q N := D.disjoint_openInNeighborSet Q
  have hQM_disj : Disjoint Q M := Set.disjoint_left.mpr fun x hxQ hxM ↦
    (mem_twoStepInNeighborSet_iff.mp hxM).1 (mem_closedInNeighborSet_iff.mpr (.inl hxQ))
  have hNM_disj : Disjoint N M := Set.disjoint_left.mpr fun x hxN hxM ↦
    (mem_twoStepInNeighborSet_iff.mp hxM).1 (closedInNeighborSet_def D Q ▸ .inr hxN)
  have hn_eq : r + s + p + m = n := by
    have h1 := D.closedTwoStepInNeighborSet_partition Q
    rw [hQ.isQuasiKernel.2, Set.ncard_univ, Nat.card_fin] at h1
    change n = Q.ncard + p + m at h1
    omega
  have hQ'_ns_ge : s ≤ D₂.nonSinkSourceSet.ncard := by
    have h1 : (Subtype.val ⁻¹' Q₂ : Set (Q₂ ∪ M : Set (Fin n))).ncard = s := by
      have him : Subtype.val '' (Subtype.val ⁻¹' Q₂ : Set (Q₂ ∪ M : Set (Fin n))) = Q₂ := by
        ext v; exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, .inl hv⟩, hv, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, him]
    rw [← h1]
    exact Set.ncard_le_ncard hQ₂_ns (Set.toFinite _)
  have hQ₂M_card : Nat.card (Q₂ ∪ M : Set (Fin n)) = s + m := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hQ₂M_disj (Set.toFinite _) (Set.toFinite _)]
  have hQ_new_le : (Q_new.ncard : ℝ) ≤ (r : ℝ) + (m : ℝ) + (1 - α) * (s : ℝ) := by
    have h1 : Q_new.ncard ≤ Q'.ncard + r := by
      have hsub1 : Q'_V.ncard = Q'.ncard :=
        Set.ncard_image_of_injective Q' Subtype.val_injective
      have hsub2 : (Q₁ \ D.openInNeighborSet Q'_V).ncard ≤ r :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hsub1.le hsub2)
    have h1R : (Q_new.ncard : ℝ) ≤ (Q'.ncard : ℝ) + (r : ℝ) := by exact_mod_cast h1
    have hQ₂M_R : (Nat.card (Q₂ ∪ M : Set (Fin n)) : ℝ) = (s : ℝ) + (m : ℝ) := by
      exact_mod_cast hQ₂M_card
    have hns_R : (s : ℝ) ≤ (D₂.nonSinkSourceSet.ncard : ℝ) := by exact_mod_cast hQ'_ns_ge
    rw [hQ₂M_R] at hQ'_card
    nlinarith
  have h1a : 0 < 1 + α := by linarith
  have htarget : 1 - α / (1 + α) = 1 / (1 + α) := by field_simp; ring
  rw [htarget, Nat.card_fin]
  by_cases hQ_ok : (Q.ncard : ℝ) ≤ 1 / (1 + α) * (n : ℝ)
  · exact ⟨Q, hQ.isQuasiKernel, hQ_ok⟩
  · by_cases hQ_new_ok : (Q_new.ncard : ℝ) ≤ 1 / (1 + α) * (n : ℝ)
    · exact ⟨Q_new, hQ_new, hQ_new_ok⟩
    · exfalso
      have hgt1 : 1 / (1 + α) * (n : ℝ) < (r : ℝ) + (s : ℝ) := by
        have hQ_eqR : (Q.ncard : ℝ) = (r : ℝ) + (s : ℝ) := by exact_mod_cast hQ_eq
        rw [← hQ_eqR]; exact not_le.mp hQ_ok
      have hgt2 : 1 / (1 + α) * (n : ℝ) < (Q_new.ncard : ℝ) := not_le.mp hQ_new_ok
      have hgt3 : (n : ℝ) < (1 + α) * ((r : ℝ) + (m : ℝ) + (1 - α) * (s : ℝ)) := by
        have hmul := mul_lt_mul_of_pos_left (hgt2.trans_le hQ_new_le) h1a
        have hEq : (1 + α) * (1 / (1 + α) * (n : ℝ)) = (n : ℝ) := by field_simp
        linarith
      have hrp : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ₁_le_N
      have hn_R : (r : ℝ) + (s : ℝ) + (p : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      have hpms_le : (p : ℝ) + (m : ℝ) + (s : ℝ) ≤ (n : ℝ) := by
        linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
      have h1a2 : 0 ≤ 1 - α ^ 2 := by nlinarith
      have haa2 : 0 < α + α ^ 2 := by nlinarith
      have hpm_lt : (p : ℝ) + (m : ℝ) < (n : ℝ) - (n : ℝ) / (1 + α) := by
        have : 1 / (1 + α) * (n : ℝ) = (n : ℝ) / (1 + α) := by ring
        linarith
      have hstep1 : (1 + α) * ((r : ℝ) + (m : ℝ) + (1 - α) * (s : ℝ)) ≤
          (1 - α ^ 2) * ((p : ℝ) + (m : ℝ) + (s : ℝ)) +
            (α + α ^ 2) * ((p : ℝ) + (m : ℝ)) := by
        nlinarith
      have hstep2 : (1 - α ^ 2) * ((p : ℝ) + (m : ℝ) + (s : ℝ)) +
          (α + α ^ 2) * ((p : ℝ) + (m : ℝ)) <
          (1 - α ^ 2) * (n : ℝ) + (α + α ^ 2) * ((n : ℝ) - (n : ℝ) / (1 + α)) := by
        have ha : (1 - α ^ 2) * ((p : ℝ) + (m : ℝ) + (s : ℝ)) ≤ (1 - α ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hpms_le h1a2
        have hb : (α + α ^ 2) * ((p : ℝ) + (m : ℝ)) <
            (α + α ^ 2) * ((n : ℝ) - (n : ℝ) / (1 + α)) :=
          mul_lt_mul_of_pos_left hpm_lt haa2
        linarith
      have hstep3 : (1 - α ^ 2) * (n : ℝ) + (α + α ^ 2) * ((n : ℝ) - (n : ℝ) / (1 + α)) =
          (n : ℝ) := by
        field_simp; ring
      linarith

/-- For every `-1 < α`, `SourceSmallQuasiKernelConjectureAt α` implies
`SmallQuasiKernelConjectureAt (α / (1 + α))`. -/
theorem sourceSmallQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add {α : ℝ}
    (hα : -1 < α) :
    SourceSmallQuasiKernelConjectureAt α → SmallQuasiKernelConjectureAt (α / (1 + α)) := by
  intro h
  by_cases hα0 : α ≤ 0
  · refine smallQuasiKernelConjectureAt_of_nonpos ?_
    exact div_nonpos_of_nonpos_of_nonneg hα0 (by linarith)
  · by_cases hα1 : α ≤ 1
    · exact sourceSmall_to_small_pos_le_one (not_le.mp hα0) hα1 h
    · exact (not_sourceSmall_of_one_lt (not_le.mp hα1) h).elim

/-- For every `-1 < α`, `LargeQuasiKernelConjectureAt α` implies
`SmallQuasiKernelConjectureAt (α / (1 + α))`. -/
theorem largeQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add {α : ℝ}
    (hα : -1 < α) :
    LargeQuasiKernelConjectureAt α → SmallQuasiKernelConjectureAt (α / (1 + α)) :=
  fun h ↦ sourceSmallQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add hα
    (largeQuasiKernelConjectureAt_imp_sourceSmallQuasiKernelConjectureAt α h)

/-- Spiro's `LargeQuasiKernelConjecture` implies `SmallQuasiKernelConjectureAt (1 / 3)`: under
`LargeQuasiKernelConjecture`, every finite loopless sink-free digraph admits a quasi-kernel of size
at most `2 * |V| / 3`. -/
theorem largeQuasiKernelConjecture_imp_smallQuasiKernelConjectureAt_one_third :
    LargeQuasiKernelConjecture → SmallQuasiKernelConjectureAt (1 / 3) := by
  intro h
  have heq : (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 := by norm_num
  rw [← heq]
  exact largeQuasiKernelConjectureAt_imp_smallQuasiKernelConjectureAt_div_one_add (by norm_num)
    (largeQuasiKernelConjecture_iff.mp h)

end Equivalences

/-! ### 4. Question 1.5: Equivalence of Large and Small Conjectures -/

section QuestionThreeOneEquiv

/-- Open question asking whether `LargeQuasiKernelConjectureAt α` implies
`SmallQuasiKernelConjectureAt α` for every `0 < α ≤ 1 / 2` (and hence is equivalent to it across
`(0, 1 / 2]`). -/
def EquivLargeSmallQuestion : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 1 / 2 → LargeQuasiKernelConjectureAt α → SmallQuasiKernelConjectureAt α

/-- Definitional unfolding of `EquivLargeSmallQuestion`. -/
lemma equivLargeSmallQuestion_def :
    EquivLargeSmallQuestion =
      (∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
        LargeQuasiKernelConjectureAt α → SmallQuasiKernelConjectureAt α) := rfl

/-- Characterization of `EquivLargeSmallQuestion`. -/
theorem equivLargeSmallQuestion_iff :
    EquivLargeSmallQuestion ↔
      (∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
        LargeQuasiKernelConjectureAt α → SmallQuasiKernelConjectureAt α) := .rfl

/-- The Erdős–Székely `SmallQuasiKernelConjecture` implies `EquivLargeSmallQuestion` (so a negative
answer to `EquivLargeSmallQuestion` refutes `SmallQuasiKernelConjecture`). -/
theorem smallQuasiKernelConjecture_imp_equivLargeSmallQuestion :
    SmallQuasiKernelConjecture → EquivLargeSmallQuestion := by
  intro h α _ hα _
  exact (smallQuasiKernelConjecture_iff.mp h).mono hα

/-- On any finite loopless digraph `D` and threshold `α ≤ 1 / 2`, `D.HasSmallQuasiKernel α` and
`D.HasLargeQuasiKernel α` cannot both fail. -/
theorem not_both_fail_hasSmall_and_hasLarge {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ} (hα : α ≤ 1 / 2) :
    ¬ (¬ D.HasSmallQuasiKernel α ∧ ¬ D.HasLargeQuasiKernel α) :=
  fun ⟨h1, h2⟩ ↦ (hD.hasSmallQuasiKernel_or_hasLargeQuasiKernel hα).elim h1 h2

end QuestionThreeOneEquiv

end Papers.arxiv_2406_04887
