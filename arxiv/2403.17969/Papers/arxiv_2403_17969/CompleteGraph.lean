module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arafat Islam, Md. Imtiaz Habib, "Antimagic
   Labeling of Graphs Using Prime Numbers", arXiv:2403.17969 (v1),
   https://arxiv.org/abs/2403.17969. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17969.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Complete Graphs: Theory-2, Algorithm 4, Figure 7, and Repaired Theorem (§6)

Formalizes §6 of Arafat Islam and Md. Imtiaz Habib, *Antimagic Labeling of Graphs Using Prime
Numbers* (`arXiv:2403.17969v1`), over standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `SimpleGraph.completeGraph` and `SimpleGraph.EdgeLabeling` carriers.

## Main declarations

- **Theory-2 refutation**: `card_edgeSet_completeGraph_fin`,
  `not_exists_injective_completeGraph_primes_up_to_pred`,
  `not_exists_primeAntimagicLabeling_completeGraph_primes_up_to_pred`.
- **Algorithm 4 refutation**: `completeGraphAlgLabeling`,
  `completeGraphAlgLabeling_inducedWeight_last_two`,
  `not_isPrimeAntimagicLabeling_completeGraphAlgLabeling`,
  `not_isPrimeEdgeLabeling_completeGraphAlgLabeling`.
- **Co-lexicographic equivalence & Figure 7**: `completeGraphEdgeEquiv`,
  `fig7CompleteK4Labeling`, `fig7CompleteK4Labeling_inducedWeight`,
  `isConsecutivePrimeAntimagicLabeling_fig7CompleteK4Labeling`, `fig7CompleteK5Labeling`,
  `fig7CompleteK5Labeling_inducedWeight`,
  `isConsecutivePrimeAntimagicLabeling_fig7CompleteK5Labeling`.
- **Repaired theorem (`n ≥ 3`)**: `completeGraphPrimeLabeling`,
  `isConsecutivePrimeEdgeLabeling_completeGraphPrimeLabeling`,
  `strictMono_inducedWeight_completeGraphPrimeLabeling`,
  `isConsecutivePrimeAntimagicLabeling_completeGraphPrimeLabeling`,
  `isConsecutivePrimeAntimagic_completeGraph_fin`, `isConsecutivePrimeAntimagic_completeGraph`,
  `isPrimeAntimagic_completeGraph`.

## Source correspondence & errata

- `template.tex` (`template.tex:430–494`) and `fig_7_complete.png`:
  - **Theory-2 (`template.tex:433`, `470–493`)**: Refuted; `|E(Kₙ)| = n.choose 2 > n - 1` for
    `n ≥ 3`, while for `n = 2` both vertices share the sole edge.
  - **Algorithm 4 (`template.tex:444–466`)**: Formalized as `completeGraphAlgLabeling`; edges
    `(0, 1)` and `(0, 2)` collide on `2` (`n ≥ 3`), and vertices `n - 2`, `n - 1` share weight
    `∑ k ∈ Finset.range (n - 1), nthPrime k` (`n ≥ 2`).
  - **Figure 7 & repair**: `fig7CompleteK4Labeling`, `fig7CompleteK5Labeling`, and
    co-lexicographic `completeGraphPrimeLabeling` proving `IsConsecutivePrimeAntimagic` for all
    finite complete graphs on `≥ 3` vertices.
-/

public section

namespace Papers.arxiv_2403_17969

/-! ### 1. Edge Cardinality and Refutation of Theory-2 -/

section TheoryTwoRefutation

/-- The finite complete graph on `Fin n` has `n.choose 2` edges. -/
theorem card_edgeSet_completeGraph_fin (n : ℕ) :
    (SimpleGraph.completeGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  have htop : SimpleGraph.completeGraph (Fin n) = ⊤ := SimpleGraph.completeGraph_eq_top (Fin n)
  rw [htop, ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph (Fin n)), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma inducedWeight_completeGraph_fin {n : ℕ}
    (f : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ) (v : Fin n) :
    (SimpleGraph.completeGraph (Fin n)).inducedWeight f v =
      ∑ w : Fin n, if h : v = w then 0
        else f ⟨s(v, w), (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr h⟩ := by
  classical
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset]
  have hnf : (SimpleGraph.completeGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp
  have hattach :
      ∑ w ∈ ((SimpleGraph.completeGraph (Fin n)).neighborFinset v).attach,
        f ⟨s(v, w.1), (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr
          ((SimpleGraph.mem_neighborFinset _ v w.1).mp w.2)⟩ =
      ∑ w ∈ Finset.univ.erase v,
        if h : v = w then 0
        else f ⟨s(v, w), (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr h⟩ := by
    refine Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ hnf ▸ w.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, hnf.symm ▸ hw⟩, Finset.mem_attach _ _, rfl⟩) (fun w _ ↦ ?_)
    have hne : v ≠ w.1 := by simpa using (SimpleGraph.mem_neighborFinset _ v w.1).mp w.2
    simp [hne]
  rw [hattach, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  simp

private lemma pred_lt_choose_two {n : ℕ} (hn : 3 ≤ n) : n - 1 < n.choose 2 := by
  rw [Nat.choose_two_right]
  have hmul : 3 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
  omega

private lemma not_exists_injective_completeGraph_primes_up_to_pred_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ f : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ,
      Function.Injective f ∧ ∀ e, ∃ i < n - 1, f e = nthPrime i := by
  classical
  rintro ⟨f, hinj, hrange⟩
  let g : (SimpleGraph.completeGraph (Fin n)).edgeSet → Fin (n - 1) :=
    fun e ↦ ⟨(hrange e).choose, (hrange e).choose_spec.1⟩
  have hginj : Function.Injective g := fun e₁ e₂ heq ↦ by
    have hval : (hrange e₁).choose = (hrange e₂).choose := congrArg Fin.val heq
    exact hinj (by rw [(hrange e₁).choose_spec.2, (hrange e₂).choose_spec.2, hval])
  have hle := Fintype.card_le_of_injective g hginj
  have hcard : Fintype.card (SimpleGraph.completeGraph (Fin n)).edgeSet = n.choose 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, card_edgeSet_completeGraph_fin]
  rw [hcard, Fintype.card_fin] at hle
  have hlt := pred_lt_choose_two hn
  omega

/-- For `n ≥ 4`, no injective edge labeling of `Kₙ` can take all values in the first `n - 1`
primes, because `n.choose 2 > n - 1`. -/
theorem not_exists_injective_completeGraph_primes_up_to_pred {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ f : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ,
      Function.Injective f ∧ ∀ e, ∃ i < n - 1, f e = nthPrime i :=
  not_exists_injective_completeGraph_primes_up_to_pred_of_three_le (by omega)

/-- For all `n ≥ 2`, `Kₙ` admits no prime antimagic labeling using only the first `n - 1`
primes. -/
theorem not_exists_primeAntimagicLabeling_completeGraph_primes_up_to_pred
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ,
      IsPrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin n)) f ∧
        ∀ e, ∃ i < n - 1, f e = nthPrime i := by
  rintro ⟨f, hf, hrange⟩
  by_cases hn3 : 3 ≤ n
  · exact not_exists_injective_completeGraph_primes_up_to_pred_of_three_le hn3
      ⟨f, hf.isPrimeEdgeLabeling.injective, hrange⟩
  · have hn2 : n = 2 := by omega
    subst hn2
    exact not_isPrimeAntimagic_completeGraph_fin_two (isPrimeAntimagic_iff.mpr ⟨f, hf⟩)

end TheoryTwoRefutation

/-! ### 2. Refutation of Algorithm 4 -/

section AlgorithmFourRefutation

/-- Prime edge labeling of `Kₙ` assigning `nthPrime (min i.val j.val)` to edge `s(i, j)`
(`i ≠ j`). -/
noncomputable def completeGraphAlgLabeling (n : ℕ) :
    (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨fun i j : Fin n ↦ nthPrime (min i.val j.val),
    fun _ _ ↦ by simp only [min_comm]⟩ e.1

lemma completeGraphAlgLabeling_def (n : ℕ) :
    completeGraphAlgLabeling n =
      fun e ↦ Sym2.lift ⟨fun i j : Fin n ↦ nthPrime (min i.val j.val),
        fun _ _ ↦ by simp only [min_comm]⟩ e.1 := by
  unfold completeGraphAlgLabeling; rfl

@[simp]
lemma completeGraphAlgLabeling_apply {n : ℕ} (i j : Fin n)
    (h : s(i, j) ∈ (SimpleGraph.completeGraph (Fin n)).edgeSet) :
    completeGraphAlgLabeling n ⟨s(i, j), h⟩ = nthPrime (min i.val j.val) := by
  unfold completeGraphAlgLabeling; rfl

private lemma completeGraphAlgLabeling_inducedWeight_eq {n : ℕ} (v : Fin n) :
    (SimpleGraph.completeGraph (Fin n)).inducedWeight (completeGraphAlgLabeling n) v =
      ∑ k ∈ Finset.range n, if v.val = k then 0 else nthPrime (min v.val k) := by
  rw [inducedWeight_completeGraph_fin]
  have hfn : ∀ w : Fin n,
      (if h : v = w then 0
        else completeGraphAlgLabeling n
          ⟨s(v, w), (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr h⟩) =
      if v.val = w.val then 0 else nthPrime (min v.val w.val) := fun w ↦ by
    by_cases h : v = w
    · simp [h]
    · simp [h, Fin.val_ne_iff.mpr h]
  simp_rw [hfn]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ if v.val = k then 0 else nthPrime (min v.val k)) n

private lemma completeGraphAlgLabeling_inducedWeight_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).inducedWeight (completeGraphAlgLabeling n)
      ⟨n - 2, by omega⟩ = ∑ k ∈ Finset.range (n - 1), nthPrime k := by
  rw [completeGraphAlgLabeling_inducedWeight_eq]
  dsimp only
  nth_rw 1 [show n = (n - 2) + 2 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : (if n - 2 = n - 2 then 0 else nthPrime (min (n - 2) (n - 2))) = 0 := by simp
  have h2 : (if n - 2 = n - 2 + 1 then 0 else nthPrime (min (n - 2) (n - 2 + 1))) =
      nthPrime (n - 2) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), min_eq_left (by omega)]
  have h0 : ∑ k ∈ Finset.range (n - 2), (if n - 2 = k then 0 else nthPrime (min (n - 2) k)) =
      ∑ k ∈ Finset.range (n - 2), nthPrime k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n - 2 := Finset.mem_range.mp hk
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), min_eq_right (by omega)]
  rw [h0, h1, h2, add_zero]
  nth_rw 1 [show n - 1 = (n - 2) + 1 by omega]
  rw [Finset.sum_range_succ]

private lemma completeGraphAlgLabeling_inducedWeight_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).inducedWeight (completeGraphAlgLabeling n)
      ⟨n - 1, by omega⟩ = ∑ k ∈ Finset.range (n - 1), nthPrime k := by
  rw [completeGraphAlgLabeling_inducedWeight_eq]
  dsimp only
  nth_rw 1 [show n = (n - 1) + 1 by omega]
  rw [Finset.sum_range_succ]
  have h1 : (if n - 1 = n - 1 then 0 else nthPrime (min (n - 1) (n - 1))) = 0 := by simp
  have h0 : ∑ k ∈ Finset.range (n - 1), (if n - 1 = k then 0 else nthPrime (min (n - 1) k)) =
      ∑ k ∈ Finset.range (n - 1), nthPrime k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n - 1 := Finset.mem_range.mp hk
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), min_eq_right (by omega)]
  rw [h0, h1, add_zero]

/-- Under `completeGraphAlgLabeling n` (`n ≥ 2`), the last two vertices `n - 2` and `n - 1`
always receive the exact same induced weight `∑ k ∈ Finset.range (n - 1), nthPrime k`. -/
theorem completeGraphAlgLabeling_inducedWeight_last_two {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).inducedWeight (completeGraphAlgLabeling n)
      ⟨n - 2, by omega⟩ =
    (SimpleGraph.completeGraph (Fin n)).inducedWeight (completeGraphAlgLabeling n)
      ⟨n - 1, by omega⟩ :=
  (completeGraphAlgLabeling_inducedWeight_sub_two hn).trans
    (completeGraphAlgLabeling_inducedWeight_sub_one hn).symm

/-- For every `n ≥ 2`, `completeGraphAlgLabeling n` fails to be prime antimagic. -/
theorem not_isPrimeAntimagicLabeling_completeGraphAlgLabeling {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin n))
      (completeGraphAlgLabeling n) := by
  intro hf
  have heq := hf.injective_inducedWeight (completeGraphAlgLabeling_inducedWeight_last_two hn)
  have hval : n - 2 = n - 1 := congrArg Fin.val heq
  omega

private lemma not_isPrimeEdgeLabeling_completeGraphAlgLabeling_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsPrimeEdgeLabeling (SimpleGraph.completeGraph (Fin n))
      (completeGraphAlgLabeling n) := by
  intro hf
  let e₁ : (SimpleGraph.completeGraph (Fin n)).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
      (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr (by simp [Fin.ext_iff])⟩
  let e₂ : (SimpleGraph.completeGraph (Fin n)).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩),
      (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr (by simp [Fin.ext_iff])⟩
  have heq : completeGraphAlgLabeling n e₁ = completeGraphAlgLabeling n e₂ := by
    dsimp only [e₁, e₂]
    rw [completeGraphAlgLabeling_apply, completeGraphAlgLabeling_apply]
    simp
  have hsub := congrArg Subtype.val (hf.injective heq)
  dsimp only [e₁, e₂] at hsub
  rcases Sym2.eq_iff.mp hsub with ⟨_, h2⟩ | ⟨h1, _⟩
  · have h' := congrArg Fin.val h2; dsimp only at h'; omega
  · have h' := congrArg Fin.val h1; dsimp only at h'; omega

/-- For `n ≥ 4`, `completeGraphAlgLabeling n` is not even a prime edge labeling, because edges
`s(0, 1)` and `s(0, 2)` both receive `2`. -/
theorem not_isPrimeEdgeLabeling_completeGraphAlgLabeling {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsPrimeEdgeLabeling (SimpleGraph.completeGraph (Fin n))
      (completeGraphAlgLabeling n) :=
  not_isPrimeEdgeLabeling_completeGraphAlgLabeling_of_three_le (by omega)

end AlgorithmFourRefutation

/-! ### 3. Co-lexicographic Edge Equivalence -/

section EdgeEquivalence

private lemma colexIndex_lt {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (max i j).choose 2 + min i j < n.choose 2 := by
  have hlt : min i j < max i j := by omega
  have hmax : max i j + 1 ≤ n := by omega
  have hsucc : (max i j + 1).choose 2 = (max i j).choose 2 + max i j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  calc
    (max i j).choose 2 + min i j < (max i j).choose 2 + max i j := by omega
    _ = (max i j + 1).choose 2 := hsucc.symm
    _ ≤ n.choose 2 := Nat.choose_le_choose 2 hmax

private lemma colexIndex_edge_lt {n : ℕ}
    (e : (SimpleGraph.completeGraph (Fin n)).edgeSet) :
    Sym2.lift ⟨fun i j : Fin n ↦ (max i.val j.val).choose 2 + min i.val j.val,
      fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1 < n.choose 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ i j =>
  exact colexIndex_lt i.isLt j.isLt (fun h ↦ (SimpleGraph.completeGraph (Fin n)).ne_of_adj
    ((SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mp he) (Fin.ext h))

private lemma colexIndex_inj {x₁ y₁ x₂ y₂ : ℕ} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂)
    (heq : y₁.choose 2 + x₁ = y₂.choose 2 + x₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hlt_step : ∀ a b c d : ℕ, a < b → b < d →
      b.choose 2 + a < d.choose 2 + c := fun a b c d hab hbd ↦ by
    have hsucc : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc
      b.choose 2 + a < b.choose 2 + b := by omega
      _ = (b + 1).choose 2 := hsucc.symm
      _ ≤ d.choose 2 := Nat.choose_le_choose 2 hbd
      _ ≤ d.choose 2 + c := Nat.le_add_right _ _
  rcases Nat.lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_step x₁ y₁ x₂ y₂ h₁ hlt).ne
  · exact ⟨by omega, rfl⟩
  · exact absurd heq.symm (hlt_step x₂ y₂ x₁ y₁ h₂ hgt).ne

private lemma colexToFin_bijective (n : ℕ) :
    Function.Bijective (fun e : (SimpleGraph.completeGraph (Fin n)).edgeSet ↦
      (⟨Sym2.lift ⟨fun i j : Fin n ↦ (max i.val j.val).choose 2 + min i.val j.val,
        fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1,
        colexIndex_edge_lt e⟩ : Fin (n.choose 2))) := by
  classical
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
    apply Subtype.ext; dsimp only
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hne₁ : a₁.val ≠ b₁.val := fun h ↦ (SimpleGraph.completeGraph (Fin n)).ne_of_adj
      ((SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mp h₁) (Fin.ext h)
    have hne₂ : a₂.val ≠ b₂.val := fun h ↦ (SimpleGraph.completeGraph (Fin n)).ne_of_adj
      ((SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mp h₂) (Fin.ext h)
    obtain ⟨hmin, hmax⟩ := colexIndex_inj (by omega : min a₁.val b₁.val < max a₁.val b₁.val)
      (by omega : min a₂.val b₂.val < max a₂.val b₂.val) (congrArg Fin.val heq)
    rcases le_total a₁.val b₁.val with hab₁ | hba₁ <;>
      rcases le_total a₂.val b₂.val with hab₂ | hba₂
    · rw [Fin.ext (by omega : a₁.val = a₂.val), Fin.ext (by omega : b₁.val = b₂.val)]
    · rw [Fin.ext (by omega : a₁.val = b₂.val), Fin.ext (by omega : b₁.val = a₂.val),
        Sym2.eq_swap]
    · rw [Fin.ext (by omega : a₁.val = b₂.val), Fin.ext (by omega : b₁.val = a₂.val),
        Sym2.eq_swap]
    · rw [Fin.ext (by omega : a₁.val = a₂.val), Fin.ext (by omega : b₁.val = b₂.val)]
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, card_edgeSet_completeGraph_fin,
      Fintype.card_fin]

/-- Canonical co-lexicographic equivalence between the edges of `Kₙ` and `Fin (n.choose 2)`,
sending `s(i, j)` (`i < j`) to `j.val.choose 2 + i.val`. -/
noncomputable def completeGraphEdgeEquiv (n : ℕ) :
    (SimpleGraph.completeGraph (Fin n)).edgeSet ≃ Fin (n.choose 2) :=
  Equiv.ofBijective
    (fun e ↦ ⟨Sym2.lift ⟨fun i j : Fin n ↦ (max i.val j.val).choose 2 + min i.val j.val,
      fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1, colexIndex_edge_lt e⟩)
    (colexToFin_bijective n)

@[simp]
lemma completeGraphEdgeEquiv_apply_mk {n : ℕ} (i j : Fin n)
    (h : s(i, j) ∈ (SimpleGraph.completeGraph (Fin n)).edgeSet) :
    (completeGraphEdgeEquiv n ⟨s(i, j), h⟩).val =
      (max i.val j.val).choose 2 + min i.val j.val := by
  unfold completeGraphEdgeEquiv; rfl

lemma completeGraphEdgeEquiv_apply_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (completeGraphEdgeEquiv n
      ⟨s(i, j), (SimpleGraph.completeGraph (Fin n)).mem_edgeSet.mpr hij.ne⟩).val =
      j.val.choose 2 + i.val := by
  rw [completeGraphEdgeEquiv_apply_mk, max_eq_right (Fin.le_def.mp hij.le),
    min_eq_left (Fin.le_def.mp hij.le)]

end EdgeEquivalence

/-! ### 4. Figure 7 Concrete Witnesses (`K₄` and `K₅`) -/

section FigureSeven

private lemma nthPrime_fin_ten (k : Fin 10) :
    nthPrime k.val = ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29] k := by
  have h5 : nthPrime 5 = 13 := by
    rw [nthPrime_def, ← Nat.nth_count (by decide : Nat.Prime 13)]; rfl
  have h6 : nthPrime 6 = 17 := by
    rw [nthPrime_def, ← Nat.nth_count (by decide : Nat.Prime 17)]; rfl
  have h7 : nthPrime 7 = 19 := by
    rw [nthPrime_def, ← Nat.nth_count (by decide : Nat.Prime 19)]; rfl
  have h8 : nthPrime 8 = 23 := by
    rw [nthPrime_def, ← Nat.nth_count (by decide : Nat.Prime 23)]; rfl
  have h9 : nthPrime 9 = 29 := by
    rw [nthPrime_def, ← Nat.nth_count (by decide : Nat.Prime 29)]; rfl
  rcases k with ⟨k, hk⟩
  interval_cases k
  all_goals first
    | exact nthPrime_zero | exact nthPrime_one | exact nthPrime_two | exact nthPrime_three
    | exact nthPrime_four | exact h5 | exact h6 | exact h7 | exact h8 | exact h9

private lemma isConsecutivePrimeEdgeLabeling_of_finPerm {n m : ℕ} (hm : n.choose 2 = m)
    (perm : Equiv.Perm (Fin m)) (f : (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ)
    (hf : ∀ a b : Fin n, ∀ he : s(a, b) ∈ (SimpleGraph.completeGraph (Fin n)).edgeSet,
      f ⟨s(a, b), he⟩ =
        nthPrime (perm (Fin.cast hm (completeGraphEdgeEquiv n ⟨s(a, b), he⟩))).val) :
    IsConsecutivePrimeEdgeLabeling (SimpleGraph.completeGraph (Fin n)) f := by
  let σ : (SimpleGraph.completeGraph (Fin n)).edgeSet ≃
      Fin (SimpleGraph.completeGraph (Fin n)).edgeSet.ncard :=
    (completeGraphEdgeEquiv n).trans
      ((finCongr hm).trans (perm.trans (finCongr (by rw [card_edgeSet_completeGraph_fin, hm]))))
  have hfun : f = fun e ↦ nthPrime (σ e).val := by
    funext x; rcases x with ⟨e, he⟩; induction e using Sym2.ind with | _ a b => exact hf a b he
  rw [hfun]
  exact isConsecutivePrimeEdgeLabeling_of_equiv σ

/-- Explicit consecutive-prime antimagic edge labeling of `K₄` on `Fin 4` (`0 = bl`, `1 = br`,
`2 = tl`, `3 = tr`) with induced vertex weights `(16, 21, 22, 23)`. -/
def fig7CompleteK4Labeling : (SimpleGraph.completeGraph (Fin 4)).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨fun a b : Fin 4 ↦
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 11 | 1, 2 => 13 | 1, 3 => 5 | 2, 3 => 7 | _, _ => 0,
    fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1

lemma fig7CompleteK4Labeling_def :
    fig7CompleteK4Labeling =
      fun e ↦ Sym2.lift ⟨fun a b : Fin 4 ↦
        match min a.val b.val, max a.val b.val with
        | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 11 | 1, 2 => 13 | 1, 3 => 5 | 2, 3 => 7 | _, _ => 0,
        fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1 := by
  unfold fig7CompleteK4Labeling; rfl

@[simp]
lemma fig7CompleteK4Labeling_apply (a b : Fin 4)
    (h : s(a, b) ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet) :
    fig7CompleteK4Labeling ⟨s(a, b), h⟩ =
      match min a.val b.val, max a.val b.val with
      | 0, 1 => 3 | 0, 2 => 2 | 0, 3 => 11 | 1, 2 => 13 | 1, 3 => 5 | 2, 3 => 7 | _, _ => 0 := by
  unfold fig7CompleteK4Labeling; rfl

/-- The induced vertex weights of `fig7CompleteK4Labeling` are `(16, 21, 22, 23)`. -/
theorem fig7CompleteK4Labeling_inducedWeight (v : Fin 4) :
    (SimpleGraph.completeGraph (Fin 4)).inducedWeight fig7CompleteK4Labeling v =
      ![16, 21, 22, 23] v := by
  rw [inducedWeight_completeGraph_fin, Fin.sum_univ_four]
  fin_cases v <;> simp

/-- `fig7CompleteK4Labeling` is a consecutive-prime antimagic labeling of `K₄`. -/
theorem isConsecutivePrimeAntimagicLabeling_fig7CompleteK4Labeling :
    IsConsecutivePrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin 4))
      fig7CompleteK4Labeling := by
  rw [isConsecutivePrimeAntimagicLabeling_iff]
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · let π : Fin 6 → Fin 6 := ![1, 0, 5, 4, 2, 3]
    let perm : Equiv.Perm (Fin 6) :=
      ⟨π, ![1, 0, 4, 5, 3, 2], fun k ↦ by fin_cases k <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
    refine isConsecutivePrimeEdgeLabeling_of_finPerm (by decide : Nat.choose 4 2 = 6) perm _
      fun a b he ↦ ?_
    have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 4)).ne_of_adj
      ((SimpleGraph.completeGraph (Fin 4)).mem_edgeSet.mp he)
    have hlt6 : (max a.val b.val).choose 2 + min a.val b.val < 6 := by
      rw [← completeGraphEdgeEquiv_apply_mk a b he]
      exact (completeGraphEdgeEquiv 4 ⟨s(a, b), he⟩).isLt
    have hidx : (perm (Fin.cast (by decide : Nat.choose 4 2 = 6)
        (completeGraphEdgeEquiv 4 ⟨s(a, b), he⟩))).val =
        (π ⟨(max a.val b.val).choose 2 + min a.val b.val, hlt6⟩).val :=
      congrArg (fun k ↦ (π k).val) (Fin.ext (completeGraphEdgeEquiv_apply_mk a b he))
    rw [fig7CompleteK4Labeling_apply, hidx, ← Fin.val_castLE (by decide : 6 ≤ 10),
      nthPrime_fin_ten]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (dsimp only [π]; rfl)
  · rw [fig7CompleteK4Labeling_inducedWeight u, fig7CompleteK4Labeling_inducedWeight v] at huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

/-- Explicit consecutive-prime antimagic edge labeling of `K₅` on `Fin 5` with induced vertex
weights `(44, 47, 48, 49, 70)`. -/
def fig7CompleteK5Labeling : (SimpleGraph.completeGraph (Fin 5)).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨fun a b : Fin 5 ↦
    match min a.val b.val, max a.val b.val with
    | 0, 1 => 13 | 0, 2 => 5  | 0, 3 => 19 | 0, 4 => 7  | 1, 2 => 3
    | 1, 3 => 2  | 1, 4 => 29 | 2, 3 => 17 | 2, 4 => 23 | 3, 4 => 11 | _, _ => 0,
    fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1

lemma fig7CompleteK5Labeling_def :
    fig7CompleteK5Labeling =
      fun e ↦ Sym2.lift ⟨fun a b : Fin 5 ↦
        match min a.val b.val, max a.val b.val with
        | 0, 1 => 13 | 0, 2 => 5  | 0, 3 => 19 | 0, 4 => 7  | 1, 2 => 3
        | 1, 3 => 2  | 1, 4 => 29 | 2, 3 => 17 | 2, 4 => 23 | 3, 4 => 11 | _, _ => 0,
        fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1 := by
  unfold fig7CompleteK5Labeling; rfl

@[simp]
lemma fig7CompleteK5Labeling_apply (a b : Fin 5)
    (h : s(a, b) ∈ (SimpleGraph.completeGraph (Fin 5)).edgeSet) :
    fig7CompleteK5Labeling ⟨s(a, b), h⟩ =
      match min a.val b.val, max a.val b.val with
      | 0, 1 => 13 | 0, 2 => 5  | 0, 3 => 19 | 0, 4 => 7  | 1, 2 => 3
      | 1, 3 => 2  | 1, 4 => 29 | 2, 3 => 17 | 2, 4 => 23 | 3, 4 => 11 | _, _ => 0 := by
  unfold fig7CompleteK5Labeling; rfl

/-- The induced vertex weights of `fig7CompleteK5Labeling` are `(44, 47, 48, 49, 70)`. -/
theorem fig7CompleteK5Labeling_inducedWeight (v : Fin 5) :
    (SimpleGraph.completeGraph (Fin 5)).inducedWeight fig7CompleteK5Labeling v =
      ![44, 47, 48, 49, 70] v := by
  rw [inducedWeight_completeGraph_fin, Fin.sum_univ_five]
  fin_cases v <;> simp

/-- `fig7CompleteK5Labeling` is a consecutive-prime antimagic labeling of `K₅`. -/
theorem isConsecutivePrimeAntimagicLabeling_fig7CompleteK5Labeling :
    IsConsecutivePrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin 5))
      fig7CompleteK5Labeling := by
  rw [isConsecutivePrimeAntimagicLabeling_iff]
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · let π : Fin 10 → Fin 10 := ![5, 2, 1, 7, 0, 6, 3, 9, 8, 4]
    let perm : Equiv.Perm (Fin 10) :=
      ⟨π, ![4, 2, 1, 6, 9, 0, 5, 3, 8, 7], fun k ↦ by fin_cases k <;> rfl,
        fun k ↦ by fin_cases k <;> rfl⟩
    refine isConsecutivePrimeEdgeLabeling_of_finPerm (by decide : Nat.choose 5 2 = 10) perm _
      fun a b he ↦ ?_
    have hab : a ≠ b := (SimpleGraph.completeGraph (Fin 5)).ne_of_adj
      ((SimpleGraph.completeGraph (Fin 5)).mem_edgeSet.mp he)
    have hlt10 : (max a.val b.val).choose 2 + min a.val b.val < 10 := by
      rw [← completeGraphEdgeEquiv_apply_mk a b he]
      exact (completeGraphEdgeEquiv 5 ⟨s(a, b), he⟩).isLt
    have hidx : (perm (Fin.cast (by decide : Nat.choose 5 2 = 10)
        (completeGraphEdgeEquiv 5 ⟨s(a, b), he⟩))).val =
        (π ⟨(max a.val b.val).choose 2 + min a.val b.val, hlt10⟩).val :=
      congrArg (fun k ↦ (π k).val) (Fin.ext (completeGraphEdgeEquiv_apply_mk a b he))
    rw [fig7CompleteK5Labeling_apply, hidx, nthPrime_fin_ten]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (dsimp only [π]; rfl)
  · rw [fig7CompleteK5Labeling_inducedWeight u, fig7CompleteK5Labeling_inducedWeight v] at huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

end FigureSeven

/-! ### 5. Repaired Theorem for All Complete Graphs `Kₙ` (`n ≥ 3`) -/

section RepairedTheorem

/-- The canonical co-lexicographic consecutive-prime edge labeling of `Kₙ`: edge `e` receives
`nthPrime (completeGraphEdgeEquiv n e).val`. -/
noncomputable def completeGraphPrimeLabeling (n : ℕ) :
    (SimpleGraph.completeGraph (Fin n)).EdgeLabeling ℕ :=
  fun e ↦ nthPrime (completeGraphEdgeEquiv n e).val

lemma completeGraphPrimeLabeling_def (n : ℕ) :
    completeGraphPrimeLabeling n = fun e ↦ nthPrime (completeGraphEdgeEquiv n e).val := by
  unfold completeGraphPrimeLabeling; rfl

@[simp]
lemma completeGraphPrimeLabeling_apply {n : ℕ}
    (e : (SimpleGraph.completeGraph (Fin n)).edgeSet) :
    completeGraphPrimeLabeling n e = nthPrime (completeGraphEdgeEquiv n e).val := by
  unfold completeGraphPrimeLabeling; rfl

/-- `completeGraphPrimeLabeling n` uses the first `n.choose 2` consecutive primes. -/
theorem isConsecutivePrimeEdgeLabeling_completeGraphPrimeLabeling (n : ℕ) :
    IsConsecutivePrimeEdgeLabeling (SimpleGraph.completeGraph (Fin n))
      (completeGraphPrimeLabeling n) := by
  let σ : (SimpleGraph.completeGraph (Fin n)).edgeSet ≃
      Fin (SimpleGraph.completeGraph (Fin n)).edgeSet.ncard :=
    (completeGraphEdgeEquiv n).trans (finCongr (card_edgeSet_completeGraph_fin n).symm)
  have hfun : completeGraphPrimeLabeling n = fun e ↦ nthPrime (σ e).val := by
    funext e; rw [completeGraphPrimeLabeling_apply]; rfl
  rw [hfun]
  exact isConsecutivePrimeEdgeLabeling_of_equiv σ

/-- For `n ≥ 3`, the induced vertex weights under `completeGraphPrimeLabeling n` are strictly
increasing on `Fin n`. -/
theorem strictMono_inducedWeight_completeGraphPrimeLabeling {n : ℕ} (hn : 3 ≤ n) :
    StrictMono ((SimpleGraph.completeGraph (Fin n)).inducedWeight
      (completeGraphPrimeLabeling n)) := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    let u : Fin (m + 1) := i.castSucc
    let v : Fin (m + 1) := i.succ
    have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
    let term : Fin (m + 1) → Fin (m + 1) → ℕ := fun x w ↦
      if h : x = w then 0
      else completeGraphPrimeLabeling (m + 1)
        ⟨s(x, w), (SimpleGraph.completeGraph (Fin (m + 1))).mem_edgeSet.mpr h⟩
    have hsplit : ∀ x y : Fin (m + 1), x ≠ y →
        (SimpleGraph.completeGraph (Fin (m + 1))).inducedWeight
          (completeGraphPrimeLabeling (m + 1)) x =
          term x y + ∑ w ∈ (Finset.univ.erase x).erase y, term x w := by
      intro x y hxy
      rw [inducedWeight_completeGraph_fin,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      rw [show (if h : x = x then 0
          else completeGraphPrimeLabeling (m + 1)
            ⟨s(x, x), (SimpleGraph.completeGraph (Fin (m + 1))).mem_edgeSet.mpr h⟩) = 0 from
          dite_eq_left rfl, zero_add]
      exact (Finset.add_sum_erase (Finset.univ.erase x) (term x)
        (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)).symm
    have hwu := hsplit u v huv
    have hwv : (SimpleGraph.completeGraph (Fin (m + 1))).inducedWeight
        (completeGraphPrimeLabeling (m + 1)) v =
        term v u + ∑ w ∈ (Finset.univ.erase u).erase v, term v w := by
      rw [hsplit v u huv.symm, Finset.erase_right_comm]
    have hshared : term u v = term v u := by
      simp only [term, dite_eq_right huv, dite_eq_right huv.symm,
        completeGraphPrimeLabeling_apply, completeGraphEdgeEquiv_apply_mk]
      rw [min_comm, max_comm]
    let T : Finset (Fin (m + 1)) := (Finset.univ.erase u).erase v
    have hTne : T.Nonempty := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨2, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_univ _⟩⟩⟩ <;> simp [u, v, Fin.ext_iff, hi0]
      · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_univ _⟩⟩⟩
        · simp [v, Fin.ext_iff]
        · simp [u, Fin.ext_iff]; omega
    have hTlt : ∀ w ∈ T, term u w < term v w := by
      intro w hw
      have hwv_ne : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwu_ne : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp only [term, dite_eq_right hwu_ne.symm, dite_eq_right hwv_ne.symm,
        completeGraphPrimeLabeling_apply, completeGraphEdgeEquiv_apply_mk,
        nthPrime_lt_nthPrime_iff]
      have huval : u.val = i.val := rfl
      have hvval : v.val = i.val + 1 := rfl
      have hw1 : w.val ≠ i.val := fun h ↦ hwu_ne (Fin.ext h)
      have hw2 : w.val ≠ i.val + 1 := fun h ↦ hwv_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hw1 with hlt | hgt
      · have hlt' : w.val < i.val + 1 := by omega
        rw [huval, hvval, max_eq_left hlt.le, min_eq_right hlt.le,
          max_eq_left hlt'.le, min_eq_right hlt'.le]
        have hsucc : (i.val + 1).choose 2 = i.val.choose 2 + i.val := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        omega
      · have hgt' : i.val + 1 < w.val := by omega
        rw [huval, hvval, max_eq_right hgt.le, min_eq_left hgt.le,
          max_eq_right hgt'.le, min_eq_left hgt'.le]
        omega
    rw [hwu, hwv, hshared]
    exact Nat.add_lt_add_left (Finset.sum_lt_sum_of_nonempty hTne hTlt) _

/-- For every `n ≥ 3`, `completeGraphPrimeLabeling n` is a consecutive-prime antimagic labeling
of `Kₙ`. -/
theorem isConsecutivePrimeAntimagicLabeling_completeGraphPrimeLabeling {n : ℕ} (hn : 3 ≤ n) :
    IsConsecutivePrimeAntimagicLabeling (SimpleGraph.completeGraph (Fin n))
      (completeGraphPrimeLabeling n) :=
  isConsecutivePrimeAntimagicLabeling_iff.mpr
    ⟨isConsecutivePrimeEdgeLabeling_completeGraphPrimeLabeling n,
     (strictMono_inducedWeight_completeGraphPrimeLabeling hn).injective⟩

/-- Every complete graph `Kₙ` on `Fin n` with `n ≥ 3` is consecutive-prime antimagic. -/
theorem isConsecutivePrimeAntimagic_completeGraph_fin {n : ℕ} (hn : 3 ≤ n) :
    IsConsecutivePrimeAntimagic (SimpleGraph.completeGraph (Fin n)) :=
  isConsecutivePrimeAntimagic_iff.mpr
    ⟨completeGraphPrimeLabeling n,
     isConsecutivePrimeAntimagicLabeling_completeGraphPrimeLabeling hn⟩

/-- Every finite complete graph on at least `3` vertices is consecutive-prime antimagic. -/
theorem isConsecutivePrimeAntimagic_completeGraph {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V) :
    IsConsecutivePrimeAntimagic (SimpleGraph.completeGraph V) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : SimpleGraph.completeGraph V ≃g SimpleGraph.completeGraph (Fin (Nat.card V)) :=
    SimpleGraph.Iso.completeGraph e
  exact (isConsecutivePrimeAntimagic_iso_iff φ).mpr
    (isConsecutivePrimeAntimagic_completeGraph_fin hV)

/-- Every finite complete graph on at least `3` vertices is prime antimagic. -/
theorem isPrimeAntimagic_completeGraph {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V) :
    IsPrimeAntimagic (SimpleGraph.completeGraph V) :=
  (isConsecutivePrimeAntimagic_completeGraph hV).isPrimeAntimagic

end RepairedTheorem

end Papers.arxiv_2403_17969
