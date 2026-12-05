module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano,
   "Algebraic Representations of Entropy and Fixed-Parity Information Quantities",
   arXiv:2409.04845 (v1), https://arxiv.org/abs/2409.04845. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04845.Defs

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Analytical and Algebraic Properties of the Interior Loss Measure

Formalization of the properties of the interior loss signed measure $\mu_w$ from Section 3 and
Appendix A of Keenan J. A. Down and Pedro A. M. Mediano,
*Algebraic Representations of Entropy and Fixed-Parity Information Quantities*
(`arXiv:2409.04845v1`), proved under standard Lean axioms via an exact 1D Laplace integral
representation.

## Main declarations

- `Papers.arxiv_2409_04845.interiorLoss_smul`: positive homogeneity $\mu_{c w}(S) = c\,\mu_w(S)$
  for $|S| \ge 2$ and $c \ge 0$.
- `Papers.arxiv_2409_04845.interiorLoss_eq_zero_of_mem_eq_zero` and
  `Papers.arxiv_2409_04845.tendsto_interiorLoss_zero`:
  vanishing when an outcome weight is zero and continuity
  $\lim_{x \to 0} \mu(p_1, \dots, p_n, x) = 0$.
- `Papers.arxiv_2409_04845.atomSetMeasure_principalIdeal_eq`: Möbius-reduced alternating sum
  formula for $\mu_w(\langle S \rangle_U)$.
- `Papers.arxiv_2409_04845.interiorLoss_pos`,
  `Papers.arxiv_2409_04845.atomSetMeasure_principalIdeal_pos`,
  `Papers.arxiv_2409_04845.atomSetMeasure_principalIdeal_nonneg`: strict sign
  $(-1)^{|S|}\mu_w(S) > 0$ and $(-1)^{|S|}\mu_w(\langle S \rangle_U) > 0$.
- `Papers.arxiv_2409_04845.interiorLoss_iteratedDeriv_sign`
  (`\label{THEOREM_AlternatingDerivatives}`, repaired): strict alternating derivative signs
  $(-1)^{m + |S| - 1}\frac{\partial^m}{\partial x^m}\mu(x, p_2, \dots, p_n) > 0$ for $m \ge 1$.
- `Papers.arxiv_2409_04845.tendsto_interiorLoss_atTop` and
  `Papers.arxiv_2409_04845.abs_interiorLoss_insert_lt`:
  asymptotic limit $\lim_{x \to \infty} \mu(p_1, \dots, p_{n-1}, x) = -\mu(p_1, \dots, p_{n-1})$
  and strict magnitude decrease $|\mu(p_1, \dots, p_{n-1}, \tau)| < |\mu(p_1, \dots, p_{n-1})|$.
-/

namespace Papers.arxiv_2409_04845

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Finset Filter MeasureTheory

section CombinatorialIdentities

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact sum_insert hi
    rw [hfun]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact sum_insert hi
    rw [hfun, sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → ℝ} {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact sum_insert hi
    rw [hfun]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma powerset_insert_sum {Ω : Type*} [DecidableEq Ω] {S : Finset Ω} {ω₀ : Ω}
    (hω₀ : ω₀ ∈ S) (f : Finset Ω → ℝ) :
    ∑ A ∈ S.powerset, f A =
      ∑ A ∈ (S.erase ω₀).powerset, (f A + f (insert ω₀ A)) := by
  have hins : insert ω₀ (S.erase ω₀) = S := insert_erase hω₀
  have hnot : ω₀ ∉ S.erase ω₀ := notMem_erase ω₀ S
  conv_lhs => rw [← hins, powerset_insert]
  have hdisj : Disjoint (S.erase ω₀).powerset ((S.erase ω₀).powerset.image (insert ω₀)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases mem_image.mp hT2 with ⟨A, _, rfl⟩
    exact hnot (mem_powerset.mp hT1 (mem_insert_self ω₀ A))
  have hinj : Set.InjOn (insert ω₀) ((S.erase ω₀).powerset : Set (Finset Ω)) := by
    intro A hA B hB hAB
    have hA' : ω₀ ∉ A := fun h ↦ hnot (mem_powerset.mp hA h)
    have hB' : ω₀ ∉ B := fun h ↦ hnot (mem_powerset.mp hB h)
    rw [← erase_insert hA', ← erase_insert hB', hAB]
  rw [sum_union hdisj, sum_image hinj, ← sum_add_distrib]

private lemma neg_one_pow_sub_add_succ {n k : ℕ} (hk : k + 1 ≤ n) :
    (-1 : ℝ) ^ (n - k) + (-1 : ℝ) ^ (n - (k + 1)) = 0 := by
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

private lemma sum_powerset_neg_one_pow {Ω : Type*} {S : Finset Ω} (hS : 1 ≤ S.card) :
    ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) = 0 := by
  classical
  obtain ⟨ω₀, hω₀⟩ := card_pos.mp (by omega : 0 < S.card)
  rw [powerset_insert_sum hω₀]
  refine sum_eq_zero fun A hA ↦ ?_
  have hnot : ω₀ ∉ A := fun h ↦ notMem_erase ω₀ S (mem_powerset.mp hA h)
  have hle : A.card + 1 ≤ S.card := by
    have := card_le_card (mem_powerset.mp hA)
    rw [card_erase_of_mem hω₀] at this
    omega
  rw [card_insert_of_notMem hnot]
  exact neg_one_pow_sub_add_succ hle

private lemma sum_powerset_neg_one_pow_mul_sum {Ω : Type*} {S : Finset Ω}
    (hS : 2 ≤ S.card) (w : Ω → ℝ) :
    ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * ∑ ω ∈ A, w ω = 0 := by
  classical
  have hswap : (∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * ∑ ω ∈ A, w ω) =
      ∑ ω ∈ S, w ω *
        ∑ A ∈ S.powerset, if ω ∈ A then (-1 : ℝ) ^ (S.card - A.card) else 0 := by
    have hinner_rewrite : ∀ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * ∑ ω ∈ A, w ω =
          ∑ ω ∈ S, if ω ∈ A then (-1 : ℝ) ^ (S.card - A.card) * w ω else 0 := by
      intro A hA
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hA), mul_sum]
    rw [sum_congr rfl hinner_rewrite, sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine sum_eq_zero fun ω hω ↦ ?_
  have herase_pos : 0 < (S.erase ω).card := by rw [card_erase_of_mem hω]; omega
  obtain ⟨ω₀, hω₀'⟩ := card_pos.mp herase_pos
  have hω₀ : ω₀ ∈ S := mem_of_mem_erase hω₀'
  have hne : ω₀ ≠ ω := ne_of_mem_erase hω₀'
  rw [powerset_insert_sum hω₀]
  have hinner : (∑ A ∈ (S.erase ω₀).powerset,
      ((if ω ∈ A then (-1 : ℝ) ^ (S.card - A.card) else 0) +
       (if ω ∈ insert ω₀ A then (-1 : ℝ) ^ (S.card - (insert ω₀ A).card) else 0))) = 0 := by
    refine sum_eq_zero fun A hA ↦ ?_
    have hnot : ω₀ ∉ A := fun h ↦ notMem_erase ω₀ S (mem_powerset.mp hA h)
    have hle : A.card + 1 ≤ S.card := by
      have := card_le_card (mem_powerset.mp hA)
      rw [card_erase_of_mem hω₀] at this
      omega
    have hmem_ins : (ω ∈ insert ω₀ A) ↔ ω ∈ A := by simp [Finset.mem_insert, hne.symm]
    simp only [hmem_ins, card_insert_of_notMem hnot]
    by_cases hωA : ω ∈ A
    · simp only [hωA, ↓reduceIte]
      exact neg_one_pow_sub_add_succ hle
    · simp [hωA]
  rw [hinner, mul_zero]

private lemma interiorLoss_eq_sum_powerset {Ω : Type*} (w : Ω → ℝ) (S : Finset Ω) :
    interiorLoss w S =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * subsetSelfLog w A := by
  classical
  rw [interiorLoss_def]
  refine sum_subset (filter_subset _ _) fun A hA hnot ↦ ?_
  simp only [mem_filter, hA, true_and, Finset.not_nonempty_iff_eq_empty] at hnot
  subst hnot
  simp

/-- Positive homogeneity $\mu_{c w}(S) = c\,\mu_w(S)$ for $|S| \ge 2$ and $c \ge 0$. -/
theorem interiorLoss_smul {Ω : Type*} (w : Ω → ℝ) {S : Finset Ω} (hS : 2 ≤ S.card)
    {c : ℝ} (hc : 0 ≤ c) :
    interiorLoss (fun ω ↦ c * w ω) S = c * interiorLoss w S := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [interiorLoss_def, subsetSelfLog_def]
  · rw [interiorLoss_eq_sum_powerset, interiorLoss_eq_sum_powerset, mul_sum]
    have hterm : ∀ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * subsetSelfLog (fun ω ↦ c * w ω) A =
          c * ((-1 : ℝ) ^ (S.card - A.card) * subsetSelfLog w A) +
            (c * Real.log c) * ((-1 : ℝ) ^ (S.card - A.card) * ∑ ω ∈ A, w ω) := by
      intro A _
      simp only [subsetSelfLog_def, ← mul_sum]
      set y := ∑ ω ∈ A, w ω
      by_cases hy : y = 0
      · simp [hy]
      · rw [Real.log_mul hcpos.ne' hy]
        ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_powerset_neg_one_pow_mul_sum hS w]
    ring

/-- Vanishing of $\mu_w(S)$ when $|S| \ge 2$ and some constituent outcome $\omega_0 \in S$ has
zero weight (`\label{LEMMA_InteriorLossAt0}`, static form). -/
theorem interiorLoss_eq_zero_of_mem_eq_zero {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hS : 2 ≤ S.card) {ω₀ : Ω} (hω₀ : ω₀ ∈ S) (hw₀ : w ω₀ = 0) :
    interiorLoss w S = 0 := by
  classical
  rw [interiorLoss_eq_sum_powerset, powerset_insert_sum hω₀]
  refine sum_eq_zero fun A hA ↦ ?_
  have hnot : ω₀ ∉ A := fun h ↦ notMem_erase ω₀ S (mem_powerset.mp hA h)
  have hlog : subsetSelfLog w (insert ω₀ A) = subsetSelfLog w A := by
    simp [subsetSelfLog_def, sum_insert hnot, hw₀]
  have hle : A.card + 1 ≤ S.card := by
    have := card_le_card (mem_powerset.mp hA)
    rw [card_erase_of_mem hω₀] at this
    omega
  rw [card_insert_of_notMem hnot, hlog, ← add_mul, neg_one_pow_sub_add_succ hle, zero_mul]

/-- Continuity at zero $\lim_{x \to 0} \mu(p_1, \dots, p_n, x) = 0$ for all $n \ge 0$. -/
theorem tendsto_interiorLoss_zero (n : ℕ) (p : Fin n → ℝ) :
    Tendsto (fun x : ℝ ↦ interiorLoss (Fin.cons x p) Finset.univ) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ interiorLoss (Fin.cons x p) Finset.univ) := by
    simp only [interiorLoss_def, subsetSelfLog_def]
    refine continuous_finset_sum' fun T _ ↦ continuous_const.mul ?_
    have hsum : Continuous (fun x : ℝ ↦ ∑ ω ∈ T, (Fin.cons x p) ω) :=
      continuous_finset_sum' fun i _ ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i
    exact Real.continuous_mul_log.comp hsum
  have h0 : interiorLoss (Fin.cons 0 p) Finset.univ = 0 := by
    cases n with
    | zero =>
      simp only [interiorLoss_def, subsetSelfLog_def]
      refine sum_eq_zero fun T hT ↦ ?_
      rcases (mem_filter.mp hT).2 with ⟨a, ha⟩
      fin_cases a
      have ha0 : (0 : Fin 1) ∈ T := ha
      have hT0 : T = {0} := by
        ext b
        fin_cases b
        simp [ha0]
      subst hT0
      simp
    | succ k =>
      exact interiorLoss_eq_zero_of_mem_eq_zero (by simp) (mem_univ 0) rfl
  simpa [h0] using hcont.tendsto 0

/-- Alternating-sum reduction for the measure of a restricted principal ideal
$\mu_w(\langle S \rangle_U) =
\sum_{A \subseteq S} (-1)^{|S| - |A|} \log \sigma(A \cup (U \setminus S))$. -/
theorem atomSetMeasure_principalIdeal_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : Ω → ℝ)
    {U S : Finset Ω} (hSU : S ⊆ U) (hS : 2 ≤ S.card) :
    atomSetMeasure w (principalIdeal U S) =
      ∑ A ∈ S.powerset,
        ((-1 : ℝ) ^ (S.card - A.card)) * subsetSelfLog w (A ∪ (U \ S)) := by
  have hideal : principalIdeal U S = U.powerset.filter (fun T ↦ S ⊆ T) := by
    ext T
    simp only [mem_principalIdeal, mem_filter, mem_powerset]
    exact ⟨fun ⟨_, hST, hTU⟩ ↦ ⟨hTU, hST⟩,
      fun ⟨hTU, hST⟩ ↦ ⟨hS.trans (card_le_card hST), hST, hTU⟩⟩
  rw [atomSetMeasure_def, hideal]
  simp_rw [interiorLoss_eq_sum_powerset]
  have hswap : (∑ T ∈ U.powerset.filter (fun T ↦ S ⊆ T),
      ∑ B ∈ T.powerset, (-1 : ℝ) ^ (T.card - B.card) * subsetSelfLog w B) =
      ∑ B ∈ U.powerset, subsetSelfLog w B *
        ∑ T ∈ U.powerset.filter (fun T ↦ S ∪ B ⊆ T), (-1 : ℝ) ^ (T.card - B.card) := by
    have h1 : (∑ T ∈ U.powerset.filter (fun T ↦ S ⊆ T),
        ∑ B ∈ T.powerset, (-1 : ℝ) ^ (T.card - B.card) * subsetSelfLog w B) =
        ∑ T ∈ U.powerset, ∑ B ∈ U.powerset,
          if S ⊆ T ∧ B ⊆ T then (-1 : ℝ) ^ (T.card - B.card) * subsetSelfLog w B else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun T hT ↦ ?_
      by_cases hST : S ⊆ T
      · simp only [hST, true_and, ↓reduceIte]
        symm
        rw [← sum_filter]
        congr 1
        ext B
        simp only [mem_powerset, mem_filter]
        exact ⟨fun ⟨_, hBT⟩ ↦ hBT, fun hBT ↦ ⟨hBT.trans (mem_powerset.mp hT), hBT⟩⟩
      · simp [hST]
    have h2 : (∑ B ∈ U.powerset, subsetSelfLog w B *
        ∑ T ∈ U.powerset.filter (fun T ↦ S ∪ B ⊆ T), (-1 : ℝ) ^ (T.card - B.card)) =
        ∑ B ∈ U.powerset, ∑ T ∈ U.powerset,
          if S ⊆ T ∧ B ⊆ T then (-1 : ℝ) ^ (T.card - B.card) * subsetSelfLog w B else 0 := by
      refine sum_congr rfl fun B _ ↦ ?_
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun T _ ↦ ?_
      simp only [union_subset_iff]
      split_ifs <;> ring
    rw [h1, h2, sum_comm]
  rw [hswap]
  have hinner : ∀ B ∈ U.powerset,
      (∑ T ∈ U.powerset.filter (fun T ↦ S ∪ B ⊆ T), (-1 : ℝ) ^ (T.card - B.card)) =
        if S ∪ B = U then (-1 : ℝ) ^ (U.card - B.card) else 0 := by
    intro B hB
    set R := S ∪ B
    have hRU : R ⊆ U := union_subset hSU (mem_powerset.mp hB)
    have hbij : U.powerset.filter (fun T ↦ R ⊆ T) = (U \ R).powerset.image (fun D ↦ R ∪ D) := by
      ext T
      simp only [mem_filter, mem_powerset, mem_image]
      exact ⟨fun ⟨hTU, hRT⟩ ↦ ⟨T \ R, sdiff_subset_sdiff hTU (Subset.refl R),
        union_sdiff_of_subset hRT⟩,
        fun ⟨D, hD, hEq⟩ ↦ hEq ▸ ⟨union_subset hRU (hD.trans sdiff_subset), subset_union_left⟩⟩
    have hinj : Set.InjOn (fun D ↦ R ∪ D) ((U \ R).powerset : Set (Finset Ω)) := by
      intro D₁ hD₁ D₂ hD₂ hEq
      have h1 : Disjoint R D₁ := disjoint_sdiff.mono_right (mem_powerset.mp hD₁)
      have h2 : Disjoint R D₂ := disjoint_sdiff.mono_right (mem_powerset.mp hD₂)
      have hEq' : R ∪ D₁ = R ∪ D₂ := hEq
      rw [← union_sdiff_cancel_left h1, ← union_sdiff_cancel_left h2, hEq']
    rw [hbij, sum_image hinj]
    have hterm : ∀ D ∈ (U \ R).powerset,
        (-1 : ℝ) ^ ((R ∪ D).card - B.card) =
          (-1 : ℝ) ^ (R.card - B.card) * (-1 : ℝ) ^ D.card := by
      intro D hD
      have hdisj : Disjoint R D := disjoint_sdiff.mono_right (mem_powerset.mp hD)
      have hle : B.card ≤ R.card := card_le_card subset_union_right
      have hcard : (R ∪ D).card - B.card = (R.card - B.card) + D.card := by
        rw [card_union_of_disjoint hdisj]
        omega
      rw [hcard, pow_add]
    rw [sum_congr rfl hterm, ← mul_sum]
    by_cases hR : R = U
    · simp [hR]
    · have hUR_pos : 0 < (U \ R).card := by
        have hne : (U \ R).Nonempty :=
          Finset.sdiff_nonempty.mpr fun h ↦ hR (Subset.antisymm hRU h)
        exact card_pos.mpr hne
      obtain ⟨u₀, hu₀⟩ := card_pos.mp hUR_pos
      rw [powerset_insert_sum hu₀]
      have hzero : (∑ D ∈ ((U \ R).erase u₀).powerset,
          ((-1 : ℝ) ^ D.card + (-1 : ℝ) ^ (insert u₀ D).card)) = 0 := by
        refine sum_eq_zero fun D hD ↦ ?_
        have hnot : u₀ ∉ D := fun h ↦ notMem_erase u₀ (U \ R) (mem_powerset.mp hD h)
        rw [card_insert_of_notMem hnot, pow_succ]
        ring
      rw [hzero, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hR h).elim]
  rw [sum_congr rfl fun B hB ↦ by rw [hinner B hB, mul_ite, mul_zero], ← sum_filter]
  symm
  refine sum_nbij (fun A ↦ A ∪ (U \ S)) ?_ ?_ ?_ ?_
  · intro A hA
    have hAS : A ⊆ S := mem_powerset.mp hA
    simp only [mem_filter, mem_powerset]
    refine ⟨union_subset (hAS.trans hSU) sdiff_subset, ?_⟩
    rw [← union_assoc, union_eq_left.mpr hAS, union_sdiff_of_subset hSU]
  · intro A₁ hA₁ A₂ hA₂ hEq
    have h1 : Disjoint A₁ (U \ S) := disjoint_sdiff.mono_left (mem_powerset.mp hA₁)
    have h2 : Disjoint A₂ (U \ S) := disjoint_sdiff.mono_left (mem_powerset.mp hA₂)
    have hEq' : A₁ ∪ (U \ S) = A₂ ∪ (U \ S) := hEq
    rw [← union_sdiff_cancel_right h1, ← union_sdiff_cancel_right h2, hEq']
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powerset] at hB
    refine ⟨B ∩ S, mem_coe.mpr (mem_powerset.mpr inter_subset_right), ?_⟩
    ext ω
    simp only [mem_union, mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left fun ⟨hU, hS⟩ ↦
        (mem_union.mp (hB.2 ▸ hU)).resolve_left hS,
      fun hB' ↦ if hS' : ω ∈ S then Or.inl ⟨hB', hS'⟩ else Or.inr ⟨hB.1 hB', hS'⟩⟩
  · intro A hA
    have hAS : A ⊆ S := mem_powerset.mp hA
    rw [card_union_of_disjoint (disjoint_sdiff.mono_left hAS), card_sdiff_of_subset hSU]
    have hsub : U.card - (A.card + (U.card - S.card)) = S.card - A.card := by
      have := card_le_card hAS
      have := card_le_card hSU
      omega
    rw [hsub, mul_comm]

end CombinatorialIdentities

section LaplaceRepresentation

private def shiftedAltLogSum {Ω : Type*} (w : Ω → ℝ) (S : Finset Ω) (x : ℝ) : ℝ :=
  ∑ A ∈ S.powerset,
    (-1 : ℝ) ^ (S.card - A.card) * ((x + ∑ ω ∈ A, w ω) * Real.log (x + ∑ ω ∈ A, w ω))

private lemma shiftedAltLogSum_zero {Ω : Type*} (w : Ω → ℝ) (S : Finset Ω) :
    shiftedAltLogSum w S 0 = interiorLoss w S := by
  rw [interiorLoss_eq_sum_powerset]
  refine sum_congr rfl fun A _ ↦ ?_
  simp [subsetSelfLog_def]

private lemma interiorLoss_update_insert {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) {S : Finset Ω}
    {ω₀ : Ω} (hω₀ : ω₀ ∉ S) (x : ℝ) :
    interiorLoss (Function.update w ω₀ x) (insert ω₀ S) =
      -interiorLoss w S + shiftedAltLogSum w S x := by
  rw [interiorLoss_eq_sum_powerset, powerset_insert_sum (mem_insert_self ω₀ S)]
  have herase : (insert ω₀ S).erase ω₀ = S := erase_insert hω₀
  rw [herase, sum_add_distrib, interiorLoss_eq_sum_powerset, shiftedAltLogSum,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun A hA ↦ ?_
    have hnot : ω₀ ∉ A := fun h ↦ hω₀ (mem_powerset.mp hA h)
    have hsum : ∑ ω ∈ A, Function.update w ω₀ x ω = ∑ ω ∈ A, w ω :=
      sum_congr rfl fun ω hω ↦ Function.update_of_ne (by rintro rfl; exact hnot hω) x w
    have hsub : (insert ω₀ S).card - A.card = (S.card - A.card) + 1 := by
      rw [card_insert_of_notMem hω₀]
      have := card_le_card (mem_powerset.mp hA)
      omega
    rw [hsub, pow_succ]
    simp only [subsetSelfLog_def, hsum]
    ring
  · refine sum_congr rfl fun A hA ↦ ?_
    have hnot : ω₀ ∉ A := fun h ↦ hω₀ (mem_powerset.mp hA h)
    have hsum : ∑ ω ∈ insert ω₀ A, Function.update w ω₀ x ω = x + ∑ ω ∈ A, w ω := by
      rw [sum_insert hnot, Function.update_self]
      congr 1
      exact sum_congr rfl fun ω hω ↦ Function.update_of_ne (by rintro rfl; exact hnot hω) x w
    rw [card_insert_of_notMem hω₀, card_insert_of_notMem hnot, Nat.add_sub_add_right]
    simp only [subsetSelfLog_def, hsum]

private lemma interiorLoss_update_mem {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) {S : Finset Ω}
    {ω₀ : Ω} (hω₀ : ω₀ ∈ S) (x : ℝ) :
    interiorLoss (Function.update w ω₀ x) S =
      -interiorLoss w (S.erase ω₀) + shiftedAltLogSum w (S.erase ω₀) x := by
  have h := interiorLoss_update_insert w (notMem_erase ω₀ S) x
  rwa [insert_erase hω₀] at h

private lemma tendsto_shiftedAltLogSum_atTop {Ω : Type*} (w : Ω → ℝ)
    {S : Finset Ω} (hS : 2 ≤ S.card) :
    Tendsto (shiftedAltLogSum w S) atTop (𝓝 0) := by
  have hlog : Tendsto (fun h : ℝ ↦ Real.log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    refine (hasDerivAt_iff_tendsto_slope.mp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_field, div_eq_inv_mul]
  have hterm : ∀ A ∈ S.powerset,
      Tendsto (fun x : ℝ ↦ (x + ∑ ω ∈ A, w ω) * Real.log (1 + (∑ ω ∈ A, w ω) / x))
        atTop (𝓝 (∑ ω ∈ A, w ω)) := by
    intro A _
    set W := ∑ ω ∈ A, w ω
    by_cases hW : W = 0
    · simp [hW]
    · have hdiv0 : Tendsto (fun x : ℝ ↦ W / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hdiv : Tendsto (fun x : ℝ ↦ W / x) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hdiv0, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact div_ne_zero hW hx.ne'
      have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (1 + W / x)) atTop (𝓝 W) := by
        have hcomp := (hlog.comp hdiv).const_mul W
        simp only [Function.comp_def, mul_one] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne', hW]
      have h2 : Tendsto (fun x : ℝ ↦ W * Real.log (1 + W / x)) atTop (𝓝 0) := by
        have hcont : ContinuousAt (fun h : ℝ ↦ W * Real.log (1 + h)) 0 :=
          continuousAt_const.mul ((Real.continuousAt_log (by norm_num)).comp
            (continuousAt_const.add continuousAt_id))
        exact (hcont.tendsto.comp hdiv0).trans (by simp)
      simpa [add_mul] using h1.add h2
  set M : ℝ := ∑ A ∈ S.powerset, |∑ ω ∈ A, w ω|
  have hev : ∀ᶠ x : ℝ in atTop, shiftedAltLogSum w S x =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) *
        ((x + ∑ ω ∈ A, w ω) * Real.log (1 + (∑ ω ∈ A, w ω) / x)) := by
    filter_upwards [eventually_gt_atTop M] with x hxM
    have hx : 0 < x := lt_of_le_of_lt (sum_nonneg fun _ _ ↦ abs_nonneg _) hxM
    have hsplit : ∀ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * ((x + ∑ ω ∈ A, w ω) * Real.log (x + ∑ ω ∈ A, w ω)) =
          (-1 : ℝ) ^ (S.card - A.card) * (x * Real.log x) +
            (-1 : ℝ) ^ (S.card - A.card) * (∑ ω ∈ A, w ω) * Real.log x +
            (-1 : ℝ) ^ (S.card - A.card) *
              ((x + ∑ ω ∈ A, w ω) * Real.log (1 + (∑ ω ∈ A, w ω) / x)) := by
      intro A hA
      have hW_le : |∑ ω ∈ A, w ω| ≤ M :=
        single_le_sum (f := fun B ↦ |∑ ω ∈ B, w ω|) (fun _ _ ↦ abs_nonneg _) hA
      have habs := abs_lt.mp (hW_le.trans_lt hxM)
      have h1W : 0 < 1 + (∑ ω ∈ A, w ω) / x := by
        rw [one_add_div hx.ne']
        exact div_pos (by linarith [habs.1]) hx
      have hprod : x + ∑ ω ∈ A, w ω = x * (1 + (∑ ω ∈ A, w ω) / x) := by field_simp [hx.ne']
      rw [hprod, Real.log_mul hx.ne' h1W.ne']
      field_simp [hx.ne']
    rw [shiftedAltLogSum, sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, ← sum_mul,
      ← sum_mul, sum_powerset_neg_one_pow (by omega : 1 ≤ S.card),
      sum_powerset_neg_one_pow_mul_sum hS w]
    simp
  have hsum := tendsto_finset_sum' fun A hA ↦ (hterm A hA).const_mul ((-1 : ℝ) ^ (S.card - A.card))
  rw [sum_powerset_neg_one_pow_mul_sum hS w] at hsum
  exact hsum.congr' (hev.mono fun _ h ↦ h.symm)

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-y * s)) (Set.Ioi 0) := by
  have hint := integrableOn_exp_neg_mul_rpow_Ioi (α := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hy
  refine hint.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, neg_mul, mul_comm]

private lemma integral_pow_mul_exp_neg_Ioi (k : ℕ) {y : ℝ} (hy : 0 < y) :
    (∫ s : ℝ in Set.Ioi 0, s ^ k * Real.exp (-y * s)) = (k.factorial : ℝ) / y ^ (k + 1) := by
  have hval := integral_exp_neg_mul_rpow_Ioi (α := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hy
  have hcongr : (∫ s : ℝ in Set.Ioi 0, s ^ k * Real.exp (-y * s)) =
      ∫ s : ℝ in Set.Ioi 0, Real.exp (-(y * s)) * s ^ (k : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.rpow_natCast, neg_mul, mul_comm]
  rw [hcongr, hval, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast]

private lemma sum_powerset_exp_neg_mul {Ω : Type*} (w : Ω → ℝ) (S : Finset Ω) (s : ℝ) :
    ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * Real.exp (-(∑ ω ∈ A, w ω) * s) =
      (-1 : ℝ) ^ S.card * ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [powerset_insert_sum (mem_insert_self a S), erase_insert ha, card_insert_of_notMem ha,
      prod_insert ha]
    have hterm : ∀ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card + 1 - A.card) * Real.exp (-(∑ ω ∈ A, w ω) * s) +
          (-1 : ℝ) ^ (S.card + 1 - (insert a A).card) *
            Real.exp (-(∑ ω ∈ insert a A, w ω) * s) =
          -(1 - Real.exp (-w a * s)) *
            ((-1 : ℝ) ^ (S.card - A.card) * Real.exp (-(∑ ω ∈ A, w ω) * s)) := by
      intro A hA
      have hnot : a ∉ A := fun h ↦ ha (mem_powerset.mp hA h)
      have hle : A.card ≤ S.card := card_le_card (mem_powerset.mp hA)
      have hsub1 : S.card + 1 - A.card = (S.card - A.card) + 1 := by omega
      have hsub2 : S.card + 1 - (A.card + 1) = S.card - A.card := by omega
      rw [card_insert_of_notMem hnot, hsub1, hsub2, sum_insert hnot, pow_succ]
      have hexp : Real.exp (-(w a + ∑ ω ∈ A, w ω) * s) =
          Real.exp (-w a * s) * Real.exp (-(∑ ω ∈ A, w ω) * s) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, ih, pow_succ]
    ring

private def laplaceKernel {Ω : Type*} (w : Ω → ℝ) (S : Finset Ω) (m : ℕ) (x s : ℝ) : ℝ :=
  s ^ ((m : ℝ) - 2) * Real.exp (-x * s) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s))

private lemma laplaceKernel_pos {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hw : ∀ ω ∈ S, 0 < w ω) (m : ℕ) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < laplaceKernel w S m x s := by
  unfold laplaceKernel
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)) ?_
  refine prod_pos fun ω hω ↦ sub_pos.mpr ?_
  rw [Real.exp_lt_one_iff]
  nlinarith [hw ω hω]

private lemma laplaceKernel_le_bound {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hw : ∀ ω ∈ S, 0 < w ω) {ω₁ : Ω} (hω₁ : ω₁ ∈ S) {m : ℕ} (hm : 1 ≤ m)
    {x x₀ : ℝ} (hx : x₀ ≤ x) {s : ℝ} (hs : 0 < s) :
    |laplaceKernel w S m x s| ≤
      max 1 (w ω₁) * (s ^ (m - 1) * Real.exp (-x₀ * s)) := by
  rw [abs_of_pos (laplaceKernel_pos hw m x hs)]
  have hprod_nonneg : 0 ≤ ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) :=
    prod_nonneg fun ω hω ↦ by
      have : Real.exp (-w ω * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw ω hω])
      linarith
  have hprod_le : ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) ≤ 1 - Real.exp (-w ω₁ * s) := by
    classical
    rw [← mul_prod_erase S _ hω₁]
    have h1 : 0 ≤ 1 - Real.exp (-w ω₁ * s) := by
      have : Real.exp (-w ω₁ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw ω₁ hω₁])
      linarith
    have h2 : ∏ ω ∈ S.erase ω₁, (1 - Real.exp (-w ω * s)) ≤ 1 := by
      have hgen : ∀ F : Finset Ω, F ⊆ S → ∏ ω ∈ F, (1 - Real.exp (-w ω * s)) ≤ 1 := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | @insert a F ha ih =>
          intro hsub
          rw [prod_insert ha]
          have haS := hsub (mem_insert_self a F)
          have h1' : 0 ≤ 1 - Real.exp (-w a * s) := by
            have : Real.exp (-w a * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw a haS])
            linarith
          have h2' : 1 - Real.exp (-w a * s) ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
          have hih := ih fun b hb ↦ hsub (mem_insert_of_mem hb)
          have hih0 : 0 ≤ ∏ ω ∈ F, (1 - Real.exp (-w ω * s)) :=
            prod_nonneg fun ω hω ↦ by
              have hωS := hsub (mem_insert_of_mem hω)
              have hexp : Real.exp (-w ω * s) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hw ω hωS])
              linarith
          nlinarith
      exact hgen (S.erase ω₁) (erase_subset ω₁ S)
    nlinarith
  have hexp_le : Real.exp (-x * s) ≤ Real.exp (-x₀ * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1sub : 1 - Real.exp (-w ω₁ * s) ≤ w ω₁ * s := by
    linarith [Real.add_one_le_exp (-w ω₁ * s)]
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      unfold laplaceKernel
      have hpow : s ^ (((1 : ℕ) : ℝ) - 2) = s⁻¹ := by norm_num [Real.rpow_neg_one]
      rw [hpow]
      have hstep : s⁻¹ * Real.exp (-x * s) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) ≤
          s⁻¹ * Real.exp (-x₀ * s) * (w ω₁ * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hs.le))
          (hprod_le.trans h1sub) hprod_nonneg
          (mul_nonneg (inv_nonneg.mpr hs.le) (Real.exp_nonneg _))
      have hcancel : s⁻¹ * Real.exp (-x₀ * s) * (w ω₁ * s) =
          w ω₁ * (s ^ 0 * Real.exp (-x₀ * s)) := by
        field_simp [hs.ne']
      exact (hcancel ▸ hstep).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    | succ j =>
      unfold laplaceKernel
      have hpow : s ^ (((j + 2 : ℕ) : ℝ) - 2) = s ^ j := by
        have hcast : (((j + 2 : ℕ) : ℝ) - 2) = (j : ℝ) := by push_cast; ring
        rw [hcast, Real.rpow_natCast]
      rw [hpow]
      have hbase : s ^ j * (1 - Real.exp (-w ω₁ * s)) ≤ max 1 (w ω₁) * s ^ (j + 1) := by
        rcases le_total s 1 with hs1 | hs1
        · calc s ^ j * (1 - Real.exp (-w ω₁ * s))
              ≤ s ^ j * (w ω₁ * s) := mul_le_mul_of_nonneg_left h1sub (pow_nonneg hs.le _)
            _ = w ω₁ * s ^ (j + 1) := by rw [pow_succ]; ring
            _ ≤ max 1 (w ω₁) * s ^ (j + 1) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs.le _)
        · have h1sub1 : 1 - Real.exp (-w ω₁ * s) ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
          calc s ^ j * (1 - Real.exp (-w ω₁ * s))
              ≤ s ^ j * 1 := mul_le_mul_of_nonneg_left h1sub1 (pow_nonneg hs.le _)
            _ ≤ s ^ (j + 1) := by simpa using pow_le_pow_right₀ hs1 (Nat.le_succ j)
            _ = 1 * s ^ (j + 1) := (one_mul _).symm
            _ ≤ max 1 (w ω₁) * s ^ (j + 1) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs.le _)
      have hstep : s ^ j * Real.exp (-x * s) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) ≤
          s ^ j * Real.exp (-x₀ * s) * (1 - Real.exp (-w ω₁ * s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hs.le _)) hprod_le
          hprod_nonneg (by positivity)
      calc s ^ j * Real.exp (-x * s) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s))
          ≤ s ^ j * Real.exp (-x₀ * s) * (1 - Real.exp (-w ω₁ * s)) := hstep
        _ = (s ^ j * (1 - Real.exp (-w ω₁ * s))) * Real.exp (-x₀ * s) := by ring
        _ ≤ (max 1 (w ω₁) * s ^ (j + 1)) * Real.exp (-x₀ * s) :=
            mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)
        _ = max 1 (w ω₁) * (s ^ (j + 1) * Real.exp (-x₀ * s)) := by ring

private lemma integrableOn_laplaceKernel {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hS : 1 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (laplaceKernel w S m x) (Set.Ioi 0) := by
  obtain ⟨ω₁, hω₁⟩ := card_pos.mp (by omega : 0 < S.card)
  have hdom := (integrableOn_pow_mul_exp_neg_Ioi (m - 1) hx).const_mul (max 1 (w ω₁))
  have hprod_cont : Continuous (fun s : ℝ ↦ ∏ ω ∈ S, (1 - Real.exp (-w ω * s))) := by
    clear hS hw hω₁
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
      have hfun : (fun s : ℝ ↦ ∏ ω ∈ insert a S, (1 - Real.exp (-w ω * s))) =
          fun s : ℝ ↦ (1 - Real.exp (-w a * s)) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s)) := by
        ext s; exact prod_insert ha
      rw [hfun]
      exact (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul ih
  have hmeas : AEStronglyMeasurable (laplaceKernel w S m x) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    unfold laplaceKernel
    exact ((ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (ne_of_gt hs)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hprod_cont.continuousOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs]
  exact laplaceKernel_le_bound hw hω₁ hm le_rfl hs

private lemma integral_laplaceKernel_pos {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hS : 1 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 < ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S m x s := by
  have hint := integrableOn_laplaceKernel hS hw hm hx
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] laplaceKernel w S m x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (laplaceKernel_pos hw m x hs).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (laplaceKernel w S m x) ∩ Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    intro hs
    exact (laplaceKernel_pos hw m x hs).ne'
  rw [hsupp]
  simp

private lemma iteratedDeriv_mul_log_add (k : ℕ) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    iteratedDeriv (k + 2) (fun t : ℝ ↦ (t + c) * Real.log (t + c)) x =
      (-1 : ℝ) ^ (k + 2) * ((k.factorial : ℝ) / (x + c) ^ (k + 1)) := by
  have h1 : Set.EqOn (deriv (fun t : ℝ ↦ (t + c) * Real.log (t + c)))
      (fun t : ℝ ↦ Real.log (t + c) + 1) (Set.Ioi 0) := by
    intro y hy
    have hyc : 0 < y + c := by linarith [Set.mem_Ioi.mp hy]
    have hd : HasDerivAt (fun t : ℝ ↦ (t + c) * Real.log (t + c)) (Real.log (y + c) + 1) y := by
      have ha : HasDerivAt (fun t : ℝ ↦ t + c) 1 y := (hasDerivAt_id y).add_const c
      convert ha.mul (ha.log hyc.ne') using 1
      field_simp [hyc.ne']
    exact hd.deriv
  have h2 : ∀ y ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv 2 (fun t : ℝ ↦ (t + c) * Real.log (t + c)) y =
        (-1 : ℝ) ^ 2 * (((0 : ℕ).factorial : ℝ) / (y + c) ^ 1) := by
    intro y hy
    have hyc : 0 < y + c := by linarith [Set.mem_Ioi.mp hy]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv (fun t : ℝ ↦ (t + c) * Real.log (t + c)) =ᶠ[𝓝 y]
        fun t : ℝ ↦ Real.log (t + c) + 1 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) h1
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t + c) + 1) (1 / (y + c)) y :=
      (((hasDerivAt_id y).add_const c).log hyc.ne').add_const 1
    rw [hd.deriv]
    norm_num
  have hind : ∀ n : ℕ, ∀ y ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv (n + 2) (fun t : ℝ ↦ (t + c) * Real.log (t + c)) y =
        (-1 : ℝ) ^ (n + 2) * ((n.factorial : ℝ) / (y + c) ^ (n + 1)) := by
    intro n
    induction n with
    | zero => exact h2
    | succ m ih =>
      intro y hy
      have hyc : 0 < y + c := by linarith [Set.mem_Ioi.mp hy]
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv (m + 2) (fun t : ℝ ↦ (t + c) * Real.log (t + c)) =ᶠ[𝓝 y]
          fun t : ℝ ↦ (-1 : ℝ) ^ (m + 2) * ((m.factorial : ℝ) / (t + c) ^ (m + 1)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) ih
      rw [heq.deriv_eq]
      have hd_pow : HasDerivAt (fun t : ℝ ↦ (t + c) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (y + c) ^ m) y := by
        have hraw := ((hasDerivAt_id y).add_const c).pow (m + 1)
        simp only [Nat.add_sub_cancel, mul_one, id_eq] at hraw
        exact hraw
      have hd_inv : HasDerivAt (fun t : ℝ ↦ ((t + c) ^ (m + 1))⁻¹)
          (-(((m + 1 : ℕ) : ℝ) * (y + c) ^ m) / ((y + c) ^ (m + 1)) ^ 2) y :=
        hd_pow.inv (pow_ne_zero _ hyc.ne')
      have hd_full : HasDerivAt
          (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 2) * ((m.factorial : ℝ) / (t + c) ^ (m + 1)))
          ((-1 : ℝ) ^ (m + 2) * (m.factorial : ℝ) *
            (-(((m + 1 : ℕ) : ℝ) * (y + c) ^ m) / ((y + c) ^ (m + 1)) ^ 2)) y := by
        simpa [div_eq_mul_inv, mul_assoc] using
          hd_inv.const_mul ((-1 : ℝ) ^ (m + 2) * (m.factorial : ℝ))
      rw [hd_full.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hpow_ne : (y + c) ^ (m + 2) ≠ 0 := pow_ne_zero _ hyc.ne'
      have hpow1_ne : (y + c) ^ (m + 1) ≠ 0 := pow_ne_zero _ hyc.ne'
      field_simp [hpow_ne, hpow1_ne, hyc.ne']
      ring
  exact hind k x hx

private lemma shiftedAltLogSum_insert_fun {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) (S A : Finset Ω)
    {F : Finset (Finset Ω)} (ha : A ∉ F) :
    (fun t : ℝ ↦ ∑ B ∈ insert A F, (-1 : ℝ) ^ (S.card - B.card) *
      ((t + ∑ ω ∈ B, w ω) * Real.log (t + ∑ ω ∈ B, w ω))) =
    (fun t : ℝ ↦ (-1 : ℝ) ^ (S.card - A.card) *
      ((t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω))) +
    (fun t : ℝ ↦ ∑ B ∈ F, (-1 : ℝ) ^ (S.card - B.card) *
      ((t + ∑ ω ∈ B, w ω) * Real.log (t + ∑ ω ∈ B, w ω))) := by
  ext t; simp [sum_insert ha]

private lemma iteratedDeriv_shiftedAltLogSum_ge_two {Ω : Type*} (w : Ω → ℝ) {S : Finset Ω}
    (hw : ∀ ω ∈ S, 0 < w ω) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 2) (shiftedAltLogSum w S) x =
      (-1 : ℝ) ^ (S.card + (k + 2)) *
        ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S (k + 2) x s := by
  have hsum_deriv : iteratedDeriv (k + 2) (shiftedAltLogSum w S) x =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) *
        iteratedDeriv (k + 2) (fun t : ℝ ↦ (t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω)) x := by
    have hgen : ∀ F : Finset (Finset Ω), F ⊆ S.powerset →
        iteratedDeriv (k + 2) (fun t : ℝ ↦ ∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) *
          ((t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω))) x =
        ∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) *
          iteratedDeriv (k + 2)
            (fun t : ℝ ↦ (t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω)) x := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | @insert A F ha ih =>
        intro hsub
        have hcont : ∀ B ∈ S.powerset, ContDiffAt ℝ (k + 2)
            (fun t : ℝ ↦ (t + ∑ ω ∈ B, w ω) * Real.log (t + ∑ ω ∈ B, w ω)) x := by
          intro B hB
          have hW : 0 ≤ ∑ ω ∈ B, w ω :=
            sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hB hω)).le
          have hxW : 0 < x + ∑ ω ∈ B, w ω := by linarith
          have hb : ContDiffAt ℝ (k + 2) (fun t : ℝ ↦ t + ∑ ω ∈ B, w ω) x :=
            contDiffAt_id.add contDiffAt_const
          exact hb.mul (hb.log hxW.ne')
        have hA := hcont A (hsub (mem_insert_self A F))
        have hF : ContDiffAt ℝ (k + 2)
            (fun t : ℝ ↦ ∑ B ∈ F, (-1 : ℝ) ^ (S.card - B.card) *
              ((t + ∑ ω ∈ B, w ω) * Real.log (t + ∑ ω ∈ B, w ω))) x :=
          ContDiffAt.sum fun B hB ↦
            contDiffAt_const.mul (hcont B (hsub (mem_insert_of_mem hB)))
        rw [shiftedAltLogSum_insert_fun w S A ha, iteratedDeriv_add (contDiffAt_const.mul hA) hF,
          iteratedDeriv_const_mul_field, sum_insert ha,
          ih fun B hB ↦ hsub (mem_insert_of_mem hB)]
    exact hgen S.powerset (Subset.refl _)
  rw [hsum_deriv]
  have hterm : ∀ A ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - A.card) *
        iteratedDeriv (k + 2) (fun t : ℝ ↦ (t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω)) x =
      (-1 : ℝ) ^ (k + 2) *
        ∫ s in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (S.card - A.card) *
          (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s)) := by
    intro A hA
    have hW : 0 ≤ ∑ ω ∈ A, w ω :=
      sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
    have hxW : 0 < x + ∑ ω ∈ A, w ω := by linarith
    rw [iteratedDeriv_mul_log_add k hW hx, ← integral_pow_mul_exp_neg_Ioi k hxW,
      integral_const_mul]
    ring
  have hint_sum : (∑ A ∈ S.powerset, ∫ s in Set.Ioi (0 : ℝ),
      (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s))) =
      ∫ s in Set.Ioi (0 : ℝ), ∑ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s)) := by
    have hgen : ∀ F : Finset (Finset Ω), F ⊆ S.powerset →
        (∑ A ∈ F, ∫ s in Set.Ioi (0 : ℝ),
          (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s))) =
        ∫ s in Set.Ioi (0 : ℝ), ∑ A ∈ F,
          (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s)) := by
      classical
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp
      | @insert A F ha ih =>
        intro hsub
        have hint : ∀ B ∈ S.powerset, IntegrableOn (fun s : ℝ ↦ (-1 : ℝ) ^ (S.card - B.card) *
            (s ^ k * Real.exp (-(x + ∑ ω ∈ B, w ω) * s))) (Set.Ioi 0) := by
          intro B hB
          have hW : 0 ≤ ∑ ω ∈ B, w ω :=
            sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hB hω)).le
          exact (integrableOn_pow_mul_exp_neg_Ioi k (by linarith)).const_mul _
        have hintA := hint A (hsub (mem_insert_self A F))
        have hintF :=
          integrableOn_finset_sum' (s := F) fun B hB ↦ hint B (hsub (mem_insert_of_mem hB))
        rw [sum_insert ha, ih fun B hB ↦ hsub (mem_insert_of_mem hB), ← integral_add hintA hintF]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [sum_insert ha]
    exact hgen S.powerset (Subset.refl _)
  rw [sum_congr rfl hterm, ← mul_sum, hint_sum]
  have hcongr : (∫ s in Set.Ioi (0 : ℝ), ∑ A ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s))) =
      (-1 : ℝ) ^ S.card * ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S (k + 2) x s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hfactor : (∑ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * (s ^ k * Real.exp (-(x + ∑ ω ∈ A, w ω) * s))) =
        (s ^ k * Real.exp (-x * s)) *
          ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * Real.exp (-(∑ ω ∈ A, w ω) * s) := by
      rw [mul_sum]
      refine sum_congr rfl fun A _ ↦ ?_
      have hexp : Real.exp (-(x + ∑ ω ∈ A, w ω) * s) =
          Real.exp (-x * s) * Real.exp (-(∑ ω ∈ A, w ω) * s) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [hfactor, sum_powerset_exp_neg_mul]
    unfold laplaceKernel
    have hcast : ((k + 2 : ℕ) : ℝ) - 2 = (k : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast]
    ring
  rw [hcongr, ← mul_assoc, ← pow_add, add_comm (k + 2)]

private lemma iteratedDeriv_shiftedAltLogSum_one {Ω : Type*} (w : Ω → ℝ) {S : Finset Ω}
    (hS : 1 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 1 (shiftedAltLogSum w S) x =
      (-1 : ℝ) ^ (S.card + 1) * ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s := by
  obtain ⟨ω₁, hω₁⟩ := card_pos.mp (by omega : 0 < S.card)
  let L : ℝ → ℝ := fun t ↦
    ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * Real.log (t + ∑ ω ∈ A, w ω)
  let R : ℝ → ℝ := fun t ↦
    (-1 : ℝ) ^ (S.card + 1) * ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 t s
  have hderiv_shifted : ∀ y : ℝ, 0 < y → HasDerivAt (shiftedAltLogSum w S) (L y) y := by
    intro y hy
    have h1 : HasDerivAt (shiftedAltLogSum w S)
        (∑ A ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - A.card) * (Real.log (y + ∑ ω ∈ A, w ω) + 1)) y := by
      have hgen : ∀ F : Finset (Finset Ω), F ⊆ S.powerset →
          HasDerivAt (fun t : ℝ ↦ ∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) *
            ((t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω)))
            (∑ A ∈ F,
              (-1 : ℝ) ^ (S.card - A.card) * (Real.log (y + ∑ ω ∈ A, w ω) + 1)) y := by
        classical
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simpa using hasDerivAt_const y (0 : ℝ)
        | @insert A F ha ih =>
          intro hsub
          have hA := hsub (mem_insert_self A F)
          have hW : 0 ≤ ∑ ω ∈ A, w ω :=
            sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
          have hyW : 0 < y + ∑ ω ∈ A, w ω := by linarith
          have ha' : HasDerivAt (fun t : ℝ ↦ t + ∑ ω ∈ A, w ω) 1 y :=
            (hasDerivAt_id y).add_const _
          have hdA : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ (S.card - A.card) *
              ((t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω)))
              ((-1 : ℝ) ^ (S.card - A.card) * (Real.log (y + ∑ ω ∈ A, w ω) + 1)) y := by
            convert (ha'.mul (ha'.log hyW.ne')).const_mul ((-1 : ℝ) ^ (S.card - A.card)) using 1
            field_simp [hyW.ne']
          rw [shiftedAltLogSum_insert_fun w S A ha, sum_insert ha]
          exact hdA.add (ih fun B hB ↦ hsub (mem_insert_of_mem hB))
      exact hgen S.powerset (Subset.refl _)
    convert h1 using 1
    dsimp [L]
    symm
    have hsplit : ∀ A ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - A.card) * (Real.log (y + ∑ ω ∈ A, w ω) + 1) =
          (-1 : ℝ) ^ (S.card - A.card) * Real.log (y + ∑ ω ∈ A, w ω) +
            (-1 : ℝ) ^ (S.card - A.card) := fun A _ ↦ by ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_powerset_neg_one_pow hS, add_zero]
  have hderiv_L : ∀ y : ℝ, 0 < y →
      HasDerivAt L (iteratedDeriv 2 (shiftedAltLogSum w S) y) y := by
    intro y hy
    have hL : HasDerivAt L
        (∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * (1 / (y + ∑ ω ∈ A, w ω))) y := by
      have hgen : ∀ F : Finset (Finset Ω), F ⊆ S.powerset →
          HasDerivAt (fun t : ℝ ↦ ∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) *
            Real.log (t + ∑ ω ∈ A, w ω))
            (∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) * (1 / (y + ∑ ω ∈ A, w ω))) y := by
        classical
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simpa using hasDerivAt_const y (0 : ℝ)
        | @insert A F ha ih =>
          intro hsub
          have hA := hsub (mem_insert_self A F)
          have hW : 0 ≤ ∑ ω ∈ A, w ω :=
            sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
          have hyW : 0 < y + ∑ ω ∈ A, w ω := by linarith
          have hb := ((hasDerivAt_id y).add_const (∑ ω ∈ A, w ω)).log hyW.ne'
          have hfun : (fun t : ℝ ↦ ∑ B ∈ insert A F, (-1 : ℝ) ^ (S.card - B.card) *
              Real.log (t + ∑ ω ∈ B, w ω)) =
              (fun t : ℝ ↦ (-1 : ℝ) ^ (S.card - A.card) * Real.log (t + ∑ ω ∈ A, w ω)) +
              (fun t : ℝ ↦
                ∑ B ∈ F, (-1 : ℝ) ^ (S.card - B.card) * Real.log (t + ∑ ω ∈ B, w ω)) := by
            ext t; simp [sum_insert ha]
          rw [hfun, sum_insert ha]
          exact (hb.const_mul _).add (ih fun B hB ↦ hsub (mem_insert_of_mem hB))
      exact hgen S.powerset (Subset.refl _)
    convert hL using 1
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 1 (shiftedAltLogSum w S) =ᶠ[𝓝 y] L :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun z hz ↦ by
        rw [iteratedDeriv_one]; exact (hderiv_shifted z hz).deriv
    rw [heq.deriv_eq]
    exact hL.deriv
  have hderiv_R : ∀ y : ℝ, 0 < y →
      HasDerivAt R (iteratedDeriv 2 (shiftedAltLogSum w S) y) y := by
    intro y hy
    have hhalf : 0 < y / 2 := half_pos hy
    have hs_nhds : Set.Ioo (y / 2) (y + 1) ∈ 𝓝 y :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
      (F := fun t s ↦ laplaceKernel w S 1 t s)
      (F' := fun t s ↦ -laplaceKernel w S 2 t s)
      (bound := fun s ↦ max 1 (w ω₁) * (s ^ 1 * Real.exp (-(y / 2) * s)))
      hs_nhds
      (Filter.eventually_of_mem hs_nhds fun t ht ↦
        (integrableOn_laplaceKernel hS hw (by omega) (by linarith [ht.1])).aestronglyMeasurable)
      (integrableOn_laplaceKernel hS hw (by omega) hy)
      (integrableOn_laplaceKernel hS hw (by omega) hy).neg.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
        rw [norm_neg, Real.norm_eq_abs]
        exact laplaceKernel_le_bound hw hω₁ (by omega) ht.1.le hs)
      ((integrableOn_pow_mul_exp_neg_Ioi 1 hhalf).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t _
        unfold laplaceKernel
        have hpow1 : s ^ (((1 : ℕ) : ℝ) - 2) = s⁻¹ := by norm_num [Real.rpow_neg_one]
        have hpow2 : s ^ (((2 : ℕ) : ℝ) - 2) = 1 := by norm_num
        rw [hpow1, hpow2]
        have hd : HasDerivAt (fun u : ℝ ↦ s⁻¹ * Real.exp (-u * s) *
            ∏ ω ∈ S, (1 - Real.exp (-w ω * s)))
            (s⁻¹ * (Real.exp (-t * s) * (-s)) * ∏ ω ∈ S, (1 - Real.exp (-w ω * s))) t := by
          have hlin : HasDerivAt (fun u : ℝ ↦ -u * s) (-s) t := by
            simpa using ((hasDerivAt_id t).neg.mul_const s)
          exact (hlin.exp.const_mul s⁻¹).mul_const _
        convert hd using 1
        field_simp [hs.ne'])
    have hR_deriv := hdom.2.const_mul ((-1 : ℝ) ^ (S.card + 1))
    convert hR_deriv using 1
    rw [integral_neg, iteratedDeriv_shiftedAltLogSum_ge_two w hw 0 hy, pow_succ]
    ring
  have hconst : ∀ y : ℝ, 0 < y → L y - R y = L x - R x := by
    have hd0 : ∀ y ∈ Set.Ioi (0 : ℝ), deriv (fun t ↦ L t - R t) y = 0 := fun y hy ↦ by
      have hd := (hderiv_L y hy).sub (hderiv_R y hy)
      change deriv (L - R) y = 0
      rw [hd.deriv, sub_self]
    have hdiff_on : DifferentiableOn ℝ (fun t ↦ L t - R t) (Set.Ioi 0) :=
      fun y hy ↦ ((hderiv_L y hy).sub (hderiv_R y hy)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun t ↦ L t - R t) (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff_on.continuousOn
        (hdiff_on.mono interior_subset) fun y hy ↦ by rw [interior_Ioi] at hy; rw [hd0 y hy]
    have hanti : AntitoneOn (fun t ↦ L t - R t) (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff_on.continuousOn
        (hdiff_on.mono interior_subset) fun y hy ↦ by rw [interior_Ioi] at hy; rw [hd0 y hy]
    intro y hy
    rcases le_total y x with hyx | hxy
    · exact le_antisymm (hmono hy hx hyx) (hanti hy hx hyx)
    · exact le_antisymm (hanti hx hy hxy) (hmono hx hy hxy)
  have ht_L : Tendsto L atTop (𝓝 0) := by
    have hev : ∀ᶠ y : ℝ in atTop, L y =
        ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * Real.log (1 + (∑ ω ∈ A, w ω) / y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp [L]
      have hsplit : ∀ A ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - A.card) * Real.log (y + ∑ ω ∈ A, w ω) =
            (-1 : ℝ) ^ (S.card - A.card) * Real.log y +
              (-1 : ℝ) ^ (S.card - A.card) * Real.log (1 + (∑ ω ∈ A, w ω) / y) := by
        intro A hA
        have hW : 0 ≤ ∑ ω ∈ A, w ω :=
          sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
        have h1W : 0 < 1 + (∑ ω ∈ A, w ω) / y := by positivity
        have hprod : y + ∑ ω ∈ A, w ω = y * (1 + (∑ ω ∈ A, w ω) / y) := by field_simp [hy.ne']
        rw [hprod, Real.log_mul hy.ne' h1W.ne']
        ring
      rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, sum_powerset_neg_one_pow hS, zero_mul,
        zero_add]
    have hlim := tendsto_finset_sum' (s := S.powerset) (b := fun _ ↦ (0 : ℝ)) fun A _ ↦ by
      have hdiv : Tendsto (fun y : ℝ ↦ (∑ ω ∈ A, w ω) / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hcont : ContinuousAt (fun h : ℝ ↦ Real.log (1 + h)) 0 :=
        (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
      have hterm0 : Tendsto (fun y : ℝ ↦ Real.log (1 + (∑ ω ∈ A, w ω) / y)) atTop (𝓝 0) :=
        (hcont.tendsto.comp hdiv).trans (by simp)
      simpa using hterm0.const_mul ((-1 : ℝ) ^ (S.card - A.card))
    simp only [sum_const_zero] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have ht_R : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ y : ℝ in atTop, ‖R y‖ ≤ max 1 (w ω₁) * (1 / y) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp [R]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (integral_laplaceKernel_pos hS hw (by omega) hy)]
      have hle : ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 y s ≤
          ∫ s in Set.Ioi (0 : ℝ), max 1 (w ω₁) * (s ^ 0 * Real.exp (-y * s)) := by
        refine setIntegral_mono_on (integrableOn_laplaceKernel hS hw (by omega) hy)
          ((integrableOn_pow_mul_exp_neg_Ioi 0 hy).const_mul _) measurableSet_Ioi fun s hs ↦ ?_
        exact (le_abs_self _).trans (laplaceKernel_le_bound hw hω₁ (by omega) le_rfl hs)
      rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi 0 hy] at hle
      simpa using hle
    have hlim0 : Tendsto (fun y : ℝ ↦ max 1 (w ω₁) * (1 / y)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ (1 : ℝ) / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using h1.const_mul (max 1 (w ω₁))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
  have hlim_diff : Tendsto (fun y ↦ L y - R y) atTop (𝓝 0) := by simpa using ht_L.sub ht_R
  have hLR : L x - R x = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ (hconst y hy).symm))
    hlim_diff
  rw [iteratedDeriv_one, (hderiv_shifted x hx).deriv, sub_eq_zero.mp hLR]

private lemma iteratedDeriv_shiftedAltLogSum {Ω : Type*} (w : Ω → ℝ) {S : Finset Ω}
    (hS : 1 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (shiftedAltLogSum w S) x =
      (-1 : ℝ) ^ (S.card + m) * ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S m x s := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact iteratedDeriv_shiftedAltLogSum_one w hS hw hx
    | succ j => exact iteratedDeriv_shiftedAltLogSum_ge_two w hw j hx

private lemma sign_shiftedAltLogSum_pos {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hS : 2 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) {c : ℝ} (hc : 0 ≤ c) :
    0 < (-1 : ℝ) ^ S.card * shiftedAltLogSum w S c := by
  let G : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ S.card * shiftedAltLogSum w S x
  have hcont : ContinuousOn G (Set.Ici 0) :=
    (continuous_const.mul (continuous_finset_sum' fun A _ ↦ continuous_const.mul
      (Real.continuous_mul_log.comp (continuous_id.add continuous_const)))).continuousOn
  have hanti : StrictAntiOn G (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hdiffS : DifferentiableAt ℝ (shiftedAltLogSum w S) x := by
      have hgen : ∀ F : Finset (Finset Ω), F ⊆ S.powerset →
          DifferentiableAt ℝ (fun t : ℝ ↦ ∑ A ∈ F, (-1 : ℝ) ^ (S.card - A.card) *
            ((t + ∑ ω ∈ A, w ω) * Real.log (t + ∑ ω ∈ A, w ω))) x := by
        classical
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | @insert A F ha ih =>
          intro hsub
          have hA := hsub (mem_insert_self A F)
          have hW : 0 ≤ ∑ ω ∈ A, w ω :=
            sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
          have hxW : 0 < x + ∑ ω ∈ A, w ω := by linarith
          have ha' : DifferentiableAt ℝ (fun t : ℝ ↦ t + ∑ ω ∈ A, w ω) x :=
            differentiableAt_id.add_const _
          rw [shiftedAltLogSum_insert_fun w S A ha]
          exact ((ha'.mul (ha'.log hxW.ne')).const_mul _).add
            (ih fun B hB ↦ hsub (mem_insert_of_mem hB))
      exact hgen S.powerset (Subset.refl _)
    have hd : deriv G x = (-1 : ℝ) ^ S.card * iteratedDeriv 1 (shiftedAltLogSum w S) x := by
      rw [iteratedDeriv_one]
      exact deriv_const_mul _ hdiffS
    rw [hd, iteratedDeriv_shiftedAltLogSum w (by omega : 1 ≤ S.card) hw le_rfl hx0,
      ← mul_assoc, pow_succ]
    have hint := integral_laplaceKernel_pos (by omega : 1 ≤ S.card) hw le_rfl hx0
    have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hprod : (-1 : ℝ) ^ S.card * ((-1 : ℝ) ^ S.card * -1) *
        ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s =
        -(∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s) := by
      calc (-1 : ℝ) ^ S.card * ((-1 : ℝ) ^ S.card * -1) *
              ∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s
          = ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) *
              (-(∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s)) := by ring
        _ = -(∫ s in Set.Ioi (0 : ℝ), laplaceKernel w S 1 x s) := by rw [hsq, one_mul]
    rw [hprod]
    exact neg_lt_zero.mpr hint
  have ht : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_shiftedAltLogSum_atTop w hS).const_mul ((-1 : ℝ) ^ S.card)
  have hpos_of_pos : ∀ y : ℝ, 0 < y → 0 < G y := by
    intro y hy
    have hlt1 : G (y + 1) < G y := hanti (Set.mem_Ici.mpr hy.le)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hlim_le : 0 ≤ G (y + 1) :=
      le_of_tendsto ht (by
        filter_upwards [eventually_ge_atTop (y + 1)] with z hz
        exact hanti.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hz)
    linarith
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · exact lt_trans (hpos_of_pos 1 zero_lt_one)
      (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one)
  · exact hpos_of_pos c hcpos

end LaplaceRepresentation

section MainTheorems

/-- Strict alternating sign $(-1)^{|S|}\mu_w(S) > 0$ for every atom $|S| \ge 2$ with strictly
positive weights on $S$ (`\label{THEOREM_AlternatingDerivatives}`, $m = 0$). -/
theorem interiorLoss_pos {Ω : Type*} {w : Ω → ℝ} {S : Finset Ω}
    (hS : 2 ≤ S.card) (hw : ∀ ω ∈ S, 0 < w ω) :
    0 < ((-1 : ℝ) ^ S.card) * interiorLoss w S := by
  rw [← shiftedAltLogSum_zero]
  exact sign_shiftedAltLogSum_pos hS hw le_rfl

/-- Strict alternating sign $(-1)^{|S|}\mu_w(\langle S \rangle_U) > 0$ of a principal ideal
generated by an atom $S \subseteq U$ with $|S| \ge 2$, positive weights on $S$, and nonnegative
weights on $U \setminus S$. -/
theorem atomSetMeasure_principalIdeal_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {w : Ω → ℝ}
    {U S : Finset Ω} (hSU : S ⊆ U) (hS : 2 ≤ S.card)
    (hwS : ∀ ω ∈ S, 0 < w ω) (hwU : ∀ ω ∈ U \ S, 0 ≤ w ω) :
    0 < ((-1 : ℝ) ^ S.card) * atomSetMeasure w (principalIdeal U S) := by
  rw [atomSetMeasure_principalIdeal_eq w hSU hS]
  set c : ℝ := ∑ ω ∈ U \ S, w ω
  have hc : 0 ≤ c := sum_nonneg hwU
  have heq : (∑ A ∈ S.powerset, ((-1 : ℝ) ^ (S.card - A.card)) * subsetSelfLog w (A ∪ (U \ S))) =
      shiftedAltLogSum w S c := by
    refine sum_congr rfl fun A hA ↦ ?_
    have hdisj : Disjoint A (U \ S) := disjoint_sdiff.mono_left (mem_powerset.mp hA)
    simp only [subsetSelfLog_def, sum_union hdisj, c]
    rw [add_comm (∑ ω ∈ A, w ω) c]
  rw [heq]
  exact sign_shiftedAltLogSum_pos hS hwS hc

/-- Nonnegativity $(-1)^{|S|}\mu_w(\langle S \rangle_U) \ge 0$ of a principal ideal for all
nonnegative weights on $U$. -/
theorem atomSetMeasure_principalIdeal_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {w : Ω → ℝ}
    {U S : Finset Ω} (hSU : S ⊆ U) (hS : 2 ≤ S.card) (hw : ∀ ω ∈ U, 0 ≤ w ω) :
    0 ≤ ((-1 : ℝ) ^ S.card) * atomSetMeasure w (principalIdeal U S) := by
  let f : ℝ → ℝ := fun ε ↦ ((-1 : ℝ) ^ S.card) *
    atomSetMeasure (fun ω ↦ w ω + ε) (principalIdeal U S)
  have hcont : Continuous f := by
    dsimp [f]
    simp only [atomSetMeasure_def, interiorLoss_def, subsetSelfLog_def]
    refine continuous_const.mul (continuous_finset_sum' fun T _ ↦
      continuous_finset_sum' fun B _ ↦ continuous_const.mul ?_)
    have hsum : Continuous (fun ε : ℝ ↦ ∑ ω ∈ B, (w ω + ε)) :=
      continuous_finset_sum' fun _ _ ↦ continuous_const.add continuous_id
    exact Real.continuous_mul_log.comp hsum
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hcont.continuousWithinAt.tendsto
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ f ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := Set.mem_Ioi.mp hε
    refine (atomSetMeasure_principalIdeal_pos hSU hS
      (fun ω hω ↦ by linarith [hw ω (hSU hω)])
      (fun ω hω ↦ by linarith [hw ω (mem_sdiff.mp hω).1])).le
  have h0 : 0 ≤ f 0 := ge_of_tendsto ht hpos
  simpa [f] using h0

/-- Strict alternating derivative sign
$(-1)^{m + |S| - 1} \frac{\partial^m}{\partial x^m} \mu(x, p_2, \dots, p_n) > 0$
for all $m \ge 1$ and $x > 0$ (`\label{THEOREM_AlternatingDerivatives}`, repaired). -/
theorem interiorLoss_iteratedDeriv_sign {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ}
    {S : Finset Ω} (hS : 2 ≤ S.card) {ω₀ : Ω} (hω₀ : ω₀ ∈ S)
    (hw : ∀ ω ∈ S.erase ω₀, 0 < w ω) {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    0 < ((-1 : ℝ) ^ (m + S.card - 1)) *
      iteratedDeriv m (fun t ↦ interiorLoss (Function.update w ω₀ t) S) x := by
  have herase_card : 1 ≤ (S.erase ω₀).card := by rw [card_erase_of_mem hω₀]; omega
  have hfun : (fun t : ℝ ↦ interiorLoss (Function.update w ω₀ t) S) =
      (fun _ : ℝ ↦ -interiorLoss w (S.erase ω₀)) + shiftedAltLogSum w (S.erase ω₀) := by
    ext t
    exact interiorLoss_update_mem w hω₀ t
  have hcont_const : ContDiffAt ℝ m (fun _ : ℝ ↦ -interiorLoss w (S.erase ω₀)) x :=
    contDiffAt_const
  have hcont_shift : ContDiffAt ℝ m (shiftedAltLogSum w (S.erase ω₀)) x := by
    refine ContDiffAt.sum fun A hA ↦ ?_
    have hW : 0 ≤ ∑ ω ∈ A, w ω := sum_nonneg fun ω hω ↦ (hw ω (mem_powerset.mp hA hω)).le
    have hxW : 0 < x + ∑ ω ∈ A, w ω := by linarith
    have ha : ContDiffAt ℝ m (fun t : ℝ ↦ t + ∑ ω ∈ A, w ω) x := contDiffAt_id.add contDiffAt_const
    exact contDiffAt_const.mul (ha.mul (ha.log hxW.ne'))
  rw [hfun, iteratedDeriv_add hcont_const hcont_shift, iteratedDeriv_const,
    ite_eq_right_iff.mpr (by omega), zero_add,
    iteratedDeriv_shiftedAltLogSum w herase_card hw hm hx]
  have hexp : (S.erase ω₀).card + m = m + S.card - 1 := by rw [card_erase_of_mem hω₀]; omega
  rw [hexp, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
  exact integral_laplaceKernel_pos herase_card hw hm hx

/-- Asymptotic limit $\lim_{x \to \infty} \mu(p_1, \dots, p_{n-1}, x) = -\mu(p_1, \dots,
p_{n-1})$. -/
theorem tendsto_interiorLoss_atTop {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ)
    {S : Finset Ω} (hS : 2 ≤ S.card) {ω₀ : Ω} (hω₀ : ω₀ ∉ S) :
    Tendsto (fun x : ℝ ↦ interiorLoss (Function.update w ω₀ x) (insert ω₀ S))
      atTop (𝓝 (-interiorLoss w S)) := by
  have heq : (fun x : ℝ ↦ interiorLoss (Function.update w ω₀ x) (insert ω₀ S)) =
      fun x : ℝ ↦ -interiorLoss w S + shiftedAltLogSum w S x := by
    ext x
    exact interiorLoss_update_insert w hω₀ x
  rw [heq]
  simpa using tendsto_const_nhds.add (tendsto_shiftedAltLogSum_atTop w hS)

/-- Magnitude limit $\lim_{x \to \infty} |\mu(p_1, \dots, p_{n-1}, x)| = |\mu(p_1, \dots,
p_{n-1})|$. -/
theorem tendsto_abs_interiorLoss_atTop {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ)
    {S : Finset Ω} (hS : 2 ≤ S.card) {ω₀ : Ω} (hω₀ : ω₀ ∉ S) :
    Tendsto (fun x : ℝ ↦ |interiorLoss (Function.update w ω₀ x) (insert ω₀ S)|)
      atTop (𝓝 |interiorLoss w S|) := by
  simpa [abs_neg] using (tendsto_interiorLoss_atTop w hS hω₀).abs

/-- Strict magnitude decrease $|\mu(p_1, \dots, p_{n-1}, \tau)| < |\mu(p_1, \dots, p_{n-1})|$ for
$|S| \ge 2$ ($n \ge 3$ outcomes in $\mathrm{insert}\,\omega_0\,S$) and $\tau \ge 0$. -/
theorem abs_interiorLoss_insert_lt {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ}
    {S : Finset Ω} (hS : 2 ≤ S.card) {ω₀ : Ω} (hω₀ : ω₀ ∉ S)
    (hw : ∀ ω ∈ S, 0 < w ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    |interiorLoss (Function.update w ω₀ τ) (insert ω₀ S)| < |interiorLoss w S| := by
  let S' := insert ω₀ S
  have hS'_card : S'.card = S.card + 1 := card_insert_of_notMem hω₀
  have hS'_ge : 2 ≤ S'.card := by omega
  have hnonneg : 0 ≤ (-1 : ℝ) ^ S'.card * interiorLoss (Function.update w ω₀ τ) S' := by
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · rw [interiorLoss_eq_zero_of_mem_eq_zero hS'_ge (mem_insert_self ω₀ S)
        (Function.update_self ω₀ 0 w), mul_zero]
    · refine (interiorLoss_pos hS'_ge fun ω hω ↦ ?_).le
      rcases mem_insert.mp hω with rfl | hωS
      · simpa using hτpos
      · rw [Function.update_of_ne (by rintro rfl; exact hω₀ hωS)]
        exact hw ω hωS
  have hdecomp : (-1 : ℝ) ^ S'.card * interiorLoss (Function.update w ω₀ τ) S' =
      (-1 : ℝ) ^ S.card * interiorLoss w S - (-1 : ℝ) ^ S.card * shiftedAltLogSum w S τ := by
    dsimp [S']
    rw [interiorLoss_update_insert w hω₀ τ, hS'_card, pow_succ]
    ring
  have hshift_pos : 0 < (-1 : ℝ) ^ S.card * shiftedAltLogSum w S τ :=
    sign_shiftedAltLogSum_pos hS hw hτ
  have hbase_pos : 0 < (-1 : ℝ) ^ S.card * interiorLoss w S := interiorLoss_pos hS hw
  have habs_lhs : |interiorLoss (Function.update w ω₀ τ) S'| =
      (-1 : ℝ) ^ S'.card * interiorLoss (Function.update w ω₀ τ) S' := by
    rw [← abs_of_nonneg hnonneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have habs_rhs : |interiorLoss w S| = (-1 : ℝ) ^ S.card * interiorLoss w S := by
    rw [← abs_of_pos hbase_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  dsimp [S'] at habs_lhs hdecomp
  linarith

end MainTheorems

end

end

end Papers.arxiv_2409_04845
