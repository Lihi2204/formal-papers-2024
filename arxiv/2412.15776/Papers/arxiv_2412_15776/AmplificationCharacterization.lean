module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Gabriel González, Praful
   Gagrani, "Identifying Self-Amplifying Hypergraph Structures through Mathematical
   Optimization", arXiv:2412.15776 (v2), https://arxiv.org/abs/2412.15776. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15776.Defs

import Mathlib.Basic.ENNReal.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Characterizing Self-Amplifying Subhypergraphs via the Maximal Amplification Factor

This module formalizes Section 2 of Blanco, González, and Gagrani, *Identifying Self-Amplifying
Hypergraph Structures through Mathematical Optimization* (`arXiv:2412.15776v2`), on the
canonical carrier `MultiDirectedHypergraph V A` under standard Lean axioms.

## Main declarations

- `maxAmpFactor_le_card_mul_sup_outMult`, `maxAmpFactor_pos_and_lt_top_of_isSelfSufficient`:
  quantitative upper bound and $0 < \alpha(\mathcal{H}', M) < \infty$ under self-sufficiency.
- `one_lt_nodeAmpRatio_iff`, `one_lt_ampFactor_iff`, `isNetPosRealizable_iff_one_lt_maxAmpFactor`:
  net-positive realizability on nonempty $M$ holds iff $1 < \alpha(\mathcal{H}', M)$.
- `exists_counterexample_lemma_autonomous_entity`,
  `exists_counterexample_arcSelfSufficient_zero_tgt`,
  `exists_counterexample_arcSelfSufficient_zero_src` and sharp converse conditions
  `isEntitySelfSufficient_of_exists_pos_inFlow_outFlow`,
  `isEntitySelfSufficient_of_pos_maxAmpFactor_and_inMult`,
  `isEntitySelfSufficient_singleton_of_pos_and_lt_top`,
  `isArcSelfSufficient_of_lt_top_of_forall_outMult_pos`,
  `isSelfSufficient_singleton_of_pos_and_lt_top`.
- `one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying`,
  `isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor`,
  `isSelfAmplifying_iff_one_lt_maxAmpFactor`: characterization of self-amplifying subhypergraphs
  via $1 < \alpha(\mathcal{H}', M) < \infty$.
- `maxAmpFactor_cycleWitness_univ`, `not_isSelfAmplifying_cycleWitness_univ`,
  `isSelfAmplifying_cycleWitness_pair`: MAF analysis of `MultiDirectedHypergraph.cycleWitness`.

## Source correspondence

- `arXiv:2412.15776v2`, Section 2: Figure 1, Lemma 1, Lemma 2, Lemma 3, and Theorem 4 (sharing
  the `[theorem]` counter with Lemmas 1–3). See `README.md` (`Formalization Notes`) for details on
  the Figure 1 running example and the $|M| \ge 2$ counterexamples to Lemma 3.
-/

public section

open scoped ENNReal Finset Matrix

namespace Papers.arxiv_2412_15776

section BoundsAndRealizability

variable {V A : Type*}

/-- Entity self-sufficiency on nonempty `M` guarantees `0 < maxAmpFactor H' M`. -/
theorem maxAmpFactor_pos_of_isEntitySelfSufficient {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) (hent : IsEntitySelfSufficient H' M) : 0 < maxAmpFactor H' M := by
  have hunit := unit_mem_posIntensitySet H'
  obtain ⟨hpos, heq⟩ := hent.ampFactorReal_pos hM hunit
  exact lt_of_lt_of_le (heq ▸ ENNReal.ofReal_pos.mpr hpos) (le_maxAmpFactor hunit)

/-- Combinatorial upper bound on `maxAmpFactor H' M` under hyperarc self-sufficiency. -/
theorem maxAmpFactor_le_card_mul_sup_outMult {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) (harc : IsArcSelfSufficient H' M) :
    maxAmpFactor H' M ≤
      (M.card : ℝ≥0∞) * ((M.sup fun v ↦ H'.arcs.sup fun a ↦ H'.outMult v a : ℕ) : ℝ≥0∞) := by
  rw [maxAmpFactor_def]; refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
  rw [mem_posIntensitySet_iff] at hx
  by_cases hne : H'.arcs.Nonempty
  · let Tmax : ℕ := M.sup fun v ↦ H'.arcs.sup fun a ↦ H'.outMult v a
    let S : ℝ := ∑ a ∈ H'.arcs, x a
    have hS_pos : 0 < S := Finset.sum_pos hx hne
    have hM_pos : (0 : ℝ) < M.card := Nat.cast_pos.mpr hM.card_pos
    have hsum_in : S ≤ ∑ v ∈ M, H'.inFlow x v := by
      have hswap : ∑ v ∈ M, H'.inFlow x v =
          ∑ a ∈ H'.arcs, (∑ v ∈ M, (H'.inMult v a : ℝ)) * x a := by
        simp only [H'.inFlow_def, Finset.sum_mul]; exact Finset.sum_comm
      rw [hswap]; refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨v', hv', hmult⟩ := ((isArcSelfSufficient_iff.mp harc) a ha).2
      have h1 : (1 : ℝ) ≤ (H'.inMult v' a : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmult.ne'
      have hone := h1.trans (Finset.single_le_sum (f := fun v ↦ (H'.inMult v a : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hv')
      simpa using mul_le_mul_of_nonneg_right hone (hx a ha).le
    obtain ⟨v₀, hv₀, hin_lb⟩ : ∃ v₀ ∈ M, S / (M.card : ℝ) ≤ H'.inFlow x v₀ := by
      by_contra! hlt; have hsum_lt := Finset.sum_lt_sum_of_nonempty hM hlt
      have hc : ∑ _v ∈ M, S / (M.card : ℝ) = S := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hM_pos.ne']
      linarith
    have hdiv_pos : 0 < S / (M.card : ℝ) := div_pos hS_pos hM_pos
    have hin_pos : 0 < H'.inFlow x v₀ := lt_of_lt_of_le hdiv_pos hin_lb
    have hout_ub : H'.outFlow x v₀ ≤ (Tmax : ℝ) * S := by
      rw [H'.outFlow_def, Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
      have hle_sup : H'.outMult v₀ a ≤ Tmax := (Finset.le_sup ha).trans
        (Finset.le_sup (f := fun v ↦ H'.arcs.sup fun b ↦ H'.outMult v b) hv₀)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_sup) (hx a ha).le
    have hratio_le : H'.outFlow x v₀ / H'.inFlow x v₀ ≤ (M.card : ℝ) * (Tmax : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hout_ub hin_pos.le
      have h2 := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg Tmax) hS_pos.le)
        hdiv_pos hin_lb
      have h3 : ((Tmax : ℝ) * S) / (S / (M.card : ℝ)) = (M.card : ℝ) * (Tmax : ℝ) := by
        field_simp [hS_pos.ne', hM_pos.ne']
      linarith
    rw [ampFactor_apply]; refine (Finset.inf_le hv₀).trans ?_
    rw [nodeAmpRatio_apply, ← ENNReal.ofReal_div_of_pos hin_pos]
    refine (ENNReal.ofReal_le_ofReal hratio_le).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; obtain ⟨v₀, hv₀⟩ := hM; rw [ampFactor_apply]
    exact (Finset.inf_le hv₀).trans (by simp [nodeAmpRatio_apply, H'.outFlow_def, hne])

/-- Self-sufficiency on a nonempty node subset `M` implies `0 < maxAmpFactor H' M < ⊤`. -/
theorem maxAmpFactor_pos_and_lt_top_of_isSelfSufficient {H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) (hss : IsSelfSufficient H' M) :
    0 < maxAmpFactor H' M ∧ maxAmpFactor H' M < ⊤ :=
  ⟨maxAmpFactor_pos_of_isEntitySelfSufficient hM hss.entitySelfSufficient,
    lt_of_le_of_lt (maxAmpFactor_le_card_mul_sup_outMult hM hss.arcSelfSufficient)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))⟩

/-- Under nonnegative arc intensities on `H'.arcs`, `1 < nodeAmpRatio H' x v` holds iff
`0 < H'.netFlow x v`. -/
theorem one_lt_nodeAmpRatio_iff {H' : MultiDirectedHypergraph V A} {x : A → ℝ}
    (hx : ∀ a ∈ H'.arcs, 0 ≤ x a) {v : V} :
    1 < nodeAmpRatio H' x v ↔ 0 < H'.netFlow x v := by
  have hin_nn : 0 ≤ H'.inFlow x v := H'.inFlow_nonneg hx v
  have hout_nn : 0 ≤ H'.outFlow x v := H'.outFlow_nonneg hx v
  rw [nodeAmpRatio_apply, H'.netFlow_eq_outFlow_sub_inFlow, sub_pos]
  rcases hin_nn.eq_or_lt with hin_zero | hin_pos
  · rw [← hin_zero, ENNReal.ofReal_zero]
    rcases hout_nn.eq_or_lt with hout_zero | hout_pos
    · simp [← hout_zero]
    · rw [ENNReal.div_zero (ENNReal.ofReal_pos.mpr hout_pos).ne']
      exact ⟨fun _ ↦ hout_pos, fun _ ↦ ENNReal.one_lt_top⟩
  · rw [← ENNReal.ofReal_div_of_pos hin_pos, ← ENNReal.ofReal_one]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hdiv_pos : 0 < H'.outFlow x v / H'.inFlow x v := by
        by_contra hle; push Not at hle; rw [ENNReal.ofReal_of_nonpos hle] at hlt; simp at hlt
      exact (one_lt_div hin_pos).mp ((ENNReal.ofReal_lt_ofReal_iff hdiv_pos).mp hlt)
    · have hdiv_gt := (one_lt_div hin_pos).mpr hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hdiv_gt)).mpr hdiv_gt

/-- On nonempty `M` under nonnegative intensities on `H'.arcs`, `1 < ampFactor H' M x` holds iff
every `v ∈ M` has strictly positive net flow. -/
theorem one_lt_ampFactor_iff {H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hM : M.Nonempty) {x : A → ℝ} (hx : ∀ a ∈ H'.arcs, 0 ≤ x a) :
    1 < ampFactor H' M x ↔ ∀ v ∈ M, 0 < H'.netFlow x v := by
  rw [ampFactor_apply]
  refine ⟨fun hlt v hv ↦
    (one_lt_nodeAmpRatio_iff hx).mp (lt_of_lt_of_le hlt (Finset.inf_le hv)), fun hall ↦ ?_⟩
  rw [← Finset.inf'_eq_inf hM]
  obtain ⟨v₀, hv₀, heq⟩ := Finset.exists_mem_eq_inf' hM (nodeAmpRatio H' x)
  exact heq ▸ (one_lt_nodeAmpRatio_iff hx).mpr (hall v₀ hv₀)

/-- On any nonempty subset `M`, `IsNetPosRealizable H' M` holds iff `1 < maxAmpFactor H' M`. -/
theorem isNetPosRealizable_iff_one_lt_maxAmpFactor {H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) :
    IsNetPosRealizable H' M ↔ 1 < maxAmpFactor H' M := by
  rw [isNetPosRealizable_iff, maxAmpFactor_def, lt_sSup_iff]
  refine ⟨fun ⟨x, hx, hnet⟩ ↦ ⟨ampFactor H' M x, ⟨x, mem_posIntensitySet_iff.mpr hx, rfl⟩,
    (one_lt_ampFactor_iff hM fun a ha ↦ (hx a ha).le).mpr hnet⟩, ?_⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, hlt⟩; rw [mem_posIntensitySet_iff] at hx
  exact ⟨x, hx, (one_lt_ampFactor_iff hM fun a ha ↦ (hx a ha).le).mp hlt⟩

end BoundsAndRealizability

section ConverseAndRepairs

variable {V A : Type*}

private lemma inMult_eq_count [DecidableEq V] (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.inMult v a = Multiset.count v (H.src a) := by
  rw [MultiDirectedHypergraph.inMult_def, Subsingleton.elim (Classical.decEq V) ‹_›]

private lemma outMult_eq_count [DecidableEq V] (H : MultiDirectedHypergraph V A) (v : V) (a : A) :
    H.outMult v a = Multiset.count v (H.tgt a) := by
  rw [MultiDirectedHypergraph.outMult_def, Subsingleton.elim (Classical.decEq V) ‹_›]

private def mkFullGraph {m n : ℕ} (src tgt : Fin n → Multiset (Fin m))
    (hs : ∀ a, src a ≠ 0) (ht : ∀ a, tgt a ≠ 0) : MultiDirectedHypergraph (Fin m) (Fin n) where
  nodes := Finset.univ; arcs := Finset.univ; src := src; tgt := tgt
  src_ne_zero a _ := hs a; tgt_ne_zero a _ := ht a
  src_subset_nodes _ _ _ _ := Finset.mem_univ _; tgt_subset_nodes _ _ _ _ := Finset.mem_univ _
  src_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))
  tgt_eq_zero_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma inFlow_fin3 {H : MultiDirectedHypergraph (Fin 3) (Fin 3)} (hA : H.arcs = Finset.univ)
    {c₀ c₁ c₂ : ℕ} {v : Fin 3} (h₀ : Multiset.count v (H.src 0) = c₀)
    (h₁ : Multiset.count v (H.src 1) = c₁) (h₂ : Multiset.count v (H.src 2) = c₂)
    (x : Fin 3 → ℝ) : H.inFlow x v = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
  simp only [MultiDirectedHypergraph.inFlow_def, hA, Fin.sum_univ_three, inMult_eq_count,
    h₀, h₁, h₂]

private lemma outFlow_fin3 {H : MultiDirectedHypergraph (Fin 3) (Fin 3)} (hA : H.arcs = Finset.univ)
    {c₀ c₁ c₂ : ℕ} {v : Fin 3} (h₀ : Multiset.count v (H.tgt 0) = c₀)
    (h₁ : Multiset.count v (H.tgt 1) = c₁) (h₂ : Multiset.count v (H.tgt 2) = c₂)
    (x : Fin 3 → ℝ) : H.outFlow x v = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
  simp only [MultiDirectedHypergraph.outFlow_def, hA, Fin.sum_univ_three, outMult_eq_count, h₀, h₁,
    h₂]

private lemma isEntitySelfSufficient_fin3 {H : MultiDirectedHypergraph (Fin 3) (Fin 3)}
    (hA : H.arcs = Finset.univ) {M : Finset (Fin 3)}
    (h : ∀ v ∈ M, (∃ a : Fin 3, 0 < Multiset.count v (H.tgt a)) ∧
      (∃ a' : Fin 3, 0 < Multiset.count v (H.src a'))) : IsEntitySelfSufficient H M := by
  rw [isEntitySelfSufficient_iff]; intro v hv; obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := h v hv
  exact ⟨⟨a, hA ▸ Finset.mem_univ a, by rwa [outMult_eq_count]⟩,
    ⟨a', hA ▸ Finset.mem_univ a', by rwa [inMult_eq_count]⟩⟩

private lemma isArcSelfSufficient_fin3 {H : MultiDirectedHypergraph (Fin 3) (Fin 3)}
    {M : Finset (Fin 3)} (h : ∀ a : Fin 3, (∃ v ∈ M, 0 < Multiset.count v (H.tgt a)) ∧
      (∃ v' ∈ M, 0 < Multiset.count v' (H.src a))) : IsArcSelfSufficient H M := by
  rw [isArcSelfSufficient_iff]; intro a _; obtain ⟨⟨v, hv, ht⟩, ⟨v', hv', hs⟩⟩ := h a
  exact ⟨⟨v, hv, by rwa [outMult_eq_count]⟩, ⟨v', hv', by rwa [inMult_eq_count]⟩⟩

private lemma maxAmpFactor_eq_of_forall {H' : MultiDirectedHypergraph V A} {M : Finset V}
    {c : ℝ≥0∞} (h : ∀ x ∈ posIntensitySet H', ampFactor H' M x = c) :
    maxAmpFactor H' M = c := by
  rw [maxAmpFactor_def]
  exact le_antisymm (sSup_le fun _ ⟨x, hx, he⟩ ↦ he ▸ (h x hx).le)
    ((h _ (unit_mem_posIntensitySet H')).ge.trans
      (le_sSup ⟨fun _ ↦ 1, unit_mem_posIntensitySet H', rfl⟩))

private def entityMaskGraph : MultiDirectedHypergraph (Fin 3) (Fin 1) :=
  mkFullGraph (fun _ ↦ {1}) (fun _ ↦ {0, 1, 1, 2}) (by simp) (by simp)

/-- Concrete 3-node, 1-arc hypergraph (`1 → 0 + 2·1 + 2`) on proper subset `M = {0, 1}`
satisfying `maxAmpFactor H' M = 2` while failing `IsEntitySelfSufficient H' M`. -/
theorem exists_counterexample_lemma_autonomous_entity :
    ∃ (H' : MultiDirectedHypergraph (Fin 3) (Fin 1)) (M : Finset (Fin 3)),
      M.Nonempty ∧ M ⊂ H'.nodes ∧ maxAmpFactor H' M = 2 ∧
        0 < maxAmpFactor H' M ∧ maxAmpFactor H' M < ⊤ ∧ ¬ IsEntitySelfSufficient H' M := by
  have hssub : ({0, 1} : Finset (Fin 3)) ⊂ entityMaskGraph.nodes := by
    change ({0, 1} : Finset (Fin 3)) ⊂ Finset.univ; decide
  have hmaf : maxAmpFactor entityMaskGraph {0, 1} = 2 := by
    refine maxAmpFactor_eq_of_forall fun x hx ↦ ?_
    have hx0 : 0 < x 0 := mem_posIntensitySet_iff.mp hx 0 (Finset.mem_univ 0)
    have hin0 : entityMaskGraph.inFlow x 0 = 0 := by
      simp [MultiDirectedHypergraph.inFlow_def, mkFullGraph, entityMaskGraph, inMult_eq_count]
    have hout0 : entityMaskGraph.outFlow x 0 = x 0 := by
      simp [MultiDirectedHypergraph.outFlow_def, mkFullGraph, entityMaskGraph, outMult_eq_count]
    have hin1 : entityMaskGraph.inFlow x 1 = x 0 := by
      simp [MultiDirectedHypergraph.inFlow_def, mkFullGraph, entityMaskGraph, inMult_eq_count]
    have hout1 : entityMaskGraph.outFlow x 1 = 2 * x 0 := by
      rw [MultiDirectedHypergraph.outFlow_def, show entityMaskGraph.arcs = Finset.univ from rfl,
        Fin.sum_univ_one, outMult_eq_count,
        show Multiset.count 1 (entityMaskGraph.tgt 0) = 2 from rfl]; push_cast; ring
    have hrat0 : nodeAmpRatio entityMaskGraph x 0 = ⊤ := by
      rw [nodeAmpRatio_apply, hin0, hout0, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr hx0).ne']
    have hrat1 : nodeAmpRatio entityMaskGraph x 1 = 2 := by
      rw [nodeAmpRatio_apply, hin1, hout1, ← ENNReal.ofReal_div_of_pos hx0,
        mul_div_cancel_right₀ _ hx0.ne']; norm_num
    rw [ampFactor_apply, Finset.inf_insert, Finset.inf_singleton, hrat0, hrat1, top_inf_eq]
  have hnot_ent : ¬ IsEntitySelfSufficient entityMaskGraph {0, 1} := by
    rw [isEntitySelfSufficient_iff]; intro hent; obtain ⟨a, _, hpos⟩ := (hent 0 (by decide)).2
    fin_cases a; rw [inMult_eq_count] at hpos; exact absurd hpos (by decide)
  exact ⟨entityMaskGraph, {0, 1}, ⟨0, by decide⟩, hssub, hmaf, by rw [hmaf]; norm_num,
    by rw [hmaf]; exact ENNReal.ofNat_lt_top, hnot_ent⟩

private def zeroTgtGraph : MultiDirectedHypergraph (Fin 3) (Fin 3) :=
  mkFullGraph ![{0}, {1}, {0}] ![{0, 0}, {1, 1}, {2}]
    (fun a ↦ by fin_cases a <;> simp) (fun a ↦ by fin_cases a <;> simp)

/-- Concrete 3-node, 3-arc hypergraph (`0 → 2·0`, `1 → 2·1`, `0 → 2`) on proper subset
`M = {0, 1}` that is entity self-sufficient and net-positive realizable with
`maxAmpFactor H' M = 2`, yet violates `IsArcSelfSufficient H' M` because waste hyperarc `2` has no
target in `M`. -/
theorem exists_counterexample_arcSelfSufficient_zero_tgt :
    ∃ (H' : MultiDirectedHypergraph (Fin 3) (Fin 3)) (M : Finset (Fin 3)),
      M.Nonempty ∧ M ⊂ H'.nodes ∧ IsEntitySelfSufficient H' M ∧ IsNetPosRealizable H' M ∧
        maxAmpFactor H' M = 2 ∧ ¬ IsArcSelfSufficient H' M := by
  have hM : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hssub : ({0, 1} : Finset (Fin 3)) ⊂ zeroTgtGraph.nodes := by
    change ({0, 1} : Finset (Fin 3)) ⊂ Finset.univ; decide
  have hflow (x : Fin 3 → ℝ) :
      zeroTgtGraph.inFlow x 0 = x 0 + x 2 ∧ zeroTgtGraph.outFlow x 0 = 2 * x 0 ∧
        zeroTgtGraph.inFlow x 1 = x 1 ∧ zeroTgtGraph.outFlow x 1 = 2 * x 1 :=
    ⟨by rw [inFlow_fin3 rfl (c₀ := 1) (c₁ := 0) (c₂ := 1) rfl rfl rfl]; push_cast; ring,
      by rw [outFlow_fin3 rfl (c₀ := 2) (c₁ := 0) (c₂ := 0) rfl rfl rfl]; push_cast; ring,
      by rw [inFlow_fin3 rfl (c₀ := 0) (c₁ := 1) (c₂ := 0) rfl rfl rfl]; push_cast; ring,
      by rw [outFlow_fin3 rfl (c₀ := 0) (c₁ := 2) (c₂ := 0) rfl rfl rfl]; push_cast; ring⟩
  have hmaf : maxAmpFactor zeroTgtGraph {0, 1} = 2 := by
    apply le_antisymm
    · rw [maxAmpFactor_def]; refine sSup_le fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
      have hx1 : 0 < x 1 := mem_posIntensitySet_iff.mp hx 1 (Finset.mem_univ 1)
      rw [ampFactor_apply]
      refine (Finset.inf_le (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))).trans ?_
      rw [nodeAmpRatio_apply, (hflow x).2.2.1, (hflow x).2.2.2,
        ← ENNReal.ofReal_div_of_pos hx1, mul_div_cancel_right₀ _ hx1.ne']; norm_num
    · by_contra! hlt
      set r := (maxAmpFactor zeroTgtGraph {0, 1}).toReal
      have hr_eq : ENNReal.ofReal r = maxAmpFactor zeroTgtGraph {0, 1} :=
        ENNReal.ofReal_toReal (ne_top_of_lt hlt)
      have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
      have hr_lt : r < 2 := by
        by_contra! hge
        exact not_le_of_gt hlt (hr_eq ▸ by simpa using ENNReal.ofReal_le_ofReal hge)
      set δ : ℝ := (2 - r) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hr_lt)
      have hδ_val : 2 * δ = 2 - r := mul_div_cancel₀ _ two_ne_zero
      set K : ℝ := 2 / δ; have hK : 0 < K := div_pos zero_lt_two hδ
      have hKd : δ * K = 2 := mul_div_cancel₀ 2 hδ.ne'
      let xK : Fin 3 → ℝ := ![K, 1, 1]
      have hxK : xK ∈ posIntensitySet zeroTgtGraph := by
        rw [mem_posIntensitySet_iff]; intro a _; fin_cases a <;> simp [xK, hK]
      have hin0_pos : 0 < zeroTgtGraph.inFlow xK 0 := by
        rw [(hflow xK).1, show xK 0 = K from rfl, show xK 2 = 1 from rfl]; linarith
      have hrat0 : ENNReal.ofReal (2 - δ) ≤ nodeAmpRatio zeroTgtGraph xK 0 := by
        rw [nodeAmpRatio_apply, ← ENNReal.ofReal_div_of_pos hin0_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [(hflow xK).1, (hflow xK).2.1, show xK 0 = K from rfl, show xK 2 = 1 from rfl,
          le_div_iff₀ (by linarith)]; nlinarith
      have hrat1 : ENNReal.ofReal (2 - δ) ≤ nodeAmpRatio zeroTgtGraph xK 1 := by
        rw [nodeAmpRatio_apply, (hflow xK).2.2.1, (hflow xK).2.2.2, show xK 1 = 1 from rfl,
          mul_one, ENNReal.ofReal_one, div_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hamp_ge : ENNReal.ofReal (2 - δ) ≤ ampFactor zeroTgtGraph {0, 1} xK := by
        rw [ampFactor_apply, Finset.inf_insert, Finset.inf_singleton]; exact le_inf hrat0 hrat1
      have hstrict : maxAmpFactor zeroTgtGraph {0, 1} < ENNReal.ofReal (2 - δ) := by
        rw [← hr_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact lt_irrefl _ (hstrict.trans_le (hamp_ge.trans (le_maxAmpFactor hxK)))
  have hnot_arc : ¬ IsArcSelfSufficient zeroTgtGraph {0, 1} := by
    rw [isArcSelfSufficient_iff]; intro harc
    obtain ⟨v, hv, hpos⟩ := (harc 2 (Finset.mem_univ 2)).1
    rcases (by simpa using hv : v = 0 ∨ v = 1) with rfl | rfl <;>
      · rw [outMult_eq_count] at hpos; exact absurd hpos (by decide)
  have hnet := (isNetPosRealizable_iff_one_lt_maxAmpFactor hM).mpr (by rw [hmaf]; norm_num)
  exact ⟨zeroTgtGraph, {0, 1}, hM, hssub, isEntitySelfSufficient_fin3 rfl (by decide),
    hnet, hmaf, hnot_arc⟩

private def zeroSrcGraph : MultiDirectedHypergraph (Fin 3) (Fin 3) :=
  mkFullGraph ![{0}, {1}, {2}] ![{0, 0}, {1, 1}, {0}]
    (fun a ↦ by fin_cases a <;> simp) (fun a ↦ by fin_cases a <;> simp)

/-- Concrete 3-node, 3-arc hypergraph (`0 → 2·0`, `1 → 2·1`, `2 → 0`) on proper subset
`M = {0, 1}` that is entity self-sufficient and net-positive realizable with
`maxAmpFactor H' M = 2`, yet violates `IsArcSelfSufficient H' M` because hyperarc `2` has no
source in `M`. -/
theorem exists_counterexample_arcSelfSufficient_zero_src :
    ∃ (H' : MultiDirectedHypergraph (Fin 3) (Fin 3)) (M : Finset (Fin 3)),
      M.Nonempty ∧ M ⊂ H'.nodes ∧ IsEntitySelfSufficient H' M ∧ IsNetPosRealizable H' M ∧
        maxAmpFactor H' M = 2 ∧ ¬ IsArcSelfSufficient H' M := by
  have hM : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hssub : ({0, 1} : Finset (Fin 3)) ⊂ zeroSrcGraph.nodes := by
    change ({0, 1} : Finset (Fin 3)) ⊂ Finset.univ; decide
  have hmaf : maxAmpFactor zeroSrcGraph {0, 1} = 2 := by
    refine maxAmpFactor_eq_of_forall fun x hx ↦ ?_
    have hx0 : 0 < x 0 := mem_posIntensitySet_iff.mp hx 0 (Finset.mem_univ 0)
    have hx1 : 0 < x 1 := mem_posIntensitySet_iff.mp hx 1 (Finset.mem_univ 1)
    have hx2 : 0 < x 2 := mem_posIntensitySet_iff.mp hx 2 (Finset.mem_univ 2)
    have hrat0 : (2 : ℝ≥0∞) ≤ nodeAmpRatio zeroSrcGraph x 0 := by
      rw [nodeAmpRatio_apply, inFlow_fin3 rfl (c₀ := 1) (c₁ := 0) (c₂ := 0) rfl rfl rfl,
        outFlow_fin3 rfl (c₀ := 2) (c₁ := 0) (c₂ := 1) rfl rfl rfl]
      push_cast; simp only [one_mul, zero_mul, add_zero]; rw [← ENNReal.ofReal_div_of_pos hx0]
      have hge : (2 : ℝ) ≤ (2 * x 0 + x 2) / x 0 := by rw [le_div_iff₀ hx0]; linarith
      simpa using ENNReal.ofReal_le_ofReal hge
    have hrat1 : nodeAmpRatio zeroSrcGraph x 1 = 2 := by
      rw [nodeAmpRatio_apply, inFlow_fin3 rfl (c₀ := 0) (c₁ := 1) (c₂ := 0) rfl rfl rfl,
        outFlow_fin3 rfl (c₀ := 0) (c₁ := 2) (c₂ := 0) rfl rfl rfl]
      push_cast; simp only [zero_mul, one_mul, zero_add, add_zero]
      rw [← ENNReal.ofReal_div_of_pos hx1, mul_div_cancel_right₀ _ hx1.ne']; norm_num
    rw [ampFactor_apply, Finset.inf_insert, Finset.inf_singleton, hrat1, inf_eq_right.mpr hrat0]
  have hnot_arc : ¬ IsArcSelfSufficient zeroSrcGraph {0, 1} := by
    rw [isArcSelfSufficient_iff]; intro harc
    obtain ⟨v', hv', hpos⟩ := (harc 2 (Finset.mem_univ 2)).2
    rcases (by simpa using hv' : v' = 0 ∨ v' = 1) with rfl | rfl <;>
      · rw [inMult_eq_count] at hpos; exact absurd hpos (by decide)
  have hnet := (isNetPosRealizable_iff_one_lt_maxAmpFactor hM).mpr (by rw [hmaf]; norm_num)
  exact ⟨zeroSrcGraph, {0, 1}, hM, hssub, isEntitySelfSufficient_fin3 rfl (by decide),
    hnet, hmaf, hnot_arc⟩

/-- Sharp repair for entity self-sufficiency from strictly positive input and output flows. -/
theorem isEntitySelfSufficient_of_exists_pos_inFlow_outFlow {H' : MultiDirectedHypergraph V A}
    {M : Finset V}
    (h : ∃ x ∈ posIntensitySet H', ∀ v ∈ M, 0 < H'.inFlow x v ∧ 0 < H'.outFlow x v) :
    IsEntitySelfSufficient H' M := by
  obtain ⟨x, _, hvflow⟩ := h; rw [isEntitySelfSufficient_iff]; intro v hv
  obtain ⟨hin, hout⟩ := hvflow v hv; refine ⟨?_, ?_⟩
  · by_contra! hzero; rw [H'.outFlow_def] at hout
    have hsum : ∑ a ∈ H'.arcs, (H'.outMult v a : ℝ) * x a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [Nat.le_zero.mp (hzero a ha)]; simp
    linarith
  · by_contra! hzero; rw [H'.inFlow_def] at hin
    have hsum : ∑ a ∈ H'.arcs, (H'.inMult v a : ℝ) * x a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [Nat.le_zero.mp (hzero a ha)]; simp
    linarith

/-- Sharp repair for entity self-sufficiency from `0 < maxAmpFactor H' M` and input coverage. -/
theorem isEntitySelfSufficient_of_pos_maxAmpFactor_and_inMult {H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hpos : 0 < maxAmpFactor H' M)
    (hin : ∀ v ∈ M, ∃ a' ∈ H'.arcs, 0 < H'.inMult v a') :
    IsEntitySelfSufficient H' M := by
  rw [maxAmpFactor_def, lt_sSup_iff] at hpos; obtain ⟨_, ⟨x, hx, rfl⟩, hxpos⟩ := hpos
  refine isEntitySelfSufficient_of_exists_pos_inFlow_outFlow ⟨x, hx, fun v hv ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨a', ha', hmult⟩ := hin v hv; rw [H'.inFlow_def]
    exact Finset.sum_pos'
      (fun b hb ↦ mul_nonneg (Nat.cast_nonneg _) (mem_posIntensitySet_iff.mp hx b hb).le)
      ⟨a', ha', mul_pos (Nat.cast_pos.mpr hmult) (mem_posIntensitySet_iff.mp hx a' ha')⟩
  · have hrat_pos : 0 < nodeAmpRatio H' x v :=
      lt_of_lt_of_le hxpos (by rw [ampFactor_apply]; exact Finset.inf_le hv)
    rw [nodeAmpRatio_apply] at hrat_pos; by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.zero_div] at hrat_pos; exact lt_irrefl 0 hrat_pos

/-- Unconditional singleton converse: `0 < maxAmpFactor H' {v} < ⊤` implies
`IsEntitySelfSufficient H' {v}`. -/
theorem isEntitySelfSufficient_singleton_of_pos_and_lt_top {H' : MultiDirectedHypergraph V A}
    {v : V} (hpos : 0 < maxAmpFactor H' {v}) (hlt : maxAmpFactor H' {v} < ⊤) :
    IsEntitySelfSufficient H' {v} := by
  refine isEntitySelfSufficient_of_pos_maxAmpFactor_and_inMult hpos fun u hu ↦ ?_
  rcases Finset.mem_singleton.mp hu with rfl
  have hpos' := hpos; rw [maxAmpFactor_def, lt_sSup_iff] at hpos'
  obtain ⟨_, ⟨x, hx, rfl⟩, hxpos⟩ := hpos'; by_contra! hzero
  have hin0 : H'.inFlow x u = 0 := by
    rw [H'.inFlow_def]
    exact Finset.sum_eq_zero fun a ha ↦ by rw [Nat.le_zero.mp (hzero a ha)]; simp
  have hout_ne : ENNReal.ofReal (H'.outFlow x u) ≠ 0 := fun h0 ↦ by
    rw [ampFactor_apply, Finset.inf_singleton, nodeAmpRatio_apply, h0,
      ENNReal.zero_div] at hxpos
    exact lt_irrefl 0 hxpos
  have htop : ampFactor H' {u} x = ⊤ := by
    rw [ampFactor_apply, Finset.inf_singleton, nodeAmpRatio_apply, hin0, ENNReal.ofReal_zero,
      ENNReal.div_zero hout_ne]
  exact not_le_of_gt hlt (htop ▸ le_maxAmpFactor hx)

/-- Sharp repair for hyperarc self-sufficiency via unbounded scaling on zero-input arcs. -/
theorem isArcSelfSufficient_of_lt_top_of_forall_outMult_pos {H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) (hent : IsEntitySelfSufficient H' M)
    (hlt : maxAmpFactor H' M < ⊤)
    (hout : ∀ a ∈ H'.arcs, ∃ v ∈ M, 0 < H'.outMult v a)
    (hzero_src : ∀ a ∈ H'.arcs, (∀ v' ∈ M, H'.inMult v' a = 0) →
      ∀ v ∈ M, 0 < H'.outMult v a) :
    IsArcSelfSufficient H' M := by
  classical
  rw [isArcSelfSufficient_iff]; intro a₀ ha₀; refine ⟨hout a₀ ha₀, ?_⟩
  by_contra! hno_in
  have hzero : ∀ v' ∈ M, H'.inMult v' a₀ = 0 := fun v' hv' ↦ Nat.le_zero.mp (hno_in v' hv')
  have hall_out : ∀ v ∈ M, 0 < H'.outMult v a₀ := hzero_src a₀ ha₀ hzero
  let u : A → ℝ := fun _ ↦ 1; have hu := unit_mem_posIntensitySet H'
  set D : ℝ := M.sup' hM (H'.inFlow u); obtain ⟨v₁, hv₁⟩ := id hM
  have hD_pos : 0 < D :=
    lt_of_lt_of_le (hent.inFlow_pos hu hv₁) (Finset.le_sup' (H'.inFlow u) hv₁)
  set r : ℝ := (maxAmpFactor H' M).toReal; have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  set K : ℝ := (r + 1) * D; have hK_pos : 0 < K := mul_pos (by linarith) hD_pos
  let xK : A → ℝ := fun a ↦ if a = a₀ then K else 1
  have hxK : xK ∈ posIntensitySet H' := by
    rw [mem_posIntensitySet_iff]; intro a _; simp only [xK]; split_ifs <;> linarith
  have hamp_ge : ENNReal.ofReal (r + 1) ≤ ampFactor H' M xK := by
    rw [ampFactor_apply, ← Finset.inf'_eq_inf hM, Finset.le_inf'_iff]; intro v hv
    have hin_eq : H'.inFlow xK v = H'.inFlow u v := by
      rw [H'.inFlow_def, H'.inFlow_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a = a₀
      · subst ha; simp [hzero v hv]
      · simp [xK, u, ha]
    have hin_pos : 0 < H'.inFlow xK v := hin_eq ▸ hent.inFlow_pos hu hv
    have hin_le : H'.inFlow xK v ≤ D := hin_eq ▸ Finset.le_sup' (H'.inFlow u) hv
    have hout_ge : K ≤ H'.outFlow xK v := by
      rw [H'.outFlow_def]
      have h1 : (1 : ℝ) ≤ (H'.outMult v a₀ : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hall_out v hv).ne'
      have hterm : K ≤ (H'.outMult v a₀ : ℝ) * xK a₀ := by simp only [xK, ↓reduceIte]; nlinarith
      exact hterm.trans (Finset.single_le_sum (fun a ha ↦
        mul_nonneg (Nat.cast_nonneg _) (mem_posIntensitySet_iff.mp hxK a ha).le) ha₀)
    have hdiv_ge : r + 1 ≤ H'.outFlow xK v / H'.inFlow xK v := by
      rw [show r + 1 = K / D by rw [mul_div_cancel_right₀ _ hD_pos.ne']]
      exact (div_le_div_of_nonneg_left hK_pos.le hin_pos hin_le).trans
        (div_le_div_of_nonneg_right hout_ge hin_pos.le)
    rw [nodeAmpRatio_apply, ← ENNReal.ofReal_div_of_pos hin_pos]
    exact ENNReal.ofReal_le_ofReal hdiv_ge
  have hlt_self : maxAmpFactor H' M < maxAmpFactor H' M :=
    calc maxAmpFactor H' M = ENNReal.ofReal r := (ENNReal.ofReal_toReal hlt.ne).symm
      _ < ENNReal.ofReal (r + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      _ ≤ ampFactor H' M xK := hamp_ge
      _ ≤ maxAmpFactor H' M := le_maxAmpFactor hxK
  exact lt_irrefl _ hlt_self

/-- Singleton full self-sufficiency from `0 < maxAmpFactor H' {v} < ⊤` and output coverage. -/
theorem isSelfSufficient_singleton_of_pos_and_lt_top {H' : MultiDirectedHypergraph V A}
    {v : V} (hv : v ∈ H'.nodes) (hpos : 0 < maxAmpFactor H' {v})
    (hlt : maxAmpFactor H' {v} < ⊤) (hout : ∀ a ∈ H'.arcs, 0 < H'.outMult v a) :
    IsSelfSufficient H' {v} := by
  have hent := isEntitySelfSufficient_singleton_of_pos_and_lt_top hpos hlt
  have harc := isArcSelfSufficient_of_lt_top_of_forall_outMult_pos (Finset.singleton_nonempty v)
    hent hlt (fun a ha ↦ ⟨v, Finset.mem_singleton_self v, hout a ha⟩)
    (fun a ha _ u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact hout a ha)
  exact isSelfSufficient_iff.mpr ⟨Finset.singleton_subset_iff.mpr hv, harc, hent⟩

end ConverseAndRepairs

section MainCharacterization

variable {V A : Type*}

/-- Every self-amplifying subhypergraph `H'` over nonempty `M` satisfies
`1 < maxAmpFactor H' M < ⊤`. -/
theorem one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying {H H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hM : M.Nonempty) (hsa : IsSelfAmplifying H H' M) :
    1 < maxAmpFactor H' M ∧ maxAmpFactor H' M < ⊤ :=
  ⟨(isNetPosRealizable_iff_one_lt_maxAmpFactor hM).mp hsa.netPosRealizable,
    (maxAmpFactor_pos_and_lt_top_of_isSelfSufficient hM hsa.selfSufficient).2⟩

/-- Any subhypergraph `H' ≤ H` self-sufficient on nonempty `M` with `1 < maxAmpFactor H' M` is
self-amplifying over `M`. -/
theorem isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor
    {H H' : MultiDirectedHypergraph V A} {M : Finset V}
    (hle : H' ≤ H) (hM : M.Nonempty) (hss : IsSelfSufficient H' M)
    (hgt : 1 < maxAmpFactor H' M) : IsSelfAmplifying H H' M :=
  isSelfAmplifying_iff.mpr ⟨hle, hss, (isNetPosRealizable_iff_one_lt_maxAmpFactor hM).mpr hgt⟩

/-- For self-sufficient `H' ≤ H` on nonempty `M`, `IsSelfAmplifying H H' M` holds iff
`1 < maxAmpFactor H' M`. -/
theorem isSelfAmplifying_iff_one_lt_maxAmpFactor {H H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hle : H' ≤ H) (hM : M.Nonempty) (hss : IsSelfSufficient H' M) :
    IsSelfAmplifying H H' M ↔ 1 < maxAmpFactor H' M :=
  ⟨fun hsa ↦ (one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying hM hsa).1,
    isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor hle hM hss⟩

/-- For self-sufficient `H' ≤ H` on nonempty `M`, `IsSelfAmplifying H H' M` holds iff
`1 < maxAmpFactor H' M ∧ maxAmpFactor H' M < ⊤`. -/
theorem isSelfAmplifying_iff_one_lt_maxAmpFactor_and_lt_top {H H' : MultiDirectedHypergraph V A}
    {M : Finset V} (hle : H' ≤ H) (hM : M.Nonempty) (hss : IsSelfSufficient H' M) :
    IsSelfAmplifying H H' M ↔ 1 < maxAmpFactor H' M ∧ maxAmpFactor H' M < ⊤ :=
  ⟨one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying hM,
    fun h ↦ isSelfAmplifying_of_isSelfSufficient_and_one_lt_maxAmpFactor hle hM hss h.1⟩

end MainCharacterization

section CycleWitnessAnalysis

open MultiDirectedHypergraph

/-- The three-node hypergraph `cycleWitness` is self-sufficient on `Finset.univ`. -/
theorem isSelfSufficient_cycleWitness_univ : IsSelfSufficient cycleWitness Finset.univ :=
  isSelfSufficient_iff.mpr ⟨by simp [cycleWitness_def.1],
    isArcSelfSufficient_fin3 (by decide),
    isEntitySelfSufficient_fin3 cycleWitness_def.2.1 (by decide)⟩

/-- On `Finset.univ`, `cycleWitness` has Maximal Amplification Factor equal to `1`. -/
theorem maxAmpFactor_cycleWitness_univ : maxAmpFactor cycleWitness Finset.univ = 1 := by
  apply le_antisymm
  · by_contra! hgt
    obtain ⟨x, hx, hv⟩ := isNetPosRealizable_iff.mp
      ((isNetPosRealizable_iff_one_lt_maxAmpFactor Finset.univ_nonempty).mpr hgt)
    exact cycleWitness_spec.2.2.2.2.1
      ⟨x, fun a ha ↦ (hx a ha).le, fun v _ ↦ hv v (Finset.mem_univ v)⟩
  · refine le_trans ?_ (le_maxAmpFactor (unit_mem_posIntensitySet cycleWitness))
    rw [ampFactor_apply, ← Finset.inf'_eq_inf Finset.univ_nonempty, Finset.le_inf'_iff]
    intro v _; have hA := cycleWitness_def.2.1
    have hflows : cycleWitness.inFlow (fun _ ↦ 1) v = cycleWitness.outFlow (fun _ ↦ 1) v ∧
        0 < cycleWitness.inFlow (fun _ ↦ 1) v := by
      fin_cases v <;> dsimp only
      · rw [inFlow_fin3 hA (c₀ := 3) (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide),
          outFlow_fin3 hA (c₀ := 1) (c₁ := 0) (c₂ := 3) (by decide) (by decide) (by decide)]
        norm_num
      · rw [inFlow_fin3 hA (c₀ := 0) (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide),
          outFlow_fin3 hA (c₀ := 1) (c₁ := 0) (c₂ := 0) (by decide) (by decide) (by decide)]
        norm_num
      · rw [inFlow_fin3 hA (c₀ := 0) (c₁ := 0) (c₂ := 1) (by decide) (by decide) (by decide),
          outFlow_fin3 hA (c₀ := 0) (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide)]
        norm_num
    rw [nodeAmpRatio_apply, ← hflows.1, ← ENNReal.ofReal_div_of_pos hflows.2,
      div_self hflows.2.ne', ENNReal.ofReal_one]

/-- `cycleWitness` is not self-amplifying on its full node set `Finset.univ`. -/
theorem not_isSelfAmplifying_cycleWitness_univ :
    ¬ IsSelfAmplifying cycleWitness cycleWitness Finset.univ := fun hsa ↦ by
  have hgt := (one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying Finset.univ_nonempty hsa).1
  rw [maxAmpFactor_cycleWitness_univ] at hgt; exact lt_irrefl 1 hgt

/-- On `{0, 2}`, `cycleWitness` is self-amplifying and `cycleWitness.induceArcs {1, 2}` is
minimally self-amplifying with `1 < maxAmpFactor < ⊤`. -/
theorem isSelfAmplifying_cycleWitness_pair :
    IsSelfAmplifying cycleWitness cycleWitness ({0, 2} : Finset (Fin 3)) ∧
      IsMinimallySelfAmplifying cycleWitness
        (cycleWitness.induceArcs {1, 2}) ({0, 2} : Finset (Fin 3)) ∧
      1 < maxAmpFactor (cycleWitness.induceArcs {1, 2}) ({0, 2} : Finset (Fin 3)) ∧
      maxAmpFactor (cycleWitness.induceArcs {1, 2}) ({0, 2} : Finset (Fin 3)) < ⊤ := by
  set H₁₂ := cycleWitness.induceArcs {1, 2}
  have hM : ({0, 2} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hA : cycleWitness.arcs = Finset.univ := cycleWitness_def.2.1
  have harcs : H₁₂.arcs = {1, 2} := by ext a; simp [H₁₂, hA]
  have hle₁₂ : H₁₂ ≤ cycleWitness := cycleWitness.induceArcs_le {1, 2}
  have h1 : (1 : Fin 3) ∈ H₁₂.arcs := by rw [harcs]; decide
  have h2 : (2 : Fin 3) ∈ H₁₂.arcs := by rw [harcs]; decide
  have hss_cw : IsSelfSufficient cycleWitness {0, 2} :=
    isSelfSufficient_iff.mpr ⟨by simp [cycleWitness_def.1],
      isArcSelfSufficient_fin3 (by decide), isEntitySelfSufficient_fin3 hA (by decide)⟩
  have hnet_pair {x : Fin 3 → ℝ} (hx0 : x 0 ≤ 1) (hx1 : x 1 = 3 - (1 - x 0)) (hx2 : x 2 ≥ 1)
      (hpos : ∀ v ∈ ({0, 2} : Finset (Fin 3)),
        0 < (1 * x 0 + 3 * x 2) - (3 * x 0 + x 1) ∧ 0 < x 1 - x 2) :
      ∀ v ∈ ({0, 2} : Finset (Fin 3)), 0 < cycleWitness.netFlow x v := by
    intro v hv; obtain ⟨hp0, hp2⟩ := hpos v hv
    rcases (by simpa using hv : v = 0 ∨ v = 2) with rfl | rfl
    · rw [cycleWitness.netFlow_eq_outFlow_sub_inFlow,
        outFlow_fin3 hA (c₀ := 1) (c₁ := 0) (c₂ := 3) (by decide) (by decide) (by decide),
        inFlow_fin3 hA (c₀ := 3) (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide)]
      push_cast; linarith
    · rw [cycleWitness.netFlow_eq_outFlow_sub_inFlow,
        outFlow_fin3 hA (c₀ := 0) (c₁ := 1) (c₂ := 0) (by decide) (by decide) (by decide),
        inFlow_fin3 hA (c₀ := 0) (c₁ := 0) (c₂ := 1) (by decide) (by decide) (by decide)]
      push_cast; linarith
  have hnet_cw : IsNetPosRealizable cycleWitness {0, 2} :=
    isNetPosRealizable_iff.mpr ⟨![1, 3, 2], fun a _ ↦ by fin_cases a <;> norm_num,
      hnet_pair (by norm_num) (by norm_num) (by norm_num) fun _ _ ↦ by norm_num⟩
  have hss₁₂ : IsSelfSufficient H₁₂ {0, 2} := by
    rw [isSelfSufficient_iff, isArcSelfSufficient_iff, isEntitySelfSufficient_iff]
    have hnodes : ({0, 2} : Finset (Fin 3)) ⊆ H₁₂.nodes := by
      intro v hv; rcases (by simpa using hv : v = 0 ∨ v = 2) with rfl | rfl
      · exact H₁₂.tgt_subset_nodes h2
          (by rw [(hle₁₂.2.2 h2).2, cycleWitness_def.2.2.2.2.2.2.2]; simp)
      · exact H₁₂.src_subset_nodes h2
          (by rw [(hle₁₂.2.2 h2).1, cycleWitness_def.2.2.2.2.1]; simp)
    refine ⟨hnodes, fun a ha ↦ ?_, fun v hv ↦ ?_⟩
    · rcases (by simpa [harcs] using ha : a = 1 ∨ a = 2) with rfl | rfl
      · exact ⟨⟨2, by decide, by rw [hle₁₂.outMult_eq h1 2, outMult_eq_count]; decide⟩,
          ⟨0, by decide, by rw [hle₁₂.inMult_eq h1 0, inMult_eq_count]; decide⟩⟩
      · exact ⟨⟨0, by decide, by rw [hle₁₂.outMult_eq h2 0, outMult_eq_count]; decide⟩,
          ⟨2, by decide, by rw [hle₁₂.inMult_eq h2 2, inMult_eq_count]; decide⟩⟩
    · rcases (by simpa using hv : v = 0 ∨ v = 2) with rfl | rfl
      · exact ⟨⟨2, h2, by rw [hle₁₂.outMult_eq h2 0, outMult_eq_count]; decide⟩,
          ⟨1, h1, by rw [hle₁₂.inMult_eq h1 0, inMult_eq_count]; decide⟩⟩
      · exact ⟨⟨1, h1, by rw [hle₁₂.outMult_eq h1 2, outMult_eq_count]; decide⟩,
          ⟨2, h2, by rw [hle₁₂.inMult_eq h2 2, inMult_eq_count]; decide⟩⟩
  have hnet₁₂ : IsNetPosRealizable H₁₂ {0, 2} := by
    rw [isNetPosRealizable_iff]
    refine ⟨![0, 2, 1], fun a ha ↦ ?_, fun v hv ↦ ?_⟩
    · rcases (by simpa [harcs] using ha : a = 1 ∨ a = 2) with rfl | rfl <;> norm_num
    · have hind : ((H₁₂.arcs : Set (Fin 3)).indicator (![0, 2, 1] : Fin 3 → ℝ)) =
          ![0, 2, 1] := by
        ext a; fin_cases a <;> simp [harcs]
      rw [hle₁₂.netFlow_eq_indicator, hind]
      exact hnet_pair (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ by norm_num) v hv
  have hsa₁₂ : IsSelfAmplifying cycleWitness H₁₂ {0, 2} :=
    isSelfAmplifying_iff.mpr ⟨hle₁₂, hss₁₂, hnet₁₂⟩
  have hmin : IsMinimallySelfAmplifying cycleWitness H₁₂ {0, 2} := by
    rw [isMinimallySelfAmplifying_iff]
    refine ⟨hM, hsa₁₂, fun H'' M'' hM'' hM''_sub hsa'' ↦ ?_⟩
    have hle'' : H'' ≤ H₁₂ := hsa''.le
    have hle_cw : H'' ≤ cycleWitness := hle''.trans hle₁₂
    obtain ⟨v₀, hv₀⟩ := hM''
    obtain ⟨⟨a_out, ha_out, hout_pos⟩, ⟨a_in, ha_in, hin_pos⟩⟩ :=
      (isEntitySelfSufficient_iff.mp hsa''.selfSufficient.entitySelfSufficient) v₀ hv₀
    have hdisj : ∀ a ∈ ({1, 2} : Finset (Fin 3)), ∀ v : Fin 3,
        ¬ (0 < Multiset.count v (cycleWitness.tgt a) ∧
          0 < Multiset.count v (cycleWitness.src a)) := by decide
    have hne_arc : a_out ≠ a_in := fun heq ↦ by
      subst heq
      rw [hle_cw.outMult_eq ha_out v₀, outMult_eq_count] at hout_pos
      rw [hle_cw.inMult_eq ha_in v₀, inMult_eq_count] at hin_pos
      exact hdisj a_out (harcs ▸ hle''.2.1 ha_out) v₀ ⟨hout_pos, hin_pos⟩
    have hHeq : H'' = H₁₂ := le_antisymm hle''
      ((cycleWitness.induceArcs_le_iff hle_cw).mpr fun a _ ha12 ↦ by
        have hout12 : a_out = 1 ∨ a_out = 2 := by simpa [harcs] using hle''.2.1 ha_out
        have hin12 : a_in = 1 ∨ a_in = 2 := by simpa [harcs] using hle''.2.1 ha_in
        rcases (by simpa using ha12 : a = 1 ∨ a = 2) with rfl | rfl <;>
          rcases hout12 with rfl | rfl <;> rcases hin12 with rfl | rfl <;>
            first | exact ha_out | exact ha_in | exact absurd rfl hne_arc)
    have h1'' : (1 : Fin 3) ∈ H''.arcs := hHeq ▸ h1
    have h2'' : (2 : Fin 3) ∈ H''.arcs := hHeq ▸ h2
    have harc'' := isArcSelfSufficient_iff.mp hsa''.selfSufficient.arcSelfSufficient
    have hv2 : (2 : Fin 3) ∈ M'' := by
      obtain ⟨v, hv, hout⟩ := (harc'' 1 h1'').1
      rw [hle_cw.outMult_eq h1'' v, outMult_eq_count,
        cycleWitness_def.2.2.2.2.2.2.1] at hout
      have hv_eq : v = 2 := by fin_cases v <;> first | rfl | exact absurd hout (by decide)
      exact hv_eq ▸ hv
    have hv0' : (0 : Fin 3) ∈ M'' := by
      obtain ⟨v, hv, hout⟩ := (harc'' 2 h2'').1
      rw [hle_cw.outMult_eq h2'' v, outMult_eq_count,
        cycleWitness_def.2.2.2.2.2.2.2] at hout
      have hv_eq : v = 0 := by fin_cases v <;> first | rfl | exact absurd hout (by decide)
      exact hv_eq ▸ hv
    refine ⟨congrArg MultiDirectedHypergraph.arcs hHeq, Finset.Subset.antisymm hM''_sub ?_⟩
    intro v hv
    rcases (by simpa using hv : v = 0 ∨ v = 2) with rfl | rfl <;> assumption
  obtain ⟨hgt₁₂, hlt₁₂⟩ := one_lt_maxAmpFactor_and_lt_top_of_isSelfAmplifying hM hsa₁₂
  exact ⟨isSelfAmplifying_iff.mpr ⟨le_rfl, hss_cw, hnet_cw⟩, hmin, hgt₁₂, hlt₁₂⟩

end CycleWitnessAnalysis

section MinimalitySanity

private def dupSelfAmpGraph : MultiDirectedHypergraph (Fin 2) (Fin 1) :=
  mkFullGraph (fun _ ↦ {0, 1}) (fun _ ↦ {0, 0, 1, 1}) (by simp) (by simp)

example : ¬ IsMinimallySelfAmplifying dupSelfAmpGraph dupSelfAmpGraph {0, 1} ∧
    IsMinimallySelfAmplifying dupSelfAmpGraph dupSelfAmpGraph {0} := by
  have hsa0 : IsSelfAmplifying dupSelfAmpGraph dupSelfAmpGraph {0} := by
    refine isSelfAmplifying_iff.mpr ⟨le_rfl, isSelfSufficient_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v _; change v ∈ (Finset.univ : Finset (Fin 2)); exact Finset.mem_univ v
    · rw [isArcSelfSufficient_iff]; intro a _
      refine ⟨⟨0, by simp, ?_⟩, ⟨0, by simp, ?_⟩⟩
      · rw [outMult_eq_count]; fin_cases a; decide
      · rw [inMult_eq_count]; fin_cases a; decide
    · rw [isEntitySelfSufficient_iff]; intro v hv
      rcases (by simpa using hv : v = 0) with rfl
      refine ⟨⟨0, Finset.mem_univ _, ?_⟩, ⟨0, Finset.mem_univ _, ?_⟩⟩
      · rw [outMult_eq_count]; decide
      · rw [inMult_eq_count]; decide
    · refine isNetPosRealizable_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun v hv ↦ ?_⟩
      rcases (by simpa using hv : v = 0) with rfl
      rw [MultiDirectedHypergraph.netFlow_def,
        show dupSelfAmpGraph.arcs = ({0} : Finset (Fin 1)) from by
          ext a; fin_cases a; simp [dupSelfAmpGraph, mkFullGraph],
        Finset.sum_singleton]
      have hm : dupSelfAmpGraph.netMult 0 (0 : Fin 1) = 1 := by
        rw [MultiDirectedHypergraph.netMult_def, outMult_eq_count, inMult_eq_count]; decide
      simp [hm]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have heq := (isMinimallySelfAmplifying_iff.mp hmin).2.2 dupSelfAmpGraph {0}
      ⟨0, by simp⟩ (by decide) hsa0
    exact absurd heq.2 (by decide)
  · rw [isMinimallySelfAmplifying_iff]
    refine ⟨⟨0, by simp⟩, hsa0, fun H'' M'' hM'' hM''_sub hsa'' ↦ ?_⟩
    have h0_mem : (0 : Fin 1) ∈ H''.arcs := by
      obtain ⟨v, hv⟩ := hM''
      obtain ⟨⟨a, ha, _⟩, _⟩ := (isEntitySelfSufficient_iff.mp
        hsa''.selfSufficient.entitySelfSufficient) v hv
      rwa [show a = 0 from Fin.eq_zero a] at ha
    have harcs : H''.arcs = dupSelfAmpGraph.arcs := Finset.Subset.antisymm hsa''.le.2.1
      fun a _ ↦ (show a = 0 from Fin.eq_zero a) ▸ h0_mem
    have hMeq : M'' = {0} := Finset.Subset.antisymm hM''_sub fun v hv ↦ by
      rcases (by simpa using hv : v = 0) with rfl
      obtain ⟨u, hu⟩ := hM''
      exact (show u = 0 by simpa using hM''_sub hu) ▸ hu
    exact ⟨harcs, hMeq⟩

end MinimalitySanity

end Papers.arxiv_2412_15776
