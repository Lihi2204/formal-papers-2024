module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01760.AlternatingOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Lemma_NotMuchWorse` and Unconditional Linear Bound for `AlternatingOracle`

This module proves two fundamental upper bounds for `AlternatingOracle` (Algorithm 1) of
Skachkov, Ponomaryov, Dorn, and Demin (arXiv:2410.01760):

* **Lemma 7.4 (`Lemma_NotMuchWorse`, `main.tex:873–878`)**: both deterministically for every
  rank-tape realization (`OBJ_B(q) ≤ 3 · OPT + 3 · η`) and in expectation
  (`E[OBJ_B] ≤ 3 · OPT + 3 · η`).
* **Unconditional linear competitive bound**: `E[OBJ_B] ≤ (3k + 4) · OPT` for all `k ≥ 1`, proved
  via a potential argument `E[#RA] ≤ (k + 1) · OPT` combined with `OBJ_B(q) ≤ OPT + 3 · #RA(q)`.
  This closes the `1 ≤ k < 10` regime of `Theorem_MainResult` unconditionally with zero additive
  constant.

## Main results

* `Papers.arxiv_2410_01760.lemma_notMuchWorse_det`: per-realization Lemma 7.4.
* `Papers.arxiv_2410_01760.lemma_notMuchWorse`: expected-cost Lemma 7.4.
* `Papers.arxiv_2410_01760.alternatingOracle_obj_le_opt_add_three_ra`: deterministic bound
  `OBJ_B(q) ≤ OPT + 3 · #RA(q)`.
* `Papers.arxiv_2410_01760.alternatingOracleExpectedRA_le`: potential bound
  `E[#RA] ≤ (k + 1) · OPT`.
* `Papers.arxiv_2410_01760.alternatingOracle_expectedCost_le_linear`: unconditional bound
  `E[OBJ_B] ≤ (3k + 4) · OPT` for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2410_01760

/-! ### Lemma 7.4 (`Lemma_NotMuchWorse`) and deterministic `#RA` bound -/

section NotMuchWorse

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- **Lemma 7.4 (`Lemma_NotMuchWorse`, deterministic per-realization form, `main.tex:873–878`)**:
For every tape realization `q : Fin T → Fin k`,
`OBJ_B(q) ≤ 3 · OPT + 3 · η`. -/
theorem lemma_notMuchWorse_det (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) (q : Fin T → Fin k) :
    ((alternatingOracleTrace hk σ ω q).obj : ℝ) ≤
      3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω := by
  classical
  let tr := alternatingOracleTrace hk σ ω q
  let optTr := beladyTrace hk σ
  let N₀ := Finset.univ.filter fun t : Fin T ↦ tr.isMiss t ∧ tr.evicted t = none
  let Bset := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .blindOracle
  let Rset := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .randomAlg
  let Cset := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .corrector
  have hobj_le : tr.obj ≤ N₀.card + Bset.card + Rset.card + Cset.card := by
    have hsub : (Finset.univ.filter fun t : Fin T ↦ tr.isMiss t) ⊆
        N₀ ∪ (Bset ∪ (Rset ∪ Cset)) := by
      intro t ht
      have hmiss := (Finset.mem_filter.mp ht).2
      cases hev : tr.evicted t with
      | none =>
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss, hev⟩)
      | some j =>
        have hev_some : ((alternatingOracleTrace hk σ ω q).evicted t).isSome := by
          change (tr.evicted t).isSome; simp [hev]
        have hms : (evictModeOf hk σ ω q t).isSome :=
          (evictModeOf_isSome_iff hk σ ω q t).mpr hev_some
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
        cases m with
        | blindOracle =>
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
        | randomAlg =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
        | corrector =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
    calc tr.obj ≤ (N₀ ∪ (Bset ∪ (Rset ∪ Cset))).card := Finset.card_le_card hsub
      _ ≤ N₀.card + (Bset ∪ (Rset ∪ Cset)).card := Finset.card_union_le _ _
      _ ≤ N₀.card + (Bset.card + (Rset ∪ Cset).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ N₀.card + (Bset.card + (Rset.card + Cset.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = N₀.card + Bset.card + Rset.card + Cset.card := by omega
  have hinj_prev : ∀ (m₁ m₂ : EvictMode), m₁.next = m₂ → m₂ ≠ .blindOracle →
      (Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some m₂).card ≤
      (Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some m₁).card := by
    intro m₁ m₂ hnext hne_bo
    let A := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some m₂
    let B := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some m₁
    have hex : ∀ t ∈ A, ∃ b' t' : Fin T, tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
        evictModeOf hk σ ω q t' = some m₁ := by
      intro t ht
      have hm := (Finset.mem_filter.mp ht).2
      have hevs : (tr.evicted t).isSome := (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
      obtain ⟨j, hev⟩ := Option.isSome_iff_exists.mp hevs
      rcases prev_evictMode_of_evictMode hk σ ω q hev hm with ⟨rfl, _⟩ |
          ⟨b', t', m', _, hev', hν', hm', hmn⟩
      · exact absurd rfl hne_bo
      · have hm'_eq : m' = m₁ := by cases m' <;> cases m₁ <;> cases m₂ <;> simp_all
        exact ⟨b', t', hev', hν', hm'_eq ▸ hm'⟩
    let f (t : Fin T) : Fin T :=
      if h : t ∈ A then Classical.choose (Classical.choose_spec (hex t h)) else t
    have hf_mem : ∀ t ∈ A, f t ∈ B := by
      intro t ht
      have hs := Classical.choose_spec (Classical.choose_spec (hex t ht))
      have hft : f t = Classical.choose (Classical.choose_spec (hex t ht)) := by
        dsimp only [f]; simp only [ht, ↓reduceDIte]
      rw [hft]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2⟩
    have hf_inj : Set.InjOn f (A : Set (Fin T)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ A := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ A := Finset.mem_coe.mp ht₂
      have h1 := Classical.choose_spec (Classical.choose_spec (hex t₁ ht₁'))
      have h2 := Classical.choose_spec (Classical.choose_spec (hex t₂ ht₂'))
      have hf1 : f t₁ = Classical.choose (Classical.choose_spec (hex t₁ ht₁')) := by
        dsimp only [f]; simp only [ht₁', ↓reduceDIte]
      have hf2 : f t₂ = Classical.choose (Classical.choose_spec (hex t₂ ht₂')) := by
        dsimp only [f]; simp only [ht₂', ↓reduceDIte]
      rw [hf1, hf2] at heq
      have hb_eq : Classical.choose (hex t₁ ht₁') = Classical.choose (hex t₂ ht₂') :=
        Option.some.inj (h1.1.symm.trans (heq ▸ h2.1))
      exact Fin.ext (h1.2.1.symm.trans ((congrArg (nextReq σ) hb_eq).trans h2.2.1))
    calc A.card = (A.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  have hR_le_B : Rset.card ≤ Bset.card := hinj_prev .blindOracle .randomAlg rfl (by decide)
  have hC_le_R : Cset.card ≤ Rset.card := hinj_prev .randomAlg .corrector rfl (by decide)
  let Bpos := Bset.filter fun t ↦ (matchingStepAt optTr tr t).mistakePair = none
  let Bneg := Bset.filter fun t ↦ (matchingStepAt optTr tr t).mistakePair.isSome
  have hB_split : Bset.card = Bpos.card + Bneg.card := by
    have hu : Bpos ∪ Bneg = Bset := by
      ext t; simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
      cases (matchingStepAt optTr tr t).mistakePair <;> simp
    have hd : Disjoint Bpos Bneg := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have hnone := (Finset.mem_filter.mp h1).2
      have hsome := (Finset.mem_filter.mp h2).2
      rw [hnone] at hsome; cases hsome
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hN0_Bpos_le : N₀.card + Bpos.card ≤ opt hk σ := by
    have hd : Disjoint N₀ Bpos := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have hev_none := (Finset.mem_filter.mp h1).2.2
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hsome : (tr.evicted t).isSome := (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
      rw [hev_none] at hsome; cases hsome
    have hsub : N₀ ∪ Bpos ⊆ Finset.univ.filter fun t : Fin T ↦
        tr.isMiss t ∧ (matchingStepAt optTr tr t).mistakePair = none := by
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · obtain ⟨_, hmiss, hev_none⟩ := Finset.mem_filter.mp h1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss, ?_⟩
        cases hmp : (matchingStepAt optTr tr t).mistakePair with
        | none => rfl
        | some p =>
          have hev := ((matchingStepAt optTr tr t).mistake_spec p.1 p.2 hmp).1
          rw [hev_none] at hev; cases hev
      · obtain ⟨hb, hnone⟩ := Finset.mem_filter.mp h2
        have hm := (Finset.mem_filter.mp hb).2
        have hevs : (tr.evicted t).isSome := (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
        obtain ⟨j, hev⟩ := Option.isSome_iff_exists.mp hevs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tr.evicted_eq_some_spec hev).1, hnone⟩
    have hlast := matchingSeq_obj_add_phi_le optTr tr (Fin.last T)
    rw [tr.objUpTo_last, optTr.objUpTo_last] at hlast
    have hsplit_all : (Finset.univ.filter fun s : Fin T ↦ tr.isMiss s) =
        (Finset.univ.filter fun s : Fin T ↦
          tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none) ∪
        (Finset.univ.filter fun s : Fin T ↦
          s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_last, s.isLt]
      cases hmp : (matchingStepAt optTr tr s).mistakePair with
      | none => simp
      | some p =>
        have hmiss := (tr.evicted_eq_some_spec
          ((matchingStepAt optTr tr s).mistake_spec p.1 p.2 hmp).1).1
        simp [hmiss]
    have hdisj_all : Disjoint
        (Finset.univ.filter fun s : Fin T ↦
          tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none)
        (Finset.univ.filter fun s : Fin T ↦
          s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have hnone := (Finset.mem_filter.mp h1).2.2
      have hsome := (Finset.mem_filter.mp h2).2.2
      rw [hnone] at hsome; cases hsome
    have hobj_eq : tr.obj =
        (Finset.univ.filter fun s : Fin T ↦
          tr.isMiss s ∧ (matchingStepAt optTr tr s).mistakePair = none).card +
        (Finset.univ.filter fun s : Fin T ↦
          s.val < (Fin.last T).val ∧ (matchingStepAt optTr tr s).mistakePair.isSome).card := by
      rw [CacheTrace.obj_eq_card_filter]
      have heq_f : (Finset.univ.filter fun t : Fin T ↦ tr.isMiss t) =
          (Finset.univ.filter fun s : Fin T ↦ tr.isMiss s) := by congr
      rw [heq_f, hsplit_all, Finset.card_union_of_disjoint hdisj_all]
    have hcard_ub := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hcard_ub
    rw [opt_eq]; change N₀.card + Bpos.card ≤ optTr.obj; omega
  have hBneg_le : (Bneg.card : ℝ) ≤ totalLoss σ ω := by
    have hex_edge : ∀ t ∈ Bneg, ∃ c b : Fin T,
        tr.evicted t = some b ∧ c ∈ tr.idxSet t.castSucc ∧ nextReq σ b < nextReq σ c := by
      intro t ht
      have hmp_some := (Finset.mem_filter.mp ht).2
      obtain ⟨⟨h_b, b⟩, hmp⟩ := Option.isSome_iff_exists.mp hmp_some
      obtain ⟨hev, _, hhb_iso, hall⟩ := (matchingStepAt optTr tr t).mistake_spec h_b b hmp
      have hpos : 0 < (matchingStepAt optTr tr t).next.isoQ.card := by
        rw [← (matchingStepAt optTr tr t).next.card_isoA_eq_card_isoQ]
        exact Finset.card_pos.mpr ⟨h_b, hhb_iso⟩
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      obtain ⟨hc_mem, hν_lt⟩ := hall c hc
      exact ⟨c, b, hev, hc_mem, hν_lt⟩
    let edgeOf (t : Fin T) : Fin T × Fin T :=
      if h : t ∈ Bneg then
        (Classical.choose (hex_edge t h), Classical.choose (Classical.choose_spec (hex_edge t h)))
      else (t, t)
    have hedgeOf_spec : ∀ t ∈ Bneg,
        tr.evicted t = some (edgeOf t).2 ∧ (edgeOf t).1 ∈ tr.idxSet t.castSucc ∧
          nextReq σ (edgeOf t).2 < nextReq σ (edgeOf t).1 := by
      intro t ht
      have hs := Classical.choose_spec (Classical.choose_spec (hex_edge t ht))
      have heq : edgeOf t = (Classical.choose (hex_edge t ht),
          Classical.choose (Classical.choose_spec (hex_edge t ht))) := by
        dsimp only [edgeOf]; simp only [ht, ↓reduceDIte]
      rw [heq]; exact hs
    have hedgeOf_inj : Set.InjOn edgeOf (Bneg : Set (Fin T)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (hedgeOf_spec t₁ (Finset.mem_coe.mp ht₁)).1
      have h2 := (hedgeOf_spec t₂ (Finset.mem_coe.mp ht₂)).1
      exact tr.eq_of_evicted_eq_some h1 ((congrArg Prod.snd heq) ▸ h2)
    let HB : EvictionGraph tr :=
      { edges := Bneg.image edgeOf
        edge_valid := fun e he ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
          exact ⟨t, hedgeOf_spec t ht⟩
        inDegree_le_one := fun i₁ i₂ j h₁ h₂ ↦ by
          obtain ⟨t₁, ht₁, he₁⟩ := Finset.mem_image.mp h₁
          obtain ⟨t₂, ht₂, he₂⟩ := Finset.mem_image.mp h₂
          have hsnd₁ : (edgeOf t₁).2 = j := congrArg Prod.snd he₁
          have hsnd₂ : (edgeOf t₂).2 = j := congrArg Prod.snd he₂
          have hv₁ : tr.evicted t₁ = some j := hsnd₁ ▸ (hedgeOf_spec t₁ ht₁).1
          have hv₂ : tr.evicted t₂ = some j := hsnd₂ ▸ (hedgeOf_spec t₂ ht₂).1
          have ht_eq : t₁ = t₂ := tr.eq_of_evicted_eq_some hv₁ hv₂
          subst ht_eq
          exact (congrArg Prod.fst he₁).symm.trans (congrArg Prod.fst he₂) }
    have hω_le : ∀ e ∈ HB.edges, ω e.1 ≤ ω e.2 := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      obtain ⟨hev, hc_mem, _⟩ := hedgeOf_spec t ht
      exact blindOracle_evict_le hk σ ω q hev hm hc_mem
    have hcard_HB : HB.edges.card = Bneg.card := Finset.card_image_of_injOn hedgeOf_inj
    have hbound := card_edges_le_totalLoss_of_omega_le HB hω_le
    rwa [hcard_HB] at hbound
  have hobj_nat : tr.obj ≤ 3 * (N₀.card + Bpos.card) + 3 * Bneg.card := by omega
  have h1 : (tr.obj : ℝ) ≤ 3 * ((N₀.card + Bpos.card : ℕ) : ℝ) + 3 * (Bneg.card : ℝ) := by
    exact_mod_cast hobj_nat
  have h2 : ((N₀.card + Bpos.card : ℕ) : ℝ) ≤ (opt hk σ : ℝ) := by exact_mod_cast hN0_Bpos_le
  linarith

/-- **Lemma 7.4 (`Lemma_NotMuchWorse`, expected-cost form, `main.tex:873–878`)**:
`E[OBJ_B] ≤ 3 · OPT + 3 · η`. -/
theorem lemma_notMuchWorse (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedCost hk σ ω ≤ 3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω := by
  rw [alternatingOracleExpectedCost_eq_tape, expectedReal_eq_sum]
  calc ∑ q : Fin T → Fin k, ((rankTapePMF hk T) q).toReal *
          ((alternatingOracleTrace hk σ ω q).obj : ℝ)
      ≤ ∑ q : Fin T → Fin k, ((rankTapePMF hk T) q).toReal *
          (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω) := by
        refine Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_left (lemma_notMuchWorse_det hk σ ω q) ENNReal.toReal_nonneg
    _ = (∑ q : Fin T → Fin k, ((rankTapePMF hk T) q).toReal) *
          (3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω) := (Finset.sum_mul _ _ _).symm
    _ = 3 * (opt hk σ : ℝ) + 3 * totalLoss σ ω := by
        have hsum1 : ∑ q : Fin T → Fin k, ((rankTapePMF hk T) q).toReal = 1 := by
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          simp_rw [rankTapePMF_apply_toReal hk T]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          exact mul_inv_cancel₀ (pow_ne_zero T hkR.ne')
        rw [hsum1, one_mul]

/-- Deterministic bound `OBJ_B(q) ≤ OPT + 3 · #RA(q)` for every tape realization `q`. -/
theorem alternatingOracle_obj_le_opt_add_three_ra (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ)
    (q : Fin T → Fin k) :
    (alternatingOracleTrace hk σ ω q).obj ≤ opt hk σ + 3 * raEvictCount hk σ ω q := by
  classical
  let tr := alternatingOracleTrace hk σ ω q
  let optTr := beladyTrace hk σ
  let First := Finset.univ.filter fun t : Fin T ↦ ∀ j : Fin T, j.val < t.val → σ j ≠ σ t
  let Btrig := Finset.univ.filter fun t : Fin T ↦
    evictModeOf hk σ ω q t = some .blindOracle ∧ ∃ j : Fin T, j.val < t.val ∧ σ j = σ t
  let Rset := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .randomAlg
  let Cset := Finset.univ.filter fun t : Fin T ↦ evictModeOf hk σ ω q t = some .corrector
  have hsub : (Finset.univ.filter fun t : Fin T ↦ tr.isMiss t) ⊆
      First ∪ (Btrig ∪ (Rset ∪ Cset)) := by
    intro t ht
    have hmiss := (Finset.mem_filter.mp ht).2
    by_cases hfirst : ∀ j : Fin T, j.val < t.val → σ j ≠ σ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩)
    · push Not at hfirst
      cases hev : tr.evicted t with
      | none =>
        rcases prev_evicted_or_first_req tr hmiss with hf | ⟨b', t', _, _, hev', _⟩
        · obtain ⟨j, hj, hσj⟩ := hfirst; exact absurd hσj (hf j hj)
        · have hfull_t' : (tr.idxSet t'.castSucc).card = k := (tr.evicted_eq_some_spec hev').2.2.1
          have hcard_t : (tr.idxSet t.castSucc).card = k := by
            have h1 := tr.card_idxSet_eq_min_distinct t'.castSucc
            have h2 := tr.card_idxSet_eq_min_distinct t.castSucc
            have hsub_seen :
                (Finset.univ.filter fun s : Fin T ↦ s.val < t'.castSucc.val).image σ ⊆
                (Finset.univ.filter fun s : Fin T ↦ s.val < t.castSucc.val).image σ := by
              refine Finset.image_subset_image fun s hs ↦ ?_
              have hlt := (Finset.mem_filter.mp hs).2
              have ht'_lt : t'.val < t.val := by
                have := tr.lt_nextReq_of_evicted hev'; omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [Fin.val_castSucc] at hlt ⊢; omega⟩
            have hle_seen := Finset.card_le_card hsub_seen
            omega
          obtain ⟨_, _, hev_some, _⟩ := tr.step_evict t ((tr.isMiss_iff t).mp hmiss) (by omega)
          rw [hev] at hev_some; cases hev_some
      | some j =>
        have hev_some : ((alternatingOracleTrace hk σ ω q).evicted t).isSome := by
          change (tr.evicted t).isSome; simp [hev]
        have hms : (evictModeOf hk σ ω q t).isSome :=
          (evictModeOf_isSome_iff hk σ ω q t).mpr hev_some
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
        cases m with
        | blindOracle =>
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hfirst⟩))
        | randomAlg =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
        | corrector =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)))
  have hFirst_le : First.card ≤ opt hk σ := by
    rw [opt_eq]
    have hsubF : First ⊆ Finset.univ.filter fun t : Fin T ↦ optTr.isMiss t := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (optTr.isMiss_iff t).mpr fun j hj ↦ ?_⟩
      exact (Finset.mem_filter.mp ht).2 j (optTr.lt_of_mem_idxSet t.castSucc hj)
    exact Finset.card_le_card hsubF
  have hC_le_R : Cset.card ≤ Rset.card := by
    have hex : ∀ t ∈ Cset, ∃ b' t' : Fin T, tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
        evictModeOf hk σ ω q t' = some .randomAlg := by
      intro t ht
      have hm := (Finset.mem_filter.mp ht).2
      have hevs : (tr.evicted t).isSome := (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
      obtain ⟨j, hev⟩ := Option.isSome_iff_exists.mp hevs
      rcases prev_evictMode_of_evictMode hk σ ω q hev hm with ⟨hbo, _⟩ |
          ⟨b', t', m', _, hev', hν', hm', hmn⟩
      · cases hbo
      · have hm'_eq : m' = .randomAlg := by cases m' <;> simp_all
        exact ⟨b', t', hev', hν', hm'_eq ▸ hm'⟩
    let f (t : Fin T) : Fin T :=
      if h : t ∈ Cset then Classical.choose (Classical.choose_spec (hex t h)) else t
    have hf_mem : ∀ t ∈ Cset, f t ∈ Rset := by
      intro t ht
      have hs := Classical.choose_spec (Classical.choose_spec (hex t ht))
      have hft : f t = Classical.choose (Classical.choose_spec (hex t ht)) := by
        dsimp only [f]; simp only [ht, ↓reduceDIte]
      rw [hft]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2⟩
    have hf_inj : Set.InjOn f (Cset : Set (Fin T)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ Cset := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ Cset := Finset.mem_coe.mp ht₂
      have h1 := Classical.choose_spec (Classical.choose_spec (hex t₁ ht₁'))
      have h2 := Classical.choose_spec (Classical.choose_spec (hex t₂ ht₂'))
      have hf1 : f t₁ = Classical.choose (Classical.choose_spec (hex t₁ ht₁')) := by
        dsimp only [f]; simp only [ht₁', ↓reduceDIte]
      have hf2 : f t₂ = Classical.choose (Classical.choose_spec (hex t₂ ht₂')) := by
        dsimp only [f]; simp only [ht₂', ↓reduceDIte]
      rw [hf1, hf2] at heq
      have hb_eq := Option.some.inj (h1.1.symm.trans (heq ▸ h2.1))
      exact Fin.ext (h1.2.1.symm.trans ((congrArg (nextReq σ) hb_eq).trans h2.2.1))
    calc Cset.card = (Cset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ Rset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  have hBtrig_le_C : Btrig.card ≤ Cset.card := by
    have hex : ∀ t ∈ Btrig, ∃ b' t' : Fin T, tr.evicted t' = some b' ∧ nextReq σ b' = t.val ∧
        evictModeOf hk σ ω q t' = some .corrector := by
      intro t ht
      obtain ⟨_, hm, hprev⟩ := Finset.mem_filter.mp ht
      have hevs : (tr.evicted t).isSome := (evictModeOf_isSome_iff hk σ ω q t).mp (by simp [hm])
      obtain ⟨j, hev⟩ := Option.isSome_iff_exists.mp hevs
      rcases prev_evictMode_of_evictMode hk σ ω q hev hm with ⟨_, hfirst⟩ |
          ⟨b', t', m', _, hev', hν', hm', hmn⟩
      · obtain ⟨i, hi, hσi⟩ := hprev; exact absurd hσi (hfirst i hi)
      · have hm'_eq : m' = .corrector := by cases m' <;> simp_all
        exact ⟨b', t', hev', hν', hm'_eq ▸ hm'⟩
    let f (t : Fin T) : Fin T :=
      if h : t ∈ Btrig then Classical.choose (Classical.choose_spec (hex t h)) else t
    have hf_mem : ∀ t ∈ Btrig, f t ∈ Cset := by
      intro t ht
      have hs := Classical.choose_spec (Classical.choose_spec (hex t ht))
      have hft : f t = Classical.choose (Classical.choose_spec (hex t ht)) := by
        dsimp only [f]; simp only [ht, ↓reduceDIte]
      rw [hft]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2⟩
    have hf_inj : Set.InjOn f (Btrig : Set (Fin T)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ Btrig := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ Btrig := Finset.mem_coe.mp ht₂
      have h1 := Classical.choose_spec (Classical.choose_spec (hex t₁ ht₁'))
      have h2 := Classical.choose_spec (Classical.choose_spec (hex t₂ ht₂'))
      have hf1 : f t₁ = Classical.choose (Classical.choose_spec (hex t₁ ht₁')) := by
        dsimp only [f]; simp only [ht₁', ↓reduceDIte]
      have hf2 : f t₂ = Classical.choose (Classical.choose_spec (hex t₂ ht₂')) := by
        dsimp only [f]; simp only [ht₂', ↓reduceDIte]
      rw [hf1, hf2] at heq
      have hb_eq := Option.some.inj (h1.1.symm.trans (heq ▸ h2.1))
      exact Fin.ext (h1.2.1.symm.trans ((congrArg (nextReq σ) hb_eq).trans h2.2.1))
    calc Btrig.card = (Btrig.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ Cset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
  have hobj_le : tr.obj ≤ First.card + Btrig.card + Rset.card + Cset.card := by
    calc tr.obj ≤ (First ∪ (Btrig ∪ (Rset ∪ Cset))).card := Finset.card_le_card hsub
      _ ≤ First.card + (Btrig ∪ (Rset ∪ Cset)).card := Finset.card_union_le _ _
      _ ≤ First.card + (Btrig.card + (Rset ∪ Cset).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ First.card + (Btrig.card + (Rset.card + Cset.card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ = First.card + Btrig.card + Rset.card + Cset.card := by omega
  change tr.obj ≤ opt hk σ + 3 * Rset.card
  omega

end NotMuchWorse

/-! ### Unconditional martingale bound `E[OBJ_B] ≤ (3k + 4) · OPT` for all `k ≥ 1` -/

section LinearMartingale

variable {α : Type*} [DecidableEq α] {k T : ℕ}

/-- Potential bound on the expected number of `RandomAlg` evictions:
`E[#RA] ≤ (k + 1) · OPT` for every `k ≥ 1`, `σ`, `ω`. -/
theorem alternatingOracleExpectedRA_le (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedRA hk σ ω ≤ ((k : ℝ) + 1) * (opt hk σ : ℝ) := by
  classical
  let optTr := beladyTrace hk σ
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let phi (m : Fin (T + 1)) (I : Finset (Fin T)) : ℕ := (I.image σ \ optTr.cache m).card
  let optRem (m : ℕ) : ℕ := (Finset.univ.filter fun t : Fin T ↦ m ≤ t.val ∧ optTr.isMiss t).card
  have hgen : ∀ (rem m : ℕ) (hrem : m + rem = T) (idxSet : Finset (Fin T)) (hcard : idxSet.card ≤ k)
      (lastMode : α → Option EvictMode) (acc : ℝ),
      (∀ i ∈ idxSet, i.val < m) →
      Set.InjOn σ (idxSet : Set (Fin T)) →
      (idxSet.card < k → idxSet.image σ =
        (Finset.univ.filter fun s : Fin T ↦ s.val < m).image σ) →
      alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 rem m hrem idxSet hcard lastMode acc ≤
        acc + (k : ℝ) * (phi ⟨m, by omega⟩ idxSet : ℝ) + ((k : ℝ) + 1) * (optRem m : ℝ) := by
    intro rem
    induction rem with
    | zero =>
      intro m _ idxSet _ _ acc _ _ _
      rw [alternatingOracleWeightExpFrom_zero]
      have h1 : (0 : ℝ) ≤ (k : ℝ) * (phi ⟨m, by omega⟩ idxSet : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ ((k : ℝ) + 1) * (optRem m : ℝ) := by positivity
      linarith
    | succ rem ih =>
      intro m hrem idxSet hcard lastMode acc hlt_m hinj hcold
      let t : Fin T := ⟨m, by omega⟩
      have hoptRem_step : optRem m = (if optTr.isMiss t then 1 else 0) + optRem (m + 1) := by
        unfold optRem
        have hsplit : (Finset.univ.filter fun s : Fin T ↦ m ≤ s.val ∧ optTr.isMiss s) =
            (if optTr.isMiss t then {t} else ∅) ∪
              (Finset.univ.filter fun s : Fin T ↦ m + 1 ≤ s.val ∧ optTr.isMiss s) := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hst : s = t
          · rw [hst]; by_cases hm' : optTr.isMiss t <;> simp [hm', t]
          · have hne : s.val ≠ m := fun h ↦ hst (Fin.ext h)
            by_cases hm' : optTr.isMiss t <;> simp [hm', hst] <;> omega
        rw [hsplit, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro s h1 h2
          have hge := (Finset.mem_filter.mp h2).2.1
          split_ifs at h1 with hm'
          · simp only [Finset.mem_singleton] at h1; subst h1; simp [t] at hge
          · exact absurd h1 (Finset.notMem_empty s)
      have hphi_step : ∀ (C' : Finset α), C' ⊆ insert (σ t) (idxSet.image σ) →
          (C' \ optTr.cache t.succ).card ≤
            (idxSet.image σ \ optTr.cache t.castSucc).card +
              if optTr.isMiss t then 1 else 0 := by
        intro C' hC'
        have hσt_in_opt : σ t ∈ optTr.cache t.succ :=
          (optTr.mem_cache_iff t.succ (σ t)).mpr ⟨t, optTr.mem_idxSet_succ_self t, rfl⟩
        by_cases hopt_miss : optTr.isMiss t
        · simp only [hopt_miss, ↓reduceIte]
          by_cases hlt_opt : (optTr.idxSet t.castSucc).card < k
          · have hidx := (optTr.step_insert t ((optTr.isMiss_iff t).mp hopt_miss) hlt_opt).2
            have hsub : C' \ optTr.cache t.succ ⊆ idxSet.image σ \ optTr.cache t.castSucc := by
              intro p hp
              obtain ⟨hpC, hp_not⟩ := Finset.mem_sdiff.mp hp
              have hne : p ≠ σ t := fun h ↦ hp_not (h ▸ hσt_in_opt)
              refine Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (hC' hpC)).resolve_left hne,
                fun hm ↦ hp_not ?_⟩
              obtain ⟨i, hi, rfl⟩ := (optTr.mem_cache_iff _ _).mp hm
              exact (optTr.mem_cache_iff _ _).mpr ⟨i, hidx ▸ Finset.mem_insert_of_mem hi, rfl⟩
            exact (Finset.card_le_card hsub).trans (Nat.le_succ _)
          · obtain ⟨a, ha, _, hidx⟩ :=
              optTr.step_evict t ((optTr.isMiss_iff t).mp hopt_miss) (Nat.le_of_not_lt hlt_opt)
            have hsub : C' \ optTr.cache t.succ ⊆
                insert (σ a) (idxSet.image σ \ optTr.cache t.castSucc) := by
              intro p hp
              obtain ⟨hpC, hp_not⟩ := Finset.mem_sdiff.mp hp
              by_cases hpa : p = σ a
              · exact hpa ▸ Finset.mem_insert_self _ _
              · have hne : p ≠ σ t := fun h ↦ hp_not (h ▸ hσt_in_opt)
                refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_insert.mp (hC' hpC)).resolve_left hne, fun hm ↦ hp_not ?_⟩)
                obtain ⟨i, hi, rfl⟩ := (optTr.mem_cache_iff _ _).mp hm
                have hne_a : i ≠ a := fun h ↦ hpa (h ▸ rfl)
                exact (optTr.mem_cache_iff _ _).mpr
                  ⟨i, hidx ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_a, hi⟩), rfl⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · simp only [hopt_miss, ↓reduceIte, Nat.add_zero]
          have hhit_opt : ∃ j ∈ optTr.idxSet t.castSucc, σ j = σ t := by
            rw [optTr.isMiss_iff] at hopt_miss; push Not at hopt_miss; exact hopt_miss
          obtain ⟨j, hj, hσj⟩ := hhit_opt
          have hidx := (optTr.step_hit t j hj hσj).2
          have hcache_eq : optTr.cache t.succ = optTr.cache t.castSucc := by
            ext p; simp only [optTr.mem_cache_iff, hidx, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨i, rfl | ⟨_, hi⟩, rfl⟩
              · exact ⟨j, hj, hσj⟩
              · exact ⟨i, hi, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              by_cases hij : i = j
              · exact ⟨t, Or.inl rfl, hij ▸ hσj.symm⟩
              · exact ⟨i, Or.inr ⟨hij, hi⟩, rfl⟩
          have hsub : C' \ optTr.cache t.succ ⊆ idxSet.image σ \ optTr.cache t.castSucc := by
            intro p hp
            obtain ⟨hpC, hp_not⟩ := Finset.mem_sdiff.mp hp
            have hne : p ≠ σ t := fun h ↦ hp_not (h ▸ hσt_in_opt)
            rw [hcache_eq] at hp_not
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (hC' hpC)).resolve_left hne, hp_not⟩
          exact Finset.card_le_card hsub
      have hseen_succ : (Finset.univ.filter fun s : Fin T ↦ s.val < m + 1).image σ =
          insert (σ t) ((Finset.univ.filter fun s : Fin T ↦ s.val < m).image σ) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨s, hs, rfl⟩
          by_cases hst : s = t
          · exact Or.inl (hst ▸ rfl)
          · have : s.val ≠ m := fun h ↦ hst (Fin.ext h)
            exact Or.inr ⟨s, by omega, rfl⟩
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact ⟨t, by simp [t], rfl⟩
          · exact ⟨s, by omega, rfl⟩
      rw [alternatingOracleWeightExpFrom_succ]
      dsimp only
      split_ifs with hhit hlt
      · let j := Classical.choose hhit
        have hj_spec := Classical.choose_spec hhit
        let I' := insert t (idxSet.erase j)
        have hI'_img : I'.image σ = idxSet.image σ := by
          ext p; simp only [I', Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨i, rfl | ⟨_, hi⟩, rfl⟩
            · exact ⟨j, hj_spec.1, hj_spec.2⟩
            · exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            by_cases hij : i = j
            · exact ⟨t, Or.inl rfl, hij ▸ hj_spec.2.symm⟩
            · exact ⟨i, Or.inr ⟨hij, hi⟩, rfl⟩
        have hlt' : ∀ i ∈ I', i.val < m + 1 := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [t]
          · exact lt_trans (hlt_m i (Finset.mem_of_mem_erase hi')) (Nat.lt_succ_self m)
        have hinj' : Set.InjOn σ (I' : Set (Fin T)) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · exact absurd (hinj (Finset.mem_of_mem_erase hy') hj_spec.1
              (hxy.symm.trans hj_spec.2.symm)) (Finset.ne_of_mem_erase hy')
          · exact absurd (hinj (Finset.mem_of_mem_erase hx') hj_spec.1
              (hxy.trans hj_spec.2.symm)) (Finset.ne_of_mem_erase hx')
          · exact hinj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
        have hcard_eq : I'.card = idxSet.card := by
          rw [← Finset.card_image_of_injOn hinj', ← Finset.card_image_of_injOn hinj, hI'_img]
        have hcard' : I'.card ≤ k := hcard_eq ▸ hcard
        have hcold' : I'.card < k → I'.image σ =
            (Finset.univ.filter fun s : Fin T ↦ s.val < m + 1).image σ := by
          intro hlt_i
          rw [hI'_img, hcold (hcard_eq ▸ hlt_i), hseen_succ,
            Finset.insert_eq_of_mem (hcold (hcard_eq ▸ hlt_i) ▸
              Finset.mem_image.mpr ⟨j, hj_spec.1, hj_spec.2⟩)]
        have hih := ih (m + 1) (by omega) I' hcard' lastMode acc hlt' hinj' hcold'
        have hphi := hphi_step (I'.image σ) (hI'_img ▸ Finset.subset_insert _ _)
        have hphiR : (phi ⟨m + 1, by omega⟩ I' : ℝ) ≤
            (phi ⟨m, by omega⟩ idxSet : ℝ) + (if optTr.isMiss t then (1 : ℝ) else 0) := by
          change ((I'.image σ \ optTr.cache t.succ).card : ℝ) ≤
            ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) + _
          have : ((I'.image σ \ optTr.cache t.succ).card : ℝ) ≤
              ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) +
                ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hphi
          by_cases hm' : optTr.isMiss t <;> simp [hm'] at this ⊢ <;> linarith
        have hoptR : (optRem m : ℝ) =
            (if optTr.isMiss t then (1 : ℝ) else 0) + (optRem (m + 1) : ℝ) := by
          have : (optRem m : ℝ) = ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) +
              (optRem (m + 1) : ℝ) := by exact_mod_cast hoptRem_step
          by_cases hm' : optTr.isMiss t <;> simp [hm'] at this ⊢ <;> linarith
        refine hih.trans ?_
        by_cases hm' : optTr.isMiss t <;>
          simp only [hm', ↓reduceIte, add_zero, zero_add] at hphiR hoptR <;> nlinarith [hkR]
      · let I' := insert t idxSet
        have hcard' : I'.card ≤ k := by
          dsimp only [I']; have h1 := Finset.card_insert_le t idxSet; omega
        have hlt' : ∀ i ∈ I', i.val < m + 1 := fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [t]
          · exact lt_trans (hlt_m i hi') (Nat.lt_succ_self m)
        have hinj' : Set.InjOn σ (I' : Set (Fin T)) := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · rfl
          · exact absurd ⟨y, hy', hxy.symm⟩ hhit
          · exact absurd ⟨x, hx', hxy⟩ hhit
          · exact hinj hx' hy' hxy
        have hcold' : I'.card < k → I'.image σ =
            (Finset.univ.filter fun s : Fin T ↦ s.val < m + 1).image σ := by
          intro _
          rw [Finset.image_insert, hcold hlt, hseen_succ]
        have hih := ih (m + 1) (by omega) I' hcard' lastMode (acc + 0) hlt' hinj' hcold'
        have hphi := hphi_step (I'.image σ) (by rw [Finset.image_insert])
        have hphiR : (phi ⟨m + 1, by omega⟩ I' : ℝ) ≤
            (phi ⟨m, by omega⟩ idxSet : ℝ) + (if optTr.isMiss t then (1 : ℝ) else 0) := by
          change ((I'.image σ \ optTr.cache t.succ).card : ℝ) ≤
            ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) + _
          have : ((I'.image σ \ optTr.cache t.succ).card : ℝ) ≤
              ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) +
                ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hphi
          by_cases hm' : optTr.isMiss t <;> simp [hm'] at this ⊢ <;> linarith
        have hoptR : (optRem m : ℝ) =
            (if optTr.isMiss t then (1 : ℝ) else 0) + (optRem (m + 1) : ℝ) := by
          have : (optRem m : ℝ) = ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) +
              (optRem (m + 1) : ℝ) := by exact_mod_cast hoptRem_step
          by_cases hm' : optTr.isMiss t <;> simp [hm'] at this ⊢ <;> linarith
        refine hih.trans ?_
        by_cases hm' : optTr.isMiss t <;>
          simp only [hm', ↓reduceIte, add_zero, zero_add] at hphiR hoptR <;> nlinarith [hkR]
      · have hfull : idxSet.card = k := le_antisymm hcard (Nat.le_of_not_lt hlt)
        have hne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
        have hrepl_inv : ∀ j ∈ idxSet,
            (insert t (idxSet.erase j)).card ≤ k ∧
            (∀ i ∈ insert t (idxSet.erase j), i.val < m + 1) ∧
            Set.InjOn σ ((insert t (idxSet.erase j) : Finset (Fin T)) : Set (Fin T)) ∧
            ((insert t (idxSet.erase j)).card < k →
              (insert t (idxSet.erase j)).image σ =
                (Finset.univ.filter fun s : Fin T ↦ s.val < m + 1).image σ) := by
          intro j hj
          refine ⟨?_, fun i hi ↦ ?_, ?_, fun hlt_k ↦ ?_⟩
          · have h1 := Finset.card_insert_le t (idxSet.erase j)
            have h2 := Finset.card_erase_add_one hj; omega
          · rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp [t]
            · exact lt_trans (hlt_m i (Finset.mem_of_mem_erase hi')) (Nat.lt_succ_self m)
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · rfl
            · exact absurd ⟨y, Finset.mem_of_mem_erase hy', hxy.symm⟩ hhit
            · exact absurd ⟨x, Finset.mem_of_mem_erase hx', hxy⟩ hhit
            · exact hinj (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
          · have ht_not : t ∉ idxSet.erase j := fun hm ↦
              Nat.lt_irrefl m (hlt_m t (Finset.mem_of_mem_erase hm))
            have h1 := Finset.card_insert_of_notMem ht_not
            have h2 := Finset.card_erase_add_one hj
            omega
        have hoptR : (optRem m : ℝ) =
            (if optTr.isMiss t then (1 : ℝ) else 0) + (optRem (m + 1) : ℝ) := by
          have : (optRem m : ℝ) = ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) +
              (optRem (m + 1) : ℝ) := by exact_mod_cast hoptRem_step
          by_cases hm' : optTr.isMiss t <;> simp [hm'] at this ⊢ <;> linarith
        cases EvictMode.ofLast (lastMode (σ t)) with
        | blindOracle =>
          dsimp only
          let j := blindOracleChoice ω idxSet hne
          have hj := blindOracleChoice_mem ω idxSet hne
          obtain ⟨hc', h1, h2, h3⟩ := hrepl_inv j hj
          have hih := ih (m + 1) (by omega) (insert t (idxSet.erase j)) hc'
            (Function.update lastMode (σ j) (some .blindOracle)) (acc + 0) h1 h2 h3
          have hsub_img :
              (insert t (idxSet.erase j)).image σ ⊆ insert (σ t) (idxSet.image σ) := by
            rw [Finset.image_insert]
            exact Finset.insert_subset_insert _
              (Finset.image_subset_image (Finset.erase_subset _ _))
          have hphi := hphi_step ((insert t (idxSet.erase j)).image σ) hsub_img
          have hphiR : (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j)) : ℝ) ≤
              (phi ⟨m, by omega⟩ idxSet : ℝ) + (if optTr.isMiss t then (1 : ℝ) else 0) := by
            have hcast_p : (((insert t (idxSet.erase j)).image σ \ optTr.cache t.succ).card : ℝ) ≤
                ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) +
                  ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hphi
            change (((insert t (idxSet.erase j)).image σ \ optTr.cache t.succ).card : ℝ) ≤
              ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) + _
            by_cases hm' : optTr.isMiss t <;> simp [hm'] at hcast_p ⊢ <;> linarith
          refine hih.trans ?_
          by_cases hm' : optTr.isMiss t <;>
            simp only [hm', ↓reduceIte, add_zero, zero_add] at hphiR hoptR <;> nlinarith [hkR]
        | corrector =>
          dsimp only
          let j := correctorChoice ω t idxSet hne
          have hj := correctorChoice_mem ω t idxSet hne
          obtain ⟨hc', h1, h2, h3⟩ := hrepl_inv j hj
          have hih := ih (m + 1) (by omega) (insert t (idxSet.erase j)) hc'
            (Function.update lastMode (σ j) (some .corrector)) (acc + 0) h1 h2 h3
          have hsub_img :
              (insert t (idxSet.erase j)).image σ ⊆ insert (σ t) (idxSet.image σ) := by
            rw [Finset.image_insert]
            exact Finset.insert_subset_insert _
              (Finset.image_subset_image (Finset.erase_subset _ _))
          have hphi := hphi_step ((insert t (idxSet.erase j)).image σ) hsub_img
          have hphiR : (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j)) : ℝ) ≤
              (phi ⟨m, by omega⟩ idxSet : ℝ) + (if optTr.isMiss t then (1 : ℝ) else 0) := by
            have hcast_p : (((insert t (idxSet.erase j)).image σ \ optTr.cache t.succ).card : ℝ) ≤
                ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) +
                  ((if optTr.isMiss t then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hphi
            change (((insert t (idxSet.erase j)).image σ \ optTr.cache t.succ).card : ℝ) ≤
              ((idxSet.image σ \ optTr.cache t.castSucc).card : ℝ) + _
            by_cases hm' : optTr.isMiss t <;> simp [hm'] at hcast_p ⊢ <;> linarith
          refine hih.trans ?_
          by_cases hm' : optTr.isMiss t <;>
            simp only [hm', ↓reduceIte, add_zero, zero_add] at hphiR hoptR <;> nlinarith [hkR]
        | randomAlg =>
          dsimp only
          have hstep_ih : (1 / (idxSet.card : ℝ)) *
              ∑ j ∈ idxSet.attach,
                alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 rem (m + 1) (by omega)
                  (insert t (idxSet.erase j.1)) (hrepl_inv j.1 j.2).1
                  (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + 1) ≤
              acc + 1 + ((k : ℝ) + 1) * (optRem (m + 1) : ℝ) +
                ∑ j ∈ idxSet.attach,
                  (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) := by
            have hsum_le : (∑ j ∈ idxSet.attach,
                alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 rem (m + 1) (by omega)
                  (insert t (idxSet.erase j.1)) (hrepl_inv j.1 j.2).1
                  (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + 1)) ≤
                ∑ j ∈ idxSet.attach,
                  (acc + 1 +
                    (k : ℝ) * (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) +
                    ((k : ℝ) + 1) * (optRem (m + 1) : ℝ)) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              obtain ⟨hc', h1, h2, h3⟩ := hrepl_inv j.1 j.2
              exact ih (m + 1) (by omega) (insert t (idxSet.erase j.1)) hc' _ (acc + 1) h1 h2 h3
            calc (1 / (idxSet.card : ℝ)) *
                  ∑ j ∈ idxSet.attach,
                    alternatingOracleWeightExpFrom hk σ ω 0 0 1 0 rem (m + 1) (by omega)
                      (insert t (idxSet.erase j.1)) (hrepl_inv j.1 j.2).1
                      (Function.update lastMode (σ j.1) (some .randomAlg)) (acc + 1)
                ≤ (1 / (idxSet.card : ℝ)) *
                    ∑ j ∈ idxSet.attach,
                      (acc + 1 +
                        (k : ℝ) * (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) +
                        ((k : ℝ) + 1) * (optRem (m + 1) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by rw [hfull]; positivity)
              _ = acc + 1 + ((k : ℝ) + 1) * (optRem (m + 1) : ℝ) +
                    ∑ j ∈ idxSet.attach,
                      (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) := by
                  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
                    nsmul_eq_mul, ← Finset.mul_sum, hfull]
                  field_simp [hkR.ne']
                  ring
          refine hstep_ih.trans ?_
          by_cases hopt_miss : optTr.isMiss t
          · have hsum_phi : (∑ j ∈ idxSet.attach,
                (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ)) ≤
                (k : ℝ) * ((phi ⟨m, by omega⟩ idxSet : ℝ) + 1) := by
              calc (∑ j ∈ idxSet.attach,
                    (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ))
                  ≤ ∑ _j ∈ idxSet.attach, ((phi ⟨m, by omega⟩ idxSet : ℝ) + 1) := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    have hsub_img : (insert t (idxSet.erase j.1)).image σ ⊆
                        insert (σ t) (idxSet.image σ) := by
                      rw [Finset.image_insert]
                      exact Finset.insert_subset_insert _
                        (Finset.image_subset_image (Finset.erase_subset _ _))
                    have hp := hphi_step ((insert t (idxSet.erase j.1)).image σ) hsub_img
                    simp only [hopt_miss, ↓reduceIte] at hp
                    exact_mod_cast hp
                _ = (k : ℝ) * ((phi ⟨m, by omega⟩ idxSet : ℝ) + 1) := by
                    rw [Finset.sum_const, Finset.card_attach, hfull, nsmul_eq_mul]
            simp only [hopt_miss, ↓reduceIte] at hoptR
            nlinarith
          · have hhit_opt : ∃ a ∈ optTr.idxSet t.castSucc, σ a = σ t := by
              rw [optTr.isMiss_iff] at hopt_miss; push Not at hopt_miss; exact hopt_miss
            obtain ⟨a, ha, hσa⟩ := hhit_opt
            have hidx_opt := (optTr.step_hit t a ha hσa).2
            have hcache_opt_eq : optTr.cache t.succ = optTr.cache t.castSucc := by
              ext p; simp only [optTr.mem_cache_iff, hidx_opt, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨i, rfl | ⟨_, hi⟩, rfl⟩
                · exact ⟨a, ha, hσa⟩
                · exact ⟨i, hi, rfl⟩
              · rintro ⟨i, hi, rfl⟩
                by_cases hia : i = a
                · exact ⟨t, Or.inl rfl, hia ▸ hσa.symm⟩
                · exact ⟨i, Or.inr ⟨hia, hi⟩, rfl⟩
            have hopt_card : (optTr.cache t.castSucc).card = k := by
              rw [optTr.card_cache_eq, optTr.card_idxSet_eq_min_distinct t.castSucc]
              have hsub_seen : idxSet.image σ ⊆
                  (Finset.univ.filter fun s : Fin T ↦ s.val < t.castSucc.val).image σ :=
                Finset.image_subset_image fun i hi ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_m i hi⟩
              have hle_seen : k ≤ ((Finset.univ.filter fun s : Fin T ↦
                  s.val < t.castSucc.val).image σ).card := by
                calc k = idxSet.card := hfull.symm
                  _ = (idxSet.image σ).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ _ := Finset.card_le_card hsub_seen
              exact Nat.min_eq_left hle_seen
            have hB_card : (idxSet.image σ).card = k := by
              rw [Finset.card_image_of_injOn hinj, hfull]
            have hσt_in : σ t ∈ optTr.cache t.castSucc :=
              (optTr.mem_cache_iff _ _).mpr ⟨a, ha, hσa⟩
            have hσt_not : σ t ∉ idxSet.image σ := by
              intro hm; obtain ⟨j, hj, hσj⟩ := Finset.mem_image.mp hm; exact hhit ⟨j, hj, hσj⟩
            have hphi_pos : 1 ≤ phi ⟨m, by omega⟩ idxSet := by
              have h1 := Finset.card_sdiff_add_card_inter (idxSet.image σ) (optTr.cache t.castSucc)
              have h2 := Finset.card_sdiff_add_card_inter (optTr.cache t.castSucc) (idxSet.image σ)
              rw [Finset.inter_comm] at h2
              have h3 : 1 ≤ (optTr.cache t.castSucc \ idxSet.image σ).card :=
                Finset.card_pos.mpr ⟨σ t, Finset.mem_sdiff.mpr ⟨hσt_in, hσt_not⟩⟩
              change 1 ≤ (idxSet.image σ \ optTr.cache t.castSucc).card
              omega
            have hphi_each : ∀ j : {x // x ∈ idxSet},
                (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) ≤
                  (phi ⟨m, by omega⟩ idxSet : ℝ) -
                    if σ j.1 ∉ optTr.cache t.castSucc then 1 else 0 := by
              intro j
              have hC'_sub : (insert t (idxSet.erase j.1)).image σ \ optTr.cache t.succ ⊆
                  (idxSet.image σ \ optTr.cache t.castSucc).erase (σ j.1) := by
                intro p hp
                rw [hcache_opt_eq] at hp
                obtain ⟨hp_in, hp_not⟩ := Finset.mem_sdiff.mp hp
                rw [Finset.image_insert] at hp_in
                have hne_t : p ≠ σ t := fun h ↦ hp_not (h ▸ hσt_in)
                obtain ⟨i, hi, rfl⟩ :=
                  Finset.mem_image.mp ((Finset.mem_insert.mp hp_in).resolve_left hne_t)
                have hne_j : i ≠ j.1 := Finset.ne_of_mem_erase hi
                have hi_m := Finset.mem_of_mem_erase hi
                refine Finset.mem_erase.mpr ⟨fun hσeq ↦ hne_j (hinj hi_m j.2 hσeq),
                  Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i, hi_m, rfl⟩, hp_not⟩⟩
              by_cases hj_not : σ j.1 ∉ optTr.cache t.castSucc
              · simp only [hj_not, not_false_eq_true, ↓reduceIte]
                have hj_sdiff : σ j.1 ∈ idxSet.image σ \ optTr.cache t.castSucc :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩, hj_not⟩
                have hle_nat := Finset.card_le_card hC'_sub
                have her := Finset.card_erase_add_one hj_sdiff
                have hle' : phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) + 1 ≤
                    phi ⟨m, by omega⟩ idxSet := by
                  change ((insert t (idxSet.erase j.1)).image σ \ optTr.cache t.succ).card + 1 ≤
                    (idxSet.image σ \ optTr.cache t.castSucc).card
                  omega
                have hleR : (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ) + 1 ≤
                    (phi ⟨m, by omega⟩ idxSet : ℝ) := by exact_mod_cast hle'
                linarith
              · simp only [hj_not, ↓reduceIte, sub_zero]
                have hle_nat := (Finset.card_le_card hC'_sub).trans (Finset.card_erase_le)
                exact_mod_cast hle_nat
            have hcount_out : (idxSet.attach.filter fun j ↦
                σ j.1 ∉ optTr.cache t.castSucc).card = phi ⟨m, by omega⟩ idxSet := by
              have himg : (idxSet.attach.filter fun j ↦
                  σ j.1 ∉ optTr.cache t.castSucc).image (fun j ↦ σ j.1) =
                  idxSet.image σ \ optTr.cache t.castSucc := by
                ext p
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
                  Finset.mem_sdiff]
                constructor
                · rintro ⟨⟨i, hi⟩, hnot, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hnot⟩
                · rintro ⟨⟨i, hi, rfl⟩, hnot⟩; exact ⟨⟨i, hi⟩, hnot, rfl⟩
              change _ = (idxSet.image σ \ optTr.cache t.castSucc).card
              rw [← himg]
              refine (Finset.card_image_of_injOn fun x _ y _ hxy ↦ ?_).symm
              exact Subtype.ext (hinj x.2 y.2 hxy)
            have hsum_phi : (∑ j ∈ idxSet.attach,
                (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ)) ≤
                (k : ℝ) * (phi ⟨m, by omega⟩ idxSet : ℝ) - (phi ⟨m, by omega⟩ idxSet : ℝ) := by
              calc (∑ j ∈ idxSet.attach,
                    (phi ⟨m + 1, by omega⟩ (insert t (idxSet.erase j.1)) : ℝ))
                  ≤ ∑ j ∈ idxSet.attach, ((phi ⟨m, by omega⟩ idxSet : ℝ) -
                      if σ j.1 ∉ optTr.cache t.castSucc then 1 else 0) :=
                    Finset.sum_le_sum fun j _ ↦ hphi_each j
                _ = (∑ _j ∈ idxSet.attach, (phi ⟨m, by omega⟩ idxSet : ℝ)) -
                      ∑ j ∈ idxSet.attach,
                        if σ j.1 ∉ optTr.cache t.castSucc then (1 : ℝ) else 0 :=
                    Finset.sum_sub_distrib _ _
                _ = (k : ℝ) * (phi ⟨m, by omega⟩ idxSet : ℝ) - (phi ⟨m, by omega⟩ idxSet : ℝ) := by
                    rw [Finset.sum_const, Finset.card_attach, hfull, nsmul_eq_mul,
                      ← Finset.sum_filter, Finset.sum_const, hcount_out, nsmul_eq_mul, mul_one]
            have hphi_posR : (1 : ℝ) ≤ (phi ⟨m, by omega⟩ idxSet : ℝ) := by exact_mod_cast hphi_pos
            simp only [hopt_miss, ↓reduceIte, zero_add] at hoptR
            rw [hoptR]
            linarith
  have h0 := hgen T 0 (Nat.zero_add T) ∅ (Nat.zero_le k) (fun _ ↦ none) 0
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ ↦ by ext p; simp)
  have hphi0 : phi ⟨0, Nat.zero_lt_succ T⟩ ∅ = 0 := by simp [phi]
  have hopt0 : optRem 0 = opt hk σ := by
    rw [opt_eq, CacheTrace.obj_eq_card_filter]; unfold optRem
    exact congrArg Finset.card (by ext t; simp [optTr])
  rw [hphi0, hopt0] at h0
  rw [alternatingOracleExpectedRA_eq_weightExp]
  simpa using h0

/-- **Unconditional linear competitive bound for `AlternatingOracle`**:
For all `k ≥ 1`, `σ : Fin T → α`, and `ω : Fin T → ℝ`,
`E[OBJ_B] ≤ (3k + 4) · OPT`. -/
theorem alternatingOracle_expectedCost_le_linear (hk : 0 < k) (σ : Fin T → α) (ω : Fin T → ℝ) :
    alternatingOracleExpectedCost hk σ ω ≤ (3 * (k : ℝ) + 4) * (opt hk σ : ℝ) := by
  have hra := alternatingOracleExpectedRA_le hk σ ω
  rw [alternatingOracleExpectedCost_eq_tape]
  rw [alternatingOracleExpectedRA_eq_tape] at hra
  have hdet : expectedReal (rankTapePMF hk T)
        (fun q ↦ ((alternatingOracleTrace hk σ ω q).obj : ℝ)) ≤
      (opt hk σ : ℝ) + 3 * expectedReal (rankTapePMF hk T)
        (fun q ↦ (raEvictCount hk σ ω q : ℝ)) := by
    rw [expectedReal_eq_sum, expectedReal_eq_sum]
    calc ∑ q, ((rankTapePMF hk T) q).toReal * ((alternatingOracleTrace hk σ ω q).obj : ℝ)
        ≤ ∑ q, ((rankTapePMF hk T) q).toReal *
            ((opt hk σ : ℝ) + 3 * (raEvictCount hk σ ω q : ℝ)) := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact_mod_cast alternatingOracle_obj_le_opt_add_three_ra hk σ ω q
      _ = (∑ q, ((rankTapePMF hk T) q).toReal) * (opt hk σ : ℝ) +
            3 * ∑ q, ((rankTapePMF hk T) q).toReal * (raEvictCount hk σ ω q : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            mul_left_comm ((rankTapePMF hk T) _).toReal 3, ← Finset.mul_sum]
      _ = (opt hk σ : ℝ) +
            3 * ∑ q, ((rankTapePMF hk T) q).toReal * (raEvictCount hk σ ω q : ℝ) := by
          have hsum1 : ∑ q : Fin T → Fin k, ((rankTapePMF hk T) q).toReal = 1 := by
            have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            simp_rw [rankTapePMF_apply_toReal hk T]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            exact mul_inv_cancel₀ (pow_ne_zero T hkR.ne')
          rw [hsum1, one_mul]
  linarith

end LinearMartingale

end Papers.arxiv_2410_01760
