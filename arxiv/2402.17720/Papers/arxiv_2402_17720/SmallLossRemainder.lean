module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17720.SmallLoss

import PaperLib.Probability.Decision.OnlineRegret.TimeVaryingHedge
import Mathlib.Analysis.Complex.ExponentialBounds
import all Papers.arxiv_2402_17720.EpochAlternation
import all Papers.arxiv_2402_17720.SmallLoss

/-!
# Counterexample to the Printed Small-Loss Summation Index and Remainder Term

This module formalizes a compiling counterexample to the printed $z \ge 1$ lower summation index
and $O(\log L^* / \log m)$ additive remainder term in the unknown-$L^*$ doubling bound of
Siddhartha Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART approach to instance-optimal
online learning* (`arXiv:2402.17720v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.counterexample_thm5_printed_remainder`: refutation of the printed
  $z \ge 1$ summation index and $O(\log L^* / \log m)$ additive remainder across both
  `smallLossSmartRegretPolicy` and `smallLossSmartLossPolicy` on $m = 4$ experts, horizon $n = 19$,
  and $L^* = 1$.

## Source correspondence (`arXiv:2402.17720v1`)

- `extensions_arxiv.tex` & `appendix_arxiv.tex`:
  `Papers.arxiv_2402_17720.counterexample_thm5_printed_remainder` (paired with the repaired
  theorems `onlineRegret_smallLossSmartRegret_le` and `onlineRegret_smallLossSmartLoss_le` in
  `Papers.arxiv_2402_17720.SmallLoss`).

## Formalization Notes

- `extensions_arxiv.tex`: starting the epoch sum at $z = 1$ omits
  epoch $z = 0$ ($L_0^* = \log m$), and writing the additive remainder as $O(\log L^* / \log m)$
  vanishes at $L^* = 1$, where epoch $z = 0$ incurs non-vanishing FTL and Phase-2 regret.
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators
open Convexity Finset ProbabilityTheory

/-! ### Counterexample to the Printed Summation Index ($z \ge 1$) and Remainder Term -/

section PrintedRemainderCounterexample

private noncomputable def ceU : ℝ := 2 * Real.log 4
private noncomputable def ceG : ℝ := (13 / 12 : ℝ) * (ceU + 1)
private noncomputable def ceBound (x : ℝ) : ℝ :=
  if x ≤ ceU then ceG else ceG + 2 + 2 * Real.sqrt (x * Real.log 4) + 9 * Real.log 4

private lemma ceBound_mono : Monotone ceBound := fun x y hxy ↦ by
  have hlog : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
  by_cases hx : x ≤ ceU <;> by_cases hy : y ≤ ceU
  · simp [ceBound, hx, hy]
  · simp only [ceBound, hx, ↓reduceIte, hy]
    have : 0 ≤ 2 * Real.sqrt (y * Real.log 4) + 9 * Real.log 4 := by positivity
    linarith
  · exfalso; exact hx (hxy.trans hy)
  · simp only [ceBound, hx, ↓reduceIte, hy]
    linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hxy hlog)]

private noncomputable def activeSubSet (u : ℕ → Fin 4 → ℝ) (t : ℕ) : Finset (Fin 4) :=
  @Finset.filter (Fin 4) (fun e ↦ cumExpertLoss u t e ≤ ceU)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp]
private lemma mem_activeSubSet {u : ℕ → Fin 4 → ℝ} {t : ℕ} {e : Fin 4} :
    e ∈ activeSubSet u t ↔ cumExpertLoss u t e ≤ ceU := by
  simp [activeSubSet]

private noncomputable def ceHedgeStart (u : ℕ → Fin 4 → ℝ) : ℕ → Option ℕ
  | 0 => none
  | t + 1 => match ceHedgeStart u t with
    | some k => some k
    | none => if (activeSubSet u (t + 1)).Nonempty then none else some (t + 1)

private noncomputable def cePolicySeq (u : ℕ → Fin 4 → ℝ) (t : ℕ) :
    Convexity.StdSimplex ℝ (Fin 4) :=
  match ceHedgeStart u t with
  | none =>
    if h : (activeSubSet u t).Nonempty then StdSimplex.subBarycenter (activeSubSet u t) h
    else StdSimplex.single 0
  | some t0 => pmfToStdSimplex (timeVaryingHedgeForecaster (uniformPMF (Fin 4))
      (fun s e ↦ u (t0 + s) e) (t - t0))

private noncomputable def activeUniformThenHedge (k : ℕ) :
    Fin k → (Fin k → Convexity.StdSimplex ℝ (Fin 4) → ℝ) → Convexity.StdSimplex ℝ (Fin 4) :=
  fun t ℓ ↦ cePolicySeq (fun s e ↦ if hs : s < k then ℓ ⟨s, hs⟩ (StdSimplex.single e) else 0) t.1

private lemma activeSubSet_congr {u₁ u₂ : ℕ → Fin 4 → ℝ} {t : ℕ} (h : ∀ s < t, u₁ s = u₂ s) :
    activeSubSet u₁ t = activeSubSet u₂ t := by
  ext e
  simp only [mem_activeSubSet, cumExpertLoss_congr h e]

private lemma ceHedgeStart_congr {u₁ u₂ : ℕ → Fin 4 → ℝ} {t : ℕ} (h : ∀ s < t, u₁ s = u₂ s) :
    ceHedgeStart u₁ t = ceHedgeStart u₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ s < t, u₁ s = u₂ s := fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    change (match ceHedgeStart u₁ t with | some k => some k | none => _) =
      match ceHedgeStart u₂ t with | some k => some k | none => _
    rw [ih hp]
    cases ceHedgeStart u₂ t with
    | some _ => rfl
    | none => rw [activeSubSet_congr h]

private lemma ceHedgeStart_le_self {u : ℕ → Fin 4 → ℝ} :
    ∀ t k, ceHedgeStart u t = some k → k ≤ t := by
  intro t
  induction t with
  | zero => intro _ h; nomatch h
  | succ t ih =>
    intro k h; simp only [ceHedgeStart] at h
    rcases hp : ceHedgeStart u t with _ | m
    · rw [hp] at h
      by_cases hs : (activeSubSet u (t + 1)).Nonempty
      · simp [hs] at h
      · simp only [hs, ↓reduceIte, Option.some.injEq] at h; omega
    · rw [hp] at h; injection h with h; subst h; exact (ih m hp).trans (Nat.le_succ t)

private lemma cePolicySeq_congr {u₁ u₂ : ℕ → Fin 4 → ℝ} {t : ℕ} (h : ∀ s < t, u₁ s = u₂ s) :
    cePolicySeq u₁ t = cePolicySeq u₂ t := by
  simp only [cePolicySeq, ceHedgeStart_congr h, activeSubSet_congr h]
  cases hst : ceHedgeStart u₂ t with
  | none => rfl
  | some t0 =>
    have ht0 : t0 ≤ t := ceHedgeStart_le_self t t0 hst
    apply congrArg pmfToStdSimplex
    refine timeVaryingHedgeForecaster_congr _ fun s hs ↦ ?_
    exact h (t0 + s) (by omega)

private lemma isAnytimePolicy_activeUniformThenHedge : IsAnytimePolicy activeUniformThenHedge := by
  intro k₁ k₂ t h₁ h₂ ℓ₁ ℓ₂ h
  refine cePolicySeq_congr fun s hs ↦ ?_
  have hs1 : s < k₁ := hs.trans h₁; have hs2 : s < k₂ := hs.trans h₂
  ext e; simp only [hs1, ↓reduceDIte, hs2, h s hs1 hs2 hs]

private lemma activeSubSet_anti {u : ℕ → Fin 4 → ℝ} (hu_nn : ∀ t e, 0 ≤ u t e) {a b : ℕ}
    (hab : a ≤ b) : activeSubSet u b ⊆ activeSubSet u a := by
  intro e he
  rw [mem_activeSubSet] at he ⊢
  have hle : cumExpertLoss u a e ≤ cumExpertLoss u b e := by
    simp only [cumExpertLoss_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ hu_nn _ _
  linarith

private lemma ceHedgeStart_spec {u : ℕ → Fin 4 → ℝ} (hu_nn : ∀ t e, 0 ≤ u t e) :
    ∀ t, (ceHedgeStart u t = none ↔ (activeSubSet u t).Nonempty) ∧
      (∀ k, ceHedgeStart u t = some k →
        k ≤ t ∧ ¬ (activeSubSet u k).Nonempty ∧ ∀ s < k, (activeSubSet u s).Nonempty) := by
  have hlog : 0 < ceU := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4); dsimp [ceU]; linarith
  intro t
  induction t with
  | zero =>
    refine ⟨⟨fun _ ↦ ⟨0, mem_activeSubSet.mpr (by simp [hlog.le])⟩, fun _ ↦ rfl⟩,
      fun _ h ↦ by simp [ceHedgeStart] at h⟩
  | succ t ih =>
    rcases ih with ⟨ih_none, ih_some⟩
    dsimp only [ceHedgeStart]
    rcases hp : ceHedgeStart u t with _ | k
    · have hne_t := ih_none.mp hp
      dsimp only
      split_ifs with hs
      · exact ⟨⟨fun _ ↦ hs, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
      · refine ⟨⟨(fun h ↦ by cases h), fun h ↦ absurd h hs⟩, fun k' hk' ↦ ?_⟩
        injection hk' with hk'; subst hk'
        exact ⟨le_rfl, hs, fun s hs' ↦
          hne_t.mono (activeSubSet_anti hu_nn (Nat.lt_succ_iff.mp hs'))⟩
    · obtain ⟨hkt, hne_k, hlt_k⟩ := ih_some k hp
      have hne_t : ¬ (activeSubSet u t).Nonempty := fun h ↦ by
        have := ih_none.mpr h; rw [hp] at this; cases this
      have hne_s : ¬ (activeSubSet u (t + 1)).Nonempty := fun h ↦
        hne_t (h.mono (activeSubSet_anti hu_nn (Nat.le_succ t)))
      dsimp only
      refine ⟨⟨(fun h ↦ by cases h), fun h ↦ absurd h hne_s⟩, fun k' hk' ↦ ?_⟩
      injection hk' with hk'; subst hk'
      exact ⟨hkt.trans (Nat.le_succ t), hne_k, hlt_k⟩

private lemma activeSubSet_sum_step {u : ℕ → Fin 4 → ℝ} (hu : ∀ t e, u t e ∈ Set.Icc 0 1)
    {T : Finset ℕ} {e : Fin 4} (hsub : ∀ t ∈ T, e ∈ activeSubSet u t) :
    ∑ t ∈ T, u t e ≤ ceU + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); dsimp [ceU]; linarith
  · obtain ⟨tLast, htLast, htMax⟩ := Finset.exists_max_image T id hne
    have he := mem_activeSubSet.mp (hsub tLast htLast)
    have hsplit : ∑ t ∈ T, u t e = u tLast e + ∑ t ∈ T.erase tLast, u t e :=
      (Finset.add_sum_erase T (fun t ↦ u t e) htLast).symm
    have hle1 : ∑ t ∈ T.erase tLast, u t e ≤ cumExpertLoss u tLast e := by
      rw [cumExpertLoss_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
        rw [Finset.mem_erase] at ht
        exact Finset.mem_range.mpr (lt_of_le_of_ne (htMax t ht.2) ht.1)) fun _ _ _ ↦ (hu _ _).1
    linarith [(hu tLast e).2]

private lemma activeSubSet_barycenter_aux (u : ℕ → Fin 4 → ℝ) (hu : ∀ t e, u t e ∈ Set.Icc 0 1)
    (M : ℕ) (extra : Finset (Fin 4)) (hextra : ∀ t < M, extra ⊆ activeSubSet u t) :
    ∀ c (F : Finset (Fin 4)), F.card = c → Disjoint extra F →
      ∑ e ∈ F, ∑ t ∈ Finset.range M with e ∈ activeSubSet u t,
        ((activeSubSet u t).card : ℝ)⁻¹ * u t e ≤
      (∑ j ∈ Finset.range c, ((extra.card + j + 1 : ℕ) : ℝ)⁻¹) * (ceU + 1) := by
  intro c
  induction c with
  | zero => intro F hc _; obtain rfl : F = ∅ := Finset.card_eq_zero.mp hc; simp
  | succ c ih =>
    intro F hc hdisj
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let cnt (e : Fin 4) : ℕ :=
      (Finset.filter (fun t ↦ e ∈ activeSubSet u t) (Finset.range M)).card
    obtain ⟨e0, he0F, he0min⟩ := Finset.exists_min_image F cnt hFne
    have hsubset : ∀ t < M, e0 ∈ activeSubSet u t → extra ∪ F ⊆ activeSubSet u t := by
      intro t htM he0 x hx
      rcases Finset.mem_union.mp hx with hxe | hxF
      · exact hextra t htM hxe
      · have hle := he0min x hxF
        by_contra hxnot
        have hsub : Finset.filter (fun s ↦ x ∈ activeSubSet u s) (Finset.range M) ⊂
            Finset.filter (fun s ↦ e0 ∈ activeSubSet u s) (Finset.range M) := by
          rw [Finset.ssubset_iff_of_subset fun s hs ↦ ?_]
          · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htM, he0⟩,
              fun hs' ↦ hxnot (Finset.mem_filter.mp hs').2⟩
          · simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
            refine ⟨hs.1, ?_⟩
            by_contra he0not
            rcases le_total t s with hts | hst
            · exact absurd (activeSubSet_anti (fun a b ↦ (hu a b).1) hts hs.2) hxnot
            · exact absurd (activeSubSet_anti (fun a b ↦ (hu a b).1) hst he0) he0not
        have hlt : cnt x < cnt e0 := Finset.card_lt_card hsub
        exact absurd hle (not_le_of_gt hlt)
    have he0_sum : ∑ t ∈ Finset.range M with e0 ∈ activeSubSet u t,
        ((activeSubSet u t).card : ℝ)⁻¹ * u t e0 ≤
        ((extra.card + c + 1 : ℕ) : ℝ)⁻¹ * (ceU + 1) := by
      have hcard_pos : (0 : ℝ) < ((extra.card + F.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < extra.card + F.card)
      have hpt : ∀ t ∈ Finset.filter (fun t ↦ e0 ∈ activeSubSet u t) (Finset.range M),
          ((activeSubSet u t).card : ℝ)⁻¹ * u t e0 ≤
          ((extra.card + F.card : ℕ) : ℝ)⁻¹ * u t e0 := fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have hle_c : extra.card + F.card ≤ (activeSubSet u t).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (hsubset t ht.1 ht.2)
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (by exact_mod_cast (by omega : 0 < (activeSubSet u t).card)) hcard_pos).mpr
            (by exact_mod_cast hle_c)) (hu t e0).1
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.mul_sum, hc, show extra.card + (c + 1) = extra.card + c + 1 by omega]
      exact mul_le_mul_of_nonneg_left
        (activeSubSet_sum_step hu fun _ ht ↦ (Finset.mem_filter.mp ht).2) (by positivity)
    have ih' := ih (F.erase e0) (by rw [Finset.card_erase_of_mem he0F, hc]; omega)
      (hdisj.mono_right (Finset.erase_subset _ _))
    rw [← Finset.add_sum_erase F _ he0F, Finset.sum_range_succ, add_mul]
    linarith

private lemma activeSubSet_phase1_loss_le (u : ℕ → Fin 4 → ℝ) (hu : ∀ t e, u t e ∈ Set.Icc 0 1)
    (M : ℕ) (extra : Finset (Fin 4)) (hextra : ∀ t < M, extra ⊆ activeSubSet u t) :
    ∑ t ∈ Finset.range M,
      (∑ e ∈ activeSubSet u t, ((activeSubSet u t).card : ℝ)⁻¹ * u t e) ≤
      (∑ t ∈ Finset.range M, ∑ e ∈ extra, ((activeSubSet u t).card : ℝ)⁻¹ * u t e) +
      (∑ j ∈ Finset.range (Finset.univ \ extra).card,
        ((extra.card + j + 1 : ℕ) : ℝ)⁻¹) * (ceU + 1) := by
  have hswap : ∑ t ∈ Finset.range M,
      (∑ e ∈ activeSubSet u t, ((activeSubSet u t).card : ℝ)⁻¹ * u t e) =
      ∑ e : Fin 4, ∑ t ∈ Finset.range M with e ∈ activeSubSet u t,
        ((activeSubSet u t).card : ℝ)⁻¹ * u t e := by
    calc ∑ t ∈ Finset.range M, ∑ e ∈ activeSubSet u t, ((activeSubSet u t).card : ℝ)⁻¹ * u t e
        = ∑ t ∈ Finset.range M, ∑ e : Fin 4,
            if e ∈ activeSubSet u t then ((activeSubSet u t).card : ℝ)⁻¹ * u t e else 0 :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
      _ = ∑ e : Fin 4, ∑ t ∈ Finset.range M,
            if e ∈ activeSubSet u t then ((activeSubSet u t).card : ℝ)⁻¹ * u t e else 0 :=
          Finset.sum_comm
      _ = ∑ e : Fin 4, ∑ t ∈ Finset.range M with e ∈ activeSubSet u t,
            ((activeSubSet u t).card : ℝ)⁻¹ * u t e :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.sum_filter _ _).symm
  rw [hswap, ← Finset.sum_sdiff (Finset.subset_univ extra)]
  have h1 : (∑ e ∈ extra, ∑ t ∈ Finset.range M with e ∈ activeSubSet u t,
      ((activeSubSet u t).card : ℝ)⁻¹ * u t e) =
      ∑ t ∈ Finset.range M, ∑ e ∈ extra, ((activeSubSet u t).card : ℝ)⁻¹ * u t e := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact fun ht ↦ hextra t ht he
  have h2 := activeSubSet_barycenter_aux u hu M extra hextra (Finset.univ \ extra).card
    (Finset.univ \ extra) rfl disjoint_sdiff_self_right
  linarith

private lemma activeUniformThenHedge_bound (k : ℕ) (u : Fin k → Fin 4 → ℝ)
    (hu : ∀ t e, u t e ∈ Set.Icc 0 1) :
    onlineRegret (activeUniformThenHedge k) (fun t ↦ simplexLinearLoss (u t)) ≤
      ceBound (bestExpertLoss u) := by
  classical
  let uExt : ℕ → Fin 4 → ℝ := fun s e ↦ if hs : s < k then u ⟨s, hs⟩ e else 0
  have huExt : ∀ s e, uExt s e ∈ Set.Icc 0 1 := fun s e ↦ by
    dsimp only [uExt]
    split_ifs with hs
    · exact hu ⟨s, hs⟩ e
    · simp
  have hℓ_eq : (fun s e ↦ if hs : s < k then simplexLinearLoss (u ⟨s, hs⟩)
      (StdSimplex.single e) else 0) = uExt := by
    ext s e; by_cases hs : s < k <;> simp [uExt, hs, simplexLinearLoss_single]
  have hloss_eq : learnerLoss (activeUniformThenHedge k) (fun t ↦ simplexLinearLoss (u t)) =
      ∑ t ∈ Finset.range k, simplexLinearLoss (uExt t) (cePolicySeq uExt t) := by
    rw [learnerLoss_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [activeUniformThenHedge, hℓ_eq, uExt, t.2, ↓reduceDIte]
  have hbest_eq : bestExpertLoss u =
      Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss uExt k) := by
    rw [bestExpertLoss_def]; congr 1; ext e
    rw [cumExpertLoss_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [uExt, t.2]
  have hlog : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
  have hU_pos : 0 < ceU := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4); dsimp [ceU]; linarith
  obtain ⟨eStar, _, heStar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (cumExpertLoss uExt k)
  rw [onlineRegret_def, hloss_eq, ← bestExpertLoss_eq_optPrefixLoss, hbest_eq, heStar]
  have hspec := ceHedgeStart_spec (fun s e ↦ (huExt s e).1)
  by_cases hkU : cumExpertLoss uExt k eStar ≤ ceU
  · have heStar_mem : ∀ t ≤ k, eStar ∈ activeSubSet uExt t := fun t ht ↦ by
      rw [mem_activeSubSet]
      have hle : cumExpertLoss uExt t eStar ≤ cumExpertLoss uExt k eStar := by
        simp only [cumExpertLoss_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
          fun _ _ _ ↦ (huExt _ _).1
      linarith
    have hnone_all : ∀ t < k, ceHedgeStart uExt t = none := fun t ht ↦
      (hspec t).1.mpr ⟨eStar, heStar_mem t ht.le⟩
    have hpol : ∑ t ∈ Finset.range k, simplexLinearLoss (uExt t) (cePolicySeq uExt t) =
        ∑ t ∈ Finset.range k, ∑ e ∈ activeSubSet uExt t,
          ((activeSubSet uExt t).card : ℝ)⁻¹ * uExt t e := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      have hne : (activeSubSet uExt t).Nonempty := ⟨eStar, heStar_mem t ht'.le⟩
      simp only [cePolicySeq, hnone_all t ht', dite_eq_left_of_eq_true (eq_true hne)]
      exact simplexLinearLoss_subBarycenter_eq _ hne _
    have hph := activeSubSet_phase1_loss_le uExt huExt k {eStar}
      fun t ht ↦ Finset.singleton_subset_iff.mpr (heStar_mem t ht.le)
    have hsing : (∑ t ∈ Finset.range k, ∑ e ∈ ({eStar} : Finset (Fin 4)),
        ((activeSubSet uExt t).card : ℝ)⁻¹ * uExt t e) ≤ cumExpertLoss uExt k eStar := by
      rw [cumExpertLoss_def]; refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [Finset.sum_singleton]
      have hpos : 1 ≤ (activeSubSet uExt t).card :=
        Finset.card_pos.mpr ⟨eStar, heStar_mem t (Finset.mem_range.mp ht).le⟩
      have hinv : ((activeSubSet uExt t).card : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
      exact mul_le_of_le_one_left (huExt t eStar).1 hinv
    have hcard_sdiff : (Finset.univ \ ({eStar} : Finset (Fin 4))).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton]
    rw [hcard_sdiff, Finset.card_singleton] at hph
    have hharm' : (∑ j ∈ Finset.range 3, ((1 + j + 1 : ℕ) : ℝ)⁻¹) = (13 / 12 : ℝ) := by
      simp [Finset.sum_range_succ]; norm_num
    rw [hharm'] at hph
    have hce : ceBound (cumExpertLoss uExt k eStar) = ceG := by simp [ceBound, hkU]
    rw [hce, ceG]; linarith
  · have hgtU : ceU < cumExpertLoss uExt k eStar := lt_of_not_ge hkU
    have hne_empty_k : ¬ (activeSubSet uExt k).Nonempty := by
      rintro ⟨e, he⟩; rw [mem_activeSubSet] at he
      have : cumExpertLoss uExt k eStar ≤ cumExpertLoss uExt k e :=
        heStar.symm ▸ Finset.inf'_le (cumExpertLoss uExt k) (Finset.mem_univ e)
      linarith
    obtain ⟨t0, ht0_k, hnot_t0, hlt_t0⟩ :
        ∃ t0 ≤ k, ¬ (activeSubSet uExt t0).Nonempty ∧
          ∀ s < t0, (activeSubSet uExt s).Nonempty := by
      cases hk_st : ceHedgeStart uExt k with
      | none => exact absurd ((hspec k).1.mp hk_st) hne_empty_k
      | some t0 => exact ⟨t0, (hspec k).2 t0 hk_st⟩
    have hsplit : ∑ t ∈ Finset.range k, simplexLinearLoss (uExt t) (cePolicySeq uExt t) =
        (∑ t ∈ Finset.range t0, simplexLinearLoss (uExt t) (cePolicySeq uExt t)) +
        ∑ t ∈ Finset.Ico t0 k, simplexLinearLoss (uExt t) (cePolicySeq uExt t) := by
      rw [← Finset.sum_range_add_sum_Ico _ ht0_k]
    have hp1 : ∑ t ∈ Finset.range t0, simplexLinearLoss (uExt t) (cePolicySeq uExt t) =
        ∑ t ∈ Finset.range t0, ∑ e ∈ activeSubSet uExt t,
          ((activeSubSet uExt t).card : ℝ)⁻¹ * uExt t e := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      have hnone : ceHedgeStart uExt t = none := (hspec t).1.mpr (hlt_t0 t ht')
      simp only [cePolicySeq, hnone, dite_eq_left_of_eq_true (eq_true (hlt_t0 t ht'))]
      exact simplexLinearLoss_subBarycenter_eq _ (hlt_t0 t ht') _
    have hp1_le := activeSubSet_phase1_loss_le uExt huExt t0 ∅ fun _ _ ↦ Finset.empty_subset _
    have hharm4 : (∑ j ∈ Finset.range (Finset.univ \ (∅ : Finset (Fin 4))).card,
        ((j + 1 : ℕ) : ℝ)⁻¹) = (25 / 12 : ℝ) := by
      rw [Finset.sdiff_empty, Finset.card_fin]; simp [Finset.sum_range_succ]; norm_num
    simp only [Finset.sum_empty, Finset.sum_const_zero, zero_add, Finset.card_empty] at hp1_le
    rw [hharm4] at hp1_le
    have hsome_ge : ∀ t, t0 ≤ t → ceHedgeStart uExt t = some t0 := fun t ht ↦ by
      by_contra hne
      cases hs : ceHedgeStart uExt t with
      | none =>
        exact hnot_t0
          (((hspec t).1.mp hs).mono (activeSubSet_anti (fun a b ↦ (huExt a b).1) ht))
      | some k' =>
        have hk' := (hspec t).2 k' hs
        have heq : k' = t0 := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact hk'.2.1 ((hlt_t0 k' hlt).mono (le_refl _))
          · exact hnot_t0 ((hk'.2.2 t0 hgt).mono le_rfl)
        exact hne (hs ▸ congrArg some heq)
    let suf := fun s e ↦ uExt (t0 + s) e
    have hp2_eq : ∑ t ∈ Finset.Ico t0 k, simplexLinearLoss (uExt t) (cePolicySeq uExt t) =
        cumLearnerLoss suf (timeVaryingHedgeForecaster (uniformPMF (Fin 4)) suf) (k - t0) := by
      rw [cumLearnerLoss_def]
      refine Finset.sum_bij (fun t _ ↦ t - t0)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
        (fun a ha b hb hab ↦ by
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun s hs ↦ ⟨t0 + s, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hs; omega⟩,
          Nat.add_sub_cancel_left _ _⟩)
        (fun t ht ↦ by
          have ht' := Finset.mem_Ico.mp ht
          simp only [cePolicySeq, hsome_ge t ht'.1, simplexLinearLoss_def,
            pmfToStdSimplex_weights_apply, suf, Nat.add_sub_cancel' ht'.1])
    have hhedge := externalRegret_timeVaryingHedgeForecaster_uniformPMF_le (T := k - t0)
      (ℓ := suf) fun s _ e ↦ huExt (t0 + s) e
    rw [externalRegret_def] at hhedge
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hhedge
    have hsuf_eStar : Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss suf (k - t0)) ≤
        cumExpertLoss suf (k - t0) eStar :=
      Finset.inf'_le _ (Finset.mem_univ eStar)
    have hce_pre : ceU < cumExpertLoss uExt t0 eStar := by
      by_contra hle; exact hnot_t0 ⟨eStar, mem_activeSubSet.mpr (not_lt.mp hle)⟩
    have hsplit_eStar : cumExpertLoss uExt k eStar =
        cumExpertLoss uExt t0 eStar + cumExpertLoss suf (k - t0) eStar := by
      simp only [cumExpertLoss_def, suf, ← Finset.sum_range_add_sum_Ico _ ht0_k]
      congr 1
      exact Finset.sum_bij (fun t _ ↦ t - t0)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht; omega))
        (fun a ha b hb h ↦ by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun s hs ↦ ⟨t0 + s, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hs; omega⟩,
          Nat.add_sub_cancel_left _ _⟩)
        (fun t ht ↦ by rw [Nat.add_sub_cancel' (Finset.mem_Ico.mp ht).1])
    have hsqrt_le : Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (cumExpertLoss suf (k - t0)) *
        Real.log 4) ≤
        Real.sqrt (cumExpertLoss uExt k eStar * Real.log 4) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hlog)
      have : 0 ≤ cumExpertLoss uExt t0 eStar := by
        rw [cumExpertLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ (huExt _ _).1
      linarith
    have hce : ceBound (cumExpertLoss uExt k eStar) =
        ceG + 2 + 2 * Real.sqrt (cumExpertLoss uExt k eStar * Real.log 4) + 9 * Real.log 4 := by
      simp [ceBound, not_le.mpr hgtU]
    rw [hce, ceG]; linarith

private noncomputable def ceVec (t : Fin 19) (e : Fin 4) : ℝ :=
  if t.1 = 0 then ![0, 1 / 100, 2 / 100, 3 / 100] e
  else if t.1 = 1 then ![99 / 100, 0, 0, 0] e
  else if t.1 = 2 then ![0, 99 / 100, 0, 0] e
  else if t.1 = 3 then ![0, 0, 98 / 100, 0] e
  else if t.1 = 4 then ![0, 0, 0, 97 / 100] e
  else if t.1 = 5 then ![1, 0, 0, 0] e
  else if t.1 = 6 then ![0, 1, 1, 0] e
  else if t.1 < 10 then ![9 / 10, 0, 0, 0] e
  else if t.1 = 10 then ![1, 0, 0, 0] e
  else if t.1 < 14 then ![0, 9 / 10, 0, 0] e
  else if t.1 = 14 then ![0, 1, 0, 0] e
  else if t.1 < 18 then ![0, 0, 9 / 10, 0] e
  else ![0, 0, 1, 0] e

private lemma ceVec_mem_Icc (t : Fin 19) (e : Fin 4) : ceVec t e ∈ Set.Icc 0 1 := by
  fin_cases t <;> fin_cases e <;> simp [ceVec] <;> norm_num

private lemma ceVec_bestExpertLoss : bestExpertLoss ceVec = 1 := by
  have hsum : ∀ e : Fin 4, ∑ t : Fin 19, ceVec t e =
      ![569 / 100, 57 / 10, 57 / 10, 1] e := by
    intro e; fin_cases e <;> simp [Fin.sum_univ_succ, ceVec] <;> norm_num
  rw [bestExpertLoss_def]
  refine le_antisymm ?_ ?_
  · calc Finset.univ.inf' Finset.univ_nonempty (fun e ↦ ∑ t : Fin 19, ceVec t e)
        ≤ ∑ t : Fin 19, ceVec t 3 := Finset.inf'_le _ (Finset.mem_univ 3)
      _ = 1 := by rw [hsum 3]; simp
  · rw [Finset.le_inf'_iff]; intro e _; rw [hsum e]; fin_cases e <;> norm_num

private lemma ce_log_bounds :
    (138 / 100 : ℝ) < Real.log 4 ∧ Real.log 4 < 139 / 100 ∧
    (27 / 10 : ℝ) < ceU ∧ ceU < 37 / 10 ∧
    (408 / 100 : ℝ) < ceG ∧ ceG < 41 / 10 ∧ 2 * ceG < 431 / 50 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  dsimp [ceU, ceG]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma inf'_fin4 {f : Fin 4 → ℝ} {m : ℝ}
    (h0 : m ≤ f 0) (h1 : m ≤ f 1) (h2 : m ≤ f 2) (h3 : m ≤ f 3)
    (heq : f 0 = m ∨ f 1 = m ∨ f 2 = m ∨ f 3 = m) :
    Finset.univ.inf' Finset.univ_nonempty f = m := by
  refine le_antisymm ?_ (by rw [Finset.le_inf'_iff]; intro e _; fin_cases e <;> assumption)
  rcases heq with h | h | h | h
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ 0)
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ 1)
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ 2)
  · exact h ▸ Finset.inf'_le f (Finset.mem_univ 3)

private noncomputable def cePre (t : ℕ) (e : Fin 4) : ℝ := ∑ i : Fin 19 with i.1 < t, ceVec i e

private lemma cePre_succ {t : ℕ} (ht : t < 19) (e : Fin 4) :
    cePre (t + 1) e = cePre t e + ceVec ⟨t, ht⟩ e :=
  prefixLoss_succ_of_lt ceVec ht e

private lemma cePre_table :
    cePre 0 = ![0, 0, 0, 0] ∧
    cePre 1 = ![0, 1 / 100, 2 / 100, 3 / 100] ∧
    cePre 2 = ![99 / 100, 1 / 100, 2 / 100, 3 / 100] ∧
    cePre 3 = ![99 / 100, 1, 2 / 100, 3 / 100] ∧
    cePre 4 = ![99 / 100, 1, 1, 3 / 100] ∧
    cePre 5 = ![99 / 100, 1, 1, 1] ∧
    cePre 6 = ![199 / 100, 1, 1, 1] ∧
    cePre 7 = ![199 / 100, 2, 2, 1] := by
  have h0 : cePre 0 = ![0, 0, 0, 0] := by
    ext e; fin_cases e <;> simp [cePre]
  have h1 : cePre 1 = ![0, 1 / 100, 2 / 100, 3 / 100] := by
    ext e; rw [cePre_succ (by omega), h0]; fin_cases e <;> simp [ceVec]
  have h2 : cePre 2 = ![99 / 100, 1 / 100, 2 / 100, 3 / 100] := by
    ext e; rw [cePre_succ (by omega), h1]; fin_cases e <;> simp [ceVec]
  have h3 : cePre 3 = ![99 / 100, 1, 2 / 100, 3 / 100] := by
    ext e; rw [cePre_succ (by omega), h2]; (fin_cases e <;> simp [ceVec]); norm_num
  have h4 : cePre 4 = ![99 / 100, 1, 1, 3 / 100] := by
    ext e; rw [cePre_succ (by omega), h3]; (fin_cases e <;> simp [ceVec]); norm_num
  have h5 : cePre 5 = ![99 / 100, 1, 1, 1] := by
    ext e; rw [cePre_succ (by omega), h4]; (fin_cases e <;> simp [ceVec]); norm_num
  have h6 : cePre 6 = ![199 / 100, 1, 1, 1] := by
    ext e; rw [cePre_succ (by omega), h5]; (fin_cases e <;> simp [ceVec]); norm_num
  have h7 : cePre 7 = ![199 / 100, 2, 2, 1] := by
    ext e; rw [cePre_succ (by omega), h6]; (fin_cases e <;> simp [ceVec]) <;> norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma ceFtl_prefix_data :
    let ℓ : Fin 19 → Convexity.StdSimplex ℝ (Fin 4) → ℝ := fun t ↦ simplexLinearLoss (ceVec t)
    (∀ t : Fin 7, ℓ ⟨t.1, by omega⟩ (simplexUniformLeader t.1 ℓ) =
      ![3 / 200, 99 / 100, 99 / 100, 98 / 100, 97 / 100, 1, 2 / 3] t) ∧
    (∀ t ≤ 6, ftlIntervalTrace simplexUniformLeader ℓ 0 t ≤ 789 / 200) ∧
    ftlIntervalTrace simplexUniformLeader ℓ 0 7 = 2767 / 600 := by
  intro ℓ
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := cePre_table
  have hm0 : Finset.univ.inf' Finset.univ_nonempty (cePre 0) = 0 := by
    rw [hp0]; exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  have hm1 : Finset.univ.inf' Finset.univ_nonempty (cePre 1) = 0 := by
    rw [hp1]; exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  have hm2 : Finset.univ.inf' Finset.univ_nonempty (cePre 2) = 1 / 100 := by
    rw [hp2]
    exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))
  have hm3 : Finset.univ.inf' Finset.univ_nonempty (cePre 3) = 2 / 100 := by
    rw [hp3]
    exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inl rfl)))
  have hm4 : Finset.univ.inf' Finset.univ_nonempty (cePre 4) = 3 / 100 := by
    rw [hp4]
    exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr rfl)))
  have hm5 : Finset.univ.inf' Finset.univ_nonempty (cePre 5) = 99 / 100 := by
    rw [hp5]; exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  have hm6 : Finset.univ.inf' Finset.univ_nonempty (cePre 6) = 1 := by
    rw [hp6]
    exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))
  have hm7 : Finset.univ.inf' Finset.univ_nonempty (cePre 7) = 1 := by
    rw [hp7]
    exact inf'_fin4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (Or.inr (Or.inr rfl)))
  have hl_eval : ∀ (t : ℕ) (ht : t < 19) (S : Finset (Fin 4)) (m : ℝ),
      Finset.univ.inf' Finset.univ_nonempty (cePre t) = m →
      (∀ e : Fin 4, e ∈ S ↔ cePre t e = m) →
      ℓ ⟨t, ht⟩ (simplexUniformLeader t ℓ) = (S.card : ℝ)⁻¹ * ∑ e ∈ S, ceVec ⟨t, ht⟩ e := by
    intro t ht S m hm hS
    rw [Finset.mul_sum]
    refine simplexLinearLoss_simplexUniformLeader_eq ceVec t (ceVec ⟨t, ht⟩) S fun e ↦ ?_
    rw [hS e, ← hm]; rfl
  have hl0 : ℓ ⟨0, by omega⟩ (simplexUniformLeader 0 ℓ) = 3 / 200 := by
    rw [hl_eval 0 (by omega) Finset.univ 0 hm0 (by rw [hp0]; intro e; fin_cases e <;> simp)]
    simp [Fin.sum_univ_four, ceVec]; norm_num
  have hl1 : ℓ ⟨1, by omega⟩ (simplexUniformLeader 1 ℓ) = 99 / 100 := by
    rw [hl_eval 1 (by omega) {0} 0 hm1
      (by rw [hp1]; intro e; fin_cases e <;> simp)]
    simp [ceVec]
  have hl2 : ℓ ⟨2, by omega⟩ (simplexUniformLeader 2 ℓ) = 99 / 100 := by
    rw [hl_eval 2 (by omega) {1} (1 / 100) hm2
      (by rw [hp2]; intro e; (fin_cases e <;> simp) <;> norm_num)]
    simp [ceVec]
  have hl3 : ℓ ⟨3, by omega⟩ (simplexUniformLeader 3 ℓ) = 98 / 100 := by
    rw [hl_eval 3 (by omega) {2} (2 / 100) hm3
      (by rw [hp3]; intro e; (fin_cases e <;> simp); norm_num)]
    simp [ceVec]
  have hl4 : ℓ ⟨4, by omega⟩ (simplexUniformLeader 4 ℓ) = 97 / 100 := by
    rw [hl_eval 4 (by omega) {3} (3 / 100) hm4
      (by rw [hp4]; intro e; (fin_cases e <;> simp) <;> norm_num)]
    simp [ceVec]
  have hl5 : ℓ ⟨5, by omega⟩ (simplexUniformLeader 5 ℓ) = 1 := by
    rw [hl_eval 5 (by omega) {0} (99 / 100) hm5
      (by rw [hp5]; intro e; (fin_cases e <;> simp) <;> norm_num)]
    simp [ceVec]
  have hl6 : ℓ ⟨6, by omega⟩ (simplexUniformLeader 6 ℓ) = 2 / 3 := by
    rw [hl_eval 6 (by omega) {1, 2, 3} 1 hm6
      (by rw [hp6]; intro e; (fin_cases e <;> simp); norm_num)]
    simp [ceVec]; norm_num
  have htr_succ : ∀ (t : ℕ) (ht : t < 19),
      ftlIntervalTrace simplexUniformLeader ℓ 0 (t + 1) =
        ftlIntervalTrace simplexUniformLeader ℓ 0 t +
          (Finset.univ.inf' Finset.univ_nonempty (cePre t) +
            ℓ ⟨t, ht⟩ (simplexUniformLeader t ℓ) -
            Finset.univ.inf' Finset.univ_nonempty (cePre (t + 1))) := fun t ht ↦ by
    rw [ftlIntervalTrace_succ_of_lt _ _ (Nat.zero_le t) ht, prefixLoss_succ_of_lt ℓ ht,
      prefixLoss_simplexUniformLeader_eq_min ceVec t,
      prefixLoss_simplexUniformLeader_eq_min ceVec (t + 1)]
    rfl
  have ht0 : ftlIntervalTrace simplexUniformLeader ℓ 0 0 = 0 := by simp
  have ht1 : ftlIntervalTrace simplexUniformLeader ℓ 0 1 = 3 / 200 := by
    rw [htr_succ 0 (by omega), ht0, hm0, hl0, hm1]; norm_num
  have ht2 : ftlIntervalTrace simplexUniformLeader ℓ 0 2 = 199 / 200 := by
    rw [htr_succ 1 (by omega), ht1, hm1, hl1, hm2]; norm_num
  have ht3 : ftlIntervalTrace simplexUniformLeader ℓ 0 3 = 395 / 200 := by
    rw [htr_succ 2 (by omega), ht2, hm2, hl2, hm3]; norm_num
  have ht4 : ftlIntervalTrace simplexUniformLeader ℓ 0 4 = 589 / 200 := by
    rw [htr_succ 3 (by omega), ht3, hm3, hl3, hm4]; norm_num
  have ht5 : ftlIntervalTrace simplexUniformLeader ℓ 0 5 = 591 / 200 := by
    rw [htr_succ 4 (by omega), ht4, hm4, hl4, hm5]; norm_num
  have ht6 : ftlIntervalTrace simplexUniformLeader ℓ 0 6 = 789 / 200 := by
    rw [htr_succ 5 (by omega), ht5, hm5, hl5, hm6]; norm_num
  have ht7 : ftlIntervalTrace simplexUniformLeader ℓ 0 7 = 2767 / 600 := by
    rw [htr_succ 6 (by omega), ht6, hm6, hl6, hm7]; norm_num
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_, ht7⟩
  · fin_cases t; exacts [hl0, hl1, hl2, hl3, hl4, hl5, hl6]
  · interval_cases t <;> linarith

private lemma ceWc_suffix_data :
    let ℓ : Fin 19 → Convexity.StdSimplex ℝ (Fin 4) → ℝ := fun t ↦ simplexLinearLoss (ceVec t)
    (∀ s : Fin 12,
      ℓ ⟨7 + s.1, by omega⟩
        (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) =
        ![9 / 40, 9 / 40, 9 / 40, 1 / 4, 3 / 10, 3 / 10, 3 / 10, 1 / 3,
          9 / 20, 9 / 20, 9 / 20, 1 / 2] s) ∧
    (∀ t, 7 ≤ t → t ≤ 19 → subIntervalRegret activeUniformThenHedge ℓ 7 t ≤ 481 / 120) := by
  intro ℓ
  let u7 : ℕ → Fin 4 → ℝ := fun s e ↦ if hs : s < 12 then ceVec ⟨7 + s, by omega⟩ e else 0
  have hu7_nn : ∀ s e, 0 ≤ u7 s e := fun s e ↦ by
    dsimp [u7]; split_ifs with hs; exacts [(ceVec_mem_Icc _ e).1, le_rfl]
  have hc0 : cumExpertLoss u7 0 = ![0, 0, 0, 0] := by ext e; fin_cases e <;> simp
  have hc1 : cumExpertLoss u7 1 = ![9 / 10, 0, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc0]; fin_cases e <;> simp [u7, ceVec]
  have hc2 : cumExpertLoss u7 2 = ![18 / 10, 0, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc1]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc3 : cumExpertLoss u7 3 = ![27 / 10, 0, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc2]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc4 : cumExpertLoss u7 4 = ![37 / 10, 0, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc3]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc5 : cumExpertLoss u7 5 = ![37 / 10, 9 / 10, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc4]; fin_cases e <;> simp [u7, ceVec]
  have hc6 : cumExpertLoss u7 6 = ![37 / 10, 18 / 10, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc5]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc7 : cumExpertLoss u7 7 = ![37 / 10, 27 / 10, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc6]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc8 : cumExpertLoss u7 8 = ![37 / 10, 37 / 10, 0, 0] := by
    ext e; rw [cumExpertLoss_succ, hc7]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc9 : cumExpertLoss u7 9 = ![37 / 10, 37 / 10, 9 / 10, 0] := by
    ext e; rw [cumExpertLoss_succ, hc8]; fin_cases e <;> simp [u7, ceVec]
  have hc10 : cumExpertLoss u7 10 = ![37 / 10, 37 / 10, 18 / 10, 0] := by
    ext e; rw [cumExpertLoss_succ, hc9]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc11 : cumExpertLoss u7 11 = ![37 / 10, 37 / 10, 27 / 10, 0] := by
    ext e; rw [cumExpertLoss_succ, hc10]; (fin_cases e <;> simp [u7, ceVec]); norm_num
  have hc_tab : ∀ s : Fin 12, cumExpertLoss u7 s.1 =
      ![![0, 0, 0, 0], ![9 / 10, 0, 0, 0], ![18 / 10, 0, 0, 0], ![27 / 10, 0, 0, 0],
        ![37 / 10, 0, 0, 0], ![37 / 10, 9 / 10, 0, 0], ![37 / 10, 18 / 10, 0, 0],
        ![37 / 10, 27 / 10, 0, 0], ![37 / 10, 37 / 10, 0, 0], ![37 / 10, 37 / 10, 9 / 10, 0],
        ![37 / 10, 37 / 10, 18 / 10, 0], ![37 / 10, 37 / 10, 27 / 10, 0]] s := fun s ↦ by
    fin_cases s; exacts [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]
  have hU_lo : (27 / 10 : ℝ) < ceU := ce_log_bounds.2.2.1
  have hU_hi : ceU < 37 / 10 := ce_log_bounds.2.2.2.1
  have hact : ∀ s : Fin 12, activeSubSet u7 s.1 =
      if s.1 < 4 then Finset.univ else if s.1 < 8 then {1, 2, 3} else {2, 3} := by
    intro s; ext e; rw [mem_activeSubSet, hc_tab s]
    (fin_cases s <;> fin_cases e <;> simp) <;> linarith
  have hwc_eq : ∀ s : Fin 12,
      wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1) =
        cePolicySeq u7 s.1 := fun s ↦ by
    have hcond : 7 + s.1 < 19 ∧ 7 ≤ 7 + s.1 := ⟨by omega, by omega⟩
    simp only [wcSubAction, dite_eq_left_of_eq_true (eq_true hcond), activeUniformThenHedge,
      Nat.add_sub_cancel_left]
    refine cePolicySeq_congr fun r hr ↦ ?_
    have hr12 : r < 12 := hr.trans s.2
    ext e
    simp only [min_self, show 19 - 7 = 12 by rfl, hr12, ↓reduceDIte, u7, subLossSeq_apply, ℓ,
      simplexLinearLoss_single]
  have hloss : ∀ s : Fin 12,
      ℓ ⟨7 + s.1, by omega⟩
        (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) =
        ![9 / 40, 9 / 40, 9 / 40, 1 / 4, 3 / 10, 3 / 10, 3 / 10, 1 / 3,
          9 / 20, 9 / 20, 9 / 20, 1 / 2] s := by
    intro s
    rw [hwc_eq s]
    have hne : (activeSubSet u7 s.1).Nonempty := by
      rw [hact s]; split_ifs <;> exact ⟨3, by simp⟩
    have hnone : ceHedgeStart u7 s.1 = none := (ceHedgeStart_spec hu7_nn s.1).1.mpr hne
    simp only [cePolicySeq, hnone, dite_eq_left_of_eq_true (eq_true hne), ℓ]
    rw [simplexLinearLoss_subBarycenter_eq, ← Finset.mul_sum, hact s]
    (fin_cases s <;> simp [Fin.sum_univ_four, ceVec]) <;> norm_num
  refine ⟨hloss, fun t ht7 ht19 ↦ ?_⟩
  rw [subIntervalRegret_def, onlineRegret_def]
  have hopt_nn : 0 ≤ optPrefixLoss (subLossSeq ℓ 7 t) (min t 19 - 7) :=
    optPrefixLoss_nonneg (fun i a ↦ (simplexLinearLoss_mem_Icc (ceVec_mem_Icc _) a).1) _
  have hlearn : learnerLoss (activeUniformThenHedge (min t 19 - 7)) (subLossSeq ℓ 7 t) ≤
      481 / 120 := by
    rw [learnerLoss_def]
    let f : Fin 12 → ℝ := ![9 / 40, 9 / 40, 9 / 40, 1 / 4, 3 / 10, 3 / 10, 3 / 10, 1 / 3,
      9 / 20, 9 / 20, 9 / 20, 1 / 2]
    have hsum12 : ∑ s : Fin 12, f s = 481 / 120 := by
      simp [f, Fin.sum_univ_succ]; norm_num
    have hterm : ∀ i : Fin (min t 19 - 7),
        subLossSeq ℓ 7 t i (activeUniformThenHedge (min t 19 - 7) i (subLossSeq ℓ 7 t)) =
          f ⟨i.1, by have := i.2; omega⟩ := fun i ↦ by
      have hi12 : i.1 < 12 := by have := i.2; omega
      have hwc_i := wcSubAction_eq_sub simplexUniformLeader isAnytimePolicy_activeUniformThenHedge
        ℓ (start := 7) (t := 7 + i.1) (b := t) (Nat.le_add_right 7 i.1)
        (by have := i.2; omega) ht19 (by rw [Nat.add_sub_cancel_left]; exact i.2)
      have hidx : (⟨7 + i.1 - 7, by rw [Nat.add_sub_cancel_left]; exact i.2⟩ :
          Fin (min t 19 - 7)) = i := Fin.ext (Nat.add_sub_cancel_left 7 i.1)
      rw [hidx] at hwc_i
      rw [← hwc_i, subLossSeq_apply]
      exact hloss ⟨i.1, hi12⟩
    have hle : ∑ i : Fin (min t 19 - 7), f ⟨i.1, by have := i.2; omega⟩ ≤ ∑ s : Fin 12, f s := by
      have hsub : (Finset.univ.image fun i : Fin (min t 19 - 7) ↦
          (⟨i.1, by have := i.2; omega⟩ : Fin 12)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_image (f := f) (g := fun i : Fin (min t 19 - 7) ↦
          (⟨i.1, by have := i.2; omega⟩ : Fin 12))
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by
        fin_cases s <;> norm_num [f]
    calc ∑ i : Fin (min t 19 - 7),
          subLossSeq ℓ 7 t i (activeUniformThenHedge (min t 19 - 7) i (subLossSeq ℓ 7 t))
        = ∑ i : Fin (min t 19 - 7), f ⟨i.1, by have := i.2; omega⟩ :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ ≤ ∑ s : Fin 12, f s := hle
      _ = 481 / 120 := hsum12
  linarith

private lemma ce_regret_and_loss_eval :
    let ℓ : Fin 19 → Convexity.StdSimplex ℝ (Fin 4) → ℝ := fun t ↦ simplexLinearLoss (ceVec t)
    smallLossEpochBound 4 (bestExpertLoss ceVec) = 1 ∧
    onlineRegret (smallLossSmartRegretPolicy simplexUniformLeader activeUniformThenHedge ceBound)
      ℓ = 431 / 50 ∧
    onlineRegret (smallLossSmartLossPolicy simplexUniformLeader activeUniformThenHedge ceBound)
      ℓ = 431 / 50 := by
  intro ℓ
  obtain ⟨hlog4_lo, hlog4_hi, hU_lo, hU_hi, hG_lo, hG_hi, h2G_hi⟩ := ce_log_bounds
  obtain ⟨hftl_loss, htr_le6, htr7⟩ := ceFtl_prefix_data
  obtain ⟨hwc_loss, hsub_reg⟩ := ceWc_suffix_data
  have hL1 : bestExpertLoss ceVec = 1 := ceVec_bestExpertLoss
  have hg0 : ceBound (Real.log 4) = ceG := by
    have hle : Real.log 4 ≤ ceU := by dsimp [ceU]; linarith
    simp only [ceBound, hle, ↓reduceIte]
  have hepoch1 : smallLossEpochBound 4 (bestExpertLoss ceVec) = 1 := by
    rw [hL1, smallLossEpochBound_def]
    have hlt1 : Real.logb 2 (1 + 1 / Real.log (4 : ℕ)) < 1 := by
      push_cast
      have hdiv_pos : 0 < 1 / Real.log 4 := div_pos zero_lt_one (by linarith)
      have hdiv_lt : 1 / Real.log 4 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), Real.rpow_one]
      linarith
    have hfl : Nat.floor (Real.logb 2 (1 + 1 / Real.log (4 : ℕ))) = 0 :=
      Nat.floor_eq_zero.mpr hlt1
    omega
  have hsum_pre : ∑ t : Fin 7,
      ℓ ⟨t.1, by omega⟩ (simplexUniformLeader t.1 ℓ) = 3367 / 600 := by
    have : ∑ t : Fin 7, ℓ ⟨t.1, by omega⟩ (simplexUniformLeader t.1 ℓ) =
        ∑ t : Fin 7, ![3 / 200, 99 / 100, 99 / 100, 98 / 100, 97 / 100, 1, 2 / 3] t :=
      Finset.sum_congr rfl fun t _ ↦ hftl_loss t
    rw [this]; simp [Fin.sum_univ_succ]; norm_num
  have hsum_suf : ∑ s : Fin 12,
      ℓ ⟨7 + s.1, by omega⟩
        (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) = 481 / 120 := by
    have : ∑ s : Fin 12,
        ℓ ⟨7 + s.1, by omega⟩
          (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) =
        ∑ s : Fin 12, ![9 / 40, 9 / 40, 9 / 40, 1 / 4, 3 / 10, 3 / 10, 3 / 10, 1 / 3,
          9 / 20, 9 / 20, 9 / 20, 1 / 2] s :=
      Finset.sum_congr rfl fun s _ ↦ hwc_loss s
    rw [this]; simp [Fin.sum_univ_succ]; norm_num
  have htot_eval : ∀ alg : Fin 19 → (Fin 19 → Convexity.StdSimplex ℝ (Fin 4) → ℝ) →
      Convexity.StdSimplex ℝ (Fin 4),
      (∀ t : Fin 19, t.1 < 7 → alg t ℓ = simplexUniformLeader t.1 ℓ) →
      (∀ t : Fin 19, 7 ≤ t.1 →
        alg t ℓ = wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 t.1) →
      onlineRegret alg ℓ = 431 / 50 := fun alg hpre hsuf ↦ by
    rw [onlineRegret_def, ← bestExpertLoss_eq_optPrefixLoss, hL1, learnerLoss_def,
      sum_split_lt (k := 7) (by omega)]
    have h1 : ∑ i : Fin 7, ℓ ⟨i.1, by omega⟩ (alg ⟨i.1, by omega⟩ ℓ) = 3367 / 600 := by
      rw [← hsum_pre]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpre _ i.2]
    have h2 : ∑ s : Fin (19 - 7), ℓ ⟨7 + s.1, by omega⟩ (alg ⟨7 + s.1, by omega⟩ ℓ) =
        481 / 120 := by
      rw [← hsum_suf]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hsuf _ (Nat.le_add_right 7 s.1)]
    rw [h1, h2]; norm_num
  have htr_le6' : ∀ t ≤ 6, ftlTrace simplexUniformLeader ℓ t ≤ ceBound (Real.log 4) :=
    fun t ht ↦ by rw [← ftlIntervalTrace_zero_left, hg0]; linarith [htr_le6 t ht]
  have htr7_gt : ¬ ftlTrace simplexUniformLeader ℓ 7 ≤ ceBound (Real.log 4) := by
    rw [← ftlIntervalTrace_zero_left, hg0, htr7]; linarith
  have hsr_le' : ∀ t, 7 ≤ t → t ≤ 19 →
      subIntervalRegret activeUniformThenHedge ℓ 7 t ≤ ceBound (Real.log 4) :=
    fun t h1 h2 ↦ by rw [hg0]; linarith [hsub_reg t h1 h2]
  have hthr_ge' : ∀ t, 7 ≤ t →
      (481 / 50 : ℝ) ≤ Real.log 4 +
        2 * min (ftlTrace simplexUniformLeader ℓ t) (ceBound (Real.log 4)) + 1 := fun t ht ↦ by
    have hmono := ftlIntervalTrace_mono_right isLeaderRule_simplexUniformLeader
      (fun i ↦ ⟨ceVec i, ceVec_mem_Icc i, rfl⟩) 0 ht
    rw [← ftlIntervalTrace_zero_left, hg0, min_eq_right (by linarith [htr7])]
    linarith
  have hreg_pre : ∀ t ≤ 7,
      regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t = (0, 0, none) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hst := ih (by omega)
      change (regretStep simplexUniformLeader activeUniformThenHedge ceBound ℓ t
        (regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t)).1 = _
      rw [hst]
      simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
        ftlIntervalTrace_zero_left]
      split_ifs with hc
      · rfl
      · exact absurd (Or.inr (htr_le6' t (by omega))) hc
  have hreg_st7 :
      regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 8 = (0, 0, some 6) := by
    change (regretStep simplexUniformLeader activeUniformThenHedge ceBound ℓ 7
      (regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 7)).1 = _
    rw [hreg_pre 7 le_rfl]
    simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
      ftlIntervalTrace_zero_left, Nat.reduceEqDiff, false_or, htr7_gt, ↓reduceIte]
  have hreg_suf : ∀ t, 8 ≤ t → t ≤ 19 →
      regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t = (0, 0, some 6) := by
    intro t ht8 ht19
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht8 with h8 | hgt8
      · exact (by omega : t + 1 = 8) ▸ hreg_st7
      · have hst := ih (by omega) (by omega)
        change (regretStep simplexUniformLeader activeUniformThenHedge ceBound ℓ t
          (regretStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t)).1 = _
        rw [hst]
        simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul]
        split_ifs with hc
        · rfl
        · exact absurd (hsr_le' t (by omega) (by omega)) hc
  have hreg_act_pre : ∀ t : Fin 19, t.1 < 7 →
      smallLossSmartRegretPolicy simplexUniformLeader activeUniformThenHedge ceBound t ℓ =
        simplexUniformLeader t.1 ℓ := fun t ht ↦ by
    rw [smallLossSmartRegretPolicy_apply, hreg_pre t.1 ht.le]
    simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
      ftlIntervalTrace_zero_left]
    split_ifs with hc
    · rfl
    · exact absurd (Or.inr (htr_le6' t.1 (by omega))) hc
  have hreg_act_suf : ∀ t : Fin 19, 7 ≤ t.1 →
      smallLossSmartRegretPolicy simplexUniformLeader activeUniformThenHedge ceBound t ℓ =
        wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 t.1 := fun t ht ↦ by
    rw [smallLossSmartRegretPolicy_apply]
    rcases eq_or_lt_of_le ht with h7 | hgt7
    · rw [← h7, hreg_pre 7 le_rfl]
      simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
        ftlIntervalTrace_zero_left, Nat.reduceEqDiff, false_or, htr7_gt, ↓reduceIte]
    · rw [hreg_suf t.1 (by omega) t.2.le]
      simp only [regretStep, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul]
      split_ifs with hc
      · rfl
      · exact absurd (hsr_le' t.1 (by omega) t.2.le) hc
  have hloss_pre : ∀ t ≤ 7,
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).1 = 0 ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.1 = 0 ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.2.1 = none ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.2.2 =
        ∑ i : Fin 7 with i.1 < t, ℓ ⟨i.1, by omega⟩ (simplexUniformLeader i.1 ℓ) := by
    intro t ht
    induction t with
    | zero => simp [lossStateAux]
    | succ t ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t
      have hm : lossNextMode simplexUniformLeader ceBound ℓ t st = (0, 0, none, false) := by
        rcases st with ⟨z, tz, sw, epL⟩
        dsimp at h1 h2 h3; subst h1 h2 h3
        simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
          ftlIntervalTrace_zero_left]
        split_ifs with hc1 hc2
        · rfl
        · exact absurd (Or.inr (htr_le6' t (by omega))) hc1
        · exact absurd (Or.inr (htr_le6' t (by omega))) hc1
      have ha : lossAction simplexUniformLeader activeUniformThenHedge ceBound ℓ t st =
          simplexUniformLeader t ℓ := by simp [lossAction, hm]
      have hstep : lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ (t + 1) =
          (lossStep simplexUniformLeader activeUniformThenHedge ceBound ℓ t st).1 := rfl
      rw [hstep]
      simp only [lossStep, hm, ha, show t < 19 by omega, ↓reduceDIte, Bool.false_eq_true,
        ↓reduceIte, h4, true_and]
      have hfilt : ({i : Fin 7 | i.1 < t + 1} : Finset (Fin 7)) =
          insert ⟨t, by omega⟩ ({i : Fin 7 | i.1 < t} : Finset (Fin 7)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]; ring
  have hloss_ep7 :
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 7).2.2.2 =
        3367 / 600 := by
    rw [(hloss_pre 7 le_rfl).2.2.2]
    have hfilt : ({i : Fin 7 | i.1 < 7} : Finset (Fin 7)) = Finset.univ := by ext i; simp
    rw [hfilt, hsum_pre]
  have hloss_suf : ∀ t, 8 ≤ t → t ≤ 19 →
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).1 = 0 ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.1 = 0 ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.2.1 = some 6 ∧
      (lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t).2.2.2 =
        3367 / 600 + ∑ s : Fin 12 with s.1 < t - 7,
          ℓ ⟨7 + s.1, by omega⟩
            (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) := by
    intro t ht8 ht19
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht8 with h8 | hgt8
      · have ht7 : t = 7 := by omega
        subst ht7
        obtain ⟨h1, h2, h3, _⟩ := hloss_pre 7 le_rfl
        set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 7
        have hep_le : st.2.2.2 ≤ Real.log 4 +
            2 * min (ftlTrace simplexUniformLeader ℓ 7) (ceBound (Real.log 4)) + 1 := by
          rw [hloss_ep7]; linarith [hthr_ge' 7 le_rfl]
        have hm : lossNextMode simplexUniformLeader ceBound ℓ 7 st = (0, 0, some 6, false) := by
          rcases st with ⟨z, tz, sw, epL⟩
          dsimp at h1 h2 h3 hep_le; subst h1 h2 h3
          simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
            ftlIntervalTrace_zero_left, Nat.reduceEqDiff, false_or, htr7_gt, ↓reduceIte, hep_le]
        have ha : lossAction simplexUniformLeader activeUniformThenHedge ceBound ℓ 7 st =
            wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 7 := by
          simp [lossAction, hm]
        have hstep : lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 8 =
            (lossStep simplexUniformLeader activeUniformThenHedge ceBound ℓ 7 st).1 := rfl
        rw [hstep]
        simp only [lossStep, hm, ha, show 7 < 19 by omega, ↓reduceDIte, Bool.false_eq_true,
          ↓reduceIte, hloss_ep7, true_and]
        have hsing : ({s : Fin 12 | s.1 < 8 - 7} : Finset (Fin 12)) = {0} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton]; rfl
      · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) (by omega)
        set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t
        have hep_le_tot : st.2.2.2 ≤ 481 / 50 := by
          rw [h4]
          have hsub : ∑ s : Fin 12 with s.1 < t - 7,
              ℓ ⟨7 + s.1, by omega⟩
                (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) ≤
              481 / 120 := by
            rw [← hsum_suf]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun s _ _ ↦ (simplexLinearLoss_mem_Icc (ceVec_mem_Icc _) _).1
          linarith
        have hep_le : st.2.2.2 ≤ Real.log 4 +
            2 * min (ftlTrace simplexUniformLeader ℓ t) (ceBound (Real.log 4)) + 1 :=
          hep_le_tot.trans (hthr_ge' t (by omega))
        have hm : lossNextMode simplexUniformLeader ceBound ℓ t st = (0, 0, some 6, false) := by
          rcases st with ⟨z, tz, sw, epL⟩
          dsimp at h1 h2 h3 hep_le; subst h1 h2 h3
          simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
            ftlIntervalTrace_zero_left]
          split_ifs with hc
          · rfl
          · exact absurd hep_le hc
        have ha : lossAction simplexUniformLeader activeUniformThenHedge ceBound ℓ t st =
            wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 t := by
          simp [lossAction, hm]
        have hstep : lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ (t + 1) =
            (lossStep simplexUniformLeader activeUniformThenHedge ceBound ℓ t st).1 := rfl
        rw [hstep]
        simp only [lossStep, hm, ha, show t < 19 by omega, ↓reduceDIte, Bool.false_eq_true,
          ↓reduceIte, h4, true_and]
        have hfilt : ({s : Fin 12 | s.1 < t + 1 - 7} : Finset (Fin 12)) =
            insert ⟨t - 7, by omega⟩ ({s : Fin 12 | s.1 < t - 7} : Finset (Fin 12)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        have hadd : 7 + (t - 7) = t := by omega
        simp only [hadd]; ring
  have hloss_act_pre : ∀ t : Fin 19, t.1 < 7 →
      smallLossSmartLossPolicy simplexUniformLeader activeUniformThenHedge ceBound t ℓ =
        simplexUniformLeader t.1 ℓ := fun t ht ↦ by
    obtain ⟨h1, h2, h3, _⟩ := hloss_pre t.1 ht.le
    rw [smallLossSmartLossPolicy_apply]
    set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t.1
    have hm : lossNextMode simplexUniformLeader ceBound ℓ t.1 st = (0, 0, none, false) := by
      rcases st with ⟨z, tz, sw, epL⟩
      dsimp at h1 h2 h3; subst h1 h2 h3
      simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
        ftlIntervalTrace_zero_left]
      split_ifs with hc1 hc2
      · rfl
      · exact absurd (Or.inr (htr_le6' t.1 (by omega))) hc1
      · exact absurd (Or.inr (htr_le6' t.1 (by omega))) hc1
    simp [lossAction, hm]
  have hloss_act_suf : ∀ t : Fin 19, 7 ≤ t.1 →
      smallLossSmartLossPolicy simplexUniformLeader activeUniformThenHedge ceBound t ℓ =
        wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 t.1 := fun t ht ↦ by
    rw [smallLossSmartLossPolicy_apply]
    rcases eq_or_lt_of_le ht with h7 | hgt7
    · rw [← h7]
      obtain ⟨h1, h2, h3, _⟩ := hloss_pre 7 le_rfl
      set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ 7
      have hep_le : st.2.2.2 ≤ Real.log 4 +
          2 * min (ftlTrace simplexUniformLeader ℓ 7) (ceBound (Real.log 4)) + 1 := by
        rw [hloss_ep7]; linarith [hthr_ge' 7 le_rfl]
      have hm : lossNextMode simplexUniformLeader ceBound ℓ 7 st = (0, 0, some 6, false) := by
        rcases st with ⟨z, tz, sw, epL⟩
        dsimp at h1 h2 h3 hep_le; subst h1 h2 h3
        simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
          ftlIntervalTrace_zero_left, Nat.reduceEqDiff, false_or, htr7_gt, ↓reduceIte, hep_le]
      simp [lossAction, hm]
    · obtain ⟨h1, h2, h3, h4⟩ := hloss_suf t.1 (by omega) t.2.le
      set st := lossStateAux simplexUniformLeader activeUniformThenHedge ceBound ℓ t.1
      have hep_le_tot : st.2.2.2 ≤ 481 / 50 := by
        rw [h4]
        have hsub : ∑ s : Fin 12 with s.1 < t.1 - 7,
            ℓ ⟨7 + s.1, by omega⟩
              (wcSubAction simplexUniformLeader activeUniformThenHedge ℓ 7 (7 + s.1)) ≤
            481 / 120 := by
          rw [← hsum_suf]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun s _ _ ↦ (simplexLinearLoss_mem_Icc (ceVec_mem_Icc _) _).1
        linarith
      have hep_le : st.2.2.2 ≤ Real.log 4 +
          2 * min (ftlTrace simplexUniformLeader ℓ t.1) (ceBound (Real.log 4)) + 1 :=
        hep_le_tot.trans (hthr_ge' t.1 (by omega))
      have hm : lossNextMode simplexUniformLeader ceBound ℓ t.1 st = (0, 0, some 6, false) := by
        rcases st with ⟨z, tz, sw, epL⟩
        dsimp at h1 h2 h3 hep_le; subst h1 h2 h3
        simp only [lossNextMode, Fintype.card_fin, Nat.cast_ofNat, pow_zero, one_mul,
          ftlIntervalTrace_zero_left]
        split_ifs with hc
        · rfl
        · exact absurd hep_le hc
      simp [lossAction, hm]
  exact ⟨hepoch1, htot_eval _ hreg_act_pre hreg_act_suf, htot_eval _ hloss_act_pre hloss_act_suf⟩

/-- **Counterexample to the printed summation index and $O(\log L^* / \log m)$ remainder**:
no absolute constant `C : ℝ` makes the printed lower summation index $z \ge 1$ and additive
remainder $C |\log L^* / \log m|$ valid for either `smallLossSmartRegretPolicy` or
`smallLossSmartLossPolicy` across all $m \ge 2$, horizons $n$, monotone $g$, and anytime causal
small-loss policies `wcAlg` (refuted on $m = 4$, $n = 19$, $L^* = 1$ where $\log L^* = 0$). -/
theorem counterexample_thm5_printed_remainder :
    (¬ ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ (n : ℕ)
      (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsLeaderRule (simplexLinearLosses (Fin m)) leader →
      ∀ (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsAnytimePolicy wcAlg → ∀ (g : ℝ → ℝ), Monotone g →
      (∀ k (u : Fin k → Fin m → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
        onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u)) →
      ∀ (v : Fin n → Fin m → ℝ), (∀ t e, v t e ∈ Set.Icc 0 1) →
      onlineRegret (smallLossSmartRegretPolicy leader wcAlg g)
          (fun t ↦ simplexLinearLoss (v t)) ≤
        2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
          (∑ z ∈ Finset.Icc 1 (smallLossEpochBound m (bestExpertLoss v)),
            g ((2 : ℝ) ^ z * Real.log m)) +
          C * |Real.log (bestExpertLoss v) / Real.log m|) ∧
    (¬ ∃ C : ℝ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → ∀ (n : ℕ)
      (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsLeaderRule (simplexLinearLosses (Fin m)) leader →
      ∀ (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ (Fin m) → ℝ) →
        Convexity.StdSimplex ℝ (Fin m)),
      IsAnytimePolicy wcAlg → ∀ (g : ℝ → ℝ), Monotone g →
      (∀ k (u : Fin k → Fin m → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
        onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u)) →
      ∀ (v : Fin n → Fin m → ℝ), (∀ t e, v t e ∈ Set.Icc 0 1) →
      onlineRegret (smallLossSmartLossPolicy leader wcAlg g)
          (fun t ↦ simplexLinearLoss (v t)) ≤
        2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
          (∑ z ∈ Finset.Icc 1 (smallLossEpochBound m (bestExpertLoss v)),
            g ((2 : ℝ) ^ z * Real.log m)) +
          C * |Real.log (bestExpertLoss v) / Real.log m|) := by
  obtain ⟨hepoch1, hreg, hloss⟩ := ce_regret_and_loss_eval
  have h2G : 2 * ceG < 431 / 50 := ce_log_bounds.2.2.2.2.2.2
  have hsum_eq : ∑ z ∈ Finset.Icc 1 (smallLossEpochBound 4 (bestExpertLoss ceVec)),
      ceBound ((2 : ℝ) ^ z * Real.log (4 : ℕ)) = ceG := by
    rw [hepoch1, Finset.Icc_self, Finset.sum_singleton]
    simp [ceBound, ceU]
  have hrem0 : ∀ C : ℝ, C * |Real.log (bestExpertLoss ceVec) / Real.log (4 : ℕ)| = 0 := fun C ↦ by
    rw [ceVec_bestExpertLoss, Real.log_one, zero_div, abs_zero, mul_zero]
  constructor
  · rintro ⟨C, hC⟩
    have hspec := hC 4 (by omega) 19 simplexUniformLeader isLeaderRule_simplexUniformLeader
      activeUniformThenHedge isAnytimePolicy_activeUniformThenHedge ceBound ceBound_mono
      activeUniformThenHedge_bound ceVec ceVec_mem_Icc
    rw [hreg, hsum_eq, hrem0 C, add_zero] at hspec
    linarith [min_le_right
      (onlineRegret (ftlFromLeader simplexUniformLeader) (fun t ↦ simplexLinearLoss (ceVec t))) ceG]
  · rintro ⟨C, hC⟩
    have hspec := hC 4 (by omega) 19 simplexUniformLeader isLeaderRule_simplexUniformLeader
      activeUniformThenHedge isAnytimePolicy_activeUniformThenHedge ceBound ceBound_mono
      activeUniformThenHedge_bound ceVec ceVec_mem_Icc
    rw [hloss, hsum_eq, hrem0 C, add_zero] at hspec
    linarith [min_le_right
      (onlineRegret (ftlFromLeader simplexUniformLeader) (fun t ↦ simplexLinearLoss (ceVec t))) ceG]

end PrintedRemainderCounterexample

end Papers.arxiv_2402_17720
