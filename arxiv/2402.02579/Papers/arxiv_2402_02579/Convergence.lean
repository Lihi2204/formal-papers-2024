module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Max Mercer, "Limiting
   behavior of a kindness model", arXiv:2402.02579, https://arxiv.org/abs/2402.02579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02579.Martingale

import Mathlib.Probability.Martingale.Convergence

/-!
# Almost Sure Convergence to Monochromatic Configurations (Lemma 3)

This module proves Lemma 3 (`\label{lem:convergence}`) of Lanchier and Mercer: on any finite
connected nontrivial simple graph $G = (V, E)$, when $0 \le \mu_- < \mu_+ \le 1$, both the discrete
embedded Markov chain $\xi_n$ and the continuous-time kindness process $\xi_t$ converge almost
surely to one of the two absorbing consensus configurations $+\mathbf{1}_V$ or $-\mathbf{1}_V$.
Consequently, for every $0 < \varepsilon < 1/2$, the exit time $T_\varepsilon$ is finite almost
surely.

## Main declarations

* `Papers.«arxiv-2402.02579».ae_tendsto_discreteTotalKindness_endpoints`: almost sure convergence of
  the discrete aggregate kindness $X_n$ to $|V|$ or $-|V|$.
* `Papers.«arxiv-2402.02579».ae_tendsto_embeddedKindness_pure`: almost sure convergence of the
  discrete embedded kindness chain $\xi_n$ to $+\mathbf{1}_V$ or $-\mathbf{1}_V$.
* `Papers.«arxiv-2402.02579».ae_tendsto_kindnessProcess_pure`: almost sure convergence of the
  continuous-time kindness process $\xi_t$ to $+\mathbf{1}_V$ or $-\mathbf{1}_V$ (Lemma 3).
* `Papers.«arxiv-2402.02579».ae_exitTime_lt_top`: almost sure finiteness of the exit time
  $T_\varepsilon < \infty$ for $0 < \varepsilon < 1/2$.

## Source correspondence

* `kindness.tex`, Section 2, Lemma 3 (`\label{lem:convergence}`,
  lines 140–162): almost sure convergence of $\xi_t$ to $+\mathbf{1}_V$ or $-\mathbf{1}_V$ via
  bounded submartingale convergence of $X_t$ and characterization of absorbing configurations.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2402_02579

/-! ### Section 1: Single-Step Positive Jump Escape on Connected Graphs -/

private theorem exists_adj_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop} {x y : V}
    (w : G.Walk x y) (hx : P x) (hy : ¬ P y) : ∃ u v : V, G.Adj u v ∧ P u ∧ ¬ P v := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih => by_cases hb : P b; exacts [ih hb hy, ⟨a, b, hab, hx, hb⟩]

private theorem exists_adj_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V) : ∃ y : V, G.Adj x y := by
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨w⟩ := hG.preconnected x z
  cases w with
  | nil => exact (hz.symm rfl).elim
  | @cons _ y _ hadj _ => exact ⟨y, hadj⟩

/-- Any nontrivial connected simple graph possesses at least one oriented edge (`G.Dart`). -/
theorem nonempty_dart_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : Nonempty G.Dart := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y, hxy⟩ := exists_adj_of_connected hG x
  exact ⟨⟨(x, y), hxy⟩⟩

private theorem exists_le_one_sub_div_of_configSum_le {V : Type*} [Fintype V] [Nonempty V]
    {ξ : V → ℝ} {η : ℝ} (hsum : configSum ξ ≤ (Fintype.card V : ℝ) - η) :
    ∃ v : V, ξ v ≤ 1 - η / (Fintype.card V : ℝ) := by
  by_contra hall
  push Not at hall
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∑ _x : V, (1 - η / (Fintype.card V : ℝ)) < ∑ x : V, ξ x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hmul : (Fintype.card V : ℝ) * (1 - η / (Fintype.card V : ℝ)) =
      (Fintype.card V : ℝ) - η := by
    have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN.ne'
    field_simp
  linarith [configSum_def ξ]

private theorem exists_neg_one_add_div_le_of_le_configSum {V : Type*} [Fintype V] [Nonempty V]
    {ξ : V → ℝ} {η : ℝ} (hsum : -(Fintype.card V : ℝ) + η ≤ configSum ξ) :
    ∃ w : V, -1 + η / (Fintype.card V : ℝ) ≤ ξ w := by
  by_contra hall
  push Not at hall
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ∑ x : V, ξ x < ∑ _x : V, (-1 + η / (Fintype.card V : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hall x
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hmul : (Fintype.card V : ℝ) * (-1 + η / (Fintype.card V : ℝ)) =
      -(Fintype.card V : ℝ) + η := by
    have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN.ne'
    field_simp
  linarith [configSum_def ξ]

private theorem exists_dart_kind_jump_of_configSum_mem_Icc {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ} (hμ_pos : 0 < μ_pos)
    {ξ : V → ℝ} {a b : ℝ} (ha : -(Fintype.card V : ℝ) < a) (hb : b < (Fintype.card V : ℝ))
    (hsum : configSum ξ ∈ Set.Icc a b) :
    let N : ℝ := (Fintype.card V : ℝ)
    let η : ℝ := min (N + a) (N - b)
    ∃ d : G.Dart,
      min (1 / 2) (η / (2 * N)) ≤ kindProb (ξ d.fst) ∧
      ∀ u : ℝ, u ≤ kindProb (ξ d.fst) →
        μ_pos * η / (2 * N) ≤
          configSum (kindnessStep G μ_neg μ_pos ξ ⟨⟨some d⟩, u⟩) - configSum ξ := by
  classical
  intro N η
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 < η := lt_min (by dsimp only [N]; linarith) (by dsimp only [N]; linarith)
  have hη_le1 : η ≤ N + a := min_le_left _ _
  have hη_le2 : η ≤ N - b := min_le_right _ _
  have hd_select : ∃ d : G.Dart,
      min (1 / 2) (η / (2 * N)) ≤ kindProb (ξ d.fst) ∧ η / (2 * N) ≤ 1 - ξ d.snd := by
    by_cases hall : ∀ z : V, ξ z ≤ 1 - η / (2 * N)
    · obtain ⟨w, hw⟩ :=
        exists_neg_one_add_div_le_of_le_configSum (η := η)
          (by dsimp only [N] at hη_le1; linarith [hsum.1])
      obtain ⟨y, hwy⟩ := exists_adj_of_connected hG w
      refine ⟨⟨(w, y), hwy⟩, ?_, by linarith [hall y]⟩
      have hkp : η / (2 * N) ≤ kindProb (ξ w) := by
        rw [kindProb_def]
        have : (-1 + η / N) / 2 = -1 / 2 + η / (2 * N) := by ring
        linarith
      exact (min_le_right _ _).trans hkp
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      obtain ⟨v, hv⟩ :=
        exists_le_one_sub_div_of_configSum_le (η := η)
          (by dsimp only [N] at hη_le2; linarith [hsum.2])
      have hv' : ¬ (1 - η / (2 * N) < ξ v) := by
        have hdiv : η / (2 * N) ≤ η / N :=
          div_le_div_of_nonneg_left hη.le hN (by linarith)
        linarith
      obtain ⟨w⟩ := hG.preconnected u v
      obtain ⟨x, y, hxy, hx, hy⟩ :=
        exists_adj_of_walk (P := fun z ↦ 1 - η / (2 * N) < ξ z) w hu hv'
      refine ⟨⟨(x, y), hxy⟩, ?_, by linarith [not_lt.mp hy]⟩
      have hη_lt_2N : η < 2 * N := by
        have h1 : η ≤ (Fintype.card V : ℝ) + a := hη_le1
        have hlt : a < (Fintype.card V : ℝ) := (hsum.1.trans hsum.2).trans_lt hb
        dsimp only [N]
        linarith
      have hx_pos : 0 < ξ x := by
        have : η / (2 * N) < 1 := (div_lt_one (by linarith)).mpr hη_lt_2N
        linarith
      have hkp : 1 / 2 ≤ kindProb (ξ x) := by
        rw [kindProb_def]
        linarith
      exact (min_le_left _ _).trans hkp
  obtain ⟨d, hkp, hrec⟩ := hd_select
  refine ⟨d, hkp, fun u hu ↦ ?_⟩
  rw [kindnessStep_some G μ_neg μ_pos ξ rfl, ite_eq_left hu]
  have hsum_upd : configSum (Function.update ξ d.snd (kindUpdate μ_pos (ξ d.snd))) - configSum ξ =
      μ_pos * (1 - ξ d.snd) := by
    simp only [configSum_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.snd),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ d.snd)]
    have herase :
        ∑ x ∈ Finset.univ.erase d.snd, Function.update ξ d.snd (kindUpdate μ_pos (ξ d.snd)) x =
          ∑ x ∈ Finset.univ.erase d.snd, ξ x :=
      Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
    rw [herase, Function.update_self, kindUpdate_def]
    ring
  rw [hsum_upd]
  have hmul : μ_pos * (η / (2 * N)) ≤ μ_pos * (1 - ξ d.snd) :=
    mul_le_mul_of_nonneg_left hrec hμ_pos.le
  simpa only [mul_div_assoc] using hmul

private theorem stepMeasure_goodJump_ge {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ} (hμ_pos : 0 < μ_pos)
    {ξ : V → ℝ} (hξ : ∀ x, ξ x ∈ Set.Icc (-1 : ℝ) 1) {a b : ℝ}
    (ha : -(Fintype.card V : ℝ) < a) (hb : b < (Fintype.card V : ℝ))
    (hsum : configSum ξ ∈ Set.Icc a b) :
    let N : ℝ := (Fintype.card V : ℝ)
    let η : ℝ := min (N + a) (N - b)
    let p₀ : ℝ := (Nat.card G.Dart : ℝ)⁻¹ * min (1 / 2) (η / (2 * N))
    let δ : ℝ := μ_pos * η / (2 * N)
    0 < p₀ ∧ p₀ < 1 ∧ 0 < δ ∧
      ENNReal.ofReal p₀ ≤ ((dartChoiceMeasure G).prod unitMarkMeasure)
        {q : DartChoice G × ℝ |
          δ ≤ configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ} := by
  classical
  intro N η p₀ δ
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 < η := lt_min (by dsimp only [N]; linarith) (by dsimp only [N]; linarith)
  have hd_ne : Nonempty G.Dart := nonempty_dart_of_connected hG
  have hd_fin : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  have hd_pos : (0 : ℝ) < Nat.card G.Dart := Nat.cast_pos.mpr Nat.card_pos
  have hd_ge_one : (1 : ℝ) ≤ Nat.card G.Dart := by
    exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  have hmin_pos : 0 < min (1 / 2) (η / (2 * N)) :=
    lt_min (by norm_num) (div_pos hη (by linarith))
  have hmin_le : min (1 / 2) (η / (2 * N)) ≤ 1 / 2 := min_le_left _ _
  have hp₀_pos : 0 < p₀ := mul_pos (inv_pos.mpr hd_pos) hmin_pos
  have hp₀_lt_one : p₀ < 1 := by
    have hinv_le : (Nat.card G.Dart : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge_one
    have : p₀ ≤ 1 * (1 / 2) :=
      mul_le_mul hinv_le hmin_le hmin_pos.le zero_le_one
    linarith
  have hδ_pos : 0 < δ := div_pos (mul_pos hμ_pos hη) (by linarith)
  refine ⟨hp₀_pos, hp₀_lt_one, hδ_pos, ?_⟩
  obtain ⟨d, hkp, hjump⟩ :=
    exists_dart_kind_jump_of_configSum_mem_Icc hG hμ_pos ha hb hsum
  have hrect_sub : ({⟨some d⟩} : Set (DartChoice G)) ×ˢ Set.Iic (kindProb (ξ d.fst)) ⊆
      {q : DartChoice G × ℝ |
        δ ≤ configSum (kindnessStep G μ_neg μ_pos ξ q) - configSum ξ} := by
    rintro ⟨c, u⟩ ⟨hc, hu⟩
    simp only [Set.mem_singleton_iff] at hc
    subst hc
    exact hjump u hu
  have hkp_mem : kindProb (ξ d.fst) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨kindProb_nonneg (hξ d.fst), kindProb_le_one (hξ d.fst)⟩
  have hrect_meas : ((dartChoiceMeasure G).prod unitMarkMeasure)
      (({⟨some d⟩} : Set (DartChoice G)) ×ˢ Set.Iic (kindProb (ξ d.fst))) =
      ENNReal.ofReal ((Nat.card G.Dart : ℝ)⁻¹ * kindProb (ξ d.fst)) := by
    rw [Measure.prod_prod, dartChoiceMeasure_singleton_some,
      ENNReal.ofReal_mul (inv_nonneg.mpr hd_pos.le), ENNReal.ofReal_inv_of_pos hd_pos,
      ENNReal.ofReal_natCast]
    refine congrArg (((Nat.card G.Dart : ℝ≥0∞))⁻¹ * ·) ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top unitMarkMeasure _) ENNReal.ofReal_ne_top,
      ← measureReal_def, unitMarkMeasure_real_Iic hkp_mem, ENNReal.toReal_ofReal hkp_mem.1]
  have hprod_le : ENNReal.ofReal p₀ ≤
      ENNReal.ofReal ((Nat.card G.Dart : ℝ)⁻¹ * kindProb (ξ d.fst)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hkp (inv_nonneg.mpr hd_pos.le))
  exact hprod_le.trans (hrect_meas ▸ measure_mono hrect_sub)

/-! ### Section 2: Geometric Decay of Stalled Trajectories and Interior Limit Exclusion -/

private def prefixConfig {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ) :
    (n : ℕ) → ((V → ℝ) × (Fin n → DartChoice G × ℝ)) → V → ℝ
  | 0, p => fun x ↦ clampUnit (p.1 x)
  | n + 1, p =>
      kindnessStep G μ_neg μ_pos
        (prefixConfig G μ_neg μ_pos n (p.1, fun i : Fin n ↦ p.2 i.castSucc))
        (p.2 (Fin.last n))

private theorem embeddedKindness_eq_prefixConfig {V : Type*} (G : SimpleGraph V) (μ_neg μ_pos : ℝ)
    (n : ℕ) (ω_m : KindnessMarks G) :
    embeddedKindness G μ_neg μ_pos n ω_m = prefixConfig G μ_neg μ_pos n (marksPrefix G n ω_m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [embeddedKindness_succ, ih]
    rfl

private theorem measurable_kindnessStep_eval {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (x : V) :
    Measurable
      (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindnessStep G μ_neg μ_pos pq.1 pq.2 x) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  cases nonempty_fintype G.Dart
  have heq : (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦
      kindnessStep G μ_neg μ_pos pq.1 pq.2 x) =
      fun pq ↦
        if pq.2.1.val = none then pq.1 x
        else ∑ d : G.Dart,
          if pq.2.1.val = some d then
            if x = d.snd then
              if pq.2.2 ≤ kindProb (pq.1 d.fst) then
                kindUpdate μ_pos (pq.1 d.snd)
              else
                unkindUpdate μ_neg (pq.1 d.snd)
            else pq.1 x
          else 0 := by
    funext ⟨ξ, q⟩
    cases hq : q.1.val with
    | none => simp [kindnessStep_none G μ_neg μ_pos ξ (q := q) hq]
    | some d =>
      rw [kindnessStep_some G μ_neg μ_pos ξ hq]
      simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
      rw [Finset.sum_eq_single d]
      · by_cases hxd : x = d.snd <;> simp [hxd]
      · intro b _ hbd
        simp [hbd.symm]
      · intro hmem
        exact absurd (Finset.mem_univ d) hmem
  rw [heq]
  have hnone_set : MeasurableSet {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = none} := by
    have hpre : {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = none} =
        (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.2.1) ⁻¹' {⟨none⟩} := by
      ext pq
      simp [DartChoice.ext_iff]
    rw [hpre]
    exact (measurable_snd.fst) (measurableSet_singleton _)
  refine Measurable.ite hnone_set
    ((measurable_pi_apply x).comp measurable_fst)
    (Finset.measurable_fun_sum _ fun d _ ↦ ?_)
  have hd_set : MeasurableSet {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = some d} := by
    have hpre : {pq : (V → ℝ) × (DartChoice G × ℝ) | pq.2.1.val = some d} =
        (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.2.1) ⁻¹' {⟨some d⟩} := by
      ext pq
      simp [DartChoice.ext_iff]
    rw [hpre]
    exact (measurable_snd.fst) (measurableSet_singleton _)
  refine Measurable.ite hd_set ?_ measurable_const
  by_cases hxd : x = d.snd
  · simp only [hxd, ↓reduceIte]
    have hm_fst : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.1 d.fst) :=
      (measurable_pi_apply d.fst).comp measurable_fst
    have hm_snd : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ pq.1 d.snd) :=
      (measurable_pi_apply d.snd).comp measurable_fst
    have hm_kp : Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindProb (pq.1 d.fst)) :=
      measurable_const.add (hm_fst.div measurable_const)
    refine Measurable.ite (measurableSet_le measurable_snd.snd hm_kp) ?_ ?_
    · exact hm_snd.add (measurable_const.mul (measurable_const.sub hm_snd))
    · exact hm_snd.sub (measurable_const.mul (measurable_const.add hm_snd))
  · simp only [hxd, ↓reduceIte]
    exact (measurable_pi_apply x).comp measurable_fst

private theorem measurable_kindnessStep {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) :
    Measurable (fun pq : (V → ℝ) × (DartChoice G × ℝ) ↦ kindnessStep G μ_neg μ_pos pq.1 pq.2) :=
  measurable_pi_iff.mpr fun x ↦ measurable_kindnessStep_eval G μ_neg μ_pos x

private theorem measurable_prefixConfig {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (n : ℕ) :
    Measurable (prefixConfig G μ_neg μ_pos n) := by
  induction n with
  | zero =>
    exact measurable_pi_iff.mpr fun x ↦
      measurable_clampUnit.comp ((measurable_pi_apply x).comp measurable_fst)
  | succ n ih =>
    have hm_prev : Measurable
        (fun p : (V → ℝ) × (Fin (n + 1) → DartChoice G × ℝ) ↦
          prefixConfig G μ_neg μ_pos n (p.1, fun i : Fin n ↦ p.2 i.castSucc)) :=
      ih.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd))
    have hm_last : Measurable
        (fun p : (V → ℝ) × (Fin (n + 1) → DartChoice G × ℝ) ↦ p.2 (Fin.last n)) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_snd
    exact (measurable_kindnessStep G μ_neg μ_pos).comp (hm_prev.prodMk hm_last)

private def stalledEvent {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos a b δ : ℝ)
    (n : ℕ) : Set (KindnessMarks G) :=
  {ω_m | discreteTotalKindness G μ_neg μ_pos n ω_m ∈ Set.Icc a b ∧
    discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
      discreteTotalKindness G μ_neg μ_pos n ω_m < δ}

private def stalledBlock {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos a b δ : ℝ)
    (M k : ℕ) : Set (KindnessMarks G) :=
  ⋂ j ∈ Finset.range k, stalledEvent G μ_neg μ_pos a b δ (M + j)

private theorem stalledBlock_eq_preimage_marksPrefix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos a b δ : ℝ) (M k : ℕ) :
    ∃ S : Set ((V → ℝ) × (Fin (M + k) → DartChoice G × ℝ)),
      MeasurableSet S ∧ stalledBlock G μ_neg μ_pos a b δ M k = marksPrefix G (M + k) ⁻¹' S := by
  classical
  let proj : ∀ {m : ℕ}, m ≤ M + k → ((V → ℝ) × (Fin (M + k) → DartChoice G × ℝ)) →
      ((V → ℝ) × (Fin m → DartChoice G × ℝ)) :=
    fun hm p ↦ (p.1, fun i ↦ p.2 (Fin.castLE hm i))
  have hm_proj : ∀ {m : ℕ} (hm : m ≤ M + k), Measurable (proj hm) := fun hm ↦
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd)
  let S : Set ((V → ℝ) × (Fin (M + k) → DartChoice G × ℝ)) :=
    ⋂ j ∈ Finset.range k,
      {p | configSum (prefixConfig G μ_neg μ_pos (M + j)
              (proj (by have := Finset.mem_range.mp ‹j ∈ Finset.range k›; omega) p))
            ∈ Set.Icc a b ∧
          configSum (prefixConfig G μ_neg μ_pos (M + j + 1)
              (proj (by have := Finset.mem_range.mp ‹j ∈ Finset.range k›; omega) p)) -
            configSum (prefixConfig G μ_neg μ_pos (M + j)
              (proj (by have := Finset.mem_range.mp ‹j ∈ Finset.range k›; omega) p)) < δ}
  refine ⟨S, ?_, ?_⟩
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    have hj1 : M + j ≤ M + k := by have := Finset.mem_range.mp hj; omega
    have hj2 : M + j + 1 ≤ M + k := by have := Finset.mem_range.mp hj; omega
    have hm1 : Measurable (fun p ↦ configSum (prefixConfig G μ_neg μ_pos (M + j) (proj hj1 p))) :=
      (measurable_configSum V).comp
        ((measurable_prefixConfig G μ_neg μ_pos (M + j)).comp (hm_proj hj1))
    have hm2 : Measurable
        (fun p ↦ configSum (prefixConfig G μ_neg μ_pos (M + j + 1) (proj hj2 p))) :=
      (measurable_configSum V).comp
        ((measurable_prefixConfig G μ_neg μ_pos (M + j + 1)).comp (hm_proj hj2))
    exact (hm1 measurableSet_Icc).inter ((hm2.sub hm1) measurableSet_Iio)
  · ext ω_m
    simp only [stalledBlock, stalledEvent, S, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
      discreteTotalKindness_def, embeddedKindness_eq_prefixConfig]
    refine forall₂_congr fun j hj ↦ ?_
    rfl

private theorem measure_stalledBlock_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ_pos_gt : 0 < μ_pos) {a b : ℝ}
    (ha : -(Fintype.card V : ℝ) < a) (hb : b < (Fintype.card V : ℝ)) (M k : ℕ) :
    let N : ℝ := (Fintype.card V : ℝ)
    let η : ℝ := min (N + a) (N - b)
    let p₀ : ℝ := (Nat.card G.Dart : ℝ)⁻¹ * min (1 / 2) (η / (2 * N))
    let δ : ℝ := μ_pos * η / (2 * N)
    kindnessMarksMeasure G (stalledBlock G μ_neg μ_pos a b δ M k) ≤
      ENNReal.ofReal (1 - p₀) ^ k := by
  classical
  intro N η p₀ δ
  have hp_mem : ∀ (n : ℕ) (r : (V → ℝ) × (Fin n → DartChoice G × ℝ)) (x : V),
      prefixConfig G μ_neg μ_pos n r x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n
    induction n with
    | zero => intro r x; exact clampUnit_mem_Icc (r.1 x)
    | succ n ih =>
      intro r x
      exact kindnessStep_mem_Icc G hμ_neg hμ_pos
        (ih (r.1, fun i : Fin n ↦ r.2 i.castSucc)) (r.2 (Fin.last n)) x
  induction k with
  | zero =>
    simp [stalledBlock]
  | succ k ih =>
    have hsucc_eq : stalledBlock G μ_neg μ_pos a b δ M (k + 1) =
        stalledBlock G μ_neg μ_pos a b δ M k ∩ stalledEvent G μ_neg μ_pos a b δ (M + k) := by
      ext ω_m
      simp only [stalledBlock, Finset.range_add_one, Finset.mem_insert, Set.mem_iInter,
        Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inr hj), h k (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ j hj ↦ hj.elim (fun hjk ↦ hjk ▸ h2) (h1 j)⟩
    rw [hsucc_eq, pow_succ']
    obtain ⟨S, hS_meas, hS_eq⟩ := stalledBlock_eq_preimage_marksPrefix G μ_neg μ_pos a b δ M k
    let n := M + k
    let μStep : Measure (DartChoice G × ℝ) := (dartChoiceMeasure G).prod unitMarkMeasure
    let E : Set (((V → ℝ) × (Fin n → DartChoice G × ℝ)) × (DartChoice G × ℝ)) :=
      {pq | pq.1 ∈ S ∧ configSum (prefixConfig G μ_neg μ_pos n pq.1) ∈ Set.Icc a b ∧
        configSum (kindnessStep G μ_neg μ_pos (prefixConfig G μ_neg μ_pos n pq.1) pq.2) -
          configSum (prefixConfig G μ_neg μ_pos n pq.1) < δ}
    have hE_meas : MeasurableSet E := by
      have hm_p : Measurable
          (fun pq : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) × (DartChoice G × ℝ) ↦
            configSum (prefixConfig G μ_neg μ_pos n pq.1)) :=
        (measurable_configSum V).comp
          ((measurable_prefixConfig G μ_neg μ_pos n).comp measurable_fst)
      have hm_q : Measurable
          (fun pq : ((V → ℝ) × (Fin n → DartChoice G × ℝ)) × (DartChoice G × ℝ) ↦
            configSum (kindnessStep G μ_neg μ_pos (prefixConfig G μ_neg μ_pos n pq.1) pq.2)) :=
        (measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
          (((measurable_prefixConfig G μ_neg μ_pos n).comp measurable_fst).prodMk measurable_snd))
      exact (hS_meas.preimage measurable_fst).inter
        ((hm_p measurableSet_Icc).inter ((hm_q.sub hm_p) measurableSet_Iio))
    have hinter_eq : stalledBlock G μ_neg μ_pos a b δ M k ∩ stalledEvent G μ_neg μ_pos a b δ n =
        (fun ω_m ↦ (marksPrefix G n ω_m, stepPair G n ω_m)) ⁻¹' E := by
      rw [hS_eq]
      ext ω_m
      simp only [E, stalledEvent, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        discreteTotalKindness_def, embeddedKindness_eq_prefixConfig]
      rfl
    have hm_pair : Measurable
        (fun ω_m : KindnessMarks G ↦ (marksPrefix G n ω_m, stepPair G n ω_m)) :=
      (measurable_marksPrefix G n).prodMk (measurable_stepPair G n)
    have hprod_map : Measure.map (fun ω_m ↦ (marksPrefix G n ω_m, stepPair G n ω_m))
        (kindnessMarksMeasure G) =
        ((kindnessMarksMeasure G).map (marksPrefix G n)).prod μStep := by
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_marksPrefix G n).aemeasurable (measurable_stepPair G n).aemeasurable).mp
        (indepFun_marksPrefix_stepPair G n)
      rwa [(hasLaw_stepPair G n).map_eq] at h1
    rw [hinter_eq, ← Measure.map_apply hm_pair hE_meas, hprod_map, Measure.prod_apply hE_meas]
    have hslice : ∀ p, μStep (Prod.mk p ⁻¹' E) ≤
        S.indicator (fun _ ↦ ENNReal.ofReal (1 - p₀)) p := by
      intro p
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS]
        by_cases hsum : configSum (prefixConfig G μ_neg μ_pos n p) ∈ Set.Icc a b
        · obtain ⟨hp₀_pos, _, _, hgood⟩ :=
            stepMeasure_goodJump_ge hG hμ_pos_gt (hp_mem n p) ha hb hsum
          let Good : Set (DartChoice G × ℝ) :=
            {q | δ ≤ configSum (kindnessStep G μ_neg μ_pos (prefixConfig G μ_neg μ_pos n p) q) -
              configSum (prefixConfig G μ_neg μ_pos n p)}
          have hGood_meas : MeasurableSet Good := by
            have hm_step : Measurable (fun q : DartChoice G × ℝ ↦
                configSum (kindnessStep G μ_neg μ_pos (prefixConfig G μ_neg μ_pos n p) q)) :=
              (measurable_configSum V).comp ((measurable_kindnessStep G μ_neg μ_pos).comp
                (measurable_const.prodMk measurable_id))
            exact (hm_step.sub measurable_const) measurableSet_Ici
          have hsub_compl : Prod.mk p ⁻¹' E ⊆ Goodᶜ := by
            intro q hq
            exact not_le.mpr hq.2.2
          have hcompl_eq : μStep Goodᶜ = 1 - μStep Good := by
            rw [prob_compl_eq_one_sub hGood_meas]
          have hle_sub : 1 - μStep Good ≤ 1 - ENNReal.ofReal p₀ :=
            tsub_le_tsub_left hgood 1
          have hone_sub : (1 : ℝ≥0∞) - ENNReal.ofReal p₀ = ENNReal.ofReal (1 - p₀) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp₀_pos.le]
          exact (measure_mono hsub_compl).trans ((hcompl_eq ▸ hle_sub).trans_eq hone_sub)
        · have hempty : Prod.mk p ⁻¹' E = ∅ := by
            ext q
            simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and]
            exact fun _ hmem _ ↦ hsum hmem
          simp [hempty]
      · rw [Set.indicator_of_notMem hpS]
        have hempty : Prod.mk p ⁻¹' E = ∅ := by
          ext q
          simp [E, hpS]
        simp [hempty]
    calc
      ∫⁻ p, μStep (Prod.mk p ⁻¹' E) ∂(kindnessMarksMeasure G).map (marksPrefix G n)
        ≤ ∫⁻ p, S.indicator (fun _ ↦ ENNReal.ofReal (1 - p₀)) p
            ∂(kindnessMarksMeasure G).map (marksPrefix G n) :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (1 - p₀) * ((kindnessMarksMeasure G).map (marksPrefix G n)) S := by
          rw [lintegral_indicator_const hS_meas, mul_comm]
      _ = ENNReal.ofReal (1 - p₀) *
            kindnessMarksMeasure G (stalledBlock G μ_neg μ_pos a b δ M k) := by
          rw [Measure.map_apply (measurable_marksPrefix G n) hS_meas, ← hS_eq]
      _ ≤ ENNReal.ofReal (1 - p₀) * ENNReal.ofReal (1 - p₀) ^ k :=
          mul_le_mul_of_nonneg_left ih bot_le

private theorem ae_not_tendsto_discreteTotalKindness_mem_Ioo {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ_pos_gt : 0 < μ_pos) {a b : ℝ}
    (ha : -(Fintype.card V : ℝ) < a) (hb : b < (Fintype.card V : ℝ)) (hab : a < b) :
    ∀ᵐ ω_m ∂kindnessMarksMeasure G,
      ∀ L ∈ Set.Ioo a b,
        ¬ Filter.Tendsto (fun n ↦ discreteTotalKindness G μ_neg μ_pos n ω_m) atTop (𝓝 L) := by
  let N : ℝ := (Fintype.card V : ℝ)
  let η : ℝ := min (N + a) (N - b)
  let p₀ : ℝ := (Nat.card G.Dart : ℝ)⁻¹ * min (1 / 2) (η / (2 * N))
  let δ : ℝ := μ_pos * η / (2 * N)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 < η := lt_min (by dsimp only [N]; linarith) (by dsimp only [N]; linarith)
  have hd_ne : Nonempty G.Dart := nonempty_dart_of_connected hG
  have hd_fin : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
  have hd_pos : (0 : ℝ) < Nat.card G.Dart := Nat.cast_pos.mpr Nat.card_pos
  have hmin_pos : 0 < min (1 / 2) (η / (2 * N)) :=
    lt_min (by norm_num) (div_pos hη (by linarith))
  have hp₀_pos : 0 < p₀ := mul_pos (inv_pos.mpr hd_pos) hmin_pos
  have hδ_pos : 0 < δ := div_pos (mul_pos hμ_pos_gt hη) (by linarith)
  have hnull_M : ∀ M : ℕ,
      kindnessMarksMeasure G (⋂ k : ℕ, stalledBlock G μ_neg μ_pos a b δ M k) = 0 := by
    intro M
    have htend : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - p₀) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr (by linarith))
    have hblock_le : ∀ k : ℕ,
        kindnessMarksMeasure G (stalledBlock G μ_neg μ_pos a b δ M k) ≤
          ENNReal.ofReal (1 - p₀) ^ k :=
      fun k ↦ measure_stalledBlock_le hG hμ_neg hμ_pos hμ_pos_gt ha hb M k
    have hle0 : kindnessMarksMeasure G (⋂ k : ℕ, stalledBlock G μ_neg μ_pos a b δ M k) ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun k ↦
        (measure_mono
          (Set.iInter_subset (fun j ↦ stalledBlock G μ_neg μ_pos a b δ M j) k)).trans
            (hblock_le k))
    exact le_antisymm hle0 bot_le
  have hnull_union :
      kindnessMarksMeasure G (⋃ M : ℕ, ⋂ k : ℕ, stalledBlock G μ_neg μ_pos a b δ M k) = 0 :=
    measure_iUnion_null hnull_M
  rw [ae_iff]
  refine measure_mono_null (fun ω_m hω ↦ ?_) hnull_union
  simp only [Set.mem_ofPred_eq, not_forall, Classical.not_not] at hω
  obtain ⟨L, hL_mem, hlim⟩ := hω
  have hev_Ioo : ∀ᶠ n in atTop, discreteTotalKindness G μ_neg μ_pos n ω_m ∈ Set.Ioo a b :=
    hlim (Ioo_mem_nhds hL_mem.1 hL_mem.2)
  have hdiff_lim : Filter.Tendsto
      (fun n ↦ discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
        discreteTotalKindness G μ_neg μ_pos n ω_m) atTop (𝓝 0) := by
    have h := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
    simpa [Function.comp_def] using h
  have hev_diff : ∀ᶠ n in atTop,
      discreteTotalKindness G μ_neg μ_pos (n + 1) ω_m -
        discreteTotalKindness G μ_neg μ_pos n ω_m < δ :=
    hdiff_lim (Iio_mem_nhds hδ_pos)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_Ioo.and hev_diff)
  refine Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
  obtain ⟨hIoo, hlt⟩ := hM (M + j) (Nat.le_add_right M j)
  exact ⟨Set.Ioo_subset_Icc_self hIoo, hlt⟩

/-! ### Section 3: Almost Sure Convergence to Monochromatic Configurations (Lemma 3) -/

/-- Discrete aggregate kindness $X_n$ converges almost surely under `kindnessMarksMeasure G` to
either $+|V|$ or $-|V|$ when $0 \le \mu_- < \mu_+ \le 1$ on a finite connected nontrivial graph. -/
theorem ae_tendsto_discreteTotalKindness_endpoints {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) :
    ∀ᵐ ω_m ∂kindnessMarksMeasure G,
      Filter.Tendsto (fun n ↦ discreteTotalKindness G μ_neg μ_pos n ω_m) atTop
          (𝓝 (Fintype.card V : ℝ)) ∨
        Filter.Tendsto (fun n ↦ discreteTotalKindness G μ_neg μ_pos n ω_m) atTop
          (𝓝 (-(Fintype.card V : ℝ))) := by
  have hμ_pos_gt : 0 < μ_pos := lt_of_le_of_lt hμ_neg.1 hμ
  have hsub := discreteTotalKindness_submartingale G hμ_neg hμ_pos hμ.le
  have hbdd : ∀ n : ℕ, eLpNorm (discreteTotalKindness G μ_neg μ_pos n) 1 (kindnessMarksMeasure G) ≤
      ENNReal.ofReal (Fintype.card V : ℝ) := by
    intro n
    have hm := (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos).measurable_step n
    refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable
      (C := (Fintype.card V : ℝ)) (Eventually.of_forall fun ω_m ↦ ?_)).trans ?_
    · simpa [Real.norm_eq_abs] using abs_discreteTotalKindness_le_card G hμ_neg hμ_pos n ω_m
    · simp
  have hae_lim := hsub.exists_ae_tendsto_of_bdd ((iSup_le hbdd).trans_lt ENNReal.ofReal_lt_top)
  have hcard_ge_two : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  have hae_grid : ∀ᵐ ω_m ∂kindnessMarksMeasure G, ∀ k : ℕ,
      ∀ L ∈ Set.Ioo (-(Fintype.card V : ℝ) + 1 / (k + 2 : ℝ))
          ((Fintype.card V : ℝ) - 1 / (k + 2 : ℝ)),
        ¬ Filter.Tendsto (fun n ↦ discreteTotalKindness G μ_neg μ_pos n ω_m) atTop (𝓝 L) := by
    rw [ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk_le_half : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ae_not_tendsto_discreteTotalKindness_mem_Ioo hG hμ_neg hμ_pos hμ_pos_gt
      (by linarith) (by linarith) (by linarith)
  filter_upwards [hae_lim, hae_grid] with ω_m ⟨L, hL⟩ hgrid
  have habs_L : |L| ≤ (Fintype.card V : ℝ) := by
    have habs_lim := hL.abs
    exact le_of_tendsto' habs_lim fun n ↦ abs_discreteTotalKindness_le_card G hμ_neg hμ_pos n ω_m
  obtain ⟨hL_ge, hL_le⟩ := abs_le.mp habs_L
  by_cases hL_eq_pos : L = (Fintype.card V : ℝ)
  · exact Or.inl (hL_eq_pos ▸ hL)
  · by_cases hL_eq_neg : L = -(Fintype.card V : ℝ)
    · exact Or.inr (hL_eq_neg ▸ hL)
    · exfalso
      have hL_gt : -(Fintype.card V : ℝ) < L := lt_of_le_of_ne hL_ge (Ne.symm hL_eq_neg)
      have hL_lt : L < (Fintype.card V : ℝ) := lt_of_le_of_ne hL_le hL_eq_pos
      let d : ℝ := min (L + (Fintype.card V : ℝ)) ((Fintype.card V : ℝ) - L)
      have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd_pos
      have hk2 : 1 / ((k : ℝ) + 2) < d := by
        have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        exact hle.trans_lt hk
      have hd1 : d ≤ L + (Fintype.card V : ℝ) := min_le_left _ _
      have hd2 : d ≤ (Fintype.card V : ℝ) - L := min_le_right _ _
      exact hgrid k L ⟨by linarith, by linarith⟩ hL

/-- Discrete embedded kindness $\xi_n$ converges almost surely under `kindnessMarksMeasure G` to
either $+\mathbf{1}_V$ or $-\mathbf{1}_V$ when $0 \le \mu_- < \mu_+ \le 1$ on a finite connected
nontrivial graph. -/
theorem ae_tendsto_embeddedKindness_pure {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) :
    ∀ᵐ ω_m ∂kindnessMarksMeasure G,
      Filter.Tendsto (fun n ↦ embeddedKindness G μ_neg μ_pos n ω_m) atTop (𝓝 (pureKind V)) ∨
        Filter.Tendsto (fun n ↦ embeddedKindness G μ_neg μ_pos n ω_m) atTop (𝓝 (pureUnkind V)) := by
  let _ : Fintype V := Fintype.ofFinite V
  filter_upwards [ae_tendsto_discreteTotalKindness_endpoints hG hμ_neg hμ_pos hμ] with ω_m hlim
  have hmem : ∀ n x, embeddedKindness G μ_neg μ_pos n ω_m x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun n x ↦ embeddedKindness_mem_Icc G hμ_neg hμ_pos n ω_m x
  rcases hlim with hpos | hneg
  · exact Or.inl ((tendsto_configSum_nhds_card_iff hmem).mp hpos)
  · exact Or.inr ((tendsto_configSum_nhds_neg_card_iff hmem).mp hneg)

/-- **Lemma 3 (`\label{lem:convergence}`).** On a finite connected nontrivial graph $G$, when
$0 \le \mu_- < \mu_+ \le 1$, the continuous-time kindness process $\xi_t$ converges almost surely
under `kindnessMeasure G` to either $+\mathbf{1}_V$ or $-\mathbf{1}_V$. -/
theorem ae_tendsto_kindnessProcess_pure {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) :
    ∀ᵐ ω ∂kindnessMeasure G,
      Filter.Tendsto (fun t ↦ kindnessProcess G μ_neg μ_pos t ω) atTop (𝓝 (pureKind V)) ∨
        Filter.Tendsto (fun t ↦ kindnessProcess G μ_neg μ_pos t ω) atTop (𝓝 (pureUnkind V)) := by
  have hae_disc : ∀ᵐ ω ∂kindnessMeasure G,
      Filter.Tendsto (fun n ↦ embeddedKindness G μ_neg μ_pos n ω.1) atTop (𝓝 (pureKind V)) ∨
        Filter.Tendsto (fun n ↦ embeddedKindness G μ_neg μ_pos n ω.1) atTop (𝓝 (pureUnkind V)) :=
    (measurePreserving_fst (μ := kindnessMarksMeasure G)
      (ν := clockStreamMeasure G)).quasiMeasurePreserving.ae
      (ae_tendsto_embeddedKindness_pure hG hμ_neg hμ_pos hμ)
  have hae_clock := ae_tendsto_networkJumpCount_atTop G (nonempty_dart_of_connected hG)
  filter_upwards [hae_disc, hae_clock] with ω hdisc hclock
  rcases hdisc with hpos | hneg
  · exact Or.inl (hpos.comp hclock)
  · exact Or.inr (hneg.comp hclock)

/-- For any $0 < \varepsilon < 1/2$, the exit time $T_\varepsilon$ is finite almost surely under
`kindnessMeasure G`. -/
theorem ae_exitTime_lt_top {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∀ᵐ ω ∂kindnessMeasure G, exitTime G μ_neg μ_pos ε ω < ⊤ := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  filter_upwards [ae_tendsto_kindnessProcess_pure hG hμ_neg hμ_pos hμ] with ω hlim
  have hmem : ∀ t x, kindnessProcess G μ_neg μ_pos t ω x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun t x ↦ kindnessProcess_mem_Icc G hμ_neg hμ_pos t ω x
  rcases hlim with hpos | hneg
  · have hsum : Filter.Tendsto (fun t ↦ totalKindness G μ_neg μ_pos t ω) atTop
        (𝓝 (Fintype.card V : ℝ)) :=
      (tendsto_configSum_nhds_card_iff hmem).mpr hpos
    have hlt : (1 - ε) * (Fintype.card V : ℝ) < (Fintype.card V : ℝ) := by nlinarith
    have hev : ∀ᶠ t in atTop, (1 - ε) * (Fintype.card V : ℝ) < totalKindness G μ_neg μ_pos t ω :=
      hsum (Ioi_mem_nhds hlt)
    obtain ⟨t, ht⟩ := hev.exists
    rw [exitTime_def, MeasureTheory.hittingAfter, ite_eq_left ⟨t, t.2, Or.inr ht⟩]
    exact WithTop.coe_lt_top _
  · have hsum : Filter.Tendsto (fun t ↦ totalKindness G μ_neg μ_pos t ω) atTop
        (𝓝 (-(Fintype.card V : ℝ))) :=
      (tendsto_configSum_nhds_neg_card_iff hmem).mpr hneg
    have hlt : -(Fintype.card V : ℝ) < -ε * (Fintype.card V : ℝ) := by nlinarith
    have hev : ∀ᶠ t in atTop, totalKindness G μ_neg μ_pos t ω < -ε * (Fintype.card V : ℝ) :=
      hsum (Iio_mem_nhds hlt)
    obtain ⟨t, ht⟩ := hev.exists
    rw [exitTime_def, MeasureTheory.hittingAfter, ite_eq_left ⟨t, t.2, Or.inl ht⟩]
    exact WithTop.coe_lt_top _

end Papers.arxiv_2402_02579
