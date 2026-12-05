module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.RationalTerminationGrid

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Induced Interval Exchange Transformation and Ergodicity Transfer for Theorem 5

This module constructs and conjugates the genuine induced interval exchange transformation `T` on
`[0, k)` and its `Q`-magnification `T_Q` on `[0, Q * k)` associated to `P.dissipativeEdgeMap α`
restricted to `infSkyscraper P α` under the rational-barrier-endpoint hypothesis of Theorem 5
(`paper-ids-bcy.tex:3082–3093`):

- **`exists_conjugated_magnified_iet`**: constructs `T`, `T_Q := magnifyIET Q hQ1 T`, and
  measure-preserving inverse charts `(Φ, Φ_inv)` conjugating `P.dissipativeEdgeMap α` on
  `infSkyscraper P α` to `T` on `[0, k)` with all `T_Q` discontinuities modulo `1` inside
  `critPts (Q * α) ℓ₀`.
- **`ergodic_of_magnified_iet_connected`**: transfers ergodicity and unique ergodicity from
  `lem41` on `T_Q` down to `T` via `x ↦ Q * x`, and pulls ergodicity back along `(Φ, Φ_inv)` to
  `P.dissipativeEdgeMap α` on `infSkyscraper P α`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section InducedIETConstruction

private lemma sum_sub_telescope {p : ℕ} (γ : Fin (p + 1) → ℝ) :
    ∑ j : Fin p, (γ j.succ - γ j.castSucc) = γ (Fin.last p) - γ 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih (fun i ↦ γ i.castSucc), Fin.succ_last, Fin.castSucc_zero]
    ring

private lemma iUnion_Ico_orderEmb {p : ℕ} {γ : Fin (p + 1) → ℝ} (hγ : StrictMono γ) :
    (⋃ j : Fin p, Ico (γ j.castSucc) (γ j.succ)) = Ico (γ 0) (γ (Fin.last p)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show (⋃ j : Fin (p + 1), Ico (γ j.castSucc) (γ j.succ)) =
        (⋃ j : Fin p, Ico (γ j.castSucc.castSucc) (γ j.succ.castSucc)) ∪
          Ico (γ (Fin.last p).castSucc) (γ (Fin.last p).succ) from by
      ext x; simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨j, hj⟩ ↦ (Fin.eq_castSucc_or_eq_last j).elim
        (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by simpa [hi] using hj⟩)
        (fun hi ↦ Or.inr (by simpa [hi] using hj)),
        fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simpa using hi⟩)
          (fun hi ↦ ⟨Fin.last p, by simpa using hi⟩)⟩,
      ih (fun a b hab ↦ hγ (Fin.castSucc_lt_castSucc_iff.mpr hab)), Fin.castSucc_zero,
      Fin.succ_last]
    exact Ico_union_Ico_eq_Ico (hγ.monotone (Fin.zero_le _)) (hγ.monotone (Fin.le_last _))

private lemma ae_fiber_card_infSkyscraper {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {k : ℕ}
    (hk_rec : P.phaseMeasure (P.recurrentSet α) = (k : ℝ≥0∞)) :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ({ c : Sq | (c, y) ∈ infSkyscraper P α }).ncard = k := by
  classical
  let _ : Fintype Sq := Fintype.ofFinite Sq
  let μ₀ := volume.restrict (Ico (0 : ℝ) 1)
  let M : ℝ → ℕ := fun y ↦ (Finset.univ.filter fun c : Sq ↦ (c, y) ∈ infSkyscraper P α).card
  have hsky_m := measurableSet_infSkyscraper P hα0 hα hne
  have hMm : Measurable M :=
    (show M = fun y ↦ ∑ c : Sq, if (c, y) ∈ infSkyscraper P α then 1 else 0 from
      funext fun y ↦ by dsimp [M]; rw [Finset.card_filter]) ▸
      Finset.measurable_sum Finset.univ fun c _ ↦
        Measurable.ite (measurable_prodMk_left hsky_m) measurable_const measurable_const
  have hMm' : Measurable (fun y ↦ (M y : ℝ≥0∞)) := (measurable_of_countable _).comp hMm
  have hcoll0 : μ₀ (collYSet P α) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq (volume_collYSet_eq_zero P hα0 hα hne))
      bot_le
  have hcoll_ae : ∀ᵐ y ∂μ₀, circleRot α y ∉ collYSet P α := compl_mem_ae_iff.mpr (by
    rw [(measurePreserving_circleRot α).measure_preimage (NullMeasurableSet.of_null hcoll0),
      hcoll0])
  have hM_le : ∀ᵐ y ∂μ₀, M y ≤ M (circleRot α y) := hcoll_ae.mono fun y hy ↦
    Finset.card_le_card_of_injOn (fun c ↦ (P.dissipativeEdgeMap α (c, y)).1)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hm := mapsTo_dissipativeEdgeMap_infSkyscraper P hα0 hα hne (Finset.mem_filter.mp hc).2
        rwa [← dissipativeEdgeMap_snd_eq P α (c, y)]⟩)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ congrArg Prod.fst (dissipativeEdgeMap_injOn_of_not_mem_coll P hα0 hα
        hne (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2
        (by rwa [dissipativeEdgeMap_snd_eq])
        (Prod.ext hEq (by rw [dissipativeEdgeMap_snd_eq, dissipativeEdgeMap_snd_eq]))))
  have hM_fin : ∫⁻ y, (M y : ℝ≥0∞) ∂μ₀ ≠ ∞ :=
    ((lintegral_mono (g := fun _ ↦ (Fintype.card Sq : ℝ≥0∞)) fun y ↦
        Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_lt (by
      rw [lintegral_const]; dsimp [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_one, mul_one]; exact ENNReal.natCast_lt_top _)).ne
  have hdiff_zero : ∫⁻ y, ((M (circleRot α y) - M y : ℕ) : ℝ≥0∞) ∂μ₀ = 0 := by
    have hsum : ∫⁻ y, (M y : ℝ≥0∞) ∂μ₀ + ∫⁻ y, ((M (circleRot α y) - M y : ℕ) : ℝ≥0∞) ∂μ₀ =
        ∫⁻ y, (M (circleRot α y) : ℝ≥0∞) ∂μ₀ := by
      rw [← lintegral_add_left hMm']
      exact lintegral_congr_ae (hM_le.mono fun y hy ↦ by
        dsimp only [Pi.add_apply]; rw [← Nat.cast_add, Nat.add_sub_of_le hy])
    rw [(measurePreserving_circleRot α).lintegral_comp hMm'] at hsum
    exact (ENNReal.add_right_inj hM_fin).mp (hsum.trans (add_zero _).symm)
  have hM_rot : ∀ᵐ y ∂μ₀, M (circleRot α y) = M y := by
    have hdiff_m : Measurable (fun y ↦ ((M (circleRot α y) - M y : ℕ) : ℝ≥0∞)) :=
      (measurable_of_countable _).comp ((hMm.comp (measurable_circleRot α)).sub hMm)
    have h0 := (lintegral_eq_zero_iff hdiff_m).mp hdiff_zero
    filter_upwards [hM_le, h0] with y hle hsub
    have : M (circleRot α y) - M y = 0 := Nat.cast_eq_zero.mp hsub
    omega
  obtain ⟨m, _, hm_pos⟩ : ∃ m ∈ Finset.range (Fintype.card Sq + 1), μ₀ { y | M y = m } ≠ 0 := by
    by_contra! hall
    have hle := (measure_mono (fun y _ ↦ mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_filter_le _ _))) rfl : (univ : Set ℝ) ⊆ _)).trans_eq
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hall)
    dsimp [μ₀] at hle; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one] at hle; exact one_ne_zero (le_antisymm hle zero_le)
  have hMm_ae : ∀ᵐ y ∂μ₀, M y = m :=
    ae_iff.mpr ((ergodic_circleRot hα0 hα).measure_self_or_compl_eq_zero
      (hMm (measurableSet_singleton m)).nullMeasurableSet
      (hM_rot.mono fun y hy ↦ by change (M (circleRot α y) = m) ↔ (M y = m); rw [hy])
      |>.resolve_left hm_pos)
  have hvol_sky : (Measure.count.prod volume) (infSkyscraper P α) = (m : ℝ≥0∞) := by
    rw [count_prod_eq_restrict_Ico hsky_m (infSkyscraper_subset_Ico P α), ← Measure.prod_swap,
      Measure.map_apply measurable_swap hsky_m,
      Measure.prod_apply (hsky_m.preimage measurable_swap)]
    simp_rw [show ∀ y : ℝ, Measure.count (Prod.mk y ⁻¹' (Prod.swap ⁻¹' infSkyscraper P α)) =
        (M y : ℝ≥0∞) from fun y ↦ by
      rw [show Prod.mk y ⁻¹' (Prod.swap ⁻¹' infSkyscraper P α) =
          (Finset.univ.filter fun c : Sq ↦ (c, y) ∈ infSkyscraper P α : Set Sq) from by
            ext c; simp only [mem_preimage, Prod.swap_prod_mk, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_univ, true_and],
        Measure.count_apply_finset' (Finset.measurableSet _)]]
    rw [lintegral_congr_ae (hMm_ae.mono fun y hy ↦ by rw [hy]), lintegral_const]
    dsimp [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      mul_one]
  have hmk : m = k := by
    exact_mod_cast (show (m : ℝ≥0∞) = (k : ℝ≥0∞) by
      rw [← hvol_sky, ← phaseMeasure_backwardStep_preimage P hα0.le hsky_m
        (infSkyscraper_subset_Ico P α),
        show { p : P.SystemDomain | origamiBackwardStep P.origami α p.1 ∈ infSkyscraper P α } =
          flowCoord P α ⁻¹' (infSkyscraper P α ×ˢ univ) from by ext p; simp [flowCoord_def],
        ← infStrip_eq_preimage_infSkyscraper P hα0 hα hne,
        ← measure_congr (show P.recurrentSet α =ᵐ[P.phaseMeasure] infStrip P α from by
          rw [infStrip_def, infEdgeA_def]; exact (thm4 P hα0 hα hne).1), hk_rec])
  exact (hmk ▸ hMm_ae).mono fun y hy ↦ by
    rw [show { c : Sq | (c, y) ∈ infSkyscraper P α } =
        ((Finset.univ.filter fun c : Sq ↦ (c, y) ∈ infSkyscraper P α : Finset Sq) : Set Sq) from by
      ext c; simp, Set.ncard_coe_finset]
    exact hy

private def lexEquiv {k p : ℕ} (hp1 : 1 ≤ p) : Fin k × Fin p ≃ Fin (k * p) where
  toFun q := ⟨q.1.1 * p + q.2.1, by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt q.1.2); rw [Nat.succ_mul] at this
    have := q.2.2; omega⟩
  invFun i := (⟨i.1 / p, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩,
    ⟨i.1 % p, Nat.mod_lt _ hp1⟩)
  left_inv q := by
    ext <;> dsimp
    · rw [mul_comm q.1.1 p, Nat.mul_add_div hp1, Nat.div_eq_of_lt q.2.2, add_zero]
    · rw [mul_comm q.1.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2]
  right_inv i := Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])

private lemma exists_iet_of_sheet_partition {k p : ℕ} (hk1 : 1 ≤ k) (hp1 : 1 ≤ p)
    {α : ℝ} (γ : Fin (p + 1) ↪o ℝ) (hγ0 : γ 0 = 0) (hγp : γ (Fin.last p) = 1)
    (δ : Fin p → ℝ) (hJ : ∀ j : Fin p, Ico (γ j.castSucc + δ j) (γ j.succ + δ j) ⊆ Ico 0 1)
    (hrot : ∀ j : Fin p, ∀ u ∈ Ico (γ j.castSucc) (γ j.succ), circleRot α u = u + δ j)
    (π : Fin p → Equiv.Perm (Fin k)) :
    ∃ T : Dynamics.IntervalExchange (k * p),
      T.totalLength = (k : ℝ) ∧
      (∀ (r : Fin k) (j : Fin p), T.length (lexEquiv hp1 (r, j)) = γ j.succ - γ j.castSucc) ∧
      (∀ (r : Fin k) (j : Fin p),
        T.partEndpoint (lexEquiv hp1 (r, j)).castSucc = (r.1 : ℝ) + γ j.castSucc) ∧
      (∀ (r : Fin k) (j : Fin p) {u : ℝ}, u ∈ Ico (γ j.castSucc) (γ j.succ) →
        T ((r.1 : ℝ) + u) = ((π j r : ℕ) : ℝ) + (u + δ j)) ∧
      (∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α)) := by
  classical
  let d := k * p; let lex := lexEquiv (k := k) hp1
  let len (i : Fin d) : ℝ := γ (lex.symm i).2.succ - γ (lex.symm i).2.castSucc
  have hlen_pos (i : Fin d) : 0 < len i :=
    sub_pos.mpr (γ.strictMono (lex.symm i).2.castSucc_lt_succ)
  have hγ_sub (j : Fin p) : Ico (γ j.castSucc) (γ j.succ) ⊆ Ico 0 1 := fun _ hx ↦
    ⟨(hγ0 ▸ γ.strictMono.monotone (Fin.zero_le j.castSucc)).trans hx.1,
     hx.2.trans_le (hγp ▸ γ.strictMono.monotone (Fin.le_last j.succ))⟩
  have hsum_γ : ∑ j : Fin p, (γ j.succ - γ j.castSucc) = 1 := by
    rw [sum_sub_telescope, hγp, hγ0, sub_zero]
  have hsum_len : ∑ i : Fin d, len i = (k : ℝ) := by
    rw [← Equiv.sum_comp lex len, Fintype.sum_prod_type]; simp [len, hsum_γ]
  let L_end (i : Fin d) : ℝ :=
    ((π (lex.symm i).2 (lex.symm i).1 : ℕ) : ℝ) + (γ (lex.symm i).2.castSucc + δ (lex.symm i).2)
  let R_end (i : Fin d) : ℝ := L_end i + len i
  have hR_end (i : Fin d) : R_end i =
      ((π (lex.symm i).2 (lex.symm i).1 : ℕ) : ℝ) + (γ (lex.symm i).2.succ + δ (lex.symm i).2) := by
    dsimp [R_end, L_end, len]; ring
  have hK_sub (i : Fin d) : Ico (L_end i) (R_end i) ⊆ Ico 0 (k : ℝ) := fun x hx ↦ by
    let r' := (π (lex.symm i).2 (lex.symm i).1 : ℕ)
    have hmem_J : x - (r' : ℝ) ∈ Ico (γ (lex.symm i).2.castSucc + δ (lex.symm i).2)
        (γ (lex.symm i).2.succ + δ (lex.symm i).2) :=
      ⟨by dsimp [L_end, r'] at hx ⊢; linarith [hx.1],
       by rw [hR_end] at hx; dsimp [r'] at hx ⊢; linarith [hx.2]⟩
    have h1 := hJ (lex.symm i).2 hmem_J
    have hlt : ((r' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (π _ _).isLt
    push_cast at hlt
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) r', h1.1], by linarith [h1.2]⟩
  have hK_disj : (univ : Set (Fin d)).PairwiseDisjoint (fun i ↦ Ico (L_end i) (R_end i)) := by
    intro i₁ _ i₂ _ hne; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    rw [hR_end] at hx₁ hx₂
    let r₁ := (lex.symm i₁).1; let j₁ := (lex.symm i₁).2
    let r₂ := (lex.symm i₂).1; let j₂ := (lex.symm i₂).2
    have hv₁ : x - ((π j₁ r₁ : ℕ) : ℝ) ∈ Ico (γ j₁.castSucc + δ j₁) (γ j₁.succ + δ j₁) :=
      ⟨by dsimp [L_end, r₁, j₁] at hx₁ ⊢; linarith [hx₁.1], by linarith [hx₁.2]⟩
    have hv₂ : x - ((π j₂ r₂ : ℕ) : ℝ) ∈ Ico (γ j₂.castSucc + δ j₂) (γ j₂.succ + δ j₂) :=
      ⟨by dsimp [L_end, r₂, j₂] at hx₂ ⊢; linarith [hx₂.1], by linarith [hx₂.2]⟩
    have hfl₁ : ⌊x⌋ = ((π j₁ r₁ : ℕ) : ℤ) := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [(hJ j₁ hv₁).1], by push_cast; linarith [(hJ j₁ hv₁).2]⟩
    have hfl₂ : ⌊x⌋ = ((π j₂ r₂ : ℕ) : ℤ) := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [(hJ j₂ hv₂).1], by push_cast; linarith [(hJ j₂ hv₂).2]⟩
    have hr'_eq : π j₁ r₁ = π j₂ r₂ := Fin.ext (by exact_mod_cast hfl₁.symm.trans hfl₂)
    have hu_eq : x - ((π j₁ r₁ : ℕ) : ℝ) - δ j₁ = x - ((π j₂ r₂ : ℕ) : ℝ) - δ j₂ :=
      circleRot_injOn_Ico α (hγ_sub j₁ ⟨by linarith [hv₁.1], by linarith [hv₁.2]⟩)
        (hγ_sub j₂ ⟨by linarith [hv₂.1], by linarith [hv₂.2]⟩) (by
          rw [hrot j₁ _ ⟨by linarith [hv₁.1], by linarith [hv₁.2]⟩, sub_add_cancel,
            hrot j₂ _ ⟨by linarith [hv₂.1], by linarith [hv₂.2]⟩, sub_add_cancel, hr'_eq])
    have hj_eq : j₁ = j₂ := by_contra fun hnj ↦ by
      rcases lt_or_gt_of_ne hnj with h | h <;>
        linarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2, hu_eq,
          γ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
    exact hne (lex.symm.injective (Prod.ext ((π j₁).injective (by rwa [← hj_eq] at hr'_eq)) hj_eq))
  have hL_inj : Function.Injective L_end := fun i₁ i₂ h ↦ by_contra fun hne ↦
    disjoint_left.mp (hK_disj (mem_univ i₁) (mem_univ i₂) hne)
      ⟨le_rfl, by dsimp [R_end]; linarith [hlen_pos i₁]⟩
      ⟨h.symm.le, by dsimp [R_end]; linarith [hlen_pos i₂]⟩
  have hfilt_ss {a b : Fin d} (hab : L_end a < L_end b) :
      (Finset.univ.filter fun j : Fin d ↦ L_end j < L_end a) ⊂
        (Finset.univ.filter fun j : Fin d ↦ L_end j < L_end b) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hab⟩,
       fun heq ↦ by
         have ha : a ∈ Finset.univ.filter fun j : Fin d ↦ L_end j < L_end a :=
           heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
         exact (Finset.mem_filter.mp ha).2.false⟩
  let rankL (i : Fin d) : Fin d := ⟨(Finset.univ.filter fun j : Fin d ↦ L_end j < L_end i).card,
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦
      (Finset.mem_filter.mp (heq ▸ Finset.mem_univ i)).2.false⟩)).trans_eq (by simp)⟩
  have hrankL_lt (i₁ i₂ : Fin d) : rankL i₁ < rankL i₂ ↔ L_end i₁ < L_end i₂ :=
    ⟨fun hlt ↦ by_contra fun hge ↦ (eq_or_lt_of_le (not_lt.mp hge)).elim
        (fun heq ↦ hlt.ne (congrArg rankL (hL_inj heq.symm)))
        (fun hgt ↦ (Finset.card_lt_card (hfilt_ss hgt)).not_gt (Fin.lt_def.mp hlt)),
     fun hlt ↦ Fin.lt_def.mpr (Finset.card_lt_card (hfilt_ss hlt))⟩
  let perm : Equiv.Perm (Fin d) := Equiv.ofBijective rankL
    (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ by_contra fun hne ↦
      (lt_or_gt_of_ne (fun hL ↦ hne (hL_inj hL))).elim
        (fun hlt ↦ ((hrankL_lt i₁ i₂).mpr hlt).ne h)
        (fun hgt ↦ ((hrankL_lt i₂ i₁).mpr hgt).ne h.symm))
  let T : Dynamics.IntervalExchange d := ⟨Nat.mul_pos hk1 hp1, len, hlen_pos, perm⟩
  have hT_ep_ind : ∀ m : ℕ, ∀ hm : m ≤ d,
      T.partEndpoint ⟨m, Nat.lt_succ_of_le hm⟩ =
        ((m / p : ℕ) : ℝ) + γ ⟨m % p, Nat.lt_succ_of_lt (Nat.mod_lt m hp1)⟩ := by
    intro m; induction m with
    | zero => intro _; simp [hγ0]
    | succ m ih =>
      intro hm; have hmlt : m < d := Nat.lt_of_succ_le hm
      rw [show T.partEndpoint ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          T.partEndpoint ⟨m, Nat.lt_succ_of_le hmlt.le⟩ + len ⟨m, hmlt⟩ from
        T.partEndpoint_succ ⟨m, hmlt⟩, ih hmlt.le,
        show len ⟨m, hmlt⟩ =
            γ ⟨m % p + 1, Nat.succ_lt_succ (Nat.mod_lt m hp1)⟩ -
              γ ⟨m % p, Nat.lt_succ_of_lt (Nat.mod_lt m hp1)⟩ from rfl]
      by_cases hmod : m % p + 1 < p
      · have hdiv : (m + 1) / p = m / p := by
          conv_lhs => rw [← Nat.div_add_mod m p]
          rw [add_assoc, Nat.mul_add_div hp1, Nat.div_eq_of_lt hmod, add_zero]
        have hrem : (m + 1) % p = m % p + 1 := by
          conv_lhs => rw [← Nat.div_add_mod m p]
          rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        rw [hdiv, show (⟨(m + 1) % p, Nat.lt_succ_of_lt (Nat.mod_lt _ hp1)⟩ : Fin (p + 1)) =
          ⟨m % p + 1, Nat.succ_lt_succ (Nat.mod_lt m hp1)⟩ from Fin.ext hrem]
        ring
      · have hrem0 : m % p + 1 = p := by have := Nat.mod_lt m hp1; omega
        have hmul : m + 1 = p * (m / p + 1) := by
          have := Nat.div_add_mod m p; rw [mul_add, mul_one]; omega
        have hdiv : (m + 1) / p = m / p + 1 := by rw [hmul, Nat.mul_div_right _ hp1]
        have hrem : (m + 1) % p = 0 := by rw [hmul, Nat.mul_mod_right]
        rw [show (⟨m % p + 1, Nat.succ_lt_succ (Nat.mod_lt m hp1)⟩ : Fin (p + 1)) =
            Fin.last p from Fin.ext hrem0, hγp, hdiv,
          show (⟨(m + 1) % p, Nat.lt_succ_of_lt (Nat.mod_lt _ hp1)⟩ : Fin (p + 1)) =
            0 from Fin.ext hrem, hγ0]
        push_cast; ring
  have hT_ep (r : Fin k) (j : Fin p) :
      T.partEndpoint (lex (r, j)).castSucc = (r.1 : ℝ) + γ j.castSucc := by
    have h1 : (lex (r, j)).1 / p = r.1 := by
      dsimp [lex, lexEquiv]
      rw [mul_comm r.1 p, Nat.mul_add_div hp1, Nat.div_eq_of_lt j.2, add_zero]
    have h2 : (lex (r, j)).1 % p = j.1 := by
      dsimp [lex, lexEquiv]
      rw [mul_comm r.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have h := hT_ep_ind (lex (r, j)).1 (lex (r, j)).2.le
    rw [h1, show (⟨(lex (r, j)).1 % p, Nat.lt_succ_of_lt (Nat.mod_lt _ hp1)⟩ : Fin (p + 1)) =
      j.castSucc from Fin.ext h2] at h
    exact h
  have hT_target (i : Fin d) : T.partEndpoint i.castSucc + T.translation i = L_end i := by
    rw [T.partEndpoint_add_translation]
    let K_all := ⋃ j : Fin d, Ico (L_end j) (R_end j)
    let K_lt := ⋃ j ∈ Finset.univ.filter (fun j : Fin d ↦ L_end j < L_end i),
      Ico (L_end j) (R_end j)
    have hvol_all : volume K_all = volume (Ico (0 : ℝ) (k : ℝ)) := by
      rw [measure_iUnion (fun a b hab ↦ hK_disj (mem_univ a) (mem_univ b) hab)
        (fun _ ↦ measurableSet_Ico),
        tsum_fintype, Real.volume_Ico, sub_zero]
      simp_rw [Real.volume_Ico, show ∀ j : Fin d, R_end j - L_end j =
        len j from fun j ↦ by dsimp [R_end]; ring]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hlen_pos j).le), hsum_len]
    have hdiff_all0 : volume (Ico (0 : ℝ) (k : ℝ) \ K_all) = 0 := by
      have hm_all : MeasurableSet K_all := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
      have hsp := measure_inter_add_sdiff (μ := volume) (Ico (0 : ℝ) (k : ℝ)) hm_all
      rw [inter_eq_right.mpr (iUnion_subset hK_sub), hvol_all] at hsp
      exact (ENNReal.add_right_inj (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mp
        (hsp.trans (add_zero _).symm)
    have hK_lt_sub : K_lt ⊆ Ico 0 (L_end i) := iUnion₂_subset fun j hj x hx ↦ by
      have hlt := (Finset.mem_filter.mp hj).2
      have hRle : R_end j ≤ L_end i := le_of_not_gt fun hgt ↦
        disjoint_left.mp (hK_disj (mem_univ j) (mem_univ i) (fun h ↦ hlt.ne (congrArg L_end h)))
          ⟨hlt.le, hgt⟩ ⟨le_rfl, by dsimp [R_end]; linarith [hlen_pos i]⟩
      exact ⟨(hK_sub j hx).1, hx.2.trans_le hRle⟩
    have hdiff_lt0 : volume (Ico 0 (L_end i) \ K_lt) = 0 :=
      measure_mono_null (t := Ico (0 : ℝ) (k : ℝ) \ K_all) (fun x ⟨hx, hnot⟩ ↦
        ⟨⟨hx.1, hx.2.trans (hK_sub i ⟨le_rfl, by dsimp [R_end]; linarith [hlen_pos i]⟩).2⟩,
         fun hK ↦ let ⟨j, hj⟩ := mem_iUnion.mp hK
           hnot (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
             lt_of_le_of_lt hj.1 hx.2⟩) hj)⟩)
        hdiff_all0
    have hvol_lt : volume K_lt = volume (Ico 0 (L_end i)) := by
      have hm_lt : MeasurableSet K_lt :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
      have hsp := measure_inter_add_sdiff (μ := volume) (Ico 0 (L_end i)) hm_lt
      rwa [inter_eq_right.mpr hK_lt_sub, hdiff_lt0, add_zero] at hsp
    rw [measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hK_disj (mem_univ j₁) (mem_univ j₂) hne)
      (fun _ _ ↦ measurableSet_Ico), Real.volume_Ico, sub_zero] at hvol_lt
    simp_rw [Real.volume_Ico, show ∀ j : Fin d, R_end j - L_end j =
      len j from fun j ↦ by dsimp [R_end]; ring] at hvol_lt
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hlen_pos j).le)] at hvol_lt
    have hsum_eq := (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun j _ ↦ (hlen_pos j).le)
      (hK_sub i ⟨le_rfl, by dsimp [R_end]; linarith [hlen_pos i]⟩).1).mp hvol_lt
    rw [← hsum_eq]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hrankL_lt j i
  have hT_apply (r : Fin k) (j : Fin p) {u : ℝ} (hu : u ∈ Ico (γ j.castSucc) (γ j.succ)) :
      T ((r.1 : ℝ) + u) = ((π j r : ℕ) : ℝ) + (u + δ j) := by
    have hsub : (r.1 : ℝ) + u ∈ T.subinterval (lex (r, j)) := by
      rw [T.mem_subinterval_iff, T.partEndpoint_succ, hT_ep r j]
      exact ⟨by linarith [hu.1], by dsimp [T, len]; rw [Equiv.symm_apply_apply]; linarith [hu.2]⟩
    rw [T.apply_of_mem_subinterval hsub]
    have h1 := hT_target (lex (r, j)); rw [hT_ep r j] at h1
    dsimp [L_end] at h1; rw [Equiv.symm_apply_apply] at h1; linarith
  refine ⟨T, hsum_len, fun r j ↦ by dsimp [T, len]; rw [Equiv.symm_apply_apply], hT_ep, hT_apply,
    fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
  let r := (lex.symm i).1; let j := (lex.symm i).2
  have hxi' : x ∈ T.subinterval (lex (r, j)) := by simpa [r, j] using hxi
  rw [T.mem_subinterval_iff, T.partEndpoint_succ, hT_ep r j] at hxi'
  let u := x - (r.1 : ℝ)
  have hu : u ∈ Ico (γ j.castSucc) (γ j.succ) :=
    ⟨by dsimp [u]; linarith [hxi'.1],
     by dsimp [u, T, len] at hxi' ⊢; rw [Equiv.symm_apply_apply] at hxi'; linarith [hxi'.2]⟩
  rw [show x = (r.1 : ℝ) + u by dsimp [u]; ring, hT_apply r j hu,
    add_comm ((π j r : ℕ) : ℝ), ← Int.cast_natCast (π j r : ℕ), Int.fract_add_intCast,
    ← hrot j u hu, circleRot_def, Int.fract_fract, add_assoc, add_comm (r.1 : ℝ),
    ← Int.cast_natCast r.1, Int.fract_add_intCast]

private lemma measurePreserving_shift_restrict {Sq : Type*} [Countable Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (t : ℝ) {S : Set (Sq × ℝ)} (hSm : MeasurableSet S)
    (hS : S ⊆ univ ×ˢ Ico 0 1) :
    let shF : Sq × ℝ → Sq × ℝ := fun q ↦ (q.1, Int.fract (q.2 + t))
    let shB : Sq × ℝ → Sq × ℝ := fun q ↦ (q.1, Int.fract (q.2 - t))
    let S' : Set (Sq × ℝ) := (univ ×ˢ Ico (0 : ℝ) 1) ∩ shB ⁻¹' S
    MeasurePreserving shF ((Measure.count.prod volume).restrict S)
        ((Measure.count.prod volume).restrict S') ∧
      MeasurePreserving shB ((Measure.count.prod volume).restrict S')
        ((Measure.count.prod volume).restrict S) := by
  intro shF shB S'
  have hshF_m : Measurable shF :=
    measurable_fst.prodMk (measurable_fract.comp (measurable_snd.add_const t))
  have hshB_m : Measurable shB :=
    measurable_fst.prodMk (measurable_fract.comp (measurable_snd.sub_const t))
  have hS'm : MeasurableSet S' :=
    (MeasurableSet.univ.prod measurableSet_Ico).inter (hSm.preimage hshB_m)
  have hμ_null : (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))
      (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = 0 := by
    rw [show (univ ×ˢ Ico (0 : ℝ) 1 : Set (Sq × ℝ))ᶜ = univ ×ˢ (Ico (0 : ℝ) 1)ᶜ from by
        ext ⟨_, _⟩; simp, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hmpF0 : MeasurePreserving shF (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) :=
    (MeasurePreserving.id Measure.count).prod (measurePreserving_fract_add t)
  have hmpB0 : MeasurePreserving shB (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))
      (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) :=
    (MeasurePreserving.id Measure.count).prod
      (by simpa [sub_eq_add_neg] using measurePreserving_fract_add (-t))
  refine ⟨⟨hshF_m, Measure.ext fun A hAm ↦ ?_⟩, ⟨hshB_m, Measure.ext fun A hAm ↦ ?_⟩⟩
  · rw [Measure.map_apply hshF_m hAm, Measure.restrict_apply (hshF_m hAm),
      Measure.restrict_apply hAm,
      count_prod_eq_restrict_Ico ((hshF_m hAm).inter hSm) (inter_subset_right.trans hS),
      count_prod_eq_restrict_Ico (hAm.inter hS'm) (inter_subset_right.trans inter_subset_left),
      ← hmpF0.measure_preimage (hAm.inter hS'm).nullMeasurableSet]
    refine measure_congr (measure_symmDiff_eq_zero_iff.mp
      (measure_mono_null (t := (univ ×ˢ Ico 0 1)ᶜ) (fun q hq hqI ↦ ?_) hμ_null))
    have hfb : shB (shF q) = q := Prod.ext rfl (by dsimp [shF, shB]; rw [sub_eq_add_neg,
      fract_add_fract_eq, add_neg_cancel_right, Int.fract_eq_self.mpr hqI.2])
    have hiff : q ∈ shF ⁻¹' A ∩ S ↔ q ∈ shF ⁻¹' (A ∩ S') := by
      simp only [mem_inter_iff, mem_preimage, S', mem_prod, mem_univ, true_and, hfb]
      exact ⟨fun ⟨hA, hqS⟩ ↦ ⟨hA, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hqS⟩, fun ⟨hA, _,
        hqS⟩ ↦ ⟨hA, hqS⟩⟩
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h2 (hiff.mp h1), h2 (hiff.mpr h1)]
  · rw [Measure.map_apply hshB_m hAm, Measure.restrict_apply (hshB_m hAm),
      Measure.restrict_apply hAm,
      count_prod_eq_restrict_Ico ((hshB_m hAm).inter hS'm)
        (inter_subset_right.trans inter_subset_left),
      count_prod_eq_restrict_Ico (hAm.inter hSm) (inter_subset_right.trans hS),
      ← hmpB0.measure_preimage (hAm.inter hSm).nullMeasurableSet]
    refine measure_congr (measure_symmDiff_eq_zero_iff.mp
      (measure_mono_null (t := (univ ×ˢ Ico 0 1)ᶜ) (fun q hq hqI ↦ ?_) hμ_null))
    have hiff : q ∈ shB ⁻¹' A ∩ S' ↔ q ∈ shB ⁻¹' (A ∩ S) := by
      simp only [mem_inter_iff, mem_preimage, S', mem_prod, mem_univ, true_and, hqI.2]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h2 (hiff.mp h1), h2 (hiff.mpr h1)]

private lemma sheet_chart_measurePreserving {Sq : Type*} [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] [LinearOrder Sq] (c₀ : Sq) {k p : ℕ} (hp1 : 1 ≤ p)
    (γ : Fin (p + 1) ↪o ℝ) (A : Fin p → Finset Sq) (hA : ∀ j, (A j).card = k)
    (T : Dynamics.IntervalExchange (k * p))
    (hT_ep : ∀ (r : Fin k) (j : Fin p),
      T.partEndpoint (lexEquiv hp1 (r, j)).castSucc = (r.1 : ℝ) + γ j.castSucc)
    (hT_len : ∀ (r : Fin k) (j : Fin p),
      T.length (lexEquiv hp1 (r, j)) = γ j.succ - γ j.castSucc) :
    let ord (j : Fin p) : Fin k ↪o Sq := (A j).orderEmbOfFin (hA j)
    let U : Set (Sq × ℝ) := ⋃ j : Fin p, (A j : Set Sq) ×ˢ Ico (γ j.castSucc) (γ j.succ)
    ∃ (Φ₀ : Sq × ℝ → ℝ) (Φ₀_inv : ℝ → Sq × ℝ),
      (∀ (j : Fin p) (r : Fin k) {u : ℝ}, u ∈ Ico (γ j.castSucc) (γ j.succ) →
        Φ₀ (ord j r, u) = (r.1 : ℝ) + u) ∧
      MeasurePreserving Φ₀ ((Measure.count.prod volume).restrict U) (volume.restrict T.domain) ∧
      MeasurePreserving Φ₀_inv (volume.restrict T.domain) ((Measure.count.prod volume).restrict U) ∧
      (∀ q ∈ U, Φ₀_inv (Φ₀ q) = q) ∧ (∀ x ∈ T.domain, Φ₀ (Φ₀_inv x) = x) ∧
      (∀ x ∈ T.domain, Φ₀_inv x ∈ U) := by
  classical
  intro ord U
  let d := k * p; let lex := lexEquiv (k := k) hp1
  let U_piece (i : Fin d) : Set (Sq × ℝ) :=
    {ord (lex.symm i).2 (lex.symm i).1} ×ˢ Ico (γ (lex.symm i).2.castSucc) (γ (lex.symm i).2.succ)
  have hU_eq : U = ⋃ i : Fin d, U_piece i := by
    ext ⟨c, u⟩; simp only [U, U_piece, mem_iUnion, mem_prod, Finset.mem_coe, mem_singleton_iff]
    refine ⟨fun ⟨j, hcA, hu⟩ ↦ ?_, fun ⟨i, hc, hu⟩ ↦ ⟨(lex.symm i).2, hc ▸
      Finset.orderEmbOfFin_mem (A _) (hA _) _, hu⟩⟩
    have hm : c ∈ (A j : Set Sq) := hcA
    rw [← Finset.range_orderEmbOfFin (A j) (hA j)] at hm; obtain ⟨r, rfl⟩ := hm
    exact ⟨lex (r, j), by simp [ord, hu]⟩
  have hU_disj : (univ : Set (Fin d)).PairwiseDisjoint U_piece := fun i₁ _ i₂ _ hne ↦ by
    rw [Function.onFun, disjoint_left]; rintro ⟨c, u⟩ ⟨hc₁, hu₁⟩ ⟨hc₂, hu₂⟩
    have hj : (lex.symm i₁).2 = (lex.symm i₂).2 := by_contra fun hnj ↦ by
      rcases lt_or_gt_of_ne hnj with h | h <;>
        linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2,
          γ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)]
    have hr : (lex.symm i₁).1 = (lex.symm i₂).1 := (ord _).injective (by
      rw [← mem_singleton_iff.mp hc₁, hj]; exact mem_singleton_iff.mp hc₂)
    exact hne (lex.symm.injective (Prod.ext hr hj))
  have hU_m (i : Fin d) : MeasurableSet (U_piece i) :=
    (measurableSet_singleton _).prod measurableSet_Ico
  have hsub_eq (i : Fin d) : T.subinterval i =
      Ico (((lex.symm i).1.1 : ℝ) + γ (lex.symm i).2.castSucc)
          (((lex.symm i).1.1 : ℝ) + γ (lex.symm i).2.succ) := by
    have hi : i = lex (lex.symm i) := (lex.apply_symm_apply i).symm
    conv_lhs => rw [hi]
    rw [T.subinterval_def, T.partEndpoint_succ, hT_ep, hT_len]; ring_nf
  let Φ₀ (q : Sq × ℝ) : ℝ :=
    ∑ i : Fin d, (U_piece i).indicator (fun p ↦ ((lex.symm i).1.1 : ℝ) + p.2) q
  have hΦ₀_apply {i : Fin d} {q : Sq × ℝ} (hq : q ∈ U_piece i) :
      Φ₀ q = ((lex.symm i).1.1 : ℝ) + q.2 := by
    dsimp only [Φ₀]; rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hq]
    · exact fun j _ hji ↦ indicator_of_notMem (fun hqj ↦ hji (by_contra fun hne ↦
        disjoint_left.mp (hU_disj (mem_univ j) (mem_univ i) hne) hqj hq)) _
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have hΦ₀_m : Measurable Φ₀ := Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.add measurable_snd).indicator (hU_m i)
  let Φ₀_inv (x : ℝ) : Sq × ℝ :=
    if h : ∃ i : Fin d, x ∈ T.subinterval i then
      (ord (lex.symm h.choose).2 (lex.symm h.choose).1, x - ((lex.symm h.choose).1.1 : ℝ))
    else (c₀, 0)
  have hΦ₀_inv_apply {i : Fin d} {x : ℝ} (hx : x ∈ T.subinterval i) :
      Φ₀_inv x = (ord (lex.symm i).2 (lex.symm i).1, x - ((lex.symm i).1.1 : ℝ)) := by
    have hex : ∃ j : Fin d, x ∈ T.subinterval j := ⟨i, hx⟩
    dsimp [Φ₀_inv]; rw [dite_eq_left hex, T.subinterval_eq_of_mem hex.choose_spec hx]
  have hΦ₀_inv_m : Measurable Φ₀_inv := fun A hAm ↦ by
    rw [show Φ₀_inv ⁻¹' A = (⋃ i : Fin d, T.subinterval i ∩
          (fun x : ℝ ↦ (ord (lex.symm i).2 (lex.symm i).1, x - ((lex.symm i).1.1 : ℝ))) ⁻¹' A) ∪
        ((T.domain)ᶜ ∩ if (c₀, (0 : ℝ)) ∈ A then univ else ∅) from by
      ext x; simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      by_cases hx : x ∈ T.domain
      · obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
        simp only [hx, not_true_eq_false, false_and, or_false, hΦ₀_inv_apply hxi]
        exact ⟨fun h ↦ ⟨i, hxi, h⟩,
          fun ⟨j, hxj, h⟩ ↦ by rwa [T.subinterval_eq_of_mem hxj hxi] at h⟩
      · have hno : ∀ i : Fin d, x ∉ T.subinterval i :=
          fun i hxi ↦ hx (T.subinterval_subset_domain i hxi)
        have hval : Φ₀_inv x = (c₀, 0) := by
          dsimp [Φ₀_inv]; rw [dite_eq_right (by push Not; exact hno)]
        rw [hval]; split_ifs with h0 <;> simp [hx, hno, h0]]
    exact (MeasurableSet.iUnion fun i ↦ (T.measurableSet_subinterval i).inter
      ((measurable_const.prodMk (measurable_id.sub_const _)) hAm)).union
      (T.measurableSet_domain.compl.inter (by split_ifs <;> simp))
  have hcount_sing (c : Sq) (E : Set ℝ) : (Measure.count.prod volume) ({c} ×ˢ E) = volume E := by
    rw [Measure.prod_prod, Measure.count_singleton, one_mul]
  refine ⟨Φ₀, Φ₀_inv, fun j r u hu ↦ ?_, ⟨hΦ₀_m, Measure.ext fun E hEm ↦ ?_⟩,
    ⟨hΦ₀_inv_m, Measure.ext fun A hAm ↦ ?_⟩, fun q hq ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hmem : (ord j r, u) ∈ U_piece (lex (r, j)) := by simp [U_piece, lex, hu]
    simpa [lex] using hΦ₀_apply hmem
  · rw [Measure.map_apply hΦ₀_m hEm, Measure.restrict_apply (hΦ₀_m hEm), Measure.restrict_apply hEm,
      hU_eq, inter_iUnion,
      measure_iUnion (fun i j hij ↦ (hU_disj (mem_univ i) (mem_univ j) hij).mono
        inter_subset_right inter_subset_right) (fun i ↦ (hΦ₀_m hEm).inter (hU_m i)), tsum_fintype,
      ← T.iUnion_subinterval_eq_domain, inter_iUnion, measure_iUnion (fun i j hij ↦
        (T.pairwiseDisjoint_subinterval (mem_univ i) (mem_univ j) hij).mono inter_subset_right
          inter_subset_right) (fun i ↦ hEm.inter (T.measurableSet_subinterval i)), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Φ₀ ⁻¹' E ∩ U_piece i = {ord (lex.symm i).2 (lex.symm i).1} ×ˢ
        ((· + ((lex.symm i).1.1 : ℝ)) ⁻¹' (E ∩ T.subinterval i)) from by
      ext ⟨c, u⟩; simp only [mem_inter_iff, mem_preimage, U_piece, mem_prod, mem_singleton_iff,
        hsub_eq i, mem_Ico]
      refine ⟨fun ⟨hE, hc, hu⟩ ↦ ⟨hc, ?_, by linarith [hu.1], by linarith [hu.2]⟩,
        fun ⟨hc, hE, h1, h2⟩ ↦ ⟨?_, hc, by linarith, by linarith⟩⟩
      · have hq : (c, u) ∈ U_piece i := ⟨mem_singleton_iff.mpr hc, hu⟩
        rw [add_comm, ← hΦ₀_apply hq]; exact hE
      · have hq : (c, u) ∈ U_piece i := ⟨mem_singleton_iff.mpr hc, by linarith, by linarith⟩
        rw [hΦ₀_apply hq, add_comm]; exact hE, hcount_sing, measure_preimage_add_right]
  · rw [Measure.map_apply hΦ₀_inv_m hAm, Measure.restrict_apply (hΦ₀_inv_m hAm),
      Measure.restrict_apply hAm,
      ← T.iUnion_subinterval_eq_domain, inter_iUnion, measure_iUnion (fun i j hij ↦
        (T.pairwiseDisjoint_subinterval (mem_univ i) (mem_univ j) hij).mono inter_subset_right
          inter_subset_right) (fun i ↦ (hΦ₀_inv_m hAm).inter (T.measurableSet_subinterval i)),
      tsum_fintype, hU_eq, inter_iUnion, measure_iUnion (fun i j hij ↦ (hU_disj (mem_univ i)
        (mem_univ j) hij).mono inter_subset_right inter_subset_right)
        (fun i ↦ hAm.inter (hU_m i)), tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show A ∩ U_piece i = {ord (lex.symm i).2 (lex.symm i).1} ×ˢ
        (Prod.mk (ord (lex.symm i).2 (lex.symm i).1) ⁻¹' A ∩
          Ico (γ (lex.symm i).2.castSucc) (γ (lex.symm i).2.succ)) from by
      ext ⟨c, u⟩; simp only [mem_inter_iff, U_piece, mem_prod, mem_singleton_iff, mem_preimage]
      exact ⟨fun ⟨hA, hc, hu⟩ ↦ ⟨hc, hc ▸ hA, hu⟩, fun ⟨hc, hA, hu⟩ ↦ ⟨hc.symm ▸ hA, hc, hu⟩⟩,
      hcount_sing, ← measure_preimage_add_right volume ((lex.symm i).1.1 : ℝ)]
    congr 1; ext u; simp only [preimage_inter, mem_inter_iff, mem_preimage, hsub_eq i, mem_Ico]
    refine ⟨fun ⟨hA, h1, h2⟩ ↦ ⟨?_, by linarith, by linarith⟩,
      fun ⟨hA, h1, h2⟩ ↦ ⟨?_, by linarith, by linarith⟩⟩
    · have hxi : u + ((lex.symm i).1.1 : ℝ) ∈ T.subinterval i := by
        rw [hsub_eq i]; exact ⟨h1, h2⟩
      rwa [hΦ₀_inv_apply hxi, add_sub_cancel_right] at hA
    · have hxi : u + ((lex.symm i).1.1 : ℝ) ∈ T.subinterval i := by
        rw [hsub_eq i]; exact ⟨by linarith, by linarith⟩
      rw [hΦ₀_inv_apply hxi, add_sub_cancel_right]; exact hA
  · rw [hU_eq, mem_iUnion] at hq; obtain ⟨i, hci, hui⟩ := hq
    have hx : Φ₀ q ∈ T.subinterval i := by
      rw [hΦ₀_apply ⟨hci, hui⟩, hsub_eq i]; exact ⟨by linarith [hui.1], by linarith [hui.2]⟩
    rw [hΦ₀_inv_apply hx, hΦ₀_apply ⟨hci, hui⟩, add_sub_cancel_left]
    exact Prod.ext (mem_singleton_iff.mp hci).symm rfl
  · obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
    have hxi' := hsub_eq i ▸ hxi
    rw [hΦ₀_inv_apply hxi]
    rw [hΦ₀_apply (i := i)
      (q := (ord (lex.symm i).2 (lex.symm i).1, x - ((lex.symm i).1.1 : ℝ)))
      ⟨rfl, by linarith [hxi'.1], by linarith [hxi'.2]⟩]; ring
  · obtain ⟨i, hxi⟩ := T.exists_mem_subinterval_of_mem_domain hx
    have hxi' := hsub_eq i ▸ hxi
    rw [hU_eq]; exact mem_iUnion.mpr ⟨i, by rw [hΦ₀_inv_apply hxi]; exact ⟨rfl,
      by linarith [hxi'.1],
      by linarith [hxi'.2]⟩⟩

private lemma subset_or_disjoint_of_disjoint_frontier {I E : Set ℝ}
    (hI : IsPreconnected I) (hdisj : Disjoint I (frontier E)) :
    I ⊆ E ∨ Disjoint I E := by
  have hsub : I ⊆ interior E ∪ (closure E)ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure E
    · exact Or.inl (by_contra fun hint ↦ disjoint_left.mp hdisj hx ⟨hcl, hint⟩)
    · exact Or.inr hcl
  by_cases hne : (I ∩ interior E).Nonempty
  · exact Or.inl ((hI.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun x h1 h2 ↦ h2 (subset_closure (interior_subset h1))) hsub hne).trans
      interior_subset)
  · refine Or.inr (disjoint_left.mpr fun x hxI hxE ↦ ?_)
    rcases hsub hxI with hxint | hxncl
    · exact hne ⟨x, hxI, hxint⟩
    · exact hxncl (subset_closure hxE)

/-- Genuine construction and conjugacy of the induced interval exchange transformation `T` on
`[0, k)` and its `Q`-magnification `T_Q` on `[0, Q * k)` directly from `(P, Q)` under the
rational-barrier-endpoint hypothesis of Theorem 5 (`paper-ids-bcy.tex:3082–3093`). -/
theorem exists_conjugated_magnified_iet {Sq : Type*} [Fintype Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) (Q : ℕ) (hQ1 : 1 ≤ Q)
    (hQ_bar : ∀ y ∈ frontier P.barrierSet, ∃ r : ℤ, y = (r : ℝ) / (Q : ℝ))
    {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) :
    ∃ (k d ℓ₀ : ℕ) (T T_Q : Dynamics.IntervalExchange d) (Φ : Sq × ℝ → ℝ) (Φ_inv : ℝ → Sq × ℝ),
      1 ≤ k ∧ k < Fintype.card Sq ∧ P.phaseMeasure (P.recurrentSet α) = (k : ℝ≥0∞) ∧
      T.totalLength = (k : ℝ) ∧ T_Q.totalLength = ((Q * k : ℕ) : ℝ) ∧
      (∀ x ∈ T.domain, T_Q ((Q : ℝ) * x) = (Q : ℝ) * T x) ∧
      (∀ x ∈ T.domain, Int.fract (T x) = Int.fract (x + α)) ∧
      (∀ z ∈ T_Q.discontinuities, Int.fract z ∈ critPts ((Q : ℝ) * α) ℓ₀) ∧
      (∀ u ∈ T_Q.domain, Int.fract (T_Q u) = Int.fract (u + (Q : ℝ) * α)) ∧
      MeasurePreserving Φ ((Measure.count.prod volume).restrict (infSkyscraper P α))
        (volume.restrict T.domain) ∧
      MeasurePreserving Φ_inv (volume.restrict T.domain)
        ((Measure.count.prod volume).restrict (infSkyscraper P α)) ∧
      (∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)),
        Φ (P.dissipativeEdgeMap α q) = T (Φ q)) ∧
      (∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)), Φ_inv (Φ q) = q) ∧
      (∀ᵐ x ∂(volume.restrict T.domain), Φ (Φ_inv x) = x) := by
  classical
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  obtain ⟨_, _, ⟨N, hstab⟩, _⟩ := thm7 P hα0 hα hne
  obtain ⟨k, hk1, hk_lt, hk_rec⟩ := recurrentSet_phaseMeasure_card_bounds P hα0 hα hne
  obtain ⟨N₀, M, hN₀, hret_bd, hfib, hgrid⟩ :=
    finiteSkyscraper_fibers_and_grid P hQ_bar hα0 hα hne N
  let S_N := finiteSkyscraper P α N N₀
  have hSN_ae := finiteSkyscraper_ae_eq_infSkyscraper P hα0 hα hne hstab hret_bd
  let L : ℕ := N₀; let ℓ₀ : ℕ := M + L
  let shiftFwd : Sq × ℝ → Sq × ℝ := fun q ↦ (q.1, Int.fract (q.2 + (L : ℝ) * α))
  let shiftBwd : Sq × ℝ → Sq × ℝ := fun q ↦ (q.1, Int.fract (q.2 - (L : ℝ) * α))
  have hsh_fb (q : Sq × ℝ) (hq : q.2 ∈ Ico 0 1) : shiftBwd (shiftFwd q) = q :=
    Prod.ext rfl (by dsimp [shiftFwd, shiftBwd]; rw [sub_eq_add_neg, fract_add_fract_eq,
      add_neg_cancel_right, Int.fract_eq_self.mpr hq])
  have hsh_bf (q : Sq × ℝ) (hq : q.2 ∈ Ico 0 1) : shiftFwd (shiftBwd q) = q :=
    Prod.ext rfl (by dsimp [shiftFwd, shiftBwd]; rw [fract_add_fract_eq, sub_add_cancel,
      Int.fract_eq_self.mpr hq])
  let S'_N : Set (Sq × ℝ) := (univ ×ˢ Ico (0 : ℝ) 1) ∩ shiftBwd ⁻¹' S_N
  let S'_inf : Set (Sq × ℝ) := (univ ×ˢ Ico (0 : ℝ) 1) ∩ shiftBwd ⁻¹' infSkyscraper P α
  let f' : Sq × ℝ → Sq × ℝ := fun q ↦ shiftFwd (P.dissipativeEdgeMap α (shiftBwd q))
  have hm_shB : Measurable shiftBwd :=
    measurable_fst.prodMk (measurable_fract.comp (measurable_snd.sub_const _))
  have hS'_inf_m : MeasurableSet S'_inf :=
    (MeasurableSet.univ.prod measurableSet_Ico).inter
      ((measurableSet_infSkyscraper P hα0 hα hne).preimage hm_shB)
  have hS'_grid (c : Sq) : IsRationalShiftGrid Q α 0 ℓ₀ (Prod.mk c ⁻¹' S'_N) := by
    rw [show Prod.mk c ⁻¹' S'_N = (fun u ↦ Int.fract (u + ((-(L : ℤ) : ℤ) : ℝ) * α)) ⁻¹'
        (Prod.mk c ⁻¹' S_N) ∩ Ico 0 1 from by ext u; simp [S'_N, shiftBwd, sub_eq_add_neg,
          and_comm]]
    exact isRationalShiftGrid_preimage_fract_add hα (-(L : ℤ)) (by omega) (by omega) (by omega)
      (by omega) (hgrid c)
  have hS'_fin (c : Sq) : (frontier (Prod.mk c ⁻¹' S'_N) ∩ Ico 0 1).Finite := by
    rw [show Prod.mk c ⁻¹' S'_N = (fun u ↦ Int.fract (u + (-(L : ℝ) * α))) ⁻¹'
        (Prod.mk c ⁻¹' S_N) ∩ Ico 0 1 from by ext u; simp [S'_N, shiftBwd, sub_eq_add_neg,
          and_comm]]
    exact (((Set.finite_singleton _).insert _ |>.insert _).union
      (((hasFiniteIntervalUnionFibers_def _ _).mp hfib c).finite_frontier.image _)).subset
      (inter_subset_left.trans (frontier_preimage_fract_add_subset _))
  let F_S : Finset ℝ := Finset.univ.biUnion fun c : Sq ↦ (hS'_fin c).toFinset
  let F_B : Finset ℝ := P.barrierFiniteUnion.finite_frontier.toFinset
  let BP : Finset ℝ :=
    insert (0 : ℝ) (insert (Int.fract (-α)) (insert (Int.fract ((L : ℝ) * α))
      (insert (Int.fract ((((L : ℤ) - 1 : ℤ) : ℝ) * α))
        ((F_B.image fun b ↦ Int.fract (b + (((L : ℤ) - 1 : ℤ) : ℝ) * α)) ∪
          F_S ∪ (F_S.image fun w ↦ Int.fract (w - α))))))
  have hBP_sub : ∀ b ∈ BP, b ∈ Ico (0 : ℝ) 1 := fun b hb ↦ by
    simp only [BP, Finset.mem_insert, Finset.mem_union, Finset.mem_image, F_S, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finite.mem_toFinset] at hb
    rcases hb with rfl | rfl | rfl | rfl | ((⟨_, _, rfl⟩ | ⟨_, _, hI⟩) | ⟨_, _, rfl⟩)
    · exact ⟨le_rfl, one_pos⟩
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · exact hI
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hQ_crit {r m : ℤ} (hm1 : -1 ≤ m) (hm2 : m ≤ (ℓ₀ : ℤ)) :
      Int.fract ((Q : ℝ) * Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α)) ∈
        critPts ((Q : ℝ) * α) ℓ₀ :=
    ⟨m, ⟨hm1, hm2⟩, by
      rw [show (Q : ℝ) * Int.fract ((r : ℝ) / (Q : ℝ) + (m : ℝ) * α) = (m : ℝ) * ((Q : ℝ) * α) +
        ((r - (Q : ℤ) * ⌊(r : ℝ) / (Q : ℝ) + (m : ℝ) * α⌋ : ℤ) : ℝ) by
        rw [Int.fract]; push_cast; field_simp [hQpos.ne']; ring, Int.fract_add_intCast]⟩
  have hBP_crit : ∀ b ∈ BP, Int.fract ((Q : ℝ) * b) ∈ critPts ((Q : ℝ) * α) ℓ₀ := fun b hb ↦ by
    simp only [BP, Finset.mem_insert, Finset.mem_union, Finset.mem_image, F_S, F_B,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finite.mem_toFinset] at hb
    rcases hb with rfl | rfl | rfl | rfl | ((⟨y, hy, rfl⟩ | ⟨c, hcfr, hcI⟩) | ⟨w, ⟨c, hcfr, hcI⟩,
      rfl⟩)
    · simpa using hQ_crit (r := 0) (m := 0) (by omega) (by omega)
    · simpa using hQ_crit (r := 0) (m := -1) (by omega) (by omega)
    · simpa using hQ_crit (r := 0) (m := L) (by omega) (by omega)
    · simpa using hQ_crit (r := 0) (m := (L : ℤ) - 1) (by omega) (by omega)
    · obtain ⟨r, hr⟩ := hQ_bar y hy
      rw [hr]; exact hQ_crit (r := r) (m := (L : ℤ) - 1) (by omega) (by omega)
    · rcases (isRationalShiftGrid_def _ _ _ _ _).mp (hS'_grid c) b hcfr with
        rfl | ⟨m, hm1, hm2, r, rfl⟩
      · exact (hcI.2.ne rfl).elim
      · exact hQ_crit (r := r) (m := m) (by omega) hm2
    · rcases (isRationalShiftGrid_def _ _ _ _ _).mp (hS'_grid c) w hcfr with
        rfl | ⟨m, hm1, hm2, r, rfl⟩
      · exact (hcI.2.ne rfl).elim
      · rw [sub_eq_add_neg, fract_add_fract_eq,
          show (r : ℝ) / (Q : ℝ) + (m : ℝ) * α + -α =
            (r : ℝ) / (Q : ℝ) + ((m - 1 : ℤ) : ℝ) * α by push_cast; ring]
        exact hQ_crit (r := r) (m := m - 1) (by omega) (by omega)
  let p : ℕ := BP.card
  have hp1 : 1 ≤ p := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  have hcard_ins : (insert (1 : ℝ) BP).card = p + 1 :=
    Finset.card_insert_of_notMem fun h ↦ (hBP_sub 1 h).2.ne rfl
  let γ : Fin (p + 1) ↪o ℝ := (insert (1 : ℝ) BP).orderEmbOfFin hcard_ins
  have hγ0 : γ 0 = 0 := by
    change (insert (1 : ℝ) BP).orderEmbOfFin hcard_ins ⟨0, Nat.succ_pos _⟩ = 0
    rw [Finset.orderEmbOfFin_zero hcard_ins (Nat.succ_pos _)]
    exact le_antisymm (Finset.min'_le _ 0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (Finset.le_min' _ _ _ fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ zero_le_one)
        fun hyB ↦ (hBP_sub y hyB).1)
  have hγp : γ (Fin.last p) = 1 := by
    rw [show Fin.last p = ⟨p + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ from rfl]
    change (insert (1 : ℝ) BP).orderEmbOfFin hcard_ins _ = 1
    rw [Finset.orderEmbOfFin_last hcard_ins (Nat.succ_pos _)]
    exact le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ le_rfl)
      fun hyB ↦ (hBP_sub y hyB).2.le) (Finset.le_max' _ 1 (Finset.mem_insert_self _ _))
  have hγ_union : (⋃ j : Fin p, Ico (γ j.castSucc) (γ j.succ)) = Ico 0 1 := by
    rw [iUnion_Ico_orderEmb γ.strictMono, hγ0, hγp]
  have hγ_BP (j : Fin p) : γ j.castSucc ∈ BP :=
    (Finset.mem_insert.mp (Finset.orderEmbOfFin_mem _ hcard_ins j.castSucc)).resolve_left
      ((γ.strictMono (Fin.castSucc_lt_last j)).trans_eq hγp).ne
  have hγ_no_BP (j : Fin p) : ∀ b ∈ BP, b ∉ Ioo (γ j.castSucc) (γ j.succ) := fun b hb ⟨h1, h2⟩ ↦ by
    have hbS : b ∈ ((insert (1 : ℝ) BP : Finset ℝ) : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)
    rw [← Finset.range_orderEmbOfFin (insert (1 : ℝ) BP) hcard_ins] at hbS
    obtain ⟨i, rfl⟩ := hbS
    have hlt1 := Fin.lt_def.mp (γ.strictMono.lt_iff_lt.mp h1)
    have hlt2 := Fin.lt_def.mp (γ.strictMono.lt_iff_lt.mp h2)
    rw [Fin.val_castSucc] at hlt1; rw [Fin.val_succ] at hlt2; omega
  have hγ_Ioo (j : Fin p) : Ioo (γ j.castSucc) (γ j.succ) ⊆ Ioo 0 1 := fun _ hx ↦
    ⟨lt_of_le_of_lt (hγ0 ▸ γ.strictMono.monotone (Fin.zero_le j.castSucc)) hx.1,
     lt_of_lt_of_le hx.2 (hγp ▸ γ.strictMono.monotone (Fin.le_last j.succ))⟩
  have hfl_const {t : ℝ} (ht : Int.fract (-t) ∈ BP) (j : Fin p) :
      ∀ u ∈ Ico (γ j.castSucc) (γ j.succ),
        ⌊u + t⌋ = ⌊γ j.castSucc + t⌋ ∧
          Int.fract (u + t) = u + (t - (⌊γ j.castSucc + t⌋ : ℝ)) := by
    intro u hu
    have hfl : ⌊u + t⌋ = ⌊γ j.castSucc + t⌋ := le_antisymm (by_contra fun hgt ↦ by
      push Not at hgt
      have hle1 : (⌊γ j.castSucc + t⌋ : ℝ) + 1 ≤ u + t :=
        (by exact_mod_cast Int.add_one_le_iff.mpr hgt : (⌊γ j.castSucc + t⌋ : ℝ) + 1 ≤
          (⌊u + t⌋ : ℝ)).trans (Int.floor_le (u + t))
      let u₀ := (⌊γ j.castSucc + t⌋ : ℝ) + 1 - t
      have hu₀ : u₀ ∈ Ioo (γ j.castSucc) (γ j.succ) :=
        ⟨by dsimp [u₀]; linarith [Int.lt_floor_add_one (γ j.castSucc +
          t)], by dsimp [u₀]; linarith [hu.2]⟩
      have hu₀_eq : u₀ = Int.fract (-t) := by
        rw [show -t = u₀ + ((-(⌊γ j.castSucc + t⌋ + 1) : ℤ) : ℝ) by dsimp [u₀]; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr (Ioo_subset_Ico_self (hγ_Ioo j hu₀))]
      exact hγ_no_BP j (Int.fract (-t)) ht (hu₀_eq ▸ hu₀))
        (Int.floor_mono (by linarith [hu.1]))
    exact ⟨hfl, by rw [Int.fract, hfl]; ring⟩
  let δ (j : Fin p) : ℝ := α - (⌊γ j.castSucc + α⌋ : ℝ)
  have hrot (j : Fin p) : ∀ u ∈ Ico (γ j.castSucc) (γ j.succ), circleRot α u = u + δ j :=
    fun u hu ↦ by
      rw [circleRot_def]
      exact (hfl_const (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) j u hu).2
  have hJ_Ico (j : Fin p) : Ico (γ j.castSucc + δ j) (γ j.succ + δ j) ⊆ Ico 0 1 :=
    fun v ⟨h1, h2⟩ ↦ by
    have h0 := (circleRot_mem_Ico α (γ j.castSucc)).1
    rw [hrot j _ ⟨le_rfl, γ.strictMono j.castSucc_lt_succ⟩] at h0
    have hlt := (circleRot_mem_Ico α (v - δ j)).2
    rw [hrot j (v - δ j) ⟨by linarith, by linarith⟩, sub_add_cancel] at hlt
    exact ⟨by linarith, hlt⟩
  have hJ_Ioo (j : Fin p) : Ioo (γ j.castSucc + δ j) (γ j.succ + δ j) ⊆ Ioo 0 1 := fun v hv ↦ by
    have h0 := (circleRot_mem_Ico α (γ j.castSucc)).1
    rw [hrot j _ ⟨le_rfl, γ.strictMono j.castSucc_lt_succ⟩] at h0
    exact ⟨by linarith [hv.1], (hJ_Ico j ⟨hv.1.le, hv.2⟩).2⟩
  let mid (j : Fin p) : ℝ := (γ j.castSucc + γ j.succ) / 2
  have hmid (j : Fin p) : mid j ∈ Ioo (γ j.castSucc) (γ j.succ) :=
    ⟨by dsimp [mid]; linarith [γ.strictMono j.castSucc_lt_succ],
     by dsimp [mid]; linarith [γ.strictMono j.castSucc_lt_succ]⟩
  let σ (j : Fin p) (c : Sq) : Sq := (f' (c, mid j)).1
  have hf'_rigid (j : Fin p) (c : Sq) :
      ∀ u ∈ Ioo (γ j.castSucc) (γ j.succ), f' (c, u) = (σ j c, u + δ j) := by
    intro u hu
    have hL_BP : Int.fract (-(-((L : ℝ) * α))) ∈ BP := by
      rw [neg_neg]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hL1_BP : Int.fract (-(-((((L : ℤ) - 1 : ℤ) : ℝ) * α))) ∈ BP := by
      rw [neg_neg]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hsum_eq (w : ℝ) (hw : w ∈ Ioo (γ j.castSucc) (γ j.succ)) :
        Int.fract (w - (L : ℝ) * α) + α =
          (w + -((((L : ℤ) - 1 : ℤ) : ℝ) * α)) +
            ((-(⌊γ j.castSucc + -((L : ℝ) * α)⌋) : ℤ) : ℝ) := by
      rw [sub_eq_add_neg, (hfl_const hL_BP j w (Ioo_subset_Ico_self hw)).2]; push_cast; ring
    have hfl_eq :
        ⌊Int.fract (u - (L : ℝ) * α) + α⌋ = ⌊Int.fract (mid j - (L : ℝ) * α) + α⌋ := by
      rw [hsum_eq u hu, Int.floor_add_intCast, hsum_eq (mid j) (hmid j), Int.floor_add_intCast,
        (hfl_const hL1_BP j u (Ioo_subset_Ico_self hu)).1,
        (hfl_const hL1_BP j (mid j) (Ioo_subset_Ico_self (hmid j))).1]
    let d₁ := -((((L : ℤ) - 1 : ℤ) : ℝ) * α) -
      (⌊γ j.castSucc + -((((L : ℤ) - 1 : ℤ) : ℝ) * α)⌋ : ℝ)
    have hfr_d1 (w : ℝ) (hw : w ∈ Ioo (γ j.castSucc) (γ j.succ)) :
        Int.fract (Int.fract (w - (L : ℝ) * α) + α) = w + d₁ := by
      rw [hsum_eq w hw, Int.fract_add_intCast]
      exact (hfl_const hL1_BP j w (Ioo_subset_Ico_self hw)).2
    have hdisj_bar : Disjoint (Ioo (γ j.castSucc + d₁) (γ j.succ + d₁))
        (frontier P.barrierSet) := by
      rw [disjoint_left]; intro y hy hy_fr
      have hw : y - d₁ ∈ Ioo (γ j.castSucc) (γ j.succ) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hy_eq : y = Int.fract (Int.fract ((y - d₁) - (L : ℝ) * α) + α) := by
        rw [hfr_d1 (y - d₁) hw, sub_add_cancel]
      have hw_eq : y - d₁ = Int.fract (y + (((L : ℤ) - 1 : ℤ) : ℝ) * α) := by
        calc
          y - d₁ = Int.fract (y - d₁) :=
            (Int.fract_eq_self.mpr (Ioo_subset_Ico_self (hγ_Ioo j hw))).symm
          _ = Int.fract (Int.fract (Int.fract ((y - d₁) - (L : ℝ) * α) + α) +
                (((L : ℤ) - 1 : ℤ) : ℝ) * α) := by
            rw [fract_add_fract_eq, add_assoc, fract_add_fract_eq,
              show (y - d₁) - (L : ℝ) * α + (α + (((L : ℤ) - 1 : ℤ) : ℝ) * α) = y - d₁ by
                push_cast; ring]
          _ = Int.fract (y + (((L : ℤ) - 1 : ℤ) : ℝ) * α) := by rw [← hy_eq]
      exact hγ_no_BP j _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨y, P.barrierFiniteUnion.finite_frontier.mem_toFinset.mpr hy_fr, rfl⟩)))))))
        (hw_eq ▸ hw)
    have hbar_iff : Int.fract (Int.fract (u - (L : ℝ) * α) + α) ∈ P.barrierSet ↔
        Int.fract (Int.fract (mid j - (L : ℝ) * α) + α) ∈ P.barrierSet := by
      rw [hfr_d1 u hu, hfr_d1 (mid j) (hmid j)]
      rcases subset_or_disjoint_of_disjoint_frontier
          (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo) hdisj_bar with hsub | hd
      · exact ⟨fun _ ↦ hsub ⟨by linarith [(hmid j).1], by linarith [(hmid j).2]⟩,
          fun _ ↦ hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
      · exact ⟨fun h ↦ (disjoint_left.mp hd ⟨by linarith [hu.1], by linarith [hu.2]⟩ h).elim,
          fun h ↦ (disjoint_left.mp hd ⟨by linarith [(hmid j).1], by linarith [(hmid j).2]⟩ h).elim⟩
    refine Prod.ext (by
      dsimp only [f', σ, shiftFwd, shiftBwd]
      rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def, edgeMapWith_def,
        DissipativeSystem.edgeTarget_def, DissipativeSystem.edgeTarget_def, hfl_eq, hbar_iff]) ?_
    dsimp only [f', shiftFwd, shiftBwd]
    rw [DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def]
    dsimp only
    rw [fract_add_fract_eq, add_assoc, fract_add_fract_eq,
      show u - (L : ℝ) * α + (α + (L : ℝ) * α) = u + α by ring]
    simpa [circleRot_def] using hrot j u (Ioo_subset_Ico_self hu)
  let A (j : Fin p) : Finset Sq := Finset.univ.filter fun c : Sq ↦ (c, mid j) ∈ S'_N
  let A' (j : Fin p) : Finset Sq := Finset.univ.filter fun c : Sq ↦ (c, mid j + δ j) ∈ S'_N
  have hA_const (j : Fin p) (c : Sq) :
      ∀ u ∈ Ioo (γ j.castSucc) (γ j.succ), (c, u) ∈ S'_N ↔ c ∈ A j := fun u hu ↦ by
    have hdisj : Disjoint (Ioo (γ j.castSucc) (γ j.succ)) (frontier (Prod.mk c ⁻¹' S'_N)) :=
      disjoint_left.mpr fun w hw hwfr ↦ hγ_no_BP j w (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_univ c, (hS'_fin c).mem_toFinset.mpr
              ⟨hwfr, Ioo_subset_Ico_self (hγ_Ioo j hw)⟩⟩))))))) hw
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    rcases subset_or_disjoint_of_disjoint_frontier
        (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo) hdisj with hsub | hd
    · exact ⟨fun _ ↦ hsub (hmid j), fun _ ↦ hsub hu⟩
    · exact ⟨fun h ↦ (disjoint_left.mp hd hu h).elim, fun h ↦ (disjoint_left.mp hd (hmid j) h).elim⟩
  have hA'_const (j : Fin p) (c : Sq) :
      ∀ v ∈ Ioo (γ j.castSucc + δ j) (γ j.succ + δ j), (c, v) ∈ S'_N ↔ c ∈ A' j := fun v hv ↦ by
    have hdisj : Disjoint (Ioo (γ j.castSucc + δ j) (γ j.succ + δ j))
        (frontier (Prod.mk c ⁻¹' S'_N)) := disjoint_left.mpr fun w hw hwfr ↦ by
      have hu : w - δ j ∈ Ioo (γ j.castSucc) (γ j.succ) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hu_eq : w - δ j = Int.fract (w - α) := by
        have h1 := hrot j (w - δ j) (Ioo_subset_Ico_self hu); rw [sub_add_cancel] at h1
        calc
          w - δ j = circleRotInv α (circleRot α (w - δ j)) :=
            (circleRotInv_circleRot α (Ioo_subset_Ico_self (hγ_Ioo j hu))).symm
          _ = Int.fract (w - α) := by rw [h1, circleRotInv_def]
      exact hγ_no_BP j _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
            (hS'_fin c).mem_toFinset.mpr ⟨hwfr, Ioo_subset_Ico_self (hJ_Ioo j hw)⟩⟩, rfl⟩))))))
        (hu_eq ▸ hu)
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    rcases subset_or_disjoint_of_disjoint_frontier
        (isPreconnected_iff_ordConnected.mpr ordConnected_Ioo) hdisj with hsub | hd
    · exact ⟨fun _ ↦ hsub ⟨by linarith [(hmid j).1], by linarith [(hmid j).2]⟩, fun _ ↦ hsub hv⟩
    · exact ⟨fun h ↦ (disjoint_left.mp hd hv h).elim,
        fun h ↦ (disjoint_left.mp hd ⟨by linarith [(hmid j).1], by linarith [(hmid j).2]⟩ h).elim⟩
  have hS'_ae_good : ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)),
      (∀ c : Sq, (c, u) ∈ S'_N ↔ (c, u) ∈ S'_inf) ∧
      (∀ c : Sq, (c, circleRot α u) ∈ S'_N ↔ (c, circleRot α u) ∈ S'_inf) ∧
      (Finset.univ.filter fun c : Sq ↦ (c, u) ∈ S'_inf).card = k ∧
      circleRot α (Int.fract (u - (L : ℝ) * α)) ∉ collYSet P α := by
    have hmpB : MeasurePreserving (fun u : ℝ ↦ Int.fract (u - (L : ℝ) * α))
        (volume.restrict (Ico (0 : ℝ) 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
      simpa [sub_eq_add_neg] using measurePreserving_fract_add (-(L : ℝ) * α)
    have hfib_ae (c : Sq) : ∀ᵐ u ∂(volume.restrict (Ico (0 : ℝ) 1)),
        (c, u) ∈ S'_N ↔ (c, u) ∈ S'_inf := by
      have h0 : (volume.restrict (Ico (0 : ℝ) 1))
          (Prod.mk c ⁻¹' symmDiff S_N (infSkyscraper P α)) = 0 :=
        le_antisymm ((Measure.restrict_le_self _).trans_eq (by
          rw [← count_prod_singleton_prod P c]
          exact measure_mono_null (t := symmDiff S_N (infSkyscraper P α))
            (fun ⟨c', y⟩ ⟨hc', hy⟩ ↦ by
              dsimp only at hc' hy
              rw [mem_singleton_iff.mp hc']
              exact hy)
            (measure_symmDiff_eq_zero_iff.mpr hSN_ae))) bot_le
      have h0p : (volume.restrict (Ico (0 : ℝ) 1)) ((fun u ↦ Int.fract (u - (L : ℝ) * α)) ⁻¹'
          (Prod.mk c ⁻¹' symmDiff S_N (infSkyscraper P α))) = 0 := by
        rw [hmpB.measure_preimage (NullMeasurableSet.of_null h0), h0]
      filter_upwards [ae_restrict_mem measurableSet_Ico, compl_mem_ae_iff.mpr h0p] with u hu hnot
      simp only [S'_N, S'_inf, mem_inter_iff, mem_prod, mem_univ, true_and, hu, mem_preimage,
        shiftBwd]
      by_contra hiff; exact hnot (by
        change (c, Int.fract (u - (L : ℝ) * α)) ∈ symmDiff S_N (infSkyscraper P α)
        rw [mem_symmDiff]; tauto)
    have h1 := ae_all_iff.mpr hfib_ae
    have hcoll0 : (volume.restrict (Ico (0 : ℝ) 1)) (collYSet P α) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (volume_collYSet_eq_zero P hα0 hα hne))
        bot_le
    have hcoll : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), circleRot α y ∉ collYSet P α :=
      compl_mem_ae_iff.mpr (by
        rw [(measurePreserving_circleRot α).measure_preimage (NullMeasurableSet.of_null hcoll0),
          hcoll0])
    filter_upwards [ae_restrict_mem measurableSet_Ico, h1,
      (measurePreserving_circleRot α).quasiMeasurePreserving.ae h1,
      hmpB.quasiMeasurePreserving.ae (ae_fiber_card_infSkyscraper P hα0 hα hne hk_rec),
      hmpB.quasiMeasurePreserving.ae hcoll] with u hu ha hb hc hd
    refine ⟨ha, hb, ?_, hd⟩
    rw [← Set.ncard_coe_finset,
      show ((Finset.univ.filter fun c : Sq ↦ (c, u) ∈ S'_inf : Finset Sq) : Set Sq) =
        { c : Sq | (c, Int.fract (u - (L : ℝ) * α)) ∈ infSkyscraper P α } from by
      ext c; simp [S'_inf, shiftBwd, hu]]
    exact hc
  have hpick_good (a b : ℝ) (hab : a < b) (hsub : Ioo a b ⊆ Ioo 0 1) :
      ∃ u ∈ Ioo a b, (∀ c : Sq, (c, u) ∈ S'_N ↔ (c, u) ∈ S'_inf) ∧
        (∀ c : Sq, (c, circleRot α u) ∈ S'_N ↔ (c, circleRot α u) ∈ S'_inf) ∧
        (Finset.univ.filter fun c : Sq ↦ (c, u) ∈ S'_inf).card = k ∧
        circleRot α (Int.fract (u - (L : ℝ) * α)) ∉ collYSet P α := by
    by_contra! hall
    have hpos : 0 < (volume.restrict (Ico (0 : ℝ) 1)) (Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (hsub.trans Ioo_subset_Ico_self),
        Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hnull : (volume.restrict (Ico (0 : ℝ) 1)) (Ioo a b) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hS'_ae_good)
      intro u hu hgood
      exact hgood.2.2.2 (hall u hu hgood.1 hgood.2.1 hgood.2.2.1)
    exact hpos.ne' hnull
  have hA_card (j : Fin p) : (A j).card = k := by
    obtain ⟨u, huI, hu1, _, hucard, _⟩ :=
      hpick_good _ _ (γ.strictMono j.castSucc_lt_succ) (hγ_Ioo j)
    rw [show A j = Finset.univ.filter fun c : Sq ↦ (c, u) ∈ S'_inf from by
      ext c; simp [← hA_const j c u huI, hu1 c], hucard]
  have hA'_card (j : Fin p) : (A' j).card = k := by
    obtain ⟨v, hvI, hv1, _, hvcard, _⟩ := hpick_good _ _
      (by linarith [γ.strictMono j.castSucc_lt_succ]) (hJ_Ioo j)
    rw [show A' j = Finset.univ.filter fun c : Sq ↦ (c, v) ∈ S'_inf from by
      ext c; simp [← hA'_const j c v hvI, hv1 c], hvcard]
  have hσ_bij (j : Fin p) : (∀ c ∈ A j, σ j c ∈ A' j) ∧ Set.InjOn (σ j) (A j : Set Sq) := by
    obtain ⟨u, huI, hu1, hu2, _, hu3⟩ :=
      hpick_good _ _ (γ.strictMono j.castSucc_lt_succ) (hγ_Ioo j)
    have hrot_u := hrot j u (Ioo_subset_Ico_self huI)
    have hvI : u + δ j ∈ Ioo (γ j.castSucc + δ j) (γ j.succ + δ j) :=
      ⟨by linarith [huI.1], by linarith [huI.2]⟩
    refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_⟩
    · have hcin : (c, u) ∈ S'_inf := (hu1 c).mp ((hA_const j c u huI).mpr hc)
      have hfin : (σ j c, u + δ j) ∈ S'_inf := ⟨⟨trivial, Ioo_subset_Ico_self (hJ_Ioo j hvI)⟩, by
        rw [mem_preimage, ← hf'_rigid j c u huI]; dsimp [f']
        rw [hsh_fb _ (by rw [dissipativeEdgeMap_snd_eq]; exact circleRot_mem_Ico α _)]
        exact mapsTo_dissipativeEdgeMap_infSkyscraper P hα0 hα hne hcin.2⟩
      exact (hA'_const j (σ j c) (u + δ j) hvI).mp ((hrot_u ▸ hu2 (σ j c)).mpr hfin)
    · have hdEq : P.dissipativeEdgeMap α (shiftBwd (c₁, u)) =
        P.dissipativeEdgeMap α (shiftBwd (c₂, u)) := by
        have h := congrArg shiftBwd (show f' (c₁, u) = f' (c₂, u) by
          rw [hf'_rigid j c₁ u huI, hf'_rigid j c₂ u huI, hEq])
        dsimp [f'] at h
        rwa [hsh_fb _ (by rw [dissipativeEdgeMap_snd_eq]; exact circleRot_mem_Ico α _),
          hsh_fb _ (by rw [dissipativeEdgeMap_snd_eq]; exact circleRot_mem_Ico α _)] at h
      exact congrArg Prod.fst (dissipativeEdgeMap_injOn_of_not_mem_coll P hα0 hα hne
        ((hu1 c₁).mp ((hA_const j c₁ u huI).mpr hc₁)).2
        ((hu1 c₂).mp ((hA_const j c₂ u huI).mpr hc₂)).2
        (by rw [dissipativeEdgeMap_snd_eq]; exact hu3) hdEq)
  let _ : LinearOrder Sq := LinearOrder.lift' (Fintype.equivFin Sq) (Fintype.equivFin Sq).injective
  let ord (j : Fin p) : Fin k ↪o Sq := (A j).orderEmbOfFin (hA_card j)
  let ord' (j : Fin p) : Fin k ↪o Sq := (A' j).orderEmbOfFin (hA'_card j)
  have hrank' (j : Fin p) (r : Fin k) : ∃! r' : Fin k, ord' j r' = σ j (ord j r) := by
    have hm : σ j (ord j r) ∈ (A' j : Set Sq) :=
      (hσ_bij j).1 _ (Finset.orderEmbOfFin_mem (A j) (hA_card j) r)
    rw [← Finset.range_orderEmbOfFin (A' j) (hA'_card j)] at hm; obtain ⟨r', hr'⟩ := hm
    exact ⟨r', hr', fun r'' hr'' ↦ (ord' j).injective (hr''.trans hr'.symm)⟩
  let π (j : Fin p) : Equiv.Perm (Fin k) := Equiv.ofBijective (fun r ↦ (hrank' j r).choose)
    (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦ (ord j).injective ((hσ_bij j).2
      (Finset.orderEmbOfFin_mem _ _ r₁) (Finset.orderEmbOfFin_mem _ _ r₂)
      (by rw [← (hrank' j r₁).choose_spec.1, h, (hrank' j r₂).choose_spec.1])))
  obtain ⟨T, hT_len, hT_sub_len, hT_ep, hT_apply, hT_shift⟩ :=
    exists_iet_of_sheet_partition hk1 hp1 γ hγ0 hγp δ hJ_Ico hrot π
  let T_Q := magnifyIET Q hQ1 T
  have hTQ_len : T_Q.totalLength = ((Q * k : ℕ) : ℝ) := by
    rw [magnifyIET_totalLength, hT_len, Nat.cast_mul]
  have hTQ_disc : ∀ z ∈ T_Q.discontinuities, Int.fract z ∈ critPts ((Q : ℝ) * α) ℓ₀ := by
    rintro z ⟨i, _, rfl⟩
    let lex := lexEquiv (k := k) hp1
    rw [magnifyIET_partEndpoint, show i = lex (lex.symm i) from (lex.apply_symm_apply i).symm,
      hT_ep, mul_add, ← Nat.cast_mul, add_comm ((Q * (lex.symm i).1.1 : ℕ) : ℝ),
      ← Int.cast_natCast (Q * (lex.symm i).1.1), Int.fract_add_intCast]
    exact hBP_crit _ (hγ_BP (lex.symm i).2)
  obtain ⟨Φ₀, Φ₀_inv, hΦ₀_eq, hmp_Φ₀, hmp_Φ₀_inv, hinv1_U, hinv2_D, hinv_U⟩ :=
    sheet_chart_measurePreserving P.jumpTargetSquare hp1 γ A hA_card T hT_ep hT_sub_len
  let U : Set (Sq × ℝ) := ⋃ j : Fin p, (A j : Set Sq) ×ˢ Ico (γ j.castSucc) (γ j.succ)
  have hU_ae_S' : U =ᵐ[Measure.count.prod volume] S'_inf := by
    have hU_SN : U =ᵐ[Measure.count.prod volume] S'_N := by
      refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null
        (t := univ ×ˢ ((insert (1 : ℝ) BP : Finset ℝ) : Set ℝ)) ?_
        (by rw [Measure.prod_prod, (Finset.finite_toSet _).measure_zero, mul_zero]))
      rintro ⟨c, u⟩ hsd; refine ⟨trivial, by_contra fun hnot ↦ ?_⟩
      have hu_Ico : u ∈ Ico (0 : ℝ) 1 := hsd.elim (fun h ↦ by
        obtain ⟨j, _, hu⟩ := mem_iUnion.mp h.1
        exact ⟨(hγ0 ▸ γ.strictMono.monotone (Fin.zero_le j.castSucc)).trans hu.1,
          hu.2.trans_le (hγp ▸ γ.strictMono.monotone (Fin.le_last j.succ))⟩) (fun h ↦ h.1.1.2)
      obtain ⟨j, huj⟩ := mem_iUnion.mp (hγ_union.symm ▸ hu_Ico)
      have hu_Ioo : u ∈ Ioo (γ j.castSucc) (γ j.succ) :=
        ⟨lt_of_le_of_ne huj.1
          (fun h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (h ▸ hγ_BP j)))),
         huj.2⟩
      have hiff : (c, u) ∈ U ↔ (c, u) ∈ S'_N := by
        rw [hA_const j c u hu_Ioo]; simp only [U, mem_iUnion, mem_prod, Finset.mem_coe]
        exact ⟨fun ⟨j', hc', huj'⟩ ↦ (show j' = j from by_contra fun hne ↦ by
            rcases lt_or_gt_of_ne hne with h | h <;>
              linarith [huj'.1, huj'.2, huj.1, huj.2,
                γ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr h)]) ▸ hc',
          fun hc ↦ ⟨j, hc, huj⟩⟩
      rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h2 (hiff.mp h1), h2 (hiff.mpr h1)]
    have hSN_S' : S'_N =ᵐ[Measure.count.prod volume] S'_inf := by
      have hm_sd : MeasurableSet (symmDiff S'_N S'_inf) :=
        ((MeasurableSet.univ.prod measurableSet_Ico).inter
          (hfib.measurableSet.preimage hm_shB)).symmDiff hS'_inf_m
      refine measure_symmDiff_eq_zero_iff.mp ?_
      rw [count_prod_eq_restrict_Ico hm_sd
        (fun _ h ↦ h.elim (fun h1 ↦ h1.1.1) (fun h1 ↦ h1.1.1))]
      have hmpB : MeasurePreserving shiftBwd
          (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1)))
          (Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))) :=
        (MeasurePreserving.id Measure.count).prod
          (by simpa [sub_eq_add_neg] using measurePreserving_fract_add (-(L : ℝ) * α))
      refine measure_mono_null (show symmDiff S'_N S'_inf ⊆
          shiftBwd ⁻¹' symmDiff S_N (infSkyscraper P α) from fun _ h ↦
            h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.2, fun hh ↦ h2 ⟨h1.1, hh⟩⟩)
              (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.2, fun hh ↦ h2 ⟨h1.1, hh⟩⟩)) ?_
      have hsdm := hfib.measurableSet.symmDiff (measurableSet_infSkyscraper P hα0 hα hne)
      rw [hmpB.measure_preimage hsdm.nullMeasurableSet,
        ← count_prod_eq_restrict_Ico hsdm (fun _ h ↦ h.elim (fun h1 ↦ hfib.subset_Ico h1.1)
          (fun h1 ↦ infSkyscraper_subset_Ico P α h1.1))]
      exact measure_symmDiff_eq_zero_iff.mpr hSN_ae
    exact hU_SN.trans hSN_S'
  obtain ⟨hmp_shF, hmp_shB⟩ := measurePreserving_shift_restrict ((L : ℝ) * α)
    (measurableSet_infSkyscraper P hα0 hα hne) (infSkyscraper_subset_Ico P α)
  let Φ (q : Sq × ℝ) : ℝ := Φ₀ (shiftFwd q)
  let Φ_inv (x : ℝ) : Sq × ℝ := shiftBwd (Φ₀_inv x)
  have hmp_Φ : MeasurePreserving Φ ((Measure.count.prod volume).restrict (infSkyscraper P α))
      (volume.restrict T.domain) := (Measure.restrict_congr_set hU_ae_S' ▸ hmp_Φ₀).comp hmp_shF
  have hmp_Φ_inv : MeasurePreserving Φ_inv (volume.restrict T.domain)
      ((Measure.count.prod volume).restrict (infSkyscraper P α)) :=
    hmp_shB.comp (Measure.restrict_congr_set hU_ae_S' ▸ hmp_Φ₀_inv)
  have hgood_U : ∀ᵐ q' ∂((Measure.count.prod volume).restrict S'_inf),
      q' ∈ U ∧ q'.2 ∉ ((insert (1 : ℝ) BP : Finset ℝ) : Set ℝ) := by
    have hnd0 : ((Measure.count.prod volume).restrict S'_inf) (S'_inf \ U) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_mono_null (fun _ h ↦ Or.inr h)
        (measure_symmDiff_eq_zero_iff.mpr hU_ae_S'))) bot_le
    have hnb0 : ((Measure.count.prod volume).restrict S'_inf)
        (univ ×ˢ ((insert (1 : ℝ) BP : Finset ℝ) : Set ℝ)) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (by
        rw [Measure.prod_prod, (Finset.finite_toSet _).measure_zero, mul_zero])) bot_le
    filter_upwards [ae_restrict_mem hS'_inf_m, compl_mem_ae_iff.mpr hnd0, compl_mem_ae_iff.mpr hnb0]
      with q' hS' hnd hnb
    exact ⟨by_contra fun hn ↦ hnd ⟨hS', hn⟩, fun hbp ↦ hnb ⟨trivial, hbp⟩⟩
  refine ⟨k, k * p, ℓ₀, T, T_Q, Φ, Φ_inv, hk1, hk_lt, hk_rec, hT_len, hTQ_len,
    fun x hx ↦ magnifyIET_apply_mul Q hQ1 T hx, hT_shift, hTQ_disc,
    fun u hu ↦ magnifyIET_fract_shift Q hQ1 T hT_shift hu, hmp_Φ, hmp_Φ_inv, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_infSkyscraper P hα0 hα hne),
      hmp_shF.quasiMeasurePreserving.ae hgood_U] with q hq ⟨hU, hnb⟩
    dsimp only [Φ]; obtain ⟨j, hcA, hui⟩ := mem_iUnion.mp hU
    have hm : (shiftFwd q).1 ∈ (A j : Set Sq) := hcA
    rw [← Finset.range_orderEmbOfFin (A j) (hA_card j)] at hm; obtain ⟨r, hr⟩ := hm
    have hu_Ioo : (shiftFwd q).2 ∈ Ioo (γ j.castSucc) (γ j.succ) :=
      ⟨lt_of_le_of_ne hui.1 (fun h ↦ hnb (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (by
        dsimp only [shiftFwd] at h; rw [← h]; exact hγ_BP j)))),
       hui.2⟩
    have hfq : shiftFwd (P.dissipativeEdgeMap α q) = f' (shiftFwd q) := by
      dsimp [f']; rw [hsh_fb q (infSkyscraper_subset_Ico P α hq).2]
    rw [hfq, show shiftFwd q = (ord j r, (shiftFwd q).2) from Prod.ext hr.symm rfl,
      hΦ₀_eq j r hui, hT_apply r j hui, hf'_rigid j (ord j r) (shiftFwd q).2 hu_Ioo]
    have hv_Ioo : (shiftFwd q).2 + δ j ∈ Ioo (γ j.castSucc + δ j) (γ j.succ + δ j) :=
      ⟨by linarith [hu_Ioo.1], by linarith [hu_Ioo.2]⟩
    obtain ⟨j', hvj'⟩ := mem_iUnion.mp (hγ_union.symm ▸ Ioo_subset_Ico_self (hJ_Ioo j hv_Ioo))
    have hA_eq : A j' = A' j := by
      let v₀ := ((shiftFwd q).2 + δ j + min (γ j.succ + δ j) (γ j'.succ)) / 2
      have hv₀J : v₀ ∈ Ioo (γ j.castSucc + δ j) (γ j.succ + δ j) :=
        ⟨by dsimp [v₀]; linarith [hv_Ioo.1, lt_min hv_Ioo.2 hvj'.2],
         by dsimp [v₀]; linarith [min_le_left (γ j.succ + δ j) (γ j'.succ),
           lt_min hv_Ioo.2 hvj'.2]⟩
      have hv₀j' : v₀ ∈ Ioo (γ j'.castSucc) (γ j'.succ) :=
        ⟨by dsimp [v₀]; linarith [hvj'.1, lt_min hv_Ioo.2 hvj'.2],
         by dsimp [v₀]; linarith [min_le_right (γ j.succ +
           δ j) (γ j'.succ), lt_min hv_Ioo.2 hvj'.2]⟩
      ext c; rw [← hA_const j' c v₀ hv₀j', hA'_const j c v₀ hv₀J]
    have hord_congr : ∀ {B C : Finset Sq} (hB : B.card = k) (hC : C.card = k),
        B = C → B.orderEmbOfFin hB = C.orderEmbOfFin hC := fun _ _ hBC ↦ by subst hBC; rfl
    have hord_eq : ord j' (π j r) = σ j (ord j r) := by
      have h1 : ord' j (π j r) = σ j (ord j r) := (hrank' j r).choose_spec.1
      rw [← h1]; exact congrArg (fun e : Fin k ↪o Sq ↦ e (π j r))
        (hord_congr (hA_card j') (hA'_card j) hA_eq)
    rw [← hord_eq, hΦ₀_eq j' (π j r) hvj']
  · filter_upwards [ae_restrict_mem (measurableSet_infSkyscraper P hα0 hα hne),
      hmp_shF.quasiMeasurePreserving.ae hgood_U] with q hq ⟨hU, _⟩
    dsimp [Φ_inv, Φ]; rw [hinv1_U _ hU, hsh_fb q (infSkyscraper_subset_Ico P α hq).2]
  · filter_upwards [ae_restrict_mem T.measurableSet_domain] with x hx
    dsimp [Φ, Φ_inv]
    obtain ⟨j, _, hu⟩ := mem_iUnion.mp (hinv_U x hx)
    rw [hsh_bf _ ⟨(hγ0 ▸ γ.strictMono.monotone (Fin.zero_le j.castSucc)).trans hu.1,
      hu.2.trans_le (hγp ▸ γ.strictMono.monotone (Fin.le_last j.succ))⟩, hinv2_D x hx]

end InducedIETConstruction

section ErgodicTransfer

private lemma ergodic_of_smul {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞) (h : Ergodic f (c • μ)) : Ergodic f μ := by
  have hmp : MeasurePreserving f μ μ := ⟨h.measurable, Measure.ext fun s hs ↦ by
    have h1 := congrArg (fun ν : Measure X ↦ ν s) h.map_eq
    rw [Measure.map_apply h.measurable hs, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    rw [Measure.map_apply h.measurable hs]
    exact (ENNReal.mul_right_inj hc0 hctop).mp h1⟩
  refine ⟨hmp, ⟨fun s hs hpre ↦ ?_⟩⟩
  have hae : ae (c • μ) = ae μ := Filter.ext fun A ↦ by
    simp only [mem_ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or]
  have hs' : NullMeasurableSet s (c • μ) := by
    obtain ⟨t, ht, hst⟩ := hs
    exact ⟨t, ht, by rwa [hae]⟩
  have hpre' : f ⁻¹' s =ᵐ[c • μ] s := by rwa [hae]
  have hres := h.aeconst_set hs' hpre'
  rwa [hae] at hres

/-- Ergodicity and unique ergodicity transfer from the `Q`-magnified interval exchange `T_Q`
(via `lem41`) back to `T` via `x ↦ Q * x`. -/
theorem ergodic_and_uniquelyErgodic_of_magnified_connected {d Q k ℓ₀ : ℕ} (hQ1 : 1 ≤ Q)
    (T T_Q : Dynamics.IntervalExchange d) {α : ℝ} (hα : Irrational α)
    (hT_len : T.totalLength = (k : ℝ)) (hTQ_len : T_Q.totalLength = ((Q * k : ℕ) : ℝ))
    (hconj_Q : ∀ x ∈ T.domain, T_Q ((Q : ℝ) * x) = (Q : ℝ) * T x)
    (hTQ_disc : ∀ z ∈ T_Q.discontinuities, Int.fract z ∈ critPts ((Q : ℝ) * α) ℓ₀)
    (hTQ_shift : ∀ u ∈ T_Q.domain, Int.fract (T_Q u) = Int.fract (u + (Q : ℝ) * α))
    (hconn : (ietOverlappingGraph ((Q : ℝ) * α) ℓ₀ (Q * k) T_Q).Connected) :
    Ergodic (T_Q : ℝ → ℝ) (volume.restrict T_Q.domain) ∧
      Ergodic (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain)
        (volume.comap Subtype.val) ∧
      (∃ hUE_Q : IsUniquelyErgodic (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain),
        hUE_Q.uniqueErgodicMeasure =
          (((Q * k : ℕ) : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T_Q.domain → ℝ))) ∧
      Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) ∧
      Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
        (volume.comap Subtype.val) ∧
      (∃ hUE : IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain),
        hUE.uniqueErgodicMeasure =
          ((k : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ))) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQα : Irrational ((Q : ℝ) * α) := by
    simpa [Int.cast_natCast] using hα.intCast_mul (Int.natCast_ne_zero.mpr (by omega))
  obtain ⟨hErg_Q, hErgDom_Q, hUE_Q⟩ :=
    lem41 T_Q hQα ℓ₀ (Q * k) hTQ_len hTQ_disc hTQ_shift hconn
  have hUEM_Q := uniqueErgodicMeasure_lem41 T_Q hQα ℓ₀ (Q * k) hTQ_len hTQ_disc hTQ_shift hconn
  have hDom_mul (x : T.domain) : (Q : ℝ) * x.1 ∈ T_Q.domain := by
    rw [T_Q.mem_domain_iff, hTQ_len, Nat.cast_mul, ← hT_len]
    have hx := T.mem_domain_iff.mp x.2
    exact ⟨mul_nonneg hQpos.le hx.1, mul_lt_mul_of_pos_left hx.2 hQpos⟩
  have hDom_div (u : T_Q.domain) : u.1 / (Q : ℝ) ∈ T.domain := by
    rw [T.mem_domain_iff]
    have hu := T_Q.mem_domain_iff.mp u.2
    rw [hTQ_len, Nat.cast_mul, ← hT_len] at hu
    exact ⟨div_nonneg hu.1 hQpos.le, (div_lt_iff₀ hQpos).mpr (by linarith [hu.2])⟩
  let e : T.domain ≃ₜ T_Q.domain :=
    { toFun := fun x ↦ ⟨(Q : ℝ) * x.1, hDom_mul x⟩
      invFun := fun u ↦ ⟨u.1 / (Q : ℝ), hDom_div u⟩
      left_inv := fun x ↦ Subtype.ext (mul_div_cancel_left₀ x.1 hQpos.ne')
      right_inv := fun u ↦ Subtype.ext (mul_div_cancel₀ u.1 hQpos.ne')
      continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.div_const _).subtype_mk _ }
  have hsemi : Function.Semiconj e
      (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
      (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain) :=
    fun x ↦ Subtype.ext (hconj_Q x.1 x.2).symm
  have hsemi_symm : Function.Semiconj e.symm
      (MapsTo.restrict T_Q T_Q.domain T_Q.domain T_Q.mapsTo_domain)
      (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) := fun u ↦ by
    have h1 := congrArg e.symm (hsemi (e.symm u))
    simpa [e.apply_symm_apply, e.symm_apply_apply] using h1.symm
  have hmp_symm : MeasurePreserving e.symm
      (volume.comap (Subtype.val : T_Q.domain → ℝ))
      ((Q : ℝ≥0∞) • volume.comap (Subtype.val : T.domain → ℝ)) := by
    refine ⟨e.symm.continuous.measurable, Measure.ext fun A hAm ↦ ?_⟩
    have hval_T := MeasurableEmbedding.subtype_coe T.measurableSet_domain
    have hval_Q := MeasurableEmbedding.subtype_coe T_Q.measurableSet_domain
    rw [Measure.map_apply e.symm.continuous.measurable hAm,
      hval_Q.comap_apply, smul_apply, smul_eq_mul, hval_T.comap_apply]
    have hpre_eq : Subtype.val '' (e.symm ⁻¹' A) = (((Q : ℝ)⁻¹ * ·) ⁻¹' (Subtype.val '' A)) := by
      ext u; simp only [mem_image, mem_preimage]
      refine ⟨fun ⟨⟨u', hu'⟩, hA, hu'eq⟩ ↦ ?_, ?_⟩
      · refine ⟨e.symm ⟨u', hu'⟩, hA, ?_⟩
        dsimp only at hu'eq
        dsimp [e]; rw [hu'eq, div_eq_inv_mul]
      · rintro ⟨x, hxA, hx_eq⟩
        have hu_eq : u = (Q : ℝ) * x.1 := by
          have := congrArg ((Q : ℝ) * ·) hx_eq
          simpa [mul_inv_cancel_left₀ hQpos.ne'] using this.symm
        refine ⟨e x, ?_, hu_eq.symm⟩
        simpa [e.symm_apply_apply] using hxA
    rw [hpre_eq, Real.volume_preimage_mul_left (inv_ne_zero hQpos.ne'), inv_inv, abs_of_pos hQpos,
      ENNReal.ofReal_natCast]
  have hErgDom_smul : Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
      ((Q : ℝ≥0∞) • volume.comap (Subtype.val : T.domain → ℝ)) :=
    hmp_symm.ergodic_of_ergodic_semiconj hErgDom_Q
      ((T.measurable_coe.comp measurable_subtype_coe).subtype_mk) hsemi_symm
  have hErgDom : Ergodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain)
      (volume.comap (Subtype.val : T.domain → ℝ)) :=
    ergodic_of_smul (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top Q) hErgDom_smul
  have hErg_T : Ergodic (T : ℝ → ℝ) (volume.restrict T.domain) :=
    (measurePreserving_subtype_coe T.measurableSet_domain).ergodic_of_ergodic_semiconj hErgDom
      T.measurable_coe fun _ ↦ rfl
  have hUE_T : IsUniquelyErgodic (MapsTo.restrict T T.domain T.domain T.mapsTo_domain) :=
    (e.isUniquelyErgodic_iff_of_semiconj hsemi).mpr hUE_Q
  have hprob_T : IsProbabilityMeasure
      (((k : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ))) := ⟨by
    rw [smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe T.measurableSet_domain).comap_apply,
      image_univ, Subtype.range_coe, T.domain_def, hT_len, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by
        exact_mod_cast (hT_len ▸ T.totalLength_pos : (0 : ℝ) < k).ne')) (ENNReal.natCast_ne_top k)]⟩
  have hUEM_T : hUE_T.uniqueErgodicMeasure =
      ((k : ℝ≥0∞)⁻¹) • (volume.comap (Subtype.val : T.domain → ℝ)) :=
    (hUE_T.eq_uniqueErgodicMeasure (hErgDom.toMeasurePreserving.smul_measure _) hprob_T).symm
  exact ⟨hErg_Q, hErgDom_Q, ⟨hUE_Q, hUEM_Q⟩, hErg_T, hErgDom, ⟨hUE_T, hUEM_T⟩⟩

/-- Pullback of ergodicity along a measure-preserving a.e. conjugacy `(Φ, Φ_inv)` from `T` on
`volume.restrict T.domain` to `P.dissipativeEdgeMap α` on `infSkyscraper P α`. -/
theorem ergodic_dissipativeEdgeMap_of_conj {Sq : Type*} [Finite Sq] [MeasurableSpace Sq]
    [MeasurableSingletonClass Sq] (P : DissipativeSystem Sq) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) (hne : P.openBarrierSet.Nonempty) {d : ℕ}
    (T : Dynamics.IntervalExchange d) {Φ : Sq × ℝ → ℝ} {Φ_inv : ℝ → Sq × ℝ}
    (hmp_Φ_inv : MeasurePreserving Φ_inv (volume.restrict T.domain)
      ((Measure.count.prod volume).restrict (infSkyscraper P α)))
    (hconj : ∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)),
      Φ (P.dissipativeEdgeMap α q) = T (Φ q))
    (hinv1 : ∀ᵐ q ∂((Measure.count.prod volume).restrict (infSkyscraper P α)), Φ_inv (Φ q) = q)
    (hinv2 : ∀ᵐ x ∂(volume.restrict T.domain), Φ (Φ_inv x) = x)
    (hErg_T : Ergodic (T : ℝ → ℝ) (volume.restrict T.domain)) :
    Ergodic (P.dissipativeEdgeMap α)
      ((Measure.count.prod volume).restrict (infSkyscraper P α)) := by
  let μ_sky := (Measure.count.prod volume).restrict (infSkyscraper P α)
  let μ_T := volume.restrict T.domain
  have hmp_F : MeasurePreserving (P.dissipativeEdgeMap α) μ_sky μ_sky :=
    measurePreserving_dissipativeEdgeMap_infSkyscraper P hα0 hα hne
  refine ⟨hmp_F, ⟨fun s hs hpre ↦ ?_⟩⟩
  let t : Set ℝ := Φ_inv ⁻¹' s
  have ht_nm : NullMeasurableSet t μ_T := hs.preimage hmp_Φ_inv.quasiMeasurePreserving
  have hinv_conj : ∀ᵐ x ∂μ_T, Φ_inv (T x) = P.dissipativeEdgeMap α (Φ_inv x) := by
    filter_upwards [hinv2, hmp_Φ_inv.quasiMeasurePreserving.ae hconj,
      hmp_Φ_inv.quasiMeasurePreserving.ae (hmp_F.quasiMeasurePreserving.ae hinv1)]
      with x hx2 hxconj hx1
    have h1 : Φ (P.dissipativeEdgeMap α (Φ_inv x)) = T x := by rw [hxconj, hx2]
    rw [← h1, hx1]
  have ht_ae : T ⁻¹' t =ᵐ[μ_T] t := by
    filter_upwards [hinv_conj, hmp_Φ_inv.quasiMeasurePreserving.ae hpre] with x hx hpx
    change (Φ_inv (T x) ∈ s) ↔ (Φ_inv x ∈ s)
    rw [hx]; exact hpx
  rcases hErg_T.measure_self_or_compl_eq_zero ht_nm ht_ae with h0 | h0
  · rw [Filter.eventuallyEmptyOrUniv_iff]; right
    rw [ae_iff, show { q | ¬ q ∉ s } = s from by ext; simp]
    rwa [hmp_Φ_inv.measure_preimage hs] at h0
  · rw [Filter.eventuallyEmptyOrUniv_iff]; left
    rw [ae_iff]
    rw [show tᶜ = Φ_inv ⁻¹' sᶜ from rfl, hmp_Φ_inv.measure_preimage hs.compl] at h0
    exact h0

end ErgodicTransfer

end Papers.arxiv_2404_00078
