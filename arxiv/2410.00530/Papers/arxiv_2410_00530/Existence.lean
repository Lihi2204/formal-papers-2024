module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.LaxOleinik

/-!
# Existence of Solutions via the Asymptotic Lax–Oleinik Operator

This module proves that the asymptotic discounted Lax–Oleinik operator `T^∞` maps any
supersolution of the (discounted) global Eikonal equation `(𝒢_lam)` to a solution (Theorem 3.6),
establishes the projection and domination properties of `T^∞` onto subsolutions and solutions
(Remark 3.7), and deduces the general existence and characterization corollary for `lam > 0` and
`lam = 0` (Corollary 3.8), following Section 3.1 of Lê and Tapia-García (`arXiv:2410.00530v1`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».isSolution_laxOleinikInftyENN_of_isSupersolution`,
  `isRealSolution_toReal_laxOleinikInftyENN_of_isSupersolution`,
  `isRealSolution_laxOleinikInfty_of_isRealSupersolution`: Theorem 3.6.
- `Papers.«arxiv-2410.00530».isRealSubsolution_laxOleinikInfty_of_isGLB`,
  `laxOleinikInfty_eq_self_of_isRealSubsolution`, `laxOleinikInftyENN_eq_self_of_isSubsolution`,
  `laxOleinikInfty_idem_of_isGLB`, `le_laxOleinikInfty_of_isRealSubsolution_of_le`,
  `le_laxOleinikInftyENN_of_isSubsolution_of_le`: Remark 3.7 projection and domination API.
- `Papers.«arxiv-2410.00530».exists_isRealSolution_of_pos`, `exists_isSolution_of_pos`,
  `exists_isRealSolution_zero_of_hasCriticalDecaySeq`,
  `exists_isSolution_zero_of_hasCriticalDecaySeq`,
  `exists_isRealSolution_zero_iff_hasCriticalDecaySeq`,
  `exists_isSolution_zero_iff_hasCriticalDecaySeq`: Corollary 3.8.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 3.1
(`\label{subsec: exist}`): Theorem `\label{thm: existence}`, Remark `\label{rmk: projection}`,
Corollary `\label{thm.exists.full}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section Helpers

private lemma dist_le_sum_range {X : Type*} [MetricSpace X] (γ : ℕ → X) (m : ℕ) :
    dist (γ 0) (γ m) ≤ ∑ j ∈ Finset.range m, dist (γ j) (γ (j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [ih, dist_triangle (γ 0) (γ m) (γ (m + 1))]

private lemma ofReal_div_dist_le_globalSlope {X : Type*} [MetricSpace X] (v : X → ℝ)
    {x y : X} (hyx : y ≠ x) :
    ENNReal.ofReal ((v x - v y) / dist x y) ≤ globalSlope (fun z ↦ (v z : EReal)) x := by
  rw [ENNReal.ofReal_div_of_pos (dist_pos.2 hyx.symm), ← edist_dist, globalSlope_coe]
  exact le_iSup₂_of_le y hyx le_rfl

private lemma ofReal_le_of_forall_pos_lt_sub {a : ℝ} {S : ℝ≥0∞} (ha : 0 < a)
    (h : ∀ ρ, 0 < ρ → ρ < a → ENNReal.ofReal (a - ρ) ≤ S) : ENNReal.ofReal a ≤ S := by
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  · rw [← ENNReal.ofReal_toReal hS]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    let ρ : ℝ := min ((a - S.toReal) / 2) (a / 2)
    have hρ_pos : 0 < ρ := lt_min (by linarith) (half_pos ha)
    have hρ_lt : ρ < a := (min_le_right _ _).trans_lt (half_lt_self ha)
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      ((h ρ hρ_pos hρ_lt).trans_eq (ENNReal.ofReal_toReal hS).symm)
    have hρ_le : ρ ≤ (a - S.toReal) / 2 := min_le_left _ _
    linarith

private lemma ofReal_le_of_forall_pos_sub_mul {b c : ℝ} (hc : 0 < c) {S : ℝ≥0∞}
    (h : ∀ σ > 0, ENNReal.ofReal (b - σ * c) ≤ S) : ENNReal.ofReal b ≤ S := by
  by_cases hb : b ≤ 0
  · rw [ENNReal.ofReal_eq_zero.2 hb]; exact bot_le
  · push Not at hb
    refine ofReal_le_of_forall_pos_lt_sub hb fun ρ hρ _ ↦ ?_
    simpa [div_mul_cancel₀ ρ hc.ne'] using h (ρ / c) (div_pos hρ hc)

private lemma sum_running_cost_ge {X : Type*} [MetricSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} (γ : ℕ → X) (M : ℕ) {c : ℝ} (hc : ∀ j < M, c ≤ ℓ (γ j)) :
    c / lam * (1 - (discountProd lam γ M)⁻¹) ≤
      ∑ j ∈ Finset.range M, ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1) := by
  have htele := discountProd_tele_sum hlam.le γ M
  have hsum_eq : c / lam * (1 - (discountProd lam γ M)⁻¹) =
      ∑ j ∈ Finset.range M, c * (dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1)) := by
    rw [← Finset.mul_sum, ← htele]; field_simp [hlam.ne']
  rw [hsum_eq]; refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_range.1 hj))
    (div_nonneg dist_nonneg (discountProd_pos hlam.le γ (j + 1)).le)

end Helpers

section ExistenceTheorem

variable {X : Type*} [MetricSpace X]

/-! ### Solutions generated by the asymptotic Lax–Oleinik operator on supersolutions -/

/-- If `0 ≤ lam`, `ℓ : X → ℝ` is lower semicontinuous and nonnegative, and `u : X → ℝ≥0∞` is a
supersolution of the (discounted) global Eikonal equation, then `laxOleinikInftyENN lam ℓ u` is a
solution. -/
theorem isSolution_laxOleinikInftyENN_of_isSupersolution {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞}
    (hu : IsSupersolution lam ℓ u) : IsSolution lam ℓ (laxOleinikInftyENN lam ℓ u) := by
  classical
  obtain ⟨hu_lsc, hu_inf, hu_super⟩ := isSupersolution_iff.1 hu
  obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.1 (hu_inf ▸ ENNReal.zero_lt_top : (⨅ x, u x) < ⊤)
  have hproper : ∃ y, u y ≠ ⊤ := ⟨y₀, hy₀.ne⟩
  set vENN : X → ℝ≥0∞ := laxOleinikInftyENN lam ℓ u
  have hvENN_ne_top (z : X) : vENN z ≠ ⊤ := (laxOleinikInftyENN_lt_top hproper z).ne
  have hvENN_inf : (⨅ z, vENN z) = 0 :=
    le_antisymm ((iInf_mono (laxOleinikInftyENN_le_self lam ℓ u)).trans_eq hu_inf) bot_le
  have hv_sub : IsSubsolution lam ℓ vENN :=
    (isSubsolution_iff_laxOleinikENN_eq_and_iInf hlam hℓ0).2
      ⟨laxOleinikENN_laxOleinikInftyENN lam ℓ u, hvENN_inf⟩
  let v : X → ℝ := fun z ↦ (vENN z).toReal
  have hv_real_sub : IsRealSubsolution lam ℓ v := hv_sub.isRealSubsolution_toReal hlam
  have hv_nn (z : X) : 0 ≤ v z := hv_real_sub.nonneg z
  have hv_ofReal (z : X) : ENNReal.ofReal (v z) = vENN z := ENNReal.ofReal_toReal (hvENN_ne_top z)
  refine isSolution_iff.2 ⟨hv_sub, isSupersolution_iff.2 ⟨hv_sub.lowerSemicontinuous, hvENN_inf,
    fun x ↦ ?_⟩⟩
  rcases eq_or_lt_of_le (hℓ0 x) with hℓx0 | hℓx_pos
  · rw [← hℓx0, ENNReal.ofReal_zero]; exact bot_le
  by_cases hcase1 : vENN x = u x
  · exact (hu_super x).trans (add_le_add (mul_le_mul_of_nonneg_left hcase1.symm.le zero_le)
      (globalSlopeENN_le_of_eq_and_le (laxOleinikInftyENN_le_self lam ℓ u) hcase1))
  have hv_lt_u : vENN x < u x := lt_of_le_of_ne (laxOleinikInftyENN_le_self lam ℓ u x) hcase1
  have hrhs_eq : ENNReal.ofReal lam * vENN x + globalSlopeENN vENN x =
      ENNReal.ofReal (lam * v x) + globalSlope (fun z ↦ (v z : EReal)) x := by
    rw [ENNReal.ofReal_mul hlam, hv_ofReal x, globalSlope_toReal_eq_globalSlopeENN hvENN_ne_top x]
  rw [hrhs_eq]
  let T_seq (n : ℕ) : ℝ := ((laxOleinikENN lam ℓ)^[n + 1] u x).toReal
  have hT_tendsto : Tendsto T_seq atTop (𝓝 (v x)) :=
    (tendsto_add_atTop_iff_nat 1).2
      ((tendsto_toReal_iterate_laxOleinikENN_and_fixedPoint hlam hℓ0 hproper).1 x)
  have h1_div_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let T_plus (n : ℕ) : ℝ := T_seq n + 1 / ((n : ℝ) + 1)
  have hT_plus_tendsto : Tendsto T_plus atTop (𝓝 (v x)) := by
    simpa [T_plus] using hT_tendsto.add h1_div_tendsto
  have hex_path (n : ℕ) : ∃ γ : {γ : ℕ → X // γ 0 = x},
      laxStepCostENN lam ℓ u (n + 1) γ.1 < ENNReal.ofReal (T_plus n) := by
    rw [← iInf_lt_iff, ← iterate_laxOleinikENN_eq_iInf hlam hℓ0 u (n + 1) x,
      ← ENNReal.ofReal_toReal (iterate_laxOleinikENN_succ_lt_top hproper n x).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg
      (by positivity))).2 (lt_add_of_pos_right (T_seq n) (by positivity))
  let γ (n : ℕ) : ℕ → X := (Classical.choose (hex_path n)).1
  have hγ0 (n : ℕ) : γ n 0 = x := (Classical.choose (hex_path n)).2
  have hγ_cost (n : ℕ) : laxStepCostENN lam ℓ u (n + 1) (γ n) < ENNReal.ofReal (T_plus n) :=
    Classical.choose_spec (hex_path n)
  have hu_end_ne_top (n : ℕ) : u (γ n (n + 1)) ≠ ⊤ := by
    intro htop
    have hcost := hγ_cost n
    rw [laxStepCostENN_def, htop, ENNReal.top_div_of_lt_top ENNReal.ofReal_lt_top, top_add] at hcost
    exact lt_irrefl ⊤ (hcost.trans ENNReal.ofReal_lt_top)
  let u_end (n : ℕ) : ℝ := (u (γ n (n + 1))).toReal
  have hu_end_ofReal (n : ℕ) : ENNReal.ofReal (u_end n) = u (γ n (n + 1)) :=
    ENNReal.ofReal_toReal (hu_end_ne_top n)
  have happrox (n : ℕ) :
      u_end n / discountProd lam (γ n) (n + 1) +
        ∑ j ∈ Finset.range (n + 1),
          ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) / discountProd lam (γ n) (j + 1) ≤
        T_plus n := by
    have hpos : 0 ≤ T_plus n := add_nonneg ENNReal.toReal_nonneg (by positivity)
    refine (ENNReal.ofReal_le_ofReal_iff hpos).1 ?_
    have h1 : 0 ≤ u_end n / discountProd lam (γ n) (n + 1) :=
      div_nonneg ENNReal.toReal_nonneg (discountProd_pos hlam (γ n) (n + 1)).le
    have h2 (j : ℕ) : 0 ≤ ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) /
        discountProd lam (γ n) (j + 1) :=
      div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (discountProd_pos hlam (γ n) (j + 1)).le
    rw [ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ ↦ h2 j),
      ENNReal.ofReal_div_of_pos (discountProd_pos hlam (γ n) (n + 1)), hu_end_ofReal n,
      ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ h2 j), ← laxStepCostENN_def]
    exact (hγ_cost n).le
  let ε_set (n : ℕ) : Finset ℝ := (Finset.range (n + 2)).image (fun i ↦ dist x (γ n i))
  have hε_nonempty (n : ℕ) : (ε_set n).Nonempty :=
    ⟨dist x (γ n 0), Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩
  let ε_seq (n : ℕ) : ℝ := (ε_set n).max' (hε_nonempty n)
  have hdist_le_ε (n i : ℕ) (hi : i ≤ n + 1) : dist x (γ n i) ≤ ε_seq n :=
    (ε_set n).le_max' _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
  have hε_nonneg (n : ℕ) : 0 ≤ ε_seq n := dist_nonneg.trans (hdist_le_ε n 0 (Nat.zero_le _))
  by_cases hcase21 : ∀ δ > 0, ∃ᶠ n in atTop, ε_seq n < δ
  · have hex_sub (k m : ℕ) : ∃ n, m < n ∧ ε_seq n < 1 / ((k : ℝ) + 1) := by
      obtain ⟨n, hn_ge, hn_lt⟩ := Filter.frequently_atTop.1
        (hcase21 (1 / ((k : ℝ) + 1)) (by positivity)) (m + 1)
      exact ⟨n, Nat.lt_of_succ_le hn_ge, hn_lt⟩
    let next (k m : ℕ) : ℕ := Classical.choose (hex_sub k m)
    let φ : ℕ → ℕ := fun k ↦ Nat.rec (next 0 0) (fun j m ↦ next (j + 1) m) k
    have hφ_zero : φ 0 = next 0 0 := rfl
    have hφ_succ (k : ℕ) : φ (k + 1) = next (k + 1) (φ k) := rfl
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      rw [hφ_succ]; exact (Classical.choose_spec (hex_sub (k + 1) (φ k))).1
    have hε_φ_lt (k : ℕ) : ε_seq (φ k) < 1 / ((k : ℝ) + 1) := by
      cases k with
      | zero => rw [hφ_zero]; exact (Classical.choose_spec (hex_sub 0 0)).2
      | succ k => rw [hφ_succ]; exact (Classical.choose_spec (hex_sub (k + 1) (φ k))).2
    have hε_φ_tendsto : Tendsto (fun k ↦ ε_seq (φ k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1_div_tendsto
        (fun k ↦ hε_nonneg (φ k)) fun k ↦ (hε_φ_lt k).le
    have hγ_end_tendsto : Tendsto (fun k ↦ γ (φ k) (φ k + 1)) atTop (𝓝 x) :=
      Metric.tendsto_atTop.2 fun δ hδ ↦ eventually_atTop.1 <| by
        filter_upwards [hε_φ_tendsto.eventually (gt_mem_nhds hδ)] with k hk
        rw [dist_comm]; exact (hdist_le_ε (φ k) (φ k + 1) le_rfl).trans_lt hk
    have hT_φ_tendsto : Tendsto (fun k ↦ T_plus (φ k)) atTop (𝓝 (v x)) :=
      hT_plus_tendsto.comp hφ_strict.tendsto_atTop
    have hnot_freq_u_le : ¬ ∃ᶠ k in atTop, u_end (φ k) ≤ T_plus (φ k) := by
      intro hfreq
      have hex_a : ∃ a : ℝ, v x < a ∧ ENNReal.ofReal a < u x := by
        by_cases hux : u x = ⊤
        · exact ⟨v x + 1, lt_add_one _, hux ▸ ENNReal.ofReal_lt_top⟩
        · have hv_lt : v x < (u x).toReal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hv_nn x)).1
            ((hv_ofReal x).trans_lt (hv_lt_u.trans_eq (ENNReal.ofReal_toReal hux).symm))
          exact ⟨(v x + (u x).toReal) / 2, by linarith,
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hv_nn x])).2 (by linarith)).trans_eq
              (ENNReal.ofReal_toReal hux)⟩
      obtain ⟨a, hva, hau⟩ := hex_a
      have hev1 : ∀ᶠ k in atTop, a < u_end (φ k) := by
        filter_upwards [hγ_end_tendsto.eventually ((lowerSemicontinuousAt_iff.1
          (lowerSemicontinuous_iff.1 hu_lsc x)) (ENNReal.ofReal a) hau)] with k hk
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ((hv_nn x).trans hva.le)).1
          (hk.trans_eq (hu_end_ofReal (φ k)).symm)
      have hev2 : ∀ᶠ k in atTop, T_plus (φ k) < a := hT_φ_tendsto.eventually (gt_mem_nhds hva)
      obtain ⟨k, hle, hgt, hlt⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
      linarith
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · refine (hnot_freq_u_le (Frequently.of_forall fun k ↦ ?_)).elim
      have hap := happrox (φ k)
      rw [discountProd_zero_lam, div_one] at hap
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
        div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (by simp))).trans hap
    · have hle_lam : ℓ x ≤ lam * v x := by
        by_contra! hlt
        let ρ : ℝ := (ℓ x - lam * v x) / 2
        have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1
          ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x))
            (ℓ x - ρ) (by linarith))
        have hev_step : ∀ᶠ k in atTop,
            (ℓ x - ρ) / lam + (discountProd lam (γ (φ k)) (φ k + 1))⁻¹ *
              (u_end (φ k) - (ℓ x - ρ) / lam) ≤ T_plus (φ k) := by
          filter_upwards [hε_φ_tendsto.eventually (gt_mem_nhds hδ_pos)] with k hε_lt
          have hsum_ge := sum_running_cost_ge hlam_pos (γ (φ k)) (φ k + 1) (c := ℓ x - ρ)
            fun j hj ↦ (hδ_ball (by
              rw [dist_comm]; exact (hdist_le_ε (φ k) j (by omega)).trans_lt hε_lt)).le
          have hap := happrox (φ k)
          have hdiv : u_end (φ k) / discountProd lam (γ (φ k)) (φ k + 1) =
              (discountProd lam (γ (φ k)) (φ k + 1))⁻¹ * u_end (φ k) := div_eq_inv_mul _ _
          linarith
        have hev_bound : ∀ᶠ k in atTop, (ℓ x - ρ) / lam ≤ T_plus (φ k) := by
          filter_upwards [Filter.not_frequently.1 hnot_freq_u_le, hev_step] with k hnot_le hst
          set A : ℝ := (discountProd lam (γ (φ k)) (φ k + 1))⁻¹
          have hA_nn : 0 ≤ A := inv_nonneg.2 (discountProd_pos hlam_pos.le _ _).le
          have hA_le_one : A ≤ 1 := inv_le_one_of_one_le₀ (one_le_discountProd hlam_pos.le _ _)
          have hu_ge : 0 ≤ u_end (φ k) - (ℓ x - ρ) / lam := by
            by_contra! hneg
            exact hnot_le (by linarith [mul_le_mul_of_nonpos_right hA_le_one hneg.le])
          linarith [mul_nonneg hA_nn hu_ge]
        have hv_ge : (ℓ x - ρ) / lam ≤ v x := ge_of_tendsto hT_φ_tendsto hev_bound
        have := (div_le_iff₀ hlam_pos).1 hv_ge
        dsimp [ρ] at this; linarith
      exact (ENNReal.ofReal_le_ofReal hle_lam).trans le_self_add
  · push Not at hcase21
    obtain ⟨r, hr_pos, hr_ev⟩ := hcase21
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hr_ev
    refine ofReal_le_of_forall_pos_lt_sub hℓx_pos fun ρ hρ_pos hρ_lt ↦ ?_
    have hℓρ_pos : 0 < ℓ x - ρ := sub_pos.2 hρ_lt
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.1
      ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x))
        (ℓ x - ρ) (by linarith))
    let δ : ℝ := min (δ₀ / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hr_pos)
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
    have hex_exit {n : ℕ} (hn : N₀ ≤ n) : ∃ i, i ≤ n + 1 ∧ δ < dist x (γ n i) := by
      obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.1 ((ε_set n).max'_mem (hε_nonempty n))
      exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.1 hi_mem),
        hi_eq.symm ▸ hδ_lt_r.trans_le (hN₀ n hn)⟩
    let m (n : ℕ) : ℕ := if hn : N₀ ≤ n then Nat.find (hex_exit hn) else 0
    have hm_spec {n : ℕ} (hn : N₀ ≤ n) : m n ≤ n + 1 ∧ δ < dist x (γ n (m n)) ∧
        (∀ j < m n, dist x (γ n j) ≤ δ) ∧ γ n (m n) ≠ x := by
      have hm_eq : m n = Nat.find (hex_exit hn) := dite_eq_left_of_eq_true (eq_true hn)
      have hspec := Nat.find_spec (hex_exit hn)
      refine ⟨hm_eq ▸ hspec.1, hm_eq ▸ hspec.2, fun j hj ↦ ?_, fun heq ↦ ?_⟩
      · rw [hm_eq] at hj
        by_contra! hgt
        exact Nat.find_min (hex_exit hn) hj ⟨(hj.trans_le hspec.1).le, hgt⟩
      · have hd : δ < dist x (γ n (m n)) := hm_eq ▸ hspec.2
        rw [heq, dist_self] at hd; linarith
    have hsplit_real {n : ℕ} (hn : N₀ ≤ n) :
        v (γ n (m n)) / discountProd lam (γ n) (m n) +
          ∑ j ∈ Finset.range (m n),
            ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) / discountProd lam (γ n) (j + 1) ≤
          T_plus n := by
      have hmn_le := (hm_spec hn).1
      have hpos : 0 ≤ T_plus n := add_nonneg ENNReal.toReal_nonneg (by positivity)
      refine (ENNReal.ofReal_le_ofReal_iff hpos).1 ?_
      have hDm_pos := discountProd_pos hlam (γ n) (m n)
      have h1 : 0 ≤ v (γ n (m n)) / discountProd lam (γ n) (m n) :=
        div_nonneg (hv_nn _) hDm_pos.le
      have h2 (j : ℕ) : 0 ≤ ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) /
          discountProd lam (γ n) (j + 1) :=
        div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (discountProd_pos hlam (γ n) (j + 1)).le
      rw [ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ ↦ h2 j),
        ENNReal.ofReal_div_of_pos hDm_pos, hv_ofReal,
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ h2 j), add_comm]
      have htail : vENN (γ n (m n)) ≤
          laxStepCostENN lam ℓ u (n + 1 - m n) (fun k ↦ γ n (m n + k)) := by
        refine (laxOleinikInftyENN_le_iterate lam ℓ u (n + 1 - m n) (γ n (m n))).trans ?_
        rw [iterate_laxOleinikENN_eq_iInf hlam hℓ0 u (n + 1 - m n) (γ n (m n))]
        exact iInf_le (fun η : {η : ℕ → X // η 0 = γ n (m n)} ↦
          laxStepCostENN lam ℓ u (n + 1 - m n) η.1) ⟨fun k ↦ γ n (m n + k), by simp⟩
      exact (add_le_add le_rfl (ENNReal.div_le_div_right htail _)).trans
        ((laxStepCostENN_split hlam ℓ u (γ n) hmn_le).symm.trans_le (hγ_cost n).le)
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
      refine ofReal_le_of_forall_pos_sub_mul (inv_pos.2 hδ_pos) fun σ hσ ↦ ?_
      obtain ⟨n, hn_ge, hTn_lt⟩ := ((eventually_ge_atTop N₀).and
        (hT_plus_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (v x) hσ)))).exists
      obtain ⟨_, hm_dist, hm_lt_δ, hm_ne⟩ := hm_spec hn_ge
      have hsp := hsplit_real hn_ge
      simp only [discountProd_zero_lam, div_one] at hsp
      have hsum_ge : (ℓ x - ρ) * dist x (γ n (m n)) ≤
          ∑ j ∈ Finset.range (m n), ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) := by
        have hd_le : dist x (γ n (m n)) ≤
            ∑ j ∈ Finset.range (m n), dist (γ n j) (γ n (j + 1)) :=
          hγ0 n ▸ dist_le_sum_range (γ n) (m n)
        calc (ℓ x - ρ) * dist x (γ n (m n))
            ≤ (ℓ x - ρ) * ∑ j ∈ Finset.range (m n), dist (γ n j) (γ n (j + 1)) :=
              mul_le_mul_of_nonneg_left hd_le hℓρ_pos.le
          _ = ∑ j ∈ Finset.range (m n), (ℓ x - ρ) * dist (γ n j) (γ n (j + 1)) :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ j ∈ Finset.range (m n), ℓ (γ n j) * dist (γ n j) (γ n (j + 1)) :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ((hδ₀_ball (by
                rw [dist_comm]
                exact (hm_lt_δ j (Finset.mem_range.1 hj)).trans_lt hδ_lt_δ₀)).le) dist_nonneg
      have hd_pos : 0 < dist x (γ n (m n)) := hδ_pos.trans hm_dist
      have hdiv_le : ℓ x - ρ - σ * δ⁻¹ ≤ (v x - v (γ n (m n))) / dist x (γ n (m n)) := by
        have hσ_div : σ / dist x (γ n (m n)) ≤ σ * δ⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left
            (inv_anti₀ hδ_pos hm_dist.le) hσ.le
        have h1 : ℓ x - ρ - σ / dist x (γ n (m n)) ≤
            (v x - v (γ n (m n))) / dist x (γ n (m n)) := by
          rw [le_div_iff₀ hd_pos, sub_mul, div_mul_cancel₀ σ hd_pos.ne']; linarith
        linarith
      exact (ENNReal.ofReal_le_ofReal hdiv_le).trans (ofReal_div_dist_le_globalSlope v hm_ne)
    · have hc_pos : 0 < lam + 1 / δ := by positivity
      refine ofReal_le_of_forall_pos_sub_mul hc_pos fun σ hσ ↦ ?_
      have heq38 {n : ℕ} (hn : N₀ ≤ n) :
          (discountProd lam (γ n) (m n))⁻¹ * v (γ n (m n)) +
            (ℓ x - ρ) / lam * (1 - (discountProd lam (γ n) (m n))⁻¹) ≤
            T_plus n := by
        obtain ⟨_, _, hm_lt_δ, _⟩ := hm_spec hn
        have hsum_ge := sum_running_cost_ge hlam_pos (γ n) (m n) (c := ℓ x - ρ) fun j hj ↦
          (hδ₀_ball (by rw [dist_comm]; exact (hm_lt_δ j hj).trans_lt hδ_lt_δ₀)).le
        have hsp := hsplit_real hn
        have hdiv : v (γ n (m n)) / discountProd lam (γ n) (m n) =
            (discountProd lam (γ n) (m n))⁻¹ * v (γ n (m n)) := div_eq_inv_mul _ _
        linarith
      have hchao {n : ℕ} (hn : N₀ ≤ n) :
          0 < 1 - (discountProd lam (γ n) (m n))⁻¹ ∧
            lam / (1 - (discountProd lam (γ n) (m n))⁻¹) ≤ lam + 1 / dist x (γ n (m n)) ∧
            lam / (1 - (discountProd lam (γ n) (m n))⁻¹) ≤ lam + 1 / δ := by
        set A : ℝ := (discountProd lam (γ n) (m n))⁻¹
        have hm_dist := (hm_spec hn).2.1
        have hd_pos : 0 < dist x (γ n (m n)) := hδ_pos.trans hm_dist
        have h1d_pos : 0 < 1 + lam * dist x (γ n (m n)) := by positivity
        have hD_ge : 1 + lam * dist x (γ n (m n)) ≤ discountProd lam (γ n) (m n) := by
          simpa [hγ0 n] using one_add_mul_dist_le_discountProd hlam_pos.le (γ n) (m n)
        have hA_le : A ≤ (1 + lam * dist x (γ n (m n)))⁻¹ := inv_anti₀ h1d_pos hD_ge
        have h1A_ge : lam * dist x (γ n (m n)) / (1 + lam * dist x (γ n (m n))) ≤ 1 - A := by
          have heq : 1 - (1 + lam * dist x (γ n (m n)))⁻¹ =
              lam * dist x (γ n (m n)) / (1 + lam * dist x (γ n (m n))) := by
            field_simp [h1d_pos.ne']; ring
          linarith
        have hquot_pos : 0 < lam * dist x (γ n (m n)) / (1 + lam * dist x (γ n (m n))) :=
          by positivity
        have h1A_pos : 0 < 1 - A := hquot_pos.trans_le h1A_ge
        have hbound_d : lam / (1 - A) ≤ lam + 1 / dist x (γ n (m n)) := by
          calc lam / (1 - A)
              ≤ lam / (lam * dist x (γ n (m n)) / (1 + lam * dist x (γ n (m n)))) :=
                div_le_div_of_nonneg_left hlam_pos.le hquot_pos h1A_ge
            _ = lam + 1 / dist x (γ n (m n)) := by
                field_simp [hlam_pos.ne', hd_pos.ne', h1d_pos.ne']; ring
        exact ⟨h1A_pos, hbound_d,
          hbound_d.trans (add_le_add le_rfl (one_div_le_one_div_of_le hδ_pos hm_dist.le))⟩
      by_cases hcase221 : ∃ᶠ n in atTop, v x < v (γ n (m n))
      · obtain ⟨n, hlt_v, hn_ge, hTn_lt⟩ := (hcase221.and_eventually ((eventually_ge_atTop N₀).and
          (hT_plus_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (v x) hσ))))).exists
        have h38 := heq38 hn_ge
        obtain ⟨h1A_pos, _, hchao_δ⟩ := hchao hn_ge
        set A : ℝ := (discountProd lam (γ n) (m n))⁻¹
        have hA_pos : 0 < A := inv_pos.2 (discountProd_pos hlam_pos.le _ _)
        have h1A_ne : 1 - A ≠ 0 := h1A_pos.ne'
        have h1 : (ℓ x - ρ) / lam * (1 - A) ≤ (1 - A) * v x + σ := by
          nlinarith [mul_lt_mul_of_pos_left hlt_v hA_pos]
        have h2 : ℓ x - ρ ≤ lam * v x + σ * (lam / (1 - A)) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hlam_pos h1A_pos).le
          have hc1 : lam / (1 - A) * ((ℓ x - ρ) / lam * (1 - A)) = ℓ x - ρ := by
            field_simp [hlam_pos.ne', h1A_ne]
          have hc2 : lam / (1 - A) * ((1 - A) * v x + σ) =
              lam * v x + σ * (lam / (1 - A)) := by
            field_simp [h1A_ne]
          linarith
        have h3 : ℓ x - ρ - σ * (lam + 1 / δ) ≤ lam * v x := by
          linarith [mul_le_mul_of_nonneg_left hchao_δ hσ.le]
        exact (ENNReal.ofReal_le_ofReal h3).trans le_self_add
      · have hnot221 : ∀ᶠ n in atTop, v (γ n (m n)) ≤ v x := by
          filter_upwards [Filter.not_frequently.1 hcase221] with n hn using not_lt.1 hn
        obtain ⟨n, ⟨hn_ge, hTn_lt⟩, hvy_le⟩ := (((eventually_ge_atTop N₀).and
          (hT_plus_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right (v x) hσ)))).and
          hnot221).exists
        obtain ⟨_, hm_dist, _, hm_ne⟩ := hm_spec hn_ge
        have h38 := heq38 hn_ge
        obtain ⟨h1A_pos, hchao_d, hchao_δ⟩ := hchao hn_ge
        set A : ℝ := (discountProd lam (γ n) (m n))⁻¹
        have h1A_ne : 1 - A ≠ 0 := h1A_pos.ne'
        have hd_pos : 0 < dist x (γ n (m n)) := hδ_pos.trans hm_dist
        have h1 : ((ℓ x - ρ) / lam - v (γ n (m n))) * (1 - A) ≤
            (v x - v (γ n (m n))) + σ := by linarith
        have h2 : ℓ x - ρ - lam * v (γ n (m n)) ≤
            lam / (1 - A) * (v x - v (γ n (m n))) + σ * (lam / (1 - A)) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hlam_pos h1A_pos).le
          have hc1 : lam / (1 - A) * (((ℓ x - ρ) / lam - v (γ n (m n))) * (1 - A)) =
              ℓ x - ρ - lam * v (γ n (m n)) := by
            field_simp [hlam_pos.ne', h1A_ne]
          have hc2 : lam / (1 - A) * ((v x - v (γ n (m n))) + σ) =
              lam / (1 - A) * (v x - v (γ n (m n))) + σ * (lam / (1 - A)) := by ring
          linarith
        have hdiff_nn : 0 ≤ v x - v (γ n (m n)) := sub_nonneg.2 hvy_le
        have h3 : ℓ x - ρ - σ * (lam + 1 / δ) ≤
            lam * v x + (v x - v (γ n (m n))) / dist x (γ n (m n)) := by
          have hm1 := mul_le_mul_of_nonneg_right hchao_d hdiff_nn
          have hm2 := mul_le_mul_of_nonneg_left hchao_δ hσ.le
          have hexp : (lam + 1 / dist x (γ n (m n))) * (v x - v (γ n (m n))) =
              lam * v x - lam * v (γ n (m n)) +
                (v x - v (γ n (m n))) / dist x (γ n (m n)) := by ring
          linarith
        calc ENNReal.ofReal (ℓ x - ρ - σ * (lam + 1 / δ))
            ≤ ENNReal.ofReal (lam * v x + (v x - v (γ n (m n))) / dist x (γ n (m n))) :=
              ENNReal.ofReal_le_ofReal h3
          _ = ENNReal.ofReal (lam * v x) +
                ENNReal.ofReal ((v x - v (γ n (m n))) / dist x (γ n (m n))) :=
              ENNReal.ofReal_add (mul_nonneg hlam_pos.le (hv_nn x)) (div_nonneg hdiff_nn hd_pos.le)
          _ ≤ ENNReal.ofReal (lam * v x) + globalSlope (fun z ↦ (v z : EReal)) x :=
              add_le_add le_rfl (ofReal_div_dist_le_globalSlope v hm_ne)

/-- If `0 ≤ lam`, `ℓ : X → ℝ` is lower semicontinuous and nonnegative, and `u : X → ℝ≥0∞`
satisfies `IsSupersolution lam ℓ u`, then `x ↦ (laxOleinikInftyENN lam ℓ u x).toReal` satisfies
`IsRealSolution lam ℓ`. -/
theorem isRealSolution_toReal_laxOleinikInftyENN_of_isSupersolution {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞}
    (hu : IsSupersolution lam ℓ u) :
    IsRealSolution lam ℓ (fun x ↦ (laxOleinikInftyENN lam ℓ u x).toReal) := by
  have hsol := isSolution_laxOleinikInftyENN_of_isSupersolution hlam hℓ_lsc hℓ0 hu
  have hne : ∀ x, laxOleinikInftyENN lam ℓ u x ≠ ⊤ := ((isSolution_iff.1 hsol).1).ne_top
  have heq : (fun x ↦ ENNReal.ofReal (laxOleinikInftyENN lam ℓ u x).toReal) =
      laxOleinikInftyENN lam ℓ u := funext fun x ↦ ENNReal.ofReal_toReal (hne x)
  rw [← heq] at hsol
  exact (isSolution_ofReal_iff hlam (fun _ ↦ ENNReal.toReal_nonneg)).1 hsol

/-- If `0 ≤ lam`, `ℓ : X → ℝ` is lower semicontinuous and nonnegative, and `u : X → ℝ` satisfies
`IsRealSupersolution lam ℓ u`, then `laxOleinikInfty lam ℓ u` satisfies `IsRealSolution lam ℓ`. -/
theorem isRealSolution_laxOleinikInfty_of_isRealSupersolution {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ u : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hu : IsRealSupersolution lam ℓ u) : IsRealSolution lam ℓ (laxOleinikInfty lam ℓ u) := by
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ (isRealSupersolution_iff.1 hu).2.1.1 (mem_range_self x)
  have hdef : laxOleinikInfty lam ℓ u =
      fun x ↦ (laxOleinikInftyENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x).toReal :=
    funext (laxOleinikInfty_def lam ℓ u)
  rw [hdef]
  exact isRealSolution_toReal_laxOleinikInftyENN_of_isSupersolution hlam hℓ_lsc hℓ0
    ((isSupersolution_ofReal_iff hlam hu0).2 hu)

end ExistenceTheorem

section ProjectionAndExistenceCorollary

variable {X : Type*} [MetricSpace X]

/-! ### Projection onto subsolutions and domination properties -/

/-- For `0 ≤ lam`, nonnegative `ℓ : X → ℝ`, and any `f : X → ℝ` with `IsGLB (range f) 0`,
`laxOleinikInfty lam ℓ f` satisfies `IsRealSubsolution lam ℓ`. -/
theorem isRealSubsolution_laxOleinikInfty_of_isGLB {lam : ℝ} (hlam : 0 ≤ lam) {ℓ f : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hf : IsGLB (range f) 0) :
    IsRealSubsolution lam ℓ (laxOleinikInfty lam ℓ f) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ hf.1 (mem_range_self x)
  refine (isRealSubsolution_iff_laxOleinik_eq_and_isGLB hlam hℓ0).2
    ⟨laxOleinik_laxOleinikInfty hlam hℓ0 f, ⟨by
      rintro _ ⟨x, rfl⟩; exact laxOleinikInfty_nonneg lam ℓ f x, fun b hb ↦ hf.2 ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (hb (mem_range_self x)).trans (laxOleinikInfty_le_self lam ℓ hf0 x)

/-- For `0 ≤ lam` and nonnegative `ℓ`, every real-valued subsolution `u` is fixed by
`laxOleinikInfty lam ℓ`. -/
theorem laxOleinikInfty_eq_self_of_isRealSubsolution {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hu : IsRealSubsolution lam ℓ u) : laxOleinikInfty lam ℓ u = u := by
  have hT := ((isRealSubsolution_iff_laxOleinik_eq_and_isGLB hlam hℓ0).1 hu).1
  have hiter (n : ℕ) : (laxOleinik lam ℓ)^[n] u = u := Function.iterate_fixed hT n
  funext x
  exact tendsto_nhds_unique (tendsto_iterate_laxOleinik hlam hℓ0 hu.nonneg x)
    (tendsto_const_nhds.congr fun n ↦ (congrFun (hiter n) x).symm)

/-- For `0 ≤ lam` and nonnegative `ℓ`, every subsolution `u : X → ℝ≥0∞` is fixed by
`laxOleinikInftyENN lam ℓ`. -/
theorem laxOleinikInftyENN_eq_self_of_isSubsolution {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞} (hu : IsSubsolution lam ℓ u) :
    laxOleinikInftyENN lam ℓ u = u := by
  have hT := ((isSubsolution_iff_laxOleinikENN_eq_and_iInf hlam hℓ0).1 hu).1
  funext x; rw [laxOleinikInftyENN_def]
  simp [Function.iterate_fixed hT]

/-- For `0 ≤ lam` and nonnegative `ℓ`, `laxOleinikInfty lam ℓ` is idempotent on functions `f` with
`IsGLB (range f) 0`. -/
theorem laxOleinikInfty_idem_of_isGLB {lam : ℝ} (hlam : 0 ≤ lam) {ℓ f : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hf : IsGLB (range f) 0) :
    laxOleinikInfty lam ℓ (laxOleinikInfty lam ℓ f) = laxOleinikInfty lam ℓ f :=
  laxOleinikInfty_eq_self_of_isRealSubsolution hlam hℓ0
    (isRealSubsolution_laxOleinikInfty_of_isGLB hlam hℓ0 hf)

/-- For `0 ≤ lam` and nonnegative `ℓ`, every real-valued subsolution `u ≤ w` is dominated by
`laxOleinikInfty lam ℓ w`. -/
theorem le_laxOleinikInfty_of_isRealSubsolution_of_le {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u w : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hu : IsRealSubsolution lam ℓ u) (hle : u ≤ w) :
    u ≤ laxOleinikInfty lam ℓ w :=
  (laxOleinikInfty_eq_self_of_isRealSubsolution hlam hℓ0 hu).symm.trans_le
    (laxOleinikInfty_mono lam ℓ hle)

/-- For `0 ≤ lam` and nonnegative `ℓ`, every `[0, +∞]`-valued subsolution `u ≤ w` is dominated by
`laxOleinikInftyENN lam ℓ w`. -/
theorem le_laxOleinikInftyENN_of_isSubsolution_of_le {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) {u w : X → ℝ≥0∞} (hu : IsSubsolution lam ℓ u) (hle : u ≤ w) :
    u ≤ laxOleinikInftyENN lam ℓ w :=
  (laxOleinikInftyENN_eq_self_of_isSubsolution hlam hℓ0 hu).symm.trans_le
    (laxOleinikInftyENN_mono hle)

/-! ### Existence of solutions for `lam > 0` and `lam = 0` -/

/-- If `0 < lam`, `ℓ : X → ℝ` is lower semicontinuous, and `IsGLB (range ℓ) 0`, then the
discounted global Eikonal equation admits a finite real-valued solution. -/
theorem exists_isRealSolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    ∃ u : X → ℝ, IsRealSolution lam ℓ u :=
  ⟨laxOleinikInfty lam ℓ (fun x ↦ ℓ x / lam),
    isRealSolution_laxOleinikInfty_of_isRealSupersolution hlam.le hℓ_lsc
      (fun x ↦ hℓ_glb.1 (mem_range_self x)) (isRealSupersolution_div_lam hlam hℓ_lsc hℓ_glb)⟩

/-- If `0 < lam`, `ℓ : X → ℝ` is lower semicontinuous, and `IsGLB (range ℓ) 0`, then the
discounted global Eikonal equation admits a `[0, +∞]`-valued solution. -/
theorem exists_isSolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    ∃ u : X → ℝ≥0∞, IsSolution lam ℓ u :=
  ⟨laxOleinikInftyENN lam ℓ (fun x ↦ ENNReal.ofReal (ℓ x / lam)),
    isSolution_laxOleinikInftyENN_of_isSupersolution hlam.le hℓ_lsc
      (fun x ↦ hℓ_glb.1 (mem_range_self x)) (isSupersolution_div_lam hlam hℓ_lsc hℓ_glb)⟩

/-- If `ℓ : X → ℝ` is lower semicontinuous, nonnegative, and satisfies `HasCriticalDecaySeq ℓ`,
then the undiscounted global Eikonal equation admits a finite real-valued solution. -/
theorem exists_isRealSolution_zero_of_hasCriticalDecaySeq {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    ∃ u : X → ℝ, IsRealSolution 0 ℓ u := by
  obtain ⟨w, hw⟩ := exists_isSupersolution_zero_of_hasCriticalDecaySeq hℓ_lsc hℓ0 hH
  exact ⟨_, isRealSolution_toReal_laxOleinikInftyENN_of_isSupersolution le_rfl hℓ_lsc hℓ0 hw⟩

/-- If `ℓ : X → ℝ` is lower semicontinuous, nonnegative, and satisfies `HasCriticalDecaySeq ℓ`,
then the undiscounted global Eikonal equation admits a `[0, +∞]`-valued solution. -/
theorem exists_isSolution_zero_of_hasCriticalDecaySeq {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    ∃ u : X → ℝ≥0∞, IsSolution 0 ℓ u := by
  obtain ⟨w, hw⟩ := exists_isSupersolution_zero_of_hasCriticalDecaySeq hℓ_lsc hℓ0 hH
  exact ⟨_, isSolution_laxOleinikInftyENN_of_isSupersolution le_rfl hℓ_lsc hℓ0 hw⟩

/-- On a complete metric space `X`, for any lower semicontinuous nonnegative `ℓ : X → ℝ`, the
undiscounted global Eikonal equation admits a finite real-valued solution if and only if
`HasCriticalDecaySeq ℓ` holds. -/
theorem exists_isRealSolution_zero_iff_hasCriticalDecaySeq [CompleteSpace X] {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    (∃ u : X → ℝ, IsRealSolution 0 ℓ u) ↔ HasCriticalDecaySeq ℓ :=
  ⟨fun ⟨_, hu⟩ ↦ hu.hasCriticalDecaySeq hℓ0,
    exists_isRealSolution_zero_of_hasCriticalDecaySeq hℓ_lsc hℓ0⟩

/-- On a complete metric space `X`, for any lower semicontinuous nonnegative `ℓ : X → ℝ`, the
undiscounted global Eikonal equation admits a `[0, +∞]`-valued solution if and only if
`HasCriticalDecaySeq ℓ` holds. -/
theorem exists_isSolution_zero_iff_hasCriticalDecaySeq [CompleteSpace X] {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    (∃ u : X → ℝ≥0∞, IsSolution 0 ℓ u) ↔ HasCriticalDecaySeq ℓ :=
  ⟨fun ⟨_, hu⟩ ↦ hu.hasCriticalDecaySeq hℓ0,
    exists_isSolution_zero_of_hasCriticalDecaySeq hℓ_lsc hℓ0⟩

end ProjectionAndExistenceCorollary

end Papers.arxiv_2410_00530
