module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.EigenvalueBranches
public import Papers.arxiv_2402_05697.ZeroLocalization

/-!
# Tail Order and Branch Isolation for Characteristic Zeros

This module proves the tail strict-monotonicity, growth, and branch-isolation lemmas used by the
zero-set uniqueness bridge (`eq_b_a2_d1_of_zeroSet_eq`), showing that along each branch `j ∈ {1, 2}`
the canonical spectral parameters `rhoBranch_j k` form an eventually strictly monotone sequence
exhausting all large zeros of `charDelta (z^2) = 0` inside the corresponding half-strip,
following V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `eventually_shift_eq_of_strictMono_range_eq`: two strictly monotone sequences `f, g : ℕ → ℝ`
  diverging to `+∞` whose ranges coincide above a threshold `M` differ by an eventual constant
  shift `f (n + k₀) = g (n + m₀)`.
* `branch1_tail_properties`, `mem_branch1_of_bounded_im_large_neg_re`: tail monotonicity,
  imaginary-part boundedness, and half-strip exhaustion for Branch 1.
* `branch2_tail_properties_im`, `mem_branch2_of_large_im`: tail monotonicity and upper half-plane
  exhaustion along `x ↦ (x * a_ref).im` for Branch 2.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 273–280
  (Eqs. (2.12)–(2.13)) and lines 296–306 (Theorem 3.1).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Strictly monotone maps `f, g : ℕ → ℝ` whose ranges coincide above a threshold `M` differ
by an eventual constant integer shift `f (n + k₀) = g (n + m₀)`. -/
theorem eventually_shift_eq_of_strictMono_range_eq {f g : ℕ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hf_tend : Tendsto f atTop atTop) (_hg_tend : Tendsto g atTop atTop)
    {M : ℝ}
    (hfg : ∀ n : ℕ, M ≤ f n → ∃ m : ℕ, g m = f n)
    (hgf : ∀ m : ℕ, M ≤ g m → ∃ n : ℕ, f n = g m) :
    ∃ k₀ m₀ : ℕ, ∀ n : ℕ, f (n + k₀) = g (n + m₀) := by
  obtain ⟨K_f, hK_f⟩ := tendsto_atTop_atTop.mp hf_tend M
  obtain ⟨m₀, hm₀⟩ := hfg K_f (hK_f K_f le_rfl)
  let P : ℕ → Prop := fun m ↦ M ≤ g m
  classical
  have hex_m : ∃ m, P m := ⟨m₀, by simpa only [P, hm₀] using hK_f K_f le_rfl⟩
  let m₁ := Nat.find hex_m
  have hm₁_M : M ≤ g m₁ := Nat.find_spec hex_m
  obtain ⟨k₁, hk₁_eq⟩ := hgf m₁ hm₁_M
  have hk₁_M : M ≤ f k₁ := hk₁_eq ▸ hm₁_M
  have hstep : ∀ n : ℕ, f (n + k₁) = g (n + m₁) := by
    intro n
    induction n with
    | zero => simpa using hk₁_eq
    | succ n ih =>
      have hk_ge : M ≤ f (n + 1 + k₁) := hk₁_M.trans (hf.monotone (by omega))
      obtain ⟨m', hm'⟩ := hfg (n + 1 + k₁) hk_ge
      have hm'_gt : n + m₁ < m' := by
        rw [← hg.lt_iff_lt, hm', ← ih]
        exact hf (by omega)
      have hsucc_le : n + 1 + m₁ ≤ m' := by omega
      rcases eq_or_lt_of_le hsucc_le with rfl | hlt
      · exact hm'.symm
      · exfalso
        have hgm_ge : M ≤ g (n + 1 + m₁) :=
          hm₁_M.trans (hg.monotone (by omega))
        obtain ⟨k', hk'⟩ := hgf (n + 1 + m₁) hgm_ge
        have hk'_gt : n + k₁ < k' := by
          rw [← hf.lt_iff_lt, hk', ih]
          exact hg (by omega)
        have hk'_lt : k' < n + 1 + k₁ := by
          rw [← hf.lt_iff_lt, hk', ← hm']
          exact hg hlt
        omega
  exact ⟨k₁, m₁, hstep⟩

/-- Tail properties for Branch 1 projected along `x ↦ -(x * a_ref).re` when `L.a₁ = a_ref`. -/
theorem branch1_tail_properties (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {a_ref : ℂ} (ha : L.a₁ = a_ref) :
    ∃ k_b : ℕ, ∃ M_im : ℝ,
      0 ≤ M_im ∧
      (∀ k, |(L.rhoBranch1 k * a_ref).im| ≤ M_im) ∧
      StrictMono (fun n : ℕ ↦ -(L.rhoBranch1 (n + k_b) * a_ref).re) ∧
      Tendsto (fun n : ℕ ↦ -(L.rhoBranch1 (n + k_b) * a_ref).re) atTop atTop ∧
      (∀ k ≥ k_b, ∀ w : ℂ, L.charDelta (w ^ 2) = 0 →
        ‖w - L.rhoBranch1 k‖ < branchBallRadius L.a₁ L.l₁ / 2 → w = L.rhoBranch1 k) := by
  obtain ⟨k₀, C_loc, hC_loc, hasymp⟩ := rhoBranch1_asymptotics L F
  set r_b := branchBallRadius L.a₁ L.l₁
  have hr_b : 0 < r_b := branchBallRadius_pos L.ha₁_ne L.hl₁_pos
  set C_shift := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set s_step : ℝ := Real.pi / L.l₁
  have hs_step : 0 < s_step := div_pos Real.pi_pos L.hl₁_pos
  have ha_ne : a_ref ≠ 0 := ha ▸ L.ha₁_ne
  have ha_pos : 0 < ‖a_ref‖ := norm_pos_iff.mpr ha_ne
  set k_b : ℕ := max (max k₀ 1) (Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step +
    2 * C_loc / r_b) + 1)
  have hmul_asymp : ∀ k : ℕ, L.asympRhoBranch1 k * a_ref =
      ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C_shift * a_ref := by
    intro k
    rw [L.asympRhoBranch1_def, ← ha, add_mul]
    have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
    push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
  have hre_eq : ∀ k : ℕ, -(L.asympRhoBranch1 k * a_ref).re =
      (k : ℝ) * s_step - (C_shift * a_ref).re := by
    intro k
    rw [hmul_asymp k, Complex.add_re, Complex.ofReal_re]
    dsimp only [s_step]
    ring
  have him_eq : ∀ k : ℕ, (L.asympRhoBranch1 k * a_ref).im = (C_shift * a_ref).im := by
    intro k
    rw [hmul_asymp k, Complex.add_im, Complex.ofReal_im, zero_add]
  have him_bnd_ge : ∀ k ≥ k₀, |(L.rhoBranch1 k * a_ref).im| ≤
      |(C_shift * a_ref).im| + r_b * ‖a_ref‖ := by
    intro k hk
    obtain ⟨hw_ball, _, _, _, _⟩ := hasymp k hk
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball
    have hdiff : |(L.rhoBranch1 k * a_ref).im - (C_shift * a_ref).im| ≤
        r_b * ‖a_ref‖ := by
      rw [← him_eq k]
      calc
        |(L.rhoBranch1 k * a_ref).im - (L.asympRhoBranch1 k * a_ref).im|
            = |((L.rhoBranch1 k - L.asympRhoBranch1 k) * a_ref).im| := by
          congr 1; simp [sub_mul]
        _ ≤ ‖(L.rhoBranch1 k - L.asympRhoBranch1 k) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ r_b * ‖a_ref‖ := mul_le_mul_of_nonneg_right hw_ball.le (norm_nonneg _)
    have htri := abs_add_le (C_shift * a_ref).im
      ((L.rhoBranch1 k * a_ref).im - (C_shift * a_ref).im)
    rw [add_sub_cancel] at htri
    linarith
  set S_init : Finset ℝ := (Finset.range (k₀ + 1)).image fun k ↦ |(L.rhoBranch1 k * a_ref).im|
  have hS_ne : S_init.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ k₀))⟩
  set M_im : ℝ := max (|(C_shift * a_ref).im| + r_b * ‖a_ref‖) (S_init.max' hS_ne)
  have hM_im_nn : 0 ≤ M_im :=
    (by positivity : 0 ≤ |(C_shift * a_ref).im| + r_b * ‖a_ref‖).trans (le_max_left _ _)
  refine ⟨k_b, M_im, hM_im_nn, fun k ↦ ?_, ?_, ?_, ?_⟩
  · by_cases hk : k₀ ≤ k
    · exact (him_bnd_ge k hk).trans (le_max_left _ _)
    · push Not at hk
      have hk_mem : k ∈ Finset.range (k₀ + 1) := Finset.mem_range.mpr (by omega)
      have him_mem : |(L.rhoBranch1 k * a_ref).im| ∈ S_init := Finset.mem_image_of_mem _ hk_mem
      exact (Finset.le_max' S_init _ him_mem).trans (le_max_right _ _)
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hk1 : k₀ ≤ n + k_b := by omega
    have hk2 : k₀ ≤ n + 1 + k_b := by omega
    obtain ⟨_, _, _, hdist1, _⟩ := hasymp (n + k_b) hk1
    obtain ⟨_, _, _, hdist2, _⟩ := hasymp (n + 1 + k_b) hk2
    have hre1 : |(-(L.rhoBranch1 (n + k_b) * a_ref).re) -
        (-(L.asympRhoBranch1 (n + k_b) * a_ref).re)| ≤ C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) := by
      have hid : -(L.rhoBranch1 (n + k_b) * a_ref).re -
          (-(L.asympRhoBranch1 (n + k_b) * a_ref).re) =
          -((L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref).re := by
        simp [sub_mul]; ring
      rw [hid, abs_neg]
      calc
        |((L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref).re|
            ≤ ‖(L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref‖ :=
          Complex.abs_re_le_norm _
        _ = ‖L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_loc / ((n + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ = C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) := by ring
    have hre2 : |(-(L.rhoBranch1 (n + 1 + k_b) * a_ref).re) -
        (-(L.asympRhoBranch1 (n + 1 + k_b) * a_ref).re)| ≤
        C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) := by
      have hid : -(L.rhoBranch1 (n + 1 + k_b) * a_ref).re -
          (-(L.asympRhoBranch1 (n + 1 + k_b) * a_ref).re) =
          -((L.rhoBranch1 (n + 1 + k_b) - L.asympRhoBranch1 (n + 1 + k_b)) * a_ref).re := by
        simp [sub_mul]; ring
      rw [hid, abs_neg]
      calc
        |((L.rhoBranch1 (n + 1 + k_b) - L.asympRhoBranch1 (n + 1 + k_b)) * a_ref).re|
            ≤ ‖(L.rhoBranch1 (n + 1 + k_b) - L.asympRhoBranch1 (n + 1 + k_b)) * a_ref‖ :=
          Complex.abs_re_le_norm _
        _ = ‖L.rhoBranch1 (n + 1 + k_b) - L.asympRhoBranch1 (n + 1 + k_b)‖ * ‖a_ref‖ :=
          norm_mul _ _
        _ ≤ (C_loc / ((n + 1 + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ = C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) := by ring
    have hkb_ge : 4 * C_loc * ‖a_ref‖ / s_step ≤ ((n + k_b : ℕ) : ℝ) := by
      have hnat : Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) + 1 ≤ n + k_b := by
        have h1 := (le_max_right (max k₀ 1) _).trans (le_refl k_b)
        omega
      have hcast : ((Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) : ℕ) : ℝ) ≤
          ((n + k_b : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ n + k_b)
      have hceil := Nat.le_ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b)
      have h2Cr : 0 ≤ 2 * C_loc / r_b := by positivity
      linarith
    have hnk_pos : (0 : ℝ) < ((n + k_b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k_b)
    have herr1 : C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) ≤ s_step / 4 := by
      rw [div_le_div_iff₀ hnk_pos (by norm_num)]
      have h1 : 4 * C_loc * ‖a_ref‖ ≤ s_step * ((n + k_b : ℕ) : ℝ) :=
        (div_le_iff₀ hs_step).mp hkb_ge |>.trans_eq (mul_comm _ _)
      linarith
    have herr2 : C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) ≤ s_step / 4 := by
      have hle : ((n + k_b : ℕ) : ℝ) ≤ ((n + 1 + k_b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + k_b ≤ n + 1 + k_b)
      exact (div_le_div_of_nonneg_left (by positivity) hnk_pos hle).trans herr1
    have ha1 := abs_le.mp hre1
    have ha2 := abs_le.mp hre2
    have hstep_asymp : -(L.asympRhoBranch1 (n + 1 + k_b) * a_ref).re =
        -(L.asympRhoBranch1 (n + k_b) * a_ref).re + s_step := by
      rw [hre_eq (n + 1 + k_b), hre_eq (n + k_b)]
      push_cast
      ring
    linarith
  · refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    set K_m : ℕ := Nat.ceil (max ((M + (C_shift * a_ref).re + C_loc * ‖a_ref‖) / s_step) 0) + 1
    refine ⟨K_m, fun n hn ↦ ?_⟩
    have hk_ge : k₀ ≤ n + k_b := by omega
    have hnk_ge1 : 1 ≤ n + k_b := by omega
    obtain ⟨_, _, _, hdist, _⟩ := hasymp (n + k_b) hk_ge
    have hC_le : C_loc / ((n + k_b : ℕ) : ℝ) ≤ C_loc :=
      div_le_self hC_loc (by exact_mod_cast hnk_ge1)
    have hre_diff : |(-(L.rhoBranch1 (n + k_b) * a_ref).re) -
        (-(L.asympRhoBranch1 (n + k_b) * a_ref).re)| ≤ C_loc * ‖a_ref‖ := by
      have hid : -(L.rhoBranch1 (n + k_b) * a_ref).re -
          (-(L.asympRhoBranch1 (n + k_b) * a_ref).re) =
          -((L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref).re := by
        simp [sub_mul]; ring
      rw [hid, abs_neg]
      calc
        |((L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref).re|
            ≤ ‖(L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)) * a_ref‖ :=
          Complex.abs_re_le_norm _
        _ = ‖L.rhoBranch1 (n + k_b) - L.asympRhoBranch1 (n + k_b)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_loc / ((n + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ ≤ C_loc * ‖a_ref‖ := by gcongr
    have hn_ge : (M + (C_shift * a_ref).re + C_loc * ‖a_ref‖) / s_step ≤ (n : ℝ) := by
      have hnat : Nat.ceil (max ((M + (C_shift * a_ref).re + C_loc * ‖a_ref‖) / s_step) 0) ≤ n := by
        omega
      have hcast : ((Nat.ceil (max ((M + (C_shift * a_ref).re + C_loc * ‖a_ref‖) / s_step) 0) :
          ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      exact (le_max_left _ _).trans ((Nat.le_ceil _).trans hcast)
    have hs_mul : M + (C_shift * a_ref).re + C_loc * ‖a_ref‖ ≤ ((n + k_b : ℕ) : ℝ) * s_step := by
      have h1 : M + (C_shift * a_ref).re + C_loc * ‖a_ref‖ ≤ (n : ℝ) * s_step :=
        (div_le_iff₀ hs_step).mp hn_ge
      have h2 : (n : ℝ) ≤ ((n + k_b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k_b
      have h3 : (n : ℝ) * s_step ≤ ((n + k_b : ℕ) : ℝ) * s_step :=
        mul_le_mul_of_nonneg_right h2 hs_step.le
      linarith
    have ha := (abs_le.mp hre_diff).1
    rw [hre_eq (n + k_b)] at ha
    linarith
  · intro k hk w hΔw hlt
    have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨_, _, _, hdist, huniq⟩ := hasymp k hk₀
    have hkb_ge : 2 * C_loc / r_b ≤ (k : ℝ) := by
      have hnat : Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) ≤ k := by
        have h1 := (le_max_right (max k₀ 1) _).trans hk
        omega
      have hcast : ((Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) : ℕ) : ℝ) ≤
          (k : ℝ) := by exact_mod_cast hnat
      have hmax1 := (Nat.le_ceil _).trans hcast
      have h1 : 0 ≤ 4 * C_loc * ‖a_ref‖ / s_step := by positivity
      linarith
    have hdist_r : ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ r_b / 2 := by
      have h1 : 2 * C_loc ≤ r_b * (k : ℝ) := (div_le_iff₀ hr_b).mp hkb_ge |>.trans_eq (mul_comm _ _)
      have h2 : C_loc / (k : ℝ) ≤ r_b / 2 := by
        rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith
      exact hdist.trans h2
    have hw_ball : w ∈ Metric.ball (L.asympRhoBranch1 k) r_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖w - L.asympRhoBranch1 k‖ ≤
          ‖w - L.rhoBranch1 k‖ + ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ := by
        have hid : w - L.asympRhoBranch1 k =
            (w - L.rhoBranch1 k) + (L.rhoBranch1 k - L.asympRhoBranch1 k) := by ring
        rw [hid]; exact norm_add_le _ _
      linarith
    exact huniq w hw_ball hΔw

/-- Any root `z` of `Lb.charDelta (z^2) = 0` with bounded `|(z * a_ref).im|` and large positive
`-(z * a_ref).re` coincides with `Lb.rhoBranch1 m` for some `m ≥ kb`. -/
theorem mem_branch1_of_bounded_im_large_neg_re (Lb : JumpSturmLiouville) [IsRegularJumpSL Lb]
    (Fb : HasBirkhoffSectorFSS Lb) {a_ref : ℂ} (ha : Lb.a₁ = a_ref)
    (kb : ℕ)
    (huniqb : ∀ m ≥ kb, ∀ w : ℂ, Lb.charDelta (w ^ 2) = 0 →
      ‖w - Lb.rhoBranch1 m‖ < branchBallRadius Lb.a₁ Lb.l₁ / 2 → w = Lb.rhoBranch1 m)
    (M_im : ℝ) (hM_im : 0 ≤ M_im) :
    ∃ R_th : ℝ, ∀ z : ℂ, R_th ≤ -(z * a_ref).re → |(z * a_ref).im| ≤ M_im →
      Lb.charDelta (z ^ 2) = 0 → ∃ m ≥ kb, Lb.rhoBranch1 m = z := by
  obtain ⟨R₀, hR₀, C_ex, hC_ex, hex⟩ := charDelta_large_zero_near_asymp Lb Fb
  obtain ⟨k₀, C_loc, _, hasymp⟩ := rhoBranch1_asymptotics Lb Fb
  have him_q : 0 < (Lb.a₁ / Lb.a₂).im := im_a1_div_a2_pos Lb
  set C₁ := shiftConstC1 Lb.a₁ Lb.a₂ Lb.d₁ Lb.l₁
  set C₂ := shiftConstC2 Lb.a₁ Lb.a₂ Lb.d₁ Lb.l₂
  set r_b := branchBallRadius Lb.a₁ Lb.l₁
  have hr_b : 0 < r_b := branchBallRadius_pos Lb.ha₁_ne Lb.hl₁_pos
  have ha_ne : a_ref ≠ 0 := ha ▸ Lb.ha₁_ne
  have ha_pos : 0 < ‖a_ref‖ := norm_pos_iff.mpr ha_ne
  set k_min : ℕ := max (max kb k₀) (Nat.ceil (4 * C_loc / r_b) + 1)
  have hmul_b1 : ∀ k : ℕ, Lb.asympRhoBranch1 k * a_ref =
      ((-(k : ℝ) * Real.pi / Lb.l₁ : ℝ) : ℂ) + C₁ * a_ref := by
    intro k
    rw [Lb.asympRhoBranch1_def, ← ha, add_mul]
    have hl₁_ne : (Lb.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Lb.hl₁_pos.ne'
    push_cast; field_simp [Lb.ha₁_ne, hl₁_ne]; rfl
  have hmul_b2 : ∀ k : ℕ, Lb.asympRhoBranch2 k * a_ref =
      (((k : ℝ) * (Real.pi / Lb.l₂) : ℝ) : ℂ) * (Lb.a₁ / Lb.a₂) + C₂ * a_ref := by
    intro k
    rw [Lb.asympRhoBranch2_def, ← ha, add_mul]
    have hl₂_ne : (Lb.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Lb.hl₂_pos.ne'
    push_cast; field_simp [Lb.ha₂_ne, hl₂_ne]; rfl
  set R_kmin : ℝ := (k_min : ℝ) * (Real.pi / Lb.l₁) + |(C₁ * a_ref).re| + C_ex * ‖a_ref‖ + 1
  set R_th : ℝ := max (max (R₀ * ‖a_ref‖ + 1) ((4 * C_ex / r_b + 1) * ‖a_ref‖))
    (max R_kmin ((M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1) *
      (1 + |(Lb.a₁ / Lb.a₂).re| / (Lb.a₁ / Lb.a₂).im) + |(C₂ * a_ref).re| +
      C_ex * ‖a_ref‖ + 1))
  refine ⟨R_th, fun z hz_re hz_im hΔz ↦ ?_⟩
  have hnorm_za : -(z * a_ref).re ≤ ‖z‖ * ‖a_ref‖ := by
    calc
      -(z * a_ref).re ≤ |(z * a_ref).re| := neg_le_abs _
      _ ≤ ‖z * a_ref‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * ‖a_ref‖ := norm_mul _ _
  have hz_R0 : R₀ ≤ ‖z‖ := by
    have h1 : R₀ * ‖a_ref‖ + 1 ≤ ‖z‖ * ‖a_ref‖ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hz_re |>.trans hnorm_za
    nlinarith
  have hz_ge1 : 1 ≤ ‖z‖ := hR₀.trans hz_R0
  have hz_pos : 0 < ‖z‖ := by linarith
  have hCex_le : C_ex / ‖z‖ ≤ C_ex := div_le_self hC_ex hz_ge1
  have hCex_rb : C_ex / ‖z‖ < r_b / 4 := by
    have h1 : (4 * C_ex / r_b + 1) * ‖a_ref‖ ≤ ‖z‖ * ‖a_ref‖ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hz_re |>.trans hnorm_za
    have h2 : 4 * C_ex / r_b + 1 ≤ ‖z‖ := le_of_mul_le_mul_right h1 ha_pos
    have h3 : 4 * C_ex / r_b < ‖z‖ := by linarith
    have h4 : 4 * C_ex < r_b * ‖z‖ := (div_lt_iff₀ hr_b).mp h3 |>.trans_eq (mul_comm _ _)
    rw [div_lt_div_iff₀ hz_pos (by norm_num)]
    linarith
  rcases hex z hz_R0 hΔz with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_ge : k_min ≤ m := by
      by_contra hm_lt
      push Not at hm_lt
      have hre_diff : |(-(z * a_ref).re) - (-(Lb.asympRhoBranch1 m * a_ref).re)| ≤
          C_ex * ‖a_ref‖ := by
        have hid : -(z * a_ref).re - (-(Lb.asympRhoBranch1 m * a_ref).re) =
            -((z - Lb.asympRhoBranch1 m) * a_ref).re := by
          rw [sub_mul, Complex.sub_re]; ring
        rw [hid, abs_neg]
        calc
          |((z - Lb.asympRhoBranch1 m) * a_ref).re|
              ≤ ‖(z - Lb.asympRhoBranch1 m) * a_ref‖ := Complex.abs_re_le_norm _
          _ = ‖z - Lb.asympRhoBranch1 m‖ * ‖a_ref‖ := norm_mul _ _
          _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
          _ ≤ C_ex * ‖a_ref‖ := by gcongr
      have hm_le : (m : ℝ) ≤ (k_min : ℝ) := by exact_mod_cast Nat.le_of_lt hm_lt
      have hpi_l1 : 0 < Real.pi / Lb.l₁ := div_pos Real.pi_pos Lb.hl₁_pos
      have hre_m : -(Lb.asympRhoBranch1 m * a_ref).re ≤
          (k_min : ℝ) * (Real.pi / Lb.l₁) + |(C₁ * a_ref).re| := by
        rw [hmul_b1 m, Complex.add_re, Complex.ofReal_re]
        have h1 : (m : ℝ) * (Real.pi / Lb.l₁) ≤ (k_min : ℝ) * (Real.pi / Lb.l₁) :=
          mul_le_mul_of_nonneg_right hm_le hpi_l1.le
        have h2 : -((-(m : ℝ) * Real.pi / Lb.l₁) + (C₁ * a_ref).re) =
            (m : ℝ) * (Real.pi / Lb.l₁) - (C₁ * a_ref).re := by ring
        have h3 : -(C₁ * a_ref).re ≤ |(C₁ * a_ref).re| := neg_le_abs _
        linarith
      have hz_rk : R_kmin ≤ -(z * a_ref).re :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hz_re
      linarith [(abs_le.mp hre_diff).2]
    have hm_kb : kb ≤ m := (le_max_left kb k₀).trans ((le_max_left _ _).trans hm_ge)
    have hm_k0 : k₀ ≤ m := (le_max_right kb k₀).trans ((le_max_left _ _).trans hm_ge)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨_, _, _, hdist_m, _⟩ := hasymp m hm_k0
    have hCloc_rb : C_loc / (m : ℝ) ≤ r_b / 4 := by
      have hm_ceil : 4 * C_loc / r_b ≤ (m : ℝ) := by
        have hnat : Nat.ceil (4 * C_loc / r_b) ≤ m := by
          have h1 := (le_max_right (max kb k₀) _).trans hm_ge
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have h1 : 4 * C_loc ≤ r_b * (m : ℝ) :=
        (div_le_iff₀ hr_b).mp hm_ceil |>.trans_eq (mul_comm _ _)
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      linarith
    have hclose : ‖z - Lb.rhoBranch1 m‖ < r_b / 2 := by
      calc
        ‖z - Lb.rhoBranch1 m‖
            = ‖(z - Lb.asympRhoBranch1 m) - (Lb.rhoBranch1 m - Lb.asympRhoBranch1 m)‖ := by
          congr 1; ring
        _ ≤ ‖z - Lb.asympRhoBranch1 m‖ + ‖Lb.rhoBranch1 m - Lb.asympRhoBranch1 m‖ :=
          norm_sub_le _ _
        _ ≤ C_ex / ‖z‖ + C_loc / (m : ℝ) := add_le_add hm hdist_m
        _ < r_b / 4 + r_b / 4 := add_lt_add_of_lt_of_le hCex_rb hCloc_rb
        _ = r_b / 2 := by ring
    exact ⟨m, hm_kb, (huniqb m hm_kb z hΔz hclose).symm⟩
  · exfalso
    have hre_diff : |(-(z * a_ref).re) - (-((-Lb.asympRhoBranch1 m) * a_ref).re)| ≤
        C_ex * ‖a_ref‖ := by
      have hid : -(z * a_ref).re - (-((-Lb.asympRhoBranch1 m) * a_ref).re) =
          -((z - (-Lb.asympRhoBranch1 m)) * a_ref).re := by
        rw [sub_mul, Complex.sub_re]; ring
      rw [hid, abs_neg]
      calc
        |((z - (-Lb.asympRhoBranch1 m)) * a_ref).re|
            ≤ ‖(z - (-Lb.asympRhoBranch1 m)) * a_ref‖ := Complex.abs_re_le_norm _
        _ = ‖z - (-Lb.asympRhoBranch1 m)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have hre_neg : -((-Lb.asympRhoBranch1 m) * a_ref).re ≤ |(C₁ * a_ref).re| := by
      rw [neg_mul, Complex.neg_re, neg_neg, hmul_b1 m, Complex.add_re, Complex.ofReal_re]
      have h1 : (0 : ℝ) ≤ (m : ℝ) * Real.pi / Lb.l₁ := by
        have := Lb.hl₁_pos; have := Real.pi_pos; positivity
      have h2 : -(m : ℝ) * Real.pi / Lb.l₁ + (C₁ * a_ref).re ≤ (C₁ * a_ref).re := by
        have h3 : (-(m : ℝ) * Real.pi / Lb.l₁ : ℝ) = -((m : ℝ) * Real.pi / Lb.l₁) := by ring
        linarith
      exact h2.trans (le_abs_self _)
    have hz_rk : R_kmin ≤ -(z * a_ref).re :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hz_re
    have h3 : (0 : ℝ) ≤ (k_min : ℝ) * (Real.pi / Lb.l₁) := by
      have := Lb.hl₁_pos; have := Real.pi_pos; positivity
    have h4 : (k_min : ℝ) * (Real.pi / Lb.l₁) + |(C₁ * a_ref).re| + C_ex * ‖a_ref‖ + 1 ≤
        -(z * a_ref).re := hz_rk
    linarith [(abs_le.mp hre_diff).2]
  · exfalso
    set q := Lb.a₁ / Lb.a₂
    have him_diff : |(z * a_ref).im - (Lb.asympRhoBranch2 m * a_ref).im| ≤ C_ex * ‖a_ref‖ := by
      have hid : (z * a_ref).im - (Lb.asympRhoBranch2 m * a_ref).im =
          ((z - Lb.asympRhoBranch2 m) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((z - Lb.asympRhoBranch2 m) * a_ref).im|
            ≤ ‖(z - Lb.asympRhoBranch2 m) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖z - Lb.asympRhoBranch2 m‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have him_m : (Lb.asympRhoBranch2 m * a_ref).im =
        (m : ℝ) * (Real.pi / Lb.l₂) * q.im + (C₂ * a_ref).im := by
      rw [hmul_b2 m, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    set t : ℝ := (m : ℝ) * (Real.pi / Lb.l₂)
    have ht_nonneg : 0 ≤ t := by have := Lb.hl₂_pos; have := Real.pi_pos; positivity
    have ht_qim : t * q.im ≤ M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ := by
      have h1 : (Lb.asympRhoBranch2 m * a_ref).im ≤ |(z * a_ref).im| + C_ex * ‖a_ref‖ := by
        linarith [(abs_le.mp him_diff).1, le_abs_self (z * a_ref).im]
      have h2 : -(C₂ * a_ref).im ≤ |(C₂ * a_ref).im| := neg_le_abs _
      linarith
    have ht_le : t ≤ (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im :=
      (le_div_iff₀ him_q).mpr ht_qim
    have hre_diff : |(-(z * a_ref).re) - (-(Lb.asympRhoBranch2 m * a_ref).re)| ≤
        C_ex * ‖a_ref‖ := by
      have hid : -(z * a_ref).re - (-(Lb.asympRhoBranch2 m * a_ref).re) =
          -((z - Lb.asympRhoBranch2 m) * a_ref).re := by
        rw [sub_mul, Complex.sub_re]; ring
      rw [hid, abs_neg]
      calc
        |((z - Lb.asympRhoBranch2 m) * a_ref).re|
            ≤ ‖(z - Lb.asympRhoBranch2 m) * a_ref‖ := Complex.abs_re_le_norm _
        _ = ‖z - Lb.asympRhoBranch2 m‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have hre_m : -(Lb.asympRhoBranch2 m * a_ref).re = -t * q.re - (C₂ * a_ref).re := by
      rw [hmul_b2 m, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp only [t, q]
      ring
    have hre_m_ub : -(Lb.asympRhoBranch2 m * a_ref).re ≤
        (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (1 + |q.re| / q.im) + |(C₂ * a_ref).re| := by
      have h1 : -t * q.re ≤ t * |q.re| := by
        have hq : -q.re ≤ |q.re| := neg_le_abs _
        nlinarith
      have h2 : t * |q.re| ≤
          ((M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im) * |q.re| :=
        mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
      have h3 : ((M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im) * |q.re| =
          (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (|q.re| / q.im) := by ring
      have h4 : 0 ≤ (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * 1 := by positivity
      have h5 : -(C₂ * a_ref).re ≤ |(C₂ * a_ref).re| := neg_le_abs _
      linarith
    have hz_r2 : (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1) *
        (1 + |q.re| / q.im) + |(C₂ * a_ref).re| + C_ex * ‖a_ref‖ + 1 ≤ -(z * a_ref).re :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hz_re
    have h1_le : (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (1 + |q.re| / q.im) ≤
        (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1) * (1 + |q.re| / q.im) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [(abs_le.mp hre_diff).2]
  · exfalso
    set q := Lb.a₁ / Lb.a₂
    have him_diff : |(z * a_ref).im - ((-Lb.asympRhoBranch2 m) * a_ref).im| ≤
        C_ex * ‖a_ref‖ := by
      have hid : (z * a_ref).im - ((-Lb.asympRhoBranch2 m) * a_ref).im =
          ((z - (-Lb.asympRhoBranch2 m)) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((z - (-Lb.asympRhoBranch2 m)) * a_ref).im|
            ≤ ‖(z - (-Lb.asympRhoBranch2 m)) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖z - (-Lb.asympRhoBranch2 m)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have him_m : ((-Lb.asympRhoBranch2 m) * a_ref).im =
        -(m : ℝ) * (Real.pi / Lb.l₂) * q.im - (C₂ * a_ref).im := by
      rw [neg_mul, Complex.neg_im, hmul_b2 m, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
    set t : ℝ := (m : ℝ) * (Real.pi / Lb.l₂)
    have ht_nonneg : 0 ≤ t := by have := Lb.hl₂_pos; have := Real.pi_pos; positivity
    have ht_qim : t * q.im ≤ M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ := by
      have h1 : -((-Lb.asympRhoBranch2 m) * a_ref).im ≤ |(z * a_ref).im| + C_ex * ‖a_ref‖ := by
        linarith [(abs_le.mp him_diff).2, neg_le_abs (z * a_ref).im]
      have h2 : -(C₂ * a_ref).im ≤ |(C₂ * a_ref).im| := neg_le_abs _
      have h3 : -((-Lb.asympRhoBranch2 m) * a_ref).im = t * q.im + (C₂ * a_ref).im := by
        rw [him_m]; dsimp only [t]; ring
      linarith
    have ht_le : t ≤ (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im :=
      (le_div_iff₀ him_q).mpr ht_qim
    have hre_diff : |(-(z * a_ref).re) - (-((-Lb.asympRhoBranch2 m) * a_ref).re)| ≤
        C_ex * ‖a_ref‖ := by
      have hid : -(z * a_ref).re - (-((-Lb.asympRhoBranch2 m) * a_ref).re) =
          -((z - (-Lb.asympRhoBranch2 m)) * a_ref).re := by
        rw [sub_mul, Complex.sub_re]; ring
      rw [hid, abs_neg]
      calc
        |((z - (-Lb.asympRhoBranch2 m)) * a_ref).re|
            ≤ ‖(z - (-Lb.asympRhoBranch2 m)) * a_ref‖ := Complex.abs_re_le_norm _
        _ = ‖z - (-Lb.asympRhoBranch2 m)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have hre_m : -((-Lb.asympRhoBranch2 m) * a_ref).re = t * q.re + (C₂ * a_ref).re := by
      rw [neg_mul, Complex.neg_re, neg_neg, hmul_b2 m, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_m_ub : -((-Lb.asympRhoBranch2 m) * a_ref).re ≤
        (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (1 + |q.re| / q.im) + |(C₂ * a_ref).re| := by
      have h1 : t * q.re ≤ t * |q.re| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_nonneg
      have h2 : t * |q.re| ≤
          ((M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im) * |q.re| :=
        mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
      have h3 : ((M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) / q.im) * |q.re| =
          (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (|q.re| / q.im) := by ring
      have h4 : 0 ≤ (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * 1 := by positivity
      have h5 : (C₂ * a_ref).re ≤ |(C₂ * a_ref).re| := le_abs_self _
      linarith
    have hz_r2 : (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1) *
        (1 + |q.re| / q.im) + |(C₂ * a_ref).re| + C_ex * ‖a_ref‖ + 1 ≤ -(z * a_ref).re :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hz_re
    have h1_le : (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖) * (1 + |q.re| / q.im) ≤
        (M_im + |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1) * (1 + |q.re| / q.im) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [(abs_le.mp hre_diff).2]

/-- Tail properties for Branch 2 projected along `x ↦ (x * a_ref).im` when `L.a₁ = a_ref`. -/
theorem branch2_tail_properties_im (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {a_ref : ℂ} (ha : L.a₁ = a_ref) :
    ∃ k_b : ℕ,
      StrictMono (fun n : ℕ ↦ (L.rhoBranch2 (n + k_b) * a_ref).im) ∧
      Tendsto (fun n : ℕ ↦ (L.rhoBranch2 (n + k_b) * a_ref).im) atTop atTop ∧
      (∀ k ≥ k_b, ∀ w : ℂ, L.charDelta (w ^ 2) = 0 →
        ‖w - L.rhoBranch2 k‖ < branchBallRadius L.a₂ L.l₂ / 2 → w = L.rhoBranch2 k) := by
  obtain ⟨k₀, C_loc, hC_loc, hasymp⟩ := rhoBranch2_asymptotics L F
  set r_b := branchBallRadius L.a₂ L.l₂
  have hr_b : 0 < r_b := branchBallRadius_pos L.ha₂_ne L.hl₂_pos
  set C_shift := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  set q := L.a₁ / L.a₂
  have him_q : 0 < q.im := im_a1_div_a2_pos L
  set s_step : ℝ := (Real.pi / L.l₂) * q.im
  have hs_step : 0 < s_step := mul_pos (div_pos Real.pi_pos L.hl₂_pos) him_q
  have ha_ne : a_ref ≠ 0 := ha ▸ L.ha₁_ne
  have ha_pos : 0 < ‖a_ref‖ := norm_pos_iff.mpr ha_ne
  set k_b : ℕ := max (max k₀ 1) (Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step +
    2 * C_loc / r_b) + 1)
  have hmul_asymp : ∀ k : ℕ, L.asympRhoBranch2 k * a_ref =
      (((k : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * q + C_shift * a_ref := by
    intro k
    rw [L.asympRhoBranch2_def, ← ha, add_mul]
    have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
    dsimp only [q]
    push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
  have him_eq : ∀ k : ℕ, (L.asympRhoBranch2 k * a_ref).im =
      (k : ℝ) * s_step + (C_shift * a_ref).im := by
    intro k
    rw [hmul_asymp k, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [s_step]
    ring
  refine ⟨k_b, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hk1 : k₀ ≤ n + k_b := by omega
    have hk2 : k₀ ≤ n + 1 + k_b := by omega
    obtain ⟨_, _, _, hdist1, _⟩ := hasymp (n + k_b) hk1
    obtain ⟨_, _, _, hdist2, _⟩ := hasymp (n + 1 + k_b) hk2
    have him1 : |(L.rhoBranch2 (n + k_b) * a_ref).im -
        (L.asympRhoBranch2 (n + k_b) * a_ref).im| ≤ C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) := by
      have hid : (L.rhoBranch2 (n + k_b) * a_ref).im -
          (L.asympRhoBranch2 (n + k_b) * a_ref).im =
          ((L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref).im := by
        simp [sub_mul]
      rw [hid]
      calc
        |((L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref).im|
            ≤ ‖(L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref‖ :=
          Complex.abs_im_le_norm _
        _ = ‖L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_loc / ((n + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ = C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) := by ring
    have him2 : |(L.rhoBranch2 (n + 1 + k_b) * a_ref).im -
        (L.asympRhoBranch2 (n + 1 + k_b) * a_ref).im| ≤
        C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) := by
      have hid : (L.rhoBranch2 (n + 1 + k_b) * a_ref).im -
          (L.asympRhoBranch2 (n + 1 + k_b) * a_ref).im =
          ((L.rhoBranch2 (n + 1 + k_b) - L.asympRhoBranch2 (n + 1 + k_b)) * a_ref).im := by
        simp [sub_mul]
      rw [hid]
      calc
        |((L.rhoBranch2 (n + 1 + k_b) - L.asympRhoBranch2 (n + 1 + k_b)) * a_ref).im|
            ≤ ‖(L.rhoBranch2 (n + 1 + k_b) - L.asympRhoBranch2 (n + 1 + k_b)) * a_ref‖ :=
          Complex.abs_im_le_norm _
        _ = ‖L.rhoBranch2 (n + 1 + k_b) - L.asympRhoBranch2 (n + 1 + k_b)‖ * ‖a_ref‖ :=
          norm_mul _ _
        _ ≤ (C_loc / ((n + 1 + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ = C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) := by ring
    have hkb_ge : 4 * C_loc * ‖a_ref‖ / s_step ≤ ((n + k_b : ℕ) : ℝ) := by
      have hnat : Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) + 1 ≤ n + k_b := by
        have h1 := (le_max_right (max k₀ 1) _).trans (le_refl k_b)
        omega
      have hcast : ((Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) : ℕ) : ℝ) ≤
          ((n + k_b : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ n + k_b)
      have hceil := Nat.le_ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b)
      have h2Cr : 0 ≤ 2 * C_loc / r_b := by positivity
      linarith
    have hnk_pos : (0 : ℝ) < ((n + k_b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k_b)
    have herr1 : C_loc * ‖a_ref‖ / ((n + k_b : ℕ) : ℝ) ≤ s_step / 4 := by
      rw [div_le_div_iff₀ hnk_pos (by norm_num)]
      have h1 : 4 * C_loc * ‖a_ref‖ ≤ s_step * ((n + k_b : ℕ) : ℝ) :=
        (div_le_iff₀ hs_step).mp hkb_ge |>.trans_eq (mul_comm _ _)
      linarith
    have herr2 : C_loc * ‖a_ref‖ / ((n + 1 + k_b : ℕ) : ℝ) ≤ s_step / 4 := by
      have hle : ((n + k_b : ℕ) : ℝ) ≤ ((n + 1 + k_b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + k_b ≤ n + 1 + k_b)
      exact (div_le_div_of_nonneg_left (by positivity) hnk_pos hle).trans herr1
    have ha1 := abs_le.mp him1
    have ha2 := abs_le.mp him2
    have hstep_asymp : (L.asympRhoBranch2 (n + 1 + k_b) * a_ref).im =
        (L.asympRhoBranch2 (n + k_b) * a_ref).im + s_step := by
      rw [him_eq (n + 1 + k_b), him_eq (n + k_b)]
      push_cast
      ring
    linarith
  · refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    set K_m : ℕ := Nat.ceil (max ((M - (C_shift * a_ref).im + C_loc * ‖a_ref‖) / s_step) 0) + 1
    refine ⟨K_m, fun n hn ↦ ?_⟩
    have hk_ge : k₀ ≤ n + k_b := by omega
    have hnk_ge1 : 1 ≤ n + k_b := by omega
    obtain ⟨_, _, _, hdist, _⟩ := hasymp (n + k_b) hk_ge
    have hC_le : C_loc / ((n + k_b : ℕ) : ℝ) ≤ C_loc :=
      div_le_self hC_loc (by exact_mod_cast hnk_ge1)
    have him_diff : |(L.rhoBranch2 (n + k_b) * a_ref).im -
        (L.asympRhoBranch2 (n + k_b) * a_ref).im| ≤ C_loc * ‖a_ref‖ := by
      have hid : (L.rhoBranch2 (n + k_b) * a_ref).im -
          (L.asympRhoBranch2 (n + k_b) * a_ref).im =
          ((L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref).im|
            ≤ ‖(L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)) * a_ref‖ :=
          Complex.abs_im_le_norm _
        _ = ‖L.rhoBranch2 (n + k_b) - L.asympRhoBranch2 (n + k_b)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_loc / ((n + k_b : ℕ) : ℝ)) * ‖a_ref‖ := by gcongr
        _ ≤ C_loc * ‖a_ref‖ := by gcongr
    have hn_ge : (M - (C_shift * a_ref).im + C_loc * ‖a_ref‖) / s_step ≤ (n : ℝ) := by
      have hnat : Nat.ceil (max ((M - (C_shift * a_ref).im + C_loc * ‖a_ref‖) / s_step) 0) ≤ n := by
        omega
      have hcast : ((Nat.ceil (max ((M - (C_shift * a_ref).im + C_loc * ‖a_ref‖) / s_step) 0) :
          ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      exact (le_max_left _ _).trans ((Nat.le_ceil _).trans hcast)
    have hs_mul : M - (C_shift * a_ref).im + C_loc * ‖a_ref‖ ≤ ((n + k_b : ℕ) : ℝ) * s_step := by
      have h1 : M - (C_shift * a_ref).im + C_loc * ‖a_ref‖ ≤ (n : ℝ) * s_step :=
        (div_le_iff₀ hs_step).mp hn_ge
      have h2 : (n : ℝ) ≤ ((n + k_b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k_b
      have h3 : (n : ℝ) * s_step ≤ ((n + k_b : ℕ) : ℝ) * s_step :=
        mul_le_mul_of_nonneg_right h2 hs_step.le
      linarith
    have ha_bnd := (abs_le.mp him_diff).1
    rw [him_eq (n + k_b)] at ha_bnd
    linarith
  · intro k hk w hΔw hlt
    have hk₀ : k₀ ≤ k := (le_max_left k₀ 1).trans ((le_max_left _ _).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨_, _, _, hdist, huniq⟩ := hasymp k hk₀
    have hkb_ge : 2 * C_loc / r_b ≤ (k : ℝ) := by
      have hnat : Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) ≤ k := by
        have h1 := (le_max_right (max k₀ 1) _).trans hk
        omega
      have hcast : ((Nat.ceil (4 * C_loc * ‖a_ref‖ / s_step + 2 * C_loc / r_b) : ℕ) : ℝ) ≤
          (k : ℝ) := by exact_mod_cast hnat
      have hmax1 := (Nat.le_ceil _).trans hcast
      have h1 : 0 ≤ 4 * C_loc * ‖a_ref‖ / s_step := by positivity
      linarith
    have hdist_r : ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ ≤ r_b / 2 := by
      have h1 : 2 * C_loc ≤ r_b * (k : ℝ) := (div_le_iff₀ hr_b).mp hkb_ge |>.trans_eq (mul_comm _ _)
      have h2 : C_loc / (k : ℝ) ≤ r_b / 2 := by
        rw [div_le_div_iff₀ hk_pos zero_lt_two]; linarith
      exact hdist.trans h2
    have hw_ball : w ∈ Metric.ball (L.asympRhoBranch2 k) r_b := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖w - L.asympRhoBranch2 k‖ ≤
          ‖w - L.rhoBranch2 k‖ + ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ := by
        have hid : w - L.asympRhoBranch2 k =
            (w - L.rhoBranch2 k) + (L.rhoBranch2 k - L.asympRhoBranch2 k) := by ring
        rw [hid]; exact norm_add_le _ _
      linarith
    exact huniq w hw_ball hΔw

/-- Any root `z` of `Lb.charDelta (z^2) = 0` with large positive `(z * a_ref).im` (where
`Lb.a₁ = a_ref`) coincides with `Lb.rhoBranch2 m` for some `m ≥ kb`. -/
theorem mem_branch2_of_large_im (Lb : JumpSturmLiouville) [IsRegularJumpSL Lb]
    (Fb : HasBirkhoffSectorFSS Lb) {a_ref : ℂ} (ha : Lb.a₁ = a_ref)
    (kb : ℕ)
    (huniqb : ∀ m ≥ kb, ∀ w : ℂ, Lb.charDelta (w ^ 2) = 0 →
      ‖w - Lb.rhoBranch2 m‖ < branchBallRadius Lb.a₂ Lb.l₂ / 2 → w = Lb.rhoBranch2 m) :
    ∃ M_th : ℝ, ∀ z : ℂ, M_th ≤ (z * a_ref).im →
      Lb.charDelta (z ^ 2) = 0 → ∃ m ≥ kb, Lb.rhoBranch2 m = z := by
  obtain ⟨R₀, hR₀, C_ex, hC_ex, hex⟩ := charDelta_large_zero_near_asymp Lb Fb
  obtain ⟨k₀, C_loc, _, hasymp⟩ := rhoBranch2_asymptotics Lb Fb
  have him_q : 0 < (Lb.a₁ / Lb.a₂).im := im_a1_div_a2_pos Lb
  set C₁ := shiftConstC1 Lb.a₁ Lb.a₂ Lb.d₁ Lb.l₁
  set C₂ := shiftConstC2 Lb.a₁ Lb.a₂ Lb.d₁ Lb.l₂
  set s_step : ℝ := (Real.pi / Lb.l₂) * (Lb.a₁ / Lb.a₂).im
  have hs_step : 0 < s_step := mul_pos (div_pos Real.pi_pos Lb.hl₂_pos) him_q
  set r_b := branchBallRadius Lb.a₂ Lb.l₂
  have hr_b : 0 < r_b := branchBallRadius_pos Lb.ha₂_ne Lb.hl₂_pos
  have ha_ne : a_ref ≠ 0 := ha ▸ Lb.ha₁_ne
  have ha_pos : 0 < ‖a_ref‖ := norm_pos_iff.mpr ha_ne
  set k_min : ℕ := max (max kb k₀) (Nat.ceil (4 * C_loc / r_b) + 1)
  have hmul_b1 : ∀ k : ℕ, Lb.asympRhoBranch1 k * a_ref =
      ((-(k : ℝ) * Real.pi / Lb.l₁ : ℝ) : ℂ) + C₁ * a_ref := by
    intro k
    rw [Lb.asympRhoBranch1_def, ← ha, add_mul]
    have hl₁_ne : (Lb.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Lb.hl₁_pos.ne'
    push_cast; field_simp [Lb.ha₁_ne, hl₁_ne]; rfl
  have hmul_b2 : ∀ k : ℕ, Lb.asympRhoBranch2 k * a_ref =
      (((k : ℝ) * (Real.pi / Lb.l₂) : ℝ) : ℂ) * (Lb.a₁ / Lb.a₂) + C₂ * a_ref := by
    intro k
    rw [Lb.asympRhoBranch2_def, ← ha, add_mul]
    have hl₂_ne : (Lb.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Lb.hl₂_pos.ne'
    push_cast; field_simp [Lb.ha₂_ne, hl₂_ne]; rfl
  have him_b2 : ∀ k : ℕ, (Lb.asympRhoBranch2 k * a_ref).im =
      (k : ℝ) * s_step + (C₂ * a_ref).im := by
    intro k
    rw [hmul_b2 k, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    dsimp only [s_step]
    ring
  set M_b1 : ℝ := |(C₁ * a_ref).im| + C_ex * ‖a_ref‖ + 1
  set M_b2_neg : ℝ := |(C₂ * a_ref).im| + C_ex * ‖a_ref‖ + 1
  set M_kmin : ℝ := (k_min : ℝ) * s_step + (C₂ * a_ref).im + C_ex * ‖a_ref‖ + 1
  set M_th : ℝ := max (max (R₀ * ‖a_ref‖ + 1) ((4 * C_ex / r_b + 1) * ‖a_ref‖))
    (max (max M_b1 M_b2_neg) M_kmin)
  refine ⟨M_th, fun z hz_im hΔz ↦ ?_⟩
  have hnorm_za : (z * a_ref).im ≤ ‖z‖ * ‖a_ref‖ := by
    calc
      (z * a_ref).im ≤ |(z * a_ref).im| := le_abs_self _
      _ ≤ ‖z * a_ref‖ := Complex.abs_im_le_norm _
      _ = ‖z‖ * ‖a_ref‖ := norm_mul _ _
  have hz_R0 : R₀ ≤ ‖z‖ := by
    have h1 : R₀ * ‖a_ref‖ + 1 ≤ ‖z‖ * ‖a_ref‖ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hz_im |>.trans hnorm_za
    nlinarith
  have hz_ge1 : 1 ≤ ‖z‖ := hR₀.trans hz_R0
  have hz_pos : 0 < ‖z‖ := by linarith
  have hCex_le : C_ex / ‖z‖ ≤ C_ex := div_le_self hC_ex hz_ge1
  have hCex_rb : C_ex / ‖z‖ < r_b / 4 := by
    have h1 : (4 * C_ex / r_b + 1) * ‖a_ref‖ ≤ ‖z‖ * ‖a_ref‖ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hz_im |>.trans hnorm_za
    have h2 : 4 * C_ex / r_b + 1 ≤ ‖z‖ := le_of_mul_le_mul_right h1 ha_pos
    have h3 : 4 * C_ex / r_b < ‖z‖ := by linarith
    have h4 : 4 * C_ex < r_b * ‖z‖ := (div_lt_iff₀ hr_b).mp h3 |>.trans_eq (mul_comm _ _)
    rw [div_lt_div_iff₀ hz_pos (by norm_num)]
    linarith
  rcases hex z hz_R0 hΔz with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have him_diff : |(z * a_ref).im - (Lb.asympRhoBranch1 m * a_ref).im| ≤ C_ex * ‖a_ref‖ := by
      have hid : (z * a_ref).im - (Lb.asympRhoBranch1 m * a_ref).im =
          ((z - Lb.asympRhoBranch1 m) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((z - Lb.asympRhoBranch1 m) * a_ref).im|
            ≤ ‖(z - Lb.asympRhoBranch1 m) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖z - Lb.asympRhoBranch1 m‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have him_m : (Lb.asympRhoBranch1 m * a_ref).im = (C₁ * a_ref).im := by
      rw [hmul_b1 m, Complex.add_im, Complex.ofReal_im, zero_add]
    have hz_mb1 : M_b1 ≤ (z * a_ref).im :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hz_im
    linarith [(abs_le.mp him_diff).2, le_abs_self (C₁ * a_ref).im]
  · exfalso
    have him_diff : |(z * a_ref).im - ((-Lb.asympRhoBranch1 m) * a_ref).im| ≤
        C_ex * ‖a_ref‖ := by
      have hid : (z * a_ref).im - ((-Lb.asympRhoBranch1 m) * a_ref).im =
          ((z - (-Lb.asympRhoBranch1 m)) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((z - (-Lb.asympRhoBranch1 m)) * a_ref).im|
            ≤ ‖(z - (-Lb.asympRhoBranch1 m)) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖z - (-Lb.asympRhoBranch1 m)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have him_m : ((-Lb.asympRhoBranch1 m) * a_ref).im = -(C₁ * a_ref).im := by
      rw [neg_mul, Complex.neg_im, hmul_b1 m, Complex.add_im, Complex.ofReal_im, zero_add]
    have hz_mb1 : M_b1 ≤ (z * a_ref).im :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hz_im
    linarith [(abs_le.mp him_diff).2, neg_le_abs (C₁ * a_ref).im]
  · have hm_ge : k_min ≤ m := by
      by_contra hm_lt
      push Not at hm_lt
      have him_diff : |(z * a_ref).im - (Lb.asympRhoBranch2 m * a_ref).im| ≤ C_ex * ‖a_ref‖ := by
        have hid : (z * a_ref).im - (Lb.asympRhoBranch2 m * a_ref).im =
            ((z - Lb.asympRhoBranch2 m) * a_ref).im := by
          rw [sub_mul, Complex.sub_im]
        rw [hid]
        calc
          |((z - Lb.asympRhoBranch2 m) * a_ref).im|
              ≤ ‖(z - Lb.asympRhoBranch2 m) * a_ref‖ := Complex.abs_im_le_norm _
          _ = ‖z - Lb.asympRhoBranch2 m‖ * ‖a_ref‖ := norm_mul _ _
          _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
          _ ≤ C_ex * ‖a_ref‖ := by gcongr
      have hm_le : (m : ℝ) ≤ (k_min : ℝ) := by exact_mod_cast Nat.le_of_lt hm_lt
      have him_m : (Lb.asympRhoBranch2 m * a_ref).im ≤
          (k_min : ℝ) * s_step + (C₂ * a_ref).im := by
        rw [him_b2 m]
        nlinarith
      have hz_mk : M_kmin ≤ (z * a_ref).im :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hz_im
      linarith [(abs_le.mp him_diff).2]
    have hm_kb : kb ≤ m := (le_max_left kb k₀).trans ((le_max_left _ _).trans hm_ge)
    have hm_k0 : k₀ ≤ m := (le_max_right kb k₀).trans ((le_max_left _ _).trans hm_ge)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨_, _, _, hdist_m, _⟩ := hasymp m hm_k0
    have hCloc_rb : C_loc / (m : ℝ) ≤ r_b / 4 := by
      have hm_ceil : 4 * C_loc / r_b ≤ (m : ℝ) := by
        have hnat : Nat.ceil (4 * C_loc / r_b) ≤ m := by
          have h1 := (le_max_right (max kb k₀) _).trans hm_ge
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      have h1 : 4 * C_loc ≤ r_b * (m : ℝ) :=
        (div_le_iff₀ hr_b).mp hm_ceil |>.trans_eq (mul_comm _ _)
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      linarith
    have hclose : ‖z - Lb.rhoBranch2 m‖ < r_b / 2 := by
      calc
        ‖z - Lb.rhoBranch2 m‖
            = ‖(z - Lb.asympRhoBranch2 m) - (Lb.rhoBranch2 m - Lb.asympRhoBranch2 m)‖ := by
          congr 1; ring
        _ ≤ ‖z - Lb.asympRhoBranch2 m‖ + ‖Lb.rhoBranch2 m - Lb.asympRhoBranch2 m‖ :=
          norm_sub_le _ _
        _ ≤ C_ex / ‖z‖ + C_loc / (m : ℝ) := add_le_add hm hdist_m
        _ < r_b / 4 + r_b / 4 := add_lt_add_of_lt_of_le hCex_rb hCloc_rb
        _ = r_b / 2 := by ring
    exact ⟨m, hm_kb, (huniqb m hm_kb z hΔz hclose).symm⟩
  · exfalso
    have him_diff : |(z * a_ref).im - ((-Lb.asympRhoBranch2 m) * a_ref).im| ≤
        C_ex * ‖a_ref‖ := by
      have hid : (z * a_ref).im - ((-Lb.asympRhoBranch2 m) * a_ref).im =
          ((z - (-Lb.asympRhoBranch2 m)) * a_ref).im := by
        rw [sub_mul, Complex.sub_im]
      rw [hid]
      calc
        |((z - (-Lb.asympRhoBranch2 m)) * a_ref).im|
            ≤ ‖(z - (-Lb.asympRhoBranch2 m)) * a_ref‖ := Complex.abs_im_le_norm _
        _ = ‖z - (-Lb.asympRhoBranch2 m)‖ * ‖a_ref‖ := norm_mul _ _
        _ ≤ (C_ex / ‖z‖) * ‖a_ref‖ := by gcongr
        _ ≤ C_ex * ‖a_ref‖ := by gcongr
    have him_neg : ((-Lb.asympRhoBranch2 m) * a_ref).im ≤ |(C₂ * a_ref).im| := by
      rw [neg_mul, Complex.neg_im, him_b2 m]
      have h1 : (0 : ℝ) ≤ (m : ℝ) * s_step := by positivity
      linarith [neg_le_abs (C₂ * a_ref).im]
    have hz_mb2 : M_b2_neg ≤ (z * a_ref).im :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hz_im
    linarith [(abs_le.mp him_diff).2]

end Papers.arxiv_2402_05697
