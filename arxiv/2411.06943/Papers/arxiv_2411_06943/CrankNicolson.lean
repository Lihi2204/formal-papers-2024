module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Asymptotic
   Stability of Many Numerical Schemes for Phase-Field Modeling", arXiv:2411.06943,
   https://arxiv.org/abs/2411.06943, DOI: https://doi.org/10.1007/s10915-025-03147-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.MonotoneCubic
public import Papers.arxiv_2411_06943.Basic

/-!
# Crank--Nicolson and Modified Crank--Nicolson Schemes for the Scalar Allen--Cahn ODE

Formalizes Sections 3.1 and 3.2 of Pansheng Li and Dongling Wang, *Asymptotic Stability of Many
Numerical Schemes for Phase-Field Modeling*, `arXiv:2411.06943` (`V4.tex`, lines 358--537): unique
solvability for $h \le 2\varepsilon^2$, three-root non-uniqueness for $h > 2\varepsilon^2$,
modified and original energy stability, wrong steady-state existence for every $h > 0$, critical
thresholds $h^*(u_0, \varepsilon)$ with zero infimum, monotone convergence to $\mathrm{sign}(u_0)$,
oscillations on $(\varepsilon^2, 2\varepsilon^2]$, and overshoot sharpness for CN and modCN.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2411_06943

private lemma diag_eq_zero_iff {R : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {L : ℝ}
    (hdiag : R L L = reaction L / ε ^ 2) : R L L = 0 ↔ L ∈ ({0, 1, -1} : Set ℝ) := by
  rw [hdiag, div_eq_zero_iff, reaction_eq_zero_iff_mem]
  exact ⟨fun h0 ↦ h0.resolve_right (sq_pos_of_pos hε).ne', Or.inl⟩
private lemma sol_iff_succ {R : ℝ → ℝ → ℝ} {u₀ : ℝ} {u : ℕ → ℝ} :
    (u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → R (u (n - 1)) (u n) = 0) ↔
      u 0 = u₀ ∧ ∀ n : ℕ, R (u n) (u (n + 1)) = 0 := by
  refine and_congr_right' ⟨fun h n ↦ h (n + 1) (Nat.le_add_left 1 n), fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact h k
private lemma cubic_step_ord {R : ℝ → ℝ} {step a b c d h y : ℝ} {ha : 0 < a}
    {hd : b ^ 2 ≤ 3 * a * c} (hh : 0 < h) (hstep : step = Polynomial.monotoneCubicRoot ha hd d)
    (hid : ∀ z, h * R z = Polynomial.evalCubic a b c d z) :
    (step = y ↔ R y = 0) ∧ (y ≤ step ↔ R y ≤ 0) ∧ (step ≤ y ↔ 0 ≤ R y) ∧
      (y < step ↔ R y < 0) ∧ (step < y ↔ 0 < R y) := by
  rw [hstep, Polynomial.monotoneCubicRoot_eq_iff, Polynomial.le_monotoneCubicRoot_iff,
    Polynomial.monotoneCubicRoot_le_iff, Polynomial.lt_monotoneCubicRoot_iff,
    Polynomial.monotoneCubicRoot_lt_iff, ← hid y]
  exact ⟨mul_eq_zero_iff_left hh.ne', ⟨fun h ↦ by nlinarith, mul_nonpos_of_nonneg_of_nonpos hh.le⟩,
    ⟨fun h ↦ by nlinarith, mul_nonneg hh.le⟩, ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg hh⟩,
    ⟨fun h ↦ by nlinarith, mul_pos hh⟩⟩
private lemma sol_iff_eq_seq {R : ℝ → ℝ → ℝ} {step : ℝ → ℝ} {seq : ℝ → ℕ → ℝ}
    (heq : ∀ y x, step y = x ↔ R y x = 0) (hz : ∀ u₀, seq u₀ 0 = u₀)
    (hs : ∀ u₀ n, seq u₀ (n + 1) = step (seq u₀ n)) {u₀ : ℝ} {u : ℕ → ℝ} :
    (u 0 = u₀ ∧ ∀ n, 1 ≤ n → R (u (n - 1)) (u n) = 0) ↔ u = seq u₀ := by
  rw [sol_iff_succ]; refine ⟨fun hu ↦ funext fun n ↦ ?_,
    fun h ↦ h ▸ ⟨hz u₀, fun n ↦ by rw [hs]; exact (heq _ _).mp rfl⟩⟩
  induction n with | zero => exact hu.1.trans (hz u₀).symm | succ n ih =>
    rw [hs, ← ih]; exact ((heq _ _).mpr (hu.2 n)).symm
private lemma seq_neg_eq {step : ℝ → ℝ} {seq : ℝ → ℕ → ℝ} (hneg : ∀ y, step (-y) = -step y)
    (hz : ∀ u₀, seq u₀ 0 = u₀) (hs : ∀ u₀ n, seq u₀ (n + 1) = step (seq u₀ n))
    (u₀ : ℝ) (n : ℕ) : seq (-u₀) n = -seq u₀ n := by
  induction n with | zero => rw [hz, hz] | succ _ ih => rw [hs, hs, ih, hneg]
private lemma seq_eq_sign_of_mem {step : ℝ → ℝ} {seq : ℝ → ℕ → ℝ} (hz : ∀ u₀, seq u₀ 0 = u₀)
    (hs : ∀ u₀ n, seq u₀ (n + 1) = step (seq u₀ n)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (hfix : step u₀ = u₀) (n : ℕ) :
    seq u₀ n = Real.sign u₀ := by
  have hc : seq u₀ n = u₀ := by
    induction n with | zero => exact hz u₀ | succ _ ih => rw [hs, ih, hfix]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₀
  rcases hu₀ with rfl | rfl | rfl <;> simp only [hc, Real.sign_zero, Real.sign_neg, Real.sign_one]
private lemma threshold_pos {thr P : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hthr : ∀ v, thr v = if 1 < |v| then ε ^ 2 / P |v| else ε ^ 2)
    (hP1 : ∀ v, 1 ≤ v → 1 ≤ P v) (u₀ : ℝ) : 0 < thr u₀ := by
  rw [hthr]; split_ifs with h
  · exact div_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le (hP1 |u₀| h.le))
  · exact sq_pos_of_pos hε
private lemma threshold_le_two_mul_sq {thr P : ℝ → ℝ} (ε : ℝ)
    (hthr : ∀ v, thr v = if 1 < |v| then ε ^ 2 / P |v| else ε ^ 2)
    (hP1 : ∀ v, 1 ≤ v → 1 ≤ P v) (u₀ : ℝ) : thr u₀ ≤ 2 * ε ^ 2 := by
  have h1 : thr u₀ ≤ ε ^ 2 := by
    rw [hthr]; split_ifs with h; exacts [div_le_self (sq_nonneg ε) (hP1 |u₀| h.le), le_rfl]
  exact h1.trans (by nlinarith [sq_nonneg ε])
private lemma sInf_range_threshold {thr P : ℝ → ℝ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hthr : ∀ v, thr v = if 1 < |v| then ε ^ 2 / P |v| else ε ^ 2)
    (hP1 : ∀ v, 1 ≤ v → 1 ≤ P v) (hPu : ∀ v, 1 < v → v / C ≤ P v) :
    BddBelow (Set.range thr) ∧ sInf (Set.range thr) = 0 := by
  have hpos := threshold_pos hε hthr hP1
  have hlim : Filter.Tendsto (fun u₀ : ℝ ↦ C * ε ^ 2 * u₀⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (C * ε ^ 2)
  refine sInf_range_eq_zero_of_pos_of_tendsto hpos
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun u₀ ↦ (hpos u₀).le) ?_)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u₀ hu₀
  have hv0 : 0 < u₀ := zero_lt_one.trans hu₀; rw [hthr]; simp only [abs_of_pos hv0, hu₀, ↓reduceIte]
  exact (div_le_div_of_nonneg_left (sq_nonneg ε) (div_pos hv0 hC) (hPu u₀ hu₀)).trans_eq
    (by rw [div_div_eq_mul_div, mul_comm, div_eq_mul_inv])
private lemma residual_at_one {R g : ℝ → ℝ → ℝ} {P : ℝ → ℝ} {ε h γ : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hR : ∀ y x, R y x = (x - y) / h + g y x / ε ^ 2) (hg1 : g γ 1 = (γ - 1) * P γ) :
    R γ 1 = (γ - 1) * (h * P γ - ε ^ 2) / (ε ^ 2 * h) := by
  rw [hR, hg1]; field_simp [hε.ne', hh.ne']; ring
private lemma scheme_convergesMonotonically {R g : ℝ → ℝ → ℝ} {P thr step : ℝ → ℝ}
    {seq : ℝ → ℕ → ℝ} {ε h u₀ : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hR : ∀ y x, R y x = (x - y) / h + g y x / ε ^ 2) (hg1 : ∀ γ, g γ 1 = (γ - 1) * P γ)
    (hg_diag : ∀ L, g L L = reaction L) (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hP1 : P 1 = 1) (hPm : ∀ a b, 0 ≤ a → a ≤ b → P a ≤ P b)
    (hg_ge : ∀ x y, 1 ≤ x → 1 ≤ y → 0 ≤ g y x)
    (hg_le : ∀ x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → g y x ≤ 0)
    (hthr : ∀ v, thr v = if 1 < |v| then ε ^ 2 / P |v| else ε ^ 2)
    (hord : ∀ γ y, (step γ = y ↔ R γ y = 0) ∧ (y ≤ step γ ↔ R γ y ≤ 0) ∧
      (step γ ≤ y ↔ 0 ≤ R γ y) ∧ (y < step γ ↔ R γ y < 0) ∧ (step γ < y ↔ 0 < R γ y))
    (hz : ∀ v, seq v 0 = v) (hs : ∀ v n, seq v (n + 1) = step (seq v n))
    (hneg : ∀ v n, seq (-v) n = -seq v n) (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hvt : h ≤ thr u₀) :
    ConvergesMonotonicallyToSteadyState u₀ (seq u₀) := by
  have hr0 : ∀ y, R y (step y) = 0 := fun y ↦ (hord y _).1.mp rfl
  have hcont : Continuous (fun p : ℝ × ℝ ↦ R p.1 p.2) := by
    simp only [hR]
    exact ((continuous_snd.sub continuous_fst).div_const h).add (hg_cont.div_const (ε ^ 2))
  have hfix : ∀ L, 0 < L → R L L = 0 → L = 1 := fun L hL hr ↦ by
    rcases (diag_eq_zero_iff hε (by rw [hR, sub_self, zero_div, zero_add, hg_diag])).mp hr with
      rfl | rfl | rfl <;> linarith
  have hpos : ∀ v₀, (1 < v₀ ∨ v₀ ∈ Set.Ioo 0 1) → h ≤ thr v₀ →
      ConvergesMonotonicallyToSteadyState v₀ (seq v₀) := by
    rintro v₀ (hv1 | hvI) hv
    · rw [hthr, abs_of_pos (zero_lt_one.trans hv1)] at hv; simp only [hv1, ↓reduceIte] at hv
      have hp1 : 0 < P v₀ := by linarith [hP1 ▸ hPm 1 v₀ zero_le_one hv1.le]
      have hpv : h * P v₀ ≤ ε ^ 2 := (le_div_iff₀ hp1).mp hv
      have hsd : ∀ γ, 1 ≤ γ → γ ≤ v₀ → 1 ≤ step γ ∧ step γ ≤ γ := fun γ h1 hγv ↦ by
        have hpγ := mul_le_mul_of_nonneg_left (hPm γ v₀ (zero_le_one.trans h1) hγv) hh.le
        have hs1 : 1 ≤ step γ := (hord γ 1).2.1.mpr <| by
          rw [residual_at_one hε hh hR (hg1 γ)]; exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
        refine ⟨hs1, ?_⟩; by_contra! hgt; linarith [hr0 γ, hR γ (step γ),
          div_pos (sub_pos.mpr hgt) hh, div_nonneg (hg_ge (step γ) γ hs1 h1) (sq_nonneg ε)]
      have hb : ∀ n, 1 ≤ seq v₀ n ∧ seq v₀ n ≤ v₀ := fun n ↦ by
        induction n with | zero => rw [hz]; exact ⟨hv1.le, le_rfl⟩ | succ n ih =>
          rw [hs]; exact ⟨(hsd _ ih.1 ih.2).1, (hsd _ ih.1 ih.2).2.trans ih.2⟩
      exact convergesMonotonicallyToSteadyState_of_antitone_ge_one hv1 (hz v₀) (fun n ↦ (hb n).1)
        (fun n ↦ by rw [hs]; exact (hsd _ (hb n).1 (hb n).2).2) hcont
        (fun n ↦ by rw [hs]; exact hr0 _) (fun L hL hr ↦ hfix L (by linarith [hL.1]) hr)
    · rw [hthr, abs_of_pos hvI.1] at hv; simp only [not_lt.mpr hvI.2.le, ↓reduceIte] at hv
      have hsi : ∀ γ, 0 < γ → γ ≤ 1 → (0 < step γ ∧ step γ ≤ 1) ∧ γ ≤ step γ := fun γ h0 h1 ↦ by
        have hp : 0 < step γ := (hord γ 0).2.2.2.1.mpr <| by
          rw [hR]; linarith [div_neg_of_neg_of_pos (by linarith : 0 - γ < 0) hh,
            div_nonpos_of_nonpos_of_nonneg
              (hg_le 0 γ ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h1⟩) (sq_nonneg ε)]
        have hpγ := mul_le_mul_of_nonneg_left (hP1 ▸ hPm γ 1 h0.le h1) hh.le
        have hl : step γ ≤ 1 := (hord γ 1).2.2.1.mpr <| by
          rw [residual_at_one hε hh hR (hg1 γ)]; exact div_nonneg
            (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by positivity)
        refine ⟨⟨hp, hl⟩, ?_⟩; by_contra! hlt
        linarith [hr0 γ, hR γ (step γ), div_neg_of_neg_of_pos (sub_neg.mpr hlt) hh,
          div_nonpos_of_nonpos_of_nonneg (hg_le (step γ) γ ⟨hp.le, hl⟩ ⟨h0.le, h1⟩) (sq_nonneg ε)]
      have hb : ∀ n, 0 < seq v₀ n ∧ seq v₀ n ≤ 1 := fun n ↦ by
        induction n with | zero => rw [hz]; exact ⟨hvI.1, hvI.2.le⟩ | succ n ih =>
          rw [hs]; exact (hsi _ ih.1 ih.2).1
      exact convergesMonotonicallyToSteadyState_of_monotone_le_one hvI (hz v₀) (fun n ↦ (hb n).2)
        (fun n ↦ by rw [hs]; exact (hsi _ (hb n).1 (hb n).2).2) hcont
        (fun n ↦ by rw [hs]; exact hr0 _) (fun L hL hr ↦ hfix L (lt_of_lt_of_le hvI.1 hL.1) hr)
  rcases trichotomy_of_notMem_equilibria hu₀ with hp | hn
  · exact hpos u₀ hp hvt
  · have hc := (hpos (-u₀) hn (by simpa only [hthr, abs_neg] using hvt)).neg; rw [neg_neg] at hc
    rwa [show (fun n ↦ -seq (-u₀) n) = seq u₀ from funext fun n ↦ by rw [hneg, neg_neg]] at hc
private lemma odd_sol_overshoot {Sol : ℝ → (ℕ → ℝ) → Prop} {R g : ℝ → ℝ → ℝ} {P thr : ℝ → ℝ}
    {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh_pos : 0 < h) (hu₀ : 1 < |u₀|) (hh : thr u₀ < h)
    (hu : Sol u₀ u) (hu0 : u 0 = u₀) (hsol_neg : Sol (-u₀) (fun n ↦ -u n))
    (hR : ∀ y x, R y x = (x - y) / h + g y x / ε ^ 2) (hg1 : ∀ γ, g γ 1 = (γ - 1) * P γ)
    (hP1 : ∀ v, 1 ≤ v → 1 ≤ P v) (hthr : ∀ v, thr v = if 1 < |v| then ε ^ 2 / P |v| else ε ^ 2)
    (hstep1 : ∀ v₀ v, Sol v₀ v → R v₀ (v 1) = 0)
    (hg_diff : ∀ v₀ x, 1 < v₀ → 1 ≤ x → 0 ≤ g v₀ x - g v₀ 1) :
    Real.sign u₀ * u 1 < 1 ∧ ¬ ConvergesMonotonicallyToSteadyState u₀ u := by
  have hpos : ∀ v₀, 1 < v₀ → ∀ v, thr v₀ < h → Sol v₀ v → v 1 < 1 := fun v₀ hv₀ v hvh hv ↦ by
    by_contra! hv1; rw [hthr, abs_of_pos (zero_lt_one.trans hv₀)] at hvh
    simp only [hv₀, ↓reduceIte] at hvh
    have hgt : ε ^ 2 < h * P v₀ := (div_lt_iff₀ (zero_lt_one.trans_le (hP1 v₀ hv₀.le))).mp hvh
    have hr1 : 0 < R v₀ 1 := by
      rw [residual_at_one hε hh_pos hR (hg1 v₀)]
      exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have hd : 0 ≤ R v₀ (v 1) - R v₀ 1 := by
      rw [hR, hR, show (v 1 - v₀) / h + g v₀ (v 1) / ε ^ 2 - ((1 - v₀) / h + g v₀ 1 / ε ^ 2) =
        (v 1 - 1) / h + (g v₀ (v 1) - g v₀ 1) / ε ^ 2 by ring]
      exact add_nonneg (div_nonneg (by linarith) hh_pos.le)
        (div_nonneg (hg_diff v₀ (v 1) hv₀ hv1) (sq_nonneg ε))
    linarith [hstep1 v₀ v hv]
  have h1 : Real.sign u₀ * u 1 < 1 := by
    rcases lt_or_gt_of_ne (show u₀ ≠ 0 by rintro rfl; norm_num at hu₀) with hneg | hpos'
    · rw [abs_of_neg hneg] at hu₀; rw [Real.sign_of_neg hneg]
      linarith [hpos (-u₀) hu₀ (fun n ↦ -u n) (by simpa only [hthr, abs_neg] using hh) hsol_neg]
    · rw [abs_of_pos hpos'] at hu₀; rw [Real.sign_of_pos hpos', one_mul]; exact hpos u₀ hu₀ u hh hu
  exact ⟨h1, not_convergesMonotonicallyToSteadyState_of_overshoot hu₀ hu0 h1⟩
private lemma wrong_steady_of_step_neg_one {R : ℝ → ℝ → ℝ} {u₀ : ℝ} (hu₀ : 1 < u₀)
    (hstep0 : R u₀ (-1) = 0) (hfix : R (-1) (-1) = 0) :
    1 < |u₀| ∧ ∃ u : ℕ → ℝ, (u 0 = u₀ ∧ ∀ n : ℕ, R (u n) (u (n + 1)) = 0) ∧
      ConvergesToWrongSteadyState u₀ u := by
  let u : ℕ → ℝ := fun | 0 => u₀ | _ + 1 => -1
  refine ⟨by rwa [abs_of_pos (by linarith)], u, ⟨rfl, fun | 0 => hstep0 | _ + 1 => hfix⟩,
    convergesToWrongSteadyState_of_forall_pos_eq_neg_one (by linarith) fun n hn ↦ ?_⟩
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
private lemma odd_three_roots_of_sq {R : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h0 : R 0 = 0)
    (hneg : ∀ r, R (-r) = -R r) (hr0 : ∀ r, r ^ 2 = c → R r = 0) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧ R x₁ = 0 ∧ R x₂ = 0 ∧ R x₃ = 0 := by
  have hp := Real.sqrt_pos.mpr hc; have h := hr0 _ (Real.sq_sqrt hc.le)
  exact ⟨-Real.sqrt c, 0, Real.sqrt c, by linarith, hp, by rw [hneg, h, neg_zero], h0, h⟩

/-! ### 1. Crank--Nicolson scheme, monotone cubic solver, and modified energy -/

/-- One-step residual of the Crank--Nicolson scheme. -/
noncomputable def cnResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + reaction uNext / (2 * ε ^ 2) + reaction uPrev / (2 * ε ^ 2)
theorem cnResidual_def (ε h : ℝ) : cnResidual ε h = fun uPrev uNext ↦
    (uNext - uPrev) / h + reaction uNext / (2 * ε ^ 2) + reaction uPrev / (2 * ε ^ 2) := by rfl
@[simp low, grind =] theorem cnResidual_apply (ε h uPrev uNext : ℝ) : cnResidual ε h uPrev uNext =
    (uNext - uPrev) / h + reaction uNext / (2 * ε ^ 2) + reaction uPrev / (2 * ε ^ 2) := by rfl
@[simp] theorem cnResidual_neg (ε h y x : ℝ) : cnResidual ε h (-y) (-x) = -cnResidual ε h y x := by
  simp only [cnResidual_apply, reaction_neg]; ring
private lemma cnResidual_split (ε h y x : ℝ) :
    cnResidual ε h y x = (x - y) / h + ((reaction x + reaction y) / 2) / ε ^ 2 := by
  rw [cnResidual_apply]; ring
/-- Trajectory predicate for the Crank--Nicolson scheme with initial value $u_0$. -/
def IsCNSol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → cnResidual ε h (u (n - 1)) (u n) = 0
theorem isCNSol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) :
    IsCNSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → cnResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isCNSol_iff {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsCNSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → cnResidual ε h (u (n - 1)) (u n) = 0 := by rfl
theorem isCNSol_iff_succ {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsCNSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, cnResidual ε h (u n) (u (n + 1)) = 0 := sol_iff_succ
theorem IsCNSol.neg {ε h u₀ : ℝ} {u : ℕ → ℝ} (hu : IsCNSol ε h u₀ u) :
    IsCNSol ε h (-u₀) (fun n ↦ -u n) :=
  isCNSol_iff_succ.mpr ⟨by rw [(isCNSol_iff_succ.mp hu).1],
    fun n ↦ by rw [cnResidual_neg, (isCNSol_iff_succ.mp hu).2 n, neg_zero]⟩
private lemma cn_mul_evalCubic {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (y x : ℝ) :
    h * cnResidual ε h y x = Polynomial.evalCubic (h / (2 * ε ^ 2)) 0
      (1 - h / (2 * ε ^ 2)) (h / (2 * ε ^ 2) * reaction y - y) x := by
  rw [cnResidual_apply, Polynomial.evalCubic_apply, reaction_apply x]
  field_simp [hε.ne', hh.ne']; ring
theorem cnResidual_eq_zero_iff_evalCubic {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) {uPrev uNext : ℝ} :
    cnResidual ε h uPrev uNext = 0 ↔ Polynomial.evalCubic (h / (2 * ε ^ 2)) 0
      (1 - h / (2 * ε ^ 2)) (h / (2 * ε ^ 2) * reaction uPrev - uPrev) uNext = 0 := by
  rw [← cn_mul_evalCubic hε hh uPrev uNext, mul_eq_zero_iff_left hh.ne']
theorem cn_cubic_disc_nonneg {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2) :
    (0 : ℝ) ^ 2 ≤ 3 * (h / (2 * ε ^ 2)) * (1 - h / (2 * ε ^ 2)) := by
  nlinarith [(div_pos hh₀ (by positivity : 0 < 2 * ε ^ 2)).le,
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hh)]

section CNStep
variable {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
/-- Unique next-step Crank--Nicolson operator when $0 < h \le 2\varepsilon^2$. -/
noncomputable def cnStep (y : ℝ) : ℝ := Polynomial.monotoneCubicRoot (div_pos hh₀ (by positivity))
  (cn_cubic_disc_nonneg hε hh₀ hh) (h / (2 * ε ^ 2) * reaction y - y)
theorem cnStep_def (y : ℝ) : cnStep hε hh₀ hh y = Polynomial.monotoneCubicRoot
    (div_pos hh₀ (by positivity)) (cn_cubic_disc_nonneg hε hh₀ hh)
    (h / (2 * ε ^ 2) * reaction y - y) := by rfl
theorem cnStep_eq_iff {uPrev y : ℝ} : cnStep hε hh₀ hh uPrev = y ↔ cnResidual ε h uPrev y = 0 :=
  (cubic_step_ord hh₀ (cnStep_def hε hh₀ hh uPrev) (cn_mul_evalCubic hε hh₀ uPrev)).1
@[simp, grind =] theorem cnResidual_cnStep (y : ℝ) : cnResidual ε h y (cnStep hε hh₀ hh y) = 0 :=
  (cnStep_eq_iff hε hh₀ hh).mp rfl
@[simp] theorem cnStep_neg (y : ℝ) : cnStep hε hh₀ hh (-y) = -cnStep hε hh₀ hh y := by
  rw [cnStep_eq_iff, cnResidual_neg, cnResidual_cnStep, neg_zero]
/-- Canonical Crank--Nicolson trajectory when $0 < h \le 2\varepsilon^2$. -/
noncomputable def cnSeq (u₀ : ℝ) : ℕ → ℝ | 0 => u₀ | n + 1 => cnStep hε hh₀ hh (cnSeq u₀ n)
@[simp] theorem cnSeq_zero (u₀ : ℝ) : cnSeq hε hh₀ hh u₀ 0 = u₀ := by rfl
@[simp] theorem cnSeq_succ (u₀ : ℝ) (n : ℕ) :
    cnSeq hε hh₀ hh u₀ (n + 1) = cnStep hε hh₀ hh (cnSeq hε hh₀ hh u₀ n) := by rfl
theorem isCNSol_iff_eq_cnSeq {u₀ : ℝ} {u : ℕ → ℝ} : IsCNSol ε h u₀ u ↔ u = cnSeq hε hh₀ hh u₀ := by
  rw [isCNSol_iff]; exact sol_iff_eq_seq (fun y x ↦ cnStep_eq_iff hε hh₀ hh (uPrev := y) (y := x))
    (cnSeq_zero hε hh₀ hh) (cnSeq_succ hε hh₀ hh)
@[simp] theorem cnSeq_neg (u₀ : ℝ) (n : ℕ) : cnSeq hε hh₀ hh (-u₀) n = -cnSeq hε hh₀ hh u₀ n :=
  seq_neg_eq (cnStep_neg hε hh₀ hh) (cnSeq_zero hε hh₀ hh) (cnSeq_succ hε hh₀ hh) u₀ n
include hε hh₀ hh in
theorem cn_existsUnique_step (uPrev : ℝ) : ∃! uNext : ℝ, cnResidual ε h uPrev uNext = 0 :=
  ⟨cnStep hε hh₀ hh uPrev, cnResidual_cnStep hε hh₀ hh uPrev,
    fun _ hy ↦ ((cnStep_eq_iff hε hh₀ hh).mpr hy).symm⟩
include hε hh₀ hh in
theorem existsUnique_isCNSol (u₀ : ℝ) : ∃! u : ℕ → ℝ, IsCNSol ε h u₀ u :=
  ⟨_, (isCNSol_iff_eq_cnSeq hε hh₀ hh).mpr rfl, fun _ ↦ (isCNSol_iff_eq_cnSeq hε hh₀ hh).mp⟩
end CNStep
theorem cn_exists_three_steps_of_gt {ε h : ℝ} (hε : 0 < ε) (hh : 2 * ε ^ 2 < h) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      cnResidual ε h 0 x₁ = 0 ∧ cnResidual ε h 0 x₂ = 0 ∧ cnResidual ε h 0 x₃ = 0 := by
  have hh₀ : 0 < h := lt_trans (by positivity) hh
  refine odd_three_roots_of_sq (sub_pos.mpr ((div_lt_one hh₀).mpr hh))
    (by simp [cnResidual_apply])
    (fun r ↦ by simpa only [neg_zero] using cnResidual_neg ε h 0 r) fun r hr_sq ↦ ?_
  field_simp [hh₀.ne'] at hr_sq; rw [cnResidual_apply, reaction_zero, reaction_apply]
  field_simp [hε.ne', hh₀.ne']; linear_combination r * hr_sq

/-- Modified discrete energy $\tilde{E}_{\varepsilon,h}(u)$ of the Crank--Nicolson scheme. -/
noncomputable def cnModEnergy (ε h u : ℝ) : ℝ := energy ε u + h / (4 * ε ^ 4) * reaction u ^ 2
theorem cnModEnergy_def (ε h : ℝ) :
    cnModEnergy ε h = fun u ↦ energy ε u + h / (4 * ε ^ 4) * reaction u ^ 2 := by rfl
@[simp low, grind =] theorem cnModEnergy_apply (ε h u : ℝ) :
    cnModEnergy ε h u = energy ε u + h / (4 * ε ^ 4) * reaction u ^ 2 := by rfl
theorem cnModEnergy_step_le {ε h y x : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
    (hstep : cnResidual ε h y x = 0) : cnModEnergy ε h x ≤ cnModEnergy ε h y := by
  have hrel : 2 * ε ^ 2 * (x - y) + h * (reaction x + reaction y) = 0 := by
    have hm : 2 * ε ^ 2 * h * cnResidual ε h y x = 0 := by rw [hstep, mul_zero]
    rw [cnResidual_apply] at hm; field_simp [hε.ne', hh₀.ne'] at hm; linarith
  have hid : 4 * ε ^ 4 * h * (cnModEnergy ε h x - cnModEnergy ε h y) =
      (2 * ε ^ 2 * (x - y) + h * (reaction x + reaction y)) *
        (h * (reaction x - reaction y) + 2 * ε ^ 2 * (x - y)) -
      ε ^ 2 * (x - y) ^ 2 * (2 * (2 * ε ^ 2 - h) + h * (2 * x ^ 2 + (x + y) ^ 2)) := by
    simp only [cnModEnergy_apply, energy_apply_explicit, reaction_apply]; field_simp [hε.ne']; ring
  rw [hrel, zero_mul, zero_sub] at hid; have hfac : 0 < 4 * ε ^ 4 * h := by positivity
  have hrhs : 0 ≤ ε ^ 2 * (x - y) ^ 2 * (2 * (2 * ε ^ 2 - h) + h * (2 * x ^ 2 + (x + y) ^ 2)) :=
    mul_nonneg (by positivity) (add_nonneg (by linarith) (mul_nonneg hh₀.le (by positivity)))
  nlinarith
theorem cn_modEnergy_antitone {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh₀ : 0 < h)
    (hh : h ≤ 2 * ε ^ 2) (hu : IsCNSol ε h u₀ u) : Antitone (fun n ↦ cnModEnergy ε h (u n)) ∧
      ∀ n : ℕ, 1 ≤ n → cnModEnergy ε h (u n) ≤ cnModEnergy ε h (u (n - 1)) := by
  have hsucc : ∀ n, cnModEnergy ε h (u (n + 1)) ≤ cnModEnergy ε h (u n) := fun n ↦
    cnModEnergy_step_le hε hh₀ hh ((isCNSol_iff_succ.mp hu).2 n)
  refine ⟨antitone_nat_of_succ_le (f := fun n ↦ cnModEnergy ε h (u n)) hsucc, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hsucc k
theorem cn_exists_wrongSteadyState_rel {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ∃ u : ℕ → ℝ, IsCNSol ε h u₀ u ∧ ConvergesToWrongSteadyState u₀ u := by
  set s := Real.sqrt (1 + 8 * ε ^ 2 / h); set u₀ := (1 + s) / 2
  have hs_gt : 1 < s := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (by norm_num) (lt_add_of_pos_right 1 (by positivity))
  have hs_sq : s ^ 2 = 1 + 8 * ε ^ 2 / h := Real.sq_sqrt (by positivity)
  have hq : u₀ ^ 2 - u₀ = 2 * ε ^ 2 / h := by dsimp only [u₀]; linear_combination hs_sq / 4
  have hstep0 : cnResidual ε h u₀ (-1) = 0 := by
    rw [show cnResidual ε h u₀ (-1) = (u₀ + 1) * (u₀ ^ 2 - u₀ - 2 * ε ^ 2 / h) / (2 * ε ^ 2) by
      rw [cnResidual_apply, reaction_neg_one, reaction_apply]; field_simp [hε.ne', hh.ne']; ring,
      hq, sub_self, mul_zero, zero_div]
  obtain ⟨habs, u, hsol, hw⟩ := wrong_steady_of_step_neg_one (by dsimp only [u₀]; linarith) hstep0
    (by simp [cnResidual_apply])
  exact ⟨u₀, habs, u, isCNSol_iff_succ.mpr hsol, hw⟩
theorem cn_exists_wrongSteadyState {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ConvergesToWrongSteadyState u₀ (cnSeq hε hh₀ hh u₀) := by
  obtain ⟨u₀, hu₀, u, hu, hw⟩ := cn_exists_wrongSteadyState_rel hε hh₀
  exact ⟨u₀, hu₀, (isCNSol_iff_eq_cnSeq hε hh₀ hh).mp hu ▸ hw⟩

/-! ### 2. Crank--Nicolson threshold, monotone convergence, oscillation, and free energy -/

/-- Critical step threshold $h^*(u_0, \varepsilon)$ for Crank--Nicolson. -/
noncomputable def cnThreshold (ε u₀ : ℝ) : ℝ :=
  if 1 < |u₀| then 2 * ε ^ 2 / (u₀ ^ 2 + |u₀|) else ε ^ 2
theorem cnThreshold_def (ε u₀ : ℝ) :
    cnThreshold ε u₀ = if 1 < |u₀| then 2 * ε ^ 2 / (u₀ ^ 2 + |u₀|) else ε ^ 2 := by rfl
@[simp] theorem cnThreshold_of_one_lt_abs (ε : ℝ) {u₀ : ℝ} (hu₀ : 1 < |u₀|) :
    cnThreshold ε u₀ = 2 * ε ^ 2 / (u₀ ^ 2 + |u₀|) := by
  simp only [cnThreshold_def, hu₀, ↓reduceIte]
@[simp] theorem cnThreshold_of_abs_le_one (ε : ℝ) {u₀ : ℝ} (hu₀ : |u₀| ≤ 1) :
    cnThreshold ε u₀ = ε ^ 2 := by simp only [cnThreshold_def, not_lt.mpr hu₀, ↓reduceIte]
@[simp] theorem cnThreshold_neg (ε u₀ : ℝ) : cnThreshold ε (-u₀) = cnThreshold ε u₀ := by
  simp only [cnThreshold_def, abs_neg, neg_sq]
private lemma cnThreshold_eq_P (ε v : ℝ) :
    cnThreshold ε v = if 1 < |v| then ε ^ 2 / ((|v| ^ 2 + |v|) / 2) else ε ^ 2 := by
  simp only [cnThreshold_def, div_div_eq_mul_div, sq_abs, mul_comm (ε ^ 2)]
theorem cnThreshold_pos {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) : 0 < cnThreshold ε u₀ :=
  threshold_pos (P := fun v ↦ (v ^ 2 + v) / 2) hε (cnThreshold_eq_P ε) (fun _ _ ↦ by nlinarith) u₀
theorem cnThreshold_le_two_mul_sq (ε u₀ : ℝ) : cnThreshold ε u₀ ≤ 2 * ε ^ 2 :=
  threshold_le_two_mul_sq (P := fun v ↦ (v ^ 2 + v) / 2) ε (cnThreshold_eq_P ε)
    (fun _ _ ↦ by nlinarith) u₀
theorem sInf_range_cnThreshold {ε : ℝ} (hε : 0 < ε) :
    BddBelow (Set.range (cnThreshold ε)) ∧ sInf (Set.range (cnThreshold ε)) = 0 :=
  sInf_range_threshold (P := fun v ↦ (v ^ 2 + v) / 2) (C := 2) (by norm_num) hε
    (cnThreshold_eq_P ε) (fun _ _ ↦ by nlinarith) (fun _ _ ↦ by nlinarith)
theorem cnSeq_eq_sign_of_mem {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) : cnSeq hε hh₀ hh u₀ n = Real.sign u₀ :=
  seq_eq_sign_of_mem (cnSeq_zero hε hh₀ hh) (cnSeq_succ hε hh₀ hh) hu₀
    ((cnStep_eq_iff hε hh₀ hh).mpr
      ((diag_eq_zero_iff hε (by simp only [cnResidual_apply]; ring)).mpr hu₀)) n
theorem cn_convergesMonotonicallyToSteadyState {ε h u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (cnThreshold ε u₀)) :
    ConvergesMonotonicallyToSteadyState u₀
      (cnSeq hε hh.1 (hh.2.trans (cnThreshold_le_two_mul_sq ε u₀)) u₀) := by
  have hh_le := hh.2.trans (cnThreshold_le_two_mul_sq ε u₀)
  exact scheme_convergesMonotonically hε hh.1 (cnResidual_split ε h)
    (P := fun v ↦ (v ^ 2 + v) / 2) (fun _ ↦ by simp only [reaction_apply]; ring) (fun _ ↦ by ring)
    (by simp only [reaction_apply]; fun_prop) (by norm_num) (fun _ _ _ _ ↦ by nlinarith)
    (fun _ _ hx hy ↦ div_nonneg
      (add_nonneg (reaction_nonneg_of_one_le hx) (reaction_nonneg_of_one_le hy)) (by norm_num))
    (fun _ _ hx hy ↦ div_nonpos_of_nonpos_of_nonneg
      (add_nonpos (reaction_nonpos_of_mem_Icc hx) (reaction_nonpos_of_mem_Icc hy)) (by norm_num))
    (cnThreshold_eq_P ε)
    (fun γ _ ↦ cubic_step_ord hh.1 (cnStep_def hε hh.1 hh_le γ) (cn_mul_evalCubic hε hh.1 γ))
    (cnSeq_zero hε hh.1 hh_le) (cnSeq_succ hε hh.1 hh_le) (cnSeq_neg hε hh.1 hh_le) hu₀ hh.2
theorem isCNSol_convergesMonotonicallyToSteadyState {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (cnThreshold ε u₀))
    (hu : IsCNSol ε h u₀ u) : ConvergesMonotonicallyToSteadyState u₀ u := by
  rw [(isCNSol_iff_eq_cnSeq hε hh.1 (hh.2.trans (cnThreshold_le_two_mul_sq ε u₀))).mp hu]
  exact cn_convergesMonotonicallyToSteadyState hε hu₀ hh
theorem cn_not_convergesMonotonicallyToSteadyState_of_gt {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hu₀ : 1 < |u₀|) (hh : cnThreshold ε u₀ < h) (hu : IsCNSol ε h u₀ u) :
    Real.sign u₀ * u 1 < 1 ∧ ¬ ConvergesMonotonicallyToSteadyState u₀ u := by
  refine odd_sol_overshoot hε ((cnThreshold_pos hε u₀).trans hh) hu₀ hh hu hu.1 hu.neg
    (cnResidual_split ε h) (P := fun v ↦ (v ^ 2 + v) / 2)
    (fun _ ↦ by simp only [reaction_apply]; ring) (fun _ _ ↦ by nlinarith) (cnThreshold_eq_P ε)
    (fun _ v hv ↦ by have ⟨h0, hs⟩ := isCNSol_iff_succ.mp hv; simpa only [h0] using hs 0)
    fun v₀ x _ hx1 ↦ ?_
  rw [show (reaction x + reaction v₀) / 2 - (reaction 1 + reaction v₀) / 2 = reaction x / 2 by
    rw [reaction_one]; ring]
  exact div_nonneg (reaction_nonneg_of_one_le hx1) (by norm_num)
theorem cn_oscillates_of_mem_Ioc {ε h : ℝ} (hε : 0 < ε) (hh_gt : ε ^ 2 < h)
    (hh_le : h ≤ 2 * ε ^ 2) : ∃ u₀ : ℝ, 0 < |u₀| ∧ |u₀| < 1 ∧
      ¬ IsMonotoneSeq (cnSeq hε (lt_trans (sq_pos_of_pos hε) hh_gt) hh_le u₀) := by
  have hh₀ : 0 < h := lt_trans (sq_pos_of_pos hε) hh_gt
  set q := 2 * ε ^ 2 / h; set δ := (2 - q) / 6; set u₀ := 1 - δ
  have hq_lt : q < 2 := (div_lt_iff₀ hh₀).mpr (by linarith)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hu₀_pos : 0 < u₀ := by dsimp only [u₀, δ]; linarith [show 0 < q by positivity]
  have hu₀_lt : u₀ < 1 := by dsimp only [u₀]; linarith
  have hq_lt' : q < u₀ ^ 2 + u₀ := by
    rw [show u₀ ^ 2 + u₀ = 1 + q / 2 + δ ^ 2 by dsimp only [u₀, δ]; ring]
    nlinarith [sq_pos_of_pos hδ_pos]
  have hquad_gt : ε ^ 2 < h * ((u₀ ^ 2 + u₀) / 2) := by linarith [(div_lt_iff₀ hh₀).mp hq_lt']
  have hu1_gt : 1 < cnSeq hε hh₀ hh_le u₀ 1 := by
    rw [cnSeq_succ, cnSeq_zero,
      (cubic_step_ord hh₀ (cnStep_def hε hh₀ hh_le u₀) (cn_mul_evalCubic hε hh₀ u₀)).2.2.2.1,
      residual_at_one (P := fun v ↦ (v ^ 2 + v) / 2) hε hh₀ (cnResidual_split ε h)
        (by simp only [reaction_apply]; ring)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
  have hu2_lt : cnSeq hε hh₀ hh_le u₀ 2 < cnSeq hε hh₀ hh_le u₀ 1 := by
    set u₁ := cnSeq hε hh₀ hh_le u₀ 1
    rw [show cnSeq hε hh₀ hh_le u₀ 2 = cnStep hε hh₀ hh_le u₁ from rfl,
      (cubic_step_ord hh₀ (cnStep_def hε hh₀ hh_le u₁) (cn_mul_evalCubic hε hh₀ u₁)).2.2.2.2,
      show cnResidual ε h u₁ u₁ = reaction u₁ / ε ^ 2 by simp only [cnResidual_apply]; ring]
    exact div_pos (reaction_pos_of_one_lt hu1_gt) (sq_pos_of_pos hε)
  exact ⟨u₀, by rwa [abs_of_pos hu₀_pos], by rwa [abs_of_pos hu₀_pos],
    not_isMonotoneSeq_of_lt_gt (i := 0) (j := 1) (k := 2) (by omega) (by omega)
      (by rw [cnSeq_zero]; exact hu₀_lt.trans hu1_gt) hu2_lt⟩
theorem cn_energy_step_ineq {ε h uPrev uNext : ℝ} (hε : 0 < ε) (hh₀ : 0 < h)
    (hstep : cnResidual ε h uPrev uNext = 0) : energy ε uNext - energy ε uPrev +
      (uNext ^ 2 - uPrev ^ 2) * (1 - uNext * uPrev) / (4 * ε ^ 2) ≤ 0 := by
  rw [show energy ε uNext - energy ε uPrev +
      (uNext ^ 2 - uPrev ^ 2) * (1 - uNext * uPrev) / (4 * ε ^ 2) =
      (uNext - uPrev) / 2 * cnResidual ε h uPrev uNext - (uNext - uPrev) ^ 2 / (2 * h) by
    simp only [energy_apply_explicit, cnResidual_apply, reaction_apply]
    field_simp [hε.ne', hh₀.ne']; ring, hstep, mul_zero, zero_sub]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by linarith))
private lemma step_prod_nonneg_of_pos {u₀ : ℝ} {u : ℕ → ℝ} (hu₀ : 0 < u₀) (hu0 : u 0 = u₀)
    (hc : ConvergesMonotonicallyToSteadyState u₀ u) (n : ℕ) :
    0 ≤ (u (n + 1) ^ 2 - u n ^ 2) * (1 - u (n + 1) * u n) := by
  rw [convergesMonotonicallyToSteadyState_iff, isMonotoneSeq_iff, convergesToSteadyState_iff,
    Real.sign_of_pos hu₀] at hc; rcases hc with ⟨hm | ha, hlim⟩
  · have h1 : u (n + 1) ≤ 1 := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨_, fun _ h ↦ hm h⟩)
    have h0 : 0 < u n := hu₀.trans_le (hu0 ▸ hm (Nat.zero_le n))
    exact mul_nonneg (by nlinarith [hm (Nat.le_succ n)]) (by nlinarith [hm (Nat.le_succ n)])
  · have h1 : 1 ≤ u (n + 1) := le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨_, fun _ h ↦ ha h⟩)
    exact mul_nonneg_of_nonpos_of_nonpos
      (by nlinarith [ha (Nat.le_succ n)]) (by nlinarith [ha (Nat.le_succ n)])
theorem isCNSol_isEnergyStable {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hh : h ∈ Set.Ioc 0 (cnThreshold ε u₀)) (hu : IsCNSol ε h u₀ u) : IsEnergyStable ε u := by
  have hh_le := hh.2.trans (cnThreshold_le_two_mul_sq ε u₀)
  by_cases heq : u₀ ∈ ({0, 1, -1} : Set ℝ)
  · rw [(isCNSol_iff_eq_cnSeq hε hh.1 hh_le).mp hu, isEnergyStable_iff_forall_le]; intro n
    rw [cnSeq_eq_sign_of_mem hε hh.1 hh_le heq (n + 1), cnSeq_eq_sign_of_mem hε hh.1 hh_le heq n]
  · have hpos : ∀ {v₀ : ℝ} {v : ℕ → ℝ}, (1 < v₀ ∨ v₀ ∈ Set.Ioo 0 1) →
        h ∈ Set.Ioc 0 (cnThreshold ε v₀) → IsCNSol ε h v₀ v → IsEnergyStable ε v := by
      intro v₀ v hv₀ h' hv; rw [isEnergyStable_iff_forall_le]; intro n
      have hv_pos : 0 < v₀ := by rcases hv₀ with h1 | hI; exacts [zero_lt_one.trans h1, hI.1]
      have hne : v₀ ∉ ({0, 1, -1} : Set ℝ) := by
        rintro (rfl | rfl | rfl) <;> rcases hv₀ with h1 | ⟨h0, h2⟩ <;> linarith
      have hc := isCNSol_convergesMonotonicallyToSteadyState hε hne h' hv
      have hrem : 0 ≤ (v (n + 1) ^ 2 - v n ^ 2) * (1 - v (n + 1) * v n) / (4 * ε ^ 2) :=
        div_nonneg (step_prod_nonneg_of_pos hv_pos hv.1 hc n) (by positivity)
      linarith [cn_energy_step_ineq hε hh.1 ((isCNSol_iff_succ.mp hv).2 n)]
    rcases trichotomy_of_notMem_equilibria heq with hp | hn
    · exact hpos hp hh hu
    · simpa only [neg_neg] using (hpos hn ⟨hh.1, by rw [cnThreshold_neg]; exact hh.2⟩ hu.neg).neg
theorem cn_isEnergyStable {ε h u₀ : ℝ} (hε : 0 < ε) (hh : h ∈ Set.Ioc 0 (cnThreshold ε u₀)) :
    IsEnergyStable ε (cnSeq hε hh.1 (hh.2.trans (cnThreshold_le_two_mul_sq ε u₀)) u₀) :=
  isCNSol_isEnergyStable hε hh
    ((isCNSol_iff_eq_cnSeq hε hh.1 (hh.2.trans (cnThreshold_le_two_mul_sq ε u₀))).mpr rfl)

/-! ### 3. Modified Crank--Nicolson scheme: exact energy dissipation and monotone convergence -/

/-- Divided-difference reaction $\tilde{f}(u, u_{\mathrm{prev}})$ for the modCN scheme. -/
noncomputable def modCNDividedReaction (u uPrev : ℝ) : ℝ :=
  if u ≠ uPrev then (potential u - potential uPrev) / (u - uPrev) else reaction u
theorem modCNDividedReaction_def (u uPrev : ℝ) : modCNDividedReaction u uPrev =
    if u ≠ uPrev then (potential u - potential uPrev) / (u - uPrev) else reaction u := by rfl
theorem modCNDividedReaction_eq (u uPrev : ℝ) :
    modCNDividedReaction u uPrev = (u + uPrev) / 2 * ((u ^ 2 + uPrev ^ 2) / 2 - 1) := by
  by_cases hne : u = uPrev
  · subst hne
    simp only [modCNDividedReaction_def, ne_eq, not_true_eq_false, ↓reduceIte, reaction_apply]; ring
  · simp only [modCNDividedReaction_def, ne_eq, hne, not_false_eq_true, ↓reduceIte, potential_apply]
    field_simp [sub_ne_zero.mpr hne]; ring
/-- One-step residual of the modified Crank--Nicolson scheme. -/
noncomputable def modCNResidual (ε h uPrev uNext : ℝ) : ℝ :=
  (uNext - uPrev) / h + (uNext + uPrev) / 2 * ((uNext ^ 2 + uPrev ^ 2) / 2 - 1) / ε ^ 2
theorem modCNResidual_def (ε h : ℝ) : modCNResidual ε h = fun uPrev uNext ↦
    (uNext - uPrev) / h + (uNext + uPrev) / 2 * ((uNext ^ 2 + uPrev ^ 2) / 2 - 1) / ε ^ 2 := by rfl
@[simp low, grind =] theorem modCNResidual_apply (ε h uPrev uNext : ℝ) :
    modCNResidual ε h uPrev uNext =
      (uNext - uPrev) / h + (uNext + uPrev) / 2 * ((uNext ^ 2 + uPrev ^ 2) / 2 - 1) / ε ^ 2 :=
  by rfl
theorem modCNResidual_eq_divided (ε h uPrev uNext : ℝ) : modCNResidual ε h uPrev uNext =
    (uNext - uPrev) / h + modCNDividedReaction uNext uPrev / ε ^ 2 := by
  rw [modCNResidual_apply, modCNDividedReaction_eq]
@[simp] theorem modCNResidual_neg (ε h y x : ℝ) :
    modCNResidual ε h (-y) (-x) = -modCNResidual ε h y x := by simp only [modCNResidual_apply]; ring
/-- Trajectory predicate for the modified Crank--Nicolson scheme with initial value $u_0$. -/
def IsModCNSol (ε h u₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → modCNResidual ε h (u (n - 1)) (u n) = 0
theorem isModCNSol_def (ε h u₀ : ℝ) (u : ℕ → ℝ) : IsModCNSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → modCNResidual ε h (u (n - 1)) (u n) = 0 := by rfl
@[simp, grind =] theorem isModCNSol_iff {ε h u₀ : ℝ} {u : ℕ → ℝ} : IsModCNSol ε h u₀ u ↔
    u 0 = u₀ ∧ ∀ n : ℕ, 1 ≤ n → modCNResidual ε h (u (n - 1)) (u n) = 0 := by rfl
theorem isModCNSol_iff_succ {ε h u₀ : ℝ} {u : ℕ → ℝ} :
    IsModCNSol ε h u₀ u ↔ u 0 = u₀ ∧ ∀ n : ℕ, modCNResidual ε h (u n) (u (n + 1)) = 0 :=
  sol_iff_succ
theorem IsModCNSol.neg {ε h u₀ : ℝ} {u : ℕ → ℝ} (hu : IsModCNSol ε h u₀ u) :
    IsModCNSol ε h (-u₀) (fun n ↦ -u n) :=
  isModCNSol_iff_succ.mpr ⟨by rw [(isModCNSol_iff_succ.mp hu).1],
    fun n ↦ by rw [modCNResidual_neg, (isModCNSol_iff_succ.mp hu).2 n, neg_zero]⟩
private lemma modCN_mul_evalCubic {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (y x : ℝ) :
    h * modCNResidual ε h y x = Polynomial.evalCubic (h / (4 * ε ^ 2)) (h * y / (4 * ε ^ 2))
      (1 - h / (2 * ε ^ 2) + h * y ^ 2 / (4 * ε ^ 2))
      (h * y ^ 3 / (4 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * y) x := by
  rw [modCNResidual_apply, Polynomial.evalCubic_apply]; field_simp [hε.ne', hh.ne']; ring
theorem modCNResidual_eq_zero_iff_evalCubic {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    {uPrev uNext : ℝ} : modCNResidual ε h uPrev uNext = 0 ↔ Polynomial.evalCubic (h / (4 * ε ^ 2))
      (h * uPrev / (4 * ε ^ 2)) (1 - h / (2 * ε ^ 2) + h * uPrev ^ 2 / (4 * ε ^ 2))
      (h * uPrev ^ 3 / (4 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * uPrev) uNext = 0 := by
  rw [← modCN_mul_evalCubic hε hh uPrev uNext, mul_eq_zero_iff_left hh.ne']
theorem modCN_cubic_disc_nonneg {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
    (y : ℝ) : (h * y / (4 * ε ^ 2)) ^ 2 ≤
      3 * (h / (4 * ε ^ 2)) * (1 - h / (2 * ε ^ 2) + h * y ^ 2 / (4 * ε ^ 2)) := by
  have hid : 3 * (h / (4 * ε ^ 2)) * (1 - h / (2 * ε ^ 2) + h * y ^ 2 / (4 * ε ^ 2)) -
      (h * y / (4 * ε ^ 2)) ^ 2 =
      (3 * h * (2 * ε ^ 2 - h) + h ^ 2 * y ^ 2) / (8 * ε ^ 4) := by field_simp [hε.ne']; ring
  linarith [div_nonneg (a := 3 * h * (2 * ε ^ 2 - h) + h ^ 2 * y ^ 2) (b := 8 * ε ^ 4)
    (add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hh)) (by positivity)) (by positivity)]

section ModCNStep
variable {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
/-- Unique next-step modified Crank--Nicolson operator when $0 < h \le 2 \varepsilon^2$. -/
noncomputable def modCNStep (y : ℝ) : ℝ :=
  Polynomial.monotoneCubicRoot (div_pos hh₀ (by positivity))
    (modCN_cubic_disc_nonneg hε hh₀ hh y) (h * y ^ 3 / (4 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * y)
theorem modCNStep_def (y : ℝ) : modCNStep hε hh₀ hh y = Polynomial.monotoneCubicRoot
    (div_pos hh₀ (by positivity)) (modCN_cubic_disc_nonneg hε hh₀ hh y)
    (h * y ^ 3 / (4 * ε ^ 2) - (1 + h / (2 * ε ^ 2)) * y) := by rfl
theorem modCNStep_eq_iff {uPrev y : ℝ} :
    modCNStep hε hh₀ hh uPrev = y ↔ modCNResidual ε h uPrev y = 0 :=
  (cubic_step_ord hh₀ (modCNStep_def hε hh₀ hh uPrev) (modCN_mul_evalCubic hε hh₀ uPrev)).1
@[simp, grind =] theorem modCNResidual_modCNStep (y : ℝ) :
    modCNResidual ε h y (modCNStep hε hh₀ hh y) = 0 := (modCNStep_eq_iff hε hh₀ hh).mp rfl
@[simp] theorem modCNStep_neg (y : ℝ) : modCNStep hε hh₀ hh (-y) = -modCNStep hε hh₀ hh y := by
  rw [modCNStep_eq_iff, modCNResidual_neg, modCNResidual_modCNStep, neg_zero]
/-- Canonical modified Crank--Nicolson trajectory when $0 < h \le 2 \varepsilon^2$. -/
noncomputable def modCNSeq (u₀ : ℝ) : ℕ → ℝ | 0 => u₀ | n + 1 => modCNStep hε hh₀ hh (modCNSeq u₀ n)
@[simp] theorem modCNSeq_zero (u₀ : ℝ) : modCNSeq hε hh₀ hh u₀ 0 = u₀ := by rfl
@[simp] theorem modCNSeq_succ (u₀ : ℝ) (n : ℕ) :
    modCNSeq hε hh₀ hh u₀ (n + 1) = modCNStep hε hh₀ hh (modCNSeq hε hh₀ hh u₀ n) := by rfl
theorem isModCNSol_iff_eq_modCNSeq {u₀ : ℝ} {u : ℕ → ℝ} :
    IsModCNSol ε h u₀ u ↔ u = modCNSeq hε hh₀ hh u₀ := by
  rw [isModCNSol_iff]; exact sol_iff_eq_seq
    (fun y x ↦ modCNStep_eq_iff hε hh₀ hh (uPrev := y) (y := x))
    (modCNSeq_zero hε hh₀ hh) (modCNSeq_succ hε hh₀ hh)
@[simp] theorem modCNSeq_neg (u₀ : ℝ) (n : ℕ) :
    modCNSeq hε hh₀ hh (-u₀) n = -modCNSeq hε hh₀ hh u₀ n :=
  seq_neg_eq (modCNStep_neg hε hh₀ hh) (modCNSeq_zero hε hh₀ hh) (modCNSeq_succ hε hh₀ hh) u₀ n
include hε hh₀ hh in
theorem modCN_existsUnique_step (uPrev : ℝ) : ∃! uNext : ℝ, modCNResidual ε h uPrev uNext = 0 :=
  ⟨modCNStep hε hh₀ hh uPrev, modCNResidual_modCNStep hε hh₀ hh uPrev,
    fun _ hy ↦ ((modCNStep_eq_iff hε hh₀ hh).mpr hy).symm⟩
include hε hh₀ hh in
theorem existsUnique_isModCNSol (u₀ : ℝ) : ∃! u : ℕ → ℝ, IsModCNSol ε h u₀ u :=
  ⟨_, (isModCNSol_iff_eq_modCNSeq hε hh₀ hh).mpr rfl,
    fun _ ↦ (isModCNSol_iff_eq_modCNSeq hε hh₀ hh).mp⟩
end ModCNStep
theorem modCN_exists_three_steps_of_gt {ε h : ℝ} (hε : 0 < ε) (hh : 2 * ε ^ 2 < h) :
    ∃ x₁ x₂ x₃ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧
      modCNResidual ε h 0 x₁ = 0 ∧ modCNResidual ε h 0 x₂ = 0 ∧ modCNResidual ε h 0 x₃ = 0 := by
  have hh₀ : 0 < h := lt_trans (by positivity) hh
  have hrad : 0 < 2 - 4 * ε ^ 2 / h := by
    linarith [(div_lt_iff₀ hh₀).mpr (by linarith : 4 * ε ^ 2 < 2 * h)]
  refine odd_three_roots_of_sq hrad (by simp [modCNResidual_apply])
    (fun r ↦ by simpa only [neg_zero] using modCNResidual_neg ε h 0 r) fun r hr_sq ↦ ?_
  field_simp [hh₀.ne'] at hr_sq
  rw [modCNResidual_apply]; field_simp [hε.ne', hh₀.ne']; linear_combination r * hr_sq
theorem modCN_energy_step_eq {ε h uPrev uNext : ℝ} (hε : 0 < ε) (hh₀ : 0 < h)
    (hstep : modCNResidual ε h uPrev uNext = 0) :
    energy ε uNext + (uNext - uPrev) ^ 2 / h = energy ε uPrev := by
  have hid : energy ε uNext + (uNext - uPrev) ^ 2 / h - energy ε uPrev =
      (uNext - uPrev) * modCNResidual ε h uPrev uNext := by
    simp only [energy_apply_explicit, modCNResidual_apply]; field_simp [hε.ne', hh₀.ne']; ring
  linarith [hid, show (uNext - uPrev) * modCNResidual ε h uPrev uNext = 0 by rw [hstep, mul_zero]]
theorem isModCNSol_isEnergyStable {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε) (hh₀ : 0 < h)
    (hu : IsModCNSol ε h u₀ u) : IsEnergyStable ε u := by
  rw [isEnergyStable_iff_forall_le]; intro n
  linarith [modCN_energy_step_eq hε hh₀ ((isModCNSol_iff_succ.mp hu).2 n),
    div_nonneg (sq_nonneg (u (n + 1) - u n)) hh₀.le]
theorem modCN_isEnergyStable {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2) (u₀ : ℝ) :
    IsEnergyStable ε (modCNSeq hε hh₀ hh u₀) :=
  isModCNSol_isEnergyStable hε hh₀ ((isModCNSol_iff_eq_modCNSeq hε hh₀ hh).mpr rfl)
theorem modCN_exists_wrongSteadyState_rel {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ∃ u : ℕ → ℝ, IsModCNSol ε h u₀ u ∧ ConvergesToWrongSteadyState u₀ u := by
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh; set u₀ := 1 + 2 * ε / Real.sqrt h
  have hq : (u₀ - 1) ^ 2 = 4 * ε ^ 2 / h := by
    dsimp only [u₀]; rw [add_sub_cancel_left, div_pow, Real.sq_sqrt hh.le]; ring
  have hstep0 : modCNResidual ε h u₀ (-1) = 0 := by
    rw [show modCNResidual ε h u₀ (-1) =
      (u₀ + 1) * ((u₀ - 1) ^ 2 - 4 * ε ^ 2 / h) / (4 * ε ^ 2) by
        rw [modCNResidual_apply]; field_simp [hε.ne', hh.ne']; ring,
      hq, sub_self, mul_zero, zero_div]
  obtain ⟨habs, u, hsol, hw⟩ := wrong_steady_of_step_neg_one
    (by dsimp only [u₀]; linarith [show 0 < 2 * ε / Real.sqrt h by positivity]) hstep0
    ((diag_eq_zero_iff hε (by simp only [modCNResidual_apply, reaction_apply]; ring)).mpr (by simp))
  exact ⟨u₀, habs, u, isModCNSol_iff_succ.mpr hsol, hw⟩
theorem modCN_exists_wrongSteadyState {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2) :
    ∃ u₀ : ℝ, 1 < |u₀| ∧ ConvergesToWrongSteadyState u₀ (modCNSeq hε hh₀ hh u₀) := by
  obtain ⟨u₀, hu₀, u, hu, hw⟩ := modCN_exists_wrongSteadyState_rel hε hh₀
  exact ⟨u₀, hu₀, (isModCNSol_iff_eq_modCNSeq hε hh₀ hh).mp hu ▸ hw⟩

/-- Critical step threshold $h^*(u_0, \varepsilon)$ for the modified Crank--Nicolson scheme. -/
noncomputable def modCNThreshold (ε u₀ : ℝ) : ℝ :=
  if 1 < |u₀| then 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| + 1) else ε ^ 2
theorem modCNThreshold_def (ε u₀ : ℝ) : modCNThreshold ε u₀ =
    if 1 < |u₀| then 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| + 1) else ε ^ 2 := by rfl
@[simp] theorem modCNThreshold_of_one_lt_abs (ε : ℝ) {u₀ : ℝ} (hu₀ : 1 < |u₀|) :
    modCNThreshold ε u₀ = 4 * ε ^ 2 / (u₀ ^ 2 + 2 * |u₀| + 1) := by
  simp only [modCNThreshold_def, hu₀, ↓reduceIte]
@[simp] theorem modCNThreshold_of_abs_le_one (ε : ℝ) {u₀ : ℝ} (hu₀ : |u₀| ≤ 1) :
    modCNThreshold ε u₀ = ε ^ 2 := by simp only [modCNThreshold_def, not_lt.mpr hu₀, ↓reduceIte]
@[simp] theorem modCNThreshold_neg (ε u₀ : ℝ) : modCNThreshold ε (-u₀) = modCNThreshold ε u₀ := by
  simp only [modCNThreshold_def, abs_neg, neg_sq]
private lemma modCNThreshold_eq_P (ε v : ℝ) :
    modCNThreshold ε v = if 1 < |v| then ε ^ 2 / ((|v| + 1) ^ 2 / 4) else ε ^ 2 := by
  simp only [modCNThreshold_def, div_div_eq_mul_div, mul_comm (ε ^ 2),
    show (|v| + 1) ^ 2 = v ^ 2 + 2 * |v| + 1 by linear_combination sq_abs v]
theorem modCNThreshold_pos {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ) : 0 < modCNThreshold ε u₀ :=
  threshold_pos (P := fun v ↦ (v + 1) ^ 2 / 4) hε (modCNThreshold_eq_P ε)
    (fun _ _ ↦ by nlinarith) u₀
theorem modCNThreshold_le_two_mul_sq (ε u₀ : ℝ) : modCNThreshold ε u₀ ≤ 2 * ε ^ 2 :=
  threshold_le_two_mul_sq (P := fun v ↦ (v + 1) ^ 2 / 4) ε (modCNThreshold_eq_P ε)
    (fun _ _ ↦ by nlinarith) u₀
theorem sInf_range_modCNThreshold {ε : ℝ} (hε : 0 < ε) :
    BddBelow (Set.range (modCNThreshold ε)) ∧ sInf (Set.range (modCNThreshold ε)) = 0 :=
  sInf_range_threshold (P := fun v ↦ (v + 1) ^ 2 / 4) (C := 4) (by norm_num) hε
    (modCNThreshold_eq_P ε) (fun _ _ ↦ by nlinarith) (fun _ _ ↦ by nlinarith)
theorem modCNSeq_eq_sign_of_mem {ε h : ℝ} (hε : 0 < ε) (hh₀ : 0 < h) (hh : h ≤ 2 * ε ^ 2)
    {u₀ : ℝ} (hu₀ : u₀ ∈ ({0, 1, -1} : Set ℝ)) (n : ℕ) : modCNSeq hε hh₀ hh u₀ n = Real.sign u₀ :=
  seq_eq_sign_of_mem (modCNSeq_zero hε hh₀ hh) (modCNSeq_succ hε hh₀ hh) hu₀
    ((modCNStep_eq_iff hε hh₀ hh).mpr
      ((diag_eq_zero_iff hε (by simp only [modCNResidual_apply, reaction_apply]; ring)).mpr hu₀)) n
theorem modCN_convergesMonotonicallyToSteadyState {ε h u₀ : ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (modCNThreshold ε u₀)) :
    ConvergesMonotonicallyToSteadyState u₀
      (modCNSeq hε hh.1 (hh.2.trans (modCNThreshold_le_two_mul_sq ε u₀)) u₀) := by
  have hh_le := hh.2.trans (modCNThreshold_le_two_mul_sq ε u₀)
  exact scheme_convergesMonotonically hε hh.1 (modCNResidual_apply ε h)
    (P := fun v ↦ (v + 1) ^ 2 / 4) (fun _ ↦ by ring)
    (fun _ ↦ by simp only [reaction_apply]; ring) (by fun_prop) (by norm_num)
    (fun _ _ _ _ ↦ by nlinarith) (fun _ _ _ _ ↦ mul_nonneg (by linarith) (by nlinarith))
    (fun _ _ hx hy ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1, hy.1])
      (by nlinarith [hx.1, hx.2, hy.1, hy.2])) (modCNThreshold_eq_P ε)
    (fun γ _ ↦ cubic_step_ord hh.1 (modCNStep_def hε hh.1 hh_le γ) (modCN_mul_evalCubic hε hh.1 γ))
    (modCNSeq_zero hε hh.1 hh_le) (modCNSeq_succ hε hh.1 hh_le) (modCNSeq_neg hε hh.1 hh_le)
    hu₀ hh.2
theorem isModCNSol_convergesMonotonicallyToSteadyState {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hu₀ : u₀ ∉ ({0, 1, -1} : Set ℝ)) (hh : h ∈ Set.Ioc 0 (modCNThreshold ε u₀))
    (hu : IsModCNSol ε h u₀ u) : ConvergesMonotonicallyToSteadyState u₀ u := by
  rw [(isModCNSol_iff_eq_modCNSeq hε hh.1 (hh.2.trans (modCNThreshold_le_two_mul_sq ε u₀))).mp hu]
  exact modCN_convergesMonotonicallyToSteadyState hε hu₀ hh
theorem modCN_not_convergesMonotonicallyToSteadyState_of_gt {ε h u₀ : ℝ} {u : ℕ → ℝ} (hε : 0 < ε)
    (hu₀ : 1 < |u₀|) (hh : modCNThreshold ε u₀ < h) (hu : IsModCNSol ε h u₀ u) :
    Real.sign u₀ * u 1 < 1 ∧ ¬ ConvergesMonotonicallyToSteadyState u₀ u := by
  refine odd_sol_overshoot hε ((modCNThreshold_pos hε u₀).trans hh) hu₀ hh hu hu.1 hu.neg
    (modCNResidual_apply ε h) (P := fun v ↦ (v + 1) ^ 2 / 4) (fun _ ↦ by ring)
    (fun _ _ ↦ by nlinarith) (modCNThreshold_eq_P ε)
    (fun _ v hv ↦ by have ⟨h0, hs⟩ := isModCNSol_iff_succ.mp hv; simpa only [h0] using hs 0)
    fun v₀ x hv₀ hx1 ↦ ?_
  rw [show (x + v₀) / 2 * ((x ^ 2 + v₀ ^ 2) / 2 - 1) - (1 + v₀) / 2 * ((1 ^ 2 + v₀ ^ 2) / 2 - 1)
    = (x - 1) * (x ^ 2 + (v₀ + 1) * x + v₀ ^ 2 + v₀ - 1) / 4 by ring]
  exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by norm_num)
end Papers.arxiv_2411_06943
