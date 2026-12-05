module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Marimuthu, A. Jeeva, Nasir Ali,
   "Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions",
   arXiv:2408.01466 (v1), https://arxiv.org/abs/2408.01466. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01466.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Power Series Differentiation and Inclusion in $\mathcal{A}$

Develops termwise first and second derivatives on `Metric.ball (0 : ℂ) 1` for power series of the
form $g(z) = \sum_{s=2}^\infty c_s z^s$ and establishes the inclusions
$\mathcal{A}(j) \subseteq \mathcal{A}$ (`IsInClassAj.isInClassA`) and
$\mathcal{H} \subseteq \mathcal{A}$ (`IsInClassH.isInClassA`).

## Main declarations

- `tailSeries_differentiableOn_and_hasSum`: Termwise first and second complex derivatives on
  `Metric.ball (0 : ℂ) 1` for tail power series $\sum_{n=0}^\infty c_{n+2} z^{n+2}$.
- `hasSum_sub_one_mul_of_hasSum_sub`: Analyticity, normalization, and derivative series for
  $f(z) = z - \sum_{n=0}^\infty c_{n+2} z^{n+2}$.
- `shiftedCoeffAj`, `hasSum_of_isInClassAj`: Re-indexing from degree $j + 1$ ($j \ge 1$) to
  degree $2$.
- `IsInClassAj.isInClassA`, `IsInClassH.isInClassA`: Inclusions
  $\mathcal{A}(j) \subseteq \mathcal{A}$ and $\mathcal{H} \subseteq \mathcal{A}$.

## Source correspondence

* `main.tex` (`arXiv:2408.01466v1`):
  - Equations (1.1)–(1.2) and Definition 1.1 (`main.tex:81-90, 141-144`):
    `IsInClassAj.isInClassA`, `IsInClassH.isInClassA`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Real Topology

namespace Papers.arxiv_2408_01466

private lemma summable_nat_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * q ^ (n + 1) := by
  have h1q : 0 < 1 - q := by linarith
  refine summable_of_ratio_norm_eventually_le (r := (q + 1) / 2) (by linarith) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (4 / (1 - q)) + 2)] with n hn
  have hn_ge : 4 / (1 - q) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - q)) ≤ n))
  have hlin : 4 ≤ (1 - q) * (n : ℝ) := by
    have := (div_le_iff₀ h1q).mp hn_ge
    linarith [mul_comm (n : ℝ) (1 - q)]
  have hstep : ((n + 3 : ℕ) : ℝ) * q ≤ ((q + 1) / 2) * ((n + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ]
  calc ((n + 3 : ℕ) : ℝ) * (q ^ (n + 1) * q)
      = (((n + 3 : ℕ) : ℝ) * q) * q ^ (n + 1) := by ring
    _ ≤ (((q + 1) / 2) * ((n + 2 : ℕ) : ℝ)) * q ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hstep (pow_nonneg hq0 _)
    _ = ((q + 1) / 2) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := by ring

private lemma tailSeries_differentiableOn_and_hasSum_ball {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c (n + 2) * z ^ (n + 2)) (g z))
    {r R : ℝ} (hr0 : 0 < r) (hrR : r < R) (hR1 : R < 1) :
    DifferentiableOn ℂ g (Metric.ball 0 r) ∧
      DifferentiableOn ℂ (deriv g) (Metric.ball 0 r) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * c (n + 2) * w ^ (n + 1)) (deriv g w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * c (n + 2) * w ^ n)
          (deriv (deriv g) w)) := by
  have hRmem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hR1
  have hlim : Tendsto (fun n : ℕ ↦ ‖c (n + 2) * (R : ℂ) ^ (n + 2)‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (hsum R hRmem).summable.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  have hbound : ∀ n : ℕ, ‖c (n + 2)‖ * R ^ (n + 2) ≤ C := fun n ↦ by
    have hn := mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
      using hn
  let q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0.le (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr hrR
  let F₀ : ℕ → ℂ → ℂ := fun n w ↦ c (n + 2) * w ^ (n + 2)
  let F₁ : ℕ → ℂ → ℂ := fun n w ↦ ((n + 2 : ℕ) : ℂ) * c (n + 2) * w ^ (n + 1)
  let F₂ : ℕ → ℂ → ℂ := fun n w ↦
    ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * c (n + 2) * w ^ n
  have hF₀_diff : ∀ n : ℕ, DifferentiableOn ℂ (F₀ n) (Metric.ball 0 r) := fun n ↦
    ((differentiable_pow (n + 2)).const_mul (c (n + 2))).differentiableOn
  have hF₁_diff : ∀ n : ℕ, DifferentiableOn ℂ (F₁ n) (Metric.ball 0 r) := fun n ↦
    ((differentiable_pow (n + 1)).const_mul (((n + 2 : ℕ) : ℂ) * c (n + 2))).differentiableOn
  have hF₀_deriv : ∀ (n : ℕ) (w : ℂ), deriv (F₀ n) w = F₁ n w := fun n w ↦ by
    have h1 : HasDerivAt (F₀ n) (c (n + 2) * (((n + 2 : ℕ) : ℂ) * w ^ (n + 1))) w := by
      dsimp only [F₀]
      simpa using (hasDerivAt_pow (n + 2) w).const_mul (c (n + 2))
    rw [h1.deriv]
    dsimp only [F₁]
    ring
  have hF₁_deriv : ∀ (n : ℕ) (w : ℂ), deriv (F₁ n) w = F₂ n w := fun n w ↦ by
    have h1 : HasDerivAt (F₁ n)
        (((n + 2 : ℕ) : ℂ) * c (n + 2) * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
      dsimp only [F₁]
      simpa using (hasDerivAt_pow (n + 1) w).const_mul (((n + 2 : ℕ) : ℂ) * c (n + 2))
    rw [h1.deriv]
    dsimp only [F₂]
    ring
  have hF₀_bound : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖F₀ n w‖ ≤ C * q ^ (n + 2) := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [F₀, q]
    rw [norm_mul, norm_pow, div_pow]
    have hR_pos : 0 < R := by linarith
    calc ‖c (n + 2)‖ * ‖w‖ ^ (n + 2)
        ≤ ‖c (n + 2)‖ * r ^ (n + 2) := by gcongr
      _ = (‖c (n + 2)‖ * R ^ (n + 2)) * (r ^ (n + 2) / R ^ (n + 2)) := by
          field_simp [hR_pos.ne']
      _ ≤ C * (r ^ (n + 2) / R ^ (n + 2)) := by gcongr; exact hbound n
  have hF₁_bound : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖F₁ n w‖ ≤ (C / R) * (((n + 2 : ℕ) : ℝ) * q ^ (n + 1)) := fun n w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [F₁, q]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, div_pow]
    have hR_pos : 0 < R := by linarith
    calc ((n + 2 : ℕ) : ℝ) * ‖c (n + 2)‖ * ‖w‖ ^ (n + 1)
        ≤ ((n + 2 : ℕ) : ℝ) * ‖c (n + 2)‖ * r ^ (n + 1) := by gcongr
      _ = (‖c (n + 2)‖ * R ^ (n + 2)) / R * (((n + 2 : ℕ) : ℝ) * (r ^ (n + 1) / R ^ (n + 1))) := by
          field_simp [hR_pos.ne']; ring
      _ ≤ C / R * (((n + 2 : ℕ) : ℝ) * (r ^ (n + 1) / R ^ (n + 1))) := by
          gcongr; exact hbound n
  have hg_eq : ∀ w ∈ Metric.ball (0 : ℂ) r, (∑' n : ℕ, F₀ n w) = g w := fun w hw ↦ by
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by linarith) hw
    exact (hsum w hw1).tsum_eq
  have hgeom2 : Summable fun n : ℕ ↦ C * q ^ (n + 2) :=
    ((summable_geometric_of_lt_one hq0 hq1).comp_injective (add_left_injective 2)).mul_left C
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    have hd := Complex.differentiableOn_tsum_of_summable_norm hgeom2 hF₀_diff Metric.isOpen_ball
      hF₀_bound
    exact hd.congr fun w hw ↦ (hg_eq w hw).symm
  have hd1_eq : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ F₁ n w) (deriv g w) := fun w hw ↦ by
    have hs := Complex.hasSum_deriv_of_summable_norm hgeom2 hF₀_diff Metric.isOpen_ball hF₀_bound hw
    have hev : (fun z ↦ ∑' n : ℕ, F₀ n z) =ᶠ[𝓝 w] g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hg_eq
    rw [hev.deriv_eq] at hs
    exact hs.congr_fun fun n ↦ (hF₀_deriv n w).symm
  have hdg_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 r) := by
    have hd := Complex.differentiableOn_tsum_of_summable_norm
      ((summable_nat_mul_pow hq0 hq1).mul_left (C / R)) hF₁_diff Metric.isOpen_ball hF₁_bound
    exact hd.congr fun w hw ↦ (hd1_eq w hw).tsum_eq.symm
  have hd2_eq : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ F₂ n w) (deriv (deriv g) w) := fun w hw ↦ by
    have hs := Complex.hasSum_deriv_of_summable_norm
      ((summable_nat_mul_pow hq0 hq1).mul_left (C / R)) hF₁_diff Metric.isOpen_ball hF₁_bound hw
    have hev : (fun z ↦ ∑' n : ℕ, F₁ n z) =ᶠ[𝓝 w] deriv g :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz ↦ (hd1_eq z hz).tsum_eq
    rw [hev.deriv_eq] at hs
    exact hs.congr_fun fun n ↦ (hF₁_deriv n w).symm
  exact ⟨hg_diff, hdg_diff, hd1_eq, hd2_eq⟩

/-- Termwise first and second derivatives on `Metric.ball (0 : ℂ) 1` for a tail power series
$g(z) = \sum_{n=0}^\infty c_{n+2} z^{n+2}$. -/
theorem tailSeries_differentiableOn_and_hasSum {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c (n + 2) * z ^ (n + 2)) (g z)) :
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * c (n + 2) * z ^ (n + 1)) (deriv g z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * c (n + 2) * z ^ n)
          (deriv (deriv g) z)) := by
  have hex : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ r R : ℝ,
      z ∈ Metric.ball (0 : ℂ) r ∧ 0 < r ∧ r < R ∧ R < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    refine ⟨(‖z‖ + 1) / 2, ((‖z‖ + 1) / 2 + 1) / 2, ?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; linarith
    · linarith [norm_nonneg z]
    · linarith
    · linarith
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨r, R, hzr, hr0, hrR, hR1⟩ := hex z hz
    exact ((tailSeries_differentiableOn_and_hasSum_ball hsum hr0 hrR hR1).1.differentiableAt
      (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt
  · obtain ⟨r, R, hzr, hr0, hrR, hR1⟩ := hex z hz
    exact ((tailSeries_differentiableOn_and_hasSum_ball hsum hr0 hrR hR1).2.1.differentiableAt
      (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt
  · obtain ⟨r, R, hzr, hr0, hrR, hR1⟩ := hex z hz
    exact (tailSeries_differentiableOn_and_hasSum_ball hsum hr0 hrR hR1).2.2.1 z hzr
  · obtain ⟨r, R, hzr, hr0, hrR, hR1⟩ := hex z hz
    exact (tailSeries_differentiableOn_and_hasSum_ball hsum hr0 hrR hR1).2.2.2 z hzr

/-- Analyticity, normalization, and termwise derivative series for
$f(z) = z - \sum_{n=0}^\infty c_{n+2} z^{n+2}$ on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_sub_one_mul_of_hasSum_sub {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c (n + 2) * z ^ (n + 2)) (z - f z)) :
    IsInClassA f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * c (n + 2) * z ^ (n + 1)) (1 - deriv f z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * c (n + 2) * z ^ n)
          (-deriv (deriv f) z)) := by
  let g : ℂ → ℂ := fun z ↦ z - f z
  obtain ⟨hg_diff, hdg_diff, hd1, hd2⟩ := tailSeries_differentiableOn_and_hasSum hsum
  have hf_eq : f = fun z ↦ z - g z := funext fun z ↦ by dsimp only [g]; ring
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rw [hf_eq]; exact differentiableOn_id.sub hg_diff
  have hg0 : g 0 = 0 := by
    have h0 := hsum 0 (Metric.mem_ball_self zero_lt_one)
    simp only [ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero] at h0
    exact h0.unique hasSum_zero
  have hdg0 : deriv g 0 = 0 := by
    have h0 := hd1 0 (Metric.mem_ball_self zero_lt_one)
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
      mul_zero] at h0
    exact h0.unique hasSum_zero
  have hf0 : f 0 = 0 := by rw [hf_eq]; simp [hg0]
  have hdf0 : deriv f 0 = 1 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z - g z) (1 - deriv g 0) 0 :=
      (hasDerivAt_id 0).sub ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one))).hasDerivAt)
    rw [hf_eq, h1.deriv, hdg0, sub_zero]
  have hdf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 1 - deriv f z := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ w - g w) (1 - deriv g z) z :=
      (hasDerivAt_id z).sub ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt)
    rw [hf_eq, h1.deriv]; ring
  have hddf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv g) z = -deriv (deriv f) z := fun z hz ↦ by
    have hev : deriv g =ᶠ[𝓝 z] fun w : ℂ ↦ 1 - deriv f w :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hdf_eq
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - deriv f w) (-deriv (deriv f) z) z := by
      have hdf_at : DifferentiableAt ℂ (deriv f) z := by
        have hcongr : deriv f =ᶠ[𝓝 z] fun w : ℂ ↦ 1 - deriv g w :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ by
            dsimp only; rw [hdf_eq w hw]; ring
        exact ((differentiableOn_const 1).sub hdg_diff).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz) |>.congr_of_eventuallyEq hcongr
      exact (hasDerivAt_const z (1 : ℂ)).sub hdf_at.hasDerivAt |>.congr_deriv (by ring)
    rw [hev.deriv_eq, h1.deriv]
  refine ⟨isInClassA_iff.mpr ⟨hf_diff, hf0, hdf0⟩,
    fun z hz ↦ hdf_eq z hz ▸ hd1 z hz, fun z hz ↦ hddf_eq z hz ▸ hd2 z hz⟩

/-- Zero-padded coefficient sequence $a'_m = 0$ for $m < j + 1$ and $a'_m = a_m$ for
$m \ge j + 1$. -/
@[expose] def shiftedCoeffAj (j : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m < j + 1 then 0 else a m

/-- Definitional unfolding of `shiftedCoeffAj`. -/
lemma shiftedCoeffAj_def (j : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    shiftedCoeffAj j a m = if m < j + 1 then 0 else a m := rfl

/-- Re-indexing a power series from degree $j + 1$ ($j \ge 1$) to degree $2$. -/
theorem hasSum_of_isInClassAj {j : ℕ} {f : ℂ → ℂ} {a : ℕ → ℝ} (hf : IsInClassAj j f a) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 2)) (z - f z) := by
  obtain ⟨hj, -, hsum⟩ := hf
  intro z hz
  have hzero : ∑ n ∈ Finset.range (j - 1),
      (shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 2) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hn' : n < j - 1 := Finset.mem_range.mp hn
      dsimp only [shiftedCoeffAj]; rw [ite_eq_left (by omega)]; simp
  have htail : HasSum
      (fun m : ℕ ↦ (shiftedCoeffAj j a (m + (j - 1) + 2) : ℂ) * z ^ (m + (j - 1) + 2))
      (z - f z - ∑ n ∈ Finset.range (j - 1),
        (shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 2)) := by
    rw [hzero, sub_zero]
    exact Filter.Tendsto.congr (fun s ↦ Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [shiftedCoeffAj]
      rw [ite_eq_right (by omega), show m + (j - 1) + 2 = m + j + 1 by omega]) (hsum z hz)
  exact (hasSum_nat_add_iff' (j - 1)
    (f := fun n : ℕ ↦ (shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 2))).mp htail

/-- Every function in $\mathcal{A}(j)$ ($j \ge 1$) belongs to $\mathcal{A}$. -/
theorem IsInClassAj.isInClassA {j : ℕ} {f : ℂ → ℂ} {a : ℕ → ℝ} (hf : IsInClassAj j f a) :
    IsInClassA f :=
  (hasSum_sub_one_mul_of_hasSum_sub (c := fun m : ℕ ↦ (shiftedCoeffAj j a m : ℂ))
    (hasSum_of_isInClassAj hf)).1

/-- Every function in $\mathcal{H}$ belongs to $\mathcal{A}$. -/
theorem IsInClassH.isInClassA {f : ℂ → ℂ} {a : ℕ → ℝ} (hf : IsInClassH f a) :
    IsInClassA f :=
  (isInClassAj_one_iff.mpr hf).isInClassA

end Papers.arxiv_2408_01466
