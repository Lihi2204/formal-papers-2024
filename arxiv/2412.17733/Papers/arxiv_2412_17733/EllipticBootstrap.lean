module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.FunctionSpaces
public import Papers.arxiv_2412_17733.NonlinearSplit

/-!
# High-Low Elliptic Estimates and Unconditional Smooth Bootstrapping

This module establishes under standard Lean axioms uniform high-low elliptic estimates and
bounded one-step bootstrapping for `linL`, together with unconditional `C^∞` Sobolev
bootstrapping of every `H²` solution `Phib V₁ V₂ m c φ ω = 0` (`V₁, V₂ ∈ C^∞`, `m, c, ω ≠ 0`)
into a smooth classical traveling wave `IsPositionTravelingWave` and `IsDimerLatticeSolution`.

## Main declarations

* `Papers.arxiv_2412_17733.linL_high_low_bound`, `linL_norm_le_of_eq`,
  `linL_step_norm_le_of_eq`, `linL_bootstrapping_bound`, `linL_step_bootstrapping_bound`
* `Papers.arxiv_2412_17733.phib_bootstrap_nat`, `phib_solution_smooth_travelingWave`

## Source correspondence

* `arXiv:2412.17733v1`, Sections 2 and 3.4 (`cor: coercive`, Appendix B.3 `app: coercive`):
  uniform elliptic bounds and `C^∞` regularity of `H²` periodic traveling-wave profiles.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### High-low elliptic bounds and bounded bootstrapping for `linL` -/

section EllipticBootstrapping

private theorem norm_euclidean_le_add_coords (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]

private theorem norm_coord_le (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : ‖v i‖ ≤ ‖v‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

private theorem symbolL_offdiag_norm_le (κ m c K : ℝ) :
    ‖symbolL κ m c K 0 1‖ ≤ 1 + |κ| ∧ ‖symbolL κ m c K 1 0‖ ≤ 1 + |κ| := by
  have h1 : ‖Complex.exp (I * (K : ℂ))‖ = 1 := by
    rw [mul_comm I (K : ℂ), Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-I * (K : ℂ))‖ = 1 := by
    rw [show (-I * (K : ℂ)) = ((-K : ℝ) : ℂ) * I by simp only [Complex.ofReal_neg]; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_⟩ <;>
  · first | rw [symbolL_zero_one, norm_neg] | rw [symbolL_one_zero, norm_neg]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, h2, mul_one,
      add_comm, le_refl]

/-- Uniform high-frequency elliptic coefficient estimate for `linL r (r + 2) le_rfl κ m c ω`. -/
theorem linL_high_low_bound (κ : ℝ) {m c_min ω_min : ℝ} (hm : m ≠ 0)
    (hc_min : 0 < c_min) (hω_min : 0 < ω_min) :
    ∃ K₀ : ℕ, ∃ C_hi > 0, ∀ {r : ℝ} (_hr : 0 ≤ r) {c ω : ℝ},
      c_min ≤ |c| → ω_min ≤ |ω| → ∀ (ψ : SobolevPair (r + 2)) (η : SobolevPair r),
      linL r (r + 2) le_rfl κ m c ω ψ = η → ∀ n : ℤ, (K₀ : ℤ) ≤ |n| →
      CircleSobolev.weight (r + 2) n * ‖coeffPair ψ n‖ ≤
        C_hi * (CircleSobolev.weight r n * ‖coeffPair η n‖) := by
  let μ₀ : ℝ := min 1 |m| * (c_min ^ 2 * ω_min ^ 2)
  have hμ₀ : 0 < μ₀ := mul_pos (lt_min zero_lt_one (abs_pos.2 hm)) (by positivity)
  let K₀ : ℕ := Nat.ceil (max 1 (8 * (1 + |κ|) / μ₀))
  have hK₀_ge1 : (1 : ℝ) ≤ (K₀ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hK₀_sq : 8 * (1 + |κ|) ≤ μ₀ * (K₀ : ℝ) ^ 2 :=
    ((div_le_iff₀' hμ₀).1 ((le_max_right _ _).trans (Nat.le_ceil _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [hK₀_ge1] : (K₀ : ℝ) ≤ (K₀ : ℝ) ^ 2) hμ₀.le)
  refine ⟨K₀, 16 / μ₀, by positivity, fun {r} _hr {c ω} hc hω ψ η hL n hn ↦ ?_⟩
  have hn_abs : (K₀ : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  have hμn : 8 * (1 + |κ|) ≤ μ₀ * (n : ℝ) ^ 2 :=
    hK₀_sq.trans (mul_le_mul_of_nonneg_left (by
      rw [← sq_abs (n : ℝ)]; exact pow_le_pow_left₀ (by positivity) hn_abs 2) hμ₀.le)
  set v := coeffPair ψ n; set w := coeffPair η n
  have hn_eq : (symbolL κ m c (ω * n)).toEuclideanLin v = w := by
    have h' := congrArg (fun u ↦ coeffPair u n) hL; rwa [coeffPair_linL] at h'
  have hrow0 := congrArg (fun u ↦ u 0) hn_eq
  have hrow1 := congrArg (fun u ↦ u 1) hn_eq
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    symbolL_zero_zero, symbolL_one_one] at hrow0 hrow1
  have h1k : ‖((1 + κ : ℝ) : ℂ)‖ ≤ 1 + |κ| := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_add_le 1 κ).trans (by simp)
  obtain ⟨h01, h10⟩ := symbolL_offdiag_norm_le κ m c (ω * n)
  have htri {a b x y z : ℂ} (ha : ‖a‖ ≤ 1 + |κ|) (hb : ‖b‖ ≤ 1 + |κ|)
      (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v‖) (hz : ‖z‖ ≤ ‖w‖) :
      ‖a * x + b * y - z‖ ≤ 2 * (1 + |κ|) * ‖v‖ + ‖w‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul]
    linarith [mul_le_mul ha hx (norm_nonneg _) (by positivity),
      mul_le_mul hb hy (norm_nonneg _) (by positivity)]
  have hcw : c_min ^ 2 * ω_min ^ 2 ≤ c ^ 2 * ω ^ 2 := by
    rw [← sq_abs c, ← sq_abs ω]
    exact mul_le_mul (pow_le_pow_left₀ hc_min.le hc 2) (pow_le_pow_left₀ hω_min.le hω 2)
      (by positivity) (by positivity)
  have hb0 : μ₀ * (n : ℝ) ^ 2 * ‖v 0‖ ≤ 2 * (1 + |κ|) * ‖v‖ + ‖w‖ := by
    have hμ0 : μ₀ ≤ c ^ 2 * ω ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left 1 |m|) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hcw zero_le_one).trans_eq (one_mul _))
    have hr0 : ((c ^ 2 * (ω * (n : ℝ)) ^ 2 : ℝ) : ℂ) * v 0 =
        ((1 + κ : ℝ) : ℂ) * v 0 + symbolL κ m c (ω * n) 0 1 * v 1 - w 0 := by
      linear_combination -hrow0
    have hRHS : c ^ 2 * (ω * (n : ℝ)) ^ 2 * ‖v 0‖ ≤ 2 * (1 + |κ|) * ‖v‖ + ‖w‖ := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ c ^ 2 * (ω * (n : ℝ)) ^ 2),
        ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hr0]
      exact htri h1k h01 (norm_coord_le v 0) (norm_coord_le v 1) (norm_coord_le w 0)
    exact (calc μ₀ * (n : ℝ) ^ 2 * ‖v 0‖ ≤ (c ^ 2 * ω ^ 2) * (n : ℝ) ^ 2 * ‖v 0‖ := by gcongr
      _ = _ := by ring).trans hRHS
  have hb1 : μ₀ * (n : ℝ) ^ 2 * ‖v 1‖ ≤ 2 * (1 + |κ|) * ‖v‖ + ‖w‖ := by
    have hμ1 : μ₀ ≤ |m| * (c ^ 2 * ω ^ 2) :=
      (mul_le_mul_of_nonneg_right (min_le_right 1 |m|) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hcw (abs_nonneg m))
    have hr1 : ((c ^ 2 * (ω * (n : ℝ)) ^ 2 * m : ℝ) : ℂ) * v 1 =
        symbolL κ m c (ω * n) 1 0 * v 0 + ((1 + κ : ℝ) : ℂ) * v 1 - w 1 := by
      push_cast at hrow1 ⊢; linear_combination -hrow1
    have hRHS : |m| * (c ^ 2 * (ω * (n : ℝ)) ^ 2) * ‖v 1‖ ≤ 2 * (1 + |κ|) * ‖v‖ + ‖w‖ := by
      rw [show |m| * (c ^ 2 * (ω * (n : ℝ)) ^ 2) = |c ^ 2 * (ω * (n : ℝ)) ^ 2 * m| by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 * (ω * (n : ℝ)) ^ 2), mul_comm],
        ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hr1]
      exact htri h10 h1k (norm_coord_le v 0) (norm_coord_le v 1) (norm_coord_le w 1)
    exact (calc μ₀ * (n : ℝ) ^ 2 * ‖v 1‖
        ≤ (|m| * (c ^ 2 * ω ^ 2)) * (n : ℝ) ^ 2 * ‖v 1‖ := by gcongr
      _ = _ := by ring).trans hRHS
  have hv_le : μ₀ * (n : ℝ) ^ 2 * ‖v‖ ≤ 4 * ‖w‖ := by
    have := mul_le_mul_of_nonneg_left (norm_euclidean_le_add_coords v)
      (by positivity : 0 ≤ μ₀ * (n : ℝ) ^ 2)
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (1 + |κ|) ≤ μ₀ * (n : ℝ) ^ 2 / 2)
      (norm_nonneg v)
    linarith
  have hw2 : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [hK₀_ge1.trans hn_abs] : 1 + |(n : ℝ)| ≤ 2 * |(n : ℝ)|) 2).trans_eq
      (by rw [mul_pow, sq_abs]; ring)
  have hfinal : (1 + |(n : ℝ)|) ^ 2 * ‖v‖ ≤ (16 / μ₀) * ‖w‖ :=
    calc (1 + |(n : ℝ)|) ^ 2 * ‖v‖ ≤ (4 * (n : ℝ) ^ 2) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)
      _ = (4 / μ₀) * (μ₀ * (n : ℝ) ^ 2 * ‖v‖) := by field_simp [hμ₀.ne']
      _ ≤ (4 / μ₀) * (4 * ‖w‖) := mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (16 / μ₀) * ‖w‖ := by ring
  rw [CircleSobolev.weight_add r 2 n, CircleSobolev.weight_def 2 n, Real.rpow_two, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hfinal (CircleSobolev.weight_nonneg r n)).trans_eq (by ring)

private theorem norm_le_of_high_low_coeff {s t₁ t₂ : ℝ} (ψ : SobolevPair s)
    (η : SobolevPair t₁) (ξ : SobolevPair t₂) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hpt : ∀ n : ℤ, CircleSobolev.weight s n * ‖coeffPair ψ n‖ ≤
      C₁ * (CircleSobolev.weight t₁ n * ‖coeffPair η n‖) +
        C₂ * (CircleSobolev.weight t₂ n * ‖coeffPair ξ n‖)) :
    ‖ψ‖ ≤ 2 * C₁ * ‖η‖ + 2 * C₂ * ‖ξ‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have hsum : HasSum (fun n : ℤ ↦
      2 * C₁ ^ 2 * (CircleSobolev.weight (2 * t₁) n * ‖coeffPair η n‖ ^ 2) +
      2 * C₂ ^ 2 * (CircleSobolev.weight (2 * t₂) n * ‖coeffPair ξ n‖ ^ 2))
      (2 * C₁ ^ 2 * ‖η‖ ^ 2 + 2 * C₂ ^ 2 * ‖ξ‖ ^ 2) :=
    ((hasSum_norm_sq η).mul_left (2 * C₁ ^ 2)).add ((hasSum_norm_sq ξ).mul_left (2 * C₂ ^ 2))
  have hsum_le : ‖ψ‖ ^ 2 ≤ 2 * C₁ ^ 2 * ‖η‖ ^ 2 + 2 * C₂ ^ 2 * ‖ξ‖ ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq ψ) hsum
    have hw (a : ℝ) : CircleSobolev.weight (2 * a) n = CircleSobolev.weight a n ^ 2 := by
      rw [two_mul, CircleSobolev.weight_add, sq]
    rw [hw s, hw t₁, hw t₂, ← mul_pow]
    have hsq_pt := pow_le_pow_left₀
      (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg _)) (hpt n) 2
    nlinarith [sq_nonneg (C₁ * (CircleSobolev.weight t₁ n * ‖coeffPair η n‖) -
      C₂ * (CircleSobolev.weight t₂ n * ‖coeffPair ξ n‖))]
  nlinarith [hsum_le, show 0 ≤ C₁ * ‖η‖ * (C₂ * ‖ξ‖) by positivity,
    sq_nonneg (C₁ * ‖η‖), sq_nonneg (C₂ * ‖ξ‖)]

private theorem linL_norm_le_of_low {r t : ℝ} (htr : t ≤ r + 2) {K₀ : ℕ} {C_hi C_lo : ℝ}
    (hChi : 0 < C_hi) (hClo : 0 < C_lo) {ψ : SobolevPair (r + 2)} {η : SobolevPair r}
    (h_hi : ∀ n : ℤ, (K₀ : ℤ) ≤ |n| →
      CircleSobolev.weight (r + 2) n * ‖coeffPair ψ n‖ ≤
        C_hi * (CircleSobolev.weight r n * ‖coeffPair η n‖))
    (h_lo : ∀ n : ℤ, |n| < (K₀ : ℤ) →
      CircleSobolev.weight (r + 2) n ≤ C_lo * CircleSobolev.weight t n) :
    ‖ψ‖ ≤ 2 * C_hi * ‖η‖ + 2 * C_lo * ‖pairInclusion htr ψ‖ := by
  refine norm_le_of_high_low_coeff ψ η (pairInclusion htr ψ) hChi.le hClo.le fun n ↦ ?_
  by_cases hn : (K₀ : ℤ) ≤ |n|
  · exact (h_hi n hn).trans (le_add_of_nonneg_right
      (mul_nonneg hClo.le (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg _))))
  · calc CircleSobolev.weight (r + 2) n * ‖coeffPair ψ n‖
        ≤ C_lo * CircleSobolev.weight t n * ‖coeffPair (pairInclusion htr ψ) n‖ := by
            rw [coeffPair_pairInclusion]
            exact mul_le_mul_of_nonneg_right (h_lo n (not_le.1 hn)) (norm_nonneg _)
      _ ≤ _ := by
            rw [mul_assoc]
            exact le_add_of_nonneg_left
              (mul_nonneg hChi.le (mul_nonneg (CircleSobolev.weight_nonneg r n) (norm_nonneg _)))

/-- High-low elliptic `H^{r+2}` estimate in terms of `‖η‖_r` and `‖ψ‖_0`, uniform on bounded
intervals away from `0` in `(c, ω)`. -/
theorem linL_norm_le_of_eq {r : ℝ} (hr : 0 ≤ r) (κ : ℝ) {m c_min ω_min : ℝ} (hm : m ≠ 0)
    (hc_min : 0 < c_min) (hω_min : 0 < ω_min) :
    ∃ C_hi > 0, ∃ C_lo > 0, ∀ {c ω : ℝ}, c_min ≤ |c| → ω_min ≤ |ω| →
      ∀ (ψ : SobolevPair (r + 2)) (η : SobolevPair r),
      linL r (r + 2) le_rfl κ m c ω ψ = η →
      ‖ψ‖ ≤ C_hi * ‖η‖ + C_lo * ‖pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ‖ := by
  obtain ⟨K₀, C_hi, hChi, hhl⟩ := linL_high_low_bound κ hm hc_min hω_min
  let C_lo : ℝ := (1 + (K₀ : ℝ)) ^ (r + 2)
  refine ⟨2 * C_hi, by positivity, 2 * C_lo, by positivity, fun {c ω} hc hω ψ η hL ↦ ?_⟩
  refine linL_norm_le_of_low (by linarith) hChi (Real.rpow_pos_of_pos (by positivity) _)
    (hhl hr hc hω ψ η hL) fun n hn ↦ ?_
  have hn_lt : |(n : ℝ)| ≤ (K₀ : ℝ) := by exact_mod_cast hn.le
  simp only [CircleSobolev.weight_def, Real.rpow_zero, mul_one]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- Order-independent high-low elliptic estimate `‖ψ‖_{r+2} ≤ C_hi * ‖η‖_r + C_lo * ‖ψ‖_r`. -/
theorem linL_step_norm_le_of_eq (κ : ℝ) {m c_min ω_min : ℝ} (hm : m ≠ 0)
    (hc_min : 0 < c_min) (hω_min : 0 < ω_min) :
    ∃ C_hi > 0, ∃ C_lo > 0, ∀ {r : ℝ} (_hr : 0 ≤ r) {c ω : ℝ},
      c_min ≤ |c| → ω_min ≤ |ω| → ∀ (ψ : SobolevPair (r + 2)) (η : SobolevPair r),
      linL r (r + 2) le_rfl κ m c ω ψ = η →
      ‖ψ‖ ≤ C_hi * ‖η‖ + C_lo * ‖pairInclusion (by linarith : r ≤ r + 2) ψ‖ := by
  obtain ⟨K₀, C_hi, hChi, hhl⟩ := linL_high_low_bound κ hm hc_min hω_min
  let C_lo : ℝ := (1 + (K₀ : ℝ)) ^ 2
  refine ⟨2 * C_hi, by positivity, 2 * C_lo, by positivity, fun {r} hr {c ω} hc hω ψ η hL ↦ ?_⟩
  refine linL_norm_le_of_low (by linarith) hChi (by positivity) (hhl hr hc hω ψ η hL) fun n hn ↦ ?_
  have hn_lt : |(n : ℝ)| ≤ (K₀ : ℝ) := by exact_mod_cast hn.le
  rw [CircleSobolev.weight_add r 2 n, CircleSobolev.weight_def 2 n, Real.rpow_two, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (CircleSobolev.weight_nonneg r n)

/-- Bounded one-step elliptic bootstrapping for `linL`: lifts `φ : SobolevPair 2` satisfying
`linL 0 2 ... κ m c ω φ = ι η` to `SobolevPair (r + 2)` with uniform norm bound
`‖ψ‖ ≤ C_ell * (‖η‖ + ‖φ‖)`. -/
theorem linL_bootstrapping_bound {r : ℝ} (hr : 0 ≤ r) (κ : ℝ) {m c_min ω_min : ℝ} (hm : m ≠ 0)
    (hc_min : 0 < c_min) (hω_min : 0 < ω_min) :
    ∃ C_ell > 0, ∀ {c ω : ℝ}, c_min ≤ |c| → ω_min ≤ |ω| →
      ∀ (φ : SobolevPair 2) (η : SobolevPair r),
      linL 0 2 (by norm_num) κ m c ω φ = pairInclusion hr η →
      ∃ ψ : SobolevPair (r + 2),
        pairInclusion (by linarith : (2 : ℝ) ≤ r + 2) ψ = φ ∧
          linL r (r + 2) le_rfl κ m c ω ψ = η ∧ ‖ψ‖ ≤ C_ell * (‖η‖ + ‖φ‖) := by
  obtain ⟨C_hi, hChi, C_lo, _, hnorm⟩ := linL_norm_le_of_eq hr κ hm hc_min hω_min
  let C_ell : ℝ := max C_hi C_lo
  refine ⟨C_ell, lt_of_lt_of_le hChi (le_max_left _ _), fun {c ω} hc hω φ η hL ↦ ?_⟩
  obtain ⟨ψ, hψ_inc, hψ_L⟩ :=
    linL_bootstrapping hr hm (abs_pos.1 (hc_min.trans_le hc)) (abs_pos.1 (hω_min.trans_le hω)) hL
  have hψ0 : ‖pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ‖ ≤ ‖φ‖ := by
    rw [← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : (2 : ℝ) ≤ r + 2) ψ, hψ_inc]
    exact norm_pairInclusion_le _ φ
  refine ⟨ψ, hψ_inc, hψ_L, (hnorm hc hω ψ η hψ_L).trans ?_⟩
  have := le_max_left C_hi C_lo; have := le_max_right C_hi C_lo
  calc C_hi * ‖η‖ + C_lo * ‖pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ‖
      ≤ C_ell * ‖η‖ + C_ell * ‖φ‖ := by gcongr
    _ = C_ell * (‖η‖ + ‖φ‖) := (mul_add C_ell ‖η‖ ‖φ‖).symm

/-- Order-independent step elliptic bootstrapping for `linL`: lifts `u : SobolevPair (r + 2)`
satisfying `linL r (r + 2) le_rfl κ m c ω u = ι rhs` to `u_next : SobolevPair (r + 4)` with
uniform bound `‖u_next‖ ≤ E * (‖rhs‖ + ‖u‖)`. -/
theorem linL_step_bootstrapping_bound (κ : ℝ) {m c_min ω_min : ℝ} (hm : m ≠ 0)
    (hc_min : 0 < c_min) (hω_min : 0 < ω_min) :
    ∃ E > 0, ∀ {r : ℝ} (_hr : 0 ≤ r) {c ω : ℝ}, c_min ≤ |c| → ω_min ≤ |ω| →
      ∀ (u rhs : SobolevPair (r + 2)),
      linL r (r + 2) le_rfl κ m c ω u = pairInclusion (by linarith : r ≤ r + 2) rhs →
      ∃ u_next : SobolevPair (r + 4),
        pairInclusion (by linarith : r + 2 ≤ r + 4) u_next = u ∧
          linL (r + 2) (r + 4) (by linarith) κ m c ω u_next = rhs ∧
          ‖u_next‖ ≤ E * (‖rhs‖ + ‖u‖) := by
  obtain ⟨C_hi, hChi, C_lo, _, hnorm⟩ := linL_step_norm_le_of_eq κ hm hc_min hω_min
  let E : ℝ := max C_hi C_lo
  refine ⟨E, lt_of_lt_of_le hChi (le_max_left _ _), fun {r} hr {c ω} hc hω u rhs hL ↦ ?_⟩
  have hL0 : linL 0 2 (by norm_num) κ m c ω (pairInclusion (by linarith : (2 : ℝ) ≤ r + 2) u) =
      pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) rhs := by
    apply ext_coeffPair; intro n
    simpa only [coeffPair_linL, coeffPair_pairInclusion] using congrArg (fun v ↦ coeffPair v n) hL
  obtain ⟨w, hw_inc, hw_L⟩ := linL_bootstrapping (by linarith : (0 : ℝ) ≤ r + 2) hm
    (abs_pos.1 (hc_min.trans_le hc)) (abs_pos.1 (hω_min.trans_le hω)) hL0
  have hu_inc_w : pairInclusion (by linarith : r + 2 ≤ (r + 2) + 2) w = u := by
    refine pairInclusion_injective (by linarith : (2 : ℝ) ≤ r + 2) ?_
    rw [pairInclusion_pairInclusion]; exact hw_inc
  let u_next : SobolevPair (r + 4) := pairInclusion (by linarith : r + 4 ≤ (r + 2) + 2) w
  have hu_L : linL (r + 2) (r + 4) (by linarith) κ m c ω u_next = rhs := by
    apply ext_coeffPair; intro n
    simpa only [u_next, coeffPair_linL, coeffPair_pairInclusion] using
      congrArg (fun v ↦ coeffPair v n) hw_L
  refine ⟨u_next, by dsimp [u_next]; rwa [pairInclusion_pairInclusion], hu_L, ?_⟩
  have := le_max_left C_hi C_lo; have := le_max_right C_hi C_lo
  calc ‖u_next‖ ≤ ‖w‖ := norm_pairInclusion_le _ w
    _ ≤ C_hi * ‖rhs‖ + C_lo * ‖pairInclusion (by linarith : r + 2 ≤ (r + 2) + 2) w‖ :=
          hnorm (by linarith) hc hω w rhs hw_L
    _ = C_hi * ‖rhs‖ + C_lo * ‖u‖ := by rw [hu_inc_w]
    _ ≤ E * (‖rhs‖ + ‖u‖) := by rw [mul_add]; gcongr

end EllipticBootstrapping

/-! ### Unconditional `C^∞` bootstrap for `Phib` solutions -/

section UnconditionalBootstrap

/-- Unconditional `C^∞` Sobolev bootstrapping: every `H²` solution of `Phib V₁ V₂ m c φ ω = 0`
with `V₁, V₂ ∈ C^∞` and `m, c, ω ≠ 0` lifts to `SobolevPair (n + 2)` for every `n : ℕ`. -/
theorem phib_bootstrap_nat {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {m c ω : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hω : ω ≠ 0)
    (φ : SobolevPair 2) (hPhib : Phib V₁ V₂ m c φ ω = 0) :
    ∀ n : ℕ, ∃ φ_n : SobolevPair ((n : ℝ) + 2),
      pairInclusion (by linarith : (2 : ℝ) ≤ (n : ℝ) + 2) φ_n = φ := by
  have hind : ∀ k : ℕ, ∃ φ_k : SobolevPair (2 * (k : ℝ) + 2),
      pairInclusion (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        (2 : ℝ) ≤ 2 * (k : ℝ) + 2) φ_k = φ := by
    intro k; induction k with
    | zero => exact ⟨pairInclusion (by norm_num) φ, by simp⟩
    | succ k ih =>
      obtain ⟨φ_k, hφ_k⟩ := ih
      let r : ℝ := 2 * (k : ℝ) + 2
      have hr2 : 2 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
      let η : SobolevPair r := DeltaMinus ω
        (forceNonlinear (by linarith : 1 / 2 < r) V₁ V₂ 1 (DeltaPlus ω φ_k))
      have hL : linL 0 2 (by norm_num) 1 m c ω φ = pairInclusion (by linarith : 0 ≤ r) η := by
        have hP := Phib_eq_linL_sub V₁ V₂ 1 m c φ ω
        rw [hPhib] at hP; rw [sub_eq_zero.1 hP.symm]; dsimp [η]
        rw [pairInclusion_DeltaMinus, ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
          hr2, pairInclusion_forceNonlinear hr2 (by norm_num) hr2 hV₁ hV₂, pairInclusion_DeltaPlus,
          hφ_k]
      obtain ⟨φ_next, hφ_next, _⟩ := linL_bootstrapping (by linarith : 0 ≤ r) hm hc hω hL
      have hle : 2 * ((k + 1 : ℕ) : ℝ) + 2 ≤ r + 2 := by dsimp [r]; push_cast; linarith
      exact ⟨pairInclusion hle φ_next, by rwa [pairInclusion_pairInclusion _ hle]⟩
  intro n; obtain ⟨φ_n, hφ_n⟩ := hind n
  exact ⟨pairInclusion (by linarith : (n : ℝ) + 2 ≤ 2 * (n : ℝ) + 2) φ_n,
    by rwa [pairInclusion_pairInclusion]⟩

/-- Every `H²` solution `Phib V₁ V₂ m c φ ω = 0` (`V₁, V₂ ∈ C^∞`, `m, c, ω ≠ 0`) defines a
`C^∞` periodic profile, a classical `IsPositionTravelingWave`, and a full lattice solution
`IsDimerLatticeSolution` via `travelingWaveAnsatz`. -/
theorem phib_solution_smooth_travelingWave {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁)
    (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) {m c ω : ℝ} (hm : m ≠ 0) (hc : c ≠ 0) (hω : ω ≠ 0)
    (φ : SobolevPair 2) (hPhib : Phib V₁ V₂ m c φ ω = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ) ∧
      IsPositionTravelingWave V₁ V₂ m c
        (fun X ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ (ω * X)) ∧
      IsDimerLatticeSolution V₁ V₂ m
        (travelingWaveAnsatz c
          (fun X ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ (ω * X))) := by
  have hboot := phib_bootstrap_nat hV₁ hV₂ hm hc hω φ hPhib
  obtain ⟨φ₃, hφ₃⟩ := hboot 1
  have hPhib3 : Phib V₁ V₂ m c (pairInclusion (by norm_num : (2 : ℝ) ≤ (1 : ℕ) + 2) φ₃) ω = 0 := by
    simpa [hφ₃] using hPhib
  have htw3 := isPositionTravelingWave_evalSobolevPair (by norm_num : (3 : ℝ) ≤ (1 : ℕ) + 2)
    (hV₁.of_le (by simp)) (hV₂.of_le (by simp)) hPhib3
  have htw : IsPositionTravelingWave V₁ V₂ m c
      (fun X ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ (ω * X)) := by
    have heq : (fun X ↦ evalSobolevPair (by norm_num : (1 / 2 : ℝ) < 2) φ (ω * X)) =
        fun X ↦ evalSobolevPair (by norm_num : 1 / 2 < ((1 : ℕ) : ℝ) + 2) φ₃ (ω * X) :=
      funext fun X ↦ by rw [← hφ₃, evalSobolevPair_pairInclusion]
    rwa [heq]
  exact ⟨contDiff_infty_evalSobolevPair φ hboot, htw,
    isDimerLatticeSolution_travelingWaveAnsatz htw⟩

end UnconditionalBootstrap

end Papers.arxiv_2412_17733
