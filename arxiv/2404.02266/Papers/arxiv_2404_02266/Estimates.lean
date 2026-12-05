module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Tracking the Mean of
   a Piecewise Stationary Sequence", arXiv:2404.02266, https://arxiv.org/abs/2404.02266.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2404_02266.Defs

/-!
# Deterministic Estimates for Piecewise Stationary Mean Tracking

This module proves the deterministic analytic bounds used in the analysis of the known-transition
and recursive weighted mean estimators:

- Power-sum integral comparison bounds.
- Product-to-exponential forgetting bounds for `\prod (1 - i ^ (-\delta))`.
- Squared-weight sum bound `\sum_{j=1}^l \theta_{j,l}^2 \le 5 (\log l)^2 / l^\delta`.
- Explicit exponential domination lemmas combining multiple stretched-exponential error terms into
  `\exp(-t^\theta)` for sufficiently large `t`.

## Main declarations

- `Papers.arxiv_2404_02266.sum_rpow_neg_ge`, `Papers.arxiv_2404_02266.sum_rpow_neg_le`,
  `Papers.arxiv_2404_02266.sum_Icc_one_rpow_neg_ge`: harmonic/power-sum comparison bounds.
- `Papers.arxiv_2404_02266.prod_one_sub_rpow_neg_le_exp`,
  `Papers.arxiv_2404_02266.sum_weightTheta_prefix_le_exp`: exponential decay of prefix weights.
- `Papers.arxiv_2404_02266.sum_weightTheta_sq_le`: squared-weight sum bound.
- `Papers.arxiv_2404_02266.four_mul_nat_mul_exp_neg_rpow_le`: explicit asymptotic exponential
  domination.

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 3, Step 1: equation `\label{a_bounds}`.
  - Section 3, Step 2: equation `\label{temp_pf}`.
  - Section 3, Step 3: equation `\label{theta_est}`.

## Formalization Notes

None in this module (purely deterministic analytic bounds).
-/

@[expose] public section

namespace Papers.arxiv_2404_02266

/-! ### Power-Sum Comparison Bounds -/

section PowerSums

/-- Lower bound in (`\ref{a_bounds}`): for `1 ≤ r₁ ≤ r₂` and `0 < β`,
`(r₂ - r₁) / r₂ ^ β ≤ ∑ j ∈ Icc r₁ r₂, j ^ (-β)`. -/
theorem sum_rpow_neg_ge {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) {β : ℝ} (hβ : 0 < β) :
    ((r₂ : ℝ) - (r₁ : ℝ)) / (r₂ : ℝ) ^ β ≤ ∑ j ∈ Finset.Icc r₁ r₂, (j : ℝ) ^ (-β) := by
  have hr2_pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j ∈ Finset.Icc r₁ r₂, (r₂ : ℝ) ^ (-β) ≤ (j : ℝ) ^ (-β) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.rpow_le_rpow_of_nonpos hj_pos (Nat.cast_le.mpr hj.2) (neg_nonpos.mpr hβ.le)
  have hcard : ((r₂ : ℝ) - (r₁ : ℝ)) ≤ ((Finset.Icc r₁ r₂).card : ℝ) := by
    rw [Nat.card_Icc]
    have hsub : r₂ - r₁ ≤ r₂ + 1 - r₁ := by omega
    have hle : ((r₂ - r₁ : ℕ) : ℝ) ≤ ((r₂ + 1 - r₁ : ℕ) : ℝ) := Nat.cast_le.mpr hsub
    rwa [Nat.cast_sub hr12] at hle
  calc
    ((r₂ : ℝ) - (r₁ : ℝ)) / (r₂ : ℝ) ^ β
      = ((r₂ : ℝ) - (r₁ : ℝ)) * (r₂ : ℝ) ^ (-β) := by
        rw [div_eq_mul_inv, Real.rpow_neg hr2_pos.le]
    _ ≤ ((Finset.Icc r₁ r₂).card : ℝ) * (r₂ : ℝ) ^ (-β) := by
        gcongr
    _ = ∑ _j ∈ Finset.Icc r₁ r₂, (r₂ : ℝ) ^ (-β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc r₁ r₂, (j : ℝ) ^ (-β) := Finset.sum_le_sum hterm

/-- Strict `1`-based lower bound: for `1 ≤ r` and `0 < β`,
`r ^ (1 - β) ≤ ∑ j ∈ Icc 1 r, j ^ (-β)`. -/
theorem sum_Icc_one_rpow_neg_ge {r : ℕ} (hr : 1 ≤ r) {β : ℝ} (hβ : 0 < β) :
    (r : ℝ) ^ (1 - β) ≤ ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (-β) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hterm : ∀ j ∈ Finset.Icc 1 r, (r : ℝ) ^ (-β) ≤ (j : ℝ) ^ (-β) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hj.1)
      (Nat.cast_le.mpr hj.2) (neg_nonpos.mpr hβ.le)
  calc
    (r : ℝ) ^ (1 - β) = (r : ℝ) ^ ((1 : ℝ) + (-β)) := by ring_nf
    _ = (r : ℝ) * (r : ℝ) ^ (-β) := by
        rw [Real.rpow_add hr_pos, Real.rpow_one]
    _ = ((Finset.Icc 1 r).card : ℝ) * (r : ℝ) ^ (-β) := by simp
    _ = ∑ _j ∈ Finset.Icc 1 r, (r : ℝ) ^ (-β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (-β) := Finset.sum_le_sum hterm

private lemma rpow_neg_le_slope {j : ℕ} (hj : 2 ≤ j) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (j : ℝ) ^ (-β) ≤ ((j : ℝ) ^ (1 - β) - ((j - 1 : ℕ) : ℝ) ^ (1 - β)) / (1 - β) := by
  set a : ℝ := ((j - 1 : ℕ) : ℝ)
  set b : ℝ := (j : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a < b := Nat.cast_lt.mpr (by omega)
  have hba : b - a = 1 := by
    dsimp [a, b]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ ↦ t ^ (1 - β))
      ((1 - β) * x ^ ((1 - β) - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans_le hx.1).ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - β))
    (fun t ↦ (1 - β) * t ^ ((1 - β) - 1)) hab
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_pos : 0 < c := ha_pos.trans hc_mem.1
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hexp : (1 - β) - 1 = -β := by ring
  rw [hba, div_one, hexp] at hc_eq
  have hj_le : b ^ (-β) ≤ c ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (neg_nonpos.mpr hβ0.le)
  rw [le_div_iff₀ h1mb, mul_comm]
  calc
    (1 - β) * b ^ (-β) ≤ (1 - β) * c ^ (-β) := by gcongr
    _ = b ^ (1 - β) - a ^ (1 - β) := hc_eq

private lemma sum_Icc_sub_prev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (f j - f (j - 1)) = f b - f a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hempty : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := by simp
      rw [hempty, Finset.sum_empty, sub_self]
    · have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

/-- Upper bound in (`\ref{a_bounds}`): for `1 ≤ r₁ ≤ r₂` and `0 < β < 1`,
`∑ j ∈ Icc r₁ r₂, j ^ (-β) ≤ 1 + (r₂ ^ (1 - β) - r₁ ^ (1 - β)) / (1 - β)`. -/
theorem sum_rpow_neg_le {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∑ j ∈ Finset.Icc r₁ r₂, (j : ℝ) ^ (-β) ≤
      1 + ((r₂ : ℝ) ^ (1 - β) - (r₁ : ℝ) ^ (1 - β)) / (1 - β) := by
  have hIcc : Finset.Icc r₁ r₂ = insert r₁ (Finset.Icc (r₁ + 1) r₂) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hr1_le_one : (r₁ : ℝ) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hr1) (neg_nonpos.mpr hβ0.le)
  have htail : ∑ j ∈ Finset.Icc (r₁ + 1) r₂, (j : ℝ) ^ (-β) ≤
      ((r₂ : ℝ) ^ (1 - β) - (r₁ : ℝ) ^ (1 - β)) / (1 - β) := by
    have hterm : ∀ j ∈ Finset.Icc (r₁ + 1) r₂,
        (j : ℝ) ^ (-β) ≤ ((j : ℝ) ^ (1 - β) - ((j - 1 : ℕ) : ℝ) ^ (1 - β)) / (1 - β) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact rpow_neg_le_slope (by omega) hβ0 hβ1
    calc
      ∑ j ∈ Finset.Icc (r₁ + 1) r₂, (j : ℝ) ^ (-β)
        ≤ ∑ j ∈ Finset.Icc (r₁ + 1) r₂,
            ((j : ℝ) ^ (1 - β) - ((j - 1 : ℕ) : ℝ) ^ (1 - β)) / (1 - β) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Icc (r₁ + 1) r₂,
            ((j : ℝ) ^ (1 - β) - ((j - 1 : ℕ) : ℝ) ^ (1 - β))) * (1 - β)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = ((r₂ : ℝ) ^ (1 - β) - (r₁ : ℝ) ^ (1 - β)) / (1 - β) := by
          rw [sum_Icc_sub_prev (fun j : ℕ ↦ (j : ℝ) ^ (1 - β)) hr12, div_eq_mul_inv]
  linarith

end PowerSums

/-! ### Forgetting Product Bounds -/

section ForgettingProduct

private lemma prod_Icc_le_prod_Icc {f g : ℕ → ℝ} (a b : ℕ)
    (hf : ∀ i ∈ Finset.Icc a b, 0 ≤ f i) (hfg : ∀ i ∈ Finset.Icc a b, f i ≤ g i) :
    ∏ i ∈ Finset.Icc a b, f i ≤ ∏ i ∈ Finset.Icc a b, g i := by
  induction b with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [Finset.Icc_self, Finset.prod_singleton]
      exact hfg 0 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    · have hempty : Finset.Icc a 0 = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]
  | succ b ih =>
    rcases lt_or_ge b (a - 1) with hlt | hge
    · have hempty : Finset.Icc a (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hempty]
    · have hsub : Finset.Icc a b ⊆ Finset.Icc a (b + 1) := Finset.Icc_subset_Icc_right (by omega)
      have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      refine mul_le_mul (hfg _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (ih (fun i hi ↦ hf i (hsub hi)) (fun i hi ↦ hfg i (hsub hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (hsub hi)) ?_
      exact (hf _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans
        (hfg _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- Product-to-exponential bound (`\ref{temp_pf}`): for `0 ≤ δ`, `N ≤ l`, `A ≤ l - N`, and
`0 < B` with `l ≤ B`, `\prod_{i=N+1}^l (1 - i ^ (-\delta)) \le \exp(-A / B ^ \delta)`. -/
theorem prod_one_sub_rpow_neg_le_exp {δ A B : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B)
    {N l : ℕ} (hNl : N ≤ l) (hA : A ≤ ((l - N : ℕ) : ℝ)) (hlB : (l : ℝ) ≤ B) :
    ∏ i ∈ Finset.Icc (N + 1) l, (1 - (i : ℝ) ^ (-δ)) ≤ Real.exp (-A / B ^ δ) := by
  have hterm_nn : ∀ i ∈ Finset.Icc (N + 1) l, 0 ≤ 1 - (i : ℝ) ^ (-δ) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [sub_nonneg]
    exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega)) (neg_nonpos.mpr hδ)
  have hterm_exp : ∀ i ∈ Finset.Icc (N + 1) l,
      1 - (i : ℝ) ^ (-δ) ≤ Real.exp (-(i : ℝ) ^ (-δ)) := by
    intro i _
    linarith [Real.add_one_le_exp (-(i : ℝ) ^ (-δ))]
  have hsum_ge : A / B ^ δ ≤ ∑ i ∈ Finset.Icc (N + 1) l, (i : ℝ) ^ (-δ) := by
    have hitem : ∀ i ∈ Finset.Icc (N + 1) l, B ^ (-δ) ≤ (i : ℝ) ^ (-δ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have hiB : (i : ℝ) ≤ B := (Nat.cast_le.mpr hi.2).trans hlB
      exact Real.rpow_le_rpow_of_nonpos hi_pos hiB (neg_nonpos.mpr hδ)
    have hcard_eq : (Finset.Icc (N + 1) l).card = l - N := by
      rw [Nat.card_Icc]
      omega
    calc
      A / B ^ δ = A * B ^ (-δ) := by rw [div_eq_mul_inv, Real.rpow_neg hB.le]
      _ ≤ ((l - N : ℕ) : ℝ) * B ^ (-δ) := by
          gcongr
      _ = ((Finset.Icc (N + 1) l).card : ℝ) * B ^ (-δ) := by rw [hcard_eq]
      _ = ∑ _i ∈ Finset.Icc (N + 1) l, B ^ (-δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Icc (N + 1) l, (i : ℝ) ^ (-δ) := Finset.sum_le_sum hitem
  calc
    ∏ i ∈ Finset.Icc (N + 1) l, (1 - (i : ℝ) ^ (-δ))
      ≤ ∏ i ∈ Finset.Icc (N + 1) l, Real.exp (-(i : ℝ) ^ (-δ)) :=
        prod_Icc_le_prod_Icc (N + 1) l hterm_nn hterm_exp
    _ = Real.exp (∑ i ∈ Finset.Icc (N + 1) l, -(i : ℝ) ^ (-δ)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (- ∑ i ∈ Finset.Icc (N + 1) l, (i : ℝ) ^ (-δ)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ Real.exp (-A / B ^ δ) := by
        rw [Real.exp_le_exp, show -A / B ^ δ = -(A / B ^ δ) by ring]
        exact neg_le_neg hsum_ge

/-- Prefix weight sum exponential bound: for `0 ≤ δ`, `1 ≤ l`, `N ≤ l`, `A ≤ l - N`, and
`0 < B` with `l ≤ B`, `\sum_{j=1}^N \theta_{j,l} \le \exp(-A / B^\delta)`. -/
theorem sum_weightTheta_prefix_le_exp {δ A B : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B)
    {N l : ℕ} (hl : 1 ≤ l) (hNl : N ≤ l) (hA : A ≤ ((l - N : ℕ) : ℝ)) (hlB : (l : ℝ) ≤ B) :
    ∑ j ∈ Finset.Icc 1 N, weightTheta δ j l ≤ Real.exp (-A / B ^ δ) := by
  rw [sum_weightTheta_prefix_eq_prod δ hl hNl]
  simp_rw [weightAlpha_def]
  exact prod_one_sub_rpow_neg_le_exp hδ hB hNl hA hlB

end ForgettingProduct

/-! ### Squared-Weight Sum Bound -/

section SquaredWeights

private lemma weightTheta_sq_le_exp {δ : ℝ} (hδ : 0 ≤ δ) {j l : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) :
    weightTheta δ j l ^ 2 ≤
      (j : ℝ) ^ (-2 * δ) * Real.exp (-2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ i ∈ Finset.Icc (j + 1) l, (1 - (i : ℝ) ^ (-δ)) ≤
      Real.exp (-((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) :=
    prod_one_sub_rpow_neg_le_exp hδ hl_pos hjl le_rfl le_rfl
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc (j + 1) l, (1 - (i : ℝ) ^ (-δ)) := by
    refine Finset.prod_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [sub_nonneg]
    exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega)) (neg_nonpos.mpr hδ)
  have htheta_nn : 0 ≤ weightTheta δ j l := weightTheta_nonneg hδ hj
  have htheta_le : weightTheta δ j l ≤
      (j : ℝ) ^ (-δ) * Real.exp (-((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) := by
    rw [weightTheta_eq_rpow_mul]
    gcongr
  have hrhs_nn : 0 ≤ (j : ℝ) ^ (-δ) * Real.exp (-((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) := by
    positivity
  calc
    weightTheta δ j l ^ 2
      ≤ ((j : ℝ) ^ (-δ) * Real.exp (-((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ)) ^ 2 :=
        sq_le_sq' (by linarith) htheta_le
    _ = ((j : ℝ) ^ (-δ)) ^ 2 * (Real.exp (-((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ)) ^ 2 := by ring
    _ = (j : ℝ) ^ (-2 * δ) * Real.exp (-2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) := by
        congr 1
        · rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
          ring_nf
        · rw [← Real.exp_nat_mul]
          ring_nf

private lemma log_le_inv_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hlog : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hxα
  rw [Real.log_rpow hx] at hlog
  have h1 : α * Real.log x ≤ x ^ α := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ hα]
  linarith

private lemma nat_mul_exp_neg_two_sq_log_le {l : ℕ} (hl : 9 ≤ l) :
    (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2) ≤ 1 / (l : ℝ) ^ 2 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 2 ≤ Real.log l := by
    have h8 : Real.exp 2 < 9 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := by gcongr
        _ = 9 := by norm_num
    have h9 : Real.exp 2 ≤ (l : ℝ) := h8.le.trans (by exact_mod_cast hl)
    exact (Real.le_log_iff_exp_le hl_pos).mpr h9
  have hexp_le : 4 * Real.log l ≤ 2 * (Real.log l) ^ 2 := by nlinarith
  have h4 : (l : ℝ) ^ (4 : ℝ) = (l : ℝ) ^ (4 : ℕ) := Real.rpow_natCast l 4
  calc
    (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2)
      ≤ (l : ℝ) * Real.exp (-4 * Real.log l) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hl_pos.le
    _ = (l : ℝ) * ((l : ℝ) ^ (4 : ℝ))⁻¹ := by
        congr 1
        rw [show (-4 * Real.log l : ℝ) = -(4 * Real.log l) by ring, Real.exp_neg,
          ← Real.log_rpow hl_pos, Real.exp_log (Real.rpow_pos_of_pos hl_pos 4)]
    _ = 1 / (l : ℝ) ^ 3 := by
        rw [h4]
        field_simp
    _ ≤ 1 / (l : ℝ) ^ 2 := by
        have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
        have h23 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3 := by nlinarith
        exact one_div_le_one_div_of_le (sq_pos_of_pos hl_pos) h23

/-- Squared-weight sum bound (`\ref{theta_est}`): for `0 < δ < 1`, there exists `L₀ ≥ 2` such
that for all `l ≥ L₀`, `\sum_{j=1}^l \theta_{j,l}^2 \le 5 (\log l)^2 / l^\delta`. -/
theorem sum_weightTheta_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ l : ℕ, L₀ ≤ l →
      ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l ^ 2 ≤
        5 * (Real.log l) ^ 2 / (l : ℝ) ^ δ := by
  set η : ℝ := (1 - δ) / 4
  have hη : 0 < η := by positivity
  set C : ℝ := 1 / η ^ 2
  have hC : 0 < C := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((4 * C) ^ (2 / (1 - δ)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((8 : ℝ) ^ (1 / δ))
  refine ⟨max 9 (max N₁ N₂), by omega, fun l hl ↦ ?_⟩
  have hl9 : 9 ≤ l := (le_max_left _ _).trans hl
  have hlN1 : N₁ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlN2 : N₂ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
  have hlog_ge1 : 1 ≤ Real.log l := by
    have he : Real.exp 1 ≤ (l : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 3 ≤ l)
      linarith
    exact (Real.le_log_iff_exp_le hl_pos).mpr he
  set K : ℕ := Nat.ceil ((l : ℝ) ^ δ * (Real.log l) ^ 2)
  have hK_ge : (l : ℝ) ^ δ * (Real.log l) ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_lt : (K : ℝ) < (l : ℝ) ^ δ * (Real.log l) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hK_half : (K : ℝ) ≤ (l : ℝ) / 2 := by
    have hlog_bd : Real.log l ≤ (1 / η) * (l : ℝ) ^ η := log_le_inv_mul_rpow hl_pos hη
    have hlog_sq : (Real.log l) ^ 2 ≤ C * (l : ℝ) ^ (2 * η) := by
      have hsq : ((l : ℝ) ^ η) ^ 2 = ((l : ℝ) ^ η) ^ (2 : ℕ) := rfl
      calc
        (Real.log l) ^ 2 ≤ ((1 / η) * (l : ℝ) ^ η) ^ 2 :=
          sq_le_sq' (by linarith [Real.log_nonneg hl_ge1]) hlog_bd
        _ = C * ((l : ℝ) ^ η) ^ 2 := by rw [mul_pow, one_div_pow]
        _ = C * (l : ℝ) ^ (2 * η) := by
          rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le]
          ring_nf
    have hterm1 : (l : ℝ) ^ δ * (Real.log l) ^ 2 ≤ (l : ℝ) / 4 := by
      have h4C : 4 * C ≤ (l : ℝ) ^ ((1 - δ) / 2) := by
        have hlt : (4 * C) ^ (2 / (1 - δ)) < (l : ℝ) :=
          hN₁.trans_le (Nat.cast_le.mpr hlN1)
        have hpos_exp : 0 < (1 - δ) / 2 := by positivity
        calc
          4 * C = ((4 * C) ^ (2 / (1 - δ))) ^ ((1 - δ) / 2) := by
            rw [← Real.rpow_mul (by positivity)]
            have hmul : (2 / (1 - δ)) * ((1 - δ) / 2) = 1 := by
              have : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
              field_simp
            rw [hmul, Real.rpow_one]
          _ ≤ (l : ℝ) ^ ((1 - δ) / 2) :=
            Real.rpow_le_rpow (by positivity) hlt.le hpos_exp.le
      have hexp_eq : δ + 2 * η = 1 - (1 - δ) / 2 := by dsimp [η]; ring
      have hC_div : C / (l : ℝ) ^ ((1 - δ) / 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hl_pos _)]
        linarith
      calc
        (l : ℝ) ^ δ * (Real.log l) ^ 2
          ≤ (l : ℝ) ^ δ * (C * (l : ℝ) ^ (2 * η)) := by gcongr
        _ = C * ((l : ℝ) ^ δ * (l : ℝ) ^ (2 * η)) := by ring
        _ = C * (l : ℝ) ^ (1 - (1 - δ) / 2) := by
          rw [← Real.rpow_add hl_pos, hexp_eq]
        _ = (l : ℝ) * (C / (l : ℝ) ^ ((1 - δ) / 2)) := by
          rw [Real.rpow_sub hl_pos, Real.rpow_one]
          ring
        _ ≤ (l : ℝ) * (1 / 4) := by gcongr
        _ = (l : ℝ) / 4 := by ring
    have h1_le : (1 : ℝ) ≤ (l : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 4 ≤ l)
      linarith
    linarith
  set S₁ : Finset ℕ := (Finset.Icc 1 l).filter (fun j ↦ K ≤ l - j)
  set S₂ : Finset ℕ := (Finset.Icc 1 l).filter (fun j ↦ ¬ K ≤ l - j)
  have hsplit : ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l ^ 2 =
      (∑ j ∈ S₁, weightTheta δ j l ^ 2) + (∑ j ∈ S₂, weightTheta δ j l ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 l) (fun j ↦ K ≤ l - j)
      (fun j ↦ weightTheta δ j l ^ 2)).symm
  have hS1 : ∑ j ∈ S₁, weightTheta δ j l ^ 2 ≤
      (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2) := by
    have hterm : ∀ j ∈ S₁, weightTheta δ j l ^ 2 ≤ Real.exp (-2 * (Real.log l) ^ 2) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj_rpow : (j : ℝ) ^ (-2 * δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hj.1.1) (by linarith)
      have hexp_le : -2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ ≤ -2 * (Real.log l) ^ 2 := by
        have hlj : (K : ℝ) ≤ ((l - j : ℕ) : ℝ) := Nat.cast_le.mpr hj.2
        have h1 : (l : ℝ) ^ δ * (Real.log l) ^ 2 ≤ ((l - j : ℕ) : ℝ) := hK_ge.trans hlj
        have hpow_pos : (0 : ℝ) < (l : ℝ) ^ δ := Real.rpow_pos_of_pos hl_pos δ
        rw [div_le_iff₀ hpow_pos]
        nlinarith
      calc
        weightTheta δ j l ^ 2
          ≤ (j : ℝ) ^ (-2 * δ) * Real.exp (-2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) :=
            weightTheta_sq_le_exp hδ0.le hj.1.1 hj.1.2
        _ ≤ 1 * Real.exp (-2 * (Real.log l) ^ 2) := by
            gcongr
        _ = Real.exp (-2 * (Real.log l) ^ 2) := one_mul _
    calc
      ∑ j ∈ S₁, weightTheta δ j l ^ 2
        ≤ ∑ _j ∈ S₁, Real.exp (-2 * (Real.log l) ^ 2) := Finset.sum_le_sum hterm
      _ = (S₁.card : ℝ) * Real.exp (-2 * (Real.log l) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2) := by
          gcongr
          have hcard : S₁.card ≤ (Finset.Icc 1 l).card := Finset.card_filter_le _ _
          simpa using hcard
  have hS2 : ∑ j ∈ S₂, weightTheta δ j l ^ 2 ≤
      4 * (Real.log l) ^ 2 / (l : ℝ) ^ δ + 4 / (l : ℝ) ^ (2 * δ) := by
    have hterm : ∀ j ∈ S₂, weightTheta δ j l ^ 2 ≤ 4 / (l : ℝ) ^ (2 * δ) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc, not_le] at hj
      have hj_gt : (l : ℝ) / 2 < (j : ℝ) := by
        have hlj : (l : ℝ) < (j : ℝ) + (K : ℝ) := by
          have : l < j + K := by omega
          exact_mod_cast this
        linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1.1
      have hj_rpow : (j : ℝ) ^ (-2 * δ) ≤ 4 / (l : ℝ) ^ (2 * δ) := by
        have h2pow : (2 : ℝ) ^ (2 * δ) ≤ 4 := by
          calc
            (2 : ℝ) ^ (2 * δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * δ) := by positivity
        have hl2pos : (0 : ℝ) < (l : ℝ) ^ (2 * δ) := by positivity
        calc
          (j : ℝ) ^ (-2 * δ) ≤ ((l : ℝ) / 2) ^ (-2 * δ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hj_gt.le (by linarith)
          _ = ((l : ℝ) / 2) ^ (-(2 * δ)) := by ring_nf
          _ = (2 : ℝ) ^ (2 * δ) / (l : ℝ) ^ (2 * δ) := by
            rw [Real.div_rpow hl_pos.le (by norm_num), Real.rpow_neg hl_pos.le,
              Real.rpow_neg (by norm_num)]
            field_simp
          _ ≤ 4 / (l : ℝ) ^ (2 * δ) := by gcongr
      have hexp_le : Real.exp (-2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnum : 0 ≤ 2 * ((l - j : ℕ) : ℝ) := by positivity
        have hden : 0 ≤ (l : ℝ) ^ δ := Real.rpow_nonneg hl_pos.le δ
        rw [show -2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ =
          -(2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) by ring]
        exact neg_nonpos.mpr (div_nonneg hnum hden)
      calc
        weightTheta δ j l ^ 2
          ≤ (j : ℝ) ^ (-2 * δ) * Real.exp (-2 * ((l - j : ℕ) : ℝ) / (l : ℝ) ^ δ) :=
            weightTheta_sq_le_exp hδ0.le hj.1.1 hj.1.2
        _ ≤ (4 / (l : ℝ) ^ (2 * δ)) * 1 := by gcongr
        _ = 4 / (l : ℝ) ^ (2 * δ) := mul_one _
    have hS2_card : S₂.card ≤ K := by
      have hinj : Set.InjOn (fun j ↦ l - j) (S₂ : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        rcases hj₁ with ⟨⟨_, hj1⟩, _⟩
        rcases hj₂ with ⟨⟨_, hj2⟩, _⟩
        dsimp only at heq
        omega
      have himg : S₂.image (fun j ↦ l - j) ⊆ Finset.range K := by
        intro m hm
        rw [Finset.mem_image] at hm
        rcases hm with ⟨j, hj, rfl⟩
        rw [Finset.mem_filter, not_le] at hj
        exact Finset.mem_range.mpr hj.2
      calc
        S₂.card = (S₂.image (fun j ↦ l - j)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range K).card := Finset.card_le_card himg
        _ = K := Finset.card_range K
    have hS2_card_real : (S₂.card : ℝ) ≤ (l : ℝ) ^ δ * (Real.log l) ^ 2 + 1 :=
      (Nat.cast_le.mpr hS2_card).trans hK_lt.le
    calc
      ∑ j ∈ S₂, weightTheta δ j l ^ 2
        ≤ ∑ _j ∈ S₂, (4 / (l : ℝ) ^ (2 * δ)) := Finset.sum_le_sum hterm
      _ = (S₂.card : ℝ) * (4 / (l : ℝ) ^ (2 * δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((l : ℝ) ^ δ * (Real.log l) ^ 2 + 1) * (4 / (l : ℝ) ^ (2 * δ)) := by
          gcongr
      _ = 4 * (Real.log l) ^ 2 / (l : ℝ) ^ δ + 4 / (l : ℝ) ^ (2 * δ) := by
          have h2δ : (l : ℝ) ^ (2 * δ) = (l : ℝ) ^ δ * (l : ℝ) ^ δ := by
            rw [← Real.rpow_add hl_pos, show δ + δ = 2 * δ by ring]
          have hlδ_ne : (l : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hl_pos δ).ne'
          rw [h2δ]
          field_simp
  have hlδ_ge8 : (8 : ℝ) ≤ (l : ℝ) ^ δ := by
    have hlt : (8 : ℝ) ^ (1 / δ) < (l : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hlN2)
    calc
      (8 : ℝ) = ((8 : ℝ) ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ (l : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hlt.le hδ0.le
  have h_rem1 : 4 / (l : ℝ) ^ (2 * δ) ≤ (1 / 2) * (Real.log l) ^ 2 / (l : ℝ) ^ δ := by
    have h2δ : (l : ℝ) ^ (2 * δ) = (l : ℝ) ^ δ * (l : ℝ) ^ δ := by
      rw [← Real.rpow_add hl_pos, show δ + δ = 2 * δ by ring]
    have hlδ_pos : 0 < (l : ℝ) ^ δ := Real.rpow_pos_of_pos hl_pos δ
    have hlog_sq_ge : 1 ≤ (Real.log l) ^ 2 := by nlinarith
    rw [h2δ, div_le_div_iff₀ (mul_pos hlδ_pos hlδ_pos) hlδ_pos]
    calc
      4 * (l : ℝ) ^ δ ≤ 4 * (l : ℝ) ^ δ * (Real.log l) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hlog_sq_ge
      _ = (4 : ℝ) * (l : ℝ) ^ δ * (Real.log l) ^ 2 := rfl
      _ ≤ ((1 / 2 : ℝ) * (l : ℝ) ^ δ) * (l : ℝ) ^ δ * (Real.log l) ^ 2 := by
        gcongr
        linarith
      _ = (1 / 2 * (Real.log l) ^ 2) * ((l : ℝ) ^ δ * (l : ℝ) ^ δ) := by ring
  have h_rem2 : (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2) ≤
      (1 / 2) * (Real.log l) ^ 2 / (l : ℝ) ^ δ := by
    have hlδ_le_l : (l : ℝ) ^ δ ≤ (l : ℝ) := by
      calc
        (l : ℝ) ^ δ ≤ (l : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hl_ge1 hδ1.le
        _ = (l : ℝ) := Real.rpow_one l
    have hlδ_pos : 0 < (l : ℝ) ^ δ := Real.rpow_pos_of_pos hl_pos δ
    have hlog_sq_ge : 1 ≤ (Real.log l) ^ 2 := by nlinarith
    calc
      (l : ℝ) * Real.exp (-2 * (Real.log l) ^ 2)
        ≤ 1 / (l : ℝ) ^ 2 := nat_mul_exp_neg_two_sq_log_le hl9
      _ ≤ (1 / 2) * (Real.log l) ^ 2 / (l : ℝ) ^ δ := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hl_pos) hlδ_pos]
          nlinarith
  calc
    ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l ^ 2
      = (∑ j ∈ S₁, weightTheta δ j l ^ 2) + (∑ j ∈ S₂, weightTheta δ j l ^ 2) := hsplit
    _ ≤ (1 / 2) * (Real.log l) ^ 2 / (l : ℝ) ^ δ +
          (4 * (Real.log l) ^ 2 / (l : ℝ) ^ δ + (1 / 2) * (Real.log l) ^ 2 / (l : ℝ) ^ δ) := by
        linarith
    _ = 5 * (Real.log l) ^ 2 / (l : ℝ) ^ δ := by ring

end SquaredWeights

/-! ### Explicit Asymptotic Exponential Domination -/

section Asymptotics

/-- Explicit exponential domination: for any `c > 0` and `p > 0`, setting `θ = p / 2 > 0`,
there exists `t₀ ≥ 1` such that `4 * t * exp (-c * t ^ p) ≤ exp (-t ^ θ)` for all `t ≥ t₀`. -/
theorem four_mul_nat_mul_exp_neg_rpow_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      4 * (t : ℝ) * Real.exp (-c * (t : ℝ) ^ p) ≤ Real.exp (-(t : ℝ) ^ (p / 2)) := by
  set η : ℝ := p / 2
  have hη : 0 < η := by positivity
  set A : ℝ := 5 + 1 / η
  have hA : 0 < A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((A / c) ^ (1 / η))
  refine ⟨max 1 N, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htN : N ≤ t := (le_max_right _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have h4t : (4 : ℝ) * (t : ℝ) = Real.exp (Real.log 4 + Real.log t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log ht_pos]
  have hlog4 : Real.log 4 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlogt : Real.log t ≤ (1 / η) * (t : ℝ) ^ η := log_le_inv_mul_rpow ht_pos hη
  have h1_le : (1 : ℝ) ≤ (t : ℝ) ^ η := Real.one_le_rpow ht_ge1 hη.le
  have hAc : A ≤ c * (t : ℝ) ^ η := by
    have hlt : (A / c) ^ (1 / η) < (t : ℝ) := hN.trans_le (Nat.cast_le.mpr htN)
    have hdiv : A / c ≤ (t : ℝ) ^ η := by
      calc
        A / c = ((A / c) ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
        _ ≤ (t : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hlt.le hη.le
    rw [div_le_iff₀ hc] at hdiv
    linarith
  have hexp_ineq : Real.log 4 + Real.log t + (t : ℝ) ^ η ≤ c * (t : ℝ) ^ p := by
    have hp_eq : η + η = p := by dsimp [η]; ring
    calc
      Real.log 4 + Real.log t + (t : ℝ) ^ η
        ≤ 4 + (1 / η) * (t : ℝ) ^ η + (t : ℝ) ^ η := by linarith
      _ ≤ 4 * (t : ℝ) ^ η + (1 / η) * (t : ℝ) ^ η + (t : ℝ) ^ η := by linarith
      _ = A * (t : ℝ) ^ η := by dsimp [A]; ring
      _ ≤ (c * (t : ℝ) ^ η) * (t : ℝ) ^ η := by gcongr
      _ = c * ((t : ℝ) ^ η * (t : ℝ) ^ η) := by ring
      _ = c * (t : ℝ) ^ p := by rw [← Real.rpow_add ht_pos, hp_eq]
  calc
    4 * (t : ℝ) * Real.exp (-c * (t : ℝ) ^ p)
      = Real.exp (Real.log 4 + Real.log t) * Real.exp (-c * (t : ℝ) ^ p) := by rw [h4t]
    _ = Real.exp (Real.log 4 + Real.log t + -c * (t : ℝ) ^ p) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(t : ℝ) ^ (p / 2)) := by
        rw [Real.exp_le_exp]
        dsimp [η] at hexp_ineq
        linarith

/-- Explicit exponential domination with `(log t)^2` denominator: for any `c > 0` and `p > 0`,
there exists `t₀ ≥ 2` such that `2 * t * exp (-c * t ^ p / (log t)^2) ≤ exp (-t ^ (p / 4))` for
all `t ≥ t₀`. -/
theorem two_mul_nat_mul_exp_neg_rpow_div_log_sq_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    ∃ t₀ : ℕ, 2 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      2 * (t : ℝ) * Real.exp (-c * (t : ℝ) ^ p / (Real.log t) ^ 2) ≤
        Real.exp (-(t : ℝ) ^ (p / 4)) := by
  set α : ℝ := p / 4
  have hα : 0 < α := by positivity
  set c' : ℝ := c * α ^ 2
  have hc' : 0 < c' := by positivity
  obtain ⟨t₁, ht₁, hdom⟩ := four_mul_nat_mul_exp_neg_rpow_le hc' (show 0 < p / 2 by positivity)
  refine ⟨max 2 t₁, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htt1 : t₁ ≤ t := (le_max_right _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_gt1 : (1 : ℝ) < (t : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hlog_pos : 0 < Real.log t := Real.log_pos ht_gt1
  have hlog_le : Real.log t ≤ (1 / α) * (t : ℝ) ^ α := log_le_inv_mul_rpow ht_pos hα
  have hlog_sq : (Real.log t) ^ 2 ≤ (1 / α ^ 2) * (t : ℝ) ^ (p / 2) := by
    have hsq : ((t : ℝ) ^ α) ^ 2 = ((t : ℝ) ^ α) ^ ((2 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ 2).symm
    have hexp : α * ((2 : ℕ) : ℝ) = p / 2 := by dsimp [α]; ring
    calc
      (Real.log t) ^ 2 ≤ ((1 / α) * (t : ℝ) ^ α) ^ 2 :=
        sq_le_sq' (by linarith) hlog_le
      _ = (1 / α ^ 2) * ((t : ℝ) ^ α) ^ 2 := by rw [mul_pow, one_div_pow]
      _ = (1 / α ^ 2) * (t : ℝ) ^ (p / 2) := by
        rw [hsq, ← Real.rpow_mul ht_pos.le, hexp]
  have hrate : c' * (t : ℝ) ^ (p / 2) ≤ c * (t : ℝ) ^ p / (Real.log t) ^ 2 := by
    have hlog_sq_pos : 0 < (Real.log t) ^ 2 := sq_pos_of_pos hlog_pos
    rw [le_div_iff₀ hlog_sq_pos]
    calc
      c' * (t : ℝ) ^ (p / 2) * (Real.log t) ^ 2
        ≤ c' * (t : ℝ) ^ (p / 2) * ((1 / α ^ 2) * (t : ℝ) ^ (p / 2)) := by gcongr
      _ = c * ((t : ℝ) ^ (p / 2) * (t : ℝ) ^ (p / 2)) := by
        dsimp [c']
        have hα_ne : α ≠ 0 := hα.ne'
        field_simp
      _ = c * (t : ℝ) ^ p := by
        rw [← Real.rpow_add ht_pos, show p / 2 + p / 2 = p by ring]
  have hdom_t := hdom t htt1
  have hexp_le : Real.exp (-c * (t : ℝ) ^ p / (Real.log t) ^ 2) ≤
      Real.exp (-c' * (t : ℝ) ^ (p / 2)) := by
    rw [Real.exp_le_exp]
    have hneg : -c * (t : ℝ) ^ p / (Real.log t) ^ 2 =
        -(c * (t : ℝ) ^ p / (Real.log t) ^ 2) := by ring
    linarith
  calc
    2 * (t : ℝ) * Real.exp (-c * (t : ℝ) ^ p / (Real.log t) ^ 2)
      ≤ 4 * (t : ℝ) * Real.exp (-c' * (t : ℝ) ^ (p / 2)) := by
        have h24 : 2 * (t : ℝ) ≤ 4 * (t : ℝ) := by linarith
        gcongr
    _ ≤ Real.exp (-(t : ℝ) ^ ((p / 2) / 2)) := hdom_t
    _ = Real.exp (-(t : ℝ) ^ (p / 4)) := by ring_nf

end Asymptotics

end Papers.arxiv_2404_02266
