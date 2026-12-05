module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.RokhlinNoninvertible
public import Papers.arxiv_2401_00567.LrDivergence

/-!
# Optimal Weighted Rates and Absence of $L^1$ Coboundary Rates (`arXiv:2401.00567`, §4)

Formalizes the Section 4 Appendix by Guy Cohen showing that for any weight sequence $b_n \to \infty$
with $b_n / n \downarrow 0$ and any ergodic aperiodic measure-preserving system on a standard Borel
probability space, there exist $0 \le h \in L^1(\mu)$ and a dense $G_\delta$ subset of $L^1(\mu)$
with $\limsup_{n \to \infty} (b_n / n) |f(\theta^n x)| = \infty$ a.e., and consequently no universal
convergence rate $\delta_n \to 0$ exists for Cesàro averages of $L^1$-coboundaries.

## Main declarations

- `exists_integrable_weighted_limsup_infinite`: constructs $0 \le h \in L^1(\mu)$ with
  $\limsup_{n \to \infty} (b_n / n) h(\theta^n x) = \infty$ a.e.
- `exists_l1_coboundary_no_rate`: constructs $f \in (I - T)L^1(\mu)$ violating any given
  convergence rate $\delta_n \le \gamma_n$ with $\gamma_n \to 0$ and $n\gamma_n \uparrow \infty$.
- `dense_gdelta_weighted_limsup_infinite`: dense $G_\delta$ subset of $L^1(\mu)$ with
  $\limsup_{n \to \infty} (b_n / n) |f(\theta^n x)| = \infty$ a.e.

## Source correspondence

`arXiv:2401.00567`, Section 4 (Appendix by Guy Cohen):
- `exists_integrable_weighted_limsup_infinite`: `Proposition \ref{guy}`.
- `exists_l1_coboundary_no_rate`: `Corollary \ref{no-rate}`.
- `dense_gdelta_weighted_limsup_infinite`: `Proposition \ref{delB1}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_00567

section GuyCohenRates

private lemma limsup_add_one_const_mul_eq_top {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop = ⊤)
    (hle : ∀ m : ℕ, c * u (m + 1) ≤ v m) :
    Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal (v m)) atTop = ⊤ := by
  refine limsup_eq_top_of_frequently_gt fun M ↦ ?_
  have hfreq : ∃ᶠ n in atTop, (M : ℝ) / c < u n := by
    by_contra! hall
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    have hle_lim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop ≤
        ENNReal.ofReal ((M : ℝ) / c) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        ((eventually_ge_atTop N).mono fun n hn ↦ ENNReal.ofReal_le_ofReal (hN n hn))
    rw [hu] at hle_lim; simp at hle_lim
  refine Filter.frequently_atTop.mpr fun K ↦ ?_
  obtain ⟨n, hnK, hnu⟩ := (Filter.frequently_atTop.mp hfreq) (K + 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨m, by omega, ?_⟩
  rw [ENNReal.coe_lt_ofReal]
  have hcm : (M : ℝ) < c * u (m + 1) := by
    rw [mul_comm]; exact (div_lt_iff₀ hc).mp hnu
  exact hcm.trans_le (hle m)

private lemma exists_guy_cohen_sequence {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b (n + 1))
    (hb_top : Tendsto (fun n ↦ b (n + 1)) atTop atTop)
    (hb_anti : Antitone (fun n ↦ b (n + 1) / (n + 1 : ℝ)))
    (hb_div_zero : Tendsto (fun n ↦ b (n + 1) / (n + 1 : ℝ)) atTop (nhds 0)) :
    ∃ k : ℕ → ℕ, (∀ n, 1 ≤ k n) ∧ Tendsto k atTop atTop ∧
      ∀ M : ℝ, ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico 1 (k n),
        M < ((n + 1 : ℝ) ^ (-2 : ℝ)) * (k n : ℝ) * (b j / (j : ℝ)) := by
  let a : ℕ → ℝ := fun m ↦ (m + 1 : ℝ) / b (m + 1)
  have ha_pos : ∀ m, 0 < a m := fun m ↦ by dsimp [a]; have := hb_pos m; positivity
  have ha_mono : Monotone a := fun m₁ m₂ hm ↦ by
    dsimp only [a]
    calc (m₁ + 1 : ℝ) / b (m₁ + 1)
        = (b (m₁ + 1) / (m₁ + 1 : ℝ))⁻¹ := (inv_div _ _).symm
      _ ≤ (b (m₂ + 1) / (m₂ + 1 : ℝ))⁻¹ :=
          inv_anti₀ (by have := hb_pos m₂; positivity) (hb_anti hm)
      _ = (m₂ + 1 : ℝ) / b (m₂ + 1) := inv_div _ _
  have ha_top : Tendsto a atTop atTop := by
    refine (Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_div_zero
        (Filter.Eventually.of_forall fun m ↦
          div_pos (hb_pos m) (by positivity)))).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, Pi.inv_apply, a]; rw [inv_div]
  have ha_div_zero : Tendsto (fun m : ℕ ↦ a m / (m + 1 : ℝ)) atTop (nhds 0) := by
    refine (tendsto_inv_atTop_zero.comp hb_top).congr fun m ↦ ?_
    dsimp only [a, Function.comp_apply]; field_simp
  have hex_c : ∀ j : ℕ, ∃ m : ℕ, (j + 1 : ℝ) ≤ a m := fun j ↦
    (ha_top.eventually_ge_atTop (j + 1 : ℝ)).exists
  let c : ℕ → ℕ := fun j ↦ Nat.find (hex_c j)
  have hc_spec : ∀ j : ℕ, (j + 1 : ℝ) ≤ a (c j) := fun j ↦ Nat.find_spec (hex_c j)
  have hc_min : ∀ {j m : ℕ}, m < c j → a m < (j + 1 : ℝ) := fun hm ↦
    not_le.mp (Nat.find_min _ hm)
  have hc_ratio : Tendsto (fun j : ℕ ↦ ((c j + 1 : ℝ) / (j + 1 : ℝ))) atTop atTop := by
    have hc_top : Tendsto c atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨J, hJ⟩ := exists_nat_gt (a M)
      refine ⟨J, fun j hj ↦ ?_⟩
      by_contra! hlt
      have : a (c j) ≤ a M := ha_mono hlt.le
      have : (J + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hj 1
      linarith [hc_spec j]
    have hinv_top : Tendsto (fun j : ℕ ↦ (c j + 1 : ℝ) / a (c j)) atTop atTop := by
      refine ((Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ha_div_zero.comp hc_top) (Filter.Eventually.of_forall fun j ↦ by
            dsimp only [Function.comp_apply]
            exact div_pos (ha_pos (c j)) (by positivity))))).congr
        fun j ↦ ?_
      dsimp only [Function.comp_apply, Pi.inv_apply]; rw [inv_div]
    refine tendsto_atTop_mono (fun j ↦ ?_) hinv_top
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hc_spec j)
  have hex_ell : ∀ n : ℕ, ∃ ℓ : ℕ, ((n + 1 : ℝ) ^ (3 : ℝ)) < ((c ℓ + 1 : ℝ) / (ℓ + 1 : ℝ)) :=
    fun n ↦ (hc_ratio.eventually_gt_atTop ((n + 1 : ℝ) ^ (3 : ℝ))).exists
  let ℓ : ℕ → ℕ := fun n ↦ Nat.find (hex_ell n)
  let k : ℕ → ℕ := fun n ↦ c (ℓ n) + 1
  refine ⟨k, fun _ ↦ by dsimp [k]; omega, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ ?_⟩
    have h1 := Nat.find_spec (hex_ell n)
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ (3 : ℝ) := by
      calc (n + 1 : ℝ) = (n + 1 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n + 1 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hℓ1 : (1 : ℝ) ≤ (ℓ n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (ℓ n)]
    have hle_k : (n + 1 : ℝ) ≤ (k n : ℝ) := by
      dsimp only [k]; push_cast; rw [lt_div_iff₀ (by positivity)] at h1; nlinarith
    have : (B : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : B ≤ n + 1)
    exact_mod_cast this.trans hle_k
  · intro M
    filter_upwards
      [(tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_gt_atTop M]
      with n hn j hj
    have hjb := Finset.mem_Ico.mp hj
    have hj_lt_c : j - 1 < c (ℓ n) := by dsimp [k] at hjb; omega
    have ha_lt : a (j - 1) < (ℓ n + 1 : ℝ) := hc_min hj_lt_c
    have hbj_eq : b j / (j : ℝ) = (a (j - 1))⁻¹ := by
      dsimp only [a]
      rw [show (j - 1 : ℕ) + 1 = j by omega, Nat.cast_sub hjb.1, Nat.cast_one]
      have : ((j : ℝ) - 1) + 1 = (j : ℝ) := by ring
      rw [this, inv_div]
    have h1 := Nat.find_spec (hex_ell n)
    have hkn_eq : (k n : ℝ) = (c (ℓ n) + 1 : ℝ) := by dsimp [k]; push_cast; rfl
    have hprod_gt : ((n + 1 : ℝ) ^ (3 : ℝ)) < (k n : ℝ) * (b j / (j : ℝ)) := by
      rw [hbj_eq, hkn_eq, ← div_eq_mul_inv]
      exact h1.trans (div_lt_div_of_pos_left (by positivity) (ha_pos _) ha_lt)
    have hn_eq : ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((n + 1 : ℝ) ^ (3 : ℝ)) = (n + 1 : ℝ) := by
      rw [← Real.rpow_add (by positivity), show (-2 : ℝ) + 3 = 1 by norm_num, Real.rpow_one]
    calc M < (n + 1 : ℝ) := hn
      _ = ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((n + 1 : ℝ) ^ (3 : ℝ)) := hn_eq.symm
      _ ≤ ((n + 1 : ℝ) ^ (-2 : ℝ)) * ((k n : ℝ) * (b j / (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_gt.le (by positivity)
      _ = ((n + 1 : ℝ) ^ (-2 : ℝ)) * (k n : ℝ) * (b j / (j : ℝ)) := by ring

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)` and any sequence `b_n → ∞` with `b_n / n ↓ 0`, there exists `0 ≤ h ∈ L¹(μ)` such
that `limsup_{n → ∞} (b_n / n) h(θ^n x) = ∞` a.e. -/
theorem exists_integrable_weighted_limsup_infinite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b (n + 1))
    (hb_top : Tendsto (fun n ↦ b (n + 1)) atTop atTop)
    (hb_anti : Antitone (fun n ↦ b (n + 1) / (n + 1 : ℝ))) :
    ∃ h : X → ℝ,
      (∀ x, 0 ≤ h x) ∧
      Integrable h μ ∧
      ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x))) atTop = ⊤ := by
  by_cases h0 : Tendsto (fun n ↦ b (n + 1) / (n + 1 : ℝ)) atTop (nhds 0)
  · obtain ⟨k, hk, hk_top, hgrowth⟩ := exists_guy_cohen_sequence hb_pos hb_top hb_anti h0
    obtain ⟨B, hB_meas, _, hB_err, hB_bnds⟩ := rokhlin_tower_sequence hθ hk (by omega : 2 ≤ 2)
    let h : X → ℝ := rokhlinSeries μ B 1
    have hh_nn : ∀ x, 0 ≤ h x := rokhlinSeries_nonneg μ B 1
    refine ⟨h, hh_nn, rokhlinSeries_one_integrable hB_meas (fun n ↦ (hB_bnds n).1), ?_⟩
    let w : ℕ → ℝ := fun j ↦ if j = 0 then 0 else b j / (j : ℝ)
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp only [w]; split_ifs with hj
      · exact le_rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have := hb_pos m; positivity
    have hae_M : ∀ M : ℕ, ∀ᵐ x ∂μ, ∃ j : ℕ, 1 ≤ j ∧ (M : ℝ) < w j * h (θ^[j] x) := fun M ↦ by
      refine rokhlinSeries_ae_gt hθ.toMeasurePreserving hk hk_top (fun n ↦ (hB_bnds n).1)
        (fun n ↦ (hB_bnds n).2) hB_err zero_lt_one EventuallyEq.rfl
        (rokhlinSeries_one_summable_ae hB_meas (fun n ↦ (hB_bnds n).1)) hw_nn ?_
      filter_upwards [hgrowth (M : ℝ)] with n hn j hj
      have hjb := Finset.mem_Ico.mp hj
      have hwj : w j = b j / (j : ℝ) := by simp [w, show j ≠ 0 by omega]
      rw [hwj, inv_one, Real.rpow_one]; exact hn j hj
    rw [← ae_all_iff] at hae_M
    filter_upwards [hae_M] with x hx
    refine limsup_eq_top_of_iSup_eq_top (fun _ ↦ ENNReal.ofReal_lt_top) (eq_top_iff.mpr ?_)
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
    obtain ⟨j, hj1, hjM⟩ := hx M
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hwm : w (m + 1) = b (m + 1) / (m + 1 : ℝ) := by simp [w]
    rw [hwm] at hjM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [ENNReal.toReal_nonneg (a := c)]
    calc c ≤ ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm.le
      _ < ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM
      _ < ENNReal.ofReal (b (m + 1) / (m + 1 : ℝ) * h (θ^[m + 1] x)) :=
          (ENNReal.ofReal_lt_ofReal_iff (hM_pos.trans hjM)).mpr hjM
      _ ≤ ⨆ n : ℕ, ENNReal.ofReal (b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x)) :=
          le_iSup (fun n : ℕ ↦ ENNReal.ofReal (b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x))) m
  · let φ : ℕ → ℝ := fun n ↦ b (n + 1) / (n + 1 : ℝ)
    have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨n, rfl⟩; have := hb_pos n; positivity⟩
    have hc_pos : 0 < ⨅ n, φ n :=
      (le_ciInf fun n ↦ by have := hb_pos n; positivity).lt_of_ne' fun hc0 ↦ by
        have ht := tendsto_atTop_ciInf hb_anti hbdd; rw [hc0] at ht; exact h0 ht
    have hc_le : ∀ n, ⨅ k, φ k ≤ φ n := fun n ↦ ciInf_le hbdd n
    obtain ⟨h, hh_nn, hh_int, hh_lim⟩ := exists_integrable_rpow_limsup_infinite hθ
    refine ⟨h, hh_nn, hh_int, ?_⟩
    filter_upwards [hh_lim (1 / 2) (by norm_num)] with x hx_lim
    refine limsup_add_one_const_mul_eq_top hc_pos hx_lim fun m ↦ ?_
    have hrpow_le : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by norm_num)
    have h1 : (⨅ k, φ k) * (((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * h (θ^[m + 1] x)) ≤
        (⨅ k, φ k) * h (θ^[m + 1] x) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hh_nn _) hrpow_le) hc_pos.le
    have h2 : (⨅ k, φ k) * h (θ^[m + 1] x) ≤ φ m * h (θ^[m + 1] x) :=
      mul_le_mul_of_nonneg_right (hc_le m) (hh_nn _)
    exact h1.trans h2

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)` and any `0 < δ_n ≤ γ_n` with `γ_n → 0` and `n γ_n ↑ ∞`, there exists an
`L¹`-coboundary `f ∈ (I - T)L¹` such that `limsup_{n → ∞} δ_n^{-1} |M_n(T)f| = ∞` a.e. -/
theorem exists_l1_coboundary_no_rate {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {δ γ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ (n + 1))
    (hδ_le : ∀ n, δ (n + 1) ≤ γ (n + 1))
    (hγ_zero : Tendsto (fun n ↦ γ (n + 1)) atTop (nhds 0))
    (hnγ_mono : Monotone (fun n : ℕ ↦ (n + 1 : ℝ) * γ (n + 1)))
    (hnγ_top : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * γ (n + 1)) atTop atTop) :
    ∃ f : X → ℝ, f ∈ coboundarySet θ μ 1 ∧
      ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((δ (n + 1))⁻¹ * |cesaroAvg θ (n + 1) f x|)) atTop = ⊤ := by
  let b : ℕ → ℝ := fun m ↦ (γ m)⁻¹
  have hγ_pos : ∀ n, 0 < γ (n + 1) := fun n ↦ (hδ_pos n).trans_le (hδ_le n)
  have hb_pos : ∀ n, 0 < b (n + 1) := fun n ↦ inv_pos.mpr (hγ_pos n)
  have hb_top : Tendsto (fun n ↦ b (n + 1)) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_zero
        (Filter.Eventually.of_forall hγ_pos))
  have hb_anti : Antitone (fun n ↦ b (n + 1) / (n + 1 : ℝ)) := fun n₁ n₂ hn ↦ by
    dsimp only [b]; rw [div_eq_mul_inv, ← mul_inv, div_eq_mul_inv, ← mul_inv, mul_comm (γ _),
      mul_comm (γ _)]
    exact inv_anti₀ (by have := hγ_pos n₁; positivity) (hnγ_mono hn)
  obtain ⟨h, hh_nn, hh_int, hh_lim⟩ :=
    exists_integrable_weighted_limsup_infinite hθ hb_pos hb_top hb_anti
  let f : X → ℝ := h - koopman θ h
  have hh_mem1 : MemLr μ 1 h := ⟨hh_int.aestronglyMeasurable, hh_int.congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [Real.rpow_one, Real.norm_of_nonneg (hh_nn x)])⟩
  refine ⟨f, ⟨h, hh_mem1, ae_of_all _ fun _ ↦ rfl⟩, ?_⟩
  filter_upwards [hh_lim] with x hx_lim
  refine limsup_eq_top_of_frequently_gt fun M ↦ ?_
  have hb_div_zero : Tendsto (fun n : ℕ ↦ b (n + 1) / (n + 1 : ℝ)) atTop (nhds 0) := by
    refine (Tendsto.inv_tendsto_atTop hnγ_top).congr fun n ↦ ?_
    dsimp only [b, Function.comp_apply, Pi.inv_apply]; rw [mul_inv, div_eq_mul_inv, mul_comm]
  have hhx_zero : Tendsto (fun n ↦ (b (n + 1) / (n + 1 : ℝ)) * h x) atTop (nhds 0) := by
    simpa using hb_div_zero.mul_const (h x)
  obtain ⟨N₀, hN₀⟩ := (hhx_zero.eventually_lt_const zero_lt_one).exists_forall_of_atTop
  have hfreq : ∃ᶠ n in atTop,
      ((M : ℝ) + 1) < b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x) := by
    refine Filter.frequently_atTop.mpr fun K ↦ ?_
    by_contra! hall
    have hle_lim : Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x))) atTop ≤
          ENNReal.ofReal ((M : ℝ) + 1) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        ((eventually_ge_atTop K).mono fun n hn ↦ ENNReal.ofReal_le_ofReal (hall n hn))
    rw [hx_lim] at hle_lim; simp at hle_lim
  refine (hfreq.and_eventually (eventually_ge_atTop N₀)).mono fun n ⟨hgt, hn0⟩ ↦ ?_
  rw [ENNReal.coe_lt_ofReal]
  have htel := nsmul_cesaroAvg_sub_koopman θ (n + 1) h x
  simp only [Nat.succ_ne_zero, ↓reduceIte, smul_eq_mul, koopman_cesaroAvg,
    koopman_iterate_apply] at htel
  have hces : cesaroAvg θ (n + 1) f x =
      ((n + 1 : ℝ)⁻¹) * (h x - h (θ^[n + 1] x)) := by
    rw [show cesaroAvg θ (n + 1) f x =
      cesaroAvg θ (n + 1) h x - cesaroAvg θ (n + 1) (koopman θ h) x from
      cesaroAvg_sub θ (n + 1) h (koopman θ h) x]
    have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at htel ⊢
    calc cesaroAvg θ (n + 1) h x - cesaroAvg θ (n + 1) (koopman θ h) x
        = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) *
            (cesaroAvg θ (n + 1) h x - cesaroAvg θ (n + 1) (koopman θ h) x)) := by field_simp
      _ = ((n : ℝ) + 1)⁻¹ * (h x - h (θ^[n + 1] x)) := by rw [htel]
  have hinv_le : b (n + 1) ≤ (δ (n + 1))⁻¹ := inv_anti₀ (hδ_pos n) (hδ_le n)
  have hb_div_pos : 0 < b (n + 1) / (n + 1 : ℝ) := div_pos (hb_pos n) (by positivity)
  have hdiff_nn : 0 ≤ h (θ^[n + 1] x) - h x := by
    have hlt_mul : b (n + 1) / (n + 1 : ℝ) * h x <
        b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x) := by
      have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [NNReal.coe_nonneg M]
      linarith [hN₀ n hn0]
    linarith [lt_of_mul_lt_mul_left hlt_mul hb_div_pos.le]
  have htri : b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x) -
      b (n + 1) / (n + 1 : ℝ) * h x ≤
        (δ (n + 1))⁻¹ * |cesaroAvg θ (n + 1) f x| := by
    rw [hces, abs_mul, abs_of_nonneg (by positivity)]
    have habs : h (θ^[n + 1] x) - h x ≤ |h x - h (θ^[n + 1] x)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    calc b (n + 1) / (n + 1 : ℝ) * h (θ^[n + 1] x) - b (n + 1) / (n + 1 : ℝ) * h x
        = b (n + 1) * ((n + 1 : ℝ)⁻¹ * (h (θ^[n + 1] x) - h x)) := by ring
      _ ≤ (δ (n + 1))⁻¹ * ((n + 1 : ℝ)⁻¹ * |h x - h (θ^[n + 1] x)|) :=
          mul_le_mul hinv_le (mul_le_mul_of_nonneg_left habs (by positivity))
            (mul_nonneg (by positivity) hdiff_nn) (inv_nonneg.mpr (hδ_pos n).le)
  linarith [hN₀ n hn0]

/-- For an ergodic aperiodic measure-preserving transformation `θ` on a standard Borel probability
space `(X, μ)` and any sequence `b_n → ∞` with `b_n / n ↓ 0`, the set of `f ∈ L¹(X, μ)` with
`limsup_{n → ∞} (b_n / n) |f(θ^n x)| = ∞` a.e. contains a dense `G_δ` subset of `L¹(X, μ)`. -/
theorem dense_gdelta_weighted_limsup_infinite {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {θ : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hθ : Ergodic θ μ) [hθ_aper : MeasureTheory.IsAperiodic θ μ]
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b (n + 1))
    (hb_top : Tendsto (fun n ↦ b (n + 1)) atTop atTop)
    (hb_anti : Antitone (fun n ↦ b (n + 1) / (n + 1 : ℝ))) :
    ∃ ℱ : Set (Lp ℝ 1 μ), IsGδ ℱ ∧ Dense ℱ ∧
      ∀ f ∈ ℱ, ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal (b (n + 1) / (n + 1 : ℝ) * |(f : X → ℝ) (θ^[n + 1] x)|)) atTop = ⊤ := by
  by_cases h0 : Tendsto (fun n ↦ b (n + 1) / (n + 1 : ℝ)) atTop (nhds 0)
  · let w : ℕ → ℝ := fun j ↦ if j = 0 then 0 else b j / (j : ℝ)
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp only [w]; split_ifs with hj
      · exact le_rfl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have := hb_pos m; positivity
    let T := lpWeightedKoopman hθ.toMeasurePreserving 1 w
    have hT_large : ∀ {ε : ℝ≥0∞}, 0 < ε → ∀ {K : ℝ}, 0 < K →
        ∃ h : Lp ℝ 1 μ, ‖h‖ ≤ 1 ∧ 1 - ε < μ {x | ∃ n ≥ 1, K < ‖(T n h : X → ℝ) x‖} := by
      intro ε hε K _
      obtain ⟨k, hk, hk_top, hgrowth⟩ := exists_guy_cohen_sequence hb_pos hb_top hb_anti h0
      obtain ⟨B, hB_meas, _, hB_err, hB_bnds⟩ := rokhlin_tower_sequence hθ hk (by omega : 2 ≤ 2)
      obtain ⟨H, hH_norm, hH_ae, hH_summ⟩ :=
        rokhlinSeries_lp_element ENNReal.one_ne_top hB_meas (fun n ↦ (hB_bnds n).1)
      rw [ENNReal.toReal_one] at hH_ae hH_summ
      let H' : Lp ℝ 1 μ := (2 : ℝ)⁻¹ • H
      refine ⟨H', by dsimp [H']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith, ?_⟩
      have hae_hit : ∀ᵐ x ∂μ,
          ∃ j : ℕ, 1 ≤ j ∧ 2 * K < w j * rokhlinSeries μ B 1 (θ^[j] x) := by
        refine rokhlinSeries_ae_gt hθ.toMeasurePreserving hk hk_top (fun n ↦ (hB_bnds n).1)
          (fun n ↦ (hB_bnds n).2) hB_err zero_lt_one EventuallyEq.rfl hH_summ hw_nn ?_
        filter_upwards [hgrowth (2 * K)] with n hn j hj
        have hjb := Finset.mem_Ico.mp hj
        have hwj : w j = b j / (j : ℝ) := by simp [w, show j ≠ 0 by omega]
        rw [hwj, inv_one, Real.rpow_one]
        exact hn j hj
      have hae_H' : ∀ n, ∀ᵐ x ∂μ, (T n H' : X → ℝ) x =
          (2 : ℝ)⁻¹ * (w n * rokhlinSeries μ B 1 (θ^[n] x)) := by
        intro n
        filter_upwards [lpWeightedKoopman_coeFn hθ.toMeasurePreserving 1 w n H',
          (hθ.iterate n).quasiMeasurePreserving.ae (Lp.coeFn_smul (2 : ℝ)⁻¹ H),
          (hθ.iterate n).quasiMeasurePreserving.ae hH_ae] with x h1 h2 h3
        dsimp only [H'] at h1 ⊢; rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; ring
      rw [← ae_all_iff] at hae_H'
      have hfull : μ {x | ∃ n ≥ 1, K < ‖(T n H' : X → ℝ) x‖} = 1 := by
        conv_rhs => rw [← measure_univ (μ := μ)]
        refine measure_congr (eventuallyEqSet_univ.mpr ?_)
        filter_upwards [hae_hit, hae_H'] with x ⟨j, hj1, hjK⟩ hxT
        refine ⟨j, hj1, ?_⟩
        rw [hxT j, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (hw_nn j) (rokhlinSeries_nonneg μ B 1 (θ^[j] x))))]
        linarith
      rw [hfull]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
    obtain ⟨ℱ, hℱ_gd, hℱ_dense, hℱ_sup⟩ := delJunco_rosenblatt_dense_gdelta T
      (lpWeightedKoopman_continuous_in_measure hθ.toMeasurePreserving ENNReal.one_ne_top w) hT_large
    refine ⟨ℱ, hℱ_gd, hℱ_dense, fun f hf ↦ ?_⟩
    have hae_T : ∀ n, ∀ᵐ x ∂μ, (T n f : X → ℝ) x = w n * (f : X → ℝ) (θ^[n] x) :=
      fun n ↦ lpWeightedKoopman_coeFn hθ.toMeasurePreserving 1 w n f
    rw [← ae_all_iff] at hae_T
    filter_upwards [hℱ_sup f hf, hae_T] with x hx_sup hx_T
    refine limsup_eq_top_of_iSup_eq_top (fun _ ↦ ENNReal.ofReal_lt_top) (eq_top_iff.mpr ?_)
    rw [← hx_sup]
    refine iSup_le fun n ↦ iSup_le fun hn1 ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hwm : w (m + 1) = b (m + 1) / (m + 1 : ℝ) := by simp [w]
    refine le_iSup_of_le m (le_of_eq ?_)
    rw [hx_T (m + 1), hwm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by have := hb_pos m; positivity)]
  · let φ : ℕ → ℝ := fun n ↦ b (n + 1) / (n + 1 : ℝ)
    have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨n, rfl⟩; have := hb_pos n; positivity⟩
    have hc_pos : 0 < ⨅ n, φ n :=
      (le_ciInf fun n ↦ by have := hb_pos n; positivity).lt_of_ne' fun hc0 ↦ by
        have ht := tendsto_atTop_ciInf hb_anti hbdd; rw [hc0] at ht; exact h0 ht
    have hc_le : ∀ n, ⨅ k, φ k ≤ φ n := fun n ↦ ciInf_le hbdd n
    obtain ⟨ℱ, hℱ_gd, hℱ_dense, hℱ_lim⟩ :=
      dense_gdelta_rpow_limsup_infinite hθ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (p := 1)
        (by rw [one_div, inv_inv, ENNReal.ofReal_ofNat]; norm_num)
    refine ⟨ℱ, hℱ_gd, hℱ_dense, fun f hf ↦ ?_⟩
    filter_upwards [hℱ_lim f hf] with x hx_lim
    refine limsup_add_one_const_mul_eq_top hc_pos hx_lim fun m ↦ ?_
    have hrpow_le : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by norm_num)
    have h1 : (⨅ k, φ k) * (((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * |(f : X → ℝ) (θ^[m + 1] x)|) ≤
        (⨅ k, φ k) * |(f : X → ℝ) (θ^[m + 1] x)| :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hrpow_le) hc_pos.le
    have h2 : (⨅ k, φ k) * |(f : X → ℝ) (θ^[m + 1] x)| ≤ φ m * |(f : X → ℝ) (θ^[m + 1] x)| :=
      mul_le_mul_of_nonneg_right (hc_le m) (abs_nonneg _)
    exact h1.trans h2

end GuyCohenRates

end Papers.arxiv_2401_00567
