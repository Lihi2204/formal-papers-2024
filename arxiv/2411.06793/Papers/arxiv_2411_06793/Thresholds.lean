module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijian Lu, Xin Weng, Li Xiao, "Service
   Deployment in the On-Demand Economy: Employees, Contractors, or Both?", arXiv:2411.06793,
   https://arxiv.org/abs/2411.06793. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06793/README.md.
-/

public import Papers.arxiv_2411_06793.UniformAux

/-!
# Cost and Capacity Thresholds (`barLo`, `barK`, `barCs`, `barCo`)

Formalizes the threshold parameters of Equation `eq-barK-barLo` (Section 3, line 451–458 of
`main.tex`) and proves existence/uniqueness, strict monotonicity,
and asymptotic limits.

## Main declarations

- `barLo_ratio_strictMono`, `existsUnique_barLo_root`: strict monotonicity of `L ↦ L^3 / (1 + L)`
  and existence/uniqueness of the root `barLo`.
- `barLo`, `barLo_pos`, `barLo_eq`, `barLo_unique`, `barLo_le_iff`, `barLo_lt_iff`,
  `barLo_strictAnti_K`, `barLo_tendsto_zero_atTop`, `barLo_tendsto_atTop_nhdsGT_zero`: full API
  for the equilibrium full-coverage queue length threshold.
- `barK`, `barK_pos`, `barK_strictAnti_V`: contractor supply pool threshold separating partial
  and full coverage in System O.
- `barCs`, `barCs_pos`, `barCs_strictMono_w_s`, `barCo`, `barCo_pos`, `barCo_lt_of_barK_le`,
  `barCo_strictAnti_K`, `barCo_tendsto_zero_atTop`: per-service cost thresholds.

## Source correspondence

- Equation `eq-barK-barLo` and Endnote 4 (`main.tex` lines 447–459) of `arXiv:2411.06793`.

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

/-- Strict monotonicity of `L ↦ L ^ 3 / (1 + L)` on `[0, ∞)`. -/
theorem barLo_ratio_strictMono : StrictMonoOn (fun L : ℝ ↦ L ^ 3 / (1 + L)) (Ici 0) := by
  intro x hx y hy hxy
  rw [div_lt_div_iff₀ (by linarith [mem_Ici.mp hx]) (by linarith [mem_Ici.mp hy]), ← sub_pos,
    show y ^ 3 * (1 + x) - x ^ 3 * (1 + y) =
      (y - x) * (y ^ 2 + x * y + x ^ 2 + x * y * (x + y)) from by ring]
  have hx0 : 0 ≤ x := mem_Ici.mp hx; have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  exact mul_pos (sub_pos.mpr hxy) (by positivity)

/-- For every `c > 0`, there is a unique `L > 0` satisfying `L ^ 3 / (1 + L) = c`. -/
theorem existsUnique_barLo_root {c : ℝ} (hc : 0 < c) : ∃! L : ℝ, 0 < L ∧ L ^ 3 / (1 + L) = c := by
  let M : ℝ := max 1 (2 * c) + 1
  have hM1 : 1 < M := by dsimp [M]; linarith [le_max_left (1 : ℝ) (2 * c)]
  have hcont : ContinuousOn (fun L : ℝ ↦ L ^ 3 / (1 + L)) (Icc 0 M) :=
    (continuousOn_pow 3).div (continuousOn_const.add continuousOn_id) fun L hL ↦ by linarith [hL.1]
  have hM : c ≤ M ^ 3 / (1 + M) := by
    have hcM : 2 * c < M := by dsimp [M]; linarith [le_max_right (1 : ℝ) (2 * c)]
    rw [le_div_iff₀ (by linarith)]
    calc c * (1 + M) ≤ c * (2 * M) := by nlinarith
      _ ≤ M * M := by nlinarith
      _ ≤ M ^ 3 := by nlinarith [sq_nonneg M]
  obtain ⟨L, hLI, hLeq⟩ := intermediate_value_Icc (by linarith) hcont ⟨by norm_num; exact hc.le, hM⟩
  have hLpos : 0 < L := by
    rcases eq_or_lt_of_le hLI.1 with h0' | hpos
    · rw [← h0'] at hLeq; norm_num at hLeq; linarith
    · exact hpos
  exact ⟨L, ⟨hLpos, hLeq⟩, fun L' ⟨hL'pos, hL'eq⟩ ↦
    barLo_ratio_strictMono.injOn hL'pos.le hLpos.le (hL'eq.trans hLeq.symm)⟩

/-- Unique positive threshold `barLo` solving `L ^ 3 / (1 + L) = 2 * Λ ^ 2 / (K * μ_o ^ 2)`. -/
def barLo (Λ K μ_o : ℝ) : ℝ :=
  if h : 0 < Λ ∧ 0 < K ∧ 0 < μ_o then
    Classical.choose (existsUnique_barLo_root (div_pos (mul_pos two_pos (sq_pos_of_pos h.1))
      (mul_pos h.2.1 (sq_pos_of_pos h.2.2)))).exists
  else 0

private lemma barLo_spec {Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < barLo Λ K μ_o ∧ (barLo Λ K μ_o) ^ 3 / (1 + barLo Λ K μ_o) = 2 * Λ ^ 2 / (K * μ_o ^ 2) := by
  have hc : 0 < 2 * Λ ^ 2 / (K * μ_o ^ 2) := by positivity
  simp only [barLo, hΛ, hK, hμ, and_self, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_barLo_root hc).exists

/-- `barLo` is strictly positive when `Λ, K, μ_o > 0`. -/
theorem barLo_pos {Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) : 0 < barLo Λ K μ_o :=
  (barLo_spec hΛ hK hμ).1
/-- Defining equation `(barLo Λ K μ_o) ^ 3 / (1 + barLo Λ K μ_o) = 2 * Λ ^ 2 / (K * μ_o ^ 2)`. -/
theorem barLo_eq {Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    (barLo Λ K μ_o) ^ 3 / (1 + barLo Λ K μ_o) = 2 * Λ ^ 2 / (K * μ_o ^ 2) :=
  (barLo_spec hΛ hK hμ).2
/-- Uniqueness characterization of `barLo`. -/
theorem barLo_unique {Λ K μ_o L : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hL : 0 < L) (heq : L ^ 3 / (1 + L) = 2 * Λ ^ 2 / (K * μ_o ^ 2)) : L = barLo Λ K μ_o :=
  barLo_ratio_strictMono.injOn hL.le (barLo_pos hΛ hK hμ).le (heq.trans (barLo_eq hΛ hK hμ).symm)
/-- Equivalence `L ^ 3 / (1 + L) ≤ 2 * Λ ^ 2 / (K * μ_o ^ 2) ↔ L ≤ barLo Λ K μ_o` for `0 ≤ L`. -/
theorem barLo_le_iff {Λ K μ_o L : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) (hL : 0 ≤ L) :
    L ^ 3 / (1 + L) ≤ 2 * Λ ^ 2 / (K * μ_o ^ 2) ↔ L ≤ barLo Λ K μ_o := by
  rw [← barLo_eq hΛ hK hμ]; exact barLo_ratio_strictMono.le_iff_le hL (barLo_pos hΛ hK hμ).le
/-- Strict inequality characterization for `barLo`. -/
theorem barLo_lt_iff {Λ K μ_o L : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) (hL : 0 ≤ L) :
    L ^ 3 / (1 + L) < 2 * Λ ^ 2 / (K * μ_o ^ 2) ↔ L < barLo Λ K μ_o := by
  rw [← barLo_eq hΛ hK hμ]; exact barLo_ratio_strictMono.lt_iff_lt hL (barLo_pos hΛ hK hμ).le

/-- `barLo` is strictly decreasing in the contractor pool `K`. -/
theorem barLo_strictAnti_K {Λ μ_o K₁ K₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK₁ : 0 < K₁) (hK : K₁ < K₂) : barLo Λ K₂ μ_o < barLo Λ K₁ μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans hK
  rw [← barLo_lt_iff hΛ hK₁ hμ (barLo_pos hΛ hK₂ hμ).le, barLo_eq hΛ hK₂ hμ]
  exact div_lt_div_of_pos_left (mul_pos two_pos (sq_pos_of_pos hΛ))
    (mul_pos hK₁ (sq_pos_of_pos hμ)) (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hμ))

/-- `barLo Λ K μ_o` tends to `0` as `K → ∞`. -/
theorem barLo_tendsto_zero_atTop {Λ μ_o : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ barLo Λ K μ_o) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let δ := min ε 1; have hδ : 0 < δ := lt_min hε zero_lt_one
  refine ⟨2 * Λ ^ 2 * (1 + δ) / (μ_o ^ 2 * δ ^ 3) + 1, fun K hK ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hlt : barLo Λ K μ_o < δ := by
    by_contra hle; have h1 := (barLo_le_iff hΛ hK_pos hμ hδ.le).mpr (not_lt.mp hle)
    rw [div_le_div_iff₀ (by linarith) (mul_pos hK_pos (sq_pos_of_pos hμ))] at h1
    have hmul := mul_lt_mul_of_pos_right (by linarith : 2 * Λ ^ 2 * (1 + δ) / (μ_o ^ 2 * δ ^ 3) < K)
      (mul_pos (sq_pos_of_pos hμ) (pow_pos hδ 3))
    rw [show 2 * Λ ^ 2 * (1 + δ) / (μ_o ^ 2 * δ ^ 3) * (μ_o ^ 2 * δ ^ 3) =
      2 * Λ ^ 2 * (1 + δ) from by field_simp] at hmul
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (barLo_pos hΛ hK_pos hμ)]
  exact lt_of_lt_of_le hlt (min_le_left ε 1)

/-- `barLo Λ K μ_o` tends to `∞` as `K → 0⁺`. -/
theorem barLo_tendsto_atTop_nhdsGT_zero {Λ μ_o : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ barLo Λ K μ_o) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]; intro b; let B := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  let K₀ := 2 * Λ ^ 2 * (1 + B) / (μ_o ^ 2 * B ^ 3)
  filter_upwards [Ioo_mem_nhdsGT (by dsimp [K₀]; positivity : 0 < K₀)] with K hK
  refine le_trans (le_max_left b 1) (le_of_lt ?_)
  rw [← barLo_lt_iff hΛ hK.1 hμ hB.le,
    div_lt_div_iff₀ (by linarith) (mul_pos hK.1 (sq_pos_of_pos hμ))]
  have hmul := mul_lt_mul_of_pos_right hK.2 (mul_pos (sq_pos_of_pos hμ) (pow_pos hB 3))
  rw [show K₀ * (μ_o ^ 2 * B ^ 3) = 2 * Λ ^ 2 * (1 + B) from by dsimp [K₀]; field_simp] at hmul
  linarith

/-- Supply pool threshold `barK` separating partial and full market coverage in System O. -/
def barK (V Λ μ_o : ℝ) : ℝ :=
  2 * Λ ^ 2 * Real.sqrt (V * Λ + 1) / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 3)
/-- Unfolding lemma for `barK`. -/
theorem barK_def (V Λ μ_o : ℝ) :
    barK V Λ μ_o =
      2 * Λ ^ 2 * Real.sqrt (V * Λ + 1) / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 3) := rfl

/-- When `0 < V` and `0 < Λ`, `1 < Real.sqrt (V * Λ + 1)`. -/
theorem one_lt_sqrt_mul_add_one {V Λ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) :
    1 < Real.sqrt (V * Λ + 1) :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (V * Λ + 1) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)

/-- `barK` is strictly positive when `V, Λ, μ_o > 0`. -/
theorem barK_pos {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) : 0 < barK V Λ μ_o := by
  have hsq := one_lt_sqrt_mul_add_one hV hΛ; rw [barK_def]
  exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hΛ)) (by linarith))
    (mul_pos (sq_pos_of_pos hμ) (pow_pos (sub_pos.mpr hsq) 3))

/-- `barK` is strictly decreasing in the service valuation `V`. -/
theorem barK_strictAnti_V {Λ μ_o V₁ V₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hV₁ : 0 < V₁) (hV : V₁ < V₂) : barK V₂ Λ μ_o < barK V₁ Λ μ_o := by
  let x₁ := Real.sqrt (V₁ * Λ + 1); let x₂ := Real.sqrt (V₂ * Λ + 1)
  have hx₁ := one_lt_sqrt_mul_add_one hV₁ hΛ
  have hx₁₂ : x₁ < x₂ := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hd₁ : 0 < x₁ - 1 := sub_pos.mpr hx₁; have hd₂ : 0 < x₂ - 1 := sub_pos.mpr (hx₁.trans hx₁₂)
  have hfrac : x₂ / (x₂ - 1) ^ 3 < x₁ / (x₁ - 1) ^ 3 := by
    have hdec : ∀ x : ℝ, x - 1 ≠ 0 → x / (x - 1) ^ 3 = (x - 1)⁻¹ ^ 2 + (x - 1)⁻¹ ^ 3 :=
      fun x hx ↦ by field_simp; ring
    rw [hdec x₁ hd₁.ne', hdec x₂ hd₂.ne']
    have hinv : (x₂ - 1)⁻¹ < (x₁ - 1)⁻¹ := (inv_lt_inv₀ hd₂ hd₁).mpr (sub_lt_sub_right hx₁₂ 1)
    exact add_lt_add (sq_lt_sq' (by linarith [inv_pos.mpr hd₂]) hinv)
      (pow_lt_pow_left₀ hinv (inv_pos.mpr hd₂).le (by norm_num))
  have hrw : ∀ x : ℝ, 2 * Λ ^ 2 * x / (μ_o ^ 2 * (x - 1) ^ 3) =
      (2 * Λ ^ 2 / μ_o ^ 2) * (x / (x - 1) ^ 3) := fun x ↦ by field_simp
  rw [barK_def, barK_def, hrw x₁, hrw x₂]
  exact mul_lt_mul_of_pos_left hfrac
    (div_pos (mul_pos two_pos (sq_pos_of_pos hΛ)) (sq_pos_of_pos hμ))

/-- Per-customer cost threshold `barCs` for operating System S. -/
def barCs (Λ w_s μ_s : ℝ) : ℝ := w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s))
/-- Unfolding lemma for `barCs`. -/
theorem barCs_def (Λ w_s μ_s : ℝ) :
    barCs Λ w_s μ_s = w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)) := rfl

/-- `barCs` is strictly positive when `Λ, w_s, μ_s > 0`. -/
theorem barCs_pos {Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) :
    0 < barCs Λ w_s μ_s := by
  rw [barCs_def]; exact add_pos (div_pos hw hμ)
    (mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hw (mul_pos hΛ hμ))))

/-- `barCs` is strictly increasing in the employee hourly wage `w_s`. -/
theorem barCs_strictMono_w_s {Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 ≤ w₁) (hw : w₁ < w₂) : barCs Λ w₁ μ_s < barCs Λ w₂ μ_s := by
  rw [barCs_def, barCs_def]
  exact add_lt_add ((div_lt_div_iff_of_pos_right hμ).mpr hw) (mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (div_nonneg hw₁ (mul_pos hΛ hμ).le)
      ((div_lt_div_iff_of_pos_right (mul_pos hΛ hμ)).mpr hw)) two_pos)

/-- Per-customer cost threshold `barCo` for System O at full market coverage. -/
def barCo (Λ K μ_o : ℝ) : ℝ := barLo Λ K μ_o * (3 + barLo Λ K μ_o) / (2 * Λ)
/-- Unfolding lemma for `barCo`. -/
theorem barCo_def (Λ K μ_o : ℝ) :
    barCo Λ K μ_o = barLo Λ K μ_o * (3 + barLo Λ K μ_o) / (2 * Λ) := rfl

/-- `barCo` is strictly positive when `Λ, K, μ_o > 0`. -/
theorem barCo_pos {Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) : 0 < barCo Λ K μ_o := by
  have hL := barLo_pos hΛ hK hμ; rw [barCo_def]
  exact div_pos (mul_pos hL (by linarith)) (mul_pos two_pos hΛ)

/-- When `barK V Λ μ_o ≤ K`, the per-service cost `barCo Λ K μ_o` is strictly less than `V`. -/
theorem barCo_lt_of_barK_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK : barK V Λ μ_o ≤ K) : barCo Λ K μ_o < V := by
  have hKpos : 0 < K := lt_of_lt_of_le (barK_pos hV hΛ hμ) hK
  let s := Real.sqrt (V * Λ + 1) - 1
  have hs_pos : 0 < s := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hs_sq : (s + 1) ^ 2 = V * Λ + 1 := by
    rw [show s + 1 = Real.sqrt (V * Λ + 1) from by dsimp [s]; ring, Real.sq_sqrt (by nlinarith)]
  have hL_le : barLo Λ K μ_o ≤ s := by
    have hKeq : barK V Λ μ_o = 2 * Λ ^ 2 * (1 + s) / (μ_o ^ 2 * s ^ 3) := by
      rw [barK_def, show Real.sqrt (V * Λ + 1) - 1 = s from rfl,
        show Real.sqrt (V * Λ + 1) = 1 + s from by dsimp [s]; ring]
    have hbarL : (barLo Λ K μ_o) ^ 3 / (1 + barLo Λ K μ_o) ≤ s ^ 3 / (1 + s) := by
      rw [barLo_eq hΛ hKpos hμ, div_le_div_iff₀ (mul_pos hKpos (sq_pos_of_pos hμ)) (by linarith)]
      rw [hKeq] at hK
      have hmul := mul_le_mul_of_nonneg_right hK (mul_pos (sq_pos_of_pos hμ) (pow_pos hs_pos 3)).le
      rw [show 2 * Λ ^ 2 * (1 + s) / (μ_o ^ 2 * s ^ 3) * (μ_o ^ 2 * s ^ 3) =
        2 * Λ ^ 2 * (1 + s) from by field_simp] at hmul; nlinarith
    exact (barLo_ratio_strictMono.le_iff_le (barLo_pos hΛ hKpos hμ).le hs_pos.le).mp hbarL
  have hLpos := barLo_pos hΛ hKpos hμ
  rw [barCo_def, div_lt_iff₀ (mul_pos two_pos hΛ)]; nlinarith

/-- `barCo` is strictly decreasing in the contractor pool `K`. -/
theorem barCo_strictAnti_K {Λ μ_o K₁ K₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK₁ : 0 < K₁) (hK : K₁ < K₂) : barCo Λ K₂ μ_o < barCo Λ K₁ μ_o := by
  have hL := barLo_strictAnti_K hΛ hμ hK₁ hK
  have hL₂ := barLo_pos hΛ (hK₁.trans hK) hμ
  rw [barCo_def, barCo_def, div_lt_div_iff_of_pos_right (mul_pos two_pos hΛ)]; nlinarith

/-- `barCo Λ K μ_o` tends to `0` as `K → ∞`. -/
theorem barCo_tendsto_zero_atTop {Λ μ_o : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ barCo Λ K μ_o) atTop (nhds 0) := by
  have hL := barLo_tendsto_zero_atTop hΛ hμ
  have hz : (0 : ℝ) = 0 * (3 + 0) / (2 * Λ) := by ring
  simpa only [barCo_def] using
    (hz ▸ ((hL.mul (tendsto_const_nhds.add hL))).div_const (2 * Λ) :
      Tendsto (fun K ↦ barLo Λ K μ_o * (3 + barLo Λ K μ_o) / (2 * Λ)) atTop (nhds 0))

end Papers.arxiv_2411_06793
