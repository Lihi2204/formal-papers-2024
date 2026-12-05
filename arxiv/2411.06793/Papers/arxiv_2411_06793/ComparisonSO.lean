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

public import Papers.arxiv_2411_06793.SystemOWelfare

/-!
# Standard vs. On-Demand Comparison: Profit Ratio, Welfare Thresholds, and Coordination

Formalizes Section 3.3 of Lu, Weng, and Xiao (*Service Deployment in the On-Demand Economy:
Employees, Contractors, or Both?*, `arXiv:2411.06793`) under standard Lean axioms: platform
profit ratio `R(w_s, K) = π^S / π^O`, tight bounds, switching thresholds (`K_F`, `\underline{K}_C`,
`\overline{K}_C`, `K_S`, `\underline{K}_L`, `\overline{K}_L`), wage monotonicity and
quasiconcavity/quasiconvexity, and incentive coordination (`thm-compare-SO`, `main.tex:614-618`,
`638`, `1386-1402`; `thm-compare-LW-CS`, `main.tex:646-648`, `1425-1476`; `cor-joint-compare`,
`main.tex:662-664`, `1482-1488`). Upper bound `R ≤ V / (V - barCo)` requires `barCo < V`; labor
threshold quasiconcavity/quasiconvexity holds on `w_s ∈ (0, 1]`, and exact-model comparisons hold
under `μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ`.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

private lemma optProfitOQuad_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ_o : 0 < μ_o) : 0 < optProfitOQuad V Λ K μ_o :=
  optProfitOQuad_eq hV hΛ hK hμ_o ▸ optProfitOFormula_pos hV hΛ hK hμ_o
private lemma optProfitOQuad_strictMonoOn {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_o : 0 < μ_o) : StrictMonoOn (fun K' ↦ optProfitOQuad V Λ K' μ_o) (Ioi 0) :=
  fun _ h1 _ _ h12 ↦ optProfitOQuad_strictMono_K hV hΛ hμ_o h1 h12
private lemma optSWOQuad_strictMonoOn {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_o : 0 < μ_o) : StrictMonoOn (fun K' ↦ optSWOQuad V Λ K' μ_o) (Ioi 0) :=
  fun _ h1 _ _ h12 ↦ optSWOQuad_strictMono_K hV hΛ hμ_o h1 h12
private lemma pool_pos {Λ μ_o L : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) (hL : 0 < L) :
    0 < 2 * Λ ^ 2 * (1 + L) / (μ_o ^ 2 * L ^ 3) :=
  div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hΛ)) (by linarith))
    (mul_pos (sq_pos_of_pos hμ) (pow_pos hL 3))
private lemma pool_at_sqrt (V Λ μ_o : ℝ) :
    2 * Λ ^ 2 * (1 + (Real.sqrt (V * Λ + 1) - 1)) /
      (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 3) = barK V Λ μ_o := by
  rw [barK_def, show 1 + (Real.sqrt (V * Λ + 1) - 1) = Real.sqrt (V * Λ + 1) by ring]
private lemma barK_eq_div_pow4 {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) :
    barK V Λ μ_o = 2 * Λ ^ 2 * Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) /
      (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4) := by
  have hs := (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)).ne'
  rw [barK_def]; generalize Real.sqrt (V * Λ + 1) - 1 = d at hs ⊢; field_simp
private lemma pool_strictAnti {Λ μ_o L₁ L₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) (hL₁ : 0 < L₁)
    (hL : L₁ < L₂) :
    2 * Λ ^ 2 * (1 + L₂) / (μ_o ^ 2 * L₂ ^ 3) < 2 * Λ ^ 2 * (1 + L₁) / (μ_o ^ 2 * L₁ ^ 3) := by
  have hr := (div_lt_div_iff₀ (by linarith) (by linarith)).mp
    (barLo_ratio_strictMono hL₁.le (hL₁.trans hL).le hL)
  rw [div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hμ) (pow_pos (hL₁.trans hL) 3))
    (mul_pos (sq_pos_of_pos hμ) (pow_pos hL₁ 3))]
  nlinarith [show 0 < 2 * Λ ^ 2 * μ_o ^ 2 by positivity]
private lemma pool_le_pool_of_le {Λ μ_o L₁ L₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) (hL₁ : 0 < L₁)
    (hL : L₁ ≤ L₂) :
    2 * Λ ^ 2 * (1 + L₂) / (μ_o ^ 2 * L₂ ^ 3) ≤ 2 * Λ ^ 2 * (1 + L₁) / (μ_o ^ 2 * L₁ ^ 3) :=
  (eq_or_lt_of_le hL).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (pool_strictAnti hΛ hμ hL₁ h).le
private lemma barLo_at_pool {Λ μ_o L : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_o) (hL : 0 < L) :
    barLo Λ (2 * Λ ^ 2 * (1 + L) / (μ_o ^ 2 * L ^ 3)) μ_o = L := by
  refine (barLo_unique hΛ (pool_pos hΛ hμ hL) hμ hL ?_).symm
  have : 1 + L ≠ 0 := by linarith
  field_simp
private lemma le_of_mul_add_le {a b : ℝ} (c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * (c + a) ≤ b * (c + b)) : a ≤ b := by
  by_contra hgt; nlinarith [not_le.mp hgt]
private lemma quad3_root {b : ℝ} (hb : 0 < b) :
    let L := (Real.sqrt (9 + b) - 3) / 2; 0 < L ∧ 4 * (L * (3 + L)) = b := by
  intro L; have hsq : Real.sqrt (9 + b) ^ 2 = 9 + b := Real.sq_sqrt (by linarith)
  have hgt9 : (3 : ℝ) < Real.sqrt (9 + b) :=
    calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (9 + b) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  exact ⟨by dsimp [L]; linarith, by dsimp [L]; nlinarith⟩
private lemma quad1_root {y : ℝ} (hy : 0 < y) :
    let L := (Real.sqrt (1 + 16 * y) - 1) / 2; 0 < L ∧ L * (1 + L) / 4 = y := by
  intro L; have hsq : Real.sqrt (1 + 16 * y) ^ 2 = 1 + 16 * y := Real.sq_sqrt (by linarith)
  have hgt1 : (1 : ℝ) < Real.sqrt (1 + 16 * y) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 16 * y) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact ⟨by dsimp [L]; linarith, by dsimp [L]; nlinarith⟩
private lemma barCs_mul_eq_sq {Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ_s : 0 < μ_s) :
    let u := Real.sqrt (w_s * Λ / μ_s); 0 < u ∧ Λ * barCs Λ w_s μ_s = u ^ 2 + 2 * u := by
  intro u; have hu_sq : u ^ 2 = w_s * Λ / μ_s := Real.sq_sqrt (by positivity)
  have hsqrt_eq : Λ * Real.sqrt (w_s / (Λ * μ_s)) = u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Λ * Real.sqrt (w_s / (Λ * μ_s))),
      mul_pow, Real.sq_sqrt (by positivity)]; dsimp [u]; congr 1; field_simp
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [barCs_def, show Λ * (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s))) =
    w_s * Λ / μ_s + 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) by ring, ← hu_sq, hsqrt_eq]
private lemma tent_lt_iff {f : ℝ → ℝ} {M k₁ k₂ y K : ℝ} (hf₁ : StrictMonoOn f (Ioc 0 M))
    (hf₂ : StrictAntiOn f (Ici M)) (hk₁ : 0 < k₁) (h1 : k₁ ≤ M) (h2 : M ≤ k₂)
    (heq₁ : f k₁ = y) (heq₂ : f k₂ = y) (hK : 0 < K) : y < f K ↔ k₁ < K ∧ K < k₂ := by
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, fun ⟨hk₁K, hKk₂⟩ ↦ ?_⟩
  · by_contra hle; exact hy.not_ge
      (heq₁ ▸ hf₁.monotoneOn ⟨hK, (not_lt.mp hle).trans h1⟩ ⟨hk₁, h1⟩ (not_lt.mp hle))
  · by_contra hge; exact hy.not_ge
      (heq₂ ▸ hf₂.antitoneOn h2 (h2.trans (not_lt.mp hge)) (not_lt.mp hge))
  · exact (le_or_gt K M).elim (fun hKM ↦ heq₁ ▸ hf₁ ⟨hk₁, h1⟩ ⟨hK, hKM⟩ hk₁K)
      (fun hMK ↦ heq₂ ▸ hf₂ hMK.le h2 hKk₂)
private lemma tent_le_iff {f : ℝ → ℝ} {M k₁ k₂ y K : ℝ} (hf₁ : StrictMonoOn f (Ioc 0 M))
    (hf₂ : StrictAntiOn f (Ici M)) (hk₁ : 0 < k₁) (h1 : k₁ ≤ M) (h2 : M ≤ k₂)
    (heq₁ : f k₁ = y) (heq₂ : f k₂ = y) (hK : 0 < K) : y ≤ f K ↔ k₁ ≤ K ∧ K ≤ k₂ := by
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, fun ⟨hk₁K, hKk₂⟩ ↦ ?_⟩
  · by_contra hlt; exact (hf₁ ⟨hK, (not_le.mp hlt).le.trans h1⟩ ⟨hk₁, h1⟩
      (not_le.mp hlt)).not_ge (heq₁ ▸ hy)
  · by_contra hgt; exact (hf₂ h2 (h2.trans (not_le.mp hgt).le)
      (not_le.mp hgt)).not_ge (heq₂ ▸ hy)
  · exact (le_or_gt K M).elim (fun hKM ↦ heq₁ ▸ hf₁.monotoneOn ⟨hk₁, h1⟩ ⟨hK, hKM⟩ hk₁K)
      (fun hMK ↦ heq₂ ▸ hf₂.antitoneOn hMK.le h2 hKk₂)
private lemma quasiconcaveOn_comp_monotoneOn {S : Set ℝ} {g φ : ℝ → ℝ}
    (hg : QuasiconcaveOn ℝ S g) (hT : ∀ x ∈ S, 0 < g x) (hφ : MonotoneOn φ (Ioi 0)) :
    QuasiconcaveOn ℝ S (fun x ↦ φ (g x)) := by
  obtain ⟨hS, hg_min⟩ := quasiconcaveOn_iff_min_le.mp hg
  refine quasiconcaveOn_iff_min_le.mpr ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmin := hg_min hx hy ha hb hab; rcases le_total (g x) (g y) with hxy | hyx
  · rw [min_eq_left hxy] at hmin
    exact (min_le_left _ _).trans (hφ (hT x hx) (hT _ (hS hx hy ha hb hab)) hmin)
  · rw [min_eq_right hyx] at hmin
    exact (min_le_right _ _).trans (hφ (hT y hy) (hT _ (hS hx hy ha hb hab)) hmin)
private lemma quasiconvexOn_comp_antitoneOn {S : Set ℝ} {g ψ : ℝ → ℝ}
    (hg : QuasiconcaveOn ℝ S g) (hT : ∀ x ∈ S, 0 < g x) (hψ : AntitoneOn ψ (Ioi 0)) :
    QuasiconvexOn ℝ S (fun x ↦ ψ (g x)) := by
  obtain ⟨hS, hg_min⟩ := quasiconcaveOn_iff_min_le.mp hg
  refine quasiconvexOn_iff_le_max.mpr ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmin := hg_min hx hy ha hb hab; rcases le_total (g x) (g y) with hxy | hyx
  · rw [min_eq_left hxy] at hmin
    exact (hψ (hT x hx) (hT _ (hS hx hy ha hb hab)) hmin).trans (le_max_left _ _)
  · rw [min_eq_right hyx] at hmin
    exact (hψ (hT y hy) (hT _ (hS hx hy ha hb hab)) hmin).trans (le_max_right _ _)

/-- Platform profit ratio `π^S / π^O` comparing System S against quadratic-cost System O. -/
def profitRatioSO (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  optProfitS V Λ w_s μ_s / optProfitOQuad V Λ K μ_o
/-- Unfolding lemma for `profitRatioSO`. -/
theorem profitRatioSO_def (V Λ K w_s μ_s μ_o : ℝ) :
    profitRatioSO V Λ K w_s μ_s μ_o = optProfitS V Λ w_s μ_s / optProfitOQuad V Λ K μ_o := by rfl
/-- Platform profit ratio comparing System S against exact uniform-reservation System O. -/
def profitRatioSOExact (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  optProfitS V Λ w_s μ_s / optProfitO V Λ K μ_o
/-- Unfolding lemma for `profitRatioSOExact`. -/
theorem profitRatioSOExact_def (V Λ K w_s μ_s μ_o : ℝ) :
    profitRatioSOExact V Λ K w_s μ_s μ_o = optProfitS V Λ w_s μ_s / optProfitO V Λ K μ_o := by rfl
/-- Under uniform contractor-pool interiority, `profitRatioSOExact` equals `profitRatioSO`. -/
theorem profitRatioSOExact_eq_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμ_o : 0 < μ_o) (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    profitRatioSOExact V Λ K w_s μ_s μ_o = profitRatioSO V Λ K w_s μ_s μ_o := by
  rw [profitRatioSOExact_def, profitRatioSO_def,
    optProfitO_eq_optProfitOQuad_of_le hV hΛ hK hμ_o (optStaffO_le_K_of_cond hV hΛ hK hμ_o hcond)]
/-- Supply-pool switching threshold `K_F(w_s)` above which System O achieves higher profit. -/
def thresholdKF (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  let πO_bar := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 2
  let L_F := (Real.sqrt (9 + 8 * Λ * barCs Λ w_s μ_s) - 3) / 2
  if V ≤ barCs Λ w_s μ_s then 0
  else if optProfitS V Λ w_s μ_s ≤ πO_bar then
    4 * Λ ^ 2 * optProfitS V Λ w_s μ_s / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4)
  else 2 * Λ ^ 2 * (1 + L_F) / (μ_o ^ 2 * L_F ^ 3)
/-- Unfolding lemma for `thresholdKF`. -/
theorem thresholdKF_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKF V Λ w_s μ_s μ_o =
      let πO_bar := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 2
      let L_F := (Real.sqrt (9 + 8 * Λ * barCs Λ w_s μ_s) - 3) / 2
      if V ≤ barCs Λ w_s μ_s then 0
      else if optProfitS V Λ w_s μ_s ≤ πO_bar then
        4 * Λ ^ 2 * optProfitS V Λ w_s μ_s / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4)
      else 2 * Λ ^ 2 * (1 + L_F) / (μ_o ^ 2 * L_F ^ 3) := by rfl

private lemma thresholdKF_eval {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hlt : barCs Λ w_s μ_s < V) :
    0 < thresholdKF V Λ w_s μ_s μ_o ∧
      optProfitOQuad V Λ (thresholdKF V Λ w_s μ_s μ_o) μ_o = optProfitS V Λ w_s μ_s := by
  let s := Real.sqrt (V * Λ + 1); have hs : 0 < s - 1 := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hVL : V * Λ = s ^ 2 - 1 := by linarith [Real.sq_sqrt (by nlinarith : 0 ≤ V * Λ + 1)]
  have hpiS_pos : 0 < optProfitS V Λ w_s μ_s := by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hlt.le]; exact mul_pos hΛ (sub_pos.mpr hlt)
  rw [thresholdKF_def]; dsimp only; simp only [not_le.mpr hlt, ↓reduceIte]; split_ifs with hpi_le
  · set K₀ := 4 * Λ ^ 2 * optProfitS V Λ w_s μ_s / (μ_o ^ 2 * (s - 1) ^ 4)
    have hK₀_pos : 0 < K₀ := div_pos (mul_pos (by positivity) hpiS_pos)
      (mul_pos (sq_pos_of_pos hμ_o) (pow_pos hs 4))
    have hK₀_le : K₀ ≤ barK V Λ μ_o := by
      rw [barK_eq_div_pow4 hV hΛ, show Real.sqrt (V * Λ + 1) = s from rfl]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    refine ⟨hK₀_pos, ?_⟩
    rw [optProfitOQuad_eq_of_le hV hΛ hK₀_pos hμ_o hK₀_le,
      show Real.sqrt (V * Λ + 1) = s from rfl]; dsimp [K₀]; field_simp
  · obtain ⟨hLF_pos, hLF_eq⟩ := quad3_root
      (mul_pos (by norm_num : (0 : ℝ) < 8) (mul_pos hΛ (barCs_pos hΛ hw hμ_s)))
    rw [show 8 * (Λ * barCs Λ w_s μ_s) = 8 * Λ * barCs Λ w_s μ_s by ring] at hLF_pos hLF_eq
    set L_F := (Real.sqrt (9 + 8 * Λ * barCs Λ w_s μ_s) - 3) / 2
    have hpiS_eq : optProfitS V Λ w_s μ_s = V * Λ - L_F * (3 + L_F) / 2 := by
      rw [optProfitS_eq_of_ge hΛ hw hμ_s hlt.le]; linarith
    have hLF_le_s := le_of_mul_add_le 3 hs.le (by norm_num) (by linarith [not_le.mp hpi_le])
    have hbarK_le := pool_at_sqrt V Λ μ_o ▸ pool_le_pool_of_le hΛ hμ_o hLF_pos hLF_le_s
    refine ⟨pool_pos hΛ hμ_o hLF_pos, ?_⟩
    rw [optProfitOQuad_eq_of_ge hV hΛ (pool_pos hΛ hμ_o hLF_pos) hμ_o hbarK_le, barCo_def,
      barLo_at_pool hΛ hμ_o hLF_pos, hpiS_eq]; field_simp
private lemma thresholdKF_nonneg {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) : 0 ≤ thresholdKF V Λ w_s μ_s μ_o := by
  by_cases hlt : barCs Λ w_s μ_s < V
  · exact (thresholdKF_eval hV hΛ hw hμ_s hμ_o hlt).1.le
  · rw [thresholdKF_def]; simp [not_lt.mp hlt]

/-- On-demand service weakly improves profit (`profitRatioSO ≤ 1`) iff `thresholdKF ≤ K`. -/
theorem profitRatioSO_le_one_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    profitRatioSO V Λ K w_s μ_s μ_o ≤ 1 ↔ thresholdKF V Λ w_s μ_s μ_o ≤ K := by
  have hpiO_pos := optProfitOQuad_pos hV hΛ hK hμ_o
  rw [profitRatioSO_def, div_le_one hpiO_pos]; rcases eq_or_lt_of_le hCs with hEq | hlt
  · rw [show optProfitS V Λ w_s μ_s = 0 by rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs, hEq]; ring,
      show thresholdKF V Λ w_s μ_s μ_o = 0 by rw [thresholdKF_def]; simp [hEq.ge]]
    exact ⟨fun _ ↦ hK.le, fun _ ↦ hpiO_pos.le⟩
  · obtain ⟨hKF_pos, hKF_eq⟩ := thresholdKF_eval hV hΛ hw hμ_s hμ_o hlt
    rw [← hKF_eq, (optProfitOQuad_strictMonoOn hV hΛ hμ_o).le_iff_le hKF_pos hK]
/-- On-demand service strictly improves profit (`profitRatioSO < 1`) iff `thresholdKF < K`. -/
theorem profitRatioSO_lt_one_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    profitRatioSO V Λ K w_s μ_s μ_o < 1 ↔ thresholdKF V Λ w_s μ_s μ_o < K := by
  have hpiO_pos := optProfitOQuad_pos hV hΛ hK hμ_o
  rw [profitRatioSO_def, div_lt_one hpiO_pos]; rcases eq_or_lt_of_le hCs with hEq | hlt
  · rw [show optProfitS V Λ w_s μ_s = 0 by rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs, hEq]; ring,
      show thresholdKF V Λ w_s μ_s μ_o = 0 by rw [thresholdKF_def]; simp [hEq.ge]]
    exact ⟨fun _ ↦ hK, fun _ ↦ hpiO_pos⟩
  · obtain ⟨hKF_pos, hKF_eq⟩ := thresholdKF_eval hV hΛ hw hμ_s hμ_o hlt
    rw [← hKF_eq, (optProfitOQuad_strictMonoOn hV hΛ hμ_o).lt_iff_lt hKF_pos hK]
/-- `thresholdKF` is strictly decreasing in `w_s` whenever `barCs Λ w₁ μ_s < V`. -/
theorem thresholdKF_strictAnti_w_s {V Λ μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hCs₁ : barCs Λ w₁ μ_s < V) :
    thresholdKF V Λ w₂ μ_s μ_o < thresholdKF V Λ w₁ μ_s μ_o := by
  obtain ⟨hK₁_pos, hK₁_eq⟩ := thresholdKF_eval hV hΛ hw₁ hμ_s hμ_o hCs₁
  by_cases hV₂ : V ≤ barCs Λ w₂ μ_s
  · rw [thresholdKF_def]; dsimp only; simp only [hV₂, ↓reduceIte]; exact hK₁_pos
  · have hCs₂ := not_le.mp hV₂
    have hpi_lt : optProfitS V Λ w₂ μ_s < optProfitOQuad V Λ (thresholdKF V Λ w₁ μ_s μ_o) μ_o :=
      hK₁_eq.symm ▸ optProfitS_strictAnti_w_s hΛ hμ_s hw₁ hw hCs₂.le
    exact (profitRatioSO_lt_one_iff hV hΛ hK₁_pos (hw₁.trans hw) hμ_s hμ_o hCs₂.le).mp
      (by rwa [profitRatioSO_def, div_lt_one (optProfitOQuad_pos hV hΛ hK₁_pos hμ_o)])
/-- Switching threshold `thresholdKF` is antitone in employee wage `w_s > 0`. -/
theorem thresholdKF_antitone_w_s {V Λ μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    thresholdKF V Λ w₂ μ_s μ_o ≤ thresholdKF V Λ w₁ μ_s μ_o := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · exact le_rfl
  · by_cases hCs₁ : barCs Λ w₁ μ_s < V
    · exact (thresholdKF_strictAnti_w_s hV hΛ hμ_s hμ_o hw₁ hlt hCs₁).le
    · have hV₁ := not_lt.mp hCs₁
      have hV₂ := hV₁.trans (barCs_strictMono_w_s hΛ hμ_s hw₁.le hlt).le
      rw [thresholdKF_def, thresholdKF_def]; simp [hV₁, hV₂]
/-- Strict lower bound `1 - barCs / V < profitRatioSO` when `barCs Λ w_s μ_s < V`. -/
theorem one_sub_barCs_div_lt_profitRatioSO {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s < V) :
    1 - barCs Λ w_s μ_s / V < profitRatioSO V Λ K w_s μ_s μ_o := by
  have hpiS_pos : 0 < optProfitS V Λ w_s μ_s := by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs.le]; exact mul_pos hΛ (sub_pos.mpr hCs)
  rw [show 1 - barCs Λ w_s μ_s / V = optProfitS V Λ w_s μ_s / (V * Λ) by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs.le]; field_simp, profitRatioSO_def]
  exact div_lt_div_of_pos_left hpiS_pos (optProfitOQuad_pos hV hΛ hK hμ_o)
    (optProfitOQuad_eq hV hΛ hK hμ_o ▸ optProfitOFormula_lt hV hΛ hK hμ_o)
/-- Lower bound `1 - barCs / V ≤ profitRatioSO` across the active System S regime. -/
theorem one_sub_barCs_div_le_profitRatioSO {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    1 - barCs Λ w_s μ_s / V ≤ profitRatioSO V Λ K w_s μ_s μ_o :=
  (eq_or_lt_of_le hCs).elim
    (fun hEq ↦ by simp [profitRatioSO_def, optProfitS_eq_of_ge hΛ hw hμ_s hCs, hEq, hV.ne'])
    fun hlt ↦ (one_sub_barCs_div_lt_profitRatioSO hV hΛ hK hw hμ_s hμ_o hlt).le
/-- Unconditional lower bound `1 - barCs / V ≤ profitRatioSOExact` for exact System O. -/
theorem one_sub_barCs_div_le_profitRatioSOExact {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    1 - barCs Λ w_s μ_s / V ≤ profitRatioSOExact V Λ K w_s μ_s μ_o := by
  refine (one_sub_barCs_div_le_profitRatioSO hV hΛ hK hw hμ_s hμ_o hCs).trans ?_
  rw [profitRatioSO_def, profitRatioSOExact_def]
  have hpiS_nn : 0 ≤ optProfitS V Λ w_s μ_s := by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs]; exact mul_nonneg hΛ.le (sub_nonneg.mpr hCs)
  exact div_le_div_of_nonneg_left hpiS_nn (optProfitO_pos hV hΛ hK hμ_o)
    (optProfitO_le_optProfitOQuad hV.le hΛ.le hK)
/-- Upper bound `profitRatioSO ≤ V / (V - barCo Λ K μ_o)` whenever `barCo Λ K μ_o < V`. -/
theorem profitRatioSO_le_div_sub_barCo {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hCo : barCo Λ K μ_o < V) :
    profitRatioSO V Λ K w_s μ_s μ_o ≤ V / (V - barCo Λ K μ_o) := by
  have hfull_pos : 0 < Λ * (V - barCo Λ K μ_o) := mul_pos hΛ (sub_pos.mpr hCo)
  have hpiO_ge := optProfitOQuad_eq hV hΛ hK hμ_o ▸ optProfitOFormula_ge_full_coverage hV hΛ hK hμ_o
  have hpiS_nn : 0 ≤ optProfitS V Λ w_s μ_s := by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs]; exact mul_nonneg hΛ.le (sub_nonneg.mpr hCs)
  have hpiS_le : optProfitS V Λ w_s μ_s ≤ V * Λ := by
    rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs]; nlinarith [barCs_pos hΛ hw hμ_s]
  rw [profitRatioSO_def]
  exact (div_le_div_of_nonneg_left hpiS_nn hfull_pos hpiO_ge).trans
    ((div_le_div_of_nonneg_right hpiS_le hfull_pos.le).trans_eq (by field_simp))
/-- In the full-coverage regime `barK V Λ μ_o ≤ K`, `profitRatioSO ≤ V / (V - barCo Λ K μ_o)`. -/
theorem profitRatioSO_le_div_sub_barCo_of_ge {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hge : barK V Λ μ_o ≤ K) :
    profitRatioSO V Λ K w_s μ_s μ_o ≤ V / (V - barCo Λ K μ_o) :=
  profitRatioSO_le_div_sub_barCo hV hΛ ((barK_pos hV hΛ hμ_o).trans_le hge) hw hμ_s hμ_o hCs
    (barCo_lt_of_barK_le hV hΛ hμ_o hge)
/-- Asymptotic tightness of the profit-ratio lower bound as `K → ∞`. -/
theorem exists_K_profitRatioSO_lt_lower_add {V Λ w_s μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) (hε : 0 < ε) :
    ∃ K > 0, profitRatioSO V Λ K w_s μ_s μ_o < 1 - barCs Λ w_s μ_s / V + ε := by
  have hlim : Tendsto (fun K ↦ profitRatioSO V Λ K w_s μ_s μ_o) atTop
      (nhds (1 - barCs Λ w_s μ_s / V)) := by
    rw [show 1 - barCs Λ w_s μ_s / V = optProfitS V Λ w_s μ_s / (V * Λ) by
        rw [optProfitS_eq_of_ge hΛ hw hμ_s hCs]; field_simp,
      show (fun K ↦ profitRatioSO V Λ K w_s μ_s μ_o) =
        fun K ↦ optProfitS V Λ w_s μ_s / optProfitOQuad V Λ K μ_o from
          funext fun K ↦ profitRatioSO_def V Λ K w_s μ_s μ_o]
    exact Tendsto.div tendsto_const_nhds (optProfitOQuad_tendsto_atTop hV hΛ hμ_o)
      (mul_pos hV hΛ).ne'
  exact ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))).exists
/-- Asymptotic tightness of the profit-ratio upper bound as `w_s → 0⁺` for `barK V Λ μ_o ≤ K`. -/
theorem exists_ws_profitRatioSO_gt_upper_sub {V Λ K μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hge : barK V Λ μ_o ≤ K) (hε : 0 < ε) :
    ∃ w_s > 0, barCs Λ w_s μ_s ≤ V ∧
      V / (V - barCo Λ K μ_o) - ε < profitRatioSO V Λ K w_s μ_s μ_o := by
  have hK : 0 < K := (barK_pos hV hΛ hμ_o).trans_le hge
  have hpi := optProfitS_tendsto_nhdsGT_zero hV hΛ hμ_s
  have hlim : Tendsto (fun w_s ↦ profitRatioSO V Λ K w_s μ_s μ_o)
      (nhdsWithin 0 (Ioi 0)) (nhds (V / (V - barCo Λ K μ_o))) := by
    rw [show V / (V - barCo Λ K μ_o) = (V * Λ) / optProfitOQuad V Λ K μ_o by
        rw [optProfitOQuad_eq_of_ge hV hΛ hK hμ_o hge]; field_simp,
      show (fun w_s ↦ profitRatioSO V Λ K w_s μ_s μ_o) =
        fun w_s ↦ optProfitS V Λ w_s μ_s / optProfitOQuad V Λ K μ_o from
          funext fun w_s ↦ profitRatioSO_def V Λ K w_s μ_s μ_o]
    exact hpi.div_const (optProfitOQuad V Λ K μ_o)
  have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨w_s, hw, hpi_pos, hgt⟩ := (eventually_mem_nhdsWithin.and
    ((hpi.eventually (Ioi_mem_nhds (mul_pos hV hΛ))).and
      (hlim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))))).exists
  refine ⟨w_s, hw, ?_, hgt⟩
  by_contra hlt; rw [optProfitS_eq_of_lt hΛ hw hμ_s (not_le.mp hlt)] at hpi_pos
  exact lt_irrefl 0 hpi_pos

/-- Lower contractor-pool threshold `\underline{K}_C(w_s)` for consumer surplus dominance. -/
def thresholdKC_lower (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  4 * Λ ^ 2 * Real.sqrt (V * Λ + 1) * optCSS V Λ w_s μ_s /
    (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4)
/-- Unfolding lemma for `thresholdKC_lower`. -/
theorem thresholdKC_lower_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKC_lower V Λ w_s μ_s μ_o =
      4 * Λ ^ 2 * Real.sqrt (V * Λ + 1) * optCSS V Λ w_s μ_s /
        (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4) := by rfl
/-- Upper contractor-pool threshold `\overline{K}_C(w_s)` for consumer surplus dominance. -/
def thresholdKC_upper (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  2 * Λ ^ 2 * (1 + 2 * optCSS V Λ w_s μ_s) / (μ_o ^ 2 * (2 * optCSS V Λ w_s μ_s) ^ 3)
/-- Unfolding lemma for `thresholdKC_upper`. -/
theorem thresholdKC_upper_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKC_upper V Λ w_s μ_s μ_o =
      2 * Λ ^ 2 * (1 + 2 * optCSS V Λ w_s μ_s) /
        (μ_o ^ 2 * (2 * optCSS V Λ w_s μ_s) ^ 3) := by rfl

private lemma two_mul_optCSS_le {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ_s : 0 < μ_s)
    (hCs : barCs Λ w_s μ_s ≤ V) : 2 * optCSS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) - 1 := by
  obtain ⟨hu_pos, hbar_eq⟩ := barCs_mul_eq_sq hΛ hw hμ_s
  rw [optCSS_eq_of_ge hΛ hw hμ_s hCs]; set u := Real.sqrt (w_s * Λ / μ_s)
  have hle : u + 1 ≤ Real.sqrt (V * Λ + 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hCs hΛ.le])
  linarith
private lemma two_mul_optCSS_lt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ_s : 0 < μ_s)
    (hCs : barCs Λ w_s μ_s < V) : 2 * optCSS V Λ w_s μ_s < Real.sqrt (V * Λ + 1) - 1 := by
  obtain ⟨hu_pos, hbar_eq⟩ := barCs_mul_eq_sq hΛ hw hμ_s
  rw [optCSS_eq_of_ge hΛ hw hμ_s hCs.le]; set u := Real.sqrt (w_s * Λ / μ_s)
  have hlt : u + 1 < Real.sqrt (V * Λ + 1) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ u + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_lt_mul_of_pos_left hCs hΛ])
  linarith

/-- `thresholdKC_lower` never exceeds `barK V Λ μ_o` when `barCs Λ w_s μ_s ≤ V`. -/
theorem thresholdKC_lower_le_barK {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hCs : barCs Λ w_s μ_s ≤ V) :
    thresholdKC_lower V Λ w_s μ_s μ_o ≤ barK V Λ μ_o := by
  rw [thresholdKC_lower_def, barK_eq_div_pow4 hV hΛ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (two_mul_optCSS_le hΛ hw hμ_s hCs)
    (by positivity : 0 ≤ 2 * Λ ^ 2 * Real.sqrt (V * Λ + 1))]
private lemma thresholdKC_lower_lt_barK {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s < V) :
    thresholdKC_lower V Λ w_s μ_s μ_o < barK V Λ μ_o := by
  have hs1 := one_lt_sqrt_mul_add_one hV hΛ; rw [thresholdKC_lower_def, barK_eq_div_pow4 hV hΛ]
  refine div_lt_div_of_pos_right ?_ (mul_pos (sq_pos_of_pos hμ_o) (pow_pos (sub_pos.mpr hs1) 4))
  linarith [mul_lt_mul_of_pos_left (two_mul_optCSS_lt hΛ hw hμ_s hCs)
    (by positivity : 0 < 2 * Λ ^ 2 * Real.sqrt (V * Λ + 1))]
/-- `barK V Λ μ_o` never exceeds `thresholdKC_upper` when `barCs Λ w_s μ_s ≤ V`. -/
theorem barK_le_thresholdKC_upper {V Λ w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    barK V Λ μ_o ≤ thresholdKC_upper V Λ w_s μ_s μ_o := by
  rw [thresholdKC_upper_def, ← pool_at_sqrt V Λ μ_o]
  exact pool_le_pool_of_le hΛ hμ_o (mul_pos two_pos (optCSS_pos_of_ge hΛ hw hμ_s hCs))
    (two_mul_optCSS_le hΛ hw hμ_s hCs)
private lemma barK_lt_thresholdKC_upper {V Λ w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s < V) :
    barK V Λ μ_o < thresholdKC_upper V Λ w_s μ_s μ_o := by
  rw [thresholdKC_upper_def, ← pool_at_sqrt V Λ μ_o]
  exact pool_strictAnti hΛ hμ_o (mul_pos two_pos (optCSS_pos_of_ge hΛ hw hμ_s hCs.le))
    (two_mul_optCSS_lt hΛ hw hμ_s hCs)
/-- Ordering `thresholdKC_lower ≤ thresholdKC_upper` across the active System S regime. -/
theorem thresholdKC_lower_le_upper {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    thresholdKC_lower V Λ w_s μ_s μ_o ≤ thresholdKC_upper V Λ w_s μ_s μ_o :=
  (thresholdKC_lower_le_barK hV hΛ hw hμ_s hCs).trans
    (barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs)
/-- Strict ordering `thresholdKC_lower < thresholdKC_upper` when `barCs Λ w_s μ_s < V`. -/
theorem thresholdKC_lower_lt_upper {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s < V) :
    thresholdKC_lower V Λ w_s μ_s μ_o < thresholdKC_upper V Λ w_s μ_s μ_o :=
  (thresholdKC_lower_lt_barK hV hΛ hw hμ_s hμ_o hCs).trans
    (barK_lt_thresholdKC_upper hΛ hw hμ_s hμ_o hCs)

private lemma optCSO_at_thresholds {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    0 < thresholdKC_lower V Λ w_s μ_s μ_o ∧
      optCSO V Λ (thresholdKC_lower V Λ w_s μ_s μ_o) μ_o = optCSS V Λ w_s μ_s ∧
      optCSO V Λ (thresholdKC_upper V Λ w_s μ_s μ_o) μ_o = optCSS V Λ w_s μ_s := by
  have hs1 := one_lt_sqrt_mul_add_one hV hΛ; have hs := sub_pos.mpr hs1
  have hCS_pos := optCSS_pos_of_ge hΛ hw hμ_s hCs
  have hlow_pos : 0 < thresholdKC_lower V Λ w_s μ_s μ_o := by
    rw [thresholdKC_lower_def]; positivity
  have hupp_ge := barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs
  refine ⟨hlow_pos, ?_, ?_⟩
  · rw [optCSO_eq_of_le hV hΛ hlow_pos hμ_o (thresholdKC_lower_le_barK hV hΛ hw hμ_s hCs),
      thresholdKC_lower_def]; generalize Real.sqrt (V * Λ + 1) = s at hs1 hs ⊢; field_simp
  · rw [optCSO_eq_of_ge hV hΛ ((barK_pos hV hΛ hμ_o).trans_le hupp_ge) hμ_o hupp_ge,
      thresholdKC_upper_def, barLo_at_pool hΛ hμ_o (mul_pos two_pos hCS_pos)]; ring

/-- On-demand service strictly improves consumer surplus iff `K ∈ (thresholdKC_lower, upper)`. -/
theorem optCSS_lt_optCSO_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optCSS V Λ w_s μ_s < optCSO V Λ K μ_o ↔
      thresholdKC_lower V Λ w_s μ_s μ_o < K ∧ K < thresholdKC_upper V Λ w_s μ_s μ_o := by
  obtain ⟨hlow_pos, heq₁, heq₂⟩ := optCSO_at_thresholds hV hΛ hw hμ_s hμ_o hCs
  exact tent_lt_iff (fun _ h1 _ h2 h12 ↦ optCSO_strictMono_K_le hV hΛ hμ_o h1.1 h12 h2.2)
    (fun _ h1 _ _ h12 ↦ optCSO_strictAnti_K_ge hV hΛ hμ_o h1 h12) hlow_pos
    (thresholdKC_lower_le_barK hV hΛ hw hμ_s hCs)
    (barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs) heq₁ heq₂ hK
/-- On-demand service weakly improves consumer surplus iff `K ∈ [thresholdKC_lower, upper]`. -/
theorem optCSS_le_optCSO_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optCSS V Λ w_s μ_s ≤ optCSO V Λ K μ_o ↔
      thresholdKC_lower V Λ w_s μ_s μ_o ≤ K ∧ K ≤ thresholdKC_upper V Λ w_s μ_s μ_o := by
  obtain ⟨hlow_pos, heq₁, heq₂⟩ := optCSO_at_thresholds hV hΛ hw hμ_s hμ_o hCs
  exact tent_le_iff (fun _ h1 _ h2 h12 ↦ optCSO_strictMono_K_le hV hΛ hμ_o h1.1 h12 h2.2)
    (fun _ h1 _ _ h12 ↦ optCSO_strictAnti_K_ge hV hΛ hμ_o h1 h12) hlow_pos
    (thresholdKC_lower_le_barK hV hΛ hw hμ_s hCs)
    (barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs) heq₁ heq₂ hK
/-- `thresholdKC_lower` is strictly increasing in employee wage `w_s > 0` when active. -/
theorem thresholdKC_lower_strictMono_w_s {V Λ μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hCs : barCs Λ w₂ μ_s ≤ V) :
    thresholdKC_lower V Λ w₁ μ_s μ_o < thresholdKC_lower V Λ w₂ μ_s μ_o := by
  have hs1 := one_lt_sqrt_mul_add_one hV hΛ; rw [thresholdKC_lower_def, thresholdKC_lower_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (optCSS_strictMono_w_s hΛ hμ_s hw₁ hw hCs) (by positivity))
    (mul_pos (sq_pos_of_pos hμ_o) (pow_pos (sub_pos.mpr hs1) 4))
/-- `thresholdKC_upper` is strictly decreasing in employee wage `w_s > 0` when active. -/
theorem thresholdKC_upper_strictAnti_w_s {V Λ μ_s μ_o w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ_s : 0 < μ_s)
    (hμ_o : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hCs : barCs Λ w₂ μ_s ≤ V) :
    thresholdKC_upper V Λ w₂ μ_s μ_o < thresholdKC_upper V Λ w₁ μ_s μ_o := by
  have hCs₁ := (barCs_strictMono_w_s hΛ hμ_s hw₁.le hw).le.trans hCs
  rw [thresholdKC_upper_def, thresholdKC_upper_def]
  exact pool_strictAnti hΛ hμ_o (mul_pos two_pos (optCSS_pos_of_ge hΛ hw₁ hμ_s hCs₁))
    (mul_lt_mul_of_pos_left (optCSS_strictMono_w_s hΛ hμ_s hw₁ hw hCs) two_pos)

/-- Switching threshold `K_S(w_s)` above which System O achieves higher social welfare. -/
def thresholdKS (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  let SW_bar := (Real.sqrt (V * Λ + 1) - 1) * (3 * Real.sqrt (V * Λ + 1) + 2) / 4
  let L_S := (Real.sqrt (9 + 16 * (V * Λ - optSWS V Λ w_s μ_s)) - 3) / 2
  if optSWS V Λ w_s μ_s ≤ SW_bar then
    8 * Λ ^ 2 * Real.sqrt (V * Λ + 1) * optSWS V Λ w_s μ_s /
      (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 * (3 * Real.sqrt (V * Λ + 1) + 2))
  else 2 * Λ ^ 2 * (1 + L_S) / (μ_o ^ 2 * L_S ^ 3)
/-- Unfolding lemma for `thresholdKS`. -/
theorem thresholdKS_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKS V Λ w_s μ_s μ_o =
      let SW_bar := (Real.sqrt (V * Λ + 1) - 1) * (3 * Real.sqrt (V * Λ + 1) + 2) / 4
      let L_S := (Real.sqrt (9 + 16 * (V * Λ - optSWS V Λ w_s μ_s)) - 3) / 2
      if optSWS V Λ w_s μ_s ≤ SW_bar then
        8 * Λ ^ 2 * Real.sqrt (V * Λ + 1) * optSWS V Λ w_s μ_s /
          (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 * (3 * Real.sqrt (V * Λ + 1) + 2))
      else 2 * Λ ^ 2 * (1 + L_S) / (μ_o ^ 2 * L_S ^ 3) := by rfl

private lemma thresholdKS_eval {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    0 < thresholdKS V Λ w_s μ_s μ_o ∧
      optSWOQuad V Λ (thresholdKS V Λ w_s μ_s μ_o) μ_o = optSWS V Λ w_s μ_s := by
  let s := Real.sqrt (V * Λ + 1); have hs1 : 1 < s := one_lt_sqrt_mul_add_one hV hΛ
  have hs : 0 < s - 1 := sub_pos.mpr hs1
  have hVL : V * Λ = s ^ 2 - 1 := by linarith [Real.sq_sqrt (by nlinarith : 0 ≤ V * Λ + 1)]
  rw [thresholdKS_def]; dsimp only; split_ifs with hSW_le
  · set K₀ := 8 * Λ ^ 2 * s * optSWS V Λ w_s μ_s / (μ_o ^ 2 * (s - 1) ^ 4 * (3 * s + 2))
    have hK₀_pos : 0 < K₀ := div_pos (mul_pos (by positivity) (optSWS_pos_of_ge hΛ hw hμ_s hCs))
      (mul_pos (mul_pos (sq_pos_of_pos hμ_o) (pow_pos hs 4)) (by linarith))
    have hK₀_le : K₀ ≤ barK V Λ μ_o := by
      rw [barK_eq_div_pow4 hV hΛ, show Real.sqrt (V * Λ + 1) = s from rfl,
        div_le_div_iff₀ (mul_pos (mul_pos (sq_pos_of_pos hμ_o) (pow_pos hs 4)) (by linarith))
          (mul_pos (sq_pos_of_pos hμ_o) (pow_pos hs 4))]
      nlinarith [mul_le_mul_of_nonneg_left hSW_le
        (by positivity : 0 ≤ 8 * Λ ^ 2 * s * (μ_o ^ 2 * (s - 1) ^ 4))]
    refine ⟨hK₀_pos, ?_⟩
    rw [optSWOQuad_eq_of_le hV hΛ hK₀_pos hμ_o hK₀_le, show Real.sqrt (V * Λ + 1) = s from rfl]
    dsimp [K₀]; field_simp
  · obtain ⟨hLS_pos, hLS_eq⟩ := quad3_root
      (mul_pos (by norm_num : (0 : ℝ) < 16) (sub_pos.mpr (optSWS_lt_of_ge hΛ hw hμ_s hCs)))
    set L_S := (Real.sqrt (9 + 16 * (V * Λ - optSWS V Λ w_s μ_s)) - 3) / 2
    have hLS_le_s := le_of_mul_add_le 3 hs.le (by norm_num) (by linarith [not_le.mp hSW_le])
    have hbarK_le := pool_at_sqrt V Λ μ_o ▸ pool_le_pool_of_le hΛ hμ_o hLS_pos hLS_le_s
    refine ⟨pool_pos hΛ hμ_o hLS_pos, ?_⟩
    rw [optSWOQuad_eq_of_ge hV hΛ (pool_pos hΛ hμ_o hLS_pos) hμ_o hbarK_le,
      barLo_at_pool hΛ hμ_o hLS_pos]; linarith

/-- `thresholdKS` is strictly positive across the active System S regime. -/
theorem thresholdKS_pos {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    0 < thresholdKS V Λ w_s μ_s μ_o := (thresholdKS_eval hV hΛ hw hμ_s hμ_o hCs).1
/-- System O strictly improves social welfare (`optSWS < optSWOQuad`) iff `thresholdKS < K`. -/
theorem optSWS_lt_optSWOQuad_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s < optSWOQuad V Λ K μ_o ↔ thresholdKS V Λ w_s μ_s μ_o < K := by
  obtain ⟨hKS_pos, hKS_eq⟩ := thresholdKS_eval hV hΛ hw hμ_s hμ_o hCs
  rw [← hKS_eq, (optSWOQuad_strictMonoOn hV hΛ hμ_o).lt_iff_lt hKS_pos hK]
/-- System O weakly improves social welfare (`optSWS ≤ optSWOQuad`) iff `thresholdKS ≤ K`. -/
theorem optSWS_le_optSWOQuad_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s ≤ optSWOQuad V Λ K μ_o ↔ thresholdKS V Λ w_s μ_s μ_o ≤ K := by
  obtain ⟨hKS_pos, hKS_eq⟩ := thresholdKS_eval hV hΛ hw hμ_s hμ_o hCs
  rw [← hKS_eq, (optSWOQuad_strictMonoOn hV hΛ hμ_o).le_iff_le hKS_pos hK]
/-- `thresholdKS` is strictly decreasing in employee wage `w_s > 0` when active. -/
theorem thresholdKS_strictAnti_w_s {V Λ μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hCs : barCs Λ w₂ μ_s ≤ V) :
    thresholdKS V Λ w₂ μ_s μ_o < thresholdKS V Λ w₁ μ_s μ_o := by
  obtain ⟨hK₁_pos, hK₁_eq⟩ := thresholdKS_eval hV hΛ hw₁ hμ_s hμ_o
    ((barCs_strictMono_w_s hΛ hμ_s hw₁.le hw).le.trans hCs)
  exact (optSWS_lt_optSWOQuad_iff hV hΛ hK₁_pos (hw₁.trans hw) hμ_s hμ_o hCs).mp
    (hK₁_eq.symm ▸ optSWS_strictAnti_w_s hΛ hμ_s hw₁ hw hCs)

/-- Real-valued lower labor-welfare threshold `\underline{K}_L(w_s)` clamped at `barK`. -/
def thresholdKL_lower (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
  if optLWS V Λ w_s μ_s ≤ LW_max then
    8 * Λ ^ 2 * optLWS V Λ w_s μ_s / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4)
  else barK V Λ μ_o
/-- Unfolding lemma for `thresholdKL_lower`. -/
theorem thresholdKL_lower_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKL_lower V Λ w_s μ_s μ_o =
      let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
      if optLWS V Λ w_s μ_s ≤ LW_max then
        8 * Λ ^ 2 * optLWS V Λ w_s μ_s / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4)
      else barK V Λ μ_o := by rfl
/-- Real-valued upper labor-welfare threshold `\overline{K}_L(w_s)` clamped at `barK`. -/
def thresholdKL_upper (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
  let L_L := (Real.sqrt (1 + 16 * optLWS V Λ w_s μ_s) - 1) / 2
  if optLWS V Λ w_s μ_s ≤ LW_max then 2 * Λ ^ 2 * (1 + L_L) / (μ_o ^ 2 * L_L ^ 3)
  else barK V Λ μ_o
/-- Unfolding lemma for `thresholdKL_upper`. -/
theorem thresholdKL_upper_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKL_upper V Λ w_s μ_s μ_o =
      let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
      let L_L := (Real.sqrt (1 + 16 * optLWS V Λ w_s μ_s) - 1) / 2
      if optLWS V Λ w_s μ_s ≤ LW_max then 2 * Λ ^ 2 * (1 + L_L) / (μ_o ^ 2 * L_L ^ 3)
      else barK V Λ μ_o := by rfl
/-- Extended `[0, ∞]` lower labor-welfare threshold taking value `⊤` when `LW^S > LW_max`. -/
def thresholdKL_lowerENN (V Λ w_s μ_s μ_o : ℝ) : ENNReal :=
  if optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 then
    ENNReal.ofReal (thresholdKL_lower V Λ w_s μ_s μ_o) else ⊤
/-- Unfolding lemma for `thresholdKL_lowerENN`. -/
theorem thresholdKL_lowerENN_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKL_lowerENN V Λ w_s μ_s μ_o =
      if optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 then
        ENNReal.ofReal (thresholdKL_lower V Λ w_s μ_s μ_o) else ⊤ := by rfl
/-- Extended `[0, ∞]` upper labor-welfare threshold taking value `⊤` when `LW^S > LW_max`. -/
def thresholdKL_upperENN (V Λ w_s μ_s μ_o : ℝ) : ENNReal :=
  if optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 then
    ENNReal.ofReal (thresholdKL_upper V Λ w_s μ_s μ_o) else ⊤
/-- Unfolding lemma for `thresholdKL_upperENN`. -/
theorem thresholdKL_upperENN_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKL_upperENN V Λ w_s μ_s μ_o =
      if optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 then
        ENNReal.ofReal (thresholdKL_upper V Λ w_s μ_s μ_o) else ⊤ := by rfl

private lemma thresholdKL_lower_pos {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    0 < thresholdKL_lower V Λ w_s μ_s μ_o := by
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  rw [thresholdKL_lower_def]; dsimp only; split_ifs
  · exact div_pos (mul_pos (by positivity) (optLWS_pos_of_ge hΛ hw hμ_s hCs))
      (mul_pos (sq_pos_of_pos hμ_o) (pow_pos hs 4))
  · exact barK_pos hV hΛ hμ_o
/-- `thresholdKL_lower` never exceeds `barK V Λ μ_o`. -/
theorem thresholdKL_lower_le_barK {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) :
    thresholdKL_lower V Λ w_s μ_s μ_o ≤ barK V Λ μ_o := by
  rw [thresholdKL_lower_def]; dsimp only; split_ifs with hle
  · rw [barK_eq_div_pow4 hV hΛ]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · exact le_rfl
/-- `barK V Λ μ_o` never exceeds `thresholdKL_upper` when `barCs Λ w_s μ_s ≤ V`. -/
theorem barK_le_thresholdKL_upper {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    barK V Λ μ_o ≤ thresholdKL_upper V Λ w_s μ_s μ_o := by
  let s := Real.sqrt (V * Λ + 1); have hs : 0 < s - 1 := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  rw [thresholdKL_upper_def]; dsimp only; split_ifs with hle
  · obtain ⟨hLL_pos, hLL_eq⟩ := quad1_root (optLWS_pos_of_ge hΛ hw hμ_s hCs)
    set L_L := (Real.sqrt (1 + 16 * optLWS V Λ w_s μ_s) - 1) / 2
    have hLL_le_s := le_of_mul_add_le 1 hs.le zero_le_one
      (by linarith [show Real.sqrt (V * Λ + 1) = s from rfl])
    exact pool_at_sqrt V Λ μ_o ▸ pool_le_pool_of_le hΛ hμ_o hLL_pos hLL_le_s
  · exact le_rfl
/-- Ordering `thresholdKL_lower ≤ thresholdKL_upper` across the active System S regime. -/
theorem thresholdKL_lower_le_upper {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    thresholdKL_lower V Λ w_s μ_s μ_o ≤ thresholdKL_upper V Λ w_s μ_s μ_o :=
  (thresholdKL_lower_le_barK hV hΛ).trans (barK_le_thresholdKL_upper hV hΛ hw hμ_s hμ_o hCs)
/-- Ordering `thresholdKL_lowerENN ≤ thresholdKL_upperENN` in `[0, ∞]`. -/
theorem thresholdKL_lowerENN_le_upperENN {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    thresholdKL_lowerENN V Λ w_s μ_s μ_o ≤ thresholdKL_upperENN V Λ w_s μ_s μ_o := by
  rw [thresholdKL_lowerENN_def, thresholdKL_upperENN_def]; split_ifs
  · exact ENNReal.ofReal_le_ofReal (thresholdKL_lower_le_upper hV hΛ hw hμ_s hμ_o hCs)
  · exact le_rfl

private lemma optLWOQuad_at_thresholds {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hLW : optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4) :
    optLWOQuad V Λ (thresholdKL_lower V Λ w_s μ_s μ_o) μ_o = optLWS V Λ w_s μ_s ∧
      optLWOQuad V Λ (thresholdKL_upper V Λ w_s μ_s μ_o) μ_o = optLWS V Λ w_s μ_s := by
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hlow_pos := thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs
  have hupp_ge := barK_le_thresholdKL_upper hV hΛ hw hμ_s hμ_o hCs
  refine ⟨?_, ?_⟩
  · rw [optLWOQuad_eq_of_le hV hΛ hlow_pos hμ_o (thresholdKL_lower_le_barK hV hΛ),
      thresholdKL_lower_def]; dsimp only; simp only [hLW, ↓reduceIte]
    generalize Real.sqrt (V * Λ + 1) = s at hs ⊢; field_simp
  · obtain ⟨hLL_pos, hLL_eq⟩ := quad1_root (optLWS_pos_of_ge hΛ hw hμ_s hCs)
    rw [optLWOQuad_eq_of_ge hΛ ((barK_pos hV hΛ hμ_o).trans_le hupp_ge) hμ_o hupp_ge,
      thresholdKL_upper_def]; dsimp only; simp only [hLW, ↓reduceIte]
    rwa [barLo_at_pool hΛ hμ_o hLL_pos]

/-- On-demand service strictly improves labor welfare iff `K ∈ (thresholdKL_lower, upper)`. -/
theorem optLWS_lt_optLWOQuad_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optLWS V Λ w_s μ_s < optLWOQuad V Λ K μ_o ↔
      thresholdKL_lower V Λ w_s μ_s μ_o < K ∧ K < thresholdKL_upper V Λ w_s μ_s μ_o := by
  by_cases hLW : optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
  · obtain ⟨heq₁, heq₂⟩ := optLWOQuad_at_thresholds hV hΛ hw hμ_s hμ_o hCs hLW
    exact tent_lt_iff (fun _ h1 _ h2 h12 ↦ optLWOQuad_strictMono_K_le hV hΛ hμ_o h1.1 h12 h2.2)
      (fun _ h1 _ _ h12 ↦ optLWOQuad_strictAnti_K_ge hV hΛ hμ_o h1 h12)
      (thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs) (thresholdKL_lower_le_barK hV hΛ)
      (barK_le_thresholdKL_upper hV hΛ hw hμ_s hμ_o hCs) heq₁ heq₂ hK
  · rw [thresholdKL_lower_def, thresholdKL_upper_def]; dsimp only; simp only [hLW, ↓reduceIte]
    exact ⟨fun h ↦ absurd h (not_lt.mpr
      ((optLWOQuad_le_max hV hΛ hK hμ_o).trans (not_le.mp hLW).le)),
      fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) (lt_irrefl _)⟩
/-- Real-valued characterization of `optLWS ≤ optLWOQuad` when `optLWS ≤ LW_max`. -/
theorem optLWS_le_optLWOQuad_iff_of_le {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hLW : optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4) :
    optLWS V Λ w_s μ_s ≤ optLWOQuad V Λ K μ_o ↔
      thresholdKL_lower V Λ w_s μ_s μ_o ≤ K ∧ K ≤ thresholdKL_upper V Λ w_s μ_s μ_o := by
  obtain ⟨heq₁, heq₂⟩ := optLWOQuad_at_thresholds hV hΛ hw hμ_s hμ_o hCs hLW
  exact tent_le_iff (fun _ h1 _ h2 h12 ↦ optLWOQuad_strictMono_K_le hV hΛ hμ_o h1.1 h12 h2.2)
    (fun _ h1 _ _ h12 ↦ optLWOQuad_strictAnti_K_ge hV hΛ hμ_o h1 h12)
    (thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs) (thresholdKL_lower_le_barK hV hΛ)
    (barK_le_thresholdKL_upper hV hΛ hw hμ_s hμ_o hCs) heq₁ heq₂ hK
/-- Extended `[0, ∞]` characterization of `optLWS < optLWOQuad`. -/
theorem optLWS_lt_optLWOQuad_iff_enn {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optLWS V Λ w_s μ_s < optLWOQuad V Λ K μ_o ↔
      thresholdKL_lowerENN V Λ w_s μ_s μ_o < ENNReal.ofReal K ∧
        ENNReal.ofReal K < thresholdKL_upperENN V Λ w_s μ_s μ_o := by
  rw [optLWS_lt_optLWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs,
    thresholdKL_lowerENN_def, thresholdKL_upperENN_def]; split_ifs with hLW
  · have hupp_pos := (thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs).trans_le
      (thresholdKL_lower_le_upper hV hΛ hw hμ_s hμ_o hCs)
    rw [ENNReal.ofReal_lt_ofReal_iff hK, ENNReal.ofReal_lt_ofReal_iff hupp_pos]
  · rw [thresholdKL_lower_def, thresholdKL_upper_def]; dsimp only; simp only [hLW, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2) (lt_irrefl _),
      fun ⟨h1, _⟩ ↦ absurd h1 (not_lt.mpr le_top)⟩
/-- Extended `[0, ∞]` characterization of weak labor-welfare dominance `optLWS ≤ optLWOQuad`. -/
theorem optLWS_le_optLWOQuad_iff_enn {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optLWS V Λ w_s μ_s ≤ optLWOQuad V Λ K μ_o ↔
      thresholdKL_lowerENN V Λ w_s μ_s μ_o ≤ ENNReal.ofReal K ∧
        ENNReal.ofReal K ≤ thresholdKL_upperENN V Λ w_s μ_s μ_o := by
  rw [thresholdKL_lowerENN_def, thresholdKL_upperENN_def]; split_ifs with hLW
  · have hupp_pos := (thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs).trans_le
      (thresholdKL_lower_le_upper hV hΛ hw hμ_s hμ_o hCs)
    rw [ENNReal.ofReal_le_ofReal_iff hK.le, ENNReal.ofReal_le_ofReal_iff hupp_pos.le]
    exact optLWS_le_optLWOQuad_iff_of_le hV hΛ hK hw hμ_s hμ_o hCs hLW
  · exact ⟨fun h ↦ absurd h (not_le.mpr ((optLWOQuad_le_max hV hΛ hK hμ_o).trans_lt
      (not_le.mp hLW))), fun ⟨h1, _⟩ ↦ absurd (top_le_iff.mp h1) ENNReal.ofReal_ne_top⟩
/-- Extended `[0, ∞]` characterization of `optLWOQuad ≤ optLWS`. -/
theorem optLWOQuad_le_optLWS_iff_enn {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    optLWOQuad V Λ K μ_o ≤ optLWS V Λ w_s μ_s ↔
      ENNReal.ofReal K ≤ thresholdKL_lowerENN V Λ w_s μ_s μ_o ∨
        thresholdKL_upperENN V Λ w_s μ_s μ_o ≤ ENNReal.ofReal K := by
  rw [← not_lt, optLWS_lt_optLWOQuad_iff_enn hV hΛ hK hw hμ_s hμ_o hCs,
    not_and_or, not_lt, not_lt]

/-- Quasiconcavity of `thresholdKL_lower` on `{w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}`. -/
theorem thresholdKL_lower_quasiconcaveOn_Ioc {V Λ μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) : QuasiconcaveOn ℝ {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
      (fun w_s ↦ thresholdKL_lower V Λ w_s μ_s μ_o) := by
  let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
  let φ₁ : ℝ → ℝ := fun y ↦ if y ≤ LW_max then
    8 * Λ ^ 2 * y / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4) else barK V Λ μ_o
  rw [show (fun w_s ↦ thresholdKL_lower V Λ w_s μ_s μ_o) = fun w_s ↦ φ₁ (optLWS V Λ w_s μ_s) from
    funext fun w_s ↦ thresholdKL_lower_def V Λ w_s μ_s μ_o]
  refine quasiconcaveOn_comp_monotoneOn (optLWS_quasiconcaveOn_Ioc hΛ hμ_s)
    (fun w hw ↦ optLWS_pos_of_ge hΛ hw.1 hμ_s hw.2.2) fun y₁ _ y₂ _ hy ↦ ?_
  dsimp only [φ₁]; split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
  · rw [barK_eq_div_pow4 hV hΛ]
    exact div_le_div_of_nonneg_right (by dsimp [LW_max] at h1; nlinarith) (by positivity)
  · linarith
  · exact le_rfl
/-- Quasiconvexity of `thresholdKL_upper` on `{w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}`. -/
theorem thresholdKL_upper_quasiconvexOn_Ioc {V Λ μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) :
    QuasiconvexOn ℝ {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
      (fun w_s ↦ thresholdKL_upper V Λ w_s μ_s μ_o) := by
  let LW_max := Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4
  let L_fn : ℝ → ℝ := fun y ↦ (Real.sqrt (1 + 16 * y) - 1) / 2
  let φ₂ : ℝ → ℝ := fun y ↦
    if y ≤ LW_max then 2 * Λ ^ 2 * (1 + L_fn y) / (μ_o ^ 2 * (L_fn y) ^ 3) else barK V Λ μ_o
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  rw [show (fun w_s ↦ thresholdKL_upper V Λ w_s μ_s μ_o) = fun w_s ↦ φ₂ (optLWS V Λ w_s μ_s) from
    funext fun w_s ↦ thresholdKL_upper_def V Λ w_s μ_s μ_o]
  refine quasiconvexOn_comp_antitoneOn (optLWS_quasiconcaveOn_Ioc hΛ hμ_s)
    (fun w hw ↦ optLWS_pos_of_ge hΛ hw.1 hμ_s hw.2.2) fun y₁ hy₁ y₂ _ hy ↦ ?_
  dsimp only [φ₂]; split_ifs with h2 h1 h1
  · exact pool_le_pool_of_le hΛ hμ_o (quad1_root (mem_Ioi.mp hy₁)).1
      (by dsimp [L_fn]; linarith [Real.sqrt_le_sqrt (by linarith : 1 + 16 * y₁ ≤ 1 + 16 * y₂)])
  · linarith
  · obtain ⟨hL_pos, hL_eq⟩ := quad1_root (mem_Ioi.mp hy₁)
    have hle_s : L_fn y₁ ≤ Real.sqrt (V * Λ + 1) - 1 := le_of_mul_add_le 1 hs.le zero_le_one
      (by dsimp [L_fn, LW_max] at hL_eq h1 ⊢; linarith)
    exact pool_at_sqrt V Λ μ_o ▸ pool_le_pool_of_le hΛ hμ_o hL_pos hle_s
  · exact le_rfl

/-- Under uniform contractor-pool interiority, `profitRatioSOExact ≤ 1 ↔ thresholdKF ≤ K`. -/
theorem profitRatioSOExact_le_one_iff_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    profitRatioSOExact V Λ K w_s μ_s μ_o ≤ 1 ↔ thresholdKF V Λ w_s μ_s μ_o ≤ K :=
  profitRatioSOExact_eq_of_cond hV hΛ hK hμ_o hcond ▸
    profitRatioSO_le_one_iff hV hΛ hK hw hμ_s hμ_o hCs
/-- Under uniform contractor-pool interiority, `optSWS < optSWO ↔ thresholdKS < K`. -/
theorem optSWS_lt_optSWO_iff_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optSWS V Λ w_s μ_s < optSWO V Λ K μ_o ↔ thresholdKS V Λ w_s μ_s μ_o < K :=
  optSWO_eq_optSWOQuad_of_le hV hΛ hK hμ_o (optStaffO_le_K_of_cond hV hΛ hK hμ_o hcond) ▸
    optSWS_lt_optSWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs
/-- Under uniform contractor-pool interiority, `optSWS ≤ optSWO ↔ thresholdKS ≤ K`. -/
theorem optSWS_le_optSWO_iff_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optSWS V Λ w_s μ_s ≤ optSWO V Λ K μ_o ↔ thresholdKS V Λ w_s μ_s μ_o ≤ K :=
  optSWO_eq_optSWOQuad_of_le hV hΛ hK hμ_o (optStaffO_le_K_of_cond hV hΛ hK hμ_o hcond) ▸
    optSWS_le_optSWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs
/-- Under uniform contractor-pool interiority, `optLWS < optLWO` iff `K ∈ (lower, upper)`. -/
theorem optLWS_lt_optLWO_iff_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optLWS V Λ w_s μ_s < optLWO V Λ K μ_o ↔
      thresholdKL_lower V Λ w_s μ_s μ_o < K ∧ K < thresholdKL_upper V Λ w_s μ_s μ_o :=
  optLWO_eq_optLWOQuad_of_le hV hΛ hK hμ_o (optStaffO_le_K_of_cond hV hΛ hK hμ_o hcond) ▸
    optLWS_lt_optLWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs
/-- Under uniform contractor-pool interiority, `optLWS ≤ optLWO` iff `K ∈ [lowerENN, upperENN]`. -/
theorem optLWS_le_optLWO_iff_enn_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optLWS V Λ w_s μ_s ≤ optLWO V Λ K μ_o ↔
      thresholdKL_lowerENN V Λ w_s μ_s μ_o ≤ ENNReal.ofReal K ∧
        ENNReal.ofReal K ≤ thresholdKL_upperENN V Λ w_s μ_s μ_o :=
  optLWO_eq_optLWOQuad_of_le hV hΛ hK hμ_o (optStaffO_le_K_of_cond hV hΛ hK hμ_o hcond) ▸
    optLWS_le_optLWOQuad_iff_enn hV hΛ hK hw hμ_s hμ_o hCs

/-- Strict threshold ordering `thresholdKF < thresholdKC_upper` across the active regime. -/
theorem thresholdKF_lt_thresholdKC_upper {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    thresholdKF V Λ w_s μ_s μ_o < thresholdKC_upper V Λ w_s μ_s μ_o := by
  rw [thresholdKF_def]; dsimp only; split_ifs with hVle hpi_le
  · exact (barK_pos hV hΛ hμ_o).trans_le (barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs)
  · have hKF_le_barK : 4 * Λ ^ 2 * optProfitS V Λ w_s μ_s /
        (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4) ≤ barK V Λ μ_o := by
      rw [barK_eq_div_pow4 hV hΛ]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    exact hKF_le_barK.trans_lt (barK_lt_thresholdKC_upper hΛ hw hμ_s hμ_o (not_le.mp hVle))
  · obtain ⟨hLF_pos, hLF_eq⟩ := quad3_root
      (mul_pos (by norm_num : (0 : ℝ) < 8) (mul_pos hΛ (barCs_pos hΛ hw hμ_s)))
    rw [show 8 * (Λ * barCs Λ w_s μ_s) = 8 * Λ * barCs Λ w_s μ_s by ring] at hLF_pos hLF_eq
    set L_F := (Real.sqrt (9 + 8 * Λ * barCs Λ w_s μ_s) - 3) / 2
    obtain ⟨hu_pos, hbar_eq⟩ := barCs_mul_eq_sq hΛ hw hμ_s; set u := Real.sqrt (w_s * Λ / μ_s)
    have hu_lt_LF : u < L_F := lt_of_not_ge fun hge ↦ by nlinarith [sq_pos_of_pos hu_pos]
    rw [thresholdKC_upper_def, show 2 * optCSS V Λ w_s μ_s = u by
      rw [optCSS_eq_of_ge hΛ hw hμ_s hCs]; dsimp [u]; ring]
    exact pool_strictAnti hΛ hμ_o hu_pos hu_lt_LF
/-- Real-valued characterization of System O incentive coordination when `optLWS ≤ LW_max`. -/
theorem incentive_coordination_onDemand_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V)
    (hLW : optLWS V Λ w_s μ_s ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4) :
    (optProfitS V Λ w_s μ_s ≤ optProfitOQuad V Λ K μ_o ∧
      optLWS V Λ w_s μ_s ≤ optLWOQuad V Λ K μ_o ∧ optCSS V Λ w_s μ_s ≤ optCSO V Λ K μ_o ∧
      optSWS V Λ w_s μ_s ≤ optSWOQuad V Λ K μ_o) ↔
      max (max (thresholdKF V Λ w_s μ_s μ_o) (thresholdKS V Λ w_s μ_s μ_o))
          (max (thresholdKL_lower V Λ w_s μ_s μ_o) (thresholdKC_lower V Λ w_s μ_s μ_o)) ≤ K ∧
      K ≤ min (thresholdKL_upper V Λ w_s μ_s μ_o) (thresholdKC_upper V Λ w_s μ_s μ_o) := by
  rw [← div_le_one (optProfitOQuad_pos hV hΛ hK hμ_o), ← profitRatioSO_def,
    profitRatioSO_le_one_iff hV hΛ hK hw hμ_s hμ_o hCs,
    optLWS_le_optLWOQuad_iff_of_le hV hΛ hK hw hμ_s hμ_o hCs hLW,
    optCSS_le_optCSO_iff hV hΛ hK hw hμ_s hμ_o hCs,
    optSWS_le_optSWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs]; simp only [max_le_iff, le_min_iff]; tauto
/-- Unconditional `[0, ∞]` characterization of all-party incentive coordination under System O. -/
theorem incentive_coordination_onDemand_iff_enn {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    (optProfitS V Λ w_s μ_s ≤ optProfitOQuad V Λ K μ_o ∧
      optLWS V Λ w_s μ_s ≤ optLWOQuad V Λ K μ_o ∧ optCSS V Λ w_s μ_s ≤ optCSO V Λ K μ_o ∧
      optSWS V Λ w_s μ_s ≤ optSWOQuad V Λ K μ_o) ↔
      max (max (ENNReal.ofReal (thresholdKF V Λ w_s μ_s μ_o))
               (ENNReal.ofReal (thresholdKS V Λ w_s μ_s μ_o)))
          (max (thresholdKL_lowerENN V Λ w_s μ_s μ_o)
               (ENNReal.ofReal (thresholdKC_lower V Λ w_s μ_s μ_o))) ≤ ENNReal.ofReal K ∧
      ENNReal.ofReal K ≤ min (thresholdKL_upperENN V Λ w_s μ_s μ_o)
        (ENNReal.ofReal (thresholdKC_upper V Λ w_s μ_s μ_o)) := by
  have hKC_upp :=
    ((barK_pos hV hΛ hμ_o).trans_le (barK_le_thresholdKC_upper hΛ hw hμ_s hμ_o hCs)).le
  rw [← div_le_one (optProfitOQuad_pos hV hΛ hK hμ_o), ← profitRatioSO_def,
    profitRatioSO_le_one_iff hV hΛ hK hw hμ_s hμ_o hCs,
    optLWS_le_optLWOQuad_iff_enn hV hΛ hK hw hμ_s hμ_o hCs,
    optCSS_le_optCSO_iff hV hΛ hK hw hμ_s hμ_o hCs,
    optSWS_le_optSWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs]
  simp only [max_le_iff, le_min_iff, ENNReal.ofReal_le_ofReal_iff hK.le,
    ENNReal.ofReal_le_ofReal_iff hKC_upp]; tauto
/-- Extended `[0, ∞]` characterization of all-party incentive coordination under System S. -/
theorem incentive_coordination_standard_iff_enn {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    (optProfitOQuad V Λ K μ_o ≤ optProfitS V Λ w_s μ_s ∧
      optLWOQuad V Λ K μ_o ≤ optLWS V Λ w_s μ_s ∧ optCSO V Λ K μ_o ≤ optCSS V Λ w_s μ_s ∧
      optSWOQuad V Λ K μ_o ≤ optSWS V Λ w_s μ_s) ↔
      ENNReal.ofReal K ≤ min (min (ENNReal.ofReal (thresholdKF V Λ w_s μ_s μ_o))
        (ENNReal.ofReal (thresholdKS V Λ w_s μ_s μ_o))) (min (thresholdKL_lowerENN V Λ w_s μ_s μ_o)
          (ENNReal.ofReal (thresholdKC_lower V Λ w_s μ_s μ_o))) := by
  have hKF : optProfitOQuad V Λ K μ_o ≤ optProfitS V Λ w_s μ_s ↔
      K ≤ thresholdKF V Λ w_s μ_s μ_o := by
    rw [← not_lt, ← div_lt_one (optProfitOQuad_pos hV hΛ hK hμ_o), ← profitRatioSO_def,
      profitRatioSO_lt_one_iff hV hΛ hK hw hμ_s hμ_o hCs, not_lt]
  rw [hKF, optLWOQuad_le_optLWS_iff_enn hV hΛ hK hw hμ_s hμ_o hCs,
    show (optCSO V Λ K μ_o ≤ optCSS V Λ w_s μ_s) ↔
        K ≤ thresholdKC_lower V Λ w_s μ_s μ_o ∨ thresholdKC_upper V Λ w_s μ_s μ_o ≤ K by
      rw [← not_lt, optCSS_lt_optCSO_iff hV hΛ hK hw hμ_s hμ_o hCs, not_and_or, not_lt, not_lt],
    show (optSWOQuad V Λ K μ_o ≤ optSWS V Λ w_s μ_s) ↔ K ≤ thresholdKS V Λ w_s μ_s μ_o by
      rw [← not_lt, optSWS_lt_optSWOQuad_iff hV hΛ hK hw hμ_s hμ_o hCs, not_lt]]
  simp only [le_min_iff, ENNReal.ofReal_le_ofReal_iff (thresholdKF_nonneg hV hΛ hw hμ_s hμ_o),
    ENNReal.ofReal_le_ofReal_iff (thresholdKS_pos hV hΛ hw hμ_s hμ_o hCs).le,
    ENNReal.ofReal_le_ofReal_iff (optCSO_at_thresholds hV hΛ hw hμ_s hμ_o hCs).1.le]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨⟨h1, h4⟩, ⟨h2, h3⟩⟩ ↦ ⟨h1, Or.inl h2, Or.inl h3, h4⟩⟩
  have hK_KC := h3.resolve_right
    (not_le.mpr (h1.trans_lt (thresholdKF_lt_thresholdKC_upper hV hΛ hw hμ_s hμ_o hCs)))
  have hCs_lt : barCs Λ w_s μ_s < V := lt_of_not_ge fun hge ↦ by
    have h0 : thresholdKF V Λ w_s μ_s μ_o = 0 := by rw [thresholdKF_def]; simp [hge]
    linarith
  have hK_lt_upp : ENNReal.ofReal K < thresholdKL_upperENN V Λ w_s μ_s μ_o := by
    rw [thresholdKL_upperENN_def]; split_ifs
    · have hlt := (hK_KC.trans_lt (thresholdKC_lower_lt_barK hV hΛ hw hμ_s hμ_o hCs_lt)).trans_le
        (barK_le_thresholdKL_upper hV hΛ hw hμ_s hμ_o hCs)
      exact (ENNReal.ofReal_lt_ofReal_iff (hK.trans hlt)).mpr hlt
    · exact ENNReal.ofReal_lt_top
  exact ⟨⟨h1, h4⟩, ⟨h2.resolve_right (not_le.mpr hK_lt_upp), hK_KC⟩⟩
/-- Unconditional real-valued characterization of System S incentive coordination. -/
theorem incentive_coordination_standard_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμ_s : 0 < μ_s) (hμ_o : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    (optProfitOQuad V Λ K μ_o ≤ optProfitS V Λ w_s μ_s ∧
      optLWOQuad V Λ K μ_o ≤ optLWS V Λ w_s μ_s ∧ optCSO V Λ K μ_o ≤ optCSS V Λ w_s μ_s ∧
      optSWOQuad V Λ K μ_o ≤ optSWS V Λ w_s μ_s) ↔
      K ≤ min (min (thresholdKF V Λ w_s μ_s μ_o) (thresholdKS V Λ w_s μ_s μ_o))
              (min (thresholdKL_lower V Λ w_s μ_s μ_o) (thresholdKC_lower V Λ w_s μ_s μ_o)) := by
  rw [incentive_coordination_standard_iff_enn hV hΛ hK hw hμ_s hμ_o hCs]
  simp only [le_min_iff, ENNReal.ofReal_le_ofReal_iff (thresholdKF_nonneg hV hΛ hw hμ_s hμ_o),
    ENNReal.ofReal_le_ofReal_iff (thresholdKS_pos hV hΛ hw hμ_s hμ_o hCs).le,
    ENNReal.ofReal_le_ofReal_iff (optCSO_at_thresholds hV hΛ hw hμ_s hμ_o hCs).1.le]
  rw [thresholdKL_lowerENN_def]; split_ifs with hLW
  · rw [ENNReal.ofReal_le_ofReal_iff (thresholdKL_lower_pos hV hΛ hw hμ_s hμ_o hCs).le]
  · refine ⟨fun ⟨h14, ⟨_, h3⟩⟩ ↦ ⟨h14, ⟨?_, h3⟩⟩, fun ⟨h14, ⟨_, h3⟩⟩ ↦ ⟨h14, ⟨le_top, h3⟩⟩⟩
    rw [thresholdKL_lower_def]; dsimp only; simp only [hLW, ↓reduceIte]
    exact h3.trans (thresholdKC_lower_le_barK hV hΛ hw hμ_s hCs)

end Papers.arxiv_2411_06793
