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

public import Papers.arxiv_2411_06793.SystemO
public import Papers.arxiv_2411_06793.SystemS
public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# System O Newsvendor Staffing, Uniqueness, and Welfare Characterizations

Formalizes the System O and unconditional System S newsvendor staffing formulas, global
uniqueness of the System O optimal policy, uniform contractor-pool interiority, exact optimal
consumer surplus, labor welfare, and social welfare characterizations for System O, and
monotonicity and concavity properties of System S optimal welfare in Lu, Weng, and Xiao
(*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*,
`arXiv:2411.06793`), under standard Lean axioms.

## Main declarations

- `optStaffO_eq_newsvendor`, `optStaffS_eq_newsvendor_all`: newsvendor staffing structure for
  self-scheduled contractors and employees.
- `unique_optOQuad`, `unique_optO_of_le`, `optStaffO_le_K_of_cond`: global uniqueness of the
  optimal System O policy and uniform sufficiency for `optStaffO ≤ K`.
- `optCSO`, `optLWO`, `optLWOQuad`, `optSWO`, `optSWOQuad`: System O optimal consumer surplus,
  labor welfare, and social welfare, with branch closed forms, monotonicity, bounds, and limits.
- `optCSS_strictMono_w_s`, `optSWS_strictAnti_w_s`, `optLWS_concaveOn_Ioc`,
  `optLWS_quasiconcaveOn_Ioc`: wage comparative statics and concavity of System S welfare.

## Source correspondence

- Corollary `cor-staff` (`main.tex:539-545`, `1355-1361`), Proposition `O-only` uniqueness and
  interiority (`main.tex:494-529`, `1277-1350`), and Proof of Theorem `thm-compare-LW-CS`
  (`main.tex:1425-1476`) of `arXiv:2411.06793`.

## Formalization notes

- Optimal labor welfare `optLWO` and social welfare `optSWO` coincide with `optLWOQuad` and
  `optSWOQuad` under contractor-pool interiority `optStaffO ≤ K`, whereas `optCSO` admits its
  closed form unconditionally; System S labor welfare concavity holds on `w_s ∈ (0, 1]` with
  `barCs Λ w_s μ_s ≤ V`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

private lemma barLo_at_barK {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    barLo Λ (barK V Λ μ_o) μ_o = Real.sqrt (V * Λ + 1) - 1 := by
  have hs : 0 < Real.sqrt (V * Λ + 1) - 1 := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  refine (barLo_unique hΛ (barK_pos hV hΛ hμ) hμ hs ?_).symm
  rw [barK_def, show 1 + (Real.sqrt (V * Λ + 1) - 1) = Real.sqrt (V * Λ + 1) from by ring]
  have hne : Real.sqrt (V * Λ + 1) ≠ 0 := by linarith
  have hsne : Real.sqrt (V * Λ + 1) - 1 ≠ 0 := hs.ne'
  field_simp

/-! ### Newsvendor Staffing Identities -/

/-- Optimal contractor staffing in System O decomposes into mean load plus safety capacity. -/
theorem optStaffO_eq_newsvendor {V Λ K μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    optStaffO V Λ K μ_o =
      optLamO V Λ K μ_o / μ_o +
        Real.sqrt (optLamO V Λ K μ_o /
          (μ_o * (optWageO V Λ K μ_o * optLamO V Λ K μ_o / optStaffO V Λ K μ_o) *
            max (2 * barK V Λ μ_o / K) 2)) := by
  have hlam := optLamO_pos hV hΛ hK hμ; have hL := optQueueLenO_pos hV hΛ hK hμ
  have hW := optWaitO_pos hV hΛ hK hμ; have hk := optStaffO_pos hV hΛ hK hμ
  have hstaff_split : optStaffO V Λ K μ_o =
      optLamO V Λ K μ_o / μ_o + 1 / (μ_o * optWaitO V Λ K μ_o) := by
    rw [optStaffO_def, optWaitO_def]; field_simp; ring
  have hwage_simp : optWageO V Λ K μ_o * optLamO V Λ K μ_o / optStaffO V Λ K μ_o =
      optStaffO V Λ K μ_o / K := by rw [optWageO_def]; field_simp
  rw [hwage_simp]; conv_lhs => rw [hstaff_split]
  congr 1; rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (μ_o * optWaitO V Λ K μ_o))]; congr 1
  rcases le_or_gt (barK V Λ μ_o) K with hge | hlt
  · have hmax : max (2 * barK V Λ μ_o / K) 2 = 2 :=
      max_eq_right ((div_le_iff₀ hK).mpr (by linarith))
    have ha := barLo_pos hΛ hK hμ
    have haeq : K * μ_o ^ 2 * (barLo Λ K μ_o) ^ 3 = 2 * Λ ^ 2 * (1 + barLo Λ K μ_o) := by
      have h1 := barLo_eq hΛ hK hμ
      rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at h1; linarith
    simp only [hmax, optWaitO_eq_of_ge hge, optStaffO_eq_of_ge hge, optLamO_def, hge,
      ↓reduceIte]
    field_simp; linarith [haeq]
  · have hnb : ¬ barK V Λ μ_o ≤ K := not_le.mpr hlt
    have hmax : max (2 * barK V Λ μ_o / K) 2 = 2 * barK V Λ μ_o / K :=
      max_eq_left ((le_div_iff₀ hK).mpr (by linarith))
    have hbk := barK_pos hV hΛ hμ
    have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
    have hs1 : 0 < Real.sqrt (V * Λ + 1) := by linarith
    simp only [hmax, optWaitO_eq_barK_of_le hV hΛ hμ hlt.le,
      optStaffO_eq_of_le hV hΛ hμ hlt.le, optLamO_def, hnb, ↓reduceIte]
    rw [barK_def]; field_simp

/-- Unconditional System S newsvendor staffing identity across active and shutdown regimes. -/
theorem optStaffS_eq_newsvendor_all (V Λ w_s μ_s : ℝ) :
    optStaffS V Λ w_s μ_s =
      optLamS V Λ w_s μ_s / μ_s + Real.sqrt (optLamS V Λ w_s μ_s / (μ_s * w_s)) := by
  by_cases hV : barCs Λ w_s μ_s ≤ V
  · exact optStaffS_eq_newsvendor hV
  · simp [optStaffS_def, optLamS_def, hV]

/-! ### Global Uniqueness of Optimal System O Policy and Uniform Interiority -/

private lemma quad_opt_eq_of_le_barK {V Λ K μ_o p_o lam_o L_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o)
    (hlam_pos : 0 < lam_o) (hLpos : 0 < L_o) (hp_le : p_o ≤ V - L_o / Λ)
    (hopt : p_o * lam_o - lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
      K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2)) :
    lam_o = optLamO V Λ K μ_o ∧ L_o = optQueueLenO V Λ K μ_o ∧ p_o = V - L_o / Λ := by
  let s := Real.sqrt (V * Λ + 1)
  have hs1 : 1 < s := one_lt_sqrt_mul_add_one hV hΛ
  have hVL : V * Λ = s ^ 2 - 1 := by linarith [Real.sq_sqrt (by nlinarith : 0 ≤ V * Λ + 1)]
  have hrhs_pos : 0 < K * μ_o ^ 2 * (s - 1) ^ 4 / (4 * Λ ^ 2) :=
    div_pos (mul_pos (mul_pos hK (sq_pos_of_pos hμ)) (pow_pos (sub_pos.mpr hs1) 4))
      (by positivity)
  have hrev_le : p_o * lam_o ≤ lam_o * (V - L_o / Λ) := by
    linarith [mul_le_mul_of_nonneg_right hp_le hlam_pos.le]
  have hLlt : L_o < V * Λ := by
    by_contra hLV
    have h1 : V - L_o / Λ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hΛ]; exact not_lt.mp hLV
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam_pos.le h1,
      show 0 ≤ lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) by positivity]
  let A := (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2); let B := V - L_o / Λ
  have hA : 0 < A := by positivity
  have hQ_id : lam_o * (V - L_o / Λ) - lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
      B ^ 2 / (4 * A) - (2 * A * lam_o - B) ^ 2 / (4 * A) := by dsimp [A, B]; field_simp; ring
  have hBA : B ^ 2 / (4 * A) =
      K * μ_o ^ 2 / (4 * Λ ^ 2) * (L_o * (V * Λ - L_o) / (1 + L_o)) ^ 2 := by
    dsimp [A, B]; field_simp
  have hid : (s - 1) ^ 2 - L_o * (V * Λ - L_o) / (1 + L_o) = (1 + L_o - s) ^ 2 / (1 + L_o) := by
    have hden : 1 + L_o ≠ 0 := by linarith
    rw [hVL]; field_simp; ring
  have hboundL : L_o * (V * Λ - L_o) / (1 + L_o) ≤ (s - 1) ^ 2 := by
    linarith [show 0 ≤ (1 + L_o - s) ^ 2 / (1 + L_o) by positivity]
  have hL_nn : 0 ≤ L_o * (V * Λ - L_o) / (1 + L_o) :=
    div_nonneg (mul_nonneg hLpos.le (sub_nonneg.mpr hLlt.le)) (by linarith)
  have hBA_le : B ^ 2 / (4 * A) ≤ K * μ_o ^ 2 * (s - 1) ^ 4 / (4 * Λ ^ 2) := by
    rw [hBA, show K * μ_o ^ 2 * (s - 1) ^ 4 / (4 * Λ ^ 2) =
      K * μ_o ^ 2 / (4 * Λ ^ 2) * ((s - 1) ^ 2) ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nn hboundL 2) (by positivity)
  have hsq_nn : 0 ≤ (2 * A * lam_o - B) ^ 2 / (4 * A) := by positivity
  have hp_eq : p_o = V - L_o / Λ := mul_right_cancel₀ hlam_pos.ne' (by linarith)
  have h2Alam : 2 * A * lam_o = B := by
    have h0 : (2 * A * lam_o - B) ^ 2 / (4 * A) = 0 := by linarith
    linarith [sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right (by positivity))]
  have hL_term_eq : L_o * (V * Λ - L_o) / (1 + L_o) = (s - 1) ^ 2 := by
    have hBA_eq : B ^ 2 / (4 * A) = K * μ_o ^ 2 / (4 * Λ ^ 2) * ((s - 1) ^ 2) ^ 2 := by
      linarith [show K * μ_o ^ 2 / (4 * Λ ^ 2) * ((s - 1) ^ 2) ^ 2 =
        K * μ_o ^ 2 * (s - 1) ^ 4 / (4 * Λ ^ 2) from by ring]
    rw [hBA] at hBA_eq
    exact (sq_eq_sq₀ hL_nn (sq_nonneg _)).mp
      (mul_left_cancel₀ (by positivity : K * μ_o ^ 2 / (4 * Λ ^ 2) ≠ 0) hBA_eq)
  have hL_s : L_o = s - 1 := by
    have hdiv0 : (1 + L_o - s) ^ 2 / (1 + L_o) = 0 := by linarith
    linarith [sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv0).resolve_right (by linarith))]
  have hlam_val : lam_o = K / barK V Λ μ_o * Λ := by
    have hB_val : B = s * (s - 1) / Λ := by dsimp [B]; rw [hL_s]; field_simp; linarith [hVL]
    have hA_val : A = s ^ 2 / (K * μ_o ^ 2 * (s - 1) ^ 2) := by
      dsimp [A]; rw [hL_s, show 1 + (s - 1) = s from by ring]
    have hs_ne : s - 1 ≠ 0 := (sub_pos.mpr hs1).ne'; have hs0_ne : s ≠ 0 := by linarith
    have hlam_div : lam_o = B / (2 * A) := by rw [eq_div_iff (mul_pos two_pos hA).ne']; linarith
    rw [hlam_div, hB_val, hA_val, barK_def, show Real.sqrt (V * Λ + 1) = s from rfl]; field_simp
  refine ⟨?_, ?_, hp_eq⟩
  · rw [optLamO_def]; split_ifs with hge
    · rw [le_antisymm hle hge] at hlam_val
      rw [hlam_val, div_self (barK_pos hV hΛ hμ).ne', one_mul]
    · exact hlam_val
  · rw [optQueueLenO_def]; split_ifs with hge
    · rw [le_antisymm hle hge, barLo_at_barK hV hΛ hμ]; exact hL_s
    · exact hL_s

private lemma quad_opt_eq_of_gt_barK {V Λ K μ_o p_o lam_o L_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) (hgt : barK V Λ μ_o < K)
    (hlam_pos : 0 < lam_o) (hlam_le : lam_o ≤ Λ) (hLpos : 0 < L_o)
    (hp_le : p_o ≤ V - L_o / Λ)
    (hopt : p_o * lam_o - lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
      Λ * (V - barCo Λ K μ_o)) :
    lam_o = optLamO V Λ K μ_o ∧ L_o = optQueueLenO V Λ K μ_o ∧ p_o = V - L_o / Λ := by
  have hq := quad_cost_ge_linear hΛ hK hμ hlam_pos.le hLpos
  have ha_pos : 0 < barLo Λ K μ_o := barLo_pos hΛ hK hμ
  have ha_lt : barLo Λ K μ_o < Real.sqrt (V * Λ + 1) - 1 :=
    barLo_at_barK hV hΛ hμ ▸ barLo_strictAnti_K hΛ hμ (barK_pos hV hΛ hμ) hgt
  have haeq := barLo_eq hΛ hK hμ
  have hCo : Λ * (V - barCo Λ K μ_o) = V * Λ - barLo Λ K μ_o * (3 + barLo Λ K μ_o) / 2 := by
    rw [barCo_def]; field_simp
  rw [hCo] at hopt; simp only [optLamO_def, optQueueLenO_def, hgt.le, ↓reduceIte]
  generalize barLo Λ K μ_o = a at ha_pos ha_lt haeq hq hopt ⊢
  have hsq_lt : (1 + a) ^ 2 < V * Λ + 1 :=
    (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)).trans_eq
      (Real.sq_sqrt (by nlinarith))
  have hVLa_pos : 0 < V * Λ - a * (2 + a) := by
    linarith [show (1 + a) ^ 2 = 1 + a * (2 + a) from by ring]
  have hrev_le : p_o * lam_o ≤ V * lam_o - lam_o * L_o / Λ := by
    linarith [mul_le_mul_of_nonneg_right hp_le hlam_pos.le,
      show (V - L_o / Λ) * lam_o = V * lam_o - lam_o * L_o / Λ from by ring]
  have hid : V * lam_o - (a * (3 + a) / 2 - a * (2 + a) * (1 - lam_o / Λ)) =
      V * Λ - a * (3 + a) / 2 - (V * Λ - a * (2 + a)) * (1 - lam_o / Λ) := by field_simp; ring
  have hrem_nn : 0 ≤ (V * Λ - a * (2 + a)) * (1 - lam_o / Λ) :=
    mul_nonneg hVLa_pos.le (sub_nonneg.mpr ((div_le_one hΛ).mpr hlam_le))
  have hp_eq : p_o = V - L_o / Λ := mul_right_cancel₀ hlam_pos.ne'
    (by linarith [show (V - L_o / Λ) * lam_o = V * lam_o - lam_o * L_o / Λ from by ring])
  have hlam_eq : lam_o = Λ := by
    have hrem0 : (V * Λ - a * (2 + a)) * (1 - lam_o / Λ) = 0 := by linarith
    have h1 : 1 - lam_o / Λ = 0 := (mul_eq_zero.mp hrem0).resolve_left hVLa_pos.ne'
    exact (div_eq_one_iff_eq hΛ.ne').mp (by linarith)
  have hcost_tight :
      L_o + Λ ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) = a * (3 + a) / 2 := by
    have htight : lam_o * L_o / Λ + lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
        a * (3 + a) / 2 - a * (2 + a) * (1 - lam_o / Λ) := by linarith
    rw [hlam_eq, div_self hΛ.ne', sub_self, mul_zero, sub_zero,
      mul_div_cancel_left₀ L_o hΛ.ne'] at htight; exact htight
  have hKeq : 1 / (K * μ_o ^ 2) = a ^ 3 / (2 * Λ ^ 2 * (1 + a)) := by
    rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at haeq
    rw [div_eq_div_iff (mul_pos hK (sq_pos_of_pos hμ)).ne' (by positivity), one_mul]; linarith
  have hL_eq : L_o = a := by
    have hrw : Λ ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
        a ^ 3 * (1 + L_o) ^ 2 / (2 * (1 + a) * L_o ^ 2) := by
      rw [show Λ ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) =
        (Λ ^ 2 * (1 + L_o) ^ 2 / L_o ^ 2) * (1 / (K * μ_o ^ 2)) from by ring, hKeq]; field_simp
    rw [hrw] at hcost_tight
    have hdiff0 : (L_o - a) ^ 2 * (2 * (1 + a) * L_o + a) / (2 * (1 + a) * L_o ^ 2) = 0 := by
      rw [show (L_o - a) ^ 2 * (2 * (1 + a) * L_o + a) / (2 * (1 + a) * L_o ^ 2) =
        L_o + a ^ 3 * (1 + L_o) ^ 2 / (2 * (1 + a) * L_o ^ 2) - a * (3 + a) / 2 from by
          field_simp; ring]; linarith
    have hpoly0 := (div_eq_zero_iff.mp hdiff0).resolve_right (by positivity)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hpoly0).resolve_right (by positivity))]
  exact ⟨hlam_eq, hL_eq, hp_eq⟩

/-- Any feasible policy in `IsFeasibleOQuad` achieving `optProfitOQuad` equals the closed-form
optimal tuple. -/
theorem unique_optOQuad {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hfeas : IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o)
    (hopt : profitO p_o w_o lam_o = optProfitOQuad V Λ K μ_o) :
    lam_o = optLamO V Λ K μ_o ∧ W_o = optWaitO V Λ K μ_o ∧
      p_o = optPriceO V Λ K μ_o ∧ k_o = optStaffO V Λ K μ_o ∧
      w_o = optWageO V Λ K μ_o := by
  rw [optProfitOQuad_eq hV hΛ hK hμ] at hopt
  have hpos := optProfitOFormula_pos hV hΛ hK hμ
  rcases isFeasibleOQuad_iff.mp hfeas with ⟨_, hk, hlamk, hW, hlam, hsq⟩ | ⟨_, hlam0, _, _, _⟩
  · have hlam_pos : 0 < lam_o := by
      by_contra hcon
      have h0 : lam_o = 0 := le_antisymm (not_lt.mp hcon) (hlam ▸ arrivalRateS_nonneg hΛ.le)
      rw [h0, zero_mul, zero_mul] at hsq; exact hk.ne' (sq_eq_zero_iff.mp hsq)
    have hWpos : 0 < W_o := hW ▸ leadTime_pos hlamk
    have hlam_le : lam_o ≤ Λ := hlam ▸ arrivalRateS_le hΛ.le
    rw [arrivalRateS_eq_of_pos hWpos] at hlam
    have hmin_pos : 0 < min ((V - p_o) / W_o) 1 := by
      by_contra hcon; rw [max_eq_left (not_lt.mp hcon), mul_zero] at hlam; linarith
    have hp_le : p_o ≤ V - (lam_o * W_o) / Λ := by
      have hdiv : lam_o / Λ ≤ (V - p_o) / W_o := by
        rw [show lam_o / Λ = min ((V - p_o) / W_o) 1 from by
          rw [hlam, max_eq_right hmin_pos.le]; field_simp]
        exact min_le_left _ _
      linarith [(le_div_iff₀ hWpos).mp hdiv,
        show lam_o / Λ * W_o = (lam_o * W_o) / Λ from by ring]
    have hLpos : 0 < lam_o * W_o := mul_pos hlam_pos hWpos
    have hk_eq : k_o = (1 + lam_o * W_o) * lam_o / (μ_o * (lam_o * W_o)) := by
      have heq : 1 = (k_o * μ_o - lam_o) * W_o := by
        rw [← show W_o⁻¹ = k_o * μ_o - lam_o from by rw [hW, leadTime_def, inv_inv],
          inv_mul_cancel₀ hWpos.ne']
      field_simp; linarith
    have hw_eq : w_o = k_o ^ 2 / (lam_o * K) := by
      rw [eq_div_iff (mul_pos hlam_pos hK).ne']; linarith
    have hprof_eq : profitO p_o w_o lam_o =
        p_o * lam_o -
          lam_o ^ 2 * (1 + lam_o * W_o) ^ 2 / (K * μ_o ^ 2 * (lam_o * W_o) ^ 2) := by
      rw [profitO_def, hw_eq, hk_eq]; field_simp
    have hmain : lam_o = optLamO V Λ K μ_o ∧ lam_o * W_o = optQueueLenO V Λ K μ_o ∧
        p_o = V - (lam_o * W_o) / Λ := by
      rcases le_or_gt K (barK V Λ μ_o) with hle | hgt
      · rw [hprof_eq, ← optProfitOQuad_eq hV hΛ hK hμ,
          optProfitOQuad_eq_of_le hV hΛ hK hμ hle] at hopt
        exact quad_opt_eq_of_le_barK hV hΛ hK hμ hle hlam_pos hLpos hp_le hopt
      · simp only [optProfitOFormula_def, hgt.le, ↓reduceIte] at hopt; rw [hprof_eq] at hopt
        exact quad_opt_eq_of_gt_barK hV hΛ hK hμ hgt hlam_pos hlam_le hLpos hp_le hopt
    rcases hmain with ⟨hlam_opt, hL_opt, hp_opt⟩
    refine ⟨hlam_opt, by rw [optWaitO_def, ← hL_opt, ← hlam_opt]; field_simp,
      by rw [optPriceO_def, ← hL_opt, hp_opt],
      by rw [optStaffO_def, ← hL_opt, ← hlam_opt, hk_eq], ?_⟩
    rw [optWageO_def, ← show k_o = optStaffO V Λ K μ_o from by
      rw [optStaffO_def, ← hL_opt, ← hlam_opt, hk_eq], ← hlam_opt, hw_eq]
  · rw [profitO_def, hlam0, mul_zero, zero_mul, sub_zero] at hopt; linarith

/-- Under `optStaffO ≤ K`, any feasible policy in `IsFeasibleO` achieving `optProfitO` equals
the closed-form optimal tuple. -/
theorem unique_optO_of_le {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K)
    (hfeas : IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o)
    (hopt : profitO p_o w_o lam_o = optProfitO V Λ K μ_o) :
    lam_o = optLamO V Λ K μ_o ∧ W_o = optWaitO V Λ K μ_o ∧
      p_o = optPriceO V Λ K μ_o ∧ k_o = optStaffO V Λ K μ_o ∧
      w_o = optWageO V Λ K μ_o := by
  rw [optProfitO_eq_optProfitOQuad_of_le hV hΛ hK hμ hstaff] at hopt
  have hpos : 0 < optProfitOQuad V Λ K μ_o :=
    optProfitOQuad_eq hV hΛ hK hμ ▸ optProfitOFormula_pos hV hΛ hK hμ
  rcases isFeasibleO_iff.mp hfeas with ⟨hw, hk, hlamk, hW, hlam, heq⟩ | ⟨_, hlam0, _, _, _⟩
  · obtain ⟨_, _, hw', hq', hcost⟩ := contractor_quad_cost hK hw hk heq
    let w_o' := k_o ^ 2 / (lam_o * K)
    have hleQ : profitO p_o w_o' lam_o ≤ optProfitOQuad V Λ K μ_o :=
      optProfitOQuad_eq hV hΛ hK hμ ▸ profitO_le_optProfitOFormula_of_quad hV hΛ hK hμ
        (isFeasibleOQuad_iff.mpr (Or.inl ⟨hw', hk, hlamk, hW, hlam, hq'⟩))
    have hprof_le : profitO p_o w_o lam_o ≤ profitO p_o w_o' lam_o := by
      rw [profitO_def, profitO_def]; dsimp [w_o']; linarith
    have heq_prof := le_antisymm hprof_le (hleQ.trans_eq hopt.symm)
    have hcost_eq : lam_o * w_o' = lam_o * w_o := by
      rw [profitO_def, profitO_def] at heq_prof; linarith
    have hsq : k_o ^ 2 = lam_o * K * w_o := by linarith [hq', congrArg (K * ·) hcost_eq]
    exact unique_optOQuad hV hΛ hK hμ
      (isFeasibleOQuad_iff.mpr (Or.inl ⟨hw, hk, hlamk, hW, hlam, hsq⟩)) hopt
  · rw [profitO_def, hlam0, mul_zero, zero_mul, sub_zero] at hopt; linarith

/-- Uniform parameter condition ensuring `optStaffO V Λ K μ_o ≤ K` for all `K > 0`. -/
theorem optStaffO_le_K_of_cond {V Λ K μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optStaffO V Λ K μ_o ≤ K := by
  rcases le_or_gt K (barK V Λ μ_o) with hle | hgt
  · exact optStaffO_le_of_le hV hΛ hK hμ hle hcond
  · have ha_lt : barLo Λ K μ_o < Real.sqrt (V * Λ + 1) - 1 :=
      barLo_at_barK hV hΛ hμ ▸ barLo_strictAnti_K hΛ hμ (barK_pos hV hΛ hμ) hgt
    have hsq := pow_le_pow_left₀ (barLo_pos hΛ hK hμ).le ha_lt.le 2
    exact optStaffO_le_of_ge hΛ hK hμ hgt.le ((mul_le_mul_of_nonneg_left hsq hμ.le).trans hcond)

/-! ### Optimal Consumer Surplus in System O -/

/-- Optimal consumer surplus under System O. -/
def optCSO (V Λ K μ_o : ℝ) : ℝ :=
  consumerSurplusO V Λ (optPriceO V Λ K μ_o) (optWaitO V Λ K μ_o)
/-- Unfolding lemma for `optCSO`. -/
theorem optCSO_def (V Λ K μ_o : ℝ) :
    optCSO V Λ K μ_o = consumerSurplusO V Λ (optPriceO V Λ K μ_o) (optWaitO V Λ K μ_o) := by rfl

private lemma optCSO_eq_mul_div {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) :
    optCSO V Λ K μ_o = optLamO V Λ K μ_o * optQueueLenO V Λ K μ_o / (2 * Λ) := by
  have hW := optWaitO_pos hV hΛ hK hμ; have hlam := optLamO_pos hV hΛ hK hμ
  have hL := optQueueLenO_pos hV hΛ hK hμ
  rw [optCSO_def, consumerSurplusO_def, ← consumerSurplusS_def, consumerSurplusS_eq_of_pos hW,
    optPriceO_def, optWaitO_def]
  have hdiv : (V - (V - optQueueLenO V Λ K μ_o / Λ)) /
      (optQueueLenO V Λ K μ_o / optLamO V Λ K μ_o) = optLamO V Λ K μ_o / Λ := by
    field_simp; ring
  rw [hdiv, min_eq_left ((div_le_one hΛ).mpr (optLamO_le hV hΛ hμ)),
    max_eq_right (div_nonneg hlam.le hΛ.le)]; field_simp; ring

/-- Closed-form System O consumer surplus when `K ≤ barK V Λ μ_o`. -/
theorem optCSO_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o) :
    optCSO V Λ K μ_o =
      K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2 * Real.sqrt (V * Λ + 1)) := by
  rw [optCSO_eq_mul_div hV hΛ hK hμ, optLamO_def, optQueueLenO_def]
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hs1 : 0 < Real.sqrt (V * Λ + 1) := by linarith
  split_ifs with hge
  · rw [le_antisymm hle hge, barLo_at_barK hV hΛ hμ, barK_def]; field_simp; ring
  · rw [barK_def]; field_simp; ring
/-- Closed-form System O consumer surplus when `barK V Λ μ_o ≤ K`. -/
theorem optCSO_eq_of_ge {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hge : barK V Λ μ_o ≤ K) :
    optCSO V Λ K μ_o = barLo Λ K μ_o / 2 := by
  simp only [optCSO_eq_mul_div hV hΛ hK hμ, optLamO_def, optQueueLenO_def, hge, ↓reduceIte]
  field_simp
/-- System O consumer surplus evaluated at `K = barK V Λ μ_o`. -/
theorem optCSO_at_barK {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    optCSO V Λ (barK V Λ μ_o) μ_o = (Real.sqrt (V * Λ + 1) - 1) / 2 := by
  rw [optCSO_eq_of_ge hV hΛ (barK_pos hV hΛ hμ) hμ le_rfl, barLo_at_barK hV hΛ hμ]
/-- Strict positivity of System O optimal consumer surplus. -/
theorem optCSO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optCSO V Λ K μ_o := by
  rw [optCSO_eq_mul_div hV hΛ hK hμ]
  exact div_pos (mul_pos (optLamO_pos hV hΛ hK hμ) (optQueueLenO_pos hV hΛ hK hμ))
    (by positivity)
/-- System O optimal consumer surplus is strictly increasing on `(0, barK]`. -/
theorem optCSO_strictMono_K_le {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK₁ : 0 < K₁) (hK : K₁ < K₂) (hle : K₂ ≤ barK V Λ μ_o) :
    optCSO V Λ K₁ μ_o < optCSO V Λ K₂ μ_o := by
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hs1 : 0 < Real.sqrt (V * Λ + 1) := by linarith
  rw [optCSO_eq_of_le hV hΛ hK₁ hμ (hK.le.trans hle),
    optCSO_eq_of_le hV hΛ (hK₁.trans hK) hμ hle]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hμ)) (pow_pos hs 4)) (by positivity)
/-- System O optimal consumer surplus is strictly decreasing on `[barK, ∞)`. -/
theorem optCSO_strictAnti_K_ge {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hge : barK V Λ μ_o ≤ K₁) (hK : K₁ < K₂) :
    optCSO V Λ K₂ μ_o < optCSO V Λ K₁ μ_o := by
  have hK₁ : 0 < K₁ := (barK_pos hV hΛ hμ).trans_le hge
  rw [optCSO_eq_of_ge hV hΛ (hK₁.trans hK) hμ (hge.trans hK.le),
    optCSO_eq_of_ge hV hΛ hK₁ hμ hge]
  exact div_lt_div_of_pos_right (barLo_strictAnti_K hΛ hμ hK₁ hK) two_pos
/-- Strict upper bound on `optCSO` whenever `K ≠ barK V Λ μ_o`. -/
theorem optCSO_lt_max_of_ne {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hne : K ≠ barK V Λ μ_o) :
    optCSO V Λ K μ_o < (Real.sqrt (V * Λ + 1) - 1) / 2 := by
  rw [← optCSO_at_barK hV hΛ hμ]
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ optCSO_strictMono_K_le hV hΛ hμ hK h le_rfl)
    (optCSO_strictAnti_K_ge hV hΛ hμ le_rfl)
/-- Global upper bound `optCSO V Λ K μ_o ≤ (sqrt (V * Λ + 1) - 1) / 2` attained at `barK`. -/
theorem optCSO_le_max {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    optCSO V Λ K μ_o ≤ (Real.sqrt (V * Λ + 1) - 1) / 2 := by
  rcases eq_or_ne K (barK V Λ μ_o) with rfl | hne
  · exact (optCSO_at_barK hV hΛ hμ).le
  · exact (optCSO_lt_max_of_ne hV hΛ hK hμ hne).le
/-- As `K → 0⁺`, `optCSO V Λ K μ_o` tends to `0`. -/
theorem optCSO_tendsto_zero_nhdsGT_zero {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optCSO V Λ K μ_o) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let c := μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2 * Real.sqrt (V * Λ + 1))
  have hlim := (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const c
  simp only [id_eq, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (barK_pos hV hΛ hμ)] with K hK
  rw [optCSO_eq_of_le hV hΛ hK.1 hμ hK.2.le]; dsimp [c]; ring
/-- As `K → ∞`, `optCSO V Λ K μ_o` tends to `0`. -/
theorem optCSO_tendsto_zero_atTop {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optCSO V Λ K μ_o) atTop (nhds 0) := by
  have hlim := (barLo_tendsto_zero_atTop hΛ hμ).div_const 2
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (barK V Λ μ_o)] with K hK
  exact (optCSO_eq_of_ge hV hΛ ((barK_pos hV hΛ hμ).trans_le hK) hμ hK).symm

/-! ### Optimal Labor Welfare in System O -/

/-- Optimal labor welfare under System O. -/
def optLWO (V Λ K μ_o : ℝ) : ℝ :=
  laborWelfareO K (optWageO V Λ K μ_o) (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o)
/-- Unfolding lemma for `optLWO`. -/
theorem optLWO_def (V Λ K μ_o : ℝ) :
    optLWO V Λ K μ_o =
      laborWelfareO K (optWageO V Λ K μ_o) (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o) := by rfl
/-- Quadratic-cost expression `(optStaffO) ^ 2 / (2 * K)` for System O labor welfare. -/
def optLWOQuad (V Λ K μ_o : ℝ) : ℝ := (optStaffO V Λ K μ_o) ^ 2 / (2 * K)
/-- Unfolding lemma for `optLWOQuad`. -/
theorem optLWOQuad_def (V Λ K μ_o : ℝ) :
    optLWOQuad V Λ K μ_o = (optStaffO V Λ K μ_o) ^ 2 / (2 * K) := by rfl

/-- Under `optStaffO ≤ K`, exact labor welfare `optLWO` equals `optLWOQuad`. -/
theorem optLWO_eq_optLWOQuad_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    optLWO V Λ K μ_o = optLWOQuad V Λ K μ_o := by
  have hk := optStaffO_pos hV hΛ hK hμ; have hlam := optLamO_pos hV hΛ hK hμ
  have hrate : optLamO V Λ K μ_o * optWageO V Λ K μ_o / optStaffO V Λ K μ_o =
      optStaffO V Λ K μ_o / K := by rw [optWageO_def]; field_simp
  rw [optLWO_def, laborWelfareO_def, optLWOQuad_def, hrate,
    unifIntegral_sub_posPart_of_mem_Icc ⟨div_nonneg hk.le hK.le, (div_le_one hK).mpr hstaff⟩]
  field_simp
/-- Closed-form `optLWOQuad` when `K ≤ barK V Λ μ_o`. -/
theorem optLWOQuad_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o) :
    optLWOQuad V Λ K μ_o = K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (8 * Λ ^ 2) := by
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hs1 : 0 < Real.sqrt (V * Λ + 1) := by linarith
  rw [optLWOQuad_def, optStaffO_eq_of_le hV hΛ hμ hle, barK_def]; field_simp; ring
/-- Closed-form `optLWOQuad` when `barK V Λ μ_o ≤ K`. -/
theorem optLWOQuad_eq_of_ge {V Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hge : barK V Λ μ_o ≤ K) :
    optLWOQuad V Λ K μ_o = barLo Λ K μ_o * (1 + barLo Λ K μ_o) / 4 := by
  have ha := barLo_pos hΛ hK hμ
  have haeq : K * μ_o ^ 2 * (barLo Λ K μ_o) ^ 3 = 2 * Λ ^ 2 * (1 + barLo Λ K μ_o) := by
    have h1 := barLo_eq hΛ hK hμ
    rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at h1; linarith
  rw [optLWOQuad_def, optStaffO_eq_of_ge hge,
    div_eq_div_iff (mul_pos two_pos hK).ne' (by norm_num)]; field_simp; nlinarith [haeq]
/-- Value of `optLWOQuad` at `K = barK V Λ μ_o`. -/
theorem optLWOQuad_at_barK {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    optLWOQuad V Λ (barK V Λ μ_o) μ_o =
      Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 := by
  rw [optLWOQuad_eq_of_ge hΛ (barK_pos hV hΛ hμ) hμ le_rfl, barLo_at_barK hV hΛ hμ]; ring
/-- Strict positivity of `optLWOQuad`. -/
theorem optLWOQuad_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optLWOQuad V Λ K μ_o := by
  rw [optLWOQuad_def]
  exact div_pos (sq_pos_of_pos (optStaffO_pos hV hΛ hK hμ)) (mul_pos two_pos hK)
/-- `optLWOQuad` is strictly increasing on `(0, barK]`. -/
theorem optLWOQuad_strictMono_K_le {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK₁ : 0 < K₁) (hK : K₁ < K₂) (hle : K₂ ≤ barK V Λ μ_o) :
    optLWOQuad V Λ K₁ μ_o < optLWOQuad V Λ K₂ μ_o := by
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  rw [optLWOQuad_eq_of_le hV hΛ hK₁ hμ (hK.le.trans hle),
    optLWOQuad_eq_of_le hV hΛ (hK₁.trans hK) hμ hle]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hμ)) (pow_pos hs 4)) (by positivity)
/-- `optLWOQuad` is strictly decreasing on `[barK, ∞)`. -/
theorem optLWOQuad_strictAnti_K_ge {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hge : barK V Λ μ_o ≤ K₁) (hK : K₁ < K₂) :
    optLWOQuad V Λ K₂ μ_o < optLWOQuad V Λ K₁ μ_o := by
  have hK₁ : 0 < K₁ := (barK_pos hV hΛ hμ).trans_le hge
  have hL := barLo_strictAnti_K hΛ hμ hK₁ hK; have hL₂ := barLo_pos hΛ (hK₁.trans hK) hμ
  rw [optLWOQuad_eq_of_ge hΛ (hK₁.trans hK) hμ (hge.trans hK.le),
    optLWOQuad_eq_of_ge hΛ hK₁ hμ hge]
  exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)
/-- Strict upper bound on `optLWOQuad` whenever `K ≠ barK V Λ μ_o`. -/
theorem optLWOQuad_lt_max_of_ne {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hne : K ≠ barK V Λ μ_o) :
    optLWOQuad V Λ K μ_o < Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 := by
  rw [← optLWOQuad_at_barK hV hΛ hμ]
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ optLWOQuad_strictMono_K_le hV hΛ hμ hK h le_rfl)
    (optLWOQuad_strictAnti_K_ge hV hΛ hμ le_rfl)
/-- Global upper bound on `optLWOQuad` attained at `K = barK V Λ μ_o`. -/
theorem optLWOQuad_le_max {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) :
    optLWOQuad V Λ K μ_o ≤ Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / 4 := by
  rcases eq_or_ne K (barK V Λ μ_o) with rfl | hne
  · exact (optLWOQuad_at_barK hV hΛ hμ).le
  · exact (optLWOQuad_lt_max_of_ne hV hΛ hK hμ hne).le
/-- As `K → 0⁺`, `optLWOQuad V Λ K μ_o` tends to `0`. -/
theorem optLWOQuad_tendsto_zero_nhdsGT_zero {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optLWOQuad V Λ K μ_o) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let c := μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (8 * Λ ^ 2)
  have hlim := (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.mul_const c
  simp only [id_eq, zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (barK_pos hV hΛ hμ)] with K hK
  rw [optLWOQuad_eq_of_le hV hΛ hK.1 hμ hK.2.le]; dsimp [c]; ring
/-- As `K → ∞`, `optLWOQuad V Λ K μ_o` tends to `0`. -/
theorem optLWOQuad_tendsto_zero_atTop {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optLWOQuad V Λ K μ_o) atTop (nhds 0) := by
  have hL := barLo_tendsto_zero_atTop hΛ hμ
  have hlim := (hL.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hL)).div_const 4
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (barK V Λ μ_o)] with K hK
  exact (optLWOQuad_eq_of_ge hΛ ((barK_pos hV hΛ hμ).trans_le hK) hμ hK).symm

/-! ### Optimal Social Welfare in System O -/

/-- Optimal social welfare under System O. -/
def optSWO (V Λ K μ_o : ℝ) : ℝ :=
  socialWelfareO V Λ K (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o) (optStaffO V Λ K μ_o)
    (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o)
/-- Unfolding lemma for `optSWO`. -/
theorem optSWO_def (V Λ K μ_o : ℝ) :
    optSWO V Λ K μ_o =
      socialWelfareO V Λ K (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o) (optStaffO V Λ K μ_o)
        (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o) := by rfl
/-- Quadratic-cost closed-form social welfare `optProfitOFormula + optLWOQuad + optCSO`. -/
def optSWOQuad (V Λ K μ_o : ℝ) : ℝ :=
  optProfitOFormula V Λ K μ_o + optLWOQuad V Λ K μ_o + optCSO V Λ K μ_o
/-- Unfolding lemma for `optSWOQuad`. -/
theorem optSWOQuad_def (V Λ K μ_o : ℝ) :
    optSWOQuad V Λ K μ_o =
      optProfitOFormula V Λ K μ_o + optLWOQuad V Λ K μ_o + optCSO V Λ K μ_o := by rfl
/-- Under `optStaffO ≤ K`, exact social welfare `optSWO` equals `optSWOQuad`. -/
theorem optSWO_eq_optSWOQuad_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    optSWO V Λ K μ_o = optSWOQuad V Λ K μ_o := by
  rw [optSWO_def,
    socialWelfareO_eq_profit_add_laborWelfare_add_consumerSurplus
      (isFeasibleO_opt_of_le hV hΛ hK hμ hstaff) (Or.inl (optStaffO_pos hV hΛ hK hμ)),
    profitO_opt hV hΛ hK hμ, ← optLWO_def, optLWO_eq_optLWOQuad_of_le hV hΛ hK hμ hstaff,
    ← optCSO_def, ← optSWOQuad_def]
/-- Closed-form `optSWOQuad` when `K ≤ barK V Λ μ_o`. -/
theorem optSWOQuad_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o) :
    optSWOQuad V Λ K μ_o =
      K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 * (3 * Real.sqrt (V * Λ + 1) + 2) /
        (8 * Λ ^ 2 * Real.sqrt (V * Λ + 1)) := by
  have hs1 : 0 < Real.sqrt (V * Λ + 1) := lt_trans zero_lt_one (one_lt_sqrt_mul_add_one hV hΛ)
  rw [optSWOQuad_def, ← optProfitOQuad_eq hV hΛ hK hμ, optProfitOQuad_eq_of_le hV hΛ hK hμ hle,
    optLWOQuad_eq_of_le hV hΛ hK hμ hle, optCSO_eq_of_le hV hΛ hK hμ hle]; field_simp; ring
/-- Closed-form `optSWOQuad` when `barK V Λ μ_o ≤ K`. -/
theorem optSWOQuad_eq_of_ge {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hge : barK V Λ μ_o ≤ K) :
    optSWOQuad V Λ K μ_o = V * Λ - barLo Λ K μ_o * (3 + barLo Λ K μ_o) / 4 := by
  rw [optSWOQuad_def, optLWOQuad_eq_of_ge hΛ hK hμ hge, optCSO_eq_of_ge hV hΛ hK hμ hge]
  simp only [optProfitOFormula_def, hge, ↓reduceIte, barCo_def]; field_simp; ring
/-- Value of `optSWOQuad` at `K = barK V Λ μ_o`. -/
theorem optSWOQuad_at_barK {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    optSWOQuad V Λ (barK V Λ μ_o) μ_o =
      (Real.sqrt (V * Λ + 1) - 1) * (3 * Real.sqrt (V * Λ + 1) + 2) / 4 := by
  rw [optSWOQuad_eq_of_ge hV hΛ (barK_pos hV hΛ hμ) hμ le_rfl, barLo_at_barK hV hΛ hμ]
  nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ V * Λ + 1)]
/-- Strict positivity of `optSWOQuad`. -/
theorem optSWOQuad_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optSWOQuad V Λ K μ_o := by
  rw [optSWOQuad_def]
  linarith [optProfitOFormula_pos hV hΛ hK hμ, optLWOQuad_pos hV hΛ hK hμ,
    optCSO_pos hV hΛ hK hμ]
/-- `optSWOQuad` is strictly increasing in `K > 0`. -/
theorem optSWOQuad_strictMono_K {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    optSWOQuad V Λ K₁ μ_o < optSWOQuad V Λ K₂ μ_o := by
  have hs1 : 1 < Real.sqrt (V * Λ + 1) := one_lt_sqrt_mul_add_one hV hΛ
  have hle_branch {A B : ℝ} (hA : 0 < A) (hAB : A < B) (hB : B ≤ barK V Λ μ_o) :
      optSWOQuad V Λ A μ_o < optSWOQuad V Λ B μ_o := by
    rw [optSWOQuad_eq_of_le hV hΛ hA hμ (hAB.le.trans hB),
      optSWOQuad_eq_of_le hV hΛ (hA.trans hAB) hμ hB]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hAB (sq_pos_of_pos hμ)) (pow_pos (sub_pos.mpr hs1) 4))
      (by linarith)) (by positivity)
  have hge_branch {A B : ℝ} (hA : barK V Λ μ_o ≤ A) (hAB : A < B) :
      optSWOQuad V Λ A μ_o < optSWOQuad V Λ B μ_o := by
    have hAp := (barK_pos hV hΛ hμ).trans_le hA
    rw [optSWOQuad_eq_of_ge hV hΛ hAp hμ hA,
      optSWOQuad_eq_of_ge hV hΛ (hAp.trans hAB) hμ (hA.trans hAB.le)]
    nlinarith [barLo_strictAnti_K hΛ hμ hAp hAB, barLo_pos hΛ (hAp.trans hAB) hμ]
  rcases le_or_gt K₂ (barK V Λ μ_o) with h2 | h2
  · exact hle_branch hK₁ hK h2
  · rcases le_or_gt (barK V Λ μ_o) K₁ with h1 | h1
    · exact hge_branch h1 hK
    · exact (hle_branch hK₁ h1 le_rfl).trans (hge_branch le_rfl h2)
/-- First-best upper bound `optSWOQuad V Λ K μ_o < V * Λ`. -/
theorem optSWOQuad_lt {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    optSWOQuad V Λ K μ_o < V * Λ := by
  rcases le_or_gt (barK V Λ μ_o) K with hge | hlt
  · rw [optSWOQuad_eq_of_ge hV hΛ hK hμ hge]; nlinarith [barLo_pos hΛ hK hμ]
  · refine (optSWOQuad_strictMono_K hV hΛ hμ hK hlt).trans ?_
    have hbk := barK_pos hV hΛ hμ
    rw [optSWOQuad_eq_of_ge hV hΛ hbk hμ le_rfl]; nlinarith [barLo_pos hΛ hbk hμ]
/-- As `K → 0⁺`, `optSWOQuad V Λ K μ_o` tends to `0`. -/
theorem optSWOQuad_tendsto_zero_nhdsGT_zero {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optSWOQuad V Λ K μ_o) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hpi := (optProfitOQuad_tendsto_zero_nhdsGT_zero hV hΛ hμ).congr'
    (by filter_upwards [self_mem_nhdsWithin] with K hK
        exact optProfitOQuad_eq hV hΛ (mem_Ioi.mp hK) hμ)
  have hsum := (hpi.add (optLWOQuad_tendsto_zero_nhdsGT_zero hV hΛ hμ)).add
    (optCSO_tendsto_zero_nhdsGT_zero hV hΛ hμ)
  norm_num at hsum; simpa only [optSWOQuad_def] using hsum
/-- As `K → ∞`, `optSWOQuad V Λ K μ_o` tends to `V * Λ`. -/
theorem optSWOQuad_tendsto_atTop {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optSWOQuad V Λ K μ_o) atTop (nhds (V * Λ)) := by
  have hpi := (optProfitOQuad_tendsto_atTop hV hΛ hμ).congr'
    (by filter_upwards [eventually_gt_atTop 0] with K hK; exact optProfitOQuad_eq hV hΛ hK hμ)
  have hsum := (hpi.add (optLWOQuad_tendsto_zero_atTop hV hΛ hμ)).add
    (optCSO_tendsto_zero_atTop hV hΛ hμ)
  rw [add_zero, add_zero] at hsum; simpa only [optSWOQuad_def] using hsum

/-! ### System S Welfare Monotonicity and Concavity -/

/-- Optimal consumer surplus in System S is strictly increasing in `w_s > 0` when active. -/
theorem optCSS_strictMono_w_s {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hV : barCs Λ w₂ μ_s ≤ V) :
    optCSS V Λ w₁ μ_s < optCSS V Λ w₂ μ_s := by
  have hV₁ : barCs Λ w₁ μ_s ≤ V := (barCs_strictMono_w_s hΛ hμ hw₁.le hw).le.trans hV
  rw [optCSS_eq_of_ge hΛ hw₁ hμ hV₁, optCSS_eq_of_ge hΛ (hw₁.trans hw) hμ hV]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity)
    ((div_lt_div_iff_of_pos_right hμ).mpr (mul_lt_mul_of_pos_right hw hΛ))) two_pos

private lemma optSWS_strictAnti_le_one {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hw₂1 : w₂ ≤ 1) (hV : barCs Λ w₂ μ_s ≤ V) :
    optSWS V Λ w₂ μ_s < optSWS V Λ w₁ μ_s := by
  have hV₁ : barCs Λ w₁ μ_s ≤ V := (barCs_strictMono_w_s hΛ hμ hw₁.le hw).le.trans hV
  rw [optSWS_eq_of_mem_Icc hΛ (hw₁.trans hw) hw₂1 hμ hV,
    optSWS_eq_of_mem_Icc hΛ hw₁ (hw.le.trans hw₂1) hμ hV₁]
  have hsq : w₁ ^ 2 * Λ / (2 * μ_s) < w₂ ^ 2 * Λ / (2 * μ_s) :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hw hw₁.le (by norm_num)) hΛ)
      (mul_pos two_pos hμ)
  have hsqrt := Real.sqrt_lt_sqrt (by positivity)
    ((div_lt_div_iff_of_pos_right hμ).mpr (mul_lt_mul_of_pos_right hw hΛ))
  linarith [mul_lt_mul'' (by linarith : (1 + w₁) / 2 < (1 + w₂) / 2) hsqrt
    (by positivity) (by positivity)]

private lemma optSWS_strictAnti_ge_one {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁1 : 1 ≤ w₁) (hw : w₁ < w₂) (hV : barCs Λ w₂ μ_s ≤ V) :
    optSWS V Λ w₂ μ_s < optSWS V Λ w₁ μ_s := by
  have hw₁ : 0 < w₁ := lt_of_lt_of_le zero_lt_one hw₁1
  have hV₁ : barCs Λ w₁ μ_s ≤ V := (barCs_strictMono_w_s hΛ hμ hw₁.le hw).le.trans hV
  rw [optSWS_eq_of_ge_one hΛ (hw₁1.trans hw.le) hμ hV, optSWS_eq_of_ge_one hΛ hw₁1 hμ hV₁]
  let c := Real.sqrt (Λ / μ_s); have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hΛ hμ)
  let u₁ := Real.sqrt w₁; let u₂ := Real.sqrt w₂
  have hu₁1 : 1 ≤ u₁ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hw₁1
  have hu : u₁ < u₂ := Real.sqrt_lt_sqrt hw₁.le hw
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le zero_lt_one hu₁1
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu
  have hterm (w : ℝ) : Real.sqrt (w * Λ / μ_s) / 2 + Real.sqrt (Λ / (μ_s * w)) / 2 =
      c / 2 * (Real.sqrt w + 1 / Real.sqrt w) := by
    have h1 : Real.sqrt (w * Λ / μ_s) = c * Real.sqrt w := by
      dsimp [c]; rw [← Real.sqrt_mul (div_nonneg hΛ.le hμ.le)]; congr 1; ring
    have h2 : Real.sqrt (Λ / (μ_s * w)) = c / Real.sqrt w := by
      dsimp [c]; rw [← Real.sqrt_div (div_nonneg hΛ.le hμ.le), div_div]
    rw [h1, h2]; ring
  have hsum_lt : c / 2 * (u₁ + 1 / u₁) < c / 2 * (u₂ + 1 / u₂) := by
    refine mul_lt_mul_of_pos_left ?_ (div_pos hc two_pos)
    rw [← sub_pos, show u₂ + 1 / u₂ - (u₁ + 1 / u₁) =
      (u₂ - u₁) * (u₁ * u₂ - 1) / (u₁ * u₂) from by field_simp; ring]
    exact div_pos (mul_pos (sub_pos.mpr hu) (by nlinarith)) (mul_pos hu₁_pos hu₂_pos)
  have ht₁ := hterm w₁; have ht₂ := hterm w₂; dsimp [u₁, u₂] at hsum_lt; linarith

/-- Optimal social welfare in System S is strictly decreasing in `w_s > 0` when active. -/
theorem optSWS_strictAnti_w_s {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hV : barCs Λ w₂ μ_s ≤ V) :
    optSWS V Λ w₂ μ_s < optSWS V Λ w₁ μ_s := by
  rcases le_or_gt w₂ 1 with hw₂1 | hw₂1
  · exact optSWS_strictAnti_le_one hΛ hμ hw₁ hw hw₂1 hV
  · rcases le_or_gt 1 w₁ with hw₁1 | hw₁1
    · exact optSWS_strictAnti_ge_one hΛ hμ hw₁1 hw hV
    · have hV1 : barCs Λ 1 μ_s ≤ V := (barCs_strictMono_w_s hΛ hμ zero_le_one hw₂1).le.trans hV
      exact (optSWS_strictAnti_ge_one hΛ hμ le_rfl hw₂1 hV).trans
        (optSWS_strictAnti_le_one hΛ hμ hw₁ hw₁1 le_rfl hV1)

/-- Optimal labor welfare in System S is concave on `{w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs ≤ V}`. -/
theorem optLWS_concaveOn_Ioc {V Λ μ_s : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s) :
    ConcaveOn ℝ {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
      (fun w_s ↦ optLWS V Λ w_s μ_s) := by
  let S := {w_s : ℝ | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab; simp only [smul_eq_mul]
    have hmin_le : min x y ≤ a * x + b * y := by
      calc min x y = a * min x y + b * min x y := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) ha)
            (mul_le_mul_of_nonneg_left (min_le_right x y) hb)
    have hmax_ge : a * x + b * y ≤ max x y := by
      calc a * x + b * y ≤ a * max x y + b * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
              (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = max x y := by rw [← add_mul, hab, one_mul]
    have hpos : 0 < a * x + b * y := (lt_min hx.1 hy.1).trans_le hmin_le
    have hbar_max : barCs Λ (max x y) μ_s ≤ V := by
      rcases max_choice x y with hmx | hmx <;> rw [hmx] <;> [exact hx.2.2; exact hy.2.2]
    refine ⟨hpos, hmax_ge.trans (max_le hx.2.1 hy.2.1), ?_⟩
    exact (eq_or_lt_of_le hmax_ge).elim (fun h ↦ h.symm ▸ hbar_max)
      fun h ↦ (barCs_strictMono_w_s hΛ hμ hpos.le h).le.trans hbar_max
  let c := Real.sqrt (Λ / μ_s); have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hΛ hμ)
  let g : ℝ → ℝ := fun w ↦ c * (Real.sqrt w - w * Real.sqrt w / 2) + c ^ 2 * (w - w ^ 2 / 2)
  have hg_cont : ContinuousOn g (Ioi 0) := by dsimp [g]; fun_prop
  have hg_deriv : ∀ w ∈ Ioi (0 : ℝ),
      deriv g w = c / (2 * Real.sqrt w) - 3 * c / 4 * Real.sqrt w + c ^ 2 * (1 - w) := by
    intro w hw; have hw_pos : 0 < w := mem_Ioi.mp hw
    have hd_sqrt := Real.hasDerivAt_sqrt hw_pos.ne'
    have hd : HasDerivAt g
        (c * (1 / (2 * Real.sqrt w) -
          (1 * Real.sqrt w + w * (1 / (2 * Real.sqrt w))) / 2) +
        c ^ 2 * (1 - (2 * w ^ (2 - 1)) / 2)) w :=
      ((hd_sqrt.sub (((hasDerivAt_id w).mul hd_sqrt).div_const 2)).const_mul c).add
        (((hasDerivAt_id w).sub ((hasDerivAt_pow 2 w).div_const 2)).const_mul (c ^ 2))
    rw [hd.deriv]
    have hw_div : w / Real.sqrt w = Real.sqrt w := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hw_pos).ne', Real.mul_self_sqrt hw_pos.le]
    rw [show w * (1 / (2 * Real.sqrt w)) = (w / Real.sqrt w) / 2 from by ring, hw_div, pow_one]
    ring
  have hg_anti : StrictAntiOn (deriv g) (interior (Ioi 0)) := by
    rw [interior_Ioi]; intro x hx y hy hxy; rw [hg_deriv x hx, hg_deriv y hy]
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hsqrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx_pos.le hxy
    have h1 : c / (2 * Real.sqrt y) < c / (2 * Real.sqrt x) :=
      div_lt_div_of_pos_left hc (mul_pos two_pos (Real.sqrt_pos.mpr hx_pos))
        (mul_lt_mul_of_pos_left hsqrt_lt two_pos)
    linarith [mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < 3 * c / 4),
      mul_lt_mul_of_pos_left (by linarith : 1 - y < 1 - x) (sq_pos_of_pos hc)]
  have hg_conc : ConcaveOn ℝ S g :=
    ((hg_anti.strictConcaveOn_of_deriv (convex_Ioi 0) hg_cont).concaveOn).subset
      (fun _ hw ↦ hw.1) hS_conv
  refine hg_conc.congr fun w hw ↦ ?_
  rw [optLWS_eq_of_mem_Icc hΛ hw.1 hw.2.1 hμ hw.2.2]; dsimp [g, c]
  have h1 : Real.sqrt (w * Λ / μ_s) = Real.sqrt (Λ / μ_s) * Real.sqrt w := by
    rw [← Real.sqrt_mul (div_nonneg hΛ.le hμ.le)]; congr 1; ring
  rw [h1, Real.sq_sqrt (div_nonneg hΛ.le hμ.le)]; ring

/-- Optimal labor welfare in System S is quasiconcave on
`{w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}`. -/
theorem optLWS_quasiconcaveOn_Ioc {V Λ μ_s : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s) :
    QuasiconcaveOn ℝ {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
      (fun w_s ↦ optLWS V Λ w_s μ_s) :=
  (optLWS_concaveOn_Ioc hΛ hμ).quasiconcaveOn

end Papers.arxiv_2411_06793
