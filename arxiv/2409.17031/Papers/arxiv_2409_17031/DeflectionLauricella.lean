module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v2), https://arxiv.org/abs/2409.17031v2, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import Papers.arxiv_2409_17031.Horizons
public import Papers.arxiv_2409_17031.PhotonSphereAndOrbits
public import Papers.arxiv_2409_17031.TurningPointsAndDeflectingOrbits
public import Papers.arxiv_2409_17031.LightDeflectionAndCriticalOrbits
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaD
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Lauricella `F_D^{(11)}` Euler Formulas for Deflecting Null Geodesics

Repaired 11-parameter Lauricella `F_D^{(11)}` Euler integral representations (`lauricellaDEuler`
and `lauricellaDEulerReal`) for the OFK trajectory `ofkDeltaPhi`, OSK trajectory `oskDeltaPhi`, and
gravitational light deflection angle `lightDeflectionAngle`, covering both arbitrary complex
conjugate factorizations and split real-root regimes.

## Main declarations

- `MonopoleBHParams.ofkDeltaPhi_eq_lauricellaDEuler`,
  `MonopoleBHParams.oskDeltaPhi_eq_lauricellaDEuler`: repaired complex-conjugate-pair `F_D^{(11)}`
  Euler representations for OFK and OSK trajectories.
- `MonopoleBHParams.ofkDeltaPhi_eq_lauricellaDEulerReal`,
  `MonopoleBHParams.oskDeltaPhi_eq_lauricellaDEulerReal`: real-roots specializations when `P_A`,
  `P_B`, and residual `R3` split over `ℝ`.
- `MonopoleBHParams.lightDeflectionAngle_eq_lauricellaDEuler`,
  `MonopoleBHParams.lightDeflectionAngle_eq_lauricellaDEulerReal`: repaired finite `F_D^{(11)}`
  Euler formulas for the light deflection angle `\hat{υ}`.

## Source correspondence & errata

Formalized from `arXiv:2409.17031v2` (`Article_main.tex`, Section 3.2 `subsec:angular`,
Eqs. (544)–(619)). Errata vs. `arXiv:2409.17031v2`: (i) Eqs. (544)–(558), l. 576 print prefactor
`2 b^2 √(X \tilde{ℓ}_{-4})` instead of `2 b r_d √(-X \tilde{ℓ}_{-4})` (resp. `r_f`) and omit `X`
in `{\tilde{c}_j X}`; (ii) Eq. (601) prints `4 b^2 / r_d^2` (and 11 vs. 10 root parameters), which
is `4 b / r_d` under normalized `lauricellaDEuler`; (iii) Eq. (617)'s Gamma prefactor evaluates to
`2` rather than `1 / 2`.
-/

public section

namespace Papers.arxiv_2409_17031

open Filter MeasureTheory Polynomial Set Topology

noncomputable section

namespace MonopoleBHParams

private abbrev qPoly (u : ℂ) : ℝ[X] := X ^ 2 - C (2 * u.re) * X + C (Complex.normSq u)

private abbrev qEval (u : ℂ) (t : ℝ) : ℝ := 1 - 2 * u.re * t + Complex.normSq u * t ^ 2

private abbrev halfSign (a b : ℕ) : Fin a ⊕ Fin b → ℝ :=
  Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ -(1 / 2))

private abbrev negHalfSign (a b : ℕ) : Fin a ⊕ Fin b → ℝ :=
  Sum.elim (fun _ ↦ (-1 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))

private abbrev ofkIntegrand (p : MonopoleBHParams) (b s : ℝ) : ℝ :=
  Real.sqrt ((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s)

private abbrev rcPoly {n m : ℕ} (c : ℝ) (ρ : Fin n → ℝ) (u : Fin m → ℂ) : ℝ[X] :=
  C c * (∏ i, (X - C (ρ i))) * (∏ j, qPoly (u j))

private abbrev halfSignC (a b : ℕ) : Fin a ⊕ Fin b → ℂ :=
  Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ))

private def angleBParams (nB nQ mB mQ : ℕ) :
    (Fin nB ⊕ Fin nQ) ⊕ (Fin mB ⊕ Fin mQ) ⊕ (Fin mB ⊕ Fin mQ) → ℂ :=
  Sum.elim (halfSignC nB nQ) (Sum.elim (halfSignC mB mQ) (halfSignC mB mQ))

private def eulerBParams (nB nQ mB mQ : ℕ) :
    Option ((Fin nB ⊕ Fin nQ) ⊕ (Fin mB ⊕ Fin mQ) ⊕ Fin mB ⊕ Fin mQ) → ℂ :=
  Option.elim' ((-1 / 2 : ℝ) : ℂ) (angleBParams nB nQ mB mQ)

private def emptyQuadEquiv (α : Type*) : α ≃ (α ⊕ (Fin 0 ⊕ Fin 0) ⊕ (Fin 0 ⊕ Fin 0)) :=
  ⟨Sum.inl, Sum.elim id (Sum.elim (Sum.elim Fin.elim0 Fin.elim0) (Sum.elim Fin.elim0 Fin.elim0)),
    fun _ ↦ rfl, fun x ↦ by rcases x with _ | ((x | x) | (x | x)) <;> first | rfl | exact x.elim0⟩

private lemma ofkIntegrand_mul_eq_sqrt (p : MonopoleBHParams) (b s c : ℝ) (hc : 0 ≤ c) :
    p.ofkIntegrand b s * c =
      Real.sqrt (((p.orbitalPolyFour b).eval s / (p.orbitalPolyEight b).eval s) * c ^ 2) := by
  conv_lhs => rhs; rw [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul' _ (sq_nonneg _)]

private lemma one_sub_mul_pos {a z : ℝ} (ha : a < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 < 1 - a * z :=
  if h0 : a ≤ 0 then by linarith [mul_nonpos_of_nonpos_of_nonneg h0 hz0]
  else by linarith [mul_le_of_le_one_right (lt_of_not_ge h0).le hz1]

private lemma sqrt_inv_eq_rpow {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.inv_rpow hx, ← Real.rpow_neg hx]

private lemma lin_eq_rcPoly_elim0 {Q : ℝ[X]} {c : ℝ} {n : ℕ} {ρ : Fin n → ℝ}
    (h : Q = C c * (∏ i, (X - C (ρ i)))) : Q = rcPoly c ρ Fin.elim0 := by rw [h]; simp [rcPoly]

private lemma div_X_sub_C_spec {P : ℝ[X]} (hP : P ≠ 0) {r : ℝ} (hr : P.eval r = 0) :
    ∃ Q : ℝ[X], Q ≠ 0 ∧ Q.natDegree + 1 = P.natDegree ∧
      Q.leadingCoeff = P.leadingCoeff ∧ (X - C r) * Q = P := by
  let Q := P /ₘ (X - C r); have hm : (X - C r) * Q = P := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hQ : Q ≠ 0 := fun h0 ↦ hP (by rw [← hm, h0, mul_zero])
  have hd := natDegree_mul (X_sub_C_ne_zero r) hQ; rw [hm, natDegree_X_sub_C] at hd
  exact ⟨Q, hQ, by omega,
    by simpa [(monic_X_sub_C r).leadingCoeff] using congr_arg leadingCoeff hm, hm⟩

private lemma intervalIntegrable_inv_sqrt_zero {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 w := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw]
  rcases hw.eq_or_lt with rfl | hlt; · simp
  · rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlt]; norm_num

private lemma intervalIntegrable_inv_sqrt_sub_right (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (-(1 / 2 : ℝ))) volume a b := by
  simpa using ((intervalIntegrable_inv_sqrt_zero (sub_nonneg.mpr hab)).comp_sub_left b).symm

/-! ### 1. Real-Complex Factorizations and OFK/OSK `F_D^{(11)}` Euler Formulas -/

private lemma exists_real_complex_factorization_aux :
    ∀ (d : ℕ) (Q : ℝ[X]), Q ≠ 0 → Q.natDegree = d → ∃ (n m : ℕ) (ρ : Fin n → ℝ) (u : Fin m → ℂ),
      n + 2 * m = d ∧ (∀ j, 0 < (u j).im) ∧ Q = rcPoly Q.leadingCoeff ρ u := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro Q hQ hdeg; rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, rfl, fun j ↦ j.elim0, by
      simpa [rcPoly, leadingCoeff, hdeg] using eq_C_of_natDegree_eq_zero hdeg⟩
  · obtain ⟨z, hz0⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ Q
      (natDegree_pos_iff_degree_pos.mp (hdeg ▸ Nat.pos_of_ne_zero hd0)).ne'
    by_cases him : z.im = 0
    · have hevR : Q.eval z.re = 0 := Complex.ofReal_injective <| by
        rw [← Complex.coe_algebraMap, ← aeval_algebraMap_apply_eq_algebraMap_eval,
          Complex.coe_algebraMap, show (z.re : ℂ) = z from Complex.ext rfl him.symm, hz0,
          Complex.ofReal_zero]
      obtain ⟨R, hR_ne, _, hR_lead, hmul⟩ := div_X_sub_C_spec hQ hevR
      obtain ⟨n, m, ρ, u, _, him_u, hfac⟩ := ih R.natDegree (by omega) R hR_ne rfl
      refine ⟨n + 1, m, Fin.cons z.re ρ, u, by omega, him_u, ?_⟩
      conv_lhs => rw [← hmul, hfac, hR_lead]
      simp only [rcPoly, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring
    · obtain ⟨w, hw_im, hw_rt⟩ : ∃ w : ℂ, 0 < w.im ∧ aeval w Q = 0 := (lt_or_gt_of_ne him).elim
        (fun h ↦ ⟨star z, by simp [h], by simpa [aeval_conj] using congr_arg star hz0⟩)
        (fun h ↦ ⟨z, h, hz0⟩)
      obtain ⟨R, hmul⟩ : qPoly w ∣ Q := (show qPoly w = X ^ 2 - C (2 * w.re) * X + C (‖w‖ ^ 2) by
        simp [qPoly, Complex.normSq_eq_norm_sq]) ▸
        Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero Q hw_rt hw_im.ne'
      have hq_deg : (qPoly w).natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero
        (by dsimp only [qPoly]; compute_degree!) (by simp [qPoly, coeff_X_pow])
      have hq_mon : (qPoly w).Monic := by
        rw [Monic, leadingCoeff, hq_deg]; simp [qPoly, coeff_X_pow]
      have hR_ne : R ≠ 0 := fun h0 ↦ hQ (by rw [hmul, h0, mul_zero])
      have := natDegree_mul hq_mon.ne_zero hR_ne; rw [← hmul, hdeg, hq_deg] at this
      obtain ⟨n, m, ρ, u, _, him_u, hfac⟩ := ih R.natDegree (by omega) R hR_ne rfl
      refine ⟨n, m + 1, ρ, Fin.cons w u, by omega, fun j ↦ Fin.cases hw_im him_u j, ?_⟩
      conv_lhs => rw [hmul, hfac, show R.leadingCoeff = Q.leadingCoeff by
        simpa [leadingCoeff_mul, hq_mon.leadingCoeff] using (congr_arg leadingCoeff hmul).symm]
      simp only [rcPoly, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring

private lemma im_ofReal_div_sub_ne_zero {r₀ : ℝ} (hr₀ : r₀ ≠ 0) {u : ℂ} (hu : u.im ≠ 0) :
    ((r₀ : ℂ) / ((r₀ : ℂ) - u)).im ≠ 0 := by
  have hu0 : (r₀ : ℂ) - u ≠ 0 := fun h ↦ hu (by simpa using congr_arg Complex.im h)
  rw [show ((r₀ : ℂ) / ((r₀ : ℂ) - u)).im = r₀ * u.im / Complex.normSq ((r₀ : ℂ) - u) by
    simp [Complex.div_im]; ring]
  exact div_ne_zero (mul_ne_zero hr₀ hu) (Complex.normSq_pos.mpr hu0).ne'

private lemma normSq_one_sub_mul_ofReal (w : ℂ) (t : ℝ) :
    Complex.normSq (1 - w * (t : ℂ)) = qEval w t := by simp [Complex.normSq_apply, qEval]; ring

private lemma one_sub_two_re_add_normSq_pos {w : ℂ} (hw : w.im ≠ 0) (t : ℝ) : 0 < qEval w t := by
  rw [← normSq_one_sub_mul_ofReal, Complex.normSq_pos]; intro hz0
  have him : (1 - w * (t : ℂ)).im = -(w.im * t) := by simp
  rw [hz0, Complex.zero_im] at him
  rcases mul_eq_zero.mp (neg_eq_zero.mp him.symm) with h | rfl; exacts [hw h, by simp at hz0]

private lemma eval_real_complex_factorization_eval {Q : ℝ[X]} {c0 : ℝ} {n m : ℕ}
    {ρ : Fin n → ℝ} {u : Fin m → ℂ} (hQ : Q = rcPoly c0 ρ u) (s : ℝ) :
    Q.eval s = c0 * (∏ i : Fin n, (s - ρ i)) * (∏ j : Fin m, Complex.normSq ((s : ℂ) - u j)) := by
  rw [hQ]; simp only [rcPoly, qPoly, eval_mul, eval_prod, eval_sub, eval_add, eval_pow, eval_X,
    eval_C]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [Complex.normSq_apply]; ring

private lemma rcPoly_root_not_mem {Q : ℝ[X]} {c0 : ℝ} {n m : ℕ} {ρ : Fin n → ℝ}
    {u : Fin m → ℂ} (hQ : Q = rcPoly c0 ρ u) {S : Set ℝ} (hS : ∀ s ∈ S, Q.eval s ≠ 0)
    (i : Fin n) : ρ i ∉ S := fun hi ↦ hS (ρ i) hi <| by
  rw [eval_real_complex_factorization_eval hQ, Finset.prod_eq_zero (Finset.mem_univ i)
    (sub_self _), mul_zero, zero_mul]

private lemma eval_real_complex_factorization_ratio {Q : ℝ[X]} {c0 r₀ : ℝ} {n m : ℕ}
    {ρ : Fin n → ℝ} {u : Fin m → ℂ} (hQ : Q = rcPoly c0 ρ u) (hu : ∀ j, (u j).im ≠ 0)
    (hQr₀ : Q.eval r₀ ≠ 0) (X₀ t : ℝ) : Q.eval (r₀ * (1 - X₀ * t)) / Q.eval r₀ =
      (∏ i : Fin n, (1 - (X₀ * (r₀ / (r₀ - ρ i))) * t)) *
        (∏ j : Fin m, qEval ((X₀ : ℂ) * ((r₀ : ℂ) / ((r₀ : ℂ) - u j))) t) := by
  have hev0 := eval_real_complex_factorization_eval hQ r₀; rw [hev0] at hQr₀
  have hρ_ne : ∀ i, r₀ - ρ i ≠ 0 := fun i hi ↦
    hQr₀ (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul])
  have hu_ne : ∀ j, (r₀ : ℂ) - u j ≠ 0 := fun j hj ↦ hu j (by simpa using congr_arg Complex.im hj)
  rw [eval_real_complex_factorization_eval hQ (r₀ * (1 - X₀ * t)), hev0, mul_assoc c0,
    mul_assoc c0, mul_div_mul_left _ _ (fun h ↦ hQr₀ (by simp [h])), mul_div_mul_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by field_simp [hρ_ne i]; ring)
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  have hnsq := congr_arg Complex.normSq (show ((r₀ : ℂ) - u j) * (1 - ((X₀ : ℂ) *
      ((r₀ : ℂ) / ((r₀ : ℂ) - u j))) * (t : ℂ)) = (((r₀ * (1 - X₀ * t) : ℝ) : ℂ) - u j) by
    field_simp [hu_ne j]; push_cast; ring)
  rw [map_mul, normSq_one_sub_mul_ofReal] at hnsq
  exact (div_eq_iff (Complex.normSq_pos.mpr (hu_ne j)).ne').mpr (by linear_combination -hnsq)

private lemma eval_real_complex_factorization_inv {Q : ℝ[X]} {c0 r₀ : ℝ} {n m : ℕ}
    {ρ : Fin n → ℝ} {u : Fin m → ℂ} (hQ : Q = rcPoly c0 ρ u) (hr₀ : r₀ ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    Q.eval (r₀ / z) = c0 * (r₀ / z) ^ (n + 2 * m) *
      ((∏ i : Fin n, (1 - (ρ i / r₀) * z)) * (∏ j : Fin m, qEval (u j / (r₀ : ℂ)) z)) := by
  rw [eval_real_complex_factorization_eval hQ (r₀ / z), pow_add, pow_mul, mul_assoc c0,
    mul_assoc c0]
  congr 1; rw [mul_mul_mul_comm ((r₀ / z) ^ n),
    show (r₀ / z) ^ n = ∏ _ : Fin n, (r₀ / z) by rw [Finset.prod_const, Finset.card_fin],
    show ((r₀ / z) ^ 2) ^ m = ∏ _ : Fin m, (r₀ / z) ^ 2 by rw [Finset.prod_const, Finset.card_fin],
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ by field_simp [hr₀, hz])
    (Finset.prod_congr rfl fun j _ ↦ ?_)
  have hnsq := congr_arg Complex.normSq (show (((r₀ / z : ℝ) : ℂ) - u j) =
    ((r₀ / z : ℝ) : ℂ) * (1 - (u j / (r₀ : ℂ)) * (z : ℂ)) by push_cast; field_simp [hr₀, hz])
  rwa [map_mul, Complex.normSq_ofReal, ← sq, normSq_one_sub_mul_ofReal] at hnsq

private lemma mul_one_sub_mul_mem_uIcc {r₀ r t : ℝ} (hr₀ : r₀ ≠ 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    r₀ * (1 - (1 - r / r₀) * t) ∈ Set.uIcc r₀ r := by
  rw [show r₀ * (1 - (1 - r / r₀) * t) = (1 - t) • r₀ + t • r by
    simp only [smul_eq_mul]; field_simp [hr₀]; ring]
  exact (convex_uIcc r₀ r) left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht1) ht0 (by ring)

private lemma mul_div_sub_lt_one_of_ne_on_uIcc {r₀ r ρ : ℝ} (hr₀ : r₀ ≠ 0)
    (hne : ∀ s ∈ Set.uIcc r₀ r, s ≠ ρ) : (1 - r / r₀) * (r₀ / (r₀ - ρ)) < 1 := by
  let X₀ : ℝ := 1 - r / r₀; let h : ℝ → ℝ := fun t ↦ 1 - (X₀ * (r₀ / (r₀ - ρ))) * t
  have hr₀_ne := sub_ne_zero.mpr (hne r₀ left_mem_uIcc); by_contra! hle
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' zero_le_one (by fun_prop : ContinuousOn h _)
    (⟨by dsimp only [h, X₀]; linarith, by dsimp only [h]; norm_num⟩ :
      (0 : ℝ) ∈ Set.Icc (h 1) (h 0))
  rw [show h t = (r₀ * (1 - X₀ * t) - ρ) / (r₀ - ρ) by dsimp only [h]; field_simp [hr₀_ne]; ring]
    at ht0
  exact div_ne_zero (sub_ne_zero.mpr (hne _ (mul_one_sub_mul_mem_uIcc hr₀ ht_mem.1 ht_mem.2)))
    hr₀_ne ht0

private lemma uIcc_eval_pos_of_ne {Q : ℝ[X]} {r₀ r : ℝ} (hr₀ : Q.eval r₀ ≠ 0)
    (hQ_nz : ∀ s ∈ Set.uIcc r₀ r, Q.eval s ≠ 0) :
    ∀ s ∈ Set.uIcc r₀ r, 0 < Q.eval s / Q.eval r₀ := fun s hs ↦ by
  by_contra! hle; obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc
    ((Q.continuous.continuousOn).div_const _)
    (Set.mem_uIcc.mpr (Or.inr ⟨hle, by rw [div_self hr₀]; norm_num⟩))
  exact hQ_nz c (Set.uIcc_subset_uIcc left_mem_uIcc hs hc_mem)
    ((div_eq_zero_iff.mp hc0).resolve_right hr₀)

private lemma redshiftCubic_eval_pos_of_gt_outerRedshiftRadius (p : MonopoleBHParams)
    {s : ℝ} (hs : p.outerRedshiftRadius < s) : 0 < p.redshiftCubic.toPoly.eval s :=
  have hs0 := p.outerRedshiftRadius_pos.trans hs
  (p.redshiftCubic_toPoly_eval hs0.ne').symm ▸
    mul_pos (pow_pos hs0 3) (p.lapseB_pos_of_gt_outerRedshiftRadius hs)

private lemma sqrt_prod_div_prod {nB mB nQ mQ : ℕ} {lB : Fin nB → ℝ} {qB : Fin mB → ℝ}
    {lQ : Fin nQ → ℝ} {qQ : Fin mQ → ℝ} (hlB : ∀ i, 0 ≤ lB i) (hqB : ∀ j, 0 ≤ qB j)
    (hlQ : ∀ i, 0 ≤ lQ i) (hqQ : ∀ j, 0 ≤ qQ j) :
    Real.sqrt (((∏ i, lB i) * (∏ j, qB j)) / ((∏ i, lQ i) * (∏ j, qQ j))) =
      (∏ i, Sum.elim lB lQ i ^ halfSign nB nQ i) *
        (∏ j, Sum.elim qB qQ j ^ halfSign mB mQ j) := by
  have hnon {k} {f : Fin k → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∏ i, f i :=
    Finset.prod_nonneg fun _ _ ↦ hf _
  rw [Real.sqrt_div (mul_nonneg (hnon hlB) (hnon hqB)), div_eq_mul_inv, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg (hnon hlQ) (hnon hqQ)),
    Real.mul_rpow (hnon hlB) (hnon hqB), Real.mul_rpow (hnon hlQ) (hnon hqQ),
    ← Real.finsetProd_rpow _ _ (fun i _ ↦ hlB i), ← Real.finsetProd_rpow _ _ (fun j _ ↦ hqB j),
    ← Real.finsetProd_rpow _ _ (fun i _ ↦ hlQ i), ← Real.finsetProd_rpow _ _ (fun j _ ↦ hqQ j),
    Fintype.prod_sum_type, Fintype.prod_sum_type]; simp [halfSign]; ring

private lemma exists_poly_factorizations_aux (p : MonopoleBHParams) {b r₀ : ℝ} {Q7 : ℝ[X]}
    (hQ7_deg : Q7.natDegree = 7) (hQ7_lead : Q7.leadingCoeff = p.delta)
    (hfac : p.orbitalPolyEight b = (X - C r₀) * Q7) :
    ∃ (nB mB nQ mQ : ℕ) (ρB : Fin nB → ℝ) (uB : Fin mB → ℂ) (ρQ : Fin nQ → ℝ) (uQ : Fin mQ → ℂ),
      nB + 2 * mB = 3 ∧ nQ + 2 * mQ = 7 ∧ (∀ j, 0 < (uB j).im) ∧ (∀ j, 0 < (uQ j).im) ∧
      p.redshiftCubic.toPoly = rcPoly p.delta ρB uB ∧ Q7 = rcPoly p.delta ρQ uQ := by
  have hc3 : p.redshiftCubic.toPoly.coeff 3 = p.delta := by
    rw [Cubic.toPoly]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      redshiftCubic_a]; norm_num
  have hPB_deg : p.redshiftCubic.toPoly.natDegree = 3 := natDegree_eq_of_le_of_coeff_ne_zero
    (by rw [Cubic.toPoly]; compute_degree!) (hc3 ▸ p.delta_ne_zero)
  obtain ⟨nB, mB, ρB, uB, hdB, huB, hPB⟩ := exists_real_complex_factorization_aux 3 _
    (fun h0 ↦ p.delta_ne_zero (by rw [h0, coeff_zero] at hc3; exact hc3.symm)) hPB_deg
  obtain ⟨nQ, mQ, ρQ, uQ, hdQ, huQ, hQ7⟩ := exists_real_complex_factorization_aux 7 Q7
    (fun h0 ↦ p.orbitalPolyEight_ne_zero b (by rw [hfac, h0, mul_zero])) hQ7_deg
  exact ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, hdB, hdQ, huB, huQ,
    (by rw [leadingCoeff, hPB_deg, hc3] : p.redshiftCubic.toPoly.leadingCoeff = p.delta) ▸ hPB,
    hQ7_lead ▸ hQ7⟩

private lemma turningPoint_lauricella_given_aux (p : MonopoleBHParams) {b r₀ r : ℝ} (hb : 0 < b)
    (hr₀ : 0 < r₀) (hr : 0 < r) {Q7 : ℝ[X]} (hfac : p.orbitalPolyEight b = (X - C r₀) * Q7)
    (hB_pos : ∀ s ∈ Set.uIcc r₀ r, 0 < p.redshiftCubic.toPoly.eval s)
    (hQ_nz : ∀ s ∈ Set.uIcc r₀ r, Q7.eval s ≠ 0)
    (hsign : ∀ s ∈ Set.Ioo (min r₀ r) (max r₀ r), 0 < (s - r₀) * Q7.eval s) {nB mB nQ mQ : ℕ}
    {ρB : Fin nB → ℝ} {uB : Fin mB → ℂ} {ρQ : Fin nQ → ℝ} {uQ : Fin mQ → ℂ}
    (huB : ∀ j, (uB j).im ≠ 0) (huQ : ∀ j, (uQ j).im ≠ 0)
    (hPB : p.redshiftCubic.toPoly = rcPoly p.delta ρB uB) (hQ7 : Q7 = rcPoly p.delta ρQ uQ) :
    let X₀ := 1 - r / r₀; let tildeEllM4 := p.redshiftCubic.toPoly.eval r₀ / Q7.eval r₀
    let ξ := Sum.elim (fun i ↦ r₀ / (r₀ - ρB i)) (fun i ↦ r₀ / (r₀ - ρQ i))
    let v := Sum.elim (fun j ↦ (r₀ : ℂ) / ((r₀ : ℂ) - uB j))
      (fun j ↦ (r₀ : ℂ) / ((r₀ : ℂ) - uQ j))
    let zParams := Option.elim' (X₀ : ℂ) (Sum.elim (fun i ↦ ((X₀ * ξ i : ℝ) : ℂ))
      (Sum.elim (fun j ↦ (X₀ : ℂ) * v j) (fun j ↦ (X₀ : ℂ) * star (v j))))
    0 ≤ -X₀ * tildeEllM4 ∧ X₀ < 1 ∧ (∀ i, X₀ * ξ i < 1) ∧ (∀ j, (v j).im ≠ 0) ∧
    ((∫ s in min r₀ r..max r₀ r, p.ofkIntegrand b s : ℝ) : ℂ) =
      ((2 * b * r₀ * Real.sqrt (-X₀ * tildeEllM4) : ℝ) : ℂ) *
        Hypergeometric.lauricellaDEuler (1 / 2) (eulerBParams nB nQ mB mQ) (3 / 2) zParams := by
  dsimp only; let X₀ := 1 - r / r₀; let tildeEllM4 := p.redshiftCubic.toPoly.eval r₀ / Q7.eval r₀
  let ξ := Sum.elim (fun i ↦ r₀ / (r₀ - ρB i)) (fun i ↦ r₀ / (r₀ - ρQ i))
  let v := Sum.elim (fun j ↦ (r₀ : ℂ) / ((r₀ : ℂ) - uB j)) (fun j ↦ (r₀ : ℂ) / ((r₀ : ℂ) - uQ j))
  have hv : ∀ j, (v j).im ≠ 0 := fun j ↦ by
    dsimp only [v]; rcases j with j | j <;>
      exact im_ofReal_div_sub_ne_zero hr₀.ne' (by first | exact huB j | exact huQ j)
  rcases eq_or_ne r r₀ with rfl | hr_ne
  · have h1rr : 1 - r / r = 0 := by rw [div_self hr₀.ne', sub_self]
    refine ⟨?_, ?_, fun i ↦ ?_, hv, ?_⟩
    · rw [h1rr, neg_zero, zero_mul]
    · rw [h1rr]; exact zero_lt_one
    · rw [h1rr, zero_mul]; exact zero_lt_one
    · rw [min_self, max_self, intervalIntegral.integral_same, h1rr, neg_zero, zero_mul,
        Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_mul]
  · have hX₀_lt : X₀ < 1 := by dsimp only [X₀]; linarith [div_pos hr hr₀]
    have hX₀_ne : X₀ ≠ 0 :=
      fun h ↦ hr_ne ((div_eq_one_iff_eq hr₀.ne').mp (by dsimp [X₀] at h; linarith))
    have hB0_pos := hB_pos r₀ left_mem_uIcc; have hQ0_ne := hQ_nz r₀ left_mem_uIcc
    have hpos_rad : 0 < -X₀ * tildeEllM4 := by
      let m := (r₀ + r) / 2; have hm : m ∈ Set.Ioo (min r₀ r) (max r₀ r) := by
        rcases hr_ne.lt_or_gt with h | h <;>
          [rw [min_eq_right h.le, max_eq_left h.le]; rw [min_eq_left h.le, max_eq_right h.le]] <;>
          exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      rw [show -X₀ * tildeEllM4 = p.redshiftCubic.toPoly.eval r₀ * ((2 / r₀) * (((m - r₀) *
          Q7.eval m) / (Q7.eval m / Q7.eval r₀))) / Q7.eval r₀ ^ 2 by
        rw [div_div_eq_mul_div, mul_right_comm (m - r₀),
          mul_div_cancel_right₀ _ (hQ_nz m (Ioo_subset_Icc_self hm))]
        dsimp only [tildeEllM4, X₀, m]; field_simp [hr₀.ne', hQ0_ne]; ring]
      exact div_pos (mul_pos hB0_pos (mul_pos (div_pos two_pos hr₀) (div_pos (hsign m hm)
        (uIcc_eval_pos_of_ne hQ0_ne hQ_nz m (Ioo_subset_Icc_self hm))))) (sq_pos_of_ne_zero hQ0_ne)
    have hξ : ∀ i, X₀ * ξ i < 1 := fun i ↦ by
      dsimp only [ξ]; rcases i with i | i <;>
        exact mul_div_sub_lt_one_of_ne_on_uIcc hr₀.ne' fun s hs h ↦
          by first | exact rcPoly_root_not_mem hPB (fun s hs ↦ (hB_pos s hs).ne') i (h ▸ hs)
                   | exact rcPoly_root_not_mem hQ7 hQ_nz i (h ▸ hs)
    refine ⟨hpos_rad.le, hX₀_lt, hξ, hv, ?_⟩
    let g := p.ofkIntegrand b; let sfn : ℝ → ℝ := fun t ↦ r₀ * (1 - X₀ * t)
    have hsub_eq : ∫ s in min r₀ r..max r₀ r, g s = ∫ t in (0 : ℝ)..1, g (sfn t) * (r₀ * |X₀|) := by
      have hc := intervalIntegral.integral_comp_add_mul g (sub_ne_zero.mpr hr_ne)
        r₀ (a := 0) (b := 1)
      simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hc
      rw [intervalIntegral.integral_mul_const, show (fun t ↦ g (sfn t)) = fun t ↦ g (r₀ + (r - r₀) *
        t) from funext fun t ↦ congrArg g (by dsimp only [sfn, X₀]; field_simp [hr₀.ne']; ring),
        show r₀ * |X₀| = |r - r₀| by rw [show r₀ * |X₀| = |r₀| * |X₀| by rw [abs_of_pos hr₀],
          ← abs_mul, show r₀ * X₀ = r₀ - r by dsimp only [X₀]; field_simp [hr₀.ne'], abs_sub_comm]]
      rcases hr_ne.lt_or_gt with h | h <;> [rw [min_eq_right h.le, max_eq_left h.le,
        intervalIntegral.integral_symm r₀ r, hc, abs_of_neg (sub_neg.mpr h)];
        rw [min_eq_left h.le, max_eq_right h.le, hc, abs_of_pos (sub_pos.mpr h)]] <;>
        field_simp [sub_ne_zero.mpr hr_ne]
    have hint_eq : ∫ s in min r₀ r..max r₀ r, g s = b * r₀ * Real.sqrt (-X₀ * tildeEllM4) *
        ∫ t in (0 : ℝ)..1, t ^ ((1 / 2 : ℝ) - 1) * (1 - X₀ * t) ^ ((2 : ℝ) - (1 / 2 : ℝ) - 1) *
          (∏ i, (1 - (X₀ * ξ i) * t) ^ (-negHalfSign nB nQ i)) * (∏ j, (1 - 2 * X₀ * (v j).re * t
            + X₀ ^ 2 * Complex.normSq (v j) * t ^ 2) ^ (-negHalfSign mB mQ j)) := by
      rw [hsub_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht; have ht0 := ht.1; have ht1 := ht.2
      have hratio : ((p.orbitalPolyFour b).eval (sfn t) / (p.orbitalPolyEight b).eval (sfn t)) *
          (r₀ * |X₀|) ^ 2 = ((b * r₀) ^ 2 * (-X₀ * tildeEllM4)) * (t⁻¹ * (1 - X₀ * t) *
            ((p.redshiftCubic.toPoly.eval (sfn t) / p.redshiftCubic.toPoly.eval r₀) /
              (Q7.eval (sfn t) / Q7.eval r₀))) := by
        rw [p.orbitalPolyFour_eq_X_mul_redshiftCubic b, hfac]
        simp only [eval_mul, eval_sub, eval_C,
          eval_X, show sfn t - r₀ = -r₀ * X₀ * t by dsimp only [sfn]; ring, mul_pow, sq_abs]
        dsimp only [sfn, tildeEllM4]; field_simp [hr₀.ne', ht0.ne', hX₀_ne, hQ0_ne, hB0_pos.ne',
          hQ_nz (sfn t) (mul_one_sub_mul_mem_uIcc hr₀.ne' ht0.le ht1)]
      have hquad : ∀ j, 0 < qEval ((X₀ : ℂ) * v j) t := fun j ↦
        one_sub_two_re_add_normSq_pos (by simpa using mul_ne_zero hX₀_ne (hv j)) t
      have hsq_prod := sqrt_prod_div_prod (fun i ↦ (one_sub_mul_pos (hξ (.inl i)) ht0.le ht1).le)
        (fun j ↦ (hquad (.inl j)).le) (fun i ↦ (one_sub_mul_pos (hξ (.inr i)) ht0.le ht1).le)
        (fun j ↦ (hquad (.inr j)).le)
      dsimp only [sfn] at hratio; dsimp only [ξ, v, Sum.elim_inl, Sum.elim_inr] at hsq_prod
      rw [← eval_real_complex_factorization_ratio hPB huB hB0_pos.ne' X₀ t,
        ← eval_real_complex_factorization_ratio hQ7 huQ hQ0_ne X₀ t] at hsq_prod
      rw [p.ofkIntegrand_mul_eq_sqrt b (sfn t) (r₀ * |X₀|) (by positivity), hratio,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ b * r₀),
        Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr ht0.le) (one_sub_mul_pos hX₀_lt ht0.le ht1).le),
        Real.sqrt_mul (inv_nonneg.mpr ht0.le), hsq_prod, sqrt_inv_eq_rpow ht0.le,
        show Real.sqrt (1 - X₀ * t) = (1 - X₀ * t) ^ ((2 : ℝ) - (1 / 2 : ℝ) - 1) by
          rw [Real.sqrt_eq_rpow]; norm_num,
        show t ^ (-(1 / 2 : ℝ)) = t ^ ((1 / 2 : ℝ) - 1) by congr 1; norm_num]
      have hP1 : (∏ i, Sum.elim (fun i ↦ 1 - X₀ * (r₀ / (r₀ - ρB i)) * t)
            (fun i ↦ 1 - X₀ * (r₀ / (r₀ - ρQ i)) * t) i ^ halfSign nB nQ i) =
          ∏ i, (1 - (X₀ * ξ i) * t) ^ (-negHalfSign nB nQ i) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rcases i with _ | _ <;> norm_num [ξ, halfSign, negHalfSign]
      have hP2 : (∏ j, Sum.elim (fun j ↦ qEval (↑X₀ * (↑r₀ / (↑r₀ - uB j))) t)
            (fun j ↦ qEval (↑X₀ * (↑r₀ / (↑r₀ - uQ j))) t) j ^ halfSign mB mQ j) =
          ∏ j, (1 - 2 * X₀ * (v j).re * t + X₀ ^ 2 * Complex.normSq (v j) * t ^ 2) ^
            (-negHalfSign mB mQ j) :=
        Finset.prod_congr rfl fun j _ ↦ congr_arg₂ (· ^ ·)
          (by rcases j with _ | _ <;> (simp [qEval, v, Complex.mul_re, Complex.normSq_mul]; ring))
          (by rcases j with _ | _ <;> norm_num [halfSign, negHalfSign])
      rw [hP1, hP2]; simp only [mul_assoc]
    rw [hint_eq, Complex.ofReal_mul,
      Hypergeometric.integral_rescaled_incompleteEuler_quad_eq_lauricellaDEuler
        (negHalfSign nB nQ) (negHalfSign mB mQ) (2 : ℝ) ξ (u := v) (a := 1 / 2) (w := X₀)
        (by norm_num) hX₀_lt hξ hv,
      show Option.elim' ((1 + (1 / 2 : ℝ) - 2 : ℝ) : ℂ) _ = eulerBParams nB nQ mB mQ by
        ext x; rcases x with _ | ((_ | _) | (_ | _) | (_ | _)) <;>
          simp [eulerBParams, angleBParams, halfSignC, negHalfSign]; norm_num,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
    dsimp only [X₀]; push_cast; ring

private lemma ofk_sign_setup (p : MonopoleBHParams) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hr : p.outerTurningPoint b ≤ r) {Q7 : ℝ[X]}
    (hQ7_pos : ∀ s, p.outerTurningPoint b ≤ s → 0 < Q7.eval s) :
    (∀ s ∈ Set.uIcc (p.outerTurningPoint b) r, 0 < p.redshiftCubic.toPoly.eval s) ∧
      (∀ s ∈ Set.uIcc (p.outerTurningPoint b) r, Q7.eval s ≠ 0) ∧
      (∀ s ∈ Set.Ioo (min (p.outerTurningPoint b) r) (max (p.outerTurningPoint b) r),
        0 < (s - p.outerTurningPoint b) * Q7.eval s) :=
  ⟨fun _ hs ↦ p.redshiftCubic_eval_pos_of_gt_outerRedshiftRadius
     ((p.outerRedshiftRadius_lt_outerTurningPoint hb).trans_le (Set.uIcc_of_le hr ▸ hs).1),
   fun s hs ↦ (hQ7_pos s (Set.uIcc_of_le hr ▸ hs).1).ne', fun s hs ↦ by
     rw [min_eq_left hr, max_eq_right hr] at hs
     exact mul_pos (sub_pos.mpr hs.1) (hQ7_pos s hs.1.le)⟩

private lemma osk_sign_setup (p : MonopoleBHParams) {b r : ℝ}
    (hlo : max p.eventHorizon p.outerRedshiftRadius < r) (hr : r ≤ p.innerTurningPoint b)
    {Q7 : ℝ[X]} (hQ7_neg : ∀ s ∈ Set.Ioc (max p.eventHorizon p.outerRedshiftRadius)
      (p.innerTurningPoint b), Q7.eval s < 0) :
    0 < r ∧ (∀ s ∈ Set.uIcc (p.innerTurningPoint b) r, 0 < p.redshiftCubic.toPoly.eval s) ∧
      (∀ s ∈ Set.uIcc (p.innerTurningPoint b) r, Q7.eval s ≠ 0) ∧
      (∀ s ∈ Set.Ioo (min (p.innerTurningPoint b) r) (max (p.innerTurningPoint b) r),
        0 < (s - p.innerTurningPoint b) * Q7.eval s) :=
  ⟨p.outerRedshiftRadius_pos.trans ((le_max_right _ _).trans_lt hlo),
   fun _ hs ↦ p.redshiftCubic_eval_pos_of_gt_outerRedshiftRadius
     (((le_max_right _ _).trans_lt hlo).trans_le
       (by rw [Set.uIcc_comm, Set.uIcc_of_le hr] at hs; exact hs.1)),
   fun s hs ↦ by
     rw [Set.uIcc_comm, Set.uIcc_of_le hr] at hs
     exact (hQ7_neg s ⟨hlo.trans_le hs.1, hs.2⟩).ne,
   fun s hs ↦ by
     rw [min_eq_right hr, max_eq_left hr] at hs
     exact mul_pos_of_neg_of_neg (sub_neg.mpr hs.2) (hQ7_neg s ⟨hlo.trans hs.1, hs.2.le⟩)⟩

/-- Repaired OFK Lauricella `F_D^{(11)}` Euler integral representation (Eqs. (544)–(562)):
replaces `2 b^2` with `2 b r_d`, `X` with `-X`, and `{\tilde{c}_j}` with `{\tilde{c}_j X}`. -/
theorem ofkDeltaPhi_eq_lauricellaDEuler (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hr : p.outerTurningPoint b ≤ r) :
    ∃ (nB mB nQ mQ : ℕ) (ρB : Fin nB → ℝ) (uB : Fin mB → ℂ) (ρQ : Fin nQ → ℝ)
      (uQ : Fin mQ → ℂ) (Q7 : ℝ[X]),
      nB + 2 * mB = 3 ∧ nQ + 2 * mQ = 7 ∧ (∀ j, 0 < (uB j).im) ∧ (∀ j, 0 < (uQ j).im) ∧
      p.orbitalPolyEight b = (X - C (p.outerTurningPoint b)) * Q7 ∧
      0 < Q7.eval (p.outerTurningPoint b) ∧
      p.redshiftCubic.toPoly = C p.delta * (∏ i, (X - C (ρB i))) *
        (∏ j, (X ^ 2 - C (2 * (uB j).re) * X + C (Complex.normSq (uB j)))) ∧
      Q7 = C p.delta * (∏ i, (X - C (ρQ i))) *
        (∏ j, (X ^ 2 - C (2 * (uQ j).re) * X + C (Complex.normSq (uQ j)))) ∧
      let rd := p.outerTurningPoint b
      let X₀ := 1 - r / rd
      let tildeEllM4 := p.redshiftCubic.toPoly.eval rd / Q7.eval rd
      let ξ := Sum.elim (fun i ↦ rd / (rd - ρB i)) (fun i ↦ rd / (rd - ρQ i))
      let v := Sum.elim (fun j ↦ (rd : ℂ) / ((rd : ℂ) - uB j))
        (fun j ↦ (rd : ℂ) / ((rd : ℂ) - uQ j))
      let bParams := Option.elim' ((-1 / 2 : ℝ) : ℂ)
        (Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
          (Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
            (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))))
      let zParams := Option.elim' (X₀ : ℂ)
        (Sum.elim (fun i ↦ ((X₀ * ξ i : ℝ) : ℂ))
          (Sum.elim (fun j ↦ (X₀ : ℂ) * v j) (fun j ↦ (X₀ : ℂ) * star (v j))))
      0 ≤ -X₀ * tildeEllM4 ∧ (∀ i, X₀ * ξ i < 1) ∧ (∀ j, (v j).im ≠ 0) ∧
      ((p.ofkDeltaPhi b r : ℝ) : ℂ) =
        ((2 * b * rd * Real.sqrt (-X₀ * tildeEllM4) : ℝ) : ℂ) *
          Hypergeometric.lauricellaDEuler (1 / 2) bParams (3 / 2) zParams := by
  let rd := p.outerTurningPoint b
  obtain ⟨Q7, hQ7d, hQ7l, hfac, hQ7p⟩ := p.orbitalPolyEight_eq_sub_outerTurningPoint_mul hb
  obtain ⟨hBp, hQnz, hsg⟩ := p.ofk_sign_setup hb hr (hQ7p hHor)
  obtain ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, hdB, hdQ, huB, huQ, hPB, hQ7⟩ :=
    p.exists_poly_factorizations_aux hQ7d hQ7l hfac
  obtain ⟨h0, _, hξ, hv, heq⟩ := turningPoint_lauricella_given_aux p
    (p.criticalImpactParam_pos.trans hb) (p.outerTurningPoint_pos hb)
    ((p.outerTurningPoint_pos hb).trans_le hr) hfac hBp hQnz hsg
    (fun j ↦ (huB j).ne') (fun j ↦ (huQ j).ne') hPB hQ7
  exact ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, Q7, hdB, hdQ, huB, huQ, hfac, hQ7p hHor rd le_rfl,
    hPB, hQ7, h0, hξ, hv, (by rw [ofkDeltaPhi_apply, min_eq_left hr, max_eq_right hr] :
      p.ofkDeltaPhi b r = ∫ s in min rd r..max rd r, p.ofkIntegrand b s) ▸ heq⟩

/-- Repaired OSK Lauricella `F_D^{(11)}` Euler integral representation (Eq. (576)):
valid for `max r_+ r_5 < r ≤ r_f`, with `X = 1 - r / r_f ∈ [0, 1)` and `tildeEllM4 < 0`. -/
theorem oskDeltaPhi_eq_lauricellaDEuler (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ} (hb : p.criticalImpactParam < b)
    (hlo : max p.eventHorizon p.outerRedshiftRadius < r) (hr : r ≤ p.innerTurningPoint b) :
    ∃ (nB mB nQ mQ : ℕ) (ρB : Fin nB → ℝ) (uB : Fin mB → ℂ) (ρQ : Fin nQ → ℝ)
      (uQ : Fin mQ → ℂ) (Q7 : ℝ[X]),
      nB + 2 * mB = 3 ∧ nQ + 2 * mQ = 7 ∧ (∀ j, 0 < (uB j).im) ∧ (∀ j, 0 < (uQ j).im) ∧
      p.orbitalPolyEight b = (X - C (p.innerTurningPoint b)) * Q7 ∧
      Q7.eval (p.innerTurningPoint b) < 0 ∧
      p.redshiftCubic.toPoly = C p.delta * (∏ i, (X - C (ρB i))) *
        (∏ j, (X ^ 2 - C (2 * (uB j).re) * X + C (Complex.normSq (uB j)))) ∧
      Q7 = C p.delta * (∏ i, (X - C (ρQ i))) *
        (∏ j, (X ^ 2 - C (2 * (uQ j).re) * X + C (Complex.normSq (uQ j)))) ∧
      let rf := p.innerTurningPoint b
      let X₀ := 1 - r / rf
      let tildeEllM4 := p.redshiftCubic.toPoly.eval rf / Q7.eval rf
      let ξ := Sum.elim (fun i ↦ rf / (rf - ρB i)) (fun i ↦ rf / (rf - ρQ i))
      let v := Sum.elim (fun j ↦ (rf : ℂ) / ((rf : ℂ) - uB j))
        (fun j ↦ (rf : ℂ) / ((rf : ℂ) - uQ j))
      let bParams := Option.elim' ((-1 / 2 : ℝ) : ℂ)
        (Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
          (Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
            (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))))
      let zParams := Option.elim' (X₀ : ℂ)
        (Sum.elim (fun i ↦ ((X₀ * ξ i : ℝ) : ℂ))
          (Sum.elim (fun j ↦ (X₀ : ℂ) * v j) (fun j ↦ (X₀ : ℂ) * star (v j))))
      0 ≤ -X₀ * tildeEllM4 ∧ X₀ < 1 ∧ (∀ i, X₀ * ξ i < 1) ∧ (∀ j, (v j).im ≠ 0) ∧
      ((p.oskDeltaPhi b r : ℝ) : ℂ) =
        ((2 * b * rf * Real.sqrt (-X₀ * tildeEllM4) : ℝ) : ℂ) *
          Hypergeometric.lauricellaDEuler (1 / 2) bParams (3 / 2) zParams := by
  let rf := p.innerTurningPoint b
  have hHor : p.eventHorizon < rf := (le_max_left _ _).trans_lt (hlo.trans_le hr)
  obtain ⟨Q7, hQ7d, hQ7l, hfac, hQ7n⟩ := p.orbitalPolyEight_eq_sub_innerTurningPoint_mul hreg hb
  obtain ⟨hrp, hBp, hQnz, hsg⟩ := p.osk_sign_setup hlo hr (hQ7n hHor)
  obtain ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, hdB, hdQ, huB, huQ, hPB, hQ7⟩ :=
    p.exists_poly_factorizations_aux hQ7d hQ7l hfac
  obtain ⟨h0, hX0, hξ, hv, heq⟩ := turningPoint_lauricella_given_aux p
    (p.criticalImpactParam_pos.trans hb) (p.innerTurningPoint_pos hreg hb) hrp hfac
    hBp hQnz hsg (fun j ↦ (huB j).ne') (fun j ↦ (huQ j).ne') hPB hQ7
  exact ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, Q7, hdB, hdQ, huB, huQ, hfac,
    hQ7n hHor rf ⟨hlo.trans_le hr, le_rfl⟩, hPB, hQ7, h0, hX0, hξ, hv,
    (by rw [oskDeltaPhi_apply, min_eq_right hr, max_eq_left hr] :
      p.oskDeltaPhi b r = ∫ s in min rf r..max rf r, p.ofkIntegrand b s) ▸ heq⟩

/-! ### 2. Real-Roots Specializations (`lauricellaDEulerReal`) -/

private lemma cubic_toPoly_eq_mul_realRoots_of_discr_nonneg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) :
    P.toPoly = C P.a * (X - C P.realRoot1) * (X - C P.realRoot2) * (X - C P.realRoot3) := by
  rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with h0 | hpos
  · have hΔ₁ : P.deltaOne = 0 := by
      have hsyz := Cubic.twentySeven_mul_sq_mul_discr P; rw [← h0] at hsyz
      nlinarith [sq_nonneg P.deltaOne, mul_nonneg (by positivity : 0 ≤ 27 * P.a ^ 2) hdisc]
    have hr : ∀ r ∈ ({P.realRoot1, P.realRoot2, P.realRoot3} : Finset ℝ),
        r = -P.b / (3 * P.a) := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> [rw [Cubic.realRoot1_def]; rw [Cubic.realRoot2_def];
        rw [Cubic.realRoot3_def]] <;> · rw [← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    rw [hr P.realRoot1 (by simp), hr P.realRoot2 (by simp), hr P.realRoot3 (by simp),
      Cubic.C_mul_prod_X_sub_C_eq, Cubic.deltaZero_def, Cubic.deltaOne_def] at *
    have hc : P.c = P.b ^ 2 / (3 * P.a) := (eq_div_iff (by positivity)).mpr (by linarith)
    have hd : P.d = (9 * P.a * P.b * P.c - 2 * P.b ^ 3) / (27 * P.a ^ 2) :=
      (eq_div_iff (by positivity)).mpr (by linarith)
    congr 1; ext <;> [rfl; (field_simp [ha.ne']; ring); (rw [hc]; field_simp [ha.ne']; ring);
      (rw [hd, hc]; field_simp [ha.ne']; ring)]
  · exact Cubic.toPoly_eq_mul_realRoots ha hdisc hpos

private lemma realRoots_PB_lin_aux (p : MonopoleBHParams) (hdiscB : 0 ≤ p.redshiftCubic.discr) :
    p.redshiftCubic.toPoly = C p.delta * (∏ i : Fin 3, (X - C (![p.redshiftCubic.realRoot1,
      p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3] i))) := by
  rw [p.redshiftCubic_toPoly_eq_mul_realRoots hdiscB, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma realRoots_Q7_factorization_aux (p : MonopoleBHParams)
    (hdiscA : 0 ≤ p.horizonCubic.discr) {R3 : Cubic ℝ} (hR3a : R3.a = 1)
    (hdiscR : 0 ≤ R3.discr) (rOther : ℝ) :
    p.horizonCubic.toPoly * (X - C rOther) * R3.toPoly =
      C p.delta * (∏ j : Fin 7, (X - C (![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2,
        p.horizonCubic.realRoot3, rOther, R3.realRoot1, R3.realRoot2, R3.realRoot3] j))) := by
  rw [p.horizonCubic_toPoly_eq_mul_realRoots hdiscA, cubic_toPoly_eq_mul_realRoots_of_discr_nonneg
    (by rw [hR3a]; exact one_pos) hdiscR, hR3a, map_one, one_mul]
  iterate 6 rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_one]; simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private lemma turningPoint_lauricella_real_aux (p : MonopoleBHParams) {b r₀ r : ℝ} (hb : 0 < b)
    (hr₀ : 0 < r₀) (hr : 0 < r) {Q7 : ℝ[X]} (hfac : p.orbitalPolyEight b = (X - C r₀) * Q7)
    (hB_pos : ∀ s ∈ Set.uIcc r₀ r, 0 < p.redshiftCubic.toPoly.eval s)
    (hQ_nz : ∀ s ∈ Set.uIcc r₀ r, Q7.eval s ≠ 0)
    (hsign : ∀ s ∈ Set.Ioo (min r₀ r) (max r₀ r), 0 < (s - r₀) * Q7.eval s)
    {ρB : Fin 3 → ℝ} {ρQ : Fin 7 → ℝ}
    (hPB_lin : p.redshiftCubic.toPoly = C p.delta * (∏ i : Fin 3, (X - C (ρB i))))
    (hQ7_lin : Q7 = C p.delta * (∏ j : Fin 7, (X - C (ρQ j)))) :
    let X₀ := 1 - r / r₀; let tildeEllM4 := (∏ i : Fin 3, (r₀ - ρB i)) / (∏ j : Fin 7, (r₀ - ρQ j))
    let bReal : Option (Fin 3 ⊕ Fin 7) → ℝ :=
      Option.elim' (-1 / 2) (Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2))
    let ξReal : Option (Fin 3 ⊕ Fin 7) → ℝ := Option.elim' X₀
      (Sum.elim (fun i ↦ X₀ * r₀ / (r₀ - ρB i)) (fun j ↦ X₀ * r₀ / (r₀ - ρQ j)))
    0 ≤ -X₀ * tildeEllM4 ∧ (∀ k, ξReal k < 1) ∧
      ∫ s in min r₀ r..max r₀ r, p.ofkIntegrand b s = 2 * b * r₀ * Real.sqrt (-X₀ * tildeEllM4) *
        Hypergeometric.lauricellaDEulerReal (1 / 2) bReal (3 / 2) ξReal := by
  dsimp only; let X₀ := 1 - r / r₀
  let bReal : Option (Fin 3 ⊕ Fin 7) → ℝ := Option.elim' (-1 / 2) (negHalfSign 3 7)
  let ξReal : Option (Fin 3 ⊕ Fin 7) → ℝ := Option.elim' X₀
    (Sum.elim (fun i ↦ X₀ * r₀ / (r₀ - ρB i)) (fun j ↦ X₀ * r₀ / (r₀ - ρQ j)))
  have hPB := lin_eq_rcPoly_elim0 hPB_lin; have hQ7 := lin_eq_rcPoly_elim0 hQ7_lin
  have htilde : p.redshiftCubic.toPoly.eval r₀ / Q7.eval r₀ =
      (∏ i : Fin 3, (r₀ - ρB i)) / (∏ j : Fin 7, (r₀ - ρQ j)) := by
    rw [eval_real_complex_factorization_eval hPB r₀, eval_real_complex_factorization_eval hQ7 r₀]
    simp only [Fintype.prod_empty, mul_one, mul_div_mul_left _ _ p.delta_ne_zero]
  obtain ⟨h0, hX0, hξ, _, heq⟩ := turningPoint_lauricella_given_aux p hb hr₀ hr hfac hB_pos hQ_nz
    hsign (fun j ↦ j.elim0) (fun j ↦ j.elim0) hPB hQ7
  have hξ' : ∀ k, ξReal k < 1 := fun k ↦ by
    rcases k with _ | (i | j); exacts [hX0, by simpa [ξReal, mul_div_assoc] using hξ (.inl i),
      by simpa [ξReal, mul_div_assoc] using hξ (.inr j)]
  refine ⟨htilde ▸ h0, hξ', Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_mul, heq, htilde]; congr 1
  rw [← Hypergeometric.lauricellaDEuler_comp_equiv (Equiv.optionCongr (emptyQuadEquiv _)),
    ← Hypergeometric.lauricellaDEuler_eq_of_real bReal (by norm_num) (by norm_num) hξ']
  congr 1; · norm_num
  · funext k; rcases k with _ | (_ | _) <;> rfl
  · norm_num
  · funext k; rcases k with _ | (i | j); exacts [rfl,
      congr_arg ((↑) : ℝ → ℂ) (mul_div_assoc (1 - r / r₀) r₀ (r₀ - ρB i)).symm,
      congr_arg ((↑) : ℝ → ℂ) (mul_div_assoc (1 - r / r₀) r₀ (r₀ - ρQ j)).symm]

private lemma ofk_Q7_realRoots_aux (p : MonopoleBHParams) {b : ℝ} (hb : p.criticalImpactParam < b)
    (hHor : p.eventHorizon < p.outerTurningPoint b) (hdiscA : 0 ≤ p.horizonCubic.discr)
    {R3 : Cubic ℝ} (hR3a : R3.a = 1) (hdiscR : 0 ≤ R3.discr)
    (hfac8 : p.orbitalPolyEight b = p.horizonCubic.toPoly * (X - C (p.outerTurningPoint b)) *
      (X - C (p.innerTurningPoint b)) * R3.toPoly) :
    let rd := p.outerTurningPoint b; let rf := p.innerTurningPoint b
    let Q7 : ℝ[X] := p.horizonCubic.toPoly * (X - C rf) * R3.toPoly
    p.orbitalPolyEight b = (X - C rd) * Q7 ∧ (∀ s, rd ≤ s → 0 < Q7.eval s) ∧
      Q7 = C p.delta * (∏ j : Fin 7, (X - C (![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2,
        p.horizonCubic.realRoot3, rf, R3.realRoot1, R3.realRoot2, R3.realRoot3] j))) := by
  intro rd rf Q7; have hfac_Q7 : p.orbitalPolyEight b = (X - C rd) * Q7 := by rw [hfac8]; ring
  refine ⟨hfac_Q7, fun s hs ↦ ?_, p.realRoots_Q7_factorization_aux hdiscA hR3a hdiscR rf⟩
  obtain ⟨Q7', _, _, hfac', hpos'⟩ := p.orbitalPolyEight_eq_sub_outerTurningPoint_mul hb
  rw [mul_left_cancel₀ (X_sub_C_ne_zero rd) (hfac_Q7.symm.trans hfac')]; exact hpos' hHor s hs

/-- Real-roots specialization of the OFK Lauricella formula via `lauricellaDEulerReal`
whenever `P_A`, `P_B`, and the residual cubic `R3` all split over `ℝ`. -/
theorem ofkDeltaPhi_eq_lauricellaDEulerReal (p : MonopoleBHParams) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hr : p.outerTurningPoint b ≤ r)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {R3 : Cubic ℝ} (hR3a : R3.a = 1) (hdiscR : 0 ≤ R3.discr)
    (hfac8 : p.orbitalPolyEight b =
      p.horizonCubic.toPoly * (X - C (p.outerTurningPoint b)) *
        (X - C (p.innerTurningPoint b)) * R3.toPoly) :
    let rd := p.outerTurningPoint b
    let rf := p.innerTurningPoint b
    let ρB : Fin 3 → ℝ :=
      ![p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let ρQ : Fin 7 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        rf, R3.realRoot1, R3.realRoot2, R3.realRoot3]
    let X₀ := 1 - r / rd
    let tildeEllM4 := (∏ i : Fin 3, (rd - ρB i)) / (∏ j : Fin 7, (rd - ρQ j))
    let bReal : Option (Fin 3 ⊕ Fin 7) → ℝ :=
      Option.elim' (-1 / 2) (Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2))
    let ξReal : Option (Fin 3 ⊕ Fin 7) → ℝ :=
      Option.elim' X₀ (Sum.elim (fun i ↦ X₀ * rd / (rd - ρB i))
        (fun j ↦ X₀ * rd / (rd - ρQ j)))
    0 ≤ -X₀ * tildeEllM4 ∧ (∀ k, ξReal k < 1) ∧
      p.ofkDeltaPhi b r =
        2 * b * rd * Real.sqrt (-X₀ * tildeEllM4) *
          Hypergeometric.lauricellaDEulerReal (1 / 2) bReal (3 / 2) ξReal := by
  obtain ⟨hfac_Q7, hQ7_pos, hQ7_lin⟩ := p.ofk_Q7_realRoots_aux hb hHor hdiscA hR3a hdiscR hfac8
  obtain ⟨hB_pos, hQ_nz, hsign⟩ := p.ofk_sign_setup hb hr hQ7_pos
  obtain ⟨h0, hξ, heq⟩ := turningPoint_lauricella_real_aux p (p.criticalImpactParam_pos.trans hb)
    (p.outerTurningPoint_pos hb) ((p.outerTurningPoint_pos hb).trans_le hr) hfac_Q7 hB_pos hQ_nz
    hsign (p.realRoots_PB_lin_aux hdiscB) hQ7_lin
  exact ⟨h0, hξ, (by rw [ofkDeltaPhi_apply, min_eq_left hr, max_eq_right hr] :
    p.ofkDeltaPhi b r = ∫ s in min (p.outerTurningPoint b) r..max (p.outerTurningPoint b) r,
      p.ofkIntegrand b s) ▸ heq⟩

/-- Real-roots specialization of the OSK Lauricella formula via `lauricellaDEulerReal`
whenever `P_A`, `P_B`, and the residual cubic `R3` all split over `ℝ`. -/
theorem oskDeltaPhi_eq_lauricellaDEulerReal (p : MonopoleBHParams)
    (hreg : p.photonCubic.discr < 0 ∨ p.coupling ≤ 0) {b r : ℝ}
    (hb : p.criticalImpactParam < b) (hlo : max p.eventHorizon p.outerRedshiftRadius < r)
    (hr : r ≤ p.innerTurningPoint b)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {R3 : Cubic ℝ} (hR3a : R3.a = 1) (hdiscR : 0 ≤ R3.discr)
    (hfac8 : p.orbitalPolyEight b =
      p.horizonCubic.toPoly * (X - C (p.outerTurningPoint b)) *
        (X - C (p.innerTurningPoint b)) * R3.toPoly) :
    let rd := p.outerTurningPoint b
    let rf := p.innerTurningPoint b
    let ρB : Fin 3 → ℝ :=
      ![p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let ρQ : Fin 7 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        rd, R3.realRoot1, R3.realRoot2, R3.realRoot3]
    let X₀ := 1 - r / rf
    let tildeEllM4 := (∏ i : Fin 3, (rf - ρB i)) / (∏ j : Fin 7, (rf - ρQ j))
    let bReal : Option (Fin 3 ⊕ Fin 7) → ℝ :=
      Option.elim' (-1 / 2) (Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2))
    let ξReal : Option (Fin 3 ⊕ Fin 7) → ℝ :=
      Option.elim' X₀ (Sum.elim (fun i ↦ X₀ * rf / (rf - ρB i))
        (fun j ↦ X₀ * rf / (rf - ρQ j)))
    0 ≤ -X₀ * tildeEllM4 ∧ (∀ k, ξReal k < 1) ∧
      p.oskDeltaPhi b r =
        2 * b * rf * Real.sqrt (-X₀ * tildeEllM4) *
          Hypergeometric.lauricellaDEulerReal (1 / 2) bReal (3 / 2) ξReal := by
  let rd := p.outerTurningPoint b; let rf := p.innerTurningPoint b
  let Q7 : ℝ[X] := p.horizonCubic.toPoly * (X - C rd) * R3.toPoly
  have hfac_Q7 : p.orbitalPolyEight b = (X - C rf) * Q7 := by rw [hfac8]; ring
  have hQ7_neg : ∀ s ∈ Set.Ioc (max p.eventHorizon p.outerRedshiftRadius) rf, Q7.eval s < 0 := by
    obtain ⟨Q7', _, _, hfac', hneg'⟩ := p.orbitalPolyEight_eq_sub_innerTurningPoint_mul hreg hb
    rw [mul_left_cancel₀ (X_sub_C_ne_zero rf) (hfac_Q7.symm.trans hfac')]
    exact hneg' ((le_max_left _ _).trans_lt (hlo.trans_le hr))
  obtain ⟨hr_pos, hB_pos, hQ_nz, hsign⟩ := p.osk_sign_setup hlo hr hQ7_neg
  obtain ⟨h0, hξ, heq⟩ := turningPoint_lauricella_real_aux p (p.criticalImpactParam_pos.trans hb)
    (p.innerTurningPoint_pos hreg hb) hr_pos hfac_Q7 hB_pos hQ_nz hsign
    (p.realRoots_PB_lin_aux hdiscB) (p.realRoots_Q7_factorization_aux hdiscA hR3a hdiscR rd)
  exact ⟨h0, hξ, (by rw [oskDeltaPhi_apply, min_eq_right hr, max_eq_left hr] :
    p.oskDeltaPhi b r = ∫ s in min rf r..max rf r, p.ofkIntegrand b s) ▸ heq⟩

/-! ### 3. Light Deflection Angle `F_D^{(11)}` Euler Formulas -/

private lemma complex_prod_sum_elim_eq_real {nB mB nQ mQ : ℕ}
    {ξ : Fin nB ⊕ Fin nQ → ℝ} {v : Fin mB ⊕ Fin mQ → ℂ} {z : ℝ}
    (hlin : ∀ i, 0 ≤ 1 - ξ i * z) (hv : ∀ j, (v j).im ≠ 0) :
    let zA := Sum.elim (fun i ↦ ((ξ i : ℝ) : ℂ)) (Sum.elim v (fun j ↦ star (v j)))
    (∏ k, (1 - zA k * (z : ℂ)) ^ (-angleBParams nB nQ mB mQ k)) = (((∏ i, (1 - ξ i * z) ^
      halfSign nB nQ i) * (∏ j, qEval (v j) z ^ halfSign mB mQ j) : ℝ) : ℂ) := by
  have hm1 : -((-1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hm2 : -((1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  dsimp only [angleBParams, halfSignC]; rw [Fintype.prod_sum_type]
  conv_lhs => rhs; rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  simp only [Sum.elim_inl, Sum.elim_inr]; congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ ?_
  · rw [show 1 - ((ξ k : ℝ) : ℂ) * (z : ℂ) = ((1 - ξ k * z : ℝ) : ℂ) by push_cast; rfl]
    rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> [rw [hm1]; rw [hm2]] <;>
      exact (Complex.ofReal_cpow (hlin _) _).symm
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> [rw [hm1]; rw [hm2]] <;>
      exact Hypergeometric.lauricellaDEuler_conj_pair (hv _) _ z

private lemma lightDeflectionAngle_euler_aux (p : MonopoleBHParams) {b rd : ℝ} (hb : 0 < b)
    (hrd_pos : 0 < rd) (hintIoi : IntegrableOn (p.ofkIntegrand b) (Set.Ioi rd) volume)
    {Q7 : ℝ[X]} (hfac : p.orbitalPolyEight b = (X - C rd) * Q7)
    (hB_pos : ∀ s, rd ≤ s → 0 < p.redshiftCubic.toPoly.eval s)
    (hQ_pos : ∀ s, rd ≤ s → 0 < Q7.eval s) {nB mB nQ mQ : ℕ} {ρB : Fin nB → ℝ}
    {uB : Fin mB → ℂ} {ρQ : Fin nQ → ℝ} {uQ : Fin mQ → ℂ} (hdB : nB + 2 * mB = 3)
    (hdQ : nQ + 2 * mQ = 7) (huB : ∀ j, (uB j).im ≠ 0) (huQ : ∀ j, (uQ j).im ≠ 0)
    (hPB : p.redshiftCubic.toPoly = rcPoly p.delta ρB uB) (hQ7 : Q7 = rcPoly p.delta ρQ uQ) :
    let ξ := Sum.elim (fun i ↦ ρB i / rd) (fun i ↦ ρQ i / rd)
    let v := Sum.elim (fun j ↦ uB j / (rd : ℂ)) (fun j ↦ uQ j / (rd : ℂ))
    let zAngle := Sum.elim (fun i ↦ ((ξ i : ℝ) : ℂ)) (Sum.elim v (fun j ↦ star (v j)))
    (∀ i, ξ i < 1) ∧ (∀ j, (v j).im ≠ 0) ∧
      ((2 * (∫ r in Set.Ioi rd, p.ofkIntegrand b r) - Real.pi : ℝ) : ℂ) =
        (4 * (b / rd) : ℂ) * Hypergeometric.lauricellaDEuler 1 (angleBParams nB nQ mB mQ)
          (3 / 2) zAngle - (Real.pi : ℂ) := by
  intro ξ v zAngle
  have hξ : ∀ i, ξ i < 1 := fun i ↦ by
    dsimp only [ξ]; rcases i with i | i <;> refine (div_lt_one hrd_pos).mpr (lt_of_not_ge ?_)
    exacts [rcPoly_root_not_mem hPB (S := Set.Ici rd) (fun s hs ↦ (hB_pos s hs).ne') i,
      rcPoly_root_not_mem hQ7 (S := Set.Ici rd) (fun s hs ↦ (hQ_pos s hs).ne') i]
  have hv : ∀ j, (v j).im ≠ 0 := fun j ↦ by
    dsimp only [v]; rcases j with j | j <;> simpa [Complex.div_im, hrd_pos.ne'] using
      (by first | exact huB j | exact huQ j)
  refine ⟨hξ, hv, ?_⟩
  let G : ℝ → ℝ := fun z ↦ (1 - z) ^ (-(1 / 2 : ℝ)) *
    (∏ i, (1 - ξ i * z) ^ halfSign nB nQ i) * (∏ j, qEval (v j) z ^ halfSign mB mQ j)
  have hlin_pos : ∀ i (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 → 0 < 1 - ξ i * z :=
    fun i _ hz ↦ one_sub_mul_pos (hξ i) hz.1 hz.2
  have hG_int : IntervalIntegrable G volume 0 1 :=
    ((intervalIntegrable_inv_sqrt_sub_right 0 1 zero_le_one).mul_continuousOn
      ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ContinuousOn.mul
        (continuousOn_finsetProd Finset.univ (f := fun i z ↦ (1 - ξ i * z) ^ halfSign nB nQ i)
          fun i _ ↦ continuousOn_of_forall_continuousAt fun z hz ↦
            ContinuousAt.rpow (by fun_prop : ContinuousAt (fun t ↦ 1 - ξ i * t) z)
              continuousAt_const (Or.inl (hlin_pos i z hz).ne'))
        (continuousOn_finsetProd Finset.univ (f := fun j z ↦ qEval (v j) z ^ halfSign mB mQ j)
          fun j _ ↦ continuousOn_of_forall_continuousAt fun z _ ↦
            ContinuousAt.rpow (by fun_prop : ContinuousAt (fun t ↦ qEval (v j) t) z)
              continuousAt_const (Or.inl (one_sub_two_re_add_normSq_pos (hv j) z).ne')))).congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [G, Pi.mul_apply]; ring)
  let f := p.ofkIntegrand b
  have hsub : ∀ R : ℝ, rd < R → ∫ r in rd..R, f r = (b / rd) * ∫ z in (rd / R)..1, G z := by
    intro R hR; have hR0 := hrd_pos.trans hR; have hz₀ := div_pos hrd_pos hR0
    have hz₀_lt := (div_lt_one hR0).mpr hR; let φ : ℝ → ℝ := fun z ↦ rd / z
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (f := φ)
      (f' := fun z ↦ -rd / z ^ 2) (g := f)
      (by rw [Set.uIcc_of_le hz₀_lt.le]; exact (continuousOn_const.div continuousOn_id
        fun z hz ↦ (hz₀.trans_le hz.1).ne'))
      (fun z hz ↦ ((hasDerivAt_const z rd).fun_div (hasDerivAt_id' z)
        (hz₀.trans (min_eq_left hz₀_lt.le ▸ hz.1)).ne').congr_deriv (by ring))
      (fun _ _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrd_pos.le) (sq_nonneg _))
    rw [show φ (rd / R) = R by dsimp only [φ]; field_simp [hR0.ne'], show φ 1 = rd by
      dsimp only [φ]; ring, intervalIntegral.integral_symm rd R] at hcomp
    rw [← neg_neg (∫ x in rd..R, f x), ← hcomp, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_iff.mpr
      (measure_mono_null (fun z hz ↦ ?_) (measure_singleton 1)))
    change z = 1; by_contra hz1; apply hz; intro hmem; rw [Set.uIoc_of_le hz₀_lt.le] at hmem
    have hz_pos := hz₀.trans hmem.1; have hz_lt := hmem.2.lt_of_ne hz1
    have h1z := sub_pos.mpr hz_lt; have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_pos.le, hz_lt.le⟩
    have hPB_ev := eval_real_complex_factorization_inv hPB hrd_pos.ne' hz_pos.ne'
    have hQ7_ev := eval_real_complex_factorization_inv hQ7 hrd_pos.ne' hz_pos.ne'
    rw [hdB] at hPB_ev; rw [hdQ] at hQ7_ev
    set PB_rat := (∏ i : Fin nB, (1 - (ρB i / rd) * z)) * (∏ j, qEval (uB j / (rd : ℂ)) z)
    set Q7_rat := (∏ i : Fin nQ, (1 - (ρQ i / rd) * z)) * (∏ j, qEval (uQ j / (rd : ℂ)) z)
    have hQ7_pos : 0 < Q7_rat := mul_pos (Finset.prod_pos fun i _ ↦ hlin_pos (.inr i) z hz01)
      (Finset.prod_pos fun j _ ↦ one_sub_two_re_add_normSq_pos (hv (.inr j)) z)
    have hrat : ((p.orbitalPolyFour b).eval (rd / z) / (p.orbitalPolyEight b).eval (rd / z)) *
        (rd / z ^ 2) ^ 2 = (b / rd) ^ 2 * ((1 - z)⁻¹ * (PB_rat / Q7_rat)) := by
      rw [p.orbitalPolyFour_eq_X_mul_redshiftCubic b, hfac]; simp only [eval_mul, eval_sub,
        eval_C, eval_X, hPB_ev, hQ7_ev, show rd / z - rd = rd / z * (1 - z) by
          field_simp [hz_pos.ne']]
      field_simp [p.delta_ne_zero, hrd_pos.ne', hz_pos.ne', h1z.ne', hQ7_pos.ne']
      exact mul_div_cancel_left₀ PB_rat p.delta_ne_zero
    have hsq_prod := sqrt_prod_div_prod (fun i ↦ (hlin_pos (.inl i) z hz01).le)
      (fun j ↦ (one_sub_two_re_add_normSq_pos (hv (.inl j)) z).le)
      (fun i ↦ (hlin_pos (.inr i) z hz01).le)
      (fun j ↦ (one_sub_two_re_add_normSq_pos (hv (.inr j)) z).le)
    change Real.sqrt (PB_rat / Q7_rat) = _ at hsq_prod
    dsimp only [Function.comp_apply, f, φ]
    rw [show -(p.ofkIntegrand b (rd / z) * (-rd / z ^ 2)) = p.ofkIntegrand b (rd / z) *
        (rd / z ^ 2) by ring,
      p.ofkIntegrand_mul_eq_sqrt b (rd / z) (rd / z ^ 2) (by positivity), hrat,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ b / rd),
      Real.sqrt_mul (by positivity : 0 ≤ (1 - z)⁻¹), hsq_prod, sqrt_inv_eq_rpow h1z.le]
    dsimp only [G]; simp only [mul_assoc]; congr 3 <;>
      exact Finset.prod_congr rfl fun k _ ↦ by rcases k with _ | _ <;> rfl
  have hIoi_eq : ∫ r in Set.Ioi rd, f r = (b / rd) * ∫ z in (0 : ℝ)..1, G z :=
    tendsto_nhds_unique
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi rd hintIoi tendsto_id)
      ((tendsto_const_nhds.mul ((((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
        intervalIntegral.continuousOn_primitive_interval_left
          ((intervalIntegrable_iff' (f := G)).mp hG_int)).continuousWithinAt
        (Set.left_mem_Icc.mpr zero_le_one)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.div_atTop tendsto_id) ((eventually_gt_atTop rd).mono fun R hR ↦
              ⟨(div_pos hrd_pos (hrd_pos.trans hR)).le,
                ((div_lt_one (hrd_pos.trans hR)).mpr hR).le⟩)))).congr'
        ((eventually_gt_atTop rd).mono fun R hR ↦ (hsub R hR).symm))
  have h_euler : Hypergeometric.lauricellaDEuler 1 (angleBParams nB nQ mB mQ) (3 / 2) zAngle =
      (1 / 2 : ℂ) * ((∫ z in (0 : ℝ)..1, G z : ℝ) : ℂ) := by
    rw [Hypergeometric.lauricellaDEuler_def, show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num,
      Complex.Gamma_one, one_mul, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num),
      mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))]
    congr 1; change _ = Complex.ofRealCLM (∫ z in (0 : ℝ)..1, G z)
    rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hG_int]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_; rw [Set.uIcc_of_le zero_le_one] at hz
    rw [show (z : ℂ) ^ ((1 : ℂ) - 1) * (1 - (z : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (((1 - z) ^
        (-(1 / 2 : ℝ)) : ℝ) : ℂ) by rw [sub_self, Complex.cpow_zero, one_mul, show (1 / 2 : ℂ) - 1
          = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, show 1 - (z : ℂ) = ((1 - z : ℝ) : ℂ) by
            push_cast; rfl, Complex.ofReal_cpow (sub_nonneg.mpr hz.2)],
      complex_prod_sum_elim_eq_real (z := z) (fun i ↦ (hlin_pos i z hz).le) hv]
    dsimp only [G, Complex.ofRealCLM_apply]; push_cast; ring
  rw [hIoi_eq, h_euler]; push_cast; ring

/-- Repaired gravitational light deflection angle in terms of normalized `lauricellaDEuler`
(fixing `4 b^2 / r_d^2 → 4 b / r_d` in Eq. (601), or `b / r_d` under Eq. (617)'s `\tilde{F}_D`).
-/
theorem lightDeflectionAngle_eq_lauricellaDEuler (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b) :
    ∃ (nB mB nQ mQ : ℕ) (ρB : Fin nB → ℝ) (uB : Fin mB → ℂ) (ρQ : Fin nQ → ℝ)
      (uQ : Fin mQ → ℂ) (Q7 : ℝ[X]),
      nB + 2 * mB = 3 ∧ nQ + 2 * mQ = 7 ∧ (∀ j, 0 < (uB j).im) ∧ (∀ j, 0 < (uQ j).im) ∧
      p.orbitalPolyEight b = (X - C (p.outerTurningPoint b)) * Q7 ∧
      0 < Q7.eval (p.outerTurningPoint b) ∧
      p.redshiftCubic.toPoly = C p.delta * (∏ i, (X - C (ρB i))) *
        (∏ j, (X ^ 2 - C (2 * (uB j).re) * X + C (Complex.normSq (uB j)))) ∧
      Q7 = C p.delta * (∏ i, (X - C (ρQ i))) *
        (∏ j, (X ^ 2 - C (2 * (uQ j).re) * X + C (Complex.normSq (uQ j)))) ∧
      let rd := p.outerTurningPoint b
      let ξ := Sum.elim (fun i ↦ ρB i / rd) (fun i ↦ ρQ i / rd)
      let v := Sum.elim (fun j ↦ uB j / (rd : ℂ)) (fun j ↦ uQ j / (rd : ℂ))
      let bAngle := Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
        (Sum.elim (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ)))
          (Sum.elim (fun _ ↦ ((-1 / 2 : ℝ) : ℂ)) (fun _ ↦ ((1 / 2 : ℝ) : ℂ))))
      let zAngle := Sum.elim (fun i ↦ ((ξ i : ℝ) : ℂ)) (Sum.elim v (fun j ↦ star (v j)))
      (∀ i, ξ i < 1) ∧ (∀ j, (v j).im ≠ 0) ∧
      ((p.lightDeflectionAngle b : ℝ) : ℂ) =
        (4 * (b / rd) : ℂ) * Hypergeometric.lauricellaDEuler 1 bAngle (3 / 2) zAngle -
          (Real.pi : ℂ) := by
  let rd := p.outerTurningPoint b
  obtain ⟨Q7, hQ7d, hQ7l, hfac, hQ7p⟩ := p.orbitalPolyEight_eq_sub_outerTurningPoint_mul hb
  obtain ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, hdB, hdQ, huB, huQ, hPB, hQ7⟩ :=
    p.exists_poly_factorizations_aux hQ7d hQ7l hfac
  obtain ⟨hξ, hv, heq⟩ := lightDeflectionAngle_euler_aux p (p.criticalImpactParam_pos.trans hb)
    (p.outerTurningPoint_pos hb) (p.integrableOn_ofkIntegrand_Ioi hb hHor) hfac (fun s hs ↦
      p.redshiftCubic_eval_pos_of_gt_outerRedshiftRadius
        ((p.outerRedshiftRadius_lt_outerTurningPoint hb).trans_le hs))
    (hQ7p hHor) hdB hdQ (fun j ↦ (huB j).ne') (fun j ↦ (huQ j).ne') hPB hQ7
  dsimp only [angleBParams, halfSignC] at heq
  exact ⟨nB, mB, nQ, mQ, ρB, uB, ρQ, uQ, Q7, hdB, hdQ, huB, huQ, hfac, hQ7p hHor rd le_rfl,
    hPB, hQ7, hξ, hv, by simpa [lightDeflectionAngle_apply] using heq⟩

/-- Real-roots specialization of `lightDeflectionAngle_eq_lauricellaDEuler` via
`lauricellaDEulerReal` whenever `P_A`, `P_B`, and `R3` split over `ℝ`. -/
theorem lightDeflectionAngle_eq_lauricellaDEulerReal (p : MonopoleBHParams) {b : ℝ}
    (hb : p.criticalImpactParam < b) (hHor : p.eventHorizon < p.outerTurningPoint b)
    (hdiscA : 0 ≤ p.horizonCubic.discr) (hdiscB : 0 ≤ p.redshiftCubic.discr)
    {R3 : Cubic ℝ} (hR3a : R3.a = 1) (hdiscR : 0 ≤ R3.discr)
    (hfac8 : p.orbitalPolyEight b =
      p.horizonCubic.toPoly * (X - C (p.outerTurningPoint b)) *
        (X - C (p.innerTurningPoint b)) * R3.toPoly) :
    let rd := p.outerTurningPoint b; let rf := p.innerTurningPoint b
    let ρB : Fin 3 → ℝ :=
      ![p.redshiftCubic.realRoot1, p.redshiftCubic.realRoot2, p.redshiftCubic.realRoot3]
    let ρQ : Fin 7 → ℝ :=
      ![p.horizonCubic.realRoot1, p.horizonCubic.realRoot2, p.horizonCubic.realRoot3,
        rf, R3.realRoot1, R3.realRoot2, R3.realRoot3]
    let bReal : Fin 3 ⊕ Fin 7 → ℝ := Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2)
    let ξReal : Fin 3 ⊕ Fin 7 → ℝ := Sum.elim (fun i ↦ ρB i / rd) (fun j ↦ ρQ j / rd)
    (∀ k, ξReal k < 1) ∧
      p.lightDeflectionAngle b =
        4 * (b / rd) * Hypergeometric.lauricellaDEulerReal 1 bReal (3 / 2) ξReal - Real.pi := by
  obtain ⟨hfac_Q7, hQ7_pos, hQ7_lin⟩ := p.ofk_Q7_realRoots_aux hb hHor hdiscA hR3a hdiscR hfac8
  obtain ⟨hξ, _, heq⟩ := lightDeflectionAngle_euler_aux p (p.criticalImpactParam_pos.trans hb)
    (p.outerTurningPoint_pos hb) (p.integrableOn_ofkIntegrand_Ioi hb hHor) hfac_Q7 (fun s hs ↦
      p.redshiftCubic_eval_pos_of_gt_outerRedshiftRadius
        ((p.outerRedshiftRadius_lt_outerTurningPoint hb).trans_le hs))
    hQ7_pos rfl rfl (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    (lin_eq_rcPoly_elim0 (p.realRoots_PB_lin_aux hdiscB)) (lin_eq_rcPoly_elim0 hQ7_lin)
  refine ⟨hξ, Complex.ofReal_injective ?_⟩; rw [lightDeflectionAngle_apply, heq]; push_cast
  rw [← Hypergeometric.lauricellaDEuler_comp_equiv (emptyQuadEquiv (Fin 3 ⊕ Fin 7)),
    ← Hypergeometric.lauricellaDEuler_eq_of_real _ one_pos (by norm_num) hξ,
    show ((1 : ℝ) : ℂ) = 1 by norm_num, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num]
  congr 3; ext k; rcases k with _ | _ <;> rfl

end MonopoleBHParams

end

end Papers.arxiv_2409_17031
