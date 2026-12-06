module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.MainTheorem
public import PaperLib.NumberTheory.ModularityLifting.FermatLastTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three

/-!
# Rational Norm Parameters $t \in (2, \infty) \cap \mathbb{Q}$ Are Dull (Section 7, Corollary 3)

This module formalizes **Corollary 3** (`\label{FLT}`, `paper.tex:L440-L446`) of
`arXiv:2404.02310v1`:

1. **Morgan's rational-exponent reduction to Fermat's Last Theorem**
   (`no_pos_rat_rpow_sum_of_flt`, citing Morgan 2010 `\cite{FLT}`): via complex root-norm
   uniqueness on the two circles $\|w\| = \alpha$ and $\|1 - w\| = 1 - \alpha$ combined with
   polynomial Euclidean GCD over $\mathbb{Q}[X]$ and Bézout's identity, if `FermatLastTheorem`
   holds (or `FermatLastTheoremFor p` holds for the numerator $p$ of $t = p / q$ in lowest terms),
   then $x^{p / q} + y^{p / q} = z^{p / q}$ has no positive rational solutions for $p / q > 2$.
2. **Standard-axiom conditional Corollary 3** (`corollary_3_FLT_of_flt`) and **unconditional
   standard-axiom special cases** (`corollary_3_FLT_of_num_three_or_four`, `isDull_three`,
   `isDull_four`) proved from Mathlib's `fermatLastTheoremThree` and `fermatLastTheoremFour`.
3. **Unconditional Corollary 3 (`\label{FLT}`, `corollary_3_FLT`)**: every
   $t \in (2, \infty) \cap \mathbb{Q}$ is dull for every 2-generated numerical semigroup
   $S = \langle a_1, a_2 \rangle$, proved from the pre-existing `PaperLib` Wiles–Taylor–Wiles
   pillar `fermatLastTheorem`.

## Source correspondence

- Corollary 3 (`\label{FLT}`, `paper.tex:L440-L442`): `corollary_3_FLT`, `corollary_3_FLT_of_flt`,
  `no_pos_rat_rpow_sum_of_flt_for`, `isDull_three`, `isDull_four`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal Polynomial
open Filter Set Topology

private lemma complex_eq_of_norm_and_norm_one_sub {w : ℂ} {α : ℝ}
    (hw : ‖w‖ = α) (hw1 : ‖1 - w‖ = 1 - α) :
    w = (α : ℂ) := by
  have hre1 : w.re ≤ α := hw ▸ Complex.re_le_norm w
  have hre2 : 1 - w.re ≤ 1 - α := by
    have h1 := Complex.re_le_norm (1 - w)
    rw [hw1, Complex.sub_re, Complex.one_re] at h1
    exact h1
  have hre_eq : w.re = α := by linarith
  have hsq : w.re ^ 2 + w.im ^ 2 = α ^ 2 := by
    have h1 : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw] at h1
    linarith
  have him_sq : w.im ^ 2 = 0 := by
    rw [hre_eq] at hsq
    linarith
  have him_eq : w.im = 0 := sq_eq_zero_iff.mp him_sq
  apply Complex.ext
  · simpa using hre_eq
  · simpa using him_eq

/-- If $\alpha \in (0, 1)$ satisfies $\alpha^q \in \mathbb{Q}$ and $(1 - \alpha)^q \in \mathbb{Q}$
for an integer $q \ge 1$, then $\alpha \in \mathbb{Q}$ (Morgan 2010, `\cite{FLT}`). -/
theorem rat_of_pow_and_one_sub_pow_rat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {q : ℕ} (hq : 1 ≤ q) {r₁ r₂ : ℚ}
    (hr₁ : α ^ q = (r₁ : ℝ)) (hr₂ : (1 - α) ^ q = (r₂ : ℝ)) :
    ∃ s : ℚ, (s : ℝ) = α := by
  have hq_ne0 : q ≠ 0 := by omega
  let P : ℚ[X] := Polynomial.X ^ q - Polynomial.C r₁
  let Q : ℚ[X] := (1 - Polynomial.X) ^ q - Polynomial.C r₂
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C r₁ hq_ne0
  let G : ℚ[X] := EuclideanDomain.gcd P Q
  have hGP : G ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hGQ : G ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  have hG_ne0 : G ≠ 0 := fun h0 ↦ hP_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ hGP))
  have hP_real : Polynomial.aeval α P = 0 := by
    simp [P, hr₁]
  have hQ_real : Polynomial.aeval α Q = 0 := by
    simp [Q, hr₂]
  have hG_real : Polynomial.aeval α G = 0 := by
    have hbez : G = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    rw [hbez, map_add, map_mul, map_mul, hP_real, hQ_real, zero_mul, zero_mul, add_zero]
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hφ_comp : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = φ := by
    ext x
    simp [φ]
  let G_C : ℂ[X] := G.map φ
  let P_C : ℂ[X] := P.map φ
  let Q_C : ℂ[X] := Q.map φ
  have hGC_deg : G_C.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective φ.injective G
  have hGC_ne0 : G_C ≠ 0 := Polynomial.map_ne_zero hG_ne0
  have hGC_root_α : G_C.IsRoot (α : ℂ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← hφ_comp]
    change Polynomial.eval₂ ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ)) ((algebraMap ℝ ℂ) α) G = 0
    rw [← Polynomial.hom_eval₂ G (algebraMap ℚ ℝ) (algebraMap ℝ ℂ) α]
    change (algebraMap ℝ ℂ) (Polynomial.aeval α G) = 0
    rw [hG_real, map_zero]
  have hGC_pos_deg : 1 ≤ G_C.natDegree := by
    by_contra! hlt
    have hdeg0 : G_C.natDegree = 0 := by omega
    have heqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : G_C.coeff 0 = 0 := by
      have h1 := hGC_root_α
      rw [Polynomial.IsRoot.def, heqC, Polynomial.eval_C] at h1
      exact h1
    exact hGC_ne0 (heqC.trans (by simp [hc0]))
  have hGC_P : G_C ∣ P_C := Polynomial.map_dvd φ hGP
  have hGC_Q : G_C ∣ Q_C := Polynomial.map_dvd φ hGQ
  have hPC_eq : P_C = Polynomial.X ^ q - Polynomial.C (φ r₁) := by
    simp [P_C, P]
  have hQC_eq : Q_C = (1 - Polynomial.X) ^ q - Polynomial.C (φ r₂) := by
    simp [Q_C, Q]
  have hroot_unique : ∀ w : ℂ, G_C.IsRoot w → w = (α : ℂ) := by
    intro w hw_root
    have hP_w : P_C.eval w = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGC_P hw_root
    have hQ_w : Q_C.eval w = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGC_Q hw_root
    rw [hPC_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hP_w
    rw [hQC_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hQ_w
    have hr₁_c : φ r₁ = ((α ^ q : ℝ) : ℂ) := by
      rw [hr₁, ← hφ_comp]
      rfl
    have hr₂_c : φ r₂ = (((1 - α) ^ q : ℝ) : ℂ) := by
      rw [hr₂, ← hφ_comp]
      rfl
    have hnorm_w_pow : ‖w‖ ^ q = α ^ q := by
      have h1 : ‖w ^ q‖ = ‖((α ^ q : ℝ) : ℂ)‖ := congrArg norm (hP_w.trans hr₁_c)
      rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hα0.le q)] at h1
    have hnorm_1w_pow : ‖1 - w‖ ^ q = (1 - α) ^ q := by
      have h1 : ‖(1 - w) ^ q‖ = ‖(((1 - α) ^ q : ℝ) : ℂ)‖ := congrArg norm (hQ_w.trans hr₂_c)
      rwa [norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (sub_pos.mpr hα1).le q)] at h1
    have hnorm_w : ‖w‖ = α :=
      (pow_left_inj₀ (norm_nonneg w) hα0.le hq_ne0).mp hnorm_w_pow
    have hnorm_1w : ‖1 - w‖ = 1 - α :=
      (pow_left_inj₀ (norm_nonneg (1 - w)) (sub_pos.mpr hα1).le hq_ne0).mp hnorm_1w_pow
    exact complex_eq_of_norm_and_norm_one_sub hnorm_w hnorm_1w
  have hGC_deg_le1 : G_C.natDegree ≤ 1 := by
    by_contra! hgt1
    obtain ⟨H, hH_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hGC_root_α
    have hH_ne0 : H ≠ 0 := fun h0 ↦ hGC_ne0 (by simp [hH_eq, h0])
    have hdeg_sum : G_C.natDegree = 1 + H.natDegree := by
      rw [hH_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (α : ℂ)) hH_ne0,
        Polynomial.natDegree_X_sub_C]
    have hH_pos_deg : 0 < H.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨w, hw_H⟩ := Complex.exists_root hH_pos_deg
    have hw_G : G_C.IsRoot w := by
      rw [Polynomial.IsRoot.def, hH_eq, Polynomial.eval_mul, hw_H, mul_zero]
    have hw_eq : w = (α : ℂ) := hroot_unique w hw_G
    have hH_root_α : H.IsRoot (α : ℂ) := hw_eq ▸ hw_H
    obtain ⟨K₀, hK₀_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hH_root_α
    rcases hGC_P with ⟨L, hL_eq⟩
    let M_poly : ℂ[X] := (Polynomial.X - Polynomial.C (α : ℂ)) * (K₀ * L)
    have hPC_prod : P_C = (Polynomial.X - Polynomial.C (α : ℂ)) * M_poly := by
      dsimp [M_poly]
      rw [hL_eq, hH_eq, hK₀_eq]
      ring
    have hM_eval : M_poly.eval (α : ℂ) = 0 := by
      dsimp [M_poly]
      simp
    have hderiv_zero : (Polynomial.derivative P_C).eval (α : ℂ) = 0 := by
      rw [hPC_prod, Polynomial.derivative_mul]
      simp [hM_eval]
    have hderiv_ne : (Polynomial.derivative P_C).eval (α : ℂ) ≠ 0 := by
      rw [hPC_eq, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hq_ne0)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hα0.ne'))
    exact hderiv_ne hderiv_zero
  have hG_deg1 : G.natDegree = 1 := by omega
  have hG_lin : G = Polynomial.C (G.coeff 1) * Polynomial.X + Polynomial.C (G.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hc1_ne : G.coeff 1 ≠ 0 := by
    have hlead : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne0
    rwa [Polynomial.leadingCoeff, hG_deg1] at hlead
  have heval_lin : (G.coeff 1 : ℝ) * α + (G.coeff 0 : ℝ) = 0 := by
    have h1 := hG_real
    rw [hG_lin] at h1
    simpa using h1
  refine ⟨-G.coeff 0 / G.coeff 1, ?_⟩
  push_cast
  have hc1_r : (G.coeff 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
  field_simp [hc1_r]
  linarith

/-- Morgan's rational-exponent FLT reduction for a single coprime fraction $p / q > 2$
(`paper.tex:L445`, citing `\cite{FLT}`): if `FermatLastTheoremFor p` holds, then
$u^{p / q} + v^{p / q} = w^{p / q}$ has no positive rational solutions. -/
theorem no_pos_rat_rpow_sum_of_flt_for {p q : ℕ} (hq : 1 ≤ q) (hpq : p.Coprime q)
    (hfltp : FermatLastTheoremFor p)
    {u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (u : ℝ) ^ ((p : ℝ) / (q : ℝ)) + (v : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≠
      (w : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  intro heq
  have hu_r : (0 : ℝ) < u := Rat.cast_pos.mpr hu
  have hv_r : (0 : ℝ) < v := Rat.cast_pos.mpr hv
  have hw_r : (0 : ℝ) < w := Rat.cast_pos.mpr hw
  let x₀ : ℚ := u / w
  let y₀ : ℚ := v / w
  have hx₀_pos : 0 < x₀ := div_pos hu hw
  have hy₀_pos : 0 < y₀ := div_pos hv hw
  have hx₀_r : (x₀ : ℝ) = (u : ℝ) / (w : ℝ) := by
    dsimp [x₀]
    push_cast
    rfl
  have hy₀_r : (y₀ : ℝ) = (v : ℝ) / (w : ℝ) := by
    dsimp [y₀]
    push_cast
    rfl
  let α : ℝ := (x₀ : ℝ) ^ ((p : ℝ) / (q : ℝ))
  let β : ℝ := (y₀ : ℝ) ^ ((p : ℝ) / (q : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (Rat.cast_pos.mpr hx₀_pos) _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (Rat.cast_pos.mpr hy₀_pos) _
  have hsum1 : α + β = 1 := by
    dsimp [α, β]
    rw [hx₀_r, hy₀_r, Real.div_rpow hu_r.le hw_r.le, Real.div_rpow hv_r.le hw_r.le,
      ← add_div, heq, div_self (Real.rpow_pos_of_pos hw_r _).ne']
  have hβ_eq : β = 1 - α := by linarith
  have hα_lt1 : α < 1 := by linarith
  have hq_ne0 : q ≠ 0 := by omega
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0
  have hα_pow : α ^ q = ((x₀ ^ p : ℚ) : ℝ) := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Rat.cast_pos.mpr hx₀_pos).le,
      div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]
    push_cast
    rfl
  have h1α_pow : (1 - α) ^ q = ((y₀ ^ p : ℚ) : ℝ) := by
    rw [← hβ_eq]
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Rat.cast_pos.mpr hy₀_pos).le,
      div_mul_cancel₀ _ hq_ne, Real.rpow_natCast]
    push_cast
    rfl
  obtain ⟨s₀, hs₀⟩ := rat_of_pow_and_one_sub_pow_rat hα_pos hα_lt1 hq hα_pow h1α_pow
  have hs₀_pos : 0 < s₀ := Rat.cast_pos.mp (hs₀ ▸ hα_pos)
  have hs₀_lt1 : s₀ < 1 := by
    have h1 : (s₀ : ℝ) < (1 : ℚ) := by simpa [hs₀] using hα_lt1
    exact Rat.cast_lt.mp h1
  have h1s₀_pos : 0 < 1 - s₀ := sub_pos.mpr hs₀_lt1
  have hs₀_eq_pow : s₀ ^ q = x₀ ^ p := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow, hs₀]
    exact hα_pow
  have h1s₀_eq_pow : (1 - s₀) ^ q = y₀ ^ p := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_pow, Rat.cast_sub, Rat.cast_one, hs₀]
    exact h1α_pow
  let a : ℤ := Nat.gcdA p q
  let b : ℤ := Nat.gcdB p q
  have hbez : (1 : ℤ) = (p : ℤ) * a + (q : ℤ) * b := by
    have h1 := Nat.gcd_eq_gcd_ab p q
    rw [hpq.gcd_eq_one] at h1
    simpa [a, b] using h1
  let c₁ : ℚ := s₀ ^ a * x₀ ^ b
  let c₂ : ℚ := (1 - s₀) ^ a * y₀ ^ b
  have hc₁_ne : c₁ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero a hs₀_pos.ne') (zpow_ne_zero b hx₀_pos.ne')
  have hc₂_ne : c₂ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero a h1s₀_pos.ne') (zpow_ne_zero b hy₀_pos.ne')
  have hc₁_pow : c₁ ^ p = s₀ := by
    rw [← zpow_natCast c₁ p]
    dsimp [c₁]
    rw [mul_zpow, ← zpow_mul, ← zpow_mul]
    have hxp : x₀ ^ (b * (p : ℤ)) = s₀ ^ ((q : ℤ) * b) := by
      rw [mul_comm b (p : ℤ), zpow_mul, zpow_natCast, ← hs₀_eq_pow,
        ← zpow_natCast s₀ q, ← zpow_mul]
    rw [hxp, ← zpow_add₀ hs₀_pos.ne', mul_comm a (p : ℤ), ← hbez, zpow_one]
  have hc₂_pow : c₂ ^ p = 1 - s₀ := by
    rw [← zpow_natCast c₂ p]
    dsimp [c₂]
    rw [mul_zpow, ← zpow_mul, ← zpow_mul]
    have hyp : y₀ ^ (b * (p : ℤ)) = (1 - s₀) ^ ((q : ℤ) * b) := by
      rw [mul_comm b (p : ℤ), zpow_mul, zpow_natCast, ← h1s₀_eq_pow,
        ← zpow_natCast (1 - s₀) q, ← zpow_mul]
    rw [hyp, ← zpow_add₀ h1s₀_pos.ne', mul_comm a (p : ℤ), ← hbez, zpow_one]
  have hflt_rat : FermatLastTheoremWith ℚ p := fermatLastTheoremFor_iff_rat.mp hfltp
  refine hflt_rat c₁ c₂ 1 hc₁_ne hc₂_ne one_ne_zero ?_
  rw [hc₁_pow, hc₂_pow, one_pow]
  ring

/-- Core deduction (`paper.tex:L445`): for $q_{\mathrm{rat}} \in \mathbb{Q}$ with
$(q_{\mathrm{rat}} : \mathbb{R}) > 2$, if `FermatLastTheoremFor q_rat.num.toNat` holds, then
$r_0(q_{\mathrm{rat}})$ is irrational and $q_{\mathrm{rat}}$ is dull for every
$S = \langle a_1, a_2 \rangle$. -/
theorem isDull_of_rat_gt_two_of_flt_for {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂)
    (hcop : a₁.Coprime a₂) {q : ℚ} (hq2 : 2 < (q : ℝ))
    (hfltp : FermatLastTheoremFor q.num.toNat) :
    Irrational (r0Real a₁ a₂ (q : ℝ)) ∧ IsDull a₁ a₂ (q : ℝ) := by
  have ha₁_pos : 0 < a₁ := lt_trans zero_lt_one ha₁
  have ha₂_pos : 0 < a₂ := lt_trans ha₁_pos ha
  have hq1 : 1 < (q : ℝ) := lt_trans one_lt_two hq2
  have hq_pos : 0 < q := Rat.cast_pos.mp (lt_trans zero_lt_two hq2)
  let p : ℕ := q.num.toNat
  let d : ℕ := q.den
  have hd_pos : 1 ≤ d := q.pos
  have hp_cast : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
  have hpq_cop : p.Coprime d := by
    have hred := q.reduced
    rwa [← Int.natAbs_of_nonneg (Rat.num_pos.mpr hq_pos).le,
      show q.num.natAbs = p by omega] at hred
  have hq_frac : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
    have hp_r : (p : ℝ) = (q.num : ℝ) := by exact_mod_cast hp_cast
    rw [Rat.cast_def, hp_r]
  have hirr : Irrational (r0Real a₁ a₂ (q : ℝ)) := by
    rintro ⟨r_rat, hr_rat⟩
    obtain ⟨hr₀_rm, hr₀_val⟩ := r0Real_mem_Ioo ha₁_pos ha hq1
    obtain ⟨hrm_ioo, _, _, _⟩ := rMin_spec ha₁_pos ha hq1
    have hr₀_0 : 0 < r_rat := Rat.cast_pos.mp (hr_rat ▸ hr₀_rm.1)
    have hr₀_1 : r_rat < 1 := by
      have h1 : (r_rat : ℝ) < (1 : ℚ) := by
        simpa [hr_rat] using lt_trans hr₀_rm.2 hrm_ioo.2
      exact Rat.cast_lt.mp h1
    let u : ℚ := (1 - r_rat) / (a₁ : ℚ)
    let v : ℚ := r_rat / (a₂ : ℚ)
    let w : ℚ := 1 / (a₂ : ℚ)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hr₀_1) (Nat.cast_pos.mpr ha₁_pos)
    have hv_pos : 0 < v := div_pos hr₀_0 (Nat.cast_pos.mpr ha₂_pos)
    have hw_pos : 0 < w := div_pos one_pos (Nat.cast_pos.mpr ha₂_pos)
    have hmu_eq := muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) (lt_trans zero_lt_two hq2)
      ⟨hr₀_rm.1.le, le_trans hr₀_rm.2.le hrm_ioo.2.le⟩
    rw [hr₀_val, ← hr_rat] at hmu_eq
    have hsum_eq : (u : ℝ) ^ ((p : ℝ) / (d : ℝ)) + (v : ℝ) ^ ((p : ℝ) / (d : ℝ)) =
        (w : ℝ) ^ ((p : ℝ) / (d : ℝ)) := by
      have hpow := congrArg (fun z : ℝ ↦ z ^ (q : ℝ)) hmu_eq
      have hu_nonneg : 0 ≤ (1 - (r_rat : ℝ)) / (a₁ : ℝ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hr₀_1.le)) (by positivity)
      have hv_nonneg : 0 ≤ (r_rat : ℝ) / (a₂ : ℝ) :=
        div_nonneg (by exact_mod_cast hr₀_0.le) (by positivity)
      have hsum_nonneg : 0 ≤ ((1 - (r_rat : ℝ)) / (a₁ : ℝ)) ^ (q : ℝ) +
          ((r_rat : ℝ) / (a₂ : ℝ)) ^ (q : ℝ) :=
        add_nonneg (Real.rpow_nonneg hu_nonneg (q : ℝ)) (Real.rpow_nonneg hv_nonneg (q : ℝ))
      rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel (lt_trans zero_lt_two hq2).ne',
        Real.rpow_one] at hpow
      dsimp [u, v, w]
      push_cast
      rw [← hq_frac]
      exact hpow.symm
    exact no_pos_rat_rpow_sum_of_flt_for hd_pos hpq_cop hfltp hu_pos hv_pos hw_pos hsum_eq
  exact ⟨hirr, isDull_of_irrational_r0Real ha₁ ha hcop hq1 hirr⟩

/-- Conditional standard-axiom version of **Corollary 3** (`\label{FLT}`, `paper.tex:L440-L442`)
assuming `FermatLastTheorem`. -/
theorem corollary_3_FLT_of_flt (hFLT : FermatLastTheorem)
    {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂) (hcop : a₁.Coprime a₂)
    {q : ℚ} (hq2 : 2 < (q : ℝ)) :
    IsDull a₁ a₂ (q : ℝ) := by
  have hq_pos : 0 < q := Rat.cast_pos.mp (lt_trans zero_lt_two hq2)
  have hp_ge3 : 3 ≤ q.num.toNat := by
    have hp_cast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hp_r : (q.num.toNat : ℝ) = (q.num : ℝ) := by exact_mod_cast hp_cast
    have hlt_r : 2 * (q.den : ℝ) < (q.num.toNat : ℝ) := by
      have h1 : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def, hp_r]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr q.pos)).mp (h1 ▸ hq2)
    have hlt_nat : 2 * q.den < q.num.toNat := by exact_mod_cast hlt_r
    have hd1 : 1 ≤ q.den := q.pos
    omega
  exact (isDull_of_rat_gt_two_of_flt_for ha₁ ha hcop hq2 (hFLT q.num.toNat hp_ge3)).2

/-- Unconditional standard-Lean-axiom case $t = 3$ of Corollary 3 (`\label{FLT}`), proved directly
from Euler's $n = 3$ Fermat theorem (`fermatLastTheoremThree`). -/
theorem isDull_three {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂) (hcop : a₁.Coprime a₂) :
    IsDull a₁ a₂ 3 := by
  have h3 : ((3 : ℚ) : ℝ) = 3 := by norm_num
  rw [← h3]
  exact (isDull_of_rat_gt_two_of_flt_for ha₁ ha hcop (q := 3) (by norm_num)
    fermatLastTheoremThree).2

/-- Unconditional standard-Lean-axiom case $t = 4$ of Corollary 3 (`\label{FLT}`), proved directly
from Fermat's $n = 4$ theorem (`fermatLastTheoremFour`). -/
theorem isDull_four {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂) (hcop : a₁.Coprime a₂) :
    IsDull a₁ a₂ 4 := by
  have h4 : ((4 : ℚ) : ℝ) = 4 := by norm_num
  rw [← h4]
  exact (isDull_of_rat_gt_two_of_flt_for ha₁ ha hcop (q := 4) (by norm_num)
    fermatLastTheoremFour).2

/-- **Corollary 3** (`\label{FLT}`, `paper.tex:L440-L442`): if $t \in (2, \infty) \cap \mathbb{Q}$,
then $t$ is dull for $S = \langle a_1, a_2 \rangle$. -/
theorem corollary_3_FLT {a₁ a₂ : ℕ} (ha₁ : 1 < a₁) (ha : a₁ < a₂) (hcop : a₁.Coprime a₂)
    {t : ℝ} (ht2 : 2 < t) (hrat : t ∈ Set.range ((↑) : ℚ → ℝ)) :
    IsDull a₁ a₂ t := by
  rcases hrat with ⟨q, rfl⟩
  exact corollary_3_FLT_of_flt fermatLastTheorem ha₁ ha hcop ht2

end Papers.arxiv_2404_02310
