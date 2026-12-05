module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.GrowthMapping

import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Derivatives of $S_{n,j} f$ and Differential Operators $\mathcal{D}_j^2$, $\mathcal{D}_j^{2l}$

Exponential growth propagation from $f^{(l)}$ to lower derivatives (Remark L428–430),
$C^\infty$-smoothness and termwise differentiation of $S_{n,j} f$, Proposition 1
(`prop-derivative`) and Remark L431–436, factorization `eq.X2-1` (L481) and
$\mathcal{D}_j^2 e_j = 0$ (L483), commutativity Theorem 3 (`lem-com-diff`, L485–494), and
iteration/expansion of $\mathcal{D}_j^{2l} = (\mathcal{D}_j^2)^l$ (Proposition 2, `iteratediff`,
and Corollary 2, L589–606).
Source: `main.tex` Section 3 (L418–608).
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Exponential Growth Propagation from Higher Derivatives -/

private lemma hasDerivAt_derivWithin_Ici {g : ℝ → ℝ} (hg : DifferentiableOn ℝ g (Ici 0))
    {t : ℝ} (ht : 0 < t) : HasDerivAt g (derivWithin g (Ici 0) t) t := by
  have h := mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self
  rw [derivWithin_of_mem_nhds h]; exact ((hg t ht.le).differentiableAt h).hasDerivAt

private lemma abs_intervalIntegral_le_div_exp {a b c M : ℝ} (hc : 0 < c) (hab : a ≤ b)
    (hM : 0 ≤ M) {h : ℝ → ℝ} (hint : IntervalIntegrable h volume a b)
    (hb : ∀ t ∈ Icc a b, |h t| ≤ M * Real.exp (c * t)) :
    |∫ t in a..b, h t| ≤ M / c * Real.exp (c * b) := by
  have hI : IntervalIntegrable (fun t ↦ M * Real.exp (c * t)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hbd := (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab hint.norm hI fun t ht ↦
      (Real.norm_eq_abs _).symm ▸ hb t ht)
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
    (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id' s).const_mul c)).const_mul
      (M / c)).congr_deriv (by field_simp [hc.ne'])) hI] at hbd
  dsimp only [Function.comp_apply] at hbd; linarith [mul_nonneg (div_nonneg hM hc.le)
    (Real.exp_pos (c * a)).le]

private lemma expGrowthSubmodule_of_derivWithin_pos {A : ℝ} (hA : 0 < A) {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Ici 0))
    (hg' : derivWithin g (Ici 0) ∈ expGrowthSubmodule A) : g ∈ expGrowthSubmodule A := by
  have hg'm := mem_expGrowthSubmodule_iff.mp hg'; rcases hg'm.exists_bound with ⟨K, hK, hb⟩
  refine mem_expGrowthSubmodule_iff.mpr ((hasExpGrowthOnIci_iff A g).mpr
    ⟨hg_diff.continuousOn.locallyIntegrableOn measurableSet_Ici, |g 0| + K / A, by positivity,
      fun t ht ↦ ?_⟩)
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (hg'm.locallyIntegrableOn.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
  exact (sub_add_cancel (g t) (g 0) ▸ abs_add_le (g t - g 0) (g 0)).trans ((add_le_add
    ((intervalIntegral.integral_eq_sub_of_hasDeriv_right (uIcc_of_le ht ▸
      hg_diff.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ (hasDerivAt_derivWithin_Ici
        hg_diff (min_eq_left ht ▸ max_eq_right ht ▸ hs).1).hasDerivWithinAt) hint) ▸
      abs_intervalIntegral_le_div_exp hA ht hK.le hint fun s hs ↦ hb s hs.1)
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hA.le ht)))).trans_eq
    (by ring))

/-- Exponential growth propagation from $f^{(l)} \in E_A$ to all lower derivatives
$f^{(m)} \in E_A$ ($m \le l$) when $A > 0$ (Remark at L428–430). -/
theorem expGrowthSubmodule_of_iteratedDerivWithin_pos {A : ℝ} (hA : 0 < A) {l : ℕ} {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule A) :
    ∀ m ≤ l, iteratedDerivWithin m f (Ici 0) ∈ expGrowthSubmodule A := by
  induction l with
  | zero => exact fun _ hm ↦ Nat.le_zero.mp hm ▸ hf
  | succ l ih =>
    exact fun m hm ↦ (Nat.lt_or_eq_of_le hm).elim (fun h ↦ ih (fun k hk ↦ hdiff k
      (hk.trans (Nat.lt_succ_self l))) (expGrowthSubmodule_of_derivWithin_pos hA (hdiff l
        (Nat.lt_succ_self l)) (by rwa [← iteratedDerivWithin_succ])) m (Nat.lt_succ_iff.mp h))
      (· ▸ hf)

/-- Exponential growth propagation when $f^{(l)} \in E_0$: for any $A' > 0$, all lower
derivatives $f^{(m)}$ ($m \le l$) lie in $E_{A'}$ (Remark at L428–430). -/
theorem expGrowthSubmodule_of_iteratedDerivWithin_zero {l : ℕ} {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule 0) {A' : ℝ} (hA' : 0 < A') :
    ∀ m ≤ l, iteratedDerivWithin m f (Ici 0) ∈ expGrowthSubmodule A' :=
  expGrowthSubmodule_of_iteratedDerivWithin_pos hA' hdiff (expGrowthSubmodule_mono hA'.le hf)

/-! ### 2. Smoothness, Termwise Differentiation, and Proposition 1 -/

private lemma abs_szaszBasisZ_le_exp_mul {n x R : ℝ} (hn : 0 ≤ n) (hx : |x| ≤ R) (r : ℤ) :
    |szaszBasisZ n r x| ≤ Real.exp (2 * n * R) * szaszBasisZ n r R := by
  rcases lt_or_ge r 0 with hr | hr; · simp [szaszBasisZ_of_neg hr]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr; have hR : 0 ≤ R := (abs_nonneg x).trans hx
  simp only [szaszBasisZ_of_natCast, szaszBasis_apply, abs_mul, abs_div, abs_pow,
    abs_of_nonneg hn, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (by gcongr : (n * |x|) ^ k / (k.factorial : ℝ) ≤ (n * R) ^ k / _)
    ((Real.exp_le_exp.mpr (by have := (abs_le.mp hx).1; nlinarith)).trans_eq
      (Real.exp_add (2 * n * R) (-(n * R)))) (Real.exp_pos _).le (by positivity)).trans_eq
    (by ring)

private lemma summable_szaszBasis_mul_seq {n ρ C : ℝ} (hn : 0 ≤ n) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) : Summable fun k ↦ szaszBasis n k x * c k := by
  refine Summable.of_norm_bounded (((summable_szaszBasis (n * ρ) |x|).mul_left
    (C * Real.exp (n * (|x| - x)) * Real.exp (n * (ρ - 1) * |x|)))) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_szaszBasis_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (hc k) (mul_nonneg (Real.exp_pos _).le
    (szaszBasis_nonneg hn (abs_nonneg _) k))).trans_eq ?_
  simp only [szaszBasis_apply, mul_pow, show Real.exp (-(n * |x|)) = Real.exp (n * (ρ - 1) * |x|)
    * Real.exp (-(n * ρ * |x|)) by rw [← Real.exp_add]; congr 1; ring]; ring

private lemma summable_szaszBasisZ_shift_mul_seq {n ρ C : ℝ} (hn : 0 ≤ n) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) :
    Summable fun k : ℕ ↦ szaszBasisZ n ((k : ℤ) - 1) x * c k := by
  rw [← summable_nat_add_iff 1]; simp_rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    szaszBasisZ_of_natCast]; exact summable_szaszBasis_mul_seq hn (C := C * ρ) (fun m ↦ by
      simpa [pow_succ', mul_assoc] using hc (m + 1)) x

private lemma deriv_szaszBasis_eq (n : ℝ) (k : ℕ) (x : ℝ) :
    deriv (szaszBasis n k) x = n * (szaszBasisZ n ((k : ℤ) - 1) x - szaszBasis n k x) := by
  rw [show szaszBasis n k = szaszBasisZ n k from funext fun y ↦
    (szaszBasisZ_of_natCast n k y).symm, deriv_szaszBasisZ, szaszBasisZ_of_natCast]

private lemma hasDerivAt_szaszBasis (n : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (szaszBasis n k) (deriv (szaszBasis n k) x) x :=
  ((contDiff_szaszBasis n k).differentiable (by simp) x).hasDerivAt

private lemma hasDerivAt_szaszBasis_mul_series_raw {n ρ C : ℝ} (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) {c : ℕ → ℝ} (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' k : ℕ, szaszBasis n k y * c k)
      (∑' k : ℕ, deriv (szaszBasis n k) x * c k) x := by
  let R : ℝ := |x| + 1; have hR : 0 < R := by positivity
  have hu : ∀ k, |C * ρ ^ k| ≤ C * ρ ^ k := fun k ↦ (abs_of_nonneg (by positivity)).le
  refine hasDerivAt_tsum_of_isPreconnected (((summable_szaszBasisZ_shift_mul_seq hn hu R).add
    (summable_szaszBasis_mul_seq hn hu R)).mul_left (n * Real.exp (2 * n * R)))
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected (fun k y _ ↦
      (hasDerivAt_szaszBasis n k y).mul_const _) (fun k y hy ↦ ?_) (Metric.mem_ball_self hR)
    (summable_szaszBasis_mul_seq hn hc 0) (by simp [R])
  have hyR : |y| ≤ R := le_of_lt (by simpa [dist_zero_right, Real.norm_eq_abs] using hy)
  have hsub := (abs_sub _ _).trans (add_le_add (abs_szaszBasisZ_le_exp_mul hn hyR ((k : ℤ) - 1))
    (by simpa [szaszBasisZ_of_natCast] using abs_szaszBasisZ_le_exp_mul hn hyR k))
  rw [Real.norm_eq_abs, abs_mul, deriv_szaszBasis_eq, abs_mul, abs_of_nonneg hn]
  have := szaszBasisZ_nonneg hn hR.le ((k : ℤ) - 1); have := szaszBasis_nonneg hn hR.le k
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsub hn) (hc k) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_szaszBasis_mul_series {n ρ C : ℝ} (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) {c : ℕ → ℝ} (hc : ∀ k : ℕ, |c k| ≤ C * ρ ^ k) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑' k : ℕ, szaszBasis n k y * c k)
      (∑' k : ℕ, szaszBasis n k x * (n * (c (k + 1) - c k))) x := by
  refine (hasDerivAt_szaszBasis_mul_series_raw hn hρ hC hc x).congr_deriv ?_
  have ha := (summable_szaszBasisZ_shift_mul_seq hn hc x).mul_left n
  have hb := (summable_szaszBasis_mul_seq hn hc x).mul_left n
  have ha1 : Summable fun k : ℕ ↦ n * (szaszBasis n k x * c (k + 1)) := by
    simpa [add_sub_cancel_right] using (summable_nat_add_iff 1).mpr ha
  simp_rw [deriv_szaszBasis_eq, mul_assoc, sub_mul, mul_sub]; rw [ha.tsum_sub hb,
    ha.tsum_eq_zero_add, szaszBasisZ_of_neg (by omega)]; simp only [zero_mul, mul_zero, zero_add,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right, szaszBasisZ_of_natCast, ← ha1.tsum_sub hb]
  exact tsum_congr fun k ↦ by ring

private noncomputable def diffSeq (n : ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ := n * (c (k + 1) - c k)

private lemma contDiff_szaszBasis_mul_series {n ρ : ℝ} (hn : 0 ≤ n) (hρ : 0 ≤ ρ) :
    ∀ (m : ℕ) (c : ℕ → ℝ), (∃ C ≥ 0, ∀ k : ℕ, |c k| ≤ C * ρ ^ k) →
      iteratedDeriv m (fun x ↦ ∑' k : ℕ, szaszBasis n k x * c k) =
        (fun x ↦ ∑' k : ℕ, szaszBasis n k x * (diffSeq n)^[m] c k) ∧
      Differentiable ℝ (iteratedDeriv m (fun x ↦ ∑' k : ℕ, szaszBasis n k x * c k))
  | 0, _, ⟨_, hC, hc⟩ =>
    ⟨by simp, fun x ↦ (hasDerivAt_szaszBasis_mul_series hn hρ hC hc x).differentiableAt⟩
  | m + 1, c, ⟨C, hC, hc⟩ => by
    rw [iteratedDeriv_succ', show deriv (fun x ↦ ∑' k : ℕ, szaszBasis n k x * c k) = fun x ↦
        ∑' k : ℕ, szaszBasis n k x * diffSeq n c k from funext fun x ↦
      (hasDerivAt_szaszBasis_mul_series hn hρ hC hc x).deriv, Function.iterate_succ_apply]
    refine contDiff_szaszBasis_mul_series hn hρ m (diffSeq n c) ⟨n * C * (ρ + 1), by positivity,
      fun k ↦ ?_⟩
    rw [diffSeq, abs_mul, abs_of_nonneg hn]; exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hc (k + 1)) (hc k))) hn).trans_eq (by rw [pow_succ]; ring)

private noncomputable def tailCoeff (n : ℝ) (j : ℤ) (l : ℕ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ t in Ici (0 : ℝ), szaszBasisZ n ((k : ℤ) + l - j) t * g t

private lemma tailCoeff_eq_ite {n : ℝ} {j : ℤ} {l : ℕ} {g : ℝ → ℝ} (k : ℕ) :
    tailCoeff n j l g k = if (max 0 (j - l)).toNat ≤ k then ∫ t in Ici (0 : ℝ), szaszBasis n
      ((max 0 (l - j)).toNat + (k - (max 0 (j - l)).toNat)) t * g t else 0 := by
  rw [tailCoeff]; split_ifs with hk
  · exact setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by
      rw [← show ((k : ℤ) + l - j).toNat = (max 0 (l - j)).toNat + (k - (max 0 (j - l)).toNat)
        by omega, ← szaszBasisZ_of_natCast n _ t, Int.toNat_of_nonneg (by omega)]
  · simp [szaszBasisZ_of_neg (by omega : (k : ℤ) + l - j < 0)]

private lemma tailCoeff_bound {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ) (l : ℕ)
    {g : ℝ → ℝ} (hg : g ∈ expGrowthSubmodule A) :
    ∃ C ≥ 0, ∀ k : ℕ, |tailCoeff n j l g k| ≤ C * (n / (n - A)) ^ k := by
  have hn := hA.trans_lt hAn; have hsub : 0 < n - A := sub_pos.mpr hAn
  rcases (mem_expGrowthSubmodule_iff.mp hg).exists_bound with ⟨K, _, hbound⟩
  let m₀ := (max 0 (l - j)).toNat; let k₀ := (max 0 (j - l)).toNat
  refine ⟨K / (n - A) * (n / (n - A)) ^ m₀, by positivity, fun k ↦ ?_⟩
  rw [tailCoeff_eq_ite]; split_ifs with hk; swap; · rw [abs_zero]; positivity
  let r := m₀ + (k - k₀); have hle := ((Real.norm_eq_abs _ ▸
    norm_integral_le_integral_norm _).trans (integral_mono_ae
      (integrableOn_szaszBasis_mul_of_mem hAn r hg).norm
      ((integrableOn_szaszBasis_mul_exp_Ici hAn r).const_mul K) (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszBasis_nonneg hn.le ht r)]
        exact (mul_le_mul_of_nonneg_left (hbound t ht)
          (szaszBasis_nonneg hn.le ht r)).trans_eq (by ring)))).trans_eq
    (by rw [integral_const_mul, integral_szaszBasis_mul_exp_Ici hAn r])
  refine (hle.trans_eq ?_).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    ((one_le_div hsub).mpr (by linarith)) (Nat.sub_le k k₀)) (by positivity))
  dsimp [r]; simp only [pow_add, pow_succ, div_pow]; field_simp [hsub.ne']

private lemma tsum_mul_tailCoeff_eq {n : ℝ} {j : ℤ} {l : ℕ} {g : ℝ → ℝ} (w : ℕ → ℝ)
    (hw : Summable fun k : ℕ ↦ w k * tailCoeff n j l g k) :
    (∑' k : ℕ, w k * tailCoeff n j l g k) = ∑' r : ℕ, w ((max 0 (j - l)).toNat + r) *
      ∫ t in Ici (0 : ℝ), szaszBasis n ((max 0 (l - j)).toNat + r) t * g t := by
  let k₀ := (max 0 (j - l)).toNat; rw [← hw.sum_add_tsum_nat_add k₀, Finset.sum_eq_zero fun k hk
    ↦ by simp [tailCoeff_eq_ite, k₀, not_le.mpr (Finset.mem_range.mp hk)], zero_add]
  exact tsum_congr fun r ↦ by simp [tailCoeff_eq_ite, k₀, add_comm r]

private lemma tsum_szaszBasis_mul_tailCoeff_eq {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    (l : ℕ) {g : ℝ → ℝ} (hg : g ∈ expGrowthSubmodule A) (x : ℝ) :
    (∑' k : ℕ, szaszBasis n k x * tailCoeff n j l g k) =
      ∑' r : ℕ, szaszBasis n ((max 0 (j - l)).toNat + r) x *
        ∫ t in Ici (0 : ℝ), szaszBasis n ((max 0 (l - j)).toNat + r) t * g t :=
  let ⟨_, _, hc⟩ := tailCoeff_bound hA hAn j l hg
  tsum_mul_tailCoeff_eq _ (summable_szaszBasis_mul_seq (hA.trans_lt hAn).le hc x)

private lemma szaszMirakjanDurrmeyer_eq_tail {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x = f 0 * (∑ k ∈ Finset.range j.toNat, szaszBasis n k x) +
      ∑' k : ℕ, szaszBasis n k x * (n * tailCoeff n j 0 f k) := by
  rw [szaszMirakjanDurrmeyer_apply]; congr 1; simp_rw [mul_left_comm (szaszBasis n _ x) n,
    tsum_mul_left, tsum_szaszBasis_mul_tailCoeff_eq hA hAn j 0 hf x, Nat.cast_zero, sub_zero,
    zero_sub]

/-- Smoothness ($C^\infty$) of $S_{n,j} f$ on all of $\mathbb{R}$ for $f \in E_A$ and
$0 \le A < n$. -/
theorem contDiff_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule A) :
    ContDiff ℝ (⊤ : ℕ∞) (szaszMirakjanDurrmeyer n j f) := by
  have hn := hA.trans_lt hAn; rw [funext (szaszMirakjanDurrmeyer_eq_tail hA hAn j hf)]
  rcases tailCoeff_bound hA hAn j 0 hf with ⟨C, _, hc⟩
  refine ContDiff.add (contDiff_const.mul (ContDiff.sum fun k _ ↦ contDiff_szaszBasis n k))
    (contDiff_of_differentiable_iteratedDeriv fun m _ ↦ (contDiff_szaszBasis_mul_series hn.le
      (div_nonneg hn.le (sub_pos.mpr hAn).le) m _ ⟨n * C, by positivity, fun k ↦ by
        simpa [abs_mul, abs_of_pos hn, mul_assoc] using
          mul_le_mul_of_nonneg_left (hc k) hn.le⟩).2)

/-- Termwise differentiation of $(S_{n,j} f)(x)$ for $f \in E_A$, $0 \le A < n$, and
$x \in \mathbb{R}$. -/
theorem hasDerivAt_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ expGrowthSubmodule A) (x : ℝ) :
    HasDerivAt (szaszMirakjanDurrmeyer n j f)
      (f 0 * (∑ k ∈ Finset.range j.toNat, deriv (szaszBasis n k) x) +
        ∑' m : ℕ, deriv (szaszBasis n ((max 0 j).toNat + m)) x *
          (n * ∫ t in Ici (0 : ℝ), szaszBasis n ((max 0 (-j)).toNat + m) t * f t)) x := by
  have hn := hA.trans_lt hAn; rw [funext (szaszMirakjanDurrmeyer_eq_tail hA hAn j hf)]
  rcases tailCoeff_bound hA hAn j 0 hf with ⟨C, hC, hc⟩
  have hcn (k : ℕ) : |n * tailCoeff n j 0 f k| ≤ n * C * (n / (n - A)) ^ k := by
    simpa [abs_mul, abs_of_pos hn, mul_assoc] using mul_le_mul_of_nonneg_left (hc k) hn.le
  refine (((HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_szaszBasis n k x).const_mul (f 0)).add
    (hasDerivAt_szaszBasis_mul_series_raw hn.le (div_nonneg hn.le (sub_pos.mpr hAn).le)
      (mul_nonneg hn.le hC) hcn x)).congr_deriv ?_
  congr 1; simp_rw [← mul_assoc]; rw [tsum_mul_tailCoeff_eq _ (by
    simp_rw [mul_assoc, deriv_szaszBasis_eq, mul_assoc, sub_mul, mul_sub]
    exact ((summable_szaszBasisZ_shift_mul_seq hn.le hcn x).mul_left n).sub
      ((summable_szaszBasis_mul_seq hn.le hcn x).mul_left n))]
  simp only [Nat.cast_zero, sub_zero, zero_sub, mul_assoc]

private lemma integrableOn_szaszBasisZ_mul {A n : ℝ} (hAn : A < n) (r : ℤ) {g : ℝ → ℝ}
    (hg : g ∈ expGrowthSubmodule A) : IntegrableOn (fun t ↦ szaszBasisZ n r t * g t) (Ici 0) := by
  rcases lt_or_ge r 0 with hr | hr; · simp [szaszBasisZ_of_neg hr]
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  simpa [szaszBasisZ_of_natCast] using integrableOn_szaszBasis_mul_of_mem hAn p hg

private lemma integral_szaszBasisZ_sub_eq_add_derivWithin {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (r : ℤ) {g : ℝ → ℝ} (hg_diff : DifferentiableOn ℝ g (Ici 0)) (hg : g ∈ expGrowthSubmodule A)
    (hg' : derivWithin g (Ici 0) ∈ expGrowthSubmodule A) :
    n * ((∫ t in Ici (0 : ℝ), szaszBasisZ n r t * g t) -
        (∫ t in Ici (0 : ℝ), szaszBasisZ n (r - 1) t * g t)) = (if r = 0 then g 0 else 0) +
      ∫ t in Ici (0 : ℝ), szaszBasisZ n r t * derivWithin g (Ici 0) t := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [szaszBasisZ_of_neg hr, szaszBasisZ_of_neg (by omega : r - 1 < 0), hr.ne]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr; have hsub : 0 < n - A := sub_pos.mpr hAn
  have hIoi (k : ℤ) {h : ℝ → ℝ} (hh : h ∈ expGrowthSubmodule A) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mpr (integrableOn_szaszBasisZ_mul hAn k hh)
  have hlim : Tendsto (fun t ↦ szaszBasisZ n m t * g t) atTop (𝓝 0) := by
    rcases (mem_expGrowthSubmodule_iff.mp hg).exists_bound with ⟨K, _, hbound⟩
    refine squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) (by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (tendsto_id.const_mul_atTop hsub)).const_mul (K * n ^ m / (m.factorial * (n - A) ^ m)))
    have hn := hA.trans_lt hAn; rw [Real.norm_eq_abs, szaszBasisZ_of_natCast, abs_mul,
      szaszBasis_apply, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)).trans_eq ?_
    rw [mul_assoc _ (Real.exp _), mul_left_comm (Real.exp _) K, ← Real.exp_add,
      show -(n * t) + A * t = -((n - A) * t) by ring, mul_pow, mul_pow]
    field_simp [hsub.ne', Nat.cast_ne_zero.mpr m.factorial_ne_zero]
  have ha : IntegrableOn (fun t ↦ n * (szaszBasisZ n ((m : ℤ) - 1) t * g t -
      szaszBasisZ n m t * g t)) (Ioi 0) := ((hIoi ((m : ℤ) - 1) hg).sub (hIoi m hg)).const_mul n
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto ((continuous_szaszBasisZ n
    m).continuousWithinAt.mul (hg_diff.continuousOn 0 self_mem_Ici)) (fun t ht ↦
    ((hasDerivAt_szaszBasisZ n m t).mul (hasDerivAt_derivWithin_Ici hg_diff ht)).congr_deriv
      (by dsimp only [Pi.add_apply]; ring)) (ha.add (hIoi m hg')) hlim
  simp only [Pi.add_apply, Pi.mul_apply, szaszBasisZ_at_zero, zero_sub, ite_mul, one_mul,
    zero_mul] at hftc
  rw [integral_add ha (hIoi m hg'), integral_const_mul, integral_sub (hIoi ((m : ℤ) - 1) hg)
    (hIoi m hg)] at hftc; simp_rw [setIntegral_congr_set Ioi_ae_eq_Ici] at hftc; linarith

private lemma hasDerivAt_tailCoeff_series {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ) (k : ℕ)
    {g : ℝ → ℝ} (hg_diff : DifferentiableOn ℝ g (Ici 0)) (hg : g ∈ expGrowthSubmodule A)
    (hg' : derivWithin g (Ici 0) ∈ expGrowthSubmodule A) (x : ℝ) :
    HasDerivAt (fun y ↦ n * ∑' m : ℕ, szaszBasis n m y * tailCoeff n j k g m)
      (n * szaszBasisZ n (j - 1 - k) x * g 0 + n * ∑' m : ℕ,
        szaszBasis n m x * tailCoeff n j (k + 1) (derivWithin g (Ici 0)) m) x := by
  have hn := hA.trans_lt hAn; rcases tailCoeff_bound hA hAn j k hg with ⟨C, hC, hc⟩
  refine ((hasDerivAt_szaszBasis_mul_series hn.le (div_nonneg hn.le (sub_pos.mpr hAn).le)
    hC hc x).const_mul n).congr_deriv ?_
  have hibp (m : ℕ) : n * (tailCoeff n j k g (m + 1) - tailCoeff n j k g m) = (if (m : ℤ) =
      j - 1 - k then g 0 else 0) + tailCoeff n j (k + 1) (derivWithin g (Ici 0)) m := by
    simpa only [tailCoeff, Nat.cast_add, Nat.cast_one, show (m : ℤ) + 1 + k - j - 1 =
      (m : ℤ) + k - j by omega, show (m : ℤ) + ((k : ℤ) + 1) - j = (m : ℤ) + 1 + k - j by omega,
      show ((m : ℤ) + 1 + k - j = 0) ↔ ((m : ℤ) = j - 1 - k) by omega] using
      integral_szaszBasisZ_sub_eq_add_derivWithin hA hAn ((m : ℤ) + 1 + k - j) hg_diff hg hg'
  simp_rw [hibp, mul_add]; rcases tailCoeff_bound hA hAn j (k + 1) hg' with ⟨_, _, hc'⟩
  rw [(summable_of_ne_finset_zero (s := {(j - 1 - k).toNat}) fun m hm ↦ by
    simp [show (m : ℤ) ≠ j - 1 - k from fun h ↦ hm (Finset.mem_singleton.mpr (by omega))]
    ).tsum_add (summable_szaszBasis_mul_seq hn.le hc' x)]
  have h0 : (∑' m : ℕ, szaszBasis n m x * (if (m : ℤ) = j - 1 - k then g 0 else 0)) =
      szaszBasisZ n (j - 1 - k) x * g 0 := by
    rcases lt_or_ge (j - 1 - k) 0 with hk | hk
    · simp [show ∀ m : ℕ, (m : ℤ) ≠ j - 1 - k from fun m ↦ by omega, szaszBasisZ_of_neg hk]
    obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le hk
    exact (tsum_eq_single m₀ fun m hm ↦ by simp [show (m : ℤ) ≠ j - 1 - k by omega]).trans
      (by simp [hm₀, szaszBasisZ_of_natCast])
  rw [h0]; ring

private lemma exists_pos_lt {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) :
    ∃ A', 0 < A' ∧ A' < n ∧ A ≤ A' := ⟨max A (n / 2), lt_of_lt_of_le (half_pos (hA.trans_lt hAn))
  (le_max_right _ _), max_lt hAn (half_lt_self (hA.trans_lt hAn)), le_max_left _ _⟩

private lemma iteratedDeriv_szaszMirakjanDurrmeyer_tail {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (j : ℤ) {l : ℕ} (hl : 1 ≤ l) {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule A) :
    ∀ k : ℕ, 1 ≤ k → k ≤ l → ∀ x : ℝ,
      iteratedDeriv k (szaszMirakjanDurrmeyer n j f) x =
        n * (∑ ν ∈ Finset.Icc 1 (min (j - 1).toNat (k - 1)),
          iteratedDeriv (k - 1 - ν) (szaszBasis n (j.toNat - 1 - ν)) x *
            iteratedDerivWithin ν f (Ici 0) 0) +
        n * ∑' m : ℕ, szaszBasis n m x * tailCoeff n j k (iteratedDerivWithin k f (Ici 0)) m := by
  obtain ⟨A', hA', hA'n, hAA'⟩ := exists_pos_lt hA hAn
  have hmem := expGrowthSubmodule_of_iteratedDerivWithin_pos hA' hdiff
    (expGrowthSubmodule_mono hAA' hf)
  intro k hk; induction k, hk using Nat.le_induction with
  | base =>
    intro _ x; have hf0 : f ∈ expGrowthSubmodule A' := by simpa using hmem 0 (by omega)
    have hf1 : derivWithin f (Ici 0) ∈ expGrowthSubmodule A' := by simpa using hmem 1 (by omega)
    have hfin : HasDerivAt (fun y ↦ f 0 * ∑ r ∈ Finset.range j.toNat, szaszBasis n r y)
        (-(n * f 0 * szaszBasisZ n (j - 1) x)) x := ((HasDerivAt.fun_sum fun r _ ↦
      hasDerivAt_szaszBasis n r x).const_mul _).congr_deriv (by
        simp_rw [deriv_szaszBasis_eq, ← Finset.mul_sum]
        rw [show (fun r : ℕ ↦ szaszBasisZ n ((r : ℤ) - 1) x - szaszBasis n r x) = fun r : ℕ ↦
          szaszBasisZ n ((r : ℤ) - 1) x - szaszBasisZ n (((r + 1 : ℕ) : ℤ) - 1) x from funext
            fun r ↦ by simp [add_sub_cancel_right], Finset.sum_range_sub' (fun r : ℕ ↦
            szaszBasisZ n ((r : ℤ) - 1) x) j.toNat, Nat.cast_zero,
          szaszBasisZ_of_neg (by omega : (0 : ℤ) - 1 < 0), zero_sub]
        rcases le_or_gt j 0 with hj | hj
        · simp [Int.toNat_of_nonpos hj, szaszBasisZ_of_neg (by omega : j - 1 < 0)]
        · rw [show ((j.toNat : ℤ) - 1) = j - 1 by omega]; ring)
    simp only [Nat.sub_self, min_zero, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      mul_zero, zero_add, iteratedDeriv_one]
    rw [funext (szaszMirakjanDurrmeyer_eq_tail hA'.le hA'n j hf0)]
    simp_rw [mul_left_comm (szaszBasis n _ _) n, tsum_mul_left]
    exact ((hfin.add (hasDerivAt_tailCoeff_series hA'.le hA'n j 0 (hdiff 0 (by omega)) hf0 hf1
      x)).congr_deriv (by rw [iteratedDerivWithin_zero, iteratedDerivWithin_one]; ring)).deriv
  | succ k hk ih =>
    intro hk1 x; have hfin := (HasDerivAt.fun_sum fun ν (hν : ν ∈ Finset.Icc 1 (min (j - 1).toNat
        (k - 1))) ↦ ((((contDiff_szaszBasis n (j.toNat - 1 - ν)).differentiable_iteratedDeriv
        (k - 1 - ν) (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x).hasDerivAt).congr_deriv
        (by rw [← iteratedDeriv_succ, show k - 1 - ν + 1 = k - ν by
          have := (Finset.mem_Icc.mp hν).2.trans (min_le_right _ _); omega])).mul_const
        (iteratedDerivWithin ν f (Ici 0) 0)).const_mul n
    have hinf := hasDerivAt_tailCoeff_series hA'.le hA'n j k (hdiff k hk1)
      (hmem k (Nat.le_of_succ_le hk1)) (by rw [← iteratedDerivWithin_succ]; exact hmem _ hk1) x
    rw [iteratedDeriv_succ, ((hfin.add hinf).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      ih (Nat.le_of_succ_le hk1) y)).deriv, ← iteratedDerivWithin_succ]
    simp only [Nat.add_sub_cancel]; by_cases hkj : k ≤ (j - 1).toNat
    · rw [min_eq_right (by omega), min_eq_right hkj, ← Nat.sub_add_cancel hk,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1), Nat.sub_add_cancel hk, Nat.sub_self,
        iteratedDeriv_zero, ← Int.toNat_of_nonneg (by omega : 0 ≤ j - 1 - (k : ℤ)),
        show (j - 1 - (k : ℤ)).toNat = j.toNat - 1 - k by omega, szaszBasisZ_of_natCast]; ring
    · rw [min_eq_left (by omega), min_eq_left (by omega), szaszBasisZ_of_neg (by omega)]; ring

private lemma iteratedDerivWithin_Ici_of_contDiff (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin k f (Ici 0) x = iteratedDeriv k f x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx

/-- Proposition 1 (`prop-derivative`, L418–427): representation of $(S_{n,j} f)^{(l)}(x)$ for
$l \ge 1$, $0 \le A < n$, and all $j \in \mathbb{Z}$, $x \in \mathbb{R}$. -/
theorem iteratedDeriv_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {l : ℕ} (hl : 1 ≤ l) {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule A) (x : ℝ) :
    iteratedDeriv l (szaszMirakjanDurrmeyer n j f) x =
      n * (∑ ν ∈ Finset.Icc 1 (min (j - 1).toNat (l - 1)), iteratedDeriv (l - 1 - ν)
        (szaszBasis n (j.toNat - 1 - ν)) x * iteratedDerivWithin ν f (Ici 0) 0) +
      n * ∑' r : ℕ, szaszBasis n ((max 0 (j - l)).toNat + r) x * ∫ t in Ici (0 : ℝ),
        szaszBasis n ((max 0 (l - j)).toNat + r) t * iteratedDerivWithin l f (Ici 0) t := by
  rw [iteratedDeriv_szaszMirakjanDurrmeyer_tail hA hAn j hl hdiff hf l hl le_rfl x,
    tsum_szaszBasis_mul_tailCoeff_eq hA hAn j l hf x]

/-- Version of Proposition 1 on $[0, \infty)$ using `iteratedDerivWithin` on `Set.Ici 0`. -/
theorem iteratedDerivWithin_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (j : ℤ) {l : ℕ} (hl : 1 ≤ l) {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule A) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin l (szaszMirakjanDurrmeyer n j f) (Ici 0) x =
      n * (∑ ν ∈ Finset.Icc 1 (min (j - 1).toNat (l - 1)), iteratedDeriv (l - 1 - ν)
        (szaszBasis n (j.toNat - 1 - ν)) x * iteratedDerivWithin ν f (Ici 0) 0) +
      n * ∑' r : ℕ, szaszBasis n ((max 0 (j - l)).toNat + r) x * ∫ t in Ici (0 : ℝ),
        szaszBasis n ((max 0 (l - j)).toNat + r) t * iteratedDerivWithin l f (Ici 0) t := by
  obtain ⟨A', hA', hA'n, hAA'⟩ := exists_pos_lt hA hAn
  rw [iteratedDerivWithin_Ici_of_contDiff l (contDiff_szaszMirakjanDurrmeyer hA'.le hA'n j (by
    simpa using expGrowthSubmodule_of_iteratedDerivWithin_pos hA' hdiff
      (expGrowthSubmodule_mono hAA' hf) 0 (Nat.zero_le l))) hx]
  exact iteratedDeriv_szaszMirakjanDurrmeyer hA hAn j hl hdiff hf x

/-- Simplified derivative identity for $j \le 1$ (Remark at L431–436):
$(S_{n,j} f)^{(l)}(x) = (S_{n, j - l} f^{(l)})(x)$. -/
theorem iteratedDeriv_szaszMirakjanDurrmeyer_of_le_one {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    {j : ℤ} (hj : j ≤ 1) {l : ℕ} (hl : 1 ≤ l) {f : ℝ → ℝ}
    (hdiff : ∀ m < l, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0))
    (hf : iteratedDerivWithin l f (Ici 0) ∈ expGrowthSubmodule A) (x : ℝ) :
    iteratedDeriv l (szaszMirakjanDurrmeyer n j f) x =
      szaszMirakjanDurrmeyer n (j - l) (iteratedDerivWithin l f (Ici 0)) x := by
  rw [iteratedDeriv_szaszMirakjanDurrmeyer hA hAn j hl hdiff hf x,
    szaszMirakjanDurrmeyer_of_nonpos (by omega), Int.toNat_of_nonpos (by omega : j - 1 ≤ 0),
    zero_min, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, zero_add,
    show (max 0 (j - l)).toNat = 0 by omega, show (max 0 ((l : ℤ) - j)).toNat =
    (-(j - l)).toNat by omega, ← tsum_mul_left]
  exact tsum_congr fun r ↦ by rw [zero_add, add_comm r (-(j - l)).toNat]; ring

/-! ### 3. Differential Operator $\mathcal{D}_j^2$ and Commutativity (Theorem 3) -/

/-- Factorization of the second-order differential operator on $(0, \infty)$:
$(\mathcal{D}_j^2 f)(x) = x^j \frac{d}{dx}\bigl(x^{1-j} f'(x)\bigr)$ (`eq.X2-1`, L481). -/
theorem diffOp2_eq_zpow_deriv_of_pos (j : ℤ) {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf2 : DifferentiableAt ℝ (deriv f) x) :
    diffOp2 j f x = x ^ j * deriv (fun t ↦ t ^ (1 - j) * deriv f t) x := by
  have hmul : deriv (fun t ↦ t ^ (1 - j) * deriv f t) x = (1 - (j : ℝ)) * x ^ (-j) * deriv f x +
      x ^ (1 - j) * deriv (deriv f) x := (((hasDerivAt_zpow (1 - j) x (Or.inl hx.ne')).congr_deriv
    (by simp [show (1 - j : ℤ) - 1 = -j by omega])).mul hf2.hasDerivAt).deriv
  rw [diffOp2_eq_deriv_of_pos j f hx, iteratedDeriv_succ, iteratedDeriv_one, hmul, mul_add,
    ← mul_assoc, mul_left_comm (x ^ j) (1 - (j : ℝ)), ← zpow_add₀ hx.ne', add_neg_cancel,
    zpow_zero, mul_one, ← mul_assoc, ← zpow_add₀ hx.ne', add_sub_cancel, zpow_one]

/-- Annihilation of $e_j(t) = t^j$ by $\mathcal{D}_j^2$ on $(0, \infty)$ for all
$j \in \mathbb{Z}$ (L483). -/
theorem diffOp2_zpow_self (j : ℤ) {x : ℝ} (hx : 0 < x) :
    diffOp2 j (fun t : ℝ ↦ t ^ j) x = 0 := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), deriv (fun s : ℝ ↦ s ^ j) t = (j : ℝ) * t ^ (j - 1) :=
    fun t ht ↦ (hasDerivAt_zpow j t (Or.inl ht.ne')).deriv
  have hev : (fun t : ℝ ↦ t ^ (1 - j) * deriv (fun s : ℝ ↦ s ^ j) t) =ᶠ[𝓝 x] fun _ ↦ (j : ℝ) :=
    Eventually.mono (Ioi_mem_nhds hx) fun t ht ↦ by dsimp only; rw [hd t ht, mul_left_comm,
      ← zpow_add₀ ht.ne', show 1 - j + (j - 1) = 0 by omega, zpow_zero, mul_one]
  rw [diffOp2_eq_zpow_deriv_of_pos j hx ((((hasDerivAt_zpow (j - 1) x (Or.inl hx.ne')).const_mul
    (j : ℝ)).differentiableAt).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) hd)),
    hev.deriv_eq, deriv_const, mul_zero]

/-- Annihilation of the polynomial $e_j(t) = t^j$ by $\mathcal{D}_j^2$ on all of $\mathbb{R}$
when $j \ge 0$ (L483). -/
theorem diffOp2_monomial_self {j : ℤ} (hj : 0 ≤ j) (x : ℝ) :
    diffOp2 j (fun t : ℝ ↦ t ^ j.toNat) x = 0 := by
  by_cases hx : 0 ≤ x
  · have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ j.toNat) := contDiff_id.pow j.toNat
    rw [diffOp2_apply, iteratedDerivWithin_Ici_of_contDiff 2 hpoly hx, ← iteratedDerivWithin_one,
      iteratedDerivWithin_Ici_of_contDiff 1 hpoly hx, iteratedDeriv_pow, iteratedDeriv_pow]
    obtain ⟨_ | _ | m, rfl⟩ := Int.eq_ofNat_of_zero_le hj <;> [simp; simp;
      (simp only [Int.toNat_natCast, Nat.descFactorial_succ, Nat.descFactorial_zero,
        Nat.sub_zero, Nat.add_sub_cancel]; push_cast; ring)]
  · have hnu : ¬UniqueDiffWithinAt ℝ (Ici 0) x := fun h ↦ hx (by simpa using h.mem_closure)
    rw [diffOp2_apply, iteratedDerivWithin_succ, derivWithin_zero_of_not_uniqueDiffWithinAt hnu,
      derivWithin_zero_of_not_uniqueDiffWithinAt hnu, mul_zero, mul_zero, add_zero]

private lemma zpow_mul_exp_le {r : ℤ} {A C t : ℝ} (ht : 1 ≤ t) {y : ℝ}
    (hy : |y| ≤ C * Real.exp (A * t)) :
    |t ^ r * y| ≤ (r.toNat.factorial : ℝ) * C * Real.exp ((A + 1) * t) := by
  have hz : t ^ r ≤ (r.toNat.factorial : ℝ) * Real.exp t := by
    rcases lt_or_ge r 0 with hr | hr
    · simpa [Int.toNat_of_nonpos hr.le] using
        (zpow_le_one_of_nonpos₀ ht hr.le).trans (Real.one_le_exp (by linarith))
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr; simpa [mul_comm] using
        (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
          (Real.pow_div_factorial_le_exp t (by linarith) m)
  rw [abs_mul, abs_of_nonneg (zpow_nonneg (by linarith) _)]
  exact (mul_le_mul hz hy (abs_nonneg _) (by positivity)).trans_eq
    (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring)

private lemma expGrowthSubmodule_of_Icc_and_ge_one {A C : ℝ} (hA : 0 ≤ A) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hge1 : ∀ x ≥ 1, |g x| ≤ C * Real.exp (A * x)) :
    g ∈ expGrowthSubmodule A := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)
  refine mem_expGrowthSubmodule_iff.mpr ((hasExpGrowthOnIci_iff A g).mpr
    ⟨hg_cont.locallyIntegrableOn measurableSet_Ici, max (max M C) 1,
      zero_lt_one.trans_le (le_max_right _ _), fun x hx ↦ ?_⟩)
  rcases le_or_gt x 1 with hx1 | hx1
  · exact ((Real.norm_eq_abs (g x) ▸ hM x ⟨hx, hx1⟩).trans ((le_max_left M C).trans
      (le_max_left _ 1))).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _))
      (Real.one_le_exp (mul_nonneg hA hx)))
  · exact (hge1 x hx1.le).trans (mul_le_mul_of_nonneg_right
      ((le_max_right M C).trans (le_max_left _ 1)) (Real.exp_pos _).le)

private lemma derivWithin_and_second_mem_expGrowthSubmodule (j : ℤ) {f : ℝ → ℝ}
    (hf_smooth : ContDiffOn ℝ 2 f (Ici 0)) (hDf : diffOp2 j f ∈ expGrowthUnionSubmodule) :
    ∃ A ≥ 0, diffOp2 j f ∈ expGrowthSubmodule A ∧
      derivWithin f (Ici 0) ∈ expGrowthSubmodule A ∧
      iteratedDerivWithin 2 f (Ici 0) ∈ expGrowthSubmodule A := by
  rcases mem_expGrowthUnionSubmodule_iff.mp hDf with ⟨B, hB, hDfB⟩
  rcases (mem_expGrowthSubmodule_iff.mp hDfB).exists_bound with ⟨K, hK, hbound⟩
  let g₁ := derivWithin f (Ici 0); let g₂ := iteratedDerivWithin 2 f (Ici 0)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Ici 0) :=
    hf_smooth.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast)
  have hg₁_cont := hg₁_c1.continuousOn; have hg₂_cont : ContinuousOn g₂ (Ici 0) :=
    hf_smooth.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)
  have hg₁_mem : g₁ ∈ expGrowthSubmodule (B + 2) := by
    refine expGrowthSubmodule_of_Icc_and_ge_one (C := ((j - 1).toNat.factorial : ℝ) *
      (|g₁ 1| + ((-j).toNat.factorial : ℝ) * K / (B + 1))) (by linarith) hg₁_cont fun x hx_ge ↦ ?_
    have hder : ∀ t ∈ uIcc (1 : ℝ) x, HasDerivAt (fun s ↦ s ^ (1 - j) * g₁ s)
        (t ^ (-j) * diffOp2 j f t) t := fun t ht ↦ by
      rw [uIcc_of_le hx_ge] at ht; have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hnhds := mem_of_superset (Ioi_mem_nhds ht0) Ioi_subset_Ici_self
      refine ((hasDerivAt_zpow (1 - j) t (Or.inl ht0.ne')).mul ((hg₁_c1.contDiffAt
        hnhds).differentiableAt one_ne_zero).hasDerivAt).congr_deriv ?_
      dsimp [g₁]
      rw [diffOp2_apply, ← derivWithin_of_mem_nhds hnhds, ← iteratedDerivWithin_one,
        ← iteratedDerivWithin_succ, show (1 - j : ℤ) - 1 = -j by omega,
        show t ^ (1 - j) = t ^ (-j) * t by rw [← zpow_add_one₀ ht0.ne']; congr 1; omega]
      push_cast; ring
    have hint : IntervalIntegrable (fun t ↦ t ^ (-j) * diffOp2 j f t) volume 1 x := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hx_ge, diffOp2_def]
      exact (continuousOn_id.zpow₀ (-j) fun t ht ↦ Or.inl (by dsimp; linarith [ht.1])).mul
        (((continuousOn_const.mul hg₁_cont).add (continuousOn_id.mul hg₂_cont)).mono
          fun t ht ↦ (by linarith [ht.1] : 0 ≤ t))
    rw [show g₁ x = x ^ (j - 1) * (g₁ 1 + ∫ t in (1 : ℝ)..x, t ^ (-j) * diffOp2 j f t) by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, one_zpow, one_mul,
        add_sub_cancel, ← mul_assoc, ← zpow_add₀ (by linarith),
        show j - 1 + (1 - j) = 0 by omega, zpow_zero, one_mul]]
    exact (zpow_mul_exp_le (A := B + 1) (C := |g₁ 1| + ((-j).toNat.factorial : ℝ) * K / (B + 1))
      hx_ge ((abs_add_le _ _).trans ((add_le_add (le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (by positivity : 0 ≤ (B + 1) * x))) (abs_intervalIntegral_le_div_exp
        (by positivity : 0 < B + 1) hx_ge (by positivity) hint fun t ht ↦
          zpow_mul_exp_le ht.1 (hbound t (by linarith [ht.1])))).trans_eq (by ring)))).trans_eq
      (by ring_nf)
  rcases (mem_expGrowthSubmodule_iff.mp hg₁_mem).exists_bound with ⟨K₁, _, hg₁_bound⟩
  refine ⟨B + 2, by linarith, expGrowthSubmodule_mono (by linarith) hDfB, hg₁_mem,
    expGrowthSubmodule_of_Icc_and_ge_one (C := K + |1 - (j : ℝ)| * K₁) (by linarith) hg₂_cont
      fun x hx_ge ↦ (le_mul_of_one_le_left (abs_nonneg _) hx_ge).trans ?_⟩
  rw [show x * |g₂ x| = |x * g₂ x| by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)],
    show x * g₂ x = diffOp2 j f x - (1 - (j : ℝ)) * g₁ x by
      rw [diffOp2_apply]; dsimp [g₁, g₂]; ring]
  exact (abs_sub _ _).trans (by
    rw [abs_mul]; exact (add_le_add ((hbound x (by linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show B * x ≤ (B + 2) * x by nlinarith)) hK.le))
      (mul_le_mul_of_nonneg_left (hg₁_bound x (by linarith)) (abs_nonneg _))).trans_eq (by ring))

private lemma t_mul_szaszBasisZ_eq {n : ℝ} (hn : n ≠ 0) (r : ℤ) (t : ℝ) :
    t * szaszBasisZ n r t = ((r : ℝ) + 1) / n * szaszBasisZ n (r + 1) t := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [szaszBasisZ_of_neg hr, mul_zero]; rcases eq_or_lt_of_le (by omega : r ≤ -1) with rfl | _
      <;> [simp; rw [szaszBasisZ_of_neg (by omega : r + 1 < 0), mul_zero]]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, szaszBasisZ_of_natCast,
      szaszBasisZ_of_natCast, show t * szaszBasis n m t = (n * t * szaszBasis n m t) / n by
        field_simp, ← succ_mul_szaszBasis]; push_cast; ring

private lemma szaszBasis_succ_mul_tailCoeff (n : ℝ) (j : ℤ) (g : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    szaszBasis n (m + 1) x * (((m + 1 : ℕ) : ℝ) * tailCoeff n j 1 g (m + 1)) =
      x * (n * (szaszBasis n m x * tailCoeff n j 2 g m)) := by
  rw [show tailCoeff n j 1 g (m + 1) = tailCoeff n j 2 g m by simp only [tailCoeff,
    show ((m + 1 : ℕ) : ℤ) + (1 : ℕ) - j = (m : ℤ) + (2 : ℕ) - j by omega],
    mul_left_comm, ← mul_assoc]; push_cast; rw [succ_mul_szaszBasis]; ring

/-- Theorem 3 (`lem-com-diff`, L485–494) on all of $\mathbb{R}$: for any $j \in \mathbb{Z}$,
if $f \in E \cap C^2[0,\infty)$ satisfies $\mathcal{D}_j^2 f \in E$ (and $f'(0) = 0$ when
$j \ge 2$), then for $n$ sufficiently large, $(S_{n,j}(\mathcal{D}_j^2 f))(x) =
(1 - j)(S_{n,j} f)'(x) + x (S_{n,j} f)''(x)$ for all $x \in \mathbb{R}$. -/
theorem szaszMirakjanDurrmeyer_diffOp2_comm_real (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthUnionSubmodule) (hf_smooth : ContDiffOn ℝ 2 f (Set.Ici 0))
    (hDf : diffOp2 j f ∈ expGrowthUnionSubmodule)
    (hf0 : 2 ≤ j → derivWithin f (Set.Ici 0) 0 = 0) :
    ∃ N : ℝ, ∀ n > N, ∀ x : ℝ,
      szaszMirakjanDurrmeyer n j (diffOp2 j f) x =
        (1 - (j : ℝ)) * deriv (szaszMirakjanDurrmeyer n j f) x +
          x * iteratedDeriv 2 (szaszMirakjanDurrmeyer n j f) x := by
  rcases mem_expGrowthUnionSubmodule_iff.mp hf with ⟨A₀, hA₀, _⟩
  rcases derivWithin_and_second_mem_expGrowthSubmodule j hf_smooth hDf with
    ⟨A₁, _, hDf₁, hg₁, hg₂⟩
  let A := max A₀ A₁; have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  have hle : A₁ ≤ A := le_max_right _ _; have hDfA := expGrowthSubmodule_mono hle hDf₁
  have hg₁A := expGrowthSubmodule_mono hle hg₁; have hg₂A := expGrowthSubmodule_mono hle hg₂
  have hdiff2 : ∀ m < 2, DifferentiableOn ℝ (iteratedDerivWithin m f (Ici 0)) (Ici 0) :=
    fun m hm ↦ hf_smooth.differentiableOn_iteratedDerivWithin (by exact_mod_cast hm)
      (uniqueDiffOn_Ici 0)
  refine ⟨A, fun n hn x ↦ ?_⟩; have hn_pos := hA.trans_lt hn
  let g₁ := derivWithin f (Ici 0); let g₂ := iteratedDerivWithin 2 f (Ici 0)
  have hg₁_diff : DifferentiableOn ℝ g₁ (Ici 0) := by simpa [g₁] using hdiff2 1 (by omega)
  have htail := iteratedDeriv_szaszMirakjanDurrmeyer_tail hA hn j (by omega : 1 ≤ 2) hdiff2 hg₂A
  have hd1 : deriv (szaszMirakjanDurrmeyer n j f) x = n * ∑' m : ℕ, szaszBasis n m x *
      tailCoeff n j 1 g₁ m := by simpa [iteratedDeriv_one, g₁] using htail 1 le_rfl (by omega) x
  have hd2 : iteratedDeriv 2 (szaszMirakjanDurrmeyer n j f) x =
      n * ∑' m : ℕ, szaszBasis n m x * tailCoeff n j 2 g₂ m := by
    have hs := htail 2 (by omega) le_rfl x
    rwa [Finset.sum_eq_zero fun ν hν ↦ by
      have := le_min_iff.mp (Finset.mem_Icc.mp hν).2; have := (Finset.mem_Icc.mp hν).1
      rw [show ν = 1 by omega, iteratedDerivWithin_one, hf0 (by omega), mul_zero],
      mul_zero, zero_add] at hs
  have hfin0 : diffOp2 j f 0 * (∑ k ∈ Finset.range j.toNat, szaszBasis n k x) = 0 := by
    rcases le_or_gt j 0 with hj0 | hj0; · simp [Int.toNat_of_nonpos hj0]
    rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj2 <;>
      [simp [diffOp2_apply]; simp [diffOp2_apply, hf0 hj2]]
  have hterm (k : ℕ) : n * tailCoeff n j 0 (diffOp2 j f) k =
      (1 - (j : ℝ)) * (n * tailCoeff n j 1 g₁ k) + k * tailCoeff n j 1 g₂ k := by
    have hdec : tailCoeff n j 0 (diffOp2 j f) k = (1 - (j : ℝ)) * tailCoeff n j 0 g₁ k +
        ((k : ℝ) - j + 1) / n * tailCoeff n j 1 g₂ k := by
      rw [tailCoeff, tailCoeff, tailCoeff, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrableOn_szaszBasisZ_mul hn _ hg₁A).const_mul _)
          ((integrableOn_szaszBasisZ_mul hn _ hg₂A).const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      have htm := t_mul_szaszBasisZ_eq hn_pos.ne' ((k : ℤ) - j) t
      simp only [Nat.cast_zero, add_zero, Nat.cast_one,
        show (k : ℤ) - j + 1 = (k : ℤ) + 1 - j by omega] at htm ⊢
      push_cast at htm; rw [diffOp2_apply]; linear_combination g₂ t * htm
    have hg₂_eq : derivWithin g₁ (Ici 0) = g₂ := by simp [g₁, g₂, iteratedDerivWithin_succ]
    have hibp := integral_szaszBasisZ_sub_eq_add_derivWithin hA hn ((k : ℤ) + 1 - j) hg₁_diff
      hg₁A (hg₂_eq.symm ▸ hg₂A)
    rw [show (k : ℤ) + 1 - j - 1 = (k : ℤ) + (0 : ℕ) - j by omega, hg₂_eq] at hibp
    change n * (tailCoeff n j 1 g₁ k - tailCoeff n j 0 g₁ k) =
      (if (k : ℤ) + 1 - j = 0 then g₁ 0 else 0) + tailCoeff n j 1 g₂ k at hibp
    have h0 : (1 - (j : ℝ)) * (if (k : ℤ) + 1 - j = 0 then g₁ 0 else 0) = 0 := by
      split_ifs <;> [rcases eq_or_ne j 1 with rfl | _ <;> [simp; simp [g₁, hf0 (by omega)]]; simp]
    rw [hdec, mul_add, show n * (((k : ℝ) - j + 1) / n * tailCoeff n j 1 g₂ k) = (1 - (j : ℝ)) *
      tailCoeff n j 1 g₂ k + k * tailCoeff n j 1 g₂ k by field_simp [hn_pos.ne']; ring]
    linear_combination -(1 - (j : ℝ)) * hibp - h0
  obtain ⟨_, _, hc1⟩ := tailCoeff_bound hA hn j 1 hg₁A
  obtain ⟨_, _, hc2⟩ := tailCoeff_bound hA hn j 2 hg₂A
  have hs1 : Summable fun k : ℕ ↦ szaszBasis n k x * ((1 - (j : ℝ)) * (n *
      tailCoeff n j 1 g₁ k)) := ((summable_szaszBasis_mul_seq hn_pos.le hc1 x).mul_left
    ((1 - (j : ℝ)) * n)).congr fun k ↦ by ring
  have hs2 : Summable fun k : ℕ ↦ szaszBasis n k x * (k * tailCoeff n j 1 g₂ k) :=
    (summable_nat_add_iff 1).mp ((((summable_szaszBasis_mul_seq hn_pos.le hc2 x).mul_left
      n).mul_left x).congr fun m ↦ (szaszBasis_succ_mul_tailCoeff n j g₂ x m).symm)
  rw [szaszMirakjanDurrmeyer_eq_tail hA hn j hDfA x, hfin0, zero_add]; simp_rw [hterm, mul_add]
  rw [hs1.tsum_add hs2, hs2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, szaszBasis_succ_mul_tailCoeff]
  rw [hd1, hd2, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  exact congrArg (· + _) (tsum_congr fun k ↦ by ring)

/-- Theorem 3 (`lem-com-diff`, L485–494) on $[0, \infty)$: for any $j \in \mathbb{Z}$, if
$f \in E \cap C^2[0,\infty)$ satisfies $\mathcal{D}_j^2 f \in E$ (and $f'(0) = 0$ when
$j \ge 2$), then for sufficiently large $n$, $S_{n,j}(\mathcal{D}_j^2 f)(x) =
\mathcal{D}_j^2(S_{n,j} f)(x)$ for all $x \ge 0$. -/
theorem szaszMirakjanDurrmeyer_diffOp2_comm (j : ℤ) {f : ℝ → ℝ}
    (hf : f ∈ expGrowthUnionSubmodule) (hf_smooth : ContDiffOn ℝ 2 f (Set.Ici 0))
    (hDf : diffOp2 j f ∈ expGrowthUnionSubmodule)
    (hf0 : 2 ≤ j → derivWithin f (Set.Ici 0) 0 = 0) :
    ∃ N : ℝ, ∀ n > N, ∀ x ≥ 0,
      szaszMirakjanDurrmeyer n j (diffOp2 j f) x =
        diffOp2 j (szaszMirakjanDurrmeyer n j f) x := by
  rcases mem_expGrowthUnionSubmodule_iff.mp hf with ⟨A₀, hA₀, hfA₀⟩
  rcases szaszMirakjanDurrmeyer_diffOp2_comm_real j hf hf_smooth hDf hf0 with ⟨N, hN⟩
  refine ⟨max N A₀, fun n hn x hx ↦ ?_⟩
  have hSn := contDiff_szaszMirakjanDurrmeyer hA₀ (lt_of_le_of_lt (le_max_right _ _) hn) j hfA₀
  rw [hN n (lt_of_le_of_lt (le_max_left _ _) hn) x, diffOp2_apply,
    iteratedDerivWithin_Ici_of_contDiff 2 hSn hx, ← iteratedDerivWithin_one,
    iteratedDerivWithin_Ici_of_contDiff 1 hSn hx, iteratedDeriv_one]

/-! ### 4. Iterated Differential Operators $\mathcal{D}_j^{2l}$ (Proposition 2 and Corollary 2) -/

private lemma contDiffOn_iteratedDeriv_Ioi {f : ℝ → ℝ} : ∀ (k m : ℕ),
    ContDiffOn ℝ ((m + k : ℕ) : WithTop ℕ∞) f (Ioi 0) →
      ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) (Ioi 0)
  | 0, _, hf => by simpa using hf
  | k + 1, m, hf => by
    rw [iteratedDeriv_succ]; exact (contDiffOn_iteratedDeriv_Ioi k (m + 1)
      (by rwa [add_assoc, add_comm 1 k])).deriv_of_isOpen isOpen_Ioi (by norm_cast)

private lemma contDiffOn_iterate_diffOp2_Ici (j : ℤ) {l : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * l : ℕ) f (Ici 0)) :
    ∀ k ≤ l, ContDiffOn ℝ ((2 * (l - k) : ℕ) : WithTop ℕ∞) ((diffOp2 j)^[k] f) (Ici 0)
  | 0, _ => by simpa using hf
  | k + 1, hk => by
    rw [iterate_succ_apply', diffOp2_def]
    have ihk : ContDiffOn ℝ ((2 * (l - (k + 1)) + 2 : ℕ) : WithTop ℕ∞)
        ((diffOp2 j)^[k] f) (Ici 0) := (contDiffOn_iterate_diffOp2_Ici j hf k
      (Nat.le_of_succ_le hk)).of_le (Nat.cast_le.mpr (by omega))
    have h1 : ContDiffOn ℝ ((2 * (l - (k + 1)) + 1 : ℕ) : WithTop ℕ∞)
        (derivWithin ((diffOp2 j)^[k] f) (Ici 0)) (Ici 0) :=
      ihk.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast)
    exact (contDiffOn_const.mul (h1.of_le (Nat.cast_le.mpr (by omega)))).add (contDiffOn_id.mul
      (by rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]; exact
        h1.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast)))

private lemma iteratedDeriv_iteratedDeriv (a b : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv a (iteratedDeriv b f) t = iteratedDeriv (a + b) f t := by
  simp_rw [iteratedDeriv_eq_iterate, ← iterate_add_apply]

private lemma iteratedDeriv_id_mul (m : ℕ) {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g t) : iteratedDeriv (m + 1) (fun s : ℝ ↦ s * g s) t =
      ((m : ℝ) + 1) * iteratedDeriv m g t + t * iteratedDeriv (m + 1) g t := by
  rw [show (fun s : ℝ ↦ s * g s) = (id : ℝ → ℝ) * g from rfl, iteratedDeriv_mul contDiffAt_id hg,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ ↦ by
      simp [iteratedDeriv_succ', deriv_id', iteratedDeriv_const]]
  simp [Nat.choose_zero_right, Nat.choose_one_right, iteratedDeriv_one]

/-- Proposition 2 (`iteratediff`, L556–563): $\mathcal{D}_j^{2l} f = (\mathcal{D}_j^2)^l f$
on $(0, \infty)$ for all $l \in \mathbb{N}$, $j \in \mathbb{Z}$, and $f \in C^{2l}(0, \infty)$. -/
theorem diffOp2Iter_eq_iterate (j : ℤ) :
    ∀ (l : ℕ) {f : ℝ → ℝ}, ContDiffOn ℝ (2 * l : ℕ) f (Set.Ioi 0) →
      ∀ {x : ℝ}, 0 < x → diffOp2Iter j l f x = (diffOp2 j)^[l] f x
  | 0, _, _, _, _ => by simp
  | l + 1, f, hf, x, hx => by
    have hDf : ContDiffOn ℝ (2 * l : ℕ) (diffOp2 j f) (Ioi 0) :=
      ((contDiffOn_const.mul (hf.deriv_of_isOpen isOpen_Ioi (by norm_cast; omega))).add
        (contDiffOn_id.mul (contDiffOn_iteratedDeriv_Ioi 2 (2 * l) hf))).congr fun y hy ↦
          diffOp2_eq_deriv_of_pos j f hy
    rw [iterate_succ_apply, ← diffOp2Iter_eq_iterate j l hDf hx]
    rcases l with _ | m
    · rw [diffOp2Iter_zero, diffOp2Iter_succ_eq_deriv_of_pos j 0 f hx, iteratedDeriv_one,
        diffOp2_eq_zpow_deriv_of_pos j hx (((hf.deriv_of_isOpen isOpen_Ioi
          (by norm_cast)).contDiffAt (Ioi_mem_nhds hx)).differentiableAt one_ne_zero)]
      simp only [Nat.zero_add, Nat.cast_one, iteratedDeriv_one]
    · rw [diffOp2Iter_succ_eq_deriv_of_pos j m (diffOp2 j f) hx,
        diffOp2Iter_succ_eq_deriv_of_pos j (m + 1) f hx, iteratedDeriv_succ']
      congr 1; refine EventuallyEq.iteratedDeriv_eq (m + 1) ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht; have hnhds := Ioi_mem_nhds ht
      have hdf2 := (contDiffOn_iteratedDeriv_Ioi 2 (m + 1)
        (hf.of_le (Nat.cast_le.mpr (by omega)))).contDiffAt hnhds
      have hder1 : ContDiffAt ℝ (m + 1 : ℕ) (deriv f) t :=
        (hf.deriv_of_isOpen isOpen_Ioi (by norm_cast; omega)).contDiffAt hnhds
      have hid : ContDiffAt ℝ (m + 1 : ℕ) (fun s : ℝ ↦ s) t := contDiffAt_id
      have hmul_d : deriv (fun s ↦ s ^ (((m + 2 : ℕ) : ℤ) - j) *
          iteratedDeriv (m + 2) f s) t = _ := ((hasDerivAt_zpow (((m + 2 : ℕ) : ℤ) - j) t
        (Or.inl ht.ne')).mul (((contDiffOn_iteratedDeriv_Ioi (m + 2) 1 (hf.of_le
          (Nat.cast_le.mpr (by omega)))).contDiffAt hnhds).differentiableAt
          one_ne_zero).hasDerivAt).deriv
      rw [EventuallyEq.iteratedDeriv_eq (m + 1) (Eventually.mono hnhds fun s hs ↦
          diffOp2_eq_deriv_of_pos j f hs), show (fun s ↦ (1 - (j : ℝ)) * deriv f s + s *
          iteratedDeriv 2 f s) = (fun s ↦ (1 - (j : ℝ)) * deriv f s) + (fun s ↦ s *
          iteratedDeriv 2 f s) from rfl, iteratedDeriv_add (contDiffAt_const.mul hder1)
          (hid.mul hdf2), iteratedDeriv_const_mul_field, iteratedDeriv_id_mul m hdf2,
        ← iteratedDeriv_succ', iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv, hmul_d,
        ← iteratedDeriv_succ, show ((m + 2 : ℕ) : ℤ) - j - 1 = ((m + 1 : ℕ) : ℤ) - j by omega,
        show t ^ (((m + 2 : ℕ) : ℤ) - j) = t ^ (((m + 1 : ℕ) : ℤ) - j) * t by
          rw [← zpow_add_one₀ ht.ne']; congr 1; omega]; push_cast; ring

/-- Explicit Leibniz-type expansion of $\mathcal{D}_j^{2l} f$ on $(0, \infty)$ (Corollary 2,
L589–595). -/
theorem diffOp2Iter_eq_sum (j : ℤ) (l : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * l : ℕ) f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    diffOp2Iter j l f x = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i * iteratedDeriv (l + i) f x := by
  rcases l with _ | l; · simp
  let m := l + 1
  have hzpow : ContDiffAt ℝ (m : ℕ) (fun t : ℝ ↦ t ^ ((m : ℤ) - j)) x :=
    contDiffAt_id.zpow (Or.inl hx.ne')
  rw [diffOp2Iter_succ_eq_deriv_of_pos j l f hx, show (fun t : ℝ ↦ t ^ ((m : ℤ) - j) *
      iteratedDeriv m f t) = iteratedDeriv m f * fun t : ℝ ↦ t ^ ((m : ℤ) - j) by
        ext; dsimp; ring, iteratedDeriv_mul ((contDiffOn_iteratedDeriv_Ioi m m
          (two_mul m ▸ hf)).contDiffAt (Ioi_mem_nhds hx)) hzpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hz := iteratedDerivWithin_zpow ((m : ℤ) - j) (m - i) isOpen_Ioi (by exact hx : x ∈ _)
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx] at hz; push_cast at hz
  have hpow : x ^ j * x ^ ((m : ℤ) - j - ((m - i : ℕ) : ℤ)) = x ^ i := by
    rw [← zpow_add₀ hx.ne', show j + ((m : ℤ) - j - ((m - i : ℕ) : ℤ)) = (i : ℤ) by
      have := Finset.mem_range.mp hi; omega, zpow_natCast]
  rw [iteratedDeriv_iteratedDeriv, add_comm i m, hz]
  linear_combination (m.choose i : ℝ) * (∏ r ∈ Finset.range (m - i), ((m : ℝ) - j - r)) *
    iteratedDeriv (m + i) f x * hpow

/-- Corollary 2 (L589–595) on $(0, \infty)$: explicit expansion of $(\mathcal{D}_j^2)^l f$. -/
theorem iterate_diffOp2_eq_sum (j : ℤ) (l : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * l : ℕ) f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    (diffOp2 j)^[l] f x = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i * iteratedDeriv (l + i) f x :=
  (diffOp2Iter_eq_iterate j l hf hx).symm.trans (diffOp2Iter_eq_sum j l hf hx)

/-- Corollary 2 (L589–595) on $[0, \infty)$ for $f \in C^{2l}[0, \infty)$ using
`iteratedDerivWithin`. -/
theorem iterate_diffOp2_eq_sum_Ici (j : ℤ) (l : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * l : ℕ) f (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    (diffOp2 j)^[l] f x = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i *
        iteratedDerivWithin (l + i) f (Set.Ici 0) x := by
  have heq : EqOn ((diffOp2 j)^[l] f) (fun y ↦ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * y ^ i *
        iteratedDerivWithin (l + i) f (Ici 0) y) (Ioi 0) := fun y hy ↦ (iterate_diffOp2_eq_sum
    j l (hf.mono Ioi_subset_Ici_self) hy).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [iteratedDerivWithin_Ici_eq_of_pos (l + i) f hy])
  exact heq.of_subset_closure (by simpa using contDiffOn_iterate_diffOp2_Ici j hf l le_rfl)
    (continuousOn_finsetSum _ fun i hi ↦ (continuousOn_const.mul (continuousOn_id.pow i)).mul
      (hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr ((Nat.add_le_add_left
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) l).trans_eq (two_mul l).symm))
        (uniqueDiffOn_Ici 0))) Ioi_subset_Ici_self (by rw [closure_Ioi]) hx

private lemma sum_diffOp2_subset {j : ℤ} (hj : 0 ≤ j) {l : ℕ} (hjl : j ≤ l) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (∏ r ∈ Finset.range (l - i),
        ((l : ℝ) - j - r)) * g i) = ∑ i ∈ Finset.Icc j.toNat l, (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * g i :=
  (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.mem_Icc.mp hi).2)) fun i hi1 hi2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi1 hi2
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : l - j.toNat < l - i)) (by
        rw [Nat.cast_sub (by omega : j.toNat ≤ l), (by exact_mod_cast Int.toNat_of_nonneg hj :
          (j.toNat : ℝ) = j)]; ring), mul_zero, zero_mul]).symm

/-- Reduced summation range $i \in \{j, \dots, l\}$ when $0 \le j \le l$ (L606) on $(0, \infty)$.
-/
theorem iterate_diffOp2_eq_sum_of_nonneg_le {j : ℤ} (hj : 0 ≤ j) {l : ℕ} (hjl : j ≤ l)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * l : ℕ) f (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    (diffOp2 j)^[l] f x = ∑ i ∈ Finset.Icc j.toNat l, (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i * iteratedDeriv (l + i) f x := by
  rw [iterate_diffOp2_eq_sum j l hf hx]; simpa only [mul_assoc] using sum_diffOp2_subset hj hjl _

/-- Reduced summation range $i \in \{j, \dots, l\}$ when $0 \le j \le l$ (L606) on $[0, \infty)$.
-/
theorem iterate_diffOp2_eq_sum_Ici_of_nonneg_le {j : ℤ} (hj : 0 ≤ j) {l : ℕ} (hjl : j ≤ l)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * l : ℕ) f (Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    (diffOp2 j)^[l] f x = ∑ i ∈ Finset.Icc j.toNat l, (l.choose i : ℝ) *
      (∏ r ∈ Finset.range (l - i), ((l : ℝ) - j - r)) * x ^ i *
        iteratedDerivWithin (l + i) f (Set.Ici 0) x := by
  rw [iterate_diffOp2_eq_sum_Ici j l hf hx]
  simpa only [mul_assoc] using sum_diffOp2_subset hj hjl _

end Papers.arxiv_2407_21722
