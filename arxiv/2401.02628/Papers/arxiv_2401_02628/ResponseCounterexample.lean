module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.TorusParseval

/-!
# Case-2 Refutations of Literal `Theorem 2.2` on $H^{\rho,s}_0$ (`HasSpacetimeZeroMean`)

Proves that literal Theorem 2.2 (`\label{main-result}`, `main.tex:295–298`, `arXiv:2401.02628v3`)
on $H^{\rho,s}_0$ (`HasSpacetimeZeroMean`, $\int_{\mathbb{T}^{\nu+d}} u = 0$, `main.tex:202–218`) is
false for every $\nu \ge 1$, $d \in \mathbb{N}$, $\lambda > 0$, $\mu \ge 0$, $\alpha > 0$, and
$p \in \mathbb{R}$, under analytic pure-angle forcing $g(\varphi, x) = \sin(\varphi_0) +
\sin(2\varphi_0)$ for both Diophantine and Liouvillean frequencies.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ResponseCounterexample

/-! ### Part 1 — Positive-strip embedding and pure-angle forcing -/

private lemma spatiotemporalBracket_rpow_le_exp_of_pos {ν d : ℕ} {ρ q : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), spatiotemporalBracket k j ^ q ≤
      C * Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j)) := by
  let m := Nat.ceil (max 0 q)
  refine ⟨max 1 ((Nat.factorial m : ℝ) / ρ ^ m), zero_lt_one.trans_le (le_max_left 1 _),
    fun k j ↦ ?_⟩
  have hbr_pow : spatiotemporalBracket k j ^ q ≤ spatiotemporalBracket k j ^ m :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_spatiotemporalBracket k j)
      ((le_max_right 0 q).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast _ m)
  by_cases hkj : k = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hkj
    simp only [spatiotemporalBracket_zero, one_pow, intL1Norm_zero, spatialFreqNorm_zero,
      CharP.cast_eq_zero, add_zero, mul_zero, Real.exp_zero, mul_one] at hbr_pow ⊢
    exact hbr_pow.trans (le_max_left 1 _)
  · have hbr_le : spatiotemporalBracket k j ≤ (intL1Norm k : ℝ) + spatialFreqNorm j := by
      by_cases hj : j = 0
      · subst hj; rw [spatiotemporalBracket_zero_right, spatialFreqNorm_zero, add_zero,
          angleBracket_def]
        exact max_le (by exact_mod_cast one_le_intL1Norm_iff.mpr fun hk0 ↦ hkj ⟨hk0, rfl⟩) le_rfl
      · exact spatiotemporalBracket_le_add_of_ne_zero k hj
    set z := (intL1Norm k : ℝ) + spatialFreqNorm j; set x := ρ * z
    have hx : 0 ≤ x := mul_nonneg hρ.le (add_nonneg (Nat.cast_nonneg _) (spatialFreqNorm_nonneg _))
    have hsum_le : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans (Real.sum_le_exp_of_nonneg hx (m + 1))
    have hmono : z ^ m ≤ ((Nat.factorial m : ℝ) / ρ ^ m) * Real.exp x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hρ m),
        show z ^ m * ρ ^ m = x ^ m by dsimp only [x]; rw [mul_pow, mul_comm]]
      exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hsum_le).trans_eq
        (mul_comm _ _)
    exact hbr_pow.trans ((pow_le_pow_left₀ (spatiotemporalBracket_pos k j).le hbr_le m).trans
      (hmono.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_nonneg _))))

/-- Every analytic spatiotemporal function $u \in H^{\rho, s}$ with $\rho > 0$ belongs to
$H^{0, r}$ for every Sobolev order $r \in \mathbb{R}$. -/
noncomputable def spaceOfPosStrip {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ) (u : BeamSpace ν d ρ s)
    (r : ℝ) : BeamSpace ν d 0 r where
  coeff := u.coeff
  conj_symm := u.conj_symm
  mem_weighted_l2 := by
    obtain ⟨C, hC, hbound⟩ := spatiotemporalBracket_rpow_le_exp_of_pos (ν := ν) (d := d)
      (q := r - s) hρ
    refine (u.mem_weighted_l2.const_smul C).mono' fun ⟨k, j⟩ ↦ ?_
    have hw : spaceWeight 0 r (k, j) ≤ C * spaceWeight ρ s (k, j) := by
      rw [spaceWeight_def, spaceWeight_def, zero_mul, Real.exp_zero, one_mul,
        show spatiotemporalBracket k j ^ r = spatiotemporalBracket k j ^ (r - s) *
          spatiotemporalBracket k j ^ s by
          rw [← Real.rpow_add (spatiotemporalBracket_pos k j), sub_add_cancel]]
      exact (mul_le_mul_of_nonneg_right (hbound k j)
        (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le _)).trans_eq (by ring)
    change ‖u.coeff (k, j) * (spaceWeight 0 r (k, j) : ℂ)‖ ≤
      ‖(C : ℂ) * (u.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ))‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spaceWeight_pos _ _ _).le,
      Real.norm_of_nonneg hC.le]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_eq (by ring)

lemma spaceOfPosStrip_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ) (u : BeamSpace ν d ρ s) (r : ℝ) :
    (spaceOfPosStrip hρ u r).coeff = u.coeff := by rfl

@[simp, grind =]
lemma coeff_spaceOfPosStrip {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ) (u : BeamSpace ν d ρ s) (r : ℝ)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (spaceOfPosStrip hρ u r).coeff p = u.coeff p := by rfl

lemma hasSpacetimeZeroMean_spaceOfPosStrip {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ)
    (u : BeamSpace ν d ρ s) (r : ℝ) :
    HasSpacetimeZeroMean (spaceOfPosStrip hρ u r) ↔ HasSpacetimeZeroMean u := by
      simp [hasSpacetimeZeroMean_iff]

lemma quasiPeriodicEval_spaceOfPosStrip {ν d : ℕ} {ρ s : ℝ} (hρ : 0 < ρ)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d ρ s) (r : ℝ)
    (tx : ℝ × EuclideanSpace ℝ (Fin d)) :
    quasiPeriodicEval ω (spaceOfPosStrip hρ u r) tx = quasiPeriodicEval ω u tx := by
  simp only [quasiPeriodicEval_def, evalSpace_def, coeff_spaceOfPosStrip]

/-- First-coordinate angle lattice mode $n e_0 \in \mathbb{Z}^\nu$ for $\nu \ge 1$. -/
def basisAngleMode (ν : ℕ) (hν : 1 ≤ ν) (n : ℤ) : Fin ν → ℤ := Pi.single ⟨0, hν⟩ n

lemma basisAngleMode_def (ν : ℕ) (hν : 1 ≤ ν) (n : ℤ) :
    basisAngleMode ν hν n = Pi.single ⟨0, hν⟩ n := by rfl

@[simp, grind =]
lemma basisAngleMode_zero (ν : ℕ) (hν : 1 ≤ ν) : basisAngleMode ν hν 0 = 0 := by
  simp [basisAngleMode_def]

@[simp, grind =]
lemma basisAngleMode_neg (ν : ℕ) (hν : 1 ≤ ν) (n : ℤ) :
    -basisAngleMode ν hν n = basisAngleMode ν hν (-n) := by
  ext i; by_cases hi : i = ⟨0, hν⟩ <;> simp [basisAngleMode_def, hi, Pi.single_eq_of_ne]

lemma basisAngleMode_sub (ν : ℕ) (hν : 1 ≤ ν) (a b : ℤ) :
    basisAngleMode ν hν a - basisAngleMode ν hν b = basisAngleMode ν hν (a - b) := by
  ext i; by_cases hi : i = ⟨0, hν⟩ <;> simp [basisAngleMode_def, hi, Pi.single_eq_of_ne]

@[simp, grind =]
lemma basisAngleMode_inj {ν : ℕ} {hν : 1 ≤ ν} {a b : ℤ} :
    basisAngleMode ν hν a = basisAngleMode ν hν b ↔ a = b :=
  ⟨fun h ↦ by simpa [basisAngleMode_def] using congrFun h ⟨0, hν⟩, fun h ↦ h ▸ rfl⟩

lemma freqPairing_basisAngleMode {ν : ℕ} (hν : 1 ≤ ν) (n : ℤ) (ω : EuclideanSpace ℝ (Fin ν)) :
    freqPairing (basisAngleMode ν hν n) ω.ofLp = (n : ℝ) * ω.ofLp ⟨0, hν⟩ := by
  rw [freqPairing_def, basisAngleMode_def, Fintype.sum_eq_single (⟨0, hν⟩ : Fin ν)
    fun _ hi ↦ by simp [Pi.single_eq_of_ne hi]]; simp

/-- Conjugate-symmetric two-mode angle profile
$c e^{\mathrm{i} n \varphi_0} + \overline{c} e^{-\mathrm{i} n \varphi_0} \in H^{\rho, r}_\varphi$
for $n \ne 0$ and $\nu \ge 1$. -/
noncomputable def basisTwoModeAngle {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0)
    (c : ℂ) : BeamAngleSpace ν ρ r where
  coeff k := if k = basisAngleMode ν hν n then c
    else if k = basisAngleMode ν hν (-n) then star c else 0
  conj_symm k := by
    have hne : basisAngleMode ν hν (-n) ≠ basisAngleMode ν hν n := by simp; omega
    by_cases hk1 : k = basisAngleMode ν hν n
    · subst hk1; simp [hne]
    · by_cases hk2 : k = basisAngleMode ν hν (-n)
      · subst hk2; simp [hne]
      · simp [hk1, hk2, show -k ≠ basisAngleMode ν hν n from
            fun h ↦ hk2 (by rw [← neg_neg k, h, basisAngleMode_neg]),
          show -k ≠ basisAngleMode ν hν (-n) from
            fun h ↦ hk1 (by rw [← neg_neg k, h, basisAngleMode_neg, neg_neg])]
  mem_weighted_l2 := by
    classical
    refine memℓp_gen (summable_of_ne_finset_zero
      (s := {basisAngleMode ν hν n, basisAngleMode ν hν (-n)}) fun k hk ↦ ?_)
    simp [show k ≠ basisAngleMode ν hν n from fun h ↦ hk (by simp [h]),
      show k ≠ basisAngleMode ν hν (-n) from fun h ↦ hk (by simp [h])]

@[simp, grind =]
lemma coeff_basisTwoModeAngle {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0) (c : ℂ)
    (k : Fin ν → ℤ) : (basisTwoModeAngle hν (ρ := ρ) (r := r) n hn c).coeff k =
      if k = basisAngleMode ν hν n then c
      else if k = basisAngleMode ν hν (-n) then star c else 0 := by rfl

private lemma coeff_basisTwoModeAngle_eq_zero_of_not_mem {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ}
    (n : ℤ) (hn : n ≠ 0) (c : ℂ) {k : Fin ν → ℤ}
    (hk : k ∉ ({basisAngleMode ν hν n, basisAngleMode ν hν (-n)} : Finset (Fin ν → ℤ))) :
    (basisTwoModeAngle hν (ρ := ρ) (r := r) n hn c).coeff k = 0 := by
  simp [show k ≠ basisAngleMode ν hν n from fun h ↦ hk (by simp [h]),
    show k ≠ basisAngleMode ν hν (-n) from fun h ↦ hk (by simp [h])]

private lemma omegaDerivAngle_basisTwoModeAngle {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ}
    (n : ℤ) (hn : n ≠ 0) (c : ℂ) (ω : EuclideanSpace ℝ (Fin ν)) :
    omegaDerivAngle (ρ := ρ) (s := r) ω (basisTwoModeAngle hν n hn c) =
      basisTwoModeAngle hν n hn (Complex.I * (((n : ℝ) * ω.ofLp ⟨0, hν⟩ : ℝ) : ℂ) * c) := by
  have hne : basisAngleMode ν hν (-n) ≠ basisAngleMode ν hν n := by simp; omega
  ext k; rw [coeff_omegaDerivAngle, coeff_basisTwoModeAngle, coeff_basisTwoModeAngle]
  by_cases hk1 : k = basisAngleMode ν hν n
  · subst hk1; simp [freqPairing_basisAngleMode]
  · by_cases hk2 : k = basisAngleMode ν hν (-n)
    · subst hk2; simp only [hne, ↓reduceIte, freqPairing_basisAngleMode, star_mul',
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    · simp [hk1, hk2]

private lemma smul_basisTwoModeAngle {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0)
    (a : ℝ) (c : ℂ) : a • basisTwoModeAngle (ν := ν) hν (ρ := ρ) (r := r) n hn c =
      basisTwoModeAngle hν n hn ((a : ℂ) * c) := by
  ext k; rw [BeamAngleSpace.coeff_smul, coeff_basisTwoModeAngle, coeff_basisTwoModeAngle]
  split_ifs <;> simp [star_mul']

private lemma evalAngle_basisTwoModeAngle {ν : ℕ} (hν : 1 ≤ ν) {ρ r : ℝ} (n : ℤ) (hn : n ≠ 0)
    (c : ℂ) (θ : EuclideanSpace ℝ (Fin ν)) :
    evalAngle (basisTwoModeAngle hν (ρ := ρ) (r := r) n hn c) (toTwoPiTorus θ) =
      2 * (c * Complex.exp (Complex.I * (((n : ℝ) * θ.ofLp ⟨0, hν⟩ : ℝ) : ℂ))).re := by
  classical
  have hne : basisAngleMode ν hν n ≠ basisAngleMode ν hν (-n) := by simp; omega
  rw [evalAngle_toTwoPiTorus, tsum_eq_sum (s := {basisAngleMode ν hν n, basisAngleMode ν hν (-n)})
    (fun k hk ↦ by rw [coeff_basisTwoModeAngle_eq_zero_of_not_mem hν n hn c hk, zero_mul]),
    Finset.sum_pair hne]
  simp only [coeff_basisTwoModeAngle, ↓reduceIte, hne.symm, freqPairing_basisAngleMode]
  have hstar : Complex.exp (Complex.I * ((((-n : ℤ) : ℝ) * θ.ofLp ⟨0, hν⟩ : ℝ) : ℂ)) =
      star (Complex.exp (Complex.I * (((n : ℝ) * θ.ofLp ⟨0, hν⟩ : ℝ) : ℂ))) := by
    rw [show ((((-n : ℤ) : ℝ) * θ.ofLp ⟨0, hν⟩ : ℝ) : ℂ) = -(((n : ℝ) * θ.ofLp ⟨0, hν⟩ : ℝ) : ℂ)
      by push_cast; ring, Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hstar, ← star_mul', Complex.add_re, Complex.star_def, Complex.conj_re]; ring

private lemma abs_evalAngle_basisTwoModeAngle_le {ν : ℕ} (hν : 1 ≤ ν) {r : ℝ} (n : ℤ)
    (hn : n ≠ 0) (c : ℂ) (φ : TwoPiTorus ν) :
    |evalAngle (basisTwoModeAngle hν (ρ := 0) (r := r) n hn c) φ| ≤ 2 * ‖c‖ := by
  classical
  have hne : basisAngleMode ν hν n ≠ basisAngleMode ν hν (-n) := by simp; omega
  rw [evalAngle_def]; refine (Complex.abs_re_le_norm _).trans ?_
  rw [tsum_eq_sum (s := {basisAngleMode ν hν n, basisAngleMode ν hν (-n)})
    (fun k hk ↦ by rw [coeff_basisTwoModeAngle_eq_zero_of_not_mem hν n hn c hk, zero_mul]),
    Finset.sum_pair hne]
  exact (norm_add_le _ _).trans ((add_le_add (by simp [norm_torusFourier])
    (by simp [norm_torusFourier, hne.symm])).trans_eq (two_mul ‖c‖).symm)

/-- Pure-angle forcing profile $g_0(\varphi) = \sin(\varphi_0) + \sin(2\varphi_0) \in
H^{\rho_0, s}_\varphi(\mathbb{T}^\nu; \mathbb{R})$ with zero mean. -/
noncomputable def counterexampleAngleForcing (ν : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    BeamAngleSpace ν ρ₀ s :=
  basisTwoModeAngle hν 1 (by decide) (-(Complex.I / 2)) +
    basisTwoModeAngle hν 2 (by decide) (-(Complex.I / 2))

lemma counterexampleAngleForcing_def (ν : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    counterexampleAngleForcing ν hν ρ₀ s = basisTwoModeAngle hν 1 (by decide) (-(Complex.I / 2)) +
      basisTwoModeAngle hν 2 (by decide) (-(Complex.I / 2)) := by rfl

@[simp, grind =]
lemma coeff_counterexampleAngleForcing_zero (ν : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    (counterexampleAngleForcing ν hν ρ₀ s).coeff 0 = 0 := by
  have hz : ∀ n : ℤ, n ≠ 0 → (0 : Fin ν → ℤ) ≠ basisAngleMode ν hν n := fun n hn h ↦ by
    have h0 := congrFun h ⟨0, hν⟩; simp [basisAngleMode_def] at h0; exact hn h0.symm
  simp [counterexampleAngleForcing_def, hz 1 (by decide), hz (-1) (by decide),
    hz 2 (by decide), hz (-2) (by decide)]

lemma coeff_counterexampleAngleForcing_one (ν : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    (counterexampleAngleForcing ν hν ρ₀ s).coeff (basisAngleMode ν hν 1) = -(Complex.I / 2) := by
  simp [counterexampleAngleForcing_def, show basisAngleMode ν hν 1 ≠ basisAngleMode ν hν 2 by simp,
    show basisAngleMode ν hν 1 ≠ basisAngleMode ν hν (-2) by simp]

lemma evalAngle_counterexampleAngleForcing {ν : ℕ} (hν : 1 ≤ ν) {ρ₀ s : ℝ}
    (hreg : (0 ≤ ρ₀ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ₀ ∧ 0 ≤ s)) (θ : EuclideanSpace ℝ (Fin ν)) :
    evalAngle (counterexampleAngleForcing ν hν ρ₀ s) (toTwoPiTorus θ) =
      Real.sin (θ.ofLp ⟨0, hν⟩) + Real.sin (2 * θ.ofLp ⟨0, hν⟩) := by
  rw [counterexampleAngleForcing_def, evalAngle_add hreg,
    evalAngle_basisTwoModeAngle hν 1 (by decide) (-(Complex.I / 2)) θ,
    evalAngle_basisTwoModeAngle hν 2 (by decide) (-(Complex.I / 2)) θ]
  have hsin : ∀ t : ℝ, 2 * (-(Complex.I / 2) * Complex.exp (Complex.I * (t : ℂ))).re =
      Real.sin t := fun t ↦ by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.I_re,
      zero_div, neg_zero, Complex.div_ofNat_im, Complex.I_im, Complex.add_re, Complex.ofReal_re,
      zero_mul, sub_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add]; ring
  rw [show (((1 : ℤ) : ℝ) * θ.ofLp ⟨0, hν⟩) = θ.ofLp ⟨0, hν⟩ by simp,
    show (((2 : ℤ) : ℝ) * θ.ofLp ⟨0, hν⟩) = 2 * θ.ofLp ⟨0, hν⟩ by norm_num, hsin, hsin]

/-- Analytic pure-angle forcing witness
$g(\varphi, x) = \sin(\varphi_0) + \sin(2\varphi_0) \in H^{\rho_0, s}$ with zero spacetime
average (`HasSpacetimeZeroMean g`) and $\Pi_0^\perp g = 0$. -/
noncomputable def counterexampleForcing (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    BeamSpace ν d ρ₀ s := angleLift (counterexampleAngleForcing ν hν ρ₀ s)

lemma counterexampleForcing_def (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    counterexampleForcing ν d hν ρ₀ s = angleLift (counterexampleAngleForcing ν hν ρ₀ s) := by rfl

@[simp, grind =]
lemma coeff_counterexampleForcing_zero_zero (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    (counterexampleForcing ν d hν ρ₀ s).coeff (0, 0) = 0 := by simp [counterexampleForcing_def]

theorem hasSpacetimeZeroMean_counterexampleForcing (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    HasSpacetimeZeroMean (counterexampleForcing ν d hν ρ₀ s) :=
  coeff_counterexampleForcing_zero_zero ν d hν ρ₀ s

theorem integral_evalSpace_counterexampleForcing {ν d : ℕ} (hν : 1 ≤ ν) {ρ₀ s : ℝ}
    (hreg : (0 ≤ ρ₀ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ₀ ∧ 0 ≤ s)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (counterexampleForcing ν d hν ρ₀ s) p) = 0 := by
  rw [integral_evalSpace _ hreg, coeff_counterexampleForcing_zero_zero, Complex.zero_re, mul_zero]

@[simp]
lemma spatialMeanProj_counterexampleForcing (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    spatialMeanProj (counterexampleForcing ν d hν ρ₀ s) = counterexampleAngleForcing ν hν ρ₀ s :=
  spatialMeanProj_angleLift _

@[simp]
lemma spatialZeroMeanProj_counterexampleForcing (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    spatialZeroMeanProj (counterexampleForcing ν d hν ρ₀ s) = 0 := by
  ext ⟨k, j⟩; by_cases hj : j = 0
  · subst hj; simp [coeff_spatialZeroMeanProj]
  · simp [counterexampleForcing_def, coeff_spatialZeroMeanProj_of_ne_zero _ _ hj,
      coeff_angleLift_of_ne_zero _ _ hj]

lemma counterexampleForcing_ne_zero (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s : ℝ) :
    counterexampleForcing ν d hν ρ₀ s ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun u : BeamSpace ν d ρ₀ s ↦ u.coeff (basisAngleMode ν hν 1, 0)) h0
  rw [counterexampleForcing_def, coeff_angleLift_zero, coeff_counterexampleAngleForcing_one,
    BeamSpace.coeff_zero] at hc
  exact (neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero two_ne_zero)) hc

lemma evalSpace_counterexampleForcing {ν d : ℕ} (hν : 1 ≤ ν) {ρ₀ s : ℝ}
    (hreg : (0 ≤ ρ₀ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ₀ ∧ 0 ≤ s))
    (θ : EuclideanSpace ℝ (Fin ν)) (x : EuclideanSpace ℝ (Fin d)) :
    evalSpace (counterexampleForcing ν d hν ρ₀ s) (toTwoPiTorus θ, toTwoPiTorus x) =
      Real.sin (θ.ofLp ⟨0, hν⟩) + Real.sin (2 * θ.ofLp ⟨0, hν⟩) := by
  have hreg_nu : (0 ≤ ρ₀ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ₀ ∧ 0 ≤ s) :=
    hreg.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by linarith [Nat.cast_nonneg (α := ℝ) d]⟩) Or.inr
  rw [← evalAngle_counterexampleAngleForcing hν hreg_nu θ, evalSpace_def, evalAngle_def]
  congr 1
  have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, (0 : Fin d → ℤ))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun k ↦ by simp [counterexampleForcing_def]
  · rintro ⟨k, j⟩ hmem; by_contra hnot; exact hmem (by
      simp [counterexampleForcing_def,
        coeff_angleLift_of_ne_zero _ _ (fun hj ↦ hnot ⟨k, Prod.ext rfl hj.symm⟩)])

/-! ### Part 2 — Vanishing of the zero-spatial-mean component $v = \Pi_0^\perp u$ -/

private lemma integrable_evalSpace_mul {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (a b : BeamSpace ν d 0 s) :
    Integrable fun q : TwoPiTorus ν × TwoPiTorus d ↦ evalSpace a q * evalSpace b q :=
  ((continuous_evalSpace a (Or.inl ⟨le_rfl, hs⟩)).mul
    (continuous_evalSpace b (Or.inl ⟨le_rfl, hs⟩))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Under any pure-angle forcing ($\Pi_0^\perp g = 0$), every solution
$u \in H^{0, s+4}$ of `fullBeamTorusOp = 0` with $\lambda > 0, \mu \ge 0, \alpha > 0,
\varepsilon > 0$ satisfies $\Pi_0^\perp u = 0$. -/
theorem spatialZeroMeanProj_eq_zero_of_pureAngle_fullBeamTorusOp_eq_zero {ν d : ℕ}
    {s lam mu α p ε : ℝ} (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hε : 0 < ε) (ω : EuclideanSpace ℝ (Fin ν))
    {g : BeamSpace ν d 0 s} (hg_zm : spatialZeroMeanProj g = 0) {u : BeamSpace ν d 0 (s + 4)}
    (hfull : fullBeamTorusOp le_rfl hs_nu lam mu α p ε ω g u = 0) :
    spatialZeroMeanProj u = 0 := by
  let v := spatialZeroMeanProj u
  let v₂ := inclusionZeroMean (ρ' := 0) (s' := s + 2) le_rfl (by linarith) v
  let v₁ := inclusionZeroMean (ρ' := 0) (s' := s + 1) le_rfl (by linarith) v
  let u₂ := inclusionSpace (ρ' := 0) (s' := s + 2) le_rfl (by linarith) u
  let b := energyAngleFull le_rfl hs_nu lam ω u₂
  let w_zm := omegaDerivZeroMean ω v₁; let v_sp := v.toBeamSpace; let w := w_zm.toBeamSpace
  have hzm_eq : constBeamOp lam mu ε ω v +
      (ε ^ (2 * p) * α) • smulAngleZeroMean le_rfl hs_nu b w_zm = 0 := by
    have hproj := congrArg spatialZeroMeanProj hfull
    rwa [spatialZeroMeanProj_fullBeamTorusOp, hg_zm, smul_zero, sub_zero, map_zero] at hproj
  have hv_sp_eq : omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) v_sp) +
      lam • spatialBiharmSpace v_sp -
      mu • spatialLapSpace (inclusionSpace le_rfl (by linarith) v_sp) +
      ε • w + (ε ^ (2 * p) * α) • mulAngleSpace le_rfl hs_nu b w = 0 := by
    have hsp := congrArg BeamZeroMeanSpace.toBeamSpace hzm_eq
    rw [map_zero, map_add, map_smul] at hsp
    have hconst : (constBeamOp lam mu ε ω v).toBeamSpace =
        omegaDerivSqSpace ω (inclusionSpace le_rfl (by linarith) v_sp) +
          lam • spatialBiharmSpace v_sp -
          mu • spatialLapSpace (inclusionSpace le_rfl (by linarith) v_sp) + ε • w := by
      ext q; simp only [constBeamOp_def lam mu ε ω p, diagBeamOp_eq_sum, add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.comp_apply, BeamZeroMeanSpace.coeff_toBeamSpace,
        BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_smul,
        BeamSpace.coeff_add, BeamSpace.coeff_sub, BeamSpace.coeff_smul, coeff_omegaDerivSqZeroMean,
        coeff_spatialBiharmZeroMean, coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean,
        coeff_inclusionZeroMean, coeff_omegaDerivSqSpace, coeff_spatialBiharmSpace,
        coeff_spatialLapSpace, coeff_inclusionSpace, Complex.ofReal_zero, mul_zero, zero_mul,
        add_zero, v_sp, w, w_zm, v₁]
    have hsmul : (smulAngleZeroMean le_rfl hs_nu b w_zm).toBeamSpace =
        mulAngleSpace le_rfl hs_nu b w := by
      ext ⟨k, j⟩; rw [BeamZeroMeanSpace.coeff_toBeamSpace, coeff_smulAngleZeroMean,
        coeff_mulAngleSpace, show (fun l : Fin ν → ℤ ↦ b.coeff (k - l) * w_zm.coeff (l, j)) =
          (fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, j)) ∘ (Equiv.subLeft k) from
          funext fun l ↦ by simp [w]]
      exact (Equiv.subLeft k).tsum_eq fun l : Fin ν → ℤ ↦ b.coeff l * w.coeff (k - l, j)
    rwa [hconst, hsmul] at hsp
  let t1 := omegaDerivSqSpace ω (inclusionSpace (s' := s + 2) le_rfl (by linarith) v_sp)
  let t2 := lam • spatialBiharmSpace v_sp
  let t3 := mu • spatialLapSpace (inclusionSpace (s' := s + 2) le_rfl (by linarith) v_sp)
  let t4 := ε • w; let t5 := (ε ^ (2 * p) * α) • mulAngleSpace le_rfl hs_nu b w
  have hi : ∀ a : BeamSpace ν d 0 s,
      Integrable fun q : TwoPiTorus ν × TwoPiTorus d ↦ evalSpace a q * evalSpace w q :=
    fun a ↦ integrable_evalSpace_mul hs a w
  have hint_eq : (∫ q, evalSpace t1 q * evalSpace w q) + (∫ q, evalSpace t2 q * evalSpace w q) -
      (∫ q, evalSpace t3 q * evalSpace w q) + (∫ q, evalSpace t4 q * evalSpace w q) +
      (∫ q, evalSpace t5 q * evalSpace w q) = 0 := by
    have hpt : (∫ q : TwoPiTorus ν × TwoPiTorus d,
        evalSpace (t1 + t2 - t3 + t4 + t5) q * evalSpace w q) = 0 := by
      have hev : t1 + t2 - t3 + t4 + t5 = 0 := hv_sp_eq; simp [hev, evalSpace_def]
    simp_rw [fun q ↦ show evalSpace (t1 + t2 - t3 + t4 + t5) q * evalSpace w q =
        evalSpace t1 q * evalSpace w q + evalSpace t2 q * evalSpace w q -
          evalSpace t3 q * evalSpace w q + evalSpace t4 q * evalSpace w q +
          evalSpace t5 q * evalSpace w q by
        rw [evalSpace_add (Or.inl ⟨le_rfl, hs⟩), evalSpace_add (Or.inl ⟨le_rfl, hs⟩),
          evalSpace_sub (Or.inl ⟨le_rfl, hs⟩), evalSpace_add (Or.inl ⟨le_rfl, hs⟩)]; ring] at hpt
    have hi12 : Integrable fun q ↦
        evalSpace t1 q * evalSpace w q + evalSpace t2 q * evalSpace w q := (hi t1).add (hi t2)
    have hi123 : Integrable fun q ↦ evalSpace t1 q * evalSpace w q +
        evalSpace t2 q * evalSpace w q - evalSpace t3 q * evalSpace w q := hi12.sub (hi t3)
    have hi1234 : Integrable fun q ↦ evalSpace t1 q * evalSpace w q +
        evalSpace t2 q * evalSpace w q - evalSpace t3 q * evalSpace w q +
        evalSpace t4 q * evalSpace w q := hi123.add (hi t4)
    rwa [integral_add hi1234 (hi t5), integral_add hi123 (hi t4), integral_sub hi12 (hi t3),
      integral_add (hi t1) (hi t2)] at hpt
  have hw_eq : w = omegaDerivSpace (s := s) ω
      (inclusionSpace (s' := s + 1) le_rfl (by linarith) v_sp) := by ext q; simp [w, w_zm, v₁, v_sp]
  have hw1 : w = omegaDerivSpace (s := s) ω (inclusionSpace (s' := s + 1) le_rfl (by linarith)
      (inclusionSpace (s' := s + 2) le_rfl (by linarith) v_sp)) := by ext q; simp [hw_eq]
  have hz_smul : ∀ (c : ℝ) (a : BeamSpace ν d 0 s), (∫ q, evalSpace (c • a) q * evalSpace w q) =
      c * ∫ q, evalSpace a q * evalSpace w q :=
    fun c a ↦ by simp_rw [evalSpace_smul, mul_assoc]; exact integral_const_mul _ _
  have hz1 : (∫ q, evalSpace t1 q * evalSpace w q) = 0 := by
    dsimp only [t1]; rw [hw1]; exact integral_omegaDerivSqSpace_mul_omegaDerivSpace hs ω _
  have hz2 : (∫ q, evalSpace t2 q * evalSpace w q) = 0 := by
    rw [hz_smul, hw_eq, integral_spatialBiharmSpace_mul_omegaDerivSpace hs ω v_sp, mul_zero]
  have hz3 : (∫ q, evalSpace t3 q * evalSpace w q) = 0 := by
    rw [hz_smul, hw1, integral_spatialLapSpace_mul_omegaDerivSpace hs ω _, mul_zero]
  have hz4 : (∫ q, evalSpace t4 q * evalSpace w q) = ε * ∫ q, (evalSpace w q) ^ 2 := by
    rw [hz_smul]; simp_rw [sq]
  have hz5 : 0 ≤ ∫ q, evalSpace t5 q * evalSpace w q := by
    rw [hz_smul]; exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) hα.le)
      (integral_mulAngleSpace_self_nonneg hs hs_nu b
        (fun φ ↦ evalAngle_energyAngleFull_nonneg hs hs_nu hlam.le ω u₂ φ) w)
  rw [hz1, hz2, hz3, hz4, zero_add, sub_zero, zero_add] at hint_eq
  have hint_sq_zero : (∫ q : TwoPiTorus ν × TwoPiTorus d, (evalSpace w q) ^ 2) = 0 := by
    nlinarith [(integral_nonneg fun _ ↦ sq_nonneg _ :
      0 ≤ ∫ q : TwoPiTorus ν × TwoPiTorus d, evalSpace w q ^ 2)]
  rw [integral_sq_evalSpace hs w] at hint_sq_zero
  have hpi_pos : 0 < (2 * Real.pi) ^ (ν + d) := pow_pos Real.two_pi_pos (ν + d)
  have htsum_zero : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ), ‖w_zm.coeff q‖ ^ 2) = 0 := by
    have hz : (∑' q : (Fin ν → ℤ) × (Fin d → ℤ), ‖w.coeff q‖ ^ 2) = 0 := by nlinarith
    simpa only [w, BeamZeroMeanSpace.coeff_toBeamSpace] using hz
  have hw_zero : w_zm = 0 := by
    ext q; rw [BeamZeroMeanSpace.coeff_zero]
    have hq_le : ‖w_zm.coeff q‖ ^ 2 ≤ ∑' r, ‖w_zm.coeff r‖ ^ 2 := (summable_coeff_norm_sq_zeroMean
      ((by positivity : (0 : ℝ) ≤ (ν : ℝ) / 2).trans hs_nu.le) w_zm).le_tsum q
      fun _ _ ↦ sq_nonneg _
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖w_zm.coeff q‖]))
  have hbi_eq : lam • spatialBiharmZeroMean v - mu • spatialLapZeroMean v₂ = 0 := by
    have hω2_zero : omegaDerivSqZeroMean ω v₂ = 0 := by
      ext q
      have h1 := congrArg (fun z : BeamZeroMeanSpace ν d 0 s ↦ z.coeff q) hw_zero
      simp only [w_zm, v₁, coeff_omegaDerivZeroMean, coeff_inclusionZeroMean,
        BeamZeroMeanSpace.coeff_zero, mul_eq_zero, Complex.I_ne_zero, false_or,
        Complex.ofReal_eq_zero] at h1
      rw [coeff_omegaDerivSqZeroMean, BeamZeroMeanSpace.coeff_zero, coeff_inclusionZeroMean]
      rcases h1 with hfp | hv0
      · simp [hfp]
      · simp [hv0]
    rw [constBeamOp_def lam mu ε ω p, diagBeamOp_eq_sum] at hzm_eq
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hzm_eq
    change omegaDerivSqZeroMean ω v₂ + lam • spatialBiharmZeroMean v -
        mu • spatialLapZeroMean v₂ + ε • w_zm + (ε ^ (2 * p) * 0) • w_zm +
        (ε ^ (2 * p) * α) • smulAngleZeroMean le_rfl hs_nu b w_zm = 0 at hzm_eq
    rwa [hω2_zero, hw_zero, zero_add, smul_zero, smul_zero, add_zero, add_zero,
      show smulAngleZeroMean le_rfl hs_nu b (0 : BeamZeroMeanSpace ν d 0 s) = 0 by ext q; simp,
      smul_zero, add_zero] at hzm_eq
  ext ⟨k, j⟩; rw [BeamZeroMeanSpace.coeff_zero]
  by_cases hj : j = 0
  · subst hj; exact v.zero_spatial_mean k
  · have hc := congrArg (fun z : BeamZeroMeanSpace ν d 0 s ↦ z.coeff (k, j)) hbi_eq
    rw [BeamZeroMeanSpace.coeff_sub, BeamZeroMeanSpace.coeff_smul, BeamZeroMeanSpace.coeff_smul,
      coeff_spatialBiharmZeroMean, coeff_spatialLapZeroMean, coeff_inclusionZeroMean,
      BeamZeroMeanSpace.coeff_zero] at hc
    dsimp only at hc
    have hfac : (((lam * spatialFreqSq j ^ 2 + mu * spatialFreqSq j : ℝ) : ℂ)) * v.coeff (k, j) =
        0 := by push_cast at hc ⊢; linear_combination hc
    have hj_pos : 0 < spatialFreqSq j :=
      lt_of_lt_of_le zero_lt_one (one_le_spatialFreqSq_of_ne_zero hj)
    exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-! ### Part 3 — Exact linear angle solution $w_1$ and its cubic mean -/

/-- Exact Fourier amplitude of $(\omega \cdot \nabla_\varphi) w_1 + \varepsilon w_1 =
\varepsilon^{2-p} (\sin\varphi_0 + \sin 2\varphi_0)$ at mode $n e_0$. -/
noncomputable def linearModeCoeff (ε p ω₀ : ℝ) (n : ℤ) : ℂ :=
  ((ε ^ (2 - p) : ℝ) : ℂ) * (-(Complex.I / 2)) /
    ((ε : ℂ) + Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ))

lemma linearModeCoeff_def (ε p ω₀ : ℝ) (n : ℤ) :
    linearModeCoeff ε p ω₀ n = ((ε ^ (2 - p) : ℝ) : ℂ) * (-(Complex.I / 2)) /
      ((ε : ℂ) + Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ)) := by rfl

private lemma linearModeCoeff_denom_ne_zero {ε : ℝ} (hε : 0 < ε) (ω₀ : ℝ) (n : ℤ) :
    (ε : ℂ) + Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ) ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith

private lemma linearModeCoeff_eq_real_denom {ε : ℝ} (hε : 0 < ε) (p ω₀ : ℝ) (n : ℤ) :
    linearModeCoeff ε p ω₀ n =
      ((ε ^ (2 - p) : ℝ) : ℂ) * (((-((n : ℝ) * ω₀) : ℝ) : ℂ) - Complex.I * (ε : ℂ)) /
        ((2 * ((n : ℝ) ^ 2 * ω₀ ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  rw [linearModeCoeff_def, div_eq_div_iff (linearModeCoeff_denom_ne_zero hε ω₀ n)
    (Complex.ofReal_ne_zero.mpr (by positivity))]; push_cast
  linear_combination ((ε ^ (2 - p) : ℝ) : ℂ) * (n : ℂ) * (ω₀ : ℂ) * (ε : ℂ) * Complex.I_sq

private lemma norm_linearModeCoeff_le {ε : ℝ} (hε : 0 < ε) (p : ℝ) {ω₀ : ℝ} (hω0 : ω₀ ≠ 0)
    {n : ℤ} (hn : n ≠ 0) :
    ‖linearModeCoeff ε p ω₀ n‖ ≤ ε ^ (2 - p) / (2 * |(n : ℝ)| * |ω₀|) := by
  have hden : |(n : ℝ)| * |ω₀| ≤ ‖(ε : ℂ) + Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ)‖ :=
    (show |(n : ℝ)| * |ω₀| = |((ε : ℂ) + Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ)).im| by
      rw [← abs_mul]; simp).trans_le (Complex.abs_im_le_norm _)
  have hε_nn : 0 ≤ ε ^ (2 - p) := Real.rpow_nonneg hε.le _
  have hpos : 0 < |(n : ℝ)| * |ω₀| := mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn))
    (abs_pos.mpr hω0)
  rw [linearModeCoeff_def, norm_div, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg hε_nn,
    show ε ^ (2 - p) * (1 / 2) = ε ^ (2 - p) / 2 by ring, div_div, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm (ε ^ (2 - p)), mul_comm (ε ^ (2 - p))]
  exact (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hden zero_le_two)) hε_nn).trans_eq
    (by ring_nf)

/-- Exact solution $w_1 \in H^{0, s}_\varphi$ to $(\omega \cdot \nabla_\varphi) w_1 +
\varepsilon w_1 = \varepsilon^{2-p} (\sin\varphi_0 + \sin 2\varphi_0)$. -/
noncomputable def linearAngleSol (ν : ℕ) (hν : 1 ≤ ν) (s ε p ω₀ : ℝ) :
    BeamAngleSpace ν 0 s :=
  basisTwoModeAngle hν 1 (by decide) (linearModeCoeff ε p ω₀ 1) +
    basisTwoModeAngle hν 2 (by decide) (linearModeCoeff ε p ω₀ 2)

lemma linearAngleSol_def (ν : ℕ) (hν : 1 ≤ ν) (s ε p ω₀ : ℝ) :
    linearAngleSol ν hν s ε p ω₀ =
      basisTwoModeAngle hν 1 (by decide) (linearModeCoeff ε p ω₀ 1) +
        basisTwoModeAngle hν 2 (by decide) (linearModeCoeff ε p ω₀ 2) := by rfl

private lemma coeff_linearAngleSol_eq (ν : ℕ) (hν : 1 ≤ ν) (s ε p ω₀ : ℝ) (k : Fin ν → ℤ) :
    (linearAngleSol ν hν s ε p ω₀).coeff k =
      if k = basisAngleMode ν hν 1 then linearModeCoeff ε p ω₀ 1
      else if k = basisAngleMode ν hν (-1) then star (linearModeCoeff ε p ω₀ 1)
      else if k = basisAngleMode ν hν 2 then linearModeCoeff ε p ω₀ 2
      else if k = basisAngleMode ν hν (-2) then star (linearModeCoeff ε p ω₀ 2) else 0 := by
  have hne : ∀ a b : ℤ, a ≠ b → basisAngleMode ν hν a ≠ basisAngleMode ν hν b :=
    fun _ _ hab h ↦ hab (basisAngleMode_inj.mp h)
  rw [linearAngleSol_def, BeamAngleSpace.coeff_add, coeff_basisTwoModeAngle,
    coeff_basisTwoModeAngle]
  split_ifs <;> simp_all [hne 1 2 (by decide), hne 1 (-2) (by decide),
    hne (-1) 2 (by decide), hne (-1) (-2) (by decide)]

private lemma linearAngleSol_ode {ν : ℕ} (hν : 1 ≤ ν) {s ε p : ℝ} (hε : 0 < ε)
    (ω : EuclideanSpace ℝ (Fin ν)) :
    omegaDerivAngle ω (linearAngleSol ν hν (s + 1) ε p (ω.ofLp ⟨0, hν⟩)) +
        ε • linearAngleSol ν hν s ε p (ω.ofLp ⟨0, hν⟩) =
      (ε ^ (2 - p)) • counterexampleAngleForcing ν hν 0 s := by
  set ω₀ := ω.ofLp ⟨0, hν⟩
  have hterm : ∀ (n : ℤ) (hn : n ≠ 0),
      omegaDerivAngle (ρ := 0) (s := s) ω
          (basisTwoModeAngle hν (r := s + 1) n hn (linearModeCoeff ε p ω₀ n)) +
        ε • basisTwoModeAngle hν (r := s) n hn (linearModeCoeff ε p ω₀ n) =
      (ε ^ (2 - p)) • basisTwoModeAngle hν (r := s) n hn (-(Complex.I / 2)) := fun n hn ↦ by
    have hne : basisAngleMode ν hν (-n) ≠ basisAngleMode ν hν n := by simp; omega
    rw [omegaDerivAngle_basisTwoModeAngle, smul_basisTwoModeAngle, smul_basisTwoModeAngle]
    ext k; rw [BeamAngleSpace.coeff_add, coeff_basisTwoModeAngle, coeff_basisTwoModeAngle]
    have hfac : Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ) * linearModeCoeff ε p ω₀ n +
        (ε : ℂ) * linearModeCoeff ε p ω₀ n = ((ε ^ (2 - p) : ℝ) : ℂ) * -(Complex.I / 2) := by
      rw [show Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ) * linearModeCoeff ε p ω₀ n +
          (ε : ℂ) * linearModeCoeff ε p ω₀ n = ((ε : ℂ) +
          Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ)) * linearModeCoeff ε p ω₀ n by ring,
        linearModeCoeff_def, mul_div_cancel₀ _ (linearModeCoeff_denom_ne_zero hε ω₀ n)]
    by_cases hk1 : k = basisAngleMode ν hν n
    · subst hk1; simp only [coeff_basisTwoModeAngle, ↓reduceIte]; exact hfac
    · by_cases hk2 : k = basisAngleMode ν hν (-n)
      · subst hk2; simp only [coeff_basisTwoModeAngle, hne, ↓reduceIte]; rw [← star_add, hfac]
      · simp [hk1, hk2]
  rw [linearAngleSol_def, linearAngleSol_def, map_add, smul_add, counterexampleAngleForcing_def,
    smul_add, add_add_add_comm, hterm 1 (by decide), hterm 2 (by decide)]

private lemma abs_evalAngle_linearAngleSol_le {ν : ℕ} (hν : 1 ≤ ν) {s ε p ω₀ : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hε : 0 < ε) (hω0 : ω₀ ≠ 0) (φ : TwoPiTorus ν) :
    |evalAngle (linearAngleSol ν hν s ε p ω₀) φ| ≤ (3 / (2 * |ω₀|)) * ε ^ (2 - p) := by
  rw [linearAngleSol_def, evalAngle_add (Or.inl ⟨le_rfl, hs_nu⟩)]
  have hω_pos : 0 < |ω₀| := abs_pos.mpr hω0
  have h1 : |evalAngle (basisTwoModeAngle hν (r := s) 1 (by decide)
      (linearModeCoeff ε p ω₀ 1)) φ| ≤ ε ^ (2 - p) / |ω₀| :=
    (abs_evalAngle_basisTwoModeAngle_le hν (r := s) 1 (by decide) _ φ).trans
      ((mul_le_mul_of_nonneg_left (norm_linearModeCoeff_le hε p hω0 (by decide : (1 : ℤ) ≠ 0))
        zero_le_two).trans_eq (by norm_num; field_simp [hω_pos.ne']))
  have h2 : |evalAngle (basisTwoModeAngle hν (r := s) 2 (by decide)
      (linearModeCoeff ε p ω₀ 2)) φ| ≤ ε ^ (2 - p) / (2 * |ω₀|) :=
    (abs_evalAngle_basisTwoModeAngle_le hν (r := s) 2 (by decide) _ φ).trans
      ((mul_le_mul_of_nonneg_left (norm_linearModeCoeff_le hε p hω0 (by decide : (2 : ℤ) ≠ 0))
        zero_le_two).trans_eq (by norm_num; field_simp [hω_pos.ne']; norm_num))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by field_simp [hω_pos.ne']; ring))

private lemma coeff_linearAngleSol_cube_zero_complex {ν : ℕ} (hν : 1 ≤ ν) {s ε p ω₀ : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) :
    (mulAngle le_rfl hs_nu
        (mulAngle le_rfl hs_nu (linearAngleSol ν hν s ε p ω₀) (linearAngleSol ν hν s ε p ω₀))
        (linearAngleSol ν hν s ε p ω₀)).coeff 0 =
      3 * linearModeCoeff ε p ω₀ 1 ^ 2 * star (linearModeCoeff ε p ω₀ 2) +
        3 * star (linearModeCoeff ε p ω₀ 1) ^ 2 * linearModeCoeff ε p ω₀ 2 := by
  classical
  let w := linearAngleSol ν hν s ε p ω₀; let S₀ : Finset ℤ := {1, -1, 2, -2}
  change (mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu w w) w).coeff 0 = _
  have hw_mode : ∀ q : ℤ, w.coeff (basisAngleMode ν hν q) =
      if q = 1 then linearModeCoeff ε p ω₀ 1
      else if q = -1 then star (linearModeCoeff ε p ω₀ 1)
      else if q = 2 then linearModeCoeff ε p ω₀ 2
      else if q = -2 then star (linearModeCoeff ε p ω₀ 2) else 0 := fun q ↦ by
    change (linearAngleSol ν hν s ε p ω₀).coeff _ = _; rw [coeff_linearAngleSol_eq]
    simp only [basisAngleMode_inj]
  have hcz0 : w.coeff 0 = 0 := by
    have h := hw_mode 0; rw [basisAngleMode_zero] at h; norm_num at h; exact h
  have hw_supp : ∀ k ∉ S₀.image (basisAngleMode ν hν), w.coeff k = 0 := fun k hk ↦ by
    have hm : ∀ n ∈ S₀, k ≠ basisAngleMode ν hν n := fun n hn h ↦
      hk (Finset.mem_image.mpr ⟨n, hn, h.symm⟩)
    change (linearAngleSol ν hν s ε p ω₀).coeff k = 0; rw [coeff_linearAngleSol_eq]
    simp [hm 1 (by simp [S₀]), hm (-1) (by simp [S₀]), hm 2 (by simp [S₀]),
      hm (-2) (by simp [S₀])]
  have hinj : Set.InjOn (basisAngleMode ν hν) (S₀ : Set ℤ) :=
    fun _ _ _ _ h ↦ basisAngleMode_inj.mp h
  have hsum_w : ∀ f : (Fin ν → ℤ) → ℂ, (∑' l, f l * w.coeff l) =
      ∑ n ∈ S₀, f (basisAngleMode ν hν n) * w.coeff (basisAngleMode ν hν n) := fun f ↦ by
    rw [tsum_eq_sum fun l hl ↦ by rw [hw_supp l hl, mul_zero], Finset.sum_image hinj]
  rw [coeff_mulAngle, hsum_w]
  have hinner : ∀ m : ℤ, (mulAngle le_rfl hs_nu w w).coeff (0 - basisAngleMode ν hν m) =
      ∑ n ∈ S₀, w.coeff (basisAngleMode ν hν (-m - n)) * w.coeff (basisAngleMode ν hν n) := by
    intro m; rw [coeff_mulAngle, hsum_w]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [zero_sub, basisAngleMode_neg, basisAngleMode_sub]
  simp_rw [hinner, S₀, Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 2, -2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({2, -2} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({-2} : Finset ℤ)), Finset.sum_singleton]
  norm_num; simp only [hw_mode, hcz0, Complex.star_def]; norm_num; ring

/-- Exact cubic Fourier mean of the linear solution $w_1$:
$(w_1^3)_0 = -\frac{3\omega_0^3}{2(\omega_0^2 + \varepsilon^2)^2(4\omega_0^2 + \varepsilon^2)}
\varepsilon^{6 - 3p}$. -/
theorem coeff_linearAngleSol_cube_zero {ν : ℕ} (hν : 1 ≤ ν) {s ε p ω₀ : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hε : 0 < ε) :
    ((mulAngle le_rfl hs_nu
        (mulAngle le_rfl hs_nu (linearAngleSol ν hν s ε p ω₀) (linearAngleSol ν hν s ε p ω₀))
        (linearAngleSol ν hν s ε p ω₀)).coeff 0).re =
      -(3 * ω₀ ^ 3) / (2 * (ω₀ ^ 2 + ε ^ 2) ^ 2 * (4 * ω₀ ^ 2 + ε ^ 2)) * ε ^ (6 - 3 * p) := by
  rw [coeff_linearAngleSol_cube_zero_complex hν hs_nu]
  set z₁ := linearModeCoeff ε p ω₀ 1; set z₂ := linearModeCoeff ε p ω₀ 2
  rw [Complex.add_re, show 3 * star z₁ ^ 2 * z₂ = star (3 * z₁ ^ 2 * star z₂) by
    simp [star_mul', star_pow], Complex.star_def, Complex.conj_re]
  let d₁ := 2 * (ω₀ ^ 2 + ε ^ 2); let d₂ := 2 * (4 * ω₀ ^ 2 + ε ^ 2)
  have hz1_eq : z₁ =
      ((ε ^ (2 - p) : ℝ) : ℂ) * ((-ω₀ : ℂ) - Complex.I * (ε : ℂ)) / (d₁ : ℂ) := by
    simpa [z₁, d₁] using linearModeCoeff_eq_real_denom hε p ω₀ 1
  have hz2_eq : z₂ =
      ((ε ^ (2 - p) : ℝ) : ℂ) * ((-2 * ω₀ : ℂ) - Complex.I * (ε : ℂ)) / (d₂ : ℂ) := by
    have h := linearModeCoeff_eq_real_denom hε p ω₀ 2; convert h using 3 <;> push_cast <;> ring
  have hstar_z2 : star z₂ =
      ((ε ^ (2 - p) : ℝ) : ℂ) * ((-2 * ω₀ : ℂ) + Complex.I * (ε : ℂ)) / (d₂ : ℂ) := by
    rw [hz2_eq]; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hz_prod : 3 * z₁ ^ 2 * star z₂ =
      ((((3 * (ε ^ (2 - p)) ^ 3) / (d₁ ^ 2 * d₂) : ℝ) : ℂ)) *
        (((-ω₀ : ℂ) - Complex.I * (ε : ℂ)) ^ 2 * ((-2 * ω₀ : ℂ) + Complex.I * (ε : ℂ))) := by
    rw [hz1_eq, hstar_z2, div_pow, mul_div_mul_comm]; push_cast; ring
  have hre_num : ((((-ω₀ : ℂ) - Complex.I * (ε : ℂ)) ^ 2 *
      ((-2 * ω₀ : ℂ) + Complex.I * (ε : ℂ)))).re = -(2 * ω₀ ^ 3) := by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hrp : (ε ^ (2 - p)) ^ 3 = ε ^ (6 - 3 * p) := by
    rw [← Real.rpow_natCast (ε ^ (2 - p)) 3, ← Real.rpow_mul hε.le]; congr 1; ring
  rw [show 3 * z₁ ^ 2 * (starRingEnd ℂ) z₂ = 3 * z₁ ^ 2 * star z₂ from rfl,
    hz_prod, Complex.re_ofReal_mul, hre_num, hrp]
  dsimp only [d₁, d₂]
  have hd₁_ne : 2 * (ω₀ ^ 2 + ε ^ 2) ≠ 0 := by positivity
  have hd₂_ne : 2 * (4 * ω₀ ^ 2 + ε ^ 2) ≠ 0 := by positivity
  field_simp; ring

/-! ### Part 4 — Energy residual estimate and contradiction threshold -/

private lemma integrable_torus_of_cont {ν : ℕ} {f : TwoPiTorus ν → ℝ} (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_torus_pow {ν : ℕ} {f : TwoPiTorus ν → ℝ} (hf : Continuous f) (n : ℕ) :
    Integrable fun φ : TwoPiTorus ν ↦ f φ ^ n :=
  integrable_torus_of_cont ((continuous_pow n).comp hf)

private lemma sq_integral_mul_le_integral_sq_mul_integral_sq {ν : ℕ}
    {f g : TwoPiTorus ν → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ φ : TwoPiTorus ν, f φ * g φ) ^ 2 ≤
      (∫ φ : TwoPiTorus ν, f φ ^ 2) * (∫ φ : TwoPiTorus ν, g φ ^ 2) := by
  have hfg : Integrable fun φ ↦ f φ * g φ := integrable_torus_of_cont (hf.mul hg)
  have hf2 := integrable_torus_pow hf 2; have hg2 := integrable_torus_pow hg 2
  set A := ∫ φ : TwoPiTorus ν, f φ ^ 2; set B := ∫ φ : TwoPiTorus ν, g φ ^ 2
  set C := ∫ φ : TwoPiTorus ν, f φ * g φ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ φ : TwoPiTorus ν, (t * f φ - g φ) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hi_sub : Integrable fun φ : TwoPiTorus ν ↦ t ^ 2 * f φ ^ 2 - 2 * t * (f φ * g φ) :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rwa [show (fun φ : TwoPiTorus ν ↦ (t * f φ - g φ) ^ 2) =
        fun φ ↦ t ^ 2 * f φ ^ 2 - 2 * t * (f φ * g φ) + g φ ^ 2 from funext fun _ ↦ by ring,
      integral_add hi_sub hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hC_ne; have hq := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub,
        show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hC_ne]] at hq; linarith
    rw [hC0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
    have hq := mul_nonneg hA_pos.le (hquad (C / A))
    rw [show A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 by
      field_simp [hA_pos.ne']; ring] at hq
    linarith

private lemma integral_abs_le_sqrt_vol_mul_sqrt_sq {ν : ℕ} {f : TwoPiTorus ν → ℝ}
    (hf : Continuous f) :
    (∫ φ : TwoPiTorus ν, |f φ|) ≤
      Real.sqrt ((2 * Real.pi) ^ ν) * Real.sqrt (∫ φ : TwoPiTorus ν, f φ ^ 2) := by
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (g := fun _ ↦ (1 : ℝ))
    hf.abs continuous_const
  simp only [mul_one, one_pow, sq_abs, integral_const_twoPiTorus, smul_eq_mul] at hcs
  refine (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (pow_nonneg Real.two_pi_pos.le ν),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hcs.trans_eq (mul_comm _ _)

private lemma integral_abs_cube_le_sqrt_sq_mul_sqrt_pow_four {ν : ℕ} {f : TwoPiTorus ν → ℝ}
    (hf : Continuous f) :
    (∫ φ : TwoPiTorus ν, |f φ| ^ 3) ≤
      Real.sqrt (∫ φ : TwoPiTorus ν, f φ ^ 2) * Real.sqrt (∫ φ : TwoPiTorus ν, f φ ^ 4) := by
  have hf2 : Continuous fun φ : TwoPiTorus ν ↦ f φ ^ 2 := (continuous_pow 2).comp hf
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf.abs hf2
  rw [show (fun φ : TwoPiTorus ν ↦ |f φ| * f φ ^ 2) = fun φ ↦ |f φ| ^ 3 from
        funext fun φ ↦ by rw [← sq_abs (f φ)]; ring,
      show (fun φ : TwoPiTorus ν ↦ |f φ| ^ 2) = fun φ ↦ f φ ^ 2 from funext fun φ ↦ sq_abs _,
      show (fun φ : TwoPiTorus ν ↦ (f φ ^ 2) ^ 2) = fun φ ↦ f φ ^ 4 from
        funext fun φ ↦ by ring] at hcs
  refine (sq_le_sq₀ (integral_nonneg fun _ ↦ by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
  exact hcs

private noncomputable def lowerMeanCoeff (ω₀ : ℝ) : ℝ :=
  3 * |ω₀| ^ 3 / (2 * (ω₀ ^ 2 + 1) ^ 2 * (4 * ω₀ ^ 2 + 1))

private noncomputable def c1ErrConst (d : ℕ) (α ω₀ : ℝ) : ℝ :=
    27 * α * (2 * Real.pi) ^ d / (8 * |ω₀| ^ 3)
private noncomputable def c2ErrConst (d : ℕ) (α ω₀ : ℝ) : ℝ :=
    27 * c1ErrConst d α ω₀ / (2 * |ω₀| ^ 3)
private noncomputable def upperErrCoeff (d : ℕ) (α ω₀ : ℝ) : ℝ :=
  27 * c1ErrConst d α ω₀ / (4 * ω₀ ^ 2) +
    9 * c1ErrConst d α ω₀ ^ 2 / (2 * |ω₀|) + c1ErrConst d α ω₀ * (c2ErrConst d α ω₀ + 1)

private lemma lowerMeanCoeff_pos {ω₀ : ℝ} (hω0 : ω₀ ≠ 0) : 0 < lowerMeanCoeff ω₀ := by
  have := abs_pos.mpr hω0; dsimp only [lowerMeanCoeff]; positivity

private lemma c1ErrConst_pos (d : ℕ) {α ω₀ : ℝ} (hα : 0 < α) (hω0 : ω₀ ≠ 0) :
    0 < c1ErrConst d α ω₀ := by
  have := abs_pos.mpr hω0; have := Real.two_pi_pos; dsimp only [c1ErrConst]; positivity

private lemma upperErrCoeff_pos (d : ℕ) {α ω₀ : ℝ} (hα : 0 < α) (hω0 : ω₀ ≠ 0) :
    0 < upperErrCoeff d α ω₀ := by
  have := abs_pos.mpr hω0; have := c1ErrConst_pos d hα hω0
  dsimp only [upperErrCoeff, c2ErrConst]; positivity

/-- Explicit positive smallness threshold $\delta_0(d, \alpha, |\omega_0|) > 0$ below which
`counterexampleForcing` admits no quasi-periodic response solution. -/
noncomputable def counterexampleDeltaThreshold (d : ℕ) (α ω₀ : ℝ) : ℝ :=
  min 1 (lowerMeanCoeff ω₀ / (2 * upperErrCoeff d α ω₀))

private lemma counterexampleDeltaThreshold_def (d : ℕ) (α ω₀ : ℝ) :
    counterexampleDeltaThreshold d α ω₀ =
      min 1 (lowerMeanCoeff ω₀ / (2 * upperErrCoeff d α ω₀)) := by rfl

theorem counterexampleDeltaThreshold_pos (d : ℕ) {α ω₀ : ℝ} (hα : 0 < α) (hω0 : ω₀ ≠ 0) :
    0 < counterexampleDeltaThreshold d α ω₀ := by
  rw [counterexampleDeltaThreshold_def]
  exact lt_min zero_lt_one (div_pos (lowerMeanCoeff_pos hω0)
    (mul_pos two_pos (upperErrCoeff_pos d hα hω0)))

private lemma angle_cubic_energy_ineq {ν d : ℕ} (hν : 1 ≤ ν) {s α p ε : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hα : 0 < α) (hε : 0 < ε)
    (ω : EuclideanSpace ℝ (Fin ν)) (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    {w₁ : BeamAngleSpace ν 0 (s + 1)}
    (hode : omegaDerivAngle ω w₁ + ε • inclusionAngle le_rfl (by linarith) w₁ +
      (ε ^ (2 * p) * α * (2 * Real.pi) ^ d) •
        mulAngle le_rfl hs_nu
          (mulAngle le_rfl hs_nu (inclusionAngle le_rfl (by linarith) w₁)
            (inclusionAngle le_rfl (by linarith) w₁))
          (inclusionAngle le_rfl (by linarith) w₁) =
      (ε ^ (2 - p)) • counterexampleAngleForcing ν hν 0 s) :
    let ω₀ := ω.ofLp ⟨0, hν⟩
    let e : BeamAngleSpace ν 0 s :=
      inclusionAngle le_rfl (by linarith) w₁ - linearAngleSol ν hν s ε p ω₀
    let c_nl : ℝ := ε ^ (2 * p) * α * (2 * Real.pi) ^ d
    let M_inf : ℝ := (3 / (2 * |ω₀|)) * ε ^ (2 - p)
    ε * (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2) +
        (1 / 4 : ℝ) * c_nl * (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 4) ≤
      c_nl * M_inf ^ 3 * (Real.sqrt ((2 * Real.pi) ^ ν) *
        Real.sqrt (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2)) := by
  intro ω₀ e c_nl M_inf
  let w : BeamAngleSpace ν 0 s := inclusionAngle le_rfl (by linarith) w₁
  let w_lin₁ := linearAngleSol ν hν (s + 1) ε p ω₀; let w_lin := linearAngleSol ν hν s ε p ω₀
  let e₁ : BeamAngleSpace ν 0 (s + 1) := w₁ - w_lin₁
  have he_inc : inclusionAngle (s' := s) le_rfl (by linarith) e₁ = e := by
    ext k; simp [e₁, e, w_lin₁, linearAngleSol_def]
  have hc_nl_pos : 0 < c_nl := mul_pos (mul_pos (Real.rpow_pos_of_pos hε _) hα)
    (pow_pos Real.two_pi_pos d)
  have he_ode : omegaDerivAngle ω e₁ + ε • e +
      c_nl • mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu w w) w = 0 := by
    have hlin := linearAngleSol_ode hν hε (p := p) (s := s) ω
    change omegaDerivAngle ω w_lin₁ + ε • w_lin =
      (ε ^ (2 - p)) • counterexampleAngleForcing ν hν 0 s at hlin
    calc omegaDerivAngle ω e₁ + ε • e + c_nl • mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu w w) w
        = (omegaDerivAngle ω w₁ + ε • w +
            c_nl • mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu w w) w) -
          (omegaDerivAngle ω w_lin₁ + ε • w_lin) := by simp only [e₁, e, map_sub, smul_sub]; abel
      _ = 0 := by rw [hode, hlin, sub_self]
  have hce : Continuous (evalAngle e) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hcw : Continuous (evalAngle w) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hcwl : Continuous (evalAngle w_lin) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hi_dw_e : Integrable fun φ ↦ evalAngle (omegaDerivAngle ω e₁) φ * evalAngle e φ :=
    integrable_torus_of_cont ((continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)).mul hce)
  have hi_diff_e : Integrable fun φ ↦
      c_nl * ((evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ) :=
    integrable_torus_of_cont (continuous_const.mul
      ((((continuous_pow 3).comp hcw).sub ((continuous_pow 3).comp hcwl)).mul hce))
  have hi_wl3_e : Integrable fun φ ↦ -(c_nl * evalAngle w_lin φ ^ 3 * evalAngle e φ) :=
    integrable_torus_of_cont ((continuous_const.mul ((continuous_pow 3).comp hcwl)).mul hce).neg
  have hi_sum1 : Integrable fun φ ↦
      evalAngle (omegaDerivAngle ω e₁) φ * evalAngle e φ + ε * evalAngle e φ ^ 2 :=
    hi_dw_e.add ((integrable_torus_pow hce 2).const_mul ε)
  have hint_energy : ε * (∫ φ, evalAngle e φ ^ 2) +
      ∫ φ, c_nl * ((evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ) =
      ∫ φ, -(c_nl * evalAngle w_lin φ ^ 3 * evalAngle e φ) := by
    have hpt : ∀ φ, evalAngle (omegaDerivAngle ω e₁) φ * evalAngle e φ + ε * evalAngle e φ ^ 2 +
        c_nl * ((evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ) =
        -(c_nl * evalAngle w_lin φ ^ 3 * evalAngle e φ) := fun φ ↦ by
      have hp := congrArg (fun a : BeamAngleSpace ν 0 s ↦ evalAngle a φ) he_ode
      rw [evalAngle_add (Or.inl ⟨le_rfl, hs_nu⟩), evalAngle_add (Or.inl ⟨le_rfl, hs_nu⟩),
        evalAngle_smul, evalAngle_smul, evalAngle_mulAngle hs_nu, evalAngle_mulAngle hs_nu,
        show evalAngle (0 : BeamAngleSpace ν 0 s) φ = 0 by simp [evalAngle_def]] at hp
      linear_combination (evalAngle e φ) * hp
    have h := congrArg (fun f : TwoPiTorus ν → ℝ ↦ ∫ φ, f φ) (funext hpt)
    rwa [integral_add hi_sum1 hi_diff_e,
      integral_add hi_dw_e ((integrable_torus_pow hce 2).const_mul ε), integral_const_mul,
      show (∫ φ, evalAngle (omegaDerivAngle ω e₁) φ * evalAngle e φ) = 0 by
        rw [← he_inc]; exact integral_omegaDerivAngle_mul_self hs_nu ω e₁, zero_add] at h
  have hmono_int : (1 / 4 : ℝ) * c_nl * (∫ φ, evalAngle e φ ^ 4) ≤
      ∫ φ, c_nl * ((evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ) := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_torus_pow hce 4).const_mul ((1 / 4 : ℝ) * c_nl))
      hi_diff_e fun φ ↦ ?_
    have hew : evalAngle e φ = evalAngle w φ - evalAngle w_lin φ :=
      evalAngle_sub (Or.inl ⟨le_rfl, hs_nu⟩) w w_lin φ
    have hdiff : (evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ -
        (1 / 4 : ℝ) * evalAngle e φ ^ 4 =
        (3 / 4 : ℝ) * (evalAngle w φ ^ 2 - evalAngle w_lin φ ^ 2) ^ 2 := by rw [hew]; ring
    have hnn : (1 / 4 : ℝ) * evalAngle e φ ^ 4 ≤
        (evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3) * evalAngle e φ := by
      linarith [sq_nonneg (evalAngle w φ ^ 2 - evalAngle w_lin φ ^ 2)]
    exact (mul_le_mul_of_nonneg_left hnn hc_nl_pos.le).trans_eq' (by ring)
  have hrhs_le : (∫ φ, -(c_nl * evalAngle w_lin φ ^ 3 * evalAngle e φ)) ≤
      c_nl * M_inf ^ 3 * ∫ φ, |evalAngle e φ| := by
    rw [← integral_const_mul]
    refine integral_mono hi_wl3_e
      (integrable_torus_of_cont (hce.abs.const_mul (c_nl * M_inf ^ 3))) fun φ ↦ ?_
    have hpow3 : |evalAngle w_lin φ| ^ 3 ≤ M_inf ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_evalAngle_linearAngleSol_le hν hs_nu hε hω0 φ) 3
    have habs_mul := neg_le_abs (evalAngle w_lin φ ^ 3 * evalAngle e φ)
    rw [abs_mul, abs_pow] at habs_mul
    nlinarith [mul_le_mul_of_nonneg_left
      (habs_mul.trans (mul_le_mul_of_nonneg_right hpow3 (abs_nonneg _))) hc_nl_pos.le]
  have hM_inf_pos : 0 < M_inf := by
    have := abs_pos.mpr hω0; have := Real.rpow_pos_of_pos hε (2 - p); positivity
  exact (show ε * (∫ φ, evalAngle e φ ^ 2) + (1 / 4 : ℝ) * c_nl * (∫ φ, evalAngle e φ ^ 4) ≤
      ∫ φ, -(c_nl * evalAngle w_lin φ ^ 3 * evalAngle e φ) by linarith).trans
    (hrhs_le.trans (mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_vol_mul_sqrt_sq hce)
      (mul_nonneg hc_nl_pos.le (pow_nonneg hM_inf_pos.le 3))))

private lemma angle_cubic_error_bounds {ν d : ℕ} {s α p ε ω₀ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hω0 : ω₀ ≠ 0) {e : BeamAngleSpace ν 0 s}
    (hineq : ε * (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2) +
        (1 / 4 : ℝ) * (ε ^ (2 * p) * α * (2 * Real.pi) ^ d) *
          (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 4) ≤
      (ε ^ (2 * p) * α * (2 * Real.pi) ^ d) * ((3 / (2 * |ω₀|)) * ε ^ (2 - p)) ^ 3 *
        (Real.sqrt ((2 * Real.pi) ^ ν) * Real.sqrt (∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2))) :
    let V : ℝ := (2 * Real.pi) ^ ν; let I₂ : ℝ := ∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2
    let I₄ : ℝ := ∫ φ : TwoPiTorus ν, evalAngle e φ ^ 4
    Real.sqrt I₂ ≤ c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V ∧
      I₂ ≤ c1ErrConst d α |ω₀| ^ 2 * (ε ^ (5 - p)) ^ 2 * V ∧
      I₄ ≤ c2ErrConst d α |ω₀| * ε ^ (11 - 4 * p) * V := by
  intro V I₂ I₄
  set c_nl := ε ^ (2 * p) * α * (2 * Real.pi) ^ d; set M_inf := (3 / (2 * |ω₀|)) * ε ^ (2 - p)
  have hc_nl_pos : 0 < c_nl := by have := Real.rpow_pos_of_pos hε (2 * p); positivity
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos ν
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
  have hc1_pos : 0 < c1ErrConst d α |ω₀| := c1ErrConst_pos d hα (abs_ne_zero.mpr hω0)
  have hM3_eq : M_inf ^ 3 = (27 / (8 * |ω₀| ^ 3)) * ε ^ (6 - 3 * p) := by
    dsimp only [M_inf]; rw [mul_pow, ← Real.rpow_natCast (ε ^ (2 - p)) 3, ← Real.rpow_mul hε.le,
      show (2 - p) * ((3 : ℕ) : ℝ) = 6 - 3 * p by push_cast; ring]; ring
  have hcnl_div_eq : (c_nl / ε) * M_inf ^ 3 = c1ErrConst d α |ω₀| * ε ^ (5 - p) := by
    have hr : ε ^ (2 * p) / ε * ε ^ (6 - 3 * p) = ε ^ (5 - p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ε, mul_assoc, ← Real.rpow_add hε,
        ← Real.rpow_add hε]; congr 1; ring
    dsimp only [c_nl, c1ErrConst]; rw [hM3_eq, abs_abs]
    calc (ε ^ (2 * p) * α * (2 * Real.pi) ^ d / ε) * (27 / (8 * |ω₀| ^ 3) * ε ^ (6 - 3 * p)) =
          (27 * α * (2 * Real.pi) ^ d / (8 * |ω₀| ^ 3)) * (ε ^ (2 * p) / ε * ε ^ (6 - 3 * p)) :=
            by ring
      _ = _ := by rw [hr]
  have hsqrt_I₂ : Real.sqrt I₂ ≤ c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V := by
    by_cases hI₂_0 : Real.sqrt I₂ = 0
    · rw [hI₂_0]; positivity
    · have hsq_pos : 0 < Real.sqrt I₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hI₂_0)
      have h1 : ε * (Real.sqrt I₂ * Real.sqrt I₂) ≤ c_nl * M_inf ^ 3 * Real.sqrt V * Real.sqrt I₂ :=
        by rw [Real.mul_self_sqrt hI₂_nn]; nlinarith [mul_nonneg (by positivity :
          0 ≤ (1 / 4 : ℝ) * c_nl) hI₄_nn]
      have h2 : (ε * Real.sqrt I₂) * Real.sqrt I₂ ≤
          (ε * ((c_nl / ε) * M_inf ^ 3 * Real.sqrt V)) * Real.sqrt I₂ := by
        rw [show (ε * Real.sqrt I₂) * Real.sqrt I₂ = ε * (Real.sqrt I₂ * Real.sqrt I₂) by ring,
          show (ε * ((c_nl / ε) * M_inf ^ 3 * Real.sqrt V)) * Real.sqrt I₂ =
            c_nl * M_inf ^ 3 * Real.sqrt V * Real.sqrt I₂ by field_simp [hε.ne']]; exact h1
      exact (le_of_mul_le_mul_left (le_of_mul_le_mul_right h2 hsq_pos) hε).trans_eq
        (by rw [hcnl_div_eq])
  have hI₂_le : I₂ ≤ c1ErrConst d α |ω₀| ^ 2 * (ε ^ (5 - p)) ^ 2 * V := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_I₂ 2
    rwa [Real.sq_sqrt hI₂_nn, mul_pow, mul_pow, Real.sq_sqrt hV_pos.le] at hpow
  have hI₄_le : I₄ ≤ c2ErrConst d α |ω₀| * ε ^ (11 - 4 * p) * V := by
    have h3 : I₄ ≤ 4 * M_inf ^ 3 * Real.sqrt V * Real.sqrt I₂ :=
      le_of_mul_le_mul_left (by nlinarith [mul_nonneg hε.le hI₂_nn]) hc_nl_pos
    have hrp : ε ^ (6 - 3 * p) * ε ^ (5 - p) = ε ^ (11 - 4 * p) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    refine h3.trans ((mul_le_mul_of_nonneg_left hsqrt_I₂ (by positivity)).trans_eq ?_)
    rw [hM3_eq]; dsimp only [c2ErrConst]; rw [abs_abs,
      show 4 * (27 / (8 * |ω₀| ^ 3) * ε ^ (6 - 3 * p)) * Real.sqrt V *
          (c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V) =
        (27 * c1ErrConst d α |ω₀| / (2 * |ω₀| ^ 3)) *
          (ε ^ (6 - 3 * p) * ε ^ (5 - p)) * (Real.sqrt V * Real.sqrt V) by ring,
      hrp, Real.mul_self_sqrt hV_pos.le]
  exact ⟨hsqrt_I₂, hI₂_le, hI₄_le⟩

private lemma real_cube_sub_abs_le {a b M : ℝ} (hb : |b| ≤ M) :
    |a ^ 3 - b ^ 3| ≤ 3 * M ^ 2 * |a - b| + 3 * M * (a - b) ^ 2 + |a - b| ^ 3 := by
  have hm1 : |3 * b ^ 2 * (a - b)| ≤ 3 * M ^ 2 * |a - b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hb 2) zero_le_three) (abs_nonneg _)
  have hm2 : |3 * b * (a - b) ^ 2| ≤ 3 * M * (a - b) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_three) (sq_nonneg _)
  rw [show a ^ 3 - b ^ 3 = 3 * b ^ 2 * (a - b) + 3 * b * (a - b) ^ 2 + (a - b) ^ 3 by ring,
    ← abs_pow (a - b) 3]
  linarith [abs_add_le (3 * b ^ 2 * (a - b) + 3 * b * (a - b) ^ 2) ((a - b) ^ 3),
    abs_add_le (3 * b ^ 2 * (a - b)) (3 * b * (a - b) ^ 2)]

private lemma angle_cubic_diff_bound {ν d : ℕ} {s α p ε ω₀ : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε ≤ 1) (hω0 : ω₀ ≠ 0)
    (w w_lin : BeamAngleSpace ν 0 s)
    (hsqrt_I₂ : Real.sqrt (∫ φ : TwoPiTorus ν, evalAngle (w - w_lin) φ ^ 2) ≤
      c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt ((2 * Real.pi) ^ ν))
    (hI₂_le : (∫ φ : TwoPiTorus ν, evalAngle (w - w_lin) φ ^ 2) ≤
      c1ErrConst d α |ω₀| ^ 2 * (ε ^ (5 - p)) ^ 2 * (2 * Real.pi) ^ ν)
    (hI₄_le : (∫ φ : TwoPiTorus ν, evalAngle (w - w_lin) φ ^ 4) ≤
      c2ErrConst d α |ω₀| * ε ^ (11 - 4 * p) * (2 * Real.pi) ^ ν)
    (hwl_sup : ∀ φ : TwoPiTorus ν, |evalAngle w_lin φ| ≤ (3 / (2 * |ω₀|)) * ε ^ (2 - p)) :
    |∫ φ : TwoPiTorus ν, evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3| ≤
      upperErrCoeff d α |ω₀| * ε * ε ^ (6 - 3 * p) * (2 * Real.pi) ^ ν := by
  let e := w - w_lin; set V := (2 * Real.pi) ^ ν; set M_inf := (3 / (2 * |ω₀|)) * ε ^ (2 - p)
  set I₂ := ∫ φ : TwoPiTorus ν, evalAngle e φ ^ 2; set I₄ := ∫ φ : TwoPiTorus ν, evalAngle e φ ^ 4
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos ν; have hω_pos : 0 < |ω₀| := abs_pos.mpr hω0
  have hc1_pos : 0 < c1ErrConst d α |ω₀| := c1ErrConst_pos d hα (abs_ne_zero.mpr hω0)
  have hc2_nn : 0 ≤ c2ErrConst d α |ω₀| :=
    div_nonneg (mul_nonneg (by norm_num) hc1_pos.le) (by positivity)
  have hM_nn : 0 ≤ M_inf := by have := Real.rpow_pos_of_pos hε (2 - p); positivity
  have hce : Continuous (evalAngle e) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hcw : Continuous (evalAngle w) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hcwl : Continuous (evalAngle w_lin) := continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)
  have hi_diff : Integrable fun φ ↦ evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3 :=
    (integrable_torus_pow hcw 3).sub (integrable_torus_pow hcwl 3)
  have hi_t1 : Integrable fun φ ↦ 3 * M_inf ^ 2 * |evalAngle e φ| :=
    integrable_torus_of_cont (hce.abs.const_mul _)
  have hi_t2 : Integrable fun φ ↦ 3 * M_inf * evalAngle e φ ^ 2 :=
    (integrable_torus_pow hce 2).const_mul _
  have hi_t3 : Integrable fun φ ↦ |evalAngle e φ| ^ 3 :=
    integrable_torus_of_cont ((continuous_pow 3).comp hce.abs)
  have hi_t12 : Integrable fun φ ↦
      3 * M_inf ^ 2 * |evalAngle e φ| + 3 * M_inf * evalAngle e φ ^ 2 := hi_t1.add hi_t2
  have hi_sum : Integrable fun φ ↦
      3 * M_inf ^ 2 * |evalAngle e φ| + 3 * M_inf * evalAngle e φ ^ 2 + |evalAngle e φ| ^ 3 :=
    hi_t12.add hi_t3
  have hint_le : |∫ φ, evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3| ≤
      3 * M_inf ^ 2 * (∫ φ, |evalAngle e φ|) + 3 * M_inf * I₂ + ∫ φ, |evalAngle e φ| ^ 3 := by
    have hmono : |∫ φ, evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3| ≤ ∫ φ,
        3 * M_inf ^ 2 * |evalAngle e φ| + 3 * M_inf * evalAngle e φ ^ 2 + |evalAngle e φ| ^ 3 :=
      (norm_integral_le_integral_norm _).trans (integral_mono hi_diff.norm hi_sum fun φ ↦ by
        rw [Real.norm_eq_abs, show evalAngle e φ = evalAngle w φ - evalAngle w_lin φ from
          evalAngle_sub (Or.inl ⟨le_rfl, hs_nu⟩) _ _ _]
        exact real_cube_sub_abs_le (hwl_sup φ))
    rwa [integral_add hi_t12 hi_t3, integral_add hi_t1 hi_t2, integral_const_mul,
      integral_const_mul] at hmono
  have ht1_le : 3 * M_inf ^ 2 * (∫ φ, |evalAngle e φ|) ≤
      (27 * c1ErrConst d α |ω₀| / (4 * |ω₀| ^ 2)) * ε * ε ^ (6 - 3 * p) * V := by
    have h1 := mul_le_mul_of_nonneg_left ((integral_abs_le_sqrt_vol_mul_sqrt_sq hce).trans
      (mul_le_mul_of_nonneg_left hsqrt_I₂ (Real.sqrt_nonneg _))) (by positivity : 0 ≤ 3 * M_inf ^ 2)
    have hM2 : M_inf ^ 2 = (9 / (4 * |ω₀| ^ 2)) * ε ^ (4 - 2 * p) := by
      dsimp only [M_inf]; rw [mul_pow, ← Real.rpow_natCast (ε ^ (2 - p)) 2, ← Real.rpow_mul hε.le,
        show (2 - p) * ((2 : ℕ) : ℝ) = 4 - 2 * p by push_cast; ring]; ring
    have hrp : ε ^ (4 - 2 * p) * ε ^ (5 - p) = ε ^ (3 : ℕ) * ε ^ (6 - 3 * p) := by
      rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    have h1eq : 3 * M_inf ^ 2 * (Real.sqrt V * (c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V)) =
        (27 * c1ErrConst d α |ω₀| / (4 * |ω₀| ^ 2)) * (ε ^ (3 : ℕ) * ε ^ (6 - 3 * p)) * V := by
      rw [hM2, ← hrp, show 3 * (9 / (4 * |ω₀| ^ 2) * ε ^ (4 - 2 * p)) *
        (Real.sqrt V * (c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V)) =
        (27 * c1ErrConst d α |ω₀| / (4 * |ω₀| ^ 2)) * (ε ^ (4 - 2 * p) * ε ^ (5 - p)) *
          (Real.sqrt V * Real.sqrt V) by ring, Real.mul_self_sqrt hV_pos.le]
    have hc_nn : 0 ≤ 27 * c1ErrConst d α |ω₀| / (4 * |ω₀| ^ 2) := by positivity
    exact (h1.trans_eq h1eq).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε] : ε ^ (3 : ℕ) ≤ ε)
        (Real.rpow_nonneg hε.le _)) hc_nn) hV_pos.le).trans_eq (by ring))
  have ht2_le : 3 * M_inf * I₂ ≤
      (9 * c1ErrConst d α |ω₀| ^ 2 / (2 * |ω₀|)) * ε * ε ^ (6 - 3 * p) * V := by
    have hrp : ε ^ (2 - p) * (ε ^ (5 - p)) ^ 2 = ε ^ (6 : ℕ) * ε ^ (6 - 3 * p) := by
      rw [← Real.rpow_natCast (ε ^ (5 - p)) 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 6,
        ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    have h2eq : 3 * M_inf * (c1ErrConst d α |ω₀| ^ 2 * (ε ^ (5 - p)) ^ 2 * V) =
        (9 * c1ErrConst d α |ω₀| ^ 2 / (2 * |ω₀|)) * (ε ^ (6 : ℕ) * ε ^ (6 - 3 * p)) * V := by
      dsimp only [M_inf]; rw [← hrp]; ring
    have hc_nn : 0 ≤ 9 * c1ErrConst d α |ω₀| ^ 2 / (2 * |ω₀|) := by positivity
    exact ((mul_le_mul_of_nonneg_left hI₂_le (mul_nonneg zero_le_three hM_nn)).trans_eq h2eq).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hε.le hε1 (by decide)) (Real.rpow_nonneg hε.le _)) hc_nn)
        hV_pos.le).trans_eq (by ring))
  have ht3_le : (∫ φ, |evalAngle e φ| ^ 3) ≤
      c1ErrConst d α |ω₀| * (c2ErrConst d α |ω₀| + 1) * ε * ε ^ (6 - 3 * p) * V := by
    have hsqrt_I₄ : Real.sqrt I₄ ≤
        (c2ErrConst d α |ω₀| + 1) * Real.sqrt (ε ^ (11 - 4 * p)) * Real.sqrt V := by
      have h1 := Real.sqrt_le_sqrt hI₄_le
      rw [Real.sqrt_mul (mul_nonneg hc2_nn (Real.rpow_nonneg hε.le _)), Real.sqrt_mul hc2_nn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith)))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg V))
    have hrp_sqrt : ε ^ (5 - p) * Real.sqrt (ε ^ (11 - 4 * p)) =
        ε ^ ((9 : ℝ) / 2) * ε ^ (6 - 3 * p) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg hε.le _), mul_pow,
        ← Real.rpow_natCast (ε ^ (5 - p)) 2, ← Real.rpow_mul hε.le,
        ← Real.rpow_natCast (ε ^ ((9 : ℝ) / 2)) 2, ← Real.rpow_mul hε.le,
        ← Real.rpow_natCast (ε ^ (6 - 3 * p)) 2, ← Real.rpow_mul hε.le,
        ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    have hε92 : ε ^ ((9 : ℝ) / 2) ≤ ε :=
      (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)).trans_eq (Real.rpow_one ε)
    have hc12_nn : 0 ≤ c1ErrConst d α |ω₀| * (c2ErrConst d α |ω₀| + 1) := by positivity
    refine (integral_abs_cube_le_sqrt_sq_mul_sqrt_pow_four hce).trans
      (((mul_le_mul hsqrt_I₂ hsqrt_I₄ (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hε92 (Real.rpow_nonneg hε.le _)) hc12_nn)
          hV_pos.le).trans_eq (by ring)))
    rw [show (c1ErrConst d α |ω₀| * ε ^ (5 - p) * Real.sqrt V) *
        ((c2ErrConst d α |ω₀| + 1) * Real.sqrt (ε ^ (11 - 4 * p)) * Real.sqrt V) =
        c1ErrConst d α |ω₀| * (c2ErrConst d α |ω₀| + 1) *
        (ε ^ (5 - p) * Real.sqrt (ε ^ (11 - 4 * p))) * (Real.sqrt V * Real.sqrt V) by ring,
      hrp_sqrt, Real.mul_self_sqrt hV_pos.le]
  have hsum_err : (27 * c1ErrConst d α |ω₀| / (4 * |ω₀| ^ 2)) * ε * ε ^ (6 - 3 * p) * V +
      (9 * c1ErrConst d α |ω₀| ^ 2 / (2 * |ω₀|)) * ε * ε ^ (6 - 3 * p) * V +
      c1ErrConst d α |ω₀| * (c2ErrConst d α |ω₀| + 1) * ε * ε ^ (6 - 3 * p) * V =
      upperErrCoeff d α |ω₀| * ε * ε ^ (6 - 3 * p) * V := by
    dsimp only [upperErrCoeff]; rw [sq_abs, abs_abs]; ring
  linarith

private lemma angle_cubic_contradiction {ν d : ℕ} (hν : 1 ≤ ν) {s α p ε : ℝ}
    (hs_nu : (ν : ℝ) / 2 < s) (hα : 0 < α) (hε : 0 < ε)
    (ω : EuclideanSpace ℝ (Fin ν)) (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    (hε_thr : ε ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩|)
    {w₁ : BeamAngleSpace ν 0 (s + 1)}
    (hode : omegaDerivAngle ω w₁ + ε • inclusionAngle le_rfl (by linarith) w₁ +
      (ε ^ (2 * p) * α * (2 * Real.pi) ^ d) •
        mulAngle le_rfl hs_nu
          (mulAngle le_rfl hs_nu (inclusionAngle le_rfl (by linarith) w₁)
            (inclusionAngle le_rfl (by linarith) w₁))
          (inclusionAngle le_rfl (by linarith) w₁) =
      (ε ^ (2 - p)) • counterexampleAngleForcing ν hν 0 s)
    (hw_cube0 : (mulAngle le_rfl hs_nu
      (mulAngle le_rfl hs_nu (inclusionAngle le_rfl (by linarith) w₁)
        (inclusionAngle le_rfl (by linarith) w₁))
      (inclusionAngle le_rfl (by linarith) w₁)).coeff 0 = 0) :
    False := by
  set ω₀ := ω.ofLp ⟨0, hν⟩; have hε1 : ε ≤ 1 := hε_thr.trans (min_le_left _ _)
  have hε_err : ε ≤ lowerMeanCoeff |ω₀| / (2 * upperErrCoeff d α |ω₀|) := by
    rw [counterexampleDeltaThreshold_def] at hε_thr; exact hε_thr.trans (min_le_right _ _)
  let w := inclusionAngle (ρ' := 0) (s' := s) le_rfl (by linarith) w₁
  let w_lin := linearAngleSol ν hν s ε p ω₀
  set V := (2 * Real.pi) ^ ν; have hV_pos : 0 < V := pow_pos Real.two_pi_pos ν
  obtain ⟨hsqrt_I₂, hI₂_le, hI₄_le⟩ :=
    angle_cubic_error_bounds hα hε hω0 (angle_cubic_energy_ineq hν hs_nu hα hε ω hω0 hode)
  have hdiff_bound := angle_cubic_diff_bound hs_nu hα hε hε1 hω0 w w_lin
    hsqrt_I₂ hI₂_le hI₄_le (fun φ ↦ abs_evalAngle_linearAngleSol_le hν hs_nu hε hω0 φ)
  have hev_cube : ∀ a : BeamAngleSpace ν 0 s, (fun φ : TwoPiTorus ν ↦ evalAngle a φ ^ 3) =
      evalAngle (mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu a a) a) := fun a ↦
    funext fun φ ↦ by rw [evalAngle_mulAngle hs_nu, evalAngle_mulAngle hs_nu]; ring
  have hw_int0 : (∫ φ : TwoPiTorus ν, evalAngle w φ ^ 3) = 0 := by
    rw [hev_cube w, integral_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩), hw_cube0,
      Complex.zero_re, mul_zero]
  have hwl_int : |∫ φ : TwoPiTorus ν, evalAngle w_lin φ ^ 3| =
      V * (3 * |ω₀| ^ 3 / (2 * (ω₀ ^ 2 + ε ^ 2) ^ 2 * (4 * ω₀ ^ 2 + ε ^ 2))) * ε ^ (6 - 3 * p) := by
    rw [hev_cube w_lin, integral_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩),
      show w_lin = linearAngleSol ν hν s ε p ω₀ from rfl,
      coeff_linearAngleSol_cube_zero hν hs_nu hε, abs_mul, abs_mul, abs_of_pos hV_pos,
      abs_of_pos (Real.rpow_pos_of_pos hε _), abs_div, abs_neg, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by positivity : 0 < 2 * (ω₀ ^ 2 + ε ^ 2) ^ 2 * (4 * ω₀ ^ 2 + ε ^ 2))]; ring
  have hwl_lower : lowerMeanCoeff |ω₀| * ε ^ (6 - 3 * p) * V ≤
      |∫ φ : TwoPiTorus ν, evalAngle w_lin φ ^ 3| := by
    rw [hwl_int]; dsimp only [lowerMeanCoeff]; rw [sq_abs, abs_abs]
    have hden_le : 2 * (ω₀ ^ 2 + ε ^ 2) ^ 2 * (4 * ω₀ ^ 2 + ε ^ 2) ≤
        2 * (ω₀ ^ 2 + 1) ^ 2 * (4 * ω₀ ^ 2 + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)
        zero_le_two) (by nlinarith) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * |ω₀| ^ 3) (by positivity) hden_le)
      hV_pos.le) (Real.rpow_nonneg hε.le _)).trans_eq' (by ring)
  rw [← show |∫ φ : TwoPiTorus ν, evalAngle w_lin φ ^ 3| =
      |∫ φ : TwoPiTorus ν, evalAngle w φ ^ 3 - evalAngle w_lin φ ^ 3| by
    rw [integral_sub (integrable_torus_pow (continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)) 3)
      (integrable_torus_pow (continuous_evalAngle _ (Or.inl ⟨le_rfl, hs_nu⟩)) 3),
      hw_int0, zero_sub, abs_neg]] at hdiff_bound
  have hcancel : lowerMeanCoeff |ω₀| ≤ upperErrCoeff d α |ω₀| * ε := le_of_mul_le_mul_right
    (by nlinarith) (mul_pos (Real.rpow_pos_of_pos hε _) hV_pos)
  have huc := upperErrCoeff_pos d hα (abs_ne_zero.mpr hω0)
  have hupper_lt : upperErrCoeff d α |ω₀| * ε ≤ lowerMeanCoeff |ω₀| / 2 :=
    (mul_le_mul_of_nonneg_left hε_err huc.le).trans_eq (by field_simp [huc.ne'])
  linarith [lowerMeanCoeff_pos (abs_ne_zero.mpr hω0)]

/-! ### Part 5 — Unconditional spectral & classical Case-2 refutations of `Theorem 2.2` -/

/-- **Unconditional Spectral Disproof of `Theorem 2.2` Under `HasSpacetimeZeroMean`**:
No $u \in H^{0, s+4}(\mathbb{T}^\nu \times \mathbb{T}^d)$ solves `fullBeamTorusOp = 0`. -/
theorem fullBeamTorusOp_ne_zero_counterexample {ν d : ℕ} (hν : 1 ≤ ν)
    {ρ₀ s lam mu α p δ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hs : ((ν + d : ℝ) / 2) < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    (hδ : 0 < δ) (hδ_le : δ ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩|)
    (hε_mem : ε ∈ dampingInterval δ) (u : BeamSpace ν d 0 (s + 4)) :
    fullBeamTorusOp le_rfl (lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) d]) hs)
      lam mu α p ε ω (inclusionSpace hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s)) u ≠ 0 := by
  intro hfull
  have hs_nu : (ν : ℝ) / 2 < s := lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) d]) hs
  have hε : 0 < ε := pos_of_mem_dampingInterval hδ hε_mem
  have hε_thr : ε ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩| := hε_mem.2.trans hδ_le
  let g := inclusionSpace (ρ' := 0) (s' := s) hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s)
  have hg_zm : spatialZeroMeanProj g = 0 := by
    ext ⟨k, j⟩
    have h0 := congrArg (fun z : BeamZeroMeanSpace ν d ρ₀ s ↦ z.coeff (k, j))
      (spatialZeroMeanProj_counterexampleForcing ν d hν ρ₀ s)
    rw [coeff_spatialZeroMeanProj, BeamZeroMeanSpace.coeff_zero] at h0 ⊢
    split_ifs with hj <;> [rfl; simpa [g, hj, coeff_inclusionSpace] using h0]
  have hv0 :=
    spatialZeroMeanProj_eq_zero_of_pureAngle_fullBeamTorusOp_eq_zero hs hs_nu hlam hmu hα hε ω
      hg_zm hfull
  let w₁ : BeamAngleSpace ν 0 (s + 1) :=
    omegaDerivAngle ω (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))
  let w := inclusionAngle (ρ' := 0) (s' := s) le_rfl (by linarith) w₁
  have hproj_mean := congrArg spatialMeanProj hfull
  rw [spatialMeanProj_fullBeamTorusOp_decomp, map_zero] at hproj_mean
  have hen0 : energyAngle le_rfl hs_nu lam ω (inclusionZeroMean (ρ' := 0) (s' := s + 2) le_rfl
      (by linarith) (spatialZeroMeanProj u)) = 0 := by
    rw [show inclusionZeroMean (ρ' := 0) (s' := s + 2) le_rfl (by linarith)
        (spatialZeroMeanProj u) = 0 by rw [hv0, map_zero],
      energyAngle_def, energyInnerAngle_def, map_zero, map_zero, map_zero,
      spatialInnerAngle_zero_left, smul_zero, add_zero]
  rw [hen0, zero_add, show spatialMeanProj g = counterexampleAngleForcing ν hν 0 s by
      ext k; simp [g, counterexampleForcing_def, counterexampleAngleForcing_def],
    show omegaDerivAngle (ρ := 0) (s := s) ω (omegaDerivAngle (ρ := 0) (s := s + 1) ω
      (inclusionAngle le_rfl (by linarith) (spatialMeanProj u))) = omegaDerivAngle ω w₁ from rfl,
    show omegaDerivAngle (ρ := 0) (s := s) ω (inclusionAngle le_rfl (by linarith)
      (spatialMeanProj u)) = w by ext k; simp [w, w₁],
    mulAngle_smul_left, smul_smul, sub_eq_zero] at hproj_mean
  have hw_cube0 : (mulAngle le_rfl hs_nu (mulAngle le_rfl hs_nu w w) w).coeff 0 = 0 := by
    have hc0 := congrArg (fun a : BeamAngleSpace ν 0 s ↦ a.coeff 0) hproj_mean
    rw [BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
      BeamAngleSpace.coeff_smul, BeamAngleSpace.coeff_smul, show (omegaDerivAngle ω w₁).coeff 0 = 0
        by simp [coeff_omegaDerivAngle, freqPairing_zero_left], show w.coeff 0 = 0 by
        simp [w, w₁, coeff_omegaDerivAngle, freqPairing_zero_left],
      coeff_counterexampleAngleForcing_zero, mul_zero, mul_zero, zero_add, zero_add] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (Complex.ofReal_ne_zero.mpr (by
      have := Real.rpow_pos_of_pos hε (2 * p); have := pow_pos Real.two_pi_pos d; positivity))
  exact angle_cubic_contradiction hν hs_nu hα hε ω hω0 hε_thr hproj_mean hw_cube0

/-- **Analytic Positive-Strip Spectral Disproof of `Theorem 2.2`**:
Under the same hypotheses, no `u : BeamSpace ν d ρ s` with $\rho > 0$ solves
`fullBeamTorusOp = 0` via `spaceOfPosStrip`. -/
theorem fullBeamTorusOp_posStrip_ne_zero_counterexample {ν d : ℕ} (hν : 1 ≤ ν)
    {ρ₀ ρ s lam mu α p δ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ : 0 < ρ) (hs : ((ν + d : ℝ) / 2) < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    (hδ : 0 < δ) (hδ_le : δ ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩|)
    (hε_mem : ε ∈ dampingInterval δ) (u : BeamSpace ν d ρ s) :
    fullBeamTorusOp le_rfl (lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) d]) hs)
      lam mu α p ε ω (inclusionSpace hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s))
      (spaceOfPosStrip hρ u (s + 4)) ≠ 0 :=
  fullBeamTorusOp_ne_zero_counterexample hν hρ₀ hs hlam hmu hα hω0 hδ hδ_le hε_mem
    (spaceOfPosStrip hρ u (s + 4))

/-- Pointwise rescaled classical Kirchhoff–Love plate PDE `\eqref{kirchhoff1}` (`main.tex` line
253, `arXiv:2401.02628v3`) for a spacetime profile `u_cl` driven by `g_cl`. -/
def ClassicalKirchhoffPde {d : ℕ} (lam mu α p ε : ℝ)
    (u_cl g_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
    deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u_cl r x) τ) t +
      lam * classicalSpatialLap (classicalSpatialLap (u_cl t)) x -
      mu * classicalSpatialLap (u_cl t) x +
      (ε + ε ^ (2 * p) * α *
        (lam * (∫ y : TwoPiTorus d, (classicalSpatialLap (u_cl t) (WithLp.toLp 2
            fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) ^ 2) +
          (∫ y : TwoPiTorus d, (deriv (fun r : ℝ ↦ u_cl r (WithLp.toLp 2
            fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) t) ^ 2))) *
        deriv (fun r : ℝ ↦ u_cl r x) t =
      ε ^ (2 - p) * g_cl t x

@[simp, grind =]
lemma classicalKirchhoffPde_iff {d : ℕ} (lam mu α p ε : ℝ)
    (u_cl g_cl : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    ClassicalKirchhoffPde lam mu α p ε u_cl g_cl ↔
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ u_cl r x) τ) t +
          lam * classicalSpatialLap (classicalSpatialLap (u_cl t)) x -
          mu * classicalSpatialLap (u_cl t) x +
          (ε + ε ^ (2 * p) * α *
            (lam * (∫ y : TwoPiTorus d, (classicalSpatialLap (u_cl t) (WithLp.toLp 2
                fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) ^ 2) +
              (∫ y : TwoPiTorus d, (deriv (fun r : ℝ ↦ u_cl r (WithLp.toLp 2
                fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) t) ^ 2))) *
            deriv (fun r : ℝ ↦ u_cl r x) t =
          ε ^ (2 - p) * g_cl t x := by
  rfl

/-- **Classical $C^\infty$ Quasi-Periodic PDE Disproof of `Theorem 2.2` Under
`HasSpacetimeZeroMean`**:
No torus profile $u \in H^{0, s+4}$ yields a classical solution to `\eqref{kirchhoff1}`. -/
theorem no_classical_response_solution_counterexample {ν d : ℕ} (hν : 1 ≤ ν)
    {ρ₀ s lam mu α p δ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hs : ((ν + d : ℝ) / 2) < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (hδ : 0 < δ) (hδ_le : δ ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩|)
    (hε_mem : ε ∈ dampingInterval δ) :
    ¬ ∃ u : BeamSpace ν d 0 (s + 4),
      ClassicalKirchhoffPde lam mu α p ε
        (fun τ z ↦ quasiPeriodicEval ω (inclusionSpace (s' := s) le_rfl (by linarith) u) (τ, z))
        (fun t x ↦ quasiPeriodicEval ω
          (inclusionSpace (ρ' := 0) (s' := s) hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s))
          (t, x)) := by
  rintro ⟨u, hpde⟩
  rw [classicalKirchhoffPde_iff] at hpde
  have hs_nu : (ν : ℝ) / 2 < s := lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) d]) hs
  exact fullBeamTorusOp_ne_zero_counterexample hν hρ₀ hs hlam hmu hα hω0 hδ hδ_le hε_mem u
    (fullBeamTorusOp_eq_zero_of_classical_pde hs hs_nu hnr
      (inclusionSpace (ρ' := 0) (s' := s) hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s)) u hpde)

/-- **Analytic Positive-Strip Classical PDE Disproof of `Theorem 2.2`**:
No analytic profile $u \in H^{\rho, s}$ ($\rho > 0$) yields a classical solution to
`\eqref{kirchhoff1}`. -/
theorem no_classical_response_solution_posStrip_counterexample {ν d : ℕ} (hν : 1 ≤ ν)
    {ρ₀ ρ s lam mu α p δ ε : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ : 0 < ρ) (hs : ((ν + d : ℝ) / 2) < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω0 : ω.ofLp ⟨0, hν⟩ ≠ 0)
    (hnr : ∀ k : Fin ν → ℤ, k ≠ 0 → freqPairing k ω.ofLp ≠ 0)
    (hδ : 0 < δ) (hδ_le : δ ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩|)
    (hε_mem : ε ∈ dampingInterval δ) :
    ¬ ∃ u : BeamSpace ν d ρ s,
      ClassicalKirchhoffPde lam mu α p ε
        (fun τ z ↦ quasiPeriodicEval ω u (τ, z))
        (fun t x ↦ quasiPeriodicEval ω
          (inclusionSpace (ρ' := 0) (s' := s) hρ₀ le_rfl (counterexampleForcing ν d hν ρ₀ s))
          (t, x)) := by
  rintro ⟨u, hpde⟩
  have heq : (fun τ z ↦ quasiPeriodicEval ω
      (inclusionSpace (s' := s) le_rfl (by linarith) (spaceOfPosStrip hρ u (s + 4))) (τ, z)) =
      fun τ z ↦ quasiPeriodicEval ω u (τ, z) := by
    ext τ z
    simp only [quasiPeriodicEval_def, evalSpace_def, coeff_inclusionSpace, coeff_spaceOfPosStrip]
  refine no_classical_response_solution_counterexample hν hρ₀ hs hlam hmu hα hω0 hnr hδ hδ_le
    (p := p) hε_mem ⟨spaceOfPosStrip hρ u (s + 4), ?_⟩
  rw [heq]
  exact hpde

private lemma liouvilleanFreqWitness_fst_pos : 0 < liouvilleanFreqWitness.ofLp 0 := by
  have hne := isExpNonresonant_liouvilleanFreqWitness.freqPairing_ne_zero
    (k := ![1, 0]) (fun h0 ↦ by have := congrFun h0 0; simp at this)
  rw [freqPairing_def, Fin.sum_univ_two] at hne
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
    Int.cast_zero, one_mul, zero_mul, add_zero] at hne
  have hnn : 0 ≤ liouvilleanFreqWitness.ofLp 0 := by
    rw [liouvilleanFreqWitness_def]; simp only [Matrix.cons_val_zero]; rw [liouvAlpha_def]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  exact lt_of_le_of_ne hnn (Ne.symm hne)

private lemma diophantineFreqWitness_fst_ne_zero :
    diophantineFreqWitness.ofLp ⟨0, (by omega : 1 ≤ 2)⟩ ≠ 0 := by
  change diophantineFreqWitness.ofLp 0 ≠ 0; rw [diophantineFreqWitness_fst]; norm_num

/-- **Planar Diophantine Counterexample to Literal `Theorem 2.2` Under `HasSpacetimeZeroMean`**
(`main.tex` lines 202–218, 295–298, `arXiv:2401.02628v3`). -/
theorem theorem_2_2_counterexample_diophantine {d : ℕ} {ρ₀ s lam mu α p : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hs : (beamCriticalOrder 2 d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) :
    IsDiophantineFreq diophantineFreqWitness 8 (3 / 2) ∧
      HasUnitFreqBound diophantineFreqWitness ∧
      HasSpacetimeZeroMean (counterexampleForcing 2 d (by omega) ρ₀ s) ∧
      (∫ p' : TwoPiTorus 2 × TwoPiTorus d,
        evalSpace (counterexampleForcing 2 d (by omega) ρ₀ s) p') = 0 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → ε ∈ dampingInterval δ →
          (∀ u : BeamSpace 2 d 0 (s + 4),
            fullBeamTorusOp le_rfl ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε diophantineFreqWitness
              (inclusionSpace hρ₀ le_rfl (counterexampleForcing 2 d (by omega) ρ₀ s)) u ≠ 0) ∧
          ¬ ∃ u : BeamSpace 2 d 0 (s + 4),
              ClassicalKirchhoffPde lam mu α p ε
                (fun r z ↦ quasiPeriodicEval diophantineFreqWitness
                  (inclusionSpace (s' := s) le_rfl (by linarith) u) (r, z))
                (fun t x ↦ quasiPeriodicEval diophantineFreqWitness
                  (inclusionSpace (ρ' := 0) (s' := s) hρ₀ le_rfl
                    (counterexampleForcing 2 d (by omega) ρ₀ s)) (t, x)) := by
  have hs_full : ((2 + d : ℝ) / 2) < s := (half_add_lt_beamCriticalOrder 2 d).trans_le hs
  have h2 : 1 ≤ 2 := by omega
  refine ⟨isDiophantineFreq_diophantineFreqWitness, hasUnitFreqBound_diophantineFreqWitness,
    hasSpacetimeZeroMean_counterexampleForcing 2 d h2 ρ₀ s,
    integral_evalSpace_counterexampleForcing h2 (Or.inl ⟨hρ₀, hs_full⟩),
    counterexampleDeltaThreshold d α |diophantineFreqWitness.ofLp ⟨0, h2⟩|,
    counterexampleDeltaThreshold_pos d hα (abs_ne_zero.mpr diophantineFreqWitness_fst_ne_zero),
    fun δ ε hδ hδ_le hε ↦
    ⟨fun u ↦ fullBeamTorusOp_ne_zero_counterexample h2 hρ₀ hs_full hlam hmu hα
        diophantineFreqWitness_fst_ne_zero hδ hδ_le hε u,
     no_classical_response_solution_counterexample h2 hρ₀ hs_full hlam hmu hα
      diophantineFreqWitness_fst_ne_zero
      (fun _ hk ↦ isDiophantineFreq_diophantineFreqWitness.freqPairing_ne_zero hk)
      hδ hδ_le hε⟩⟩

/-- **Planar Liouvillean Counterexample to Literal `Theorem 2.2` Under `HasSpacetimeZeroMean`**:
At `liouvilleanFreqWitness` ($\rho_0 = 3\ln 2$, $\gamma = 32$, $M = 3$) and
`counterexampleForcing`, neither a spectral nor a classical solution exists. -/
theorem theorem_2_2_counterexample_liouvillean {d : ℕ} {s lam mu α p : ℝ}
    (hs : (beamCriticalOrder 2 d : ℝ) ≤ s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) :
    let ρ₀ := 3 * Real.log 2
    IsLiouvilleanFreq liouvilleanFreqWitness ∧
      HasUnitFreqBound liouvilleanFreqWitness ∧
      IsExpNonresonant liouvilleanFreqWitness 32 ρ₀ 3 ∧
      HasSpacetimeZeroMean (counterexampleForcing 2 d (by omega) ρ₀ s) ∧
      (∫ p' : TwoPiTorus 2 × TwoPiTorus d,
        evalSpace (counterexampleForcing 2 d (by omega) ρ₀ s) p') = 0 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → ε ∈ dampingInterval δ →
          (∀ u : BeamSpace 2 d 0 (s + 4),
            fullBeamTorusOp le_rfl ((half_nu_lt_beamCriticalOrder 2 d).trans_le hs)
              lam mu α p ε liouvilleanFreqWitness
              (inclusionSpace (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)) le_rfl
                (counterexampleForcing 2 d (by omega) ρ₀ s)) u ≠ 0) ∧
          ¬ ∃ u : BeamSpace 2 d 0 (s + 4),
              ClassicalKirchhoffPde lam mu α p ε
                (fun r z ↦ quasiPeriodicEval liouvilleanFreqWitness
                  (inclusionSpace (s' := s) le_rfl (by linarith) u) (r, z))
                (fun t x ↦ quasiPeriodicEval liouvilleanFreqWitness
                  (inclusionSpace (ρ' := 0) (s' := s)
                    (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)) le_rfl
                    (counterexampleForcing 2 d (by omega) ρ₀ s)) (t, x)) := by
  intro ρ₀; have hρ₀ : 0 ≤ ρ₀ := mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  have hs_full : ((2 + d : ℝ) / 2) < s := (half_add_lt_beamCriticalOrder 2 d).trans_le hs
  have h2 : 1 ≤ 2 := by omega
  have hω0 : liouvilleanFreqWitness.ofLp ⟨0, h2⟩ ≠ 0 := liouvilleanFreqWitness_fst_pos.ne'
  refine ⟨isLiouvilleanFreq_liouvilleanFreqWitness, hasUnitFreqBound_liouvilleanFreqWitness,
    isExpNonresonant_liouvilleanFreqWitness,
    hasSpacetimeZeroMean_counterexampleForcing 2 d h2 ρ₀ s,
    integral_evalSpace_counterexampleForcing h2 (Or.inl ⟨hρ₀, hs_full⟩),
    counterexampleDeltaThreshold d α |liouvilleanFreqWitness.ofLp ⟨0, h2⟩|,
    counterexampleDeltaThreshold_pos d hα (abs_ne_zero.mpr hω0), fun δ ε hδ hδ_le hε ↦
    ⟨fun u ↦ fullBeamTorusOp_ne_zero_counterexample h2 hρ₀ hs_full hlam hmu hα hω0 hδ hδ_le hε u,
     no_classical_response_solution_counterexample h2 hρ₀ hs_full hlam hmu hα hω0
      (fun _ hk ↦ isExpNonresonant_liouvilleanFreqWitness.freqPairing_ne_zero hk) hδ hδ_le hε⟩⟩

private lemma s_crit_gt_three_halves :
    (((2 : ℕ) + (1 : ℕ) : ℝ) / 2) < (beamCriticalOrder 2 1 : ℝ) := by
  simpa using half_add_lt_beamCriticalOrder 2 1

private lemma exists_small_delta_witness {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧
      δ ≤ counterexampleDeltaThreshold 1 1
        |diophantineFreqWitness.ofLp ⟨0, (by omega : 1 ≤ 2)⟩| ∧
      δ ^ min (2 * (3 / 4 : ℝ) - 1) (1 - 3 / 4) * 8 ≤ κ ∧ δ ∈ dampingInterval δ := by
  let δ₀ := counterexampleDeltaThreshold 1 1
    |diophantineFreqWitness.ofLp ⟨0, (by omega : 1 ≤ 2)⟩|
  have hδ₀ : 0 < δ₀ := counterexampleDeltaThreshold_pos 1 zero_lt_one
    (abs_ne_zero.mpr diophantineFreqWitness_fst_ne_zero)
  let c : ℝ := min (κ / 8) 1; have hc_pos : 0 < c := lt_min (by positivity) zero_lt_one
  let δ : ℝ := min δ₀ (c ^ (4 : ℕ)); have hδ_pos : 0 < δ := lt_min hδ₀ (pow_pos hc_pos 4)
  have hδ_q : δ ^ min (2 * (3 / 4 : ℝ) - 1) (1 - 3 / 4) ≤ c := by
    rw [show min (2 * (3 / 4 : ℝ) - 1) (1 - 3 / 4) = 1 / 4 by norm_num]
    exact (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc_pos.le]; norm_num)
  exact ⟨δ, hδ_pos, min_le_left _ _, by linarith [min_le_left (κ / 8) 1],
    mem_dampingInterval_iff.mpr ⟨by linarith, le_rfl⟩⟩

/-- **Universal Spectral Negation of Literal `Theorem 2.2` Under `HasSpacetimeZeroMean`**
(`main.tex` lines 202–218, 295–298, `arXiv:2401.02628v3`). -/
theorem not_theorem_2_2_spacetime_zero_mean_spectral :
    ¬ (∀ (ρ₀ s p lam mu α γ τ : ℝ) (hρ₀ : 0 < ρ₀) (hs : (beamCriticalOrder 2 1 : ℝ) ≤ s),
        1 / 2 < p → p < 1 → 0 < lam → 0 < mu → 0 < α → 1 < γ → (2 : ℝ) - 1 < τ →
        ∀ (ω : EuclideanSpace ℝ (Fin 2)), HasUnitFreqBound ω → IsDiophantineFreq ω γ τ →
        ∀ (g : BeamSpace 2 1 ρ₀ s), HasSpacetimeZeroMean g →
          ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
            ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
              ∃ u : BeamSpace 2 1 (ρ₀ / 2) s, HasSpacetimeZeroMean u ∧
                fullBeamTorusOp le_rfl ((half_nu_lt_beamCriticalOrder 2 1).trans_le hs)
                  lam mu α p ε ω (inclusionSpace hρ₀.le le_rfl g)
                  (spaceOfPosStrip (half_pos hρ₀) u (s + 4)) = 0) := by
  intro hall; let s : ℝ := (beamCriticalOrder 2 1 : ℝ); have hρ₀ : (0 : ℝ) < 3 := by norm_num
  obtain ⟨κ, hκ0, _, hexists⟩ := hall 3 s (3 / 4) 1 1 1 8 (3 / 2)
    hρ₀ (le_refl s) (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) diophantineFreqWitness hasUnitFreqBound_diophantineFreqWitness
    isDiophantineFreq_diophantineFreqWitness (counterexampleForcing 2 1 (by omega) 3 s)
    (hasSpacetimeZeroMean_counterexampleForcing 2 1 (by omega) 3 s)
  obtain ⟨δ, hδ_pos, hδ_le_δ₀, hsmall, hmem⟩ := exists_small_delta_witness hκ0
  obtain ⟨u, _, hu_eq⟩ := hexists δ δ hδ_pos hsmall hmem
  exact fullBeamTorusOp_posStrip_ne_zero_counterexample (by omega) hρ₀.le (half_pos hρ₀)
    s_crit_gt_three_halves zero_lt_one zero_le_one zero_lt_one diophantineFreqWitness_fst_ne_zero
    hδ_pos hδ_le_δ₀ hmem u hu_eq

/-- **Universal Classical Negation of Literal `Theorem 2.2` Under `HasSpacetimeZeroMean`**
(`main.tex` lines 202–218, 295–298, `arXiv:2401.02628v3`). -/
theorem not_theorem_2_2_spacetime_zero_mean :
    ¬ (∀ (ρ₀ s p lam mu α γ τ : ℝ) (hρ₀ : 0 < ρ₀), (beamCriticalOrder 2 1 : ℝ) ≤ s →
        1 / 2 < p → p < 1 → 0 < lam → 0 < mu → 0 < α → 1 < γ → (2 : ℝ) - 1 < τ →
        ∀ (ω : EuclideanSpace ℝ (Fin 2)), HasUnitFreqBound ω → IsDiophantineFreq ω γ τ →
        ∀ (g : BeamSpace 2 1 ρ₀ s),
          (∫ p' : TwoPiTorus 2 × TwoPiTorus 1, evalSpace g p') = 0 →
          ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
            ∀ δ ε : ℝ, 0 < δ → δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ → ε ∈ dampingInterval δ →
              ∃ u : BeamSpace 2 1 (ρ₀ / 2) s,
                (∫ p' : TwoPiTorus 2 × TwoPiTorus 1, evalSpace u p') = 0 ∧
                  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
                    let u_cl : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
                      fun r z ↦ quasiPeriodicEval ω u (r, z)
                    deriv (fun r : ℝ ↦ deriv (fun q : ℝ ↦ u_cl q x) r) t +
                      lam * classicalSpatialLap (classicalSpatialLap (u_cl t)) x -
                      mu * classicalSpatialLap (u_cl t) x +
                      (ε + ε ^ (2 * p) * α *
                        (lam * (∫ y : TwoPiTorus 1, (classicalSpatialLap (u_cl t) (WithLp.toLp 2
                            fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) ^ 2) +
                          (∫ y : TwoPiTorus 1, (deriv (fun r : ℝ ↦ u_cl r (WithLp.toLp 2
                            fun l ↦ (AddCircle.equivIco (2 * Real.pi) 0 (y l) : ℝ))) t) ^ 2))) *
                        deriv (fun r : ℝ ↦ u_cl r x) t =
                      ε ^ (2 - p) * quasiPeriodicEval ω
                        (inclusionSpace (ρ' := 0) (s' := s) hρ₀.le le_rfl g) (t, x)) := by
  intro hall; let s : ℝ := (beamCriticalOrder 2 1 : ℝ); have hρ₀ : (0 : ℝ) < 3 := by norm_num
  obtain ⟨κ, hκ0, _, hexists⟩ := hall 3 s (3 / 4) 1 1 1 8 (3 / 2)
    hρ₀ (le_refl s) (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) diophantineFreqWitness hasUnitFreqBound_diophantineFreqWitness
    isDiophantineFreq_diophantineFreqWitness (counterexampleForcing 2 1 (by omega) 3 s)
    (integral_evalSpace_counterexampleForcing (by omega)
      (Or.inl ⟨hρ₀.le, s_crit_gt_three_halves⟩))
  obtain ⟨δ, hδ_pos, hδ_le_δ₀, hsmall, hmem⟩ := exists_small_delta_witness hκ0
  obtain ⟨u, _, hu_pde⟩ := hexists δ δ hδ_pos hsmall hmem
  refine no_classical_response_solution_posStrip_counterexample (by omega) hρ₀.le (half_pos hρ₀)
    s_crit_gt_three_halves zero_lt_one zero_le_one zero_lt_one diophantineFreqWitness_fst_ne_zero
    (fun _ hk ↦ isDiophantineFreq_diophantineFreqWitness.freqPairing_ne_zero hk)
    hδ_pos hδ_le_δ₀ (p := 3 / 4) hmem ⟨u, ?_⟩
  rw [classicalKirchhoffPde_iff]
  exact hu_pde

/-- **Standing-Hypothesis Non-Vacuity Witness for Literal `Theorem 2.2` on
$H^{\rho, s}_0$ (`HasSpacetimeZeroMean`)**:
All standing hypotheses of `Theorem 2.2` (`main.tex` lines 295–298) are jointly satisfied by
concrete non-degenerate parameters and $g(\varphi, x) = \sin(\varphi_0) + \sin(2\varphi_0)$. -/
theorem responseCounterexample_hypotheses_nonvacuous :
    ∃ (ν d : ℕ) (hν : 1 ≤ ν) (ρ₀ s p lam mu α γ τ : ℝ)
      (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamSpace ν d ρ₀ s),
      2 ≤ ν ∧ 1 ≤ d ∧ 0 < ρ₀ ∧ (beamCriticalOrder ν d : ℝ) ≤ s ∧
      1 / 2 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < mu ∧ 0 < α ∧
      1 < γ ∧ (ν : ℝ) - 1 < τ ∧
      HasUnitFreqBound ω ∧ IsDiophantineFreq ω γ τ ∧
      ω.ofLp ⟨0, hν⟩ ≠ 0 ∧ HasSpacetimeZeroMean g ∧
      (∫ q : TwoPiTorus ν × TwoPiTorus d, evalSpace g q) = 0 ∧ g ≠ 0 ∧
      0 < counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩| ∧
      (∀ κ : ℝ, 0 < κ → ∃ δ ε : ℝ, 0 < δ ∧
        δ ≤ counterexampleDeltaThreshold d α |ω.ofLp ⟨0, hν⟩| ∧
        δ ^ min (2 * p - 1) (1 - p) * γ ≤ κ ∧ ε ∈ dampingInterval δ) := by
  let s : ℝ := (beamCriticalOrder 2 1 : ℝ)
  refine ⟨2, 1, by omega, 3, s, 3 / 4, 1, 1, 1, 8, 3 / 2, diophantineFreqWitness,
    counterexampleForcing 2 1 (by omega) 3 s, le_rfl, le_rfl, by norm_num, le_rfl,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    hasUnitFreqBound_diophantineFreqWitness, isDiophantineFreq_diophantineFreqWitness,
    diophantineFreqWitness_fst_ne_zero, hasSpacetimeZeroMean_counterexampleForcing 2 1 _ 3 s,
    integral_evalSpace_counterexampleForcing _ (Or.inl ⟨by norm_num, s_crit_gt_three_halves⟩),
    counterexampleForcing_ne_zero 2 1 _ 3 s,
    counterexampleDeltaThreshold_pos 1 zero_lt_one
      (abs_ne_zero.mpr diophantineFreqWitness_fst_ne_zero), fun κ hκ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_le, hsmall, hmem⟩ := exists_small_delta_witness hκ
  exact ⟨δ, δ, hδ_pos, hδ_le, hsmall, hmem⟩

end ResponseCounterexample

end Papers.arxiv_2401_02628
