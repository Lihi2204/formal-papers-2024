module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.UnperturbedResolvent

/-!
# Unperturbed Spectral Collisions, Eigenspaces, and Spectral Gap

Section 1 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex`):
unperturbed frequency evaluations (`omegaVal_kIdx_neg`, `omegaVal_kPrimeIdx_pos`), classification
of multiple nonzero eigenvalues on `[0, 1/2)` (`thm:unpert.coll`), eigenspace characterizations at
`±i ω_*^{(p)}` and simple points, and spectral gap (`spettrodiviso0`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti

/-! ### 1. Collision frequencies and classification (`thm:unpert.coll`) -/

private theorem kIdx_two_mul (n : ℕ) : kIdx (2 * n) = (n : ℤ) ^ 2 - n := by simp [kIdx_def]
private theorem kPrimeIdx_two_mul (n : ℕ) : kPrimeIdx (2 * n) = (n : ℤ) ^ 2 + n := by
  simp [kPrimeIdx_def, kIdx_two_mul]; ring
private theorem kIdx_two_mul_add_one (n : ℕ) : kIdx (2 * n + 1) = (n : ℤ) ^ 2 := by
  have hdiv : (2 * (n : ℤ) + 1) / 2 = n := by omega
  simp [kIdx_def, Nat.not_even_iff_odd.2 ⟨n, rfl⟩, hdiv]
private theorem kPrimeIdx_two_mul_add_one (n : ℕ) :
    kPrimeIdx (2 * n + 1) = ((n : ℤ) + 1) ^ 2 := by
  simp [kPrimeIdx_def, kIdx_two_mul_add_one]; ring

theorem omegaVal_kIdx_neg {p : ℕ} (hp : 2 ≤ p) :
    omegaVal (kIdx p) .neg (muBar p) = omegaStar p := by
  by_cases hev : Even p
  · obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.1 hev
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hOm : OmegaVal ((n : ℤ) ^ 2 - n) (1 / 4) = n - 1 / 2 := by
      rw [OmegaVal_def]; push_cast
      rw [show (n : ℝ) ^ 2 - n + 1 / 4 = (n - 1 / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
    rw [omegaVal_def, muBar_def]; simp only [hev, ite_true]
    rw [kIdx_two_mul, hOm, Sign.toReal_neg, omegaStar_def]; push_cast; ring
  · obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hev
    have hOm : OmegaVal ((n : ℤ) ^ 2) 0 = n := by
      rw [OmegaVal_def]; push_cast
      rw [add_zero, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [omegaVal_def, muBar_def]; simp only [hev, ite_false]
    rw [kIdx_two_mul_add_one, hOm, Sign.toReal_neg, omegaStar_def]; push_cast; ring

theorem omegaVal_kPrimeIdx_pos {p : ℕ} (hp : 2 ≤ p) :
    omegaVal (kPrimeIdx p) .pos (muBar p) = omegaStar p := by
  by_cases hev : Even p
  · obtain ⟨n, rfl⟩ := even_iff_exists_two_mul.1 hev
    have hOm : OmegaVal ((n : ℤ) ^ 2 + n) (1 / 4) = n + 1 / 2 := by
      rw [OmegaVal_def]; push_cast
      rw [show (n : ℝ) ^ 2 + n + 1 / 4 = (n + 1 / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    rw [omegaVal_def, muBar_def]; simp only [hev, ite_true]
    rw [kPrimeIdx_two_mul, hOm, Sign.toReal_pos, omegaStar_def]; push_cast; ring
  · obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hev
    have hOm : OmegaVal (((n : ℤ) + 1) ^ 2) 0 = n + 1 := by
      rw [OmegaVal_def]; push_cast
      rw [add_zero, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [omegaVal_def, muBar_def]; simp only [hev, ite_false]
    rw [kPrimeIdx_two_mul_add_one, hOm, Sign.toReal_pos, omegaStar_def]; push_cast; ring

theorem omegaVal_neg_kIdx_pos {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    omegaVal (-kIdx p) .pos 0 = -omegaStar p := by
  obtain ⟨n, rfl⟩ := hodd
  have hOm : OmegaVal (-(n : ℤ) ^ 2) 0 = n := by
    rw [OmegaVal_def]; push_cast
    rw [add_zero, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [omegaVal_def, kIdx_two_mul_add_one, hOm, Sign.toReal_pos, omegaStar_def]; push_cast; ring

theorem omegaVal_neg_kPrimeIdx_neg {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) :
    omegaVal (-kPrimeIdx p) .neg 0 = -omegaStar p := by
  obtain ⟨n, rfl⟩ := hodd
  have hOm : OmegaVal (-((n : ℤ) + 1) ^ 2) 0 = n + 1 := by
    rw [OmegaVal_def]; push_cast
    rw [add_zero, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [omegaVal_def, kPrimeIdx_two_mul_add_one, hOm, Sign.toReal_neg, omegaStar_def]; push_cast; ring

private theorem add_mu_ne_zero_of_omega_ne {j : ℤ} {σ : Sign} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2) (hw : omegaVal j σ μ ≠ 0) : (j : ℝ) + μ ≠ 0 := by
  intro h
  have hj0 : j = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    · have hge : (1 : ℝ) ≤ j := by exact_mod_cast hgt
      linarith
  subst hj0; simp only [Int.cast_zero, zero_add] at h hw
  subst h; simp [omegaVal_def, OmegaVal_def] at hw

private theorem collision_opp_sign_false {j j' : ℤ} {σ σ' : Sign} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2) (hj : 0 ≤ j) (hj' : j' < 0)
    (heq : omegaVal j σ μ = omegaVal j' σ' μ) (hw : omegaVal j σ μ ≠ 0) : False := by
  have hj0 := add_mu_ne_zero_of_omega_ne hμ0 hμ1 hw
  have hj0' := add_mu_ne_zero_of_omega_ne hμ0 hμ1 (heq ▸ hw)
  have hj'R : (j' : ℝ) + μ < 0 := by
    have hle : (j' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj'
    linarith
  set x := OmegaVal j μ; set y := OmegaVal j' μ
  have hxpos : 0 < x := by
    dsimp only [x]; rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj0)
  have hypos : 0 < y := by
    dsimp only [y]; rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj0')
  have hjR : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpR : (1 : ℝ) ≤ -j' := by exact_mod_cast (by omega : 1 ≤ -j')
  have hx2 : x ^ 2 = (j : ℝ) + μ := by
    dsimp [x]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (by linarith)]
  have hy2 : y ^ 2 = -(j' : ℝ) - μ := by
    dsimp [y]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _), abs_of_neg hj'R]; ring
  have hdiff : σ.toReal * x - σ'.toReal * y = (j : ℝ) - j' := by
    have := heq; simp only [omegaVal_def, show x = OmegaVal j μ from rfl,
      show y = OmegaVal j' μ from rfl] at this ⊢; linarith
  cases σ <;> cases σ' <;>
    simp only [Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul, sub_neg_eq_add] at hdiff
  · have hlt : ((j : ℝ) - j') ^ 2 < x ^ 2 - y ^ 2 := by
      have hx_eq : x = (x - y) + y := by ring
      nlinarith
    have hlt2 : (j : ℝ) < ((j : ℝ) - j') ^ 2 := by nlinarith
    linarith [hx2, hy2]
  · have hcs : ((j : ℝ) - j') ^ 2 ≤ 2 * ((j : ℝ) - j') := by
      have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
      rw [hx2, hy2, hdiff] at h1; linarith
    have hab : j - j' ≤ 2 := by
      exact_mod_cast (by nlinarith [show (1 : ℝ) ≤ (j : ℝ) - j' by linarith] : (j : ℝ) - j' ≤ 2)
    rcases (by omega : (j = 0 ∧ j' = -1) ∨ (j = 0 ∧ j' = -2) ∨ (j = 1 ∧ j' = -1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_add, sub_neg_eq_add, neg_neg]
        at hdiff hx2 hy2
      rcases mul_eq_zero.1 (by nlinarith : 2 * x * y = 0) with h2x | hy0 <;> linarith
    · simp only [Int.cast_zero, Int.cast_neg, Int.cast_ofNat, zero_add, sub_neg_eq_add, neg_neg]
        at hdiff hx2 hy2
      have hxy : x = y := sub_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith : (x - y) ^ 2 = 0))
      rw [hxy] at hx2; linarith
    · simp only [Int.cast_one, Int.cast_neg, sub_neg_eq_add, neg_neg] at hdiff hx2 hy2
      have hxy : x = y := sub_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith : (x - y) ^ 2 = 0))
      rw [hxy] at hx2; have hmu0 : μ = 0 := by linarith
      subst hmu0; simp [omegaVal_def, OmegaVal_def] at hw
  · linarith
  · have hlt : ((j : ℝ) - j') ^ 2 < y ^ 2 - x ^ 2 := by
      have hy_eq : y = x + ((j : ℝ) - j') := by linarith
      nlinarith
    have hlt2 : -(j' : ℝ) ≤ ((j : ℝ) - j') ^ 2 := by nlinarith
    linarith [hx2, hy2]

private theorem sqrt_diff_solve {x y d u v s1 s2 : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 1 ≤ d)
    (hx2 : x ^ 2 = u) (hy2 : y ^ 2 = v) (huv : u - v = d)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (h : s1 * x - s2 * y = d) :
    s1 = 1 ∧ s2 = -1 ∧ 2 * s2 * y = 1 - d ∧ 4 * v = (d - 1) ^ 2 := by
  have hs1sq : s1 ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have hy_eq : 2 * s2 * y = 1 - d := by
    have hsq : (s1 * x) ^ 2 = (d + s2 * y) ^ 2 := by rw [show s1 * x = d + s2 * y by linarith]
    have hmul : d * (2 * s2 * y - (1 - d)) = 0 := by nlinarith
    linarith [(mul_eq_zero.1 hmul).resolve_left (by linarith : d ≠ 0)]
  have hs2' : s2 = -1 := by rcases hs2 with rfl | rfl <;> [linarith; rfl]
  have hs1' : s1 = 1 := by rcases hs1 with rfl | rfl <;> [rfl; linarith]
  exact ⟨hs1', hs2', hy_eq, by nlinarith⟩

private theorem four_mu_cases {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2) {z : ℤ}
    (hz : 4 * μ = z) : (μ = 0 ∧ z = 0) ∨ (μ = 1 / 4 ∧ z = 1) := by
  have hz0 : 0 ≤ z := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
  have hz2 : z < 2 := by exact_mod_cast (by linarith : (z : ℝ) < 2)
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;>
    exact ⟨by push_cast at hz; linarith, rfl⟩

private theorem sq_sub_one_even_odd {p : ℕ} {m : ℤ} :
    (((p : ℤ) - 1) ^ 2 = 4 * m → ∃ n : ℕ, p = 2 * n + 1 ∧ m = (n : ℤ) ^ 2) ∧
    (((p : ℤ) - 1) ^ 2 = 4 * m + 1 → ∃ n : ℕ, p = 2 * n ∧ m = (n : ℤ) ^ 2 - n) := by
  rcases Nat.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> constructor <;> intro h
  · exfalso
    rw [show ((n + n : ℕ) : ℤ) - 1 = 2 * n - 1 by push_cast; ring,
      show (2 * (n : ℤ) - 1) ^ 2 = 4 * ((n : ℤ) ^ 2 - n) + 1 by ring] at h; omega
  · refine ⟨n, by omega, ?_⟩
    rw [show ((n + n : ℕ) : ℤ) - 1 = 2 * n - 1 by push_cast; ring,
      show (2 * (n : ℤ) - 1) ^ 2 = 4 * ((n : ℤ) ^ 2 - n) + 1 by ring] at h; omega
  · refine ⟨n, rfl, ?_⟩
    rw [show ((2 * n + 1 : ℕ) : ℤ) - 1 = 2 * n by push_cast; ring,
      show (2 * (n : ℤ)) ^ 2 = 4 * (n : ℤ) ^ 2 by ring] at h; omega
  · exfalso
    rw [show ((2 * n + 1 : ℕ) : ℤ) - 1 = 2 * n by push_cast; ring,
      show (2 * (n : ℤ)) ^ 2 = 4 * (n : ℤ) ^ 2 by ring] at h; omega

private theorem collision_same_sign_ordered {j j' : ℤ} {σ σ' : Sign} {μ : ℝ} {s : ℤ}
    (hs : (s = 1 ∧ 0 ≤ j ∧ 0 ≤ j') ∨ (s = -1 ∧ j < 0 ∧ j' < 0))
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2) (hlt : s * j' < s * j)
    (heq : omegaVal j σ μ = omegaVal j' σ' μ) (hw : omegaVal j σ μ ≠ 0) :
    (s = 1 ∧ μ = 1 / 4 ∧ ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ j' = kIdx p ∧ j = kPrimeIdx p ∧
      σ' = .neg ∧ σ = .pos ∧ omegaVal j σ μ = omegaStar p) ∨
    (s = 1 ∧ μ = 0 ∧ ∃ p : ℕ, 3 ≤ p ∧ Odd p ∧ j' = kIdx p ∧ j = kPrimeIdx p ∧
      σ' = .neg ∧ σ = .pos ∧ omegaVal j σ μ = omegaStar p) ∨
    (s = -1 ∧ μ = 0 ∧ ∃ p : ℕ, 3 ≤ p ∧ Odd p ∧ j' = -kIdx p ∧ j = -kPrimeIdx p ∧
      σ' = .pos ∧ σ = .neg ∧ omegaVal j σ μ = -omegaStar p) := by
  set x := OmegaVal j μ; set y := OmegaVal j' μ
  have hxpos : 0 < x := by
    dsimp only [x]; rw [OmegaVal_def]
    exact Real.sqrt_pos.2 (abs_pos.2 (add_mu_ne_zero_of_omega_ne hμ0 hμ1 hw))
  have hypos : 0 < y := by
    dsimp only [y]; rw [OmegaVal_def]
    exact Real.sqrt_pos.2 (abs_pos.2 (add_mu_ne_zero_of_omega_ne hμ0 hμ1 (heq ▸ hw)))
  have hsq2 : x ^ 2 = (s : ℝ) * ((j : ℝ) + μ) ∧ y ^ 2 = (s : ℝ) * ((j' : ℝ) + μ) := by
    rcases hs with ⟨rfl, hj, hj'⟩ | ⟨rfl, hj, hj'⟩
    · have hjR : (0 : ℝ) ≤ j := by exact_mod_cast hj
      have hj'R : (0 : ℝ) ≤ j' := by exact_mod_cast hj'
      exact ⟨(by dsimp [x]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _),
            abs_of_nonneg (by linarith)]; ring),
        (by dsimp [y]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _),
            abs_of_nonneg (by linarith)]; ring)⟩
    · have hjR : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
      have hj'R : (j' : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj'
      exact ⟨(by dsimp [x]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _),
            abs_of_neg (by linarith)]; ring),
        (by dsimp [y]; rw [OmegaVal_def, Real.sq_sqrt (abs_nonneg _),
            abs_of_neg (by linarith)]; ring)⟩
  obtain ⟨p, hp1, hp_z⟩ : ∃ p : ℕ, 1 ≤ p ∧ s * (j - j') = p := by
    refine ⟨(s * (j - j')).toNat, ?_, ?_⟩ <;> rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hp_eq : (s : ℝ) * ((j : ℝ) - j') = p := by exact_mod_cast hp_z
  have hdiff : ((s : ℝ) * σ.toReal) * x - ((s : ℝ) * σ'.toReal) * y = p := by
    have := heq; simp only [omegaVal_def, show x = OmegaVal j μ from rfl,
      show y = OmegaVal j' μ from rfl] at this ⊢
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [Int.cast_one, Int.cast_neg, one_mul,
      neg_mul] at hp_eq ⊢ <;> linarith
  have hs_pm : ∀ t : Sign, (s : ℝ) * t.toReal = 1 ∨ (s : ℝ) * t.toReal = -1 := fun t ↦ by
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases t <;> simp
  have huv : (s : ℝ) * ((j : ℝ) + μ) - (s : ℝ) * ((j' : ℝ) + μ) = p := by
    rw [← mul_sub, show (j : ℝ) + μ - ((j' : ℝ) + μ) = (j : ℝ) - j' by ring, hp_eq]
  obtain ⟨hs1, hs2, hy_eq, h4y⟩ := sqrt_diff_solve hxpos hypos (by exact_mod_cast hp1)
    hsq2.1 hsq2.2 huv (hs_pm σ) (hs_pm σ') hdiff
  have hp2 : 2 ≤ p := by rw [hs2] at hy_eq; exact_mod_cast (by linarith : (1 : ℝ) < p)
  rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have hs' : σ' = .neg := by cases σ' <;> simp at hs2 <;> [norm_num at hs2; rfl]
    have hs : σ = .pos := by cases σ <;> simp at hs1 <;> [rfl; norm_num at hs1]
    subst hs'; subst hs; norm_num at h4y
    have h4mu : 4 * μ = (((p : ℤ) - 1) ^ 2 - 4 * j' : ℤ) := by push_cast; linarith
    rcases four_mu_cases hμ0 hμ1 h4mu with ⟨rfl, hz0⟩ | ⟨rfl, hz1⟩
    · obtain ⟨n, rfl, hj'n⟩ := sq_sub_one_even_odd.1 (by omega : ((p : ℤ) - 1) ^ 2 = 4 * j')
      have hj'v : j' = kIdx (2 * n + 1) := by rw [kIdx_two_mul_add_one, hj'n]
      have hjv : j = kPrimeIdx (2 * n + 1) := by rw [kPrimeIdx_def, ← hj'v]; omega
      exact Or.inr <| Or.inl ⟨rfl, rfl, 2 * n + 1, by omega, ⟨n, rfl⟩, hj'v, hjv, rfl, rfl,
        by rw [hjv]; simpa [muBar_def, Nat.not_even_iff_odd.2 ⟨n, rfl⟩] using
          omegaVal_kPrimeIdx_pos (p := 2 * n + 1) (by omega)⟩
    · obtain ⟨n, rfl, hj'n⟩ := sq_sub_one_even_odd.2 (by omega : ((p : ℤ) - 1) ^ 2 = 4 * j' + 1)
      have hj'v : j' = kIdx (2 * n) := by rw [kIdx_two_mul, hj'n]
      have hjv : j = kPrimeIdx (2 * n) := by rw [kPrimeIdx_def, ← hj'v]; omega
      exact Or.inl ⟨rfl, rfl, 2 * n, hp2, even_two_mul n, hj'v, hjv, rfl, rfl,
        by rw [hjv]; simpa [muBar_def, even_two_mul] using
          omegaVal_kPrimeIdx_pos (p := 2 * n) hp2⟩
  · have hs' : σ' = .pos := by cases σ' <;> simp at hs2 <;> [rfl; norm_num at hs2]
    have hs : σ = .neg := by cases σ <;> simp at hs1 <;> [norm_num at hs1; rfl]
    subst hs'; subst hs; norm_num at h4y
    have h4mu : 4 * μ = (-4 * j' - ((p : ℤ) - 1) ^ 2 : ℤ) := by push_cast; linarith
    rcases four_mu_cases hμ0 hμ1 h4mu with ⟨rfl, hz0⟩ | ⟨rfl, hz1⟩
    · obtain ⟨n, rfl, hj'n⟩ := sq_sub_one_even_odd.1 (by omega : ((p : ℤ) - 1) ^ 2 = 4 * (-j'))
      have hj'v : j' = -kIdx (2 * n + 1) := by rw [kIdx_two_mul_add_one]; omega
      have hjv : j = -kPrimeIdx (2 * n + 1) := by rw [kPrimeIdx_def]; omega
      exact Or.inr <| Or.inr ⟨rfl, rfl, 2 * n + 1, by omega, ⟨n, rfl⟩, hj'v, hjv, rfl, rfl,
        by rw [hjv]; exact omegaVal_neg_kPrimeIdx_neg (p := 2 * n + 1) (by omega) ⟨n, rfl⟩⟩
    · exfalso; rcases Int.even_or_odd ((p : ℤ) - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k) ^ 2 = 4 * k ^ 2 by ring] at hz1; omega
      · rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring] at hz1; omega

private theorem collision_pair_ok {a b : ℤ × Sign} {μ v : ℝ}
    (ha : omegaVal a.1 a.2 μ = v) (hb : omegaVal b.1 b.2 μ = v) (hv : v ≠ 0) (hne : a.1 ≠ b.1)
    {p q : ℤ × Sign} (hpq : (p = a ∧ q = b) ∨ (p = b ∧ q = a)) :
    omegaVal p.1 p.2 μ = omegaVal q.1 q.2 μ ∧ omegaVal p.1 p.2 μ ≠ 0 ∧ p ≠ q := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha.trans hb.symm, ha ▸ hv, fun h ↦ hne (congrArg Prod.fst h)⟩
  · exact ⟨hb.trans ha.symm, hb ▸ hv, fun h ↦ hne (congrArg Prod.fst h).symm⟩

/-- Classification of multiple nonzero unperturbed eigenvalues on `[0, 1/2)` (`thm:unpert.coll`). -/
theorem unperturbed_collision {μ : ℝ} (hμ : μ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    (μ ≠ 0 → μ ≠ 1 / 4 → ∀ j j' σ σ', omegaVal j σ μ = omegaVal j' σ' μ →
      omegaVal j σ μ ≠ 0 → j = j' ∧ σ = σ') ∧
    (μ = 1 / 4 → ∀ j j' σ σ', (omegaVal j σ μ = omegaVal j' σ' μ ∧
        omegaVal j σ μ ≠ 0 ∧ (j, σ) ≠ (j', σ')) ↔
      ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ omegaVal j σ μ = omegaStar p ∧
        (((j, σ) = (kIdx p, .neg) ∧ (j', σ') = (kPrimeIdx p, .pos)) ∨
          ((j, σ) = (kPrimeIdx p, .pos) ∧ (j', σ') = (kIdx p, .neg)))) ∧
    (μ = 0 → ∀ j j' σ σ', (omegaVal j σ μ = omegaVal j' σ' μ ∧
        omegaVal j σ μ ≠ 0 ∧ (j, σ) ≠ (j', σ')) ↔
      ∃ p : ℕ, 3 ≤ p ∧ Odd p ∧
        ((omegaVal j σ μ = omegaStar p ∧
          (((j, σ) = (kIdx p, .neg) ∧ (j', σ') = (kPrimeIdx p, .pos)) ∨
            ((j, σ) = (kPrimeIdx p, .pos) ∧ (j', σ') = (kIdx p, .neg)))) ∨
        (omegaVal j σ μ = -omegaStar p ∧
          (((j, σ) = (-kIdx p, .pos) ∧ (j', σ') = (-kPrimeIdx p, .neg)) ∨
            ((j, σ) = (-kPrimeIdx p, .neg) ∧ (j', σ') = (-kIdx p, .pos)))))) := by
  have hmain : ∀ {j j' : ℤ} {σ σ' : Sign},
      omegaVal j σ μ = omegaVal j' σ' μ → omegaVal j σ μ ≠ 0 → (j, σ) ≠ (j', σ') →
      (μ = 1 / 4 ∧ ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ omegaVal j σ μ = omegaStar p ∧
        (((j, σ) = (kIdx p, .neg) ∧ (j', σ') = (kPrimeIdx p, .pos)) ∨
          ((j, σ) = (kPrimeIdx p, .pos) ∧ (j', σ') = (kIdx p, .neg)))) ∨
      (μ = 0 ∧ ∃ p : ℕ, 3 ≤ p ∧ Odd p ∧
        ((omegaVal j σ μ = omegaStar p ∧
          (((j, σ) = (kIdx p, .neg) ∧ (j', σ') = (kPrimeIdx p, .pos)) ∨
            ((j, σ) = (kPrimeIdx p, .pos) ∧ (j', σ') = (kIdx p, .neg)))) ∨
        (omegaVal j σ μ = -omegaStar p ∧
          (((j, σ) = (-kIdx p, .pos) ∧ (j', σ') = (-kPrimeIdx p, .neg)) ∨
            ((j, σ) = (-kPrimeIdx p, .neg) ∧ (j', σ') = (-kIdx p, .pos)))))) := by
    intro j j' σ σ' heq hw hne
    have hjj' : j ≠ j' := by
      rintro rfl
      have hs : σ.toReal * OmegaVal j μ = σ'.toReal * OmegaVal j μ := by
        simp only [omegaVal_def] at heq; linarith
      have hOm : OmegaVal j μ ≠ 0 := by
        rw [OmegaVal_def]
        exact (Real.sqrt_pos.2 (abs_pos.2 (add_mu_ne_zero_of_omega_ne hμ.1 hμ.2 hw))).ne'
      have hmul := mul_right_cancel₀ hOm hs
      have hs' : σ = σ' := by
        cases σ <;> cases σ' <;> simp only [Sign.toReal_pos, Sign.toReal_neg] at hmul <;>
          first | rfl | norm_num at hmul
      exact hne (by rw [hs'])
    rcases le_or_gt 0 j with hj | hj <;> rcases le_or_gt 0 j' with hj' | hj'
    · rcases lt_or_gt_of_ne hjj' with hlt | hlt
      · rcases collision_same_sign_ordered (Or.inl ⟨rfl, hj', hj⟩) hμ.1 hμ.2 (by omega)
          heq.symm (heq ▸ hw) with
          ⟨_, rfl, p, hp, hev, h1, h2, rfl, rfl, hval⟩ |
          ⟨_, rfl, p, hp, hodd, h1, h2, rfl, rfl, hval⟩ | ⟨hbad, _⟩
        · exact Or.inl ⟨rfl, p, hp, hev, heq.trans hval, Or.inl ⟨by rw [h1], by rw [h2]⟩⟩
        · exact Or.inr ⟨rfl, p, hp, hodd,
            Or.inl ⟨heq.trans hval, Or.inl ⟨by rw [h1], by rw [h2]⟩⟩⟩
        · norm_num at hbad
      · rcases collision_same_sign_ordered (Or.inl ⟨rfl, hj, hj'⟩) hμ.1 hμ.2 (by omega) heq hw
          with ⟨_, rfl, p, hp, hev, h1, h2, rfl, rfl, hval⟩ |
          ⟨_, rfl, p, hp, hodd, h1, h2, rfl, rfl, hval⟩ | ⟨hbad, _⟩
        · exact Or.inl ⟨rfl, p, hp, hev, hval, Or.inr ⟨by rw [h2], by rw [h1]⟩⟩
        · exact Or.inr ⟨rfl, p, hp, hodd, Or.inl ⟨hval, Or.inr ⟨by rw [h2], by rw [h1]⟩⟩⟩
        · norm_num at hbad
    · exact absurd (collision_opp_sign_false hμ.1 hμ.2 hj hj' heq hw) False.elim
    · exact absurd (collision_opp_sign_false hμ.1 hμ.2 hj' hj heq.symm (heq ▸ hw)) False.elim
    · rcases lt_or_gt_of_ne hjj' with hlt | hlt
      · rcases collision_same_sign_ordered (Or.inr ⟨rfl, hj, hj'⟩) hμ.1 hμ.2 (by omega) heq hw
          with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl, p, hp, hodd, h1, h2, rfl, rfl, hval⟩
        · norm_num at hbad
        · norm_num at hbad
        · exact Or.inr ⟨rfl, p, hp, hodd, Or.inr ⟨hval, Or.inr ⟨by rw [h2], by rw [h1]⟩⟩⟩
      · rcases collision_same_sign_ordered (Or.inr ⟨rfl, hj', hj⟩) hμ.1 hμ.2 (by omega)
          heq.symm (heq ▸ hw) with
          ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, rfl, p, hp, hodd, h1, h2, rfl, rfl, hval⟩
        · norm_num at hbad
        · norm_num at hbad
        · exact Or.inr ⟨rfl, p, hp, hodd,
            Or.inr ⟨heq.trans hval, Or.inl ⟨by rw [h1], by rw [h2]⟩⟩⟩
  refine ⟨fun h0 h4 j j' σ σ' heq hw ↦ ?_, fun h4 j j' σ σ' ↦ ?_, fun h0 j j' σ σ' ↦ ?_⟩
  · by_contra hne
    rcases hmain heq hw (fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  · subst h4; refine ⟨fun ⟨heq, hw, hne⟩ ↦ ?_, fun ⟨p, hp, hev, _, hpair⟩ ↦ ?_⟩
    · rcases hmain heq hw hne with ⟨_, p, hp⟩ | ⟨h0, _⟩
      · exact ⟨p, hp⟩
      · norm_num at h0
    · refine collision_pair_ok (by simpa [muBar_def, hev] using omegaVal_kIdx_neg hp)
        (by simpa [muBar_def, hev] using omegaVal_kPrimeIdx_pos hp) ?_
        (by rw [kPrimeIdx_def]; omega) hpair
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
      rw [omegaStar_def]; nlinarith
  · subst h0; refine ⟨fun ⟨heq, hw, hne⟩ ↦ ?_, fun ⟨p, hp, hodd, hcases⟩ ↦ ?_⟩
    · rcases hmain heq hw hne with ⟨h4, _⟩ | ⟨_, p, hp⟩
      · norm_num at h4
      · exact ⟨p, hp⟩
    · have hnekp : kIdx p ≠ kPrimeIdx p := by rw [kPrimeIdx_def]; omega
      have hpos : omegaStar p ≠ 0 := by
        have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
        rw [omegaStar_def]; nlinarith
      have hmu0 : muBar p = 0 := by simp [muBar_def, Nat.not_even_iff_odd.2 hodd]
      rcases hcases with ⟨_, hpair⟩ | ⟨_, hpair⟩
      · exact collision_pair_ok (hmu0 ▸ omegaVal_kIdx_neg (by omega))
          (hmu0 ▸ omegaVal_kPrimeIdx_pos (by omega)) hpos hnekp hpair
      · exact collision_pair_ok (omegaVal_neg_kIdx_pos hp hodd)
          (omegaVal_neg_kPrimeIdx_neg hp hodd) (neg_ne_zero.2 hpos)
          (fun h ↦ hnekp (neg_inj.1 h)) hpair

/-! ### 2. Eigenspace characterizations and spectral gap (`spettrodiviso0`) -/

private theorem omegaVal_eq_omegaStar_iff {p : ℕ} (hp : 2 ≤ p) {j : ℤ} {σ : Sign} :
    omegaVal j σ (muBar p) = omegaStar p ↔
      (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h1 : (j, σ) = (kIdx p, .neg)
    · exact Or.inl h1
    have hmu : muBar p ∈ Set.Ico (0 : ℝ) (1 / 2) := by
      by_cases hev : Even p <;> simp [muBar_def, hev]; norm_num
    have hp_pos : 0 < omegaStar p := by
      have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
      rw [omegaStar_def]; nlinarith
    have hcol : omegaVal j σ (muBar p) = omegaVal (kIdx p) .neg (muBar p) ∧
        omegaVal j σ (muBar p) ≠ 0 ∧ (j, σ) ≠ (kIdx p, .neg) :=
      ⟨h.trans (omegaVal_kIdx_neg hp).symm, h ▸ hp_pos.ne', h1⟩
    have sq_eq {q : ℕ} (hqp : omegaStar q = omegaStar p) : q = p := by
      exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1
        (by simp only [omegaStar_def] at hqp; linarith : (q : ℝ) ^ 2 = p ^ 2)
    by_cases hev : Even p
    · have hmu4 : muBar p = 1 / 4 := by simp [muBar_def, hev]
      obtain ⟨q, _, _, hqval, hpair⟩ :=
        ((unperturbed_collision hmu).2.1 hmu4 j (kIdx p) σ .neg).1 hcol
      obtain rfl := sq_eq (hqval.symm.trans h)
      exact hpair.elim (fun ⟨_, hbad⟩ ↦ absurd hbad (by simp)) (fun ⟨h2, _⟩ ↦ Or.inr h2)
    · have hmu0 : muBar p = 0 := by simp [muBar_def, hev]
      obtain ⟨q, hq, _, hcases⟩ := ((unperturbed_collision hmu).2.2 hmu0 j (kIdx p) σ .neg).1 hcol
      rcases hcases with ⟨hqval, hpair⟩ | ⟨hqval, _⟩
      · obtain rfl := sq_eq (hqval.symm.trans h)
        exact hpair.elim (fun ⟨_, hbad⟩ ↦ absurd hbad (by simp)) (fun ⟨h2, _⟩ ↦ Or.inr h2)
      · have hq0 : 0 < omegaStar q := by
          have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
          rw [omegaStar_def]; nlinarith
        linarith [hqval.symm.trans h]
  · rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact omegaVal_kIdx_neg hp
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact omegaVal_kPrimeIdx_pos hp

private theorem omegaVal_eq_neg_omegaStar_iff {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {j : ℤ} {σ : Sign} : omegaVal j σ 0 = -omegaStar p ↔
      (j, σ) = (-kIdx p, .pos) ∨ (j, σ) = (-kPrimeIdx p, .neg) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h1 : (j, σ) = (-kIdx p, .pos)
    · exact Or.inl h1
    have hmu : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have hp_pos : 0 < omegaStar p := by
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
      rw [omegaStar_def]; nlinarith
    have hcol : omegaVal j σ 0 = omegaVal (-kIdx p) .pos 0 ∧
        omegaVal j σ 0 ≠ 0 ∧ (j, σ) ≠ (-kIdx p, .pos) :=
      ⟨h.trans (omegaVal_neg_kIdx_pos hp hodd).symm, h ▸ neg_ne_zero.2 hp_pos.ne', h1⟩
    obtain ⟨q, hq, _, hcases⟩ := ((unperturbed_collision hmu).2.2 rfl j (-kIdx p) σ .pos).1 hcol
    rcases hcases with ⟨hqval, _⟩ | ⟨hqval, hpair⟩
    · have hq0 : 0 < omegaStar q := by
        have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
        rw [omegaStar_def]; nlinarith
      linarith [hqval.symm.trans h]
    · have hqp : q = p := by
        exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1
          (by simp only [omegaStar_def] at hqval h; linarith : (q : ℝ) ^ 2 = p ^ 2)
      subst hqp
      exact hpair.elim (fun ⟨_, hbad⟩ ↦ absurd hbad (by simp)) (fun ⟨h2, _⟩ ↦ Or.inr h2)
  · rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact omegaVal_neg_kIdx_pos hp hodd
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact omegaVal_neg_kPrimeIdx_neg hp hodd

private theorem single_coeff_mem_span {j : ℤ} {σ : Sign} {μ ω : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2) (hω : omegaVal j σ μ = ω) (hωne : ω ≠ 0)
    {v : E2} (hv : -v 0 + I * ((j : ℂ) + (μ : ℂ)) * v 1 = I * (ω : ℂ) * v 1) :
    CircleSobolev.single j v ∈ Submodule.span ℂ ({fEig j σ μ} : Set YSpace) := by
  have hOm : 0 < OmegaVal j μ := by
    rw [OmegaVal_def]
    exact Real.sqrt_pos.2 (abs_pos.2 (add_mu_ne_zero_of_omega_ne hμ0 hμ1 (hω.symm ▸ hωne)))
  set r : ℂ := ((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ)
  have hr : r ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_div_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
  have hv0 : v 0 = I * σ.toComplex * (OmegaVal j μ : ℂ) * v 1 := by
    have hdiff : (j : ℝ) + μ - ω = σ.toReal * OmegaVal j μ := by
      simp only [← hω, omegaVal_def]; ring
    have hC : ((j : ℂ) + (μ : ℂ)) - (ω : ℂ) = σ.toComplex * (OmegaVal j μ : ℂ) := by
      have h' := congrArg Complex.ofReal hdiff
      cases σ <;> simpa using h'
    linear_combination -hv + I * v 1 * hC
  have hvec : v = (v 1 / (r * σ.flip.cSqrt)) • fEigVec j σ μ := by
    refine ext_E2 ?_ ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, fEigVec_apply_zero, hv0]
      change _ = (v 1 / (r * _)) * -((r * _) * _)
      cases σ
      · simp; field_simp [hr]; ring_nf; simp [I_sq]
      · simp; field_simp [hr, I_ne_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, fEigVec_apply_one]
      change _ = (v 1 / (r * _)) * (r * _)
      cases σ <;> simp <;> field_simp [hr, I_ne_zero]
  rw [hvec, fEig_def, map_smul, ← fEig_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private theorem eigenspace_eq_span_of_pair {μ ω : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1 / 2)
    (hωne : ω ≠ 0) {q₁ q₂ : ℤ × Sign} (hq1 : omegaVal q₁.1 q₁.2 μ = ω)
    (hq2 : omegaVal q₂.1 q₂.2 μ = ω)
    (huniq : ∀ j σ, omegaVal j σ μ = ω → (j, σ) = q₁ ∨ (j, σ) = q₂) (u : YSpace) :
    L0 μ u = (I * (ω : ℂ)) • inclYX u ↔
      u ∈ Submodule.span ℂ ({fEig q₁.1 q₁.2 μ, fEig q₂.1 q₂.2 μ} : Set YSpace) := by
  let S : Set YSpace := {fEig q₁.1 q₁.2 μ, fEig q₂.1 q₂.2 μ}
  refine ⟨fun heig ↦ ?_, fun hu ↦ ?_⟩
  · have hmode (n : ℤ) :
        (I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 0 + ((|(n : ℝ) + μ| : ℝ) : ℂ) * u.coeff n 1 =
          I * (ω : ℂ) * u.coeff n 0) ∧
        (-u.coeff n 0 + I * ((n : ℂ) + (μ : ℂ)) * u.coeff n 1 = I * (ω : ℂ) * u.coeff n 1) := by
      have hc := congrArg (fun x : XSpace ↦ x.coeff n) heig
      exact ⟨by simpa using congrArg (fun v : E2 ↦ v 0) hc,
        by simpa using congrArg (fun v : E2 ↦ v 1) hc⟩
    have hcoeff_zero (n : ℤ) (hn1 : n ≠ q₁.1) (hn2 : n ≠ q₂.1) : u.coeff n = 0 := by
      obtain ⟨hm0, hm1⟩ := hmode n
      have hu0 : u.coeff n 0 = I * (((n : ℂ) + (μ : ℂ)) - (ω : ℂ)) * u.coeff n 1 := by
        linear_combination -hm1
      rw [hu0] at hm0
      have hfac : ((|(n : ℝ) + μ| : ℝ) - ((n : ℝ) + μ - ω) ^ 2 : ℂ) * u.coeff n 1 = 0 := by
        push_cast
        linear_combination hm0 - (((n : ℂ) + (μ : ℂ) - (ω : ℂ)) ^ 2 * u.coeff n 1) * I_sq
      have hdet : ((|(n : ℝ) + μ| : ℝ) - ((n : ℝ) + μ - ω) ^ 2 : ℂ) ≠ 0 := by
        have hne1 : omegaVal n .pos μ ≠ ω := fun heq ↦
          (huniq n .pos heq).elim (fun h ↦ hn1 (congrArg Prod.fst h))
            (fun h ↦ hn2 (congrArg Prod.fst h))
        have hne2 : omegaVal n .neg μ ≠ ω := fun heq ↦
          (huniq n .neg heq).elim (fun h ↦ hn1 (congrArg Prod.fst h))
            (fun h ↦ hn2 (congrArg Prod.fst h))
        have hreal : |(n : ℝ) + μ| - ((n : ℝ) + μ - ω) ^ 2 ≠ 0 := by
          have hsq : |(n : ℝ) + μ| - ((n : ℝ) + μ - ω) ^ 2 =
              -(ω - omegaVal n .pos μ) * (ω - omegaVal n .neg μ) := by
            simp only [omegaVal_def, OmegaVal_def, Sign.toReal_pos, Sign.toReal_neg]
            linear_combination -Real.sq_sqrt (abs_nonneg ((n : ℝ) + μ))
          rw [hsq]
          exact mul_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 hne1.symm)) (sub_ne_zero.2 hne2.symm)
        exact_mod_cast hreal
      have hu1 : u.coeff n 1 = 0 := (mul_eq_zero.1 hfac).resolve_left hdet
      exact ext_E2 (by simp [hu0, hu1]) (by simp [hu1])
    have hsp1 : CircleSobolev.single q₁.1 (u.coeff q₁.1) ∈ Submodule.span ℂ S :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) <|
        single_coeff_mem_span hμ0 hμ1 hq1 hωne (hmode q₁.1).2
    have hsp2 : CircleSobolev.single q₂.1 (u.coeff q₂.1) ∈ Submodule.span ℂ S :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ rfl)) <|
        single_coeff_mem_span hμ0 hμ1 hq2 hωne (hmode q₂.1).2
    by_cases hqq : q₁.1 = q₂.1
    · have hu_eq : u = CircleSobolev.single q₁.1 (u.coeff q₁.1) :=
        CircleSobolev.ext <| funext fun n ↦ by
          by_cases h1 : n = q₁.1
          · subst h1; simp
          · simp [h1, hcoeff_zero n h1 (hqq ▸ h1)]
      rw [hu_eq]; exact hsp1
    · have hu_eq : u = CircleSobolev.single q₁.1 (u.coeff q₁.1) +
          CircleSobolev.single q₂.1 (u.coeff q₂.1) :=
        CircleSobolev.ext <| funext fun n ↦ by
          by_cases h1 : n = q₁.1
          · subst h1; simp [hqq]
          · by_cases h2 : n = q₂.1
            · subst h2; simp [Ne.symm hqq]
            · simp [h1, h2, hcoeff_zero n h1 h2]
      rw [hu_eq]; exact Submodule.add_mem _ hsp1 hsp2
  · refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, smul_add, hx, hy])
      (fun c x _ hx ↦ by rw [map_smul, map_smul, smul_comm, hx]) hu
    rcases hv with rfl | rfl
    · rw [L0_fEig, hq1]
    · rw [L0_fEig, hq2]

/-- Eigenspace characterization of `i ω_*^{(p)}` for `L_{μ̄_p, 0}` (`thm:unpert.coll`). -/
theorem unperturbed_eigenspace_eq_span {p : ℕ} (hp : 2 ≤ p) (u : YSpace) :
    L0 (muBar p) u = (I * (omegaStar p : ℂ)) • inclYX u ↔
      u ∈ Submodule.span ℂ ({fEig (kIdx p) .neg (muBar p), fEig (kPrimeIdx p) .pos (muBar p)} :
        Set YSpace) := by
  have hmu01 : 0 ≤ muBar p ∧ muBar p < 1 / 2 := by
    by_cases hev : Even p <;> simp [muBar_def, hev]; norm_num
  have hωpos : 0 < omegaStar p := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [omegaStar_def]; nlinarith
  exact eigenspace_eq_span_of_pair hmu01.1 hmu01.2 hωpos.ne' (omegaVal_kIdx_neg hp)
    (omegaVal_kPrimeIdx_pos hp) (fun j σ h ↦ (omegaVal_eq_omegaStar_iff hp).1 h) u

/-- Eigenspace characterization of `-i ω_*^{(p)}` for `L_{0, 0}` and odd `p ≥ 3`
(`thm:unpert.coll`). -/
theorem unperturbed_eigenspace_neg_eq_span {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p) (u : YSpace) :
    L0 0 u = (I * ((-omegaStar p : ℝ) : ℂ)) • inclYX u ↔
      u ∈ Submodule.span ℂ ({fEig (-kIdx p) .pos 0, fEig (-kPrimeIdx p) .neg 0} :
        Set YSpace) := by
  have hωpos : 0 < omegaStar p := by
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
    rw [omegaStar_def]; nlinarith
  exact eigenspace_eq_span_of_pair le_rfl (by norm_num) (neg_ne_zero.2 hωpos.ne')
    (omegaVal_neg_kIdx_pos hp hodd) (omegaVal_neg_kPrimeIdx_neg hp hodd)
    (fun j σ h ↦ (omegaVal_eq_neg_omegaStar_iff hp hodd).1 h) u

/-- Simple eigenspace characterization of `i ω_j^σ(μ)` for `μ ∈ (0, 1/4) ∪ (1/4, 1/2)`
(`thm:unpert.coll`). -/
theorem unperturbed_eigenspace_simple {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) (hμ4 : μ ≠ 1 / 4)
    (j : ℤ) (σ : Sign) (u : YSpace) :
    L0 μ u = (I * (omegaVal j σ μ : ℂ)) • inclYX u ↔
      u ∈ Submodule.span ℂ ({fEig j σ μ} : Set YSpace) := by
  have hωne : omegaVal j σ μ ≠ 0 := by
    intro h0
    have hsq : |(j : ℝ) + μ| = ((j : ℝ) + μ) ^ 2 := by
      have h1 : (j : ℝ) + μ = σ.toReal * OmegaVal j μ := by
        simp only [omegaVal_def] at h0; linarith
      have h2 := congrArg (· ^ 2) h1
      rw [mul_pow, show σ.toReal ^ 2 = 1 by cases σ <;> simp, one_mul,
        OmegaVal_def, Real.sq_sqrt (abs_nonneg _)] at h2
      exact h2.symm
    have hcases : |(j : ℝ) + μ| = 0 ∨ |(j : ℝ) + μ| = 1 := by
      have h2 : |(j : ℝ) + μ| ^ 2 = ((j : ℝ) + μ) ^ 2 := sq_abs _
      rcases mul_eq_zero.1 (by linarith : |(j : ℝ) + μ| * (|(j : ℝ) + μ| - 1) = 0) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    rcases hcases with h | h
    · rw [abs_eq_zero] at h
      have : (j : ℤ) = 0 := by
        by_contra hne
        rcases Int.lt_or_gt_of_ne hne with hlt | hgt
        · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · have : (1 : ℝ) ≤ j := by exact_mod_cast hgt
          linarith
      subst this; simp at h; linarith
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 h with h1 | h1
      · have h2 : (j : ℝ) = 1 - μ := by linarith
        rcases (by omega : j ≤ 0 ∨ 1 ≤ j) with hj | hj
        · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj
          linarith
        · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith
      · have h2 : (j : ℝ) = -1 - μ := by linarith
        rcases (by omega : j ≤ -2 ∨ -1 ≤ j) with hj | hj
        · have : (j : ℝ) ≤ -2 := by exact_mod_cast hj
          linarith
        · have : (-1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith
  have huniq : ∀ j' σ', omegaVal j' σ' μ = omegaVal j σ μ → (j', σ') = (j, σ) := by
    intro j' σ' heq
    have := (unperturbed_collision ⟨hμ0.le, hμ1⟩).1 hμ0.ne' hμ4 j' j σ' σ heq (heq ▸ hωne)
    exact Prod.ext this.1 this.2
  simpa only [Set.pair_eq_singleton] using
    eigenspace_eq_span_of_pair (q₁ := (j, σ)) (q₂ := (j, σ)) hμ0.le hμ1 hωne rfl rfl
      (fun j' σ' h ↦ Or.inl (huniq j' σ' h)) u

/-- Spectral gap separating `i ω_*^{(p)}` from the rest of `σ(L_{μ̄_p, 0})` (`spettrodiviso0`). -/
theorem spectral_gap {p : ℕ} (hp : 2 ≤ p) :
    ∃ r₀ > 0, ∀ (j : ℤ) (σ : Sign), (j, σ) ≠ (kIdx p, .neg) →
      (j, σ) ≠ (kPrimeIdx p, .pos) → 2 * r₀ ≤ |omegaVal j σ (muBar p) - omegaStar p| := by
  set μ := muBar p; set ω := omegaStar p
  have hωpos : 0 < ω := by
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp [ω]; rw [omegaStar_def]; nlinarith
  have habsμ : |μ| ≤ 1 / 4 := by by_cases hev : Even p <;> simp [μ, muBar_def, hev]
  let N : ℕ := Nat.ceil (4 * ω) + 8
  have hlarge {j : ℤ} (hj : (N : ℝ) < |(j : ℝ)|) (σ : Sign) : 1 ≤ |omegaVal j σ μ - ω| := by
    have htriJ : |(j : ℝ)| ≤ |(j : ℝ) + μ| + |μ| := by simpa using abs_add_le ((j : ℝ) + μ) (-μ)
    have hNR : (N : ℝ) = Nat.ceil (4 * ω) + 8 := by push_cast [N]; rfl
    have h4 : 4 ≤ |(j : ℝ) + μ| := by
      have h8 : (8 : ℝ) ≤ N := by exact_mod_cast (by omega : 8 ≤ N)
      linarith [abs_nonneg μ]
    have hsqrt : Real.sqrt |(j : ℝ) + μ| ≤ |(j : ℝ) + μ| / 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have hdiff : |(j : ℝ) + μ| / 2 ≤ |omegaVal j σ μ| := by
      have htri : |(j : ℝ) + μ| ≤ |omegaVal j σ μ| + |σ.toReal * OmegaVal j μ| := by
        simpa [omegaVal_def] using abs_add_le ((j : ℝ) + μ - σ.toReal * OmegaVal j μ)
          (σ.toReal * OmegaVal j μ)
      have hs : |σ.toReal * OmegaVal j μ| = OmegaVal j μ := by
        rw [OmegaVal_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        cases σ <;> simp
      rw [hs, OmegaVal_def] at htri; linarith
    have h1 : ω + 1 ≤ |omegaVal j σ μ| := by linarith [Nat.le_ceil (4 * ω)]
    have h2 : |omegaVal j σ μ| - |ω| ≤ |omegaVal j σ μ - ω| := abs_sub_abs_le_abs_sub _ _
    rw [abs_of_pos hωpos] at h2; linarith
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let T := (S ×ˢ ({Sign.pos, Sign.neg} : Finset Sign)).filter
    (fun q ↦ q ≠ (kIdx p, .neg) ∧ q ≠ (kPrimeIdx p, .pos))
  let vals : Finset ℝ := insert 1 (T.image fun q ↦ |omegaVal q.1 q.2 μ - ω|)
  let m : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hm_pos : 0 < m := (Finset.lt_min'_iff _ _).2 fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hyT; · exact one_pos
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hyT
    have hfq := (Finset.mem_filter.1 hq).2
    exact abs_pos.2 (sub_ne_zero.2 fun heq ↦
      (omegaVal_eq_omegaStar_iff hp).1 heq |>.elim hfq.1 hfq.2)
  refine ⟨m / 2, half_pos hm_pos, fun j σ hj1 hj2 ↦ ?_⟩
  rw [two_mul, add_halves]
  by_cases hjS : j ∈ S
  · exact Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hjS, by cases σ <;> simp⟩, hj1, hj2⟩)))
  · have hNlt : (N : ℝ) < |(j : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hjS
      by_cases hjle : -(N : ℤ) ≤ j
      · exact_mod_cast (by have := hjS hjle; rw [abs_of_nonneg (by omega)]; omega : (N : ℤ) < |j|)
      · exact_mod_cast (by rw [abs_of_neg (by omega)]; omega : (N : ℤ) < |j|)
    exact (Finset.min'_le vals 1 (Finset.mem_insert_self _ _)).trans (hlarge hNlt σ)

end Papers.arxiv_2401_14689

end
