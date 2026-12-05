module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_01319.Defs
public import Papers.arxiv_2412_01319.QuadraticCharacterization
public import Papers.arxiv_2412_01319.QuadraticEquations
public import Papers.arxiv_2412_01319.SolutionBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Bicritical Point and Multicritical Line Duality Classifications

Formalization of duality classifications at $(\tau, \rho) = (\omega, \alpha) =
(e^{2\pi i/3}, -\frac{1}{2} + \frac{3\sqrt{3}}{2}i)$ and along $(\tau, \rho) =
(it, \frac{1}{2} + it)$ ($t > 0$) from Yuma Furuta (`arXiv:2412.01319v1`, Secs. 3.3 & 4)
under standard Lean axioms. Errata (`Furuta2411.tex:878-894, 913-953`): at $(\omega, \alpha)$,
$x^2+xy+y^2=1$ gives $\pm(1,-1)$ not $(1,1)$, $7 \ne 1$ rules out $(0,1)$, and $2\sqrt{7}-1>3$
rules out $(1,1),(2,1),(1,2)$ in Eq. (3.62); on the line, `Prop32Domain ρ` requires
$t > \sqrt{3}/2$ (not $t \ne \sqrt{3}/2$), and $t=1/2$ admits $(1,2)$ and type-$(1,0)$ $(2,1,1,1)$.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup UpperHalfPlane

/-! ### Private Arithmetic and Reduction Helpers -/

private theorem eq_zero_of_sq_eq_prime_mul_sq {p : ℕ} (hp : p.Prime) :
    ∀ a b : ℕ, a ^ 2 = p * b ^ 2 → b = 0 := by
  intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b hab; by_contra hb0
    have hlt : b < a := by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hb0]
    rcases hp.dvd_of_dvd_pow ⟨b ^ 2, hab⟩ with ⟨k, rfl⟩
    have hbk : b ^ 2 = p * k ^ 2 := by nlinarith [hp.pos]
    exact (pow_ne_zero 2 hb0) (by rw [hbk, ih b hlt k hbk]; ring)

private theorem coprime_pair_unique {a b N₁ N₂ W₁ W₂ : ℕ} (hb : 0 < b)
    (hcop_ab : Nat.Coprime a b) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂)
    (h1 : (N₁ : ℝ) / W₁ = (a : ℝ) / b) (h2 : (N₂ : ℝ) / W₂ = (a : ℝ) / b) :
    (N₁, N₂, W₁, W₂) = (a, a, b, b) := by
  have step : ∀ {u v : ℕ}, 0 < v → Nat.Coprime u v → (u : ℝ) / v = (a : ℝ) / b →
      u = a ∧ v = b := by
    intro u v hv hc he
    have hm : u * b = a * v := by
      exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp he
    have hua : u = a := Nat.dvd_antisymm
      (hc.dvd_of_dvd_mul_right ⟨b, by linarith⟩) (hcop_ab.dvd_of_dvd_mul_right ⟨v, by linarith⟩)
    subst hua; rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp only [Nat.coprime_zero_left] at hc hcop_ab; exact ⟨rfl, by omega⟩
    · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hu0 hm.symm⟩
  obtain ⟨rfl, rfl⟩ := step hW₁ hcop₁ h1; obtain ⟨rfl, rfl⟩ := step hW₂ hcop₂ h2; rfl

private theorem coprime_id_id_eq_one {N₁ N₂ W₁ W₂ : ℕ} (hN₁ : 0 < N₁) (hW₁ : 0 < W₁)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂)
    (h₁ : N₂ * W₁ = N₁ * W₂) (h₂ : N₁ * N₂ = W₁ * W₂) : (N₁, N₂, W₁, W₂) = (1, 1, 1, 1) := by
  have hsq : N₂ ^ 2 * (N₁ * W₁) = W₂ ^ 2 * (N₁ * W₁) := by
    calc N₂ ^ 2 * (N₁ * W₁) = (N₂ * W₁) * (N₁ * N₂) := by ring
      _ = (N₁ * W₂) * (W₁ * W₂) := by rw [h₁, h₂]
      _ = W₂ ^ 2 * (N₁ * W₁) := by ring
  have h2 : N₂ = W₂ := by nlinarith [Nat.eq_of_mul_eq_mul_right (mul_pos hN₁ hW₁) hsq]
  subst h2; have hN₂_one : N₂ = 1 := (Nat.coprime_self _).mp hcop₂; subst hN₂_one
  have h1 : W₁ = N₁ := by simpa using h₁
  subst h1; have hW₁_one : W₁ = 1 := (Nat.coprime_self _).mp hcop₁; subst hW₁_one; rfl

private theorem int_mul_eq_one_of_div {A B : ℝ} (hA : A ≠ 0) {k : ℤ}
    (hc : IsIntReal ((B / A) * (k : ℝ))) (h1 : B * (k : ℝ) ^ 2 = A) : k = 1 ∨ k = -1 := by
  obtain ⟨m, hm⟩ := (isIntReal_iff _).mp hc
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast (by
    push_cast; rw [hm]; field_simp [hA]; ring_nf; linarith [h1] : ((k * m : ℤ) : ℝ) = 1))

private theorem not_isIntReal_rat_unit {a b : ℤ} (hb : 0 < b) (hnd : ¬ b ∣ a)
    {k : ℤ} (hk : k = 1 ∨ k = -1) (h : IsIntReal ((a : ℝ) / (b : ℝ) * (k : ℝ))) : False := by
  obtain ⟨m, hm⟩ := (isIntReal_iff _).mp h
  have hmul : b * m = a * k := by exact_mod_cast (by
    push_cast; rw [hm]; field_simp [show (b : ℝ) ≠ 0 by positivity] :
    ((b * m : ℤ) : ℝ) = ((a * k : ℤ) : ℝ))
  rcases hk with rfl | rfl <;> [exact hnd ⟨m, by linarith⟩; exact hnd ⟨-m, by linarith⟩]

private theorem axis_scaled_absurd {A B C : ℝ} (hA : 0 < A) (hB : 0 < B)
    {a b : ℤ} (hb : 0 < b) (hnd1 : ¬ b ∣ a) {c d : ℤ} (hd : 0 < d) (hnd2 : ¬ d ∣ c)
    {x y : ℤ} (hxy : x = 0 ∨ y = 0)
    (hq : A ^ 2 * (x : ℝ) ^ 2 + B ^ 2 * C * (y : ℝ) ^ 2 = A * B)
    (hz : IsIntReal ((c : ℝ) / d * (x : ℝ) - (B / A) * C * (y : ℝ)))
    (hw : IsIntReal ((a : ℝ) / b * (y : ℝ) + (A / B) * (x : ℝ))) : False := by
  rcases hxy with rfl | rfl
  · have h1 : B * C * ((-y : ℤ) : ℝ) ^ 2 = A :=
      mul_left_cancel₀ hB.ne' (by push_cast; linear_combination hq)
    have hy := int_mul_eq_one_of_div hA.ne' (B := B * C) (k := -y)
      (by convert hz using 1; push_cast; ring) h1
    exact not_isIntReal_rat_unit hb hnd1 hy (by convert hw.neg using 1; push_cast; ring)
  · have h1 : A * (x : ℝ) ^ 2 = B := mul_right_cancel₀ hA.ne' (by linear_combination hq)
    have hx := int_mul_eq_one_of_div hB.ne' (B := A) (k := x)
      (by convert hw using 1; push_cast; ring) h1
    exact not_isIntReal_rat_unit hd hnd2 hx (by convert hz using 1; push_cast; ring)

private theorem axis_quad_int_iff {A B C r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hr : IsIntReal (-2 * r)) {x y : ℤ}
    (hxy : (A ^ 2 * (x : ℝ) ^ 2 - 2 * A * B * r * (x : ℝ) * (y : ℝ) +
        B ^ 2 * C * (y : ℝ) ^ 2 = A * B ∧ IsIntReal (-(B / A) * C * (y : ℝ)) ∧
        IsIntReal (-2 * r * (y : ℝ) + (A / B) * (x : ℝ))) → x = 0 ∨ y = 0) :
    (A ^ 2 * (x : ℝ) ^ 2 - 2 * A * B * r * (x : ℝ) * (y : ℝ) + B ^ 2 * C * (y : ℝ) ^ 2 = A * B ∧
        IsIntReal (-(B / A) * C * (y : ℝ)) ∧
        IsIntReal (-2 * r * (y : ℝ) + (A / B) * (x : ℝ))) ↔
      ((x, y) ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ∧ A = B) ∨
      ((x, y) ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) ∧ B * C = A) := by
  have hA0 : A ≠ 0 := hA.ne'; have hB0 : B ≠ 0 := hB.ne'; constructor
  · intro hall; rcases hxy hall with rfl | rfl <;> obtain ⟨hq, hz, hw⟩ := hall
    · have hq' : B ^ 2 * C * (y : ℝ) ^ 2 = A * B := by simpa using hq
      have hy := int_mul_eq_one_of_div hA0 (B := B * C) (k := -y)
        (by convert hz using 1; push_cast; ring)
        (mul_left_cancel₀ hB0 (by push_cast; linear_combination hq'))
      have hy' : y = 1 ∨ y = -1 := by omega
      refine Or.inr ⟨by rcases hy' with rfl | rfl <;> simp, mul_left_cancel₀ hB0 ?_⟩
      rcases hy' with rfl | rfl <;> push_cast at hq' <;> linarith
    · have hq' : A ^ 2 * (x : ℝ) ^ 2 = A * B := by simpa using hq
      have hx := int_mul_eq_one_of_div hB0 (B := A) (k := x) (by convert hw using 1; simp)
        (mul_right_cancel₀ hA0 (by linear_combination hq'))
      refine Or.inl ⟨by rcases hx with rfl | rfl <;> simp, mul_left_cancel₀ hA0 ?_⟩
      rcases hx with rfl | rfl <;> push_cast at hq' <;> linarith
  · rintro (⟨hmem, rfl⟩ | ⟨hmem, hBC⟩) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨by simp; ring, by simp, by simp [div_self hA0, isIntReal_one.neg]⟩
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp; linear_combination B * hBC,
          by convert isIntReal_one.neg using 1; simp; field_simp [hA0]; linarith, by simpa using hr⟩
      · exact ⟨by simp; linear_combination B * hBC,
          by convert isIntReal_one using 1; simp; field_simp [hA0]; linarith,
          by simpa using hr.neg⟩

private theorem eisenstein_quad_int_iff {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (s x y : ℤ) :
    (((B : ℝ) ^ 2 * (x : ℝ) ^ 2 + (s : ℝ) * ((A : ℝ) * (B : ℝ)) * (x : ℝ) * (y : ℝ) +
        (A : ℝ) ^ 2 * (y : ℝ) ^ 2 = (A : ℝ) * (B : ℝ)) ∧
        IsIntReal (-((A : ℝ) / (B : ℝ)) * (y : ℝ)) ∧
        IsIntReal ((s : ℝ) * (y : ℝ) + ((B : ℝ) / (A : ℝ)) * (x : ℝ))) ↔
      A = B ∧ x ^ 2 + s * x * y + y ^ 2 = 1 := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'; constructor
  · rintro ⟨heq, hz, hw⟩
    obtain ⟨mz, hmz⟩ := (isIntReal_iff _).mp hz
    obtain ⟨mw, hmw⟩ := (isIntReal_iff _).mp (by convert hw.sub (isIntReal_intCast (s * y)) using 1)
    let g := Nat.gcd A B; let K₁ := A / g; let K₂ := B / g
    have hg := Nat.gcd_pos_of_pos_left B hA
    have hA_eq : A = K₁ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm
    have hB_eq : B = K₂ * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm
    have hgZ : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hwx : mw * (K₁ : ℤ) = (K₂ : ℤ) * x := mul_right_cancel₀ hgZ (by
      have hc : mw * (A : ℤ) = (B : ℤ) * x :=
        by exact_mod_cast (show (mw : ℝ) * A = B * x by rw [hmw]; push_cast; field_simp; ring)
      rw [hA_eq, hB_eq] at hc; push_cast at hc; linarith)
    have hzy : (-mz) * (K₂ : ℤ) = (K₁ : ℤ) * y := mul_right_cancel₀ hgZ (by
      have hc : (-mz) * (B : ℤ) = (A : ℤ) * y :=
        by exact_mod_cast (show (-mz : ℝ) * B = A * y by rw [hmz]; field_simp)
      rw [hA_eq, hB_eq] at hc; push_cast at hc; linarith)
    have hbez : (K₁ : ℤ) * Int.gcdA K₁ K₂ + (K₂ : ℤ) * Int.gcdB K₁ K₂ = 1 := by
      have hg1 := Int.gcd_eq_gcd_ab (K₁ : ℤ) (K₂ : ℤ)
      have hcop : Int.gcd (K₁ : ℤ) (K₂ : ℤ) = 1 := Nat.coprime_div_gcd_div_gcd hg
      rw [hcop, Nat.cast_one] at hg1; linarith
    obtain ⟨d₁, rfl⟩ : ∃ d₁ : ℤ, x = (K₁ : ℤ) * d₁ := ⟨x * Int.gcdA K₁ K₂ + mw * Int.gcdB K₁ K₂,
      by linear_combination -x * hbez - Int.gcdB K₁ K₂ * hwx⟩
    obtain ⟨d₂, rfl⟩ : ∃ d₂ : ℤ, y = (K₂ : ℤ) * d₂ := ⟨(-mz) * Int.gcdA K₁ K₂ + y * Int.gcdB K₁ K₂,
      by linear_combination -y * hbez - Int.gcdA K₁ K₂ * hzy⟩
    have hK₁ : K₁ ≠ 0 := fun h ↦ by simp [h] at hA_eq; omega
    have hK₂ : K₂ ≠ 0 := fun h ↦ by simp [h] at hB_eq; omega
    have hprod : (K₁ : ℤ) * (K₂ : ℤ) * (d₁ ^ 2 + s * d₁ * d₂ + d₂ ^ 2) = 1 := by
      have hr := heq; rw [hA_eq, hB_eq] at hr; push_cast at hr
      exact_mod_cast mul_right_cancel₀ (by positivity : (K₁ : ℝ) * K₂ * g ^ 2 ≠ 0)
        (by linear_combination hr : ((K₁ : ℝ) * K₂ * ((d₁ : ℝ) ^ 2 + s * d₁ * d₂ + d₂ ^ 2)) *
          (K₁ * K₂ * g ^ 2) = 1 * (K₁ * K₂ * g ^ 2))
    have hK₁_one : (K₁ : ℤ) = 1 :=
      Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg K₁) (by rw [mul_assoc] at hprod; exact hprod)
    rw [hK₁_one, one_mul] at hprod
    have hK₂_one : (K₂ : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg K₂) hprod
    exact ⟨by rw [hA_eq, hB_eq, show K₁ = 1 by exact_mod_cast hK₁_one,
      show K₂ = 1 by exact_mod_cast hK₂_one], by simpa [hK₁_one, hK₂_one] using hprod⟩
  · rintro ⟨rfl, hd⟩
    refine ⟨by linear_combination (A : ℝ) ^ 2 * (by exact_mod_cast hd :
        (x : ℝ) ^ 2 + s * x * y + y ^ 2 = 1),
      by simpa [div_self hA0] using (isIntReal_intCast y).neg,
      by convert isIntReal_intCast (s * y + x) using 1; push_cast; simp [div_self hA0]⟩

private theorem eisenstein_pos_solutions_iff (x y : ℤ) :
    x ^ 2 + x * y + y ^ 2 = 1 ↔
      (x, y) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  constructor
  · intro h
    have hy : -1 ≤ y ∧ y ≤ 1 := by
      have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
      exact ⟨by nlinarith, by nlinarith⟩
    rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl
    · rcases sq_eq_one_iff.mp (by linarith : (2 * x - 1) ^ 2 = 1) with h1 | h1 <;>
        [simp [show x = 1 by omega]; simp [show x = 0 by omega]]
    · rcases sq_eq_one_iff.mp (by linarith : x ^ 2 = 1) with rfl | rfl <;> simp
    · rcases sq_eq_one_iff.mp (by linarith : (2 * x + 1) ^ 2 = 1) with h1 | h1 <;>
        [simp [show x = 0 by omega]; simp [show x = -1 by omega]]
  · intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

private theorem eisenstein_neg_solutions_iff (x y : ℤ) :
    x ^ 2 - x * y + y ^ 2 = 1 ↔
      (x, y) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
  rw [show x ^ 2 - x * y + y ^ 2 = x ^ 2 + x * (-y) + (-y) ^ 2 by ring,
    eisenstein_pos_solutions_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor <;> rintro (⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩) <;>
    omega

private theorem orbifold_ratio_iff {N₁ N₂ W₁ W₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧ b ^ 2 * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) ↔
      (N₁ : ℝ) / (W₁ : ℝ) = b / a ∧ (N₂ : ℝ) / (W₂ : ℝ) = a * b := by
  have hpos : (N₁ : ℝ) ≠ 0 ∧ (N₂ : ℝ) ≠ 0 ∧ (W₁ : ℝ) ≠ 0 ∧ (W₂ : ℝ) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hsq : (a * (N₁ : ℝ)) ^ 2 = (b * W₁) ^ 2 := mul_right_cancel₀
      (by positivity : (N₂ : ℝ) * W₂ ≠ 0) (by linear_combination (N₁ * N₂) * h1 - (N₂ * W₁) * h2)
    have har : a * (N₁ : ℝ) = b * W₁ := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    exact ⟨(div_eq_div_iff hpos.2.2.1 ha.ne').mpr (by linarith),
      (div_eq_iff hpos.2.2.2).mpr
        (mul_right_cancel₀ hpos.2.2.1 (by linear_combination -h1 + (a * W₂) * har))⟩
  · rintro ⟨h1, h2⟩
    rw [div_eq_div_iff hpos.2.2.1 ha.ne'] at h1; rw [div_eq_iff hpos.2.2.2] at h2
    exact ⟨by linear_combination a * W₂ * h1 - W₁ * h2,
      by linear_combination -(b * W₂) * h1 - N₁ * h2⟩

/-! ### Section 3.3: Bicritical Point $(\tau, \rho) = (\omega, \alpha)$ -/

/-- Bicritical Kähler modulus $\alpha = -\frac{1}{2} + \frac{3\sqrt{3}}{2} i \in \mathbb{H}$. -/
noncomputable def bicriticalAlpha : ℍ := ⟨⟨-1 / 2, 3 * Real.sqrt 3 / 2⟩, by positivity⟩

@[simp] theorem bicriticalAlpha_re : bicriticalAlpha.re = -1 / 2 := by
  simp [bicriticalAlpha, UpperHalfPlane.re]

@[simp] theorem bicriticalAlpha_im : bicriticalAlpha.im = 3 * Real.sqrt 3 / 2 := by
  simp [bicriticalAlpha, UpperHalfPlane.im]

/-- Complex coercion of `bicriticalAlpha`. -/
theorem coe_bicriticalAlpha :
    (bicriticalAlpha : ℂ) = (-1 / 2 : ℂ) + ((3 * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- Squared norm $|\alpha|^2 = 7$ of `bicriticalAlpha`. -/
theorem sq_norm_bicriticalAlpha : ‖(bicriticalAlpha : ℂ)‖ ^ 2 = 7 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, bicriticalAlpha_re, bicriticalAlpha_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

@[simp] theorem norm_bicriticalAlpha : ‖(bicriticalAlpha : ℂ)‖ = Real.sqrt 7 := by
  rw [← Real.sqrt_sq (norm_nonneg _), sq_norm_bicriticalAlpha]

/-- Linear relation $3 \omega = \alpha - 1$ at $(\omega, \alpha)$ ($(p, q, t) = (3, 1, -1)$). -/
theorem three_mul_rho_eq_bicriticalAlpha_sub_one :
    ((3 : ℝ) : ℂ) * (UpperHalfPlane.ρ : ℂ) =
      ((1 : ℝ) : ℂ) * (bicriticalAlpha : ℂ) + ((-1 : ℝ) : ℂ) := by
  apply Complex.ext; · simp [UpperHalfPlane.re_ρ]; norm_num
  · simp [UpperHalfPlane.ρ, UpperHalfPlane.coe_im]; ring

/-- Complete solution set $\pm(1, 0), \pm(0, 1), \pm(1, -1)$ of `quadEqTau00 1 1 1 1 ω x y`. -/
theorem quadEqTau00_one_rho_iff (x y : ℤ) :
    quadEqTau00 1 1 1 1 (UpperHalfPlane.ρ : ℂ) x y ↔
      (x, y) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  rw [quadEqTau00_iff, UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ, UpperHalfPlane.norm_ρ,
    ← eisenstein_pos_solutions_iff]; norm_num; exact_mod_cast Iff.rfl

/-- `bicriticalAlpha` lies strictly inside `Prop32Domain`. -/
theorem prop32Domain_bicriticalAlpha : Prop32Domain (bicriticalAlpha : ℂ) := by
  rw [prop32Domain_iff]; right
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, bicriticalAlpha_re, bicriticalAlpha_im]
  exact ⟨by norm_num, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

/-- Integer solutions $(x', y')$ to `quadEqRho00` at $\alpha$ satisfy $x' = 0 \vee y' = 0$. -/
theorem quadEqRho00_bicriticalAlpha_eq_zero_or_eq_zero (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x' y' : ℤ)
    (heq : quadEqRho00 N₁ N₂ W₁ W₂ (bicriticalAlpha : ℂ) x' y') : x' = 0 ∨ y' = 0 :=
  quadEqRho00_eq_zero_or_eq_zero _ prop32Domain_bicriticalAlpha N₁ N₂ W₁ W₂
    hN₁ hN₂ hW₁ hW₂ x' y' heq

/-- Characterization of integral solutions to the $\tau = \omega$ type-$(0, 0)$ system. -/
theorem quadEqTau00_rho_int_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x₀ y₀ : ℤ) :
    (quadEqTau00 N₁ N₂ W₁ W₂ UpperHalfPlane.ρ x₀ y₀ ∧
        IsIntReal (z0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.ρ y₀) ∧
        IsIntReal (w0Type00 N₁ N₂ W₁ W₂ UpperHalfPlane.ρ x₀ y₀)) ↔
      N₁ * W₂ = N₂ * W₁ ∧
        (x₀, y₀) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  have heq := eisenstein_quad_int_iff (mul_pos hN₁ hW₂) (mul_pos hN₂ hW₁) 1 x₀ y₀
  rw [one_mul, eisenstein_pos_solutions_iff] at heq
  rw [quadEqTau00_iff, z0Type00_apply, w0Type00_apply, UpperHalfPlane.coe_re,
    UpperHalfPlane.re_ρ, UpperHalfPlane.norm_ρ,
    show -((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * 1 ^ 2 * (y₀ : ℝ) =
      -(((N₁ * W₂ : ℕ) : ℝ) / ((N₂ * W₁ : ℕ) : ℝ)) * (y₀ : ℝ) by push_cast; ring,
    show -2 * -(1 / 2 : ℝ) * (y₀ : ℝ) + ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) =
      ((1 : ℤ) : ℝ) * (y₀ : ℝ) + (((N₂ * W₁ : ℕ) : ℝ) / ((N₁ * W₂ : ℕ) : ℝ)) * (x₀ : ℝ) by
        push_cast; ring]
  exact (and_congr (by push_cast; constructor <;> intro h <;> linarith) Iff.rfl).trans heq

/-- Characterization of integral solutions to the $\rho = \alpha$ type-$(0, 0)$ system. -/
theorem quadEqRho00_bicriticalAlpha_int_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x'₀ y'₀ : ℤ) :
    (quadEqRho00 N₁ N₂ W₁ W₂ bicriticalAlpha x'₀ y'₀ ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ bicriticalAlpha y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ bicriticalAlpha x'₀ y'₀)) ↔
      ((x'₀, y'₀) ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ∧ N₁ * N₂ = W₁ * W₂) ∨
      ((x'₀, y'₀) ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) ∧ 7 * (W₁ * W₂) = N₁ * N₂) := by
  have hr : IsIntReal (-2 * (bicriticalAlpha : ℂ).re) := by
    rw [UpperHalfPlane.coe_re, bicriticalAlpha_re]; norm_num
  have hiff := axis_quad_int_iff (by positivity : (0 : ℝ) < N₁ * N₂)
    (by positivity : (0 : ℝ) < W₁ * W₂) (C := ‖(bicriticalAlpha : ℂ)‖ ^ 2) hr
    (x := x'₀) (y := y'₀) fun ⟨hq, _⟩ ↦ quadEqRho00_bicriticalAlpha_eq_zero_or_eq_zero N₁ N₂ W₁ W₂
      hN₁ hN₂ hW₁ hW₂ x'₀ y'₀ ((quadEqRho00_iff _ _ _ _ _ _ _).mpr (by linear_combination hq))
  rw [quadEqRho00_iff, z0PrimeType00_apply, w0PrimeType00_apply]
  refine (and_congr (by constructor <;> intro h <;> linear_combination h)
    (and_congr (by constructor <;> intro h <;> simpa [mul_assoc] using h) Iff.rfl)).trans
    (hiff.trans (or_congr (and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl)
      (and_congr_right fun _ ↦ by rw [sq_norm_bicriticalAlpha, mul_comm]; exact_mod_cast Iff.rfl)))

/-- At $(\omega, \alpha)$, coprime orders admit type-$(0, 0)$ self-duality iff $(1, 1, 1, 1)$. -/
theorem bicritical_type00_coprime_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) :
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (UpperHalfPlane.ρ, bicriticalAlpha) ↔
      (N₁, N₂, W₁, W₂) = (1, 1, 1, 1) := by
  rw [thm_3_1]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x₀, y₀, x'₀, y'₀, hqτ, hqρ, hz, hw, hz', hw'⟩
    have hτ := (quadEqTau00_rho_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x₀ y₀).mp ⟨hqτ, hz, hw⟩
    rcases (quadEqRho00_bicriticalAlpha_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x'₀ y'₀).mp
        ⟨hqρ, hz', hw'⟩ with ⟨_, h1⟩ | ⟨_, h7⟩
    · exact coprime_id_id_eq_one hN₁ hW₁ hcop₁ hcop₂ hτ.1.symm h1
    · have hsq : N₂ ^ 2 * (N₁ * W₁) = (7 * W₂ ^ 2) * (N₁ * W₁) := by
        calc N₂ ^ 2 * (N₁ * W₁) = (N₂ * W₁) * (N₁ * N₂) := by ring
          _ = (N₁ * W₂) * (7 * (W₁ * W₂)) := by rw [← hτ.1, ← h7]
          _ = (7 * W₂ ^ 2) * (N₁ * W₁) := by ring
      exact absurd (eq_zero_of_sq_eq_prime_mul_sq (by decide : Nat.Prime 7) N₂ W₂
        (Nat.eq_of_mul_eq_mul_right (mul_pos hN₁ hW₁) hsq)) hW₂.ne'
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hτ := (quadEqTau00_rho_int_iff 1 1 1 1 one_pos one_pos one_pos one_pos 1 0).mpr
      ⟨rfl, by simp⟩
    have hρ := (quadEqRho00_bicriticalAlpha_int_iff 1 1 1 1 one_pos one_pos one_pos one_pos
      1 0).mpr (Or.inl ⟨by simp, rfl⟩)
    exact ⟨1, 0, 1, 0, hτ.1, hρ.1, hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2⟩

/-- Trivial-orbifold type-$(0, 0)$ witnesses at $(\omega, \alpha)$ for all 12 pairs. -/
theorem bicritical_type00_solutions_witness {x₀ y₀ x'₀ y'₀ : ℤ}
    (hxy : (x₀, y₀) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)))
    (hx'y' : (x'₀, y'₀) ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ))) :
    IsIntReal (z0Type00 1 1 1 1 UpperHalfPlane.ρ y₀) ∧
    IsIntReal (w0Type00 1 1 1 1 UpperHalfPlane.ρ x₀ y₀) ∧
    IsIntReal (z0PrimeType00 1 1 1 1 bicriticalAlpha y'₀) ∧
    IsIntReal (w0PrimeType00 1 1 1 1 bicriticalAlpha x'₀ y'₀) ∧
    IsSelfDualModuli 0 0 1 1 1 1 one_pos one_pos one_pos one_pos
      (UpperHalfPlane.ρ, bicriticalAlpha) := by
  have hτ := (quadEqTau00_rho_int_iff 1 1 1 1 one_pos one_pos one_pos one_pos x₀ y₀).mpr ⟨rfl, hxy⟩
  have hρ := (quadEqRho00_bicriticalAlpha_int_iff 1 1 1 1 one_pos one_pos one_pos one_pos
    x'₀ y'₀).mpr (Or.inl ⟨hx'y', rfl⟩)
  obtain ⟨g, g', hmod, _⟩ := thm_3_1_matrix_reconstruction 1 1 1 1 one_pos one_pos one_pos one_pos
    UpperHalfPlane.ρ bicriticalAlpha x₀ y₀ x'₀ y'₀ hτ.1 hρ.1 hτ.2.1 hτ.2.2 hρ.2.1 hρ.2.2
  exact ⟨hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2,
    (isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨g, g', hmod⟩⟩

/-- $(x_0, y_0) = (1, -1)$ at $(\omega, \alpha)$ gives the order-$3$ matrix `mkSL2Z 1 1 (-1) 0`. -/
theorem bicritical_order_three_witness :
    let g₃ : SL(2, ℤ) := mkSL2Z 1 1 (-1) 0 (by norm_num)
    g₃ ^ 3 = -1 ∧ (g₃ : PSL(2, ℤ)) ^ 3 = 1 ∧ g₃ • UpperHalfPlane.ρ = UpperHalfPlane.ρ ∧
      orbifoldModuli 1 1 1 1 one_pos one_pos one_pos one_pos (UpperHalfPlane.ρ, bicriticalAlpha) =
        tDualityModuli 0 0 g₃ 1 (UpperHalfPlane.ρ, bicriticalAlpha) := by
  intro g₃
  have hpow : g₃ ^ 3 = -1 := by
    ext i j; rw [pow_three, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [g₃, Matrix.mul_apply, Fin.sum_univ_two]
  have hpsl : (g₃ : PSL(2, ℤ)) ^ 3 = 1 := by
    rw [pow_three, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← pow_three, hpow,
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  have hsmul : g₃ • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext; rw [coe_sl2z_smul]
    simp only [g₃, mkSL2Z_zero_zero, mkSL2Z_zero_one, mkSL2Z_one_zero, mkSL2Z_one_one,
      Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul]
    rw [div_eq_iff (by simpa using neg_ne_zero.mpr (UpperHalfPlane.ne_zero _))]
    calc (UpperHalfPlane.ρ : ℂ) + 1 = -((UpperHalfPlane.ρ : ℂ) ^ 2) := by
          rw [UpperHalfPlane.ρ_sq]; ring
      _ = (UpperHalfPlane.ρ : ℂ) * (-1 * (UpperHalfPlane.ρ : ℂ) + 0) := by ring
  exact ⟨hpow, hpsl, hsmul, by ext <;> simp [hsmul]⟩

/-- For $(p, q) = (3, 1)$ at $\tau = \omega$, `quadEqTauScaled` forces $x = 0$ or $y = 0$. -/
theorem quadEqTauScaled_bicritical_eq_zero_or_eq_zero (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x y : ℤ)
    (heq : quadEqTauScaled 3 1 N₁ N₂ W₁ W₂ (UpperHalfPlane.ρ : ℂ) x y) : x = 0 ∨ y = 0 := by
  have hbd := quadEqTauScaled_product_bound (by norm_num : (0 : ℝ) < 3)
    N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (UpperHalfPlane.ρ : ℂ) x y heq
  rw [UpperHalfPlane.norm_ρ, UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ] at hbd
  apply int_mul_eq_zero_of_abs_cast_lt_one; norm_num at hbd; rw [abs_mul]; linarith

/-- For $(p, q) = (3, 1)$ at $\rho = \alpha$, `quadEqRhoScaled` forces $x' = 0 \vee y' = 0$. -/
theorem quadEqRhoScaled_bicritical_eq_zero_or_eq_zero (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x' y' : ℤ)
    (heq : quadEqRhoScaled 3 1 N₁ N₂ W₁ W₂ (bicriticalAlpha : ℂ) x' y') : x' = 0 ∨ y' = 0 := by
  have hbd := quadEqRhoScaled_product_bound (by norm_num : (0 : ℝ) < 1)
    N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (bicriticalAlpha : ℂ) x' y' heq
  rw [norm_bicriticalAlpha, UpperHalfPlane.coe_re, bicriticalAlpha_re] at hbd
  have hsqrt : (2 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact int_mul_eq_zero_of_abs_cast_lt_one (by nlinarith [abs_nonneg (x' * y' : ℝ)])

/-- Coprime parameters $(3, 1, 1, 1)$ and $(1, 3, 1, 1)$ solve the $(3, 1)$-scaled equations. -/
theorem bicritical_scaled_quadEq_coprime_solutions :
    quadEqTauScaled 3 1 3 1 1 1 (UpperHalfPlane.ρ : ℂ) 1 0 ∧
    quadEqRhoScaled 3 1 3 1 1 1 (bicriticalAlpha : ℂ) 1 0 ∧
    quadEqTauScaled 3 1 1 3 1 1 (UpperHalfPlane.ρ : ℂ) 0 1 ∧
    quadEqRhoScaled 3 1 1 3 1 1 (bicriticalAlpha : ℂ) 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [quadEqTauScaled_iff, quadEqRhoScaled_iff, UpperHalfPlane.norm_ρ] <;> norm_num

/-- No positive orbifold orders admit type-$(1, 0)$ self-duality at $(\omega, \alpha)$. -/
theorem not_isSelfDualModuli_one_zero_bicritical (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    ¬ IsSelfDualModuli 1 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (UpperHalfPlane.ρ, bicriticalAlpha) := by
  intro hself
  rw [thm_3_2 3 1 (-1) (by norm_num) one_ne_zero N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
    UpperHalfPlane.ρ bicriticalAlpha three_mul_rho_eq_bicriticalAlpha_sub_one] at hself
  rcases hself with ⟨_, _, x'₀, y'₀, _, hqρ, _, _, hz', hw'⟩
  have hxy := quadEqRhoScaled_bicritical_eq_zero_or_eq_zero N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
    x'₀ y'₀ hqρ
  rw [quadEqRhoScaled_iff, sq_norm_bicriticalAlpha] at hqρ
  rw [z0PrimeType10_apply, sq_norm_bicriticalAlpha] at hz'
  rw [w0PrimeType10_apply, UpperHalfPlane.coe_re, UpperHalfPlane.re_ρ] at hw'
  exact axis_scaled_absurd (by positivity : (0 : ℝ) < N₁ * N₂)
    (by positivity : (0 : ℝ) < 3 * (W₁ * W₂)) (C := 7 / 9) (by norm_num)
    (by decide : ¬ (3 : ℤ) ∣ 2) (by norm_num) (by decide : ¬ (3 : ℤ) ∣ 1) hxy
    (by rcases hxy with rfl | rfl <;> linear_combination hqρ)
    (by convert hz' using 1; push_cast; ring) (by convert hw' using 1; push_cast; ring)

/-! ### Section 4: Multicritical Line $(\tau, \rho) = (it, \frac{1}{2} + it)$ ($t > 0$) -/

/-- Complex modulus $\tau(t) = i t \in \mathbb{H}$ on the multicritical line ($t > 0$). -/
noncomputable def multicriticalTau (t : ℝ) (ht : 0 < t) : ℍ := ⟨⟨0, t⟩, ht⟩

/-- Kähler modulus $\rho(t) = \frac{1}{2} + i t \in \mathbb{H}$ on the multicritical line. -/
noncomputable def multicriticalRho (t : ℝ) (ht : 0 < t) : ℍ := ⟨⟨1 / 2, t⟩, ht⟩

@[simp] theorem multicriticalTau_re (t : ℝ) (ht : 0 < t) : (multicriticalTau t ht).re = 0 := by
  simp [multicriticalTau, UpperHalfPlane.re]

@[simp] theorem multicriticalTau_im (t : ℝ) (ht : 0 < t) : (multicriticalTau t ht).im = t := by
  simp [multicriticalTau, UpperHalfPlane.im]

/-- Complex coercion of `multicriticalTau`. -/
theorem coe_multicriticalTau (t : ℝ) (ht : 0 < t) :
    (multicriticalTau t ht : ℂ) = (t : ℂ) * Complex.I := by apply Complex.ext <;> simp

@[simp] theorem norm_multicriticalTau (t : ℝ) (ht : 0 < t) :
    ‖(multicriticalTau t ht : ℂ)‖ = t := by rw [coe_multicriticalTau]; simp [abs_of_pos ht]

@[simp] theorem multicriticalRho_re (t : ℝ) (ht : 0 < t) :
    (multicriticalRho t ht).re = 1 / 2 := by simp [multicriticalRho, UpperHalfPlane.re]

@[simp] theorem multicriticalRho_im (t : ℝ) (ht : 0 < t) : (multicriticalRho t ht).im = t := by
  simp [multicriticalRho, UpperHalfPlane.im]

/-- Complex coercion of `multicriticalRho`. -/
theorem coe_multicriticalRho (t : ℝ) (ht : 0 < t) :
    (multicriticalRho t ht : ℂ) = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- Squared norm $|\rho(t)|^2 = \frac{1 + 4 t^2}{4}$ along the multicritical line. -/
theorem sq_norm_multicriticalRho (t : ℝ) (ht : 0 < t) :
    ‖(multicriticalRho t ht : ℂ)‖ ^ 2 = (1 + 4 * t ^ 2) / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, multicriticalRho_re,
    multicriticalRho_im]; ring

/-- Linear relation $\tau(t) = \rho(t) - \frac{1}{2}$ with $(p, q, t_{\mathrm{rel}}) =
(1, 1, -1/2)$. -/
theorem coe_multicriticalTau_eq_sub_one_half (t : ℝ) (ht : 0 < t) :
    ((1 : ℝ) : ℂ) * (multicriticalTau t ht : ℂ) =
      ((1 : ℝ) : ℂ) * (multicriticalRho t ht : ℂ) + ((-1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; norm_num

/-- Characterization of `Prop32Domain` for $\tau(t) = i t$: $1/2 < t$. -/
theorem prop32Domain_multicriticalTau_iff (t : ℝ) (ht : 0 < t) :
    Prop32Domain (multicriticalTau t ht : ℂ) ↔ 1 / 2 < t := by
  rw [prop32Domain_iff]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, multicriticalTau_re,
    multicriticalTau_im, le_refl, zero_add, true_and, lt_self_iff_false, false_and, or_false]
  constructor <;> intro h <;> nlinarith

/-- Characterization of `Prop32Domain` for $\rho(t) = \frac{1}{2} + i t$: $\sqrt{3}/2 < t$. -/
theorem prop32Domain_multicriticalRho_iff (t : ℝ) (ht : 0 < t) :
    Prop32Domain (multicriticalRho t ht : ℂ) ↔ Real.sqrt 3 / 2 < t := by
  rw [prop32Domain_iff]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, multicriticalRho_re,
    multicriticalRho_im, show ¬ (1 / 2 : ℝ) < 0 by norm_num, false_and, or_false,
    show (0 : ℝ) ≤ 1 / 2 by norm_num, true_and]
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor <;> intro h <;> nlinarith [Real.sqrt_nonneg 3]

/-- At $t = 1/2$, $(1, 2)$ solves `quadEqRho00 1 1 1 1` with $(z'_0, w'_0) = (-1, -1)$. -/
theorem quadEqRho00_multicriticalRho_half_one_two :
    quadEqRho00 1 1 1 1 (multicriticalRho (1 / 2) (by norm_num) : ℂ) 1 2 ∧
    IsIntReal (z0PrimeType00 1 1 1 1 (multicriticalRho (1 / 2) (by norm_num)) 2) ∧
    IsIntReal (w0PrimeType00 1 1 1 1 (multicriticalRho (1 / 2) (by norm_num)) 1 2) := by
  refine ⟨by simp [quadEqRho00_iff, sq_norm_multicriticalRho]; norm_num, ?_, ?_⟩
  · rw [z0PrimeType00_apply, sq_norm_multicriticalRho]; norm_num; exact isIntReal_one.neg
  · rw [w0PrimeType00_apply, UpperHalfPlane.coe_re, multicriticalRho_re]; norm_num
    exact isIntReal_one.neg

/-- For ALL $t > 0$, integrality of $(z_0, w_0)$ forces $x_0 = 0$ or $y_0 = 0$ at $\tau = i t$. -/
theorem multicriticalTau_eq_zero_or_eq_zero_of_int (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (x₀ y₀ : ℤ)
    (hq : quadEqTau00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) x₀ y₀)
    (hz : IsIntReal (z0Type00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) y₀))
    (hw : IsIntReal (w0Type00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) x₀ y₀)) : x₀ = 0 ∨ y₀ = 0 := by
  have hA : (0 : ℝ) < N₂ * W₁ := by positivity
  have hB : (0 : ℝ) < N₁ * W₂ := by positivity
  rw [quadEqTau00_iff, UpperHalfPlane.coe_re, multicriticalTau_re, norm_multicriticalTau] at hq
  obtain ⟨mz, hmz⟩ := (isIntReal_iff _).mp hz; obtain ⟨mw, hmw⟩ := (isIntReal_iff _).mp hw
  have ha : (mw : ℝ) = ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) := by
    rw [hmw, w0Type00_apply, UpperHalfPlane.coe_re, multicriticalTau_re]; ring
  have hb : (-mz : ℝ) = ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * t ^ 2 * (y₀ : ℝ) := by
    rw [hmz, z0Type00_apply, norm_multicriticalTau]; ring
  have hsum : x₀ * mw + y₀ * (-mz) = 1 := by exact_mod_cast (by
    push_cast; rw [ha, hb]; field_simp [hA.ne', hB.ne'] at hq ⊢; linarith :
    ((x₀ * mw + y₀ * (-mz) : ℤ) : ℝ) = 1)
  have hxa : 0 ≤ x₀ * mw := by exact_mod_cast (by
    push_cast; rw [ha]; nlinarith [show 0 ≤ ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) ^ 2 by
      positivity] : (0 : ℝ) ≤ ((x₀ * mw : ℤ) : ℝ))
  have hyb : 0 ≤ y₀ * (-mz) := by exact_mod_cast (by
    push_cast; rw [hb]; nlinarith [show 0 ≤ ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * t ^ 2 *
      (y₀ : ℝ) ^ 2 by positivity] : (0 : ℝ) ≤ ((y₀ * (-mz) : ℤ) : ℝ))
  rcases (by omega : x₀ * mw = 0 ∨ y₀ * (-mz) = 0) with h | h
  · left; exact_mod_cast sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
      ((N₂ * W₁ : ℝ) / (N₁ * W₂ : ℝ)) * (x₀ : ℝ) ^ 2 = 0 by
      have h0 : ((x₀ * mw : ℤ) : ℝ) = 0 := by exact_mod_cast h
      push_cast at h0; rw [ha] at h0; linear_combination h0)).resolve_left (by positivity))
  · right; exact_mod_cast sq_eq_zero_iff.mp ((mul_eq_zero.mp (show
      ((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ)) * t ^ 2 * (y₀ : ℝ) ^ 2 = 0 by
      have h0 : ((y₀ * (-mz) : ℤ) : ℝ) = 0 := by exact_mod_cast h
      push_cast at h0; rw [hb] at h0; linear_combination h0)).resolve_left (by positivity))

/-- Characterization of integral solutions to the $\tau(t) = it$ type-$(0, 0)$ system ($t > 0$). -/
theorem quadEqTau00_multicriticalTau_int_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (x₀ y₀ : ℤ) :
    (quadEqTau00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) x₀ y₀ ∧
        IsIntReal (z0Type00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) y₀) ∧
        IsIntReal (w0Type00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) x₀ y₀)) ↔
      ((x₀, y₀) ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ∧ N₂ * W₁ = N₁ * W₂) ∨
      ((x₀, y₀) ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) ∧
        t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ)) := by
  have hiff := axis_quad_int_iff (by positivity : (0 : ℝ) < N₂ * W₁)
    (by positivity : (0 : ℝ) < N₁ * W₂) (C := t ^ 2) (by simp : IsIntReal (-2 * (0 : ℝ)))
    (x := x₀) (y := y₀) fun ⟨hq, hz, hw⟩ ↦ multicriticalTau_eq_zero_or_eq_zero_of_int N₁ N₂ W₁ W₂
      hN₁ hN₂ hW₁ hW₂ t ht x₀ y₀ ((quadEqTau00_iff _ _ _ _ _ _ _).mpr (by
        rw [UpperHalfPlane.coe_re, multicriticalTau_re, norm_multicriticalTau]
        linear_combination hq))
      (by rw [z0Type00_apply, norm_multicriticalTau]; simpa [mul_assoc] using hz)
      (by rw [w0Type00_apply, UpperHalfPlane.coe_re, multicriticalTau_re]; simpa using hw)
  rw [quadEqTau00_iff, z0Type00_apply, w0Type00_apply, UpperHalfPlane.coe_re,
    multicriticalTau_re, norm_multicriticalTau]
  refine (and_congr (by constructor <;> intro h <;> linear_combination h)
    (and_congr (by constructor <;> intro h <;> simpa [mul_assoc] using h)
      (by constructor <;> intro h <;> simpa using h))).trans
    (hiff.trans (or_congr (and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl)
      (and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith)))

/-- $\tau(t) = it$ branch $(x, y) = (1, 0)$ yields $N_2 W_1 = N_1 W_2$. -/
theorem quadEqTau00_multicriticalTau_one_zero (N₁ N₂ W₁ W₂ : ℕ) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁)
    (t : ℝ) (ht : 0 < t) :
    quadEqTau00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) 1 0 ↔ N₂ * W₁ = N₁ * W₂ := by
  rw [quadEqTau00_iff]; simp only [Int.cast_one, one_pow, mul_one, Int.cast_zero, mul_zero,
    zero_pow two_ne_zero, sub_zero, add_zero]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (mul_pos hN₂ hW₁) (by exact_mod_cast (by
      linarith : ((N₂ * W₁) * (N₂ * W₁) : ℝ) = (N₂ * W₁) * (N₁ * W₂))),
    fun h ↦ by have hr : (N₂ * W₁ : ℝ) = N₁ * W₂ := by exact_mod_cast h
               linear_combination (N₂ * W₁ : ℝ) * hr⟩

/-- $\tau(t) = it$ branch $(x, y) = (0, 1)$ yields $t^2 N_1 W_2 = N_2 W_1$. -/
theorem quadEqTau00_multicriticalTau_zero_one (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hW₂ : 0 < W₂)
    (t : ℝ) (ht : 0 < t) :
    quadEqTau00 N₁ N₂ W₁ W₂ (multicriticalTau t ht) 0 1 ↔
      t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) := by
  rw [quadEqTau00_iff, norm_multicriticalTau]; simp only [Int.cast_zero, zero_pow two_ne_zero,
    mul_zero, Int.cast_one, one_pow, mul_one, sub_zero, zero_add]
  exact ⟨fun h ↦ mul_left_cancel₀ (by positivity : (N₁ * W₂ : ℝ) ≠ 0) (by linear_combination h),
    fun h ↦ by linear_combination (N₁ * W₂ : ℝ) * h⟩

/-- $\rho(t) = \frac{1}{2} + it$ branch $(x', y') = (1, 0)$ yields $N_1 N_2 = W_1 W_2$. -/
theorem quadEqRho00_multicriticalRho_one_zero (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (t : ℝ) (ht : 0 < t) :
    quadEqRho00 N₁ N₂ W₁ W₂ (multicriticalRho t ht) 1 0 ↔ N₁ * N₂ = W₁ * W₂ := by
  rw [quadEqRho00_iff]; simp only [Int.cast_one, one_pow, mul_one, Int.cast_zero, mul_zero,
    zero_pow two_ne_zero, sub_zero, add_zero]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (mul_pos hN₁ hN₂) (by exact_mod_cast (by
      linarith : ((N₁ * N₂) * (N₁ * N₂) : ℝ) = (N₁ * N₂) * (W₁ * W₂))),
    fun h ↦ by have hr : (N₁ * N₂ : ℝ) = W₁ * W₂ := by exact_mod_cast h
               linear_combination (N₁ * N₂ : ℝ) * hr⟩

/-- $\rho(t) = \frac{1}{2} + it$ branch $(x', y') = (0, 1)$ yields
$\frac{1 + 4t^2}{4} W_1 W_2 = N_1 N_2$. -/
theorem quadEqRho00_multicriticalRho_zero_one (N₁ N₂ W₁ W₂ : ℕ) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (t : ℝ) (ht : 0 < t) :
    quadEqRho00 N₁ N₂ W₁ W₂ (multicriticalRho t ht) 0 1 ↔
      ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ) := by
  rw [quadEqRho00_iff, sq_norm_multicriticalRho]; simp only [Int.cast_zero, zero_pow two_ne_zero,
    mul_zero, Int.cast_one, one_pow, mul_one, sub_zero, zero_add]
  exact ⟨fun h ↦ mul_left_cancel₀ (by positivity : (W₁ * W₂ : ℝ) ≠ 0) (by linear_combination h),
    fun h ↦ by linear_combination (W₁ * W₂ : ℝ) * h⟩

/-- Characterization of integral solutions to the $\rho(t) = \frac{1}{2} + it$ type-$(0, 0)$
system for $t > \sqrt{3}/2$. -/
theorem quadEqRho00_multicriticalRho_int_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (hgt : Real.sqrt 3 / 2 < t)
    (x'₀ y'₀ : ℤ) :
    (quadEqRho00 N₁ N₂ W₁ W₂ (multicriticalRho t ht) x'₀ y'₀ ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ (multicriticalRho t ht) y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ (multicriticalRho t ht) x'₀ y'₀)) ↔
      ((x'₀, y'₀) ∈ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) ∧ N₁ * N₂ = W₁ * W₂) ∨
      ((x'₀, y'₀) ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)) ∧
        ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) := by
  have hr : IsIntReal (-2 * (multicriticalRho t ht : ℂ).re) := by
    rw [UpperHalfPlane.coe_re, multicriticalRho_re]; norm_num; exact isIntReal_one.neg
  have hiff := axis_quad_int_iff (by positivity : (0 : ℝ) < N₁ * N₂)
    (by positivity : (0 : ℝ) < W₁ * W₂) (C := ‖(multicriticalRho t ht : ℂ)‖ ^ 2) hr
    (x := x'₀) (y := y'₀) fun ⟨hq, _⟩ ↦ quadEqRho00_eq_zero_or_eq_zero _
      ((prop32Domain_multicriticalRho_iff t ht).mpr hgt) N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x'₀ y'₀
      ((quadEqRho00_iff _ _ _ _ _ _ _).mpr (by linear_combination hq))
  rw [quadEqRho00_iff, z0PrimeType00_apply, w0PrimeType00_apply]
  refine (and_congr (by constructor <;> intro h <;> linear_combination h)
    (and_congr (by constructor <;> intro h <;> simpa [mul_assoc] using h) Iff.rfl)).trans
    (hiff.trans (or_congr (and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl)
      (and_congr_right fun _ ↦ by rw [sq_norm_multicriticalRho, mul_comm])))

/-- At $t = \sqrt{3}/2$, integral solutions of the $\rho$-system satisfy $N_1 N_2 = W_1 W_2$ and
admit the extra non-axis pairs $\pm(1, 1)$. -/
theorem quadEqRho00_multicriticalRho_sqrt_three_div_two_int_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (x'₀ y'₀ : ℤ) :
    (quadEqRho00 N₁ N₂ W₁ W₂ (multicriticalRho (Real.sqrt 3 / 2) (by positivity)) x'₀ y'₀ ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂
          (multicriticalRho (Real.sqrt 3 / 2) (by positivity)) y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂
          (multicriticalRho (Real.sqrt 3 / 2) (by positivity)) x'₀ y'₀)) ↔
      N₁ * N₂ = W₁ * W₂ ∧
        (x'₀, y'₀) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
  have hnorm : ‖(multicriticalRho (Real.sqrt 3 / 2) (by positivity) : ℂ)‖ ^ 2 = 1 := by
    rw [sq_norm_multicriticalRho, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have heq := eisenstein_quad_int_iff (mul_pos hW₁ hW₂) (mul_pos hN₁ hN₂) (-1) x'₀ y'₀
  simp only [neg_mul, one_mul, ← sub_eq_add_neg, eisenstein_neg_solutions_iff] at heq
  rw [eq_comm (a := W₁ * W₂)] at heq
  rw [quadEqRho00_iff, z0PrimeType00_apply, w0PrimeType00_apply, UpperHalfPlane.coe_re,
    multicriticalRho_re, hnorm,
    show ((N₁ * N₂ : ℝ) ^ 2 * (x'₀ : ℝ) ^ 2 - 2 * (N₁ * N₂ * W₁ * W₂ : ℝ) * (1 / 2) * x'₀ * y'₀ +
        (W₁ * W₂ : ℝ) ^ 2 * 1 * (y'₀ : ℝ) ^ 2 = (N₁ * N₂ * W₁ * W₂ : ℝ)) ↔
      (((N₁ * N₂ : ℕ) : ℝ) ^ 2 * (x'₀ : ℝ) ^ 2 + ((-1 : ℤ) : ℝ) *
        (((W₁ * W₂ : ℕ) : ℝ) * ((N₁ * N₂ : ℕ) : ℝ)) * (x'₀ : ℝ) * (y'₀ : ℝ) +
        ((W₁ * W₂ : ℕ) : ℝ) ^ 2 * (y'₀ : ℝ) ^ 2 = ((W₁ * W₂ : ℕ) : ℝ) * ((N₁ * N₂ : ℕ) : ℝ)) by
      push_cast; constructor <;> intro h <;> linarith,
    show -((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ)) * 1 * (y'₀ : ℝ) =
      -((((W₁ * W₂ : ℕ) : ℝ) / ((N₁ * N₂ : ℕ) : ℝ)) * (y'₀ : ℝ)) by push_cast; ring,
    show -2 * (1 / 2 : ℝ) * (y'₀ : ℝ) + ((N₁ * N₂ : ℝ) / (W₁ * W₂ : ℝ)) * (x'₀ : ℝ) =
      ((-1 : ℤ) : ℝ) * (y'₀ : ℝ) + (((N₁ * N₂ : ℕ) : ℝ) / ((W₁ * W₂ : ℕ) : ℝ)) * (x'₀ : ℝ) by
        push_cast; ring]
  exact heq

/-! ### Branch Classifications on the Multicritical Line -/

/-- Branch 1 (`id/id`): coprime positive orders solve `id/id` iff `(1, 1, 1, 1)`. -/
theorem multicritical_id_id_coprime_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (_hW₂ : 0 < W₂) (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) :
    (N₂ * W₁ = N₁ * W₂ ∧ N₁ * N₂ = W₁ * W₂) ↔ (N₁, N₂, W₁, W₂) = (1, 1, 1, 1) :=
  ⟨fun ⟨h1, h2⟩ ↦ coprime_id_id_eq_one hN₁ hW₁ hcop₁ hcop₂ h1 h2,
   fun h ↦ by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp⟩

/-- Branch 1 (`id/id`): $(1, 1, 1, 1)$ gives type-$(0, 0)$ self-duality for all $t > 0$. -/
theorem isSelfDualModuli_multicritical_id_id (t : ℝ) (ht : 0 < t) :
    IsSelfDualModuli 0 0 1 1 1 1 one_pos one_pos one_pos one_pos
      (multicriticalTau t ht, multicriticalRho t ht) :=
  (isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨1, 1,
    (trivial_orbifold_solution (multicriticalTau t ht) (multicriticalRho t ht)).2.2.2.2.2.2.2⟩

/-- Branch 2 (`S/id`): $t^2 N_1 W_2 = N_2 W_1$ and $N_1 N_2 = W_1 W_2$ iff
$W_1 / N_1 = t$ and $N_2 / W_2 = t$. -/
theorem multicritical_S_id_ratios_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) :
    (t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧ N₁ * N₂ = W₁ * W₂) ↔
      (W₁ : ℝ) / (N₁ : ℝ) = t ∧ (N₂ : ℝ) / (W₂ : ℝ) = t := by
  have h := orbifold_ratio_iff hN₁ hN₂ hW₁ hW₂ ht one_pos
  simp only [one_pow, one_mul, mul_one, ← inv_eq_one_div, ← inv_div (W₁ : ℝ) N₁,
    _root_.inv_inj] at h
  exact (and_congr_right fun _ ↦
    (by exact_mod_cast eq_comm : N₁ * N₂ = W₁ * W₂ ↔ (W₁ : ℝ) * W₂ = N₁ * N₂)).trans h

/-- Branch 2 (`S/id`): for $t = a / b$ ($\gcd(a, b) = 1$), coprime orders solve `S/id` iff
$(N_1, N_2, W_1, W_2) = (b, a, a, b)$. -/
theorem multicritical_S_id_unique_params (a b N₁ N₂ W₁ W₂ : ℕ) (_ha : 0 < a) (hb : 0 < b)
    (hcop_ab : Nat.Coprime a b) (hN₁ : 0 < N₁) (_hN₂ : 0 < N₂) (_hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) :
    let t : ℝ := (a : ℝ) / (b : ℝ)
    (t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧ N₁ * N₂ = W₁ * W₂) ↔
      (N₁, N₂, W₁, W₂) = (b, a, a, b) := by
  intro t
  rw [multicritical_S_id_ratios_iff N₁ N₂ W₁ W₂ hN₁ _hN₂ _hW₁ hW₂ t (by positivity)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hq := coprime_pair_unique hb hcop_ab hN₁ hW₂ hcop₁.symm hcop₂ h1 h2
    simp only [Prod.mk.injEq] at hq; rcases hq with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- Orbifold action equals `tDualityModuli 0 0 S 1` at $(b, a, a, b)$ and $t = a / b$. -/
theorem orbifoldModuli_multicritical_eq_S_id (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let t : ℝ := (a : ℝ) / (b : ℝ)
    let ht : 0 < t := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
    orbifoldModuli b a a b hb ha ha hb (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 ModularGroup.S 1 (multicriticalTau t ht, multicriticalRho t ht) := by
  intro t ht; have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  ext
  · simp only [coe_orbifoldModuli_fst, tDualityModuli_apply, applyZ2Moduli_zero_zero,
      ModularGroup.coe_S_smul, coe_multicriticalTau]
    push_cast [t]; field_simp [haC, hbC]; rw [Complex.I_sq]
  · simp only [coe_orbifoldModuli_snd, tDualityModuli_apply, applyZ2Moduli_zero_zero, one_smul]
    push_cast; field_simp [haC, hbC]

/-- Branch 2 (`S/id`): self-duality holds for $(b, a, a, b)$ at $t = a / b$. -/
theorem isSelfDualModuli_multicritical_S_id (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let t : ℝ := (a : ℝ) / (b : ℝ)
    let ht : 0 < t := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
    IsSelfDualModuli 0 0 b a a b hb ha ha hb (multicriticalTau t ht, multicriticalRho t ht) :=
  (isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨ModularGroup.S, 1, orbifoldModuli_multicritical_eq_S_id a b ha hb⟩

/-- Branch 3 (`id / S * T⁻¹`): $N_2 W_1 = N_1 W_2$ and $\frac{1 + 4 t^2}{4} W_1 W_2 = N_1 N_2$
iff $N_1 / W_1 = N_2 / W_2 = \frac{\sqrt{1 + 4 t^2}}{2}$. -/
theorem multicritical_id_S_ratios_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) :
    (N₂ * W₁ = N₁ * W₂ ∧ ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) ↔
      (N₁ : ℝ) / (W₁ : ℝ) = Real.sqrt (1 + 4 * t ^ 2) / 2 ∧
      (N₂ : ℝ) / (W₂ : ℝ) = Real.sqrt (1 + 4 * t ^ 2) / 2 := by
  have h := orbifold_ratio_iff hN₁ hN₂ hW₁ hW₂ one_pos
    (by positivity : 0 < Real.sqrt (1 + 4 * t ^ 2) / 2)
  rw [one_pow, one_mul, one_mul, div_one, div_pow, Real.sq_sqrt (by positivity)] at h
  norm_num at h
  exact (and_congr_left fun _ ↦
    (by exact_mod_cast eq_comm : N₂ * W₁ = N₁ * W₂ ↔ (N₁ : ℝ) * W₂ = N₂ * W₁)).trans h

/-- Branch 3 (`id / S * T⁻¹`): when $\frac{\sqrt{1 + 4 t^2}}{2} = \frac{a}{b}$ ($\gcd(a, b) = 1$),
coprime orbifold orders are uniquely $(a, a, b, b)$. -/
theorem multicritical_id_S_unique_params (a b N₁ N₂ W₁ W₂ : ℕ) (_ha : 0 < a) (hb : 0 < b)
    (hcop_ab : Nat.Coprime a b) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) (t : ℝ) (ht : 0 < t)
    (hs : Real.sqrt (1 + 4 * t ^ 2) / 2 = (a : ℝ) / (b : ℝ)) :
    (N₂ * W₁ = N₁ * W₂ ∧ ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) ↔
      (N₁, N₂, W₁, W₂) = (a, a, b, b) := by
  rw [multicritical_id_S_ratios_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht, hs]
  exact ⟨fun ⟨h1, h2⟩ ↦ coprime_pair_unique hb hcop_ab hW₁ hW₂ hcop₁ hcop₂ h1 h2,
    fun h ↦ by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩

private theorem multicritical_S_T_inv_witness {N₁ N₂ W₁ W₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (g₁ : SL(2, ℤ))
    (h1 : (orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht)).1 = g₁ • multicriticalTau t ht)
    (h2 : ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) :
    orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 g₁ (ModularGroup.S * ModularGroup.T⁻¹)
        (multicriticalTau t ht, multicriticalRho t ht) ∧
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht) := by
  have heq : orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 g₁ (ModularGroup.S * ModularGroup.T⁻¹)
        (multicriticalTau t ht, multicriticalRho t ht) := by
    refine Prod.ext (by simpa [tDualityModuli_apply] using h1) (UpperHalfPlane.ext ?_)
    simp only [coe_orbifoldModuli_snd, tDualityModuli_apply, applyZ2Moduli_zero_zero, mul_smul,
      ModularGroup.coe_S_smul, ← zpow_neg_one, ModularGroup.coe_T_zpow_smul_eq,
      coe_multicriticalRho]
    have h2C : ((1 + 4 * (t : ℂ) ^ 2) / 4) * ((W₁ : ℂ) * (W₂ : ℂ)) = (N₁ : ℂ) * (N₂ : ℂ) := by
      exact_mod_cast h2
    have hN12 : ((N₁ : ℂ) * (N₂ : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hN₁.ne') (Nat.cast_ne_zero.mpr hN₂.ne')
    push_cast
    have hden : (1 / 2 + (t : ℂ) * Complex.I + -1) ≠ 0 := by
      intro h0; have him := congr_arg Complex.im h0; simp [ht.ne'] at him
    rw [div_mul_eq_mul_div, div_eq_div_iff hN12 hden]
    calc (W₁ : ℂ) * (W₂ : ℂ) * (1 / 2 + (t : ℂ) * Complex.I) * (1 / 2 + (t : ℂ) * Complex.I + -1)
        = -(((1 + 4 * (t : ℂ) ^ 2) / 4) * ((W₁ : ℂ) * (W₂ : ℂ))) := by
            linear_combination (W₁ : ℂ) * (W₂ : ℂ) * (t : ℂ) ^ 2 * Complex.I_sq
      _ = -1 * ((N₁ : ℂ) * (N₂ : ℂ)) := by rw [h2C]; ring
  exact ⟨heq, (isSelfDualModuli_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨g₁, ModularGroup.S * ModularGroup.T⁻¹, heq⟩⟩

/-- Branch 3 (`id / S * T⁻¹`): whenever $N_2 W_1 = N_1 W_2$ and
$\frac{1 + 4t^2}{4} W_1 W_2 = N_1 N_2$, type-$(0, 0)$ self-duality holds via `(1, S * T⁻¹)`. -/
theorem isSelfDualModuli_multicritical_id_S (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t)
    (h1 : N₂ * W₁ = N₁ * W₂) (h2 : ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) :
    orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 1 (ModularGroup.S * ModularGroup.T⁻¹)
        (multicriticalTau t ht, multicriticalRho t ht) ∧
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht) :=
  multicritical_S_T_inv_witness hN₁ hN₂ hW₁ hW₂ t ht 1 (UpperHalfPlane.ext (by
    simp only [coe_orbifoldModuli_fst, one_smul]
    have h1C : (N₂ : ℂ) * (W₁ : ℂ) = (N₁ : ℂ) * (W₂ : ℂ) := by exact_mod_cast h1
    push_cast; field_simp [Nat.cast_ne_zero.mpr hN₂.ne', Nat.cast_ne_zero.mpr hW₁.ne']; rw [h1C]))
    h2

/-- Branch 4 (`S / S * T⁻¹`): $t^2 N_1 W_2 = N_2 W_1$ and $\frac{1 + 4 t^2}{4} W_1 W_2 = N_1 N_2$
iff $N_1 / W_1 = \frac{\sqrt{1 + 4 t^2}}{2 t}$ and $N_2 / W_2 = \frac{t \sqrt{1 + 4 t^2}}{2}$. -/
theorem multicritical_S_S_ratios_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) :
    (t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧
        ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) ↔
      (N₁ : ℝ) / (W₁ : ℝ) = Real.sqrt (1 + 4 * t ^ 2) / (2 * t) ∧
      (N₂ : ℝ) / (W₂ : ℝ) = t * Real.sqrt (1 + 4 * t ^ 2) / 2 := by
  have h := orbifold_ratio_iff hN₁ hN₂ hW₁ hW₂ ht
    (by positivity : 0 < Real.sqrt (1 + 4 * t ^ 2) / 2)
  rw [div_pow, Real.sq_sqrt (by positivity), div_div, ← mul_div_assoc] at h
  norm_num at h; exact h

/-- Branch 4 (`S / S * T⁻¹`): whenever $t^2 N_1 W_2 = N_2 W_1$ and
$\frac{1 + 4 t^2}{4} W_1 W_2 = N_1 N_2$, type-$(0, 0)$ self-duality holds via `(S, S * T⁻¹)`. -/
theorem isSelfDualModuli_multicritical_S_S (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t)
    (h1 : t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ))
    (h2 : ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) :
    orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 ModularGroup.S (ModularGroup.S * ModularGroup.T⁻¹)
        (multicriticalTau t ht, multicriticalRho t ht) ∧
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht) :=
  multicritical_S_T_inv_witness hN₁ hN₂ hW₁ hW₂ t ht ModularGroup.S (UpperHalfPlane.ext (by
    simp only [coe_orbifoldModuli_fst, ModularGroup.coe_S_smul, coe_multicriticalTau]
    have h1C : (t : ℂ) ^ 2 * ((N₁ : ℂ) * (W₂ : ℂ)) = (N₂ : ℂ) * (W₁ : ℂ) := by exact_mod_cast h1
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Nat.cast_ne_zero.mpr hN₂.ne',
      Nat.cast_ne_zero.mpr hW₁.ne']
    linear_combination (N₁ : ℂ) * (W₂ : ℂ) * (t : ℂ) ^ 2 * Complex.I_sq - h1C)) h2

/-- Concrete coprime realization of Branch 4 at $t = 6 / 5 > \sqrt{3}/2$, $(13, 39, 12, 25)$. -/
theorem multicritical_S_S_rational_example :
    Real.sqrt 3 / 2 < (6 / 5 : ℝ) ∧
    IsSelfDualModuli 0 0 13 39 12 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (multicriticalTau (6 / 5) (by norm_num), multicriticalRho (6 / 5) (by norm_num)) :=
  ⟨by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)],
    (isSelfDualModuli_multicritical_S_S 13 39 12 25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (6 / 5) (by norm_num) (by norm_num) (by norm_num)).2⟩

/-- Complete four-branch classification of type-$(0, 0)$ self-duality on $(i t, \frac{1}{2} + i t)$
for $t > \sqrt{3}/2$. -/
theorem multicritical_type00_branches_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (hgt : Real.sqrt 3 / 2 < t) :
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) ↔
      (N₂ * W₁ = N₁ * W₂ ∧ N₁ * N₂ = W₁ * W₂) ∨
      (t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧ N₁ * N₂ = W₁ * W₂) ∨
      (N₂ * W₁ = N₁ * W₂ ∧ ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) ∨
      (t ^ 2 * (N₁ * W₂ : ℝ) = (N₂ * W₁ : ℝ) ∧
        ((1 + 4 * t ^ 2) / 4) * (W₁ * W₂ : ℝ) = (N₁ * N₂ : ℝ)) := by
  refine ⟨fun hself ↦ ?_, fun h ↦ ?_⟩
  · rw [thm_3_1] at hself; rcases hself with ⟨x₀, y₀, x'₀, y'₀, hqτ, hqρ, hz, hw, hz', hw'⟩
    have hτ := (quadEqTau00_multicriticalTau_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht x₀ y₀).mp
      ⟨hqτ, hz, hw⟩
    have hρ := (quadEqRho00_multicriticalRho_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht hgt
      x'₀ y'₀).mp ⟨hqρ, hz', hw'⟩
    rcases hτ with ⟨_, hτ1⟩ | ⟨_, hτ2⟩ <;> rcases hρ with ⟨_, hρ1⟩ | ⟨_, hρ2⟩
    · exact Or.inl ⟨hτ1, hρ1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hτ1, hρ2⟩))
    · exact Or.inr (Or.inl ⟨hτ2, hρ1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hτ2, hρ2⟩))
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hτ := (quadEqTau00_multicriticalTau_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht 1 0).mpr
        (Or.inl ⟨by simp, h1⟩)
      have hρ := (quadEqRho00_multicriticalRho_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht hgt
        1 0).mpr (Or.inl ⟨by simp, h2⟩)
      rw [thm_3_1]; exact ⟨1, 0, 1, 0, hτ.1, hρ.1, hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2⟩
    · have hτ := (quadEqTau00_multicriticalTau_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht 0 1).mpr
        (Or.inr ⟨by simp, h1⟩)
      have hρ := (quadEqRho00_multicriticalRho_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht hgt
        1 0).mpr (Or.inl ⟨by simp, h2⟩)
      rw [thm_3_1]; exact ⟨0, 1, 1, 0, hτ.1, hρ.1, hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2⟩
    · exact (isSelfDualModuli_multicritical_id_S N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht h1 h2).2
    · exact (isSelfDualModuli_multicritical_S_S N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht h1 h2).2

/-- At $t = \sqrt{3}/2$, coprime type-$(0, 0)$ self-duality forces $(1, 1, 1, 1)$ with an extra
non-axis duality `T * S` on $\rho(\sqrt{3}/2) = 1 + \omega$. -/
theorem multicritical_sqrt_three_div_two_type00_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (hcop₁ : Nat.Coprime N₁ W₁) (hcop₂ : Nat.Coprime N₂ W₂) :
    let t : ℝ := Real.sqrt 3 / 2
    let ht : 0 < t := by positivity
    (IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) ↔ (N₁, N₂, W₁, W₂) = (1, 1, 1, 1)) ∧
    orbifoldModuli 1 1 1 1 one_pos one_pos one_pos one_pos
        (multicriticalTau t ht, multicriticalRho t ht) =
      tDualityModuli 0 0 1 (ModularGroup.T * ModularGroup.S)
        (multicriticalTau t ht, multicriticalRho t ht) := by
  intro t ht; constructor
  · rw [thm_3_1]; refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨x₀, y₀, x'₀, y'₀, hqτ, hqρ, hz, hw, hz', hw'⟩
      have hτ := (quadEqTau00_multicriticalTau_int_iff N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ t ht x₀ y₀).mp
        ⟨hqτ, hz, hw⟩
      have hρ := (quadEqRho00_multicriticalRho_sqrt_three_div_two_int_iff N₁ N₂ W₁ W₂
        hN₁ hN₂ hW₁ hW₂ x'₀ y'₀).mp ⟨hqρ, hz', hw'⟩
      rcases hτ with ⟨_, hτ1⟩ | ⟨_, hτ2⟩
      · exact coprime_id_id_eq_one hN₁ hW₁ hcop₁ hcop₂ hτ1 hρ.1
      · have htsq : t ^ 2 = 3 / 4 := by
          simp only [t, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        rw [htsq] at hτ2
        have h34 : 3 * (N₁ * W₂) = 4 * (N₂ * W₁) := by exact_mod_cast (by
          push_cast; linarith : ((3 * (N₁ * W₂) : ℕ) : ℝ) = ((4 * (N₂ * W₁) : ℕ) : ℝ))
        have hsq : (2 * W₁) ^ 2 * (N₂ * W₂) = 3 * N₁ ^ 2 * (N₂ * W₂) := by
          calc (2 * W₁) ^ 2 * (N₂ * W₂) = 4 * (N₂ * W₁) * (W₁ * W₂) := by ring
            _ = 3 * (N₁ * W₂) * (N₁ * N₂) := by rw [h34, hρ.1]
            _ = 3 * N₁ ^ 2 * (N₂ * W₂) := by ring
        exact absurd (eq_zero_of_sq_eq_prime_mul_sq (by decide : Nat.Prime 3) (2 * W₁) N₁
          (Nat.eq_of_mul_eq_mul_right (mul_pos hN₂ hW₂) hsq)) hN₁.ne'
    · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hτ := (quadEqTau00_multicriticalTau_int_iff 1 1 1 1 one_pos one_pos one_pos one_pos
        t ht 1 0).mpr (Or.inl ⟨by simp, rfl⟩)
      have hρ := (quadEqRho00_multicriticalRho_sqrt_three_div_two_int_iff 1 1 1 1
        one_pos one_pos one_pos one_pos 1 1).mpr ⟨rfl, by simp⟩
      exact ⟨1, 0, 1, 1, hτ.1, hρ.1, hτ.2.1, hτ.2.2, hρ.2.1, hρ.2.2⟩
  · have hρ_eq : multicriticalRho t ht = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_vadd_one_ρ, coe_multicriticalRho]
      apply Complex.ext <;> simp [t, UpperHalfPlane.ρ]; norm_num
    ext
    · simp
    · simp only [coe_orbifoldModuli_snd, tDualityModuli_apply, applyZ2Moduli_zero_zero,
        mul_smul, ModularGroup.coe_T_smul, ModularGroup.coe_S_smul, hρ_eq,
        UpperHalfPlane.coe_vadd_one_ρ, UpperHalfPlane.neg_one_div_ρ_add_one]
      norm_num

/-! ### Types $(1, 0)$, $(0, 1)$, and $(1, 1)$ on the Multicritical Line -/

/-- By `thm_3_2` and `prop_3_2` with $(p, q, t_{\mathrm{rel}}) = (1, 1, -1/2)$, no positive
orbifold orders admit type-$(1, 0)$ self-duality on $(i t, \frac{1}{2} + i t)$ for $t > 1/2$. -/
theorem not_isSelfDualModuli_one_zero_multicritical (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) (hgt : 1 / 2 < t) :
    ¬ IsSelfDualModuli 1 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
      (multicriticalTau t ht, multicriticalRho t ht) := by
  intro hself
  rw [thm_3_2 1 1 (-1 / 2) one_ne_zero one_ne_zero N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
    (multicriticalTau t ht) (multicriticalRho t ht)
    (coe_multicriticalTau_eq_sub_one_half t ht)] at hself
  rcases hself with ⟨x₀, y₀, _, _, hqτ, _, hz, hw, _, _⟩
  have hqτ0 : quadEqTau00 N₁ N₂ W₁ W₂ (multicriticalTau t ht : ℂ) x₀ y₀ := by
    rw [quadEqTau00_iff]; rw [quadEqTauScaled_iff] at hqτ; simpa using hqτ
  have hxy := quadEqTau00_eq_zero_or_eq_zero _ ((prop32Domain_multicriticalTau_iff t ht).mpr hgt)
    N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ x₀ y₀ hqτ0
  rw [quadEqTau00_iff, norm_multicriticalTau] at hqτ0
  rw [z0Type10_apply, norm_multicriticalTau] at hz
  rw [w0Type10_apply, UpperHalfPlane.coe_re, multicriticalRho_re] at hw
  exact axis_scaled_absurd (by positivity : (0 : ℝ) < N₂ * W₁) (by positivity : (0 : ℝ) < N₁ * W₂)
    (C := t ^ 2) (by norm_num) (by decide : ¬ (2 : ℤ) ∣ (-1)) (by norm_num)
    (by decide : ¬ (2 : ℤ) ∣ (-1)) hxy (by rcases hxy with rfl | rfl <;> linear_combination hqτ0)
    (by convert hz using 1; push_cast; ring) (by convert hw using 1; push_cast; ring)

/-- At $t = 1/2$, $(N_1, N_2, W_1, W_2) = (2, 1, 1, 1)$ admits type-$(1, 0)$ self-duality. -/
theorem isSelfDualModuli_one_zero_multicritical_half :
    IsSelfDualModuli 1 0 2 1 1 1 (by norm_num) one_pos one_pos one_pos
      (multicriticalTau (1 / 2) (by norm_num), multicriticalRho (1 / 2) (by norm_num)) := by
  rw [isSelfDualModuli_iff]
  refine ⟨mkSL2Z 1 (-1) 1 0 (by norm_num), mkSL2Z 1 0 2 1 (by norm_num), ?_⟩
  ext
  · simp only [coe_orbifoldModuli_fst, tDualityModuli_apply, applyZ2Moduli_one_zero,
      mirrorModuli_fst, coe_sl2z_smul, mkSL2Z_zero_zero, mkSL2Z_zero_one, mkSL2Z_one_zero,
      mkSL2Z_one_one, coe_multicriticalTau, coe_multicriticalRho]
    push_cast; rw [eq_div_iff (by intro h; have := congr_arg Complex.im h; simp at this)]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [coe_orbifoldModuli_snd, tDualityModuli_apply, applyZ2Moduli_one_zero,
      mirrorModuli_snd, coe_sl2z_smul, mkSL2Z_zero_zero, mkSL2Z_zero_one, mkSL2Z_one_zero,
      mkSL2Z_one_one, coe_multicriticalTau, coe_multicriticalRho]
    push_cast; rw [eq_div_iff (by intro h; have := congr_arg Complex.re h; simp at this)]
    ring_nf; rw [Complex.I_sq]; ring

private theorem j_smul_multicritical (t : ℝ) (ht : 0 < t) :
    UpperHalfPlane.J • multicriticalTau t ht = multicriticalTau t ht ∧
    UpperHalfPlane.J • multicriticalRho t ht = ModularGroup.T⁻¹ • multicriticalRho t ht := by
  refine ⟨by apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_J_smul, coe_multicriticalTau]; simp,
    ?_⟩
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul, ← zpow_neg_one, ModularGroup.coe_T_zpow_smul_eq,
    coe_multicriticalRho]
  apply Complex.ext <;> simp; norm_num

/-- Along the multicritical line, type-$(0, 1)$ self-duality equals type-$(0, 0)$ ($t > 0$). -/
theorem isSelfDualModuli_zero_one_multicritical_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) :
    IsSelfDualModuli 0 1 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) ↔
      IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) := by
  obtain ⟨hJτ, hJρ⟩ := j_smul_multicritical t ht
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_zero_one, invertModuli_fst,
    invertModuli_snd, applyZ2Moduli_zero_zero, hJτ, hJρ, ← mul_smul]
  exact ⟨fun ⟨g₁, g₂, h⟩ ↦ ⟨g₁, g₂ * ModularGroup.T⁻¹, h⟩,
    fun ⟨g₁, g₂, h⟩ ↦ ⟨g₁, g₂ * ModularGroup.T, by simpa [mul_assoc] using h⟩⟩

/-- Along the multicritical line, type-$(1, 1)$ self-duality equals type-$(1, 0)$ ($t > 0$). -/
theorem isSelfDualModuli_one_one_multicritical_iff (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁)
    (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (t : ℝ) (ht : 0 < t) :
    IsSelfDualModuli 1 1 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) ↔
      IsSelfDualModuli 1 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂
        (multicriticalTau t ht, multicriticalRho t ht) := by
  obtain ⟨hJτ, hJρ⟩ := j_smul_multicritical t ht
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_one_one,
    applyZ2Moduli_one_zero, mirrorModuli_fst, mirrorModuli_snd, invertModuli_fst, invertModuli_snd,
    hJτ, hJρ, ← mul_smul]
  exact ⟨fun ⟨g₁, g₂, h⟩ ↦ ⟨g₁ * ModularGroup.T⁻¹, g₂, h⟩,
    fun ⟨g₁, g₂, h⟩ ↦ ⟨g₁ * ModularGroup.T, g₂, by simpa [mul_assoc] using h⟩⟩

end Papers.arxiv_2412_01319

end
