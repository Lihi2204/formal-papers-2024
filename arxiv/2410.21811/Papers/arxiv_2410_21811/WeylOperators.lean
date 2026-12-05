module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_21811.SymplecticGraph

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weyl Operators, Characteristic and Weyl Distributions, and Stabilizer Subspaces

This module formalizes Section 2.2 and Section 2.3 (foundations) of arXiv:2410.21811:
unsigned `n`-qubit Weyl operators `W_x`, symplectic Fourier self-duality, the characteristic
distribution `p_ψ` and Weyl distribution `q_ψ`, Proposition 5 (`prop:property-ppsi`), symplectic
orthogonal complements, the subspace coset mass inequality (`main.tex:1053`), isotropic and
Lagrangian subspaces, and stabilizer states and fidelity `F_S(|ψ⟩)`.

## Main definitions

* `Papers.arxiv_2410_21811.QubitState`: `n`-qubit pure state space `ℂ^{𝔽₂^n}` (`EuclideanSpace`).
* `Papers.arxiv_2410_21811.weylMatrix` / `weylAction` / `weylExp`: unsigned Hermitian Weyl
  operators `W_x = i^{x₁·x₂} ⊗ X^{x₁,j} Z^{x₂,j}` (`main.tex:427-432`).
* `Papers.arxiv_2410_21811.charDist` / `weylDist` / `weylExpect`: characteristic distribution
  `p_ψ`, Weyl distribution `q_ψ`, and Bell-difference expectation `γ = E_{x ~ q_ψ}[2^n p_ψ(x)]`
  (`main.tex:471-480`).
* `Papers.arxiv_2410_21811.IsIsotropic` / `IsLagrangian`: isotropic and Lagrangian subspaces of
  `𝔽₂^{2n}` (`main.tex:448-450`).
* `Papers.arxiv_2410_21811.IsStabilizerState` / `stabilizerFidelity`: stabilizer states and
  maximum fidelity `F_S(|ψ⟩)` (`main.tex:340`).

## Main results

* `Papers.arxiv_2410_21811.weylMatrix_mul_comm_symplectic`: `W_x W_y = (-1)^{[x, y]} W_y W_x`
  (`main.tex:443-447`).
* `Papers.arxiv_2410_21811.sum_charDist_eq_one`, `charDist_le_inv_two_pow`,
  `weylExpect_le_charExpect`, `charExpect_sq_le_weylExpect`: **Proposition 5**
  (`prop:property-ppsi`, `main.tex:482-490`).
* `Papers.arxiv_2410_21811.sum_charDist_coset_le_subspace`: coset mass bound
  `∑_{x ∈ V} p_ψ(x + y) ≤ ∑_{x ∈ V} p_ψ(x)` (`main.tex:1053`).
-/

public section

noncomputable section

open scoped Finset Matrix InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2410_21811

/-- `n`-qubit pure state Hilbert space `ℂ^{2^n}` indexed by computational basis strings
`Fin n → ZMod 2`. -/
abbrev QubitState (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → ZMod 2)

/-- Binary dot product `⟨u, v⟩` in `ZMod 2`. -/
@[expose] def zmod2Dot {n : ℕ} (u v : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, u i * v i

/-- Integer Hamming inner product `∑ i, (u i).val * (v i).val` used for the phase `i^{x₁ · x₂}`. -/
@[expose] def zmod2HammingDot {n : ℕ} (u v : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (u i).val * (v i).val

section BitAlgebra

theorem vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (v i)

theorem zmod2_neg_one_pow_add_complex (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]; norm_num [ZMod.val_zero, ZMod.val_one]

theorem zmod2Dot_add_left {n : ℕ} (u v w : Fin n → ZMod 2) :
    zmod2Dot (u + v) w = zmod2Dot u w + zmod2Dot v w := by
  simp only [zmod2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem zmod2Dot_add_right {n : ℕ} (u v w : Fin n → ZMod 2) :
    zmod2Dot u (v + w) = zmod2Dot u v + zmod2Dot u w := by
  simp only [zmod2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem zmod2Dot_comm {n : ℕ} (u v : Fin n → ZMod 2) :
    zmod2Dot u v = zmod2Dot v u := by
  simp only [zmod2Dot, mul_comm]

theorem zmod2Dot_zero_left {n : ℕ} (v : Fin n → ZMod 2) : zmod2Dot 0 v = 0 := by
  simp [zmod2Dot]

theorem zmod2Dot_zero_right {n : ℕ} (u : Fin n → ZMod 2) : zmod2Dot u 0 = 0 := by
  simp [zmod2Dot]

theorem zmod2Dot_eq_sum {n : ℕ} (u v : Fin n → ZMod 2) :
    zmod2Dot u v = ∑ i : Fin n, u i * v i :=
  rfl

theorem zmod2Dot_fin_one (u v : Fin 1 → ZMod 2) : zmod2Dot u v = u 0 * v 0 := by
  simp [zmod2Dot]

theorem zmod2Dot_snoc_zero {n : ℕ} (u : Fin (n + 1) → ZMod 2) (v : Fin n → ZMod 2) :
    zmod2Dot u (Fin.snoc v 0) = zmod2Dot (Fin.init u) v := by
  simp [zmod2Dot, Fin.sum_univ_castSucc, Fin.init_def]

theorem zmod2HammingDot_fin_one (u v : Fin 1 → ZMod 2) :
    zmod2HammingDot u v = (u 0).val * (v 0).val := by
  simp [zmod2HammingDot]

theorem zmod2HammingDot_of_last_eq_zero {n : ℕ} {u v : Fin (n + 1) → ZMod 2}
    (hu : u (Fin.last n) = 0) :
    zmod2HammingDot u v = zmod2HammingDot (Fin.init u) (Fin.init v) := by
  simp [zmod2HammingDot, Fin.sum_univ_castSucc, hu, Fin.init_def]

theorem neg_one_pow_hammingDot_eq {n : ℕ} (u v : Fin n → ZMod 2) :
    (-1 : ℂ) ^ zmod2HammingDot u v = (-1 : ℂ) ^ (zmod2Dot u v).val := by
  have hmod : ((zmod2HammingDot u v : ℕ) : ZMod 2) = zmod2Dot u v := by
    simp only [zmod2HammingDot, zmod2Dot, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hev : (-1 : ℂ) ^ zmod2HammingDot u v = (-1 : ℂ) ^ ((zmod2HammingDot u v : ℕ) % 2) := by
    rw [← Nat.div_add_mod (zmod2HammingDot u v) 2, pow_add, pow_mul]
    norm_num
  rw [hev, ← hmod, ZMod.val_natCast]

theorem sum_neg_one_pow_zmod2Dot {n : ℕ} (u : Fin n → ZMod 2) :
    (∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (zmod2Dot u v).val) =
      if u = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [zmod2Dot_zero_left]
  · simp only [hu, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hi1 : u i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    let w : Fin n → ZMod 2 := Pi.single i 1
    have hw : zmod2Dot u w = 1 := by simp [zmod2Dot, w, Pi.single_apply, hi1]
    set S : ℂ := ∑ v : Fin n → ZMod 2, (-1 : ℂ) ^ (zmod2Dot u v).val
    have hshift : S = -S := by
      calc S = ∑ v, (-1 : ℂ) ^ (zmod2Dot u (v + w)).val :=
            (Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl).symm
        _ = ∑ v, -((-1 : ℂ) ^ (zmod2Dot u v).val) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [zmod2Dot_add_right, hw, zmod2_neg_one_pow_add_complex, ZMod.val_one, pow_one,
              mul_neg_one]
        _ = -S := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end BitAlgebra

section WeylOperators

/-- Matrix representation of the unsigned Hermitian `n`-qubit **Weyl operator**
`W_x = i^{x₁ · x₂} ⊗_{j=1}^n X^{x₁,j} Z^{x₂,j}` (`main.tex:427-432`). -/
def weylMatrix {n : ℕ} (x : PhaseSpace n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦
    if u = v + x.1 then
      (Complex.I : ℂ) ^ zmod2HammingDot x.1 x.2 * (-1 : ℂ) ^ (zmod2Dot x.2 v).val
    else 0

theorem weylMatrix_apply {n : ℕ} (x : PhaseSpace n) (u v : Fin n → ZMod 2) :
    weylMatrix x u v =
      if u = v + x.1 then
        (Complex.I : ℂ) ^ zmod2HammingDot x.1 x.2 * (-1 : ℂ) ^ (zmod2Dot x.2 v).val
      else 0 := by
  rfl

theorem weylMatrix_zero (n : ℕ) : weylMatrix (0 : PhaseSpace n) = 1 := by
  ext u v
  simp [weylMatrix_apply, Matrix.one_apply, zmod2HammingDot, zmod2Dot]

theorem weylMatrix_isHermitian {n : ℕ} (x : PhaseSpace n) : (weylMatrix x).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, weylMatrix_apply]
  have hiff : v = u + x.1 ↔ u = v + x.1 := by
    constructor <;> intro h <;> subst h <;> rw [add_assoc, vec_add_self, add_zero]
  by_cases huv : u = v + x.1
  · have hvu : v = u + x.1 := hiff.mpr huv
    rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hvu hc), ite_eq_left_iff.mpr (fun hc ↦ absurd huv hc)]
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_I, map_neg, map_one]
    rw [huv, neg_eq_neg_one_mul Complex.I, mul_pow, neg_one_pow_hammingDot_eq,
      zmod2Dot_add_right, zmod2_neg_one_pow_add_complex, zmod2Dot_comm x.2 x.1]
    have hsq : (-1 : ℂ) ^ (zmod2Dot x.1 x.2).val * (-1 : ℂ) ^ (zmod2Dot x.1 x.2).val = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℂ) ^ (zmod2Dot x.2 v).val * (-1 : ℂ) ^ (zmod2Dot x.1 x.2).val *
          ((-1 : ℂ) ^ (zmod2Dot x.1 x.2).val * Complex.I ^ zmod2HammingDot x.1 x.2)
        = Complex.I ^ zmod2HammingDot x.1 x.2 * (-1 : ℂ) ^ (zmod2Dot x.2 v).val *
            ((-1 : ℂ) ^ (zmod2Dot x.1 x.2).val * (-1 : ℂ) ^ (zmod2Dot x.1 x.2).val) := by ring
      _ = Complex.I ^ zmod2HammingDot x.1 x.2 * (-1 : ℂ) ^ (zmod2Dot x.2 v).val := by
            rw [hsq, mul_one]
  · have hvu : v ≠ u + x.1 := fun h ↦ huv (hiff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvu), ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
      star_zero]

theorem weylMatrix_mul_apply {n : ℕ} (x y : PhaseSpace n) (u w : Fin n → ZMod 2) :
    (weylMatrix x * weylMatrix y) u w =
      if u = w + (x.1 + y.1) then
        (Complex.I : ℂ) ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
          (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w + y.1)]
  · simp only [weylMatrix_apply, ↓reduceIte]
    have hiff : u = w + y.1 + x.1 ↔ u = w + (x.1 + y.1) := by
      constructor <;> intro h <;> rw [h] <;> abel
    by_cases h : u = w + (x.1 + y.1)
    · have h' : u = w + y.1 + x.1 := hiff.mpr h
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h' hc), ite_eq_left_iff.mpr (fun hc ↦ absurd h hc)]
      rw [pow_add, zmod2Dot_add_right, zmod2Dot_add_left, zmod2_neg_one_pow_add_complex,
        zmod2_neg_one_pow_add_complex]
      ring
    · have h' : u ≠ w + y.1 + x.1 := fun hc ↦ h (hiff.mp hc)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h'),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h), zero_mul]
  · intro v _ hv
    simp [weylMatrix_apply, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition** (`main.tex:443-447`): two Weyl operators commute or anti-commute according to
their symplectic inner product: `W_x W_y = (-1)^{[x, y]} W_y W_x`. -/
theorem weylMatrix_mul_comm_symplectic {n : ℕ} (x y : PhaseSpace n) :
    weylMatrix x * weylMatrix y =
      ((-1 : ℂ) ^ (sympInner x y).val) • (weylMatrix y * weylMatrix x) := by
  ext u w
  simp only [Matrix.smul_apply, smul_eq_mul, weylMatrix_mul_apply]
  rw [add_comm y.1 x.1, add_comm y.2 x.2, add_comm (zmod2HammingDot y.1 y.2)]
  by_cases h : u = w + (x.1 + y.1)
  · simp only [h, ↓reduceIte]
    have hsymp : sympInner x y = zmod2Dot x.1 y.2 + zmod2Dot x.2 y.1 := rfl
    rw [hsymp, zmod2_neg_one_pow_add_complex, zmod2Dot_comm y.2 x.1]
    have hsq : (-1 : ℂ) ^ (zmod2Dot x.1 y.2).val * (-1 : ℂ) ^ (zmod2Dot x.1 y.2).val = 1 := by
      rw [← mul_pow]; norm_num
    calc Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
          (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val
        = ((-1 : ℂ) ^ (zmod2Dot x.1 y.2).val * (-1 : ℂ) ^ (zmod2Dot x.1 y.2).val) *
            (Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
              (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val) := by
            rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ (zmod2Dot x.1 y.2).val * (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val *
            (Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
              (-1 : ℂ) ^ (zmod2Dot x.1 y.2).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val) := by
            ring
  · simp [h]

theorem weylMatrix_mul_self {n : ℕ} (x : PhaseSpace n) : weylMatrix x * weylMatrix x = 1 := by
  ext u w
  rw [weylMatrix_mul_apply, Matrix.one_apply]
  simp only [vec_add_self, add_zero, zmod2Dot_zero_left, ZMod.val_zero, pow_zero, mul_one]
  by_cases h : u = w
  · simp only [h, ↓reduceIte, ← two_mul, pow_mul, Complex.I_sq, neg_one_pow_hammingDot_eq,
      zmod2Dot_comm x.2 x.1, ← mul_pow]
    norm_num
  · simp [h]

/-- Product of two Weyl operators is a unit-modulus phase times `W_{x + y}`. -/
theorem weylMatrix_mul_eq_phase_smul {n : ℕ} (x y : PhaseSpace n) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ weylMatrix x * weylMatrix y = φ • weylMatrix (x + y) := by
  let φ : ℂ := (Complex.I : ℂ) ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
    (-Complex.I : ℂ) ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) *
    (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val
  refine ⟨φ, ?_, ?_⟩
  · simp [φ]
  · ext u w
    simp only [Matrix.smul_apply, smul_eq_mul, weylMatrix_mul_apply, weylMatrix_apply,
      Prod.fst_add, Prod.snd_add]
    by_cases h : u = w + (x.1 + y.1)
    · simp only [h, ↓reduceIte, φ]
      have hI : (-Complex.I : ℂ) ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) *
          (Complex.I : ℂ) ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) = 1 := by
        rw [← mul_pow]; norm_num
      calc Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
            (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val
          = Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
              ((-Complex.I) ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) *
                Complex.I ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2)) *
              (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val * (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val := by
              rw [hI, mul_one]
        _ = Complex.I ^ (zmod2HammingDot x.1 x.2 + zmod2HammingDot y.1 y.2) *
              (-Complex.I) ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) *
              (-1 : ℂ) ^ (zmod2Dot x.2 y.1).val *
              (Complex.I ^ zmod2HammingDot (x.1 + y.1) (x.2 + y.2) *
                (-1 : ℂ) ^ (zmod2Dot (x.2 + y.2) w).val) := by ring
    · simp [h]

/-- Product of two commuting Weyl operators is `± W_{x + y}`. -/
theorem weylMatrix_mul_eq_sign_smul {n : ℕ} {x y : PhaseSpace n} (hcomm : sympInner x y = 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ weylMatrix x * weylMatrix y = (s : ℂ) • weylMatrix (x + y) := by
  obtain ⟨φ, _, hφ_eq⟩ := weylMatrix_mul_eq_phase_smul x y
  have hsq : (weylMatrix x * weylMatrix y) * (weylMatrix x * weylMatrix y) = 1 := by
    have hc : weylMatrix x * weylMatrix y = weylMatrix y * weylMatrix x := by
      have := weylMatrix_mul_comm_symplectic x y
      simpa [hcomm] using this
    calc (weylMatrix x * weylMatrix y) * (weylMatrix x * weylMatrix y)
        = weylMatrix x * (weylMatrix y * weylMatrix x) * weylMatrix y := by simp [Matrix.mul_assoc]
      _ = weylMatrix x * (weylMatrix x * weylMatrix y) * weylMatrix y := by rw [← hc]
      _ = (weylMatrix x * weylMatrix x) * (weylMatrix y * weylMatrix y) := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [weylMatrix_mul_self, weylMatrix_mul_self, Matrix.mul_one]
  rw [hφ_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, weylMatrix_mul_self] at hsq
  have hφ2 : φ * φ = 1 := by
    have h00 := congrFun (congrFun hsq 0) 0
    simpa [Matrix.smul_apply, Matrix.one_apply] using h00
  have hcases : φ = 1 ∨ φ = -1 := by
    have : (φ - 1) * (φ + 1) = 0 := by linear_combination hφ2
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  rcases hcases with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa using hφ_eq⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hφ_eq⟩

theorem trace_weylMatrix {n : ℕ} (x : PhaseSpace n) :
    (weylMatrix x).trace = if x = 0 then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, weylMatrix_apply]
  by_cases hx1 : x.1 = 0
  · have hsum : (∑ u : Fin n → ZMod 2,
        if u = u + x.1 then
          Complex.I ^ zmod2HammingDot x.1 x.2 * (-1 : ℂ) ^ (zmod2Dot x.2 u).val
        else 0) = ∑ u : Fin n → ZMod 2, (-1 : ℂ) ^ (zmod2Dot x.2 u).val := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hx1, zmod2HammingDot]
    rw [hsum, sum_neg_one_pow_zmod2Dot]
    by_cases hx2 : x.2 = 0
    · have hx0 : x = 0 := Prod.ext hx1 hx2
      simp [hx0]
    · have hx0 : x ≠ 0 := fun h ↦ hx2 (congrArg Prod.snd h)
      simp [hx2, hx0]
  · have hx0 : x ≠ 0 := fun h ↦ hx1 (congrArg Prod.fst h)
    simp only [hx0, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : u ≠ u + x.1 := fun h ↦ hx1 (by
      have h1 := congrArg (u + ·) h
      rw [← add_assoc, vec_add_self, zero_add] at h1
      exact h1.symm)
    simp [hne]

theorem trace_weylMatrix_mul {n : ℕ} (x y : PhaseSpace n) :
    (weylMatrix x * weylMatrix y).trace = if x = y then (2 : ℂ) ^ n else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [weylMatrix_mul_self, Matrix.trace, Matrix.diag]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨φ, _, hφ⟩ := weylMatrix_mul_eq_phase_smul x y
    have hne0 : x + y ≠ 0 := fun h ↦ hxy (by
      have h1 := congrArg (· + y) h
      rw [add_assoc, phaseSpace_add_self, add_zero, zero_add] at h1
      exact h1)
    rw [hφ, Matrix.trace_smul, trace_weylMatrix]
    simp [hne0]

/-- Pauli/Weyl expansion of any `2^n × 2^n` complex matrix:
`M = 2^{-n} ∑_{x ∈ 𝔽₂^{2n}} Tr(W_x M) W_x`. -/
theorem matrix_eq_weyl_expansion {n : ℕ}
    (M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
    M = ((2 : ℂ) ^ n)⁻¹ • ∑ x : PhaseSpace n, (weylMatrix x * M).trace • weylMatrix x := by
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum : (∑ x : PhaseSpace n, (weylMatrix x * M).trace * weylMatrix x u v) =
      (2 : ℂ) ^ n * M u v := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x₁ : Fin n → ZMod 2,
        (∑ x₂ : Fin n → ZMod 2, (weylMatrix (x₁, x₂) * M).trace * weylMatrix (x₁, x₂) u v) =
          if u = v + x₁ then (2 : ℂ) ^ n * M u v else 0 := fun x₁ ↦ by
      by_cases huv : u = v + x₁
      · simp only [huv, ↓reduceIte]
        have htr : ∀ x₂ : Fin n → ZMod 2, (weylMatrix (x₁, x₂) * M).trace =
            ∑ w : Fin n → ZMod 2,
              Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val *
                M (w + x₁) w := fun x₂ ↦ by
          rw [Matrix.trace]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Matrix.diag, Matrix.mul_apply]
          rw [Finset.sum_eq_single (w + x₁)]
          · have hw : w = w + x₁ + x₁ := by rw [add_assoc, vec_add_self, add_zero]
            rw [weylMatrix_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd hw hc)]
          · intro t _ ht
            have hne : w ≠ t + x₁ := fun h ↦ ht (by
              have h1 := congrArg (· + x₁) h
              rw [add_assoc, vec_add_self, add_zero] at h1
              exact h1.symm)
            rw [weylMatrix_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrew : (∑ x₂ : Fin n → ZMod 2,
            (weylMatrix (x₁, x₂) * M).trace * weylMatrix (x₁, x₂) (v + x₁) v) =
            ∑ x₂ : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2,
              Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val *
                M (w + x₁) w *
                (Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) := by
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [htr x₂, weylMatrix_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
            Finset.sum_mul]
        rw [hrew, Finset.sum_comm]
        rw [Finset.sum_eq_single v]
        · have hterm : ∀ x₂ : Fin n → ZMod 2,
              Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (v + x₁)).val *
                M (v + x₁) v *
                (Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) =
              M (v + x₁) v := fun x₂ ↦ by
            have hI2 : Complex.I ^ zmod2HammingDot x₁ x₂ * Complex.I ^ zmod2HammingDot x₁ x₂ =
                (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val := by
              rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq, neg_one_pow_hammingDot_eq]
            have hsign : (-1 : ℂ) ^ (zmod2Dot x₂ (v + x₁)).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val =
                (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val := by
              rw [zmod2Dot_add_right, zmod2_neg_one_pow_add_complex, zmod2Dot_comm x₂ x₁]
              have hsq : (-1 : ℂ) ^ (zmod2Dot x₂ v).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val = 1 := by
                rw [← mul_pow]; norm_num
              calc (-1 : ℂ) ^ (zmod2Dot x₂ v).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                    (-1 : ℂ) ^ (zmod2Dot x₂ v).val
                  = (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                      ((-1 : ℂ) ^ (zmod2Dot x₂ v).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) := by ring
                _ = (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val := by rw [hsq, mul_one]
            have hsq2 : (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val = 1 := by
              rw [← mul_pow]; norm_num
            calc Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (v + x₁)).val *
                    M (v + x₁) v *
                    (Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ v).val)
                = (Complex.I ^ zmod2HammingDot x₁ x₂ * Complex.I ^ zmod2HammingDot x₁ x₂) *
                    ((-1 : ℂ) ^ (zmod2Dot x₂ (v + x₁)).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) *
                    M (v + x₁) v := by ring
              _ = (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                    M (v + x₁) v := by rw [hI2, hsign]
              _ = M (v + x₁) v := by rw [hsq2, one_mul]
          simp_rw [hterm]
          simp
        · intro w _ hne
          have hterm : ∀ x₂ : Fin n → ZMod 2,
              Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val *
                M (w + x₁) w *
                (Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) =
              M (w + x₁) w * (-1 : ℂ) ^ (zmod2Dot (w + v) x₂).val := fun x₂ ↦ by
            have hI2 : Complex.I ^ zmod2HammingDot x₁ x₂ * Complex.I ^ zmod2HammingDot x₁ x₂ =
                (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val := by
              rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq, neg_one_pow_hammingDot_eq]
            have hsign : (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                ((-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) =
                (-1 : ℂ) ^ (zmod2Dot (w + v) x₂).val := by
              rw [zmod2Dot_add_right, zmod2_neg_one_pow_add_complex, zmod2Dot_comm x₂ x₁,
                zmod2Dot_add_left, zmod2_neg_one_pow_add_complex, zmod2Dot_comm w x₂,
                zmod2Dot_comm v x₂]
              have hsq : (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val = 1 := by
                rw [← mul_pow]; norm_num
              calc (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                    ((-1 : ℂ) ^ (zmod2Dot x₂ w).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val *
                      (-1 : ℂ) ^ (zmod2Dot x₂ v).val)
                  = ((-1 : ℂ) ^ (zmod2Dot x₁ x₂).val * (-1 : ℂ) ^ (zmod2Dot x₁ x₂).val) *
                      ((-1 : ℂ) ^ (zmod2Dot x₂ w).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val) := by ring
                _ = (-1 : ℂ) ^ (zmod2Dot x₂ w).val * (-1 : ℂ) ^ (zmod2Dot x₂ v).val := by
                      rw [hsq, one_mul]
            calc Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val *
                    M (w + x₁) w *
                    (Complex.I ^ zmod2HammingDot x₁ x₂ * (-1 : ℂ) ^ (zmod2Dot x₂ v).val)
                = M (w + x₁) w *
                    ((Complex.I ^ zmod2HammingDot x₁ x₂ * Complex.I ^ zmod2HammingDot x₁ x₂) *
                      ((-1 : ℂ) ^ (zmod2Dot x₂ (w + x₁)).val *
                        (-1 : ℂ) ^ (zmod2Dot x₂ v).val)) := by ring
              _ = M (w + x₁) w * (-1 : ℂ) ^ (zmod2Dot (w + v) x₂).val := by rw [hI2, hsign]
          simp_rw [hterm, ← Finset.mul_sum, sum_neg_one_pow_zmod2Dot]
          have hwv : w + v ≠ 0 := fun h ↦ hne (by
            have h1 := congrArg (· + v) h
            rw [add_assoc, vec_add_self, add_zero, zero_add] at h1
            exact h1)
          simp [hwv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [weylMatrix_apply, huv]
    simp_rw [h1]
    rw [Finset.sum_eq_single (u + v)]
    · have huv : u = v + (u + v) := by
        rw [add_comm u v, ← add_assoc, vec_add_self, zero_add]
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd huv hc)]
    · intro x₁ _ hx₁
      have hne : u ≠ v + x₁ := fun h ↦ hx₁ (by
        have h1 := congrArg (· + v) h
        rw [add_comm v x₁, add_assoc, vec_add_self, add_zero] at h1
        exact h1.symm)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Action of `W_x` on an `n`-qubit pure state `|ψ⟩`. -/
@[expose] def weylAction {n : ℕ} (x : PhaseSpace n) (ψ : QubitState n) : QubitState n :=
  WithLp.toLp 2 (weylMatrix x *ᵥ ψ.ofLp)

theorem weylAction_ofLp {n : ℕ} (x : PhaseSpace n) (ψ : QubitState n) :
    (weylAction x ψ).ofLp = weylMatrix x *ᵥ ψ.ofLp :=
  rfl

theorem weylAction_ofLp_apply {n : ℕ} (x : PhaseSpace n) (ψ : QubitState n) (u : Fin n → ZMod 2) :
    (weylAction x ψ).ofLp u = ∑ v : Fin n → ZMod 2, weylMatrix x u v * ψ.ofLp v :=
  rfl

theorem weylAction_smul {n : ℕ} (x : PhaseSpace n) (c : ℂ) (ψ : QubitState n) :
    weylAction x (c • ψ) = c • weylAction x ψ := by
  ext u
  simp [weylAction, Matrix.mulVec_smul]

theorem inner_weylAction_eq_sum {n : ℕ} (x : PhaseSpace n) (ψ φ : QubitState n) :
    ⟪ψ, weylAction x φ⟫_ℂ =
      ∑ u : Fin n → ZMod 2,
        (∑ v : Fin n → ZMod 2, weylMatrix x u v * φ.ofLp v) * star (ψ.ofLp u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def, weylAction, Matrix.mulVec,
    dotProduct]

theorem weylAction_zero {n : ℕ} (ψ : QubitState n) : weylAction 0 ψ = ψ := by
  ext u; simp [weylAction, weylMatrix_zero]

theorem weylAction_comp {n : ℕ} (x y : PhaseSpace n) (ψ : QubitState n) :
    weylAction x (weylAction y ψ) = WithLp.toLp 2 ((weylMatrix x * weylMatrix y) *ᵥ ψ.ofLp) := by
  ext u; simp [weylAction, Matrix.mulVec_mulVec]

theorem weylAction_self {n : ℕ} (x : PhaseSpace n) (ψ : QubitState n) :
    weylAction x (weylAction x ψ) = ψ := by
  rw [weylAction_comp, weylMatrix_mul_self]
  ext u; simp

theorem inner_weylAction_symm {n : ℕ} (x : PhaseSpace n) (ψ φ : QubitState n) :
    ⟪ψ, weylAction x φ⟫_ℂ = ⟪weylAction x ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, weylAction, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hh := congrFun (congrFun (weylMatrix_isHermitian x).eq v) u
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
  rw [hh]
  ring

theorem norm_weylAction {n : ℕ} (x : PhaseSpace n) (ψ : QubitState n) :
    ‖weylAction x ψ‖ = ‖ψ‖ := by
  have hsq : ‖weylAction x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (weylAction x ψ)
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ
    rw [inner_weylAction_symm, weylAction_self] at h1
    have h3 : ((‖weylAction x ψ‖ : ℂ) ^ 2) = ((‖ψ‖ : ℂ) ^ 2) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using h1.symm.trans h2
    exact_mod_cast h3
  nlinarith [norm_nonneg (weylAction x ψ), norm_nonneg ψ]

/-- Real expectation value `⟨ψ | W_x | ψ⟩ ∈ ℝ` of the Hermitian Weyl operator `W_x`. -/
@[expose] def weylExp {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) : ℝ :=
  (⟪ψ, weylAction x ψ⟫_ℂ).re

theorem weylExp_eq_re_inner {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    weylExp ψ x = (⟪ψ, weylAction x ψ⟫_ℂ).re :=
  rfl

theorem inner_weylAction_eq_weylExp {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    ⟪ψ, weylAction x ψ⟫_ℂ = (weylExp ψ x : ℂ) := by
  have hconj : starRingEnd ℂ ⟪ψ, weylAction x ψ⟫_ℂ = ⟪ψ, weylAction x ψ⟫_ℂ := by
    rw [inner_conj_symm, inner_weylAction_symm]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

theorem weylExp_zero {n : ℕ} (ψ : QubitState n) : weylExp ψ 0 = ‖ψ‖ ^ 2 := by
  simp only [weylExp, weylAction_zero, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem abs_weylExp_le {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    |weylExp ψ x| ≤ ‖ψ‖ ^ 2 := by
  have hnorm : |weylExp ψ x| = ‖⟪ψ, weylAction x ψ⟫_ℂ‖ := by
    rw [inner_weylAction_eq_weylExp, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  calc ‖⟪ψ, weylAction x ψ⟫_ℂ‖
      ≤ ‖ψ‖ * ‖weylAction x ψ‖ := norm_inner_le_norm ψ (weylAction x ψ)
    _ = ‖ψ‖ ^ 2 := by rw [norm_weylAction, sq]

/-- Pure-state density matrix `|ψ⟩⟨ψ|` as a `2^n × 2^n` complex matrix. -/
@[expose] def densityMatrix {n : ℕ} (ψ : QubitState n) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ ψ.ofLp u * star (ψ.ofLp v)

theorem densityMatrix_apply {n : ℕ} (ψ : QubitState n) (u v : Fin n → ZMod 2) :
    densityMatrix ψ u v = ψ.ofLp u * star (ψ.ofLp v) :=
  rfl

theorem densityMatrix_isHermitian {n : ℕ} (ψ : QubitState n) : (densityMatrix ψ).IsHermitian := by
  ext u v
  simp [densityMatrix, Matrix.conjTranspose_apply, mul_comm]

theorem trace_densityMatrix {n : ℕ} (ψ : QubitState n) :
    (densityMatrix ψ).trace = ((‖ψ‖ : ℂ) ^ 2) := by
  have hsq : (∑ u : Fin n → ZMod 2, ‖ψ.ofLp u‖ ^ 2) = ‖ψ‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq ψ).symm
  have hC : ((∑ u : Fin n → ZMod 2, ‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal hsq
  push_cast at hC
  rw [← hC]
  simp only [Matrix.trace, Matrix.diag, densityMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem mul_densityMatrix_eq_of_mulVec {n : ℕ}
    {M : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ} {ψ : QubitState n}
    (h : M *ᵥ ψ.ofLp = ψ.ofLp) : M * densityMatrix ψ = densityMatrix ψ := by
  ext a b
  simp only [Matrix.mul_apply, densityMatrix, Matrix.of_apply]
  have ha := congrFun h a
  simp only [Matrix.mulVec, dotProduct] at ha
  calc ∑ c, M a c * (ψ.ofLp c * star (ψ.ofLp b))
      = (∑ c, M a c * ψ.ofLp c) * star (ψ.ofLp b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ψ.ofLp a * star (ψ.ofLp b) := by rw [ha]

theorem densityMatrix_mul_self {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    densityMatrix ψ * densityMatrix ψ = densityMatrix ψ := by
  ext a b
  simp only [Matrix.mul_apply, densityMatrix, Matrix.of_apply]
  have htr : (∑ c : Fin n → ZMod 2, star (ψ.ofLp c) * ψ.ofLp c) = 1 := by
    have ht := trace_densityMatrix ψ
    rw [hψ] at ht
    simp only [Matrix.trace, Matrix.diag, densityMatrix, Matrix.of_apply, Complex.ofReal_one,
      one_pow] at ht
    rw [← ht]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  calc ∑ c, ψ.ofLp a * star (ψ.ofLp c) * (ψ.ofLp c * star (ψ.ofLp b))
      = ψ.ofLp a * (∑ c, star (ψ.ofLp c) * ψ.ofLp c) * star (ψ.ofLp b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ψ.ofLp a * star (ψ.ofLp b) := by rw [htr, mul_one]

theorem trace_densityMatrix_mul_densityMatrix {n : ℕ} (ψ φ : QubitState n) :
    ((‖⟪ψ, φ⟫_ℂ‖ : ℂ) ^ 2) = (densityMatrix ψ * densityMatrix φ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, densityMatrix, Matrix.of_apply]
  have h1 : (∑ u, ∑ v, ψ.ofLp u * star (ψ.ofLp v) * (φ.ofLp v * star (φ.ofLp u))) =
      (∑ u, ψ.ofLp u * star (φ.ofLp u)) * (∑ v, star (ψ.ofLp v) * φ.ofLp v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1]
  have hinner : (∑ v : Fin n → ZMod 2, star (ψ.ofLp v) * φ.ofLp v) = ⟪ψ, φ⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hconj : (∑ u : Fin n → ZMod 2, ψ.ofLp u * star (φ.ofLp u)) = star ⟪ψ, φ⟫_ℂ := by
    rw [← hinner, star_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hinner, hconj, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem trace_weylMatrix_mul_densityMatrix {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    (weylMatrix x * densityMatrix ψ).trace = (weylExp ψ x : ℂ) := by
  rw [← inner_weylAction_eq_weylExp]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, densityMatrix, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, weylAction, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Complex.star_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

theorem trace_densityMatrix_mul_self {n : ℕ} (ψ : QubitState n) :
    (densityMatrix ψ * densityMatrix ψ).trace = (‖ψ‖ ^ 4 : ℂ) := by
  have hnorm : (∑ u : Fin n → ZMod 2, ψ.ofLp u * star (ψ.ofLp u)) = ((‖ψ‖ : ℂ) ^ 2) := by
    have hsq : (∑ u : Fin n → ZMod 2, ‖ψ.ofLp u‖ ^ 2) = ‖ψ‖ ^ 2 :=
      (EuclideanSpace.norm_sq_eq ψ).symm
    have hC : ((∑ u : Fin n → ZMod 2, ‖ψ.ofLp u‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) :=
      congrArg Complex.ofReal hsq
    push_cast at hC
    rw [← hC]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, densityMatrix, Matrix.of_apply]
  have h1 : (∑ u : Fin n → ZMod 2, ∑ v : Fin n → ZMod 2,
      ψ.ofLp u * star (ψ.ofLp v) * (ψ.ofLp v * star (ψ.ofLp u))) =
      (∑ u : Fin n → ZMod 2, ψ.ofLp u * star (ψ.ofLp u)) *
        (∑ v : Fin n → ZMod 2, ψ.ofLp v * star (ψ.ofLp v)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1, hnorm]
  norm_cast; ring

end WeylOperators

section Distributions

/-- Characteristic distribution `p_ψ(x) = 2^{-n} |⟨ψ | W_x | ψ⟩|²` (`main.tex:471-475`). -/
@[expose] def charDist {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * (weylExp ψ x) ^ 2

theorem charDist_eq_inv_two_pow_mul_sq {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    charDist ψ x = ((2 : ℝ) ^ n)⁻¹ * (weylExp ψ x) ^ 2 :=
  rfl

theorem charDist_eq_zero_iff {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    charDist ψ x = 0 ↔ weylExp ψ x = 0 := by
  have h2ne : ((2 : ℝ) ^ n)⁻¹ ≠ 0 := by positivity
  simp [charDist, h2ne]

/-- Weyl distribution `q_ψ(x) = ∑_{y ∈ 𝔽₂^{2n}} p_ψ(y) p_ψ(x + y)` (`main.tex:476-480`). -/
def weylDist {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) : ℝ :=
  ∑ y : PhaseSpace n, charDist ψ y * charDist ψ (x + y)

/-- Bell-difference-sampling expectation `γ = E_{x ~ q_ψ}[2^n p_ψ(x)]`
(`main.tex:501, 620, 724`). -/
def weylExpect {n : ℕ} (ψ : QubitState n) : ℝ :=
  ∑ x : PhaseSpace n, weylDist ψ x * ((2 : ℝ) ^ n * charDist ψ x)

theorem charDist_nonneg {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) : 0 ≤ charDist ψ x := by
  unfold charDist; positivity

theorem weylDist_nonneg {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) : 0 ≤ weylDist ψ x :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (charDist_nonneg ψ y) (charDist_nonneg ψ (x + y))

theorem weylExpect_nonneg {n : ℕ} (ψ : QubitState n) : 0 ≤ weylExpect ψ :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (weylDist_nonneg ψ x) (mul_nonneg (by positivity) (charDist_nonneg ψ x))

theorem two_pow_mul_charDist {n : ℕ} (ψ : QubitState n) (x : PhaseSpace n) :
    (2 : ℝ) ^ n * charDist ψ x = (weylExp ψ x) ^ 2 := by
  unfold charDist
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]

/-- **Symplectic Fourier self-duality** of `p_ψ`:
`∑_{x ∈ 𝔽₂^{2n}} (-1)^{[x, z]} p_ψ(x) = 2^n p_ψ(z)`. -/
theorem symplectic_fourier_charDist {n : ℕ} (ψ : QubitState n) (z : PhaseSpace n) :
    (∑ x : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val * charDist ψ x) =
      (2 : ℝ) ^ n * charDist ψ z := by
  let ρ := densityMatrix ψ
  have hway1 : (weylMatrix z * ρ * weylMatrix z * ρ).trace = ((weylExp ψ z : ℂ) ^ 2) := by
    have hmul : (weylMatrix z * ρ * weylMatrix z * ρ).trace =
        (weylMatrix z * ρ).trace * (weylMatrix z * ρ).trace := by
      have hfactor : ∀ a b : Fin n → ZMod 2,
          (weylMatrix z * ρ) a b = (weylMatrix z *ᵥ ψ.ofLp) a * star (ψ.ofLp b) := fun a b ↦ by
        simp only [ρ, Matrix.mul_apply, densityMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, mul_assoc]
      have hassoc : weylMatrix z * ρ * weylMatrix z * ρ =
          (weylMatrix z * ρ) * (weylMatrix z * ρ) := by simp [Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hfactor]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hmul, trace_weylMatrix_mul_densityMatrix, sq]
  have hway2 : (weylMatrix z * ρ * weylMatrix z * ρ).trace =
      ((2 : ℂ) ^ n)⁻¹ * ∑ x : PhaseSpace n, (-1 : ℂ) ^ (sympInner x z).val *
        (weylExp ψ x : ℂ) ^ 2 := by
    have hexp : ρ = ((2 : ℂ) ^ n)⁻¹ • ∑ x : PhaseSpace n, (weylExp ψ x : ℂ) • weylMatrix x := by
      have h := matrix_eq_weyl_expansion (densityMatrix ψ)
      simp_rw [trace_weylMatrix_mul_densityMatrix] at h
      exact h
    have hconj_ρ : weylMatrix z * ρ * weylMatrix z =
        ((2 : ℂ) ^ n)⁻¹ • ∑ x : PhaseSpace n,
          ((-1 : ℂ) ^ (sympInner x z).val * (weylExp ψ x : ℂ)) • weylMatrix x := by
      conv_lhs => rw [hexp]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        weylMatrix_mul_comm_symplectic x z, Matrix.mul_smul, ← Matrix.mul_assoc,
        weylMatrix_mul_self, Matrix.one_mul, smul_smul, mul_comm]
    rw [hconj_ρ, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_weylMatrix_mul_densityMatrix, smul_eq_mul]
    ring
  have hC : (((2 : ℝ) ^ n * charDist ψ z : ℝ) : ℂ) =
      ((∑ x : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val * charDist ψ x : ℝ) : ℂ) := by
    rw [two_pow_mul_charDist]
    push_cast
    rw [← hway1, hway2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [charDist]
    push_cast
    ring
  exact_mod_cast hC.symm

/-- **Proposition 5, bullet 1** (`prop:property-ppsi`, `main.tex:486`): `∑_x p_ψ(x) = 1`. -/
theorem sum_charDist_eq_one {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (∑ x : PhaseSpace n, charDist ψ x) = 1 := by
  have h := symplectic_fourier_charDist ψ 0
  simp only [sympInner_zero_right, ZMod.val_zero, pow_zero, one_mul, two_pow_mul_charDist,
    weylExp_zero, hψ, one_pow] at h
  exact h

/-- **Proposition 5, bullet 2** (`prop:property-ppsi`, `main.tex:487`): `p_ψ(x) ≤ 2^{-n}`. -/
theorem charDist_le_inv_two_pow {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (x : PhaseSpace n) :
    charDist ψ x ≤ ((2 : ℝ) ^ n)⁻¹ := by
  unfold charDist
  have habs : |weylExp ψ x| ≤ 1 := by simpa [hψ] using abs_weylExp_le ψ x
  have hsq : (weylExp ψ x) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (weylExp ψ x), abs_nonneg (weylExp ψ x)]
  calc ((2 : ℝ) ^ n)⁻¹ * (weylExp ψ x) ^ 2
      ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((2 : ℝ) ^ n)⁻¹ := mul_one _

theorem sum_weylDist_eq_one {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (∑ x : PhaseSpace n, weylDist ψ x) = 1 := by
  simp only [weylDist]
  rw [Finset.sum_comm]
  have hinner : ∀ y : PhaseSpace n,
      (∑ x : PhaseSpace n, charDist ψ y * charDist ψ (x + y)) = charDist ψ y := fun y ↦ by
    rw [← Finset.mul_sum]
    have hshift : (∑ x : PhaseSpace n, charDist ψ (x + y)) = ∑ x : PhaseSpace n, charDist ψ x :=
      Fintype.sum_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl
    rw [hshift, sum_charDist_eq_one hψ, mul_one]
  simp_rw [hinner, sum_charDist_eq_one hψ]

theorem sum_weylDist_mul_weylExp_sq {n : ℕ} (ψ : QubitState n) :
    (∑ x : PhaseSpace n, weylDist ψ x * (weylExp ψ x) ^ 2) = weylExpect ψ := by
  unfold weylExpect
  refine Finset.sum_congr rfl fun x _ ↦ by rw [two_pow_mul_charDist]

/-- Double-sum representation of `weylExpect` in terms of `charDist`:
`E_{x ~ q_ψ}[2^n p_ψ(x)] = ∑_{x, y} 2^n p_ψ(x) p_ψ(y) p_ψ(x + y)`. -/
theorem weylExpect_eq_double_sum_charDist {n : ℕ} (ψ : QubitState n) :
    weylExpect ψ = ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
      (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) := by
  unfold weylExpect weylDist
  calc ∑ z : PhaseSpace n, (∑ y : PhaseSpace n, charDist ψ y * charDist ψ (z + y)) *
          ((2 : ℝ) ^ n * charDist ψ z)
      = ∑ y : PhaseSpace n, ∑ z : PhaseSpace n,
          (2 : ℝ) ^ n * charDist ψ y * charDist ψ (z + y) * charDist ψ z := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ∑ y : PhaseSpace n, ∑ x : PhaseSpace n,
          (2 : ℝ) ^ n * charDist ψ y * charDist ψ x * charDist ψ (x + y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun z ↦ ?_
        have hzy : z + y + y = z := by rw [add_assoc, phaseSpace_add_self, add_zero]
        simp [hzy]
    _ = ∑ x : PhaseSpace n, ∑ y : PhaseSpace n,
          (2 : ℝ) ^ n * charDist ψ x * charDist ψ y * charDist ψ (x + y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Exact 6th-moment representation of the Bell-difference-sampling expectation:
`E_{x ~ q_ψ}[2^n p_ψ(x)] = ∑_z p_ψ(z) (2^n p_ψ(z))² = 2^{-n} ∑_z |⟨ψ | W_z | ψ⟩|^6`. -/
theorem weylExpect_eq_sum_cube {n : ℕ} (ψ : QubitState n) :
    weylExpect ψ = ∑ z : PhaseSpace n, charDist ψ z * ((2 : ℝ) ^ n * charDist ψ z) ^ 2 := by
  unfold weylExpect
  have hexp : ∀ x : PhaseSpace n, (2 : ℝ) ^ n * charDist ψ x =
      ∑ z : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val * charDist ψ z := fun x ↦ by
    have h := symplectic_fourier_charDist ψ x
    rw [← h]
    refine Finset.sum_congr rfl fun z _ ↦ by rw [sympInner_comm]
  have hrew : (∑ x : PhaseSpace n, weylDist ψ x * ((2 : ℝ) ^ n * charDist ψ x)) =
      ∑ x : PhaseSpace n, ∑ z : PhaseSpace n,
        weylDist ψ x * ((-1 : ℝ) ^ (sympInner x z).val * charDist ψ z) := by
    refine Finset.sum_congr rfl fun x _ ↦ by rw [hexp x, Finset.mul_sum]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h1 : (∑ x : PhaseSpace n, weylDist ψ x * ((-1 : ℝ) ^ (sympInner x z).val *
      charDist ψ z)) = charDist ψ z *
        ∑ x : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val * weylDist ψ x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1]; congr 1
  simp only [weylDist, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ y : PhaseSpace n,
      (∑ x : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val *
        (charDist ψ y * charDist ψ (x + y))) =
      ((-1 : ℝ) ^ (sympInner y z).val * charDist ψ y) * ((2 : ℝ) ^ n * charDist ψ z) := by
    intro y
    have hshift : (∑ x : PhaseSpace n, (-1 : ℝ) ^ (sympInner x z).val *
        (charDist ψ y * charDist ψ (x + y))) =
        ∑ u : PhaseSpace n, (-1 : ℝ) ^ (sympInner (u + y) z).val *
          (charDist ψ y * charDist ψ u) := by
      refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
      have hx : x + y + y = x := by rw [add_assoc, phaseSpace_add_self, add_zero]
      simp [hx]
    rw [hshift, ← symplectic_fourier_charDist ψ z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sympInner_add_left, zmod2_neg_one_pow_add]
    ring
  simp_rw [hinner, ← Finset.sum_mul, symplectic_fourier_charDist ψ z, sq]

theorem weylExpect_eq_sum_sixth_pow {n : ℕ} (ψ : QubitState n) :
    weylExpect ψ = ((2 : ℝ) ^ n)⁻¹ * ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 := by
  rw [weylExpect_eq_sum_cube, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [two_pow_mul_charDist]
  unfold charDist
  ring

/-- **Proposition 5, bullet 3 (upper inequality)** (`prop:property-ppsi`, `main.tex:488`):
`E_{x ~ q_ψ}[2^n p_ψ(x)] ≤ E_{x ~ p_ψ}[2^n p_ψ(x)]`. -/
theorem weylExpect_le_charExpect {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    weylExpect ψ ≤ ∑ x : PhaseSpace n, charDist ψ x * ((2 : ℝ) ^ n * charDist ψ x) := by
  rw [weylExpect_eq_sum_cube]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hle1 : (2 : ℝ) ^ n * charDist ψ z ≤ 1 := by
    rw [two_pow_mul_charDist]
    have habs : |weylExp ψ z| ≤ 1 := by simpa [hψ] using abs_weylExp_le ψ z
    nlinarith [sq_abs (weylExp ψ z), abs_nonneg (weylExp ψ z)]
  have hnn : 0 ≤ (2 : ℝ) ^ n * charDist ψ z := mul_nonneg (by positivity) (charDist_nonneg ψ z)
  have hsq : ((2 : ℝ) ^ n * charDist ψ z) ^ 2 ≤ (2 : ℝ) ^ n * charDist ψ z := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq (charDist_nonneg ψ z)

/-- **Proposition 5, bullet 3 (lower inequality)** (`prop:property-ppsi`, `main.tex:488`):
`(E_{x ~ p_ψ}[2^n p_ψ(x)])² ≤ E_{x ~ q_ψ}[2^n p_ψ(x)]`. -/
theorem charExpect_sq_le_weylExpect {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (∑ x : PhaseSpace n, charDist ψ x * ((2 : ℝ) ^ n * charDist ψ x)) ^ 2 ≤ weylExpect ψ := by
  rw [weylExpect_eq_sum_cube]
  let f : PhaseSpace n → ℝ := fun z ↦ (2 : ℝ) ^ n * charDist ψ z
  let μ : ℝ := ∑ z : PhaseSpace n, charDist ψ z * f z
  have hnn : 0 ≤ ∑ z : PhaseSpace n, charDist ψ z * (f z - μ) ^ 2 :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (charDist_nonneg ψ z) (sq_nonneg _)
  have hexp : (∑ z : PhaseSpace n, charDist ψ z * (f z - μ) ^ 2) =
      (∑ z : PhaseSpace n, charDist ψ z * (f z) ^ 2) - μ ^ 2 := by
    have hterm : ∀ z : PhaseSpace n, charDist ψ z * (f z - μ) ^ 2 =
        charDist ψ z * (f z) ^ 2 - 2 * μ * (charDist ψ z * f z) + μ ^ 2 * charDist ψ z :=
      fun z ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_charDist_eq_one hψ]
    change (∑ z, charDist ψ z * f z ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
    ring
  linarith

theorem weylExpect_le_one {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) : weylExpect ψ ≤ 1 := by
  calc weylExpect ψ
      ≤ ∑ x : PhaseSpace n, charDist ψ x * ((2 : ℝ) ^ n * charDist ψ x) :=
        weylExpect_le_charExpect hψ
    _ ≤ ∑ x : PhaseSpace n, charDist ψ x * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (charDist_nonneg ψ x)
        rw [two_pow_mul_charDist]
        have habs : |weylExp ψ x| ≤ 1 := by simpa [hψ] using abs_weylExp_le ψ x
        nlinarith [sq_abs (weylExp ψ x), abs_nonneg (weylExp ψ x)]
    _ = 1 := by simp [sum_charDist_eq_one hψ]

end Distributions

section SubspacesAndStabilizers

/-- Symplectic orthogonal complement `V^⊥ = {z : ∀ x ∈ V, [x, z] = 0}`. -/
@[expose] def sympOrth {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) :
    Submodule (ZMod 2) (PhaseSpace n) where
  carrier := {z : PhaseSpace n | ∀ x ∈ V, sympInner x z = 0}
  add_mem' := fun {a b} ha hb x hx ↦ by rw [sympInner_add_right, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ ↦ sympInner_zero_right x
  smul_mem' := fun c {a} ha x hx ↦ by rw [sympInner_smul_right, ha x hx, mul_zero]

/-- Character orthogonality on a subspace `V ≤ 𝔽₂^{2n}`:
`∑_{x ∈ V} (-1)^{[x, z]} = |V|` if `z ∈ V^⊥`, else `0`. -/
theorem sum_neg_one_pow_sympInner_subspace {n : ℕ}
    (V : Submodule (ZMod 2) (PhaseSpace n)) (z : PhaseSpace n) :
    let _ : DecidablePred (· ∈ V) := Classical.decPred _
    let _ : Decidable (z ∈ sympOrth V) := Classical.dec _
    (∑ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val) =
      if z ∈ sympOrth V then (Nat.card V : ℝ) else 0 := by
  classical
  by_cases hz : z ∈ sympOrth V
  · simp only [hz, ↓reduceIte]
    have h1 : ∀ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val = 1 := fun x ↦ by
      rw [hz x.1 x.2, ZMod.val_zero, pow_zero]
    simp [h1, Nat.card_eq_fintype_card]
  · simp only [hz, ↓reduceIte]
    have hex : ∃ v : V, sympInner v.1 z ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz fun x hx ↦ hall ⟨x, hx⟩
    obtain ⟨v, hv⟩ := hex
    have hv1 : sympInner v.1 z = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hv
    set S : ℝ := ∑ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val
    have hshift : S = -S := by
      calc S = ∑ x : V, (-1 : ℝ) ^ (sympInner (x + v).1 z).val :=
            (Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : V, -((-1 : ℝ) ^ (sympInner x.1 z).val) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            change (-1 : ℝ) ^ (sympInner (x.1 + v.1) z).val = _
            rw [sympInner_add_left, hv1, zmod2_neg_one_pow_add, ZMod.val_one, pow_one, mul_neg_one]
        _ = -S := Finset.sum_neg_distrib _
    linarith

/-- Symplectic dimension duality `|V| · |V^⊥| = 4^n`. -/
theorem card_mul_card_sympOrth {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) :
    Nat.card V * Nat.card (sympOrth V) = 4 ^ n := by
  classical
  have hreal : ((Nat.card V * Nat.card (sympOrth V) : ℕ) : ℝ) = ((4 ^ n : ℕ) : ℝ) := by
    have h1 : (∑ z : PhaseSpace n, ∑ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val) = (4 : ℝ) ^ n := by
      rw [Finset.sum_comm]
      simp_rw [sum_neg_one_pow_sympInner]
      rw [Finset.sum_eq_single (0 : V)]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ 0 := fun h ↦ hx (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ z : PhaseSpace n, ∑ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val) =
        (Nat.card V : ℝ) * (Nat.card (sympOrth V) : ℝ) := by
      simp_rw [sum_neg_one_pow_sympInner_subspace]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      congr 1
      have hcard : (Finset.univ.filter fun z : PhaseSpace n ↦ z ∈ sympOrth V).card =
          Fintype.card (sympOrth V) := by
        rw [← Fintype.card_subtype]
      rw [hcard, Nat.card_eq_fintype_card]
    push_cast
    linarith
  exact_mod_cast hreal

/-- **Subspace coset inequality** (Corollary 4.11 of Arunachalam–Dutt 2024, `main.tex:1053`):
for every subspace `V ≤ 𝔽₂^{2n}` and shift `y ∈ 𝔽₂^{2n}`,
`∑_{x ∈ V} p_ψ(x + y) ≤ ∑_{x ∈ V} p_ψ(x)`. -/
theorem sum_charDist_coset_le_subspace {n : ℕ} (ψ : QubitState n)
    (V : Submodule (ZMod 2) (PhaseSpace n)) (y : PhaseSpace n) :
    let _ : DecidablePred (· ∈ V) := Classical.decPred _
    (∑ x : V, charDist ψ (x.1 + y)) ≤ ∑ x : V, charDist ψ x.1 := by
  classical
  dsimp only
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hform : ∀ u : PhaseSpace n, (∑ x : V, charDist ψ (x.1 + u)) =
      ((2 : ℝ) ^ n)⁻¹ * (Nat.card V : ℝ) *
        ∑ z : PhaseSpace n, if z ∈ sympOrth V then
          (-1 : ℝ) ^ (sympInner u z).val * charDist ψ z else 0 := fun u ↦ by
    have hp : ∀ w : PhaseSpace n, charDist ψ w =
        ((2 : ℝ) ^ n)⁻¹ * ∑ z : PhaseSpace n, (-1 : ℝ) ^ (sympInner w z).val * charDist ψ z := by
      intro w
      have h := symplectic_fourier_charDist ψ w
      have hsym : (∑ z : PhaseSpace n, (-1 : ℝ) ^ (sympInner w z).val * charDist ψ z) =
          (2 : ℝ) ^ n * charDist ψ w := by
        rw [← h]; refine Finset.sum_congr rfl fun z _ ↦ by rw [sympInner_comm]
      rw [hsym, ← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
    have hrew : (∑ x : V, charDist ψ (x.1 + u)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : V, ∑ z : PhaseSpace n,
          (-1 : ℝ) ^ (sympInner (x.1 + u) z).val * charDist ψ z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ hp (x.1 + u)
    rw [hrew, mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsplit : (∑ x : V, (-1 : ℝ) ^ (sympInner (x.1 + u) z).val * charDist ψ z) =
        (∑ x : V, (-1 : ℝ) ^ (sympInner x.1 z).val) *
          ((-1 : ℝ) ^ (sympInner u z).val * charDist ψ z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sympInner_add_left, zmod2_neg_one_pow_add]; ring
    rw [hsplit, sum_neg_one_pow_sympInner_subspace]
    by_cases hz : z ∈ sympOrth V <;> simp [hz]
  have h0 := hform 0
  simp only [add_zero] at h0
  rw [hform y, h0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ sympOrth V
  · simp only [hz, ↓reduceIte, sympInner_zero_left, ZMod.val_zero, pow_zero, one_mul]
    have hle1 : (-1 : ℝ) ^ (sympInner y z).val ≤ 1 := by
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (sympInner y z) with h | h <;> rw [h] <;> norm_num [ZMod.val_zero, ZMod.val_one]
    calc (-1 : ℝ) ^ (sympInner y z).val * charDist ψ z
        ≤ 1 * charDist ψ z := mul_le_mul_of_nonneg_right hle1 (charDist_nonneg ψ z)
      _ = charDist ψ z := one_mul _
  · simp [hz]

/-- An **isotropic subspace** of `𝔽₂^{2n}`: `[x, y] = 0` for all `x, y ∈ V` (`main.tex:448-450`). -/
@[expose] def IsIsotropic {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, sympInner x y = 0

theorem not_isIsotropic_iff {n : ℕ} {V : Submodule (ZMod 2) (PhaseSpace n)} :
    ¬ IsIsotropic V ↔ ∃ x ∈ V, ∃ y ∈ V, sympInner x y = 1 := by
  constructor
  · intro h
    unfold IsIsotropic at h
    push Not at h
    obtain ⟨x, hx, y, hy, hne⟩ := h
    have h1 : sympInner x y = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hne
    exact ⟨x, hx, y, hy, h1⟩
  · rintro ⟨x, hx, y, hy, h1⟩ hiso
    have h0 := hiso x hx y hy
    rw [h1] at h0
    exact one_ne_zero h0

/-- A **Lagrangian subspace** of `𝔽₂^{2n}`: isotropic with `|V| = 2^n` (`main.tex:449-450`). -/
@[expose] def IsLagrangian {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) : Prop :=
  IsIsotropic V ∧ Nat.card V = 2 ^ n

theorem card_le_two_pow_of_isIsotropic {n : ℕ} {V : Submodule (ZMod 2) (PhaseSpace n)}
    (hiso : IsIsotropic V) : Nat.card V ≤ 2 ^ n := by
  classical
  have hle : V ≤ sympOrth V := fun x hx y hy ↦ hiso y hy x hx
  have hcard_le : Nat.card V ≤ Nat.card (sympOrth V) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let f : V → sympOrth V := fun x ↦ ⟨x.1, hle x.2⟩
    exact Fintype.card_le_of_injective f fun a b h ↦
      Subtype.ext (congrArg (fun x : sympOrth V ↦ x.1) h)
  have hprod := card_mul_card_sympOrth V
  have hsq : Nat.card V * Nat.card V ≤ 2 ^ n * 2 ^ n := by
    calc Nat.card V * Nat.card V
        ≤ Nat.card V * Nat.card (sympOrth V) := Nat.mul_le_mul_left _ hcard_le
      _ = 4 ^ n := hprod
      _ = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  by_contra hlt
  push Not at hlt
  have hgt : 2 ^ n * 2 ^ n < Nat.card V * Nat.card V := Nat.mul_lt_mul'' hlt hlt
  omega

theorem sympOrth_eq_self_of_isLagrangian {n : ℕ} {L : Submodule (ZMod 2) (PhaseSpace n)}
    (hL : IsLagrangian L) : sympOrth L = L := by
  classical
  have hle : L ≤ sympOrth L := fun x hx y hy ↦ hL.1 y hy x hx
  have hprod := card_mul_card_sympOrth L
  rw [hL.2] at hprod
  have hcard_orth : Nat.card (sympOrth L) = 2 ^ n := by
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4] at hprod
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hprod
  have hfin : (L : Set (PhaseSpace n)).toFinset = (sympOrth L : Set (PhaseSpace n)).toFinset := by
    refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hle) ?_
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    change Nat.card (sympOrth L) ≤ Nat.card L
    rw [hL.2, hcard_orth]
  ext x
  have := Finset.ext_iff.mp hfin x
  simpa using this.symm

/-- An `n`-qubit **stabilizer state**: a unit state `|φ⟩` that is a simultaneous `±1` eigenstate
of all Weyl operators in some Lagrangian subspace `L ≤ 𝔽₂^{2n}`. -/
@[expose] def IsStabilizerState {n : ℕ} (φ : QubitState n) : Prop :=
  ‖φ‖ = 1 ∧ ∃ (L : Submodule (ZMod 2) (PhaseSpace n)) (s : PhaseSpace n → ℤ),
    IsLagrangian L ∧ (∀ x ∈ L, s x = 1 ∨ s x = -1) ∧
    (∀ x ∈ L, weylAction x φ = (s x : ℂ) • φ)

/-- **Stabilizer fidelity** `F_S(|ψ⟩) = max_{|S⟩ ∈ STAB_n} |⟨ψ | S⟩|²` (`main.tex:340`). -/
@[expose] def stabilizerFidelity {n : ℕ} (ψ : QubitState n) : ℝ :=
  sSup {r : ℝ | ∃ φ : QubitState n, IsStabilizerState φ ∧ r = ‖⟪ψ, φ⟫_ℂ‖ ^ 2}

/-- Computational basis state `|0^n⟩`. -/
def basisZeroState (n : ℕ) : QubitState n :=
  WithLp.toLp 2 (Pi.single (0 : Fin n → ZMod 2) (1 : ℂ))

theorem isStabilizerState_basisZero (n : ℕ) :
    IsStabilizerState (basisZeroState n) := by
  have hnorm : ‖basisZeroState n‖ = 1 := by
    have hsq : ‖basisZeroState n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [basisZeroState]
      rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (basisZeroState n)]
  let L₀ : Submodule (ZMod 2) (PhaseSpace n) :=
    { carrier := {x : PhaseSpace n | x.1 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change a.1 + b.1 = 0
        rw [show a.1 = 0 from ha, show b.1 = 0 from hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by
        change c • a.1 = 0
        rw [show a.1 = 0 from ha, smul_zero] }
  refine ⟨hnorm, L₀, fun _ ↦ 1, ⟨fun x hx y hy ↦ ?_, ?_⟩, fun _ _ ↦ Or.inl rfl, ?_⟩
  · have hx1 : x.1 = 0 := hx
    have hy1 : y.1 = 0 := hy
    exact sympInner_eq_zero_of_fst_eq_zero hx1 hy1
  · classical
    rw [Nat.card_eq_fintype_card]
    let e : L₀ ≃ (Fin n → ZMod 2) :=
      { toFun := fun x ↦ x.1.2
        invFun := fun b ↦ ⟨(0, b), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, ha⟩ ↦ Subtype.ext (Prod.ext (show a = 0 from ha).symm rfl)
        right_inv := fun _ ↦ rfl }
    have := Fintype.card_congr e
    simpa using this
  · intro x hx
    have hx1 : x.1 = 0 := hx
    ext u
    simp only [weylAction, basisZeroState, Matrix.mulVec, dotProduct, Int.cast_one, one_smul]
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · simp only [Pi.single_eq_same, mul_one, weylMatrix_apply, hx1, add_zero, zmod2HammingDot,
        zmod2Dot_zero_right, ZMod.val_zero, pow_zero, mul_one]
      by_cases hu : u = 0
      · subst hu; simp
      · simp [hu]
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem stabilizerFidelity_bddAbove {n : ℕ} (ψ : QubitState n) :
    BddAbove {r : ℝ | ∃ φ : QubitState n, IsStabilizerState φ ∧ r = ‖⟪ψ, φ⟫_ℂ‖ ^ 2} := by
  refine ⟨‖ψ‖ ^ 2, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  calc ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ (‖ψ‖ * ‖φ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ φ) 2
    _ = ‖ψ‖ ^ 2 := by rw [hφ.1, mul_one]

theorem norm_inner_sq_le_stabilizerFidelity {n : ℕ} (ψ : QubitState n) {φ : QubitState n}
    (hφ : IsStabilizerState φ) : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ stabilizerFidelity ψ :=
  le_csSup (stabilizerFidelity_bddAbove ψ) ⟨φ, hφ, rfl⟩

theorem stabilizerFidelity_nonneg {n : ℕ} (ψ : QubitState n) : 0 ≤ stabilizerFidelity ψ :=
  (sq_nonneg _).trans (norm_inner_sq_le_stabilizerFidelity ψ (isStabilizerState_basisZero n))

theorem stabilizerFidelity_le_one {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    stabilizerFidelity ψ ≤ 1 := by
  refine csSup_le ⟨_, _, isStabilizerState_basisZero n, rfl⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  calc ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ (‖ψ‖ * ‖φ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ψ φ) 2
    _ = 1 := by rw [hψ, hφ.1]; norm_num

end SubspacesAndStabilizers

end Papers.arxiv_2410_21811
