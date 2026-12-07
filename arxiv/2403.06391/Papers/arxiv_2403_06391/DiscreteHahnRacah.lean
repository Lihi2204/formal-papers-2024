module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.DiscreteMomentsGeneral
public import PaperLib.Analysis.OrthogonalPolynomials.Hahn

/-!
# Exact Krylov Moments for the Hahn and Racah Discrete Systems

Formalizes Section 5.4 of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v2`): the Hahn (`\eqref{Hn}`) and Racah (`\eqref{Ra}`) finite
discrete birth-death systems, verified under standard Lean axioms using
`Polynomial.hahnPoly`, `Hypergeometric.racahPolynomial`, and
`Hypergeometric.map_sum_eq_smul_of_bidiagonal`.

## Main declarations

- `hahnB`, `hahnD`, `hahnEta`, `hahnE`, `hahnA`, `hahnC`, `hahnP`: Hahn system data.
- `hahn_system_moments`, `krylovMoment_hahn`: double-commutator closure and exact moments
  (`\eqref{Hn}`) for the Hahn system.
- `racahTd`, `racahB`, `racahD`, `racahEta`, `racahE`, `racahA`, `racahC`, `racahP`: Racah
  system data.
- `racah_system_moments`, `krylovMoment_racah`: double-commutator closure and exact moments
  (`\eqref{Ra}`) for the Racah system.

## Source correspondence

- `main.tex` `\label{sec:HnRa}` (`main.tex:1099-1161`), equations `\eqref{Hn}` and `\eqref{Ra}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_06391

public section

section PochhammerHelpers

private lemma ascPochhammer_eval_succ_left (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

private lemma ascPochhammer_eval_ne_zero_of_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≠ 0 :=
  (ascPochhammer_pos k a ha).ne'

private lemma ascPochhammer_eval_neg_nat_ne_zero {k N : ℕ} (hk : k ≤ N) :
    (ascPochhammer ℝ k).eval (-(N : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨j, hj_lt, hj_eq⟩ := (ascPochhammer_eval_eq_zero_iff k (-(N : ℝ))).mp h0
  rw [neg_neg] at hj_eq
  have hjN : j = N := Nat.cast_injective hj_eq
  omega

private lemma terminatingGeneralized_swap_trunc {p q : ℕ} {a : Fin p → ℝ} (b : Fin q → ℝ)
    (z : ℝ) {m n : ℕ} {i₀ i₁ : Fin p} (hm : a i₀ = -(m : ℝ)) (hn : a i₁ = -(n : ℝ)) :
    Hypergeometric.terminatingGeneralized m a b z =
      Hypergeometric.terminatingGeneralized n a b z := by
  rw [Hypergeometric.terminatingGeneralized_eq_sum_range_of_le b z hm (le_max_left m n),
    Hypergeometric.terminatingGeneralized_eq_sum_range_of_le b z hn (le_max_right m n)]

private lemma add_div_mul_eq {x y d0 d1 d2 : ℝ} (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    x / (d1 * d2) + y / (d0 * d1) = (d0 * x + d2 * y) / (d0 * d1 * d2) := by
  field_simp

private lemma hahn_ratio_cancel {p1 p2 d1 d2 d3 r : ℝ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hd3 : d3 ≠ 0) :
    (-p1 / (d1 * d2)) * (-p2 / (d2 * d3)) * (d2 ^ 2 * r) = (p1 / d1) * (p2 / d3) * r := by
  field_simp

private lemma racah_ratio_cancel {p1 p2 d1 d2 d3 r : ℝ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (hd3 : d3 ≠ 0) :
    (p1 / (d1 * d2)) * (p2 / (d2 * d3)) * (d2 ^ 2 * r) = (p1 / d1) * r * (p2 / d3) := by
  field_simp

private def pochQuad (k : ℕ) (s t : ℝ) : ℝ :=
  (ascPochhammer ℝ k).eval (-t) * (ascPochhammer ℝ k).eval (t + s)

private lemma pochQuad_zero (s t : ℝ) : pochQuad 0 s t = 1 := by
  simp [pochQuad]

private lemma pochQuad_succ_eq (j : ℕ) (s t : ℝ) :
    pochQuad (j + 1) s t = (-t + j) * (t + s + j) * pochQuad j s t := by
  rw [pochQuad, pochQuad, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  ring

private lemma pochQuad_succ_sub_add_one (j : ℕ) (s t : ℝ) :
    pochQuad (j + 1) s t - pochQuad (j + 1) s (t + 1) =
      (j + 1) * (2 * t + s + 1) *
        ((ascPochhammer ℝ j).eval (-t) * (ascPochhammer ℝ j).eval (t + s + 1)) := by
  rw [pochQuad, pochQuad, ascPochhammer_succ_eval j (-t),
    ascPochhammer_eval_succ_left j (t + s),
    show -(t + 1) = -t - 1 by ring,
    ascPochhammer_eval_succ_left j (-t - 1),
    show -t - 1 + 1 = -t by ring,
    show t + 1 + s = t + s + 1 by ring,
    ascPochhammer_succ_eval j (t + s + 1)]
  ring

private lemma pochQuad_succ_sub_sub_one (j : ℕ) (s t : ℝ) :
    pochQuad (j + 1) s t - pochQuad (j + 1) s (t - 1) =
      -(j + 1) * (2 * t + s - 1) *
        ((ascPochhammer ℝ j).eval (-t + 1) * (ascPochhammer ℝ j).eval (t + s)) := by
  rw [pochQuad, pochQuad, ascPochhammer_eval_succ_left j (-t),
    ascPochhammer_succ_eval j (t + s),
    show -(t - 1) = -t + 1 by ring,
    ascPochhammer_succ_eval j (-t + 1),
    show t - 1 + s = t + s - 1 by ring,
    ascPochhammer_eval_succ_left j (t + s - 1),
    show t + s - 1 + 1 = t + s by ring]
  ring

private lemma mul_pochQuad_shift_right (j : ℕ) (s t : ℝ) :
    (t + s) * ((ascPochhammer ℝ j).eval (-t) * (ascPochhammer ℝ j).eval (t + s + 1)) =
      (t + s + j) * pochQuad j s t := by
  rw [pochQuad, mul_left_comm (t + s), ← ascPochhammer_eval_succ_left j (t + s),
    ascPochhammer_succ_eval j (t + s)]
  ring

private lemma mul_pochQuad_shift_left (j : ℕ) (s t : ℝ) :
    t * ((ascPochhammer ℝ j).eval (-t + 1) * (ascPochhammer ℝ j).eval (t + s)) =
      (t - j) * pochQuad j s t := by
  have h1 : t * (ascPochhammer ℝ j).eval (-t + 1) =
      -((-t + j) * (ascPochhammer ℝ j).eval (-t)) := by
    have h := ascPochhammer_eval_succ_left j (-t)
    rw [ascPochhammer_succ_eval] at h
    linarith
  rw [pochQuad, ← mul_assoc, h1]
  ring

private lemma sum_natCast_sq (N : ℕ) :
    ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

end PochhammerHelpers

section HahnSystem

/-- Birth rate `B(x) = (x + a)(N - x)` for the Hahn system. -/
def hahnB (N : ℕ) (a : ℝ) (x : ℕ) : ℝ := ((x : ℝ) + a) * ((N : ℝ) - (x : ℝ))

/-- Definitional expansion of `hahnB`. -/
theorem hahnB_def (N : ℕ) (a : ℝ) (x : ℕ) :
    hahnB N a x = ((x : ℝ) + a) * ((N : ℝ) - (x : ℝ)) := by rfl

/-- Death rate `D(x) = x(b + N - x)` for the Hahn system. -/
def hahnD (N : ℕ) (b : ℝ) (x : ℕ) : ℝ := (x : ℝ) * (b + (N : ℝ) - (x : ℝ))

/-- Definitional expansion of `hahnD`. -/
theorem hahnD_def (N : ℕ) (b : ℝ) (x : ℕ) :
    hahnD N b x = (x : ℝ) * (b + (N : ℝ) - (x : ℝ)) := by rfl

/-- Sinusoidal coordinate `η(x) = x` for the Hahn system. -/
def hahnEta (x : ℕ) : ℝ := (x : ℝ)

/-- Definitional expansion of `hahnEta`. -/
theorem hahnEta_def (x : ℕ) : hahnEta x = (x : ℝ) := by rfl

/-- Energy eigenvalue `ℰ(n) = n(n + a + b - 1)` for the Hahn system. -/
def hahnE (a b : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + a + b - 1)

/-- Definitional expansion of `hahnE`. -/
theorem hahnE_def (a b : ℝ) (n : ℕ) :
    hahnE a b n = (n : ℝ) * ((n : ℝ) + a + b - 1) := by rfl

/-- Upper three-term recurrence coefficient `A_n` for the Hahn system. -/
def hahnA (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - (n : ℝ)) /
    ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b))

/-- Definitional expansion of `hahnA`. -/
theorem hahnA_def (N : ℕ) (a b : ℝ) (n : ℕ) :
    hahnA N a b n =
      -((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - (n : ℝ)) /
        ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b)) := by rfl

/-- Lower three-term recurrence coefficient `C_n` for the Hahn system. -/
def hahnC (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  -(n : ℝ) * ((n : ℝ) + b - 1) * ((n : ℝ) + a + b + (N : ℝ) - 1) /
    ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b))

/-- Definitional expansion of `hahnC`. -/
theorem hahnC_def (N : ℕ) (a b : ℝ) (n : ℕ) :
    hahnC N a b n =
      -(n : ℝ) * ((n : ℝ) + b - 1) * ((n : ℝ) + a + b + (N : ℝ) - 1) /
        ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b)) := by rfl

/-- Hahn eigenpolynomial `P_n(y) = H_n(y; a - 1, b - 1, N)` via `Polynomial.hahnPoly`. -/
def hahnP (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (Polynomial.hahnPoly (a - 1) (b - 1) N n).eval y

/-- Definitional expansion of `hahnP`. -/
theorem hahnP_def (N : ℕ) (a b : ℝ) (n : ℕ) (y : ℝ) :
    hahnP N a b n y = (Polynomial.hahnPoly (a - 1) (b - 1) N n).eval y := by rfl

/-- Double-commutator polynomial `R_0` for the Hahn system. -/
def hahnR0 (a b : ℝ) : ℝ[X] := C ((a + b - 2) * (a + b)) + C 4 * X

/-- Definitional expansion of `hahnR0`. -/
theorem hahnR0_def (a b : ℝ) : hahnR0 a b = C ((a + b - 2) * (a + b)) + C 4 * X := by rfl

/-- Double-commutator polynomial `R_1` for the Hahn system. -/
def hahnR1 : ℝ[X] := C 2

/-- Definitional expansion of `hahnR1`. -/
theorem hahnR1_def : hahnR1 = C 2 := by rfl

/-- Double-commutator polynomial `R_{-1}` for the Hahn system. -/
def hahnRm1 (N : ℕ) (a b : ℝ) : ℝ[X] :=
  C (-(N : ℝ) * a * (a + b - 2)) + C (-2 * (N : ℝ) + a - b) * X

/-- Definitional expansion of `hahnRm1`. -/
theorem hahnRm1_def (N : ℕ) (a b : ℝ) :
    hahnRm1 N a b = C (-(N : ℝ) * a * (a + b - 2)) + C (-2 * (N : ℝ) + a - b) * X := by rfl

/-- Positivity and boundary conditions for Hahn birth-death rates. -/
theorem isBirthDeathRates_hahn (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsBirthDeathRates N (hahnB N a) (hahnD N b) := by
  rw [isBirthDeathRates_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hahnB_def]
    have hxN : (x : ℝ) < N := Nat.cast_lt.mpr hx
    exact mul_pos (by positivity) (sub_pos.mpr hxN)
  · intro x hx1 hxN
    rw [hahnD_def]
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx1
    have hle : (x : ℝ) ≤ N := Nat.cast_le.mpr hxN
    exact mul_pos hx_pos (by linarith)
  · simp [hahnD_def]
  · simp [hahnB_def]

/-- Distinctness of Hahn energy eigenvalues `ℰ(n)` for `a, b > 0`. -/
theorem hahnE_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m n : ℕ} (hmn : m ≠ n) :
    hahnE a b m ≠ hahnE a b n := by
  intro heq
  have hdiff : ((m : ℝ) - n) * ((m : ℝ) + n + a + b - 1) = 0 := by
    rw [hahnE_def, hahnE_def] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hmn (Nat.cast_injective (sub_eq_zero.mp h1))
  · have hsum : (1 : ℝ) ≤ (m : ℝ) + n := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hn : 1 ≤ n := Nat.pos_of_ne_zero (Ne.symm hmn)
        exact_mod_cast (by omega : 1 ≤ 0 + n)
      · exact_mod_cast (by omega : 1 ≤ m + n)
    linarith

/-- Origin normalization `P_n(0) = 1` for Hahn polynomials. -/
theorem hahnP_zero (N : ℕ) (a b : ℝ) (n : ℕ) : hahnP N a b n 0 = 1 := by
  rw [hahnP_def, Polynomial.eval_zero_hahnPoly]

private lemma hahn_poch_bidiag (N : ℕ) (a b : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    hahnB N a x * ((ascPochhammer ℝ k).eval (-(x : ℝ)) -
        (ascPochhammer ℝ k).eval (-((x + 1 : ℕ) : ℝ))) +
      hahnD N b x * ((ascPochhammer ℝ k).eval (-(x : ℝ)) -
        (ascPochhammer ℝ k).eval (-((x - 1 : ℕ) : ℝ))) =
      (k : ℝ) * ((k : ℝ) + a + b - 1) * (ascPochhammer ℝ k).eval (-(x : ℝ)) +
        (k : ℝ) * ((k : ℝ) - 1 + a) * ((N : ℝ) - k + 1) *
          (ascPochhammer ℝ (k - 1)).eval (-(x : ℝ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hfp : (ascPochhammer ℝ (j + 1)).eval (-(x : ℝ)) -
      (ascPochhammer ℝ (j + 1)).eval (-((x + 1 : ℕ) : ℝ)) =
      (j + 1 : ℝ) * (ascPochhammer ℝ j).eval (-(x : ℝ)) := by
    rw [ascPochhammer_succ_eval j (-(x : ℝ)), Nat.cast_add, Nat.cast_one,
      show -((x : ℝ) + 1) = -(x : ℝ) - 1 by ring,
      ascPochhammer_eval_succ_left j (-(x : ℝ) - 1),
      show -(x : ℝ) - 1 + 1 = -(x : ℝ) by ring]
    ring
  have hsucc : (ascPochhammer ℝ (j + 1)).eval (-(x : ℝ)) =
      (-(x : ℝ) + j) * (ascPochhammer ℝ j).eval (-(x : ℝ)) := by
    rw [ascPochhammer_succ_eval]
    ring
  have hD_term : hahnD N b x * ((ascPochhammer ℝ (j + 1)).eval (-(x : ℝ)) -
      (ascPochhammer ℝ (j + 1)).eval (-((x - 1 : ℕ) : ℝ))) =
      (b + N - x) * (j + 1 : ℝ) * (ascPochhammer ℝ (j + 1)).eval (-(x : ℝ)) := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [hahnD_def, Nat.cast_zero, zero_mul]
      rw [ascPochhammer_eval_succ_left]
      simp
    · rw [hahnD_def, Nat.cast_sub hx, Nat.cast_one,
        show -((x : ℝ) - 1) = -(x : ℝ) + 1 by ring,
        ascPochhammer_eval_succ_left j (-(x : ℝ)),
        ascPochhammer_succ_eval j (-(x : ℝ) + 1)]
      ring
  rw [hfp, hD_term, hsucc, hahnB_def]
  push_cast
  ring

/-- Difference eigenvalue equation for Hahn polynomials via
`Hypergeometric.map_sum_eq_smul_of_bidiagonal`. -/
theorem hahn_diffEq {N : ℕ} {a b : ℝ} (ha : 0 < a) {n x : ℕ} (hn : n ≤ N) :
    hahnB N a x * (hahnP N a b n (hahnEta x) - hahnP N a b n (hahnEta (x + 1))) +
      hahnD N b x * (hahnP N a b n (hahnEta x) - hahnP N a b n (hahnEta (x - 1))) =
      hahnE a b n * hahnP N a b n (hahnEta x) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f y ↦ hahnB N a y * (f y - f (y + 1)) + hahnD N b y * (f y - f (y - 1))
      map_add' := fun f g ↦ by ext y; simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let φ : ℕ → ℕ → ℝ := fun k y ↦ (ascPochhammer ℝ k).eval (-(y : ℝ))
  let eig : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) + a + b - 1)
  let sub : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) - 1 + a) * ((N : ℝ) - k + 1)
  let c : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval ((n : ℝ) + a + b - 1)) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)) * (ascPochhammer ℝ k).eval a)
  have h0 : T (φ 0) = eig 0 • φ 0 := by
    ext y
    simp [T, φ, eig]
  have hstep : ∀ k, 1 ≤ k → k ≤ n → T (φ k) = eig k • φ k + sub k • φ (k - 1) := by
    intro k hk _
    ext y
    simp only [T, φ, eig, sub, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact hahn_poch_bidiag N a b hk y
  have hrec : ∀ k, k < n → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig n := by
    intro k hk
    have hkN : (k : ℝ) < N := Nat.cast_lt.mpr (lt_of_lt_of_le hk hn)
    have hf_ne : ((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by linarith)
    have hstep_c : c (k + 1) * sub (k + 1) =
        c k * (((n : ℝ) - k) * ((n : ℝ) + k + a + b - 1)) := by
      dsimp only [c, sub]
      rw [ascPochhammer_succ_eval k (-(n : ℝ)), ascPochhammer_succ_eval k ((n : ℝ) + a + b - 1),
        ascPochhammer_succ_eval k (-(N : ℝ)), ascPochhammer_succ_eval k a,
        Nat.factorial_succ, Nat.cast_mul, div_mul_eq_mul_div]
      push_cast
      have hnum_eq : (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-(n : ℝ) + k) *
            ((ascPochhammer ℝ k).eval ((n : ℝ) + a + b - 1) * ((n : ℝ) + a + b - 1 + k)) *
            (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1 + a) * ((N : ℝ) - ((k : ℝ) + 1) + 1)) =
          ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
              (ascPochhammer ℝ k).eval ((n : ℝ) + a + b - 1) *
              ((-(n : ℝ) + k) * ((n : ℝ) + a + b - 1 + k))) *
            (((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k)) := by ring
      have hden_eq : ((k : ℝ) + 1) * (k.factorial : ℝ) *
            ((ascPochhammer ℝ k).eval (-(N : ℝ)) * (-(N : ℝ) + k)) *
            ((ascPochhammer ℝ k).eval a * (a + k)) =
          -(((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
              (ascPochhammer ℝ k).eval a) * (((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k))) := by ring
      rw [hnum_eq, hden_eq, div_neg, mul_div_mul_right _ _ hf_ne]
      ring
    rw [hstep_c]
    dsimp only [eig]
    ring
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal T φ eig sub c n h0 hstep hrec
  have hsum_eq : (∑ k ∈ range (n + 1), c k • φ k) = fun y : ℕ ↦ hahnP N a b n (hahnEta y) := by
    ext y
    rw [hahnP_def, hahnEta_def, Polynomial.eval_hahnPoly]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, φ]
    refine sum_congr rfl fun k _ ↦ ?_
    ring_nf
  have heval := congr_fun heig x
  rw [hsum_eq] at heval
  simpa [T, eig, hahnE_def] using heval

private lemma dualHahn_pochQuad_bidiag {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (-hahnA N a b n) * (pochQuad k (a + b - 1) n - pochQuad k (a + b - 1) ((n + 1 : ℕ) : ℝ)) +
      (-hahnC N a b n) *
        (pochQuad k (a + b - 1) n - pochQuad k (a + b - 1) ((n - 1 : ℕ) : ℝ)) =
      (k : ℝ) * pochQuad k (a + b - 1) n +
        (k : ℝ) * ((k : ℝ) - 1 + a) * ((N : ℝ) - k + 1) * pochQuad (k - 1) (a + b - 1) n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC0 : hahnC N a b 0 = 0 := by simp [hahnC_def]
    rw [hC0, neg_zero, zero_mul, add_zero]
    have hp := pochQuad_succ_sub_add_one j (a + b - 1) 0
    have hmr := mul_pochQuad_shift_right j (a + b - 1) 0
    have hden1 : a + b - 1 ≠ 0 := sub_ne_zero.mpr hab
    have hden2 : a + b ≠ 0 := by positivity
    rw [show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero, show ((0 + 1 : ℕ) : ℝ) = 0 + 1 by norm_num,
      hp, hahnA_def, Nat.cast_zero]
    have hden1' : (2 * (0 : ℝ) - 1 + a + b) = a + b - 1 := by ring
    have hden2' : (2 * (0 : ℝ) + a + b) = a + b := by ring
    have hmul_eq : (2 * (0 : ℝ) + (a + b - 1) + 1) = a + b := by ring
    have hmr' : (a + b - 1) * ((ascPochhammer ℝ j).eval (-0) *
        (ascPochhammer ℝ j).eval (0 + (a + b - 1) + 1)) =
        (a + b - 1 + j) * pochQuad j (a + b - 1) 0 := by
      simpa only [zero_add] using hmr
    rw [hden1', hden2', hmul_eq]
    have hA_term : -(-(0 + a) * (0 + a + b - 1) * ((N : ℝ) - 0) / ((a + b - 1) * (a + b))) *
          ((j + 1 : ℝ) * (a + b) * ((ascPochhammer ℝ j).eval (-0) *
            (ascPochhammer ℝ j).eval (0 + (a + b - 1) + 1))) =
        a * (N : ℝ) * (j + 1 : ℝ) * (a + b - 1 + j) * pochQuad j (a + b - 1) 0 /
          (a + b - 1) := by
      have htop : -(-(0 + a) * (0 + a + b - 1) * ((N : ℝ) - 0) / ((a + b - 1) * (a + b))) *
            ((j + 1 : ℝ) * (a + b) * ((ascPochhammer ℝ j).eval (-0) *
              (ascPochhammer ℝ j).eval (0 + (a + b - 1) + 1))) =
          (a * (N : ℝ) * (j + 1 : ℝ) * ((a + b - 1) * ((ascPochhammer ℝ j).eval (-0) *
              (ascPochhammer ℝ j).eval (0 + (a + b - 1) + 1))) * (a + b)) /
            ((a + b - 1) * (a + b)) := by ring
      rw [htop, hmr', mul_div_mul_right _ _ hden2]
      ring
    rw [hA_term, pochQuad_succ_eq]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, pochQuad_zero]
      rw [div_eq_iff hden1]
      ring
    | succ j =>
      have h0 : pochQuad (j + 1) (a + b - 1) 0 = 0 := by
        simp [pochQuad, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero j)]
      rw [h0]
      ring
  · have hp := pochQuad_succ_sub_add_one j (a + b - 1) (n : ℝ)
    have hm := pochQuad_succ_sub_sub_one j (a + b - 1) (n : ℝ)
    have hmr := mul_pochQuad_shift_right j (a + b - 1) (n : ℝ)
    have hml := mul_pochQuad_shift_left j (a + b - 1) (n : ℝ)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hden0 : 2 * (n : ℝ) - 2 + a + b ≠ 0 := by linarith
    have hden1 : 2 * (n : ℝ) - 1 + a + b ≠ 0 := by linarith
    have hden2 : 2 * (n : ℝ) + a + b ≠ 0 := by positivity
    have hs1 : 2 * (n : ℝ) + (a + b - 1) + 1 = 2 * (n : ℝ) + a + b := by ring
    have hsm1 : 2 * (n : ℝ) + (a + b - 1) - 1 = 2 * (n : ℝ) - 2 + a + b := by ring
    have hcast_succ : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast_pred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hA_term : -hahnA N a b n * (pochQuad (j + 1) (a + b - 1) n -
          pochQuad (j + 1) (a + b - 1) ((n + 1 : ℕ) : ℝ)) =
        ((n : ℝ) + a) * ((N : ℝ) - n) * (j + 1 : ℝ) * ((n : ℝ) + (a + b - 1) + j) *
          pochQuad j (a + b - 1) n / (2 * (n : ℝ) - 1 + a + b) := by
      rw [hcast_succ, hp, hs1, hahnA_def]
      have htop : -(-((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
            ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b))) *
            ((j + 1 : ℝ) * (2 * (n : ℝ) + a + b) * ((ascPochhammer ℝ j).eval (-(n : ℝ)) *
              (ascPochhammer ℝ j).eval ((n : ℝ) + (a + b - 1) + 1))) =
          (((n : ℝ) + a) * ((N : ℝ) - n) * (j + 1 : ℝ) *
              (((n : ℝ) + (a + b - 1)) * ((ascPochhammer ℝ j).eval (-(n : ℝ)) *
                (ascPochhammer ℝ j).eval ((n : ℝ) + (a + b - 1) + 1))) *
              (2 * (n : ℝ) + a + b)) /
            ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) + a + b)) := by ring
      rw [htop, hmr, mul_div_mul_right _ _ hden2]
      ring
    have hC_term : -hahnC N a b n * (pochQuad (j + 1) (a + b - 1) n -
          pochQuad (j + 1) (a + b - 1) ((n - 1 : ℕ) : ℝ)) =
        -((n : ℝ) + b - 1) * ((n : ℝ) + a + b + N - 1) * (j + 1 : ℝ) * ((n : ℝ) - j) *
          pochQuad j (a + b - 1) n / (2 * (n : ℝ) - 1 + a + b) := by
      rw [hcast_pred, hm, hsm1, hahnC_def]
      have htop : -(-(n : ℝ) * ((n : ℝ) + b - 1) * ((n : ℝ) + a + b + N - 1) /
            ((2 * (n : ℝ) - 2 + a + b) * (2 * (n : ℝ) - 1 + a + b))) *
            (-(j + 1 : ℝ) * (2 * (n : ℝ) - 2 + a + b) *
              ((ascPochhammer ℝ j).eval (-(n : ℝ) + 1) *
                (ascPochhammer ℝ j).eval ((n : ℝ) + (a + b - 1)))) =
          (-((n : ℝ) + b - 1) * ((n : ℝ) + a + b + N - 1) * (j + 1 : ℝ) *
              ((n : ℝ) * ((ascPochhammer ℝ j).eval (-(n : ℝ) + 1) *
                (ascPochhammer ℝ j).eval ((n : ℝ) + (a + b - 1)))) *
              (2 * (n : ℝ) - 2 + a + b)) /
            ((2 * (n : ℝ) - 1 + a + b) * (2 * (n : ℝ) - 2 + a + b)) := by ring
      rw [htop, hml, mul_div_mul_right _ _ hden0]
      ring
    rw [hA_term, hC_term, ← add_div, div_eq_iff hden1, pochQuad_succ_eq]
    push_cast
    ring

/-- Three-term recurrence for Hahn polynomials via Dual Hahn bidiagonal duality. -/
theorem hahn_threeTerm {N : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    {n x : ℕ} (hx : x ≤ N) :
    hahnEta x * hahnP N a b n (hahnEta x) =
      hahnA N a b n * (hahnP N a b (n + 1) (hahnEta x) - hahnP N a b n (hahnEta x)) +
        hahnC N a b n * (hahnP N a b (n - 1) (hahnEta x) - hahnP N a b n (hahnEta x)) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun g m ↦
        (-hahnA N a b m) * (g m - g (m + 1)) + (-hahnC N a b m) * (g m - g (m - 1))
      map_add' := fun f g ↦ by ext m; simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by
        ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let ψ : ℕ → ℕ → ℝ := fun k m ↦ pochQuad k (a + b - 1) (m : ℝ)
  let eig : ℕ → ℝ := fun k ↦ (k : ℝ)
  let sub : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) - 1 + a) * ((N : ℝ) - k + 1)
  let c : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval (-(x : ℝ)) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)) * (ascPochhammer ℝ k).eval a)
  have h0 : T (ψ 0) = eig 0 • ψ 0 := by
    ext m
    simp [T, ψ, eig, pochQuad_zero]
  have hstep : ∀ k, 1 ≤ k → k ≤ x → T (ψ k) = eig k • ψ k + sub k • ψ (k - 1) := by
    intro k hk _
    ext m
    simp only [T, ψ, eig, sub, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact dualHahn_pochQuad_bidiag ha hb hab hk m
  have hrec : ∀ k, k < x → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig x := by
    intro k hk
    have hkN : (k : ℝ) < N := Nat.cast_lt.mpr (lt_of_lt_of_le hk hx)
    have hf_ne : ((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by linarith)
    have hstep_c : c (k + 1) * sub (k + 1) = c k * ((x : ℝ) - k) := by
      dsimp only [c, sub]
      rw [ascPochhammer_succ_eval k (-(x : ℝ)), ascPochhammer_succ_eval k (-(N : ℝ)),
        ascPochhammer_succ_eval k a, Nat.factorial_succ, Nat.cast_mul, div_mul_eq_mul_div]
      push_cast
      have hnum_eq : (ascPochhammer ℝ k).eval (-(x : ℝ)) * (-(x : ℝ) + k) *
            (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1 + a) * ((N : ℝ) - ((k : ℝ) + 1) + 1)) =
          ((ascPochhammer ℝ k).eval (-(x : ℝ)) * (-(x : ℝ) + k)) *
            (((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k)) := by ring
      have hden_eq : ((k : ℝ) + 1) * (k.factorial : ℝ) *
            ((ascPochhammer ℝ k).eval (-(N : ℝ)) * (-(N : ℝ) + k)) *
            ((ascPochhammer ℝ k).eval a * (a + k)) =
          -(((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (-(N : ℝ)) *
              (ascPochhammer ℝ k).eval a) * (((k : ℝ) + 1) * (a + k) * ((N : ℝ) - k))) := by ring
      rw [hnum_eq, hden_eq, div_neg, mul_div_mul_right _ _ hf_ne]
      ring
    rw [hstep_c]
    dsimp only [eig]
    ring
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal T ψ eig sub c x h0 hstep hrec
  have hsum_eq : (∑ k ∈ range (x + 1), c k • ψ k) = fun m : ℕ ↦ hahnP N a b m (hahnEta x) := by
    ext m
    rw [hahnP_def, hahnEta_def, Polynomial.eval_hahnPoly_eq_terminatingGeneralized]
    have hswap := terminatingGeneralized_swap_trunc (m := m) (n := x)
      (a := ![-(m : ℝ), (m : ℝ) + (a - 1) + (b - 1) + 1, -(x : ℝ)])
      ![(a - 1) + 1, -(N : ℝ)] 1 (i₀ := 0) (i₁ := 2) rfl rfl
    rw [hswap, Hypergeometric.terminatingGeneralized_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, ψ, pochQuad]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    ring_nf
  have heval := congr_fun heig n
  rw [hsum_eq] at heval
  simp only [T, eig, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    hahnEta_def] at heval ⊢
  linarith

private lemma hahn_R_diag (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1) (n : ℕ) :
    (hahnR0 a b).eval (hahnE a b n) * (-(hahnA N a b n + hahnC N a b n)) =
      -(hahnRm1 N a b).eval (hahnE a b n) := by
  rw [hahnR0_def, hahnRm1_def, hahnE_def, hahnA_def, hahnC_def]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hden1 : -1 + a + b ≠ 0 := by intro h; apply hab; linarith
    have hden2 : a + b ≠ 0 := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_sub, sub_zero, neg_zero,
      zero_div, add_zero]
    rw [mul_neg, mul_div_assoc', neg_inj, div_eq_iff (mul_ne_zero hden1 hden2)]
    ring
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hden0 : 2 * (n : ℝ) - 2 + a + b ≠ 0 := by linarith
    have hden1 : 2 * (n : ℝ) - 1 + a + b ≠ 0 := by linarith
    have hden2 : 2 * (n : ℝ) + a + b ≠ 0 := by positivity
    rw [add_div_mul_eq hden0 hden1 hden2, ← neg_div, mul_div_assoc',
      div_eq_iff (mul_ne_zero (mul_ne_zero hden0 hden1) hden2)]
    ring

/-- Full spectral and double-commutator moment package for the Hahn system. -/
theorem hahn_system_moments {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) :
    let H := birthDeathHam N (hahnB N a) (hahnD N b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ hahnEta x.val
    ∃ (U : OpMat N) (d : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < d n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (hahnE a b n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ hahnE a b n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (hahnR0 a b) +
          liouville H ηMat * Polynomial.aeval H hahnR1 +
          Polynomial.aeval H (hahnRm1 N a b) ∧
      0 < ∑ x ∈ range (N + 1), hahnEta x ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N,
              hahnA N a b n * hahnC N a b (n + 1) * (2 * (n : ℝ) + a + b) ^ (2 * m)) /
            (∑ x ∈ range (N + 1), hahnEta x ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  let ap : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) + a + b
  let am : ℕ → ℝ := fun n ↦ -(2 * (n : ℝ) + a + b - 2)
  have hBD := isBirthDeathRates_hahn N ha hb
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → hahnE a b m ≠ hahnE a b n :=
    fun _ _ _ _ hmn ↦ hahnE_inj ha hb hmn
  have hf0 : ∀ n, n ≤ N → hahnP N a b n (hahnEta 0) ≠ 0 := fun n _ ↦ by
    rw [hahnEta_def, Nat.cast_zero, hahnP_zero]
    exact one_ne_zero
  have hdiff : ∀ n x, n ≤ N → x ≤ N →
      hahnB N a x * (hahnP N a b n (hahnEta x) - hahnP N a b n (hahnEta (x + 1))) +
        hahnD N b x * (hahnP N a b n (hahnEta x) - hahnP N a b n (hahnEta (x - 1))) =
        hahnE a b n * hahnP N a b n (hahnEta x) :=
    fun _ _ hn _ ↦ hahn_diffEq ha hn
  have h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      hahnEta x * hahnP N a b n (hahnEta x) =
        hahnA N a b n * (hahnP N a b (n + 1) (hahnEta x) - hahnP N a b n (hahnEta x)) +
          hahnC N a b n * (hahnP N a b (n - 1) (hahnEta x) - hahnP N a b n (hahnEta x)) :=
    fun _ _ _ hx ↦ hahn_threeTerm ha hb hab hx
  have hC0 : hahnC N a b 0 = 0 := by simp [hahnC_def]
  have hAN : hahnA N a b N = 0 := by simp [hahnA_def]
  have hsum : ∀ n, n ≤ N → ap n + am n = (hahnR1).eval (hahnE a b n) := fun n _ ↦ by
    rw [hahnR1_def, eval_C]
    dsimp only [ap, am]
    ring
  have hprod : ∀ n, n ≤ N → ap n * am n = -(hahnR0 a b).eval (hahnE a b n) := fun n _ ↦ by
    rw [hahnR0_def, hahnE_def]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    dsimp only [ap, am]
    ring
  have halp : ∀ n, n < N → hahnE a b (n + 1) - hahnE a b n = ap n := fun n _ ↦ by
    rw [hahnE_def, hahnE_def]
    dsimp only [ap]
    push_cast
    ring
  have halm : ∀ n, 1 ≤ n → n ≤ N → hahnE a b (n - 1) - hahnE a b n = am n := fun n hn1 _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    rw [Nat.add_sub_cancel, hahnE_def, hahnE_def]
    dsimp only [am]
    push_cast
    ring
  have hshift : ∀ n, n < N → am (n + 1) = -ap n := fun n _ ↦ by
    dsimp only [ap, am]
    push_cast
    ring
  have hR_diag : ∀ n, n ≤ N →
      (hahnR0 a b).eval (hahnE a b n) * (-(hahnA N a b n + hahnC N a b n)) =
        -(hahnRm1 N a b).eval (hahnE a b n) := fun n _ ↦ hahn_R_diag N ha hb hab n
  obtain ⟨U, d, hd_pos, hU_left, hU_right, hHU, hEnn, htwocom, hnorm_pos, hmom⟩ :=
    discrete_system_moments_of_data hBD
      (realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by simp [hahnEta_def]))
      hE_inj hf0 hdiff h3term hC0 hAN hsum hprod halp halm hshift hR_diag
  exact ⟨U, d, hd_pos, hU_left, hU_right, hHU, hEnn, htwocom, hnorm_pos, hmom⟩

/-- **Exact closed-form Krylov moments for the Hahn system (`\eqref{Hn}`)**. -/
theorem krylovMoment_hahn {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) :
    let H := birthDeathHam N (hahnB N a) (hahnD N b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ hahnEta x.val
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          (2 / ((N : ℝ) * (N + 1) * (2 * N + 1) / 6)) *
            ∑ n ∈ range N,
              (((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
                (2 * (n : ℝ) - 1 + a + b)) *
              (((n : ℝ) + 1) * ((n : ℝ) + b) * ((n : ℝ) + a + b + N) /
                (2 * (n : ℝ) + 1 + a + b)) *
              (2 * (n : ℝ) + a + b) ^ (2 * (m - 1)) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro H ηMat
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ := hahn_system_moments hN ha hb hab
  have hnorm_sq : ‖ηMat‖ ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
    rw [norm_sq_realDiagOp_nat]
    simpa [hahnEta_def] using sum_natCast_sq N
  have hnorm_sum : ∑ x ∈ range (N + 1), hahnEta x ^ 2 =
      (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := by
    simpa [hahnEta_def] using sum_natCast_sq N
  have hη0 : ηMat ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hnorm_sum] at hnorm_sq
    linarith
  refine ⟨hη0, hnorm_sq, fun m hm ↦ ?_⟩
  obtain ⟨heven, hodd⟩ := hmom m hm
  have hsum_eq : ∑ n ∈ range N,
        hahnA N a b n * hahnC N a b (n + 1) * (2 * (n : ℝ) + a + b) ^ (2 * m) =
      ∑ n ∈ range N,
        (((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
          (2 * (n : ℝ) - 1 + a + b)) *
        (((n : ℝ) + 1) * ((n : ℝ) + b) * ((n : ℝ) + a + b + N) /
          (2 * (n : ℝ) + 1 + a + b)) *
        (2 * (n : ℝ) + a + b) ^ (2 * (m - 1)) := by
    refine sum_congr rfl fun n _ ↦ ?_
    have hden1 : 2 * (n : ℝ) - 1 + a + b ≠ 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, mul_zero, zero_sub]
        intro h0; apply hab; linarith
      · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        linarith
    have hden2 : 2 * (n : ℝ) + a + b ≠ 0 := by positivity
    have hden3 : 2 * (n : ℝ) + 1 + a + b ≠ 0 := by positivity
    have hexp : 2 * m = 2 + 2 * (m - 1) := by omega
    rw [hahnA_def, hahnC_def, hexp, pow_add]
    push_cast
    rw [show -((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) =
        -(((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n)) by ring,
      show -((n : ℝ) + 1) * ((n : ℝ) + 1 + b - 1) * ((n : ℝ) + 1 + a + b + N - 1) =
        -(((n : ℝ) + 1) * ((n : ℝ) + b) * ((n : ℝ) + a + b + N)) by ring,
      show 2 * ((n : ℝ) + 1) - 2 + a + b = 2 * (n : ℝ) + a + b by ring,
      show 2 * ((n : ℝ) + 1) - 1 + a + b = 2 * (n : ℝ) + 1 + a + b by ring]
    exact hahn_ratio_cancel hden1 hden2 hden3
  have hmoment_eq : krylovMoment H ηMat (2 * m) =
      (2 / ((N : ℝ) * (N + 1) * (2 * N + 1) / 6)) *
        ∑ n ∈ range N,
          (((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
            (2 * (n : ℝ) - 1 + a + b)) *
          (((n : ℝ) + 1) * ((n : ℝ) + b) * ((n : ℝ) + a + b + N) /
            (2 * (n : ℝ) + 1 + a + b)) *
          (2 * (n : ℝ) + a + b) ^ (2 * (m - 1)) := by
    rw [heven, hsum_eq, hnorm_sum]
    ring
  have hmoment_pos : 0 < krylovMoment H ηMat (2 * m) := by
    rw [hmoment_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) * (N + 1) * (2 * N + 1) / 6 := hnorm_sum ▸ hnorm_pos
    refine mul_pos (div_pos two_pos hN_pos) (sum_pos (fun n hn ↦ ?_) ⟨0, mem_range.mpr hN⟩)
    have hnN : (n : ℝ) < N := Nat.cast_lt.mpr (mem_range.mp hn)
    have hterm1 : 0 < ((n : ℝ) + a) * ((n : ℝ) + a + b - 1) * ((N : ℝ) - n) /
        (2 * (n : ℝ) - 1 + a + b) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hne : a + b - 1 ≠ 0 := sub_ne_zero.mpr hab
        simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero]
        rw [show 0 - 1 + a + b = a + b - 1 by ring,
          mul_right_comm a (a + b - 1) (N : ℝ), mul_div_cancel_right₀ _ hne]
        exact mul_pos ha (by linarith)
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        exact div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (sub_pos.mpr hnN))
          (by linarith)
    have hterm2 : 0 < ((n : ℝ) + 1) * ((n : ℝ) + b) * ((n : ℝ) + a + b + N) /
        (2 * (n : ℝ) + 1 + a + b) :=
      div_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)) (by positivity)
    have hpow : 0 < (2 * (n : ℝ) + a + b) ^ (2 * (m - 1)) := pow_pos (by positivity) _
    exact mul_pos (mul_pos hterm1 hterm2) hpow
  exact ⟨hmoment_eq, hodd, hmoment_pos⟩

end HahnSystem

section RacahSystem

/-- Dual parameter `\tilde{d} = a + b - N - d - 1` for the Racah system. -/
def racahTd (N : ℕ) (d a b : ℝ) : ℝ := a + b - (N : ℝ) - d - 1

/-- Definitional expansion of `racahTd`. -/
theorem racahTd_def (N : ℕ) (d a b : ℝ) :
    racahTd N d a b = a + b - (N : ℝ) - d - 1 := by rfl

/-- Birth rate `B(x)` for the Racah system. -/
def racahB (N : ℕ) (d a b : ℝ) (x : ℕ) : ℝ :=
  -((x : ℝ) + a) * ((x : ℝ) + b) * ((x : ℝ) - N) * ((x : ℝ) + d) /
    ((2 * (x : ℝ) + d) * (2 * (x : ℝ) + d + 1))

/-- Definitional expansion of `racahB`. -/
theorem racahB_def (N : ℕ) (d a b : ℝ) (x : ℕ) :
    racahB N d a b x =
      -((x : ℝ) + a) * ((x : ℝ) + b) * ((x : ℝ) - N) * ((x : ℝ) + d) /
        ((2 * (x : ℝ) + d) * (2 * (x : ℝ) + d + 1)) := by rfl

/-- Death rate `D(x)` for the Racah system. -/
def racahD (N : ℕ) (d a b : ℝ) (x : ℕ) : ℝ :=
  -((x : ℝ) + d - a) * ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ) /
    ((2 * (x : ℝ) + d - 1) * (2 * (x : ℝ) + d))

/-- Definitional expansion of `racahD`. -/
theorem racahD_def (N : ℕ) (d a b : ℝ) (x : ℕ) :
    racahD N d a b x =
      -((x : ℝ) + d - a) * ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ) /
        ((2 * (x : ℝ) + d - 1) * (2 * (x : ℝ) + d)) := by rfl

/-- Sinusoidal coordinate `η(x) = x(x + d)` for the Racah system. -/
def racahEta (d : ℝ) (x : ℕ) : ℝ := (x : ℝ) * ((x : ℝ) + d)

/-- Definitional expansion of `racahEta`. -/
theorem racahEta_def (d : ℝ) (x : ℕ) : racahEta d x = (x : ℝ) * ((x : ℝ) + d) := by rfl

/-- Energy eigenvalue `ℰ(n) = n(n + \tilde{d})` for the Racah system. -/
def racahE (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + racahTd N d a b)

/-- Definitional expansion of `racahE`. -/
theorem racahE_def (N : ℕ) (d a b : ℝ) (n : ℕ) :
    racahE N d a b n = (n : ℝ) * ((n : ℝ) + racahTd N d a b) := by rfl

/-- Upper three-term recurrence coefficient `A_n` for the Racah system. -/
def racahA (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + racahTd N d a b) /
    ((2 * (n : ℝ) + racahTd N d a b) * (2 * (n : ℝ) + racahTd N d a b + 1))

/-- Definitional expansion of `racahA`. -/
theorem racahA_def (N : ℕ) (d a b : ℝ) (n : ℕ) :
    racahA N d a b n =
      ((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + racahTd N d a b) /
        ((2 * (n : ℝ) + racahTd N d a b) * (2 * (n : ℝ) + racahTd N d a b + 1)) := by rfl

/-- Lower three-term recurrence coefficient `C_n` for the Racah system. -/
def racahC (N : ℕ) (d a b : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + racahTd N d a b - a) * ((n : ℝ) + racahTd N d a b - b) *
      ((n : ℝ) + racahTd N d a b + N) * (n : ℝ) /
    ((2 * (n : ℝ) + racahTd N d a b - 1) * (2 * (n : ℝ) + racahTd N d a b))

/-- Definitional expansion of `racahC`. -/
theorem racahC_def (N : ℕ) (d a b : ℝ) (n : ℕ) :
    racahC N d a b n =
      ((n : ℝ) + racahTd N d a b - a) * ((n : ℝ) + racahTd N d a b - b) *
          ((n : ℝ) + racahTd N d a b + N) * (n : ℝ) /
        ((2 * (n : ℝ) + racahTd N d a b - 1) * (2 * (n : ℝ) + racahTd N d a b)) := by rfl

/-- Racah eigenpolynomial `P_n(y)` via `Hypergeometric.racahPolynomial`. -/
def racahP (N : ℕ) (d a b : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (Hypergeometric.racahPolynomial n (a - 1) (b - (N : ℝ) - d - 1) (b - 1) (d - b)).eval y

/-- Definitional expansion of `racahP`. -/
theorem racahP_def (N : ℕ) (d a b : ℝ) (n : ℕ) (y : ℝ) :
    racahP N d a b n y =
      (Hypergeometric.racahPolynomial n (a - 1) (b - (N : ℝ) - d - 1) (b - 1) (d - b)).eval y :=
  by rfl

/-- Double-commutator polynomial `R_0` for the Racah system. -/
def racahR0 (N : ℕ) (d a b : ℝ) : ℝ[X] := C (racahTd N d a b ^ 2 - 1) + C 4 * X

/-- Definitional expansion of `racahR0`. -/
theorem racahR0_def (N : ℕ) (d a b : ℝ) :
    racahR0 N d a b = C (racahTd N d a b ^ 2 - 1) + C 4 * X := by rfl

/-- Double-commutator polynomial `R_1` for the Racah system. -/
def racahR1 : ℝ[X] := C 2

/-- Definitional expansion of `racahR1`. -/
theorem racahR1_def : racahR1 = C 2 := by rfl

/-- Double-commutator polynomial `R_{-1}` for the Racah system. -/
def racahRm1 (N : ℕ) (d a b : ℝ) : ℝ[X] :=
  C (-(N : ℝ) * a * b * (-(N : ℝ) + a + b - d - 2)) +
    C (-2 * (N : ℝ) * a - 2 * (N : ℝ) * b + (N : ℝ) * d + (N : ℝ) + 2 * a * b -
      a * d - a - b * d - b + d ^ 2 + d) * X +
    C 2 * X ^ 2

/-- Definitional expansion of `racahRm1`. -/
theorem racahRm1_def (N : ℕ) (d a b : ℝ) :
    racahRm1 N d a b =
      C (-(N : ℝ) * a * b * (-(N : ℝ) + a + b - d - 2)) +
        C (-2 * (N : ℝ) * a - 2 * (N : ℝ) * b + (N : ℝ) * d + (N : ℝ) + 2 * a * b -
          a * d - a - b * d - b + d ^ 2 + d) * X +
        C 2 * X ^ 2 := by rfl

private def racahBGen (N : ℕ) (a b s : ℝ) (t : ℕ) : ℝ :=
  -((t : ℝ) + a) * ((t : ℝ) + b) * ((t : ℝ) - N) * ((t : ℝ) + s) /
    ((2 * (t : ℝ) + s) * (2 * (t : ℝ) + s + 1))

private def racahDGen (N : ℕ) (a b s : ℝ) (t : ℕ) : ℝ :=
  -((t : ℝ) + s - a) * ((t : ℝ) + s - b) * ((t : ℝ) + s + N) * (t : ℝ) /
    ((2 * (t : ℝ) + s - 1) * (2 * (t : ℝ) + s))

private lemma racahGen_bidiag_step {N : ℕ} {a b s : ℝ} (hs_gt : -1 < s) (hs_ne : s ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    racahBGen N a b s t * (pochQuad k s t - pochQuad k s ((t + 1 : ℕ) : ℝ)) +
      racahDGen N a b s t * (pochQuad k s t - pochQuad k s ((t - 1 : ℕ) : ℝ)) =
      (k : ℝ) * ((k : ℝ) + (a + b - N - s - 1)) * pochQuad k s t +
        (k : ℝ) * (a + k - 1) * (b + k - 1) * ((N : ℝ) - k + 1) * pochQuad (k - 1) s t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hD0 : racahDGen N a b s 0 = 0 := by simp [racahDGen]
    rw [hD0, zero_mul, add_zero]
    have hp := pochQuad_succ_sub_add_one j s 0
    have hmr := mul_pochQuad_shift_right j s 0
    have hden2 : s + 1 ≠ 0 := by linarith
    rw [show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero, show ((0 + 1 : ℕ) : ℝ) = 0 + 1 by norm_num,
      hp, racahBGen, Nat.cast_zero]
    have htop : (-(0 + a) * (0 + b) * (0 - (N : ℝ)) * (0 + s) /
          ((2 * 0 + s) * (2 * 0 + s + 1))) *
          ((j + 1 : ℝ) * (2 * 0 + s + 1) *
            ((ascPochhammer ℝ j).eval (-0) * (ascPochhammer ℝ j).eval (0 + s + 1))) =
        (a * b * (N : ℝ) * (j + 1 : ℝ) * ((0 + s) * ((ascPochhammer ℝ j).eval (-0) *
            (ascPochhammer ℝ j).eval (0 + s + 1))) * (s + 1)) / (s * (s + 1)) := by ring
    rw [htop, hmr, mul_div_mul_right _ _ hden2, pochQuad_succ_eq]
    cases j with
    | zero =>
      simp only [Nat.cast_zero, pochQuad_zero]
      rw [div_eq_iff hs_ne]
      ring
    | succ j =>
      have h0 : pochQuad (j + 1) s 0 = 0 := by
        simp [pochQuad, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero j)]
      rw [h0]
      ring
  · have hp := pochQuad_succ_sub_add_one j s (t : ℝ)
    have hm := pochQuad_succ_sub_sub_one j s (t : ℝ)
    have hmr := mul_pochQuad_shift_right j s (t : ℝ)
    have hml := mul_pochQuad_shift_left j s (t : ℝ)
    have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have hden0 : 2 * (t : ℝ) + s - 1 ≠ 0 := by linarith
    have hden1 : 2 * (t : ℝ) + s ≠ 0 := by linarith
    have hden2 : 2 * (t : ℝ) + s + 1 ≠ 0 := by linarith
    have hcast_succ : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    have hcast_pred : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht, Nat.cast_one]
    have hB_term : racahBGen N a b s t * (pochQuad (j + 1) s t -
          pochQuad (j + 1) s ((t + 1 : ℕ) : ℝ)) =
        -((t : ℝ) + a) * ((t : ℝ) + b) * ((t : ℝ) - N) * (j + 1 : ℝ) * ((t : ℝ) + s + j) *
          pochQuad j s t / (2 * (t : ℝ) + s) := by
      rw [hcast_succ, hp, racahBGen]
      have htop : (-((t : ℝ) + a) * ((t : ℝ) + b) * ((t : ℝ) - N) * ((t : ℝ) + s) /
            ((2 * (t : ℝ) + s) * (2 * (t : ℝ) + s + 1))) *
            ((j + 1 : ℝ) * (2 * (t : ℝ) + s + 1) *
              ((ascPochhammer ℝ j).eval (-(t : ℝ)) *
                (ascPochhammer ℝ j).eval ((t : ℝ) + s + 1))) =
          (-((t : ℝ) + a) * ((t : ℝ) + b) * ((t : ℝ) - N) * (j + 1 : ℝ) *
              (((t : ℝ) + s) * ((ascPochhammer ℝ j).eval (-(t : ℝ)) *
                (ascPochhammer ℝ j).eval ((t : ℝ) + s + 1))) * (2 * (t : ℝ) + s + 1)) /
            ((2 * (t : ℝ) + s) * (2 * (t : ℝ) + s + 1)) := by ring
      rw [htop, hmr, mul_div_mul_right _ _ hden2]
      ring
    have hD_term : racahDGen N a b s t * (pochQuad (j + 1) s t -
          pochQuad (j + 1) s ((t - 1 : ℕ) : ℝ)) =
        ((t : ℝ) + s - a) * ((t : ℝ) + s - b) * ((t : ℝ) + s + N) * (j + 1 : ℝ) *
          ((t : ℝ) - j) * pochQuad j s t / (2 * (t : ℝ) + s) := by
      rw [hcast_pred, hm, racahDGen]
      have htop : (-((t : ℝ) + s - a) * ((t : ℝ) + s - b) * ((t : ℝ) + s + N) * (t : ℝ) /
            ((2 * (t : ℝ) + s - 1) * (2 * (t : ℝ) + s))) *
            (-(j + 1 : ℝ) * (2 * (t : ℝ) + s - 1) *
              ((ascPochhammer ℝ j).eval (-(t : ℝ) + 1) *
                (ascPochhammer ℝ j).eval ((t : ℝ) + s))) =
          (((t : ℝ) + s - a) * ((t : ℝ) + s - b) * ((t : ℝ) + s + N) * (j + 1 : ℝ) *
              ((t : ℝ) * ((ascPochhammer ℝ j).eval (-(t : ℝ) + 1) *
                (ascPochhammer ℝ j).eval ((t : ℝ) + s))) * (2 * (t : ℝ) + s - 1)) /
            ((2 * (t : ℝ) + s) * (2 * (t : ℝ) + s - 1)) := by ring
      rw [htop, hml, mul_div_mul_right _ _ hden0]
      ring
    rw [hB_term, hD_term, ← add_div, div_eq_iff hden1, pochQuad_succ_eq]
    push_cast
    ring

private lemma racahGen_eigen {N : ℕ} {a b s : ℝ} (hs_gt : -1 < s) (hs_ne : s ≠ 0)
    (ha0 : 0 < a) (hb0 : 0 < b) {m : ℕ} (hm : m ≤ N) (t : ℕ) :
    racahBGen N a b s t *
        (Hypergeometric.terminating4F3One m (m + (a + b - N - s - 1)) (-(t : ℝ)) (t + s) a
            (-(N : ℝ)) b -
          Hypergeometric.terminating4F3One m (m + (a + b - N - s - 1)) (-((t + 1 : ℕ) : ℝ))
            (((t + 1 : ℕ) : ℝ) + s) a (-(N : ℝ)) b) +
      racahDGen N a b s t *
        (Hypergeometric.terminating4F3One m (m + (a + b - N - s - 1)) (-(t : ℝ)) (t + s) a
            (-(N : ℝ)) b -
          Hypergeometric.terminating4F3One m (m + (a + b - N - s - 1)) (-((t - 1 : ℕ) : ℝ))
            (((t - 1 : ℕ) : ℝ) + s) a (-(N : ℝ)) b) =
      (m : ℝ) * ((m : ℝ) + (a + b - N - s - 1)) *
        Hypergeometric.terminating4F3One m (m + (a + b - N - s - 1)) (-(t : ℝ)) (t + s) a
          (-(N : ℝ)) b := by
  let s' := a + b - (N : ℝ) - s - 1
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun g y ↦
        racahBGen N a b s y * (g y - g (y + 1)) + racahDGen N a b s y * (g y - g (y - 1))
      map_add' := fun f g ↦ by ext y; simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let φ : ℕ → ℕ → ℝ := fun k y ↦ pochQuad k s (y : ℝ)
  let eig : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) + s')
  let sub : ℕ → ℝ := fun k ↦ (k : ℝ) * (a + k - 1) * (b + k - 1) * ((N : ℝ) - k + 1)
  let c : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval ((m : ℝ) + s')) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ k).eval (-(N : ℝ)) * (ascPochhammer ℝ k).eval b)
  have h0 : T (φ 0) = eig 0 • φ 0 := by
    ext y
    simp [T, φ, eig, pochQuad_zero]
  have hstep : ∀ k, 1 ≤ k → k ≤ m → T (φ k) = eig k • φ k + sub k • φ (k - 1) := by
    intro k hk _
    ext y
    simp only [T, φ, eig, sub, s', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact racahGen_bidiag_step hs_gt hs_ne hk y
  have hrec : ∀ k, k < m → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m := by
    intro k hk
    have hkN : (k : ℝ) < N := Nat.cast_lt.mpr (lt_of_lt_of_le hk hm)
    have hf_ne : ((k : ℝ) + 1) * (a + k) * (b + k) * ((N : ℝ) - k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (by positivity))
        (by linarith)
    have hstep_c : c (k + 1) * sub (k + 1) = c k * (((m : ℝ) - k) * ((m : ℝ) + s' + k)) := by
      dsimp only [c, sub]
      rw [ascPochhammer_succ_eval k (-(m : ℝ)), ascPochhammer_succ_eval k ((m : ℝ) + s'),
        ascPochhammer_succ_eval k a, ascPochhammer_succ_eval k (-(N : ℝ)),
        ascPochhammer_succ_eval k b, Nat.factorial_succ, Nat.cast_mul, div_mul_eq_mul_div]
      push_cast
      have hnum_eq : (ascPochhammer ℝ k).eval (-(m : ℝ)) * (-(m : ℝ) + k) *
            ((ascPochhammer ℝ k).eval ((m : ℝ) + s') * ((m : ℝ) + s' + k)) *
            (((k : ℝ) + 1) * (a + ((k : ℝ) + 1) - 1) * (b + ((k : ℝ) + 1) - 1) *
              ((N : ℝ) - ((k : ℝ) + 1) + 1)) =
          ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval ((m : ℝ) + s') *
              ((-(m : ℝ) + k) * ((m : ℝ) + s' + k))) *
            (((k : ℝ) + 1) * (a + k) * (b + k) * ((N : ℝ) - k)) := by ring
      have hden_eq : ((k : ℝ) + 1) * (k.factorial : ℝ) *
            ((ascPochhammer ℝ k).eval a * (a + k)) *
            ((ascPochhammer ℝ k).eval (-(N : ℝ)) * (-(N : ℝ) + k)) *
            ((ascPochhammer ℝ k).eval b * (b + k)) =
          -(((k.factorial : ℝ) * (ascPochhammer ℝ k).eval a *
              (ascPochhammer ℝ k).eval (-(N : ℝ)) * (ascPochhammer ℝ k).eval b) *
            (((k : ℝ) + 1) * (a + k) * (b + k) * ((N : ℝ) - k))) := by ring
      rw [hnum_eq, hden_eq, div_neg, mul_div_mul_right _ _ hf_ne]
      ring
    rw [hstep_c]
    dsimp only [eig]
    ring
  have heig := Hypergeometric.map_sum_eq_smul_of_bidiagonal T φ eig sub c m h0 hstep hrec
  have hsum_eq : (∑ k ∈ range (m + 1), c k • φ k) = fun y : ℕ ↦
      Hypergeometric.terminating4F3One m (m + s') (-(y : ℝ)) ((y : ℝ) + s) a (-(N : ℝ)) b := by
    ext y
    rw [Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, φ, pochQuad]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    ring
  have heval := congr_fun heig t
  rw [hsum_eq] at heval
  simpa [T, eig, s'] using heval

/-- Positivity and boundary conditions for Racah birth-death rates. -/
theorem isBirthDeathRates_racah {N : ℕ} {d a b : ℝ} (hd : 0 < d) (ha : N + d < a)
    (hb0 : 0 < b) (hb1 : b < 1 + d) :
    IsBirthDeathRates N (racahB N d a b) (racahD N d a b) := by
  rw [isBirthDeathRates_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [racahB_def]
    have hxN : (x : ℝ) < N := Nat.cast_lt.mpr hx
    have hnum : 0 < -((x : ℝ) + a) * ((x : ℝ) + b) * ((x : ℝ) - N) * ((x : ℝ) + d) := by
      have h1 : 0 < (x : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) x]
      have h2 : 0 < (x : ℝ) + b := by positivity
      have h3 : 0 < -((x : ℝ) - N) := by linarith
      have h4 : 0 < (x : ℝ) + d := by positivity
      have hprod : 0 < ((x : ℝ) + a) * ((x : ℝ) + b) * (-((x : ℝ) - N)) * ((x : ℝ) + d) :=
        mul_pos (mul_pos (mul_pos h1 h2) h3) h4
      linarith
    have hden : 0 < (2 * (x : ℝ) + d) * (2 * (x : ℝ) + d + 1) := by positivity
    exact div_pos hnum hden
  · intro x hx1 hxN
    rw [racahD_def]
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr hx1
    have hx1' : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hx1
    have hxN' : (x : ℝ) ≤ N := Nat.cast_le.mpr hxN
    have h1 : (x : ℝ) + d - a < 0 := by linarith
    have h2 : 0 < (x : ℝ) + d - b := by linarith
    have h3 : 0 < (x : ℝ) + d + N := by positivity
    have hnum : 0 < -((x : ℝ) + d - a) * ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ) := by
      have hpos : 0 < (-((x : ℝ) + d - a)) * ((x : ℝ) + d - b) * ((x : ℝ) + d + N) * (x : ℝ) :=
        mul_pos (mul_pos (mul_pos (neg_pos.mpr h1) h2) h3) hx_pos
      linarith
    have hden : 0 < (2 * (x : ℝ) + d - 1) * (2 * (x : ℝ) + d) :=
      mul_pos (by linarith) (by positivity)
    exact div_pos hnum hden
  · simp [racahD_def]
  · simp [racahB_def]

/-- Distinctness of Racah energy eigenvalues `ℰ(n)` when `\tilde{d} > -1`. -/
theorem racahE_inj {N : ℕ} {d a b : ℝ} (ha : N + d < a) (hb0 : 0 < b) {m n : ℕ} (hmn : m ≠ n) :
    racahE N d a b m ≠ racahE N d a b n := by
  intro heq
  have htd : -1 < racahTd N d a b := by rw [racahTd_def]; linarith
  have hdiff : ((m : ℝ) - n) * ((m : ℝ) + n + racahTd N d a b) = 0 := by
    rw [racahE_def, racahE_def] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hmn (Nat.cast_injective (sub_eq_zero.mp h1))
  · have hsum : (1 : ℝ) ≤ (m : ℝ) + n := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hn : 1 ≤ n := Nat.pos_of_ne_zero (Ne.symm hmn)
        exact_mod_cast (by omega : 1 ≤ 0 + n)
      · exact_mod_cast (by omega : 1 ≤ m + n)
    linarith

/-- Origin normalization `P_n(0) = 1` for Racah polynomials. -/
theorem racahP_zero (N : ℕ) (d a b : ℝ) (n : ℕ) : racahP N d a b n 0 = 1 := by
  rw [racahP_def, Hypergeometric.racahPolynomial_eval_zero]

private lemma racahP_eval_eta (N : ℕ) (d a b : ℝ) (n : ℕ) (x : ℝ) :
    racahP N d a b n (x * (x + d)) =
      Hypergeometric.terminating4F3One n (n + racahTd N d a b) (-x) (x + d) a (-(N : ℝ)) b := by
  rw [racahP_def]
  have hlat : x * (x + d) = x * (x + (b - 1) + (d - b) + 1) := by ring
  rw [hlat, Hypergeometric.racahPolynomial_eval_lattice]
  congr 1 <;> first | (rw [racahTd_def]; ring) | ring

/-- Difference eigenvalue equation for Racah polynomials via `racahGen_eigen` at `s = d`. -/
theorem racah_diffEq {N : ℕ} {d a b : ℝ} (hd : 0 < d) (ha : N + d < a) (hb0 : 0 < b)
    {n x : ℕ} (hn : n ≤ N) :
    racahB N d a b x *
        (racahP N d a b n (racahEta d x) - racahP N d a b n (racahEta d (x + 1))) +
      racahD N d a b x *
        (racahP N d a b n (racahEta d x) - racahP N d a b n (racahEta d (x - 1))) =
      racahE N d a b n * racahP N d a b n (racahEta d x) := by
  have ha0 : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hgen := racahGen_eigen (N := N) (a := a) (b := b) (s := d) (by linarith) hd.ne' ha0 hb0 hn x
  simpa only [racahB_def, racahD_def, racahE_def, racahTd_def, racahEta_def, racahBGen,
    racahDGen, racahP_eval_eta] using hgen

/-- Three-term recurrence for Racah polynomials via self-duality (`racahGen_eigen` at
`s = \tilde{d}`). -/
theorem racah_threeTerm {N : ℕ} {d a b : ℝ} (hd : 0 < d) (ha : N + d < a) (hb0 : 0 < b)
    (htd : a + b ≠ N + d + 1) {n x : ℕ} (hx : x ≤ N) :
    racahEta d x * racahP N d a b n (racahEta d x) =
      racahA N d a b n *
          (racahP N d a b (n + 1) (racahEta d x) - racahP N d a b n (racahEta d x)) +
        racahC N d a b n *
          (racahP N d a b (n - 1) (racahEta d x) - racahP N d a b n (racahEta d x)) := by
  have ha0 : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have htd_gt : -1 < racahTd N d a b := by rw [racahTd_def]; linarith
  have htd_ne : racahTd N d a b ≠ 0 := by
    rw [racahTd_def]
    intro h0
    apply htd
    linarith
  have hgen := racahGen_eigen (N := N) (a := a) (b := b) (s := racahTd N d a b)
    htd_gt htd_ne ha0 hb0 hx n
  have hdual_p : ∀ m : ℕ, racahP N d a b m (racahEta d x) =
      Hypergeometric.terminating4F3One x (x + (a + b - N - racahTd N d a b - 1))
        (-(m : ℝ)) ((m : ℝ) + racahTd N d a b) a (-(N : ℝ)) b := by
    intro m
    rw [racahEta_def, racahP_eval_eta, Hypergeometric.terminating4F3One_def,
      Hypergeometric.terminating4F3One_def]
    have h4 : a + b - (N : ℝ) - racahTd N d a b - 1 = d := by rw [racahTd_def]; ring
    rw [h4]
    have hswap := terminatingGeneralized_swap_trunc (m := m) (n := x)
      (a := ![-(m : ℝ), (m : ℝ) + racahTd N d a b, -(x : ℝ), (x : ℝ) + d])
      ![a, -(N : ℝ), b] 1 (i₀ := 0) (i₁ := 2) rfl rfl
    rw [hswap]
    have hperm : (![-(x : ℝ), (x : ℝ) + d, -(m : ℝ), (m : ℝ) + racahTd N d a b] : Fin 4 → ℝ) =
        ((![-(m : ℝ), (m : ℝ) + racahTd N d a b, -(x : ℝ), (x : ℝ) + d] : Fin 4 → ℝ) ∘
          Equiv.swap 0 2) ∘ Equiv.swap 1 3 := by
      funext i
      fin_cases i <;> rfl
    rw [hperm, Hypergeometric.terminatingGeneralized_comp_perm_upper,
      Hypergeometric.terminatingGeneralized_comp_perm_upper]
  have hd_eq : a + b - (N : ℝ) - racahTd N d a b - 1 = d := by rw [racahTd_def]; ring
  rw [← hdual_p n, ← hdual_p (n + 1), ← hdual_p (n - 1), hd_eq] at hgen
  have hA_eq : racahBGen N a b (racahTd N d a b) n = -racahA N d a b n := by
    rw [racahBGen, racahA_def]
    ring
  have hC_eq : racahDGen N a b (racahTd N d a b) n = -racahC N d a b n := by
    rw [racahDGen, racahC_def]
    ring
  rw [hA_eq, hC_eq, ← racahEta_def d x] at hgen
  linarith

private lemma racah_R_diag (N : ℕ) {d a b : ℝ} (ha : N + d < a) (hb0 : 0 < b)
    (htd : a + b ≠ N + d + 1) (n : ℕ) :
    (racahR0 N d a b).eval (racahE N d a b n) * (-(racahA N d a b n + racahC N d a b n)) =
      -(racahRm1 N d a b).eval (racahE N d a b n) := by
  have htd_gt : -1 < racahTd N d a b := by rw [racahTd_def]; linarith
  have htd_ne : racahTd N d a b ≠ 0 := by
    rw [racahTd_def]
    intro h0; apply htd; linarith
  rw [racahR0_def, racahRm1_def, racahE_def, racahA_def, racahC_def]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hden1 : racahTd N d a b ≠ 0 := htd_ne
    have hden2 : racahTd N d a b + 1 ≠ 0 := by linarith
    simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub, add_zero, zero_div]
    rw [← neg_div, mul_div_assoc', div_eq_iff (mul_ne_zero hden1 hden2), racahTd_def]
    ring
  · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hden0 : 2 * (n : ℝ) + racahTd N d a b - 1 ≠ 0 := by linarith
    have hden1 : 2 * (n : ℝ) + racahTd N d a b ≠ 0 := by linarith
    have hden2 : 2 * (n : ℝ) + racahTd N d a b + 1 ≠ 0 := by linarith
    rw [add_div_mul_eq hden0 hden1 hden2, ← neg_div, mul_div_assoc',
      div_eq_iff (mul_ne_zero (mul_ne_zero hden0 hden1) hden2), racahTd_def]
    ring

/-- Full spectral and double-commutator moment package for the Racah system. -/
theorem racah_system_moments {N : ℕ} (hN : 1 ≤ N) {d a b : ℝ} (hd : 0 < d) (ha : N + d < a)
    (hb0 : 0 < b) (hb1 : b < 1 + d) (htd : a + b ≠ N + d + 1) :
    let H := birthDeathHam N (racahB N d a b) (racahD N d a b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ racahEta d x.val
    ∃ (U : OpMat N) (dc : ℕ → ℝ),
      (∀ n, n ≤ N → 0 < dc n) ∧
      Uᴴ * U = 1 ∧
      U * Uᴴ = 1 ∧
      H = spectralOp U (fun n ↦ (racahE N d a b n.val : ℂ)) ∧
      (∀ n, n ≤ N → 0 ≤ racahE N d a b n) ∧
      liouvillePow H 2 ηMat =
        ηMat * Polynomial.aeval H (racahR0 N d a b) +
          liouville H ηMat * Polynomial.aeval H racahR1 +
          Polynomial.aeval H (racahRm1 N d a b) ∧
      0 < ∑ x ∈ range (N + 1), racahEta d x ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          2 * (∑ n ∈ range N,
              racahA N d a b n * racahC N d a b (n + 1) *
                (2 * (n : ℝ) + racahTd N d a b + 1) ^ (2 * m)) /
            (∑ x ∈ range (N + 1), racahEta d x ^ 2) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 := by
  let td := racahTd N d a b
  let ap : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) + td + 1
  let am : ℕ → ℝ := fun n ↦ -(2 * (n : ℝ) + td - 1)
  have hBD := isBirthDeathRates_racah hd ha hb0 hb1
  have hE_inj : ∀ m n, m ≤ N → n ≤ N → m ≠ n → racahE N d a b m ≠ racahE N d a b n :=
    fun _ _ _ _ hmn ↦ racahE_inj ha hb0 hmn
  have hf0 : ∀ n, n ≤ N → racahP N d a b n (racahEta d 0) ≠ 0 := fun n _ ↦ by
    rw [racahEta_def, Nat.cast_zero, zero_mul, racahP_zero]
    exact one_ne_zero
  have hdiff : ∀ n x, n ≤ N → x ≤ N →
      racahB N d a b x *
          (racahP N d a b n (racahEta d x) - racahP N d a b n (racahEta d (x + 1))) +
        racahD N d a b x *
          (racahP N d a b n (racahEta d x) - racahP N d a b n (racahEta d (x - 1))) =
        racahE N d a b n * racahP N d a b n (racahEta d x) :=
    fun _ _ hn _ ↦ racah_diffEq hd ha hb0 hn
  have h3term : ∀ n, n ≤ N → ∀ x, x ≤ N →
      racahEta d x * racahP N d a b n (racahEta d x) =
        racahA N d a b n *
            (racahP N d a b (n + 1) (racahEta d x) - racahP N d a b n (racahEta d x)) +
          racahC N d a b n *
            (racahP N d a b (n - 1) (racahEta d x) - racahP N d a b n (racahEta d x)) :=
    fun _ _ _ hx ↦ racah_threeTerm hd ha hb0 htd hx
  have hC0 : racahC N d a b 0 = 0 := by simp [racahC_def]
  have hAN : racahA N d a b N = 0 := by simp [racahA_def]
  have hsum : ∀ n, n ≤ N → ap n + am n = (racahR1).eval (racahE N d a b n) := fun n _ ↦ by
    rw [racahR1_def, eval_C]
    dsimp only [ap, am]
    ring
  have hprod : ∀ n, n ≤ N → ap n * am n = -(racahR0 N d a b).eval (racahE N d a b n) :=
    fun n _ ↦ by
      rw [racahR0_def, racahE_def]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      dsimp only [ap, am, td]
      ring
  have halp : ∀ n, n < N → racahE N d a b (n + 1) - racahE N d a b n = ap n := fun n _ ↦ by
    rw [racahE_def, racahE_def]
    dsimp only [ap, td]
    push_cast
    ring
  have halm : ∀ n, 1 ≤ n → n ≤ N → racahE N d a b (n - 1) - racahE N d a b n = am n :=
    fun n hn1 _ ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Nat.add_sub_cancel, racahE_def, racahE_def]
      dsimp only [am, td]
      push_cast
      ring
  have hshift : ∀ n, n < N → am (n + 1) = -ap n := fun n _ ↦ by
    dsimp only [ap, am]
    push_cast
    ring
  have hR_diag : ∀ n, n ≤ N →
      (racahR0 N d a b).eval (racahE N d a b n) * (-(racahA N d a b n + racahC N d a b n)) =
        -(racahRm1 N d a b).eval (racahE N d a b n) := fun n _ ↦ racah_R_diag N ha hb0 htd n
  have hη_nz : (realDiagOp fun x : Fin (N + 1) ↦ racahEta d x.val) ≠ 0 :=
    realDiagOp_nat_ne_zero_of_ne (x := 1) hN (by simp [racahEta_def]; linarith)
  obtain ⟨U, dc, hdc_pos, hU_left, hU_right, hHU, hEnn, htwocom, hnorm_pos, hmom⟩ :=
    discrete_system_moments_of_data hBD hη_nz hE_inj hf0 hdiff h3term hC0 hAN hsum hprod halp
      halm hshift hR_diag
  exact ⟨U, dc, hdc_pos, hU_left, hU_right, hHU, hEnn, htwocom, hnorm_pos, hmom⟩

/-- **Exact closed-form Krylov moments for the Racah system (`\eqref{Ra}`)**. -/
theorem krylovMoment_racah {N : ℕ} (hN : 1 ≤ N) {d a b : ℝ} (hd : 0 < d) (ha : N + d < a)
    (hb0 : 0 < b) (hb1 : b < 1 + d) (htd : a + b ≠ N + d + 1) :
    let H := birthDeathHam N (racahB N d a b) (racahD N d a b)
    let ηMat := realDiagOp fun x : Fin (N + 1) ↦ racahEta d x.val
    let td := racahTd N d a b
    ηMat ≠ 0 ∧
      ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2 ∧
      ∀ m : ℕ, 1 ≤ m →
        krylovMoment H ηMat (2 * m) =
          (2 / ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2) *
            ∑ n ∈ range N,
              (((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + td) /
                (2 * (n : ℝ) + td)) *
              (2 * (n : ℝ) + td + 1) ^ (2 * (m - 1)) *
              (((n : ℝ) + 1) * ((n : ℝ) + 1 + td - a) * ((n : ℝ) + 1 + td - b) *
                ((n : ℝ) + 1 + td + N) / (2 * (n : ℝ) + td + 2)) ∧
        krylovMoment H ηMat (2 * m - 1) = 0 ∧
        0 < krylovMoment H ηMat (2 * m) := by
  intro H ηMat td
  obtain ⟨_, _, _, _, _, _, _, _, hnorm_pos, hmom⟩ :=
    racah_system_moments hN hd ha hb0 hb1 htd
  have hnorm_sum : ∑ x ∈ range (N + 1), racahEta d x ^ 2 =
      ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2 :=
    sum_congr rfl fun x _ ↦ by rw [racahEta_def, mul_pow]
  have hnorm_sq : ‖ηMat‖ ^ 2 = ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2 := by
    rw [norm_sq_realDiagOp_nat, hnorm_sum]
  have hη0 : ηMat ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hnorm_sum] at hnorm_sq
    linarith
  have htd_gt : -1 < td := by dsimp [td]; rw [racahTd_def]; linarith
  have htd_ne : td ≠ 0 := by
    dsimp [td]; rw [racahTd_def]
    intro h0; apply htd; linarith
  refine ⟨hη0, hnorm_sq, fun m hm ↦ ?_⟩
  obtain ⟨heven, hodd⟩ := hmom m hm
  have hsum_eq : ∑ n ∈ range N,
        racahA N d a b n * racahC N d a b (n + 1) * (2 * (n : ℝ) + td + 1) ^ (2 * m) =
      ∑ n ∈ range N,
        (((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + td) /
          (2 * (n : ℝ) + td)) *
        (2 * (n : ℝ) + td + 1) ^ (2 * (m - 1)) *
        (((n : ℝ) + 1) * ((n : ℝ) + 1 + td - a) * ((n : ℝ) + 1 + td - b) *
          ((n : ℝ) + 1 + td + N) / (2 * (n : ℝ) + td + 2)) := by
    refine sum_congr rfl fun n _ ↦ ?_
    have hden1 : 2 * (n : ℝ) + td ≠ 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, mul_zero, zero_add]
        exact htd_ne
      · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        linarith
    have hden2 : 2 * (n : ℝ) + td + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hden3 : 2 * (n : ℝ) + td + 2 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hexp : 2 * m = 2 + 2 * (m - 1) := by omega
    rw [racahA_def, racahC_def, hexp, pow_add]
    change _ = _
    dsimp only [td]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) + racahTd N d a b - 1 = 2 * (n : ℝ) + racahTd N d a b + 1 by
        ring,
      show 2 * ((n : ℝ) + 1) + racahTd N d a b = 2 * (n : ℝ) + racahTd N d a b + 2 by ring,
      show ((n : ℝ) + 1 + racahTd N d a b - a) * ((n : ℝ) + 1 + racahTd N d a b - b) *
          ((n : ℝ) + 1 + racahTd N d a b + N) * ((n : ℝ) + 1) =
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + racahTd N d a b - a) *
          ((n : ℝ) + 1 + racahTd N d a b - b) * ((n : ℝ) + 1 + racahTd N d a b + N) by ring]
    exact racah_ratio_cancel hden1 hden2 hden3
  have hmoment_eq : krylovMoment H ηMat (2 * m) =
      (2 / ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2) *
        ∑ n ∈ range N,
          (((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + td) /
            (2 * (n : ℝ) + td)) *
          (2 * (n : ℝ) + td + 1) ^ (2 * (m - 1)) *
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + td - a) * ((n : ℝ) + 1 + td - b) *
            ((n : ℝ) + 1 + td + N) / (2 * (n : ℝ) + td + 2)) := by
    rw [heven, hsum_eq, hnorm_sum]
    ring
  have hmoment_pos : 0 < krylovMoment H ηMat (2 * m) := by
    rw [hmoment_eq]
    have hden_pos : 0 < ∑ x ∈ range (N + 1), (x : ℝ) ^ 2 * ((x : ℝ) + d) ^ 2 :=
      hnorm_sum ▸ hnorm_pos
    refine mul_pos (div_pos two_pos hden_pos) (sum_pos (fun n hn ↦ ?_) ⟨0, mem_range.mpr hN⟩)
    have hn_lt : n < N := mem_range.mp hn
    have hnN : (n : ℝ) ≤ (N : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast (show n + 1 ≤ N by omega)
      linarith
    have ha0 : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h1 : 0 < ((n : ℝ) + a) * ((n : ℝ) + b) := mul_pos (by positivity) (by positivity)
    have hneg1 : (n : ℝ) - N < 0 := by linarith
    have htd_ratio : 0 < ((n : ℝ) + td) / (2 * (n : ℝ) + td) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [Nat.cast_zero, zero_add, mul_zero, div_self htd_ne, zero_lt_one]
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        exact div_pos (by linarith) (by linarith)
    have hpow : 0 < (2 * (n : ℝ) + td + 1) ^ (2 * (m - 1)) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact pow_pos (by linarith) _
    have hneg2 : (n : ℝ) + 1 + td - a < 0 := by dsimp [td]; rw [racahTd_def]; linarith
    have hpos2 : 0 < (n : ℝ) + 1 + td - b := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [td]; rw [racahTd_def]; linarith
    have hpos3 : 0 < (n : ℝ) + 1 + td + N := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [td]; rw [racahTd_def]; linarith
    have hden3 : 0 < 2 * (n : ℝ) + td + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hA_neg : (((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + td) /
        (2 * (n : ℝ) + td)) < 0 := by
      rw [show ((n : ℝ) + a) * ((n : ℝ) + b) * ((n : ℝ) - N) * ((n : ℝ) + td) /
          (2 * (n : ℝ) + td) =
          (((n : ℝ) + a) * ((n : ℝ) + b)) * ((n : ℝ) - N) *
            (((n : ℝ) + td) / (2 * (n : ℝ) + td)) by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hneg1) htd_ratio
    have hC_neg : (((n : ℝ) + 1) * ((n : ℝ) + 1 + td - a) * ((n : ℝ) + 1 + td - b) *
        ((n : ℝ) + 1 + td + N) / (2 * (n : ℝ) + td + 2)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg2) hpos2) hpos3) hden3
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hA_neg hpow) hC_neg
  exact ⟨hmoment_eq, hodd, hmoment_pos⟩

end RacahSystem

end

end Papers.arxiv_2403_06391
