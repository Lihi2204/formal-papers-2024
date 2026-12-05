module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11604.OscillatorCommutators
public import Papers.arxiv_2412_11604.SymplecticExtension

/-!
# Symplectic Oscillator Realizations in `U(ℋ^{(n)})[C⁻¹]`

This file constructs the left and right metaplectic (oscillator) Lie algebra homomorphisms
`spLeftOscillatorLieHom` and `spRightOscillatorLieHom` from `LieAlgebra.Symplectic.sp (Fin n) R`
into the localized matrix Heisenberg universal enveloping algebra `LocalizedHeisUEA R n`, over
any commutative ring `R` in which `2` is invertible.

These realizations implement the single-sided symplectic derivations `spLeftDerivation` and
`spRightDerivation` as inner derivations inside `LocalizedHeisUEA R n`, repairing the Weyl-ordering
constant `∓ (n/2) δ_{ij}` and right-sided signs in Section 5 of Gerasimov–Lebedev–Oblezin
(`arXiv:2412.11604`, Lemma `\label{LEM1}`).

## Main declarations

- `spLeftOscA`, `spLeftOscB`, `spLeftOscC`: left quadratic oscillator generators in
  `LocalizedHeisUEA R n`, including the Weyl-ordering shift `-(n/2) δ_{ij}`.
- `spLeftOscillatorLieHom`: Lie algebra homomorphism `𝔰𝔭_{2n}(R) →ₗ⁅R⁆ LocalizedHeisUEA R n`
  implementing `spLeftDerivation` (`spLeftOscillatorLieHom_bracket_iota`).
- `locHeisTransposeEquiv`: involutive transpose `R`-algebra automorphism of `LocalizedHeisUEA R n`.
- `spRightOscA`, `spRightOscB`, `spRightOscC`: right quadratic oscillator generators in
  `LocalizedHeisUEA R n`, including the Weyl-ordering shift `+(n/2) δ_{ij}`.
- `spRightOscillatorLieHom`: Lie algebra homomorphism `𝔰𝔭_{2n}(R) →ₗ⁅R⁆ LocalizedHeisUEA R n`
  implementing `spRightDerivation` (`spRightOscillatorLieHom_bracket_iota`).
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix OreLocalization

section SymplecticOscillatorIdentities

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Universal associative-ring symplectic oscillator identities -/

section UniversalIdentities

variable {R : Type*} [CommRing R] {n : ℕ}
variable {T : Type*} [Ring T] [Algebra R T]
variable {x y : Fin n → Fin n → T} {c d : T}

private lemma ring_comm_mul' (a u v : T) :
    a * (u * v) - (u * v) * a = (a * u - u * a) * v + u * (a * v - v * a) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

private lemma ring_comm_finset_sum' (a : T) (f : Fin n → T) :
    a * (∑ m : Fin n, f m) - (∑ m : Fin n, f m) * a =
      ∑ m : Fin n, (a * f m - f m * a) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma ring_comm_left_sub_scalar (a b : T) (s : R) :
    (a - s • (1 : T)) * b - b * (a - s • (1 : T)) = a * b - b * a := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

private lemma ring_comm_right_sub_scalar (a b : T) (s : R) :
    a * (b - s • (1 : T)) - (b - s • (1 : T)) * a = a * b - b * a := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

/-- Commutator `[-C⁻¹ ∑_m Y_{jm} Y_{im}, X_{kl}] = δ_{jk} Y_{il} + δ_{ik} Y_{jl}`. -/
theorem osc_comm_sum_YY_X
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, y j m * y i m)) * x k l -
      x k l * (-(d * ∑ m : Fin n, y j m * y i m)) =
        (if j = k then y i l else 0) + (if i = k then y j l else 0) := by
  have hdx : (-(d * ∑ m : Fin n, y j m * y i m)) * x k l -
        x k l * (-(d * ∑ m : Fin n, y j m * y i m)) =
      d * (x k l * ∑ m : Fin n, y j m * y i m - (∑ m : Fin n, y j m * y i m) * x k l) := by
    calc
      (-(d * ∑ m : Fin n, y j m * y i m)) * x k l -
          x k l * (-(d * ∑ m : Fin n, y j m * y i m))
          = x k l * (d * ∑ m : Fin n, y j m * y i m) -
              (d * ∑ m : Fin n, y j m * y i m) * x k l := by
            rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      _ = d * (x k l * ∑ m : Fin n, y j m * y i m) -
            d * ((∑ m : Fin n, y j m * y i m) * x k l) := by
            rw [← mul_assoc (x k l), ← (hd (x k l)).eq, mul_assoc, mul_assoc]
      _ = d * (x k l * ∑ m : Fin n, y j m * y i m - (∑ m : Fin n, y j m * y i m) * x k l) :=
            (mul_sub _ _ _).symm
  rw [hdx, ring_comm_finset_sum']
  have hterm : ∀ m : Fin n,
      x k l * (y j m * y i m) - (y j m * y i m) * x k l =
        (if k = j ∧ l = m then c * y i m else 0) + (if k = i ∧ l = m then c * y j m else 0) := by
    intro m
    rw [ring_comm_mul', hxy k l j m, hxy k l i m]
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · exact (hc (y j m)).symm.eq
      · simp
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]
  congr 1
  · by_cases hjk : j = k
    · subst hjk
      simp only [true_and, ite_true]
      have hsum : (∑ m : Fin n, if l = m then c * y i m else 0) = c * y i l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [Ne.symm hml]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum, ← mul_assoc, hdc, one_mul]
    · simp [hjk, Ne.symm hjk]
  · by_cases hik : i = k
    · subst hik
      simp only [true_and, ite_true]
      have hsum : (∑ m : Fin n, if l = m then c * y j m else 0) = c * y j l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [Ne.symm hml]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum, ← mul_assoc, hdc, one_mul]
    · simp [hik, Ne.symm hik]

/-- Commutator `[-C⁻¹ ∑_m Y_{jm} Y_{im}, Y_{kl}] = 0`. -/
theorem osc_comm_sum_YY_Y
    (hd : ∀ t : T, Commute d t)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, y j m * y i m)) * y k l -
      y k l * (-(d * ∑ m : Fin n, y j m * y i m)) = 0 := by
  have hcomm : Commute (-(d * ∑ m : Fin n, y j m * y i m)) (y k l) := by
    refine Commute.neg_left ?_
    refine Commute.mul_left (hd (y k l)) ?_
    refine Commute.sum_left _ _ _ fun m _ ↦ ?_
    exact Commute.mul_left (hyy j m k l) (hyy i m k l)
  exact sub_eq_zero.mpr hcomm.eq

/-- Commutator `[C⁻¹ ∑_m X_{jm} X_{im}, X_{kl}] = 0`. -/
theorem osc_comm_sum_XX_X
    (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * x i m) * x k l -
      x k l * (d * ∑ m : Fin n, x j m * x i m) = 0 := by
  have hcomm : Commute (d * ∑ m : Fin n, x j m * x i m) (x k l) := by
    refine Commute.mul_left (hd (x k l)) ?_
    refine Commute.sum_left _ _ _ fun m _ ↦ ?_
    exact Commute.mul_left (hxx j m k l) (hxx i m k l)
  exact sub_eq_zero.mpr hcomm.eq

/-- Commutator `[C⁻¹ ∑_m X_{jm} X_{im}, Y_{kl}] = δ_{jk} X_{il} + δ_{ik} X_{jl}`. -/
theorem osc_comm_sum_XX_Y
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * x i m) * y k l -
      y k l * (d * ∑ m : Fin n, x j m * x i m) =
        (if j = k then x i l else 0) + (if i = k then x j l else 0) := by
  have hdy : (d * ∑ m : Fin n, x j m * x i m) * y k l -
        y k l * (d * ∑ m : Fin n, x j m * x i m) =
      d * ((∑ m : Fin n, x j m * x i m) * y k l - y k l * ∑ m : Fin n, x j m * x i m) := by
    rw [mul_assoc, ← mul_assoc (y k l), ← (hd (y k l)).eq, mul_assoc, ← mul_sub]
  rw [hdy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      (x j m * x i m) * y k l - y k l * (x j m * x i m) =
        (if j = k ∧ m = l then c * x i m else 0) + (if i = k ∧ m = l then c * x j m else 0) := by
    intro m
    have hstep : (x j m * x i m) * y k l - y k l * (x j m * x i m) =
        (x j m * y k l - y k l * x j m) * x i m + x j m * (x i m * y k l - y k l * x i m) := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hstep, hxy j m k l, hxy i m k l]
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · exact (hc (x j m)).symm.eq
      · simp
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]
  congr 1
  · by_cases hjk : j = k
    · subst hjk
      simp only [true_and, ite_true]
      have hsum : (∑ m : Fin n, if m = l then c * x i m else 0) = c * x i l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [hml]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum, ← mul_assoc, hdc, one_mul]
    · simp [hjk]
  · by_cases hik : i = k
    · subst hik
      simp only [true_and, ite_true]
      have hsum : (∑ m : Fin n, if m = l then c * x j m else 0) = c * x j l := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro m _ hml; simp [hml]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum, ← mul_assoc, hdc, one_mul]
    · simp [hik]

/-- Commutator `[A^L_{ij}, B^L_{kl}] = δ_{jk} B^L_{il} + δ_{jl} B^L_{ik}`. -/
theorem osc_comm_XY_YY
    (hdc : d * c = 1) (hd : ∀ t : T, Commute d t)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * (-(d * ∑ p : Fin n, y l p * y k p)) -
      (-(d * ∑ p : Fin n, y l p * y k p)) * (d * ∑ m : Fin n, x j m * y i m) =
        (if j = k then -(d * ∑ p : Fin n, y l p * y i p) else 0) +
          (if j = l then -(d * ∑ p : Fin n, y k p * y i p) else 0) := by
  set Lij := d * ∑ m : Fin n, x j m * y i m
  set Skl := ∑ p : Fin n, y l p * y k p
  have hd_comm : Lij * (-(d * Skl)) - (-(d * Skl)) * Lij = -(d * (Lij * Skl - Skl * Lij)) := by
    calc
      Lij * (-(d * Skl)) - (-(d * Skl)) * Lij
          = -(Lij * (d * Skl)) + (d * Skl) * Lij := by
            rw [mul_neg, neg_mul (d * Skl) Lij, sub_neg_eq_add]
      _ = -(d * (Lij * Skl)) + d * (Skl * Lij) := by
          rw [← mul_assoc Lij d Skl, ← (hd Lij).eq, mul_assoc d Lij Skl, mul_assoc d Skl Lij]
      _ = -(d * (Lij * Skl - Skl * Lij)) := by rw [mul_sub]; abel
  change Lij * (-(d * Skl)) - (-(d * Skl)) * Lij = _
  rw [hd_comm, ring_comm_finset_sum']
  have hterm : ∀ p : Fin n,
      Lij * (y l p * y k p) - (y l p * y k p) * Lij =
        (if j = k then y l p * y i p else 0) + (if j = l then y k p * y i p else 0) := by
    intro p
    rw [ring_comm_mul', osc_comm_sum_Y_left hdc hd hyy hxy i j l p,
      osc_comm_sum_Y_left hdc hd hyy hxy i j k p]
    rw [add_comm]
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · exact hyy i p k p
      · simp
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, neg_add]
  congr 1
  · by_cases h : j = k <;> simp [h]
  · by_cases h : j = l <;> simp [h]

/-- Commutator `[A^L_{ij}, C^L_{kl}] = -δ_{ik} C^L_{jl} - δ_{il} C^L_{jk}`. -/
theorem osc_comm_XY_XX
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * (d * ∑ p : Fin n, x l p * x k p) -
      (d * ∑ p : Fin n, x l p * x k p) * (d * ∑ m : Fin n, x j m * y i m) =
        -(if i = k then d * ∑ p : Fin n, x l p * x j p else 0) -
          (if i = l then d * ∑ p : Fin n, x k p * x j p else 0) := by
  set Lij := d * ∑ m : Fin n, x j m * y i m
  set Skl := ∑ p : Fin n, x l p * x k p
  have hd_comm : Lij * (d * Skl) - (d * Skl) * Lij = d * (Lij * Skl - Skl * Lij) := by
    calc
      Lij * (d * Skl) - (d * Skl) * Lij
          = d * (Lij * Skl) - d * (Skl * Lij) := by
            rw [← mul_assoc Lij d Skl, ← (hd Lij).eq, mul_assoc d Lij Skl, mul_assoc d Skl Lij]
      _ = d * (Lij * Skl - Skl * Lij) := (mul_sub _ _ _).symm
  change Lij * (d * Skl) - (d * Skl) * Lij = _
  rw [hd_comm, ring_comm_finset_sum']
  have hterm : ∀ p : Fin n,
      Lij * (x l p * x k p) - (x l p * x k p) * Lij =
        -(if i = k then x l p * x j p else 0) - (if i = l then x k p * x j p else 0) := by
    intro p
    rw [ring_comm_mul', osc_comm_sum_X_left hdc hc hd hxx hxy i j l p,
      osc_comm_sum_X_left hdc hc hd hxx hxy i j k p]
    rw [sub_eq_add_neg, add_comm]
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · rw [neg_mul, hxx j p k p]
      · simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_sub, mul_neg]
  congr 1
  · congr 1
    by_cases h : i = k <;> simp [h]
  · by_cases h : i = l <;> simp [h]

private lemma shifted_pair_sum [Invertible (2 : R)]
    (Q : Fin n → Fin n → T) (a b c' d' : Fin n) :
    (if a = c' then Q b d' - (if b = d' then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
      (if b = d' then Q a c' - (if a = c' then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) =
      (if a = c' then Q b d' else 0) + (if b = d' then Q a c' else 0) -
        (if a = c' ∧ b = d' then (n : R) • (1 : T) else 0) := by
  have hhalf : ((n : R) * ⅟(2 : R)) • (1 : T) + ((n : R) * ⅟(2 : R)) • (1 : T) =
      (n : R) • (1 : T) := by
    rw [← add_smul, ← two_mul, mul_left_comm, mul_invOf_self, mul_one]
  by_cases h1 : a = c' <;> by_cases h2 : b = d'
  · simp only [h1, h2, and_self, ↓reduceIte]
    rw [← hhalf]
    abel
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Commutator `[B^L_{ij}, C^L_{kl}] = δ_{ik} A^L_{jl} + δ_{jl} A^L_{ik} + δ_{jk} A^L_{il} +
δ_{il} A^L_{jk}` with the Weyl-ordering shift `-(n/2) δ_{ab}` in `A^L_{ab}`. -/
theorem osc_comm_YY_XX [Invertible (2 : R)]
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, y j m * y i m)) * (d * ∑ p : Fin n, x l p * x k p) -
      (d * ∑ p : Fin n, x l p * x k p) * (-(d * ∑ m : Fin n, y j m * y i m)) =
        (if i = k then (d * ∑ m : Fin n, x l m * y j m) -
          (if j = l then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
        (if j = l then (d * ∑ m : Fin n, x k m * y i m) -
          (if i = k then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
        (if j = k then (d * ∑ m : Fin n, x l m * y i m) -
          (if i = l then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
        (if i = l then (d * ∑ m : Fin n, x k m * y j m) -
          (if j = k then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) := by
  set Bij := -(d * ∑ m : Fin n, y j m * y i m)
  set Skl := ∑ p : Fin n, x l p * x k p
  set Q : Fin n → Fin n → T := fun a b ↦ d * ∑ m : Fin n, x b m * y a m
  have hd_comm : Bij * (d * Skl) - (d * Skl) * Bij = d * (Bij * Skl - Skl * Bij) := by
    calc
      Bij * (d * Skl) - (d * Skl) * Bij
          = d * (Bij * Skl) - d * (Skl * Bij) := by
            rw [← mul_assoc Bij d Skl, ← (hd Bij).eq, mul_assoc d Bij Skl, mul_assoc d Skl Bij]
      _ = d * (Bij * Skl - Skl * Bij) := (mul_sub _ _ _).symm
  have hYX_sum : ∀ a b : Fin n,
      d * ∑ p : Fin n, y a p * x b p =
        Q a b - (if a = b then (n : R) • (1 : T) else 0) := by
    intro a b
    have hpt : ∀ p : Fin n, y a p * x b p = x b p * y a p - (if a = b then c else 0) := by
      intro p
      have h := hxy b p a p
      have heq : (b = a ∧ p = p) ↔ a = b := by simp [eq_comm]
      rw [if_congr heq rfl rfl] at h
      exact eq_sub_of_add_eq' (by rw [← h]; abel)
    simp_rw [hpt, Finset.sum_sub_distrib, mul_sub]
    congr 1
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul R, mul_smul_comm, hdc]
    · simp [hab]
  have hterm : ∀ p : Fin n,
      Bij * (x l p * x k p) - (x l p * x k p) * Bij =
        ((if j = l then y i p * x k p else 0) + (if i = l then y j p * x k p else 0)) +
          ((if j = k then x l p * y i p else 0) + (if i = k then x l p * y j p else 0)) := by
    intro p
    rw [ring_comm_mul', osc_comm_sum_YY_X hdc hc hd hxy i j l p,
      osc_comm_sum_YY_X hdc hc hd hxy i j k p]
    simp only [add_mul, mul_add]
    congr 1
    · congr 1 <;> split_ifs <;> simp
    · congr 1 <;> split_ifs <;> simp
  have hsum_ite : ∀ (P : Prop) [Decidable P] (f : Fin n → T),
      d * ∑ p : Fin n, (if P then f p else 0) = if P then d * ∑ p : Fin n, f p else 0 := by
    intro P _ f
    by_cases hP : P <;> simp [hP]
  change Bij * (d * Skl) - (d * Skl) * Bij = _
  rw [hd_comm, ring_comm_finset_sum']
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, hsum_ite, hYX_sum]
  have hp1 := shifted_pair_sum (R := R) (n := n) Q i j k l
  have hp2 := shifted_pair_sum (R := R) (n := n) Q j i k l
  have hrhs :
      (if i = k then Q j l - (if j = l then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
      (if j = l then Q i k - (if i = k then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
      (if j = k then Q i l - (if i = l then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) +
      (if i = l then Q j k - (if j = k then ((n : R) * ⅟(2 : R)) • (1 : T) else 0) else 0) =
      ((if i = k then Q j l else 0) + (if j = l then Q i k else 0) -
        (if i = k ∧ j = l then (n : R) • (1 : T) else 0)) +
      ((if j = k then Q i l else 0) + (if i = l then Q j k else 0) -
        (if j = k ∧ i = l then (n : R) • (1 : T) else 0)) := by
    rw [← hp1, ← hp2]
    abel
  rw [hrhs]
  have h1 : (if j = l then Q i k - (if i = k then (n : R) • (1 : T) else 0) else 0) =
      (if j = l then Q i k else 0) - (if i = k ∧ j = l then (n : R) • (1 : T) else 0) := by
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
  have h2 : (if i = l then Q j k - (if j = k then (n : R) • (1 : T) else 0) else 0) =
      (if i = l then Q j k else 0) - (if j = k ∧ i = l then (n : R) • (1 : T) else 0) := by
    by_cases h1 : j = k <;> by_cases h2 : i = l <;> simp [h1, h2]
  rw [h1, h2]
  abel

end UniversalIdentities

/-! ### 2. Left symplectic oscillator representation `spLeftOscillatorLieHom` -/

section LeftSymplecticOscillator

variable (R : Type*) (n : ℕ) [CommRing R]

/-- Left quadratic oscillator generator `A^L_{ij}` with Weyl-ordering shift
`C⁻¹ ∑_k X_{jk} Y_{ik} - (n/2) δ_{ij}` in `LocalizedHeisUEA R n`. -/
def spLeftOscA [Invertible (2 : R)] (i j : Fin n) : LocalizedHeisUEA R n :=
  heisCInv R n * (∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) -
    (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0)

/-- Left quadratic oscillator generator `B^L_{ij} = -C⁻¹ ∑_k Y_{jk} Y_{ik}` in
`LocalizedHeisUEA R n`. -/
def spLeftOscB (i j : Fin n) : LocalizedHeisUEA R n :=
  -(heisCInv R n * (∑ k : Fin n, locHeisY R n j k * locHeisY R n i k))

/-- Left quadratic oscillator generator `C^L_{ij} = C⁻¹ ∑_k X_{jk} X_{ik}` in
`LocalizedHeisUEA R n`. -/
def spLeftOscC (i j : Fin n) : LocalizedHeisUEA R n :=
  heisCInv R n * (∑ k : Fin n, locHeisX R n j k * locHeisX R n i k)

theorem spLeftOscA_def [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscA R n i j =
      heisCInv R n * (∑ k : Fin n, locHeisX R n j k * locHeisY R n i k) -
        (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) := by rfl

theorem spLeftOscB_def (i j : Fin n) :
    spLeftOscB R n i j =
      -(heisCInv R n * (∑ k : Fin n, locHeisY R n j k * locHeisY R n i k)) := by rfl

theorem spLeftOscC_def (i j : Fin n) :
    spLeftOscC R n i j =
      heisCInv R n * (∑ k : Fin n, locHeisX R n j k * locHeisX R n i k) := by rfl

theorem spLeftOscB_symm (i j : Fin n) : spLeftOscB R n j i = spLeftOscB R n i j := by
  simp only [spLeftOscB_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_Y_Y R n i k j k

theorem spLeftOscC_symm (i j : Fin n) : spLeftOscC R n j i = spLeftOscC R n i j := by
  simp only [spLeftOscC_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_X_X R n i k j k

/-- Weyl-ordered form of `spLeftOscA`:
`A^L_{ij} = (1/2) C⁻¹ ∑_k (X_{jk} Y_{ik} + Y_{ik} X_{jk})`. -/
theorem spLeftOscA_eq_weyl [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscA R n i j =
      ⅟(2 : R) • (heisCInv R n *
        ∑ k : Fin n, (locHeisX R n j k * locHeisY R n i k +
          locHeisY R n i k * locHeisX R n j k)) := by
  have hpt : ∀ k : Fin n,
      locHeisX R n j k * locHeisY R n i k + locHeisY R n i k * locHeisX R n j k =
        (2 : R) • (locHeisX R n j k * locHeisY R n i k) -
          (if i = j then locHeisC R n else 0) := by
    intro k
    have hxy := locHeis_comm_X_Y R n j k i k
    have heq : (j = i ∧ k = k) ↔ i = j := by simp [eq_comm]
    rw [if_congr heq rfl rfl] at hxy
    rw [two_smul]
    exact eq_sub_of_add_eq (by rw [← hxy]; abel)
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, mul_sub, mul_smul_comm, smul_sub,
    smul_smul, invOf_mul_self, one_smul, spLeftOscA_def]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul R, mul_smul_comm, heisCInv_mul_locHeisC, smul_smul, mul_comm]
  · simp [hij]

private lemma sum_lie_sp {L : Type*} [LieRing L] {ι : Type*} (s : Finset ι)
    (a : ι → L) (b : L) : ⁅∑ i ∈ s, a i, b⁆ = ∑ i ∈ s, ⁅a i, b⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_lie, ih, Finset.sum_insert hi]

private lemma lie_sum_sp {L : Type*} [LieRing L] {ι : Type*} (s : Finset ι)
    (a : L) (b : ι → L) : ⁅a, ∑ i ∈ s, b i⁆ = ∑ i ∈ s, ⁅a, b i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, lie_add, ih, Finset.sum_insert hi]

private lemma linear_map_lie_sum_left' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {ι : Type*} (s : Finset ι) (f : L₁ →ₗ[R] L₂)
    (a : ι → L₁) (b : L₁) (h : ∀ i ∈ s, f ⁅a i, b⁆ = ⁅f (a i), f b⁆) :
    f ⁅∑ i ∈ s, a i, b⁆ = ⁅f (∑ i ∈ s, a i), f b⁆ := by
  rw [sum_lie_sp, map_sum, map_sum, sum_lie_sp]
  exact Finset.sum_congr rfl h

private lemma linear_map_lie_sum_right' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {ι : Type*} (s : Finset ι) (f : L₁ →ₗ[R] L₂)
    (a : L₁) (b : ι → L₁) (h : ∀ i ∈ s, f ⁅a, b i⁆ = ⁅f a, f (b i)⁆) :
    f ⁅a, ∑ i ∈ s, b i⁆ = ⁅f a, f (∑ i ∈ s, b i)⁆ := by
  rw [lie_sum_sp, map_sum, map_sum, lie_sum_sp]
  exact Finset.sum_congr rfl h

private lemma linear_map_lie_add_left' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) {a₁ a₂ b : L₁}
    (h1 : f ⁅a₁, b⁆ = ⁅f a₁, f b⁆) (h2 : f ⁅a₂, b⁆ = ⁅f a₂, f b⁆) :
    f ⁅a₁ + a₂, b⁆ = ⁅f (a₁ + a₂), f b⁆ := by
  rw [add_lie, map_add, map_add, add_lie, h1, h2]

private lemma linear_map_lie_add_right' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) {a b₁ b₂ : L₁}
    (h1 : f ⁅a, b₁⁆ = ⁅f a, f b₁⁆) (h2 : f ⁅a, b₂⁆ = ⁅f a, f b₂⁆) :
    f ⁅a, b₁ + b₂⁆ = ⁅f a, f (b₁ + b₂)⁆ := by
  rw [lie_add, map_add, map_add, lie_add, h1, h2]

private lemma linear_map_lie_smul_left' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) (r : R) {a b : L₁}
    (h : f ⁅a, b⁆ = ⁅f a, f b⁆) : f ⁅r • a, b⁆ = ⁅f (r • a), f b⁆ := by
  rw [smul_lie, map_smul, map_smul, smul_lie, h]

private lemma linear_map_lie_smul_right' {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (f : L₁ →ₗ[R] L₂) (r : R) {a b : L₁}
    (h : f ⁅a, b⁆ = ⁅f a, f b⁆) : f ⁅a, r • b⁆ = ⁅f a, f (r • b)⁆ := by
  rw [lie_smul, map_smul, map_smul, lie_smul, h]

private lemma sum_single_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (f : Fin n → Fin n → M) (i j : Fin n) :
    ∑ a : Fin n, ∑ b : Fin n, (Matrix.single i j (1 : R) a b) • f a b = f i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.single, Ne.symm hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_single_add_symm_smul [Invertible (2 : R)] {M : Type*} [AddCommMonoid M]
    [Module R M] (f : Fin n → Fin n → M) (hsym : ∀ a b, f b a = f a b) (i j : Fin n) :
    ⅟(2 : R) • ∑ a : Fin n, ∑ b : Fin n,
      ((Matrix.single i j (1 : R) + Matrix.single j i (1 : R)) a b) • f a b = f i j := by
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul, hsym j i,
    ← two_smul R, smul_smul, invOf_mul_self, one_smul]

private def spLeftOscLinear [Invertible (2 : R)] :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ[R] LocalizedHeisUEA R n where
  toFun M :=
    (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₁₁ i j • spLeftOscA R n i j) +
      ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₁₂ i j • spLeftOscB R n i j) +
      ⅟(2 : R) • (∑ i : Fin n, ∑ j : Fin n, M.1.toBlocks₂₁ i j • spLeftOscC R n i j)
  map_add' M₁ M₂ := by
    have h11 : ∀ i j, (M₁ + M₂).1.toBlocks₁₁ i j = M₁.1.toBlocks₁₁ i j + M₂.1.toBlocks₁₁ i j :=
      fun _ _ ↦ rfl
    have h12 : ∀ i j, (M₁ + M₂).1.toBlocks₁₂ i j = M₁.1.toBlocks₁₂ i j + M₂.1.toBlocks₁₂ i j :=
      fun _ _ ↦ rfl
    have h21 : ∀ i j, (M₁ + M₂).1.toBlocks₂₁ i j = M₁.1.toBlocks₂₁ i j + M₂.1.toBlocks₂₁ i j :=
      fun _ _ ↦ rfl
    simp only [h11, h12, h21, add_smul, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' r M := by
    have h11 : ∀ i j, (r • M).1.toBlocks₁₁ i j = r * M.1.toBlocks₁₁ i j := fun _ _ ↦ rfl
    have h12 : ∀ i j, (r • M).1.toBlocks₁₂ i j = r * M.1.toBlocks₁₂ i j := fun _ _ ↦ rfl
    have h21 : ∀ i j, (r • M).1.toBlocks₂₁ i j = r * M.1.toBlocks₂₁ i j := fun _ _ ↦ rfl
    simp only [h11, h12, h21, mul_smul, ← Finset.smul_sum, smul_add, RingHom.id_apply,
      smul_comm (⅟(2 : R)) r]

private lemma spLeftOscLinear_spA [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscLinear R n (spA i j) = spLeftOscA R n i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
      ((spA i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₁ a b) • spLeftOscA R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spA i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₂ a b) • spLeftOscB R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spA i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₂₁ a b) • spLeftOscC R n a b) = _
  simp only [spA_val, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
    add_zero, sum_single_smul]

private lemma spLeftOscLinear_spB [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscLinear R n (spB i j) = spLeftOscB R n i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
      ((spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₁ a b) • spLeftOscA R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₂ a b) • spLeftOscB R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₂₁ a b) • spLeftOscC R n a b) = _
  simp only [spB_val, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
    zero_add, add_zero, sum_single_add_symm_smul R n (spLeftOscB R n) (spLeftOscB_symm R n)]

private lemma spLeftOscLinear_spC [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscLinear R n (spC i j) = spLeftOscC R n i j := by
  change (∑ a : Fin n, ∑ b : Fin n,
      ((spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₁ a b) • spLeftOscA R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₁₂ a b) • spLeftOscB R n a b) +
    ⅟(2 : R) • (∑ a : Fin n, ∑ b : Fin n,
      ((spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1.toBlocks₂₁ a b) • spLeftOscC R n a b) = _
  simp only [spC_val, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero,
    zero_add, sum_single_add_symm_smul R n (spLeftOscC R n) (spLeftOscC_symm R n)]

/-- Left symplectic oscillator Lie algebra homomorphism
`𝔰𝔭_{2n}(R) →ₗ⁅R⁆ LocalizedHeisUEA R n`, mapping `a_{ij} ↦ A^L_{ij}`, `b_{ij} ↦ B^L_{ij}`,
`c_{ij} ↦ C^L_{ij}`. -/
def spLeftOscillatorLieHom [Invertible (2 : R)] :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ LocalizedHeisUEA R n :=
  have hAA : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R), spA k l⁆ =
        ⁅spLeftOscLinear R n (spA i j), spLeftOscLinear R n (spA k l)⁆ := by
    intro i j k l
    rw [sp_lie_A_A, map_sub, spLeftOscLinear_spA, spLeftOscLinear_spA,
      LieRing.of_associative_ring_bracket, spLeftOscA_def, spLeftOscA_def]
    have hsc1 : ∀ s : R,
        (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m - s • (1 : LocalizedHeisUEA R n)) *
            (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m -
              if k = l then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) -
          (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m -
              if k = l then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) *
            (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m -
              s • (1 : LocalizedHeisUEA R n)) =
          (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m) *
            (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m) -
          (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m) *
            (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m) := by
      intro s
      rw [ring_comm_left_sub_scalar]
      by_cases hkl : k = l
      · simp only [hkl, ↓reduceIte, ring_comm_right_sub_scalar]
      · simp [hkl]
    have hcomm :
        (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m -
            if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) *
          (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m -
            if k = l then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) -
        (heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n k m -
            if k = l then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) *
          (heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n i m -
            if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
        (if j = k then heisCInv R n * ∑ m, locHeisX R n l m * locHeisY R n i m else 0) -
          (if l = i then heisCInv R n * ∑ m, locHeisX R n j m * locHeisY R n k m else 0) := by
      have hite : (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
          (if i = j then (n : R) * ⅟(2 : R) else 0) • (1 : LocalizedHeisUEA R n) := by
        split_ifs <;> simp
      rw [hite, hsc1]
      exact osc_comm_L_L (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
        (heisCInv_commute R n) (locHeis_comm_X_X R n) (locHeis_comm_Y_Y R n)
        (locHeis_comm_X_Y R n) i j k l
    rw [hcomm]
    by_cases h1 : j = k <;> by_cases h2 : i = l
    · subst h1; subst h2
      simp only [↓reduceIte, spLeftOscLinear_spA, spLeftOscA_def]
      abel
    · subst h1
      simp only [h2, Ne.symm h2, ↓reduceIte, map_zero, sub_zero, spLeftOscLinear_spA,
        spLeftOscA_def]
    · subst h2
      simp only [h1, Ne.symm h1, ↓reduceIte, map_zero, zero_sub, sub_zero,
        spLeftOscLinear_spA, spLeftOscA_def]
    · simp [h1, h2, Ne.symm h2]
  have hBB : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spB i j : LieAlgebra.Symplectic.sp (Fin n) R), spB k l⁆ =
        ⁅spLeftOscLinear R n (spB i j), spLeftOscLinear R n (spB k l)⁆ := by
    intro i j k l
    rw [sp_lie_B_B, map_zero, spLeftOscLinear_spB, spLeftOscLinear_spB,
      LieRing.of_associative_ring_bracket, spLeftOscB_def, spLeftOscB_def]
    have hcomm : Commute
        (-(heisCInv R n * ∑ m : Fin n, locHeisY R n j m * locHeisY R n i m))
        (-(heisCInv R n * ∑ p : Fin n, locHeisY R n l p * locHeisY R n k p)) := by
      refine Commute.neg_left (Commute.neg_right ?_)
      refine Commute.mul_left (heisCInv_commute R n _) ?_
      refine Commute.mul_right (heisCInv_commute R n _).symm ?_
      refine Commute.sum_left _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun p _ ↦ ?_
      exact Commute.mul_left
        (Commute.mul_right (locHeis_comm_Y_Y R n j m l p) (locHeis_comm_Y_Y R n j m k p))
        (Commute.mul_right (locHeis_comm_Y_Y R n i m l p) (locHeis_comm_Y_Y R n i m k p))
    exact (sub_eq_zero.mpr hcomm.eq).symm
  have hCC : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spC i j : LieAlgebra.Symplectic.sp (Fin n) R), spC k l⁆ =
        ⁅spLeftOscLinear R n (spC i j), spLeftOscLinear R n (spC k l)⁆ := by
    intro i j k l
    rw [sp_lie_C_C, map_zero, spLeftOscLinear_spC, spLeftOscLinear_spC,
      LieRing.of_associative_ring_bracket, spLeftOscC_def, spLeftOscC_def]
    have hcomm : Commute
        (heisCInv R n * ∑ m : Fin n, locHeisX R n j m * locHeisX R n i m)
        (heisCInv R n * ∑ p : Fin n, locHeisX R n l p * locHeisX R n k p) := by
      refine Commute.mul_left (heisCInv_commute R n _) ?_
      refine Commute.mul_right (heisCInv_commute R n _).symm ?_
      refine Commute.sum_left _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun p _ ↦ ?_
      exact Commute.mul_left
        (Commute.mul_right (locHeis_comm_X_X R n j m l p) (locHeis_comm_X_X R n j m k p))
        (Commute.mul_right (locHeis_comm_X_X R n i m l p) (locHeis_comm_X_X R n i m k p))
    exact (sub_eq_zero.mpr hcomm.eq).symm
  have hAB : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R), spB k l⁆ =
        ⁅spLeftOscLinear R n (spA i j), spLeftOscLinear R n (spB k l)⁆ := by
    intro i j k l
    rw [sp_lie_A_B, map_add, spLeftOscLinear_spA, spLeftOscLinear_spB,
      LieRing.of_associative_ring_bracket, spLeftOscA_def, spLeftOscB_def]
    have hite : (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
        (if i = j then (n : R) * ⅟(2 : R) else 0) • (1 : LocalizedHeisUEA R n) := by
      split_ifs <;> simp
    rw [hite, ring_comm_left_sub_scalar,
      osc_comm_XY_YY (heisCInv_mul_locHeisC R n) (heisCInv_commute R n)
        (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    congr 1
    · by_cases h : j = k <;> simp [h, spLeftOscLinear_spB, spLeftOscB_def]
    · by_cases h : j = l <;> simp [h, spLeftOscLinear_spB, spLeftOscB_def]
  have hBA : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spB i j : LieAlgebra.Symplectic.sp (Fin n) R), spA k l⁆ =
        ⁅spLeftOscLinear R n (spB i j), spLeftOscLinear R n (spA k l)⁆ := by
    intro i j k l
    rw [← lie_skew, map_neg, hAB, lie_skew]
  have hAC : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spA i j : LieAlgebra.Symplectic.sp (Fin n) R), spC k l⁆ =
        ⁅spLeftOscLinear R n (spA i j), spLeftOscLinear R n (spC k l)⁆ := by
    intro i j k l
    rw [sp_lie_A_C, map_sub, map_neg, spLeftOscLinear_spA, spLeftOscLinear_spC,
      LieRing.of_associative_ring_bracket, spLeftOscA_def, spLeftOscC_def]
    have hite : (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
        (if i = j then (n : R) * ⅟(2 : R) else 0) • (1 : LocalizedHeisUEA R n) := by
      split_ifs <;> simp
    rw [hite, ring_comm_left_sub_scalar,
      osc_comm_XY_XX (heisCInv_mul_locHeisC R n) (locHeisC_commute R n) (heisCInv_commute R n)
        (locHeis_comm_X_X R n) (locHeis_comm_X_Y R n)]
    congr 1
    · congr 1
      by_cases h : i = k <;> simp [h, spLeftOscLinear_spC, spLeftOscC_def]
    · by_cases h : i = l <;> simp [h, spLeftOscLinear_spC, spLeftOscC_def]
  have hCA : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spC i j : LieAlgebra.Symplectic.sp (Fin n) R), spA k l⁆ =
        ⁅spLeftOscLinear R n (spC i j), spLeftOscLinear R n (spA k l)⁆ := by
    intro i j k l
    rw [← lie_skew, map_neg, hAC, lie_skew]
  have hBC : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spB i j : LieAlgebra.Symplectic.sp (Fin n) R), spC k l⁆ =
        ⁅spLeftOscLinear R n (spB i j), spLeftOscLinear R n (spC k l)⁆ := by
    intro i j k l
    rw [sp_lie_B_C, map_add, map_add, map_add, spLeftOscLinear_spB, spLeftOscLinear_spC,
      LieRing.of_associative_ring_bracket, spLeftOscB_def, spLeftOscC_def,
      osc_comm_YY_XX (R := R) (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
        (heisCInv_commute R n) (locHeis_comm_X_Y R n)]
    congr 1
    · congr 1
      · congr 1
        · by_cases h : i = k <;> simp [h, spLeftOscLinear_spA, spLeftOscA_def]
        · by_cases h : j = l <;> simp [h, spLeftOscLinear_spA, spLeftOscA_def]
      · by_cases h : j = k <;> simp [h, spLeftOscLinear_spA, spLeftOscA_def]
    · by_cases h : i = l <;> simp [h, spLeftOscLinear_spA, spLeftOscA_def]
  have hCB : ∀ i j k l : Fin n,
      spLeftOscLinear R n ⁅(spC i j : LieAlgebra.Symplectic.sp (Fin n) R), spB k l⁆ =
        ⁅spLeftOscLinear R n (spC i j), spLeftOscLinear R n (spB k l)⁆ := by
    intro i j k l
    rw [← lie_skew, map_neg, hBC, lie_skew]
  let φ := spLeftOscLinear R n
  have hright : ∀ (g : LieAlgebra.Symplectic.sp (Fin n) R)
      (hA : ∀ k l, φ ⁅g, spA k l⁆ = ⁅φ g, φ (spA k l)⁆)
      (hB : ∀ k l, φ ⁅g, spB k l⁆ = ⁅φ g, φ (spB k l)⁆)
      (hC : ∀ k l, φ ⁅g, spC k l⁆ = ⁅φ g, φ (spC k l)⁆)
      (N : LieAlgebra.Symplectic.sp (Fin n) R),
      φ ⁅g, N⁆ = ⁅φ g, φ N⁆ := by
    intro g hA hB hC N
    rw [sp_eq_sum_generators N]
    refine linear_map_lie_add_right' R φ
      (linear_map_lie_add_right' R φ
        (linear_map_lie_sum_right' R _ φ _ _ fun k _ ↦
          linear_map_lie_sum_right' R _ φ _ _ fun l _ ↦
          linear_map_lie_smul_right' R φ _ (hA k l))
        (linear_map_lie_smul_right' R φ _ <|
          linear_map_lie_sum_right' R _ φ _ _ fun k _ ↦
          linear_map_lie_sum_right' R _ φ _ _ fun l _ ↦
          linear_map_lie_smul_right' R φ _ (hB k l)))
      (linear_map_lie_smul_right' R φ _ <|
        linear_map_lie_sum_right' R _ φ _ _ fun k _ ↦
        linear_map_lie_sum_right' R _ φ _ _ fun l _ ↦
        linear_map_lie_smul_right' R φ _ (hC k l))
  { φ with
    map_lie' := fun {M N} ↦ by
      rw [sp_eq_sum_generators M]
      refine linear_map_lie_add_left' R φ
        (linear_map_lie_add_left' R φ
          (linear_map_lie_sum_left' R _ φ _ _ fun i _ ↦
            linear_map_lie_sum_left' R _ φ _ _ fun j _ ↦
            linear_map_lie_smul_left' R φ _ (hright (spA i j) (hAA i j) (hAB i j) (hAC i j) N))
          (linear_map_lie_smul_left' R φ _ <|
            linear_map_lie_sum_left' R _ φ _ _ fun i _ ↦
            linear_map_lie_sum_left' R _ φ _ _ fun j _ ↦
            linear_map_lie_smul_left' R φ _ (hright (spB i j) (hBA i j) (hBB i j) (hBC i j) N)))
        (linear_map_lie_smul_left' R φ _ <|
          linear_map_lie_sum_left' R _ φ _ _ fun i _ ↦
          linear_map_lie_sum_left' R _ φ _ _ fun j _ ↦
          linear_map_lie_smul_left' R φ _ (hright (spC i j) (hCA i j) (hCB i j) (hCC i j) N)) }

@[simp]
theorem spLeftOscillatorLieHom_spA [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscillatorLieHom R n (spA i j) = spLeftOscA R n i j :=
  spLeftOscLinear_spA R n i j

@[simp]
theorem spLeftOscillatorLieHom_spB [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscillatorLieHom R n (spB i j) = spLeftOscB R n i j :=
  spLeftOscLinear_spB R n i j

@[simp]
theorem spLeftOscillatorLieHom_spC [Invertible (2 : R)] (i j : Fin n) :
    spLeftOscillatorLieHom R n (spC i j) = spLeftOscC R n i j :=
  spLeftOscLinear_spC R n i j

/-- The left symplectic oscillator realization implements `spLeftDerivation` inside
`LocalizedHeisUEA R n`. -/
theorem spLeftOscillatorLieHom_bracket_iota [Invertible (2 : R)]
    (M : LieAlgebra.Symplectic.sp (Fin n) R) (u : MatrixHeisenberg R n) :
    ⁅spLeftOscillatorLieHom R n M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n M u) := by
  have hC : ∀ N : LieAlgebra.Symplectic.sp (Fin n) R,
      ⁅spLeftOscillatorLieHom R n N, localizedUEAIota R (heisCentralPowers R n) heisC⁆ =
        localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n N heisC) := by
    intro N
    have h0 : spLeftDerivation R n N heisC = 0 := by ext <;> simp
    rw [h0, map_zero, LieRing.of_associative_ring_bracket, ← locHeisC_def]
    exact sub_eq_zero.mpr (locHeisC_commute R n _).symm.eq
  have hA_X : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spA i j),
          localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spA i j) (heisX k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spA, LieRing.of_associative_ring_bracket, spLeftOscA_def,
      ← locHeisX_def]
    have hite : (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
        (if i = j then (n : R) * ⅟(2 : R) else 0) • (1 : LocalizedHeisUEA R n) := by
      split_ifs <;> simp
    rw [hite, ring_comm_left_sub_scalar,
      osc_comm_sum_X_left (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
        (heisCInv_commute R n) (locHeis_comm_X_X R n) (locHeis_comm_X_Y R n)]
    have hdrv : spLeftDerivation R n (spA i j) (heisX k l) =
        if i = k then -heisX j l else 0 := by
      ext
      · simp only [spLeftDerivation_apply_X, spA_val, Matrix.toBlocks_fromBlocks₁₁,
          Matrix.toBlocks_fromBlocks₂₁, heisX_X, heisX_Y, Matrix.mul_zero, add_zero,
          Matrix.transpose_single, single_mul_single_eq_ite]
        by_cases h : i = k <;> simp [h]
      · by_cases h : i = k <;> simp [spLeftDerivation_apply_Y, h]
      · by_cases h : i = k <;> simp [h]
    rw [hdrv]
    by_cases h : i = k <;> simp [h, locHeisX_def]
  have hA_Y : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spA i j),
          localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spA i j) (heisY k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spA, LieRing.of_associative_ring_bracket, spLeftOscA_def,
      ← locHeisY_def]
    have hite : (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) =
        (if i = j then (n : R) * ⅟(2 : R) else 0) • (1 : LocalizedHeisUEA R n) := by
      split_ifs <;> simp
    rw [hite, ring_comm_left_sub_scalar,
      osc_comm_sum_Y_left (heisCInv_mul_locHeisC R n) (heisCInv_commute R n)
        (locHeis_comm_Y_Y R n) (locHeis_comm_X_Y R n)]
    have hdrv : spLeftDerivation R n (spA i j) (heisY k l) =
        if j = k then heisY i l else 0 := by
      ext
      · by_cases h : j = k <;> simp [spLeftDerivation_apply_X, h]
      · simp only [spLeftDerivation_apply_Y, spA_val, Matrix.toBlocks_fromBlocks₁₂,
          Matrix.toBlocks_fromBlocks₁₁, heisY_X, heisY_Y, Matrix.mul_zero, zero_add,
          single_mul_single_eq_ite]
        by_cases h : j = k <;> simp [h]
      · by_cases h : j = k <;> simp [h]
    rw [hdrv]
    by_cases h : j = k <;> simp [h, locHeisY_def]
  have hB_X : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spB i j),
          localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spB i j) (heisX k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spB, LieRing.of_associative_ring_bracket, spLeftOscB_def,
      ← locHeisX_def, osc_comm_sum_YY_X (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
        (heisCInv_commute R n) (locHeis_comm_X_Y R n)]
    have hdrv : spLeftDerivation R n (spB i j) (heisX k l) =
        (if j = k then heisY i l else 0) + (if i = k then heisY j l else 0) := by
      ext
      · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [spLeftDerivation_apply_X, h1, h2]
      · simp only [spLeftDerivation_apply_Y, spB_val, Matrix.toBlocks_fromBlocks₁₂,
          Matrix.toBlocks_fromBlocks₁₁, heisX_X, heisX_Y, Matrix.mul_zero, add_zero, add_mul,
          single_mul_single_eq_ite, MatrixHeisenberg.add_Y]
        by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]
      · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]
    rw [hdrv, map_add]
    congr 1
    · by_cases h : j = k <;> simp [h, locHeisY_def]
    · by_cases h : i = k <;> simp [h, locHeisY_def]
  have hB_Y : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spB i j),
          localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spB i j) (heisY k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spB, LieRing.of_associative_ring_bracket, spLeftOscB_def,
      ← locHeisY_def, osc_comm_sum_YY_Y (heisCInv_commute R n) (locHeis_comm_Y_Y R n)]
    have hdrv : spLeftDerivation R n (spB i j) (heisY k l) = 0 := by
      ext <;> simp [spLeftDerivation_apply_X, spLeftDerivation_apply_Y, spB_val]
    rw [hdrv, map_zero]
  have hC_X : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spC i j),
          localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spC i j) (heisX k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spC, LieRing.of_associative_ring_bracket, spLeftOscC_def,
      ← locHeisX_def, osc_comm_sum_XX_X (heisCInv_commute R n) (locHeis_comm_X_X R n)]
    have hdrv : spLeftDerivation R n (spC i j) (heisX k l) = 0 := by
      ext <;> simp [spLeftDerivation_apply_X, spLeftDerivation_apply_Y, spC_val]
    rw [hdrv, map_zero]
  have hC_Y : ∀ i j k l : Fin n,
      ⁅spLeftOscillatorLieHom R n (spC i j),
          localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (spC i j) (heisY k l)) := by
    intro i j k l
    rw [spLeftOscillatorLieHom_spC, LieRing.of_associative_ring_bracket, spLeftOscC_def,
      ← locHeisY_def, osc_comm_sum_XX_Y (heisCInv_mul_locHeisC R n) (locHeisC_commute R n)
        (heisCInv_commute R n) (locHeis_comm_X_Y R n)]
    have hdrv : spLeftDerivation R n (spC i j) (heisY k l) =
        (if j = k then heisX i l else 0) + (if i = k then heisX j l else 0) := by
      ext
      · simp only [spLeftDerivation_apply_X, spC_val, Matrix.toBlocks_fromBlocks₁₁,
          Matrix.toBlocks_fromBlocks₂₁, heisY_X, heisY_Y, Matrix.mul_zero, neg_zero, zero_add,
          add_mul, single_mul_single_eq_ite, MatrixHeisenberg.add_X]
        by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]
      · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [spLeftDerivation_apply_Y, h1, h2]
      · by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp [h1, h2]
    rw [hdrv, map_add]
    congr 1
    · by_cases h : j = k <;> simp [h, locHeisX_def]
    · by_cases h : i = k <;> simp [h, locHeisX_def]
  have hgen_u : ∀ N : LieAlgebra.Symplectic.sp (Fin n) R,
      (∀ k l, ⁅spLeftOscillatorLieHom R n N,
          localizedUEAIota R (heisCentralPowers R n) (heisX k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n N (heisX k l))) →
      (∀ k l, ⁅spLeftOscillatorLieHom R n N,
          localizedUEAIota R (heisCentralPowers R n) (heisY k l)⁆ =
        localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n N (heisY k l))) →
      ⁅spLeftOscillatorLieHom R n N, localizedUEAIota R (heisCentralPowers R n) u⁆ =
        localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n N u) := by
    intro N hX hY
    rw [MatrixHeisenberg.eq_sum_generators u]
    simp only [map_add, map_sum, map_smul, lie_add, lie_sum_sp, lie_smul]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hX]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hY]
    · rw [hC]
  have hsum_der : ∀ (s : Finset (Fin n))
      (f : Fin n → LieDerivation R (MatrixHeisenberg R n) (MatrixHeisenberg R n)),
      (∑ k ∈ s, f k) u = ∑ k ∈ s, f k u := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hdouble : ∀ (c : Fin n → Fin n → R)
      (g : Fin n → Fin n → LieAlgebra.Symplectic.sp (Fin n) R),
      (∀ i j, ⁅spLeftOscillatorLieHom R n (g i j),
          localizedUEAIota R (heisCentralPowers R n) u⁆ =
        localizedUEAIota R (heisCentralPowers R n) (spLeftDerivation R n (g i j) u)) →
      ⁅spLeftOscillatorLieHom R n (∑ i : Fin n, ∑ j : Fin n, c i j • g i j),
          localizedUEAIota R (heisCentralPowers R n) u⁆ =
        localizedUEAIota R (heisCentralPowers R n)
          (spLeftDerivation R n (∑ i : Fin n, ∑ j : Fin n, c i j • g i j) u) := by
    intro c g hg
    simp only [map_sum, map_smul, sum_lie_sp, smul_lie]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, c i j • spLeftDerivation R n (g i j)) u =
        ∑ i : Fin n, ∑ j : Fin n, c i j • spLeftDerivation R n (g i j) u := by
      rw [hsum_der]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_der]
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hg]
  conv_lhs => rw [sp_eq_sum_generators M]
  conv_rhs => rw [sp_eq_sum_generators M]
  simp only [map_add, map_smul, add_lie, smul_lie, LieDerivation.add_apply,
    LieDerivation.smul_apply]
  have h1 := hdouble (fun i j ↦ M.1.toBlocks₁₁ i j) spA
    (fun i j ↦ hgen_u (spA i j) (hA_X i j) (hA_Y i j))
  have h2 := hdouble (fun i j ↦ M.1.toBlocks₁₂ i j) spB
    (fun i j ↦ hgen_u (spB i j) (hB_X i j) (hB_Y i j))
  have h3 := hdouble (fun i j ↦ M.1.toBlocks₂₁ i j) spC
    (fun i j ↦ hgen_u (spC i j) (hC_X i j) (hC_Y i j))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 (congrArg (⅟(2 : R) • ·) h2))
    (congrArg (⅟(2 : R) • ·) h3)

end LeftSymplecticOscillator

/-! ### 3. Transpose symmetry and right symplectic oscillator `spRightOscillatorLieHom` -/

section RightSymplecticOscillator

variable (R : Type*) (n : ℕ) [CommRing R]

private def heisTransposeLieEquiv :
    MatrixHeisenberg R n ≃ₗ⁅R⁆ MatrixHeisenberg R n where
  toFun u := ⟨u.Xᵀ, u.Yᵀ, u.C⟩
  invFun u := ⟨u.Xᵀ, u.Yᵀ, u.C⟩
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp
  map_add' u v := by ext <;> simp
  map_smul' r u := by ext <;> simp
  map_lie' {u v} := by
    ext
    · simp
    · simp
    · simp only [MatrixHeisenberg.lie_C, Matrix.transpose_transpose]
      rw [← Matrix.trace_transpose (u.X * v.Yᵀ - v.X * u.Yᵀ)]
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_sub]
      rw [Matrix.trace_mul_comm v.Y u.Xᵀ, Matrix.trace_mul_comm u.Y v.Xᵀ]

private lemma heisTransposeLieEquiv_apply (u : MatrixHeisenberg R n) :
    heisTransposeLieEquiv R n u = ⟨u.Xᵀ, u.Yᵀ, u.C⟩ := rfl

private lemma heisTransposeLieEquiv_heisX (i j : Fin n) :
    heisTransposeLieEquiv R n (heisX i j) = heisX j i := by
  apply MatrixHeisenberg.ext <;> simp [heisTransposeLieEquiv_apply, Matrix.transpose_single]

private lemma heisTransposeLieEquiv_heisY (i j : Fin n) :
    heisTransposeLieEquiv R n (heisY i j) = heisY j i := by
  apply MatrixHeisenberg.ext <;> simp [heisTransposeLieEquiv_apply, Matrix.transpose_single]

private lemma heisTransposeLieEquiv_heisC :
    heisTransposeLieEquiv R n heisC = heisC := by
  apply MatrixHeisenberg.ext <;> simp [heisTransposeLieEquiv_apply]

private lemma spRightDerivation_eq_conj (M : LieAlgebra.Symplectic.sp (Fin n) R)
    (u : MatrixHeisenberg R n) :
    spRightDerivation R n M u =
      heisTransposeLieEquiv R n
        (spLeftDerivation R n (spNegTranspose R n M) (heisTransposeLieEquiv R n u)) := by
  have h11 : (spNegTranspose R n M).1.toBlocks₁₁ = -M.1.toBlocks₁₁ᵀ := by
    ext i j; simp [spNegTranspose_val, Matrix.toBlocks₁₁]
  have h21 : (spNegTranspose R n M).1.toBlocks₂₁ = -M.1.toBlocks₁₂ := by
    ext i j
    have hB := sp_toBlocks₁₂_transpose M
    have := congrFun (congrFun hB i) j
    simpa [spNegTranspose_val, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using congrArg Neg.neg this
  have h12 : (spNegTranspose R n M).1.toBlocks₁₂ = -M.1.toBlocks₂₁ := by
    ext i j
    have hC := sp_toBlocks₂₁_transpose M
    have := congrFun (congrFun hC i) j
    simpa [spNegTranspose_val, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using congrArg Neg.neg this
  apply MatrixHeisenberg.ext
  · rw [spRightDerivation_apply_X, heisTransposeLieEquiv_apply, heisTransposeLieEquiv_apply,
      spLeftDerivation_apply_X, h11, h21]
    simp [Matrix.transpose_add, Matrix.transpose_mul, sp_toBlocks₁₂_transpose M, sub_eq_add_neg]
  · rw [spRightDerivation_apply_Y, heisTransposeLieEquiv_apply, heisTransposeLieEquiv_apply,
      spLeftDerivation_apply_Y, h11, h12]
    simp [Matrix.transpose_add, Matrix.transpose_mul, sp_toBlocks₂₁_transpose M, sub_eq_add_neg]
  · simp [heisTransposeLieEquiv_apply]

private noncomputable def locHeisTransposeHom :
    LocalizedHeisUEA R n →ₐ[R] LocalizedHeisUEA R n :=
  let f : UniversalEnvelopingAlgebra R (MatrixHeisenberg R n) →ₐ[R] LocalizedHeisUEA R n :=
    UniversalEnvelopingAlgebra.lift R
      ((localizedUEAIota R (heisCentralPowers R n)).comp
        (heisTransposeLieEquiv R n).toLieHom)
  have hfC : f (heisUEACentral R n) = locHeisCUnit R n := by
    rw [heisUEACentral_def, locHeisCUnit_val]
    change UniversalEnvelopingAlgebra.lift R _ (UniversalEnvelopingAlgebra.ι R heisC) = locHeisC R n
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      heisTransposeLieEquiv_heisC, locHeisC_def]
  centralOreLiftAlgHom R f (centralPowersUnitHom f.toMonoidHom (locHeisCUnit R n) hfC)
    (fun s ↦ (centralPowersUnitHom_coe f.toMonoidHom (locHeisCUnit R n) hfC s).symm)

private lemma locHeisTransposeHom_iota (u : MatrixHeisenberg R n) :
    locHeisTransposeHom R n (localizedUEAIota R (heisCentralPowers R n) u) =
      localizedUEAIota R (heisCentralPowers R n) (heisTransposeLieEquiv R n u) := by
  simp [locHeisTransposeHom]

private lemma locHeisTransposeHom_invol :
    (locHeisTransposeHom R n).comp (locHeisTransposeHom R n) = AlgHom.id R _ := by
  apply centralOreLiftAlgHom_ext R
  intro a
  change locHeisTransposeHom R n (locHeisTransposeHom R n (OreLocalization.numeratorRingHom a)) =
    OreLocalization.numeratorRingHom a
  refine TauCeti.UniversalEnvelopingAlgebra.induction_ι R (MatrixHeisenberg R n)
    (p := fun x ↦ locHeisTransposeHom R n (locHeisTransposeHom R n
        (OreLocalization.numeratorRingHom x)) = OreLocalization.numeratorRingHom x)
    (fun u ↦ by
      rw [← localizedUEAIota_apply, locHeisTransposeHom_iota, locHeisTransposeHom_iota]
      exact congrArg (localizedUEAIota R (heisCentralPowers R n))
        ((heisTransposeLieEquiv R n).left_inv u))
    (fun r ↦ by
      have h1 : locHeisTransposeHom R n (OreLocalization.numeratorRingHom (algebraMap R _ r)) =
          algebraMap R _ r := (locHeisTransposeHom R n).commutes r
      rw [h1, AlgHom.commutes]
      rfl)
    (fun x y hx hy ↦ by simp only [map_add, hx, hy])
    (fun x y hx hy ↦ by simp only [map_mul, hx, hy])
    a

/-- Involutive transpose `R`-algebra automorphism of `LocalizedHeisUEA R n`, swapping
`X_{ij} ↔ X_{ji}` and `Y_{ij} ↔ Y_{ji}` while fixing `C`. -/
noncomputable def locHeisTransposeEquiv :
    LocalizedHeisUEA R n ≃ₐ[R] LocalizedHeisUEA R n :=
  AlgEquiv.ofAlgHom (locHeisTransposeHom R n) (locHeisTransposeHom R n)
    (locHeisTransposeHom_invol R n) (locHeisTransposeHom_invol R n)

@[simp]
theorem locHeisTransposeEquiv_locHeisX (i j : Fin n) :
    locHeisTransposeEquiv R n (locHeisX R n i j) = locHeisX R n j i := by
  change locHeisTransposeHom R n (locHeisX R n i j) = locHeisX R n j i
  rw [locHeisX_def, locHeisX_def, locHeisTransposeHom_iota, heisTransposeLieEquiv_heisX]

@[simp]
theorem locHeisTransposeEquiv_locHeisY (i j : Fin n) :
    locHeisTransposeEquiv R n (locHeisY R n i j) = locHeisY R n j i := by
  change locHeisTransposeHom R n (locHeisY R n i j) = locHeisY R n j i
  rw [locHeisY_def, locHeisY_def, locHeisTransposeHom_iota, heisTransposeLieEquiv_heisY]

@[simp]
theorem locHeisTransposeEquiv_locHeisC :
    locHeisTransposeEquiv R n (locHeisC R n) = locHeisC R n := by
  change locHeisTransposeHom R n (locHeisC R n) = locHeisC R n
  rw [locHeisC_def, locHeisTransposeHom_iota, heisTransposeLieEquiv_heisC]

@[simp]
theorem locHeisTransposeEquiv_heisCInv :
    locHeisTransposeEquiv R n (heisCInv R n) = heisCInv R n := by
  have hu : IsUnit (locHeisC R n) := by
    rw [← locHeisCUnit_val]
    exact (locHeisCUnit R n).isUnit
  refine hu.mul_right_inj.mp ?_
  calc
    locHeisC R n * locHeisTransposeEquiv R n (heisCInv R n)
        = locHeisTransposeEquiv R n (locHeisC R n) *
            locHeisTransposeEquiv R n (heisCInv R n) := by
          rw [locHeisTransposeEquiv_locHeisC]
    _ = locHeisTransposeEquiv R n (locHeisC R n * heisCInv R n) := (map_mul _ _ _).symm
    _ = 1 := by rw [locHeisC_mul_heisCInv, map_one]
    _ = locHeisC R n * heisCInv R n := (locHeisC_mul_heisCInv R n).symm

private lemma spNegTranspose_spA (i j : Fin n) :
    spNegTranspose R n (spA i j) = -spA j i := by
  apply Subtype.ext
  rw [spNegTranspose_val]
  change -(spA i j : LieAlgebra.Symplectic.sp (Fin n) R).1ᵀ =
    -(spA j i : LieAlgebra.Symplectic.sp (Fin n) R).1
  simp [spA_val, Matrix.fromBlocks_transpose, Matrix.transpose_single]

private lemma spNegTranspose_spB (i j : Fin n) :
    spNegTranspose R n (spB i j) = -spC i j := by
  apply Subtype.ext
  rw [spNegTranspose_val]
  change -(spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1ᵀ =
    -(spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1
  simp [spB_val, spC_val, Matrix.fromBlocks_transpose, Matrix.transpose_single, add_comm]

private lemma spNegTranspose_spC (i j : Fin n) :
    spNegTranspose R n (spC i j) = -spB i j := by
  apply Subtype.ext
  rw [spNegTranspose_val]
  change -(spC i j : LieAlgebra.Symplectic.sp (Fin n) R).1ᵀ =
    -(spB i j : LieAlgebra.Symplectic.sp (Fin n) R).1
  simp [spB_val, spC_val, Matrix.fromBlocks_transpose, Matrix.transpose_single, add_comm]

/-- Right quadratic oscillator generator `A^R_{ij}` with Weyl-ordering shift
`-C⁻¹ ∑_k X_{ki} Y_{kj} + (n/2) δ_{ij}` in `LocalizedHeisUEA R n`. -/
def spRightOscA [Invertible (2 : R)] (i j : Fin n) : LocalizedHeisUEA R n :=
  -(heisCInv R n * (∑ k : Fin n, locHeisX R n k i * locHeisY R n k j)) +
    (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0)

/-- Right quadratic oscillator generator `B^R_{ij} = -C⁻¹ ∑_k X_{ki} X_{kj}` in
`LocalizedHeisUEA R n`. -/
def spRightOscB (i j : Fin n) : LocalizedHeisUEA R n :=
  -(heisCInv R n * (∑ k : Fin n, locHeisX R n k i * locHeisX R n k j))

/-- Right quadratic oscillator generator `C^R_{ij} = C⁻¹ ∑_k Y_{ki} Y_{kj}` in
`LocalizedHeisUEA R n`. -/
def spRightOscC (i j : Fin n) : LocalizedHeisUEA R n :=
  heisCInv R n * (∑ k : Fin n, locHeisY R n k i * locHeisY R n k j)

theorem spRightOscA_def [Invertible (2 : R)] (i j : Fin n) :
    spRightOscA R n i j =
      -(heisCInv R n * (∑ k : Fin n, locHeisX R n k i * locHeisY R n k j)) +
        (if i = j then ((n : R) * ⅟(2 : R)) • (1 : LocalizedHeisUEA R n) else 0) := by rfl

theorem spRightOscB_def (i j : Fin n) :
    spRightOscB R n i j =
      -(heisCInv R n * (∑ k : Fin n, locHeisX R n k i * locHeisX R n k j)) := by rfl

theorem spRightOscC_def (i j : Fin n) :
    spRightOscC R n i j =
      heisCInv R n * (∑ k : Fin n, locHeisY R n k i * locHeisY R n k j) := by rfl

theorem spRightOscB_symm (i j : Fin n) : spRightOscB R n j i = spRightOscB R n i j := by
  simp only [spRightOscB_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_X_X R n k j k i

theorem spRightOscC_symm (i j : Fin n) : spRightOscC R n j i = spRightOscC R n i j := by
  simp only [spRightOscC_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_Y_Y R n k j k i

/-- Right symplectic oscillator Lie algebra homomorphism
`𝔰𝔭_{2n}(R) →ₗ⁅R⁆ LocalizedHeisUEA R n`, obtained by conjugating `spLeftOscillatorLieHom` by
`spNegTranspose` and `locHeisTransposeEquiv`. -/
noncomputable def spRightOscillatorLieHom [Invertible (2 : R)] :
    LieAlgebra.Symplectic.sp (Fin n) R →ₗ⁅R⁆ LocalizedHeisUEA R n :=
  ((locHeisTransposeEquiv R n).toAlgHom : LocalizedHeisUEA R n →ₗ⁅R⁆ LocalizedHeisUEA R n).comp
    ((spLeftOscillatorLieHom R n).comp (spNegTranspose R n))

@[simp]
theorem spRightOscillatorLieHom_spA [Invertible (2 : R)] (i j : Fin n) :
    spRightOscillatorLieHom R n (spA i j) = spRightOscA R n i j := by
  change locHeisTransposeEquiv R n (spLeftOscillatorLieHom R n (spNegTranspose R n (spA i j))) = _
  rw [spNegTranspose_spA, map_neg, spLeftOscillatorLieHom_spA, spLeftOscA_def, map_neg, map_sub,
    map_mul, map_sum, locHeisTransposeEquiv_heisCInv]
  simp only [map_mul, locHeisTransposeEquiv_locHeisX, locHeisTransposeEquiv_locHeisY]
  rw [spRightOscA_def]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, map_smul, map_one]
    abel
  · simp [hij, Ne.symm hij]

@[simp]
theorem spRightOscillatorLieHom_spB [Invertible (2 : R)] (i j : Fin n) :
    spRightOscillatorLieHom R n (spB i j) = spRightOscB R n i j := by
  change locHeisTransposeEquiv R n (spLeftOscillatorLieHom R n (spNegTranspose R n (spB i j))) = _
  rw [spNegTranspose_spB, map_neg, spLeftOscillatorLieHom_spC, spLeftOscC_def, map_neg, map_mul,
    map_sum, locHeisTransposeEquiv_heisCInv]
  simp only [map_mul, locHeisTransposeEquiv_locHeisX, spRightOscB_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_X_X R n k j k i

@[simp]
theorem spRightOscillatorLieHom_spC [Invertible (2 : R)] (i j : Fin n) :
    spRightOscillatorLieHom R n (spC i j) = spRightOscC R n i j := by
  change locHeisTransposeEquiv R n (spLeftOscillatorLieHom R n (spNegTranspose R n (spC i j))) = _
  rw [spNegTranspose_spC, map_neg, spLeftOscillatorLieHom_spB, spLeftOscB_def, neg_neg, map_mul,
    map_sum, locHeisTransposeEquiv_heisCInv]
  simp only [map_mul, locHeisTransposeEquiv_locHeisY, spRightOscC_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ locHeis_comm_Y_Y R n k j k i

/-- The right symplectic oscillator realization implements `spRightDerivation` inside
`LocalizedHeisUEA R n`. -/
theorem spRightOscillatorLieHom_bracket_iota [Invertible (2 : R)]
    (M : LieAlgebra.Symplectic.sp (Fin n) R) (u : MatrixHeisenberg R n) :
    ⁅spRightOscillatorLieHom R n M, localizedUEAIota R (heisCentralPowers R n) u⁆ =
      localizedUEAIota R (heisCentralPowers R n) (spRightDerivation R n M u) := by
  have hT_iota : ∀ w : MatrixHeisenberg R n,
      locHeisTransposeEquiv R n (localizedUEAIota R (heisCentralPowers R n) w) =
        localizedUEAIota R (heisCentralPowers R n) (heisTransposeLieEquiv R n w) :=
    locHeisTransposeHom_iota R n
  have hu : localizedUEAIota R (heisCentralPowers R n) u =
      locHeisTransposeEquiv R n
        (localizedUEAIota R (heisCentralPowers R n) (heisTransposeLieEquiv R n u)) := by
    rw [hT_iota]
    exact congrArg (localizedUEAIota R (heisCentralPowers R n))
      ((heisTransposeLieEquiv R n).left_inv u).symm
  conv_lhs => rw [hu]
  change ⁅locHeisTransposeEquiv R n (spLeftOscillatorLieHom R n (spNegTranspose R n M)),
    locHeisTransposeEquiv R n
      (localizedUEAIota R (heisCentralPowers R n) (heisTransposeLieEquiv R n u))⁆ = _
  have hmap_lie : ∀ a b : LocalizedHeisUEA R n,
      ⁅locHeisTransposeEquiv R n a, locHeisTransposeEquiv R n b⁆ =
        locHeisTransposeEquiv R n ⁅a, b⁆ := fun a b ↦ by
    simp [LieRing.of_associative_ring_bracket, map_sub, map_mul]
  rw [hmap_lie, spLeftOscillatorLieHom_bracket_iota, hT_iota, spRightDerivation_eq_conj]

end RightSymplecticOscillator

end SymplecticOscillatorIdentities

end Papers.arxiv_2412_11604
