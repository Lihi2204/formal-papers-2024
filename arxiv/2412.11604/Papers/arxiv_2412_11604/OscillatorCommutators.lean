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

public import Papers.arxiv_2412_11604.HeisenbergExtension

/-!
# Quadratic Oscillator Commutator Identities for `𝔥𝔤𝔩_{ℓ+1}`

This file proves the quadratic oscillator commutator identities in associative rings and in
`LocalizedHglUEA R n = U(𝔥𝔤𝔩_n)[C⁻¹]` used to establish **Lemma 4.1 (`\label{LEM}`, `main.tex`
L1023–1081)** of Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`):

- `hglOscillatorELHat`, `hglOscillatorERHat`: the oscillator-shifted generators
  `ê^L_{ij} = e^L_{ij} - C⁻¹ ∑_k X_{jk} Y_{ik}` and
  `ê^R_{ij} = e^R_{ij} + C⁻¹ ∑_k X_{ki} Y_{kj}` (`main.tex` eqs. `(1063)`, `(1066)`).
- `osc_comm_sum_{X,Y}_{left,right}`, `osc_comm_{L_L,R_R,L_R}`: universal associative-ring
  commutator identities for quadratic Heisenberg bilinears.
- `hglOscillator{EL,ER}Hat_comm_{X,Y,ELHat,ERHat}`: vanishing brackets with `X_{kl}, Y_{kl}`
  and closure onto `𝔤𝔩_n ⊕ 𝔤𝔩_n` (`main.tex` eqs. `(1054)`–`(1060)`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`), Section 4
(`\label{LEM}`, L1051–1067).
-/

public section

namespace Papers.arxiv_2412_11604

open Matrix OreLocalization

section OscillatorCommutators

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) (n : ℕ) [CommRing R]

/-- Oscillator-shifted left generator
`ê^L_{ij} = e^L_{ij} - C⁻¹ ∑_k X_{jk} Y_{ik} ∈ U(𝔥𝔤𝔩_n)[C⁻¹]` (`main.tex` eq. `(1063)`). -/
def hglOscillatorELHat (i j : Fin n) : LocalizedHglUEA R n :=
  locHglEL R n i j - hglCInv R n * ∑ k : Fin n, locHglX R n j k * locHglY R n i k

/-- Oscillator-shifted right generator
`ê^R_{ij} = e^R_{ij} + C⁻¹ ∑_k X_{ki} Y_{kj} ∈ U(𝔥𝔤𝔩_n)[C⁻¹]` (`main.tex` eq. `(1066)`). -/
def hglOscillatorERHat (i j : Fin n) : LocalizedHglUEA R n :=
  locHglER R n i j + hglCInv R n * ∑ k : Fin n, locHglX R n k i * locHglY R n k j

theorem hglOscillatorELHat_def (i j : Fin n) :
    hglOscillatorELHat R n i j =
      locHglEL R n i j - hglCInv R n * ∑ k : Fin n, locHglX R n j k * locHglY R n i k := by rfl

theorem hglOscillatorERHat_def (i j : Fin n) :
    hglOscillatorERHat R n i j =
      locHglER R n i j + hglCInv R n * ∑ k : Fin n, locHglX R n k i * locHglY R n k j := by rfl

/-! ### 1. Universal associative-ring oscillator identities -/

section OscillatorIdentities

variable {R n}
variable {T : Type*} [Ring T]
variable {x y : Fin n → Fin n → T} {c d : T}

theorem osc_comm_sum_X_left
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * x k l - x k l * (d * ∑ m : Fin n, x j m * y i m) =
      if i = k then -x j l else 0 := by
  have hdx : x k l * (d * ∑ m : Fin n, x j m * y i m) =
      d * (x k l * ∑ m : Fin n, x j m * y i m) := by
    rw [← mul_assoc, ← (hd (x k l)).eq, mul_assoc]
  rw [mul_assoc, hdx, ← mul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      x j m * y i m * x k l - x k l * (x j m * y i m) =
        -(x j m * (if k = i ∧ l = m then c else 0)) := by
    intro m
    have hcomm := hxy k l i m
    have hyx : y i m * x k l - x k l * y i m = -(if k = i ∧ l = m then c else 0) := by
      rw [← hcomm]; abel
    calc
      x j m * y i m * x k l - x k l * (x j m * y i m)
          = x j m * (y i m * x k l) - x j m * (x k l * y i m) := by
              rw [mul_assoc, ← mul_assoc (x k l), hxx k l j m, mul_assoc]
      _ = x j m * (y i m * x k l - x k l * y i m) := (mul_sub _ _ _).symm
      _ = -(x j m * (if k = i ∧ l = m then c else 0)) := by rw [hyx, mul_neg]
  simp_rw [hterm, Finset.sum_neg_distrib, mul_neg]
  by_cases hik : i = k
  · subst hik
    simp only [true_and, ite_true]
    have hsum : (∑ m : Fin n, x j m * if l = m then c else 0) = x j l * c := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [Ne.symm hml]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hsum, ← (hc (x j l)).eq, ← mul_assoc, hdc, one_mul]
  · simp [hik, Ne.symm hik]

theorem osc_comm_sum_Y_left
    (hdc : d * c = 1) (hd : ∀ t : T, Commute d t)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * y k l - y k l * (d * ∑ m : Fin n, x j m * y i m) =
      if j = k then y i l else 0 := by
  have hdy : y k l * (d * ∑ m : Fin n, x j m * y i m) =
      d * (y k l * ∑ m : Fin n, x j m * y i m) := by
    rw [← mul_assoc, ← (hd (y k l)).eq, mul_assoc]
  rw [mul_assoc, hdy, ← mul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      x j m * y i m * y k l - y k l * (x j m * y i m) =
        (if j = k ∧ m = l then c else 0) * y i m := by
    intro m
    calc
      x j m * y i m * y k l - y k l * (x j m * y i m)
          = x j m * y k l * y i m - y k l * x j m * y i m := by
              rw [mul_assoc (x j m), hyy i m k l, ← mul_assoc, ← mul_assoc]
      _ = (x j m * y k l - y k l * x j m) * y i m := (sub_mul _ _ _).symm
      _ = (if j = k ∧ m = l then c else 0) * y i m := by rw [hxy]
  simp_rw [hterm]
  by_cases hjk : j = k
  · subst hjk
    simp only [true_and, ite_true]
    have hsum : (∑ m : Fin n, (if m = l then c else 0) * y i m) = c * y i l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [hml]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hsum, ← mul_assoc, hdc, one_mul]
  · simp [hjk]

theorem osc_comm_sum_X_right
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, x m i * y m j)) * x k l - x k l * (-(d * ∑ m : Fin n, x m i * y m j)) =
      if j = l then x k i else 0 := by
  have hdx : (-(d * ∑ m : Fin n, x m i * y m j)) * x k l -
        x k l * (-(d * ∑ m : Fin n, x m i * y m j)) =
      d * (x k l * ∑ m : Fin n, x m i * y m j - (∑ m : Fin n, x m i * y m j) * x k l) := by
    calc
      (-(d * ∑ m : Fin n, x m i * y m j)) * x k l -
          x k l * (-(d * ∑ m : Fin n, x m i * y m j))
          = x k l * (d * ∑ m : Fin n, x m i * y m j) -
            (d * ∑ m : Fin n, x m i * y m j) * x k l := by
              rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      _ = d * (x k l * ∑ m : Fin n, x m i * y m j) -
            d * ((∑ m : Fin n, x m i * y m j) * x k l) := by
              rw [← mul_assoc (x k l), ← (hd (x k l)).eq, mul_assoc, mul_assoc]
      _ = d * (x k l * ∑ m : Fin n, x m i * y m j - (∑ m : Fin n, x m i * y m j) * x k l) :=
            (mul_sub _ _ _).symm
  rw [hdx, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      x k l * (x m i * y m j) - x m i * y m j * x k l =
        x m i * (if k = m ∧ l = j then c else 0) := by
    intro m
    calc
      x k l * (x m i * y m j) - x m i * y m j * x k l
          = x m i * (x k l * y m j) - x m i * (y m j * x k l) := by
              rw [← mul_assoc (x k l), hxx k l m i, mul_assoc, mul_assoc]
      _ = x m i * (x k l * y m j - y m j * x k l) := (mul_sub _ _ _).symm
      _ = x m i * (if k = m ∧ l = j then c else 0) := by rw [hxy]
  simp_rw [hterm]
  by_cases hjl : j = l
  · subst hjl
    simp only [and_true, ite_true]
    have hsum : (∑ m : Fin n, x m i * if k = m then c else 0) = x k i * c := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum, ← (hc (x k i)).eq, ← mul_assoc, hdc, one_mul]
  · simp [hjl, Ne.symm hjl]

theorem osc_comm_sum_Y_right
    (hdc : d * c = 1) (hd : ∀ t : T, Commute d t)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, x m i * y m j)) * y k l - y k l * (-(d * ∑ m : Fin n, x m i * y m j)) =
      if i = l then -y k j else 0 := by
  have hdy : (-(d * ∑ m : Fin n, x m i * y m j)) * y k l -
        y k l * (-(d * ∑ m : Fin n, x m i * y m j)) =
      d * (y k l * ∑ m : Fin n, x m i * y m j - (∑ m : Fin n, x m i * y m j) * y k l) := by
    calc
      (-(d * ∑ m : Fin n, x m i * y m j)) * y k l -
          y k l * (-(d * ∑ m : Fin n, x m i * y m j))
          = y k l * (d * ∑ m : Fin n, x m i * y m j) -
            (d * ∑ m : Fin n, x m i * y m j) * y k l := by
              rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      _ = d * (y k l * ∑ m : Fin n, x m i * y m j) -
            d * ((∑ m : Fin n, x m i * y m j) * y k l) := by
              rw [← mul_assoc (y k l), ← (hd (y k l)).eq, mul_assoc, mul_assoc]
      _ = d * (y k l * ∑ m : Fin n, x m i * y m j - (∑ m : Fin n, x m i * y m j) * y k l) :=
            (mul_sub _ _ _).symm
  rw [hdy, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin n,
      y k l * (x m i * y m j) - x m i * y m j * y k l =
        -((if m = k ∧ i = l then c else 0) * y m j) := by
    intro m
    have hcomm := hxy m i k l
    have hyx : y k l * x m i - x m i * y k l = -(if m = k ∧ i = l then c else 0) := by
      rw [← hcomm]; abel
    calc
      y k l * (x m i * y m j) - x m i * y m j * y k l
          = y k l * x m i * y m j - x m i * y k l * y m j := by
              rw [← mul_assoc (y k l), mul_assoc (x m i), hyy m j k l, ← mul_assoc]
      _ = (y k l * x m i - x m i * y k l) * y m j := (sub_mul _ _ _).symm
      _ = -((if m = k ∧ i = l then c else 0) * y m j) := by rw [hyx, neg_mul]
  simp_rw [hterm, Finset.sum_neg_distrib, mul_neg]
  by_cases hil : i = l
  · subst hil
    simp only [and_true, ite_true]
    have hsum : (∑ m : Fin n, (if m = k then c else 0) * y m j) = c * y k j := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [hmk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum, ← mul_assoc, hdc, one_mul]
  · simp [hil]

private lemma ring_comm_mul (a u v : T) :
    a * (u * v) - (u * v) * a = (a * u - u * a) * v + u * (a * v - v * a) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

private lemma ring_comm_finset_sum (a : T) (f : Fin n → T) :
    a * (∑ m : Fin n, f m) - (∑ m : Fin n, f m) * a =
      ∑ m : Fin n, (a * f m - f m * a) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem osc_comm_L_L
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * (d * ∑ p : Fin n, x l p * y k p) -
      (d * ∑ p : Fin n, x l p * y k p) * (d * ∑ m : Fin n, x j m * y i m) =
        (if j = k then d * ∑ m : Fin n, x l m * y i m else 0) -
          (if l = i then d * ∑ m : Fin n, x j m * y k m else 0) := by
  set Lij := d * ∑ m : Fin n, x j m * y i m
  set Skl := ∑ p : Fin n, x l p * y k p
  have hd_comm : Lij * (d * Skl) - (d * Skl) * Lij = d * (Lij * Skl - Skl * Lij) := by
    calc
      Lij * (d * Skl) - (d * Skl) * Lij
          = d * (Lij * Skl) - d * (Skl * Lij) := by
            rw [← mul_assoc Lij d Skl, ← (hd Lij).eq, mul_assoc d Lij Skl, mul_assoc d Skl Lij]
      _ = d * (Lij * Skl - Skl * Lij) := (mul_sub _ _ _).symm
  change Lij * (d * Skl) - (d * Skl) * Lij = _
  rw [hd_comm, ring_comm_finset_sum]
  have hterm : ∀ p : Fin n,
      Lij * (x l p * y k p) - (x l p * y k p) * Lij =
        (if j = k then x l p * y i p else 0) - (if l = i then x j p * y k p else 0) := by
    intro p
    rw [ring_comm_mul, osc_comm_sum_X_left hdc hc hd hxx hxy i j l p,
      osc_comm_sum_Y_left hdc hd hyy hxy i j k p]
    by_cases h1 : i = l <;> by_cases h2 : j = k
    · subst h1; subst h2; simp [neg_mul, add_comm, sub_eq_add_neg]
    · subst h1; simp [h2, neg_mul]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
  have h1 : d * (∑ p : Fin n, if j = k then x l p * y i p else 0) =
      if j = k then d * ∑ m : Fin n, x l m * y i m else 0 := by
    by_cases h : j = k <;> simp [h]
  have h2 : d * (∑ p : Fin n, if l = i then x j p * y k p else 0) =
      if l = i then d * ∑ m : Fin n, x j m * y k m else 0 := by
    by_cases h : l = i <;> simp [h]
  rw [h1, h2]

theorem osc_comm_R_R
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (-(d * ∑ m : Fin n, x m i * y m j)) * (-(d * ∑ p : Fin n, x p k * y p l)) -
      (-(d * ∑ p : Fin n, x p k * y p l)) * (-(d * ∑ m : Fin n, x m i * y m j)) =
        (if j = k then -(d * ∑ m : Fin n, x m i * y m l) else 0) -
          (if l = i then -(d * ∑ m : Fin n, x m k * y m j) else 0) := by
  set Rij := -(d * ∑ m : Fin n, x m i * y m j)
  set Skl := ∑ p : Fin n, x p k * y p l
  have hd_comm : Rij * (-(d * Skl)) - (-(d * Skl)) * Rij =
      -(d * (Rij * Skl - Skl * Rij)) := by
    calc
      Rij * (-(d * Skl)) - (-(d * Skl)) * Rij
          = -(Rij * (d * Skl)) + (d * Skl) * Rij := by
            rw [mul_neg, neg_mul (d * Skl) Rij, sub_neg_eq_add]
      _ = -(d * (Rij * Skl)) + d * (Skl * Rij) := by
          rw [← mul_assoc Rij d Skl, ← (hd Rij).eq, mul_assoc d Rij Skl, mul_assoc d Skl Rij]
      _ = -(d * (Rij * Skl - Skl * Rij)) := by rw [mul_sub]; abel
  change Rij * (-(d * Skl)) - (-(d * Skl)) * Rij = _
  rw [hd_comm, ring_comm_finset_sum]
  have hterm : ∀ p : Fin n,
      Rij * (x p k * y p l) - (x p k * y p l) * Rij =
        (if j = k then x p i * y p l else 0) - (if l = i then x p k * y p j else 0) := by
    intro p
    rw [ring_comm_mul, osc_comm_sum_X_right hdc hc hd hxx hxy i j p k,
      osc_comm_sum_Y_right hdc hd hyy hxy i j p l]
    by_cases h1 : i = l <;> by_cases h2 : j = k
    · subst h1; subst h2; simp [mul_neg, sub_eq_add_neg]
    · subst h1; simp [h2, mul_neg]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, mul_sub, neg_sub]
  have h1 : d * (∑ p : Fin n, if j = k then x p i * y p l else 0) =
      if j = k then d * ∑ m : Fin n, x m i * y m l else 0 := by
    by_cases h : j = k <;> simp [h]
  have h2 : d * (∑ p : Fin n, if l = i then x p k * y p j else 0) =
      if l = i then d * ∑ m : Fin n, x m k * y m j else 0 := by
    by_cases h : l = i <;> simp [h]
  rw [h1, h2]
  by_cases hjk : j = k <;> by_cases hli : l = i <;> simp [hjk, hli]
  abel

theorem osc_comm_L_R
    (hdc : d * c = 1) (hc : ∀ t : T, Commute c t) (hd : ∀ t : T, Commute d t)
    (hxx : ∀ i j k l, x i j * x k l = x k l * x i j)
    (hyy : ∀ i j k l, y i j * y k l = y k l * y i j)
    (hxy : ∀ i j k l, x i j * y k l - y k l * x i j = if i = k ∧ j = l then c else 0)
    (i j k l : Fin n) :
    (d * ∑ m : Fin n, x j m * y i m) * (-(d * ∑ p : Fin n, x p k * y p l)) -
      (-(d * ∑ p : Fin n, x p k * y p l)) * (d * ∑ m : Fin n, x j m * y i m) = 0 := by
  set Lij := d * ∑ m : Fin n, x j m * y i m
  set Skl := ∑ p : Fin n, x p k * y p l
  have hd_comm : Lij * (-(d * Skl)) - (-(d * Skl)) * Lij =
      -(d * (Lij * Skl - Skl * Lij)) := by
    calc
      Lij * (-(d * Skl)) - (-(d * Skl)) * Lij
          = -(Lij * (d * Skl)) + (d * Skl) * Lij := by
            rw [mul_neg, neg_mul (d * Skl) Lij, sub_neg_eq_add]
      _ = -(d * (Lij * Skl)) + d * (Skl * Lij) := by
          rw [← mul_assoc Lij d Skl, ← (hd Lij).eq, mul_assoc d Lij Skl, mul_assoc d Skl Lij]
      _ = -(d * (Lij * Skl - Skl * Lij)) := by rw [mul_sub]; abel
  change Lij * (-(d * Skl)) - (-(d * Skl)) * Lij = 0
  rw [hd_comm, ring_comm_finset_sum]
  have hterm : ∀ p : Fin n,
      Lij * (x p k * y p l) - (x p k * y p l) * Lij =
        (if j = p then x p k * y i l else 0) - (if i = p then x j k * y p l else 0) := by
    intro p
    rw [ring_comm_mul, osc_comm_sum_X_left hdc hc hd hxx hxy i j p k,
      osc_comm_sum_Y_left hdc hd hyy hxy i j p l]
    by_cases h1 : i = p <;> by_cases h2 : j = p
    · subst h1; subst h2; simp [neg_mul, add_comm]
    · subst h1; simp [h2, neg_mul]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 : (∑ p : Fin n, if j = p then x p k * y i l else 0) = x j k * y i l := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro p _ hpj; simp [Ne.symm hpj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum2 : (∑ p : Fin n, if i = p then x j k * y p l else 0) = x j k * y i l := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro p _ hpi; simp [Ne.symm hpi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum1, hsum2, sub_self, mul_zero, neg_zero]

end OscillatorIdentities

/-! ### 2. Commutation relations of `ê^L_{ij}, ê^R_{ij}, X_{kl}, Y_{kl}` -/

theorem locHeis_comm_X_X (i j k l : Fin n) :
    locHeisX R n i j * locHeisX R n k l = locHeisX R n k l * locHeisX R n i j := by
  apply sub_eq_zero.mp
  rw [locHeisX_def, locHeisX_def, localizedUEAIota_comm, heis_lie_X_X, map_zero]

theorem locHeis_comm_Y_Y (i j k l : Fin n) :
    locHeisY R n i j * locHeisY R n k l = locHeisY R n k l * locHeisY R n i j := by
  apply sub_eq_zero.mp
  rw [locHeisY_def, locHeisY_def, localizedUEAIota_comm, heis_lie_Y_Y, map_zero]

theorem locHeis_comm_X_Y (i j k l : Fin n) :
    locHeisX R n i j * locHeisY R n k l - locHeisY R n k l * locHeisX R n i j =
      if i = k ∧ j = l then locHeisC R n else 0 := by
  rw [locHeisX_def, locHeisY_def, locHeisC_def, localizedUEAIota_comm, heis_lie_X_Y, map_smul]
  split_ifs <;> simp

theorem locHgl_comm_X_X (i j k l : Fin n) :
    locHglX R n i j * locHglX R n k l = locHglX R n k l * locHglX R n i j := by
  apply sub_eq_zero.mp
  rw [locHglX_def, locHglX_def, localizedUEAIota_comm, hgl_lie_X_X, map_zero]

theorem locHgl_comm_Y_Y (i j k l : Fin n) :
    locHglY R n i j * locHglY R n k l = locHglY R n k l * locHglY R n i j := by
  apply sub_eq_zero.mp
  rw [locHglY_def, locHglY_def, localizedUEAIota_comm, hgl_lie_Y_Y, map_zero]

theorem locHgl_comm_X_Y (i j k l : Fin n) :
    locHglX R n i j * locHglY R n k l - locHglY R n k l * locHglX R n i j =
      if i = k ∧ j = l then locHglC R n else 0 := by
  rw [locHglX_def, locHglY_def, locHglC_def, localizedUEAIota_comm, hgl_lie_X_Y, map_smul]
  split_ifs <;> simp

/-- `[ê^L_{ij}, X_{kl}] = 0` in `LocalizedHglUEA R n` (`main.tex` eq. `(1058)`). -/
theorem hglOscillatorELHat_comm_X (i j k l : Fin n) :
    hglOscillatorELHat R n i j * locHglX R n k l -
      locHglX R n k l * hglOscillatorELHat R n i j = 0 := by
  rw [hglOscillatorELHat_def]
  have hEL : locHglEL R n i j * locHglX R n k l - locHglX R n k l * locHglEL R n i j =
      if i = k then -locHglX R n j l else 0 := by
    rw [locHglEL_def, locHglX_def, locHglX_def, localizedUEAIota_comm, hgl_lie_EL_X, map_smul]
    by_cases hik : i = k <;> simp [hik]
  have hosc := osc_comm_sum_X_left (hglCInv_mul_locHglC R n) (locHglC_commute R n)
    (hglCInv_commute R n) (locHgl_comm_X_X R n) (locHgl_comm_X_Y R n) i j k l
  calc
    (locHglEL R n i j - hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m) *
        locHglX R n k l -
      locHglX R n k l *
        (locHglEL R n i j - hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m)
        = (locHglEL R n i j * locHglX R n k l - locHglX R n k l * locHglEL R n i j) -
            ((hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m) * locHglX R n k l -
              locHglX R n k l *
                (hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m)) := by
            simp only [sub_mul, mul_sub]; abel
    _ = 0 := by rw [hEL, hosc, sub_self]

/-- `[ê^L_{ij}, Y_{kl}] = 0` in `LocalizedHglUEA R n` (`main.tex` eq. `(1059)`). -/
theorem hglOscillatorELHat_comm_Y (i j k l : Fin n) :
    hglOscillatorELHat R n i j * locHglY R n k l -
      locHglY R n k l * hglOscillatorELHat R n i j = 0 := by
  rw [hglOscillatorELHat_def]
  have hEL : locHglEL R n i j * locHglY R n k l - locHglY R n k l * locHglEL R n i j =
      if j = k then locHglY R n i l else 0 := by
    rw [locHglEL_def, locHglY_def, locHglY_def, localizedUEAIota_comm, hgl_lie_EL_Y, map_smul]
    by_cases hjk : j = k <;> simp [hjk]
  have hosc := osc_comm_sum_Y_left (hglCInv_mul_locHglC R n)
    (hglCInv_commute R n) (locHgl_comm_Y_Y R n) (locHgl_comm_X_Y R n) i j k l
  calc
    (locHglEL R n i j - hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m) *
        locHglY R n k l -
      locHglY R n k l *
        (locHglEL R n i j - hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m)
        = (locHglEL R n i j * locHglY R n k l - locHglY R n k l * locHglEL R n i j) -
            ((hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m) * locHglY R n k l -
              locHglY R n k l *
                (hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m)) := by
            simp only [sub_mul, mul_sub]; abel
    _ = 0 := by rw [hEL, hosc, sub_self]

/-- `[ê^R_{ij}, X_{kl}] = 0` in `LocalizedHglUEA R n` (`main.tex` eq. `(1058)`). -/
theorem hglOscillatorERHat_comm_X (i j k l : Fin n) :
    hglOscillatorERHat R n i j * locHglX R n k l -
      locHglX R n k l * hglOscillatorERHat R n i j = 0 := by
  rw [hglOscillatorERHat_def]
  have hER : locHglER R n i j * locHglX R n k l - locHglX R n k l * locHglER R n i j =
      if j = l then locHglX R n k i else 0 := by
    rw [locHglER_def, locHglX_def, locHglX_def, localizedUEAIota_comm, hgl_lie_ER_X, map_smul]
    by_cases hjl : j = l <;> simp [hjl]
  have hosc := osc_comm_sum_X_right (hglCInv_mul_locHglC R n) (locHglC_commute R n)
    (hglCInv_commute R n) (locHgl_comm_X_X R n) (locHgl_comm_X_Y R n) i j k l
  calc
    (locHglER R n i j + hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j) *
        locHglX R n k l -
      locHglX R n k l *
        (locHglER R n i j + hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j)
        = (locHglER R n i j * locHglX R n k l - locHglX R n k l * locHglER R n i j) -
            ((-(hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j)) * locHglX R n k l -
              locHglX R n k l *
                (-(hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j))) := by
            simp only [add_mul, mul_add, neg_mul, mul_neg]; abel
    _ = 0 := by rw [hER, hosc, sub_self]

/-- `[ê^R_{ij}, Y_{kl}] = 0` in `LocalizedHglUEA R n` (`main.tex` eq. `(1059)`). -/
theorem hglOscillatorERHat_comm_Y (i j k l : Fin n) :
    hglOscillatorERHat R n i j * locHglY R n k l -
      locHglY R n k l * hglOscillatorERHat R n i j = 0 := by
  rw [hglOscillatorERHat_def]
  have hER : locHglER R n i j * locHglY R n k l - locHglY R n k l * locHglER R n i j =
      if i = l then -locHglY R n k j else 0 := by
    rw [locHglER_def, locHglY_def, locHglY_def, localizedUEAIota_comm, hgl_lie_ER_Y, map_smul]
    by_cases hil : i = l <;> simp [hil]
  have hosc := osc_comm_sum_Y_right (hglCInv_mul_locHglC R n)
    (hglCInv_commute R n) (locHgl_comm_Y_Y R n) (locHgl_comm_X_Y R n) i j k l
  calc
    (locHglER R n i j + hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j) *
        locHglY R n k l -
      locHglY R n k l *
        (locHglER R n i j + hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j)
        = (locHglER R n i j * locHglY R n k l - locHglY R n k l * locHglER R n i j) -
            ((-(hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j)) * locHglY R n k l -
              locHglY R n k l *
                (-(hglCInv R n * ∑ m : Fin n, locHglX R n m i * locHglY R n m j))) := by
            simp only [add_mul, mul_add, neg_mul, mul_neg]; abel
    _ = 0 := by rw [hER, hosc, sub_self]

private lemma comm_with_heis_quadratic {z : LocalizedHglUEA R n}
    (hx : ∀ a b, z * locHglX R n a b - locHglX R n a b * z = 0)
    (hy : ∀ a b, z * locHglY R n a b - locHglY R n a b * z = 0)
    (f : Fin n → Fin n × Fin n) (g : Fin n → Fin n × Fin n) :
    z * (hglCInv R n * ∑ m : Fin n,
          locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) =
      (hglCInv R n * ∑ m : Fin n,
          locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) * z := by
  apply sub_eq_zero.mp
  have hd : z * (hglCInv R n * ∑ m : Fin n,
        locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) -
      (hglCInv R n * ∑ m : Fin n,
        locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) * z =
      hglCInv R n *
        (z * (∑ m : Fin n, locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) -
          (∑ m : Fin n, locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) * z) := by
    rw [← mul_assoc z, ← (hglCInv_commute R n z).eq, mul_assoc, mul_assoc, ← mul_sub]
  rw [hd, ring_comm_finset_sum]
  have hm : ∀ m : Fin n,
      z * (locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) -
        (locHglX R n (f m).1 (f m).2 * locHglY R n (g m).1 (g m).2) * z = 0 := by
    intro m
    rw [ring_comm_mul, hx, hy, zero_mul, mul_zero, add_zero]
  simp [hm]

/-- `[ê^L_{ij}, ê^L_{kl}] = δ_{jk} ê^L_{il} - δ_{il} ê^L_{kj}` (`main.tex` eq. `(1054)`). -/
theorem hglOscillatorELHat_comm_ELHat (i j k l : Fin n) :
    hglOscillatorELHat R n i j * hglOscillatorELHat R n k l -
      hglOscillatorELHat R n k l * hglOscillatorELHat R n i j =
        (if j = k then (1 : R) else 0) • hglOscillatorELHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorELHat R n k j := by
  set Q := fun a b : Fin n ↦ hglCInv R n * ∑ m : Fin n, locHglX R n b m * locHglY R n a m
  have hhat_Q : ∀ a b c d : Fin n,
      hglOscillatorELHat R n a b * Q c d = Q c d * hglOscillatorELHat R n a b := fun a b c d ↦
    comm_with_heis_quadratic R n (hglOscillatorELHat_comm_X R n a b)
      (hglOscillatorELHat_comm_Y R n a b) (fun m ↦ (d, m)) (fun m ↦ (c, m))
  have hEL_EL : locHglEL R n i j * locHglEL R n k l - locHglEL R n k l * locHglEL R n i j =
      (if j = k then locHglEL R n i l else 0) - (if l = i then locHglEL R n k j else 0) := by
    rw [locHglEL_def, locHglEL_def, locHglEL_def, locHglEL_def, localizedUEAIota_comm,
      hgl_lie_EL_EL, map_sub, map_smul, map_smul]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  have hQ_Q : Q i j * Q k l - Q k l * Q i j =
      (if j = k then Q i l else 0) - (if l = i then Q k j else 0) :=
    osc_comm_L_L (hglCInv_mul_locHglC R n) (locHglC_commute R n) (hglCInv_commute R n)
      (locHgl_comm_X_X R n) (locHgl_comm_Y_Y R n) (locHgl_comm_X_Y R n) i j k l
  have hQ_EL : Q i j * locHglEL R n k l - locHglEL R n k l * Q i j =
      Q i j * Q k l - Q k l * Q i j := by
    have hc := sub_eq_zero.mpr (hhat_Q k l i j)
    change (locHglEL R n k l - Q k l) * Q i j - Q i j * (locHglEL R n k l - Q k l) = 0 at hc
    simp only [sub_mul, mul_sub] at hc
    have hneg : -(locHglEL R n k l * Q i j - Q k l * Q i j -
        (Q i j * locHglEL R n k l - Q i j * Q k l)) = 0 := by rw [hc, neg_zero]
    exact sub_eq_zero.mp (by rw [← hneg]; abel)
  calc
    hglOscillatorELHat R n i j * hglOscillatorELHat R n k l -
        hglOscillatorELHat R n k l * hglOscillatorELHat R n i j
        = hglOscillatorELHat R n i j * locHglEL R n k l -
            locHglEL R n k l * hglOscillatorELHat R n i j := by
          change hglOscillatorELHat R n i j * (locHglEL R n k l - Q k l) -
            (locHglEL R n k l - Q k l) * hglOscillatorELHat R n i j = _
          rw [mul_sub, sub_mul, hhat_Q i j k l]; abel
    _ = (locHglEL R n i j * locHglEL R n k l - locHglEL R n k l * locHglEL R n i j) -
          (Q i j * locHglEL R n k l - locHglEL R n k l * Q i j) := by
          change (locHglEL R n i j - Q i j) * locHglEL R n k l -
            locHglEL R n k l * (locHglEL R n i j - Q i j) = _
          simp only [sub_mul, mul_sub]; abel
    _ = (if j = k then (1 : R) else 0) • hglOscillatorELHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorELHat R n k j := by
          rw [hEL_EL, hQ_EL, hQ_Q]
          change ((if j = k then locHglEL R n i l else 0) -
              (if l = i then locHglEL R n k j else 0)) -
            ((if j = k then Q i l else 0) - (if l = i then Q k j else 0)) =
            (if j = k then (1 : R) else 0) • (locHglEL R n i l - Q i l) -
              (if l = i then (1 : R) else 0) • (locHglEL R n k j - Q k j)
          by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2] <;> abel

/-- `[ê^R_{ij}, ê^R_{kl}] = δ_{jk} ê^R_{il} - δ_{il} ê^R_{kj}` (`main.tex` eq. `(1054)`). -/
theorem hglOscillatorERHat_comm_ERHat (i j k l : Fin n) :
    hglOscillatorERHat R n i j * hglOscillatorERHat R n k l -
      hglOscillatorERHat R n k l * hglOscillatorERHat R n i j =
        (if j = k then (1 : R) else 0) • hglOscillatorERHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorERHat R n k j := by
  set P := fun a b : Fin n ↦ -(hglCInv R n * ∑ m : Fin n, locHglX R n m a * locHglY R n m b)
  have hhat_eq : ∀ a b : Fin n, hglOscillatorERHat R n a b = locHglER R n a b - P a b := by
    intro a b; simp [hglOscillatorERHat_def, P, sub_neg_eq_add]
  have hhat_P : ∀ a b c d : Fin n,
      hglOscillatorERHat R n a b * P c d = P c d * hglOscillatorERHat R n a b := by
    intro a b c d
    have h1 := comm_with_heis_quadratic R n (hglOscillatorERHat_comm_X R n a b)
      (hglOscillatorERHat_comm_Y R n a b) (fun m ↦ (m, c)) (fun m ↦ (m, d))
    simp [P, mul_neg, neg_mul, h1]
  have hER_ER : locHglER R n i j * locHglER R n k l - locHglER R n k l * locHglER R n i j =
      (if j = k then locHglER R n i l else 0) - (if l = i then locHglER R n k j else 0) := by
    rw [locHglER_def, locHglER_def, locHglER_def, locHglER_def, localizedUEAIota_comm,
      hgl_lie_ER_ER, map_sub, map_smul, map_smul]
    by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2]
  have hP_P : P i j * P k l - P k l * P i j =
      (if j = k then P i l else 0) - (if l = i then P k j else 0) :=
    osc_comm_R_R (hglCInv_mul_locHglC R n) (locHglC_commute R n) (hglCInv_commute R n)
      (locHgl_comm_X_X R n) (locHgl_comm_Y_Y R n) (locHgl_comm_X_Y R n) i j k l
  have hP_ER : P i j * locHglER R n k l - locHglER R n k l * P i j =
      P i j * P k l - P k l * P i j := by
    have hc := sub_eq_zero.mpr (hhat_P k l i j)
    rw [hhat_eq k l] at hc
    simp only [sub_mul, mul_sub] at hc
    have hneg : -(locHglER R n k l * P i j - P k l * P i j -
        (P i j * locHglER R n k l - P i j * P k l)) = 0 := by rw [hc, neg_zero]
    exact sub_eq_zero.mp (by rw [← hneg]; abel)
  calc
    hglOscillatorERHat R n i j * hglOscillatorERHat R n k l -
        hglOscillatorERHat R n k l * hglOscillatorERHat R n i j
        = hglOscillatorERHat R n i j * locHglER R n k l -
            locHglER R n k l * hglOscillatorERHat R n i j := by
          conv_lhs => rw [hhat_eq k l]
          rw [mul_sub, sub_mul, hhat_P i j k l]; abel
    _ = (locHglER R n i j * locHglER R n k l - locHglER R n k l * locHglER R n i j) -
          (P i j * locHglER R n k l - locHglER R n k l * P i j) := by
          rw [hhat_eq i j]
          simp only [sub_mul, mul_sub]; abel
    _ = (if j = k then (1 : R) else 0) • hglOscillatorERHat R n i l -
          (if l = i then (1 : R) else 0) • hglOscillatorERHat R n k j := by
          rw [hER_ER, hP_ER, hP_P, hhat_eq i l, hhat_eq k j]
          by_cases h1 : j = k <;> by_cases h2 : l = i <;> simp [h1, h2] <;> abel

/-- `[ê^L_{ij}, ê^R_{kl}] = 0` (`main.tex` eq. `(1056)`). -/
theorem hglOscillatorELHat_comm_ERHat (i j k l : Fin n) :
    hglOscillatorELHat R n i j * hglOscillatorERHat R n k l -
      hglOscillatorERHat R n k l * hglOscillatorELHat R n i j = 0 := by
  set Q := hglCInv R n * ∑ m : Fin n, locHglX R n j m * locHglY R n i m
  set P := -(hglCInv R n * ∑ m : Fin n, locHglX R n m k * locHglY R n m l)
  have hEL_hat : hglOscillatorELHat R n i j = locHglEL R n i j - Q := rfl
  have hER_hat : hglOscillatorERHat R n k l = locHglER R n k l - P := by
    simp [hglOscillatorERHat_def, P, sub_neg_eq_add]
  have hELhat_P : hglOscillatorELHat R n i j * P = P * hglOscillatorELHat R n i j := by
    have h1 := comm_with_heis_quadratic R n (hglOscillatorELHat_comm_X R n i j)
      (hglOscillatorELHat_comm_Y R n i j) (fun m ↦ (m, k)) (fun m ↦ (m, l))
    simp [P, mul_neg, neg_mul, h1]
  have hERhat_Q : hglOscillatorERHat R n k l * Q = Q * hglOscillatorERHat R n k l :=
    comm_with_heis_quadratic R n (hglOscillatorERHat_comm_X R n k l)
      (hglOscillatorERHat_comm_Y R n k l) (fun m ↦ (j, m)) (fun m ↦ (i, m))
  have hEL_ER : locHglEL R n i j * locHglER R n k l - locHglER R n k l * locHglEL R n i j = 0 := by
    rw [locHglEL_def, locHglER_def, localizedUEAIota_comm, hgl_lie_EL_ER, map_zero]
  have hQP : Q * P - P * Q = 0 :=
    osc_comm_L_R (hglCInv_mul_locHglC R n) (locHglC_commute R n) (hglCInv_commute R n)
      (locHgl_comm_X_X R n) (locHgl_comm_Y_Y R n) (locHgl_comm_X_Y R n) i j k l
  have hQ_ER : Q * locHglER R n k l - locHglER R n k l * Q = Q * P - P * Q := by
    have hc := sub_eq_zero.mpr hERhat_Q
    rw [hER_hat] at hc
    simp only [sub_mul, mul_sub] at hc
    have hneg : -(locHglER R n k l * Q - P * Q - (Q * locHglER R n k l - Q * P)) = 0 := by
      rw [hc, neg_zero]
    exact sub_eq_zero.mp (by rw [← hneg]; abel)
  calc
    hglOscillatorELHat R n i j * hglOscillatorERHat R n k l -
        hglOscillatorERHat R n k l * hglOscillatorELHat R n i j
        = hglOscillatorELHat R n i j * locHglER R n k l -
            locHglER R n k l * hglOscillatorELHat R n i j := by
          rw [hER_hat, mul_sub, sub_mul, hELhat_P]; abel
    _ = (locHglEL R n i j * locHglER R n k l - locHglER R n k l * locHglEL R n i j) -
          (Q * locHglER R n k l - locHglER R n k l * Q) := by
          rw [hEL_hat]; simp only [sub_mul, mul_sub]; abel
    _ = 0 := by rw [hEL_ER, hQ_ER, hQP, sub_self]

end OscillatorCommutators

end Papers.arxiv_2412_11604
