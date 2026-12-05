module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.OddPrimeSubTwoLift

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Wilson

/-!
# Lifting Classifications for $V_{p-2}(p^r)$ and the Steinberg Module $V_{p-1}(p^r)$

Formalization of `Proposition \label{the harder calculation}` (lines 382--415) and
`Proposition \label{Steinberg}` (lines 417--490) of Parker--van Beek (`arXiv:2411.16379`).
In particular, our algebraic proof for $V_{p-1}(p^r)$ handles all odd primes $p \ge 3$ and all
$r \ge 2$ uniformly—including $(p, r) = (3, 2)$—without computer verification and without the
sign error in `(4.4.4)`.

## Main declarations

- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_sub_two`,
  `Papers.arxiv_2411_16379.not_liftsModPow_polyRepFp_sub_two`,
  `Papers.arxiv_2411_16379.not_liftsToPadic_polyRepFp_sub_two`,
  `Papers.arxiv_2411_16379.polyRepFp_sub_two_lifting_iff`: lifting characterization for
  $V_{p-2}(p^r)$.
- `Papers.arxiv_2411_16379.liftsToPadicInt_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.liftsToPadic_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.liftsModPow_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.not_liftsModPow_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.not_liftsToPadic_polyRepFp_steinberg`,
  `Papers.arxiv_2411_16379.polyRepFp_steinberg_lifting_iff`: lifting characterization for the
  Steinberg module $V_{p-1}(p^r)$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4,
  `Proposition \label{the harder calculation}` (lines 382--415) and
  `Proposition \label{Steinberg}` (lines 417--490).

## Formalization Notes

- In the proof of `Proposition \label{Steinberg}` (`(4.4.4)`, line 464), the coefficient of
  $Q_{1, p-1}$ in $[b, b^c]_{2, p-1}$ is misstated as $C^{2 - 2(p-1)} - C^2$. Our proof avoids
  using `(4.4.4)` directly by combining `orderP_row1` with `pi0_commutator` at blocks
  $(0, p-2)$, $(0, p-3)$, and $(1, p-2)$, covering all odd $p \ge 3$ and $r \ge 2$ uniformly.
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section Helpers

private lemma factorial_prime_sub_two_zmod (p : ℕ) [hp : Fact p.Prime] :
    ((Nat.factorial (p - 2) : ℕ) : ZMod p) = 1 := by
  have hp2 := hp.out.two_le
  have hwil : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hp1_ne : p - 1 ≠ 0 := by omega
  have hfac : Nat.factorial (p - 1) = (p - 1) * Nat.factorial (p - 2) := by
    rw [← Nat.mul_factorial_pred hp1_ne]; rfl
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hfac, Nat.cast_mul, hp1, neg_one_mul] at hwil
  exact neg_inj.mp hwil

private lemma pi0_mul_smul_one {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) (c : ZMod p) :
    pi0 p r hr (M * (c • (1 : Matrix (Fin r) (Fin r) (ZMod p)))) =
      algebraMap (ZMod p) (GaloisField p r) c * pi0 p r hr M := by
  rw [mul_smul_comm, Matrix.mul_one, map_smul, Algebra.smul_def]

private lemma unit_zpow_ne_of_lt_orderOf {G : Type*} [Group G] {N : ℕ} (lam : G)
    (hord : orderOf lam = N) {e : ℤ} (hpos : 0 < e) (hlt : e < N) :
    lam ^ e ≠ 1 := by
  intro heq
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  rw [zpow_natCast] at heq
  have hdvd := orderOf_dvd_of_pow_eq_one heq
  rw [hord] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma gf_two_ne_zero {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : GaloisField p r) ≠ 0 := by
  change ((2 : ℕ) : GaloisField p r) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]
  intro hd
  have h2 := (Nat.dvd_prime Nat.prime_two).mp hd
  rcases h2 with h1 | h2
  · exact hp.out.ne_one h1
  · exact hp2 h2

private lemma two_p_sub_two_lt_pow_sub_one {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) :
    2 * p - 2 < p ^ r - 1 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hsq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
  have hmul : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  rw [pow_two] at hsq
  omega

private lemma two_p_lt_pow_sub_one {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hr : 2 ≤ r) :
    2 * p < p ^ r - 1 := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hsq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
  have hmul : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  rw [pow_two] at hsq
  omega

end Helpers

section HarderCalculation

/-- For an odd prime $p$ and $r \ge 2$, $V_{p-2}(p^r)$ does not lift to $\mathbb{Z}/p^2\mathbb{Z}$
(`LiftingRepresentations.tex`, lines 382--415). -/
theorem not_liftsModPow_two_polyRepFp_sub_two {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) :
    ¬ LiftsModPow p 2 (polyRepFp p r (p - 2)) := by
  classical
  intro hLift
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨lam, hlam_ord, _⟩ := exists_primitive_fieldMulMatrixGL p r hr1
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := p) (r := r) (n := p - 2) hr1 lam hLift
  let kMax : Fin (p - 2 + 1) := ⟨p - 2, by omega⟩
  have hrow1 := D.orderP_row1 (by omega : 1 ≤ p - 2) 0
  have hsum2 : (∑ k : Fin (p - 2 + 1), blockEntry (p - 2) r D.Q 1 k *
      (((pascalSubOne (ZMod p) (p - 2 + 1) ^ (p - 1)) k 0 : ZMod p) •
        (1 : Matrix (Fin r) (Fin r) (ZMod p)))) = 0 := by
    rw [pascalSubOne_pow_eq_zero_of_le (ZMod p) (by omega : p - 2 + 1 ≤ p - 1)]
    simp
  have hsum1 : (∑ k : Fin (p - 2 + 1), blockEntry (p - 2) r D.Q 0 k *
      (((pascalSubOne (ZMod p) (p - 2 + 1) ^ (p - 2)) k 0 : ZMod p) •
        (1 : Matrix (Fin r) (Fin r) (ZMod p)))) =
      blockEntry (p - 2) r D.Q 0 kMax := by
    rw [Finset.sum_eq_single kMax]
    · have hp1 := (pascal_pasc1 (ZMod p) (n := p - 2 + 1) (ℓ := p - 2) (by omega) (by omega)).1
      change blockEntry (p - 2) r D.Q 0 kMax *
        (((pascalSubOne (ZMod p) (p - 2 + 1) ^ (p - 2)) kMax ⟨0, by omega⟩ : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p))) = _
      rw [hp1, factorial_prime_sub_two_zmod p, one_smul, mul_one]
    · intro k _ hkne
      have hlt : k.1 < p - 2 := by
        dsimp only [kMax] at hkne ⊢
        have := k.isLt; have hkn : k.1 ≠ p - 2 := fun h ↦ hkne (Fin.ext h); omega
      change blockEntry (p - 2) r D.Q 0 k *
        (((pascalSubOne (ZMod p) (p - 2 + 1) ^ (p - 2)) k ⟨0, by omega⟩ : ZMod p) •
          (1 : Matrix (Fin r) (Fin r) (ZMod p))) = 0
      rw [(pascal_pasc1 (ZMod p) (n := p - 2 + 1) (ℓ := p - 2) (by omega) (by omega)).2 k hlt,
        zero_smul, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum1, hsum2, add_zero] at hrow1
  simp only [↓reduceIte] at hrow1
  have hpi_q : pi0 p r hr1 (blockEntry (p - 2) r D.Q 0 kMax) = -1 := by
    have h0 := congrArg (pi0 p r hr1) hrow1
    rw [map_add, pi0_one, map_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let j0 : Fin (p - 2 + 1) := ⟨p - 3, by omega⟩
  have hij : (0 : Fin (p - 2 + 1)).1 ≤ j0.1 + 1 := by simp
  have hcomm := D.pi0_commutator (i := 0) (j := j0) hij
  dsimp only at hcomm
  have hzero_i : ∀ k : Fin (p - 2 + 1), pascalSubOne (ZMod p) (p - 2 + 1) 0 k = 0 := fun k ↦
    pascalSubOne_apply_of_le (ZMod p) (Nat.zero_le k.1)
  have hzero_j : ∀ k : Fin (p - 2 + 1), k ≠ kMax →
      pascalSubOne (ZMod p) (p - 2 + 1) k j0 = 0 := fun k hk ↦ by
    have hle : k.1 ≤ j0.1 := by
      dsimp only [kMax, j0] at hk ⊢
      have := k.isLt; have hkn : k.1 ≠ p - 2 := fun h ↦ hk (Fin.ext h); omega
    exact pascalSubOne_apply_of_le (ZMod p) hle
  rw [Finset.sum_eq_single kMax (fun k _ hk ↦ by rw [hzero_i k, hzero_j k hk]; simp)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hcomm
  simp only [hzero_i kMax, map_zero, zero_mul, add_zero, sub_zero] at hcomm
  have habar_val : pascalSubOne (ZMod p) (p - 2 + 1) kMax j0 = (-2 : ZMod p) := by
    rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [kMax, j0]; omega)]
    simp only [kMax, j0]
    rw [show p - 3 = p - 2 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ p - 2),
      Nat.choose_one_right, Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self, zero_sub,
      Nat.cast_ofNat]
  rw [habar_val, map_neg, map_ofNat] at hcomm
  have hexp1 : 2 * ((kMax : ℤ) - j0) = 2 := by
    dsimp only [kMax, j0]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hexp2 : 2 * (((0 : Fin (p - 2 + 1)) : ℤ) - kMax) = -2 * (p - 2 : ℤ) := by
    simp only [Fin.val_zero, Nat.cast_zero, kMax]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [hexp1, hexp2, hpi_q] at hcomm
  have hpow_eq : ((lam ^ (2 : ℤ) : (GaloisField p r)ˣ) : GaloisField p r) =
      ((lam ^ (-2 * (p - 2 : ℤ)) : (GaloisField p r)ˣ) : GaloisField p r) := by
    have hmul : (2 : GaloisField p r) *
        (((lam ^ (2 : ℤ) : (GaloisField p r)ˣ) : GaloisField p r) -
          ((lam ^ (-2 * (p - 2 : ℤ)) : (GaloisField p r)ˣ) : GaloisField p r)) = 0 := by
      linear_combination hcomm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (gf_two_ne_zero hp2))
  have hunit_eq : lam ^ (2 : ℤ) = lam ^ (-2 * (p - 2 : ℤ)) := Units.ext hpow_eq
  have hpow_one : lam ^ (2 * (p : ℤ) - 2) = 1 := by
    rw [show (2 * (p : ℤ) - 2 : ℤ) = 2 - (-2 * (p - 2 : ℤ)) by ring, zpow_sub, hunit_eq,
      mul_inv_cancel]
  have hlt : (2 * (p : ℤ) - 2 : ℤ) < ↑(p ^ r - 1) := by
    have := two_p_sub_two_lt_pow_sub_one hp2 hr; omega
  exact unit_zpow_ne_of_lt_orderOf lam hlam_ord (by omega : (0 : ℤ) < 2 * p - 2) hlt hpow_one

/-- For an odd prime $p$, $r \ge 2$, and $s \ge 2$, $V_{p-2}(p^r)$ does not lift to
$\mathbb{Z}/p^s\mathbb{Z}$. -/
theorem not_liftsModPow_polyRepFp_sub_two {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 2 ≤ r)
    (hs : 2 ≤ s) :
    ¬ LiftsModPow p s (polyRepFp p r (p - 2)) := fun h ↦
  not_liftsModPow_two_polyRepFp_sub_two hp2 hr (liftsModPow_two_of_liftsModPow hs h)

/-- For an odd prime $p$ and $r \ge 2$, $V_{p-2}(p^r)$ does not lift to $\mathbb{Z}_p$ or
$\mathbb{Q}_p$. -/
theorem not_liftsToPadic_polyRepFp_sub_two {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 2 ≤ r) :
    ¬ LiftsToPadicInt p (polyRepFp p r (p - 2)) ∧ ¬ LiftsToPadic p (polyRepFp p r (p - 2)) :=
  ⟨fun h ↦ not_liftsModPow_two_polyRepFp_sub_two hp2 hr
      (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
   fun h ↦ not_liftsModPow_two_polyRepFp_sub_two hp2 hr
      (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide))⟩

/-- **Proposition (`\label{the harder calculation}`, `LiftingRepresentations.tex`, lines
382--415)**: for an odd prime $p$, $r \ge 1$, and $s \ge 2$, $V_{p-2}(p^r)$ lifts to
$\mathbb{Z}/p^s\mathbb{Z}$ if and only if $r = 1$. Moreover, $V_{p-2}(p)$ lifts to
$\mathbb{Q}_p$. -/
theorem polyRepFp_sub_two_lifting_iff {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (hs : 2 ≤ s) :
    (LiftsModPow p s (polyRepFp p r (p - 2)) ↔ r = 1) ∧
      LiftsToPadic p (polyRepFp p 1 (p - 2)) := by
  refine ⟨⟨fun hLift ↦ ?_, fun hr1 ↦ ?_⟩, liftsToPadic_polyRepFp_sub_two p hp2⟩
  · by_contra hr_ne
    exact not_liftsModPow_polyRepFp_sub_two hp2 (by omega) hs hLift
  · subst hr1; exact liftsModPow_polyRepFp_sub_two p s hp2 (by omega)

end HarderCalculation

section SteinbergCase

/-- For every prime $p$, the Steinberg module $V_{p-1}(p)$ lifts to $\mathbb{Z}_p
\mathrm{SL}_2(p)$. -/
theorem liftsToPadicInt_polyRepFp_steinberg (p : ℕ) [Fact p.Prime] :
    LiftsToPadicInt p (polyRepFp p 1 (p - 1)) := by
  have : Module.Finite (GaloisField p 1) (PolySpace p 1 (p - 1)) :=
    Module.Finite.of_basis (polyMonomialBasis p 1 (p - 1))
  have : Module.Finite (ZMod p) (PolySpace p 1 (p - 1)) := Module.Finite.trans (GaloisField p 1) _
  have : Module.Projective (MonoidAlgebra (ZMod p) (SL2 p 1)) (polyRepFp p 1 (p - 1)).asModule :=
    polyRepFp_projective_steinberg p
  exact liftsToPadicInt_of_projective (polyRepFp p 1 (p - 1))

/-- For every prime $p$, the Steinberg module $V_{p-1}(p)$ lifts to $\mathbb{Q}_p
\mathrm{SL}_2(p)$ (`LiftingRepresentations.tex`). -/
theorem liftsToPadic_polyRepFp_steinberg (p : ℕ) [Fact p.Prime] :
    LiftsToPadic p (polyRepFp p 1 (p - 1)) :=
  liftsToPadic_of_liftsToPadicInt (liftsToPadicInt_polyRepFp_steinberg p)

/-- For every prime $p$ and $s \ge 1$, $V_{p-1}(p)$ lifts to $(\mathbb{Z}/p^s\mathbb{Z})
\mathrm{SL}_2(p)$. -/
theorem liftsModPow_polyRepFp_steinberg (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s) :
    LiftsModPow p s (polyRepFp p 1 (p - 1)) :=
  liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_polyRepFp_steinberg p) s hs

/-- For an odd prime $p$ and $r \ge 2$, the Steinberg module $V_{p-1}(p^r)$ does not lift to
$\mathbb{Z}/p^2\mathbb{Z}$ (`LiftingRepresentations.tex`, lines
417--490). -/
theorem not_liftsModPow_two_polyRepFp_steinberg {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) :
    ¬ LiftsModPow p 2 (polyRepFp p r (p - 1)) := by
  classical
  intro hLift
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨lam, hlam_ord, _⟩ := exists_primitive_fieldMulMatrixGL p r hr1
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := p) (r := r) (n := p - 1) hr1 lam hLift
  let qbar : Fin (p - 1 + 1) → Fin (p - 1 + 1) → GaloisField p r :=
    fun u v ↦ pi0 p r hr1 (blockEntry (p - 1) r D.Q u v)
  let lpow : ℤ → GaloisField p r := fun e ↦ ((lam ^ e : (GaloisField p r)ˣ) : GaloisField p r)
  let kp1 : Fin (p - 1 + 1) := ⟨p - 1, by omega⟩
  let kp2 : Fin (p - 1 + 1) := ⟨p - 2, by omega⟩
  let kp3 : Fin (p - 1 + 1) := ⟨p - 3, by omega⟩
  have hzero_0 : ∀ k : Fin (p - 1 + 1), pascalSubOne (ZMod p) (p - 1 + 1) 0 k = 0 := fun k ↦
    pascalSubOne_apply_of_le (ZMod p) (Nat.zero_le k.1)
  have hq0_p1 : qbar 0 kp1 = 0 := by
    have hcomm := D.pi0_commutator (i := 0) (j := kp2) (by simp)
    dsimp only at hcomm
    have hzero_j : ∀ k : Fin (p - 1 + 1), k ≠ kp1 →
        pascalSubOne (ZMod p) (p - 1 + 1) k kp2 = 0 := fun k hk ↦ by
      have hle : k.1 ≤ kp2.1 := by
        dsimp only [kp1, kp2] at hk ⊢
        have := k.isLt; have hkne : k.1 ≠ p - 1 := fun h ↦ hk (Fin.ext h); omega
      exact pascalSubOne_apply_of_le (ZMod p) hle
    rw [Finset.sum_eq_single kp1 (fun k _ hk ↦ by rw [hzero_0 k, hzero_j k hk]; simp)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hcomm
    simp only [hzero_0 kp1, map_zero, zero_mul, add_zero, sub_zero] at hcomm
    have habar : pascalSubOne (ZMod p) (p - 1 + 1) kp1 kp2 = (-1 : ZMod p) := by
      rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [kp1, kp2]; omega)]
      simp only [kp1, kp2]
      rw [show p - 2 = p - 1 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ p - 1),
        Nat.choose_one_right, Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [habar, map_neg, map_one] at hcomm
    change ((-1 : GaloisField p r) * lpow (2 * ((kp1 : ℤ) - kp2)) * qbar 0 kp1 -
        (-1 : GaloisField p r) * lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp1)) * qbar 0 kp1) = 0
      at hcomm
    have hfac : (lpow 2 - lpow (-2 * (p - 1 : ℤ))) * qbar 0 kp1 = 0 := by
      have h1 : 2 * ((kp1 : ℤ) - kp2) = 2 := by
        dsimp only [kp1, kp2]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        ring
      have h2 : 2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp1) = -2 * (p - 1 : ℤ) := by
        simp only [Fin.val_zero, Nat.cast_zero, kp1]
        rw [Nat.cast_sub (by omega)]
        ring
      rw [h1, h2] at hcomm
      linear_combination -hcomm
    have hdiff_ne : lpow 2 - lpow (-2 * (p - 1 : ℤ)) ≠ 0 := by
      intro h0
      have hunit : lam ^ (2 : ℤ) = lam ^ (-2 * (p - 1 : ℤ)) := Units.ext (sub_eq_zero.mp h0)
      have hpow1 : lam ^ (2 * (p : ℤ)) = 1 := by
        rw [show (2 * (p : ℤ) : ℤ) = 2 - (-2 * (p - 1 : ℤ)) by ring, zpow_sub, hunit,
          mul_inv_cancel]
      have hlt : (2 * (p : ℤ) : ℤ) < ↑(p ^ r - 1) := by
        have := two_p_lt_pow_sub_one hp2 hr; omega
      exact unit_zpow_ne_of_lt_orderOf lam hlam_ord (by omega : (0 : ℤ) < 2 * p) hlt hpow1
    exact (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  have hq0_p2 : qbar 0 kp2 = 0 := by
    have hcomm := D.pi0_commutator (i := 0) (j := kp3) (by simp)
    dsimp only at hcomm
    have hsum_reduce : ∀ k : Fin (p - 1 + 1), k ≠ kp2 → k ≠ kp1 →
        (algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) k kp3) * lpow (2 * ((k : ℤ) - kp3)) * qbar 0 k
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) 0 k) * lpow (2 * ((k : ℤ) - kp3)) * qbar k kp3
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) 0 k) * lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - k)) *
            qbar k kp3
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) k kp3) *
            lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - k)) * qbar 0 k) = 0 := by
      intro k hk2 hk1
      have hle : k.1 ≤ kp3.1 := by
        dsimp only [kp1, kp2, kp3] at hk2 hk1 ⊢
        have := k.isLt
        have h2 : k.1 ≠ p - 2 := fun h ↦ hk2 (Fin.ext h)
        have h1 : k.1 ≠ p - 1 := fun h ↦ hk1 (Fin.ext h)
        omega
      rw [hzero_0 k, pascalSubOne_apply_of_le (ZMod p) hle]; simp
    have hk21 : kp2 ≠ kp1 := fun h ↦ by have := congrArg Fin.val h; simp [kp2, kp1] at this; omega
    rw [Finset.sum_eq_add_of_mem kp2 kp1 (Finset.mem_univ _) (Finset.mem_univ _) hk21
      (fun k _ hk ↦ hsum_reduce k hk.1 hk.2)] at hcomm
    have hp1_zero :
        (algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) kp1 kp3) * lpow (2 * ((kp1 : ℤ) - kp3)) *
            qbar 0 kp1
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) 0 kp1) * lpow (2 * ((kp1 : ℤ) - kp3)) *
            qbar kp1 kp3
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) 0 kp1) *
            lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp1)) * qbar kp1 kp3
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p - 1 + 1) kp1 kp3) *
            lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp1)) * qbar 0 kp1) = 0 := by
      rw [hzero_0 kp1, hq0_p1]; simp
    rw [hp1_zero, add_zero] at hcomm
    simp only [hzero_0 kp2, map_zero, zero_mul, add_zero, sub_zero] at hcomm
    have habar : pascalSubOne (ZMod p) (p - 1 + 1) kp2 kp3 = (-2 : ZMod p) := by
      rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [kp2, kp3]; omega)]
      simp only [kp2, kp3]
      rw [show p - 3 = p - 2 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ p - 2),
        Nat.choose_one_right, Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self, zero_sub,
        Nat.cast_ofNat]
    rw [habar, map_neg, map_ofNat] at hcomm
    have hfac : (lpow 2 - lpow (-2 * (p - 2 : ℤ))) * qbar 0 kp2 = 0 := by
      have h1 : 2 * ((kp2 : ℤ) - kp3) = 2 := by
        dsimp only [kp2, kp3]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        ring
      have h2 : 2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp2) = -2 * (p - 2 : ℤ) := by
        simp only [Fin.val_zero, Nat.cast_zero, kp2]
        rw [Nat.cast_sub (by omega)]
        ring
      change (-2 : GaloisField p r) * lpow (2 * ((kp2 : ℤ) - kp3)) * qbar 0 kp2 -
        (-2 : GaloisField p r) * lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp2)) * qbar 0 kp2 = 0
        at hcomm
      rw [h1, h2] at hcomm
      have h2mul : (2 : GaloisField p r) *
          ((lpow 2 - lpow (-2 * (p - 2 : ℤ))) * qbar 0 kp2) = 0 := by
        linear_combination -hcomm
      exact (mul_eq_zero.mp h2mul).resolve_left (gf_two_ne_zero hp2)
    have hdiff_ne : lpow 2 - lpow (-2 * (p - 2 : ℤ)) ≠ 0 := by
      intro h0
      have hunit : lam ^ (2 : ℤ) = lam ^ (-2 * (p - 2 : ℤ)) := Units.ext (sub_eq_zero.mp h0)
      have hpow1 : lam ^ (2 * (p : ℤ) - 2) = 1 := by
        rw [show (2 * (p : ℤ) - 2 : ℤ) = 2 - (-2 * (p - 2 : ℤ)) by ring, zpow_sub, hunit,
          mul_inv_cancel]
      have hlt : (2 * (p : ℤ) - 2 : ℤ) < ↑(p ^ r - 1) := by
        have := two_p_sub_two_lt_pow_sub_one hp2 hr; omega
      exact unit_zpow_ne_of_lt_orderOf lam hlam_ord (by omega : (0 : ℤ) < 2 * p - 2) hlt hpow1
    exact (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  have hq1_p1 : qbar 1 kp1 = 1 := by
    have hrow1 := D.orderP_row1 (by omega : 1 ≤ p - 1) 0
    have hpi := congrArg (pi0 p r hr1) hrow1
    simp only [↓reduceIte, map_add, map_sum, pi0_one, map_zero, pi0_mul_smul_one] at hpi
    have hsum1 : ∑ k : Fin (p - 1 + 1),
        algebraMap (ZMod p) (GaloisField p r)
          ((pascalSubOne (ZMod p) (p - 1 + 1) ^ (p - 2)) k 0) * qbar 0 k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk2 : k = kp2
      · rw [hk2, hq0_p2, mul_zero]
      · by_cases hk1 : k = kp1
        · rw [hk1, hq0_p1, mul_zero]
        · have hlt : k.1 < p - 2 := by
            dsimp only [kp1, kp2] at hk2 hk1 ⊢
            have := k.isLt
            have h2 : k.1 ≠ p - 2 := fun h ↦ hk2 (Fin.ext h)
            have h1 : k.1 ≠ p - 1 := fun h ↦ hk1 (Fin.ext h)
            omega
          rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (p - 1 + 1) (p - 2) k 0
            (by simpa using hlt), map_zero, zero_mul]
    have hsum2 : ∑ k : Fin (p - 1 + 1),
        algebraMap (ZMod p) (GaloisField p r)
          ((pascalSubOne (ZMod p) (p - 1 + 1) ^ (p - 1)) k 0) * qbar 1 k = -qbar 1 kp1 := by
      rw [Finset.sum_eq_single kp1]
      · have hp1 := (pascal_pasc1 (ZMod p) (n := p - 1 + 1) (ℓ := p - 1) (by omega) (by omega)).1
        change algebraMap (ZMod p) (GaloisField p r)
          ((pascalSubOne (ZMod p) (p - 1 + 1) ^ (p - 1)) kp1 ⟨0, by omega⟩) * qbar 1 kp1 = _
        rw [hp1, ZMod.wilsons_lemma p, map_neg, map_one, neg_one_mul]
      · intro k _ hk
        have hlt : k.1 < p - 1 := by
          dsimp only [kp1] at hk ⊢
          have := k.isLt; have h1 : k.1 ≠ p - 1 := fun h ↦ hk (Fin.ext h); omega
        rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (p - 1 + 1) (p - 1) k 0
          (by simpa using hlt), map_zero, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    change (1 + ∑ k, algebraMap (ZMod p) (GaloisField p r)
        ((pascalSubOne (ZMod p) (p - 1 + 1) ^ (p - 2)) k 0) * qbar 0 k +
      ∑ k, algebraMap (ZMod p) (GaloisField p r)
        ((pascalSubOne (ZMod p) (p - 1 + 1) ^ (p - 1)) k 0) * qbar 1 k) = 0 at hpi
    rw [hsum1, hsum2, add_zero] at hpi
    calc qbar 1 kp1 = qbar 1 kp1 + ((1 : GaloisField p r) + -qbar 1 kp1) := by rw [hpi, add_zero]
      _ = 1 := by ring
  let i1 : Fin (p - 1 + 1) := ⟨1, by omega⟩
  have hcomm_fin := D.pi0_commutator (i := i1) (j := kp2) (by simp [i1, kp2])
  dsimp only at hcomm_fin
  have h0_ne : (0 : Fin (p - 1 + 1)) ≠ kp1 := fun h ↦ by
    have := congrArg Fin.val h; simp [kp1] at this; omega
  have hsum_fin : ∀ k : Fin (p - 1 + 1), k ≠ kp1 → k ≠ 0 →
      (algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p - 1 + 1) k kp2) * lpow (2 * ((k : ℤ) - kp2)) * qbar i1 k
      + algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p - 1 + 1) i1 k) * lpow (2 * ((k : ℤ) - kp2)) * qbar k kp2
      - algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p - 1 + 1) i1 k) * lpow (2 * ((i1 : ℤ) - k)) * qbar k kp2
      - algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p - 1 + 1) k kp2) * lpow (2 * ((i1 : ℤ) - k)) *
          qbar i1 k) = 0 := by
    intro k hk1 hk0
    have hle1 : k.1 ≤ kp2.1 := by
      dsimp only [kp1, kp2] at hk1 ⊢
      have := k.isLt; have h1 : k.1 ≠ p - 1 := fun h ↦ hk1 (Fin.ext h); omega
    have hle2 : i1.1 ≤ k.1 := by
      dsimp only [i1] at hk0 ⊢
      have h0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); omega
    rw [pascalSubOne_apply_of_le (ZMod p) hle1, pascalSubOne_apply_of_le (ZMod p) hle2]; simp
  rw [Finset.sum_eq_add_of_mem 0 kp1 (Finset.mem_univ _) (Finset.mem_univ _) h0_ne
    (fun k _ hk ↦ hsum_fin k hk.2 hk.1)] at hcomm_fin
  have hterm0 : (algebraMap (ZMod p) (GaloisField p r)
        (pascalSubOne (ZMod p) (p - 1 + 1) 0 kp2) * lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp2)) *
        qbar i1 0
      + algebraMap (ZMod p) (GaloisField p r)
        (pascalSubOne (ZMod p) (p - 1 + 1) i1 0) * lpow (2 * (((0 : Fin (p - 1 + 1)) : ℤ) - kp2)) *
        qbar 0 kp2
      - algebraMap (ZMod p) (GaloisField p r)
        (pascalSubOne (ZMod p) (p - 1 + 1) i1 0) *
        lpow (2 * ((i1 : ℤ) - ((0 : Fin (p - 1 + 1)) : ℤ))) * qbar 0 kp2
      - algebraMap (ZMod p) (GaloisField p r)
        (pascalSubOne (ZMod p) (p - 1 + 1) 0 kp2) *
        lpow (2 * ((i1 : ℤ) - ((0 : Fin (p - 1 + 1)) : ℤ))) * qbar i1 0) = 0 := by
    rw [hzero_0 kp2, hq0_p2]; simp
  rw [hterm0, zero_add] at hcomm_fin
  have hikp1 : pascalSubOne (ZMod p) (p - 1 + 1) i1 kp1 = 0 :=
    pascalSubOne_apply_of_le (ZMod p) (by simp [i1, kp1]; omega)
  have habar_p1 : pascalSubOne (ZMod p) (p - 1 + 1) kp1 kp2 = (-1 : ZMod p) := by
    rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [kp1, kp2]; omega)]
    simp only [kp1, kp2]
    rw [show p - 2 = p - 1 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ p - 1),
      Nat.choose_one_right, Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hi1_eq : i1 = 1 := by
    ext; simp [i1, Nat.mod_eq_of_lt (by omega : 1 < p - 1 + 1)]
  rw [hikp1, habar_p1, map_neg, map_one, map_zero] at hcomm_fin
  have hpow_final : lpow 2 = lpow (4 - 2 * (p : ℤ)) := by
    have h1 : 2 * ((kp1 : ℤ) - kp2) = 2 := by
      dsimp only [kp1, kp2]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    have h2 : 2 * ((i1 : ℤ) - kp1) = 4 - 2 * (p : ℤ) := by
      dsimp only [i1, kp1]
      rw [Nat.cast_sub (by omega)]
      ring
    simp only [zero_mul, add_zero, sub_zero] at hcomm_fin
    rw [h1, h2, hi1_eq, hq1_p1] at hcomm_fin
    linear_combination -hcomm_fin
  have hunit_eq : lam ^ (2 : ℤ) = lam ^ (4 - 2 * (p : ℤ)) := Units.ext hpow_final
  have hpow_one : lam ^ (2 * (p : ℤ) - 2) = 1 := by
    rw [show (2 * (p : ℤ) - 2 : ℤ) = 2 - (4 - 2 * (p : ℤ)) by ring, zpow_sub, hunit_eq,
      mul_inv_cancel]
  have hlt : (2 * (p : ℤ) - 2 : ℤ) < ↑(p ^ r - 1) := by
    have := two_p_sub_two_lt_pow_sub_one hp2 hr; omega
  exact unit_zpow_ne_of_lt_orderOf lam hlam_ord (by omega : (0 : ℤ) < 2 * p - 2) hlt hpow_one

/-- For an odd prime $p$, $r \ge 2$, and $s \ge 2$, $V_{p-1}(p^r)$ does not lift to
$\mathbb{Z}/p^s\mathbb{Z}$. -/
theorem not_liftsModPow_polyRepFp_steinberg {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 2 ≤ r)
    (hs : 2 ≤ s) :
    ¬ LiftsModPow p s (polyRepFp p r (p - 1)) := fun h ↦
  not_liftsModPow_two_polyRepFp_steinberg hp2 hr (liftsModPow_two_of_liftsModPow hs h)

/-- For an odd prime $p$ and $r \ge 2$, $V_{p-1}(p^r)$ does not lift to $\mathbb{Z}_p$ or
$\mathbb{Q}_p$. -/
theorem not_liftsToPadic_polyRepFp_steinberg {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 2 ≤ r) :
    ¬ LiftsToPadicInt p (polyRepFp p r (p - 1)) ∧ ¬ LiftsToPadic p (polyRepFp p r (p - 1)) :=
  ⟨fun h ↦ not_liftsModPow_two_polyRepFp_steinberg hp2 hr
      (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
   fun h ↦ not_liftsModPow_two_polyRepFp_steinberg hp2 hr
      (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide))⟩

/-- **Proposition (`\label{Steinberg}`, `LiftingRepresentations.tex`, lines 417--490)**: for an
odd prime $p$, $r \ge 1$, and $s \ge 2$, $V_{p-1}(p^r)$ lifts to $\mathbb{Z}/p^s\mathbb{Z}$ if and
only if $r = 1$. Moreover, $V_{p-1}(p)$ lifts to $\mathbb{Q}_p$. -/
theorem polyRepFp_steinberg_lifting_iff {p r s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 1 ≤ r)
    (hs : 2 ≤ s) :
    (LiftsModPow p s (polyRepFp p r (p - 1)) ↔ r = 1) ∧
      LiftsToPadic p (polyRepFp p 1 (p - 1)) := by
  refine ⟨⟨fun hLift ↦ ?_, fun hr1 ↦ ?_⟩, liftsToPadic_polyRepFp_steinberg p⟩
  · by_contra hr_ne
    exact not_liftsModPow_polyRepFp_steinberg hp2 (by omega) hs hLift
  · subst hr1; exact liftsModPow_polyRepFp_steinberg p s (by omega)

end SteinbergCase

end Papers.arxiv_2411_16379
