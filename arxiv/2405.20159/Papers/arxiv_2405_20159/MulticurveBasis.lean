module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.DiscrepancyComplexity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multicurve Basis $\mathcal{M}$ and Chebyshev $\leftrightarrow$ Torus-Link Basis Conversions

This module formalizes $(p, q)$-torus links, multicurves $\mathcal{M} = \{\partial^k \binom{p}{q}\}$
on the one-hole torus $\Sigma_{1,1}$, their geometric intersection number $i(m, m')$, division-free
Chebyshev $T' \leftrightarrow$ power conversions over arbitrary commutative rings, and explicit
polynomial-time bidirectional coordinate conversions between $\mathcal{M}_T$ and $\mathcal{M}$
(proving in particular that $\mathcal{M}$ is an unconditional free $R$-module basis of
`PuncturedTorusSkein R A`) for Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the
Skein Algebra of One-hole Torus* (`arXiv:2405.20159v2`).

## Main declarations

* `Papers.arxiv_2405_20159.torusLink`, `Papers.arxiv_2405_20159.Multicurve`,
  `Papers.arxiv_2405_20159.Multicurve.toSkein`,
  `Papers.arxiv_2405_20159.Multicurve.intersectionNumber`:
  $(p, q)$-torus links, multicurves $\partial^k \binom{p}{q} \in K_A(\Sigma_{1,1})$, and crossing /
  intersection number $i(m, m') = |p s - r q|$ (L131--135, L223--226).
* `Papers.arxiv_2405_20159.chebyshevCPrime`,
  `Papers.arxiv_2405_20159.X_pow_eq_sum_chebyshevCPrime`,
  `Papers.arxiv_2405_20159.torusLink_eq_sum_torusCurvePrime`,
  `Papers.arxiv_2405_20159.torusCurve_eq_sum_torusLink`:
  division-free Chebyshev $T' \leftrightarrow$ power identities and torus-link / Chebyshev curve
  basis conversions over any commutative ring $R$.
* `Papers.arxiv_2405_20159.MCoords`, `Papers.arxiv_2405_20159.mBasisElem`,
  `Papers.arxiv_2405_20159.evalM`, `Papers.arxiv_2405_20159.mBasis`,
  `Papers.arxiv_2405_20159.mtToMCoords`, `Papers.arxiv_2405_20159.evalM_mtToMCoords`,
  `Papers.arxiv_2405_20159.mToMTCoords`, `Papers.arxiv_2405_20159.evalMT_mToMTCoords`,
  `Papers.arxiv_2405_20159.mtToMCoordsOps`,
  `Papers.arxiv_2405_20159.mtToMCoordsOps_le_of_boundedMTCoords`:
  finitely supported multicurve coordinates, unconditional free $R$-module basis `mBasis`,
  $\mathcal{M}_T \leftrightarrow \mathcal{M}$ coordinate conversions, and $O(I^5)$ conversion
  operation bound.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

section TorusLinks

variable {R : Type*} [CommRing R]

/-! ### 1. Torus Links, Multicurves, and Intersection Number -/

/-- Case split on `HalfPlane.toHalfPlane a b`: equals `(a, b)` or `(-a, -b)`. -/
theorem halfPlane_toHalfPlane_cases_mc (a b : ℤ) :
    ((HalfPlane.toHalfPlane a b).p = a ∧ (HalfPlane.toHalfPlane a b).q = b) ∨
    ((HalfPlane.toHalfPlane a b).p = -a ∧ (HalfPlane.toHalfPlane a b).q = -b) := by
  by_cases hhp : IsHalfPlane a b
  · left
    let s : HalfPlane := ⟨a, b, hhp⟩
    have hs : HalfPlane.toHalfPlane a b = s := HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩
  · right
    have hneg : IsHalfPlane (-a) (-b) := by rw [isHalfPlane_iff] at hhp ⊢; omega
    let s : HalfPlane := ⟨-a, -b, hneg⟩
    have hs : HalfPlane.toHalfPlane a b = s := by
      rw [← HalfPlane.toHalfPlane_neg a b]; exact HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩

/-- Dividing a nonzero integer pair `(p, q)` by `Int.gcd p q` produces coprime integers. -/
theorem coprime_div_gcd {p q : ℤ} (h : ¬(p = 0 ∧ q = 0)) :
    Int.gcd (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) = 1 := by
  set g : ℕ := Int.gcd p q
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h)
  have hp : p = (g : ℤ) * (p / (g : ℤ)) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq : q = (g : ℤ) * (q / (g : ℤ)) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hmul : g * Int.gcd (p / (g : ℤ)) (q / (g : ℤ)) = g := by
    calc g * Int.gcd (p / (g : ℤ)) (q / (g : ℤ))
        = (g : ℤ).natAbs * Int.gcd (p / (g : ℤ)) (q / (g : ℤ)) := by simp
      _ = Int.gcd ((g : ℤ) * (p / (g : ℤ))) ((g : ℤ) * (q / (g : ℤ))) :=
          (Int.gcd_mul_left (g : ℤ) _ _).symm
      _ = g := by rw [← hp, ← hq]
  exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)

/-- Action of $\mathrm{SL}(2, \mathbb{Z})$ preserves coprimality of integer vectors. -/
theorem gcd_sl2_eq_one (γ : SL(2, ℤ)) {p₀ q₀ : ℤ} (hcop₀ : Int.gcd p₀ q₀ = 1) :
    Int.gcd
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₀)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q₀) = 1 := by
  set p₁ : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₀
  set q₁ : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q₀
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.prop
  set d : ℕ := Int.gcd p₁ q₁
  have hd1 : (d : ℤ) ∣ p₁ := Int.gcd_dvd_left p₁ q₁
  have hd2 : (d : ℤ) ∣ q₁ := Int.gcd_dvd_right p₁ q₁
  have hp₀_eq : p₀ = (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * p₁ -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₁ := by dsimp [p₁, q₁]; linear_combination -p₀ * hdet
  have hq₀_eq : q₀ = -(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₁ +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * q₁ := by dsimp [p₁, q₁]; linear_combination -q₀ * hdet
  have hdp : (d : ℤ) ∣ p₀ :=
    hp₀_eq ▸ dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hdq : (d : ℤ) ∣ q₀ :=
    hq₀_eq ▸ dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  exact Nat.dvd_one.mp (hcop₀ ▸ Int.dvd_gcd hdp hdq)

private lemma isHalfPlane_div_gcd {s : HalfPlane} (hs : s ≠ HalfPlane.zero) :
    IsHalfPlane (s.p / (Int.gcd s.p s.q : ℤ)) (s.q / (Int.gcd s.p s.q : ℤ)) := by
  have hne : ¬(s.p = 0 ∧ s.q = 0) := fun h ↦ hs (by ext <;> simp [h.1, h.2])
  set g : ℕ := Int.gcd s.p s.q
  have hg_pos : (0 : ℤ) < (g : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp hne)
  have hp := Int.mul_ediv_cancel' (Int.gcd_dvd_left s.p s.q)
  have hq := Int.mul_ediv_cancel' (Int.gcd_dvd_right s.p s.q)
  rw [isHalfPlane_iff]
  rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp_pos | ⟨hp0, hq_nn⟩
  · left
    by_contra hle; push Not at hle
    have : s.p ≤ 0 := by rw [← hp]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg_pos) hle
    omega
  · right
    refine ⟨by rw [hp0, Int.zero_ediv], ?_⟩
    by_contra hlt; push Not at hlt
    have : s.q < 0 := by rw [← hq]; exact mul_neg_of_pos_of_neg hg_pos hlt
    omega

/-- The $(p, q)$-torus link $\binom{p}{q} \in K_A(\Sigma_{1,1})$ with $\gcd(p, q)$ parallel
components of primitive slope $(p / \gcd(p, q), q / \gcd(p, q))$ (and $1 = \emptyset$ at
$(0, 0)$). -/
noncomputable def torusLink (A : Rˣ) (p q : ℤ) : PuncturedTorusSkein R A :=
  let g : ℕ := Int.gcd p q
  torusCurve A (p / (g : ℤ)) (q / (g : ℤ)) ^ g

theorem torusLink_def (A : Rˣ) (p q : ℤ) :
    torusLink (R := R) A p q =
      torusCurve A (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) ^ Int.gcd p q := by
  rw [torusLink]

@[simp]
theorem torusLink_zero_zero (A : Rˣ) : torusLink (R := R) A 0 0 = 1 := by
  simp [torusLink_def]

@[simp]
theorem torusLink_neg (A : Rˣ) (p q : ℤ) :
    torusLink (R := R) A (-p) (-q) = torusLink A p q := by
  have hgcd : Int.gcd (-p) (-q) = Int.gcd p q := by simp [Int.gcd]
  rw [torusLink_def, torusLink_def, hgcd]
  set g : ℕ := Int.gcd p q
  rw [Int.neg_ediv_of_dvd (Int.gcd_dvd_left p q), Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q),
    torusCurve_neg]

/-- For a primitive slope $\gcd(p_0, q_0) = 1$ and $m \in \mathbb{N}$, the torus link
$\binom{m p_0}{m q_0}$ is the $m$-th power of the simple curve $\binom{p_0}{q_0}_T$. -/
theorem torusLink_mul_of_coprime_pow (A : Rˣ) {p₀ q₀ : ℤ} (hcop : Int.gcd p₀ q₀ = 1) (m : ℕ) :
    torusLink (R := R) A ((m : ℤ) * p₀) ((m : ℤ) * q₀) = torusCurve A p₀ q₀ ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [torusLink_def]
    have hgcd : Int.gcd ((m : ℤ) * p₀) ((m : ℤ) * q₀) = m := by
      rw [Int.gcd_mul_left, hcop, mul_one, Int.natAbs_natCast]
    have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    rw [hgcd, Int.mul_ediv_cancel_left _ hmZ, Int.mul_ediv_cancel_left _ hmZ]

/-- $\mathrm{SL}(2, \mathbb{Z})$ equivariance of torus links on $\Sigma_{1,1}$. -/
@[simp]
theorem sl2Act_torusLink (A : Rˣ) (γ : SL(2, ℤ)) (p q : ℤ) :
    sl2Act (R := R) A γ (torusLink A p q) =
      torusLink A
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) := by
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop₁ := gcd_sl2_eq_one γ (coprime_div_gcd h0)
    have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    set p₁ : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q₀
    set q₁ : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p₀ + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q₀
    have heq1 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q =
        (g : ℤ) * p₁ := by rw [← hp, ← hq]; dsimp [p₁]; ring
    have heq2 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q =
        (g : ℤ) * q₁ := by rw [← hp, ← hq]; dsimp [q₁]; ring
    rw [torusLink_def, map_pow, sl2Act_torusCurve, heq1, heq2,
      torusLink_mul_of_coprime_pow A hcop₁ g]

/-- Every torus link $\binom{p}{q}$ lies in `coordSpan A p.natAbs q.natAbs`. -/
theorem torusLink_mem_coordSpan (A : Rˣ) (p q : ℤ) :
    torusLink (R := R) A p q ∈ coordSpan A p.natAbs q.natAbs := by
  rw [torusLink_def]
  set g : ℕ := Int.gcd p q
  set p₀ : ℤ := p / (g : ℤ)
  set q₀ : ℤ := q / (g : ℤ)
  have hpow := coordSpan_pow A (torusCurve_mem_coordSpan A p₀ q₀) g
  have hp_abs : g * p₀.natAbs = p.natAbs := by
    have hp := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    calc g * p₀.natAbs = ((g : ℤ) * p₀).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ = p.natAbs := by rw [hp]
  have hq_abs : g * q₀.natAbs = q.natAbs := by
    have hq := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    calc g * q₀.natAbs = ((g : ℤ) * q₀).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ = q.natAbs := by rw [hq]
  rwa [hp_abs, hq_abs] at hpow

/-- Parallel torus links indexed by canonical half-plane slopes $s_1, s_2 \in H$ with
$s_1.p \cdot s_2.q - s_2.p \cdot s_1.q = 0$ multiply by adding slopes (disjoint union of parallel
components). -/
theorem torusLink_mul_of_det_zero (A : Rˣ) {s₁ s₂ : HalfPlane}
    (hdet : s₁.p * s₂.q - s₂.p * s₁.q = 0) :
    torusLink (R := R) A s₁.p s₁.q * torusLink A s₂.p s₂.q =
      torusLink A (s₁.p + s₂.p) (s₁.q + s₂.q) := by
  by_cases hs₁ : s₁ = HalfPlane.zero
  · subst hs₁; simp
  · by_cases hs₂ : s₂ = HalfPlane.zero
    · subst hs₂; simp
    · have hne₁ : ¬(s₁.p = 0 ∧ s₁.q = 0) := fun h ↦ hs₁ (by ext <;> simp [h.1, h.2])
      have hne₂ : ¬(s₂.p = 0 ∧ s₂.q = 0) := fun h ↦ hs₂ (by ext <;> simp [h.1, h.2])
      set g₁ : ℕ := Int.gcd s₁.p s₁.q
      set g₂ : ℕ := Int.gcd s₂.p s₂.q
      set p₀ : ℤ := s₁.p / (g₁ : ℤ)
      set q₀ : ℤ := s₁.q / (g₁ : ℤ)
      set r₀ : ℤ := s₂.p / (g₂ : ℤ)
      set s₀ : ℤ := s₂.q / (g₂ : ℤ)
      have hg₁ : (g₁ : ℤ) ≠ 0 := by exact_mod_cast mt Int.gcd_eq_zero_iff.mp hne₁
      have hg₂ : (g₂ : ℤ) ≠ 0 := by exact_mod_cast mt Int.gcd_eq_zero_iff.mp hne₂
      have hp : (g₁ : ℤ) * p₀ = s₁.p := Int.mul_ediv_cancel' (Int.gcd_dvd_left s₁.p s₁.q)
      have hq : (g₁ : ℤ) * q₀ = s₁.q := Int.mul_ediv_cancel' (Int.gcd_dvd_right s₁.p s₁.q)
      have hr : (g₂ : ℤ) * r₀ = s₂.p := Int.mul_ediv_cancel' (Int.gcd_dvd_left s₂.p s₂.q)
      have hs : (g₂ : ℤ) * s₀ = s₂.q := Int.mul_ediv_cancel' (Int.gcd_dvd_right s₂.p s₂.q)
      have hcop₁ : Int.gcd p₀ q₀ = 1 := coprime_div_gcd hne₁
      have hcop₂ : Int.gcd r₀ s₀ = 1 := coprime_div_gcd hne₂
      have hdet0 : p₀ * s₀ - r₀ * q₀ = 0 := by
        have hm : ((g₁ : ℤ) * (g₂ : ℤ)) * (p₀ * s₀ - r₀ * q₀) = 0 := by
          calc ((g₁ : ℤ) * (g₂ : ℤ)) * (p₀ * s₀ - r₀ * q₀)
              = ((g₁ : ℤ) * p₀) * ((g₂ : ℤ) * s₀) - ((g₂ : ℤ) * r₀) * ((g₁ : ℤ) * q₀) := by ring
            _ = s₁.p * s₂.q - s₂.p * s₁.q := by rw [hp, hq, hr, hs]
            _ = 0 := hdet
        exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hg₁ hg₂)
      have hbez := Int.gcd_eq_gcd_ab r₀ s₀
      rw [hcop₂, Nat.cast_one] at hbez
      set k : ℤ := r₀.gcdA s₀ * p₀ + r₀.gcdB s₀ * q₀
      have hk_p : p₀ = k * r₀ := by
        calc p₀ = p₀ * (r₀ * r₀.gcdA s₀ + s₀ * r₀.gcdB s₀) := by rw [← hbez, mul_one]
          _ = k * r₀ + r₀.gcdB s₀ * (p₀ * s₀ - r₀ * q₀) := by dsimp [k]; ring
          _ = k * r₀ := by rw [hdet0, mul_zero, add_zero]
      have hk_q : q₀ = k * s₀ := by
        calc q₀ = q₀ * (r₀ * r₀.gcdA s₀ + s₀ * r₀.gcdB s₀) := by rw [← hbez, mul_one]
          _ = k * s₀ - r₀.gcdA s₀ * (p₀ * s₀ - r₀ * q₀) := by dsimp [k]; ring
          _ = k * s₀ := by rw [hdet0, mul_zero, sub_zero]
      have hk_abs : k.natAbs = 1 := by
        have hd : k.natAbs ∣ Int.gcd p₀ q₀ :=
          Int.dvd_gcd (Int.natAbs_dvd.mpr ⟨r₀, hk_p⟩) (Int.natAbs_dvd.mpr ⟨s₀, hk_q⟩)
        rw [hcop₁] at hd; exact Nat.dvd_one.mp hd
      have hhp₁ := (isHalfPlane_iff p₀ q₀).mp (isHalfPlane_div_gcd hs₁)
      have hhp₂ := (isHalfPlane_iff r₀ s₀).mp (isHalfPlane_div_gcd hs₂)
      have heq_prim : r₀ = p₀ ∧ s₀ = q₀ := by
        rcases Int.natAbs_eq k with hk | hk
        · rw [hk_abs, Nat.cast_one] at hk; rw [hk, one_mul] at hk_p hk_q
          exact ⟨hk_p.symm, hk_q.symm⟩
        · rw [hk_abs, Nat.cast_one] at hk; rw [hk, neg_one_mul] at hk_p hk_q
          have hp00 : p₀ = 0 ∧ q₀ = 0 := by omega
          rw [hp00.1, hp00.2] at hcop₁; simp at hcop₁
      rw [← hp, ← hq, ← hr, ← hs, heq_prim.1, heq_prim.2,
        torusLink_mul_of_coprime_pow A hcop₁ g₁, torusLink_mul_of_coprime_pow A hcop₁ g₂, ← pow_add,
        show (g₁ : ℤ) * p₀ + (g₂ : ℤ) * p₀ = ((g₁ + g₂ : ℕ) : ℤ) * p₀ by push_cast; ring,
        show (g₁ : ℤ) * q₀ + (g₂ : ℤ) * q₀ = ((g₁ + g₂ : ℕ) : ℤ) * q₀ by push_cast; ring,
        torusLink_mul_of_coprime_pow A hcop₁ (g₁ + g₂)]

/-- A multicurve $\partial^k \binom{p}{q}$ on the one-hole torus $\Sigma_{1,1}$, uniquely
represented by its peripheral component count $k \in \mathbb{N}$ and canonical half-plane
torus-link slope $(p, q) \in H$. -/
@[ext]
structure Multicurve where
  /-- Number of parallel copies of the boundary-parallel peripheral loop $\partial$. -/
  peripheralCount : ℕ
  /-- Canonical half-plane slope $(p, q) \in H$ of the $(p, q)$-torus link part. -/
  slope : HalfPlane
  deriving DecidableEq

/-- The empty multicurve $\emptyset = \partial^0 \binom{0}{0}$. -/
def Multicurve.empty : Multicurve := ⟨0, HalfPlane.zero⟩

/-- Pure peripheral multicurve $\partial^k$. -/
def Multicurve.peripheral (k : ℕ) : Multicurve := ⟨k, HalfPlane.zero⟩

/-- Pure $(p, q)$-torus link multicurve $\binom{p}{q}$. -/
def Multicurve.ofTorusLink (p q : ℤ) : Multicurve := ⟨0, HalfPlane.toHalfPlane p q⟩

/-- Evaluation of a multicurve $m = \partial^k \binom{p}{q}$ in `PuncturedTorusSkein R A`. -/
noncomputable def Multicurve.toSkein (A : Rˣ) (m : Multicurve) : PuncturedTorusSkein R A :=
  boundaryLoop A ^ m.peripheralCount * torusLink A m.slope.p m.slope.q

theorem Multicurve.toSkein_def (A : Rˣ) (m : Multicurve) :
    m.toSkein (R := R) A =
      boundaryLoop A ^ m.peripheralCount * torusLink A m.slope.p m.slope.q := by
  rw [Multicurve.toSkein]

@[simp]
theorem Multicurve.toSkein_empty (A : Rˣ) : Multicurve.empty.toSkein (R := R) A = 1 := by
  simp [Multicurve.toSkein_def, Multicurve.empty]

@[simp]
theorem Multicurve.toSkein_peripheral (A : Rˣ) (k : ℕ) :
    (Multicurve.peripheral k).toSkein (R := R) A = boundaryLoop A ^ k := by
  simp [Multicurve.toSkein_def, Multicurve.peripheral]

@[simp]
theorem Multicurve.toSkein_ofTorusLink (A : Rˣ) (p q : ℤ) :
    (Multicurve.ofTorusLink p q).toSkein (R := R) A = torusLink A p q := by
  rw [Multicurve.toSkein_def, Multicurve.ofTorusLink, pow_zero, one_mul]
  rcases halfPlane_toHalfPlane_cases_mc p q with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only; rw [h1, h2]
  · dsimp only; rw [h1, h2, torusLink_neg]

/-- Geometric intersection (crossing) number $i(m, m') = |p s - r q|$ between two multicurves on
$\Sigma_{1,1}$. -/
def Multicurve.intersectionNumber (m m' : Multicurve) : ℕ :=
  (m.slope.p * m'.slope.q - m'.slope.p * m.slope.q).natAbs

theorem Multicurve.intersectionNumber_def (m m' : Multicurve) :
    m.intersectionNumber m' = (m.slope.p * m'.slope.q - m'.slope.p * m.slope.q).natAbs := by
  rw [Multicurve.intersectionNumber]

theorem Multicurve.intersectionNumber_comm (m m' : Multicurve) :
    m.intersectionNumber m' = m'.intersectionNumber m := by
  rw [Multicurve.intersectionNumber_def, Multicurve.intersectionNumber_def,
    show m'.slope.p * m.slope.q - m.slope.p * m'.slope.q =
      -(m.slope.p * m'.slope.q - m'.slope.p * m.slope.q) by ring, Int.natAbs_neg]

@[simp]
theorem Multicurve.intersectionNumber_empty_left (m : Multicurve) :
    Multicurve.empty.intersectionNumber m = 0 := by
  rw [Multicurve.intersectionNumber_def, Multicurve.empty]
  have h : (HalfPlane.zero.p * m.slope.q - m.slope.p * HalfPlane.zero.q) = 0 := by simp
  rw [h, Int.natAbs_zero]

@[simp]
theorem Multicurve.intersectionNumber_peripheral_left (k : ℕ) (m : Multicurve) :
    (Multicurve.peripheral k).intersectionNumber m = 0 := by
  rw [Multicurve.intersectionNumber_def, Multicurve.peripheral]
  have h : (HalfPlane.zero.p * m.slope.q - m.slope.p * HalfPlane.zero.q) = 0 := by simp
  rw [h, Int.natAbs_zero]

@[simp]
theorem Multicurve.intersectionNumber_ofTorusLink (p q r s : ℤ) :
    (Multicurve.ofTorusLink p q).intersectionNumber (Multicurve.ofTorusLink r s) =
      (p * s - r * q).natAbs := by
  rw [Multicurve.intersectionNumber_def, Multicurve.ofTorusLink, Multicurve.ofTorusLink]
  dsimp only
  rcases halfPlane_toHalfPlane_cases_mc p q with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    rcases halfPlane_toHalfPlane_cases_mc r s with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;>
    rw [hp, hq, hr, hs]
  · rw [show p * -s - -r * q = -(p * s - r * q) by ring, Int.natAbs_neg]
  · rw [show -p * s - r * -q = -(p * s - r * q) by ring, Int.natAbs_neg]
  · rw [show -p * -s - -r * -q = p * s - r * q by ring]

end TorusLinks

/-! ### 2. Division-Free Chebyshev $T' \leftrightarrow$ Power Conversions Over Any `CommRing` -/

/-- Modified Chebyshev polynomial $T'_n(X) \in R[X]$, equal to $1$ for $n = 0$ and $C_R(n)$ for
$n \ge 1$. -/
noncomputable def chebyshevCPrime (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  if n = 0 then 1 else Polynomial.Chebyshev.C R n

theorem chebyshevCPrime_def (R : Type*) [CommRing R] (n : ℕ) :
    chebyshevCPrime R n = if n = 0 then 1 else Polynomial.Chebyshev.C R n := by
  rw [chebyshevCPrime]

@[simp]
theorem chebyshevCPrime_zero (R : Type*) [CommRing R] : chebyshevCPrime R 0 = 1 := by
  simp [chebyshevCPrime_def]

theorem chebyshevCPrime_of_ne_zero (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    chebyshevCPrime R n = Polynomial.Chebyshev.C R n := by
  rw [chebyshevCPrime_def, ite_eq_right hn]

private lemma two_mul_X_pow_eq_sum_C (d : ℕ) :
    (2 : ℤ[X]) * X ^ d =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ ((d : ℤ) - 2 * (j : ℤ)) := by
  induction d with
  | zero => simp [Polynomial.Chebyshev.C_zero]
  | succ d ih =>
    have hmul : (2 : ℤ[X]) * X ^ (d + 1) = ((2 : ℤ[X]) * X ^ d) * Polynomial.Chebyshev.C ℤ 1 := by
      rw [Polynomial.Chebyshev.C_one, pow_succ, mul_assoc]
    rw [hmul, ih, Finset.sum_mul]
    have hstep : ∀ j : ℕ,
        (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ ((d : ℤ) - 2 * (j : ℤ)) *
          Polynomial.Chebyshev.C ℤ 1 =
        (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) +
        (d.choose j : ℤ[X]) *
          Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := fun j ↦ by
      rw [mul_assoc, Polynomial.Chebyshev.C_mul_C, mul_add]
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j ↦
        (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * (j : ℤ))) d,
      Finset.sum_range_succ (fun j ↦
        (d.choose j : ℤ[X]) *
          Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) d]
    have hcomb :
        (∑ j ∈ Finset.range d,
          (d.choose (j + 1) : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
        (∑ j ∈ Finset.range d,
          (d.choose j : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
        ∑ j ∈ Finset.range d,
          ((d + 1).choose (j + 1) : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, add_comm (d.choose (j + 1) : ℤ[X]), ← Nat.cast_add,
        ← Nat.choose_succ_succ d j]
    have hrhs :
        ∑ j ∈ Finset.range (d + 2),
          ((d + 1).choose j : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
        (∑ j ∈ Finset.range d,
          ((d + 1).choose (j + 1) : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) +
        ((d + 1).choose (d + 1) : ℤ[X]) *
          Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) +
        ((d + 1).choose 0 : ℤ[X]) *
          Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * (0 : ℤ)) := by
      rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d, Nat.cast_zero]
    rw [hrhs]
    have h1 := congr_arg
      (· + ((d + 1).choose (d + 1) : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) +
           ((d + 1).choose 0 : ℤ[X]) *
            Polynomial.Chebyshev.C ℤ (((d + 1 : ℕ) : ℤ) - 2 * (0 : ℤ))) hcomb
    rw [← h1]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero]
    abel

private lemma two_mul_sum_chebyshevCPrime_Z (d : ℕ) :
    (2 : ℤ[X]) * ∑ j ∈ Finset.range (d / 2 + 1),
        (d.choose j : ℤ[X]) * chebyshevCPrime ℤ (d - 2 * j) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ ((d : ℤ) - 2 * (j : ℤ)) := by
  let f : ℕ → ℤ[X] := fun j ↦
    (d.choose j : ℤ[X]) * Polynomial.Chebyshev.C ℤ ((d : ℤ) - 2 * (j : ℤ))
  have hf_symm : ∀ j ≤ d, f (d - j) = f j := fun j hj ↦ by
    dsimp only [f]
    rw [Nat.choose_symm hj,
      show (d : ℤ) - 2 * ((d - j : ℕ) : ℤ) = -((d : ℤ) - 2 * (j : ℤ)) by omega,
      Polynomial.Chebyshev.C_neg]
  set m : ℕ := d / 2
  rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod
  · have hd : d = 2 * m := by have := Nat.div_add_mod d 2; omega
    have hsplit : ∑ j ∈ Finset.range (d + 1), f j =
        (∑ j ∈ Finset.range m, f j) + f m + (∑ j ∈ Finset.range m, f j) := by
      rw [show d + 1 = (m + 1) + m by omega, Finset.sum_range_add f (m + 1) m,
        Finset.sum_range_succ f m, ← Finset.sum_range_reflect (fun k ↦ f (m + 1 + k)) m]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m + 1 + (m - 1 - j) = d - j by omega, hf_symm j (by omega)]
    rw [hsplit, Finset.sum_range_succ, mul_add]
    have hlow : ∑ j ∈ Finset.range m, (d.choose j : ℤ[X]) * chebyshevCPrime ℤ (d - 2 * j) =
        ∑ j ∈ Finset.range m, f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [chebyshevCPrime_of_ne_zero ℤ (by omega)]
      dsimp only [f]
      rw [show ((d - 2 * j : ℕ) : ℤ) = (d : ℤ) - 2 * (j : ℤ) by omega]
    have hmid : (2 : ℤ[X]) * ((d.choose m : ℤ[X]) * chebyshevCPrime ℤ (d - 2 * m)) = f m := by
      rw [show d - 2 * m = 0 by omega, chebyshevCPrime_zero, mul_one]
      dsimp only [f]
      rw [show (d : ℤ) - 2 * (m : ℤ) = 0 by omega, Polynomial.Chebyshev.C_zero, mul_comm (2 : ℤ[X])]
    rw [hlow, hmid, two_mul]; abel
  · have hd : d = 2 * m + 1 := by have := Nat.div_add_mod d 2; omega
    have hsplit : ∑ j ∈ Finset.range (d + 1), f j =
        (∑ j ∈ Finset.range (m + 1), f j) + (∑ j ∈ Finset.range (m + 1), f j) := by
      rw [show d + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add f (m + 1) (m + 1),
        ← Finset.sum_range_reflect (fun k ↦ f (m + 1 + k)) (m + 1)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      rw [show m + 1 + (m + 1 - 1 - j) = d - j by omega, hf_symm j (by omega)]
    have hlow : ∑ j ∈ Finset.range (m + 1), (d.choose j : ℤ[X]) * chebyshevCPrime ℤ (d - 2 * j) =
        ∑ j ∈ Finset.range (m + 1), f j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      rw [chebyshevCPrime_of_ne_zero ℤ (by omega)]
      dsimp only [f]
      rw [show ((d - 2 * j : ℕ) : ℤ) = (d : ℤ) - 2 * (j : ℤ) by omega]
    rw [hsplit, hlow, two_mul]

/-- Exact division-free expansion $X^d = \sum_{j=0}^{\lfloor d / 2 \rfloor} \binom{d}{j}
T'_{d - 2j}(X)$ in $R[X]$ over any commutative ring $R$. -/
theorem X_pow_eq_sum_chebyshevCPrime (R : Type*) [CommRing R] (d : ℕ) :
    (X : R[X]) ^ d =
      ∑ j ∈ Finset.range (d / 2 + 1), (d.choose j : R[X]) * chebyshevCPrime R (d - 2 * j) := by
  have hZ : (X : ℤ[X]) ^ d =
      ∑ j ∈ Finset.range (d / 2 + 1), (d.choose j : ℤ[X]) * chebyshevCPrime ℤ (d - 2 * j) := by
    have h2 := (two_mul_X_pow_eq_sum_C d).trans (two_mul_sum_chebyshevCPrime_Z d).symm
    ext n
    have hn := congr_arg (fun p : ℤ[X] ↦ p.coeff n) h2
    simp only [← Polynomial.C_ofNat, Polynomial.coeff_C_mul] at hn
    omega
  have hmap := congr_arg (Polynomial.map (Int.castRingHom R)) hZ
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_natCast]
  congr 1
  by_cases h0 : d - 2 * j = 0
  · rw [h0, chebyshevCPrime_zero, chebyshevCPrime_zero, Polynomial.map_one]
  · rw [chebyshevCPrime_of_ne_zero _ h0, chebyshevCPrime_of_ne_zero _ h0,
      Polynomial.Chebyshev.map_C]

section ChebyshevEval

variable {R : Type*} [CommRing R]

/-- Evaluation form of `X_pow_eq_sum_chebyshevCPrime` in any $R$-algebra $B$. -/
theorem pow_eq_sum_chebyshevCPrime {B : Type*} [Ring B] [Algebra R B] (x : B) (d : ℕ) :
    x ^ d =
      ∑ j ∈ Finset.range (d / 2 + 1),
        (d.choose j : R) • Polynomial.aeval x (chebyshevCPrime R (d - 2 * j)) := by
  have h := congr_arg (Polynomial.aeval x) (X_pow_eq_sum_chebyshevCPrime R d)
  rw [map_pow, Polynomial.aeval_X, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Exact expansion of any $(p, q)$-torus link into modified Chebyshev curves
$\binom{\cdot}{\cdot}_{T'}$:
$\binom{p}{q} = \sum_{j = 0}^{\lfloor g / 2 \rfloor} \binom{g}{j}
\binom{(g - 2j) p_0}{(g - 2j) q_0}_{T'}$
where $g = \gcd(p, q)$ and $(p_0, q_0) = (p / g, q / g)$. -/
theorem torusLink_eq_sum_torusCurvePrime (A : Rˣ) (p q : ℤ) :
    let g : ℕ := Int.gcd p q
    let p₀ : ℤ := p / (g : ℤ)
    let q₀ : ℤ := q / (g : ℤ)
    torusLink (R := R) A p q =
      ∑ j ∈ Finset.range (g / 2 + 1),
        (g.choose j : R) •
          torusCurvePrime A (((g - 2 * j : ℕ) : ℤ) * p₀) (((g - 2 * j : ℕ) : ℤ) * q₀) := by
  dsimp only
  by_cases h0 : p = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · set g : ℕ := Int.gcd p q
    set p₀ : ℤ := p / (g : ℤ)
    set q₀ : ℤ := q / (g : ℤ)
    have hcop : Int.gcd p₀ q₀ = 1 := coprime_div_gcd h0
    have hpq₀_ne : p₀ ≠ 0 ∨ q₀ ≠ 0 := by
      by_contra hc; push Not at hc; rw [hc.1, hc.2] at hcop; simp at hcop
    rw [torusLink_def, pow_eq_sum_chebyshevCPrime (R := R) (torusCurve A p₀ q₀) g]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    by_cases ha0 : g - 2 * j = 0
    · rw [ha0, chebyshevCPrime_zero, map_one, Nat.cast_zero, zero_mul, zero_mul,
        torusCurvePrime_zero_zero]
    · rw [chebyshevCPrime_of_ne_zero R ha0, aeval_chebyshev_C_torusCurve]
      have haZ : ((g - 2 * j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ha0
      have hne' : ((g - 2 * j : ℕ) : ℤ) * p₀ ≠ 0 ∨ ((g - 2 * j : ℕ) : ℤ) * q₀ ≠ 0 :=
        hpq₀_ne.imp (mul_ne_zero haZ) (mul_ne_zero haZ)
      rw [torusCurvePrime_of_ne hne']

end ChebyshevEval

/-- Degree bound $\deg C_R(n) \le n$ for the Chebyshev polynomials $C_R(n)$ ($n \in \mathbb{N}$). -/
theorem natDegree_chebyshev_C_le (R : Type*) [CommRing R] (n : ℕ) :
    (Polynomial.Chebyshev.C R (n : ℤ)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [Nat.cast_zero, Polynomial.Chebyshev.C_zero, ← Polynomial.C_ofNat]
      simp
    · rw [Nat.cast_one, Polynomial.Chebyshev.C_one]; exact Polynomial.natDegree_X_le
    · rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.C_add_two]
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ ((ih k (by omega)).trans (by omega)))
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 := ih (k + 1) (by omega)
      have hX := Polynomial.natDegree_X_le (R := R)
      rw [Nat.cast_add, Nat.cast_one] at h1
      omega

section TorusCurveLink

variable {R : Type*} [CommRing R]

/-- Inverse expansion of any nonzero Chebyshev curve $\binom{p}{q}_T$ into parallel torus links:
$\binom{p}{q}_T = \sum_{m=0}^g \mathrm{coeff}_m(C_R(g)) \cdot \binom{m p_0}{m q_0}$ where
$g = \gcd(p, q)$ and $(p_0, q_0) = (p / g, q / g)$. -/
theorem torusCurve_eq_sum_torusLink (A : Rˣ) {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    let g : ℕ := Int.gcd p q
    let p₀ : ℤ := p / (g : ℤ)
    let q₀ : ℤ := q / (g : ℤ)
    torusCurve (R := R) A p q =
      ∑ m ∈ Finset.range (g + 1),
        (Polynomial.Chebyshev.C R (g : ℤ)).coeff m • torusLink A ((m : ℤ) * p₀) ((m : ℤ) * q₀) := by
  dsimp only
  have hne : ¬(p = 0 ∧ q = 0) := by tauto
  set g : ℕ := Int.gcd p q
  set p₀ : ℤ := p / (g : ℤ)
  set q₀ : ℤ := q / (g : ℤ)
  have hcop : Int.gcd p₀ q₀ = 1 := coprime_div_gcd hne
  have hp : (g : ℤ) * p₀ = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq : (g : ℤ) * q₀ = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  have hcurve : torusCurve (R := R) A p q =
      Polynomial.aeval (torusCurve A p₀ q₀) (Polynomial.Chebyshev.C R (g : ℤ)) := by
    rw [aeval_chebyshev_C_torusCurve, hp, hq]
  rw [hcurve, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_chebyshev_C_le R g))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [torusLink_mul_of_coprime_pow A hcop m]

end TorusCurveLink

/-! ### 3. Multicurve Basis $\mathcal{M}$, `MCoords`, and Basis Conversions -/

/-- Finitely supported coordinate vectors in the multicurve family $\mathcal{M}$ indexed by
$\mathbb{N} \times H$. -/
abbrev MCoords (R : Type*) [CommRing R] :=
  (ℕ × HalfPlane) →₀ R

section MulticurveCoords

variable {R : Type*} [CommRing R]

/-- Multicurve family element $\mathcal{M}(k, s) = \partial^k \binom{s.p}{s.q} \in
K_A(\Sigma_{1,1})$. -/
noncomputable def mBasisElem (A : Rˣ) (idx : ℕ × HalfPlane) : PuncturedTorusSkein R A :=
  boundaryLoop A ^ idx.1 * torusLink A idx.2.p idx.2.q

theorem mBasisElem_def (A : Rˣ) (idx : ℕ × HalfPlane) :
    mBasisElem (R := R) A idx = boundaryLoop A ^ idx.1 * torusLink A idx.2.p idx.2.q := by
  rw [mBasisElem]

theorem mBasisElem_eq_toSkein (A : Rˣ) (idx : ℕ × HalfPlane) :
    mBasisElem (R := R) A idx = (Multicurve.mk idx.1 idx.2).toSkein A := by
  rw [mBasisElem_def, Multicurve.toSkein_def]

/-- Evaluation of multicurve coordinates `MCoords R` into `PuncturedTorusSkein R A`. -/
noncomputable def evalM (A : Rˣ) (c : MCoords R) : PuncturedTorusSkein R A :=
  c.sum fun idx r ↦ r • mBasisElem A idx

theorem evalM_def (A : Rˣ) (c : MCoords R) :
    evalM (R := R) A c = c.sum fun idx r ↦ r • mBasisElem A idx := by
  rw [evalM]

@[simp]
theorem evalM_zero (A : Rˣ) : evalM (R := R) A 0 = 0 := by
  simp [evalM_def]

@[simp]
theorem evalM_add (A : Rˣ) (c₁ c₂ : MCoords R) :
    evalM (R := R) A (c₁ + c₂) = evalM A c₁ + evalM A c₂ := by
  rw [evalM_def, evalM_def, evalM_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)

@[simp]
theorem evalM_smul (A : Rˣ) (r : R) (c : MCoords R) :
    evalM (R := R) A (r • c) = r • evalM A c := by
  rw [evalM_def, evalM_def, Finsupp.smul_sum, Finsupp.sum_of_support_subset (r • c)
    Finsupp.support_smul (fun idx s ↦ s • mBasisElem A idx) (fun _ _ ↦ zero_smul R _),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, mul_smul]

@[simp]
theorem evalM_single (A : Rˣ) (idx : ℕ × HalfPlane) (r : R) :
    evalM (R := R) A (Finsupp.single idx r) = r • mBasisElem A idx := by
  rw [evalM_def]
  exact Finsupp.sum_single_index (h := fun idx r ↦ r • mBasisElem A idx) (zero_smul R _)

private lemma evalM_mapDomain (A : Rˣ) (f : ℕ × HalfPlane → ℕ × HalfPlane) (c : MCoords R) :
    evalM (R := R) A (c.mapDomain f) = c.sum fun idx r ↦ r • mBasisElem A (f idx) := by
  rw [evalM_def]
  exact Finsupp.sum_mapDomain_index (h := fun idx r ↦ r • mBasisElem A idx)
    (fun _ ↦ zero_smul R _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)

private lemma finsupp_finset_sum_apply_mc {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

/-- Linearity of `evalM` across finite sums. -/
theorem evalM_finset_sum {ι : Type*} (A : Rˣ) (s : Finset ι) (f : ι → MCoords R) :
    evalM (R := R) A (∑ i ∈ s, f i) = ∑ i ∈ s, evalM A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalM_add, ih, Finset.sum_insert hi]

/-- Linearity of `evalMT` across finite sums. -/
theorem evalMT_finset_sum {ι : Type*} (A : Rˣ) (s : Finset ι) (f : ι → MTCoords R) :
    evalMT (R := R) A (∑ i ∈ s, f i) = ∑ i ∈ s, evalMT A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalMT_add, ih, Finset.sum_insert hi]

private lemma algebra_add_smul_one_pow {B : Type*} [Ring B] [Algebra R B] (u : B) (α : R) (k : ℕ) :
    (u + α • (1 : B)) ^ k =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * α ^ (k - i)) • u ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hstep : ∀ i : ℕ,
        (((k.choose i : R) * α ^ (k - i)) • u ^ i) * (u + α • (1 : B)) =
          ((k.choose i : R) * α ^ (k - i)) • u ^ (i + 1) +
          ((k.choose i : R) * α ^ (k - i + 1)) • u ^ i := fun i ↦ by
      rw [mul_add, smul_mul_assoc, ← pow_succ, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul,
        mul_assoc, ← pow_succ]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun i ↦ ((k.choose i : R) * α ^ (k - i)) • u ^ (i + 1)) k,
      Finset.sum_range_succ' (fun i ↦ ((k.choose i : R) * α ^ (k - i + 1)) • u ^ i) k]
    have hcomb :
        (∑ i ∈ Finset.range k, ((k.choose i : R) * α ^ (k - i)) • u ^ (i + 1)) +
        (∑ i ∈ Finset.range k, ((k.choose (i + 1) : R) * α ^ (k - (i + 1) + 1)) • u ^ (i + 1)) =
        ∑ i ∈ Finset.range k,
          (((k + 1).choose (i + 1) : R) * α ^ (k + 1 - (i + 1))) • u ^ (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [show k - (i + 1) + 1 = k - i by omega, show k + 1 - (i + 1) = k - i by omega,
        ← add_smul, ← add_mul, Nat.choose_succ_succ k i, Nat.cast_add]
    have hrhs :
        ∑ i ∈ Finset.range (k + 2), (((k + 1).choose i : R) * α ^ (k + 1 - i)) • u ^ i =
        (∑ i ∈ Finset.range k,
          (((k + 1).choose (i + 1) : R) * α ^ (k + 1 - (i + 1))) • u ^ (i + 1)) +
        (((k + 1).choose (k + 1) : R) * α ^ (k + 1 - (k + 1))) • u ^ (k + 1) +
        (((k + 1).choose 0 : R) * α ^ (k + 1 - 0)) • u ^ 0 := by
      rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
    rw [hrhs]
    have h1 := congr_arg
      (· + (((k + 1).choose (k + 1) : R) * α ^ (k + 1 - (k + 1))) • u ^ (k + 1) +
           (((k + 1).choose 0 : R) * α ^ (k + 1 - 0)) • u ^ 0) hcomb
    rw [← h1]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
    abel

/-- Conversion of a single $\mathcal{M}_T$-basis index $(k, s)$ into $\mathcal{M}$-coordinates. -/
noncomputable def singleMTToMCoords (A : Rˣ) (idx : ℕ × HalfPlane) : MCoords R :=
  let k := idx.1
  let s := idx.2
  let α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  if s = HalfPlane.zero then
    ∑ i ∈ Finset.range (k + 1),
      Finsupp.single (i, HalfPlane.zero) ((k.choose i : R) * α ^ (k - i))
  else
    let g : ℕ := Int.gcd s.p s.q
    let p₀ : ℤ := s.p / (g : ℤ)
    let q₀ : ℤ := s.q / (g : ℤ)
    ∑ i ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (g + 1),
      Finsupp.single (i, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀))
        (((k.choose i : R) * α ^ (k - i)) * (Polynomial.Chebyshev.C R (g : ℤ)).coeff m)

/-- Coordinate conversion $\mathcal{M}_T \to \mathcal{M}$ (`MTCoords R → MCoords R`). -/
noncomputable def mtToMCoords (A : Rˣ) (c : MTCoords R) : MCoords R :=
  c.sum fun idx r ↦ r • singleMTToMCoords A idx

/-- Correctness of `mtToMCoords`: preserves the evaluated skein element in `PuncturedTorusSkein`. -/
theorem evalM_mtToMCoords (A : Rˣ) (c : MTCoords R) :
    evalM (R := R) A (mtToMCoords A c) = evalMT A c := by
  rw [mtToMCoords, Finsupp.sum, evalM_finset_sum, evalMT_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [evalM_smul]; congr 1
  rcases idx with ⟨k, s⟩
  rw [singleMTToMCoords]
  dsimp only
  set α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  have heta_pow : eta (R := R) A ^ k =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * α ^ (k - i)) • boundaryLoop A ^ i := by
    rw [eta_def]; exact algebra_add_smul_one_pow (boundaryLoop A) α k
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [ite_eq_left rfl, evalM_finset_sum, mtBasisElem_zero_slope, heta_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalM_single, mBasisElem_def, HalfPlane.zero_p, HalfPlane.zero_q, torusLink_zero_zero,
      mul_one]
  · rw [ite_eq_right hs, evalM_finset_sum, mtBasisElem_of_ne_zero A k hs, heta_pow]
    have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra hc; push Not at hc; exact hs (by ext <;> simp [hc.1, hc.2])
    rw [torusCurve_eq_sum_torusLink A hne, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalM_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalM_single, mBasisElem_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 2
    rcases halfPlane_toHalfPlane_cases_mc
        ((m : ℤ) * (s.p / (Int.gcd s.p s.q : ℤ)))
        ((m : ℤ) * (s.q / (Int.gcd s.p s.q : ℤ))) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, torusLink_neg]

/-- Conversion of a single multicurve index $(k, s)$ into $\mathcal{M}_T$-coordinates. -/
noncomputable def singleMToMTCoords (A : Rˣ) (idx : ℕ × HalfPlane) : MTCoords R :=
  let k := idx.1
  let s := idx.2
  let α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  let g : ℕ := Int.gcd s.p s.q
  let p₀ : ℤ := s.p / (g : ℤ)
  let q₀ : ℤ := s.q / (g : ℤ)
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (g / 2 + 1),
    let a : ℕ := g - 2 * j
    Finsupp.single (i, HalfPlane.toHalfPlane ((a : ℤ) * p₀) ((a : ℤ) * q₀))
      (((k.choose i : R) * (-α) ^ (k - i)) * (g.choose j : R))

/-- Coordinate conversion $\mathcal{M} \to \mathcal{M}_T$ (`MCoords R → MTCoords R`). -/
noncomputable def mToMTCoords (A : Rˣ) (c : MCoords R) : MTCoords R :=
  c.sum fun idx r ↦ r • singleMToMTCoords A idx

/-- Correctness of `mToMTCoords`: preserves the evaluated skein element in `PuncturedTorusSkein`. -/
theorem evalMT_mToMTCoords (A : Rˣ) (c : MCoords R) :
    evalMT (R := R) A (mToMTCoords A c) = evalM A c := by
  rw [mToMTCoords, Finsupp.sum, evalMT_finset_sum, evalM_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [evalMT_smul]; congr 1
  rcases idx with ⟨k, s⟩
  rw [singleMToMTCoords, evalMT_finset_sum, mBasisElem_def]
  dsimp only
  set α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  have hbd_eq : boundaryLoop (R := R) A = eta A + (-α) • 1 := by
    rw [eta_def, neg_smul, add_assoc, add_neg_cancel, add_zero]
  have hbd_pow : boundaryLoop (R := R) A ^ k =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : R) * (-α) ^ (k - i)) • eta A ^ i := by
    rw [hbd_eq]; exact algebra_add_smul_one_pow (eta A) (-α) k
  rw [hbd_pow, torusLink_eq_sum_torusCurvePrime A s.p s.q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalMT_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalMT_single, mtBasisElem_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  rcases halfPlane_toHalfPlane_cases_mc
      (((Int.gcd s.p s.q - 2 * j : ℕ) : ℤ) * (s.p / (Int.gcd s.p s.q : ℤ)))
      (((Int.gcd s.p s.q - 2 * j : ℕ) : ℤ) * (s.q / (Int.gcd s.p s.q : ℤ))) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, torusCurvePrime_neg]

private def mcWeight (idx : ℕ × HalfPlane) : ℕ :=
  2 * idx.1 + idx.2.p.natAbs + idx.2.q.natAbs

private lemma singleMToMTCoords_unitriangular (A : Rˣ) (idx : ℕ × HalfPlane) :
    singleMToMTCoords A idx idx = 1 ∧
      ∀ idx' ∈ (singleMToMTCoords (R := R) A idx).support, idx' ≠ idx →
        mcWeight idx' < mcWeight idx := by
  rcases idx with ⟨k, s⟩
  set α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  set g : ℕ := Int.gcd s.p s.q
  set p₀ : ℤ := s.p / (g : ℤ)
  set q₀ : ℤ := s.q / (g : ℤ)
  let termIdx (i j : ℕ) : ℕ × HalfPlane :=
    (i, HalfPlane.toHalfPlane (((g - 2 * j : ℕ) : ℤ) * p₀) (((g - 2 * j : ℕ) : ℤ) * q₀))
  have hhp_abs : ∀ a b : ℤ,
      (HalfPlane.toHalfPlane a b).p.natAbs = a.natAbs ∧
      (HalfPlane.toHalfPlane a b).q.natAbs = b.natAbs := fun a b ↦ by
    rcases halfPlane_toHalfPlane_cases_mc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hs_abs : s.p.natAbs + s.q.natAbs = g * (p₀.natAbs + q₀.natAbs) := by
    have hp := Int.mul_ediv_cancel' (Int.gcd_dvd_left s.p s.q)
    have hq := Int.mul_ediv_cancel' (Int.gcd_dvd_right s.p s.q)
    have hp' : s.p.natAbs = g * p₀.natAbs := by
      rw [← hp, Int.natAbs_mul, Int.natAbs_natCast]
    have hq' : s.q.natAbs = g * q₀.natAbs := by
      rw [← hq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hp', hq', mul_add]
  have hlt_of_ne : ∀ i ≤ k, ∀ j ≤ g / 2, (i, j) ≠ (k, 0) →
      mcWeight (termIdx i j) < mcWeight (k, s) := by
    intro i hi j hj hne
    dsimp only [mcWeight, termIdx]
    obtain ⟨hab_p, hab_q⟩ := hhp_abs (((g - 2 * j : ℕ) : ℤ) * p₀) (((g - 2 * j : ℕ) : ℤ) * q₀)
    rw [hab_p, hab_q, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, add_assoc (2 * i),
      ← mul_add, add_assoc (2 * k), hs_abs]
    by_cases hik : i < k
    · have hle : (g - 2 * j) * (p₀.natAbs + q₀.natAbs) ≤ g * (p₀.natAbs + q₀.natAbs) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hik_eq : i = k := by omega
      have hj_pos : 1 ≤ j := by
        by_contra hj0; exact hne (Prod.ext hik_eq (by omega))
      have hg2 : 2 ≤ g := by omega
      have hs_ne : ¬(s.p = 0 ∧ s.q = 0) := fun h ↦ by
        have : g = 0 := Int.gcd_eq_zero_iff.mpr h; omega
      have hcop : Int.gcd p₀ q₀ = 1 := coprime_div_gcd hs_ne
      have hpq_pos : 1 ≤ p₀.natAbs + q₀.natAbs := by
        by_contra h0
        have hp0 : p₀ = 0 := by omega
        have hq0 : q₀ = 0 := by omega
        rw [hp0, hq0] at hcop; simp at hcop
      have hstrict : (g - 2 * j) * (p₀.natAbs + q₀.natAbs) < g * (p₀.natAbs + q₀.natAbs) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpq_pos
      omega
  have hlead_idx : termIdx k 0 = (k, s) := by
    dsimp only [termIdx]
    rw [Nat.mul_zero, Nat.sub_zero, Int.mul_ediv_cancel' (Int.gcd_dvd_left s.p s.q),
      Int.mul_ediv_cancel' (Int.gcd_dvd_right s.p s.q), HalfPlane.toHalfPlane_self]
  have hsum_apply : ∀ t : ℕ × HalfPlane,
      singleMToMTCoords (R := R) A (k, s) t =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (g / 2 + 1),
          (Finsupp.single (termIdx i j)
            (((k.choose i : R) * (-α) ^ (k - i)) * (g.choose j : R))) t := by
    intro t
    rw [singleMToMTCoords]
    dsimp only
    rw [finsupp_finset_sum_apply_mc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finsupp_finset_sum_apply_mc]
  refine ⟨?_, ?_⟩
  · rw [hsum_apply (k, s), Finset.sum_eq_single k, Finset.sum_eq_single 0]
    · rw [hlead_idx, Finsupp.single_eq_same, Nat.choose_self, Nat.sub_self, pow_zero,
        Nat.choose_zero_right]
      simp
    · intro j hj hj0
      have hj_le : j ≤ g / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne_idx : termIdx k j ≠ (k, s) := fun heq ↦
        (ne_of_lt (hlt_of_ne k le_rfl j hj_le (fun h ↦ hj0 (congr_arg Prod.snd h))))
          (congr_arg mcWeight heq)
      exact Finsupp.single_eq_of_ne hne_idx.symm
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    · intro i hi hik
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ g / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne_idx : termIdx i j ≠ (k, s) := fun heq ↦
        (ne_of_lt (hlt_of_ne i hi_le j hj_le (fun h ↦ hik (congr_arg Prod.fst h))))
          (congr_arg mcWeight heq)
      exact Finsupp.single_eq_of_ne hne_idx.symm
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · intro idx' hsupp hne
    have hnz : singleMToMTCoords (R := R) A (k, s) idx' ≠ 0 := Finsupp.mem_support_iff.mp hsupp
    rw [hsum_apply idx'] at hnz
    obtain ⟨i, hi, hnz_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    obtain ⟨j, hj, hnz_j⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz_i
    have hidx'_eq : idx' = termIdx i j := by
      by_contra hne'
      exact hnz_j (Finsupp.single_eq_of_ne hne')
    subst hidx'_eq
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ g / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact hlt_of_ne i hi_le j hj_le (fun hij ↦ by
      rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      exact hne hlead_idx)

/-- Injectivity of `evalM`: multicurve linear combinations have unique coordinates over any
commutative ring $R$. -/
theorem evalM_injective (A : Rˣ) : Function.Injective (evalM (R := R) A) := by
  classical
  have hlin_zero : ∀ c : MCoords R, evalM (R := R) A c = 0 → c = 0 := by
    intro c hc
    by_contra hc_ne
    have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    obtain ⟨idx₀, hidx₀_mem, hidx₀_max⟩ := c.support.exists_max_image mcWeight hsupp_ne
    have hmToMT_zero : mToMTCoords A c = 0 :=
      evalMT_injective A (by rw [evalMT_mToMTCoords, hc, evalMT_zero])
    have happly0 := congr_arg (fun f : MTCoords R ↦ f idx₀) hmToMT_zero
    rw [Finsupp.zero_apply, mToMTCoords, Finsupp.sum, finsupp_finset_sum_apply_mc] at happly0
    rw [Finset.sum_eq_single idx₀] at happly0
    · rw [Finsupp.smul_apply, (singleMToMTCoords_unitriangular A idx₀).1, smul_eq_mul,
        mul_one] at happly0
      exact (Finsupp.mem_support_iff.mp hidx₀_mem) happly0
    · intro idx hidx hne
      rw [Finsupp.smul_apply, smul_eq_mul]
      have hzero : singleMToMTCoords (R := R) A idx idx₀ = 0 := by
        by_contra hnz
        have hlt := (singleMToMTCoords_unitriangular A idx).2 idx₀
          (Finsupp.mem_support_iff.mpr hnz) hne.symm
        have hle := hidx₀_max idx hidx
        omega
      rw [hzero, mul_zero]
    · intro hni; exact absurd hidx₀_mem hni
  intro c₁ c₂ h
  have hsub : evalM (R := R) A (c₁ - c₂) = 0 := by
    have h1 : evalM A (c₁ - c₂ + c₂) = evalM A c₁ := by rw [sub_add_cancel]
    rw [evalM_add, h] at h1
    exact add_right_cancel (h1.trans (zero_add _).symm)
  exact sub_eq_zero.mp (hlin_zero (c₁ - c₂) hsub)

/-- The multicurve family $\mathcal{M} = \{\partial^k \binom{p}{q}\}$ forms an unconditional free
$R$-module basis of `PuncturedTorusSkein R A` over any commutative ring $R$. -/
noncomputable def mBasis (A : Rˣ) :
    Module.Basis (ℕ × HalfPlane) R (PuncturedTorusSkein R A) :=
  Module.Basis.ofRepr
    { toFun := fun u ↦ mtToMCoords A ((mtBasis A).repr u)
      invFun := evalM A
      map_add' := fun u v ↦ by
        apply evalM_injective A
        rw [evalM_add, evalM_mtToMCoords, evalM_mtToMCoords, evalM_mtToMCoords, map_add,
          evalMT_add]
      map_smul' := fun r u ↦ by
        apply evalM_injective A
        rw [RingHom.id_apply, evalM_smul, evalM_mtToMCoords, evalM_mtToMCoords, map_smul,
          evalMT_smul]
      left_inv := fun u ↦ by
        rw [evalM_mtToMCoords, evalMT_eq_repr_symm, LinearEquiv.symm_apply_apply]
      right_inv := fun c ↦ by
        apply evalM_injective A
        rw [evalM_mtToMCoords, evalMT_eq_repr_symm, LinearEquiv.symm_apply_apply] }

@[simp]
theorem mBasis_apply (A : Rˣ) (idx : ℕ × HalfPlane) :
    mBasis (R := R) A idx = mBasisElem A idx := by
  rw [mBasis, Module.Basis.coe_ofRepr]
  change evalM A (Finsupp.single idx 1) = mBasisElem A idx
  rw [evalM_single, one_smul]

@[simp]
theorem repr_evalM (A : Rˣ) (c : MCoords R) :
    (mBasis (R := R) A).repr (evalM A c) = c := by
  rw [mBasis]
  change mtToMCoords A ((mtBasis A).repr (evalM A c)) = c
  apply evalM_injective A
  rw [evalM_mtToMCoords, evalMT_eq_repr_symm, LinearEquiv.symm_apply_apply]

/-- Coordinate-level $\mathrm{SL}(2, \mathbb{Z})$ action on `MCoords R`. -/
noncomputable def coordSL2M (γ : SL(2, ℤ)) (c : MCoords R) : MCoords R :=
  c.mapDomain fun idx ↦
    (idx.1, HalfPlane.toHalfPlane
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * idx.2.p +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * idx.2.q)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * idx.2.p +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * idx.2.q))

theorem card_support_coordSL2M_le (γ : SL(2, ℤ)) (c : MCoords R) :
    (coordSL2M γ c).support.card ≤ c.support.card := by
  classical
  rw [coordSL2M]
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

@[simp]
theorem evalM_coordSL2M (A : Rˣ) (γ : SL(2, ℤ)) (c : MCoords R) :
    evalM (R := R) A (coordSL2M γ c) = sl2Act A γ (evalM A c) := by
  rw [coordSL2M, evalM_mapDomain, evalM_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul]; congr 1
  rcases idx with ⟨k, s⟩
  rw [mBasisElem_def, mBasisElem_def, map_mul, map_pow, sl2Act_boundaryLoop, sl2Act_torusLink]
  dsimp only
  congr 1
  rcases halfPlane_toHalfPlane_cases_mc
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s.q)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s.q) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, torusLink_neg]

/-- Coordinate-level multiplication by $\partial^d$ on `MCoords R`: shifts `(k, s) ↦ (k + d, s)`. -/
noncomputable def coordShiftPeripheral (d : ℕ) (c : MCoords R) : MCoords R :=
  c.mapDomain fun idx ↦ (idx.1 + d, idx.2)

@[simp]
theorem evalM_coordShiftPeripheral (A : Rˣ) (d : ℕ) (c : MCoords R) :
    evalM (R := R) A (coordShiftPeripheral d c) = boundaryLoop A ^ d * evalM A c := by
  rw [coordShiftPeripheral, evalM_mapDomain, evalM_def, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun idx _ ↦ ?_
  rw [mul_smul_comm, mBasisElem_def, mBasisElem_def]
  dsimp only
  rw [add_comm idx.1 d, pow_add, mul_assoc]

/-- Operation count of `mtToMCoords A c` (including precomputing Chebyshev coefficients up to a
bound `G` and expanding every `(k, s) ∈ c.support` into `(k + 1) * (gcd(s.p, s.q) + 1)` terms). -/
noncomputable def mtToMCoordsOps (G : ℕ) (c : MTCoords R) : ℕ :=
  (G + 1) ^ 2 + ∑ idx ∈ c.support, (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1) + 1

private lemma int_gcd_le_add_natAbs (a b : ℤ) : Int.gcd a b ≤ a.natAbs + b.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    have hdvd : Int.gcd a b ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a b)
    exact (Nat.le_of_dvd hpos hdvd).trans (Nat.le_add_right _ _)

private lemma card_support_finset_sum_le {ι α : Type*} (s : Finset ι) (f : ι → α →₀ R) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left ih _)

private lemma card_support_single_le {α : Type*} (a : α) (r : R) :
    (Finsupp.single a r).support.card ≤ 1 := by
  classical
  exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

private lemma card_support_singleMTToMCoords_le (A : Rˣ) (idx : ℕ × HalfPlane) :
    (singleMTToMCoords A idx).support.card ≤ (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1) := by
  rcases idx with ⟨k, s⟩
  rw [singleMTToMCoords]
  dsimp only
  set α : R := (A ^ 2 : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  by_cases hs : s = HalfPlane.zero
  · rw [ite_eq_left hs]
    calc (∑ i ∈ Finset.range (k + 1),
            Finsupp.single (i, HalfPlane.zero) ((k.choose i : R) * α ^ (k - i))).support.card
        ≤ ∑ i ∈ Finset.range (k + 1),
            (Finsupp.single (i, HalfPlane.zero) ((k.choose i : R) * α ^ (k - i))).support.card :=
          card_support_finset_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), 1 :=
          Finset.sum_le_sum fun i _ ↦ card_support_single_le _ _
      _ = k + 1 := by simp
      _ ≤ (k + 1) * (Int.gcd s.p s.q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · rw [ite_eq_right hs]
    set g : ℕ := Int.gcd s.p s.q
    set p₀ : ℤ := s.p / (g : ℤ)
    set q₀ : ℤ := s.q / (g : ℤ)
    let h (i m : ℕ) : MCoords R :=
      Finsupp.single (i, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀))
        (((k.choose i : R) * α ^ (k - i)) * (Polynomial.Chebyshev.C R (g : ℤ)).coeff m)
    calc (∑ i ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (g + 1), h i m).support.card
        ≤ ∑ i ∈ Finset.range (k + 1), (∑ m ∈ Finset.range (g + 1), h i m).support.card :=
          card_support_finset_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (g + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc (∑ m ∈ Finset.range (g + 1), h i m).support.card
              ≤ ∑ m ∈ Finset.range (g + 1), (h i m).support.card :=
                card_support_finset_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.range (g + 1), 1 :=
                Finset.sum_le_sum fun m _ ↦ card_support_single_le _ _
            _ = g + 1 := by simp
      _ = (k + 1) * (g + 1) := by simp

/-- Support size of `mtToMCoords A c` is bounded by `mtToMCoordsOps G c`. -/
theorem card_support_mtToMCoords_le (A : Rˣ) (G : ℕ) (c : MTCoords R) :
    (mtToMCoords A c).support.card ≤ mtToMCoordsOps G c := by
  rw [mtToMCoords, Finsupp.sum, mtToMCoordsOps]
  have h1 : (∑ idx ∈ c.support, c idx • singleMTToMCoords A idx).support.card ≤
      ∑ idx ∈ c.support, (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1) := by
    calc (∑ idx ∈ c.support, c idx • singleMTToMCoords A idx).support.card
        ≤ ∑ idx ∈ c.support, (c idx • singleMTToMCoords A idx).support.card :=
          card_support_finset_sum_le _ _
      _ ≤ ∑ idx ∈ c.support, (singleMTToMCoords A idx).support.card :=
          Finset.sum_le_sum fun idx _ ↦ Finset.card_le_card Finsupp.support_smul
      _ ≤ ∑ idx ∈ c.support, (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1) :=
          Finset.sum_le_sum fun idx _ ↦ card_support_singleMTToMCoords_le A idx
  omega

/-- Polynomial bound on `mtToMCoordsOps` under `BoundedMTCoords I (2 * I) c` for $I \ge 1$. -/
theorem mtToMCoordsOps_le_of_boundedMTCoords {I : ℕ} (hI : 1 ≤ I) {c : MTCoords R}
    (hc : BoundedMTCoords I (2 * I) c) :
    mtToMCoordsOps (3 * I) c ≤ 200 * I ^ 5 := by
  rw [mtToMCoordsOps]
  have hc_def := (boundedMTCoords_def I (2 * I) c).mp hc
  have hcard : c.support.card ≤ 20 * I ^ 3 := by
    have h0 := card_support_le_of_boundedMTCoords hc
    have hm1 : min I (2 * I) / 2 + 1 ≤ 2 * I := by omega
    have hm2 : I + 1 ≤ 2 * I := by omega
    have hm3 : 2 * (2 * I) + 1 ≤ 5 * I := by omega
    calc c.support.card
        ≤ (min I (2 * I) / 2 + 1) * (I + 1) * (2 * (2 * I) + 1) := h0
      _ ≤ (2 * I) * (2 * I) * (5 * I) := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) hm3
      _ = 20 * I ^ 3 := by ring
  have hterm : ∀ idx ∈ c.support,
      (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1) ≤ 8 * I ^ 2 := by
    intro idx hidx
    obtain ⟨h1, h2⟩ := hc_def idx hidx
    have hk : idx.1 + 1 ≤ 2 * I := by omega
    have hgcd : Int.gcd idx.2.p idx.2.q + 1 ≤ 4 * I := by
      have := int_gcd_le_add_natAbs idx.2.p idx.2.q; omega
    calc (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1)
        ≤ (2 * I) * (4 * I) := Nat.mul_le_mul hk hgcd
      _ = 8 * I ^ 2 := by ring
  have hsum : (∑ idx ∈ c.support, (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1)) ≤ 160 * I ^ 5 := by
    calc ∑ idx ∈ c.support, (idx.1 + 1) * (Int.gcd idx.2.p idx.2.q + 1)
        ≤ ∑ _idx ∈ c.support, (8 * I ^ 2) := Finset.sum_le_sum hterm
      _ = c.support.card * (8 * I ^ 2) := by simp
      _ ≤ (20 * I ^ 3) * (8 * I ^ 2) := Nat.mul_le_mul_right _ hcard
      _ = 160 * I ^ 5 := by ring
  have hcheb : (3 * I + 1) ^ 2 + 1 ≤ 40 * I ^ 5 := by
    calc (3 * I + 1) ^ 2 + 1
        ≤ (4 * I) ^ 2 + I ^ 2 := by
          have : 3 * I + 1 ≤ 4 * I := by omega
          have h1 : (3 * I + 1) ^ 2 ≤ (4 * I) ^ 2 := Nat.pow_le_pow_left this 2
          have h2 : 1 ≤ I ^ 2 := Nat.one_le_pow 2 I hI
          omega
      _ = 17 * I ^ 2 := by ring
      _ ≤ 40 * I ^ 2 := by omega
      _ ≤ 40 * I ^ 5 := Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hI (by omega))
  omega

end MulticurveCoords

end Papers.arxiv_2405_20159
