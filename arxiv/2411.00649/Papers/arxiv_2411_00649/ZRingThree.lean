module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_00649.PrimitiveSolutions

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.NumberTheory.LegendreSymbol.Five

/-!
# The Ring $\mathbb{Z}[i_3]$ and Solutions to $x^2 + 3xy + y^2 = M$

This module formalizes Section 5.2 of Chris Busenhart, *Geometric Aspects to Diophantine Equations
of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`), under standard Lean axioms.

We prove that $\mathbb{Z}[i_3]$ (`ZRing 3`) is a unique factorization domain via Euclidean norm
division, classify its non-special irregular primes as the rational primes $p = 5n \pm 1$ and its
regular primes as prime elements of `ZRing 3` (`theo_char_primes_3`), and establish the counting and
obstruction formulas for positive primitive solutions of $x^2 + 3xy + y^2 = M$
(`coro_z3_solutions`, `coro_z3_solutions_complete`).

## Main declarations

- `Papers.«arxiv-2411.00649».uniqueFactorizationMonoid_zRing_three`: proof that `ZRing 3` is a
  unique factorization domain via norm-Euclidean division.
- `Papers.«arxiv-2411.00649».norm_zRing_three_mod_five`: modulo-$5$ exclusion
  $\mathrm{N}(\alpha) \not\equiv 2, 3 \pmod{5}$ for all $\alpha \in \mathbb{Z}[i_3]$.
- `Papers.«arxiv-2411.00649».exists_sq_add_three_mul_add_one_dvd`: quadratic-reciprocity solvability
  of $s^2 + 3s + 1 \equiv 0 \pmod{p}$ for primes $p \equiv \pm 1 \pmod{5}$.
- `Papers.«arxiv-2411.00649».isRepresented_three_of_prime_five_mul_pm_one`: pigeonhole descent
  establishing representability of every prime $p = 5n \pm 1$ by $x^2 + 3xy + y^2$.
- `Papers.«arxiv-2411.00649».theo_char_primes_3`,
  `Papers.«arxiv-2411.00649».isRegularElem_three_iff`: characterization of non-special irregular
  primes ($p = 5n \pm 1$) and regular primes ($|p| \ne 5$ and $p \ne 5n \pm 1$, which are prime in
  `ZRing 3`).
- `Papers.«arxiv-2411.00649».coro_z3_solutions`,
  `Papers.«arxiv-2411.00649».coro_z3_solutions_complete`,
  `Papers.«arxiv-2411.00649».counterexample_coro_z3_signed_primes`: exact count $\lceil 2^{n-1}
  \rceil$ and complete solvability/obstruction classification for positive primitive solutions of
  $x^2 + 3xy + y^2 = M$, together with the opposite-sign counterexample at $M = 14641$.

## Source correspondence

- Section 5.2, factoriality of $\mathbb{Z}[i_3]$ (lines 3543, 3595):
  `uniqueFactorizationMonoid_zRing_three`.
- Section 5.2, `\label{theo_char_primes_3}` (lines 3547–3596): `norm_zRing_three_mod_five`,
  `exists_sq_add_three_mul_add_one_dvd`, `isRepresented_three_of_prime_five_mul_pm_one`,
  `theo_char_primes_3`, `isRegularElem_three_iff`.
- Section 5.2, unlabelled corollary (lines 3600–3602): `coro_z3_solutions`,
  `coro_z3_solutions_complete`, `counterexample_coro_z3_signed_primes`.

## Formalization notes

- In the Section 5.2 corollary (lines 3600–3602 of `arXiv:2411.00649v1`), allowing signed primes
  $p_j = 5n_j \pm 1 \in \mathbb{Z}$ that are merely pairwise distinct without requiring
  $|p_i| \ne |p_j|$ (or $0 < p_j$, cf. `\label{theo_main}`, line 3351) permits opposite-sign pairs
  such as $p_1 = 11, p_2 = -11$ with $r = 0, k_1 = k_2 = 2$, and $M = 11^2 (-11)^2 = 14641$, for
  which `(posPrimSolPairs 3 14641).ncard = 1 ≠ 2 = ⌈2^(2-1)⌉`
  (`counterexample_coro_z3_signed_primes`). Requiring `Pairwise (fun i j ↦ |p i| ≠ |p j|)` (which
  holds automatically for pairwise distinct positive primes) yields the stated count
  (`coro_z3_solutions`, `coro_z3_solutions_complete`).
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Unique factorization in `ZRing 3` via Euclidean norm division -/

private def nearestQuot (x N : ℤ) : ℤ :=
  let M := |N|
  let q := (2 * x + M) / (2 * M)
  if 0 ≤ N then q else -q

private theorem two_mul_sub_nearestQuot_sq_le (x : ℤ) {N : ℤ} (hN : N ≠ 0) :
    (2 * (x - nearestQuot x N * N)) ^ 2 ≤ N ^ 2 := by
  let M : ℤ := |N|
  have hM_pos : 0 < M := abs_pos.mpr hN
  let q : ℤ := (2 * x + M) / (2 * M)
  let r : ℤ := (2 * x + M) % (2 * M)
  have hdiv : r + 2 * M * q = 2 * x + M := Int.emod_add_mul_ediv (2 * x + M) (2 * M)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * x + M) (by omega)
  have hr1 : r < 2 * M := Int.emod_lt_of_pos (2 * x + M) (by omega)
  have hqN : nearestQuot x N * N = q * M := by
    dsimp only [nearestQuot, M, q]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  rw [hqN]
  have hdiff : 2 * (x - q * M) = r - M := by linarith
  have hM_sq : M ^ 2 = N ^ 2 := sq_abs N
  rw [hdiff, ← hM_sq]
  nlinarith

private theorem exists_div_norm_lt_zRing_three (α : ZRing 3) {β : ZRing 3} (hβ : β ≠ 0) :
    ∃ γ ρ : ZRing 3, α = β * γ + ρ ∧ ρ.norm.natAbs < β.norm.natAbs := by
  let N : ℤ := β.norm
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    rcases (Nz_lemma_zero β).mp h0 with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · exact hβ rfl
    · omega
    · omega
  let δ : ZRing 3 := α * star β
  let U : ℤ := δ.re + δ.im
  let V : ℤ := δ.im
  let qu : ℤ := nearestQuot U N
  let qv : ℤ := nearestQuot V N
  let γ : ZRing 3 := ⟨qu - qv, qv⟩
  let ρ : ZRing 3 := α - β * γ
  refine ⟨γ, ρ, by dsimp only [ρ]; ring, ?_⟩
  let η : ZRing 3 := ρ * star β
  have hη_eq : η = δ - (N : ZRing 3) * γ := by
    dsimp only [η, ρ, δ, N]
    rw [sub_mul, mul_right_comm β γ (star β), (Nz_lemma_conj β).1, algebraMap_zRing_eq_intCast]
  let ru : ℤ := U - qu * N
  let rv : ℤ := V - qv * N
  have hη_im : η.im = rv := by
    rw [hη_eq, intCast_zRing_eq_mk]
    simp only [QuadraticAlgebra.im_sub, zRing_mul_im]
    dsimp only [rv, V, γ]
    ring
  have hη_re : η.re = ru - rv := by
    rw [hη_eq, intCast_zRing_eq_mk]
    simp only [QuadraticAlgebra.re_sub, zRing_mul_re]
    dsimp only [ru, rv, U, V, γ]
    ring
  have h4η_norm : 4 * η.norm = (2 * ru) ^ 2 + (2 * ru) * (2 * rv) - (2 * rv) ^ 2 := by
    rw [zRing_norm_eq, hη_re, hη_im]
    ring
  have hru_sq : (2 * ru) ^ 2 ≤ N ^ 2 := two_mul_sub_nearestQuot_sq_le U hN_ne
  have hrv_sq : (2 * rv) ^ 2 ≤ N ^ 2 := two_mul_sub_nearestQuot_sq_le V hN_ne
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_ne_zero hN_ne
  have h4η_abs : |4 * η.norm| < 4 * N ^ 2 := abs_lt.mpr
    ⟨by nlinarith [sq_nonneg (2 * ru + 2 * rv), sq_nonneg (2 * ru)],
     by nlinarith [sq_nonneg (2 * ru - 2 * rv), sq_nonneg (2 * rv)]⟩
  have hη_prod : η.norm = ρ.norm * N := by
    dsimp only [η, N]
    rw [Nz_lemma_mul, (Nz_lemma_conj β).2]
  have habs_lt : |ρ.norm| < |N| := by
    have h1 : 4 * (|ρ.norm| * |N|) < 4 * (|N| * |N|) := by
      calc 4 * (|ρ.norm| * |N|) = |(4 : ℤ)| * |η.norm| := by
            rw [hη_prod, abs_mul]; norm_num
        _ = |4 * η.norm| := (abs_mul 4 η.norm).symm
        _ < 4 * N ^ 2 := h4η_abs
        _ = 4 * (|N| * |N|) := by rw [← sq_abs, sq]
    have hN_abs_pos : 0 < |N| := abs_pos.mpr hN_ne
    nlinarith
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at habs_lt
  exact_mod_cast habs_lt

/-- The ring $\mathbb{Z}[i_3]$ (`ZRing 3`) is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_zRing_three : UniqueFactorizationMonoid (ZRing 3) := by
  have : IsDomain (ZRing 3) := isDomain_zRing_iff.mpr ⟨by decide, by decide⟩
  have : IsPrincipalIdealRing (ZRing 3) := by
    refine ⟨fun I ↦ ?_⟩
    classical
    by_cases hzero : ∀ x ∈ I, x = 0
    · refine ⟨0, ?_⟩
      ext x
      simp only [Ideal.submodule_span_eq, Ideal.mem_span_singleton, zero_dvd_iff]
      exact ⟨fun hx ↦ hzero x hx, fun hx ↦ hx ▸ I.zero_mem⟩
    · push Not at hzero
      obtain ⟨x₀, hx₀I, hx₀_ne⟩ := hzero
      have hex : ∃ n : ℕ, ∃ β ∈ I, β ≠ 0 ∧ β.norm.natAbs = n :=
        ⟨x₀.norm.natAbs, x₀, hx₀I, hx₀_ne, rfl⟩
      obtain ⟨β, hβI, hβ_ne, hβ_norm⟩ := Nat.find_spec hex
      refine ⟨β, ?_⟩
      ext α
      simp only [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
      refine ⟨fun hαI ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ I.mul_mem_right γ hβI⟩
      obtain ⟨γ, ρ, hα_eq, hρ_lt⟩ := exists_div_norm_lt_zRing_three α hβ_ne
      have hρI : ρ ∈ I := by
        have : ρ = α - β * γ := by linear_combination -hα_eq
        rw [this]
        exact I.sub_mem hαI (I.mul_mem_right γ hβI)
      by_cases hρ0 : ρ = 0
      · exact ⟨γ, by rw [hα_eq, hρ0, add_zero]⟩
      · exfalso
        rw [hβ_norm] at hρ_lt
        exact Nat.find_min hex hρ_lt ⟨ρ, hρI, hρ0, rfl⟩
  exact PrincipalIdealRing.to_uniqueFactorizationMonoid

/-! ### Characterization of irregular and regular primes in `ZRing 3` -/

private theorem prime_neg_int_iff {p : ℤ} : Prime (-p) ↔ Prime p := by
  rw [Int.prime_iff_natAbs_prime, Int.natAbs_neg, ← Int.prime_iff_natAbs_prime]

private theorem five_mul_pm_one_neg_iff {p : ℤ} :
    (∃ n : ℤ, -p = 5 * n + 1 ∨ -p = 5 * n - 1) ↔
      ∃ n : ℤ, p = 5 * n + 1 ∨ p = 5 * n - 1 := by
  constructor <;> rintro ⟨n, h | h⟩
  · exact ⟨-n, Or.inr (by omega)⟩
  · exact ⟨-n, Or.inl (by omega)⟩
  · exact ⟨-n, Or.inr (by omega)⟩
  · exact ⟨-n, Or.inl (by omega)⟩

/-- Modulo-$5$ obstruction on `ZRing 3`: for every $\alpha \in \mathbb{Z}[i_3]$,
$\mathrm{N}(\alpha) = \mathrm{Re}(\alpha)^2 + 3\,\mathrm{Re}(\alpha)\,\mathrm{Im}(\alpha) +
\mathrm{Im}(\alpha)^2$ is never congruent to $2$ or $3$ modulo $5$. -/
theorem norm_zRing_three_mod_five (α : ZRing 3) :
    α.norm % 5 ≠ 2 ∧ α.norm % 5 ≠ 3 := by
  have hid : 4 * α.norm = (2 * α.re + 3 * α.im) ^ 2 - 5 * α.im ^ 2 := by
    rw [zRing_norm_eq]; ring
  let u : ℤ := (2 * α.re + 3 * α.im) % 5
  let q : ℤ := (2 * α.re + 3 * α.im) / 5
  have hu0 : 0 ≤ u := Int.emod_nonneg _ (by decide)
  have hu5 : u < 5 := Int.emod_lt_of_pos _ (by decide)
  have hu_eq : 2 * α.re + 3 * α.im = u + 5 * q := by
    dsimp only [u, q]; omega
  have hmod : (4 * α.norm) % 5 = (u ^ 2) % 5 := by
    have h1 : 4 * α.norm = u ^ 2 + 5 * (2 * u * q + 5 * q ^ 2 - α.im ^ 2) := by
      rw [hid, hu_eq]; ring
    rw [h1, Int.add_mul_emod_self_left]
  interval_cases u <;> omega

/-- Quadratic-reciprocity step: for every positive prime $p \in \mathbb{N}$ with
$p \equiv \pm 1 \pmod{5}$, there exists $s \in \mathbb{N}$ such that $p \mid s^2 + 3s + 1$. -/
theorem exists_sq_add_three_mul_add_one_dvd {p : ℕ} (hp : Nat.Prime p)
    (hp5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ s : ℕ, (p : ℤ) ∣ (s : ℤ) ^ 2 + 3 * (s : ℤ) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne5 : p ≠ 5 := by omega
  have h5_ne0 : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h5_nat : ((5 : ℕ) : ZMod p) = 0 := by simpa using h0
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
        ((ZMod.natCast_eq_zero_iff 5 p).mp h5_nat) with h1 | h5
    · exact hp.ne_one h1
    · exact hp_ne5 h5
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2_nat : ((2 : ℕ) : ZMod p) = 0 := by simpa using h0
    rcases (Nat.dvd_prime Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp h2_nat) with h1 | h2
    · exact hp.ne_one h1
    · exact hp_ne2 h2
  have hleg : legendreSym p 5 = 1 := (TauCeti.legendreSym_five_eq_one_iff hp_ne2).mpr hp5
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff (p := p) h5_ne0).mp hleg
  let z : ZMod p := (r - 3) * (2 : ZMod p)⁻¹
  have h2z : 2 * z + 3 = r := by
    dsimp only [z]
    calc 2 * ((r - 3) * (2 : ZMod p)⁻¹) + 3
        = (r - 3) * (2 * (2 : ZMod p)⁻¹) + 3 := by ring
      _ = (r - 3) * 1 + 3 := by rw [mul_inv_cancel₀ h2_ne0]
      _ = r := by ring
  have h4z : (4 : ZMod p) * (z ^ 2 + 3 * z + 1) = 0 := by
    have h4 : (4 : ZMod p) * (z ^ 2 + 3 * z + 1) = (2 * z + 3) ^ 2 - ((5 : ℤ) : ZMod p) := by
      norm_num; ring
    rw [h4, h2z, sq, ← hr, sub_self]
  have h4_ne0 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2_ne0 h2_ne0
  have hz0 : z ^ 2 + 3 * z + 1 = 0 :=
    mul_left_cancel₀ h4_ne0 (h4z.trans (mul_zero (4 : ZMod p)).symm)
  refine ⟨z.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rwa [ZMod.natCast_zmod_val]

private theorem two_dvd_re_im_of_four_dvd_norm_three {γ : ZRing 3} (h4 : (4 : ℤ) ∣ γ.norm) :
    (2 : ℤ) ∣ γ.re ∧ (2 : ℤ) ∣ γ.im := by
  rw [zRing_norm_eq] at h4
  let ra : ℤ := γ.re % 2
  let rb : ℤ := γ.im % 2
  let qa : ℤ := γ.re / 2
  let qb : ℤ := γ.im / 2
  have hra0 : 0 ≤ ra := Int.emod_nonneg _ (by decide)
  have hra2 : ra < 2 := Int.emod_lt_of_pos _ (by decide)
  have hrb0 : 0 ≤ rb := Int.emod_nonneg _ (by decide)
  have hrb2 : rb < 2 := Int.emod_lt_of_pos _ (by decide)
  have ha_eq : γ.re = ra + 2 * qa := by dsimp only [ra, qa]; omega
  have hb_eq : γ.im = rb + 2 * qb := by dsimp only [rb, qb]; omega
  obtain ⟨t, ht⟩ := h4
  let K : ℤ :=
    2 * qa ^ 2 + 2 * ra * qa + 3 * ra * qb + 3 * qa * rb + 6 * qa * qb + 2 * qb ^ 2 + 2 * rb * qb
  have hlin : (ra ^ 2 + 3 * ra * rb + rb ^ 2) + 2 * K = 4 * t := by
    rw [ha_eq, hb_eq] at ht
    dsimp only [K]
    linear_combination ht
  interval_cases ra <;> interval_cases rb
  · exact ⟨⟨qa, by omega⟩, ⟨qb, by omega⟩⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- Every rational prime $p \in \mathbb{Z}$ of the form $5n \pm 1$ is represented by
$x^2 + 3xy + y^2$ over $\mathbb{Z}$, and if $p > 0$ it admits a non-negative solution
$x, y \ge 0$. -/
theorem isRepresented_three_of_prime_five_mul_pm_one {p : ℤ} (hp : Prime p)
    (hform : ∃ n : ℤ, p = 5 * n + 1 ∨ p = 5 * n - 1) :
    IsRepresented 3 p ∧ (0 < p → ∃ β : ZRing 3, IsPosSolution 3 p β) := by
  have hpos_case : ∀ {q : ℕ}, Nat.Prime q → (q % 5 = 1 ∨ q % 5 = 4) →
      IsRepresented 3 (q : ℤ) := by
    intro q hq hq5
    have : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨sp, hsp⟩ := exists_sq_add_three_mul_add_one_dvd hq hq5
    let m : ℕ := Nat.sqrt q
    have hm_sq_le : m * m ≤ q := Nat.sqrt_le q
    have hm_sq_ne : m * m ≠ q := fun heq ↦ by
      rcases (Nat.dvd_prime hq).mp ⟨m, heq.symm⟩ with hm1 | hmq
      · rw [hm1] at heq; exact hq.ne_one heq.symm
      · rw [hmq] at heq; have hq2 := hq.two_le; nlinarith
    have hm_sq_lt : (m : ℤ) ^ 2 < (q : ℤ) := by
      have hlt : m * m < q := lt_of_le_of_ne hm_sq_le hm_sq_ne
      rw [sq]
      exact_mod_cast hlt
    have hcard_lt : Fintype.card (ZMod q) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
      rw [ZMod.card q, Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_succ_sqrt q
    let f : Fin (m + 1) × Fin (m + 1) → ZMod q :=
      fun u ↦ (u.1.val : ZMod q) - (sp : ZMod q) * (u.2.val : ZMod q)
    obtain ⟨u₁, u₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    let x : ℤ := (u₁.1.val : ℤ) - (u₂.1.val : ℤ)
    let y : ℤ := (u₁.2.val : ℤ) - (u₂.2.val : ℤ)
    let α₀ : ZRing 3 := ⟨x, y⟩
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hne <| by
      have hx0 : x = 0 := congrArg QuadraticAlgebra.re h0
      have hy0 : y = 0 := congrArg QuadraticAlgebra.im h0
      dsimp only [x, y] at hx0 hy0
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hα₀_norm_ne : α₀.norm ≠ 0 := fun h0 ↦ by
      rcases (Nz_lemma_zero α₀).mp h0 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact hα₀_ne h
      · omega
      · omega
    have hx_abs : |x| ≤ (m : ℤ) := by
      have h1 := u₁.1.isLt; have h2 := u₂.1.isLt
      dsimp only [x]; rw [abs_le]; omega
    have hy_abs : |y| ≤ (m : ℤ) := by
      have h1 := u₁.2.isLt; have h2 := u₂.2.isLt
      dsimp only [y]; rw [abs_le]; omega
    have hx_sq : x ^ 2 ≤ (m : ℤ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have hy_sq : y ^ 2 ≤ (m : ℤ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
    have hxy_abs : |x * y| ≤ (m : ℤ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul hx_abs hy_abs (abs_nonneg y) (by positivity)
    obtain ⟨hxy_low, hxy_high⟩ := abs_le.mp hxy_abs
    have hα₀_lt : |α₀.norm| < 5 * (q : ℤ) := by
      rw [zRing_norm_eq]
      dsimp only [α₀]
      rw [abs_lt]
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith⟩
    have hq_dvd_α₀ : (q : ℤ) ∣ α₀.norm := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, zRing_norm_eq]
      dsimp only [α₀]
      push_cast
      have hxy_mod : (x : ZMod q) = (sp : ZMod q) * (y : ZMod q) := by
        dsimp only [f] at hfeq
        dsimp only [x, y]
        push_cast
        linear_combination hfeq
      have hsp_mod : ((sp : ZMod q) ^ 2 + 3 * (sp : ZMod q) + 1) = 0 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((sp : ℤ) ^ 2 + 3 * (sp : ℤ) + 1) q).mpr hsp
        simpa using h0
      calc (x : ZMod q) ^ 2 + 3 * (x : ZMod q) * (y : ZMod q) + (y : ZMod q) ^ 2
          = (y : ZMod q) ^ 2 * ((sp : ZMod q) ^ 2 + 3 * (sp : ZMod q) + 1) := by
            rw [hxy_mod]; ring
        _ = 0 := by rw [hsp_mod, mul_zero]
    let γ : ZRing 3 := if 0 < α₀.norm then α₀ else (unitGenThree : ZRing 3) * α₀
    have hunit_norm : ((unitGenThree : (ZRing 3)ˣ) : ZRing 3).norm = -1 := by
      rw [val_unitGenThree]; decide
    have hγ_pos : 0 < γ.norm := by
      dsimp only [γ]
      split_ifs with hpos
      · exact hpos
      · rw [Nz_lemma_mul, hunit_norm]
        have hneg : α₀.norm < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hα₀_norm_ne
        linarith
    have hγ_lt : γ.norm < 5 * (q : ℤ) := by
      dsimp only [γ]
      split_ifs with hpos
      · exact (abs_lt.mp hα₀_lt).2
      · rw [Nz_lemma_mul, hunit_norm]
        linarith [(abs_lt.mp hα₀_lt).1]
    have hq_dvd_γ : (q : ℤ) ∣ γ.norm := by
      dsimp only [γ]
      split_ifs with hpos
      · exact hq_dvd_α₀
      · rw [Nz_lemma_mul, hunit_norm]
        exact dvd_trans hq_dvd_α₀ ⟨-1, by ring⟩
    obtain ⟨k, hk⟩ := hq_dvd_γ
    have hq_pos : 0 < (q : ℤ) := by exact_mod_cast hq.pos
    have hk_ge1 : 1 ≤ k := by nlinarith
    have hk_le4 : k ≤ 4 := by nlinarith
    have hmod5 := norm_zRing_three_mod_five γ
    have hq5_int : (q : ℤ) % 5 = 1 ∨ (q : ℤ) % 5 = 4 := by omega
    interval_cases k
    · exact isRepresented_iff.mpr ⟨γ, by linarith⟩
    · exfalso; omega
    · exfalso; omega
    · have h4_dvd : (4 : ℤ) ∣ γ.norm := ⟨(q : ℤ), by linarith⟩
      obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ := two_dvd_re_im_of_four_dvd_norm_three h4_dvd
      refine isRepresented_iff.mpr ⟨⟨x', y'⟩, ?_⟩
      have hnorm4 : γ.norm = 4 * (⟨x', y'⟩ : ZRing 3).norm := by
        rw [zRing_norm_eq, zRing_norm_eq, hx', hy']
        dsimp only
        ring
      linarith
  have hrep : IsRepresented 3 p := by
    rcases le_or_gt 0 p with hp0 | hp_neg
    · let q : ℕ := p.natAbs
      have hp_eq : p = (q : ℤ) := (Int.natAbs_of_nonneg hp0).symm
      have hq_prime : Nat.Prime q := Int.prime_iff_natAbs_prime.mp hp
      have hq5 : q % 5 = 1 ∨ q % 5 = 4 := by
        obtain ⟨n, hn | hn⟩ := hform <;> omega
      rw [hp_eq]
      exact hpos_case hq_prime hq5
    · let q : ℕ := (-p).natAbs
      have hmp_eq : -p = (q : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
      have hq_prime : Nat.Prime q := Int.prime_iff_natAbs_prime.mp (prime_neg_int_iff.mpr hp)
      have hform_neg : ∃ n : ℤ, -p = 5 * n + 1 ∨ -p = 5 * n - 1 :=
        five_mul_pm_one_neg_iff.mpr hform
      have hq5 : q % 5 = 1 ∨ q % 5 = 4 := by
        obtain ⟨n, hn | hn⟩ := hform_neg <;> omega
      have hrep_q : IsRepresented 3 (-p) := hmp_eq ▸ hpos_case hq_prime hq5
      exact ((coro_z_eq_three_sol_neg_one.2 3 (by simp) p).mpr hrep_q)
  exact ⟨hrep, fun hp_pos ↦ ((coro_pos_sol (by decide) hp_pos).1).mp hrep⟩

/-- Characterization of non-special irregular primes and primality of regular elements in
$\mathbb{Z}[i_3]$ (`\label{theo_char_primes_3}`):
1. A prime $p \in \mathbb{Z}$ has the form $5n \pm 1$ ($n \in \mathbb{Z}$) if and only if $p$ is
   irregular and non-special in `ZRing 3`.
2. Every regular element of `ZRing 3` is a prime element of `ZRing 3`. -/
theorem theo_char_primes_3 :
    (∀ p : ℤ, Prime p →
      ((∃ n : ℤ, p = 5 * n + 1 ∨ p = 5 * n - 1) ↔
        IsIrregularElem 3 p ∧ ¬IsSpecialElem 3 p)) ∧
    (∀ p : ℤ, IsRegularElem 3 p → Prime (p : ZRing 3)) := by
  have hspec3 : ∀ p : ℤ, IsSpecialElem 3 p ↔ p = -5 ∨ p = 5 :=
    (theorem_special_primes 3).2.1 (by simp)
  refine ⟨fun p hp ↦ ⟨fun hform ↦ ?_, fun ⟨hp_irr, hp_ns⟩ ↦ ?_⟩, fun p hp_reg ↦ ?_⟩
  · have hrep : IsRepresented 3 p := (isRepresented_three_of_prime_five_mul_pm_one hp hform).1
    have hnot_reg : ¬IsRegularElem 3 p := fun hreg ↦
      ((lemma_ir_and_reg_primes hp).1.mp hreg).1 hrep
    have hirr : IsIrregularElem 3 p := by
      rw [isRegularElem_iff] at hnot_reg
      exact isIrregularElem_iff.mpr ⟨hp, fun h ↦ hnot_reg ⟨hp, h⟩⟩
    have hns : ¬IsSpecialElem 3 p := by
      rw [hspec3]
      obtain ⟨n, rfl | rfl⟩ := hform <;> omega
    exact ⟨hirr, hns⟩
  · have hp_ne_pm5 : p ≠ -5 ∧ p ≠ 5 := by
      rw [hspec3, not_or] at hp_ns
      exact hp_ns
    have hp_mod5_ne0 : p % 5 ≠ 0 := by
      intro h0
      have hdvd : (5 : ℤ) ∣ p := Int.dvd_of_emod_eq_zero h0
      have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp
      have h5_dvd : 5 ∣ p.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      rcases (Nat.dvd_prime hp_nat).mp h5_dvd with h1 | h5
      · omega
      · rcases Int.natAbs_eq_iff.mp h5.symm with rfl | rfl
        · exact hp_ne_pm5.2 rfl
        · exact hp_ne_pm5.1 rfl
    have hp_mod_cases : p % 5 = 1 ∨ p % 5 = 4 := by
      rcases hp_irr.isRepresented_or_neg with hrep | hrep_neg
      · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
        have hmod := norm_zRing_three_mod_five α
        rw [hα] at hmod
        omega
      · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep_neg
        have hmod := norm_zRing_three_mod_five α
        rw [hα] at hmod
        omega
    rcases hp_mod_cases with h1 | h4
    · exact ⟨p / 5, Or.inl (by omega)⟩
    · exact ⟨p / 5 + 1, Or.inr (by omega)⟩
  · have : IsDomain (ZRing 3) := isDomain_zRing_iff.mpr ⟨by decide, by decide⟩
    have : UniqueFactorizationMonoid (ZRing 3) := uniqueFactorizationMonoid_zRing_three
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp (isRegularElem_iff.mp hp_reg).2

/-- Explicit classification of regular primes in `ZRing 3`: an integer $p$ is a regular element of
`ZRing 3` iff $p$ is prime in $\mathbb{Z}$, $|p| \ne 5$, and $p$ is not of the form $5n \pm 1$. -/
theorem isRegularElem_three_iff {p : ℤ} :
    IsRegularElem 3 p ↔
      Prime p ∧ |p| ≠ 5 ∧ ¬∃ n : ℤ, p = 5 * n + 1 ∨ p = 5 * n - 1 := by
  have hspec3 : IsSpecialElem 3 p ↔ p = -5 ∨ p = 5 :=
    (theorem_special_primes 3).2.1 (by simp) p
  have habs5 : |p| = 5 ↔ p = -5 ∨ p = 5 := by
    rw [abs_eq (by decide : (0 : ℤ) ≤ 5)]
    tauto
  constructor
  · intro hreg
    obtain ⟨hp, hirr⟩ := isRegularElem_iff.mp hreg
    refine ⟨hp, ?_, ?_⟩
    · intro h5
      rw [habs5, ← hspec3] at h5
      exact (isIrregularElem_iff.mp (isSpecialElem_iff.mp h5).1).2 hirr
    · rw [theo_char_primes_3.1 p hp]
      rintro ⟨hp_irr, _⟩
      exact (isIrregularElem_iff.mp hp_irr).2 hirr
  · rintro ⟨hp, hne5, hnot_form⟩
    rw [isRegularElem_iff]
    refine ⟨hp, ?_⟩
    by_contra hnot_irred
    have hp_irr : IsIrregularElem 3 p := isIrregularElem_iff.mpr ⟨hp, hnot_irred⟩
    have hp_ns : ¬IsSpecialElem 3 p := fun hspec ↦ hne5 (habs5.mpr (hspec3.mp hspec))
    exact hnot_form ((theo_char_primes_3.1 p hp).mpr ⟨hp_irr, hp_ns⟩)

/-! ### Counting and obstructions for positive primitive solutions of $x^2 + 3xy + y^2 = M$ -/

/-- Positive primitive solution count and obstructions for $x^2 + 3xy + y^2 = M$:
1. If $M = 5^r \prod_{i=1}^n p_i^{k_i} > 1$ with $r \in \{0, 1\}$, $k_i \ge 1$, and primes
   $p_i = 5m_i \pm 1 \in \mathbb{Z}$ having pairwise distinct absolute values $|p_i| \ne |p_j|$,
   then there are $\lceil 2^{n - 1} \rceil$ positive primitive solution pairs.
2. If $25 \mid M$, or if $M$ is divisible by a prime $q \in \mathbb{Z}$ with $|q| \ne 5$ not of the
   form $5m \pm 1$, then $x^2 + 3xy + y^2 = M$ has no primitive solution. -/
theorem coro_z3_solutions :
    (∀ (n : ℕ) {M : ℤ} {r : ℕ} {p : Fin n → ℤ} {k : Fin n → ℕ},
      1 < M →
      M = 5 ^ r * ∏ i : Fin n, p i ^ k i →
      r ∈ ({0, 1} : Set ℕ) →
      (∀ i, 1 ≤ k i) →
      (∀ i, Prime (p i) ∧ ∃ m : ℤ, p i = 5 * m + 1 ∨ p i = 5 * m - 1) →
      Pairwise (fun i j ↦ |p i| ≠ |p j|) →
      (posPrimSolPairs 3 M).ncard = Nat.ceil ((2 : ℚ) ^ ((n : ℤ) - 1))) ∧
    (∀ {M : ℤ},
      ((25 : ℤ) ∣ M ∨
        ∃ q : ℤ, Prime q ∧ q ∣ M ∧ |q| ≠ 5 ∧
          ¬∃ m : ℤ, q = 5 * m + 1 ∨ q = 5 * m - 1) →
      (∀ γ : ZRing 3, ¬IsPrimSolution 3 M γ) ∧ posPrimSolPairs 3 M = ∅) := by
  refine ⟨fun n {M r p k} hM_gt1 hM_eq hr hk hp hpair ↦ ?_, fun {M} hobs ↦ ?_⟩
  · have hp_char : ∀ i, IsIrregularElem 3 (p i) ∧ ¬IsSpecialElem 3 (p i) := fun i ↦
      (theo_char_primes_3.1 (p i) (hp i).1).mp (hp i).2
    have hrep : ∀ i, ∃ α : ZRing 3, (p i : ZRing 3) = α * star α := fun i ↦ by
      obtain ⟨α, hα⟩ :=
        isRepresented_iff.mp (isRepresented_three_of_prime_five_mul_pm_one (hp i).1 (hp i).2).1
      exact ⟨α, intCast_eq_mul_star_iff.mpr hα⟩
    let α : Fin n → ZRing 3 := fun i ↦ (hrep i).choose
    have hα : ∀ i, (p i : ZRing 3) = α i * star (α i) := fun i ↦ (hrep i).choose_spec
    have hspec5 : IsSpecialElem 3 5 :=
      ((theorem_special_primes 3).2.1 (by simp) 5).mpr (Or.inr rfl)
    exact theo_main_count (z := 3) (by decide) n (q₁ := 5) (q₂ := 1) (r₁ := r) (r₂ := 0)
      (α := α) hM_gt1 (by simpa using hM_eq) hr (by simp) hk
      (fun i ↦ (hp_char i).1) (fun i ↦ (hp_char i).2) hα hpair
      (Or.inr hspec5) (Or.inl rfl) (fun _ h1 ↦ absurd rfl h1)
  · rcases hobs with h25 | ⟨q, hq_prime, hq_dvd, hq_ne5, hq_not_form⟩
    · have hspec5 : IsSpecialElem 3 5 :=
        ((theorem_special_primes 3).2.1 (by simp) 5).mpr (Or.inr rfl)
      have hsq : (5 : ℤ) ^ 2 ∣ M := by simpa using h25
      exact theo_main.2.1 hspec5 hsq
    · have hreg : IsRegularElem 3 q :=
        isRegularElem_three_iff.mpr ⟨hq_prime, hq_ne5, hq_not_form⟩
      exact not_isPrimSolution_of_isRegularElem_dvd uniqueFactorizationMonoid_zRing_three
        hreg hq_dvd

/-- Complete positive primitive solvability and counting classification for $x^2 + 3xy + y^2 = M$
for every integer $M > 1$: either $25 \mid M$ or a prime $q \mid M$ with $|q| \ne 5$ fails
$q = 5m \pm 1$ (and no primitive solution exists), or neither obstruction holds and there are
$\lceil 2^{n - 1} \rceil$ positive primitive solution pairs where $n$ is the number of positive
prime divisors of $M$ distinct from $5$. -/
theorem coro_z3_solutions_complete {M : ℤ} (hM : 1 < M) :
    (((25 : ℤ) ∣ M ∨
      ∃ q : ℤ, Prime q ∧ q ∣ M ∧ |q| ≠ 5 ∧
        ¬∃ m : ℤ, q = 5 * m + 1 ∨ q = 5 * m - 1) ∧
      (∀ γ : ZRing 3, ¬IsPrimSolution 3 M γ) ∧ posPrimSolPairs 3 M = ∅) ∨
    (¬(25 : ℤ) ∣ M ∧
      (∀ q : ℤ, Prime q → q ∣ M → |q| = 5 ∨ ∃ m : ℤ, q = 5 * m + 1 ∨ q = 5 * m - 1) ∧
      (posPrimSolPairs 3 M).ncard =
        Nat.ceil ((2 : ℚ) ^ (({q : ℤ | 0 < q ∧ Prime q ∧ q ∣ M ∧ q ≠ 5}.ncard : ℤ) - 1)) ∧
      (posPrimSolPairs 3 M).Nonempty) := by
  by_cases hobs :
      (25 : ℤ) ∣ M ∨
        ∃ q : ℤ, Prime q ∧ q ∣ M ∧ |q| ≠ 5 ∧ ¬∃ m : ℤ, q = 5 * m + 1 ∨ q = 5 * m - 1
  · exact Or.inl ⟨hobs, coro_z3_solutions.2 hobs⟩
  · right
    push Not at hobs
    obtain ⟨hnot25, hall_q⟩ := hobs
    have hall : ∀ q : ℤ, Prime q → q ∣ M → |q| = 5 ∨ ∃ m : ℤ, q = 5 * m + 1 ∨ q = 5 * m - 1 := by
      intro q hq hdvd
      by_cases h5 : |q| = 5
      · exact Or.inl h5
      · exact Or.inr (hall_q q hq hdvd h5)
    let m : ℕ := M.toNat
    have hm_eq : (m : ℤ) = M := Int.toNat_of_nonneg (by omega)
    have hm_ne0 : m ≠ 0 := by omega
    let s : Finset ℕ := m.primeFactors.erase 5
    let r : ℕ := m.factorization 5
    have hr_mem : r ∈ ({0, 1} : Set ℕ) := by
      have hr_dvd : 5 ^ r ∣ m := Nat.ordProj_dvd m 5
      have hr_le1 : r ≤ 1 := by
        by_contra hlt
        have h25_nat : 5 ^ 2 ∣ m :=
          dvd_trans (Nat.pow_dvd_pow 5 (show 2 ≤ r by omega)) hr_dvd
        have h25_int : (25 : ℤ) ∣ M := by
          rw [← hm_eq]
          exact_mod_cast h25_nat
        exact hnot25 h25_int
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hm_prod : 5 ^ r * ∏ q ∈ s, q ^ m.factorization q = m := by
      have hsupp : m.factorization.support ⊆ insert 5 s := by
        rw [Nat.support_factorization]
        intro q hq
        by_cases h5 : q = 5
        · simp [h5]
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h5, hq⟩)
      have hprod := Finsupp.prod_of_support_subset m.factorization hsupp (fun q e ↦ q ^ e)
        (fun _ _ ↦ pow_zero _)
      rw [Nat.prod_factorization_pow_eq_self hm_ne0,
        Finset.prod_insert (Finset.notMem_erase 5 _)] at hprod
      exact hprod.symm
    let e : Fin s.card ≃ {q // q ∈ s} := s.equivFin.symm
    let p : Fin s.card → ℤ := fun i ↦ ((e i : ℕ) : ℤ)
    let k : Fin s.card → ℕ := fun i ↦ m.factorization (e i : ℕ)
    have hfin_prod : (∏ i : Fin s.card, (e i : ℕ) ^ k i) = ∏ q ∈ s, q ^ m.factorization q := by
      rw [← Finset.prod_coe_sort s (fun q ↦ q ^ m.factorization q)]
      exact Fintype.prod_equiv e (fun i ↦ (e i : ℕ) ^ k i)
        (fun q ↦ (q : ℕ) ^ m.factorization (q : ℕ)) (fun _ ↦ rfl)
    have hM_fact : M = 5 ^ r * ∏ i : Fin s.card, p i ^ k i := by
      have hnat : ((5 ^ r * ∏ i : Fin s.card, (e i : ℕ) ^ k i : ℕ) : ℤ) = M := by
        rw [hfin_prod, hm_prod, hm_eq]
      rw [← hnat]
      push_cast
      rfl
    have hk_ge1 : ∀ i : Fin s.card, 1 ≤ k i := by
      intro i
      have hmem : (e i : ℕ) ∈ m.primeFactors := (Finset.mem_erase.mp (e i).2).2
      have hsupp : (e i : ℕ) ∈ m.factorization.support := by
        rwa [Nat.support_factorization]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
    have hp_prop : ∀ i : Fin s.card,
        Prime (p i) ∧ ∃ t : ℤ, p i = 5 * t + 1 ∨ p i = 5 * t - 1 := by
      intro i
      obtain ⟨hne5, hmem⟩ := Finset.mem_erase.mp (e i).2
      obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hmem
      have hp_prime : Prime (p i) :=
        Int.prime_iff_natAbs_prime.mpr (by simpa [p] using hq_prime)
      have hp_dvd : p i ∣ M := by
        rw [← hm_eq]
        exact Int.ofNat_dvd.mpr hq_dvd
      have hp_abs : |p i| ≠ 5 := by
        dsimp only [p]
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hne5
      exact ⟨hp_prime, (hall (p i) hp_prime hp_dvd).resolve_left hp_abs⟩
    have hp_pair : Pairwise (fun i j : Fin s.card ↦ |p i| ≠ |p j|) := by
      intro i j hij heq
      dsimp only [p] at heq
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at heq
      have hnat_eq : (e i : ℕ) = (e j : ℕ) := Int.ofNat.inj heq
      exact hij (e.injective (Subtype.ext hnat_eq))
    have hset_eq :
        {q : ℤ | 0 < q ∧ Prime q ∧ q ∣ M ∧ q ≠ 5} = (fun q : ℕ ↦ (q : ℤ)) '' (s : Set ℕ) := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, s, Finset.mem_erase,
        Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq_pos, hq_prime, hq_dvd, hq_ne5⟩
        refine ⟨q.natAbs, ⟨?_, Int.prime_iff_natAbs_prime.mp hq_prime, ?_, hm_ne0⟩,
          Int.natAbs_of_nonneg hq_pos.le⟩
        · intro h5
          exact hq_ne5 (by rw [← Int.natAbs_of_nonneg hq_pos.le, h5]; rfl)
        · rw [← Int.ofNat_dvd, Int.natAbs_of_nonneg hq_pos.le, hm_eq]
          exact hq_dvd
      · rintro ⟨a, ⟨ha_ne5, ha_prime, ha_dvd, _⟩, rfl⟩
        refine ⟨by exact_mod_cast ha_prime.pos,
          Int.prime_iff_natAbs_prime.mpr (by simpa using ha_prime),
          by rw [← hm_eq]; exact Int.ofNat_dvd.mpr ha_dvd,
          by exact_mod_cast ha_ne5⟩
    have hncard_s : {q : ℤ | 0 < q ∧ Prime q ∧ q ∣ M ∧ q ≠ 5}.ncard = s.card := by
      rw [hset_eq, (Nat.cast_injective.injOn).ncard_image, Set.ncard_coe_finset]
    have hcount := coro_z3_solutions.1 s.card hM hM_fact hr_mem hk_ge1 hp_prop hp_pair
    rw [← hncard_s] at hcount
    have hpos_card : 0 < (posPrimSolPairs 3 M).ncard := by
      rw [hcount, nat_ceil_two_zpow_sub_one]
      positivity
    exact ⟨hnot25, hall, hcount, Set.nonempty_of_ncard_ne_zero hpos_card.ne'⟩

/-- Counterexample showing necessity of $|p_i| \ne |p_j|$ in `coro_z3_solutions`: choosing
opposite-sign primes $p_1 = 11$ and $p_2 = -11$ ($r = 0$, $k_1 = k_2 = 2$, $M = 14641$) satisfies
pairwise distinctness in $\mathbb{Z}$ and $p_j = 5m_j \pm 1$, yet yields only $1$ positive
primitive solution pair instead of $\lceil 2^{2 - 1} \rceil = 2$. -/
theorem counterexample_coro_z3_signed_primes :
    let M : ℤ := 14641
    let r : ℕ := 0
    let p : Fin 2 → ℤ := ![11, -11]
    let k : Fin 2 → ℕ := ![2, 2]
    1 < M ∧
    M = 5 ^ r * ∏ i : Fin 2, p i ^ k i ∧
    r ∈ ({0, 1} : Set ℕ) ∧
    (∀ i : Fin 2, 1 ≤ k i) ∧
    Pairwise (fun i j : Fin 2 ↦ p i ≠ p j) ∧
    (∀ i : Fin 2, Prime (p i) ∧ ∃ m : ℤ, p i = 5 * m + 1 ∨ p i = 5 * m - 1) ∧
    (posPrimSolPairs 3 M).ncard = 1 ∧
    (posPrimSolPairs 3 M).ncard ≠ Nat.ceil ((2 : ℚ) ^ (((2 : ℕ) : ℤ) - 1)) := by
  dsimp only
  have hp11 : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hncard1 : (posPrimSolPairs 3 14641).ncard = 1 := by
    have hc := coro_z3_solutions.1 1 (M := 14641) (r := 0) (p := ![11]) (k := ![4])
      (by decide) (by simp) (by simp) (by decide)
      (fun i ↦ by fin_cases i; exact ⟨hp11, 2, Or.inl (by decide)⟩)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    rw [hc, nat_ceil_two_zpow_sub_one 1]
    rfl
  refine ⟨by decide, by simp [Fin.prod_univ_two], by simp, by decide, ?_, ?_, hncard1, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i
    · exact ⟨hp11, 2, Or.inl (by decide)⟩
    · exact ⟨prime_neg_int_iff.mpr hp11, -2, Or.inr (by decide)⟩
  · rw [hncard1, nat_ceil_two_zpow_sub_one 2]
    decide

end Papers.arxiv_2411_00649
