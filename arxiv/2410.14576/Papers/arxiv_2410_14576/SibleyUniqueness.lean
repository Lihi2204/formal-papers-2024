module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14576.ExactDivisorEquiv

/-!
# Canonical Idempotent Coefficients and Sibley Uniqueness

This module formalizes the canonical idempotent coefficient `idempotentCoeff p m`, its bridge to
`TauCeti.exactDivisorIdempotent`, and Sibley's uniqueness theorem cited in the opening paragraph
of Section 3 of Suman Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*,
`arXiv:2410.14576` (line 177), together with compiling `ZMod 30` counterexamples showing the exact
prime-power boundary of Sibley uniqueness.

## Main declarations

- `Papers.arxiv_2410_14576.idempotentCoeff`: the canonical coefficient
  `(-(m : ZMod p)⁻¹).val` satisfying `1 ≤ r ≤ p - 1` and `p ∣ r * m + 1`, with `_def`, bounds,
  uniqueness (`idempotentCoeff_eq_iff`), coprimality, symmetry (`idempotentCoeff_add_symm`), and
  `TauCeti.exactDivisorIdempotent` bridge APIs.
- `Papers.arxiv_2410_14576.existsUnique_idempotentCoeff`: existence and uniqueness of `r` with
  `1 ≤ r ≤ p - 1` and `p ∣ r * m + 1`, plus the `q * p + 1` form for `((p - r) * m : ℕ)`.
- `Papers.arxiv_2410_14576.existsUnique_idempotent_mul_of_coprime`: Sibley uniqueness when
  `IsPrimePow p` and `p.Coprime m`.
- `Papers.arxiv_2410_14576.counterexample_sibley_mul_composite_six_five`,
  `Papers.arxiv_2410_14576.counterexample_converse_div_composite_six_five`: concrete `ZMod 30`
  (`p = 6`, `m = 5`) counterexamples for composite `p`.

## Source correspondence

- Section 3 opening paragraph (line 177): `idempotentCoeff`, `existsUnique_idempotentCoeff`,
  `existsUnique_idempotent_mul_of_coprime`.

## Formalization Notes

- In the opening paragraph of Section 3 (`arXiv:2410.14576`, line 177), the text states for
  arbitrary `n = p * m` with `p, m > 1` and `gcd(p, m) = 1` (citing Sibley) that there is a unique
  nonzero multiple of `m` in `ZMod n` that is idempotent, and hence any nontrivial idempotent
  multiple `a` of `m` satisfies `a = q * p + 1` for some `q ≥ 1`. That uniqueness holds when `p`
  is a prime power (`IsPrimePow p`, formalized in `existsUnique_idempotent_mul_of_coprime`),
  whereas for `p` with `k ≥ 2` distinct prime factors there are `2 ^ k - 1` nonzero idempotent
  multiples of `m` in `ZMod (p * m)` (formalized for `p = 6`, `m = 5`, `n = 30` in
  `counterexample_sibley_mul_composite_six_five` and
  `counterexample_converse_div_composite_six_five`). On the other hand, the existence and uniqueness
  of `r ∈ [1, p - 1]` with `p ∣ r * m + 1` and the fact that `((p - r) * m : ZMod n)` equals
  `TauCeti.exactDivisorIdempotent n p` hold for every `p ≥ 2` coprime to `m` without any
  prime-power restriction (`existsUnique_idempotentCoeff`,
  `natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent`).
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576 TauCeti.ExactDivisor

/-- The canonical coefficient `r = (-(m : ZMod p)⁻¹).val` satisfying `1 ≤ r ≤ p - 1` and
`p ∣ r * m + 1` whenever `2 ≤ p` and `p.Coprime m`. -/
def idempotentCoeff (p m : ℕ) : ℕ :=
  (-(m : ZMod p)⁻¹).val

theorem idempotentCoeff_def (p m : ℕ) :
    idempotentCoeff p m = (-(m : ZMod p)⁻¹).val := (rfl)

/-- If `2 ≤ p` and `p.Coprime m`, then `p ∣ idempotentCoeff p m * m + 1`. -/
theorem dvd_idempotentCoeff_mul_add_one {p m : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    p ∣ idempotentCoeff p m * m + 1 := by
  have hp0 : NeZero p := ⟨by omega⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [idempotentCoeff_def, ZMod.natCast_zmod_val, neg_mul,
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime m p).mpr hcop.symm), neg_add_cancel]

/-- If `2 ≤ p` and `p.Coprime m`, then `p ∣ idempotentCoeff p m * (m % p) + 1`. -/
theorem dvd_idempotentCoeff_mul_mod_add_one {p m : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    p ∣ idempotentCoeff p m * (m % p) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_mod]
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_idempotentCoeff_mul_add_one hp hcop)

/-- If `2 ≤ p` and `p.Coprime m`, then `1 ≤ idempotentCoeff p m`. -/
theorem one_le_idempotentCoeff {p m : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    1 ≤ idempotentCoeff p m := by
  have hne : idempotentCoeff p m ≠ 0 := by
    intro h0
    have hdvd := dvd_idempotentCoeff_mul_add_one hp hcop
    rw [h0, zero_mul, zero_add] at hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  omega

/-- If `2 ≤ p`, then `idempotentCoeff p m ≤ p - 1`. -/
theorem idempotentCoeff_le {p m : ℕ} (hp : 2 ≤ p) :
    idempotentCoeff p m ≤ p - 1 := by
  have hp0 : NeZero p := ⟨by omega⟩
  have hlt : idempotentCoeff p m < p := ZMod.val_lt _
  omega

/-- Characterization of `idempotentCoeff p m` as the unique `r` with `1 ≤ r ≤ p - 1` and
`p ∣ r * m + 1`. -/
theorem idempotentCoeff_eq_iff {p m r : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    idempotentCoeff p m = r ↔ 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * m + 1 := by
  have hp0 : NeZero p := ⟨by omega⟩
  constructor
  · rintro rfl
    exact ⟨one_le_idempotentCoeff hp hcop, idempotentCoeff_le hp,
      dvd_idempotentCoeff_mul_add_one hp hcop⟩
  · rintro ⟨_, hr_le, hdvd⟩
    have hr_lt : r < p := by omega
    have hmod : ((r * m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hmod
    have hrm : (r : ZMod p) * (m : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hmod
    have hr_eq : (r : ZMod p) = -(m : ZMod p)⁻¹ := by
      have hu : IsUnit (m : ZMod p) := (ZMod.isUnit_iff_coprime m p).mpr hcop.symm
      calc
        (r : ZMod p) = (r : ZMod p) * ((m : ZMod p) * (m : ZMod p)⁻¹) := by
          rw [ZMod.mul_inv_of_unit _ hu, mul_one]
        _ = ((r : ZMod p) * (m : ZMod p)) * (m : ZMod p)⁻¹ := (mul_assoc _ _ _).symm
        _ = -1 * (m : ZMod p)⁻¹ := by rw [hrm]
        _ = -(m : ZMod p)⁻¹ := by ring
    rw [idempotentCoeff_def, ← hr_eq, ZMod.val_natCast_of_lt hr_lt]

/-- If `2 ≤ p` and `p.Coprime m`, then `p.Coprime (idempotentCoeff p m)`. -/
theorem coprime_idempotentCoeff {p m : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    p.Coprime (idempotentCoeff p m) := by
  obtain ⟨k, hk⟩ := dvd_idempotentCoeff_mul_add_one hp hcop
  refine Nat.coprime_of_dvd' fun q _ hqp hqr ↦ ?_
  have h1 : q ∣ idempotentCoeff p m * m + 1 := dvd_trans hqp ⟨k, hk⟩
  have h2 : q ∣ idempotentCoeff p m * m := dvd_mul_of_dvd_left hqr m
  exact (Nat.dvd_add_right h2).mp h1

/-- Symmetry of `idempotentCoeff` under negation modulo `p`: if `p.Coprime m` and
`(m + m' : ZMod p) = 0`, then `idempotentCoeff p m' = p - idempotentCoeff p m`. -/
theorem idempotentCoeff_add_symm {p m m' : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m)
    (hadd : ((m + m' : ℕ) : ZMod p) = 0) :
    idempotentCoeff p m' = p - idempotentCoeff p m := by
  have hm_add : p ∣ m + m' := (ZMod.natCast_eq_zero_iff _ _).mp hadd
  have hcop' : p.Coprime m' := by
    refine Nat.coprime_of_dvd' fun q _ hqp hqm' ↦ ?_
    have hqm : q ∣ m := (Nat.dvd_add_left hqm').mp (dvd_trans hqp hm_add)
    exact dvd_trans (Nat.dvd_gcd hqp hqm) (by rw [hcop.gcd_eq_one])
  have hr_ge : 1 ≤ idempotentCoeff p m := one_le_idempotentCoeff hp hcop
  have hr_le : idempotentCoeff p m ≤ p - 1 := idempotentCoeff_le hp
  refine (idempotentCoeff_eq_iff hp hcop').mpr ⟨by omega, by omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hm'_eq : (m' : ZMod p) = -(m : ZMod p) := by
    push_cast at hadd
    exact eq_neg_of_add_eq_zero_right hadd
  have hr_le_p : idempotentCoeff p m ≤ p := by omega
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr_le_p, ZMod.natCast_self, zero_sub, hm'_eq]
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_idempotentCoeff_mul_add_one hp hcop)
  push_cast at hdvd ⊢
  rwa [neg_mul_neg]

/-- In `ZMod n` with `n = p * m`, `2 ≤ p`, `1 ≤ m`, and `p.Coprime m`, the residue
`((p - idempotentCoeff p m) * m : ZMod n)` equals `TauCeti.exactDivisorIdempotent n p`. -/
theorem natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent {n p m : ℕ}
    (hn : n = p * m) (hp : 2 ≤ p) (hm : 1 ≤ m) (hcop : p.Coprime m) :
    (((p - idempotentCoeff p m) * m : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p := by
  have hp_pos : 0 < p := by omega
  have hm0 : NeZero m := ⟨by omega⟩
  have hp_exact : p ∥ n := ⟨⟨m, hn⟩, by rw [hn, Nat.mul_div_right m hp_pos]; exact hcop⟩
  refine hp_exact.eq_exactDivisorIdempotent_iff.mpr ⟨?_, ?_⟩
  · have hr_le : idempotentCoeff p m ≤ p := le_trans (idempotentCoeff_le hp) (by omega)
    rw [map_natCast, Nat.cast_mul, Nat.cast_sub hr_le, ZMod.natCast_self, zero_sub, neg_mul,
      neg_eq_iff_add_eq_zero]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_idempotentCoeff_mul_add_one hp hcop)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hdvd
  · have hdiv : n / p = m := by rw [hn, Nat.mul_div_right m hp_pos]
    rw [map_natCast, Nat.cast_mul, ← hdiv, ZMod.natCast_self, mul_zero]

/-- In `ZMod n` with `n = p * m`, `2 ≤ p`, `1 ≤ m`, and `p.Coprime m`, the residue
`(idempotentCoeff p m * m + 1 : ZMod n)` equals `TauCeti.exactDivisorIdempotent n m`. -/
theorem natCast_idempotentCoeff_mul_add_one_eq_exactDivisorIdempotent {n p m : ℕ}
    (hn : n = p * m) (hp : 2 ≤ p) (hm : 1 ≤ m) (hcop : p.Coprime m) :
    ((idempotentCoeff p m * m + 1 : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n m := by
  have hm_pos : 0 < m := by omega
  have hm_exact : m ∥ n :=
    ⟨⟨p, by rw [hn, mul_comm]⟩, by rw [hn, mul_comm, Nat.mul_div_right p hm_pos]; exact hcop.symm⟩
  refine hm_exact.eq_exactDivisorIdempotent_iff.mpr ⟨?_, ?_⟩
  · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      Nat.cast_one]
  · rw [map_natCast, ZMod.natCast_eq_zero_iff,
      show n / m = p by rw [hn, mul_comm, Nat.mul_div_right p hm_pos]]
    exact dvd_idempotentCoeff_mul_add_one hp hcop

/-- For `2 ≤ p` and `p.Coprime m`, there is a unique `r` satisfying `1 ≤ r ≤ p - 1` and
`p ∣ r * m + 1` (namely `idempotentCoeff p m`), and when `2 ≤ m` the complementary multiple
`(p - idempotentCoeff p m) * m` has the form `q * p + 1` for some `1 ≤ q`. -/
theorem existsUnique_idempotentCoeff {p m : ℕ} (hp : 2 ≤ p) (hcop : p.Coprime m) :
    (∃! r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * m + 1) ∧
    (2 ≤ m → ∃ q : ℕ, 1 ≤ q ∧ (p - idempotentCoeff p m) * m = q * p + 1) := by
  refine ⟨⟨idempotentCoeff p m,
    ⟨one_le_idempotentCoeff hp hcop, idempotentCoeff_le hp,
      dvd_idempotentCoeff_mul_add_one hp hcop⟩,
    fun r hr ↦ ((idempotentCoeff_eq_iff hp hcop).mpr hr).symm⟩, fun hm2 ↦ ?_⟩
  have hr₀_ge : 1 ≤ idempotentCoeff p m := one_le_idempotentCoeff hp hcop
  have hr₀_le : idempotentCoeff p m ≤ p - 1 := idempotentCoeff_le hp
  obtain ⟨u, hu⟩ := dvd_idempotentCoeff_mul_add_one hp hcop
  have hpu_lt : p * u < p * m := by
    calc
      p * u = idempotentCoeff p m * m + 1 := hu.symm
      _ ≤ (p - 1) * m + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right m hr₀_le) 1
      _ < (p - 1) * m + m := by omega
      _ = (p - 1 + 1) * m := (Nat.succ_mul (p - 1) m).symm
      _ = p * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hu_lt : u < m := (Nat.mul_lt_mul_left (by omega : 0 < p)).mp hpu_lt
  refine ⟨m - u, by omega, ?_⟩
  have hsum : (p - idempotentCoeff p m) * m + idempotentCoeff p m * m = p * m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : idempotentCoeff p m ≤ p)]
  have hsum_u : (m - u) * p + p * u = p * m := by
    rw [mul_comm p u, ← Nat.add_mul, Nat.sub_add_cancel (by omega : u ≤ m), mul_comm]
  omega

/-- Sibley uniqueness for coprime prime-power factorizations `n = p * m` (`IsPrimePow p`,
`1 ≤ m`, `p.Coprime m`):
1. `TauCeti.exactDivisorIdempotent n p` is the unique nonzero idempotent multiple of `m` in
   `ZMod n`;
2. `idempotentCoeff p m` is the unique `r` with `1 ≤ r ≤ p - 1` and `p ∣ r * m + 1`, and satisfies
   `(((p - r) * m : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p`;
3. When `2 ≤ m`, any `a` with `1 ≤ a ≤ n - 1`, `m ∣ a`, and
   `IsNontrivialIdempotent (a : ZMod n)` equals `(p - idempotentCoeff p m) * m` and has the form
   `q * p + 1` for some `1 ≤ q`. -/
theorem existsUnique_idempotent_mul_of_coprime {n p m : ℕ}
    (hn : n = p * m) (hp : IsPrimePow p) (hm : 1 ≤ m) (hcop : p.Coprime m) :
    (∃! e : ZMod n, e ≠ 0 ∧ IsIdempotentElem e ∧ ∃ c : ℕ, e = ((c * m : ℕ) : ZMod n)) ∧
    (∃! r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * m + 1) ∧
    (∀ a : ℕ, 2 ≤ m → 1 ≤ a → a ≤ n - 1 → m ∣ a →
      IsNontrivialIdempotent (a : ZMod n) →
        a = (p - idempotentCoeff p m) * m ∧ ∃ q : ℕ, 1 ≤ q ∧ a = q * p + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := by omega
  have hm0 : NeZero m := ⟨by omega⟩
  have hp_exact : p ∥ n := ⟨⟨m, hn⟩, by rw [hn, Nat.mul_div_right m hp_pos]; exact hcop⟩
  let r₀ := idempotentCoeff p m
  have hr₀_ge : 1 ≤ r₀ := one_le_idempotentCoeff hp2 hcop
  have hr₀_le : r₀ ≤ p - 1 := idempotentCoeff_le hp2
  have he_eq : (((p - r₀) * m : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p :=
    natCast_sub_idempotentCoeff_mul_eq_exactDivisorIdempotent hn hp2 hm hcop
  have he_ne_zero : TauCeti.exactDivisorIdempotent n p ≠ 0 := fun h0 ↦ by
    have h1 := hp_exact.castHom_exactDivisorIdempotent_left
    rw [h0, map_zero] at h1
    have hp_gt1 : Fact (1 < p) := ⟨by omega⟩
    exact zero_ne_one h1
  have h_uniq_e : ∀ e : ZMod n,
      e ≠ 0 → IsIdempotentElem e → (∃ c : ℕ, e = ((c * m : ℕ) : ZMod n)) →
        e = TauCeti.exactDivisorIdempotent n p := by
    rintro e he0 he_idem ⟨c, rfl⟩
    have hdiv_m : n / p = m := by rw [hn, Nat.mul_div_right m hp_pos]
    have hright : ZMod.castHom (Nat.div_dvd_of_dvd hp_exact.dvd) (ZMod (n / p))
        ((c * m : ℕ) : ZMod n) = 0 := by
      rw [map_natCast, Nat.cast_mul, ← hdiv_m, ZMod.natCast_self, mul_zero]
    refine hp_exact.eq_exactDivisorIdempotent_iff.mpr ⟨?_, hright⟩
    let x := ZMod.castHom hp_exact.dvd (ZMod p) ((c * m : ℕ) : ZMod n)
    have hx_ne : x ≠ 0 := fun hx0 ↦
      he0 (hp_exact.eq_of_castHom_eq (by simpa only [x, map_zero] using hx0)
        (by simpa only [map_zero] using hright))
    exact ((isIdempotentElem_isPrimePow_iff hp x).mp (he_idem.map _)).resolve_left hx_ne
  obtain ⟨hr_uniq, hqp_form⟩ := existsUnique_idempotentCoeff hp2 hcop
  refine ⟨⟨TauCeti.exactDivisorIdempotent n p,
    ⟨he_ne_zero, hp_exact.isIdempotentElem_exactDivisorIdempotent, ⟨p - r₀, he_eq.symm⟩⟩,
    fun e ⟨he0, he_idem, hc⟩ ↦ h_uniq_e e he0 he_idem hc⟩, hr_uniq, ?_⟩
  rintro a hm2 _ han ⟨c, rfl⟩ ha_nontriv
  have ha_eq_e : ((m * c : ℕ) : ZMod n) = TauCeti.exactDivisorIdempotent n p :=
    h_uniq_e _ ha_nontriv.2.1 ha_nontriv.1 ⟨c, by rw [mul_comm]⟩
  have hn0 : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero (by omega) (by omega)⟩
  have hsub_lt : (p - r₀) * m < n := by
    rw [hn]; exact (Nat.mul_lt_mul_right (by omega : 0 < m)).mpr (by omega)
  have h_nat_eq : m * c = (p - r₀) * m := by
    have hv := congrArg ZMod.val (ha_eq_e.trans he_eq.symm)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hsub_lt] at hv
  exact ⟨h_nat_eq, h_nat_eq ▸ hqp_form hm2⟩

/-- Counterexample in `ZMod 30` (`p = 6`, `m = 5`, `n = 30 ≥ 6`) showing that when `p` has two or
more distinct prime factors, there is not a unique nonzero idempotent multiple of `m`, and
nontrivial idempotent multiples of `m` in `[1, n - 1]` need not have the form `q * p + 1`: here
`10`, `15`, and `25` are three distinct nontrivial idempotent multiples of `5`, while
`10 % 6 = 4 ≠ 1` and `15 % 6 = 3 ≠ 1`. -/
theorem counterexample_sibley_mul_composite_six_five :
    1 < 6 ∧ 1 < 5 ∧ 6 * 5 = 30 ∧ 6 ≤ 30 ∧ Nat.Coprime 6 5 ∧
    IsNontrivialIdempotent ((10 : ℕ) : ZMod 30) ∧
    IsNontrivialIdempotent ((15 : ℕ) : ZMod 30) ∧
    IsNontrivialIdempotent ((25 : ℕ) : ZMod 30) ∧
    (5 ∣ 10) ∧ (5 ∣ 15) ∧ (5 ∣ 25) ∧
    ((10 : ℕ) : ZMod 30) ≠ ((15 : ℕ) : ZMod 30) ∧
    ((10 : ℕ) : ZMod 30) ≠ ((25 : ℕ) : ZMod 30) ∧
    ((15 : ℕ) : ZMod 30) ≠ ((25 : ℕ) : ZMod 30) ∧
    ¬ (∃ q : ℕ, 10 = q * 6 + 1) ∧
    ¬ (∃ q : ℕ, 15 = q * 6 + 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    by decide, by decide, by decide,
    by norm_num, by norm_num, by norm_num,
    by decide, by decide, by decide, ?_, ?_⟩
  · rintro ⟨q, hq⟩; omega
  · rintro ⟨q, hq⟩; omega

/-- Counterexample in `ZMod 30` (`p = 6 = 2 * 3`, `m = 5`, `t = 5`, `r = 3`) showing that when `p`
is composite (`¬ IsPrimePow p`), both `(r * m + 1 : ZMod (p * m))` (`16`) and
`((p - r) * m : ZMod (p * m))` (`15`) can be nontrivial idempotents even though `¬ (p ∣ r * t + 1)`
(`¬ (6 ∣ 16)`). -/
theorem counterexample_converse_div_composite_six_five :
    6 * 5 = 30 ∧ Nat.Coprime 2 5 ∧ Nat.Coprime 3 5 ∧
    IsNontrivialIdempotent ((3 * 5 + 1 : ℕ) : ZMod (6 * 5)) ∧
    IsNontrivialIdempotent (((6 - 3) * 5 : ℕ) : ZMod (6 * 5)) ∧
    ¬ (6 ∣ 3 * (5 % 6) + 1) := by
  decide

end Papers.arxiv_2410_14576
