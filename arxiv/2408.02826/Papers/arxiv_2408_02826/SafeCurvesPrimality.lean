module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02826.SafeCurves

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel Primality Certificates for the Five Safe ECC Curves (Table 1)

Proves in the pure Lean 4 kernel (without `native_decide` or extra axioms) that all five field
moduli `P` and subgroup orders `N` in Table 1 of Shaaban et al. (`arXiv:2408.02826`,
`paper.md:127-164`) are prime (`Nat.Prime`), via:

1. **Pratt primality certificates** (`prattCert_prime`, backed by Mathlib's `lucas_primality`) for
   small base primes (`< 2^40`).
2. **Goldwasser–Kilian / Atkin–Morain ECPP certificates** (`jacSafeChain_certifies_prime`, backed
   by verified Jacobian arithmetic `jacDoubleMod_sound` / `jacAddMod_sound` and Hasse's bound
   `WeierstrassCurve.hasse_bound`) for the five subgroup orders `m221N`, `curve25519N`, `bp256t1N`,
   `secp256r1N`, `m511N` as well as `bp256t1P` and `secp256r1P`.
3. **Montgomery-ladder primality transfer** (`montLadderChain_certifies_prime`), proving `m221P`,
   `m511P`, and `curve25519P` prime directly from their subgroup-order primality and Montgomery
   ladder certificates.
-/

public section

namespace Papers.arxiv_2408_02826

/-! ### Part 1: Fuel-Bounded Pratt Primality Verifier -/

/-- Fuel-bounded binary modular exponentiation `a ^ e % p`. -/
@[expose] def powModFuel (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel + 1, e =>
    if Nat.beq e 0 then
      1 % p
    else
      let half := powModFuel p a fuel (Nat.div e 2)
      let sq := Nat.mod (Nat.mul half half) p
      if Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul sq a) p else sq

private lemma powModFuel_cast (p a : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → ((powModFuel p a fuel e : ℕ) : ZMod p) = (a : ZMod p) ^ e
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | fuel + 1, e, he => by
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hb0 : Nat.beq e 0 = false := by
        cases h : Nat.beq e 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) h0
      simp only [hb0]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have ih := powModFuel_cast p a fuel (e / 2) hdiv
      have hdecomp : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      cases hmod : Nat.beq (Nat.mod e 2) 1 with
      | false =>
        have hrem0 : e % 2 = 0 := by
          have hne : e % 2 ≠ 1 := fun h1 => by
            have ht : Nat.beq (Nat.mod e 2) 1 = true := by
              change Nat.beq (e % 2) 1 = true
              rw [h1]; rfl
            rw [hmod] at ht; cases ht
          omega
        change ((Nat.mod (Nat.mul (powModFuel p a fuel (e / 2))
            (powModFuel p a fuel (e / 2))) p : ℕ) : ZMod p) = (a : ZMod p) ^ e
        rw [show Nat.mod (Nat.mul (powModFuel p a fuel (e / 2)) (powModFuel p a fuel (e / 2))) p =
          (powModFuel p a fuel (e / 2) * powModFuel p a fuel (e / 2)) % p from rfl]
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, ← two_mul]
        congr 1
        omega
      | true =>
        have hrem1 : e % 2 = 1 := Nat.eq_of_beq_eq_true hmod
        change ((Nat.mod (Nat.mul (Nat.mod (Nat.mul (powModFuel p a fuel (e / 2))
            (powModFuel p a fuel (e / 2))) p) a) p : ℕ) : ZMod p) = (a : ZMod p) ^ e
        rw [show Nat.mod (Nat.mul (Nat.mod (Nat.mul (powModFuel p a fuel (e / 2))
            (powModFuel p a fuel (e / 2))) p) a) p =
          ((powModFuel p a fuel (e / 2) * powModFuel p a fuel (e / 2)) % p * a) % p from rfl]
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih,
          ← pow_add, ← two_mul, ← pow_succ]
        congr 1
        omega

/-- Product of `q ^ e` over a prime-power factorization list `qs`. -/
@[expose] def factorProd (qs : List (ℕ × ℕ)) : ℕ :=
  (qs.map fun qe => qe.1 ^ qe.2).prod

private lemma prime_mem_of_dvd_factorProd {q : ℕ} (hq : q.Prime) :
    ∀ qs : List (ℕ × ℕ), (∀ qe ∈ qs, qe.1.Prime) → q ∣ factorProd qs → ∃ qe ∈ qs, q = qe.1
  | [], _, hdvd => by
    simp only [factorProd, List.map_nil, List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | qe :: rest, hprimes, hdvd => by
    simp only [factorProd, List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hq1 := hprimes qe (by simp)
      have hdq : q ∣ qe.1 := hq.dvd_of_dvd_pow h1
      exact ⟨qe, by simp, (hq1.eq_one_or_self_of_dvd q hdq).resolve_left hq.ne_one⟩
    · obtain ⟨qe', hmem, heq⟩ :=
        prime_mem_of_dvd_factorProd hq rest (fun x hx => hprimes x (by simp [hx])) h2
      exact ⟨qe', by simp [hmem], heq⟩

/-- Certifies `p.Prime` via `lucas_primality` from a complete factorization `qs` of `p - 1`
and a witness base `a`. -/
theorem prattCert_prime {p a fuel : ℕ} (hp1 : 1 < p) (hbound : p < 2 ^ fuel)
    (qs : List (ℕ × ℕ)) (hprod : factorProd qs = p - 1)
    (hqs : ∀ qe ∈ qs, qe.1.Prime)
    (htop : powModFuel p a fuel (p - 1) = 1)
    (hsubs : qs.all (fun qe => !Nat.beq (powModFuel p a fuel ((p - 1) / qe.1)) 1) = true) :
    p.Prime := by
  have hplt : p - 1 < 2 ^ fuel := by omega
  have ha : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← powModFuel_cast p a fuel (p - 1) hplt, htop, Nat.cast_one]
  refine lucas_primality p (a : ZMod p) ha ?_
  intro q hq hdvd
  rw [← hprod] at hdvd
  obtain ⟨qe, hmem, rfl⟩ := prime_mem_of_dvd_factorProd hq qs hqs hdvd
  have hsub_lt : (p - 1) / qe.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hplt
  rw [← powModFuel_cast p a fuel ((p - 1) / qe.1) hsub_lt]
  have hall := List.all_eq_true.mp hsubs qe hmem
  have hne1 : powModFuel p a fuel ((p - 1) / qe.1) ≠ 1 := by
    intro heq
    simp [heq] at hall
  have hltp : powModFuel p a fuel ((p - 1) / qe.1) < p := by
    cases hfuel : fuel with
    | zero =>
      rw [hfuel] at hbound
      omega
    | succ f =>
      rw [powModFuel]
      dsimp only
      split_ifs
      · exact Nat.mod_lt _ (by omega)
      · exact Nat.mod_lt _ (by omega)
      · exact Nat.mod_lt _ (by omega)
  intro hcast
  have : Fact (1 < p) := ⟨hp1⟩
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hltp] at hval
  exact hne1 hval

/-! ### Part 2: Verified Jacobian ECPP Step (`jacSafeStep`) -/

/-- Jacobian addition modulo `p` that tracks a modular product `acc` of nonzero denominator/branch
witnesses (`Z₁`, `Z₂`, `U₂ - U₁`, or `S₂ - S₁`), guaranteeing that any prime `r ∣ p` with
`Nat.gcd finalAcc p = 1` agrees on every branch decision. -/
@[expose] def jacAddSafe (p a : ℕ) (T₁ T₂ : ℕ × ℕ × ℕ) (acc : ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  match T₁, T₂ with
  | (X₁, Y₁, Z₁), (X₂, Y₂, Z₂) =>
    let X₁ := Nat.mod X₁ p; let Y₁ := Nat.mod Y₁ p; let Z₁ := Nat.mod Z₁ p
    let X₂ := Nat.mod X₂ p; let Y₂ := Nat.mod Y₂ p; let Z₂ := Nat.mod Z₂ p
    match Nat.beq Z₁ 0 with
    | true => ((X₂, Y₂, Z₂), acc)
    | false =>
      match Nat.beq Z₂ 0 with
      | true => ((X₁, Y₁, Z₁), acc)
      | false =>
        let acc₁ := Nat.mod (Nat.mul (Nat.mod (Nat.mul acc Z₁) p) Z₂) p
        let Z1sq := Nat.mod (Nat.mul Z₁ Z₁) p
        let Z2sq := Nat.mod (Nat.mul Z₂ Z₂) p
        let U₁ := Nat.mod (Nat.mul X₁ Z2sq) p
        let U₂ := Nat.mod (Nat.mul X₂ Z1sq) p
        let S₁ := Nat.mod (Nat.mul Y₁ (Nat.mod (Nat.mul Z2sq Z₂) p)) p
        let S₂ := Nat.mod (Nat.mul Y₂ (Nat.mod (Nat.mul Z1sq Z₁) p)) p
        match Nat.beq U₁ U₂ with
        | true =>
          match Nat.beq S₁ S₂ with
          | true => (jacDoubleFast p a (X₁, Y₁, Z₁), acc₁)
          | false => ((0, 1, 0), Nat.mod (Nat.mul acc₁ (subModFast p S₂ S₁)) p)
        | false =>
          let H := subModFast p U₂ U₁
          let R := subModFast p S₂ S₁
          let H2 := Nat.mod (Nat.mul H H) p
          let H3 := Nat.mod (Nat.mul H2 H) p
          let U1H2 := Nat.mod (Nat.mul U₁ H2) p
          let X3 := subModFast p (subModFast p (Nat.mod (Nat.mul R R) p) H3)
            (Nat.mod (Nat.mul 2 U1H2) p)
          let Y3 := subModFast p (Nat.mod (Nat.mul R (subModFast p U1H2 X3)) p)
            (Nat.mod (Nat.mul S₁ H3) p)
          let Z3 := Nat.mod (Nat.mul (Nat.mod (Nat.mul H Z₁) p) Z₂) p
          ((X3, Y3, Z3), Nat.mod (Nat.mul acc₁ H) p)

/-- One MSB-first Jacobian double-and-add step with branch-witness accumulation `acc`. -/
@[expose] def jacSafeStep (p a Gx Gy k : ℕ) (st : ℕ × (ℕ × ℕ × ℕ) × ℕ) :
    ℕ × (ℕ × ℕ × ℕ) × ℕ :=
  match st with
  | (mask, T, acc) =>
    match Nat.beq mask 0 with
    | true => st
    | false =>
      let dbl := jacDoubleFast p a T
      match Nat.beq (Nat.mod (Nat.div k mask) 2) 1 with
      | true =>
        let res := jacAddSafe p a dbl (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p) acc
        (Nat.div mask 2, res.1, res.2)
      | false => (Nat.div mask 2, dbl, acc)

private lemma zmod_cast_mod_dvd {r p : ℕ} (hr : r ∣ p) (x : ℕ) :
    ((x % p : ℕ) : ZMod r) = (x : ZMod r) := by
  have hpz : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr
  have hdecomp : x / p * p + x % p = x := Nat.div_add_mod' x p
  have hcast := congrArg (Nat.cast (R := ZMod r)) hdecomp
  simpa [hpz] using hcast

private lemma zmod_cast_nat_mod_dvd {r p : ℕ} (hr : r ∣ p) (x : ℕ) :
    ((Nat.mod x p : ℕ) : ZMod r) = (x : ZMod r) :=
  zmod_cast_mod_dvd hr x

private lemma nat_mod_eq_zero_iff_zmod' {p : ℕ} (x : ℕ) :
    x % p = 0 ↔ (x : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma subModFast_cast_dvd {r p : ℕ} (hr : r ∣ p) (hp : 0 < p) (a b : ℕ) :
    ((subModFast p a b : ℕ) : ZMod r) = (a : ZMod r) - (b : ZMod r) := by
  rw [subModFast_eq]
  exact subMod_cast_dvd hr hp a b

private lemma jacDoubleFast_sound_dvd {r p : ℕ} [Fact r.Prime] (hr : r ∣ p) (hp : 0 < p)
    (hp2 : (2 : ZMod r) ≠ 0) (a : ℕ) (b : ZMod r)
    {P : (shortWeierstrassCurve (a : ZMod r) b).toAffine.Point}
    {T : ℕ × ℕ × ℕ} (hT : JacRepresents (a : ZMod r) b P T) :
    JacRepresents (a : ZMod r) b (P + P) (jacDoubleFast p a T) := by
  have hrpos : 0 < r := (Fact.out : r.Prime).pos
  rcases T with ⟨X, Y, Z⟩
  rw [jacDoubleFast_eq]
  by_cases hZp : Z % p = 0
  · rw [jacDoubleMod_of_z_eq_zero hZp]
    have hZr : (Z : ZMod r) = 0 := by
      rw [← zmod_cast_mod_dvd hr Z, hZp, Nat.cast_zero]
    rw [jacRepresents_of_z_eq_zero hZr] at hT
    rw [jacRepresents_of_z_eq_zero (by simp), hT, add_zero]
  · by_cases hYp : Y % p = 0
    · rw [jacDoubleMod_of_y_eq_zero hYp]
      have hYr : (Y : ZMod r) = 0 := by
        rw [← zmod_cast_mod_dvd hr Y, hYp, Nat.cast_zero]
      by_cases hZr : (Z : ZMod r) = 0
      · rw [jacRepresents_of_z_eq_zero hZr] at hT
        rw [jacRepresents_of_z_eq_zero (by simp), hT, add_zero]
      · rw [jacRepresents_of_z_ne_zero hZr] at hT
        obtain ⟨hns, rfl⟩ := hT
        have hy : (Y : ZMod r) / (Z : ZMod r) ^ 3 =
            (shortWeierstrassCurve (a : ZMod r) b).toAffine.negY
              ((X : ZMod r) / (Z : ZMod r) ^ 2) ((Y : ZMod r) / (Z : ZMod r) ^ 3) := by
          simp only [WeierstrassCurve.Affine.negY, shortWeierstrassCurve_a₁,
            shortWeierstrassCurve_a₃, zero_mul, sub_zero, hYr, zero_div, neg_zero]
        have hadd0 : WeierstrassCurve.Affine.Point.some ((X : ZMod r) / (Z : ZMod r) ^ 2)
              ((Y : ZMod r) / (Z : ZMod r) ^ 3) hns +
            WeierstrassCurve.Affine.Point.some ((X : ZMod r) / (Z : ZMod r) ^ 2)
              ((Y : ZMod r) / (Z : ZMod r) ^ 3) hns = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
        rw [jacRepresents_of_z_eq_zero (by simp), hadd0]
    · rw [jacDoubleMod_of_ne hZp hYp]
      dsimp only
      by_cases hZr : (Z : ZMod r) = 0
      · rw [jacRepresents_of_z_eq_zero hZr] at hT
        rw [hT, add_zero]
        have hZ3 : ((2 * (Y % p) * (Z % p) % p : ℕ) : ZMod r) = 0 := by
          simp only [zmod_cast_mod_dvd hr, Nat.cast_mul, hZr, mul_zero]
        rw [jacRepresents_of_z_eq_zero hZ3]
      · by_cases hYr : (Y : ZMod r) = 0
        · rw [jacRepresents_of_z_ne_zero hZr] at hT
          obtain ⟨hns, rfl⟩ := hT
          have hy : (Y : ZMod r) / (Z : ZMod r) ^ 3 =
              (shortWeierstrassCurve (a : ZMod r) b).toAffine.negY
                ((X : ZMod r) / (Z : ZMod r) ^ 2) ((Y : ZMod r) / (Z : ZMod r) ^ 3) := by
            simp only [WeierstrassCurve.Affine.negY, shortWeierstrassCurve_a₁,
              shortWeierstrassCurve_a₃, zero_mul, sub_zero, hYr, zero_div, neg_zero]
          have hadd0 : WeierstrassCurve.Affine.Point.some ((X : ZMod r) / (Z : ZMod r) ^ 2)
                ((Y : ZMod r) / (Z : ZMod r) ^ 3) hns +
              WeierstrassCurve.Affine.Point.some ((X : ZMod r) / (Z : ZMod r) ^ 2)
                ((Y : ZMod r) / (Z : ZMod r) ^ 3) hns = 0 :=
            WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
          rw [hadd0]
          have hZ3 : ((2 * (Y % p) * (Z % p) % p : ℕ) : ZMod r) = 0 := by
            simp only [zmod_cast_mod_dvd hr, Nat.cast_mul, hYr, mul_zero, zero_mul]
          rw [jacRepresents_of_z_eq_zero hZ3]
        · have hsound := jacDoubleMod_sound hp2 a b hT
          have hZr_mod : Z % r ≠ 0 := mt (nat_mod_eq_zero_iff_zmod' Z).mp hZr
          have hYr_mod : Y % r ≠ 0 := mt (nat_mod_eq_zero_iff_zmod' Y).mp hYr
          rw [jacDoubleMod_of_ne hZr_mod hYr_mod] at hsound
          dsimp only at hsound
          refine (jacRepresents_congr_zmod ?_ ?_ ?_).mpr hsound
          · simp only [subMod_cast_dvd hr hp, subMod_cast hrpos, zmod_cast_mod_dvd hr,
              ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
          · simp only [subMod_cast_dvd hr hp, subMod_cast hrpos, zmod_cast_mod_dvd hr,
              ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
          · simp only [zmod_cast_mod_dvd hr, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]

private lemma not_dvd_mul_mod_left {r p x y : ℕ} (hr : r ∣ p) (h : ¬ (r ∣ (x * y) % p)) :
    ¬ (r ∣ x) ∧ ¬ (r ∣ y) := by
  constructor
  · intro hrx
    apply h
    rw [Nat.dvd_mod_iff hr]
    exact dvd_mul_of_dvd_left hrx y
  · intro hry
    apply h
    rw [Nat.dvd_mod_iff hr]
    exact dvd_mul_of_dvd_right hry x

private lemma dvd_mul_mod_of_dvd_left {r p x y : ℕ} (hr : r ∣ p) (hx : r ∣ x) :
    r ∣ Nat.mod (Nat.mul x y) p := by
  change r ∣ (x * y) % p
  rw [Nat.dvd_mod_iff hr]
  exact dvd_mul_of_dvd_left hx y

private lemma jacAddSafe_acc_dvd {r p a : ℕ} (hr : r ∣ p) (T₁ T₂ : ℕ × ℕ × ℕ) (acc : ℕ) :
    r ∣ acc → r ∣ (jacAddSafe p a T₁ T₂ acc).2 := by
  intro hracc
  rcases T₁ with ⟨X₁, Y₁, Z₁⟩
  rcases T₂ with ⟨X₂, Y₂, Z₂⟩
  unfold jacAddSafe
  dsimp only
  split
  · exact hracc
  · split
    · exact hracc
    · split
      · split
        · dsimp only
          exact dvd_mul_mod_of_dvd_left hr (dvd_mul_mod_of_dvd_left hr hracc)
        · dsimp only
          exact dvd_mul_mod_of_dvd_left hr
            (dvd_mul_mod_of_dvd_left hr (dvd_mul_mod_of_dvd_left hr hracc))
      · dsimp only
        exact dvd_mul_mod_of_dvd_left hr
          (dvd_mul_mod_of_dvd_left hr (dvd_mul_mod_of_dvd_left hr hracc))

private lemma jacSafeStep_acc_dvd {r p a Gx Gy k : ℕ} (hr : r ∣ p)
    (st : ℕ × (ℕ × ℕ × ℕ) × ℕ) :
    r ∣ st.2.2 → r ∣ (jacSafeStep p a Gx Gy k st).2.2 := by
  rcases st with ⟨mask, T, acc⟩
  intro hracc
  unfold jacSafeStep
  dsimp only
  split
  · exact hracc
  · split
    · exact jacAddSafe_acc_dvd hr _ _ _ hracc
    · exact hracc

private lemma jacSafeStep_iterate_acc_dvd {r p a Gx Gy k : ℕ} (hr : r ∣ p) :
    ∀ t st, r ∣ st.2.2 → r ∣ ((jacSafeStep p a Gx Gy k)^[t] st).2.2
  | 0, _, h => h
  | t + 1, st, h => by
    rw [Function.iterate_succ_apply]
    exact jacSafeStep_iterate_acc_dvd hr t _ (jacSafeStep_acc_dvd hr st h)

private lemma nat_mul_cast_zmod {r : ℕ} (x y : ℕ) :
    ((Nat.mul x y : ℕ) : ZMod r) = (x : ZMod r) * (y : ZMod r) :=
  Nat.cast_mul x y

private lemma jacAddSafe_sound_dvd {r p a : ℕ} [Fact r.Prime] (hr : r ∣ p) (hp : 0 < p)
    (hp2 : (2 : ZMod r) ≠ 0) (b : ZMod r)
    {P₁ P₂ : (shortWeierstrassCurve (a : ZMod r) b).toAffine.Point}
    {T₁ T₂ : ℕ × ℕ × ℕ} {acc : ℕ}
    (hT₁ : JacRepresents (a : ZMod r) b P₁ T₁)
    (hT₂ : JacRepresents (a : ZMod r) b P₂ T₂)
    (hacc : ¬ (r ∣ (jacAddSafe p a T₁ T₂ acc).2)) :
    JacRepresents (a : ZMod r) b (P₁ + P₂) (jacAddSafe p a T₁ T₂ acc).1 := by
  have hrpos : 0 < r := (Fact.out : r.Prime).pos
  rcases T₁ with ⟨X₁, Y₁, Z₁⟩
  rcases T₂ with ⟨X₂, Y₂, Z₂⟩
  unfold jacAddSafe at hacc ⊢
  dsimp only at hacc ⊢
  by_cases hZ₁p : Nat.mod Z₁ p = 0
  · have hZ₁bp : Nat.beq (Nat.mod Z₁ p) 0 = true := by rw [hZ₁p]; rfl
    simp only [hZ₁bp]
    have hZ₁r : (Z₁ : ZMod r) = 0 := by
      rw [← zmod_cast_nat_mod_dvd hr Z₁, hZ₁p, Nat.cast_zero]
    rw [jacRepresents_of_z_eq_zero hZ₁r] at hT₁
    rw [hT₁, zero_add]
    exact (jacRepresents_congr_zmod (zmod_cast_nat_mod_dvd hr X₂) (zmod_cast_nat_mod_dvd hr Y₂)
      (zmod_cast_nat_mod_dvd hr Z₂)).mpr hT₂
  · have hZ₁bp : Nat.beq (Nat.mod Z₁ p) 0 = false := by
      cases h : Nat.beq (Nat.mod Z₁ p) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hZ₁p
    simp only [hZ₁bp] at hacc ⊢
    by_cases hZ₂p : Nat.mod Z₂ p = 0
    · have hZ₂bp : Nat.beq (Nat.mod Z₂ p) 0 = true := by rw [hZ₂p]; rfl
      simp only [hZ₂bp]
      have hZ₂r : (Z₂ : ZMod r) = 0 := by
        rw [← zmod_cast_nat_mod_dvd hr Z₂, hZ₂p, Nat.cast_zero]
      rw [jacRepresents_of_z_eq_zero hZ₂r] at hT₂
      rw [hT₂, add_zero]
      exact (jacRepresents_congr_zmod (zmod_cast_nat_mod_dvd hr X₁) (zmod_cast_nat_mod_dvd hr Y₁)
        (zmod_cast_nat_mod_dvd hr Z₁)).mpr hT₁
    · have hZ₂bp : Nat.beq (Nat.mod Z₂ p) 0 = false := by
        cases h : Nat.beq (Nat.mod Z₂ p) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hZ₂p
      simp only [hZ₂bp] at hacc ⊢
      have hsound := jacAddMod_sound hp2 a b hT₁ hT₂
      have extract_Z : ∀ (_acc_out : ℕ),
          (¬ r ∣ (Nat.mod (Nat.mul (Nat.mod (Nat.mul acc (Nat.mod Z₁ p)) p) (Nat.mod Z₂ p)) p)) →
          (Z₁ % r ≠ 0 ∧ Z₂ % r ≠ 0) := by
        intro _ hnot
        have h1 := (not_dvd_mul_mod_left hr hnot).1
        have h2 := (not_dvd_mul_mod_left hr hnot).2
        have hZ₁_nd := (not_dvd_mul_mod_left hr h1).2
        constructor
        · intro hm
          apply hZ₁_nd
          have hzr : (Z₁ : ZMod r) = 0 := (nat_mod_eq_zero_iff_zmod' Z₁).mp hm
          rw [← zmod_cast_nat_mod_dvd hr Z₁] at hzr
          exact (ZMod.natCast_eq_zero_iff _ _).mp hzr
        · intro hm
          apply h2
          have hzr : (Z₂ : ZMod r) = 0 := (nat_mod_eq_zero_iff_zmod' Z₂).mp hm
          rw [← zmod_cast_nat_mod_dvd hr Z₂] at hzr
          exact (ZMod.natCast_eq_zero_iff _ _).mp hzr
      set U₁p := Nat.mod (Nat.mul (Nat.mod X₁ p)
        (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)) p
      set U₂p := Nat.mod (Nat.mul (Nat.mod X₂ p)
        (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)) p
      set S₁p := Nat.mod (Nat.mul (Nat.mod Y₁ p)
        (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)
          (Nat.mod Z₂ p)) p)) p
      set S₂p := Nat.mod (Nat.mul (Nat.mod Y₂ p)
        (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)
          (Nat.mod Z₁ p)) p)) p
      by_cases hUp : U₁p = U₂p
      · have hUbp : Nat.beq U₁p U₂p = true := by rw [hUp, Nat.beq_refl]
        simp only [hUbp] at hacc ⊢
        have hUr : X₁ % r * (Z₂ % r * (Z₂ % r) % r) % r =
            X₂ % r * (Z₁ % r * (Z₁ % r) % r) % r := by
          rw [← ZMod.natCast_eq_natCast_iff']
          have hUc := congrArg (Nat.cast (R := ZMod r)) hUp
          simpa only [U₁p, U₂p, zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod,
            ZMod.natCast_mod, Nat.cast_mul] using hUc
        by_cases hSp : S₁p = S₂p
        · have hSbp : Nat.beq S₁p S₂p = true := by rw [hSp, Nat.beq_refl]
          simp only [hSbp] at hacc ⊢
          obtain ⟨hZ₁r, hZ₂r⟩ := extract_Z 0 hacc
          have hSr : Y₁ % r * (Z₂ % r * (Z₂ % r) % r * (Z₂ % r) % r) % r =
              Y₂ % r * (Z₁ % r * (Z₁ % r) % r * (Z₁ % r) % r) % r := by
            rw [← ZMod.natCast_eq_natCast_iff']
            have hSc := congrArg (Nat.cast (R := ZMod r)) hSp
            simpa only [S₁p, S₂p, zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod,
              ZMod.natCast_mod, Nat.cast_mul] using hSc
          rw [jacAddMod_of_eq_eq hZ₁r hZ₂r hUr hSr] at hsound
          have hT₁m : JacRepresents (a : ZMod r) b P₁ (X₁ % p, Y₁ % p, Z₁ % p) :=
            (jacRepresents_congr_zmod (zmod_cast_mod_dvd hr X₁) (zmod_cast_mod_dvd hr Y₁)
              (zmod_cast_mod_dvd hr Z₁)).mpr hT₁
          have hdbl := jacDoubleFast_sound_dvd hr hp hp2 a b hT₁m
          have heq_pt : P₁ = P₂ := by
            have hdbl_r : JacRepresents (a : ZMod r) b (P₁ + P₁)
                (jacDoubleMod r a (X₁ % r, Y₁ % r, Z₁ % r)) := by
              have hT₁r : JacRepresents (a : ZMod r) b P₁ (X₁ % r, Y₁ % r, Z₁ % r) :=
                (jacRepresents_congr_zmod (ZMod.natCast_mod X₁ r) (ZMod.natCast_mod Y₁ r)
                  (ZMod.natCast_mod Z₁ r)).mpr hT₁
              exact jacDoubleMod_sound hp2 a b hT₁r
            rcases eq_or_ne
                ((jacDoubleMod r a (X₁ % r, Y₁ % r, Z₁ % r)).2.2 : ZMod r) 0 with hz0 | hz0
            · rw [jacRepresents_of_z_eq_zero hz0] at hsound hdbl_r
              exact add_left_cancel (hdbl_r.trans hsound.symm)
            · rw [jacRepresents_of_z_ne_zero hz0] at hsound hdbl_r
              obtain ⟨_, heq1⟩ := hsound
              obtain ⟨_, heq2⟩ := hdbl_r
              have hadd_eq : P₁ + P₂ = P₁ + P₁ := by rw [heq1, heq2]
              exact add_left_cancel hadd_eq.symm
          rw [← heq_pt]
          exact hdbl
        · have hSbp : Nat.beq S₁p S₂p = false := by
            cases h : Nat.beq S₁p S₂p with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h) hSp
          simp only [hSbp] at hacc ⊢
          have h1 := not_dvd_mul_mod_left hr hacc
          obtain ⟨hZ₁r, hZ₂r⟩ := extract_Z 0 h1.1
          have hSr : Y₁ % r * (Z₂ % r * (Z₂ % r) % r * (Z₂ % r) % r) % r ≠
              Y₂ % r * (Z₁ % r * (Z₁ % r) % r * (Z₁ % r) % r) % r := by
            intro heq
            apply h1.2
            have hcast : ((subModFast p S₂p S₁p : ℕ) : ZMod r) = 0 := by
              rw [subModFast_cast_dvd hr hp]
              have hc := congrArg (Nat.cast (R := ZMod r)) heq
              simp only [ZMod.natCast_mod, Nat.cast_mul] at hc
              simp only [S₁p, S₂p, zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod]
              linear_combination -hc
            exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
          rw [jacAddMod_of_eq_ne hZ₁r hZ₂r hUr hSr] at hsound
          exact hsound
      · have hUbp : Nat.beq U₁p U₂p = false := by
          cases h : Nat.beq U₁p U₂p with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h) hUp
        simp only [hUbp] at hacc ⊢
        have h1 := not_dvd_mul_mod_left hr hacc
        obtain ⟨hZ₁r, hZ₂r⟩ := extract_Z 0 h1.1
        have hUr : X₁ % r * (Z₂ % r * (Z₂ % r) % r) % r ≠
            X₂ % r * (Z₁ % r * (Z₁ % r) % r) % r := by
          intro heq
          apply h1.2
          have hcast : ((subModFast p U₂p U₁p : ℕ) : ZMod r) = 0 := by
            rw [subModFast_cast_dvd hr hp]
            have hc := congrArg (Nat.cast (R := ZMod r)) heq
            simp only [ZMod.natCast_mod, Nat.cast_mul] at hc
            simp only [U₁p, U₂p, zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod]
            linear_combination -hc
          exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
        rw [jacAddMod_of_ne hZ₁r hZ₂r hUr] at hsound
        dsimp only at hsound
        refine (jacRepresents_congr_zmod ?_ ?_ ?_).mpr hsound
        · simp only [U₁p, U₂p, S₁p, S₂p, subModFast_cast_dvd hr hp, subMod_cast hrpos,
            zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod, ZMod.natCast_mod, Nat.cast_mul,
            Nat.cast_ofNat]
        · simp only [U₁p, U₂p, S₁p, S₂p, subModFast_cast_dvd hr hp, subMod_cast hrpos,
            zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod, ZMod.natCast_mod, Nat.cast_mul,
            Nat.cast_ofNat]
        · simp only [U₁p, U₂p, subModFast_cast_dvd hr hp, subMod_cast hrpos,
            zmod_cast_nat_mod_dvd hr, nat_mul_cast_zmod, ZMod.natCast_mod, Nat.cast_mul]

private lemma div_pow_two_step_prime (k j : ℕ) :
    2 * (k / 2 ^ (j + 1)) + ((k / 2 ^ j) % 2 == 1).toNat = k / 2 ^ j := by
  have hdiv : k / 2 ^ (j + 1) = (k / 2 ^ j) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  cases hmod : (k / 2 ^ j) % 2 with
  | zero => simp; omega
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp; omega

private lemma jacSafeStep_iterate_dvd {r p : ℕ} [Fact r.Prime] (hr : r ∣ p) (hp : 0 < p)
    (hp2 : (2 : ZMod r) ≠ 0) (a Gx Gy k : ℕ) (b : ZMod r)
    (hG : (shortWeierstrassCurve (a : ZMod r) b).toAffine.Nonsingular (Gx : ZMod r) (Gy : ZMod r)) :
    ∀ t (st : ℕ × (ℕ × ℕ × ℕ) × ℕ),
      (0 < t → st.1 = 2 ^ (t - 1)) →
      ¬ (r ∣ ((jacSafeStep p a Gx Gy k)^[t] st).2.2) →
      JacRepresents (a : ZMod r) b
        ((k / 2 ^ t) • WeierstrassCurve.Affine.Point.some (Gx : ZMod r) (Gy : ZMod r) hG)
        st.2.1 →
      JacRepresents (a : ZMod r) b
        (k • WeierstrassCurve.Affine.Point.some (Gx : ZMod r) (Gy : ZMod r) hG)
        ((jacSafeStep p a Gx Gy k)^[t] st).2.1 := by
  intro t
  induction t with
  | zero =>
    intro st _ _ hrep
    simpa using hrep
  | succ t ih =>
    intro st hmask hacc hrep
    rcases st with ⟨mask, T, acc⟩
    rw [Function.iterate_succ_apply] at hacc ⊢
    have hm : mask = 2 ^ t := hmask (Nat.succ_pos t)
    have hne : (2 : ℕ) ^ t ≠ 0 := pow_ne_zero t (by decide)
    have hmb : Nat.beq mask 0 = false := by
      cases h : Nat.beq mask 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) (by rw [hm]; exact hne)
    have hGrep : JacRepresents (a : ZMod r) b
        (WeierstrassCurve.Affine.Point.some (Gx : ZMod r) (Gy : ZMod r) hG)
        (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p) := by
      refine (jacRepresents_congr_zmod (T₁ := (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p))
        (T₂ := (Gx, Gy, 1)) (zmod_cast_nat_mod_dvd hr Gx)
        (zmod_cast_nat_mod_dvd hr Gy) (zmod_cast_nat_mod_dvd hr 1)).mpr ?_
      rw [jacRepresents_of_z_ne_zero (by simp)]
      simp only [Nat.cast_one, one_pow, div_one]
      exact ⟨hG, trivial⟩
    have hdbl := jacDoubleFast_sound_dvd hr hp hp2 a b hrep
    have hnum : (k / 2 ^ (t + 1)) + (k / 2 ^ (t + 1)) = 2 * (k / 2 ^ (t + 1)) := by ring
    have hstep_acc : ¬ (r ∣ (jacSafeStep p a Gx Gy k (mask, T, acc)).2.2) := by
      intro hd
      exact hacc (jacSafeStep_iterate_acc_dvd hr t _ hd)
    rw [hm] at hmb
    have hstep_eq : jacSafeStep p a Gx Gy k (mask, T, acc) =
        (Nat.div (2 ^ t) 2,
          if Nat.beq (Nat.mod (Nat.div k (2 ^ t)) 2) 1 then
            (jacAddSafe p a (jacDoubleFast p a T)
              (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p) acc).1
          else
            jacDoubleFast p a T,
          if Nat.beq (Nat.mod (Nat.div k (2 ^ t)) 2) 1 then
            (jacAddSafe p a (jacDoubleFast p a T)
              (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p) acc).2
          else
            acc) := by
      unfold jacSafeStep
      simp only [hm, hmb]
      cases Nat.beq (Nat.mod (Nat.div k (2 ^ t)) 2) 1 <;> rfl
    rw [hstep_eq] at hacc hstep_acc ⊢
    have hdiv2 : ∀ m : ℕ, Nat.div (2 ^ (m + 1)) 2 = 2 ^ m := fun m => by
      change (2 ^ (m + 1)) / 2 = 2 ^ m
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by decide)
    cases hb : Nat.beq (Nat.mod (Nat.div k (2 ^ t)) 2) 1 with
    | false =>
      have hb0 : ((k / 2 ^ t) % 2 == 1) = false := hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hacc
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro _
        cases t with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          exact hdiv2 m
      · exact hacc
      · have hbit := div_pow_two_step_prime k t
        rw [hb0] at hbit
        simp only [Bool.toNat_false, add_zero] at hbit
        rw [← hbit, ← hnum, add_nsmul]
        exact hdbl
    | true =>
      have hb1 : ((k / 2 ^ t) % 2 == 1) = true := hb
      simp only [hb, ↓reduceIte] at hacc hstep_acc ⊢
      apply ih
      · intro _
        cases t with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          exact hdiv2 m
      · exact hacc
      · have hbit := div_pow_two_step_prime k t
        rw [hb1] at hbit
        simp only [Bool.toNat_true] at hbit
        rw [← hbit, ← hnum, add_nsmul, add_nsmul, one_nsmul]
        exact jacAddSafe_sound_dvd hr hp hp2 b hdbl hGrep hstep_acc

/-- **Goldwasser–Kilian / ECPP Primality Certification Theorem**: certifies `p.Prime` from a
verified Jacobian scalar multiplication `q • Q = 0` on `y² = x³ + a x + b (mod p)` with `q.Prime`
and `q > (p^{1/4} + 1)²` (witnessed by integer bounds `p < s²`, `4 s ≤ t²`, `s + t ≤ q`). -/
theorem jacSafeChain_certifies_prime {p a b Qx Qy q s t d initMask finalAcc : ℕ}
    (mids : List (ℕ × (ℕ × ℕ × ℕ) × ℕ))
    (hp1 : 1 < p) (hp6 : Nat.gcd p 6 = 1)
    (hΔ : Nat.gcd (4 * a ^ 3 + 27 * b ^ 2) p = 1)
    (hQ : (Qy ^ 2) % p = (Qx ^ 3 + a * Qx + b) % p)
    (hq : q.Prime) (hs : p < s ^ 2) (ht : 4 * s ≤ t ^ 2) (hqt : s + t ≤ q)
    (hmask : initMask = 2 ^ ((mids.length + 1) * 2 ^ d - 1))
    (hqlt : q < 2 ^ ((mids.length + 1) * 2 ^ d))
    (hacc : Nat.gcd finalAcc p = 1)
    (hcert : StepChain (repeatPow2 d (jacSafeStep p a Qx Qy q))
      (fun st => st.2.1.2.2 % p = 0 ∧ st.2.2 = finalAcc)
      (initMask, (0, 1, 0), 1 % p) mids) :
    p.Prime := by
  by_contra hnp
  let r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr_prime⟩
  have hcop6 : Nat.Coprime r 6 := by
    have : Nat.gcd r 6 ∣ Nat.gcd p 6 := Nat.gcd_dvd_gcd_of_dvd_left 6 hr_dvd
    rw [hp6] at this
    exact Nat.eq_one_of_dvd_one this
  have hr2 : r ≠ 2 := fun h => by
    have h2 : Nat.Coprime 2 6 := h ▸ hcop6
    norm_num at h2
  have hr3 : r ≠ 3 := fun h => by
    have h3 : Nat.Coprime 3 6 := h ▸ hcop6
    norm_num at h3
  have hp2r : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    exact hr2 ((Nat.prime_two.eq_one_or_self_of_dvd r h2dvd).resolve_left hr_prime.ne_one)
  have hchar2 : ringChar (ZMod r) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hr2
  have hΔr : 4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 ≠ 0 := by
    intro h0
    have hdvd : r ∣ 4 * a ^ 3 + 27 * b ^ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      exact h0
    have hg : r ∣ Nat.gcd (4 * a ^ 3 + 27 * b ^ 2) p := Nat.dvd_gcd hdvd hr_dvd
    rw [hΔ] at hg
    exact hr_prime.not_dvd_one hg
  have : (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).IsElliptic :=
    (isElliptic_shortWeierstrassCurve_iff hp2r (a : ZMod r) (b : ZMod r)).mpr hΔr
  have hQeq : (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Equation
      (Qx : ZMod r) (Qy : ZMod r) := by
    rw [shortWeierstrassCurve_equation_iff]
    have hc := congrArg (Nat.cast (R := ZMod r)) hQ
    simp only [zmod_cast_mod_dvd hr_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hc
    exact hc
  have hQns : (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Nonsingular
      (Qx : ZMod r) (Qy : ZMod r) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hQeq
  let Qr : (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point :=
    .some (Qx : ZMod r) (Qy : ZMod r) hQns
  let Nsteps := (mids.length + 1) * 2 ^ d
  have hfin := stepChain_sound (jacSafeStep p a Qx Qy q) d
    (fun st => st.2.1.2.2 % p = 0 ∧ st.2.2 = finalAcc)
    (initMask, (0, 1, 0), 1 % p) mids hcert
  have hacc_ndvd :
      ¬ (r ∣ ((jacSafeStep p a Qx Qy q)^[Nsteps] (initMask, (0, 1, 0), 1 % p)).2.2) := by
    intro hd
    rw [hfin.2] at hd
    have hg : r ∣ Nat.gcd finalAcc p := Nat.dvd_gcd hd hr_dvd
    rw [hacc] at hg
    exact hr_prime.not_dvd_one hg
  have hrep0 : JacRepresents (a : ZMod r) (b : ZMod r) ((q / 2 ^ Nsteps) • Qr) (0, 1, 0) := by
    rw [Nat.div_eq_of_lt hqlt, zero_smul, jacRepresents_of_z_eq_zero (by simp)]
  have hrep := jacSafeStep_iterate_dvd hr_dvd (by omega) hp2r a Qx Qy q (b : ZMod r) hQns
    Nsteps (initMask, (0, 1, 0), 1 % p) (fun _ => hmask) hacc_ndvd hrep0
  have hz : (((jacSafeStep p a Qx Qy q)^[Nsteps]
      (initMask, (0, 1, 0), 1 % p)).2.1.2.2 : ZMod r) = 0 := by
    rw [← zmod_cast_mod_dvd hr_dvd, hfin.1, Nat.cast_zero]
  rw [jacRepresents_of_z_eq_zero hz] at hrep
  have hQr0 : Qr ≠ 0 := by simp [Qr]
  have hord : addOrderOf Qr = q := addOrderOf_eq_prime_of_nsmul_eq_zero hq hQr0 hrep
  have hdvd_card :
      q ∣ Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point := by
    rw [← hord]
    exact addOrderOf_dvd_natCard Qr
  have hcard_pos : 0 < Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point :=
    Nat.card_pos
  have hq_le : q ≤ Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point :=
    Nat.le_of_dvd hcard_pos hdvd_card
  have hhasse := WeierstrassCurve.hasse_bound hchar2
    (shortWeierstrassCurve (a : ZMod r) (b : ZMod r))
  rw [ZMod.card] at hhasse
  have hr_lt_s : r < s := by nlinarith
  have h4r_lt_t2 : 4 * (r : ℤ) < (t : ℤ) ^ 2 := by
    have : (r : ℤ) < (s : ℤ) := by exact_mod_cast hr_lt_s
    have ht' : 4 * (s : ℤ) ≤ (t : ℤ) ^ 2 := by exact_mod_cast ht
    linarith
  have hbound_card :
      (Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point : ℤ) <
        (r : ℤ) + 1 + (t : ℤ) := by
    have hsq_lt :
        ((Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point : ℤ) -
          ((r : ℤ) + 1)) ^ 2 < (t : ℤ) ^ 2 := lt_of_le_of_lt hhasse h4r_lt_t2
    nlinarith
  have hq_le_z : (q : ℤ) ≤
      (Nat.card (shortWeierstrassCurve (a : ZMod r) (b : ZMod r)).toAffine.Point : ℤ) := by
    exact_mod_cast hq_le
  have hqt_z : (s : ℤ) + (t : ℤ) ≤ (q : ℤ) := by exact_mod_cast hqt
  have hrs_z : (r : ℤ) + 1 ≤ (s : ℤ) := by exact_mod_cast hr_lt_s
  linarith

/-- Wrapper around `jacSafeChain_certifies_prime` taking `mids.length = len` explicitly so
certificate theorems close `StepChain` directly via `⟨rfl, ...⟩` without repeating `mids`. -/
theorem jacSafeLen_certifies_prime {p a b Qx Qy q s t d len initMask finalAcc : ℕ}
    (mids : List (ℕ × (ℕ × ℕ × ℕ) × ℕ))
    (hlen : mids.length = len)
    (hp1 : 1 < p) (hp6 : Nat.gcd p 6 = 1)
    (hΔ : Nat.gcd (4 * a ^ 3 + 27 * b ^ 2) p = 1)
    (hQ : (Qy ^ 2) % p = (Qx ^ 3 + a * Qx + b) % p)
    (hq : q.Prime) (hs : p < s ^ 2) (ht : 4 * s ≤ t ^ 2) (hqt : s + t ≤ q)
    (hmask : initMask = 2 ^ ((len + 1) * 2 ^ d - 1))
    (hqlt : q < 2 ^ ((len + 1) * 2 ^ d))
    (hacc : Nat.gcd finalAcc p = 1)
    (hcert : StepChain (repeatPow2 d (jacSafeStep p a Qx Qy q))
      (fun st => st.2.1.2.2 % p = 0 ∧ st.2.2 = finalAcc)
      (initMask, (0, 1, 0), 1 % p) mids) :
    p.Prime := by
  subst hlen
  exact jacSafeChain_certifies_prime mids hp1 hp6 hΔ hQ hq hs ht hqt hmask hqlt hacc hcert

/-! ### Part 3: Montgomery-Ladder Primality Transfer (`P.Prime` from `N.Prime`) -/

/-- **Montgomery-Ladder Primality Transfer**: certifies `p.Prime` directly from a verified
Montgomery ladder `StepChain` showing `n • G = 0` on `y² = x³ + A x² + x (mod p)` whenever
`n.Prime` and `n > (p^{1/4} + 1)²` (witnessed by `p < s²`, `4 s ≤ t²`, `s + t ≤ n`). -/
theorem montLadderChain_certifies_prime {p A Gx Gy n s t d initMask : ℕ}
    (mids : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ)))
    (hp1 : 1 < p) (hp2 : Nat.gcd 2 p = 1) (hA4_le : 4 ≤ A ^ 2)
    (hA : Nat.gcd (A ^ 2 - 4) p = 1) (hGx : Nat.gcd Gx p = 1)
    (hG : (Gy ^ 2) % p = (Gx ^ 3 + A * Gx ^ 2 + Gx) % p)
    (hn : n.Prime) (hs : p < s ^ 2) (ht : 4 * s ≤ t ^ 2) (hnt : s + t ≤ n)
    (hmask : initMask = 2 ^ ((mids.length + 1) * 2 ^ d - 1))
    (hnlt : n < 2 ^ ((mids.length + 1) * 2 ^ d))
    (hcert : StepChain (repeatPow2 d (montStepFast p (A + 2) 4 Gx 1 n))
      (fun st => st.2.1.2 % p = 0)
      (initMask, (1 % p, 0), (Gx % p, 1 % p)) mids) :
    p.Prime := by
  by_contra hnp
  let r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr_prime⟩
  have hp2r : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have hg : r ∣ Nat.gcd 2 p := Nat.dvd_gcd h2dvd hr_dvd
    rw [hp2] at hg
    exact hr_prime.not_dvd_one hg
  have hchar2 : ringChar (ZMod r) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro hr2
    exact hp2r ((ZMod.natCast_eq_zero_iff 2 r).mpr (by rw [hr2]))
  have hAr : (A : ZMod r) ^ 2 ≠ 4 := by
    intro h0
    have hdvd : r ∣ A ^ 2 - 4 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hA4_le]
      push_cast
      exact sub_eq_zero.mpr h0
    have hg : r ∣ Nat.gcd (A ^ 2 - 4) p := Nat.dvd_gcd hdvd hr_dvd
    rw [hA] at hg
    exact hr_prime.not_dvd_one hg
  have hGxr : (Gx : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ Gx := (ZMod.natCast_eq_zero_iff Gx r).mp h0
    have hg : r ∣ Nat.gcd Gx p := Nat.dvd_gcd hdvd hr_dvd
    rw [hGx] at hg
    exact hr_prime.not_dvd_one hg
  have : (TauCeti.Montgomery.model (A : ZMod r) 1).IsElliptic :=
    (TauCeti.Montgomery.isElliptic_model_iff_ne_zero (K := ZMod r)).mpr
      ⟨hp2r, one_ne_zero, hAr⟩
  have hGeq : (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Equation
      (Gx : ZMod r) (Gy : ZMod r) := by
    have h1 := (TauCeti.Montgomery.equation_model_iff (A := (A : ZMod r)) (B := (1 : ZMod r))
      one_ne_zero (Gx : ZMod r) (Gy : ZMod r)).mpr
    simpa only [one_mul, one_pow] using h1 (by
      have hc := congrArg (Nat.cast (R := ZMod r)) hG
      simp only [zmod_cast_mod_dvd hr_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        one_mul] at hc ⊢
      exact hc)
  have hGns : (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Nonsingular
      (Gx : ZMod r) (Gy : ZMod r) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hGeq
  let Gr : (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point :=
    .some (Gx : ZMod r) (Gy : ZMod r) hGns
  let Nsteps := (mids.length + 1) * 2 ^ d
  have hfeq : montStepFast p (A + 2) 4 Gx 1 n = montLadderStepMod p (A + 2) 4 Gx 1 n :=
    funext (montStepFast_eq p (A + 2) 4 Gx 1 n)
  have hfin : ((montLadderStepMod p (A + 2) 4 Gx 1 n)^[Nsteps]
      (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 % p = 0 := by
    rw [← hfeq]
    exact stepChain_sound (montStepFast p (A + 2) 4 Gx 1 n) d (fun st => st.2.1.2 % p = 0)
      (initMask, (1 % p, 0), (Gx % p, 1 % p)) mids hcert
  have hrel0 : TauCeti.Montgomery.LadderRel ((A + 2 : ℕ) : ZMod r) ((4 : ℕ) : ZMod r)
      ⟨(Gx : ZMod r), ((1 : ℕ) : ZMod r)⟩ (n / 2 ^ Nsteps)
      ⟨((1 % p : ℕ) : ZMod r), ((0 : ℕ) : ZMod r)⟩
      ⟨((Gx % p : ℕ) : ZMod r), ((1 % p : ℕ) : ZMod r)⟩ := by
    rw [Nat.div_eq_of_lt hnlt]
    simpa only [zmod_cast_mod_dvd hr_dvd, Nat.cast_one, Nat.cast_zero] using
      TauCeti.Montgomery.LadderRel.zero
        (N := ((A + 2 : ℕ) : ZMod r)) (D := ((4 : ℕ) : ZMod r))
        (S := ⟨(Gx : ZMod r), (1 : ZMod r)⟩)
  have hrel := montLadderStepMod_iterate_dvd hr_dvd (by omega) (A + 2) 4 Gx 1 n Nsteps
    (initMask, (1 % p, 0), (Gx % p, 1 % p)) (fun _ => hmask) hrel0
  simp only [Nat.cast_ofNat, Nat.cast_one] at hrel
  have hz : (((montLadderStepMod p (A + 2) 4 Gx 1 n)^[Nsteps]
      (initMask, (1 % p, 0), (Gx % p, 1 % p))).2.1.2 : ZMod r) = 0 := by
    rw [← zmod_cast_mod_dvd hr_dvd, hfin, Nat.cast_zero]
  have hmul : n • Gr = 0 := montLadderRel_nsmul_eq_zero hp2r A Gx n hGns hGxr hrel hz
  have hGr0 : Gr ≠ 0 := by simp [Gr]
  have hord : addOrderOf Gr = n := addOrderOf_eq_prime_of_nsmul_eq_zero hn hGr0 hmul
  have hdvd_card : n ∣ Nat.card (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point := by
    rw [← hord]
    exact addOrderOf_dvd_natCard Gr
  have hn_le : n ≤ Nat.card (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point :=
    Nat.le_of_dvd Nat.card_pos hdvd_card
  have hhasse := WeierstrassCurve.hasse_bound hchar2
    (TauCeti.Montgomery.model (A : ZMod r) 1)
  rw [ZMod.card] at hhasse
  have hr_lt_s : r < s := by nlinarith
  have h4r_lt_t2 : 4 * (r : ℤ) < (t : ℤ) ^ 2 := by
    have : (r : ℤ) < (s : ℤ) := by exact_mod_cast hr_lt_s
    have ht' : 4 * (s : ℤ) ≤ (t : ℤ) ^ 2 := by exact_mod_cast ht
    linarith
  have hbound_card :
      (Nat.card (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point : ℤ) <
        (r : ℤ) + 1 + (t : ℤ) := by
    have hsq_lt :
        ((Nat.card (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point : ℤ) -
          ((r : ℤ) + 1)) ^ 2 < (t : ℤ) ^ 2 := lt_of_le_of_lt hhasse h4r_lt_t2
    nlinarith
  have hn_le_z : (n : ℤ) ≤
      (Nat.card (TauCeti.Montgomery.model (A : ZMod r) 1).toAffine.Point : ℤ) := by
    exact_mod_cast hn_le
  have hnt_z : (s : ℤ) + (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnt
  have hrs_z : (r : ℤ) + 1 ≤ (s : ℤ) := by exact_mod_cast hr_lt_s
  linarith

end Papers.arxiv_2408_02826
