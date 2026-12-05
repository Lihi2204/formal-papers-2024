module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their
   Maximum BCH bound", arXiv:2402.03965, https://arxiv.org/abs/2402.03965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound", arXiv:2402.03965 (v1), https://arxiv.org/abs/2402.03965. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2402.03965/README.md.
-/

public import Papers.arxiv_2402_03965.MinDistanceBCH

/-!
# Constructions of Cyclic Codes Whose Minimum Distance Equals Their Maximum BCH Bound

This module formalizes the second half of Section 3 of José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, *"Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound"* (`arXiv:2402.03965`):
1. Corollary 20 (`Papers.«arxiv-2402.03965».exists_code_hammingMinDist_eq_maxBCHBound_of_gcd_dvd`),
   constructing $q$-ary cyclic codes with $d(C) = \Delta(C)$ from irreducible/monic divisors of
   $X^n - 1$ over an intermediate field $\mathbb{F}_{q'}$.
2. Corollary 21 (`Papers.«arxiv-2402.03965».card_coprimeCosetReps_mul_orderOf_eq_totient`,
   `Papers.«arxiv-2402.03965».orderOf_two_zmod_eq_of_eq_two_pow_sub_one`,
   `Papers.«arxiv-2402.03965».exists_finset_binaryCyclicCode_hammingMinDist_eq_maxBCHBound`),
   proving that for $n = 2^m - 1$ there exist at least $\phi(n)/m$ binary cyclic codes of length $n$
   whose BCH bound equals their minimum distance.
3. Concrete cyclic code constructions and parameter tables for $(q, n) = (2, 45), (2, 15), (2, 21)$:
   Example 19 (`Papers.«arxiv-2402.03965».example_nineteen_n45`), Example 22
   (`Papers.«arxiv-2402.03965».example_twenty_two_n15`), and Example 23
   (`Papers.«arxiv-2402.03965».example_twenty_three_n21`).

## Main declarations

* `Papers.«arxiv-2402.03965».exists_code_hammingMinDist_eq_maxBCHBound_of_gcd_dvd`,
  `Papers.«arxiv-2402.03965».card_coprimeCosetReps_mul_orderOf_eq_totient`,
  `Papers.«arxiv-2402.03965».orderOf_two_zmod_eq_of_eq_two_pow_sub_one`,
  `Papers.«arxiv-2402.03965».exists_finset_binaryCyclicCode_hammingMinDist_eq_maxBCHBound`.
* `Papers.«arxiv-2402.03965».example_nineteen_n45`,
  `Papers.«arxiv-2402.03965».example_twenty_two_n15`,
  `Papers.«arxiv-2402.03965».example_twenty_three_n21`.

## Source correspondence

* `main.tex`, Section 3 (lines 519–580):
  Example 19 (`\label{diseñando ciclicos}`), Corollary 20 (`\label{NO bch cond suficiente true}`),
  Corollary 21 (`\label{NO bch cond suficiente true con n=q^m-1}`), Example 22
  (`\label{tabla n=15}`), and Example 23 (`\label{tabla n=21}`).
-/

@[expose] public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965

noncomputable section CyclicCodeConstructions
private lemma exists_mul_add_dvd_of_gcd_dvd {n m j t : ℕ} (hm : m ∣ n)
    (hdiv : Nat.gcd j m ∣ t) :
    ∃ k : ℕ, (n / m) * (j * k + t) ≡ 0 [MOD n] := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, by simp [Nat.ModEq]⟩
  · obtain ⟨r, hr⟩ := hdiv
    let d := Nat.gcd j m
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right j (Nat.pos_of_ne_zero hm0)
    have hcop : Nat.Coprime (j / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    let u : (ZMod (m / d))ˣ := ZMod.unitOfCoprime (j / d) hcop
    let k0 : ZMod (m / d) := (↑u⁻¹ : ZMod (m / d)) * ((- (r : ZMod (m / d))))
    refine ⟨k0.val, ?_⟩
    have hm_div_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      (Nat.gcd_dvd_right j m)) hd_pos
    have : NeZero (m / d) := ⟨ne_of_gt hm_div_pos⟩
    have hk0_eq : ((j / d * k0.val + r : ℕ) : ZMod (m / d)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (j / d) hcop]
      change (u : ZMod (m / d)) * ((↑u⁻¹ : ZMod (m / d)) * -(r : ZMod (m / d))) +
        (r : ZMod (m / d)) = 0
      rw [← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
    have hdvd_md : (m / d) ∣ (j / d * k0.val + r) :=
      (ZMod.natCast_eq_zero_iff _ _).mp hk0_eq
    obtain ⟨s, hs⟩ := hdvd_md
    have hm_dvd : m ∣ (j * k0.val + t) := by
      refine ⟨s, ?_⟩
      calc j * k0.val + t
          = d * (j / d * k0.val + r) := by
            rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left j m), hr]
        _ = d * ((m / d) * s) := by rw [hs]
        _ = m * s := by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right j m)]
    obtain ⟨w, hw⟩ := hm_dvd
    rw [Nat.ModEq, Nat.zero_mod]
    have hprod : (n / m) * (j * k0.val + t) = n * w := by
      rw [hw, ← mul_assoc, Nat.div_mul_cancel hm]
    rw [hprod, Nat.mul_mod_right]
/-- Sufficient condition for constructing a cyclic code with `hammingMinDist = maxBCHBound` from a
monic factor `h ∣ X ^ n - 1`: for finite fields `F`, `K` inside `L`
(`(n : F) ≠ 0`, `IsPrimitiveRoot α n`), if `h ∈ K[X]` is a monic divisor of `X ^ n - 1` with
`polyDefiningSet n α (h.map (algebraMap K L)) = cyclotomicCoset (Fintype.card K) j` and
`g := (X ^ n - 1) /ₘ h` (`g.natDegree < n`) satisfies
`(g.map (algebraMap K L)).eval (α ^ j.val) = α ^ t` where
`Nat.gcd j.val (n / Nat.gcd (Fintype.card F - 1) n) ∣ t`, then there exists `k < n` such that
`C = fourierCyclicCode F n α (polyModXn n (X ^ k * g.map (algebraMap K L)))` satisfies
`(C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C` and
`maxBCHBound L C = n - g.natDegree`. -/
theorem exists_code_hammingMinDist_eq_maxBCHBound_of_gcd_dvd {F K L : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [Field L] [Algebra F L] [Algebra K L] {n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {h : K[X]} (hh_monic : h.Monic)
    (hh_dvd : h ∣ X ^ n - 1) {j : ZMod n}
    (hdef_h : polyDefiningSet n α (h.map (algebraMap K L)) =
      cyclotomicCoset (Fintype.card K) j)
    {t : ℕ} (heval_g : (((X ^ n - 1) /ₘ h).map (algebraMap K L)).eval (α ^ j.val) = α ^ t)
    (hgcd : Nat.gcd j.val (n / Nat.gcd (Fintype.card F - 1) n) ∣ t) :
    let g := (X ^ n - 1) /ₘ h
    g.natDegree < n →
    ∃ k < n,
      idftPoly n α (polyModXn n (X ^ k * g.map (algebraMap K L))) ∈
        Set.range (Polynomial.map (algebraMap F L)) ∧
      let C := fourierCyclicCode F n α (polyModXn n (X ^ k * g.map (algebraMap K L)))
      (C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C ∧
      maxBCHBound L C = n - g.natDegree := by
  intro g hg_deg
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  let q := Fintype.card F
  let q' := Fintype.card K
  have hXn_eq : (X ^ n - 1 : K[X]) = h * g := by
    dsimp [g]
    have hmod : (X ^ n - 1 : K[X]) %ₘ h = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hh_monic).mpr hh_dvd
    have hdiv := Polynomial.modByMonic_add_div (X ^ n - 1) h
    rw [hmod, zero_add] at hdiv
    exact hdiv.symm
  have hg_dvd : g ∣ (X ^ n - 1 : K[X]) := ⟨h, by rw [hXn_eq, mul_comm]⟩
  have hm_dvd : (n / Nat.gcd (q - 1) n) ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (q - 1) n)
  obtain ⟨k₀, hk₀_mod⟩ := exists_mul_add_dvd_of_gcd_dvd hm_dvd hgcd
  have hn_div : n / (n / Nat.gcd (q - 1) n) = Nat.gcd (q - 1) n :=
    Nat.div_div_self (Nat.gcd_dvd_right (q - 1) n) (NeZero.ne n)
  rw [hn_div] at hk₀_mod
  have hqm1_dvd : n ∣ (q - 1) * (j.val * k₀ + t) := by
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left (q - 1) n
    have hmul : (q - 1) * (j.val * k₀ + t) = c * (Nat.gcd (q - 1) n * (j.val * k₀ + t)) := by
      calc (q - 1) * (j.val * k₀ + t)
          = (Nat.gcd (q - 1) n * c) * (j.val * k₀ + t) := by rw [← hc]
        _ = c * (Nat.gcd (q - 1) n * (j.val * k₀ + t)) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hk₀_mod) c
  let k := k₀ % n
  have hk_lt : k < n := Nat.mod_lt k₀ (NeZero.pos n)
  refine ⟨k, hk_lt, ?_⟩
  set gL := g.map (algebraMap K L)
  set f := polyModXn n (X ^ k * gL)
  have hmem_f : idftPoly n α f ∈ Set.range (Polynomial.map (algebraMap F L)) := by
    rw [mem_range_map_idftPoly_iff_pow_eq hn hα.pow_eq_one f]
    intro m hm
    let z : ZMod n := (m : ZMod n)
    have hz : z.val = m := ZMod.val_natCast_of_lt hm
    have heval_f : ∀ w : ZMod n, f.eval (α ^ w.val) =
        (α ^ w.val) ^ k * gL.eval (α ^ w.val) := fun w ↦ by
      have hdiv := X_pow_mul_eq_X_pow_sub_one_mul_div_add_polyModXn n k gL
      have hev := congrArg (Polynomial.eval (α ^ w.val)) hdiv
      have hroot : (X ^ n - 1 : L[X]).eval (α ^ w.val) = 0 := by
        rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
          one_pow, sub_self]
      rw [eval_mul, eval_pow, eval_X, eval_add, eval_mul, hroot, zero_mul, zero_add] at hev
      exact hev.symm
    have hpow_k : (α ^ j.val) ^ k = (α ^ j.val) ^ k₀ := by
      have hpow1 : (α ^ j.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
      conv_rhs =>
        rw [show k₀ = k₀ % n + n * (k₀ / n) from (Nat.mod_add_div k₀ n).symm,
          pow_add, pow_mul, hpow1, one_pow, mul_one]
    have hj_pow : (f.eval (α ^ j.val)) ^ q = f.eval (α ^ j.val) := by
      rw [heval_f j, hpow_k, heval_g, ← pow_mul, ← pow_add]
      obtain ⟨r, hr⟩ := hqm1_dvd
      have hq_pos : 1 ≤ q := Fintype.card_pos
      have hq_split : q * (j.val * k₀ + t) = (j.val * k₀ + t) + (q - 1) * (j.val * k₀ + t) := by
        zify [hq_pos]; ring
      rw [← pow_mul, mul_comm (j.val * k₀ + t) q, hq_split, pow_add, hr, pow_mul, hα.pow_eq_one,
        one_pow, mul_one]
    rw [← hz]
    by_cases hmem_h : z ∈ polyDefiningSet n α (h.map (algebraMap K L))
    · rw [hdef_h, mem_cyclotomicCoset] at hmem_h
      obtain ⟨a, _, hza⟩ := hmem_h
      have hcast : (((q' ^ a * j.val : ℕ)) : ZMod n) = z := by
        rw [← hza]; push_cast; rw [ZMod.natCast_zmod_val]
      have hpow_z : α ^ z.val = (α ^ j.val) ^ (q' ^ a) := by
        rw [← hcast, ZMod.val_natCast, mul_comm (q' ^ a) j.val]
        conv_rhs =>
          rw [← pow_mul, show j.val * q' ^ a = (j.val * q' ^ a) % n + n * ((j.val * q' ^ a) / n)
            from (Nat.mod_add_div _ _).symm,
            pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
      have hf_K : ∃ fk : K[X], fk.map (algebraMap K L) = f :=
        ⟨polyModXn n (X ^ k * g), by
          dsimp [f, gL]
          rw [polyModXn_def, polyModXn_def]
          have hmon : (X ^ n - 1 : K[X]).Monic := by
            simpa only [C_1] using monic_X_pow_sub_C (1 : K) (NeZero.ne n)
          have hmap := Polynomial.map_modByMonic (algebraMap K L) hmon (p := X ^ k * g)
          rw [hmap]
          simp⟩
      obtain ⟨fk, hfk⟩ := hf_K
      have hiter : ∀ b : ℕ, ∀ x : L,
          (fk.map (algebraMap K L)).eval (x ^ (q' ^ b)) =
            ((fk.map (algebraMap K L)).eval x) ^ (q' ^ b) := fun b ↦ by
        induction b with
        | zero => intro x; simp
        | succ b ih =>
          intro x
          rw [pow_succ', pow_mul, ih (x ^ q'), eval_map_pow_card, ← pow_mul]
      rw [← hfk, hpow_z, hiter a (α ^ j.val), hfk, ← pow_mul, mul_comm (q' ^ a) q, pow_mul,
        hj_pow]
    · have hprod_z : ((X ^ n - 1 : K[X]).map (algebraMap K L)).eval (α ^ z.val) = 0 := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
      rw [hXn_eq, Polynomial.map_mul, eval_mul] at hprod_z
      have hhz : (h.map (algebraMap K L)).eval (α ^ z.val) ≠ 0 := by
        rwa [mem_polyDefiningSet] at hmem_h
      have hgz : gL.eval (α ^ z.val) = 0 := (mul_eq_zero.mp hprod_z).resolve_left hhz
      rw [heval_f z, hgz, mul_zero, zero_pow Fintype.card_ne_zero]
  have hres := fourierCyclicCode_hammingMinDist_eq_maxBCHBound (F := F) (K := K) (L := L)
    hnL hα hα hg_deg hg_dvd k hmem_f
  exact ⟨hmem_f, hres.1, hres.2.1⟩
/-- Coset count for `coprimeCosetReps q n`: if
`Nat.Coprime q n`, then the number of distinct coprime $q$-cyclotomic cosets
`|A(n)| = (coprimeCosetReps q n).card` satisfies
`(coprimeCosetReps q n).card * orderOf (q : ZMod n) = Nat.totient n` and
`(coprimeCosetReps q n).card = Nat.totient n / orderOf (q : ZMod n)`. -/
theorem card_coprimeCosetReps_mul_orderOf_eq_totient {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) :
    (coprimeCosetReps q n).card * orderOf (q : ZMod n) = Nat.totient n ∧
    (coprimeCosetReps q n).card = Nat.totient n / orderOf (q : ZMod n) := by
  let U : Finset (ZMod n) := Finset.univ.filter fun x : ZMod n ↦ Nat.Coprime x.val n
  have hU_card : U.card = Nat.totient n := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr x.val_lt, (Finset.mem_filter.mp hx).2.symm⟩)
      (fun a _ b _ hab ↦ ZMod.val_injective n hab)
      fun k hk ↦ ⟨(k : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)]
        exact (Finset.mem_filter.mp hk).2.symm⟩,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩
  let uq : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have huq : (uq : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq
  have hord_pos : 0 < orderOf (q : ZMod n) := by
    rw [← huq, orderOf_units]; exact orderOf_pos uq
  have hcop_mul : ∀ (k : ℕ) {a : ZMod n}, Nat.Coprime a.val n →
      Nat.Coprime (((q : ZMod n) ^ k * a).val) n := fun k {a} ha ↦ by
    let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a.val ha
    have hua : (ua : ZMod n) = a :=
      (ZMod.coe_unitOfCoprime a.val ha).trans (ZMod.natCast_zmod_val a)
    have hunit : ((uq ^ k * ua : (ZMod n)ˣ) : ZMod n) = (q : ZMod n) ^ k * a := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, huq, hua]
    rw [← hunit]
    exact ZMod.val_coe_unit_coprime (uq ^ k * ua)
  have hcoset_eq : ∀ {x y : ZMod n}, y ∈ cyclotomicCoset q x →
      cyclotomicCoset q y = cyclotomicCoset q x := fun {x y} hy ↦ by
    obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hy
    ext z
    rw [mem_cyclotomicCoset_iff_exists_pow, mem_cyclotomicCoset_iff_exists_pow]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨j + k, by rw [pow_add, mul_assoc, hj]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    let r := orderOf (q : ZMod n)
    refine ⟨j + (r - k % r), ?_⟩
    have hpow_mod : (q : ZMod n) ^ k = (q : ZMod n) ^ (k % r) :=
      (pow_mod_orderOf (x := (q : ZMod n)) k).symm
    rw [hpow_mod, pow_add, mul_assoc, ← mul_assoc ((q : ZMod n) ^ (r - k % r)), ← pow_add]
    have hadd_r : r - k % r + k % r = r := Nat.sub_add_cancel (Nat.mod_lt k hord_pos).le
    rw [hadd_r, pow_orderOf_eq_one, one_mul, hj]
  have hbiUnion : (coprimeCosetReps q n).biUnion (cyclotomicCoset q) = U := by
    ext x
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨a, ha, hxa⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [coprimeCosetReps_def, Finset.mem_filter] at ha
      obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hxa
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop_mul k ha.2.1⟩
    · have hne : ((cyclotomicCoset q x).image ZMod.val).Nonempty :=
        ⟨x.val, Finset.mem_image.mpr ⟨x, self_mem_cyclotomicCoset q x, rfl⟩⟩
      let m₀ := ((cyclotomicCoset q x).image ZMod.val).min' hne
      have hm₀ : m₀ ∈ (cyclotomicCoset q x).image ZMod.val := Finset.min'_mem _ hne
      obtain ⟨a, ha_mem, ha_val⟩ := Finset.mem_image.mp hm₀
      have hca : cyclotomicCoset q a = cyclotomicCoset q x := hcoset_eq ha_mem
      refine ⟨a, ?_, hca ▸ self_mem_cyclotomicCoset q x⟩
      rw [coprimeCosetReps_def, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
      refine ⟨?_, fun b hb ↦ ?_⟩
      · obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp ha_mem
        exact hcop_mul k (Finset.mem_filter.mp hx).2
      · rw [ha_val]
        exact Finset.min'_le _ b.val (Finset.mem_image.mpr ⟨b, hca ▸ hb, rfl⟩)
  have hdisj : (coprimeCosetReps q n : Set (ZMod n)).PairwiseDisjoint (cyclotomicCoset q) := by
    intro a ha b hb hab
    change Disjoint (cyclotomicCoset q a) (cyclotomicCoset q b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    have hca : cyclotomicCoset q a = cyclotomicCoset q b :=
      (hcoset_eq hza).symm.trans (hcoset_eq hzb)
    rw [Finset.mem_coe, coprimeCosetReps_def, Finset.mem_filter] at ha hb
    have hle1 : a.val ≤ b.val := ha.2.2 b (hca.symm ▸ self_mem_cyclotomicCoset q b)
    have hle2 : b.val ≤ a.val := hb.2.2 a (hca ▸ self_mem_cyclotomicCoset q a)
    exact hab (ZMod.val_injective n (le_antisymm hle1 hle2))
  have hsum : U.card = (coprimeCosetReps q n).card * orderOf (q : ZMod n) := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    have hcongr : ∑ a ∈ coprimeCosetReps q n, (cyclotomicCoset q a).card =
        ∑ _a ∈ coprimeCosetReps q n, orderOf (q : ZMod n) :=
      Finset.sum_congr rfl fun a ha ↦
        card_cyclotomicCoset_eq_orderOf hq ((Finset.mem_filter.mp ha).2.1)
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  rw [hU_card] at hsum
  exact ⟨hsum.symm, by rw [hsum, Nat.mul_div_cancel _ hord_pos]⟩

/-- For `2 ≤ m` and `n = 2 ^ m - 1`, the multiplicative order of `2` in `ZMod n` is `m`. -/
theorem orderOf_two_zmod_eq_of_eq_two_pow_sub_one {m n : ℕ} (hm : 2 ≤ m)
    (hn : n = 2 ^ m - 1) :
    orderOf ((2 : ℕ) : ZMod n) = m := by
  have hpow_ge : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hn_gt1 : 1 < n := by omega
  have h2m : ((2 : ZMod n)) ^ m = 1 := by
    have h1 : (2 ^ m : ℕ) = n + 1 := by omega
    calc ((2 : ZMod n)) ^ m = ((2 ^ m : ℕ) : ZMod n) := by push_cast; rfl
      _ = ((n + 1 : ℕ) : ZMod n) := by rw [h1]
      _ = 1 := by push_cast; simp
  have hdvd : orderOf ((2 : ℕ) : ZMod n) ∣ m := orderOf_dvd_of_pow_eq_one h2m
  have hpos : 0 < orderOf ((2 : ℕ) : ZMod n) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : orderOf ((2 : ℕ) : ZMod n) ≤ m := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf ((2 : ℕ) : ZMod n) < m := lt_of_le_of_ne hle hne
  let r := orderOf ((2 : ℕ) : ZMod n)
  have hr_eq1 : ((2 : ZMod n)) ^ r = 1 := pow_orderOf_eq_one ((2 : ZMod n))
  have h2r_lt : 2 ^ r < n := by
    have h1 : 2 ^ r ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h3 : 2 ≤ 2 ^ (m - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hpos
  have hval : (((2 : ZMod n) ^ r)).val = 2 ^ r := by
    have h2cast : ((2 : ZMod n) ^ r) = ((2 ^ r : ℕ) : ZMod n) := by push_cast; rfl
    rw [h2cast, ZMod.val_natCast_of_lt h2r_lt]
  have hval1 : (1 : ZMod n).val = 1 := by
    have h1cast : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [h1cast, ZMod.val_natCast_of_lt hn_gt1]
  rw [hr_eq1, hval1] at hval
  omega
private lemma eq_of_polySupportZMod_map_eq_zmod_two {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {p₁ p₂ : (ZMod 2)[X]} (hp₁ : p₁.natDegree < n) (hp₂ : p₂.natDegree < n)
    (hsupp : polySupportZMod n (p₁.map (algebraMap (ZMod 2) L)) =
      polySupportZMod n (p₂.map (algebraMap (ZMod 2) L))) :
    p₁ = p₂ := by
  ext i
  by_cases hi : i < n
  · let z : ZMod n := (i : ZMod n)
    have hz : z.val = i := ZMod.val_natCast_of_lt hi
    have hiff : p₁.coeff i ≠ 0 ↔ p₂.coeff i ≠ 0 := by
      have hmem := Finset.ext_iff.mp hsupp z
      rw [mem_polySupportZMod, mem_polySupportZMod, hz, Polynomial.coeff_map, Polynomial.coeff_map,
        map_ne_zero (algebraMap (ZMod 2) L), map_ne_zero (algebraMap (ZMod 2) L)] at hmem
      exact hmem
    have h2 : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact h2 _ _ hiff
  · rw [coeff_eq_zero_of_natDegree_lt (hp₁.trans_le (Nat.not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (hp₂.trans_le (Nat.not_lt.mp hi))]
/-- For `2 ≤ m`, `n = 2 ^ m - 1`, and a finite extension field `L` of `ZMod 2` with
`Fintype.card L = 2 ^ m` and primitive `n`-th root of unity `α : L`, there exists a finite set
`S : Finset (LinearCode (ZMod 2) (Fin n))` of binary cyclic codes of length `n` such that
`S.card = (coprimeCosetReps 2 n).card`, `S.card = Nat.totient n / m`, and every code `C ∈ S`
satisfies `(C : Set (Fin n → ZMod 2)).hammingMinDist = maxBCHBound L C` and
`maxBCHBound L C = m`. -/
theorem exists_finset_binaryCyclicCode_hammingMinDist_eq_maxBCHBound {L : Type*} [Field L]
    [Fintype L] [Algebra (ZMod 2) L] {m n : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : n = 2 ^ m - 1)
    (hcard_L : Fintype.card L = 2 ^ m) {α : L} (hα : IsPrimitiveRoot α n) :
    ∃ S : Finset (LinearCode (ZMod 2) (Fin n)),
      S.card = (coprimeCosetReps 2 n).card ∧
      S.card = Nat.totient n / m ∧
      ∀ C ∈ S,
        (∃ g : (ZMod 2)[X], g ∣ X ^ n - 1 ∧ C = cyclicCodeOfGenPoly n g) ∧
        (C : Set (Fin n → ZMod 2)).hammingMinDist = maxBCHBound L C ∧
        maxBCHBound L C = m := by
  classical
  have hpow_ge : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hn_odd : n % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    omega
  have hn_F : (n : ZMod 2) ≠ 0 := by
    intro h0
    have hdvd : 2 ∣ n := (ZMod.natCast_eq_zero_iff n 2).mp h0
    omega
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) n]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn_F
  have hcop2 : Nat.Coprime 2 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hord : orderOf ((2 : ℕ) : ZMod n) = m := orderOf_two_zmod_eq_of_eq_two_pow_sub_one hm hn
  have hcard_F : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hpow_surj : ∀ x : L, x ≠ 0 → ∃ t : ℕ, x = α ^ t := fun x hx0 ↦ by
    have hinj : Function.Injective (fun i : Fin n ↦ α ^ (i : ℕ)) := fun a b hab ↦
      Fin.ext (hα.pow_inj a.2 b.2 hab)
    have himg : Finset.univ.image (fun i : Fin n ↦ α ^ (i : ℕ)) =
        (Finset.univ : Finset L).erase 0 := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr
          ⟨pow_ne_zero (i : ℕ) (hα.ne_zero (NeZero.ne n)), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard_L,
          Finset.card_image_of_injective _ hinj, Finset.card_fin]
        omega
    have hx_mem : x ∈ (Finset.univ : Finset L).erase 0 :=
      Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
    rw [← himg, Finset.mem_image] at hx_mem
    obtain ⟨i, _, rfl⟩ := hx_mem
    exact ⟨i.1, rfl⟩
  let hOf (j : ZMod n) : (ZMod 2)[X] :=
    mPoly n (descendPoly (ZMod 2)
      (idftPoly n α (indicatorPoly (R := L) n (cyclotomicCoset 2 j)ᶜ)))
  let gOf (j : ZMod n) : (ZMod 2)[X] := (X ^ n - 1) /ₘ hOf j
  have hh_props : ∀ j : ZMod n,
      (hOf j).Monic ∧ hOf j ∣ (X ^ n - 1 : (ZMod 2)[X]) ∧
      polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)) = cyclotomicCoset 2 j ∧
      (X ^ n - 1 : (ZMod 2)[X]) = hOf j * gOf j ∧
      gOf j ∣ (X ^ n - 1 : (ZMod 2)[X]) ∧
      polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)) = (cyclotomicCoset 2 j)ᶜ :=
    fun j ↦ by
      set ε := indicatorPoly (R := L) n (cyclotomicCoset 2 j)ᶜ
      have hmem_ε : idftPoly n α ε ∈
          Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
        refine idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn_F hα
          (natDegree_indicatorPoly_lt _) ?_ ?_
        · ext i
          rw [coeff_hadamardMul]
          by_cases hin : i < n
          · simp only [hin, ↓reduceIte]
            let z : ZMod n := (i : ZMod n)
            have hz : z.val = i := ZMod.val_natCast_of_lt hin
            rw [← hz, coeff_indicatorPoly_val]
            split_ifs <;> simp
          · simp only [hin, ↓reduceIte]
            exact (coeff_eq_zero_of_natDegree_lt
              ((natDegree_indicatorPoly_lt _).trans_le (Nat.not_lt.mp hin))).symm
        · rw [polySupportZMod_indicatorPoly, hcard_F,
            isUnionOfCyclotomicCosets_compl_iff hcop2]
          intro a ha b hb
          obtain ⟨k₁, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp ha
          obtain ⟨k₂, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hb
          exact mem_cyclotomicCoset_iff_exists_pow.mpr ⟨k₂ + k₁, by rw [pow_add, mul_assoc]⟩
      have hmon : (hOf j).Monic := monic_mPoly n _
      have hdvd : hOf j ∣ (X ^ n - 1 : (ZMod 2)[X]) := mPoly_dvd_X_pow_sub_one n _
      have hdef_h : polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)) =
          cyclotomicCoset 2 j := by
        rw [← codeDefiningSet_cyclicCodeOfGenPoly hα hdvd]
        change codeDefiningSet α (fourierCyclicCode (ZMod 2) n α ε) = _
        rw [codeDefiningSet_fourierCyclicCode hnL hα (natDegree_indicatorPoly_lt _) hmem_ε,
          polySupportZMod_indicatorPoly, compl_compl]
      have hXn : (X ^ n - 1 : (ZMod 2)[X]) = hOf j * gOf j := by
        dsimp [gOf]
        have hmod : (X ^ n - 1 : (ZMod 2)[X]) %ₘ hOf j = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div (X ^ n - 1) (hOf j)
        rw [hmod, zero_add] at hdiv
        exact hdiv.symm
      have hg_dvd : gOf j ∣ (X ^ n - 1 : (ZMod 2)[X]) := ⟨hOf j, by rw [hXn, mul_comm]⟩
      have hdef_g : polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)) =
          (cyclotomicCoset 2 j)ᶜ := by
        have hunion : polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)) ∪
            polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)) = Finset.univ := by
          ext z
          simp only [Finset.mem_union, mem_polyDefiningSet, Finset.mem_univ, iff_true]
          have h0 : ((X ^ n - 1 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L)).eval (α ^ z.val) = 0 :=
            by
              simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
                Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one]
              rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
          rw [hXn, Polynomial.map_mul, eval_mul] at h0
          exact mul_eq_zero.mp h0
        have hcard_h : (polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L))).card =
            (hOf j).natDegree := by
          rw [← natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hα
              (by simpa using Polynomial.map_dvd (algebraMap (ZMod 2) L) hdvd),
            Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
        have hcard_g : (polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L))).card =
            (gOf j).natDegree := by
          rw [← natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hα
              (by simpa using Polynomial.map_dvd (algebraMap (ZMod 2) L) hg_dvd),
            Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
        have hdeg_sum : (hOf j).natDegree + (gOf j).natDegree = n := by
          have hd := congrArg Polynomial.natDegree hXn
          rw [← C_1, natDegree_X_pow_sub_C,
            natDegree_mul hmon.ne_zero (ne_zero_of_dvd_X_pow_sub_one hg_dvd)] at hd
          exact hd.symm
        have hdisj : Disjoint (polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)))
            (polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L))) := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
          have hci := Finset.card_union_add_card_inter
            (polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)))
            (polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)))
          rw [hunion, Finset.card_univ, ZMod.card, hcard_h, hcard_g, hdeg_sum] at hci
          omega
        ext z
        rw [Finset.mem_compl, ← hdef_h]
        refine ⟨fun hzg hzh ↦ Finset.disjoint_left.mp hdisj hzh hzg, fun hzh ↦ ?_⟩
        have hz_mem : z ∈ polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)) ∪
            polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)) :=
          hunion.symm ▸ Finset.mem_univ z
        exact (Finset.mem_union.mp hz_mem).resolve_left hzh
      exact ⟨hmon, hdvd, hdef_h, hXn, hg_dvd, hdef_g⟩
  have hex_k : ∀ j ∈ coprimeCosetReps 2 n,
      ∃ k < n,
        idftPoly n α (polyModXn n (X ^ k * (gOf j).map (algebraMap (ZMod 2) L))) ∈
          Set.range (Polynomial.map (algebraMap (ZMod 2) L)) ∧
        let C := fourierCyclicCode (ZMod 2) n α
          (polyModXn n (X ^ k * (gOf j).map (algebraMap (ZMod 2) L)))
        (C : Set (Fin n → ZMod 2)).hammingMinDist = maxBCHBound L C ∧
        maxBCHBound L C = m := fun j hj ↦ by
    obtain ⟨hmon, hdvd, hdef_h, hXn, hg_dvd, hdef_g⟩ := hh_props j
    have hj_cop : Nat.Coprime j.val n := (Finset.mem_filter.mp hj).2.1
    have hcard_coset : (cyclotomicCoset 2 j).card = m := by
      rw [card_cyclotomicCoset_eq_orderOf hcop2 hj_cop, hord]
    have hdeg_h : (hOf j).natDegree = m := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective,
        natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hα
          (by simpa using Polynomial.map_dvd (algebraMap (ZMod 2) L) hdvd),
        hdef_h, hcard_coset]
    have hdeg_sum : (hOf j).natDegree + (gOf j).natDegree = n := by
      have hd := congrArg Polynomial.natDegree hXn
      rw [← C_1, natDegree_X_pow_sub_C,
        natDegree_mul hmon.ne_zero (ne_zero_of_dvd_X_pow_sub_one hg_dvd)] at hd
      exact hd.symm
    have hg_deg : (gOf j).natDegree < n := by omega
    have hj_not_g : j ∉ polyDefiningSet n α ((gOf j).map (algebraMap (ZMod 2) L)) := by
      rw [hdef_g, Finset.mem_compl, not_not]
      exact self_mem_cyclotomicCoset 2 j
    rw [mem_polyDefiningSet] at hj_not_g
    obtain ⟨t, ht⟩ := hpow_surj _ hj_not_g
    have hgcd_dvd : Nat.gcd j.val (n / Nat.gcd (Fintype.card (ZMod 2) - 1) n) ∣ t := by
      rw [hcard_F, show 2 - 1 = 1 by rfl, Nat.gcd_one_left, Nat.div_one, hj_cop.gcd_eq_one]
      exact one_dvd t
    have hdef_h' : polyDefiningSet n α ((hOf j).map (algebraMap (ZMod 2) L)) =
        cyclotomicCoset (Fintype.card (ZMod 2)) j := by rwa [hcard_F]
    obtain ⟨k, hk_lt, hmem_k, hdist_k, hmax_k⟩ :=
      exists_code_hammingMinDist_eq_maxBCHBound_of_gcd_dvd (F := ZMod 2) (K := ZMod 2) (L := L)
        hn_F hα hmon hdvd hdef_h' ht hgcd_dvd hg_deg
    refine ⟨k, hk_lt, hmem_k, hdist_k, ?_⟩
    have hg_eq : (X ^ n - 1) /ₘ hOf j = gOf j := rfl
    rw [hmax_k, hg_eq]; omega
  let kOf (j : ZMod n) : ℕ :=
    if hj : j ∈ coprimeCosetReps 2 n then Classical.choose (hex_k j hj) else 0
  let codeOf (j : ZMod n) : LinearCode (ZMod 2) (Fin n) :=
    fourierCyclicCode (ZMod 2) n α
      (polyModXn n (X ^ kOf j * (gOf j).map (algebraMap (ZMod 2) L)))
  have hinj_code : Set.InjOn codeOf (coprimeCosetReps 2 n) := fun j₁ hj₁ j₂ hj₂ hC_eq ↦ by
    rw [Finset.mem_coe] at hj₁ hj₂
    have hk₁ := Classical.choose_spec (hex_k j₁ hj₁)
    have hk₂ := Classical.choose_spec (hex_k j₂ hj₂)
    have hk₁_eq : kOf j₁ = Classical.choose (hex_k j₁ hj₁) := dite_eq_left hj₁
    have hk₂_eq : kOf j₂ = Classical.choose (hex_k j₂ hj₂) := dite_eq_left hj₂
    set f₁ := polyModXn n (X ^ kOf j₁ * (gOf j₁).map (algebraMap (ZMod 2) L))
    set f₂ := polyModXn n (X ^ kOf j₂ * (gOf j₂).map (algebraMap (ZMod 2) L))
    have hmem₁ : idftPoly n α f₁ ∈ Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
      dsimp [f₁]; rw [hk₁_eq]; exact hk₁.2.1
    have hmem₂ : idftPoly n α f₂ ∈ Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
      dsimp [f₂]; rw [hk₂_eq]; exact hk₂.2.1
    have hdef_eq : codeDefiningSet α (codeOf j₁) = codeDefiningSet α (codeOf j₂) := by
      rw [hC_eq]
    rw [codeDefiningSet_fourierCyclicCode hnL hα (natDegree_polyModXn_lt _) hmem₁,
      codeDefiningSet_fourierCyclicCode hnL hα (natDegree_polyModXn_lt _) hmem₂,
      compl_inj_iff] at hdef_eq
    have hf_map : ∀ j : ZMod n,
        (polyModXn n (X ^ kOf j * gOf j)).map (algebraMap (ZMod 2) L) =
          polyModXn n (X ^ kOf j * (gOf j).map (algebraMap (ZMod 2) L)) := fun j ↦ by
      rw [polyModXn_def, polyModXn_def]
      have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := by
        simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)
      rw [Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon]; simp
    rw [← hf_map j₁, ← hf_map j₂] at hdef_eq
    have hp_eq : polyModXn n (X ^ kOf j₁ * gOf j₁) = polyModXn n (X ^ kOf j₂ * gOf j₂) :=
      eq_of_polySupportZMod_map_eq_zmod_two (natDegree_polyModXn_lt _)
        (natDegree_polyModXn_lt _) hdef_eq
    have hf_eq : f₁ = f₂ := by
      dsimp [f₁, f₂]; rw [← hf_map j₁, ← hf_map j₂, hp_eq]
    have hdef_f : polyDefiningSet n α f₁ = polyDefiningSet n α f₂ := by rw [hf_eq]
    dsimp [f₁, f₂] at hdef_f
    have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
    rw [polyDefiningSet_polyModXn_X_pow_mul hα.pow_eq_one hα0,
      polyDefiningSet_polyModXn_X_pow_mul hα.pow_eq_one hα0,
      (hh_props j₁).2.2.2.2.2, (hh_props j₂).2.2.2.2.2, compl_inj_iff] at hdef_f
    rw [coprimeCosetReps_def, Finset.mem_filter] at hj₁ hj₂
    have hle1 : j₁.val ≤ j₂.val :=
      hj₁.2.2 j₂ (hdef_f.symm ▸ self_mem_cyclotomicCoset 2 j₂)
    have hle2 : j₂.val ≤ j₁.val :=
      hj₂.2.2 j₁ (hdef_f ▸ self_mem_cyclotomicCoset 2 j₁)
    exact ZMod.val_injective n (le_antisymm hle1 hle2)
  have hcard_S : ((coprimeCosetReps 2 n).image codeOf).card = (coprimeCosetReps 2 n).card :=
    Finset.card_image_of_injOn hinj_code
  refine ⟨(coprimeCosetReps 2 n).image codeOf, hcard_S, ?_, ?_⟩
  · rw [hcard_S, ← hord]
    exact (card_coprimeCosetReps_mul_orderOf_eq_totient hcop2).2
  · intro C hC
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC
    have hk := Classical.choose_spec (hex_k j hj)
    have hk_eq : kOf j = Classical.choose (hex_k j hj) := dite_eq_left hj
    refine ⟨⟨mPoly n (descendPoly (ZMod 2)
        (idftPoly n α (polyModXn n (X ^ kOf j * (gOf j).map (algebraMap (ZMod 2) L))))),
      mPoly_dvd_X_pow_sub_one n _, rfl⟩, ?_, ?_⟩
    · dsimp [codeOf]; rw [hk_eq]; exact hk.2.2.1
    · dsimp [codeOf]; rw [hk_eq]; exact hk.2.2.2
end CyclicCodeConstructions
section ConcreteExamples
/-- Concrete cyclic code design verification for $q = 2, n = 45$:
$A(45) = \{1, 7\}$, the shifted polynomial $f = \overline{X^5 g}$ has support
$\mathbb{Z}_{45} \setminus D$ where $D = C_2(1) \cup C_2(3) \cup C_2(9) \cup C_2(21)$ has
$|D| = 24$ ($\dim C = 21$), contains the three consecutive runs $\{1, 2, 3, 4\}$,
$\{16, 17, 18, 19\}$, and $\{31, 32, 33, 34\}$, and has $\mathrm{BCH}(D) = \mathrm{BCH}(7 \cdot D)
= 5$; removing $C_2(21)$ yields $D' = D \setminus C_2(21) = C_2(1) \cup C_2(3) \cup C_2(9)$ with
$|D'| = 20$ ($\dim C' = 25$), $\{1, 2, 3, 4\} \subseteq D'$, and
$\mathrm{BCH}(D') = \mathrm{BCH}(7 \cdot D') = 5$. -/
theorem example_nineteen_n45 :
    let D : Finset (ZMod 45) :=
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9 ∪ cyclotomicCoset 2 21
    let D' : Finset (ZMod 45) :=
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
    coprimeCosetReps 2 45 = {1, 7} ∧
    cyclotomicCoset 2 (3 : ZMod 45) = {3, 6, 12, 24} ∧
    D.card = 24 ∧
    ({1, 2, 3, 4} : Finset (ZMod 45)) ⊆ D ∧
    ({16, 17, 18, 19} : Finset (ZMod 45)) ⊆ D ∧
    ({31, 32, 33, 34} : Finset (ZMod 45)) ⊆ D ∧
    definingSetBCHBound D = 5 ∧
    definingSetBCHBound (D.image ((7 : ZMod 45) * ·)) = 5 ∧
    D'.card = 20 ∧
    ({1, 2, 3, 4} : Finset (ZMod 45)) ⊆ D' ∧
    definingSetBCHBound D' = 5 ∧
    definingSetBCHBound (D'.image ((7 : ZMod 45) * ·)) = 5 := by
  dsimp only
  have hc12 : ∀ a : ZMod 45,
      cyclotomicCoset 2 a = (Finset.range 12).image fun k ↦ (2 : ZMod 45) ^ k * a :=
    cyclotomicCoset_eq_image_range (by decide) (by decide)
  refine ⟨by decide, ?_⟩
  rw [hc12 1, hc12 3, hc12 9, hc12 21]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
    definingSetBCHBound_eq_of_run (by decide) 0 11 (by decide),
    by decide, by decide,
    definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
    definingSetBCHBound_eq_of_run (by decide) 0 26 (by decide)⟩
/-- Concrete cyclic code table verification for $q = 2, n = 15$: $A(15) = \{1, 7\}$,
$|A(15)| = \phi(15) / 4 = 2$, and the defining sets $D_\alpha(C) = \mathbb{Z}_{15} \setminus
\mathrm{supp}(f)$ corresponding to $f = \overline{X g_2}$, $\overline{X g_3}$,
$\overline{X^3 g_4}$, and $h_2 h_3 h_5$ yield binary cyclic codes of length 15 with parameters
$(k, \Delta = d)$ equal to $(10, 2)$, $(8, 4)$, $(8, 4)$, and $(7, 5)$ respectively. -/
theorem example_twenty_two_n15 :
    let D₂ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 3
    let D₃ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 7
    let D₄ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 5
    let D' : Finset (ZMod 15) := cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 7
    coprimeCosetReps 2 15 = {1, 7} ∧
    Nat.totient 15 / 4 = 2 ∧
    15 - D₂.card = 10 ∧ definingSetBCHBound D₂ = 2 ∧
      definingSetBCHBound (D₂.image ((7 : ZMod 15) * ·)) = 2 ∧
    15 - D₃.card = 8 ∧ definingSetBCHBound D₃ = 4 ∧
      definingSetBCHBound (D₃.image ((7 : ZMod 15) * ·)) = 4 ∧
    15 - D₄.card = 8 ∧ definingSetBCHBound D₄ = 4 ∧
      definingSetBCHBound (D₄.image ((7 : ZMod 15) * ·)) = 4 ∧
    15 - D'.card = 7 ∧ definingSetBCHBound D' = 5 ∧
      definingSetBCHBound (D'.image ((7 : ZMod 15) * ·)) = 5 := by
  dsimp only
  rw [definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl,
    definingSetBCHBound_eq_supportApparentDist_compl]
  decide
/-- Concrete cyclic code table verification for $q = 2, n = 21$: $A(21) = \{1, 5\}$, and the
defining sets $D_\alpha(C) = \mathbb{Z}_{21} \setminus \mathrm{supp}(f)$ for
$f = \overline{X g_2}$, $g_3$, $\overline{X^3 g_4}$, $\overline{X g_5}$, $\overline{X^5 g_6}$, and
$h_1 h_3 h_5 h_6$ yield binary cyclic codes of length 21 with parameters
$(k, \Delta = d)$ equal to $(14, 2)$, $(12, 3)$, $(12, 3)$, $(8, 6)$, $(8, 6)$, and $(10, 5)$
respectively. -/
theorem example_twenty_three_n21 :
    let D₂ : Finset (ZMod 21) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
    let D₃ : Finset (ZMod 21) := cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 5
    let D₄ : Finset (ZMod 21) := cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 9
    let D₅ : Finset (ZMod 21) :=
      cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 9
    let D₆ : Finset (ZMod 21) :=
      cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
    let D' : Finset (ZMod 21) :=
      cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 7 ∪ cyclotomicCoset 2 9
    coprimeCosetReps 2 21 = {1, 5} ∧
    21 - D₂.card = 14 ∧ definingSetBCHBound D₂ = 2 ∧
      definingSetBCHBound (D₂.image ((5 : ZMod 21) * ·)) = 2 ∧
    21 - D₃.card = 12 ∧ definingSetBCHBound D₃ = 3 ∧
      definingSetBCHBound (D₃.image ((5 : ZMod 21) * ·)) = 3 ∧
    21 - D₄.card = 12 ∧ definingSetBCHBound D₄ = 3 ∧
      definingSetBCHBound (D₄.image ((5 : ZMod 21) * ·)) = 3 ∧
    21 - D₅.card = 8 ∧ definingSetBCHBound D₅ = 6 ∧
      definingSetBCHBound (D₅.image ((5 : ZMod 21) * ·)) = 6 ∧
    21 - D₆.card = 8 ∧ definingSetBCHBound D₆ = 6 ∧
      definingSetBCHBound (D₆.image ((5 : ZMod 21) * ·)) = 6 ∧
    21 - D'.card = 10 ∧ definingSetBCHBound D' = 5 ∧
      definingSetBCHBound (D'.image ((5 : ZMod 21) * ·)) = 5 := by
  dsimp only
  exact ⟨by decide,
    by decide, definingSetBCHBound_eq_of_run (by decide) 1 0 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 1 0 (by decide),
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 5 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 5 (by decide),
    by decide, definingSetBCHBound_eq_of_run (by decide) 1 17 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 5 0 (by decide),
    by decide, definingSetBCHBound_eq_of_run (by decide) 5 0 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 1 17 (by decide),
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 17 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)⟩
end ConcreteExamples

end Papers.arxiv_2402_03965
