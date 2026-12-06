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
original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03965.BinPolyHelpers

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
  Example 19, Corollary 20, Corollary 21, Example 22, and Example 23.
-/

public section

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
/-- Concrete cyclic code design verification for $q = 2, n = 45$ (**Example 19**):
$A(45) = \{1, 7\}$, `g ∣ X ^ 45 - 1`, `g(1) = 1`, `g(β^3) = β^30`, `D_β(g) = (C_2(0) ∪ C_2(3))ᶜ`,
the shifted polynomial $f = \overline{X^5 g}$ yields $C = (\varphi^{-1}_{\beta, f})$ with
$D_\beta(C) = D = C_2(1) \cup C_2(3) \cup C_2(9) \cup C_2(21)$, $|D| = 24$, $\dim C = 21$, and
$d(C) = \Delta(C) = 5$; removing $C_2(21)$ gives $C' \ge C$ with $D_\beta(C') = D'$, $|D'| = 20$,
$\dim C' = 25$, and $d(C') = \Delta(C') = 5$. -/
theorem example_nineteen_n45 {L : Type*} [Field L] [Algebra (ZMod 2) L] {β : L}
    (hβ : IsPrimitiveRoot β 45) (hβ_min : β ^ 12 + β ^ 3 + 1 = 0) :
    let Sg : Finset ℕ :=
      {40, 39, 38, 36, 35, 32, 30, 25, 24, 23, 21, 20, 17, 15, 10, 9, 8, 6, 5, 2, 0}
    let g := binPoly Sg
    let f := polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))
    let D : Finset (ZMod 45) :=
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9 ∪ cyclotomicCoset 2 21
    let D' : Finset (ZMod 45) :=
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
    let C := fourierCyclicCode (ZMod 2) 45 β f
    let C' := fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ)
    coprimeCosetReps 2 45 = {1, 7} ∧
    cyclotomicCoset 2 (3 : ZMod 45) = {3, 6, 12, 24} ∧
    g ∣ X ^ 45 - 1 ∧
    g.natDegree = 40 ∧
    polyWeight g = 21 ∧
    (g.map (algebraMap (ZMod 2) L)).eval 1 = 1 ∧
    (g.map (algebraMap (ZMod 2) L)).eval (β ^ 3) = β ^ 30 ∧
    polyDefiningSet 45 β (g.map (algebraMap (ZMod 2) L)) =
      (cyclotomicCoset 2 (0 : ZMod 45) ∪ cyclotomicCoset 2 3)ᶜ ∧
    idftPoly 45 β f ∈ Set.range (Polynomial.map (algebraMap (ZMod 2) L)) ∧
    D.card = 24 ∧
    ({1, 2, 3, 4} : Finset (ZMod 45)) ⊆ D ∧
    ({16, 17, 18, 19} : Finset (ZMod 45)) ⊆ D ∧
    ({31, 32, 33, 34} : Finset (ZMod 45)) ⊆ D ∧
    definingSetBCHBound D = 5 ∧
    definingSetBCHBound (D.image ((7 : ZMod 45) * ·)) = 5 ∧
    codeDefiningSet β C = D ∧
    Module.finrank (ZMod 2) C = 21 ∧
    (C : Set (Fin 45 → ZMod 2)).hammingMinDist = maxBCHBound L C ∧
    maxBCHBound L C = 5 ∧
    D'.card = 20 ∧
    ({1, 2, 3, 4} : Finset (ZMod 45)) ⊆ D' ∧
    definingSetBCHBound D' = 5 ∧
    definingSetBCHBound (D'.image ((7 : ZMod 45) * ·)) = 5 ∧
    C ≤ C' ∧
    codeDefiningSet β C' = D' ∧
    Module.finrank (ZMod 2) C' = 25 ∧
    (C' : Set (Fin 45 → ZMod 2)).hammingMinDist = maxBCHBound L C' ∧
    maxBCHBound L C' = 5 := by
  dsimp only
  have hc12 : ∀ a : ZMod 45,
      cyclotomicCoset 2 a = (Finset.range 12).image fun k ↦ (2 : ZMod 45) ^ k * a :=
    cyclotomicCoset_eq_image_range (by decide) (by decide)
  have hC0 : cyclotomicCoset 2 (0 : ZMod 45) = {0} := by rw [hc12]; decide
  have hC1 : cyclotomicCoset 2 (1 : ZMod 45) =
      {1, 2, 4, 8, 16, 17, 19, 23, 31, 32, 34, 38} := by rw [hc12]; decide
  have hC3 : cyclotomicCoset 2 (3 : ZMod 45) = {3, 6, 12, 24} := by rw [hc12]; decide
  have hC5 : cyclotomicCoset 2 (5 : ZMod 45) = {5, 10, 20, 25, 35, 40} := by rw [hc12]; decide
  have hC7 : cyclotomicCoset 2 (7 : ZMod 45) =
      {7, 11, 13, 14, 22, 26, 28, 29, 37, 41, 43, 44} := by rw [hc12]; decide
  have hC9 : cyclotomicCoset 2 (9 : ZMod 45) = {9, 18, 27, 36} := by rw [hc12]; decide
  have hC15 : cyclotomicCoset 2 (15 : ZMod 45) = {15, 30} := by rw [hc12]; decide
  have hC21 : cyclotomicCoset 2 (21 : ZMod 45) = {21, 33, 39, 42} := by rw [hc12]; decide
  let Sg : Finset ℕ :=
    {40, 39, 38, 36, 35, 32, 30, 25, 24, 23, 21, 20, 17, 15, 10, 9, 8, 6, 5, 2, 0}
  let g := binPoly Sg
  have hg_dvd : g ∣ X ^ 45 - 1 := by
    refine ⟨binPoly {5, 4, 2, 0}, ?_⟩
    dsimp only [g]
    rw [X_pow_sub_one_eq_binPoly (by decide), eq_comm, binPoly_mul_eq_binPoly_iff]
    decide
  have hg_deg : g.natDegree = 40 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hg_wt : polyWeight g = 21 := by
    rw [polyWeight_binPoly]; decide
  have hM : ((binPoly {12, 3, 0}).map (algebraMap (ZMod 2) L)).eval β = 0 := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa [add_assoc] using hβ_min
  have hg1 : (g.map (algebraMap (ZMod 2) L)).eval 1 = 1 := by
    rw [show g = binPoly Sg from rfl, binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X, one_pow,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : Sg.card = 21 := by decide
    have h21 : ((21 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap (ZMod 2) L) 21,
        show ((21 : ℕ) : ZMod 2) = 1 from by decide, map_one]
    rw [hcard, h21]
  have hg3 : (g.map (algebraMap (ZMod 2) L)).eval (β ^ 3) = β ^ 30 := by
    have hf3 : ((binPoly (Sg.image (· + 5))).map (algebraMap (ZMod 2) L)).eval (β ^ 3) = 1 := by
      simpa using eval_binPoly_pow_eq_of_factor (S := Sg.image (· + 5))
        (Q := {30, 27, 18, 15}) (R := {42, 39, 33, 30, 21, 15}) hβ.pow_eq_one hM 3 1
        (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide)
    have hf3' : (g.map (algebraMap (ZMod 2) L)).eval (β ^ 3) * (β ^ 3) ^ 5 = 1 := by
      rw [binPoly_image_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        eval_mul, eval_pow, eval_X, mul_comm] at hf3
      exact hf3
    calc (g.map (algebraMap (ZMod 2) L)).eval (β ^ 3)
        = (g.map (algebraMap (ZMod 2) L)).eval (β ^ 3) * (β ^ 3) ^ 5 * β ^ 30 := by
          rw [mul_assoc, ← pow_mul, ← pow_add, show 3 * 5 + 30 = 45 by rfl, hβ.pow_eq_one, mul_one]
      _ = 1 * β ^ 30 := by rw [hf3']
      _ = β ^ 30 := one_mul _
  have hdef_g : polyDefiningSet 45 β (g.map (algebraMap (ZMod 2) L)) =
      (cyclotomicCoset 2 (0 : ZMod 45) ∪ cyclotomicCoset 2 3)ᶜ := by
    refine polyDefiningSet_map_eq_of_subset_of_card hβ hg_dvd (fun z hz ↦ ?_) ?_
    · have hcos_sub : (cyclotomicCoset 2 (0 : ZMod 45) ∪ cyclotomicCoset 2 3)ᶜ ⊆
          cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 7 ∪
            cyclotomicCoset 2 9 ∪ cyclotomicCoset 2 15 ∪ cyclotomicCoset 2 21 := by
        rw [hC0, hC3, hC1, hC5, hC7, hC9, hC15, hC21]; decide
      have hcos_def : IsUnionOfCyclotomicCosets 2
          (polyDefiningSet 45 β (g.map (algebraMap (ZMod 2) L))) := by
        simpa [ZMod.card 2] using isUnionOfCyclotomicCosets_polyDefiningSet_map hβ.pow_eq_one g
      have hmem_rep : ∀ (a : ZMod 45) (Q R : Finset ℕ),
          binPowEvalSet 45 Sg a.val 0 = R → binPoly {12, 3, 0} * binPoly Q = binPoly R →
          cyclotomicCoset 2 a ⊆ polyDefiningSet 45 β (g.map (algebraMap (ZMod 2) L)) := by
        intro a Q R hR hmul z hz'
        refine hcos_def a ?_ z hz'
        rw [mem_polyDefiningSet]
        simpa using eval_binPoly_pow_eq_of_factor (S := Sg) hβ.pow_eq_one hM a.val 0 hR hmul
      have hz' := hcos_sub hz
      simp only [Finset.mem_union] at hz'
      rcases hz' with ((((hz1 | hz5) | hz7) | hz9) | hz15) | hz21
      · exact hmem_rep 1 {28, 27, 26, 24, 23, 20, 19, 17, 16, 13, 11, 10, 9, 8, 3, 2, 0} Sg
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz1
      · exact hmem_rep 5 {28, 23, 19, 18, 16, 14, 13, 11, 10, 9, 8, 6, 5, 3, 0}
          {40, 35, 30, 25, 20, 15, 10, 5, 0}
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz5
      · exact hmem_rep 7 {32, 30, 29, 28, 19, 16, 15, 14, 13, 10, 8, 5, 0}
          {44, 42, 41, 40, 35, 33, 30, 29, 27, 26, 25, 20, 18, 15, 14, 12, 11, 10, 5, 3, 0}
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz7
      · exact hmem_rep 9 {24, 12, 6, 3, 0} {36, 27, 18, 9, 0}
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz9
      · exact hmem_rep 15 {18, 9, 6, 3, 0} {30, 15, 0}
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz15
      · exact hmem_rep 21 {30, 24, 15, 12, 6, 3, 0} {42, 36, 33, 30, 15, 9, 0}
          (by decide) (by rw [binPoly_mul_eq_binPoly_iff]; decide) hz21
    · rw [hC0, hC3, hg_deg]; decide
  have hn : ((45 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((45 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 45]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hSg_lt : ∀ i ∈ Sg, i < 45 := by decide
  have hf_bin : polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)) =
      (binPoly (Sg.image fun i ↦ (i + 5) % 45)).map (algebraMap (ZMod 2) L) := by
    have hmon : (X ^ 45 - 1 : (ZMod 2)[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (by decide)
    have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon (p := X ^ 5 * g)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.map_one] at hmap
    rw [← polyModXn_def, ← polyModXn_def] at hmap
    exact hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
      (polyModXn_X_pow_mul_binPoly 5 hSg_lt))
  have hf_deg : (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))).natDegree < 45 :=
    natDegree_polyModXn_lt _
  have hsupp_f : polySupportZMod 45 (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))) =
      (Sg.image fun i ↦ (i + 5) % 45).image (fun i : ℕ ↦ (i : ZMod 45)) := by
    rw [hf_bin]
    have h1 : polySupportZMod 45 ((binPoly (Sg.image fun i ↦ (i + 5) % 45)).map
        (algebraMap (ZMod 2) L)) =
        polySupportZMod 45 (binPoly (Sg.image fun i ↦ (i + 5) % 45)) := by
      ext z; simp [mem_polySupportZMod, Polynomial.coeff_map]
    rw [h1, polySupportZMod_binPoly (fun i hi ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))]
  have hf_idem : hadamardMul 45 (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)))
      (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))) =
      polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)) := by
    rw [hf_bin]
    ext k
    rw [coeff_hadamardMul]
    by_cases hkn : k < 45
    · simp only [hkn, ↓reduceIte, Polynomial.coeff_map, coeff_binPoly]
      split_ifs <;> simp
    · simp only [hkn, ↓reduceIte, Polynomial.coeff_map]
      rw [coeff_eq_zero_of_natDegree_lt
        ((natDegree_binPoly_lt (by decide) fun i hi ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide)).trans_le
          (Nat.not_lt.mp hkn)), map_zero]
  have hf_coset : IsUnionOfCyclotomicCosets 2
      (polySupportZMod 45 (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)))) := by
    rw [hsupp_f, isUnionOfCyclotomicCosets_iff_forall_mul_mem]
    decide
  have hf_mem : idftPoly 45 β (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn hβ hf_deg hf_idem
      (by simpa [ZMod.card 2] using hf_coset)
  have hdef_C : codeDefiningSet β (fourierCyclicCode (ZMod 2) 45 β
      (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)))) =
      cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9 ∪ cyclotomicCoset 2 21 := by
    rw [codeDefiningSet_fourierCyclicCode hnL hβ hf_deg hf_mem, hsupp_f,
      hC1, hC3, hC9, hC21]
    decide
  have hC_cor := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hβ hβ
    (by omega : g.natDegree < 45) hg_dvd 5 hf_mem
  have hC_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 45 β
      (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L)))) = 21 := by
    rw [fourierCyclicCode_finrank_eq_polyWeight hnL hβ hβ (by omega) 5 hf_mem, hg_wt]
  set D' : Finset (ZMod 45) := cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 9
  have hD'_cos : IsUnionOfCyclotomicCosets 2 D' := by
    rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]
    dsimp only [D']
    rw [hC1, hC3, hC9]
    decide
  have hmem_D' : idftPoly 45 β (indicatorPoly (R := L) 45 D'ᶜ) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    refine idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn hβ
      (natDegree_indicatorPoly_lt _) (hadamardMul_indicatorPoly_self _) ?_
    rw [polySupportZMod_indicatorPoly,
      isUnionOfCyclotomicCosets_compl_iff (coprime_card_of_natCast_ne_zero hn), ZMod.card 2]
    exact hD'_cos
  have hdef_C' : codeDefiningSet β (fourierCyclicCode (ZMod 2) 45 β
      (indicatorPoly (R := L) 45 D'ᶜ)) = D' := by
    rw [codeDefiningSet_fourierCyclicCode hnL hβ (natDegree_indicatorPoly_lt _) hmem_D',
      polySupportZMod_indicatorPoly, compl_compl]
  have hC'_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 45 β
      (indicatorPoly (R := L) 45 D'ᶜ)) = 25 := by
    rw [fourierCyclicCode_def, finrank_cyclicCodeOfPoly hβ, ← codeDefiningSet_cyclicCodeOfPoly hβ,
      ← fourierCyclicCode_def, hdef_C']
    dsimp only [D']
    rw [hC1, hC3, hC9]
    decide
  have hC_le_C' : fourierCyclicCode (ZMod 2) 45 β
      (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))) ≤
      fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ) := by
    intro c hc
    rw [fourierCyclicCode_def, cyclicCodeOfPoly_def,
      mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hβ (mPoly_dvd_X_pow_sub_one 45 _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def] at hc ⊢
    rw [hdef_C] at hc
    rw [hdef_C']
    exact Finset.Subset.trans Finset.subset_union_left hc
  have hC_bot : fourierCyclicCode (ZMod 2) 45 β
      (polyModXn 45 (X ^ 5 * g.map (algebraMap (ZMod 2) L))) ≠ ⊥ := fun h0 ↦ by
    have := congrArg (fun C : LinearCode (ZMod 2) (Fin 45) ↦ Module.finrank (ZMod 2) C) h0
    rw [hC_dim, finrank_bot] at this
    omega
  have hC'_max : maxBCHBound L (fourierCyclicCode (ZMod 2) 45 β
      (indicatorPoly (R := L) 45 D'ᶜ)) = 5 := by
    rw [maxBCHBound_eq_sup_coprimeCosetReps hn hβ, hdef_C', ZMod.card 2]
    have hreps : coprimeCosetReps 2 45 = {1, 7} := by decide
    rw [hreps]
    have hb1 : definingSetBCHBound D' = 5 := by
      dsimp [D']; rw [hC1, hC3, hC9]
      exact definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)
    have hb7 : definingSetBCHBound (D'.image ((7 : ZMod 45) * ·)) = 5 := by
      dsimp [D']; rw [hC1, hC3, hC9]
      exact definingSetBCHBound_eq_of_run (by decide) 0 26 (by decide)
    simp [hb1, hb7]
  have hC'_eq : (fourierCyclicCode (ZMod 2) 45 β
      (indicatorPoly (R := L) 45 D'ᶜ) : Set (Fin 45 → ZMod 2)).hammingMinDist =
      maxBCHBound L (fourierCyclicCode (ZMod 2) 45 β (indicatorPoly (R := L) 45 D'ᶜ)) := by
    have h1 : maxBCHBound L (fourierCyclicCode (ZMod 2) 45 β
        (indicatorPoly (R := L) 45 D'ᶜ)) ≤
        (fourierCyclicCode (ZMod 2) 45 β
          (indicatorPoly (R := L) 45 D'ᶜ) : Set (Fin 45 → ZMod 2)).hammingMinDist := by
      rw [fourierCyclicCode_def, cyclicCodeOfPoly_def,
        maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one 45 _)]
      exact codeApparentDist_le_hammingMinDist L hnL _
    have h2 : (fourierCyclicCode (ZMod 2) 45 β
          (indicatorPoly (R := L) 45 D'ᶜ) : Set (Fin 45 → ZMod 2)).hammingMinDist ≤ 5 := by
      have hle := hammingMinDist_le_of_le hC_bot hC_le_C'
      rw [hC_cor.1, hC_cor.2.1, hg_deg] at hle
      exact hle
    omega
  refine ⟨by decide, ?_⟩
  have h_arith : cyclotomicCoset 2 (3 : ZMod 45) = {3, 6, 12, 24} ∧
      D'.card = 20 ∧ ({1, 2, 3, 4} : Finset (ZMod 45)) ⊆ D' := by
    dsimp [D']; rw [hC1, hC3, hC9]; decide
  refine ⟨h_arith.1, hg_dvd, hg_deg, hg_wt, hg1, hg3, hdef_g, hf_mem, ?_, ?_, ?_, ?_, ?_, ?_,
    hdef_C, hC_dim, hC_cor.1, by rw [hC_cor.2.1, hg_deg], h_arith.2.1, h_arith.2.2, ?_, ?_,
    hC_le_C', hdef_C', hC'_dim, hC'_eq, hC'_max⟩
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]; decide
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]; decide
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]; decide
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]; decide
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]
    exact definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)
  · dsimp only [D']; rw [hC1, hC3, hC9, hC21]
    exact definingSetBCHBound_eq_of_run (by decide) 0 11 (by decide)
  · dsimp [D']; rw [hC1, hC3, hC9]
    exact definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)
  · dsimp [D']; rw [hC1, hC3, hC9]
    exact definingSetBCHBound_eq_of_run (by decide) 0 26 (by decide)

/-- Concrete cyclic code table verification for $q = 2, n = 15$ (**Example 22**):
$X^{15} - 1 = h_1 h_2 h_3 h_4 h_5$, $g_i = (X^{15} - 1)/h_i$, and for $\alpha \in U_{15}$ with
$\alpha^4 + \alpha + 1 = 0$ (so $h_3 = \min(\alpha)$ and $h_4(\alpha^{13}) = 0$), the codes
$C_2 = (\varphi^{-1}_{\alpha, \overline{X g_2}})$,
$C_3 = (\varphi^{-1}_{\alpha, \overline{X g_3}})$,
$C_4 = (\varphi^{-1}_{\alpha, \overline{X^3 g_4}})$, and $C' = (\varphi^{-1}_{\alpha, h_2 h_3 h_5})$
have generators $X^{10} + X^5$, $X^{14} + X^{13} + X^{11} + X^7$, $X^8 + X^4 + X^2 + X$
respectively, dimensions $10, 8, 8, 7$, and $d = \Delta = 2, 4, 4, 5$; meanwhile $g_5(\alpha^3) =
\alpha^{14}$ fails the gcd divisibility condition of Corollary 20. -/
theorem example_twenty_two_n15 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 15) (hα_min : α ^ 4 + α + 1 = 0) :
    let h₁ : (ZMod 2)[X] := binPoly {1, 0}
    let h₂ : (ZMod 2)[X] := binPoly {2, 1, 0}
    let h₃ : (ZMod 2)[X] := binPoly {4, 1, 0}
    let h₄ : (ZMod 2)[X] := binPoly {4, 3, 0}
    let h₅ : (ZMod 2)[X] := binPoly {4, 3, 2, 1, 0}
    let g₂ : (ZMod 2)[X] := binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
    let g₃ : (ZMod 2)[X] := binPoly {11, 8, 7, 5, 3, 2, 1, 0}
    let g₄ : (ZMod 2)[X] := binPoly {11, 10, 9, 8, 6, 4, 3, 0}
    let g₅ : (ZMod 2)[X] := binPoly {11, 10, 6, 5, 1, 0}
    let f' : (ZMod 2)[X] := binPoly {10, 8, 5, 4, 2, 1, 0}
    let C₂ := fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g₂.map (algebraMap (ZMod 2) L)))
    let C₃ := fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X * g₃.map (algebraMap (ZMod 2) L)))
    let C₄ :=
      fourierCyclicCode (ZMod 2) 15 α (polyModXn 15 (X ^ 3 * g₄.map (algebraMap (ZMod 2) L)))
    let C' := fourierCyclicCode (ZMod 2) 15 α (f'.map (algebraMap (ZMod 2) L))
    let D₂ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 3
    let D₃ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 7
    let D₄ : Finset (ZMod 15) := cyclotomicCoset 2 0 ∪ cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 5
    let D' : Finset (ZMod 15) := cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 7
    coprimeCosetReps 2 15 = {1, 7} ∧
    Nat.totient 15 / 4 = 2 ∧
    h₁ * h₂ * h₃ * h₄ * h₅ = X ^ 15 - 1 ∧
    h₂ * g₂ = X ^ 15 - 1 ∧
    h₃ * g₃ = X ^ 15 - 1 ∧
    h₄ * g₄ = X ^ 15 - 1 ∧
    h₅ * g₅ = X ^ 15 - 1 ∧
    h₂ * h₃ * h₅ = f' ∧
    (h₄.map (algebraMap (ZMod 2) L)).eval (α ^ 13) = 0 ∧
    (g₅.map (algebraMap (ZMod 2) L)).eval (α ^ 3) = α ^ 14 ∧
    ¬ (Nat.gcd 3 (15 / Nat.gcd (Fintype.card (ZMod 2) - 1) 15) ∣ 14) ∧
    idftPoly 15 α (polyModXn 15 (X * g₂.map (algebraMap (ZMod 2) L))) =
      (X ^ 10 + X ^ 5 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) ∧
    idftPoly 15 α (polyModXn 15 (X * g₃.map (algebraMap (ZMod 2) L))) =
      (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 7 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) ∧
    idftPoly 15 α (polyModXn 15 (X ^ 3 * g₄.map (algebraMap (ZMod 2) L))) =
      (X ^ 8 + X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) ∧
    15 - D₂.card = 10 ∧ definingSetBCHBound D₂ = 2 ∧
      definingSetBCHBound (D₂.image ((7 : ZMod 15) * ·)) = 2 ∧
    Module.finrank (ZMod 2) C₂ = 10 ∧
      (C₂ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C₂ ∧
      maxBCHBound L C₂ = 2 ∧
    15 - D₃.card = 8 ∧ definingSetBCHBound D₃ = 4 ∧
      definingSetBCHBound (D₃.image ((7 : ZMod 15) * ·)) = 4 ∧
    Module.finrank (ZMod 2) C₃ = 8 ∧
      (C₃ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C₃ ∧
      maxBCHBound L C₃ = 4 ∧
    15 - D₄.card = 8 ∧ definingSetBCHBound D₄ = 4 ∧
      definingSetBCHBound (D₄.image ((7 : ZMod 15) * ·)) = 4 ∧
    Module.finrank (ZMod 2) C₄ = 8 ∧
      (C₄ : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C₄ ∧
      maxBCHBound L C₄ = 4 ∧
    15 - D'.card = 7 ∧ definingSetBCHBound D' = 5 ∧
      definingSetBCHBound (D'.image ((7 : ZMod 15) * ·)) = 5 ∧
    Module.finrank (ZMod 2) C' = 7 ∧
      (C' : Set (Fin 15 → ZMod 2)).hammingMinDist = maxBCHBound L C' ∧
      maxBCHBound L C' = 5 := by
  dsimp only
  have hn : ((15 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((15 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 15]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hM : ((binPoly {4, 1, 0}).map (algebraMap (ZMod 2) L)).eval α = 0 := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa [add_assoc] using hα_min
  have hmul12 : binPoly {1, 0} * binPoly {2, 1, 0} = binPoly {3, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul123 : binPoly {3, 0} * binPoly {4, 1, 0} = binPoly {7, 3, 1, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul1234 : binPoly {7, 3, 1, 0} * binPoly {4, 3, 0} = binPoly {11, 10, 6, 5, 1, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul_all : binPoly {11, 10, 6, 5, 1, 0} * binPoly {4, 3, 2, 1, 0} = binPoly {15, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hfact : binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {4, 1, 0} *
      binPoly {4, 3, 0} * binPoly {4, 3, 2, 1, 0} = X ^ 15 - 1 := by
    rw [hmul12, hmul123, hmul1234, hmul_all, ← X_pow_sub_one_eq_binPoly (by decide)]
  have hg₂_eq : binPoly {2, 1, 0} * binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0} = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₃_eq : binPoly {4, 1, 0} * binPoly {11, 8, 7, 5, 3, 2, 1, 0} = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₄_eq : binPoly {4, 3, 0} * binPoly {11, 10, 9, 8, 6, 4, 3, 0} = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₅_eq : binPoly {4, 3, 2, 1, 0} * binPoly {11, 10, 6, 5, 1, 0} = X ^ 15 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hf'_eq : binPoly {2, 1, 0} * binPoly {4, 1, 0} * binPoly {4, 3, 2, 1, 0} =
      binPoly {10, 8, 5, 4, 2, 1, 0} := by
    have h23 : binPoly {2, 1, 0} * binPoly {4, 1, 0} = binPoly {6, 5, 4, 3, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [h23, binPoly_mul_eq_binPoly_iff]; decide
  have hh₄_13 : ((binPoly {4, 3, 0}).map (algebraMap (ZMod 2) L)).eval (α ^ 13) = 0 := by
    simpa using eval_binPoly_pow_eq_of_binRem (S := {4, 3, 0}) hα.pow_eq_one hM 13 0 (by decide)
  have hg₅_3 : ((binPoly {11, 10, 6, 5, 1, 0}).map (algebraMap (ZMod 2) L)).eval (α ^ 3) =
      α ^ 14 :=
    eval_binPoly_pow_eq_pow_of_binRem hα.pow_eq_one hM 3 14 (by decide)
  have hnot_div : ¬ (Nat.gcd 3 (15 / Nat.gcd (Fintype.card (ZMod 2) - 1) 15) ∣ 14) := by
    rw [ZMod.card 2]; decide
  have hmon15 : (X ^ 15 - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (by decide)
  have hidft_g2 : idftPoly 15 α (polyModXn 15 (X * (binPoly
      {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L))) =
      (X ^ 10 + X ^ 5 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) := by
    have hmod : polyModXn 15 (X * (binPoly
        {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({13, 12, 10, 9, 7, 6, 4, 3, 1, 0} : Finset ℕ).image fun i ↦ (i + 1) % 15)).map
          (algebraMap (ZMod 2) L) := by
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon15
        (p := X ^ 1 * binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0})
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      simpa only [pow_one, Polynomial.map_mul, Polynomial.map_X] using
        hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
          (polyModXn_X_pow_mul_binPoly (n := 15) 1
            (S := {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}) (by decide)))
    have hdft : dftPoly 15 α ((binPoly {10, 5}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({13, 12, 10, 9, 7, 6, 4, 3, 1, 0} : Finset ℕ).image fun i ↦ (i + 1) % 15)).map
          (algebraMap (ZMod 2) L) :=
      dftPoly_binPoly_eq_of_binRem hα.pow_eq_one hM
        (fun i hi ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))
        (by decide)
    rw [hmod, ← hdft, idftPoly_dftPoly hnL hα]
    · have hb : binPoly {10, 5} = X ^ 10 + X ^ 5 := by
        rw [binPoly_def, Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [← hb]
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
  have hidft_g3 : idftPoly 15 α (polyModXn 15 (X * (binPoly
      {11, 8, 7, 5, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L))) =
      (X ^ 14 + X ^ 13 + X ^ 11 + X ^ 7 : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) := by
    have hmod : polyModXn 15 (X * (binPoly
        {11, 8, 7, 5, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({11, 8, 7, 5, 3, 2, 1, 0} : Finset ℕ).image fun i ↦ (i + 1) % 15)).map
          (algebraMap (ZMod 2) L) := by
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon15
        (p := X ^ 1 * binPoly {11, 8, 7, 5, 3, 2, 1, 0})
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      simpa only [pow_one, Polynomial.map_mul, Polynomial.map_X] using
        hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
          (polyModXn_X_pow_mul_binPoly (n := 15) 1 (S := {11, 8, 7, 5, 3, 2, 1, 0}) (by decide)))
    have hdft : dftPoly 15 α ((binPoly {14, 13, 11, 7}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({11, 8, 7, 5, 3, 2, 1, 0} : Finset ℕ).image fun i ↦ (i + 1) % 15)).map
          (algebraMap (ZMod 2) L) :=
      dftPoly_binPoly_eq_of_binRem hα.pow_eq_one hM
        (fun i hi ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))
        (by decide)
    rw [hmod, ← hdft, idftPoly_dftPoly hnL hα]
    · have hb : binPoly {14, 13, 11, 7} = X ^ 14 + X ^ 13 + X ^ 11 + X ^ 7 := by
        rw [binPoly_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      rw [← hb]
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
  have hidft_g4 : idftPoly 15 α (polyModXn 15 (X ^ 3 * (binPoly
      {11, 10, 9, 8, 6, 4, 3, 0}).map (algebraMap (ZMod 2) L))) =
      (X ^ 8 + X ^ 4 + X ^ 2 + X : (ZMod 2)[X]).map (algebraMap (ZMod 2) L) := by
    have hmod : polyModXn 15 (X ^ 3 * (binPoly
        {11, 10, 9, 8, 6, 4, 3, 0}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({11, 10, 9, 8, 6, 4, 3, 0} : Finset ℕ).image fun i ↦ (i + 3) % 15)).map
          (algebraMap (ZMod 2) L) := by
      have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon15
        (p := X ^ 3 * binPoly {11, 10, 9, 8, 6, 4, 3, 0})
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sub,
        Polynomial.map_one] at hmap
      rw [← polyModXn_def, ← polyModXn_def] at hmap
      simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using
        hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
          (polyModXn_X_pow_mul_binPoly (n := 15) 3
            (S := {11, 10, 9, 8, 6, 4, 3, 0}) (by decide)))
    have hdft : dftPoly 15 α ((binPoly {8, 4, 2, 1}).map (algebraMap (ZMod 2) L)) =
        (binPoly (({11, 10, 9, 8, 6, 4, 3, 0} : Finset ℕ).image fun i ↦ (i + 3) % 15)).map
          (algebraMap (ZMod 2) L) :=
      dftPoly_binPoly_eq_of_binRem hα.pow_eq_one hM
        (fun i hi ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (by decide))
        (by decide)
    rw [hmod, ← hdft, idftPoly_dftPoly hnL hα]
    · have hb : binPoly {8, 4, 2, 1} = X ^ 8 + X ^ 4 + X ^ 2 + X := by
        rw [binPoly_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, pow_one]
        ring
      rw [← hb]
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
  have hmem2 : idftPoly 15 α (polyModXn 15 (X ^ 1 * (binPoly
      {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    rw [pow_one]; exact ⟨_, hidft_g2.symm⟩
  have hmem3 : idftPoly 15 α (polyModXn 15 (X ^ 1 * (binPoly
      {11, 8, 7, 5, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
    rw [pow_one]; exact ⟨_, hidft_g3.symm⟩
  have hmem4 : idftPoly 15 α (polyModXn 15 (X ^ 3 * (binPoly
      {11, 10, 9, 8, 6, 4, 3, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    ⟨_, hidft_g4.symm⟩
  have hmem' : idftPoly 15 α (polyModXn 15 (X ^ 0 * (binPoly
      {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hC2 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {2, 1, 0}, by rw [mul_comm, hg₂_eq]⟩ 1 hmem2
  have hC2_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15
      (X * (binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L)))) = 10 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem2
    rw [pow_one, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC3 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {4, 1, 0}, by rw [mul_comm, hg₃_eq]⟩ 1 hmem3
  have hC3_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15
      (X * (binPoly {11, 8, 7, 5, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L)))) = 8 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem3
    rw [pow_one, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC4 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {4, 3, 0}, by rw [mul_comm, hg₄_eq]⟩ 3 hmem4
  have hC4_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 15 α (polyModXn 15
      (X ^ 3 * (binPoly {11, 10, 9, 8, 6, 4, 3, 0}).map (algebraMap (ZMod 2) L)))) = 8 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 3 hmem4
    rw [polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hf'_dvd : binPoly {10, 8, 5, 4, 2, 1, 0} ∣ X ^ 15 - 1 := by
    refine ⟨binPoly {1, 0} * binPoly {4, 3, 0}, ?_⟩
    symm
    rw [← hf'_eq]
    calc binPoly {2, 1, 0} * binPoly {4, 1, 0} * binPoly {4, 3, 2, 1, 0} *
          (binPoly {1, 0} * binPoly {4, 3, 0})
        = binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {4, 1, 0} *
            binPoly {4, 3, 0} * binPoly {4, 3, 2, 1, 0} := by ring
      _ = X ^ 15 - 1 := hfact
  have hC' := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hf'_dvd 0 hmem'
  have hC'_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 15 α
      ((binPoly {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L))) = 7 := by
    have hfix : polyModXn 15 (X ^ 0 *
        (binPoly {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L)) =
        (binPoly {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 0 hmem'
    rw [hfix, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hd2 : (binPoly {13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).natDegree = 13 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd3 : (binPoly {11, 8, 7, 5, 3, 2, 1, 0}).natDegree = 11 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd4 : (binPoly {11, 10, 9, 8, 6, 4, 3, 0}).natDegree = 11 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd' : (binPoly {10, 8, 5, 4, 2, 1, 0}).natDegree = 10 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hfix' : polyModXn 15 (X ^ 0 *
      (binPoly {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L)) =
      (binPoly {10, 8, 5, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L) := by
    rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact natDegree_binPoly_lt (by decide) (by decide)
  rw [pow_one] at hC2 hC3
  rw [hfix'] at hC'
  refine ⟨by decide, by decide, hfact, hg₂_eq, hg₃_eq, hg₄_eq, hg₅_eq, hf'_eq,
    hh₄_13, hg₅_3, hnot_div, hidft_g2, hidft_g3, hidft_g4,
    by decide, ?_, ?_, hC2_dim, hC2.1, by rw [hC2.2.1, hd2],
    by decide, ?_, ?_, hC3_dim, hC3.1, by rw [hC3.2.1, hd3],
    by decide, ?_, ?_, hC4_dim, hC4.1, by rw [hC4.2.1, hd4],
    by decide, ?_, ?_, hC'_dim, hC'.1, by rw [hC'.2.1, hd']⟩ <;>
  · rw [definingSetBCHBound_eq_supportApparentDist_compl]; decide

/-- Concrete cyclic code table verification for $q = 2, n = 21$ (**Example 23**):
$X^{21} - 1 = h_1 h_2 h_3 h_4 h_5 h_6$, $g_i = (X^{21} - 1)/h_i$, and for $\alpha \in U_{21}$ with
$\alpha^6 + \alpha^5 + \alpha^4 + \alpha^2 + 1 = 0$, the codes
$C_2 = (\varphi^{-1}_{\alpha, \overline{X g_2}})$, $C_3 = (\varphi^{-1}_{\alpha, g_3})$,
$C_4 = (\varphi^{-1}_{\alpha, \overline{X^3 g_4}})$,
$C_5 = (\varphi^{-1}_{\alpha, \overline{X g_5}})$,
$C_6 = (\varphi^{-1}_{\alpha, \overline{X^5 g_6}})$, and
$C' = (\varphi^{-1}_{\alpha, h_1 h_3 h_5 h_6})$ have dimensions $14, 12, 12, 8, 8, 10$ and
$d = \Delta = 2, 3, 3, 6, 6, 5$ respectively. -/
theorem example_twenty_three_n21 {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 21) (hα_min : α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + 1 = 0) :
    let h₁ : (ZMod 2)[X] := binPoly {1, 0}
    let h₂ : (ZMod 2)[X] := binPoly {2, 1, 0}
    let h₃ : (ZMod 2)[X] := binPoly {3, 1, 0}
    let h₄ : (ZMod 2)[X] := binPoly {3, 2, 0}
    let h₅ : (ZMod 2)[X] := binPoly {6, 4, 2, 1, 0}
    let h₆ : (ZMod 2)[X] := binPoly {6, 5, 4, 2, 0}
    let g₂ : (ZMod 2)[X] := binPoly {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}
    let g₃ : (ZMod 2)[X] := binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}
    let g₄ : (ZMod 2)[X] := binPoly {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}
    let g₅ : (ZMod 2)[X] := binPoly {15, 13, 10, 7, 6, 3, 1, 0}
    let g₆ : (ZMod 2)[X] := binPoly {15, 14, 12, 9, 8, 5, 2, 0}
    let f' : (ZMod 2)[X] := binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}
    let C₂ := fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X * g₂.map (algebraMap (ZMod 2) L)))
    let C₃ := fourierCyclicCode (ZMod 2) 21 α (g₃.map (algebraMap (ZMod 2) L))
    let C₄ :=
      fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 3 * g₄.map (algebraMap (ZMod 2) L)))
    let C₅ := fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X * g₅.map (algebraMap (ZMod 2) L)))
    let C₆ :=
      fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 5 * g₆.map (algebraMap (ZMod 2) L)))
    let C' := fourierCyclicCode (ZMod 2) 21 α (f'.map (algebraMap (ZMod 2) L))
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
    h₁ * h₂ * h₃ * h₄ * h₅ * h₆ = X ^ 21 - 1 ∧
    h₂ * g₂ = X ^ 21 - 1 ∧
    h₃ * g₃ = X ^ 21 - 1 ∧
    h₄ * g₄ = X ^ 21 - 1 ∧
    h₅ * g₅ = X ^ 21 - 1 ∧
    h₆ * g₆ = X ^ 21 - 1 ∧
    h₁ * h₃ * h₅ * h₆ = f' ∧
    (h₆.map (algebraMap (ZMod 2) L)).eval α = 0 ∧
    21 - D₂.card = 14 ∧ definingSetBCHBound D₂ = 2 ∧
      definingSetBCHBound (D₂.image ((5 : ZMod 21) * ·)) = 2 ∧
    Module.finrank (ZMod 2) C₂ = 14 ∧
      (C₂ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C₂ ∧
      maxBCHBound L C₂ = 2 ∧
    21 - D₃.card = 12 ∧ definingSetBCHBound D₃ = 3 ∧
      definingSetBCHBound (D₃.image ((5 : ZMod 21) * ·)) = 3 ∧
    Module.finrank (ZMod 2) C₃ = 12 ∧
      (C₃ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C₃ ∧
      maxBCHBound L C₃ = 3 ∧
    21 - D₄.card = 12 ∧ definingSetBCHBound D₄ = 3 ∧
      definingSetBCHBound (D₄.image ((5 : ZMod 21) * ·)) = 3 ∧
    Module.finrank (ZMod 2) C₄ = 12 ∧
      (C₄ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C₄ ∧
      maxBCHBound L C₄ = 3 ∧
    21 - D₅.card = 8 ∧ definingSetBCHBound D₅ = 6 ∧
      definingSetBCHBound (D₅.image ((5 : ZMod 21) * ·)) = 6 ∧
    Module.finrank (ZMod 2) C₅ = 8 ∧
      (C₅ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C₅ ∧
      maxBCHBound L C₅ = 6 ∧
    21 - D₆.card = 8 ∧ definingSetBCHBound D₆ = 6 ∧
      definingSetBCHBound (D₆.image ((5 : ZMod 21) * ·)) = 6 ∧
    Module.finrank (ZMod 2) C₆ = 8 ∧
      (C₆ : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C₆ ∧
      maxBCHBound L C₆ = 6 ∧
    21 - D'.card = 10 ∧ definingSetBCHBound D' = 5 ∧
      definingSetBCHBound (D'.image ((5 : ZMod 21) * ·)) = 5 ∧
    Module.finrank (ZMod 2) C' = 10 ∧
      (C' : Set (Fin 21 → ZMod 2)).hammingMinDist = maxBCHBound L C' ∧
      maxBCHBound L C' = 5 := by
  dsimp only
  have hn : ((21 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((21 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 21]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have heval_h6 : ((binPoly {6, 5, 4, 2, 0}).map (algebraMap (ZMod 2) L)).eval α = 0 := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa [add_assoc] using hα_min
  have hmul12 : binPoly {1, 0} * binPoly {2, 1, 0} = binPoly {3, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul34 : binPoly {3, 1, 0} * binPoly {3, 2, 0} = binPoly {6, 5, 4, 3, 2, 1, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul56 : binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0} =
      binPoly {12, 11, 9, 8, 6, 4, 3, 1, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul1234 : binPoly {3, 0} * binPoly {6, 5, 4, 3, 2, 1, 0} =
      binPoly {9, 8, 7, 2, 1, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hmul_all : binPoly {9, 8, 7, 2, 1, 0} *
      binPoly {12, 11, 9, 8, 6, 4, 3, 1, 0} = binPoly {21, 0} := by
    rw [binPoly_mul_eq_binPoly_iff]; decide
  have hfact : binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {3, 1, 0} *
      binPoly {3, 2, 0} * binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0} = X ^ 21 - 1 := by
    calc binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {3, 1, 0} *
          binPoly {3, 2, 0} * binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0}
        = (binPoly {1, 0} * binPoly {2, 1, 0}) * (binPoly {3, 1, 0} * binPoly {3, 2, 0}) *
            (binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0}) := by ring
      _ = X ^ 21 - 1 := by
          rw [hmul12, hmul34, hmul56, hmul1234, hmul_all, ← X_pow_sub_one_eq_binPoly (by decide)]
  have hg₂_eq : binPoly {2, 1, 0} *
      binPoly {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0} = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₃_eq : binPoly {3, 1, 0} *
      binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0} = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₄_eq : binPoly {3, 2, 0} *
      binPoly {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0} = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₅_eq : binPoly {6, 4, 2, 1, 0} *
      binPoly {15, 13, 10, 7, 6, 3, 1, 0} = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hg₆_eq : binPoly {6, 5, 4, 2, 0} *
      binPoly {15, 14, 12, 9, 8, 5, 2, 0} = X ^ 21 - 1 := by
    rw [X_pow_sub_one_eq_binPoly (by decide), binPoly_mul_eq_binPoly_iff]; decide
  have hf'_eq : binPoly {1, 0} * binPoly {3, 1, 0} * binPoly {6, 4, 2, 1, 0} *
      binPoly {6, 5, 4, 2, 0} = binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0} := by
    have h13 : binPoly {1, 0} * binPoly {3, 1, 0} = binPoly {4, 3, 2, 0} := by
      rw [binPoly_mul_eq_binPoly_iff]; decide
    rw [mul_assoc (binPoly {1, 0} * binPoly {3, 1, 0}), h13, hmul56, binPoly_mul_eq_binPoly_iff]
    decide
  have hf'_dvd : binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0} ∣ X ^ 21 - 1 := by
    refine ⟨binPoly {2, 1, 0} * binPoly {3, 2, 0}, ?_⟩
    symm
    rw [← hf'_eq]
    calc binPoly {1, 0} * binPoly {3, 1, 0} * binPoly {6, 4, 2, 1, 0} *
          binPoly {6, 5, 4, 2, 0} * (binPoly {2, 1, 0} * binPoly {3, 2, 0})
        = binPoly {1, 0} * binPoly {2, 1, 0} * binPoly {3, 1, 0} *
            binPoly {3, 2, 0} * binPoly {6, 4, 2, 1, 0} * binPoly {6, 5, 4, 2, 0} := by ring
      _ = X ^ 21 - 1 := hfact
  have hmem2 : idftPoly 21 α (polyModXn 21 (X ^ 1 * (binPoly
      {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem3 : idftPoly 21 α (polyModXn 21 (X ^ 0 * (binPoly
      {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem4 : idftPoly 21 α (polyModXn 21 (X ^ 3 * (binPoly
      {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 3 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem5 : idftPoly 21 α (polyModXn 21 (X ^ 1 * (binPoly
      {15, 13, 10, 7, 6, 3, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 1 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem6 : idftPoly 21 α (polyModXn 21 (X ^ 5 * (binPoly
      {15, 14, 12, 9, 8, 5, 2, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 5 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hmem' : idftPoly 21 α (polyModXn 21 (X ^ 0 * (binPoly
      {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) :=
    idftPoly_polyModXn_X_pow_mul_binPoly_mem_range hn hα (by decide) 0 (by
      rw [isUnionOfCyclotomicCosets_def]; decide)
  have hC2 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {2, 1, 0}, by rw [mul_comm, hg₂_eq]⟩ 1 hmem2
  have hC2_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X *
      (binPoly {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).map (algebraMap (ZMod 2) L)))) =
      14 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem2
    rw [pow_one, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC3 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {3, 1, 0}, by rw [mul_comm, hg₃_eq]⟩ 0 hmem3
  have hC3_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α
      ((binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map (algebraMap (ZMod 2) L))) = 12 := by
    have hfix : polyModXn 21 (X ^ 0 * (binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map
        (algebraMap (ZMod 2) L)) = (binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map
        (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 0 hmem3
    rw [hfix, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC4 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {3, 2, 0}, by rw [mul_comm, hg₄_eq]⟩ 3 hmem4
  have hC4_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 3 *
      (binPoly {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}).map (algebraMap (ZMod 2) L)))) =
      12 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 3 hmem4
    rw [polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC5 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {6, 4, 2, 1, 0}, by rw [mul_comm, hg₅_eq]⟩ 1 hmem5
  have hC5_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X *
      (binPoly {15, 13, 10, 7, 6, 3, 1, 0}).map (algebraMap (ZMod 2) L)))) = 8 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 1 hmem5
    rw [pow_one, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC6 := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide))
    ⟨binPoly {6, 5, 4, 2, 0}, by rw [mul_comm, hg₆_eq]⟩ 5 hmem6
  have hC6_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α (polyModXn 21 (X ^ 5 *
      (binPoly {15, 14, 12, 9, 8, 5, 2, 0}).map (algebraMap (ZMod 2) L)))) = 8 := by
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 5 hmem6
    rw [polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hC' := fourierCyclicCode_hammingMinDist_eq_maxBCHBound hnL hα hα
    (natDegree_binPoly_lt (by decide) (by decide)) hf'_dvd 0 hmem'
  have hC'_dim : Module.finrank (ZMod 2) (fourierCyclicCode (ZMod 2) 21 α
      ((binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map (algebraMap (ZMod 2) L))) = 10 := by
    have hfix : polyModXn 21 (X ^ 0 * (binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map
        (algebraMap (ZMod 2) L)) = (binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map
        (algebraMap (ZMod 2) L) := by
      rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_binPoly_lt (by decide) (by decide)
    have hdim := fourierCyclicCode_finrank_eq_polyWeight hnL hα hα
      (natDegree_binPoly_lt (by decide) (by decide)) 0 hmem'
    rw [hfix, polyWeight_binPoly] at hdim
    exact hdim.trans (by decide)
  have hfix3 : polyModXn 21 (X ^ 0 * (binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map
      (algebraMap (ZMod 2) L)) = (binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).map
      (algebraMap (ZMod 2) L) := by
    rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact natDegree_binPoly_lt (by decide) (by decide)
  have hfix' : polyModXn 21 (X ^ 0 * (binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map
      (algebraMap (ZMod 2) L)) = (binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).map
      (algebraMap (ZMod 2) L) := by
    rw [pow_zero, one_mul, polyModXn_eq_self_of_natDegree_lt]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
    exact natDegree_binPoly_lt (by decide) (by decide)
  have hd2 : (binPoly {19, 18, 16, 15, 13, 12, 10, 9, 7, 6, 4, 3, 1, 0}).natDegree = 19 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd3 : (binPoly {18, 16, 15, 14, 11, 9, 8, 7, 4, 2, 1, 0}).natDegree = 18 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd4 : (binPoly {18, 17, 16, 14, 11, 10, 9, 7, 4, 3, 2, 0}).natDegree = 18 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd5 : (binPoly {15, 13, 10, 7, 6, 3, 1, 0}).natDegree = 15 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd6 : (binPoly {15, 14, 12, 9, 8, 5, 2, 0}).natDegree = 15 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  have hd' : (binPoly {16, 12, 11, 8, 6, 4, 3, 2, 1, 0}).natDegree = 16 := by
    rw [natDegree_binPoly_eq_sup (by decide)]; decide
  rw [pow_one] at hC2 hC5
  rw [hfix3] at hC3
  rw [hfix'] at hC'
  exact ⟨by decide, hfact, hg₂_eq, hg₃_eq, hg₄_eq, hg₅_eq, hg₆_eq, hf'_eq, heval_h6,
    by decide, definingSetBCHBound_eq_of_run (by decide) 1 0 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 1 0 (by decide),
      hC2_dim, hC2.1, by rw [hC2.2.1, hd2],
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 5 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
      hC3_dim, hC3.1, by rw [hC3.2.1, hd3],
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 5 (by decide),
      hC4_dim, hC4.1, by rw [hC4.2.1, hd4],
    by decide, definingSetBCHBound_eq_of_run (by decide) 1 17 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 5 0 (by decide),
      hC5_dim, hC5.1, by rw [hC5.2.1, hd5],
    by decide, definingSetBCHBound_eq_of_run (by decide) 5 0 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 1 17 (by decide),
      hC6_dim, hC6.1, by rw [hC6.2.1, hd6],
    by decide, definingSetBCHBound_eq_of_run (by decide) 0 17 (by decide),
      definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide),
      hC'_dim, hC'.1, by rw [hC'.2.1, hd']⟩
end ConcreteExamples

end Papers.arxiv_2402_03965
