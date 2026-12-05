module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Least Primary Factor of the Multiplicative Group

Formalization of Sections 1–3 (`Definition 1.2` through `Remark 3.7` and `Lemma 3.12`) of
Greg Martin and Chau Nguyen, *The least primary factor of the multiplicative group*,
`arXiv:2403.02548v1`. All results are proved under standard Lean axioms.

## Main declarations

* **Least primary factor and counting sets (`Definition 1.2`)**:
  `Papers.arxiv_2403_02548.leastPrimaryFactor`,
  `Papers.arxiv_2403_02548.leastPrimaryFactor?`,
  `Papers.arxiv_2403_02548.excCountSet`,
  `Papers.arxiv_2403_02548.leastPrimaryFactor_mul_of_coprime`,
  `Papers.arxiv_2403_02548.leastPrimaryFactor_odd_prime_pow`,
  `Papers.arxiv_2403_02548.leastPrimaryFactor_two_pow`.
* **Detection of $S(n) \ne 2$ and splitting of $\mathcal{A}_3(x)$ (`Lemma 2.1`,
  `Definition 2.2`, `Lemma 2.3`)**:
  `Papers.arxiv_2403_02548.leastPrimaryFactor_ne_two_iff`,
  `Papers.arxiv_2403_02548.geCountSet`,
  `Papers.arxiv_2403_02548.oddGeCountSet`,
  `Papers.arxiv_2403_02548.geCountSet_three_eq_ne_two`,
  `Papers.arxiv_2403_02548.card_geCountSet_three_eq_add_half`.
* **Next prime power and inclusion–exclusion (`Definition 3.1`, eq. `(3.1)`)**:
  `Papers.arxiv_2403_02548.nextPrimePower`,
  `Papers.arxiv_2403_02548.card_excCountSet_eq_sub`.
* **Prime-power threshold exponents, characterization of $S(m) \ge q$, residue-class counts,
  and odd splitting (`Definitions 3.2–3.3`, `Lemmas 3.4–3.5`, `Proposition 3.6`,
  `Remark 3.7`, `Lemma 3.12`)**:
  `Papers.arxiv_2403_02548.primePowThresholdExp`,
  `Papers.arxiv_2403_02548.primePowThresholdExp_eq_ceil_log_sub_one`,
  `Papers.arxiv_2403_02548.exists_prime_pow_exact_dvd_sub_one_iff`,
  `Papers.arxiv_2403_02548.le_leastPrimaryFactor_odd_prime_pow_iff`,
  `Papers.arxiv_2403_02548.le_leastPrimaryFactor_iff`,
  `Papers.arxiv_2403_02548.allowedResidueModPrimePow`,
  `Papers.arxiv_2403_02548.card_allowedResidueModPrimePow_eq`,
  `Papers.arxiv_2403_02548.card_geCountSet_eq_add_half`.

## Source correspondence

* `\label{definition 1.1}` (`Definition 1.2`) — `leastPrimaryFactor`, `leastPrimaryFactor?`,
  `excCountSet`.
* `\label{lemma 3.1}` (`Lemma 2.1`) — `leastPrimaryFactor_ne_two_iff`.
* `\label{definition 3.2}` (`Definition 2.2`) — `geCountSet`, `oddGeCountSet`.
* `\label{split A3}` (`Lemma 2.3`) — `card_geCountSet_three_eq_add_half`.
* `\label{q plus definition}` (`Definition 3.1`) & `\label{E=A-A}` (eq. `(3.1)`) —
  `nextPrimePower`, `card_excCountSet_eq_sub`.
* `\label{definition 4.3}` (`Definition 3.2`) — `primePowThresholdExp`,
  `primePowThresholdExp_eq_ceil_log_sub_one`.
* `\label{definition 4.4}` (`Definition 3.3`) — `Nat.factorization` (from `Mathlib`).
* `\label{buildup lemma 1}` (`Lemma 3.4`) — `exists_prime_pow_exact_dvd_sub_one_iff`.
* `\label{buildup lemma 2}` (`Lemma 3.5`) — `le_leastPrimaryFactor_odd_prime_pow_iff`.
* `\label{prop 4.7}` (`Proposition 3.6`) — `le_leastPrimaryFactor_iff`.
* `\label{counting residue classes}` (`Remark 3.7`) — `allowedResidueModPrimePow`,
  `card_allowedResidueModPrimePow_eq`.
* `\label{split Aq}` (`Lemma 3.12`) — `card_geCountSet_eq_add_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02548

/-! ### 1. Least primary factor `S(n)` and counting sets `E_q(x)` (`Definition 1.2`) -/

/-- The least primary factor $S(n)$ of the multiplicative group
$M_n = (\mathbb{Z}/n\mathbb{Z})^\times$, defined in `ENat` as the infimum of all prime powers
$p^{k+1}$ whose Ulm–Kaplansky invariant $u_p(k, M_n)$ is positive; equals $\top$ when $M_n$ is
trivial ($n \in \{1, 2\}$). -/
noncomputable def leastPrimaryFactor (n : ℕ) : ENat :=
  sInf {m : ENat | ∃ p k : ℕ, p.Prime ∧
    0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)}

/-- Definitional unfolding of `leastPrimaryFactor`. -/
theorem leastPrimaryFactor_def (n : ℕ) :
    leastPrimaryFactor n = sInf {m : ENat | ∃ p k : ℕ, p.Prime ∧
      0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)} := by
  rfl

/-- Every primary factor of a multiplicative group is at least $2$, so $2 \le S(n)$ in `ENat`. -/
theorem two_le_leastPrimaryFactor (n : ℕ) : (2 : ENat) ≤ leastPrimaryFactor n := by
  rw [leastPrimaryFactor_def]
  refine le_sInf ?_
  rintro _ ⟨p, k, hp, _, rfl⟩
  exact ENat.natCast_le_natCast.mpr (le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero k) p))

/-- If $u_p(k, M_n) > 0$ for a prime $p$, then $S(n) \le p^{k+1}$. -/
theorem leastPrimaryFactor_le_of_ulmInvariant_pos {n p k : ℕ} (hp : p.Prime)
    (hu : 0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k) :
    leastPrimaryFactor n ≤ (p ^ (k + 1) : ℕ) :=
  sInf_le ⟨p, k, hp, hu, rfl⟩

/-- If $u_2(0, M_n) > 0$, then $S(n) = 2$. -/
theorem leastPrimaryFactor_eq_two_of_ulmInvariant_pos {n : ℕ}
    (hu : 0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) 2 0) :
    leastPrimaryFactor n = 2 :=
  le_antisymm (by simpa using leastPrimaryFactor_le_of_ulmInvariant_pos Nat.prime_two hu)
    (two_le_leastPrimaryFactor n)

/-- For every $n \in \mathbb{N}$, $S(n) = 2$ if and only if $u_2(0, M_n) > 0$. -/
theorem leastPrimaryFactor_eq_two_iff (n : ℕ) :
    leastPrimaryFactor n = 2 ↔ 0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) 2 0 := by
  refine ⟨fun h2 ↦ ?_, leastPrimaryFactor_eq_two_of_ulmInvariant_pos⟩
  by_contra hu0
  have hu0' : AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) 2 0 = 0 := Nat.eq_zero_of_not_pos hu0
  have h3 : (3 : ENat) ≤ leastPrimaryFactor n := by
    rw [leastPrimaryFactor_def]
    refine le_sInf ?_
    rintro _ ⟨p, k, hp, hu, rfl⟩
    refine ENat.natCast_le_natCast.mpr ?_
    by_cases hp2 : p = 2
    · subst hp2
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      calc
        3 ≤ 2 ^ (1 + 1) := by decide
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hk1)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      exact le_trans hp3 (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  rw [h2] at h3
  exact not_le_of_gt (by decide : (2 : ENat) < 3) h3

private lemma natCard_units_zmod_zero : Nat.card (ZMod 0)ˣ = 2 := by
  have hcard : Fintype.card ℤˣ = 2 := by decide
  exact (Nat.card_eq_fintype_card (α := ℤˣ)).trans hcard

/-- $S(n) = \top$ if and only if $n \in \{1, 2\}$. -/
theorem leastPrimaryFactor_eq_top_iff' (n : ℕ) :
    leastPrimaryFactor n = ⊤ ↔ n = 1 ∨ n = 2 := by
  rw [leastPrimaryFactor_def, sInf_eq_top]
  have hiff : (∀ m ∈ {m : ENat | ∃ p k : ℕ, p.Prime ∧
      0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)}, m = ⊤) ↔
      Nat.card (ZMod n)ˣ = 1 := by
    refine ⟨fun hall ↦ ?_, fun hcard ↦ ?_⟩
    · refine Nat.eq_of_factorization_eq Nat.card_pos.ne' one_ne_zero fun p ↦ ?_
      rw [Nat.factorization_one, Finsupp.zero_apply]
      by_cases hp : p.Prime
      · have hcard_eq : Nat.card (ZMod n)ˣ = Nat.card (Additive (ZMod n)ˣ) := rfl
        rw [hcard_eq, ← AddCommGroup.sum_succ_mul_ulmInvariant_eq_factorization
          (G := Additive (ZMod n)ˣ) hp le_rfl]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hu : AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k = 0 := by
          by_contra hne
          exact ENat.natCast_ne_top _ (hall _ ⟨p, k, hp, Nat.pos_of_ne_zero hne, rfl⟩)
        simp [hu]
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    · rintro _ ⟨p, k, hp, hu, rfl⟩
      have hcard' : Nat.card (Additive (ZMod n)ˣ) = 1 := hcard
      have hu0 := AddCommGroup.ulmInvariant_eq_zero_of_le_factorization
        (G := Additive (ZMod n)ˣ) (k := k) hp (by rw [hcard']; simp)
      omega
  rw [hiff]
  rcases eq_or_ne n 0 with rfl | hn0
  · have h2 := natCard_units_zmod_zero
    omega
  · have : NeZero n := ⟨hn0⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_eq_one_iff]

/-- For $n \ge 1$, $S(n) = \top$ if and only if $n \le 2$. -/
theorem leastPrimaryFactor_eq_top_iff {n : ℕ} (hn : 1 ≤ n) :
    leastPrimaryFactor n = ⊤ ↔ n ≤ 2 := by
  rw [leastPrimaryFactor_eq_top_iff']
  omega

/-- $S(0) = 2$ (since $(\mathbb{Z}/0\mathbb{Z})^\times \cong \mathbb{Z}^\times \cong C_2$). -/
@[simp]
theorem leastPrimaryFactor_zero : leastPrimaryFactor 0 = 2 := by
  have hle : leastPrimaryFactor 0 ≤ 2 := by
    have hcard : Nat.card (Additive (ZMod 0)ˣ) = 2 := natCard_units_zmod_zero
    have hfac2 : (Nat.card (Additive (ZMod 0)ˣ)).factorization 2 = 1 := by
      rw [hcard]
      exact Nat.prime_two.factorization_self
    have hsum := AddCommGroup.sum_succ_mul_ulmInvariant_eq_factorization
      (G := Additive (ZMod 0)ˣ) Nat.prime_two (N := 1) (by omega)
    rw [Finset.sum_range_one, zero_add, one_mul, hfac2] at hsum
    have hu : 0 < AddCommGroup.ulmInvariant (Additive (ZMod 0)ˣ) 2 0 := by omega
    simpa using leastPrimaryFactor_le_of_ulmInvariant_pos Nat.prime_two hu
  exact le_antisymm hle (two_le_leastPrimaryFactor 0)

/-- $S(1) = \top$ since $M_1$ is trivial. -/
@[simp]
theorem leastPrimaryFactor_one : leastPrimaryFactor 1 = ⊤ :=
  (leastPrimaryFactor_eq_top_iff' 1).mpr (Or.inl rfl)

/-- $S(2) = \top$ since $M_2$ is trivial. -/
@[simp]
theorem leastPrimaryFactor_two : leastPrimaryFactor 2 = ⊤ :=
  (leastPrimaryFactor_eq_top_iff' 2).mpr (Or.inr rfl)

/-- Group-isomorphic unit groups have identical least primary factors. -/
theorem leastPrimaryFactor_congr_mulEquiv {m n : ℕ} (e : (ZMod m)ˣ ≃* (ZMod n)ˣ) :
    leastPrimaryFactor m = leastPrimaryFactor n := by
  rw [leastPrimaryFactor_def, leastPrimaryFactor_def]
  congr 1 with x
  simp only [Set.mem_ofPred_eq, AddCommGroup.ulmInvariant_congr e.toAdditive]

private def additiveProdAddEquiv (G H : Type*) [Mul G] [Mul H] :
    Additive (G × H) ≃+ Additive G × Additive H where
  toFun x := (Additive.ofMul (Additive.toMul x).1, Additive.ofMul (Additive.toMul x).2)
  invFun p := Additive.ofMul (Additive.toMul p.1, Additive.toMul p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- For coprime $a, b \in \mathbb{N}$, $S(ab) = \min(S(a), S(b))$. -/
theorem leastPrimaryFactor_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    leastPrimaryFactor (a * b) = min (leastPrimaryFactor a) (leastPrimaryFactor b) := by
  let e : Additive (ZMod (a * b))ˣ ≃+ Additive (ZMod a)ˣ × Additive (ZMod b)ˣ :=
    ((Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans
      MulEquiv.prodUnits).toAdditive.trans (additiveProdAddEquiv _ _)
  have hset : {m : ENat | ∃ p k : ℕ, p.Prime ∧
      0 < AddCommGroup.ulmInvariant (Additive (ZMod (a * b))ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)} =
      {m : ENat | ∃ p k : ℕ, p.Prime ∧
        0 < AddCommGroup.ulmInvariant (Additive (ZMod a)ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)} ∪
      {m : ENat | ∃ p k : ℕ, p.Prime ∧
        0 < AddCommGroup.ulmInvariant (Additive (ZMod b)ˣ) p k ∧ m = (p ^ (k + 1) : ℕ)} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, k, hp, hu, rfl⟩
      rw [AddCommGroup.ulmInvariant_congr e p k, AddCommGroup.ulmInvariant_prod hp k] at hu
      by_cases ha : AddCommGroup.ulmInvariant (Additive (ZMod a)ˣ) p k = 0
      · exact Or.inr ⟨p, k, hp, by omega, rfl⟩
      · exact Or.inl ⟨p, k, hp, by omega, rfl⟩
    · rintro (⟨p, k, hp, hu, rfl⟩ | ⟨p, k, hp, hu, rfl⟩) <;>
      · refine ⟨p, k, hp, ?_, rfl⟩
        rw [AddCommGroup.ulmInvariant_congr e p k, AddCommGroup.ulmInvariant_prod hp k]
        omega
  rw [leastPrimaryFactor_def, hset, sInf_union, ← leastPrimaryFactor_def, ← leastPrimaryFactor_def]

/-- For $n \ge 1$, $q \le S(n)$ if and only if $q \le S(p^{v_p(n)})$ for every prime $p \mid n$. -/
theorem le_leastPrimaryFactor_iff_forall_primeFactors {n : ℕ} (hn : 1 ≤ n) (q : ENat) :
    q ≤ leastPrimaryFactor n ↔
      ∀ p ∈ n.primeFactors, q ≤ leastPrimaryFactor (p ^ n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      let k := n.factorization p
      let m := n / p ^ k
      have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpn
      have hdecomp : n = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hcop : (p ^ k).Coprime m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hm1 : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hp_gt1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
      have hmn : m < n := by
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hp_gt1 (by omega)
          _ = n := hdecomp.symm
      rw [hdecomp, leastPrimaryFactor_mul_of_coprime hcop, le_inf_iff, ih m hmn hm1, ← hdecomp]
      refine ⟨fun ⟨hpk, hm⟩ r hr ↦ ?_, fun hall ↦ ⟨hall p (Nat.mem_primeFactors.mpr
        ⟨hp, hpn, by omega⟩), fun r hr ↦ ?_⟩⟩
      · by_cases hrp : r = p
        · subst hrp; exact hpk
        · have hr_prime := Nat.prime_of_mem_primeFactors hr
          have hrm : r ∣ m := by
            have hrd := Nat.dvd_of_mem_primeFactors hr
            rw [hdecomp] at hrd
            have hrcop0 : Nat.Coprime r p :=
              hr_prime.coprime_iff_not_dvd.mpr fun hdiv ↦
                hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hdiv)
            exact (hrcop0.pow_right k).dvd_of_dvd_mul_left hrd
          have hrf : n.factorization r = m.factorization r := by
            conv_lhs => rw [hdecomp]
            rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega), Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrp), zero_add]
          rw [hrf]
          exact hm r (Nat.mem_primeFactors.mpr ⟨hr_prime, hrm, by omega⟩)
      · have hrm := Nat.dvd_of_mem_primeFactors hr
        have hrn : r ∣ n := by rw [hdecomp]; exact dvd_mul_of_dvd_right hrm _
        have hrp : r ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hp (by omega) hrm
        have hrf : m.factorization r = n.factorization r := by
          conv_rhs => rw [hdecomp]
          rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega), Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrp), zero_add]
        rw [hrf]
        exact hall r (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hr, hrn, by omega⟩)

private lemma nonempty_addEquiv_zmod_of_isAddCyclic {G : Type*} [AddCommGroup G] [Finite G]
    [IsAddCyclic G] : Nonempty (ZMod (Nat.card G) ≃+ G) := by
  classical
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp ‹IsAddCyclic G›
  let φ : ZMod (Nat.card G) →+ G := ZMod.lift (n := Nat.card G)
    ⟨zmultiplesHom G g, by
      simp only [zmultiplesHom_apply, ← hg, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← ZMod.natCast_zmod_val x] at hx ⊢
    have hval : φ ((x.val : ℤ) : ZMod (Nat.card G)) = 0 := by simpa using hx
    rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, hg] at hval
    exact (ZMod.natCast_eq_zero_iff x.val (Nat.card G)).mpr hval
  let _ := Fintype.ofFinite G
  exact ⟨AddEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by simp⟩)⟩

/-- For an odd prime $p$ and $k \ge 1$, $S(p^k)$ equals the least primary factor $\ell^s \| (p - 1)$
($\ell$ prime, $s \ge 1$) of $p - 1$. -/
theorem leastPrimaryFactor_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 1 ≤ k) :
    leastPrimaryFactor (p ^ k) =
      sInf {q : ENat | ∃ ℓ s : ℕ, ℓ.Prime ∧ 1 ≤ s ∧
        (p - 1).factorization ℓ = s ∧ q = (ℓ ^ s : ℕ)} := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  have hp2 : p ≠ 2 := hp_odd.ne_two_of_dvd_nat dvd_rfl
  have hcyc : IsCyclic (ZMod (p ^ (r + 1)))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 (r + 1)
  have hadd_cyc : IsAddCyclic (Additive (ZMod (p ^ (r + 1)))ˣ) :=
    isAddCyclic_additive_iff.mpr hcyc
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.ne_zero⟩
  have hcard : Nat.card (Additive (ZMod (p ^ (r + 1)))ˣ) = p ^ r * (p - 1) := by
    change Nat.card (ZMod (p ^ (r + 1)))ˣ = p ^ r * (p - 1)
    let _ := Fintype.ofFinite (ZMod (p ^ (r + 1)))ˣ
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  obtain ⟨e₁⟩ := nonempty_addEquiv_zmod_of_isAddCyclic (G := Additive (ZMod (p ^ (r + 1)))ˣ)
  have hcop : (p ^ r).Coprime (p - 1) :=
    ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left r
  let e : Additive (ZMod (p ^ (r + 1)))ˣ ≃+ ZMod (p ^ r) × ZMod (p - 1) :=
    e₁.symm.trans ((ZMod.ringEquivCongr hcard).toAddEquiv.trans
      (ZMod.chineseRemainder hcop).toAddEquiv)
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have hulm (ℓ j : ℕ) (hℓ : ℓ.Prime) :
      AddCommGroup.ulmInvariant (Additive (ZMod (p ^ (r + 1)))ˣ) ℓ j =
        (if ℓ = p ∧ r = j + 1 then 1 else 0) +
          (if (p - 1).factorization ℓ = j + 1 then 1 else 0) := by
    rw [AddCommGroup.ulmInvariant_congr e ℓ j, AddCommGroup.ulmInvariant_prod hℓ j,
      AddCommGroup.ulmInvariant_zmod_prime_pow hℓ hp r j, AddCommGroup.ulmInvariant_zmod hℓ j]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨ℓ, s, hℓ, hs1, hfac, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    refine leastPrimaryFactor_le_of_ulmInvariant_pos hℓ ?_
    rw [hulm ℓ j hℓ, ite_eq_left_iff.mpr (fun h ↦ absurd hfac h)]
    omega
  · rw [leastPrimaryFactor_def]
    refine le_sInf ?_
    rintro _ ⟨ℓ, j, hℓ, hu, rfl⟩
    rw [hulm ℓ j hℓ] at hu
    by_cases hfac : (p - 1).factorization ℓ = j + 1
    · exact sInf_le ⟨ℓ, j + 1, hℓ, Nat.succ_pos j, hfac, rfl⟩
    · simp only [hfac, ↓reduceIte, add_zero] at hu
      have hcond : ℓ = p ∧ r = j + 1 := by
        by_contra hnc
        simp [hnc] at hu
      obtain ⟨hℓp, _⟩ := hcond
      rw [hℓp]
      have h2dvd : 2 ∣ p - 1 := by
        rcases hp_odd with ⟨t, rfl⟩
        exact ⟨t, by omega⟩
      let v := (p - 1).factorization 2
      have hv1 : 1 ≤ v :=
        Nat.prime_two.factorization_pos_of_dvd (by have := hp.two_le; omega) h2dvd
      have h2pow_le : 2 ^ v ≤ p - 1 := Nat.ordProj_le 2 (by have := hp.two_le; omega)
      have hp_sub_le : p - 1 ≤ p := Nat.sub_le p 1
      have hp_le : p ≤ p ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) p
      have hlt : (2 ^ v : ENat) ≤ (p ^ (j + 1) : ℕ) :=
        ENat.natCast_le_natCast.mpr (le_trans (le_trans h2pow_le hp_sub_le) hp_le)
      exact le_trans (sInf_le ⟨2, v, Nat.prime_two, hv1, rfl, rfl⟩) hlt

/-- For powers of $2$, $S(2^k) = \top$ when $k \le 1$ and $S(2^k) = 2$ when $k \ge 2$. -/
theorem leastPrimaryFactor_two_pow (k : ℕ) :
    leastPrimaryFactor (2 ^ k) = if k ≤ 1 then ⊤ else 2 := by
  split_ifs with hk
  · interval_cases k
    · simp
    · simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
    rw [add_comm]
    refine leastPrimaryFactor_eq_two_of_ulmInvariant_pos ?_
    let H := Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ (r + 2)))ˣ)
    let K := Subgroup.zpowers (-1 : (ZMod (2 ^ (r + 2)))ˣ)
    have hcomp : H.IsComplement' K := ZMod.isComplement'_zpowers_unitFive_neg_one (r + 2)
    let mulHK : H × K →* (ZMod (2 ^ (r + 2)))ˣ :=
      { toFun := fun x ↦ x.1.1 * x.2.1
        map_one' := mul_one 1
        map_mul' := fun x y ↦ by
          change (x.1.1 * y.1.1) * (x.2.1 * y.2.1) = (x.1.1 * x.2.1) * (y.1.1 * y.2.1)
          exact mul_mul_mul_comm x.1.1 y.1.1 x.2.1 y.2.1 }
    have hbij : Function.Bijective mulHK := by
      refine ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
      · have hdisj := hcomp.disjoint
        have hxy' : x.1.1 * x.2.1 = y.1.1 * y.2.1 := hxy
        have hcancel := congrArg (· * (y.1.1⁻¹ * x.2.1⁻¹)) hxy'
        rw [mul_mul_mul_comm x.1.1 x.2.1 y.1.1⁻¹ x.2.1⁻¹, mul_inv_cancel, mul_one,
          mul_mul_mul_comm y.1.1 y.2.1 y.1.1⁻¹ x.2.1⁻¹, mul_inv_cancel, one_mul] at hcancel
        have h1 : x.1.1 * y.1.1⁻¹ ∈ H ⊓ K :=
          ⟨H.mul_mem x.1.2 (H.inv_mem y.1.2), hcancel ▸ K.mul_mem y.2.2 (K.inv_mem x.2.2)⟩
        rw [hdisj.eq_bot, Subgroup.mem_bot] at h1
        have hx1 : x.1 = y.1 := Subtype.ext (mul_inv_eq_one.mp h1)
        have hx2 : x.2 = y.2 := Subtype.ext (eq_of_mul_inv_eq_one (hcancel.symm.trans h1)).symm
        exact Prod.ext hx1 hx2
      · have hg : g ∈ H ⊔ K := by rw [hcomp.sup_eq_top]; trivial
        rcases Subgroup.mem_sup.mp hg with ⟨h, hh, k', hk', rfl⟩
        exact ⟨(⟨h, hh⟩, ⟨k', hk'⟩), rfl⟩
    have h4le : 4 ≤ 2 ^ (r + 2) :=
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have : Nontrivial (ZMod (2 ^ (r + 2))) := ZMod.nontrivial_iff.mpr (by omega)
    have hcardK : Nat.card (Additive K) = 2 := by
      change Nat.card K = 2
      rw [Nat.card_zpowers, Units.orderOf_neg_one, ZMod.ringChar_zmod_n]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsAddCyclic (Additive K) := isAddCyclic_of_prime_card (p := 2) hcardK
    obtain ⟨eK⟩ := nonempty_addEquiv_zmod_of_isAddCyclic (G := Additive K)
    let eK' : ZMod 2 ≃+ Additive K := (ZMod.ringEquivCongr hcardK.symm).toAddEquiv.trans eK
    let e : Additive (ZMod (2 ^ (r + 2)))ˣ ≃+ Additive H × ZMod 2 :=
      ((MulEquiv.ofBijective mulHK hbij).symm.toAdditive.trans (additiveProdAddEquiv _ _)).trans
        (AddEquiv.prodCongr (AddEquiv.refl _) eK'.symm)
    rw [AddCommGroup.ulmInvariant_congr e 2 0, AddCommGroup.ulmInvariant_prod Nat.prime_two 0]
    have h2 : AddCommGroup.ulmInvariant (ZMod 2) 2 0 = 1 := by
      simpa using AddCommGroup.ulmInvariant_zmod_prime_pow Nat.prime_two Nat.prime_two 1 0
    omega

/-- Partial-function view of $S(n)$: returns `none` for $n \le 2$ (where $M_n$ is trivial) and
`some s` for $n \ge 3$, where $s$ is the least primary factor of $M_n$. -/
noncomputable def leastPrimaryFactor? (n : ℕ) : Option ℕ :=
  if n ≤ 2 then none else some (leastPrimaryFactor n).toNat

/-- Definitional unfolding of `leastPrimaryFactor?`. -/
theorem leastPrimaryFactor?_def (n : ℕ) :
    leastPrimaryFactor? n = if n ≤ 2 then none else some (leastPrimaryFactor n).toNat := by
  rfl

/-- `leastPrimaryFactor? n = none` if and only if $n \le 2$. -/
theorem leastPrimaryFactor?_eq_none_iff (n : ℕ) :
    leastPrimaryFactor? n = none ↔ n ≤ 2 := by
  rw [leastPrimaryFactor?_def]
  split_ifs with hn <;> simp [hn]

/-- `leastPrimaryFactor? n = some s` if and only if $n \ge 3$ and $S(n) = s$. -/
theorem leastPrimaryFactor?_eq_some_iff {n s : ℕ} :
    leastPrimaryFactor? n = some s ↔ 3 ≤ n ∧ leastPrimaryFactor n = (s : ENat) := by
  rw [leastPrimaryFactor?_def]
  split_ifs with hn
  · simp [show ¬(3 ≤ n) by omega]
  · simp only [Option.some.injEq]
    have hne : leastPrimaryFactor n ≠ ⊤ := by
      intro htop
      exact hn ((leastPrimaryFactor_eq_top_iff (by omega)).mp htop)
    refine ⟨fun h ↦ ⟨by omega, by rw [← h, ENat.natCast_toNat hne]⟩, fun ⟨_, hs⟩ ↦ by simp [hs]⟩

/-- The set $\mathcal{E}_q(x) = \{1 \le n \le \lfloor x \rfloor \mid S(n) = q\}$ from
Definition 1.2. -/
noncomputable def excCountSet (q : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ leastPrimaryFactor n = (q : ENat)

/-- Definitional unfolding of `excCountSet`. -/
theorem excCountSet_def (q : ℕ) (x : ℝ) :
    excCountSet q x = (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ leastPrimaryFactor n = (q : ENat) := by
  rfl

/-- Membership characterization for `excCountSet q x`. -/
@[simp, grind =]
theorem mem_excCountSet_iff {q n : ℕ} {x : ℝ} :
    n ∈ excCountSet q x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ leastPrimaryFactor n = (q : ENat) := by
  rw [excCountSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-! ### 2. Detection of `S(n) ≠ 2` and splitting of `A_3(x)`
(`Lemma 2.1`, `Definition 2.2`, `Lemma 2.3`) -/

/-- **Lemma 2.1**: for $n \ge 1$, $S(n) \ne 2$ if and only if $4 \nmid n$ and
every odd prime $p \mid n$ satisfies $p \equiv 1 \pmod 4$. -/
theorem leastPrimaryFactor_ne_two_iff {n : ℕ} (hn : 1 ≤ n) :
    leastPrimaryFactor n ≠ 2 ↔
      ¬(4 ∣ n) ∧ ∀ p : ℕ, p.Prime → p ∣ n → Odd p → p ≡ 1 [MOD 4] := by
  have hge3 : leastPrimaryFactor n ≠ 2 ↔ (3 : ENat) ≤ leastPrimaryFactor n := by
    refine ⟨fun hne ↦ ?_, fun hle h2 ↦ by
      rw [h2] at hle
      exact not_le_of_gt (by decide : (2 : ENat) < 3) hle⟩
    have h2le := two_le_leastPrimaryFactor n
    cases hval : leastPrimaryFactor n with
    | top => simp
    | coe m =>
      rw [hval] at h2le hne
      have hm2 : 2 ≤ m := ENat.natCast_le_natCast.mp h2le
      have hmne : m ≠ 2 := fun h ↦ hne (by simp [h])
      exact ENat.natCast_le_natCast.mpr (by omega : 3 ≤ m)
  rw [hge3, le_leastPrimaryFactor_iff_forall_primeFactors hn 3]
  refine ⟨fun hall ↦ ⟨fun h4 ↦ ?_, fun p hp hpn hp_odd ↦ ?_⟩, fun ⟨h4, hodd⟩ p hp ↦ ?_⟩
  · have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, by omega⟩
    have h2le := hall 2 h2mem
    rw [leastPrimaryFactor_two_pow] at h2le
    have hfac2 : 2 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using h4)
    rw [ite_eq_right_iff.mpr (by omega)] at h2le
    exact not_le_of_gt (by decide : (2 : ENat) < 3) h2le
  · have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
    have hk1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hpn
    have hple := hall p hpmem
    rw [leastPrimaryFactor_odd_prime_pow hp hp_odd hk1] at hple
    have h2dvd : 2 ∣ p - 1 := by
      rcases hp_odd with ⟨t, rfl⟩
      exact ⟨t, by omega⟩
    let v := (p - 1).factorization 2
    have hv1 : 1 ≤ v := Nat.prime_two.factorization_pos_of_dvd (by have := hp.two_le; omega) h2dvd
    have h2v : (3 : ENat) ≤ (2 ^ v : ℕ) :=
      le_trans hple (sInf_le ⟨2, v, Nat.prime_two, hv1, rfl, rfl⟩)
    have hv2 : 2 ≤ v := by
      have h3v : 3 ≤ 2 ^ v := ENat.natCast_le_natCast.mp h2v
      by_contra hvlt
      have hv1' : v = 1 := by omega
      rw [hv1'] at h3v
      omega
    have h4dvd : 4 ∣ p - 1 := by
      have : 2 ^ 2 ∣ p - 1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (by have := hp.two_le; omega)).mpr hv2
      simpa using this
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h4dvd).symm
  · have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.eq_two_or_odd' with rfl | hp_odd
    · rw [leastPrimaryFactor_two_pow]
      have hfac1 : n.factorization 2 ≤ 1 := by
        by_contra hgt
        apply h4
        have : 2 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr
          (by omega)
        simpa using this
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfac1 h)]
      exact le_top
    · have hk1 : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd (by omega) hpdvd
      rw [leastPrimaryFactor_odd_prime_pow hp_prime hp_odd hk1]
      refine le_sInf ?_
      rintro _ ⟨ℓ, s, hℓ, hs1, hfac, rfl⟩
      refine ENat.natCast_le_natCast.mpr ?_
      rcases hℓ.eq_two_or_odd' with rfl | hℓ_odd
      · have h4dvd : 4 ∣ p - 1 := (Nat.modEq_iff_dvd' hp_prime.one_lt.le).mp
          (hodd p hp_prime hpdvd hp_odd).symm
        have hv2 : 2 ≤ s := by
          rw [← hfac]
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
            (by have := hp_prime.two_le; omega)).mp (by simpa using h4dvd)
        calc
          3 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hv2
      · have hℓ2 : ℓ ≠ 2 := hℓ_odd.ne_two_of_dvd_nat dvd_rfl
        have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
        exact le_trans hℓ3 (Nat.le_self_pow (by omega) ℓ)

/-- The set $\mathcal{A}_q(x) = \{1 \le n \le \lfloor x \rfloor \mid S(n) \ge q\}$ from
Definition 2.2 (generalized to any $q$). -/
noncomputable def geCountSet (q : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (q : ENat) ≤ leastPrimaryFactor n

/-- Definitional unfolding of `geCountSet`. -/
theorem geCountSet_def (q : ℕ) (x : ℝ) :
    geCountSet q x = (Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ (q : ENat) ≤ leastPrimaryFactor n := by
  rfl

/-- Membership characterization for `geCountSet q x`. -/
@[simp, grind =]
theorem mem_geCountSet_iff {q n : ℕ} {x : ℝ} :
    n ∈ geCountSet q x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ (q : ENat) ≤ leastPrimaryFactor n := by
  rw [geCountSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The set $\mathcal{A}'_q(x) = \{n \in \mathcal{A}_q(x) \mid n \text{ odd}\}$ from
Definition 2.2 (generalized to any $q$). -/
noncomputable def oddGeCountSet (q : ℕ) (x : ℝ) : Finset ℕ :=
  (geCountSet q x).filter Odd

/-- Definitional unfolding of `oddGeCountSet`. -/
theorem oddGeCountSet_def (q : ℕ) (x : ℝ) :
    oddGeCountSet q x = (geCountSet q x).filter Odd := by
  rfl

/-- Membership characterization for `oddGeCountSet q x`. -/
@[simp, grind =]
theorem mem_oddGeCountSet_iff {q n : ℕ} {x : ℝ} :
    n ∈ oddGeCountSet q x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ (q : ENat) ≤ leastPrimaryFactor n ∧ Odd n := by
  rw [oddGeCountSet_def, Finset.mem_filter, mem_geCountSet_iff]
  tauto

/-- Since $S(n) \ge 2$ for every $n$,
$\mathcal{A}_3(x) = \{1 \le n \le \lfloor x \rfloor \mid S(n) \ne 2\}$. -/
theorem geCountSet_three_eq_ne_two (x : ℝ) :
    geCountSet 3 x = (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ leastPrimaryFactor n ≠ 2) := by
  ext n
  simp only [geCountSet_def, Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun _ ↦ ⟨fun h3 h2 ↦ by
    rw [h2] at h3
    exact not_le_of_gt (by decide : (2 : ENat) < 3) h3, fun hne ↦ ?_⟩
  have h2le := two_le_leastPrimaryFactor n
  cases hval : leastPrimaryFactor n with
  | top => simp
  | coe m =>
    rw [hval] at h2le hne
    have hm2 : 2 ≤ m := ENat.natCast_le_natCast.mp h2le
    have hmne : m ≠ 2 := fun h ↦ hne (by simp [h])
    exact ENat.natCast_le_natCast.mpr (by omega : 3 ≤ m)

/-! ### 3. Next prime power `q^+` and inclusion–exclusion (`Definition 3.1`, eq. `(3.1)`) -/

/-- **Definition 3.1**:
$q^+ = \inf \{r \in \mathbb{N} \mid q < r \text{ and } r \text{ is a prime power}\}$. -/
noncomputable def nextPrimePower (q : ℕ) : ℕ :=
  sInf {r : ℕ | q < r ∧ IsPrimePow r}

/-- Definitional unfolding of `nextPrimePower`. -/
theorem nextPrimePower_def (q : ℕ) :
    nextPrimePower q = sInf {r : ℕ | q < r ∧ IsPrimePow r} := by
  rfl

private lemma nonempty_gt_and_isPrimePow (q : ℕ) :
    {r : ℕ | q < r ∧ IsPrimePow r}.Nonempty := by
  obtain ⟨p, hqp, hp⟩ := Nat.exists_infinite_primes (q + 1)
  exact ⟨p, by omega, hp.isPrimePow⟩

/-- $q < q^+$ for every $q \in \mathbb{N}$. -/
theorem lt_nextPrimePower (q : ℕ) : q < nextPrimePower q :=
  (Nat.sInf_mem (nonempty_gt_and_isPrimePow q)).1

/-- $q^+$ is a prime power for every $q \in \mathbb{N}$. -/
theorem isPrimePow_nextPrimePower (q : ℕ) : IsPrimePow (nextPrimePower q) :=
  (Nat.sInf_mem (nonempty_gt_and_isPrimePow q)).2

/-- Any prime power $r > q$ satisfies $q^+ \le r$. -/
theorem nextPrimePower_le {q r : ℕ} (hqr : q < r) (hr : IsPrimePow r) :
    nextPrimePower q ≤ r :=
  Nat.sInf_le ⟨hqr, hr⟩

/-- If $r > q$ is a prime power with no prime powers strictly between $q$ and $r$, then
$q^+ = r$. -/
theorem nextPrimePower_eq_of_isPrimePow {q r : ℕ} (hqr : q < r) (hr : IsPrimePow r)
    (hmin : ∀ s : ℕ, q < s → s < r → ¬IsPrimePow s) : nextPrimePower q = r := by
  refine le_antisymm (nextPrimePower_le hqr hr) ?_
  by_contra hlt
  exact hmin _ (lt_nextPrimePower q) (not_le.mp hlt) (isPrimePow_nextPrimePower q)

/-- $2^+ = 3$. -/
@[simp]
theorem nextPrimePower_two : nextPrimePower 2 = 3 :=
  nextPrimePower_eq_of_isPrimePow (by decide) Nat.prime_three.isPrimePow (fun _ _ _ ↦ by omega)

/-- $3^+ = 4$. -/
@[simp]
theorem nextPrimePower_three : nextPrimePower 3 = 4 :=
  nextPrimePower_eq_of_isPrimePow (by decide) (by decide) (fun _ _ _ ↦ by omega)

/-- $4^+ = 5$. -/
@[simp]
theorem nextPrimePower_four : nextPrimePower 4 = 5 :=
  nextPrimePower_eq_of_isPrimePow (by decide) Nat.prime_five.isPrimePow (fun _ _ _ ↦ by omega)

/-- $5^+ = 7$. -/
@[simp]
theorem nextPrimePower_five : nextPrimePower 5 = 7 :=
  nextPrimePower_eq_of_isPrimePow (by decide) (by decide : Nat.Prime 7).isPrimePow fun s h1 h2 ↦ by
    have : s = 6 := by omega
    subst this
    decide

/-- **Equation `(3.1)`**: for every $q \in \mathbb{N}$ (in particular every
prime power $q$), $\#\mathcal{E}_q(x) = \#\mathcal{A}_q(x) - \#\mathcal{A}_{q^+}(x)$. -/
theorem card_excCountSet_eq_sub (q : ℕ) (x : ℝ) :
    (excCountSet q x).card = (geCountSet q x).card - (geCountSet (nextPrimePower q) x).card := by
  have hsub : geCountSet (nextPrimePower q) x ⊆ geCountSet q x := by
    intro n hn
    rw [mem_geCountSet_iff] at hn ⊢
    exact ⟨hn.1, hn.2.1, le_trans (ENat.natCast_le_natCast.mpr (lt_nextPrimePower q).le) hn.2.2⟩
  have hsdiff : geCountSet q x \ geCountSet (nextPrimePower q) x = excCountSet q x := by
    ext n
    simp only [Finset.mem_sdiff, mem_geCountSet_iff, mem_excCountSet_iff]
    refine ⟨fun ⟨⟨hn1, hnx, hqle⟩, hnot⟩ ↦ ⟨hn1, hnx, ?_⟩, fun ⟨hn1, hnx, heq⟩ ↦
      ⟨⟨hn1, hnx, heq ▸ le_rfl⟩, fun ⟨_, _, hqplus⟩ ↦ ?_⟩⟩
    · have hlt : leastPrimaryFactor n < (nextPrimePower q : ENat) :=
        not_le.mp fun hle ↦ hnot ⟨hn1, hnx, hle⟩
      cases hval : leastPrimaryFactor n with
      | top =>
        rw [hval] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
      | coe r =>
        rw [hval] at hqle hlt
        have hqr : q ≤ r := ENat.natCast_le_natCast.mp hqle
        have hrqplus : r < nextPrimePower q := ENat.natCast_lt_natCast.mp hlt
        have hr_pp : IsPrimePow r := by
          have hmem : (r : ENat) ∈ {m : ENat | ∃ p k : ℕ, p.Prime ∧
              0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k ∧
              m = (p ^ (k + 1) : ℕ)} := by
            have hne : {m : ENat | ∃ p k : ℕ, p.Prime ∧
                0 < AddCommGroup.ulmInvariant (Additive (ZMod n)ˣ) p k ∧
                m = (p ^ (k + 1) : ℕ)}.Nonempty := by
              by_contra hemp
              rw [Set.not_nonempty_iff_eq_empty] at hemp
              rw [leastPrimaryFactor_def, hemp, sInf_empty] at hval
              exact ENat.natCast_ne_top r hval.symm
            rw [← hval, leastPrimaryFactor_def]
            exact csInf_mem hne
          rcases hmem with ⟨p, k, hp, _, hpk⟩
          have hr_eq : r = p ^ (k + 1) := ENat.natCast_inj.mp hpk
          rw [hr_eq]
          exact hp.isPrimePow.pow (Nat.succ_ne_zero k)
        have hreq : r = q := by
          by_contra hne
          exact not_le_of_gt hrqplus (nextPrimePower_le (by omega) hr_pp)
        simp [hreq]
    · rw [heq] at hqplus
      exact not_le_of_gt (ENat.natCast_lt_natCast.mpr (lt_nextPrimePower q)) hqplus
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub]

/-! ### 4. Prime-power threshold exponents, characterization of `S(m) ≥ q`, residue counts,
and odd splitting (`Definitions 3.2–3.3`, `Lemmas 3.4–3.5`, `Proposition 3.6`,
`Remark 3.7`, `Lemma 3.12`) -/

/-- **Definition 3.2**: for a prime $p$ and prime power $q$ with $p < q$,
$m(p, q)$ is the largest positive integer $m$ such that $p^m < q$ (and $0$ when $q \le p$). -/
def primePowThresholdExp (p q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter fun m ↦ p ^ m < q).sup id

/-- Definitional unfolding of `primePowThresholdExp`. -/
theorem primePowThresholdExp_def (p q : ℕ) :
    primePowThresholdExp p q = ((Finset.Icc 1 q).filter fun m ↦ p ^ m < q).sup id := by
  rfl

/-- When $2 \le p < q$, $1 \le m(p, q)$. -/
theorem one_le_primePowThresholdExp {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    1 ≤ primePowThresholdExp p q := by
  rw [primePowThresholdExp_def]
  have h1 : 1 ∈ (Finset.Icc 1 q).filter fun m ↦ p ^ m < q := by
    simp only [Finset.mem_filter, Finset.mem_Icc, pow_one]
    omega
  exact Finset.le_sup (f := id) h1

/-- When $2 \le p < q$, $p^{m(p, q)} < q$. -/
theorem pow_primePowThresholdExp_lt {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    p ^ primePowThresholdExp p q < q := by
  rw [primePowThresholdExp_def]
  have hne : ((Finset.Icc 1 q).filter fun m ↦ p ^ m < q).Nonempty :=
    ⟨1, by simp only [Finset.mem_filter, Finset.mem_Icc, pow_one]; omega⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hsup]
  exact (Finset.mem_filter.mp hm).2

/-- When $2 \le p$, $q \le p^{m(p, q) + 1}$. -/
theorem le_pow_primePowThresholdExp_succ {p q : ℕ} (hp : 2 ≤ p) :
    q ≤ p ^ (primePowThresholdExp p q + 1) := by
  by_contra hlt
  have hlt' : p ^ (primePowThresholdExp p q + 1) < q := not_le.mp hlt
  have hle_q : primePowThresholdExp p q + 1 ≤ q := le_of_lt <| by
    calc
      primePowThresholdExp p q + 1 < 2 ^ (primePowThresholdExp p q + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (primePowThresholdExp p q + 1) := Nat.pow_le_pow_left hp _
      _ < q := hlt'
  have hmem : primePowThresholdExp p q + 1 ∈ (Finset.Icc 1 q).filter fun m ↦ p ^ m < q := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hle_q⟩, hlt'⟩
  have hsup : primePowThresholdExp p q + 1 ≤ primePowThresholdExp p q :=
    Finset.le_sup (f := id) hmem
  omega

/-- For $2 \le p < q$ and $m \ge 1$, $m \le m(p, q)$ if and only if $p^m < q$. -/
theorem le_primePowThresholdExp_iff {p q m : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hm : 1 ≤ m) :
    m ≤ primePowThresholdExp p q ↔ p ^ m < q := by
  refine ⟨fun hle ↦ lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hle)
    (pow_primePowThresholdExp_lt hp hpq), fun hlt ↦ ?_⟩
  have hmq : m ≤ q := le_of_lt <| by
    calc
      m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ p ^ m := Nat.pow_le_pow_left hp m
      _ < q := hlt
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmq⟩, hlt⟩)

/-- For $2 \le p < q$, $m(p, q) = \lceil (\log q) / \log p \rceil - 1$. -/
theorem primePowThresholdExp_eq_ceil_log_sub_one {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    primePowThresholdExp p q = ⌈Real.log q / Real.log p⌉₊ - 1 := by
  set m := primePowThresholdExp p q
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < p := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  have hlt_pow : ((p : ℝ) ^ m) < q := by exact_mod_cast pow_primePowThresholdExp_lt hp hpq
  have hle_pow : (q : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
    exact_mod_cast le_pow_primePowThresholdExp_succ (q := q) hp
  have hlow : (m : ℝ) < Real.log q / Real.log p := by
    rw [lt_div_iff₀ hlogp_pos, ← Real.log_pow]
    exact Real.log_lt_log (pow_pos hp_pos m) hlt_pow
  have hhigh : Real.log q / Real.log p ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlogp_pos, ← Real.log_pow]
    exact Real.log_le_log hq_pos hle_pow
  have hceil : ⌈Real.log q / Real.log p⌉₊ = m + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr ⟨by exact_mod_cast hlow, hhigh⟩
  omega

/-- $m(2, 3) = 1$. -/
@[simp]
theorem primePowThresholdExp_two_three : primePowThresholdExp 2 3 = 1 := by rfl

/-- $m(2, 4) = 1$. -/
@[simp]
theorem primePowThresholdExp_two_four : primePowThresholdExp 2 4 = 1 := by rfl

/-- $m(3, 4) = 1$. -/
@[simp]
theorem primePowThresholdExp_three_four : primePowThresholdExp 3 4 = 1 := by rfl

/-- $m(2, 5) = 2$. -/
@[simp]
theorem primePowThresholdExp_two_five : primePowThresholdExp 2 5 = 2 := by rfl

/-- $m(3, 5) = 1$. -/
@[simp]
theorem primePowThresholdExp_three_five : primePowThresholdExp 3 5 = 1 := by rfl

/-- **Lemma 3.4**: for primes $\ell, p$ and any $q > \ell$ (in
particular any prime power $q \ge 3$ with $\ell < q$), there exists $s \ge 1$ such that
$\ell^s < q$ and $\ell^s \| (p - 1)$ if and only if $p \equiv 1 \pmod \ell$ and
$p \not\equiv 1 \pmod{\ell^{m(\ell, q) + 1}}$. -/
theorem exists_prime_pow_exact_dvd_sub_one_iff {ℓ p q : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hℓq : ℓ < q) :
    (∃ s : ℕ, 1 ≤ s ∧ ℓ ^ s < q ∧ ℓ ^ s ∣ p - 1 ∧ ¬(ℓ ^ (s + 1) ∣ p - 1)) ↔
      p ≡ 1 [MOD ℓ] ∧ ¬(p ≡ 1 [MOD ℓ ^ (primePowThresholdExp ℓ q + 1)]) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_sub_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hmod_iff (d : ℕ) : p ≡ 1 [MOD d] ↔ d ∣ p - 1 :=
    ⟨fun h ↦ (Nat.modEq_iff_dvd' hp1).mp h.symm, fun h ↦ ((Nat.modEq_iff_dvd' hp1).mpr h).symm⟩
  rw [hmod_iff ℓ, hmod_iff (ℓ ^ (primePowThresholdExp ℓ q + 1))]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs1, hℓsq, hdvd, hndvd⟩
    refine ⟨dvd_trans (dvd_pow_self ℓ (by omega)) hdvd, fun hbig ↦ hndvd ?_⟩
    have hsle : s ≤ primePowThresholdExp ℓ q :=
      (le_primePowThresholdExp_iff hℓ.two_le hℓq hs1).mpr hℓsq
    exact dvd_trans (pow_dvd_pow ℓ (Nat.succ_le_succ hsle)) hbig
  · rintro ⟨hℓ_dvd, hbig_ndvd⟩
    let s := (p - 1).factorization ℓ
    have hs1 : 1 ≤ s := hℓ.factorization_pos_of_dvd hp_sub_ne hℓ_dvd
    have hdvd : ℓ ^ s ∣ p - 1 := Nat.ordProj_dvd (p - 1) ℓ
    have hndvd : ¬(ℓ ^ (s + 1) ∣ p - 1) := fun hdiv ↦ by
      have := (hℓ.pow_dvd_iff_le_factorization hp_sub_ne).mp hdiv
      omega
    have hsle : s ≤ primePowThresholdExp ℓ q := by
      by_contra hgt
      exact hbig_ndvd (dvd_trans (pow_dvd_pow ℓ (by omega)) hdvd)
    exact ⟨s, hs1, (le_primePowThresholdExp_iff hℓ.two_le hℓq hs1).mp hsle, hdvd, hndvd⟩

/-- **Lemma 3.5**: for an odd prime power $p^k$ ($k \ge 1$) and any
$q \in \mathbb{N}$ (in particular any prime power $q \ge 3$), $S(p^k) \ge q$ if and only if for
every prime $\ell < q$, either $p \not\equiv 1 \pmod \ell$ or
$p \equiv 1 \pmod{\ell^{m(\ell, q) + 1}}$. -/
theorem le_leastPrimaryFactor_odd_prime_pow_iff {p k q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk : 1 ≤ k) :
    (q : ENat) ≤ leastPrimaryFactor (p ^ k) ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ < q →
        ¬(p ≡ 1 [MOD ℓ]) ∨ p ≡ 1 [MOD ℓ ^ (primePowThresholdExp ℓ q + 1)] := by
  have hp_sub_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  rw [leastPrimaryFactor_odd_prime_pow hp hp_odd hk, le_sInf_iff]
  have hneg : (∀ m ∈ {m : ENat | ∃ ℓ s : ℕ, ℓ.Prime ∧ 1 ≤ s ∧
      (p - 1).factorization ℓ = s ∧ m = (ℓ ^ s : ℕ)}, (q : ENat) ≤ m) ↔
      ¬∃ ℓ : ℕ, ℓ.Prime ∧ ℓ < q ∧
        (∃ s : ℕ, 1 ≤ s ∧ ℓ ^ s < q ∧ ℓ ^ s ∣ p - 1 ∧ ¬(ℓ ^ (s + 1) ∣ p - 1)) := by
    refine ⟨fun hall ⟨ℓ, hℓ, _, s, hs1, hℓsq, hdvd, hndvd⟩ ↦ ?_, fun hno ↦ ?_⟩
    · have hfac : (p - 1).factorization ℓ = s := by
        apply le_antisymm
        · by_contra hgt
          exact hndvd ((hℓ.pow_dvd_iff_le_factorization hp_sub_ne).mpr (by omega))
        · exact (hℓ.pow_dvd_iff_le_factorization hp_sub_ne).mp hdvd
      have hle := hall (ℓ ^ s : ℕ) ⟨ℓ, s, hℓ, hs1, hfac, rfl⟩
      exact not_lt_of_ge (ENat.natCast_le_natCast.mp hle) hℓsq
    · rintro _ ⟨ℓ, s, hℓ, hs1, hfac, rfl⟩
      refine ENat.natCast_le_natCast.mpr ?_
      by_contra hlt
      have hℓsq : ℓ ^ s < q := not_le.mp hlt
      have hℓq : ℓ < q := lt_of_le_of_lt (Nat.le_self_pow (by omega) ℓ) hℓsq
      have hdvd : ℓ ^ s ∣ p - 1 :=
        (hℓ.pow_dvd_iff_le_factorization hp_sub_ne).mpr (by omega)
      have hndvd : ¬(ℓ ^ (s + 1) ∣ p - 1) := fun hdiv ↦ by
        have := (hℓ.pow_dvd_iff_le_factorization hp_sub_ne).mp hdiv
        omega
      exact hno ⟨ℓ, hℓ, hℓq, s, hs1, hℓsq, hdvd, hndvd⟩
  rw [hneg]
  push Not
  refine forall₂_congr fun ℓ hℓ ↦ forall_congr' fun hℓq ↦ ?_
  have hex := exists_prime_pow_exact_dvd_sub_one_iff hℓ hp hℓq
  rw [← not_iff_not] at hex
  push Not at hex
  rw [← imp_iff_not_or]
  exact hex

/-- **Proposition 3.6**: for any integer $q \ge 3$ (in particular any prime
power $q \ge 3$) and any integer $m \ge 1$ (in particular $m \ge 3$), $S(m) \ge q$ if and only if:
(a) $4 \nmid m$;
(b) no odd prime $p \le q$ divides $m$; and
(c) for every prime $\ell < q$ and every odd prime $p \mid m$, either
    $p \not\equiv 1 \pmod \ell$ or $p \equiv 1 \pmod{\ell^{m(\ell, q) + 1}}$. -/
theorem le_leastPrimaryFactor_iff {q m : ℕ} (hq3 : 3 ≤ q) (hm : 1 ≤ m) :
    (q : ENat) ≤ leastPrimaryFactor m ↔
      ¬(4 ∣ m) ∧
        (∀ p : ℕ, p.Prime → Odd p → p ≤ q → ¬(p ∣ m)) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ < q → ∀ p : ℕ, p.Prime → Odd p → p ∣ m →
          ¬(p ≡ 1 [MOD ℓ]) ∨ p ≡ 1 [MOD ℓ ^ (primePowThresholdExp ℓ q + 1)]) := by
  rw [le_leastPrimaryFactor_iff_forall_primeFactors hm (q : ENat)]
  refine ⟨fun hall ↦ ⟨fun h4 ↦ ?_, fun p hp hp_odd hpq hpm ↦ ?_, fun ℓ hℓ hℓq p hp hp_odd hpm ↦ ?_⟩,
    fun ⟨h4, _, hcong⟩ p hpmem ↦ ?_⟩
  · have h2mem : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, by omega⟩
    have hqle := hall 2 h2mem
    rw [leastPrimaryFactor_two_pow] at hqle
    have hfac2 : 2 ≤ m.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using h4)
    rw [ite_eq_right_iff.mpr (by omega)] at hqle
    have hq2 : q ≤ 2 := ENat.natCast_le_natCast.mp hqle
    omega
  · have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
    have hk1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
    have hcond := (le_leastPrimaryFactor_odd_prime_pow_iff hp hp_odd hk1).mp (hall p hpmem)
    have hp2 : p ≠ 2 := hp_odd.ne_two_of_dvd_nat dvd_rfl
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    let ℓ := (p - 1).minFac
    have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_dvd : ℓ ∣ p - 1 := Nat.minFac_dvd (p - 1)
    have hℓ_le : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hℓ_dvd
    have hℓq : ℓ < q := by omega
    rcases hcond ℓ hℓ hℓq with hnot | hbig
    · exact hnot ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hℓ_dvd).symm
    · have hbig_dvd : ℓ ^ (primePowThresholdExp ℓ q + 1) ∣ p - 1 :=
        (Nat.modEq_iff_dvd' hp.one_lt.le).mp hbig.symm
      have hle_sub : ℓ ^ (primePowThresholdExp ℓ q + 1) ≤ p - 1 :=
        Nat.le_of_dvd (by omega) hbig_dvd
      have hq_le : q ≤ ℓ ^ (primePowThresholdExp ℓ q + 1) :=
        le_pow_primePowThresholdExp_succ hℓ.two_le
      omega
  · have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
    have hk1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
    exact (le_leastPrimaryFactor_odd_prime_pow_iff hp hp_odd hk1).mp
      (hall p hpmem) ℓ hℓ hℓq
  · have hp := Nat.prime_of_mem_primeFactors hpmem
    have hpm := Nat.dvd_of_mem_primeFactors hpmem
    rcases hp.eq_two_or_odd' with rfl | hp_odd
    · rw [leastPrimaryFactor_two_pow]
      have hfac1 : m.factorization 2 ≤ 1 := by
        by_contra hgt
        have h2le : 2 ≤ m.factorization 2 := by omega
        have h22 : 2 ^ 2 ∣ m :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2le
        exact h4 (by simpa using h22)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfac1 h)]
      exact le_top
    · have hk1 : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd (by omega) hpm
      exact (le_leastPrimaryFactor_odd_prime_pow_iff hp hp_odd hk1).mpr
        fun ℓ hℓ hℓq ↦ hcong ℓ hℓ hℓq p hp hp_odd hpm

/-- **Remark 3.7**: for a prime $\ell < q$, the set of
allowed reduced residue classes modulo $\ell^{m(\ell, q) + 1}$, consisting of
$1 \bmod \ell^{m(\ell, q) + 1}$ together with the residue classes congruent to neither $0$ nor
$1 \pmod \ell$. -/
def allowedResidueModPrimePow (ℓ q : ℕ) [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    Finset (ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) :=
  let π := ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ)
  Finset.univ.filter fun a ↦ (π a ≠ 0 ∧ π a ≠ 1) ∨ a = 1

/-- Definitional unfolding of `allowedResidueModPrimePow`. -/
theorem allowedResidueModPrimePow_def (ℓ q : ℕ) [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    allowedResidueModPrimePow ℓ q =
      let π := ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ)
      Finset.univ.filter fun a ↦ (π a ≠ 0 ∧ π a ≠ 1) ∨ a = 1 := by
  rfl

/-- Membership characterization for `allowedResidueModPrimePow ℓ q`. -/
@[simp, grind =]
theorem mem_allowedResidueModPrimePow_iff {ℓ q : ℕ}
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))]
    (a : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) :
    a ∈ allowedResidueModPrimePow ℓ q ↔
      (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ) a ≠ 0 ∧
        ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (primePowThresholdExp ℓ q))) (ZMod ℓ) a ≠ 1)
        ∨ a = 1 := by
  rw [allowedResidueModPrimePow_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ a)

/-- A natural number $n$ maps into `allowedResidueModPrimePow ℓ q` if and only if
$(n \not\equiv 0 \pmod \ell \wedge n \not\equiv 1 \pmod \ell) \vee
n \equiv 1 \pmod{\ell^{m(\ell, q) + 1}}$. -/
theorem natCast_mem_allowedResidueModPrimePow_iff {ℓ q n : ℕ} (hℓ : ℓ.Prime)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    (n : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) ∈ allowedResidueModPrimePow ℓ q ↔
      (¬(ℓ ∣ n) ∧ ¬(n ≡ 1 [MOD ℓ])) ∨ n ≡ 1 [MOD ℓ ^ (primePowThresholdExp ℓ q + 1)] := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [mem_allowedResidueModPrimePow_iff, map_natCast]
  have h0ℓ : ((n : ZMod ℓ) = 0) ↔ ℓ ∣ n := ZMod.natCast_eq_zero_iff n ℓ
  have h1ℓ : ((n : ZMod ℓ) = 1) ↔ n ≡ 1 [MOD ℓ] := by
    rw [← Nat.cast_one (R := ZMod ℓ), ZMod.natCast_eq_natCast_iff]
  have h1M : ((n : ZMod (ℓ ^ (primePowThresholdExp ℓ q + 1))) = 1) ↔
      n ≡ 1 [MOD ℓ ^ (primePowThresholdExp ℓ q + 1)] := by
    rw [← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff]
  simp only [ne_eq, h0ℓ, h1ℓ, h1M]

/-- **Remark 3.7**: for any prime $\ell$ and $q \in \mathbb{N}$
(in particular $\ell < q$ with $q \ge 3$ a prime power), there are exactly
$(\ell - 2)\ell^{m(\ell, q)} + 1$ allowed residue classes modulo $\ell^{m(\ell, q) + 1}$. -/
theorem card_allowedResidueModPrimePow_eq {ℓ q : ℕ} (hℓ : ℓ.Prime)
    [NeZero (ℓ ^ (primePowThresholdExp ℓ q + 1))] :
    (allowedResidueModPrimePow ℓ q).card = (ℓ - 2) * ℓ ^ primePowThresholdExp ℓ q + 1 := by
  set m := primePowThresholdExp ℓ q
  set M := ℓ ^ (m + 1)
  have hM_dvd : ℓ ∣ M := dvd_pow_self ℓ (Nat.succ_ne_zero m)
  let π : ZMod M →+* ZMod ℓ := ZMod.castHom hM_dvd (ZMod ℓ)
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hπ_surj : Function.Surjective π := fun b ↦ ⟨(b.val : ZMod M), by simp [π]⟩
  have hker_card : Nat.card π.toAddMonoidHom.ker = ℓ ^ m := by
    have hq_eqv := QuotientAddGroup.quotientKerEquivOfSurjective π.toAddMonoidHom hπ_surj
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.toAddMonoidHom.ker
    rw [Nat.card_congr hq_eqv.toEquiv, Nat.card_zmod, Nat.card_zmod] at hlag
    have hM_eq : M = ℓ * ℓ ^ m := pow_succ' ℓ m
    nth_rw 1 [hM_eq] at hlag
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos hlag.symm
  have hfiber (r : ZMod ℓ) : (Finset.univ.filter fun a : ZMod M ↦ π a = r).card = ℓ ^ m := by
    obtain ⟨a₀, rfl⟩ := hπ_surj r
    have hbij : (Finset.univ.filter fun a : ZMod M ↦ π a = π a₀).card =
        Nat.card π.toAddMonoidHom.ker := by
      rw [Nat.card_eq_fintype_card]
      refine Finset.card_bij
        (fun a ha ↦ ⟨a - a₀, by
          rw [AddMonoidHom.mem_ker]
          change π (a - a₀) = 0
          rw [map_sub, sub_eq_zero]
          exact (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ sub_left_inj.mp (Subtype.ext_iff.mp h))
        (fun ⟨d, hd⟩ _ ↦ ⟨d + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [AddMonoidHom.mem_ker] at hd
          have hd' : π d = 0 := hd
          simp [hd']⟩, Subtype.ext (add_sub_cancel_right d a₀)⟩)
    rw [hbij, hker_card]
  let S₁ : Finset (ZMod M) := Finset.univ.filter fun a ↦ π a ≠ 0 ∧ π a ≠ 1
  let S₂ : Finset (ZMod M) := Finset.univ.filter fun a ↦ a = 1
  have hS₂ : S₂ = {1} := by ext a; simp [S₂]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [hS₂, Finset.mem_singleton] at ha₂
    subst ha₂
    exact (Finset.mem_filter.mp ha₁).2.2 (map_one π)
  have hunion : allowedResidueModPrimePow ℓ q = S₁ ∪ S₂ := by
    ext a
    simp only [mem_allowedResidueModPrimePow_iff, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, S₁, S₂, π]
  let R : Finset (ZMod ℓ) := (Finset.univ.erase 0).erase 1
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h01 : (0 : ZMod ℓ) ≠ 1 := zero_ne_one
  have hR_card : R.card = ℓ - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  have hS₁_eq : S₁ = R.biUnion fun r ↦ Finset.univ.filter fun a : ZMod M ↦ π a = r := by
    ext a
    simp only [S₁, R, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
      Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨π a, ⟨h1, h0⟩, rfl⟩,
      fun ⟨r, ⟨hr1, hr0⟩, har⟩ ↦ har ▸ ⟨hr0, hr1⟩⟩
  have hS₁_card : S₁.card = (ℓ - 2) * ℓ ^ m := by
    rw [hS₁_eq, Finset.card_biUnion]
    · simp_rw [hfiber]
      rw [Finset.sum_const, hR_card, smul_eq_mul]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂, Finset.card_singleton]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬p a).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun a ↦ ¬p a) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact (Finset.mem_filter.mp ha₂).2 (Finset.mem_filter.mp ha₁).2
  have hunion : s.filter p ∪ s.filter (fun a ↦ ¬p a) = s := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦ by
      by_cases hp : p a
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨ha, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Lemma 3.12**: for every $q \ge 3$ (in particular every prime power
$q \ge 3$) and every $x \in \mathbb{R}$,
$\#\mathcal{A}_q(x) = \#\mathcal{A}'_q(x) + \#\mathcal{A}'_q(x / 2)$. -/
theorem card_geCountSet_eq_add_half {q : ℕ} (hq3 : 3 ≤ q) (x : ℝ) :
    (geCountSet q x).card = (oddGeCountSet q x).card + (oddGeCountSet q (x / 2)).card := by
  rw [← card_filter_add_card_filter_not (geCountSet q x) Odd, ← oddGeCountSet_def]
  congr 1
  symm
  refine Finset.card_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_
  · intro m hm
    rw [mem_oddGeCountSet_iff] at hm
    rcases hm with ⟨hm1, hmx, hqm, hm_odd⟩
    rw [Finset.mem_filter, mem_geCountSet_iff]
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hS2m : leastPrimaryFactor (2 * m) = leastPrimaryFactor m := by
      rw [leastPrimaryFactor_mul_of_coprime hcop, leastPrimaryFactor_two, min_eq_right le_top]
    have hx2_nonneg : 0 ≤ x / 2 := by
      have hpos : 0 < ⌊x / 2⌋₊ := by omega
      linarith [Nat.floor_pos.mp hpos]
    have hm_le_real : (m : ℝ) ≤ x / 2 := (Nat.le_floor_iff hx2_nonneg).mp hmx
    have h2m_le : 2 * m ≤ ⌊x⌋₊ :=
      (Nat.le_floor_iff (by linarith)).mpr (by push_cast; linarith)
    exact ⟨⟨by omega, h2m_le, hS2m ▸ hqm⟩, Nat.not_odd_iff_even.mpr (even_two_mul m)⟩
  · intro m₁ _ m₂ _ h
    omega
  · intro n hn
    rw [Finset.mem_filter, mem_geCountSet_iff] at hn
    rcases hn with ⟨⟨hn1, hnx, hqn⟩, hn_not_odd⟩
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hn_not_odd
    have hnot4 : ¬(4 ∣ m + m) := ((le_leastPrimaryFactor_iff hq3 hn1).mp hqn).1
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd]
      intro hm_even
      rcases hm_even with ⟨k, rfl⟩
      exact hnot4 ⟨k, by omega⟩
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hSm : leastPrimaryFactor m = leastPrimaryFactor (2 * m) := by
      rw [leastPrimaryFactor_mul_of_coprime hcop, leastPrimaryFactor_two, min_eq_right le_top]
    have hx_nonneg : 0 ≤ x := by
      have hpos : 0 < ⌊x⌋₊ := by omega
      linarith [Nat.floor_pos.mp hpos]
    have h2m_real : ((m + m : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx_nonneg).mp hnx
    have hm_le : m ≤ ⌊x / 2⌋₊ :=
      (Nat.le_floor_iff (by linarith)).mpr (by push_cast at h2m_real; linarith)
    refine ⟨m, mem_oddGeCountSet_iff.mpr ⟨by omega, hm_le, ?_, hm_odd⟩, by omega⟩
    rw [hSm, show 2 * m = m + m by omega]
    exact hqn

/-- **Lemma 2.3**:
$\#\mathcal{A}_3(x) = \#\mathcal{A}'_3(x) + \#\mathcal{A}'_3(x / 2)$. -/
theorem card_geCountSet_three_eq_add_half (x : ℝ) :
    (geCountSet 3 x).card = (oddGeCountSet 3 x).card + (oddGeCountSet 3 (x / 2)).card :=
  card_geCountSet_eq_add_half (le_refl 3) x

end Papers.arxiv_2403_02548

end
