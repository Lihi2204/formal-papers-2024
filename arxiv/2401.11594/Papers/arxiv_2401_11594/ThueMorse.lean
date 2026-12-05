module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Dynamics.SymbolicDynamics.Toeplitz
public import Papers.arxiv_2401_11594.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Thue-Morse Ground State: Configuration, Molecule Sequence, and Block Self-Similarity

This module formalizes the structural results of Section 4
(`main.tex:248–301`, equations (4.1)–(4.2)) of Głodkowski and Miękisz (`arXiv:2401.11594v1`)
under standard Lean axioms:

* the two-sided symmetric Thue-Morse configuration $X_{TM} \in \{0, 1\}^{\mathbb{Z}}$
  (`thueMorseConfig`) and its spin representation (`thueMorseSpin`), with reflection symmetry
  $X_{TM}(-i - 1) = X_{TM}(i)$ (`thueMorseConfig_reflect`) and non-periodicity
  (`not_isPeriodicBiInfinite_thueMorseConfig`),
* the molecule sequence $Y(i) = X(i) X(i + 1)$ (`moleculeConfig`), its exact identification on
  $\mathbb{N}$ with `TauCeti.periodDoubling` (`moleculeConfig_thueMorseConfig_nat`), periodicity at
  every coordinate $i \ne -1$ (`moleculeConfig_thueMorseConfig_periodic_of_ne_neg_one`), and the
  unique reflection defect at $i = -1$ (`not_isToeplitzPoint_moleculeConfig_thueMorseConfig`),
* block self-similarity of $X_{TM}$ at all dyadic scales $2^r$ (`HasThueMorseBlocks`,
  `hasThueMorseBlocks_thueMorseConfig`, `hasThueMorseBlocks_patchExcitation`),
* the four-spin interaction factor (`thueMorseFourSpinFactor`) and exact vanishing for
  configurations built from aligned blocks of length $2^{r+1}$
  (`thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks`,
  `thueMorseFourSpinFactor_thueMorseConfig`),
* exact $A$-molecule excess on aligned dyadic patches of length
  $L = 4^{n_0} \cdot \frac{4^{M+1} - 1}{3}$ (`tmPatchLength`, `tmSourceStart`,
  `thueMorseMoleculeDiff`, `sub_two_le_thueMorseMoleculeDiff`).

The four-spin energy bounds (4.3)–(4.5) and instability proof (Theorem 4.1) are completed in
`Papers.arxiv_2401_11594.ThueMorseInstability`.

## Main declarations

* `Papers.arxiv_2401_11594.thueMorseConfig`
* `Papers.arxiv_2401_11594.thueMorseSpin`
* `Papers.arxiv_2401_11594.thueMorseConfig_reflect`
* `Papers.arxiv_2401_11594.not_isPeriodicBiInfinite_thueMorseConfig`
* `Papers.arxiv_2401_11594.moleculeConfig`
* `Papers.arxiv_2401_11594.moleculeConfig_thueMorseConfig_nat`
* `Papers.arxiv_2401_11594.moleculeConfig_thueMorseConfig_periodic_of_ne_neg_one`
* `Papers.arxiv_2401_11594.not_isToeplitzPoint_moleculeConfig_thueMorseConfig`
* `Papers.arxiv_2401_11594.HasThueMorseBlocks`
* `Papers.arxiv_2401_11594.hasThueMorseBlocks_thueMorseConfig`
* `Papers.arxiv_2401_11594.hasThueMorseBlocks_patchExcitation`
* `Papers.arxiv_2401_11594.thueMorseFourSpinFactor`
* `Papers.arxiv_2401_11594.thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks`
* `Papers.arxiv_2401_11594.tmPatchLength`
* `Papers.arxiv_2401_11594.tmSourceStart`
* `Papers.arxiv_2401_11594.periodDoubling_aligned_excess`
* `Papers.arxiv_2401_11594.thueMorseMoleculeDiff`
* `Papers.arxiv_2401_11594.sub_two_le_thueMorseMoleculeDiff`

## Source correspondence

* `main.tex`, Section 4, lines 248–301 and equations (4.1)–(4.2).
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology InfiniteWord SymbolicDynamics.FullShift

/-! ### 1. Two-Sided Symmetric Thue-Morse Configuration -/

/-- The two-sided symmetric Thue-Morse Boolean configuration $X_{TM} : \mathbb{Z} \to \{0, 1\}$,
starting with `1, 0, 0, 1, 0, 1, 1, 0, ...` on $\mathbb{N}$ and extended to negative sites by
reflection $X_{TM}(i) = X_{TM}(-i - 1)$. -/
def thueMorseConfig (i : ℤ) : Bool :=
  if 0 ≤ i then !TauCeti.thueMorse i.toNat else !TauCeti.thueMorse (-i - 1).toNat

theorem thueMorseConfig_def (i : ℤ) :
    thueMorseConfig i =
      if 0 ≤ i then !TauCeti.thueMorse i.toNat else !TauCeti.thueMorse (-i - 1).toNat := by
  rfl

@[simp]
theorem thueMorseConfig_nat (n : ℕ) :
    thueMorseConfig (n : ℤ) = !TauCeti.thueMorse n := by
  rw [thueMorseConfig_def]
  simp

theorem thueMorseConfig_neg_succ (n : ℕ) :
    thueMorseConfig (-(n : ℤ) - 1) = !TauCeti.thueMorse n := by
  rw [thueMorseConfig_def]
  have hlt : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
  rw [ite_eq_right hlt]
  have heq : -(-(n : ℤ) - 1) - 1 = (n : ℤ) := by omega
  rw [heq, Int.toNat_natCast]

/-- Reflection symmetry of the two-sided Thue-Morse configuration: $X_{TM}(-i - 1) = X_{TM}(i)$. -/
theorem thueMorseConfig_reflect (i : ℤ) :
    thueMorseConfig (-i - 1) = thueMorseConfig i := by
  rw [thueMorseConfig_def, thueMorseConfig_def]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · have heq : -(-i - 1) - 1 = i := by omega
    rw [heq]
  · omega

/-- The spin representation $\sigma_i(X_{TM}) \in \{-1, +1\}$ of the two-sided Thue-Morse
configuration. -/
def thueMorseSpin (i : ℤ) : ℤ :=
  boolToSpin (thueMorseConfig i)

theorem thueMorseSpin_def (i : ℤ) :
    thueMorseSpin i = boolToSpin (thueMorseConfig i) := by
  rfl

@[simp]
theorem thueMorseSpin_nat (n : ℕ) :
    thueMorseSpin (n : ℤ) = TauCeti.thueMorseSign n := by
  rw [thueMorseSpin_def, thueMorseConfig_nat, TauCeti.thueMorseSign_def]
  cases TauCeti.thueMorse n <;> simp [boolToSpin_def]

theorem thueMorseSpin_reflect (i : ℤ) :
    thueMorseSpin (-i - 1) = thueMorseSpin i := by
  rw [thueMorseSpin_def, thueMorseSpin_def, thueMorseConfig_reflect]

/-- The two-sided Thue-Morse configuration is not periodic. -/
theorem not_isPeriodicBiInfinite_thueMorseConfig :
    ¬ IsPeriodicBiInfinite thueMorseConfig := by
  rw [isPeriodicBiInfinite_iff]
  rintro ⟨p, hp, hper⟩
  apply TauCeti.not_eventually_periodic_thueMorse
  refine ⟨0, p, hp, fun n _ ↦ ?_⟩
  have h := hper (n : ℤ)
  rw [← Nat.cast_add, thueMorseConfig_nat, thueMorseConfig_nat] at h
  simpa using congrArg Bool.not h

/-! ### 2. Molecule Sequence and Period-Doubling Equivalence -/

/-- The molecule configuration associated with a bi-infinite Boolean configuration `X`: site `i`
carries an $A$-molecule (`true`) when `X i = X (i + 1)` (`11` or `00`) and a $B$-molecule
(`false`) when `X i ≠ X (i + 1)` (`10` or `01`). -/
def moleculeConfig (X : ℤ → Bool) (i : ℤ) : Bool :=
  (X i == X (i + 1))

theorem moleculeConfig_def (X : ℤ → Bool) (i : ℤ) :
    moleculeConfig X i = (X i == X (i + 1)) := by
  rfl

@[simp]
theorem moleculeConfig_eq_true_iff (X : ℤ → Bool) (i : ℤ) :
    moleculeConfig X i = true ↔ X i = X (i + 1) := by
  rw [moleculeConfig_def, beq_iff_eq]

/-- Product of adjacent Ising spins equals the spin of the corresponding molecule indicator. -/
theorem boolToSpin_mul_next (X : ℤ → Bool) (i : ℤ) :
    boolToSpin (X i) * boolToSpin (X (i + 1)) = boolToSpin (moleculeConfig X i) := by
  rw [moleculeConfig_def]
  cases X i <;> cases X (i + 1) <;> simp [boolToSpin_def]

/-- On nonnegative indices, the molecule sequence of `thueMorseConfig` coincides with the
period-doubling sequence `TauCeti.periodDoubling`. -/
@[simp]
theorem moleculeConfig_thueMorseConfig_nat (n : ℕ) :
    moleculeConfig thueMorseConfig (n : ℤ) = TauCeti.periodDoubling n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [moleculeConfig_def, ← Nat.cast_one, ← Nat.cast_add,
        thueMorseConfig_nat, thueMorseConfig_nat,
        TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one,
        TauCeti.periodDoubling_two_mul]
      cases TauCeti.thueMorse k <;> rfl
    · have hk : k < 2 * k + 1 := by omega
      have ihk := ih k hk
      have hadd1 : ((2 * k + 1 : ℕ) : ℤ) + 1 = ((2 * (k + 1) : ℕ) : ℤ) := by push_cast; ring
      have hadd2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [moleculeConfig_def, hadd2, thueMorseConfig_nat, thueMorseConfig_nat] at ihk
      rw [moleculeConfig_def, hadd1, thueMorseConfig_nat, thueMorseConfig_nat,
        TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul,
        TauCeti.periodDoubling_two_mul_add_one, ← ihk]
      cases TauCeti.thueMorse k <;> cases TauCeti.thueMorse (k + 1) <;> rfl

/-- Reflection symmetry of the Thue-Morse molecule sequence around the half-integer `-1`. -/
theorem moleculeConfig_thueMorseConfig_reflect (i : ℤ) :
    moleculeConfig thueMorseConfig (-i - 2) = moleculeConfig thueMorseConfig i := by
  rw [moleculeConfig_def, moleculeConfig_def]
  have h1 : -i - 2 = -(i + 1) - 1 := by omega
  have h2 : -i - 2 + 1 = -i - 1 := by omega
  rw [h2, h1, thueMorseConfig_reflect, thueMorseConfig_reflect]
  cases thueMorseConfig i <;> cases thueMorseConfig (i + 1) <;> rfl

@[simp]
theorem moleculeConfig_thueMorseConfig_neg_one :
    moleculeConfig thueMorseConfig (-1) = true := by
  rw [moleculeConfig_def]
  have h1 : (-1 : ℤ) + 1 = 0 := by omega
  have h2 : thueMorseConfig (-1) = thueMorseConfig 0 := by
    simpa using thueMorseConfig_reflect 0
  rw [h1, h2]
  simp

private theorem moleculeConfig_thueMorseConfig_of_ne_neg_one {i : ℤ} (hi : i ≠ -1) :
    moleculeConfig thueMorseConfig i = decide (padicValNat 2 (i + 1).natAbs % 2 = 1) := by
  by_cases h0 : 0 ≤ i
  · lift i to ℕ using h0
    rw [moleculeConfig_thueMorseConfig_nat, TauCeti.periodDoubling_def]
    have hnat : ((i : ℤ) + 1).natAbs = i + 1 := by omega
    rw [hnat]
  · have hlt : i + 1 < 0 := by omega
    set n : ℕ := (-i - 2).toNat
    have hi_eq : i = -(n : ℤ) - 2 := by omega
    rw [hi_eq, moleculeConfig_thueMorseConfig_reflect,
      moleculeConfig_thueMorseConfig_nat, TauCeti.periodDoubling_def]
    have hnat : (-(n : ℤ) - 2 + 1).natAbs = n + 1 := by omega
    rw [hnat]

private theorem padicValNat_two_eq_of_dvd_and_not_dvd {m v : ℕ} (hm : m ≠ 0)
    (hdvd : 2 ^ v ∣ m) (hndvd : ¬ 2 ^ (v + 1) ∣ m) :
    padicValNat 2 m = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]
  have hle : v ≤ multiplicity 2 m := (multiplicity_dvd_iff_le hm).mp hdvd
  have hlt : multiplicity 2 m < v + 1 := by
    by_contra hge
    exact hndvd ((multiplicity_dvd_iff_le hm).mpr (by omega))
  omega

/-- Every site `i ≠ -1` of the Thue-Morse molecule sequence is periodic with period
$2^{v_2(\lvert i + 1\rvert) + 1}$. -/
theorem moleculeConfig_thueMorseConfig_periodic_of_ne_neg_one {i : ℤ} (hi : i ≠ -1) (m : ℤ) :
    moleculeConfig thueMorseConfig (i + m * (2 ^ (padicValNat 2 (i + 1).natAbs + 1) : ℤ)) =
      moleculeConfig thueMorseConfig i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v : ℕ := padicValNat 2 (i + 1).natAbs
  have hv_mult : v = multiplicity 2 (i + 1).natAbs := Nat.padicValNat_def
  have hne0 : (i + 1).natAbs ≠ 0 := by omega
  have hdvd_nat : 2 ^ v ∣ (i + 1).natAbs := (multiplicity_dvd_iff_le hne0).mpr hv_mult.le
  have hndvd_nat : ¬ 2 ^ (v + 1) ∣ (i + 1).natAbs := by
    intro h
    have := (multiplicity_dvd_iff_le hne0).mp h
    omega
  have hdvd_int : (2 ^ v : ℤ) ∣ (i + 1) := by
    exact_mod_cast Int.natCast_dvd.mpr hdvd_nat
  have hndvd_int : ¬ (2 ^ (v + 1) : ℤ) ∣ (i + 1) := by
    intro h
    exact hndvd_nat (Int.natCast_dvd.mp (by exact_mod_cast h))
  set j : ℤ := i + m * (2 ^ (v + 1) : ℤ)
  have hj1_eq : j + 1 = (i + 1) + m * (2 ^ (v + 1) : ℤ) := by ring
  have hj_ne : j ≠ -1 := by
    intro hjeq
    have h0 : (i + 1) + m * (2 ^ (v + 1) : ℤ) = 0 := by omega
    have hdiv : (2 ^ (v + 1) : ℤ) ∣ (i + 1) :=
      ⟨-m, by linarith⟩
    exact hndvd_int hdiv
  have hj_abs_ne : (j + 1).natAbs ≠ 0 := by omega
  have hj_dvd : (2 ^ v : ℤ) ∣ (j + 1) := by
    rw [hj1_eq]
    refine dvd_add hdvd_int ?_
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (Nat.le_succ v)) m
  have hj_ndvd : ¬ (2 ^ (v + 1) : ℤ) ∣ (j + 1) := by
    intro h
    rw [hj1_eq] at h
    exact hndvd_int ((dvd_add_left (dvd_mul_left _ m)).mp h)
  have hj_val : padicValNat 2 (j + 1).natAbs = v :=
    padicValNat_two_eq_of_dvd_and_not_dvd hj_abs_ne
      (Int.natCast_dvd.mp (by exact_mod_cast hj_dvd))
      (fun h ↦ hj_ndvd (by exact_mod_cast Int.natCast_dvd.mpr h))
  rw [moleculeConfig_thueMorseConfig_of_ne_neg_one hj_ne,
    moleculeConfig_thueMorseConfig_of_ne_neg_one hi, hj_val]

/-- Because of the reflection symmetry $X_{TM}(-i - 1) = X_{TM}(i)$, the coordinate `i = -1` is a
non-periodic defect of `moleculeConfig thueMorseConfig`, so this specific reflected point is not
itself a Toeplitz point (even though every site `i ≠ -1` is periodic). -/
theorem not_isToeplitzPoint_moleculeConfig_thueMorseConfig :
    ¬ IsToeplitzPoint (moleculeConfig thueMorseConfig) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isToeplitzPoint_iff]
  intro h
  rcases h (-1) with ⟨p, hp, hper⟩
  have h1 := hper 1
  have h2 := hper 2
  have hp_ne : (-1 : ℤ) + 1 * (p : ℤ) ≠ -1 := by omega
  have h2p_ne : (-1 : ℤ) + 2 * (p : ℤ) ≠ -1 := by omega
  rw [moleculeConfig_thueMorseConfig_of_ne_neg_one hp_ne,
    moleculeConfig_thueMorseConfig_neg_one] at h1
  rw [moleculeConfig_thueMorseConfig_of_ne_neg_one h2p_ne,
    moleculeConfig_thueMorseConfig_neg_one] at h2
  have ha1 : ((-1 : ℤ) + 1 * (p : ℤ) + 1).natAbs = p := by omega
  have ha2 : ((-1 : ℤ) + 2 * (p : ℤ) + 1).natAbs = 2 * p := by omega
  have hmult2 : multiplicity 2 2 = 1 := by
    have h2 : padicValNat 2 2 = 1 :=
      padicValNat_two_eq_of_dvd_and_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rwa [Nat.padicValNat_def] at h2
  rw [ha1, Nat.padicValNat_def] at h1
  rw [ha2, Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) hp.ne', hmult2] at h2
  have hm1 : multiplicity 2 p % 2 = 1 := of_decide_eq_true h1
  have hm2 : (1 + multiplicity 2 p) % 2 = 1 := of_decide_eq_true h2
  omega

/-! ### 3. Block Self-Similarity and the Four-Spin Hamiltonian -/

private theorem thueMorse_mul_two_pow_add (r k j : ℕ) (hj : j < 2 ^ r) :
    TauCeti.thueMorse (k * 2 ^ r + j) = xor (TauCeti.thueMorse k) (TauCeti.thueMorse j) := by
  induction r generalizing k j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [TauCeti.thueMorse_zero]
  | succ r ih =>
    set q : ℕ := j / 2
    have hq : q < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj_eq : j = 2 * q := by omega
      have harg : k * 2 ^ (r + 1) + j = 2 * (k * 2 ^ r + q) := by
        calc
          k * 2 ^ (r + 1) + j = k * (2 * 2 ^ r) + 2 * q := by rw [pow_succ', hj_eq]
          _ = 2 * (k * 2 ^ r + q) := by ring
      rw [harg, TauCeti.thueMorse_two_mul, ih k q hq, hj_eq, TauCeti.thueMorse_two_mul]
    · have hj_eq : j = 2 * q + 1 := by omega
      have harg : k * 2 ^ (r + 1) + j = 2 * (k * 2 ^ r + q) + 1 := by
        calc
          k * 2 ^ (r + 1) + j = k * (2 * 2 ^ r) + (2 * q + 1) := by rw [pow_succ', hj_eq]
          _ = 2 * (k * 2 ^ r + q) + 1 := by ring
      rw [harg, TauCeti.thueMorse_two_mul_add_one, ih k q hq,
        hj_eq, TauCeti.thueMorse_two_mul_add_one]
      cases TauCeti.thueMorse k <;> cases TauCeti.thueMorse q <;> simp

private theorem thueMorse_two_pow_sub_one_sub (r j : ℕ) (hj : j < 2 ^ r) :
    TauCeti.thueMorse (2 ^ r - 1 - j) = xor (decide (r % 2 = 1)) (TauCeti.thueMorse j) := by
  induction r generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [TauCeti.thueMorse_zero]
  | succ r ih =>
    set q : ℕ := j / 2
    have hq : q < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj_eq : j = 2 * q := by omega
      have harg : 2 ^ (r + 1) - 1 - j = 2 * (2 ^ r - 1 - q) + 1 := by
        rw [pow_succ']
        omega
      rw [harg, TauCeti.thueMorse_two_mul_add_one, ih q hq,
        hj_eq, TauCeti.thueMorse_two_mul]
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · have hr1 : (r + 1) % 2 = 1 := by omega
        rw [hr, hr1]
        cases TauCeti.thueMorse q <;> simp
      · have hr1 : (r + 1) % 2 = 0 := by omega
        rw [hr, hr1]
        cases TauCeti.thueMorse q <;> simp
    · have hj_eq : j = 2 * q + 1 := by omega
      have harg : 2 ^ (r + 1) - 1 - j = 2 * (2 ^ r - 1 - q) := by
        rw [pow_succ']
        omega
      rw [harg, TauCeti.thueMorse_two_mul, ih q hq,
        hj_eq, TauCeti.thueMorse_two_mul_add_one]
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr
      · have hr1 : (r + 1) % 2 = 1 := by omega
        rw [hr, hr1]
        cases TauCeti.thueMorse q <;> simp
      · have hr1 : (r + 1) % 2 = 0 := by omega
        rw [hr, hr1]
        cases TauCeti.thueMorse q <;> simp

/-- A bi-infinite configuration `Y : ℤ → Bool` has aligned Thue-Morse blocks of scale `r` (length
$2^r$) if every block $[k \cdot 2^r, (k + 1) \cdot 2^r)$ is either $S^r(1)$ or $S^r(0)$. -/
def HasThueMorseBlocks (r : ℕ) (Y : ℤ → Bool) : Prop :=
  ∀ (k : ℤ) (j : ℕ), j < 2 ^ r →
    Y (k * (2 ^ r : ℤ) + (j : ℤ)) = xor (Y (k * (2 ^ r : ℤ))) (TauCeti.thueMorse j)

theorem hasThueMorseBlocks_def (r : ℕ) (Y : ℤ → Bool) :
    HasThueMorseBlocks r Y =
      (∀ (k : ℤ) (j : ℕ), j < 2 ^ r →
        Y (k * (2 ^ r : ℤ) + (j : ℤ)) = xor (Y (k * (2 ^ r : ℤ))) (TauCeti.thueMorse j)) := by
  rfl

@[simp]
theorem hasThueMorseBlocks_iff {r : ℕ} {Y : ℤ → Bool} :
    HasThueMorseBlocks r Y ↔
      ∀ (k : ℤ) (j : ℕ), j < 2 ^ r →
        Y (k * (2 ^ r : ℤ) + (j : ℤ)) = xor (Y (k * (2 ^ r : ℤ))) (TauCeti.thueMorse j) := by
  rfl

/-- The two-sided Thue-Morse configuration has aligned Thue-Morse blocks at every scale `r`. -/
theorem hasThueMorseBlocks_thueMorseConfig (r : ℕ) :
    HasThueMorseBlocks r thueMorseConfig := by
  rw [hasThueMorseBlocks_iff]
  intro k j hj
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have harg1 : (k : ℤ) * (2 ^ r : ℤ) + (j : ℤ) = ((k * 2 ^ r + j : ℕ) : ℤ) := by push_cast; ring
    have harg0 : (k : ℤ) * (2 ^ r : ℤ) = ((k * 2 ^ r : ℕ) : ℤ) := by push_cast; ring
    rw [harg1, harg0, thueMorseConfig_nat, thueMorseConfig_nat,
      thueMorse_mul_two_pow_add r k j hj, mul_comm k (2 ^ r), TauCeti.thueMorse_two_pow_mul]
    cases TauCeti.thueMorse k <;> cases TauCeti.thueMorse j <;> rfl
  · set m : ℕ := (-k - 1).toNat
    have hk_eq : k = -((m : ℤ) + 1) := by omega
    have hpow_pos : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
    have harg1 : k * (2 ^ r : ℤ) + (j : ℤ) =
        -((m * 2 ^ r + (2 ^ r - 1 - j) : ℕ) : ℤ) - 1 := by
      rw [hk_eq]
      have hj_le : j ≤ 2 ^ r - 1 := by omega
      push_cast [hj_le, hpow_pos]
      ring
    have harg0 : k * (2 ^ r : ℤ) = -((m * 2 ^ r + (2 ^ r - 1) : ℕ) : ℤ) - 1 := by
      rw [hk_eq]
      push_cast [hpow_pos]
      ring
    have hsub_lt : 2 ^ r - 1 - j < 2 ^ r := by omega
    have hsub0_lt : 2 ^ r - 1 < 2 ^ r := by omega
    rw [harg1, harg0, thueMorseConfig_neg_succ, thueMorseConfig_neg_succ,
      thueMorse_mul_two_pow_add r m (2 ^ r - 1 - j) hsub_lt,
      thueMorse_mul_two_pow_add r m (2 ^ r - 1) hsub0_lt,
      thueMorse_two_pow_sub_one_sub r j hj]
    have h0 := thueMorse_two_pow_sub_one_sub r 0 (by omega)
    rw [Nat.sub_zero, TauCeti.thueMorse_zero] at h0
    rw [h0]
    cases TauCeti.thueMorse m <;> cases decide (r % 2 = 1) <;> cases TauCeti.thueMorse j <;> rfl

/-- Aligned Thue-Morse blocks at scale `r₂` induce aligned Thue-Morse blocks at any smaller scale
`r₁ ≤ r₂`. -/
theorem HasThueMorseBlocks.of_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {Y : ℤ → Bool}
    (hY : HasThueMorseBlocks r₂ Y) : HasThueMorseBlocks r₁ Y := by
  rw [hasThueMorseBlocks_iff] at hY ⊢
  intro k j hj
  set d : ℕ := r₂ - r₁
  have hr₂ : r₂ = r₁ + d := by omega
  have h2d_pos : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
  set q : ℤ := k / (2 ^ d : ℤ)
  set t : ℕ := (k % (2 ^ d : ℤ)).toNat
  have hmod_nonneg : 0 ≤ k % (2 ^ d : ℤ) := Int.emod_nonneg k h2d_pos.ne'
  have ht_lt : t < 2 ^ d := by
    have hmod_lt : k % (2 ^ d : ℤ) < ((2 ^ d : ℕ) : ℤ) := by
      simpa using Int.emod_lt_of_pos k h2d_pos
    exact (Int.toNat_lt hmod_nonneg).mpr hmod_lt
  have hk_eq : k = q * (2 ^ d : ℤ) + (t : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod k (2 ^ d : ℤ)
    have ht_cast : (t : ℤ) = k % (2 ^ d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [ht_cast]
    dsimp [q]
    linarith
  have hpow_mul : (2 ^ d : ℤ) * (2 ^ r₁ : ℤ) = (2 ^ r₂ : ℤ) := by
    rw [hr₂, pow_add, mul_comm]
  have harg : k * (2 ^ r₁ : ℤ) + (j : ℤ) =
      q * (2 ^ r₂ : ℤ) + ((t * 2 ^ r₁ + j : ℕ) : ℤ) := by
    rw [hk_eq, add_mul, mul_assoc, hpow_mul]
    push_cast
    ring
  have harg0 : k * (2 ^ r₁ : ℤ) = q * (2 ^ r₂ : ℤ) + ((t * 2 ^ r₁ : ℕ) : ℤ) := by
    rw [hk_eq, add_mul, mul_assoc, hpow_mul]
    push_cast
    ring
  have htj_lt : t * 2 ^ r₁ + j < 2 ^ r₂ := by
    have h1 : (t + 1) * 2 ^ r₁ ≤ 2 ^ d * 2 ^ r₁ :=
      Nat.mul_le_mul_right (2 ^ r₁) (by omega)
    have h2 : 2 ^ d * 2 ^ r₁ = 2 ^ r₂ := by rw [hr₂, pow_add, mul_comm]
    calc
      t * 2 ^ r₁ + j < t * 2 ^ r₁ + 2 ^ r₁ := Nat.add_lt_add_left hj _
      _ = (t + 1) * 2 ^ r₁ := by ring
      _ ≤ 2 ^ d * 2 ^ r₁ := h1
      _ = 2 ^ r₂ := h2
  have ht0_lt : t * 2 ^ r₁ < 2 ^ r₂ := by omega
  rw [harg, harg0, hY q (t * 2 ^ r₁ + j) htj_lt, hY q (t * 2 ^ r₁) ht0_lt,
    thueMorse_mul_two_pow_add r₁ t j hj, mul_comm t (2 ^ r₁), TauCeti.thueMorse_two_pow_mul]
  cases Y (q * (2 ^ r₂ : ℤ)) <;> cases TauCeti.thueMorse t <;> cases TauCeti.thueMorse j <;> rfl

/-- Patching a `2 ^ s`-aligned segment from a configuration with scale-`s` Thue-Morse blocks into
another `2 ^ s`-aligned position preserves `HasThueMorseBlocks s`. -/
theorem hasThueMorseBlocks_patchExcitation {s : ℕ} {X : ℤ → Bool} (hX : HasThueMorseBlocks s X)
    {a w : ℤ} {L : ℕ} (ha : (2 ^ s : ℤ) ∣ a) (hw : (2 ^ s : ℤ) ∣ w) (hL : 2 ^ s ∣ L) :
    HasThueMorseBlocks s (patchExcitation X a w L) := by
  rw [hasThueMorseBlocks_iff] at hX ⊢
  rcases ha with ⟨a', rfl⟩
  rcases hw with ⟨w', rfl⟩
  rcases hL with ⟨L', rfl⟩
  intro k j hj
  have hpow_pos : (0 : ℤ) < (2 ^ s : ℤ) := by positivity
  have hj_lt : (j : ℤ) < (2 ^ s : ℤ) := by exact_mod_cast hj
  have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  by_cases hk : a' ≤ k ∧ k < a' + (L' : ℤ)
  · have hmem1 : (2 ^ s : ℤ) * a' ≤ k * (2 ^ s : ℤ) + (j : ℤ) ∧
        k * (2 ^ s : ℤ) + (j : ℤ) < (2 ^ s : ℤ) * a' + ((2 ^ s * L' : ℕ) : ℤ) := by
      push_cast
      constructor <;> nlinarith
    have hmem0 : (2 ^ s : ℤ) * a' ≤ k * (2 ^ s : ℤ) ∧
        k * (2 ^ s : ℤ) < (2 ^ s : ℤ) * a' + ((2 ^ s * L' : ℕ) : ℤ) := by
      push_cast
      constructor <;> nlinarith
    rw [patchExcitation_of_mem X _ _ _ hmem1.1 hmem1.2,
      patchExcitation_of_mem X _ _ _ hmem0.1 hmem0.2]
    have heq1 : (2 ^ s : ℤ) * w' + (k * (2 ^ s : ℤ) + (j : ℤ) - (2 ^ s : ℤ) * a') =
        (w' + k - a') * (2 ^ s : ℤ) + (j : ℤ) := by ring
    have heq0 : (2 ^ s : ℤ) * w' + (k * (2 ^ s : ℤ) - (2 ^ s : ℤ) * a') =
        (w' + k - a') * (2 ^ s : ℤ) := by ring
    rw [heq1, heq0]
    exact hX (w' + k - a') j hj
  · have hnmem1 : ¬ ((2 ^ s : ℤ) * a' ≤ k * (2 ^ s : ℤ) + (j : ℤ) ∧
        k * (2 ^ s : ℤ) + (j : ℤ) < (2 ^ s : ℤ) * a' + ((2 ^ s * L' : ℕ) : ℤ)) := by
      push_cast
      intro ⟨h1, h2⟩
      apply hk
      constructor <;> nlinarith
    have hnmem0 : ¬ ((2 ^ s : ℤ) * a' ≤ k * (2 ^ s : ℤ) ∧
        k * (2 ^ s : ℤ) < (2 ^ s : ℤ) * a' + ((2 ^ s * L' : ℕ) : ℤ)) := by
      push_cast
      intro ⟨h1, h2⟩
      apply hk
      constructor <;> nlinarith
    rw [patchExcitation_of_not_mem X _ _ _ hnmem1,
      patchExcitation_of_not_mem X _ _ _ hnmem0]
    exact hX k j hj

/-- The four-spin interaction factor
$(\sigma_i + \sigma_{i + 2^r})^2 (\sigma_{i + (2p + 1)2^r} + \sigma_{i + (2p + 2)2^r})^2$
at site `i` for scale `r` and separation index `p`. -/
def thueMorseFourSpinFactor (Y : ℤ → Bool) (r p : ℕ) (i : ℤ) : ℤ :=
  (boolToSpin (Y i) + boolToSpin (Y (i + (2 ^ r : ℤ)))) ^ 2 *
    (boolToSpin (Y (i + ((2 * p + 1) * 2 ^ r : ℤ))) +
      boolToSpin (Y (i + ((2 * p + 2) * 2 ^ r : ℤ)))) ^ 2

theorem thueMorseFourSpinFactor_def (Y : ℤ → Bool) (r p : ℕ) (i : ℤ) :
    thueMorseFourSpinFactor Y r p i =
      (boolToSpin (Y i) + boolToSpin (Y (i + (2 ^ r : ℤ)))) ^ 2 *
        (boolToSpin (Y (i + ((2 * p + 1) * 2 ^ r : ℤ))) +
          boolToSpin (Y (i + ((2 * p + 2) * 2 ^ r : ℤ)))) ^ 2 := by
  rfl

theorem thueMorseFourSpinFactor_nonneg (Y : ℤ → Bool) (r p : ℕ) (i : ℤ) :
    0 ≤ thueMorseFourSpinFactor Y r p i := by
  rw [thueMorseFourSpinFactor_def]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem boolToSpin_add_sq_le_four (a b : Bool) :
    (boolToSpin a + boolToSpin b) ^ 2 ≤ 4 := by
  cases a <;> cases b <;> norm_num

theorem thueMorseFourSpinFactor_le (Y : ℤ → Bool) (r p : ℕ) (i : ℤ) :
    thueMorseFourSpinFactor Y r p i ≤ 16 := by
  rw [thueMorseFourSpinFactor_def]
  have h1 := boolToSpin_add_sq_le_four (Y i) (Y (i + (2 ^ r : ℤ)))
  have h2 := boolToSpin_add_sq_le_four (Y (i + ((2 * p + 1) * 2 ^ r : ℤ)))
    (Y (i + ((2 * p + 2) * 2 ^ r : ℤ)))
  have h1_nn : 0 ≤ (boolToSpin (Y i) + boolToSpin (Y (i + (2 ^ r : ℤ)))) ^ 2 := sq_nonneg _
  have h2_nn : 0 ≤ (boolToSpin (Y (i + ((2 * p + 1) * 2 ^ r : ℤ))) +
      boolToSpin (Y (i + ((2 * p + 2) * 2 ^ r : ℤ)))) ^ 2 := sq_nonneg _
  nlinarith

/-- Key vanishing property: if `Y` consists of aligned Thue-Morse blocks of length $2^{r+1}$,
then the four-spin interaction factor at scale `r` vanishes identically for all `p` and `i`. -/
theorem thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks {Y : ℤ → Bool} {r : ℕ}
    (hY : HasThueMorseBlocks (r + 1) Y) (p : ℕ) (i : ℤ) :
    thueMorseFourSpinFactor Y r p i = 0 := by
  rw [hasThueMorseBlocks_iff] at hY
  rw [thueMorseFourSpinFactor_def]
  have h2r_pos : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
  set k : ℤ := i / (2 ^ r : ℤ)
  set j : ℕ := (i % (2 ^ r : ℤ)).toNat
  have hnn : 0 ≤ i % (2 ^ r : ℤ) := Int.emod_nonneg i h2r_pos.ne'
  have hj_lt : j < 2 ^ r := by
    have hlt : i % (2 ^ r : ℤ) < ((2 ^ r : ℕ) : ℤ) := by
      simpa using Int.emod_lt_of_pos i h2r_pos
    exact (Int.toNat_lt hnn).mpr hlt
  have hi_eq : i = k * (2 ^ r : ℤ) + (j : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod i (2 ^ r : ℤ)
    have hj_cast : (j : ℤ) = i % (2 ^ r : ℤ) := Int.toNat_of_nonneg hnn
    rw [hj_cast]
    dsimp [k]
    linarith
  have hj_lt_succ : j < 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  have h2rj_lt_succ : 2 ^ r + j < 2 ^ (r + 1) := by
    have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  have hkm : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
  rcases hkm with hkeven | hkodd
  · set m : ℤ := k / 2
    have hk_eq : k = 2 * m := by omega
    have h1 : i = m * (2 ^ (r + 1) : ℤ) + (j : ℤ) := by
      rw [hi_eq, hk_eq, pow_succ']
      ring
    have h2 : i + (2 ^ r : ℤ) = m * (2 ^ (r + 1) : ℤ) + ((2 ^ r + j : ℕ) : ℤ) := by
      rw [h1]
      push_cast
      ring
    have hopp : Y (i + (2 ^ r : ℤ)) = !Y i := by
      rw [h2, h1, hY m j hj_lt_succ, hY m (2 ^ r + j) h2rj_lt_succ,
        TauCeti.thueMorse_two_pow_add hj_lt]
      cases Y (m * (2 ^ (r + 1) : ℤ)) <;> cases TauCeti.thueMorse j <;> rfl
    rw [hopp, boolToSpin_not]
    ring
  · set m : ℤ := k / 2
    have hk_eq : k = 2 * m + 1 := by omega
    have h1 : i + ((2 * p + 1) * 2 ^ r : ℤ) =
        (m + (p : ℤ) + 1) * (2 ^ (r + 1) : ℤ) + (j : ℤ) := by
      rw [hi_eq, hk_eq, pow_succ']
      ring
    have h2 : i + ((2 * p + 2) * 2 ^ r : ℤ) =
        (m + (p : ℤ) + 1) * (2 ^ (r + 1) : ℤ) + ((2 ^ r + j : ℕ) : ℤ) := by
      rw [hi_eq, hk_eq, pow_succ']
      push_cast
      ring
    have hopp : Y (i + ((2 * p + 2) * 2 ^ r : ℤ)) = !Y (i + ((2 * p + 1) * 2 ^ r : ℤ)) := by
      rw [h1, h2, hY (m + (p : ℤ) + 1) j hj_lt_succ,
        hY (m + (p : ℤ) + 1) (2 ^ r + j) h2rj_lt_succ,
        TauCeti.thueMorse_two_pow_add hj_lt]
      cases Y ((m + (p : ℤ) + 1) * (2 ^ (r + 1) : ℤ)) <;> cases TauCeti.thueMorse j <;> rfl
    rw [hopp, boolToSpin_not]
    ring

/-- Every four-spin interaction term vanishes identically on the Thue-Morse configuration
`thueMorseConfig`, confirming that it is a zero-energy ground state of the four-spin
Hamiltonian. -/
@[simp]
theorem thueMorseFourSpinFactor_thueMorseConfig (r p : ℕ) (i : ℤ) :
    thueMorseFourSpinFactor thueMorseConfig r p i = 0 :=
  thueMorseFourSpinFactor_eq_zero_of_hasThueMorseBlocks
    (hasThueMorseBlocks_thueMorseConfig (r + 1)) p i

/-! ### 4. Logarithmic $A$-Molecule Fluctuations on Aligned Dyadic Patches -/

private def geom4 (k : ℕ) : ℕ :=
  (4 ^ k - 1) / 3

private theorem three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    refine ⟨4 * q + 1, ?_⟩
    rw [pow_succ']
    omega

private theorem three_mul_geom4 (k : ℕ) : 3 * geom4 k = 4 ^ k - 1 :=
  Nat.mul_div_cancel' (three_dvd_four_pow_sub_one k)

private theorem geom4_zero : geom4 0 = 0 := by
  rfl

private theorem geom4_succ (k : ℕ) : geom4 (k + 1) = 4 * geom4 k + 1 := by
  have h1 := three_mul_geom4 k
  have h2 := three_mul_geom4 (k + 1)
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  rw [pow_succ'] at h2
  omega

private theorem geom4_succ_pos (k : ℕ) : 1 ≤ geom4 (k + 1) := by
  rw [geom4_succ]
  omega

private theorem geom4_le_four_pow (k : ℕ) : geom4 k ≤ 4 ^ k := by
  have h := three_mul_geom4 k
  have hle : 4 ^ k - 1 ≤ 4 ^ k := Nat.sub_le _ _
  omega

/-- Length $L(n_0, M) = 4^{n_0} \cdot \frac{4^{M+1} - 1}{3}$ of the aligned Thue-Morse patch. -/
def tmPatchLength (n₀ M : ℕ) : ℕ :=
  4 ^ n₀ * ((4 ^ (M + 1) - 1) / 3)

theorem tmPatchLength_def (n₀ M : ℕ) :
    tmPatchLength n₀ M = 4 ^ n₀ * ((4 ^ (M + 1) - 1) / 3) := by
  rfl

theorem tmPatchLength_pos (n₀ M : ℕ) : 1 ≤ tmPatchLength n₀ M := by
  rw [tmPatchLength_def]
  have h1 : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by norm_num)
  have h2 : 1 ≤ geom4 (M + 1) := geom4_succ_pos M
  exact Nat.mul_le_mul h1 h2

theorem tmPatchLength_le (n₀ M : ℕ) : tmPatchLength n₀ M ≤ 4 ^ n₀ * 4 ^ (M + 1) := by
  rw [tmPatchLength_def]
  exact Nat.mul_le_mul_left (4 ^ n₀) (geom4_le_four_pow (M + 1))

theorem two_pow_two_mul_dvd_tmPatchLength (n₀ M : ℕ) :
    2 ^ (2 * n₀) ∣ tmPatchLength n₀ M := by
  rw [tmPatchLength_def]
  have h4 : 4 ^ n₀ = 2 ^ (2 * n₀) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact dvd_mul_right _ _

/-- Source starting index $w_0(n_0, M) = 4^{n_0} \cdot \frac{4^M - 1}{3}$ copied onto $[0, L)$. -/
def tmSourceStart (n₀ M : ℕ) : ℕ :=
  4 ^ n₀ * ((4 ^ M - 1) / 3)

theorem tmSourceStart_def (n₀ M : ℕ) :
    tmSourceStart n₀ M = 4 ^ n₀ * ((4 ^ M - 1) / 3) := by
  rfl

theorem two_pow_two_mul_dvd_tmSourceStart (n₀ M : ℕ) :
    2 ^ (2 * n₀) ∣ tmSourceStart n₀ M := by
  rw [tmSourceStart_def]
  have h4 : 4 ^ n₀ = 2 ^ (2 * n₀) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact dvd_mul_right _ _

/-- The aligned Thue-Morse patch excitation at parameters `(n₀, M)` preserves aligned blocks of
scale `2 * n₀`. -/
theorem hasThueMorseBlocks_tmPatch (n₀ M : ℕ) :
    HasThueMorseBlocks (2 * n₀)
      (patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M)) := by
  apply hasThueMorseBlocks_patchExcitation (hasThueMorseBlocks_thueMorseConfig (2 * n₀))
  · exact dvd_zero _
  · exact_mod_cast two_pow_two_mul_dvd_tmSourceStart n₀ M
  · exact two_pow_two_mul_dvd_tmPatchLength n₀ M

private theorem periodDoubling_four_pow_mul_add_of_lt (n₀ q t : ℕ) (ht : t < 4 ^ n₀ - 1) :
    TauCeti.periodDoubling (4 ^ n₀ * q + t) = TauCeti.periodDoubling t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [TauCeti.periodDoubling_def, TauCeti.periodDoubling_def]
  have h4 : 4 ^ n₀ = 2 ^ (2 * n₀) := by rw [pow_mul]; norm_num
  have ht1_lt : t + 1 < 2 ^ (2 * n₀) := by omega
  have ht1_ne : t + 1 ≠ 0 := by omega
  set v : ℕ := padicValNat 2 (t + 1)
  have hv_mult : v = multiplicity 2 (t + 1) := Nat.padicValNat_def
  have hdvd : 2 ^ v ∣ t + 1 := (multiplicity_dvd_iff_le ht1_ne).mpr hv_mult.le
  have hndvd : ¬ 2 ^ (v + 1) ∣ t + 1 := by
    intro h
    have := (multiplicity_dvd_iff_le ht1_ne).mp h
    omega
  have hv_lt : v < 2 * n₀ := by
    by_contra hge
    have hpow_le : 2 ^ (2 * n₀) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 2 ^ v ≤ t + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsum_ne : 4 ^ n₀ * q + t + 1 ≠ 0 := by omega
  have hsum_dvd : 2 ^ v ∣ 4 ^ n₀ * q + t + 1 := by
    rw [add_assoc, h4]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hv_lt.le) q) hdvd
  have hsum_ndvd : ¬ 2 ^ (v + 1) ∣ 4 ^ n₀ * q + t + 1 := by
    intro h
    rw [add_assoc, h4] at h
    have h1 : 2 ^ (v + 1) ∣ 2 ^ (2 * n₀) * q :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) q
    exact hndvd ((Nat.dvd_add_right h1).mp h)
  rw [padicValNat_two_eq_of_dvd_and_not_dvd hsum_ne hsum_dvd hsum_ndvd]

private theorem periodDoubling_four_mul_add_three (m : ℕ) :
    TauCeti.periodDoubling (4 * m + 3) = TauCeti.periodDoubling m := by
  have h1 : 4 * m + 3 = 2 * (2 * m + 1) + 1 := by omega
  rw [h1, TauCeti.periodDoubling_two_mul_add_one, TauCeti.periodDoubling_two_mul_add_one,
    Bool.not_not]

private theorem periodDoubling_four_pow_mul_add_sub_one (n₀ q : ℕ) :
    TauCeti.periodDoubling (4 ^ n₀ * q + (4 ^ n₀ - 1)) = TauCeti.periodDoubling q := by
  induction n₀ with
  | zero => simp
  | succ n₀ ih =>
    have hpos : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by norm_num)
    have hpos1 : 1 ≤ 4 ^ (n₀ + 1) := Nat.one_le_pow (n₀ + 1) 4 (by norm_num)
    have harg : 4 ^ (n₀ + 1) * q + (4 ^ (n₀ + 1) - 1) =
        4 * (4 ^ n₀ * q + (4 ^ n₀ - 1)) + 3 := by
      zify [hpos, hpos1]
      rw [pow_succ']
      ring
    rw [harg, periodDoubling_four_mul_add_three, ih]

private def pdCount (a L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun j : ℕ ↦ TauCeti.periodDoubling (a + j) = true)).card

private theorem pdCount_zero (a : ℕ) : pdCount a 0 = 0 := by
  simp [pdCount]

private theorem pdCount_succ (a L : ℕ) :
    pdCount a (L + 1) = pdCount a L + if TauCeti.periodDoubling (a + L) = true then 1 else 0 := by
  unfold pdCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

private theorem pdCount_add (a L₁ L₂ : ℕ) :
    pdCount a (L₁ + L₂) = pdCount a L₁ + pdCount (a + L₁) L₂ := by
  induction L₂ with
  | zero => simp [pdCount_zero]
  | succ L₂ ih =>
    rw [← add_assoc, pdCount_succ, ih, pdCount_succ, add_assoc, add_assoc]

private theorem pdCount_one (a : ℕ) :
    pdCount a 1 = if TauCeti.periodDoubling a = true then 1 else 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, pdCount_succ, pdCount_zero, zero_add, add_zero]

private theorem pdCount_four_pow_block (n₀ q : ℕ) :
    pdCount (4 ^ n₀ * q) (4 ^ n₀) =
      pdCount 0 (4 ^ n₀ - 1) + if TauCeti.periodDoubling q = true then 1 else 0 := by
  have hpos : 1 ≤ 4 ^ n₀ := Nat.one_le_pow n₀ 4 (by norm_num)
  have hsplit : 4 ^ n₀ = (4 ^ n₀ - 1) + 1 := by omega
  conv_lhs => arg 2; rw [hsplit]
  rw [pdCount_succ, periodDoubling_four_pow_mul_add_sub_one]
  congr 1
  unfold pdCount
  congr 1
  refine Finset.filter_congr fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [zero_add, periodDoubling_four_pow_mul_add_of_lt n₀ q t ht]

private theorem pdCount_four_pow_scale (n₀ c L₀ : ℕ) :
    pdCount (4 ^ n₀ * c) (4 ^ n₀ * L₀) = L₀ * pdCount 0 (4 ^ n₀ - 1) + pdCount c L₀ := by
  induction L₀ with
  | zero => simp [pdCount_zero]
  | succ L₀ ih =>
    rw [Nat.mul_succ, pdCount_add, ih, ← Nat.mul_add, pdCount_four_pow_block, pdCount_succ]
    ring

private theorem pdCount_four_scale (c L₀ : ℕ) :
    pdCount (4 * c) (4 * L₀) = L₀ + pdCount c L₀ := by
  have h := pdCount_four_pow_scale 1 c L₀
  have hc : pdCount 0 (4 ^ 1 - 1) = 1 := by
    have h3 : 4 ^ 1 - 1 = 3 := by norm_num
    rw [h3, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
    simp [pdCount_succ, pdCount_zero, TauCeti.periodDoubling_zero, TauCeti.periodDoubling_one,
      TauCeti.periodDoubling_two_mul 1]
  rw [hc, pow_one, mul_one] at h
  exact h

private theorem pdCount_geom4_base (M : ℕ) :
    pdCount (geom4 M) (geom4 (M + 1)) = pdCount 0 (geom4 (M + 1)) + M := by
  induction M with
  | zero => simp [geom4_zero]
  | succ M ih =>
    have hA : pdCount 0 (geom4 (M + 2)) = geom4 (M + 1) + pdCount 0 (geom4 (M + 1)) := by
      rw [geom4_succ (M + 1), pdCount_succ, zero_add]
      have heven : TauCeti.periodDoubling (4 * geom4 (M + 1)) = false := by
        rw [show 4 * geom4 (M + 1) = 2 * (2 * geom4 (M + 1)) by omega]
        exact TauCeti.periodDoubling_two_mul _
      rw [heven]
      have hsc := pdCount_four_scale 0 (geom4 (M + 1))
      rw [mul_zero] at hsc
      simp [hsc]
    have hB : pdCount (geom4 (M + 1)) (geom4 (M + 2)) =
        geom4 (M + 1) + pdCount (geom4 M) (geom4 (M + 1)) + 1 := by
      set a := geom4 M
      set b := geom4 (M + 1)
      have ha : b = 4 * a + 1 := geom4_succ M
      have hb : geom4 (M + 2) = 4 * b + 1 := geom4_succ (M + 1)
      rw [hb]
      have h1 : pdCount (4 * a) (4 * b + 2) =
          pdCount (4 * a) 1 + pdCount (4 * a + 1) (4 * b + 1) := by
        have hlen : 4 * b + 2 = 1 + (4 * b + 1) := by omega
        rw [hlen, pdCount_add]
      have h2 : pdCount (4 * a) (4 * b + 2) =
          pdCount (4 * a) (4 * b) +
            (if TauCeti.periodDoubling (4 * a + 4 * b) = true then 1 else 0) +
            (if TauCeti.periodDoubling (4 * a + 4 * b + 1) = true then 1 else 0) := by
        rw [show 4 * b + 2 = (4 * b + 1) + 1 by omega, pdCount_succ, pdCount_succ,
          ← add_assoc (4 * a) (4 * b) 1]
      have hp0 : TauCeti.periodDoubling (4 * a) = false := by
        rw [show 4 * a = 2 * (2 * a) by omega]
        exact TauCeti.periodDoubling_two_mul _
      have hp1 : TauCeti.periodDoubling (4 * a + 4 * b) = false := by
        rw [show 4 * a + 4 * b = 2 * (2 * a + 2 * b) by omega]
        exact TauCeti.periodDoubling_two_mul _
      have hp2 : TauCeti.periodDoubling (4 * a + 4 * b + 1) = true := by
        rw [show 4 * a + 4 * b + 1 = 2 * (2 * (a + b)) + 1 by omega,
          TauCeti.periodDoubling_two_mul_add_one, TauCeti.periodDoubling_two_mul]
        rfl
      rw [pdCount_one, hp0] at h1
      rw [hp1, hp2, pdCount_four_scale] at h2
      conv_lhs => arg 1; rw [ha]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h1 h2
      omega
    rw [hB, hA, ih]
    omega

/-- Exact molecule excess on the period-doubling sequence for aligned dyadic segments of length
$L = 4^{n_0} \cdot \frac{4^{M+1} - 1}{3}$. -/
theorem periodDoubling_aligned_excess (n₀ M : ℕ) :
    segmentParticleCount (moleculeConfig thueMorseConfig) (tmSourceStart n₀ M : ℤ)
        (tmPatchLength n₀ M) =
      segmentParticleCount (moleculeConfig thueMorseConfig) 0 (tmPatchLength n₀ M) + M := by
  have hconv : ∀ a L : ℕ,
      segmentParticleCount (moleculeConfig thueMorseConfig) (a : ℤ) L = pdCount a L := by
    intro a L
    rw [segmentParticleCount_def]
    unfold pdCount
    congr 1
    refine Finset.filter_congr fun j _ ↦ ?_
    rw [← Nat.cast_add, moleculeConfig_thueMorseConfig_nat]
  have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  rw [h0, hconv, hconv, tmSourceStart_def, tmPatchLength_def]
  change pdCount (4 ^ n₀ * geom4 M) (4 ^ n₀ * geom4 (M + 1)) =
    pdCount (4 ^ n₀ * 0) (4 ^ n₀ * geom4 (M + 1)) + M
  rw [pdCount_four_pow_scale, pdCount_four_pow_scale, pdCount_geom4_base]
  omega

/-- Outside the segment `[-1, L)`, the molecule configuration of a patch excitation on `[0, L)`
coincides with the unperturbed molecule configuration. -/
theorem moleculeConfig_patchExcitation_eq_of_not_mem (X : ℤ → Bool) (w₀ : ℤ) (L : ℕ) {i : ℤ}
    (hi : ¬ (-1 ≤ i ∧ i < (L : ℤ))) :
    moleculeConfig (patchExcitation X 0 w₀ L) i = moleculeConfig X i := by
  rw [moleculeConfig_def, moleculeConfig_def]
  have h1 : ¬ (0 ≤ i ∧ i < 0 + (L : ℤ)) := by omega
  have h2 : ¬ (0 ≤ i + 1 ∧ i + 1 < 0 + (L : ℤ)) := by omega
  rw [patchExcitation_of_not_mem X 0 w₀ L h1, patchExcitation_of_not_mem X 0 w₀ L h2]

/-- Total finite change in the number of $A$-molecules over $\mathbb{Z}$ produced by the aligned
patch excitation at parameters `(n₀, M)`. -/
def thueMorseMoleculeDiff (n₀ M : ℕ) : ℤ :=
  let L := tmPatchLength n₀ M
  let Y := patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ) L
  (segmentParticleCount (moleculeConfig Y) (-1) (L + 1) : ℤ) -
    (segmentParticleCount (moleculeConfig thueMorseConfig) (-1) (L + 1) : ℤ)

theorem thueMorseMoleculeDiff_def (n₀ M : ℕ) :
    thueMorseMoleculeDiff n₀ M =
      (segmentParticleCount
        (moleculeConfig
          (patchExcitation thueMorseConfig 0 (tmSourceStart n₀ M : ℤ) (tmPatchLength n₀ M)))
        (-1) (tmPatchLength n₀ M + 1) : ℤ) -
      (segmentParticleCount (moleculeConfig thueMorseConfig) (-1)
        (tmPatchLength n₀ M + 1) : ℤ) := by
  rfl

/-- Lower bound on the total $A$-molecule excess of the aligned Thue-Morse patch excitation:
at most two boundary molecules can be lost, giving an excess of at least `M - 2`. -/
theorem sub_two_le_thueMorseMoleculeDiff (n₀ M : ℕ) :
    (M : ℤ) - 2 ≤ thueMorseMoleculeDiff n₀ M := by
  rw [thueMorseMoleculeDiff_def]
  set L : ℕ := tmPatchLength n₀ M
  set w₀ : ℕ := tmSourceStart n₀ M
  set Y : ℤ → Bool := patchExcitation thueMorseConfig 0 (w₀ : ℤ) L
  have hLpos : 1 ≤ L := tmPatchLength_pos n₀ M
  have hYsplit : segmentParticleCount (moleculeConfig Y) (-1) (L + 1) =
      segmentParticleCount (moleculeConfig Y) (-1) 1 +
        segmentParticleCount (moleculeConfig Y) 0 (L - 1) +
        segmentParticleCount (moleculeConfig Y) ((L - 1 : ℕ) : ℤ) 1 := by
    have h1 : L + 1 = 1 + ((L - 1) + 1) := by omega
    rw [h1, segmentParticleCount_add, show (-1 : ℤ) + (1 : ℕ) = 0 by omega,
      segmentParticleCount_add, zero_add, ← add_assoc]
  have hXsplit : segmentParticleCount (moleculeConfig thueMorseConfig) (-1) (L + 1) =
      segmentParticleCount (moleculeConfig thueMorseConfig) (-1) 1 +
        segmentParticleCount (moleculeConfig thueMorseConfig) 0 L := by
    have h1 : L + 1 = 1 + L := by omega
    rw [h1, segmentParticleCount_add, show (-1 : ℤ) + (1 : ℕ) = 0 by omega]
  have hYmid : segmentParticleCount (moleculeConfig Y) 0 (L - 1) =
      segmentParticleCount (moleculeConfig thueMorseConfig) (w₀ : ℤ) (L - 1) := by
    rw [segmentParticleCount_def, segmentParticleCount_def]
    congr 1
    refine Finset.filter_congr fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [zero_add, moleculeConfig_def, moleculeConfig_def]
    dsimp only [Y]
    have h1 : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < 0 + (L : ℤ) := by omega
    have h2 : (0 : ℤ) ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 < 0 + (L : ℤ) := by omega
    rw [patchExcitation_of_mem _ _ _ _ h1.1 h1.2, patchExcitation_of_mem _ _ _ _ h2.1 h2.2]
    have heq1 : (w₀ : ℤ) + ((j : ℤ) - 0) = (w₀ : ℤ) + (j : ℤ) := by ring
    have heq2 : (w₀ : ℤ) + ((j : ℤ) + 1 - 0) = (w₀ : ℤ) + (j : ℤ) + 1 := by ring
    rw [heq1, heq2]
  have hWsplit : segmentParticleCount (moleculeConfig thueMorseConfig) (w₀ : ℤ) L =
      segmentParticleCount (moleculeConfig thueMorseConfig) (w₀ : ℤ) (L - 1) +
        segmentParticleCount (moleculeConfig thueMorseConfig) ((w₀ : ℤ) + ((L - 1 : ℕ) : ℤ)) 1 := by
    have h1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [segmentParticleCount_add]
  have hWtail : segmentParticleCount (moleculeConfig thueMorseConfig)
      ((w₀ : ℤ) + ((L - 1 : ℕ) : ℤ)) 1 ≤ 1 :=
    segmentParticleCount_le _ _ 1
  have hXhead : segmentParticleCount (moleculeConfig thueMorseConfig) (-1) 1 ≤ 1 :=
    segmentParticleCount_le _ _ 1
  have hexcess : segmentParticleCount (moleculeConfig thueMorseConfig) (w₀ : ℤ) L =
      segmentParticleCount (moleculeConfig thueMorseConfig) 0 L + M :=
    periodDoubling_aligned_excess n₀ M
  rw [hYsplit, hXsplit, hYmid]
  omega

end Papers.arxiv_2401_11594
