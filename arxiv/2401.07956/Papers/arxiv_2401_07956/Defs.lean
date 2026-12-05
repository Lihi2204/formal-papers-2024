module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taylor Daniels, "Vanishing coefficients in
   two $q$-series related to Legendre-signed partitions", arXiv:2401.07956,
   https://arxiv.org/abs/2401.07956, DOI: https://doi.org/10.1007/s40993-024-00566-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Shared Definitions, Formal $q$-Series, and Convergence Bridge (`arXiv:2401.07956`)

Foundational definitions and identities for Taylor Daniels, *Vanishing coefficients in two
$q$-series related to Legendre-signed partitions* (`arXiv:2401.07956`). All results in this
module are proved under standard Lean axioms.

## Main declarations

* Legendre-signed partition numbers: `chi5`, `chi5Partition`, `negChi5Partition`, `p5`, `p5Dag`.
* Formal $q$-Pochhammer products and paper series over `ℤ⟦X⟧`: `qPochSeries`, `phiSeries`,
  `seriesX`, `seriesY`, `p5Series`, `p5DagSeries`, `rogersR`, `rogersRInv`, `rogersR10`,
  `rogersR10Inv`, `phiFactor`, `phiFactorInv`, `uSeries`, `uDagSeries`, `USeries`, `type10Comp`.
* Generating function and algebraic identities: `seriesX_mul_p5Series`,
  `seriesY_mul_p5DagSeries`, `seriesX_mul_seriesY`, `p5Series_mul_phi2`, `p5DagSeries_mul_phi2`,
  `seriesX_eq_rogersR`, `seriesY_eq_rogersRInv`, `seriesX_mul_phi10_pow_four`,
  `seriesY_mul_phi10_pow_four`, `rogersR10_mul_U2_U3`, `USeries_zero_eq_phiFactor`,
  `USeries_five_eq_zero`.
* Analytic complex carriers and formal-to-analytic convergence bridge on the open unit disk:
  `phiC`, `XC`, `YC`, `rogersRC`, `summable_norm_qPochSeries`, `hasSum_qPochSeries`,
  `eq_of_hasSum_eq_on_ball`, `hasSum_p5`, `hasSum_p5Dag`.
-/

public section

namespace Papers.arxiv_2401_07956

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Legendre-signed partition numbers -/

/-- The quadratic character modulo `5`, given by the Legendre symbol `(n / 5)`. -/
noncomputable def chi5 (n : ℕ) : ℤ := @legendreSym 5 ⟨by decide⟩ (n : ℤ)

theorem chi5_def (n : ℕ) : chi5 n = @legendreSym 5 ⟨by decide⟩ (n : ℤ) := by rfl

theorem chi5_mod_five (n : ℕ) : chi5 n = chi5 (n % 5) := by
  rw [chi5_def, chi5_def, @legendreSym.mod 5 ⟨by decide⟩ (n : ℤ)]; norm_cast

@[simp] theorem chi5_zero : chi5 0 = 0 := by
  rw [chi5_def]; exact @legendreSym.at_zero 5 ⟨by decide⟩

@[simp] theorem chi5_one : chi5 1 = 1 := by
  rw [chi5_def]; exact @legendreSym.at_one 5 ⟨by decide⟩

@[simp] theorem chi5_two : chi5 2 = -1 := by
  rw [chi5_def, @legendreSym.eq_neg_one_iff' 5 ⟨by decide⟩ 2]; decide

@[simp] theorem chi5_three : chi5 3 = -1 := by
  rw [chi5_def, @legendreSym.eq_neg_one_iff' 5 ⟨by decide⟩ 3]; decide

@[simp] theorem chi5_four : chi5 4 = 1 := by
  rw [chi5_def, @legendreSym.eq_one_iff' 5 ⟨by decide⟩ 4 (by decide)]; exact ⟨2, by decide⟩

@[simp] theorem chi5_five_mul (k : ℕ) : chi5 (5 * k) = 0 := by
  rw [chi5_mod_five, Nat.mul_mod_right, chi5_zero]

@[simp] theorem chi5_five_mul_add_one (k : ℕ) : chi5 (5 * k + 1) = 1 := by
  rw [chi5_mod_five, Nat.mul_add_mod, chi5_one]

@[simp] theorem chi5_five_mul_add_two (k : ℕ) : chi5 (5 * k + 2) = -1 := by
  rw [chi5_mod_five, Nat.mul_add_mod, chi5_two]

@[simp] theorem chi5_five_mul_add_three (k : ℕ) : chi5 (5 * k + 3) = -1 := by
  rw [chi5_mod_five, Nat.mul_add_mod, chi5_three]

@[simp] theorem chi5_five_mul_add_four (k : ℕ) : chi5 (5 * k + 4) = 1 := by
  rw [chi5_mod_five, Nat.mul_add_mod, chi5_four]

theorem chi5_abs_le_one (n : ℕ) : |chi5 n| ≤ 1 := by
  rw [chi5_mod_five]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases (n % 5) <;> simp

/-- Product of `chi5` over the parts of an integer partition. -/
noncomputable def chi5Partition {n : ℕ} (π : Nat.Partition n) : ℤ := (π.parts.map chi5).prod

theorem chi5Partition_def {n : ℕ} (π : Nat.Partition n) :
    chi5Partition π = (π.parts.map chi5).prod := by rfl

/-- Signed product `(-1)^(#parts) * chi5Partition π` over the parts of an integer partition. -/
noncomputable def negChi5Partition {n : ℕ} (π : Nat.Partition n) : ℤ :=
  (-1 : ℤ) ^ π.parts.card * chi5Partition π

theorem negChi5Partition_def {n : ℕ} (π : Nat.Partition n) :
    negChi5Partition π = (-1 : ℤ) ^ π.parts.card * chi5Partition π := by rfl

theorem negChi5Partition_eq_prod {n : ℕ} (π : Nat.Partition n) :
    negChi5Partition π = (π.parts.map fun a ↦ -chi5 a).prod := by
  rw [negChi5Partition_def, chi5Partition_def]
  induction π.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
    rw [← ih]; ring

/-- The Legendre-signed partition number `p_5(n)`. -/
noncomputable def p5 (n : ℕ) : ℤ := ∑ π : Nat.Partition n, chi5Partition π

theorem p5_def (n : ℕ) : p5 n = ∑ π : Nat.Partition n, chi5Partition π := by rfl

/-- The oppositely signed partition number `p_5^\dagger(n)`. -/
noncomputable def p5Dag (n : ℕ) : ℤ := ∑ π : Nat.Partition n, negChi5Partition π

theorem p5Dag_def (n : ℕ) : p5Dag n = ∑ π : Nat.Partition n, negChi5Partition π := by rfl

private theorem abs_prod_map_le_one (s : Multiset ℕ) (f : ℕ → ℤ) (hf : ∀ a, |f a| ≤ 1) :
    |(s.map f).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    calc |f a| * |(s.map f).prod| ≤ 1 * 1 := mul_le_mul (hf a) ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Absolute bound `|p5 n| ≤ p(n)`. -/
theorem abs_p5_le_card (n : ℕ) : |p5 n| ≤ (Fintype.card (Nat.Partition n) : ℤ) := by
  rw [p5_def]
  calc |∑ π : Nat.Partition n, chi5Partition π|
      ≤ ∑ π : Nat.Partition n, |chi5Partition π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π : Nat.Partition n, (1 : ℤ) :=
        Finset.sum_le_sum fun π _ ↦ abs_prod_map_le_one π.parts chi5 chi5_abs_le_one
    _ = (Fintype.card (Nat.Partition n) : ℤ) := by simp

/-- Absolute bound `|p5Dag n| ≤ p(n)`. -/
theorem abs_p5Dag_le_card (n : ℕ) : |p5Dag n| ≤ (Fintype.card (Nat.Partition n) : ℤ) := by
  rw [p5Dag_def]
  calc |∑ π : Nat.Partition n, negChi5Partition π|
      ≤ ∑ π : Nat.Partition n, |negChi5Partition π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π : Nat.Partition n, (1 : ℤ) := Finset.sum_le_sum fun π _ ↦ by
        rw [negChi5Partition_eq_prod]
        exact abs_prod_map_le_one π.parts (fun a ↦ -chi5 a) fun a ↦ by
          simpa [abs_neg] using chi5_abs_le_one a
    _ = (Fintype.card (Nat.Partition n) : ℤ) := by simp

/-! ### Formal $q$-Pochhammer products and formal power series over `ℤ⟦X⟧` -/

/-- Formal $q$-Pochhammer product `(c X^a; X^d)_∞ = ∏_{k=0}^∞ (1 - c X^{a + d k})` in `ℤ⟦X⟧`. -/
noncomputable def qPochSeries (c : ℤ) (a d : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n
    (∏ k ∈ Finset.range (n + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (a + d * k)))

theorem qPochSeries_def (c : ℤ) (a d : ℕ) :
    qPochSeries c a d = PowerSeries.mk fun n ↦ PowerSeries.coeff n
      (∏ k ∈ Finset.range (n + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (a + d * k))) := by rfl

@[simp] theorem coeff_qPochSeries (c : ℤ) (a d n : ℕ) :
    PowerSeries.coeff n (qPochSeries c a d) = PowerSeries.coeff n
      (∏ k ∈ Finset.range (n + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (a + d * k))) := by
  rw [qPochSeries_def, PowerSeries.coeff_mk]

/-- Infinite product representation (`HasProd`) of `qPochSeries c a d` for `d ≠ 0`. -/
theorem hasProd_qPochSeries (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) :
    HasProd (fun k : ℕ ↦ (1 : ℤ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (a + d * k))
      (qPochSeries c a d) := by
  have hq : PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ d) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hd]
  have h := PowerSeries.hasProd_one_sub_mul_pow
    (PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ a) hq
  have hterm : ∀ k : ℕ,
      (1 : ℤ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ a * (PowerSeries.X ^ d) ^ k =
        1 - PowerSeries.C c * PowerSeries.X ^ (a + d * k) := fun k ↦ by
    rw [← pow_mul, mul_assoc, ← pow_add]
  simpa only [hterm, qPochSeries_def] using h

theorem qPochSeries_eq_tprod (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) :
    qPochSeries c a d =
      ∏' k : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (a + d * k)) :=
  (hasProd_qPochSeries c a hd).tprod_eq.symm

private lemma X_pow_dvd_qPochFactor (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) ∣
        ((1 : ℤ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (a + d * i)) - 1 := by
  refine ⟨n + 1, fun i hi ↦ ?_⟩
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith [Nat.pos_of_ne_zero hd])) _)

@[simp] theorem qPochSeries_one_zero (d : ℕ) : qPochSeries 1 0 d = 0 := by
  ext n; rw [coeff_qPochSeries, map_zero]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp), map_zero]

/-- Euler's product `(X; X)_∞` equals `PowerSeries.pentagonalSeries ℤ`. -/
theorem qPochSeries_one_self : qPochSeries 1 1 1 = PowerSeries.pentagonalSeries ℤ := by
  rw [qPochSeries_eq_tprod 1 1 one_ne_zero, ← PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
  congr 1; funext k; simp [add_comm]

theorem qPochSeries_expand (c : ℤ) (a : ℕ) {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) :
    PowerSeries.expand m hm (qPochSeries c a d) = qPochSeries c (m * a) (m * d) := by
  rw [qPochSeries_eq_tprod c a hd,
    PowerSeries.expand_tprod (hasProd_qPochSeries c a hd).multipliable m hm,
    qPochSeries_eq_tprod c (m * a) (mul_ne_zero hm hd)]
  congr 1; funext k
  simp [map_sub, map_one, map_mul, map_pow, PowerSeries.expand_X, ← pow_mul, mul_add, mul_assoc]

theorem qPochSeries_rescale_neg (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) (he : Even d) :
    PowerSeries.rescale (-1 : ℤ) (qPochSeries c a d) = qPochSeries ((-1) ^ a * c) a d := by
  rw [qPochSeries_eq_tprod c a hd,
    PowerSeries.rescale_tprod (hasProd_qPochSeries c a hd).multipliable (-1 : ℤ),
    qPochSeries_eq_tprod ((-1) ^ a * c) a hd]
  congr 1; funext k
  have hC : PowerSeries.rescale (-1 : ℤ) (PowerSeries.C c) = PowerSeries.C c := by ext n; simp
  have hX : PowerSeries.rescale (-1 : ℤ) (PowerSeries.X : ℤ⟦X⟧) = -PowerSeries.X := by ext n; simp
  have hdk : (-1 : ℤ) ^ (d * k) = 1 := (he.mul_right k).neg_one_pow
  have hneg1 : (-1 : ℤ⟦X⟧) = PowerSeries.C (-1) := by simp
  have hpow : (-1 : ℤ⟦X⟧) ^ (a + d * k) = PowerSeries.C ((-1 : ℤ) ^ a) := by
    rw [hneg1, ← map_pow, pow_add, hdk, mul_one]
  rw [map_sub, map_one, map_mul, map_pow, hC, hX, neg_eq_neg_one_mul, mul_pow, hpow, map_mul]
  ring

theorem qPochSeries_mul_neg (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) :
    qPochSeries c a d * qPochSeries (-c) a d = qPochSeries (c ^ 2) (2 * a) (2 * d) := by
  rw [qPochSeries_eq_tprod c a hd, qPochSeries_eq_tprod (-c) a hd,
    PowerSeries.tprod_mul_tprod (X_pow_dvd_qPochFactor c a hd) (X_pow_dvd_qPochFactor (-c) a hd),
    qPochSeries_eq_tprod (c ^ 2) (2 * a) (mul_ne_zero (by decide) hd)]
  congr 1; funext k
  have hexp : 2 * a + 2 * d * k = (a + d * k) + (a + d * k) := by ring
  simp only [hexp, pow_add, map_neg, map_pow]; ring

theorem qPochSeries_split (c : ℤ) (a : ℕ) {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0) :
    qPochSeries c a d = ∏ r ∈ Finset.range m, qPochSeries c (a + r * d) (m * d) := by
  rw [qPochSeries_eq_tprod c a hd,
    PowerSeries.tprod_eq_prod_range_tprod_mul_add hm (X_pow_dvd_qPochFactor c a hd)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [qPochSeries_eq_tprod c (a + r * d) (mul_ne_zero hm hd)]
  congr 1; funext n; congr 3; ring

theorem qPochSeries_split_two (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) :
    qPochSeries c a d = qPochSeries c a (2 * d) * qPochSeries c (a + d) (2 * d) := by
  simpa [Finset.prod_range_succ] using qPochSeries_split c a hd (m := 2) (by decide)

theorem qPochSeries_split_five (c : ℤ) (a : ℕ) {d : ℕ} (hd : d ≠ 0) :
    qPochSeries c a d = ∏ r ∈ Finset.range 5, qPochSeries c (a + r * d) (5 * d) :=
  qPochSeries_split c a hd (m := 5) (by decide)

@[simp] theorem constantCoeff_qPochSeries (c : ℤ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    PowerSeries.constantCoeff (qPochSeries c a d) = 1 := by
  have hq : PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ d) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hd.ne']
  have hc : PowerSeries.constantCoeff (PowerSeries.C c * (PowerSeries.X : ℤ⟦X⟧) ^ a) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow ha.ne', mul_zero]
  rw [qPochSeries_eq_tprod c a hd.ne']
  have hterm : (fun k : ℕ ↦ (1 : ℤ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (a + d * k)) =
      fun k : ℕ ↦ 1 - (PowerSeries.C c * PowerSeries.X ^ a) * (PowerSeries.X ^ d) ^ k := by
    funext k; rw [← pow_mul, mul_assoc, ← pow_add]
  rw [hterm, PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ hq, hc, sub_zero]

theorem isUnit_qPochSeries (c : ℤ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    IsUnit (qPochSeries c a d) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [constantCoeff_qPochSeries c ha hd]; exact isUnit_one

/-- Euler product `\varphi_m = (X^m; X^m)_∞` in `ℤ⟦X⟧`. -/
noncomputable def phiSeries (m : ℕ) : ℤ⟦X⟧ := qPochSeries 1 m m

theorem phiSeries_def (m : ℕ) : phiSeries m = qPochSeries 1 m m := by rfl

theorem phiSeries_eq_expand {m : ℕ} (hm : m ≠ 0) :
    phiSeries m = PowerSeries.expand m hm (PowerSeries.pentagonalSeries ℤ) := by
  rw [phiSeries_def, ← qPochSeries_one_self, qPochSeries_expand 1 1 one_ne_zero hm]; simp

theorem phiSeries_expand {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    PowerSeries.expand k hk (phiSeries m) = phiSeries (k * m) :=
  qPochSeries_expand 1 m hm hk

@[simp] theorem constantCoeff_phiSeries {m : ℕ} (hm : 0 < m) :
    PowerSeries.constantCoeff (phiSeries m) = 1 :=
  constantCoeff_qPochSeries 1 hm hm

theorem isUnit_phiSeries {m : ℕ} (hm : 0 < m) : IsUnit (phiSeries m) :=
  isUnit_qPochSeries 1 hm hm

/-- Formal product `X(q) = (q, -q^2, -q^3, q^4; q^5)_∞` in `ℤ⟦X⟧`. -/
noncomputable def seriesX : ℤ⟦X⟧ :=
  qPochSeries 1 1 5 * qPochSeries (-1) 2 5 * qPochSeries (-1) 3 5 * qPochSeries 1 4 5

theorem seriesX_def :
    seriesX = qPochSeries 1 1 5 * qPochSeries (-1) 2 5 *
      qPochSeries (-1) 3 5 * qPochSeries 1 4 5 := by rfl

@[simp] theorem constantCoeff_seriesX : PowerSeries.constantCoeff seriesX = 1 := by
  simp [seriesX_def]

theorem isUnit_seriesX : IsUnit seriesX :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_seriesX]; exact isUnit_one)

/-- Formal product `Y(q) = (-q, q^2, q^3, -q^4; q^5)_∞` in `ℤ⟦X⟧`. -/
noncomputable def seriesY : ℤ⟦X⟧ :=
  qPochSeries (-1) 1 5 * qPochSeries 1 2 5 * qPochSeries 1 3 5 * qPochSeries (-1) 4 5

theorem seriesY_def :
    seriesY = qPochSeries (-1) 1 5 * qPochSeries 1 2 5 *
      qPochSeries 1 3 5 * qPochSeries (-1) 4 5 := by rfl

@[simp] theorem constantCoeff_seriesY : PowerSeries.constantCoeff seriesY = 1 := by
  simp [seriesY_def]

theorem isUnit_seriesY : IsUnit seriesY :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_seriesY]; exact isUnit_one)

/-- Generating series `∑ p_5(n) X^n` in `ℤ⟦X⟧`. -/
noncomputable def p5Series : ℤ⟦X⟧ := PowerSeries.mk p5

theorem p5Series_def : p5Series = PowerSeries.mk p5 := by rfl

@[simp] theorem coeff_p5Series (n : ℕ) : PowerSeries.coeff n p5Series = p5 n := by
  rw [p5Series_def, PowerSeries.coeff_mk]

/-- Generating series `∑ p_5^\dagger(n) X^n` in `ℤ⟦X⟧`. -/
noncomputable def p5DagSeries : ℤ⟦X⟧ := PowerSeries.mk p5Dag

theorem p5DagSeries_def : p5DagSeries = PowerSeries.mk p5Dag := by rfl

@[simp] theorem coeff_p5DagSeries (n : ℕ) : PowerSeries.coeff n p5DagSeries = p5Dag n := by
  rw [p5DagSeries_def, PowerSeries.coeff_mk]

/-- The Rogers–Ramanujan continued fraction series `R(q) = (q, q^4; q^5)_∞ / (q^2, q^3; q^5)_∞`. -/
noncomputable def rogersR : ℤ⟦X⟧ :=
  (qPochSeries 1 1 5 * qPochSeries 1 4 5) *
    PowerSeries.invOfUnit (qPochSeries 1 2 5 * qPochSeries 1 3 5) 1

theorem rogersR_def :
    rogersR = (qPochSeries 1 1 5 * qPochSeries 1 4 5) *
      PowerSeries.invOfUnit (qPochSeries 1 2 5 * qPochSeries 1 3 5) 1 := by rfl

/-- Reciprocal of `rogersR` in `ℤ⟦X⟧`. -/
noncomputable def rogersRInv : ℤ⟦X⟧ :=
  (qPochSeries 1 2 5 * qPochSeries 1 3 5) *
    PowerSeries.invOfUnit (qPochSeries 1 1 5 * qPochSeries 1 4 5) 1

theorem rogersRInv_def :
    rogersRInv = (qPochSeries 1 2 5 * qPochSeries 1 3 5) *
      PowerSeries.invOfUnit (qPochSeries 1 1 5 * qPochSeries 1 4 5) 1 := by rfl

theorem rogersR_mul_denom :
    rogersR * (qPochSeries 1 2 5 * qPochSeries 1 3 5) =
      qPochSeries 1 1 5 * qPochSeries 1 4 5 := by
  have h : PowerSeries.constantCoeff (qPochSeries 1 2 5 * qPochSeries 1 3 5) = (1 : ℤˣ) := by simp
  rw [rogersR_def, mul_assoc, PowerSeries.invOfUnit_mul _ 1 h, mul_one]

theorem rogersRInv_mul_denom :
    rogersRInv * (qPochSeries 1 1 5 * qPochSeries 1 4 5) =
      qPochSeries 1 2 5 * qPochSeries 1 3 5 := by
  have h : PowerSeries.constantCoeff (qPochSeries 1 1 5 * qPochSeries 1 4 5) = (1 : ℤˣ) := by simp
  rw [rogersRInv_def, mul_assoc, PowerSeries.invOfUnit_mul _ 1 h, mul_one]

@[simp] theorem rogersR_mul_rogersRInv : rogersR * rogersRInv = 1 := by
  have h1 : PowerSeries.constantCoeff (qPochSeries 1 1 5 * qPochSeries 1 4 5) = (1 : ℤˣ) := by simp
  have h2 : PowerSeries.constantCoeff (qPochSeries 1 2 5 * qPochSeries 1 3 5) = (1 : ℤˣ) := by simp
  calc rogersR * rogersRInv
      = ((qPochSeries 1 1 5 * qPochSeries 1 4 5) *
          PowerSeries.invOfUnit (qPochSeries 1 1 5 * qPochSeries 1 4 5) 1) *
        ((qPochSeries 1 2 5 * qPochSeries 1 3 5) *
          PowerSeries.invOfUnit (qPochSeries 1 2 5 * qPochSeries 1 3 5) 1) := by
            rw [rogersR_def, rogersRInv_def]; ring
    _ = 1 := by rw [PowerSeries.mul_invOfUnit _ 1 h1, PowerSeries.mul_invOfUnit _ 1 h2, mul_one]

@[simp] theorem rogersRInv_mul_rogersR : rogersRInv * rogersR = 1 := by
  rw [mul_comm, rogersR_mul_rogersRInv]

@[simp] theorem constantCoeff_rogersR : PowerSeries.constantCoeff rogersR = 1 := by
  simp [rogersR_def, PowerSeries.constantCoeff_invOfUnit]

@[simp] theorem constantCoeff_rogersRInv : PowerSeries.constantCoeff rogersRInv = 1 := by
  simp [rogersRInv_def, PowerSeries.constantCoeff_invOfUnit]

theorem isUnit_rogersR : IsUnit rogersR := IsUnit.of_mul_eq_one _ rogersR_mul_rogersRInv

theorem isUnit_rogersRInv : IsUnit rogersRInv := IsUnit.of_mul_eq_one _ rogersRInv_mul_rogersR

/-- The expanded continued fraction series `\mathcal{R} = R(q^{10})`. -/
noncomputable def rogersR10 : ℤ⟦X⟧ := PowerSeries.expand 10 (by decide) rogersR

theorem rogersR10_def : rogersR10 = PowerSeries.expand 10 (by decide) rogersR := by rfl

/-- The reciprocal expanded series `\mathcal{R}^{-1} = R(q^{10})^{-1}`. -/
noncomputable def rogersR10Inv : ℤ⟦X⟧ := PowerSeries.expand 10 (by decide) rogersRInv

theorem rogersR10Inv_def : rogersR10Inv = PowerSeries.expand 10 (by decide) rogersRInv := by rfl

@[simp] theorem rogersR10_mul_rogersR10Inv : rogersR10 * rogersR10Inv = 1 := by
  rw [rogersR10_def, rogersR10Inv_def, ← map_mul, rogersR_mul_rogersRInv, map_one]

@[simp] theorem rogersR10Inv_mul_rogersR10 : rogersR10Inv * rogersR10 = 1 := by
  rw [mul_comm, rogersR10_mul_rogersR10Inv]

theorem isUnit_rogersR10 : IsUnit rogersR10 := IsUnit.of_mul_eq_one _ rogersR10_mul_rogersR10Inv

theorem isUnit_rogersR10Inv : IsUnit rogersR10Inv :=
  IsUnit.of_mul_eq_one _ rogersR10Inv_mul_rogersR10

/-- The factor `\Phi = \varphi_{50}^2 / \varphi_{100}` in `ℤ⟦X⟧`. -/
noncomputable def phiFactor : ℤ⟦X⟧ :=
  phiSeries 50 ^ 2 * PowerSeries.invOfUnit (phiSeries 100) 1

theorem phiFactor_def :
    phiFactor = phiSeries 50 ^ 2 * PowerSeries.invOfUnit (phiSeries 100) 1 := by rfl

theorem phiFactor_mul_phi100 : phiFactor * phiSeries 100 = phiSeries 50 ^ 2 := by
  have h : PowerSeries.constantCoeff (phiSeries 100) = (1 : ℤˣ) := by simp
  rw [phiFactor_def, mul_assoc, PowerSeries.invOfUnit_mul _ 1 h, mul_one]

@[simp] theorem constantCoeff_phiFactor : PowerSeries.constantCoeff phiFactor = 1 := by
  simp [phiFactor_def, PowerSeries.constantCoeff_invOfUnit]

theorem isUnit_phiFactor : IsUnit phiFactor :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_phiFactor]; exact isUnit_one)

/-- Reciprocal `\Phi^{-1}` of `phiFactor` in `ℤ⟦X⟧`. -/
noncomputable def phiFactorInv : ℤ⟦X⟧ := PowerSeries.invOfUnit phiFactor 1

theorem phiFactorInv_def : phiFactorInv = PowerSeries.invOfUnit phiFactor 1 := by rfl

@[simp] theorem phiFactor_mul_phiFactorInv : phiFactor * phiFactorInv = 1 :=
  PowerSeries.mul_invOfUnit phiFactor 1 (by simp)

@[simp] theorem phiFactorInv_mul_phiFactor : phiFactorInv * phiFactor = 1 :=
  PowerSeries.invOfUnit_mul phiFactor 1 (by simp)

theorem isUnit_phiFactorInv : IsUnit phiFactorInv :=
  IsUnit.of_mul_eq_one _ phiFactorInv_mul_phiFactor

/-- Auxiliary triple-product series `u_k(q) = (q^{5-k}, q^{5+k}, q^{10}; q^{10})_∞`. -/
noncomputable def uSeries (k : ℕ) : ℤ⟦X⟧ :=
  qPochSeries 1 (5 - k) 10 * qPochSeries 1 (5 + k) 10 * phiSeries 10

theorem uSeries_def (k : ℕ) :
    uSeries k = qPochSeries 1 (5 - k) 10 * qPochSeries 1 (5 + k) 10 * phiSeries 10 := by rfl

/-- Auxiliary triple-product series `u_k^\dagger(q) = (-q^{5-k}, -q^{5+k}, q^{10}; q^{10})_∞`. -/
noncomputable def uDagSeries (k : ℕ) : ℤ⟦X⟧ :=
  qPochSeries (-1) (5 - k) 10 * qPochSeries (-1) (5 + k) 10 * phiSeries 10

theorem uDagSeries_def (k : ℕ) :
    uDagSeries k =
      qPochSeries (-1) (5 - k) 10 * qPochSeries (-1) (5 + k) 10 * phiSeries 10 := by rfl

/-- Expanded series `U_k(q) = u_k(q^{10})`. -/
noncomputable def USeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.expand 10 (by decide) (uSeries k)

theorem USeries_def (k : ℕ) : USeries k = PowerSeries.expand 10 (by decide) (uSeries k) := by rfl

@[simp] theorem constantCoeff_uSeries {k : ℕ} (hk : k < 5) :
    PowerSeries.constantCoeff (uSeries k) = 1 := by
  simp [uSeries_def, constantCoeff_qPochSeries 1 (d := 10) (Nat.sub_pos_of_lt hk) (by decide),
    constantCoeff_qPochSeries 1 (d := 10) (by omega : 0 < 5 + k) (by decide)]

theorem isUnit_uSeries {k : ℕ} (hk : k < 5) : IsUnit (uSeries k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_uSeries hk]; exact isUnit_one)

@[simp] theorem constantCoeff_uDagSeries {k : ℕ} (hk : k < 5) :
    PowerSeries.constantCoeff (uDagSeries k) = 1 := by
  simp [uDagSeries_def,
    constantCoeff_qPochSeries (-1) (d := 10) (Nat.sub_pos_of_lt hk) (by decide),
    constantCoeff_qPochSeries (-1) (d := 10) (by omega : 0 < 5 + k) (by decide)]

theorem isUnit_uDagSeries {k : ℕ} (hk : k < 5) : IsUnit (uDagSeries k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_uDagSeries hk]; exact isUnit_one)

@[simp] theorem constantCoeff_USeries {k : ℕ} (hk : k < 5) :
    PowerSeries.constantCoeff (USeries k) = 1 := by
  rw [USeries_def, PowerSeries.constantCoeff_expand, constantCoeff_uSeries hk]

theorem isUnit_USeries {k : ℕ} (hk : k < 5) : IsUnit (USeries k) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_USeries hk]; exact isUnit_one)

theorem isUnit_USeries_one : IsUnit (USeries 1) := isUnit_USeries (by decide)
theorem isUnit_USeries_two : IsUnit (USeries 2) := isUnit_USeries (by decide)
theorem isUnit_USeries_three : IsUnit (USeries 3) := isUnit_USeries (by decide)
theorem isUnit_USeries_four : IsUnit (USeries 4) := isUnit_USeries (by decide)

/-- Type-10 component `[f]_{[r]} = ∑_{j=0}^∞ a_{10j+r} X^{10j}` of a formal power series. -/
noncomputable def type10Comp (r : ℕ) (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.expand 10 (by decide) (PowerSeries.dissect 10 r f)

theorem type10Comp_def (r : ℕ) (f : ℤ⟦X⟧) :
    type10Comp r f = PowerSeries.expand 10 (by decide) (PowerSeries.dissect 10 r f) := by rfl

@[simp] theorem coeff_type10Comp (r n : ℕ) (f : ℤ⟦X⟧) :
    PowerSeries.coeff n (type10Comp r f) =
      if 10 ∣ n then PowerSeries.coeff (n + r) f else 0 := by
  rw [type10Comp_def, PowerSeries.coeff_expand]
  split_ifs with h
  · rw [PowerSeries.coeff_dissect, Nat.mul_div_cancel' h]
  · rfl

theorem coeff_type10Comp_mul (r j : ℕ) (f : ℤ⟦X⟧) :
    PowerSeries.coeff (10 * j) (type10Comp r f) = PowerSeries.coeff (10 * j + r) f := by simp

@[simp] theorem type10Comp_zero (r : ℕ) : type10Comp r 0 = 0 := by simp [type10Comp_def]

@[simp] theorem type10Comp_add (r : ℕ) (f g : ℤ⟦X⟧) :
    type10Comp r (f + g) = type10Comp r f + type10Comp r g := by simp [type10Comp_def, map_add]

@[simp] theorem type10Comp_sub (r : ℕ) (f g : ℤ⟦X⟧) :
    type10Comp r (f - g) = type10Comp r f - type10Comp r g := by simp [type10Comp_def, map_sub]

@[simp] theorem type10Comp_neg (r : ℕ) (f : ℤ⟦X⟧) : type10Comp r (-f) = -type10Comp r f := by
  simp [type10Comp_def, map_neg]

theorem type10Comp_mul_expand10 {r : ℕ} (hr : r < 10) (f g : ℤ⟦X⟧) :
    type10Comp r (f * PowerSeries.expand 10 (by decide) g) =
      type10Comp r f * PowerSeries.expand 10 (by decide) g := by
  rw [type10Comp_def, PowerSeries.dissect_mul_expand (by decide) hr, map_mul, ← type10Comp_def]

theorem type10Comp_expand10_mul {r : ℕ} (hr : r < 10) (f g : ℤ⟦X⟧) :
    type10Comp r (PowerSeries.expand 10 (by decide) f * g) =
      PowerSeries.expand 10 (by decide) f * type10Comp r g := by
  rw [type10Comp_def, PowerSeries.dissect_expand_mul (by decide) hr, map_mul, ← type10Comp_def]

theorem type10Comp_eq_zero_iff (r : ℕ) (f : ℤ⟦X⟧) :
    type10Comp r f = 0 ↔ ∀ j : ℕ, PowerSeries.coeff (10 * j + r) f = 0 := by
  refine ⟨fun h j ↦ by simpa using congrArg (PowerSeries.coeff (10 * j)) h, fun h ↦ ?_⟩
  ext n; rw [coeff_type10Comp, map_zero]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd; exact h j
  · rfl

theorem type10Comp_eq_iff (r : ℕ) (f g : ℤ⟦X⟧) :
    type10Comp r f = type10Comp r g ↔
      ∀ j : ℕ, PowerSeries.coeff (10 * j + r) f = PowerSeries.coeff (10 * j + r) g := by
  rw [← sub_eq_zero, ← type10Comp_sub, type10Comp_eq_zero_iff]; simp [sub_eq_zero]

theorem type10Comp_X_pow_mul_expand10 {r k : ℕ} (hr : r < 10) (hk : k < 10) (f : ℤ⟦X⟧) :
    type10Comp r (PowerSeries.X ^ k * PowerSeries.expand 10 (by decide) f) =
      if r = k then PowerSeries.expand 10 (by decide) f else 0 := by
  ext n; rw [coeff_type10Comp]
  split_ifs with hd hrk hrk
  · subst hrk; obtain ⟨j, rfl⟩ := hd
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]
  · obtain ⟨j, rfl⟩ := hd; rw [PowerSeries.coeff_X_pow_mul', map_zero]
    split_ifs with hle
    · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)
    · rfl
  · exact (PowerSeries.coeff_expand_of_not_dvd _ _ _ hd).symm
  · rw [map_zero]

/-! ### Generating functions and formal algebraic identities -/

private theorem finsupp_prod_pow_eq_multiset_prod (w : ℕ → ℤ) (s : Multiset ℕ) :
    s.toFinsupp.prod (fun a m ↦ w a ^ m) = (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (h := fun x m ↦ w x ^ m) (pow_zero (w a)), pow_one, ih,
      Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]

private theorem tprod_one_sub_mul_partitionGenFun (w : ℕ → ℤ) :
    (∏' i : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1))) *
      PowerSeries.mk (fun n ↦ ∑ π : Nat.Partition n, (π.parts.map w).prod) = 1 := by
  have hmk : PowerSeries.mk (fun n ↦ ∑ π : Nat.Partition n, (π.parts.map w).prod) =
      Nat.Partition.genFun (fun a m ↦ w a ^ m) := by
    ext n; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun]
    exact Finset.sum_congr rfl fun π _ ↦ (finsupp_prod_pow_eq_multiset_prod w π.parts).symm
  rw [hmk, Nat.Partition.genFun_eq_tprod]
  simp_rw [PowerSeries.smul_eq_C_mul]
  have hf : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        ((1 : ℤ⟦X⟧) - PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
  have hg : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ,
          PowerSeries.C (w (i + 1) ^ (j + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) -
          1 := by
    refine fun d ↦ ⟨d, fun i hi ↦ ?_⟩
    rw [add_sub_cancel_left, PowerSeries.X_pow_dvd_iff]
    intro k hk
    have hsum := Nat.Partition.summable_genFun_term (fun a m ↦ w a ^ m) i
    simp_rw [PowerSeries.smul_eq_C_mul] at hsum
    rw [hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ k)]
    have h0 : ∀ j : ℕ, PowerSeries.coeff k
        (PowerSeries.C (w (i + 1) ^ (j + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
        0 := fun j ↦ by
      rw [PowerSeries.coeff_C_mul_X_pow]; exact ite_eq_right_iff.mpr fun h ↦ by nlinarith
    simp_rw [h0, tsum_zero]
  rw [PowerSeries.tprod_mul_tprod hf hg]
  have hfac : ∀ i : ℕ,
      ((1 : ℤ⟦X⟧) - PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1)) *
        (1 + ∑' j : ℕ,
          PowerSeries.C (w (i + 1) ^ (j + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) =
        1 := by
    intro i
    set u : ℤ⟦X⟧ := PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1)
    have hu : PowerSeries.constantCoeff u = 0 := by simp [u]
    have hpow : ∀ j : ℕ,
        PowerSeries.C (w (i + 1) ^ (j + 1)) * (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) =
          u ^ (j + 1) := fun j ↦ by rw [mul_pow, ← map_pow, ← pow_mul]
    have htsum : (1 : ℤ⟦X⟧) + ∑' j : ℕ, u ^ (j + 1) = ∑' j : ℕ, u ^ j := by
      rw [(PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hu).tsum_eq_zero_add,
        pow_zero]
    simp_rw [hpow]; rw [htsum]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hu
  simp_rw [hfac, tprod_one]

private theorem tprod_mod_five_eq (w : ℕ → ℤ) (hw : ∀ n, w n = w (n % 5)) (hw0 : w 0 = 0) :
    (∏' i : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1))) =
      qPochSeries (w 1) 1 5 * qPochSeries (w 2) 2 5 *
        qPochSeries (w 3) 3 5 * qPochSeries (w 4) 4 5 := by
  have hdvd : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
        ((1 : ℤ⟦X⟧) - PowerSeries.C (w (i + 1)) * PowerSeries.X ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (m := 5) (by decide) hdvd]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hpiece : ∀ r : ℕ, r < 4 →
      (∏' n : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (w (5 * n + r + 1)) *
        PowerSeries.X ^ (5 * n + r + 1))) = qPochSeries (w (r + 1)) (r + 1) 5 := by
    intro r _
    rw [qPochSeries_eq_tprod (w (r + 1)) (r + 1) (by decide)]
    congr 1; funext n
    have hidx : 5 * n + r + 1 = r + 1 + 5 * n := by omega
    have hmod : w (r + 1 + 5 * n) = w (r + 1) := by
      rw [hw (r + 1 + 5 * n), hw (r + 1), add_comm, Nat.mul_add_mod]
    rw [hidx, hmod]
  have h4 : (∏' n : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (w (5 * n + 4 + 1)) *
      PowerSeries.X ^ (5 * n + 4 + 1))) = 1 := by
    have h5 : ∀ n : ℕ, w (5 * n + 4 + 1) = 0 := fun n ↦ by
      rw [show 5 * n + 4 + 1 = 5 * (n + 1) by omega, hw, Nat.mul_mod_right, hw0]
    simp [h5]
  rw [hpiece 0 (by decide), hpiece 1 (by decide), hpiece 2 (by decide), hpiece 3 (by decide),
    h4, mul_one]

/-- Formal generating-function identity `X(q) * ∑ p_5(n) q^n = 1`. -/
theorem seriesX_mul_p5Series : seriesX * p5Series = 1 := by
  have hX : (∏' i : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (chi5 (i + 1)) * PowerSeries.X ^ (i + 1))) =
      seriesX := by
    rw [tprod_mod_five_eq chi5 chi5_mod_five chi5_zero, seriesX_def]; simp
  rw [← hX, p5Series_def]; exact tprod_one_sub_mul_partitionGenFun chi5

/-- Formal generating-function identity `Y(q) * ∑ p_5^\dagger(n) q^n = 1`. -/
theorem seriesY_mul_p5DagSeries : seriesY * p5DagSeries = 1 := by
  have hY : (∏' i : ℕ, ((1 : ℤ⟦X⟧) - PowerSeries.C (-chi5 (i + 1)) * PowerSeries.X ^ (i + 1))) =
      seriesY := by
    rw [tprod_mod_five_eq (fun n ↦ -chi5 n) (fun n ↦ by rw [chi5_mod_five]) (by simp),
      seriesY_def]; simp
  have h : p5DagSeries =
      PowerSeries.mk (fun n ↦ ∑ π : Nat.Partition n, (π.parts.map fun a ↦ -chi5 a).prod) := by
    ext n; rw [coeff_p5DagSeries, p5Dag_def, PowerSeries.coeff_mk]
    exact Finset.sum_congr rfl fun π _ ↦ negChi5Partition_eq_prod π
  rw [← hY, h]; exact tprod_one_sub_mul_partitionGenFun (fun a ↦ -chi5 a)

@[simp] theorem p5_zero : p5 0 = 1 := by
  rw [p5_def, Fintype.sum_unique]; simp [chi5Partition_def, Nat.Partition.partition_zero_parts]

@[simp] theorem p5Dag_zero : p5Dag 0 = 1 := by
  rw [p5Dag_def, Fintype.sum_unique]
  simp [negChi5Partition_def, chi5Partition_def, Nat.Partition.partition_zero_parts]

@[simp] theorem p5_one : p5 1 = 1 := by
  rw [p5_def, Fintype.sum_unique]; simp [chi5Partition_def, Nat.Partition.partition_one_parts]

@[simp] theorem p5Dag_one : p5Dag 1 = -1 := by
  rw [p5Dag_def, Fintype.sum_unique]
  simp [negChi5Partition_def, chi5Partition_def, Nat.Partition.partition_one_parts]

private lemma coeff_mul_one_sub_of_lt (f : ℤ⟦X⟧) (c : ℤ) {k m : ℕ} (h : k < m) :
    (f * (1 - PowerSeries.C c * PowerSeries.X ^ m)).coeff k = f.coeff k := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm f, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', ite_eq_right_iff.mpr (by omega), mul_zero, sub_zero]

private lemma coeff_qPochSeries_one_two (c : ℤ) {a : ℕ} (ha : 0 < a) :
    (qPochSeries c a 5).coeff 1 = (if a = 1 then -c else 0) ∧
      (qPochSeries c a 5).coeff 2 = (if a = 2 then -c else 0) := by
  constructor
  · rw [coeff_qPochSeries, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, coeff_mul_one_sub_of_lt _ c (by omega)]
    simp [PowerSeries.coeff_one]
    split_ifs <;> omega
  · rw [coeff_qPochSeries, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, coeff_mul_one_sub_of_lt _ c (by omega),
      coeff_mul_one_sub_of_lt _ c (by omega)]
    simp [PowerSeries.coeff_one]
    split_ifs <;> omega

@[simp] theorem p5_two : p5 2 = 0 := by
  have h1 := coeff_qPochSeries_one_two 1 (a := 1) (by decide)
  have h2 := coeff_qPochSeries_one_two (-1) (a := 2) (by decide)
  have h3 := coeff_qPochSeries_one_two (-1) (a := 3) (by decide)
  have h4 := coeff_qPochSeries_one_two 1 (a := 4) (by decide)
  have h := congrArg (PowerSeries.coeff 2) seriesX_mul_p5Series
  rw [seriesX_def] at h
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, coeff_p5Series,
    p5_zero, p5_one, PowerSeries.coeff_one] at h
  norm_num at h; omega

@[simp] theorem p5Dag_two : p5Dag 2 = 2 := by
  have h1 := coeff_qPochSeries_one_two (-1) (a := 1) (by decide)
  have h2 := coeff_qPochSeries_one_two 1 (a := 2) (by decide)
  have h3 := coeff_qPochSeries_one_two 1 (a := 3) (by decide)
  have h4 := coeff_qPochSeries_one_two (-1) (a := 4) (by decide)
  have h := congrArg (PowerSeries.coeff 2) seriesY_mul_p5DagSeries
  rw [seriesY_def] at h
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, coeff_p5DagSeries,
    p5Dag_zero, p5Dag_one, PowerSeries.coeff_one] at h
  norm_num at h; omega

/-- Key product relation `X(q) Y(q) \varphi_{10}(q) = \varphi_2(q)`. -/
theorem seriesX_mul_seriesY : seriesX * seriesY * phiSeries 10 = phiSeries 2 := by
  have h1 := qPochSeries_mul_neg 1 1 (d := 5) (by decide)
  have h2 := qPochSeries_mul_neg 1 2 (d := 5) (by decide)
  have h3 := qPochSeries_mul_neg 1 3 (d := 5) (by decide)
  have h4 := qPochSeries_mul_neg 1 4 (d := 5) (by decide)
  have hsplit := qPochSeries_split_five 1 2 (d := 2) (by decide)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hsplit
  norm_num at h1 h2 h3 h4 hsplit
  rw [phiSeries_def, phiSeries_def, hsplit]
  calc seriesX * seriesY * qPochSeries 1 10 10
      = (qPochSeries 1 1 5 * qPochSeries (-1) 1 5) *
        (qPochSeries 1 2 5 * qPochSeries (-1) 2 5) *
        (qPochSeries 1 3 5 * qPochSeries (-1) 3 5) *
        (qPochSeries 1 4 5 * qPochSeries (-1) 4 5) * qPochSeries 1 10 10 := by
          rw [seriesX_def, seriesY_def]; ring
    _ = qPochSeries 1 2 10 * qPochSeries 1 4 10 * qPochSeries 1 6 10 *
          qPochSeries 1 8 10 * qPochSeries 1 10 10 := by rw [h1, h2, h3, h4]

/-- Relation `p5Series * \varphi_2 = Y * \varphi_{10}`. -/
theorem p5Series_mul_phi2 : p5Series * phiSeries 2 = seriesY * phiSeries 10 := by
  calc p5Series * phiSeries 2
      = p5Series * (seriesX * seriesY * phiSeries 10) := by rw [← seriesX_mul_seriesY]
    _ = (seriesX * p5Series) * (seriesY * phiSeries 10) := by ring
    _ = seriesY * phiSeries 10 := by rw [seriesX_mul_p5Series, one_mul]

/-- Relation `p5DagSeries * \varphi_2 = X * \varphi_{10}`. -/
theorem p5DagSeries_mul_phi2 : p5DagSeries * phiSeries 2 = seriesX * phiSeries 10 := by
  calc p5DagSeries * phiSeries 2
      = p5DagSeries * (seriesX * seriesY * phiSeries 10) := by rw [← seriesX_mul_seriesY]
    _ = (seriesY * p5DagSeries) * (seriesX * phiSeries 10) := by ring
    _ = seriesX * phiSeries 10 := by rw [seriesY_mul_p5DagSeries, one_mul]

/-- Relation `X(q) = (q^4, q^6; q^{10})_∞ R(q)`. -/
theorem seriesX_eq_rogersR :
    seriesX = qPochSeries 1 4 10 * qPochSeries 1 6 10 * rogersR := by
  have hd : qPochSeries 1 2 5 * qPochSeries 1 3 5 ≠ 0 :=
    ((isUnit_qPochSeries 1 (by decide) (by decide)).mul
      (isUnit_qPochSeries 1 (by decide) (by decide))).ne_zero
  apply mul_right_cancel₀ hd
  have h2 := qPochSeries_mul_neg 1 2 (d := 5) (by decide)
  have h3 := qPochSeries_mul_neg 1 3 (d := 5) (by decide)
  norm_num at h2 h3
  calc seriesX * (qPochSeries 1 2 5 * qPochSeries 1 3 5)
      = (qPochSeries 1 2 5 * qPochSeries (-1) 2 5) *
        (qPochSeries 1 3 5 * qPochSeries (-1) 3 5) *
        (qPochSeries 1 1 5 * qPochSeries 1 4 5) := by rw [seriesX_def]; ring
    _ = qPochSeries 1 4 10 * qPochSeries 1 6 10 *
          (qPochSeries 1 1 5 * qPochSeries 1 4 5) := by rw [h2, h3]
    _ = qPochSeries 1 4 10 * qPochSeries 1 6 10 * rogersR *
          (qPochSeries 1 2 5 * qPochSeries 1 3 5) := by
          rw [mul_assoc (qPochSeries 1 4 10 * qPochSeries 1 6 10), rogersR_mul_denom]

/-- Relation `Y(q) = (q^2, q^8; q^{10})_∞ R(q)^{-1}`. -/
theorem seriesY_eq_rogersRInv :
    seriesY = qPochSeries 1 2 10 * qPochSeries 1 8 10 * rogersRInv := by
  have hd : qPochSeries 1 1 5 * qPochSeries 1 4 5 ≠ 0 :=
    ((isUnit_qPochSeries 1 (by decide) (by decide)).mul
      (isUnit_qPochSeries 1 (by decide) (by decide))).ne_zero
  apply mul_right_cancel₀ hd
  have h1 := qPochSeries_mul_neg 1 1 (d := 5) (by decide)
  have h4 := qPochSeries_mul_neg 1 4 (d := 5) (by decide)
  norm_num at h1 h4
  calc seriesY * (qPochSeries 1 1 5 * qPochSeries 1 4 5)
      = (qPochSeries 1 1 5 * qPochSeries (-1) 1 5) *
        (qPochSeries 1 4 5 * qPochSeries (-1) 4 5) *
        (qPochSeries 1 2 5 * qPochSeries 1 3 5) := by rw [seriesY_def]; ring
    _ = qPochSeries 1 2 10 * qPochSeries 1 8 10 *
          (qPochSeries 1 2 5 * qPochSeries 1 3 5) := by rw [h1, h4]
    _ = qPochSeries 1 2 10 * qPochSeries 1 8 10 * rogersRInv *
          (qPochSeries 1 1 5 * qPochSeries 1 4 5) := by
          rw [mul_assoc (qPochSeries 1 2 10 * qPochSeries 1 8 10), rogersRInv_mul_denom]

/-- Factorization `X \varphi_{10}^4 = u_1 u_2^\dagger u_3^\dagger u_4`. -/
theorem seriesX_mul_phi10_pow_four :
    seriesX * phiSeries 10 ^ 4 = uSeries 1 * uDagSeries 2 * uDagSeries 3 * uSeries 4 := by
  have s1 := qPochSeries_split_two 1 1 (d := 5) (by decide)
  have s2 := qPochSeries_split_two (-1) 2 (d := 5) (by decide)
  have s3 := qPochSeries_split_two (-1) 3 (d := 5) (by decide)
  have s4 := qPochSeries_split_two 1 4 (d := 5) (by decide)
  rw [seriesX_def, s1, s2, s3, s4, uSeries_def, uDagSeries_def, uDagSeries_def, uSeries_def]
  norm_num; ring

/-- Factorization `Y \varphi_{10}^4 = u_1^\dagger u_2 u_3 u_4^\dagger`. -/
theorem seriesY_mul_phi10_pow_four :
    seriesY * phiSeries 10 ^ 4 = uDagSeries 1 * uSeries 2 * uSeries 3 * uDagSeries 4 := by
  have s1 := qPochSeries_split_two (-1) 1 (d := 5) (by decide)
  have s2 := qPochSeries_split_two 1 2 (d := 5) (by decide)
  have s3 := qPochSeries_split_two 1 3 (d := 5) (by decide)
  have s4 := qPochSeries_split_two (-1) 4 (d := 5) (by decide)
  rw [seriesY_def, s1, s2, s3, s4, uDagSeries_def, uSeries_def, uSeries_def, uDagSeries_def]
  norm_num; ring

/-- Relation `\mathcal{R} U_2 U_3 = U_1 U_4`. -/
theorem rogersR10_mul_U2_U3 :
    rogersR10 * (USeries 2 * USeries 3) = USeries 1 * USeries 4 := by
  have s1 := qPochSeries_split_two 1 1 (d := 5) (by decide)
  have s2 := qPochSeries_split_two 1 2 (d := 5) (by decide)
  have s3 := qPochSeries_split_two 1 3 (d := 5) (by decide)
  have s4 := qPochSeries_split_two 1 4 (d := 5) (by decide)
  have hu : rogersR * (uSeries 2 * uSeries 3) = uSeries 1 * uSeries 4 := by
    have h23 : uSeries 2 * uSeries 3 =
        (qPochSeries 1 2 5 * qPochSeries 1 3 5) * phiSeries 10 ^ 2 := by
      rw [uSeries_def, uSeries_def, s2, s3]; norm_num; ring
    have h14 : uSeries 1 * uSeries 4 =
        (qPochSeries 1 1 5 * qPochSeries 1 4 5) * phiSeries 10 ^ 2 := by
      rw [uSeries_def, uSeries_def, s1, s4]; norm_num; ring
    rw [h23, h14, ← mul_assoc, rogersR_mul_denom]
  simpa only [rogersR10_def, USeries_def, map_mul] using
    congrArg (PowerSeries.expand 10 (by decide)) hu

/-- Identity `U_0 = \Phi = \varphi_{50}^2 / \varphi_{100}`. -/
theorem USeries_zero_eq_phiFactor : USeries 0 = phiFactor := by
  have hs := qPochSeries_split_two 1 5 (d := 5) (by decide)
  have hu0 : uSeries 0 * phiSeries 10 = phiSeries 5 ^ 2 := by
    rw [uSeries_def, phiSeries_def, phiSeries_def, hs]; norm_num; ring
  have hU0 : USeries 0 * phiSeries 100 = phiSeries 50 ^ 2 := by
    have h := congrArg (PowerSeries.expand 10 (by decide)) hu0
    rw [map_mul, map_pow, ← USeries_def, phiSeries_expand (m := 10) (k := 10) (by decide)
      (by decide), phiSeries_expand (m := 5) (k := 10) (by decide) (by decide)] at h
    exact h
  apply mul_right_cancel₀ (isUnit_phiSeries (m := 100) (by decide)).ne_zero
  rw [hU0, phiFactor_mul_phi100]

@[simp] theorem USeries_five_eq_zero : USeries 5 = 0 := by
  rw [USeries_def, uSeries_def, Nat.sub_self, qPochSeries_one_zero, zero_mul, zero_mul, map_zero]

/-! ### Analytic `ℂ` carriers and formal-to-analytic convergence bridge -/

/-- Analytic Euler product `\varphi_m(q) = (q^m; q^m)_∞` on `ℂ`. -/
noncomputable def phiC (m : ℕ) (q : ℂ) : ℂ := TauCeti.qPochhammerInf (q ^ m) (q ^ m)

theorem phiC_def (m : ℕ) (q : ℂ) : phiC m q = TauCeti.qPochhammerInf (q ^ m) (q ^ m) := by rfl

/-- Analytic function `X(q) = (q, -q^2, -q^3, q^4; q^5)_∞` on `ℂ`. -/
noncomputable def XC (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 5) *
    TauCeti.qPochhammerInf (-q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)

theorem XC_def (q : ℂ) :
    XC q = TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 5) *
      TauCeti.qPochhammerInf (-q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) := by rfl

/-- Analytic function `Y(q) = (-q, q^2, q^3, -q^4; q^5)_∞` on `ℂ`. -/
noncomputable def YC (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (-q) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
    TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 5)

theorem YC_def (q : ℂ) :
    YC q = TauCeti.qPochhammerInf (-q) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 5) := by rfl

/-- Analytic Rogers–Ramanujan continued fraction `R(q)` on `ℂ`. -/
noncomputable def rogersRC (q : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)) /
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))

theorem rogersRC_def (q : ℂ) :
    rogersRC q = (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)) := by rfl

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochInf_ne_zero_pow {q : ℂ} (hq : ‖q‖ < 1) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    TauCeti.qPochhammerInf (q ^ a) (q ^ d) ≠ 0 ∧
      TauCeti.qPochhammerInf (-q ^ a) (q ^ d) ≠ 0 :=
  ⟨TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq hd) (norm_pow_lt_one hq ha),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq hd)
      (by simpa [norm_neg] using norm_pow_lt_one hq ha)⟩

theorem phiC_ne_zero {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) : phiC m q ≠ 0 :=
  (qPochInf_ne_zero_pow hq hm hm).1

theorem XC_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : XC q ≠ 0 := by
  rw [XC_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by simpa using (qPochInf_ne_zero_pow hq (a := 1) (d := 5) (by decide) (by decide)).1)
    (qPochInf_ne_zero_pow hq (a := 2) (d := 5) (by decide) (by decide)).2)
    (qPochInf_ne_zero_pow hq (a := 3) (d := 5) (by decide) (by decide)).2)
    (qPochInf_ne_zero_pow hq (a := 4) (d := 5) (by decide) (by decide)).1

theorem YC_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : YC q ≠ 0 := by
  rw [YC_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by simpa using (qPochInf_ne_zero_pow hq (a := 1) (d := 5) (by decide) (by decide)).2)
    (qPochInf_ne_zero_pow hq (a := 2) (d := 5) (by decide) (by decide)).1)
    (qPochInf_ne_zero_pow hq (a := 3) (d := 5) (by decide) (by decide)).1)
    (qPochInf_ne_zero_pow hq (a := 4) (d := 5) (by decide) (by decide)).2

theorem rogersRC_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : rogersRC q ≠ 0 := by
  rw [rogersRC_def]
  exact div_ne_zero
    (mul_ne_zero
      (by simpa using (qPochInf_ne_zero_pow hq (a := 1) (d := 5) (by decide) (by decide)).1)
      (qPochInf_ne_zero_pow hq (a := 4) (d := 5) (by decide) (by decide)).1)
    (mul_ne_zero
      (qPochInf_ne_zero_pow hq (a := 2) (d := 5) (by decide) (by decide)).1
      (qPochInf_ne_zero_pow hq (a := 3) (d := 5) (by decide) (by decide)).1)

private noncomputable def qPochPoly (c : ℤ) (a d N : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range N, (1 - Polynomial.C c * Polynomial.X ^ (a + d * k))

private lemma qPochPoly_succ (c : ℤ) (a d N : ℕ) :
    qPochPoly c a d (N + 1) =
      qPochPoly c a d N * (1 - Polynomial.C c * Polynomial.X ^ (a + d * N)) :=
  Finset.prod_range_succ _ N

private lemma qPochPoly_coeff_eq_series (c : ℤ) (a : ℕ) {d : ℕ} (hd : 0 < d)
    {n N : ℕ} (hN : n < N) :
    (qPochPoly c a d N).coeff n = (qPochSeries c a d).coeff n := by
  have hbase : (qPochPoly c a d (n + 1)).coeff n = (qPochSeries c a d).coeff n := by
    rw [coeff_qPochSeries, ← Polynomial.coeff_coe (qPochPoly c a d (n + 1)) n]
    congr 1; rw [qPochPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_sub, map_one, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [← hbase]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN; clear hN
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, qPochPoly_succ, mul_sub, mul_one,
      Polynomial.coeff_sub, ← mul_assoc, mul_comm (qPochPoly c a d (n + 1 + m)), mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
      ite_eq_right_iff.mpr (by intro h; nlinarith), mul_zero, sub_zero]
    exact ih

private lemma qPochPoly_nonneg (c : ℤ) (hc : 0 ≤ c) (a d N n : ℕ) :
    0 ≤ (qPochPoly (-c) a d N).coeff n := by
  induction N generalizing n with
  | zero => simp [qPochPoly, Polynomial.coeff_one]; split_ifs <;> omega
  | succ N ih =>
    rw [qPochPoly_succ, map_neg, neg_mul, sub_neg_eq_add, mul_add, mul_one, Polynomial.coeff_add,
      ← mul_assoc, mul_comm (qPochPoly (-c) a d N), mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact add_nonneg (ih n) (mul_nonneg hc (ih _))
    · linarith [ih n]

private lemma qPochPoly_mono (c : ℤ) (hc : 0 ≤ c) (a d : ℕ) {M N : ℕ} (hMN : M ≤ N) (n : ℕ) :
    (qPochPoly (-c) a d M).coeff n ≤ (qPochPoly (-c) a d N).coeff n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN; clear hMN
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    rw [← Nat.add_assoc, qPochPoly_succ, map_neg, neg_mul, sub_neg_eq_add, mul_add, mul_one,
      Polynomial.coeff_add, ← mul_assoc, mul_comm (qPochPoly (-c) a d (M + k)), mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    split_ifs
    · linarith [mul_nonneg hc (qPochPoly_nonneg c hc a d (M + k) (n - (a + d * (M + k))))]
    · linarith

private lemma abs_qPochPoly_le (c : ℤ) (a d N n : ℕ) :
    |(qPochPoly c a d N).coeff n| ≤ (qPochPoly (-|c|) a d N).coeff n := by
  induction N generalizing n with
  | zero => simp [qPochPoly, Polynomial.coeff_one]; split_ifs <;> simp
  | succ N ih =>
    rw [qPochPoly_succ, qPochPoly_succ, map_neg, neg_mul, sub_neg_eq_add, mul_sub, mul_one,
      mul_add, mul_one, Polynomial.coeff_sub, Polynomial.coeff_add, ← mul_assoc,
      mul_comm (qPochPoly c a d N), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow',
      ← mul_assoc, mul_comm (qPochPoly (-|c|) a d N), mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · calc |(qPochPoly c a d N).coeff n - c * (qPochPoly c a d N).coeff (n - (a + d * N))|
          ≤ |(qPochPoly c a d N).coeff n| +
              |c| * |(qPochPoly c a d N).coeff (n - (a + d * N))| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (qPochPoly (-|c|) a d N).coeff n +
              |c| * (qPochPoly (-|c|) a d N).coeff (n - (a + d * N)) :=
            add_le_add (ih n) (mul_le_mul_of_nonneg_left (ih _) (abs_nonneg c))
    · simpa using ih n

private lemma aeval_qPochPoly {𝕜 : Type*} [CommRing 𝕜] [Algebra ℤ 𝕜]
    (c : ℤ) (a d N : ℕ) (q : 𝕜) :
    Polynomial.aeval q (qPochPoly c a d N) = TauCeti.qPochhammer ((c : 𝕜) * q ^ a) (q ^ d) N := by
  rw [qPochPoly, map_prod, TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
    ← pow_mul, mul_assoc, ← pow_add]

private lemma aeval_qPochPoly_real_le_inf (c : ℤ) (hc : 0 ≤ c) (a : ℕ) {d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    Polynomial.aeval r (qPochPoly (-c) a d N) ≤
      TauCeti.qPochhammerInf (-(c : ℝ) * r ^ a) (r ^ d) := by
  have hrd : ‖r ^ d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 d)]
    exact pow_lt_one₀ hr0 hr1 hd.ne'
  have hmono : Monotone fun K ↦ TauCeti.qPochhammer (-(c : ℝ) * r ^ a) (r ^ d) K := by
    refine monotone_nat_of_le_succ fun K ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hpos : 0 ≤ TauCeti.qPochhammer (-(c : ℝ) * r ^ a) (r ^ d) K := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      linarith [show 0 ≤ (c : ℝ) * r ^ a * (r ^ d) ^ k by positivity]
    nlinarith [show 0 ≤ (c : ℝ) * r ^ a * (r ^ d) ^ K by positivity]
  rw [aeval_qPochPoly]
  simpa only [Int.cast_neg] using
    hmono.ge_of_tendsto (TauCeti.tendsto_qPochhammer (a := -(c : ℝ) * r ^ a) hrd) N

private lemma sum_range_qPochPoly_le_inf (c : ℤ) (hc : 0 ≤ c) (a : ℕ) {d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((qPochPoly (-c) a d N).coeff n : ℝ) * r ^ n) ≤
      TauCeti.qPochhammerInf (-(c : ℝ) * r ^ a) (r ^ d) := by
  set D := max N ((qPochPoly (-c) a d N).natDegree + 1)
  calc ∑ n ∈ Finset.range N, ((qPochPoly (-c) a d N).coeff n : ℝ) * r ^ n
      ≤ ∑ n ∈ Finset.range D, ((qPochPoly (-c) a d N).coeff n : ℝ) * r ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          fun n _ _ ↦ mul_nonneg (by exact_mod_cast qPochPoly_nonneg c hc a d N n)
            (pow_nonneg hr0 n)
    _ = Polynomial.aeval r (qPochPoly (-c) a d N) := by
        rw [Polynomial.aeval_eq_sum_range' (n := D)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
        simp
    _ ≤ TauCeti.qPochhammerInf (-(c : ℝ) * r ^ a) (r ^ d) :=
        aeval_qPochPoly_real_le_inf c hc a hd hr0 hr1 N

/-- Absolute summability of `qPochSeries c a d` evaluated on the open unit disk. -/
theorem summable_norm_qPochSeries (c : ℤ) (a : ℕ) {d : ℕ} (hd : 0 < d)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((qPochSeries c a d).coeff n : ℂ) * q ^ n‖ := by
  refine summable_of_sum_range_le
    (c := TauCeti.qPochhammerInf (-(|c| : ℝ) * ‖q‖ ^ a) (‖q‖ ^ d))
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, ‖((qPochSeries c a d).coeff n : ℂ) * q ^ n‖
      ≤ ∑ n ∈ Finset.range N, ((qPochPoly (-|c|) a d N).coeff n : ℝ) * ‖q‖ ^ n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast,
          ← qPochPoly_coeff_eq_series c a hd (Finset.mem_range.mp hn)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_qPochPoly_le c a d N n)
          (pow_nonneg (norm_nonneg q) n)
    _ ≤ TauCeti.qPochhammerInf (-(|c| : ℝ) * ‖q‖ ^ a) (‖q‖ ^ d) := by
        simpa [Int.cast_abs] using
          sum_range_qPochPoly_le_inf |c| (abs_nonneg c) a hd (norm_nonneg q) hq N

/-- Formal-to-analytic evaluation bridge for `qPochSeries c a d` on the open unit disk. -/
theorem hasSum_qPochSeries (c : ℤ) (a : ℕ) {d : ℕ} (hd : 0 < d)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((qPochSeries c a d).coeff n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf ((c : ℂ) * q ^ a) (q ^ d)) := by
  set r : ℝ := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hsum := (summable_norm_qPochSeries c a hd hq).of_norm
  have hMsum : Summable fun n : ℕ ↦ ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n := by
    have h := summable_norm_qPochSeries (-|c|) a hd (q := (r : ℂ)) (by simpa [r] using hq)
    refine h.congr fun n ↦ ?_
    have hnn : 0 ≤ (qPochSeries (-|c|) a d).coeff n := by
      rw [← qPochPoly_coeff_eq_series (-|c|) a hd (Nat.lt_succ_self n)]
      exact qPochPoly_nonneg |c| (abs_nonneg c) a d (n + 1) n
    rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg hr0, abs_of_nonneg (by exact_mod_cast hnn)]
  set Q : ℝ := TauCeti.qPochhammerInf (-(|c| : ℝ) * r ^ a) (r ^ d)
  have hrd : ‖r ^ d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 d)]
    exact pow_lt_one₀ hr0 hq hd.ne'
  have hMtend : Filter.Tendsto (fun N ↦ Polynomial.aeval r (qPochPoly (-|c|) a d N))
      Filter.atTop (nhds Q) :=
    (TauCeti.tendsto_qPochhammer (a := -(|c| : ℝ) * r ^ a) hrd).congr fun N ↦ by
      rw [aeval_qPochPoly]; simp [Int.cast_abs]
  have hMQ : (∑' n : ℕ, ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n) = Q := by
    apply le_antisymm
    · refine le_of_tendsto hMsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
      have hcongr : ∑ n ∈ Finset.range N, ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n =
          ∑ n ∈ Finset.range N, ((qPochPoly (-|c|) a d N).coeff n : ℝ) * r ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [qPochPoly_coeff_eq_series (-|c|) a hd (Finset.mem_range.mp hn)]
      rw [hcongr]
      simpa [Q, Int.cast_abs] using
        sum_range_qPochPoly_le_inf |c| (abs_nonneg c) a hd hr0 hq N
    · refine le_of_tendsto hMtend (Filter.Eventually.of_forall fun N ↦ ?_)
      simp only [Polynomial.aeval_eq_sum_range, zsmul_eq_mul]
      calc ∑ n ∈ Finset.range ((qPochPoly (-|c|) a d N).natDegree + 1),
            ((qPochPoly (-|c|) a d N).coeff n : ℝ) * r ^ n
          ≤ ∑ n ∈ Finset.range ((qPochPoly (-|c|) a d N).natDegree + 1),
              ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
            rw [← qPochPoly_coeff_eq_series (-|c|) a hd (N := max (n + 1) N)
              (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))]
            exact_mod_cast qPochPoly_mono |c| (abs_nonneg c) a d (le_max_right _ _) n
        _ ≤ ∑' n : ℕ, ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n :=
            hMsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (by
              rw [← qPochPoly_coeff_eq_series (-|c|) a hd (Nat.lt_succ_self n)]
              exact_mod_cast qPochPoly_nonneg |c| (abs_nonneg c) a d (n + 1) n) (pow_nonneg hr0 n)
  have hdiff : Filter.Tendsto (fun N ↦ Polynomial.aeval q (qPochPoly c a d N) -
      ∑ n ∈ Finset.range N, ((qPochSeries c a d).coeff n : ℂ) * q ^ n)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [hMQ, sub_self] using hMtend.sub hMsum.hasSum.tendsto_sum_nat)
    set D := max N (max ((qPochPoly c a d N).natDegree + 1)
      ((qPochPoly (-|c|) a d N).natDegree + 1))
    have hP : Polynomial.aeval q (qPochPoly c a d N) =
        ∑ n ∈ Finset.range D, ((qPochPoly c a d N).coeff n : ℂ) * q ^ n := by
      rw [Polynomial.aeval_eq_sum_range' (n := D)
        (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (le_max_right _ _)))]; simp
    have hM : Polynomial.aeval r (qPochPoly (-|c|) a d N) =
        ∑ n ∈ Finset.range D, ((qPochPoly (-|c|) a d N).coeff n : ℝ) * r ^ n := by
      rw [Polynomial.aeval_eq_sum_range' (n := D)
        (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (le_max_right _ _)))]; simp
    have hND : N ≤ D := le_max_left _ _
    rw [hP, ← Finset.sum_range_add_sum_Ico _ hND]
    have hhead : ∑ n ∈ Finset.range N, ((qPochPoly c a d N).coeff n : ℂ) * q ^ n =
        ∑ n ∈ Finset.range N, ((qPochSeries c a d).coeff n : ℂ) * q ^ n :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [qPochPoly_coeff_eq_series c a hd (Finset.mem_range.mp hn)]
    rw [hhead, add_sub_cancel_left]
    calc ‖∑ n ∈ Finset.Ico N D, ((qPochPoly c a d N).coeff n : ℂ) * q ^ n‖
        ≤ ∑ n ∈ Finset.Ico N D, ‖((qPochPoly c a d N).coeff n : ℂ) * q ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico N D, ((qPochPoly (-|c|) a d N).coeff n : ℝ) * r ^ n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_qPochPoly_le c a d N n)
            (pow_nonneg hr0 n)
      _ = Polynomial.aeval r (qPochPoly (-|c|) a d N) -
            ∑ n ∈ Finset.range N, ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n := by
          have hMhead : ∑ n ∈ Finset.range N, ((qPochPoly (-|c|) a d N).coeff n : ℝ) * r ^ n =
              ∑ n ∈ Finset.range N, ((qPochSeries (-|c|) a d).coeff n : ℝ) * r ^ n :=
            Finset.sum_congr rfl fun n hn ↦ by
              rw [qPochPoly_coeff_eq_series (-|c|) a hd (Finset.mem_range.mp hn)]
          rw [hM, ← Finset.sum_range_add_sum_Ico _ hND, hMhead, add_sub_cancel_left]
  have htend1 : Filter.Tendsto (fun N ↦ Polynomial.aeval q (qPochPoly c a d N)) Filter.atTop
      (nhds (∑' n : ℕ, ((qPochSeries c a d).coeff n : ℂ) * q ^ n)) := by
    simpa [zero_add] using hdiff.add hsum.hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun N ↦ Polynomial.aeval q (qPochPoly c a d N)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf ((c : ℂ) * q ^ a) (q ^ d))) :=
    (TauCeti.tendsto_qPochhammer (a := (c : ℂ) * q ^ a) (norm_pow_lt_one hq hd)).congr fun N ↦
      (aeval_qPochPoly c a d N q).symm
  rw [← tendsto_nhds_unique htend1 htend2]
  exact hsum.hasSum

/-- Cauchy-product norm summability for two formal power series over `ℤ⟦X⟧`. -/
theorem summable_norm_mul_series {F G : ℤ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hG : Summable fun n : ℕ ↦ ‖(G.coeff n : ℂ) * q ^ n‖) :
    Summable fun n : ℕ ↦ ‖((F * G).coeff n : ℂ) * q ^ n‖ := by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG).congr fun n ↦ ?_
  congr 1; rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Int.cast_mul]; ring

/-- Cauchy-product `HasSum` for two formal power series over `ℤ⟦X⟧`. -/
theorem hasSum_mul_series {F G : ℤ⟦X⟧} {q a b : ℂ}
    (hFn : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hGn : Summable fun n : ℕ ↦ ‖(G.coeff n : ℂ) * q ^ n‖)
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a)
    (hG : HasSum (fun n : ℕ ↦ (G.coeff n : ℂ) * q ^ n) b) :
    HasSum (fun n : ℕ ↦ ((F * G).coeff n : ℂ) * q ^ n) (a * b) := by
  have hprod := summable_norm_mul_series hFn hGn
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn
  rw [hF.tsum_eq, hG.tsum_eq] at htsum
  have hcongr : (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
      ((F.coeff kl.1 : ℂ) * q ^ kl.1) * ((G.coeff kl.2 : ℂ) * q ^ kl.2)) =
      fun n : ℕ ↦ ((F * G).coeff n : ℂ) * q ^ n := by
    funext n; rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, Int.cast_mul]; ring
  rw [hcongr] at htsum; rw [htsum]
  exact hprod.of_norm.hasSum

/-- Summability of norms for `seriesX` evaluated on the open unit disk. -/
theorem summable_norm_seriesX {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(seriesX.coeff n : ℂ) * q ^ n‖ := by
  rw [seriesX_def]
  exact summable_norm_mul_series
    (summable_norm_mul_series
      (summable_norm_mul_series
        (summable_norm_qPochSeries 1 1 (by decide) hq)
        (summable_norm_qPochSeries (-1) 2 (by decide) hq))
      (summable_norm_qPochSeries (-1) 3 (by decide) hq))
    (summable_norm_qPochSeries 1 4 (by decide) hq)

/-- Analytic evaluation of `seriesX` as `XC q` on the open unit disk. -/
theorem hasSum_seriesX {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (seriesX.coeff n : ℂ) * q ^ n) (XC q) := by
  have s1 := summable_norm_qPochSeries 1 1 (d := 5) (by decide) hq
  have s2 := summable_norm_qPochSeries (-1) 2 (d := 5) (by decide) hq
  have s3 := summable_norm_qPochSeries (-1) 3 (d := 5) (by decide) hq
  have s4 := summable_norm_qPochSeries 1 4 (d := 5) (by decide) hq
  have h12 := hasSum_mul_series s1 s2 (hasSum_qPochSeries 1 1 (by decide) hq)
    (hasSum_qPochSeries (-1) 2 (by decide) hq)
  have h123 := hasSum_mul_series (summable_norm_mul_series s1 s2) s3 h12
    (hasSum_qPochSeries (-1) 3 (by decide) hq)
  have h1234 := hasSum_mul_series (summable_norm_mul_series (summable_norm_mul_series s1 s2) s3) s4
    h123 (hasSum_qPochSeries 1 4 (by decide) hq)
  simpa [seriesX_def, XC_def] using h1234

/-- Summability of norms for `seriesY` evaluated on the open unit disk. -/
theorem summable_norm_seriesY {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(seriesY.coeff n : ℂ) * q ^ n‖ := by
  rw [seriesY_def]
  exact summable_norm_mul_series
    (summable_norm_mul_series
      (summable_norm_mul_series
        (summable_norm_qPochSeries (-1) 1 (by decide) hq)
        (summable_norm_qPochSeries 1 2 (by decide) hq))
      (summable_norm_qPochSeries 1 3 (by decide) hq))
    (summable_norm_qPochSeries (-1) 4 (by decide) hq)

/-- Analytic evaluation of `seriesY` as `YC q` on the open unit disk. -/
theorem hasSum_seriesY {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (seriesY.coeff n : ℂ) * q ^ n) (YC q) := by
  have s1 := summable_norm_qPochSeries (-1) 1 (d := 5) (by decide) hq
  have s2 := summable_norm_qPochSeries 1 2 (d := 5) (by decide) hq
  have s3 := summable_norm_qPochSeries 1 3 (d := 5) (by decide) hq
  have s4 := summable_norm_qPochSeries (-1) 4 (d := 5) (by decide) hq
  have h12 := hasSum_mul_series s1 s2 (hasSum_qPochSeries (-1) 1 (by decide) hq)
    (hasSum_qPochSeries 1 2 (by decide) hq)
  have h123 := hasSum_mul_series (summable_norm_mul_series s1 s2) s3 h12
    (hasSum_qPochSeries 1 3 (by decide) hq)
  have h1234 := hasSum_mul_series (summable_norm_mul_series (summable_norm_mul_series s1 s2) s3) s4
    h123 (hasSum_qPochSeries (-1) 4 (by decide) hq)
  simpa [seriesY_def, YC_def] using h1234

/-- Absolute summability of `phiSeries m` evaluated on the open unit disk. -/
theorem summable_norm_phiSeries {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((phiSeries m).coeff n : ℂ) * q ^ n‖ := by
  rw [phiSeries_def]; exact summable_norm_qPochSeries 1 m hm hq

/-- Analytic evaluation of `phiSeries m` as `phiC m q` on the open unit disk. -/
theorem hasSum_phiSeries {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((phiSeries m).coeff n : ℂ) * q ^ n) (phiC m q) := by
  simpa [phiSeries_def, phiC_def] using hasSum_qPochSeries 1 m hm hq

/-- Uniqueness of formal integer power series whose analytic sums agree on an open disk. -/
theorem eq_of_hasSum_eq_on_ball {F G : ℤ⟦X⟧} {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ q : ℂ, ‖q‖ < r → HasSum (fun n ↦ (F.coeff n : ℂ) * q ^ n) (f q))
    (hG : ∀ q : ℂ, ‖q‖ < r → HasSum (fun n ↦ (G.coeff n : ℂ) * q ^ n) (g q))
    (hfg : ∀ q : ℂ, ‖q‖ < r → f q = g q) : F = G := by
  set r₀ : NNReal := ⟨r / 2, by linarith⟩
  have hr₀_pos : (0 : NNReal) < r₀ := by exact_mod_cast half_pos hr
  have hr₀_lt : (r₀ : ℝ) < r := half_lt_self hr
  have hball : ∀ {H : ℤ⟦X⟧} {h : ℂ → ℂ},
      (∀ q : ℂ, ‖q‖ < r → HasSum (fun n ↦ (H.coeff n : ℂ) * q ^ n) (h q)) →
      HasFPowerSeriesOnBall h
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (H.coeff n : ℂ)) 0 r₀ := by
    intro H h hH
    refine ⟨?_, ENNReal.coe_pos.mpr hr₀_pos, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
      have hr₀c : ‖(r₀ : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg]; exact hr₀_lt
      have hs₀ := (hH (r₀ : ℂ) hr₀c).summable.tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop] at hs₀
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_zero,
        Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg] using hs₀.norm
    · intro y hy
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm,
        ENNReal.coe_lt_coe] at hy
      have hy' : ‖y‖ < r := (NNReal.coe_lt_coe.mpr hy).trans hr₀_lt
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
        hH y hy'
  have hev : ∀ᶠ z : ℂ in nhds 0, f z = g z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz ↦
      hfg z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have heq := (hball hF).hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hball hG).hasFPowerSeriesAt hev
  ext n
  have hn := congrArg (fun p ↦ p.coeff n) heq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hn
  exact Int.cast_injective hn

private lemma sum_count_mul_eq_sum (s : Multiset ℕ) :
    ∑ k ∈ s.toFinset, s.count k * k = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ ha) id, Or.inr⟩
      rw [hfin, Multiset.sum_cons, ← ih,
        ← Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr ha),
        ← Finset.add_sum_erase s.toFinset (fun k ↦ s.count k * k) (Multiset.mem_toFinset.mpr ha)]
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * x =
          ∑ x ∈ s.toFinset.erase a, s.count x * x :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]; ring
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp [Multiset.mem_toFinset]
      rw [hfin, Finset.sum_insert (by simpa using ha), Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, one_mul, Multiset.sum_cons, ← ih]
      congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha (Multiset.mem_toFinset.mp hx))]

private theorem summable_card_partition_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * r ^ n := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hpos_inf : 0 < TauCeti.qPochhammerInf r r :=
    lt_of_le_of_ne
      (ge_of_tendsto (TauCeti.tendsto_qPochhammer (a := r) hrnorm)
        (Filter.Eventually.of_forall fun N ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le N).le))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hrnorm hrnorm).symm
  have hinf_le : ∀ N : ℕ, TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r N := fun N ↦
    (antitone_nat_of_succ_le fun K ↦ by
      rw [TauCeti.qPochhammer_succ]
      nlinarith [(TauCeti.qPochhammer_pos hr1 hr0 hr1.le K).le,
        mul_nonneg hr0 (pow_nonneg hr0 K)]).le_of_tendsto
      (TauCeti.tendsto_qPochhammer (a := r) hrnorm) N
  refine summable_of_sum_range_le (c := (TauCeti.qPochhammerInf r r)⁻¹)
    (fun _ ↦ by positivity) fun N ↦ ?_
  have hprod_le :
      (∏ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range N, (r ^ k) ^ m) ≤
        (TauCeti.qPochhammerInf r r)⁻¹ := by
    have hstep :
        (∏ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range N, (r ^ k) ^ m) ≤
          ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ := by
      gcongr with k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hrk : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
      have hgeom : ((r ^ k) ^ N - 1) / (r ^ k - 1) = (1 - (r ^ k) ^ N) / (1 - r ^ k) := by
        rw [← neg_div_neg_eq]; ring
      rw [geom_sum_eq hrk.ne N, hgeom, div_eq_mul_inv]
      have hinv : 0 ≤ (1 - r ^ k)⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith [pow_nonneg (pow_nonneg hr0 k) N]
    have hpoch : ∏ k ∈ Finset.Icc 1 N, (1 - r ^ k)⁻¹ = (TauCeti.qPochhammer r r N)⁻¹ := by
      rw [Finset.prod_inv_distrib, TauCeti.qPochhammer_def]
      congr 1
      refine Finset.prod_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
          by omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; rw [← pow_succ', Nat.sub_add_cancel hk.1])
    exact hstep.trans (hpoch ▸ inv_anti₀ hpos_inf (hinf_le N))
  let ι := Σ n : Fin N, Nat.Partition n.1
  let emb : ι → (Finset.Icc 1 N → Fin N) := fun ⟨n, π⟩ k ↦
    ⟨π.parts.count k.1, by
      have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      have hrep : Multiset.replicate (π.parts.count k.1) k.1 ≤ π.parts := by
        rw [Multiset.le_iff_count]
        intro a; rw [Multiset.count_replicate]; split_ifs with h
        · subst h; exact le_rfl
        · exact Nat.zero_le _
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hrep
      have hle : π.parts.count k.1 * k.1 ≤ n.1 :=
        calc π.parts.count k.1 * k.1
            = (Multiset.replicate (π.parts.count k.1) k.1).sum := by simp
          _ ≤ (Multiset.replicate (π.parts.count k.1) k.1 + t).sum := by
              rw [Multiset.sum_add]; exact Nat.le_add_right _ _
          _ = π.parts.sum := by rw [← ht]
          _ = n.1 := π.parts_sum
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ hk1).trans hle) n.2⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨n₁, π₁⟩ ⟨n₂, π₂⟩ h
    have hparts : π₁.parts = π₂.parts := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        rw [Multiset.count_eq_zero.mpr fun h0 ↦ (π₁.parts_pos h0).ne' rfl,
          Multiset.count_eq_zero.mpr fun h0 ↦ (π₂.parts_pos h0).ne' rfl]
      · by_cases hmN : m ≤ N
        · exact congrArg Fin.val (congrFun h ⟨m, Finset.mem_Icc.mpr ⟨by omega, hmN⟩⟩)
        · rw [Multiset.count_eq_zero.mpr fun hm ↦ hmN ((π₁.le_of_mem_parts hm).trans n₁.2.le),
            Multiset.count_eq_zero.mpr fun hm ↦ hmN ((π₂.le_of_mem_parts hm).trans n₂.2.le)]
    have hn : n₁ = n₂ := Fin.ext (by rw [← π₁.parts_sum, ← π₂.parts_sum, hparts])
    subst hn; congr 1; exact Nat.Partition.ext hparts
  have hval : ∀ x : ι, (∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (emb x k).1) = r ^ x.1.1 := by
    intro ⟨n, π⟩
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsub : π.parts.toFinset ⊆ Finset.Icc 1 N := fun a ha ↦
      Finset.mem_Icc.mpr ⟨π.parts_pos (Multiset.mem_toFinset.mp ha),
        (π.le_of_mem_parts (Multiset.mem_toFinset.mp ha)).trans n.2.le⟩
    calc ∑ k : Finset.Icc 1 N, k.1 * π.parts.count k.1
        = ∑ k ∈ Finset.Icc 1 N, k * π.parts.count k :=
          Finset.sum_coe_sort (Finset.Icc 1 N) (fun k ↦ k * π.parts.count k)
      _ = ∑ k ∈ π.parts.toFinset, k * π.parts.count k :=
          (Finset.sum_subset hsub fun a _ ha ↦ by
            rw [Multiset.count_eq_zero.mpr (by simpa using ha), mul_zero]).symm
      _ = ∑ k ∈ π.parts.toFinset, π.parts.count k * k :=
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = π.parts.sum := sum_count_mul_eq_sum π.parts
      _ = n.1 := π.parts_sum
  have h1 : (∑ n ∈ Finset.range N, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n) =
      ∑ x : ι, r ^ x.1.1 := by
    rw [Finset.sum_range, Fintype.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have h2 : (∏ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range N, (r ^ k) ^ m) =
      ∑ f : Finset.Icc 1 N → Fin N, ∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (f k).1 := by
    rw [← Finset.prod_coe_sort (Finset.Icc 1 N) (fun k ↦ ∑ m ∈ Finset.range N, (r ^ k) ^ m)]
    simp_rw [Finset.sum_range]; rw [Fintype.prod_sum]
  refine (le_trans ?_ hprod_le)
  rw [h1, h2]
  calc ∑ x : ι, r ^ x.1.1
      = ∑ x : ι, ∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (emb x k).1 :=
        Finset.sum_congr rfl fun x _ ↦ (hval x).symm
    _ = ∑ f ∈ Finset.univ.image emb, ∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (f k).1 :=
        (Finset.sum_image (f := fun f : Finset.Icc 1 N → Fin N ↦
          ∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (f k).1) fun a _ b _ hab ↦ hemb_inj hab).symm
    _ ≤ ∑ f : Finset.Icc 1 N → Fin N, ∏ k : Finset.Icc 1 N, (r ^ k.1) ^ (f k).1 :=
        Finset.sum_le_univ_sum_of_nonneg fun f ↦ Finset.prod_nonneg fun k _ ↦ by positivity

/-- Absolute summability of `∑ p_5(n) q^n` on the open unit disk. -/
theorem summable_norm_p5 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(p5 n : ℂ) * q ^ n‖ := by
  refine (summable_card_partition_mul_pow (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_p5_le_card n)
    (pow_nonneg (norm_nonneg q) n)

/-- Absolute summability of `∑ p_5^\dagger(n) q^n` on the open unit disk. -/
theorem summable_norm_p5Dag {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(p5Dag n : ℂ) * q ^ n‖ := by
  refine (summable_card_partition_mul_pow (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_p5Dag_le_card n)
    (pow_nonneg (norm_nonneg q) n)

private theorem hasSum_inv_of_mul_eq_one {F G : ℤ⟦X⟧} {q a : ℂ} (hFG : F * G = 1)
    (hFn : Summable fun n : ℕ ↦ ‖(F.coeff n : ℂ) * q ^ n‖)
    (hGn : Summable fun n : ℕ ↦ ‖(G.coeff n : ℂ) * q ^ n‖)
    (hF : HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * q ^ n) a) :
    HasSum (fun n : ℕ ↦ (G.coeff n : ℂ) * q ^ n) a⁻¹ := by
  have hG := hGn.of_norm
  have hmul := hasSum_mul_series hFn hGn hF hG.hasSum
  rw [hFG] at hmul
  have hone : HasSum (fun n : ℕ ↦ ((1 : ℤ⟦X⟧).coeff n : ℂ) * q ^ n) 1 := by
    have hfun : (fun n : ℕ ↦ ((1 : ℤ⟦X⟧).coeff n : ℂ) * q ^ n) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      funext n; rw [PowerSeries.coeff_one]; split_ifs <;> simp [*]
    rw [hfun]; exact hasSum_ite_eq 0 (1 : ℂ)
  have hinv : (∑' n : ℕ, (G.coeff n : ℂ) * q ^ n) = a⁻¹ :=
    eq_inv_of_mul_eq_one_right (hmul.unique hone)
  simpa [hinv] using hG.hasSum

/-- Analytic generating-function identity `∑_{n=0}^∞ p_5(n) q^n = X(q)^{-1}` for `‖q‖ < 1`. -/
theorem hasSum_p5 {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (p5 n : ℂ) * q ^ n) (XC q)⁻¹ := by
  simpa [coeff_p5Series] using hasSum_inv_of_mul_eq_one seriesX_mul_p5Series
    (summable_norm_seriesX hq) (by simpa [coeff_p5Series] using summable_norm_p5 hq)
    (hasSum_seriesX hq)

/-- Analytic generating-function identity `∑_{n=0}^∞ p_5^\dagger(n) q^n = Y(q)^{-1}` on the
open unit disk. -/
theorem hasSum_p5Dag {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (p5Dag n : ℂ) * q ^ n) (YC q)⁻¹ := by
  simpa [coeff_p5DagSeries] using hasSum_inv_of_mul_eq_one seriesY_mul_p5DagSeries
    (summable_norm_seriesY hq) (by simpa [coeff_p5DagSeries] using summable_norm_p5Dag hq)
    (hasSum_seriesY hq)

end Papers.arxiv_2401_07956
