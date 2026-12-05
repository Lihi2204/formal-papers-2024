module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "Fast
   ergodicity of rotations on the circle and stability of one-dimensional non-periodic Sturmian
   ground states", arXiv:2401.15736, https://arxiv.org/abs/2401.15736. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Algebraic.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# Badly approximable numbers, Liouville's bound, and fast ergodicity

This module formalizes Section 3 ("Badly approximable numbers and fast ergodicity") of
Głodkowski and Miȩkisz using canonical `Mathlib` and `TauCeti` carriers under standard Lean
axioms:

* `IsBadlyApproximableStrict` and its equivalence `isBadlyApproximableStrict_iff_tauCeti` with
  `TauCeti.BadlyApproximable`;
* `liouville_algebraic_degree_gt_one`: Liouville's Diophantine approximation inequality for
  algebraic numbers of minimal-polynomial degree greater than `1`, proved via
  `Liouville.exists_pos_real_of_irrational_root` and `TauCeti.primitiveMinpoly`;
* `badlyApproximable_fract_mem_Ioo` and `badlyApproximable_exists_nat_fract_mem_Ioo`: lower bounds
  on fractional parts of integer multiples of a badly approximable number;
* `ContainsOpenArc` and `fast_ergodicity_badlyApproximable`: fast ergodicity of circle rotations
  by badly approximable numbers on `AddCircle (1 : ℝ)`.
-/

public section

open Polynomial Set

namespace Papers.arxiv_2401_15736

/-! ### Badly approximable numbers -/

/-- A real number `φ` satisfies the strict badly approximable condition when there exists `c > 0`
such that `|φ - p / q| > c / q ^ 2` for every rational `p / q` with `0 < q`. -/
def IsBadlyApproximableStrict (φ : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |φ - (p : ℝ) / q|

/-- Quantified characterization of `IsBadlyApproximableStrict`. -/
@[simp]
theorem isBadlyApproximableStrict_iff (φ : ℝ) :
    IsBadlyApproximableStrict φ ↔
      ∃ c > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |φ - (p : ℝ) / q| :=
  Iff.rfl

/-- Definitional equality for `IsBadlyApproximableStrict`. -/
theorem isBadlyApproximableStrict_def :
    IsBadlyApproximableStrict = fun φ ↦
      ∃ c > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |φ - (p : ℝ) / q| := by
  funext φ
  exact propext (isBadlyApproximableStrict_iff φ)

/-- The strict badly approximable predicate is equivalent to `TauCeti.BadlyApproximable`. -/
theorem isBadlyApproximableStrict_iff_tauCeti (φ : ℝ) :
    IsBadlyApproximableStrict φ ↔ TauCeti.BadlyApproximable φ := by
  rw [isBadlyApproximableStrict_iff, TauCeti.badlyApproximable_iff_forall_ratCast]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun r ↦ ?_⟩, fun ⟨c, hc, h⟩ ↦ ⟨c / 2, by positivity, ?_⟩⟩
  · have hstrict := h r.num r.den r.den_pos
    rw [Rat.cast_def (K := ℝ) r]
    exact hstrict.le
  · intro p q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have hden : ((p : ℚ) / q).den ≤ q := by
      refine Nat.le_of_dvd hq ?_
      simpa [div_eq_mul_inv, Rat.inv_natCast_den_of_pos hq] using Rat.mul_den_dvd (p : ℚ) (q⁻¹)
    have hden_pos : (0 : ℝ) < ((p : ℚ) / q).den := by exact_mod_cast Rat.den_pos _
    have hrat := h ((p : ℚ) / q)
    push_cast at hrat
    have hhalf : (c / 2) / (q : ℝ) ^ 2 < c / (q : ℝ) ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have hle : c / (q : ℝ) ^ 2 ≤ c / (((p : ℚ) / q).den : ℝ) ^ 2 := by gcongr
    exact hhalf.trans_le (hle.trans hrat)

/-! ### Liouville's theorem -/

/-- A real number whose minimal polynomial over `ℚ` has degree greater than `1` is irrational. -/
private theorem irrational_of_one_lt_natDegree_minpoly {φ : ℝ}
    (h_deg : 1 < (minpoly ℚ φ).natDegree) : Irrational φ := by
  rintro ⟨r, rfl⟩
  have h1 := minpoly.natDegree_eq_one_iff.mpr ⟨r, eq_ratCast (algebraMap ℚ ℝ) r⟩
  omega

/-- **Liouville's theorem**: if `φ : ℝ` is algebraic over `ℚ` of degree `d > 1`, there exists
`c > 0` such that `|φ - p / q| > c / q ^ d` for every rational `p / q` with `0 < q`. -/
theorem liouville_algebraic_degree_gt_one {φ : ℝ} (h_alg : IsAlgebraic ℚ φ)
    (h_deg : 1 < (minpoly ℚ φ).natDegree) :
    ∃ c > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (minpoly ℚ φ).natDegree < |φ - (p : ℝ) / q| := by
  have hirr : Irrational φ := irrational_of_one_lt_natDegree_minpoly h_deg
  have hf_ne : TauCeti.primitiveMinpoly φ ≠ 0 := TauCeti.primitiveMinpoly_ne_zero φ
  have hf_root : Polynomial.eval φ
      (Polynomial.map (algebraMap ℤ ℝ) (TauCeti.primitiveMinpoly φ)) = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact TauCeti.aeval_primitiveMinpoly h_alg
  obtain ⟨A, hA, hAf⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf_ne hf_root
  refine ⟨A⁻¹ / 2, by positivity, fun p q hq ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq.ne'
  have key := hAf p b
  rw [TauCeti.natDegree_primitiveMinpoly] at key
  have hq_pos : (0 : ℝ) < (b + 1 : ℕ) := by exact_mod_cast Nat.succ_pos b
  have hpow_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) ^ (minpoly ℚ φ).natDegree := by positivity
  have hbound : A⁻¹ / ((b + 1 : ℕ) : ℝ) ^ (minpoly ℚ φ).natDegree ≤
      |φ - (p : ℝ) / (b + 1 : ℕ)| := by
    rw [div_le_iff₀ hpow_pos, inv_le_iff_one_le_mul₀ hA]
    push_cast at key ⊢
    linarith [key]
  have hstrict : (A⁻¹ / 2) / ((b + 1 : ℕ) : ℝ) ^ (minpoly ℚ φ).natDegree <
      A⁻¹ / ((b + 1 : ℕ) : ℝ) ^ (minpoly ℚ φ).natDegree :=
    div_lt_div_of_pos_right (by linarith [inv_pos.mpr hA]) hpow_pos
  exact hstrict.trans_le hbound

/-- Every real algebraic number of minimal-polynomial degree `2` is strictly badly
approximable. -/
theorem badlyApproximableStrict_of_natDegree_minpoly_eq_two {φ : ℝ}
    (h_deg : (minpoly ℚ φ).natDegree = 2) : IsBadlyApproximableStrict φ :=
  (isBadlyApproximableStrict_iff_tauCeti φ).mpr
    (TauCeti.badlyApproximable_of_natDegree_minpoly_eq_two h_deg)

/-! ### Fractional-part bounds for badly approximable numbers -/

/-- If `φ` is badly approximable, there exists `c > 0` such that
`fract (k * φ) ∈ (c / k, 1 - c / k)` for every positive integer `k`. -/
theorem badlyApproximable_fract_mem_Ioo {φ : ℝ} (hφ : TauCeti.BadlyApproximable φ) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 0 < k →
      Int.fract ((k : ℝ) * φ) ∈ Set.Ioo (c / k) (1 - c / k) := by
  obtain ⟨c, hc, h⟩ := (isBadlyApproximableStrict_iff_tauCeti φ).mpr hφ
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul : ∀ p : ℤ, c / k < |(k : ℝ) * φ - p| := by
    intro p
    have hmul' := mul_lt_mul_of_pos_left (h p k hk) hk_pos
    have hleft : (k : ℝ) * (c / (k : ℝ) ^ 2) = c / k := by field_simp
    have hright : (k : ℝ) * |φ - (p : ℝ) / k| = |(k : ℝ) * φ - p| := by
      rw [← abs_of_pos hk_pos, ← abs_mul, abs_of_pos hk_pos]
      congr 1
      field_simp
    linarith
  have hlo_eq : |(k : ℝ) * φ - (⌊(k : ℝ) * φ⌋ : ℤ)| = Int.fract ((k : ℝ) * φ) := by
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  have hhi_eq : |(k : ℝ) * φ - ((⌊(k : ℝ) * φ⌋ + 1 : ℤ) : ℝ)| =
      1 - Int.fract ((k : ℝ) * φ) := by
    have hfl : (⌊(k : ℝ) * φ⌋ : ℝ) + Int.fract ((k : ℝ) * φ) = (k : ℝ) * φ :=
      Int.floor_add_fract _
    have hsub : (k : ℝ) * φ - ((⌊(k : ℝ) * φ⌋ + 1 : ℤ) : ℝ) =
        -(1 - Int.fract ((k : ℝ) * φ)) := by
      push_cast
      linarith
    rw [hsub, abs_neg, abs_of_pos (sub_pos.mpr (Int.fract_lt_one _))]
  have hlo := hmul ⌊(k : ℝ) * φ⌋
  have hhi := hmul (⌊(k : ℝ) * φ⌋ + 1)
  rw [hlo_eq] at hlo
  rw [hhi_eq] at hhi
  exact ⟨hlo, by linarith⟩

/-- Integer-reciprocal form of `badlyApproximable_fract_mem_Ioo`: there exists `d > 0` such that
`fract (k * φ) ∈ (1 / (d * k), 1 - 1 / (d * k))` for every positive integer `k`. -/
theorem badlyApproximable_exists_nat_fract_mem_Ioo {φ : ℝ} (hφ : TauCeti.BadlyApproximable φ) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k →
      Int.fract ((k : ℝ) * φ) ∈ Set.Ioo (1 / ((d * k : ℕ) : ℝ)) (1 - 1 / ((d * k : ℕ) : ℝ)) := by
  obtain ⟨c, hc, h⟩ := badlyApproximable_fract_mem_Ioo hφ
  let d : ℕ := ⌈c⁻¹⌉₊
  have hd_pos : 0 < d := Nat.ceil_pos.mpr (inv_pos.mpr hc)
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hdc : 1 / (d : ℝ) ≤ c := by
    rw [one_div, inv_le_comm₀ hd_real hc]
    exact Nat.le_ceil c⁻¹
  refine ⟨d, hd_pos, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem := h k hk
  have hdiv : 1 / ((d * k : ℕ) : ℝ) ≤ c / k := by
    push_cast
    rw [← div_div]
    exact div_le_div_of_nonneg_right hdc hk_pos.le
  exact ⟨hdiv.trans_lt hmem.1, hmem.2.trans_le (sub_le_sub_left hdiv 1)⟩

/-! ### Fast ergodicity on the unit circle -/

/-- A subset `P ⊆ AddCircle (1 : ℝ)` contains an open arc of length `L` if there exists `a : ℝ`
whose open interval `(a, a + L)` projects into `P`. -/
def ContainsOpenArc (P : Set (AddCircle (1 : ℝ))) (L : ℝ) : Prop :=
  ∃ a : ℝ, ∀ t ∈ Set.Ioo a (a + L), (t : AddCircle (1 : ℝ)) ∈ P

/-- Quantified characterization of `ContainsOpenArc`. -/
@[simp]
theorem containsOpenArc_iff (P : Set (AddCircle (1 : ℝ))) (L : ℝ) :
    ContainsOpenArc P L ↔ ∃ a : ℝ, ∀ t : ℝ, a < t → t < a + L → (t : AddCircle (1 : ℝ)) ∈ P := by
  simp [ContainsOpenArc]

/-- Definitional equality for `ContainsOpenArc`. -/
theorem containsOpenArc_def :
    ContainsOpenArc = fun P L ↦
      ∃ a : ℝ, ∀ t ∈ Set.Ioo a (a + L), (t : AddCircle (1 : ℝ)) ∈ P := by
  funext P L
  exact propext (by simp [ContainsOpenArc])

/-- An open arc `(a, a + L)` projecting into `P` witnesses `ContainsOpenArc P L`. -/
theorem containsOpenArc_of_Ioo {P : Set (AddCircle (1 : ℝ))} {a L : ℝ}
    (h : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a (a + L) ⊆ P) :
    ContainsOpenArc P L :=
  ⟨a, fun _ ht ↦ h ⟨_, ht, rfl⟩⟩

/-- A left-closed arc `[a, a + L)` projecting into `P` witnesses `ContainsOpenArc P L`. -/
theorem containsOpenArc_of_Ico {P : Set (AddCircle (1 : ℝ))} {a L : ℝ}
    (h : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico a (a + L) ⊆ P) :
    ContainsOpenArc P L :=
  containsOpenArc_of_Ioo ((Set.image_mono Set.Ioo_subset_Ico_self).trans h)

/-- A right-closed arc `(a, a + L]` projecting into `P` witnesses `ContainsOpenArc P L`. -/
theorem containsOpenArc_of_Ioc {P : Set (AddCircle (1 : ℝ))} {a L : ℝ}
    (h : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc a (a + L) ⊆ P) :
    ContainsOpenArc P L :=
  containsOpenArc_of_Ioo ((Set.image_mono Set.Ioo_subset_Ioc_self).trans h)

/-- A closed arc `[a, a + L]` projecting into `P` witnesses `ContainsOpenArc P L`. -/
theorem containsOpenArc_of_Icc {P : Set (AddCircle (1 : ℝ))} {a L : ℝ}
    (h : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a (a + L) ⊆ P) :
    ContainsOpenArc P L :=
  containsOpenArc_of_Ioo ((Set.image_mono Set.Ioo_subset_Icc_self).trans h)

/-- Monotonicity of `ContainsOpenArc` in arc length. -/
theorem ContainsOpenArc.mono {P : Set (AddCircle (1 : ℝ))} {L L' : ℝ}
    (hLL' : L' ≤ L) (hP : ContainsOpenArc P L) : ContainsOpenArc P L' := by
  obtain ⟨a, ha⟩ := hP
  exact ⟨a, fun t ht ↦ ha t ⟨ht.1, ht.2.trans_le (add_le_add_right hLL' a)⟩⟩

/-- Monotonicity of `ContainsOpenArc` under set inclusion. -/
theorem ContainsOpenArc.subset {P Q : Set (AddCircle (1 : ℝ))} {L : ℝ}
    (hPQ : P ⊆ Q) (hP : ContainsOpenArc P L) : ContainsOpenArc Q L := by
  obtain ⟨a, ha⟩ := hP
  exact ⟨a, fun t ht ↦ hPQ (ha t ht)⟩

/-- For an irrational `φ` and positive step `k`, the rotation orbit `i ↦ x₀ + (i * k) • φ` on
`AddCircle (1 : ℝ)` is injective on `ℕ`. -/
theorem orbit_injective_of_irrational {φ : ℝ} (hφ : Irrational φ) {k : ℕ} (hk : 0 < k)
    (x₀ : AddCircle (1 : ℝ)) :
    Function.Injective (fun i : ℕ ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ))) := by
  intro i j hij
  have hdiff : (((((i : ℤ) - j) * k : ℤ) : ℝ) * φ : AddCircle (1 : ℝ)) = 0 := by
    have hij' : (i * k : ℕ) • (φ : AddCircle (1 : ℝ)) = (j * k : ℕ) • (φ : AddCircle (1 : ℝ)) :=
      add_left_cancel hij
    have hsub : ((i * k : ℕ) • (φ : AddCircle (1 : ℝ))) -
        ((j * k : ℕ) • (φ : AddCircle (1 : ℝ))) = 0 := sub_eq_zero.mpr hij'
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub] at hsub
    simpa [nsmul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, sub_mul] using hsub
  rw [AddCircle.coe_eq_zero_iff] at hdiff
  obtain ⟨m, hm⟩ := hdiff
  rw [zsmul_eq_mul, mul_one] at hm
  by_contra hne
  have hnz : ((i : ℤ) - j) * (k : ℤ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hne)) (Int.natCast_ne_zero.mpr hk.ne')
  have hrat : φ = (m : ℝ) / ((((i : ℤ) - j) * k : ℤ) : ℝ) := by
    have hnz_r : ((((i : ℤ) - j) * k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hnz
    exact eq_div_of_mul_eq hnz_r (by linarith)
  exact hφ.ne_rational m (((i : ℤ) - j) * k) hrat

/-- Fractional-part containment in `(1 / 2, 1)` implies projection membership in
`((↑) '' Set.Ioo (1 / 2) 1)`. -/
private theorem coe_mem_image_Ioo_of_fract {x : ℝ} (hx : Int.fract x ∈ Set.Ioo (1 / 2) 1) :
    (x : AddCircle (1 : ℝ)) ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (1 / 2) 1 := by
  refine ⟨Int.fract x, hx, ?_⟩
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-⌊x⌋, by rw [zsmul_eq_mul, mul_one, Int.cast_neg, Int.fract_sub_self]⟩

/-- Fractional-part invariance for points in `(1 / 2, 1) ∪ (3 / 2, 2)`. -/
private theorem fract_mem_Ioo_of_mem_Ioo_or {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2) 1 ∨ x ∈ Set.Ioo (3 / 2) 2) :
    Int.fract x ∈ Set.Ioo (1 / 2) 1 := by
  rcases hx with h1 | h2
  · rwa [Int.fract_eq_self.mpr ⟨by linarith [h1.1], h1.2⟩]
  · have hsub : x - 1 ∈ Set.Ioo (1 / 2) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rwa [← Int.fract_sub_one x, Int.fract_eq_self.mpr ⟨by linarith [hsub.1], hsub.2⟩]

/-- Elementary block-hit lemma: for `n ≥ 2`, `δ ∈ (1 / (n + 1), 1 / n)`, and any `y₀ : ℝ`,
among the `n + 1` consecutive steps `y₀ + j * δ` (`1 ≤ j ≤ n + 1`), at least `n / 2` have
fractional part in `(1 / 2, 1)`. -/
private theorem card_block_fract_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ_lo : 1 / ((n + 1 : ℕ) : ℝ) < δ) (hδ_hi : δ < 1 / (n : ℝ)) (y₀ : ℝ) :
    n / 2 ≤ ((Finset.Icc 1 (n + 1)).filter
      (fun j : ℕ ↦ Int.fract (y₀ + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ_pos : 0 < δ := (one_div_pos.mpr (by positivity : (0 : ℝ) < (n + 1 : ℕ))).trans hδ_lo
  have hnδ_lt : (n : ℝ) * δ < 1 := by
    have := mul_lt_mul_of_pos_left hδ_hi hn_pos
    rwa [mul_one_div_cancel hn_pos.ne'] at this
  have hn1δ_gt : 1 < ((n + 1 : ℕ) : ℝ) * δ := by
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have := mul_lt_mul_of_pos_left hδ_lo hpos
    rwa [mul_one_div_cancel hpos.ne'] at this
  have hmδ_half : ∀ m : ℕ, m < n / 2 → ((m + 1 : ℕ) : ℝ) * δ < 1 / 2 := by
    intro m hm
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have hm2 : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (m + 1) ≤ n)
      linarith
    have h1 : ((m + 1 : ℕ) : ℝ) * δ < ((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hδ_hi (by positivity)
    have h2 : ((m + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤ ((n : ℝ) / 2) * (1 / (n : ℝ)) := by gcongr
    have h3 : ((n : ℝ) / 2) * (1 / (n : ℝ)) = 1 / 2 := by field_simp [hn_pos.ne']
    linarith
  set y : ℝ := Int.fract y₀
  have hy0 : 0 ≤ y := Int.fract_nonneg y₀
  have hy1 : y < 1 := Int.fract_lt_one y₀
  simp_rw [show ∀ j : ℕ, Int.fract (y₀ + (j : ℝ) * δ) = Int.fract (y + (j : ℝ) * δ) from
    fun j ↦ (Int.fract_fract_add y₀ ((j : ℝ) * δ)).symm]
  set S : Finset ℕ := (Finset.Icc 1 (n + 1)).filter
    (fun j : ℕ ↦ Int.fract (y + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)
  by_cases hy_half : y ≤ 1 / 2
  · -- Subcase A: `0 ≤ y ≤ 1 / 2`; find first step `j₀` exceeding `1 / 2`.
    set T : Finset ℕ := (Finset.Icc 1 (n + 1)).filter (fun j : ℕ ↦ 1 / 2 < y + (j : ℝ) * δ)
    have hT_ne : T.Nonempty := ⟨n + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by push_cast at hn1δ_gt ⊢; linarith⟩⟩
    set j₀ : ℕ := T.min' hT_ne
    have hj₀_mem := Finset.min'_mem T hT_ne
    obtain ⟨hj₀_1, hj₀_n1⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_gt : 1 / 2 < y + (j₀ : ℝ) * δ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_prev : y + ((j₀ - 1 : ℕ) : ℝ) * δ ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hj₀_1 with h1 | h1
      · have hj0_eq : j₀ = 1 := h1.symm
        rw [hj0_eq]
        simpa using hy_half
      · by_contra hgt
        push Not at hgt
        have hle := Finset.min'_le T (j₀ - 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)
        omega
    let f : ℕ → ℕ := fun m ↦ j₀ + m
    have hf_sub : (Finset.range (n / 2)).image f ⊆ S := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm
      have h_upper : y + ((j₀ + m : ℕ) : ℝ) * δ < 1 := by
        have hcast : ((j₀ + m : ℕ) : ℝ) = ((j₀ - 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j₀ + m = (j₀ - 1) + (m + 1))
        rw [hcast, add_mul, ← add_assoc]
        linarith [hmδ_half m hm]
      have h_lower : 1 / 2 < y + ((j₀ + m : ℕ) : ℝ) * δ := by
        have hle : (j₀ : ℝ) ≤ ((j₀ + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j₀ m
        linarith [mul_le_mul_of_nonneg_right hle hδ_pos.le]
      have h_le_n1 : j₀ + m ≤ n + 1 := by
        by_contra hgt
        push Not at hgt
        have hge : ((n + 1 : ℕ) : ℝ) ≤ ((j₀ + m : ℕ) : ℝ) := by exact_mod_cast hgt.le
        linarith [mul_le_mul_of_nonneg_right hge hδ_pos.le]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right_of_le hj₀_1, h_le_n1⟩,
        fract_mem_Ioo_of_mem_Ioo_or (Or.inl ⟨h_lower, h_upper⟩)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by dsimp [f] at hab; omega
    exact (Finset.card_range _).symm.trans_le
      ((Finset.card_image_of_injective _ hf_inj).symm.trans_le (Finset.card_le_card hf_sub))
  · push Not at hy_half
    by_cases htop : 2 ≤ y + ((n + 1 : ℕ) : ℝ) * δ
    · -- Subcase B2: `2 ≤ y + (n + 1) * δ`; `j = n - m` (`m < n / 2`) all lie in `(3 / 2, 2)`.
      have hg_sub : (Finset.range (n / 2)).image (fun m : ℕ ↦ n - m) ⊆ S := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_range] at hm
        have hm_lt_n : m < n := lt_of_lt_of_le hm (Nat.div_le_self n 2)
        have h_lower : 3 / 2 < y + ((n - m : ℕ) : ℝ) * δ := by
          have hsub : ((n - m : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
            have hcast : ((n - m : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : (n - m) + (m + 1) = n + 1)
            linarith
          rw [hsub, sub_mul]
          linarith [hmδ_half m hm]
        have h_upper : y + ((n - m : ℕ) : ℝ) * δ < 2 := by
          have hle : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
          linarith [mul_le_mul_of_nonneg_right hle hδ_pos.le]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          fract_mem_Ioo_of_mem_Ioo_or (Or.inr ⟨h_lower, h_upper⟩)⟩
      have hg_inj : Set.InjOn (fun m : ℕ ↦ n - m) (Finset.range (n / 2)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        have := Nat.div_le_self n 2
        omega
      exact (Finset.card_range _).symm.trans_le
        ((Finset.card_image_of_injOn hg_inj).symm.trans_le (Finset.card_le_card hg_sub))
    · -- Subcase B1: `y + (n + 1) * δ < 2`; misses lie in `[1, 3 / 2]`.
      push Not at htop
      set M : Finset ℕ := (Finset.Icc 1 (n + 1)).filter
        (fun j : ℕ ↦ 1 ≤ y + (j : ℝ) * δ ∧ y + (j : ℝ) * δ ≤ 3 / 2)
      have h_compl : Finset.Icc 1 (n + 1) \ M ⊆ S := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        obtain ⟨hj_1, hj_le_n1⟩ := Finset.mem_Icc.mp hj.1
        have hj_notM : ¬ (1 ≤ y + (j : ℝ) * δ ∧ y + (j : ℝ) * δ ≤ 3 / 2) := fun hcon ↦
          hj.2 (Finset.mem_filter.mpr ⟨hj.1, hcon⟩)
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hj_le : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj_le_n1
        have hj_lo : 1 / 2 < y + (j : ℝ) * δ := by linarith [mul_pos hj_pos hδ_pos]
        have hj_hi : y + (j : ℝ) * δ < 2 := by
          linarith [mul_le_mul_of_nonneg_right hj_le hδ_pos.le]
        refine Finset.mem_filter.mpr ⟨hj.1, fract_mem_Ioo_of_mem_Ioo_or ?_⟩
        by_cases h1 : y + (j : ℝ) * δ < 1
        · exact Or.inl ⟨hj_lo, h1⟩
        · push Not at h1
          exact Or.inr ⟨by by_contra hle; exact hj_notM ⟨h1, not_lt.mp hle⟩, hj_hi⟩
      have hM_card : M.card ≤ n / 2 + 1 := by
        by_cases hM_ne : M.Nonempty
        · set a : ℕ := M.min' hM_ne
          set b : ℕ := M.max' hM_ne
          have ha_bd := (Finset.mem_filter.mp (Finset.min'_mem M hM_ne)).2
          have hb_bd := (Finset.mem_filter.mp (Finset.max'_mem M hM_ne)).2
          have hab : a ≤ b := Finset.min'_le M b (Finset.max'_mem M hM_ne)
          have hM_sub : M ⊆ Finset.Icc a b := fun j hj ↦
            Finset.mem_Icc.mpr ⟨Finset.min'_le M j hj, Finset.le_max' M j hj⟩
          have hba_nat : b - a ≤ n / 2 := by
            rcases eq_or_lt_of_le hab with heq | hlt_ab
            · simp [heq]
            · have hspan : ((b - a : ℕ) : ℝ) * δ ≤ 1 / 2 := by
                rw [Nat.cast_sub hab, sub_mul]; linarith [ha_bd.1, hb_bd.2]
              have hmul := mul_lt_mul_of_pos_left hδ_lo
                (by exact_mod_cast (by omega : 0 < b - a) : (0 : ℝ) < ((b - a : ℕ) : ℝ))
              rw [mul_one_div] at hmul
              have hlt1 := hmul.trans_le hspan
              rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ)) (by norm_num),
                one_mul] at hlt1
              have h2ba : 2 * (b - a) < n + 1 := by
                exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith :
                  ((2 * (b - a) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ))
              omega
          have hIcc_ab := (Finset.card_le_card hM_sub).trans_eq (Nat.card_Icc a b)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hM_ne
          simp [hM_ne]
      have hsdiff := Finset.card_sdiff_add_card_inter (Finset.Icc 1 (n + 1)) M
      have hinter : Finset.Icc 1 (n + 1) ∩ M = M :=
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
      rw [hinter, Nat.card_Icc] at hsdiff
      exact (by omega : n / 2 ≤ (Finset.Icc 1 (n + 1) \ M).card).trans
        (Finset.card_le_card h_compl)

/-- Four-consecutive-steps lemma for `1 / 5 < δ < 1 / 2`: among any four consecutive steps
`y₀ + 1 * δ, …, y₀ + 4 * δ`, at least one has fractional part in `(1 / 2, 1)`. -/
private theorem exists_four_step_fract_mem_Ioo {δ : ℝ} (hδ_lo : 1 / 5 < δ) (hδ_hi : δ < 1 / 2)
    (y₀ : ℝ) :
    ∃ j ∈ Finset.Icc (1 : ℕ) 4, Int.fract (y₀ + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1 := by
  set y : ℝ := Int.fract y₀
  have hy0 : 0 ≤ y := Int.fract_nonneg y₀
  have hy1 : y < 1 := Int.fract_lt_one y₀
  simp_rw [show ∀ j : ℕ, Int.fract (y₀ + (j : ℝ) * δ) = Int.fract (y + (j : ℝ) * δ) from
    fun j ↦ (Int.fract_fract_add y₀ ((j : ℝ) * δ)).symm]
  by_contra hnone
  push Not at hnone
  have hstep : ∀ j ∈ Finset.Icc (1 : ℕ) 4, Int.fract (y + (j : ℝ) * δ) ≤ 1 / 2 := by
    intro j hj
    by_contra hgt
    push Not at hgt
    exact absurd (Int.fract_lt_one (y + (j : ℝ) * δ)) fun hlt1 ↦ hnone j hj ⟨hgt, hlt1⟩
  have hlo : ∀ {x : ℝ}, 0 ≤ x → x < 1 → Int.fract x ≤ 1 / 2 → x ≤ 1 / 2 := fun h0 h1 hf ↦ by
    rwa [Int.fract_eq_self.mpr ⟨h0, h1⟩] at hf
  have hhi : ∀ {x : ℝ}, 1 ≤ x → x < 2 → Int.fract x ≤ 1 / 2 → x ≤ 3 / 2 :=
    fun {x} h1 h2 hf ↦ by
      rw [← Int.fract_sub_one x, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hf
      linarith
  have h1 : Int.fract (y + δ) ≤ 1 / 2 := by simpa using hstep 1 (by simp)
  have h2 : Int.fract (y + 2 * δ) ≤ 1 / 2 := by simpa using hstep 2 (by simp)
  have h3 : Int.fract (y + 3 * δ) ≤ 1 / 2 := by simpa using hstep 3 (by simp)
  have h4 : Int.fract (y + 4 * δ) ≤ 1 / 2 := by simpa using hstep 4 (by simp)
  rcases le_or_gt y (1 / 2) with hy_half | hy_half
  · have h1' := hlo (by linarith) (by linarith) h1
    have h2' := hlo (by linarith) (by linarith) h2
    have h3' := hlo (by linarith) (by linarith) h3
    linarith
  · have h1_ge : 1 ≤ y + δ := by
      by_contra hlt
      push Not at hlt
      linarith [hlo (by linarith) hlt h1]
    have h1' := hhi h1_ge (by linarith) h1
    have h2' := hhi (by linarith) (by linarith) h2
    have h3' := hhi (by linarith) (by linarith) h3
    have h4' := hhi (by linarith) (by linarith) h4
    linarith

/-- Disjoint-block union lower bound: if `B` disjoint blocks of length `L` fit inside
`Finset.Icc 1 M` (`B * L ≤ M`) and every shift has at least `c` hits in `Finset.Icc 1 L`, then
`Finset.Icc 1 M` contains at least `B * c` hits. -/
private theorem card_biUnion_blocks {B L c M : ℕ} (hBL : B * L ≤ M) (y₀ δ : ℝ)
    (hL : ∀ y : ℝ, c ≤ ((Finset.Icc 1 L).filter
      (fun j : ℕ ↦ Int.fract (y + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card) :
    B * c ≤ ((Finset.Icc 1 M).filter
      (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card := by
  classical
  let blk : ℕ → Finset ℕ := fun b ↦ ((Finset.Icc 1 L).filter
    (fun j : ℕ ↦ Int.fract (y₀ + ((b * L + j : ℕ) : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).image
    (fun j ↦ b * L + j)
  have hdisj : Set.PairwiseDisjoint (Finset.range B : Set ℕ) blk := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hx₂
    have hj₁_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
    have hj₂_bd := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right L hlt; nlinarith [hj₁_bd.2, hj₂_bd.1]
    · have := Nat.mul_le_mul_right L hgt; nlinarith [hj₂_bd.2, hj₁_bd.1]
  have hsub : (Finset.range B).biUnion blk ⊆ (Finset.Icc 1 M).filter
      (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1) := by
    intro x hx
    obtain ⟨b, hb, hx_blk⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_blk
    rw [Finset.mem_filter] at hj
    have hj_bd := Finset.mem_Icc.mp hj.1
    have hmul : (b + 1) * L ≤ B * L := Nat.mul_le_mul_right L hb
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, (by nlinarith [hj_bd.2] : b * L + j ≤ (b + 1) * L).trans
        (hmul.trans hBL)⟩, hj.2⟩
  have hblk_ge : ∀ b ∈ Finset.range B, c ≤ (blk b).card := by
    intro b _
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]
    convert hL (y₀ + (b * L : ℕ) * δ) using 2
    ext j
    simp [add_assoc, Nat.cast_add, add_mul]
  calc
    B * c = ∑ _b ∈ Finset.range B, c := by simp
    _ ≤ ∑ b ∈ Finset.range B, (blk b).card := Finset.sum_le_sum hblk_ge
    _ = ((Finset.range B).biUnion blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc 1 M).filter
        (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card :=
      Finset.card_le_card hsub

/-- Core counting lemma on `AddCircle (1 : ℝ)` for `(↑) '' Set.Ioo (1 / 2) 1` when
`δ = Int.fract (k * ψ) ∈ (1 / (d * k), 1 / 2)` and `ψ` is irrational. -/
private theorem fast_ergodicity_core {ψ : ℝ} (hψ : Irrational ψ) {d k : ℕ} (hd : 0 < d)
    (hk : 30 ≤ k)
    (hδ : Int.fract ((k : ℝ) * ψ) ∈ Set.Ioo (1 / ((d * k : ℕ) : ℝ)) (1 / 2))
    (z₀ : AddCircle (1 : ℝ)) :
    ((d : ℝ) / 6) * k ≤ (@Finset.filter _
      (fun i : ℕ ↦ z₀ + (i * k : ℕ) • (ψ : AddCircle (1 : ℝ)) ∈
        ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (1 / 2) 1)
      (Classical.decPred _) (Finset.Icc 1 (d * k))).card := by
  classical
  have hk_pos : 0 < k := by omega
  obtain ⟨y₀, -, hy₀⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z₀
  set δ : ℝ := Int.fract ((k : ℝ) * ψ)
  have hδ_lo : 1 / ((d * k : ℕ) : ℝ) < δ := hδ.1
  have hδ_hi : δ < 1 / 2 := hδ.2
  have hδ_pos : 0 < δ :=
    (one_div_pos.mpr (by exact_mod_cast Nat.mul_pos hd hk_pos)).trans hδ_lo
  have h_step : ∀ i : ℕ,
      z₀ + (i * k : ℕ) • (ψ : AddCircle (1 : ℝ)) =
        ((y₀ + (i : ℝ) * δ : ℝ) : AddCircle (1 : ℝ)) := by
    intro i
    rw [← hy₀, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff]
    refine ⟨(i : ℤ) * ⌊(k : ℝ) * ψ⌋, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]
    push_cast
    nlinarith [Int.fract_add_floor ((k : ℝ) * ψ)]
  have h_sub_fract : (Finset.Icc 1 (d * k)).filter
      (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1) ⊆
      (Finset.Icc 1 (d * k)).filter
        (fun i : ℕ ↦ z₀ + (i * k : ℕ) • (ψ : AddCircle (1 : ℝ)) ∈
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (1 / 2) 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, by rw [h_step i]; exact coe_mem_image_Ioo_of_fract hi.2⟩
  suffices hM : d * k ≤ 6 * ((Finset.Icc 1 (d * k)).filter
      (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card by
    have hreal : ((d * k : ℕ) : ℝ) ≤ 6 * (((Finset.Icc 1 (d * k)).filter
        (fun i : ℕ ↦ z₀ + (i * k : ℕ) • (ψ : AddCircle (1 : ℝ)) ∈
          ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo (1 / 2) 1)).card : ℝ) := by
      exact_mod_cast hM.trans (Nat.mul_le_mul_left 6 (Finset.card_le_card h_sub_fract))
    push_cast at hreal
    linarith
  set M : ℕ := d * k
  have hM_ge : 30 ≤ M := by have := Nat.mul_le_mul hd hk; omega
  set n : ℕ := ⌊1 / δ⌋₊
  have hn_ge2 : 2 ≤ n :=
    Nat.le_floor (by exact_mod_cast (by rw [le_div_iff₀ hδ_pos]; linarith : (2 : ℝ) ≤ 1 / δ))
  have hn_lt_M : n < M := by
    have h1 : (n : ℝ) ≤ 1 / δ := Nat.floor_le (one_div_nonneg.mpr hδ_pos.le)
    have hpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h2 : 1 / δ < (M : ℝ) := by
      rw [div_lt_iff₀ hδ_pos]
      have := mul_lt_mul_of_pos_left hδ_lo hpos
      rwa [mul_one_div_cancel hpos.ne'] at this
    exact_mod_cast h1.trans_lt h2
  have hn_lo : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
    have hlt : 1 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (1 / δ)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ)), mul_comm]
    rwa [div_lt_iff₀ hδ_pos] at hlt
  have hn_hi : δ < 1 / (n : ℝ) := by
    have hle : (n : ℝ) ≤ 1 / δ := Nat.floor_le (one_div_nonneg.mpr hδ_pos.le)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hne : δ ≠ 1 / (n : ℝ) := by
      intro heq
      have hfl : (k : ℝ) * ψ = (⌊(k : ℝ) * ψ⌋ : ℝ) + 1 / (n : ℝ) := by
        rw [← heq, Int.floor_add_fract]
      have hfl_mul : (n : ℝ) * ((k : ℝ) * ψ) = (n : ℝ) * (⌊(k : ℝ) * ψ⌋ : ℝ) + 1 := by
        conv_lhs => rw [hfl]
        rw [mul_add, mul_one_div_cancel hn_ne]
      have hrat : ψ = ((n * ⌊(k : ℝ) * ψ⌋ + 1 : ℤ) : ℝ) / ((n * k : ℤ) : ℝ) := by
        rw [eq_div_iff (by push_cast; exact mul_ne_zero hn_ne (by exact_mod_cast hk_pos.ne'))]
        push_cast
        linarith [hfl_mul]
      exact hψ.ne_rational (n * ⌊(k : ℝ) * ψ⌋ + 1) (n * k) hrat
    have hle' : δ ≤ 1 / (n : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < n)), mul_comm]
      rwa [le_div_iff₀ hδ_pos] at hle
    exact lt_of_le_of_ne hle' hne
  set S : Finset ℕ := (Finset.Icc 1 M).filter
    (fun i : ℕ ↦ Int.fract (y₀ + (i : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)
  by_cases hcase2 : M < 2 * (n + 1)
  · -- Case 2: `M / 2 - 1 < n ≤ M`.
    have hsub : (Finset.Icc 1 (n + 1)).filter
        (fun j : ℕ ↦ Int.fract (y₀ + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1) ⊆ S := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      have hj_bd := Finset.mem_Icc.mp hj.1
      exact ⟨Finset.mem_Icc.mpr ⟨hj_bd.1, hj_bd.2.trans hn_lt_M⟩, hj.2⟩
    have hcard :=
      (card_block_fract_mem_Ioo hn_ge2 hn_lo hn_hi y₀).trans (Finset.card_le_card hsub)
    omega
  · push Not at hcase2
    by_cases hcase3 : n ≤ 4
    · -- Case 3: `2 ≤ n ≤ 4`.
      have hδ5 : 1 / 5 < δ := by
        have hle : ((n + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : n + 1 ≤ 5)
        exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hn_lo
      have h4 : ∀ y : ℝ, 1 ≤ ((Finset.Icc 1 4).filter
          (fun j : ℕ ↦ Int.fract (y + (j : ℝ) * δ) ∈ Set.Ioo (1 / 2) 1)).card := fun y ↦ by
        obtain ⟨j, hj, hj_mem⟩ := exists_four_step_fract_mem_Ioo hδ5 hδ_hi y
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hj_mem⟩⟩
      have hsum : M / 4 ≤ S.card := by
        simpa only [Nat.mul_one] using card_biUnion_blocks (Nat.div_mul_le_self M 4) y₀ δ h4
      omega
    · -- Case 1: `4 ≤ n` and `2 * (n + 1) ≤ M`.
      push Not at hcase3
      set B : ℕ := M / (n + 1)
      have hprod : B * (n / 2) ≤ S.card :=
        card_biUnion_blocks (Nat.div_mul_le_self M (n + 1)) y₀ δ
          (fun y ↦ card_block_fract_mem_Ioo hn_ge2 hn_lo hn_hi y)
      have hdiv_mod : (M : ℤ) ≤ (B : ℤ) * ((n : ℤ) + 1) + (n : ℤ) := by
        have hnat : M ≤ B * (n + 1) + n := by
          rw [← Nat.div_add_mod M (n + 1), Nat.mul_comm]
          exact Nat.add_le_add_left (Nat.lt_succ_iff.mp (Nat.mod_lt M (Nat.succ_pos n))) _
        exact_mod_cast hnat
      have hpoly : (M : ℤ) * ((n : ℤ) + 1) ≤ 3 * ((M : ℤ) - (n : ℤ)) * ((n : ℤ) - 1) := by
        set u : ℤ := (n : ℤ) - 4
        set v : ℤ := (M : ℤ) - 2 * (n : ℤ) - 2
        have hid : 3 * ((M : ℤ) - (n : ℤ)) * ((n : ℤ) - 1) - (M : ℤ) * ((n : ℤ) + 1) =
            u ^ 2 + 2 * u * v + 7 * u + 4 * v + 4 := by dsimp [u, v]; ring
        nlinarith [show (0 : ℤ) ≤ u by omega, show (0 : ℤ) ≤ v by omega]
      have hmul_s :
          (M : ℤ) * ((n : ℤ) + 1) ≤ (6 * (B : ℤ) * ((n / 2 : ℕ) : ℤ)) * ((n : ℤ) + 1) := by
        have hs : (n : ℤ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℤ) := by omega
        have hB : (M : ℤ) - (n : ℤ) ≤ (B : ℤ) * ((n : ℤ) + 1) := by linarith
        nlinarith [show (0 : ℤ) ≤ (M : ℤ) - (n : ℤ) by omega,
          show (0 : ℤ) ≤ (n : ℤ) - 1 by omega]
      have hM_6 : M ≤ 6 * (B * (n / 2)) := by
        have hle_z := le_of_mul_le_mul_right hmul_s (by omega : (0 : ℤ) < (n : ℤ) + 1)
        exact_mod_cast (by linarith : (M : ℤ) ≤ 6 * ((B : ℤ) * ((n / 2 : ℕ) : ℤ)))
      omega

/-- **Fast ergodicity**: if `φ` is badly approximable and `P ⊆ AddCircle (1 : ℝ)` contains an
open arc of length `1 / 2`, then there exist `r > 0`, `d > 0`, and `K₀` independent of
`x₀ : AddCircle (1 : ℝ)` such that for all `k ≥ K₀`, the orbit `x₀ + (i * k) • φ`
(`1 ≤ i ≤ d * k`) visits `P` at least `r * k` times. -/
theorem fast_ergodicity_badlyApproximable {φ : ℝ} (hφ : TauCeti.BadlyApproximable φ)
    {P : Set (AddCircle (1 : ℝ))} (hP : ContainsOpenArc P (1 / 2)) :
    ∃ r > (0 : ℝ), ∃ d : ℕ, 0 < d ∧ ∃ K₀ : ℕ, ∀ (x₀ : AddCircle (1 : ℝ)) (k : ℕ),
      K₀ ≤ k →
      r * k ≤ (@Finset.filter _ (· ∈ P) (Classical.decPred _)
        ((Finset.Icc 1 (d * k)).image
          (fun i ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ))))).card := by
  classical
  obtain ⟨d, hd, hfrac⟩ := badlyApproximable_exists_nat_fract_mem_Ioo hφ
  obtain ⟨a, ha⟩ := hP
  refine ⟨(d : ℝ) / 6, by positivity, d, hd, 30, fun x₀ k hk ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  let orb : ℕ → AddCircle (1 : ℝ) := fun i ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ))
  have horb_inj : Function.Injective orb := orbit_injective_of_irrational hφ.irrational hk_pos x₀
  change ((d : ℝ) / 6) * k ≤ (((Finset.Icc 1 (d * k)).image orb).filter (· ∈ P)).card
  rw [Finset.filter_image, Finset.card_image_of_injective _ horb_inj]
  have hmem := hfrac k hk_pos
  have hne_half : Int.fract ((k : ℝ) * φ) ≠ 1 / 2 := by
    intro heq
    have hfl : (k : ℝ) * φ = (⌊(k : ℝ) * φ⌋ : ℝ) + 1 / 2 := by
      rw [← heq, Int.floor_add_fract]
    have hrat : φ = ((2 * ⌊(k : ℝ) * φ⌋ + 1 : ℤ) : ℝ) / ((2 * k : ℤ) : ℝ) := by
      rw [eq_div_iff
        (by push_cast; exact mul_ne_zero (by norm_num) (by exact_mod_cast hk_pos.ne'))]
      push_cast; linarith [hfl]
    exact hφ.irrational.ne_rational (2 * ⌊(k : ℝ) * φ⌋ + 1) (2 * k) hrat
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · let z₀ : AddCircle (1 : ℝ) := x₀ - ((a - 1 / 2 : ℝ) : AddCircle (1 : ℝ))
    refine (fast_ergodicity_core hφ.irrational hd hk ⟨hmem.1, hlt⟩ z₀).trans ?_
    exact_mod_cast Finset.card_le_card (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      obtain ⟨t, ht, hteq⟩ := hi.2
      have hEq : orb i = ((t + (a - 1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp [orb, z₀] at hteq ⊢; rw [hteq]; abel
      change orb i ∈ P; rw [hEq]
      exact ha (t + (a - 1 / 2)) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have hfract_neg : Int.fract ((k : ℝ) * (-φ)) = 1 - Int.fract ((k : ℝ) * φ) := by
      rw [mul_neg, Int.fract_neg (by linarith)]
    have hneg_mem : Int.fract ((k : ℝ) * (-φ)) ∈ Set.Ioo (1 / ((d * k : ℕ) : ℝ)) (1 / 2) :=
      ⟨by rw [hfract_neg]; linarith [hmem.2], by rw [hfract_neg]; linarith⟩
    let z₀ : AddCircle (1 : ℝ) := -x₀ + ((a + 1 : ℝ) : AddCircle (1 : ℝ))
    refine (fast_ergodicity_core hφ.irrational.neg hd hk hneg_mem z₀).trans ?_
    exact_mod_cast Finset.card_le_card (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      obtain ⟨t, ht, hteq⟩ := hi.2
      have hEq : orb i = ((a + 1 - t : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp [orb, z₀] at hteq ⊢; rw [smul_neg] at hteq; rw [hteq]; abel
      change orb i ∈ P; rw [hEq]
      exact ha (a + 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- Index-counting variant of `fast_ergodicity_badlyApproximable`: counts orbit indices
`i ∈ Finset.Icc 1 (d * k)` with `x₀ + (i * k) • φ ∈ P`. -/
theorem fast_ergodicity_badlyApproximable_indices {φ : ℝ} (hφ : TauCeti.BadlyApproximable φ)
    {P : Set (AddCircle (1 : ℝ))} (hP : ContainsOpenArc P (1 / 2)) :
    ∃ r > (0 : ℝ), ∃ d : ℕ, 0 < d ∧ ∃ K₀ : ℕ, ∀ (x₀ : AddCircle (1 : ℝ)) (k : ℕ),
      K₀ ≤ k →
      r * k ≤ (@Finset.filter _
        (fun i : ℕ ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ)) ∈ P)
        (Classical.decPred _) (Finset.Icc 1 (d * k))).card := by
  classical
  obtain ⟨r, hr, d, hd, K₀, hK⟩ := fast_ergodicity_badlyApproximable hφ hP
  refine ⟨r, hr, d, hd, max K₀ 1, fun x₀ k hk ↦ ?_⟩
  have hk0 : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K₀ 1).trans hk)
  let orb : ℕ → AddCircle (1 : ℝ) := fun i ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ))
  have horb : Function.Injective orb := orbit_injective_of_irrational hφ.irrational hk_pos x₀
  have hcard := hK x₀ k hk0
  change r * k ≤ (((Finset.Icc 1 (d * k)).image orb).filter (· ∈ P)).card at hcard
  rw [Finset.filter_image, Finset.card_image_of_injective _ horb] at hcard
  exact hcard

/-! ### Intended-domain non-vacuity examples -/

/-- The quadratic irrational `3 / 4 + √2 / 10 ∈ (3 / 4, 1)` is badly approximable. -/
theorem badlyApproximable_three_fourths_add_sqrt_two_div_ten :
    TauCeti.BadlyApproximable ((3 / 4 : ℝ) + √2 / 10) := by
  have h1 : TauCeti.BadlyApproximable (((1 / 10 : ℚ) : ℝ) * √2) :=
    (TauCeti.badlyApproximable_ratCast_mul_iff (by norm_num : (1 / 10 : ℚ) ≠ 0)).mpr
      TauCeti.badlyApproximable_sqrt_two
  have h2 : TauCeti.BadlyApproximable (((1 / 10 : ℚ) : ℝ) * √2 + ((3 / 4 : ℚ) : ℝ)) :=
    (TauCeti.badlyApproximable_add_ratCast_iff).mpr h1
  simpa [add_comm, div_eq_mul_inv, mul_comm] using h2

/-- Intended-domain non-vacuity check: `fast_ergodicity_badlyApproximable` applies directly to
`φ = 3 / 4 + √2 / 10 ∈ (3 / 4, 1)` and the forbidden-distance arc `[1 - φ, φ]`. -/
theorem fast_ergodicity_example_sqrt_two :
    let φ : ℝ := 3 / 4 + √2 / 10
    let P : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (1 - φ) φ
    ∃ r > (0 : ℝ), ∃ d : ℕ, 0 < d ∧ ∃ K₀ : ℕ, ∀ (x₀ : AddCircle (1 : ℝ)) (k : ℕ),
      K₀ ≤ k →
      r * k ≤ (@Finset.filter _ (· ∈ P) (Classical.decPred _)
        ((Finset.Icc 1 (d * k)).image
          (fun i ↦ x₀ + (i * k : ℕ) • (φ : AddCircle (1 : ℝ))))).card := by
  classical
  intro φ P
  have hφ_gt : 3 / 4 < φ := by
    dsimp [φ]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hsub : Set.Ioo (1 - φ) ((1 - φ) + 1 / 2) ⊆ Set.Icc (1 - φ) φ := fun t ht ↦
    ⟨ht.1.le, ht.2.le.trans (by linarith)⟩
  exact fast_ergodicity_badlyApproximable badlyApproximable_three_fourths_add_sqrt_two_div_ten
    (containsOpenArc_of_Ioo (Set.image_mono hsub))

end Papers.arxiv_2401_15736
