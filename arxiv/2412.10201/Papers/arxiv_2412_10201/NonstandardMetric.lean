module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.InternalSet
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Dynamics.Topological.Expansivity

/-!
# Nonstandard Metric Spaces, Infinitesimal Proximity, and Robinson Criteria

This module formalizes the nonstandard metric space, hyperreal power, and Robinson compactness and
continuity criteria from Alfonso Artigue, Luis Ferrari, and Jorge Groisman, *Nonstandard analysis
of asymptotic points of expansive systems* (`arXiv:2412.10201v1`, CC0 1.0):

1. **Canonical ultrapower carriers over `hyperfilter ℕ`**:
   `StarInt`, `StarNat`, `StarSpace`, `Infinitesimal` (including `infinitesimal_sub_stdPart` for
   `st(r) ~ r`), infinite-integer/natural predicates (`IsInfiniteNat`, `IsInfinitePosInt`,
   `IsInfiniteNegInt`, `IsInfiniteInt`), real embeddings (`starNatToReal`, `starIntToReal`),
   hyperreal exponentiation (`starRpow`), and exponential infinitesimal decay
   `infinitesimal_div_starRpow_half_of_isInfiniteNat`.
2. **Nonstandard metric extensions and Robinson criteria**:
   `starDist`, `starInfClose`, `starZPow`, Robinson's compactness criterion
   (`robinson_isCompact_iff`, `isCompact_forall_mem_starSet_exists_starInfClose`), and the
   nonstandard characterization of continuity (`continuousAt_iff_starInfClose`,
   `continuous_starZPow_const_infClose`).

## Main declarations

- `Papers.arxiv_2412_10201.StarInt`, `StarNat`, `StarSpace`, `StarNat.toStarInt`,
  `StarNat.omega`, `Infinitesimal`, `infinitesimal_sub_stdPart`.
- `Papers.arxiv_2412_10201.IsInfiniteNat`, `IsInfinitePosInt`, `IsInfiniteNegInt`,
  `IsInfiniteInt`, `starNatToReal`, `starIntToReal`, `starRpow`,
  `infinitesimal_div_starRpow_half_of_isInfiniteNat`.
- `Papers.arxiv_2412_10201.starDist`, `starInfClose`, `starZPow`,
  `robinson_isCompact_iff`, `isCompact_forall_mem_starSet_exists_starInfClose`,
  `continuousAt_iff_starInfClose`, `continuous_starZPow_const_infClose`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §2 (lines 272–296): `StarInt`, `StarNat`, `StarSpace`, `IsInfiniteNat`, `IsInfinitePosInt`,
  `IsInfiniteNegInt`, `IsInfiniteInt`, `Infinitesimal`, `infinitesimal_sub_stdPart`, `starDist`,
  `starInfClose`, `le_dist_of_starInfClose`, `dist_le_of_starInfClose`.
- Theorem 2.1 (lines 299–302): `robinson_isCompact_iff`,
  `isCompact_forall_mem_starSet_exists_starInfClose`.
- Proposition 2.2 (lines 305–308): `continuousAt_iff_starInfClose`,
  `continuous_starZPow_const_infClose`.
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

noncomputable section

/-! ### 1. Canonical ultrapower carriers, infinite elements, and hyperreal powers -/

section HyperrealCarriers

open ArchimedeanClass

/-- The nonstandard integers `^*ℤ` as filter germs over `hyperfilter ℕ`. -/
abbrev StarInt : Type := Germ (hyperfilter ℕ : Filter ℕ) ℤ

/-- The nonstandard natural numbers `^*ℕ` as filter germs over `hyperfilter ℕ`. -/
abbrev StarNat : Type := Germ (hyperfilter ℕ : Filter ℕ) ℕ

/-- The nonstandard extension `^*X` of a type `X` as filter germs over `hyperfilter ℕ`. -/
abbrev StarSpace (X : Type*) : Type _ := Germ (hyperfilter ℕ : Filter ℕ) X

/-- Canonical embedding `StarNat → StarInt`. -/
@[expose] def StarNat.toStarInt (N : StarNat) : StarInt := N.map Nat.cast

lemma StarNat.toStarInt_def (N : StarNat) : N.toStarInt = N.map Nat.cast := rfl

@[simp, grind =]
lemma StarNat.toStarInt_coe (f : ℕ → ℕ) :
    StarNat.toStarInt (f : StarNat) = ((fun n ↦ (f n : ℤ)) : StarInt) := rfl

@[simp, grind =]
lemma StarNat.toStarInt_const (n : ℕ) : StarNat.toStarInt (n : StarNat) = (n : StarInt) := rfl

/-- `StarNat.toStarInt` always yields a nonnegative nonstandard integer. -/
theorem StarNat.toStarInt_nonneg (N : StarNat) : 0 ≤ N.toStarInt :=
  Germ.inductionOn N fun f ↦ Germ.coe_le.mpr (Eventually.of_forall fun n ↦ Int.natCast_nonneg (f n))

@[simp]
theorem StarNat.toStarInt_le_iff {M N : StarNat} : M.toStarInt ≤ N.toStarInt ↔ M ≤ N :=
  Germ.inductionOn₂ M N fun _ _ ↦ by
    simp only [StarNat.toStarInt_coe, Germ.coe_le, EventuallyLE, Int.ofNat_le]

@[simp]
theorem StarNat.toStarInt_lt_iff {M N : StarNat} : M.toStarInt < N.toStarInt ↔ M < N := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, StarNat.toStarInt_le_iff, StarNat.toStarInt_le_iff]

@[simp] theorem StarNat.toStarInt_add (M N : StarNat) :
    (M + N).toStarInt = M.toStarInt + N.toStarInt :=
  Germ.inductionOn₂ M N fun f g ↦ by
    change ((fun n ↦ ((f n + g n : ℕ) : ℤ)) : StarInt) = ((fun n ↦ (f n : ℤ) + (g n : ℤ)) : StarInt)
    congr 1

@[simp] theorem StarNat.toStarInt_mul (M N : StarNat) :
    (M * N).toStarInt = M.toStarInt * N.toStarInt :=
  Germ.inductionOn₂ M N fun f g ↦ by
    change ((fun n ↦ ((f n * g n : ℕ) : ℤ)) : StarInt) = ((fun n ↦ (f n : ℤ) * (g n : ℤ)) : StarInt)
    congr 1

/-- The canonical infinite nonstandard natural number `⟦(0, 1, 2, ⋯)⟧ ∈ ^*ℕ`. -/
@[expose] def StarNat.omega : StarNat := Germ.ofFun id

lemma StarNat.omega_def : StarNat.omega = (Germ.ofFun id : StarNat) := rfl

/-- A hyperreal `x : ℝ*` is infinitesimal if `0 < ArchimedeanClass.mk x`. -/
@[expose] def Infinitesimal (x : ℝ*) : Prop := 0 < ArchimedeanClass.mk x

lemma infinitesimal_def (x : ℝ*) : Infinitesimal x = (0 < ArchimedeanClass.mk x) := rfl

@[grind =]
lemma infinitesimal_iff {x : ℝ*} : Infinitesimal x ↔ 0 < ArchimedeanClass.mk x := Iff.rfl

/-- A hyperreal `x : ℝ*` is infinitesimal iff `|x| < r` for every positive standard real `r`. -/
theorem infinitesimal_iff_forall_lt {x : ℝ*} :
    Infinitesimal x ↔ ∀ r : ℝ, 0 < r → |x| < (r : ℝ*) := by
  refine ⟨fun hx r hr ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : 0 < ArchimedeanClass.mk |x| := by
      simpa [ArchimedeanClass.mk_abs] using infinitesimal_iff.mp hx
    exact ArchimedeanClass.lt_of_pos_of_archimedean coeRingHom hx' hr
  · rw [infinitesimal_iff, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt := hx _ (inv_pos.mpr (Nat.cast_pos.mpr hn))
      have hmul := mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hn : (0 : ℝ*) < n)
      have hinv : (n : ℝ*) * (((n : ℝ)⁻¹ : ℝ) : ℝ*) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
      rw [hinv] at hmul; simpa [nsmul_eq_mul] using hmul

/-- A nonnegative hyperreal `x : ℝ*` is infinitesimal iff `x < r` for every positive real `r`. -/
theorem infinitesimal_iff_forall_pos_lt_of_nonneg {x : ℝ*} (hx : 0 ≤ x) :
    Infinitesimal x ↔ ∀ r : ℝ, 0 < r → x < (r : ℝ*) := by
  rw [infinitesimal_iff_forall_lt, abs_of_nonneg hx]

@[simp] theorem infinitesimal_zero : Infinitesimal 0 := by simp [infinitesimal_iff]
theorem not_infinitesimal_one : ¬ Infinitesimal 1 := by simp [infinitesimal_iff]

@[simp]
theorem infinitesimal_const_iff {r : ℝ} : Infinitesimal (r : ℝ*) ↔ r = 0 := by
  refine ⟨fun hr ↦ ?_, by rintro rfl; simp⟩
  by_contra hne
  have hlt := infinitesimal_iff_forall_lt.mp hr |r| (abs_pos.mpr hne)
  rw [← coe_abs, coe_lt_coe] at hlt; exact lt_irrefl _ hlt

@[simp] theorem infinitesimal_neg_iff {x : ℝ*} : Infinitesimal (-x) ↔ Infinitesimal x := by
  simp [infinitesimal_iff]
@[simp] theorem infinitesimal_abs_iff {x : ℝ*} : Infinitesimal |x| ↔ Infinitesimal x := by
  simp [infinitesimal_iff]

/-- The sum of two infinitesimals in `ℝ*` is infinitesimal. -/
theorem Infinitesimal.add {x y : ℝ*} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x + y) :=
  (lt_min hx hy).trans_le (ArchimedeanClass.min_le_mk_add x y)

/-- The difference of two infinitesimals in `ℝ*` is infinitesimal. -/
theorem Infinitesimal.sub {x y : ℝ*} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x - y) :=
  (lt_min hx hy).trans_le (ArchimedeanClass.min_le_mk_sub x y)

/-- Any hyperreal bounded in absolute value by an infinitesimal is infinitesimal. -/
theorem Infinitesimal.of_abs_le {x y : ℝ*} (hxy : |x| ≤ |y|) (hy : Infinitesimal y) :
    Infinitesimal x :=
  hy.trans_le (ArchimedeanClass.mk_le_mk_of_abs hxy)

/-- Every infinitesimal has standard part `0`. -/
theorem Infinitesimal.stdPart_eq_zero {x : ℝ*} (hx : Infinitesimal x) : stdPart x = 0 :=
  ArchimedeanClass.stdPart_eq_zero.mpr (ne_of_gt hx)

/-- For any finite (bounded) hyperreal `r : ℝ*`, the difference
`r - (ArchimedeanClass.stdPart r : ℝ*)` is infinitesimal (`st(r) ~ r`). -/
theorem infinitesimal_sub_stdPart {r : ℝ*} (hr : 0 ≤ ArchimedeanClass.mk r) :
    Infinitesimal (r - (ArchimedeanClass.stdPart r : ℝ*)) :=
  (ArchimedeanClass.mk_sub_pos_iff coeRingHom hr).mpr rfl

/-- An infinitesimal is strictly less than every positive standard real. -/
theorem Infinitesimal.lt_of_pos {x : ℝ*} (hx : Infinitesimal x) {r : ℝ} (hr : 0 < r) :
    x < (r : ℝ*) :=
  (le_abs_self x).trans_lt (infinitesimal_iff_forall_lt.mp hx r hr)

/-- A nonstandard natural number `N : StarNat` is infinite if `(k : StarNat) < N` for all `k`. -/
@[expose] def IsInfiniteNat (N : StarNat) : Prop := ∀ k : ℕ, (k : StarNat) < N
lemma isInfiniteNat_def (N : StarNat) : IsInfiniteNat N = ∀ k : ℕ, (k : StarNat) < N := rfl
@[grind =] lemma isInfiniteNat_iff {N : StarNat} :
    IsInfiniteNat N ↔ ∀ k : ℕ, (k : StarNat) < N := Iff.rfl

/-- A nonstandard integer `m : StarInt` is infinitely positive if `(k : StarInt) < m` for all `k`.
-/
@[expose] def IsInfinitePosInt (m : StarInt) : Prop := ∀ k : ℤ, (k : StarInt) < m
lemma isInfinitePosInt_def (m : StarInt) : IsInfinitePosInt m = ∀ k : ℤ, (k : StarInt) < m := rfl
@[grind =] lemma isInfinitePosInt_iff {m : StarInt} :
    IsInfinitePosInt m ↔ ∀ k : ℤ, (k : StarInt) < m := Iff.rfl

/-- A nonstandard integer `m : StarInt` is infinitely negative if `m < (k : StarInt)` for all `k`.
-/
@[expose] def IsInfiniteNegInt (m : StarInt) : Prop := ∀ k : ℤ, m < (k : StarInt)
lemma isInfiniteNegInt_def (m : StarInt) : IsInfiniteNegInt m = ∀ k : ℤ, m < (k : StarInt) := rfl
@[grind =] lemma isInfiniteNegInt_iff {m : StarInt} :
    IsInfiniteNegInt m ↔ ∀ k : ℤ, m < (k : StarInt) := Iff.rfl

/-- A nonstandard integer `m : StarInt` is infinite if `(k : StarInt) < |m|` for all `k : ℕ`. -/
@[expose] def IsInfiniteInt (m : StarInt) : Prop := ∀ k : ℕ, (k : StarInt) < |m|
lemma isInfiniteInt_def (m : StarInt) : IsInfiniteInt m = ∀ k : ℕ, (k : StarInt) < |m| := rfl
@[grind =] lemma isInfiniteInt_iff {m : StarInt} :
    IsInfiniteInt m ↔ ∀ k : ℕ, (k : StarInt) < |m| := Iff.rfl

/-- `StarNat.omega` is an infinite nonstandard natural number. -/
theorem isInfiniteNat_omega : IsInfiniteNat StarNat.omega := fun k ↦ by
  rw [StarNat.omega_def]
  exact Germ.coe_lt.mpr (Nat.hyperfilter_le_atTop (eventually_gt_atTop k))

theorem IsInfiniteNat.pos {N : StarNat} (hN : IsInfiniteNat N) : 0 < N := hN 0
theorem IsInfiniteNat.mono {M N : StarNat} (hM : IsInfiniteNat M) (hMN : M ≤ N) :
    IsInfiniteNat N := fun k ↦ (hM k).trans_le hMN
theorem IsInfiniteNat.add_const {N : StarNat} (hN : IsInfiniteNat N) (k : ℕ) :
    IsInfiniteNat (N + (k : StarNat)) := hN.mono le_self_add

/-- Coercing an infinite nonstandard natural number to `StarInt` gives an infinitely positive
nonstandard integer. -/
theorem IsInfiniteNat.toStarInt_isInfinitePosInt {N : StarNat} (hN : IsInfiniteNat N) :
    IsInfinitePosInt N.toStarInt := fun k ↦ by
  have hk : ((k.toNat : ℕ) : StarNat) < N := hN k.toNat
  rw [← StarNat.toStarInt_lt_iff, StarNat.toStarInt_const] at hk
  have hle : (k : StarInt) ≤ ((k.toNat : ℤ) : StarInt) := Int.cast_le.mpr (Int.self_le_toNat k)
  rw [Int.cast_natCast] at hle; exact hle.trans_lt hk

theorem IsInfinitePosInt.pos {m : StarInt} (hm : IsInfinitePosInt m) : 0 < m := hm 0
theorem IsInfiniteNegInt.neg {m : StarInt} (hm : IsInfiniteNegInt m) : m < 0 := hm 0

theorem IsInfinitePosInt.neg_isInfiniteNegInt {m : StarInt} (hm : IsInfinitePosInt m) :
    IsInfiniteNegInt (-m) := fun k ↦ by
  have hk := hm (-k); rw [Int.cast_neg] at hk; exact neg_lt.mp hk
theorem IsInfiniteNegInt.neg_isInfinitePosInt {m : StarInt} (hm : IsInfiniteNegInt m) :
    IsInfinitePosInt (-m) := fun k ↦ by
  have hk := hm (-k); rw [Int.cast_neg] at hk; exact lt_neg.mp hk
@[simp] theorem isInfiniteNegInt_neg_iff {m : StarInt} :
    IsInfiniteNegInt (-m) ↔ IsInfinitePosInt m :=
  ⟨fun h ↦ neg_neg m ▸ h.neg_isInfinitePosInt, IsInfinitePosInt.neg_isInfiniteNegInt⟩
@[simp] theorem isInfinitePosInt_neg_iff {m : StarInt} :
    IsInfinitePosInt (-m) ↔ IsInfiniteNegInt m :=
  ⟨fun h ↦ neg_neg m ▸ h.neg_isInfiniteNegInt, IsInfiniteNegInt.neg_isInfinitePosInt⟩
theorem IsInfinitePosInt.isInfiniteInt {m : StarInt} (hm : IsInfinitePosInt m) : IsInfiniteInt m :=
  fun k ↦ (hm k).trans_le (le_abs_self m)
theorem IsInfiniteNegInt.isInfiniteInt {m : StarInt} (hm : IsInfiniteNegInt m) : IsInfiniteInt m :=
  fun k ↦ (hm.neg_isInfinitePosInt k).trans_le (neg_le_abs m)

/-- A nonstandard integer is infinite iff it is infinitely positive or infinitely negative. -/
theorem isInfiniteInt_iff_pos_or_neg {m : StarInt} :
    IsInfiniteInt m ↔ IsInfinitePosInt m ∨ IsInfiniteNegInt m := by
  refine ⟨fun hm ↦ ?_, fun h ↦ h.elim IsInfinitePosInt.isInfiniteInt IsInfiniteNegInt.isInfiniteInt⟩
  rcases le_total 0 m with hm0 | hm0
  · refine Or.inl fun k ↦ ?_
    have hk := hm k.toNat; rw [abs_of_nonneg hm0] at hk
    have hle : (k : StarInt) ≤ ((k.toNat : ℤ) : StarInt) := Int.cast_le.mpr (Int.self_le_toNat k)
    rw [Int.cast_natCast] at hle; exact hle.trans_lt hk
  · refine Or.inr fun k ↦ ?_
    have hk := hm (-k).toNat; rw [abs_of_nonpos hm0, lt_neg] at hk
    have hle_z : -((-k).toNat : ℤ) ≤ k := by linarith [Int.self_le_toNat (-k)]
    have hle : ((-((-k).toNat : ℤ) : ℤ) : StarInt) ≤ (k : StarInt) := Int.cast_le.mpr hle_z
    rw [Int.cast_neg, Int.cast_natCast] at hle
    exact hk.trans_le hle

@[simp] theorem IsInfiniteInt.neg_iff {m : StarInt} : IsInfiniteInt (-m) ↔ IsInfiniteInt m := by
  simp [isInfiniteInt_iff]
theorem IsInfiniteInt.ne_zero {m : StarInt} (hm : IsInfiniteInt m) : m ≠ 0 := fun h0 ↦ by
  have hlt := hm 0; simp [h0] at hlt
theorem IsInfinitePosInt.add_const {m : StarInt} (hm : IsInfinitePosInt m) (k : ℤ) :
    IsInfinitePosInt (m + (k : StarInt)) := fun n ↦ by
  have hn := hm (n - k); rw [Int.cast_sub] at hn; exact sub_lt_iff_lt_add.mp hn
theorem IsInfiniteNegInt.add_const {m : StarInt} (hm : IsInfiniteNegInt m) (k : ℤ) :
    IsInfiniteNegInt (m + (k : StarInt)) := fun n ↦ by
  have hn := hm (n - k); rw [Int.cast_sub] at hn; exact lt_sub_iff_add_lt.mp hn
/-- Adding a standard integer to an infinite nonstandard integer remains infinite. -/
theorem IsInfiniteInt.add_const {m : StarInt} (hm : IsInfiniteInt m) (k : ℤ) :
    IsInfiniteInt (m + (k : StarInt)) :=
  (isInfiniteInt_iff_pos_or_neg.mp hm).elim (fun h ↦ (h.add_const k).isInfiniteInt)
    fun h ↦ (h.add_const k).isInfiniteInt
theorem IsInfiniteInt.const_add {m : StarInt} (k : ℤ) (hm : IsInfiniteInt m) :
    IsInfiniteInt ((k : StarInt) + m) := by rw [add_comm]; exact hm.add_const k
theorem IsInfiniteInt.sub_const {m : StarInt} (hm : IsInfiniteInt m) (k : ℤ) :
    IsInfiniteInt (m - (k : StarInt)) := by
  rw [sub_eq_add_neg, ← Int.cast_neg]; exact hm.add_const (-k)

/-- Every non-infinite nonstandard natural number is strictly below some standard natural number. -/
theorem exists_nat_lt_of_not_isInfiniteNat {N : StarNat} (hN : ¬ IsInfiniteNat N) :
    ∃ k : ℕ, N < (k : StarNat) := by
  rw [isInfiniteNat_iff] at hN; push Not at hN
  obtain ⟨k, hk⟩ := hN; exact ⟨k + 1, hk.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))⟩

/-- Every non-infinite nonstandard natural number equals a standard natural number. -/
theorem exists_nat_of_not_isInfiniteNat {N : StarNat} (hN : ¬ IsInfiniteNat N) :
    ∃ k : ℕ, N = (k : StarNat) := by
  obtain ⟨K, hK⟩ := exists_nat_lt_of_not_isInfiniteNat hN
  have hmem : N ∈ (hyperfilter ℕ).starSet (Finset.range K : Set ℕ) := by
    induction N using Germ.inductionOn with | h _ =>
    rw [Ultrafilter.coe_mem_starSet]
    exact (Germ.coe_lt.mp hK).mono fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
  rw [Ultrafilter.starSet_eq_image_of_finite _ (Finset.finite_toSet _)] at hmem
  obtain ⟨k, -, hk⟩ := hmem; exact ⟨k, hk.symm⟩

/-- Every non-infinite nonstandard integer equals a standard integer. -/
theorem exists_int_of_not_isInfiniteInt {m : StarInt} (hm : ¬ IsInfiniteInt m) :
    ∃ k : ℤ, m = (k : StarInt) := by
  rw [isInfiniteInt_iff] at hm; push Not at hm; obtain ⟨K, hK⟩ := hm
  have hmem : m ∈ (hyperfilter ℕ).starSet (Finset.Icc (-(K : ℤ)) K : Set ℤ) := by
    induction m using Germ.inductionOn with | h _ =>
    rw [Ultrafilter.coe_mem_starSet]
    exact (Germ.coe_le.mp hK).mono fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hi))
  rw [Ultrafilter.starSet_eq_image_of_finite _ (Finset.finite_toSet _)] at hmem
  obtain ⟨k, -, hk⟩ := hmem; exact ⟨k, hk.symm⟩

/-- Every nonnegative non-infinite nonstandard integer equals a standard natural number. -/
theorem exists_nat_of_nonneg_of_not_isInfiniteInt {m : StarInt} (hm0 : 0 ≤ m)
    (hm : ¬ IsInfiniteInt m) : ∃ k : ℕ, m = (k : StarInt) := by
  obtain ⟨k, rfl⟩ := exists_int_of_not_isInfiniteInt hm
  have hk0 : 0 ≤ k := (Int.cast_le (R := StarInt)).mp (by simpa using hm0)
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]⟩

/-- Canonical embedding `^*ℕ → ℝ*` obtained by mapping `Nat.cast` along germs. -/
@[expose] def starNatToReal (N : StarNat) : ℝ* := N.map Nat.cast

lemma starNatToReal_def (N : StarNat) : starNatToReal N = N.map Nat.cast := rfl
@[simp, grind =] lemma starNatToReal_coe (f : ℕ → ℕ) :
    starNatToReal (f : StarNat) = ofSeq (fun n ↦ (f n : ℝ)) := rfl
@[simp, grind =] lemma starNatToReal_const (n : ℕ) : starNatToReal (n : StarNat) = (n : ℝ*) := rfl

theorem starNatToReal_nonneg (N : StarNat) : 0 ≤ starNatToReal N :=
  Germ.inductionOn N fun f ↦ ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦ Nat.cast_nonneg (f n))
theorem starNatToReal_pos {N : StarNat} (hN : 0 < N) : 0 < starNatToReal N :=
  Germ.inductionOn N (fun _ hf ↦ ofSeq_lt_ofSeq.mpr
    ((Germ.coe_lt.mp hf).mono fun _ hn ↦ Nat.cast_pos.mpr hn)) hN
theorem starNatToReal_mono : Monotone starNatToReal := fun M N hMN ↦
  Germ.inductionOn₂ M N (fun _ _ hfg ↦ ofSeq_le_ofSeq.mpr
    ((Germ.coe_le.mp hfg).mono fun _ h ↦ Nat.cast_le.mpr h)) hMN
theorem starNatToReal_strictMono : StrictMono starNatToReal := fun M N hMN ↦
  Germ.inductionOn₂ M N (fun _ _ hfg ↦ ofSeq_lt_ofSeq.mpr
    ((Germ.coe_lt.mp hfg).mono fun _ h ↦ Nat.cast_lt.mpr h)) hMN
@[simp] theorem starNatToReal_add (M N : StarNat) :
    starNatToReal (M + N) = starNatToReal M + starNatToReal N :=
  Germ.inductionOn₂ M N fun f g ↦ congrArg ofSeq (funext fun n ↦ Nat.cast_add (f n) (g n))
@[simp] theorem starNatToReal_mul (M N : StarNat) :
    starNatToReal (M * N) = starNatToReal M * starNatToReal N :=
  Germ.inductionOn₂ M N fun f g ↦ congrArg ofSeq (funext fun n ↦ Nat.cast_mul (f n) (g n))
@[simp] theorem starNatToReal_omega : starNatToReal StarNat.omega = omega := rfl
/-- Canonical embedding `^*ℤ → ℝ*` obtained by mapping `Int.cast` along germs. -/
@[expose] def starIntToReal (m : StarInt) : ℝ* := m.map Int.cast
lemma starIntToReal_def (m : StarInt) : starIntToReal m = m.map Int.cast := rfl
@[simp, grind =] lemma starIntToReal_coe (f : ℕ → ℤ) :
    starIntToReal (f : StarInt) = ofSeq (fun n ↦ (f n : ℝ)) := rfl
@[simp, grind =] lemma starIntToReal_const (k : ℤ) : starIntToReal (k : StarInt) = (k : ℝ*) := rfl
@[simp, grind =] theorem starIntToReal_toStarInt (N : StarNat) :
    starIntToReal N.toStarInt = starNatToReal N := Germ.inductionOn N fun _ ↦ rfl
theorem starIntToReal_mono : Monotone starIntToReal := fun m n hmn ↦
  Germ.inductionOn₂ m n (fun _ _ hfg ↦ ofSeq_le_ofSeq.mpr
    ((Germ.coe_le.mp hfg).mono fun _ h ↦ Int.cast_le.mpr h)) hmn
theorem starIntToReal_strictMono : StrictMono starIntToReal := fun m n hmn ↦
  Germ.inductionOn₂ m n (fun _ _ hfg ↦ ofSeq_lt_ofSeq.mpr
    ((Germ.coe_lt.mp hfg).mono fun _ h ↦ Int.cast_lt.mpr h)) hmn
@[simp] theorem starIntToReal_add (m n : StarInt) :
    starIntToReal (m + n) = starIntToReal m + starIntToReal n :=
  Germ.inductionOn₂ m n fun f g ↦ congrArg ofSeq (funext fun i ↦ Int.cast_add (f i) (g i))
@[simp] theorem starIntToReal_neg (m : StarInt) : starIntToReal (-m) = -starIntToReal m :=
  Germ.inductionOn m fun f ↦ congrArg ofSeq (funext fun i ↦ Int.cast_neg (f i))
@[simp] theorem starIntToReal_sub (m n : StarInt) :
    starIntToReal (m - n) = starIntToReal m - starIntToReal n :=
  Germ.inductionOn₂ m n fun f g ↦ congrArg ofSeq (funext fun i ↦ Int.cast_sub (f i) (g i))
@[simp] theorem starIntToReal_mul (m n : StarInt) :
    starIntToReal (m * n) = starIntToReal m * starIntToReal n :=
  Germ.inductionOn₂ m n fun f g ↦ congrArg ofSeq (funext fun i ↦ Int.cast_mul (f i) (g i))
@[simp] theorem starIntToReal_abs (m : StarInt) : starIntToReal |m| = |starIntToReal m| :=
  Germ.inductionOn m fun _ ↦ congrArg ofSeq (funext fun _ ↦ by simp)
/-- Internal hyperreal exponentiation `a ^ x` lifted from `Real.rpow` via `Filter.Germ.map₂`. -/
@[expose] def starRpow (a x : ℝ*) : ℝ* := Germ.map₂ Real.rpow a x
lemma starRpow_def (a x : ℝ*) : starRpow a x = Germ.map₂ Real.rpow a x := rfl
@[simp, grind =] lemma starRpow_ofSeq (f g : ℕ → ℝ) :
    starRpow (ofSeq f) (ofSeq g) = ofSeq (fun n ↦ (f n) ^ (g n)) := rfl
@[simp, grind =] lemma starRpow_const (a b : ℝ) :
    starRpow (a : ℝ*) (b : ℝ*) = ((a ^ b : ℝ) : ℝ*) := rfl

@[simp] theorem starRpow_zero_right (a : ℝ*) : starRpow a 0 = 1 := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective a; exact congrArg ofSeq (funext fun n ↦ Real.rpow_zero (f n))
@[simp] theorem starRpow_one_right (a : ℝ*) : starRpow a 1 = a := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective a; exact congrArg ofSeq (funext fun n ↦ Real.rpow_one (f n))
@[simp] theorem starRpow_one_left (x : ℝ*) : starRpow 1 x = 1 := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective x; exact congrArg ofSeq (funext fun n ↦ Real.one_rpow (f n))
/-- `starRpow a x` is nonnegative whenever `0 ≤ a`. -/
theorem starRpow_nonneg {a : ℝ*} (ha : 0 ≤ a) (x : ℝ*) : 0 ≤ starRpow a x := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  exact ofSeq_le_ofSeq.mpr ((ofSeq_le_ofSeq.mp ha).mono fun _ h ↦ Real.rpow_nonneg h _)
/-- `starRpow a x` is strictly positive whenever `0 < a`. -/
theorem starRpow_pos {a : ℝ*} (ha : 0 < a) (x : ℝ*) : 0 < starRpow a x := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  exact ofSeq_lt_ofSeq.mpr ((ofSeq_lt_ofSeq.mp ha).mono fun _ h ↦ Real.rpow_pos_of_pos h _)
/-- Monotonicity of `starRpow` in the exponent for base `1 ≤ a`. -/
theorem starRpow_le_starRpow {a x y : ℝ*} (ha : 1 ≤ a) (hxy : x ≤ y) :
    starRpow a x ≤ starRpow a y := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  obtain ⟨_, rfl⟩ := ofSeq_surjective y
  exact ofSeq_le_ofSeq.mpr (((ofSeq_le_ofSeq.mp ha).and (ofSeq_le_ofSeq.mp hxy)).mono
    fun _ ⟨h1, h2⟩ ↦ Real.rpow_le_rpow_of_exponent_le h1 h2)
/-- Strict monotonicity of `starRpow` in the exponent for base `1 < a`. -/
theorem starRpow_lt_starRpow {a x y : ℝ*} (ha : 1 < a) (hxy : x < y) :
    starRpow a x < starRpow a y := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  obtain ⟨_, rfl⟩ := ofSeq_surjective y
  exact ofSeq_lt_ofSeq.mpr (((ofSeq_lt_ofSeq.mp ha).and (ofSeq_lt_ofSeq.mp hxy)).mono
    fun _ ⟨h1, h2⟩ ↦ Real.rpow_lt_rpow_of_exponent_lt h1 h2)
/-- Monotonicity of `starRpow` in the base for nonnegative exponent. -/
theorem starRpow_le_starRpow_left {a b x : ℝ*} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x) :
    starRpow a x ≤ starRpow b x := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective b
  obtain ⟨_, rfl⟩ := ofSeq_surjective x
  exact ofSeq_le_ofSeq.mpr
    (((ofSeq_le_ofSeq.mp ha).and ((ofSeq_le_ofSeq.mp hab).and (ofSeq_le_ofSeq.mp hx))).mono
      fun _ ⟨h1, h2, h3⟩ ↦ Real.rpow_le_rpow h1 h2 h3)
/-- Multiplicativity of `starRpow` in the exponent for positive base. -/
theorem starRpow_add {a : ℝ*} (ha : 0 < a) (x y : ℝ*) :
    starRpow a (x + y) = starRpow a x * starRpow a y := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  obtain ⟨_, rfl⟩ := ofSeq_surjective y
  exact Germ.coe_eq.mpr ((ofSeq_lt_ofSeq.mp ha).mono fun _ hpos ↦ Real.rpow_add hpos _ _)
/-- Inversion law for `starRpow` under negated exponent. -/
theorem starRpow_neg {a : ℝ*} (ha : 0 ≤ a) (x : ℝ*) :
    starRpow a (-x) = (starRpow a x)⁻¹ := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  exact Germ.coe_eq.mpr ((ofSeq_le_ofSeq.mp ha).mono fun _ hnonneg ↦ Real.rpow_neg hnonneg _)
/-- Division law for `starRpow` under subtracted exponent. -/
theorem starRpow_sub {a : ℝ*} (ha : 0 < a) (x y : ℝ*) :
    starRpow a (x - y) = starRpow a x / starRpow a y := by
  rw [sub_eq_add_neg, starRpow_add ha, starRpow_neg ha.le, div_eq_mul_inv]
/-- Nested power law for `starRpow` with nonnegative base. -/
theorem starRpow_mul {a : ℝ*} (ha : 0 ≤ a) (x y : ℝ*) :
    starRpow a (x * y) = starRpow (starRpow a x) y := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective x
  obtain ⟨_, rfl⟩ := ofSeq_surjective y
  exact Germ.coe_eq.mpr ((ofSeq_le_ofSeq.mp ha).mono fun _ hnonneg ↦ Real.rpow_mul hnonneg _ _)

/-- Multiplicativity of `starRpow` in the base. -/
theorem starRpow_mul_base {a b : ℝ*} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ*) :
    starRpow (a * b) x = starRpow a x * starRpow b x := by
  obtain ⟨_, rfl⟩ := ofSeq_surjective a; obtain ⟨_, rfl⟩ := ofSeq_surjective b
  obtain ⟨_, rfl⟩ := ofSeq_surjective x
  exact Germ.coe_eq.mpr (((ofSeq_le_ofSeq.mp ha).and (ofSeq_le_ofSeq.mp hb)).mono
    fun _ ⟨h1, h2⟩ ↦ Real.mul_rpow h1 h2)

@[simp] theorem starRpow_natCast (a : ℝ*) (n : ℕ) : starRpow a (n : ℝ*) = a ^ n := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective a
  exact congrArg ofSeq (funext fun i ↦ Real.rpow_natCast (f i) n)
@[simp] theorem starRpow_intCast (a : ℝ*) (n : ℤ) : starRpow a (n : ℝ*) = a ^ n := by
  obtain ⟨f, rfl⟩ := ofSeq_surjective a
  exact congrArg ofSeq (funext fun i ↦ Real.rpow_intCast (f i) n)

/-- For `0 < C` and `0 < lam`, `(C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)` is
positive. -/
theorem div_starRpow_half_pos {lam C : ℝ} (hC : 0 < C) (hlam : 0 < lam) (N : StarNat) :
    0 < (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2) :=
  div_pos (coe_pos.mpr hC) (starRpow_pos (coe_pos.mpr hlam) _)

/-- For standard `1 < lam` and `C : ℝ`, `(C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)`
is infinitesimal whenever `N` is an infinite nonstandard natural number. -/
theorem infinitesimal_div_starRpow_half_of_isInfiniteNat {lam C : ℝ} (hlam : 1 < lam)
    {N : StarNat} (hN : IsInfiniteNat N) :
    Infinitesimal ((C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal N / 2)) := by
  rw [infinitesimal_iff_forall_lt]; intro δ hδ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|C| / δ) hlam
  have hN_gt : ((2 * m : ℕ) : StarNat) < N := hN (2 * m)
  induction N using Germ.inductionOn with | h f =>
  have hf_gt : ∀ᶠ n in hyperfilter ℕ, 2 * m < f n := Germ.coe_lt.mp hN_gt
  have hdiv : (C : ℝ*) / starRpow (lam : ℝ*) (starNatToReal (f : StarNat) / 2) =
      ofSeq (fun n ↦ C / lam ^ ((f n : ℝ) / 2)) := rfl
  have hbound : ∀ᶠ n in hyperfilter ℕ, |C / lam ^ ((f n : ℝ) / 2)| < δ := by
    refine hf_gt.mono fun n hn ↦ ?_
    have hm_lt : (m : ℝ) < (f n : ℝ) / 2 := by
      have : ((2 * m : ℕ) : ℝ) < (f n : ℝ) := Nat.cast_lt.mpr hn
      push_cast at this; linarith
    have hpow_pos : 0 < lam ^ ((f n : ℝ) / 2) := Real.rpow_pos_of_pos (zero_lt_one.trans hlam) _
    have hpow_lt : |C| / δ < lam ^ ((f n : ℝ) / 2) :=
      hm.trans_eq (Real.rpow_natCast lam m).symm |>.trans
        (Real.rpow_lt_rpow_of_exponent_lt hlam hm_lt)
    rw [abs_div, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos]
    exact ((div_lt_iff₀ hδ).mp hpow_lt).trans_eq (mul_comm _ δ)
  rw [hdiv, abs_lt, ← coe_neg]
  exact ⟨ofSeq_lt_ofSeq.mpr (hbound.mono fun _ h ↦ (abs_lt.mp h).1),
    ofSeq_lt_ofSeq.mpr (hbound.mono fun _ h ↦ (abs_lt.mp h).2)⟩

end HyperrealCarriers

/-! ### 2. Nonstandard metric extension, Robinson criteria, and `starZPow` -/

section NonstandardMetric

open ArchimedeanClass

/-- Nonstandard distance `^*dist x y ∈ ℝ*` on `StarSpace X`. -/
@[expose] def starDist {X : Type*} [Dist X] (x y : StarSpace X) : ℝ* := Germ.map₂ dist x y

lemma starDist_def {X : Type*} [Dist X] (x y : StarSpace X) :
    starDist x y = Germ.map₂ dist x y := rfl
@[simp, grind =] lemma starDist_coe {X : Type*} [Dist X] (f g : ℕ → X) :
    starDist (f : StarSpace X) (g : StarSpace X) = ofSeq (fun n ↦ dist (f n) (g n)) := rfl
@[simp, grind =] lemma starDist_const {X : Type*} [Dist X] (x y : X) :
    starDist (x : StarSpace X) (y : StarSpace X) = (dist x y : ℝ*) := rfl

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

theorem starDist_nonneg (x y : StarSpace X) : 0 ≤ starDist x y :=
  Germ.inductionOn₂ x y fun _ _ ↦ ofSeq_le_ofSeq.mpr (Eventually.of_forall fun _ ↦ dist_nonneg)
@[simp] theorem starDist_self (x : StarSpace X) : starDist x x = 0 :=
  Germ.inductionOn x fun f ↦ congrArg ofSeq (funext fun n ↦ dist_self (f n))
theorem starDist_comm (x y : StarSpace X) : starDist x y = starDist y x :=
  Germ.inductionOn₂ x y fun f g ↦ congrArg ofSeq (funext fun n ↦ dist_comm (f n) (g n))
theorem starDist_triangle (x y z : StarSpace X) :
    starDist x z ≤ starDist x y + starDist y z :=
  Germ.inductionOn₃ x y z fun f g h ↦
    ofSeq_le_ofSeq.mpr (Eventually.of_forall fun n ↦ dist_triangle (f n) (g n) (h n))

end PseudoMetric

@[simp]
theorem starDist_eq_zero_iff {X : Type*} [MetricSpace X] {x y : StarSpace X} :
    starDist x y = 0 ↔ x = y :=
  Germ.inductionOn₂ x y fun f g ↦ by
    change ((fun n ↦ dist (f n) (g n)) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) =
      ((fun _ : ℕ ↦ (0 : ℝ)) : Germ (hyperfilter ℕ : Filter ℕ) ℝ) ↔ _
    rw [Germ.coe_eq, Germ.coe_eq]
    exact Filter.eventually_congr (Eventually.of_forall fun _ ↦ dist_eq_zero)

/-- Infinitesimal proximity `x ~ y` on `StarSpace X`: `starDist x y` is infinitesimal. -/
@[expose] def starInfClose {X : Type*} [Dist X] (x y : StarSpace X) : Prop :=
  Infinitesimal (starDist x y)

lemma starInfClose_def {X : Type*} [Dist X] (x y : StarSpace X) :
    starInfClose x y = Infinitesimal (starDist x y) := rfl
@[grind =] lemma starInfClose_iff {X : Type*} [Dist X] {x y : StarSpace X} :
    starInfClose x y ↔ Infinitesimal (starDist x y) := Iff.rfl

section StarInfClosePseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

theorem starInfClose_iff_forall_lt {x y : StarSpace X} :
    starInfClose x y ↔ ∀ r : ℝ, 0 < r → starDist x y < (r : ℝ*) := by
  rw [starInfClose_iff, infinitesimal_iff_forall_pos_lt_of_nonneg (starDist_nonneg x y)]

@[simp] theorem starInfClose_refl (x : StarSpace X) : starInfClose x x := by simp [starInfClose_iff]
theorem starInfClose_symm {x y : StarSpace X} (h : starInfClose x y) : starInfClose y x := by
  simpa [starInfClose_iff, starDist_comm] using h

theorem starInfClose_trans {x y z : StarSpace X} (hxy : starInfClose x y) (hyz : starInfClose y z) :
    starInfClose x z := by
  rw [starInfClose_iff_forall_lt]; intro r hr
  have h1 := starInfClose_iff_forall_lt.mp hxy (r / 2) (half_pos hr)
  have h2 := starInfClose_iff_forall_lt.mp hyz (r / 2) (half_pos hr)
  have h3 := (starDist_triangle x y z).trans_lt (add_lt_add h1 h2)
  rwa [← coe_add, add_halves] at h3

/-- `starInfClose x (x₀ : StarSpace X)` holds iff `x` belongs to the monad of `x₀`. -/
theorem starInfClose_const_iff_mem_monadSet {x : StarSpace X} {x₀ : X} :
    starInfClose x (x₀ : StarSpace X) ↔ x ∈ (hyperfilter ℕ).monadSet x₀ := by
  induction x using Germ.inductionOn with | h f =>
  rw [Ultrafilter.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds,
    starInfClose_iff_forall_lt]
  refine forall₂_congr fun δ _ ↦ ?_
  change (ofSeq (fun n ↦ dist (f n) x₀) < ofSeq (fun _ ↦ δ)) ↔ _
  rw [ofSeq_lt_ofSeq]

@[simp]
theorem starInfClose_const_iff_eq {Y : Type*} [MetricSpace Y] {x y : Y} :
    starInfClose (x : StarSpace Y) (y : StarSpace Y) ↔ x = y := by
  rw [starInfClose_iff, starDist_const, infinitesimal_const_iff, dist_eq_zero]

private lemma starDist_sub_dist_le {x y : StarSpace X} (x' y' : X) :
    |starDist x y - (dist x' y' : ℝ*)| ≤
      starDist x (x' : StarSpace X) + starDist y (y' : StarSpace X) := by
  rw [abs_sub_le_iff]; constructor
  · have ht1 := starDist_triangle x (x' : StarSpace X) y
    have ht2 := starDist_triangle (x' : StarSpace X) (y' : StarSpace X) y
    rw [starDist_comm (y' : StarSpace X) y, starDist_const] at ht2; linarith
  · have ht1 := starDist_triangle (x' : StarSpace X) x (y' : StarSpace X)
    have ht2 := starDist_triangle x y (y' : StarSpace X)
    rw [starDist_comm (x' : StarSpace X) x, starDist_const] at ht1; linarith

private lemma mk_starDist_nonneg_of_starInfClose {x y : StarSpace X} {x' y' : X}
    (hx : starInfClose x (x' : StarSpace X)) (hy : starInfClose y (y' : StarSpace X)) :
    0 ≤ ArchimedeanClass.mk (starDist x y) := by
  have h1 : starDist x (x' : StarSpace X) < (1 / 2 : ℝ*) := by
    simpa using hx.lt_of_pos (by positivity : (0 : ℝ) < 1 / 2)
  have h2 : starDist y (y' : StarSpace X) < (1 / 2 : ℝ*) := by
    simpa using hy.lt_of_pos (by positivity : (0 : ℝ) < 1 / 2)
  have hlt : starDist x y < coeRingHom (dist x' y' + 1) := by
    have hle := (abs_sub_le_iff.mp (starDist_sub_dist_le (x := x) (y := y) x' y')).1
    change starDist x y < ((dist x' y' + 1 : ℝ) : ℝ*)
    rw [coe_add, coe_one]; linarith
  exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean coeRingHom
    (show coeRingHom 0 ≤ starDist x y by simpa using starDist_nonneg x y) hlt.le

/-- Standard part of `starDist x y` equals `dist x' y'` when `x ~ x'` and `y ~ y'`. -/
theorem stdPart_starDist_eq_dist {x y : StarSpace X} {x' y' : X}
    (hx : starInfClose x (x' : StarSpace X)) (hy : starInfClose y (y' : StarSpace X)) :
    ArchimedeanClass.stdPart (starDist x y) = dist x' y' := by
  have hdiff_inf : Infinitesimal (starDist x y - (dist x' y' : ℝ*)) :=
    Infinitesimal.of_abs_le ((starDist_sub_dist_le x' y').trans_eq
      (abs_of_nonneg (add_nonneg (starDist_nonneg _ _) (starDist_nonneg _ _))).symm)
      (Infinitesimal.add hx hy)
  exact (ArchimedeanClass.mk_sub_pos_iff coeRingHom
    (mk_starDist_nonneg_of_starInfClose hx hy)).mp hdiff_inf

/-- If `x ~ x'`, `y ~ y'`, and `(r : ℝ*) ≤ starDist x y`, then `r ≤ dist x' y'`. -/
theorem le_dist_of_starInfClose {x y : StarSpace X} {x' y' : X}
    (hx : starInfClose x (x' : StarSpace X)) (hy : starInfClose y (y' : StarSpace X))
    {r : ℝ} (hr : (r : ℝ*) ≤ starDist x y) : r ≤ dist x' y' := by
  rw [← stdPart_starDist_eq_dist hx hy]
  exact ArchimedeanClass.le_stdPart_of_le coeRingHom (mk_starDist_nonneg_of_starInfClose hx hy) hr

/-- If `x ~ x'`, `y ~ y'`, and `starDist x y ≤ (r : ℝ*)`, then `dist x' y' ≤ r`. -/
theorem dist_le_of_starInfClose {x y : StarSpace X} {x' y' : X}
    (hx : starInfClose x (x' : StarSpace X)) (hy : starInfClose y (y' : StarSpace X))
    {r : ℝ} (hr : starDist x y ≤ (r : ℝ*)) : dist x' y' ≤ r := by
  rw [← stdPart_starDist_eq_dist hx hy]
  exact ArchimedeanClass.stdPart_le_of_le coeRingHom (mk_starDist_nonneg_of_starInfClose hx hy) hr

end StarInfClosePseudoMetric

/-- **Robinson's Compactness Criterion** for subsets of a metric or pseudometric space. -/
theorem isCompact_forall_mem_starSet_exists_starInfClose {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∀ y ∈ (hyperfilter ℕ).starSet K, ∃ x ∈ K, starInfClose (x : StarSpace X) y := by
  intro y hy
  obtain ⟨x, hxK, hxy⟩ := hK.forall_mem_starSet_exists_mem_monadSet (hyperfilter ℕ) y hy
  exact ⟨x, hxK, starInfClose_symm (starInfClose_const_iff_mem_monadSet.mpr hxy)⟩

/-- **Theorem (`Robinson`)**: a metric space `X` is compact iff every point of `StarSpace X` is
infinitesimally close to a standard point of `X`. -/
theorem robinson_isCompact_iff {X : Type*} [MetricSpace X] :
    CompactSpace X ↔ ∀ y : StarSpace X, ∃ x : X, starInfClose (x : StarSpace X) y := by
  constructor
  · intro _ y
    obtain ⟨x, -, hx⟩ := isCompact_forall_mem_starSet_exists_starInfClose isCompact_univ y (by simp)
    exact ⟨x, hx⟩
  · intro h
    rw [compactSpace_iff_seqCompactSpace, seqCompactSpace_iff]; intro u _
    obtain ⟨x, hx⟩ := h (u : StarSpace X)
    have htend : Tendsto u (hyperfilter ℕ) (𝓝 x) :=
      (Ultrafilter.coe_mem_monadSet_iff_tendsto_nhds (hyperfilter ℕ) u).mp
        (starInfClose_const_iff_mem_monadSet.mp (starInfClose_symm hx))
    have hstep : ∀ (k m : ℕ), ∃ n : ℕ, m < n ∧ dist (u n) x < 1 / ((k : ℝ) + 1) := fun k m ↦
      ((Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_gt_atTop m)).and
        (htend (Metric.ball_mem_nhds x (by positivity)))).exists
    have h0 : ∃ n : ℕ, dist (u n) x < 1 :=
      let ⟨n, _, hn⟩ := hstep 0 0; ⟨n, by simpa using hn⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose h0)
      (fun k prev ↦ Classical.choose (hstep (k + 1) prev))
    have hφ_lt : ∀ k : ℕ, φ k < φ (k + 1) :=
      fun k ↦ (Classical.choose_spec (hstep (k + 1) (φ k))).1
    have hφ_dist : ∀ k : ℕ, dist (u (φ k)) x < 1 / ((k : ℝ) + 1) := fun k ↦ by
      cases k with
      | zero => simpa [φ] using Classical.choose_spec h0
      | succ k => exact (Classical.choose_spec (hstep (k + 1) (φ k))).2
    refine ⟨x, Set.mem_univ x, φ, strictMono_nat_of_lt_succ hφ_lt,
      Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    exact ⟨K, fun k hk ↦ (hφ_dist k).trans_le
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) |>.trans hK⟩

/-- **Proposition (`continuidadnoestandar`)**: `f : X → Y` is continuous at `x₀` iff
`starInfClose x (x₀ : StarSpace X)` implies `starInfClose (x.map f) (f x₀ : StarSpace Y)`. -/
theorem continuousAt_iff_starInfClose {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} {x₀ : X} :
    ContinuousAt f x₀ ↔
      ∀ x : StarSpace X, starInfClose x (x₀ : StarSpace X) →
        starInfClose (x.map f) (f x₀ : StarSpace Y) := by
  constructor
  · intro hf x hx
    rw [starInfClose_const_iff_mem_monadSet] at hx ⊢
    exact hf.map_mem_monadSet (hyperfilter ℕ) hx
  · intro h
    rw [Metric.continuousAt_iff]; by_contra! hnot; obtain ⟨δ, hδ, hbad⟩ := hnot
    have hex : ∀ n : ℕ, ∃ x : X, dist x x₀ < 1 / ((n : ℝ) + 1) ∧ δ ≤ dist (f x) (f x₀) :=
      fun n ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu_dist hu_δ using hex
    have hu_close : starInfClose (u : StarSpace X) (x₀ : StarSpace X) := by
      rw [starInfClose_iff_forall_lt]; intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      change ofSeq (fun n ↦ dist (u n) x₀) < ofSeq (fun _ ↦ r)
      refine ofSeq_lt_ofSeq.mpr
        ((Eventually.filter_mono Nat.hyperfilter_le_atTop (eventually_ge_atTop N)).mono ?_)
      intro n hn
      exact (hu_dist n).trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr)) |>.trans hN
    have hlt := starInfClose_iff_forall_lt.mp (h (u : StarSpace X) hu_close) δ hδ
    have hle : (δ : ℝ*) ≤ starDist ((u : StarSpace X).map f) (f x₀ : StarSpace Y) :=
      ofSeq_le_ofSeq.mpr (Eventually.of_forall hu_δ)
    exact (hle.trans_lt hlt).false

/-- Internal nonstandard integer power `(f ^ n) x` of a homeomorphism `f : X ≃ₜ X` on `StarSpace X`
for `n : StarInt` and `x : StarSpace X`. -/
@[expose]
def starZPow {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : StarInt) (x : StarSpace X) :
    StarSpace X :=
  Germ.map₂ (fun k z ↦ (f ^ k) z) n x
lemma starZPow_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : StarInt) (x : StarSpace X) :
    starZPow f n x = Germ.map₂ (fun k z ↦ (f ^ k) z) n x := rfl
@[simp, grind =]
lemma starZPow_coe {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℕ → ℤ) (z : ℕ → X) :
    starZPow f (k : StarInt) (z : StarSpace X) = ((fun n ↦ (f ^ k n) (z n)) : StarSpace X) := rfl
@[simp, grind =]
theorem starZPow_zero {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (x : StarSpace X) :
    starZPow f 0 x = x :=
  Germ.inductionOn x fun z ↦ by
    change starZPow f (Germ.ofFun (fun _ ↦ (0 : ℤ))) (Germ.ofFun z) = Germ.ofFun z; simp
/-- Additivity of `starZPow` in the nonstandard integer exponent. -/
theorem starZPow_add {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (m n : StarInt)
    (x : StarSpace X) :
    starZPow f (m + n) x = starZPow f m (starZPow f n x) :=
  Germ.inductionOn₃ m n x fun km kn z ↦ by
    change starZPow f (Germ.ofFun (fun i ↦ km i + kn i)) (Germ.ofFun z) = _
    simp [homeomorph_zpow_add_apply]
@[simp, grind =]
theorem starZPow_const_left {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℤ)
    (x : StarSpace X) : starZPow f (k : StarInt) x = x.map ⇑(f ^ k) :=
  Germ.inductionOn x fun _ ↦ rfl
@[grind =]
theorem starZPow_const_right {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : StarInt) (x : X) :
    starZPow f n (x : StarSpace X) = n.map fun k ↦ (f ^ k) x :=
  Germ.inductionOn n fun _ ↦ rfl
@[grind =]
theorem starZPow_const {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (k : ℤ) (x : X) :
    starZPow f (k : StarInt) (x : StarSpace X) = ((f ^ k) x : StarSpace X) := rfl
/-- For any fixed `n : StarInt`, `starZPow f n` is injective on `StarSpace X`. -/
theorem starZPow_injective {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : StarInt) :
    Function.Injective (starZPow f n) := fun x y hxy ↦ by
  have h1 := congrArg (starZPow f (-n)) hxy
  rwa [← starZPow_add, ← starZPow_add, neg_add_cancel, starZPow_zero, starZPow_zero] at h1

/-- Standard integer powers of a homeomorphism preserve infinitesimal proximity to standard
points. -/
theorem continuous_starZPow_const_infClose {X : Type*} [MetricSpace X] (f : X ≃ₜ X)
    (n : ℤ) {x : StarSpace X} {x₀ : X}
    (hx : starInfClose x (x₀ : StarSpace X)) :
    starInfClose (starZPow f (n : StarInt) x) (((f ^ n) x₀) : StarSpace X) := by
  rw [starZPow_const_left]
  exact continuousAt_iff_starInfClose.mp (f ^ n).continuous.continuousAt x hx

end NonstandardMetric

end

end Papers.arxiv_2412_10201
