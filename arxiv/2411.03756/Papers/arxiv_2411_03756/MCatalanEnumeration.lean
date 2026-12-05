module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration of Bounded Monotone Sequences with Diagonal Hits

Combinatorial generating-series and Lagrange–Bürmann proof of the Chen–Wang–Yang–Zhao enumeration
formula for $m$-subdiagonal monotone integer sequences with a prescribed number of diagonal hits,
supporting the $m$-Catalan arrangement region-level formula in `arXiv:2411.03756` (Ningxin Zhang,
*Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions*).

## Main declarations

- **Shifted subdiagonal sequences and recurrences**: `ShiftedSubdiagSeq`,
  `card_shiftedSubdiagSeq_zero`, `shiftedSubdiagZeroEquiv`, `card_shiftedSubdiagSeq_succ_zero`,
  `shiftedSubdiagSuccEquiv`, `card_shiftedSubdiagSeq_succ`.
- **Generating series and Raney Fuss–Catalan identification**: `shiftedSubdiagSeries`,
  `shiftedSubdiagSeries_zero_eq`, `shiftedSubdiagSeries_succ`, `shiftedSubdiagSeries_eq_pow`,
  `shiftedSubdiagSeries_zero_eq_raneyCatalanSeries`.
- **Subdiagonal hit sequences and primitive blocks**: `SubdiagHitSeq`, `subdiagHitCount`,
  `PrimSubdiagSeq`, `primSubdiagSeqEquiv`, `primSubdiagSeries`, `primSubdiagSeries_eq_X_mul_pow`.
- **Hit-count decomposition and Lagrange–Bürmann enumeration**: `subdiagHitSuccEquiv`,
  `card_subdiagHitSeq_eq_coeff`, `mul_coeff_raneyCatalanSeries_pow_eq_choose`,
  `mul_card_subdiagHitSeq_eq_choose`.

## Source correspondence

- `main.tex` Section 3.3 (lines 427–434): combinatorial
  enumeration component of Theorem 3.4 (Chen–Wang–Yang–Zhao, `arXiv:2410.10198`) via shifted
  subdiagonal generating series and division-free Lagrange–Bürmann inversion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset PowerSeries

/-! ### 1. Shifted subdiagonal monotone sequences and their recurrences -/

section ShiftedSubdiag

/-- Monotone sequences `t : Fin N → ℕ` bounded above by `t j ≤ m * j + r`. -/
@[expose]
def ShiftedSubdiagSeq (N m r : ℕ) : Type :=
  {t : Fin N → ℕ // Monotone t ∧ ∀ j : Fin N, t j ≤ m * j.val + r}

/-- `ShiftedSubdiagSeq N m r` is finite via its embedding into `Fin N → Fin (m * N + r + 1)`. -/
noncomputable instance instFintypeShiftedSubdiagSeq (N m r : ℕ) :
    Fintype (ShiftedSubdiagSeq N m r) := by
  classical
  refine Fintype.ofInjective
    (fun t : ShiftedSubdiagSeq N m r ↦ fun j : Fin N ↦
      (⟨t.1 j, by
        have hlt : j.val < N := j.isLt
        have hle : t.1 j ≤ m * j.val + r := t.2.2 j
        have hm : m * j.val ≤ m * N := Nat.mul_le_mul_left m hlt.le
        omega⟩ : Fin (m * N + r + 1))) ?_
  intro t₁ t₂ h
  exact Subtype.ext (funext fun j ↦ congrArg Fin.val (congrFun h j))

/-- At length `0`, there is a unique shifted subdiagonal sequence. -/
@[simp]
theorem card_shiftedSubdiagSeq_zero (m r : ℕ) :
    Fintype.card (ShiftedSubdiagSeq 0 m r) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun t ↦ ?_⟩
  exact Subtype.ext (funext fun j ↦ Fin.elim0 j)

private lemma monotone_fin_cons_zero {N : ℕ} {f : Fin N → ℕ} (hf : Monotone f) :
    Monotone (Fin.cons 0 f) := by
  intro i j hij
  induction i using Fin.cases with
  | zero => simp
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ j' =>
      simp only [Fin.cons_succ]
      exact hf (Fin.succ_le_succ_iff.mp hij)

/-- Dropping the initial coordinate `t 0 = 0` gives a bijection between
`ShiftedSubdiagSeq (N + 1) m 0` and `ShiftedSubdiagSeq N m m`. -/
def shiftedSubdiagZeroEquiv (N m : ℕ) :
    ShiftedSubdiagSeq (N + 1) m 0 ≃ ShiftedSubdiagSeq N m m where
  toFun t :=
    ⟨fun j ↦ t.1 j.succ,
      fun _ _ h ↦ t.2.1 (Fin.succ_le_succ_iff.mpr h),
      fun j ↦ by
        have h := t.2.2 j.succ
        simpa [Fin.val_succ, Nat.mul_add, Nat.mul_one] using h⟩
  invFun u :=
    ⟨Fin.cons 0 u.1,
      monotone_fin_cons_zero u.2.1,
      fun j ↦ by
        induction j using Fin.cases with
        | zero => simp
        | succ j' =>
          have h := u.2.2 j'
          simp only [Fin.cons_succ, Fin.val_succ]
          nlinarith⟩
  left_inv t := by
    refine Subtype.ext (funext fun j ↦ ?_)
    induction j using Fin.cases with
    | zero =>
      have h0 : t.1 0 ≤ m * (0 : Fin (N + 1)).val + 0 := t.2.2 0
      exact (by simpa using h0 : t.1 0 = 0).symm
    | succ j' => simp
  right_inv u := by
    refine Subtype.ext (funext fun j ↦ ?_)
    simp

/-- Cardinality shift `|ShiftedSubdiagSeq (N + 1) m 0| = |ShiftedSubdiagSeq N m m|`. -/
theorem card_shiftedSubdiagSeq_succ_zero (N m : ℕ) :
    Fintype.card (ShiftedSubdiagSeq (N + 1) m 0) = Fintype.card (ShiftedSubdiagSeq N m m) :=
  Fintype.card_congr (shiftedSubdiagZeroEquiv N m)

private noncomputable def upperHitSet {N m r : ℕ} (t : ShiftedSubdiagSeq N m (r + 1)) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦ t.1 j = m * j.val + (r + 1)

private lemma mem_upperHitSet {N m r : ℕ} {t : ShiftedSubdiagSeq N m (r + 1)} {j : Fin N} :
    j ∈ upperHitSet t ↔ t.1 j = m * j.val + (r + 1) := by
  classical
  simp [upperHitSet]

private lemma sigma_shifted_ext {N m r : ℕ} {j₁ j₂ : Fin N}
    {p₁ : ShiftedSubdiagSeq j₁.val m r} {q₁ : ShiftedSubdiagSeq (N - 1 - j₁.val) m m}
    {p₂ : ShiftedSubdiagSeq j₂.val m r} {q₂ : ShiftedSubdiagSeq (N - 1 - j₂.val) m m}
    (hj : j₁ = j₂)
    (hp : ∀ (a : ℕ) (h1 : a < j₁.val) (h2 : a < j₂.val), p₁.1 ⟨a, h1⟩ = p₂.1 ⟨a, h2⟩)
    (hq : ∀ (b : ℕ) (h1 : b < N - 1 - j₁.val) (h2 : b < N - 1 - j₂.val),
      q₁.1 ⟨b, h1⟩ = q₂.1 ⟨b, h2⟩) :
    (⟨j₁, (p₁, q₁)⟩ :
      Σ j : Fin N, ShiftedSubdiagSeq j.val m r × ShiftedSubdiagSeq (N - 1 - j.val) m m) =
      ⟨j₂, (p₂, q₂)⟩ := by
  subst hj
  congr 1
  exact Prod.ext (Subtype.ext (funext fun x ↦ hp x.val x.isLt x.isLt))
    (Subtype.ext (funext fun x ↦ hq x.val x.isLt x.isLt))

private noncomputable def shiftedSplitFun {N m r : ℕ}
    (t : ShiftedSubdiagSeq N m (r + 1)) :
    ShiftedSubdiagSeq N m r ⊕
      Σ j : Fin N, ShiftedSubdiagSeq j.val m r × ShiftedSubdiagSeq (N - 1 - j.val) m m :=
  if h : (upperHitSet t).Nonempty then
    let j₀ := (upperHitSet t).min' h
    have hj₀_mem : j₀ ∈ upperHitSet t := Finset.min'_mem _ h
    have hj₀_eq : t.1 j₀ = m * j₀.val + (r + 1) := mem_upperHitSet.mp hj₀_mem
    have hpre : ∀ i : Fin N, i.val < j₀.val → t.1 i ≤ m * i.val + r := by
      intro i hi
      have hnot : i ∉ upperHitSet t := fun hm ↦
        Nat.not_lt_of_ge (Finset.min'_le _ i hm) hi
      have hne : t.1 i ≠ m * i.val + (r + 1) := mt mem_upperHitSet.mpr hnot
      have hle := t.2.2 i
      omega
    Sum.inr
      ⟨j₀,
        ⟨fun a ↦ t.1 ⟨a.val, lt_trans a.isLt j₀.isLt⟩,
          fun _ _ hab ↦ t.2.1 (Fin.mk_le_mk.mpr hab),
          fun a ↦ hpre ⟨a.val, lt_trans a.isLt j₀.isLt⟩ a.isLt⟩,
        ⟨fun b ↦ t.1 ⟨j₀.val + 1 + b.val, by omega⟩ - (m * j₀.val + r + 1),
          fun _ _ hab ↦ Nat.sub_le_sub_right (t.2.1 (Fin.mk_le_mk.mpr (by omega))) _,
          fun b ↦ by
            have hle := t.2.2 ⟨j₀.val + 1 + b.val, by omega⟩
            dsimp only
            dsimp only at hle
            have hmul : m * (j₀.val + 1 + b.val) = m * j₀.val + m + m * b.val := by ring
            rw [hmul] at hle
            omega⟩⟩
  else
    Sum.inl
      ⟨t.1, t.2.1, fun j ↦ by
        have hnot : j ∉ upperHitSet t := fun hm ↦ h ⟨j, hm⟩
        have hne : t.1 j ≠ m * j.val + (r + 1) := mt mem_upperHitSet.mpr hnot
        have hle := t.2.2 j
        omega⟩

private def shiftedJoinFun {N m r : ℕ}
    (x : ShiftedSubdiagSeq N m r ⊕
      Σ j : Fin N, ShiftedSubdiagSeq j.val m r × ShiftedSubdiagSeq (N - 1 - j.val) m m) :
    ShiftedSubdiagSeq N m (r + 1) :=
  match x with
  | Sum.inl t => ⟨t.1, t.2.1, fun j ↦ le_trans (t.2.2 j) (Nat.le_succ _)⟩
  | Sum.inr ⟨j₀, p, q⟩ =>
    let f : Fin N → ℕ := fun i ↦
      if hi : i.val < j₀.val then p.1 ⟨i.val, hi⟩
      else if h2 : i.val = j₀.val then m * j₀.val + (r + 1)
      else (m * j₀.val + r + 1) + q.1 ⟨i.val - (j₀.val + 1), by have := i.isLt; omega⟩
    ⟨f,
      by
        intro i₁ i₂ hi
        have hi_val : i₁.val ≤ i₂.val := hi
        dsimp only [f]
        split_ifs with h1 h2 h3 h4 h5
        · exact p.2.1 (Fin.mk_le_mk.mpr hi_val)
        · have hp1 := p.2.2 ⟨i₁.val, h1⟩
          dsimp only at hp1
          have hm1 : m * i₁.val ≤ m * j₀.val := Nat.mul_le_mul_left m h1.le
          omega
        · have hp1 := p.2.2 ⟨i₁.val, h1⟩
          dsimp only at hp1
          have hm1 : m * i₁.val ≤ m * j₀.val := Nat.mul_le_mul_left m h1.le
          omega
        · omega
        · exact le_rfl
        · omega
        · omega
        · omega
        · have hsub : i₁.val - (j₀.val + 1) ≤ i₂.val - (j₀.val + 1) := by omega
          exact Nat.add_le_add_left (q.2.1 (Fin.mk_le_mk.mpr hsub)) _,
      by
        intro i
        dsimp only [f]
        split_ifs with h1 h2
        · exact le_trans (p.2.2 ⟨i.val, h1⟩) (Nat.le_succ _)
        · rw [h2]
        · have hq := q.2.2 ⟨i.val - (j₀.val + 1), by have := i.isLt; omega⟩
          dsimp only at hq
          have hid : j₀.val + 1 + (i.val - (j₀.val + 1)) = i.val := by omega
          have hmul : m * i.val = m * j₀.val + m + m * (i.val - (j₀.val + 1)) := by
            conv_lhs => rw [← hid]
            ring
          omega⟩

/-- Partitioning `ShiftedSubdiagSeq N m (r + 1)` at the least index `j` where
`t j = m * j + r + 1`. -/
noncomputable def shiftedSubdiagSuccEquiv (N m r : ℕ) :
    ShiftedSubdiagSeq N m (r + 1) ≃
      ShiftedSubdiagSeq N m r ⊕
        Σ j : Fin N, ShiftedSubdiagSeq j.val m r × ShiftedSubdiagSeq (N - 1 - j.val) m m where
  toFun := shiftedSplitFun
  invFun := shiftedJoinFun
  left_inv t := by
    dsimp only [shiftedSplitFun]
    split_ifs with h
    · refine Subtype.ext (funext fun i ↦ ?_)
      dsimp only [shiftedJoinFun]
      set j₀ := (upperHitSet t).min' h
      have hj₀_eq : t.1 j₀ = m * j₀.val + (r + 1) :=
        mem_upperHitSet.mp (Finset.min'_mem _ h)
      split_ifs with h1 h2
      · rfl
      · exact hj₀_eq.symm.trans (congrArg t.1 (Fin.ext h2.symm))
      · have hle : j₀ ≤ i := Fin.le_def.mpr (by omega)
        have htle : m * j₀.val + r + 1 ≤ t.1 i := by
          have := t.2.1 hle
          omega
        have hid : j₀.val + 1 + (i.val - (j₀.val + 1)) = i.val := by omega
        have heq : t.1 ⟨j₀.val + 1 + (i.val - (j₀.val + 1)), by omega⟩ = t.1 i :=
          congrArg t.1 (Fin.ext hid)
        change (m * j₀.val + r + 1) +
            (t.1 ⟨j₀.val + 1 + (i.val - (j₀.val + 1)), by omega⟩ - (m * j₀.val + r + 1)) = t.1 i
        rw [heq]
        omega
    · rfl
  right_inv x := by
    rcases x with t | ⟨j₀, p, q⟩
    · have hempty : ¬ (upperHitSet (shiftedJoinFun (Sum.inl t))).Nonempty := by
        rintro ⟨j, hj⟩
        have heq := mem_upperHitSet.mp hj
        have hle := t.2.2 j
        dsimp only [shiftedJoinFun] at heq
        omega
      dsimp only [shiftedSplitFun]
      rw [dite_eq_right hempty]
      rfl
    · have hj₀_in : j₀ ∈ upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩)) := by
        rw [mem_upperHitSet]
        dsimp only [shiftedJoinFun]
        simp
      have hne : (upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).Nonempty := ⟨j₀, hj₀_in⟩
      have hmin : (upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).min' hne = j₀ := by
        refine le_antisymm (Finset.min'_le _ j₀ hj₀_in) ?_
        refine Finset.le_min' _ _ _ fun i hi ↦ ?_
        by_contra hlt
        have hi_lt : i.val < j₀.val := Nat.lt_of_not_ge hlt
        have heq := mem_upperHitSet.mp hi
        dsimp only [shiftedJoinFun] at heq
        rw [dite_eq_left hi_lt] at heq
        have hp := p.2.2 ⟨i.val, hi_lt⟩
        dsimp only at hp
        omega
      dsimp only [shiftedSplitFun]
      rw [dite_eq_left hne]
      refine congrArg Sum.inr ?_
      refine sigma_shifted_ext hmin ?_ ?_
      · intro a ha1 ha2
        dsimp only [shiftedJoinFun]
        have ha' : a < j₀.val := by rw [← hmin]; exact ha1
        rw [dite_eq_left ha']
      · intro b hb1 hb2
        have hjv : ((upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).min' hne).val = j₀.val :=
          congrArg Fin.val hmin
        have hidx :
            (⟨((upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).min' hne).val + 1 + b,
              by omega⟩ : Fin N) = ⟨j₀.val + 1 + b, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        change (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩)).1
            ⟨((upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).min' hne).val + 1 + b,
              by omega⟩ -
            (m * ((upperHitSet (shiftedJoinFun (Sum.inr ⟨j₀, p, q⟩))).min' hne).val + r + 1) =
          q.1 ⟨b, hb2⟩
        rw [hidx, hjv]
        dsimp only [shiftedJoinFun]
        have hlt1 : ¬ (j₀.val + 1 + b < j₀.val) := by omega
        have heq1 : ¬ (j₀.val + 1 + b = j₀.val) := by omega
        have hsub : j₀.val + 1 + b - (j₀.val + 1) = b := by omega
        rw [dite_eq_right hlt1, dite_eq_right heq1]
        have hqeq : q.1 ⟨j₀.val + 1 + b - (j₀.val + 1), by omega⟩ = q.1 ⟨b, hb2⟩ :=
          congrArg q.1 (Fin.ext hsub)
        rw [hqeq]
        omega

/-- Cardinality recurrence for `ShiftedSubdiagSeq N m (r + 1)`. -/
theorem card_shiftedSubdiagSeq_succ (N m r : ℕ) :
    Fintype.card (ShiftedSubdiagSeq N m (r + 1)) =
      Fintype.card (ShiftedSubdiagSeq N m r) +
        ∑ j : Fin N,
          Fintype.card (ShiftedSubdiagSeq j.val m r) *
            Fintype.card (ShiftedSubdiagSeq (N - 1 - j.val) m m) := by
  rw [Fintype.card_congr (shiftedSubdiagSuccEquiv N m r), Fintype.card_sum, Fintype.card_sigma]
  simp [Fintype.card_prod]

end ShiftedSubdiag

/-! ### 2. Generating series and Raney Fuss–Catalan identification -/

section GeneratingSeries

/-- Ordinary generating series of `Fintype.card (ShiftedSubdiagSeq N m r)` in `PowerSeries ℕ`. -/
noncomputable def shiftedSubdiagSeries (m r : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun N ↦ Fintype.card (ShiftedSubdiagSeq N m r)

/-- Explicit unfolding formula for `shiftedSubdiagSeries`. -/
theorem shiftedSubdiagSeries_def (m r : ℕ) :
    shiftedSubdiagSeries m r = PowerSeries.mk fun N ↦ Fintype.card (ShiftedSubdiagSeq N m r) := by
  rfl

@[simp]
theorem coeff_shiftedSubdiagSeries (m r N : ℕ) :
    PowerSeries.coeff N (shiftedSubdiagSeries m r) = Fintype.card (ShiftedSubdiagSeq N m r) := by
  rw [shiftedSubdiagSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_shiftedSubdiagSeries_zero (m : ℕ) :
    PowerSeries.constantCoeff (shiftedSubdiagSeries m 0) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedSubdiagSeries,
    card_shiftedSubdiagSeq_zero]

/-- Functional identity `shiftedSubdiagSeries m 0 = 1 + X * shiftedSubdiagSeries m m`. -/
theorem shiftedSubdiagSeries_zero_eq (m : ℕ) :
    shiftedSubdiagSeries m 0 = 1 + PowerSeries.X * shiftedSubdiagSeries m m := by
  ext N
  cases N with
  | zero => simp
  | succ k =>
    simp [card_shiftedSubdiagSeq_succ_zero]

/-- Multiplicative recurrence `shiftedSubdiagSeries m (r + 1) = G * shiftedSubdiagSeries m 0`. -/
theorem shiftedSubdiagSeries_succ (m r : ℕ) :
    shiftedSubdiagSeries m (r + 1) = shiftedSubdiagSeries m r * shiftedSubdiagSeries m 0 := by
  ext N
  rw [coeff_shiftedSubdiagSeries, card_shiftedSubdiagSeq_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (shiftedSubdiagSeries m r) *
        PowerSeries.coeff b (shiftedSubdiagSeries m 0)),
    Finset.sum_range_succ, Nat.sub_self, coeff_shiftedSubdiagSeries, coeff_shiftedSubdiagSeries,
    card_shiftedSubdiagSeq_zero, mul_one,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ Fintype.card (ShiftedSubdiagSeq j m r) *
        Fintype.card (ShiftedSubdiagSeq (N - 1 - j) m m)),
    add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j < N := Finset.mem_range.mp hj
  have hsub : N - j = (N - 1 - j) + 1 := by omega
  rw [coeff_shiftedSubdiagSeries, coeff_shiftedSubdiagSeries, hsub,
    card_shiftedSubdiagSeq_succ_zero]

/-- Power formula `shiftedSubdiagSeries m r = shiftedSubdiagSeries m 0 ^ (r + 1)`. -/
theorem shiftedSubdiagSeries_eq_pow (m r : ℕ) :
    shiftedSubdiagSeries m r = shiftedSubdiagSeries m 0 ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [shiftedSubdiagSeries_succ, ih, ← pow_succ]

/-- The series `shiftedSubdiagSeries m 0` coincides with
`PowerSeries.raneyCatalanSeries (m + 1)`. -/
theorem shiftedSubdiagSeries_zero_eq_raneyCatalanSeries (m : ℕ) :
    shiftedSubdiagSeries m 0 = PowerSeries.raneyCatalanSeries (m + 1) := by
  have hrec :
      shiftedSubdiagSeries m 0 = 1 + PowerSeries.X * shiftedSubdiagSeries m 0 ^ (m + 1) := by
    calc
      shiftedSubdiagSeries m 0 = 1 + PowerSeries.X * shiftedSubdiagSeries m m :=
        shiftedSubdiagSeries_zero_eq m
      _ = 1 + PowerSeries.X * shiftedSubdiagSeries m 0 ^ (m + 1) := by
        rw [shiftedSubdiagSeries_eq_pow]
  have hZ :
      (shiftedSubdiagSeries m 0).map (Nat.castRingHom ℤ) =
        1 + PowerSeries.X * ((shiftedSubdiagSeries m 0).map (Nat.castRingHom ℤ)) ^ (m + 1) := by
    have hm := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) hrec
    simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] using hm
  have heq :
      (shiftedSubdiagSeries m 0).map (Nat.castRingHom ℤ) =
        (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom ℤ) :=
    (PowerSeries.eq_map_raneyCatalanSeries_iff (m + 1)).mpr hZ
  ext N
  apply Nat.cast_injective (R := ℤ)
  simpa only [PowerSeries.coeff_map, Nat.coe_castRingHom] using congrArg (PowerSeries.coeff N) heq

end GeneratingSeries

/-! ### 3. Subdiagonal hit sequences and primitive blocks -/

section SubdiagHits

/-- Monotone `m`-subdiagonal sequences starting at `0` (`s 0 = 0` when `n > 0`). -/
@[expose]
def SubdiagHitSeq (n m : ℕ) : Type :=
  {s : Fin n → ℕ // (∀ h : 0 < n, s ⟨0, h⟩ = 0) ∧ Monotone s ∧ ∀ j : Fin n, s j ≤ m * j.val}

/-- `SubdiagHitSeq n m` is finite via its embedding into `Fin n → Fin (m * n + 1)`. -/
noncomputable instance instFintypeSubdiagHitSeq (n m : ℕ) : Fintype (SubdiagHitSeq n m) := by
  classical
  refine Fintype.ofInjective
    (fun s : SubdiagHitSeq n m ↦ fun j : Fin n ↦
      (⟨s.1 j, by
        have hlt : j.val < n := j.isLt
        have hle : s.1 j ≤ m * j.val := s.2.2.2 j
        have hm : m * j.val ≤ m * n := Nat.mul_le_mul_left m hlt.le
        omega⟩ : Fin (m * n + 1))) ?_
  intro s₁ s₂ h
  exact Subtype.ext (funext fun j ↦ congrArg Fin.val (congrFun h j))

/-- Number of diagonal hits `j : Fin n` with `s j = m * j` for `s : SubdiagHitSeq n m`. -/
def subdiagHitCount {n m : ℕ} (s : SubdiagHitSeq n m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ s.1 j = m * j.val).card

/-- Explicit unfolding formula for `subdiagHitCount`. -/
theorem subdiagHitCount_def {n m : ℕ} (s : SubdiagHitSeq n m) :
    subdiagHitCount s = (Finset.univ.filter fun j : Fin n ↦ s.1 j = m * j.val).card := by
  rfl

/-- At length `0`, there is a unique subdiagonal hit sequence. -/
@[simp]
theorem card_subdiagHitSeq_zero (m : ℕ) : Fintype.card (SubdiagHitSeq 0 m) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨Fin.elim0, fun h ↦ absurd h (Nat.not_lt_zero 0),
    fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun s ↦ ?_⟩
  exact Subtype.ext (funext fun j ↦ Fin.elim0 j)

@[simp]
theorem subdiagHitCount_zero {m : ℕ} (s : SubdiagHitSeq 0 m) : subdiagHitCount s = 0 := by
  simp [subdiagHitCount_def]

/-- For `1 ≤ n`, index `0` is always a diagonal hit, so `1 ≤ subdiagHitCount s`. -/
theorem subdiagHitCount_pos {n m : ℕ} (hn : 1 ≤ n) (s : SubdiagHitSeq n m) :
    1 ≤ subdiagHitCount s := by
  rw [subdiagHitCount_def]
  refine Finset.card_pos.mpr ⟨⟨0, hn⟩, ?_⟩
  simp [s.2.1 hn]

/-- Primitive subdiagonal sequences (`1 ≤ d`) having no diagonal hits at nonzero indices. -/
@[expose]
def PrimSubdiagSeq (d m : ℕ) : Type :=
  {s : SubdiagHitSeq d m // 1 ≤ d ∧ ∀ j : Fin d, j.val ≠ 0 → s.1 j < m * j.val}

/-- `PrimSubdiagSeq d m` is finite as a subtype of `SubdiagHitSeq d m`. -/
noncomputable instance instFintypePrimSubdiagSeq (d m : ℕ) : Fintype (PrimSubdiagSeq d m) := by
  classical
  exact Subtype.fintype _

/-- At length `0`, there are no primitive subdiagonal sequences. -/
@[simp]
theorem card_primSubdiagSeq_zero (m : ℕ) : Fintype.card (PrimSubdiagSeq 0 m) = 0 := by
  have hempty : IsEmpty (PrimSubdiagSeq 0 m) := ⟨fun p ↦ by have := p.2.1; omega⟩
  exact Fintype.card_eq_zero

/-- For `1 ≤ m`, dropping index `0` identifies `PrimSubdiagSeq (d + 1) m` with
`ShiftedSubdiagSeq d m (m - 1)`. -/
def primSubdiagSeqEquiv (d m : ℕ) (hm : 1 ≤ m) :
    PrimSubdiagSeq (d + 1) m ≃ ShiftedSubdiagSeq d m (m - 1) where
  toFun p :=
    ⟨fun j ↦ p.1.1 j.succ,
      fun _ _ h ↦ p.1.2.2.1 (Fin.succ_le_succ_iff.mpr h),
      fun j ↦ by
        have hlt := p.2.2 j.succ (by simp)
        dsimp only
        have heq : m * j.succ.val = m * j.val + m := by
          simp only [Fin.val_succ]
          ring
        omega⟩
  invFun t :=
    ⟨⟨Fin.cons 0 t.1,
        fun _ ↦ by simp,
        monotone_fin_cons_zero t.2.1,
        fun j ↦ by
          induction j using Fin.cases with
          | zero => simp
          | succ j' =>
            have ht := t.2.2 j'
            simp only [Fin.cons_succ, Fin.val_succ]
            have heq : m * (j'.val + 1) = m * j'.val + m := by ring
            omega⟩,
      Nat.succ_pos d,
      fun j hj ↦ by
        induction j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ j' =>
          have ht := t.2.2 j'
          simp only [Fin.cons_succ, Fin.val_succ]
          have heq : m * (j'.val + 1) = m * j'.val + m := by ring
          omega⟩
  left_inv p := by
    refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
    induction j using Fin.cases with
    | zero => exact (p.1.2.1 (Nat.succ_pos d)).symm
    | succ j' => simp
  right_inv t := by
    refine Subtype.ext (funext fun j ↦ ?_)
    simp

/-- Ordinary generating series of `Fintype.card (PrimSubdiagSeq d m)` in `PowerSeries ℕ`. -/
noncomputable def primSubdiagSeries (m : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun d ↦ Fintype.card (PrimSubdiagSeq d m)

/-- Explicit unfolding formula for `primSubdiagSeries`. -/
theorem primSubdiagSeries_def (m : ℕ) :
    primSubdiagSeries m = PowerSeries.mk fun d ↦ Fintype.card (PrimSubdiagSeq d m) := by
  rfl

@[simp]
theorem coeff_primSubdiagSeries (m d : ℕ) :
    PowerSeries.coeff d (primSubdiagSeries m) = Fintype.card (PrimSubdiagSeq d m) := by
  rw [primSubdiagSeries_def, PowerSeries.coeff_mk]

/-- For `1 ≤ m`, `primSubdiagSeries m = X * PowerSeries.raneyCatalanSeries (m + 1) ^ m`. -/
theorem primSubdiagSeries_eq_X_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    primSubdiagSeries m = PowerSeries.X * PowerSeries.raneyCatalanSeries (m + 1) ^ m := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hpow : shiftedSubdiagSeries m 0 ^ m = shiftedSubdiagSeries m (m - 1) := by
    rw [shiftedSubdiagSeries_eq_pow m (m - 1), hm_eq]
  rw [← shiftedSubdiagSeries_zero_eq_raneyCatalanSeries, hpow]
  ext d
  cases d with
  | zero => simp
  | succ d' =>
    simp only [coeff_primSubdiagSeries, PowerSeries.coeff_succ_X_mul, coeff_shiftedSubdiagSeries]
    exact Fintype.card_congr (primSubdiagSeqEquiv d' m hm)

end SubdiagHits

/-! ### 4. Hit-count decomposition and Lagrange–Bürmann enumeration formula -/

section Enumeration

private def nzHitSet {n m : ℕ} (s : SubdiagHitSeq n m) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ 0 < j.val ∧ s.1 j = m * j.val

private lemma mem_nzHitSet {n m : ℕ} {s : SubdiagHitSeq n m} {j : Fin n} :
    j ∈ nzHitSet s ↔ 0 < j.val ∧ s.1 j = m * j.val := by
  simp [nzHitSet]

private def subdiagTail {n m : ℕ} (s : SubdiagHitSeq n m) {d : ℕ} (hdn : d < n)
    (hsd : s.1 ⟨d, hdn⟩ = m * d) : SubdiagHitSeq (n - d) m :=
  ⟨fun a ↦ s.1 ⟨d + a.val, by omega⟩ - m * d,
    fun _ ↦ by
      have h0 : (⟨d + 0, by omega⟩ : Fin n) = ⟨d, hdn⟩ := Fin.ext (Nat.add_zero d)
      dsimp only
      rw [h0, hsd, Nat.sub_self],
    fun _ _ ha ↦ Nat.sub_le_sub_right (s.2.2.1 (Fin.mk_le_mk.mpr (by omega))) _,
    fun a ↦ by
      have hle := s.2.2.2 ⟨d + a.val, by omega⟩
      dsimp only
      dsimp only at hle
      have hmul : m * (d + a.val) = m * d + m * a.val := by ring
      rw [hmul] at hle
      omega⟩

private lemma sigma_hit_ext {n m k : ℕ} {d₁ d₂ : Fin (n + 1)}
    {p₁ : PrimSubdiagSeq d₁.val m}
    {q₁ : {q : SubdiagHitSeq (n - d₁.val) m // subdiagHitCount q = k}}
    {p₂ : PrimSubdiagSeq d₂.val m}
    {q₂ : {q : SubdiagHitSeq (n - d₂.val) m // subdiagHitCount q = k}}
    (hd : d₁ = d₂)
    (hp : ∀ (i : ℕ) (h1 : i < d₁.val) (h2 : i < d₂.val), p₁.1.1 ⟨i, h1⟩ = p₂.1.1 ⟨i, h2⟩)
    (hq : ∀ (a : ℕ) (h1 : a < n - d₁.val) (h2 : a < n - d₂.val),
      q₁.1.1 ⟨a, h1⟩ = q₂.1.1 ⟨a, h2⟩) :
    (⟨d₁, (p₁, q₁)⟩ :
      Σ d : Fin (n + 1), PrimSubdiagSeq d.val m ×
        {q : SubdiagHitSeq (n - d.val) m // subdiagHitCount q = k}) =
      ⟨d₂, (p₂, q₂)⟩ := by
  subst hd
  congr 1
  exact Prod.ext (Subtype.ext (Subtype.ext (funext fun i ↦ hp i.val i.isLt i.isLt)))
    (Subtype.ext (Subtype.ext (funext fun a ↦ hq a.val a.isLt a.isLt)))

private lemma hitCount_eq_one_add_of_split {n m : ℕ} (s : SubdiagHitSeq n m) (hn : 0 < n)
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (hsd : s.1 ⟨d, hdn⟩ = m * d)
    (hpre : ∀ j : Fin n, 0 < j.val → j.val < d → s.1 j ≠ m * j.val) :
    subdiagHitCount s = 1 + subdiagHitCount (subdiagTail s hdn hsd) := by
  let q : SubdiagHitSeq (n - d) m := subdiagTail s hdn hsd
  let hits := Finset.univ.filter fun j : Fin n ↦ s.1 j = m * j.val
  let qHits := Finset.univ.filter fun a : Fin (n - d) ↦ q.1 a = m * a.val
  let emb : Fin (n - d) ↪ Fin n :=
    ⟨fun a ↦ ⟨d + a.val, by omega⟩, fun a₁ a₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hnot : (⟨0, hn⟩ : Fin n) ∉ qHits.map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro a _ h0
    have hval : d + a.val = 0 := congrArg Fin.val h0
    omega
  have heq : hits = insert ⟨0, hn⟩ (qHits.map emb) := by
    ext j
    simp only [hits, qHits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, emb]
    constructor
    · intro hj
      by_cases hj0 : j.val = 0
      · exact Or.inl (Fin.ext hj0)
      · have hdj : d ≤ j.val := by
          by_contra hlt
          exact hpre j (Nat.pos_of_ne_zero hj0) (Nat.lt_of_not_ge hlt) hj
        refine Or.inr ⟨⟨j.val - d, by omega⟩, ?_, Fin.ext (Nat.add_sub_of_le hdj)⟩
        have htle : m * d ≤ s.1 j := by
          rw [← hsd]
          exact s.2.2.1 (Fin.mk_le_mk.mpr hdj)
        have hjeq : s.1 ⟨d + (j.val - d), by omega⟩ = s.1 j :=
          congrArg s.1 (Fin.ext (Nat.add_sub_of_le hdj))
        have hmul : m * j.val = m * d + m * (j.val - d) := by
          conv_lhs => rw [show j.val = d + (j.val - d) by omega]
          ring
        change s.1 ⟨d + (j.val - d), by omega⟩ - m * d = m * (j.val - d)
        rw [hjeq]
        omega
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · simpa using s.2.1 hn
      · have htle : m * d ≤ s.1 ⟨d + a.val, by omega⟩ := by
          rw [← hsd]
          exact s.2.2.1 (Fin.mk_le_mk.mpr (Nat.le_add_right d a.val))
        have hmul : m * (d + a.val) = m * d + m * a.val := by ring
        change s.1 ⟨d + a.val, by omega⟩ - m * d = m * a.val at ha
        change s.1 ⟨d + a.val, by omega⟩ = m * (d + a.val)
        omega
  rw [subdiagHitCount_def, subdiagHitCount_def]
  change hits.card = 1 + qHits.card
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, add_comm]

private def hitSplitFun {n m k : ℕ} (x : {s : SubdiagHitSeq n m // subdiagHitCount s = k + 1}) :
    Σ d : Fin (n + 1), PrimSubdiagSeq d.val m ×
      {q : SubdiagHitSeq (n - d.val) m // subdiagHitCount q = k} :=
  let s := x.1
  have hn : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn_eq
    have h0 : subdiagHitCount x.1 = 0 := subdiagHitCount_zero x.1
    have hk := x.2
    omega
  if h : (nzHitSet s).Nonempty then
    let j₀ := (nzHitSet s).min' h
    have hj₀_mem := mem_nzHitSet.mp (Finset.min'_mem _ h)
    have hpre : ∀ j : Fin n, 0 < j.val → j.val < j₀.val → s.1 j ≠ m * j.val := by
      intro j hj0 hlt hj_eq
      have hmem : j ∈ nzHitSet s := mem_nzHitSet.mpr ⟨hj0, hj_eq⟩
      exact Nat.not_lt_of_ge (Finset.min'_le _ j hmem) hlt
    let p : PrimSubdiagSeq j₀.val m :=
      ⟨⟨fun i ↦ s.1 ⟨i.val, lt_trans i.isLt j₀.isLt⟩,
          fun _ ↦ s.2.1 hn,
          fun _ _ hi ↦ s.2.2.1 (Fin.mk_le_mk.mpr hi),
          fun i ↦ s.2.2.2 ⟨i.val, lt_trans i.isLt j₀.isLt⟩⟩,
        hj₀_mem.1,
        fun i hi0 ↦ by
          have hne := hpre ⟨i.val, lt_trans i.isLt j₀.isLt⟩ (Nat.pos_of_ne_zero hi0) i.isLt
          have hle := s.2.2.2 ⟨i.val, lt_trans i.isLt j₀.isLt⟩
          dsimp only
          dsimp only at hne hle
          omega⟩
    let q : SubdiagHitSeq (n - j₀.val) m := subdiagTail s j₀.isLt hj₀_mem.2
    have hcnt : subdiagHitCount q = k := by
      have h1 := hitCount_eq_one_add_of_split s hn hj₀_mem.1 j₀.isLt hj₀_mem.2 hpre
      have hk1 := x.2
      change subdiagHitCount s = k + 1 at hk1
      have : subdiagHitCount s = 1 + subdiagHitCount q := h1
      omega
    ⟨⟨j₀.val, by omega⟩, (p, ⟨q, hcnt⟩)⟩
  else
    have hnone : ∀ j : Fin n, 0 < j.val → s.1 j ≠ m * j.val := by
      intro j hj0 hj_eq
      exact h ⟨j, mem_nzHitSet.mpr ⟨hj0, hj_eq⟩⟩
    let p : PrimSubdiagSeq n m :=
      ⟨s, hn, fun j hj0 ↦ by
        have hne := hnone j (Nat.pos_of_ne_zero hj0)
        have hle := s.2.2.2 j
        omega⟩
    let q : SubdiagHitSeq (n - n) m :=
      ⟨fun a ↦ Fin.elim0 ⟨a.val, by omega⟩,
        fun h0 ↦ absurd h0 (by omega),
        fun i ↦ Fin.elim0 ⟨i.val, by omega⟩,
        fun j ↦ Fin.elim0 ⟨j.val, by omega⟩⟩
    have hhits : (Finset.univ.filter fun j : Fin n ↦ s.1 j = m * j.val) = {⟨0, hn⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj_eq
        by_contra hne0
        have hj0 : 0 < j.val := Nat.pos_of_ne_zero (fun h0 ↦ hne0 (Fin.ext h0))
        exact hnone j hj0 hj_eq
      · rintro rfl
        simpa using s.2.1 hn
    have hk0 : k = 0 := by
      have hk1 := x.2
      rw [subdiagHitCount_def, hhits, Finset.card_singleton] at hk1
      omega
    have hcnt : subdiagHitCount q = k := by
      have hempty : (Finset.univ.filter fun a : Fin (n - n) ↦ q.1 a = m * a.val) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun a _ ↦ Nat.not_lt_zero _ (by omega : a.val < 0)
      rw [hk0, subdiagHitCount_def, hempty, Finset.card_empty]
    ⟨⟨n, Nat.lt_succ_self n⟩, (p, ⟨q, hcnt⟩)⟩

private def hitJoinFun {n m k : ℕ}
    (y : Σ d : Fin (n + 1), PrimSubdiagSeq d.val m ×
      {q : SubdiagHitSeq (n - d.val) m // subdiagHitCount q = k}) :
    {s : SubdiagHitSeq n m // subdiagHitCount s = k + 1} :=
  let ⟨d, p, q⟩ := y
  have hd1 : 1 ≤ d.val := p.2.1
  have hdn : d.val ≤ n := Nat.lt_succ_iff.mp d.isLt
  have hn : 0 < n := by omega
  let f : Fin n → ℕ := fun i ↦
    if hi : i.val < d.val then p.1.1 ⟨i.val, hi⟩
    else m * d.val + q.1.1 ⟨i.val - d.val, by omega⟩
  let s : SubdiagHitSeq n m :=
    ⟨f,
      fun _ ↦ by
        dsimp only [f]
        have hd0 : 0 < d.val := hd1
        rw [dite_eq_left hd0]
        exact p.1.2.1 hd0,
      by
        intro i₁ i₂ hi
        have hi_val : i₁.val ≤ i₂.val := hi
        dsimp only [f]
        split_ifs with h1 h2 h3
        · exact p.1.2.2.1 (Fin.mk_le_mk.mpr hi_val)
        · have hp1 := p.1.2.2.2 ⟨i₁.val, h1⟩
          dsimp only at hp1
          have hm1 : m * i₁.val ≤ m * d.val := Nat.mul_le_mul_left m h1.le
          omega
        · omega
        · have hsub : i₁.val - d.val ≤ i₂.val - d.val := by omega
          exact Nat.add_le_add_left (q.1.2.2.1 (Fin.mk_le_mk.mpr hsub)) _,
      by
        intro i
        dsimp only [f]
        split_ifs with h1
        · exact p.1.2.2.2 ⟨i.val, h1⟩
        · have hq := q.1.2.2.2 ⟨i.val - d.val, by omega⟩
          dsimp only at hq
          have hmul : m * i.val = m * d.val + m * (i.val - d.val) := by
            conv_lhs => rw [show i.val = d.val + (i.val - d.val) by omega]
            ring
          omega⟩
  have hcnt : subdiagHitCount s = k + 1 := by
    by_cases hlt : d.val < n
    · have hsd : s.1 ⟨d.val, hlt⟩ = m * d.val := by
        dsimp only [s, f]
        rw [dite_eq_right (Nat.lt_irrefl d.val)]
        have hq0 := q.1.2.1 (by omega : 0 < n - d.val)
        have heq0 : q.1.1 ⟨d.val - d.val, by omega⟩ = q.1.1 ⟨0, by omega⟩ :=
          congrArg q.1.1 (Fin.ext (Nat.sub_self d.val))
        rw [heq0, hq0, add_zero]
      have hpre : ∀ j : Fin n, 0 < j.val → j.val < d.val → s.1 j ≠ m * j.val := by
        intro j hj0 hj_lt
        dsimp only [s, f]
        rw [dite_eq_left hj_lt]
        exact (p.2.2 ⟨j.val, hj_lt⟩ hj0.ne').ne
      have h1 := hitCount_eq_one_add_of_split s hn hd1 hlt hsd hpre
      have hq_eq : subdiagHitCount (subdiagTail s hlt hsd) = subdiagHitCount q.1 := by
        congr 1
        refine Subtype.ext (funext fun a ↦ ?_)
        dsimp only [subdiagTail, s, f]
        have hnot : ¬ (d.val + a.val < d.val) := by omega
        rw [dite_eq_right hnot]
        have hsub : d.val + a.val - d.val = a.val := by omega
        rw [congrArg q.1.1 (Fin.ext hsub)]
        omega
      rw [h1, hq_eq, q.2, add_comm]
    · have hdn_eq : d.val = n := by omega
      have hhits : (Finset.univ.filter fun j : Fin n ↦ s.1 j = m * j.val) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj_eq
          by_contra hne0
          have hj0 : j.val ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
          have hjd : j.val < d.val := by omega
          dsimp only [s, f] at hj_eq
          rw [dite_eq_left hjd] at hj_eq
          exact (p.2.2 ⟨j.val, hjd⟩ hj0).ne hj_eq
        · rintro rfl
          simpa using s.2.1 hn
      have hk0 : k = 0 := by
        have hqk := q.2
        rw [subdiagHitCount_def] at hqk
        have hempty : (Finset.univ.filter fun a : Fin (n - d.val) ↦ q.1.1 a = m * a.val) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun a _ ↦ Nat.not_lt_zero _ (by omega : a.val < 0)
        rw [hempty, Finset.card_empty] at hqk
        exact hqk.symm
      rw [subdiagHitCount_def, hhits, Finset.card_singleton, hk0]
  ⟨s, hcnt⟩

/-- Splitting a subdiagonal hit sequence with `k + 1` diagonal hits at its least nonzero hit
(or treating the full sequence as a single primitive block when `k = 0`). -/
def subdiagHitSuccEquiv (n m k : ℕ) :
    {s : SubdiagHitSeq n m // subdiagHitCount s = k + 1} ≃
      Σ d : Fin (n + 1), PrimSubdiagSeq d.val m ×
        {q : SubdiagHitSeq (n - d.val) m // subdiagHitCount q = k} where
  toFun := hitSplitFun
  invFun := hitJoinFun
  left_inv x := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    dsimp only [hitSplitFun]
    split_ifs with h
    · dsimp only [hitJoinFun, subdiagTail]
      set j₀ := (nzHitSet x.1).min' h
      have hj₀_eq : x.1.1 j₀ = m * j₀.val := (mem_nzHitSet.mp (Finset.min'_mem _ h)).2
      split_ifs with hi
      · rfl
      · have hle : j₀ ≤ i := Fin.le_def.mpr (by omega)
        have htle : m * j₀.val ≤ x.1.1 i := by
          rw [← hj₀_eq]
          exact x.1.2.2.1 hle
        have hid : j₀.val + (i.val - j₀.val) = i.val := by omega
        have heq : x.1.1 ⟨j₀.val + (i.val - j₀.val), by omega⟩ = x.1.1 i :=
          congrArg x.1.1 (Fin.ext hid)
        change m * j₀.val + (x.1.1 ⟨j₀.val + (i.val - j₀.val), by omega⟩ - m * j₀.val) = x.1.1 i
        rw [heq]
        omega
    · dsimp only [hitJoinFun]
      rw [dite_eq_left i.isLt]
  right_inv y := by
    rcases y with ⟨d, p, q⟩
    have hd1 : 1 ≤ d.val := p.2.1
    have hdn : d.val ≤ n := Nat.lt_succ_iff.mp d.isLt
    by_cases hlt : d.val < n
    · let s := (hitJoinFun ⟨d, (p, q)⟩).1
      have hsd : s.1 ⟨d.val, hlt⟩ = m * d.val := by
        dsimp only [s, hitJoinFun]
        rw [dite_eq_right (Nat.lt_irrefl d.val)]
        have hq0 := q.1.2.1 (by omega : 0 < n - d.val)
        have heq0 : q.1.1 ⟨d.val - d.val, by omega⟩ = q.1.1 ⟨0, by omega⟩ :=
          congrArg q.1.1 (Fin.ext (Nat.sub_self d.val))
        rw [heq0, hq0, add_zero]
      have hd_mem : (⟨d.val, hlt⟩ : Fin n) ∈ nzHitSet s :=
        mem_nzHitSet.mpr ⟨hd1, hsd⟩
      have hne : (nzHitSet s).Nonempty := ⟨⟨d.val, hlt⟩, hd_mem⟩
      have hmin : (nzHitSet s).min' hne = ⟨d.val, hlt⟩ := by
        refine le_antisymm (Finset.min'_le _ (⟨d.val, hlt⟩ : Fin n) hd_mem) ?_
        refine Finset.le_min' _ _ _ fun j hj ↦ ?_
        have hj_mem := mem_nzHitSet.mp hj
        by_contra hlt_j
        have hjd : j.val < d.val := Nat.lt_of_not_ge hlt_j
        have hj_eq := hj_mem.2
        dsimp only [s, hitJoinFun] at hj_eq
        rw [dite_eq_left hjd] at hj_eq
        exact (p.2.2 ⟨j.val, hjd⟩ hj_mem.1.ne').ne hj_eq
      have hv : ((nzHitSet s).min' hne).val = d.val := congrArg Fin.val hmin
      have hd_eq : (⟨((nzHitSet s).min' hne).val, by omega⟩ : Fin (n + 1)) = d := Fin.ext hv
      dsimp only [hitSplitFun]
      rw [dite_eq_left hne]
      refine sigma_hit_ext hd_eq ?_ ?_
      · intro i hi1 hi2
        dsimp only [s, hitJoinFun]
        rw [dite_eq_left hi2]
      · intro a ha1 ha2
        have hidx : (⟨((nzHitSet s).min' hne).val + a, by omega⟩ : Fin n) =
            ⟨d.val + a, by omega⟩ := Fin.ext (by dsimp only; omega)
        change s.1 ⟨((nzHitSet s).min' hne).val + a, by omega⟩ -
            m * ((nzHitSet s).min' hne).val = q.1.1 ⟨a, ha2⟩
        rw [hidx, hv]
        dsimp only [s, hitJoinFun]
        have hnot : ¬ (d.val + a < d.val) := by omega
        rw [dite_eq_right hnot]
        have hsub : d.val + a - d.val = a := by omega
        have hqeq : q.1.1 ⟨d.val + a - d.val, by omega⟩ = q.1.1 ⟨a, ha2⟩ :=
          congrArg q.1.1 (Fin.ext hsub)
        rw [hqeq]
        omega
    · have hdn_eq : d.val = n := by omega
      let s := (hitJoinFun ⟨d, (p, q)⟩).1
      have hempty : ¬ (nzHitSet s).Nonempty := by
        rintro ⟨j, hj⟩
        have hj_mem := mem_nzHitSet.mp hj
        have hjd : j.val < d.val := by omega
        have hj_eq := hj_mem.2
        dsimp only [s, hitJoinFun] at hj_eq
        rw [dite_eq_left hjd] at hj_eq
        exact (p.2.2 ⟨j.val, hjd⟩ hj_mem.1.ne').ne hj_eq
      have hd_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = d := Fin.ext hdn_eq.symm
      dsimp only [hitSplitFun]
      rw [dite_eq_right hempty]
      refine sigma_hit_ext hd_eq ?_ ?_
      · intro i hi1 hi2
        dsimp only [s, hitJoinFun]
        rw [dite_eq_left hi2]
      · intro a ha1 _
        dsimp only at ha1
        omega

/-- Generating-series formula for the number of subdiagonal sequences with `k` diagonal hits. -/
theorem card_subdiagHitSeq_eq_coeff (n m k : ℕ) :
    Fintype.card {s : SubdiagHitSeq n m // subdiagHitCount s = k} =
      PowerSeries.coeff n (primSubdiagSeries m ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
      refine Fintype.card_eq_one_iff.mpr ?_
      let s0 : SubdiagHitSeq 0 m :=
        ⟨Fin.elim0, fun h ↦ absurd h (Nat.not_lt_zero 0),
          fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
      refine ⟨⟨s0, subdiagHitCount_zero s0⟩,
        fun x ↦ Subtype.ext (Subtype.ext (funext fun j ↦ Fin.elim0 j))⟩
    | succ n' =>
      have hempty : IsEmpty {s : SubdiagHitSeq (n' + 1) m // subdiagHitCount s = 0} :=
        ⟨fun x ↦ by have hpos := subdiagHitCount_pos (Nat.succ_pos n') x.1; omega⟩
      rw [Fintype.card_eq_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n')]
  | succ k ih =>
    rw [Fintype.card_congr (subdiagHitSuccEquiv n m k), Fintype.card_sigma,
      pow_succ', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (primSubdiagSeries m) *
          PowerSeries.coeff b (primSubdiagSeries m ^ k)),
      Fin.sum_univ_eq_sum_range
        (fun d ↦ Fintype.card (PrimSubdiagSeq d m ×
          {q : SubdiagHitSeq (n - d) m // subdiagHitCount q = k}))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Fintype.card_prod, coeff_primSubdiagSeries, ih (n - d)]

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (N k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : R⟦X⟧) ^ N) = (N.choose k : R) := by
  have hpoly : (((1 + Polynomial.X : Polynomial R) ^ N : Polynomial R) : R⟦X⟧) =
      (1 + PowerSeries.X : R⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial R), Polynomial.coeff_X_add_one_pow]

/-- Exact Lagrange–Bürmann binomial formula for `[X^j] (raneyCatalanSeries (m + 1) ^ r)`. -/
theorem mul_coeff_raneyCatalanSeries_pow_eq_choose {m r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    (r + (m + 1) * j) * PowerSeries.coeff j (PowerSeries.raneyCatalanSeries (m + 1) ^ r) =
      r * Nat.choose ((m + 1) * j + r) j := by
  cases j with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ j' =>
    let φ : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ (m + 1)
    let g : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ r
    have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
    let T : ℤ⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
    have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
    have hT_eq : 1 + T = (PowerSeries.raneyCatalanSeries (m + 1)).map (Nat.castRingHom ℤ) := by
      refine (PowerSeries.eq_map_raneyCatalanSeries_iff (R := ℤ) (m + 1)).mpr ?_
      have hsubst : φ.subst T = (1 + T) ^ (m + 1) := by
        rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
          PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs]
      rw [← hsubst, ← PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ]
    have hg_subst : g.subst T =
        ((PowerSeries.raneyCatalanSeries (m + 1) ^ r).map (Nat.castRingHom ℤ)) := by
      rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs, hT_eq, ← map_pow]
    have hderiv : PowerSeries.derivative g = r • (1 + PowerSeries.X : ℤ⟦X⟧) ^ (r - 1) := by
      have h1X : PowerSeries.derivative (1 + PowerSeries.X : ℤ⟦X⟧) = 1 := by
        simp [PowerSeries.derivative_X]
      dsimp only [g]
      rw [PowerSeries.derivative_pow, h1X, mul_one, ← nsmul_eq_mul]
    have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ g hφ j'
    have hexp : r - 1 + (m + 1) * (j' + 1) = (m + 1) * (j' + 1) + r - 1 := by omega
    rw [hg_subst, PowerSeries.coeff_map, Nat.coe_castRingHom, hderiv, smul_mul_assoc, map_nsmul,
      ← pow_mul, ← pow_add, hexp, coeff_one_add_X_pow] at hlag
    let c : ℕ := PowerSeries.coeff (j' + 1) (PowerSeries.raneyCatalanSeries (m + 1) ^ r)
    have hlag' : ((j' + 1 : ℕ) : ℤ) * (c : ℤ) =
        (r : ℤ) * (Nat.choose ((m + 1) * (j' + 1) + r - 1) j' : ℤ) := by
      simpa only [c, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using hlag
    have hN_pos : 1 ≤ (m + 1) * (j' + 1) + r := by omega
    have hchoose : ((m + 1) * (j' + 1) + r) * Nat.choose ((m + 1) * (j' + 1) + r - 1) j' =
        (j' + 1) * Nat.choose ((m + 1) * (j' + 1) + r) (j' + 1) := by
      have h := Nat.add_one_mul_choose_eq ((m + 1) * (j' + 1) + r - 1) j'
      rw [Nat.sub_add_cancel hN_pos] at h
      linarith
    have hZ : ((j' + 1 : ℕ) : ℤ) * (((r + (m + 1) * (j' + 1) : ℕ) : ℤ) * (c : ℤ)) =
        ((j' + 1 : ℕ) : ℤ) *
          ((r : ℤ) * (Nat.choose ((m + 1) * (j' + 1) + r) (j' + 1) : ℤ)) := by
      calc
        ((j' + 1 : ℕ) : ℤ) * (((r + (m + 1) * (j' + 1) : ℕ) : ℤ) * (c : ℤ))
          = ((r + (m + 1) * (j' + 1) : ℕ) : ℤ) * (((j' + 1 : ℕ) : ℤ) * (c : ℤ)) := by
            ring
        _ = ((r + (m + 1) * (j' + 1) : ℕ) : ℤ) *
              ((r : ℤ) * (Nat.choose ((m + 1) * (j' + 1) + r - 1) j' : ℤ)) := by
            rw [hlag']
        _ = (r : ℤ) *
              (((m + 1) * (j' + 1) + r : ℕ) *
                (Nat.choose ((m + 1) * (j' + 1) + r - 1) j' : ℤ)) := by
            push_cast; ring
        _ = (r : ℤ) *
              (((j' + 1 : ℕ) : ℤ) * (Nat.choose ((m + 1) * (j' + 1) + r) (j' + 1) : ℤ)) := by
            exact_mod_cast congrArg (r * ·) hchoose
        _ = ((j' + 1 : ℕ) : ℤ) *
              ((r : ℤ) * (Nat.choose ((m + 1) * (j' + 1) + r) (j' + 1) : ℤ)) := by ring
    exact Nat.cast_injective (R := ℤ) (by
      simpa only [c, Nat.cast_mul] using mul_left_cancel₀ (by positivity) hZ)

/-- Main enumeration formula for `m`-subdiagonal monotone sequences with `k` diagonal hits:
for `1 ≤ n`, `1 ≤ m`, and `k ≤ n`,
`((m + 1) * n - k) * |{s : SubdiagHitSeq n m // subdiagHitCount s = k}| =
  m * k * Nat.choose ((m + 1) * n - k) (m * n)`. -/
theorem mul_card_subdiagHitSeq_eq_choose {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ n) :
    ((m + 1) * n - k) * Fintype.card {s : SubdiagHitSeq n m // subdiagHitCount s = k} =
      m * k * Nat.choose ((m + 1) * n - k) (m * n) := by
  cases k with
  | zero =>
    have hempty : IsEmpty {s : SubdiagHitSeq n m // subdiagHitCount s = 0} :=
      ⟨fun x ↦ by have hpos := subdiagHitCount_pos hn x.1; omega⟩
    simp [Fintype.card_eq_zero]
  | succ k' =>
    have hk_pos : 1 ≤ k' + 1 := Nat.succ_pos k'
    have hmk_pos : 1 ≤ m * (k' + 1) := Nat.mul_pos hm hk_pos
    rw [card_subdiagHitSeq_eq_coeff, primSubdiagSeries_eq_X_mul_pow hm, mul_pow, ← pow_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left hk]
    have hlb := mul_coeff_raneyCatalanSeries_pow_eq_choose (m := m) hmk_pos (n - (k' + 1))
    have hden : m * (k' + 1) + (m + 1) * (n - (k' + 1)) = (m + 1) * n - (k' + 1) := by
      refine Nat.eq_sub_of_add_eq ?_
      calc
        m * (k' + 1) + (m + 1) * (n - (k' + 1)) + (k' + 1)
          = (m + 1) * (k' + 1) + (m + 1) * (n - (k' + 1)) := by ring
        _ = (m + 1) * (k' + 1 + (n - (k' + 1))) := by rw [← Nat.mul_add]
        _ = (m + 1) * n := by rw [Nat.add_sub_cancel' hk]
    have htop : (m + 1) * (n - (k' + 1)) + m * (k' + 1) = (m + 1) * n - (k' + 1) := by
      rw [add_comm, hden]
    have hsymm_eq : (n - (k' + 1)) + m * n = (m + 1) * n - (k' + 1) := by
      refine Nat.eq_sub_of_add_eq ?_
      calc
        (n - (k' + 1)) + m * n + (k' + 1)
          = (n - (k' + 1)) + (k' + 1) + m * n := by ring
        _ = n + m * n := by rw [Nat.sub_add_cancel hk]
        _ = (m + 1) * n := by ring
    have hchoose : Nat.choose ((m + 1) * n - (k' + 1)) (n - (k' + 1)) =
        Nat.choose ((m + 1) * n - (k' + 1)) (m * n) :=
      Nat.choose_symm_of_eq_add hsymm_eq.symm
    rw [hden, htop, hchoose] at hlb
    exact hlb

end Enumeration

end Papers.arxiv_2411_03756
