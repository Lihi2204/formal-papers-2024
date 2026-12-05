module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Necklace
public import Papers.arxiv_2405_08133.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Example: Cyclical Interlaced Permutations (`eg:CyclicInterlaced`)

Complete formalization of Example `eg:CyclicInterlaced` ("Cyclical Interlaced Permutations") from
`arXiv:2405.08133` (`FPSAC-Logarithmic-arXiv.tex`, lines 175–196 and `fig:NarayanaNumberRing`)
under standard Lean axioms:

1. **Combinatorial model (`CyclicInterlacedPerm`)**: circular arrangements of the bicolored
   labelled set `Fin n ⊕ Fin m` modeled as `Necklace (Fin n ⊕ Fin m) (n + m)` classes with a
   bijective word representative, proving the exact orbit count `(n + m)! / (n + m) = (n + m - 1)!`
   for `1 ≤ n + m` and the `(6, 4)` benchmark `Fintype.card (CyclicInterlacedPerm 6 4) = 362880`.
2. **Exponential generating function (`cyclicInterlacedGF`)**: analyticity of
   `C(x, y) = log(1 / (1 - x - y))` on `Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)`, local
   identification with `-branchLogH cyclicInterlacedDenom`, and the exact Taylor coefficient
   identities `bivarCoeff cyclicInterlacedGF n m = (1 / (n + m)) * (n + m).choose n` and
   `Fintype.card (CyclicInterlacedPerm n m) / (n! * m!)`.
3. **Critical-point data & asymptotics**: `SmoothMinimalCritical` for `H(x, y) = 1 - x - y` at
   `(1 / (1 + ℓ), ℓ / (1 + ℓ))` in direction `1 / ℓ`, exact values `χ₁ = 1`, `χ₂ = 0`, and
   `M = -(1 + ℓ)^3 / ℓ`, and the asymptotic formulas for `[x^r y^s] C(x, y)` along general rays,
   exact real rays `s = ℓ r`, floor rays `s = ⌊ℓ r⌋`, and integer rays `s = m r`.

## Main declarations

- `CyclicInterlacedPerm`, `CyclicInterlacedPerm.toNecklace`, `CyclicInterlacedPerm.mk`,
  `card_cyclicInterlacedPerm_mul_eq_factorial`, `card_cyclicInterlacedPerm_eq_factorial_div`,
  `card_cyclicInterlacedPerm_eq_factorial_sub_one`, `card_cyclicInterlacedPerm_six_four`:
  bicolored circular arrangements and their exact cardinality `(n + m - 1)!`.
- `cyclicInterlacedDenom`, `cyclicInterlacedGF`, `analyticOnNhd_cyclicInterlacedGF`,
  `bivarCoeff_cyclicInterlacedGF_zero_zero`, `bivarCoeff_cyclicInterlacedGF_eq_factorial_div`,
  `bivarCoeff_cyclicInterlacedGF_eq_choose`, `bivarCoeff_cyclicInterlacedGF_eq_card_div`,
  `hasSum_cyclicInterlacedGF`: bivariate generating function and exact Taylor coefficients.
- `cyclicCritP`, `cyclicCritQ`, `smoothMinimalCritical_cyclicInterlacedDenom`,
  `chi1_cyclicInterlacedDenom`, `chi2_cyclicInterlacedDenom`, `saddleM_cyclicInterlacedDenom`,
  `neg_q_sq_mul_saddleM_cyclicInterlacedDenom`: critical-point verification and constants.
- `bivarCoeff_cyclicInterlacedGF_isEquivalent`,
  `bivarCoeff_cyclicInterlacedGF_exact_ray_isEquivalent`,
  `bivarCoeff_cyclicInterlacedGF_ray_isEquivalent`,
  `bivarCoeff_cyclicInterlacedGF_floor_ray_isEquivalent`: bivariate coefficient asymptotics.

## Source correspondence

- `\label{eg:CyclicInterlaced}` and `\label{fig:NarayanaNumberRing}` (`FPSAC-Logarithmic-arXiv.tex`,
  lines 175–196): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08133

open Asymptotics Complex Filter Metric Set Topology
open scoped Nat

/-! ### 1. Bicolored circular arrangements (`CyclicInterlacedPerm`) -/

/-- Circular arrangement of the bicolored labelled set `Fin n ⊕ Fin m`
(`{1, ..., n, \bar{1}, ..., \bar{m}}`) as a `Necklace` equivalence class represented by a
bijection `Fin (n + m) → Fin n ⊕ Fin m`. -/
@[expose] def CyclicInterlacedPerm (n m : ℕ) : Type :=
  {c : Necklace (Fin n ⊕ Fin m) (n + m) // ∃ v, Necklace.mk v = c ∧ Function.Bijective v}

/-- Defining equation for `CyclicInterlacedPerm`. -/
theorem CyclicInterlacedPerm_def (n m : ℕ) :
    CyclicInterlacedPerm n m =
      {c : Necklace (Fin n ⊕ Fin m) (n + m) // ∃ v, Necklace.mk v = c ∧ Function.Bijective v} := by
  rfl

namespace CyclicInterlacedPerm

/-- Underlying `Necklace` equivalence class of a `CyclicInterlacedPerm`. -/
def toNecklace {n m : ℕ} (c : CyclicInterlacedPerm n m) : Necklace (Fin n ⊕ Fin m) (n + m) :=
  c.1

/-- Defining equation for `CyclicInterlacedPerm.toNecklace`. -/
theorem toNecklace_def {n m : ℕ} (c : CyclicInterlacedPerm n m) : c.toNecklace = c.1 := by rfl

/-- Extensionality for `CyclicInterlacedPerm` via underlying necklaces. -/
@[ext]
theorem ext {n m : ℕ} {c₁ c₂ : CyclicInterlacedPerm n m} (h : c₁.toNecklace = c₂.toNecklace) :
    c₁ = c₂ :=
  Subtype.ext h

/-- Construct a `CyclicInterlacedPerm` from a bijective word `v : Fin (n + m) → Fin n ⊕ Fin m`. -/
def mk {n m : ℕ} (v : Fin (n + m) → Fin n ⊕ Fin m) (hv : Function.Bijective v) :
    CyclicInterlacedPerm n m :=
  ⟨Necklace.mk v, v, rfl, hv⟩

/-- Defining equation for `CyclicInterlacedPerm.mk`. -/
theorem mk_def {n m : ℕ} (v : Fin (n + m) → Fin n ⊕ Fin m) (hv : Function.Bijective v) :
    mk v hv = ⟨Necklace.mk v, v, rfl, hv⟩ := by rfl

/-- Underlying necklace of `CyclicInterlacedPerm.mk v hv` is `Necklace.mk v`. -/
@[simp]
theorem toNecklace_mk {n m : ℕ} (v : Fin (n + m) → Fin n ⊕ Fin m) (hv : Function.Bijective v) :
    (mk v hv).toNecklace = Necklace.mk v := by rfl

/-- Two bijective words define the same `CyclicInterlacedPerm` iff one is a cyclic rotation of the
other. -/
@[simp]
theorem mk_eq_mk_iff {n m : ℕ} {u v : Fin (n + m) → Fin n ⊕ Fin m}
    (hu : Function.Bijective u) (hv : Function.Bijective v) :
    mk u hu = mk v hv ↔ ∃ k : ℕ, wordRotate (n + m) k u = v := by
  rw [CyclicInterlacedPerm.ext_iff, toNecklace_mk, toNecklace_mk, Necklace.mk_eq_mk_iff]

end CyclicInterlacedPerm

instance instDecidableEqCyclicInterlacedPerm (n m : ℕ) :
    DecidableEq (CyclicInterlacedPerm n m) :=
  Subtype.instDecidableEq

noncomputable instance instFintypeCyclicInterlacedPerm (n m : ℕ) :
    Fintype (CyclicInterlacedPerm n m) := by
  classical
  exact Subtype.fintype _

private lemma bijective_wordRotate {α : Type*} {n k : ℕ} {v : Fin n → α}
    (hv : Function.Bijective v) : Function.Bijective (wordRotate n k v) := by
  have heq : wordRotate n k v = v ∘ ((TauCeti.cyclicShiftPerm n) ^ k).symm := by
    ext i
    rw [wordRotate_apply, Function.comp_apply]
  rw [heq]
  exact hv.comp (Equiv.bijective _)

private lemma wordRotate_eq_self_imp_zero {α : Type*} {n i : ℕ} [NeZero n]
    {v : Fin n → α} (hv : Function.Bijective v) (hi : i < n)
    (hrot : wordRotate n i v = v) : i = 0 := by
  by_contra hi0
  have hn : 0 < n := NeZero.pos n
  set d : ℕ := Nat.gcd n i
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left i hn
  have hd_le_i : d ≤ i := Nat.gcd_le_right n (Nat.pos_of_ne_zero hi0)
  have hd_lt : d < n := hd_le_i.trans_lt hi
  have hmod := (wordRotate_eq_self_iff_mod_gcd i v).mp hrot ⟨d, hd_lt⟩
  have hzero : (⟨d % d, Nat.lt_of_lt_of_le (Nat.mod_lt _ hd_pos)
      (Nat.le_of_dvd hn (Nat.gcd_dvd_left n i))⟩ : Fin n) = ⟨0, hn⟩ := by
    ext; simp [Nat.mod_self]
  rw [hzero] at hmod
  have hfin : (⟨d, hd_lt⟩ : Fin n) = ⟨0, hn⟩ := hv.injective hmod
  have hd0 : d = 0 := congrArg Fin.val hfin
  exact hd_pos.ne' hd0

/-- Orbit-size identity (`arXiv:2405.08133`, line 187): for `1 ≤ n + m`, the number of cyclical
interlaced permutations times `n + m` equals `(n + m)!`. -/
theorem card_cyclicInterlacedPerm_mul_eq_factorial {n m : ℕ} (hnm : 1 ≤ n + m) :
    Fintype.card (CyclicInterlacedPerm n m) * (n + m) = (n + m)! := by
  classical
  let N : ℕ := n + m
  have hN_pos : 0 < N := hnm
  have : NeZero N := ⟨by omega⟩
  let B : Type := {v : Fin N → Fin n ⊕ Fin m // Function.Bijective v}
  let rep : CyclicInterlacedPerm n m → Fin N → Fin n ⊕ Fin m :=
    fun c ↦ Classical.choose c.2
  have hrep_mk : ∀ c : CyclicInterlacedPerm n m, Necklace.mk (rep c) = c.1 :=
    fun c ↦ (Classical.choose_spec c.2).1
  have hrep_bij : ∀ c : CyclicInterlacedPerm n m, Function.Bijective (rep c) :=
    fun c ↦ (Classical.choose_spec c.2).2
  let Φ : CyclicInterlacedPerm n m × Fin N → B :=
    fun p ↦ ⟨wordRotate N p.2.1 (rep p.1), bijective_wordRotate (hrep_bij p.1)⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ hEq
      have hrot : wordRotate N k₁.1 (rep c₁) = wordRotate N k₂.1 (rep c₂) :=
        congrArg Subtype.val hEq
      have hc : c₁ = c₂ := by
        apply Subtype.ext
        calc c₁.1 = Necklace.mk (rep c₁) := (hrep_mk c₁).symm
          _ = Necklace.mk (wordRotate N k₁.1 (rep c₁)) := (Necklace.mk_wordRotate N k₁.1 _).symm
          _ = Necklace.mk (wordRotate N k₂.1 (rep c₂)) := by rw [hrot]
          _ = Necklace.mk (rep c₂) := Necklace.mk_wordRotate N k₂.1 _
          _ = c₂.1 := hrep_mk c₂
      subst hc
      have hshift : wordRotate N (((N - k₂.1) + k₁.1) % N) (rep c₁) = rep c₁ := by
        rw [wordRotate_mod, wordRotate_add, hrot, ← wordRotate_add,
          Nat.sub_add_cancel k₂.2.le, wordRotate_self]
      have hmod0 : ((N - k₂.1) + k₁.1) % N = 0 :=
        wordRotate_eq_self_imp_zero (hrep_bij c₁) (Nat.mod_lt _ hN_pos) hshift
      have hk : k₁ = k₂ := by
        ext
        rcases Nat.dvd_of_mod_eq_zero hmod0 with ⟨q, hq⟩
        have hlt1 : k₁.1 < N := k₁.2
        have hlt2 : k₂.1 < N := k₂.2
        have hpos : 0 < (N - k₂.1) + k₁.1 := by omega
        have hle : (N - k₂.1) + k₁.1 < 2 * N := by omega
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        omega
      rw [hk]
    · rintro ⟨v, hv⟩
      let c : CyclicInterlacedPerm n m := ⟨Necklace.mk v, v, rfl, hv⟩
      have hmk : Necklace.mk (rep c) = Necklace.mk v := hrep_mk c
      obtain ⟨k, hk⟩ := Necklace.mk_eq_mk_iff.mp hmk
      refine ⟨(c, ⟨k % N, Nat.mod_lt k hN_pos⟩), ?_⟩
      ext i
      change wordRotate N (k % N) (rep c) i = v i
      rw [wordRotate_mod, hk]
  have heB : B ≃ Equiv.Perm (Fin N) :=
    { toFun := fun v ↦ (Equiv.ofBijective v.1 v.2).trans finSumFinEquiv
      invFun := fun e ↦ ⟨fun i ↦ finSumFinEquiv.symm (e i),
        finSumFinEquiv.symm.bijective.comp e.bijective⟩
      left_inv := fun v ↦ by ext i; simp
      right_inv := fun e ↦ by ext i; simp }
  calc Fintype.card (CyclicInterlacedPerm n m) * (n + m)
      = Fintype.card (CyclicInterlacedPerm n m × Fin N) := by
          rw [Fintype.card_prod, Fintype.card_fin]
    _ = Fintype.card B := Fintype.card_of_bijective hΦ_bij
    _ = Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_congr heB
    _ = (n + m)! := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Exact cardinality (`arXiv:2405.08133`, line 187): for `1 ≤ n + m`,
`Fintype.card (CyclicInterlacedPerm n m) = (n + m)! / (n + m)`. -/
theorem card_cyclicInterlacedPerm_eq_factorial_div {n m : ℕ} (hnm : 1 ≤ n + m) :
    Fintype.card (CyclicInterlacedPerm n m) = (n + m)! / (n + m) := by
  have hmul := card_cyclicInterlacedPerm_mul_eq_factorial hnm
  exact Nat.eq_div_of_mul_eq_left (by omega) hmul

/-- Factorial form of the cardinality: for `1 ≤ n + m`,
`Fintype.card (CyclicInterlacedPerm n m) = (n + m - 1)!`. -/
theorem card_cyclicInterlacedPerm_eq_factorial_sub_one {n m : ℕ} (hnm : 1 ≤ n + m) :
    Fintype.card (CyclicInterlacedPerm n m) = (n + m - 1)! := by
  have hmul := card_cyclicInterlacedPerm_mul_eq_factorial hnm
  have hfac : (n + m)! = (n + m - 1)! * (n + m) := by
    conv_lhs => rw [show n + m = (n + m - 1) + 1 by omega, Nat.factorial_succ, Nat.mul_comm]
    congr 1; omega
  rw [hfac] at hmul
  exact Nat.mul_right_cancel hnm hmul

/-- Concrete witness matching `fig:NarayanaNumberRing` (`6` black + `4` red beads): there are
`9! = 362880` cyclical interlaced permutations of type `(6, 4)`. -/
theorem card_cyclicInterlacedPerm_six_four :
    Fintype.card (CyclicInterlacedPerm 6 4) = 362880 := by
  rw [card_cyclicInterlacedPerm_eq_factorial_sub_one (by omega)]
  decide

/-! ### 2. Generating function, analyticity, and exact bivariate Taylor coefficients -/

/-- Denominator polynomial `H(x, y) = 1 - x - y` for `eg:CyclicInterlaced`. -/
def cyclicInterlacedDenom (x y : ℂ) : ℂ := 1 - x - y

/-- Unfolding formula for `cyclicInterlacedDenom`. -/
theorem cyclicInterlacedDenom_def :
    cyclicInterlacedDenom = fun (x y : ℂ) ↦ 1 - x - y := by rfl

/-- Evaluation formula for `cyclicInterlacedDenom`. -/
@[simp]
theorem cyclicInterlacedDenom_apply (x y : ℂ) : cyclicInterlacedDenom x y = 1 - x - y := by rfl

/-- Exponential generating function `C(x, y) = log (1 / (1 - x - y))` for `eg:CyclicInterlaced`. -/
noncomputable def cyclicInterlacedGF (x y : ℂ) : ℂ := Complex.log (1 / (1 - x - y))

/-- Unfolding formula for `cyclicInterlacedGF`. -/
theorem cyclicInterlacedGF_def :
    cyclicInterlacedGF = fun (x y : ℂ) ↦ Complex.log (1 / (1 - x - y)) := by rfl

/-- Evaluation formula for `cyclicInterlacedGF`. -/
@[simp]
theorem cyclicInterlacedGF_apply (x y : ℂ) :
    cyclicInterlacedGF x y = Complex.log (1 / (1 - x - y)) := by rfl

private lemma cyclicInterlacedDenom_re_pos {x y : ℂ}
    (hx : x ∈ Metric.ball 0 (1 / 2)) (hy : y ∈ Metric.ball 0 (1 / 2)) :
    0 < (cyclicInterlacedDenom x y).re := by
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  have hxr : x.re < 1 / 2 := (Complex.re_le_norm x).trans_lt hx
  have hyr : y.re < 1 / 2 := (Complex.re_le_norm y).trans_lt hy
  rw [cyclicInterlacedDenom_apply, Complex.sub_re, Complex.sub_re, Complex.one_re]
  linarith

private lemma cyclicInterlacedDenom_mem_slitPlane {x y : ℂ}
    (hx : x ∈ Metric.ball 0 (1 / 2)) (hy : y ∈ Metric.ball 0 (1 / 2)) :
    cyclicInterlacedDenom x y ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (cyclicInterlacedDenom_re_pos hx hy))

private lemma one_div_cyclicInterlacedDenom_mem_slitPlane {x y : ℂ}
    (hx : x ∈ Metric.ball 0 (1 / 2)) (hy : y ∈ Metric.ball 0 (1 / 2)) :
    1 / cyclicInterlacedDenom x y ∈ Complex.slitPlane := by
  have hre := cyclicInterlacedDenom_re_pos hx hy
  have hne : cyclicInterlacedDenom x y ≠ 0 := ne_of_apply_ne Complex.re hre.ne'
  rw [Complex.mem_slitPlane_iff, one_div, Complex.inv_re]
  exact Or.inl (div_pos hre (Complex.normSq_pos.mpr hne))

/-- Joint complex analyticity of `cyclicInterlacedGF` on the bidisc
`Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)`. -/
theorem analyticOnNhd_cyclicInterlacedGF :
    AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ cyclicInterlacedGF z.1 z.2)
      (Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hden_re := cyclicInterlacedDenom_re_pos hx hy
  have hden_ne : 1 - x - y ≠ 0 := ne_of_apply_ne Complex.re hden_re.ne'
  have hden_an : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ 1 - z.1 - z.2) (x, y) :=
    (analyticAt_const.sub analyticAt_fst).sub analyticAt_snd
  have hslit : 1 / (1 - x - y) ∈ Complex.slitPlane :=
    one_div_cyclicInterlacedDenom_mem_slitPlane hx hy
  simpa [cyclicInterlacedGF_apply] using (analyticAt_const.div hden_an hden_ne).clog hslit

private lemma cyclicInterlacedGF_eq_neg_log {x y : ℂ}
    (hx : x ∈ Metric.ball 0 (1 / 2)) (hy : y ∈ Metric.ball 0 (1 / 2)) :
    cyclicInterlacedGF x y = -Complex.log (cyclicInterlacedDenom x y) := by
  have hslit := cyclicInterlacedDenom_mem_slitPlane hx hy
  have harg : (1 - x - y).arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hslit).1
  rw [cyclicInterlacedGF_apply, cyclicInterlacedDenom_apply, one_div, Complex.log_inv _ harg]

private lemma iteratedDeriv_inv_const_sub_pow (a : ℂ) (k n : ℕ) {x : ℂ} (hx : x ≠ a) :
    (k ! : ℂ) * iteratedDeriv n (fun z : ℂ ↦ (a - z) ^ (-((k + 1 : ℕ) : ℤ))) x =
      ((k + n : ℕ)! : ℂ) * (a - x) ^ (-((k + 1 + n : ℕ) : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hnhds : {z : ℂ | z ≠ a} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hev : (fun z ↦ iteratedDeriv n (fun w : ℂ ↦ (a - w) ^ (-((k + 1 : ℕ) : ℤ))) z) =ᶠ[𝓝 x]
        fun z ↦ (((k + n : ℕ)! : ℂ) / (k ! : ℂ)) * (a - z) ^ (-((k + 1 + n : ℕ) : ℤ)) := by
      filter_upwards [hnhds] with z hz
      calc iteratedDeriv n (fun w : ℂ ↦ (a - w) ^ (-((k + 1 : ℕ) : ℤ))) z
          = ((k ! : ℂ) *
              iteratedDeriv n (fun w : ℂ ↦ (a - w) ^ (-((k + 1 : ℕ) : ℤ))) z) / (k ! : ℂ) :=
            (mul_div_cancel_left₀ _ hkf).symm
        _ = (((k + n : ℕ)! : ℂ) * (a - z) ^ (-((k + 1 + n : ℕ) : ℤ))) / (k ! : ℂ) := by
            rw [ih hz]
        _ = _ := by ring
    have hsub : HasDerivAt (fun z : ℂ ↦ a - z) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub a
    have hder_c := ((hasDerivAt_zpow (-((k + 1 + n : ℕ) : ℤ)) (a - x)
      (Or.inl (sub_ne_zero.mpr hx.symm))).comp x hsub).const_mul
      (((k + n : ℕ)! : ℂ) / (k ! : ℂ))
    change HasDerivAt (fun z : ℂ ↦ (((k + n : ℕ)! : ℂ) / (k ! : ℂ)) *
      (a - z) ^ (-((k + 1 + n : ℕ) : ℤ))) _ x at hder_c
    rw [iteratedDeriv_succ, hev.deriv_eq, hder_c.deriv]
    have hexp : -((k + 1 + n : ℕ) : ℤ) - 1 = -((k + 1 + (n + 1) : ℕ) : ℤ) := by omega
    rw [hexp]
    calc (k ! : ℂ) * ((((k + n : ℕ)! : ℂ) / (k ! : ℂ)) *
          (((-((k + 1 + n : ℕ) : ℤ) : ℤ) : ℂ) *
            (a - x) ^ (-((k + 1 + (n + 1) : ℕ) : ℤ)) * (-1)))
        = ((k + n : ℕ)! : ℂ) * ((k + n + 1 : ℕ) : ℂ) *
            (a - x) ^ (-((k + 1 + (n + 1) : ℕ) : ℤ)) := by
          field_simp [hkf]; push_cast; ring
      _ = ((k + (n + 1) : ℕ)! : ℂ) * (a - x) ^ (-((k + 1 + (n + 1) : ℕ) : ℤ)) := by
          rw [show k + (n + 1) = (k + n) + 1 by omega, Nat.factorial_succ]
          push_cast; ring

private lemma iteratedDeriv_neg_log_const_sub (a : ℂ) (ha : a ∈ Complex.slitPlane) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z : ℂ ↦ -Complex.log (a - z)) 0 =
      (k ! : ℂ) * a ^ (-(k : ℤ) - 1) := by
  rw [show (fun z : ℂ ↦ -Complex.log (a - z)) = -(fun z : ℂ ↦ Complex.log (a - z)) from rfl,
    iteratedDeriv_neg, iteratedDeriv_comp_const_sub]
  dsimp only [Pi.neg_apply]
  rw [sub_zero, iteratedDeriv_succ_log ha, smul_eq_mul]
  have hsign : -((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) = 1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul]
    norm_num
  calc -((-1 : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ k * (k ! : ℂ) * a ^ (-(k : ℤ) - 1)))
      = (-((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k)) * ((k ! : ℂ) * a ^ (-(k : ℤ) - 1)) := by ring
    _ = (k ! : ℂ) * a ^ (-(k : ℤ) - 1) := by rw [hsign, one_mul]

/-- At `(0, 0)`, the constant term of `cyclicInterlacedGF` vanishes. -/
theorem bivarCoeff_cyclicInterlacedGF_zero_zero :
    bivarCoeff cyclicInterlacedGF 0 0 = 0 := by
  simp [bivarCoeff_apply, cyclicInterlacedGF_apply]

/-- Exact factorial coefficient identity for `cyclicInterlacedGF` (`1 ≤ n + m`):
`bivarCoeff cyclicInterlacedGF n m = (n + m - 1)! / (n! * m!)`. -/
theorem bivarCoeff_cyclicInterlacedGF_eq_factorial_div {n m : ℕ} (hnm : 1 ≤ n + m) :
    bivarCoeff cyclicInterlacedGF n m =
      (((n + m - 1)! : ℕ) : ℂ) / ((n ! : ℂ) * (m ! : ℂ)) := by
  rw [bivarCoeff_apply]
  congr 1
  rcases m with _ | k
  · rcases n with _ | j
    · omega
    · have hev : (fun x ↦ iteratedDeriv 0 (fun y ↦ cyclicInterlacedGF x y) 0) =ᶠ[𝓝 (0 : ℂ)]
          fun x ↦ -Complex.log (1 - x) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        rw [iteratedDeriv_zero, cyclicInterlacedGF_eq_neg_log hx
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)),
          cyclicInterlacedDenom_apply, sub_zero]
      rw [hev.iteratedDeriv_eq (j + 1),
        iteratedDeriv_neg_log_const_sub 1 Complex.one_mem_slitPlane j,
        one_zpow, mul_one, show j + 1 + 0 - 1 = j by omega]
  · have hev : (fun x ↦ iteratedDeriv (k + 1) (fun y ↦ cyclicInterlacedGF x y) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun x ↦ (k ! : ℂ) * (1 - x) ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      have hev_y : (fun y ↦ cyclicInterlacedGF x y) =ᶠ[𝓝 (0 : ℂ)]
          fun y ↦ -Complex.log ((1 - x) - y) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
        rw [cyclicInterlacedGF_eq_neg_log hx hy, cyclicInterlacedDenom_apply]
      have hslit : 1 - x ∈ Complex.slitPlane := by
        simpa [cyclicInterlacedDenom_apply] using cyclicInterlacedDenom_mem_slitPlane hx
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
      rw [hev_y.iteratedDeriv_eq (k + 1), iteratedDeriv_neg_log_const_sub (1 - x) hslit k,
        show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by omega]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
    have hder := iteratedDeriv_inv_const_sub_pow 1 k n (x := (0 : ℂ)) (by norm_num)
    simp only [sub_zero, one_zpow, mul_one] at hder
    rw [hder, show n + (k + 1) - 1 = k + n by omega]

/-- Exact binomial coefficient identity (`arXiv:2405.08133`, line 189): for `1 ≤ n + m`,
`bivarCoeff cyclicInterlacedGF n m = (1 / (n + m)) * (n + m).choose n`. -/
theorem bivarCoeff_cyclicInterlacedGF_eq_choose {n m : ℕ} (hnm : 1 ≤ n + m) :
    bivarCoeff cyclicInterlacedGF n m =
      (1 / ((n + m : ℕ) : ℂ)) * (((n + m).choose n : ℕ) : ℂ) := by
  rw [bivarCoeff_cyclicInterlacedGF_eq_factorial_div hnm]
  have hchoose : (n + m).choose n * n ! * m ! = (n + m)! := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m n
    rw [Nat.add_comm m n] at h
    calc (n + m).choose n * n ! * m ! = (n + m).choose n * m ! * n ! := by ring
      _ = (n + m)! := h
  have hfac_split : ((n + m : ℕ) : ℂ) * (((n + m - 1)! : ℕ) : ℂ) = ((n + m)! : ℂ) := by
    have hnat : (n + m) * (n + m - 1)! = (n + m)! := by
      conv_rhs => rw [show n + m = (n + m - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast hnat
  have hnm0 : ((n + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchooseC : (((n + m).choose n : ℕ) : ℂ) * (n ! : ℂ) * (m ! : ℂ) = ((n + m)! : ℂ) := by
    exact_mod_cast hchoose
  field_simp [hnm0, hnf, hmf]
  calc (((n + m - 1)! : ℕ) : ℂ) * ((n + m : ℕ) : ℂ)
      = ((n + m : ℕ) : ℂ) * (((n + m - 1)! : ℕ) : ℂ) := mul_comm _ _
    _ = ((n + m)! : ℂ) := hfac_split
    _ = (((n + m).choose n : ℕ) : ℂ) * (n ! : ℂ) * (m ! : ℂ) := hchooseC.symm
    _ = (n ! : ℂ) * (m ! : ℂ) * (((n + m).choose n : ℕ) : ℂ) := by ring

/-- Combinatorial interpretation (`arXiv:2405.08133`, lines 187–189): for `1 ≤ n + m`,
`bivarCoeff cyclicInterlacedGF n m = Fintype.card (CyclicInterlacedPerm n m) / (n! * m!)`. -/
theorem bivarCoeff_cyclicInterlacedGF_eq_card_div {n m : ℕ} (hnm : 1 ≤ n + m) :
    bivarCoeff cyclicInterlacedGF n m =
      (Fintype.card (CyclicInterlacedPerm n m) : ℂ) / ((n ! : ℂ) * (m ! : ℂ)) := by
  rw [bivarCoeff_cyclicInterlacedGF_eq_factorial_div hnm,
    card_cyclicInterlacedPerm_eq_factorial_sub_one hnm]

/-- Bivariate power series expansion of `cyclicInterlacedGF` on
`Metric.ball 0 (1 / 2) ×ˢ Metric.ball 0 (1 / 2)` (`arXiv:2405.08133`, line 189). -/
theorem hasSum_cyclicInterlacedGF {x y : ℂ}
    (hx : x ∈ Metric.ball 0 (1 / 2)) (hy : y ∈ Metric.ball 0 (1 / 2)) :
    HasSum (fun m : ℕ × ℕ ↦ bivarCoeff cyclicInterlacedGF m.1 m.2 * x ^ m.1 * y ^ m.2)
      (cyclicInterlacedGF x y) :=
  hasSum_bivarCoeff analyticOnNhd_cyclicInterlacedGF hx hy

/-! ### 3. Critical point `(1 / (1 + ℓ), ℓ / (1 + ℓ))` and `SmoothMinimalCritical` -/

/-- Critical `x`-coordinate `p(ℓ) = 1 / (1 + ℓ)` in direction `(1, ℓ)` (`ℓ > 0`). -/
noncomputable def cyclicCritP (ℓ : ℝ) : ℝ := 1 / (1 + ℓ)

/-- Unfolding formula for `cyclicCritP`. -/
theorem cyclicCritP_def : cyclicCritP = fun (ℓ : ℝ) ↦ 1 / (1 + ℓ) := by rfl

/-- Evaluation formula for `cyclicCritP`. -/
@[simp]
theorem cyclicCritP_apply (ℓ : ℝ) : cyclicCritP ℓ = 1 / (1 + ℓ) := by rfl

/-- Critical `y`-coordinate `q(ℓ) = ℓ / (1 + ℓ)` in direction `(1, ℓ)` (`ℓ > 0`). -/
noncomputable def cyclicCritQ (ℓ : ℝ) : ℝ := ℓ / (1 + ℓ)

/-- Unfolding formula for `cyclicCritQ`. -/
theorem cyclicCritQ_def : cyclicCritQ = fun (ℓ : ℝ) ↦ ℓ / (1 + ℓ) := by rfl

/-- Evaluation formula for `cyclicCritQ`. -/
@[simp]
theorem cyclicCritQ_apply (ℓ : ℝ) : cyclicCritQ ℓ = ℓ / (1 + ℓ) := by rfl

private lemma partialX_cyclicInterlacedDenom (x y : ℂ) :
    partialX cyclicInterlacedDenom x y = -1 := by
  rw [partialX_apply]
  have hd : HasDerivAt (fun z : ℂ ↦ cyclicInterlacedDenom z y) (-1) x := by
    simpa [cyclicInterlacedDenom_apply] using ((hasDerivAt_id x).const_sub (1 : ℂ)).sub_const y
  exact hd.deriv

private lemma partialY_cyclicInterlacedDenom (x y : ℂ) :
    partialY cyclicInterlacedDenom x y = -1 := by
  rw [partialY_apply]
  have hd : HasDerivAt (fun w : ℂ ↦ cyclicInterlacedDenom x w) (-1) y := by
    simpa [cyclicInterlacedDenom_apply] using (hasDerivAt_id y).const_sub (1 - x)
  exact hd.deriv

private lemma partialXX_cyclicInterlacedDenom (x y : ℂ) :
    partialXX cyclicInterlacedDenom x y = 0 := by
  simp only [partialXX_apply, partialX_cyclicInterlacedDenom, deriv_const']

private lemma partialXY_cyclicInterlacedDenom (x y : ℂ) :
    partialXY cyclicInterlacedDenom x y = 0 := by
  simp only [partialXY_apply, partialX_cyclicInterlacedDenom, deriv_const']

private lemma partialYY_cyclicInterlacedDenom (x y : ℂ) :
    partialYY cyclicInterlacedDenom x y = 0 := by
  simp only [partialYY_apply, partialY_cyclicInterlacedDenom, deriv_const']

/-- Exact value `χ₁ = 1` for `H(x, y) = 1 - x - y` (`arXiv:2405.08133`, line 194). -/
theorem chi1_cyclicInterlacedDenom (ℓ : ℝ) :
    chi1 cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ) = 1 := by
  simp only [chi1_apply, partialX_cyclicInterlacedDenom, partialY_cyclicInterlacedDenom]
  norm_num

/-- Exact value `χ₂ = 0` for `H(x, y) = 1 - x - y` (`arXiv:2405.08133`, line 194). -/
theorem chi2_cyclicInterlacedDenom (ℓ : ℝ) :
    chi2 cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ) = 0 := by
  simp only [chi2_apply, partialXX_cyclicInterlacedDenom, partialXY_cyclicInterlacedDenom,
    partialYY_cyclicInterlacedDenom, mul_zero, sub_zero, add_zero]

/-- Exact saddle phase constant `M = -(1 + ℓ)^3 / ℓ` (`arXiv:2405.08133`, line 194). -/
theorem saddleM_cyclicInterlacedDenom {ℓ : ℝ} (hℓ : 0 < ℓ) :
    saddleM cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ) ((1 / ℓ : ℝ) : ℂ) =
      -((1 + (ℓ : ℂ)) ^ 3 / (ℓ : ℂ)) := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  have h1ℓC : (1 + (ℓ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ℓ : ℝ) ≠ 0)
  rw [saddleM_apply, chi1_cyclicInterlacedDenom, chi2_cyclicInterlacedDenom]
  simp only [cyclicCritP_apply, cyclicCritQ_apply]
  push_cast
  field_simp [hℓC, h1ℓC]
  ring

/-- Simplified denominator `-q^2 M = ℓ (1 + ℓ)` matching `\label{eg:CyclicInterlaced}` line 195. -/
theorem neg_q_sq_mul_saddleM_cyclicInterlacedDenom {ℓ : ℝ} (hℓ : 0 < ℓ) :
    -((cyclicCritQ ℓ : ℂ) ^ 2 *
        saddleM cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ)
          ((1 / ℓ : ℝ) : ℂ)) =
      (ℓ : ℂ) * (1 + (ℓ : ℂ)) := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  have h1ℓC : (1 + (ℓ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ℓ : ℝ) ≠ 0)
  rw [saddleM_cyclicInterlacedDenom hℓ, cyclicCritQ_apply]
  push_cast
  field_simp [hℓC, h1ℓC]

/-- Verification of `SmoothMinimalCritical` for `H(x, y) = 1 - x - y` at
`(1 / (1 + ℓ), ℓ / (1 + ℓ))` in direction `1 / ℓ` on `ball 0 2 ×ˢ ball 0 2`. -/
theorem smoothMinimalCritical_cyclicInterlacedDenom {ℓ : ℝ} (hℓ : 0 < ℓ) :
    SmoothMinimalCritical cyclicInterlacedDenom (cyclicCritP ℓ) (cyclicCritQ ℓ) (1 / ℓ) 2 2 where
  p_pos := by rw [cyclicCritP_apply]; positivity
  p_lt := by rw [cyclicCritP_apply, div_lt_iff₀ (by linarith)]; linarith
  q_pos := by rw [cyclicCritQ_apply]; positivity
  q_lt := by rw [cyclicCritQ_apply, div_lt_iff₀ (by linarith)]; linarith
  lam_pos := by positivity
  analyticOn := fun _ _ ↦ (analyticAt_const.sub analyticAt_fst).sub analyticAt_snd
  realOn := fun x y _ _ ↦ by rw [cyclicInterlacedDenom_apply]; norm_cast
  H_zero_zero_pos := by simp [cyclicInterlacedDenom_apply]
  H_crit_zero := by
    have h1ℓ : (1 + (ℓ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ℓ : ℝ) ≠ 0)
    rw [cyclicInterlacedDenom_apply, cyclicCritP_apply, cyclicCritQ_apply]
    push_cast; field_simp [h1ℓ]; ring
  strictly_minimal := by
    intro x y hx hy hzero
    rw [cyclicInterlacedDenom_apply] at hzero
    have hre : x.re + y.re = 1 := by
      have := congrArg Complex.re (show x + y = 1 by linear_combination -hzero)
      simpa using this
    have hx_re_le : x.re ≤ 1 / (1 + ℓ) := (Complex.re_le_norm x).trans (by simpa using hx)
    have hy_re_le : y.re ≤ ℓ / (1 + ℓ) := (Complex.re_le_norm y).trans (by simpa using hy)
    have hpq_sum : 1 / (1 + ℓ) + ℓ / (1 + ℓ) = 1 := by
      field_simp [show (1 + ℓ : ℝ) ≠ 0 by linarith]
    have hx_re : x.re = 1 / (1 + ℓ) := by linarith
    have hy_re : y.re = ℓ / (1 + ℓ) := by linarith
    have hx_im : x.im = 0 := by
      have hsq : x.re * x.re + x.im * x.im = ‖x‖ ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have hnorm : ‖x‖ ≤ x.re := hx.trans (by simp [hx_re])
      nlinarith [norm_nonneg x]
    have hy_im : y.im = 0 := by
      have hsq : y.re * y.re + y.im * y.im = ‖y‖ ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have hnorm : ‖y‖ ≤ y.re := hy.trans (by simp [hy_re])
      nlinarith [norm_nonneg y]
    refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
    · rw [Complex.ofReal_re, cyclicCritP_apply]; exact hx_re
    · rw [Complex.ofReal_im]; exact hx_im
    · rw [Complex.ofReal_re, cyclicCritQ_apply]; exact hy_re
    · rw [Complex.ofReal_im]; exact hy_im
  partialX_ne_zero := by rw [partialX_cyclicInterlacedDenom]; norm_num
  crit_eq := by
    have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
    have h1ℓC : (1 + (ℓ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ℓ : ℝ) ≠ 0)
    rw [partialX_cyclicInterlacedDenom, partialY_cyclicInterlacedDenom,
      cyclicCritP_apply, cyclicCritQ_apply]
    push_cast; field_simp [hℓC, h1ℓC]
  saddleM_ne_zero := by
    have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
    have h1ℓC : (1 + (ℓ : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + ℓ : ℝ) ≠ 0)
    rw [saddleM_cyclicInterlacedDenom hℓ]
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 h1ℓC) hℓC)

/-! ### 4. Bivariate coefficient asymptotics (`eg:CyclicInterlaced`, line 195) -/

private lemma bivarCoeff_congr_nhds_zero {f₁ f₂ : ℂ × ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0, 0)] f₂)
    (r s : ℕ) :
    bivarCoeff (fun x y ↦ f₁ (x, y)) r s = bivarCoeff (fun x y ↦ f₂ (x, y)) r s := by
  rw [bivarCoeff_apply, bivarCoeff_apply]
  congr 1
  rw [nhds_prod_eq] at h
  rcases Filter.mem_prod_iff.mp h with ⟨U, hU, V, hV, hUV⟩
  have hev_x : (fun x ↦ iteratedDeriv s (fun y ↦ f₁ (x, y)) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun x ↦ iteratedDeriv s (fun y ↦ f₂ (x, y)) 0 := by
    filter_upwards [hU] with x hx
    refine Filter.EventuallyEq.iteratedDeriv_eq s ?_
    filter_upwards [hV] with y hy
    exact hUV (Set.mk_mem_prod hx hy)
  exact hev_x.iteratedDeriv_eq r

private lemma bivarCoeff_cyclicInterlacedGF_eq_neg_branchLogH (r s : ℕ) :
    bivarCoeff cyclicInterlacedGF r s =
      bivarCoeff (fun x y ↦ -branchLogH cyclicInterlacedDenom x y) r s := by
  have hsm := smoothMinimalCritical_cyclicInterlacedDenom zero_lt_one
  have hev : (fun z : ℂ × ℂ ↦ cyclicInterlacedGF z.1 z.2) =ᶠ[𝓝 (0, 0)]
      fun z : ℂ × ℂ ↦ -branchLogH cyclicInterlacedDenom z.1 z.2 := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ×ˢ Metric.ball (0 : ℂ) (1 / 2) ∈
        𝓝 ((0 : ℂ), (0 : ℂ)) :=
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩
    filter_upwards [hball, hsm.branchLogH_eq_log_eventually] with z hz hlog
    rw [hlog, cyclicInterlacedGF_eq_neg_log hz.1 hz.2]
  exact bivarCoeff_congr_nhds_zero hev r s

/-- General ray asymptotic equivalence (`arXiv:2405.08133`, lines 192–195) for
`[x^r y^s] C(x, y)` whenever `r k → ∞` and `|r k - (1 / ℓ) s k| ≤ B`. -/
theorem bivarCoeff_cyclicInterlacedGF_isEquivalent
    {ℓ B : ℝ} (hℓ : 0 < ℓ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hray : ∀ᶠ k in atTop, |(r k : ℝ) - (1 / ℓ) * (s k : ℝ)| ≤ B) :
    (fun k ↦ bivarCoeff cyclicInterlacedGF (r k) (s k)) ~[atTop]
      fun k ↦ (r k : ℂ) ^ (-(3 : ℂ) / 2) *
        ((1 / (1 + ℓ) : ℝ) : ℂ) ^ (-(r k : ℤ)) *
        ((ℓ / (1 + ℓ) : ℝ) : ℂ) ^ (-(s k : ℤ)) /
          Complex.sqrt (2 * (Real.pi : ℂ) * (ℓ : ℂ) * (1 + (ℓ : ℂ))) := by
  have hsm := smoothMinimalCritical_cyclicInterlacedDenom hℓ
  have hequiv := hsm.bivarCoeff_neg_branchLogH_isEquivalent hr hray
  have hsq : -2 * (Real.pi : ℂ) * (cyclicCritQ ℓ : ℂ) ^ 2 *
      saddleM cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ) ((1 / ℓ : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * (ℓ : ℂ) * (1 + (ℓ : ℂ)) := by
    calc _ = 2 * (Real.pi : ℂ) * (-((cyclicCritQ ℓ : ℂ) ^ 2 *
          saddleM cyclicInterlacedDenom (cyclicCritP ℓ : ℂ) (cyclicCritQ ℓ : ℂ)
            ((1 / ℓ : ℝ) : ℂ))) := by ring
      _ = 2 * (Real.pi : ℂ) * ((ℓ : ℂ) * (1 + (ℓ : ℂ))) := by
          rw [neg_q_sq_mul_saddleM_cyclicInterlacedDenom hℓ]
      _ = _ := by ring
  refine (hequiv.congr_left (Filter.Eventually.of_forall fun k ↦
    (bivarCoeff_cyclicInterlacedGF_eq_neg_branchLogH (r k) (s k)).symm)).congr_right
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [hsq, cyclicCritP_apply, cyclicCritQ_apply]

/-- Exact-ray asymptotic equivalence (`arXiv:2405.08133`, line 195) for arbitrary `ℓ > 0` when
`(s k : ℝ) = ℓ * (r k : ℝ)` eventually:
`[x^{r_k} y^{ℓ r_k}] C(x, y) ~ r_k^{-3/2} ℓ^{-ℓ r_k} (1 + ℓ)^{(1 + ℓ) r_k} / √(2π ℓ (1 + ℓ))`. -/
theorem bivarCoeff_cyclicInterlacedGF_exact_ray_isEquivalent
    {ℓ : ℝ} (hℓ : 0 < ℓ) {r s : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hs : ∀ᶠ k in atTop, (s k : ℝ) = ℓ * (r k : ℝ)) :
    (fun k ↦ bivarCoeff cyclicInterlacedGF (r k) (s k)) ~[atTop]
      fun k ↦ (((r k : ℝ) ^ (-(3 : ℝ) / 2) * ℓ ^ (-(ℓ * (r k : ℝ))) *
        (1 + ℓ) ^ ((1 + ℓ) * (r k : ℝ)) / Real.sqrt (2 * Real.pi * ℓ * (1 + ℓ)) : ℝ) : ℂ) := by
  have hray : ∀ᶠ k in atTop, |(r k : ℝ) - (1 / ℓ) * (s k : ℝ)| ≤ (0 : ℝ) := by
    filter_upwards [hs] with k hk
    rw [hk, show (r k : ℝ) - (1 / ℓ) * (ℓ * (r k : ℝ)) = 0 by field_simp [hℓ.ne']; ring,
      abs_zero]
  refine (bivarCoeff_cyclicInterlacedGF_isEquivalent hℓ hr hray).congr_right ?_
  filter_upwards [hs] with k hk
  have h1ℓ_pos : (0 : ℝ) < 1 + ℓ := by linarith
  have hsqC : Complex.sqrt (2 * (Real.pi : ℂ) * (ℓ : ℂ) * (1 + (ℓ : ℂ))) =
      ((Real.sqrt (2 * Real.pi * ℓ * (1 + ℓ)) : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * (ℓ : ℂ) * (1 + (ℓ : ℂ)) =
        ((2 * Real.pi * ℓ * (1 + ℓ) : ℝ) : ℂ) by push_cast; ring,
      Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity [Real.pi_pos])),
      Complex.ofReal_re]
  have hr_pow : (r k : ℂ) ^ (-(3 : ℂ) / 2) = (((r k : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (r k : ℂ) = ((r k : ℝ) : ℂ) by norm_cast,
      show (-(3 : ℂ) / 2) = ((-(3 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  have hpow_eq : (1 / (1 + ℓ)) ^ (-(r k : ℤ)) * (ℓ / (1 + ℓ)) ^ (-(s k : ℤ)) =
      ℓ ^ (-(ℓ * (r k : ℝ))) * (1 + ℓ) ^ ((1 + ℓ) * (r k : ℝ)) := by
    rw [one_div, inv_zpow, zpow_neg, inv_inv, zpow_neg, div_zpow, inv_div, zpow_natCast,
      zpow_natCast, zpow_natCast, ← Real.rpow_natCast (1 + ℓ) (r k),
      ← Real.rpow_natCast (1 + ℓ) (s k), ← Real.rpow_natCast ℓ (s k), hk, div_eq_mul_inv,
      ← Real.rpow_neg hℓ.le, ← mul_assoc, ← Real.rpow_add h1ℓ_pos,
      show (r k : ℝ) + ℓ * (r k : ℝ) = (1 + ℓ) * (r k : ℝ) by ring]
    ring
  have hcast : ((1 / (1 + ℓ) : ℝ) : ℂ) ^ (-(r k : ℤ)) * ((ℓ / (1 + ℓ) : ℝ) : ℂ) ^ (-(s k : ℤ)) =
      (((1 / (1 + ℓ)) ^ (-(r k : ℤ)) * (ℓ / (1 + ℓ)) ^ (-(s k : ℤ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hr_pow, hsqC, mul_assoc _ (((1 / (1 + ℓ) : ℝ) : ℂ) ^ _), hcast, hpow_eq]
  push_cast; ring

/-- Integer-ray specialization (`arXiv:2405.08133`, line 195) for `s = fun r ↦ m * r` (`1 ≤ m`):
`[x^r y^{m r}] C(x, y) ~ r^{-3/2} m^{-r m} (1 + m)^{(1 + m) r} / √(2π m (1 + m))`. -/
theorem bivarCoeff_cyclicInterlacedGF_ray_isEquivalent {m : ℕ} (hm : 1 ≤ m) :
    (fun r ↦ bivarCoeff cyclicInterlacedGF r (m * r)) ~[atTop]
      fun r ↦ (((r : ℝ) ^ (-(3 : ℝ) / 2) * (m : ℝ) ^ (-((r * m : ℕ) : ℝ)) *
        (1 + (m : ℝ)) ^ (((1 + m) * r : ℕ) : ℝ) /
          Real.sqrt (2 * Real.pi * (m : ℝ) * (1 + (m : ℝ))) : ℝ) : ℂ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs : ∀ᶠ r : ℕ in atTop, ((m * r : ℕ) : ℝ) = (m : ℝ) * (r : ℝ) :=
    Filter.Eventually.of_forall fun r ↦ by push_cast; rfl
  refine (bivarCoeff_cyclicInterlacedGF_exact_ray_isEquivalent hm_pos tendsto_id hs).congr_right
    (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only [id_eq]
  rw [show (m : ℝ) * (r : ℝ) = ((r * m : ℕ) : ℝ) by push_cast; ring,
    show (1 + (m : ℝ)) * (r : ℝ) = (((1 + m) * r : ℕ) : ℝ) by push_cast; ring]

/-- Floor-ray specialization (`arXiv:2405.08133`, lines 192–195) for arbitrary real `ℓ > 0` with
`s r = Nat.floor (ℓ * r)`. -/
theorem bivarCoeff_cyclicInterlacedGF_floor_ray_isEquivalent {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (fun r ↦ bivarCoeff cyclicInterlacedGF r (Nat.floor (ℓ * r))) ~[atTop]
      fun r ↦ (r : ℂ) ^ (-(3 : ℂ) / 2) *
        ((1 / (1 + ℓ) : ℝ) : ℂ) ^ (-(r : ℤ)) *
        ((ℓ / (1 + ℓ) : ℝ) : ℂ) ^ (-((Nat.floor (ℓ * r) : ℕ) : ℤ)) /
          Complex.sqrt (2 * (Real.pi : ℂ) * (ℓ : ℂ) * (1 + (ℓ : ℂ))) := by
  refine bivarCoeff_cyclicInterlacedGF_isEquivalent hℓ (B := 1 / ℓ) tendsto_id ?_
  refine Filter.Eventually.of_forall fun r ↦ ?_
  have hle : (Nat.floor (ℓ * r) : ℝ) ≤ ℓ * (r : ℝ) := Nat.floor_le (by positivity)
  have hlt : ℓ * (r : ℝ) < (Nat.floor (ℓ * r) : ℝ) + 1 := Nat.lt_floor_add_one (ℓ * (r : ℝ))
  have hpos : 0 ≤ (r : ℝ) - (1 / ℓ) * (Nat.floor (ℓ * r) : ℝ) := by
    have h1 : (1 / ℓ) * (Nat.floor (ℓ * r) : ℝ) ≤ (1 / ℓ) * (ℓ * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith [show (1 / ℓ) * (ℓ * (r : ℝ)) = (r : ℝ) by field_simp [hℓ.ne']]
  rw [abs_of_nonneg hpos, show (r : ℝ) - (1 / ℓ) * (Nat.floor (ℓ * r) : ℝ) =
      (1 / ℓ) * (ℓ * (r : ℝ) - (Nat.floor (ℓ * r) : ℝ)) by field_simp [hℓ.ne']]
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_one _)

end Papers.arxiv_2405_08133
