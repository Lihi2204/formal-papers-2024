module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.SeqChainComplete
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fixed-Point Theorems on Partially Ordered Sets (Section 2)

Formalization of orbital order continuity (`IsOrbitallyOrderContinuousAt`), the poset fixed-point
results, characterizations, corollaries, and separating examples from Section 2
of Estevan, Miñana, and Valero, *"On fixed point theory in partially ordered sets and an application
to asymptotic complexity of algorithms"*, `arXiv:2401.13400v1`, under standard Lean axioms.

## Main declarations

- **Kleene fixed-point theorem**: `Papers.arxiv_2401_13400.monotdcpo2`.
- **Orbital order continuity**: `Papers.arxiv_2401_13400.IsOrbitallyOrderContinuousAt`,
  `Papers.arxiv_2401_13400.isOrbitallyOrderContinuousAt_def`,
  `Papers.arxiv_2401_13400.isOrbitallyOrderContinuousAt_iff`,
  `Papers.arxiv_2401_13400.seqOrderContinuous_isOrbitallyOrderContinuousAt`.
- **Non-monotone / non-order-continuous example on `[0, 1]`**:
  `Papers.arxiv_2401_13400.nonOrderContMap`,
  `Papers.arxiv_2401_13400.nonOrderContMap_not_monotone`,
  `Papers.arxiv_2401_13400.nonOrderContMap_not_seqOrderContinuous`,
  `Papers.arxiv_2401_13400.nonOrderContMap_one_mem_fixedPoints`,
  `Papers.arxiv_2401_13400.nonOrderContMap_half_orbit_and_fixedPoint`,
  `Papers.arxiv_2401_13400.nonOrderContMap_least_fixedPoint`.
- **Sequential vs. orbital order continuity and Example `NOOC` erratum**:
  `Papers.arxiv_2401_13400.NoocCarrier`, `Papers.arxiv_2401_13400.noocHalfMap`,
  `Papers.arxiv_2401_13400.erratum_noocHalfMap_not_monotone`,
  `Papers.arxiv_2401_13400.erratum_noocHalfMap_not_seqOrderContinuous`,
  `Papers.arxiv_2401_13400.erratum_nooc_no_seqOrderContinuous_not_orbitallyContinuous_at_one`,
  `Papers.arxiv_2401_13400.noocRepairedMap`,
  `Papers.arxiv_2401_13400.noocRepairedMap_seqOrderContinuous`,
  `Papers.arxiv_2401_13400.noocRepairedMap_not_orbitallyContinuous_at_zero`.
- **Additional separating examples**: `Papers.arxiv_2401_13400.Nm2Carrier`,
  `Papers.arxiv_2401_13400.nm2Map`, `Papers.arxiv_2401_13400.nm2Map_not_monotone`,
  `Papers.arxiv_2401_13400.nm2Map_not_seqOrderContinuous`,
  `Papers.arxiv_2401_13400.nm2Map_orbitallyContinuous`,
  `Papers.arxiv_2401_13400.exDeMap`, `Papers.arxiv_2401_13400.exDeMap_monotone`,
  `Papers.arxiv_2401_13400.exDeMap_not_antitone`,
  `Papers.arxiv_2401_13400.exDeMap_orbit_antitone`,
  `Papers.arxiv_2401_13400.exDeMap_orbit_not_monotone`,
  `Papers.arxiv_2401_13400.exDeMap_orbit_isLUB`,
  `Papers.arxiv_2401_13400.exDeMap_orbitallyContinuous`,
  `Papers.arxiv_2401_13400.icoZeroTwo_not_seqChainComplete`,
  `Papers.arxiv_2401_13400.icoZeroTwoMap`,
  `Papers.arxiv_2401_13400.icoZeroTwoMap_fixedPoint_and_orbit`.
- **Orbital Kleene theorem and corollaries**:
  `Papers.arxiv_2401_13400.orbKleene_tfae`,
  `Papers.arxiv_2401_13400.orbKleene_one_iff_two`,
  `Papers.arxiv_2401_13400.orbKleene_one_iff_three`,
  `Papers.arxiv_2401_13400.nufp_id_orbitallyContinuous`,
  `Papers.arxiv_2401_13400.nufp_id_fixedPoints`,
  `Papers.arxiv_2401_13400.orbKleenecor`,
  `Papers.arxiv_2401_13400.orbdcop_iff`, `Papers.arxiv_2401_13400.orbdcop_witness`,
  `Papers.arxiv_2401_13400.orbdcop2`,
  `Papers.arxiv_2401_13400.orbmonot_iff`, `Papers.arxiv_2401_13400.orbmonot_least`,
  `Papers.arxiv_2401_13400.ex_nm_counterexample`,
  `Papers.arxiv_2401_13400.monotdcpo_iff`, `Papers.arxiv_2401_13400.monotdcpo_witness`.

## Source correspondence

- `main.tex` (`\label{Results}`, lines 224–483):
  - `\label{monotdcpo2}`: `monotdcpo2`
  - Orbital order continuity definition (lines 277–279): `IsOrbitallyOrderContinuousAt`,
    `isOrbitallyOrderContinuousAt_def`, `isOrbitallyOrderContinuousAt_iff`
  - `\label{non_order_cont}`: `nonOrderContMap`, `nonOrderContMap_not_monotone`,
    `nonOrderContMap_not_seqOrderContinuous`, `nonOrderContMap_one_mem_fixedPoints`,
    `nonOrderContMap_half_orbit_and_fixedPoint`, `nonOrderContMap_least_fixedPoint`
  - `\label{NOOC}`: `NoocCarrier`, `noocHalfMap`, `erratum_noocHalfMap_not_monotone`,
    `erratum_noocHalfMap_not_seqOrderContinuous`,
    `erratum_nooc_no_seqOrderContinuous_not_orbitallyContinuous_at_one`,
    `noocRepairedMap`, `noocRepairedMap_seqOrderContinuous`,
    `noocRepairedMap_not_orbitallyContinuous_at_zero`
  - Remark after `\label{NOOC}` (line 297): `seqOrderContinuous_isOrbitallyOrderContinuousAt`
  - `\label{NM2}`: `Nm2Carrier`, `nm2Map`, `nm2Map_not_monotone`,
    `nm2Map_not_seqOrderContinuous`, `nm2Map_orbitallyContinuous`
  - `\label{ExDe}`: `exDeMap`, `exDeMap_monotone`, `exDeMap_not_antitone`,
    `exDeMap_orbit_antitone`, `exDeMap_orbit_not_monotone`, `exDeMap_orbit_isLUB`,
    `exDeMap_orbitallyContinuous`
  - Unnumbered example on `[0, 2)` (lines 321–323): `icoZeroTwo_not_seqChainComplete`,
    `icoZeroTwoMap`, `icoZeroTwoMap_fixedPoint_and_orbit`
  - `\label{orbKleene}`: `orbKleene_tfae`, `orbKleene_one_iff_two`, `orbKleene_one_iff_three`
  - `\label{NUFP}`: `nufp_id_orbitallyContinuous`, `nufp_id_fixedPoints`
  - `\label{orbKleenecor}`: `orbKleenecor`
  - `\label{orbdcop}`: `orbdcop_iff`, `orbdcop_witness`
  - `\label{orbdcop2}`: `orbdcop2`
  - `\label{orbmonot}`: `orbmonot_iff`, `orbmonot_least`
  - `\label{NM}`: `ex_nm_counterexample`
  - `\label{monotdcpo}`: `monotdcpo_iff`, `monotdcpo_witness`

## Formalization Notes

- **Example `\label{NOOC}` (`arXiv:2401.13400v1`, lines 288–295)**:
  1. The example defines `f(x) = x / 2` on `([0, 1], ≤₁)` (where `x ≤₁ y ↔ x = y ∨ y = 1`) and
     claims `f` is `≤₁`-continuous on the ground that increasing sequences in `([0, 1], ≤₁)`
     must be constant. That claim is false: `0 ≤₁ 1` holds whereas `f(0) = 0 ≰₁ 1 / 2 = f(1)`
     (`erratum_noocHalfMap_not_monotone`), and the increasing sequence `x 0 = 0`, `x (n + 1) = 1`
     has supremum `1` while `f ∘ x` has supremum `1 ≠ 1 / 2 = f(1)`
     (`erratum_noocHalfMap_not_seqOrderContinuous`).
  2. Furthermore, no sequentially order-continuous self-map on `([0, 1], ≤₁)` can fail orbital
     order-continuity at `1` (`erratum_nooc_no_seqOrderContinuous_not_orbitallyContinuous_at_one`),
     since `1` is the top element of `([0, 1], ≤₁)` and any monotone map `g` either fixes `1`
     or is constant.
  3. **Repair**: Replacing `f` by `noocRepairedMap` (sending `x < 1` to `1 / 2` and `1` to `1`)
     yields a sequentially order-continuous map (`noocRepairedMap_seqOrderContinuous`) that
     fails orbital order-continuity at `0` (`noocRepairedMap_not_orbitallyContinuous_at_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2401_13400

private theorem nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  have hlt : n < 2 ^ n := Nat.lt_pow_self (by norm_num : 1 < 2)
  exact_mod_cast hlt

/-! ### Orbital Order Continuity -/

section OrbitalContinuity

variable {P : Type*} [Preorder P]

/-- A self-map `f : P → P` on a preorder is *orbitally order continuous at `x₀`* if whenever
`u` is a least upper bound of the orbit `{f^[n] x₀ | n : ℕ}`, `f u` is a least upper bound of
the shifted orbit `{f^[n + 1] x₀ | n : ℕ}`. -/
def IsOrbitallyOrderContinuousAt (f : P → P) (x₀ : P) : Prop :=
  ∀ u : P,
    IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) u →
      IsLUB (Set.range fun n : ℕ ↦ f^[n + 1] x₀) (f u)

/-- Definitional unfolding of `IsOrbitallyOrderContinuousAt`. -/
theorem isOrbitallyOrderContinuousAt_def (f : P → P) (x₀ : P) :
    IsOrbitallyOrderContinuousAt f x₀ =
      (∀ u : P,
        IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) u →
          IsLUB (Set.range fun n : ℕ ↦ f^[n + 1] x₀) (f u)) :=
  rfl

/-- Logical characterization of `IsOrbitallyOrderContinuousAt`. -/
@[simp, grind =]
theorem isOrbitallyOrderContinuousAt_iff {f : P → P} {x₀ : P} :
    IsOrbitallyOrderContinuousAt f x₀ ↔
      ∀ u : P,
        IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) u →
          IsLUB (Set.range fun n : ℕ ↦ f^[n + 1] x₀) (f u) :=
  Iff.rfl

end OrbitalContinuity

/-- Every sequentially order-continuous self-map on a preorder is orbitally order continuous at
every pre-fixed point `x₀ ≤ f x₀`. -/
theorem seqOrderContinuous_isOrbitallyOrderContinuousAt {X : Type*} [Preorder X] {f : X → X}
    (hf : Order.IsSeqOrderContinuous f) {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    IsOrbitallyOrderContinuousAt f x₀ := by
  intro u hu
  have hmono : Monotone fun n : ℕ ↦ f^[n] x₀ :=
    hf.monotone.monotone_iterate_of_le_map hx₀
  have hcomp : (f ∘ fun n : ℕ ↦ f^[n] x₀) = fun n : ℕ ↦ f^[n + 1] x₀ := by
    ext n
    exact (Function.iterate_succ_apply' f n x₀).symm
  simpa [hcomp] using hf hmono hu

/-! ### Kleene Fixed-Point Theorem and Non-Monotone Example -/

/-- Kleene's fixed-point theorem: on a sequentially chain-complete partial order `X`, if
`f : X → X` is sequentially order continuous and `x₀ ≤ f x₀`, then the orbit supremum `xStar`
is a fixed point above `x₀`, lies below every pre-fixed point above `x₀`, and is the least fixed
point of `f` in `Set.Ici x₀`. -/
theorem monotdcpo2 {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X] {f : X → X}
    (hf : Order.IsSeqOrderContinuous f) {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧
        xStar ∈ Set.Ici x₀ ∧
        (∀ y₀ : X, x₀ ≤ y₀ → f y₀ ≤ y₀ → xStar ∈ Set.Iic y₀) ∧
        IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar :=
  Order.exists_mem_fixedPoints_of_isSeqOrderContinuous hf hx₀

/-- Self-map on `unitInterval` given by `1 - x / 2` on `[0, 1 / 2)` and `(1 + x) / 2` on
`[1 / 2, 1]`. -/
noncomputable def nonOrderContMap (x : unitInterval) : unitInterval := by
  classical
  exact if (x : ℝ) < 1 / 2 then
    ⟨1 - (x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else
    ⟨(1 + (x : ℝ)) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Evaluation of `nonOrderContMap` on `[0, 1 / 2)`. -/
theorem nonOrderContMap_of_lt {x : unitInterval} (hx : (x : ℝ) < 1 / 2) :
    (nonOrderContMap x : ℝ) = 1 - (x : ℝ) / 2 := by
  classical
  simp only [nonOrderContMap]
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Evaluation of `nonOrderContMap` on `[1 / 2, 1]`. -/
theorem nonOrderContMap_of_le {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    (nonOrderContMap x : ℝ) = (1 + (x : ℝ)) / 2 := by
  classical
  simp only [nonOrderContMap]
  split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

/-- `nonOrderContMap` is not monotone on `unitInterval`. -/
theorem nonOrderContMap_not_monotone : ¬ Monotone nonOrderContMap := by
  intro hmono
  let quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hle : quarter ≤ half := Subtype.coe_le_coe.mpr (by norm_num [quarter, half])
  have hmap : (nonOrderContMap quarter : ℝ) ≤ (nonOrderContMap half : ℝ) :=
    Subtype.coe_le_coe.mpr (hmono hle)
  rw [nonOrderContMap_of_lt (by norm_num [quarter]),
    nonOrderContMap_of_le (by norm_num [half])] at hmap
  norm_num [quarter, half] at hmap

/-- `nonOrderContMap` is not sequentially order continuous on `unitInterval`. -/
theorem nonOrderContMap_not_seqOrderContinuous : ¬ Order.IsSeqOrderContinuous nonOrderContMap :=
  fun hf ↦ nonOrderContMap_not_monotone hf.monotone

/-- `1` is a fixed point of `nonOrderContMap`. -/
theorem nonOrderContMap_one_mem_fixedPoints :
    (1 : unitInterval) ∈ Function.fixedPoints nonOrderContMap := by
  change nonOrderContMap 1 = 1
  ext
  rw [nonOrderContMap_of_le (by norm_num)]
  norm_num

private theorem coe_iterate_nonOrderContMap_half (n : ℕ) :
    (nonOrderContMap^[n] ⟨1 / 2, by norm_num⟩ : ℝ) = 1 - 1 / (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have h : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      exact_mod_cast h
    have hdiv : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    have hge : 1 / 2 ≤ (nonOrderContMap^[k] ⟨1 / 2, by norm_num⟩ : ℝ) := by linarith
    rw [nonOrderContMap_of_le hge, ih]
    ring

private theorem isLUB_shift_iterate_nonOrderContMap_half (k : ℕ) :
    IsLUB (Set.range fun n : ℕ ↦ nonOrderContMap^[n + k] ⟨1 / 2, by norm_num⟩) 1 := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← Subtype.coe_le_coe, coe_iterate_nonOrderContMap_half]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + k + 1) := by positivity
    change 1 - 1 / (2 : ℝ) ^ (n + k + 1) ≤ 1
    linarith
  · by_contra hlt
    rw [not_le, ← Subtype.coe_lt_coe] at hlt
    change (b : ℝ) < 1 at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + k + 1) := by
      have h1 : (n : ℝ) + 1 ≤ ((n + k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        linarith
      exact h1.trans (nat_add_one_le_two_pow (n + k + 1))
    have hdiv : 1 / (2 : ℝ) ^ (n + k + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hmem : (nonOrderContMap^[n + k] ⟨1 / 2, by norm_num⟩ : ℝ) ≤ (b : ℝ) :=
      Subtype.coe_le_coe.mpr (hb ⟨n, rfl⟩)
    rw [coe_iterate_nonOrderContMap_half] at hmem
    linarith

/-- Starting from `1 / 2`, `nonOrderContMap` satisfies `1 / 2 ≤ nonOrderContMap (1 / 2)`, has a
monotone orbit with least upper bound `1`, and is orbitally order continuous at `1 / 2`. -/
theorem nonOrderContMap_half_orbit_and_fixedPoint :
    (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ nonOrderContMap ⟨1 / 2, by norm_num⟩ ∧
      Monotone (fun n : ℕ ↦ nonOrderContMap^[n] ⟨1 / 2, by norm_num⟩) ∧
      IsLUB (Set.range fun n : ℕ ↦ nonOrderContMap^[n] ⟨1 / 2, by norm_num⟩) 1 ∧
      IsOrbitallyOrderContinuousAt nonOrderContMap ⟨1 / 2, by norm_num⟩ := by
  refine ⟨?_, ?_, isLUB_shift_iterate_nonOrderContMap_half 0, ?_⟩
  · rw [← Subtype.coe_le_coe, nonOrderContMap_of_le (by norm_num)]
    norm_num
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [← Subtype.coe_le_coe, coe_iterate_nonOrderContMap_half, coe_iterate_nonOrderContMap_half]
    have hpow : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ (n + 1))
    have hdiv : 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / (2 : ℝ) ^ (n + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith
  · intro u hu
    have hu_eq : u = 1 := hu.unique (isLUB_shift_iterate_nonOrderContMap_half 0)
    have hfix : nonOrderContMap u = 1 := by
      rw [hu_eq]
      exact nonOrderContMap_one_mem_fixedPoints
    rw [hfix]
    exact isLUB_shift_iterate_nonOrderContMap_half 1

/-- `1` lies below every pre-fixed point of `nonOrderContMap` above `1 / 2` and is the least
fixed point in `Set.Ici (1 / 2)`. -/
theorem nonOrderContMap_least_fixedPoint :
    (∀ y₀ : unitInterval,
      (⟨1 / 2, by norm_num⟩ : unitInterval) ≤ y₀ →
      nonOrderContMap y₀ ≤ y₀ →
      (1 : unitInterval) ∈ Set.Iic y₀) ∧
      IsLeast (Function.fixedPoints nonOrderContMap ∩ Set.Ici ⟨1 / 2, by norm_num⟩) 1 := by
  have hpref : ∀ y₀ : unitInterval, nonOrderContMap y₀ ≤ y₀ → (1 : unitInterval) ≤ y₀ := by
    intro y₀ hy
    rw [← Subtype.coe_le_coe] at hy ⊢
    change (nonOrderContMap y₀ : ℝ) ≤ (y₀ : ℝ) at hy
    change (1 : ℝ) ≤ (y₀ : ℝ)
    by_cases hlt : (y₀ : ℝ) < 1 / 2
    · rw [nonOrderContMap_of_lt hlt] at hy
      linarith
    · rw [nonOrderContMap_of_le (not_lt.mp hlt)] at hy
      linarith
  refine ⟨fun y₀ _ hy ↦ hpref y₀ hy, ⟨⟨nonOrderContMap_one_mem_fixedPoints, ?_⟩, ?_⟩⟩
  · rw [Set.mem_Ici, ← Subtype.coe_le_coe]
    norm_num
  · rintro y₀ ⟨hy₀_fix, _⟩
    exact hpref y₀ hy₀_fix.le

/-! ### Example `NOOC`, Source Erratum, and Remark on Continuity -/

/-- Carrier of the poset `([0, 1], ≤₁)` where `x ≤₁ y ↔ x = y ∨ y = 1`. -/
@[ext]
structure NoocCarrier : Type where
  /-- Underlying point in `[0, 1]`. -/
  val : unitInterval

/-- Coercion from `NoocCarrier` to `ℝ`. -/
@[coe]
def NoocCarrier.toReal (x : NoocCarrier) : ℝ := (x.val : ℝ)

instance : CoeOut NoocCarrier ℝ := ⟨NoocCarrier.toReal⟩

private lemma NoocCarrier.coe_inj {x y : NoocCarrier} (h : (x : ℝ) = (y : ℝ)) : x = y := by
  ext
  exact h

instance : PartialOrder NoocCarrier where
  le x y := (x : ℝ) = (y : ℝ) ∨ (y : ℝ) = 1
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hyz with hyz | hz1
    · rcases hxy with hxy | hy1
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hyz ▸ hy1)
    · exact Or.inr hz1
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | hy1
    · exact NoocCarrier.coe_inj hxy
    · rcases hyx with hyx | hx1
      · exact NoocCarrier.coe_inj hyx.symm
      · exact NoocCarrier.coe_inj (hx1.trans hy1.symm)

/-- Order characterization on `NoocCarrier`. -/
@[simp, grind =]
theorem NoocCarrier.le_iff {x y : NoocCarrier} :
    x ≤ y ↔ (x : ℝ) = (y : ℝ) ∨ (y : ℝ) = 1 :=
  Iff.rfl

private theorem NoocCarrier.le_one (x : NoocCarrier) : (x : ℝ) ≤ 1 :=
  x.val.2.2

private theorem NoocCarrier.nonneg (x : NoocCarrier) : 0 ≤ (x : ℝ) :=
  x.val.2.1

/-- The bottom-left element `0` in `NoocCarrier`. -/
def noocZero : NoocCarrier := ⟨(0 : unitInterval)⟩

/-- The midpoint element `1 / 2` in `NoocCarrier`. -/
noncomputable def noocHalf : NoocCarrier := ⟨⟨1 / 2, by constructor <;> norm_num⟩⟩

/-- The top element `1` in `NoocCarrier`. -/
def noocOne : NoocCarrier := ⟨(1 : unitInterval)⟩

private theorem NoocCarrier.le_top (x : NoocCarrier) : x ≤ noocOne :=
  Or.inr rfl

private theorem NoocCarrier.top_le_iff {x : NoocCarrier} : noocOne ≤ x ↔ x = noocOne := by
  rw [NoocCarrier.le_iff]
  change (1 : ℝ) = (x : ℝ) ∨ (x : ℝ) = 1 ↔ x = noocOne
  constructor
  · rintro (h | h)
    · exact NoocCarrier.coe_inj h.symm
    · exact NoocCarrier.coe_inj h
  · rintro rfl
    exact Or.inr rfl

/-- The halving map `x ↦ x / 2` on `NoocCarrier`. -/
noncomputable def noocHalfMap (x : NoocCarrier) : NoocCarrier :=
  ⟨⟨(x : ℝ) / 2, by constructor <;> linarith [NoocCarrier.nonneg x, NoocCarrier.le_one x]⟩⟩

/-- Erratum counterexample: `noocHalfMap` is not monotone on `NoocCarrier`, since `0 ≤₁ 1`
while `0 ≰₁ 1 / 2`. -/
theorem erratum_noocHalfMap_not_monotone : ¬ Monotone noocHalfMap := by
  intro hmono
  have hle : noocZero ≤ noocOne := NoocCarrier.le_top noocZero
  have hmap : noocHalfMap noocZero ≤ noocHalfMap noocOne := hmono hle
  rw [NoocCarrier.le_iff] at hmap
  change (0 : ℝ) / 2 = (1 : ℝ) / 2 ∨ (1 : ℝ) / 2 = 1 at hmap
  norm_num at hmap

/-- Erratum counterexample: `noocHalfMap` is not sequentially order continuous on `NoocCarrier`,
witnessed by the increasing sequence `x 0 = 0`, `x (n + 1) = 1`. -/
theorem erratum_noocHalfMap_not_seqOrderContinuous : ¬ Order.IsSeqOrderContinuous noocHalfMap := by
  intro hf
  let x : ℕ → NoocCarrier := fun n ↦ if n = 0 then noocZero else noocOne
  have hx : Monotone x := by
    intro m n hmn
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · simp only [x, hm, hn, ↓reduceIte, le_rfl]
      · simp only [x, hm, hn, ↓reduceIte]
        exact NoocCarrier.le_top noocZero
    · have hn : n ≠ 0 := fun h ↦ hm (Nat.le_zero.mp (h ▸ hmn))
      simp only [x, hm, hn, ↓reduceIte, le_rfl]
  have hlub : IsLUB (Set.range x) noocOne := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact NoocCarrier.le_top _
    · exact hb ⟨1, rfl⟩
  have hflub : IsLUB (Set.range (noocHalfMap ∘ x)) (noocHalfMap noocOne) := hf hx hlub
  have h0 : noocHalfMap noocZero ≤ noocHalfMap noocOne := hflub.1 ⟨0, rfl⟩
  rw [NoocCarrier.le_iff] at h0
  change (0 : ℝ) / 2 = (1 : ℝ) / 2 ∨ (1 : ℝ) / 2 = 1 at h0
  norm_num at h0

/-- Erratum structural impossibility: every sequentially order-continuous self-map on
`NoocCarrier` is necessarily orbitally order continuous at `noocOne`. -/
theorem erratum_nooc_no_seqOrderContinuous_not_orbitallyContinuous_at_one :
    ∀ f : NoocCarrier → NoocCarrier,
      Order.IsSeqOrderContinuous f → IsOrbitallyOrderContinuousAt f noocOne := by
  intro f hf
  by_cases htop : f noocOne = noocOne
  · refine seqOrderContinuous_isOrbitallyOrderContinuousAt hf ?_
    rw [htop]
  · have hconst : ∀ y : NoocCarrier, f y = f noocOne := by
      intro y
      have hle : f y ≤ f noocOne := hf.monotone (NoocCarrier.le_top y)
      rw [NoocCarrier.le_iff] at hle
      rcases hle with h | h
      · exact NoocCarrier.coe_inj h
      · exact False.elim (htop (NoocCarrier.coe_inj h))
    have hiter_succ : ∀ n : ℕ, f^[n + 1] noocOne = f noocOne := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hconst]
    have hlub0 : IsLUB (Set.range fun n : ℕ ↦ f^[n] noocOne) noocOne := by
      refine ⟨fun _ _ ↦ NoocCarrier.le_top _, fun b hb ↦ ?_⟩
      exact hb ⟨0, rfl⟩
    intro u hu
    have hu_eq : u = noocOne := hu.unique hlub0
    have hfn : (fun n : ℕ ↦ f^[n + 1] noocOne) = fun _ ↦ f noocOne := funext hiter_succ
    rw [hu_eq, hfn, Set.range_const]
    exact isLUB_singleton

/-- Repaired self-map on `NoocCarrier` sending `x < 1` to `1 / 2` and `1` to `1`. -/
noncomputable def noocRepairedMap (x : NoocCarrier) : NoocCarrier := by
  classical
  exact if (x : ℝ) < 1 then noocHalf else noocOne

private theorem noocRepairedMap_of_lt {x : NoocCarrier} (hx : (x : ℝ) < 1) :
    noocRepairedMap x = noocHalf := by
  classical
  simp only [noocRepairedMap]
  split_ifs
  rfl

private theorem noocRepairedMap_one : noocRepairedMap noocOne = noocOne := by
  classical
  simp only [noocRepairedMap]
  split_ifs with h
  · change (1 : ℝ) < 1 at h
    exact False.elim (lt_irrefl _ h)
  · rfl

/-- `noocRepairedMap` is sequentially order continuous on `NoocCarrier`. -/
theorem noocRepairedMap_seqOrderContinuous : Order.IsSeqOrderContinuous noocRepairedMap := by
  intro x u hx hlub
  by_cases hconst : ∀ n : ℕ, x n = x 0
  · have hx_eq : x = fun _ ↦ x 0 := funext hconst
    have hu_eq : u = x 0 := by
      rw [hx_eq, Set.range_const] at hlub
      exact hlub.unique isLUB_singleton
    have hfx_eq : noocRepairedMap ∘ x = fun _ ↦ noocRepairedMap u :=
      funext fun n ↦ by rw [Function.comp_apply, hconst n, hu_eq]
    rw [hfx_eq, Set.range_const]
    exact isLUB_singleton
  · push Not at hconst
    obtain ⟨n, hn⟩ := hconst
    have h0n : x 0 ≤ x n := hx (Nat.zero_le n)
    rw [NoocCarrier.le_iff] at h0n
    have hn_one : x n = noocOne := by
      rcases h0n with h | h
      · exact False.elim (hn (NoocCarrier.coe_inj h.symm))
      · exact NoocCarrier.coe_inj h
    have hu_one : u = noocOne := by
      have h1 : noocOne ≤ u := hn_one ▸ hlub.1 ⟨n, rfl⟩
      exact NoocCarrier.top_le_iff.mp h1
    rw [hu_one, noocRepairedMap_one]
    refine ⟨fun _ _ ↦ NoocCarrier.le_top _, fun b hb ↦ ?_⟩
    exact hb ⟨n, by simp only [Function.comp_apply, hn_one, noocRepairedMap_one]⟩

/-- `noocRepairedMap` is not orbitally order continuous at `noocZero`. -/
theorem noocRepairedMap_not_orbitallyContinuous_at_zero :
    ¬ IsOrbitallyOrderContinuousAt noocRepairedMap noocZero := by
  intro horb
  have hiter_succ : ∀ n : ℕ, noocRepairedMap^[n + 1] noocZero = noocHalf := by
    intro n
    induction n with
    | zero =>
      exact noocRepairedMap_of_lt (by change (0 : ℝ) < 1; norm_num)
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact noocRepairedMap_of_lt (by change (1 / 2 : ℝ) < 1; norm_num)
  have hlub0 : IsLUB (Set.range fun n : ℕ ↦ noocRepairedMap^[n] noocZero) noocOne := by
    refine ⟨fun _ _ ↦ NoocCarrier.le_top _, fun b hb ↦ ?_⟩
    have h0b : noocZero ≤ b := hb ⟨0, rfl⟩
    have hhb : noocHalf ≤ b := hb ⟨1, hiter_succ 0⟩
    rw [NoocCarrier.le_iff] at h0b hhb
    rcases h0b with h0 | h1
    · rcases hhb with hh | h1
      · change (0 : ℝ) = (b : ℝ) at h0
        change (1 / 2 : ℝ) = (b : ℝ) at hh
        linarith
      · rw [NoocCarrier.le_iff]
        exact Or.inr h1
    · rw [NoocCarrier.le_iff]
      exact Or.inr h1
  have hshifted :
      IsLUB (Set.range fun n : ℕ ↦ noocRepairedMap^[n + 1] noocZero)
        (noocRepairedMap noocOne) := horb noocOne hlub0
  have hfn : (fun n : ℕ ↦ noocRepairedMap^[n + 1] noocZero) = fun _ ↦ noocHalf :=
    funext hiter_succ
  rw [noocRepairedMap_one, hfn, Set.range_const] at hshifted
  have hle : noocOne ≤ noocHalf := hshifted.2 (fun _ hy ↦ by rw [hy])
  rw [NoocCarrier.le_iff] at hle
  change (1 : ℝ) = 1 / 2 ∨ (1 / 2 : ℝ) = 1 at hle
  norm_num at hle

/-! ### Examples `NM2`, `ExDe`, and Non-Chain-Complete `[0, 2)` -/

/-- Carrier `[0, 1] ∪ {2}` for the poset of Example `NM2`. -/
@[ext]
structure Nm2Carrier : Type where
  /-- Underlying real number in `[0, 1] ∪ {2}`. -/
  val : ℝ
  /-- Membership condition `val ∈ [0, 1] ∨ val = 2`. -/
  mem : val ∈ Set.Icc (0 : ℝ) 1 ∨ val = 2

/-- Coercion from `Nm2Carrier` to `ℝ`. -/
@[coe]
def Nm2Carrier.toReal (x : Nm2Carrier) : ℝ := x.val

instance : CoeOut Nm2Carrier ℝ := ⟨Nm2Carrier.toReal⟩

private lemma Nm2Carrier.coe_inj {x y : Nm2Carrier} (h : (x : ℝ) = (y : ℝ)) : x = y := by
  ext
  exact h

instance : PartialOrder Nm2Carrier where
  le x y :=
    ((x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (y : ℝ) ≤ (x : ℝ)) ∨
      ((x : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∪ {2} ∧ (y : ℝ) = 2)
  le_refl x := by
    rcases x.mem with hx | hx
    · exact Or.inl ⟨hx, hx, le_rfl⟩
    · exact Or.inr ⟨Or.inr hx, hx⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨hx, hy, hle_yx⟩ | ⟨hx, hy2⟩
    · rcases hyz with ⟨_, hz, hle_zy⟩ | ⟨hy_ioc, hz2⟩
      · exact Or.inl ⟨hx, hz, hle_zy.trans hle_yx⟩
      · have hy_pos : 0 < (y : ℝ) := by
          rcases hy_ioc with hy_ioc | hy2
          · exact hy_ioc.1
          · change (y : ℝ) = 2 at hy2
            linarith [hy.2]
        exact Or.inr ⟨Or.inl ⟨by linarith, hx.2⟩, hz2⟩
    · rcases hyz with ⟨hy, _, _⟩ | ⟨_, hz2⟩
      · change (y : ℝ) = 2 at hy2
        linarith [hy.2]
      · exact Or.inr ⟨hx, hz2⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨hx, hy, hle_yx⟩ | ⟨_, hy2⟩
    · rcases hyx with ⟨_, _, hle_xy⟩ | ⟨_, hx2⟩
      · exact Nm2Carrier.coe_inj (le_antisymm hle_xy hle_yx)
      · change (x : ℝ) = 2 at hx2
        linarith [hx.2]
    · rcases hyx with ⟨hy_icc, _, _⟩ | ⟨_, hx2⟩
      · change (y : ℝ) = 2 at hy2
        linarith [hy_icc.2]
      · exact Nm2Carrier.coe_inj (hx2.trans hy2.symm)

/-- Order characterization on `Nm2Carrier`. -/
@[simp, grind =]
theorem Nm2Carrier.le_iff {x y : Nm2Carrier} :
    x ≤ y ↔
      ((x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (y : ℝ) ≤ (x : ℝ)) ∨
        ((x : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∪ {2} ∧ (y : ℝ) = 2) :=
  Iff.rfl

/-- The element `0` in `Nm2Carrier`. -/
def nm2Zero : Nm2Carrier := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩

/-- The element `1` in `Nm2Carrier`. -/
def nm2One : Nm2Carrier := ⟨1, Or.inl ⟨zero_le_one, le_rfl⟩⟩

/-- The element `2` in `Nm2Carrier`. -/
def nm2Two : Nm2Carrier := ⟨2, Or.inr rfl⟩

/-- Self-map on `Nm2Carrier` sending `[0, 1]` to `0` and `2` to `2`. -/
noncomputable def nm2Map (x : Nm2Carrier) : Nm2Carrier := by
  classical
  exact if (x : ℝ) ≤ 1 then nm2Zero else nm2Two

private theorem nm2Map_of_le_one {x : Nm2Carrier} (hx : (x : ℝ) ≤ 1) :
    nm2Map x = nm2Zero := by
  classical
  simp only [nm2Map]
  split_ifs
  rfl

private theorem nm2Map_two : nm2Map nm2Two = nm2Two := by
  classical
  simp only [nm2Map]
  split_ifs with h
  · change (2 : ℝ) ≤ 1 at h
    linarith
  · rfl

/-- `nm2Map` is not monotone on `Nm2Carrier`, since `1 ≤ 2` while `0 ≰ 2`. -/
theorem nm2Map_not_monotone : ¬ Monotone nm2Map := by
  intro hmono
  have h12 : nm2One ≤ nm2Two := by
    rw [Nm2Carrier.le_iff]
    exact Or.inr ⟨Or.inl ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hmap : nm2Map nm2One ≤ nm2Map nm2Two := hmono h12
  rw [nm2Map_of_le_one (by change (1 : ℝ) ≤ 1; norm_num), nm2Map_two, Nm2Carrier.le_iff] at hmap
  rcases hmap with ⟨_, h2, _⟩ | ⟨h0, _⟩
  · change (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 at h2
    linarith [h2.2]
  · change (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∪ {2} at h0
    rcases h0 with h0 | h0
    · linarith [h0.1]
    · change (0 : ℝ) = 2 at h0
      norm_num at h0

/-- `nm2Map` is not sequentially order continuous on `Nm2Carrier`. -/
theorem nm2Map_not_seqOrderContinuous : ¬ Order.IsSeqOrderContinuous nm2Map :=
  fun hf ↦ nm2Map_not_monotone hf.monotone

private theorem nm2Map_isLUB_of_le_one {x₀ : Nm2Carrier} (hx₀ : (x₀ : ℝ) ≤ 1) :
    IsLUB (Set.range fun n : ℕ ↦ nm2Map^[n] x₀) nm2Zero := by
  have hx₀_icc : (x₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases x₀.mem with h | h
    · exact h
    · change (x₀ : ℝ) = 2 at h
      linarith
  have hiter_succ : ∀ n : ℕ, nm2Map^[n + 1] x₀ = nm2Zero := by
    intro n
    induction n with
    | zero => exact nm2Map_of_le_one hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact nm2Map_of_le_one (by change (0 : ℝ) ≤ 1; norm_num)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      dsimp only
      rw [Function.iterate_zero_apply, Nm2Carrier.le_iff]
      exact Or.inl ⟨hx₀_icc, ⟨le_rfl, zero_le_one⟩, hx₀_icc.1⟩
    | succ k =>
      dsimp only
      rw [hiter_succ k]
  · have h0b : nm2Zero ≤ b := by
      have hmem : nm2Zero ∈ Set.range fun n : ℕ ↦ nm2Map^[n] x₀ := ⟨1, hiter_succ 0⟩
      exact hb hmem
    rw [Nm2Carrier.le_iff] at h0b
    rcases h0b with ⟨_, hb_icc, hb0⟩ | ⟨h0, _⟩
    · have hb_eq : b = nm2Zero := Nm2Carrier.coe_inj (le_antisymm hb0 hb_icc.1)
      rw [hb_eq]
    · change (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∪ {2} at h0
      rcases h0 with h0 | h0
      · linarith [h0.1]
      · change (0 : ℝ) = 2 at h0
        norm_num at h0

/-- `nm2Map` is orbitally order continuous at every point of `Nm2Carrier`. -/
theorem nm2Map_orbitallyContinuous :
    ∀ x₀ : Nm2Carrier, IsOrbitallyOrderContinuousAt nm2Map x₀ := by
  intro x₀ u hu
  by_cases hx₀ : (x₀ : ℝ) ≤ 1
  · have hu_eq : u = nm2Zero := hu.unique (nm2Map_isLUB_of_le_one hx₀)
    have hsucc : ∀ n : ℕ, nm2Map^[n + 1] x₀ = nm2Zero := by
      intro n
      induction n with
      | zero => exact nm2Map_of_le_one hx₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact nm2Map_of_le_one (by change (0 : ℝ) ≤ 1; norm_num)
    have hfn : (fun n : ℕ ↦ nm2Map^[n + 1] x₀) = fun _ ↦ nm2Zero := funext hsucc
    rw [hu_eq, nm2Map_of_le_one (by change (0 : ℝ) ≤ 1; norm_num), hfn, Set.range_const]
    exact isLUB_singleton
  · have hx₀_two : x₀ = nm2Two := by
      rcases x₀.mem with h | h
      · exact absurd h.2 hx₀
      · exact Nm2Carrier.coe_inj h
    have hiter : ∀ n : ℕ, nm2Map^[n] x₀ = nm2Two := by
      intro n
      induction n with
      | zero => exact hx₀_two
      | succ k ih => rw [Function.iterate_succ_apply', ih, nm2Map_two]
    have hfn0 : (fun n : ℕ ↦ nm2Map^[n] x₀) = fun _ ↦ nm2Two := funext hiter
    have hfn1 : (fun n : ℕ ↦ nm2Map^[n + 1] x₀) = fun _ ↦ nm2Two :=
      funext fun n ↦ hiter (n + 1)
    rw [hfn0, Set.range_const] at hu
    have hu_eq : u = nm2Two := hu.unique isLUB_singleton
    rw [hu_eq, nm2Map_two, hfn1, Set.range_const]
    exact isLUB_singleton

/-- The halving self-map `x ↦ x / 2` on `unitInterval`. -/
noncomputable def exDeMap (x : unitInterval) : unitInterval :=
  ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- `exDeMap` is monotone on `unitInterval`. -/
theorem exDeMap_monotone : Monotone exDeMap := by
  intro x y hxy
  rw [← Subtype.coe_le_coe]
  exact div_le_div_of_nonneg_right (Subtype.coe_le_coe.mpr hxy) (by norm_num)

/-- `exDeMap` is not antitone on `unitInterval`, since `0 ≤ 1` while `0 < 1 / 2`. -/
theorem exDeMap_not_antitone : ¬ Antitone exDeMap := by
  intro hant
  have hle : (exDeMap (1 : unitInterval) : ℝ) ≤ (exDeMap (0 : unitInterval) : ℝ) :=
    Subtype.coe_le_coe.mpr (hant (by norm_num))
  change (1 : ℝ) / 2 ≤ 0 / 2 at hle
  norm_num at hle

private theorem coe_iterate_exDeMap (x₀ : unitInterval) (n : ℕ) :
    (exDeMap^[n] x₀ : ℝ) = (x₀ : ℝ) / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (exDeMap^[k] x₀ : ℝ) / 2 = (x₀ : ℝ) / (2 : ℝ) ^ (k + 1)
    rw [ih]
    ring

/-- For every `x₀ : unitInterval`, the orbit sequence `n ↦ exDeMap^[n] x₀` is decreasing
(antitone). -/
theorem exDeMap_orbit_antitone (x₀ : unitInterval) :
    Antitone (fun n : ℕ ↦ exDeMap^[n] x₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [← Subtype.coe_le_coe, coe_iterate_exDeMap, coe_iterate_exDeMap]
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  exact div_le_div_of_nonneg_left x₀.2.1 (by positivity) hpow

/-- The orbit of `1` under `exDeMap` is not increasing (not monotone). -/
theorem exDeMap_orbit_not_monotone :
    ¬ Monotone (fun n : ℕ ↦ exDeMap^[n] (1 : unitInterval)) := by
  intro hmono
  have hle : (exDeMap^[0] (1 : unitInterval) : ℝ) ≤ (exDeMap^[1] (1 : unitInterval) : ℝ) :=
    Subtype.coe_le_coe.mpr (hmono (Nat.zero_le 1))
  rw [coe_iterate_exDeMap, coe_iterate_exDeMap] at hle
  norm_num at hle

/-- For every `x₀ : unitInterval`, `x₀` is the least upper bound of `{exDeMap^[n] x₀ | n : ℕ}`
and `exDeMap x₀` is the least upper bound of `{exDeMap^[n + 1] x₀ | n : ℕ}`. -/
theorem exDeMap_orbit_isLUB (x₀ : unitInterval) :
    IsLUB (Set.range fun n : ℕ ↦ exDeMap^[n] x₀) x₀ ∧
      IsLUB (Set.range fun n : ℕ ↦ exDeMap^[n + 1] x₀) (exDeMap x₀) := by
  constructor
  · refine ⟨?_, fun b hb ↦ hb ⟨0, rfl⟩⟩
    rintro _ ⟨n, rfl⟩
    rw [← Subtype.coe_le_coe, coe_iterate_exDeMap]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      exact_mod_cast h
    exact div_le_self x₀.2.1 hpow
  · refine ⟨?_, fun b hb ↦ hb ⟨0, rfl⟩⟩
    rintro _ ⟨n, rfl⟩
    rw [← Subtype.coe_le_coe, coe_iterate_exDeMap]
    change (x₀ : ℝ) / (2 : ℝ) ^ (n + 1) ≤ (x₀ : ℝ) / 2
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have h : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
      exact_mod_cast h
    exact div_le_div_of_nonneg_left x₀.2.1 (by norm_num) hpow

/-- `exDeMap` is orbitally order continuous at every `x₀ : unitInterval`. -/
theorem exDeMap_orbitallyContinuous :
    ∀ x₀ : unitInterval, IsOrbitallyOrderContinuousAt exDeMap x₀ := by
  intro x₀ u hu
  have hu_eq : u = x₀ := hu.unique (exDeMap_orbit_isLUB x₀).1
  rw [hu_eq]
  exact (exDeMap_orbit_isLUB x₀).2

/-- The half-open interval `Set.Ico (0 : ℝ) 2` is not sequentially chain-complete, as witnessed by
`n ↦ 2 - 1 / (n + 1)`. -/
theorem icoZeroTwo_not_seqChainComplete : ¬ Order.IsSeqChainComplete (Set.Ico (0 : ℝ) 2) := by
  intro h
  let x : ℕ → Set.Ico (0 : ℝ) 2 := fun n ↦ ⟨2 - 1 / ((n : ℝ) + 1), by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one hn
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩⟩
  have hx : Monotone x := by
    intro m n hmn
    change (x m : ℝ) ≤ (x n : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hmn_real
    dsimp [x]
    linarith
  obtain ⟨u, hu⟩ := @Order.IsSeqChainComplete.exists_isLUB _ _ h x hx
  have hu_lt : (u : ℝ) < 2 := u.2.2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hu_lt)
  have hle : (x n : ℝ) ≤ (u : ℝ) := Subtype.coe_le_coe.mpr (hu.1 ⟨n, rfl⟩)
  dsimp [x] at hle
  linarith

/-- Self-map `x ↦ (x + 1) / 2` on `Set.Ico (0 : ℝ) 2`. -/
noncomputable def icoZeroTwoMap (x : Set.Ico (0 : ℝ) 2) : Set.Ico (0 : ℝ) 2 :=
  ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

private theorem coe_iterate_icoZeroTwoMap_zero (n : ℕ) :
    (icoZeroTwoMap^[n] ⟨0, by norm_num⟩ : ℝ) = 1 - 1 / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((icoZeroTwoMap^[k] ⟨0, by norm_num⟩ : ℝ) + 1) / 2 = 1 - 1 / (2 : ℝ) ^ (k + 1)
    rw [ih]
    ring

private theorem isLUB_shift_iterate_icoZeroTwoMap_zero (k : ℕ) :
    IsLUB (Set.range fun n : ℕ ↦ icoZeroTwoMap^[n + k] ⟨0, by norm_num⟩)
      ⟨1, by norm_num⟩ := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [← Subtype.coe_le_coe, coe_iterate_icoZeroTwoMap_zero]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + k) := by positivity
    change 1 - 1 / (2 : ℝ) ^ (n + k) ≤ 1
    linarith
  · by_contra hlt
    rw [not_le, ← Subtype.coe_lt_coe] at hlt
    change (b : ℝ) < 1 at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + k) := by
      have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := nat_add_one_le_two_pow n
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + k) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n k)
      exact h1.trans h2
    have hdiv : 1 / (2 : ℝ) ^ (n + k) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hmem : (icoZeroTwoMap^[n + k] ⟨0, by norm_num⟩ : ℝ) ≤ (b : ℝ) :=
      Subtype.coe_le_coe.mpr (hb ⟨n, rfl⟩)
    rw [coe_iterate_icoZeroTwoMap_zero] at hmem
    linarith

/-- On `Set.Ico (0 : ℝ) 2`, `icoZeroTwoMap` fixes `1`, has an increasing orbit from `0`, is
orbitally order continuous at `0`, has orbit supremum `1`, and satisfies `1 ≤ y` for every
pre-fixed point `y` above `0`. -/
theorem icoZeroTwoMap_fixedPoint_and_orbit :
    (⟨1, by norm_num⟩ : Set.Ico (0 : ℝ) 2) ∈ Function.fixedPoints icoZeroTwoMap ∧
      Monotone (fun n : ℕ ↦ icoZeroTwoMap^[n] ⟨0, by norm_num⟩) ∧
      IsOrbitallyOrderContinuousAt icoZeroTwoMap ⟨0, by norm_num⟩ ∧
      IsLUB (Set.range fun n : ℕ ↦ icoZeroTwoMap^[n] ⟨0, by norm_num⟩) ⟨1, by norm_num⟩ ∧
      ∀ y : Set.Ico (0 : ℝ) 2,
        (⟨0, by norm_num⟩ : Set.Ico (0 : ℝ) 2) ≤ y →
        icoZeroTwoMap y ≤ y →
        (⟨1, by norm_num⟩ : Set.Ico (0 : ℝ) 2) ≤ y := by
  have hfix : (⟨1, by norm_num⟩ : Set.Ico (0 : ℝ) 2) ∈ Function.fixedPoints icoZeroTwoMap := by
    change icoZeroTwoMap ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩
    ext
    change ((1 : ℝ) + 1) / 2 = 1
    norm_num
  refine ⟨hfix, ?_, ?_, isLUB_shift_iterate_icoZeroTwoMap_zero 0, ?_⟩
  · refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [← Subtype.coe_le_coe, coe_iterate_icoZeroTwoMap_zero, coe_iterate_icoZeroTwoMap_zero]
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    have hdiv : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ n :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith
  · intro u hu
    have hu_eq : u = ⟨1, by norm_num⟩ := hu.unique (isLUB_shift_iterate_icoZeroTwoMap_zero 0)
    have hmap_eq : icoZeroTwoMap u = ⟨1, by norm_num⟩ := by
      rw [hu_eq]
      exact hfix
    rw [hmap_eq]
    exact isLUB_shift_iterate_icoZeroTwoMap_zero 1
  · intro y _ hy
    rw [← Subtype.coe_le_coe] at hy ⊢
    change ((y : ℝ) + 1) / 2 ≤ (y : ℝ) at hy
    change (1 : ℝ) ≤ (y : ℝ)
    linarith

/-! ### Orbital Kleene Characterization and Corollaries -/

private theorem mem_fixedPoints_of_le_map_of_isLUB_iterate {X : Type*} [PartialOrder X]
    {f : X → X} {z₀ xStar : X} (hz₀ : z₀ ≤ f z₀)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] z₀) xStar)
    (horb : IsOrbitallyOrderContinuousAt f z₀) :
    xStar ∈ Function.fixedPoints f := by
  have hlub_succ : IsLUB (Set.range fun n : ℕ ↦ f^[n + 1] z₀) (f xStar) := horb xStar hlub
  refine le_antisymm (hlub_succ.2 ?_) (hlub.2 ?_)
  · rintro _ ⟨n, rfl⟩
    exact hlub.1 ⟨n + 1, rfl⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hz₀.trans (hlub_succ.1 ⟨0, rfl⟩)
    | succ k => exact hlub_succ.1 ⟨k, rfl⟩

/-- Equivalence between `xStar ∈ Function.fixedPoints f` and existence of an orbitally
continuous monotone orbit with supremum `xStar`. -/
theorem orbKleene_one_iff_two {X : Type*} [PartialOrder X] (f : X → X) (xStar : X) :
    xStar ∈ Function.fixedPoints f ↔
      ∃ x₀ : X,
        Monotone (fun n : ℕ ↦ f^[n] x₀) ∧
          IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧
          xStar ∈ Set.Ici x₀ ∧
          IsOrbitallyOrderContinuousAt f x₀ := by
  constructor
  · intro hx
    have hfix : ∀ n : ℕ, f^[n] xStar = xStar := fun n ↦ Function.iterate_fixed hx n
    have hrange0 : (Set.range fun n : ℕ ↦ f^[n] xStar) = {xStar} := by
      simp [hfix]
    have hrange1 : (Set.range fun n : ℕ ↦ f^[n + 1] xStar) = {xStar} := by
      simp [hfix]
    refine ⟨xStar, ?_, ?_, le_rfl, ?_⟩
    · intro _ _ _
      simp [hfix]
    · rw [hrange0]
      exact isLUB_singleton
    · intro u hu
      rw [hrange0] at hu
      have hu_eq : u = xStar := hu.unique isLUB_singleton
      rw [hu_eq, hx, hrange1]
      exact isLUB_singleton
  · rintro ⟨x₀, hmono, hlub, _, horb⟩
    exact mem_fixedPoints_of_le_map_of_isLUB_iterate (hmono (Nat.zero_le 1)) hlub horb

/-- Equivalence between `xStar ∈ Function.fixedPoints f` and existence of a pre-fixed point
whose orbit is orbitally continuous with supremum `xStar`. -/
theorem orbKleene_one_iff_three {X : Type*} [PartialOrder X] (f : X → X) (xStar : X) :
    xStar ∈ Function.fixedPoints f ↔
      ∃ z₀ : X,
        z₀ ≤ f z₀ ∧
          IsLUB (Set.range fun n : ℕ ↦ f^[n] z₀) xStar ∧
          xStar ∈ Set.Ici z₀ ∧
          IsOrbitallyOrderContinuousAt f z₀ := by
  constructor
  · intro hx
    obtain ⟨z₀, hmono, hlub, hici, horb⟩ := (orbKleene_one_iff_two f xStar).mp hx
    exact ⟨z₀, hmono (Nat.zero_le 1), hlub, hici, horb⟩
  · rintro ⟨z₀, hz₀, hlub, _, horb⟩
    exact mem_fixedPoints_of_le_map_of_isLUB_iterate hz₀ hlub horb

/-- Orbital characterization of fixed points in an arbitrary partial order (three-way TFAE). -/
theorem orbKleene_tfae {X : Type*} [PartialOrder X] (f : X → X) (xStar : X) :
    List.TFAE
      [ xStar ∈ Function.fixedPoints f,
        ∃ x₀ : X,
          Monotone (fun n : ℕ ↦ f^[n] x₀) ∧
            IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧
            xStar ∈ Set.Ici x₀ ∧
            IsOrbitallyOrderContinuousAt f x₀,
        ∃ z₀ : X,
          z₀ ≤ f z₀ ∧
            IsLUB (Set.range fun n : ℕ ↦ f^[n] z₀) xStar ∧
            xStar ∈ Set.Ici z₀ ∧
            IsOrbitallyOrderContinuousAt f z₀ ] := by
  refine List.tfae_of_forall (b := xStar ∈ Function.fixedPoints f) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (orbKleene_one_iff_two f xStar).symm
  · exact (orbKleene_one_iff_three f xStar).symm

/-- Non-uniqueness example: the identity map on `unitInterval` is orbitally order continuous at
every point. -/
theorem nufp_id_orbitallyContinuous :
    ∀ x₀ : unitInterval,
      IsOrbitallyOrderContinuousAt (id : unitInterval → unitInterval) x₀ := by
  intro x₀ u hu
  have hrange0 : (Set.range fun n : ℕ ↦ (id : unitInterval → unitInterval)^[n] x₀) = {x₀} := by
    simp
  have hrange1 :
      (Set.range fun n : ℕ ↦ (id : unitInterval → unitInterval)^[n + 1] x₀) = {x₀} := by
    simp
  rw [hrange0] at hu
  have hu_eq : u = x₀ := hu.unique isLUB_singleton
  rw [hu_eq, id_eq, hrange1]
  exact isLUB_singleton

/-- The fixed-point set of the identity map on `unitInterval` is all of `unitInterval`. -/
theorem nufp_id_fixedPoints :
    Function.fixedPoints (id : unitInterval → unitInterval) = Set.univ :=
  Function.fixedPoints_id

/-- Sequentially order-continuous fixed-point theorem without chain completeness: if `f : X → X`
is sequentially order continuous, `x₀ ≤ f x₀`, and `xStar` is the supremum of `{f^[n] x₀ | n : ℕ}`,
then `xStar` is a fixed point above `x₀`, lies below every pre-fixed point above `x₀`, and is
the least fixed point in `Set.Ici x₀`. -/
theorem orbKleenecor {X : Type*} [PartialOrder X] {f : X → X}
    (hf : Order.IsSeqOrderContinuous f) {x₀ xStar : X} (hx₀ : x₀ ≤ f x₀)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar) :
    xStar ∈ Function.fixedPoints f ∧
      xStar ∈ Set.Ici x₀ ∧
      (∀ y₀ : X, x₀ ≤ y₀ → f y₀ ≤ y₀ → xStar ∈ Set.Iic y₀) ∧
      IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  have horb : IsOrbitallyOrderContinuousAt f x₀ :=
    seqOrderContinuous_isOrbitallyOrderContinuousAt hf hx₀
  have hfix : xStar ∈ Function.fixedPoints f :=
    (orbKleene_one_iff_three f xStar).mpr ⟨x₀, hx₀, hlub, hlub.1 ⟨0, rfl⟩, horb⟩
  refine ⟨hfix, hlub.1 ⟨0, rfl⟩, ?_, ?_⟩
  · exact fun y₀ hxy hy ↦ Order.le_prefixed_of_monotone_of_isLUB_iterate hf.monotone hlub hxy hy
  · exact Order.isLeast_fixedPoints_Ici_of_monotone_of_isLUB_iterate hf.monotone hfix hlub

/-- Orbital fixed-point existence equivalence on a sequentially chain-complete partial order. -/
theorem orbdcop_iff {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X] (f : X → X) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X, Monotone (fun n : ℕ ↦ f^[n] x₀) ∧ IsOrbitallyOrderContinuousAt f x₀ := by
  constructor
  · rintro ⟨xStar, hxStar⟩
    obtain ⟨x₀, hmono, _, _, horb⟩ := (orbKleene_one_iff_two f xStar).mp hxStar
    exact ⟨x₀, hmono, horb⟩
  · rintro ⟨x₀, hmono, horb⟩
    obtain ⟨xStar, hlub⟩ := Order.IsSeqChainComplete.exists_isLUB hmono
    exact ⟨xStar, (orbKleene_one_iff_two f xStar).mpr ⟨x₀, hmono, hlub, hlub.1 ⟨0, rfl⟩, horb⟩⟩

/-- Witness part of `orbdcop`: on a sequentially chain-complete partial order, any monotone
orbitally order-continuous orbit admits a fixed-point supremum above `x₀`. -/
theorem orbdcop_witness {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X]
    {f : X → X} {x₀ : X} (hmono : Monotone fun n : ℕ ↦ f^[n] x₀)
    (horb : IsOrbitallyOrderContinuousAt f x₀) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧ xStar ∈ Set.Ici x₀ := by
  obtain ⟨xStar, hlub⟩ := Order.IsSeqChainComplete.exists_isLUB hmono
  have hxStar : xStar ∈ Function.fixedPoints f :=
    (orbKleene_one_iff_two f xStar).mpr ⟨x₀, hmono, hlub, hlub.1 ⟨0, rfl⟩, horb⟩
  exact ⟨xStar, hxStar, hlub, hlub.1 ⟨0, rfl⟩⟩

/-- Sequentially order-continuous fixed-point existence on a sequentially chain-complete partial
order: starting from `x₀ ≤ f x₀`, there exists a fixed point below every pre-fixed point above
`x₀` that is the least fixed point in `Set.Ici x₀`. -/
theorem orbdcop2 {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X] {f : X → X}
    (hf : Order.IsSeqOrderContinuous f) {x₀ : X} (hx₀ : x₀ ≤ f x₀) :
    ∃ xStar ∈ Function.fixedPoints f,
      (∀ y₀ : X, x₀ ≤ y₀ → f y₀ ≤ y₀ → xStar ∈ Set.Iic y₀) ∧
      IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  have hmono : Monotone fun n : ℕ ↦ f^[n] x₀ :=
    hf.monotone.monotone_iterate_of_le_map hx₀
  obtain ⟨xStar, _, hlub, _⟩ :=
    orbdcop_witness hmono (seqOrderContinuous_isOrbitallyOrderContinuousAt hf hx₀)
  obtain ⟨hxStar, _, hle, hleast⟩ := orbKleenecor hf hx₀ hlub
  exact ⟨xStar, hxStar, hle, hleast⟩

/-- Monotone orbital characterization of individual fixed points without chain completeness. -/
theorem orbmonot_iff {X : Type*} [PartialOrder X] {f : X → X} (hf : Monotone f)
    (xStar : X) :
    xStar ∈ Function.fixedPoints f ↔
      ∃ x₀ : X,
        x₀ ≤ f x₀ ∧
          IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧
          xStar ∈ Set.Ici x₀ ∧
          IsOrbitallyOrderContinuousAt f x₀ := by
  constructor
  · intro hx
    obtain ⟨x₀, hmono, hlub, hici, horb⟩ := (orbKleene_one_iff_two f xStar).mp hx
    exact ⟨x₀, hmono (Nat.zero_le 1), hlub, hici, horb⟩
  · rintro ⟨x₀, hx₀, hlub, _, horb⟩
    exact (orbKleene_one_iff_two f xStar).mpr
      ⟨x₀, hf.monotone_iterate_of_le_map hx₀, hlub, hlub.1 ⟨0, rfl⟩, horb⟩

/-- Pre-fixed induction and least fixed-point property for monotone maps with an orbitally order
continuous orbit having supremum `xStar`. -/
theorem orbmonot_least {X : Type*} [PartialOrder X] {f : X → X} (hf : Monotone f)
    {x₀ xStar : X} (hx₀ : x₀ ≤ f x₀)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar)
    (horb : IsOrbitallyOrderContinuousAt f x₀) :
    (∀ y₀ : X, y₀ ∈ Set.Ici x₀ → f y₀ ≤ y₀ → xStar ∈ Set.Iic y₀) ∧
      IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  have hfix : xStar ∈ Function.fixedPoints f :=
    (orbmonot_iff hf xStar).mpr ⟨x₀, hx₀, hlub, hlub.1 ⟨0, rfl⟩, horb⟩
  refine ⟨?_, Order.isLeast_fixedPoints_Ici_of_monotone_of_isLUB_iterate hf hfix hlub⟩
  exact fun y₀ hy₀ hfy ↦ Order.le_prefixed_of_monotone_of_isLUB_iterate hf hlub hy₀ hfy

/-- Counterexample showing monotonicity cannot be omitted from the pre-fixed bound in
`orbmonot_least`: on `Nm2Carrier`, `nm2Zero` is fixed by `nm2Map`, every `x₀ ∈ (0, 1]` satisfies
`x₀ ≤ nm2Map x₀`, orbit supremum `nm2Zero`, orbital continuity, and `x₀ ≤ nm2Two`, while
`nm2Map nm2Two ≤ nm2Two` yet `nm2Zero ≰ nm2Two`. -/
theorem ex_nm_counterexample :
    nm2Zero ∈ Function.fixedPoints nm2Map ∧
      nm2Map nm2Two ≤ nm2Two ∧
      ¬ (nm2Zero ≤ nm2Two) ∧
      ∀ x₀ : Nm2Carrier, (x₀ : ℝ) ∈ Set.Ioc (0 : ℝ) 1 →
        x₀ ≤ nm2Map x₀ ∧
          IsLUB (Set.range fun n : ℕ ↦ nm2Map^[n] x₀) nm2Zero ∧
          IsOrbitallyOrderContinuousAt nm2Map x₀ ∧
          x₀ ≤ nm2Two := by
  refine ⟨nm2Map_of_le_one (by change (0 : ℝ) ≤ 1; norm_num), ?_, ?_, ?_⟩
  · rw [nm2Map_two]
  · intro h02
    rw [Nm2Carrier.le_iff] at h02
    rcases h02 with ⟨_, h2, _⟩ | ⟨h0, _⟩
    · change (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 at h2
      linarith [h2.2]
    · change (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∪ {2} at h0
      rcases h0 with h0 | h0
      · linarith [h0.1]
      · change (0 : ℝ) = 2 at h0
        norm_num at h0
  · intro x₀ hx₀
    refine ⟨?_, nm2Map_isLUB_of_le_one hx₀.2, nm2Map_orbitallyContinuous x₀, ?_⟩
    · rw [nm2Map_of_le_one hx₀.2, Nm2Carrier.le_iff]
      exact Or.inl ⟨⟨hx₀.1.le, hx₀.2⟩, ⟨le_rfl, zero_le_one⟩, hx₀.1.le⟩
    · rw [Nm2Carrier.le_iff]
      exact Or.inr ⟨Or.inl hx₀, rfl⟩

/-- Monotone orbital fixed-point existence equivalence on a sequentially chain-complete partial
order. -/
theorem monotdcpo_iff {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X]
    {f : X → X} (hf : Monotone f) :
    (Function.fixedPoints f).Nonempty ↔
      ∃ x₀ : X, x₀ ≤ f x₀ ∧ IsOrbitallyOrderContinuousAt f x₀ := by
  constructor
  · rintro ⟨xStar, hxStar⟩
    obtain ⟨x₀, hx₀, _, _, horb⟩ := (orbmonot_iff hf xStar).mp hxStar
    exact ⟨x₀, hx₀, horb⟩
  · rintro ⟨x₀, hx₀, horb⟩
    exact (orbdcop_iff f).mpr ⟨x₀, hf.monotone_iterate_of_le_map hx₀, horb⟩

/-- Monotone orbital Kleene fixed-point theorem on a sequentially chain-complete partial order:
starting from `x₀ ≤ f x₀` where `f` is monotone and orbitally order continuous at `x₀`, the orbit
supremum `xStar` is a fixed point above `x₀`, lies below every pre-fixed point above `x₀`, and
is the least fixed point in `Set.Ici x₀`. -/
theorem monotdcpo_witness {X : Type*} [PartialOrder X] [Order.IsSeqChainComplete X]
    {f : X → X} (hf : Monotone f) {x₀ : X} (hx₀ : x₀ ≤ f x₀)
    (horb : IsOrbitallyOrderContinuousAt f x₀) :
    ∃ xStar ∈ Function.fixedPoints f,
      IsLUB (Set.range fun n : ℕ ↦ f^[n] x₀) xStar ∧
      xStar ∈ Set.Ici x₀ ∧
      (∀ y₀ : X, x₀ ≤ y₀ → f y₀ ≤ y₀ → xStar ∈ Set.Iic y₀) ∧
      IsLeast (Function.fixedPoints f ∩ Set.Ici x₀) xStar := by
  obtain ⟨xStar, hlub⟩ := Order.IsSeqChainComplete.exists_isLUB (hf.monotone_iterate_of_le_map hx₀)
  have hxStar : xStar ∈ Function.fixedPoints f :=
    (orbmonot_iff hf xStar).mpr ⟨x₀, hx₀, hlub, hlub.1 ⟨0, rfl⟩, horb⟩
  obtain ⟨hpref, hleast⟩ := orbmonot_least hf hx₀ hlub horb
  exact ⟨xStar, hxStar, hlub, hlub.1 ⟨0, rfl⟩, hpref, hleast⟩

end Papers.arxiv_2401_13400
