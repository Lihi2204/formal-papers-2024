module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitNormalize
public import «Papers».lipics_mfcs_2024_10.CircuitSoundness

import «Papers».lipics_mfcs_2024_10.CircuitSimulation
import Mathlib.Tactic.FinCases

/-!
# Headline Theorems, Separations, and Formalization Witnesses

Exports all main characterization theorems of the paper unconditionally under standard Lean axioms:
- **Theorem 8**: `inA0_iff_inFAC0` (`A₀ = FAC⁰`)
- **Theorem 18**: `inACDL_iff_inFAC0` (`ACDL = FAC⁰`)
- **Corollary 19**: `inACDL1_iff_inFAC0` (`ACDL₁ = FAC⁰`)
- **Theorem 22**: `inTCDL_iff_inFTC0` (`TCDL = FTC⁰`)
- **Corollary 26**: `inTCDLStar_iff_inFTC0`, `inTCDL1Star_iff_inFTC0`, `inTC0_iff_inFTC0`
- **Barrington–Immerman–Straubing equivalence**: `inFAC0_iff_inFOUniformFAC0`,
  `inFTC0_iff_inFOUniformFTC0`
- **Propositions 28 & 31, Remarks 27 & 30**: `inACDLWith_normal_iff_inNonUniformFAC0`,
  `inTCDLWith_normal_iff_inNonUniformFTC0` (strict normal-form `{C, L₀ⁱⁿ, L₀¬}`), and
  `inACDLWith_iff_inNonUniformFAC0`, `inTCDLWith_iff_inNonUniformFTC0`
- **Unconditional separations** (`FAC⁰ ⊊ FTC⁰`, `ACDL ⊊ TCDL*`, `A₀ ⊊ TC⁰`,
  `bcount ∉ ACDL`, `mul ∉ ACDL`) via `Cslib.Circuits.Boolean.parity_notMem_AC0`
- **Joint non-vacuity and source-note witnesses**: `witness_main_characterizations_nonvacuous`,
  `witness_note_brn_crn_zero`, `witness_note_ode3_exponent`, `witness_note_ode2_zero_k`,
  `witness_note_bcount_example24`, `witness_note_sec341_layer0_not`,
  `witness_note_sec342_majority_strict`, and `witness_note_lemma29_empty_domain`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

/-! ### Part 1: Uniform `FAC⁰` Characterizations (Theorems 8 & 18, Corollary 19) -/

/-- **Theorem 18**: The discrete-ODE algebra `ACDL` characterizes Dlogtime-uniform `FAC⁰`. -/
theorem inACDL_iff_inFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InACDL f ↔ InFAC0 f :=
  ⟨inFAC0_of_inACDL, inACDL_of_inFAC0⟩

/-- **Theorem 8** (Clote 1990): Clote's algebra `A₀` characterizes Dlogtime-uniform `FAC⁰`. -/
theorem inA0_iff_inFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InA0 f ↔ InFAC0 f :=
  (inA0_iff_inACDL f).trans (inACDL_iff_inFAC0 f)

/-- **Corollary 19**: The algebra `ACDL₁` (with `#` and `ℓ-ODE₁`) characterizes Dlogtime-uniform
`FAC⁰`. -/
theorem inACDL1_iff_inFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InACDL1 f ↔ InFAC0 f :=
  (inACDL_iff_inACDL1 f).symm.trans (inACDL_iff_inFAC0 f)

/-! ### Part 2: Uniform `FTC⁰` Characterizations (Theorem 22, Corollary 26) -/

/-- **Corollary 26 (`TCDL*`)**: `TCDL*` characterizes Dlogtime-uniform `FTC⁰`. -/
theorem inTCDLStar_iff_inFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDLStar f ↔ InFTC0 f :=
  ⟨inFTC0_of_inTCDLStar, inTCDLStar_of_inFTC0⟩

/-- **Theorem 22**: `TCDL` (with `×` and `ℓ-ODE₂`) characterizes Dlogtime-uniform `FTC⁰`. -/
theorem inTCDL_iff_inFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDL f ↔ InFTC0 f :=
  (inTCDL_iff_inTCDLStar f).trans (inTCDLStar_iff_inFTC0 f)

/-- **Clote-Takeuti / Corollary 26 (`TC⁰`)**: Clote's algebra `TC⁰` characterizes Dlogtime-uniform
`FTC⁰`. -/
theorem inTC0_iff_inFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTC0 f ↔ InFTC0 f :=
  (inTC0_iff_inTCDLStar f).trans (inTCDLStar_iff_inFTC0 f)

/-- **Corollary 26 (`TCDL₁*`)**: `TCDL₁*` (with `#` and `ℓ-ODE₁*`) characterizes Dlogtime-uniform
`FTC⁰`. -/
theorem inTCDL1Star_iff_inFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : InTCDL1Star f ↔ InFTC0 f :=
  (inTCDLStar_iff_inTCDL1Star f).symm.trans (inTCDLStar_iff_inFTC0 f)

/-! ### Part 3: Non-Uniform Characterizations (Propositions 28 & 31, Remarks 27 & 30) -/

/-- **Propositions 28 & Remarks 27, 30**: A function `f` belongs to non-uniform `FAC⁰` iff it
belongs to `ACDL_C` for some pure-AC layered circuit family `C`. -/
theorem inACDLWith_iff_inNonUniformFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    (∃ F : LayeredCircuitFam p, F.IsPureAC ∧ InACDLWith (circOfFamily F) f) ↔
      InNonUniformFAC0 f := by
  constructor
  · rintro ⟨F, _, hf⟩
    exact inNonUniformFAC0_of_inACDLWith F hf
  · rintro ⟨F, hAC, hC⟩
    exact ⟨F, hAC, inACDLWith_of_computes hAC hC⟩

/-- **Proposition 28 & Remark 30 (Strict Normal Form `{C, L₀ⁱⁿ, L₀¬}`)**: A function `f` belongs
to non-uniform `FAC⁰` iff it belongs to `ACDL_F` over `{C, L₀ⁱⁿ, L₀¬}` for some strict normal-form
pure-AC layered circuit family `F`. -/
theorem inACDLWith_normal_iff_inNonUniformFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    (∃ F : LayeredCircuitFam p,
        F.IsStrictACNormalForm ∧ InACDLWith (circNormalOfFamily F) f) ↔
      InNonUniformFAC0 f := by
  constructor
  · rintro ⟨F, _, hf⟩
    exact inNonUniformFAC0_of_inACDLWith F
      (inODEAlg_elim_extra
        (fun hg ↦ .extraFn (memCircOfFamily_of_memCircNormalOfFamily hg)) hf)
  · intro hf
    obtain ⟨F, hN, _, hcomp⟩ := inACDLWith_normal_of_inNonUniformFAC0 hf
    exact ⟨F, hN, hcomp⟩

/-- **Proposition 31 & Remark 30**: A function `f` belongs to non-uniform `FTC⁰` iff it belongs
to `TCDL_C` for some layered circuit family `C`. -/
theorem inTCDLWith_iff_inNonUniformFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    (∃ F : LayeredCircuitFam p, InTCDLWith (circOfFamily F) f) ↔ InNonUniformFTC0 f := by
  constructor
  · rintro ⟨F, hf⟩
    exact inNonUniformFTC0_of_inTCDLWith F hf
  · rintro ⟨F, hC⟩
    exact ⟨F, inTCDLWith_of_computes hC⟩

/-- **Proposition 31 & Remark 30 (Strict Normal Form `{C, L₀ⁱⁿ, L₀¬}`)**: A function `f` belongs
to non-uniform `FTC⁰` iff it belongs to `TCDL_F` over `{C, L₀ⁱⁿ, L₀¬}` for some strict normal-form
`FTC⁰` layered circuit family `F`. -/
theorem inTCDLWith_normal_iff_inNonUniformFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    (∃ F : LayeredCircuitFam p,
        F.IsStrictTCNormalForm ∧ InTCDLWith (circNormalOfFamily F) f) ↔
      InNonUniformFTC0 f := by
  constructor
  · rintro ⟨F, _, hf⟩
    exact inNonUniformFTC0_of_inTCDLWith F
      (inODEAlg_elim_extra
        (fun hg ↦ .extraFn (memCircOfFamily_of_memCircNormalOfFamily hg)) hf)
  · intro hf
    obtain ⟨F, hN, _, hcomp⟩ := inTCDLWith_normal_of_inNonUniformFTC0 hf
    exact ⟨F, hN, hcomp⟩

/-! ### Part 4: Unconditional Circuit & Algebra Separations -/

/-- Binary population count `bcount` is not in `ACDL` (unconditional via Furst-Saxe-Sipser /
Håstad `parity ∉ AC⁰`). -/
theorem bcount_not_inACDL : ¬ InACDL (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  fun h ↦ bcount_not_inFAC0 (inFAC0_of_inACDL h)

/-- Binary population count `bcount` is not in `A₀`. -/
theorem bcount_not_inA0 : ¬ InA0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  fun h ↦ bcount_not_inACDL ((inA0_iff_inACDL _).mp h)

/-- Binary population count `bcount` is not in `ACDL₁`. -/
theorem bcount_not_inACDL1 : ¬ InACDL1 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  fun h ↦ bcount_not_inACDL ((inACDL_iff_inACDL1 _).mpr h)

/-- Natural-number multiplication is not in `ACDL` (hence not in `FAC⁰`): if `×` belonged to
`ACDL`, then every function in `TCDL = ACDL + {×}` (including `bcount`) would lie in `ACDL`. -/
theorem mul_not_inACDL : ¬ InACDL (fun v : Fin 2 → ℕ ↦ v 0 * v 1) := by
  intro hmul
  have hTCDL_sub : ∀ {q : ℕ} {f : (Fin q → ℕ) → ℕ}, InTCDL f → InACDL f := by
    intro q f hf
    induction hf with
    | constZero r => exact .constZero r
    | constOne r => exact .constOne r
    | proj r i => exact .proj r i
    | binLen => exact .binLen
    | add => exact .add
    | sub => exact .sub
    | div2 => exact .div2
    | sg => exact .sg
    | mul _ => exact hmul
    | smash hs => rcases hs with h | h <;> cases h
    | extraFn hf => cases hf
    | comp _ _ ihf ihg => exact .comp ihf ihg
    | ode1 hm => cases hm
    | ode2 _ _ _ _ hh hk ihg ihk ihh => exact .ode2 rfl ihg ihk ihh hh hk
    | ode2Star hm => cases hm
    | ode1Star hm => cases hm
    | ode3 _ ihg => exact .ode3 ihg
  have hb_tcdl : InTCDL (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
    (inTCDL_iff_inFTC0 _).mpr inFTC0_bcount
  exact bcount_not_inACDL (hTCDL_sub hb_tcdl)

/-- Natural-number multiplication is not in uniform `FAC⁰`. -/
theorem mul_not_inFAC0 : ¬ InFAC0 (fun v : Fin 2 → ℕ ↦ v 0 * v 1) :=
  fun h ↦ mul_not_inACDL ((inACDL_iff_inFAC0 _).mpr h)

/-- Strict inclusion `FAC⁰ ⊊ FTC⁰` on unary functions. -/
theorem inFAC0_ssubset_inFTC0 :
    {f : (Fin 1 → ℕ) → ℕ | InFAC0 f} ⊂ {f : (Fin 1 → ℕ) → ℕ | InFTC0 f} :=
  ⟨fun _ hf ↦ inFTC0_of_inFAC0 hf, fun hsub ↦ bcount_not_inFAC0 (hsub inFTC0_bcount)⟩

/-- Strict inclusion `ACDL ⊊ TCDL*` on unary functions. -/
theorem inACDL_ssubset_inTCDLStar :
    {f : (Fin 1 → ℕ) → ℕ | InACDL f} ⊂ {f : (Fin 1 → ℕ) → ℕ | InTCDLStar f} :=
  ⟨fun _ hf ↦ (inTCDLStar_iff_inFTC0 _).mpr (inFTC0_of_inFAC0 (inFAC0_of_inACDL hf)),
   fun hsub ↦ bcount_not_inACDL (hsub ((inTCDLStar_iff_inFTC0 _).mpr inFTC0_bcount))⟩

/-- Strict inclusion `A₀ ⊊ TC⁰` on unary functions. -/
theorem inA0_ssubset_inTC0 :
    {f : (Fin 1 → ℕ) → ℕ | InA0 f} ⊂ {f : (Fin 1 → ℕ) → ℕ | InTC0 f} :=
  ⟨fun _ hf ↦ inTC0_of_inA0 hf,
   fun hsub ↦ bcount_not_inA0 (hsub ((inTC0_iff_inFTC0 _).mpr inFTC0_bcount))⟩

/-! ### Part 5: Joint Non-Vacuity & Source-Paper Note Witnesses -/

/-- Joint non-vacuity witness: all characterized function classes are inhabited by genuine
intended-domain arithmetic functions (`add` in `FAC⁰ = ACDL = A₀ = ACDL₁`; `bcount` and `mul`
in `FTC⁰ = TCDL* = TCDL = TC⁰ = TCDL₁*` outside `FAC⁰`). -/
theorem witness_main_characterizations_nonvacuous :
    (InFAC0 (fun v : Fin 2 → ℕ ↦ v 0 + v 1) ∧
      InACDL (fun v : Fin 2 → ℕ ↦ v 0 + v 1) ∧
      InA0 (fun v : Fin 2 → ℕ ↦ v 0 + v 1) ∧
      InACDL1 (fun v : Fin 2 → ℕ ↦ v 0 + v 1)) ∧
    (InFTC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) ∧
      InTCDLStar (fun v : Fin 1 → ℕ ↦ bcount (v 0)) ∧
      InTCDL (fun v : Fin 1 → ℕ ↦ bcount (v 0)) ∧
      InTC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) ∧
      InTCDL1Star (fun v : Fin 1 → ℕ ↦ bcount (v 0)) ∧
      ¬ InFAC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0))) ∧
    (InFTC0 (fun v : Fin 2 → ℕ ↦ v 0 * v 1) ∧
      ¬ InFAC0 (fun v : Fin 2 → ℕ ↦ v 0 * v 1)) := by
  have hadd_acdl : InACDL (fun v : Fin 2 → ℕ ↦ v 0 + v 1) := .add
  have hmul_tcdl : InTCDL (fun v : Fin 2 → ℕ ↦ v 0 * v 1) := .mul rfl
  refine ⟨⟨(inACDL_iff_inFAC0 _).mp hadd_acdl, hadd_acdl,
      (inA0_iff_inACDL _).mpr hadd_acdl, (inACDL_iff_inACDL1 _).mp hadd_acdl⟩,
    ⟨inFTC0_bcount, (inTCDLStar_iff_inFTC0 _).mpr inFTC0_bcount,
      (inTCDL_iff_inFTC0 _).mpr inFTC0_bcount, (inTC0_iff_inFTC0 _).mpr inFTC0_bcount,
      (inTCDL1Star_iff_inFTC0 _).mpr inFTC0_bcount, bcount_not_inFAC0⟩,
    ⟨(inTCDL_iff_inFTC0 _).mp hmul_tcdl, mul_not_inFAC0⟩⟩

/-- Witness for Formalization Note 1 (BRN / CRN base case at `x = 0`):
`s0 0 = 0`, so `x = 0` is a fixed point of `s0`; recursion on `binLen x` (strictly decreasing on
`x / 2` for `x > 0`) avoids circularity at `0`. -/
theorem witness_note_brn_crn_zero : s0 0 = 0 ∧ s1 0 = 1 ∧ binLen 0 = 0 ∧ binLen (s1 0) = 1 := by
  decide

/-- Witness for Formalization Note 2 (`ℓ-ODE₃` right-shift exponent):
at `x = 1`, `g(y) = 2`, the length-indexed right-shift ODE yields `2 / 2 ^ (binLen 1) = 1`
(shifting by `ℓ(x) = 1` bit, rather than `ℓ(x) - 1 = 0` bits which would yield `2`). -/
theorem witness_note_ode3_exponent :
    lengthODE3 (fun _ : Fin 0 → ℕ ↦ 2) ![1] = 1 ∧ 2 / 2 ^ (binLen 1) = 1 ∧
      2 / 2 ^ (binLen 1 - 1) = 2 := by
  have h1 : lengthODE3 (fun _ : Fin 0 → ℕ ↦ 2) ![1] = 2 / 2 ^ binLen 1 := by
    have heq : (![1] : Fin 1 → ℕ) = Fin.cons 1 finZeroElim := by
      funext i; fin_cases i; rfl
    rw [heq, lengthODE3_eq_div]
  rw [h1]; decide

/-- Witness for Formalization Note 3 (`ℓ-ODE₂*` with `k(y) = 0`):
when `k(y) = 0`, `2 ^ binLen (k y) = 2 ^ 0 = 1`, so `lengthODE2` sums `h(α(u), y)` over
`u < binLen x` instead of shifting bits. For `g = 0`, `k = 0`, `h = 1`, `x = 3` (`ℓ(3) = 2`),
this evaluates to `2`. -/
theorem witness_note_ode2_zero_k :
    lengthODE2 (fun _ : Fin 0 → ℕ ↦ 0) (fun _ : Fin 0 → ℕ ↦ 0) (fun _ : Fin 1 → ℕ ↦ 1) ![3] = 2 :=
  by
  have heq : (![3] : Fin 1 → ℕ) = Fin.cons 3 finZeroElim := by
    funext i; fin_cases i; rfl
  rw [heq, lengthODE2_zero_k]
  decide

/-- Witness for Formalization Note 4 (`bcount` via `ℓ-ODE₂*`, Example 24):
`bcount 5 = 2`, and `bcount` is obtained by passing the input `x` as a parameter `y` so the
step function `h(u, y) = bitOf y (binLen u)` reads bit `u` of `y` as `u` ranges over `α(0)..α(ℓ-1)`
(whereas `bitOf (alpha u) 0 = 1` for all `u ≥ 1`, so reading the recursion variable `α(u)` directly
would count `ℓ(x)` rather than `bcount x`). -/
theorem witness_note_bcount_example24 :
    bcount 5 = 2 ∧
      lengthODE2 (fun _ : Fin 1 → ℕ ↦ 0) (fun _ : Fin 1 → ℕ ↦ 0)
        (fun v : Fin 2 → ℕ ↦ bitOf (v 1) (binLen (v 0))) ![5, 5] = 2 ∧
      lengthODE2 (fun _ : Fin 1 → ℕ ↦ 0) (fun _ : Fin 1 → ℕ ↦ 0)
        (fun v : Fin 2 → ℕ ↦ bitOf (v 0) 0) ![5, 5] = 2 ∧
      binLen 5 = 3 := by
  have heq : (![5, 5] : Fin 2 → ℕ) = Fin.cons 5 ![5] := by
    funext i; fin_cases i <;> rfl
  rw [heq, lengthODE2_zero_k, lengthODE2_zero_k]
  decide

/-- Witness for Formalization Note 5 (Section 3.4.1 layer-0 negation and indexing):
a 0-layer circuit with a single `.not 0` gate directly negates bit `0` of the input (`1 ↦ 0`,
`0 ↦ 1`) at layer `0`, avoiding an extra negation layer or off-by-1 wire shift. -/
theorem witness_note_sec341_layer0_not :
    let C : LayeredCircuit 1 :=
      { depth := 0
        width := 1
        outWidth := 1
        hout_le := le_rfl
        gate0 _ := .not 0
        hgate0 _ := Or.inl ⟨0, Nat.zero_lt_one, Or.inr rfl⟩
        gateLayer e _ := Fin.elim0 e
        hgateLayer e _ := Fin.elim0 e
        edge e _ _ := Fin.elim0 e }
    C.evalNat (encodeArgs 1 ![0]) = 1 ∧ C.evalNat (encodeArgs 1 ![1]) = 0 := by
  decide

/-- Witness for Formalization Note 6 (Section 3.4.2 strict majority convention):
for a 3-wire `.maj` gate, `card < 2 * trueCard` holds for 2 true inputs (`3 < 4`) and fails for
1 true input (`¬ (3 < 2)`), matching the threshold semantics `2 * #true > #total`. -/
theorem witness_note_sec342_majority_strict :
    (3 < 2 * 2) ∧ ¬ (3 < 2 * 1) ∧ ¬ (4 < 2 * 2) ∧ (4 < 2 * 3) := by
  decide

/-- Witness for Formalization Note 7 (Lemma 29 empty-domain bounded minimum):
when `{i < B : h(i, x) < 0}` is empty, `boundedMin` returns `0` (so `boundedMin` is total on
all predicates). -/
theorem witness_note_lemma29_empty_domain :
    boundedMin (p := 0) (fun _ ↦ 4) (fun v ↦ v 0) (fun _ ↦ 0) .lt 0 finZeroElim = 0 := by
  simp [boundedMin, BoundedCmpOp.eval]

end Papers.lipics_mfcs_2024_10
