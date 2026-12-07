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

public import «Papers».lipics_mfcs_2024_10.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Function Algebras (`A₀`, `TC₀`, `ACDL`, `ACDL₁`, `TCDL`, `TCDL*`, `TCDL₁*`)

This module defines Clote's function algebras `A₀` and `TC₀` (Section 2.2) and the discrete
ODE-based function algebras `ACDL`, `ACDL₁`, `TCDL`, `TCDL*`, `TCDL₁*`, `ACDL_C`, and `TCDL_C`
(Sections 3.2, 3.3, 3.4), and proves the unconditional algebraic equivalences:
- `A₀ = ACDL = ACDL₁` (`inA0_iff_inACDL`, `inA0_iff_inACDL1`)
- `TC₀ = TCDL` (`inTC0_iff_inTCDL`)
together with closure of `InODEAlg` under `CRN`, `BIT`, `msp`, `bexp`, `if`, `<`, `≤`, `=`, and
the Bit-Assembly, carry-lookahead addition, and borrow-lookahead subtraction constructions in `A₀`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Clote's Function Algebras `A₀` and `TC₀` (Section 2.2) -/

/-- Clote's function algebras `A₀` (`withMul = false`) and `TC₀` (`withMul = true`):
`A₀ = [0, πᵢᵖ, s₀, s₁, ℓ, BIT, #; ∘, CRN]` and `TC₀ = [0, πᵢᵖ, s₀, s₁, ℓ, BIT, ×, #; ∘, CRN]`. -/
inductive InCloteAlg (withMul : Bool) : ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | constZero (p : ℕ) : InCloteAlg withMul (fun (_ : Fin p → ℕ) ↦ 0)
  | proj (p : ℕ) (i : Fin p) : InCloteAlg withMul (fun v : Fin p → ℕ ↦ v i)
  | s0 : InCloteAlg withMul (fun v : Fin 1 → ℕ ↦ s0 (v 0))
  | s1 : InCloteAlg withMul (fun v : Fin 1 → ℕ ↦ s1 (v 0))
  | binLen : InCloteAlg withMul (fun v : Fin 1 → ℕ ↦ binLen (v 0))
  | bitOf : InCloteAlg withMul (fun v : Fin 2 → ℕ ↦ bitOf (v 0) (v 1))
  | smash : InCloteAlg withMul (fun v : Fin 2 → ℕ ↦ smash (v 0) (v 1))
  | mul (hm : withMul = true) : InCloteAlg withMul (fun v : Fin 2 → ℕ ↦ v 0 * v 1)
  | comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ} :
      InCloteAlg withMul f → (∀ i, InCloteAlg withMul (gs i)) →
      InCloteAlg withMul (fun v ↦ f (fun i ↦ gs i v))
  | crn {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h0 h1 : (Fin (p + 1) → ℕ) → ℕ} :
      InCloteAlg withMul g → InCloteAlg withMul h0 → InCloteAlg withMul h1 →
      (∀ v, h0 v ≤ 1) → (∀ v, h1 v ≤ 1) →
      InCloteAlg withMul (crn g h0 h1)

/-- Clote's function algebra `A₀ = [0, πᵢᵖ, s₀, s₁, ℓ, BIT, #; ∘, CRN]`. -/
abbrev InA0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop := InCloteAlg false f

/-- Clote's threshold function algebra `TC₀ = [0, πᵢᵖ, s₀, s₁, ℓ, BIT, ×, #; ∘, CRN]`. -/
abbrev InTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop := InCloteAlg true f

theorem inTC0_of_inA0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InA0 f) : InTC0 f := by
  induction hf with
  | constZero p => exact .constZero p
  | proj p i => exact .proj p i
  | s0 => exact .s0
  | s1 => exact .s1
  | binLen => exact .binLen
  | bitOf => exact .bitOf
  | smash => exact .smash
  | mul hm => cases hm
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ hh0 hh1 ihg ih0 ih1 => exact .crn ihg ih0 ih1 hh0 hh1

/-! ### Discrete ODE Function Algebras (Sections 3.2, 3.3, 3.4) -/

/-- Parameter selecting the left-shift ODE schema and whether `#` is included as basic. -/
inductive ODEMode : Type
  | ode1     -- includes `#` and closes under `ℓ-ODE₁` (Corollary 19)
  | ode2     -- closes under `ℓ-ODE₂` (`ACDL`, `TCDL`, `ACDL_C`)
  | ode2Star -- closes under `ℓ-ODE₂*` (`TCDL*`, `TCDL_C`)
  | ode1Star -- includes `#` and closes under `ℓ-ODE₁*` (Corollary 26)
  deriving DecidableEq

/-- Unified inductive characterization of the paper's discrete length-ODE function algebras:
`ACDL`, `ACDL₁`, `TCDL`, `TCDL*`, `TCDL₁*`, `ACDL_C`, and `TCDL_C`. -/
inductive InODEAlg (hasMul : Bool) (mode : ODEMode)
    (extra : ∀ p, Set ((Fin p → ℕ) → ℕ)) :
    ∀ {p : ℕ}, ((Fin p → ℕ) → ℕ) → Prop
  | constZero (p : ℕ) : InODEAlg hasMul mode extra (fun (_ : Fin p → ℕ) ↦ 0)
  | constOne (p : ℕ) : InODEAlg hasMul mode extra (fun (_ : Fin p → ℕ) ↦ 1)
  | proj (p : ℕ) (i : Fin p) : InODEAlg hasMul mode extra (fun v : Fin p → ℕ ↦ v i)
  | binLen : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ binLen (v 0))
  | add : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ v 0 + v 1)
  | sub : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ v 0 - v 1)
  | div2 : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ div2 (v 0))
  | sg : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ sgNat (v 0))
  | mul (hm : hasMul = true) : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ v 0 * v 1)
  | smash (hs : mode = .ode1 ∨ mode = .ode1Star) :
      InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ smash (v 0) (v 1))
  | extraFn {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : f ∈ extra p) :
      InODEAlg hasMul mode extra f
  | comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ} :
      InODEAlg hasMul mode extra f → (∀ i, InODEAlg hasMul mode extra (gs i)) →
      InODEAlg hasMul mode extra (fun v ↦ f (fun i ↦ gs i v))
  | ode1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ} (hm : mode = .ode1) :
      InODEAlg hasMul mode extra g → InODEAlg hasMul mode extra h →
      (∀ v, h v ≤ 1) →
      InODEAlg hasMul mode extra (lengthODE1 g h)
  | ode2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ} (hm : mode = .ode2) :
      InODEAlg hasMul mode extra g → InODEAlg hasMul mode extra k → InODEAlg hasMul mode extra h →
      (∀ v, h v ≤ 1) → (∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) →
      InODEAlg hasMul mode extra (lengthODE2 g k h)
  | ode2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
      (hm : mode = .ode2Star) :
      InODEAlg hasMul mode extra g → InODEAlg hasMul mode extra k → InODEAlg hasMul mode extra h →
      (∀ v, h v ≤ 1) →
      InODEAlg hasMul mode extra (lengthODE2 g k h)
  | ode1Star {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h k : (Fin (p + 1) → ℕ) → ℕ}
      (hm : mode = .ode1Star) :
      InODEAlg hasMul mode extra g → InODEAlg hasMul mode extra h → InODEAlg hasMul mode extra k →
      (∀ v, h v ≤ 1) → (∀ v, k v ≤ 1) →
      InODEAlg hasMul mode extra (lengthODE1Star g h k)
  | ode3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} :
      InODEAlg hasMul mode extra g →
      InODEAlg hasMul mode extra (lengthODE3 g)

/-- The empty family of extra oracle functions. -/
@[expose] def emptyExtra : ∀ n : ℕ, Set ((Fin n → ℕ) → ℕ) := fun _ ↦ ∅

/-- `ACDL = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg; ∘, ℓ-ODE₂, ℓ-ODE₃]` (Section 3.2). -/
abbrev InACDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode2 emptyExtra f

/-- `ACDL₁ = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg, #; ∘, ℓ-ODE₁, ℓ-ODE₃]` (Corollary 19). -/
abbrev InACDL1 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode1 emptyExtra f

/-- `TCDL = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, ×, sg; ∘, ℓ-ODE₂, ℓ-ODE₃]` (Section 3.3). -/
abbrev InTCDL {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg true .ode2 emptyExtra f

/-- `TCDL* = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg; ∘, ℓ-ODE₂*, ℓ-ODE₃]` (Section 3.3). -/
abbrev InTCDLStar {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode2Star emptyExtra f

/-- `TCDL₁* = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg, #; ∘, ℓ-ODE₁*, ℓ-ODE₃]` (Corollary 26). -/
abbrev InTCDL1Star {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode1Star emptyExtra f

/-- `ACDL_C = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg, circ_C; ∘, ℓ-ODE₂, ℓ-ODE₃]` (Section 3.4.1). -/
abbrev InACDLWith (extra : ∀ p, Set ((Fin p → ℕ) → ℕ)) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode2 extra f

/-- `TCDL_C = [0, 1, πᵢᵖ, ℓ, +, -, ÷2, sg, circ_C; ∘, ℓ-ODE₂*, ℓ-ODE₃]` (Section 3.4.2). -/
abbrev InTCDLWith (extra : ∀ p, Set ((Fin p → ℕ) → ℕ)) {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  InODEAlg false .ode2Star extra f

/-! ### Elementary Combinators and Basic Monotonicity Between Algebras -/

theorem inODEAlg_of_un {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} {op : ℕ → ℕ}
    (hop : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ op (v 0)))
    {a : (Fin p → ℕ) → ℕ} (ha : InODEAlg hasMul mode extra a) :
    InODEAlg hasMul mode extra (fun v ↦ op (a v)) := by
  exact InODEAlg.comp (gs := fun _ ↦ a) hop (fun _ ↦ ha)

theorem inODEAlg_of_bin {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} {op : ℕ → ℕ → ℕ}
    (hop : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ op (v 0) (v 1)))
    {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ op (a v) (b v)) := by
  have hcomp := InODEAlg.comp (gs := Fin.cons a (Fin.cons b finZeroElim)) hop
    (fun i ↦ by fin_cases i <;> assumption)
  simpa only [Fin.cons_zero, Fin.cons_one] using hcomp

theorem inODEAlg_of_ter {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} {op : ℕ → ℕ → ℕ → ℕ}
    (hop : InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ op (v 0) (v 1) (v 2)))
    {a b c : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b)
    (hc : InODEAlg hasMul mode extra c) :
    InODEAlg hasMul mode extra (fun v ↦ op (a v) (b v) (c v)) := by
  let gs : Fin 3 → (Fin p → ℕ) → ℕ := Fin.cons a (Fin.cons b (Fin.cons c finZeroElim))
  have hcomp := InODEAlg.comp (gs := gs) hop (fun i ↦ by fin_cases i <;> assumption)
  have heq : (fun v ↦ op (gs 0 v) (gs 1 v) (gs 2 v)) = fun v ↦ op (a v) (b v) (c v) := rfl
  rwa [heq] at hcomp

theorem inCloteAlg_of_un {m : Bool} {p : ℕ} {op : ℕ → ℕ}
    (hop : InCloteAlg m (fun v : Fin 1 → ℕ ↦ op (v 0)))
    {a : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) :
    InCloteAlg m (fun v ↦ op (a v)) := by
  exact InCloteAlg.comp (gs := fun _ ↦ a) hop (fun _ ↦ ha)

theorem inCloteAlg_of_bin {m : Bool} {p : ℕ} {op : ℕ → ℕ → ℕ}
    (hop : InCloteAlg m (fun v : Fin 2 → ℕ ↦ op (v 0) (v 1)))
    {a b : (Fin p → ℕ) → ℕ} (ha : InCloteAlg m a) (hb : InCloteAlg m b) :
    InCloteAlg m (fun v ↦ op (a v) (b v)) := by
  have hcomp := InCloteAlg.comp (gs := Fin.cons a (Fin.cons b finZeroElim)) hop
    (fun i ↦ by fin_cases i <;> assumption)
  simpa only [Fin.cons_zero, Fin.cons_one] using hcomp

theorem inCloteAlg_of_ter {m : Bool} {p : ℕ} {op : ℕ → ℕ → ℕ → ℕ}
    (hop : InCloteAlg m (fun v : Fin 3 → ℕ ↦ op (v 0) (v 1) (v 2)))
    {a b c : (Fin p → ℕ) → ℕ}
    (ha : InCloteAlg m a) (hb : InCloteAlg m b) (hc : InCloteAlg m c) :
    InCloteAlg m (fun v ↦ op (a v) (b v) (c v)) := by
  let gs : Fin 3 → (Fin p → ℕ) → ℕ := Fin.cons a (Fin.cons b (Fin.cons c finZeroElim))
  have hcomp := InCloteAlg.comp (gs := gs) hop (fun i ↦ by fin_cases i <;> assumption)
  have heq : (fun v ↦ op (gs 0 v) (gs 1 v) (gs 2 v)) = fun v ↦ op (a v) (b v) (c v) := rfl
  rwa [heq] at hcomp

theorem inODEAlg_extra_mono {hasMul : Bool} {mode : ODEMode}
    {e₁ e₂ : ∀ p, Set ((Fin p → ℕ) → ℕ)} (he : ∀ p, e₁ p ⊆ e₂ p)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg hasMul mode e₁ f) :
    InODEAlg hasMul mode e₂ f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact .constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact .add
  | sub => exact .sub
  | div2 => exact .div2
  | sg => exact .sg
  | mul hm => exact .mul hm
  | smash hs => exact .smash hs
  | extraFn h => exact .extraFn (he _ h)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm _ _ hh ihg ihh => exact .ode1 hm ihg ihh hh
  | ode2 hm _ _ _ hh hk ihg ihk ihh => exact .ode2 hm ihg ihk ihh hh hk
  | ode2Star hm _ _ _ hh ihg ihk ihh => exact .ode2Star hm ihg ihk ihh hh
  | ode1Star hm _ _ _ hh hk ihg ihh ihk => exact .ode1Star hm ihg ihh ihk hh hk
  | ode3 _ ihg => exact .ode3 ihg

theorem inODEAlg_lengthODE1 {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InODEAlg hasMul mode extra g) (hh : InODEAlg hasMul mode extra h)
    (hb : ∀ v, h v ≤ 1) :
    InODEAlg hasMul mode extra (lengthODE1 g h) := by
  have heq2 : lengthODE1 g h = lengthODE2 g (fun _ ↦ 1) h := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE1_eq_sum, lengthODE2_eq_sum]
    simp
  cases mode with
  | ode1 => exact .ode1 rfl hg hh hb
  | ode2 =>
    rw [heq2]
    exact .ode2 rfl hg (.constOne p) hh hb (fun _ _ _ ↦ Nat.one_ne_zero)
  | ode2Star =>
    rw [heq2]
    exact .ode2Star rfl hg (.constOne p) hh hb
  | ode1Star =>
    have heq : lengthODE1 g h = lengthODE1Star g h (fun _ ↦ 1) := by
      funext v
      rw [← Fin.cons_self_tail v, lengthODE1_eq_sum, lengthODE1Star_eq_sum g (fun _ ↦ le_rfl)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hum : u < binLen (v 0) := Finset.mem_range.mp hu
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
        congr 2
        omega
    rw [heq]
    exact .ode1Star rfl hg hh (.constOne _) hb (fun _ ↦ le_rfl)

theorem inODEAlg_smash {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ smash (v 0) (v 1)) := by
  cases mode with
  | ode1 => exact .smash (Or.inl rfl)
  | ode1Star => exact .smash (Or.inr rfl)
  | ode2 =>
    have heq : (fun v : Fin 2 → ℕ ↦ smash (v 0) (v 1)) =
        lengthODE2 (fun (_ : Fin 1 → ℕ) ↦ 1) (fun v : Fin 1 → ℕ ↦ v 0)
          (fun (_ : Fin 2 → ℕ) ↦ 0) := by
      funext v
      rw [← Fin.cons_self_tail v, lengthODE2_eq_sum]
      simp [smash, mul_comm]
    rw [heq]
    exact .ode2 rfl (.constOne 1) (.proj 1 0) (.constZero 2)
      (fun _ ↦ Nat.zero_le _) (fun _ _ h ↦ absurd rfl h)
  | ode2Star =>
    have heq : (fun v : Fin 2 → ℕ ↦ smash (v 0) (v 1)) =
        lengthODE2 (fun (_ : Fin 1 → ℕ) ↦ 1) (fun v : Fin 1 → ℕ ↦ v 0)
          (fun (_ : Fin 2 → ℕ) ↦ 0) := by
      funext v
      rw [← Fin.cons_self_tail v, lengthODE2_eq_sum]
      simp [smash, mul_comm]
    rw [heq]
    exact .ode2Star rfl (.constOne 1) (.proj 1 0) (.constZero 2) (fun _ ↦ Nat.zero_le _)

theorem inODEAlg_ode2_of_ode1 {hasMul₁ hasMul₂ : Bool} (hmul : hasMul₁ = true → hasMul₂ = true)
    {e₁ e₂ : ∀ p, Set ((Fin p → ℕ) → ℕ)} (he : ∀ p, e₁ p ⊆ e₂ p)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg hasMul₁ .ode1 e₁ f) :
    InODEAlg hasMul₂ .ode2 e₂ f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact .constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact .add
  | sub => exact .sub
  | div2 => exact .div2
  | sg => exact .sg
  | mul hm => exact .mul (hmul hm)
  | smash _ => exact inODEAlg_smash
  | extraFn h => exact .extraFn (he _ h)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 _ _ _ hh ihg ihh => exact inODEAlg_lengthODE1 ihg ihh hh
  | ode2 hm => cases hm
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact .ode3 ihg

theorem inODEAlg_ode2Star_of_ode2 {hasMul₁ hasMul₂ : Bool} (hmul : hasMul₁ = true → hasMul₂ = true)
    {e₁ e₂ : ∀ p, Set ((Fin p → ℕ) → ℕ)} (he : ∀ p, e₁ p ⊆ e₂ p)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg hasMul₁ .ode2 e₁ f) :
    InODEAlg hasMul₂ .ode2Star e₂ f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact .constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact .add
  | sub => exact .sub
  | div2 => exact .div2
  | sg => exact .sg
  | mul hm => exact .mul (hmul hm)
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn h => exact .extraFn (he _ h)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh _ ihg ihk ihh => exact .ode2Star rfl ihg ihk ihh hh
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact .ode3 ihg

theorem inODEAlg_ode1Star_of_ode1 {hasMul₁ hasMul₂ : Bool} (hmul : hasMul₁ = true → hasMul₂ = true)
    {e₁ e₂ : ∀ p, Set ((Fin p → ℕ) → ℕ)} (he : ∀ p, e₁ p ⊆ e₂ p)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InODEAlg hasMul₁ .ode1 e₁ f) :
    InODEAlg hasMul₂ .ode1Star e₂ f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact .constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact .add
  | sub => exact .sub
  | div2 => exact .div2
  | sg => exact .sg
  | mul hm => exact .mul (hmul hm)
  | smash _ => exact .smash (Or.inr rfl)
  | extraFn h => exact .extraFn (he _ h)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 _ _ _ hh ihg ihh => exact inODEAlg_lengthODE1 ihg ihh hh
  | ode2 hm => cases hm
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact .ode3 ihg

theorem inACDL_of_inACDL1 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL1 f) : InACDL f :=
  inODEAlg_ode2_of_ode1 (fun h ↦ h) (fun _ ↦ Set.Subset.rfl) hf

theorem inTCDL_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InTCDL f := by
  induction hf with
  | constZero p => exact .constZero p
  | constOne p => exact .constOne p
  | proj p i => exact .proj p i
  | binLen => exact .binLen
  | add => exact .add
  | sub => exact .sub
  | div2 => exact .div2
  | sg => exact .sg
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn h => exact .extraFn h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh hk ihg ihk ihh => exact .ode2 rfl ihg ihk ihh hh hk
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact .ode3 ihg

theorem inTCDLStar_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InTCDLStar f :=
  inODEAlg_ode2Star_of_ode2 (fun h ↦ h) (fun _ ↦ Set.Subset.rfl) hf

theorem inTCDL1Star_of_inACDL1 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL1 f) : InTCDL1Star f :=
  inODEAlg_ode1Star_of_ode1 (fun h ↦ h) (fun _ ↦ Set.Subset.rfl) hf

theorem inACDLWith_of_inACDL {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InACDLWith extra f :=
  inODEAlg_extra_mono (fun _ _ h ↦ False.elim h) hf

theorem inTCDLWith_of_inTCDLStar {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTCDLStar f) : InTCDLWith extra f :=
  inODEAlg_extra_mono (fun _ _ h ↦ False.elim h) hf

theorem inTCDLWith_of_inACDLWith {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDLWith extra f) : InTCDLWith extra f :=
  inODEAlg_ode2Star_of_ode2 (fun h ↦ h) (fun _ ↦ Set.Subset.rfl) hf

/-! ### Section 3.2 & Appendix A.3: `A₀ ⊆ InODEAlg` (All Modes) -/

section ODEPrimitives

variable {hasMul : Bool} {mode : ODEMode} {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}

theorem inODEAlg_s0 : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ s0 (v 0)) := by
  have : (fun v : Fin 1 → ℕ ↦ s0 (v 0)) = fun v ↦ v 0 + v 0 := by funext v; simp [s0]; omega
  rw [this]
  exact inODEAlg_of_bin .add (.proj 1 0) (.proj 1 0)

theorem inODEAlg_s1 : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ s1 (v 0)) := by
  have : (fun v : Fin 1 → ℕ ↦ s1 (v 0)) = fun v ↦ s0 (v 0) + 1 := rfl
  rw [this]
  exact inODEAlg_of_bin .add inODEAlg_s0 (.constOne 1)

theorem inODEAlg_mod2 : InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ v 0 % 2) := by
  have : (fun v : Fin 1 → ℕ ↦ v 0 % 2) = fun v ↦ v 0 - s0 (div2 (v 0)) := by
    funext v; simp [s0, div2]; omega
  rw [this]
  exact inODEAlg_of_bin .sub (.proj 1 0) (inODEAlg_of_un inODEAlg_s0 .div2)

theorem inODEAlg_twoPowLen :
    InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ 2 ^ binLen (v 0)) := by
  have heq : (fun v : Fin 1 → ℕ ↦ 2 ^ binLen (v 0)) =
      lengthODE1 (fun (_ : Fin 0 → ℕ) ↦ 1) (fun (_ : Fin 1 → ℕ) ↦ 0) := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE1_eq_sum]
    simp
  rw [heq]
  exact inODEAlg_lengthODE1 (.constOne 0) (.constZero 1) (fun _ ↦ Nat.zero_le _)

theorem inODEAlg_of_twoPowLen {p : ℕ} {a : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) :
    InODEAlg hasMul mode extra (fun v ↦ 2 ^ binLen (a v)) :=
  inODEAlg_of_un (op := fun x ↦ 2 ^ binLen x) inODEAlg_twoPowLen ha

theorem inODEAlg_shiftPowLen :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ 2 ^ binLen (v 0) * v 1) := by
  have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ binLen (v 0) * v 1) =
      lengthODE1 (fun v : Fin 1 → ℕ ↦ v 0) (fun (_ : Fin 2 → ℕ) ↦ 0) := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE1_eq_sum]
    simp
  rw [heq]
  exact inODEAlg_lengthODE1 (.proj 1 0) (.constZero 2) (fun _ ↦ Nat.zero_le _)

theorem inODEAlg_of_shiftPowLen {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ 2 ^ binLen (a v) * b v) :=
  inODEAlg_of_bin (op := fun x y ↦ 2 ^ binLen x * y) inODEAlg_shiftPowLen ha hb

theorem inODEAlg_msp :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ v 1 / 2 ^ binLen (v 0)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ v 1 / 2 ^ binLen (v 0)) =
      lengthODE3 (fun v : Fin 1 → ℕ ↦ v 0) := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE3_eq_div]
    simp
  rw [heq]
  exact .ode3 (.proj 1 0)

theorem inODEAlg_of_msp {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ b v / 2 ^ binLen (a v)) :=
  inODEAlg_of_bin (op := fun x y ↦ y / 2 ^ binLen x) inODEAlg_msp ha hb

theorem inODEAlg_ifFn :
    InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) := by
  have heq : (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) = fun v ↦
      (2 ^ binLen (1 - sgNat (v 0)) * v 1 - v 1) +
        (2 ^ binLen (sgNat (v 0)) * v 2 - v 2) := by
    funext v
    by_cases hv : v 0 = 0
    · simp [hv, sgNat]
      omega
    · have hpos : 0 < v 0 := Nat.pos_of_ne_zero hv
      simp [hv, sgNat, hpos]
      omega
  rw [heq]
  have hsg0 : InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ sgNat (v 0)) :=
    inODEAlg_of_un .sg (.proj 3 0)
  have h1sg : InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ 1 - sgNat (v 0)) :=
    inODEAlg_of_bin .sub (.constOne 3) hsg0
  exact inODEAlg_of_bin .add
    (inODEAlg_of_bin .sub (inODEAlg_of_shiftPowLen h1sg (.proj 3 1)) (.proj 3 1))
    (inODEAlg_of_bin .sub (inODEAlg_of_shiftPowLen hsg0 (.proj 3 2)) (.proj 3 2))

theorem inODEAlg_of_if {p : ℕ} {c a b : (Fin p → ℕ) → ℕ}
    (hc : InODEAlg hasMul mode extra c)
    (ha : InODEAlg hasMul mode extra a)
    (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ if c v = 0 then a v else b v) :=
  inODEAlg_of_ter (op := fun x y z ↦ if x = 0 then y else z) inODEAlg_ifFn hc ha hb

theorem inODEAlg_eqNat :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ if v 0 = v 1 then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if v 0 = v 1 then 1 else 0) = fun v ↦
      1 - sgNat ((v 0 - v 1) + (v 1 - v 0)) := by
    funext v
    by_cases h : v 0 = v 1
    · simp [h]
    · have : 0 < (v 0 - v 1) + (v 1 - v 0) := by omega
      simp [h, sgNat, this]
  rw [heq]
  exact inODEAlg_of_bin .sub (.constOne 2)
    (inODEAlg_of_un .sg (inODEAlg_of_bin .add
      (inODEAlg_of_bin .sub (.proj 2 0) (.proj 2 1))
      (inODEAlg_of_bin .sub (.proj 2 1) (.proj 2 0))))

theorem inODEAlg_of_eqNat {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ if a v = b v then 1 else 0) :=
  inODEAlg_of_bin (op := fun x y ↦ if x = y then 1 else 0) inODEAlg_eqNat ha hb

theorem inODEAlg_leNat :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ if v 0 ≤ v 1 then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if v 0 ≤ v 1 then 1 else 0) =
      fun v ↦ 1 - sgNat (v 0 - v 1) := by
    funext v
    rcases le_or_gt (v 0) (v 1) with h | h
    · have hs : v 0 - v 1 = 0 := Nat.sub_eq_zero_iff_le.mpr h
      simp [h, hs]
    · have : 0 < v 0 - v 1 := by omega
      simp [show ¬(v 0 ≤ v 1) by omega, sgNat, this]
  rw [heq]
  exact inODEAlg_of_bin .sub (.constOne 2)
    (inODEAlg_of_un .sg (inODEAlg_of_bin .sub (.proj 2 0) (.proj 2 1)))

theorem inODEAlg_of_leNat {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ if a v ≤ b v then 1 else 0) :=
  inODEAlg_of_bin (op := fun x y ↦ if x ≤ y then 1 else 0) inODEAlg_leNat ha hb

theorem inODEAlg_ltNat :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ if v 0 < v 1 then 1 else 0) := by
  have heq : (fun v : Fin 2 → ℕ ↦ if v 0 < v 1 then 1 else 0) =
      fun v ↦ sgNat (v 1 - v 0) := by
    funext v
    by_cases h : v 0 < v 1
    · have : 0 < v 1 - v 0 := by omega
      simp [h, sgNat, this]
    · have : v 1 - v 0 = 0 := by omega
      simp [h, this]
  rw [heq]
  exact inODEAlg_of_un .sg (inODEAlg_of_bin .sub (.proj 2 1) (.proj 2 0))

theorem inODEAlg_of_ltNat {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ if a v < b v then 1 else 0) :=
  inODEAlg_of_bin (op := fun x y ↦ if x < y then 1 else 0) inODEAlg_ltNat ha hb

/-- Appendix A.3: `bit(x, y) = msp(y, x) - 2 * msp(2y + 1, x) = BIT(x, ℓ(y))`. -/
theorem inODEAlg_bitLenFn :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ bitOf (v 0) (binLen (v 1))) := by
  have heq : (fun v : Fin 2 → ℕ ↦ bitOf (v 0) (binLen (v 1))) = fun v ↦
      (v 0 / 2 ^ binLen (v 1)) - s0 (v 0 / 2 ^ binLen (s1 (v 1))) := by
    funext v
    rw [bitOf_eq_div_mod, show binLen (s1 (v 1)) = binLen (v 1) + 1 from binLen_s1 (v 1),
      pow_succ', mul_comm 2 _, ← Nat.div_div_eq_div_mul, s0]
    omega
  rw [heq]
  exact inODEAlg_of_bin .sub
    (inODEAlg_of_msp (.proj 2 1) (.proj 2 0))
    (inODEAlg_of_un inODEAlg_s0
      (inODEAlg_of_msp (inODEAlg_of_un inODEAlg_s1 (.proj 2 1)) (.proj 2 0)))

theorem inODEAlg_of_bitLenFn {p : ℕ} {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun v ↦ bitOf (a v) (binLen (b v))) :=
  inODEAlg_of_bin (op := fun x y ↦ bitOf x (binLen y)) inODEAlg_bitLenFn ha hb

/-- Auxiliary bounded exponentiation function (corrected Appendix A.3):
for `i ≤ ℓ(t)`, returns `2^(ℓ(t) - i)`, and for `i > ℓ(t)` returns `0`. -/
@[expose] def fAux (t i : ℕ) : ℕ :=
  lengthODE1 (fun v : Fin 1 → ℕ ↦ if v 0 = 0 then 1 else 0)
    (fun v : Fin 2 → ℕ ↦ if binLen (v 0 + 1) = v 1 then 1 else 0)
    (Fin.cons t (Fin.cons i finZeroElim))

theorem fAux_eq (t i : ℕ) :
    fAux t i = if i ≤ binLen t then 2 ^ (binLen t - i) else 0 := by
  simp only [fAux, lengthODE1_eq_sum, Fin.cons_zero]
  have hcons1 : ∀ u, (Fin.cons (alpha u) (Fin.cons i finZeroElim) : Fin 2 → ℕ) 1 = i :=
    fun _ ↦ rfl
  simp_rw [hcons1]
  cases i with
  | zero =>
    simp only [Nat.zero_le, ite_true, mul_one, Nat.sub_zero]
    have hsum : ∑ u ∈ Finset.range (binLen t),
        2 ^ (binLen t - 1 - u) * (if binLen (alpha u + 1) = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [alpha_add_one, binLen_two_pow]
      simp
    rw [hsum, add_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, mul_zero, zero_add]
    by_cases hk : k + 1 ≤ binLen t
    · simp only [hk, ite_true]
      have hkr : k ∈ Finset.range (binLen t) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single k]
      · rw [alpha_add_one, binLen_two_pow]
        simp only [ite_true, mul_one]
        congr 1
        omega
      · intro u _ huk
        rw [alpha_add_one, binLen_two_pow]
        simp [huk]
      · intro h; exact absurd hkr h
    · simp only [hk, ite_false]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [alpha_add_one, binLen_two_pow]
      have hu' : u < binLen t := Finset.mem_range.mp hu
      simp [show u ≠ k by omega]

theorem inODEAlg_fAux : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ fAux (v 0) (v 1)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ fAux (v 0) (v 1)) =
      lengthODE1 (fun v : Fin 1 → ℕ ↦ if v 0 = 0 then 1 else 0)
        (fun v : Fin 2 → ℕ ↦ if binLen (v 0 + 1) = v 1 then 1 else 0) := by
    funext v
    have hv : v = Fin.cons (v 0) (Fin.cons (v 1) finZeroElim) := by
      funext i; fin_cases i <;> rfl
    conv_rhs => rw [hv]
    rfl
  rw [heq]
  refine inODEAlg_lengthODE1 ?_ ?_ (fun v ↦ by split_ifs <;> omega)
  · exact inODEAlg_of_eqNat (.proj 1 0) (.constZero 1)
  · exact inODEAlg_of_eqNat
      (inODEAlg_of_un .binLen (inODEAlg_of_bin .add (.proj 2 0) (.constOne 2)))
      (.proj 2 1)

/-- Bounded exponentiation `bexp(x, i) = 2^i` for `i ≤ ℓ(x)` (clamped to `2^(ℓ(x))`). -/
@[expose] def bexpFn (x i : ℕ) : ℕ := if i ≤ binLen x then 2 ^ i else 2 ^ binLen x

theorem inODEAlg_bexp :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ bexpFn (v 0) (v 1)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ bexpFn (v 0) (v 1)) =
      fun v ↦ 2 ^ binLen (v 0) / 2 ^ binLen (fAux (v 0) (v 1) - 1) := by
    funext v
    dsimp only [bexpFn]
    rw [fAux_eq]
    split_ifs with hi
    · rw [show 2 ^ (binLen (v 0) - v 1) - 1 = alpha (binLen (v 0) - v 1) from rfl,
        binLen_alpha, Nat.pow_div (by omega) (by omega)]
      congr 1
      omega
    · simp
  rw [heq]
  exact inODEAlg_of_msp
    (inODEAlg_of_bin .sub inODEAlg_fAux (.constOne 2))
    (inODEAlg_of_twoPowLen (.proj 2 0))

/-- Appendix A.3: `BIT(x, y)` is in every `InODEAlg`. -/
theorem inODEAlg_bitOf :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ bitOf (v 0) (v 1)) := by
  have heq : (fun v : Fin 2 → ℕ ↦ bitOf (v 0) (v 1)) = fun v ↦
      bitOf (v 0) (binLen (bexpFn (v 0) (v 1) - 1)) := by
    funext v
    dsimp only [bexpFn]
    split_ifs with h
    · rw [show 2 ^ v 1 - 1 = alpha (v 1) from rfl, binLen_alpha]
    · rw [show 2 ^ binLen (v 0) - 1 = alpha (binLen (v 0)) from rfl, binLen_alpha,
        bitOf_eq_zero_of_ge le_rfl, bitOf_eq_zero_of_ge (by omega)]
  rw [heq]
  exact inODEAlg_of_bitLenFn (.proj 2 0)
    (inODEAlg_of_bin .sub inODEAlg_bexp (.constOne 2))

theorem crn_eq_sum_prefix {p : ℕ} {g : (Fin p → ℕ) → ℕ}
    {h0 h1 : (Fin (p + 1) → ℕ) → ℕ} (x : ℕ) (y : Fin p → ℕ) :
    crn g h0 h1 (Fin.cons x y) =
      2 ^ binLen x * g y +
        ∑ u ∈ Finset.range (binLen x),
          2 ^ (binLen x - 1 - u) *
            (if bitOf x (binLen x - 1 - u) = 0
              then h0 (Fin.cons (x / 2 ^ (binLen x - u)) y)
              else h1 (Fin.cons (x / 2 ^ (binLen x - u)) y)) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [crn_zero]
    | succ x =>
      rcases Nat.even_or_odd' (x + 1) with ⟨q, hq | hq⟩
      · have hq0 : q ≠ 0 := by omega
        have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have hqlt : q < x + 1 := by omega
        rw [hq]
        change crn g h0 h1 (Fin.cons (s0 q) y) = _
        rw [crn_s0 g h0 h1 hq0 y, ih q hqlt]
        have hlen : binLen (2 * q) = binLen q + 1 := binLen_s0_of_pos hqpos
        simp only [hlen, pow_succ', mul_add, ← mul_assoc, Finset.sum_range_succ,
          Finset.mul_sum, Nat.add_sub_cancel]
        have hb0 : bitOf (2 * q) (binLen q - binLen q) = 0 := by
          rw [Nat.sub_self, bitOf_eq_div_mod]; simp
        have hdiv0 : 2 * q / 2 ^ (binLen q + 1 - binLen q) = q := by
          rw [show binLen q + 1 - binLen q = 1 by omega, pow_one]; omega
        rw [hb0, hdiv0, Nat.sub_self, pow_zero, one_mul]
        simp only [ite_true]
        rw [← add_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hum : u < binLen q := Finset.mem_range.mp hu
        have hdivq : 2 * q / 2 = q := by omega
        have hb : bitOf (2 * q) (binLen q - u) = bitOf q (binLen q - 1 - u) := by
          rw [show binLen q - u = (binLen q - 1 - u) + 1 by omega,
            bitOf_eq_div_mod, bitOf_eq_div_mod, pow_succ',
            ← Nat.div_div_eq_div_mul, hdivq]
        have hd : 2 * q / 2 ^ (binLen q + 1 - u) = q / 2 ^ (binLen q - u) := by
          rw [show binLen q + 1 - u = (binLen q - u) + 1 by omega, pow_succ',
            ← Nat.div_div_eq_div_mul, hdivq]
        have hp : 2 * 2 ^ (binLen q - 1 - u) = 2 ^ (binLen q - u) := by
          rw [show binLen q - u = (binLen q - 1 - u) + 1 by omega, pow_succ']
        rw [hb, hd, hp]
      · have hqlt : q < x + 1 := by omega
        rw [hq]
        change crn g h0 h1 (Fin.cons (s1 q) y) = _
        rw [crn_s1 g h0 h1 q y, ih q hqlt]
        have hlen : binLen (2 * q + 1) = binLen q + 1 := binLen_s1 q
        simp only [hlen, pow_succ', mul_add, ← mul_assoc, Finset.sum_range_succ,
          Finset.mul_sum, Nat.add_sub_cancel]
        have hb0 : bitOf (2 * q + 1) (binLen q - binLen q) = 1 := by
          rw [Nat.sub_self, bitOf_eq_div_mod]; simp
        have hdiv0 : (2 * q + 1) / 2 ^ (binLen q + 1 - binLen q) = q := by
          rw [show binLen q + 1 - binLen q = 1 by omega, pow_one]; omega
        rw [hb0, hdiv0, Nat.sub_self, pow_zero, one_mul]
        simp only [Nat.one_ne_zero, ite_false]
        rw [← add_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hum : u < binLen q := Finset.mem_range.mp hu
        have hdivq : (2 * q + 1) / 2 = q := by omega
        have hb : bitOf (2 * q + 1) (binLen q - u) = bitOf q (binLen q - 1 - u) := by
          rw [show binLen q - u = (binLen q - 1 - u) + 1 by omega,
            bitOf_eq_div_mod, bitOf_eq_div_mod, pow_succ',
            ← Nat.div_div_eq_div_mul, hdivq]
        have hd : (2 * q + 1) / 2 ^ (binLen q + 1 - u) = q / 2 ^ (binLen q - u) := by
          rw [show binLen q + 1 - u = (binLen q - u) + 1 by omega, pow_succ',
            ← Nat.div_div_eq_div_mul, hdivq]
        have hp : 2 * 2 ^ (binLen q - 1 - u) = 2 ^ (binLen q - u) := by
          rw [show binLen q - u = (binLen q - 1 - u) + 1 by omega, pow_succ']
        rw [hb, hd, hp]

/-- Section 3.2: Closure of every `InODEAlg` under CRN via `ℓ-ODE₁`. -/
theorem inODEAlg_crn {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h0 h1 : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InODEAlg hasMul mode extra g)
    (hh0 : InODEAlg hasMul mode extra h0)
    (hh1 : InODEAlg hasMul mode extra h1)
    (hb0 : ∀ v, h0 v ≤ 1) (hb1 : ∀ v, h1 v ≤ 1) :
    InODEAlg hasMul mode extra (crn g h0 h1) := by
  let quotFn : ℕ → ℕ → ℕ := fun t x ↦
    x / 2 ^ binLen (bexpFn x (binLen x - binLen t) - 1)
  have hquot : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ quotFn (v 0) (v 1)) := by
    have h1 : InODEAlg hasMul mode extra
        (fun v : Fin 2 → ℕ ↦ bexpFn (v 1) (binLen (v 1) - binLen (v 0))) :=
      inODEAlg_of_bin (inODEAlg_bexp (hasMul := hasMul) (mode := mode) (extra := extra))
        (.proj 2 1) (inODEAlg_of_bin .sub
          (inODEAlg_of_un .binLen (.proj 2 1)) (inODEAlg_of_un .binLen (.proj 2 0)))
    exact inODEAlg_of_msp (inODEAlg_of_bin .sub h1 (.constOne 2)) (.proj 2 1)
  let hODE : (Fin (p + 2) → ℕ) → ℕ := fun v ↦
    let t := v 0
    let x := v 1
    let y := Fin.tail (Fin.tail v)
    if bitOf x (binLen x - binLen (t + 1)) = 0
      then h0 (Fin.cons (quotFn t x) y)
      else h1 (Fin.cons (quotFn t x) y)
  have hhODE : InODEAlg hasMul mode extra hODE := by
    have hbit : InODEAlg hasMul mode extra (fun v : Fin (p + 2) → ℕ ↦
        bitOf (v 1) (binLen (v 1) - binLen (v 0 + 1))) :=
      inODEAlg_of_bin (inODEAlg_bitOf (hasMul := hasMul) (mode := mode) (extra := extra))
        (.proj (p + 2) 1)
        (inODEAlg_of_bin .sub
          (inODEAlg_of_un .binLen (.proj (p + 2) 1))
          (inODEAlg_of_un .binLen (inODEAlg_of_bin .add (.proj (p + 2) 0) (.constOne (p + 2)))))
    have hq0 : InODEAlg hasMul mode extra (fun v : Fin (p + 2) → ℕ ↦ quotFn (v 0) (v 1)) :=
      inODEAlg_of_bin hquot (.proj (p + 2) 0) (.proj (p + 2) 1)
    have hr0' : InODEAlg hasMul mode extra (fun v : Fin (p + 2) → ℕ ↦
        h0 (Fin.cons (quotFn (v 0) (v 1)) (Fin.tail (Fin.tail v)))) := by
      let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
        Fin.cons (fun v ↦ quotFn (v 0) (v 1)) (fun i ↦ fun v ↦ v i.succ.succ)
      have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) :=
        Fin.cases hq0 (fun i ↦ .proj (p + 2) i.succ.succ)
      have hc := InODEAlg.comp (gs := gs) hh0 hgs
      convert hc using 1
      funext v
      congr 1
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hr1' : InODEAlg hasMul mode extra (fun v : Fin (p + 2) → ℕ ↦
        h1 (Fin.cons (quotFn (v 0) (v 1)) (Fin.tail (Fin.tail v)))) := by
      let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
        Fin.cons (fun v ↦ quotFn (v 0) (v 1)) (fun i ↦ fun v ↦ v i.succ.succ)
      have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) :=
        Fin.cases hq0 (fun i ↦ .proj (p + 2) i.succ.succ)
      have hc := InODEAlg.comp (gs := gs) hh1 hgs
      convert hc using 1
      funext v
      congr 1
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    exact inODEAlg_of_if hbit hr0' hr1'
  have hbODE : ∀ v, hODE v ≤ 1 := by
    intro v
    dsimp only [hODE]
    split_ifs <;> [exact hb0 _; exact hb1 _]
  have hg' : InODEAlg hasMul mode extra (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    InODEAlg.comp (gs := fun i v ↦ v i.succ) hg (fun i ↦ .proj (p + 1) i.succ)
  have hF : InODEAlg hasMul mode extra (lengthODE1 (fun v ↦ g (Fin.tail v)) hODE) :=
    inODEAlg_lengthODE1 hg' hhODE hbODE
  have heq : crn g h0 h1 =
      fun v : Fin (p + 1) → ℕ ↦
        lengthODE1 (fun v ↦ g (Fin.tail v)) hODE (Fin.cons (v 0) v) := by
    funext v
    rw [← Fin.cons_self_tail v]
    generalize Fin.tail v = y
    generalize v 0 = x
    rw [crn_eq_sum_prefix, lengthODE1_eq_sum]
    simp only [Fin.tail_cons, Fin.cons_zero]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hum : u < binLen x := Finset.mem_range.mp hu
    have hq_val : quotFn (alpha u) x = x / 2 ^ (binLen x - u) := by
      simp only [quotFn, bexpFn, binLen_alpha, Nat.sub_le, ite_true]
      rw [show 2 ^ (binLen x - u) - 1 = alpha (binLen x - u) from rfl, binLen_alpha]
    have hl1 : binLen (alpha u + 1) = u + 1 := by rw [alpha_add_one, binLen_two_pow]
    dsimp only [hODE]
    simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons, hl1, hq_val,
      show binLen x - (u + 1) = binLen x - 1 - u by omega]
  rw [heq]
  let gsF : Fin (p + 2) → (Fin (p + 1) → ℕ) → ℕ :=
    Fin.cons (fun v ↦ v 0) (fun i v ↦ v i)
  have hgsF : ∀ i, InODEAlg hasMul mode extra (gsF i) :=
    Fin.cases (.proj (p + 1) 0) (fun i ↦ .proj (p + 1) i)
  have hcompF := InODEAlg.comp (gs := gsF) hF hgsF
  convert hcompF using 1
  funext v
  congr 1
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

theorem inODEAlg_of_inA0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InA0 f) :
    InODEAlg hasMul mode extra f := by
  induction hf with
  | constZero p => exact .constZero p
  | proj p i => exact .proj p i
  | s0 => exact inODEAlg_s0
  | s1 => exact inODEAlg_s1
  | binLen => exact .binLen
  | bitOf => exact inODEAlg_bitOf
  | smash => exact inODEAlg_smash
  | mul hm => cases hm
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ hh0 hh1 ihg ih0 ih1 => exact inODEAlg_crn ihg ih0 ih1 hh0 hh1

/-- `A₀ ⊆ ACDL₁`. -/
theorem inACDL1_of_inA0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InA0 f) : InACDL1 f :=
  inODEAlg_of_inA0 hf

/-- `A₀ ⊆ ACDL`. -/
theorem inACDL_of_inA0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InA0 f) : InACDL f :=
  inODEAlg_of_inA0 hf

/-- `TC₀ ⊆ TCDL`. -/
theorem inTCDL_of_inTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTC0 f) : InTCDL f := by
  induction hf with
  | constZero p => exact .constZero p
  | proj p i => exact .proj p i
  | s0 => exact inODEAlg_s0
  | s1 => exact inODEAlg_s1
  | binLen => exact .binLen
  | bitOf => exact inODEAlg_bitOf
  | smash => exact inODEAlg_smash
  | mul _ => exact .mul rfl
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ hh0 hh1 ihg ih0 ih1 => exact inODEAlg_crn ihg ih0 ih1 hh0 hh1

end ODEPrimitives


end Papers.lipics_mfcs_2024_10
