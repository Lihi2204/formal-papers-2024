module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CloteEquiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold ODE Function Algebras (`TC₀ = TCDL = TCDL* = TCDL₁*`)

This module formalizes Example 24 (`bcount ∈ TCDL* ∩ TCDL₁*`), block multiplication
(`× ∈ TCDL* ∩ TCDL₁*`), carry-free multiplication iterated sums (`ℓ-ODE₂*, ℓ-ODE₁* ∈ TC₀`),
and the unconditional equivalences `TC₀ = TCDL = TCDL* = TCDL₁*` (Section 3.3 and Corollary 26).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Section 3.3: `bcount` and `×` in `TCDL*`/`TCDL₁*`, Carry-Free Sums in `TC₀`, and `TC₀ =
  TCDL = TCDL* = TCDL₁*` -/

/-- Bounded binary counting `∑_{i < ℓ(w)} H(i, y)` via `ℓ-ODE₁*` (or `ℓ-ODE₂*`). -/
theorem inODEAlg_iterSum_le1 {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    (hmode : mode = .ode2Star ∨ mode = .ode1Star)
    {p : ℕ} (W : (Fin p → ℕ) → ℕ) (H : (Fin (p + 1) → ℕ) → ℕ)
    (hW : InODEAlg hasMul mode extra W)
    (hH : InODEAlg hasMul mode extra H)
    (hH_le : ∀ v, H v ≤ 1) :
    InODEAlg hasMul mode extra
      (fun y : Fin p → ℕ ↦ ∑ u ∈ Finset.range (binLen (W y)), H (Fin.cons u y)) := by
  let hStep : (Fin (p + 1) → ℕ) → ℕ := fun v ↦
    H (Fin.cons (binLen (v 0)) (Fin.tail v))
  have hhStep : InODEAlg hasMul mode extra hStep :=
    InODEAlg.comp hH (Fin.cons (inODEAlg_of_un .binLen (.proj (p + 1) 0))
      (fun i ↦ .proj (p + 1) i.succ))
  have hrec : InODEAlg hasMul mode extra
      (fun v : Fin (p + 1) →
        ℕ ↦ ∑ u ∈ Finset.range (binLen (v 0)), H (Fin.cons u (Fin.tail v))) := by
    rcases hmode with rfl | rfl
    · have heq : (fun v : Fin (p + 1) → ℕ ↦
          ∑ u ∈ Finset.range (binLen (v 0)), H (Fin.cons u (Fin.tail v))) =
          lengthODE2 (fun (_ : Fin p → ℕ) ↦ 0) (fun (_ : Fin p → ℕ) ↦ 0) hStep := by
        funext v
        rw [← Fin.cons_self_tail v, lengthODE2_zero_k]
        simp only [zero_add, Fin.tail_cons, hStep]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Fin.cons_zero, binLen_alpha]
      rw [heq]
      exact .ode2Star rfl (.constZero p) (.constZero p) hhStep (fun _ ↦ hH_le _)
    · have heq : (fun v : Fin (p + 1) → ℕ ↦
          ∑ u ∈ Finset.range (binLen (v 0)), H (Fin.cons u (Fin.tail v))) =
          lengthODE1Star (fun (_ : Fin p → ℕ) ↦ 0) hStep (fun _ ↦ 0) := by
        funext v
        rw [← Fin.cons_self_tail v, lengthODE1Star_eq_sum (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _)]
        simp only [Finset.sum_const, smul_eq_mul, mul_zero, pow_zero, one_mul, zero_add,
          Fin.tail_cons, hStep]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Fin.cons_zero, binLen_alpha]
      rw [heq]
      exact .ode1Star rfl (.constZero p) hhStep (.constZero _) (fun _ ↦ hH_le _)
        (fun _ ↦ Nat.zero_le _)
  let gs : Fin (p + 1) → (Fin p → ℕ) → ℕ := Fin.cons W (fun i y ↦ y i)
  have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) := Fin.cases hW (fun i ↦ .proj p i)
  have hcomp := InODEAlg.comp (gs := gs) hrec hgs
  have heq_f : (fun y : Fin p → ℕ ↦ ∑ u ∈ Finset.range (binLen (W y)), H (Fin.cons u y)) =
      fun y ↦ ∑ u ∈ Finset.range (binLen (gs 0 y)), H (Fin.cons u (Fin.tail fun i ↦ gs i y)) := by
    have htail : ∀ y, (Fin.tail fun i ↦ gs i y) = y := fun _ ↦ funext fun _ ↦ rfl
    funext y
    simp only [htail]
    rfl
  rw [heq_f]
  exact hcomp

/-- Every natural constant function is in `InODEAlg`. -/
theorem inODEAlg_const {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} (p c : ℕ) :
    InODEAlg hasMul mode extra (fun (_ : Fin p → ℕ) ↦ c) := by
  induction c with
  | zero => exact .constZero p
  | succ c ih => exact inODEAlg_of_bin .add ih (.constOne p)

/-- Example 24: `bcount(x) = ∑_{u < ℓ(x)} BIT(x, u)` belongs to both `TCDL*` and `TCDL₁*`
(and `TCDL_C`). -/
theorem inODEAlg_bcount {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    (hmode : mode = .ode2Star ∨ mode = .ode1Star) :
    InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ bcount (v 0)) := by
  let H : (Fin 2 → ℕ) → ℕ := fun v ↦ bitOf (v 1) (v 0)
  have hH : InODEAlg hasMul mode extra H :=
    inODEAlg_of_bin (op := fun x y ↦ bitOf x y) inODEAlg_bitOf
      (.proj 2 1) (.proj 2 0)
  have hsum := inODEAlg_iterSum_le1 hmode (fun v : Fin 1 → ℕ ↦ v 0) H
    (.proj 1 0) hH (fun _ ↦ bitOf_le_one _ _)
  have heq : (fun v : Fin 1 → ℕ ↦ bcount (v 0)) =
      fun v ↦ ∑ u ∈ Finset.range (binLen (v 0)), H (Fin.cons u v) := by
    funext v
    simp only [bcount, H, Fin.cons_zero, Fin.cons_one]
  rw [heq]
  exact hsum

theorem inTCDLStar_bcount : InTCDLStar (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  inODEAlg_bcount (Or.inl rfl)

theorem inTCDL1Star_bcount : InTCDL1Star (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  inODEAlg_bcount (Or.inr rfl)

private theorem bitOf_mul_pow_add_mod {A q B r : ℕ} (_hr : r < B) :
    bitOf (A / 2 ^ (q * B)) r = bitOf A (q * B + r) := by
  rw [bitOf_eq_div_mod, bitOf_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]

private theorem sum_range_block_split (m B : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (m * B), f k =
      ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range B, f (q * B + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem card_range_two_pow_Ico (B d : ℕ) (_hd : d < B) :
    (Finset.Ico (2 ^ d) (2 ^ (d + 1))).card = 2 ^ d := by
  rw [Nat.card_Ico, pow_succ']
  omega

/-- Bounded existential quantification `< binLen (W y)` in any `InODEAlg`. -/
theorem inODEAlg_exists_lt_binLen {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (P : ℕ → (Fin p → ℕ) → ℕ) (hW : InODEAlg hasMul mode extra W)
    (hP : InODEAlg hasMul mode extra (fun v : Fin (p + 1) → ℕ ↦ P (binLen (v 0)) (Fin.tail v))) :
    InODEAlg hasMul mode extra
      (fun y ↦ if ∃ u < binLen (W y), sgNat (P u y) = 1 then 1 else 0) := by
  let H : (Fin (p + 1) → ℕ) → ℕ := fun v ↦ sgNat (P (binLen (v 0)) (Fin.tail v))
  have hH : InODEAlg hasMul mode extra H := inODEAlg_of_un .sg hP
  have h1 : InODEAlg hasMul mode extra (lengthODE1 (fun (_ : Fin p → ℕ) ↦ 0) H) :=
    inODEAlg_lengthODE1 (.constZero p) hH (fun _ ↦ sgNat_le_one _)
  let gs : Fin (p + 1) → (Fin p → ℕ) → ℕ := Fin.cons W (fun i y ↦ y i)
  have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) := Fin.cases hW (fun i ↦ .proj p i)
  have hcomp : InODEAlg hasMul mode extra
      (fun y ↦ sgNat (lengthODE1 (fun (_ : Fin p → ℕ) ↦ 0) H (fun i ↦ gs i y))) :=
    inODEAlg_of_un .sg (InODEAlg.comp h1 hgs)
  have heq : (fun y : Fin p → ℕ ↦ if ∃ u < binLen (W y), sgNat (P u y) = 1 then 1 else 0) =
      fun y ↦ sgNat (lengthODE1 (fun (_ : Fin p → ℕ) ↦ 0) H (fun i ↦ gs i y)) := by
    funext y
    have hgs_eq : (fun i ↦ gs i y) = Fin.cons (W y) y := by
      funext i; induction i using Fin.cases with | zero => rfl | succ j => rfl
    rw [hgs_eq, lengthODE1_eq_sum]
    simp only [mul_zero, zero_add]
    have hsum_pos : (0 < ∑ u ∈ Finset.range (binLen (W y)),
        2 ^ (binLen (W y) - 1 - u) * H (Fin.cons (alpha u) y)) ↔
        ∃ u < binLen (W y), sgNat (P u y) = 1 := by
      rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
      constructor
      · rintro ⟨u, hu, hpos⟩
        refine ⟨u, Finset.mem_range.mp hu, ?_⟩
        dsimp only [H] at hpos
        simp only [Fin.cons_zero, Fin.tail_cons, binLen_alpha] at hpos
        have hpos' := Nat.pos_of_mul_pos_left hpos
        have hle := sgNat_le_one (P u y)
        omega
      · rintro ⟨u, hu, hsg⟩
        refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
        dsimp only [H]
        simp only [Fin.cons_zero, Fin.tail_cons, binLen_alpha, hsg, mul_one]
        exact Nat.two_pow_pos _
    by_cases hex : ∃ u < binLen (W y), sgNat (P u y) = 1
    · have hpos := hsum_pos.mpr hex
      have hl : (if ∃ u < binLen (W y), sgNat (P u y) = 1 then 1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hex h
      rw [hl, eq_comm, sgNat_eq_one_iff]
      exact hpos
    · have hzero : ∑ u ∈ Finset.range (binLen (W y)),
          2 ^ (binLen (W y) - 1 - u) * H (Fin.cons (alpha u) y) = 0 := by
        by_contra hne
        exact hex (hsum_pos.mp (Nat.pos_of_ne_zero hne))
      have hl : (if ∃ u < binLen (W y), sgNat (P u y) = 1 then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hex
      rw [hl, hzero]; rfl
  rw [heq]
  exact hcomp

/-- Bit-Assembly Principle in any `InODEAlg` via `ℓ-ODE₁`. -/
theorem inODEAlg_bitAssemble {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} (W : (Fin p → ℕ) → ℕ)
    (P : ℕ → (Fin p → ℕ) → ℕ) (hW : InODEAlg hasMul mode extra W)
    (hP : InODEAlg hasMul mode extra (fun v : Fin (p + 1) → ℕ ↦ P (binLen (v 0)) (Fin.tail v)))
    (hP_le : ∀ j y, P j y ≤ 1) :
    InODEAlg hasMul mode extra (fun y ↦ ∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j) := by
  let hStep : (Fin (p + 2) → ℕ) → ℕ := fun v ↦
    P (binLen (alpha (binLen (v 1) - binLen (s1 (v 0))))) (Fin.tail (Fin.tail v))
  have hhStep : InODEAlg hasMul mode extra hStep := by
    have hr : InODEAlg hasMul mode extra (fun v : Fin (p + 2) → ℕ ↦
        alpha (binLen (v 1) - binLen (s1 (v 0)))) :=
      inODEAlg_of_bin (op := fun x y ↦ alpha (binLen x - binLen y))
        (inODEAlg_of_inA0 inCloteAlg_alphaLenSub) (.proj (p + 2) 1)
        (inODEAlg_of_un (op := s1) inODEAlg_s1 (.proj (p + 2) 0))
    let gs : Fin (p + 1) → (Fin (p + 2) → ℕ) → ℕ :=
      Fin.cons (fun v ↦ alpha (binLen (v 1) - binLen (s1 (v 0))))
        (fun i v ↦ v i.succ.succ)
    have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) :=
      Fin.cases hr (fun i ↦ .proj (p + 2) i.succ.succ)
    have heq_s : hStep = fun v ↦ P (binLen (gs 0 v)) (Fin.tail fun i ↦ gs i v) := rfl
    rw [heq_s]
    exact InODEAlg.comp (gs := gs) hP hgs
  have h1 : InODEAlg hasMul mode extra (lengthODE1 (fun (_ : Fin (p + 1) → ℕ) ↦ 0) hStep) :=
    inODEAlg_lengthODE1 (.constZero (p + 1)) hhStep (fun _ ↦ hP_le _ _)
  let gs : Fin (p + 2) → (Fin p → ℕ) → ℕ :=
    Fin.cons W (Fin.cons W (fun i y ↦ y i))
  have hgs : ∀ i, InODEAlg hasMul mode extra (gs i) :=
    Fin.cases hW (Fin.cases hW (fun i ↦ .proj p i))
  have hcomp := InODEAlg.comp (gs := gs) h1 hgs
  have heq : (fun y : Fin p → ℕ ↦ ∑ j ∈ Finset.range (binLen (W y)), P j y * 2 ^ j) =
      fun y ↦ lengthODE1 (fun (_ : Fin (p + 1) → ℕ) ↦ 0) hStep (fun i ↦ gs i y) := by
    funext y
    have hgs_eq : (fun i ↦ gs i y) = Fin.cons (W y) (Fin.cons (W y) y) := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ j => induction j using Fin.cases with | zero => rfl | succ k => rfl
    rw [hgs_eq, lengthODE1_eq_sum]
    simp only [mul_zero, zero_add]
    have hterm : ∑ u ∈ Finset.range (binLen (W y)),
        2 ^ (binLen (W y) - 1 - u) * hStep (Fin.cons (alpha u) (Fin.cons (W y) y)) =
        ∑ u ∈ Finset.range (binLen (W y)),
          2 ^ (binLen (W y) - 1 - u) * P (binLen (W y) - 1 - u) y := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hum : u < binLen (W y) := Finset.mem_range.mp hu
      dsimp only [hStep, s1]
      simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
      rw [binLen_s1, binLen_alpha, binLen_alpha, show binLen (W y) - (u + 1) =
        binLen (W y) - 1 - u by omega]
    rw [hterm]
    refine Finset.sum_bij (fun j _ ↦ binLen (W y) - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro u hu; rw [Finset.mem_range] at hu
      exact ⟨binLen (W y) - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' : j < binLen (W y) := Finset.mem_range.mp hj
      rw [show binLen (W y) - 1 - (binLen (W y) - 1 - j) = j by omega, mul_comm]
  rw [heq]
  exact hcomp

/-- Multiplication `x * y` in `TCDL*` and `TCDL₁*` using the 1-`bcount` block construction
and bit-assembly (`A₀ ⊆ TCDL* ∩ TCDL₁*`). -/
theorem inODEAlg_mul_of_star {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    (hmode : mode = .ode2Star ∨ mode = .ode1Star) :
    InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ v 0 * v 1) := by
  let N_fn : ℕ → ℕ → ℕ := fun x y ↦ binLen x + binLen y + 1
  let B_fn : ℕ → ℕ → ℕ := fun x y ↦ binLen (N_fn x y)
  let blockVal : (Fin 3 → ℕ) → ℕ := fun v ↦
    let q := v 0
    let x := v 1
    let y := v 2
    let N := N_fn x y
    let B := B_fn x y
    ∑ u ∈ Finset.range (N * 2 ^ B),
      (if 1 ≤ u % 2 ^ B ∧ u / 2 ^ B ≤ q * B + (binLen (u % 2 ^ B) - 1) ∧
          bitOf x (u / 2 ^ B) = 1 ∧
          bitOf y (q * B + (binLen (u % 2 ^ B) - 1) - u / 2 ^ B) = 1
       then 1 else 0)
  have hN_len : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ N_fn (v 0) (v 1)) :=
    inODEAlg_of_bin .add
      (inODEAlg_of_bin .add (inODEAlg_of_un .binLen (.proj 2 0))
        (inODEAlg_of_un .binLen (.proj 2 1)))
      (.constOne 2)
  have hPow2_N : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ 2 ^ N_fn (v 0) (v 1)) := by
    have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ N_fn (v 0) (v 1)) = fun v ↦
        s0 (2 ^ binLen (v 0) * 2 ^ binLen (v 1)) := by
      funext v; simp [N_fn, s0, pow_add, pow_one]; ring
    rw [heq]
    exact inODEAlg_of_un inODEAlg_s0
      (inODEAlg_of_shiftPowLen (.proj 2 0) (inODEAlg_of_twoPowLen (.proj 2 1)))
  have hPow2_B : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ 2 ^ B_fn (v 0) (v 1)) :=
    inODEAlg_of_twoPowLen hN_len
  have hPow2_2N : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ 2 ^ (2 * N_fn (v 0) (v 1))) := by
    have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ (2 * N_fn (v 0) (v 1))) = fun v ↦
        smash 3 (alpha (N_fn (v 0) (v 1))) := by
      funext v
      simp [smash, show binLen 3 = 2 from rfl, binLen_alpha]
    rw [heq]
    have hconst3 : InODEAlg hasMul mode extra (fun (_ : Fin 2 → ℕ) ↦ 3) :=
      inODEAlg_of_un inODEAlg_s1 (.constOne 2)
    have halphaN : InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦ alpha (N_fn (v 0) (v 1))) :=
      inODEAlg_of_bin .sub hPow2_N (.constOne 2)
    exact inODEAlg_of_bin inODEAlg_smash hconst3 halphaN
  have hPow2_Pow2B : InODEAlg hasMul mode extra
      (fun v : Fin 2 → ℕ ↦ 2 ^ (2 ^ B_fn (v 0) (v 1))) := by
    have hle_2N : ∀ x y, 2 ^ B_fn x y ≤ 2 * N_fn x y := by
      intro x y
      dsimp only [B_fn, N_fn]
      have hpos : 0 < binLen x + binLen y + 1 := by omega
      have h1 : 1 ≤ binLen (binLen x + binLen y + 1) := binLen_pos_iff.mpr hpos
      have h2 := two_pow_pred_le_of_pos hpos
      have hp : 2 ^ binLen (binLen x + binLen y + 1) =
          2 * 2 ^ (binLen (binLen x + binLen y + 1) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ (2 ^ B_fn (v 0) (v 1))) = fun v ↦
        bexpFn (alpha (2 * N_fn (v 0) (v 1))) (2 ^ B_fn (v 0) (v 1)) := by
      funext v
      dsimp only [bexpFn]
      simp only [binLen_alpha, hle_2N (v 0) (v 1), ite_true]
    rw [heq]
    exact inODEAlg_of_bin inODEAlg_bexp (inODEAlg_of_bin .sub hPow2_2N (.constOne 2)) hPow2_B
  have hBound_NP : InODEAlg hasMul mode extra
      (fun v : Fin 2 → ℕ ↦ 2 ^ (N_fn (v 0) (v 1) * 2 ^ B_fn (v 0) (v 1))) := by
    have heq : (fun v : Fin 2 → ℕ ↦ 2 ^ (N_fn (v 0) (v 1) * 2 ^ B_fn (v 0) (v 1))) = fun v ↦
        smash (alpha (N_fn (v 0) (v 1))) (alpha (2 ^ B_fn (v 0) (v 1))) := by
      funext v
      simp [smash, binLen_alpha]
    rw [heq]
    exact inODEAlg_of_bin inODEAlg_smash
      (inODEAlg_of_bin .sub hPow2_N (.constOne 2))
      (inODEAlg_of_bin .sub hPow2_Pow2B (.constOne 2))
  -- Compute `u / 2^B`, `u % 2^B`, and `min q N * B` using `msp`, `shiftPowLen`, `bexp`, and
  -- `lenMul`, all of which belong to `A₀ ⊆ InODEAlg`.
  have hMod_Pow2B : InODEAlg hasMul mode extra
      (fun v : Fin 3 → ℕ ↦ v 0 % 2 ^ B_fn (v 1) (v 2)) := by
    have hq : InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ v 0 / 2 ^ B_fn (v 1) (v 2)) := by
      have heq : (fun v : Fin 3 → ℕ ↦ v 0 / 2 ^ B_fn (v 1) (v 2)) = fun v ↦
          v 0 / 2 ^ binLen (alpha (B_fn (v 1) (v 2))) := by
        funext v; rw [binLen_alpha]
      rw [heq]
      have haB : InODEAlg hasMul mode extra
          (fun v : Fin 3 → ℕ ↦ alpha (B_fn (v 1) (v 2))) :=
        inODEAlg_of_bin .sub
          (inODEAlg_of_bin (op := fun a b ↦ 2 ^ B_fn a b) hPow2_B (.proj 3 1) (.proj 3 2))
          (.constOne 3)
      exact inODEAlg_of_msp haB (.proj 3 0)
    have hsh : InODEAlg hasMul mode extra
        (fun v : Fin 3 → ℕ ↦ 2 ^ B_fn (v 1) (v 2) * (v 0 / 2 ^ B_fn (v 1) (v 2))) := by
      have heq : (fun v : Fin 3 → ℕ ↦ 2 ^ B_fn (v 1) (v 2) * (v 0 / 2 ^ B_fn (v 1) (v 2))) =
          fun v ↦ 2 ^ binLen (alpha (B_fn (v 1) (v 2))) * (v 0 / 2 ^ B_fn (v 1) (v 2)) := by
        funext v; rw [binLen_alpha]
      rw [heq]
      have haB : InODEAlg hasMul mode extra
          (fun v : Fin 3 → ℕ ↦ alpha (B_fn (v 1) (v 2))) :=
        inODEAlg_of_bin .sub
          (inODEAlg_of_bin (op := fun a b ↦ 2 ^ B_fn a b) hPow2_B (.proj 3 1) (.proj 3 2))
          (.constOne 3)
      exact inODEAlg_of_shiftPowLen haB hq
    have heq : (fun v : Fin 3 → ℕ ↦ v 0 % 2 ^ B_fn (v 1) (v 2)) = fun v ↦
        v 0 - 2 ^ B_fn (v 1) (v 2) * (v 0 / 2 ^ B_fn (v 1) (v 2)) := by
      funext v
      have hdiv := Nat.div_add_mod (v 0) (2 ^ B_fn (v 1) (v 2))
      omega
    rw [heq]
    exact inODEAlg_of_bin .sub (.proj 3 0) hsh
  have hDiv_Pow2B : InODEAlg hasMul mode extra
      (fun v : Fin 3 → ℕ ↦ v 0 / 2 ^ B_fn (v 1) (v 2)) := by
    have heq : (fun v : Fin 3 → ℕ ↦ v 0 / 2 ^ B_fn (v 1) (v 2)) = fun v ↦
        v 0 / 2 ^ binLen (alpha (B_fn (v 1) (v 2))) := by
      funext v; rw [binLen_alpha]
    rw [heq]
    have haB : InODEAlg hasMul mode extra
        (fun v : Fin 3 → ℕ ↦ alpha (B_fn (v 1) (v 2))) :=
      inODEAlg_of_bin .sub
        (inODEAlg_of_bin (op := fun a b ↦ 2 ^ B_fn a b) hPow2_B (.proj 3 1) (.proj 3 2))
        (.constOne 3)
    exact inODEAlg_of_msp haB (.proj 3 0)
  have hqB : InODEAlg hasMul mode extra
      (fun v : Fin 3 → ℕ ↦ min (v 0) (N_fn (v 1) (v 2)) * B_fn (v 1) (v 2)) := by
    let minQN : (Fin 3 → ℕ) → ℕ := fun v ↦ min (v 0) (N_fn (v 1) (v 2))
    have hN3 : InODEAlg hasMul mode extra (fun v : Fin 3 → ℕ ↦ N_fn (v 1) (v 2)) :=
      inODEAlg_of_bin (op := N_fn) hN_len (.proj 3 1) (.proj 3 2)
    have hmin : InODEAlg hasMul mode extra minQN := by
      have heq : minQN = fun v ↦
          if (if v 0 ≤ N_fn (v 1) (v 2) then 1 else 0) = 0 then N_fn (v 1) (v 2) else v 0 := by
        funext v; dsimp [minQN]
        by_cases h : v 0 ≤ N_fn (v 1) (v 2)
        · simp [h]
        · have hle : N_fn (v 1) (v 2) ≤ v 0 := by omega
          simp [h, min_eq_right hle]
      rw [heq]
      exact inODEAlg_of_if (inODEAlg_of_leNat (.proj 3 0) hN3) hN3 (.proj 3 0)
    have hpow_min : InODEAlg hasMul mode extra
        (fun v : Fin 3 → ℕ ↦ 2 ^ minQN v) := by
      have hle_2N : ∀ v : Fin 3 → ℕ, minQN v ≤ 2 * N_fn (v 1) (v 2) := by
        intro v; dsimp [minQN]; omega
      have heq : (fun v : Fin 3 → ℕ ↦ 2 ^ minQN v) = fun v ↦
          bexpFn (alpha (2 * N_fn (v 1) (v 2))) (minQN v) := by
        funext v; dsimp only [bexpFn]; rw [binLen_alpha]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (hle_2N v) h).symm
      rw [heq]
      exact inODEAlg_of_bin inODEAlg_bexp
        (inODEAlg_of_bin .sub
          (inODEAlg_of_bin (op := fun a b ↦ 2 ^ (2 * N_fn a b)) hPow2_2N (.proj 3 1) (.proj 3 2))
          (.constOne 3))
        hmin
    have heq : (fun v : Fin 3 → ℕ ↦ minQN v * B_fn (v 1) (v 2)) = fun v ↦
        binLen (alpha (minQN v)) * binLen (alpha (B_fn (v 1) (v 2))) := by
      funext v; rw [binLen_alpha, binLen_alpha]
    rw [heq]
    exact inODEAlg_of_bin (op := fun a b ↦ binLen a * binLen b)
      (inODEAlg_of_inA0 inCloteAlg_lenMul)
      (inODEAlg_of_bin .sub hpow_min (.constOne 3))
      (inODEAlg_of_bin .sub
        (inODEAlg_of_bin (op := fun a b ↦ 2 ^ B_fn a b) hPow2_B (.proj 3 1) (.proj 3 2))
        (.constOne 3))
  let H_ind : (Fin 4 → ℕ) → ℕ := fun w ↦
    let u := w 0
    let q := w 1
    let x := w 2
    let y := w 3
    let rem := u % 2 ^ B_fn x y
    let quot := u / 2 ^ B_fn x y
    let k := min q (N_fn x y) * B_fn x y + (binLen rem - 1)
    if 1 ≤ rem ∧ quot ≤ k ∧ bitOf x quot = 1 ∧ bitOf y (k - quot) = 1 then 1 else 0
  have hH_ind : InODEAlg hasMul mode extra H_ind := by
    let remFn : (Fin 4 → ℕ) → ℕ := fun w ↦ w 0 % 2 ^ B_fn (w 2) (w 3)
    let quotFn : (Fin 4 → ℕ) → ℕ := fun w ↦ w 0 / 2 ^ B_fn (w 2) (w 3)
    let kFn : (Fin 4 → ℕ) → ℕ := fun w ↦
      min (w 1) (N_fn (w 2) (w 3)) * B_fn (w 2) (w 3) + (binLen (remFn w) - 1)
    have hrem : InODEAlg hasMul mode extra remFn :=
      inODEAlg_of_ter (op := fun u x y ↦ u % 2 ^ B_fn x y)
        hMod_Pow2B (.proj 4 0) (.proj 4 2) (.proj 4 3)
    have hquot : InODEAlg hasMul mode extra quotFn :=
      inODEAlg_of_ter (op := fun u x y ↦ u / 2 ^ B_fn x y)
        hDiv_Pow2B (.proj 4 0) (.proj 4 2) (.proj 4 3)
    have hkFn : InODEAlg hasMul mode extra kFn :=
      inODEAlg_of_bin .add
        (inODEAlg_of_ter (op := fun q x y ↦ min q (N_fn x y) * B_fn x y)
          hqB (.proj 4 1) (.proj 4 2) (.proj 4 3))
        (inODEAlg_of_bin .sub (inODEAlg_of_un .binLen hrem) (.constOne 4))
    have hc1 : InODEAlg hasMul mode extra (fun w : Fin 4 → ℕ ↦ if 1 ≤ remFn w then 1 else 0) :=
      inODEAlg_of_leNat (.constOne 4) hrem
    have hc2 : InODEAlg hasMul mode extra (fun w : Fin 4 → ℕ ↦ if quotFn w ≤ kFn w then 1 else 0) :=
      inODEAlg_of_leNat hquot hkFn
    have hc3 : InODEAlg hasMul mode extra (fun w : Fin 4 → ℕ ↦ bitOf (w 2) (quotFn w)) :=
      inODEAlg_of_bin inODEAlg_bitOf (.proj 4 2) hquot
    have hc4 : InODEAlg hasMul mode extra (fun w : Fin 4 → ℕ ↦ bitOf (w 3) (kFn w - quotFn w)) :=
      inODEAlg_of_bin inODEAlg_bitOf (.proj 4 3) (inODEAlg_of_bin .sub hkFn hquot)
    have hand : InODEAlg hasMul mode extra
        (fun w : Fin 2 → ℕ ↦ if sgNat (w 0) = 1 ∧ sgNat (w 1) = 1 then 1 else 0) :=
      inODEAlg_of_inA0 inCloteAlg_and01
    let mkAnd : ∀ {a b : (Fin 4 → ℕ) → ℕ},
        InODEAlg hasMul mode extra a → InODEAlg hasMul mode extra b →
        InODEAlg hasMul mode extra (fun w ↦ if sgNat (a w) = 1 ∧ sgNat (b w) = 1 then 1 else 0) :=
      fun ha hb ↦ inODEAlg_of_bin
        (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0) hand ha hb
    have hc12 : InODEAlg hasMul mode extra
        (fun w : Fin 4 → ℕ ↦ if 1 ≤ remFn w ∧ quotFn w ≤ kFn w then 1 else 0) := by
      have heq : (fun w : Fin 4 → ℕ ↦ if 1 ≤ remFn w ∧ quotFn w ≤ kFn w then 1 else 0) =
          fun w ↦ if sgNat (if 1 ≤ remFn w then 1 else 0) = 1 ∧
              sgNat (if quotFn w ≤ kFn w then 1 else 0) = 1 then 1 else 0 := by
        funext w; split_ifs <;> simp_all [sgNat]
      rw [heq]; exact mkAnd hc1 hc2
    have hc34 : InODEAlg hasMul mode extra
        (fun w : Fin 4 → ℕ ↦ if bitOf (w 2) (quotFn w) = 1 ∧
            bitOf (w 3) (kFn w - quotFn w) = 1 then 1 else 0) := by
      have heq : (fun w : Fin 4 → ℕ ↦ if bitOf (w 2) (quotFn w) = 1 ∧
            bitOf (w 3) (kFn w - quotFn w) = 1 then 1 else 0) =
          fun w ↦ if sgNat (bitOf (w 2) (quotFn w)) = 1 ∧
              sgNat (bitOf (w 3) (kFn w - quotFn w)) = 1 then 1 else 0 := by
        funext w
        have hba := bitOf_le_one (w 2) (quotFn w)
        have hbb := bitOf_le_one (w 3) (kFn w - quotFn w)
        interval_cases bitOf (w 2) (quotFn w) <;>
          interval_cases bitOf (w 3) (kFn w - quotFn w) <;> simp [sgNat]
      rw [heq]; exact mkAnd hc3 hc4
    have heq : H_ind = fun w : Fin 4 → ℕ ↦
        if sgNat (if 1 ≤ remFn w ∧ quotFn w ≤ kFn w then 1 else 0) = 1 ∧
           sgNat (if bitOf (w 2) (quotFn w) = 1 ∧
             bitOf (w 3) (kFn w - quotFn w) = 1 then 1 else 0) = 1
        then 1 else 0 := by
      funext w
      dsimp only [H_ind, remFn, quotFn, kFn]
      split_ifs <;> simp_all [sgNat]
    rw [heq]
    exact mkAnd hc12 hc34
  let blockFun : (Fin 3 → ℕ) → ℕ := fun v ↦
    ∑ u ∈ Finset.range (N_fn (v 1) (v 2) * 2 ^ B_fn (v 1) (v 2)),
      H_ind (Fin.cons u v)
  have hblockFun : InODEAlg hasMul mode extra blockFun := by
    let W_blk : (Fin 3 → ℕ) → ℕ := fun v ↦
      alpha (N_fn (v 1) (v 2) * 2 ^ B_fn (v 1) (v 2))
    have hW_blk : InODEAlg hasMul mode extra W_blk :=
      inODEAlg_of_bin .sub
        (inODEAlg_of_bin (op := fun x y ↦ 2 ^ (N_fn x y * 2 ^ B_fn x y))
          hBound_NP (.proj 3 1) (.proj 3 2))
        (.constOne 3)
    have hsum := inODEAlg_iterSum_le1 hmode W_blk H_ind hW_blk hH_ind (fun w ↦ by
      dsimp [H_ind]; split_ifs <;> omega)
    have heq : blockFun = fun v ↦ ∑ u ∈ Finset.range (binLen (W_blk v)), H_ind (Fin.cons u v) := by
      funext v; dsimp only [blockFun, W_blk]; rw [binLen_alpha]
    rw [heq]
    exact hsum
  -- Prove that for `q ≤ N`, `blockFun (q, x, y) = ∑_{d < B} s_{q*B + d} * 2^d` and `< 2^(2B)`.
  let sCoeff : ℕ → ℕ → ℕ → ℕ := fun x y k ↦
    ∑ i ∈ Finset.range (N_fn x y),
      if i ≤ k ∧ bitOf x i = 1 ∧ bitOf y (k - i) = 1 then 1 else 0
  have hblock_eval : ∀ q x y, q ≤ N_fn x y →
      blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) =
        ∑ d ∈ Finset.range (B_fn x y), sCoeff x y (q * B_fn x y + d) * 2 ^ d := by
    intro q x y hqN
    dsimp only [blockFun, H_ind]
    have hc1 : (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim)) : Fin 3 → ℕ) 1 = x := rfl
    have hc2 : (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim)) : Fin 3 → ℕ) 2 = y := rfl
    rw [hc1, hc2]
    change (∑ u ∈ Finset.range (N_fn x y * 2 ^ B_fn x y),
      (if 1 ≤ u % 2 ^ B_fn x y ∧
          u / 2 ^ B_fn x y ≤ min q (N_fn x y) * B_fn x y + (binLen (u % 2 ^ B_fn x y) - 1) ∧
          bitOf x (u / 2 ^ B_fn x y) = 1 ∧
          bitOf y (min q (N_fn x y) * B_fn x y + (binLen (u % 2 ^ B_fn x y) - 1) -
            u / 2 ^ B_fn x y) = 1 then 1 else 0)) = _
    simp_rw [min_eq_left hqN]
    set N := N_fn x y
    set B := B_fn x y
    have hPpos : 0 < 2 ^ B := Nat.two_pow_pos B
    have hsplit : ∑ u ∈ Finset.range (N * 2 ^ B),
        (if 1 ≤ u % 2 ^ B ∧ u / 2 ^ B ≤ q * B + (binLen (u % 2 ^ B) - 1) ∧
            bitOf x (u / 2 ^ B) = 1 ∧
            bitOf y (q * B + (binLen (u % 2 ^ B) - 1) - u / 2 ^ B) = 1
         then 1 else 0) =
        ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ B),
          (if 1 ≤ m ∧ i ≤ q * B + (binLen m - 1) ∧
              bitOf x i = 1 ∧ bitOf y (q * B + (binLen m - 1) - i) = 1
           then 1 else 0) := by
      have heqv : Finset.range (N * 2 ^ B) =
          (Finset.range N ×ˢ Finset.range (2 ^ B)).image (fun p ↦ p.1 * 2 ^ B + p.2) := by
        ext u
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
        constructor
        · intro hu
          refine ⟨u / 2 ^ B, u % 2 ^ B, ⟨?_, Nat.mod_lt _ hPpos⟩, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          · rw [mul_comm (u / 2 ^ B)]; exact Nat.div_add_mod u (2 ^ B)
        · rintro ⟨i, m, ⟨hi, hm⟩, rfl⟩
          nlinarith [show i + 1 ≤ N from hi]
      have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * 2 ^ B + p.2)
          (Finset.range N ×ˢ Finset.range (2 ^ B) : Finset (ℕ × ℕ)) := by
        intro ⟨i₁, m₁⟩ h₁ ⟨i₂, m₂⟩ h₂ heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
        dsimp only at heq
        have hq : (m₁ + 2 ^ B * i₁) / 2 ^ B = (m₂ + 2 ^ B * i₂) / 2 ^ B := by
          have heq' : m₁ + 2 ^ B * i₁ = m₂ + 2 ^ B * i₂ := by linarith
          rw [heq']
        have hr : (m₁ + 2 ^ B * i₁) % 2 ^ B = (m₂ + 2 ^ B * i₂) % 2 ^ B := by
          have heq' : m₁ + 2 ^ B * i₁ = m₂ + 2 ^ B * i₂ := by linarith
          rw [heq']
        rw [Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt h₁.2, zero_add,
            Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt h₂.2, zero_add] at hq
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁.2,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₂.2] at hr
        exact Prod.ext hq hr
      rw [heqv, Finset.sum_image (fun p₁ h₁ p₂ h₂ ↦ hinj h₁ h₂), Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < 2 ^ B := Finset.mem_range.mp hm
      dsimp only
      rw [mul_comm i (2 ^ B), Nat.mul_add_div hPpos, Nat.div_eq_of_lt hm', add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hm']
    rw [hsplit]
    have hsplit_m : ∀ i, ∑ m ∈ Finset.range (2 ^ B),
        (if 1 ≤ m ∧ i ≤ q * B + (binLen m - 1) ∧
            bitOf x i = 1 ∧ bitOf y (q * B + (binLen m - 1) - i) = 1
         then 1 else 0) =
        ∑ d ∈ Finset.range B, 2 ^ d *
          (if i ≤ q * B + d ∧ bitOf x i = 1 ∧ bitOf y (q * B + d - i) = 1 then 1 else 0) := by
      intro i
      have hpart : ∀ (K : ℕ) (g : ℕ → ℕ),
          (∑ m ∈ Finset.Ico 1 (2 ^ K), g (binLen m - 1)) =
            ∑ d ∈ Finset.range K, 2 ^ d * g d := by
        intro K g
        induction K with
        | zero => simp
        | succ K ihK =>
          have hIco : Finset.Ico 1 (2 ^ (K + 1)) =
              Finset.Ico 1 (2 ^ K) ∪ Finset.Ico (2 ^ K) (2 ^ (K + 1)) := by
            ext m
            simp only [Finset.mem_union, Finset.mem_Ico]
            have := Nat.one_le_two_pow (n := K)
            omega
          have hdisj : Disjoint (Finset.Ico 1 (2 ^ K)) (Finset.Ico (2 ^ K) (2 ^ (K + 1))) :=
            Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
              simp only [Finset.mem_Ico] at ha hb; omega
          rw [hIco, Finset.sum_union hdisj, ihK, Finset.sum_range_succ]
          congr 1
          have hconst : ∀ m ∈ Finset.Ico (2 ^ K) (2 ^ (K + 1)), g (binLen m - 1) = g K := by
            intro m hm
            rw [Finset.mem_Ico] at hm
            have hm_len : binLen m = K + 1 := by
              apply le_antisymm
              · rw [binLen_le_iff]; exact hm.2
              · by_contra hlt
                have hle : binLen m ≤ K := by omega
                rw [binLen_le_iff] at hle; omega
            rw [hm_len, Nat.add_sub_cancel]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.card_Ico,
            pow_succ', show 2 * 2 ^ K - 2 ^ K = 2 ^ K by omega]
      have hr_zero : ∑ m ∈ Finset.range (2 ^ B),
          (if 1 ≤ m ∧ i ≤ q * B + (binLen m - 1) ∧
              bitOf x i = 1 ∧ bitOf y (q * B + (binLen m - 1) - i) = 1
           then 1 else 0) =
          ∑ m ∈ Finset.Ico 1 (2 ^ B),
            (if i ≤ q * B + (binLen m - 1) ∧
                bitOf x i = 1 ∧ bitOf y (q * B + (binLen m - 1) - i) = 1
             then 1 else 0) := by
        have h0in : (0 : ℕ) ∈ Finset.range (2 ^ B) := Finset.mem_range.mpr hPpos
        rw [← Finset.add_sum_erase _ _ h0in]
        have h0val : (if 1 ≤ 0 ∧ i ≤ q * B + (binLen 0 - 1) ∧
            bitOf x i = 1 ∧ bitOf y (q * B + (binLen 0 - 1) - i) = 1 then 1 else 0) = 0 := by
          simp
        rw [h0val, zero_add]
        have her : (Finset.range (2 ^ B)).erase 0 = Finset.Ico 1 (2 ^ B) := by
          ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [her]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        simp [hm.1]
      rw [hr_zero]
      exact hpart B (fun d ↦ if i ≤ q * B + d ∧ bitOf x i = 1 ∧ bitOf y (q * B + d - i) = 1
        then 1 else 0)
    calc ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ B),
          (if 1 ≤ m ∧ i ≤ q * B + (binLen m - 1) ∧
              bitOf x i = 1 ∧ bitOf y (q * B + (binLen m - 1) - i) = 1
           then 1 else 0)
        = ∑ i ∈ Finset.range N, ∑ d ∈ Finset.range B, 2 ^ d *
            (if i ≤ q * B + d ∧ bitOf x i = 1 ∧ bitOf y (q * B + d - i) = 1 then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit_m i
      _ = ∑ d ∈ Finset.range B, ∑ i ∈ Finset.range N,
            (if i ≤ q * B + d ∧ bitOf x i = 1 ∧ bitOf y (q * B + d - i) = 1 then 1 else 0) *
              2 ^ d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ d ∈ Finset.range B, sCoeff x y (q * B + d) * 2 ^ d := by
          refine Finset.sum_congr rfl fun d _ ↦ (Finset.sum_mul _ _ _).symm
  have hblock_lt : ∀ q x y, q ≤ N_fn x y →
      blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) < 2 ^ (2 * B_fn x y) := by
    intro q x y hqN
    rw [hblock_eval q x y hqN]
    have hs_le : ∀ k, sCoeff x y k ≤ N_fn x y := fun k ↦ by
      dsimp only [sCoeff]
      calc ∑ i ∈ Finset.range (N_fn x y),
            (if i ≤ k ∧ bitOf x i = 1 ∧ bitOf y (k - i) = 1 then 1 else 0)
          ≤ ∑ _i ∈ Finset.range (N_fn x y), 1 :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
        _ = N_fn x y := by simp
    have hsum_le : ∑ d ∈ Finset.range (B_fn x y), sCoeff x y (q * B_fn x y + d) * 2 ^ d ≤
        N_fn x y * (2 ^ B_fn x y - 1) := by
      calc ∑ d ∈ Finset.range (B_fn x y), sCoeff x y (q * B_fn x y + d) * 2 ^ d
          ≤ ∑ d ∈ Finset.range (B_fn x y), N_fn x y * 2 ^ d :=
            Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_right _ (hs_le _)
        _ = N_fn x y * ∑ d ∈ Finset.range (B_fn x y), 2 ^ d := (Finset.mul_sum _ _ _).symm
        _ = N_fn x y * (2 ^ B_fn x y - 1) := by
            congr 1
            clear hblock_eval hs_le hqN q
            induction (B_fn x y) with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih, pow_succ']
              have := Nat.one_le_two_pow (n := k)
              omega
    have hN_lt : N_fn x y < 2 ^ B_fn x y := lt_two_pow_binLen (N_fn x y)
    have h1B : 0 < 2 ^ B_fn x y := Nat.two_pow_pos (B_fn x y)
    rw [two_mul, pow_add]
    calc ∑ d ∈ Finset.range (B_fn x y), sCoeff x y (q * B_fn x y + d) * 2 ^ d
        ≤ N_fn x y * (2 ^ B_fn x y - 1) := hsum_le
      _ ≤ N_fn x y * 2 ^ B_fn x y := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < 2 ^ B_fn x y * 2 ^ B_fn x y := Nat.mul_lt_mul_of_pos_right hN_lt h1B
  have hEO_build : ∀ b : ℕ, InODEAlg hasMul mode extra (fun v : Fin 2 → ℕ ↦
      ∑ r ∈ Finset.range ((N_fn (v 0) (v 1) + 1) * B_fn (v 0) (v 1)),
        (if ∃ q < N_fn (v 0) (v 1),
          sgNat (if q % 2 = b ∧ q * B_fn (v 0) (v 1) ≤ r ∧
              r < q * B_fn (v 0) (v 1) + 2 * B_fn (v 0) (v 1) ∧
              bitOf (blockFun (Fin.cons q v)) (r - q * B_fn (v 0) (v 1)) = 1
            then 1 else 0) = 1
         then 1 else 0) * 2 ^ r) := by
    intro b
    let W_EO : (Fin 2 → ℕ) → ℕ := fun v ↦
      alpha ((N_fn (v 0) (v 1) + 1) * B_fn (v 0) (v 1))
    have hW_EO : InODEAlg hasMul mode extra W_EO := by
      have hheq : W_EO = fun v ↦ smash (s1 (alpha (N_fn (v 0) (v 1))))
          (alpha (B_fn (v 0) (v 1))) - 1 := by
        funext v
        dsimp only [W_EO, smash, s1]
        have hl1 : binLen (2 * alpha (N_fn (v 0) (v 1)) + 1) = N_fn (v 0) (v 1) + 1 := by
          rw [binLen_s1, binLen_alpha]
        rw [hl1, binLen_alpha]; rfl
      rw [hheq]
      exact inODEAlg_of_bin .sub
        (inODEAlg_of_bin inODEAlg_smash
          (inODEAlg_of_un inODEAlg_s1 (inODEAlg_of_bin .sub hPow2_N (.constOne 2)))
          (inODEAlg_of_bin .sub hPow2_B (.constOne 2)))
        (.constOne 2)
    let P_EO : ℕ → (Fin 2 → ℕ) → ℕ := fun r v ↦
      if ∃ q < N_fn (v 0) (v 1),
        sgNat (if q % 2 = b ∧ q * B_fn (v 0) (v 1) ≤ r ∧
            r < q * B_fn (v 0) (v 1) + 2 * B_fn (v 0) (v 1) ∧
            bitOf (blockFun (Fin.cons q v)) (r - q * B_fn (v 0) (v 1)) = 1
          then 1 else 0) = 1
      then 1 else 0
    have hP_EO : InODEAlg hasMul mode extra
        (fun w : Fin 3 → ℕ ↦ P_EO (binLen (w 0)) (Fin.tail w)) := by
      let Q : ℕ → (Fin 3 → ℕ) → ℕ := fun q w ↦
        let r := binLen (w 0)
        let x := w 1
        let y := w 2
        if q % 2 = b ∧ min q (N_fn x y) * B_fn x y ≤ r ∧
            r < min q (N_fn x y) * B_fn x y + 2 * B_fn x y ∧
            bitOf (blockFun (Fin.cons q (Fin.tail w))) (r - min q (N_fn x y) * B_fn x y) = 1
        then 1 else 0
      have hQ : InODEAlg hasMul mode extra (fun z : Fin 4 → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) := by
        let qFn : (Fin 4 → ℕ) → ℕ := fun z ↦ binLen (z 0)
        let rFn : (Fin 4 → ℕ) → ℕ := fun z ↦ binLen (z 1)
        let qbFn : (Fin 4 → ℕ) → ℕ := fun z ↦ min (qFn z) (N_fn (z 2) (z 3)) * B_fn (z 2) (z 3)
        let BF : (Fin 4 → ℕ) → ℕ := fun z ↦ B_fn (z 2) (z 3)
        have hqFn : InODEAlg hasMul mode extra qFn := inODEAlg_of_un .binLen (.proj 4 0)
        have hrFn : InODEAlg hasMul mode extra rFn := inODEAlg_of_un .binLen (.proj 4 1)
        have hqb : InODEAlg hasMul mode extra qbFn :=
          inODEAlg_of_ter (op := fun q x y ↦ min q (N_fn x y) * B_fn x y)
            hqB hqFn (.proj 4 2) (.proj 4 3)
        have hBF : InODEAlg hasMul mode extra BF :=
          inODEAlg_of_un .binLen (inODEAlg_of_bin (op := N_fn) hN_len (.proj 4 2) (.proj 4 3))
        have hc1 : InODEAlg hasMul mode extra
            (fun z : Fin 4 → ℕ ↦ if qFn z % 2 = b then 1 else 0) :=
          inODEAlg_of_eqNat
            (inODEAlg_of_un (op := fun x ↦ x % 2) inODEAlg_mod2 hqFn) (inODEAlg_const 4 b)
        have hc2 : InODEAlg hasMul mode extra
            (fun z : Fin 4 → ℕ ↦ if qbFn z ≤ rFn z then 1 else 0) :=
          inODEAlg_of_leNat hqb hrFn
        have hc3 : InODEAlg hasMul mode extra
            (fun z : Fin 4 → ℕ ↦ if rFn z < qbFn z + (BF z + BF z) then 1 else 0) :=
          inODEAlg_of_ltNat hrFn (inODEAlg_of_bin .add hqb (inODEAlg_of_bin .add hBF hBF))
        have hblk : InODEAlg hasMul mode extra
            (fun z : Fin 4 → ℕ ↦ blockFun (Fin.cons (qFn z) (Fin.tail (Fin.tail z)))) := by
          have heq_b : (fun z : Fin 4 → ℕ ↦ blockFun (Fin.cons (qFn z) (Fin.tail (Fin.tail z)))) =
              fun z ↦
                blockFun (Fin.cons (qFn z) (Fin.cons (z 2) (Fin.cons (z 3) finZeroElim))) := by
            funext z; congr 1; funext i; fin_cases i <;> rfl
          rw [heq_b]
          exact inODEAlg_of_ter
            (op := fun q x y ↦ blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))))
            hblockFun hqFn (.proj 4 2) (.proj 4 3)
        have hc4 : InODEAlg hasMul mode extra (fun z : Fin 4 → ℕ ↦
            bitOf (blockFun (Fin.cons (qFn z) (Fin.tail (Fin.tail z)))) (rFn z - qbFn z)) :=
          inODEAlg_of_bin inODEAlg_bitOf hblk (inODEAlg_of_bin .sub hrFn hqb)
        have hand : InODEAlg hasMul mode extra
            (fun w : Fin 2 → ℕ ↦ if sgNat (w 0) = 1 ∧ sgNat (w 1) = 1 then 1 else 0) :=
          inODEAlg_of_inA0 inCloteAlg_and01
        let mkAnd4 : ∀ {a b' : (Fin 4 → ℕ) → ℕ},
            InODEAlg hasMul mode extra a → InODEAlg hasMul mode extra b' →
            InODEAlg hasMul mode extra
              (fun w ↦ if sgNat (a w) = 1 ∧ sgNat (b' w) = 1 then 1 else 0) :=
          fun ha hb ↦ inODEAlg_of_bin
            (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0) hand ha hb
        have heq_Q : (fun z : Fin 4 → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) = fun z ↦
            if sgNat (if sgNat (if qFn z % 2 = b then 1 else 0) = 1 ∧
                sgNat (if qbFn z ≤ rFn z then 1 else 0) = 1 then 1 else 0) = 1 ∧
               sgNat (if sgNat (if rFn z < qbFn z + (BF z + BF z) then 1 else 0) = 1 ∧
                sgNat (bitOf (blockFun (Fin.cons (qFn z) (Fin.tail (Fin.tail z))))
                  (rFn z - qbFn z)) = 1 then 1 else 0) = 1
            then 1 else 0 := by
          funext z
          dsimp only [Q, qFn, rFn, qbFn, BF]
          have h0 : Fin.tail z 0 = z 1 := rfl
          have h1 : Fin.tail z 1 = z 2 := rfl
          have h2 : Fin.tail z 2 = z 3 := rfl
          rw [h0, h1, h2]
          have h2b : 2 * B_fn (z 2) (z 3) = B_fn (z 2) (z 3) + B_fn (z 2) (z 3) := two_mul _
          rw [h2b]
          have hb4_le : bitOf (blockFun (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z))))
              (binLen (z 1) - min (binLen (z 0)) (N_fn (z 2) (z 3)) * B_fn (z 2) (z 3)) ≤ 1 :=
            bitOf_le_one _ _
          by_cases c1 : binLen (z 0) % 2 = b <;>
            by_cases c2 : min (binLen (z 0)) (N_fn (z 2) (z 3)) * B_fn (z 2) (z 3) ≤
              binLen (z 1) <;>
            by_cases c3 : binLen (z 1) <
              min (binLen (z 0)) (N_fn (z 2) (z 3)) * B_fn (z 2) (z 3) +
                (B_fn (z 2) (z 3) + B_fn (z 2) (z 3)) <;>
            interval_cases hb4 : bitOf (blockFun (Fin.cons (binLen (z 0))
                (Fin.tail (Fin.tail z))))
              (binLen (z 1) - min (binLen (z 0)) (N_fn (z 2) (z 3)) * B_fn (z 2) (z 3)) <;>
            simp [c1, c2, c3, sgNat]
        rw [heq_Q]
        exact mkAnd4 (mkAnd4 hc1 hc2) (mkAnd4 hc3 hc4)
      let W_q : (Fin 3 → ℕ) → ℕ := fun w ↦ alpha (N_fn (w 1) (w 2))
      have hW_q : InODEAlg hasMul mode extra W_q :=
        inODEAlg_of_bin .sub
          (inODEAlg_of_bin (op := fun a b ↦ 2 ^ N_fn a b) hPow2_N (.proj 3 1) (.proj 3 2))
          (.constOne 3)
      have hex := inODEAlg_exists_lt_binLen W_q Q hW_q hQ
      have heq_p : (fun w : Fin 3 → ℕ ↦ P_EO (binLen (w 0)) (Fin.tail w)) =
          fun (w : Fin 3 → ℕ) ↦ if ∃ u < binLen (W_q w), sgNat (Q u w) = 1 then 1 else 0 := by
        funext w
        dsimp only [P_EO, Q, W_q]
        rw [binLen_alpha]
        have h1 : Fin.tail w 0 = w 1 := rfl
        have h2 : Fin.tail w 1 = w 2 := rfl
        rw [h1, h2]
        congr 1
        refine propext (exists_congr fun q ↦ and_congr_right fun hq ↦ ?_)
        have hminq : min q (N_fn (w 1) (w 2)) = q := min_eq_left (le_of_lt hq)
        simp_rw [hminq]
      rw [heq_p]
      exact hex
    have hba := inODEAlg_bitAssemble W_EO P_EO hW_EO hP_EO
      (fun _ _ ↦ by dsimp [P_EO]; split_ifs <;> omega)
    have heq_eo : (fun v : Fin 2 → ℕ ↦
        ∑ r ∈ Finset.range ((N_fn (v 0) (v 1) + 1) * B_fn (v 0) (v 1)),
          (if ∃ q < N_fn (v 0) (v 1),
            sgNat (if q % 2 = b ∧ q * B_fn (v 0) (v 1) ≤ r ∧
                r < q * B_fn (v 0) (v 1) + 2 * B_fn (v 0) (v 1) ∧
                bitOf (blockFun (Fin.cons q v)) (r - q * B_fn (v 0) (v 1)) = 1
              then 1 else 0) = 1
           then 1 else 0) * 2 ^ r) =
        fun v ↦ ∑ r ∈ Finset.range (binLen (W_EO v)), P_EO r v * 2 ^ r := by
      funext v; dsimp only [W_EO, P_EO]; rw [binLen_alpha]
    rw [heq_eo]; exact hba
  have heq_mul : (fun v : Fin 2 → ℕ ↦ v 0 * v 1) = fun (v : Fin 2 → ℕ) ↦
      (∑ r ∈ Finset.range ((N_fn (v 0) (v 1) + 1) * B_fn (v 0) (v 1)),
        (if ∃ q < N_fn (v 0) (v 1),
          sgNat (if q % 2 = 0 ∧ q * B_fn (v 0) (v 1) ≤ r ∧
              r < q * B_fn (v 0) (v 1) + 2 * B_fn (v 0) (v 1) ∧
              bitOf (blockFun (Fin.cons q v)) (r - q * B_fn (v 0) (v 1)) = 1
            then 1 else 0) = 1
         then 1 else 0) * 2 ^ r) +
      (∑ r ∈ Finset.range ((N_fn (v 0) (v 1) + 1) * B_fn (v 0) (v 1)),
        (if ∃ q < N_fn (v 0) (v 1),
          sgNat (if q % 2 = 1 ∧ q * B_fn (v 0) (v 1) ≤ r ∧
              r < q * B_fn (v 0) (v 1) + 2 * B_fn (v 0) (v 1) ∧
              bitOf (blockFun (Fin.cons q v)) (r - q * B_fn (v 0) (v 1)) = 1
            then 1 else 0) = 1
         then 1 else 0) * 2 ^ r) := by
    funext v
    have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) finZeroElim) := by
      funext i; fin_cases i <;> rfl
    set x := v 0
    set y := v 1
    set N := N_fn x y
    set B := B_fn x y
    have hBpos : 1 ≤ B := binLen_pos_iff.mpr (by dsimp [N, N_fn]; omega)
    have hxN : binLen x ≤ N := by dsimp [N, N_fn]; omega
    have hyN : binLen y ≤ N := by dsimp [N, N_fn]; omega
    have hNB : N ≤ N * B := Nat.le_mul_of_pos_right N hBpos
    have hxy_blocks : x * y = ∑ q ∈ Finset.range N,
        blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B) := by
      have hxsum := sum_bitOf_mul_two_pow x
      have hysum := sum_bitOf_mul_two_pow y
      have hprod : x * y = ∑ i ∈ Finset.range (binLen x), ∑ j ∈ Finset.range (binLen y),
          bitOf x i * bitOf y j * 2 ^ (i + j) := by
        conv_lhs => rw [← hxsum, ← hysum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      have hprod_k : x * y = ∑ k ∈ Finset.range (N * B), sCoeff x y k * 2 ^ k := by
        rw [hprod]
        have hstep : ∀ i ∈ Finset.range (binLen x),
            (∑ j ∈ Finset.range (binLen y), bitOf x i * bitOf y j * 2 ^ (i + j)) =
            ∑ k ∈ Finset.range (N * B),
              (if i ≤ k ∧ bitOf x i = 1 ∧ bitOf y (k - i) = 1 then 1 else 0) * 2 ^ k := by
          intro i hi
          have hi' : i < binLen x := Finset.mem_range.mp hi
          have hbx01 := bitOf_le_one x i
          interval_cases hbx : bitOf x i
          · simp
          · simp only [one_mul, true_and]
            have hsub : ∑ j ∈ Finset.range (binLen y), bitOf y j * 2 ^ (i + j) =
                ∑ k ∈ Finset.range (N * B),
                  (if i ≤ k ∧ bitOf y (k - i) = 1 then 1 else 0) * 2 ^ k := by
              have hsub0 : ∑ j ∈ Finset.range (binLen y), bitOf y j * 2 ^ (i + j) =
                  ∑ k ∈ Finset.Ico i (i + binLen y),
                    (if i ≤ k ∧ bitOf y (k - i) = 1 then 1 else 0) * 2 ^ k := by
                refine Finset.sum_bij (fun j _ ↦ i + j) ?_ ?_ ?_ ?_
                · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
                · intro a _ b _ hab; omega
                · intro k hk; rw [Finset.mem_Ico] at hk
                  exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j _
                  have hby01 := bitOf_le_one y j
                  rw [Nat.add_sub_cancel_left]
                  interval_cases hby : bitOf y j <;> simp
              rw [hsub0]
              refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hnot ↦ ?_)
              · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]
                have : i + binLen y < N := by dsimp [N, N_fn]; omega
                omega
              · rw [Finset.mem_Ico, not_and_or] at hnot
                rcases hnot with hik | hky
                · have : ¬(i ≤ k) := by omega
                  simp [this]
                · have hge : binLen y ≤ k - i := by omega
                  simp [bitOf_eq_zero_of_ge hge]
            exact hsub
        rw [Finset.sum_congr rfl hstep]
        have hext : ∑ i ∈ Finset.range (binLen x), ∑ k ∈ Finset.range (N * B),
              (if i ≤ k ∧ bitOf x i = 1 ∧ bitOf y (k - i) = 1 then 1 else 0) * 2 ^ k =
            ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N * B),
              (if i ≤ k ∧ bitOf x i = 1 ∧ bitOf y (k - i) = 1 then 1 else 0) * 2 ^ k := by
          refine Finset.sum_subset (Finset.range_mono hxN) fun i _ hni ↦ ?_
          rw [Finset.mem_range] at hni
          exact Finset.sum_eq_zero fun k _ ↦ by simp [bitOf_eq_zero_of_ge (by omega : binLen x ≤ i)]
        rw [hext, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [sCoeff]
        rw [Finset.sum_mul]
      rw [hprod_k, sum_range_block_split N B (fun k ↦ sCoeff x y k * 2 ^ k)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [hblock_eval q x y (le_of_lt (Finset.mem_range.mp hq)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [pow_add]; ring
    have heval_parity : ∀ b : ℕ, b < 2 →
        (∑ r ∈ Finset.range ((N + 1) * B),
          (if ∃ q < N, sgNat (if q % 2 = b ∧ q * B ≤ r ∧ r < q * B + 2 * B ∧
              bitOf (blockFun (Fin.cons q v)) (r - q * B) = 1 then 1 else 0) = 1
            then 1 else 0) * 2 ^ r) =
        ∑ q ∈ (Finset.range N).filter (fun q ↦ q % 2 = b),
          blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B) := by
      intro b hb2
      let S := (Finset.range N).filter (fun q ↦ q % 2 = b)
      let I : ℕ → Finset ℕ := fun q ↦ Finset.Ico (q * B) (q * B + 2 * B)
      have hI_sub : ∀ q ∈ S, I q ⊆ Finset.range ((N + 1) * B) := by
        intro q hq r hr
        rw [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_Ico] at hr
        rw [Finset.mem_range]
        nlinarith [show q + 1 ≤ N from hq.1]
      have hI_disj : (S : Set ℕ).PairwiseDisjoint I := by
        intro q₁ hq₁ q₂ hq₂ hne
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        rw [Finset.mem_Ico] at hr₁ hr₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h2le : q₁ + 2 ≤ q₂ := by omega
          nlinarith
        · have h2le : q₂ + 2 ≤ q₁ := by omega
          nlinarith
      let g_r : ℕ → ℕ := fun r ↦
        (if ∃ q < N, sgNat (if q % 2 = b ∧ q * B ≤ r ∧ r < q * B + 2 * B ∧
            bitOf (blockFun (Fin.cons q v)) (r - q * B) = 1 then 1 else 0) = 1
          then 1 else 0) * 2 ^ r
      have hrhs : ∑ q ∈ S,
          blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B) =
          ∑ q ∈ S, ∑ r ∈ I q, g_r r := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqF := Finset.mem_filter.mp hq
        have hqN_lt : q < N := Finset.mem_range.mp hqF.1
        have hqb : q % 2 = b := hqF.2
        have hqN : q ≤ N := le_of_lt hqN_lt
        have hbl : binLen (blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim)))) ≤
          2 * B := by
          rw [binLen_le_iff]; exact hblock_lt q x y hqN
        have hsum_blk : ∑ d ∈ Finset.range (2 * B),
            bitOf (blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim)))) d * 2 ^ d =
            blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) := by
          have hsub_eq := Finset.sum_subset (Finset.range_mono hbl)
            (f := fun d ↦
              bitOf (blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim)))) d * 2 ^ d)
            (fun d _ hd_not ↦ by
              rw [Finset.mem_range] at hd_not
              rw [bitOf_eq_zero_of_ge (by omega), zero_mul])
          rw [← hsub_eq, sum_bitOf_mul_two_pow]
        have hstep1 : blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B) =
            ∑ r ∈ I q, bitOf (blockFun (Fin.cons q v)) (r - q * B) * 2 ^ r := by
          rw [← hsum_blk, Finset.sum_mul]
          refine Finset.sum_bij (fun d _ ↦ q * B + d) ?_ ?_ ?_ ?_
          · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Ico]; omega
          · intro a _ b _ hab; omega
          · intro r hr; rw [Finset.mem_Ico] at hr
            exact ⟨r - q * B, Finset.mem_range.mpr (by omega), by omega⟩
          · intro d _
            rw [Nat.add_sub_cancel_left, ← hv_eq, pow_add]; ring
        rw [hstep1]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        dsimp only [g_r]
        congr 1
        have hbit01 := bitOf_le_one (blockFun (Fin.cons q v)) (r - q * B)
        interval_cases hbit : bitOf (blockFun (Fin.cons q v)) (r - q * B)
        · have hno : ¬∃ q' < N, sgNat (if q' % 2 = b ∧ q' * B ≤ r ∧ r < q' * B + 2 * B ∧
              bitOf (blockFun (Fin.cons q' v)) (r - q' * B) = 1 then 1 else 0) = 1 := by
            rintro ⟨q', hq'N, hsg⟩
            by_cases hc : q' % 2 = b ∧ q' * B ≤ r ∧ r < q' * B + 2 * B ∧
                bitOf (blockFun (Fin.cons q' v)) (r - q' * B) = 1
            · have hq'S : q' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq'N, hc.1⟩
              have hrIq' : r ∈ I q' := Finset.mem_Ico.mpr ⟨hc.2.1, hc.2.2.1⟩
              have hqeq : q' = q := by
                by_contra hne
                exact Finset.disjoint_left.mp (hI_disj hq'S hq hne) hrIq' (Finset.mem_Ico.mpr hr)
              subst hqeq; omega
            · simp [hc, sgNat] at hsg
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h hno).symm
        · have hyes : ∃ q' < N, sgNat (if q' % 2 = b ∧ q' * B ≤ r ∧ r < q' * B + 2 * B ∧
              bitOf (blockFun (Fin.cons q' v)) (r - q' * B) = 1 then 1 else 0) = 1 :=
            ⟨q, hqN_lt, by simp [hqb, hr.1, hr.2, hbit, sgNat]⟩
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hyes h).symm
      rw [hrhs, ← Finset.sum_biUnion hI_disj]
      symm
      refine Finset.sum_subset (Finset.biUnion_subset.mpr hI_sub) fun r _ hr_not ↦ ?_
      dsimp only [g_r]
      have hno : ¬∃ q < N, sgNat (if q % 2 = b ∧ q * B ≤ r ∧ r < q * B + 2 * B ∧
          bitOf (blockFun (Fin.cons q v)) (r - q * B) = 1 then 1 else 0) = 1 := by
        rintro ⟨q, hqN, hsg⟩
        by_cases hc : q % 2 = b ∧ q * B ≤ r ∧ r < q * B + 2 * B ∧
            bitOf (blockFun (Fin.cons q v)) (r - q * B) = 1
        · exact hr_not (Finset.mem_biUnion.mpr
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hc.1⟩,
             Finset.mem_Ico.mpr ⟨hc.2.1, hc.2.2.1⟩⟩)
        · simp [hc, sgNat] at hsg
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno, zero_mul]
    rw [heval_parity 0 (by omega), heval_parity 1 (by omega)]
    have hsplit_eo :
        (∑ q ∈ (Finset.range N).filter (fun q ↦ q % 2 = 0),
          blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B)) +
        (∑ q ∈ (Finset.range N).filter (fun q ↦ q % 2 = 1),
          blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B)) =
        ∑ q ∈ Finset.range N,
          blockFun (Fin.cons q (Fin.cons x (Fin.cons y finZeroElim))) * 2 ^ (q * B) := by
      have hfil : (Finset.range N).filter (fun q ↦ q % 2 = 1) =
          (Finset.range N).filter (fun q ↦ ¬q % 2 = 0) := by
        ext q; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1,
          by omega⟩
      rw [hfil]
      exact Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun q ↦ q % 2 = 0) _
    rw [hsplit_eo, ← hxy_blocks]
  rw [heq_mul]
  exact inODEAlg_of_bin .add (hEO_build 0) (hEO_build 1)

/-- `TC₀ ⊆ TCDL*` (Theorem 22 / Section 3.3). -/
theorem inTCDLStar_of_inTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTC0 f) : InTCDLStar f := by
  induction hf with
  | constZero p => exact .constZero p
  | proj p i => exact .proj p i
  | s0 => exact inODEAlg_s0
  | s1 => exact inODEAlg_s1
  | binLen => exact .binLen
  | bitOf => exact inODEAlg_bitOf
  | smash => exact inODEAlg_smash
  | mul _ => exact inODEAlg_mul_of_star (Or.inl rfl)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ hh0 hh1 ihg ih0 ih1 => exact inODEAlg_crn ihg ih0 ih1 hh0 hh1

/-- `TC₀ ⊆ TCDL₁*` (Corollary 26 inclusion). -/
theorem inTCDL1Star_of_inTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTC0 f) : InTCDL1Star f := by
  induction hf with
  | constZero p => exact .constZero p
  | proj p i => exact .proj p i
  | s0 => exact inODEAlg_s0
  | s1 => exact inODEAlg_s1
  | binLen => exact .binLen
  | bitOf => exact inODEAlg_bitOf
  | smash => exact inODEAlg_smash
  | mul _ => exact inODEAlg_mul_of_star (Or.inr rfl)
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | crn _ _ _ hh0 hh1 ihg ih0 ih1 => exact inODEAlg_crn ihg ih0 ih1 hh0 hh1

end Papers.lipics_mfcs_2024_10
