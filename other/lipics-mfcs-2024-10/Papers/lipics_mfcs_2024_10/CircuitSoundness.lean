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

public import «Papers».lipics_mfcs_2024_10.CircuitODE2Uniform
public import «Papers».lipics_mfcs_2024_10.DirectCompleteness
public import «Papers».lipics_mfcs_2024_10.DlogtimeCircuitTM

import «Papers».lipics_mfcs_2024_10.CircuitArith
import «Papers».lipics_mfcs_2024_10.CircuitComp
import «Papers».lipics_mfcs_2024_10.CircuitODE3
import «Papers».lipics_mfcs_2024_10.CircuitSimulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Soundness for `ACDL`, `TCDL*`, and Non-Uniform Oracle Algebras (Remark 30)

Establishes the soundness inclusions of the paper's discrete-ODE algebras into Dlogtime-uniform and
non-uniform `FAC⁰` and `FTC⁰` (bridging through the Barrington–Immerman–Straubing equivalence):
- `inFAC0_of_inACDL`: `ACDL ⊆ FAC⁰` (soundness half of Theorem 18)
- `inFTC0_lengthODE2Star`: closure of `FTC⁰` under unrestricted `ℓ-ODE₂*`
- `inFTC0_of_inTCDLStar`: `TCDL* ⊆ FTC⁰` (soundness half of Theorem 22 / Corollary 26)
- `inNonUniformFAC0_of_inACDLWith` and `inNonUniformFTC0_of_inTCDLWith` (Remark 30):
  every function in `ACDL_C` (resp. `TCDL_C`) for a circuit family `C` belongs to
  non-uniform `FAC⁰` (resp. non-uniform `FTC⁰`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Part 0: Dlogtime-Uniform Closure Bridges via Barrington–Immerman–Straubing -/

theorem inFAC0_constZero (p : ℕ) : InFAC0 (fun (_ : Fin p → ℕ) ↦ 0) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_constZero p)

theorem inFAC0_constOne (p : ℕ) : InFAC0 (fun (_ : Fin p → ℕ) ↦ 1) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_constOne p)

theorem inFAC0_proj (p : ℕ) (i : Fin p) : InFAC0 (fun v : Fin p → ℕ ↦ v i) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_proj p i)

theorem inFAC0_div2 : InFAC0 (fun v : Fin 1 → ℕ ↦ div2 (v 0)) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_div2

theorem inFAC0_sg : InFAC0 (fun v : Fin 1 → ℕ ↦ sgNat (v 0)) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_sg

theorem inFAC0_binLen : InFAC0 (fun v : Fin 1 → ℕ ↦ binLen (v 0)) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_binLen

theorem inFAC0_add : InFAC0 (fun v : Fin 2 → ℕ ↦ v 0 + v 1) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_add

theorem inFAC0_sub : InFAC0 (fun v : Fin 2 → ℕ ↦ v 0 - v 1) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_sub

theorem inFAC0_ifFn : InFAC0 (fun v : Fin 3 → ℕ ↦ if v 0 = 0 then v 1 else v 2) :=
  inFAC0_of_inFOUniformFAC0 inFOUniformFAC0_ifFn

theorem inFTC0_bcount : InFTC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  inFTC0_of_inFOUniformFTC0 inFOUniformFTC0_bcount

theorem inFAC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InFAC0 f) (hgs : ∀ i, InFAC0 (gs i)) :
    InFAC0 (fun v ↦ f (fun i ↦ gs i v)) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_comp ((inFAC0_iff_inFOUniformFAC0 f).mp hf)
    (fun i ↦ (inFAC0_iff_inFOUniformFAC0 (gs i)).mp (hgs i)))

theorem inFTC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InFTC0 f) (hgs : ∀ i, InFTC0 (gs i)) :
    InFTC0 (fun v ↦ f (fun i ↦ gs i v)) :=
  inFTC0_of_inFOUniformFTC0 (inFOUniformFTC0_comp ((inFTC0_iff_inFOUniformFTC0 f).mp hf)
    (fun i ↦ (inFTC0_iff_inFOUniformFTC0 (gs i)).mp (hgs i)))

theorem inFAC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFAC0 g) (hkf : InFAC0 k) (hhf : InFAC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InFAC0 (lengthODE2 g k h) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_lengthODE2
    ((inFAC0_iff_inFOUniformFAC0 g).mp hg) ((inFAC0_iff_inFOUniformFAC0 k).mp hkf)
    ((inFAC0_iff_inFOUniformFAC0 h).mp hhf) hh hk)

theorem inFAC0_lengthODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFAC0 g) (hhf : InFAC0 h) (hh : ∀ v, h v ≤ 1) :
    InFAC0 (lengthODE1 g h) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_lengthODE1
    ((inFAC0_iff_inFOUniformFAC0 g).mp hg) ((inFAC0_iff_inFOUniformFAC0 h).mp hhf) hh)

theorem inFTC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFTC0 g) (hkf : InFTC0 k) (hhf : InFTC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InFTC0 (lengthODE2 g k h) :=
  inFTC0_of_inFOUniformFTC0 (inFOUniformFTC0_lengthODE2
    ((inFTC0_iff_inFOUniformFTC0 g).mp hg) ((inFTC0_iff_inFOUniformFTC0 k).mp hkf)
    ((inFTC0_iff_inFOUniformFTC0 h).mp hhf) hh hk)

theorem inFAC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InFAC0 g) :
    InFAC0 (lengthODE3 g) :=
  inFAC0_of_inFOUniformFAC0 (inFOUniformFAC0_lengthODE3 ((inFAC0_iff_inFOUniformFAC0 g).mp hg))

theorem inFTC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InFTC0 g) :
    InFTC0 (lengthODE3 g) :=
  inFTC0_of_inFOUniformFTC0 (inFOUniformFTC0_lengthODE3 ((inFTC0_iff_inFOUniformFTC0 g).mp hg))

/-! ### Part 1: Soundness of `ACDL` in Uniform `FAC⁰` -/

/-- Soundness half of **Theorem 18**: every function in `ACDL` belongs to Dlogtime-uniform `FAC⁰`.
-/
theorem inFAC0_of_inACDL {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InACDL f) : InFAC0 f := by
  induction hf with
  | constZero p => exact inFAC0_constZero p
  | constOne p => exact inFAC0_constOne p
  | proj p i => exact inFAC0_proj p i
  | binLen => exact inFAC0_binLen
  | add => exact inFAC0_add
  | sub => exact inFAC0_sub
  | div2 => exact inFAC0_div2
  | sg => exact inFAC0_sg
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn hf => cases hf
  | comp _ _ ihf ihg => exact inFAC0_comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh hk ihg ihk ihh => exact inFAC0_lengthODE2 ihg ihk ihh hh hk
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inFAC0_lengthODE3 ihg

/-! ### Part 2: `ℓ-ODE₂*` Closure and Soundness of `TCDL*` in Uniform `FTC⁰` -/

/-- Population count of `lengthODE2 0 1 h (x, y)` equals `∑_{u < ℓ(x)} h(α(u), y)`. -/
theorem bcount_lengthODE2_one {p : ℕ} {h : (Fin (p + 1) → ℕ) → ℕ} (hh : ∀ v, h v ≤ 1)
    (x : ℕ) (y : Fin p → ℕ) :
    bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h (Fin.cons x y)) =
      ∑ u ∈ Finset.range (binLen x), h (Fin.cons (alpha u) y) := by
  set R := lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h (Fin.cons x y)
  have hbit : ∀ t, bitOf R t = 1 ↔
      ∃ u < binLen x, t + (u + 1) = binLen x ∧ h (Fin.cons (alpha u) y) = 1 := by
    intro t
    have hb := bitOf_lengthODE2 (g := fun _ ↦ 0) (k := fun _ ↦ 1) (h := h)
      hh (fun _ _ _ ↦ Nat.one_ne_zero) x y t
    have hbl1 : binLen 1 = 1 := by decide
    have hb0 : ∀ r, bitOf 0 r ≠ 1 := fun r ↦ by simp [bitOf]
    rw [hb]
    simp only [hbl1, one_mul, le_refl, true_and, hb0, and_false, exists_false, false_or]
  have hzero_ge : ∀ t, binLen x ≤ t → bitOf R t = 0 := by
    intro t ht
    have hle := bitOf_le_one R t
    by_contra hne
    have h1 : bitOf R t = 1 := by omega
    rcases (hbit t).mp h1 with ⟨u, hu, heq, _⟩
    omega
  have hblR : binLen R ≤ binLen x := binLen_lt_add_one_of_bitOf_zero hzero_ge
  have hbcount_eq : bcount R = ∑ t ∈ Finset.range (binLen x), bitOf R t := by
    dsimp only [bcount]
    apply Finset.sum_subset (Finset.range_mono hblR)
    intro t _ ht
    rw [Finset.mem_range] at ht
    exact bitOf_eq_zero_of_ge (by omega)
  rw [hbcount_eq]
  have hterm : ∀ t ∈ Finset.range (binLen x),
      bitOf R t = h (Fin.cons (alpha (binLen x - 1 - t)) y) := by
    intro t ht
    have htx : t < binLen x := Finset.mem_range.mp ht
    have hle1 := bitOf_le_one R t
    have hle2 := hh (Fin.cons (alpha (binLen x - 1 - t)) y)
    have hiff : bitOf R t = 1 ↔ h (Fin.cons (alpha (binLen x - 1 - t)) y) = 1 := by
      rw [hbit t]
      constructor
      · rintro ⟨u, hu, heq, h1⟩
        have hueq : u = binLen x - 1 - t := by omega
        rwa [← hueq]
      · intro h1
        exact ⟨binLen x - 1 - t, by omega, by omega, h1⟩
    omega
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_range_reflect (fun u ↦ h (Fin.cons (alpha u) y)) (binLen x)

/-- Unrestricted `ℓ-ODE₂*` reduces to `ℓ-ODE₂` plus `bcount` (`if k y = 0` branch). -/
theorem lengthODE2_eq_ite_bcount {p : ℕ} (g k : (Fin p → ℕ) → ℕ) (h : (Fin (p + 1) → ℕ) → ℕ)
    (hh : ∀ v, h v ≤ 1) (v : Fin (p + 1) → ℕ) :
    lengthODE2 g k h v =
      if k (Fin.tail v) = 0 then
        g (Fin.tail v) + bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)
      else
        lengthODE2 g (fun y ↦ if k y = 0 then 1 else k y) h v := by
  have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [Fin.tail_cons]
  by_cases hk : k (Fin.tail v) = 0
  · simp only [hk, ↓reduceIte]
    rw [lengthODE2_eq_sum, bcount_lengthODE2_one hh]
    simp [hk]
  · simp only [hk, ↓reduceIte]
    rw [lengthODE2_eq_sum, lengthODE2_eq_sum]
    simp only [hk, ↓reduceIte]

/-- Uniform `FTC⁰` is closed under unrestricted `ℓ-ODE₂*`. -/
theorem inFTC0_lengthODE2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFTC0 g) (hkf : InFTC0 k) (hhf : InFTC0 h) (hh : ∀ v, h v ≤ 1) :
    InFTC0 (lengthODE2 g k h) := by
  let k' : (Fin p → ℕ) → ℕ := fun y ↦ if k y = 0 then 1 else k y
  have hk' : InFTC0 k' := by
    have hcomp := inFTC0_comp (inFTC0_of_inFAC0 inFAC0_ifFn)
      (gs := Fin.cons k (Fin.cons (fun _ ↦ 1) (Fin.cons k finZeroElim)))
      (fun i ↦ by
        fin_cases i
        · exact hkf
        · exact inFTC0_of_inFAC0 (inFAC0_constOne p)
        · exact hkf)
    convert hcomp using 1; funext v; rfl
  have hA : InFTC0 (lengthODE2 g k' h) :=
    inFTC0_lengthODE2 hg hk' hhf hh (fun _ y _ ↦ by dsimp [k']; split_ifs with hk0 <;> simp [hk0])
  have hR : InFTC0 (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h) :=
    inFTC0_lengthODE2 (inFTC0_of_inFAC0 (inFAC0_constZero p))
      (inFTC0_of_inFAC0 (inFAC0_constOne p)) hhf hh (fun _ _ _ ↦ Nat.one_ne_zero)
  have hgt : InFTC0 (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    inFTC0_comp hg (fun i ↦ inFTC0_of_inFAC0 (inFAC0_proj (p + 1) i.succ))
  have hkt : InFTC0 (fun v : Fin (p + 1) → ℕ ↦ k (Fin.tail v)) :=
    inFTC0_comp hkf (fun i ↦ inFTC0_of_inFAC0 (inFAC0_proj (p + 1) i.succ))
  have hbc : InFTC0 (fun v : Fin (p + 1) → ℕ ↦
      bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) :=
    inFTC0_comp inFTC0_bcount (fun _ ↦ hR)
  have hB : InFTC0 (fun v : Fin (p + 1) → ℕ ↦
      g (Fin.tail v) + bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) := by
    have hcomp := inFTC0_comp (inFTC0_of_inFAC0 inFAC0_add)
      (gs := Fin.cons (fun v ↦ g (Fin.tail v)) (Fin.cons
        (fun v ↦ bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) finZeroElim))
      (fun i ↦ by
        fin_cases i
        · exact hgt
        · exact hbc)
    convert hcomp using 1; funext v; rfl
  have hFinal := inFTC0_comp (inFTC0_of_inFAC0 inFAC0_ifFn)
    (gs := Fin.cons (fun v ↦ k (Fin.tail v)) (Fin.cons
      (fun v ↦ g (Fin.tail v) + bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v))
      (Fin.cons (lengthODE2 g k' h) finZeroElim)))
    (fun i ↦ by
      fin_cases i
      · exact hkt
      · exact hB
      · exact hA)
  convert hFinal using 1
  funext v
  exact lengthODE2_eq_ite_bcount g k h hh v

/-- Non-uniform `FTC⁰` is closed under unrestricted `ℓ-ODE₂*`. -/
theorem inNonUniformFTC0_lengthODE2Star {p : ℕ} {g k : (Fin p → ℕ) → ℕ}
    {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InNonUniformFTC0 g) (hkf : InNonUniformFTC0 k) (hhf : InNonUniformFTC0 h)
    (hh : ∀ v, h v ≤ 1) :
    InNonUniformFTC0 (lengthODE2 g k h) := by
  let k' : (Fin p → ℕ) → ℕ := fun y ↦ if k y = 0 then 1 else k y
  have hk' : InNonUniformFTC0 k' := by
    have hcomp := inNonUniformFTC0_comp (inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_ifFn))
      (gs := Fin.cons k (Fin.cons (fun _ ↦ 1) (Fin.cons k finZeroElim)))
      (fun i ↦ by
        fin_cases i
        · exact hkf
        · exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_constOne p))
        · exact hkf)
    convert hcomp using 1; funext v; rfl
  have hA : InNonUniformFTC0 (lengthODE2 g k' h) :=
    inNonUniformFTC0_lengthODE2 hg hk' hhf hh (fun _ y _ ↦ by
      dsimp [k']; split_ifs with hk0 <;> simp [hk0])
  have hR : InNonUniformFTC0 (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h) :=
    inNonUniformFTC0_lengthODE2
      (inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_constZero p)))
      (inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_constOne p)))
      hhf hh (fun _ _ _ ↦ Nat.one_ne_zero)
  have hgt : InNonUniformFTC0 (fun v : Fin (p + 1) → ℕ ↦ g (Fin.tail v)) :=
    inNonUniformFTC0_comp hg
      (fun i ↦ inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_proj (p + 1) i.succ)))
  have hkt : InNonUniformFTC0 (fun v : Fin (p + 1) → ℕ ↦ k (Fin.tail v)) :=
    inNonUniformFTC0_comp hkf
      (fun i ↦ inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_proj (p + 1) i.succ)))
  have hbc : InNonUniformFTC0 (fun v : Fin (p + 1) → ℕ ↦
      bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) :=
    inNonUniformFTC0_comp (inNonUniformFTC0_of_inFTC0 inFTC0_bcount) (fun _ ↦ hR)
  have hB : InNonUniformFTC0 (fun v : Fin (p + 1) → ℕ ↦
      g (Fin.tail v) + bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) := by
    have hcomp := inNonUniformFTC0_comp (inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_add))
      (gs := Fin.cons (fun v ↦ g (Fin.tail v)) (Fin.cons
        (fun v ↦ bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v)) finZeroElim))
      (fun i ↦ by
        fin_cases i
        · exact hgt
        · exact hbc)
    convert hcomp using 1; funext v; rfl
  have hFinal := inNonUniformFTC0_comp (inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_ifFn))
    (gs := Fin.cons (fun v ↦ k (Fin.tail v)) (Fin.cons
      (fun v ↦ g (Fin.tail v) + bcount (lengthODE2 (fun _ ↦ 0) (fun _ ↦ 1) h v))
      (Fin.cons (lengthODE2 g k' h) finZeroElim)))
    (fun i ↦ by
      fin_cases i
      · exact hkt
      · exact hB
      · exact hA)
  convert hFinal using 1
  funext v
  exact lengthODE2_eq_ite_bcount g k h hh v

/-- Soundness half of **Theorem 22 / Corollary 26**: every function in `TCDL*` belongs to
Dlogtime-uniform `FTC⁰`. -/
theorem inFTC0_of_inTCDLStar {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InTCDLStar f) : InFTC0 f := by
  induction hf with
  | constZero p => exact inFTC0_of_inFAC0 (inFAC0_constZero p)
  | constOne p => exact inFTC0_of_inFAC0 (inFAC0_constOne p)
  | proj p i => exact inFTC0_of_inFAC0 (inFAC0_proj p i)
  | binLen => exact inFTC0_of_inFAC0 inFAC0_binLen
  | add => exact inFTC0_of_inFAC0 inFAC0_add
  | sub => exact inFTC0_of_inFAC0 inFAC0_sub
  | div2 => exact inFTC0_of_inFAC0 inFAC0_div2
  | sg => exact inFTC0_of_inFAC0 inFAC0_sg
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn hf => cases hf
  | comp _ _ ihf ihg => exact inFTC0_comp ihf ihg
  | ode1 hm => cases hm
  | ode2 hm => cases hm
  | ode2Star _ _ _ _ hh ihg ihk ihh => exact inFTC0_lengthODE2Star ihg ihk ihh hh
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inFTC0_lengthODE3 ihg

/-! ### Part 3: Non-Uniform Oracle Simulation (Remark 30) -/

theorem bp3_width_le (n d : ℕ) :
    (n + 1) * (n + 2) ^ d * (n + 2) ^ d + 6 * n + 2 ≤ (n + 2) ^ (2 * d + 4) := by
  set B := (n + 2) ^ d
  have hB2_eq : B * B = (n + 2) ^ (2 * d) := by
    dsimp [B]; rw [← pow_add, two_mul]
  have hB2_pos : 1 ≤ B * B := by rw [hB2_eq]; exact Nat.one_le_pow _ _ (by omega)
  have h3 : 8 ≤ (n + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h6 : 6 * n + 2 ≤ 6 * (n + 2) * (B * B) := by
    calc 6 * n + 2 ≤ 6 * (n + 2) := by omega
      _ = 6 * (n + 2) * 1 := (mul_one _).symm
      _ ≤ 6 * (n + 2) * (B * B) := Nat.mul_le_mul_left _ hB2_pos
  have hmain : (n + 1) * (B * B) + 6 * (n + 2) * (B * B) ≤
      (n + 2) ^ 3 * (n + 2) * (B * B) := by
    have h7 : (n + 1) + 6 * (n + 2) ≤ 8 * (n + 2) := by omega
    calc (n + 1) * (B * B) + 6 * (n + 2) * (B * B)
        = ((n + 1) + 6 * (n + 2)) * (B * B) := by ring
      _ ≤ (8 * (n + 2)) * (B * B) := Nat.mul_le_mul_right _ h7
      _ ≤ ((n + 2) ^ 3 * (n + 2)) * (B * B) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
  have hpow : (n + 2) ^ 3 * (n + 2) * (B * B) = (n + 2) ^ (2 * d + 4) := by
    rw [hB2_eq]
    calc (n + 2) ^ 3 * (n + 2) * (n + 2) ^ (2 * d)
        = (n + 2) ^ (2 * d) * ((n + 2) ^ 3 * (n + 2) ^ 1) := by ring
      _ = (n + 2) ^ (2 * d + (3 + 1)) := by rw [← pow_add, ← pow_add]
      _ = (n + 2) ^ (2 * d + 4) := rfl
  have hassoc : (n + 1) * B * B = (n + 1) * (B * B) := mul_assoc _ _ _
  omega

/-- Plain-`ℕ` layer-0 gates for the depth-2 DNF circuit computing a polynomially bounded
ternary predicate `(x, a, b) ↦ P (binLen x) a b`. -/
@[expose] def bp3Gate0 (n w : ℕ) : LayeredGateKind :=
  if w < n then .input w
  else if w < 2 * n then .not (w - n)
  else if w < 3 * n then .input (n + (w - 2 * n))
  else if w < 4 * n then .not (n + (w - 3 * n))
  else if w < 5 * n then .input (2 * n + (w - 4 * n))
  else if w < 6 * n then .not (2 * n + (w - 5 * n))
  else .const false

/-- Plain-`ℕ` internal layer gates for the depth-2 DNF circuit (`.and` at layer 0, `.or` at 1). -/
@[expose] def bp3GateLayer (e : ℕ) : LayeredGateKind :=
  if e = 0 then .and else .or

/-- Plain-`ℕ` edge predicate for the depth-2 DNF circuit computing `P (binLen x) a b`. -/
@[expose] def bp3Edge (d : ℕ) (P : ℕ → ℕ → ℕ → Prop) [∀ m a b, Decidable (P m a b)]
    (n e u w : ℕ) : Bool :=
  let B := (n + 2) ^ d
  if e = 0 then
    if w < (n + 1) * B * B then
      let m := w / (B * B)
      let rem := w % (B * B)
      let a := rem / B
      let b := rem % B
      if P m a b ∧ a < 2 ^ n ∧ b < 2 ^ n then
        decide ((1 ≤ m ∧ u = m - 1) ∨
          (n + m ≤ u ∧ u < 2 * n) ∨
          (2 * n ≤ u ∧ u < 3 * n ∧ bitOf a (u - 2 * n) = 1) ∨
          (3 * n ≤ u ∧ u < 4 * n ∧ bitOf a (u - 3 * n) = 0) ∨
          (4 * n ≤ u ∧ u < 5 * n ∧ bitOf b (u - 4 * n) = 1) ∨
          (5 * n ≤ u ∧ u < 6 * n ∧ bitOf b (u - 5 * n) = 0))
      else
        decide (u = 6 * n)
    else false
  else
    decide (w = 0 ∧ u < (n + 1) * B * B)

/-- Depth-2 non-uniform pure-AC DNF circuit family computing
`v ↦ if P (binLen (v 0)) (v 1) (v 2) then 1 else 0` whenever `P m a b → a < (m+2)^d ∧ b < (m+2)^d`.
-/
@[expose] def boundedPred3Fam (d : ℕ) (P : ℕ → ℕ → ℕ → Prop) [∀ m a b, Decidable (P m a b)] :
    LayeredCircuitFam 3 :=
  { depth := 2
    deg := 2 * d + 4
    circ n :=
      have hW : (n + 1) * (n + 2) ^ d * (n + 2) ^ d + 6 * n + 2 ≤ (n + 2) ^ (2 * d + 4) :=
        bp3_width_le n d
      { depth := 2
        width := (n + 2) ^ (2 * d + 4)
        outWidth := 1
        hout_le := by omega
        gate0 w := bp3Gate0 n w.1
        hgate0 w := by
          dsimp only [bp3Gate0]
          split_ifs with h1 h2 h3 h4 h5 h6
          · exact Or.inl ⟨w.1, by omega, Or.inl rfl⟩
          · exact Or.inl ⟨w.1 - n, by omega, Or.inr rfl⟩
          · exact Or.inl ⟨n + (w.1 - 2 * n), by omega, Or.inl rfl⟩
          · exact Or.inl ⟨n + (w.1 - 3 * n), by omega, Or.inr rfl⟩
          · exact Or.inl ⟨2 * n + (w.1 - 4 * n), by omega, Or.inl rfl⟩
          · exact Or.inl ⟨2 * n + (w.1 - 5 * n), by omega, Or.inr rfl⟩
          · exact Or.inr ⟨false, rfl⟩
        gateLayer e _ := bp3GateLayer e.1
        hgateLayer e _ := by
          dsimp only [bp3GateLayer]; split_ifs
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        edge e u w := bp3Edge d P n e.1 u.1 w.1 }
    hdepth _ := rfl
    hwidth _ := rfl }

/-- Any polynomially bounded ternary predicate `P (binLen (v 0)) (v 1) (v 2)` is in
non-uniform `FAC⁰`. -/
theorem inNonUniformFAC0_boundedPred3 (d : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    [∀ m a b, Decidable (P m a b)]
    (hB : ∀ m a b, P m a b → a < (m + 2) ^ d ∧ b < (m + 2) ^ d) :
    InNonUniformFAC0 (fun v : Fin 3 → ℕ ↦ if P (binLen (v 0)) (v 1) (v 2) then 1 else 0) := by
  refine ⟨boundedPred3Fam d P, ?_, ?_⟩
  · intro n e w
    change bp3GateLayer e.1 ≠ .maj
    dsimp only [bp3GateLayer]; split_ifs <;> (intro h; cases h)
  · intro n v hv
    set B := (n + 2) ^ d
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    have hB2_pos : 0 < B * B := Nat.mul_pos hB_pos hB_pos
    have hW : (n + 1) * B * B + 6 * n + 2 ≤ ((boundedPred3Fam d P).circ n).width :=
      bp3_width_le n d
    have hlt_pow : ∀ i : Fin 3, v i < 2 ^ n := fun i ↦ by
      have h1 := lt_two_pow_binLen (v i)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (hv i))
    have hl0 : ∀ (k : Fin 3) (j : ℕ) (hj : j < n),
        ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 0
            ⟨2 * k.1 * n + j,
              by have := k.isLt; have : 2 * k.1 * n ≤ 4 * n := (by nlinarith); omega⟩
            = decide (bitOf (v k) j = 1) ∧
        ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 0
            ⟨(2 * k.1 + 1) * n + j,
              by have := k.isLt; have : (2 * k.1 + 1) * n ≤ 5 * n := (by nlinarith); omega⟩
            = decide (bitOf (v k) j = 0) := by
      intro k j hj
      have henc : ∀ (hp : k.1 * n + j < 3 * n),
          encodeArgs n v ⟨k.1 * n + j, hp⟩ = decide (bitOf (v k) j = 1) := fun hp ↦
        encodeArgs_apply v k ⟨j, hj⟩
      have hneg : ∀ (hp : k.1 * n + j < 3 * n),
          (!encodeArgs n v ⟨k.1 * n + j, hp⟩) = decide (bitOf (v k) j = 0) := fun hp ↦ by
        rw [henc hp, Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        have hb := bitOf_le_one (v k) j; omega
      fin_cases k <;> constructor
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n (2 * 0 * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : 2 * 0 * n + j < n := by omega
        have hp : 2 * 0 * n + j < 3 * n := by omega
        simp only [h1, ↓reduceIte, hp, ↓reduceDIte]; exact henc hp
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n ((2 * 0 + 1) * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : ¬((2 * 0 + 1) * n + j < n) := by omega
        have h2 : (2 * 0 + 1) * n + j < 2 * n := by omega
        have hsub : (2 * 0 + 1) * n + j - n = 0 * n + j := by omega
        have hp : 0 * n + j < 3 * n := by omega
        simp only [h1, h2, ↓reduceIte, hsub, hp, ↓reduceDIte]; exact hneg hp
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n (2 * 1 * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : ¬(2 * 1 * n + j < n) := by omega
        have h2 : ¬(2 * 1 * n + j < 2 * n) := by omega
        have h3 : 2 * 1 * n + j < 3 * n := by omega
        have hsub : n + (2 * 1 * n + j - 2 * n) = 1 * n + j := by omega
        have hp : 1 * n + j < 3 * n := by omega
        simp only [h1, h2, h3, ↓reduceIte, hsub, hp, ↓reduceDIte]; exact henc hp
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n ((2 * 1 + 1) * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : ¬((2 * 1 + 1) * n + j < n) := by omega
        have h2 : ¬((2 * 1 + 1) * n + j < 2 * n) := by omega
        have h3 : ¬((2 * 1 + 1) * n + j < 3 * n) := by omega
        have h4 : (2 * 1 + 1) * n + j < 4 * n := by omega
        have hsub : n + ((2 * 1 + 1) * n + j - 3 * n) = 1 * n + j := by omega
        have hp : 1 * n + j < 3 * n := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, hsub, hp, ↓reduceDIte]; exact hneg hp
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n (2 * 2 * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : ¬(2 * 2 * n + j < n) := by omega
        have h2 : ¬(2 * 2 * n + j < 2 * n) := by omega
        have h3 : ¬(2 * 2 * n + j < 3 * n) := by omega
        have h4 : ¬(2 * 2 * n + j < 4 * n) := by omega
        have h5 : 2 * 2 * n + j < 5 * n := by omega
        have hsub : 2 * n + (2 * 2 * n + j - 4 * n) = 2 * n + j := by omega
        have hp : 2 * n + j < 3 * n := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte, hsub, hp, ↓reduceDIte]; exact henc hp
      · dsimp only [LayeredCircuit.evalLayer]
        change (match bp3Gate0 n ((2 * 2 + 1) * n + j) with
          | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        dsimp only [bp3Gate0]
        have h1 : ¬((2 * 2 + 1) * n + j < n) := by omega
        have h2 : ¬((2 * 2 + 1) * n + j < 2 * n) := by omega
        have h3 : ¬((2 * 2 + 1) * n + j < 3 * n) := by omega
        have h4 : ¬((2 * 2 + 1) * n + j < 4 * n) := by omega
        have h5 : ¬((2 * 2 + 1) * n + j < 5 * n) := by omega
        have h6 : (2 * 2 + 1) * n + j < 6 * n := by omega
        have hsub : 2 * n + ((2 * 2 + 1) * n + j - 5 * n) = 2 * n + j := by omega
        have hp : 2 * n + j < 3 * n := by omega
        simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, hsub, hp, ↓reduceDIte]; exact hneg hp
    have hl0_false : ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 0
        ⟨6 * n, by omega⟩ = false := by
      dsimp only [LayeredCircuit.evalLayer]
      change (match bp3Gate0 n (6 * n) with
        | .input pos => if h : pos < 3 * n then encodeArgs n v ⟨pos, h⟩ else false
        | .not pos => if h : pos < 3 * n then !encodeArgs n v ⟨pos, h⟩ else false
        | .const b => b
        | _ => false) = false
      dsimp only [bp3Gate0]
      have h1 : ¬(6 * n < n) := by omega
      have h2 : ¬(6 * n < 2 * n) := by omega
      have h3 : ¬(6 * n < 3 * n) := by omega
      have h4 : ¬(6 * n < 4 * n) := by omega
      have h5 : ¬(6 * n < 5 * n) := by omega
      simp [h1, h2, h3, h4, h5]
    have hidx_lt : ∀ m ≤ n, ∀ a < B, ∀ b < B,
        m * (B * B) + a * B + b < (n + 1) * B * B := fun m hm a ha b hb ↦ by
      have h1 : (m + 1) * (B * B) ≤ (n + 1) * (B * B) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (a + 1) * B ≤ B * B := Nat.mul_le_mul_right _ ha
      rw [Nat.add_one_mul] at h1 h2
      rw [mul_assoc]
      omega
    have hl1 : ∀ m (hm : m ≤ n), ∀ a (ha : a < B), ∀ b (hb : b < B),
        ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 1
            ⟨m * (B * B) + a * B + b, lt_of_lt_of_le (hidx_lt m hm a ha b hb) (by omega)⟩ =
          decide (P m a b ∧ binLen (v 0) = m ∧ v 1 = a ∧ v 2 = b) := by
      intro m hm a ha b hb
      have hwlt : m * (B * B) + a * B + b < (n + 1) * B * B := hidx_lt m hm a ha b hb
      have hrem : a * B + b < B * B := by
        have h2 : (a + 1) * B ≤ B * B := Nat.mul_le_mul_right _ ha
        rw [Nat.add_one_mul] at h2; omega
      have hdiv1 : (m * (B * B) + a * B + b) / (B * B) = m := by
        rw [show m * (B * B) + a * B + b = (B * B) * m + (a * B + b) by ring,
          Nat.mul_add_div hB2_pos, Nat.div_eq_of_lt hrem, add_zero]
      have hmod1 : (m * (B * B) + a * B + b) % (B * B) = a * B + b := by
        rw [show m * (B * B) + a * B + b = (B * B) * m + (a * B + b) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      have hdiv2 : (a * B + b) / B = a := by
        rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hb, add_zero]
      have hmod2 : (a * B + b) % B = b := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have h0C : 0 < ((boundedPred3Fam d P).circ n).depth := by
        dsimp only [boundedPred3Fam]; omega
      have hgl : ((boundedPred3Fam d P).circ n).gateLayer ⟨0, h0C⟩
          ⟨m * (B * B) + a * B + b, by omega⟩ = .and := rfl
      have hed : ∀ u : Fin ((boundedPred3Fam d P).circ n).width,
          ((boundedPred3Fam d P).circ n).edge ⟨0, h0C⟩ u ⟨m * (B * B) + a * B + b, by omega⟩ =
            if P m a b ∧ a < 2 ^ n ∧ b < 2 ^ n then
              decide ((1 ≤ m ∧ u.1 = m - 1) ∨
                (n + m ≤ u.1 ∧ u.1 < 2 * n) ∨
                (2 * n ≤ u.1 ∧ u.1 < 3 * n ∧ bitOf a (u.1 - 2 * n) = 1) ∨
                (3 * n ≤ u.1 ∧ u.1 < 4 * n ∧ bitOf a (u.1 - 3 * n) = 0) ∨
                (4 * n ≤ u.1 ∧ u.1 < 5 * n ∧ bitOf b (u.1 - 4 * n) = 1) ∨
                (5 * n ≤ u.1 ∧ u.1 < 6 * n ∧ bitOf b (u.1 - 5 * n) = 0))
            else decide (u.1 = 6 * n) := fun u ↦ by
        change bp3Edge d P n 0 u.1 (m * (B * B) + a * B + b) = _
        dsimp only [B] at hwlt hdiv1 hmod1 hdiv2 hmod2 ⊢
        dsimp only [bp3Edge]
        simp only [↓reduceIte, hwlt, hdiv1, hmod1, hdiv2, hmod2]
      conv_lhs => rw [LayeredCircuit.evalLayer]
      simp only [h0C, ↓reduceDIte, hgl, hed]
      by_cases hcond : P m a b ∧ a < 2 ^ n ∧ b < 2 ^ n
      · simp only [hcond, ↓reduceIte, true_and, decide_eq_true_eq, decide_eq_decide]
        have heq_bits : ∀ (k : Fin 3) (c : ℕ) (hc : c < 2 ^ n),
            (∀ j < n, bitOf (v k) j = bitOf c j) → v k = c := by
          intro k c hc hall
          have hblc : binLen c ≤ n := by
            by_cases hc0 : c = 0
            · subst hc0; simp [binLen_zero]
            · rw [binLen_le_iff]; exact hc
          rw [← sum_bitOf_mul_two_pow_of_le (hv k), ← sum_bitOf_mul_two_pow_of_le hblc]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hall j (Finset.mem_range.mp hj)]
        constructor
        · intro hall
          have hbl0 : binLen (v 0) = m := by
            have hle : binLen (v 0) ≤ m := by
              apply binLen_lt_add_one_of_bitOf_zero
              intro j hj
              by_cases hjn : j < n
              · have h1 := hall ⟨n + j, by omega⟩
                  (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
                have h0 := (hl0 0 j hjn).2
                simp only [Fin.val_zero, Nat.mul_zero, zero_add, one_mul] at h0
                rw [h0, decide_eq_true_eq] at h1; exact h1
              · exact bitOf_eq_zero_of_ge (by have := hv 0; omega)
            by_cases hm0 : m = 0
            · omega
            · have h1 := hall ⟨m - 1, by omega⟩ (Or.inl ⟨by omega, rfl⟩)
              have h0 := (hl0 0 (m - 1) (by omega)).1
              simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_mul, zero_add] at h0
              rw [h0, decide_eq_true_eq] at h1
              by_contra hlt
              have := bitOf_eq_zero_of_ge (x := v 0) (by omega : binLen (v 0) ≤ m - 1)
              omega
          have hv1 : v 1 = a := heq_bits 1 a hcond.2.1 fun j hj ↦ by
            have hle := bitOf_le_one a j
            interval_cases hb1 : bitOf a j
            · have h1 := hall ⟨3 * n + j, by omega⟩
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
                  dsimp; rw [Nat.add_sub_cancel_left]; exact hb1⟩))))
              have h0 := (hl0 1 j hj).2
              simp only [show (2 * (1 : Fin 3).1 + 1) * n + j = 3 * n + j by rfl] at h0
              rw [h0, decide_eq_true_eq] at h1; exact h1
            · have h1 := hall ⟨2 * n + j, by omega⟩
                (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
                  dsimp; rw [Nat.add_sub_cancel_left]; exact hb1⟩)))
              have h0 := (hl0 1 j hj).1
              simp only [show 2 * (1 : Fin 3).1 * n + j = 2 * n + j by rfl] at h0
              rw [h0, decide_eq_true_eq] at h1; exact h1
          have hv2 : v 2 = b := heq_bits 2 b hcond.2.2 fun j hj ↦ by
            have hle := bitOf_le_one b j
            interval_cases hb2 : bitOf b j
            · have h1 := hall ⟨5 * n + j, by omega⟩
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
                  dsimp; rw [Nat.add_sub_cancel_left]; exact hb2⟩)))))
              have h0 := (hl0 2 j hj).2
              simp only [show (2 * (2 : Fin 3).1 + 1) * n + j = 5 * n + j by rfl] at h0
              rw [h0, decide_eq_true_eq] at h1; exact h1
            · have h1 := hall ⟨4 * n + j, by omega⟩
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
                  dsimp; rw [Nat.add_sub_cancel_left]; exact hb2⟩)))))
              have h0 := (hl0 2 j hj).1
              simp only [show 2 * (2 : Fin 3).1 * n + j = 4 * n + j by rfl] at h0
              rw [h0, decide_eq_true_eq] at h1; exact h1
          exact ⟨hbl0, hv1, hv2⟩
        · rintro ⟨hbl0, hv1, hv2⟩ u hu
          rcases hu with ⟨hm1, hu1⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi, hba⟩ | ⟨hlo, hhi, hba⟩ |
            ⟨hlo, hhi, hbb⟩ | ⟨hlo, hhi, hbb⟩
          · have hueq : u = ⟨2 * (0 : Fin 3).1 * n + (m - 1), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 0 (m - 1) (by omega)).1, decide_eq_true_eq, ← hbl0]
            exact bitOf_top_eq_one (binLen_pos_iff.mp (by omega))
          · have hj : u.1 - n < n := by omega
            have hueq : u = ⟨(2 * (0 : Fin 3).1 + 1) * n + (u.1 - n), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 0 (u.1 - n) hj).2, decide_eq_true_eq]
            exact bitOf_eq_zero_of_ge (by omega)
          · have hj : u.1 - 2 * n < n := by omega
            have hueq : u = ⟨2 * (1 : Fin 3).1 * n + (u.1 - 2 * n), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 1 (u.1 - 2 * n) hj).1, decide_eq_true_eq, hv1]; exact hba
          · have hj : u.1 - 3 * n < n := by omega
            have hueq : u = ⟨(2 * (1 : Fin 3).1 + 1) * n + (u.1 - 3 * n), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 1 (u.1 - 3 * n) hj).2, decide_eq_true_eq, hv1]; exact hba
          · have hj : u.1 - 4 * n < n := by omega
            have hueq : u = ⟨2 * (2 : Fin 3).1 * n + (u.1 - 4 * n), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 2 (u.1 - 4 * n) hj).1, decide_eq_true_eq, hv2]; exact hbb
          · have hj : u.1 - 5 * n < n := by omega
            have hueq : u = ⟨(2 * (2 : Fin 3).1 + 1) * n + (u.1 - 5 * n), by omega⟩ := by
              ext; dsimp; omega
            rw [hueq, (hl0 2 (u.1 - 5 * n) hj).2, decide_eq_true_eq, hv2]; exact hbb
      · simp only [hcond, ↓reduceIte]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        constructor
        · intro hall
          have h1 := hall ⟨6 * n, by omega⟩ rfl
          rw [hl0_false] at h1; cases h1
        · rintro ⟨hP, _, rfl, rfl⟩
          exact absurd ⟨hP, hlt_pow 1, hlt_pow 2⟩ hcond
    -- Layer 2: output bit 0
    have h1C : 1 < ((boundedPred3Fam d P).circ n).depth := by
      dsimp only [boundedPred3Fam]; omega
    have hgl2 : ((boundedPred3Fam d P).circ n).gateLayer ⟨1, h1C⟩ ⟨0, by omega⟩ = .or := rfl
    have hed2 : ∀ u : Fin ((boundedPred3Fam d P).circ n).width,
        ((boundedPred3Fam d P).circ n).edge ⟨1, h1C⟩ u ⟨0, by omega⟩ =
          decide (u.1 < (n + 1) * B * B) := fun u ↦ by
      change bp3Edge d P n 1 u.1 0 = _; dsimp only [bp3Edge, B]; simp
    have hl2 : ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 2 ⟨0, by omega⟩ =
        decide (P (binLen (v 0)) (v 1) (v 2)) := by
      conv_lhs => rw [LayeredCircuit.evalLayer]
      simp only [h1C, ↓reduceDIte, hgl2, hed2, decide_eq_true_eq, decide_eq_decide]
      constructor
      · rintro ⟨u, hu, hev⟩
        let m := u.1 / (B * B)
        let rem := u.1 % (B * B)
        let a := rem / B
        let b := rem % B
        have hm : m ≤ n := by
          have : m < n + 1 := Nat.div_lt_of_lt_mul (by
            rw [mul_comm (B * B) (n + 1), ← mul_assoc]; exact hu)
          omega
        have hrem : rem < B * B := Nat.mod_lt u.1 hB2_pos
        have ha : a < B := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem)
        have hb : b < B := Nat.mod_lt rem hB_pos
        have hueq : u = ⟨m * (B * B) + a * B + b,
            lt_of_lt_of_le (hidx_lt m hm a ha b hb) (by omega)⟩ := by
          ext; dsimp [m, rem, a, b]
          rw [mul_comm (u.1 % (B * B) / B) B, add_assoc, Nat.div_add_mod (u.1 % (B * B)) B,
            mul_comm (u.1 / (B * B)) (B * B), Nat.div_add_mod u.1 (B * B)]
        rw [hueq, hl1 m hm a ha b hb, decide_eq_true_eq] at hev
        rcases hev with ⟨hP, hm0, ha1, hb2⟩
        rw [hm0, ha1, hb2]; exact hP
      · intro hP
        have hba := hB (binLen (v 0)) (v 1) (v 2) hP
        have hpow_le : (binLen (v 0) + 2) ^ d ≤ B :=
          Nat.pow_le_pow_left (by have := hv 0; omega) d
        have ha : v 1 < B := lt_of_lt_of_le hba.1 hpow_le
        have hb : v 2 < B := lt_of_lt_of_le hba.2 hpow_le
        have hm : binLen (v 0) ≤ n := hv 0
        have hwlt : binLen (v 0) * (B * B) + v 1 * B + v 2 < (n + 1) * B * B :=
          hidx_lt (binLen (v 0)) hm (v 1) ha (v 2) hb
        refine ⟨⟨binLen (v 0) * (B * B) + v 1 * B + v 2, by omega⟩, hwlt, ?_⟩
        rw [hl1 (binLen (v 0)) hm (v 1) ha (v 2) hb, decide_eq_true_eq]
        exact ⟨hP, rfl, rfl, rfl⟩
    dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
    change ∑ r ∈ Finset.range 1, _ = _
    rw [Finset.sum_range_one, pow_zero, mul_one]
    have h0o : 0 < ((boundedPred3Fam d P).circ n).outWidth := by
      dsimp only [boundedPred3Fam]; omega
    simp only [h0o, ↓reduceDIte]
    change (if ((boundedPred3Fam d P).circ n).evalLayer (encodeArgs n v) 2 ⟨0, by omega⟩ = true
      then 1 else 0) = _
    rw [hl2]
    by_cases hP : P (binLen (v 0)) (v 1) (v 2) <;> simp [hP]

/-- Any polynomially bounded binary predicate `P (binLen (v 0)) (v 1)` is in non-uniform `FAC⁰`. -/
theorem inNonUniformFAC0_boundedPred2 (d : ℕ) (P : ℕ → ℕ → Prop) [∀ m a, Decidable (P m a)]
    (hB : ∀ m a, P m a → a < (m + 2) ^ d) :
    InNonUniformFAC0 (fun v : Fin 2 → ℕ ↦ if P (binLen (v 0)) (v 1) then 1 else 0) := by
  have h3 := inNonUniformFAC0_boundedPred3 d (fun m a b ↦ P m a ∧ b = 0)
    (fun m a b h ↦ ⟨hB m a h.1, by rw [h.2]; positivity⟩)
  have hcomp := inNonUniformFAC0_comp h3
    (gs := Fin.cons (fun v : Fin 2 → ℕ ↦ v 0)
      (Fin.cons (fun v : Fin 2 → ℕ ↦ v 1) (Fin.cons (fun _ ↦ 0) finZeroElim)))
    (fun i ↦ by
      fin_cases i
      · exact inNonUniformFAC0_of_inFAC0 (inFAC0_proj 2 0)
      · exact inNonUniformFAC0_of_inFAC0 (inFAC0_proj 2 1)
      · exact inNonUniformFAC0_of_inFAC0 (inFAC0_constZero 2))
  convert hcomp using 1
  funext v; simp

private theorem mul_lt_pow_add_two (p m : ℕ) : p * m < (m + 2) ^ (p + 1) := by
  by_cases hp : p = 0
  · subst hp; simp
  · have h1 : p < 2 ^ p := Nat.lt_two_pow_self
    have h2 : 2 ^ p ≤ (m + 2) ^ p := Nat.pow_le_pow_left (by omega) p
    have h3 : m < m + 2 := by omega
    rw [pow_succ]
    calc p * m < (m + 2) ^ p * (m + 2) :=
      Nat.mul_lt_mul_of_lt_of_lt (lt_of_lt_of_le h1 h2) h3

/-- Every circuit-oracle function in `circ_C` for a layered circuit family `F` is in
non-uniform `FAC⁰`. -/
theorem inNonUniformFAC0_of_mem_circOfFamily {p q : ℕ} (F : LayeredCircuitFam p)
    {f : (Fin q → ℕ) → ℕ} (hf : f ∈ circOfFamily F q) :
    InNonUniformFAC0 f := by
  cases hf with
  | outLt =>
    exact inNonUniformFAC0_boundedPred2 F.deg
      (fun m a ↦ a < (F.circ m).width ∧ a < (F.circ m).outWidth)
      (fun m a h ↦ by rw [← F.hwidth m]; exact h.1)
  | gate0In =>
    have h := inNonUniformFAC0_boundedPred3 (max F.deg (p + 1))
      (fun m a pos ↦ ∃ ha : a < (F.circ m).width,
        pos < p * m ∧ (F.circ m).gate0 ⟨a, ha⟩ = .input pos)
      (fun m a pos ⟨ha, hpos, _⟩ ↦
        ⟨lt_of_lt_of_le (F.hwidth m ▸ ha) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),
         lt_of_lt_of_le (lt_trans hpos (mul_lt_pow_add_two p m))
           (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩)
    convert h using 1
    funext v; dsimp only [circGate0In]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;> simp [ha]
  | gate0Not =>
    have h := inNonUniformFAC0_boundedPred3 (max F.deg (p + 1))
      (fun m a pos ↦ ∃ ha : a < (F.circ m).width, pos < p * m ∧ (F.circ m).gate0 ⟨a, ha⟩ = .not pos)
      (fun m a pos ⟨ha, hpos, _⟩ ↦
        ⟨lt_of_lt_of_le (F.hwidth m ▸ ha) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),
         lt_of_lt_of_le (lt_trans hpos (mul_lt_pow_add_two p m))
           (Nat.pow_le_pow_right (by omega) (le_max_right _ _))⟩)
    convert h using 1
    funext v; dsimp only [circGate0Not]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;> simp [ha]
  | gate0ConstTrue =>
    have h := inNonUniformFAC0_boundedPred2 F.deg
      (fun m a ↦ ∃ ha : a < (F.circ m).width, (F.circ m).gate0 ⟨a, ha⟩ = .const true)
      (fun m a ⟨ha, _⟩ ↦ F.hwidth m ▸ ha)
    convert h using 1
    funext v; dsimp only [circGate0ConstTrue]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;> simp [ha]
  | gateLayerAnd e =>
    have h := inNonUniformFAC0_boundedPred2 F.deg
      (fun m a ↦ ∃ ha : a < (F.circ m).width,
        (F.circ m).gateLayer ⟨e.1, (F.hdepth m).symm ▸ e.2⟩ ⟨a, ha⟩ = .and)
      (fun m a ⟨ha, _⟩ ↦ F.hwidth m ▸ ha)
    convert h using 1
    funext v; dsimp only [circGateLayerAnd]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;> simp [ha]
  | gateLayerOr e =>
    have h := inNonUniformFAC0_boundedPred2 F.deg
      (fun m a ↦ ∃ ha : a < (F.circ m).width,
        (F.circ m).gateLayer ⟨e.1, (F.hdepth m).symm ▸ e.2⟩ ⟨a, ha⟩ = .or)
      (fun m a ⟨ha, _⟩ ↦ F.hwidth m ▸ ha)
    convert h using 1
    funext v; dsimp only [circGateLayerOr]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;> simp [ha]
  | edge e =>
    have h := inNonUniformFAC0_boundedPred3 F.deg
      (fun m a b ↦ ∃ ha : a < (F.circ m).width, ∃ hb : b < (F.circ m).width,
        (F.circ m).edge ⟨e.1, (F.hdepth m).symm ▸ e.2⟩ ⟨a, ha⟩ ⟨b, hb⟩ = true)
      (fun m a b ⟨ha, hb, _⟩ ↦ ⟨F.hwidth m ▸ ha, F.hwidth m ▸ hb⟩)
    convert h using 1
    funext v; dsimp only [circEdge]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width
    · by_cases hb : v 2 < (F.circ (binLen (v 0))).width <;> simp [ha, hb]
    · simp [ha]

/-- **Remark 30 (`FAC⁰`)**: every function in `ACDL_C` for a layered circuit family `F` belongs
to non-uniform `FAC⁰`. -/
theorem inNonUniformFAC0_of_inACDLWith {p q : ℕ} (F : LayeredCircuitFam p)
    {f : (Fin q → ℕ) → ℕ} (hf : InACDLWith (circOfFamily F) f) :
    InNonUniformFAC0 f := by
  induction hf with
  | constZero r => exact inNonUniformFAC0_of_inFAC0 (inFAC0_constZero r)
  | constOne r => exact inNonUniformFAC0_of_inFAC0 (inFAC0_constOne r)
  | proj r i => exact inNonUniformFAC0_of_inFAC0 (inFAC0_proj r i)
  | binLen => exact inNonUniformFAC0_of_inFAC0 inFAC0_binLen
  | add => exact inNonUniformFAC0_of_inFAC0 inFAC0_add
  | sub => exact inNonUniformFAC0_of_inFAC0 inFAC0_sub
  | div2 => exact inNonUniformFAC0_of_inFAC0 inFAC0_div2
  | sg => exact inNonUniformFAC0_of_inFAC0 inFAC0_sg
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn hf => exact inNonUniformFAC0_of_mem_circOfFamily F hf
  | comp _ _ ihf ihg => exact inNonUniformFAC0_comp ihf ihg
  | ode1 hm => cases hm
  | ode2 _ _ _ _ hh hk ihg ihk ihh => exact inNonUniformFAC0_lengthODE2 ihg ihk ihh hh hk
  | ode2Star hm => cases hm
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inNonUniformFAC0_lengthODE3 ihg

/-- **Remark 30 (`FTC⁰`)**: every function in `TCDL_C` for a layered circuit family `F` belongs
to non-uniform `FTC⁰`. -/
theorem inNonUniformFTC0_of_inTCDLWith {p q : ℕ} (F : LayeredCircuitFam p)
    {f : (Fin q → ℕ) → ℕ} (hf : InTCDLWith (circOfFamily F) f) :
    InNonUniformFTC0 f := by
  induction hf with
  | constZero r => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_constZero r))
  | constOne r => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_constOne r))
  | proj r i => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 (inFAC0_proj r i))
  | binLen => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_binLen)
  | add => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_add)
  | sub => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_sub)
  | div2 => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_div2)
  | sg => exact inNonUniformFTC0_of_inFTC0 (inFTC0_of_inFAC0 inFAC0_sg)
  | mul hm => cases hm
  | smash hs => rcases hs with h | h <;> cases h
  | extraFn hf =>
    exact inNonUniformFTC0_of_inNonUniformFAC0 (inNonUniformFAC0_of_mem_circOfFamily F hf)
  | comp _ _ ihf ihg => exact inNonUniformFTC0_comp ihf ihg
  | ode1 hm => cases hm
  | ode2 hm => cases hm
  | ode2Star _ _ _ _ hh ihg ihk ihh => exact inNonUniformFTC0_lengthODE2Star ihg ihk ihh hh
  | ode1Star hm => cases hm
  | ode3 _ ihg => exact inNonUniformFTC0_lengthODE3 ihg

end Papers.lipics_mfcs_2024_10
