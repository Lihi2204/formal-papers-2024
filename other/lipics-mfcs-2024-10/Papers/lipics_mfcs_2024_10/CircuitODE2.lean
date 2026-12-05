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

public import «Papers».lipics_mfcs_2024_10.CircuitODE3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `ℓ-ODE₂` and `ℓ-ODE₁` Closure for Uniform & Non-Uniform `FAC⁰` / `FTC⁰` (Propositions 12, 15, 20)

Constructs the unified circuit family `lengthODE2Fam G K H` computing `lengthODE2 g k h`
whenever `h ≤ 1` and `h(x, y) ≠ 0 → k(y) ≠ 0`, preserving `IsPureAC` and `IsFOUniform`.
This establishes:
- Proposition 15 (`inFAC0_lengthODE2`)
- Proposition 12 (`inFAC0_lengthODE1`)
- Proposition 20 (`inFTC0_lengthODE2`)
- Non-uniform counterparts (`inNonUniformFAC0_lengthODE2`, `inNonUniformFTC0_lengthODE2`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Bit-Level Characterization of `lengthODE2` and `alpha` -/

theorem bitOf_alpha (u pos : ℕ) : bitOf (alpha u) pos = if pos < u then 1 else 0 := by
  rw [bitOf_eq_div_mod, alpha]
  by_cases h : pos < u
  · simp only [h, ↓reduceIte]
    have hpow_pos : 1 ≤ 2 ^ pos := Nat.one_le_two_pow
    have hpow_sub : 2 ≤ 2 ^ (u - pos) := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (u - pos) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit : 2 ^ u - 1 = 2 ^ pos * (2 ^ (u - pos) - 1) + (2 ^ pos - 1) := by
      have hu : 2 ^ u = 2 ^ pos * 2 ^ (u - pos) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h1 : 2 ^ pos * (2 ^ (u - pos) - 1) + 2 ^ pos = 2 ^ pos * 2 ^ (u - pos) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos pos),
      Nat.div_eq_of_lt (show 2 ^ pos - 1 < 2 ^ pos by omega), add_zero]
    have heven : 2 ^ (u - pos) = 2 * 2 ^ (u - pos - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hge1 : 1 ≤ 2 ^ (u - pos - 1) := Nat.one_le_two_pow
    omega
  · simp only [h, ↓reduceIte]
    have hlt : 2 ^ u - 1 < 2 ^ pos := by
      have hle : 2 ^ u ≤ 2 ^ pos := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      omega
    rw [Nat.div_eq_of_lt hlt]

private theorem sum_bits_lt_two_pow {m : ℕ} {b : ℕ → ℕ} (hb : ∀ j < m, b j ≤ 1) :
    ∑ j ∈ Finset.range m, b j * 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun j hj ↦ hb j (by omega))
    have h2 := hb m (by omega)
    have h3 : b m * 2 ^ m ≤ 2 ^ m := by simpa using Nat.mul_le_mul_right (2 ^ m) h2
    omega

private theorem bitOf_add_mul_two_pow {a b k t : ℕ} (hb : b < 2 ^ k) :
    bitOf (2 ^ k * a + b) t = if t < k then bitOf b t else bitOf a (t - k) := by
  rw [bitOf_eq_div_mod]
  split_ifs with h
  · rw [bitOf_eq_div_mod]
    have hk : 2 ^ k = 2 ^ t * (2 * 2 ^ (k - t - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hk, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos t), mul_assoc, Nat.mul_add_mod]
  · rw [bitOf_eq_div_mod]
    have ht : 2 ^ t = 2 ^ k * 2 ^ (t - k) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [ht, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.div_eq_of_lt hb, add_zero]

private theorem bitOf_sum_bits {m : ℕ} {b : ℕ → ℕ} (hb : ∀ j < m, b j ≤ 1) (t : ℕ) :
    bitOf (∑ j ∈ Finset.range m, b j * 2 ^ j) t = if t < m then b t else 0 := by
  induction m generalizing t with
  | zero => simp [bitOf]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_comm, mul_comm (b m) (2 ^ m),
      bitOf_add_mul_two_pow (sum_bits_lt_two_pow (fun j hj ↦ hb j (by omega)))]
    split_ifs with h1 h2
    · rw [ih (fun j hj ↦ hb j (by omega)) t]; simp [h1]
    · omega
    · have ht : t = m := by omega
      subst ht; simp only [Nat.sub_self, bitOf_eq_div_mod, pow_zero, Nat.div_one]
      have := hb t (by omega); interval_cases b t <;> rfl
    · rw [bitOf_eq_div_mod]
      have hlt : b m < 2 ^ (t - m) := by
        have h2 : 2 ≤ 2 ^ (t - m) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (t - m) := Nat.pow_le_pow_right (by omega) (by omega)
        have := hb m (by omega); omega
      simp [Nat.div_eq_of_lt hlt]

/-- Exact bit-level characterization of `lengthODE2 g k h (Fin.cons x y)` under the side condition
`h ≤ 1` and `h(x, y) ≠ 0 → k(y) ≠ 0`. -/
theorem bitOf_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0)
    (x : ℕ) (y : Fin p → ℕ) (t : ℕ) :
    bitOf (lengthODE2 g k h (Fin.cons x y)) t = 1 ↔
      (∃ r, t = binLen (k y) * binLen x + r ∧ bitOf (g y) r = 1) ∨
      (1 ≤ binLen (k y) ∧ ∃ u < binLen x,
        t + binLen (k y) * (u + 1) = binLen (k y) * binLen x ∧ h (Fin.cons (alpha u) y) = 1) := by
  rw [lengthODE2_eq_sum]
  set M := binLen (k y)
  set L := binLen x
  by_cases hM : M = 0
  · have hky : k y = 0 := binLen_eq_zero_iff.mp hM
    have hzero : ∀ u, h (Fin.cons (alpha u) y) = 0 := fun u ↦ by
      by_contra hne; exact hk (alpha u) y hne hky
    simp [hM, hzero]
  · have hM1 : 1 ≤ M := by omega
    let b : ℕ → ℕ := fun j ↦
      if ∃ u < L, j + M * (u + 1) = M * L ∧ h (Fin.cons (alpha u) y) = 1 then 1 else 0
    have hb_le : ∀ j < M * L, b j ≤ 1 := fun j _ ↦ by dsimp [b]; split_ifs <;> omega
    have hsum_eq : ∑ u ∈ Finset.range L, 2 ^ (M * (L - 1 - u)) * h (Fin.cons (alpha u) y) =
        ∑ j ∈ Finset.range (M * L), b j * 2 ^ j := by
      let f : ℕ → ℕ := fun u ↦ M * (L - 1 - u)
      have hf_mem : ∀ u ∈ Finset.range L, f u ∈ Finset.range (M * L) := by
        intro u hu; rw [Finset.mem_range] at hu ⊢
        dsimp [f]
        have hlt : L - 1 - u < L := by omega
        exact Nat.mul_lt_mul_of_pos_left hlt hM1
      have hf_inj : Set.InjOn f (Finset.range L) := by
        intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
        dsimp [f] at heq
        have hsub : L - 1 - u₁ = L - 1 - u₂ := Nat.eq_of_mul_eq_mul_left hM1 heq
        omega
      have hsub : (Finset.range L).image f ⊆ Finset.range (M * L) := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩; exact hf_mem u hu
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ hf_inj hu₁ hu₂ heq)]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huL : u < L := Finset.mem_range.mp hu
        rw [mul_comm (2 ^ f u)]
        congr 1
        dsimp [b, f]
        have heq_u : M * (L - 1 - u) + M * (u + 1) = M * L := by
          rw [← Nat.mul_add]; congr 1; omega
        have hle1 := hh (Fin.cons (alpha u) y)
        split_ifs with hex
        · rcases hex with ⟨u', hu'L, heq', hh'⟩
          have heq_u' : M * (u' + 1) = M * (u + 1) := by omega
          have hu_eq : u' = u := by
            have := Nat.eq_of_mul_eq_mul_left hM1 heq_u'; omega
          subst hu_eq; exact hh'
        · by_contra hne
          have h1 : h (Fin.cons (alpha u) y) = 1 := by omega
          exact hex ⟨u, huL, heq_u, h1⟩
      · intro j hj hnot
        dsimp [b]
        split_ifs with hex
        · exfalso; rcases hex with ⟨u, huL, heq, _⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr huL, ?_⟩
          dsimp [f]
          have heq2 : M * (L - 1 - u) + M * (u + 1) = M * L := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        · simp
    rw [hsum_eq, bitOf_add_mul_two_pow (sum_bits_lt_two_pow hb_le), bitOf_sum_bits hb_le]
    by_cases ht : t < M * L
    · simp only [ht, ↓reduceIte]
      dsimp [b]
      constructor
      · intro h1
        split_ifs at h1 with hex
        exact Or.inr ⟨hM1, hex⟩
      · rintro (⟨r, hr, _⟩ | ⟨_, hex⟩)
        · omega
        · simp [hex]
    · simp only [ht, ↓reduceIte]
      constructor
      · intro hb
        exact Or.inl ⟨t - M * L, by omega, hb⟩
      · rintro (⟨r, hr, hb⟩ | ⟨_, u, huL, heq, _⟩)
        · have : t - M * L = r := by omega
          rw [this]; exact hb
        · have hpos : 0 < M * (u + 1) := Nat.mul_pos hM1 (Nat.succ_pos u)
          omega

/-! ### Polynomial Width Bounds for `lengthODE2Fam` -/

theorem ode2_lower_width_le (n dG dK dH : ℕ) :
    (n + 2) ^ dG + (n + 2) ^ (dK + 2) + n * (n + 2) ^ dH + 2 * n + 2 ≤
      (n + 2) ^ (dG + dK + dH + 5) := by
  set D := dG + dK + dH + 2
  have h1 : (n + 2) ^ dG ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ (dK + 2) ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n * (n + 2) ^ dH ≤ (n + 2) ^ D :=
    calc n * (n + 2) ^ dH ≤ (n + 2) * (n + 2) ^ dH := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (dH + 1) := by rw [pow_succ']
      _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 * n + 2 ≤ (n + 2) ^ D :=
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      _ ≤ (n + 2) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  calc (n + 2) ^ dG + (n + 2) ^ (dK + 2) + n * (n + 2) ^ dH + 2 * n + 2
      ≤ 4 * (n + 2) ^ D := by omega
    _ ≤ (n + 2) ^ 2 * (n + 2) ^ D := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (D + 2) := by rw [← pow_add, add_comm 2 D]
    _ ≤ (n + 2) ^ (dG + dK + dH + 5) := Nat.pow_le_pow_right (by omega) (by omega)

theorem ode2_layer2_width_le (n dG dK dH : ℕ) :
    ((n + 2) ^ dK + 1) * (n + 1) * ((n + 2) ^ dG + n) ≤ (n + 2) ^ (dG + dK + dH + 5) := by
  have hWG : 1 ≤ (n + 2) ^ dG := Nat.one_le_pow _ _ (by omega)
  have hWK : 1 ≤ (n + 2) ^ dK := Nat.one_le_pow _ _ (by omega)
  have ha : (n + 2) ^ dK + 1 ≤ (n + 2) * (n + 2) ^ dK := by nlinarith
  have hb : (n + 2) ^ dG + n ≤ (n + 2) * (n + 2) ^ dG := by nlinarith
  calc ((n + 2) ^ dK + 1) * (n + 1) * ((n + 2) ^ dG + n)
      ≤ ((n + 2) * (n + 2) ^ dK) * (n + 2) * ((n + 2) * (n + 2) ^ dG) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul ha (by omega)) hb
    _ = (n + 2) ^ (dG + dK + 3) := by
        rw [show (n + 2) * (n + 2) ^ dK * (n + 2) * ((n + 2) * (n + 2) ^ dG) =
          (n + 2) ^ dG * (n + 2) ^ dK * (n + 2) ^ 3 by ring, ← pow_add, ← pow_add]
    _ ≤ (n + 2) ^ (dG + dK + dH + 5) := Nat.pow_le_pow_right (by omega) (by omega)

theorem ode2_out_width_le (n dG dK dH : ℕ) :
    n * (n + 2) ^ dK + (n + 2) ^ dG ≤ (n + 2) ^ (dG + dK + dH + 5) := by
  have h1 : n * (n + 2) ^ dK ≤ (n + 2) ^ (dG + dK + dH + 2) :=
    calc n * (n + 2) ^ dK ≤ (n + 2) * (n + 2) ^ dK := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (dK + 1) := by rw [pow_succ']
      _ ≤ (n + 2) ^ (dG + dK + dH + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ dG ≤ (n + 2) ^ (dG + dK + dH + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 2 ≤ (n + 2) ^ 3 := by
    have : 2 ≤ n + 2 := by omega
    calc 2 ≤ 2 ^ 3 := by decide
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left this 3
  calc n * (n + 2) ^ dK + (n + 2) ^ dG
      ≤ 2 * (n + 2) ^ (dG + dK + dH + 2) := by omega
    _ ≤ (n + 2) ^ 3 * (n + 2) ^ (dG + dK + dH + 2) := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (dG + dK + dH + 5) := by rw [← pow_add, add_comm 3]

/-! ### Plain-`ℕ` Gate & Edge Definitions for `lengthODE2Fam` -/

/-- Common padded depth `D = max (max G.depth K.depth) (max H.depth 1)` for `lengthODE2Fam`. -/
@[expose] def ode2Depth {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1)) : ℕ :=
  max (max G.depth K.depth) (max H.depth 1)

/-- Depth-padded `G` component of `lengthODE2Fam`. -/
@[expose] def ode2GP {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1)) :
    LayeredCircuitFam p :=
  G.padDepth (ode2Depth G K H) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Depth-padded `K` component of `lengthODE2Fam`. -/
@[expose] def ode2KP {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1)) :
    LayeredCircuitFam p :=
  K.padDepth (ode2Depth G K H) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Twin-rail negated/unnegated copy of `ode2KP` used for bit-length detection of `k(y)`. -/
@[expose] def ode2KT {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1)) :
    LayeredCircuitFam p :=
  (ode2KP G K H).twinFam

/-- Depth-padded `H` component of `lengthODE2Fam`. -/
@[expose] def ode2HP {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1)) :
    LayeredCircuitFam (p + 1) :=
  H.padDepth (ode2Depth G K H) (le_trans (le_max_left _ _) (le_max_right _ _))

/-- Plain-`ℕ` layer-0 gate function for `lengthODE2Fam`. -/
@[expose] def ode2Gate0 {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n w : ℕ) : LayeredGateKind :=
  let GP := ode2GP G K H
  let KT := ode2KT G K H
  let HP := ode2HP G K H
  let WG := (n + 2) ^ G.deg
  let WKT := (n + 2) ^ (K.deg + 2)
  let WH := (n + 2) ^ H.deg
  let offX := WG + WKT + n * WH
  if hwG : w < WG then
    match (GP.circ n).gate0 ⟨w, (GP.hwidth n).symm ▸ hwG⟩ with
    | .input pos => .input (n + pos)
    | .not pos => .not (n + pos)
    | g => g
  else if hwK : w < WG + WKT then
    match (KT.circ n).gate0 ⟨w - WG, by
      dsimp [KT, ode2KT, ode2KP, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]; omega⟩ with
    | .input pos => .input (n + pos)
    | .not pos => .not (n + pos)
    | g => g
  else if hwH : w < offX then
    have hWH : 0 < WH := Nat.pos_of_ne_zero (by positivity)
    let u := (w - (WG + WKT)) / WH
    let r := (w - (WG + WKT)) % WH
    have hr : r < (HP.circ n).width := by rw [HP.hwidth n]; exact Nat.mod_lt _ hWH
    match (HP.circ n).gate0 ⟨r, hr⟩ with
    | .input pos => if pos < n then .const (decide (pos < u)) else .input pos
    | .not pos => if pos < n then .const (decide (u ≤ pos)) else .not pos
    | g => g
  else if w < offX + n then .input (w - offX)
  else if w < offX + 2 * n then .not (w - (offX + n))
  else .const false

/-- Plain-`ℕ` internal-layer gate function for `lengthODE2Fam`. -/
@[expose] def ode2GateLayer {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e w : ℕ) : LayeredGateKind :=
  let D := ode2Depth G K H
  let GP := ode2GP G K H
  let KT := ode2KT G K H
  let HP := ode2HP G K H
  let WG := (n + 2) ^ G.deg
  let WKT := (n + 2) ^ (K.deg + 2)
  let WH := (n + 2) ^ H.deg
  let offX := WG + WKT + n * WH
  if he : e < D then
    if hwG : w < WG then
      (GP.circ n).gateLayer ⟨e, he⟩ ⟨w, (GP.hwidth n).symm ▸ hwG⟩
    else if hwK : w < WG + WKT then
      (KT.circ n).gateLayer ⟨e, he⟩ ⟨w - WG, by
        dsimp [KT, ode2KT, ode2KP, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]; omega⟩
    else if hwH : w < offX then
      have hWH : 0 < WH := Nat.pos_of_ne_zero (by positivity)
      let r := (w - (WG + WKT)) % WH
      (HP.circ n).gateLayer ⟨e, he⟩ ⟨r, by rw [HP.hwidth n]; exact Nat.mod_lt _ hWH⟩
    else if e = 0 ∧ offX ≤ w ∧ w ≤ offX + n then .and
    else .or
  else if e = D then .and
  else if e = D + 1 then .and
  else .or

/-- Plain-`ℕ` edge function for `lengthODE2Fam`. -/
@[expose] def ode2Edge {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e u w : ℕ) : Bool :=
  let D := ode2Depth G K H
  let GP := ode2GP G K H
  let KP := ode2KP G K H
  let KT := ode2KT G K H
  let HP := ode2HP G K H
  let WG := (n + 2) ^ G.deg
  let WK0 := (n + 2) ^ K.deg
  let WKT := (n + 2) ^ (K.deg + 2)
  let WH := (n + 2) ^ H.deg
  let offX := WG + WKT + n * WH
  let offF := offX + 2 * n + 1
  let offLX1 := WG + WK0 + 1 + n
  let offF1 := offLX1 + n + 1
  let S1 := (WK0 + 1) * (n + 1)
  if he : e < D then
    if hwG : w < WG then
      if huG : u < WG then
        (GP.circ n).edge ⟨e, he⟩ ⟨u, (GP.hwidth n).symm ▸ huG⟩ ⟨w, (GP.hwidth n).symm ▸ hwG⟩
      else false
    else if hwK : w < WG + WKT then
      if huK : WG ≤ u ∧ u < WG + WKT then
        (KT.circ n).edge ⟨e, he⟩
          ⟨u - WG, by
            dsimp [KT, ode2KT, ode2KP, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]
            omega⟩
          ⟨w - WG, by
            dsimp [KT, ode2KT, ode2KP, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]
            omega⟩
      else false
    else if hwH : w < offX then
      have hWH : 0 < WH := Nat.pos_of_ne_zero (by positivity)
      let idxW := (w - (WG + WKT)) / WH
      let rW := (w - (WG + WKT)) % WH
      if huH : WG + WKT ≤ u ∧ u < offX ∧ (u - (WG + WKT)) / WH = idxW then
        let rU := (u - (WG + WKT)) % WH
        (HP.circ n).edge ⟨e, he⟩
          ⟨rU, by rw [HP.hwidth n]; exact Nat.mod_lt _ hWH⟩
          ⟨rW, by rw [HP.hwidth n]; exact Nat.mod_lt _ hWH⟩
      else false
    else if e = 0 ∧ offX ≤ w ∧ w ≤ offX + n then
      let L := w - offX
      decide ((L = 0 ∧ offX + n ≤ u ∧ u < offX + 2 * n) ∨
        (1 ≤ L ∧ (u = offX + (L - 1) ∨ (offX + n + L ≤ u ∧ u < offX + 2 * n))))
    else if 1 ≤ e ∧ offX ≤ w ∧ w ≤ offX + n then
      decide (u = w)
    else false
  else if e = D then
    -- Layer `D + 1` (all `.and`): G passthrough, `isLen_k(M)`, `h_u`, `isLen_x(L)`, `offF1`.
    if w < WG then decide (u = w)
    else if w ≤ WG + WK0 then
      let M := w - WG
      if M ≤ (KP.circ n).outWidth then
        decide ((1 ≤ M ∧ u = WG + 2 * (M - 1)) ∨
          (∃ j < (KP.circ n).outWidth, M ≤ j ∧ u = WG + 2 * j + 1))
      else decide (u = offF)
    else if w < WG + WK0 + 1 + n then
      let idx := w - (WG + WK0 + 1)
      if 0 < (HP.circ n).outWidth then decide (u = WG + WKT + idx * WH)
      else decide (u = offF)
    else if w ≤ offLX1 + n then
      decide (u = offX + (w - offLX1))
    else if w = offF1 then decide (u = offF)
    else false
  else if e = D + 1 then
    -- Layer `D + 2` (all `.and`): Block A `(M, L, r)` and Block B `(M, L, v)`.
    if w < S1 * WG then
      let q := w / WG
      let r := w % WG
      let M := q / (n + 1)
      let L := q % (n + 1)
      decide (u = WG + M ∨ u = offLX1 + L ∨
        (r < (GP.circ n).outWidth ∧ u = r) ∨ (¬(r < (GP.circ n).outWidth) ∧ u = offF1))
    else if w < S1 * WG + S1 * n then
      let w' := w - S1 * WG
      let q := w' / n
      let v := w' % n
      let M := q / (n + 1)
      let L := q % (n + 1)
      decide (u = WG + M ∨ u = offLX1 + L ∨ u = WG + WK0 + 1 + v)
    else false
  else
    -- Layer `D + 3` (all `.or`): output bit `w`.
    if u < S1 * WG then
      let q := u / WG
      let r := u % WG
      let M := q / (n + 1)
      let L := q % (n + 1)
      decide (w = M * L + r)
    else if u < S1 * WG + S1 * n then
      let u' := u - S1 * WG
      let q := u' / n
      let v := u' % n
      let M := q / (n + 1)
      let L := q % (n + 1)
      decide (1 ≤ M ∧ v < L ∧ w + M * (v + 1) = M * L)
    else false

/-- Unified `ℓ-ODE₂` circuit family `lengthODE2Fam G K H` computing `lengthODE2 g k h`. -/
@[expose] def lengthODE2Fam {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) : LayeredCircuitFam (p + 1) :=
  let D := ode2Depth G K H
  let GP := ode2GP G K H
  let KP := ode2KP G K H
  { depth := D + 3
    deg := G.deg + K.deg + H.deg + 5
    circ n :=
      { depth := D + 3
        width := (n + 2) ^ (G.deg + K.deg + H.deg + 5)
        outWidth := n * (KP.circ n).outWidth + (GP.circ n).outWidth
        hout_le := by
          have h1 : (KP.circ n).outWidth ≤ (n + 2) ^ K.deg :=
            (KP.hwidth n) ▸ (KP.circ n).hout_le
          have h2 : (GP.circ n).outWidth ≤ (n + 2) ^ G.deg :=
            (GP.hwidth n) ▸ (GP.circ n).hout_le
          have hmul : n * (KP.circ n).outWidth ≤ n * (n + 2) ^ K.deg :=
            Nat.mul_le_mul_left n h1
          exact (Nat.add_le_add hmul h2).trans (ode2_out_width_le n G.deg K.deg H.deg)
        gate0 w := ode2Gate0 G K H n w.1
        hgate0 w := by
          dsimp only [ode2Gate0]
          split_ifs with hwG hwK hwH h1 h2
          · rcases (ode2GP G K H |>.circ n).hgate0 _ with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩
            · rw [hg]; exact Or.inl ⟨n + pos, by nlinarith, Or.inl rfl⟩
            · rw [hg]; exact Or.inl ⟨n + pos, by nlinarith, Or.inr rfl⟩
            · rw [hg]; exact Or.inr ⟨val, rfl⟩
          · rcases (ode2KT G K H |>.circ n).hgate0 _ with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩
            · rw [hg]; exact Or.inl ⟨n + pos, by nlinarith, Or.inl rfl⟩
            · rw [hg]; exact Or.inl ⟨n + pos, by nlinarith, Or.inr rfl⟩
            · rw [hg]; exact Or.inr ⟨val, rfl⟩
          · rcases (ode2HP G K H |>.circ n).hgate0 _ with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩
            · rw [hg]; dsimp only
              split_ifs
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl ⟨pos, hp, Or.inl rfl⟩
            · rw [hg]; dsimp only
              split_ifs
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl ⟨pos, hp, Or.inr rfl⟩
            · rw [hg]; exact Or.inr ⟨val, rfl⟩
          · exact Or.inl ⟨w.1 - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg),
              lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left n (Nat.succ_pos p)), Or.inl rfl⟩
          · exact Or.inl ⟨w.1 - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) +
              n * (n + 2) ^ H.deg + n),
              lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left n (Nat.succ_pos p)), Or.inr rfl⟩
          · exact Or.inr ⟨false, rfl⟩
        gateLayer e w := ode2GateLayer G K H n e.1 w.1
        hgateLayer e w := by
          dsimp only [ode2GateLayer]
          split_ifs with he hwG hwK hwH hl1 heD heD1
          · exact (ode2GP G K H |>.circ n).hgateLayer _ _
          · exact (ode2KT G K H |>.circ n).hgateLayer _ _
          · exact (ode2HP G K H |>.circ n).hgateLayer _ _
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        edge e u w := ode2Edge G K H n e.1 u.1 w.1 }
    hdepth _ := rfl
    hwidth _ := rfl }

theorem lengthODE2Fam_isPureAC {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) (hG : G.IsPureAC) (hK : K.IsPureAC) (hH : H.IsPureAC) :
    (lengthODE2Fam G K H).IsPureAC := by
  intro n e w
  dsimp only [lengthODE2Fam, ode2GateLayer]
  split_ifs with he hwG hwK hwH hl1 heD heD1
  · exact G.padDepth_isPureAC _ _ hG n ⟨e.1, he⟩ _
  · exact (ode2KP G K H).twinFam_isPureAC (K.padDepth_isPureAC _ _ hK) n ⟨e.1, he⟩ _
  · exact H.padDepth_isPureAC _ _ hH n ⟨e.1, he⟩ _
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-! ### Correctness of `lengthODE2Fam` -/

theorem encodeArgs_cons_shift {p : ℕ} (n : ℕ) (x : ℕ) (y : Fin p → ℕ)
    (pos : ℕ) (hp : pos < p * n) :
    encodeArgs n (Fin.cons x y) ⟨n + pos, by nlinarith⟩ = encodeArgs n y ⟨pos, hp⟩ := by
  have hn : 0 < n := by
    by_contra h; push Not at h; have hn0 : n = 0 := by omega
    rw [hn0, mul_zero] at hp; omega
  let i : Fin p := ⟨pos / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let r : Fin n := ⟨pos % n, Nat.mod_lt pos hn⟩
  have hpos_eq : pos = i.1 * n + r.1 := by
    dsimp [i, r]; have := Nat.div_add_mod pos n; linarith
  have h1 : (⟨pos, hp⟩ : Fin (p * n)) = ⟨i.1 * n + r.1, by nlinarith [i.isLt, r.isLt]⟩ := by
    ext; exact hpos_eq
  have h2 : (⟨n + pos, by nlinarith⟩ : Fin ((p + 1) * n)) =
      ⟨i.succ.1 * n + r.1, by nlinarith [i.succ.isLt, r.isLt]⟩ := by
    ext; dsimp [Fin.succ]; nlinarith
  rw [h1, h2, encodeArgs_apply y i r, encodeArgs_apply (Fin.cons x y) i.succ r]
  simp

theorem encodeArgs_cons_tail_eq {p : ℕ} (n : ℕ) (x₁ x₂ : ℕ) (y : Fin p → ℕ)
    (pos : ℕ) (hge : n ≤ pos) (hp : pos < (p + 1) * n) :
    encodeArgs n (Fin.cons x₁ y) ⟨pos, hp⟩ = encodeArgs n (Fin.cons x₂ y) ⟨pos, hp⟩ := by
  have hmul : (p + 1) * n = p * n + n := by ring
  have hpos_lt : pos - n < p * n := by omega
  have heq : (⟨pos, hp⟩ : Fin ((p + 1) * n)) = ⟨n + (pos - n), by omega⟩ := by ext; dsimp; omega
  rw [heq, encodeArgs_cons_shift n x₁ y (pos - n) hpos_lt,
    encodeArgs_cons_shift n x₂ y (pos - n) hpos_lt]

private theorem ode2_H_block_bounds {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) (n u r : ℕ) (hu : u < n) (hr : r < (n + 2) ^ H.deg) :
    let WG := (n + 2) ^ G.deg
    let WKT := (n + 2) ^ (K.deg + 2)
    let WH := (n + 2) ^ H.deg
    ¬(WG + WKT + u * WH + r < WG) ∧
      ¬(WG + WKT + u * WH + r < WG + WKT) ∧
      WG + WKT + u * WH + r < WG + WKT + n * WH ∧
      WG + WKT + u * WH + r - (WG + WKT) = u * WH + r ∧
      (u * WH + r) / WH = u ∧
      (u * WH + r) % WH = r := by
  intro WG WKT WH
  have hWH : 0 < WH := Nat.pos_of_ne_zero (by positivity)
  refine ⟨by omega, by omega, ?_, by omega, ?_, ?_⟩
  · have hr' : r < WH := hr
    have hmul : (u + 1) * WH ≤ n * WH := Nat.mul_le_mul_right WH hu
    linarith
  · rw [mul_comm, Nat.mul_add_div hWH, Nat.div_eq_of_lt hr, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem ode2Gate0_H {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n u r : ℕ) (hu : u < n) (hr : r < (n + 2) ^ H.deg) :
    ode2Gate0 G K H n ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r) =
      match (ode2HP G K H |>.circ n).gate0
          ⟨r, by rw [(ode2HP G K H).hwidth n]; exact hr⟩ with
      | .input pos => if pos < n then .const (decide (pos < u)) else .input pos
      | .not pos => if pos < n then .const (decide (u ≤ pos)) else .not pos
      | g => g := by
  obtain ⟨h1, h2, h3, hsub, hdiv, hmod⟩ := ode2_H_block_bounds G K H n u r hu hr
  dsimp only [ode2Gate0]
  simp only [h1, h2, h3, ↓reduceDIte, hsub, hdiv, hmod]

theorem ode2GateLayer_H {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e u r : ℕ) (he : e < ode2Depth G K H) (hu : u < n) (hr : r < (n + 2) ^ H.deg) :
    ode2GateLayer G K H n e ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r) =
      (ode2HP G K H |>.circ n).gateLayer ⟨e, by rw [(ode2HP G K H).hdepth n]; exact he⟩
        ⟨r, by rw [(ode2HP G K H).hwidth n]; exact hr⟩ := by
  obtain ⟨h1, h2, h3, hsub, _, hmod⟩ := ode2_H_block_bounds G K H n u r hu hr
  dsimp only [ode2GateLayer]
  simp only [he, h1, h2, h3, ↓reduceDIte, hsub, hmod]

theorem ode2Edge_H {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e a u r : ℕ) (he : e < ode2Depth G K H) (hu : u < n) (hr : r < (n + 2) ^ H.deg) :
    ode2Edge G K H n e a ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r) =
      if (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) ≤ a ∧
          a < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ∧
          (a - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg = u then
        (ode2HP G K H |>.circ n).edge ⟨e, by rw [(ode2HP G K H).hdepth n]; exact he⟩
          ⟨(a - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg, by
            rw [(ode2HP G K H).hwidth n]
            exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))⟩
          ⟨r, by rw [(ode2HP G K H).hwidth n]; exact hr⟩
      else false := by
  obtain ⟨h1, h2, h3, hsub, hdiv, hmod⟩ := ode2_H_block_bounds G K H n u r hu hr
  dsimp only [ode2Edge]
  simp only [he, h1, h2, h3, ↓reduceDIte, hsub, hdiv, hmod]
  split_ifs <;> rfl


end Papers.lipics_mfcs_2024_10
