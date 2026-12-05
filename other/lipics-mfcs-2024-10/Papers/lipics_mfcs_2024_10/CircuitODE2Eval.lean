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

public import «Papers».lipics_mfcs_2024_10.CircuitODE2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation Soundness of `lengthODE2Fam`

Proves `lengthODE2Fam_computes`: the layered circuit family `lengthODE2Fam G K H`
faithfully computes `lengthODE2 g k h` whenever `h ≤ 1` and `h(x, y) ≠ 0 → k(y) ≠ 0`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

private theorem ode2_off_lt_width {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) (n : ℕ) :
    (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 2 ≤
      ((lengthODE2Fam G K H).circ n).width :=
  ode2_lower_width_le n G.deg K.deg H.deg

private theorem ode2_H_idx_lt {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n u r : ℕ) (hu : u < n) (hr : r < (n + 2) ^ H.deg) :
    (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r <
      (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg := by
  have hmul : (u + 1) * (n + 2) ^ H.deg ≤ n * (n + 2) ^ H.deg :=
    Nat.mul_le_mul_right ((n + 2) ^ H.deg) hu
  rw [Nat.add_one_mul] at hmul
  omega

private theorem ode2_q_lt_S1 (n WK0 M L : ℕ) (hM : M ≤ WK0) (hL : L ≤ n) :
    M * (n + 1) + L < (WK0 + 1) * (n + 1) := by
  have hmul : (M + 1) * (n + 1) ≤ (WK0 + 1) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.add_le_add_right hM 1)
  rw [Nat.add_one_mul] at hmul
  omega

private theorem ode2_A_idx_lt (n WK0 WG M L r : ℕ) (hM : M ≤ WK0) (hL : L ≤ n) (hr : r < WG) :
    (M * (n + 1) + L) * WG + r < (WK0 + 1) * (n + 1) * WG := by
  have hq : M * (n + 1) + L + 1 ≤ (WK0 + 1) * (n + 1) := ode2_q_lt_S1 n WK0 M L hM hL
  have hmul := Nat.mul_le_mul_right WG hq
  rw [Nat.add_one_mul] at hmul
  omega

private theorem ode2_B_idx_lt (n WK0 M L u : ℕ) (hM : M ≤ WK0) (hL : L ≤ n) (hu : u < n) :
    (M * (n + 1) + L) * n + u < (WK0 + 1) * (n + 1) * n := by
  have hq : M * (n + 1) + L + 1 ≤ (WK0 + 1) * (n + 1) := ode2_q_lt_S1 n WK0 M L hM hL
  have hmul := Nat.mul_le_mul_right n hq
  rw [Nat.add_one_mul] at hmul
  omega

private theorem ode2Gate0_G {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n w : ℕ) (hw : w < (n + 2) ^ G.deg) :
    ode2Gate0 G K H n w =
      match ((ode2GP G K H).circ n).gate0 ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hw⟩ with
      | .input pos => .input (n + pos)
      | .not pos => .not (n + pos)
      | g => g := by
  dsimp only [ode2Gate0]; simp only [hw, ↓reduceDIte]; rfl

private theorem ode2Gate0_K {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n a : ℕ) (ha : a < (n + 2) ^ (K.deg + 2)) :
    ode2Gate0 G K H n ((n + 2) ^ G.deg + a) =
      match ((ode2KT G K H).circ n).gate0 ⟨a, ((ode2KT G K H).hwidth n).symm ▸ ha⟩ with
      | .input pos => .input (n + pos)
      | .not pos => .not (n + pos)
      | g => g := by
  dsimp only [ode2Gate0]
  have h1 : ¬((n + 2) ^ G.deg + a < (n + 2) ^ G.deg) := by omega
  have h2 : (n + 2) ^ G.deg + a < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
  have hsub : (n + 2) ^ G.deg + a - (n + 2) ^ G.deg = a := by omega
  simp only [h1, h2, ↓reduceDIte, hsub]; rfl

private theorem ode2Gate0_offF {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n : ℕ) :
    ode2Gate0 G K H n
      ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1) =
        .const false := by
  dsimp only [ode2Gate0]
  have h1 : ¬((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1 <
      (n + 2) ^ G.deg) := by omega
  have h2 : ¬((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1 <
      (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
  have h3 : ¬((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1 <
      (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by omega
  have h4 : ¬((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1 <
      (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by omega
  have h5 : ¬((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n + 1 <
      (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n) := by omega
  simp only [h1, h2, h3, ↓reduceDIte, h4, h5, ↓reduceIte]

private theorem ode2GateLayer_G {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) (n e w : ℕ) (he : e < ode2Depth G K H)
    (hw : w < (n + 2) ^ G.deg) :
    ode2GateLayer G K H n e w =
      ((ode2GP G K H).circ n).gateLayer ⟨e, he⟩ ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hw⟩ := by
  dsimp only [ode2GateLayer]; simp only [he, hw, ↓reduceDIte]

private theorem ode2Edge_G {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e u w : ℕ) (he : e < ode2Depth G K H) (hw : w < (n + 2) ^ G.deg) :
    ode2Edge G K H n e u w =
      if hu : u < (n + 2) ^ G.deg then
        ((ode2GP G K H).circ n).edge ⟨e, he⟩ ⟨u, ((ode2GP G K H).hwidth n).symm ▸ hu⟩
          ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hw⟩
      else false := by
  dsimp only [ode2Edge]; simp only [he, hw, ↓reduceDIte]

private theorem ode2GateLayer_K {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1)) (n e a : ℕ) (he : e < ode2Depth G K H)
    (ha : a < (n + 2) ^ (K.deg + 2)) :
    ode2GateLayer G K H n e ((n + 2) ^ G.deg + a) =
      ((ode2KT G K H).circ n).gateLayer ⟨e, he⟩ ⟨a, ((ode2KT G K H).hwidth n).symm ▸ ha⟩ := by
  dsimp only [ode2GateLayer]
  have h1 : ¬((n + 2) ^ G.deg + a < (n + 2) ^ G.deg) := by omega
  have h2 : (n + 2) ^ G.deg + a < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
  have hsub : (n + 2) ^ G.deg + a - (n + 2) ^ G.deg = a := by omega
  simp only [he, h1, h2, ↓reduceDIte, hsub]

private theorem ode2Edge_K {p : ℕ} (G K : LayeredCircuitFam p) (H : LayeredCircuitFam (p + 1))
    (n e u a : ℕ) (he : e < ode2Depth G K H) (ha : a < (n + 2) ^ (K.deg + 2)) :
    ode2Edge G K H n e u ((n + 2) ^ G.deg + a) =
      if hu : (n + 2) ^ G.deg ≤ u ∧ u < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) then
        ((ode2KT G K H).circ n).edge ⟨e, he⟩
          ⟨u - (n + 2) ^ G.deg, by
            rw [(ode2KT G K H).hwidth n]; exact Nat.sub_lt_left_of_lt_add hu.1 hu.2⟩
          ⟨a, ((ode2KT G K H).hwidth n).symm ▸ ha⟩
      else false := by
  dsimp only [ode2Edge]
  have h1 : ¬((n + 2) ^ G.deg + a < (n + 2) ^ G.deg) := by omega
  have h2 : (n + 2) ^ G.deg + a < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
  have hsub : (n + 2) ^ G.deg + a - (n + 2) ^ G.deg = a := by omega
  simp only [he, h1, h2, ↓reduceDIte, hsub]

theorem lengthODE2Fam_computes {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1))
    {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hG : G.Computes g) (hK : K.Computes k) (hH : H.Computes h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    (lengthODE2Fam G K H).Computes (lengthODE2 g k h) := by
  intro n v hv
  set D := ode2Depth G K H
  set GP := ode2GP G K H
  set KP := ode2KP G K H
  set KT := ode2KT G K H
  set HP := ode2HP G K H
  set WG := (n + 2) ^ G.deg
  set WK0 := (n + 2) ^ K.deg
  set WKT := (n + 2) ^ (K.deg + 2)
  set WH := (n + 2) ^ H.deg
  set offX := WG + WKT + n * WH
  set offF := offX + 2 * n + 1
  set offLX1 := WG + WK0 + 1 + n
  set offF1 := offLX1 + n + 1
  set S1 := (WK0 + 1) * (n + 1)
  set x := v 0
  set y : Fin p → ℕ := Fin.tail v
  have hv_eq : v = Fin.cons x y := (Fin.cons_self_tail v).symm
  have hx_len : binLen x ≤ n := hv 0
  have hy_len : ∀ i : Fin p, binLen (y i) ≤ n := fun i ↦ hv i.succ
  have hWG_pos : 0 < WG := Nat.pos_of_ne_zero (by positivity)
  have hWH_pos : 0 < WH := Nat.pos_of_ne_zero (by positivity)
  have hLow : offF + 1 ≤ ((lengthODE2Fam G K H).circ n).width := by
    dsimp only [lengthODE2Fam]; exact ode2_lower_width_le n G.deg K.deg H.deg
  have hL2W : S1 * WG + S1 * n ≤ ((lengthODE2Fam G K H).circ n).width := by
    dsimp only [lengthODE2Fam]
    have hEq : S1 * WG + S1 * n = (WK0 + 1) * (n + 1) * (WG + n) := by ring
    rw [hEq]; exact ode2_layer2_width_le n G.deg K.deg H.deg
  have hWK0_le_WKT : WK0 + 1 ≤ WKT := by
    have hsq : 4 ≤ (n + 2) ^ 2 := by
      have : 2 ≤ n + 2 := by omega
      rw [sq]; exact Nat.mul_le_mul this this
    have h1 : 1 ≤ WK0 := Nat.one_le_pow _ _ (by omega)
    have hmul : WK0 * 4 ≤ WK0 * (n + 2) ^ 2 := Nat.mul_le_mul_left WK0 hsq
    have hpow : WKT = WK0 * (n + 2) ^ 2 := by dsimp [WK0, WKT]; rw [pow_add]
    omega
  have hL1W : offF1 + 1 ≤ ((lengthODE2Fam G K H).circ n).width := by omega
  have hGPw : (GP.circ n).width = WG := GP.hwidth n
  have hKPw : (KP.circ n).width = WK0 := KP.hwidth n
  have hKTw : (KT.circ n).width = WKT := KT.hwidth n
  have hHPw : (HP.circ n).width = WH := HP.hwidth n
  have hGPw_lt : ∀ a : Fin (GP.circ n).width, a.1 < WG := fun a ↦ hGPw ▸ a.isLt
  have hKPw_lt : ∀ a : Fin (KP.circ n).width, a.1 < WK0 := fun a ↦ hKPw ▸ a.isLt
  have hKTw_lt : ∀ a : Fin (KT.circ n).width, a.1 < WKT := fun a ↦ hKTw ▸ a.isLt
  have hHPw_lt : ∀ a : Fin (HP.circ n).width, a.1 < WH := fun a ↦ hHPw ▸ a.isLt
  have hH_lt_offX : ∀ u < n, ∀ r < WH, WG + WKT + u * WH + r < offX :=
    fun u hu r hr ↦ ode2_H_idx_lt G K H n u r hu hr
  have hH_lt_W : ∀ u < n, ∀ r < WH,
      WG + WKT + u * WH + r < ((lengthODE2Fam G K H).circ n).width :=
    fun u hu r hr ↦ lt_of_lt_of_le (by have := hH_lt_offX u hu r hr; omega) hLow
  have hD1 : 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 1: Lower layers `0 .. D`: GP, KT, H_u, isLen_x(L), and offF
  have hLower : ∀ ℓ ≤ D,
      (∀ (a : Fin (GP.circ n).width),
        ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ ⟨a.1, by omega⟩ =
          (GP.circ n).evalLayer (encodeArgs n y) ℓ a) ∧
      (∀ (a : Fin (KT.circ n).width),
        ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ ⟨WG + a.1, by omega⟩ =
          (KT.circ n).evalLayer (encodeArgs n y) ℓ a) ∧
      (∀ (u : ℕ) (hu : u < n) (a : Fin (HP.circ n).width),
        ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ
          ⟨WG + WKT + u * WH + a.1, hH_lt_W u hu a.1 (hHPw_lt a)⟩ =
          (HP.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) ℓ a) ∧
      (1 ≤ ℓ → ∀ L (hLn : L ≤ n),
        ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ ⟨offX + L, by omega⟩ =
          decide (binLen x = L)) ∧
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ ⟨offF, by omega⟩ = false := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun u hu a ↦ ?_, fun h1 _ _ ↦ by omega, ?_⟩
      · have ha : a.1 < WG := hGPw_lt a
        dsimp only [LayeredCircuit.evalLayer]
        change (match ode2Gate0 G K H n a.1 with
          | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        rw [ode2Gate0_G G K H n a.1 ha]
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin ((GP.circ n).width)) = a := fun _ ↦ rfl
        rw [ha_eq, hv_eq]
        rcases (GP.circ n).hgate0 a with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg]
        · dsimp only
          have hp' : n + pos < (p + 1) * n := by
            have : n + p * n = (p + 1) * n := by ring
            omega
          simp only [hp, hp', ↓reduceDIte]
          exact encodeArgs_cons_shift n x y pos hp
        · dsimp only
          have hp' : n + pos < (p + 1) * n := by
            have : n + p * n = (p + 1) * n := by ring
            omega
          simp only [hp, hp', ↓reduceDIte]
          rw [encodeArgs_cons_shift n x y pos hp]
      · have ha : a.1 < WKT := hKTw_lt a
        dsimp only [LayeredCircuit.evalLayer]
        change (match ode2Gate0 G K H n (WG + a.1) with
          | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        rw [ode2Gate0_K G K H n a.1 ha]
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin ((KT.circ n).width)) = a := fun _ ↦ rfl
        rw [ha_eq, hv_eq]
        rcases (KT.circ n).hgate0 a with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg]
        · dsimp only
          have hp' : n + pos < (p + 1) * n := by
            have : n + p * n = (p + 1) * n := by ring
            omega
          simp only [hp, hp', ↓reduceDIte]
          exact encodeArgs_cons_shift n x y pos hp
        · dsimp only
          have hp' : n + pos < (p + 1) * n := by
            have : n + p * n = (p + 1) * n := by ring
            omega
          simp only [hp, hp', ↓reduceDIte]
          rw [encodeArgs_cons_shift n x y pos hp]
      · have ha : a.1 < WH := hHPw_lt a
        dsimp only [LayeredCircuit.evalLayer]
        change (match ode2Gate0 G K H n (WG + WKT + u * WH + a.1) with
          | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = _
        rw [ode2Gate0_H G K H n u a.1 hu ha]
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin ((HP.circ n).width)) = a := fun _ ↦ rfl
        rw [ha_eq, hv_eq]
        rcases (HP.circ n).hgate0 a with ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg]
        · dsimp only
          simp only [hp, ↓reduceDIte]
          split_ifs with hlt
          · have hlt' : pos < (p + 1) * n := by omega
            have henc := encodeArgs_apply (Fin.cons (alpha u) y) 0 ⟨pos, hlt⟩
            have hpos_eq : (⟨pos, hp⟩ : Fin ((p + 1) * n)) =
                ⟨(0 : Fin (p + 1)).1 * n + pos, by simpa using hlt'⟩ := by ext; simp
            rw [hpos_eq, henc, Fin.cons_zero, bitOf_alpha]
            by_cases hpu : pos < u <;> simp [hpu]
          · simp only [hp, ↓reduceDIte]
            exact encodeArgs_cons_tail_eq n x (alpha u) y pos (by omega) hp
        · dsimp only
          simp only [hp, ↓reduceDIte]
          split_ifs with hlt
          · have hlt' : pos < (p + 1) * n := by omega
            have henc := encodeArgs_apply (Fin.cons (alpha u) y) 0 ⟨pos, hlt⟩
            have hpos_eq : (⟨pos, hp⟩ : Fin ((p + 1) * n)) =
                ⟨(0 : Fin (p + 1)).1 * n + pos, by simpa using hlt'⟩ := by ext; simp
            rw [hpos_eq, henc, Fin.cons_zero, bitOf_alpha]
            by_cases hpu : pos < u
            · have hnot : ¬(u ≤ pos) := by omega
              simp [hpu, hnot]
            · have hge : u ≤ pos := by omega
              simp [hpu, hge]
          · simp only [hp, ↓reduceDIte]
            rw [encodeArgs_cons_tail_eq n x (alpha u) y pos (by omega) hp]
      · dsimp only [LayeredCircuit.evalLayer]
        change (match ode2Gate0 G K H n offF with
          | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
          | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
          | .const b => b
          | _ => false) = false
        rw [ode2Gate0_offF G K H n]
    | succ ℓ ih =>
      have hℓ_lt : ℓ < D := hℓ
      have ih' := ih (Nat.le_of_lt hℓ_lt)
      have hℓ_c : ℓ < ((lengthODE2Fam G K H).circ n).depth := by dsimp only [lengthODE2Fam]; omega
      refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun u hu a ↦ ?_, fun _ L hLn ↦ ?_, ?_⟩
      · -- GP layer `ℓ + 1`
        have ha : a.1 < WG := hGPw_lt a
        have hℓ_G : ℓ < (GP.circ n).depth := hℓ_lt
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin (GP.circ n).width) = a := fun _ ↦ rfl
        have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨ℓ, hℓ_c⟩ ⟨a.1, by omega⟩ =
            (GP.circ n).gateLayer ⟨ℓ, hℓ_G⟩ a := by
          change ode2GateLayer G K H n ℓ a.1 = _
          rw [ode2GateLayer_G G K H n ℓ a.1 hℓ_lt ha, ha_eq]
        have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
            ((lengthODE2Fam G K H).circ n).edge ⟨ℓ, hℓ_c⟩ b ⟨a.1, by omega⟩ =
              if hb : b.1 < WG then (GP.circ n).edge ⟨ℓ, hℓ_G⟩ ⟨b.1, hGPw.symm ▸ hb⟩ a
              else false := fun b ↦ by
          change ode2Edge G K H n ℓ b.1 a.1 = _
          rw [ode2Edge_G G K H n ℓ b.1 a.1 hℓ_lt ha, ha_eq]
        conv_lhs => rw [LayeredCircuit.evalLayer]
        conv_rhs => rw [LayeredCircuit.evalLayer]
        simp only [hℓ_c, hℓ_G, ↓reduceDIte, hgl, hed]
        let emb : Fin (GP.circ n).width → Fin ((lengthODE2Fam G K H).circ n).width :=
          fun b ↦ ⟨b.1, by omega⟩
        have hemb_inj : Function.Injective emb := fun _ _ h ↦
          Fin.ext (congrArg (fun z : Fin ((lengthODE2Fam G K H).circ n).width ↦ z.1) h)
        rcases (GP.circ n).hgateLayer ⟨ℓ, hℓ_G⟩ a with hg | hg | hg <;> rw [hg]
        · simp only [decide_eq_decide]; constructor
          · intro hall b hb
            have hbw : (emb b).1 < WG := hGPw_lt b
            have h1 := hall (emb b) (by simp only [hbw, ↓reduceDIte]; exact hb)
            rw [ih'.1 b] at h1; exact h1
          · intro hall b hb
            by_cases hbw : b.1 < WG
            · simp only [hbw, ↓reduceDIte] at hb
              have hbeq : b = emb ⟨b.1, hGPw.symm ▸ hbw⟩ := by ext; rfl
              rw [hbeq, ih'.1 ⟨b.1, hGPw.symm ▸ hbw⟩]; exact hall _ hb
            · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
        · simp only [decide_eq_decide]; constructor
          · rintro ⟨b, hb, hev⟩
            by_cases hbw : b.1 < WG
            · simp only [hbw, ↓reduceDIte] at hb
              have hbeq : b = emb ⟨b.1, hGPw.symm ▸ hbw⟩ := by ext; rfl
              rw [hbeq, ih'.1 ⟨b.1, hGPw.symm ▸ hbw⟩] at hev; exact ⟨_, hb, hev⟩
            · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
          · rintro ⟨b, hb, hev⟩
            have hbw : (emb b).1 < WG := hGPw_lt b
            refine ⟨emb b, by simp only [hbw, ↓reduceDIte]; exact hb, ?_⟩
            rw [ih'.1 b]; exact hev
        · dsimp only
          let S := Finset.univ.filter fun b : Fin (GP.circ n).width ↦
            (GP.circ n).edge ⟨ℓ, hℓ_G⟩ b a = true
          let S1 := S.filter fun b ↦ (GP.circ n).evalLayer (encodeArgs n y) ℓ b = true
          let Q := Finset.univ.filter fun b : Fin ((lengthODE2Fam G K H).circ n).width ↦
            (if hb : b.1 < WG then (GP.circ n).edge ⟨ℓ, hℓ_G⟩ ⟨b.1, hGPw.symm ▸ hb⟩ a
              else false) = true
          let Q1 := Q.filter fun b ↦
            ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ b = true
          have hQ : Q = S.image emb := by
            ext b; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hb; by_cases hbw : b.1 < WG
              · simp only [hbw, ↓reduceDIte] at hb; exact ⟨⟨b.1, hGPw.symm ▸ hbw⟩, hb, by ext; rfl⟩
              · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
            · rintro ⟨b', hb', rfl⟩
              have hbw : (emb b').1 < WG := hGPw_lt b'
              simp only [hbw, ↓reduceDIte]; exact hb'
          have hQ1 : Q1 = S1.image emb := by
            ext b; simp only [Q1, S1, hQ, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨b', hb', rfl⟩, hev⟩; rw [ih'.1 b'] at hev; exact ⟨b', ⟨hb', hev⟩, rfl⟩
            · rintro ⟨b', ⟨hb', hev⟩, rfl⟩; refine ⟨⟨b', hb', rfl⟩, ?_⟩; rw [ih'.1 b']; exact hev
          change decide (Q.card < 2 * Q1.card) = decide (S.card < 2 * S1.card)
          rw [hQ, hQ1, Finset.card_image_of_injective _ hemb_inj,
            Finset.card_image_of_injective _ hemb_inj]
      · -- KT layer `ℓ + 1`
        have ha : a.1 < WKT := hKTw_lt a
        have hℓ_K : ℓ < (KT.circ n).depth := hℓ_lt
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin (KT.circ n).width) = a := fun _ ↦ rfl
        have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨ℓ, hℓ_c⟩ ⟨WG + a.1, by omega⟩ =
            (KT.circ n).gateLayer ⟨ℓ, hℓ_K⟩ a := by
          change ode2GateLayer G K H n ℓ (WG + a.1) = _
          rw [ode2GateLayer_K G K H n ℓ a.1 hℓ_lt ha, ha_eq]
        have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
            ((lengthODE2Fam G K H).circ n).edge ⟨ℓ, hℓ_c⟩ b ⟨WG + a.1, by omega⟩ =
              if hb : WG ≤ b.1 ∧ b.1 < WG + WKT then
                (KT.circ n).edge ⟨ℓ, hℓ_K⟩
                  ⟨b.1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hb.1 hb.2⟩ a
              else false := fun b ↦ by
          change ode2Edge G K H n ℓ b.1 (WG + a.1) = _
          rw [ode2Edge_K G K H n ℓ b.1 a.1 hℓ_lt ha, ha_eq]
        conv_lhs => rw [LayeredCircuit.evalLayer]
        conv_rhs => rw [LayeredCircuit.evalLayer]
        simp only [hℓ_c, hℓ_K, ↓reduceDIte, hgl, hed]
        let emb : Fin (KT.circ n).width → Fin ((lengthODE2Fam G K H).circ n).width :=
          fun b ↦ ⟨WG + b.1, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro b₁ b₂ h; ext
          have := congrArg (fun z : Fin ((lengthODE2Fam G K H).circ n).width ↦ z.1) h
          dsimp [emb] at this; omega
        have hemb_ed : ∀ b : Fin (KT.circ n).width,
            (if hb : WG ≤ (emb b).1 ∧ (emb b).1 < WG + WKT then
              (KT.circ n).edge ⟨ℓ, hℓ_K⟩
                ⟨(emb b).1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hb.1 hb.2⟩ a else false) =
              (KT.circ n).edge ⟨ℓ, hℓ_K⟩ b a := fun b ↦ by
          have hc : WG ≤ (emb b).1 ∧ (emb b).1 < WG + WKT := by dsimp [emb]; omega
          simp only [hc]
          exact congrArg (fun z ↦ (KT.circ n).edge ⟨ℓ, hℓ_K⟩ z a) (Fin.ext (by dsimp [emb]; omega))
        rcases (KT.circ n).hgateLayer ⟨ℓ, hℓ_K⟩ a with hg | hg | hg <;> rw [hg]
        · simp only [decide_eq_decide]; constructor
          · intro hall b hb
            have h1 := hall (emb b) (by rw [hemb_ed b]; exact hb)
            rw [ih'.2.1 b] at h1; exact h1
          · intro hall b hb
            by_cases hbw : WG ≤ b.1 ∧ b.1 < WG + WKT
            · simp only [hbw] at hb
              let b' : Fin (KT.circ n).width :=
                ⟨b.1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hbw.1 hbw.2⟩
              have hbeq : b = emb b' := by ext; dsimp [emb, b']; omega
              rw [hbeq, ih'.2.1 b']; exact hall b' hb
            · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
        · simp only [decide_eq_decide]; constructor
          · rintro ⟨b, hb, hev⟩
            by_cases hbw : WG ≤ b.1 ∧ b.1 < WG + WKT
            · simp only [hbw] at hb
              let b' : Fin (KT.circ n).width :=
                ⟨b.1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hbw.1 hbw.2⟩
              have hbeq : b = emb b' := by ext; dsimp [emb, b']; omega
              rw [hbeq, ih'.2.1 b'] at hev; exact ⟨b', hb, hev⟩
            · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
          · rintro ⟨b, hb, hev⟩
            refine ⟨emb b, by rw [hemb_ed b]; exact hb, ?_⟩; rw [ih'.2.1 b]; exact hev
        · dsimp only
          let S := Finset.univ.filter fun b : Fin (KT.circ n).width ↦
            (KT.circ n).edge ⟨ℓ, hℓ_K⟩ b a = true
          let S1 := S.filter fun b ↦ (KT.circ n).evalLayer (encodeArgs n y) ℓ b = true
          let Q := Finset.univ.filter fun b : Fin ((lengthODE2Fam G K H).circ n).width ↦
            (if hb : WG ≤ b.1 ∧ b.1 < WG + WKT then
              (KT.circ n).edge ⟨ℓ, hℓ_K⟩
                ⟨b.1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hb.1 hb.2⟩ a
              else false) = true
          let Q1 := Q.filter fun b ↦
            ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ b = true
          have hQ : Q = S.image emb := by
            ext b; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hb; by_cases hbw : WG ≤ b.1 ∧ b.1 < WG + WKT
              · simp only [hbw] at hb
                exact ⟨⟨b.1 - WG, hKTw.symm ▸ Nat.sub_lt_left_of_lt_add hbw.1 hbw.2⟩,
                  hb, by ext; dsimp [emb]; omega⟩
              · simp only [hbw, ↓reduceDIte, Bool.false_eq_true] at hb
            · rintro ⟨b', hb', rfl⟩; rw [hemb_ed b']; exact hb'
          have hQ1 : Q1 = S1.image emb := by
            ext b; simp only [Q1, S1, hQ, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨b', hb', rfl⟩, hev⟩; rw [ih'.2.1 b'] at hev; exact ⟨b', ⟨hb', hev⟩, rfl⟩
            · rintro ⟨b', ⟨hb', hev⟩, rfl⟩
              refine ⟨⟨b', hb', rfl⟩, ?_⟩; rw [ih'.2.1 b']; exact hev
          change decide (Q.card < 2 * Q1.card) = decide (S.card < 2 * S1.card)
          rw [hQ, hQ1, Finset.card_image_of_injective _ hemb_inj,
            Finset.card_image_of_injective _ hemb_inj]
      · -- H_u layer `ℓ + 1`
        have ha : a.1 < WH := hHPw_lt a
        have hℓ_H : ℓ < (HP.circ n).depth := hℓ_lt
        have ha_eq : ∀ h, (⟨a.1, h⟩ : Fin (HP.circ n).width) = a := fun _ ↦ rfl
        have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨ℓ, hℓ_c⟩
              ⟨WG + WKT + u * WH + a.1, hH_lt_W u hu a.1 ha⟩ =
            (HP.circ n).gateLayer ⟨ℓ, hℓ_H⟩ a := by
          change ode2GateLayer G K H n ℓ (WG + WKT + u * WH + a.1) = _
          rw [ode2GateLayer_H G K H n ℓ u a.1 hℓ_lt hu ha, ha_eq]
        have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
            ((lengthODE2Fam G K H).circ n).edge ⟨ℓ, hℓ_c⟩ b
              ⟨WG + WKT + u * WH + a.1, hH_lt_W u hu a.1 ha⟩ =
              if WG + WKT ≤ b.1 ∧ b.1 < offX ∧ (b.1 - (WG + WKT)) / WH = u then
                (HP.circ n).edge ⟨ℓ, hℓ_H⟩
                  ⟨(b.1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩ a
              else false := fun b ↦ by
          change ode2Edge G K H n ℓ b.1 (WG + WKT + u * WH + a.1) = _
          rw [ode2Edge_H G K H n ℓ b.1 u a.1 hℓ_lt hu ha, ha_eq]
        conv_lhs => rw [LayeredCircuit.evalLayer]
        conv_rhs => rw [LayeredCircuit.evalLayer]
        simp only [hℓ_c, hℓ_H, ↓reduceDIte, hgl, hed]
        let emb : Fin (HP.circ n).width → Fin ((lengthODE2Fam G K H).circ n).width :=
          fun b ↦ ⟨WG + WKT + u * WH + b.1, hH_lt_W u hu b.1 (hHPw_lt b)⟩
        have hemb_inj : Function.Injective emb := by
          intro b₁ b₂ h; ext
          have := congrArg (fun z : Fin ((lengthODE2Fam G K H).circ n).width ↦ z.1) h
          dsimp [emb] at this; omega
        have hemb_ed : ∀ b : Fin (HP.circ n).width,
            (if WG + WKT ≤ (emb b).1 ∧ (emb b).1 < offX ∧ ((emb b).1 - (WG + WKT)) / WH = u then
              (HP.circ n).edge ⟨ℓ, hℓ_H⟩
                ⟨((emb b).1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩ a
              else false) = (HP.circ n).edge ⟨ℓ, hℓ_H⟩ b a := fun b ↦ by
          have hbWH : b.1 < WH := hHPw_lt b
          have hsub : (emb b).1 - (WG + WKT) = u * WH + b.1 := by dsimp [emb]; omega
          have hdiv : (u * WH + b.1) / WH = u := by
            rw [mul_comm, Nat.mul_add_div hWH_pos, Nat.div_eq_of_lt hbWH, add_zero]
          have hmod : (u * WH + b.1) % WH = b.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbWH]
          have hc : WG + WKT ≤ (emb b).1 ∧ (emb b).1 < offX ∧
              ((emb b).1 - (WG + WKT)) / WH = u :=
            ⟨by dsimp [emb]; omega, hH_lt_offX u hu b.1 hbWH, by rw [hsub, hdiv]⟩
          simp only [hc]
          exact congrArg (fun z ↦ (HP.circ n).edge ⟨ℓ, hℓ_H⟩ z a)
            (Fin.ext (by dsimp only; rw [hsub, hmod]))
        rcases (HP.circ n).hgateLayer ⟨ℓ, hℓ_H⟩ a with hg | hg | hg <;> rw [hg]
        · simp only [decide_eq_decide]; constructor
          · intro hall b hb
            have h1 := hall (emb b) (by rw [hemb_ed b]; exact hb)
            rw [ih'.2.2.1 u hu b] at h1; exact h1
          · intro hall b hb
            by_cases hbc : WG + WKT ≤ b.1 ∧ b.1 < offX ∧ (b.1 - (WG + WKT)) / WH = u
            · simp only [hbc] at hb
              let b' : Fin (HP.circ n).width :=
                ⟨(b.1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩
              have hbeq : b = emb b' := by
                ext; dsimp [emb, b']
                have := Nat.div_add_mod (b.1 - (WG + WKT)) WH
                rw [hbc.2.2, mul_comm] at this; omega
              rw [hbeq, ih'.2.2.1 u hu b']; exact hall b' hb
            · simp only [hbc, ↓reduceIte, Bool.false_eq_true] at hb
        · simp only [decide_eq_decide]; constructor
          · rintro ⟨b, hb, hev⟩
            by_cases hbc : WG + WKT ≤ b.1 ∧ b.1 < offX ∧ (b.1 - (WG + WKT)) / WH = u
            · simp only [hbc] at hb
              let b' : Fin (HP.circ n).width :=
                ⟨(b.1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩
              have hbeq : b = emb b' := by
                ext; dsimp [emb, b']
                have := Nat.div_add_mod (b.1 - (WG + WKT)) WH
                rw [hbc.2.2, mul_comm] at this; omega
              rw [hbeq, ih'.2.2.1 u hu b'] at hev; exact ⟨b', hb, hev⟩
            · simp only [hbc, ↓reduceIte, Bool.false_eq_true] at hb
          · rintro ⟨b, hb, hev⟩
            refine ⟨emb b, by rw [hemb_ed b]; exact hb, ?_⟩; rw [ih'.2.2.1 u hu b]; exact hev
        · dsimp only
          let S := Finset.univ.filter fun b : Fin (HP.circ n).width ↦
            (HP.circ n).edge ⟨ℓ, hℓ_H⟩ b a = true
          let S1 := S.filter fun b ↦
            (HP.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) ℓ b = true
          let Q := Finset.univ.filter fun b : Fin ((lengthODE2Fam G K H).circ n).width ↦
            (if WG + WKT ≤ b.1 ∧ b.1 < offX ∧ (b.1 - (WG + WKT)) / WH = u then
              (HP.circ n).edge ⟨ℓ, hℓ_H⟩
                ⟨(b.1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩ a
              else false) = true
          let Q1 := Q.filter fun b ↦
            ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) ℓ b = true
          have hQ : Q = S.image emb := by
            ext b; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hb
              by_cases hbc : WG + WKT ≤ b.1 ∧ b.1 < offX ∧ (b.1 - (WG + WKT)) / WH = u
              · simp only [hbc] at hb
                refine ⟨⟨(b.1 - (WG + WKT)) % WH, hHPw.symm ▸ Nat.mod_lt _ hWH_pos⟩, hb, ?_⟩
                ext; dsimp [emb]
                have := Nat.div_add_mod (b.1 - (WG + WKT)) WH
                rw [hbc.2.2, mul_comm] at this; omega
              · simp only [hbc, ↓reduceIte, Bool.false_eq_true] at hb
            · rintro ⟨b', hb', rfl⟩; rw [hemb_ed b']; exact hb'
          have hQ1 : Q1 = S1.image emb := by
            ext b; simp only [Q1, S1, hQ, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨b', hb', rfl⟩, hev⟩
              rw [ih'.2.2.1 u hu b'] at hev; exact ⟨b', ⟨hb', hev⟩, rfl⟩
            · rintro ⟨b', ⟨hb', hev⟩, rfl⟩
              refine ⟨⟨b', hb', rfl⟩, ?_⟩; rw [ih'.2.2.1 u hu b']; exact hev
          change decide (Q.card < 2 * Q1.card) = decide (S.card < 2 * S1.card)
          rw [hQ, hQ1, Finset.card_image_of_injective _ hemb_inj,
            Finset.card_image_of_injective _ hemb_inj]
      · -- `isLen_x(L)` at layer `ℓ + 1`
        have h1 : ¬(offX + L < WG) := by omega
        have h2 : ¬(offX + L < WG + WKT) := by omega
        have h3 : ¬(offX + L < offX) := by omega
        cases ℓ with
        | zero =>
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨0, hℓ_c⟩ ⟨offX + L, by omega⟩ =
              .and := by
            change ode2GateLayer G K H n 0 (offX + L) = .and
            have hc : offX ≤ offX + L ∧ offX + L ≤ offX + n := by omega
            have hℓ0 : 0 < ode2Depth G K H := hℓ_lt
            dsimp only [WG, WKT, WH, offX] at h1 h2 h3 hc ⊢
            dsimp only [ode2GateLayer]
            simp only [hℓ0, h1, h2, h3, ↓reduceDIte, true_and, hc, ↓reduceIte]
          have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
              ((lengthODE2Fam G K H).circ n).edge ⟨0, hℓ_c⟩ b ⟨offX + L, by omega⟩ =
                decide ((L = 0 ∧ offX + n ≤ b.1 ∧ b.1 < offX + 2 * n) ∨
                  (1 ≤ L ∧ (b.1 = offX + (L - 1) ∨
                    (offX + n + L ≤ b.1 ∧ b.1 < offX + 2 * n)))) := fun b ↦ by
            change ode2Edge G K H n 0 b.1 (offX + L) = _
            have hc : offX ≤ offX + L ∧ offX + L ≤ offX + n := by omega
            have hsub : offX + L - offX = L := by omega
            have hℓ0 : 0 < ode2Depth G K H := hℓ_lt
            dsimp only [WG, WKT, WH, offX] at h1 h2 h3 hc hsub ⊢
            dsimp only [ode2Edge]
            simp only [hℓ0, h1, h2, h3, ↓reduceDIte, true_and, hc, ↓reduceIte, hsub]
          simp only [hℓ_c, ↓reduceDIte, hgl, hed, decide_eq_true_eq]
          have hx_pos : ∀ j (hj : j < n),
              ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) 0 ⟨offX + j, by omega⟩ =
                decide (bitOf x j = 1) := fun j hj ↦ by
            dsimp only [LayeredCircuit.evalLayer]
            change (match ode2Gate0 G K H n (offX + j) with
              | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
              | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
              | .const b => b
              | _ => false) = _
            have ha1 : ¬(offX + j < WG) := by omega
            have ha2 : ¬(offX + j < WG + WKT) := by omega
            have ha3 : ¬(offX + j < offX) := by omega
            have ha4 : offX + j < offX + n := by omega
            have hsub : offX + j - offX = j := by omega
            dsimp only [WG, WKT, WH, offX] at ha1 ha2 ha3 ha4 hsub ⊢
            dsimp only [ode2Gate0]
            simp only [ha1, ha2, ha3, ↓reduceDIte, ha4, ↓reduceIte, hsub]
            have hj_pn : j < (p + 1) * n :=
              lt_of_lt_of_le hj (Nat.le_mul_of_pos_left n (Nat.succ_pos p))
            simp only [hj_pn, ↓reduceDIte]
            have henc := encodeArgs_apply v 0 ⟨j, hj⟩
            have hfin : (⟨j, hj_pn⟩ : Fin ((p + 1) * n)) =
                ⟨(0 : Fin (p + 1)).1 * n + j, by simpa using hj_pn⟩ := by ext; simp
            rw [hfin, henc]
          have hx_neg : ∀ j (hj : j < n),
              ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) 0
                  ⟨offX + n + j, by omega⟩ =
                !decide (bitOf x j = 1) := fun j hj ↦ by
            dsimp only [LayeredCircuit.evalLayer]
            change (match ode2Gate0 G K H n (offX + n + j) with
              | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
              | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
              | .const b => b
              | _ => false) = _
            have ha1 : ¬(offX + n + j < WG) := by omega
            have ha2 : ¬(offX + n + j < WG + WKT) := by omega
            have ha3 : ¬(offX + n + j < offX) := by omega
            have ha4 : ¬(offX + n + j < offX + n) := by omega
            have ha5 : offX + n + j < offX + 2 * n := by omega
            have hsub : offX + n + j - (offX + n) = j := by omega
            dsimp only [WG, WKT, WH, offX] at ha1 ha2 ha3 ha4 ha5 hsub ⊢
            dsimp only [ode2Gate0]
            simp only [ha1, ha2, ha3, ↓reduceDIte, ha4, ha5, ↓reduceIte, hsub]
            have hj_pn : j < (p + 1) * n :=
              lt_of_lt_of_le hj (Nat.le_mul_of_pos_left n (Nat.succ_pos p))
            simp only [hj_pn, ↓reduceDIte]
            have henc := encodeArgs_apply v 0 ⟨j, hj⟩
            have hfin : (⟨j, hj_pn⟩ : Fin ((p + 1) * n)) =
                ⟨(0 : Fin (p + 1)).1 * n + j, by simpa using hj_pn⟩ := by ext; simp
            rw [hfin, henc]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          constructor
          · intro hall
            by_cases hL0 : L = 0
            · subst hL0; apply binLen_eq_zero_iff.mpr
              rw [← sum_bitOf_mul_two_pow_of_le hx_len]
              apply Finset.sum_eq_zero; intro j hj
              have hjn : j < n := Finset.mem_range.mp hj
              have h1 := hall ⟨offX + n + j, by omega⟩
                (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
              rw [hx_neg j hjn] at h1
              have hb := bitOf_le_one x j
              have h0 : bitOf x j = 0 := by
                by_contra hne; have : bitOf x j = 1 := by omega
                rw [this] at h1; cases h1
              simp [h0]
            · have hL1 : 1 ≤ L := by omega
              have htop := hall ⟨offX + (L - 1), by omega⟩ (Or.inr ⟨hL1, Or.inl rfl⟩)
              rw [hx_pos (L - 1) (by omega), decide_eq_true_eq] at htop
              apply le_antisymm
              · apply binLen_lt_add_one_of_bitOf_zero; intro t ht
                by_cases htn : t < n
                · have hhi := hall ⟨offX + n + t, by omega⟩
                    (Or.inr ⟨hL1, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
                  rw [hx_neg t htn] at hhi
                  have hb := bitOf_le_one x t
                  by_contra hne; have : bitOf x t = 1 := by omega
                  rw [this] at hhi; cases hhi
                · exact bitOf_eq_zero_of_ge (by omega)
              · by_contra hlt
                have h0 : bitOf x (L - 1) = 0 := bitOf_eq_zero_of_ge (by omega)
                omega
          · intro hlen b hb
            rcases hb with ⟨hL0, hlo, hhi⟩ | ⟨hL1, hbeq | ⟨hlo, hhi⟩⟩
            · subst hL0
              have hbeq : b = ⟨offX + n + (b.1 - (offX + n)), by omega⟩ := by ext; dsimp; omega
              rw [hbeq, hx_neg _ (by omega)]
              have h0 : bitOf x (b.1 - (offX + n)) = 0 := bitOf_eq_zero_of_ge (by omega)
              simp [h0]
            · have hbe : b = ⟨offX + (L - 1), by omega⟩ := by ext; exact hbeq
              rw [hbe, hx_pos (L - 1) (by omega), decide_eq_true_eq]
              have hxpos : 0 < x := binLen_pos_iff.mp (by omega)
              have hge : 2 ^ (L - 1) ≤ x := by rw [← hlen]; exact two_pow_pred_le_of_pos hxpos
              have hlt : x < 2 ^ L := by rw [← hlen]; exact lt_two_pow_binLen x
              rw [bitOf_eq_div_mod]
              have hdiv : x / 2 ^ (L - 1) = 1 := by
                have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel hL1]
                exact Nat.div_eq_of_lt_le (by omega) (by omega)
              rw [hdiv]
            · have hbe : b = ⟨offX + n + (b.1 - (offX + n)), by omega⟩ := by ext; dsimp; omega
              rw [hbe, hx_neg _ (by omega)]
              have h0 : bitOf x (b.1 - (offX + n)) = 0 := bitOf_eq_zero_of_ge (by omega)
              simp [h0]
        | succ ℓ =>
          conv_lhs => rw [LayeredCircuit.evalLayer]
          have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨ℓ + 1, hℓ_c⟩ ⟨offX + L, by omega⟩ =
              .or := by
            change ode2GateLayer G K H n (ℓ + 1) (offX + L) = .or
            have hne : ¬(ℓ + 1 = 0 ∧ offX ≤ offX + L ∧ offX + L ≤ offX + n) := by omega
            have hℓ' : ℓ + 1 < ode2Depth G K H := hℓ_lt
            dsimp only [WG, WKT, WH, offX] at h1 h2 h3 hne ⊢
            dsimp only [ode2GateLayer]
            simp only [hℓ', h1, h2, h3, ↓reduceDIte, hne, ↓reduceIte]
          have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
              ((lengthODE2Fam G K H).circ n).edge ⟨ℓ + 1, hℓ_c⟩ b ⟨offX + L, by omega⟩ =
                decide (b.1 = offX + L) := fun b ↦ by
            change ode2Edge G K H n (ℓ + 1) b.1 (offX + L) = _
            have hne : ℓ + 1 ≠ 0 := Nat.succ_ne_zero ℓ
            have hc : 1 ≤ ℓ + 1 ∧ offX ≤ offX + L ∧ offX + L ≤ offX + n := by omega
            have hℓ' : ℓ + 1 < ode2Depth G K H := hℓ_lt
            dsimp only [WG, WKT, WH, offX] at h1 h2 h3 hc ⊢
            dsimp only [ode2Edge]
            simp only [hℓ', h1, h2, h3, ↓reduceDIte, hne, false_and, hc, true_and, ↓reduceIte]
          simp only [hℓ_c, ↓reduceDIte, hgl, hed, decide_eq_true_eq]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨b, hbeq, hev⟩
            have hbf : b = ⟨offX + L, by omega⟩ := Fin.ext hbeq
            rw [hbf, ih'.2.2.2.1 (by omega) L hLn, decide_eq_true_eq] at hev; exact hev
          · intro hlen
            refine ⟨⟨offX + L, by omega⟩, rfl, ?_⟩
            rw [ih'.2.2.2.1 (by omega) L hLn, decide_eq_true_eq]; exact hlen
      · -- `offF` at layer `ℓ + 1`
        conv_lhs => rw [LayeredCircuit.evalLayer]
        have h1 : ¬(offF < WG) := by omega
        have h2 : ¬(offF < WG + WKT) := by omega
        have h3 : ¬(offF < offX) := by omega
        have h4 : ¬(ℓ = 0 ∧ offX ≤ offF ∧ offF ≤ offX + n) := by omega
        have h5 : ¬(1 ≤ ℓ ∧ offX ≤ offF ∧ offF ≤ offX + n) := by omega
        have hℓ' : ℓ < ode2Depth G K H := hℓ_lt
        have hgl : ((lengthODE2Fam G K H).circ n).gateLayer ⟨ℓ, hℓ_c⟩ ⟨offF, by omega⟩ = .or := by
          change ode2GateLayer G K H n ℓ offF = .or
          dsimp only [WG, WKT, WH, offX, offF] at h1 h2 h3 h4 ⊢
          dsimp only [ode2GateLayer]
          simp only [hℓ', h1, h2, h3, ↓reduceDIte, h4, ↓reduceIte]
        have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨ℓ, hℓ_c⟩ b ⟨offF, by omega⟩ = false :=
          fun b ↦ by
            change ode2Edge G K H n ℓ b.1 offF = false
            dsimp only [WG, WKT, WH, offX, offF] at h1 h2 h3 h4 h5 ⊢
            dsimp only [ode2Edge]
            simp only [hℓ', h1, h2, h3, ↓reduceDIte, h4, h5, ↓reduceIte]
        simp only [hℓ_c, ↓reduceDIte, hgl, hed, Bool.false_eq_true, false_and, exists_false,
          decide_false]
  -- Extract layer-`D` facts
  have hD_low := hLower D le_rfl
  have hG_bit : ∀ r (hr : r < (GP.circ n).outWidth),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) D
          ⟨r, by have := (GP.circ n).hout_le; omega⟩ =
        decide (bitOf (g y) r = 1) := fun r hr ↦ by
    have h1 := hD_low.1 ⟨r, lt_of_lt_of_le hr (GP.circ n).hout_le⟩
    rw [h1]
    have hpad := congrFun (G.padDepth_evalLayer D (le_trans (le_max_left _ _) (le_max_left _ _))
      n (encodeArgs n y) D le_rfl) ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩
    have hD_G : (G.circ n).depth ≤ D :=
      (G.hdepth n).symm ▸ le_trans (le_max_left _ _) (le_max_left _ _)
    have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (G.circ n) (encodeArgs n y) r
    rw [hG n y hy_len] at hbit
    dsimp only [LayeredCircuit.evalOutBit] at hbit
    have hrG : r < (G.circ n).outWidth := hr
    simp only [hrG, ↓reduceDIte] at hbit
    change ((G.padDepth D _).circ n).evalLayer (encodeArgs n y) D
        ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩ = _
    rw [hpad]
    have hite : (if D ≤ (G.circ n).depth then (G.circ n).evalLayer (encodeArgs n y) D
        else (G.circ n).evalLayer (encodeArgs n y) (G.circ n).depth)
          ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩ =
        (G.circ n).evalLayer (encodeArgs n y) (G.circ n).depth
          ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩ := by
      split_ifs with hc
      · rw [le_antisymm hc hD_G]
      · rfl
    change (if D ≤ (G.circ n).depth then (G.circ n).evalLayer (encodeArgs n y) D
        else (G.circ n).evalLayer (encodeArgs n y) (G.circ n).depth)
          ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩ = _
    rw [hite]
    cases hv1 : (G.circ n).evalLayer (encodeArgs n y) (G.circ n).depth
        ⟨r, lt_of_lt_of_le hr (G.circ n).hout_le⟩
    · rw [hv1] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit; simp [← hbit]
    · rw [hv1] at hbit; simp only [↓reduceIte] at hbit; simp [← hbit]
  have hK_bit : ∀ j (hj : j < (KP.circ n).outWidth),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) D
          ⟨WG + 2 * j, by
            have := two_mul_pow_add_two_add_one_le n K.deg
            have hjw : j < WK0 := hKPw ▸ lt_of_lt_of_le hj (KP.circ n).hout_le
            omega⟩ = decide (bitOf (k y) j = 1) ∧
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) D
          ⟨WG + (2 * j + 1), by
            have := two_mul_pow_add_two_add_one_le n K.deg
            have hjw : j < WK0 := hKPw ▸ lt_of_lt_of_le hj (KP.circ n).hout_le
            omega⟩ = !decide (bitOf (k y) j = 1) := fun j hj ↦ by
    have hjw : j < WK0 := hKPw ▸ lt_of_lt_of_le hj (KP.circ n).hout_le
    have h2j : 2 * j + 1 < WKT := by
      have := two_mul_pow_add_two_add_one_le n K.deg; omega
    have h1 := hD_low.2.1 ⟨2 * j, by omega⟩
    have h2 := hD_low.2.1 ⟨2 * j + 1, by omega⟩
    have htw := (ode2KP G K H).twinFam_evalLayer n (encodeArgs n y) D le_rfl
    have hpad := congrFun (K.padDepth_evalLayer D (le_trans (le_max_right _ _) (le_max_left _ _))
      n (encodeArgs n y) D le_rfl) ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩
    have hD_K : (K.circ n).depth ≤ D :=
      (K.hdepth n).symm ▸ le_trans (le_max_right _ _) (le_max_left _ _)
    have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (K.circ n) (encodeArgs n y) j
    rw [hK n y hy_len] at hbit
    dsimp only [LayeredCircuit.evalOutBit] at hbit
    have hjK : j < (K.circ n).outWidth := hj
    simp only [hjK, ↓reduceDIte] at hbit
    have hev_K : (KP.circ n).evalLayer (encodeArgs n y) D
        ⟨j, lt_of_lt_of_le hj (KP.circ n).hout_le⟩ = decide (bitOf (k y) j = 1) := by
      change ((K.padDepth D _).circ n).evalLayer (encodeArgs n y) D
          ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩ = _
      rw [hpad]
      have hite : (if D ≤ (K.circ n).depth then (K.circ n).evalLayer (encodeArgs n y) D
          else (K.circ n).evalLayer (encodeArgs n y) (K.circ n).depth)
            ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩ =
          (K.circ n).evalLayer (encodeArgs n y) (K.circ n).depth
            ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩ := by
        split_ifs with hc
        · rw [le_antisymm hc hD_K]
        · rfl
      change (if D ≤ (K.circ n).depth then (K.circ n).evalLayer (encodeArgs n y) D
          else (K.circ n).evalLayer (encodeArgs n y) (K.circ n).depth)
            ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩ = _
      rw [hite]
      cases hv1 : (K.circ n).evalLayer (encodeArgs n y) (K.circ n).depth
          ⟨j, lt_of_lt_of_le hj (K.circ n).hout_le⟩
      · rw [hv1] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit; simp [← hbit]
      · rw [hv1] at hbit; simp only [↓reduceIte] at hbit; simp [← hbit]
    have hpair := htw.1 ⟨j, lt_of_lt_of_le hj (KP.circ n).hout_le⟩
    rw [hev_K] at hpair
    exact ⟨h1.trans hpair.1, h2.trans hpair.2⟩
  have hH_bit : ∀ u (hu : u < n) (h0 : 0 < (HP.circ n).outWidth),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) D
          ⟨WG + WKT + u * WH, hH_lt_W u hu 0 hWH_pos⟩ =
        decide (h (Fin.cons (alpha u) y) = 1) := fun u hu h0 ↦ by
    have h1 := hD_low.2.2.1 u hu ⟨0, lt_of_lt_of_le h0 (HP.circ n).hout_le⟩
    have hfin : (⟨WG + WKT + u * WH, hH_lt_W u hu 0 hWH_pos⟩ :
        Fin ((lengthODE2Fam G K H).circ n).width) =
        ⟨WG + WKT + u * WH + 0, hH_lt_W u hu 0 hWH_pos⟩ := by ext; simp
    rw [hfin, h1]
    have hpad := congrFun (H.padDepth_evalLayer D (le_trans (le_max_left _ _) (le_max_right _ _))
      n (encodeArgs n (Fin.cons (alpha u) y)) D le_rfl) ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩
    have hD_H : (H.circ n).depth ≤ D :=
      (H.hdepth n).symm ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have hv_u : ∀ i : Fin (p + 1),
        binLen ((Fin.cons (α := fun _ ↦ ℕ) (alpha u) y) i) ≤ n := fun i ↦ by
      refine Fin.cases
        (motive := fun i ↦ binLen ((Fin.cons (α := fun _ ↦ ℕ) (alpha u) y) i) ≤ n) ?_ ?_ i
      · simp only [Fin.cons_zero, binLen_alpha]; omega
      · intro j; simpa only [Fin.cons_succ] using hy_len j
    have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (H.circ n)
      (encodeArgs n (Fin.cons (alpha u) y)) 0
    rw [hH n (Fin.cons (alpha u) y) hv_u] at hbit
    dsimp only [LayeredCircuit.evalOutBit] at hbit
    have h0H : 0 < (H.circ n).outWidth := h0
    simp only [h0H, ↓reduceDIte] at hbit
    have hb0 : bitOf (h (Fin.cons (alpha u) y)) 0 = h (Fin.cons (alpha u) y) := by
      rw [bitOf_eq_div_mod, pow_zero, Nat.div_one]
      have := hh (Fin.cons (alpha u) y); interval_cases h (Fin.cons (alpha u) y) <;> rfl
    rw [hb0] at hbit
    change ((H.padDepth D _).circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) D
        ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩ = _
    rw [hpad]
    have hite : (if D ≤ (H.circ n).depth then
          (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) D
        else (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) (H.circ n).depth)
          ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩ =
        (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) (H.circ n).depth
          ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩ := by
      split_ifs with hc
      · rw [le_antisymm hc hD_H]
      · rfl
    change (if D ≤ (H.circ n).depth then
          (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) D
        else (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) (H.circ n).depth)
          ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩ = _
    rw [hite]
    cases hv1 : (H.circ n).evalLayer (encodeArgs n (Fin.cons (alpha u) y)) (H.circ n).depth
        ⟨0, lt_of_lt_of_le h0 (H.circ n).hout_le⟩
    · rw [hv1] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit; simp [← hbit]
    · rw [hv1] at hbit; simp only [↓reduceIte] at hbit; simp [← hbit]
  -- Step 2: Layer `D + 1` (all `.and`)
  have hD_c : D < ((lengthODE2Fam G K H).circ n).depth := by dsimp only [lengthODE2Fam]; omega
  have hgl_D : ∀ w : Fin ((lengthODE2Fam G K H).circ n).width,
      ((lengthODE2Fam G K H).circ n).gateLayer ⟨D, hD_c⟩ w = .and := fun w ↦ by
    change ode2GateLayer G K H n D w.1 = .and
    dsimp only [ode2GateLayer, D]; simp
  have hL1_G : ∀ r (hr : r < (GP.circ n).outWidth),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 1)
          ⟨r, by have := (GP.circ n).hout_le; omega⟩ =
        decide (bitOf (g y) r = 1) := fun r hr ↦ by
    have hrG : r < WG := hGPw ▸ lt_of_lt_of_le hr (GP.circ n).hout_le
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D, hD_c⟩ b
        ⟨r, by omega⟩ = decide (b.1 = r) := fun b ↦ by
      change ode2Edge G K H n D b.1 r = _
      dsimp only [WG] at hrG
      dsimp only [ode2Edge, D]; simp [hrG]
    simp only [hD_c, ↓reduceDIte, hgl_D, hed, decide_eq_true_eq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    constructor
    · intro hall; have h1 := hall ⟨r, by omega⟩ rfl
      rw [hG_bit r hr, decide_eq_true_eq] at h1; exact h1
    · intro hb b hbe
      have hbf : b = ⟨r, by omega⟩ := Fin.ext hbe
      rw [hbf, hG_bit r hr, decide_eq_true_eq]; exact hb
  have hL1_K : ∀ M (hMW : M ≤ WK0),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 1) ⟨WG + M, by omega⟩ =
        decide (binLen (k y) = M) := fun M hMW ↦ by
    have hk_out : binLen (k y) ≤ (KP.circ n).outWidth := by
      have := binLen_evalNat_le (K.circ n) (encodeArgs n y)
      rw [hK n y hy_len] at this; exact this
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have h1 : ¬(WG + M < WG) := by omega
    have h2 : WG + M ≤ WG + WK0 := by omega
    have hsub : WG + M - WG = M := by omega
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D, hD_c⟩ b ⟨WG + M, by omega⟩ =
        if M ≤ (KP.circ n).outWidth then
          decide ((1 ≤ M ∧ b.1 = WG + 2 * (M - 1)) ∨
            (∃ j < (KP.circ n).outWidth, M ≤ j ∧ b.1 = WG + 2 * j + 1))
        else decide (b.1 = offF) := fun b ↦ by
      change ode2Edge G K H n D b.1 (WG + M) = _
      dsimp only [D, KP, WG, WK0, WKT, WH, offX, offF] at h1 h2 hsub ⊢
      dsimp only [ode2Edge]
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, h1, h2, hsub]
    simp only [hD_c, ↓reduceDIte, hgl_D, hed]
    by_cases hMo : M ≤ (KP.circ n).outWidth
    · simp only [hMo, ↓reduceIte, decide_eq_true_eq]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      constructor
      · intro hall
        by_cases hM0 : M = 0
        · subst hM0; apply binLen_eq_zero_iff.mpr
          rw [← sum_bitOf_mul_two_pow_of_le hk_out]
          apply Finset.sum_eq_zero; intro j hj
          have hjo : j < (KP.circ n).outWidth := Finset.mem_range.mp hj
          have hjw : j < WK0 := hKPw ▸ lt_of_lt_of_le hjo (KP.circ n).hout_le
          have h2j : 2 * j + 1 < WKT := by have := two_mul_pow_add_two_add_one_le n K.deg; omega
          have h1 := hall ⟨WG + (2 * j + 1), by omega⟩ (Or.inr ⟨j, hjo, by omega, by dsimp; omega⟩)
          rw [(hK_bit j hjo).2] at h1
          have hb := bitOf_le_one (k y) j
          have h0 : bitOf (k y) j = 0 := by
            by_contra hne; have : bitOf (k y) j = 1 := by omega
            rw [this] at h1; cases h1
          simp [h0]
        · have hM1 : 1 ≤ M := by omega
          have hm1_o : M - 1 < (KP.circ n).outWidth := by omega
          have hm1_w : M - 1 < WK0 := hKPw ▸ lt_of_lt_of_le hm1_o (KP.circ n).hout_le
          have h2m : 2 * (M - 1) < WKT := by have := two_mul_pow_add_two_add_one_le n K.deg; omega
          have htop := hall ⟨WG + 2 * (M - 1), by omega⟩ (Or.inl ⟨hM1, rfl⟩)
          rw [(hK_bit (M - 1) hm1_o).1, decide_eq_true_eq] at htop
          apply le_antisymm
          · apply binLen_lt_add_one_of_bitOf_zero; intro t ht
            by_cases hto : t < (KP.circ n).outWidth
            · have htw : t < WK0 := hKPw ▸ lt_of_lt_of_le hto (KP.circ n).hout_le
              have h2t : 2 * t + 1 < WKT := by have := two_mul_pow_add_two_add_one_le n K.deg; omega
              have hhi := hall ⟨WG + (2 * t + 1), by omega⟩
                (Or.inr ⟨t, hto, by omega, by dsimp; omega⟩)
              rw [(hK_bit t hto).2] at hhi
              have hb := bitOf_le_one (k y) t
              by_contra hne; have : bitOf (k y) t = 1 := by omega
              rw [this] at hhi; cases hhi
            · exact bitOf_eq_zero_of_ge (by omega)
          · by_contra hlt
            have h0 : bitOf (k y) (M - 1) = 0 := bitOf_eq_zero_of_ge (by omega)
            omega
      · intro hlen b hb
        rcases hb with ⟨hM1, hbe⟩ | ⟨j, hjo, hMj, hbe⟩
        · have hm1_o : M - 1 < (KP.circ n).outWidth := by omega
          have hm1_w : M - 1 < WK0 := hKPw ▸ lt_of_lt_of_le hm1_o (KP.circ n).hout_le
          have h2m : 2 * (M - 1) < WKT := by have := two_mul_pow_add_two_add_one_le n K.deg; omega
          have hbf : b = ⟨WG + 2 * (M - 1), by omega⟩ := Fin.ext hbe
          rw [hbf, (hK_bit (M - 1) hm1_o).1, decide_eq_true_eq]
          have hkpos : 0 < k y := binLen_pos_iff.mp (by omega)
          have hge : 2 ^ (M - 1) ≤ k y := by rw [← hlen]; exact two_pow_pred_le_of_pos hkpos
          have hlt : k y < 2 ^ M := by rw [← hlen]; exact lt_two_pow_binLen (k y)
          rw [bitOf_eq_div_mod]
          have hdiv : k y / 2 ^ (M - 1) = 1 := by
            have h2 : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM1]
            exact Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hdiv]
        · have hjw : j < WK0 := hKPw ▸ lt_of_lt_of_le hjo (KP.circ n).hout_le
          have h2j : 2 * j + 1 < WKT := by have := two_mul_pow_add_two_add_one_le n K.deg; omega
          have hbf : b = ⟨WG + (2 * j + 1), by omega⟩ := by ext; omega
          rw [hbf, (hK_bit j hjo).2]
          have h0 : bitOf (k y) j = 0 := bitOf_eq_zero_of_ge (by omega)
          simp [h0]
    · simp only [hMo, ↓reduceIte, decide_eq_true_eq]
      have hne : binLen (k y) ≠ M := by omega
      simp only [hne, decide_false, decide_eq_false_iff_not, not_forall]
      exact ⟨⟨offF, by omega⟩, rfl, by rw [hD_low.2.2.2.2]; decide⟩
  have hL1_H : ∀ u (hu : u < n),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 1)
          ⟨WG + WK0 + 1 + u, by omega⟩ =
        decide (h (Fin.cons (alpha u) y) = 1) := fun u hu ↦ by
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have h1 : ¬(WG + WK0 + 1 + u < WG) := by omega
    have h2 : ¬(WG + WK0 + 1 + u ≤ WG + WK0) := by omega
    have h3 : WG + WK0 + 1 + u < WG + WK0 + 1 + n := by omega
    have hsub : WG + WK0 + 1 + u - (WG + WK0 + 1) = u := by omega
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D, hD_c⟩ b
        ⟨WG + WK0 + 1 + u, by omega⟩ =
        if 0 < (HP.circ n).outWidth then decide (b.1 = WG + WKT + u * WH)
        else decide (b.1 = offF) := fun b ↦ by
      change ode2Edge G K H n D b.1 (WG + WK0 + 1 + u) = _
      dsimp only [D, HP, WG, WK0, WKT, WH, offX, offF] at h1 h2 h3 hsub ⊢
      dsimp only [ode2Edge]
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, h1, h2, h3, hsub]
    simp only [hD_c, ↓reduceDIte, hgl_D, hed]
    by_cases h0 : 0 < (HP.circ n).outWidth
    · simp only [h0, ↓reduceIte, decide_eq_true_eq]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      constructor
      · intro hall; have h1 := hall ⟨WG + WKT + u * WH, hH_lt_W u hu 0 hWH_pos⟩ rfl
        rw [hH_bit u hu h0, decide_eq_true_eq] at h1; exact h1
      · intro hh1 b hbe
        have hbf : b = ⟨WG + WKT + u * WH, hH_lt_W u hu 0 hWH_pos⟩ := Fin.ext hbe
        rw [hbf, hH_bit u hu h0, decide_eq_true_eq]; exact hh1
    · simp only [h0, ↓reduceIte, decide_eq_true_eq]
      have hv_u : ∀ i : Fin (p + 1),
          binLen ((Fin.cons (α := fun _ ↦ ℕ) (alpha u) y) i) ≤ n := fun i ↦ by
        refine Fin.cases
          (motive := fun i ↦ binLen ((Fin.cons (α := fun _ ↦ ℕ) (alpha u) y) i) ≤ n) ?_ ?_ i
        · simp only [Fin.cons_zero, binLen_alpha]; omega
        · intro j; simpa only [Fin.cons_succ] using hy_len j
      have hbl : binLen (h (Fin.cons (alpha u) y)) = 0 := by
        have := binLen_evalNat_le (H.circ n) (encodeArgs n (Fin.cons (alpha u) y))
        rw [hH n (Fin.cons (alpha u) y) hv_u] at this
        have h0H : (H.circ n).outWidth = 0 := by
          change (HP.circ n).outWidth = 0; omega
        omega
      have hh0 : h (Fin.cons (alpha u) y) = 0 := binLen_eq_zero_iff.mp hbl
      simp only [hh0, Nat.zero_ne_one, decide_false, decide_eq_false_iff_not, not_forall]
      exact ⟨⟨offF, by omega⟩, rfl, by rw [hD_low.2.2.2.2]; decide⟩
  have hL1_X : ∀ L (hLn : L ≤ n),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 1) ⟨offLX1 + L, by omega⟩ =
        decide (binLen x = L) := fun L hLn ↦ by
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have h1 : ¬(offLX1 + L < WG) := by omega
    have h2 : ¬(offLX1 + L ≤ WG + WK0) := by omega
    have h3 : ¬(offLX1 + L < WG + WK0 + 1 + n) := by omega
    have h4 : offLX1 + L ≤ offLX1 + n := by omega
    have hsub : offLX1 + L - offLX1 = L := by omega
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D, hD_c⟩ b ⟨offLX1 + L, by omega⟩ =
        decide (b.1 = offX + L) := fun b ↦ by
      change ode2Edge G K H n D b.1 (offLX1 + L) = _
      dsimp only [D, WG, WK0, WKT, WH, offX, offLX1] at h1 h2 h3 h4 hsub ⊢
      dsimp only [ode2Edge]
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, h1, h2, h3, h4, hsub]
    simp only [hD_c, ↓reduceDIte, hgl_D, hed, decide_eq_true_eq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    constructor
    · intro hall; have h1 := hall ⟨offX + L, by omega⟩ rfl
      rw [hD_low.2.2.2.1 hD1 L hLn, decide_eq_true_eq] at h1; exact h1
    · intro hlen b hbe
      have hbf : b = ⟨offX + L, by omega⟩ := Fin.ext hbe
      rw [hbf, hD_low.2.2.2.1 hD1 L hLn, decide_eq_true_eq]; exact hlen
  have hL1_F : ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 1)
      ⟨offF1, by omega⟩ = false := by
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have h1 : ¬(offF1 < WG) := by omega
    have h2 : ¬(offF1 ≤ WG + WK0) := by omega
    have h3 : ¬(offF1 < WG + WK0 + 1 + n) := by omega
    have h4 : ¬(offF1 ≤ offLX1 + n) := by omega
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D, hD_c⟩ b ⟨offF1, by omega⟩ =
        decide (b.1 = offF) := fun b ↦ by
      change ode2Edge G K H n D b.1 offF1 = _
      dsimp only [D, WG, WK0, WKT, WH, offX, offF, offLX1, offF1] at h1 h2 h3 h4 ⊢
      dsimp only [ode2Edge]
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, h1, h2, h3, h4]
    simp only [hD_c, ↓reduceDIte, hgl_D, hed, decide_eq_true_eq, decide_eq_false_iff_not,
      not_forall]
    exact ⟨⟨offF, by omega⟩, rfl, by rw [hD_low.2.2.2.2]; decide⟩
  -- Step 3: Layer `D + 2` (all `.and`): Block A and Block B
  have hD1_c : D + 1 < ((lengthODE2Fam G K H).circ n).depth := by dsimp only [lengthODE2Fam]; omega
  have hgl_D1 : ∀ w : Fin ((lengthODE2Fam G K H).circ n).width,
      ((lengthODE2Fam G K H).circ n).gateLayer ⟨D + 1, hD1_c⟩ w = .and := fun w ↦ by
    change ode2GateLayer G K H n (D + 1) w.1 = .and
    have h1 : ¬(D + 1 < D) := by omega
    have h2 : ¬(D + 1 = D) := by omega
    dsimp only [D] at h1 h2 ⊢
    dsimp only [ode2GateLayer]
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  have hA_lt_SW : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) r (hr : r < WG),
      (M * (n + 1) + L) * WG + r < S1 * WG :=
    fun M hM L hL r hr ↦ ode2_A_idx_lt n WK0 WG M L r hM hL hr
  have hA_lt_W : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) r (hr : r < WG),
      (M * (n + 1) + L) * WG + r < ((lengthODE2Fam G K H).circ n).width :=
    fun M hM L hL r hr ↦
      lt_of_lt_of_le (lt_of_lt_of_le (hA_lt_SW M hM L hL r hr) (Nat.le_add_right _ _)) hL2W
  have hB_lt_Sn : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) u (hu : u < n),
      S1 * WG + (M * (n + 1) + L) * n + u < S1 * WG + S1 * n :=
    fun M hM L hL u hu ↦ by
      have h1 : (M * (n + 1) + L) * n + u < S1 * n := ode2_B_idx_lt n WK0 M L u hM hL hu
      omega
  have hB_lt_W : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) u (hu : u < n),
      S1 * WG + (M * (n + 1) + L) * n + u < ((lengthODE2Fam G K H).circ n).width :=
    fun M hM L hL u hu ↦ lt_of_lt_of_le (hB_lt_Sn M hM L hL u hu) hL2W
  have hL2_A : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) r (hr : r < WG),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 2)
          ⟨(M * (n + 1) + L) * WG + r, hA_lt_W M hM L hL r hr⟩ =
        decide (binLen (k y) = M ∧ binLen x = L ∧ r < (GP.circ n).outWidth ∧
          bitOf (g y) r = 1) := by
    intro M hM L hL r hr
    have hwA : (M * (n + 1) + L) * WG + r < S1 * WG := hA_lt_SW M hM L hL r hr
    have hdiv1 : ((M * (n + 1) + L) * WG + r) / WG = M * (n + 1) + L := by
      rw [mul_comm, Nat.mul_add_div hWG_pos, Nat.div_eq_of_lt hr, add_zero]
    have hmod1 : ((M * (n + 1) + L) * WG + r) % WG = r := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D + 1, hD1_c⟩ b
        ⟨(M * (n + 1) + L) * WG + r, hA_lt_W M hM L hL r hr⟩ =
        decide (b.1 = WG + M ∨ b.1 = offLX1 + L ∨
          (r < (GP.circ n).outWidth ∧ b.1 = r) ∨
          (¬(r < (GP.circ n).outWidth) ∧ b.1 = offF1)) := fun b ↦ by
      change ode2Edge G K H n (D + 1) b.1 ((M * (n + 1) + L) * WG + r) = _
      have h1 : ¬(D + 1 < D) := by omega
      have h2 : ¬(D + 1 = D) := by omega
      dsimp only [D, GP, WG, WK0, offLX1, offF1, S1] at h1 h2 hwA hdiv1 hmod1 ⊢
      dsimp only [ode2Edge]
      simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceIte, hwA, hdiv1, hmod1, hdiv2, hmod2]
    simp only [hD1_c, ↓reduceDIte, hgl_D1, hed, decide_eq_true_eq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    constructor
    · intro hall
      have hKM := hall ⟨WG + M, by omega⟩ (Or.inl rfl)
      rw [hL1_K M hM, decide_eq_true_eq] at hKM
      have hXL := hall ⟨offLX1 + L, by omega⟩ (Or.inr (Or.inl rfl))
      rw [hL1_X L hL, decide_eq_true_eq] at hXL
      by_cases hro : r < (GP.circ n).outWidth
      · have hgr := hall ⟨r, by omega⟩ (Or.inr (Or.inr (Or.inl ⟨hro, rfl⟩)))
        rw [hL1_G r hro, decide_eq_true_eq] at hgr
        exact ⟨hKM, hXL, hro, hgr⟩
      · have hf := hall ⟨offF1, by omega⟩ (Or.inr (Or.inr (Or.inr ⟨hro, rfl⟩)))
        rw [hL1_F] at hf; cases hf
    · rintro ⟨hKM, hXL, hro, hgr⟩ b hb
      rcases hb with hbe | hbe | ⟨_, hbe⟩ | ⟨hnro, _⟩
      · have hbf : b = ⟨WG + M, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_K M hM, decide_eq_true_eq]; exact hKM
      · have hbf : b = ⟨offLX1 + L, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_X L hL, decide_eq_true_eq]; exact hXL
      · have hbf : b = ⟨r, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_G r hro, decide_eq_true_eq]; exact hgr
      · exact absurd hro hnro
  have hL2_B : ∀ M (hM : M ≤ WK0) L (hL : L ≤ n) u (hu : u < n),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 2)
          ⟨S1 * WG + (M * (n + 1) + L) * n + u, hB_lt_W M hM L hL u hu⟩ =
        decide (binLen (k y) = M ∧ binLen x = L ∧ h (Fin.cons (alpha u) y) = 1) := by
    intro M hM L hL u hu
    have hn_pos : 0 < n := by omega
    have hwA : ¬(S1 * WG + (M * (n + 1) + L) * n + u < S1 * WG) := by omega
    have hwB : S1 * WG + (M * (n + 1) + L) * n + u < S1 * WG + S1 * n := hB_lt_Sn M hM L hL u hu
    have hsub : S1 * WG + (M * (n + 1) + L) * n + u - S1 * WG = (M * (n + 1) + L) * n + u := by
      omega
    have hdiv1 : ((M * (n + 1) + L) * n + u) / n = M * (n + 1) + L := by
      rw [mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hu, add_zero]
    have hmod1 : ((M * (n + 1) + L) * n + u) % n = u := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hed : ∀ b, ((lengthODE2Fam G K H).circ n).edge ⟨D + 1, hD1_c⟩ b
        ⟨S1 * WG + (M * (n + 1) + L) * n + u, hB_lt_W M hM L hL u hu⟩ =
        decide (b.1 = WG + M ∨ b.1 = offLX1 + L ∨ b.1 = WG + WK0 + 1 + u) := fun b ↦ by
      change ode2Edge G K H n (D + 1) b.1 (S1 * WG + (M * (n + 1) + L) * n + u) = _
      have h1 : ¬(D + 1 < D) := by omega
      have h2 : ¬(D + 1 = D) := by omega
      dsimp only [D, WG, WK0, offLX1, S1] at h1 h2 hwA hwB hsub ⊢
      dsimp only [ode2Edge]
      simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceIte, hwA, hwB, hsub, hdiv1, hmod1, hdiv2, hmod2]
    simp only [hD1_c, ↓reduceDIte, hgl_D1, hed, decide_eq_true_eq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    constructor
    · intro hall
      have hKM := hall ⟨WG + M, by omega⟩ (Or.inl rfl)
      rw [hL1_K M hM, decide_eq_true_eq] at hKM
      have hXL := hall ⟨offLX1 + L, by omega⟩ (Or.inr (Or.inl rfl))
      rw [hL1_X L hL, decide_eq_true_eq] at hXL
      have hHu := hall ⟨WG + WK0 + 1 + u, by omega⟩ (Or.inr (Or.inr rfl))
      rw [hL1_H u hu, decide_eq_true_eq] at hHu
      exact ⟨hKM, hXL, hHu⟩
    · rintro ⟨hKM, hXL, hHu⟩ b hb
      rcases hb with hbe | hbe | hbe
      · have hbf : b = ⟨WG + M, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_K M hM, decide_eq_true_eq]; exact hKM
      · have hbf : b = ⟨offLX1 + L, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_X L hL, decide_eq_true_eq]; exact hXL
      · have hbf : b = ⟨WG + WK0 + 1 + u, by omega⟩ := Fin.ext hbe
        rw [hbf, hL1_H u hu, decide_eq_true_eq]; exact hHu
  -- Step 4: Layer `D + 3` (all `.or`) matches `bitOf (lengthODE2 g k h v) t = 1`
  have hD2_c : D + 2 < ((lengthODE2Fam G K H).circ n).depth := by dsimp only [lengthODE2Fam]; omega
  have hgl_D2 : ∀ w : Fin ((lengthODE2Fam G K H).circ n).width,
      ((lengthODE2Fam G K H).circ n).gateLayer ⟨D + 2, hD2_c⟩ w = .or := fun w ↦ by
    change ode2GateLayer G K H n (D + 2) w.1 = .or
    have h1 : ¬(D + 2 < D) := by omega
    have h2 : ¬(D + 2 = D) := by omega
    have h3 : ¬(D + 2 = D + 1) := by omega
    dsimp only [D] at h1 h2 h3 ⊢
    dsimp only [ode2GateLayer]
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  have hk_out : binLen (k y) ≤ (KP.circ n).outWidth := by
    have := binLen_evalNat_le (K.circ n) (encodeArgs n y)
    rw [hK n y hy_len] at this; exact this
  have hg_out : binLen (g y) ≤ (GP.circ n).outWidth := by
    have := binLen_evalNat_le (G.circ n) (encodeArgs n y)
    rw [hG n y hy_len] at this; exact this
  have hL3 : ∀ t (ht : t < ((lengthODE2Fam G K H).circ n).outWidth),
      ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 3)
          ⟨t, lt_of_lt_of_le ht ((lengthODE2Fam G K H).circ n).hout_le⟩ =
        decide (bitOf (lengthODE2 g k h v) t = 1) := fun t ht ↦ by
    conv_rhs => rw [hv_eq]
    rw [Bool.eq_iff_iff]
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hed : ∀ b : Fin ((lengthODE2Fam G K H).circ n).width,
        ((lengthODE2Fam G K H).circ n).edge ⟨D + 2, hD2_c⟩ b
          ⟨t, lt_of_lt_of_le ht ((lengthODE2Fam G K H).circ n).hout_le⟩ =
        if b.1 < S1 * WG then
          let q := b.1 / WG; let r := b.1 % WG
          decide (t = (q / (n + 1)) * (q % (n + 1)) + r)
        else if b.1 < S1 * WG + S1 * n then
          let b' := b.1 - S1 * WG; let q := b' / n; let u := b' % n
          let M := q / (n + 1); let L := q % (n + 1)
          decide (1 ≤ M ∧ u < L ∧ t + M * (u + 1) = M * L)
        else false := fun b ↦ by
      change ode2Edge G K H n (D + 2) b.1 t = _
      have h1 : ¬(D + 2 < D) := by omega
      have h2 : ¬(D + 2 = D) := by omega
      have h3 : ¬(D + 2 = D + 1) := by omega
      dsimp only [D, WG, WK0, S1] at h1 h2 h3 ⊢
      dsimp only [ode2Edge]
      simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
    simp only [hD2_c, ↓reduceDIte, hgl_D2, hed, decide_eq_true_eq]
    rw [bitOf_lengthODE2 hh hk x y t]
    constructor
    · rintro ⟨b, hb, hev⟩
      by_cases hbA : b.1 < S1 * WG
      · simp only [hbA, ↓reduceIte, decide_eq_true_eq] at hb
        let q := b.1 / WG; let r := b.1 % WG
        let M := q / (n + 1); let L := q % (n + 1)
        have hr : r < WG := Nat.mod_lt _ hWG_pos
        have hq : q < S1 := Nat.div_lt_of_lt_mul (mul_comm S1 WG ▸ hbA)
        have hM : M ≤ WK0 := by
          have hq' : q < (n + 1) * (WK0 + 1) := mul_comm (WK0 + 1) (n + 1) ▸ hq
          have : M < WK0 + 1 := Nat.div_lt_of_lt_mul hq'
          omega
        have hL : L ≤ n := by
          have hmod : q % (n + 1) < n + 1 := Nat.mod_lt q (Nat.succ_pos n)
          change q % (n + 1) ≤ n; omega
        have hbeq_val : (M * (n + 1) + L) * WG + r = b.1 := by
          dsimp [M, L, q, r]
          rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1), mul_comm q WG, Nat.div_add_mod b.1 WG]
        have hbeq : b = ⟨(M * (n + 1) + L) * WG + r, hA_lt_W M hM L hL r hr⟩ :=
          Fin.ext hbeq_val.symm
        rw [hbeq, hL2_A M hM L hL r hr, decide_eq_true_eq] at hev
        rcases hev with ⟨hkM, hxL, _, hgr⟩
        rw [hkM, hxL]
        exact Or.inl ⟨r, hb, hgr⟩
      · simp only [hbA, ↓reduceIte] at hb
        by_cases hbB : b.1 < S1 * WG + S1 * n
        · simp only [hbB, ↓reduceIte, decide_eq_true_eq] at hb
          have hn_pos : 0 < n := by
            by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
            have hsn : S1 * n = 0 := by rw [hn0, mul_zero]
            omega
          let b' := b.1 - S1 * WG
          let q := b' / n; let u := b' % n
          let M := q / (n + 1); let L := q % (n + 1)
          have hu : u < n := Nat.mod_lt _ hn_pos
          have hq : q < S1 := by
            have hb'lt : b' < n * S1 := by
              change b.1 - S1 * WG < n * S1; rw [mul_comm n S1]; omega
            exact Nat.div_lt_of_lt_mul hb'lt
          have hM : M ≤ WK0 := by
            have hq' : q < (n + 1) * (WK0 + 1) := mul_comm (WK0 + 1) (n + 1) ▸ hq
            have : M < WK0 + 1 := Nat.div_lt_of_lt_mul hq'
            omega
          have hL : L ≤ n := by
            have hmod : q % (n + 1) < n + 1 := Nat.mod_lt q (Nat.succ_pos n)
            change q % (n + 1) ≤ n; omega
          have hb'_eq : (M * (n + 1) + L) * n + u = b' := by
            dsimp [M, L, q, u]
            rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1), mul_comm q n, Nat.div_add_mod b' n]
          have hbeq : b = ⟨S1 * WG + (M * (n + 1) + L) * n + u, hB_lt_W M hM L hL u hu⟩ := by
            ext; dsimp [b'] at hb'_eq ⊢; omega
          rw [hbeq, hL2_B M hM L hL u hu, decide_eq_true_eq] at hev
          rcases hev with ⟨hkM, hxL, hhu⟩
          rw [hkM, hxL]
          exact Or.inr ⟨hb.1, u, hb.2.1, hb.2.2, hhu⟩
        · simp only [hbB, ↓reduceIte, Bool.false_eq_true] at hb
    · rintro (⟨r, hr_eq, hgr⟩ | ⟨hM1, u, huL, ht_eq, hhu⟩)
      · set M := binLen (k y); set L := binLen x
        have hM : M ≤ WK0 := le_trans hk_out (hKPw ▸ (KP.circ n).hout_le)
        have hro : r < (GP.circ n).outWidth := by
          by_contra hge; have := bitOf_eq_zero_of_ge (by omega : binLen (g y) ≤ r); omega
        have hrW : r < WG := hGPw ▸ lt_of_lt_of_le hro (GP.circ n).hout_le
        have hbA : (M * (n + 1) + L) * WG + r < S1 * WG := hA_lt_SW M hM L hx_len r hrW
        refine ⟨⟨(M * (n + 1) + L) * WG + r, hA_lt_W M hM L hx_len r hrW⟩, ?_, ?_⟩
        · simp only [hbA, ↓reduceIte, decide_eq_true_eq]
          have hdiv1 : ((M * (n + 1) + L) * WG + r) / WG = M * (n + 1) + L := by
            rw [mul_comm, Nat.mul_add_div hWG_pos, Nat.div_eq_of_lt hrW, add_zero]
          have hmod1 : ((M * (n + 1) + L) * WG + r) % WG = r := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrW]
          have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
            rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv1, hmod1, hdiv2, hmod2]; exact hr_eq
        · rw [hL2_A M hM L hx_len r hrW, decide_eq_true_eq]; exact ⟨rfl, rfl, hro, hgr⟩
      · set M := binLen (k y); set L := binLen x
        have hM : M ≤ WK0 := le_trans hk_out (hKPw ▸ (KP.circ n).hout_le)
        have hun : u < n := lt_of_lt_of_le huL hx_len
        have hn_pos : 0 < n := by omega
        have hbA : ¬(S1 * WG + (M * (n + 1) + L) * n + u < S1 * WG) := by omega
        have hbB : S1 * WG + (M * (n + 1) + L) * n + u < S1 * WG + S1 * n :=
          hB_lt_Sn M hM L hx_len u hun
        refine ⟨⟨S1 * WG + (M * (n + 1) + L) * n + u, hB_lt_W M hM L hx_len u hun⟩, ?_, ?_⟩
        · simp only [hbA, hbB, ↓reduceIte, decide_eq_true_eq]
          have hsub : S1 * WG + (M * (n + 1) + L) * n + u - S1 * WG =
              (M * (n + 1) + L) * n + u := by omega
          have hdiv1 : ((M * (n + 1) + L) * n + u) / n = M * (n + 1) + L := by
            rw [mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hun, add_zero]
          have hmod1 : ((M * (n + 1) + L) * n + u) % n = u := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hun]
          have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
            rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, hdiv1, hmod1, hdiv2, hmod2]; exact ⟨hM1, huL, ht_eq⟩
        · rw [hL2_B M hM L hx_len u hun, decide_eq_true_eq]; exact ⟨rfl, rfl, hhu⟩
  -- Step 5: Conclude `evalNat` equality
  have hbl_out : binLen (lengthODE2 g k h v) ≤ ((lengthODE2Fam G K H).circ n).outWidth := by
    apply binLen_lt_add_one_of_bitOf_zero
    intro t ht
    rw [hv_eq]
    by_contra hne
    have h1 : bitOf (lengthODE2 g k h (Fin.cons x y)) t = 1 := by
      have := bitOf_le_one (lengthODE2 g k h (Fin.cons x y)) t; omega
    rcases (bitOf_lengthODE2 hh hk x y t).mp h1 with ⟨r, hr_eq, hgr⟩ | ⟨hM1, u, huL, ht_eq, _⟩
    · have hr_lt : r < (GP.circ n).outWidth := by
        by_contra hge; have := bitOf_eq_zero_of_ge (by omega : binLen (g y) ≤ r); omega
      have hmul : binLen (k y) * binLen x ≤ n * (KP.circ n).outWidth := by
        calc binLen (k y) * binLen x ≤ (KP.circ n).outWidth * n := Nat.mul_le_mul hk_out hx_len
          _ = n * (KP.circ n).outWidth := mul_comm _ _
      change n * (KP.circ n).outWidth + (GP.circ n).outWidth ≤ t at ht; omega
    · have hmul : binLen (k y) * binLen x ≤ n * (KP.circ n).outWidth := by
        calc binLen (k y) * binLen x ≤ (KP.circ n).outWidth * n := Nat.mul_le_mul hk_out hx_len
          _ = n * (KP.circ n).outWidth := mul_comm _ _
      have hpos : 0 < binLen (k y) * (u + 1) := Nat.mul_pos hM1 (Nat.succ_pos u)
      change n * (KP.circ n).outWidth + (GP.circ n).outWidth ≤ t at ht; omega
  rw [← sum_bitOf_mul_two_pow_of_le hbl_out]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hto : t < ((lengthODE2Fam G K H).circ n).outWidth := Finset.mem_range.mp ht
  congr 1
  simp only [hto, ↓reduceDIte]
  change (if ((lengthODE2Fam G K H).circ n).evalLayer (encodeArgs n v) (D + 3)
      ⟨t, lt_of_lt_of_le hto ((lengthODE2Fam G K H).circ n).hout_le⟩ = true then 1 else 0) = _
  rw [hL3 t hto]
  have hb := bitOf_le_one (lengthODE2 g k h v) t
  interval_cases bitOf (lengthODE2 g k h v) t <;> rfl


end Papers.lipics_mfcs_2024_10
