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

public import «Papers».lipics_mfcs_2024_10.CircuitCombinators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Composition Closure for Uniform & Non-Uniform `FAC⁰` / `FTC⁰`

Constructs the unified composed circuit family `compFam F Gs` simultaneously closing `InFAC0`,
`InFTC0`, `InNonUniformFAC0`, and `InNonUniformFTC0` under functional composition (`inFAC0_comp`,
`inFTC0_comp`, `inNonUniformFAC0_comp`, `inNonUniformFTC0_comp`), together with polynomial width
bounds reused by `ℓ-ODE₃` and `ℓ-ODE₂`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Polynomial Width Bounds for Composition and `ℓ-ODE₃` -/

theorem add_two_le_two_pow_add_two (q : ℕ) : q + 2 ≤ 2 ^ (q + 2) := by
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ']; omega

theorem comp_lower_width_le (n q kG : ℕ) :
    q * (n + 2) ^ (kG + 2) + 2 ≤ (n + 2) ^ (kG + 2 + q + 2) := by
  have hB : 1 ≤ (n + 2) ^ (kG + 2) := Nat.one_le_pow _ _ (by omega)
  have hq1 : q + 2 ≤ (n + 2) ^ (q + 2) :=
    (add_two_le_two_pow_add_two q).trans (Nat.pow_le_pow_left (by omega) _)
  calc q * (n + 2) ^ (kG + 2) + 2
      ≤ q * (n + 2) ^ (kG + 2) + 2 * (n + 2) ^ (kG + 2) := by nlinarith
    _ = (q + 2) * (n + 2) ^ (kG + 2) := by ring
    _ ≤ (n + 2) ^ (q + 2) * (n + 2) ^ (kG + 2) := Nat.mul_le_mul_right _ hq1
    _ = (n + 2) ^ (kG + 2 + q + 2) := by rw [← pow_add]; congr 1; omega

theorem comp_outer_width_le (n kG dF : ℕ) :
    ((n + 2) ^ kG + 2) ^ dF ≤ (n + 2) ^ ((kG + 2) * dF) := by
  have hpow : 1 ≤ (n + 2) ^ kG := Nat.one_le_pow _ _ (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  have hbase : (n + 2) ^ kG + 2 ≤ (n + 2) ^ (kG + 2) :=
    calc (n + 2) ^ kG + 2 ≤ 4 * (n + 2) ^ kG := by omega
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ kG := Nat.mul_le_mul_right _ hsq
      _ = (n + 2) ^ (kG + 2) := by rw [← pow_add, add_comm 2 kG]
  calc ((n + 2) ^ kG + 2) ^ dF
      ≤ ((n + 2) ^ (kG + 2)) ^ dF := Nat.pow_le_pow_left hbase dF
    _ = (n + 2) ^ ((kG + 2) * dF) := by rw [← pow_mul]

theorem ode3_width_le (n d : ℕ) :
    (n + 1) * (n + 2) ^ d + 2 * n + 2 ≤ (n + 2) ^ (d + 2) := by
  have hW : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hsq : 3 * n + 3 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  calc (n + 1) * (n + 2) ^ d + 2 * n + 2
      ≤ (n + 1) * (n + 2) ^ d + (2 * n + 2) * (n + 2) ^ d := by nlinarith
    _ = (3 * n + 3) * (n + 2) ^ d := by ring
    _ ≤ (n + 2) ^ 2 * (n + 2) ^ d := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (d + 2) := by rw [← pow_add, add_comm 2 d]

theorem binLen_evalNat_le {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) :
    binLen (C.evalNat x) ≤ C.outWidth := by
  apply binLen_lt_add_one_of_bitOf_zero
  intro t ht
  rw [← LayeredCircuit.evalOutBit_eq_bitOf_evalNat]
  have hnot : ¬(t < C.outWidth) := by omega
  simp [LayeredCircuit.evalOutBit, hnot]

/-! ### Unified Composition Closure (`compFam`) -/

/-- Maximum depth among the inner circuit families `Gs`. -/
@[expose] def compInnerDepth {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) : ℕ :=
  Finset.univ.sup (fun i : Fin q ↦ (Gs i).depth)

/-- Maximum width degree among the inner circuit families `Gs`. -/
@[expose] def compInnerDeg {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) : ℕ :=
  Finset.univ.sup (fun i : Fin q ↦ (Gs i).deg)

theorem le_compInnerDepth {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (i : Fin q) :
    (Gs i).depth ≤ compInnerDepth Gs :=
  Finset.le_sup (f := fun i : Fin q ↦ (Gs i).depth) (Finset.mem_univ i)

theorem le_compInnerDeg {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (i : Fin q) :
    (Gs i).deg ≤ compInnerDeg Gs :=
  Finset.le_sup (f := fun i : Fin q ↦ (Gs i).deg) (Finset.mem_univ i)

/-- Padded + dualized inner circuit family `((Gs i).padDepth dG _).twinFam`. -/
@[expose] def compInnerTwin {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (i : Fin q) :
    LayeredCircuitFam p :=
  ((Gs i).padDepth (compInnerDepth Gs) (le_compInnerDepth Gs i)).twinFam

theorem compInnerTwin_width_le {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p)
    (i : Fin q) (n : ℕ) :
    ((compInnerTwin Gs i).circ n).width ≤ (n + 2) ^ (compInnerDeg Gs + 2) := by
  dsimp only [compInnerTwin, LayeredCircuitFam.twinFam]
  exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (le_compInnerDeg Gs i) 2)

/-- Plain-`ℕ` layer-0 gate function for `compFam`. -/
@[expose] def compGate0 {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (n w : ℕ) :
    LayeredGateKind :=
  let B := (n + 2) ^ (compInnerDeg Gs + 2)
  if hw : w < q * B then
    let i : Fin q := ⟨w / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    if hr : w % B < ((compInnerTwin Gs i).circ n).width then
      ((compInnerTwin Gs i).circ n).gate0 ⟨w % B, hr⟩
    else .const false
  else if w = q * B + 1 then .const true
  else .const false

/-- Plain-`ℕ` internal-layer gate function for `compFam`. -/
@[expose] def compGateLayer {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e w : ℕ) : LayeredGateKind :=
  let dG := compInnerDepth Gs
  let M := (n + 2) ^ compInnerDeg Gs
  let B := (n + 2) ^ (compInnerDeg Gs + 2)
  if he1 : e < dG then
    if hw : w < q * B then
      let i : Fin q := ⟨w / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      if hr : w % B < ((compInnerTwin Gs i).circ n).width then
        ((compInnerTwin Gs i).circ n).gateLayer ⟨e, he1⟩ ⟨w % B, hr⟩
      else .or
    else if w = q * B + 1 then .and
    else .or
  else if e = dG then
    .or
  else if he3 : e - (dG + 1) < F.depth then
    if hw : w < (F.circ M).width then
      (F.circ M).gateLayer ⟨e - (dG + 1), (F.hdepth M).symm ▸ he3⟩ ⟨w, hw⟩
    else .or
  else .or

/-- Plain-`ℕ` edge function for `compFam`. -/
@[expose] def compEdge {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e u w : ℕ) : Bool :=
  let dG := compInnerDepth Gs
  let M := (n + 2) ^ compInnerDeg Gs
  let B := (n + 2) ^ (compInnerDeg Gs + 2)
  if he1 : e < dG then
    if hw : w < q * B then
      let i : Fin q := ⟨w / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      if u < q * B ∧ u / B = i.1 then
        if hru : u % B < ((compInnerTwin Gs i).circ n).width then
          if hrw : w % B < ((compInnerTwin Gs i).circ n).width then
            ((compInnerTwin Gs i).circ n).edge ⟨e, he1⟩ ⟨u % B, hru⟩ ⟨w % B, hrw⟩
          else false
        else false
      else false
    else false
  else if e = dG then
    if hw : w < (F.circ M).width then
      match (F.circ M).gate0 ⟨w, hw⟩ with
      | .input pos =>
          if hp : pos < q * M then
            let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let r := pos % M
            if r < ((Gs i).circ n).outWidth then decide (u = i.1 * B + 2 * r) else false
          else false
      | .not pos =>
          if hp : pos < q * M then
            let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
            let r := pos % M
            if r < ((Gs i).circ n).outWidth then decide (u = i.1 * B + 2 * r + 1)
            else decide (u = q * B + 1)
          else false
      | .const true => decide (u = q * B + 1)
      | _ => false
    else false
  else if he3 : e - (dG + 1) < F.depth then
    if huf : u < (F.circ M).width then
      if hwf : w < (F.circ M).width then
        (F.circ M).edge ⟨e - (dG + 1), (F.hdepth M).symm ▸ he3⟩ ⟨u, huf⟩ ⟨w, hwf⟩
      else false
    else false
  else false

/-! #### Clean Block Accessor Lemmas -/

private theorem comp_block_div_mod {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (n : ℕ)
    (i : Fin q) (a : Fin ((compInnerTwin Gs i).circ n).width) :
    let B := (n + 2) ^ (compInnerDeg Gs + 2)
    i.1 * B + a.1 < q * B ∧ (i.1 * B + a.1) / B = i.1 ∧ (i.1 * B + a.1) % B = a.1 := by
  have hB : 0 < (n + 2) ^ (compInnerDeg Gs + 2) := Nat.pos_of_ne_zero (by positivity)
  have hle : ((compInnerTwin Gs i).circ n).width ≤ (n + 2) ^ (compInnerDeg Gs + 2) :=
    compInnerTwin_width_le Gs i n
  refine ⟨by nlinarith [i.isLt, a.isLt], ?_, ?_⟩
  · rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (lt_of_lt_of_le a.2 hle), add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le a.2 hle)]

private theorem compGate0_block {p q : ℕ} (Gs : Fin q → LayeredCircuitFam p) (n : ℕ)
    (i : Fin q) (a : Fin ((compInnerTwin Gs i).circ n).width) :
    compGate0 Gs n (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1) =
      ((compInnerTwin Gs i).circ n).gate0 a := by
  obtain ⟨hw, hdiv, hmod⟩ := comp_block_div_mod Gs n i a
  dsimp only [compGate0]
  simp only [hw, ↓reduceDIte, hmod]
  have hfn : ∀ (j : Fin q) (_ : j = i),
      (if h : a.1 < ((compInnerTwin Gs j).circ n).width then
        ((compInnerTwin Gs j).circ n).gate0 ⟨a.1, h⟩ else .const false) =
      ((compInnerTwin Gs i).circ n).gate0 a := by
    rintro _ rfl; simp only [a.2, ↓reduceDIte]
  exact hfn _ (Fin.ext hdiv)

private theorem compGateLayer_block {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e : ℕ) (he : e < compInnerDepth Gs)
    (i : Fin q) (a : Fin ((compInnerTwin Gs i).circ n).width) :
    compGateLayer F Gs n e (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1) =
      ((compInnerTwin Gs i).circ n).gateLayer ⟨e, he⟩ a := by
  obtain ⟨hw, hdiv, hmod⟩ := comp_block_div_mod Gs n i a
  dsimp only [compGateLayer]
  simp only [he, hw, ↓reduceDIte, hmod]
  have hfn : ∀ (j : Fin q) (_ : j = i),
      (if h : a.1 < ((compInnerTwin Gs j).circ n).width then
        ((compInnerTwin Gs j).circ n).gateLayer ⟨e, ((compInnerTwin Gs j).hdepth n).symm ▸ he⟩
          ⟨a.1, h⟩ else .or) =
      ((compInnerTwin Gs i).circ n).gateLayer ⟨e, he⟩ a := by
    rintro _ rfl; simp only [a.2, ↓reduceDIte]
  exact hfn _ (Fin.ext hdiv)

private theorem compGateLayer_pad {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e w : ℕ) (he : e < compInnerDepth Gs)
    (i : Fin q) (hlo : i.1 * (n + 2) ^ (compInnerDeg Gs + 2) +
        ((compInnerTwin Gs i).circ n).width ≤ w)
    (hhi : w < (i.1 + 1) * (n + 2) ^ (compInnerDeg Gs + 2)) :
    compGateLayer F Gs n e w = .or := by
  have hB : 0 < (n + 2) ^ (compInnerDeg Gs + 2) := Nat.pos_of_ne_zero (by positivity)
  have hw : w < q * (n + 2) ^ (compInnerDeg Gs + 2) := by nlinarith [i.isLt]
  have hdiv : w / (n + 2) ^ (compInnerDeg Gs + 2) = i.1 :=
    Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have hmod : w % (n + 2) ^ (compInnerDeg Gs + 2) =
      w - i.1 * (n + 2) ^ (compInnerDeg Gs + 2) := by
    have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2))
    rw [hdiv, mul_comm] at this; omega
  have hnot : ¬(w % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs i).circ n).width) := by
    omega
  dsimp only [compGateLayer]
  simp only [he, hw, ↓reduceDIte, hdiv, hnot]

private theorem compEdge_block {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e u : ℕ) (he : e < compInnerDepth Gs)
    (i : Fin q) (a : Fin ((compInnerTwin Gs i).circ n).width) :
    compEdge F Gs n e u (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1) =
      if u < q * (n + 2) ^ (compInnerDeg Gs + 2) ∧
          u / (n + 2) ^ (compInnerDeg Gs + 2) = i.1 then
        if hru : u % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs i).circ n).width then
          ((compInnerTwin Gs i).circ n).edge ⟨e, he⟩
            ⟨u % (n + 2) ^ (compInnerDeg Gs + 2), hru⟩ a
        else false
      else false := by
  obtain ⟨hw, hdiv, hmod⟩ := comp_block_div_mod Gs n i a
  dsimp only [compEdge]
  simp only [he, hw, ↓reduceDIte, hmod]
  have hfn : ∀ (j : Fin q) (_ : j = i),
      (if u < q * (n + 2) ^ (compInnerDeg Gs + 2) ∧
          u / (n + 2) ^ (compInnerDeg Gs + 2) = j.1 then
        if hru : u % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs j).circ n).width then
          if h : a.1 < ((compInnerTwin Gs j).circ n).width then
            ((compInnerTwin Gs j).circ n).edge ⟨e, ((compInnerTwin Gs j).hdepth n).symm ▸ he⟩
              ⟨u % (n + 2) ^ (compInnerDeg Gs + 2), hru⟩ ⟨a.1, h⟩
          else false
        else false
      else false) =
      if u < q * (n + 2) ^ (compInnerDeg Gs + 2) ∧
          u / (n + 2) ^ (compInnerDeg Gs + 2) = i.1 then
        if hru : u % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs i).circ n).width then
          ((compInnerTwin Gs i).circ n).edge ⟨e, he⟩
            ⟨u % (n + 2) ^ (compInnerDeg Gs + 2), hru⟩ a
        else false
      else false := by
    rintro _ rfl; simp only [a.2, ↓reduceDIte]
  exact hfn ⟨(i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1) / (n + 2) ^ (compInnerDeg Gs + 2),
    Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩ (Fin.ext hdiv)

private theorem compEdge_block_pair {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (n e : ℕ) (he : e < compInnerDepth Gs)
    (i : Fin q) (a b : Fin ((compInnerTwin Gs i).circ n).width) :
    compEdge F Gs n e (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1)
      (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + b.1) =
      ((compInnerTwin Gs i).circ n).edge ⟨e, he⟩ a b := by
  rw [compEdge_block F Gs n e _ he i b]
  obtain ⟨hu, hdiv, hmod⟩ := comp_block_div_mod Gs n i a
  have hc : i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1 < q * (n + 2) ^ (compInnerDeg Gs + 2) ∧
      (i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + a.1) / (n + 2) ^ (compInnerDeg Gs + 2) = i.1 :=
    ⟨hu, hdiv⟩
  simp only [hc, and_self, ↓reduceIte, hmod, a.2, ↓reduceDIte]

/-- Composed circuit family `compFam F Gs` computing `v ↦ f (fun i ↦ gs i v)`.
- Layers `0 .. dG`: run `((Gs i).padDepth dG _).twinFam` side-by-side in disjoint blocks of size
  `B(n) = (n + 2) ^ (kG + 2)`, plus constant-`true` wire `q * B(n) + 1`.
- Layer `dG + 1` (`.or` bridge): wire `a < (F.circ M).width` (`M = (n + 2) ^ kG`) fetches the
  corresponding literal or constant from layer `dG`.
- Layers `dG + 2 .. dG + 1 + F.depth`: copy `F.circ M` verbatim. -/
@[expose] def compFam {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) : LayeredCircuitFam p :=
  let dG := compInnerDepth Gs
  let kG := compInnerDeg Gs
  let degC := max (kG + 2 + q + 2) ((kG + 2) * F.deg)
  { depth := dG + 1 + F.depth
    deg := degC
    circ n :=
      let M := (n + 2) ^ kG
      let CF := F.circ M
      have hOutW : CF.width ≤ (n + 2) ^ degC := by
        rw [F.hwidth M]
        exact (comp_outer_width_le n kG F.deg).trans
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      { depth := dG + 1 + F.depth
        width := (n + 2) ^ degC
        outWidth := CF.outWidth
        hout_le := CF.hout_le.trans hOutW
        gate0 w := compGate0 Gs n w.1
        hgate0 w := by
          dsimp only [compGate0]
          split_ifs with hw hr htop
          · exact ((compInnerTwin Gs _).circ n).hgate0 _
          · exact Or.inr ⟨false, rfl⟩
          · exact Or.inr ⟨true, rfl⟩
          · exact Or.inr ⟨false, rfl⟩
        gateLayer e w := compGateLayer F Gs n e.1 w.1
        hgateLayer e w := by
          dsimp only [compGateLayer]
          split_ifs with he1 hw hr htop he2 he3 hwf
          · exact ((compInnerTwin Gs _).circ n).hgateLayer _ _
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact CF.hgateLayer _ _
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
        edge e u w := compEdge F Gs n e.1 u.1 w.1 }
    hdepth _ := rfl
    hwidth _ := rfl }

theorem compFam_isPureAC {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (hF : F.IsPureAC)
    (hGs : ∀ i, (Gs i).IsPureAC) : (compFam F Gs).IsPureAC := by
  intro n e w
  dsimp only [compFam, compGateLayer]
  split_ifs with he1 hw hr htop he2 he3 hwf
  · exact ((Gs _).padDepth (compInnerDepth Gs) (le_compInnerDepth Gs _)).twinFam_isPureAC
      ((Gs _).padDepth_isPureAC _ _ (hGs _)) n ⟨e.1, he1⟩ _
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · exact hF ((n + 2) ^ compInnerDeg Gs) _ _
  · intro h; cases h
  · intro h; cases h

theorem compFam_computes {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hF : F.Computes f) (hGs : ∀ i, (Gs i).Computes (gs i)) :
    (compFam F Gs).Computes (fun v ↦ f (fun i ↦ gs i v)) := by
  intro n v hv
  set dG := compInnerDepth Gs
  set kG := compInnerDeg Gs
  set M := (n + 2) ^ kG
  set B := (n + 2) ^ (kG + 2)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hLow : q * B + 2 ≤ ((compFam F Gs).circ n).width := by
    dsimp only [compFam]
    exact (comp_lower_width_le n q kG).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hOutW : (F.circ M).width ≤ ((compFam F Gs).circ n).width := by
    dsimp only [compFam]; rw [F.hwidth M]
    exact (comp_outer_width_le n kG F.deg).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hTi_le : ∀ i : Fin q, ((compInnerTwin Gs i).circ n).width ≤ B :=
    fun i ↦ compInnerTwin_width_le Gs i n
  have hLower : ∀ ℓ ≤ dG,
      (∀ (i : Fin q) (a : Fin ((compInnerTwin Gs i).circ n).width),
        ((compFam F Gs).circ n).evalLayer (encodeArgs n v) ℓ
          ⟨i.1 * B + a.1, by have := hTi_le i; nlinarith [i.isLt, a.isLt]⟩ =
          ((compInnerTwin Gs i).circ n).evalLayer (encodeArgs n v) ℓ a) ∧
      ((compFam F Gs).circ n).evalLayer (encodeArgs n v) ℓ ⟨q * B + 1, by omega⟩ = true := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      refine ⟨fun i a ↦ ?_, ?_⟩
      · dsimp only [LayeredCircuit.evalLayer, compFam]
        rw [compGate0_block Gs n i a]
      · dsimp only [LayeredCircuit.evalLayer, compFam, compGate0, B, kG]
        have hnot : ¬(q * (n + 2) ^ (compInnerDeg Gs + 2) + 1 <
            q * (n + 2) ^ (compInnerDeg Gs + 2)) := by omega
        simp only [hnot, ↓reduceDIte, ↓reduceIte]
    | succ ℓ ih =>
      have hℓ_lt : ℓ < dG := hℓ
      have ih' := ih (Nat.le_of_lt hℓ_lt)
      have hℓ_c : ℓ < ((compFam F Gs).circ n).depth := by dsimp only [compFam]; omega
      refine ⟨fun i a ↦ ?_, ?_⟩
      · have hℓ_Ti : ℓ < ((compInnerTwin Gs i).circ n).depth := hℓ_lt
        have hgl : ((compFam F Gs).circ n).gateLayer ⟨ℓ, hℓ_c⟩
              ⟨i.1 * B + a.1, by have := hTi_le i; nlinarith [i.isLt, a.isLt]⟩ =
            ((compInnerTwin Gs i).circ n).gateLayer ⟨ℓ, hℓ_Ti⟩ a :=
          compGateLayer_block F Gs n ℓ hℓ_lt i a
        have hed : ∀ u : Fin ((compFam F Gs).circ n).width,
            ((compFam F Gs).circ n).edge ⟨ℓ, hℓ_c⟩ u
              ⟨i.1 * B + a.1, by have := hTi_le i; nlinarith [i.isLt, a.isLt]⟩ =
              if u.1 < q * B ∧ u.1 / B = i.1 then
                if hru : u.1 % B < ((compInnerTwin Gs i).circ n).width then
                  ((compInnerTwin Gs i).circ n).edge ⟨ℓ, hℓ_Ti⟩ ⟨u.1 % B, hru⟩ a
                else false
              else false :=
          fun u ↦ compEdge_block F Gs n ℓ u.1 hℓ_lt i a
        conv_lhs => rw [LayeredCircuit.evalLayer]
        conv_rhs => rw [LayeredCircuit.evalLayer]
        simp only [hℓ_c, hℓ_Ti, ↓reduceDIte, hgl, hed]
        let emb : Fin ((compInnerTwin Gs i).circ n).width → Fin ((compFam F Gs).circ n).width :=
          fun u ↦ ⟨i.1 * B + u.1, by have := hTi_le i; nlinarith [i.isLt, u.isLt]⟩
        have hemb_inj : Function.Injective emb := by
          intro u₁ u₂ h; ext
          have := congrArg (Fin.val : Fin ((compFam F Gs).circ n).width → ℕ) h
          dsimp [emb] at this; omega
        have hemb_edge : ∀ u : Fin ((compInnerTwin Gs i).circ n).width,
            (if (emb u).1 < q * B ∧ (emb u).1 / B = i.1 then
              if hru : (emb u).1 % B < ((compInnerTwin Gs i).circ n).width then
                ((compInnerTwin Gs i).circ n).edge ⟨ℓ, hℓ_Ti⟩ ⟨(emb u).1 % B, hru⟩ a
              else false else false) = ((compInnerTwin Gs i).circ n).edge ⟨ℓ, hℓ_Ti⟩ u a := by
          intro u
          rw [← compEdge_block F Gs n ℓ (emb u).1 hℓ_lt i a]
          exact compEdge_block_pair F Gs n ℓ hℓ_lt i u a
        rcases ((compInnerTwin Gs i).circ n).hgateLayer ⟨ℓ, hℓ_Ti⟩ a with hg | hg | hg <;> rw [hg]
        · simp only [decide_eq_decide]
          constructor
          · intro hall u hu
            have h1 := hall (emb u) (by rw [hemb_edge u]; exact hu)
            rw [ih'.1 i u] at h1; exact h1
          · intro hall u hu
            by_cases hc : u.1 < q * B ∧ u.1 / B = i.1
            · simp only [hc, and_self, ↓reduceIte] at hu
              by_cases hru : u.1 % B < ((compInnerTwin Gs i).circ n).width
              · simp only [hru, ↓reduceDIte] at hu
                let u' : Fin ((compInnerTwin Gs i).circ n).width := ⟨u.1 % B, hru⟩
                have hueq : u = emb u' := by
                  ext; dsimp [emb, u']
                  have := Nat.div_add_mod u.1 B; rw [hc.2] at this; linarith
                rw [hueq, ih'.1 i u']
                exact hall u' hu
              · simp only [hru, ↓reduceDIte, Bool.false_eq_true] at hu
            · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hu
        · simp only [decide_eq_decide]
          constructor
          · rintro ⟨u, hu, hev⟩
            by_cases hc : u.1 < q * B ∧ u.1 / B = i.1
            · simp only [hc, and_self, ↓reduceIte] at hu
              by_cases hru : u.1 % B < ((compInnerTwin Gs i).circ n).width
              · simp only [hru, ↓reduceDIte] at hu
                let u' : Fin ((compInnerTwin Gs i).circ n).width := ⟨u.1 % B, hru⟩
                have hueq : u = emb u' := by
                  ext; dsimp [emb, u']
                  have := Nat.div_add_mod u.1 B; rw [hc.2] at this; linarith
                rw [hueq, ih'.1 i u'] at hev
                exact ⟨u', hu, hev⟩
              · simp only [hru, ↓reduceDIte, Bool.false_eq_true] at hu
            · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hu
          · rintro ⟨u, hu, hev⟩
            refine ⟨emb u, by rw [hemb_edge u]; exact hu, ?_⟩
            rw [ih'.1 i u]; exact hev
        · dsimp only
          let S := Finset.univ.filter fun u : Fin ((compInnerTwin Gs i).circ n).width ↦
            ((compInnerTwin Gs i).circ n).edge ⟨ℓ, hℓ_Ti⟩ u a = true
          let S1 := S.filter fun u ↦
            ((compInnerTwin Gs i).circ n).evalLayer (encodeArgs n v) ℓ u = true
          let Q := Finset.univ.filter fun u : Fin ((compFam F Gs).circ n).width ↦
            (if u.1 < q * B ∧ u.1 / B = i.1 then
              if hru : u.1 % B < ((compInnerTwin Gs i).circ n).width then
                ((compInnerTwin Gs i).circ n).edge ⟨ℓ, hℓ_Ti⟩ ⟨u.1 % B, hru⟩ a
              else false else false) = true
          let Q1 := Q.filter fun u ↦
            ((compFam F Gs).circ n).evalLayer (encodeArgs n v) ℓ u = true
          have hQ_eq : Q = S.image emb := by
            ext u; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hu
              by_cases hc : u.1 < q * B ∧ u.1 / B = i.1
              · simp only [hc, and_self, ↓reduceIte] at hu
                by_cases hru : u.1 % B < ((compInnerTwin Gs i).circ n).width
                · simp only [hru, ↓reduceDIte] at hu
                  refine ⟨⟨u.1 % B, hru⟩, hu, ?_⟩
                  ext; dsimp [emb]
                  have := Nat.div_add_mod u.1 B; rw [hc.2] at this; linarith
                · simp only [hru, ↓reduceDIte, Bool.false_eq_true] at hu
              · simp only [hc, ↓reduceIte, Bool.false_eq_true] at hu
            · rintro ⟨u', hu', rfl⟩
              rw [hemb_edge u']; exact hu'
          have hQ1_eq : Q1 = S1.image emb := by
            ext u; simp only [Q1, S1, hQ_eq, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u', hu', rfl⟩, hev⟩
              rw [ih'.1 i u'] at hev; exact ⟨u', ⟨hu', hev⟩, rfl⟩
            · rintro ⟨u', ⟨hu', hev⟩, rfl⟩
              refine ⟨⟨u', hu', rfl⟩, ?_⟩
              rw [ih'.1 i u']; exact hev
          change decide (Q.card < 2 * Q1.card) = decide (S.card < 2 * S1.card)
          rw [hQ_eq, hQ1_eq, Finset.card_image_of_injective _ hemb_inj,
            Finset.card_image_of_injective _ hemb_inj]
      · conv_lhs => rw [LayeredCircuit.evalLayer]
        have hnot : ¬(q * (n + 2) ^ (compInnerDeg Gs + 2) + 1 <
            q * (n + 2) ^ (compInnerDeg Gs + 2)) := by omega
        have hℓ_lt' : ℓ < compInnerDepth Gs := hℓ_lt
        have hgl : ((compFam F Gs).circ n).gateLayer ⟨ℓ, hℓ_c⟩ ⟨q * B + 1, by omega⟩ = .and := by
          change compGateLayer F Gs n ℓ (q * B + 1) = .and
          dsimp only [compGateLayer, B, kG]; simp only [hℓ_lt', hnot, ↓reduceDIte, ↓reduceIte]
        have hed : ∀ u, ((compFam F Gs).circ n).edge ⟨ℓ, hℓ_c⟩ u ⟨q * B + 1, by omega⟩ = false := by
          intro u; change compEdge F Gs n ℓ u.1 (q * B + 1) = false
          dsimp only [compEdge, B, kG]; simp only [hℓ_lt', hnot, ↓reduceDIte]
        simp only [hℓ_c, ↓reduceDIte, hgl, hed, Bool.false_eq_true, IsEmpty.forall_iff,
          implies_true, decide_true]
  -- Bridge layer `dG + 1` matches `(F.circ M).evalLayer (encodeArgs M (fun i ↦ gs i v)) 0`
  let gv : Fin q → ℕ := fun i ↦ gs i v
  have hgv_len : ∀ i : Fin q, binLen (gv i) ≤ M := fun i ↦ by
    have hcomp := hGs i n v hv
    calc binLen (gs i v)
        = binLen (((Gs i).circ n).evalNat (encodeArgs n v)) := by rw [hcomp]
      _ ≤ ((Gs i).circ n).outWidth := binLen_evalNat_le _ _
      _ ≤ ((Gs i).circ n).width := ((Gs i).circ n).hout_le
      _ = (n + 2) ^ (Gs i).deg := (Gs i).hwidth n
      _ ≤ M := Nat.pow_le_pow_right (by omega) (le_compInnerDeg Gs i)
  have hGs_bit : ∀ (i : Fin q) (r : ℕ) (hr : r < ((Gs i).circ n).outWidth),
      ((compInnerTwin Gs i).circ n).evalLayer (encodeArgs n v) dG
          ⟨2 * r, by
            have := two_mul_pow_add_two_add_one_le n (Gs i).deg
            have hrw : r < (n + 2) ^ (Gs i).deg :=
              (Gs i).hwidth n ▸ lt_of_lt_of_le hr ((Gs i).circ n).hout_le
            dsimp only [compInnerTwin, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]
            omega⟩ =
        decide (bitOf (gv i) r = 1) ∧
      ((compInnerTwin Gs i).circ n).evalLayer (encodeArgs n v) dG
          ⟨2 * r + 1, by
            have := two_mul_pow_add_two_add_one_le n (Gs i).deg
            have hrw : r < (n + 2) ^ (Gs i).deg :=
              (Gs i).hwidth n ▸ lt_of_lt_of_le hr ((Gs i).circ n).hout_le
            dsimp only [compInnerTwin, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]
            omega⟩ =
        !decide (bitOf (gv i) r = 1) := by
    intro i r hr
    have htw := ((Gs i).padDepth dG (le_compInnerDepth Gs i)).twinFam_evalLayer
      n (encodeArgs n v) dG le_rfl
    dsimp only at htw
    have hpad := congrFun ((Gs i).padDepth_evalLayer dG (le_compInnerDepth Gs i)
      n (encodeArgs n v) dG le_rfl) ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩
    have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat ((Gs i).circ n) (encodeArgs n v) r
    rw [hGs i n v hv] at hbit
    dsimp only [LayeredCircuit.evalOutBit] at hbit
    simp only [hr, ↓reduceDIte] at hbit
    have hD' : ((Gs i).circ n).depth ≤ dG := ((Gs i).hdepth n).symm ▸ le_compInnerDepth Gs i
    have hev_eq : ((Gs i).padDepth dG (le_compInnerDepth Gs i) |>.circ n).evalLayer
        (encodeArgs n v) dG ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩ =
        decide (bitOf (gv i) r = 1) := by
      rw [hpad]
      have hite : (if dG ≤ ((Gs i).circ n).depth then
          ((Gs i).circ n).evalLayer (encodeArgs n v) dG
          else ((Gs i).circ n).evalLayer (encodeArgs n v) ((Gs i).circ n).depth)
            ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩ =
          ((Gs i).circ n).evalLayer (encodeArgs n v) ((Gs i).circ n).depth
            ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩ := by
        split_ifs with hc
        · have heq : dG = ((Gs i).circ n).depth := le_antisymm hc hD'
          rw [heq]
        · rfl
      change (if dG ≤ ((Gs i).circ n).depth then
          ((Gs i).circ n).evalLayer (encodeArgs n v) dG
          else ((Gs i).circ n).evalLayer (encodeArgs n v) ((Gs i).circ n).depth)
            ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩ = _
      rw [hite]
      dsimp only [gv]
      cases hv1 : ((Gs i).circ n).evalLayer (encodeArgs n v) ((Gs i).circ n).depth
          ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩
      · rw [hv1] at hbit; simp only [Bool.false_eq_true, ↓reduceIte] at hbit; simp [← hbit]
      · rw [hv1] at hbit; simp only [↓reduceIte] at hbit; simp [← hbit]
    have hpair := htw.1 ⟨r, lt_of_lt_of_le hr ((Gs i).circ n).hout_le⟩
    rw [hev_eq] at hpair
    exact hpair
  have hBridge : ∀ w : Fin (F.circ M).width,
      ((compFam F Gs).circ n).evalLayer (encodeArgs n v) (dG + 1) ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ =
        (F.circ M).evalLayer (encodeArgs M gv) 0 w := by
    intro w
    have hd_lt : dG < ((compFam F Gs).circ n).depth := by dsimp only [compFam]; omega
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hgl : ((compFam F Gs).circ n).gateLayer ⟨dG, hd_lt⟩
        ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ = .or := by
      change compGateLayer F Gs n dG w.1 = .or
      dsimp only [compGateLayer, dG]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
    simp only [hd_lt, ↓reduceDIte, hgl]
    have hLow_dG := hLower dG le_rfl
    have hed_br : ∀ u, ((compFam F Gs).circ n).edge ⟨dG, hd_lt⟩ u ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ =
        match (F.circ M).gate0 w with
        | .input pos =>
            if hp : pos < q * M then
              let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              let r := pos % M
              if r < ((Gs i).circ n).outWidth then decide (u.1 = i.1 * B + 2 * r) else false
            else false
        | .not pos =>
            if hp : pos < q * M then
              let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
              let r := pos % M
              if r < ((Gs i).circ n).outWidth then decide (u.1 = i.1 * B + 2 * r + 1)
              else decide (u.1 = q * B + 1)
            else false
        | .const true => decide (u.1 = q * B + 1)
        | _ => false := by
      intro u; change compEdge F Gs n dG u.1 w.1 = _
      dsimp only [compEdge, dG, kG, M, B]
      have hw2 : w.1 < (F.circ ((n + 2) ^ compInnerDeg Gs)).width := w.2
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, hw2]; rfl
    simp only [hed_br]
    dsimp only [LayeredCircuit.evalLayer]
    rcases (F.circ M).hgate0 w with ⟨pos, hpos, hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg]
    · simp only [hpos, ↓reduceDIte]
      let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (mul_comm q M ▸ hpos)⟩
      let r := pos % M
      have hrM : r < M := Nat.mod_lt pos hM_pos
      have hpos_eq : i.1 * M + r = pos := by
        dsimp [i, r]; rw [mul_comm]; exact Nat.div_add_mod pos M
      have henc := encodeArgs_apply gv i ⟨r, hrM⟩
      have hfin_pos : (⟨pos, hpos⟩ : Fin (q * M)) = ⟨i.1 * M + r, by nlinarith [i.isLt, hrM]⟩ := by
        ext; exact hpos_eq.symm
      rw [hfin_pos, henc]
      change decide (∃ u : Fin ((compFam F Gs).circ n).width,
          (if r < ((Gs i).circ n).outWidth then decide (u.1 = i.1 * B + 2 * r) else false) =
            true ∧
          ((compFam F Gs).circ n).evalLayer (encodeArgs n v) dG u = true) =
        decide (bitOf (gv i) r = 1)
      by_cases hro : r < ((Gs i).circ n).outWidth
      · simp only [hro, ↓reduceIte, decide_eq_decide]
        have hr_w : 2 * r < ((compInnerTwin Gs i).circ n).width := by
          have := two_mul_pow_add_two_add_one_le n (Gs i).deg
          have hr1 : r < (n + 2) ^ (Gs i).deg :=
            (Gs i).hwidth n ▸ lt_of_lt_of_le hro ((Gs i).circ n).hout_le
          dsimp only [compInnerTwin, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]; omega
        constructor
        · rintro ⟨u, hu, hev⟩
          rw [decide_eq_true_eq] at hu
          have hueq : u = ⟨i.1 * B + 2 * r, by have := hTi_le i; nlinarith [i.isLt, hr_w]⟩ := by
            ext; exact hu
          rw [hueq, hLow_dG.1 i ⟨2 * r, hr_w⟩, (hGs_bit i r hro).1, decide_eq_true_eq] at hev
          exact hev
        · intro hb
          refine ⟨⟨i.1 * B + 2 * r, by have := hTi_le i; nlinarith [i.isLt, hr_w]⟩,
            by simp, ?_⟩
          rw [hLow_dG.1 i ⟨2 * r, hr_w⟩, (hGs_bit i r hro).1, hb]; decide
      · simp only [hro, ↓reduceIte]
        have hzero : bitOf (gv i) r = 0 := by
          dsimp only [gv]
          rw [← hGs i n v hv, ← LayeredCircuit.evalOutBit_eq_bitOf_evalNat]
          simp [LayeredCircuit.evalOutBit, hro]
        simp [hzero]
    · simp only [hpos, ↓reduceDIte]
      let i : Fin q := ⟨pos / M, Nat.div_lt_of_lt_mul (mul_comm q M ▸ hpos)⟩
      let r := pos % M
      have hrM : r < M := Nat.mod_lt pos hM_pos
      have hpos_eq : i.1 * M + r = pos := by
        dsimp [i, r]; rw [mul_comm]; exact Nat.div_add_mod pos M
      have henc := encodeArgs_apply gv i ⟨r, hrM⟩
      have hfin_pos : (⟨pos, hpos⟩ : Fin (q * M)) = ⟨i.1 * M + r, by nlinarith [i.isLt, hrM]⟩ := by
        ext; exact hpos_eq.symm
      rw [hfin_pos, henc]
      change decide (∃ u : Fin ((compFam F Gs).circ n).width,
          (if r < ((Gs i).circ n).outWidth then decide (u.1 = i.1 * B + 2 * r + 1)
            else decide (u.1 = q * B + 1)) = true ∧
          ((compFam F Gs).circ n).evalLayer (encodeArgs n v) dG u = true) =
        !decide (bitOf (gv i) r = 1)
      by_cases hro : r < ((Gs i).circ n).outWidth
      · simp only [hro, ↓reduceIte]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        have hr_w : 2 * r + 1 < ((compInnerTwin Gs i).circ n).width := by
          have := two_mul_pow_add_two_add_one_le n (Gs i).deg
          have hr1 : r < (n + 2) ^ (Gs i).deg :=
            (Gs i).hwidth n ▸ lt_of_lt_of_le hro ((Gs i).circ n).hout_le
          dsimp only [compInnerTwin, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]; omega
        constructor
        · rintro ⟨u, hu, hev⟩
          have hueq : u =
              ⟨i.1 * B + (2 * r + 1), by have := hTi_le i; nlinarith [i.isLt, hr_w]⟩ := by
            ext; dsimp; omega
          rw [hueq, hLow_dG.1 i ⟨2 * r + 1, hr_w⟩, (hGs_bit i r hro).2] at hev
          exact hev
        · intro hb
          refine ⟨⟨i.1 * B + (2 * r + 1), by have := hTi_le i; nlinarith [i.isLt, hr_w]⟩,
            by dsimp; omega, ?_⟩
          rw [hLow_dG.1 i ⟨2 * r + 1, hr_w⟩, (hGs_bit i r hro).2]; exact hb
      · simp only [hro, ↓reduceIte]
        have hzero : bitOf (gv i) r = 0 := by
          dsimp only [gv]
          rw [← hGs i n v hv, ← LayeredCircuit.evalOutBit_eq_bitOf_evalNat]
          simp [LayeredCircuit.evalOutBit, hro]
        rw [hzero]
        simp only [Nat.zero_ne_one, decide_false, Bool.not_false, decide_eq_true_eq]
        exact ⟨⟨q * B + 1, lt_of_lt_of_le (by omega) hLow⟩, rfl, hLow_dG.2⟩
    · cases val
      · simp
      · simp only [decide_eq_true_eq]
        exact ⟨⟨q * B + 1, lt_of_lt_of_le (by omega) hLow⟩, rfl, hLow_dG.2⟩
  -- Induct on upper layers `0 .. F.depth`
  have hUpper : ∀ ℓ ≤ F.depth, ∀ w : Fin (F.circ M).width,
      ((compFam F Gs).circ n).evalLayer (encodeArgs n v) (dG + 1 + ℓ)
          ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ =
        (F.circ M).evalLayer (encodeArgs M gv) ℓ w := by
    intro ℓ hℓ
    induction ℓ with
    | zero => exact hBridge
    | succ ℓ ih =>
      intro w
      have hℓ_lt : ℓ < F.depth := hℓ
      have hℓ_F : ℓ < (F.circ M).depth := (F.hdepth M).symm ▸ hℓ_lt
      have hℓ_C : dG + 1 + ℓ < ((compFam F Gs).circ n).depth := by dsimp only [compFam]; omega
      have ih' := ih (Nat.le_of_lt hℓ_lt)
      have hsub : compInnerDepth Gs + 1 + ℓ - (compInnerDepth Gs + 1) = ℓ :=
        Nat.add_sub_cancel_left (compInnerDepth Gs + 1) ℓ
      have hgl : ((compFam F Gs).circ n).gateLayer ⟨dG + 1 + ℓ, hℓ_C⟩
            ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ = (F.circ M).gateLayer ⟨ℓ, hℓ_F⟩ w := by
        change compGateLayer F Gs n (dG + 1 + ℓ) w.1 = _
        dsimp only [compGateLayer, dG, kG, M]
        have h1 : ¬(compInnerDepth Gs + 1 + ℓ < compInnerDepth Gs) := by omega
        have h2 : ¬(compInnerDepth Gs + 1 + ℓ = compInnerDepth Gs) := by omega
        have hw2 : w.1 < (F.circ ((n + 2) ^ compInnerDeg Gs)).width := w.2
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte, hsub, hℓ_lt, hw2, ↓reduceDIte]
        rfl
      have hed : ∀ u : Fin ((compFam F Gs).circ n).width,
          ((compFam F Gs).circ n).edge ⟨dG + 1 + ℓ, hℓ_C⟩ u ⟨w.1, lt_of_lt_of_le w.2 hOutW⟩ =
            if hu : u.1 < (F.circ M).width then
              (F.circ M).edge ⟨ℓ, hℓ_F⟩ ⟨u.1, hu⟩ w
            else false := by
        intro u
        change compEdge F Gs n (dG + 1 + ℓ) u.1 w.1 = _
        dsimp only [compEdge, dG, kG, M]
        have h1 : ¬(compInnerDepth Gs + 1 + ℓ < compInnerDepth Gs) := by omega
        have h2 : ¬(compInnerDepth Gs + 1 + ℓ = compInnerDepth Gs) := by omega
        have hw2 : w.1 < (F.circ ((n + 2) ^ compInnerDeg Gs)).width := w.2
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte, hsub, hℓ_lt, hw2, ↓reduceDIte]
        split_ifs <;> rfl
      rw [show dG + 1 + (ℓ + 1) = (dG + 1 + ℓ) + 1 by omega]
      conv_lhs => rw [LayeredCircuit.evalLayer]
      conv_rhs => rw [LayeredCircuit.evalLayer]
      simp only [hℓ_C, hℓ_F, ↓reduceDIte, hgl, hed]
      let emb : Fin (F.circ M).width → Fin ((compFam F Gs).circ n).width :=
        fun u ↦ ⟨u.1, lt_of_lt_of_le u.2 hOutW⟩
      have hemb_inj : Function.Injective emb :=
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin ((compFam F Gs).circ n).width → ℕ) h)
      rcases (F.circ M).hgateLayer ⟨ℓ, hℓ_F⟩ w with hg | hg | hg <;> rw [hg]
      · simp only [decide_eq_decide]
        constructor
        · intro hall u hu
          have h1 := hall (emb u) (by simp [emb, u.2, hu])
          rw [ih' u] at h1; exact h1
        · intro hall u hu
          by_cases huf : u.1 < (F.circ M).width
          · simp only [huf, ↓reduceDIte] at hu
            have hueq : u = emb ⟨u.1, huf⟩ := by ext; rfl
            rw [hueq, ih' ⟨u.1, huf⟩]; exact hall ⟨u.1, huf⟩ hu
          · simp only [huf, ↓reduceDIte, Bool.false_eq_true] at hu
      · simp only [decide_eq_decide]
        constructor
        · rintro ⟨u, hu, hev⟩
          by_cases huf : u.1 < (F.circ M).width
          · simp only [huf, ↓reduceDIte] at hu
            have hueq : u = emb ⟨u.1, huf⟩ := by ext; rfl
            rw [hueq, ih' ⟨u.1, huf⟩] at hev
            exact ⟨⟨u.1, huf⟩, hu, hev⟩
          · simp only [huf, ↓reduceDIte, Bool.false_eq_true] at hu
        · rintro ⟨u, hu, hev⟩
          refine ⟨emb u, by simp [emb, u.2, hu], ?_⟩
          rw [ih' u]; exact hev
      · dsimp only
        let S := Finset.univ.filter fun u : Fin (F.circ M).width ↦
          (F.circ M).edge ⟨ℓ, hℓ_F⟩ u w = true
        let S1 := S.filter fun u ↦ (F.circ M).evalLayer (encodeArgs M gv) ℓ u = true
        let Q := Finset.univ.filter fun u : Fin ((compFam F Gs).circ n).width ↦
          (if hu : u.1 < (F.circ M).width then (F.circ M).edge ⟨ℓ, hℓ_F⟩ ⟨u.1, hu⟩ w else false) =
            true
        let Q1 := Q.filter fun u ↦
          ((compFam F Gs).circ n).evalLayer (encodeArgs n v) (dG + 1 + ℓ) u = true
        have hQ_eq : Q = S.image emb := by
          ext u; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hu
            by_cases huf : u.1 < (F.circ M).width
            · simp only [huf, ↓reduceDIte] at hu
              exact ⟨⟨u.1, huf⟩, hu, by ext; rfl⟩
            · simp only [huf, ↓reduceDIte, Bool.false_eq_true] at hu
          · rintro ⟨u', hu', rfl⟩; simp [emb, u'.2, hu']
        have hQ1_eq : Q1 = S1.image emb := by
          ext u; simp only [Q1, S1, hQ_eq, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u', hu', rfl⟩, hev⟩
            rw [ih' u'] at hev; exact ⟨u', ⟨hu', hev⟩, rfl⟩
          · rintro ⟨u', ⟨hu', hev⟩, rfl⟩
            refine ⟨⟨u', hu', rfl⟩, ?_⟩
            rw [ih' u']; exact hev
        change decide (Q.card < 2 * Q1.card) = decide (S.card < 2 * S1.card)
        rw [hQ_eq, hQ1_eq, Finset.card_image_of_injective _ hemb_inj,
          Finset.card_image_of_injective _ hemb_inj]
  -- Conclude `evalNat` equality
  change ((compFam F Gs).circ n).evalNat (encodeArgs n v) = f gv
  rw [← hF M gv hgv_len]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  change ∑ t ∈ Finset.range (F.circ M).outWidth, _ = _
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hto : t < (F.circ M).outWidth := Finset.mem_range.mp ht
  congr 1
  have heq := hUpper F.depth le_rfl ⟨t, lt_of_lt_of_le hto (F.circ M).hout_le⟩
  have hdepF : (F.circ M).depth = F.depth := F.hdepth M
  have hto' : t < ((compFam F Gs).circ n).outWidth := hto
  simp only [hto, hto', ↓reduceDIte]
  rw [show ((compFam F Gs).circ n).depth = dG + 1 + F.depth from rfl, hdepF]
  rw [heq]

theorem compFam_isFOUniform {p q : ℕ} (F : LayeredCircuitFam q)
    (Gs : Fin q → LayeredCircuitFam p) (hF : F.IsFOUniform)
    (hGs : ∀ i, (Gs i).IsFOUniform) : (compFam F Gs).IsFOUniform := by
  have hTU : ∀ i, (compInnerTwin Gs i).IsFOUniform := fun i ↦
    ((Gs i).padDepth (compInnerDepth Gs) (le_compInnerDepth Gs i)).twinFam_isFOUniform
      ((Gs i).padDepth_isFOUniform (compInnerDepth Gs) (le_compInnerDepth Gs i) (hGs i))
  let Mt : ∀ {k}, ArithTerm k := powAdd2Term (compInnerDeg Gs)
  let Bt : ∀ {k}, ArithTerm k := powAdd2Term (compInnerDeg Gs + 2)
  let WFt : ∀ {k}, ArithTerm k := ArithTerm.substNParam Mt (powAdd2Term F.deg)
  have hWFt : ∀ {k} (n : ℕ) (env : Fin k → ℕ),
      WFt.eval n env = (F.circ ((n + 2) ^ compInnerDeg Gs)).width := by
    intro k n env; simp [WFt, Mt, F.hwidth]
  obtain ⟨φFout, hφFout⟩ := hF.outLt
  obtain ⟨φFin, hφFin⟩ := hF.gate0In
  obtain ⟨φFnot, hφFnot⟩ := hF.gate0Not
  obtain ⟨φFct, hφFct⟩ := hF.gate0ConstTrue
  choose φGout hφGout using fun i ↦ (hGs i).outLt
  choose φTin hφTin using fun i ↦ (hTU i).gate0In
  choose φTnot hφTnot using fun i ↦ (hTU i).gate0Not
  choose φTct hφTct using fun i ↦ (hTU i).gate0ConstTrue
  have hB_pos : ∀ n, 0 < (n + 2) ^ (compInnerDeg Gs + 2) :=
    fun n ↦ Nat.pos_of_ne_zero (by positivity)
  have hM_pos : ∀ n, 0 < (n + 2) ^ compInnerDeg Gs :=
    fun n ↦ Nat.pos_of_ne_zero (by positivity)
  refine
    { outLt := ⟨.and (.lt (.var 0) WFt) (ArithFormula.substNParam Mt φFout), fun n w ↦ ?_⟩
      gate0In := ⟨ArithFormula.disjRange q (fun i ↦
        .ex (powAdd2Term ((Gs i).deg + 2))
          (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.var 0)))
            ((φTin i).relabel (Fin.cases 0 (fun _ ↦ 2))))), fun n w pos ↦ ?_⟩
      gate0Not := ⟨ArithFormula.disjRange q (fun i ↦
        .ex (powAdd2Term ((Gs i).deg + 2))
          (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.var 0)))
            ((φTnot i).relabel (Fin.cases 0 (fun _ ↦ 2))))), fun n w pos ↦ ?_⟩
      gate0ConstTrue := ⟨.or (.eq (.var 0) (.add (.mul (.const q) Bt) (.const 1)))
        (ArithFormula.disjRange q (fun i ↦
          .ex (powAdd2Term ((Gs i).deg + 2))
            (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.var 0)))
              ((φTct i).relabel (fun _ ↦ 0))))), fun n w ↦ ?_⟩
      gateLayerIsAnd := fun e ↦ ?_
      gateLayerIsOr := fun e ↦ ?_
      edgeFormula := fun e ↦ ?_ }
  · -- outLt
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_substNParam,
      Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, hWFt, Mt, eval_powAdd2Term]
    dsimp only [compFam]
    constructor
    · rintro ⟨hw, hlt⟩
      rw [hφFout _ ⟨w, hw⟩, decide_eq_true_eq] at hlt; exact hlt
    · intro hlt
      refine ⟨lt_of_lt_of_le hlt (F.circ _).hout_le, ?_⟩
      rw [hφFout _ ⟨w, lt_of_lt_of_le hlt (F.circ _).hout_le⟩, decide_eq_true_eq]; exact hlt
  · -- gate0In
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, hpos⟩
    rw [Bool.eq_iff_iff]
    rw [ArithFormula.eval_disjRange]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one,
      Matrix.cons_val_zero]
    have hcomp : ∀ r : ℕ,
        (Fin.cons r ![w, pos] ∘ Fin.cases (0 : Fin 3) fun _ ↦ (2 : Fin 3)) = ![r, pos] := by
      intro r; funext k; fin_cases k <;> rfl
    change _ ↔ compGate0 Gs n w = .input pos
    constructor
    · rintro ⟨i, r, hr, hweq, hin⟩
      have hrw : r < ((compInnerTwin Gs i).circ n).width := hr
      rw [hcomp, hφTin i n ⟨r, hrw⟩ ⟨pos, hpos⟩, decide_eq_true_eq] at hin
      rw [hweq, compGate0_block Gs n i ⟨r, hrw⟩]; exact hin
    · intro h
      dsimp only [compGate0] at h
      split_ifs at h with hw hr
      · let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
          Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
        refine ⟨i, w % (n + 2) ^ (compInnerDeg Gs + 2), hr, ?_, ?_⟩
        · dsimp [i]; have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); linarith
        · rw [hcomp, hφTin i n ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩ ⟨pos, hpos⟩,
            decide_eq_true_eq]
          exact h
  · -- gate0Not
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, hpos⟩
    rw [Bool.eq_iff_iff]
    rw [ArithFormula.eval_disjRange]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one,
      Matrix.cons_val_zero]
    have hcomp : ∀ r : ℕ,
        (Fin.cons r ![w, pos] ∘ Fin.cases (0 : Fin 3) fun _ ↦ (2 : Fin 3)) = ![r, pos] := by
      intro r; funext k; fin_cases k <;> rfl
    change _ ↔ compGate0 Gs n w = .not pos
    constructor
    · rintro ⟨i, r, hr, hweq, hnt⟩
      have hrw : r < ((compInnerTwin Gs i).circ n).width := hr
      rw [hcomp, hφTnot i n ⟨r, hrw⟩ ⟨pos, hpos⟩, decide_eq_true_eq] at hnt
      rw [hweq, compGate0_block Gs n i ⟨r, hrw⟩]; exact hnt
    · intro h
      dsimp only [compGate0] at h
      split_ifs at h with hw hr
      · let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
          Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
        refine ⟨i, w % (n + 2) ^ (compInnerDeg Gs + 2), hr, ?_, ?_⟩
        · dsimp [i]; have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); linarith
        · rw [hcomp, hφTnot i n ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩ ⟨pos, hpos⟩,
            decide_eq_true_eq]
          exact h
  · -- gate0ConstTrue
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_disjRange, ArithFormula.eval_and,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one]
    have hcomp1 : ∀ r : ℕ,
        ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r := by
      intro r; funext _; rfl
    change _ ↔ compGate0 Gs n w = .const true
    constructor
    · rintro (htop | ⟨i, r, hr, hweq, hct⟩)
      · dsimp only [compGate0]
        simp [htop]
      · have hrw : r < ((compInnerTwin Gs i).circ n).width := hr
        rw [hcomp1, hφTct i n ⟨r, hrw⟩, decide_eq_true_eq] at hct
        rw [hweq, compGate0_block Gs n i ⟨r, hrw⟩]; exact hct
    · intro h
      dsimp only [compGate0] at h
      by_cases hw : w < q * (n + 2) ^ (compInnerDeg Gs + 2)
      · simp only [hw, ↓reduceDIte] at h
        let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
          Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
        by_cases hr : w % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs i).circ n).width
        · simp only [show w % (n + 2) ^ (compInnerDeg Gs + 2) <
            ((compInnerTwin Gs ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
              Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩).circ n).width from hr, ↓reduceDIte] at h
          right; refine ⟨i, w % (n + 2) ^ (compInnerDeg Gs + 2), hr, ?_, ?_⟩
          · dsimp [i]; have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); linarith
          · rw [hcomp1, hφTct i n ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩, decide_eq_true_eq]
            exact h
        · simp only [show ¬(w % (n + 2) ^ (compInnerDeg Gs + 2) <
            ((compInnerTwin Gs ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
              Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩).circ n).width) from hr, ↓reduceDIte] at h
          cases h
      · simp only [hw, ↓reduceDIte] at h
        split_ifs at h with htop
        · exact Or.inl htop
        · cases h
  · -- gateLayerIsAnd
    by_cases he1 : e.1 < compInnerDepth Gs
    · choose φTa hφTa using fun i ↦ (hTU i).gateLayerIsAnd ⟨e.1, he1⟩
      refine ⟨.or (.eq (.var 0) (.add (.mul (.const q) Bt) (.const 1)))
        (ArithFormula.disjRange q (fun i ↦
          .ex (powAdd2Term ((Gs i).deg + 2))
            (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.var 0)))
              ((φTa i).relabel (fun _ ↦ 0))))), fun n w ↦ ?_⟩
      rcases w with ⟨w, _⟩
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval, ArithFormula.eval_disjRange, ArithFormula.eval_and,
        ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one]
      have hcomp1 : ∀ r : ℕ,
          ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r := by
        intro r; funext _; rfl
      change _ ↔ compGateLayer F Gs n e.1 w = .and
      constructor
      · rintro (htop | ⟨i, r, hr, hweq, ha⟩)
        · dsimp only [compGateLayer]
          simp [he1, htop]
        · have hrw : r < ((compInnerTwin Gs i).circ n).width := hr
          rw [hcomp1, hφTa i n ⟨r, hrw⟩, decide_eq_true_eq] at ha
          rw [hweq, compGateLayer_block F Gs n e.1 he1 i ⟨r, hrw⟩]; exact ha
      · intro h
        dsimp only [compGateLayer] at h
        simp only [he1, ↓reduceDIte] at h
        split_ifs at h with hw hr htop
        · let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
            Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
          right; refine ⟨i, w % (n + 2) ^ (compInnerDeg Gs + 2), hr, ?_, ?_⟩
          · dsimp [i]; have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); linarith
          · rw [hcomp1, hφTa i n ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩, decide_eq_true_eq]
            exact h
        · exact Or.inl htop
    · by_cases he2 : e.1 = compInnerDepth Gs
      · refine ⟨.falsum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .falsum = decide (compGateLayer F Gs n e.1 w = .and)
        dsimp only [compGateLayer, ArithFormula.eval]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte]
        symm; simp only [decide_eq_false_iff_not]; intro h; cases h
      · have heF : e.1 - (compInnerDepth Gs + 1) < F.depth := by
          have := e.2; dsimp only [compFam] at this; omega
        obtain ⟨φFa, hφFa⟩ := hF.gateLayerIsAnd ⟨e.1 - (compInnerDepth Gs + 1), heF⟩
        refine ⟨.and (.lt (.var 0) WFt) (ArithFormula.substNParam Mt φFa), fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_substNParam,
          Bool.and_eq_true, decide_eq_true_eq]
        simp only [ArithTerm.eval, hWFt, Mt, eval_powAdd2Term]
        change _ ↔ compGateLayer F Gs n e.1 w = .and
        dsimp only [compGateLayer]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte, heF, ↓reduceDIte]
        constructor
        · rintro ⟨hw, ha⟩
          rw [hφFa _ ⟨w, hw⟩, decide_eq_true_eq] at ha
          simp only [hw, ↓reduceDIte, ha]
        · intro h
          split_ifs at h with hw
          refine ⟨hw, ?_⟩
          rw [hφFa _ ⟨w, hw⟩, decide_eq_true_eq]; exact h
  · -- gateLayerIsOr
    by_cases he1 : e.1 < compInnerDepth Gs
    · choose φTo hφTo using fun i ↦ (hTU i).gateLayerIsOr ⟨e.1, he1⟩
      refine ⟨.or (.and (.le (.mul (.const q) Bt) (.var 0))
          (.not (.eq (.var 0) (.add (.mul (.const q) Bt) (.const 1)))))
        (ArithFormula.disjRange q (fun i ↦
          .or
            (.ex (powAdd2Term ((Gs i).deg + 2))
              (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.var 0)))
                ((φTo i).relabel (fun _ ↦ 0))))
            (.and (.le (.add (.mul (.const i.1) Bt) (powAdd2Term ((Gs i).deg + 2))) (.var 0))
              (.lt (.var 0) (.mul (.const (i.1 + 1)) Bt))))), fun n w ↦ ?_⟩
      rcases w with ⟨w, _⟩
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval, ArithFormula.eval_disjRange, ArithFormula.eval_and,
        ArithFormula.eval_lt, ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one]
      have hcomp1 : ∀ r : ℕ,
          ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r := by
        intro r; funext _; rfl
      change _ ↔ compGateLayer F Gs n e.1 w = .or
      constructor
      · rintro (⟨hge, hne⟩ | ⟨i, ⟨r, hr, hweq, ho⟩ | ⟨hlo, hhi⟩⟩)
        · dsimp only [compGateLayer]
          have hnot : ¬(w < q * (n + 2) ^ (compInnerDeg Gs + 2)) := by omega
          simp [he1, hnot, hne]
        · have hrw : r < ((compInnerTwin Gs i).circ n).width := hr
          rw [hcomp1, hφTo i n ⟨r, hrw⟩, decide_eq_true_eq] at ho
          rw [hweq, compGateLayer_block F Gs n e.1 he1 i ⟨r, hrw⟩]; exact ho
        · exact compGateLayer_pad F Gs n e.1 w he1 i hlo hhi
      · intro h
        dsimp only [compGateLayer] at h
        simp only [he1, ↓reduceDIte] at h
        by_cases hw : w < q * (n + 2) ^ (compInnerDeg Gs + 2)
        · simp only [hw, ↓reduceDIte] at h
          let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
            Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
          by_cases hr : w % (n + 2) ^ (compInnerDeg Gs + 2) < ((compInnerTwin Gs i).circ n).width
          · have h' : ((compInnerTwin Gs i).circ n).gateLayer ⟨e.1, he1⟩
                ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩ = .or := by
              change (if hr' : w % (n + 2) ^ (compInnerDeg Gs + 2) <
                  ((compInnerTwin Gs i).circ n).width then
                ((compInnerTwin Gs i).circ n).gateLayer ⟨e.1, he1⟩
                  ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr'⟩ else .or) = .or at h
              simp only [hr, ↓reduceDIte] at h; exact h
            right; refine ⟨i, Or.inl ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr, ?_, ?_⟩⟩
            · dsimp [i]; have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); linarith
            · rw [hcomp1, hφTo i n ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hr⟩, decide_eq_true_eq]
              exact h'
          · right; refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
            · have hdm := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2))
              have hge : (n + 2) ^ ((Gs i).deg + 2) ≤ w % (n + 2) ^ (compInnerDeg Gs + 2) := by
                dsimp only [compInnerTwin, LayeredCircuitFam.twinFam, LayeredCircuitFam.padDepth]
                  at hr
                omega
              dsimp [i]; nlinarith
            · have hdm := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2))
              have hml := Nat.mod_lt w (hB_pos n)
              dsimp [i]; nlinarith
        · simp only [hw, ↓reduceDIte] at h
          split_ifs at h with htop
          exact Or.inl ⟨by omega, htop⟩
    · by_cases he2 : e.1 = compInnerDepth Gs
      · refine ⟨.verum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .verum = decide (compGateLayer F Gs n e.1 w = .or)
        dsimp only [compGateLayer, ArithFormula.eval]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte, decide_true]
        rfl
      · have heF : e.1 - (compInnerDepth Gs + 1) < F.depth := by
          have := e.2; dsimp only [compFam] at this; omega
        obtain ⟨φFo, hφFo⟩ := hF.gateLayerIsOr ⟨e.1 - (compInnerDepth Gs + 1), heF⟩
        refine ⟨.or (.le WFt (.var 0)) (ArithFormula.substNParam Mt φFo), fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_substNParam, Bool.or_eq_true,
          decide_eq_true_eq]
        simp only [ArithTerm.eval, hWFt, Mt, eval_powAdd2Term]
        change _ ↔ compGateLayer F Gs n e.1 w = .or
        dsimp only [compGateLayer]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte, heF, ↓reduceDIte]
        constructor
        · rintro (hge | ho)
          · have hnot : ¬(w < (F.circ ((n + 2) ^ compInnerDeg Gs)).width) := by omega
            simp only [hnot, ↓reduceDIte]
          · by_cases hw : w < (F.circ ((n + 2) ^ compInnerDeg Gs)).width
            · rw [hφFo _ ⟨w, hw⟩, decide_eq_true_eq] at ho
              simp only [hw, ↓reduceDIte, ho]
            · simp only [hw, ↓reduceDIte]
        · intro h
          by_cases hw : w < (F.circ ((n + 2) ^ compInnerDeg Gs)).width
          · simp only [hw, ↓reduceDIte] at h
            right; rw [hφFo _ ⟨w, hw⟩, decide_eq_true_eq]; exact h
          · left; omega
  · -- edgeFormula
    by_cases he1 : e.1 < compInnerDepth Gs
    · choose φTe hφTe using fun i ↦ (hTU i).edgeFormula ⟨e.1, he1⟩
      refine ⟨ArithFormula.disjRange q (fun i ↦
        .ex (powAdd2Term ((Gs i).deg + 2))
          (.ex (powAdd2Term ((Gs i).deg + 2))
            (.and (.eq (.var 2) (.add (.mul (.const i.1) Bt) (.var 0)))
              (.and (.eq (.var 3) (.add (.mul (.const i.1) Bt) (.var 1)))
                ((φTe i).relabel (Fin.cases 0 (fun _ ↦ 1))))))), fun n u w ↦ ?_⟩
      rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
      have h2_4 : ∀ a b : ℕ,
          @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u, w]) 2 = u :=
        fun _ _ ↦ rfl
      have h3_4 : ∀ a b : ℕ,
          @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u, w]) 3 = w :=
        fun _ _ ↦ rfl
      have hce : ∀ b a : ℕ,
          (Fin.cons a (Fin.cons b ![u, w]) ∘ Fin.cases (0 : Fin 4) fun _ ↦ (1 : Fin 4)) =
            ![a, b] := by intro b a; funext k; fin_cases k <;> rfl
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval_disjRange, ArithFormula.eval, ArithFormula.eval_and,
        ArithFormula.eval_relabel, Bool.and_eq_true, decide_eq_true_eq]
      simp only [ArithTerm.eval, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one, h2_4, h3_4]
      change _ ↔ compEdge F Gs n e.1 u w = true
      constructor
      · rintro ⟨i, b, hb, a, ha, hueq, hweq, hed⟩
        have haw : a < ((compInnerTwin Gs i).circ n).width := ha
        have hbw : b < ((compInnerTwin Gs i).circ n).width := hb
        rw [hce, hφTe i n ⟨a, haw⟩ ⟨b, hbw⟩] at hed
        rw [hueq, hweq, compEdge_block_pair F Gs n e.1 he1 i ⟨a, haw⟩ ⟨b, hbw⟩]; exact hed
      · intro h
        dsimp only [compEdge] at h
        simp only [he1, ↓reduceDIte] at h
        split_ifs at h with hw hu hru hrw
        let i : Fin q := ⟨w / (n + 2) ^ (compInnerDeg Gs + 2),
          Nat.div_lt_of_lt_mul (mul_comm q _ ▸ hw)⟩
        refine ⟨i, w % (n + 2) ^ (compInnerDeg Gs + 2), hrw,
          u % (n + 2) ^ (compInnerDeg Gs + 2), hru, ?_, ?_, ?_⟩
        · have := Nat.div_add_mod u ((n + 2) ^ (compInnerDeg Gs + 2))
          dsimp [i]; rw [hu.2] at this; linarith
        · have := Nat.div_add_mod w ((n + 2) ^ (compInnerDeg Gs + 2)); dsimp [i]; linarith
        · rw [hce, hφTe i n ⟨u % (n + 2) ^ (compInnerDeg Gs + 2), hru⟩
            ⟨w % (n + 2) ^ (compInnerDeg Gs + 2), hrw⟩]; exact h
    · by_cases he2 : e.1 = compInnerDepth Gs
      · -- Bridge layer `e = compInnerDepth Gs` uniformity!
        let φFinM : ArithFormula 2 := ArithFormula.substNParam Mt φFin
        let φFnotM : ArithFormula 2 := ArithFormula.substNParam Mt φFnot
        let φFctM : ArithFormula 1 := ArithFormula.substNParam Mt φFct
        refine ⟨.and (.lt (.var 1) WFt)
          (.or
            (.and (φFctM.relabel (fun _ ↦ 1))
              (.eq (.var 0) (.add (.mul (.const q) Bt) (.const 1))))
            (ArithFormula.disjRange q (fun i ↦
              .ex Mt (.or
                (.and (.lt (.var 0) (powAdd2Term (Gs i).deg))
                  (.and ((φGout i).relabel (fun _ ↦ 0))
                    (.or
                      (.and (.eq (.var 1) (.add (.mul (.const i.1) Bt) (.mul (.const 2) (.var 0))))
                        (.ex (.mul (.const q) Mt)
                          (.and (.eq (.var 0) (.add (.mul (.const i.1) Mt) (.var 1)))
                            (φFinM.relabel (Fin.cases 3 (fun _ ↦ 0))))))
                      (.and (.eq (.var 1)
                          (.add (.add (.mul (.const i.1) Bt) (.mul (.const 2) (.var 0)))
                            (.const 1)))
                        (.ex (.mul (.const q) Mt)
                          (.and (.eq (.var 0) (.add (.mul (.const i.1) Mt) (.var 1)))
                            (φFnotM.relabel (Fin.cases 3 (fun _ ↦ 0)))))))))
                (.and (.not (.and (.lt (.var 0) (powAdd2Term (Gs i).deg))
                    ((φGout i).relabel (fun _ ↦ 0))))
                  (.and (.eq (.var 1) (.add (.mul (.const q) Bt) (.const 1)))
                    (.ex (.mul (.const q) Mt)
                      (.and (.eq (.var 0) (.add (.mul (.const i.1) Mt) (.var 1)))
                        (φFnotM.relabel (Fin.cases 3 (fun _ ↦ 0))))))))))),
          fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        have h3_4 : ∀ pos r : ℕ,
            (@Fin.cons 3 (fun _ ↦ ℕ) pos (@Fin.cons 2 (fun _ ↦ ℕ) r ![u, w]) ∘
              Fin.cases (3 : Fin 4) fun _ ↦ (0 : Fin 4)) = ![w, pos] := by
          intro pos r; funext k; fin_cases k <;> rfl
        have hcomp_ct : ((![u, w] : Fin 2 → ℕ) ∘ fun _ : Fin 1 ↦ (1 : Fin 2)) =
            fun _ ↦ w := by funext _; rfl
        have hcomp_go : ∀ r : ℕ,
            (@Fin.cons 2 (fun _ ↦ ℕ) r ![u, w] ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) =
              fun _ ↦ r := by intro r; funext _; rfl
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval,
          ArithFormula.eval_disjRange, ArithFormula.eval_relabel, ArithFormula.eval_substNParam,
          φFinM, φFnotM, φFctM, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        simp only [ArithTerm.eval, hWFt, Mt, Bt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, h3_4, hcomp_ct, hcomp_go]
        change _ ↔ compEdge F Gs n e.1 u w = true
        dsimp only [compEdge]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte]
        have hout_iff : ∀ (i : Fin q) (r : ℕ),
            (r < (n + 2) ^ (Gs i).deg ∧ (φGout i).eval n (fun _ ↦ r) = true) ↔
              r < ((Gs i).circ n).outWidth := by
          intro i r; constructor
          · rintro ⟨hrw, hgo⟩
            have hrw' : r < ((Gs i).circ n).width := ((Gs i).hwidth n).symm ▸ hrw
            rw [hφGout i n ⟨r, hrw'⟩, decide_eq_true_eq] at hgo; exact hgo
          · intro hro
            have hrw' : r < ((Gs i).circ n).width := lt_of_lt_of_le hro ((Gs i).circ n).hout_le
            refine ⟨(Gs i).hwidth n ▸ hrw', ?_⟩
            rw [hφGout i n ⟨r, hrw'⟩, decide_eq_true_eq]; exact hro
        constructor
        · rintro ⟨hw, ⟨hct, hueq⟩ | ⟨i, r, hrM, ⟨hrw, hgo, ⟨hu2, pos, hp, hpeq, hin⟩ |
              ⟨hu2, pos, hp, hpeq, hnt⟩⟩ | ⟨hnro, hueq, pos, hp, hpeq, hnt⟩⟩⟩
          · rw [hφFct _ ⟨w, hw⟩, decide_eq_true_eq] at hct
            simp only [hw, ↓reduceDIte, hct, hueq, decide_true]
          · have hro := (hout_iff i r).mp ⟨hrw, hgo⟩
            rw [hφFin _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq] at hin
            have hM := hM_pos n
            have hdiv : pos / (n + 2) ^ compInnerDeg Gs = i.1 := by
              rw [hpeq, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hrM, add_zero]
            have hmod : pos % (n + 2) ^ compInnerDeg Gs = r := by
              rw [hpeq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
            simp only [hw, ↓reduceDIte, hin, hp, hdiv, hmod, hro, hu2, ↓reduceIte,
              decide_true]
          · have hro := (hout_iff i r).mp ⟨hrw, hgo⟩
            rw [hφFnot _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq] at hnt
            have hM := hM_pos n
            have hdiv : pos / (n + 2) ^ compInnerDeg Gs = i.1 := by
              rw [hpeq, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hrM, add_zero]
            have hmod : pos % (n + 2) ^ compInnerDeg Gs = r := by
              rw [hpeq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
            simp only [hw, ↓reduceDIte, hnt, hp, hdiv, hmod, hro, hu2, ↓reduceIte,
              decide_true]
          · have hnro' : ¬(r < ((Gs i).circ n).outWidth) := fun h ↦ by
              have hboth := (hout_iff i r).mpr h
              simp [hboth.1, hboth.2] at hnro
            rw [hφFnot _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq] at hnt
            have hM := hM_pos n
            have hdiv : pos / (n + 2) ^ compInnerDeg Gs = i.1 := by
              rw [hpeq, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hrM, add_zero]
            have hmod : pos % (n + 2) ^ compInnerDeg Gs = r := by
              rw [hpeq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
            have hi_eq : (⟨pos / (n + 2) ^ compInnerDeg Gs,
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)⟩ : Fin q) = i := by
              ext; exact hdiv
            simp only [hw, ↓reduceDIte, hnt, hp, hmod, hi_eq, hnro', hueq, ↓reduceIte, decide_true]
        · intro h
          by_cases hw : w < (F.circ ((n + 2) ^ compInnerDeg Gs)).width
          · simp only [hw, ↓reduceDIte] at h
            refine ⟨hw, ?_⟩
            rcases (F.circ ((n + 2) ^ compInnerDeg Gs)).hgate0 ⟨w, hw⟩ with
                ⟨pos, hp, hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
            · simp only [hp, ↓reduceDIte] at h
              let i : Fin q := ⟨pos / (n + 2) ^ compInnerDeg Gs,
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)⟩
              let r := pos % (n + 2) ^ compInnerDeg Gs
              have hrM : r < (n + 2) ^ compInnerDeg Gs := Nat.mod_lt pos (hM_pos n)
              have hpeq : pos = i.1 * (n + 2) ^ compInnerDeg Gs + r := by
                dsimp [i, r]; have := Nat.div_add_mod pos ((n + 2) ^ compInnerDeg Gs); linarith
              change (if r < ((Gs i).circ n).outWidth then
                decide (u = i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + 2 * r) else false) = true at h
              by_cases hro : r < ((Gs i).circ n).outWidth
              · simp only [hro, ↓reduceIte, decide_eq_true_eq] at h
                obtain ⟨hrw, hgo⟩ := (hout_iff i r).mpr hro
                right
                refine ⟨i, r, hrM, Or.inl ⟨hrw, hgo, Or.inl ⟨h, pos, hp, hpeq, ?_⟩⟩⟩
                rw [hφFin _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq]; exact hg
              · simp only [hro, ↓reduceIte, Bool.false_eq_true] at h
            · simp only [hp, ↓reduceDIte] at h
              let i : Fin q := ⟨pos / (n + 2) ^ compInnerDeg Gs,
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)⟩
              let r := pos % (n + 2) ^ compInnerDeg Gs
              have hrM : r < (n + 2) ^ compInnerDeg Gs := Nat.mod_lt pos (hM_pos n)
              have hpeq : pos = i.1 * (n + 2) ^ compInnerDeg Gs + r := by
                dsimp [i, r]; have := Nat.div_add_mod pos ((n + 2) ^ compInnerDeg Gs); linarith
              change (if r < ((Gs i).circ n).outWidth then
                decide (u = i.1 * (n + 2) ^ (compInnerDeg Gs + 2) + 2 * r + 1)
                else decide (u = q * (n + 2) ^ (compInnerDeg Gs + 2) + 1)) = true at h
              by_cases hro : r < ((Gs i).circ n).outWidth
              · simp only [hro, ↓reduceIte, decide_eq_true_eq] at h
                obtain ⟨hrw, hgo⟩ := (hout_iff i r).mpr hro
                right
                refine ⟨i, r, hrM, Or.inl ⟨hrw, hgo, Or.inr ⟨h, pos, hp, hpeq, ?_⟩⟩⟩
                rw [hφFnot _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq]; exact hg
              · simp only [hro, ↓reduceIte, decide_eq_true_eq] at h
                have hfalse : (decide (r < (n + 2) ^ (Gs i).deg) &&
                    (φGout i).eval n (fun _ ↦ r)) = false := by
                  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff]
                  by_contra hc; push Not at hc
                  exact hro ((hout_iff i r).mp ⟨hc.1, hc.2⟩)
                right
                refine ⟨i, r, hrM, Or.inr ⟨hfalse, h, pos, hp, hpeq, ?_⟩⟩
                rw [hφFnot _ ⟨w, hw⟩ ⟨pos, hp⟩, decide_eq_true_eq]; exact hg
            · cases val
              · cases h
              · simp only [decide_eq_true_eq] at h
                left; refine ⟨?_, h⟩
                rw [hφFct _ ⟨w, hw⟩, decide_eq_true_eq]; exact hg
          · simp only [hw, ↓reduceDIte, Bool.false_eq_true] at h
      · -- Upper layers `e > compInnerDepth Gs`
        have heF : e.1 - (compInnerDepth Gs + 1) < F.depth := by
          have := e.2; dsimp only [compFam] at this; omega
        obtain ⟨φFe, hφFe⟩ := hF.edgeFormula ⟨e.1 - (compInnerDepth Gs + 1), heF⟩
        refine ⟨.and (.lt (.var 0) WFt)
          (.and (.lt (.var 1) WFt) (ArithFormula.substNParam Mt φFe)), fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_substNParam,
          Bool.and_eq_true, decide_eq_true_eq]
        simp only [ArithTerm.eval, hWFt, Mt, eval_powAdd2Term,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ ↔ compEdge F Gs n e.1 u w = true
        dsimp only [compEdge]
        simp only [he1, ↓reduceDIte]
        simp only [he2, ↓reduceIte, heF, ↓reduceDIte]
        constructor
        · rintro ⟨hu, hw, hed⟩
          rw [hφFe _ ⟨u, hu⟩ ⟨w, hw⟩] at hed
          simp only [hu, hw, ↓reduceDIte, hed]
        · intro h
          split_ifs at h with hu hw
          refine ⟨hu, hw, ?_⟩
          rw [hφFe _ ⟨u, hu⟩ ⟨w, hw⟩]; exact h

/-- Closure of `InFOUniformFAC0` under composition. -/
theorem inFOUniformFAC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFAC0 f) (hgs : ∀ i, InFOUniformFAC0 (gs i)) :
    InFOUniformFAC0 (fun v ↦ f (fun i ↦ gs i v)) := by
  obtain ⟨F, hFAC, hFU, hFC⟩ := hf
  choose Gs hGAC hGU hGC using hgs
  exact ⟨compFam F Gs, compFam_isPureAC F Gs hFAC hGAC,
    compFam_isFOUniform F Gs hFU hGU, compFam_computes F Gs hFC hGC⟩

/-- Closure of `InFOUniformFTC0` under composition. -/
theorem inFOUniformFTC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFTC0 f) (hgs : ∀ i, InFOUniformFTC0 (gs i)) :
    InFOUniformFTC0 (fun v ↦ f (fun i ↦ gs i v)) := by
  obtain ⟨F, hFU, hFC⟩ := hf
  choose Gs hGU hGC using hgs
  exact ⟨compFam F Gs, compFam_isFOUniform F Gs hFU hGU, compFam_computes F Gs hFC hGC⟩

/-- Closure of `InNonUniformFAC0` under composition. -/
theorem inNonUniformFAC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InNonUniformFAC0 f) (hgs : ∀ i, InNonUniformFAC0 (gs i)) :
    InNonUniformFAC0 (fun v ↦ f (fun i ↦ gs i v)) := by
  obtain ⟨F, hFAC, hFC⟩ := hf
  choose Gs hGAC hGC using hgs
  exact ⟨compFam F Gs, compFam_isPureAC F Gs hFAC hGAC, compFam_computes F Gs hFC hGC⟩

/-- Closure of `InNonUniformFTC0` under composition. -/
theorem inNonUniformFTC0_comp {p q : ℕ} {f : (Fin q → ℕ) → ℕ} {gs : Fin q → (Fin p → ℕ) → ℕ}
    (hf : InNonUniformFTC0 f) (hgs : ∀ i, InNonUniformFTC0 (gs i)) :
    InNonUniformFTC0 (fun v ↦ f (fun i ↦ gs i v)) := by
  obtain ⟨F, hFC⟩ := hf
  choose Gs hGC using hgs
  exact ⟨compFam F Gs, compFam_computes F Gs hFC hGC⟩

end Papers.lipics_mfcs_2024_10
