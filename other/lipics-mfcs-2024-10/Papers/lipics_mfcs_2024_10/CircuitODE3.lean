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

public import «Papers».lipics_mfcs_2024_10.CircuitComp

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-Shift (`ℓ-ODE₃`) Closure for Uniform & Non-Uniform `FAC⁰` / `FTC⁰` (Propositions 17 & 21)

Constructs `lengthODE3Fam G` computing `(x, y) ↦ g y / 2 ^ binLen x` while preserving `IsPureAC`
and `IsFOUniform`, establishing Propositions 17 and 21 as well as non-uniform `ℓ-ODE₃` closure.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-- Padded depth `max G.depth 1` for `lengthODE3Fam G`. -/
@[expose] def ode3Depth {p : ℕ} (G : LayeredCircuitFam p) : ℕ := max G.depth 1

/-- Depth-padded copy of `G` used inside `lengthODE3Fam G`. -/
@[expose] def ode3GP {p : ℕ} (G : LayeredCircuitFam p) : LayeredCircuitFam p :=
  G.padDepth (ode3Depth G) (le_max_left _ _)

/-- Plain-`ℕ` layer-0 gate assignment for `lengthODE3Fam G`. -/
@[expose] def ode3Gate0 {p : ℕ} (G : LayeredCircuitFam p) (n w : ℕ) : LayeredGateKind :=
  let GP := ode3GP G
  let W := (n + 2) ^ G.deg
  if hw : w < W then
    match (GP.circ n).gate0 ⟨w, (GP.hwidth n).symm ▸ hw⟩ with
    | .input pos => .input (n + pos)
    | .not pos => .not (n + pos)
    | g => g
  else if w < W + n then .input (w - W)
  else if w < W + 2 * n then .not (w - (W + n))
  else .const false

/-- Plain-`ℕ` internal layer gate assignment for `lengthODE3Fam G`. -/
@[expose] def ode3GateLayer {p : ℕ} (G : LayeredCircuitFam p) (n e w : ℕ) : LayeredGateKind :=
  let D := ode3Depth G
  let GP := ode3GP G
  let W := (n + 2) ^ G.deg
  if he : e < D then
    if hw : w < W then
      (GP.circ n).gateLayer ⟨e, he⟩ ⟨w, (GP.hwidth n).symm ▸ hw⟩
    else if e = 0 ∧ W ≤ w ∧ w ≤ W + n then .and
    else .or
  else if e = D then .and
  else .or

/-- Plain-`ℕ` edge predicate for `lengthODE3Fam G`. -/
@[expose] def ode3Edge {p : ℕ} (G : LayeredCircuitFam p) (n e u w : ℕ) : Bool :=
  let D := ode3Depth G
  let GP := ode3GP G
  let W := (n + 2) ^ G.deg
  if he : e < D then
    if hw : w < W then
      if hu : u < W then
        (GP.circ n).edge ⟨e, he⟩ ⟨u, (GP.hwidth n).symm ▸ hu⟩ ⟨w, (GP.hwidth n).symm ▸ hw⟩
      else false
    else if e = 0 ∧ W ≤ w ∧ w ≤ W + n then
      let L := w - W
      decide ((L = 0 ∧ W + n ≤ u ∧ u < W + 2 * n) ∨
        (1 ≤ L ∧ (u = W + (L - 1) ∨ (W + n + L ≤ u ∧ u < W + 2 * n))))
    else if 1 ≤ e ∧ W ≤ w ∧ w ≤ W + n then
      decide (u = w)
    else false
  else if e = D then
    if w < (n + 1) * W then
      let L := w / W
      let t := w % W
      if t + L < (GP.circ n).outWidth then
        decide (u = W + L ∨ u = t + L)
      else
        decide (u = W + 2 * n + 1)
    else false
  else
    decide (w < (GP.circ n).outWidth ∧ ∃ L ≤ n, u = L * W + w)

/-- Right-shift circuit family `lengthODE3Fam G` computing `(x, y) ↦ g y / 2 ^ binLen x`:
- Layers `0 .. D` (`D = max G.depth 1`):
  - wires `0 .. W - 1` run `G` (padded to depth `D`) on `y` (input positions shifted by `+ n`),
  - wires `W .. W + n - 1` (at layer 0) hold `x_0 .. x_{n-1}`, and `W + n .. W + 2 * n - 1` hold
    `¬x_0 .. ¬x_{n-1}`; at layer 1 (`.and`), wires `W + L` (`0 ≤ L ≤ n`) compute `isLen_x(L)` and
    pass through layers `2 .. D`,
  - wire `W + 2 * n + 1` holds constant `false` at all layers `0 .. D` (disjoint from `W + L`
    even when `n = 0`).
- Layer `D + 1` (`.and`): wire `L * W + t` (`L ≤ n`, `t < W`) computes
  `isLen_x(L) ∧ (t + L < outWidth_G ∧ bit_{t + L}(g y))`.
- Layer `D + 2` (`.or`): output wire `t < outWidth_G` computes `⋁_{L ≤ n} (L * W + t)`. -/
@[expose] def lengthODE3Fam {p : ℕ} (G : LayeredCircuitFam p) : LayeredCircuitFam (p + 1) :=
  let D := ode3Depth G
  let GP := ode3GP G
  { depth := D + 2
    deg := G.deg + 2
    circ n :=
      let C := GP.circ n
      let W := (n + 2) ^ G.deg
      have hW_eq : C.width = W := GP.hwidth n
      have hBound : (n + 1) * W + 2 * n + 2 ≤ (n + 2) ^ (G.deg + 2) := ode3_width_le n G.deg
      have hW_le : W ≤ (n + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos n)
      { depth := D + 2
        width := (n + 2) ^ (G.deg + 2)
        outWidth := C.outWidth
        hout_le := by have := C.hout_le; omega
        gate0 w := ode3Gate0 G n w.1
        hgate0 w := by
          dsimp only [ode3Gate0]
          split_ifs with hw h1 h2
          · rcases C.hgate0 ⟨w.1, hW_eq.symm ▸ hw⟩ with ⟨pos, hp, h | h⟩ | ⟨v, hv⟩
            · rw [h]; exact Or.inl ⟨n + pos, by nlinarith, Or.inl rfl⟩
            · rw [h]; exact Or.inl ⟨n + pos, by nlinarith, Or.inr rfl⟩
            · rw [hv]; exact Or.inr ⟨v, rfl⟩
          · have hpn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
            exact Or.inl ⟨w.1 - W, by omega, Or.inl rfl⟩
          · have hpn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
            exact Or.inl ⟨w.1 - (W + n), by omega, Or.inr rfl⟩
          · exact Or.inr ⟨false, rfl⟩
        gateLayer e w := ode3GateLayer G n e.1 w.1
        hgateLayer e w := by
          dsimp only [ode3GateLayer]
          split_ifs with he hw hl1 heD
          · exact C.hgateLayer _ _
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        edge e u w := ode3Edge G n e.1 u.1 w.1 }
    hdepth _ := rfl
    hwidth _ := rfl }

theorem lengthODE3Fam_isPureAC {p : ℕ} (G : LayeredCircuitFam p) (hG : G.IsPureAC) :
    (lengthODE3Fam G).IsPureAC := by
  intro n e w
  change ode3GateLayer G n e.1 w.1 ≠ .maj
  dsimp only [ode3GateLayer]
  split_ifs with he hw hl1 heD
  · exact (G.padDepth_isPureAC _ _ hG) n ⟨e.1, he⟩ _
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem lengthODE3Fam_computes {p : ℕ} (G : LayeredCircuitFam p) {g : (Fin p → ℕ) → ℕ}
    (hG : G.Computes g) : (lengthODE3Fam G).Computes (lengthODE3 g) := by
  intro n v hv
  set D := ode3Depth G
  set GP := ode3GP G
  set W := (n + 2) ^ G.deg
  have hW_eq : (GP.circ n).width = W := GP.hwidth n
  have hW_pos : 0 < W := Nat.pos_of_ne_zero (by positivity)
  have hBound : (n + 1) * W + 2 * n + 2 ≤ ((lengthODE3Fam G).circ n).width := by
    dsimp only [lengthODE3Fam]; exact ode3_width_le n G.deg
  have hW_le : W ≤ (n + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos n)
  have hLW_lt_nW : ∀ L ≤ n, ∀ t < W, L * W + t < (n + 1) * W := by
    intro L hL t ht
    have h1 : L * W ≤ n * W := Nat.mul_le_mul_right W hL
    have h2 : n * W + W = (n + 1) * W := by ring
    omega
  have hLW_lt : ∀ L ≤ n, ∀ t < W, L * W + t < ((lengthODE3Fam G).circ n).width :=
    fun L hL t ht ↦ lt_of_lt_of_le (hLW_lt_nW L hL t ht) (by omega)
  set x := v 0
  set y : Fin p → ℕ := Fin.tail v
  have hv_y : ∀ i : Fin p, binLen (y i) ≤ n := fun i ↦ hv i.succ
  have hG_block : ∀ ℓ ≤ D, ∀ a : Fin (GP.circ n).width,
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) ℓ ⟨a.1, by omega⟩ =
        (GP.circ n).evalLayer (encodeArgs n y) ℓ a := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      intro a
      have haW : a.1 < W := by rw [← hW_eq]; exact a.2
      dsimp only [LayeredCircuit.evalLayer]
      change (match ode3Gate0 G n a.1 with
        | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
        | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
        | .const b => b
        | _ => false) = _
      dsimp only [ode3Gate0, W]
      have haW' : a.1 < (n + 2) ^ G.deg := haW
      simp only [haW', ↓reduceDIte]
      have ha_eq : ∀ h : a.1 < ((ode3GP G).circ n).width,
          (⟨a.1, h⟩ : Fin ((ode3GP G).circ n).width) = a := fun _ ↦ rfl
      rw [ha_eq]
      rcases (GP.circ n).hgate0 a with ⟨pos, hp, h | h⟩ | ⟨val, h⟩
      · rw [h]; dsimp only
        have hp' : n + pos < (p + 1) * n := by nlinarith
        simp only [hp, hp', ↓reduceDIte]
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp; omega
        let i : Fin p := ⟨pos / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)⟩
        let r : Fin n := ⟨pos % n, Nat.mod_lt pos hn⟩
        have hpos_eq : i.1 * n + r.1 = pos := by
          dsimp [i, r]; rw [mul_comm]; exact Nat.div_add_mod pos n
        have he1 := encodeArgs_apply v i.succ r
        have he2 := encodeArgs_apply y i r
        have hidx1 : (⟨n + pos, hp'⟩ : Fin ((p + 1) * n)) =
            ⟨i.succ.1 * n + r.1, by nlinarith [i.succ.isLt, r.isLt]⟩ := by
          ext; dsimp [Fin.val_succ]; nlinarith
        have hidx2 : (⟨pos, hp⟩ : Fin (p * n)) =
            ⟨i.1 * n + r.1, by nlinarith [i.isLt, r.isLt]⟩ := by ext; exact hpos_eq.symm
        rw [hidx1, hidx2, he1, he2]; rfl
      · rw [h]; dsimp only
        have hp' : n + pos < (p + 1) * n := by nlinarith
        simp only [hp, hp', ↓reduceDIte]
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp; omega
        let i : Fin p := ⟨pos / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)⟩
        let r : Fin n := ⟨pos % n, Nat.mod_lt pos hn⟩
        have hpos_eq : i.1 * n + r.1 = pos := by
          dsimp [i, r]; rw [mul_comm]; exact Nat.div_add_mod pos n
        have he1 := encodeArgs_apply v i.succ r
        have he2 := encodeArgs_apply y i r
        have hidx1 : (⟨n + pos, hp'⟩ : Fin ((p + 1) * n)) =
            ⟨i.succ.1 * n + r.1, by nlinarith [i.succ.isLt, r.isLt]⟩ := by
          ext; dsimp [Fin.val_succ]; nlinarith
        have hidx2 : (⟨pos, hp⟩ : Fin (p * n)) =
            ⟨i.1 * n + r.1, by nlinarith [i.isLt, r.isLt]⟩ := by ext; exact hpos_eq.symm
        rw [hidx1, hidx2, he1, he2]; rfl
      · rw [h]
    | succ ℓ ih =>
      intro a
      have hℓ_lt : ℓ < D := hℓ
      have hℓ_C : ℓ < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
      have hℓ_G : ℓ < (GP.circ n).depth := hℓ_lt
      have ih' := ih (Nat.le_of_lt hℓ_lt)
      have haW : a.1 < W := by rw [← hW_eq]; exact a.2
      have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨ℓ, hℓ_C⟩ ⟨a.1, by omega⟩ =
          (GP.circ n).gateLayer ⟨ℓ, hℓ_G⟩ a := by
        change ode3GateLayer G n ℓ a.1 = _
        dsimp only [ode3GateLayer, D, GP, W] at *
        simp only [hℓ_lt, haW, ↓reduceDIte]; rfl
      have hed : ∀ u : Fin ((lengthODE3Fam G).circ n).width,
          ((lengthODE3Fam G).circ n).edge ⟨ℓ, hℓ_C⟩ u ⟨a.1, by omega⟩ =
            if hu : u.1 < W then (GP.circ n).edge ⟨ℓ, hℓ_G⟩ ⟨u.1, (GP.hwidth n).symm ▸ hu⟩ a
            else false := by
        intro u
        change ode3Edge G n ℓ u.1 a.1 = _
        dsimp only [ode3Edge, D, GP, W] at *
        have haW' : a.1 < (n + 2) ^ G.deg := haW
        by_cases hu : u.1 < (n + 2) ^ G.deg <;> simp [hℓ_lt, haW', hu]
      conv_lhs => rw [LayeredCircuit.evalLayer]
      conv_rhs => rw [LayeredCircuit.evalLayer]
      simp only [hℓ_C, hℓ_G, ↓reduceDIte, hgl, hed]
      let emb : Fin (GP.circ n).width → Fin ((lengthODE3Fam G).circ n).width :=
        fun u ↦ ⟨u.1, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro u₁ u₂ h
        exact Fin.ext (congrArg (fun x : Fin ((lengthODE3Fam G).circ n).width ↦ x.1) h)
      rcases (GP.circ n).hgateLayer ⟨ℓ, hℓ_G⟩ a with hg | hg | hg <;> rw [hg]
      · simp only [decide_eq_decide]
        constructor
        · intro hall u hu
          have huW : u.1 < W := by rw [← hW_eq]; exact u.2
          have h1 := hall (emb u) (by simp only [emb, huW, ↓reduceDIte]; exact hu)
          rw [ih' u] at h1; exact h1
        · intro hall u hu
          by_cases huW : u.1 < W
          · simp only [huW, ↓reduceDIte] at hu
            have hueq : u = emb ⟨u.1, (GP.hwidth n).symm ▸ huW⟩ := by ext; rfl
            rw [hueq, ih' ⟨u.1, (GP.hwidth n).symm ▸ huW⟩]; exact hall _ hu
          · simp [huW] at hu
      · simp only [decide_eq_decide]
        constructor
        · rintro ⟨u, hu, hev⟩
          by_cases huW : u.1 < W
          · simp only [huW, ↓reduceDIte] at hu
            have hueq : u = emb ⟨u.1, (GP.hwidth n).symm ▸ huW⟩ := by ext; rfl
            rw [hueq, ih' ⟨u.1, (GP.hwidth n).symm ▸ huW⟩] at hev
            exact ⟨⟨u.1, (GP.hwidth n).symm ▸ huW⟩, hu, hev⟩
          · simp [huW] at hu
        · rintro ⟨u, hu, hev⟩
          have huW : u.1 < W := by rw [← hW_eq]; exact u.2
          refine ⟨emb u, by simp only [emb, huW, ↓reduceDIte]; exact hu, ?_⟩
          rw [ih' u]; exact hev
      · dsimp only
        let S := Finset.univ.filter fun u : Fin (GP.circ n).width ↦
          (GP.circ n).edge ⟨ℓ, hℓ_G⟩ u a = true
        let S1 := S.filter fun u ↦ (GP.circ n).evalLayer (encodeArgs n y) ℓ u = true
        let Q := Finset.univ.filter fun u : Fin ((lengthODE3Fam G).circ n).width ↦
          (if hu : u.1 < W then
            (GP.circ n).edge ⟨ℓ, hℓ_G⟩ ⟨u.1, (GP.hwidth n).symm ▸ hu⟩ a else false) = true
        let Q1 := Q.filter fun u ↦
          ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) ℓ u = true
        have hQ_eq : Q = S.image emb := by
          ext u; simp only [Q, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hu
            by_cases huW : u.1 < W
            · simp only [huW, ↓reduceDIte] at hu
              exact ⟨⟨u.1, (GP.hwidth n).symm ▸ huW⟩, hu, by ext; rfl⟩
            · simp [huW] at hu
          · rintro ⟨u', hu', rfl⟩
            have huW : u'.1 < W := by rw [← hW_eq]; exact u'.2
            simp only [emb, huW, ↓reduceDIte]; exact hu'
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
  have hl0_in : ∀ r (hr : r < n),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) 0 ⟨W + r, by omega⟩ =
        decide (bitOf x r = 1) := by
    intro r hr
    dsimp only [LayeredCircuit.evalLayer]
    change (match ode3Gate0 G n (W + r) with
      | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
      | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
      | .const b => b
      | _ => false) = _
    dsimp only [ode3Gate0, W]
    have h1 : ¬((n + 2) ^ G.deg + r < (n + 2) ^ G.deg) := by omega
    have h2 : (n + 2) ^ G.deg + r < (n + 2) ^ G.deg + n := by omega
    have hp : r < (p + 1) * n := by
      have : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega
    simp only [h1, h2, Nat.add_sub_cancel_left, hp, ↓reduceDIte, ↓reduceIte]
    convert encodeArgs_apply v 0 ⟨r, hr⟩ using 2
    ext; simp
  have hl0_not : ∀ r (hr : r < n),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) 0 ⟨W + n + r, by omega⟩ =
        decide (bitOf x r = 0) := by
    intro r hr
    dsimp only [LayeredCircuit.evalLayer]
    change (match ode3Gate0 G n (W + n + r) with
      | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
      | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
      | .const b => b
      | _ => false) = _
    dsimp only [ode3Gate0, W]
    have h1 : ¬((n + 2) ^ G.deg + n + r < (n + 2) ^ G.deg) := by omega
    have h2 : ¬((n + 2) ^ G.deg + n + r < (n + 2) ^ G.deg + n) := by omega
    have h3 : (n + 2) ^ G.deg + n + r < (n + 2) ^ G.deg + 2 * n := by omega
    have hsub : (n + 2) ^ G.deg + n + r - ((n + 2) ^ G.deg + n) = r := by omega
    have hp : r < (p + 1) * n := by
      have : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega
    simp only [h1, h2, h3, hsub, hp, ↓reduceDIte, ↓reduceIte]
    have he : encodeArgs n v ⟨r, hp⟩ = decide (bitOf x r = 1) := by
      convert encodeArgs_apply v 0 ⟨r, hr⟩ using 2
      ext; simp
    rw [he, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    have hb := bitOf_le_one x r; omega
  have hFalse : ∀ ℓ ≤ D,
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) ℓ ⟨W + 2 * n + 1, by omega⟩ =
        false := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      dsimp only [LayeredCircuit.evalLayer]
      change (match ode3Gate0 G n (W + 2 * n + 1) with
        | .input pos => if h : pos < (p + 1) * n then encodeArgs n v ⟨pos, h⟩ else false
        | .not pos => if h : pos < (p + 1) * n then !encodeArgs n v ⟨pos, h⟩ else false
        | .const b => b
        | _ => false) = _
      dsimp only [ode3Gate0, W]
      have h1 : ¬((n + 2) ^ G.deg + 2 * n + 1 < (n + 2) ^ G.deg) := by omega
      have h2 : ¬((n + 2) ^ G.deg + 2 * n + 1 < (n + 2) ^ G.deg + n) := by omega
      have h3 : ¬((n + 2) ^ G.deg + 2 * n + 1 < (n + 2) ^ G.deg + 2 * n) := by omega
      simp [h1, h2, h3]
    | succ ℓ _ =>
      have hℓ_lt : ℓ < D := hℓ
      have hℓ_C : ℓ < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
      conv_lhs => rw [LayeredCircuit.evalLayer]
      have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨ℓ, hℓ_C⟩
          ⟨W + 2 * n + 1, by omega⟩ = .or := by
        change ode3GateLayer G n ℓ (W + 2 * n + 1) = .or
        dsimp only [ode3GateLayer, D, W] at *
        have h1 : ¬((n + 2) ^ G.deg + 2 * n + 1 < (n + 2) ^ G.deg) := by omega
        have hle : ¬((n + 2) ^ G.deg + 2 * n + 1 ≤ (n + 2) ^ G.deg + n) := by omega
        simp [hℓ_lt, h1, hle]
      have hed : ∀ u, ((lengthODE3Fam G).circ n).edge ⟨ℓ, hℓ_C⟩ u ⟨W + 2 * n + 1, by omega⟩ =
          false := fun u ↦ by
        change ode3Edge G n ℓ u.1 (W + 2 * n + 1) = false
        dsimp only [ode3Edge, D, W] at *
        have h1 : ¬((n + 2) ^ G.deg + 2 * n + 1 < (n + 2) ^ G.deg) := by omega
        have hle : ¬((n + 2) ^ G.deg + 2 * n + 1 ≤ (n + 2) ^ G.deg + n) := by omega
        simp [hℓ_lt, h1, hle]
      simp [hℓ_C, hgl, hed]
  have hisLen1 : ∀ L (hL : L ≤ n),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) 1 ⟨W + L, by omega⟩ =
        decide (binLen x = L) := by
    intro L hL
    have h0D : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have h0C : 0 < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
    have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨0, h0C⟩ ⟨W + L, by omega⟩ = .and := by
      change ode3GateLayer G n 0 (W + L) = .and
      dsimp only [ode3GateLayer, D, W] at *
      have hnotW : ¬((n + 2) ^ G.deg + L < (n + 2) ^ G.deg) := by omega
      simp [h0D, hnotW, hL]
    have hed : ∀ u : Fin ((lengthODE3Fam G).circ n).width,
        ((lengthODE3Fam G).circ n).edge ⟨0, h0C⟩ u ⟨W + L, by omega⟩ =
          decide ((L = 0 ∧ W + n ≤ u.1 ∧ u.1 < W + 2 * n) ∨
            (1 ≤ L ∧ (u.1 = W + (L - 1) ∨ (W + n + L ≤ u.1 ∧ u.1 < W + 2 * n)))) := by
      intro u
      change ode3Edge G n 0 u.1 (W + L) = _
      dsimp only [ode3Edge, D, W] at *
      have hnotW : ¬((n + 2) ^ G.deg + L < (n + 2) ^ G.deg) := by omega
      simp [h0D, hnotW, hL]
    conv_lhs => rw [LayeredCircuit.evalLayer]
    simp only [h0C, ↓reduceDIte, hgl, hed, decide_eq_true_eq, decide_eq_decide]
    by_cases hL0 : L = 0
    · subst hL0
      constructor
      · intro hall
        apply Nat.eq_zero_of_le_zero
        apply binLen_lt_add_one_of_bitOf_zero
        intro r _
        by_cases hrn : r < n
        · have h1 := hall ⟨W + n + r, by omega⟩ (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)
          rw [hl0_not r hrn, decide_eq_true_eq] at h1; exact h1
        · exact bitOf_eq_zero_of_ge (by have : binLen x ≤ n := hv 0; omega)
      · intro hbl u hu
        rcases hu with ⟨_, hlo, hhi⟩ | ⟨hge, _⟩
        · have hr : u.1 - (W + n) < n := by omega
          have hueq : u = ⟨W + n + (u.1 - (W + n)), by omega⟩ := by ext; dsimp; omega
          rw [hueq, hl0_not _ hr, decide_eq_true_eq]
          exact bitOf_eq_zero_of_ge (by omega)
        · omega
    · have hL1 : 1 ≤ L := by omega
      constructor
      · intro hall
        have htop_b : bitOf x (L - 1) = 1 := by
          have h1 := hall ⟨W + (L - 1), by omega⟩ (Or.inr ⟨hL1, Or.inl rfl⟩)
          rw [hl0_in (L - 1) (by omega), decide_eq_true_eq] at h1; exact h1
        have hge : L ≤ binLen x := by
          by_contra hlt
          have := bitOf_eq_zero_of_ge (x := x) (by omega : binLen x ≤ L - 1)
          omega
        have hle : binLen x ≤ L := by
          apply binLen_lt_add_one_of_bitOf_zero
          intro r hr
          by_cases hrn : r < n
          · have h1 := hall ⟨W + n + r, by omega⟩
              (Or.inr ⟨hL1, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩)
            rw [hl0_not r hrn, decide_eq_true_eq] at h1; exact h1
          · exact bitOf_eq_zero_of_ge (by have : binLen x ≤ n := hv 0; omega)
        omega
      · intro hbl u hu
        rcases hu with ⟨h0, _⟩ | ⟨_, hpred | ⟨hlo, hhi⟩⟩
        · omega
        · have hueq : u = ⟨W + (L - 1), by omega⟩ := by ext; exact hpred
          rw [hueq, hl0_in (L - 1) (by omega), decide_eq_true_eq, ← hbl]
          exact bitOf_top_eq_one (binLen_pos_iff.mp (by omega))
        · have hr : u.1 - (W + n) < n := by omega
          have hueq : u = ⟨W + n + (u.1 - (W + n)), by omega⟩ := by ext; dsimp; omega
          rw [hueq, hl0_not _ hr, decide_eq_true_eq]
          exact bitOf_eq_zero_of_ge (by omega)
  have hisLen : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → ∀ L (hL : L ≤ n),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) ℓ ⟨W + L, by omega⟩ =
        decide (binLen x = L) := by
    intro ℓ h1 hD
    induction ℓ with
    | zero => omega
    | succ ℓ ih =>
      intro L hL
      by_cases h0 : ℓ = 0
      · subst h0; exact hisLen1 L hL
      · have hℓ1 : 1 ≤ ℓ := by omega
        have hℓ_lt : ℓ < D := hD
        have hℓ_C : ℓ < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
        have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨ℓ, hℓ_C⟩ ⟨W + L, by omega⟩ = .or := by
          change ode3GateLayer G n ℓ (W + L) = .or
          dsimp only [ode3GateLayer, D, W] at *
          have hnotW : ¬((n + 2) ^ G.deg + L < (n + 2) ^ G.deg) := by omega
          simp [hℓ_lt, hnotW, h0]
        have hed : ∀ u : Fin ((lengthODE3Fam G).circ n).width,
            ((lengthODE3Fam G).circ n).edge ⟨ℓ, hℓ_C⟩ u ⟨W + L, by omega⟩ =
              decide (u.1 = W + L) := by
          intro u
          change ode3Edge G n ℓ u.1 (W + L) = _
          dsimp only [ode3Edge, D, W] at *
          have hnotW : ¬((n + 2) ^ G.deg + L < (n + 2) ^ G.deg) := by omega
          simp [hℓ_lt, hnotW, h0, hℓ1, hL]
        conv_lhs => rw [LayeredCircuit.evalLayer]
        simp only [hℓ_C, ↓reduceDIte, hgl, hed, decide_eq_true_eq]
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨u, hueq, hev⟩
          have : u = ⟨W + L, by omega⟩ := by ext; exact hueq
          rw [this, ih hℓ1 (Nat.le_of_lt hD) L hL, decide_eq_true_eq] at hev; exact hev
        · intro hbl
          refine ⟨⟨W + L, by omega⟩, rfl, ?_⟩
          rw [ih hℓ1 (Nat.le_of_lt hD) L hL, decide_eq_true_eq]; exact hbl
  -- Evaluate layer `D + 1` and layer `D + 2`
  have hGP_comp : (GP.circ n).evalNat (encodeArgs n y) = g y :=
    G.padDepth_computes D (le_max_left _ _) hG n y hv_y
  have hG_bit : ∀ r (hr : r < (GP.circ n).outWidth),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) D
          ⟨r, by have := (GP.circ n).hout_le; omega⟩ =
        decide (bitOf (g y) r = 1) := by
    intro r hr
    rw [hG_block D le_rfl ⟨r, lt_of_lt_of_le hr (GP.circ n).hout_le⟩]
    have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (GP.circ n) (encodeArgs n y) r
    rw [hGP_comp] at hbit
    dsimp only [LayeredCircuit.evalOutBit] at hbit
    simp only [hr, ↓reduceDIte] at hbit
    change (GP.circ n).evalLayer (encodeArgs n y) D ⟨r, _⟩ = _
    have hdep : (GP.circ n).depth = D := rfl
    rw [hdep] at hbit
    cases hval : (GP.circ n).evalLayer (encodeArgs n y) D
        ⟨r, lt_of_lt_of_le hr (GP.circ n).hout_le⟩ <;> simp [hval] at hbit <;> simp [← hbit]
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  have hlD1 : ∀ L (hL : L ≤ n) t (ht : t < W),
      ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) (D + 1)
          ⟨L * W + t, hLW_lt L hL t ht⟩ =
        decide (binLen x = L ∧ t + L < (GP.circ n).outWidth ∧ bitOf (g y) (t + L) = 1) := by
    intro L hL t ht
    have hDC : D < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
    have hw_lt : L * W + t < (n + 1) * W := hLW_lt_nW L hL t ht
    have hdiv : (L * W + t) / W = L := by
      rw [mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt ht, add_zero]
    have hmod : (L * W + t) % W = t := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨D, hDC⟩
        ⟨L * W + t, hLW_lt L hL t ht⟩ = .and := by
      change ode3GateLayer G n D (L * W + t) = .and
      dsimp only [ode3GateLayer, D]; simp
    have hed : ∀ u : Fin ((lengthODE3Fam G).circ n).width,
        ((lengthODE3Fam G).circ n).edge ⟨D, hDC⟩ u ⟨L * W + t, hLW_lt L hL t ht⟩ =
          if t + L < (GP.circ n).outWidth then decide (u.1 = W + L ∨ u.1 = t + L)
          else decide (u.1 = W + 2 * n + 1) := by
      intro u
      change ode3Edge G n D u.1 (L * W + t) = _
      dsimp only [ode3Edge, D, GP, W] at *
      have hw_lt' : L * (n + 2) ^ G.deg + t < (n + 1) * (n + 2) ^ G.deg := hw_lt
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, hw_lt', hdiv, hmod]
    conv_lhs => rw [LayeredCircuit.evalLayer]
    simp only [hDC, ↓reduceDIte, hgl, hed]
    by_cases hto : t + L < (GP.circ n).outWidth
    · simp only [hto, ↓reduceIte, true_and, decide_eq_true_eq, decide_eq_decide]
      constructor
      · intro hall
        have h1 := hall ⟨W + L, by omega⟩ (Or.inl rfl)
        have h2 := hall ⟨t + L, by have := (GP.circ n).hout_le; omega⟩ (Or.inr rfl)
        rw [hisLen D hD_ge1 le_rfl L hL, decide_eq_true_eq] at h1
        rw [hG_bit (t + L) hto, decide_eq_true_eq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hbl, hb⟩ u (hu1 | hu2)
        · have : u = ⟨W + L, by omega⟩ := by ext; exact hu1
          rw [this, hisLen D hD_ge1 le_rfl L hL, decide_eq_true_eq]; exact hbl
        · have : u = ⟨t + L, by have := (GP.circ n).hout_le; omega⟩ := by ext; exact hu2
          rw [this, hG_bit (t + L) hto, decide_eq_true_eq]; exact hb
    · simp only [hto, ↓reduceIte, false_and, and_false, decide_false]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false]
      intro hall
      have h1 := hall ⟨W + 2 * n + 1, by omega⟩ rfl
      rw [hFalse D le_rfl] at h1; cases h1
  -- Conclude `evalNat = lengthODE3 g v`
  have hval_eq : lengthODE3 g v = g y / 2 ^ binLen x := by
    have hv_eq : v = Fin.cons x y := (Fin.cons_self_tail v).symm
    conv_lhs => rw [hv_eq]
    exact lengthODE3_eq_div g x y
  rw [hval_eq]
  have hbl_div : binLen (g y / 2 ^ binLen x) ≤ (GP.circ n).outWidth :=
    (binLen_mono (Nat.div_le_self _ _)).trans
      (hGP_comp ▸ binLen_evalNat_le (GP.circ n) (encodeArgs n y))
  rw [← sum_bitOf_mul_two_pow_of_le hbl_div]
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit]
  change ∑ t ∈ Finset.range (GP.circ n).outWidth, _ = _
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hto : t < (GP.circ n).outWidth := Finset.mem_range.mp ht
  have htW : t < W := by rw [← hW_eq]; exact lt_of_lt_of_le hto (GP.circ n).hout_le
  congr 1
  have hbit_div : bitOf (g y / 2 ^ binLen x) t = bitOf (g y) (t + binLen x) := by
    rw [bitOf_eq_div_mod, bitOf_eq_div_mod, Nat.div_div_eq_div_mul, pow_add, mul_comm]
  have hD1C : D + 1 < ((lengthODE3Fam G).circ n).depth := by dsimp only [lengthODE3Fam]; omega
  have hgl : ((lengthODE3Fam G).circ n).gateLayer ⟨D + 1, hD1C⟩ ⟨t, by omega⟩ = .or := by
    change ode3GateLayer G n (D + 1) t = .or
    dsimp only [ode3GateLayer, D]; simp
  have hed : ∀ u : Fin ((lengthODE3Fam G).circ n).width,
      ((lengthODE3Fam G).circ n).edge ⟨D + 1, hD1C⟩ u ⟨t, by omega⟩ =
        decide (t < (GP.circ n).outWidth ∧ ∃ L ≤ n, u.1 = L * W + t) := by
    intro u
    change ode3Edge G n (D + 1) u.1 t = _
    dsimp only [ode3Edge, D, GP, W]; simp
  have hlD2 : ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) (D + 2) ⟨t, by omega⟩ =
      decide (bitOf (g y / 2 ^ binLen x) t = 1) := by
    conv_lhs => rw [LayeredCircuit.evalLayer]
    simp only [hD1C, ↓reduceDIte, hgl, hed, hbit_div, decide_eq_true_eq, decide_eq_decide]
    constructor
    · rintro ⟨u, ⟨_, L, hL, hu⟩, hev⟩
      have : u = ⟨L * W + t, hLW_lt L hL t htW⟩ := by ext; exact hu
      rw [this, hlD1 L hL t htW, decide_eq_true_eq] at hev
      rw [hev.1]; exact hev.2.2
    · intro hb1
      have hlt_out : t + binLen x < (GP.circ n).outWidth := by
        by_contra hge
        have hblg : binLen (g y) ≤ (GP.circ n).outWidth :=
          hGP_comp ▸ binLen_evalNat_le (GP.circ n) (encodeArgs n y)
        have := bitOf_eq_zero_of_ge (x := g y) (by omega : binLen (g y) ≤ t + binLen x)
        omega
      have hblx : binLen x ≤ n := hv 0
      refine ⟨⟨binLen x * W + t, hLW_lt (binLen x) hblx t htW⟩, ⟨hto, binLen x, hblx, rfl⟩, ?_⟩
      rw [hlD1 (binLen x) hblx t htW, decide_eq_true_eq]
      exact ⟨rfl, hlt_out, hb1⟩
  have hto' : t < ((lengthODE3Fam G).circ n).outWidth := hto
  simp only [hto', ↓reduceDIte]
  rw [show ((lengthODE3Fam G).circ n).depth = D + 2 from rfl]
  change (if ((lengthODE3Fam G).circ n).evalLayer (encodeArgs n v) (D + 2) ⟨t, by omega⟩ = true
    then 1 else 0) = _
  rw [hlD2]
  have hb := bitOf_le_one (g y / 2 ^ binLen x) t
  interval_cases bitOf (g y / 2 ^ binLen x) t <;> simp

theorem lengthODE3Fam_isFOUniform {p : ℕ} (G : LayeredCircuitFam p) (hG : G.IsFOUniform) :
    (lengthODE3Fam G).IsFOUniform := by
  have hU : (ode3GP G).IsFOUniform := G.padDepth_isFOUniform (ode3Depth G) (le_max_left _ _) hG
  let Wt : ∀ {k}, ArithTerm k := powAdd2Term G.deg
  obtain ⟨φout, hφout⟩ := hU.outLt
  obtain ⟨φin, hφin⟩ := hU.gate0In
  obtain ⟨φnot, hφnot⟩ := hU.gate0Not
  obtain ⟨φct, hφct⟩ := hU.gate0ConstTrue
  refine
    { outLt := ⟨.and (.lt (.var 0) Wt) φout, fun n w ↦ ?_⟩
      gate0In := ⟨.or
        (.and (.lt (.var 0) Wt)
          (.ex (.mul (.const p) .nParam)
            (.and (.eq (.var 2) (.add .nParam (.var 0)))
              (φin.relabel (Fin.cases 1 (fun _ ↦ 0))))))
        (.and (.le Wt (.var 0))
          (.and (.lt (.var 0) (.add Wt .nParam))
            (.eq (.var 0) (.add Wt (.var 1))))), fun n w pos ↦ ?_⟩
      gate0Not := ⟨.or
        (.and (.lt (.var 0) Wt)
          (.ex (.mul (.const p) .nParam)
            (.and (.eq (.var 2) (.add .nParam (.var 0)))
              (φnot.relabel (Fin.cases 1 (fun _ ↦ 0))))))
        (.and (.le (.add Wt .nParam) (.var 0))
          (.and (.lt (.var 0) (.add Wt (.mul (.const 2) .nParam)))
            (.eq (.var 0) (.add (.add Wt .nParam) (.var 1))))), fun n w pos ↦ ?_⟩
      gate0ConstTrue := ⟨.and (.lt (.var 0) Wt) φct, fun n w ↦ ?_⟩
      gateLayerIsAnd := fun e ↦ ?_
      gateLayerIsOr := fun e ↦ ?_
      edgeFormula := fun e ↦ ?_ }
  · -- outLt
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval, Wt, eval_powAdd2Term,
      Bool.and_eq_true, decide_eq_true_eq]
    change _ ↔ w < ((ode3GP G).circ n).outWidth
    have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
    constructor
    · rintro ⟨hw, ho⟩
      rw [hφout n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ho; exact ho
    · intro ho
      have hw : w < (n + 2) ^ G.deg := hW ▸ lt_of_lt_of_le ho ((ode3GP G).circ n).hout_le
      refine ⟨hw, ?_⟩
      rw [hφout n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact ho
  · -- gate0In
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, _⟩
    have h2_3 : ∀ k : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) k ![w, pos] 2 = pos := fun _ ↦ rfl
    have hcomp : ∀ k : ℕ,
        (@Fin.cons 2 (fun _ ↦ ℕ) k ![w, pos] ∘ Fin.cases (1 : Fin 3) fun _ ↦ (0 : Fin 3)) =
          ![w, k] := by intro k; funext i; fin_cases i <;> rfl
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, Wt, eval_powAdd2Term, Fin.cons_zero, h2_3, hcomp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ ↔ ode3Gate0 G n w = .input pos
    have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
    constructor
    · rintro (⟨hw, k, hk, hpeq, hin⟩ | ⟨hlo, hhi, hweq⟩)
      · rw [hφin n ⟨w, hW.symm ▸ hw⟩ ⟨k, hk⟩, decide_eq_true_eq] at hin
        dsimp only [ode3Gate0]; simp only [hw, ↓reduceDIte, hin, hpeq]
      · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
        dsimp only [ode3Gate0]; simp only [hnot, hhi, ↓reduceDIte, ↓reduceIte]
        congr 1; omega
    · intro h
      dsimp only [ode3Gate0] at h
      by_cases hw : w < (n + 2) ^ G.deg
      · simp only [hw, ↓reduceDIte] at h
        left; refine ⟨hw, ?_⟩
        rcases ((ode3GP G).circ n).hgate0 ⟨w, hW.symm ▸ hw⟩ with ⟨k, hk, hg | hg⟩ | ⟨val, hg⟩ <;>
          rw [hg] at h
        · injection h with hpeq
          refine ⟨k, hk, hpeq.symm, ?_⟩
          rw [hφin n ⟨w, hW.symm ▸ hw⟩ ⟨k, hk⟩, decide_eq_true_eq]; exact hg
        · cases h
        · cases h
      · simp only [hw, ↓reduceDIte] at h
        split_ifs at h with h1 h2
        · injection h with hpeq
          right; exact ⟨by omega, h1, by omega⟩
  · -- gate0Not
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, _⟩
    have h2_3 : ∀ k : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) k ![w, pos] 2 = pos := fun _ ↦ rfl
    have hcomp : ∀ k : ℕ,
        (@Fin.cons 2 (fun _ ↦ ℕ) k ![w, pos] ∘ Fin.cases (1 : Fin 3) fun _ ↦ (0 : Fin 3)) =
          ![w, k] := by intro k; funext i; fin_cases i <;> rfl
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, Wt, eval_powAdd2Term, Fin.cons_zero, h2_3, hcomp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ ↔ ode3Gate0 G n w = .not pos
    have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
    constructor
    · rintro (⟨hw, k, hk, hpeq, hnt⟩ | ⟨hlo, hhi, hweq⟩)
      · rw [hφnot n ⟨w, hW.symm ▸ hw⟩ ⟨k, hk⟩, decide_eq_true_eq] at hnt
        dsimp only [ode3Gate0]; simp only [hw, ↓reduceDIte, hnt, hpeq]
      · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : ¬(w < (n + 2) ^ G.deg + n) := by omega
        dsimp only [ode3Gate0]; simp only [h1, h2, hhi, ↓reduceDIte, ↓reduceIte]
        congr 1; omega
    · intro h
      dsimp only [ode3Gate0] at h
      by_cases hw : w < (n + 2) ^ G.deg
      · simp only [hw, ↓reduceDIte] at h
        left; refine ⟨hw, ?_⟩
        rcases ((ode3GP G).circ n).hgate0 ⟨w, hW.symm ▸ hw⟩ with ⟨k, hk, hg | hg⟩ | ⟨val, hg⟩ <;>
          rw [hg] at h
        · cases h
        · injection h with hpeq
          refine ⟨k, hk, hpeq.symm, ?_⟩
          rw [hφnot n ⟨w, hW.symm ▸ hw⟩ ⟨k, hk⟩, decide_eq_true_eq]; exact hg
        · cases h
      · simp only [hw, ↓reduceDIte] at h
        split_ifs at h with h1 h2
        · injection h with hpeq
          right; exact ⟨by omega, h2, by omega⟩
  · -- gate0ConstTrue
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval, Wt, eval_powAdd2Term,
      Bool.and_eq_true, decide_eq_true_eq]
    change _ ↔ ode3Gate0 G n w = .const true
    have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
    constructor
    · rintro ⟨hw, hct⟩
      rw [hφct n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at hct
      dsimp only [ode3Gate0]; simp only [hw, ↓reduceDIte, hct]
    · intro h
      dsimp only [ode3Gate0] at h
      by_cases hw : w < (n + 2) ^ G.deg
      · simp only [hw, ↓reduceDIte] at h
        refine ⟨hw, ?_⟩
        rcases ((ode3GP G).circ n).hgate0 ⟨w, hW.symm ▸ hw⟩ with ⟨k, _, hg | hg⟩ | ⟨val, hg⟩ <;>
          rw [hg] at h
        · cases h
        · cases h
        · injection h with hv; subst hv
          rw [hφct n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact hg
      · simp only [hw, ↓reduceDIte] at h
        split_ifs at h; cases h
  · -- gateLayerIsAnd
    by_cases he : e.1 < ode3Depth G
    · obtain ⟨φa, hφa⟩ := hU.gateLayerIsAnd ⟨e.1, he⟩
      by_cases h0 : e.1 = 0
      · refine ⟨.or (.and (.lt (.var 0) Wt) φa)
          (.and (.le Wt (.var 0)) (.le (.var 0) (.add Wt .nParam))), fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval,
          Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        change _ ↔ ode3GateLayer G n e.1 w = .and
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro (⟨hw, ha⟩ | ⟨hlo, hhi⟩)
          · rw [hφa n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ha
            dsimp only [ode3GateLayer]; simp only [he, hw, ↓reduceDIte, ha]
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3GateLayer]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, hlo, hhi, and_self, ↓reduceIte]
        · intro h
          dsimp only [ode3GateLayer] at h; simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            left; refine ⟨hw, ?_⟩
            rw [hφa n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact h
          · simp only [hw, ↓reduceDIte] at h
            split_ifs at h with h1
            right; exact ⟨h1.2.1, h1.2.2⟩
      · refine ⟨.and (.lt (.var 0) Wt) φa, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval, Wt,
          eval_powAdd2Term, Bool.and_eq_true, decide_eq_true_eq]
        change _ ↔ ode3GateLayer G n e.1 w = .and
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro ⟨hw, ha⟩
          rw [hφa n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ha
          dsimp only [ode3GateLayer]; simp only [he, hw, ↓reduceDIte, ha]
        · intro h
          dsimp only [ode3GateLayer] at h
          simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            refine ⟨hw, ?_⟩; rw [hφa n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact h
          · simp only [hw, ↓reduceDIte, h0, false_and, ↓reduceIte] at h; cases h
    · by_cases heD : e.1 = ode3Depth G
      · refine ⟨.verum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .verum = decide (ode3GateLayer G n e.1 w = .and)
        dsimp only [ode3GateLayer, ArithFormula.eval]
        simp only [he, ↓reduceDIte]; simp only [heD, ↓reduceIte, decide_true]; rfl
      · refine ⟨.falsum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .falsum = decide (ode3GateLayer G n e.1 w = .and)
        dsimp only [ode3GateLayer, ArithFormula.eval]
        simp only [he, ↓reduceDIte]; simp only [heD, ↓reduceIte]
        symm; simp only [decide_eq_false_iff_not]; intro h; cases h
  · -- gateLayerIsOr
    by_cases he : e.1 < ode3Depth G
    · obtain ⟨φo, hφo⟩ := hU.gateLayerIsOr ⟨e.1, he⟩
      by_cases h0 : e.1 = 0
      · refine ⟨.or (.and (.lt (.var 0) Wt) φo) (.lt (.add Wt .nParam) (.var 0)), fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval,
          Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        change _ ↔ ode3GateLayer G n e.1 w = .or
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro (⟨hw, ho⟩ | hgt)
          · rw [hφo n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ho
            dsimp only [ode3GateLayer]; simp only [he, hw, ↓reduceDIte, ho]
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(e.1 = 0 ∧ (n + 2) ^ G.deg ≤ w ∧ w ≤ (n + 2) ^ G.deg + n) := by omega
            dsimp only [ode3GateLayer]; simp [he, h1, h2]
        · intro h
          dsimp only [ode3GateLayer] at h; simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            left; refine ⟨hw, ?_⟩
            rw [hφo n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact h
          · simp only [hw, ↓reduceDIte] at h
            split_ifs at h with h1
            right; omega
      · refine ⟨.or (.and (.lt (.var 0) Wt) φo) (.le Wt (.var 0)), fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt, ArithTerm.eval,
          Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        change _ ↔ ode3GateLayer G n e.1 w = .or
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro (⟨hw, ho⟩ | hge)
          · rw [hφo n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ho
            dsimp only [ode3GateLayer]; simp only [he, hw, ↓reduceDIte, ho]
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3GateLayer]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, false_and, ↓reduceIte]
        · intro h
          dsimp only [ode3GateLayer] at h
          simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            left; refine ⟨hw, ?_⟩; rw [hφo n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact h
          · right; omega
    · by_cases heD : e.1 = ode3Depth G
      · refine ⟨.falsum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .falsum = decide (ode3GateLayer G n e.1 w = .or)
        dsimp only [ode3GateLayer, ArithFormula.eval]
        simp only [he, ↓reduceDIte]; simp only [heD, ↓reduceIte]
        symm; simp only [decide_eq_false_iff_not]; intro h; cases h
      · refine ⟨.verum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .verum = decide (ode3GateLayer G n e.1 w = .or)
        dsimp only [ode3GateLayer, ArithFormula.eval]
        simp only [he, ↓reduceDIte]; simp only [heD, ↓reduceIte, decide_true]; rfl
  · -- edgeFormula
    by_cases he : e.1 < ode3Depth G
    · obtain ⟨φe, hφe⟩ := hU.edgeFormula ⟨e.1, he⟩
      by_cases h0 : e.1 = 0
      · refine ⟨.or
          (.and (.lt (.var 0) Wt) (.and (.lt (.var 1) Wt) φe))
          (.and (.le Wt (.var 1))
            (.and (.le (.var 1) (.add Wt .nParam))
              (.or
                (.and (.eq (.var 1) Wt)
                  (.and (.le (.add Wt .nParam) (.var 0))
                    (.lt (.var 0) (.add Wt (.mul (.const 2) .nParam)))))
                (.and (.lt Wt (.var 1))
                  (.or (.eq (.add (.var 0) (.const 1)) (.var 1))
                    (.and (.le (.add (.var 1) .nParam) (.var 0))
                      (.lt (.var 0) (.add Wt (.mul (.const 2) .nParam))))))))),
          fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        simp only [ArithTerm.eval, Wt, eval_powAdd2Term, Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ ↔ ode3Edge G n e.1 u w = true
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro (⟨hu, hw, hed⟩ | ⟨hlo, hhi, ⟨hw0, hu1, hu2⟩ | ⟨hwgt, hpred | ⟨hu1, hu2⟩⟩⟩)
          · rw [hφe n ⟨u, hW.symm ▸ hu⟩ ⟨w, hW.symm ▸ hw⟩] at hed
            dsimp only [ode3Edge]; simp only [he, hw, hu, ↓reduceDIte, hed]
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3Edge]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq]
            left; omega
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3Edge]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq]
            right; exact ⟨by omega, Or.inl (by omega)⟩
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3Edge]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, hlo, hhi, and_self, ↓reduceIte, decide_eq_true_eq]
            right; exact ⟨by omega, Or.inr ⟨by omega, hu2⟩⟩
        · intro h
          dsimp only [ode3Edge] at h; simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            by_cases hu : u < (n + 2) ^ G.deg
            · simp only [hu, ↓reduceDIte] at h
              left; refine ⟨hu, hw, ?_⟩
              rw [hφe n ⟨u, hW.symm ▸ hu⟩ ⟨w, hW.symm ▸ hw⟩]; exact h
            · simp [hu] at h
          · simp only [hw, ↓reduceDIte] at h
            by_cases h1 : (n + 2) ^ G.deg ≤ w ∧ w ≤ (n + 2) ^ G.deg + n
            · simp only [h0, h1.1, h1.2, and_self, ↓reduceIte, decide_eq_true_eq] at h
              right; refine ⟨h1.1, h1.2, ?_⟩
              rcases h with ⟨hL0, hu1, hu2⟩ | ⟨hL1, hpred | ⟨hu1, hu2⟩⟩
              · exact Or.inl ⟨by omega, hu1, hu2⟩
              · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
              · exact Or.inr ⟨by omega, Or.inr ⟨by omega, hu2⟩⟩
            · have h1' : ¬(e.1 = 0 ∧ (n + 2) ^ G.deg ≤ w ∧ w ≤ (n + 2) ^ G.deg + n) :=
                fun hc ↦ h1 ⟨hc.2.1, hc.2.2⟩
              have h2' : ¬(1 ≤ e.1 ∧ (n + 2) ^ G.deg ≤ w ∧ w ≤ (n + 2) ^ G.deg + n) :=
                fun hc ↦ h1 ⟨hc.2.1, hc.2.2⟩
              simp only [h1', h2', ↓reduceIte, Bool.false_eq_true] at h
      · have h1 : 1 ≤ e.1 := by omega
        refine ⟨.or
          (.and (.lt (.var 0) Wt) (.and (.lt (.var 1) Wt) φe))
          (.and (.le Wt (.var 1))
            (.and (.le (.var 1) (.add Wt .nParam)) (.eq (.var 0) (.var 1)))), fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        simp only [ArithTerm.eval, Wt, eval_powAdd2Term, Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ ↔ ode3Edge G n e.1 u w = true
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro (⟨hu, hw, hed⟩ | ⟨hlo, hhi, heq⟩)
          · rw [hφe n ⟨u, hW.symm ▸ hu⟩ ⟨w, hW.symm ▸ hw⟩] at hed
            dsimp only [ode3Edge]; simp only [he, hw, hu, ↓reduceDIte, hed]
          · have hnot : ¬(w < (n + 2) ^ G.deg) := by omega
            dsimp only [ode3Edge]
            simp only [he, hnot, ↓reduceDIte]
            simp only [h0, h1, hlo, hhi, false_and, and_self, ↓reduceIte,
              decide_eq_true_eq]
            exact heq
        · intro h
          dsimp only [ode3Edge] at h
          simp only [he, ↓reduceDIte] at h
          by_cases hw : w < (n + 2) ^ G.deg
          · simp only [hw, ↓reduceDIte] at h
            by_cases hu : u < (n + 2) ^ G.deg
            · simp only [hu, ↓reduceDIte] at h
              left; refine ⟨hu, hw, ?_⟩
              rw [hφe n ⟨u, hW.symm ▸ hu⟩ ⟨w, hW.symm ▸ hw⟩]; exact h
            · simp [hu] at h
          · simp only [hw, ↓reduceDIte, h0, h1, false_and, true_and, ↓reduceIte] at h
            by_cases h2 : (n + 2) ^ G.deg ≤ w ∧ w ≤ (n + 2) ^ G.deg + n
            · simp only [h2.1, h2.2, and_self, ↓reduceIte, decide_eq_true_eq] at h
              exact Or.inr ⟨h2.1, h2.2, h⟩
            · simp [h2] at h
    · by_cases heD : e.1 = ode3Depth G
      · refine ⟨.ex (.add .nParam (.const 1)) (.ex Wt
          (.and (.eq (.var 3) (.add (.mul (.var 1) Wt) (.var 0)))
            (.or
              (.and (.and (.lt (.add (.var 0) (.var 1)) Wt)
                  (.ex Wt (.and (.eq (.var 0) (.add (.var 1) (.var 2)))
                    (φout.relabel (fun _ ↦ 0)))))
                (.or (.eq (.var 2) (.add Wt (.var 1)))
                  (.eq (.var 2) (.add (.var 0) (.var 1)))))
              (.and (.not (.and (.lt (.add (.var 0) (.var 1)) Wt)
                  (.ex Wt (.and (.eq (.var 0) (.add (.var 1) (.var 2)))
                    (φout.relabel (fun _ ↦ 0))))))
                (.eq (.var 2) (.add (.add Wt (.mul (.const 2) .nParam)) (.const 1))))))),
          fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        have h2_4 : ∀ t L : ℕ,
            @Fin.cons 3 (fun _ ↦ ℕ) t (@Fin.cons 2 (fun _ ↦ ℕ) L ![u, w]) 2 = u :=
          fun _ _ ↦ rfl
        have h3_4 : ∀ t L : ℕ,
            @Fin.cons 3 (fun _ ↦ ℕ) t (@Fin.cons 2 (fun _ ↦ ℕ) L ![u, w]) 3 = w :=
          fun _ _ ↦ rfl
        have h2_5 : ∀ r t L : ℕ,
            @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) t
              (@Fin.cons 2 (fun _ ↦ ℕ) L ![u, w])) 2 = L := fun _ _ _ ↦ rfl
        have hco : ∀ r t L : ℕ,
            (@Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) t
              (@Fin.cons 2 (fun _ ↦ ℕ) L ![u, w])) ∘ fun _ : Fin 1 ↦ (0 : Fin 5)) =
              fun _ ↦ r := fun _ _ _ ↦ by funext _; rfl
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
          ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        simp only [ArithTerm.eval, Wt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one,
          h2_4, h3_4, h2_5, hco]
        change _ ↔ ode3Edge G n e.1 u w = true
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        have hW_pos : 0 < (n + 2) ^ G.deg := Nat.pos_of_ne_zero (by positivity)
        have hout_iff : ∀ s : ℕ,
            (s < (n + 2) ^ G.deg ∧ ∃ r < (n + 2) ^ G.deg, r = s ∧ φout.eval n (fun _ ↦ r) = true) ↔
              s < ((ode3GP G).circ n).outWidth := by
          intro s; constructor
          · rintro ⟨hsW, r, _, rfl, ho⟩
            rw [hφout n ⟨r, hW.symm ▸ hsW⟩, decide_eq_true_eq] at ho; exact ho
          · intro hso
            have hsW : s < (n + 2) ^ G.deg := hW ▸ lt_of_lt_of_le hso ((ode3GP G).circ n).hout_le
            refine ⟨hsW, s, hsW, rfl, ?_⟩
            rw [hφout n ⟨s, hW.symm ▸ hsW⟩, decide_eq_true_eq]; exact hso
        constructor
        · rintro ⟨L, hL, t, ht, hweq, ⟨hso, hor⟩ | ⟨hnso, hueq⟩⟩
          · have hwlt : w < (n + 1) * (n + 2) ^ G.deg := by nlinarith
            have hdiv : w / (n + 2) ^ G.deg = L := by
              rw [hweq, mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt ht, add_zero]
            have hmod : w % (n + 2) ^ G.deg = t := by
              rw [hweq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
            have hso' := (hout_iff (t + L)).mp hso
            dsimp only [ode3Edge]
            simp only [he, ↓reduceDIte]
            simp only [heD, hwlt, hdiv, hmod, hso', ↓reduceIte, decide_eq_true_eq]
            exact hor
          · have hwlt : w < (n + 1) * (n + 2) ^ G.deg := by nlinarith
            have hdiv : w / (n + 2) ^ G.deg = L := by
              rw [hweq, mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt ht, add_zero]
            have hmod : w % (n + 2) ^ G.deg = t := by
              rw [hweq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
            have hnso' : ¬(t + L < ((ode3GP G).circ n).outWidth) := fun h ↦ by
              have hboth := (hout_iff (t + L)).mpr h
              rcases hboth with ⟨h1, r, hr, hreq, ho⟩
              have htrue : (decide (t + L < (n + 2) ^ G.deg) &&
                  decide (∃ r < (n + 2) ^ G.deg, r = t + L ∧
                    φout.eval n (fun _ ↦ r) = true)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨h1, r, hr, hreq, ho⟩
              rw [hnso] at htrue; cases htrue
            dsimp only [ode3Edge]
            simp only [he, ↓reduceDIte]
            simp only [heD, hwlt, hdiv, hmod, hnso', ↓reduceIte, decide_eq_true_eq]
            exact hueq
        · intro h
          dsimp only [ode3Edge] at h
          simp only [he, ↓reduceDIte] at h
          simp only [heD, ↓reduceIte] at h
          by_cases hw : w < (n + 1) * (n + 2) ^ G.deg
          · simp only [hw, ↓reduceIte] at h
            let L := w / (n + 2) ^ G.deg
            let t := w % (n + 2) ^ G.deg
            have hL : L < n + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hw)
            have ht : t < (n + 2) ^ G.deg := Nat.mod_lt w hW_pos
            have hweq : w = L * (n + 2) ^ G.deg + t := by
              dsimp [L, t]; have := Nat.div_add_mod w ((n + 2) ^ G.deg); linarith
            refine ⟨L, hL, t, ht, hweq, ?_⟩
            change (if t + L < ((ode3GP G).circ n).outWidth then
              decide (u = (n + 2) ^ G.deg + L ∨ u = t + L)
              else decide (u = (n + 2) ^ G.deg + 2 * n + 1)) = true at h
            by_cases hso : t + L < ((ode3GP G).circ n).outWidth
            · simp only [hso, ↓reduceIte, decide_eq_true_eq] at h
              exact Or.inl ⟨(hout_iff (t + L)).mpr hso, h⟩
            · simp only [hso, ↓reduceIte, decide_eq_true_eq] at h
              refine Or.inr ⟨?_, h⟩
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_contra hc; push Not at hc
              exact hso ((hout_iff (t + L)).mp hc)
          · simp [hw] at h
      · -- Layer `D + 2` (`.or`): `w < outWidth ∧ ∃ L ≤ n, u = L * W + w`
        refine ⟨.and (.lt (.var 1) Wt)
          (.and (φout.relabel (fun _ ↦ 1))
            (.ex (.add .nParam (.const 1))
              (.eq (.var 1) (.add (.mul (.var 0) Wt) (.var 2))))), fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        have hco : ((![u, w] : Fin 2 → ℕ) ∘ fun _ : Fin 1 ↦ (1 : Fin 2)) = fun _ ↦ w := by
          funext _; rfl
        have h2_3 : ∀ L : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) L ![u, w] 2 = w := fun _ ↦ rfl
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval_and, ArithFormula.eval_lt, ArithFormula.eval_relabel,
          ArithFormula.eval, ArithTerm.eval, Wt, eval_powAdd2Term, Bool.and_eq_true,
          decide_eq_true_eq, Fin.cons_zero, Fin.cons_one, hco, h2_3, Matrix.cons_val_one]
        change _ ↔ ode3Edge G n e.1 u w = true
        dsimp only [ode3Edge]; simp only [he, ↓reduceDIte]; simp only [heD, ↓reduceIte,
          decide_eq_true_eq]
        have hW : ((ode3GP G).circ n).width = (n + 2) ^ G.deg := (ode3GP G).hwidth n
        constructor
        · rintro ⟨hw, ho, L, hL, hueq⟩
          rw [hφout n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq] at ho
          exact ⟨ho, L, by omega, hueq⟩
        · rintro ⟨ho, L, hL, hueq⟩
          have hw : w < (n + 2) ^ G.deg := hW ▸ lt_of_lt_of_le ho ((ode3GP G).circ n).hout_le
          refine ⟨hw, ?_, L, by omega, hueq⟩
          rw [hφout n ⟨w, hW.symm ▸ hw⟩, decide_eq_true_eq]; exact ho

/-- **Proposition 17** (`FO`-uniform): `InFOUniformFAC0` is closed under `ℓ-ODE₃`. -/
theorem inFOUniformFAC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InFOUniformFAC0 g) :
    InFOUniformFAC0 (lengthODE3 g) := by
  obtain ⟨G, hGAC, hGU, hGC⟩ := hg
  exact ⟨lengthODE3Fam G, lengthODE3Fam_isPureAC G hGAC,
    lengthODE3Fam_isFOUniform G hGU, lengthODE3Fam_computes G hGC⟩

/-- **Proposition 21** (`FO`-uniform): `InFOUniformFTC0` is closed under `ℓ-ODE₃`. -/
theorem inFOUniformFTC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InFOUniformFTC0 g) :
    InFOUniformFTC0 (lengthODE3 g) := by
  obtain ⟨G, hGU, hGC⟩ := hg
  exact ⟨lengthODE3Fam G, lengthODE3Fam_isFOUniform G hGU, lengthODE3Fam_computes G hGC⟩

/-- Non-uniform `FAC⁰` is closed under `ℓ-ODE₃`. -/
theorem inNonUniformFAC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InNonUniformFAC0 g) :
    InNonUniformFAC0 (lengthODE3 g) := by
  obtain ⟨G, hGAC, hGC⟩ := hg
  exact ⟨lengthODE3Fam G, lengthODE3Fam_isPureAC G hGAC, lengthODE3Fam_computes G hGC⟩

/-- Non-uniform `FTC⁰` is closed under `ℓ-ODE₃`. -/
theorem inNonUniformFTC0_lengthODE3 {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : InNonUniformFTC0 g) :
    InNonUniformFTC0 (lengthODE3 g) := by
  obtain ⟨G, hGC⟩ := hg
  exact ⟨lengthODE3Fam G, lengthODE3Fam_computes G hGC⟩

end Papers.lipics_mfcs_2024_10
