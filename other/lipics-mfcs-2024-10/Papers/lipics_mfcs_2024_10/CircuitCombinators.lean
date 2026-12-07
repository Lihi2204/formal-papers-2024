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

public import «Papers».lipics_mfcs_2024_10.CircuitModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Combinators for Uniform Layered `AC⁰` / `TC⁰` Circuit Families

Provides `padDepth`, zero-extra-depth dualization `twinFam`, and argument-0 complement
`flipArg0Fam` preserving `IsPureAC` and `IsFOUniform`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Bitwise & Arithmetic Helpers -/

theorem bitOf_top_eq_one {x : ℕ} (hx : 0 < x) : bitOf x (binLen x - 1) = 1 := by
  have h1 : 1 ≤ binLen x := binLen_pos_iff.mpr hx
  have hp : 2 ^ (binLen x - 1) ≤ x := two_pow_pred_le_of_pos hx
  have hlt : x < 2 ^ binLen x := lt_two_pow_binLen x
  have h2pow : 2 ^ binLen x = 2 * 2 ^ (binLen x - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hdiv : x / 2 ^ (binLen x - 1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]; exact hp
    · rw [← h2pow]; exact hlt
  rw [bitOf_eq_div_mod, hdiv]

theorem binLen_lt_add_one_of_bitOf_zero {x k : ℕ} (hk : ∀ t ≥ k, bitOf x t = 0) :
    binLen x ≤ k := by
  by_contra hlt
  have h1 : 1 ≤ binLen x := by omega
  have hpos : 0 < x := binLen_pos_iff.mp h1
  have htop := bitOf_top_eq_one hpos
  have hz := hk (binLen x - 1) (by omega)
  omega

theorem sum_bitOf_mul_two_pow_of_le {x M : ℕ} (hM : binLen x ≤ M) :
    ∑ t ∈ Finset.range M, bitOf x t * 2 ^ t = x := by
  have hsub := Finset.sum_subset (Finset.range_mono hM)
    (f := fun t ↦ bitOf x t * 2 ^ t) (fun t _ hnot ↦ by
      rw [Finset.mem_range] at hnot
      rw [bitOf_eq_zero_of_ge (by omega), zero_mul])
  rw [← hsub, sum_bitOf_mul_two_pow]

theorem bitOf_add_carry (x y : ℕ) :
    let carry : ℕ → Bool := fun t ↦
      decide (∃ j < t, (bitOf x j = 1 ∧ bitOf y j = 1) ∧
        ∀ k < t, j < k → bitOf x k = 1 ∨ bitOf y k = 1)
    ∀ t, (if carry t then 1 else 0) = (x % 2 ^ t + y % 2 ^ t) / 2 ^ t ∧
      bitOf (x + y) t = (bitOf x t + bitOf y t + if carry t then 1 else 0) % 2 := by
  intro carry
  have hmod_step : ∀ (a t : ℕ), a % 2 ^ (t + 1) = bitOf a t * 2 ^ t + a % 2 ^ t := by
    intro a t
    have h3 : a = (a / 2 ^ t / 2) * 2 ^ (t + 1) + (bitOf a t * 2 ^ t + a % 2 ^ t) :=
      calc a = 2 ^ t * (a / 2 ^ t) + a % 2 ^ t := (Nat.div_add_mod a (2 ^ t)).symm
        _ = 2 ^ t * (2 * (a / 2 ^ t / 2) + (a / 2 ^ t) % 2) + a % 2 ^ t := by
            rw [Nat.div_add_mod (a / 2 ^ t) 2]
        _ = (a / 2 ^ t / 2) * 2 ^ (t + 1) + (bitOf a t * 2 ^ t + a % 2 ^ t) := by
            rw [bitOf_eq_div_mod, pow_succ']; ring
    have hlt : bitOf a t * 2 ^ t + a % 2 ^ t < 2 ^ (t + 1) := by
      have hb := bitOf_le_one a t
      have hm := Nat.mod_lt a (Nat.two_pow_pos t)
      rw [pow_succ']; nlinarith [Nat.two_pow_pos t]
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hcar : ∀ t, (if carry t then 1 else 0) = (x % 2 ^ t + y % 2 ^ t) / 2 ^ t := by
    intro t
    induction t with
    | zero => simp [carry, Nat.mod_one]
    | succ t ih =>
      have hstep : carry (t + 1) =
          ((decide (bitOf x t = 1) && decide (bitOf y t = 1)) ||
           ((decide (bitOf x t = 1) || decide (bitOf y t = 1)) && carry t)) := by
        rw [Bool.eq_iff_iff]
        simp only [carry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, hgen, hprop⟩
          by_cases hjt : j = t
          · subst hjt; exact Or.inl hgen
          · right
            refine ⟨hprop t (Nat.lt_succ_self t) (by omega), j, by omega, hgen,
              fun k hk1 hk2 ↦ hprop k (by omega) hk2⟩
        · rintro (⟨hx, hy⟩ | ⟨hor, j, hj, hgen, hprop⟩)
          · exact ⟨t, Nat.lt_succ_self t, ⟨hx, hy⟩, fun k hk1 hk2 ↦ by omega⟩
          · refine ⟨j, by omega, hgen, fun k hk1 hk2 ↦ ?_⟩
            by_cases hkt : k = t
            · subst hkt; exact hor
            · exact hprop k (by omega) hk2
      have hsum : x % 2 ^ (t + 1) + y % 2 ^ (t + 1) =
          2 ^ t * (bitOf x t + bitOf y t) + (x % 2 ^ t + y % 2 ^ t) := by
        rw [hmod_step x t, hmod_step y t]; ring
      have hdiv2 : (x % 2 ^ (t + 1) + y % 2 ^ (t + 1)) / 2 ^ (t + 1) =
          (bitOf x t + bitOf y t + (x % 2 ^ t + y % 2 ^ t) / 2 ^ t) / 2 := by
        rw [hsum, pow_succ', mul_comm 2 _, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div (Nat.two_pow_pos t)]
      rw [hdiv2, ← ih, hstep]
      have hbx := bitOf_le_one x t
      have hby := bitOf_le_one y t
      interval_cases hx1 : bitOf x t <;> interval_cases hy1 : bitOf y t <;>
        cases hc : carry t <;> simp
  intro t
  refine ⟨hcar t, ?_⟩
  have hdiv : (x + y) / 2 ^ t = x / 2 ^ t + y / 2 ^ t + (x % 2 ^ t + y % 2 ^ t) / 2 ^ t := by
    have h1 := Nat.div_add_mod x (2 ^ t)
    have h2 := Nat.div_add_mod y (2 ^ t)
    have hsum : x + y = 2 ^ t * (x / 2 ^ t + y / 2 ^ t) + (x % 2 ^ t + y % 2 ^ t) := by
      linarith
    rw [hsum, Nat.mul_add_div (Nat.two_pow_pos t)]
  rw [bitOf_eq_div_mod, hdiv, ← hcar t]
  have hx := bitOf_eq_div_mod x t
  have hy := bitOf_eq_div_mod y t
  omega

theorem two_mul_pow_add_two_add_one_le (n d : ℕ) :
    2 * (n + 2) ^ d + 1 ≤ (n + 2) ^ (d + 2) := by
  have hpow : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
  calc 2 * (n + 2) ^ d + 1 ≤ 4 * (n + 2) ^ d := by omega
    _ ≤ (n + 2) ^ 2 * (n + 2) ^ d := Nat.mul_le_mul_right _ hsq
    _ = (n + 2) ^ (d + 2) := by rw [← pow_add, add_comm 2 d]

/-! ### `ArithTerm` & `ArithFormula` Combinators -/

/-- Arithmetic term `(nParam + 2) ^ d` in any variable context `arity`. -/
@[expose] def powAdd2Term {arity : ℕ} : ℕ → ArithTerm arity
  | 0 => .const 1
  | d + 1 => .mul (powAdd2Term d) (.add .nParam (.const 2))

@[simp] theorem eval_powAdd2Term {arity : ℕ} (n d : ℕ) (env : Fin arity → ℕ) :
    (powAdd2Term d).eval n env = (n + 2) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powAdd2Term, ArithTerm.eval, ih, pow_succ]

namespace ArithFormula

/-- Conditional formula `if c then t else f`. -/
@[expose] def iteF {arity : ℕ} (c t f : ArithFormula arity) : ArithFormula arity :=
  .or (.and c t) (.and (.not c) f)

@[simp] theorem eval_iteF {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ)
    (c t f : ArithFormula arity) :
    (iteF c t f).eval nVal env = if c.eval nVal env then t.eval nVal env else f.eval nVal env := by
  simp only [iteF, ArithFormula.eval, ArithFormula.eval_and]
  cases c.eval nVal env <;> cases t.eval nVal env <;> cases f.eval nVal env <;> rfl

/-- Bounded disjunction over `Fin m`. -/
@[expose] def disjRange {arity : ℕ} : (m : ℕ) → (Fin m → ArithFormula arity) → ArithFormula arity
  | 0, _ => .falsum
  | m + 1, f => .or (disjRange m (fun i ↦ f i.castSucc)) (f (Fin.last m))

theorem eval_disjRange {arity m : ℕ} (nVal : ℕ) (env : Fin arity → ℕ)
    (f : Fin m → ArithFormula arity) :
    (disjRange m f).eval nVal env = decide (∃ i : Fin m, (f i).eval nVal env = true) := by
  induction m with
  | zero => simp [disjRange, ArithFormula.eval]
  | succ m ih =>
    rw [Bool.eq_iff_iff]
    simp only [disjRange, ArithFormula.eval, ih, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last m, hlast⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact Or.inr hi
      | cast i => exact Or.inl ⟨i, hi⟩

end ArithFormula

/-! ### Core Combinator 1: Depth Padding (`padDepth`) -/

/-- Pad a layered circuit family `F` to depth `D ≥ F.depth` using pass-through `.or` layers. -/
@[expose] def LayeredCircuitFam.padDepth {p : ℕ} (F : LayeredCircuitFam p) (D : ℕ)
    (_hD : F.depth ≤ D) : LayeredCircuitFam p where
  depth := D
  deg := F.deg
  circ n :=
    { depth := D
      width := (F.circ n).width
      outWidth := (F.circ n).outWidth
      hout_le := (F.circ n).hout_le
      gate0 := (F.circ n).gate0
      hgate0 := (F.circ n).hgate0
      gateLayer e a :=
        if he : e.1 < (F.circ n).depth then (F.circ n).gateLayer ⟨e.1, he⟩ a else .or
      hgateLayer e a := by
        split_ifs with he
        · exact (F.circ n).hgateLayer ⟨e.1, he⟩ a
        · exact Or.inr (Or.inl rfl)
      edge e a b :=
        if he : e.1 < (F.circ n).depth then (F.circ n).edge ⟨e.1, he⟩ a b else decide (a = b) }
  hdepth _ := rfl
  hwidth n := F.hwidth n

theorem LayeredCircuitFam.padDepth_evalLayer {p : ℕ} (F : LayeredCircuitFam p) (D : ℕ)
    (hD : F.depth ≤ D) (n : ℕ) (x : Fin (p * n) → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ D) :
    (F.padDepth D hD |>.circ n).evalLayer x ℓ =
      if ℓ ≤ (F.circ n).depth then (F.circ n).evalLayer x ℓ
      else (F.circ n).evalLayer x (F.circ n).depth := by
  induction ℓ with
  | zero =>
    funext b; simp [padDepth, LayeredCircuit.evalLayer]
  | succ ℓ ih =>
    funext b
    have hℓ_lt : ℓ < D := hℓ
    have ih' := ih (Nat.le_of_lt hℓ_lt)
    conv_lhs => rw [LayeredCircuit.evalLayer]
    have hℓ_pd : ℓ < (F.padDepth D hD |>.circ n).depth := hℓ_lt
    simp only [hℓ_pd, ↓reduceDIte]
    by_cases hfc : ℓ < (F.circ n).depth
    · have hfc1 : ℓ + 1 ≤ (F.circ n).depth := hfc
      have hfc0 : ℓ ≤ (F.circ n).depth := Nat.le_of_lt hfc
      simp only [hfc1, ↓reduceIte]
      dsimp only [LayeredCircuit.evalLayer]
      simp only [hfc, ↓reduceDIte]
      have hgl : (F.padDepth D hD |>.circ n).gateLayer ⟨ℓ, hℓ_pd⟩ b =
          (F.circ n).gateLayer ⟨ℓ, hfc⟩ b := by simp [padDepth, hfc]
      have hed : ∀ a, (F.padDepth D hD |>.circ n).edge ⟨ℓ, hℓ_pd⟩ a b =
          (F.circ n).edge ⟨ℓ, hfc⟩ a b := fun a ↦ by simp [padDepth, hfc]
      rw [hgl]
      have ih'' : ∀ a : Fin (F.circ n).width,
          (F.padDepth D hD |>.circ n).evalLayer x ℓ a = (F.circ n).evalLayer x ℓ a := fun a ↦ by
        have := congrFun ih' a
        simpa only [hfc0, ↓reduceIte] using this
      rcases (F.circ n).hgateLayer ⟨ℓ, hfc⟩ b with hg | hg | hg <;> rw [hg]
      · simp only [decide_eq_decide]
        exact forall_congr' fun a ↦ by rw [hed a, ih'' a]
      · simp only [decide_eq_decide]
        exact exists_congr fun a ↦ by rw [hed a, ih'' a]
      · exact (fun {α : Type} [Fintype α] {p₁ p₂ q₁ q₂ : α → Bool}
            (hp : ∀ a, p₁ a = p₂ a) (hq : ∀ a, q₁ a = q₂ a) ↦ by
          have hp' : p₁ = p₂ := funext hp; have hq' : q₁ = q₂ := funext hq
          subst hp'; subst hq'; rfl :
          ∀ {α : Type} [Fintype α] {p₁ p₂ q₁ q₂ : α → Bool},
            (∀ a, p₁ a = p₂ a) → (∀ a, q₁ a = q₂ a) →
            decide ((Finset.univ.filter fun a ↦ p₁ a = true).card <
              2 * ((Finset.univ.filter fun a ↦ p₁ a = true).filter
                fun a ↦ q₁ a = true).card) =
            decide ((Finset.univ.filter fun a ↦ p₂ a = true).card <
              2 * ((Finset.univ.filter fun a ↦ p₂ a = true).filter
                fun a ↦ q₂ a = true).card)) hed ih''
    · have hnot1 : ¬(ℓ + 1 ≤ (F.circ n).depth) := by omega
      simp only [hnot1, ↓reduceIte]
      have hgl : (F.padDepth D hD |>.circ n).gateLayer ⟨ℓ, hℓ_pd⟩ b = .or := by
        simp [padDepth, hfc]
      have hed : ∀ a, (F.padDepth D hD |>.circ n).edge ⟨ℓ, hℓ_pd⟩ a b = decide (a = b) :=
        fun a ↦ by dsimp only [padDepth]; simp only [hfc, ↓reduceDIte]; rfl
      rw [hgl]
      simp only [hed, ih', decide_eq_true_eq, exists_eq_left]
      by_cases hle : ℓ ≤ (F.circ n).depth
      · have heq : ℓ = (F.circ n).depth := by omega
        subst heq
        simp only [le_refl, ↓reduceIte, Bool.decide_eq_true]
      · simp only [hle, ↓reduceIte, Bool.decide_eq_true]

theorem LayeredCircuitFam.padDepth_computes {p : ℕ} (F : LayeredCircuitFam p) (D : ℕ)
    (hD : F.depth ≤ D) {f : (Fin p → ℕ) → ℕ} (hf : F.Computes f) :
    (F.padDepth D hD).Computes f := by
  intro n v hv
  have hev := hf n v hv
  dsimp only [LayeredCircuit.evalNat, LayeredCircuit.evalOutBit] at hev ⊢
  rw [← hev]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  by_cases hto : t < (F.circ n).outWidth
  · have hD' : (F.circ n).depth ≤ D := (F.hdepth n).symm ▸ hD
    have hto' : t < (F.padDepth D hD |>.circ n).outWidth := hto
    simp only [hto, hto', ↓reduceDIte]
    have heq := congrFun (F.padDepth_evalLayer D hD n (encodeArgs n v) D le_rfl)
      ⟨t, lt_of_lt_of_le hto (F.circ n).hout_le⟩
    change (if ((F.padDepth D hD).circ n).evalLayer (encodeArgs n v) D
      ⟨t, lt_of_lt_of_le hto (F.circ n).hout_le⟩ = true then 1 else 0) = _
    rw [heq]
    by_cases hc : D ≤ (F.circ n).depth
    · have hdeq : D = (F.circ n).depth := le_antisymm hc hD'
      simp only [hdeq, ite_self]; rfl
    · simp only [hc, ↓reduceIte]; rfl
  · have hto' : ¬(t < (F.padDepth D hD |>.circ n).outWidth) := hto
    simp only [hto, hto', ↓reduceDIte]

theorem LayeredCircuitFam.padDepth_isPureAC {p : ℕ} (F : LayeredCircuitFam p) (D : ℕ)
    (hD : F.depth ≤ D) (hAC : F.IsPureAC) : (F.padDepth D hD).IsPureAC := by
  intro n e a
  dsimp only [padDepth]
  split_ifs with he
  · exact hAC n ⟨e.1, he⟩ a
  · intro h; cases h

theorem LayeredCircuitFam.padDepth_isFOUniform {p : ℕ} (F : LayeredCircuitFam p) (D : ℕ)
    (hD : F.depth ≤ D) (hU : F.IsFOUniform) : (F.padDepth D hD).IsFOUniform := by
  refine
    { outLt := hU.outLt
      gate0In := hU.gate0In
      gate0Not := hU.gate0Not
      gate0ConstTrue := hU.gate0ConstTrue
      gateLayerIsAnd := fun e ↦ ?_
      gateLayerIsOr := fun e ↦ ?_
      edgeFormula := fun e ↦ ?_ }
  · by_cases he : e.1 < F.depth
    · obtain ⟨φ, hφ⟩ := hU.gateLayerIsAnd ⟨e.1, he⟩
      refine ⟨φ, fun n a ↦ ?_⟩
      dsimp only [padDepth]
      have he' : e.1 < (F.circ n).depth := (F.hdepth n).symm ▸ he
      simp only [he', ↓reduceDIte]
      exact hφ n a
    · refine ⟨.falsum, fun n a ↦ ?_⟩
      dsimp only [padDepth]
      have he' : ¬(e.1 < (F.circ n).depth) := by rw [F.hdepth n]; exact he
      simp only [he', ↓reduceDIte, ArithFormula.eval]
      symm; simp only [decide_eq_false_iff_not]; intro h; cases h
  · by_cases he : e.1 < F.depth
    · obtain ⟨φ, hφ⟩ := hU.gateLayerIsOr ⟨e.1, he⟩
      refine ⟨φ, fun n a ↦ ?_⟩
      dsimp only [padDepth]
      have he' : e.1 < (F.circ n).depth := (F.hdepth n).symm ▸ he
      simp only [he', ↓reduceDIte]
      exact hφ n a
    · refine ⟨.verum, fun n a ↦ ?_⟩
      dsimp only [padDepth]
      have he' : ¬(e.1 < (F.circ n).depth) := by rw [F.hdepth n]; exact he
      simp [he']
  · by_cases he : e.1 < F.depth
    · obtain ⟨φ, hφ⟩ := hU.edgeFormula ⟨e.1, he⟩
      refine ⟨φ, fun n a b ↦ ?_⟩
      dsimp only [padDepth]
      have he' : e.1 < (F.circ n).depth := (F.hdepth n).symm ▸ he
      simp only [he', ↓reduceDIte]
      exact hφ n a b
    · refine ⟨.eq (.var 0) (.var 1), fun n a b ↦ ?_⟩
      dsimp only [padDepth]
      have he' : ¬(e.1 < (F.circ n).depth) := by rw [F.hdepth n]; exact he
      simp only [he', ↓reduceDIte, ArithFormula.eval, ArithTerm.eval,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact decide_eq_decide.mpr Fin.ext_iff.symm

/-! ### Core Combinator 2: Zero-Extra-Depth Dualization (`twinFam`) -/

/-- Dual of a layer-0 literal/constant gate. -/
@[expose] def negGate0 : LayeredGateKind → LayeredGateKind
  | .input pos => .not pos
  | .not pos => .input pos
  | .const val => .const !val
  | _ => .const false

/-- De Morgan / majority dual of an internal gate: `.and ↔ .or`, `.maj ↦ .maj`. -/
@[expose] def dualGateLayer : LayeredGateKind → LayeredGateKind
  | .and => .or
  | .or => .and
  | .maj => .maj
  | _ => .or

/-- Twin-rail dualized circuit family of width `(n + 2)^(F.deg + 2)` and the SAME depth `F.depth`:
at every layer `ℓ ≤ F.depth`,
- wire `2 * a` evaluates to `(F.circ n).evalLayer x ℓ a`,
- wire `2 * a + 1` evaluates to `!(F.circ n).evalLayer x ℓ a`,
- wire `2 * W(n)` evaluates to `true` (used to dualize `.maj` gates:
  `deg + 1 < 2 * ((deg - ones) + 1) ↔ ¬(deg < 2 * ones)`). -/
@[expose] def LayeredCircuitFam.twinFam {p : ℕ} (F : LayeredCircuitFam p) :
    LayeredCircuitFam p where
  depth := F.depth
  deg := F.deg + 2
  circ n :=
    let C := F.circ n
    let W := C.width
    have hW_eq : W = (n + 2) ^ F.deg := F.hwidth n
    have h2W : 2 * W + 1 ≤ (n + 2) ^ (F.deg + 2) := by
      rw [hW_eq]; exact two_mul_pow_add_two_add_one_le n F.deg
    { depth := F.depth
      width := (n + 2) ^ (F.deg + 2)
      outWidth := 2 * C.outWidth
      hout_le := by have := C.hout_le; omega
      gate0 w :=
        if hw : w.1 < 2 * W then
          if w.1 % 2 = 0 then C.gate0 ⟨w.1 / 2, by omega⟩
          else negGate0 (C.gate0 ⟨w.1 / 2, by omega⟩)
        else if w.1 = 2 * W then .const true
        else .const false
      hgate0 w := by
        split_ifs with hw hpar htop
        · exact C.hgate0 ⟨w.1 / 2, by omega⟩
        · rcases C.hgate0 ⟨w.1 / 2, by omega⟩ with ⟨pos, hpos, h1 | h2⟩ | ⟨val, hval⟩
          · exact Or.inl ⟨pos, hpos, Or.inr (by rw [h1]; rfl)⟩
          · exact Or.inl ⟨pos, hpos, Or.inl (by rw [h2]; rfl)⟩
          · exact Or.inr ⟨!val, by rw [hval]; rfl⟩
        · exact Or.inr ⟨true, rfl⟩
        · exact Or.inr ⟨false, rfl⟩
      gateLayer e w :=
        if hw : w.1 < 2 * W then
          let e' : Fin C.depth := ⟨e.1, (F.hdepth n).symm ▸ e.2⟩
          if w.1 % 2 = 0 then C.gateLayer e' ⟨w.1 / 2, by omega⟩
          else dualGateLayer (C.gateLayer e' ⟨w.1 / 2, by omega⟩)
        else if w.1 = 2 * W then .and
        else .or
      hgateLayer e w := by
        split_ifs with hw hpar htop
        · exact C.hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩
        · rcases C.hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩ with h | h | h
          · exact Or.inr (Or.inl (by dsimp only; rw [h]; rfl))
          · exact Or.inl (by dsimp only; rw [h]; rfl)
          · exact Or.inr (Or.inr (by dsimp only; rw [h]; rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      edge e u w :=
        if hw : w.1 < 2 * W then
          let e' : Fin C.depth := ⟨e.1, (F.hdepth n).symm ▸ e.2⟩
          if w.1 % 2 = 0 then
            if hu : u.1 < 2 * W ∧ u.1 % 2 = 0 then
              C.edge e' ⟨u.1 / 2, by omega⟩ ⟨w.1 / 2, by omega⟩
            else false
          else
            if hu : u.1 < 2 * W ∧ u.1 % 2 = 1 then
              C.edge e' ⟨u.1 / 2, by omega⟩ ⟨w.1 / 2, by omega⟩
            else if u.1 = 2 * W then
              decide (C.gateLayer e' ⟨w.1 / 2, by omega⟩ = .maj)
            else false
        else false }
  hdepth _ := rfl
  hwidth _ := rfl

theorem LayeredCircuitFam.twinFam_evalLayer {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ)
    (x : Fin (p * n) → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ F.depth) :
    let W := (F.circ n).width
    have h2W : 2 * W + 1 ≤ (F.twinFam.circ n).width := by
      dsimp only [twinFam, W]; rw [F.hwidth n]; exact two_mul_pow_add_two_add_one_le n F.deg
    (∀ a : Fin W,
      (F.twinFam.circ n).evalLayer x ℓ ⟨2 * a.1, by omega⟩ =
        (F.circ n).evalLayer x ℓ a ∧
      (F.twinFam.circ n).evalLayer x ℓ ⟨2 * a.1 + 1, by omega⟩ =
        !((F.circ n).evalLayer x ℓ a)) ∧
    (F.twinFam.circ n).evalLayer x ℓ ⟨2 * W, by omega⟩ = true := by
  induction ℓ with
  | zero =>
    dsimp only [twinFam, LayeredCircuit.evalLayer]
    have h2W : 2 * (F.circ n).width + 1 ≤ (n + 2) ^ (F.deg + 2) := by
      rw [F.hwidth n]; exact two_mul_pow_add_two_add_one_le n F.deg
    refine ⟨fun a ↦ ⟨?_, ?_⟩, ?_⟩
    · have hlt : 2 * a.1 < 2 * (F.circ n).width := by omega
      have hmod : (2 * a.1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * a.1) / 2, by omega⟩ : Fin (F.circ n).width) = a := by ext; dsimp; omega
      simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
    · have hlt : 2 * a.1 + 1 < 2 * (F.circ n).width := by omega
      have hmod : (2 * a.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin (F.circ n).width) = a := by ext; dsimp; omega
      simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      rcases (F.circ n).hgate0 a with ⟨pos, hpos, h1 | h2⟩ | ⟨val, hval⟩
      · rw [h1]; simp [negGate0, hpos]
      · rw [h2]; simp [negGate0, hpos]
      · rw [hval]; simp [negGate0]
    · simp
  | succ ℓ ih =>
    have hℓ_lt : ℓ < F.depth := hℓ
    have hℓ_c : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
    have hℓ_t : ℓ < (F.twinFam.circ n).depth := hℓ_lt
    have ih' := ih (Nat.le_of_lt hℓ_lt)
    dsimp only at ih'
    have h2W : 2 * (F.circ n).width + 1 ≤ (F.twinFam.circ n).width := by
      dsimp only [twinFam]; rw [F.hwidth n]; exact two_mul_pow_add_two_add_one_le n F.deg
    refine ⟨fun a ↦ ⟨?_, ?_⟩, ?_⟩
    · -- Positive wire `2 * a`
      have hlt : 2 * a.1 < 2 * (F.circ n).width := by omega
      have hmod : (2 * a.1) % 2 = 0 := by omega
      have hdiv : (⟨(2 * a.1) / 2, by omega⟩ : Fin (F.circ n).width) = a := by ext; dsimp; omega
      have hgl : (F.twinFam.circ n).gateLayer ⟨ℓ, hℓ_t⟩ ⟨2 * a.1, by omega⟩ =
          (F.circ n).gateLayer ⟨ℓ, hℓ_c⟩ a := by
        dsimp only [twinFam]; simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      have hed : ∀ u : Fin (F.twinFam.circ n).width,
          (F.twinFam.circ n).edge ⟨ℓ, hℓ_t⟩ u ⟨2 * a.1, by omega⟩ =
            if hu : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0 then
              (F.circ n).edge ⟨ℓ, hℓ_c⟩ ⟨u.1 / 2, by omega⟩ a
            else false := by
        intro u; dsimp only [twinFam]; simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      conv_lhs => rw [LayeredCircuit.evalLayer]
      conv_rhs => rw [LayeredCircuit.evalLayer]
      simp only [hℓ_t, hℓ_c, ↓reduceDIte, hgl, hed]
      rcases (F.circ n).hgateLayer ⟨ℓ, hℓ_c⟩ a with hg | hg | hg <;> rw [hg]
      · simp only [decide_eq_decide]
        constructor
        · intro hall u hu
          have h1 := hall ⟨2 * u.1, by omega⟩ (by
            have hu1 : 2 * u.1 < 2 * (F.circ n).width ∧ (2 * u.1) % 2 = 0 := by omega
            simp [hu1, hu])
          rw [(ih'.1 u).1] at h1; exact h1
        · intro hall u hu
          by_cases hcond : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0
          · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte] at hu
            let u' : Fin (F.circ n).width := ⟨u.1 / 2, by omega⟩
            have hueq : u = ⟨2 * u'.1, by omega⟩ := by ext; dsimp [u']; omega
            rw [hueq, (ih'.1 u').1]
            exact hall u' hu
          · simp [hcond] at hu
      · simp only [decide_eq_decide]
        constructor
        · rintro ⟨u, hu, hev⟩
          by_cases hcond : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0
          · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte] at hu
            let u' : Fin (F.circ n).width := ⟨u.1 / 2, by omega⟩
            have hueq : u = ⟨2 * u'.1, by omega⟩ := by ext; dsimp [u']; omega
            rw [hueq, (ih'.1 u').1] at hev
            exact ⟨u', hu, hev⟩
          · simp [hcond] at hu
        · rintro ⟨u, hu, hev⟩
          refine ⟨⟨2 * u.1, by omega⟩, ?_, ?_⟩
          · have hu1 : 2 * u.1 < 2 * (F.circ n).width ∧ (2 * u.1) % 2 = 0 := by omega
            simp [hu1, hu]
          · rw [(ih'.1 u).1]; exact hev
      · dsimp only
        let S := Finset.univ.filter fun u : Fin (F.circ n).width ↦
          (F.circ n).edge ⟨ℓ, hℓ_c⟩ u a = true
        let S1 := S.filter fun u ↦ (F.circ n).evalLayer x ℓ u = true
        let T := Finset.univ.filter fun u : Fin (F.twinFam.circ n).width ↦
          (if hu : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0 then
            (F.circ n).edge ⟨ℓ, hℓ_c⟩ ⟨u.1 / 2, by omega⟩ a else false) = true
        let T1 := T.filter fun u ↦ (F.twinFam.circ n).evalLayer x ℓ u = true
        let emb : Fin (F.circ n).width → Fin (F.twinFam.circ n).width :=
          fun u ↦ ⟨2 * u.1, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro u₁ u₂ h; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have hT_eq : T = S.image emb := by
          ext u; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hu
            by_cases hc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0
            · simp only [hc.1, hc.2, and_self, ↓reduceDIte] at hu
              refine ⟨⟨u.1 / 2, by omega⟩, hu, ?_⟩
              ext; dsimp [emb]; omega
            · simp [hc] at hu
          · rintro ⟨u', hu', rfl⟩
            have hc : (emb u').1 < 2 * (F.circ n).width ∧ (emb u').1 % 2 = 0 := by
              dsimp [emb]; omega
            have hd : (⟨(emb u').1 / 2, by omega⟩ : Fin (F.circ n).width) = u' := by
              ext; dsimp [emb]; omega
            simp [hc, hd, hu']
        have hT1_eq : T1 = S1.image emb := by
          ext u; simp only [T1, S1, hT_eq, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u', hu', rfl⟩, hev⟩
            rw [(ih'.1 u').1] at hev
            exact ⟨u', ⟨hu', hev⟩, rfl⟩
          · rintro ⟨u', ⟨hu', hev⟩, rfl⟩
            refine ⟨⟨u', hu', rfl⟩, ?_⟩
            rw [(ih'.1 u').1]; exact hev
        change decide (T.card < 2 * T1.card) = decide (S.card < 2 * S1.card)
        rw [hT_eq, hT1_eq, Finset.card_image_of_injective _ hemb_inj,
          Finset.card_image_of_injective _ hemb_inj]
    · -- Negated wire `2 * a + 1`
      have hlt : 2 * a.1 + 1 < 2 * (F.circ n).width := by omega
      have hmod : (2 * a.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin (F.circ n).width) = a :=
        by ext; dsimp; omega
      have hgl : (F.twinFam.circ n).gateLayer ⟨ℓ, hℓ_t⟩ ⟨2 * a.1 + 1, by omega⟩ =
          dualGateLayer ((F.circ n).gateLayer ⟨ℓ, hℓ_c⟩ a) := by
        dsimp only [twinFam]; simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      have hed : ∀ u : Fin (F.twinFam.circ n).width,
          (F.twinFam.circ n).edge ⟨ℓ, hℓ_t⟩ u ⟨2 * a.1 + 1, by omega⟩ =
            if hu : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1 then
              (F.circ n).edge ⟨ℓ, hℓ_c⟩ ⟨u.1 / 2, by omega⟩ a
            else if u.1 = 2 * (F.circ n).width then
              decide ((F.circ n).gateLayer ⟨ℓ, hℓ_c⟩ a = .maj)
            else false := by
        intro u; dsimp only [twinFam]; simp only [hlt, hmod, ↓reduceDIte, ↓reduceIte, hdiv]
      conv_lhs => rw [LayeredCircuit.evalLayer]
      conv_rhs => rw [LayeredCircuit.evalLayer]
      simp only [hℓ_t, hℓ_c, ↓reduceDIte, hgl, hed]
      rcases (F.circ n).hgateLayer ⟨ℓ, hℓ_c⟩ a with hg | hg | hg <;> rw [hg]
      · -- Dual of `.and` is `.or`
        dsimp only [dualGateLayer]
        have hne : decide (LayeredGateKind.and = LayeredGateKind.maj) = false := by
          simp only [decide_eq_false_iff_not]; intro h; cases h
        simp only [hne]
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_forall]
        constructor
        · rintro ⟨u, hu, hev⟩
          by_cases hc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1
          · simp only [hc.1, hc.2, and_self, ↓reduceDIte] at hu
            let u' : Fin (F.circ n).width := ⟨u.1 / 2, by omega⟩
            have hueq : u = ⟨2 * u'.1 + 1, by omega⟩ := by ext; dsimp [u']; omega
            rw [hueq, (ih'.1 u').2] at hev
            exact ⟨u', hu, by simpa using hev⟩
          · simp only [hc, ↓reduceDIte, ite_self] at hu; cases hu
        · rintro ⟨u', hu', hnot⟩
          refine ⟨⟨2 * u'.1 + 1, by omega⟩, ?_, ?_⟩
          · have hc : 2 * u'.1 + 1 < 2 * (F.circ n).width ∧ (2 * u'.1 + 1) % 2 = 1 := by omega
            have hd : (⟨(2 * u'.1 + 1) / 2, by omega⟩ : Fin (F.circ n).width) = u' :=
              by ext; dsimp; omega
            simp [hc, hd, hu']
          · rw [(ih'.1 u').2]; simpa using hnot
      · -- Dual of `.or` is `.and`
        dsimp only [dualGateLayer]
        have hne : decide (LayeredGateKind.or = LayeredGateKind.maj) = false := by
          simp only [decide_eq_false_iff_not]; intro h; cases h
        simp only [hne]
        rw [Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_exists,
          not_and]
        constructor
        · intro hall u' hu'
          have h1 := hall ⟨2 * u'.1 + 1, by omega⟩ (by
            have hc : 2 * u'.1 + 1 < 2 * (F.circ n).width ∧ (2 * u'.1 + 1) % 2 = 1 := by omega
            have hd : (⟨(2 * u'.1 + 1) / 2, by omega⟩ : Fin (F.circ n).width) = u' :=
              by ext; dsimp; omega
            simp [hc, hd, hu'])
          rw [(ih'.1 u').2] at h1
          simpa using h1
        · intro hall u hu
          by_cases hc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1
          · simp only [hc.1, hc.2, and_self, ↓reduceDIte] at hu
            let u' : Fin (F.circ n).width := ⟨u.1 / 2, by omega⟩
            have hueq : u = ⟨2 * u'.1 + 1, by omega⟩ := by ext; dsimp [u']; omega
            rw [hueq, (ih'.1 u').2]
            have hnot := hall u' hu
            simpa using hnot
          · simp only [hc, ↓reduceDIte, ite_self] at hu; cases hu
      · -- Dual of `.maj` is `.maj` with extra constant-`true` wire `2 * W`
        dsimp only [dualGateLayer]
        simp only [decide_true]
        let S := Finset.univ.filter fun u : Fin (F.circ n).width ↦
          (F.circ n).edge ⟨ℓ, hℓ_c⟩ u a = true
        let S1 := S.filter fun u ↦ (F.circ n).evalLayer x ℓ u = true
        let S0 := S.filter fun u ↦ (F.circ n).evalLayer x ℓ u = false
        let T := Finset.univ.filter fun u : Fin (F.twinFam.circ n).width ↦
          (if hu : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1 then
            (F.circ n).edge ⟨ℓ, hℓ_c⟩ ⟨u.1 / 2, by omega⟩ a
          else if u.1 = 2 * (F.circ n).width then true else false) = true
        let T1 := T.filter fun u ↦ (F.twinFam.circ n).evalLayer x ℓ u = true
        let topW : Fin (F.twinFam.circ n).width := ⟨2 * (F.circ n).width, by omega⟩
        let emb : Fin (F.circ n).width → Fin (F.twinFam.circ n).width :=
          fun u ↦ ⟨2 * u.1 + 1, by omega⟩
        have hemb_inj : Function.Injective emb := by
          intro u₁ u₂ h; ext; have := congrArg Fin.val h; dsimp [emb] at this; omega
        have hnot_mem : topW ∉ S.image emb := by
          intro h; rcases Finset.mem_image.mp h with ⟨u', _, heq⟩
          have := congrArg Fin.val heq; dsimp [emb, topW] at this; omega
        have hnot_mem0 : topW ∉ S0.image emb := by
          intro h; rcases Finset.mem_image.mp h with ⟨u', _, heq⟩
          have := congrArg Fin.val heq; dsimp [emb, topW] at this; omega
        have hT_eq : T = insert topW (S.image emb) := by
          ext u
          simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hu
            by_cases hc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1
            · simp only [hc.1, hc.2, and_self, ↓reduceDIte] at hu
              right; refine ⟨⟨u.1 / 2, by omega⟩, hu, ?_⟩
              ext; dsimp [emb]; omega
            · simp only [eq_false hc, ↓reduceDIte] at hu
              by_cases htop : u.1 = 2 * (F.circ n).width
              · left; ext; exact htop
              · simp [htop] at hu
          · rintro (rfl | ⟨u', hu', rfl⟩)
            · simp [topW]
            · have hc : (emb u').1 < 2 * (F.circ n).width ∧ (emb u').1 % 2 = 1 := by
                dsimp [emb]; omega
              have hd : (⟨(emb u').1 / 2, by omega⟩ : Fin (F.circ n).width) = u' := by
                ext; dsimp [emb]; omega
              simp [hc, hd, hu']
        have hT1_eq : T1 = insert topW (S0.image emb) := by
          ext u
          simp only [T1, S0, hT_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨rfl | ⟨u', hu', rfl⟩, hev⟩
            · exact Or.inl rfl
            · right
              rw [(ih'.1 u').2] at hev
              exact ⟨u', ⟨hu', by simpa using hev⟩, rfl⟩
          · rintro (rfl | ⟨u', ⟨hu', hfalse⟩, rfl⟩)
            · exact ⟨Or.inl rfl, ih'.2⟩
            · refine ⟨Or.inr ⟨u', hu', rfl⟩, ?_⟩
              rw [(ih'.1 u').2, hfalse]; rfl
        have hcard_part : S1.card + S0.card = S.card := by
          have hdisj : Disjoint S1 S0 := by
            rw [Finset.disjoint_left]
            intro u hu1 hu0
            simp only [S1, S0, Finset.mem_filter] at hu1 hu0
            rw [hu1.2] at hu0; cases hu0.2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext u; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
          cases (F.circ n).evalLayer x ℓ u <;> simp
        have hT_card : T.card = S.card + 1 := by
          rw [hT_eq, Finset.card_insert_of_notMem hnot_mem,
            Finset.card_image_of_injective _ hemb_inj]
        have hT1_card : T1.card = S0.card + 1 := by
          rw [hT1_eq, Finset.card_insert_of_notMem hnot_mem0,
            Finset.card_image_of_injective _ hemb_inj]
        change decide (T.card < 2 * T1.card) = !decide (S.card < 2 * S1.card)
        rw [hT_card, hT1_card, Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        omega
    · -- Constant-`true` wire `2 * W`
      rw [LayeredCircuit.evalLayer]
      have hgl : (F.twinFam.circ n).gateLayer ⟨ℓ, hℓ_t⟩ ⟨2 * (F.circ n).width, by omega⟩ =
          .and := by
        dsimp only [twinFam]; simp
      have hed : ∀ u, (F.twinFam.circ n).edge ⟨ℓ, hℓ_t⟩ u ⟨2 * (F.circ n).width, by omega⟩ =
          false := fun u ↦ by dsimp only [twinFam]; simp
      simp [hℓ_t, hgl, hed]

theorem LayeredCircuitFam.twinFam_isPureAC {p : ℕ} (F : LayeredCircuitFam p)
    (hAC : F.IsPureAC) : F.twinFam.IsPureAC := by
  intro n e w
  dsimp only [twinFam]
  split_ifs with hw hpar htop
  · exact hAC n ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩
  · have hne := hAC n ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩
    rcases (F.circ n).hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩ with
      h | h | h
    · rw [h]; intro hc; cases hc
    · rw [h]; intro hc; cases hc
    · exact absurd h hne
  · intro hc; cases hc
  · intro hc; cases hc

theorem LayeredCircuitFam.twinFam_isFOUniform {p : ℕ} (F : LayeredCircuitFam p)
    (hU : F.IsFOUniform) : F.twinFam.IsFOUniform := by
  let Wt : ∀ {k}, ArithTerm k := powAdd2Term F.deg
  let twoWt : ∀ {k}, ArithTerm k := .mul (.const 2) Wt
  obtain ⟨φout, hφout⟩ := hU.outLt
  obtain ⟨φin, hφin⟩ := hU.gate0In
  obtain ⟨φnot, hφnot⟩ := hU.gate0Not
  obtain ⟨φct, hφct⟩ := hU.gate0ConstTrue
  refine
    { outLt := ⟨.ex Wt (.and (.or (.eq (.var 1) (.mul (.const 2) (.var 0)))
          (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))
        (φout.relabel (fun _ ↦ 0))), fun n w ↦ ?_⟩
      gate0In := ⟨.ex Wt (.or
        (.and (.eq (.var 1) (.mul (.const 2) (.var 0)))
          (φin.relabel (Fin.cases 0 (fun _ ↦ 2))))
        (.and (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))
          (φnot.relabel (Fin.cases 0 (fun _ ↦ 2))))), fun n w pos ↦ ?_⟩
      gate0Not := ⟨.ex Wt (.or
        (.and (.eq (.var 1) (.mul (.const 2) (.var 0)))
          (φnot.relabel (Fin.cases 0 (fun _ ↦ 2))))
        (.and (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))
          (φin.relabel (Fin.cases 0 (fun _ ↦ 2))))), fun n w pos ↦ ?_⟩
      gate0ConstTrue := ⟨.or (.eq (.var 0) twoWt)
        (.ex Wt (.or
          (.and (.eq (.var 1) (.mul (.const 2) (.var 0))) (φct.relabel (fun _ ↦ 0)))
          (.and (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))
            (.and (.not (φct.relabel (fun _ ↦ 0)))
              (.and (.not (.ex (.mul (.const p) .nParam)
                  (φin.relabel (Fin.cases 1 (fun _ ↦ 0)))))
                (.not (.ex (.mul (.const p) .nParam)
                  (φnot.relabel (Fin.cases 1 (fun _ ↦ 0)))))))))), fun n w ↦ ?_⟩
      gateLayerIsAnd := fun e ↦ ?_
      gateLayerIsOr := fun e ↦ ?_
      edgeFormula := fun e ↦ ?_ }
  · -- outLt
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, Wt, eval_powAdd2Term, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_decide, Fin.cons_zero, Fin.cons_one]
    rw [← F.hwidth n]
    constructor
    · rintro ⟨a, ha, hpar, hlt⟩
      have ha' := hφout n ⟨a, ha⟩
      have heq : ((Fin.cons a fun _ : Fin 1 ↦ w.1) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) =
          fun _ ↦ a := by funext _; rfl
      rw [heq, ha'] at hlt
      simp only [decide_eq_true_eq] at hlt
      dsimp only [twinFam]; omega
    · intro hlt
      dsimp only [twinFam] at hlt
      have hout := (F.circ n).hout_le
      refine ⟨w.1 / 2, by omega, by omega, ?_⟩
      have heq : ((Fin.cons (w.1 / 2) fun _ : Fin 1 ↦ w.1) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) =
          fun _ ↦ w.1 / 2 := by funext _; rfl
      rw [heq, hφout n ⟨w.1 / 2, by omega⟩]
      simp only [decide_eq_true_eq]; omega
  · -- gate0In
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_decide, Fin.cons_zero, Fin.cons_one,
      Matrix.cons_val_zero]
    rw [← F.hwidth n]
    have hcomp : ∀ a : ℕ,
        (Fin.cons a ![w.1, pos.1] ∘ Fin.cases (0 : Fin 3) fun _ ↦ (2 : Fin 3)) = ![a, pos.1] := by
      intro a; funext i; fin_cases i <;> rfl
    dsimp only [twinFam]
    constructor
    · rintro ⟨a, ha, ⟨h2, hin⟩ | ⟨h2, hnt⟩⟩
      · rw [hcomp, hφin n ⟨a, ha⟩ pos, decide_eq_true_eq] at hin
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 = 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, hin]
      · rw [hcomp, hφnot n ⟨a, ha⟩ pos, decide_eq_true_eq] at hnt
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 ≠ 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, hnt, negGate0]
    · intro h
      split_ifs at h with hw hpar htop
      · refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hcomp, hφin n ⟨w.1 / 2, by omega⟩ pos, decide_eq_true_eq]; exact h
      · refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [hcomp, hφnot n ⟨w.1 / 2, by omega⟩ pos, decide_eq_true_eq]
        rcases (F.circ n).hgate0 ⟨w.1 / 2, by omega⟩ with ⟨k, _, hk | hk⟩ | ⟨v, hv⟩
        · rw [hk] at h; cases h
        · rw [hk] at h ⊢; injection h with h'; rw [h']
        · rw [hv] at h; cases h
  · -- gate0Not
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_decide, Fin.cons_zero, Fin.cons_one,
      Matrix.cons_val_zero]
    rw [← F.hwidth n]
    have hcomp : ∀ a : ℕ,
        (Fin.cons a ![w.1, pos.1] ∘ Fin.cases (0 : Fin 3) fun _ ↦ (2 : Fin 3)) = ![a, pos.1] := by
      intro a; funext i; fin_cases i <;> rfl
    dsimp only [twinFam]
    constructor
    · rintro ⟨a, ha, ⟨h2, hnt⟩ | ⟨h2, hin⟩⟩
      · rw [hcomp, hφnot n ⟨a, ha⟩ pos, decide_eq_true_eq] at hnt
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 = 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, hnt]
      · rw [hcomp, hφin n ⟨a, ha⟩ pos, decide_eq_true_eq] at hin
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 ≠ 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, hin, negGate0]
    · intro h
      split_ifs at h with hw hpar htop
      · refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hcomp, hφnot n ⟨w.1 / 2, by omega⟩ pos, decide_eq_true_eq]; exact h
      · refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [hcomp, hφin n ⟨w.1 / 2, by omega⟩ pos, decide_eq_true_eq]
        rcases (F.circ n).hgate0 ⟨w.1 / 2, by omega⟩ with ⟨k, _, hk | hk⟩ | ⟨v, hv⟩
        · rw [hk] at h ⊢; injection h with h'; rw [h']
        · rw [hk] at h; cases h
        · rw [hv] at h; cases h
  · -- gate0ConstTrue
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, twoWt, Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      Fin.cons_zero, Fin.cons_one]
    rw [← F.hwidth n]
    have hcomp1 : ∀ a : ℕ,
        ((Fin.cons a fun _ : Fin 1 ↦ w.1) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ a := by
      intro a; funext _; rfl
    have hcomp2 : ∀ a k : ℕ,
        (Fin.cons k (Fin.cons a fun _ : Fin 1 ↦ w.1) ∘
          Fin.cases (1 : Fin 3) fun _ ↦ (0 : Fin 3)) = ![a, k] := by
      intro a k; funext i; fin_cases i <;> rfl
    dsimp only [twinFam]
    constructor
    · rintro (htop | ⟨a, ha, ⟨h2, hct⟩ | ⟨h2, hnct, hnin, hnnot⟩⟩)
      · simp [htop]
      · rw [hcomp1, hφct n ⟨a, ha⟩, decide_eq_true_eq] at hct
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 = 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, hct]
      · rw [hcomp1, hφct n ⟨a, ha⟩, decide_eq_false_iff_not] at hnct
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 ≠ 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv]
        rcases (F.circ n).hgate0 ⟨a, ha⟩ with ⟨k, hk, h1 | h2⟩ | ⟨v, hv⟩
        · exfalso; apply hnin; refine ⟨k, hk, ?_⟩
          rw [hcomp2, hφin n ⟨a, ha⟩ ⟨k, hk⟩, decide_eq_true_eq]; exact h1
        · exfalso; apply hnnot; refine ⟨k, hk, ?_⟩
          rw [hcomp2, hφnot n ⟨a, ha⟩ ⟨k, hk⟩, decide_eq_true_eq]; exact h2
        · cases v
          · rw [hv]; rfl
          · exact absurd hv hnct
    · intro h
      split_ifs at h with hw hpar htop
      · right; refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hcomp1, hφct n ⟨w.1 / 2, by omega⟩, decide_eq_true_eq]; exact h
      · right; refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, ?_, ?_, ?_⟩⟩
        · rw [hcomp1, hφct n ⟨w.1 / 2, by omega⟩, decide_eq_false_iff_not]
          intro hct; rw [hct] at h; cases h
        · rintro ⟨k, hk, hin⟩
          rw [hcomp2, hφin n ⟨w.1 / 2, by omega⟩ ⟨k, hk⟩, decide_eq_true_eq] at hin
          rw [hin] at h; cases h
        · rintro ⟨k, hk, hnt⟩
          rw [hcomp2, hφnot n ⟨w.1 / 2, by omega⟩ ⟨k, hk⟩, decide_eq_true_eq] at hnt
          rw [hnt] at h; cases h
      · exact Or.inl htop
      · cases h
  · -- gateLayerIsAnd
    obtain ⟨φa, hφa⟩ := hU.gateLayerIsAnd e
    obtain ⟨φo, hφo⟩ := hU.gateLayerIsOr e
    refine ⟨.or (.eq (.var 0) twoWt) (.ex Wt (.or
      (.and (.eq (.var 1) (.mul (.const 2) (.var 0))) (φa.relabel (fun _ ↦ 0)))
      (.and (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))
        (φo.relabel (fun _ ↦ 0))))), fun n w ↦ ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, twoWt, Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Fin.cons_zero, Fin.cons_one]
    rw [← F.hwidth n]
    have hcomp1 : ∀ a : ℕ,
        ((Fin.cons a fun _ : Fin 1 ↦ w.1) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ a := by
      intro a; funext _; rfl
    dsimp only [twinFam]
    constructor
    · rintro (htop | ⟨a, ha, ⟨h2, ha'⟩ | ⟨h2, ho'⟩⟩)
      · simp [htop]
      · rw [hcomp1, hφa n ⟨a, ha⟩, decide_eq_true_eq] at ha'
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 = 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, ha']
      · rw [hcomp1, hφo n ⟨a, ha⟩, decide_eq_true_eq] at ho'
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 ≠ 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, ho', dualGateLayer]
    · intro h
      split_ifs at h with hw hpar htop
      · right; refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hcomp1, hφa n ⟨w.1 / 2, by omega⟩, decide_eq_true_eq]; exact h
      · right; refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [hcomp1, hφo n ⟨w.1 / 2, by omega⟩, decide_eq_true_eq]
        rcases (F.circ n).hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩ with
          hg | hg | hg
        · rw [hg] at h; cases h
        · exact hg
        · rw [hg] at h; cases h
      · exact Or.inl htop
  · -- gateLayerIsOr
    obtain ⟨φa, hφa⟩ := hU.gateLayerIsAnd e
    obtain ⟨φo, hφo⟩ := hU.gateLayerIsOr e
    refine ⟨.or (.lt twoWt (.var 0)) (.ex Wt (.or
      (.and (.eq (.var 1) (.mul (.const 2) (.var 0))) (φo.relabel (fun _ ↦ 0)))
      (.and (.eq (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))
        (φa.relabel (fun _ ↦ 0))))), fun n w ↦ ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, ArithTerm.eval, twoWt, Wt, eval_powAdd2Term, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Fin.cons_zero, Fin.cons_one]
    rw [← F.hwidth n]
    have hcomp1 : ∀ a : ℕ,
        ((Fin.cons a fun _ : Fin 1 ↦ w.1) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ a := by
      intro a; funext _; rfl
    dsimp only [twinFam]
    constructor
    · rintro (hgt | ⟨a, ha, ⟨h2, ho'⟩ | ⟨h2, ha'⟩⟩)
      · have hnot : ¬(w.1 < 2 * (F.circ n).width) := by omega
        have hne : w.1 ≠ 2 * (F.circ n).width := by omega
        simp [hnot, hne]
      · rw [hcomp1, hφo n ⟨a, ha⟩, decide_eq_true_eq] at ho'
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 = 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, ho']
      · rw [hcomp1, hφa n ⟨a, ha⟩, decide_eq_true_eq] at ha'
        have hlt : w.1 < 2 * (F.circ n).width := by omega
        have hpar : w.1 % 2 ≠ 0 := by omega
        have hdiv : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        simp only [hlt, hpar, ↓reduceDIte, ↓reduceIte, hdiv, ha', dualGateLayer]
    · intro h
      split_ifs at h with hw hpar htop
      · right; refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [hcomp1, hφo n ⟨w.1 / 2, by omega⟩, decide_eq_true_eq]; exact h
      · right; refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [hcomp1, hφa n ⟨w.1 / 2, by omega⟩, decide_eq_true_eq]
        rcases (F.circ n).hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨w.1 / 2, by omega⟩ with
          hg | hg | hg
        · exact hg
        · rw [hg] at h; cases h
        · rw [hg] at h; cases h
      · exact Or.inl (by omega)
  · -- edgeFormula
    obtain ⟨φa, hφa⟩ := hU.gateLayerIsAnd e
    obtain ⟨φo, hφo⟩ := hU.gateLayerIsOr e
    obtain ⟨φe, hφe⟩ := hU.edgeFormula e
    refine ⟨.ex Wt (.or
      (.and (.eq (.var 2) (.mul (.const 2) (.var 0)))
        (.ex Wt (.and (.eq (.var 2) (.mul (.const 2) (.var 0)))
          (φe.relabel (Fin.cases 0 (fun _ ↦ 1))))))
      (.and (.eq (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1)))
        (.or
          (.ex Wt (.and (.eq (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1)))
            (φe.relabel (Fin.cases 0 (fun _ ↦ 1)))))
          (.and (.eq (.var 1) twoWt)
            (.and (.not (φa.relabel (fun _ ↦ 0))) (.not (φo.relabel (fun _ ↦ 0)))))))),
      fun n u w ↦ ?_⟩
    have h2_3 : ∀ b : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) b ![u.1, w.1] 2 = w.1 := fun _ ↦ rfl
    have h2_4 : ∀ a b : ℕ,
        @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u.1, w.1]) 2 = u.1 :=
      fun _ _ ↦ rfl
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
      ArithTerm.eval, twoWt, Wt, eval_powAdd2Term, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq,
      Fin.cons_zero, Fin.cons_one, h2_3, h2_4, Matrix.cons_val_zero]
    rw [← F.hwidth n]
    have hce : ∀ b a : ℕ,
        (Fin.cons a (Fin.cons b ![u.1, w.1]) ∘ Fin.cases (0 : Fin 4) fun _ ↦ (1 : Fin 4)) =
          ![a, b] := by intro b a; funext i; fin_cases i <;> rfl
    have hcb : ∀ b : ℕ,
        (Fin.cons b ![u.1, w.1] ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) = fun _ ↦ b := by
      intro b; funext _; rfl
    dsimp only [twinFam]
    constructor
    · rintro ⟨b, hb, ⟨hw2, a, ha, hu2, hedge⟩ | ⟨hw2, ⟨a, ha, hu2, hedge⟩ | ⟨htop, hna, hno⟩⟩⟩
      · rw [hce, hφe n ⟨a, ha⟩ ⟨b, hb⟩] at hedge
        have hwlt : w.1 < 2 * (F.circ n).width := by omega
        have hwpar : w.1 % 2 = 0 := by omega
        have huc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 0 := by omega
        have hud : (⟨u.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        have hwd : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨b, hb⟩ := by ext; dsimp; omega
        simp [hwlt, hwpar, huc, hud, hwd, hedge]
      · rw [hce, hφe n ⟨a, ha⟩ ⟨b, hb⟩] at hedge
        have hwlt : w.1 < 2 * (F.circ n).width := by omega
        have hwpar : w.1 % 2 ≠ 0 := by omega
        have huc : u.1 < 2 * (F.circ n).width ∧ u.1 % 2 = 1 := by omega
        have hud : (⟨u.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨a, ha⟩ := by ext; dsimp; omega
        have hwd : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨b, hb⟩ := by ext; dsimp; omega
        simp [hwlt, hwpar, huc, hud, hwd, hedge]
      · rw [hcb, hφa n ⟨b, hb⟩, decide_eq_false_iff_not] at hna
        rw [hcb, hφo n ⟨b, hb⟩, decide_eq_false_iff_not] at hno
        have hwlt : w.1 < 2 * (F.circ n).width := by omega
        have hwpar : w.1 % 2 ≠ 0 := by omega
        have hwd : (⟨w.1 / 2, by omega⟩ : Fin (F.circ n).width) = ⟨b, hb⟩ := by ext; dsimp; omega
        rcases (F.circ n).hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨b, hb⟩ with h | h | h
        · exact absurd h hna
        · exact absurd h hno
        · simp [hwlt, hwpar, htop, hwd, h]
    · intro h
      split_ifs at h with hw hpar hu hu' htop
      · refine ⟨w.1 / 2, by omega, Or.inl ⟨by omega, u.1 / 2, by omega, by omega, ?_⟩⟩
        rw [hce, hφe n ⟨u.1 / 2, by omega⟩ ⟨w.1 / 2, by omega⟩]; exact h
      · refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, Or.inl ⟨u.1 / 2, by omega, by omega, ?_⟩⟩⟩
        rw [hce, hφe n ⟨u.1 / 2, by omega⟩ ⟨w.1 / 2, by omega⟩]; exact h
      · simp only [decide_eq_true_eq] at h
        refine ⟨w.1 / 2, by omega, Or.inr ⟨by omega, Or.inr ⟨htop, ?_, ?_⟩⟩⟩
        · rw [hcb, hφa n ⟨w.1 / 2, by omega⟩, h, decide_eq_false_iff_not]; intro hc; cases hc
        · rw [hcb, hφo n ⟨w.1 / 2, by omega⟩, h, decide_eq_false_iff_not]; intro hc; cases hc

/-! ### Core Combinator 3: Complementing Argument 0 (`flipArg0Fam`) -/

/-- Flip input literals `.input pos ↔ .not pos` on block `0` (`pos < n`) of a binary circuit
family `F : LayeredCircuitFam 2`, evaluating `F` on `(2^n - 1 - x, y)` instead of `(x, y)`. -/
@[expose] def LayeredCircuitFam.flipArg0Fam (F : LayeredCircuitFam 2) : LayeredCircuitFam 2 where
  depth := F.depth
  deg := F.deg
  circ n :=
    let C := F.circ n
    { depth := C.depth
      width := C.width
      outWidth := C.outWidth
      hout_le := C.hout_le
      gate0 a :=
        match C.gate0 a with
        | .input pos => if pos < n then .not pos else .input pos
        | .not pos => if pos < n then .input pos else .not pos
        | g => g
      hgate0 a := by
        rcases C.hgate0 a with ⟨pos, hpos, h1 | h2⟩ | ⟨v, hv⟩
        · rw [h1]; dsimp only; split_ifs
          · exact Or.inl ⟨pos, hpos, Or.inr rfl⟩
          · exact Or.inl ⟨pos, hpos, Or.inl rfl⟩
        · rw [h2]; dsimp only; split_ifs
          · exact Or.inl ⟨pos, hpos, Or.inl rfl⟩
          · exact Or.inl ⟨pos, hpos, Or.inr rfl⟩
        · rw [hv]; exact Or.inr ⟨v, rfl⟩
      gateLayer := C.gateLayer
      hgateLayer := C.hgateLayer
      edge := C.edge }
  hdepth n := F.hdepth n
  hwidth n := F.hwidth n

theorem LayeredCircuitFam.flipArg0Fam_evalLayer (F : LayeredCircuitFam 2) (n : ℕ)
    (x y : ℕ) (hx : binLen x ≤ n) (_hy : binLen y ≤ n) (ℓ : ℕ) :
    (F.flipArg0Fam.circ n).evalLayer (encodeArgs n ![x, y]) ℓ =
      (F.circ n).evalLayer (encodeArgs n ![2 ^ n - 1 - x, y]) ℓ := by
  have hbit_comp : ∀ r < n, bitOf (2 ^ n - 1 - x) r = 1 - bitOf x r := by
    have hlt : x < 2 ^ n := binLen_le_iff.mp hx
    have hsum_c : 2 ^ n - 1 - x = ∑ t ∈ Finset.range n, (1 - bitOf x t) * 2 ^ t := by
      have htot : ∑ t ∈ Finset.range n, (1 - bitOf x t) * 2 ^ t +
          ∑ t ∈ Finset.range n, bitOf x t * 2 ^ t = ∑ t ∈ Finset.range n, 2 ^ t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hb := bitOf_le_one x t
        interval_cases bitOf x t <;> simp
      have hgeom : ∑ t ∈ Finset.range n, 2 ^ t = 2 ^ n - 1 := by
        clear hlt hx _hy htot; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
      rw [sum_bitOf_mul_two_pow_of_le hx, hgeom] at htot
      omega
    intro r hr
    rw [hsum_c, LayeredCircuit.bitOf_sum_mul_two_pow n (fun t ↦ 1 - bitOf x t)
      (fun t ↦ by omega)]
    simp [hr]
  funext b
  induction ℓ generalizing b with
  | zero =>
    dsimp only [flipArg0Fam, LayeredCircuit.evalLayer]
    rcases (F.circ n).hgate0 b with ⟨pos, hpos, h1 | h2⟩ | ⟨v, hv⟩
    · rw [h1]; dsimp only
      by_cases hlt : pos < n
      · simp only [hlt, hpos, ↓reduceIte, ↓reduceDIte]
        have he1 : encodeArgs n ![x, y] ⟨pos, hpos⟩ = decide (bitOf x pos = 1) := by
          convert encodeArgs_apply ![x, y] 0 ⟨pos, hlt⟩ using 2
          · ext; simp
          · simp
        have he2 : encodeArgs n ![2 ^ n - 1 - x, y] ⟨pos, hpos⟩ =
            decide (bitOf (2 ^ n - 1 - x) pos = 1) := by
          convert encodeArgs_apply ![2 ^ n - 1 - x, y] 0 ⟨pos, hlt⟩ using 2
          · ext; simp
          · simp
        have hb := bitOf_le_one x pos
        rw [he1, he2, hbit_comp pos hlt, Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        omega
      · simp only [hlt, hpos, ↓reduceIte, ↓reduceDIte]
        have hr : pos - n < n := by omega
        have heq : 1 * n + (pos - n) = pos := by omega
        have he1 : encodeArgs n ![x, y] ⟨pos, hpos⟩ = decide (bitOf y (pos - n) = 1) := by
          convert encodeArgs_apply ![x, y] 1 ⟨pos - n, hr⟩ using 2
          · ext; dsimp; omega
          · simp
        have he2 : encodeArgs n ![2 ^ n - 1 - x, y] ⟨pos, hpos⟩ =
            decide (bitOf y (pos - n) = 1) := by
          convert encodeArgs_apply ![2 ^ n - 1 - x, y] 1 ⟨pos - n, hr⟩ using 2
          · ext; dsimp; omega
          · simp
        rw [he1, he2]
    · rw [h2]; dsimp only
      by_cases hlt : pos < n
      · simp only [hlt, hpos, ↓reduceIte, ↓reduceDIte]
        have he1 : encodeArgs n ![x, y] ⟨pos, hpos⟩ = decide (bitOf x pos = 1) := by
          convert encodeArgs_apply ![x, y] 0 ⟨pos, hlt⟩ using 2
          · ext; simp
          · simp
        have he2 : encodeArgs n ![2 ^ n - 1 - x, y] ⟨pos, hpos⟩ =
            decide (bitOf (2 ^ n - 1 - x) pos = 1) := by
          convert encodeArgs_apply ![2 ^ n - 1 - x, y] 0 ⟨pos, hlt⟩ using 2
          · ext; simp
          · simp
        have hb := bitOf_le_one x pos
        rw [he1, he2, hbit_comp pos hlt, Bool.eq_iff_iff]
        simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        omega
      · simp only [hlt, hpos, ↓reduceIte, ↓reduceDIte]
        have hr : pos - n < n := by omega
        have heq : 1 * n + (pos - n) = pos := by omega
        have he1 : encodeArgs n ![x, y] ⟨pos, hpos⟩ = decide (bitOf y (pos - n) = 1) := by
          convert encodeArgs_apply ![x, y] 1 ⟨pos - n, hr⟩ using 2
          · ext; dsimp; omega
          · simp
        have he2 : encodeArgs n ![2 ^ n - 1 - x, y] ⟨pos, hpos⟩ =
            decide (bitOf y (pos - n) = 1) := by
          convert encodeArgs_apply ![2 ^ n - 1 - x, y] 1 ⟨pos - n, hr⟩ using 2
          · ext; dsimp; omega
          · simp
        rw [he1, he2]
    · rw [hv]
  | succ ℓ ih =>
    dsimp only [LayeredCircuit.evalLayer]
    have hdep : (F.flipArg0Fam.circ n).depth = (F.circ n).depth := rfl
    by_cases hℓ : ℓ < (F.circ n).depth
    · have hℓ' : ℓ < (F.flipArg0Fam.circ n).depth := hℓ
      simp only [hℓ, hℓ', ↓reduceDIte]
      have hgl : (F.flipArg0Fam.circ n).gateLayer ⟨ℓ, hℓ'⟩ b = (F.circ n).gateLayer ⟨ℓ, hℓ⟩ b := rfl
      have hed : ∀ a, (F.flipArg0Fam.circ n).edge ⟨ℓ, hℓ'⟩ a b = (F.circ n).edge ⟨ℓ, hℓ⟩ a b :=
        fun _ ↦ rfl
      rw [hgl]
      rcases (F.circ n).hgateLayer ⟨ℓ, hℓ⟩ b with hg | hg | hg <;> rw [hg]
      · simp only [hed, decide_eq_decide]
        exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by rw [ih a]
      · simp only [hed, decide_eq_decide]
        exact exists_congr fun a ↦ and_congr_right fun _ ↦ by rw [ih a]
      · exact (fun {α : Type} [Fintype α] {p₁ p₂ q₁ q₂ : α → Bool}
            (hp : ∀ a, p₁ a = p₂ a) (hq : ∀ a, q₁ a = q₂ a) ↦ by
          have hp' : p₁ = p₂ := funext hp; have hq' : q₁ = q₂ := funext hq
          subst hp'; subst hq'; rfl :
          ∀ {α : Type} [Fintype α] {p₁ p₂ q₁ q₂ : α → Bool},
            (∀ a, p₁ a = p₂ a) → (∀ a, q₁ a = q₂ a) →
            decide ((Finset.univ.filter fun a ↦ p₁ a = true).card <
              2 * ((Finset.univ.filter fun a ↦ p₁ a = true).filter
                fun a ↦ q₁ a = true).card) =
            decide ((Finset.univ.filter fun a ↦ p₂ a = true).card <
              2 * ((Finset.univ.filter fun a ↦ p₂ a = true).filter
                fun a ↦ q₂ a = true).card)) hed ih
    · have hℓ' : ¬(ℓ < (F.flipArg0Fam.circ n).depth) := hℓ
      simp only [hℓ, hℓ', ↓reduceDIte]

theorem LayeredCircuitFam.flipArg0Fam_isPureAC (F : LayeredCircuitFam 2)
    (hAC : F.IsPureAC) : F.flipArg0Fam.IsPureAC := by
  exact (hAC : F.IsPureAC)

theorem LayeredCircuitFam.flipArg0Fam_isFOUniform (F : LayeredCircuitFam 2)
    (hU : F.IsFOUniform) : F.flipArg0Fam.IsFOUniform := by
  obtain ⟨φin, hφin⟩ := hU.gate0In
  obtain ⟨φnot, hφnot⟩ := hU.gate0Not
  obtain ⟨φct, hφct⟩ := hU.gate0ConstTrue
  refine
    { outLt := hU.outLt
      gate0In := ⟨ArithFormula.iteF (.lt (.var 1) .nParam) φnot φin, fun n a pos ↦ ?_⟩
      gate0Not := ⟨ArithFormula.iteF (.lt (.var 1) .nParam) φin φnot, fun n a pos ↦ ?_⟩
      gate0ConstTrue := ⟨φct, fun n a ↦ ?_⟩
      gateLayerIsAnd := hU.gateLayerIsAnd
      gateLayerIsOr := hU.gateLayerIsOr
      edgeFormula := hU.edgeFormula }
  · simp only [ArithFormula.eval_iteF, ArithFormula.eval_lt, ArithTerm.eval,
      Matrix.cons_val_one]
    rw [hφnot n a pos, hφin n a pos]
    dsimp only [flipArg0Fam]
    rcases (F.circ n).hgate0 a with ⟨k, _, hk | hk⟩ | ⟨v, hv⟩
    · by_cases hp : pos.1 < n <;> by_cases hk' : k < n <;> simp [hk, hp, hk'] <;> omega
    · by_cases hp : pos.1 < n <;> by_cases hk' : k < n <;> simp [hk, hp, hk'] <;> omega
    · by_cases hp : pos.1 < n <;> simp [hv, hp]
  · simp only [ArithFormula.eval_iteF, ArithFormula.eval_lt, ArithTerm.eval,
      Matrix.cons_val_one]
    rw [hφin n a pos, hφnot n a pos]
    dsimp only [flipArg0Fam]
    rcases (F.circ n).hgate0 a with ⟨k, _, hk | hk⟩ | ⟨v, hv⟩
    · by_cases hp : pos.1 < n <;> by_cases hk' : k < n <;> simp [hk, hp, hk'] <;> omega
    · by_cases hp : pos.1 < n <;> by_cases hk' : k < n <;> simp [hk, hp, hk'] <;> omega
    · by_cases hp : pos.1 < n <;> simp [hv, hp]
  · rw [hφct n a]; dsimp only [flipArg0Fam]
    rcases (F.circ n).hgate0 a with ⟨k, _, hk | hk⟩ | ⟨v, hv⟩
    · by_cases hk' : k < n <;> simp [hk, hk']
    · by_cases hk' : k < n <;> simp [hk, hk']
    · simp [hv]

end Papers.lipics_mfcs_2024_10
