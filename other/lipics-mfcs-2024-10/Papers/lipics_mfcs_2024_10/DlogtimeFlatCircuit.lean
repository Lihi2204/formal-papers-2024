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

public import «Papers».lipics_mfcs_2024_10.DlogtimePosFO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expanded Constant-Depth Circuits from `FO(≤, +, ×, BIT)`-Uniformity (`DlogtimeFlatCircuit`)

Constructs the expanded layered circuit family `foToDlogFam allowMaj S` for any
`FO(≤, +, ×, BIT)`-uniform specification `S` of a circuit family `F`, evaluating all `F`-oracle
`ArithFormula` predicates inside `F'` via flattened `DlogQuantFormula` layers and De Morgan twin
circuit simulation. Preserves `IsPureAC` when `allowMaj = false` and preserves `Computes f`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### `FO`-Uniform Specification Bundle -/

/-- Explicit tuple of `ArithFormula` witnesses witnessing `F.IsFOUniform`. -/
structure FOUniformSpec (p depth deg : ℕ) : Type where
  /-- Formula deciding `a < (F.circ n).outWidth`. -/
  outLt : ArithFormula 1
  /-- Formula deciding `(F.circ n).gate0 a = .input pos`. -/
  gate0In : ArithFormula 2
  /-- Formula deciding `(F.circ n).gate0 a = .not pos`. -/
  gate0Not : ArithFormula 2
  /-- Formula deciding `(F.circ n).gate0 a = .const true`. -/
  gate0ConstTrue : ArithFormula 1
  /-- Formulas deciding whether layer-`d` gate `a` is an `AND` gate. -/
  gateLayerIsAnd : Fin depth → ArithFormula 1
  /-- Formulas deciding whether layer-`d` gate `a` is an `OR` gate. -/
  gateLayerIsOr : Fin depth → ArithFormula 1
  /-- Formulas deciding edges `(b, a)` feeding into layer-`d` gate `a`. -/
  edgeFormula : Fin depth → ArithFormula 2

namespace FOUniformSpec

/-- Semantic agreement of an `FOUniformSpec` with a `LayeredCircuitFam p`. -/
@[expose] def Matches {p : ℕ} (F : LayeredCircuitFam p)
    (S : FOUniformSpec p F.depth F.deg) : Prop :=
  (∀ n (a : Fin (F.circ n).width),
    S.outLt.eval n (fun _ ↦ a.1) = decide (a.1 < (F.circ n).outWidth)) ∧
  (∀ n (a : Fin (F.circ n).width) (pos : Fin (p * n)),
    S.gate0In.eval n ![a.1, pos.1] = decide ((F.circ n).gate0 a = .input pos.1)) ∧
  (∀ n (a : Fin (F.circ n).width) (pos : Fin (p * n)),
    S.gate0Not.eval n ![a.1, pos.1] = decide ((F.circ n).gate0 a = .not pos.1)) ∧
  (∀ n (a : Fin (F.circ n).width),
    S.gate0ConstTrue.eval n (fun _ ↦ a.1) = decide ((F.circ n).gate0 a = .const true)) ∧
  (∀ e : Fin F.depth, ∀ n (a : Fin (F.circ n).width),
    (S.gateLayerIsAnd e).eval n (fun _ ↦ a.1) =
      decide ((F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a = .and)) ∧
  (∀ e : Fin F.depth, ∀ n (a : Fin (F.circ n).width),
    (S.gateLayerIsOr e).eval n (fun _ ↦ a.1) =
      decide ((F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a = .or)) ∧
  (∀ e : Fin F.depth, ∀ n (a b : Fin (F.circ n).width),
    (S.edgeFormula e).eval n ![a.1, b.1] =
      (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a b)

theorem exists_of_isFOUniform {p : ℕ} {F : LayeredCircuitFam p} (hU : F.IsFOUniform) :
    ∃ S : FOUniformSpec p F.depth F.deg, S.Matches F := by
  obtain ⟨φ_out, h_out⟩ := hU.outLt
  obtain ⟨φ_in, h_in⟩ := hU.gate0In
  obtain ⟨φ_not, h_not⟩ := hU.gate0Not
  obtain ⟨φ_ct, h_ct⟩ := hU.gate0ConstTrue
  choose φ_and h_and using hU.gateLayerIsAnd
  choose φ_or h_or using hU.gateLayerIsOr
  choose φ_edge h_edge using hU.edgeFormula
  exact ⟨⟨φ_out, φ_in, φ_not, φ_ct, φ_and, φ_or, φ_edge⟩,
    h_out, h_in, h_not, h_ct, h_and, h_or, h_edge⟩

end FOUniformSpec

/-! ### Guarded Arithmetized Circuit Predicates (`5 + 5 * depth` Formulas) -/

/-- Arithmetic term `(n + 2) ^ d` with arity `2`. -/
@[expose] def powAdd2Term2 : ℕ → ArithTerm 2
  | 0 => .const 1
  | d + 1 => .mul (powAdd2Term2 d) (.add .nParam (.const 2))

@[simp] theorem eval_powAdd2Term2 (n d : ℕ) (env : Fin 2 → ℕ) :
    (powAdd2Term2 d).eval n env = (n + 2) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powAdd2Term2, ArithTerm.eval, ih, pow_succ]

/-- `ArithFormula 2` asserting `env i < (n + 2) ^ d`. -/
@[expose] def ltPowAdd2 (i : Fin 2) (d : ℕ) : ArithFormula 2 :=
  .not (.le (powAdd2Term2 d) (.var i))

@[simp] theorem eval_ltPowAdd2 (i : Fin 2) (d n : ℕ) (env : Fin 2 → ℕ) :
    (ltPowAdd2 i d).eval n env = decide (env i < (n + 2) ^ d) := by
  cases Nat.lt_or_ge (env i) ((n + 2) ^ d) with
  | inl h =>
    have h1 : decide ((powAdd2Term2 d).eval n env ≤ (ArithTerm.var i).eval n env) = false := by
      rw [decide_eq_false_iff_not, eval_powAdd2Term2]
      change ¬((n + 2) ^ d ≤ env i); omega
    have h2 : decide (env i < (n + 2) ^ d) = true := decide_eq_true_eq.mpr h
    dsimp only [ltPowAdd2, ArithFormula.eval]
    rw [h1, h2]; rfl
  | inr h =>
    have h1 : decide ((powAdd2Term2 d).eval n env ≤ (ArithTerm.var i).eval n env) = true := by
      rw [decide_eq_true_eq, eval_powAdd2Term2]
      change (n + 2) ^ d ≤ env i; omega
    have h2 : decide (env i < (n + 2) ^ d) = false := decide_eq_false_iff_not.mpr (not_lt.mpr h)
    dsimp only [ltPowAdd2, ArithFormula.eval]
    rw [h1, h2]; rfl

/-- `ArithFormula 2` asserting `env i < p * n`. -/
@[expose] def ltPN (p : ℕ) (i : Fin 2) : ArithFormula 2 :=
  .not (.le (.mul (.const p) .nParam) (.var i))

@[simp] theorem eval_ltPN (p : ℕ) (i : Fin 2) (n : ℕ) (env : Fin 2 → ℕ) :
    (ltPN p i).eval n env = decide (env i < p * n) := by
  cases Nat.lt_or_ge (env i) (p * n) with
  | inl h =>
    have h1 : decide (((ArithTerm.const p).mul .nParam).eval n env ≤
        (ArithTerm.var i).eval n env) = false := by
      rw [decide_eq_false_iff_not]
      change ¬(p * n ≤ env i); omega
    have h2 : decide (env i < p * n) = true := decide_eq_true_eq.mpr h
    dsimp only [ltPN, ArithFormula.eval]
    rw [h1, h2]; rfl
  | inr h =>
    have h1 : decide (((ArithTerm.const p).mul .nParam).eval n env ≤
        (ArithTerm.var i).eval n env) = true := by
      rw [decide_eq_true_eq]
      change p * n ≤ env i; omega
    have h2 : decide (env i < p * n) = false := decide_eq_false_iff_not.mpr (not_lt.mpr h)
    dsimp only [ltPN, ArithFormula.eval]
    rw [h1, h2]; rfl

/-- `ArithFormula 2` asserting `env 1 = 0`. -/
@[expose] def eqVar1Zero : ArithFormula 2 :=
  .eq (.var 1) (.const 0)

@[simp] theorem eval_eqVar1Zero (n : ℕ) (env : Fin 2 → ℕ) :
    eqVar1Zero.eval n env = decide (env 1 = 0) := by
  dsimp only [eqVar1Zero, ArithFormula.eval, ArithTerm.eval]
  exact decide_eq_decide.mpr Iff.rfl

/-- Lift a unary `ArithFormula 1` to `ArithFormula 2` reading `var 0`. -/
@[expose] def liftArith1 (φ : ArithFormula 1) : ArithFormula 2 :=
  φ.relabel (fun _ ↦ 0)

@[simp] theorem eval_liftArith1 (φ : ArithFormula 1) (n : ℕ) (env : Fin 2 → ℕ) :
    (liftArith1 φ).eval n env = φ.eval n (fun _ ↦ env 0) := by
  simp [liftArith1, ArithFormula.eval_relabel]; rfl

namespace FOUniformSpec

/-- Arity-2 `ArithFormula` family indexed by `fId : Fin (5 + 5 * depth)`. -/
@[expose] def rawFormula {p depth deg : ℕ} (S : FOUniformSpec p depth deg) :
    Fin (5 + 5 * depth) → ArithFormula 2
  | ⟨0, _⟩ => .and (ltPowAdd2 0 deg) (.and eqVar1Zero (liftArith1 S.outLt))
  | ⟨1, _⟩ => .and (ltPowAdd2 0 deg) (.and (ltPN p 1) S.gate0In)
  | ⟨2, _⟩ => .and (ltPowAdd2 0 deg) (.and (ltPN p 1) S.gate0Not)
  | ⟨3, _⟩ => .and (ltPowAdd2 0 deg) (.and eqVar1Zero (liftArith1 S.gate0ConstTrue))
  | ⟨4, _⟩ =>
      let hasIn : ArithFormula 2 :=
        .ex (.mul (.const p) .nParam) (S.gate0In.relabel (Fin.cases 1 (fun _ ↦ 0)))
      let hasNot : ArithFormula 2 :=
        .ex (.mul (.const p) .nParam) (S.gate0Not.relabel (Fin.cases 1 (fun _ ↦ 0)))
      .and (ltPowAdd2 0 deg) (.and eqVar1Zero
        (.and (.not hasIn) (.and (.not hasNot) (.not (liftArith1 S.gate0ConstTrue)))))
  | ⟨k + 5, hk⟩ =>
      let e : Fin depth := ⟨k / 5, by omega⟩
      match k % 5 with
      | 0 => .and (ltPowAdd2 0 deg) (.and eqVar1Zero (liftArith1 (S.gateLayerIsAnd e)))
      | 1 => .and (ltPowAdd2 0 deg) (.and eqVar1Zero (liftArith1 (S.gateLayerIsOr e)))
      | 2 => .and (ltPowAdd2 0 deg) (.and eqVar1Zero
          (.and (.not (liftArith1 (S.gateLayerIsAnd e)))
            (.not (liftArith1 (S.gateLayerIsOr e)))))
      | 3 => .and (ltPowAdd2 0 deg) (.and (ltPowAdd2 1 deg) (S.edgeFormula e))
      | _ => .and (ltPowAdd2 0 deg) (.and (ltPowAdd2 1 deg) (S.edgeFormula e))

/-- Whether `fId` represents a negated edge formula `edgeNeg e` (`k % 5 = 4`). -/
@[expose] def isEdgeNeg {p depth deg : ℕ} (_S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) : Bool :=
  if _h : fId.1 < 5 then false else decide ((fId.1 - 5) % 5 = 4)

/-- Base bit-width degree `D0` bounding both `(n + 2)^deg` and `p * n`. -/
@[expose] def baseD0 (p deg : ℕ) : ℕ :=
  max 1 (max deg (binLen p + 1))

theorem baseD0_pos (p deg : ℕ) : 1 ≤ baseD0 p deg := by
  dsimp [baseD0]; omega

theorem deg_le_baseD0 (p deg : ℕ) : deg ≤ baseD0 p deg := by
  dsimp [baseD0]; omega

theorem binLen_p_add_one_le_baseD0 (p deg : ℕ) : binLen p + 1 ≤ baseD0 p deg := by
  dsimp [baseD0]; omega

private theorem pn_lt_pow_baseD0 (p deg n : ℕ) : p * n < (n + 2) ^ baseD0 p deg := by
  calc p * n < (n + 2) ^ (binLen p + 1) := by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hp_lt : p < 2 ^ binLen p := lt_two_pow_binLen p
          have h2_le : 2 ^ binLen p ≤ (n + 2) ^ binLen p :=
            Nat.pow_le_pow_left (by omega) _
          calc p * n < (n + 2) ^ binLen p * n :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hp_lt h2_le) (Nat.pos_of_ne_zero hn)
            _ ≤ (n + 2) ^ binLen p * (n + 2) := Nat.mul_le_mul_left _ (by omega)
            _ = (n + 2) ^ (binLen p + 1) := (pow_succ _ _).symm
    _ ≤ (n + 2) ^ baseD0 p deg :=
        Nat.pow_le_pow_right (by omega) (binLen_p_add_one_le_baseD0 p deg)

theorem pn_lt_two_pow_baseD0 (p deg n : ℕ) :
    p * n < 2 ^ (baseD0 p deg * (binLen n + 2)) :=
  lt_of_lt_of_le (pn_lt_pow_baseD0 p deg n)
    (le_of_lt (pow_add_two_lt_two_pow n (baseD0 p deg) (baseD0_pos p deg)))

theorem pow_deg_lt_two_pow_baseD0 (p deg n : ℕ) :
    (n + 2) ^ deg < 2 ^ (baseD0 p deg * (binLen n + 2)) :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (deg_le_baseD0 p deg))
    (pow_add_two_lt_two_pow n (baseD0 p deg) (baseD0_pos p deg))

/-- Maximum of a list of natural numbers. -/
@[expose] def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {x : ℕ} : ∀ {xs : List ℕ}, x ∈ xs → x ≤ listMax xs
  | [], h => by cases h
  | _ :: _, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_listMax hmem) (le_max_right _ _)

/-- Compilation degree `kDeg` dominating `2 * baseD0` and all `PosFO.maxMult`s. -/
@[expose] def compKDeg {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  let D := 2 * baseD0 p deg
  max D (listMax (List.ofFn fun i : Fin (5 + 5 * depth) ↦
    (compileFormula D (!S.isEdgeNeg i) (S.rawFormula i)).maxMult))

theorem two_baseD0_le_compKDeg {p depth deg : ℕ} (S : FOUniformSpec p depth deg) :
    2 * baseD0 p deg ≤ S.compKDeg :=
  show 2 * baseD0 p deg ≤ S.compKDeg from le_max_left _ _

theorem compKDeg_pos {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : 1 ≤ S.compKDeg := by
  have := baseD0_pos p deg
  have := S.two_baseD0_le_compKDeg
  omega

theorem maxMult_le_compKDeg {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (i : Fin (5 + 5 * depth)) :
    (compileFormula (2 * baseD0 p deg) (!S.isEdgeNeg i) (S.rawFormula i)).maxMult ≤ S.compKDeg := by
  refine le_trans (le_listMax ?_) (le_max_right _ _)
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Compiled `DlogQuantFormula 2` for `fId : Fin (5 + 5 * depth)` with `ltTwoPow`/`geTwoPow`
domain guards. -/
@[expose] def dlogForm {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) : DlogQuantFormula 2 :=
  let D := 2 * baseD0 p deg
  let D0 := baseD0 p deg
  let core := expandPosFO S.compKDeg (compileFormula D (!S.isEdgeNeg fId) (S.rawFormula fId))
  if S.isEdgeNeg fId then
    .or (.leaf (.geTwoPow D0 0)) (.or (.leaf (.geTwoPow D0 1)) core)
  else
    .and (.leaf (.ltTwoPow D0 0)) (.and (.leaf (.ltTwoPow D0 1)) core)

private theorem rawFormula_false_of_ge {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) (n v₀ v₁ : ℕ)
    (hge : 2 ^ (baseD0 p deg * (binLen n + 2)) ≤ v₀ ∨
           2 ^ (baseD0 p deg * (binLen n + 2)) ≤ v₁) :
    (S.rawFormula fId).eval n ![v₀, v₁] = false := by
  have hlt_deg := pow_deg_lt_two_pow_baseD0 p deg n
  have hlt_pn := pn_lt_two_pow_baseD0 p deg n
  have h01 : 0 < 2 ^ (baseD0 p deg * (binLen n + 2)) := Nat.two_pow_pos _
  rcases fId with ⟨id, hid⟩
  match id with
  | 0 =>
    simp only [rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hge with h0 | h1
    · have : ¬(v₀ < (n + 2) ^ deg) := by omega
      simp [this]
    · have : v₁ ≠ 0 := by omega
      simp [this]
  | 1 =>
    simp only [rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_ltPN,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hge with h0 | h1
    · have : ¬(v₀ < (n + 2) ^ deg) := by omega
      simp [this]
    · have : ¬(v₁ < p * n) := by omega
      simp [this]
  | 2 =>
    simp only [rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_ltPN,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hge with h0 | h1
    · have : ¬(v₀ < (n + 2) ^ deg) := by omega
      simp [this]
    · have : ¬(v₁ < p * n) := by omega
      simp [this]
  | 3 =>
    simp only [rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hge with h0 | h1
    · have : ¬(v₀ < (n + 2) ^ deg) := by omega
      simp [this]
    · have : v₁ ≠ 0 := by omega
      simp [this]
  | 4 =>
    simp only [rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hge with h0 | h1
    · have : ¬(v₀ < (n + 2) ^ deg) := by omega
      simp [this]
    · have : v₁ ≠ 0 := by omega
      simp [this]
  | k + 5 =>
    dsimp only [rawFormula]
    rcases hge with h0 | h1
    · have hfalse : (ltPowAdd2 0 deg).eval n ![v₀, v₁] = false := by
        rw [eval_ltPowAdd2, decide_eq_false_iff_not]
        change ¬(v₀ < (n + 2) ^ deg)
        omega
      split <;> simp [ArithFormula.eval_and, hfalse]
    · have hv1_ne : eqVar1Zero.eval n ![v₀, v₁] = false := by
        rw [eval_eqVar1Zero, decide_eq_false_iff_not]
        change v₁ ≠ 0
        omega
      have hv1_lt : (ltPowAdd2 1 deg).eval n ![v₀, v₁] = false := by
        rw [eval_ltPowAdd2, decide_eq_false_iff_not]
        change ¬(v₁ < (n + 2) ^ deg)
        omega
      split <;> simp [ArithFormula.eval_and, hv1_ne, hv1_lt]

theorem dlogForm_eval {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (fm : ℕ)
    (hfm : 52 * S.compKDeg ≤ fm) (fId : Fin (5 + 5 * depth)) (n v₀ v₁ : ℕ) :
    (S.dlogForm fId).eval fm n ![v₀, v₁] =
      if S.isEdgeNeg fId then !((S.rawFormula fId).eval n ![v₀, v₁])
      else (S.rawFormula fId).eval n ![v₀, v₁] := by
  let D := 2 * baseD0 p deg
  let D0 := baseD0 p deg
  have hk : 1 ≤ S.compKDeg := S.compKDeg_pos
  have hmm := S.maxMult_le_compKDeg fId
  by_cases hbound : v₀ < 2 ^ (D0 * (binLen n + 2)) ∧ v₁ < 2 ^ (D0 * (binLen n + 2))
  · have henvD : ∀ i : Fin 2, ![v₀, v₁] i < (n + 2) ^ D := by
      intro i
      have hpow : 2 ^ (D0 * (binLen n + 2)) ≤ (n + 2) ^ D := two_pow_mult_le_pow n D0
      fin_cases i
      · exact lt_of_lt_of_le hbound.1 hpow
      · exact lt_of_lt_of_le hbound.2 hpow
    have henvK : ∀ i : Fin 2, ![v₀, v₁] i < 2 ^ (S.compKDeg * (binLen n + 2)) := by
      intro i
      have h1 : (n + 2) ^ D ≤ (n + 2) ^ S.compKDeg :=
        Nat.pow_le_pow_right (by omega) S.two_baseD0_le_compKDeg
      have h2 := pow_add_two_lt_two_pow n S.compKDeg hk
      exact lt_of_lt_of_le (lt_of_lt_of_le (henvD i) h1) (le_of_lt h2)
    have hcore := expandPosFO_eval S.compKDeg fm n hk hfm
      (compileFormula D (!S.isEdgeNeg fId) (S.rawFormula fId)) hmm ![v₀, v₁] henvK
    have hcomp := compileFormula_eval D n ![v₀, v₁] henvD (!S.isEdgeNeg fId) (S.rawFormula fId)
    dsimp only [dlogForm]
    cases hneg : S.isEdgeNeg fId
    · simp only [Bool.false_eq_true, ↓reduceIte, DlogQuantFormula.eval, DlogLeafOp.eval]
      have h0t : decide (![v₀, v₁] 0 < 2 ^ (D0 * (binLen n + 2))) = true :=
        decide_eq_true_eq.mpr hbound.1
      have h1t : decide (![v₀, v₁] 1 < 2 ^ (D0 * (binLen n + 2))) = true :=
        decide_eq_true_eq.mpr hbound.2
      rw [h0t, h1t, Bool.true_and, Bool.true_and]
      rw [hneg] at hcore hcomp
      rw [hcore, hcomp]
      rfl
    · simp only [↓reduceIte, DlogQuantFormula.eval, DlogLeafOp.eval]
      have h0f : decide (2 ^ (D0 * (binLen n + 2)) ≤ ![v₀, v₁] 0) = false :=
        decide_eq_false_iff_not.mpr (not_le.mpr hbound.1)
      have h1f : decide (2 ^ (D0 * (binLen n + 2)) ≤ ![v₀, v₁] 1) = false :=
        decide_eq_false_iff_not.mpr (not_le.mpr hbound.2)
      rw [h0f, h1f, Bool.false_or, Bool.false_or]
      rw [hneg] at hcore hcomp
      rw [hcore, hcomp]
      rfl
  · have hge : 2 ^ (D0 * (binLen n + 2)) ≤ v₀ ∨ 2 ^ (D0 * (binLen n + 2)) ≤ v₁ := by
      by_cases h0 : v₀ < 2 ^ (D0 * (binLen n + 2))
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hraw := rawFormula_false_of_ge S fId n v₀ v₁ hge
    dsimp only [dlogForm]
    cases hneg : S.isEdgeNeg fId
    · simp only [Bool.false_eq_true, ↓reduceIte, DlogQuantFormula.eval, DlogLeafOp.eval, hraw]
      rcases hge with h0 | h1
      · have h0f : decide (![v₀, v₁] 0 < 2 ^ (D0 * (binLen n + 2))) = false :=
          decide_eq_false_iff_not.mpr (not_lt.mpr h0)
        rw [h0f, Bool.false_and]
      · have h1f : decide (![v₀, v₁] 1 < 2 ^ (D0 * (binLen n + 2))) = false :=
          decide_eq_false_iff_not.mpr (not_lt.mpr h1)
        rw [h1f, Bool.false_and, Bool.and_false]
    · simp only [↓reduceIte, DlogQuantFormula.eval, DlogLeafOp.eval, hraw, Bool.not_false]
      rcases hge with h0 | h1
      · have h0t : decide (2 ^ (D0 * (binLen n + 2)) ≤ ![v₀, v₁] 0) = true :=
          decide_eq_true_eq.mpr h0
        rw [h0t, Bool.true_or]
      · have h1t : decide (2 ^ (D0 * (binLen n + 2)) ≤ ![v₀, v₁] 1) = true :=
          decide_eq_true_eq.mpr h1
        rw [h1t, Bool.true_or, Bool.or_true]

end FOUniformSpec

/-! ### Flattened `DlogQuantFormula` Layer Representation -/

/-- AST node descriptor for flattening a `DlogQuantFormula 2` into circuit layers. -/
inductive FlatKind : Type
  | verum
  | falsum
  | leaf (q : ℕ) (loc : Fin (2 + q) → Bool × ℕ) (op : DlogLeafOp (2 + q))
  | bin (isAnd : Bool) (leftId rightId : ℕ)
  | quant (q : ℕ) (isAll : Bool) (bodyId : ℕ)

/-- Flattened subformula node recording AST height `height` and node operation `kind`. -/
structure FlatNode : Type where
  /-- AST depth (height) of this flattened subformula node. -/
  height : ℕ
  /-- Tag and child-index payload for this flattened subformula node. -/
  kind : FlatKind

/-- Variable slot map at quantifier depth `q` on `lfA` (`useB = false`). -/
@[expose] def dlogSlotLoc (q : ℕ) (i : Fin (2 + q)) : Bool × ℕ :=
  if i.1 < q then (false, 2 + (q - 1 - i.1)) else (false, i.1 - q)

/-- AST height of a `DlogQuantFormula`. -/
@[expose] def qDepth : ∀ {m : ℕ}, DlogQuantFormula m → ℕ
  | _, .leaf _ => 0
  | _, .verum => 0
  | _, .falsum => 0
  | _, .and φ ψ => max (qDepth φ) (qDepth ψ) + 1
  | _, .or φ ψ => max (qDepth φ) (qDepth ψ) + 1
  | _, .ex φ => qDepth φ + 1
  | _, .all φ => qDepth φ + 1

/-- Flatten a `DlogQuantFormula (2 + q)` starting at `baseId` into a list of `FlatNode`s. -/
@[expose] def flattenAux : ∀ (q baseId : ℕ), DlogQuantFormula (2 + q) → List FlatNode
  | _, _, .verum => [⟨0, .verum⟩]
  | _, _, .falsum => [⟨0, .falsum⟩]
  | q, _, .leaf op => [⟨0, .leaf q (dlogSlotLoc q) op⟩]
  | q, baseId, .and φ₁ φ₂ =>
      let l₁ := flattenAux q (baseId + 1) φ₁
      let l₂ := flattenAux q (baseId + 1 + l₁.length) φ₂
      ⟨qDepth (.and φ₁ φ₂), .bin true (baseId + 1) (baseId + 1 + l₁.length)⟩ :: (l₁ ++ l₂)
  | q, baseId, .or φ₁ φ₂ =>
      let l₁ := flattenAux q (baseId + 1) φ₁
      let l₂ := flattenAux q (baseId + 1 + l₁.length) φ₂
      ⟨qDepth (.or φ₁ φ₂), .bin false (baseId + 1) (baseId + 1 + l₁.length)⟩ :: (l₁ ++ l₂)
  | q, baseId, .ex φ₁ =>
      let l₁ := flattenAux (q + 1) (baseId + 1) φ₁
      ⟨qDepth (.ex φ₁), .quant q false (baseId + 1)⟩ :: l₁
  | q, baseId, .all φ₁ =>
      let l₁ := flattenAux (q + 1) (baseId + 1) φ₁
      ⟨qDepth (.all φ₁), .quant q true (baseId + 1)⟩ :: l₁

theorem flattenAux_nonempty (q baseId : ℕ) (φ : DlogQuantFormula (2 + q)) :
    0 < (flattenAux q baseId φ).length := by
  cases φ <;> simp [flattenAux]

theorem flattenAux_head (q baseId : ℕ) (φ : DlogQuantFormula (2 + q)) :
    (flattenAux q baseId φ)[0]'(flattenAux_nonempty q baseId φ) =
      match φ with
      | .verum => ⟨0, .verum⟩
      | .falsum => ⟨0, .falsum⟩
      | .leaf op => ⟨0, .leaf q (dlogSlotLoc q) op⟩
      | .and φ₁ φ₂ =>
          let l₁ := flattenAux q (baseId + 1) φ₁
          ⟨qDepth (.and φ₁ φ₂), .bin true (baseId + 1) (baseId + 1 + l₁.length)⟩
      | .or φ₁ φ₂ =>
          let l₁ := flattenAux q (baseId + 1) φ₁
          ⟨qDepth (.or φ₁ φ₂), .bin false (baseId + 1) (baseId + 1 + l₁.length)⟩
      | .ex φ₁ => ⟨qDepth (.ex φ₁), .quant q false (baseId + 1)⟩
      | .all φ₁ => ⟨qDepth (.all φ₁), .quant q true (baseId + 1)⟩ := by
  cases φ <;> simp [flattenAux]

/-- Helper matching `List.getElem` inside a slice `nodes`. -/
@[expose] def SliceMatches (nodes : List FlatNode)
    (q baseId : ℕ) (φ : DlogQuantFormula (2 + q)) : Prop :=
  let sub := flattenAux q baseId φ
  baseId + sub.length ≤ nodes.length ∧
  ∀ j (hj : j < sub.length) (hlt : baseId + j < nodes.length),
    nodes[baseId + j]'hlt = sub[j]

theorem sliceMatches_self (q : ℕ) (φ : DlogQuantFormula (2 + q)) :
    SliceMatches (flattenAux q 0 φ) q 0 φ := by
  refine ⟨by simp, fun j hj hlt ↦ ?_⟩
  simp

private theorem sliceMatches_bin_unwrap {nodes : List FlatNode} {q baseId : ℕ}
    (isOr : Bool) (φ₁ φ₂ : DlogQuantFormula (2 + q))
    (h : SliceMatches nodes q baseId (if isOr then .or φ₁ φ₂ else .and φ₁ φ₂)) :
    baseId + ((flattenAux q (baseId + 1) φ₁).length +
      (flattenAux q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂).length + 1) ≤
      nodes.length ∧
    ∀ (j : ℕ)
      (hj : j < (flattenAux q (baseId + 1) φ₁).length +
        (flattenAux q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂).length)
      (hlt : baseId + 1 + j < nodes.length),
      nodes[baseId + 1 + j] =
        (flattenAux q (baseId + 1) φ₁ ++
          flattenAux q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂)[j]'
          (by rw [List.length_append]; exact hj) := by
  rcases h with ⟨hlen, hget⟩
  cases isOr
  · rw [ite_eq_right Bool.false_ne_true] at hlen hget
    simp only [flattenAux, List.length_cons, List.length_append] at hlen hget
    refine ⟨hlen, fun j hj hlt ↦ ?_⟩
    have h' := hget (j + 1) (by omega) (by omega)
    simp only [List.getElem_cons_succ] at h'
    convert h' using 2; omega
  · rw [ite_eq_left rfl] at hlen hget
    simp only [flattenAux, List.length_cons, List.length_append] at hlen hget
    refine ⟨hlen, fun j hj hlt ↦ ?_⟩
    have h' := hget (j + 1) (by omega) (by omega)
    simp only [List.getElem_cons_succ] at h'
    convert h' using 2; omega

private theorem sliceMatches_bin_left {nodes : List FlatNode} {q baseId : ℕ}
    (isOr : Bool) {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (if isOr then .or φ₁ φ₂ else .and φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1) φ₁ := by
  obtain ⟨hlen, hget⟩ := sliceMatches_bin_unwrap isOr φ₁ φ₂ h
  refine ⟨by omega, fun j hj hlt ↦ ?_⟩
  have h' := hget j (by omega) hlt
  rwa [List.getElem_append_left hj] at h'

private theorem sliceMatches_bin_right {nodes : List FlatNode} {q baseId : ℕ}
    (isOr : Bool) {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (if isOr then .or φ₁ φ₂ else .and φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂ := by
  obtain ⟨hlen, hget⟩ := sliceMatches_bin_unwrap isOr φ₁ φ₂ h
  set l₁ := flattenAux q (baseId + 1) φ₁
  refine ⟨by dsimp only [l₁] at *; omega, fun j hj hlt ↦ ?_⟩
  have h' := hget (l₁.length + j) (by dsimp only [l₁] at *; omega) (by omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at h'
  simp only [Nat.add_sub_cancel_left] at h'
  convert h' using 2; dsimp only [l₁]; omega

theorem sliceMatches_and_left {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (.and φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1) φ₁ :=
  sliceMatches_bin_left false h

theorem sliceMatches_and_right {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (.and φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂ :=
  sliceMatches_bin_right false h

theorem sliceMatches_or_left {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (.or φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1) φ₁ :=
  sliceMatches_bin_left true h

theorem sliceMatches_or_right {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ φ₂ : DlogQuantFormula (2 + q)}
    (h : SliceMatches nodes q baseId (.or φ₁ φ₂)) :
    SliceMatches nodes q (baseId + 1 + (flattenAux q (baseId + 1) φ₁).length) φ₂ :=
  sliceMatches_bin_right true h

theorem sliceMatches_ex {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ : DlogQuantFormula (2 + (q + 1))}
    (h : SliceMatches nodes q baseId (.ex φ₁)) :
    SliceMatches nodes (q + 1) (baseId + 1) φ₁ := by
  rcases h with ⟨hlen, hget⟩
  dsimp only [SliceMatches] at hlen hget ⊢
  simp only [flattenAux] at hlen hget
  simp only [List.length_cons] at hlen
  refine ⟨by omega, fun j hj hlt ↦ ?_⟩
  have this := hget (j + 1) (by simp only [List.length_cons]; omega) (by omega)
  simp only [List.getElem_cons_succ] at this
  convert this using 2; omega

theorem sliceMatches_all {nodes : List FlatNode} {q baseId : ℕ}
    {φ₁ : DlogQuantFormula (2 + (q + 1))}
    (h : SliceMatches nodes q baseId (.all φ₁)) :
    SliceMatches nodes (q + 1) (baseId + 1) φ₁ := by
  rcases h with ⟨hlen, hget⟩
  dsimp only [SliceMatches] at hlen hget ⊢
  simp only [flattenAux] at hlen hget
  simp only [List.length_cons] at hlen
  refine ⟨by omega, fun j hj hlt ↦ ?_⟩
  have this := hget (j + 1) (by simp only [List.length_cons]; omega) (by omega)
  simp only [List.getElem_cons_succ] at this
  convert this using 2; omega

theorem sliceMatches_get0 {nodes : List FlatNode} {q baseId : ℕ}
    {φ : DlogQuantFormula (2 + q)} (h : SliceMatches nodes q baseId φ) :
    ∃ hlt : baseId < nodes.length,
      nodes[baseId]'hlt =
        (flattenAux q baseId φ)[0]'(flattenAux_nonempty q baseId φ) := by
  have hlt : baseId < nodes.length := by
    have := h.1
    have := flattenAux_nonempty q baseId φ
    omega
  exact ⟨hlt, by simpa using h.2 0 (flattenAux_nonempty q baseId φ) (by simpa using hlt)⟩

theorem flattenAux_bounds :
    ∀ (q baseId : ℕ) (φ : DlogQuantFormula (2 + q)),
      ∀ j (hj : j < (flattenAux q baseId φ).length),
        (flattenAux q baseId φ)[j].height ≤ qDepth φ ∧
        match (flattenAux q baseId φ)[j].kind with
        | .leaf q' _ _ => q' ≤ q + qDepth φ
        | .quant q' _ _ => q' < q + qDepth φ
        | _ => True
  | _, _, .verum, 0, _ => by simp [flattenAux, qDepth]
  | _, _, .verum, _ + 1, hj => by simp [flattenAux] at hj
  | _, _, .falsum, 0, _ => by simp [flattenAux, qDepth]
  | _, _, .falsum, _ + 1, hj => by simp [flattenAux] at hj
  | q, _, .leaf _, 0, _ => by simp [flattenAux, qDepth]
  | _, _, .leaf _, _ + 1, hj => by simp [flattenAux] at hj
  | q, baseId, .and φ₁ φ₂, 0, _ => by simp [flattenAux, qDepth]
  | q, baseId, .and φ₁ φ₂, j' + 1, hj => by
    simp only [flattenAux, List.length_cons, List.length_append] at hj
    set l₁ := flattenAux q (baseId + 1) φ₁
    by_cases hj1 : j' < l₁.length
    · have hget : (flattenAux q baseId (.and φ₁ φ₂))[j' + 1] =
          (flattenAux q (baseId + 1) φ₁)[j']'hj1 := by
        simp only [flattenAux, List.getElem_cons_succ]
        exact List.getElem_append_left (by simpa [l₁] using hj1)
      rw [hget]
      have ih := flattenAux_bounds q (baseId + 1) φ₁ j' hj1
      have hq : qDepth φ₁ ≤ qDepth (.and φ₁ φ₂) := by simp [qDepth]; omega
      refine ⟨le_trans ih.1 hq, ?_⟩
      cases hkind : ((flattenAux q (baseId + 1) φ₁)[j']'hj1).kind <;>
        simp only [hkind] at ih ⊢
      · exact le_trans ih.2 (by omega)
      · exact lt_of_lt_of_le ih.2 (by omega)
    · have hj2 : j' - l₁.length < (flattenAux q (baseId + 1 + l₁.length) φ₂).length := by omega
      have hget : (flattenAux q baseId (.and φ₁ φ₂))[j' + 1] =
          (flattenAux q (baseId + 1 + l₁.length) φ₂)[j' - l₁.length]'hj2 := by
        simp [flattenAux, l₁, List.getElem_append_right (Nat.le_of_not_lt hj1)]
      rw [hget]
      have ih := flattenAux_bounds q (baseId + 1 + l₁.length) φ₂ (j' - l₁.length) hj2
      have hq : qDepth φ₂ ≤ qDepth (.and φ₁ φ₂) := by simp [qDepth]; omega
      refine ⟨le_trans ih.1 hq, ?_⟩
      cases hkind : ((flattenAux q (baseId + 1 + l₁.length) φ₂)[j' - l₁.length]'hj2).kind <;>
        simp only [hkind] at ih ⊢
      · exact le_trans ih.2 (by omega)
      · exact lt_of_lt_of_le ih.2 (by omega)
  | q, baseId, .or φ₁ φ₂, 0, _ => by simp [flattenAux, qDepth]
  | q, baseId, .or φ₁ φ₂, j' + 1, hj => by
    simp only [flattenAux, List.length_cons, List.length_append] at hj
    set l₁ := flattenAux q (baseId + 1) φ₁
    by_cases hj1 : j' < l₁.length
    · have hget : (flattenAux q baseId (.or φ₁ φ₂))[j' + 1] =
          (flattenAux q (baseId + 1) φ₁)[j']'hj1 := by
        simp only [flattenAux, List.getElem_cons_succ]
        exact List.getElem_append_left (by simpa [l₁] using hj1)
      rw [hget]
      have ih := flattenAux_bounds q (baseId + 1) φ₁ j' hj1
      have hq : qDepth φ₁ ≤ qDepth (.or φ₁ φ₂) := by simp [qDepth]; omega
      refine ⟨le_trans ih.1 hq, ?_⟩
      cases hkind : ((flattenAux q (baseId + 1) φ₁)[j']'hj1).kind <;>
        simp only [hkind] at ih ⊢
      · exact le_trans ih.2 (by omega)
      · exact lt_of_lt_of_le ih.2 (by omega)
    · have hj2 : j' - l₁.length < (flattenAux q (baseId + 1 + l₁.length) φ₂).length := by omega
      have hget : (flattenAux q baseId (.or φ₁ φ₂))[j' + 1] =
          (flattenAux q (baseId + 1 + l₁.length) φ₂)[j' - l₁.length]'hj2 := by
        simp [flattenAux, l₁, List.getElem_append_right (Nat.le_of_not_lt hj1)]
      rw [hget]
      have ih := flattenAux_bounds q (baseId + 1 + l₁.length) φ₂ (j' - l₁.length) hj2
      have hq : qDepth φ₂ ≤ qDepth (.or φ₁ φ₂) := by simp [qDepth]; omega
      refine ⟨le_trans ih.1 hq, ?_⟩
      cases hkind : ((flattenAux q (baseId + 1 + l₁.length) φ₂)[j' - l₁.length]'hj2).kind <;>
        simp only [hkind] at ih ⊢
      · exact le_trans ih.2 (by omega)
      · exact lt_of_lt_of_le ih.2 (by omega)
  | q, baseId, .ex φ₁, 0, _ => by simp [flattenAux, qDepth]
  | q, baseId, .ex φ₁, j' + 1, hj => by
    simp only [flattenAux, List.length_cons] at hj
    have ih := flattenAux_bounds (q + 1) (baseId + 1) φ₁ j' (by omega)
    have hq : qDepth φ₁ + 1 = qDepth (.ex φ₁) := rfl
    have hget : (flattenAux q baseId (.ex φ₁))[j' + 1] =
        (flattenAux (q + 1) (baseId + 1) φ₁)[j']'(by omega) := by
      simp [flattenAux]
    rw [hget]
    refine ⟨by omega, ?_⟩
    cases hkind : ((flattenAux (q + 1) (baseId + 1) φ₁)[j']'(by omega)).kind <;>
      simp only [hkind] at ih ⊢
    · omega
    · omega
  | q, baseId, .all φ₁, 0, _ => by simp [flattenAux, qDepth]
  | q, baseId, .all φ₁, j' + 1, hj => by
    simp only [flattenAux, List.length_cons] at hj
    have ih := flattenAux_bounds (q + 1) (baseId + 1) φ₁ j' (by omega)
    have hq : qDepth φ₁ + 1 = qDepth (.all φ₁) := rfl
    have hget : (flattenAux q baseId (.all φ₁))[j' + 1] =
        (flattenAux (q + 1) (baseId + 1) φ₁)[j']'(by omega) := by
      simp [flattenAux]
    rw [hget]
    refine ⟨by omega, ?_⟩
    cases hkind : ((flattenAux (q + 1) (baseId + 1) φ₁)[j']'(by omega)).kind <;>
      simp only [hkind] at ih ⊢
    · omega
    · omega

/-! ### Base-`2^B` Slot Packing Bijection -/

/-- Pack `K` chunks `slots : Fin K → ℕ` of bit-width `B` into a single natural number. -/
@[expose] def packSlots {K : ℕ} (B : ℕ) (slots : Fin K → ℕ) : ℕ :=
  ∑ s : Fin K, slots s * 2 ^ (s.1 * B)

theorem packSlots_lt {K : ℕ} (B : ℕ) (slots : Fin K → ℕ) (hs : ∀ s, slots s < 2 ^ B) :
    packSlots B slots < 2 ^ (K * B) := by
  dsimp only [packSlots]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ s : Fin K, slots s.castSucc * 2 ^ (s.1 * B)) < 2 ^ (K * B) :=
      ih (fun s ↦ slots s.castSucc) (fun s ↦ hs s.castSucc)
    have hlast : slots (Fin.last K) ≤ 2 ^ B - 1 := by have := hs (Fin.last K); omega
    have h1 : slots (Fin.last K) * 2 ^ (K * B) ≤ (2 ^ B - 1) * 2 ^ (K * B) :=
      Nat.mul_le_mul_right _ hlast
    have h2 : (2 ^ B - 1) * 2 ^ (K * B) + 2 ^ (K * B) = 2 ^ ((K + 1) * B) := by
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      calc (2 ^ B - 1) * 2 ^ (K * B) + 2 ^ (K * B)
          = (2 ^ B - 1 + 1) * 2 ^ (K * B) := by ring
        _ = 2 ^ B * 2 ^ (K * B) := by rw [Nat.sub_add_cancel hpos]
        _ = 2 ^ (B + K * B) := (pow_add _ _ _).symm
        _ = 2 ^ ((K + 1) * B) := by ring_nf
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    omega

theorem binChunk_packSlots {K : ℕ} (B : ℕ) (slots : Fin K → ℕ) (hs : ∀ s, slots s < 2 ^ B)
    (k : Fin K) :
    binChunk (packSlots B slots) B k.1 = slots k := by
  dsimp only [binChunk, packSlots]
  have hsplit : (∑ s : Fin K, slots s * 2 ^ (s.1 * B)) =
      (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s.1 < k.1), slots s * 2 ^ (s.1 * B)) +
      (slots k * 2 ^ (k.1 * B) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ k.1 < s.1), slots s * 2 ^ (s.1 * B)) := by
    have hlt := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
      (fun s : Fin K ↦ s.1 < k.1) (fun s ↦ slots s * 2 ^ (s.1 * B))
    rw [← hlt]
    congr 1
    have hge := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun s : Fin K ↦ ¬(s.1 < k.1)))
      (fun s : Fin K ↦ s = k) (fun s ↦ slots s * 2 ^ (s.1 * B))
    have h1 : (Finset.univ.filter (fun s : Fin K ↦ ¬(s.1 < k.1))).filter (fun s ↦ s = k) =
        {k} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨_, h⟩; exact h
      · intro h; subst h; exact ⟨Nat.lt_irrefl _, rfl⟩
    have h2 : (Finset.univ.filter (fun s : Fin K ↦ ¬(s.1 < k.1))).filter (fun s ↦ s ≠ k) =
        Finset.univ.filter (fun s : Fin K ↦ k.1 < s.1) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; exact lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun heq ↦ h2 (Fin.ext heq.symm))
      · intro h; exact ⟨by omega, fun heq ↦ by subst heq; omega⟩
    rw [← hge, h1, h2, Finset.sum_singleton]
  have hlow : (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s.1 < k.1),
      slots s * 2 ^ (s.1 * B)) < 2 ^ (k.1 * B) := by
    let slots' : Fin k.1 → ℕ := fun s ↦ slots ⟨s.1, lt_trans s.2 k.2⟩
    have hpack : (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s.1 < k.1),
        slots s * 2 ^ (s.1 * B)) = packSlots B slots' := by
      dsimp only [packSlots]
      refine Finset.sum_bij (fun s hs ↦ ⟨s.1, (Finset.mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro s₁ _ s₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro b _
        exact ⟨⟨b.1, lt_trans b.2 k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
      · intro s _; rfl
    rw [hpack]
    exact packSlots_lt B slots' (fun s ↦ hs ⟨s.1, lt_trans s.2 k.2⟩)
  have hhi : ∃ Q, (∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ k.1 < s.1),
      slots s * 2 ^ (s.1 * B)) = Q * 2 ^ B * 2 ^ (k.1 * B) := by
    have hdvd : ∀ s ∈ Finset.univ.filter (fun s : Fin K ↦ k.1 < s.1),
        2 ^ B * 2 ^ (k.1 * B) ∣ slots s * 2 ^ (s.1 * B) := by
      intro s hs_mem
      have hk_lt : k.1 < s.1 := (Finset.mem_filter.mp hs_mem).2
      have hexp : (k.1 + 1) * B ≤ s.1 * B := Nat.mul_le_mul_right B hk_lt
      have hpow_dvd : 2 ^ B * 2 ^ (k.1 * B) ∣ 2 ^ (s.1 * B) := by
        rw [← pow_add, show B + k.1 * B = (k.1 + 1) * B by ring]
        exact Nat.pow_dvd_pow 2 hexp
      exact dvd_mul_of_dvd_right hpow_dvd (slots s)
    obtain ⟨Q, hQ⟩ := Finset.dvd_sum hdvd
    exact ⟨Q, by rw [hQ]; ring⟩
  rcases hhi with ⟨Q, hQ⟩
  rw [hsplit, hQ]
  set lo := ∑ s ∈ Finset.univ.filter (fun s : Fin K ↦ s.1 < k.1), slots s * 2 ^ (s.1 * B)
  have hdiv : (lo + (slots k * 2 ^ (k.1 * B) + Q * 2 ^ B * 2 ^ (k.1 * B))) / 2 ^ (k.1 * B) =
      slots k + Q * 2 ^ B := by
    rw [show lo + (slots k * 2 ^ (k.1 * B) + Q * 2 ^ B * 2 ^ (k.1 * B)) =
      lo + (slots k + Q * 2 ^ B) * 2 ^ (k.1 * B) by ring]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hs k)]

theorem packSlots_binChunk {K : ℕ} (B w : ℕ) (hw : w < 2 ^ (K * B)) :
    packSlots B (fun s : Fin K ↦ binChunk w B s.1) = w := by
  dsimp only [packSlots]
  induction K generalizing w with
  | zero => simp at hw; simp [hw]
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    set lo := w % 2 ^ (K * B)
    set hi := w / 2 ^ (K * B)
    have hlo_lt : lo < 2 ^ (K * B) := Nat.mod_lt w (Nat.two_pow_pos _)
    have hhi_lt : hi < 2 ^ B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rw [show (K + 1) * B = B + K * B by ring, pow_add] at hw
      exact hw
    have hw_eq : w = lo + hi * 2 ^ (K * B) := by
      have hdm := Nat.div_add_mod w (2 ^ (K * B))
      change 2 ^ (K * B) * hi + lo = w at hdm
      linarith
    have hchunk_lo : ∀ s : Fin K, binChunk w B s.1 = binChunk lo B s.1 := by
      intro s
      dsimp only [binChunk]
      have hpow : ∃ R, 2 ^ (K * B) = R * 2 ^ B * 2 ^ (s.1 * B) := by
        have h1 : (s.1 + 1) * B ≤ K * B := Nat.mul_le_mul_right B s.2
        obtain ⟨R, hR⟩ := Nat.pow_dvd_pow 2 h1
        refine ⟨R, ?_⟩
        rw [hR, show (s.1 + 1) * B = B + s.1 * B by ring, pow_add]
        ring
      rcases hpow with ⟨R, hR⟩
      conv_lhs => rw [hw_eq, hR]
      rw [show lo + hi * (R * 2 ^ B * 2 ^ (s.1 * B)) =
        lo + (hi * R * 2 ^ B) * 2 ^ (s.1 * B) by ring]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
    have hchunk_hi : binChunk w B K = hi := by
      dsimp only [binChunk]
      rw [Nat.mod_eq_of_lt hhi_lt]
    simp only [Fin.val_castSucc, Fin.val_last, hchunk_hi]
    have ih_lo := ih lo hlo_lt
    have hsum : (∑ s : Fin K, binChunk w B s.1 * 2 ^ (s.1 * B)) = lo := by
      calc (∑ s : Fin K, binChunk w B s.1 * 2 ^ (s.1 * B))
          = ∑ s : Fin K, binChunk lo B s.1 * 2 ^ (s.1 * B) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hchunk_lo s]
        _ = lo := ih_lo
    rw [hsum]; omega

/-! ### Expanded Circuit Family `foToDlogFam` -/

namespace FOUniformSpec

/-- Flat node table for formula `fId` in `S`. -/
@[expose] def flatTable {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) : List FlatNode :=
  flattenAux 0 0 (S.dlogForm fId)

/-- Maximum AST height `H` across all `5 + 5 * depth` compiled formulas. -/
@[expose] def maxFlatHeight {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  listMax (List.ofFn fun fId : Fin (5 + 5 * depth) ↦ qDepth (S.dlogForm fId))

theorem qDepth_le_maxFlatHeight {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) : qDepth (S.dlogForm fId) ≤ S.maxFlatHeight :=
  le_listMax (List.mem_ofFn.mpr ⟨fId, rfl⟩)

/-- Maximum number of flattened nodes across all `5 + 5 * depth` formulas. -/
@[expose] def maxFlatNodes {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  listMax (List.ofFn fun fId : Fin (5 + 5 * depth) ↦ (S.flatTable fId).length)

theorem flatTable_length_le {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) : (S.flatTable fId).length ≤ S.maxFlatNodes :=
  le_listMax (List.mem_ofFn.mpr ⟨fId, rfl⟩)

/-- Chunk bit-width multiplier `fm` guaranteeing `52 * S.compKDeg ≤ fm` and room for all
tag/subformula constants at `n = 0`. -/
@[expose] def expFm {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  max (52 * S.compKDeg) (binLen (S.maxFlatNodes + (5 + 5 * depth) + 30) + 1)

theorem expFm_pos {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : 1 ≤ S.expFm := by
  have := S.compKDeg_pos
  dsimp [expFm]; omega

theorem compKDeg_mul_le_expFm {p depth deg : ℕ} (S : FOUniformSpec p depth deg) :
    52 * S.compKDeg ≤ S.expFm :=
  show 52 * S.compKDeg ≤ S.expFm from le_max_left _ _

theorem const_lt_two_pow_chunkB {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {c : ℕ} (hc : c ≤ S.maxFlatNodes + (5 + 5 * depth) + 30) :
    c < 2 ^ (S.expFm * (binLen n + 2)) := by
  have h1 : c < 2 ^ (binLen (S.maxFlatNodes + (5 + 5 * depth) + 30) + 1) := by
    have hlt := lt_two_pow_binLen (S.maxFlatNodes + (5 + 5 * depth) + 30)
    have hpow : 2 ^ binLen (S.maxFlatNodes + (5 + 5 * depth) + 30) ≤
        2 ^ (binLen (S.maxFlatNodes + (5 + 5 * depth) + 30) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have h2 : binLen (S.maxFlatNodes + (5 + 5 * depth) + 30) + 1 ≤ S.expFm := le_max_right _ _
  have h3 : S.expFm ≤ S.expFm * (binLen n + 2) := Nat.le_mul_of_pos_right _ (by omega)
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (le_trans h2 h3))

/-- Number of `B`-bit slots in every wire of `foToDlogFam`. -/
@[expose] def slotCount {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  5 + S.maxFlatHeight

/-- Slot index storing the current node's boolean subformula value. -/
@[expose] def slotSub {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  2 + S.maxFlatHeight

/-- Slot index storing the target circuit wire/formula output bit. -/
@[expose] def slotF {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  3 + S.maxFlatHeight

/-- Slot index storing the flat-evaluation stage bit. -/
@[expose] def slotStage {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  4 + S.maxFlatHeight

/-- Expanded polynomial degree `deg'` of `foToDlogFam`. -/
@[expose] def expDeg {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  2 * S.slotCount * S.expFm

/-- Expanded circuit depth `depth'` of `foToDlogFam`. -/
@[expose] def expDepth {p depth deg : ℕ} (S : FOUniformSpec p depth deg) : ℕ :=
  S.maxFlatHeight + 2 + 4 * depth + 1

/-- Check that slots `lo .. hi - 1` of `w` (at chunk width `B`) are all `0`. -/
@[expose] def zerosIco (B lo hi w : ℕ) : Bool :=
  decide (∀ s ∈ Finset.Ico lo hi, binChunk w B s = 0)

theorem zerosIco_packSlots {K : ℕ} (B : ℕ) (slots : Fin K → ℕ)
    (hs : ∀ s, slots s < 2 ^ B) (lo hi : ℕ) (hhi : hi ≤ K) :
    zerosIco B lo hi (packSlots B slots) = true ↔
      ∀ s : ℕ, lo ≤ s → s < hi → ∀ (hsk : s < K), slots ⟨s, hsk⟩ = 0 := by
  dsimp only [zerosIco]
  rw [decide_eq_true_eq]
  constructor
  · intro h s hlo hshi hsk
    have hmem : s ∈ Finset.Ico lo hi := Finset.mem_Ico.mpr ⟨hlo, hshi⟩
    have := h s hmem
    rwa [binChunk_packSlots B slots hs ⟨s, hsk⟩] at this
  · intro h s hs_mem
    obtain ⟨hlo, hshi⟩ := Finset.mem_Ico.mp hs_mem
    have hsk : s < K := lt_of_lt_of_le hshi hhi
    simpa [binChunk_packSlots B slots hs ⟨s, hsk⟩] using h s hlo hshi hsk

/-- Layer-0 gate kind of `foToDlogFam` at wire `a` (on `p * n` inputs). -/
@[expose] def expGate0 {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n a : ℕ) :
    LayeredGateKind :=
  let B := S.expFm * (binLen n + 2)
  if a < 2 ^ (S.slotCount * B) then
    let stage := binChunk a B S.slotStage
    let fIdVal := binChunk a B S.slotF
    let subId := binChunk a B S.slotSub
    if stage = 0 then
      if hf : fIdVal < 5 + 5 * depth then
        let tbl := S.flatTable ⟨fIdVal, hf⟩
        if hsub : subId < tbl.length then
          match tbl[subId] with
          | ⟨_, .verum⟩ => .const true
          | ⟨_, .falsum⟩ => .const false
          | ⟨_, .leaf q loc op⟩ =>
              if zerosIco B (2 + q) S.slotSub a then
                .const (op.eval n (fun i ↦ binChunk a B (loc i).2))
              else .const false
          | _ => .const false
        else .const false
      else .const false
    else if stage = 1 then
      if zerosIco B 1 S.slotStage a then
        let pos := binChunk a B 0
        if pos < p * n then .input pos else .const false
      else .const false
    else if stage = 2 then
      if zerosIco B 1 S.slotStage a then
        let pos := binChunk a B 0
        if pos < p * n then .not pos else .const false
      else .const false
    else if stage = 3 then
      if zerosIco B 0 S.slotStage a then .const true else .const false
    else .const false
  else .const false

/-- Internal gate kind of `foToDlogFam` at layer `e` (`< expDepth`) and wire `a`. -/
@[expose] def expGateLayer {p depth deg : ℕ} (allowMaj : Bool) (S : FOUniformSpec p depth deg)
    (n e a : ℕ) : LayeredGateKind :=
  let B := S.expFm * (binLen n + 2)
  let H := S.maxFlatHeight
  if a < 2 ^ (S.slotCount * B) then
    let stage := binChunk a B S.slotStage
    let fIdVal := binChunk a B S.slotF
    let subId := binChunk a B S.slotSub
    if e < H then
      if stage = 0 then
        if hf : fIdVal < 5 + 5 * depth then
          let tbl := S.flatTable ⟨fIdVal, hf⟩
          if hsub : subId < tbl.length then
            let nd := tbl[subId]
            if nd.height = e + 1 then
              match nd.kind with
              | .bin true _ _ => .and
              | .quant _ true _ => .and
              | _ => .or
            else .or
          else .or
        else .or
      else .or
    else if e = H then
      if (stage = 4 ∨ stage = 5 ∨ stage = 6 ∨ stage = 7) ∧ zerosIco B 2 S.slotStage a then
        .and
      else .or
    else if e = H + 1 then
      .or
    else if e < H + 2 + 4 * depth then
      let step := (e - (H + 2)) % 4
      if step = 0 then
        if (stage = 10 ∨ stage = 12) ∧ zerosIco B 2 S.slotStage a then .and else .or
      else if step = 1 then
        if (stage = 15 ∨ stage = 17) ∧ zerosIco B 1 S.slotStage a then .and
        else if allowMaj && (stage = 18 ∨ stage = 19) && zerosIco B 1 S.slotStage a then .maj
        else .or
      else if step = 2 then
        if (stage = 20 ∨ stage = 21 ∨ stage = 22 ∨ stage = 23 ∨
            (allowMaj ∧ (stage = 24 ∨ stage = 25))) ∧ zerosIco B 1 S.slotStage a then .and
        else .or
      else .or
    else
      -- Final output layer `e = H + 2 + 4 * depth`
      if stage = 0 ∧ fIdVal = 0 ∧ subId = 0 ∧ zerosIco B 1 S.slotSub a then .and else .or
  else .or

/-- Check that slots `0 .. hi - 1` of `a` and `b` (at chunk width `B`) agree. -/
@[expose] def eqRange (B hi a b : ℕ) : Bool :=
  decide (∀ s ∈ Finset.range hi, binChunk a B s = binChunk b B s)

theorem eqRange_iff {B hi a b : ℕ} :
    eqRange B hi a b = true ↔ ∀ s < hi, binChunk a B s = binChunk b B s := by
  dsimp only [eqRange]
  rw [decide_eq_true_eq]
  simp [Finset.mem_range]

/-- Whether `a` is an exact passthrough copy of `b` at stage `st` with `zerosIco B lo S.slotStage`.
-/
@[expose] def isPassthroughStage (B slotStage st lo a b : ℕ) : Bool :=
  decide (binChunk a B slotStage = st ∧ binChunk b B slotStage = st) &&
  zerosIco B lo slotStage a && zerosIco B lo slotStage b && eqRange B lo a b

/-- Edge predicate of `foToDlogFam` at layer `e` from wire `a` to wire `b`. -/
@[expose] def expEdge {p depth deg : ℕ} (allowMaj : Bool) (S : FOUniformSpec p depth deg)
    (n e a b : ℕ) : Bool :=
  let B := S.expFm * (binLen n + 2)
  let H := S.maxFlatHeight
  if a < 2 ^ (S.slotCount * B) ∧ b < 2 ^ (S.slotCount * B) then
    let stA := binChunk a B S.slotStage
    let stB := binChunk b B S.slotStage
    let fA := binChunk a B S.slotF
    let fB := binChunk b B S.slotF
    let sA := binChunk a B S.slotSub
    let sB := binChunk b B S.slotSub
    -- Stage 0 and 3 passthrough helper at layers `H .. H + 2 + 4 * depth - 1`
    let stage0Pass :=
      decide (stA = 0 ∧ stB = 0 ∧ fA = fB ∧ fB < 5 + 5 * depth ∧ sA = 0 ∧ sB = 0 ∧
        binChunk a B 0 = binChunk b B 0 ∧ binChunk a B 1 = binChunk b B 1) &&
      zerosIco B 2 S.slotSub a && zerosIco B 2 S.slotSub b
    let stage3Pass := isPassthroughStage B S.slotStage 3 0 a b
    if e < H then
      if stB = 0 then
        if hf : fB < 5 + 5 * depth then
          let tbl := S.flatTable ⟨fB, hf⟩
          if hsB : sB < tbl.length then
            let nd := tbl[sB]
            if nd.height < e + 1 then
              decide (stA = 0 ∧ fA = fB ∧ sA = sB) && eqRange B S.slotSub a b
            else if nd.height = e + 1 then
              match nd.kind with
              | .bin _ lId rId =>
                  decide (stA = 0 ∧ fA = fB ∧ (sA = lId ∨ sA = rId)) &&
                    eqRange B S.slotSub a b
              | .quant q _ bodyId =>
                  decide (stA = 0 ∧ fA = fB ∧ sA = bodyId ∧ binChunk b B (2 + q) = 0) &&
                  eqRange B (2 + q) a b &&
                  zerosIco B (2 + q + 1) S.slotSub a &&
                  zerosIco B (2 + q + 1) S.slotSub b
              | _ => false
            else false
          else false
        else false
      else if stB = 1 then isPassthroughStage B S.slotStage 1 1 a b
      else if stB = 2 then isPassthroughStage B S.slotStage 2 1 a b
      else if stB = 3 then stage3Pass
      else false
    else if e = H then
      stage0Pass || stage3Pass ||
      (zerosIco B 2 S.slotStage b &&
        if stB = 4 then
          (decide (stA = 0 ∧ fA = 1 ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 1 ∧ binChunk a B 0 = binChunk b B 1) && zerosIco B 1 S.slotStage a)
        else if stB = 5 then
          (decide (stA = 0 ∧ fA = 2 ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 2 ∧ binChunk a B 0 = binChunk b B 1) && zerosIco B 1 S.slotStage a)
        else if stB = 6 then
          (decide (stA = 0 ∧ fA = 1 ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 2 ∧ binChunk a B 0 = binChunk b B 1) && zerosIco B 1 S.slotStage a)
        else if stB = 7 then
          (decide (stA = 0 ∧ fA = 2 ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 1 ∧ binChunk a B 0 = binChunk b B 1) && zerosIco B 1 S.slotStage a)
        else false)
    else if e = H + 1 then
      stage0Pass || stage3Pass ||
      (zerosIco B 1 S.slotStage b &&
        if stB = 8 then
          ((decide (stA = 4 ∨ stA = 5) && zerosIco B 2 S.slotStage a) ||
           (decide (stA = 0 ∧ fA = 3 ∧ sA = 0 ∧ binChunk a B 1 = 0) &&
            zerosIco B 2 S.slotSub a)) &&
          decide (binChunk a B 0 = binChunk b B 0)
        else if stB = 9 then
          ((decide (stA = 6 ∨ stA = 7) && zerosIco B 2 S.slotStage a) ||
           (decide (stA = 0 ∧ fA = 4 ∧ sA = 0 ∧ binChunk a B 1 = 0) &&
            zerosIco B 2 S.slotSub a)) &&
          decide (binChunk a B 0 = binChunk b B 0)
        else false)
    else if e < H + 2 + 4 * depth then
      let eF := (e - (H + 2)) / 4
      let step := (e - (H + 2)) % 4
      stage0Pass || stage3Pass ||
      if step = 0 then
        zerosIco B 2 S.slotStage b &&
        if stB = 10 || stB = 12 then
          let fEdge := 5 + 5 * eF + 3
          let stVal := if stB = 10 then 8 else 9
          (decide (stA = 0 ∧ fA = fEdge ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = stVal ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if stB = 11 || stB = 13 then
          let fEdge := 5 + 5 * eF + 4
          let stVal := if stB = 11 then 8 else 9
          (decide (stA = 0 ∧ fA = fEdge ∧ sA = 0 ∧ binChunk a B 0 = binChunk b B 0 ∧
            binChunk a B 1 = binChunk b B 1) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = stVal ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else false
      else if step = 1 then
        zerosIco B 1 S.slotStage b &&
        if stB = 14 then
          decide (stA = 10 ∧ binChunk a B 1 = binChunk b B 0) && zerosIco B 2 S.slotStage a
        else if stB = 15 then
          decide (stA = 11 ∧ binChunk a B 1 = binChunk b B 0) && zerosIco B 2 S.slotStage a
        else if stB = 16 then
          decide (stA = 12 ∧ binChunk a B 1 = binChunk b B 0) && zerosIco B 2 S.slotStage a
        else if stB = 17 then
          decide (stA = 13 ∧ binChunk a B 1 = binChunk b B 0) && zerosIco B 2 S.slotStage a
        else if allowMaj && stB = 18 then
          decide ((stA = 10 ∨ stA = 11) ∧ binChunk a B 1 = binChunk b B 0) &&
            zerosIco B 2 S.slotStage a
        else if allowMaj && stB = 19 then
          (decide ((stA = 12 ∨ stA = 13) ∧ binChunk a B 1 = binChunk b B 0) &&
            zerosIco B 2 S.slotStage a) ||
          (decide (stA = 3) && zerosIco B 0 S.slotStage a)
        else false
      else if step = 2 then
        zerosIco B 1 S.slotStage b &&
        if stB = 20 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF + 1 ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 14 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if stB = 21 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 15 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if stB = 22 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF + 1 ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 17 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if stB = 23 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 16 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if allowMaj && stB = 24 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF + 2 ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 18 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else if allowMaj && stB = 25 then
          (decide (stA = 0 ∧ fA = 5 + 5 * eF + 2 ∧ sA = 0 ∧ binChunk a B 1 = 0 ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 2 S.slotSub a) ||
          (decide (stA = 19 ∧ binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a)
        else false
      else
        zerosIco B 1 S.slotStage b &&
        if stB = 8 then
          decide ((stA = 20 ∨ stA = 21 ∨ (allowMaj ∧ stA = 24)) ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a
        else if stB = 9 then
          decide ((stA = 22 ∨ stA = 23 ∨ (allowMaj ∧ stA = 25)) ∧
            binChunk a B 0 = binChunk b B 0) && zerosIco B 1 S.slotStage a
        else false
    else
      -- Final output layer: `(stage = 0, fId = 0, subId = 0, slot0 = t, zeros 1..slotSub)`
      if stB = 0 ∧ fB = 0 ∧ sB = 0 ∧ zerosIco B 1 S.slotSub b then
        ((decide (stA = 8) && zerosIco B 1 S.slotStage a) ||
         (decide (stA = 0 ∧ fA = 0 ∧ sA = 0 ∧ binChunk a B 1 = 0) &&
          zerosIco B 2 S.slotSub a)) &&
        decide (binChunk a B 0 = binChunk b B 0)
      else false
  else false

theorem expGate0_spec {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n a : ℕ) :
    (∃ pos < p * n, S.expGate0 n a = .input pos ∨ S.expGate0 n a = .not pos) ∨
      ∃ val, S.expGate0 n a = .const val := by
  dsimp only [expGate0]
  by_cases hlt : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0
    · simp only [h0, ↓reduceIte]
      by_cases hf : binChunk a (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth
      · simp only [hf, ↓reduceDIte]
        by_cases hsub : binChunk a (S.expFm * (binLen n + 2)) S.slotSub <
            (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩).length
        · simp only [hsub, ↓reduceDIte]
          rcases (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩)[
              binChunk a (S.expFm * (binLen n + 2)) S.slotSub] with ⟨h, k⟩
          cases k with
          | verum => exact Or.inr ⟨true, rfl⟩
          | falsum => exact Or.inr ⟨false, rfl⟩
          | leaf q loc op =>
            dsimp only
            by_cases hz : zerosIco (S.expFm * (binLen n + 2)) (2 + q) S.slotSub a = true
            · simp [hz]
            · simp [hz]
          | bin _ _ _ => exact Or.inr ⟨false, rfl⟩
          | quant _ _ _ => exact Or.inr ⟨false, rfl⟩
        · simp only [hsub, ↓reduceDIte]; exact Or.inr ⟨false, rfl⟩
      · simp only [hf, ↓reduceDIte]; exact Or.inr ⟨false, rfl⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 1
      · simp only [h1, ↓reduceIte]
        by_cases hz : zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a = true
        · simp only [hz, ↓reduceIte]
          by_cases hpos : binChunk a (S.expFm * (binLen n + 2)) 0 < p * n
          · simp only [hpos, ↓reduceIte]; exact Or.inl ⟨_, hpos, Or.inl rfl⟩
          · simp only [hpos, ↓reduceIte]; exact Or.inr ⟨false, rfl⟩
        · simp only [hz]; exact Or.inr ⟨false, rfl⟩
      · simp only [h1, ↓reduceIte]
        by_cases h2 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 2
        · simp only [h2, ↓reduceIte]
          by_cases hz : zerosIco (S.expFm * (binLen n + 2)) 1 S.slotStage a = true
          · simp only [hz, ↓reduceIte]
            by_cases hpos : binChunk a (S.expFm * (binLen n + 2)) 0 < p * n
            · simp only [hpos, ↓reduceIte]; exact Or.inl ⟨_, hpos, Or.inr rfl⟩
            · simp only [hpos, ↓reduceIte]; exact Or.inr ⟨false, rfl⟩
          · simp only [hz]; exact Or.inr ⟨false, rfl⟩
        · simp only [h2, ↓reduceIte]
          by_cases h3 : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 3
          · simp only [h3, ↓reduceIte]
            by_cases hz : zerosIco (S.expFm * (binLen n + 2)) 0 S.slotStage a = true <;>
              simp [hz]
          · simp only [h3, ↓reduceIte]; exact Or.inr ⟨false, rfl⟩
  · simp only [hlt, ↓reduceIte]; exact Or.inr ⟨false, rfl⟩

theorem expGateLayer_spec {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n e a : ℕ) :
    (S.expGateLayer allowMaj n e a = .and ∨
      S.expGateLayer allowMaj n e a = .or ∨
      S.expGateLayer allowMaj n e a = .maj) ∧
    (allowMaj = false → S.expGateLayer allowMaj n e a ≠ .maj) := by
  dsimp only [expGateLayer]
  by_cases hlt : a < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
  · simp only [hlt, ↓reduceIte]
    by_cases he : e < S.maxFlatHeight
    · simp only [he, ↓reduceIte]
      by_cases hst : binChunk a (S.expFm * (binLen n + 2)) S.slotStage = 0
      · simp only [hst, ↓reduceIte]
        by_cases hf : binChunk a (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth
        · simp only [hf, ↓reduceDIte]
          by_cases hsub : binChunk a (S.expFm * (binLen n + 2)) S.slotSub <
              (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩).length
          · simp only [hsub, ↓reduceDIte]
            by_cases hh : (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩)[
                binChunk a (S.expFm * (binLen n + 2)) S.slotSub].height = e + 1
            · simp only [hh, ↓reduceIte]
              rcases (S.flatTable ⟨binChunk a (S.expFm * (binLen n + 2)) S.slotF, hf⟩)[
                  binChunk a (S.expFm * (binLen n + 2)) S.slotSub] with ⟨h, k⟩
              cases k with
              | bin isAnd _ _ => cases isAnd <;> simp
              | quant _ isAll _ => cases isAll <;> simp
              | _ => simp
            · simp [hh]
          · simp [hsub]
        · simp [hf]
      · simp [hst]
    · simp only [he, ↓reduceIte]
      split_ifs <;> simp_all
  · simp [hlt]

/-- Expanded layered circuit family `foToDlogFam allowMaj S` constructed from `S`. -/
@[expose] def foToDlogFam {p depth deg : ℕ} (allowMaj : Bool) (S : FOUniformSpec p depth deg) :
    LayeredCircuitFam p where
  depth := S.expDepth
  deg := S.expDeg
  circ n :=
    { depth := S.expDepth
      width := (n + 2) ^ S.expDeg
      outWidth := 2 ^ (baseD0 p deg * (binLen n + 2))
      hout_le := by
        have h1 : baseD0 p deg ≤ S.slotCount * S.expFm := by
          have hfm : 1 ≤ S.expFm := S.expFm_pos
          have hd0 : baseD0 p deg ≤ S.compKDeg := by
            have := S.two_baseD0_le_compKDeg; omega
          have hcf : S.compKDeg ≤ S.expFm := by
            have := S.compKDeg_mul_le_expFm; omega
          have hsc : 1 ≤ S.slotCount := by dsimp [slotCount]; omega
          calc baseD0 p deg ≤ S.expFm := le_trans hd0 hcf
            _ ≤ S.slotCount * S.expFm := Nat.le_mul_of_pos_left _ hsc
        have h2 : 2 ^ (baseD0 p deg * (binLen n + 2)) ≤
            2 ^ (S.slotCount * S.expFm * (binLen n + 2)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h1)
        dsimp only [expDeg]
        rw [mul_assoc 2 S.slotCount S.expFm]
        exact le_trans h2 (two_pow_mult_le_pow n (S.slotCount * S.expFm))
      gate0 a := S.expGate0 n a.1
      hgate0 a := expGate0_spec S n a.1
      gateLayer e a := S.expGateLayer allowMaj n e.1 a.1
      hgateLayer e a := (expGateLayer_spec allowMaj S n e.1 a.1).1
      edge e a b := S.expEdge allowMaj n e.1 a.1 b.1 }
  hdepth _ := rfl
  hwidth _ := rfl

theorem foToDlogFam_isPureAC {p depth deg : ℕ} (S : FOUniformSpec p depth deg) :
    (S.foToDlogFam false).IsPureAC :=
  fun n e a ↦ (expGateLayer_spec false S n e.1 a.1).2 rfl

end FOUniformSpec

end Papers.lipics_mfcs_2024_10
