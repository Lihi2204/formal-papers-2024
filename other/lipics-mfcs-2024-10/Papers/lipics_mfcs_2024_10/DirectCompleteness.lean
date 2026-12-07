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
public import «Papers».lipics_mfcs_2024_10.DlogtimeToFO

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Completeness of `ACDL_C` and `TCDL_C` (Section 3.4, Remark 27, Props 28 & 31, Lemma 29)

This module formalizes Section 3.4 of Antonelli, Durand, and Kontinen (MFCS 2024):
1. The circuit-oracle family `circOfFamily F` (Section 3.4.1 / 3.4.2) encoding output masks,
   layer-0 input/negation/constant predicates, layer gate-type predicates, and layer-to-layer
   adjacency predicates of a `LayeredCircuitFam`.
2. **Remark 27** (`inA0_of_mem_circOfFamily`, `inACDL_of_inACDLWith_foUniform`,
   `inTCDLStar_of_inTCDLWith_foUniform`): when `F` is `FO(≤, +, ×, BIT)`-uniform, every function
   in `circOfFamily F` lies in `A₀`, so `ACDL_C = ACDL` and `TCDL_C = TCDL*`.
3. **Lemma 29** (`inODEAlg_boundedMin`): bounded minimization over `{i ≤ B(x) : h(i, x) ▷ j}`
   for `▷ ∈ {<, ≤, >, ≥, =}` (with explicit default `0` on empty domain) in `ACDL_C` / `TCDL_C`.
4. **Proposition 28** (`inACDLWith_of_computes`) and **Proposition 31**
   (`inTCDLWith_of_computes`): direct completeness of `ACDL_C` for non-uniform `FAC⁰` and of
   `TCDL_C` for non-uniform `FTC⁰`.
5. Immediate uniform inclusions `InFAC0 ⊆ InACDL = InA0 = InACDL1` and
   `InFTC0 ⊆ InTCDLStar = InTC0 = InTCDL = InTCDL1Star`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Polynomial-Bound Witnesses and Argument-Sum Majorant -/

/-- Arithmetic term `(n + 2) ^ d` with no free variables. -/
@[expose] def powAdd2Term0 : ℕ → ArithTerm 0
  | 0 => .const 1
  | d + 1 => .mul (powAdd2Term0 d) (.add .nParam (.const 2))

@[simp] theorem eval_powAdd2Term0 (n d : ℕ) (env : Fin 0 → ℕ) :
    (powAdd2Term0 d).eval n env = (n + 2) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powAdd2Term0, ArithTerm.eval, ih, pow_succ]

/-- Word witness `α((ℓ(x) + 2)^d)` whose binary length is `(ℓ(x) + 2)^d`. -/
@[expose] def widthWitness (d x : ℕ) : ℕ := alpha ((binLen x + 2) ^ d)

@[simp] theorem binLen_widthWitness (d x : ℕ) : binLen (widthWitness d x) = (binLen x + 2) ^ d :=
  binLen_alpha _

theorem inA0_widthWitness (d : ℕ) : InA0 (fun v : Fin 1 → ℕ ↦ widthWitness d (v 0)) := by
  have h := (inA0_arithTerm_len (fun v : Fin 1 → ℕ ↦ v 0) (.proj 1 0)
    finZeroElim (fun i ↦ i.elim0) (powAdd2Term0 d)).1
  convert h using 1
  funext v
  simp [widthWitness]

/-- Word witness `α(p * ℓ(x) + (ℓ(x) + 2)^d)` bounding both input positions and gate indices. -/
@[expose] def boundWitness (p d x : ℕ) : ℕ := alpha (p * binLen x + (binLen x + 2) ^ d)

@[simp] theorem binLen_boundWitness (p d x : ℕ) :
    binLen (boundWitness p d x) = p * binLen x + (binLen x + 2) ^ d :=
  binLen_alpha _

theorem inA0_boundWitness (p d : ℕ) : InA0 (fun v : Fin 1 → ℕ ↦ boundWitness p d (v 0)) := by
  have h := (inA0_arithTerm_len (fun v : Fin 1 → ℕ ↦ v 0) (.proj 1 0)
    finZeroElim (fun i ↦ i.elim0) (.add (.mul (.const p) .nParam) (powAdd2Term0 d))).1
  convert h using 1
  funext v
  simp [boundWitness, ArithTerm.eval]

/-- Sum of all `p` arguments `∑ i : Fin p, v i`, dominating every coordinate `v i`. -/
@[expose] def argSum (p : ℕ) (v : Fin p → ℕ) : ℕ := ∑ i : Fin p, v i

theorem le_argSum {p : ℕ} (v : Fin p → ℕ) (i : Fin p) : v i ≤ argSum p v :=
  Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem binLen_le_binLen_argSum {p : ℕ} (v : Fin p → ℕ) (i : Fin p) :
    binLen (v i) ≤ binLen (argSum p v) :=
  binLen_mono (le_argSum v i)

theorem inODEAlg_argSum {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} (p : ℕ) :
    InODEAlg hasMul mode extra (argSum p) := by
  induction p with
  | zero =>
    have heq : argSum 0 = fun _ ↦ 0 := by funext _; simp [argSum]
    rw [heq]; exact .constZero 0
  | succ p ih =>
    have htail : InODEAlg hasMul mode extra (fun v : Fin (p + 1) → ℕ ↦ argSum p (Fin.tail v)) :=
      InODEAlg.comp (gs := fun i v ↦ v i.succ) ih (fun i ↦ .proj (p + 1) i.succ)
    have heq : argSum (p + 1) = fun v ↦ v 0 + argSum p (Fin.tail v) := by
      funext v; simp [argSum, Fin.sum_univ_succ, Fin.tail]
    rw [heq]
    exact inODEAlg_of_bin .add (.proj (p + 1) 0) htail

/-- Eliminate extra oracle functions from `InODEAlg` once every oracle belongs to the target
algebra. -/
theorem inODEAlg_elim_extra {hasMul : Bool} {mode : ODEMode}
    {e₁ e₂ : ∀ p, Set ((Fin p → ℕ) → ℕ)}
    (he : ∀ {q} {g : (Fin q → ℕ) → ℕ}, g ∈ e₁ q → InODEAlg hasMul mode e₂ g)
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
  | extraFn h => exact he h
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | ode1 hm _ _ hh ihg ihh => exact .ode1 hm ihg ihh hh
  | ode2 hm _ _ _ hh hk ihg ihk ihh => exact .ode2 hm ihg ihk ihh hh hk
  | ode2Star hm _ _ _ hh ihg ihk ihh => exact .ode2Star hm ihg ihk ihh hh
  | ode1Star hm _ _ _ hh hk ihg ihh ihk => exact .ode1Star hm ihg ihh ihk hh hk
  | ode3 _ ihg => exact .ode3 ihg

/-! ### Circuit Oracle Predicates `circ_C` (Sections 3.4.1 and 3.4.2) and Remark 27 -/

/-- Characteristic function for `a < (F.circ (binLen nW)).outWidth`. -/
@[expose] def circOutLt {p : ℕ} (F : LayeredCircuitFam p) : (Fin 2 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if v 1 < (F.circ n).width ∧ v 1 < (F.circ n).outWidth then 1 else 0

/-- Characteristic function for `(F.circ (binLen nW)).gate0 a = .input pos` (`L_0^{in}`). -/
@[expose] def circGate0In {p : ℕ} (F : LayeredCircuitFam p) : (Fin 3 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if h : v 1 < (F.circ n).width then
      if v 2 < p * n ∧ (F.circ n).gate0 ⟨v 1, h⟩ = .input (v 2) then 1 else 0
    else 0

/-- Characteristic function for `(F.circ (binLen nW)).gate0 a = .not pos` (`L_0^¬`). -/
@[expose] def circGate0Not {p : ℕ} (F : LayeredCircuitFam p) : (Fin 3 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if h : v 1 < (F.circ n).width then
      if v 2 < p * n ∧ (F.circ n).gate0 ⟨v 1, h⟩ = .not (v 2) then 1 else 0
    else 0

/-- Characteristic function for `(F.circ (binLen nW)).gate0 a = .const true`. -/
@[expose] def circGate0ConstTrue {p : ℕ} (F : LayeredCircuitFam p) : (Fin 2 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if h : v 1 < (F.circ n).width then
      if (F.circ n).gate0 ⟨v 1, h⟩ = .const true then 1 else 0
    else 0

/-- Characteristic function for `(F.circ (binLen nW)).gateLayer e a = .and`. -/
@[expose] def circGateLayerAnd {p : ℕ} (F : LayeredCircuitFam p) (e : Fin F.depth) :
    (Fin 2 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if h : v 1 < (F.circ n).width then
      if (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v 1, h⟩ = .and then 1 else 0
    else 0

/-- Characteristic function for `(F.circ (binLen nW)).gateLayer e a = .or`. -/
@[expose] def circGateLayerOr {p : ℕ} (F : LayeredCircuitFam p) (e : Fin F.depth) :
    (Fin 2 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if h : v 1 < (F.circ n).width then
      if (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v 1, h⟩ = .or then 1 else 0
    else 0

/-- Characteristic function for `(F.circ (binLen nW)).edge e a b = true` (`C`). -/
@[expose] def circEdge {p : ℕ} (F : LayeredCircuitFam p) (e : Fin F.depth) :
    (Fin 3 → ℕ) → ℕ :=
  fun v ↦
    let n := binLen (v 0)
    if ha : v 1 < (F.circ n).width then
      if hb : v 2 < (F.circ n).width then
        if (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v 1, ha⟩ ⟨v 2, hb⟩ = true then 1 else 0
      else 0
    else 0

/-- The circuit-oracle set `circ_C` associated with a layered circuit family `F`
(Sections 3.4.1 and 3.4.2). -/
inductive MemCircOfFamily {p : ℕ} (F : LayeredCircuitFam p) :
    ∀ {q : ℕ}, ((Fin q → ℕ) → ℕ) → Prop
  | outLt : MemCircOfFamily F (circOutLt F)
  | gate0In : MemCircOfFamily F (circGate0In F)
  | gate0Not : MemCircOfFamily F (circGate0Not F)
  | gate0ConstTrue : MemCircOfFamily F (circGate0ConstTrue F)
  | gateLayerAnd (e : Fin F.depth) : MemCircOfFamily F (circGateLayerAnd F e)
  | gateLayerOr (e : Fin F.depth) : MemCircOfFamily F (circGateLayerOr F e)
  | edge (e : Fin F.depth) : MemCircOfFamily F (circEdge F e)

/-- The circuit-oracle family `circ_C` formatted as `∀ q, Set ((Fin q → ℕ) → ℕ)`. -/
@[expose] def circOfFamily {p : ℕ} (F : LayeredCircuitFam p) :
    ∀ q : ℕ, Set ((Fin q → ℕ) → ℕ) :=
  fun q ↦ {f | @MemCircOfFamily p F q f}

theorem inODEAlg_comp_cons {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p q : ℕ}
    {g : (Fin (p + 1) → ℕ) → ℕ} {h0 : (Fin q → ℕ) → ℕ} {hs : Fin p → (Fin q → ℕ) → ℕ}
    (hg : InODEAlg hasMul mode extra g)
    (hh0 : InODEAlg hasMul mode extra h0)
    (hhs : ∀ i, InODEAlg hasMul mode extra (hs i)) :
    InODEAlg hasMul mode extra (fun z ↦ g (Fin.cons (h0 z) (fun i ↦ hs i z))) := by
  convert InODEAlg.comp (gs := Fin.cons h0 hs) hg (Fin.cases hh0 hhs) using 1
  funext z; congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private theorem inA0_and_guard {q : ℕ} {P Q : (Fin q → ℕ) → Prop} [DecidablePred P]
    [DecidablePred Q]
    (hP : InA0 (fun v ↦ if P v then 1 else 0))
    (hQ : InA0 (fun v ↦ if Q v then 1 else 0)) :
    InA0 (fun v ↦ if P v ∧ Q v then 1 else 0) := by
  have heq : (fun v ↦ if P v ∧ Q v then 1 else 0) =
      fun v ↦ if sgNat (if P v then 1 else 0) = 1 ∧ sgNat (if Q v then 1 else 0) = 1
        then 1 else 0 := by
    funext v
    by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq, sgNat]
  rw [heq]
  exact inCloteAlg_of_and01 hP hQ

private theorem inA0_of_formula1_guarded {p : ℕ} (F : LayeredCircuitFam p)
    (φ : ArithFormula 1) (P : ℕ → ℕ → Prop) [∀ n, DecidablePred (P n)]
    (hφ : ∀ n (a : Fin (F.circ n).width), φ.eval n (fun _ ↦ a.1) = decide (P n a.1)) :
    InA0 (fun v : Fin 2 → ℕ ↦
      if v 1 < (F.circ (binLen (v 0))).width ∧ P (binLen (v 0)) (v 1) then 1 else 0) := by
  let W_B : (Fin 2 → ℕ) → ℕ := fun v ↦ widthWitness F.deg (v 0)
  have hWB : InA0 W_B := inCloteAlg_of_un (inA0_widthWitness F.deg) (.proj 2 0)
  let B : (Fin 2 → ℕ) → ℕ := fun v ↦ binLen (W_B v)
  have hB : InA0 B := inCloteAlg_of_binLen hWB
  let aClamp : (Fin 2 → ℕ) → ℕ := fun v ↦ min (v 1) (B v)
  have haClamp : InA0 aClamp := by
    have heq : aClamp = fun v ↦
        if (if v 1 ≤ B v then 1 else 0) = 0 then B v else v 1 := by
      funext v; dsimp only [aClamp]
      by_cases h : v 1 ≤ B v
      · simp [h]
      · have hle : B v ≤ v 1 := by omega
        simp [h, min_eq_right hle]
    rw [heq]
    exact inCloteAlg_of_if
      (inCloteAlg_of_inACDL (inODEAlg_of_leNat (inACDL_of_inA0 (.proj 2 1)) (inACDL_of_inA0 hB)))
      hB (.proj 2 1)
  have hlt : InA0 (fun v : Fin 2 → ℕ ↦ if v 1 < B v then 1 else 0) :=
    inCloteAlg_of_inACDL (inODEAlg_of_ltNat (inACDL_of_inA0 (.proj 2 1)) (inACDL_of_inA0 hB))
  have hform : InA0 (fun v : Fin 2 → ℕ ↦
      if φ.eval (binLen (v 0)) (fun _ ↦ aClamp v) = true then 1 else 0) :=
    arithFormula_inA0_of_le φ (fun v ↦ v 0) W_B (.proj 2 0) hWB
      (fun _ ↦ aClamp) (fun _ ↦ haClamp) (fun _ v ↦ min_le_right _ _)
  have hand := inA0_and_guard hlt hform
  convert hand using 1
  funext v
  have hBeq : B v = (F.circ (binLen (v 0))).width := by
    dsimp only [B, W_B]; rw [binLen_widthWitness, F.hwidth]
  rw [hBeq]
  by_cases ha : v 1 < (F.circ (binLen (v 0))).width
  · have hcl : aClamp v = v 1 := by
      dsimp only [aClamp]; rw [hBeq, min_eq_left (le_of_lt ha)]
    rw [hcl, hφ (binLen (v 0)) ⟨v 1, ha⟩]
    simp [ha]
  · simp [ha]

private theorem inA0_of_formula2_guarded {p : ℕ} (F : LayeredCircuitFam p)
    (φ : ArithFormula 2) (bound2 : ℕ → ℕ)
    (hbound2_le : ∀ n, bound2 n ≤ p * n + (n + 2) ^ F.deg)
    (hbound2_A0 : InA0 (fun v : Fin 3 → ℕ ↦ bound2 (binLen (v 0))))
    (P : ℕ → ℕ → ℕ → Prop) [∀ n a, DecidablePred (P n a)]
    (hφ : ∀ n (a : Fin (F.circ n).width) (b : Fin (bound2 n)),
      φ.eval n ![a.1, b.1] = decide (P n a.1 b.1)) :
    InA0 (fun v : Fin 3 → ℕ ↦
      if (v 1 < (F.circ (binLen (v 0))).width ∧ v 2 < bound2 (binLen (v 0))) ∧
          P (binLen (v 0)) (v 1) (v 2)
      then 1 else 0) := by
  let W_B : (Fin 3 → ℕ) → ℕ := fun v ↦ boundWitness p F.deg (v 0)
  have hWB : InA0 W_B := inCloteAlg_of_un (inA0_boundWitness p F.deg) (.proj 3 0)
  let B : (Fin 3 → ℕ) → ℕ := fun v ↦ binLen (W_B v)
  have hB : InA0 B := inCloteAlg_of_binLen hWB
  let W_w : (Fin 3 → ℕ) → ℕ := fun v ↦ widthWitness F.deg (v 0)
  have hWw : InA0 W_w := inCloteAlg_of_un (inA0_widthWitness F.deg) (.proj 3 0)
  let Bw : (Fin 3 → ℕ) → ℕ := fun v ↦ binLen (W_w v)
  have hBw : InA0 Bw := inCloteAlg_of_binLen hWw
  have hclamp : ∀ f : (Fin 3 → ℕ) → ℕ, InA0 f → InA0 (fun v ↦ min (f v) (B v)) := by
    intro f hf
    have heq : (fun v ↦ min (f v) (B v)) = fun v ↦
        if (if f v ≤ B v then 1 else 0) = 0 then B v else f v := by
      funext v
      by_cases h : f v ≤ B v
      · simp [h]
      · have hle : B v ≤ f v := by omega
        simp [h, min_eq_right hle]
    rw [heq]
    exact inCloteAlg_of_if
      (inCloteAlg_of_inACDL (inODEAlg_of_leNat (inACDL_of_inA0 hf) (inACDL_of_inA0 hB)))
      hB hf
  let aC : (Fin 3 → ℕ) → ℕ := fun v ↦ min (v 1) (B v)
  let bC : (Fin 3 → ℕ) → ℕ := fun v ↦ min (v 2) (B v)
  have haC : InA0 aC := hclamp (fun v ↦ v 1) (.proj 3 1)
  have hbC : InA0 bC := hclamp (fun v ↦ v 2) (.proj 3 2)
  let env : Fin 2 → (Fin 3 → ℕ) → ℕ := Fin.cons aC (Fin.cons bC finZeroElim)
  have henv : ∀ i, InA0 (env i) := fun i ↦ by
    fin_cases i
    · exact haC
    · exact hbC
  have hle : ∀ i v, env i v ≤ binLen (W_B v) := fun i v ↦ by
    fin_cases i
    · exact min_le_right _ _
    · exact min_le_right _ _
  have hform := arithFormula_inA0_of_le φ (fun v ↦ v 0) W_B (.proj 3 0) hWB env henv hle
  have hlt1 : InA0 (fun v : Fin 3 → ℕ ↦ if v 1 < Bw v then 1 else 0) :=
    inCloteAlg_of_inACDL (inODEAlg_of_ltNat (inACDL_of_inA0 (.proj 3 1)) (inACDL_of_inA0 hBw))
  have hlt2 : InA0 (fun v : Fin 3 → ℕ ↦ if v 2 < bound2 (binLen (v 0)) then 1 else 0) :=
    inCloteAlg_of_inACDL
      (inODEAlg_of_ltNat (inACDL_of_inA0 (.proj 3 2)) (inACDL_of_inA0 hbound2_A0))
  have hand := inA0_and_guard (inA0_and_guard hlt1 hlt2) hform
  convert hand using 1
  funext v
  have hBweq : Bw v = (F.circ (binLen (v 0))).width := by
    dsimp only [Bw, W_w]; rw [binLen_widthWitness, F.hwidth]
  have hBeq : B v = p * binLen (v 0) + (binLen (v 0) + 2) ^ F.deg := by
    dsimp only [B, W_B]; rw [binLen_boundWitness]
  rw [hBweq]
  by_cases ha : v 1 < (F.circ (binLen (v 0))).width
  · by_cases hb : v 2 < bound2 (binLen (v 0))
    · have haB : v 1 ≤ B v := by
        rw [hBeq]; have hw := F.hwidth (binLen (v 0)); omega
      have hbB : v 2 ≤ B v := by
        rw [hBeq]; have h2 := hbound2_le (binLen (v 0)); omega
      have hvec : (fun i : Fin 2 ↦ env i v) = ![v 1, v 2] := by
        funext i; fin_cases i
        · simp [env, aC, min_eq_left haB]
        · simp [env, bC, min_eq_left hbB]
      rw [hvec, hφ (binLen (v 0)) ⟨v 1, ha⟩ ⟨v 2, hb⟩]
      simp [ha, hb]
    · simp [ha, hb]
  · simp [ha]

/-- **Remark 27 (first part)**: if a circuit family `F` is `FO(≤, +, ×, BIT)`-uniform, then
every circuit-oracle function `g ∈ circOfFamily F` belongs to Clote's algebra `A₀`. -/
theorem inA0_of_mem_circOfFamily {p : ℕ} {F : LayeredCircuitFam p} (hU : F.IsFOUniform)
    {q : ℕ} {g : (Fin q → ℕ) → ℕ} (hg : g ∈ circOfFamily F q) : InA0 g := by
  have hg' : MemCircOfFamily F g := hg
  cases hg' with
  | outLt =>
    obtain ⟨φ, hφ⟩ := hU.outLt
    exact inA0_of_formula1_guarded F φ (fun n a ↦ a < (F.circ n).outWidth) hφ
  | gate0In =>
    obtain ⟨φ, hφ⟩ := hU.gate0In
    have hpn : InA0 (fun v : Fin 3 → ℕ ↦ p * binLen (v 0)) := by
      have h := (inA0_arithTerm_len (fun v : Fin 3 → ℕ ↦ v 0) (.proj 3 0)
        finZeroElim (fun i ↦ i.elim0) (.mul (.const p) .nParam)).2
      convert h using 1
      funext v; rfl
    have hres := inA0_of_formula2_guarded F φ (fun n ↦ p * n) (fun _ ↦ Nat.le_add_right _ _)
      hpn (fun n a pos ↦ ∃ h : a < (F.circ n).width, (F.circ n).gate0 ⟨a, h⟩ = .input pos)
      (fun n a pos ↦ by rw [hφ n a pos]; simp [a.2])
    convert hres using 1
    funext v; dsimp only [circGate0In]; by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;>
      simp [ha]
  | gate0Not =>
    obtain ⟨φ, hφ⟩ := hU.gate0Not
    have hpn : InA0 (fun v : Fin 3 → ℕ ↦ p * binLen (v 0)) := by
      have h := (inA0_arithTerm_len (fun v : Fin 3 → ℕ ↦ v 0) (.proj 3 0)
        finZeroElim (fun i ↦ i.elim0) (.mul (.const p) .nParam)).2
      convert h using 1
      funext v; rfl
    have hres := inA0_of_formula2_guarded F φ (fun n ↦ p * n) (fun _ ↦ Nat.le_add_right _ _)
      hpn (fun n a pos ↦ ∃ h : a < (F.circ n).width, (F.circ n).gate0 ⟨a, h⟩ = .not pos)
      (fun n a pos ↦ by rw [hφ n a pos]; simp [a.2])
    convert hres using 1
    funext v; dsimp only [circGate0Not]; by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;>
      simp [ha]
  | gate0ConstTrue =>
    obtain ⟨φ, hφ⟩ := hU.gate0ConstTrue
    have hres := inA0_of_formula1_guarded F φ
      (fun n a ↦ ∃ h : a < (F.circ n).width, (F.circ n).gate0 ⟨a, h⟩ = .const true)
      (fun n a ↦ by rw [hφ n a]; simp [a.2])
    convert hres using 1
    funext v; dsimp only [circGate0ConstTrue]; by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;>
      simp [ha]
  | gateLayerAnd e =>
    obtain ⟨φ, hφ⟩ := hU.gateLayerIsAnd e
    have hres := inA0_of_formula1_guarded F φ
      (fun n a ↦ ∃ h : a < (F.circ n).width,
        (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨a, h⟩ = .and)
      (fun n a ↦ by rw [hφ n a]; simp [a.2])
    convert hres using 1
    funext v; dsimp only [circGateLayerAnd]; by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;>
      simp [ha]
  | gateLayerOr e =>
    obtain ⟨φ, hφ⟩ := hU.gateLayerIsOr e
    have hres := inA0_of_formula1_guarded F φ
      (fun n a ↦ ∃ h : a < (F.circ n).width,
        (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨a, h⟩ = .or)
      (fun n a ↦ by rw [hφ n a]; simp [a.2])
    convert hres using 1
    funext v; dsimp only [circGateLayerOr]; by_cases ha : v 1 < (F.circ (binLen (v 0))).width <;>
      simp [ha]
  | edge e =>
    obtain ⟨φ, hφ⟩ := hU.edgeFormula e
    have hW_A0 : InA0 (fun v : Fin 3 → ℕ ↦ (F.circ (binLen (v 0))).width) := by
      have h := inCloteAlg_of_binLen (inCloteAlg_of_un (inA0_widthWitness F.deg) (.proj 3 0))
      convert h using 1
      funext v; rw [binLen_widthWitness, F.hwidth]
    have hres := inA0_of_formula2_guarded F φ (fun n ↦ (F.circ n).width)
      (fun n ↦ by rw [F.hwidth n]; exact Nat.le_add_left _ _) hW_A0
      (fun n a b ↦ ∃ (ha : a < (F.circ n).width) (hb : b < (F.circ n).width),
        (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨a, ha⟩ ⟨b, hb⟩ = true)
      (fun n a b ↦ by rw [hφ n a b]; simp [a.2, b.2])
    convert hres using 1
    funext v; dsimp only [circEdge]
    by_cases ha : v 1 < (F.circ (binLen (v 0))).width
    · by_cases hb : v 2 < (F.circ (binLen (v 0))).width <;> simp [ha, hb]
    · simp [ha]

/-- **Remark 27 (`ACDL_C = ACDL` for uniform `F`)**. -/
theorem inACDL_of_inACDLWith_foUniform {p : ℕ} {F : LayeredCircuitFam p} (hU : F.IsFOUniform)
    {q : ℕ} {f : (Fin q → ℕ) → ℕ} (hf : InACDLWith (circOfFamily F) f) : InACDL f :=
  inODEAlg_elim_extra (fun hg ↦ inODEAlg_of_inA0 (inA0_of_mem_circOfFamily hU hg)) hf

/-- **Remark 27 (`TCDL_C = TCDL*` for uniform `F`)**. -/
theorem inTCDLStar_of_inTCDLWith_foUniform {p : ℕ} {F : LayeredCircuitFam p} (hU : F.IsFOUniform)
    {q : ℕ} {f : (Fin q → ℕ) → ℕ} (hf : InTCDLWith (circOfFamily F) f) : InTCDLStar f :=
  inODEAlg_elim_extra (fun hg ↦ inODEAlg_of_inA0 (inA0_of_mem_circOfFamily hU hg)) hf

/-! ### Lemma 29: Bounded Minimization in `ACDL_C` / `TCDL_C` -/

/-- Comparison operator `▷ ∈ {<, ≤, >, ≥, =}` for Lemma 29. -/
inductive BoundedCmpOp : Type
  | lt | le | gt | ge | eq
  deriving DecidableEq

/-- Evaluate `BoundedCmpOp`. -/
@[expose] def BoundedCmpOp.eval : BoundedCmpOp → ℕ → ℕ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a
  | .eq, a, b => a = b

instance (op : BoundedCmpOp) (a b : ℕ) : Decidable (op.eval a b) := by
  cases op <;> dsimp [BoundedCmpOp.eval] <;> infer_instance

/-- Bounded minimum `min_{i < B} {g(i, x) : h(i, x) ▷ j}` with explicit default `0` when the
filtered set `{i < B : h(i, x) ▷ j}` is empty (Lemma 29). -/
@[expose] noncomputable def boundedMin {p : ℕ} (B : (Fin p → ℕ) → ℕ)
    (g h : (Fin (p + 1) → ℕ) → ℕ) (op : BoundedCmpOp) (j : ℕ) (x : Fin p → ℕ) : ℕ :=
  let S := (Finset.range (B x)).filter (fun i ↦ op.eval (h (Fin.cons i x)) j)
  if hne : S.Nonempty then
    (S.image (fun i ↦ g (Fin.cons i x))).min' (hne.image _)
  else 0

theorem inODEAlg_of_boundedCmp {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ} (op : BoundedCmpOp)
    {a b : (Fin p → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode extra a) (hb : InODEAlg hasMul mode extra b) :
    InODEAlg hasMul mode extra (fun x ↦ if op.eval (a x) (b x) then 1 else 0) := by
  cases op with
  | lt => exact inODEAlg_of_ltNat ha hb
  | le => exact inODEAlg_of_leNat ha hb
  | gt => exact inODEAlg_of_ltNat hb ha
  | ge => exact inODEAlg_of_leNat hb ha
  | eq => exact inODEAlg_of_eqNat ha hb

/-- Universal bounded quantification `∀ i < binLen (W x), sg(P i x) = 1` in `InODEAlg`. -/
theorem inODEAlg_forall_lt_binLen {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ}
    (W : (Fin p → ℕ) → ℕ) (P : ℕ → (Fin p → ℕ) → ℕ)
    (hW : InODEAlg hasMul mode extra W)
    (hP : InODEAlg hasMul mode extra (fun w : Fin (p + 1) → ℕ ↦ P (binLen (w 0)) (Fin.tail w))) :
    InODEAlg hasMul mode extra
      (fun x ↦ if ∀ i < binLen (W x), sgNat (P i x) = 1 then 1 else 0) := by
  let negP : ℕ → (Fin p → ℕ) → ℕ := fun i x ↦ cosgNat (P i x)
  have hnegP : InODEAlg hasMul mode extra
      (fun w : Fin (p + 1) → ℕ ↦ negP (binLen (w 0)) (Fin.tail w)) :=
    inODEAlg_of_bin .sub (.constOne (p + 1)) (inODEAlg_of_un .sg hP)
  have hex := inODEAlg_exists_lt_binLen W negP hW hnegP
  have hres := inODEAlg_of_bin .sub (.constOne p) (inODEAlg_of_un .sg hex)
  convert hres using 1
  funext x
  by_cases hall : ∀ i < binLen (W x), sgNat (P i x) = 1
  · have hno : ¬∃ i < binLen (W x), sgNat (negP i x) = 1 := by
      rintro ⟨i, hi, hsg⟩
      have h1 := hall i hi
      dsimp only [negP, cosgNat] at hsg
      rw [h1] at hsg; simp [sgNat] at hsg
    simp only [eq_true hall, eq_false hno, ↓reduceIte]; rfl
  · push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hyes : ∃ i < binLen (W x), sgNat (negP i x) = 1 := by
      refine ⟨i, hi, ?_⟩
      dsimp only [negP, cosgNat]
      have h0 : sgNat (P i x) = 0 := by
        dsimp only [sgNat] at hne ⊢; split_ifs at hne ⊢ <;> omega
      rw [h0]; rfl
    have hnot : ¬∀ i < binLen (W x), sgNat (P i x) = 1 := fun h ↦ hne (h i hi)
    simp only [eq_false hnot, eq_true hyes, ↓reduceIte]; rfl

private theorem binLen_le_self_aux (n : ℕ) : binLen n ≤ n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have h1 : 1 ≤ binLen n := binLen_pos_iff.mpr hpos
    have h2 := two_pow_pred_le_of_pos hpos
    have hpow : ∀ k, k < 2 ^ k := fun k ↦ Nat.lt_two_pow_self
    have hlt := hpow (binLen n - 1)
    omega

/-- **Lemma 29**: for any `W` in `InODEAlg` (e.g. `W(x) = α(ℓ(x₁)^k + 1)`), any `g, h` in
`InODEAlg`, any `op ∈ {<, ≤, >, ≥, =}`, and any `j : ℕ`, the bounded minimum
`min_{i < binLen (W x)} {g(i, x) : h(i, x) ▷ j}` (with default `0` on empty domain) belongs
to `InODEAlg` (hence to `ACDL_C` and `TCDL_C`). -/
theorem inODEAlg_boundedMin {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} {p : ℕ}
    (W : (Fin p → ℕ) → ℕ) (g h : (Fin (p + 1) → ℕ) → ℕ)
    (op : BoundedCmpOp) (j : ℕ)
    (hW : InODEAlg hasMul mode extra W)
    (hg : InODEAlg hasMul mode extra g)
    (hh : InODEAlg hasMul mode extra h) :
    InODEAlg hasMul mode extra (boundedMin (fun x ↦ binLen (W x)) g h op j) := by
  have hAnd : InODEAlg hasMul mode extra
      (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) :=
    inODEAlg_of_inA0 inCloteAlg_and01
  let mkAnd : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      InODEAlg hasMul mode extra a → InODEAlg hasMul mode extra b →
      InODEAlg hasMul mode extra (fun v ↦ if sgNat (a v) = 1 ∧ sgNat (b v) = 1 then 1 else 0) :=
    fun ha hb ↦ inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0)
      hAnd ha hb
  -- `P(i, x) = 1 ↔ h(i, x) ▷ j`
  let P : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ if op.eval (h w) j then 1 else 0
  have hP : InODEAlg hasMul mode extra P :=
    inODEAlg_of_boundedCmp op hh (inODEAlg_const (p + 1) j)
  -- `isMinIdx(i, x) = 1 ↔ P(i, x) = 1 ∧ ∀ i' < binLen (W x), P(i', x) = 1 → g(i, x) ≤ g(i', x)`
  let isMinIdx : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
    if P w = 1 ∧
        ∀ i' < binLen (W (Fin.tail w)),
          P (Fin.cons i' (Fin.tail w)) = 1 → g w ≤ g (Fin.cons i' (Fin.tail w))
    then 1 else 0
  have hisMinIdx : InODEAlg hasMul mode extra isMinIdx := by
    let cond_i' : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun i' w ↦
      if P (Fin.cons i' (Fin.tail w)) = 0 then 1
      else if g w ≤ g (Fin.cons i' (Fin.tail w)) then 1 else 0
    have hcond : InODEAlg hasMul mode extra
        (fun z : Fin (p + 2) → ℕ ↦ cond_i' (binLen (z 0)) (Fin.tail z)) := by
      let gi' : (Fin (p + 2) → ℕ) → ℕ :=
        fun z ↦ g (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))
      have hgi' : InODEAlg hasMul mode extra gi' :=
        inODEAlg_comp_cons hg (inODEAlg_of_un .binLen (.proj (p + 2) 0))
          (fun i ↦ .proj (p + 2) i.succ.succ)
      let Pi' : (Fin (p + 2) → ℕ) → ℕ :=
        fun z ↦ P (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))
      have hPi' : InODEAlg hasMul mode extra Pi' :=
        inODEAlg_comp_cons hP (inODEAlg_of_un .binLen (.proj (p + 2) 0))
          (fun i ↦ .proj (p + 2) i.succ.succ)
      let gw : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ g (Fin.tail z)
      have hgw : InODEAlg hasMul mode extra gw :=
        InODEAlg.comp (gs := fun i z ↦ z i.succ) hg (fun i ↦ .proj (p + 2) i.succ)
      exact inODEAlg_of_if hPi' (.constOne (p + 2)) (inODEAlg_of_leNat hgw hgi')
    have hWtail : InODEAlg hasMul mode extra (fun w : Fin (p + 1) → ℕ ↦ W (Fin.tail w)) :=
      InODEAlg.comp (gs := fun i w ↦ w i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
    have hall := inODEAlg_forall_lt_binLen (fun w ↦ W (Fin.tail w)) cond_i' hWtail hcond
    have hboth := mkAnd hP hall
    convert hboth using 1
    funext w
    dsimp only [isMinIdx, cond_i']
    by_cases hpw : P w = 1
    · have hiff : (∀ i' < binLen (W (Fin.tail w)),
            P (Fin.cons i' (Fin.tail w)) = 1 → g w ≤ g (Fin.cons i' (Fin.tail w))) ↔
          (∀ i' < binLen (W (Fin.tail w)),
            sgNat (if P (Fin.cons i' (Fin.tail w)) = 0 then 1
              else if g w ≤ g (Fin.cons i' (Fin.tail w)) then 1 else 0) = 1) := by
        refine forall_congr' fun i' ↦ imp_congr_right fun _ ↦ ?_
        have hP01 : P (Fin.cons i' (Fin.tail w)) = 0 ∨ P (Fin.cons i' (Fin.tail w)) = 1 := by
          dsimp only [P]; split_ifs <;> simp
        rcases hP01 with h0 | h1
        · simp [h0, sgNat]
        · by_cases hle : g w ≤ g (Fin.cons i' (Fin.tail w)) <;> simp [h1, hle, sgNat]
      by_cases hA : ∀ i' < binLen (W (Fin.tail w)),
          P (Fin.cons i' (Fin.tail w)) = 1 → g w ≤ g (Fin.cons i' (Fin.tail w))
      · have hB := hiff.mp hA
        simp only [hpw, eq_true hA, eq_true hB, true_and, ↓reduceIte]; rfl
      · have hB : ¬∀ i' < binLen (W (Fin.tail w)),
            sgNat (if P (Fin.cons i' (Fin.tail w)) = 0 then 1
              else if g w ≤ g (Fin.cons i' (Fin.tail w)) then 1 else 0) = 1 :=
          fun h ↦ hA (hiff.mpr h)
        simp only [hpw, eq_false hA, eq_false hB, true_and, ↓reduceIte]; rfl
    · have h0 : P w = 0 := by dsimp only [P] at hpw ⊢; split_ifs at hpw ⊢ <;> omega
      simp only [h0, zero_ne_one, false_and, ↓reduceIte]; rfl
  -- `isFirstMin(i, x) = 1 ↔ isMinIdx(i, x) = 1 ∧ ∀ i' < binLen (W x), i' < i → isMinIdx(i', x) = 0`
  let isFirstMin : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
    if isMinIdx w = 1 ∧
        ∀ i' < binLen (W (Fin.tail w)), i' < w 0 → isMinIdx (Fin.cons i' (Fin.tail w)) = 0
    then 1 else 0
  have hisFirstMin : InODEAlg hasMul mode extra isFirstMin := by
    let condPrev : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun i' w ↦
      if i' < w 0 then cosgNat (isMinIdx (Fin.cons i' (Fin.tail w))) else 1
    have hcondPrev : InODEAlg hasMul mode extra
        (fun z : Fin (p + 2) → ℕ ↦ condPrev (binLen (z 0)) (Fin.tail z)) := by
      let isMi' : (Fin (p + 2) → ℕ) → ℕ :=
        fun z ↦ isMinIdx (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))
      have hisMi' : InODEAlg hasMul mode extra isMi' :=
        inODEAlg_comp_cons hisMinIdx (inODEAlg_of_un .binLen (.proj (p + 2) 0))
          (fun i ↦ .proj (p + 2) i.succ.succ)
      have hlt : InODEAlg hasMul mode extra
          (fun z : Fin (p + 2) → ℕ ↦ if binLen (z 0) < z 1 then 1 else 0) :=
        inODEAlg_of_ltNat (inODEAlg_of_un .binLen (.proj (p + 2) 0)) (.proj (p + 2) 1)
      have hres := inODEAlg_of_if hlt (.constOne (p + 2))
        (inODEAlg_of_bin .sub (.constOne (p + 2)) (inODEAlg_of_un .sg hisMi'))
      convert hres using 1
      funext z; dsimp only [condPrev, isMi', cosgNat]
      have hz1 : Fin.tail z 0 = z 1 := rfl
      rw [hz1]
      by_cases h : binLen (z 0) < z 1 <;> simp [h]
    have hWtail : InODEAlg hasMul mode extra (fun w : Fin (p + 1) → ℕ ↦ W (Fin.tail w)) :=
      InODEAlg.comp (gs := fun i w ↦ w i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
    have hall := inODEAlg_forall_lt_binLen (fun w ↦ W (Fin.tail w)) condPrev hWtail hcondPrev
    have hboth := mkAnd hisMinIdx hall
    convert hboth using 1
    funext w
    dsimp only [isFirstMin, condPrev]
    by_cases hm : isMinIdx w = 1
    · have hiff : (∀ i' < binLen (W (Fin.tail w)),
            i' < w 0 → isMinIdx (Fin.cons i' (Fin.tail w)) = 0) ↔
          (∀ i' < binLen (W (Fin.tail w)),
            sgNat (if i' < w 0 then cosgNat (isMinIdx (Fin.cons i' (Fin.tail w)))
              else 1) = 1) := by
        refine forall_congr' fun i' ↦ imp_congr_right fun _ ↦ ?_
        by_cases hlt : i' < w 0
        · have h01 : isMinIdx (Fin.cons i' (Fin.tail w)) = 0 ∨
              isMinIdx (Fin.cons i' (Fin.tail w)) = 1 := by
            dsimp only [isMinIdx]; split_ifs <;> simp
          rcases h01 with h0 | h1
          · simp [hlt, h0, cosgNat, sgNat]
          · simp [hlt, h1, cosgNat, sgNat]
        · simp [hlt, sgNat]
      by_cases hA : ∀ i' < binLen (W (Fin.tail w)),
          i' < w 0 → isMinIdx (Fin.cons i' (Fin.tail w)) = 0
      · have hB := hiff.mp hA
        simp only [hm, eq_true hA, eq_true hB, true_and, ↓reduceIte]; rfl
      · have hB : ¬∀ i' < binLen (W (Fin.tail w)),
            sgNat (if i' < w 0 then cosgNat (isMinIdx (Fin.cons i' (Fin.tail w)))
              else 1) = 1 := fun h ↦ hA (hiff.mpr h)
        simp only [hm, eq_false hA, eq_false hB, true_and, ↓reduceIte]; rfl
    · have h0 : isMinIdx w = 0 := by dsimp only [isMinIdx] at hm ⊢; split_ifs at hm ⊢ <;> omega
      simp only [h0, zero_ne_one, false_and, ↓reduceIte]; rfl
  -- Assemble the unique first minimizing index `i₀ < binLen (W x)` via `inODEAlg_bitAssemble`.
  let bitMinIdx : ℕ → (Fin p → ℕ) → ℕ := fun r x ↦
    if ∃ i < binLen (W x), sgNat (if sgNat (isFirstMin (Fin.cons i x)) = 1 ∧
        sgNat (bitOf i r) = 1 then 1 else 0) = 1
    then 1 else 0
  have hbitMinIdx : InODEAlg hasMul mode extra
      (fun w : Fin (p + 1) → ℕ ↦ bitMinIdx (binLen (w 0)) (Fin.tail w)) := by
    let Q : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun i w ↦
      if sgNat (isFirstMin (Fin.cons i (Fin.tail w))) = 1 ∧
          sgNat (bitOf i (binLen (w 0))) = 1
      then 1 else 0
    have hQ : InODEAlg hasMul mode extra
        (fun z : Fin (p + 2) → ℕ ↦ Q (binLen (z 0)) (Fin.tail z)) := by
      have hf1 : InODEAlg hasMul mode extra
          (fun z : Fin (p + 2) → ℕ ↦
            isFirstMin (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))) :=
        inODEAlg_comp_cons hisFirstMin (inODEAlg_of_un .binLen (.proj (p + 2) 0))
          (fun i ↦ .proj (p + 2) i.succ.succ)
      have hf2 : InODEAlg hasMul mode extra
          (fun z : Fin (p + 2) → ℕ ↦ bitOf (binLen (z 0)) (binLen (z 1))) :=
        inODEAlg_of_bin inODEAlg_bitOf (inODEAlg_of_un .binLen (.proj (p + 2) 0))
          (inODEAlg_of_un .binLen (.proj (p + 2) 1))
      exact mkAnd hf1 hf2
    have hWtail : InODEAlg hasMul mode extra (fun w : Fin (p + 1) → ℕ ↦ W (Fin.tail w)) :=
      InODEAlg.comp (gs := fun i w ↦ w i.succ) hW (fun i ↦ .proj (p + 1) i.succ)
    exact inODEAlg_exists_lt_binLen (fun w ↦ W (Fin.tail w)) Q hWtail hQ
  let firstIdx : (Fin p → ℕ) → ℕ := fun x ↦
    ∑ r ∈ Finset.range (binLen (W x)), bitMinIdx r x * 2 ^ r
  have hfirstIdx : InODEAlg hasMul mode extra firstIdx :=
    inODEAlg_bitAssemble W bitMinIdx hW hbitMinIdx
      (fun _ _ ↦ by dsimp [bitMinIdx]; split_ifs <;> omega)
  let hasAny : (Fin p → ℕ) → ℕ := fun x ↦
    if ∃ i < binLen (W x), sgNat (P (Fin.cons i x)) = 1 then 1 else 0
  have hhasAny : InODEAlg hasMul mode extra hasAny := by
    have hP' : InODEAlg hasMul mode extra
        (fun w : Fin (p + 1) → ℕ ↦ P (Fin.cons (binLen (w 0)) (Fin.tail w))) :=
      inODEAlg_comp_cons hP (inODEAlg_of_un .binLen (.proj (p + 1) 0))
        (fun i ↦ .proj (p + 1) i.succ)
    exact inODEAlg_exists_lt_binLen W (fun i x ↦ P (Fin.cons i x)) hW hP'
  let gFirst : (Fin p → ℕ) → ℕ := fun x ↦ g (Fin.cons (firstIdx x) x)
  have hgFirst : InODEAlg hasMul mode extra gFirst :=
    inODEAlg_comp_cons hg hfirstIdx (fun i ↦ .proj p i)
  have hres := inODEAlg_of_if hhasAny (.constZero p) hgFirst
  convert hres using 1
  funext x
  dsimp only [boundedMin]
  set S := (Finset.range (binLen (W x))).filter (fun i ↦ op.eval (h (Fin.cons i x)) j)
  by_cases hne : S.Nonempty
  · have hha1 : hasAny x = 1 := by
      obtain ⟨i, hi⟩ := hne
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have hex : ∃ i < binLen (W x), sgNat (P (Fin.cons i x)) = 1 :=
        ⟨i, hi.1, by simp [P, hi.2, sgNat]⟩
      simp only [hasAny, eq_true hex, ↓reduceIte]
    -- Show the least `i₀ ∈ S` minimizing `g (Fin.cons i₀ x)` equals `firstIdx x`.
    let m := (S.image (fun i ↦ g (Fin.cons i x))).min' (hne.image _)
    have hm_mem : m ∈ S.image (fun i ↦ g (Fin.cons i x)) := Finset.min'_mem _ _
    have hm_le : ∀ i ∈ S, m ≤ g (Fin.cons i x) := fun i hi ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    let M := S.filter (fun i ↦ g (Fin.cons i x) = m)
    have hMne : M.Nonempty := by
      obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp hm_mem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    let i₀ := M.min' hMne
    have hi₀M : i₀ ∈ M := Finset.min'_mem M hMne
    have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀M).1
    have hgi₀ : g (Fin.cons i₀ x) = m := (Finset.mem_filter.mp hi₀M).2
    have hi₀_lt : i₀ < binLen (W x) := (Finset.mem_range.mp (Finset.mem_filter.mp hi₀S).1)
    have hi₀_P : P (Fin.cons i₀ x) = 1 := by
      simp [P, (Finset.mem_filter.mp hi₀S).2]
    have hi₀_min_prop : P (Fin.cons i₀ x) = 1 ∧
        ∀ i' < binLen (W x), P (Fin.cons i' x) = 1 → g (Fin.cons i₀ x) ≤ g (Fin.cons i' x) := by
      refine ⟨hi₀_P, fun i' hi' hPi' ↦ ?_⟩
      have hi'S : i' ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hi', ?_⟩
        by_contra hnot
        have : P (Fin.cons i' x) = 0 := by simp [P, hnot]
        omega
      rw [hgi₀]; exact hm_le i' hi'S
    have hi₀_min : isMinIdx (Fin.cons i₀ x) = 1 := by
      simp only [isMinIdx, Fin.tail_cons, eq_true hi₀_min_prop, ↓reduceIte]
    have hi₀_first_prop : isMinIdx (Fin.cons i₀ x) = 1 ∧
        ∀ i' < binLen (W x), i' < i₀ → isMinIdx (Fin.cons i' x) = 0 := by
      refine ⟨hi₀_min, fun i' hi' hlt ↦ ?_⟩
      by_contra hne0
      have hcond : P (Fin.cons i' x) = 1 ∧
          ∀ i'' < binLen (W x), P (Fin.cons i'' x) = 1 →
            g (Fin.cons i' x) ≤ g (Fin.cons i'' x) := by
        by_contra hnc
        have : isMinIdx (Fin.cons i' x) = 0 := by
          simp only [isMinIdx, Fin.tail_cons, eq_false hnc, ↓reduceIte]
        exact hne0 this
      have hi'S : i' ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hi', ?_⟩
        by_contra hnot
        have : P (Fin.cons i' x) = 0 := by simp [P, hnot]
        have := hcond.1; omega
      have hle1 : g (Fin.cons i' x) ≤ m := by
        rw [← hgi₀]; exact hcond.2 i₀ hi₀_lt hi₀_P
      have hle2 : m ≤ g (Fin.cons i' x) := hm_le i' hi'S
      have hi'M : i' ∈ M := Finset.mem_filter.mpr ⟨hi'S, le_antisymm hle1 hle2⟩
      have hi₀_le : i₀ ≤ i' := Finset.min'_le M i' hi'M
      omega
    have hi₀_first : isFirstMin (Fin.cons i₀ x) = 1 := by
      simp only [isFirstMin, Fin.tail_cons, Fin.cons_zero, eq_true hi₀_first_prop, ↓reduceIte]
    have huniq : ∀ i < binLen (W x), isFirstMin (Fin.cons i x) = 1 → i = i₀ := by
      intro i hi h1
      rcases lt_trichotomy i i₀ with hlt | heq | hgt
      · have h0 := hi₀_first_prop.2 i hi hlt
        have hm1 : isMinIdx (Fin.cons i x) = 1 := by
          by_contra hnm
          have h10 : isFirstMin (Fin.cons i x) = 0 := by
            simp only [isFirstMin, eq_false hnm, false_and, ↓reduceIte]
          omega
        omega
      · exact heq
      · have hcond : ∀ i' < binLen (W x), i' < i → isMinIdx (Fin.cons i' x) = 0 := by
          by_contra hnc
          have h10 : isFirstMin (Fin.cons i x) = 0 := by
            simp only [isFirstMin, Fin.tail_cons, Fin.cons_zero]
            have hnot : ¬(isMinIdx (Fin.cons i x) = 1 ∧
                ∀ i' < binLen (W x), i' < i → isMinIdx (Fin.cons i' x) = 0) :=
              fun h ↦ hnc h.2
            simp only [eq_false hnot, ↓reduceIte]
          omega
        have h0 := hcond i₀ hi₀_lt hgt
        omega
    have hbit_eq : ∀ r, bitMinIdx r x = bitOf i₀ r := by
      intro r
      dsimp only [bitMinIdx]
      have hb01 := bitOf_le_one i₀ r
      interval_cases hbr : bitOf i₀ r
      · have hno : ¬∃ i < binLen (W x), sgNat (if sgNat (isFirstMin (Fin.cons i x)) = 1 ∧
            sgNat (bitOf i r) = 1 then 1 else 0) = 1 := by
          rintro ⟨i, hi, hsg⟩
          by_cases hc : sgNat (isFirstMin (Fin.cons i x)) = 1 ∧ sgNat (bitOf i r) = 1
          · have hf1 : isFirstMin (Fin.cons i x) = 1 := by
              have h1 := hc.1
              by_contra hne1
              have h0 : isFirstMin (Fin.cons i x) = 0 := by
                dsimp only [isFirstMin] at hne1 ⊢; split_ifs at hne1 ⊢ <;> omega
              rw [h0] at h1; simp [sgNat] at h1
            have heq := huniq i hi hf1
            subst heq
            have h2 := hc.2; rw [hbr] at h2; simp [sgNat] at h2
          · simp only [eq_false hc, ↓reduceIte] at hsg; simp [sgNat] at hsg
        simp only [eq_false hno, ↓reduceIte]
      · have hyes : ∃ i < binLen (W x), sgNat (if sgNat (isFirstMin (Fin.cons i x)) = 1 ∧
            sgNat (bitOf i r) = 1 then 1 else 0) = 1 :=
          ⟨i₀, hi₀_lt, by simp [hi₀_first, hbr, sgNat]⟩
        simp only [eq_true hyes, ↓reduceIte]
    have hfirst_eq : firstIdx x = i₀ := by
      dsimp only [firstIdx]
      have hlen_le : binLen i₀ ≤ binLen (W x) :=
        (binLen_le_self_aux i₀).trans (le_of_lt hi₀_lt)
      calc ∑ r ∈ Finset.range (binLen (W x)), bitMinIdx r x * 2 ^ r
          = ∑ r ∈ Finset.range (binLen (W x)), bitOf i₀ r * 2 ^ r :=
            Finset.sum_congr rfl fun r _ ↦ by rw [hbit_eq r]
        _ = i₀ := by
            have hsub := Finset.sum_subset (Finset.range_mono hlen_le)
              (f := fun r ↦ bitOf i₀ r * 2 ^ r) (fun r _ hnot ↦ by
                rw [Finset.mem_range] at hnot
                rw [bitOf_eq_zero_of_ge (by omega), zero_mul])
            rw [← hsub, sum_bitOf_mul_two_pow]
    change (if hne' : S.Nonempty then (S.image (fun i ↦ g (Fin.cons i x))).min' (hne'.image _)
      else 0) = if hasAny x = 0 then 0 else gFirst x
    simp only [hne, ↓reduceDIte, hha1, one_ne_zero, ↓reduceIte, gFirst, hfirst_eq, hgi₀, m]
  · have hha0 : hasAny x = 0 := by
      have hno : ¬∃ i < binLen (W x), sgNat (P (Fin.cons i x)) = 1 := by
        rintro ⟨i, hi, hsg⟩
        have hP1 : op.eval (h (Fin.cons i x)) j := by
          by_contra hnot
          have h0 : P (Fin.cons i x) = 0 := by simp [P, hnot]
          rw [h0] at hsg; simp [sgNat] at hsg
        exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hP1⟩⟩
      simp only [hasAny, eq_false hno, ↓reduceIte]
    change (if hne' : S.Nonempty then (S.image (fun i ↦ g (Fin.cons i x))).min' (hne'.image _)
      else 0) = if hasAny x = 0 then 0 else gFirst x
    simp only [hne, ↓reduceDIte, hha0, ↓reduceIte]

/-! ### Propositions 28 & 31: Direct Completeness of `ACDL_C` and `TCDL_C` -/

/-- The `pos`-th bit of `encodeArgs (binLen (argSum p v)) v`, as a `0/1` natural number. -/
@[expose] def encodeBitAt {p : ℕ} (pos : ℕ) (v : Fin p → ℕ) : ℕ :=
  let n := binLen (argSum p v)
  if h : pos < p * n then
    if encodeArgs n v ⟨pos, h⟩ then 1 else 0
  else 0

private def mulConstFn (k : ℕ) : ℕ → ℕ
  | x => k * x

private theorem inODEAlg_mulConst {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} (k : ℕ) :
    InODEAlg hasMul mode extra (fun v : Fin 1 → ℕ ↦ k * v 0) := by
  induction k with
  | zero =>
    have heq : (fun v : Fin 1 → ℕ ↦ 0 * v 0) = fun _ ↦ 0 := by funext _; simp
    rw [heq]; exact .constZero 1
  | succ k ih =>
    have heq : (fun v : Fin 1 → ℕ ↦ (k + 1) * v 0) = fun v ↦ k * v 0 + v 0 := by
      funext v; ring
    rw [heq]; exact inODEAlg_of_bin .add ih (.proj 1 0)

theorem inODEAlg_encodeBitAt {hasMul : Bool} {mode : ODEMode}
    {extra : ∀ p, Set ((Fin p → ℕ) → ℕ)} (p : ℕ) :
    InODEAlg hasMul mode extra (fun w : Fin (p + 1) → ℕ ↦ encodeBitAt (w 0) (Fin.tail w)) := by
  let nFn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ binLen (argSum p (Fin.tail w))
  have hnFn : InODEAlg hasMul mode extra nFn :=
    inODEAlg_of_un .binLen
      (InODEAlg.comp (gs := fun i w ↦ w i.succ) (inODEAlg_argSum p)
        (fun i ↦ .proj (p + 1) i.succ))
  let encPrefix : (k : ℕ) → (Fin (p + 1) → ℕ) → ℕ := fun k w ↦
    if h : w 0 < k * nFn w ∧ w 0 < p * nFn w then
      if encodeArgs (nFn w) (Fin.tail w) ⟨w 0, h.2⟩ then 1 else 0
    else 0
  have henc : ∀ k, k ≤ p → InODEAlg hasMul mode extra (encPrefix k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : encPrefix 0 = fun _ ↦ 0 := by funext w; simp [encPrefix]
      rw [heq]; exact .constZero (p + 1)
    | succ k ih =>
      intro hkp
      have hk_lt : k < p := hkp
      have ih' := ih (Nat.le_of_lt hk_lt)
      have hkn : InODEAlg hasMul mode extra (fun w ↦ k * nFn w) :=
        inODEAlg_of_un (inODEAlg_mulConst k) hnFn
      have hk1n : InODEAlg hasMul mode extra (fun w ↦ (k + 1) * nFn w) :=
        inODEAlg_of_un (inODEAlg_mulConst (k + 1)) hnFn
      have hcond1 := inODEAlg_of_leNat hkn (.proj (p + 1) 0)
      have hcond2 := inODEAlg_of_ltNat (.proj (p + 1) 0) hk1n
      have hAnd : InODEAlg hasMul mode extra
          (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) :=
        inODEAlg_of_inA0 inCloteAlg_and01
      have hcond := inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0)
        hAnd hcond1 hcond2
      have hbit : InODEAlg hasMul mode extra
          (fun w : Fin (p + 1) → ℕ ↦ bitOf (w (Fin.succ ⟨k, hk_lt⟩)) (w 0 - k * nFn w)) :=
        inODEAlg_of_bin inODEAlg_bitOf (.proj (p + 1) (Fin.succ ⟨k, hk_lt⟩))
          (inODEAlg_of_bin .sub (.proj (p + 1) 0) hkn)
      have hstep := inODEAlg_of_if hcond ih' hbit
      convert hstep using 1
      funext w
      dsimp only [encPrefix]
      by_cases hc : k * nFn w ≤ w 0 ∧ w 0 < (k + 1) * nFn w
      · have hcond1_eq : (if sgNat (if k * nFn w ≤ w 0 then 1 else 0) = 1 ∧
            sgNat (if w 0 < (k + 1) * nFn w then 1 else 0) = 1 then 1 else 0) = 1 := by
          simp [hc.1, hc.2, sgNat]
        have hltp : w 0 < p * nFn w :=
          lt_of_lt_of_le hc.2 (Nat.mul_le_mul_right _ hkp)
        have hlt_rem : w 0 - k * nFn w < nFn w := by
          have : (k + 1) * nFn w = k * nFn w + nFn w := by ring
          omega
        have hpos_eq : (⟨w 0, hltp⟩ : Fin (p * nFn w)) =
            ⟨(⟨k, hk_lt⟩ : Fin p).1 * nFn w + (⟨w 0 - k * nFn w, hlt_rem⟩ : Fin (nFn w)).1,
              by simp only; omega⟩ := by
          ext; dsimp only; omega
        rw [hcond1_eq]
        simp only [hc.2, hltp, and_self, ↓reduceDIte, one_ne_zero, ↓reduceIte]
        rw [hpos_eq, encodeArgs_apply]
        have hv : Fin.tail w ⟨k, hk_lt⟩ = w (Fin.succ ⟨k, hk_lt⟩) := rfl
        rw [hv]
        have hb01 := bitOf_le_one (w (Fin.succ ⟨k, hk_lt⟩)) (w 0 - k * nFn w)
        interval_cases hval : bitOf (w (Fin.succ ⟨k, hk_lt⟩)) (w 0 - k * nFn w) <;> simp
      · have hcond0_eq : (if sgNat (if k * nFn w ≤ w 0 then 1 else 0) = 1 ∧
            sgNat (if w 0 < (k + 1) * nFn w then 1 else 0) = 1 then 1 else 0) = 0 := by
          rw [not_and_or] at hc
          rcases hc with h1 | h2
          · simp [h1, sgNat]
          · simp [h2, sgNat]
        rw [hcond0_eq]
        simp only [↓reduceIte]
        have hiff : (w 0 < (k + 1) * nFn w ∧ w 0 < p * nFn w) ↔
            (w 0 < k * nFn w ∧ w 0 < p * nFn w) := by
          rw [not_and_or] at hc
          constructor <;> rintro ⟨h1, h2⟩
          · refine ⟨?_, h2⟩
            rcases hc with hle | hlt
            · omega
            · exact absurd h1 hlt
          · refine ⟨lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.le_succ k)), h2⟩
        by_cases h1 : w 0 < k * nFn w ∧ w 0 < p * nFn w
        · have h2 := hiff.mpr h1
          simp only [h1, h2]
        · have h2 : ¬(w 0 < (k + 1) * nFn w ∧ w 0 < p * nFn w) := fun h ↦ h1 (hiff.mp h)
          simp only [eq_false h1, eq_false h2]
  have heq : (fun w : Fin (p + 1) → ℕ ↦ encodeBitAt (w 0) (Fin.tail w)) = encPrefix p := by
    funext w; dsimp only [encodeBitAt, encPrefix, nFn]; simp
  rw [heq]; exact henc p le_rfl

private theorem inODEAlg_extraBin {hasMul : Bool} {mode : ODEMode} {p q : ℕ}
    {F : LayeredCircuitFam p} {g : (Fin 2 → ℕ) → ℕ}
    (hg : MemCircOfFamily F g) {a b : (Fin q → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode (circOfFamily F) a)
    (hb : InODEAlg hasMul mode (circOfFamily F) b) :
    InODEAlg hasMul mode (circOfFamily F) (fun v ↦ g ![a v, b v]) :=
  inODEAlg_of_bin (op := fun x y ↦ g ![x, y]) (by
    convert InODEAlg.extraFn (hasMul := hasMul) (mode := mode)
      (extra := circOfFamily F) hg using 1
    funext v; congr 1; funext i; fin_cases i <;> rfl) ha hb

private theorem inODEAlg_extraTer {hasMul : Bool} {mode : ODEMode} {p q : ℕ}
    {F : LayeredCircuitFam p} {g : (Fin 3 → ℕ) → ℕ}
    (hg : MemCircOfFamily F g) {a b c : (Fin q → ℕ) → ℕ}
    (ha : InODEAlg hasMul mode (circOfFamily F) a)
    (hb : InODEAlg hasMul mode (circOfFamily F) b)
    (hc : InODEAlg hasMul mode (circOfFamily F) c) :
    InODEAlg hasMul mode (circOfFamily F) (fun v ↦ g ![a v, b v, c v]) :=
  inODEAlg_of_ter (op := fun x y z ↦ g ![x, y, z]) (by
    convert InODEAlg.extraFn (hasMul := hasMul) (mode := mode)
      (extra := circOfFamily F) hg using 1
    funext v; congr 1; funext i; fin_cases i <;> rfl) ha hb hc

/-- `0/1`-valued evaluation of layer `ℓ` of `F.circ (binLen (argSum p v))` at gate index `w 0`. -/
@[expose] def evalLayerFn {p : ℕ} (F : LayeredCircuitFam p) (ℓ : ℕ)
    (w : Fin (p + 1) → ℕ) : ℕ :=
  let v := Fin.tail w
  let n := binLen (argSum p v)
  if h : w 0 < (F.circ n).width then
    if (F.circ n).evalLayer (encodeArgs n v) ℓ ⟨w 0, h⟩ then 1 else 0
  else 0

theorem evalLayerFn_le_one {p : ℕ} (F : LayeredCircuitFam p) (ℓ : ℕ) (w : Fin (p + 1) → ℕ) :
    evalLayerFn F ℓ w ≤ 1 := by
  by_cases h : w 0 < (F.circ (binLen (argSum p (Fin.tail w)))).width
  · simp only [evalLayerFn, h, ↓reduceDIte]; split_ifs <;> omega
  · simp only [evalLayerFn, h, ↓reduceDIte]; omega

theorem evalLayerFn_cons {p : ℕ} (F : LayeredCircuitFam p) (ℓ a : ℕ) (v : Fin p → ℕ) :
    evalLayerFn F ℓ (Fin.cons a v) =
      if h : a < (F.circ (binLen (argSum p v))).width then
        if (F.circ (binLen (argSum p v))).evalLayer
            (encodeArgs (binLen (argSum p v)) v) ℓ ⟨a, h⟩
        then 1 else 0
      else 0 :=
  show evalLayerFn F ℓ (Fin.cons a v) = _ from by
    dsimp only [evalLayerFn]; rw [Fin.cons_zero, Fin.tail_cons]

/-- Unified inductive layer evaluation for Proposition 28 (`F.IsPureAC`) and Proposition 31
(`mode = .ode2Star`). -/
theorem inODEAlg_evalLayerFn {p : ℕ} (F : LayeredCircuitFam p)
    {hasMul : Bool} {mode : ODEMode}
    (hcompat : F.IsPureAC ∨ mode = .ode2Star) (ℓ : ℕ) (hℓ : ℓ ≤ F.depth) :
    InODEAlg hasMul mode (circOfFamily F) (evalLayerFn F ℓ) := by
  have hAnd : InODEAlg hasMul mode (circOfFamily F)
      (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∧ sgNat (v 1) = 1 then 1 else 0) :=
    inODEAlg_of_inA0 inCloteAlg_and01
  have hOr : InODEAlg hasMul mode (circOfFamily F)
      (fun v : Fin 2 → ℕ ↦ if sgNat (v 0) = 1 ∨ sgNat (v 1) = 1 then 1 else 0) :=
    inODEAlg_of_inA0 inCloteAlg_or01
  let mkAnd : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      InODEAlg hasMul mode (circOfFamily F) a → InODEAlg hasMul mode (circOfFamily F) b →
      InODEAlg hasMul mode (circOfFamily F)
        (fun v ↦ if sgNat (a v) = 1 ∧ sgNat (b v) = 1 then 1 else 0) :=
    fun ha hb ↦ inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∧ sgNat v = 1 then 1 else 0)
      hAnd ha hb
  let mkOr : ∀ {q : ℕ} {a b : (Fin q → ℕ) → ℕ},
      InODEAlg hasMul mode (circOfFamily F) a → InODEAlg hasMul mode (circOfFamily F) b →
      InODEAlg hasMul mode (circOfFamily F)
        (fun v ↦ if sgNat (a v) = 1 ∨ sgNat (b v) = 1 then 1 else 0) :=
    fun ha hb ↦ inODEAlg_of_bin (op := fun u v ↦ if sgNat u = 1 ∨ sgNat v = 1 then 1 else 0)
      hOr ha hb
  let nWord : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ argSum p (Fin.tail w)
  have hnWord : InODEAlg hasMul mode (circOfFamily F) nWord :=
    InODEAlg.comp (gs := fun i w ↦ w i.succ) (inODEAlg_argSum p) (fun i ↦ .proj (p + 1) i.succ)
  let W_w : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ widthWitness F.deg (nWord w)
  have hWw : InODEAlg hasMul mode (circOfFamily F) W_w :=
    inODEAlg_of_un (inODEAlg_of_inA0 (inA0_widthWitness F.deg)) hnWord
  induction ℓ with
  | zero =>
    let W_pn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ alpha (p * binLen (nWord w))
    have hWpn : InODEAlg hasMul mode (circOfFamily F) W_pn := by
      have hA0 : InA0 (fun u : Fin 1 → ℕ ↦ alpha (p * binLen (u 0))) := by
        have h := (inA0_arithTerm_len (fun u : Fin 1 → ℕ ↦ u 0) (.proj 1 0)
          finZeroElim (fun i ↦ i.elim0) (.mul (.const p) .nParam)).1
        convert h using 1; funext u; rfl
      exact inODEAlg_of_un (op := fun x ↦ alpha (p * binLen x)) (inODEAlg_of_inA0 hA0) hnWord
    have hcTrue : InODEAlg hasMul mode (circOfFamily F)
        (fun w : Fin (p + 1) → ℕ ↦ circGate0ConstTrue F ![nWord w, w 0]) :=
      inODEAlg_extraBin MemCircOfFamily.gate0ConstTrue hnWord (.proj (p + 1) 0)
    let P_pos : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun pos w ↦
      if sgNat (if sgNat (circGate0In F ![nWord w, w 0, pos]) = 1 ∧
            sgNat (encodeBitAt pos (Fin.tail w)) = 1 then 1 else 0) = 1 ∨
          sgNat (if sgNat (circGate0Not F ![nWord w, w 0, pos]) = 1 ∧
            sgNat (cosgNat (encodeBitAt pos (Fin.tail w))) = 1 then 1 else 0) = 1
      then 1 else 0
    have hP_pos : InODEAlg hasMul mode (circOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦ P_pos (binLen (z 0)) (Fin.tail z)) := by
      have hpos : InODEAlg hasMul mode (circOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ binLen (z 0)) :=
        inODEAlg_of_un .binLen (.proj (p + 2) 0)
      have hnWz : InODEAlg hasMul mode (circOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ nWord (Fin.tail z)) :=
        InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ)
      have hIn_z := inODEAlg_extraTer MemCircOfFamily.gate0In hnWz (.proj (p + 2) 1) hpos
      have hNot_z := inODEAlg_extraTer MemCircOfFamily.gate0Not hnWz (.proj (p + 2) 1) hpos
      have henc_z : InODEAlg hasMul mode (circOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦ encodeBitAt (binLen (z 0)) (Fin.tail (Fin.tail z))) := by
        convert inODEAlg_comp_cons (inODEAlg_encodeBitAt p) hpos
          (fun i ↦ .proj (p + 2) i.succ.succ) using 1
        funext z; simp only [Fin.cons_zero, Fin.tail_cons]; rfl
      have hcosg_z : InODEAlg hasMul mode (circOfFamily F)
          (fun z : Fin (p + 2) → ℕ ↦
            cosgNat (encodeBitAt (binLen (z 0)) (Fin.tail (Fin.tail z)))) :=
        inODEAlg_of_bin .sub (.constOne (p + 2)) (inODEAlg_of_un .sg henc_z)
      exact mkOr (mkAnd hIn_z henc_z) (mkAnd hNot_z hcosg_z)
    have hex := inODEAlg_exists_lt_binLen W_pn P_pos hWpn hP_pos
    have hcomb := mkOr hcTrue hex
    convert hcomb using 1
    funext w; dsimp only [evalLayerFn, W_pn, nWord]; rw [binLen_alpha]
    set n := binLen (argSum p (Fin.tail w))
    by_cases ha : w 0 < (F.circ n).width
    · simp only [ha, ↓reduceDIte, LayeredCircuit.evalLayer]
      rcases (F.circ n).hgate0 ⟨w 0, ha⟩ with ⟨pos₀, hpos₀, hgk | hgk⟩ | ⟨val, hgk⟩
      · have hct0 : circGate0ConstTrue F ![argSum p (Fin.tail w), w 0] = 0 := by
          simp [circGate0ConstTrue, n, ha, hgk]
        have heq_ex : (∃ j < p * n, sgNat (P_pos j w) = 1) ↔
            encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = true := by
          constructor
          · rintro ⟨j, hj, hsg⟩
            have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
              simp [circGate0Not, n, ha, hgk]
            by_cases hjeq : j = pos₀
            · subst hjeq
              have hin1 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 1 := by
                simp [circGate0In, n, ha, hgk, hpos₀]
              dsimp only [P_pos, nWord] at hsg; rw [hin1, hnot0] at hsg
              simp only [sgNat, Nat.lt_irrefl, ↓reduceIte, zero_ne_one, false_and, or_false] at hsg
              dsimp only [encodeBitAt] at hsg
              cases hb : encodeArgs n (Fin.tail w) ⟨j, hpos₀⟩ <;>
                simp [n, hpos₀, hb] at hsg ⊢
            · have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
                simp [circGate0In, n, ha, hgk, Ne.symm hjeq]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
          · intro htr
            refine ⟨pos₀, hpos₀, ?_⟩
            have hin1 : circGate0In F ![argSum p (Fin.tail w), w 0, pos₀] = 1 := by
              simp [circGate0In, n, ha, hgk, hpos₀]
            have heb1 : encodeBitAt pos₀ (Fin.tail w) = 1 := by
              simp [encodeBitAt, n, hpos₀, htr]
            dsimp only [P_pos, nWord]; rw [hin1, heb1]; simp [sgNat]
        simp only [hgk, hpos₀, ↓reduceDIte]; rw [hct0]
        by_cases htr : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = true
        · have hyes := heq_ex.mpr htr; simp only [htr, eq_true hyes, ↓reduceIte]; rfl
        · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := fun h ↦ htr (heq_ex.mp h)
          simp only [htr, eq_false hno, ↓reduceIte]; rfl
      · have hct0 : circGate0ConstTrue F ![argSum p (Fin.tail w), w 0] = 0 := by
          simp [circGate0ConstTrue, n, ha, hgk]
        have heq_ex : (∃ j < p * n, sgNat (P_pos j w) = 1) ↔
            (!encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩) = true := by
          constructor
          · rintro ⟨j, hj, hsg⟩
            have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
              simp [circGate0In, n, ha, hgk]
            by_cases hjeq : j = pos₀
            · subst hjeq
              have hnot1 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 1 := by
                simp [circGate0Not, n, ha, hgk, hpos₀]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot1] at hsg
              simp only [sgNat, Nat.lt_irrefl, ↓reduceIte, zero_ne_one, false_and, false_or] at hsg
              dsimp only [encodeBitAt, cosgNat] at hsg
              cases hb : encodeArgs n (Fin.tail w) ⟨j, hpos₀⟩ <;>
                simp [n, hpos₀, hb, sgNat] at hsg ⊢
            · have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
                simp [circGate0Not, n, ha, hgk, Ne.symm hjeq]
              dsimp only [P_pos, nWord] at hsg; rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
          · intro htr
            refine ⟨pos₀, hpos₀, ?_⟩
            have hnot1 : circGate0Not F ![argSum p (Fin.tail w), w 0, pos₀] = 1 := by
              simp [circGate0Not, n, ha, hgk, hpos₀]
            have hbf : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ = false := by
              cases hb : encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩ <;> simp [hb] at htr ⊢
            have heb0 : cosgNat (encodeBitAt pos₀ (Fin.tail w)) = 1 := by
              simp [encodeBitAt, n, hpos₀, hbf, cosgNat, sgNat]
            dsimp only [P_pos, nWord]; rw [hnot1, heb0]; simp [sgNat]
        simp only [hgk, hpos₀, ↓reduceDIte]; rw [hct0]
        by_cases htr : (!encodeArgs n (Fin.tail w) ⟨pos₀, hpos₀⟩) = true
        · have hyes := heq_ex.mpr htr; simp only [htr, eq_true hyes, ↓reduceIte]; rfl
        · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := fun h ↦ htr (heq_ex.mp h)
          simp only [htr, eq_false hno, ↓reduceIte]; rfl
      · have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := by
          rintro ⟨j, _, hsg⟩
          have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
            simp [circGate0In, n, ha, hgk]
          have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
            simp [circGate0Not, n, ha, hgk]
          dsimp only [P_pos, nWord] at hsg
          rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
        cases val
        · have hct0 : circGate0ConstTrue F ![argSum p (Fin.tail w), w 0] = 0 := by
            simp [circGate0ConstTrue, n, ha, hgk]
          rw [hct0]; simp only [hgk, eq_false hno, ↓reduceIte]; rfl
        · have hct1 : circGate0ConstTrue F ![argSum p (Fin.tail w), w 0] = 1 := by
            simp [circGate0ConstTrue, n, ha, hgk]
          rw [hct1]; simp only [hgk, eq_false hno, ↓reduceIte]; rfl
    · have hct0 : circGate0ConstTrue F ![argSum p (Fin.tail w), w 0] = 0 := by
        simp [circGate0ConstTrue, n, ha]
      have hno : ¬∃ j < p * n, sgNat (P_pos j w) = 1 := by
        rintro ⟨j, _, hsg⟩
        have hin0 : circGate0In F ![argSum p (Fin.tail w), w 0, j] = 0 := by
          simp [circGate0In, n, ha]
        have hnot0 : circGate0Not F ![argSum p (Fin.tail w), w 0, j] = 0 := by
          simp [circGate0Not, n, ha]
        dsimp only [P_pos, nWord] at hsg
        rw [hin0, hnot0] at hsg; simp [sgNat] at hsg
      rw [hct0]; simp only [ha, ↓reduceDIte, eq_false hno, ↓reduceIte]; rfl
  | succ ℓ ih =>
    have hℓ_lt : ℓ < F.depth := hℓ
    have ih' := ih (Nat.le_of_lt hℓ_lt)
    let e : Fin F.depth := ⟨ℓ, hℓ_lt⟩
    have hisAnd := inODEAlg_extraBin (MemCircOfFamily.gateLayerAnd e) hnWord (.proj (p + 1) 0)
    have hisOr := inODEAlg_extraBin (MemCircOfFamily.gateLayerOr e) hnWord (.proj (p + 1) 0)
    have hedge_z := inODEAlg_extraTer (MemCircOfFamily.edge e)
      (InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ))
      (inODEAlg_of_un .binLen (.proj (p + 2) 0)) (.proj (p + 2) 1)
    have hevalPrev_z : InODEAlg hasMul mode (circOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦
          evalLayerFn F ℓ (Fin.cons (binLen (z 0)) (Fin.tail (Fin.tail z)))) :=
      inODEAlg_comp_cons ih' (inODEAlg_of_un .binLen (.proj (p + 2) 0))
        (fun i ↦ .proj (p + 2) i.succ.succ)
    -- Compute `andVal w` and `orVal w`
    let P_and : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
      if circEdge F e ![nWord w, a, w 0] = 0 then 1
      else evalLayerFn F ℓ (Fin.cons a (Fin.tail w))
    have hP_and : InODEAlg hasMul mode (circOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦ P_and (binLen (z 0)) (Fin.tail z)) :=
      inODEAlg_of_if hedge_z (.constOne (p + 2)) hevalPrev_z
    let andVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
      if ∀ a < binLen (W_w w), sgNat (P_and a w) = 1 then 1 else 0
    have handVal : InODEAlg hasMul mode (circOfFamily F) andVal :=
      inODEAlg_forall_lt_binLen W_w P_and hWw hP_and
    let P_or : ℕ → (Fin (p + 1) → ℕ) → ℕ := fun a w ↦
      if sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
          sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
      then 1 else 0
    have hP_or : InODEAlg hasMul mode (circOfFamily F)
        (fun z : Fin (p + 2) → ℕ ↦ P_or (binLen (z 0)) (Fin.tail z)) :=
      mkAnd hedge_z hevalPrev_z
    let orVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
      if ∃ a < binLen (W_w w), sgNat (P_or a w) = 1 then 1 else 0
    have horVal : InODEAlg hasMul mode (circOfFamily F) orVal :=
      inODEAlg_exists_lt_binLen W_w P_or hWw hP_or
    -- Helper equivalences for `.and` and `.or` at valid gate `hb : w 0 < (F.circ n).width`
    have hand_eq : ∀ (w : Fin (p + 1) → ℕ) (hb : w 0 < (F.circ (binLen (nWord w))).width),
        andVal w = if ∀ a : Fin (F.circ (binLen (nWord w))).width,
            (F.circ (binLen (nWord w))).edge ⟨ℓ, (F.hdepth _).symm ▸ hℓ_lt⟩ a ⟨w 0, hb⟩ = true →
            (F.circ (binLen (nWord w))).evalLayer
              (encodeArgs (binLen (nWord w)) (Fin.tail w)) ℓ a = true
          then 1 else 0 := by
      intro w hb
      dsimp only [andVal, P_and, W_w]
      rw [binLen_widthWitness, ← F.hwidth (binLen (nWord w))]
      congr 1; apply propext; constructor
      · intro h a hedge
        have h1 := h a.1 a.2
        have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by simp [circEdge, e, a.2, hb, hedge]
        rw [he1, evalLayerFn_cons] at h1
        simp only [one_ne_zero, ↓reduceIte] at h1
        cases hev : (F.circ (binLen (nWord w))).evalLayer
            (encodeArgs (binLen (nWord w)) (Fin.tail w)) ℓ a <;>
          simp [nWord, a.2, hev, sgNat] at h1 ⊢
      · intro h a ha
        by_cases hedge : (F.circ (binLen (nWord w))).edge
            ⟨ℓ, (F.hdepth _).symm ▸ hℓ_lt⟩ ⟨a, ha⟩ ⟨w 0, hb⟩ = true
        · have he1 : circEdge F e ![nWord w, a, w 0] = 1 := by simp [circEdge, e, ha, hb, hedge]
          have hev := h ⟨a, ha⟩ hedge
          rw [he1, evalLayerFn_cons]; simp [nWord, ha, hev, sgNat]
        · have he0 : circEdge F e ![nWord w, a, w 0] = 0 := by simp [circEdge, e, ha, hb, hedge]
          simp [he0, sgNat]
    have hor_eq : ∀ (w : Fin (p + 1) → ℕ) (hb : w 0 < (F.circ (binLen (nWord w))).width),
        orVal w = if ∃ a : Fin (F.circ (binLen (nWord w))).width,
            (F.circ (binLen (nWord w))).edge ⟨ℓ, (F.hdepth _).symm ▸ hℓ_lt⟩ a ⟨w 0, hb⟩ = true ∧
            (F.circ (binLen (nWord w))).evalLayer
              (encodeArgs (binLen (nWord w)) (Fin.tail w)) ℓ a = true
          then 1 else 0 := by
      intro w hb
      dsimp only [orVal, P_or, W_w]
      rw [binLen_widthWitness, ← F.hwidth (binLen (nWord w))]
      congr 1; apply propext; constructor
      · rintro ⟨a, ha, hsg⟩
        by_cases hc : sgNat (circEdge F e ![nWord w, a, w 0]) = 1 ∧
            sgNat (evalLayerFn F ℓ (Fin.cons a (Fin.tail w))) = 1
        · refine ⟨⟨a, ha⟩, ?_, ?_⟩
          · have h1 := hc.1
            cases hed : (F.circ (binLen (nWord w))).edge
                ⟨ℓ, (F.hdepth _).symm ▸ hℓ_lt⟩ ⟨a, ha⟩ ⟨w 0, hb⟩
            · simp [circEdge, e, ha, hb, hed, sgNat] at h1
            · rfl
          · have h2 := hc.2
            rw [evalLayerFn_cons] at h2
            cases hev : (F.circ (binLen (nWord w))).evalLayer
                (encodeArgs (binLen (nWord w)) (Fin.tail w)) ℓ ⟨a, ha⟩ <;>
              simp [nWord, ha, hev, sgNat] at h2 ⊢
        · simp only [eq_false hc, ↓reduceIte] at hsg; simp [sgNat] at hsg
      · rintro ⟨a, hedge, hev⟩
        refine ⟨a.1, a.2, ?_⟩
        have he1 : circEdge F e ![nWord w, a.1, w 0] = 1 := by simp [circEdge, e, a.2, hb, hedge]
        have hv1 : evalLayerFn F ℓ (Fin.cons a.1 (Fin.tail w)) = 1 := by
          rw [evalLayerFn_cons]; simp [nWord, a.2, hev]
        simp [he1, hv1, sgNat]
    rcases hcompat with hAC | hstar
    · -- Pure AC branch (Proposition 28): no `.maj` gates exist.
      have hres := inODEAlg_of_if hisAnd
        (inODEAlg_of_if hisOr (.constZero (p + 1)) horVal) handVal
      convert hres using 1
      funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
      by_cases hb : w 0 < (F.circ n).width
      · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
        simp only [hb, ↓reduceDIte, LayeredCircuit.evalLayer, hℓd]
        rcases (F.circ n).hgateLayer ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩ with hg | hg | hg
        · have ha1 : circGateLayerAnd F e ![nWord w, w 0] = 1 := by
            simp [circGateLayerAnd, e, n, hb, hg]
          simp only [ha1, one_ne_zero, ↓reduceIte, hg, hand_eq w hb, n, nWord, decide_eq_true_eq]
        · have ha0 : circGateLayerAnd F e ![nWord w, w 0] = 0 := by
            simp [circGateLayerAnd, e, n, hb, hg]
          have ho1 : circGateLayerOr F e ![nWord w, w 0] = 1 := by
            simp [circGateLayerOr, e, n, hb, hg]
          simp only [ha0, ho1, one_ne_zero, ↓reduceIte, hg, hor_eq w hb, n, nWord,
            decide_eq_true_eq]
        · exact absurd hg (hAC n ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩)
      · have ha0 : circGateLayerAnd F e ![nWord w, w 0] = 0 := by simp [circGateLayerAnd, n, hb]
        have ho0 : circGateLayerOr F e ![nWord w, w 0] = 0 := by simp [circGateLayerOr, n, hb]
        simp [n, nWord, hb, ha0, ho0]
    · -- Threshold branch (Proposition 31): `.maj` via `inODEAlg_iterSum_le1`.
      subst hstar
      let edgeH : (Fin (p + 2) → ℕ) → ℕ := fun z ↦ circEdge F e ![nWord (Fin.tail z), z 0, z 1]
      have hedgeH : InODEAlg hasMul .ode2Star (circOfFamily F) edgeH :=
        inODEAlg_extraTer (MemCircOfFamily.edge e)
          (InODEAlg.comp (gs := fun i z ↦ z i.succ) hnWord (fun i ↦ .proj (p + 2) i.succ))
          (.proj (p + 2) 0) (.proj (p + 2) 1)
      let degFn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
        ∑ a ∈ Finset.range (binLen (W_w w)), edgeH (Fin.cons a w)
      have hdegFn : InODEAlg hasMul .ode2Star (circOfFamily F) degFn :=
        inODEAlg_iterSum_le1 (Or.inl rfl) W_w edgeH hWw hedgeH (fun z ↦ by
          dsimp only [edgeH, circEdge]
          split_ifs <;> omega)
      let evalPrevH : (Fin (p + 2) → ℕ) → ℕ :=
        fun z ↦ evalLayerFn F ℓ (Fin.cons (z 0) (Fin.tail (Fin.tail z)))
      have hevalPrevH : InODEAlg hasMul .ode2Star (circOfFamily F) evalPrevH :=
        inODEAlg_comp_cons ih' (.proj (p + 2) 0) (fun i ↦ .proj (p + 2) i.succ.succ)
      let orH : (Fin (p + 2) → ℕ) → ℕ := fun z ↦
        if sgNat (edgeH z) = 1 ∧ sgNat (evalPrevH z) = 1 then 1 else 0
      have horH : InODEAlg hasMul .ode2Star (circOfFamily F) orH := mkAnd hedgeH hevalPrevH
      let onesFn : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
        ∑ a ∈ Finset.range (binLen (W_w w)), orH (Fin.cons a w)
      have honesFn : InODEAlg hasMul .ode2Star (circOfFamily F) onesFn :=
        inODEAlg_iterSum_le1 (Or.inl rfl) W_w orH hWw horH
          (fun _ ↦ by dsimp [orH]; split_ifs <;> omega)
      let majVal : (Fin (p + 1) → ℕ) → ℕ := fun w ↦
        sgNat ((onesFn w + onesFn w) - degFn w)
      have hmajVal : InODEAlg hasMul .ode2Star (circOfFamily F) majVal :=
        inODEAlg_of_un .sg (inODEAlg_of_bin .sub (inODEAlg_of_bin .add honesFn honesFn) hdegFn)
      have hltW : InODEAlg hasMul .ode2Star (circOfFamily F)
          (fun w : Fin (p + 1) → ℕ ↦ if w 0 < binLen (W_w w) then 1 else 0) :=
        inODEAlg_of_ltNat (.proj (p + 1) 0) (inODEAlg_of_un .binLen hWw)
      have hres := inODEAlg_of_if hltW (.constZero (p + 1))
        (inODEAlg_of_if hisAnd (inODEAlg_of_if hisOr hmajVal horVal) handVal)
      convert hres using 1
      funext w; dsimp only [evalLayerFn]; set n := binLen (nWord w)
      have hW_eq : binLen (W_w w) = (F.circ n).width := by
        dsimp only [W_w]; rw [binLen_widthWitness, F.hwidth n]
      rw [hW_eq]
      by_cases hb : w 0 < (F.circ n).width
      · have hℓd : ℓ < (F.circ n).depth := (F.hdepth n).symm ▸ hℓ_lt
        simp only [hb, ↓reduceDIte, ↓reduceIte, one_ne_zero, LayeredCircuit.evalLayer, hℓd]
        rcases (F.circ n).hgateLayer ⟨ℓ, hℓd⟩ ⟨w 0, hb⟩ with hg | hg | hg
        · have ha1 : circGateLayerAnd F e ![nWord w, w 0] = 1 := by
            simp [circGateLayerAnd, e, n, hb, hg]
          simp only [ha1, one_ne_zero, ↓reduceIte, hg, hand_eq w hb, n, nWord, decide_eq_true_eq]
        · have ha0 : circGateLayerAnd F e ![nWord w, w 0] = 0 := by
            simp [circGateLayerAnd, e, n, hb, hg]
          have ho1 : circGateLayerOr F e ![nWord w, w 0] = 1 := by
            simp [circGateLayerOr, e, n, hb, hg]
          simp only [ha0, ho1, one_ne_zero, ↓reduceIte, hg, hor_eq w hb, n, nWord,
            decide_eq_true_eq]
        · have ha0 : circGateLayerAnd F e ![nWord w, w 0] = 0 := by
            simp [circGateLayerAnd, e, n, hb, hg]
          have ho0 : circGateLayerOr F e ![nWord w, w 0] = 0 := by
            simp [circGateLayerOr, e, n, hb, hg]
          simp only [ha0, ho0, ↓reduceIte, hg]
          dsimp only [majVal, degFn, onesFn]; rw [hW_eq]
          let inputs := (Finset.univ : Finset (Fin (F.circ n).width)).filter
            (fun a ↦ (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true)
          let ones := inputs.filter
            (fun a ↦ (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a = true)
          have hdeg_eq : (∑ a ∈ Finset.range (F.circ n).width,
              edgeH (Fin.cons a w)) = inputs.card := by
            rw [← Fin.sum_univ_eq_sum_range (fun a ↦ edgeH (Fin.cons a w))]
            calc ∑ a : Fin (F.circ n).width, edgeH (Fin.cons a.1 w)
                = ∑ a : Fin (F.circ n).width,
                    if (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true then 1 else 0 := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  dsimp only [edgeH]; rw [Fin.tail_cons, Fin.cons_zero, Fin.cons_one]
                  cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ <;>
                    simp [circEdge, e, n, a.2, hb, hed]
              _ = inputs.card := by simp [inputs, Finset.sum_boole]
          have hones_eq : (∑ a ∈ Finset.range (F.circ n).width,
              orH (Fin.cons a w)) = ones.card := by
            rw [← Fin.sum_univ_eq_sum_range (fun a ↦ orH (Fin.cons a w))]
            calc ∑ a : Fin (F.circ n).width, orH (Fin.cons a.1 w)
                = ∑ a : Fin (F.circ n).width,
                    if (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ = true ∧
                      (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a = true
                    then 1 else 0 := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  dsimp only [orH, edgeH, evalPrevH]
                  simp only [Fin.tail_cons, Fin.cons_zero, Fin.cons_one, evalLayerFn_cons]
                  cases hed : (F.circ n).edge ⟨ℓ, hℓd⟩ a ⟨w 0, hb⟩ <;>
                    cases hev : (F.circ n).evalLayer (encodeArgs n (Fin.tail w)) ℓ a <;>
                    simp [circEdge, e, n, nWord, a.2, hb, hed, hev, sgNat]
              _ = ones.card := by
                  simp only [Finset.sum_boole, Nat.cast_id]
                  congr 1; ext a; simp [ones, inputs]
          rw [hdeg_eq, hones_eq]
          change (if decide (inputs.card < 2 * ones.card) = true then 1 else 0) =
            sgNat (ones.card + ones.card - inputs.card)
          dsimp only [sgNat]
          by_cases hlt : inputs.card < 2 * ones.card
          · have hpos : 0 < ones.card + ones.card - inputs.card := by omega
            simp [hlt, hpos]
          · have hnot : ¬(0 < ones.card + ones.card - inputs.card) := by omega
            simp [hlt, hnot]
      · simp [hb]

/-- Unified direct completeness theorem covering both Proposition 28 (`F.IsPureAC`) and
Proposition 31 (`mode = .ode2Star`). -/
theorem inODEAlg_of_computes {p : ℕ} (F : LayeredCircuitFam p)
    {hasMul : Bool} {mode : ODEMode}
    (hcompat : F.IsPureAC ∨ mode = .ode2Star)
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InODEAlg hasMul mode (circOfFamily F) f := by
  have hevalD := inODEAlg_evalLayerFn (hasMul := hasMul) (mode := mode) F hcompat F.depth le_rfl
  let W_v : (Fin p → ℕ) → ℕ := fun v ↦ widthWitness F.deg (argSum p v)
  have hWv : InODEAlg hasMul mode (circOfFamily F) W_v :=
    inODEAlg_of_un (inODEAlg_of_inA0 (inA0_widthWitness F.deg)) (inODEAlg_argSum p)
  let outBit : ℕ → (Fin p → ℕ) → ℕ := fun t v ↦
    if circOutLt F ![argSum p v, t] = 0 then 0 else evalLayerFn F F.depth (Fin.cons t v)
  have houtBit : InODEAlg hasMul mode (circOfFamily F)
      (fun w : Fin (p + 1) → ℕ ↦ outBit (binLen (w 0)) (Fin.tail w)) := by
    have hlt : InODEAlg hasMul mode (circOfFamily F)
        (fun w : Fin (p + 1) → ℕ ↦ circOutLt F ![argSum p (Fin.tail w), binLen (w 0)]) :=
      inODEAlg_extraBin MemCircOfFamily.outLt
        (InODEAlg.comp (gs := fun i w ↦ w i.succ) (inODEAlg_argSum p)
          (fun i ↦ .proj (p + 1) i.succ))
        (inODEAlg_of_un .binLen (.proj (p + 1) 0))
    have hev : InODEAlg hasMul mode (circOfFamily F)
        (fun w : Fin (p + 1) → ℕ ↦
          evalLayerFn F F.depth (Fin.cons (binLen (w 0)) (Fin.tail w))) :=
      inODEAlg_comp_cons hevalD (inODEAlg_of_un .binLen (.proj (p + 1) 0))
        (fun i ↦ .proj (p + 1) i.succ)
    exact inODEAlg_of_if hlt (.constZero (p + 1)) hev
  have hba := inODEAlg_bitAssemble W_v outBit hWv houtBit (fun t v ↦ by
    dsimp only [outBit]
    by_cases h0 : circOutLt F ![argSum p v, t] = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; exact evalLayerFn_le_one F F.depth _)
  convert hba using 1
  funext v; set n := binLen (argSum p v)
  have hf := hcomp n v (fun i ↦ binLen_le_binLen_argSum v i)
  rw [← hf]; dsimp only [W_v, LayeredCircuit.evalNat]
  rw [binLen_widthWitness, ← F.hwidth n]; symm
  rw [← Finset.sum_subset (Finset.range_mono (F.circ n).hout_le)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hto : t < (F.circ n).outWidth := Finset.mem_range.mp ht
    have htw : t < (F.circ n).width := lt_of_lt_of_le hto (F.circ n).hout_le
    dsimp only [outBit, LayeredCircuit.evalOutBit]
    have h1 : circOutLt F ![argSum p v, t] = 1 := by simp [circOutLt, n, htw, hto]
    rw [h1, evalLayerFn_cons]
    simp only [one_ne_zero, ↓reduceIte, hto, ↓reduceDIte, F.hdepth n, n, htw]
  · intro t ht hnot
    rw [Finset.mem_range] at ht hnot
    dsimp only [outBit]
    have h0 : circOutLt F ![argSum p v, t] = 0 := by simp [circOutLt, n, ht, hnot]
    simp [h0]

/-- **Proposition 28 (Direct Completeness for `ACDL_C`)**: every function computed by a
polynomial-size, constant-depth `AC⁰` circuit family `F` belongs to `ACDL_F`. -/
theorem inACDLWith_of_computes {p : ℕ} {F : LayeredCircuitFam p} (hAC : F.IsPureAC)
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InACDLWith (circOfFamily F) f :=
  inODEAlg_of_computes F (Or.inl hAC) hcomp

/-- **Proposition 31 (Direct Completeness for `TCDL_C`)**: every function computed by a
polynomial-size, constant-depth `TC⁰` circuit family `F` (with `MAJ` gates) belongs to `TCDL_F`. -/
theorem inTCDLWith_of_computes {p : ℕ} {F : LayeredCircuitFam p}
    {f : (Fin p → ℕ) → ℕ} (hcomp : F.Computes f) :
    InTCDLWith (circOfFamily F) f :=
  inODEAlg_of_computes F (Or.inr rfl) hcomp

/-! ### Immediate Uniform Completeness Consequences (`FAC⁰ ⊆ ACDL`, `FTC⁰ ⊆ TCDL*`) -/

/-- `FAC⁰ ⊆ ACDL` (via Barrington–Immerman–Straubing + Proposition 28 + Remark 27). -/
theorem inACDL_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) : InACDL f :=
  let ⟨_, hAC, hU, hC⟩ := hf
  inACDL_of_inACDLWith_foUniform (isFOUniform_of_isDlogtimeUniform hU)
    (inACDLWith_of_computes hAC hC)

/-- `FAC⁰ ⊆ A₀` (completeness direction of Theorem 8). -/
theorem inA0_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) : InA0 f :=
  (inA0_iff_inACDL f).mpr (inACDL_of_inFAC0 hf)

/-- `FAC⁰ ⊆ ACDL₁` (completeness direction of Corollary 19). -/
theorem inACDL1_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) : InACDL1 f :=
  (inACDL_iff_inACDL1 f).mp (inACDL_of_inFAC0 hf)

/-- `FTC⁰ ⊆ TCDL*` (via Barrington–Immerman–Straubing + Proposition 31 + Remark 27). -/
theorem inTCDLStar_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) : InTCDLStar f :=
  let ⟨_, hU, hC⟩ := hf
  inTCDLStar_of_inTCDLWith_foUniform (isFOUniform_of_isDlogtimeUniform hU)
    (inTCDLWith_of_computes hC)

/-- `FTC⁰ ⊆ TC₀`. -/
theorem inTC0_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) : InTC0 f :=
  (inTC0_iff_inTCDLStar f).mpr (inTCDLStar_of_inFTC0 hf)

/-- `FTC⁰ ⊆ TCDL` (completeness direction of Theorem 22). -/
theorem inTCDL_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) : InTCDL f :=
  (inTCDL_iff_inTCDLStar f).mpr (inTCDLStar_of_inFTC0 hf)

/-- `FTC⁰ ⊆ TCDL₁*` (completeness direction of Corollary 26). -/
theorem inTCDL1Star_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) : InTCDL1Star f :=
  (inTC0_iff_inTCDL1Star f).mp (inTC0_of_inFTC0 hf)

end Papers.lipics_mfcs_2024_10
