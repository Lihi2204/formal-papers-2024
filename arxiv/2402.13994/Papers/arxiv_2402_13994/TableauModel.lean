module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, Jacek Horecki, Konrad Deka, Jan
   Tulowiecki, "Clifford circuits over non-cyclic abelian groups", arXiv:2402.13994,
   https://arxiv.org/abs/2402.13994. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.StabilizerTheory
public import Papers.arxiv_2402_13994.SymplecticAction

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13994.Gates
import Papers.arxiv_2402_13994.PauliClifford

/-!
# Computable Classical Tableau Simulator for Finite Abelian Groups

This module defines the computable integer-tableau simulator and proves its single-row and
single-gate semantic soundness over canonical modular product groups
`ModGroup q = (k : Fin d) → Multiplicative (ZMod (q k))`, supporting the Section 3 Generalized
Gottesman–Knill theorem (`main.tex:393-396`) of Milo Moses, Jacek Horecki, Konrad Deka, and
Jan Tułowiecki, *Clifford circuits over non-cyclic abelian groups* (`arXiv:2402.13994`).

## Main definitions

- `ModGroup`: the canonical modular product group $\prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{q_k}$.
- `PauliRow`, `pauliRowPairing`, `mulPauliRow`, `zpowPauliRow`: computable integer-vector
  representation of generalized Pauli operators with phases modulo $2 q_0$.
- `ClassicalCliffordGate`, `applyCliffordToRow`, `initTableau`, `simStep`, `simCircuit`:
  computable classical Clifford tableau simulator.
- `augTableau`, `bezoutRowStep`, `elimCol`, `hermiteReduceAux`, `hermiteReduce`, `simMeasureProb`:
  computable Hermite normal form row reduction and exact rational Born-rule readout.
- `simTotalSteps`: explicit computable arithmetic-operation counter.
- `evalPauliRow`, `ClassicalGateImplements`: semantic evaluation into `UnitaryOp (ModGroup q)`.

## Main results

- `simTotalSteps_le`: explicit polynomial step bound $20(|L| + 1)(d + 1)^3$.
- `evalPauliRow_mul`, `evalPauliRow_zpow`: exact homomorphism laws for computable row arithmetic.
- `exists_classicalGate_of_elementary`, `evalPauliRow_applyCliffordToRow`: exactness of classical
  Clifford gate conjugation on `PauliRow`.
- `closure_initTableau`: `initTableau d` generates `ketOneStabilizer (ModGroup q)`.

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
- M. Van den Nest, *Efficient classical simulations of quantum Fourier transforms and normalizer
  circuits over Abelian groups*, Quantum Inf. Comput. 13 (2013), 1007–1037.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-! ### Canonical modular group and computable classical tableau data structures -/

/-- The canonical modular product group $\prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{q_k}$. -/
public abbrev ModGroup {d : ℕ} (q : Fin d → ℕ) :=
  (k : Fin d) → Multiplicative (ZMod (q k))

/-- Computable integer-vector encoding of a generalized Pauli operator
$\zeta_{2 q_0}^{\mathrm{phase}} X_{\mathrm{xVec}} Z_{\mathrm{zVec}}$ over `ModGroup q`. -/
@[ext]
public structure PauliRow (d : ℕ) where
  /-- Shift exponent vector in $\mathbb{Z}^d$. -/
  xVec : Fin d → ℤ
  /-- Character exponent vector in $\mathbb{Z}^d$. -/
  zVec : Fin d → ℤ
  /-- Phase exponent modulo $2 q_0$. -/
  phase : ℤ

/-- Computable bilinear phase pairing $2 \sum_{k=0}^{d-1} (q_0 / q_k) z_k x_k$ in $\mathbb{Z}$. -/
@[expose] public def pauliRowPairing {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (z x : Fin d → ℤ) : ℤ :=
  2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * z k * x k

/-- Computable multiplication of two `PauliRow` entries modulo $2 q_0$. -/
@[expose] public def mulPauliRow {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (r₁ r₂ : PauliRow d) : PauliRow d where
  xVec k := r₁.xVec k + r₂.xVec k
  zVec k := r₁.zVec k + r₂.zVec k
  phase := (r₁.phase + r₂.phase + pauliRowPairing q q₀ r₁.zVec r₂.xVec) % (2 * (q₀ : ℤ))

/-- Computable integer power $r^t$ of a `PauliRow` in $O(d)$ arithmetic operations. -/
@[expose] public def zpowPauliRow {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (r : PauliRow d) (t : ℤ) : PauliRow d where
  xVec k := t * r.xVec k
  zVec k := t * r.zVec k
  phase := (t * r.phase + (t * (t - 1) / 2) * pauliRowPairing q q₀ r.zVec r.xVec) % (2 * (q₀ : ℤ))

/-- Computable classical specification of a Clifford gate by its conjugation images on the $2d$
standard Pauli generators $X_{e_k}$ and $Z_{e_k}$. -/
@[ext]
public structure ClassicalCliffordGate (d : ℕ) where
  /-- Conjugation images $U X_{e_k} U^\dagger$ for $k \in \mathrm{Fin}\,d$. -/
  xImg : Fin d → PauliRow d
  /-- Conjugation images $U Z_{e_k} U^\dagger$ for $k \in \mathrm{Fin}\,d$. -/
  zImg : Fin d → PauliRow d

/-- Computable action of a `ClassicalCliffordGate` on a `PauliRow` in $O(d^2)$ integer ops. -/
@[expose] public def applyCliffordToRow {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (g : ClassicalCliffordGate d) (r : PauliRow d) : PauliRow d :=
  let init : PauliRow d := { xVec := 0, zVec := 0, phase := r.phase % (2 * (q₀ : ℤ)) }
  let afterX := (List.finRange d).foldl
    (fun acc k ↦ mulPauliRow q q₀ acc (zpowPauliRow q q₀ (g.xImg k) (r.xVec k))) init
  (List.finRange d).foldl
    (fun acc k ↦ mulPauliRow q q₀ acc (zpowPauliRow q q₀ (g.zImg k) (r.zVec k))) afterX

/-- Initial classical stabilizer tableau representing $\ket{1}$:
$Z_{e_k}$ for $k \in \mathrm{Fin}\,d$. -/
@[expose] public def initTableau (d : ℕ) : Fin d → PauliRow d :=
  fun k ↦ { xVec := 0, zVec := fun j ↦ if j = k then 1 else 0, phase := 0 }

/-- Single-gate classical tableau update ($O(d^3)$ integer operations). -/
@[expose] public def simStep {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (g : ClassicalCliffordGate d) (tab : Fin d → PauliRow d) : Fin d → PauliRow d :=
  fun i ↦ applyCliffordToRow q q₀ g (tab i)

/-- Classical simulation of a list of `ClassicalCliffordGate`s on a tableau. -/
@[expose] public def simCircuit {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (gates : List (ClassicalCliffordGate d)) (tab : Fin d → PauliRow d) : Fin d → PauliRow d :=
  gates.foldr (simStep q q₀) tab

/-- Augment the $d$ tableau rows with the $d$ trivial modulus rows $T_k = (q_k e_k, 0, 0)$. -/
@[expose] public def augTableau {d : ℕ} (q : Fin d → ℕ) (tab : Fin d → PauliRow d) :
    Fin (2 * d) → PauliRow d :=
  fun i ↦
    if h : i.1 < d then tab ⟨i.1, h⟩
    else { xVec := fun k ↦ if k.1 = i.1 - d then (q k : ℤ) else 0, zVec := 0, phase := 0 }

/-- Single unimodular $2 \times 2$ Bézout row-elimination step on rows $(a, b)$ at column $j$. -/
@[expose] public def bezoutRowStep {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (rows : Fin (2 * d) → PauliRow d) (a b : Fin (2 * d)) (j : Fin d) :
    Fin (2 * d) → PauliRow d :=
  let ra := rows a
  let rb := rows b
  let u := ra.xVec j
  let v := rb.xVec j
  if v = 0 then rows
  else
    let g : ℤ := (Int.gcd u v : ℤ)
    let α := Int.gcdA u v
    let β := Int.gcdB u v
    let p := -(v / g)
    let s := u / g
    let ra' := mulPauliRow q q₀ (zpowPauliRow q q₀ ra α) (zpowPauliRow q q₀ rb β)
    let rb' := mulPauliRow q q₀ (zpowPauliRow q q₀ ra p) (zpowPauliRow q q₀ rb s)
    Function.update (Function.update rows a ra') b rb'

/-- Eliminate column $j$ in all rows $b > j$ and ensure positive diagonal at row $j$. -/
@[expose] public def elimCol {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ) (j : Fin d)
    (rows : Fin (2 * d) → PauliRow d) : Fin (2 * d) → PauliRow d :=
  let a : Fin (2 * d) := ⟨j.1, by omega⟩
  let swept := ((List.finRange (2 * d)).filter (fun b ↦ j.1 < b.1)).foldl
    (fun cur b ↦ bezoutRowStep q q₀ cur a b j) rows
  if (swept a).xVec j < 0 then
    Function.update swept a (zpowPauliRow q q₀ (swept a) (-1))
  else swept

/-- Recursive prefix Hermite reduction on columns $0, \dots, m - 1$. -/
@[expose] public def hermiteReduceAux {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (rows : Fin (2 * d) → PauliRow d) : (m : ℕ) → m ≤ d → Fin (2 * d) → PauliRow d
  | 0, _ => rows
  | m + 1, hm => elimCol q q₀ ⟨m, hm⟩ (hermiteReduceAux q q₀ rows m (by omega))

/-- Computable integer Hermite normal form reduction of $2d$ augmented Pauli rows. -/
@[expose] public def hermiteReduce {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (rows : Fin (2 * d) → PauliRow d) : Fin (2 * d) → PauliRow d :=
  hermiteReduceAux q q₀ rows d (le_refl d)

/-- Computable Born-rule probability readout $\Pr(y) \in \mathbb{Q}$ from a classical tableau. -/
@[expose] public def simMeasureProb {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (tab : Fin d → PauliRow d) (y : Fin d → ℤ) : ℚ :=
  let red := hermiteReduce q q₀ (augTableau q tab)
  let ok : Bool := (List.finRange d).all fun i ↦
    let r := red ⟨d + i.1, by omega⟩
    decide (((r.phase + pauliRowPairing q q₀ r.zVec y) % (2 * (q₀ : ℤ))) = 0)
  if ok then
    ((∏ j : Fin d, ((q j : ℤ) / (red ⟨j.1, by omega⟩).xVec j).toNat : ℕ) : ℚ)⁻¹
  else 0

/-- Convert an element of `ModGroup q` to its canonical integer coordinate vector in $\mathbb{Z}^d$.
-/
@[expose] public def groupToVec {d : ℕ} (q : Fin d → ℕ) (g : ModGroup q) : Fin d → ℤ :=
  fun k ↦ ((Multiplicative.toAdd (g k)).val : ℤ)

/-- Explicit computable upper bound on the number of integer arithmetic operations executed by
`simCircuit` (for `circuitLen` gates) followed by `simMeasureProb`. -/
@[expose] public def simTotalSteps (d circuitLen : ℕ) : ℕ :=
  circuitLen * (4 * d ^ 2 * (d + 1)) + 8 * d ^ 2 * (d + 1) + 2 * d * (d + 1) + d

/-- Polynomial step-count bound for the classical simulator. -/
public theorem simTotalSteps_le (d circuitLen : ℕ) :
    simTotalSteps d circuitLen ≤ 20 * (circuitLen + 1) * (d + 1) ^ 3 := by
  unfold simTotalSteps
  have h1 : 4 * d ^ 2 * (d + 1) ≤ 20 * (d + 1) ^ 3 := by nlinarith [sq_nonneg d]
  have h2 : 8 * d ^ 2 * (d + 1) + 2 * d * (d + 1) + d ≤ 20 * (d + 1) ^ 3 := by
    nlinarith [sq_nonneg d]
  have h3 : circuitLen * (4 * d ^ 2 * (d + 1)) ≤ circuitLen * (20 * (d + 1) ^ 3) :=
    Nat.mul_le_mul_left circuitLen h1
  linarith

/-- Shift-vector projection of `mulPauliRow`. -/
public theorem mulPauliRow_xVec {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (r₁ r₂ : PauliRow d) (k : Fin d) :
    (mulPauliRow q q₀ r₁ r₂).xVec k = r₁.xVec k + r₂.xVec k := by rfl

/-- Shift-vector projection of `zpowPauliRow`. -/
public theorem zpowPauliRow_xVec {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (r : PauliRow d) (t : ℤ) (k : Fin d) :
    (zpowPauliRow q q₀ r t).xVec k = t * r.xVec k := by rfl

/-- Top $d$ rows of `augTableau q tab` equal `tab`. -/
public theorem augTableau_of_lt {d : ℕ} (q : Fin d → ℕ) (tab : Fin d → PauliRow d)
    {i : Fin (2 * d)} (h : i.1 < d) :
    augTableau q tab i = tab ⟨i.1, h⟩ := by
  simp [augTableau, h]

/-- Bottom $d$ rows of `augTableau q tab` are the trivial modulus rows $T_k = (q_k e_k, 0, 0)$. -/
public theorem augTableau_of_ge {d : ℕ} (q : Fin d → ℕ) (tab : Fin d → PauliRow d)
    {i : Fin (2 * d)} (h : ¬ i.1 < d) :
    augTableau q tab i =
      { xVec := fun k ↦ if k.1 = i.1 - d then (q k : ℤ) else 0, zVec := 0, phase := 0 } := by
  simp [augTableau, h]

/-- `bezoutRowStep` is a no-op when `(rows b).xVec j = 0`. -/
public theorem bezoutRowStep_of_xVec_eq_zero {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (rows : Fin (2 * d) → PauliRow d) (a b : Fin (2 * d)) (j : Fin d)
    (hv : (rows b).xVec j = 0) :
    bezoutRowStep q q₀ rows a b j = rows := by
  simp [bezoutRowStep, hv]

/-- Explicit $2 \times 2$ unimodular update formula for `bezoutRowStep` when
`(rows b).xVec j ≠ 0`. -/
public theorem bezoutRowStep_of_xVec_ne_zero {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (rows : Fin (2 * d) → PauliRow d) (a b : Fin (2 * d)) (j : Fin d)
    (hv : (rows b).xVec j ≠ 0) :
    let u := (rows a).xVec j
    let v := (rows b).xVec j
    let g : ℤ := (Int.gcd u v : ℤ)
    let ra' := mulPauliRow q q₀ (zpowPauliRow q q₀ (rows a) (Int.gcdA u v))
      (zpowPauliRow q q₀ (rows b) (Int.gcdB u v))
    let rb' := mulPauliRow q q₀ (zpowPauliRow q q₀ (rows a) (-(v / g)))
      (zpowPauliRow q q₀ (rows b) (u / g))
    bezoutRowStep q q₀ rows a b j = Function.update (Function.update rows a ra') b rb' := by
  simp [bezoutRowStep, hv]

/-- Characterization of `elimCol` in terms of its `foldl` sweep and optional sign flip. -/
public theorem elimCol_eq_ite {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ) (j : Fin d)
    (rows : Fin (2 * d) → PauliRow d) :
    let a : Fin (2 * d) := ⟨j.1, by omega⟩
    let swept := ((List.finRange (2 * d)).filter (fun b ↦ j.1 < b.1)).foldl
      (fun cur b ↦ bezoutRowStep q q₀ cur a b j) rows
    elimCol q q₀ j rows =
      if (swept a).xVec j < 0 then
        Function.update swept a (zpowPauliRow q q₀ (swept a) (-1))
      else swept := by rfl

/-- Characterization of `simMeasureProb` in terms of `hermiteReduce` and `augTableau`. -/
public theorem simMeasureProb_eq_ite {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (tab : Fin d → PauliRow d) (y : Fin d → ℤ) :
    let red := hermiteReduce q q₀ (augTableau q tab)
    simMeasureProb q q₀ tab y =
      if ((List.finRange d).all fun i ↦
        let r := red ⟨d + i.1, by omega⟩
        decide (((r.phase + pauliRowPairing q q₀ r.zVec y) % (2 * (q₀ : ℤ))) = 0))
      then ((∏ j : Fin d, ((q j : ℤ) / (red ⟨j.1, by omega⟩).xVec j).toNat : ℕ) : ℚ)⁻¹
      else 0 := by rfl

/-! ### Semantic evaluation of `PauliRow` into `UnitaryOp (ModGroup q)` -/

/-- Canonical primitive $(2 q_0)$-th root of unity $\zeta_{2 q_0} = e^{i \pi / q_0} \in U(1)$. -/
public noncomputable def root2q (q₀ : ℕ) : Circle :=
  Circle.exp (Real.pi / (q₀ : ℝ))

private theorem root2q_pow_two_mul {q₀ : ℕ} (hq₀ : 0 < q₀) :
    root2q q₀ ^ (2 * q₀) = 1 := by
  rw [root2q, ← Circle.exp_natCast_mul]
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_one]
  have hne : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne'
  have harg : ((2 * q₀ : ℕ) : ℝ) * (Real.pi / (q₀ : ℝ)) = 2 * Real.pi := by
    push_cast; field_simp [hne]
  rw [harg]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- Integer powers of `root2q q₀` equal $1$ iff the exponent is divisible by $2 q_0$. -/
public theorem root2q_zpow_eq_one_iff {q₀ : ℕ} (hq₀ : 0 < q₀) (n : ℤ) :
    root2q q₀ ^ n = 1 ↔ (2 * (q₀ : ℤ)) ∣ n := by
  constructor
  · intro h
    have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) h
    rw [root2q, ← Circle.exp_intCast_mul, Circle.coe_exp, Circle.coe_one,
      Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hqC : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne'
    have h2 : (n : ℂ) = ((2 * (q₀ : ℤ) * m : ℤ) : ℂ) := by
      push_cast at hm ⊢
      have hmul : (n : ℂ) * (Real.pi / q₀) * Complex.I =
          (2 * (q₀ : ℂ) * m) * (Real.pi / q₀) * Complex.I := by
        calc (n : ℂ) * (Real.pi / q₀) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * (q₀ : ℂ) * m) * (Real.pi / q₀) * Complex.I := by field_simp [hqC]
      have hfac : (Real.pi : ℂ) / (q₀ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (div_ne_zero hpi hqC) hI
      exact mul_right_cancel₀ hfac (by linear_combination hmul)
    exact ⟨m, Int.cast_injective h2⟩
  · rintro ⟨m, rfl⟩
    rw [show (2 * (q₀ : ℤ)) * m = ((2 * q₀ : ℕ) : ℤ) * m by push_cast; ring, zpow_mul,
      zpow_natCast, root2q_pow_two_mul hq₀, one_zpow]

private theorem root2q_zpow_mod {q₀ : ℕ} (hq₀ : 0 < q₀) (n : ℤ) :
    root2q q₀ ^ (n % (2 * (q₀ : ℤ))) = root2q q₀ ^ n := by
  have hdiv : n = (2 * (q₀ : ℤ)) * (n / (2 * (q₀ : ℤ))) + n % (2 * (q₀ : ℤ)) := by
    linarith [Int.emod_add_ediv_mul n (2 * (q₀ : ℤ))]
  conv_rhs => rw [hdiv, zpow_add]
  have h1 : root2q q₀ ^ ((2 * (q₀ : ℤ)) * (n / (2 * (q₀ : ℤ)))) = 1 :=
    (root2q_zpow_eq_one_iff hq₀ _).mpr ⟨_, rfl⟩
  rw [h1, one_mul]

/-- Every $(2 q_0)$-th root of unity in `Circle` is a power of `root2q q₀`. -/
private theorem exists_zpow_root2q {q₀ : ℕ} (hq₀ : 0 < q₀) {ζ : Circle}
    (hζ : ζ ^ (2 * q₀) = 1) : ∃ p : ℤ, root2q q₀ ^ p = ζ := by
  have h2q_pos : 0 < 2 * q₀ := by omega
  have : NeZero (2 * q₀) := ⟨h2q_pos.ne'⟩
  let f : Fin (2 * q₀) → rootsOfUnity (2 * q₀) ℂ := fun p ↦
    ⟨Units.mk0 ((root2q q₀ ^ p.1 : Circle) : ℂ) (Circle.coe_ne_zero _), by
      rw [mem_rootsOfUnity]; apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← Circle.coe_pow, ← pow_mul, mul_comm p.1, pow_mul, root2q_pow_two_mul hq₀, one_pow,
        Circle.coe_one]⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hC : ((root2q q₀ ^ a.1 : Circle) : ℂ) = ((root2q q₀ ^ b.1 : Circle) : ℂ) :=
      congrArg (fun u : rootsOfUnity (2 * q₀) ℂ ↦ (u.1 : ℂ)) hab
    have hCirc : root2q q₀ ^ (a.1 : ℤ) = root2q q₀ ^ (b.1 : ℤ) := by
      simpa using Circle.ext hC
    have hdiff : root2q q₀ ^ ((a.1 : ℤ) - (b.1 : ℤ)) = 1 := by
      rw [zpow_sub, hCirc, mul_inv_cancel]
    obtain ⟨m, hm⟩ := (root2q_zpow_eq_one_iff hq₀ _).mp hdiff
    have ha := a.2; have hb := b.2
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt <;> nlinarith
    have hab_eq : (a.1 : ℤ) = (b.1 : ℤ) := by rw [hm0, mul_zero] at hm; omega
    exact Fin.ext (Int.ofNat.inj hab_eq)
  have hfin : Finite (rootsOfUnity (2 * q₀) ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity]; exact h2q_pos.ne')
  let : Fintype (rootsOfUnity (2 * q₀) ℂ) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin (2 * q₀)) = Fintype.card (rootsOfUnity (2 * q₀) ℂ) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  let u : rootsOfUnity (2 * q₀) ℂ :=
    ⟨Units.mk0 (ζ : ℂ) (Circle.coe_ne_zero ζ), by
      rw [mem_rootsOfUnity]; apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← Circle.coe_pow, hζ, Circle.coe_one]⟩
  obtain ⟨p, hp⟩ := hsurj u
  refine ⟨(p.1 : ℤ), Circle.ext ?_⟩
  have h1 := congrArg (fun v : rootsOfUnity (2 * q₀) ℂ ↦ (v.1 : ℂ)) hp
  simpa [f, u] using h1

/-- Interpret an integer vector $x \in \mathbb{Z}^d$ in `ModGroup q`. -/
@[expose] public def vecToGroup {d : ℕ} (q : Fin d → ℕ) (x : Fin d → ℤ) : ModGroup q :=
  fun k ↦ Multiplicative.ofAdd (x k : ZMod (q k))

/-- Coordinate evaluation of `vecToGroup`. -/
public theorem vecToGroup_apply {d : ℕ} (q : Fin d → ℕ) (x : Fin d → ℤ) (k : Fin d) :
    vecToGroup q x k = Multiplicative.ofAdd (x k : ZMod (q k)) := by rfl

/-- `vecToGroup q 0 = 1`. -/
public theorem vecToGroup_zero {d : ℕ} (q : Fin d → ℕ) : vecToGroup q 0 = 1 := by
  ext k; simp [vecToGroup]

/-- `vecToGroup q` sends vector addition to multiplication in `ModGroup q`. -/
public theorem vecToGroup_add {d : ℕ} (q : Fin d → ℕ) (x y : Fin d → ℤ) :
    vecToGroup q (x + y) = vecToGroup q x * vecToGroup q y := by
  ext k; simp [vecToGroup, ofAdd_add]

private theorem vecToGroup_zsmul {d : ℕ} (q : Fin d → ℕ) (t : ℤ) (x : Fin d → ℤ) :
    vecToGroup q (fun k ↦ t * x k) = vecToGroup q x ^ t := by
  ext k
  change Multiplicative.ofAdd ((t * x k : ℤ) : ZMod (q k)) =
    (Multiplicative.ofAdd (x k : ZMod (q k))) ^ t
  rw [Int.cast_mul, ← zsmul_eq_mul, ofAdd_zsmul]

private theorem vecToGroup_groupToVec {d : ℕ} {q : Fin d → ℕ}
    (hq : ∀ k, 0 < q k) (g : ModGroup q) :
    vecToGroup q (groupToVec q g) = g := by
  ext k
  have : NeZero (q k) := ⟨(hq k).ne'⟩
  simp [vecToGroup, groupToVec]

/-- Interpret an integer vector $z \in \mathbb{Z}^d$ as a character of `ModGroup q`. -/
private noncomputable def vecToChar {d : ℕ} (q : Fin d → ℕ) (q₀ : ℕ)
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (z : Fin d → ℤ) : Char (ModGroup q) where
  toFun g :=
    Units.mk0 ((root2q q₀ ^ pauliRowPairing q q₀ z (groupToVec q g) : Circle) : ℂ)
      (Circle.coe_ne_zero _)
  map_one' := by
    apply Units.ext
    simp [pauliRowPairing, groupToVec]
  map_mul' g₁ g₂ := by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, ← Circle.coe_mul, ← zpow_add]
    have hdiff : (2 * (q₀ : ℤ)) ∣
        (pauliRowPairing q q₀ z (groupToVec q (g₁ * g₂)) -
          (pauliRowPairing q q₀ z (groupToVec q g₁) +
            pauliRowPairing q q₀ z (groupToVec q g₂))) := by
      simp only [pauliRowPairing, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine mul_dvd_mul_left 2 (Finset.dvd_sum fun k _ ↦ ?_)
      have hqk_pos : 0 < q k := (hq k).1
      have : NeZero (q k) := ⟨hqk_pos.ne'⟩
      have hdvd_k : (q k : ℤ) ∣
          (groupToVec q (g₁ * g₂) k - (groupToVec q g₁ k + groupToVec q g₂ k)) := by
        simp only [groupToVec, Pi.mul_apply, toAdd_mul]
        have hval := ZMod.val_add (Multiplicative.toAdd (g₁ k)) (Multiplicative.toAdd (g₂ k))
        rw [hval]
        set a := (Multiplicative.toAdd (g₁ k)).val
        set b := (Multiplicative.toAdd (g₂ k)).val
        have hmod : (q k : ℤ) * (((a + b) / q k : ℕ) : ℤ) + (((a + b) % q k : ℕ) : ℤ) =
            (a : ℤ) + (b : ℤ) := by
          exact_mod_cast Nat.div_add_mod (a + b) (q k)
        refine ⟨-(((a + b) / q k : ℕ) : ℤ), ?_⟩
        linarith
      obtain ⟨t, ht⟩ := hdvd_k
      have hmul_eq : ((q₀ / q k : ℕ) : ℤ) * (q k : ℤ) = (q₀ : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (hq k).2
      refine ⟨z k * t, ?_⟩
      calc ((q₀ / q k : ℕ) : ℤ) * z k *
              (groupToVec q (g₁ * g₂) k - (groupToVec q g₁ k + groupToVec q g₂ k))
          = ((q₀ / q k : ℕ) : ℤ) * z k * ((q k : ℤ) * t) := by rw [ht]
        _ = (((q₀ / q k : ℕ) : ℤ) * (q k : ℤ)) * (z k * t) := by ring
        _ = (q₀ : ℤ) * (z k * t) := by rw [hmul_eq]
    by_cases hq0 : q₀ = 0
    · subst hq0
      simp only [pauliRowPairing, Nat.zero_div, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero]
    · have hq0_pos : 0 < q₀ := Nat.pos_of_ne_zero hq0
      have h1 := (root2q_zpow_eq_one_iff hq0_pos _).mpr hdiff
      rw [zpow_sub] at h1
      exact congrArg (fun c : Circle ↦ (c : ℂ)) (eq_of_mul_inv_eq_one h1)

private theorem charCircle_vecToChar_vecToGroup {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)]
    {q₀ : ℕ} (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (z x : Fin d → ℤ) :
    charCircle (vecToChar q q₀ hq z) (vecToGroup q x) =
      root2q q₀ ^ pauliRowPairing q q₀ z x := by
  apply Circle.ext
  rw [coe_charCircle]
  have hdiff : (2 * (q₀ : ℤ)) ∣
      (pauliRowPairing q q₀ z (groupToVec q (vecToGroup q x)) - pauliRowPairing q q₀ z x) := by
    simp only [pauliRowPairing, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_dvd_mul_left 2 (Finset.dvd_sum fun k _ ↦ ?_)
    have hdvd_k : (q k : ℤ) ∣ (groupToVec q (vecToGroup q x) k - x k) := by
      have hcast : ((groupToVec q (vecToGroup q x) k - x k : ℤ) : ZMod (q k)) = 0 := by
        simp [groupToVec, vecToGroup]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    obtain ⟨t, ht⟩ := hdvd_k
    have hmul_eq : ((q₀ / q k : ℕ) : ℤ) * (q k : ℤ) = (q₀ : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hq k).2
    refine ⟨z k * t, ?_⟩
    calc ((q₀ / q k : ℕ) : ℤ) * z k * (groupToVec q (vecToGroup q x) k - x k)
        = ((q₀ / q k : ℕ) : ℤ) * z k * ((q k : ℤ) * t) := by rw [ht]
      _ = (((q₀ / q k : ℕ) : ℤ) * (q k : ℤ)) * (z k * t) := by ring
      _ = (q₀ : ℤ) * (z k * t) := by rw [hmul_eq]
  have h1 := (root2q_zpow_eq_one_iff hq₀ _).mpr hdiff
  rw [zpow_sub] at h1
  exact congrArg (fun c : Circle ↦ (c : ℂ)) (eq_of_mul_inv_eq_one h1)

private theorem vecToChar_zero {d : ℕ} {q : Fin d → ℕ} {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) : vecToChar q q₀ hq 0 = 1 := by
  apply MonoidHom.ext; intro g; apply Units.ext
  simp [vecToChar, pauliRowPairing]

private theorem vecToChar_add {d : ℕ} {q : Fin d → ℕ} {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (z₁ z₂ : Fin d → ℤ) :
    vecToChar q q₀ hq (z₁ + z₂) = vecToChar q q₀ hq z₁ * vecToChar q q₀ hq z₂ := by
  apply MonoidHom.ext; intro g; apply Units.ext
  simp only [vecToChar, MonoidHom.mul_apply, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_mk0, ← Circle.coe_mul, ← zpow_add]
  congr 2
  simp only [pauliRowPairing, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

private theorem vecToChar_zsmul {d : ℕ} {q : Fin d → ℕ} {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (t : ℤ) (z : Fin d → ℤ) :
    vecToChar q q₀ hq (fun k ↦ t * z k) = vecToChar q q₀ hq z ^ t := by
  apply MonoidHom.ext; intro g; apply Units.ext
  have hpow : (vecToChar q q₀ hq z ^ t) g = (vecToChar q q₀ hq z g) ^ t := by
    induction t using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, MonoidHom.mul_apply, zpow_add_one, ih]
    | pred n ih => rw [zpow_sub_one, MonoidHom.mul_apply, MonoidHom.inv_apply, zpow_sub_one, ih]
  rw [hpow]
  simp only [vecToChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, ← Circle.coe_zpow, ← zpow_mul]
  congr 2
  simp only [pauliRowPairing]
  calc 2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * (t * z k) * groupToVec q g k
      = ∑ k : Fin d, 2 * (((q₀ / q k : ℕ) : ℤ) * (t * z k) * groupToVec q g k) := by
          rw [Finset.mul_sum]
    _ = ∑ k : Fin d, t * (2 * (((q₀ / q k : ℕ) : ℤ) * z k * groupToVec q g k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = t * (2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * z k * groupToVec q g k) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * z k * groupToVec q g k) * t := mul_comm _ _

/-- Every character of `ModGroup q` is of the form `vecToChar q q₀ hq z`. -/
private theorem exists_vecToChar {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (χ : Char (ModGroup q)) :
    ∃ z : Fin d → ℤ, vecToChar q q₀ hq z = χ := by
  let eGen : Fin d → ModGroup q := fun k j ↦
    if j = k then Multiplicative.ofAdd (1 : ZMod (q j)) else 1
  have hgen_pow : ∀ k : Fin d, (χ (eGen k) : ℂ) ^ (q k) = 1 := by
    intro k
    have hpow1 : eGen k ^ (q k) = 1 := by
      funext j
      change (eGen k j) ^ (q k) = 1
      by_cases hjk : j = k
      · subst hjk
        simp only [eGen, ↓reduceIte]
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
      · simp [eGen, hjk]
    have h1 := congrArg (fun g ↦ (χ g : ℂ)) hpow1
    simpa [map_pow] using h1
  have hex_k : ∀ k : Fin d, ∃ zk : ℤ,
      ((root2q q₀ ^ (2 * ((q₀ / q k : ℕ) : ℤ) * zk) : Circle) : ℂ) = (χ (eGen k) : ℂ) := by
    intro k
    have hpow2q : (charCircle χ (eGen k)) ^ (2 * q₀) = 1 := by
      apply Circle.ext
      rw [Circle.coe_pow, coe_charCircle, Circle.coe_one]
      obtain ⟨m, hm⟩ := (hq k).2
      rw [hm, show 2 * (q k * m) = q k * (2 * m) by ring, pow_mul, hgen_pow k, one_pow]
    obtain ⟨p, hp⟩ := exists_zpow_root2q hq₀ hpow2q
    have hq_pow : root2q q₀ ^ (p * (q k : ℤ)) = 1 := by
      rw [zpow_mul, hp, zpow_natCast]
      apply Circle.ext
      rw [Circle.coe_pow, coe_charCircle, Circle.coe_one, hgen_pow k]
    obtain ⟨t, ht⟩ := (root2q_zpow_eq_one_iff hq₀ _).mp hq_pow
    have hmul_eq : ((q₀ / q k : ℕ) : ℤ) * (q k : ℤ) = (q₀ : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hq k).2
    have hpk : p = 2 * ((q₀ / q k : ℕ) : ℤ) * t := by
      have hqk_ne : (q k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hq k).1.ne'
      have h1 : p * (q k : ℤ) = (2 * ((q₀ / q k : ℕ) : ℤ) * t) * (q k : ℤ) := by
        calc p * (q k : ℤ) = 2 * (q₀ : ℤ) * t := ht
          _ = 2 * (((q₀ / q k : ℕ) : ℤ) * (q k : ℤ)) * t := by rw [hmul_eq]
          _ = (2 * ((q₀ / q k : ℕ) : ℤ) * t) * (q k : ℤ) := by ring
      exact mul_right_cancel₀ hqk_ne h1
    refine ⟨t, ?_⟩
    rw [← hpk, hp, coe_charCircle]
  choose z hz using hex_k
  refine ⟨z, ?_⟩
  apply MonoidHom.ext; intro g
  have hg_prod : g = ∏ k : Fin d, (eGen k) ^ (Multiplicative.toAdd (g k)).val := by
    funext j
    rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp only [Pi.pow_apply, eGen, ↓reduceIte]
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    · intro k _ hkj; simp [eGen, Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hg_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_pow]
  congr 1
  apply Units.ext
  have hegen_vec : eGen k = vecToGroup q (fun j ↦ if j = k then 1 else 0) := by
    ext j; by_cases hjk : j = k <;> simp [eGen, vecToGroup, hjk]
  rw [hegen_vec, ← coe_charCircle, charCircle_vecToChar_vecToGroup hq₀ hq]
  have hpair : pauliRowPairing q q₀ z (fun j ↦ if j = k then 1 else 0) =
      2 * ((q₀ / q k : ℕ) : ℤ) * z k := by
    simp only [pauliRowPairing]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro j _ hjk; simp [hjk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hpair, ← hegen_vec, hz k]

/-- Semantic Pauli operator in `UnitaryOp (ModGroup q)` denoted by a computable `PauliRow d`. -/
public noncomputable def evalPauliRow {d : ℕ} (q : Fin d → ℕ) [∀ k, NeZero (q k)] (q₀ : ℕ)
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (r : PauliRow d) : UnitaryOp (ModGroup q) :=
  phaseOp (root2q q₀ ^ r.phase) * pauliX (vecToGroup q r.xVec) * pauliZ (vecToChar q q₀ hq r.zVec)

/-- Every `evalPauliRow` lies in `pauliGroup (ModGroup q)`. -/
public theorem evalPauliRow_mem_pauliGroup {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (r : PauliRow d) :
    evalPauliRow q q₀ hq r ∈ pauliGroup (ModGroup q) :=
  mem_pauliGroup_iff.mpr ⟨_, _, _, rfl⟩

/-- The $X$-shift projection of `evalPauliRow` is `vecToGroup q r.xVec`. -/
public theorem pauliXProj_evalPauliRow {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (r : PauliRow d)
    (hmem : evalPauliRow q q₀ hq r ∈ pauliGroup (ModGroup q)) :
    pauliXProj (ModGroup q) ⟨evalPauliRow q q₀ hq r, hmem⟩ = vecToGroup q r.xVec := by
  rw [pauliXProj_apply]
  exact (pauli_parts_eq (M := ⟨evalPauliRow q q₀ hq r, hmem⟩)
    (rfl : evalPauliRow q q₀ hq r = _)).2.1

/-- The trivial modulus row $T_m = (q_m e_m, 0, 0)$ evaluates to the identity unitary. -/
public theorem evalPauliRow_modRow_eq_one {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (m : ℕ) :
    evalPauliRow q q₀ hq
      { xVec := fun k ↦ if k.1 = m then (q k : ℤ) else 0, zVec := 0, phase := 0 } = 1 := by
  simp only [evalPauliRow, zpow_zero, phaseOp_one, one_mul, vecToChar_zero, pauliZ_one, mul_one]
  have hx1 : vecToGroup q (fun k ↦ if k.1 = m then (q k : ℤ) else 0) = 1 := by
    ext k; by_cases hk : k.1 = m <;> simp [vecToGroup, hk]
  rw [hx1, pauliX_one]

/-- A `PauliRow` with `r.xVec = 0` acts diagonally on computational basis kets `ket g`. -/
public theorem evalPauliRow_apply_ket_of_xVec_zero {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)]
    {q₀ : ℕ} (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) {r : PauliRow d} (hx : r.xVec = 0) (g : ModGroup q) :
    (evalPauliRow q q₀ hq r :
      EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) =
      ((root2q q₀ ^ (r.phase + pauliRowPairing q q₀ r.zVec (groupToVec q g)) : Circle) : ℂ) •
        ket g := by
  rw [evalPauliRow, hx, vecToGroup_zero, pauliX_one, mul_one, unitaryOp_mul_apply,
    pauliZ_ket, map_smul, phaseOp_apply, smul_smul, mul_comm, zpow_add, Circle.coe_mul]
  rfl

/-- `mulPauliRow` implements exact multiplication of generalized Pauli operators. -/
public theorem evalPauliRow_mul {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (r₁ r₂ : PauliRow d) :
    evalPauliRow q q₀ hq (mulPauliRow q q₀ r₁ r₂) =
      evalPauliRow q q₀ hq r₁ * evalPauliRow q q₀ hq r₂ := by
  simp only [evalPauliRow, mulPauliRow]
  have h1 : pauliZ (vecToChar q q₀ hq r₁.zVec) * phaseOp (root2q q₀ ^ r₂.phase) =
      phaseOp (root2q q₀ ^ r₂.phase) * pauliZ (vecToChar q q₀ hq r₁.zVec) :=
    (phaseOp_comm _ _).symm
  have h2 : pauliX (vecToGroup q r₁.xVec) * phaseOp (root2q q₀ ^ r₂.phase) =
      phaseOp (root2q q₀ ^ r₂.phase) * pauliX (vecToGroup q r₁.xVec) :=
    (phaseOp_comm _ _).symm
  have h3 : pauliX (vecToGroup q r₁.xVec) *
        phaseOp (charCircle (vecToChar q q₀ hq r₁.zVec) (vecToGroup q r₂.xVec)) =
      phaseOp (charCircle (vecToChar q q₀ hq r₁.zVec) (vecToGroup q r₂.xVec)) *
        pauliX (vecToGroup q r₁.xVec) := (phaseOp_comm _ _).symm
  have hpair := charCircle_vecToChar_vecToGroup hq₀ hq r₁.zVec r₂.xVec
  rw [root2q_zpow_mod hq₀, zpow_add, zpow_add, ← hpair]
  have hx : vecToGroup q (fun k ↦ r₁.xVec k + r₂.xVec k) =
      vecToGroup q r₁.xVec * vecToGroup q r₂.xVec := vecToGroup_add q r₁.xVec r₂.xVec
  have hz : vecToChar q q₀ hq (fun k ↦ r₁.zVec k + r₂.zVec k) =
      vecToChar q q₀ hq r₁.zVec * vecToChar q q₀ hq r₂.zVec := vecToChar_add hq r₁.zVec r₂.zVec
  rw [hx, hz, ← pauliX_mul, ← pauliZ_mul]
  symm
  calc (phaseOp (root2q q₀ ^ r₁.phase) * pauliX (vecToGroup q r₁.xVec) *
          pauliZ (vecToChar q q₀ hq r₁.zVec)) *
        (phaseOp (root2q q₀ ^ r₂.phase) * pauliX (vecToGroup q r₂.xVec) *
          pauliZ (vecToChar q q₀ hq r₂.zVec))
      = phaseOp (root2q q₀ ^ r₁.phase) * pauliX (vecToGroup q r₁.xVec) *
          (pauliZ (vecToChar q q₀ hq r₁.zVec) * phaseOp (root2q q₀ ^ r₂.phase)) *
          pauliX (vecToGroup q r₂.xVec) * pauliZ (vecToChar q q₀ hq r₂.zVec) := by
            simp only [mul_assoc]
    _ = phaseOp (root2q q₀ ^ r₁.phase) *
          (pauliX (vecToGroup q r₁.xVec) * phaseOp (root2q q₀ ^ r₂.phase)) *
          (pauliZ (vecToChar q q₀ hq r₁.zVec) * pauliX (vecToGroup q r₂.xVec)) *
          pauliZ (vecToChar q q₀ hq r₂.zVec) := by rw [h1]; simp only [mul_assoc]
    _ = phaseOp (root2q q₀ ^ r₁.phase) * phaseOp (root2q q₀ ^ r₂.phase) *
          (pauliX (vecToGroup q r₁.xVec) *
            phaseOp (charCircle (vecToChar q q₀ hq r₁.zVec) (vecToGroup q r₂.xVec))) *
          pauliX (vecToGroup q r₂.xVec) * pauliZ (vecToChar q q₀ hq r₁.zVec) *
          pauliZ (vecToChar q q₀ hq r₂.zVec) := by
            rw [h2, pauliZ_mul_pauliX]; simp only [mul_assoc]
    _ = phaseOp (root2q q₀ ^ r₁.phase * root2q q₀ ^ r₂.phase *
          charCircle (vecToChar q q₀ hq r₁.zVec) (vecToGroup q r₂.xVec)) *
          (pauliX (vecToGroup q r₁.xVec) * pauliX (vecToGroup q r₂.xVec)) *
          (pauliZ (vecToChar q q₀ hq r₁.zVec) * pauliZ (vecToChar q q₀ hq r₂.zVec)) := by
            rw [h3]; simp only [← mul_assoc, phaseOp_mul]

/-- `zpowPauliRow` implements exact integer exponentiation of generalized Pauli operators. -/
public theorem evalPauliRow_zpow {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (r : PauliRow d) (t : ℤ) :
    evalPauliRow q q₀ hq (zpowPauliRow q q₀ r t) = evalPauliRow q q₀ hq r ^ t := by
  have htwo_dvd : ∀ s : ℤ, (2 : ℤ) ∣ s * (s - 1) := fun s ↦ by
    rcases Int.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (s - 1), ?_⟩; subst hk; ring
    · refine ⟨s * k, ?_⟩; subst hk; ring
  have hstep : ∀ s : ℤ,
      evalPauliRow q q₀ hq (zpowPauliRow q q₀ r (s + 1)) =
        evalPauliRow q q₀ hq (zpowPauliRow q q₀ r s) * evalPauliRow q q₀ hq r := by
    intro s
    rw [← evalPauliRow_mul hq₀ hq]
    simp only [evalPauliRow, mulPauliRow, zpowPauliRow]
    have hx : (fun k ↦ (s + 1) * r.xVec k) = (fun k ↦ s * r.xVec k + r.xVec k) := by
      ext k; ring
    have hz : (fun k ↦ (s + 1) * r.zVec k) = (fun k ↦ s * r.zVec k + r.zVec k) := by
      ext k; ring
    rw [hx, hz]
    congr 3
    rw [root2q_zpow_mod hq₀, root2q_zpow_mod hq₀]
    have hmod_add : ∀ a b : ℤ, root2q q₀ ^ (a % (2 * (q₀ : ℤ)) + b) = root2q q₀ ^ (a + b) := by
      intro a b; rw [zpow_add, root2q_zpow_mod hq₀, ← zpow_add]
    rw [add_assoc, hmod_add, ← add_assoc]
    congr 1
    have hpair_s : pauliRowPairing q q₀ (fun k ↦ s * r.zVec k) r.xVec =
        s * pauliRowPairing q q₀ r.zVec r.xVec := by
      simp only [pauliRowPairing]
      calc 2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * (s * r.zVec k) * r.xVec k
          = ∑ k : Fin d, 2 * (((q₀ / q k : ℕ) : ℤ) * (s * r.zVec k) * r.xVec k) := by
              rw [Finset.mul_sum]
        _ = ∑ k : Fin d, s * (2 * (((q₀ / q k : ℕ) : ℤ) * r.zVec k * r.xVec k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = s * (2 * ∑ k : Fin d, ((q₀ / q k : ℕ) : ℤ) * r.zVec k * r.xVec k) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have htri : (s + 1) * (s + 1 - 1) / 2 = s * (s - 1) / 2 + s := by
      obtain ⟨m, hm⟩ := htwo_dvd s
      have h1 : (s + 1) * (s + 1 - 1) = 2 * (m + s) := by linarith
      rw [h1, hm, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hpair_s, htri]; ring
  have hzero : evalPauliRow q q₀ hq (zpowPauliRow q q₀ r 0) = 1 := by
    simp only [evalPauliRow, zpowPauliRow, zero_mul, Int.zero_ediv, add_zero, Int.zero_emod,
      zpow_zero, phaseOp_one, one_mul]
    have hx : (fun _ : Fin d ↦ (0 : ℤ)) = 0 := rfl
    rw [hx, vecToGroup_zero, vecToChar_zero, pauliX_one, pauliZ_one, mul_one]
  induction t using Int.induction_on with
  | zero => exact hzero
  | succ n ih =>
    rw [hstep, ih, zpow_add_one]
  | pred n ih =>
    have h1 := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h1
    rw [zpow_sub_one]
    exact mul_right_cancel (by rw [← h1, mul_assoc, inv_mul_cancel, mul_one])

/-! ### Soundness of classical Clifford gate updates -/

/-- A `ClassicalCliffordGate d` implements a unitary $U \in \mathrm{Cliff}(\mathrm{ModGroup}\,q)$
when its `xImg` and `zImg` rows match $U X_{e_k} U^{-1}$ and $U Z_{e_k} U^{-1}$. -/
public def ClassicalGateImplements {d : ℕ} (q : Fin d → ℕ) [∀ k, NeZero (q k)] (q₀ : ℕ)
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (cg : ClassicalCliffordGate d)
    (U : UnitaryOp (ModGroup q)) : Prop :=
  (∀ k : Fin d, evalPauliRow q q₀ hq (cg.xImg k) =
      U * pauliX (vecToGroup q (fun j ↦ if j = k then 1 else 0)) * U⁻¹) ∧
  (∀ k : Fin d, evalPauliRow q q₀ hq (cg.zImg k) =
      U * pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)) * U⁻¹)

/-- Every quadratic form value $\xi(g)$ on a group of exponent dividing $q_0$ satisfies
$\xi(g)^{2 q_0} = 1$. -/
private theorem quad_pow_two_mul_eq_one {G : Type*} [CommGroup G] [Finite G] {q₀ : ℕ}
    (hexp : ∀ g : G, g ^ q₀ = 1) (ξ : QuadraticFormG G) (g : G) :
    (ξ.toCircle g) ^ (2 * q₀) = 1 := by
  have hpow : ∀ n : ℕ, ξ (g ^ n) = ξ g ^ n * (ξ.bichar g g) ^ (n * (n - 1) / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_one (ξ (g ^ m * g))]
      have hb : ξ (g ^ m * g) = ξ (g ^ m) * ξ g * ξ.bichar (g ^ m) g := by
        rw [QuadraticFormG.bichar_apply, mul_comm (ξ (_ * _)), ← mul_assoc, mul_inv_cancel, one_mul]
      have hbm : ξ.bichar (g ^ m) g = (ξ.bichar g g) ^ m := by
        rw [ξ.bichar.symm, ← SymBichar.toChar_apply, map_pow, SymBichar.toChar_apply]
      have htri : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        cases m with
        | zero => simp
        | succ k =>
          have h1 : (k + 1) * k / 2 + (k + 1) = ((k + 1) * k + 2 * (k + 1)) / 2 := by omega
          have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          rw [Nat.add_sub_cancel, h1, h2]
      rw [mul_one, hb, ih, hbm, pow_succ, Nat.add_sub_cancel, ← htri, pow_add]
      ac_rfl
  have hb_q0 : (ξ.bichar g g) ^ q₀ = 1 := by
    rw [← SymBichar.toChar_apply, ← map_pow, hexp g, map_one]
  have h1 : (1 : ℂˣ) = ξ g ^ q₀ * (ξ.bichar g g) ^ (q₀ * (q₀ - 1) / 2) := by
    have := hpow q₀
    rw [hexp g, QuadraticFormG.map_one] at this
    exact this
  have hsq : (1 : ℂˣ) = ξ g ^ (2 * q₀) * (ξ.bichar g g) ^ (q₀ * (q₀ - 1)) := by
    have heven : 2 * (q₀ * (q₀ - 1) / 2) = q₀ * (q₀ - 1) := by
      have hdvd : 2 ∣ q₀ * (q₀ - 1) := by
        rcases Nat.even_or_odd q₀ with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨k * (q₀ - 1), ?_⟩; subst hk; ring
        · refine ⟨q₀ * k, ?_⟩; subst hk; rw [Nat.add_sub_cancel]; ring
      exact Nat.mul_div_cancel' hdvd
    calc (1 : ℂˣ) = 1 ^ 2 := (one_pow 2).symm
      _ = (ξ g ^ q₀ * (ξ.bichar g g) ^ (q₀ * (q₀ - 1) / 2)) ^ 2 := by rw [← h1]
      _ = ξ g ^ (q₀ * 2) * (ξ.bichar g g) ^ ((q₀ * (q₀ - 1) / 2) * 2) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = ξ g ^ (2 * q₀) * (ξ.bichar g g) ^ (q₀ * (q₀ - 1)) := by
            rw [mul_comm q₀ 2, mul_comm _ 2, heven]
  rw [pow_mul (ξ.bichar g g), hb_q0, one_pow, mul_one] at hsq
  apply Circle.ext
  rw [Circle.coe_pow, QuadraticFormG.coe_toCircle, ← Units.val_pow_eq_pow_val, ← hsq,
    Units.val_one, Circle.coe_one]

/-- Every `ElementaryCliffordGate (ModGroup q)` has an exact `ClassicalCliffordGate d`. -/
public theorem exists_classicalGate_of_elementary {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)]
    {q₀ : ℕ} (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    (g : ElementaryCliffordGate (ModGroup q)) :
    ∃ cg : ClassicalCliffordGate d, ClassicalGateImplements q q₀ hq cg (evalElementaryGate g) := by
  let eX : Fin d → ModGroup q := fun k ↦ vecToGroup q (fun j ↦ if j = k then 1 else 0)
  let eZ : Fin d → Char (ModGroup q) := fun k ↦ vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)
  have hexp : ∀ x : ModGroup q, x ^ q₀ = 1 := fun x ↦ by
    ext k
    obtain ⟨m, hm⟩ := (hq k).2
    change (x k) ^ q₀ = 1
    rw [hm, pow_mul]
    have hk : (x k) ^ (q k) = 1 := by
      have hcard : Fintype.card (Multiplicative (ZMod (q k))) = q k := by
        simp [ZMod.card]
      simpa [hcard] using pow_card_eq_one (x := x k)
    rw [hk, one_pow]
  have hrep : ∀ (ω : Circle) (x : ModGroup q) (χ : Char (ModGroup q)),
      ω ^ (2 * q₀) = 1 →
      ∃ r : PauliRow d, evalPauliRow q q₀ hq r = phaseOp ω * pauliX x * pauliZ χ := by
    intro ω x χ hω
    obtain ⟨p, hp⟩ := exists_zpow_root2q hq₀ hω
    obtain ⟨z, hz⟩ := exists_vecToChar hq₀ hq χ
    refine ⟨{ xVec := groupToVec q x, zVec := z, phase := p }, ?_⟩
    simp only [evalPauliRow, hp, vecToGroup_groupToVec (fun k ↦ (hq k).1), hz]
  cases g with
  | aut τ =>
    have hx : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r = autGate τ * pauliX (eX k) * (autGate τ)⁻¹ := fun k ↦ by
      rw [autGate_conj_pauliX]
      simpa using hrep 1 (τ (eX k)) 1 (one_pow _)
    have hz : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r = autGate τ * pauliZ (eZ k) * (autGate τ)⁻¹ := fun k ↦ by
      rw [autGate_conj_pauliZ]
      simpa using hrep 1 1 ((eZ k).comp τ.symm.toMonoidHom) (one_pow _)
    choose rx hrx using hx
    choose rz hrz using hz
    exact ⟨⟨rx, rz⟩, fun k ↦ by rw [evalElementaryGate_aut]; exact hrx k,
      fun k ↦ by rw [evalElementaryGate_aut]; exact hrz k⟩
  | quadPhase ξ =>
    have hx : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r =
          quadPhaseGate ξ * pauliX (eX k) * (quadPhaseGate ξ)⁻¹ := fun k ↦ by
      rw [quadPhaseGate_conj_pauliX]
      exact hrep (ξ.toCircle (eX k)) (eX k) (ξ.bichar.toChar (eX k))
        (quad_pow_two_mul_eq_one hexp ξ (eX k))
    have hz : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r =
          quadPhaseGate ξ * pauliZ (eZ k) * (quadPhaseGate ξ)⁻¹ := fun k ↦ by
      rw [quadPhaseGate_conj_pauliZ]
      simpa using hrep 1 1 (eZ k) (one_pow _)
    choose rx hrx using hx
    choose rz hrz using hz
    exact ⟨⟨rx, rz⟩, fun k ↦ by rw [evalElementaryGate_quadPhase]; exact hrx k,
      fun k ↦ by rw [evalElementaryGate_quadPhase]; exact hrz k⟩
  | fourier i =>
    have hx : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r = fourierGate i * pauliX (eX k) * (fourierGate i)⁻¹ := fun k ↦ by
      rw [fourierGate_conj_pauliX]
      simpa using hrep 1 1
        (((doubleDualEquiv (ModGroup q)).symm (eX k)).comp i.symm.toMonoidHom)⁻¹ (one_pow _)
    have hz : ∀ k, ∃ r : PauliRow d,
        evalPauliRow q q₀ hq r = fourierGate i * pauliZ (eZ k) * (fourierGate i)⁻¹ := fun k ↦ by
      rw [fourierGate_conj_pauliZ]
      simpa using hrep 1 (i (eZ k)) 1 (one_pow _)
    choose rx hrx using hx
    choose rz hrz using hz
    exact ⟨⟨rx, rz⟩, fun k ↦ by rw [evalElementaryGate_fourier]; exact hrx k,
      fun k ↦ by rw [evalElementaryGate_fourier]; exact hrz k⟩

/-- Soundness of `applyCliffordToRow`: it computes exact Clifford conjugation $U M U^{-1}$. -/
public theorem evalPauliRow_applyCliffordToRow {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)]
    {q₀ : ℕ} (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    {cg : ClassicalCliffordGate d} {U : UnitaryOp (ModGroup q)}
    (hcg : ClassicalGateImplements q q₀ hq cg U) (r : PauliRow d) :
    evalPauliRow q q₀ hq (applyCliffordToRow q q₀ cg r) =
      U * evalPauliRow q q₀ hq r * U⁻¹ := by
  have hfold : ∀ (L : List (Fin d)) (f : Fin d → PauliRow d) (acc : PauliRow d),
      evalPauliRow q q₀ hq (L.foldl (fun a k ↦ mulPauliRow q q₀ a (f k)) acc) =
        evalPauliRow q q₀ hq acc * (L.map (fun k ↦ evalPauliRow q q₀ hq (f k))).prod := by
    intro L f
    induction L with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      rw [List.foldl_cons, ih, evalPauliRow_mul hq₀ hq, List.map_cons, List.prod_cons, mul_assoc]
  have hinit : evalPauliRow q q₀ hq
      { xVec := 0, zVec := 0, phase := r.phase % (2 * (q₀ : ℤ)) } =
      phaseOp (root2q q₀ ^ r.phase) := by
    simp only [evalPauliRow, root2q_zpow_mod hq₀, vecToGroup_zero, vecToChar_zero, pauliX_one,
      pauliZ_one, mul_one]
  have hprod_conj : ∀ (L : List (Fin d)) (f : Fin d → UnitaryOp (ModGroup q)),
      (L.map (fun k ↦ U * f k * U⁻¹)).prod = U * (L.map f).prod * U⁻¹ := by
    intro L f
    induction L with
    | nil => simp
    | cons k rest ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      group
  have hX_prod : ((List.finRange d).map (fun k ↦
      pauliX (vecToGroup q (fun j ↦ if j = k then 1 else 0)) ^ r.xVec k)).prod =
      pauliX (vecToGroup q r.xVec) := by
    have haux : ∀ (L : List (Fin d)),
        (L.map (fun k ↦ pauliX (vecToGroup q (fun j ↦ if j = k then 1 else 0)) ^ r.xVec k)).prod =
          pauliX (vecToGroup q (fun j ↦ (L.map (fun k ↦ if j = k then r.xVec k else 0)).sum)) := by
      intro L
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil]
        change (1 : UnitaryOp (ModGroup q)) = pauliX (vecToGroup q 0)
        rw [vecToGroup_zero, pauliX_one]
      | cons k rest ih =>
        rw [List.map_cons, List.prod_cons, ih]
        have hpow : pauliX (vecToGroup q (fun j ↦ if j = k then 1 else 0)) ^ r.xVec k =
            pauliX (vecToGroup q (fun j ↦ if j = k then r.xVec k else 0)) := by
          have hzpow : ∀ (g : ModGroup q) (t : ℤ), pauliX g ^ t = pauliX (g ^ t) := by
            intro g t
            induction t using Int.induction_on with
            | zero => simp
            | succ n ih => rw [zpow_add_one, zpow_add_one, ih, pauliX_mul]
            | pred n ih => rw [zpow_sub_one, zpow_sub_one, ih, pauliX_inv, pauliX_mul]
          rw [hzpow, ← vecToGroup_zsmul]
          congr 2; ext j; split_ifs <;> simp
        rw [hpow, pauliX_mul, ← vecToGroup_add]
        rfl
    rw [haux (List.finRange d)]
    congr 2; ext j
    have hperm : (Finset.univ : Finset (Fin d)).toList.Perm (List.finRange d) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange d)]
      intro k; simp
    have h1 : ((List.finRange d).map (fun k ↦ if j = k then r.xVec k else 0)).sum =
        ∑ k : Fin d, (if j = k then r.xVec k else 0) := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      exact (hperm.map _).sum_eq.symm
    rw [h1, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hZ_prod : ((List.finRange d).map (fun k ↦
      pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)) ^ r.zVec k)).prod =
      pauliZ (vecToChar q q₀ hq r.zVec) := by
    have haux : ∀ (L : List (Fin d)),
        (L.map (fun k ↦
          pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)) ^ r.zVec k)).prod =
          pauliZ (vecToChar q q₀ hq
            (fun j ↦ (L.map (fun k ↦ if j = k then r.zVec k else 0)).sum)) := by
      intro L
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil]
        change (1 : UnitaryOp (ModGroup q)) = pauliZ (vecToChar q q₀ hq 0)
        rw [vecToChar_zero, pauliZ_one]
      | cons k rest ih =>
        rw [List.map_cons, List.prod_cons, ih]
        have hpow : pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)) ^ r.zVec k =
            pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then r.zVec k else 0)) := by
          have hzpow : ∀ (χ : Char (ModGroup q)) (t : ℤ), pauliZ χ ^ t = pauliZ (χ ^ t) := by
            intro χ t
            induction t using Int.induction_on with
            | zero => simp
            | succ n ih => rw [zpow_add_one, zpow_add_one, ih, pauliZ_mul]
            | pred n ih => rw [zpow_sub_one, zpow_sub_one, ih, pauliZ_inv, pauliZ_mul]
          rw [hzpow, ← vecToChar_zsmul]
          congr 2; ext j; split_ifs <;> simp
        rw [hpow, pauliZ_mul, ← vecToChar_add]
        rfl
    rw [haux (List.finRange d)]
    congr 2; ext j
    have hperm : (Finset.univ : Finset (Fin d)).toList.Perm (List.finRange d) := by
      rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange d)]
      intro k; simp
    have h1 : ((List.finRange d).map (fun k ↦ if j = k then r.zVec k else 0)).sum =
        ∑ k : Fin d, (if j = k then r.zVec k else 0) := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      exact (hperm.map _).sum_eq.symm
    rw [h1, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hzpow_conj : ∀ (M : UnitaryOp (ModGroup q)) (t : ℤ),
      (U * M * U⁻¹) ^ t = U * M ^ t * U⁻¹ := fun M t ↦ by
    induction t using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, zpow_add_one, ih]; group
    | pred n ih =>
      have hinv : (U * M * U⁻¹)⁻¹ = U * M⁻¹ * U⁻¹ := by group
      rw [zpow_sub_one, zpow_sub_one, ih, hinv]; group
  unfold applyCliffordToRow
  rw [hfold, hfold, hinit]
  have hX_map : (List.finRange d).map (fun k ↦
      evalPauliRow q q₀ hq (zpowPauliRow q q₀ (cg.xImg k) (r.xVec k))) =
      (List.finRange d).map (fun k ↦
        U * (pauliX (vecToGroup q (fun j ↦ if j = k then 1 else 0)) ^ r.xVec k) * U⁻¹) := by
    refine List.map_congr_left fun k _ ↦ ?_
    rw [evalPauliRow_zpow hq₀ hq, hcg.1 k, hzpow_conj]
  have hZ_map : (List.finRange d).map (fun k ↦
      evalPauliRow q q₀ hq (zpowPauliRow q q₀ (cg.zImg k) (r.zVec k))) =
      (List.finRange d).map (fun k ↦
        U * (pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0)) ^ r.zVec k) * U⁻¹) := by
    refine List.map_congr_left fun k _ ↦ ?_
    rw [evalPauliRow_zpow hq₀ hq, hcg.2 k, hzpow_conj]
  rw [hX_map, hZ_map, hprod_conj, hprod_conj, hX_prod, hZ_prod]
  rw [evalPauliRow]
  calc phaseOp (root2q q₀ ^ r.phase) * (U * pauliX (vecToGroup q r.xVec) * U⁻¹) *
        (U * pauliZ (vecToChar q q₀ hq r.zVec) * U⁻¹)
      = (phaseOp (root2q q₀ ^ r.phase) * U) * pauliX (vecToGroup q r.xVec) *
          (U⁻¹ * U) * pauliZ (vecToChar q q₀ hq r.zVec) * U⁻¹ := by simp only [mul_assoc]
    _ = (U * phaseOp (root2q q₀ ^ r.phase)) * pauliX (vecToGroup q r.xVec) * 1 *
          pauliZ (vecToChar q q₀ hq r.zVec) * U⁻¹ := by
            rw [phaseOp_comm, inv_mul_cancel]
    _ = U * (phaseOp (root2q q₀ ^ r.phase) * pauliX (vecToGroup q r.xVec) *
          pauliZ (vecToChar q q₀ hq r.zVec)) * U⁻¹ := by simp only [mul_one, mul_assoc]

/-- The initial tableau `initTableau d` generates `ketOneStabilizer (ModGroup q)`. -/
public theorem closure_initTableau {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) :
    Subgroup.closure (Set.range (fun k : Fin d ↦ evalPauliRow q q₀ hq (initTableau d k))) =
      ketOneStabilizer (ModGroup q) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, mem_ketOneStabilizer_iff]
    refine ⟨vecToChar q q₀ hq (fun j ↦ if j = k then 1 else 0), ?_⟩
    simp [evalPauliRow, initTableau, vecToGroup_zero]
  · intro M hM
    obtain ⟨χ, rfl⟩ := mem_ketOneStabilizer_iff.mp hM
    obtain ⟨z, rfl⟩ := exists_vecToChar hq₀ hq χ
    have hprod : pauliZ (vecToChar q q₀ hq z) =
        ((List.finRange d).map (fun k ↦
          (evalPauliRow q q₀ hq (initTableau d k)) ^ (z k))).prod := by
      have hterm : ∀ k : Fin d,
          (evalPauliRow q q₀ hq (initTableau d k)) ^ (z k) =
            pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then z k else 0)) := fun k ↦ by
        rw [← evalPauliRow_zpow hq₀ hq]
        simp only [evalPauliRow, zpowPauliRow, initTableau, Pi.zero_apply, mul_zero,
          pauliRowPairing, Finset.sum_const_zero, add_zero, Int.zero_emod, zpow_zero,
          phaseOp_one, one_mul]
        have hx0 : (fun _ : Fin d ↦ (0 : ℤ)) = 0 := rfl
        rw [hx0, vecToGroup_zero, pauliX_one, one_mul]
        congr 2; ext j; split_ifs <;> simp
      simp_rw [hterm]
      have haux : ∀ (L : List (Fin d)),
          (L.map (fun k ↦
            pauliZ (vecToChar q q₀ hq (fun j ↦ if j = k then z k else 0)))).prod =
            pauliZ (vecToChar q q₀ hq
              (fun j ↦ (L.map (fun k ↦ if j = k then z k else 0)).sum)) := by
        intro L
        induction L with
        | nil =>
          simp only [List.map_nil, List.prod_nil, List.sum_nil]
          change (1 : UnitaryOp (ModGroup q)) = pauliZ (vecToChar q q₀ hq 0)
          rw [vecToChar_zero, pauliZ_one]
        | cons a rest ih =>
          rw [List.map_cons, List.prod_cons, ih, pauliZ_mul, ← vecToChar_add]
          rfl
      rw [haux (List.finRange d)]
      congr 2; ext j
      have hperm : (Finset.univ : Finset (Fin d)).toList.Perm (List.finRange d) := by
        rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange d)]
        intro k; simp
      have h1 : ((List.finRange d).map (fun k ↦ if j = k then z k else 0)).sum =
          ∑ k : Fin d, (if j = k then z k else 0) := by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
        exact (hperm.map _).sum_eq.symm
      rw [h1, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hprod]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨k, rfl⟩)) (z k)

end Papers.arxiv_2402_13994
