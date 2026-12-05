module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2403_02109.GeneralCase
public import Papers.arxiv_2403_02109.LinearGrayOptimal
public import Papers.arxiv_2403_02109.LinearReachability

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular Topology Constructions via Trinomials over `𝔽₂`

This module formalizes Section 4.4 of arXiv:2403.02109 (`main.tex:699-814`):

- **Theorem `circle_topo_thm` (`main.tex:703-767`)**: for coprime `1 ≤ k < n`, `1 ≤ l < n` with
  `k l ≡ -1 (mod n)`, and primitive trinomial `f(x) = xⁿ + xˡ + 1` over `𝔽₂`, the circuit
  `CX(k j mod n, (k j + 1) mod n)` (`0 ≤ j ≤ 2ⁿ - 2`) solves WPA on `circularGraph n` in
  `2ⁿ - 1` `CX` gates. Also proves `(circMatrix n hn k).charpoly = xⁿ + xˡ + 1` (`main.tex:754`).
- **Corollary (`main.tex:769-774`)**: if a primitive trinomial `xⁿ + xˡ + 1` exists over `𝔽₂`
  (`n > 1`), then `gcd(l, n) = 1` and WPA on `circularGraph n` has a `(2ⁿ - 1)`-gate solution.
- **Corollary `cor:spa_circle_optimal` (`main.tex:779-786`)**: omitting the last `n` gates gives
  an optimal `(2ⁿ - n - 1)`-gate circular SPA solution (`minSPA (circularGraph n) = 2ⁿ - n - 1`).
- **Corollary `cor:circle_not_primitive` (`main.tex:788-806`)**: if `xⁿ + xˡ + 1` is irreducible
  with root order `r` and `q = (2ⁿ - 1) / r`, then circular WPA is solvable in at most
  `2ⁿ + 4 (q - 1) n²` `CX` gates.
-/

public section

namespace Papers.arxiv_2403_02109

open Matrix Polynomial

/-! ### Binary Trinomials and Primitivity over `𝔽₂` -/

/-- The trinomial `f(x) = xⁿ + xˡ + 1` over `𝔽₂`. -/
noncomputable def f2Trinomial (n l : ℕ) : (ZMod 2)[X] :=
  X ^ n + X ^ l + 1

/-- Evaluation of `f2Trinomial n l` at `x : ZMod 2`. -/
theorem f2Trinomial_eval (n l : ℕ) (x : ZMod 2) :
    (f2Trinomial n l).eval x = x ^ n + x ^ l + 1 := by
  simp [f2Trinomial]

/-- Algebra evaluation of `f2Trinomial n l` at `a` in any `ZMod 2`-algebra. -/
theorem f2Trinomial_aeval {R : Type*} [Semiring R] [Algebra (ZMod 2) R]
    (n l : ℕ) (a : R) :
    Polynomial.aeval a (f2Trinomial n l) = a ^ n + a ^ l + 1 := by
  simp [f2Trinomial]

/-- `f2Trinomial n l` is monic whenever `1 ≤ l < n`. -/
theorem f2Trinomial_monic {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    (f2Trinomial n l).Monic := by
  have hdeg : (X ^ l + 1 : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (X ^ l + 1 : (ZMod 2)[X]).natDegree ≤ max (X ^ l : (ZMod 2)[X]).natDegree
        (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
    rw [natDegree_X_pow, natDegree_one] at h1
    omega
  have heq : f2Trinomial n l = X ^ n + (X ^ l + 1) := by simp [f2Trinomial, add_assoc]
  rw [heq]
  exact (monic_X_pow n).add_of_left (degree_lt_degree hdeg)

/-- `f2Trinomial n l` has degree `n` whenever `1 ≤ l < n`. -/
theorem f2Trinomial_natDegree {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    (f2Trinomial n l).natDegree = n := by
  have hdeg : (X ^ l + 1 : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (X ^ l + 1 : (ZMod 2)[X]).natDegree ≤ max (X ^ l : (ZMod 2)[X]).natDegree
        (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
    rw [natDegree_X_pow, natDegree_one] at h1
    omega
  have heq : f2Trinomial n l = X ^ n + (X ^ l + 1) := by simp [f2Trinomial, add_assoc]
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]

/-- A polynomial `f ∈ 𝔽₂[X]` is *primitive over `𝔽₂`* iff `f` is irreducible and every root `α`
in any field extension `K / 𝔽₂` has multiplicative order `2^{deg f} - 1` (`main.tex:704`). -/
def IsPrimitiveOverF2 (f : (ZMod 2)[X]) : Prop :=
  Irreducible f ∧ ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
    Polynomial.aeval α f = 0 → orderOf α = 2 ^ f.natDegree - 1

/-- Unfolding lemma for `IsPrimitiveOverF2`. -/
theorem isPrimitiveOverF2_iff {f : (ZMod 2)[X]} :
    IsPrimitiveOverF2 f ↔
      Irreducible f ∧ ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
        Polynomial.aeval α f = 0 → orderOf α = 2 ^ f.natDegree - 1 := by
  rfl

/-- Equivalence between `IsPrimitiveOverF2 f` and the order of `AdjoinRoot.root f`. -/
theorem isPrimitiveOverF2_iff_adjoinRoot {f : (ZMod 2)[X]} (hirr : Irreducible f) :
    IsPrimitiveOverF2 f ↔ orderOf (AdjoinRoot.root f) = 2 ^ f.natDegree - 1 := by
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  constructor
  · intro h
    exact (isPrimitiveOverF2_iff.mp h).2 (AdjoinRoot f) (AdjoinRoot.root f)
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  · intro hord
    rw [isPrimitiveOverF2_iff]
    refine ⟨hirr, fun K _ _ α hα => ?_⟩
    have heval : Polynomial.eval₂ (Algebra.ofId (ZMod 2) K) α f = 0 := by
      simpa [Polynomial.aeval_def] using hα
    let ψ : AdjoinRoot f →ₐ[ZMod 2] K := AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod 2) K) α heval
    have hinj : Function.Injective ψ := RingHom.injective ψ.toRingHom
    have hmap : ψ (AdjoinRoot.root f) = α := AdjoinRoot.liftAlgHom_root ..
    rw [← hmap]
    change orderOf (ψ.toMonoidHom (AdjoinRoot.root f)) = _
    rw [orderOf_injective ψ.toMonoidHom hinj, hord]

/-! ### Circular Shift Matrix `C`, Transvection `B`, and `A = C^k B` (`main.tex:714-755`) -/

/-- The cyclic shift matrix `C` over `𝔽₂`: `(C X)_i = X_{(i + 1) mod n}` (`main.tex:725-734`). -/
def shiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if j.1 = (i.1 + 1) % n then 1 else 0

/-- The elementary transvection `B = E_{1, 0}` adding wire `0` to wire `1` (`main.tex:716-724`). -/
def bMatrix (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  cxElemMatrix ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp only [Fin.ext_iff] at h; omega⟩

/-- The step matrix `A = C^k B` (`main.tex:714`). -/
def circMatrix (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (shiftMatrix n) ^ k * bMatrix n hn

/-- Gate `j` of the circular-topology circuit: `CX(k j mod n, (k j + 1) mod n)`
(`main.tex:705`). -/
def circularGate (n : ℕ) (hn : 2 ≤ n) (k j : ℕ) : CXGate n :=
  ⟨⟨(k * j) % n, Nat.mod_lt _ (by omega)⟩,
   ⟨(k * j + 1) % n, Nat.mod_lt _ (by omega)⟩, by
    intro h
    have hval : (k * j) % n = (k * j + 1) % n := congrArg Fin.val h
    have h1 : ((k * j) % n + 1) % n = (k * j + 1) % n := by simp [Nat.add_mod]
    rw [← h1] at hval
    have hlt : (k * j) % n < n := Nat.mod_lt _ (by omega)
    by_cases htop : (k * j) % n + 1 < n
    · rw [Nat.mod_eq_of_lt htop] at hval; omega
    · have heq : (k * j) % n + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval; omega⟩

/-- The length-`len` circular-topology circuit consisting of gates
`CX(k j mod n, (k j + 1) mod n)` for `0 ≤ j < len` (`main.tex:705, 781`). -/
def circularCircuit (n : ℕ) (hn : 2 ≤ n) (k len : ℕ) : CXCircuit n :=
  (List.range len).map (circularGate n hn k)

@[simp]
theorem circularCircuit_length (n : ℕ) (hn : 2 ≤ n) (k len : ℕ) :
    (circularCircuit n hn k len).length = len := by
  simp [circularCircuit]

theorem circularCircuit_take (n : ℕ) (hn : 2 ≤ n) (k len m : ℕ) (hm : m ≤ len) :
    (circularCircuit n hn k len).take m = circularCircuit n hn k m := by
  simp only [circularCircuit, ← List.map_take, List.take_range, Nat.min_eq_left hm]

theorem circularCircuit_succ (n : ℕ) (hn : 2 ≤ n) (k len : ℕ) :
    circularCircuit n hn k (len + 1) =
      circularCircuit n hn k len ++ [circularGate n hn k len] := by
  simp [circularCircuit, List.range_succ]

/-- Every gate in `circularCircuit n hn k len` respects `circularGraph n`. -/
theorem circularCircuit_respects_circular (n : ℕ) (hn : 2 ≤ n) (k len : ℕ) :
    RespectsTopology (circularGraph n) (circularCircuit n hn k len) := by
  rw [respectsTopology_iff]
  intro g hg
  rcases List.mem_map.mp hg with ⟨j, _, rfl⟩
  rw [circularGraph_adj_iff]
  refine ⟨(circularGate n hn k j).ne, Or.inl ?_⟩
  dsimp only [circularGate]
  simp [Nat.add_mod]

private theorem shiftMatrix_mul_apply {n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) (ZMod 2)) (i c : Fin n) :
    (shiftMatrix n * X) i c = X ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ c := by
  simp only [Matrix.mul_apply, shiftMatrix, Matrix.of_apply]
  let idx : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hterm : ∀ j : Fin n,
      (if j.1 = (i.1 + 1) % n then (1 : ZMod 2) else 0) * X j c =
        if j = idx then X idx c else 0 := by
    intro j
    by_cases hj : j = idx
    · subst hj; simp [idx]
    · have hne : j.1 ≠ (i.1 + 1) % n := fun h => hj (Fin.ext h)
      simp [hj, hne]
  simp_rw [hterm]
  simp [idx]

private theorem shiftMatrix_pow_mul_apply {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (X : Matrix (Fin n) (Fin n) (ZMod 2)) (i c : Fin n) :
    ((shiftMatrix n) ^ m * X) i c = X ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ c := by
  induction m generalizing i X with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, ih, shiftMatrix_mul_apply hn]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc]

private theorem shiftMatrix_pow_mul_cxElem {n : ℕ} (hn : 2 ≤ n) (k j : ℕ) :
    (shiftMatrix n) ^ (k * j) * cxElemMatrix (circularGate n hn k j) =
      bMatrix n hn * (shiftMatrix n) ^ (k * j) := by
  ext i c
  rw [shiftMatrix_pow_mul_apply (by omega)]
  let gB : CXGate n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    by intro h; simp only [Fin.ext_iff] at h; omega⟩
  let M : Fin n → Fin n → ZMod 2 := fun a b => ((shiftMatrix n) ^ (k * j)) a b
  have hB : (bMatrix n hn * (shiftMatrix n) ^ (k * j)) i c = applyCXGate gB M i c :=
    cxElemMatrix_mul_apply gB ((shiftMatrix n) ^ (k * j)) i c
  rw [hB]
  have hC : ∀ r : Fin n, M r c = if c.1 = (r.1 + k * j) % n then 1 else 0 := by
    intro r
    dsimp only [M]
    have h1 := shiftMatrix_pow_mul_apply (by omega) (k * j)
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c
    rw [mul_one] at h1
    rw [h1, Matrix.one_apply]
    by_cases hEq : (⟨(r.1 + k * j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c
    · have hval : c.1 = (r.1 + k * j) % n := (congrArg Fin.val hEq).symm
      simp [hEq, hval]
    · have hne : c.1 ≠ (r.1 + k * j) % n := fun h => hEq (Fin.ext h.symm)
      simp [hEq, hne]
  let idx : Fin n := ⟨(i.1 + k * j) % n, Nat.mod_lt _ (by omega)⟩
  let I : Fin n → Fin n → ZMod 2 := fun a b => (1 : Matrix (Fin n) (Fin n) (ZMod 2)) a b
  have hE : (cxElemMatrix (circularGate n hn k j)) idx c =
      applyCXGate (circularGate n hn k j) I idx c := by
    have h1 := cxElemMatrix_mul_apply (circularGate n hn k j)
      (1 : Matrix (Fin n) (Fin n) (ZMod 2)) idx c
    rw [mul_one] at h1
    exact h1
  change (cxElemMatrix (circularGate n hn k j)) idx c = applyCXGate gB M i c
  rw [hE]
  have hi1iff : (i.1 + k * j) % n = (k * j + 1) % n ↔ i.1 = 1 := by
    constructor
    · intro hmod
      have hsub : (i.1 + k * j) % n = (1 + k * j) % n := by rwa [add_comm 1 (k * j)]
      have hz : ((i.1 : ZMod n) + (k * j : ZMod n)) = ((1 : ZMod n) + (k * j : ZMod n)) := by
        have h1 : ((i.1 + k * j : ℕ) : ZMod n) = ((1 + k * j : ℕ) : ZMod n) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact hsub
        simpa using h1
      have hiZ : (i.1 : ZMod n) = (1 : ZMod n) := add_right_cancel hz
      have h1lt : 1 < n := by omega
      have hval := congrArg ZMod.val hiZ
      rw [ZMod.val_natCast_of_lt i.2] at hval
      have hv1 : (1 : ZMod n).val = 1 := by
        have : ((1 : ℕ) : ZMod n).val = 1 := ZMod.val_natCast_of_lt h1lt
        simpa using this
      omega
    · intro hi1; rw [hi1, add_comm]
  by_cases hi1 : i = ⟨1, by omega⟩
  · subst hi1
    have hidxEq : idx = (circularGate n hn k j).targ := by
      apply Fin.ext; dsimp only [idx, circularGate]; rw [add_comm]
    have htg : (⟨1, by omega⟩ : Fin n) = gB.targ := rfl
    rw [hidxEq, applyCXGate_targ, htg, applyCXGate_targ, Pi.add_apply, Pi.add_apply]
    dsimp only [gB, circularGate, I]
    rw [hC ⟨1, by omega⟩, hC ⟨0, by omega⟩, Matrix.one_apply, Matrix.one_apply]
    have h1 : (1 + k * j) % n = (k * j + 1) % n := by rw [add_comm]
    have h0 : (0 + k * j) % n = (k * j) % n := by simp
    rw [h1, h0]
    congr 1
    · by_cases hc1 : c.1 = (k * j + 1) % n
      · have hEq : (⟨(k * j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c := Fin.ext hc1.symm
        simp [hc1, hEq]
      · have hne : (⟨(k * j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ c :=
          fun h => hc1 (congrArg Fin.val h).symm
        simp [hc1, hne]
    · by_cases hc0 : c.1 = (k * j) % n
      · have hEq : (⟨(k * j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c := Fin.ext hc0.symm
        simp [hc0, hEq]
      · have hne : (⟨(k * j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ c :=
          fun h => hc0 (congrArg Fin.val h).symm
        simp [hc0, hne]
  · have hneVal : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
    have hmodNe : (i.1 + k * j) % n ≠ (k * j + 1) % n := fun h => hneVal (hi1iff.mp h)
    have hidxNe : idx ≠ (circularGate n hn k j).targ := fun h => hmodNe (congrArg Fin.val h)
    have htgNe : i ≠ gB.targ := hi1
    rw [applyCXGate_of_ne _ _ hidxNe, applyCXGate_of_ne _ _ htgNe, hC i]
    dsimp only [I, idx]
    rw [Matrix.one_apply]
    by_cases hc : c.1 = (i.1 + k * j) % n
    · have hEq : (⟨(i.1 + k * j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c := Fin.ext hc.symm
      simp [hc, hEq]
    · have hne : (⟨(i.1 + k * j) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠ c :=
        fun h => hc (congrArg Fin.val h).symm
      simp [hc, hne]

/-- Key inductive matrix identity (`main.tex:742-745`):
for any initial wire matrix `W` and any time `j`,
`C^{k j} · V(j) = A^j · W`. -/
theorem shiftMatrix_pow_mul_wireMatrix {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (W : Fin n → Fin n → ZMod 2) (j : ℕ) :
    (shiftMatrix n) ^ (k * j) * Matrix.of (applyCXCircuitFinal W (circularCircuit n hn k j)) =
      (circMatrix n hn k) ^ j * Matrix.of W := by
  induction j with
  | zero =>
    simp [circularCircuit]
  | succ j ih =>
    rw [circularCircuit_succ, applyCXCircuitFinal_append, applyCXCircuitFinal_cons,
      applyCXCircuitFinal_nil]
    have hmul : Matrix.of (applyCXGate (circularGate n hn k j)
        (applyCXCircuitFinal W (circularCircuit n hn k j))) =
        cxElemMatrix (circularGate n hn k j) *
          Matrix.of (applyCXCircuitFinal W (circularCircuit n hn k j)) :=
      (cxElemMatrix_mul_eq _ (Matrix.of _)).symm
    rw [hmul]
    have hexp : k * (j + 1) = k + k * j := by ring
    rw [hexp, pow_add, pow_succ', Matrix.mul_assoc,
      ← Matrix.mul_assoc ((shiftMatrix n) ^ (k * j)) (cxElemMatrix (circularGate n hn k j)),
      shiftMatrix_pow_mul_cxElem hn k j,
      Matrix.mul_assoc (bMatrix n hn), ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rfl

/-- Row `0` of `A^j · W` is the wire signature on wire `(k j) mod n` at time `j`. -/
theorem circMatrix_pow_mul_row0 {n : ℕ} (hn : 2 ≤ n) (k len j : ℕ) (hj : j ≤ len)
    (W : Fin n → Fin n → ZMod 2) (c : Fin n) :
    ((circMatrix n hn k) ^ j * Matrix.of W) ⟨0, by omega⟩ c =
      applyCXCircuit (circularCircuit n hn k len) W j
        ⟨(k * j) % n, Nat.mod_lt _ (by omega)⟩ c := by
  have h1 := congrFun (congrFun (shiftMatrix_pow_mul_wireMatrix hn k W j) ⟨0, by omega⟩) c
  rw [shiftMatrix_pow_mul_apply (by omega)] at h1
  rw [← h1]
  have htake : (circularCircuit n hn k len).take j = circularCircuit n hn k j :=
    circularCircuit_take n hn k len j hj
  have h0 : (0 + k * j) % n = (k * j) % n := by simp
  have hwf : applyCXCircuit (circularCircuit n hn k len) W j =
      applyCXCircuitFinal W (circularCircuit n hn k j) := by
    have hlen : (circularCircuit n hn k j).length = j := circularCircuit_length n hn k j
    have hsplit : circularCircuit n hn k len =
        circularCircuit n hn k j ++ (circularCircuit n hn k len).drop j := by
      rw [← htake, List.take_append_drop]
    conv_lhs => rw [hsplit]
    rw [applyCXCircuit_append_left _ _ W (by omega), applyCXCircuit_of_ge _ _ (by omega)]
  rw [hwf, Matrix.of_apply]
  congr 1
  exact Fin.ext h0

/-! ### Annihilating and Characteristic Polynomial of `A = C^k B` (`main.tex:751-755`) -/

private theorem circMatrix_mulVec_stdBasis {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n) (r : ℕ) :
    let eMod : ℕ → Fin n → ZMod 2 := fun s => stdBasis n ⟨s % n, Nat.mod_lt _ (by omega)⟩
    circMatrix n hn k *ᵥ eMod r =
      if r % n = 0 then eMod (n - k) + eMod (1 + (n - k))
      else eMod (r + (n - k)) := by
  intro eMod
  have hB : bMatrix n hn *ᵥ eMod r =
      if r % n = 0 then eMod 0 + eMod 1 else eMod r := by
    funext i
    let gB : CXGate n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by intro h; simp only [Fin.ext_iff] at h; omega⟩
    let M : Fin n → Fin n → ZMod 2 := fun a _ => eMod r a
    have h1 : (bMatrix n hn *ᵥ eMod r) i = (cxElemMatrix gB * Matrix.of M) i ⟨0, by omega⟩ := by
      simp [bMatrix, gB, M, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [h1, cxElemMatrix_mul_apply]
    change applyCXGate gB M i ⟨0, by omega⟩ = _
    by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1
      have htg : (⟨1, by omega⟩ : Fin n) = gB.targ := rfl
      rw [htg, applyCXGate_targ, Pi.add_apply]
      dsimp only [gB, M, eMod]
      by_cases hr0 : r % n = 0
      · simp only [hr0, ↓reduceIte, Pi.add_apply, stdBasis_apply]
        have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
          intro h; simp only [Fin.ext_iff] at h; omega
        have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        simp [h01, h1m]
      · simp only [hr0, ↓reduceIte, stdBasis_apply]
        have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨r % n, Nat.mod_lt _ (by omega)⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; exact hr0 this.symm
        simp [hne0]
    · have hne : i ≠ gB.targ := hi1
      rw [applyCXGate_of_ne _ _ hne]
      dsimp only [M, eMod]
      by_cases hr0 : r % n = 0
      · simp only [hr0, ↓reduceIte, Pi.add_apply, stdBasis_apply]
        have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
        have hne1 : i ≠ ⟨1 % n, Nat.mod_lt _ (by omega)⟩ := by
          intro h; apply hi1; apply Fin.ext
          have hv : i.1 = 1 % n := congrArg Fin.val h
          rw [hv, h1m]
        simp only [hne1, ↓reduceIte, add_zero]
        have h0 : (⟨0, by omega⟩ : Fin n) = ⟨0 % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp)
        rw [h0]
      · simp only [hr0, ↓reduceIte]
  have hC : ∀ (s : ℕ), (shiftMatrix n) ^ k *ᵥ eMod s = eMod (s + (n - k)) := by
    intro s
    funext i
    have h1 : ((shiftMatrix n) ^ k *ᵥ eMod s) i =
        ((shiftMatrix n) ^ k * Matrix.of (fun (a : Fin n) (_ : Fin n) => eMod s a)) i
          ⟨0, by omega⟩ := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [h1, shiftMatrix_pow_mul_apply (by omega), Matrix.of_apply]
    dsimp only [eMod]
    simp only [stdBasis_apply]
    have hiff : (⟨(i.1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨s % n, Nat.mod_lt _ (by omega)⟩ ↔
        i = ⟨(s + (n - k)) % n, Nat.mod_lt _ (by omega)⟩ := by
      simp only [Fin.ext_iff]
      constructor
      · intro hmod
        have hz : ((i.1 : ZMod n) + (k : ZMod n)) = (s : ZMod n) := by
          have : ((i.1 + k : ℕ) : ZMod n) = (s : ZMod n) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          simpa using this
        have hnk : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
          have hadd : ((n - k : ℕ) : ZMod n) + (k : ZMod n) = 0 := by
            have : ((n - k + k : ℕ) : ZMod n) = (n : ZMod n) := by
              rw [Nat.sub_add_cancel (by omega)]
            simpa [ZMod.natCast_self] using this
          exact eq_neg_of_add_eq_zero_left hadd
        have hz2 : (i.1 : ZMod n) = ((s + (n - k) : ℕ) : ZMod n) := by
          push_cast; rw [hnk, ← hz]; ring
        have hval := congrArg ZMod.val hz2
        rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast] at hval
        exact hval
      · intro hi
        have hz : (i.1 : ZMod n) = ((s + (n - k) : ℕ) : ZMod n) := by
          rw [hi, ZMod.natCast_mod]
        have hnk : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
          have hadd : ((n - k : ℕ) : ZMod n) + (k : ZMod n) = 0 := by
            have : ((n - k + k : ℕ) : ZMod n) = (n : ZMod n) := by
              rw [Nat.sub_add_cancel (by omega)]
            simpa [ZMod.natCast_self] using this
          exact eq_neg_of_add_eq_zero_left hadd
        have hz2 : ((i.1 + k : ℕ) : ZMod n) = (s : ZMod n) := by
          push_cast; rw [hz]; push_cast; rw [hnk]; ring
        exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz2
    by_cases h : i = ⟨(s + (n - k)) % n, Nat.mod_lt _ (by omega)⟩
    · have h' := hiff.mpr h
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
    · have h' : (⟨(i.1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ≠
          ⟨s % n, Nat.mod_lt _ (by omega)⟩ := fun heq => h (hiff.mp heq)
      simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte]
  rw [circMatrix, ← Matrix.mulVec_mulVec, hB]
  by_cases hr0 : r % n = 0
  · simp only [hr0, ↓reduceIte, Matrix.mulVec_add, hC 0, hC 1, zero_add]
  · simp only [hr0, ↓reduceIte, hC r]

private theorem coprime_sub_left {k n : ℕ} (hkn : k ≤ n) (h : Nat.Coprime k n) :
    Nat.Coprime (n - k) n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (n - k) n ∣ n - k := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (n - k) n ∣ n := Nat.gcd_dvd_right _ _
  have hd3 : Nat.gcd (n - k) n ∣ k := by
    have hsub := Nat.dvd_sub hd2 hd1
    rwa [Nat.sub_sub_self hkn] at hsub
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hd3 hd2)

/-- The matrix `A = C^k B` is annihilated by the trinomial `xⁿ + xˡ + 1` over `𝔽₂`
whenever `k < n`, `gcd(k, n) = 1`, `l < n`, and `k l ≡ -1 (mod n)`. -/
theorem aeval_circMatrix_trinomial_eq_zero {n k l : ℕ} (hn : 2 ≤ n)
    (hkn : k < n) (hcop : Nat.Coprime k n)
    (hln : l < n) (hkl : (k * l + 1) % n = 0) :
    Polynomial.aeval (circMatrix n hn k) (f2Trinomial n l) = 0 := by
  let A := circMatrix n hn k
  let eMod : ℕ → Fin n → ZMod 2 := fun s => stdBasis n ⟨s % n, Nat.mod_lt _ (by omega)⟩
  let w : ℕ → Fin n → ZMod 2 := fun t => eMod (t * (n - k))
  have hwMod : ∀ t : ℕ, 1 ≤ t → t < n → (t * (n - k)) % n ≠ 0 := by
    intro t ht1 htn h0
    have hdvd : n ∣ t * (n - k) := Nat.dvd_of_mod_eq_zero h0
    have hcop2 : Nat.Coprime n (n - k) := (coprime_sub_left (by omega) hcop).symm
    have htDvd : n ∣ t := hcop2.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by omega) htDvd
    omega
  have hpowW : ∀ j : ℕ, j < n → (A ^ j) *ᵥ w 1 = w (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp [A]
    | succ j ih =>
      intro hj
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
      have hne0 : ((j + 1) * (n - k)) % n ≠ 0 := hwMod (j + 1) (by omega) hj
      have hstep := circMatrix_mulVec_stdBasis hn hkn ((j + 1) * (n - k))
      dsimp only [A, w, eMod] at hstep ⊢
      rw [hstep]
      simp only [hne0, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only
      have : (j + 1) * (n - k) + (n - k) = (j + 1 + 1) * (n - k) := by ring
      rw [this]
  have hAn : (A ^ n) *ᵥ w 1 = w 1 + (A ^ l) *ᵥ w 1 := by
    have hAn' : A ^ n = A * A ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hAn', ← Matrix.mulVec_mulVec]
    rw [hpowW (n - 1) (by omega)]
    have hwn : w (n - 1 + 1) = eMod 0 := by
      dsimp only [w, eMod]
      congr 1; apply Fin.ext; dsimp only
      rw [show n - 1 + 1 = n by omega, Nat.mul_mod_right, Nat.zero_mod]
    rw [hwn]
    have hstep := circMatrix_mulVec_stdBasis hn hkn 0
    dsimp only [A] at hstep ⊢
    rw [hstep]
    simp only [Nat.zero_mod, ↓reduceIte]
    have hw1 : eMod (n - k) = w 1 := by dsimp only [w, eMod]; simp
    have hwl : eMod (1 + (n - k)) = w (l + 1) := by
      dsimp only [w, eMod]
      congr 1; apply Fin.ext; dsimp only
      have hklZ : (k : ZMod n) * (l : ZMod n) + 1 = 0 := by
        have : ((k * l + 1 : ℕ) : ZMod n) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hkl
        simpa using this
      have hnk : ((n - k : ℕ) : ZMod n) = -(k : ZMod n) := by
        have hadd : ((n - k : ℕ) : ZMod n) + (k : ZMod n) = 0 := by
          have : ((n - k + k : ℕ) : ZMod n) = (n : ZMod n) := by rw [Nat.sub_add_cancel (by omega)]
          simpa [ZMod.natCast_self] using this
        exact eq_neg_of_add_eq_zero_left hadd
      have hz : ((1 + (n - k) : ℕ) : ZMod n) = (((l + 1) * (n - k) : ℕ) : ZMod n) := by
        push_cast
        rw [hnk]
        linear_combination hklZ
      exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz
    change eMod (n - k) + eMod (1 + (n - k)) = w 1 + (A ^ l) *ᵥ w 1
    rw [hw1, hwl, hpowW l hln]
  have hAnnV : (A ^ n + A ^ l + 1) *ᵥ w 1 = 0 := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, hAn]
    funext i; simp only [Pi.add_apply, Pi.zero_apply]
    have h1 : w 1 i + (A ^ l *ᵥ w 1) i + (A ^ l *ᵥ w 1) i + w 1 i =
        (w 1 i + w 1 i) + ((A ^ l *ᵥ w 1) i + (A ^ l *ᵥ w 1) i) := by ring
    rw [h1, zmod2_add_self, zmod2_add_self, add_zero]
  have hAnnAll : ∀ r : Fin n, (A ^ n + A ^ l + 1) *ᵥ stdBasis n r = 0 := by
    intro r
    -- Since `gcd(n - k, n) = 1`, `j ↦ ((j + 1) * (n - k)) % n` is surjective onto `Fin n`.
    let g : Fin n → Fin n := fun j => ⟨((j.1 + 1) * (n - k)) % n, Nat.mod_lt _ (by omega)⟩
    have hgInj : Function.Injective g := by
      intro a b hab
      have hmod : ((a.1 + 1) * (n - k)) % n = ((b.1 + 1) * (n - k)) % n := congrArg Fin.val hab
      have hz : ((a.1 + 1 : ℕ) : ZMod n) * ((n - k : ℕ) : ZMod n) =
          ((b.1 + 1 : ℕ) : ZMod n) * ((n - k : ℕ) : ZMod n) := by
        have h1 : (((a.1 + 1) * (n - k) : ℕ) : ZMod n) =
            (((b.1 + 1) * (n - k) : ℕ) : ZMod n) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact hmod
        simpa using h1
      have hcop2 : Nat.Coprime (n - k) n := coprime_sub_left (by omega) hcop
      have hu : IsUnit ((n - k : ℕ) : ZMod n) :=
        (ZMod.isUnit_iff_coprime (n - k) n).mpr hcop2
      rcases hu with ⟨u, huEq⟩
      have hz2 : ((a.1 + 1 : ℕ) : ZMod n) = ((b.1 + 1 : ℕ) : ZMod n) := by
        have hmul := congrArg (· * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) hz
        simp only [← huEq, mul_assoc, Units.mul_inv, mul_one] at hmul
        exact hmul
      have haEq : (a.1 : ZMod n) = (b.1 : ZMod n) := by
        push_cast at hz2; exact add_right_cancel hz2
      apply Fin.ext
      have hval := congrArg ZMod.val haEq
      rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hval
    have hgSurj : Function.Surjective g := Finite.injective_iff_surjective.mp hgInj
    rcases hgSurj r with ⟨j, hj⟩
    have hrEq : stdBasis n r = w (j.1 + 1) := by rw [← hj]
    rw [hrEq, ← hpowW j.1 j.2, Matrix.mulVec_mulVec]
    have hcomm : (A ^ n + A ^ l + 1) * A ^ j.1 = A ^ j.1 * (A ^ n + A ^ l + 1) := by
      simp only [add_mul, mul_add, one_mul, mul_one, ← pow_add, add_comm]
    rw [hcomm, ← Matrix.mulVec_mulVec, hAnnV, Matrix.mulVec_zero]
  have hmat0 : A ^ n + A ^ l + 1 = 0 := by
    ext i r
    have h1 := congrFun (hAnnAll r) i
    simp only [Matrix.mulVec, dotProduct, stdBasis_apply, Pi.zero_apply] at h1
    have hterm : ∀ c : Fin n,
        (A ^ n + A ^ l + 1) i c * (if c = r then (1 : ZMod 2) else 0) =
          if c = r then (A ^ n + A ^ l + 1) i r else 0 := by
      intro c; by_cases hc : c = r <;> simp [hc]
    simp_rw [hterm] at h1
    simpa using h1
  simpa [f2Trinomial, A] using hmat0

/-- **Characteristic polynomial formula (`main.tex:754`)**:
when `f(x) = xⁿ + xˡ + 1` is irreducible over `𝔽₂` (with `1 ≤ k < n`, `gcd(k, n) = 1`,
`1 ≤ l < n`, `k l ≡ -1 (mod n)`), the characteristic polynomial of `A = C^k B` equals `f(x)`. -/
theorem charpoly_circMatrix_eq_trinomial {n k l : ℕ} (hn : 2 ≤ n)
    (hkn : k < n) (hcop : Nat.Coprime k n)
    (hl1 : 1 ≤ l) (hln : l < n) (hkl : (k * l + 1) % n = 0)
    (hirr : Irreducible (f2Trinomial n l)) :
    (circMatrix n hn k).charpoly = f2Trinomial n l := by
  let A := circMatrix n hn k
  have haeval : Polynomial.aeval A (f2Trinomial n l) = 0 :=
    aeval_circMatrix_trinomial_eq_zero hn hkn hcop hln hkl
  have hdvd1 : minpoly (ZMod 2) A ∣ f2Trinomial n l := minpoly.dvd (ZMod 2) A haeval
  have hne0 : (1 : Matrix (Fin n) (Fin n) (ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h0
  have : Nontrivial (Matrix (Fin n) (Fin n) (ZMod 2)) := nontrivial_of_ne 1 0 hne0
  have hInt : IsIntegral (ZMod 2) A :=
    ⟨f2Trinomial n l, f2Trinomial_monic hl1 hln, haeval⟩
  have hminDeg : 0 < (minpoly (ZMod 2) A).natDegree := minpoly.natDegree_pos hInt
  have hnotUnit : ¬IsUnit (minpoly (ZMod 2) A) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hassoc : Associated (minpoly (ZMod 2) A) (f2Trinomial n l) := by
    rcases hdvd1 with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with h1 | h2
    · exact absurd h1 hnotUnit
    · rw [hq]
      exact associated_mul_unit_right (minpoly (ZMod 2) A) q h2
  have hminEq : minpoly (ZMod 2) A = f2Trinomial n l :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hInt) (f2Trinomial_monic hl1 hln) hassoc
  have hdvd2 : f2Trinomial n l ∣ A.charpoly := hminEq ▸ Matrix.minpoly_dvd_charpoly A
  have hdegEq : (f2Trinomial n l).natDegree = A.charpoly.natDegree := by
    rw [f2Trinomial_natDegree hl1 hln, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases hdvd2 with ⟨q, hq⟩
  have hqMonic : q.Monic := by
    have hprod := Matrix.charpoly_monic A
    rw [hq] at hprod
    exact Polynomial.Monic.of_mul_monic_left (f2Trinomial_monic hl1 hln) hprod
  have hqDeg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul (f2Trinomial_monic hl1 hln).ne_zero hqMonic.ne_zero
    rw [← hq, ← hdegEq] at hmul
    omega
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqMonic hqDeg
  rw [hq, hq1, mul_one]

/-- Helper: injective algebra hom `φ : AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)`
mapping `root f ↦ A`, with the key property that every nonzero `x ∈ AdjoinRoot f` has a nonzero
top row `(φ x) 0` and linearly independent rows. -/
private theorem adjoinRoot_matrix_embedding {n k l : ℕ} (hn : 2 ≤ n)
    (hkn : k < n) (hcop : Nat.Coprime k n)
    (hln : l < n) (hkl : (k * l + 1) % n = 0)
    (hirr : Irreducible (f2Trinomial n l)) :
    ∃ φ : AdjoinRoot (f2Trinomial n l) →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2),
      φ (AdjoinRoot.root (f2Trinomial n l)) = circMatrix n hn k ∧
      (∀ x : AdjoinRoot (f2Trinomial n l), x ≠ 0 →
        LinearIndependent (ZMod 2) (fun i j => φ x i j)) ∧
      (∀ x y : AdjoinRoot (f2Trinomial n l),
        (fun c => φ x ⟨0, by omega⟩ c) = (fun c => φ y ⟨0, by omega⟩ c) → x = y) := by
  let f := f2Trinomial n l
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  have haeval : Polynomial.aeval (circMatrix n hn k) f = 0 :=
    aeval_circMatrix_trinomial_eq_zero hn hkn hcop hln hkl
  let φ : AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
    Ideal.Quotient.liftₐ (Ideal.span ({f} : Set (ZMod 2)[X]))
      (Polynomial.aeval (circMatrix n hn k)) fun p hp => by
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        rw [map_mul, haeval, zero_mul]
  have hφroot : φ (AdjoinRoot.root f) = circMatrix n hn k := by
    have hcomp := Ideal.Quotient.liftₐ_comp (Ideal.span ({f} : Set (ZMod 2)[X]))
      (Polynomial.aeval (circMatrix n hn k)) (fun p hp => by
        rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
        rw [map_mul, haeval, zero_mul])
    have hX := AlgHom.congr_fun hcomp X
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Polynomial.aeval_X] at hX
    exact hX
  have hli : ∀ x : AdjoinRoot f, x ≠ 0 → LinearIndependent (ZMod 2) (fun i j => φ x i j) := by
    intro x hx
    have hmul : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcM : c ᵥ* φ x = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hc0 : c = 0 := by
      calc c = c ᵥ* (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := by simp
        _ = c ᵥ* (φ x * φ x⁻¹) := by rw [hmul]
        _ = (c ᵥ* φ x) ᵥ* φ x⁻¹ := by rw [Matrix.vecMul_vecMul]
        _ = 0 := by rw [hcM, Matrix.zero_vecMul]
    intro i; exact congrFun hc0 i
  refine ⟨φ, hφroot, hli, fun x y hrow => ?_⟩
  by_contra hne
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0row : (fun c => φ (x - y) ⟨0, by omega⟩ c) = 0 := by
    funext c
    have hc := congrFun hrow c
    simp only [map_sub, Matrix.sub_apply, hc, sub_self, Pi.zero_apply]
  have hrowNe := (hli (x - y) hdiff).ne_zero ⟨0, by omega⟩
  exact hrowNe h0row

/-! ### Theorem `circle_topo_thm` (`main.tex:703-767`) -/

/-- **Theorem `circle_topo_thm` (`main.tex:703-767`)**:
Let `1 ≤ k < n` be coprime, let `1 ≤ l < n` satisfy `k l ≡ -1 (mod n)`, and assume that
`f(x) = xⁿ + xˡ + 1` is primitive over `𝔽₂`. Then the `(2ⁿ - 1)`-gate circular-topology circuit
`CX(k j mod n, (k j + 1) mod n)` (`0 ≤ j ≤ 2ⁿ - 2`) solves the WPA problem on `circularGraph n`. -/
theorem circle_topo_thm {n k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (hl1 : 1 ≤ l) (hln : l < n) (hkl : (k * l + 1) % n = 0)
    (hprim : IsPrimitiveOverF2 (f2Trinomial n l)) :
    IsWPASolution (circularGraph n) (circularCircuit n (by omega) k (2 ^ n - 1)) := by
  have hn : 2 ≤ n := by omega
  let f := f2Trinomial n l
  have hirr : Irreducible f := (isPrimitiveOverF2_iff.mp hprim).1
  have hdeg : f.natDegree = n := f2Trinomial_natDegree hl1 hln
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let e : (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f := pb.basis.equivFun.toEquiv.symm
  let : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin f.natDegree → ZMod 2) e
  have hcard : Fintype.card (AdjoinRoot f) = 2 ^ n := by
    rw [Fintype.card_congr e.symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hdeg]
  have hord : orderOf (AdjoinRoot.root f) = 2 ^ n - 1 := by
    rw [← hdeg]
    exact (isPrimitiveOverF2_iff_adjoinRoot hirr).mp hprim
  rcases adjoinRoot_matrix_embedding hn hkn hcop hln hkl hirr with
    ⟨φ, hφroot, _, hφrowInj⟩
  let Q := circularCircuit n hn k (2 ^ n - 1)
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hαNe0 : α ≠ 0 := by
    intro h0
    have haev : Polynomial.aeval α (X ^ n + X ^ l + 1 : (ZMod 2)[X]) = 0 := by
      change Polynomial.aeval α f = 0
      dsimp only [α]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_add, map_pow, aeval_X, map_one, h0,
      zero_pow (by omega : n ≠ 0), zero_pow (by omega : l ≠ 0), zero_add] at haev
    exact one_ne_zero haev
  have hApow : ∀ j : ℕ, (circMatrix n hn k) ^ j = φ (α ^ j) := by
    intro j; rw [map_pow, hφroot]
  -- (i) `A^(2^n - 1) = I`
  have hAone : (circMatrix n hn k) ^ (2 ^ n - 1) = 1 := by
    rw [hApow, ← hord, pow_orderOf_eq_one, map_one]
  -- (ii) Row `0` of `A^j` for `0 ≤ j < 2^n - 1` enumerates all `2^n - 1` nonzero vectors of `𝔽₂ⁿ`.
  let row0 : Fin (2 ^ n - 1) → {v : Fin n → ZMod 2 // v ≠ 0} := fun j =>
    ⟨fun c => ((circMatrix n hn k) ^ j.1) ⟨0, by omega⟩ c, by
      intro h0
      have hne0 : α ^ j.1 ≠ 0 := pow_ne_zero j.1 hαNe0
      have heq0 : α ^ j.1 = 0 := hφrowInj (α ^ j.1) 0 (by
        funext c; rw [← hApow, map_zero, Matrix.zero_apply]; exact congrFun h0 c)
      exact hne0 heq0⟩
  have hrow0Inj : Function.Injective row0 := by
    intro j₁ j₂ hEq
    have hrowEq : (fun c => φ (α ^ j₁.1) ⟨0, by omega⟩ c) =
        (fun c => φ (α ^ j₂.1) ⟨0, by omega⟩ c) := by
      rw [← hApow, ← hApow]
      exact congrArg Subtype.val hEq
    have hαEq : α ^ j₁.1 = α ^ j₂.1 := hφrowInj _ _ hrowEq
    apply Fin.ext
    have hlt1 : j₁.1 < orderOf α := by rw [hord]; exact j₁.2
    have hlt2 : j₂.1 < orderOf α := by rw [hord]; exact j₂.2
    have hbij : Function.Injective (fun m : Fin (orderOf α) => α ^ m.1) := by
      intro a b hab
      dsimp only at hab
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < b.1 - a.1 := by omega
        have hltOrd : b.1 - a.1 < orderOf α := by omega
        have hpow1 : α ^ (b.1 - a.1) = 1 := by
          have hmul : α ^ a.1 * α ^ (b.1 - a.1) = α ^ a.1 * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hab]
          exact mul_left_cancel₀ (pow_ne_zero a.1 hαNe0) hmul
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hpos : 0 < a.1 - b.1 := by omega
        have hltOrd : a.1 - b.1 < orderOf α := by omega
        have hpow1 : α ^ (a.1 - b.1) = 1 := by
          have hmul : α ^ b.1 * α ^ (a.1 - b.1) = α ^ b.1 * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← hab]
          exact mul_left_cancel₀ (pow_ne_zero b.1 hαNe0) hmul
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    have hfin := hbij (show (fun m : Fin (orderOf α) => α ^ m.1) ⟨j₁.1, hlt1⟩ =
      (fun m : Fin (orderOf α) => α ^ m.1) ⟨j₂.1, hlt2⟩ from hαEq)
    simpa [Fin.ext_iff] using hfin
  have hcardNonzero : Fintype.card {v : Fin n → ZMod 2 // v ≠ 0} = 2 ^ n - 1 := by
    classical
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Fintype.card_subtype_eq]
  have hrow0Surj : Function.Surjective row0 := by
    have hcardEq : Fintype.card (Fin (2 ^ n - 1)) = Fintype.card {v : Fin n → ZMod 2 // v ≠ 0} := by
      rw [Fintype.card_fin, hcardNonzero]
    exact (Fintype.bijective_iff_injective_and_card row0).mpr ⟨hrow0Inj, hcardEq⟩ |>.2
  rw [isWPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
  refine ⟨⟨circularCircuit_respects_circular n hn k (2 ^ n - 1), fun v hv => ?_⟩, ?_⟩
  · rcases hrow0Surj ⟨v, hv⟩ with ⟨j, hj⟩
    refine mem_achievedSignatures_iff.mpr
      ⟨j.1, by simp only [circularCircuit_length]; omega,
        ⟨(k * j.1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    funext c
    have h1 := circMatrix_pow_mul_row0 hn k (2 ^ n - 1) j.1 (le_of_lt j.2) (stdBasis n) c
    rw [stdBasis_eq_one_matrix, mul_one, ← wireSignature_eq_applyCXCircuit] at h1
    rw [← h1]
    exact congrFun (congrArg Subtype.val hj) c
  · -- Wire permutation at time `L = 2^n - 1`: `C^(k*L) * V(L) = A^L = 1`, so `V(L) = C^(-k*L)`.
    let L := 2 ^ n - 1
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨(i.1 + n - (k * L) % n) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.1 + k * L) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp only
          have hlt : (k * L) % n < n := Nat.mod_lt _ (by omega)
          have hz : (((i.1 + n - (k * L) % n) % n + k * L : ℕ) : ZMod n) = (i.1 : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
              ZMod.natCast_self, ZMod.natCast_mod]
            ring
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz
          rwa [Nat.mod_eq_of_lt i.2] at hmod
        right_inv := fun i => by
          apply Fin.ext; dsimp only
          have hlt : (k * L) % n < n := Nat.mod_lt _ (by omega)
          have hz : (((i.1 + k * L) % n + n - (k * L) % n : ℕ) : ZMod n) = (i.1 : ZMod n) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, Nat.cast_add,
              ZMod.natCast_self, ZMod.natCast_mod]
            ring
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz
          rwa [Nat.mod_eq_of_lt i.2] at hmod }
    refine ⟨σ, fun i => ?_⟩
    funext c
    have hM := shiftMatrix_pow_mul_wireMatrix hn k (stdBasis n) L
    rw [stdBasis_eq_one_matrix, mul_one, hAone] at hM
    have hrow := congrFun (congrFun hM (σ i)) c
    rw [shiftMatrix_pow_mul_apply (by omega), Matrix.of_apply] at hrow
    have hinv : (⟨((σ i).1 + k * L) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
      σ.left_inv i
    rw [hinv, Matrix.one_apply] at hrow
    have hlenQ : Q.length = L := circularCircuit_length n hn k L
    rw [hlenQ, wireSignature_eq_applyCXCircuit, show L = Q.length from hlenQ.symm,
      applyCXCircuit_length]
    change applyCXCircuitFinal (stdBasis n) (circularCircuit n hn k L) i c = stdBasis n (σ i) c
    rw [hrow, stdBasis_apply]
    by_cases h : c = σ i
    · simp [h]
    · simp [h, Ne.symm h]

/-! ### Corollary (`main.tex:769-774`): Primitivity Implies `gcd(l, n) = 1` -/

/-- If `xⁿ + xˡ + 1` (`1 ≤ l < n`) is primitive over `𝔽₂`, then `l` and `n` are coprime
(`main.tex:773`). -/
theorem coprime_of_primitive_trinomial {n l : ℕ} (hl1 : 1 ≤ l) (hln : l < n)
    (hprim : IsPrimitiveOverF2 (f2Trinomial n l)) :
    Nat.Coprime l n := by
  let f := f2Trinomial n l
  have hirr : Irreducible f := (isPrimitiveOverF2_iff.mp hprim).1
  have hdeg : f.natDegree = n := f2Trinomial_natDegree hl1 hln
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hord : orderOf α = 2 ^ n - 1 := by
    rw [← hdeg]; exact (isPrimitiveOverF2_iff_adjoinRoot hirr).mp hprim
  have haev : α ^ n + α ^ l + 1 = 0 := by
    have h0 : Polynomial.aeval α (X ^ n + X ^ l + 1 : (ZMod 2)[X]) = 0 := by
      change Polynomial.aeval α f = 0
      dsimp only [α]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [map_add, map_pow, aeval_X, map_one] using h0
  have hαNe0 : α ≠ 0 := by
    intro h0
    have haev' := haev
    simp only [h0, zero_pow (by omega : n ≠ 0), zero_pow (by omega : l ≠ 0), zero_add] at haev'
    exact one_ne_zero haev'
  by_contra hnotCop
  let d := Nat.gcd l n
  have hdPos : 1 ≤ d := Nat.gcd_pos_of_pos_left n (by omega)
  have hdGe2 : 2 ≤ d := by
    have : d ≠ 1 := hnotCop
    omega
  have hdvdL : d ∣ l := Nat.gcd_dvd_left l n
  have hdvdN : d ∣ n := Nat.gcd_dvd_right l n
  let l' := l / d
  let n' := n / d
  have hlEq : l = d * l' := (Nat.mul_div_cancel' hdvdL).symm
  have hnEq : n = d * n' := (Nat.mul_div_cancel' hdvdN).symm
  have hl'1 : 1 ≤ l' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvdL) (by omega)
  have hl'n' : l' < n' := by nlinarith
  have hn'2 : 2 ≤ n' := by omega
  let β : AdjoinRoot f := α ^ d
  have hβNe0 : β ≠ 0 := pow_ne_zero d hαNe0
  have hβRoot : Polynomial.aeval β (f2Trinomial n' l') = 0 := by
    change Polynomial.aeval β (X ^ n' + X ^ l' + 1) = 0
    simp only [map_add, map_pow, aeval_X, map_one]
    dsimp only [β]
    rw [← pow_mul, ← pow_mul, ← hnEq, ← hlEq]
    exact haev
  have hβInt : IsIntegral (ZMod 2) β :=
    ⟨f2Trinomial n' l', f2Trinomial_monic hl'1 hl'n', hβRoot⟩
  let g := minpoly (ZMod 2) β
  have hgIrr : Irreducible g := minpoly.irreducible hβInt
  have hgDvd : g ∣ f2Trinomial n' l' := minpoly.dvd (ZMod 2) β hβRoot
  have hgDegLe : g.natDegree ≤ n' := by
    have hne : f2Trinomial n' l' ≠ 0 := (f2Trinomial_monic hl'1 hl'n').ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hgDvd hne
    rwa [f2Trinomial_natDegree hl'1 hl'n'] at hle
  have hgDegPos : 1 ≤ g.natDegree := minpoly.natDegree_pos hβInt
  let : Field (AdjoinRoot g) := (AdjoinRoot.isField_iff_irreducible.mpr hgIrr).toField
  let pbg := AdjoinRoot.powerBasis hgIrr.ne_zero
  let eg : (Fin g.natDegree → ZMod 2) ≃ AdjoinRoot g := pbg.basis.equivFun.toEquiv.symm
  let : Fintype (AdjoinRoot g) := Fintype.ofEquiv (Fin g.natDegree → ZMod 2) eg
  have hcardG : Fintype.card (AdjoinRoot g) = 2 ^ g.natDegree := by
    rw [Fintype.card_congr eg.symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hevalG : Polynomial.eval₂ (Algebra.ofId (ZMod 2) (AdjoinRoot f)) β g = 0 := by
    simpa [Polynomial.aeval_def] using minpoly.aeval (ZMod 2) β
  let ψ : AdjoinRoot g →ₐ[ZMod 2] AdjoinRoot f :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId (ZMod 2) (AdjoinRoot f)) β hevalG
  have hrootNe0 : AdjoinRoot.root g ≠ 0 := by
    intro h0
    have : β = 0 := by rw [← AdjoinRoot.liftAlgHom_root g _ β hevalG, h0, map_zero]
    exact hβNe0 this
  have hrootPow : (AdjoinRoot.root g) ^ (2 ^ g.natDegree - 1) = 1 := by
    rw [← hcardG]
    exact FiniteField.pow_card_sub_one_eq_one (AdjoinRoot.root g) hrootNe0
  have hβPow : β ^ (2 ^ g.natDegree - 1) = 1 := by
    have h1 := congrArg ψ hrootPow
    rw [map_pow, map_one, AdjoinRoot.liftAlgHom_root] at h1
    exact h1
  have hαPow : α ^ (d * (2 ^ g.natDegree - 1)) = 1 := by
    rw [pow_mul]; exact hβPow
  have hexpPos : 0 < d * (2 ^ g.natDegree - 1) := by
    have : 2 ≤ 2 ^ g.natDegree := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ g.natDegree := Nat.pow_le_pow_right (by decide) hgDegPos
    exact Nat.mul_pos (by omega) (by omega)
  have hordLe : orderOf α ≤ d * (2 ^ g.natDegree - 1) :=
    orderOf_le_of_pow_eq_one hexpPos hαPow
  -- Show `d * (2 ^ n' - 1) < 2 ^ (d * n') - 1` for `d ≥ 2`, `n' ≥ 2`.
  have hStrict : ∀ t : ℕ, 2 ≤ t → t * (2 ^ n' - 1) + 1 < 2 ^ (t * n') := by
    intro t ht
    have h4 : 4 ≤ 2 ^ n' := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n' := Nat.pow_le_pow_right (by decide) hn'2
    let M := 2 ^ n' - 1
    have hM3 : 3 ≤ M := by omega
    have hMp : 2 ^ n' = M + 1 := by omega
    induction t, ht using Nat.le_induction with
    | base =>
      have hpow : 2 ^ (2 * n') = (M + 1) * (M + 1) := by rw [two_mul, pow_add, hMp]
      rw [hpow]
      nlinarith
    | succ t ht ih =>
      have hpow : 2 ^ ((t + 1) * n') = 2 ^ (t * n') * (M + 1) := by
        rw [add_mul, one_mul, pow_add, hMp]
      have h1 : 4 ≤ 2 ^ (t * n') := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (t * n') := Nat.pow_le_pow_right (by decide) (by nlinarith)
      rw [hpow, add_mul, one_mul]
      nlinarith
  have hle1 : d * (2 ^ g.natDegree - 1) ≤ d * (2 ^ n' - 1) :=
    Nat.mul_le_mul_left d (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hgDegLe) 1)
  have hlt2 := hStrict d hdGe2
  rw [← hnEq] at hlt2
  omega

/-- **Corollary (`main.tex:769-774`)**:
Let `n > 1` be such that there exists a primitive trinomial `xⁿ + xˡ + 1` over `𝔽₂`.
Then WPA for `n` qubits on the circular topology has a solution in `2ⁿ - 1` `CX` gates. -/
theorem exists_circular_wpa_of_primitive_trinomial {n : ℕ} (hn : 1 < n)
    (hprim : ∃ l : ℕ, 1 ≤ l ∧ l < n ∧ IsPrimitiveOverF2 (f2Trinomial n l)) :
    ∃ Q : CXCircuit n, IsWPASolution (circularGraph n) Q ∧ Q.length = 2 ^ n - 1 := by
  rcases hprim with ⟨l, hl1, hln, hfl⟩
  have hcopL : Nat.Coprime l n := coprime_of_primitive_trinomial hl1 hln hfl
  have : NeZero n := ⟨by omega⟩
  have hu : IsUnit (l : ZMod n) := (ZMod.isUnit_iff_coprime l n).mpr hcopL
  rcases hu with ⟨u, huEq⟩
  let kZ : ZMod n := -(u⁻¹ : (ZMod n)ˣ)
  let k : ℕ := kZ.val
  have hkn : k < n := ZMod.val_lt kZ
  have hklZ : (k : ZMod n) * (l : ZMod n) + 1 = 0 := by
    have hkZ : (k : ZMod n) = kZ := ZMod.natCast_zmod_val kZ
    rw [hkZ, ← huEq]
    simp only [kZ, neg_mul, Units.inv_mul, neg_add_cancel]
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq] at hklZ
    simp only [Nat.cast_zero, zero_mul, zero_add] at hklZ
    have h1 : (1 : ZMod n).val = 1 := by
      have : ((1 : ℕ) : ZMod n).val = 1 := ZMod.val_natCast_of_lt hn
      simpa using this
    rw [hklZ, ZMod.val_zero] at h1
    omega
  have hklMod : (k * l + 1) % n = 0 := by
    have : ((k * l + 1 : ℕ) : ZMod n) = 0 := by simpa using hklZ
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ n).mp this)
  have hcopK : Nat.Coprime k n := by
    rw [← ZMod.isUnit_iff_coprime]
    have hkZ : (k : ZMod n) = kZ := ZMod.natCast_zmod_val kZ
    rw [hkZ]
    exact IsUnit.neg (Units.isUnit u⁻¹)
  exact ⟨circularCircuit n hn k (2 ^ n - 1),
    circle_topo_thm hk1 hkn hcopK hl1 hln hklMod hfl,
    circularCircuit_length n hn k (2 ^ n - 1)⟩

/-! ### Corollary `cor:spa_circle_optimal` (`main.tex:779-786`) -/

/-- **Corollary `cor:spa_circle_optimal` (`main.tex:779-786`)**:
Under the conditions of Theorem `circle_topo_thm`, omitting the last `n` gates yields a circuit of
length `2ⁿ - n - 1` that solves SPA on `circularGraph n`, and is therefore optimal:
`minSPA (circularGraph n) = 2ⁿ - n - 1`. -/
theorem spa_circle_optimal {n k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (hl1 : 1 ≤ l) (hln : l < n) (hkl : (k * l + 1) % n = 0)
    (hprim : IsPrimitiveOverF2 (f2Trinomial n l)) :
    IsSPASolution (circularGraph n) (circularCircuit n (by omega) k (2 ^ n - n - 1)) ∧
    minSPA (circularGraph n) = 2 ^ n - n - 1 := by
  have hn : 2 ≤ n := by omega
  have hwpa := circle_topo_thm hk1 hkn hcop hl1 hln hkl hprim
  rcases isWPASolution_iff.mp hwpa with ⟨hspaFull, σ, hEnd⟩
  have hEnumFull := enumeratesNonzero_iff.mp (isSPASolution_iff.mp hspaFull).2
  let L := 2 ^ n - 1
  let M := 2 ^ n - n - 1
  have hpow : n + 1 ≤ 2 ^ n := by
    have haux : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m; induction m with
      | zero => decide
      | succ m ih => rw [pow_succ]; omega
    exact haux n
  have hML : M + n = L := by dsimp [M, L]; omega
  let QFull := circularCircuit n hn k L
  let QPref := circularCircuit n hn k M
  have hPrefSPA : IsSPASolution (circularGraph n) QPref := by
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨circularCircuit_respects_circular n hn k M, fun v hv => ?_⟩
    classical
    have hex : ∃ t : ℕ, t ≤ L ∧ ∃ w : Fin n, wireSignature QFull t w = v := by
      rcases mem_achievedSignatures_iff.mp (hEnumFull v hv) with ⟨t, ht, w, hw⟩
      exact ⟨t, by simpa [QFull] using ht, w, hw⟩
    let t₀ := Nat.find hex
    have hspec : t₀ ≤ L ∧ ∃ w : Fin n, wireSignature QFull t₀ w = v := Nat.find_spec hex
    rcases hspec.2 with ⟨w, hw⟩
    by_cases hle : t₀ ≤ M
    · refine mem_achievedSignatures_iff.mpr ⟨t₀, by simpa [QPref] using hle, w, ?_⟩
      have htake : QFull.take M = QPref := circularCircuit_take n hn k L M (by omega)
      have hsplit : QFull = QPref ++ QFull.drop M := by
        rw [← htake, List.take_append_drop]
      have hw' : wireSignature QPref t₀ w = wireSignature QFull t₀ w := by
        conv_rhs => rw [hsplit]
        rw [congrFun (wireSignature_append_left QPref (QFull.drop M)
          (by simpa [QPref] using hle)) w]
      rw [hw', hw]
    · exfalso
      have htPos : 0 < t₀ := by omega
      have hprevNe : ∀ w' : Fin n, wireSignature QFull (t₀ - 1) w' ≠ v := by
        intro w' heq
        exact Nat.find_min hex (Nat.sub_lt htPos Nat.one_pos) ⟨by omega, w', heq⟩
      have hltL : t₀ - 1 < QFull.length := by simp only [QFull, circularCircuit_length]; omega
      have hsucc : t₀ - 1 + 1 = t₀ := Nat.sub_add_cancel htPos
      have hwt : w = QFull[t₀ - 1].targ := by
        by_contra hne
        have hstep := wireSignature_succ QFull (t₀ - 1) w
        rw [hsucc, hw] at hstep
        simp only [hltL, ↓reduceDIte, hne, ↓reduceIte] at hstep
        exact hprevNe w hstep.symm
      -- No subsequent gate `j ∈ [t₀, L)` has target `w`, because `j ↦ (k j + 1) % n` is injective
      -- on the last `n` indices `[M, L)`.
      have hnoLater : ∀ j : ℕ, t₀ ≤ j → j < L → (circularGate n hn k j).targ ≠ w := by
        intro j hj1 hj2 heq
        have hgPrev : QFull[t₀ - 1] = circularGate n hn k (t₀ - 1) := by
          simp [QFull, circularCircuit]
        rw [hwt, hgPrev] at heq
        have hmod : (k * j + 1) % n = (k * (t₀ - 1) + 1) % n := congrArg Fin.val heq
        have hz : ((k : ZMod n) * (j : ZMod n) + 1) =
            ((k : ZMod n) * ((t₀ - 1 : ℕ) : ZMod n) + 1) := by
          have h1 : ((k * j + 1 : ℕ) : ZMod n) = ((k * (t₀ - 1) + 1 : ℕ) : ZMod n) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          simpa using h1
        have hz2 : (k : ZMod n) * (j : ZMod n) = (k : ZMod n) * ((t₀ - 1 : ℕ) : ZMod n) :=
          add_right_cancel hz
        rcases (ZMod.isUnit_iff_coprime k n).mpr hcop with ⟨u, huEq⟩
        have hz3 : (j : ZMod n) = ((t₀ - 1 : ℕ) : ZMod n) := by
          have hmul := congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hz2
          simp only [← huEq, ← mul_assoc, Units.inv_mul, one_mul] at hmul
          exact hmul
        have hmodJ : j % n = (t₀ - 1) % n := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz3
        have hdiff : j - (t₀ - 1) < n := by omega
        have hpos : 0 < j - (t₀ - 1) := by omega
        have hdvd : n ∣ j - (t₀ - 1) := by
          have hsub : ((j - (t₀ - 1) : ℕ) : ZMod n) = 0 := by
            rw [Nat.cast_sub (by omega), hz3, sub_self]
          exact (ZMod.natCast_eq_zero_iff _ n).mp hsub
        have hleN := Nat.le_of_dvd hpos hdvd
        omega
      -- Therefore `wireSignature QFull t w = v` for all `t₀ ≤ t ≤ L`.
      have hstay : ∀ t : ℕ, t₀ ≤ t → t ≤ L → wireSignature QFull t w = v := by
        intro t ht1
        induction t, ht1 using Nat.le_induction with
        | base => intro _; exact hw
        | succ t ht1 ih =>
          intro ht2
          have hlt' : t < QFull.length := by simp only [QFull, circularCircuit_length]; omega
          have hstep := wireSignature_succ QFull t w
          have hne : w ≠ QFull[t].targ := by
            have hg : QFull[t] = circularGate n hn k t := by simp [QFull, circularCircuit]
            rw [hg]
            exact Ne.symm (hnoLater t ht1 (by omega))
          simp only [hlt', ↓reduceDIte, hne, ↓reduceIte] at hstep
          rw [hstep, ih (by omega)]
      have hAtEnd : wireSignature QFull QFull.length w = v := by
        have hlenQ : QFull.length = L := circularCircuit_length n hn k L
        rw [hlenQ]; exact hstay L hspec.1 le_rfl
      rw [hEnd w] at hAtEnd
      -- Hence `v = stdBasis n (σ w)` already appeared at time `0 < t₀`!
      exact Nat.find_min hex htPos ⟨Nat.zero_le L, σ w, by rw [wireSignature_zero, hAtEnd]⟩
  refine ⟨hPrefSPA, le_antisymm ?_ ?_⟩
  · calc minSPA (circularGraph n) ≤ QPref.length := minSPA_le_of_isSPASolution hPrefSPA
      _ = M := circularCircuit_length n hn k M
  · -- Lower bound `2^n - n - 1 ≤ minSPA (circularGraph n)` via Lemma `lem:vkt-upper-bound`.
    have hmem := Nat.sInf_mem
      (s := {m | ∃ Q : CXCircuit n, IsSPASolution (circularGraph n) Q ∧ Q.length = m})
      ⟨QPref.length, QPref, hPrefSPA, rfl⟩
    rw [← minSPA_eq_sInf] at hmem
    rcases hmem with ⟨Q, hQ, hlen⟩
    rw [← hlen]
    exact cxCount_ge_of_enumeratesNonzero (isSPASolution_iff.mp hQ).2

/-! ### Corollary `cor:circle_not_primitive` (`main.tex:788-806`) -/

/-- **Corollary `cor:circle_not_primitive` (`main.tex:788-806`)**:
Let `1 ≤ k < n` be coprime, let `1 ≤ l < n` satisfy `k l ≡ -1 (mod n)`, and assume that
`f(x) = xⁿ + xˡ + 1` is irreducible over `𝔽₂` with root order `r` in `𝔽₂[x]/(f)`. Let
`q = (2ⁿ - 1) / r`. Then the WPA problem for `n` qubits in circular topology has a solution of
length at most `2ⁿ + 4 (q - 1) n²` (which is `2ⁿ + (q - 1) O(n²)`). -/
theorem circular_wpa_of_irreducible_trinomial {n k l r : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (hl1 : 1 ≤ l) (hln : l < n) (hkl : (k * l + 1) % n = 0)
    (hirr : Irreducible (f2Trinomial n l))
    (hr : orderOf (AdjoinRoot.root (f2Trinomial n l)) = r) :
    let q := (2 ^ n - 1) / r
    ∃ Q : CXCircuit n,
      IsWPASolution (circularGraph n) Q ∧
      Q.length ≤ 2 ^ n + 4 * (q - 1) * n ^ 2 := by
  intro q
  have hn : 2 ≤ n := by omega
  let f := f2Trinomial n l
  have hdeg : f.natDegree = n := f2Trinomial_natDegree hl1 hln
  let : Field (AdjoinRoot f) := (AdjoinRoot.isField_iff_irreducible.mpr hirr).toField
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let e : (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f := pb.basis.equivFun.toEquiv.symm
  let : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin f.natDegree → ZMod 2) e
  have hcard : Fintype.card (AdjoinRoot f) = 2 ^ n := by
    rw [Fintype.card_congr e.symm]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hdeg]
  let α : AdjoinRoot f := AdjoinRoot.root f
  have hαNe0 : α ≠ 0 := by
    intro h0
    have haev : Polynomial.aeval α (X ^ n + X ^ l + 1 : (ZMod 2)[X]) = 0 := by
      change Polynomial.aeval α f = 0
      dsimp only [α]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_add, map_pow, aeval_X, map_one, h0,
      zero_pow (by omega : n ≠ 0), zero_pow (by omega : l ≠ 0), zero_add] at haev
    exact one_ne_zero haev
  have hrDvd : r ∣ 2 ^ n - 1 := by
    rw [← hr]
    exact orderOf_dvd_of_pow_eq_one
      (by rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one α hαNe0)
  have hrPos : 1 ≤ r := by
    have hpos : 0 < orderOf α := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2 ^ n - 1, by
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        omega,
        by rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one α hαNe0⟩)
    have hordEq : orderOf α = r := hr
    omega
  have hqr : q * r = 2 ^ n - 1 := Nat.div_mul_cancel hrDvd
  have hqPos : 1 ≤ q := by
    have : 1 ≤ 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hrDvd) hrPos
  by_cases hq1 : q = 1
  · -- Primitive case `q = 1`, `r = 2^n - 1`: directly apply `circle_topo_thm`.
    have hrFull : r = 2 ^ n - 1 := by rw [hq1, one_mul] at hqr; exact hqr
    have hprim : IsPrimitiveOverF2 f :=
      (isPrimitiveOverF2_iff_adjoinRoot hirr).mpr (by rw [hr, hrFull, hdeg])
    refine ⟨circularCircuit n hn k (2 ^ n - 1),
      circle_topo_thm hk1 hkn hcop hl1 hln hkl hprim, ?_⟩
    simp only [circularCircuit_length]; omega
  · -- Non-primitive case `q ≥ 2`: loop over `q` cosets of `⟨α⟩` in `(AdjoinRoot f)ˣ` and return
    -- to `stdBasis n` via linear-topology reachability (`linearGraph n ≤ circularGraph n`).
    have hq2 : 2 ≤ q := by omega
    rcases adjoinRoot_matrix_embedding hn hkn hcop hln hkl hirr with
      ⟨φ, hφroot, hφli, hφrowInj⟩
    -- Pick a cyclic generator `g` of `(AdjoinRoot f)ˣ`.
    have : Finite (AdjoinRoot f)ˣ := Finite.of_fintype _
    rcases IsCyclic.exists_generator (α := (AdjoinRoot f)ˣ) with ⟨g, hg⟩
    have hcardUnits : Fintype.card (AdjoinRoot f)ˣ = 2 ^ n - 1 := by
      classical
      rw [Fintype.card_units, hcard]
    have hordG : orderOf g = 2 ^ n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardUnits]
    -- Every nonzero `x ∈ AdjoinRoot f` is `g^s * α^j` for some `s < q`, `j < r`.
    let αu : (AdjoinRoot f)ˣ := Units.mk0 α hαNe0
    have hordαu : orderOf αu = r := by
      have h1 : orderOf (αu : AdjoinRoot f) = orderOf αu :=
        orderOf_injective (Units.coeHom (AdjoinRoot f)) Units.val_injective αu
      change orderOf α = orderOf αu at h1
      rw [← h1, hr]
    let cosetMap : Fin q × Fin r → (AdjoinRoot f)ˣ := fun p => g ^ p.1.1 * αu ^ p.2.1
    have hcosetInj : Function.Injective cosetMap := by
      rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ hEq
      dsimp only [cosetMap] at hEq
      have hsEq : s₁ = s₂ := by
        apply Fin.ext
        by_contra hne
        have hpowr : (g ^ s₁.1) ^ r = (g ^ s₂.1) ^ r := by
          have h1 := congrArg (· ^ r) hEq
          have hαr : ∀ j : ℕ, (αu ^ j) ^ r = 1 := fun j => by
            rw [← pow_mul, mul_comm, pow_mul, ← hordαu, pow_orderOf_eq_one, one_pow]
          rw [mul_pow, mul_pow, hαr j₁.1, hαr j₂.1, mul_one, mul_one] at h1
          exact h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : g ^ ((s₂.1 - s₁.1) * r) = 1 := by
            have hmul : g ^ (s₁.1 * r) * g ^ ((s₂.1 - s₁.1) * r) = g ^ (s₁.1 * r) * 1 := by
              rw [← pow_add, ← add_mul, Nat.add_sub_cancel' (le_of_lt hlt), mul_one]
              simpa [pow_mul] using hpowr.symm
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hordG, ← hqr] at hdvd
          have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hrPos) hdvd
          have : q ≤ s₂.1 - s₁.1 := Nat.le_of_mul_le_mul_right hle hrPos
          omega
        · have h1 : g ^ ((s₁.1 - s₂.1) * r) = 1 := by
            have hmul : g ^ (s₂.1 * r) * g ^ ((s₁.1 - s₂.1) * r) = g ^ (s₂.1 * r) * 1 := by
              rw [← pow_add, ← add_mul, Nat.add_sub_cancel' (le_of_lt hgt), mul_one]
              simpa [pow_mul] using hpowr
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hordG, ← hqr] at hdvd
          have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hrPos) hdvd
          have : q ≤ s₁.1 - s₂.1 := Nat.le_of_mul_le_mul_right hle hrPos
          omega
      subst hsEq
      have hjEq : αu ^ j₁.1 = αu ^ j₂.1 := mul_left_cancel hEq
      have hjFin : j₁ = j₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : αu ^ (j₂.1 - j₁.1) = 1 := by
            have hmul : αu ^ j₁.1 * αu ^ (j₂.1 - j₁.1) = αu ^ j₁.1 * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hjEq]
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hordαu] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · have h1 : αu ^ (j₁.1 - j₂.1) = 1 := by
            have hmul : αu ^ j₂.1 * αu ^ (j₁.1 - j₂.1) = αu ^ j₂.1 * 1 := by
              rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, ← hjEq]
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one h1
          rw [hordαu] at hdvd
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
      exact Prod.ext rfl hjFin
    have hcosetSurj : Function.Surjective cosetMap := by
      have hcardEq : Fintype.card (Fin q × Fin r) = Fintype.card (AdjoinRoot f)ˣ := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcardUnits, hqr]
      exact (Fintype.bijective_iff_injective_and_card cosetMap).mpr ⟨hcosetInj, hcardEq⟩ |>.2
    -- Build the loop over `s = 0, ..., m - 1` by induction on `m ≤ q`.
    have hLoop : ∀ m : ℕ, m ≤ q →
        ∃ Q : CXCircuit n,
          RespectsTopology (circularGraph n) Q ∧
          Q.length ≤ m * r + (m - 1) * (2 * n ^ 2) ∧
          (∀ s j : ℕ, s < m → j < r →
            (fun c => (φ ((g : AdjoinRoot f) ^ s * α ^ j)) ⟨0, by omega⟩ c) ∈
              achievedSignatures Q) := by
      intro m hm
      induction m with
      | zero =>
        exact ⟨[], RespectsTopology.nil, by simp, fun _ _ h => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨Qprev, hCircPrev, hLenPrev, hVisPrev⟩
        let Gs : Fin n → Fin n → ZMod 2 := fun i c => φ ((g : AdjoinRoot f) ^ m) i c
        have hGsLi : LinearIndependent (ZMod 2) Gs :=
          hφli ((g : AdjoinRoot f) ^ m) (pow_ne_zero m g.ne_zero)
        -- Transition from final state of `Qprev` to `Gs` (0 gates if `m = 0`, else `≤ 2 n^2`).
        have hPrep : ∃ P : CXCircuit n,
            RespectsTopology (circularGraph n) P ∧
            P.length ≤ (if m = 0 then 0 else 2 * n ^ 2) ∧
            applyCXCircuitFinal (wireSignature Qprev Qprev.length) P = Gs := by
          by_cases hm0 : m = 0
          · subst hm0
            have hQ0 : Qprev = [] := by
              have : Qprev.length = 0 := by simpa using hLenPrev
              exact List.eq_nil_of_length_eq_zero this
            refine ⟨[], RespectsTopology.nil, by simp, ?_⟩
            funext i c
            rw [applyCXCircuitFinal_nil, hQ0, List.length_nil, wireSignature_zero]
            dsimp only [Gs]
            rw [pow_zero, map_one, Matrix.one_apply, stdBasis_apply]
            by_cases h : c = i
            · simp [h]
            · simp [h, Ne.symm h]
          · simp only [hm0, ↓reduceIte]
            rcases linear_reachability_basis_to_basis
                (wireSignature_linearIndependent Qprev Qprev.length) hGsLi with
              ⟨P, hLinP, hLenP, hEndP⟩
            exact ⟨P, hLinP.mono (linearGraph_le_circularGraph n), hLenP, hEndP⟩
        rcases hPrep with ⟨P, hCircP, hLenP, hEndP⟩
        let R := circularCircuit n hn k r
        refine ⟨Qprev ++ P ++ R,
          (hCircPrev.append hCircP).append (circularCircuit_respects_circular n hn k r),
          ?_, fun s j hs hj => ?_⟩
        · simp only [List.length_append, R, circularCircuit_length]
          by_cases hm0 : m = 0
          · subst hm0; simp only [↓reduceIte] at hLenP; simp only [Nat.zero_mul] at hLenPrev; omega
          · simp only [hm0, ↓reduceIte] at hLenP
            have h1 : (m + 1) * r = m * r + r := by ring
            have h2 : m * (2 * n ^ 2) = (m - 1) * (2 * n ^ 2) + 2 * n ^ 2 := by
              have : m = (m - 1) + 1 := by omega
              conv_lhs => rw [this, add_mul, one_mul]
            simp only [Nat.add_sub_cancel]
            omega
        · by_cases hsm : s < m
          · rcases mem_achievedSignatures_iff.mp (hVisPrev s j hsm hj) with ⟨t, ht, w, hw⟩
            refine mem_achievedSignatures_iff.mpr
              ⟨t, by simp only [List.length_append]; omega, w, ?_⟩
            rw [congrFun (wireSignature_append_left (Qprev ++ P) R
                  (by simp only [List.length_append]; omega)) w,
              congrFun (wireSignature_append_left Qprev P ht) w, hw]
          · have hseq : s = m := by omega
            subst hseq
            refine mem_achievedSignatures_iff.mpr
              ⟨(Qprev ++ P).length + j,
                by simp only [List.length_append, R, circularCircuit_length]; omega,
                ⟨(k * j) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
            rw [congrFun (wireSignature_append_right (Qprev ++ P) R j) _]
            have hEndQP : wireSignature (Qprev ++ P) (Qprev ++ P).length = Gs := by
              rw [List.length_append, wireSignature_append_right Qprev P P.length,
                applyCXCircuit_length, hEndP]
            rw [hEndQP]
            funext c
            rw [← circMatrix_pow_mul_row0 hn k r j (le_of_lt hj) Gs c]
            have hmat : (circMatrix n hn k) ^ j * Matrix.of Gs =
                φ ((g : AdjoinRoot f) ^ s * α ^ j) := by
              have hGsMat : Matrix.of Gs = φ ((g : AdjoinRoot f) ^ s) := rfl
              rw [hGsMat, ← hφroot, ← map_pow, ← map_mul, mul_comm]
            rw [hmat]
    rcases hLoop q le_rfl with ⟨Qmain, hCircMain, hLenMain, hVisMain⟩
    -- Append a linear-reachability return-to-identity block (`≤ 2 n^2` gates) to obtain WPA.
    rcases linear_reachability_to_std (wireSignature_linearIndependent Qmain Qmain.length) with
      ⟨Qret, hLinRet, hLenRet, hEndRet⟩
    refine ⟨Qmain ++ Qret, ?_, ?_⟩
    · rw [isWPASolution_iff, isSPASolution_iff, enumeratesNonzero_iff]
      refine ⟨⟨hCircMain.append (hLinRet.mono (linearGraph_le_circularGraph n)),
        fun v hv => ?_⟩, Equiv.refl _, fun i => ?_⟩
      · -- Every nonzero `v ∈ 𝔽₂ⁿ` is row `0` of `φ x` for some `x ∈ (AdjoinRoot f)ˣ`.
        let row0U : (AdjoinRoot f)ˣ → {u : Fin n → ZMod 2 // u ≠ 0} := fun x =>
          ⟨fun c => φ x.1 ⟨0, by omega⟩ c, by
            intro h0
            have h1 := hφrowInj x.1 0
              (by funext c; rw [map_zero, Matrix.zero_apply]; exact congrFun h0 c)
            exact x.ne_zero h1⟩
        have hrow0UInj : Function.Injective row0U := fun x₁ x₂ hEq =>
          Units.ext (hφrowInj x₁.1 x₂.1 (congrArg Subtype.val hEq))
        have hcardNonzero : Fintype.card {u : Fin n → ZMod 2 // u ≠ 0} = 2 ^ n - 1 := by
          classical
          rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            Fintype.card_subtype_eq]
        have hrow0USurj : Function.Surjective row0U :=
          (Fintype.bijective_iff_injective_and_card row0U).mpr
            ⟨hrow0UInj, by rw [hcardUnits, hcardNonzero]⟩ |>.2
        rcases hrow0USurj ⟨v, hv⟩ with ⟨x, hx⟩
        rcases hcosetSurj x with ⟨⟨s, j⟩, hsj⟩
        have hvEq : v = fun c => φ ((g : AdjoinRoot f) ^ s.1 * α ^ j.1) ⟨0, by omega⟩ c := by
          have h1 := congrArg Subtype.val hx
          dsimp only [row0U] at h1
          rw [← h1, ← hsj]
          rfl
        rcases mem_achievedSignatures_iff.mp (hVisMain s.1 j.1 s.2 j.2) with ⟨t, ht, w, hw⟩
        refine mem_achievedSignatures_iff.mpr
          ⟨t, by simp only [List.length_append]; omega, w, ?_⟩
        rw [congrFun (wireSignature_append_left Qmain Qret ht) w, hw, hvEq]
      · rw [List.length_append, congrFun (wireSignature_append_right Qmain Qret Qret.length) i,
          applyCXCircuit_length, hEndRet, Equiv.refl_apply]
    · simp only [List.length_append]
      have h1 : (q - 1) * (2 * n ^ 2) + 2 * n ^ 2 ≤ 4 * (q - 1) * n ^ 2 := by
        have h2 : 1 ≤ q - 1 := by omega
        nlinarith
      omega

end Papers.arxiv_2403_02109
