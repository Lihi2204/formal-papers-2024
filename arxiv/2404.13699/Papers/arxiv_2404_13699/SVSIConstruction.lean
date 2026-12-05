module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.QuantumGadgets
import Papers.arxiv_2404_13699.QuantumOR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SV-SI-OWSG Construction and Statistical Invertibility from EFI Pairs

This module constructs the uniform QPT state generator `svsiCore` from an arbitrary `EFIPair` and
proves its exact output state factorization (`svsiCore_state_eq`), uniform key distribution
(`svsiCore_keyProb`), and statistical invertibility (`svsiCore_statInvertible`), providing the
first half of Lemma 3 (`lem:efi-to-sv-si-owsg`, `main.tex:1290`).

## Main definitions

* `Papers.arxiv_2404_13699.piProdMatrix`: tensor product of a `Fin k`-indexed matrix family.
* `Papers.arxiv_2404_13699.svsiCore`: uniform QPT key/state generator built from an `EFIPair`.
* `Papers.arxiv_2404_13699.flatProdState`: linearized `t`-copy product state for hybrid proofs.

## Main results

* `Papers.arxiv_2404_13699.svsiCore_keyProb`: key distribution is uniform `(1 / 2) ^ n`.
* `Papers.arxiv_2404_13699.svsiCore_state_eq`: output state equals
  `⨂_{i < n} (E.state (k i) n)^{\otimes m n}`.
* `Papers.arxiv_2404_13699.svsiCore_statInvertible`: Helstrom tensor-power POVM recovers `k`
  with probability `≥ 1 - negl(n)` and misidentifies any `k' ≠ k` with probability `≤ negl(n)`.
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder MatrixOrder

/-! ### Product Density Matrices and Index Equivalences -/

/-- Product of a family of square matrices indexed by `Fin k`. -/
def piProdMatrix {ι : Type*} (k : ℕ) (A : Fin k → Matrix ι ι ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun x y => ∏ i : Fin k, A i (x i) (y i)

theorem piProdMatrix_apply {ι : Type*} (k : ℕ) (A : Fin k → Matrix ι ι ℂ)
    (x y : Fin k → ι) : piProdMatrix k A x y = ∏ i : Fin k, A i (x i) (y i) := by rfl

theorem piProdMatrix_densityProb_tensorPowerPOVM {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (k : ℕ) (M : Fin k → POVM α ι) (ρ : Fin k → Matrix ι ι ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) (a : Fin k → α) :
    (tensorPowerPOVM k M).densityProb (piProdMatrix k ρ) a =
      ∏ i : Fin k, (M i).densityProb (ρ i) (a i) := by
  have hcomplex :
      ((tensorPowerPOVM k M).effect a * piProdMatrix k ρ).trace =
        ∏ i : Fin k, ((M i).effect (a i) * ρ i).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPowerPOVM_effect_apply,
      piProdMatrix_apply]
    have h1 : ∀ x : Fin k → ι,
        (∑ z : Fin k → ι, (∏ i, (M i).effect (a i) (x i) (z i)) * ∏ i, ρ i (z i) (x i)) =
          ∏ i : Fin k, ∑ u : ι, (M i).effect (a i) (x i) u * ρ i u (x i) := fun x => by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun i u => (M i).effect (a i) (x i) u * ρ i u (x i)).symm
    simp_rw [h1]
    exact (Fintype.prod_sum fun i x => ∑ u : ι, (M i).effect (a i) x u * ρ i u x).symm
  have hreal (i : Fin k) :
      ((M i).effect (a i) * ρ i).trace = (((M i).densityProb (ρ i) (a i) : ℝ) : ℂ) := by
    have hnn := Matrix.PosSemidef.trace_mul_nonneg ((M i).posSemidef (a i)) (hρ i)
    exact Complex.ext rfl (by simp [POVM.densityProb, (Complex.nonneg_iff.mp hnn).2.symm])
  rw [POVM.densityProb, hcomplex]
  simp_rw [hreal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- Linearization equivalence `Fin (a * b) ≃ Fin a × Fin b` (row-major: `i * b + j`). -/
def mulFinEquiv (a b : ℕ) : Fin (a * b) ≃ Fin a × Fin b where
  toFun r :=
    if hb : b = 0 then False.elim (by rw [hb, mul_zero] at r; exact Fin.elim0 r)
    else
      have hpos : 0 < b := Nat.pos_of_ne_zero hb
      (⟨r.1 / b, (Nat.div_lt_iff_lt_mul hpos).mpr r.2⟩, ⟨r.1 % b, Nat.mod_lt r.1 hpos⟩)
  invFun p := ⟨p.1.1 * b + p.2.1, by
    have h1 := Nat.succ_le_of_lt p.1.2
    have h2 := p.2.2
    have : (p.1.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    nlinarith⟩
  left_inv r := by
    by_cases hb : b = 0
    · exfalso; rw [hb, mul_zero] at r; exact Fin.elim0 r
    · simp only [hb, ↓reduceDIte]
      exact Fin.ext (Nat.div_add_mod' r.1 b)
  right_inv p := by
    have hb : b ≠ 0 := fun h => by rw [h] at p; exact Fin.elim0 p.2
    have hpos : 0 < b := Nat.pos_of_ne_zero hb
    simp only [hb, ↓reduceDIte]
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]

/-- Equivalence splitting `n * m * s` qubits into `Fin n → Fin m → Fin s → Bool`. -/
def svsiBitsEquiv (n m s : ℕ) :
    (Fin (n * m * s) → Bool) ≃ (Fin n → Fin m → Fin s → Bool) :=
  (tensorBitsEquiv s (n * m)).trans
    ((Equiv.arrowCongr (mulFinEquiv n m) (Equiv.refl (Fin s → Bool))).trans (Equiv.curry _ _ _))

/-- Equivalence splitting `t * (n * m * s)` qubits into `t * (n * m)` slots of `s` qubits. -/
def flatSlotsEquiv (t n m s : ℕ) :
    (Fin (t * (n * m * s)) → Bool) ≃ (Fin (t * (n * m)) → Fin s → Bool) :=
  (Equiv.arrowCongr (finCongr (Nat.mul_assoc t (n * m) s).symm) (Equiv.refl Bool)).trans
    (tensorBitsEquiv s (t * (n * m)))

theorem flatSlotsEquiv_apply (t n m s : ℕ) (x : Fin (t * (n * m * s)) → Bool)
    (u : Fin (t * (n * m))) (j : Fin s) :
    flatSlotsEquiv t n m s x u j =
      x ⟨u.1 * s + j.1, by
        have h1 : (u.1 + 1) * s ≤ (t * (n * m)) * s :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt u.2)
        have h2 : (t * (n * m)) * s = t * (n * m * s) := Nat.mul_assoc t (n * m) s
        have := j.2
        nlinarith [h1, h2]⟩ := by
  dsimp only [flatSlotsEquiv, Equiv.trans_apply]
  rw [tensorBitsEquiv_apply]
  rfl

/-- Product state on `t * (n * m * s)` qubits given a bit vector `β : Fin (t * (n * m)) → Bool`. -/
noncomputable def flatProdState (E : EFIPair) (t m : ℕ → ℕ) (n : ℕ)
    (β : Fin (t n * (n * m n)) → Bool) :
    Matrix (Fin (t n * (n * m n * E.stateWires n)) → Bool)
      (Fin (t n * (n * m n * E.stateWires n)) → Bool) ℂ :=
  Matrix.reindex (flatSlotsEquiv (t n) n (m n) (E.stateWires n)).symm
    (flatSlotsEquiv (t n) n (m n) (E.stateWires n)).symm
    (piProdMatrix (t n * (n * m n)) fun u => E.state (β u) n)

theorem flatProdState_eq (E : EFIPair) (t m : ℕ → ℕ) (n : ℕ)
    (β : Fin (t n * (n * m n)) → Bool) :
    flatProdState E t m n β =
      Matrix.reindex (flatSlotsEquiv (t n) n (m n) (E.stateWires n)).symm
        (flatSlotsEquiv (t n) n (m n) (E.stateWires n)).symm
        (piProdMatrix (t n * (n * m n)) fun u => E.state (β u) n) := by rfl

theorem isDensityMatrix_flatProdState (E : EFIPair) (t m : ℕ → ℕ) (n : ℕ)
    (β : Fin (t n * (n * m n)) → Bool) :
    IsDensityMatrix (flatProdState E t m n β) := by
  apply isDensityMatrix_reindex
  refine ⟨?_, ?_⟩
  · have hfac (u : Fin (t n * (n * m n))) :
        E.state (β u) n = (CFC.sqrt (E.state (β u) n))ᴴ * CFC.sqrt (E.state (β u) n) := by
      have hH : (CFC.sqrt (E.state (β u) n))ᴴ = CFC.sqrt (E.state (β u) n) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [hH, CFC.sqrt_mul_sqrt_self _ (E.isDensityMatrix_state (β u) n).posSemidef.nonneg]
    let B : Matrix (Fin (t n * (n * m n)) → Fin (E.stateWires n) → Bool)
        (Fin (t n * (n * m n)) → Fin (E.stateWires n) → Bool) ℂ :=
      Matrix.of fun x y => ∏ u, CFC.sqrt (E.state (β u) n) (x u) (y u)
    have heq : piProdMatrix (t n * (n * m n)) (fun u => E.state (β u) n) = Bᴴ * B := by
      ext x y
      simp only [piProdMatrix_apply, Matrix.mul_apply, conjTranspose_apply, B, Matrix.of_apply]
      have h1 : (∏ u, E.state (β u) n (x u) (y u)) =
          ∏ u, ∑ z, star (CFC.sqrt (E.state (β u) n) z (x u)) *
            CFC.sqrt (E.state (β u) n) z (y u) := by
        refine Finset.prod_congr rfl fun u _ => ?_
        conv_lhs => rw [hfac u]
        simp [Matrix.mul_apply, conjTranspose_apply]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.prod_mul_distrib, Complex.star_def, map_prod (starRingEnd ℂ)]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self B
  · simp only [Matrix.trace, Matrix.diag_apply, piProdMatrix_apply]
    rw [← Fintype.prod_sum (fun u x => E.state (β u) n x x)]
    refine Finset.prod_eq_one fun u _ => (E.isDensityMatrix_state (β u) n).trace_eq_one

/-- Slot-to-key-index projection for `u : Fin (t * (n * m))`. -/
def slotKeyIdx (t n m : ℕ) (u : Fin (t * (n * m))) : Fin n :=
  (mulFinEquiv n m (mulFinEquiv t (n * m) u).2).1

/-! ### Uniform QPT State Generator `svsiCore` -/

section Core

/-- Wire map placing the `idx`-th copy of `E.gen b` (which has `s + a` wires) into a workspace of
size `nm * s + (n + (nm * a + 1))`. -/
private def slotWireMap (n s a nm idx w : ℕ) : ℕ :=
  if w < s then idx * s + w else nm * s + n + idx * a + (w - s)

private lemma slotWireMap_lt {n s a nm idx w : ℕ} (hidx : idx < nm) (hw : w < s + a) :
    slotWireMap n s a nm idx w < nm * s + (n + (nm * a + 1)) := by
  dsimp only [slotWireMap]
  split_ifs with h
  · have : (idx + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hidx)
    nlinarith
  · have : (idx + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hidx)
    have hws : w - s < a := by omega
    nlinarith

private lemma slotWireMap_inj {n s a nm idx w₁ w₂ : ℕ} (hidx : idx < nm)
    (heq : slotWireMap n s a nm idx w₁ = slotWireMap n s a nm idx w₂) : w₁ = w₂ := by
  dsimp only [slotWireMap] at heq
  have hlt1 : ∀ u < s, idx * s + u < nm * s := fun u hu => by
    have : (idx + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hidx); nlinarith
  by_cases hw1 : w₁ < s <;> by_cases hw2 : w₂ < s
  · simp only [hw1, hw2, ↓reduceIte] at heq; omega
  · simp only [hw1, hw2, ↓reduceIte] at heq; have := hlt1 w₁ hw1; omega
  · simp only [hw1, hw2, ↓reduceIte] at heq; have := hlt1 w₂ hw2; omega
  · simp only [hw1, hw2, ↓reduceIte] at heq; omega

private lemma slotWireMap_ne_key {n s a nm idx w i : ℕ} (hidx : idx < nm) (hi : i < n) :
    slotWireMap n s a nm idx w ≠ nm * s + i := by
  dsimp only [slotWireMap]
  split_ifs with h
  · have : (idx + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hidx); nlinarith
  · omega

private lemma slotWireMap_ne_anc {n s a nm idx w : ℕ} (hidx : idx < nm) (hw : w < s + a) :
    slotWireMap n s a nm idx w ≠ nm * s + n + nm * a := by
  dsimp only [slotWireMap]
  split_ifs with h
  · have : (idx + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hidx); nlinarith
  · have : (idx + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hidx)
    have hws : w - s < a := by omega
    nlinarith

private def slotEmb (n s a nm idx : ℕ) (hidx : idx < nm) :
    Fin (s + a) ↪ Fin (nm * s + (n + (nm * a + 1))) where
  toFun w := ⟨slotWireMap n s a nm idx w.1, slotWireMap_lt hidx w.2⟩
  inj' _ _ h := Fin.ext (slotWireMap_inj hidx (congrArg Fin.val h))

private lemma slotEmb_val {n s a nm idx : ℕ} (hidx : idx < nm) (w : Fin (s + a)) :
    (slotEmb n s a nm idx hidx w).1 = slotWireMap n s a nm idx w.1 := rfl

private def slotEmbFin (E : EFIPair) (m : ℕ → ℕ) (b : Bool) (n idx : ℕ)
    (hidx : idx < n * m n) :
    Fin ((E.gen b).wires n) ↪
      Fin (n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1))) :=
  (finCongr (E.gen_wires b n)).toEmbedding.trans
    (slotEmb n (E.stateWires n) (E.ancWires n) (n * m n) idx hidx)

private def svsiSlotGates (E : EFIPair) (m : ℕ → ℕ) (n i j : ℕ) : List QGateCode :=
  let s := E.stateWires n
  let a := E.ancWires n
  let nm := n * m n
  let idx := i * m n + j
  let ctrl := nm * s + i
  let anc := nm * s + n + nm * a
  let g0 := ((E.gen false).gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx))
  let g1 := ((E.gen true).gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx))
  [QGateCode.not ctrl] ++ QGateCode.controlList ctrl anc g0 ++
    [QGateCode.not ctrl] ++ QGateCode.controlList ctrl anc g1

private def svsiStateGates (E : EFIPair) (m : ℕ → ℕ) (n : ℕ) : List QGateCode :=
  (List.range n).flatMap fun i =>
    (List.range (m n)).flatMap fun j => svsiSlotGates E m n i j

private lemma computableInPolyTime_idUnary :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by fun_prop

private lemma computableInPolyTime_svsiStateGates (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (svsiStateGates E m) encUnary (encList encQGateCode) := by
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  have hn3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) enc3 encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
  have hi3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) enc3 encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
  have hj3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) enc3 encUnary :=
    ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hs3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => E.stateWires q.1.1) enc3 encUnary :=
    E.stateWires_poly.comp hn3
  have ha3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => E.ancWires q.1.1) enc3 encUnary :=
    E.ancWires_poly.comp hn3
  have hm3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => m q.1.1) enc3 encUnary :=
    hm.comp hn3
  have hnm3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 * m q.1.1) enc3 encUnary :=
    ComputableInPolyTime.unary_mul' hn3 hm3
  have hidx3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 * m q.1.1 + q.2) enc3 encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi3 hm3) hj3
  have hctrl3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => q.1.1 * m q.1.1 * E.stateWires q.1.1 + q.1.2) enc3 encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hnm3 hs3) hi3
  have hanc3 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        q.1.1 * m q.1.1 * E.stateWires q.1.1 + q.1.1 + q.1.1 * m q.1.1 * E.ancWires q.1.1)
      enc3 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hnm3 hs3) hn3)
      (ComputableInPolyTime.unary_mul' hnm3 ha3)
  have hmapW : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        slotWireMap p.1.1.1 (E.stateWires p.1.1.1) (E.ancWires p.1.1.1)
          (p.1.1.1 * m p.1.1.1) (p.1.1.2 * m p.1.1.1 + p.1.2) p.2)
      (encPair enc3 encUnary) encUnary := by
    have hq := ComputableInPolyTime.fst enc3 encUnary
    have hw := ComputableInPolyTime.snd enc3 encUnary
    have hs4 := hs3.comp hq
    have ha4 := ha3.comp hq
    have hnm4 := hnm3.comp hq
    have hn4 := hn3.comp hq
    have hidx4 := hidx3.comp hq
    have hcond : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (p.2 < E.stateWires p.1.1.1))
        (encPair enc3 encUnary) encBool := by
      have hsub := ComputableInPolyTime.unary_sub' hs4 hw
      have hbne := ComputableInPolyTime.bne hsub (ComputableInPolyTime.const 0)
      have heq : (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (E.stateWires p.1.1.1 - p.2) != 0) =
          (fun p => decide (p.2 < E.stateWires p.1.1.1)) := by
        funext p
        by_cases h : p.2 < E.stateWires p.1.1.1
        · have : E.stateWires p.1.1.1 - p.2 ≠ 0 := by omega
          simp [h, bne_iff_ne, this]
        · have : E.stateWires p.1.1.1 - p.2 = 0 := by omega
          simp [h, this]
      exact heq ▸ hbne
    have hthen := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hidx4 hs4) hw
    have helse := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hnm4 hs4) hn4)
        (ComputableInPolyTime.unary_mul' hidx4 ha4))
      (ComputableInPolyTime.unary_sub' hw hs4)
    have hite := ComputableInPolyTime.ite' hcond hthen helse
    have heq : (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        if decide (p.2 < E.stateWires p.1.1.1) = true then
          (p.1.1.2 * m p.1.1.1 + p.1.2) * E.stateWires p.1.1.1 + p.2
        else
          p.1.1.1 * m p.1.1.1 * E.stateWires p.1.1.1 + p.1.1.1 +
            (p.1.1.2 * m p.1.1.1 + p.1.2) * E.ancWires p.1.1.1 + (p.2 - E.stateWires p.1.1.1)) =
        (fun p => slotWireMap p.1.1.1 (E.stateWires p.1.1.1) (E.ancWires p.1.1.1)
          (p.1.1.1 * m p.1.1.1) (p.1.1.2 * m p.1.1.1 + p.1.2) p.2) := by
      funext p; by_cases h : p.2 < E.stateWires p.1.1.1 <;> simp [slotWireMap, h]
    exact heq ▸ hite
  have hslot : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => svsiSlotGates E m q.1.1 q.1.2 q.2) enc3 (encList encQGateCode) := by
    have hnot : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          [QGateCode.not (q.1.1 * m q.1.1 * E.stateWires q.1.1 + q.1.2)])
        enc3 (encList encQGateCode) := by
      fun_prop
    have hc (b' : Bool) : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          QGateCode.controlList
            (q.1.1 * m q.1.1 * E.stateWires q.1.1 + q.1.2)
            (q.1.1 * m q.1.1 * E.stateWires q.1.1 + q.1.1 + q.1.1 * m q.1.1 * E.ancWires q.1.1)
            (((E.gen b').gates q.1.1).map
              (QGateCode.mapWires
                (slotWireMap q.1.1 (E.stateWires q.1.1) (E.ancWires q.1.1)
                  (q.1.1 * m q.1.1) (q.1.2 * m q.1.1 + q.2)))))
        enc3 (encList encQGateCode) :=
      computableInPolyTime_controlList hctrl3 hanc3
        (computableInPolyTime_mapWires hmapW ((E.gen b').gates_poly.comp hn3))
    have ha1 := (ComputableInPolyTime.listAppend encQGateCode).comp (hnot.pair (hc false))
    have ha2 := (ComputableInPolyTime.listAppend encQGateCode).comp (ha1.pair hnot)
    exact (ComputableInPolyTime.listAppend encQGateCode).comp (ha2.pair (hc true))
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (m p.1)).flatMap fun j => svsiSlotGates E m p.1 p.2 j)
      (encPair encUnary encUnary) (encList encQGateCode) := by
    have hr : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (m p.1))
        (encPair encUnary encUnary) (encList encUnary) := by
      have hm1 := hm.comp (ComputableInPolyTime.fst encUnary encUnary)
      fun_prop
    exact ComputableInPolyTime.flatMapWithInput hr hslot
  have hrange : ComputableInPolyTime (fun n => List.range n) encUnary (encList encUnary) := by
    fun_prop
  exact ComputableInPolyTime.flatMapWithInput hrange hinner

private lemma wellFormed_svsiSlotGates (E : EFIPair) (m : ℕ → ℕ) (n i j : ℕ)
    (hi : i < n) (hj : j < m n) :
    ∀ g ∈ svsiSlotGates E m n i j,
      g.WellFormed (n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1))) := by
  let s := E.stateWires n
  let a := E.ancWires n
  let nm := n * m n
  let idx := i * m n + j
  have hidx : idx < nm := by
    have : (i + 1) * m n ≤ n * m n := Nat.mul_le_mul_right (m n) (Nat.succ_le_of_lt hi)
    dsimp only [idx, nm]
    nlinarith
  have hmap_wf (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        g.WellFormed (nm * s + (n + (nm * a + 1))) := by
    intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact QGateCode.wellFormed_mapWires (fun _ hw => slotWireMap_lt hidx hw)
      (fun _ _ _ _ heq => slotWireMap_inj hidx heq)
      ((E.gen_wires b' n) ▸ (E.gen b').wellFormed n g' hg')
  have hmap_neCtrl (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        (nm * s + i) ∉ g.wires := by
    intro g hg hmem; obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
    rw [QGateCode.wires_mapWires, List.mem_map] at hmem; obtain ⟨w, _, heq⟩ := hmem
    exact slotWireMap_ne_key hidx hi heq
  have hmap_neAnc (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        (nm * s + n + nm * a) ∉ g.wires := by
    intro g hg hmem; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [QGateCode.wires_mapWires, List.mem_map] at hmem; obtain ⟨w, hw, heq⟩ := hmem
    exact slotWireMap_ne_anc hidx
      (QGateCode.mem_wires_lt_of_wellFormed
        ((E.gen_wires b' n) ▸ (E.gen b').wellFormed n g' hg') hw)
      heq
  intro g hg
  simp only [svsiSlotGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((rfl | hg) | rfl) | hg
  · exact QGateCode.wellFormed_not (by omega)
  · exact QGateCode.wellFormed_controlList (by omega) (by omega) (by omega)
      (hmap_wf false) (hmap_neCtrl false) (hmap_neAnc false) g hg
  · exact QGateCode.wellFormed_not (by omega)
  · exact QGateCode.wellFormed_controlList (by omega) (by omega) (by omega)
      (hmap_wf true) (hmap_neCtrl true) (hmap_neAnc true) g hg

private lemma wellFormed_svsiStateGates (E : EFIPair) (m : ℕ → ℕ) (n : ℕ) :
    ∀ g ∈ svsiStateGates E m n,
      g.WellFormed (n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1))) := by
  intro g hg
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
  exact wellFormed_svsiSlotGates E m n i j (List.mem_range.mp hi) (List.mem_range.mp hj) g hg

end Core

/-- Uniform QPT key generator circuit for `svsiCore` (Hadamard layer on `n` qubits). -/
def svsiCoreKeyGen : UniformQPTCircuit where
  wires := fun n => n + 0
  gates := fun n => hadamardLayer 0 n
  wires_poly := ComputableInPolyTime.unary_add' computableInPolyTime_idUnary
    (ComputableInPolyTime.const 0)
  gates_poly := computableInPolyTime_hadamardLayer (ComputableInPolyTime.const 0)
    computableInPolyTime_idUnary
  wellFormed := fun _ => wellFormed_hadamardLayer (by omega)

/-- Uniform QPT state generator circuit for `svsiCore`. -/
def svsiCoreStateGen (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) : UniformQPTCircuit where
  wires := fun n => n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1))
  gates := svsiStateGates E m
  wires_poly := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' computableInPolyTime_idUnary hm) E.stateWires_poly)
    (ComputableInPolyTime.unary_add' computableInPolyTime_idUnary
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_mul' computableInPolyTime_idUnary hm) E.ancWires_poly)
        (ComputableInPolyTime.const 1)))
  gates_poly := computableInPolyTime_svsiStateGates E m hm
  wellFormed := wellFormed_svsiStateGates E m

/-- State generator core built from an EFI pair `E` with repetition count `m : ℕ → ℕ`. -/
abbrev svsiCore (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) : StateGeneratorCore where
  keyAnc := fun _ => 0
  stateWires := fun n => n * m n * E.stateWires n
  stateAnc := fun n => n * m n * E.ancWires n + 1
  keyAnc_poly := by exact ComputableInPolyTime.const 0
  stateWires_poly := by
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' computableInPolyTime_idUnary hm) E.stateWires_poly
  stateAnc_poly := by
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' computableInPolyTime_idUnary hm) E.ancWires_poly)
      (ComputableInPolyTime.const 1)
  keyGen := svsiCoreKeyGen
  stateGen := svsiCoreStateGen E m hm
  keyGen_wires := by intro _; rfl
  stateGen_wires := by intro _; rfl

@[simp] theorem svsiCore_stateWires (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) (n : ℕ) :
    (svsiCore E m hm).stateWires n = n * m n * E.stateWires n := by rfl

theorem svsiCore_keyProb (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) (n : ℕ) (k : Fin n → Bool) :
    (svsiCore E m hm).keyProb n k = (1 / 2 : ℝ) ^ n := by
  rw [StateGeneratorCore.keyProb_eq, measPrefixPOVM_densityProb_pureState]
  have heval : (svsiCore E m hm).keyGenPure n =
      ∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket r := by
    have hhad := eval_hadamardLayer_ket (N := n + 0) (o := 0) (p := n) (by omega)
      (fun _ => false) (fun _ => rfl)
    ext x
    rw [StateGeneratorCore.keyGenPure_apply, UniformQPTCircuit.evalState_eq]
    change (QGateCode.eval (n + 0) (hadamardLayer 0 n) (ket fun _ => false)).ofLp x = _
    rw [hhad, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hg : glue (blockEmb 0 (by omega : 0 + n ≤ n + 0)) r (fun _ => false) = r := by
      funext i
      rw [glue_blockEmb_apply, dite_eq_left (by have := i.2; omega)]
      congr 1
    rw [hg]
  rw [heval]
  have hsum :
      (∑ x : Fin (n + 0) → Bool,
        if (fun i : Fin n => x ⟨i.1, by omega⟩) = k then
          ‖(∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket r).ofLp x‖ ^ 2
        else 0) =
      ‖(∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket r).ofLp k‖ ^ 2 := by
    refine (Finset.sum_eq_single (a := (k : Fin (n + 0) → Bool))
      (fun x _ hx => by
        have hne : (fun i : Fin n => x ⟨i.1, by omega⟩) ≠ k := fun h =>
          hx (funext fun i => congrFun h i)
        exact ite_eq_right hne)
      (fun habs => (habs (Finset.mem_univ _)).elim)).trans ?_
    exact ite_eq_left rfl
  rw [hsum]
  have hval : (∑ r : Fin n → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ket r).ofLp k =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hval, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), ← pow_mul, mul_comm, pow_mul,
    inv_pow, Real.sq_sqrt (by norm_num), one_div]

private lemma eval_svsiSlotGates_ket (E : EFIPair) (m : ℕ → ℕ) (n i j : ℕ)
    (hi : i < n) (hj : j < m n)
    (X : Fin (n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1))) → Bool)
    (hslot0 : ∀ w : Fin (E.stateWires n + E.ancWires n),
      X (slotEmb n (E.stateWires n) (E.ancWires n) (n * m n) (i * m n + j)
        (by
          have : (i + 1) * m n ≤ n * m n := Nat.mul_le_mul_right (m n) (Nat.succ_le_of_lt hi)
          nlinarith) w) = false)
    (hanc0 : X ⟨n * m n * E.stateWires n + n + n * m n * E.ancWires n, by omega⟩ = false) :
    QGateCode.eval (n * m n * E.stateWires n + (n + (n * m n * E.ancWires n + 1)))
        (svsiSlotGates E m n i j) (ket X) =
      ∑ z : Fin (E.stateWires n + E.ancWires n) → Bool,
        (E.pureVec (X ⟨n * m n * E.stateWires n + i, by omega⟩) n).ofLp z •
          ket (glue (slotEmb n (E.stateWires n) (E.ancWires n) (n * m n) (i * m n + j)
            (by
              have : (i + 1) * m n ≤ n * m n := Nat.mul_le_mul_right (m n) (Nat.succ_le_of_lt hi)
              nlinarith)) z X) := by
  let nm := n * m n
  let s := E.stateWires n
  let a := E.ancWires n
  let idx := i * m n + j
  have hidx : idx < nm := by
    have : (i + 1) * m n ≤ n * m n := Nat.mul_le_mul_right (m n) (Nat.succ_le_of_lt hi)
    dsimp only [idx, nm]; nlinarith
  let N := nm * s + (n + (nm * a + 1))
  let ctrl := nm * s + i
  let anc := nm * s + n + nm * a
  have hctrl_lt : ctrl < N := by dsimp only [ctrl, N]; omega
  have hanc_lt : anc < N := by dsimp only [anc, N]; omega
  have hctrl_ne_anc : ctrl ≠ anc := by dsimp only [ctrl, anc]; omega
  let b := X ⟨ctrl, hctrl_lt⟩
  have hmap_wf (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        g.WellFormed N := by
    intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact QGateCode.wellFormed_mapWires (fun _ hw => slotWireMap_lt hidx hw)
      (fun _ _ _ _ heq => slotWireMap_inj hidx heq)
      ((E.gen_wires b' n) ▸ (E.gen b').wellFormed n g' hg')
  have hmap_neCtrl (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        ctrl ∉ g.wires := by
    intro g hg hm; obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
    rw [QGateCode.wires_mapWires, List.mem_map] at hm; obtain ⟨w, _, heq⟩ := hm
    exact slotWireMap_ne_key hidx hi heq
  have hmap_neAnc (b' : Bool) :
      ∀ g ∈ ((E.gen b').gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)),
        anc ∉ g.wires := by
    intro g hg hm; obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rw [QGateCode.wires_mapWires, List.mem_map] at hm; obtain ⟨w, hw, heq⟩ := hm
    exact slotWireMap_ne_anc hidx
      (QGateCode.mem_wires_lt_of_wellFormed
        ((E.gen_wires b' n) ▸ (E.gen b').wellFormed n g' hg') hw)
      heq
  have hglue_ctrl (b' : Bool) (z : Fin ((E.gen b').wires n) → Bool) (Y : Fin N → Bool) :
      glue (slotEmbFin E m b' n idx hidx) z Y ⟨ctrl, hctrl_lt⟩ = Y ⟨ctrl, hctrl_lt⟩ :=
    glue_of_not _ _ _ fun w hw => slotWireMap_ne_key hidx hi (congrArg Fin.val hw)
  have hglue_anc (b' : Bool) (z : Fin ((E.gen b').wires n) → Bool) (Y : Fin N → Bool) :
      glue (slotEmbFin E m b' n idx hidx) z Y ⟨anc, hanc_lt⟩ = Y ⟨anc, hanc_lt⟩ :=
    glue_of_not _ _ _ fun w hw =>
      slotWireMap_ne_anc hidx (by have := E.gen_wires b' n; have := w.2; omega)
        (congrArg Fin.val hw)
  let X' := Function.update X ⟨ctrl, hctrl_lt⟩ (!b)
  have hX'_anc : X' ⟨anc, hanc_lt⟩ = false := by
    dsimp only [X']
    rw [Function.update_of_ne (fun h => hctrl_ne_anc.symm (congrArg Fin.val h))]; exact hanc0
  have hX'_back : Function.update X' ⟨ctrl, hctrl_lt⟩ (!X' ⟨ctrl, hctrl_lt⟩) = X := by
    funext r
    by_cases hr : r = ⟨ctrl, hctrl_lt⟩
    · subst hr; simp [X', b]
    · simp [X', Function.update_of_ne hr]
  have hX'_slot (b' : Bool) : X' ∘ slotEmbFin E m b' n idx hidx = fun _ => false := by
    funext w
    have hne : slotEmbFin E m b' n idx hidx w ≠ ⟨ctrl, hctrl_lt⟩ := fun h =>
      slotWireMap_ne_key hidx hi (congrArg Fin.val h)
    dsimp only [Function.comp_apply, X']
    rw [Function.update_of_ne hne]
    exact hslot0 (finCongr (E.gen_wires b' n) w)
  have hX_slot (b' : Bool) : X ∘ slotEmbFin E m b' n idx hidx = fun _ => false := by
    funext w; exact hslot0 (finCongr (E.gen_wires b' n) w)
  simp only [svsiSlotGates, QGateCode.eval_append]
  rw [QGateCode.eval_not_ket hctrl_lt X]
  change QGateCode.eval N _ (QGateCode.eval N [QGateCode.not ctrl]
    (QGateCode.eval N _ (ket X'))) = _
  rw [QGateCode.eval_controlList_ket hctrl_lt hanc_lt hctrl_ne_anc (hmap_wf false)
    (hmap_neCtrl false) (hmap_neAnc false) X' hX'_anc]
  have hX'_ctrl : X' ⟨ctrl, hctrl_lt⟩ = !b := Function.update_self _ _ _
  rw [hX'_ctrl]
  cases hb : b
  · simp only [Bool.not_false, ↓reduceIte]
    rw [QGateCode.eval_mapWires_ket (slotEmbFin E m false n idx hidx) (slotWireMap n s a nm idx)
      (fun _ => rfl) ((E.gen false).wellFormed n), hX'_slot false, ← UniformQPTCircuit.evalState_eq]
    have hnot_sum :
        QGateCode.eval N [QGateCode.not ctrl]
          (∑ z : Fin ((E.gen false).wires n) → Bool,
            ((E.gen false).evalState n).ofLp z •
              ket (glue (slotEmbFin E m false n idx hidx) z X')) =
        ∑ z : Fin ((E.gen false).wires n) → Bool,
          ((E.gen false).evalState n).ofLp z •
            ket (glue (slotEmbFin E m false n idx hidx) z X) := by
      rw [QGateCode.eval_eq_unitaryEquiv, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv, QGateCode.eval_not_ket hctrl_lt,
        hglue_ctrl, hX'_ctrl, hb, Bool.not_false, Bool.not_true]
      congr 2; funext r
      by_cases hr : r = ⟨ctrl, hctrl_lt⟩
      · subst hr; rw [Function.update_self, hglue_ctrl]; exact hb.symm
      · rw [Function.update_of_ne hr]
        by_cases hm : ∃ w, slotEmbFin E m false n idx hidx w = r
        · obtain ⟨w, rfl⟩ := hm; rw [glue_apply_emb, glue_apply_emb]
        · push Not at hm
          rw [glue_of_not _ _ _ hm, glue_of_not _ _ _ hm]
          dsimp only [X']; rw [Function.update_of_ne hr]
    rw [hnot_sum, QGateCode.eval_eq_unitaryEquiv, map_sum]
    have hid_sum :
        (∑ z : Fin ((E.gen false).wires n) → Bool,
          unitaryEquiv (QGateCode.unitary N (QGateCode.controlList ctrl anc
            (((E.gen true).gates n).map (QGateCode.mapWires (slotWireMap n s a nm idx)))))
            (((E.gen false).evalState n).ofLp z •
              ket (glue (slotEmbFin E m false n idx hidx) z X))) =
        ∑ z : Fin ((E.gen false).wires n) → Bool,
          ((E.gen false).evalState n).ofLp z •
            ket (glue (slotEmbFin E m false n idx hidx) z X) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hX_ctrl : X ⟨ctrl, hctrl_lt⟩ = false := hb
      rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv,
        QGateCode.eval_controlList_ket hctrl_lt hanc_lt hctrl_ne_anc (hmap_wf true)
          (hmap_neCtrl true) (hmap_neAnc true) _ (by rw [hglue_anc]; exact hanc0),
        hglue_ctrl, hX_ctrl]
      simp
    rw [hid_sum]
    let eQ : (Fin ((E.gen false).wires n) → Bool) ≃ (Fin (s + a) → Bool) :=
      Equiv.arrowCongr (finCongr (E.gen_wires false n)) (Equiv.refl Bool)
    rw [← eQ.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    · have hX_ctrl : X ⟨n * m n * E.stateWires n + i, by omega⟩ = false := hb
      rw [hX_ctrl, EFIPair.pureVec_apply]; rfl
    · congr 1; funext r
      by_cases hm : ∃ w : Fin (s + a), slotEmb n s a nm idx hidx w = r
      · obtain ⟨w, rfl⟩ := hm
        have hw : slotEmbFin E m false n idx hidx ((finCongr (E.gen_wires false n)).symm w) =
            slotEmb n s a nm idx hidx w := by simp [slotEmbFin, s, a, nm]
        rw [← hw, glue_apply_emb, hw, glue_apply_emb]; simp [eQ]
      · push Not at hm
        have hm' : ∀ w, slotEmbFin E m false n idx hidx w ≠ r := fun w h =>
          hm (finCongr (E.gen_wires false n) w) h
        rw [glue_of_not _ _ _ hm', glue_of_not _ _ _ hm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [QGateCode.eval_not_ket hctrl_lt X', hX'_back,
      QGateCode.eval_controlList_ket hctrl_lt hanc_lt hctrl_ne_anc (hmap_wf true)
        (hmap_neCtrl true) (hmap_neAnc true) X hanc0]
    have hX_ctrl : X ⟨ctrl, hctrl_lt⟩ = true := hb
    rw [hX_ctrl]
    simp only [↓reduceIte]
    rw [QGateCode.eval_mapWires_ket (slotEmbFin E m true n idx hidx) (slotWireMap n s a nm idx)
      (fun _ => rfl) ((E.gen true).wellFormed n), hX_slot true, ← UniformQPTCircuit.evalState_eq]
    let eQ : (Fin ((E.gen true).wires n) → Bool) ≃ (Fin (s + a) → Bool) :=
      Equiv.arrowCongr (finCongr (E.gen_wires true n)) (Equiv.refl Bool)
    rw [← eQ.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    · rw [EFIPair.pureVec_apply]; rfl
    · congr 1; funext r
      by_cases hm : ∃ w : Fin (s + a), slotEmb n s a nm idx hidx w = r
      · obtain ⟨w, rfl⟩ := hm
        have hw : slotEmbFin E m true n idx hidx ((finCongr (E.gen_wires true n)).symm w) =
            slotEmb n s a nm idx hidx w := by simp [slotEmbFin, s, a, nm]
        rw [← hw, glue_apply_emb, hw, glue_apply_emb]; simp [eQ]
      · push Not at hm
        have hm' : ∀ w, slotEmbFin E m true n idx hidx w ≠ r := fun w h =>
          hm (finCongr (E.gen_wires true n) w) h
        rw [glue_of_not _ _ _ hm', glue_of_not _ _ _ hm]

/-- Exact mixed output state of `svsiCore E m hm`: a product of `n` blocks of `m n` copies of
`E.state (k i) n`. -/
theorem svsiCore_state_eq (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) (n : ℕ) (k : Fin n → Bool) :
    (svsiCore E m hm).state n k =
      Matrix.reindex (svsiBitsEquiv n (m n) (E.stateWires n)).symm
        (svsiBitsEquiv n (m n) (E.stateWires n)).symm
        (piProdMatrix n fun i => tensorPowerMatrix (m n) (E.state (k i) n)) := by
  let s := E.stateWires n
  let a := E.ancWires n
  let nm := n * m n
  let N := nm * s + (n + (nm * a + 1))
  let X0 : Fin N → Bool := (svsiCore E m hm).stateGenInput n k
  have hX0_eq : X0 = (splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm
      (fun _ => false, (splitBitsEquiv n (nm * a + 1)).symm (k, fun _ => false)) :=
    (svsiCore E m hm).stateGenInput_eq n k
  have hX0_key (i : Fin n) : X0 ⟨nm * s + i.1, by omega⟩ = k i := by
    rw [hX0_eq,
      show (⟨nm * s + i.1, by omega⟩ : Fin N) = Fin.natAdd (nm * s) ⟨i.1, by omega⟩ from
        Fin.ext (by simp), splitBitsEquiv_symm_natAdd,
      show (⟨i.1, by omega⟩ : Fin (n + (nm * a + 1))) = Fin.castAdd (nm * a + 1) i from
        Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
  have hX0_anc : X0 ⟨nm * s + n + nm * a, by omega⟩ = false := by
    rw [hX0_eq,
      show (⟨nm * s + n + nm * a, by omega⟩ : Fin N) =
        Fin.natAdd (nm * s) ⟨n + nm * a, by omega⟩ from Fin.ext (by dsimp; omega),
      splitBitsEquiv_symm_natAdd,
      show (⟨n + nm * a, by omega⟩ : Fin (n + (nm * a + 1))) =
        Fin.natAdd n ⟨nm * a, by omega⟩ from Fin.ext (by simp), splitBitsEquiv_symm_natAdd]
  have hX0_slot (idx : ℕ) (hidx : idx < nm) (w : Fin (s + a)) :
      X0 (slotEmb n s a nm idx hidx w) = false := by
    rw [hX0_eq]
    change ((splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm _)
      ⟨slotWireMap n s a nm idx w.1, slotWireMap_lt hidx w.2⟩ = false
    by_cases hw : w.1 < s
    · have hsw : slotWireMap n s a nm idx w.1 = idx * s + w.1 := ite_eq_left hw
      have hlt : idx * s + w.1 < nm * s := by
        have : (idx + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hidx); nlinarith
      rw [show (⟨slotWireMap n s a nm idx w.1, slotWireMap_lt hidx w.2⟩ : Fin N) =
          Fin.castAdd (n + (nm * a + 1)) ⟨idx * s + w.1, hlt⟩ from Fin.ext (by simp [hsw]),
        splitBitsEquiv_symm_castAdd]
    · have hsw : slotWireMap n s a nm idx w.1 = nm * s + n + idx * a + (w.1 - s) := ite_eq_right hw
      have hlt : idx * a + (w.1 - s) < nm * a := by
        have : (idx + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hidx)
        have hws : w.1 - s < a := by have := w.2; omega
        nlinarith
      rw [show (⟨slotWireMap n s a nm idx w.1, slotWireMap_lt hidx w.2⟩ : Fin N) =
          Fin.natAdd (nm * s) ⟨n + (idx * a + (w.1 - s)), by omega⟩ from
          Fin.ext (by dsimp; omega),
        splitBitsEquiv_symm_natAdd,
        show (⟨n + (idx * a + (w.1 - s)), by omega⟩ : Fin (n + (nm * a + 1))) =
          Fin.natAdd n ⟨idx * a + (w.1 - s), by omega⟩ from Fin.ext (by simp),
        splitBitsEquiv_symm_natAdd]
  let mkState (p : ℕ) (hp : p ≤ nm) (f : Fin p → Fin (s + a) → Bool) : Fin N → Bool :=
    fun r =>
      if hr : r.1 < nm * s then
        if hdiv : r.1 / s < p then
          f ⟨r.1 / s, hdiv⟩ ⟨r.1 % s, by
            have hs : 0 < s := by
              by_contra h0; push Not at h0; have : s = 0 := by omega
              rw [this, mul_zero] at hr; omega
            have := Nat.mod_lt r.1 hs; omega⟩
        else X0 r
      else if hra : nm * s + n ≤ r.1 ∧ r.1 < nm * s + n + nm * a then
        if hdiv : (r.1 - (nm * s + n)) / a < p then
          f ⟨(r.1 - (nm * s + n)) / a, hdiv⟩
            ⟨s + (r.1 - (nm * s + n)) % a, by
              have ha : 0 < a := by
                by_contra h0; push Not at h0; have : a = 0 := by omega
                rw [this, mul_zero] at hra; omega
              have := Nat.mod_lt (r.1 - (nm * s + n)) ha; omega⟩
        else X0 r
      else X0 r
  have hflat : svsiStateGates E m n =
      (List.range nm).flatMap fun idx =>
        svsiSlotGates E m n (idx / m n) (idx % m n) := by
    by_cases hm0 : m n = 0
    · simp [svsiStateGates, nm, hm0]
    · have hmpos : 0 < m n := Nat.pos_of_ne_zero hm0
      have haux : ∀ q,
          (List.range q).flatMap (fun i =>
            (List.range (m n)).flatMap fun j => svsiSlotGates E m n i j) =
          (List.range (q * m n)).flatMap fun idx =>
            svsiSlotGates E m n (idx / m n) (idx % m n) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
            List.range_add, List.flatMap_append]
          congr 1
          rw [List.flatMap_map]
          refine List.flatMap_congr fun j hj => ?_
          have hj' := List.mem_range.mp hj
          have hd : (q * m n + j) / m n = q := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt hj', zero_add]
          have hmd : (q * m n + j) % m n = j := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
          rw [hd, hmd]
      exact haux n
  have hprefix (p : ℕ) (hp : p ≤ nm) :
      QGateCode.eval N ((List.range p).flatMap fun idx =>
          svsiSlotGates E m n (idx / m n) (idx % m n)) (ket X0) =
        ∑ f : Fin p → Fin (s + a) → Bool,
          (∏ q : Fin p, (E.pureVec (k ⟨q.1 / m n, by
            have hmpos : 0 < m n := by
              by_contra h0; push Not at h0; have hm0 : m n = 0 := by omega
              dsimp only [nm] at hp; rw [hm0, mul_zero] at hp; have := q.2; omega
            exact (Nat.div_lt_iff_lt_mul hmpos).mpr (q.2.trans_le hp)⟩) n).ofLp (f q)) •
          ket (mkState p hp f) := by
    induction p with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, QGateCode.eval_nil, Fintype.sum_unique,
        Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      congr 1; funext r
      dsimp only [mkState]
      split_ifs with h1 h2 h3 h4
      · exact absurd h2 (Nat.not_lt_zero _)
      · rfl
      · exact absurd h4 (Nat.not_lt_zero _)
      · rfl
      · rfl
    | succ p ih =>
      have hp' : p ≤ nm := by omega
      have hp_lt : p < nm := by omega
      have hmpos : 0 < m n := by
        by_contra h0; push Not at h0; have hm0 : m n = 0 := by omega
        dsimp only [nm] at hp_lt; rw [hm0, mul_zero] at hp_lt; omega
      have hi : p / m n < n := (Nat.div_lt_iff_lt_mul hmpos).mpr hp_lt
      have hj : p % m n < m n := Nat.mod_lt p hmpos
      have hp_eq : p / m n * m n + p % m n = p := Nat.div_add_mod' p (m n)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, QGateCode.eval_append,
        ih hp', QGateCode.eval_eq_unitaryEquiv, map_sum]
      have hstep (f : Fin p → Fin (s + a) → Bool) :
          unitaryEquiv (QGateCode.unitary N (svsiSlotGates E m n (p / m n) (p % m n)))
            (ket (mkState p hp' f)) =
          ∑ z : Fin (s + a) → Bool,
            (E.pureVec (k ⟨p / m n, hi⟩) n).ofLp z •
              ket (mkState (p + 1) hp (Fin.snoc f z)) := by
        rw [← QGateCode.eval_eq_unitaryEquiv]
        have hmk_anc : mkState p hp' f ⟨nm * s + n + nm * a, by omega⟩ = false := by
          dsimp only [mkState]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          exact hX0_anc
        have hmk_slot (w : Fin (s + a)) :
            mkState p hp' f (slotEmb n s a nm (p / m n * m n + p % m n)
              (by rw [hp_eq]; exact hp_lt) w) = false := by
          have hsub : slotEmb n s a nm (p / m n * m n + p % m n) (by rw [hp_eq]; exact hp_lt) w =
              slotEmb n s a nm p hp_lt w := Fin.ext (by simp [slotEmb_val, hp_eq])
          rw [hsub]
          have h1 := hX0_slot p hp_lt w
          dsimp only [mkState]
          by_cases hw : w.1 < s
          · have hsw : (slotEmb n s a nm p hp_lt w).1 = p * s + w.1 := by
              rw [slotEmb_val, slotWireMap, ite_eq_left hw]
            have hlt : p * s + w.1 < nm * s := by
              have : (p + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hp_lt)
              nlinarith
            have hspos : 0 < s := by omega
            have hd : (p * s + w.1) / s = p := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt hw, zero_add]
            rw [dite_eq_left (by omega), dite_eq_right (by rw [hsw, hd]; omega)]
            exact h1
          · have hsw : (slotEmb n s a nm p hp_lt w).1 = nm * s + n + p * a + (w.1 - s) := by
              rw [slotEmb_val, slotWireMap, ite_eq_right hw]
            have hlt : p * a + (w.1 - s) < nm * a := by
              have : (p + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hp_lt)
              have hws : w.1 - s < a := by have := w.2; omega
              nlinarith
            have hapos : 0 < a := by have := w.2; omega
            have hd : (nm * s + n + p * a + (w.1 - s) - (nm * s + n)) / a = p := by
              rw [show nm * s + n + p * a + (w.1 - s) - (nm * s + n) = (w.1 - s) + p * a by omega,
                Nat.add_mul_div_right _ _ hapos, Nat.div_eq_of_lt (by have := w.2; omega), zero_add]
            rw [dite_eq_right (by omega), dite_eq_left (by omega),
              dite_eq_right (by rw [hsw, hd]; omega)]
            exact h1
        have hmk_ctrl : mkState p hp' f ⟨nm * s + p / m n, by omega⟩ = k ⟨p / m n, hi⟩ := by
          dsimp only [mkState]
          rw [dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
            dite_eq_right (fun ⟨h1, _⟩ => absurd (Nat.le_of_add_le_add_left h1) (not_le.mpr hi))]
          exact hX0_key ⟨p / m n, hi⟩
        have hev := eval_svsiSlotGates_ket E m n (p / m n) (p % m n) hi hj (mkState p hp' f)
          hmk_slot hmk_anc
        rw [hev, hmk_ctrl]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 2; funext r
        by_cases hrS : r.1 < nm * s
        · have hspos : 0 < s := by
            by_contra h0; push Not at h0; have : s = 0 := by omega
            rw [this, mul_zero] at hrS; omega
          by_cases hdiv : r.1 / s = p
          · have hmem : slotEmb n s a nm (p / m n * m n + p % m n) (by omega)
                ⟨r.1 % s, by have := Nat.mod_lt r.1 hspos; omega⟩ = r := by
              apply Fin.ext
              rw [slotEmb_val, slotWireMap, ite_eq_left (Nat.mod_lt r.1 hspos), hp_eq, ← hdiv,
                Nat.div_add_mod' r.1 s]
            rw [← hmem, glue_apply_emb, hmem]
            dsimp only [mkState]
            rw [dite_eq_left hrS, dite_eq_left (by omega)]
            have hlast : (⟨r.1 / s, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext hdiv
            rw [hlast, Fin.snoc_last]
          · have hnot : ∀ w, slotEmb n s a nm (p / m n * m n + p % m n) (by omega) w ≠ r := by
              intro w heq
              have hv : slotWireMap n s a nm (p / m n * m n + p % m n) w.1 = r.1 :=
                (slotEmb_val (by omega) w).symm.trans (congrArg Fin.val heq)
              rw [hp_eq] at hv; dsimp only [slotWireMap] at hv
              by_cases hw : w.1 < s
              · simp only [hw, ↓reduceIte] at hv
                have : r.1 / s = p := by
                  rw [← hv, Nat.add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt hw,
                    zero_add]
                exact hdiv this
              · simp only [hw, ↓reduceIte] at hv; omega
            rw [glue_of_not _ _ _ hnot]
            dsimp only [mkState]; rw [dite_eq_left hrS, dite_eq_left hrS]
            by_cases hlt : r.1 / s < p
            · rw [dite_eq_left hlt, dite_eq_left (by omega)]
              have hcs : (⟨r.1 / s, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨r.1 / s, hlt⟩ := rfl
              rw [hcs, Fin.snoc_castSucc]
            · rw [dite_eq_right hlt, dite_eq_right (by omega)]
        · by_cases hrA : nm * s + n ≤ r.1 ∧ r.1 < nm * s + n + nm * a
          · have hapos : 0 < a := by
              by_contra h0; push Not at h0; have : a = 0 := by omega
              rw [this, mul_zero] at hrA; omega
            by_cases hdiv : (r.1 - (nm * s + n)) / a = p
            · have hmem : slotEmb n s a nm (p / m n * m n + p % m n) (by omega)
                  ⟨s + (r.1 - (nm * s + n)) % a, by
                    have := Nat.mod_lt (r.1 - (nm * s + n)) hapos; omega⟩ = r := by
                apply Fin.ext
                rw [slotEmb_val, slotWireMap, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
                  hp_eq, Nat.add_sub_cancel_left, ← hdiv]
                have hdm := Nat.div_add_mod' (r.1 - (nm * s + n)) a
                omega
              rw [← hmem, glue_apply_emb, hmem]
              dsimp only [mkState]
              rw [dite_eq_right hrS, dite_eq_left hrA, dite_eq_left (by omega)]
              have hlast : (⟨(r.1 - (nm * s + n)) / a, by omega⟩ : Fin (p + 1)) = Fin.last p :=
                Fin.ext hdiv
              rw [hlast, Fin.snoc_last]
            · have hnot : ∀ w, slotEmb n s a nm (p / m n * m n + p % m n) (by omega) w ≠ r := by
                intro w heq
                have hv : slotWireMap n s a nm (p / m n * m n + p % m n) w.1 = r.1 :=
                  (slotEmb_val (by omega) w).symm.trans (congrArg Fin.val heq)
                rw [hp_eq] at hv; dsimp only [slotWireMap] at hv
                by_cases hw : w.1 < s
                · simp only [hw, ↓reduceIte] at hv
                  have : (p + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hp_lt)
                  nlinarith
                · simp only [hw, ↓reduceIte] at hv
                  have : (r.1 - (nm * s + n)) / a = p := by
                    rw [show r.1 - (nm * s + n) = (w.1 - s) + p * a by omega,
                      Nat.add_mul_div_right _ _ hapos, Nat.div_eq_of_lt (by have := w.2; omega),
                      zero_add]
                  exact hdiv this
              rw [glue_of_not _ _ _ hnot]
              dsimp only [mkState]
              rw [dite_eq_right hrS, dite_eq_right hrS, dite_eq_left hrA, dite_eq_left hrA]
              by_cases hlt : (r.1 - (nm * s + n)) / a < p
              · rw [dite_eq_left hlt, dite_eq_left (by omega)]
                have hcs : (⟨(r.1 - (nm * s + n)) / a, by omega⟩ : Fin (p + 1)) =
                    Fin.castSucc ⟨(r.1 - (nm * s + n)) / a, hlt⟩ := rfl
                rw [hcs, Fin.snoc_castSucc]
              · rw [dite_eq_right hlt, dite_eq_right (by omega)]
          · have hnot : ∀ w, slotEmb n s a nm (p / m n * m n + p % m n) (by omega) w ≠ r := by
              intro w heq
              have hv : slotWireMap n s a nm (p / m n * m n + p % m n) w.1 = r.1 :=
                (slotEmb_val (by omega) w).symm.trans (congrArg Fin.val heq)
              rw [hp_eq] at hv; dsimp only [slotWireMap] at hv
              by_cases hw : w.1 < s
              · simp only [hw, ↓reduceIte] at hv
                have : (p + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hp_lt)
                nlinarith
              · simp only [hw, ↓reduceIte] at hv
                have : (p + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hp_lt)
                have hws : w.1 - s < a := by have := w.2; omega
                exact hrA ⟨by omega, by nlinarith⟩
            rw [glue_of_not _ _ _ hnot]
            dsimp only [mkState]
            rw [dite_eq_right hrS, dite_eq_right hrS, dite_eq_right hrA, dite_eq_right hrA]
      simp_rw [map_smul, hstep, Finset.smul_sum, smul_smul]
      rw [← (Fin.snocEquiv fun _ => Fin (s + a) → Bool).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun z _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
  have hpure : (svsiCore E m hm).stateGenPure n k =
      ∑ f : Fin nm → Fin (s + a) → Bool,
        (∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp (f q)) •
          ket (mkState nm le_rfl f) := by
    have hfull := hprefix nm le_rfl
    have heq0 : (svsiCore E m hm).stateGenPure n k =
        QGateCode.eval N (svsiStateGates E m n) (ket X0) := by
      ext r; rw [StateGeneratorCore.stateGenPure_apply]; rfl
    rw [heq0, hflat, hfull]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun q _ => ?_
    have hm0 : m n ≠ 0 := fun h => by
      have hq : q.1 < n * m n := q.2
      rw [h, mul_zero] at hq; omega
    simp [mulFinEquiv, hm0]
  -- Trace out suffix `(n + (nm * a + 1))` qubits to recover the product density matrix
  ext x y
  rw [StateGeneratorCore.state_eq, partialTraceSuffix_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, piProdMatrix_apply]
  have hamp (xBits : Fin (nm * s) → Bool) (rBits : Fin (n + (nm * a + 1)) → Bool) :
      ((svsiCore E m hm).stateGenPure n k).ofLp ((splitBitsEquiv (nm * s) _).symm (xBits, rBits)) =
        if (splitBitsEquiv n (nm * a + 1) rBits).1 = k ∧
            (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) rBits).2).2 0 = false then
          ∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
            ((splitBitsEquiv s a).symm
              (tensorBitsEquiv s nm xBits q,
                tensorBitsEquiv a nm
                  (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) rBits).2).1 q))
        else 0 := by
    let full := (splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm (xBits, rBits)
    let kPart := (splitBitsEquiv n (nm * a + 1) rBits).1
    let rest := (splitBitsEquiv n (nm * a + 1) rBits).2
    let aPart := (splitBitsEquiv (nm * a) 1 rest).1
    let cBit := (splitBitsEquiv (nm * a) 1 rest).2 0
    let fStar : Fin nm → Fin (s + a) → Bool := fun q =>
      (splitBitsEquiv s a).symm (tensorBitsEquiv s nm xBits q, tensorBitsEquiv a nm aPart q)
    rw [hpure, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hfull_mk (f : Fin nm → Fin (s + a) → Bool) :
        full = mkState nm le_rfl f ↔ (kPart = k ∧ cBit = false) ∧ f = fStar := by
      constructor
      · intro h
        have hk_eq : kPart = k := by
          funext i
          have hr := congrFun h ⟨nm * s + i.1, by omega⟩
          have hL : full ⟨nm * s + i.1, by omega⟩ = kPart i := by
            dsimp only [full, kPart]
            rw [show (⟨nm * s + i.1, by omega⟩ : Fin N) = Fin.natAdd (nm * s) ⟨i.1, by omega⟩ from
                Fin.ext (by simp), splitBitsEquiv_symm_natAdd, splitBitsEquiv_fst]
            rfl
          have hR : mkState nm le_rfl f ⟨nm * s + i.1, by omega⟩ = k i := by
            dsimp only [mkState]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            exact hX0_key i
          rw [hL, hR] at hr; exact hr
        have hc_eq : cBit = false := by
          have hr := congrFun h ⟨nm * s + n + nm * a, by omega⟩
          have hL : full ⟨nm * s + n + nm * a, by omega⟩ = cBit := by
            dsimp only [full, cBit, rest]
            rw [show (⟨nm * s + n + nm * a, by omega⟩ : Fin N) =
                Fin.natAdd (nm * s) ⟨n + nm * a, by omega⟩ from Fin.ext (by dsimp; omega),
              splitBitsEquiv_symm_natAdd, splitBitsEquiv_snd, splitBitsEquiv_snd]
            congr 1
          have hR : mkState nm le_rfl f ⟨nm * s + n + nm * a, by omega⟩ = false := by
            dsimp only [mkState]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            exact hX0_anc
          rw [hL, hR] at hr; exact hr
        refine ⟨⟨hk_eq, hc_eq⟩, funext fun q => funext fun w => ?_⟩
        by_cases hw : w.1 < s
        · have hlt : q.1 * s + w.1 < nm * s := by
            have : (q.1 + 1) * s ≤ nm * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt q.2)
            nlinarith
          have hspos : 0 < s := by omega
          have hr := congrFun h ⟨q.1 * s + w.1, by omega⟩
          have hL : full ⟨q.1 * s + w.1, by omega⟩ = fStar q w := by
            dsimp only [full, fStar]
            have hw' : w = Fin.castAdd a ⟨w.1, hw⟩ := Fin.ext (by simp)
            conv_rhs => rw [hw']
            rw [show (⟨q.1 * s + w.1, by omega⟩ : Fin N) =
                Fin.castAdd (n + (nm * a + 1)) ⟨q.1 * s + w.1, hlt⟩ from Fin.ext (by simp),
              splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, tensorBitsEquiv_apply]
          have hR : mkState nm le_rfl f ⟨q.1 * s + w.1, by omega⟩ = f q w := by
            dsimp only [mkState]
            have hd : (q.1 * s + w.1) / s = q.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt hw, zero_add]
            have hmd : (q.1 * s + w.1) % s = w.1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
            rw [dite_eq_left hlt, dite_eq_left (by rw [hd]; exact q.2)]
            congr 1 <;> exact Fin.ext (by assumption)
          rw [hL, hR] at hr; exact hr.symm
        · have hlt : q.1 * a + (w.1 - s) < nm * a := by
            have : (q.1 + 1) * a ≤ nm * a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt q.2)
            have hws : w.1 - s < a := by have := w.2; omega
            nlinarith
          have hapos : 0 < a := by have := w.2; omega
          have hr := congrFun h ⟨nm * s + n + q.1 * a + (w.1 - s), by omega⟩
          have hL : full ⟨nm * s + n + q.1 * a + (w.1 - s), by omega⟩ = fStar q w := by
            dsimp only [full, fStar, aPart, rest]
            have hw' : w = Fin.natAdd s ⟨w.1 - s, by have := w.2; omega⟩ :=
              Fin.ext (by dsimp; omega)
            conv_rhs => rw [hw']
            rw [show (⟨nm * s + n + q.1 * a + (w.1 - s), by omega⟩ : Fin N) =
                Fin.natAdd (nm * s) ⟨n + (q.1 * a + (w.1 - s)), by omega⟩ from
                  Fin.ext (by dsimp; omega),
              splitBitsEquiv_symm_natAdd, splitBitsEquiv_symm_natAdd, tensorBitsEquiv_apply,
              splitBitsEquiv_fst, splitBitsEquiv_snd]
            congr 1
          have hR : mkState nm le_rfl f ⟨nm * s + n + q.1 * a + (w.1 - s), by omega⟩ = f q w := by
            dsimp only [mkState]
            have hd : (nm * s + n + q.1 * a + (w.1 - s) - (nm * s + n)) / a = q.1 := by
              rw [show nm * s + n + q.1 * a + (w.1 - s) - (nm * s + n) = (w.1 - s) + q.1 * a by
                omega, Nat.add_mul_div_right _ _ hapos,
                Nat.div_eq_of_lt (by have := w.2; omega), zero_add]
            have hmd : (nm * s + n + q.1 * a + (w.1 - s) - (nm * s + n)) % a = w.1 - s := by
              rw [show nm * s + n + q.1 * a + (w.1 - s) - (nm * s + n) = (w.1 - s) + q.1 * a by
                omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := w.2; omega)]
            rw [dite_eq_right (by omega), dite_eq_left (by omega),
              dite_eq_left (by rw [hd]; exact q.2)]
            congr 1
            · exact Fin.ext hd
            · exact Fin.ext (by dsimp; omega)
          rw [hL, hR] at hr; exact hr.symm
      · rintro ⟨⟨hk_eq, hc_eq⟩, rfl⟩
        funext r
        by_cases hrS : r.1 < nm * s
        · have hspos : 0 < s := by
            by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
            have h0' : r.1 < nm * 0 := hs0 ▸ hrS; omega
          have hdiv : r.1 / s < nm := (Nat.div_lt_iff_lt_mul hspos).mpr hrS
          dsimp only [full, mkState]
          have hr' : r = Fin.castAdd (n + (nm * a + 1)) ⟨r.1, hrS⟩ := Fin.ext (by simp)
          conv_lhs => rw [hr']
          rw [dite_eq_left hrS, dite_eq_left hdiv, splitBitsEquiv_symm_castAdd]
          dsimp only [fStar]
          rw [show (⟨r.1 % s, by have := Nat.mod_lt r.1 hspos; omega⟩ : Fin (s + a)) =
              Fin.castAdd a ⟨r.1 % s, Nat.mod_lt r.1 hspos⟩ from Fin.ext (by simp),
            splitBitsEquiv_symm_castAdd, tensorBitsEquiv_apply]
          congr 1; exact Fin.ext (Nat.div_add_mod' r.1 s).symm
        · by_cases hrA : nm * s + n ≤ r.1 ∧ r.1 < nm * s + n + nm * a
          · have hapos : 0 < a := by
              by_contra h0; push Not at h0; have ha0 : a = 0 := by omega
              have h0' : nm * s + n ≤ r.1 ∧ r.1 < nm * s + n + nm * 0 := ha0 ▸ hrA; omega
            have hdiv : (r.1 - (nm * s + n)) / a < nm :=
              (Nat.div_lt_iff_lt_mul hapos).mpr (by omega)
            dsimp only [full, mkState]
            have hr' : r = Fin.natAdd (nm * s) ⟨r.1 - nm * s, by omega⟩ := Fin.ext (by dsimp; omega)
            conv_lhs => rw [hr']
            rw [dite_eq_right hrS, dite_eq_left hrA, dite_eq_left hdiv, splitBitsEquiv_symm_natAdd]
            dsimp only [fStar, aPart, rest]
            rw [show (⟨s + (r.1 - (nm * s + n)) % a, by
                have := Nat.mod_lt (r.1 - (nm * s + n)) hapos; omega⟩ : Fin (s + a)) =
                Fin.natAdd s ⟨(r.1 - (nm * s + n)) % a, Nat.mod_lt _ hapos⟩ from Fin.ext (by simp),
              splitBitsEquiv_symm_natAdd, tensorBitsEquiv_apply, splitBitsEquiv_fst,
              splitBitsEquiv_snd]
            congr 1; exact Fin.ext (by
              have hdm := Nat.div_add_mod' (r.1 - (nm * s + n)) a
              dsimp; omega)
          · dsimp only [full, mkState]
            rw [dite_eq_right hrS, dite_eq_right hrA]
            by_cases hrK : r.1 < nm * s + n
            · have hki := congrFun hk_eq ⟨r.1 - nm * s, by omega⟩
              have hL : (splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm (xBits, rBits) r =
                  kPart ⟨r.1 - nm * s, by omega⟩ := by
                have hr' : r = Fin.natAdd (nm * s) ⟨r.1 - nm * s, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hr']
                dsimp only [kPart]
                rw [splitBitsEquiv_symm_natAdd, splitBitsEquiv_fst]
                rfl
              have hR : X0 r = k ⟨r.1 - nm * s, by omega⟩ := by
                have := hX0_key ⟨r.1 - nm * s, by omega⟩
                convert this using 2; exact Fin.ext (by dsimp; omega)
              rw [hL, hR, hki]
            · have hge : nm * s + n + nm * a ≤ r.1 := by
                by_contra hlt; exact hrA ⟨by omega, by omega⟩
              have hr2 : r.1 < nm * s + (n + (nm * a + 1)) := r.2
              have hltN : nm * s + n + nm * a < N := by dsimp only [N]; omega
              have hrC : r = ⟨nm * s + n + nm * a, hltN⟩ := Fin.ext (by dsimp only; omega)
              rw [hrC, hX0_anc]
              have hL : (splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm (xBits, rBits)
                  ⟨nm * s + n + nm * a, hltN⟩ = cBit := by
                dsimp only [cBit, rest]
                rw [show (⟨nm * s + n + nm * a, hltN⟩ : Fin N) =
                    Fin.natAdd (nm * s) ⟨n + nm * a, by omega⟩ from Fin.ext (by simp; omega),
                  splitBitsEquiv_symm_natAdd, splitBitsEquiv_snd, splitBitsEquiv_snd]
                congr 1
              rw [hL, hc_eq]
    by_cases hcond : kPart = k ∧ cBit = false
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      rw [Finset.sum_eq_single fStar
        (fun f _ hf => ite_eq_right_iff.mpr fun heq => (hf ((hfull_mk f).mp heq).2).elim)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [ite_eq_left_iff.mpr fun h => (h ((hfull_mk fStar).mpr ⟨hcond, rfl⟩)).elim]
    · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [ite_eq_right_iff.mpr fun heq => (hcond ((hfull_mk f).mp heq).1).elim]
  have hsum_eq :
      (∑ r : Fin (n + (nm * a + 1)) → Bool,
        pureState ((svsiCore E m hm).stateGenPure n k)
          ((splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm (x, r))
          ((splitBitsEquiv (nm * s) (n + (nm * a + 1))).symm (y, r))) =
      ∑ r : Fin (n + (nm * a + 1)) → Bool,
        (if (splitBitsEquiv n (nm * a + 1) r).1 = k ∧
            (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) r).2).2 0 = false then
          ∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
            ((splitBitsEquiv s a).symm
              (tensorBitsEquiv s nm x q,
                tensorBitsEquiv a nm
                  (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) r).2).1 q))
        else 0) *
        star (if (splitBitsEquiv n (nm * a + 1) r).1 = k ∧
            (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) r).2).2 0 = false then
          ∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
            ((splitBitsEquiv s a).symm
              (tensorBitsEquiv s nm y q,
                tensorBitsEquiv a nm
                  (splitBitsEquiv (nm * a) 1 (splitBitsEquiv n (nm * a + 1) r).2).1 q))
        else 0) :=
    Finset.sum_congr rfl fun r _ => by rw [pureState_apply, hamp x r, hamp y r]
  rw [hsum_eq]
  rw [← (splitBitsEquiv n (nm * a + 1)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single k
    (fun k' _ hk' => Finset.sum_eq_zero fun rest _ => by simp [hk'])
    (fun habs => (habs (Finset.mem_univ _)).elim)]
  rw [← (splitBitsEquiv (nm * a) 1).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  have hsum_c :
      (∑ aPart : Fin (nm * a) → Bool, ∑ cFin : Fin 1 → Bool,
        (if True ∧ cFin 0 = false then
            ∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
              ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm x q, tensorBitsEquiv a nm aPart q))
          else 0) *
        star (if True ∧ cFin 0 = false then
            ∏ q : Fin nm, (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
              ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm y q, tensorBitsEquiv a nm aPart q))
          else 0)) =
      ∑ aPart : Fin (nm * a) → Bool,
        ∏ q : Fin nm,
          (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
            ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm x q, tensorBitsEquiv a nm aPart q)) *
          star ((E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
            ((splitBitsEquiv s a).symm
              (tensorBitsEquiv s nm y q, tensorBitsEquiv a nm aPart q))) := by
    refine Finset.sum_congr rfl fun aPart _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin 1 => false)
      (fun cFin _ hcFin => by
        have hne : cFin 0 ≠ false := fun h0 => hcFin (funext fun i => by fin_cases i; exact h0)
        simp [hne])
      (fun habs => (habs (Finset.mem_univ _)).elim)]
    simp [Finset.prod_mul_distrib]
  rw [hsum_c, ← (tensorBitsEquiv a nm).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun (q : Fin nm) (u : Fin a → Bool) =>
    (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
      ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm x q, u)) *
    star ((E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
      ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm y q, u))))]
  have hfac (q : Fin nm) :
      (∑ u : Fin a → Bool,
        (E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
          ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm x q, u)) *
        star ((E.pureVec (k (mulFinEquiv n (m n) q).1) n).ofLp
          ((splitBitsEquiv s a).symm (tensorBitsEquiv s nm y q, u)))) =
      (E.state (k (mulFinEquiv n (m n) q).1) n)
        (tensorBitsEquiv s nm x q) (tensorBitsEquiv s nm y q) := by
    rw [EFIPair.state_eq, partialTraceSuffix_apply]
    simp only [pureState_apply]
    rfl
  simp_rw [hfac]
  rw [← (mulFinEquiv n (m n)).symm.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tensorPowerMatrix_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Equiv.apply_symm_apply, svsiBitsEquiv, Equiv.trans_apply, Equiv.curry_apply,
    Function.curry_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  rfl

theorem tensorState_svsiCore_eq_flatProdState (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) (t : ℕ → ℕ) (n : ℕ) (k : Fin n → Bool) :
    (svsiCore E m hm).tensorState t n k =
      flatProdState E t m n (fun u => k (slotKeyIdx (t n) n (m n) u)) := by
  rw [StateGeneratorCore.tensorState_eq, svsiCore_state_eq]
  ext x y
  simp only [flatProdState_eq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    tensorPowerMatrix_apply, piProdMatrix_apply]
  let e1 : Fin (t n * (n * m n)) ≃ Fin (t n) × (Fin n × Fin (m n)) :=
    (mulFinEquiv (t n) (n * m n)).trans (Equiv.prodCongr (Equiv.refl _) (mulFinEquiv n (m n)))
  rw [← e1.symm.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  have hkey : slotKeyIdx (t n) n (m n) (e1.symm (q, i, j)) = i := by
    simp [slotKeyIdx, e1]
  rw [hkey]
  have hbits (z : Fin (t n * (n * m n * E.stateWires n)) → Bool) :
      svsiBitsEquiv n (m n) (E.stateWires n) (tensorBitsEquiv (n * m n * E.stateWires n) (t n) z q)
        i j =
      flatSlotsEquiv (t n) n (m n) (E.stateWires n) z (e1.symm (q, i, j)) := by
    funext w
    simp only [svsiBitsEquiv, flatSlotsEquiv, e1, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Equiv.curry_apply, Function.curry_apply, Equiv.symm_trans_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Function.comp_apply,
      tensorBitsEquiv_apply]
    congr 1; apply Fin.ext
    change (q.1 * (n * m n * E.stateWires n) + ((i.1 * m n + j.1) * E.stateWires n + w.1)) =
      (q.1 * (n * m n) + (i.1 * m n + j.1)) * E.stateWires n + w.1
    ring
  rw [hbits x, hbits y]

/-! ### Statistical Invertibility of `svsiCore` -/

theorem svsiCore_statInvertible (E : EFIPair) :
    ∃ (m : ℕ → ℕ) (hm : ComputableInPolyTime m encUnary encUnary),
      ∃ (P : ∀ n, POVM (Fin n → Bool) (Fin ((svsiCore E m hm).stateWires n) → Bool))
        (ε : ℕ → ℝ≥0), Negligible ε ∧
        ∀ᶠ n in atTop,
          (∀ k : Fin n → Bool,
            1 - (ε n : ℝ) ≤ (P n).densityProb ((svsiCore E m hm).state n k) k) ∧
          (∀ k k' : Fin n → Bool, k ≠ k' →
            (P n).densityProb ((svsiCore E m hm).state n k) k' ≤ (ε n : ℝ)) := by
  obtain ⟨p, hp_poly, hp_pos, hfar⟩ := E.statisticallyFar
  obtain ⟨Cp, dp, hCp⟩ := polynomiallyBounded_iff_le.mp hp_poly
  let C1 : ℕ := Cp + 1
  let m : ℕ → ℕ := fun n => 2 * (n + 1) * (C1 * (n + 1) ^ dp) ^ 2
  have hm : ComputableInPolyTime m encUnary encUnary := by
    have hn1 : ComputableInPolyTime (fun n => n + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' computableInPolyTime_idUnary (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun n => (n + 1) ^ dp) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow dp).comp hn1
    have hq : ComputableInPolyTime (fun n => C1 * (n + 1) ^ dp) encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C1) hpow
    have hq2 : ComputableInPolyTime (fun n => (C1 * (n + 1) ^ dp) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow 2).comp hq
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn1) hq2
  let H (n : ℕ) : POVM Bool (Fin (m n) → Fin (E.stateWires n) → Bool) :=
    helstromPOVM
      ((isDensityMatrix_tensorPower (m n)
          (E.isDensityMatrix_state false n)).posSemidef.isHermitian.sub
        (isDensityMatrix_tensorPower (m n)
          (E.isDensityMatrix_state true n)).posSemidef.isHermitian)
  let P (n : ℕ) : POVM (Fin n → Bool) (Fin ((svsiCore E m hm).stateWires n) → Bool) :=
    reindexPOVM (svsiBitsEquiv n (m n) (E.stateWires n)).symm
      (tensorPowerPOVM n fun _ => H n)
  let ratio : ℝ≥0 := ⟨Real.exp (-1), (Real.exp_pos _).le⟩
  have hratio_lt : ratio < 1 := by
    change Real.exp (-1) < 1
    rw [Real.exp_lt_one_iff]; norm_num
  let ε : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0) * ratio ^ (n + 1)
  have hε_neg : Negligible ε := by
    have hgeom : Negligible (fun n => ratio ^ (n + 1)) :=
      (negligible_geometric hratio_lt).shift 1
    have hpoly : PolynomiallyBounded (fun n => n + 1) :=
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
    exact hgeom.polynomiallyBounded_mul hpoly
  refine ⟨m, hm, P, ε, hε_neg, ?_⟩
  filter_upwards [hfar] with n hn
  rw [← E.state_eq_reindex false n, ← E.state_eq_reindex true n] at hn
  let ρ (b : Bool) := tensorPowerMatrix (m n) (E.state b n)
  have hρ_dm (b : Bool) : IsDensityMatrix (ρ b) :=
    isDensityMatrix_tensorPower (m n) (E.isDensityMatrix_state b n)
  have htd_eq : (H n).densityProb (ρ false) false - (H n).densityProb (ρ true) false =
      traceDistance (ρ false) (ρ true) := by
    apply helstromPOVM_densityProb_sub_false
    rw [(hρ_dm false).trace_eq_one, (hρ_dm true).trace_eq_one]
  have hrf_bound : rootFidelity (ρ false) (ρ true) ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    rw [rootFidelity_tensorPower (m n) (E.isDensityMatrix_state false n).posSemidef
      (E.isDensityMatrix_state true n).posSemidef]
    set rf := rootFidelity (E.state false n) (E.state true n)
    have hrf_nn : 0 ≤ rf := by
      dsimp only [rf]; rw [rootFidelity]; exact Matrix.traceNorm_nonneg _
    have hfv := traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (E.isDensityMatrix_state false n) (E.isDensityMatrix_state true n)
    have hinv_le : 1 / (p n : ℝ) ≤ Real.sqrt (1 - rf ^ 2) := hn.trans hfv
    have hp_pos' : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hp_pos n
    have hsub_nn : 0 ≤ 1 - rf ^ 2 := by
      by_contra hlt; push Not at hlt
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hinv_le
      have : (0 : ℝ) < 1 / (p n : ℝ) := by positivity
      linarith
    have hrf_sq : rf ^ 2 ≤ 1 - 1 / (p n : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hinv_le 2
      rw [Real.sq_sqrt hsub_nn, _root_.one_div_pow] at h1
      linarith
    have hrf_le_exp : rf ≤ Real.exp (-(1 / (2 * (p n : ℝ) ^ 2))) := by
      have h1 : rf ^ 2 ≤ Real.exp (-(1 / (p n : ℝ) ^ 2)) := by
        have hlin := Real.add_one_le_exp (-(1 / (p n : ℝ) ^ 2))
        linarith
      have hsq : Real.exp (-(1 / (2 * (p n : ℝ) ^ 2))) ^ 2 = Real.exp (-(1 / (p n : ℝ) ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      nlinarith [Real.exp_pos (-(1 / (2 * (p n : ℝ) ^ 2)))]
    have hm_ge : 2 * ((n + 1 : ℕ) : ℝ) * (p n : ℝ) ^ 2 ≤ (m n : ℝ) := by
      have hp_le : p n ≤ C1 * (n + 1) ^ dp :=
        (hCp n).trans (Nat.mul_le_mul_right _ (Nat.le_succ Cp))
      have hp_le' : (p n : ℝ) ≤ (C1 * (n + 1) ^ dp : ℕ) := by exact_mod_cast hp_le
      have hm_cast : (m n : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) * ((C1 * (n + 1) ^ dp : ℕ) : ℝ) ^ 2 := by
        dsimp only [m]; push_cast; ring
      rw [hm_cast]
      gcongr
    calc rf ^ m n
        ≤ Real.exp (-(1 / (2 * (p n : ℝ) ^ 2))) ^ m n := pow_le_pow_left₀ hrf_nn hrf_le_exp _
      _ = Real.exp (-((m n : ℝ) / (2 * (p n : ℝ) ^ 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
          linarith
  have h1mTD : 1 - traceDistance (ρ false) (ρ true) ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    have hf := one_sub_rootFidelity_le_traceDistance (hρ_dm false) (hρ_dm true)
    linarith
  have hH_ok (b : Bool) : 1 - Real.exp (-((n + 1 : ℕ) : ℝ)) ≤ (H n).densityProb (ρ b) b := by
    have h01 (b' a : Bool) : 0 ≤ (H n).densityProb (ρ b') a ∧ (H n).densityProb (ρ b') a ≤ 1 := by
      refine ⟨(H n).densityProb_nonneg (hρ_dm b').posSemidef a, ?_⟩
      have hsum : ∑ c : Bool, (H n).densityProb (ρ b') c = 1 := by
        rw [(H n).sum_densityProb, (hρ_dm b').trace_eq_one, Complex.one_re]
      have hle := Finset.single_le_sum (f := fun c => (H n).densityProb (ρ b') c)
        (fun c _ => (H n).densityProb_nonneg (hρ_dm b').posSemidef c) (Finset.mem_univ a)
      linarith
    have hsum_b : (H n).densityProb (ρ b) false + (H n).densityProb (ρ b) true = 1 := by
      have hsum : ∑ c : Bool, (H n).densityProb (ρ b) c = 1 := by
        rw [(H n).sum_densityProb, (hρ_dm b).trace_eq_one, Complex.one_re]
      rw [Fintype.sum_bool, add_comm] at hsum; exact hsum
    cases b
    · have := (h01 true false).1; linarith
    · have := (h01 false false).2; linarith
  have hH_err (b : Bool) : (H n).densityProb (ρ b) (!b) ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    have hsum : (H n).densityProb (ρ b) false + (H n).densityProb (ρ b) true = 1 := by
      have hs : ∑ c : Bool, (H n).densityProb (ρ b) c = 1 := by
        rw [(H n).sum_densityProb, (hρ_dm b).trace_eq_one, Complex.one_re]
      rw [Fintype.sum_bool, add_comm] at hs; exact hs
    have hok := hH_ok b
    cases b <;> simp at hok ⊢ <;> linarith
  have hP_eval (k k' : Fin n → Bool) :
      (P n).densityProb ((svsiCore E m hm).state n k) k' =
        ∏ i : Fin n, (H n).densityProb (ρ (k i)) (k' i) := by
    rw [svsiCore_state_eq]
    dsimp only [P]
    rw [reindexPOVM_densityProb]
    exact piProdMatrix_densityProb_tensorPowerPOVM n (fun _ => H n) (fun i => ρ (k i))
      (fun i => (hρ_dm (k i)).posSemidef) k'
  have hε_cast : (ε n : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    change ((n + 1 : ℕ) : ℝ) * (Real.exp (-1)) ^ (n + 1) = _
    rw [← Real.exp_nat_mul]
    congr 2; ring
  rw [hε_cast]
  constructor
  · intro k
    rw [hP_eval k k]
    have hprod_ge : (1 - Real.exp (-((n + 1 : ℕ) : ℝ))) ^ n ≤
        ∏ i : Fin n, (H n).densityProb (ρ (k i)) (k i) := by
      have hnn : 0 ≤ 1 - Real.exp (-((n + 1 : ℕ) : ℝ)) := by
        have hlt : Real.exp (-((n + 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
        linarith
      calc (1 - Real.exp (-((n + 1 : ℕ) : ℝ))) ^ n
          = ∏ _i : Fin n, (1 - Real.exp (-((n + 1 : ℕ) : ℝ))) := by simp
        _ ≤ ∏ i : Fin n, (H n).densityProb (ρ (k i)) (k i) :=
            Finset.prod_le_prod₀ (fun _ _ => hnn) (fun i _ => hH_ok (k i))
    have hbern : 1 - (n : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ)) ≤
        (1 - Real.exp (-((n + 1 : ℕ) : ℝ))) ^ n := by
      have hge : (-2 : ℝ) ≤ -Real.exp (-((n + 1 : ℕ) : ℝ)) := by
        have : Real.exp (-((n + 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
        linarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hge n
    have hexp_nn : 0 ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
    nlinarith
  · intro k k' hne
    rw [hP_eval k k']
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, k' i₀ ≠ k i₀ := by
      by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
    have hk'_eq : k' i₀ = !(k i₀) := by cases hk : k i₀ <;> cases hk' : k' i₀ <;> simp_all
    have hle1 (i : Fin n) : (H n).densityProb (ρ (k i)) (k' i) ≤ 1 := by
      have hs : ∑ c : Bool, (H n).densityProb (ρ (k i)) c = 1 := by
        rw [(H n).sum_densityProb, (hρ_dm (k i)).trace_eq_one, Complex.one_re]
      have h1 := Finset.single_le_sum (f := fun c => (H n).densityProb (ρ (k i)) c)
        (fun c _ => (H n).densityProb_nonneg (hρ_dm (k i)).posSemidef c) (Finset.mem_univ (k' i))
      linarith
    have hprod_le : (∏ i : Fin n, (H n).densityProb (ρ (k i)) (k' i)) ≤
        (H n).densityProb (ρ (k i₀)) (k' i₀) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, (H n).densityProb (ρ (k i)) (k' i)) ≤ 1 :=
        Finset.prod_le_one₀
          (fun i _ => (H n).densityProb_nonneg (hρ_dm (k i)).posSemidef (k' i))
          (fun i _ => hle1 i)
      have h0 := (H n).densityProb_nonneg (hρ_dm (k i₀)).posSemidef (k' i₀)
      nlinarith
    have herr := hk'_eq ▸ hH_err (k i₀)
    have hexp_nn : 0 ≤ Real.exp (-((n + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_add_one n
    nlinarith

end Papers.arxiv_2404_13699
