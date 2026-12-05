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

public import Papers.arxiv_2404_13699.GoodKeys
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Quantum Bit Commitment Scheme from IV-OWSGs

This module constructs the canonical quantum bit commitment scheme `ivCommit` from an `IVOWSG`,
affine hash output length `m`, and copy count `t` (`main.tex:1415–1425`), and derives its exact
pure-state amplitudes (`ivCommit_commitPure_apply`).

## Main definitions

* `Papers.arxiv_2404_13699.ivCommit`: the canonical quantum bit commitment scheme of Section 5.
* `Papers.arxiv_2404_13699.ivCommitCEquiv`, `Papers.arxiv_2404_13699.ivCommitREquiv`: register
  splitting equivalences for `C = (k, junk, h_C, C_2)` and `R = (h_R, y, R_2, R_3)`.

## Main results

* `Papers.arxiv_2404_13699.ivCommit_commitPure_apply`: exact amplitude formula for `|ψ_0⟩, |ψ_1⟩`.
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder MatrixOrder

/-! ### Canonical Quantum Bit Commitment `ivCommit` (`main.tex:1415–1425`) -/

section IVCommitCore

private def copyWireMap (c2Off r2Off s b j w : ℕ) : ℕ :=
  if w < s then r2Off + j * s + w else c2Off + j * b + (w - s)

private lemma copyWireMap_lt {c2Off r2Off s b t j N w : ℕ}
    (hj : j < t) (hw : w < s + b)
    (hc2 : c2Off + t * b ≤ N) (hr2 : r2Off + t * s ≤ N) :
    copyWireMap c2Off r2Off s b j w < N := by
  dsimp only [copyWireMap]
  split_ifs with h
  · have : (j + 1) * s ≤ t * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hj)
    nlinarith
  · have : (j + 1) * b ≤ t * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj)
    have hws : w - s < b := by omega
    nlinarith

private lemma copyWireMap_inj {c2Off r2Off s b t j w₁ w₂ : ℕ}
    (hj : j < t) (hdisj : c2Off + t * b ≤ r2Off)
    (hw1 : w₁ < s + b) (hw2 : w₂ < s + b)
    (heq : copyWireMap c2Off r2Off s b j w₁ = copyWireMap c2Off r2Off s b j w₂) : w₁ = w₂ := by
  dsimp only [copyWireMap] at heq
  have hltb : ∀ u < b, c2Off + j * b + u < r2Off := fun u hu => by
    have : (j + 1) * b ≤ t * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj)
    nlinarith
  by_cases h1 : w₁ < s <;> by_cases h2 : w₂ < s
  · simp only [h1, h2, ↓reduceIte] at heq; omega
  · simp only [h1, h2, ↓reduceIte] at heq
    have := hltb (w₂ - s) (by omega); omega
  · simp only [h1, h2, ↓reduceIte] at heq
    have := hltb (w₁ - s) (by omega); omega
  · simp only [h1, h2, ↓reduceIte] at heq; omega

private def copyEmb (c2Off r2Off s b t j N : ℕ) (hj : j < t)
    (hc2 : c2Off + t * b ≤ N) (hr2 : r2Off + t * s ≤ N) (hdisj : c2Off + t * b ≤ r2Off) :
    Fin (s + b) ↪ Fin N where
  toFun w := ⟨copyWireMap c2Off r2Off s b j w.1, copyWireMap_lt hj w.2 hc2 hr2⟩
  inj' w₁ w₂ h := Fin.ext (copyWireMap_inj hj hdisj w₁.2 w₂.2 (congrArg Fin.val h))

private lemma copyEmb_val {c2Off r2Off s b t j N : ℕ} (hj : j < t)
    (hc2 : c2Off + t * b ≤ N) (hr2 : r2Off + t * s ≤ N) (hdisj : c2Off + t * b ≤ r2Off)
    (w : Fin (s + b)) :
    (copyEmb c2Off r2Off s b t j N hj hc2 hr2 hdisj w).1 = copyWireMap c2Off r2Off s b j w.1 := rfl

private def ivCommitGates (G : IVOWSG) (m t : ℕ → ℕ) (bit : Bool) (n : ℕ) : List QGateCode :=
  let ka := G.keyAnc n
  let s := G.stateWires n
  let sa := G.stateAnc n
  let b := n + sa
  let hLen := m n * n + m n
  let c2Off := (n + ka) + hLen
  let cW := c2Off + t n * (n + sa)
  let r1hOff := cW
  let r1yOff := cW + hLen
  let r2Off := cW + hLen + m n
  let r3Off := cW + hLen + m n + t n * s
  (G.keyGen.gates n).map (QGateCode.mapWires id) ++
    hadamardLayer (n + ka) hLen ++
    copyLayer (n + ka) r1hOff hLen ++
    affineHashCircuit 0 (n + ka) (n + ka + m n * n) r1yOff n (m n) ++
    ((List.range (t n)).flatMap fun j =>
      copyLayer 0 (c2Off + j * b) n ++
      (G.stateGen.gates n).map (QGateCode.mapWires (copyWireMap c2Off r2Off s b j))) ++
    (if bit then copyLayer 0 r3Off n else [])

private lemma computableInPolyTime_copyWireMap {γ : Type} {enc : γ ↪ List Bool}
    {c2Off r2Off s b j w : γ → ℕ}
    (hc2 : ComputableInPolyTime c2Off enc encUnary)
    (hr2 : ComputableInPolyTime r2Off enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => copyWireMap (c2Off x) (r2Off x) (s x) (b x) (j x) (w x))
      enc encUnary := by
  have hcond : ComputableInPolyTime (fun x => ((w x + 1) - s x == 0)) enc encBool :=
    ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const 0)
  have hf : ComputableInPolyTime (fun x => r2Off x + j x * s x + w x) enc encUnary := by fun_prop
  have hg : ComputableInPolyTime (fun x => c2Off x + j x * b x + (w x - s x)) enc encUnary := by
    fun_prop
  have hfn :
      (fun x => if ((w x + 1) - s x == 0) = true then r2Off x + j x * s x + w x
        else c2Off x + j x * b x + (w x - s x)) =
      (fun x => copyWireMap (c2Off x) (r2Off x) (s x) (b x) (j x) (w x)) := by
    funext x
    dsimp only [copyWireMap]
    by_cases h : w x < s x
    · have ht : ((w x + 1) - s x == 0) = true := by
        simp only [beq_iff_eq, Nat.sub_eq_zero_iff_le]; omega
      rw [ite_eq_left h, ht, ite_eq_left rfl]
    · have hf' : ((w x + 1) - s x == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Nat.sub_eq_zero_iff_le]; omega
      rw [ite_eq_right h, hf', ite_eq_right (by decide)]
  exact hfn ▸ ComputableInPolyTime.ite' hcond hf hg

private lemma computableInPolyTime_ivCommitGates (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (bit : Bool) :
    ComputableInPolyTime (ivCommitGates G m t bit) encUnary (encList encQGateCode) := by
  have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by fun_prop
  have hka : ComputableInPolyTime G.keyAnc encUnary encUnary := G.keyAnc_poly
  have hs : ComputableInPolyTime G.stateWires encUnary encUnary := G.stateWires_poly
  have hsa : ComputableInPolyTime G.stateAnc encUnary encUnary := G.stateAnc_poly
  have hb : ComputableInPolyTime (fun n => n + G.stateAnc n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hid hsa
  have hmn : ComputableInPolyTime (fun n => m n * n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hm hid
  have hhLen : ComputableInPolyTime (fun n => m n * n + m n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hmn hm
  have hnka : ComputableInPolyTime (fun n => n + G.keyAnc n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hid hka
  have hc2Off : ComputableInPolyTime (fun n => (n + G.keyAnc n) + (m n * n + m n))
      encUnary encUnary := ComputableInPolyTime.unary_add' hnka hhLen
  have hcW : ComputableInPolyTime
      (fun n => ((n + G.keyAnc n) + (m n * n + m n)) + t n * (n + G.stateAnc n))
      encUnary encUnary :=
    ComputableInPolyTime.unary_add' hc2Off (ComputableInPolyTime.unary_mul' ht hb)
  have hr1yOff : ComputableInPolyTime
      (fun n => (((n + G.keyAnc n) + (m n * n + m n)) + t n * (n + G.stateAnc n)) +
        (m n * n + m n)) encUnary encUnary := ComputableInPolyTime.unary_add' hcW hhLen
  have hr2Off : ComputableInPolyTime
      (fun n => ((((n + G.keyAnc n) + (m n * n + m n)) + t n * (n + G.stateAnc n)) +
        (m n * n + m n)) + m n) encUnary encUnary := ComputableInPolyTime.unary_add' hr1yOff hm
  have hr3Off : ComputableInPolyTime
      (fun n => (((((n + G.keyAnc n) + (m n * n + m n)) + t n * (n + G.stateAnc n)) +
        (m n * n + m n)) + m n) + t n * G.stateWires n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' hr2Off (ComputableInPolyTime.unary_mul' ht hs)
  have hkg : ComputableInPolyTime (fun n => (G.keyGen.gates n).map (QGateCode.mapWires id))
      encUnary (encList encQGateCode) :=
    computableInPolyTime_mapWires (ComputableInPolyTime.snd encUnary encUnary) G.keyGen.gates_poly
  have hhad := computableInPolyTime_hadamardLayer hnka hhLen
  have hcpH := computableInPolyTime_copyLayer hnka hcW hhLen
  have haff := computableInPolyTime_affineHashCircuit (ComputableInPolyTime.const 0) hnka
    (ComputableInPolyTime.unary_add' hnka hmn) hr1yOff hid hm
  have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hcopy_j : ComputableInPolyTime
      (fun p : ℕ × ℕ => copyLayer 0 (((p.1 + G.keyAnc p.1) + (m p.1 * p.1 + m p.1)) +
        p.2 * (p.1 + G.stateAnc p.1)) p.1)
      (encPair encUnary encUnary) (encList encQGateCode) :=
    computableInPolyTime_copyLayer (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.unary_add' (hc2Off.comp hp1)
        (ComputableInPolyTime.unary_mul' hp2 (hb.comp hp1))) hp1
  have hmap_j : ComputableInPolyTime
      (fun p : ℕ × ℕ => (G.stateGen.gates p.1).map
        (QGateCode.mapWires (copyWireMap ((p.1 + G.keyAnc p.1) + (m p.1 * p.1 + m p.1))
          ((((p.1 + G.keyAnc p.1) + (m p.1 * p.1 + m p.1)) + t p.1 * (p.1 + G.stateAnc p.1)) +
            (m p.1 * p.1 + m p.1) + m p.1)
          (G.stateWires p.1) (p.1 + G.stateAnc p.1) p.2)))
      (encPair encUnary encUnary) (encList encQGateCode) := by
    have hsg : ComputableInPolyTime (fun p : ℕ × ℕ => G.stateGen.gates p.1)
        (encPair encUnary encUnary) (encList encQGateCode) :=
      G.stateGen.gates_poly.comp hp1
    have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      hp1.comp (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      hp2.comp (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)
    have hq3 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
    have hwire : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ =>
          copyWireMap ((q.1.1 + G.keyAnc q.1.1) + (m q.1.1 * q.1.1 + m q.1.1))
            ((((q.1.1 + G.keyAnc q.1.1) + (m q.1.1 * q.1.1 + m q.1.1)) +
              t q.1.1 * (q.1.1 + G.stateAnc q.1.1)) + (m q.1.1 * q.1.1 + m q.1.1) + m q.1.1)
            (G.stateWires q.1.1) (q.1.1 + G.stateAnc q.1.1) q.1.2 q.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      computableInPolyTime_copyWireMap (hc2Off.comp hq1) (hr2Off.comp hq1)
        (hs.comp hq1) (hb.comp hq1) hq2 hq3
    exact computableInPolyTime_mapWires hwire hsg
  have hcopies : ComputableInPolyTime
      (fun n => (List.range (t n)).flatMap fun j =>
        copyLayer 0 (((n + G.keyAnc n) + (m n * n + m n)) + j * (n + G.stateAnc n)) n ++
        (G.stateGen.gates n).map
          (QGateCode.mapWires (copyWireMap ((n + G.keyAnc n) + (m n * n + m n))
            ((((n + G.keyAnc n) + (m n * n + m n)) + t n * (n + G.stateAnc n)) +
              (m n * n + m n) + m n)
            (G.stateWires n) (n + G.stateAnc n) j)))
      encUnary (encList encQGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp ht)
      (ComputableInPolyTime.listAppend' hcopy_j hmap_j)
  have htail : ComputableInPolyTime
      (fun n => if bit then copyLayer 0 ((((((n + G.keyAnc n) + (m n * n + m n)) +
        t n * (n + G.stateAnc n)) + (m n * n + m n)) + m n) + t n * G.stateWires n) n else [])
      encUnary (encList encQGateCode) := by
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ComputableInPolyTime.const []
    · simp only [↓reduceIte]; exact computableInPolyTime_copyLayer (ComputableInPolyTime.const 0)
        hr3Off hid
  unfold ivCommitGates
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hkg hhad) hcpH) haff) hcopies) htail

private lemma wellFormed_ivCommitGates (G : IVOWSG) (m t : ℕ → ℕ) (bit : Bool) (n : ℕ) :
    ∀ g ∈ ivCommitGates G m t bit n,
      g.WellFormed (((n + G.keyAnc n) + (m n * n + m n) + t n * (n + G.stateAnc n)) +
        ((m n * n + m n) + m n + t n * G.stateWires n + n)) := by
  intro g hg
  simp only [ivCommitGates, List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact QGateCode.wellFormed_mapWires (fun _ hw => by omega) (fun _ _ _ _ h => h)
      ((G.keyGen_wires n) ▸ G.keyGen.wellFormed n g' hg')
  · exact wellFormed_hadamardLayer (by omega) g hg
  · exact wellFormed_copyLayer (by omega) (by omega) (Or.inl (by omega)) g hg
  · exact wellFormed_affineHashCircuit (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) g hg
  · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
    have hj' : j < t n := List.mem_range.mp hj
    have hjb : (j + 1) * (n + G.stateAnc n) ≤ t n * (n + G.stateAnc n) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj')
    have hjs : (j + 1) * G.stateWires n ≤ t n * G.stateWires n :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj')
    rcases List.mem_append.mp hg with hg | hg
    · exact wellFormed_copyLayer (by omega) (by nlinarith) (Or.inl (by omega)) g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact QGateCode.wellFormed_mapWires
        (fun _ hw => copyWireMap_lt hj' hw (by omega) (by omega))
        (fun _ hw1 _ hw2 heq => copyWireMap_inj hj' (by omega) hw1 hw2 heq)
        ((G.stateGen_wires n) ▸ G.stateGen.wellFormed n g' hg')
  · cases bit
    · simp at hg
    · simp only [↓reduceIte] at hg
      exact wellFormed_copyLayer (by omega) (by omega) (Or.inl (by omega)) g hg

end IVCommitCore

/-- Uniform QPT commitment circuit for `ivCommit`. -/
def ivCommitCircuit (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (bit : Bool) : UniformQPTCircuit where
  wires := fun n =>
    ((n + G.keyAnc n) + (m n * n + m n) + t n * (n + G.stateAnc n)) +
      ((m n * n + m n) + m n + t n * G.stateWires n + n)
  gates := ivCommitGates G m t bit
  wires_poly := by
    have hka := G.keyAnc_poly
    have hs := G.stateWires_poly
    have hsa := G.stateAnc_poly
    fun_prop
  gates_poly := computableInPolyTime_ivCommitGates G m t hm ht bit
  wellFormed := wellFormed_ivCommitGates G m t bit

/-- Canonical quantum bit commitment scheme of Section 5 (`main.tex:1415–1425`) built from an
IV-OWSG `G`, affine hash output length `m`, and copy count `t`. -/
abbrev ivCommit (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) : CanonicalBitCommitment where
  cWires := fun n => (n + G.keyAnc n) + (m n * n + m n) + t n * (n + G.stateAnc n)
  rWires := fun n => (m n * n + m n) + m n + t n * G.stateWires n + n
  cWires_poly := by
    have hka := G.keyAnc_poly
    have hsa := G.stateAnc_poly
    fun_prop
  rWires_poly := by
    have hs := G.stateWires_poly
    fun_prop
  Q := ivCommitCircuit G m t hm ht
  Q_wires := by intro _ _; rfl

/-- Register equivalence unpacking the commitment register `C = (k, junk, h_C, C_2)` of
`ivCommit`. -/
def ivCommitCEquiv (n ka m t sa : ℕ) :
    (Fin ((n + ka) + (m * n + m) + t * (n + sa)) → Bool) ≃
      ((Fin n → Bool) × (Fin ka → Bool)) × (Fin (m * n + m) → Bool) ×
        (Fin t → Fin (n + sa) → Bool) :=
  (splitBitsEquiv ((n + ka) + (m * n + m)) (t * (n + sa))).trans
    ((Equiv.prodCongr
      ((splitBitsEquiv (n + ka) (m * n + m)).trans
        (Equiv.prodCongr (splitBitsEquiv n ka) (Equiv.refl _)))
      (tensorBitsEquiv (n + sa) t)).trans
      (Equiv.prodAssoc _ _ _))

/-- Register equivalence unpacking the reveal register `R = (h_R, y, R_2, R_3)` of `ivCommit`. -/
@[expose] def ivCommitREquiv (n m t s : ℕ) :
    (Fin ((m * n + m) + m + t * s + n) → Bool) ≃
      (Fin (m * n + m) → Bool) × (Fin m → Bool) × (Fin t → Fin s → Bool) × (Fin n → Bool) :=
  (splitBitsEquiv ((m * n + m) + m + t * s) n).trans
    ((Equiv.prodCongr
      ((splitBitsEquiv ((m * n + m) + m) (t * s)).trans
        (Equiv.prodCongr (splitBitsEquiv (m * n + m) m) (tensorBitsEquiv s t)))
      (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (Equiv.prodAssoc _ _ _)))

theorem ivCommitREquiv_symm_eq (n m t s : ℕ)
    (p : (Fin (m * n + m) → Bool) × (Fin m → Bool) × (Fin t → Fin s → Bool) × (Fin n → Bool)) :
    (ivCommitREquiv n m t s).symm p =
      (splitBitsEquiv ((m * n + m) + m + t * s) n).symm
        ((splitBitsEquiv ((m * n + m) + m) (t * s)).symm
          ((splitBitsEquiv (m * n + m) m).symm (p.1, p.2.1),
            (tensorBitsEquiv s t).symm p.2.2.1),
          p.2.2.2) := rfl

private lemma eval_ivCommit_copies (G : IVOWSG) (m t : ℕ → ℕ) (n : ℕ)
    (k : Fin n → Bool) (X : Fin (((n + G.keyAnc n) + (m n * n + m n) + t n * (n + G.stateAnc n)) +
      ((m n * n + m n) + m n + t n * G.stateWires n + n)) → Bool)
    (hX_k : ∀ i : Fin n, X ⟨i.1, by omega⟩ = k i)
    (hX_c2 : ∀ j : Fin (t n), ∀ w : Fin (n + G.stateAnc n),
      X ⟨(n + G.keyAnc n) + (m n * n + m n) + j.1 * (n + G.stateAnc n) + w.1, by
        have := j.2; have := w.2
        have : (j.1 + 1) * (n + G.stateAnc n) ≤ t n * (n + G.stateAnc n) :=
          Nat.mul_le_mul_right _ j.2
        nlinarith⟩ = false)
    (hX_r2 : ∀ j : Fin (t n), ∀ w : Fin (G.stateWires n),
      X ⟨((n + G.keyAnc n) + (m n * n + m n) + t n * (n + G.stateAnc n)) +
        (m n * n + m n) + m n + j.1 * G.stateWires n + w.1, by
        have := j.2; have := w.2
        have : (j.1 + 1) * G.stateWires n ≤ t n * G.stateWires n :=
          Nat.mul_le_mul_right _ j.2
        nlinarith⟩ = false) :
    let ka := G.keyAnc n
    let s := G.stateWires n
    let sa := G.stateAnc n
    let b := n + sa
    let hLen := m n * n + m n
    let c2Off := (n + ka) + hLen
    let cW := c2Off + t n * b
    let r2Off := cW + hLen + m n
    let N := cW + (hLen + m n + t n * s + n)
    QGateCode.eval N ((List.range (t n)).flatMap fun j =>
      copyLayer 0 (c2Off + j * b) n ++
      (G.stateGen.gates n).map (QGateCode.mapWires (copyWireMap c2Off r2Off s b j))) (ket X) =
    ∑ f : Fin (t n) → Fin (s + b) → Bool,
      (∏ j : Fin (t n), (G.stateGenPure n k).ofLp (f j)) •
      ket (fun r : Fin N =>
        if hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b then
          have hbpos : 0 < b := by
            by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
            have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
          f ⟨(r.1 - c2Off) / b, (Nat.div_lt_iff_lt_mul hbpos).mpr (by omega)⟩
            ⟨s + (r.1 - c2Off) % b, by have := Nat.mod_lt (r.1 - c2Off) hbpos; omega⟩
        else if hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s then
          have hspos : 0 < s := by
            by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
            have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
          f ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr (by omega)⟩
            ⟨(r.1 - r2Off) % s, by have := Nat.mod_lt (r.1 - r2Off) hspos; omega⟩
        else X r) := by
  intro ka s sa b hLen c2Off cW r2Off N
  let mkS (p : ℕ) (hp : p ≤ t n) (f : Fin p → Fin (s + b) → Bool) : Fin N → Bool :=
    fun r =>
      if hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b then
        if hdiv : (r.1 - c2Off) / b < p then
          have hbpos : 0 < b := by
            by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
            have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
          f ⟨(r.1 - c2Off) / b, hdiv⟩
            ⟨s + (r.1 - c2Off) % b, by have := Nat.mod_lt (r.1 - c2Off) hbpos; omega⟩
        else X r
      else if hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s then
        if hdiv : (r.1 - r2Off) / s < p then
          have hspos : 0 < s := by
            by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
            have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
          f ⟨(r.1 - r2Off) / s, hdiv⟩
            ⟨(r.1 - r2Off) % s, by have := Nat.mod_lt (r.1 - r2Off) hspos; omega⟩
        else X r
      else X r
  suffices hpref : ∀ p (hp : p ≤ t n),
      QGateCode.eval N ((List.range p).flatMap fun j =>
        copyLayer 0 (c2Off + j * b) n ++
        (G.stateGen.gates n).map (QGateCode.mapWires (copyWireMap c2Off r2Off s b j))) (ket X) =
      ∑ f : Fin p → Fin (s + b) → Bool,
        (∏ j : Fin p, (G.stateGenPure n k).ofLp (f j)) • ket (mkS p hp f) by
    rw [hpref (t n) le_rfl]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 2; funext r
    dsimp only [mkS]
    by_cases hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b
    · have hbpos : 0 < b := by
        by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
        have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
      have hdiv : (r.1 - c2Off) / b < t n := (Nat.div_lt_iff_lt_mul hbpos).mpr (by omega)
      rw [dite_eq_left hrC, dite_eq_left hdiv, dite_eq_left hrC]
    · rw [dite_eq_right hrC, dite_eq_right hrC]
      by_cases hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s
      · have hspos : 0 < s := by
          by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
          have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
        have hdiv : (r.1 - r2Off) / s < t n := (Nat.div_lt_iff_lt_mul hspos).mpr (by omega)
        rw [dite_eq_left hrR, dite_eq_left hdiv, dite_eq_left hrR]
      · rw [dite_eq_right hrR, dite_eq_right hrR]
  intro p hp
  induction p with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, QGateCode.eval_nil, Fintype.sum_unique,
      Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 1; funext r
    dsimp only [mkS]
    split_ifs with h1 h2 h3 h4
    · exact absurd h2 (Nat.not_lt_zero _)
    · rfl
    · exact absurd h4 (Nat.not_lt_zero _)
    · rfl
    · rfl
  | succ p ih =>
    have hp' : p ≤ t n := by omega
    have hp_lt : p < t n := by omega
    have hpb : (p + 1) * b ≤ t n * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hp_lt)
    have hps : (p + 1) * s ≤ t n * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hp_lt)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, QGateCode.eval_append,
      ih hp', QGateCode.eval_eq_unitaryEquiv, map_sum]
    have hstep (f : Fin p → Fin (s + b) → Bool) :
        unitaryEquiv (QGateCode.unitary N (copyLayer 0 (c2Off + p * b) n ++
          (G.stateGen.gates n).map (QGateCode.mapWires (copyWireMap c2Off r2Off s b p))))
          (ket (mkS p hp' f)) =
        ∑ z : Fin (s + b) → Bool,
          (G.stateGenPure n k).ofLp z • ket (mkS (p + 1) hp (Fin.snoc f z)) := by
      rw [← QGateCode.eval_eq_unitaryEquiv, QGateCode.eval_append]
      have hdst : c2Off + p * b + n ≤ N := by dsimp only [N, cW, c2Off, b] at hpb ⊢; nlinarith
      rw [eval_copyLayer_ket (by dsimp only [N, cW, c2Off]; omega) hdst
        (Or.inl (by dsimp only [c2Off]; omega))]
      let Y := glue (blockEmb (c2Off + p * b) hdst)
        (fun i => mkS p hp' f (blockEmb (c2Off + p * b) hdst i) ^^
          mkS p hp' f (blockEmb 0 (by dsimp only [N, cW, c2Off]; omega) i)) (mkS p hp' f)
      let eCopy : Fin (s + b) ↪ Fin N :=
        copyEmb c2Off r2Off s b (t n) p N hp_lt (by dsimp only [N, cW]; omega)
          (by dsimp only [N, r2Off]; omega) (by dsimp only [r2Off, cW]; omega)
      let eSlot : Fin (G.stateGen.wires n) ↪ Fin N :=
        (finCongr (G.stateGen_wires n)).toEmbedding.trans eCopy
      rw [QGateCode.eval_mapWires_ket eSlot (copyWireMap c2Off r2Off s b p)
        (fun _ => rfl) (G.stateGen.wellFormed n)]
      have hY_in : Y ∘ eSlot = G.stateGenInput n k ∘ finCongr (G.stateGen_wires n) := by
        funext w
        let u : Fin (s + b) := finCongr (G.stateGen_wires n) w
        change Y (eCopy u) = G.stateGenInput n k u
        rw [G.stateGenInput_eq]
        dsimp only [Y]
        rw [glue_blockEmb_apply]
        by_cases hu : u.1 < s
        · have hval : (eCopy u).1 = r2Off + p * s + u.1 := by
            rw [copyEmb_val, copyWireMap, ite_eq_left hu]
          have hnotB : ¬(c2Off + p * b ≤ (eCopy u).1 ∧ (eCopy u).1 < c2Off + p * b + n) := by
            intro ⟨_, h2⟩; rw [hval] at h2
            have hnb : n ≤ b := by dsimp only [b]; omega
            dsimp only [r2Off, cW] at h2; nlinarith [hpb]
          rw [dite_eq_right hnotB]
          have hmkR : mkS p hp' f (eCopy u) = false := by
            dsimp only [mkS]
            have hnotC : ¬(c2Off ≤ (eCopy u).1 ∧ (eCopy u).1 < c2Off + t n * b) := by
              rw [hval]; dsimp only [r2Off, cW, c2Off]; omega
            have hinR : r2Off ≤ (eCopy u).1 ∧ (eCopy u).1 < r2Off + t n * s := by
              rw [hval]; constructor <;> nlinarith
            have hdiv : ((eCopy u).1 - r2Off) / s = p := by
              rw [hval, show r2Off + p * s + u.1 - r2Off = u.1 + p * s by omega,
                Nat.add_mul_div_right _ _ (by omega : 0 < s), Nat.div_eq_of_lt hu, zero_add]
            rw [dite_eq_right hnotC, dite_eq_left hinR, dite_eq_right (by omega)]
            have hX := hX_r2 ⟨p, hp_lt⟩ ⟨u.1, hu⟩
            convert hX using 2; exact Fin.ext hval
          rw [hmkR]
          have hu' : u = Fin.castAdd b ⟨u.1, hu⟩ := Fin.ext (by simp)
          conv_rhs => rw [hu']
          rw [splitBitsEquiv_symm_castAdd]
        · have hval : (eCopy u).1 = c2Off + p * b + (u.1 - s) := by
            rw [copyEmb_val, copyWireMap, ite_eq_right hu]
          have hmkC : mkS p hp' f (eCopy u) = false := by
            dsimp only [mkS]
            have hub : u.1 - s < b := by have := u.2; omega
            have hinC : c2Off ≤ (eCopy u).1 ∧ (eCopy u).1 < c2Off + t n * b := by
              rw [hval]; constructor <;> nlinarith
            have hdiv : ((eCopy u).1 - c2Off) / b = p := by
              rw [hval, show c2Off + p * b + (u.1 - s) - c2Off = (u.1 - s) + p * b by omega,
                Nat.add_mul_div_right _ _ (by omega : 0 < b), Nat.div_eq_of_lt hub, zero_add]
            rw [dite_eq_left hinC, dite_eq_right (by omega)]
            have hX := hX_c2 ⟨p, hp_lt⟩ ⟨u.1 - s, hub⟩
            convert hX using 2; exact Fin.ext hval
          have hu' : u = Fin.natAdd s ⟨u.1 - s, by have := u.2; omega⟩ :=
            Fin.ext (by dsimp; omega)
          conv_rhs => rw [hu']
          rw [splitBitsEquiv_symm_natAdd]
          by_cases hk : u.1 - s < n
          · have hinB : c2Off + p * b ≤ (eCopy u).1 ∧ (eCopy u).1 < c2Off + p * b + n := by
              rw [hval]; omega
            rw [dite_eq_left hinB]
            have hsub : (eCopy u).1 - (c2Off + p * b) = u.1 - s := by rw [hval]; omega
            have h1 : mkS p hp' f (blockEmb (c2Off + p * b) hdst
                ⟨(eCopy u).1 - (c2Off + p * b), by rw [hsub]; exact hk⟩) = false := by
              convert hmkC using 2
              exact Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
            have h0 : 0 + n ≤ N := by dsimp only [N, cW, c2Off]; omega
            have h2 : mkS p hp' f (blockEmb (m := n) 0 h0
                ⟨(eCopy u).1 - (c2Off + p * b), by rw [hsub]; exact hk⟩) = k ⟨u.1 - s, hk⟩ := by
              dsimp only [mkS]
              have hv0 : (blockEmb (m := n) 0 h0
                  ⟨(eCopy u).1 - (c2Off + p * b), by rw [hsub]; exact hk⟩).1 = u.1 - s := by
                rw [blockEmb_apply_val]; exact (add_zero _).trans hsub
              rw [dite_eq_right (by rw [hv0]; dsimp only [c2Off]; omega),
                dite_eq_right (by rw [hv0]; dsimp only [r2Off, cW, c2Off]; omega)]
              have hX := hX_k ⟨u.1 - s, hk⟩
              convert hX using 2; exact Fin.ext hv0
            rw [h1, h2, Bool.false_xor]
            have hidx' : (⟨u.1 - s, by have := u.2; omega⟩ : Fin (n + sa)) =
                Fin.castAdd sa ⟨u.1 - s, hk⟩ := Fin.ext (by simp)
            rw [hidx', splitBitsEquiv_symm_castAdd]
          · have hnotB : ¬(c2Off + p * b ≤ (eCopy u).1 ∧ (eCopy u).1 < c2Off + p * b + n) := by
              rw [hval]; omega
            rw [dite_eq_right hnotB, hmkC]
            have hidx' : (⟨u.1 - s, by have := u.2; omega⟩ : Fin (n + sa)) =
                Fin.natAdd n ⟨u.1 - s - n, by have := u.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx', splitBitsEquiv_symm_natAdd]
      rw [hY_in]
      let eQ : (Fin (G.stateGen.wires n) → Bool) ≃ (Fin (s + b) → Bool) :=
        Equiv.arrowCongr (finCongr (G.stateGen_wires n)) (Equiv.refl Bool)
      rw [← eQ.symm.sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      · rw [StateGeneratorCore.stateGenPure_apply]; rfl
      · congr 1; funext r
        by_cases hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b
        · have hbpos : 0 < b := by
            by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
            have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
          by_cases hdiv : (r.1 - c2Off) / b = p
          · have hmem : eSlot ((finCongr (G.stateGen_wires n)).symm
                ⟨s + (r.1 - c2Off) % b, by have := Nat.mod_lt (r.1 - c2Off) hbpos; omega⟩) = r := by
              apply Fin.ext
              change copyWireMap c2Off r2Off s b p (s + (r.1 - c2Off) % b) = r.1
              rw [copyWireMap, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
                Nat.add_sub_cancel_left, ← hdiv]
              have hdm := Nat.div_add_mod' (r.1 - c2Off) b
              omega
            rw [← hmem, glue_apply_emb, hmem]
            dsimp only [mkS]
            rw [dite_eq_left hrC, dite_eq_left (by omega)]
            have hlast : (⟨(r.1 - c2Off) / b, by omega⟩ : Fin (p + 1)) = Fin.last p := Fin.ext hdiv
            rw [hlast, Fin.snoc_last]
            simp only [eQ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
              Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
          · have hnot : ∀ w, eSlot w ≠ r := fun w heq => by
              let u : Fin (s + b) := finCongr (G.stateGen_wires n) w
              have hv : copyWireMap c2Off r2Off s b p u.1 = r.1 :=
                (show (eCopy u).1 = copyWireMap c2Off r2Off s b p u.1 from rfl).symm.trans
                  (congrArg Fin.val heq)
              dsimp only [copyWireMap] at hv
              by_cases hu : u.1 < s
              · simp only [hu, ↓reduceIte] at hv; dsimp only [r2Off, cW] at hv; omega
              · simp only [hu, ↓reduceIte] at hv
                have : (r.1 - c2Off) / b = p := by
                  rw [show r.1 - c2Off = (u.1 - s) + p * b by omega,
                    Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt (by have := u.2; omega),
                    zero_add]
                exact hdiv this
            rw [glue_of_not _ _ _ hnot]
            have hnotB : ¬(c2Off + p * b ≤ r.1 ∧ r.1 < c2Off + p * b + n) := by
              intro ⟨h1, h2⟩
              have hlt_b : r.1 - (c2Off + p * b) < b :=
                Nat.lt_of_lt_of_le (by omega : r.1 - (c2Off + p * b) < n) (by dsimp only [b]; omega)
              have : (r.1 - c2Off) / b = p := by
                rw [show r.1 - c2Off = (r.1 - (c2Off + p * b)) + p * b by omega,
                  Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hlt_b, zero_add]
              exact hdiv this
            rw [glue_blockEmb_apply, dite_eq_right hnotB]
            dsimp only [mkS]; rw [dite_eq_left hrC, dite_eq_left hrC]
            by_cases hlt : (r.1 - c2Off) / b < p
            · rw [dite_eq_left hlt, dite_eq_left (by omega)]
              have hcs : (⟨(r.1 - c2Off) / b, by omega⟩ : Fin (p + 1)) =
                  Fin.castSucc ⟨(r.1 - c2Off) / b, hlt⟩ := rfl
              rw [hcs, Fin.snoc_castSucc]
            · rw [dite_eq_right hlt, dite_eq_right (by omega)]
        · by_cases hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s
          · have hspos : 0 < s := by
              by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
              have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
            by_cases hdiv : (r.1 - r2Off) / s = p
            · have hmem : eSlot ((finCongr (G.stateGen_wires n)).symm
                  ⟨(r.1 - r2Off) % s, by have := Nat.mod_lt (r.1 - r2Off) hspos; omega⟩) = r := by
                apply Fin.ext
                change copyWireMap c2Off r2Off s b p ((r.1 - r2Off) % s) = r.1
                rw [copyWireMap, ite_eq_left (Nat.mod_lt (r.1 - r2Off) hspos), ← hdiv]
                have hdm := Nat.div_add_mod' (r.1 - r2Off) s
                omega
              rw [← hmem, glue_apply_emb, hmem]
              dsimp only [mkS]
              rw [dite_eq_right hrC, dite_eq_left hrR, dite_eq_left (by omega)]
              have hlast : (⟨(r.1 - r2Off) / s, by omega⟩ : Fin (p + 1)) = Fin.last p :=
                Fin.ext hdiv
              rw [hlast, Fin.snoc_last]
              simp only [eQ, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm,
                Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
            · have hnot : ∀ w, eSlot w ≠ r := fun w heq => by
                let u : Fin (s + b) := finCongr (G.stateGen_wires n) w
                have hv : copyWireMap c2Off r2Off s b p u.1 = r.1 :=
                  (show (eCopy u).1 = copyWireMap c2Off r2Off s b p u.1 from rfl).symm.trans
                    (congrArg Fin.val heq)
                dsimp only [copyWireMap] at hv
                by_cases hu : u.1 < s
                · simp only [hu, ↓reduceIte] at hv
                  have : (r.1 - r2Off) / s = p := by
                    rw [show r.1 - r2Off = u.1 + p * s by omega,
                      Nat.add_mul_div_right _ _ hspos, Nat.div_eq_of_lt hu, zero_add]
                  exact hdiv this
                · simp only [hu, ↓reduceIte] at hv
                  have hub : u.1 - s < b := by have := u.2; omega
                  dsimp only [r2Off, cW] at hrR; nlinarith
              rw [glue_of_not _ _ _ hnot]
              have hnotB : ¬(c2Off + p * b ≤ r.1 ∧ r.1 < c2Off + p * b + n) := by
                intro ⟨_, h2⟩
                have hnb : n ≤ b := by dsimp only [b]; omega
                dsimp only [r2Off, cW] at hrR
                nlinarith [hpb]
              rw [glue_blockEmb_apply, dite_eq_right hnotB]
              dsimp only [mkS]
              rw [dite_eq_right hrC, dite_eq_right hrC, dite_eq_left hrR, dite_eq_left hrR]
              by_cases hlt : (r.1 - r2Off) / s < p
              · rw [dite_eq_left hlt, dite_eq_left (by omega)]
                have hcs : (⟨(r.1 - r2Off) / s, by omega⟩ : Fin (p + 1)) =
                    Fin.castSucc ⟨(r.1 - r2Off) / s, hlt⟩ := rfl
                rw [hcs, Fin.snoc_castSucc]
              · rw [dite_eq_right hlt, dite_eq_right (by omega)]
          · have hnot : ∀ w, eSlot w ≠ r := fun w heq => by
              let u : Fin (s + b) := finCongr (G.stateGen_wires n) w
              have hv : copyWireMap c2Off r2Off s b p u.1 = r.1 :=
                (show (eCopy u).1 = copyWireMap c2Off r2Off s b p u.1 from rfl).symm.trans
                  (congrArg Fin.val heq)
              dsimp only [copyWireMap] at hv
              by_cases hu : u.1 < s
              · simp only [hu, ↓reduceIte] at hv
                exact hrR ⟨by omega, by nlinarith⟩
              · simp only [hu, ↓reduceIte] at hv
                have hub : u.1 - s < b := by have := u.2; omega
                exact hrC ⟨by omega, by nlinarith⟩
            rw [glue_of_not _ _ _ hnot]
            have hnotB : ¬(c2Off + p * b ≤ r.1 ∧ r.1 < c2Off + p * b + n) := fun ⟨h1, h2⟩ =>
              hrC ⟨by omega, by
                have hnb : n ≤ b := by dsimp only [b]; omega
                nlinarith [hpb]⟩
            rw [glue_blockEmb_apply, dite_eq_right hnotB]
            dsimp only [mkS]
            rw [dite_eq_right hrC, dite_eq_right hrC, dite_eq_right hrR, dite_eq_right hrR]
    simp_rw [map_smul, hstep, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ => Fin (s + b) → Bool).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]

private abbrev ivMkFull (n ka m t s sa : ℕ)
    (k' : Fin n → Bool) (junk' : Fin ka → Bool) (h' : Fin (m * n + m) → Bool)
    (c2' : Fin t → Fin (n + sa) → Bool) (hR' : Fin (m * n + m) → Bool) (y' : Fin m → Bool)
    (r2' : Fin t → Fin s → Bool) (r3' : Fin n → Bool) :
    Fin (((n + ka) + (m * n + m) + t * (n + sa)) + ((m * n + m) + m + t * s + n)) → Bool :=
  (splitBitsEquiv ((n + ka) + (m * n + m) + t * (n + sa)) ((m * n + m) + m + t * s + n)).symm
    ((ivCommitCEquiv n ka m t sa).symm ((k', junk'), h', c2'),
     (ivCommitREquiv n m t s).symm (hR', y', r2', r3'))

section IVMkFull

variable {n ka m t s sa : ℕ}
variable (k' : Fin n → Bool) (junk' : Fin ka → Bool) (h' : Fin (m * n + m) → Bool)
  (c2' : Fin t → Fin (n + sa) → Bool) (hR' : Fin (m * n + m) → Bool) (y' : Fin m → Bool)
  (r2' : Fin t → Fin s → Bool) (r3' : Fin n → Bool)

private lemma ivMkFull_k (i : Fin n) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3' ⟨i.1, by omega⟩ = k' i := by
  dsimp only [ivMkFull, ivCommitCEquiv]
  rw [show (⟨i.1, by omega⟩ : Fin _) = Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _
      (Fin.castAdd ka i))) from Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]

private lemma ivMkFull_junk (i : Fin ka) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3' ⟨n + i.1, by omega⟩ = junk' i := by
  dsimp only [ivMkFull, ivCommitCEquiv]
  rw [show (⟨n + i.1, by omega⟩ : Fin _) = Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _
      (Fin.natAdd n i))) from Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]

private lemma ivMkFull_hC (i : Fin (m * n + m)) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3' ⟨n + ka + i.1, by omega⟩ = h' i := by
  dsimp only [ivMkFull, ivCommitCEquiv]
  rw [show (⟨n + ka + i.1, by omega⟩ : Fin _) = Fin.castAdd _ (Fin.castAdd _
      (Fin.natAdd (n + ka) i)) from Fin.ext (by simp), splitBitsEquiv_symm_castAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]

private lemma ivMkFull_c2 (j : Fin t) (w : Fin (n + sa)) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3'
      ⟨(n + ka) + (m * n + m) + j.1 * (n + sa) + w.1, by
        have := w.2; have := Nat.mul_le_mul_right (n + sa) j.2; nlinarith⟩ = c2' j w := by
  dsimp only [ivMkFull, ivCommitCEquiv]
  have hjb : j.1 * (n + sa) + w.1 < t * (n + sa) := by
    have := w.2; have := Nat.mul_le_mul_right (n + sa) j.2; nlinarith
  rw [show (⟨(n + ka) + (m * n + m) + j.1 * (n + sa) + w.1, by omega⟩ : Fin _) =
      Fin.castAdd _ (Fin.natAdd ((n + ka) + (m * n + m)) ⟨j.1 * (n + sa) + w.1, hjb⟩) from
      Fin.ext (by dsimp; omega), splitBitsEquiv_symm_castAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_natAdd]
  have heq := congrFun (congrFun ((tensorBitsEquiv (n + sa) t).apply_symm_apply c2') j) w
  rwa [tensorBitsEquiv_apply] at heq

private lemma ivMkFull_hR (i : Fin (m * n + m)) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3'
      ⟨((n + ka) + (m * n + m) + t * (n + sa)) + i.1, by omega⟩ = hR' i := by
  dsimp only [ivMkFull, ivCommitREquiv]
  rw [show (⟨((n + ka) + (m * n + m) + t * (n + sa)) + i.1, by omega⟩ : Fin _) =
      Fin.natAdd _ (Fin.castAdd n (Fin.castAdd (t * s) (Fin.castAdd m i))) from
      Fin.ext (by simp), splitBitsEquiv_symm_natAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]

private lemma ivMkFull_y (i : Fin m) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3'
      ⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + i.1, by omega⟩ = y' i := by
  dsimp only [ivMkFull, ivCommitREquiv]
  rw [show (⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + i.1, by omega⟩ : Fin _) =
      Fin.natAdd _ (Fin.castAdd n (Fin.castAdd (t * s) (Fin.natAdd (m * n + m) i))) from
      Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]

private lemma ivMkFull_r2 (j : Fin t) (w : Fin s) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3'
      ⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + m + j.1 * s + w.1, by
        have := w.2; have := Nat.mul_le_mul_right s j.2; nlinarith⟩ = r2' j w := by
  dsimp only [ivMkFull, ivCommitREquiv]
  have hjs : j.1 * s + w.1 < t * s := by
    have := w.2; have := Nat.mul_le_mul_right s j.2; nlinarith
  rw [show (⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + m + j.1 * s + w.1,
      by omega⟩ : Fin _) =
      Fin.natAdd _ (Fin.castAdd n (Fin.natAdd ((m * n + m) + m) ⟨j.1 * s + w.1, hjs⟩)) from
      Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
  have heq := congrFun (congrFun ((tensorBitsEquiv s t).apply_symm_apply r2') j) w
  rwa [tensorBitsEquiv_apply] at heq

private lemma ivMkFull_r3 (i : Fin n) :
    ivMkFull n ka m t s sa k' junk' h' c2' hR' y' r2' r3'
      ⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + m + t * s + i.1, by omega⟩ =
      r3' i := by
  dsimp only [ivMkFull, ivCommitREquiv]
  rw [show (⟨((n + ka) + (m * n + m) + t * (n + sa)) + (m * n + m) + m + t * s + i.1,
      by omega⟩ : Fin _) =
      Fin.natAdd _ (Fin.natAdd ((m * n + m) + m + t * s) i) from
      Fin.ext (by dsimp; omega), splitBitsEquiv_symm_natAdd]
  simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
  rw [splitBitsEquiv_symm_natAdd]

end IVMkFull

private lemma ivCommit_eval_stages1to4 (G : IVOWSG) (m t : ℕ → ℕ) (n : ℕ) :
    let ka := G.keyAnc n
    let s := G.stateWires n
    let sa := G.stateAnc n
    let hLen := m n * n + m n
    let c2Off := (n + ka) + hLen
    let cW := c2Off + t n * (n + sa)
    let rW := hLen + m n + t n * s + n
    let N := cW + rW
    QGateCode.eval N (affineHashCircuit 0 (n + ka) (n + ka + m n * n) (cW + hLen) n (m n))
      (QGateCode.eval N (copyLayer (n + ka) cW hLen)
        (QGateCode.eval N (hadamardLayer (n + ka) hLen)
          (QGateCode.eval N ((G.keyGen.gates n).map (QGateCode.mapWires id))
            (ket fun _ => false)))) =
    ∑ k' : Fin n → Bool, ∑ junk' : Fin ka → Bool, ∑ h' : Fin hLen → Bool,
      ((G.keyGenPure n).ofLp ((splitBitsEquiv n ka).symm (k', junk')) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hLen) •
      ket (ivMkFull n ka (m n) (t n) s sa k' junk' h' (fun _ _ => false) h'
        (flatAffineHash n (m n) h' k') (fun _ _ => false) (fun _ => false)) := by
  intro ka s sa hLen c2Off cW rW N
  let r1hOff := cW
  let r1yOff := cW + hLen
  let r2Off := cW + hLen + m n
  let r3Off := cW + hLen + m n + t n * s
  let mkFull := ivMkFull n ka (m n) (t n) s sa
  have hFull_k := @ivMkFull_k n ka (m n) (t n) s sa
  have hFull_junk := @ivMkFull_junk n ka (m n) (t n) s sa
  have hFull_hC := @ivMkFull_hC n ka (m n) (t n) s sa
  have hFull_c2 := @ivMkFull_c2 n ka (m n) (t n) s sa
  have hFull_hR := @ivMkFull_hR n ka (m n) (t n) s sa
  have hFull_y := @ivMkFull_y n ka (m n) (t n) s sa
  have hFull_r2 := @ivMkFull_r2 n ka (m n) (t n) s sa
  have hFull_r3 := @ivMkFull_r3 n ka (m n) (t n) s sa
  · -- Stage 1: (G.keyGen.gates n).map (QGateCode.mapWires id) on [0, n + ka)
    let embKG : Fin (G.keyGen.wires n) ↪ Fin N :=
      (finCongr (G.keyGen_wires n)).toEmbedding.trans
        (blockEmb 0 (by dsimp only [N, cW, c2Off]; omega))
    have hstage1 :
        QGateCode.eval N ((G.keyGen.gates n).map (QGateCode.mapWires id)) (ket fun _ => false) =
        ∑ k' : Fin n → Bool, ∑ junk' : Fin ka → Bool,
          (G.keyGenPure n).ofLp ((splitBitsEquiv n ka).symm (k', junk')) •
          ket (mkFull k' junk' (fun _ => false) (fun _ _ => false)
            (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ => false)) := by
      rw [QGateCode.eval_mapWires_ket embKG id
        (fun w => by
          simp only [embKG, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
            blockEmb_apply_val, finCongr_apply, Fin.val_cast, id_eq, add_zero])
        (G.keyGen.wellFormed n)]
      let eKG : (Fin (G.keyGen.wires n) → Bool) ≃ (Fin n → Bool) × (Fin ka → Bool) :=
        (Equiv.arrowCongr (finCongr (G.keyGen_wires n)) (Equiv.refl Bool)).trans
          (splitBitsEquiv n ka)
      rw [← eKG.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun junk' _ => ?_
      congr 1
      · rw [StateGeneratorCore.keyGenPure_apply, UniformQPTCircuit.evalState_eq]
        rfl
      · congr 1; funext r
        by_cases hr : r.1 < n + ka
        · have hmem : embKG ((finCongr (G.keyGen_wires n)).symm ⟨r.1, hr⟩) = r :=
            Fin.ext (by
              simp only [embKG, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
                blockEmb_apply_val, Equiv.apply_symm_apply, add_zero])
          rw [← hmem, glue_apply_emb, hmem]
          by_cases hrn : r.1 < n
          · have hL : eKG.symm (k', junk') ((finCongr (G.keyGen_wires n)).symm ⟨r.1, hr⟩) =
                k' ⟨r.1, hrn⟩ := by
              have hr' : (⟨r.1, hr⟩ : Fin (n + ka)) = Fin.castAdd ka ⟨r.1, hrn⟩ := Fin.ext (by simp)
              simp only [eKG, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm,
                Equiv.apply_symm_apply]
              rw [hr', splitBitsEquiv_symm_castAdd]
            have hR := hFull_k k' junk' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ => false) ⟨r.1, hrn⟩
            rw [hL, ← hR]
          · have hL : eKG.symm (k', junk') ((finCongr (G.keyGen_wires n)).symm ⟨r.1, hr⟩) =
                junk' ⟨r.1 - n, by omega⟩ := by
              have hr' : (⟨r.1, hr⟩ : Fin (n + ka)) = Fin.natAdd n ⟨r.1 - n, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              simp only [eKG, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.symm_symm,
                Equiv.apply_symm_apply]
              rw [hr', splitBitsEquiv_symm_natAdd]
            have hR := hFull_junk k' junk' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ => false)
              ⟨r.1 - n, by omega⟩
            rw [hL, ← hR]; congr 1; exact Fin.ext (by dsimp; omega)
        · have hnot : ∀ w, embKG w ≠ r := fun w heq => by
            have := congrArg Fin.val heq
            simp only [embKG, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
              blockEmb_apply_val, finCongr_apply] at this
            have hw := (finCongr (G.keyGen_wires n) w).2
            omega
          rw [glue_of_not _ _ _ hnot]
          -- All registers beyond `n + ka` are `false` in `mkFull`
          symm
          by_cases h1 : r.1 < c2Off
          · convert hFull_hC k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
              (fun _ => false) (fun _ _ => false) (fun _ => false) ⟨r.1 - (n + ka), by
              dsimp only [c2Off] at h1; omega⟩ using 2
            exact Fin.ext (by dsimp; omega)
          · by_cases h2 : r.1 < cW
            · have hbpos : 0 < n + sa := by
                by_contra h0; push Not at h0; have hb0 : n + sa = 0 := by omega
                dsimp only [cW] at h2; rw [hb0, mul_zero, add_zero] at h2; omega
              convert hFull_c2 k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
                (fun _ => false) (fun _ _ => false) (fun _ => false)
                ⟨(r.1 - c2Off) / (n + sa),
                  (Nat.div_lt_iff_lt_mul hbpos).mpr (by dsimp only [cW] at h2; omega)⟩
                ⟨(r.1 - c2Off) % (n + sa), Nat.mod_lt _ hbpos⟩ using 2
              exact Fin.ext (by
                have hdm := Nat.div_add_mod' (r.1 - c2Off) (n + sa)
                dsimp [c2Off] at hdm ⊢; omega)
            · by_cases h3 : r.1 < r1yOff
              · convert hFull_hR k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
                  (fun _ => false) (fun _ _ => false) (fun _ => false) ⟨r.1 - r1hOff, by
                  dsimp only [r1hOff, r1yOff] at h2 h3 ⊢; omega⟩ using 2
                exact Fin.ext (by dsimp [r1hOff, cW, c2Off]; omega)
              · by_cases h4 : r.1 < r2Off
                · convert hFull_y k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
                    (fun _ => false) (fun _ _ => false) (fun _ => false) ⟨r.1 - r1yOff, by
                    dsimp only [r1yOff, r2Off] at h3 h4 ⊢; omega⟩ using 2
                  exact Fin.ext (by dsimp [r1yOff, cW, c2Off]; omega)
                · by_cases h5 : r.1 < r3Off
                  · have hspos : 0 < s := by
                      by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
                      dsimp only [r3Off] at h5; rw [hs0, mul_zero, add_zero] at h5; omega
                    convert hFull_r2 k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
                      (fun _ => false) (fun _ _ => false) (fun _ => false)
                      ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr
                        (by dsimp only [r3Off] at h5; omega)⟩
                      ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩ using 2
                    exact Fin.ext (by
                      have hdm := Nat.div_add_mod' (r.1 - r2Off) s
                      dsimp [r2Off, cW, c2Off] at hdm ⊢; omega)
                  · convert hFull_r3 k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
                      (fun _ => false) (fun _ _ => false) (fun _ => false) ⟨r.1 - r3Off, by
                      have hr2 : r.1 < N :=
                        r.2; dsimp only [N, r3Off, rW] at hr2 h5 ⊢; omega⟩ using 2
                    exact Fin.ext (by dsimp [r3Off, cW, c2Off]; omega)
    rw [hstage1]
    have hlin {ι : Type} (S : Finset ι) (gs : List QGateCode) (f : ι → Qubits N) :
        QGateCode.eval N gs (∑ x ∈ S, f x) = ∑ x ∈ S, QGateCode.eval N gs (f x) := by
      rw [QGateCode.eval_eq_unitaryEquiv, map_sum]; simp only [← QGateCode.eval_eq_unitaryEquiv]
    have hsmul (gs : List QGateCode) (c : ℂ) (ψ : Qubits N) :
        QGateCode.eval N gs (c • ψ) = c • QGateCode.eval N gs ψ := by
      rw [QGateCode.eval_eq_unitaryEquiv, map_smul, ← QGateCode.eval_eq_unitaryEquiv]
    simp_rw [hlin, hsmul]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun junk' _ => ?_
    -- Stage 2: hadamardLayer (n + ka) hLen
    rw [eval_hadamardLayer_ket (by omega) _ (fun i =>
      (congrArg (mkFull k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
          (fun _ => false) (fun _ _ => false) (fun _ => false))
        (Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega))).trans
        (hFull_hC k' junk' (fun _ => false) (fun _ _ => false) (fun _ => false)
          (fun _ => false) (fun _ _ => false) (fun _ => false) i))]
    simp_rw [hlin, hsmul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun h' _ => congrArg _ ?_
    have hglueH : glue (blockEmb (n + ka) (by omega)) h'
        (mkFull k' junk' (fun _ => false) (fun _ _ => false)
          (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ => false)) =
        mkFull k' junk' h' (fun _ _ => false)
          (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ => false) := by
      funext r
      rw [glue_blockEmb_apply]
      by_cases hr : n + ka ≤ r.1 ∧ r.1 < n + ka + hLen
      · rw [dite_eq_left hr]
        convert (hFull_hC k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
          (fun _ _ => false) (fun _ => false) ⟨r.1 - (n + ka), by omega⟩).symm using 2
        exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right hr]
        -- Both sides agree outside `[n + ka, c2Off)`
        by_cases h0 : r.1 < n
        · rw [show r = ⟨r.1, by omega⟩ from rfl]
          trans k' ⟨r.1, h0⟩
          · exact hFull_k k' junk' _ _ _ _ _ _ ⟨r.1, h0⟩
          · exact (hFull_k k' junk' _ _ _ _ _ _ ⟨r.1, h0⟩).symm
        · by_cases h1 : r.1 < n + ka
          · trans junk' ⟨r.1 - n, by omega⟩
            · convert hFull_junk k' junk' _ _ _ _ _ _ ⟨r.1 - n, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
            · symm; convert hFull_junk k' junk' _ _ _ _ _ _ ⟨r.1 - n, by omega⟩ using 2
              exact Fin.ext (by dsimp; omega)
          · by_cases h2 : r.1 < cW
            · have hbpos : 0 < n + sa := by
                by_contra h0'; push Not at h0'; have hb0 : n + sa = 0 := by omega
                have h0m : t n * (n + sa) = 0 := by rw [hb0, mul_zero]
                dsimp only [cW, c2Off] at h2; omega
              trans false
              · convert hFull_c2 k' junk' _ (fun _ _ => false) _ _ _ _
                  ⟨(r.1 - c2Off) / (n + sa), (Nat.div_lt_iff_lt_mul hbpos).mpr
                    (by dsimp only [cW, c2Off] at h2 hr ⊢; omega)⟩
                  ⟨(r.1 - c2Off) % (n + sa), Nat.mod_lt _ hbpos⟩ using 2
                exact Fin.ext (by
                  have hdm := Nat.div_add_mod' (r.1 - c2Off) (n + sa)
                  dsimp only [c2Off] at hr hdm ⊢; omega)
              · symm; convert hFull_c2 k' junk' _ (fun _ _ => false) _ _ _ _
                  ⟨(r.1 - c2Off) / (n + sa), (Nat.div_lt_iff_lt_mul hbpos).mpr
                    (by dsimp only [cW, c2Off] at h2 hr ⊢; omega)⟩
                  ⟨(r.1 - c2Off) % (n + sa), Nat.mod_lt _ hbpos⟩ using 2
                exact Fin.ext (by
                  have hdm := Nat.div_add_mod' (r.1 - c2Off) (n + sa)
                  dsimp only [c2Off] at hr hdm ⊢; omega)
            · have hr' : r = Fin.natAdd cW ⟨r.1 - cW, by have := r.2; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hr']; dsimp only [mkFull, ivMkFull]; rw [splitBitsEquiv_symm_natAdd,
                splitBitsEquiv_symm_natAdd]
    rw [hglueH]
    -- Stage 3: copyLayer (n + ka) r1hOff hLen
    rw [eval_copyLayer_ket (by dsimp only [N, cW, c2Off]; omega)
      (by dsimp only [N, r1hOff, rW, cW, c2Off, hLen, sa]; omega)
      (Or.inl (by omega))]
    have hglueCopyH : glue (blockEmb (m := hLen) r1hOff
        (by dsimp only [N, r1hOff, rW]; omega))
        (fun i =>
          mkFull k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false)
            (blockEmb r1hOff (by dsimp only [N, r1hOff, rW]; omega) i) ^^
          mkFull k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false)
            (blockEmb (n + ka) (by omega) i))
        (mkFull k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
          (fun _ _ => false) (fun _ => false)) =
        mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false)
          (fun _ _ => false) (fun _ => false) := by
      funext r
      rw [glue_blockEmb_apply]
      by_cases hr : r1hOff ≤ r.1 ∧ r.1 < r1hOff + hLen
      · rw [dite_eq_left hr]
        have h1 : mkFull k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false)
            (blockEmb (m := hLen) r1hOff (by dsimp only [N, r1hOff, rW]; omega)
              ⟨r.1 - r1hOff, by omega⟩) = false := by
          convert hFull_hR k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false) ⟨r.1 - r1hOff, by omega⟩ using 2
          exact Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
        have h2 : mkFull k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false)
            (blockEmb (m := hLen) (n + ka) (by omega)
              ⟨r.1 - r1hOff, by omega⟩) = h' ⟨r.1 - r1hOff, by omega⟩ := by
          convert hFull_hC k' junk' h' (fun _ _ => false) (fun _ => false) (fun _ => false)
            (fun _ _ => false) (fun _ => false) ⟨r.1 - r1hOff, by omega⟩ using 2
          exact Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
        have h3 := hFull_hR k' junk' h' (fun _ _ => false) h' (fun _ => false)
          (fun _ _ => false) (fun _ => false) ⟨r.1 - r1hOff, by omega⟩
        rw [h1, h2, Bool.false_xor, ← h3]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right hr]
        by_cases hC : r.1 < cW
        · have hr' : r = Fin.castAdd rW ⟨r.1, hC⟩ := Fin.ext (by simp)
          rw [hr']; dsimp only [mkFull, ivMkFull]
          rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
        · by_cases h4 : r.1 < r2Off
          · trans false
            · convert hFull_y k' junk' h' _ _ (fun _ => false) _ _ ⟨r.1 - r1yOff, by
                dsimp only [r1hOff, r1yOff, r2Off] at hr hC h4 ⊢; omega⟩ using 2
              exact Fin.ext (by dsimp [r1hOff, r1yOff] at hr hC ⊢; omega)
            · symm; convert hFull_y k' junk' h' _ _ (fun _ => false) _ _ ⟨r.1 - r1yOff, by
                dsimp only [r1hOff, r1yOff, r2Off] at hr hC h4 ⊢; omega⟩ using 2
              exact Fin.ext (by dsimp [r1hOff, r1yOff] at hr hC ⊢; omega)
          · by_cases h5 : r.1 < r3Off
            · have hspos : 0 < s := by
                by_contra h0'; push Not at h0'; have hs0 : s = 0 := by omega
                have h0m : t n * s = 0 := by rw [hs0, mul_zero]
                dsimp only [r3Off, r2Off] at h5 h4; omega
              trans false
              · convert hFull_r2 k' junk' h' _ _ _ (fun _ _ => false) _
                  ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr
                    (by dsimp only [r3Off] at h5; omega)⟩
                  ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩ using 2
                exact Fin.ext (by have := Nat.div_add_mod' (r.1 - r2Off) s; dsimp; omega)
              · symm; convert hFull_r2 k' junk' h' _ _ _ (fun _ _ => false) _
                  ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr
                    (by dsimp only [r3Off] at h5; omega)⟩
                  ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩ using 2
                exact Fin.ext (by have := Nat.div_add_mod' (r.1 - r2Off) s; dsimp; omega)
            · trans false
              · convert hFull_r3 k' junk' h' _ _ _ _ (fun _ => false) ⟨r.1 - r3Off, by
                  have := r.2; dsimp only [N, r3Off, rW] at this h5 ⊢; omega⟩ using 2
                exact Fin.ext (by dsimp [r3Off]; omega)
              · symm; convert hFull_r3 k' junk' h' _ _ _ _ (fun _ => false) ⟨r.1 - r3Off, by
                  have := r.2; dsimp only [N, r3Off, rW] at this h5 ⊢; omega⟩ using 2
                exact Fin.ext (by dsimp [r3Off]; omega)
    rw [hglueCopyH]
    -- Stage 4: affineHashCircuit
    rw [eval_affineHashCircuit_ket (by dsimp only [N, cW, c2Off]; omega)
      (by dsimp only [N, cW, c2Off, hLen]; omega)
      (by dsimp only [N, cW, c2Off, hLen]; omega)
      (by dsimp only [N, r1yOff, rW, cW, c2Off, hLen, sa]; omega)
      (Or.inl (by omega))
      (Or.inr (by omega))
      (Or.inl (by omega))
      (Or.inl (by omega))]
    have hglueAff :
        glue (blockEmb (m := m n) r1yOff (by dsimp only [N, r1yOff, rW]; omega))
          (fun i => Fin.foldl n (fun acc j => acc ^^
            (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) ⟨n + ka + i.1 * n + j.1, by
                have := j.2; have : (i.1 + 1) * n ≤ m n * n := Nat.mul_le_mul_right n i.2
                nlinarith⟩ &&
             mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) ⟨0 + j.1, by omega⟩))
            (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (blockEmb r1yOff (by dsimp only [N, r1yOff, rW]; omega) i) ^^
             mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (blockEmb (n + ka + m n * n) (by omega) i)))
          (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
            (fun _ => false)) =
        mkFull k' junk' h' (fun _ _ => false) h' (flatAffineHash n (m n) h' k')
          (fun _ _ => false) (fun _ => false) := by
      funext r
      rw [glue_blockEmb_apply]
      by_cases hr : r1yOff ≤ r.1 ∧ r.1 < r1yOff + m n
      · rw [dite_eq_left hr]
        let idx : Fin (m n) := ⟨r.1 - r1yOff, by omega⟩
        have hy0 := hFull_y k' junk' h' (fun _ _ => false) h' (fun _ => false)
          (fun _ _ => false) (fun _ => false) idx
        have hb0 := hFull_hC k' junk' h' (fun _ _ => false) h' (fun _ => false)
          (fun _ _ => false) (fun _ => false) ⟨m n * n + idx.1, by omega⟩
        have hy1 := hFull_y k' junk' h' (fun _ _ => false) h' (flatAffineHash n (m n) h' k')
          (fun _ _ => false) (fun _ => false) idx
        have hrow (j : Fin n) :
            mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) ⟨n + ka + idx.1 * n + j.1, by
                have := j.2; have : (idx.1 + 1) * n ≤ m n * n := Nat.mul_le_mul_right n idx.2
                nlinarith⟩ =
              (hashSeedEquiv (m n) n h').1 idx j := by
          rw [hashSeedEquiv_fst_apply]
          convert hFull_hC k' junk' h' (fun _ _ => false) h' (fun _ => false)
            (fun _ _ => false) (fun _ => false) ⟨idx.1 * n + j.1, by
              have := j.2; have : (idx.1 + 1) * n ≤ m n * n := Nat.mul_le_mul_right n idx.2
              nlinarith⟩ using 2
          exact Fin.ext (by dsimp; omega)
        have hkbit (j : Fin n) :
            mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) ⟨0 + j.1, by omega⟩ = k' j := by
          convert hFull_k k' junk' h' (fun _ _ => false) h' (fun _ => false)
            (fun _ _ => false) (fun _ => false) j using 2
          exact Fin.ext (by simp)
        have hinit_b :
            (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (blockEmb r1yOff (by dsimp only [N, r1yOff, rW]; omega) idx) ^^
             mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
              (fun _ => false) (blockEmb (n + ka + m n * n) (by omega) idx)) =
            (hashSeedEquiv (m n) n h').2 idx := by
          have hy0' : mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false)
              (fun _ _ => false) (fun _ => false)
              (blockEmb r1yOff (by dsimp only [N, r1yOff, rW]; omega) idx) = false :=
            (congrArg (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false)
                (fun _ _ => false) (fun _ => false))
              (Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega))).trans hy0
          rw [hy0', Bool.false_xor, hashSeedEquiv_snd_apply]
          exact (congrArg (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false)
              (fun _ _ => false) (fun _ => false))
            (Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega))).trans hb0
        have hstep_fn :
            (fun acc (j : Fin n) => acc ^^
              (mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
                (fun _ => false) ⟨n + ka + idx.1 * n + j.1, by
                  have := j.2; have : (idx.1 + 1) * n ≤ m n * n := Nat.mul_le_mul_right n idx.2
                  nlinarith⟩ &&
               mkFull k' junk' h' (fun _ _ => false) h' (fun _ => false) (fun _ _ => false)
                (fun _ => false) ⟨0 + j.1, by omega⟩)) =
            (fun acc (j : Fin n) => acc ^^ ((hashSeedEquiv (m n) n h').1 idx j && k' j)) := by
          funext acc j; rw [hrow j, hkbit j]
        change Fin.foldl n _ _ = _
        rw [hstep_fn, hinit_b, finFoldl_xor_and_eq_dotProduct, ← flatAffineHash_apply, ← hy1]
        congr 1; exact Fin.ext (by dsimp [idx]; omega)
      · rw [dite_eq_right hr]
        by_cases hC : r.1 < cW
        · have hr' : r = Fin.castAdd rW ⟨r.1, hC⟩ := Fin.ext (by simp)
          rw [hr']; dsimp only [mkFull, ivMkFull]
          rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
        · by_cases h3 : r.1 < r1yOff
          · trans h' ⟨r.1 - r1hOff, by dsimp only [r1hOff, r1yOff] at hC h3 ⊢; omega⟩
            · convert hFull_hR k' junk' h' _ h' _ _ _ ⟨r.1 - r1hOff, by
                dsimp only [r1hOff, r1yOff] at hC h3 ⊢; omega⟩ using 2
              exact Fin.ext (by dsimp [r1hOff]; omega)
            · symm; convert hFull_hR k' junk' h' _ h' _ _ _ ⟨r.1 - r1hOff, by
                dsimp only [r1hOff, r1yOff] at hC h3 ⊢; omega⟩ using 2
              exact Fin.ext (by dsimp [r1hOff]; omega)
          · by_cases h5 : r.1 < r3Off
            · have hspos : 0 < s := by
                by_contra h0'; push Not at h0'; have hs0 : s = 0 := by omega
                have h0m : t n * s = 0 := by rw [hs0, mul_zero]
                dsimp only [r3Off, r2Off, r1yOff] at h5 hr h3; omega
              trans false
              · convert hFull_r2 k' junk' h' _ h' _ (fun _ _ => false) _
                  ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr
                    (by dsimp only [r3Off, r2Off] at h5 hr h3 ⊢; omega)⟩
                  ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩ using 2
                exact Fin.ext (by
                  have hdm := Nat.div_add_mod' (r.1 - r2Off) s
                  dsimp [r2Off] at hdm hr h3 ⊢; omega)
              · symm; convert hFull_r2 k' junk' h' _ h' _ (fun _ _ => false) _
                  ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr
                    (by dsimp only [r3Off, r2Off] at h5 hr h3 ⊢; omega)⟩
                  ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩ using 2
                exact Fin.ext (by
                  have hdm := Nat.div_add_mod' (r.1 - r2Off) s
                  dsimp [r2Off] at hdm hr h3 ⊢; omega)
            · trans false
              · convert hFull_r3 k' junk' h' _ h' _ _ (fun _ => false) ⟨r.1 - r3Off, by
                  have := r.2; dsimp only [N, r3Off, rW] at this h5 ⊢; omega⟩ using 2
                exact Fin.ext (by dsimp [r3Off]; omega)
              · symm; convert hFull_r3 k' junk' h' _ h' _ _ (fun _ => false) ⟨r.1 - r3Off, by
                  have := r.2; dsimp only [N, r3Off, rW] at this h5 ⊢; omega⟩ using 2
                exact Fin.ext (by dsimp [r3Off]; omega)
    rw [hglueAff]

/-- Exact pure-state amplitudes of `ivCommit G m t hm ht` (`main.tex:1415–1425`). -/
theorem ivCommit_commitPure_apply (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (bit : Bool) (n : ℕ)
    (k : Fin n → Bool) (junk : Fin (G.keyAnc n) → Bool)
    (h : Fin (m n * n + m n) → Bool)
    (c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool)
    (hR : Fin (m n * n + m n) → Bool) (y : Fin (m n) → Bool)
    (r2 : Fin (t n) → Fin (G.stateWires n) → Bool) (r3 : Fin n → Bool) :
    ((ivCommit G m t hm ht).commitPure bit n).ofLp
        ((splitBitsEquiv ((ivCommit G m t hm ht).cWires n)
          ((ivCommit G m t hm ht).rWires n)).symm
          ((ivCommitCEquiv n (G.keyAnc n) (m n) (t n) (G.stateAnc n)).symm ((k, junk), h, c2),
           (ivCommitREquiv n (m n) (t n) (G.stateWires n)).symm (hR, y, r2, r3))) =
      if hR = h ∧ y = flatAffineHash n (m n) h k ∧ r3 = (if bit then k else fun _ => false) then
        (G.keyGenPure n).ofLp ((splitBitsEquiv n (G.keyAnc n)).symm (k, junk)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m n * n + m n) *
          ∏ j : Fin (t n),
            (G.stateGenPure n k).ofLp
              ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2 j, c2 j))
      else 0 := by
  let ka := G.keyAnc n
  let s := G.stateWires n
  let sa := G.stateAnc n
  let b := n + sa
  let hLen := m n * n + m n
  let c2Off := (n + ka) + hLen
  let cW := c2Off + t n * (n + sa)
  let r1hOff := cW
  let r1yOff := cW + hLen
  let r2Off := cW + hLen + m n
  let r3Off := cW + hLen + m n + t n * s
  let rW := hLen + m n + t n * s + n
  let N := cW + rW
  let mkFull := ivMkFull n ka (m n) (t n) s sa
  have hFull_k := @ivMkFull_k n ka (m n) (t n) s sa
  have hFull_junk := @ivMkFull_junk n ka (m n) (t n) s sa
  have hFull_hC := @ivMkFull_hC n ka (m n) (t n) s sa
  have hFull_c2 := @ivMkFull_c2 n ka (m n) (t n) s sa
  have hFull_hR := @ivMkFull_hR n ka (m n) (t n) s sa
  have hFull_y := @ivMkFull_y n ka (m n) (t n) s sa
  have hFull_r2 := @ivMkFull_r2 n ka (m n) (t n) s sa
  have hFull_r3 := @ivMkFull_r3 n ka (m n) (t n) s sa
  have hstate : (ivCommit G m t hm ht).commitPure bit n =
      ∑ k' : Fin n → Bool, ∑ junk' : Fin ka → Bool, ∑ h' : Fin hLen → Bool,
        ∑ c2' : Fin (t n) → Fin b → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
          ((G.keyGenPure n).ofLp ((splitBitsEquiv n ka).symm (k', junk')) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hLen *
            ∏ j : Fin (t n), (G.stateGenPure n k').ofLp ((splitBitsEquiv s b).symm (r2' j,
              c2' j))) •
          ket (mkFull k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (if bit then k' else fun _ => false)) := by
    have hinit : (ivCommit G m t hm ht).commitPure bit n =
        QGateCode.eval N (ivCommitGates G m t bit n) (ket fun _ => false) := by
      ext r
      rw [CanonicalBitCommitment.commitPure_apply, UniformQPTCircuit.evalState_eq]
      dsimp only [ivCommit, ivCommitCircuit, finCongr]
      rfl
    rw [hinit]
    simp only [ivCommitGates, QGateCode.eval_append]
    rw [ivCommit_eval_stages1to4 G m t n]
    have hlin {ι : Type} (S : Finset ι) (gs : List QGateCode) (f : ι → Qubits N) :
        QGateCode.eval N gs (∑ x ∈ S, f x) = ∑ x ∈ S, QGateCode.eval N gs (f x) := by
      rw [QGateCode.eval_eq_unitaryEquiv, map_sum]; simp only [← QGateCode.eval_eq_unitaryEquiv]
    have hsmul (gs : List QGateCode) (c : ℂ) (ψ : Qubits N) :
        QGateCode.eval N gs (c • ψ) = c • QGateCode.eval N gs ψ := by
      rw [QGateCode.eval_eq_unitaryEquiv, map_smul, ← QGateCode.eval_eq_unitaryEquiv]
    simp_rw [hlin, hsmul]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun junk' _ =>
      Finset.sum_congr rfl fun h' _ => ?_
    -- Stage 5: t n copies of G.stateGen
    rw [eval_ivCommit_copies G m t n k' _
      (fun i => hFull_k k' junk' h' _ h' _ _ _ i)
      (fun j w => hFull_c2 k' junk' h' (fun _ _ => false) h' _ _ _ j w)
      (fun j w => hFull_r2 k' junk' h' _ h' _ (fun _ _ => false) _ j w)]
    -- Stage 6: conditional copyLayer 0 r3Off n
    rw [hlin]
    simp_rw [hsmul, Finset.smul_sum, smul_smul]
    let eSB : (Fin (t n) → Fin (s + b) → Bool) ≃
        (Fin (t n) → Fin b → Bool) × (Fin (t n) → Fin s → Bool) :=
      (Equiv.piCongrRight fun _ => (splitBitsEquiv s b).trans (Equiv.prodComm _ _)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    rw [← eSB.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c2' _ => Finset.sum_congr rfl fun r2' _ => ?_
    have hbase :
        (fun r : Fin N =>
          if hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b then
            have hbpos : 0 < b := by
              by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
              have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
            eSB.symm (c2', r2') ⟨(r.1 - c2Off) / b, (Nat.div_lt_iff_lt_mul hbpos).mpr (by omega)⟩
              ⟨s + (r.1 - c2Off) % b, by have := Nat.mod_lt (r.1 - c2Off) hbpos; omega⟩
          else if hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s then
            have hspos : 0 < s := by
              by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
              have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
            eSB.symm (c2', r2') ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr (by omega)⟩
              ⟨(r.1 - r2Off) % s, by have := Nat.mod_lt (r.1 - r2Off) hspos; omega⟩
          else mkFull k' junk' h' (fun _ _ => false) h' (flatAffineHash n (m n) h' k')
            (fun _ _ => false) (fun _ => false) r) =
        mkFull k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2' (fun _ => false) := by
      funext r
      by_cases hrC : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * b
      · rw [dite_eq_left hrC]
        have hbpos : 0 < b := by
          by_contra h0; push Not at h0; have hb0 : b = 0 := by omega
          have h0' : c2Off ≤ r.1 ∧ r.1 < c2Off + t n * 0 := hb0 ▸ hrC; omega
        let j : Fin (t n) := ⟨(r.1 - c2Off) / b, (Nat.div_lt_iff_lt_mul hbpos).mpr (by omega)⟩
        let w : Fin b := ⟨(r.1 - c2Off) % b, Nat.mod_lt _ hbpos⟩
        have hL : eSB.symm (c2', r2') j ⟨s + w.1, by omega⟩ = c2' j w := by
          have hw' : (⟨s + w.1, by omega⟩ : Fin (s + b)) = Fin.natAdd s w := Fin.ext (by simp)
          change (splitBitsEquiv s b).symm (r2' j, c2' j) _ = c2' j w
          rw [hw', splitBitsEquiv_symm_natAdd]
        rw [hL]
        symm; convert hFull_c2 k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
          (fun _ => false) j w using 2
        exact Fin.ext (by
          have hdm := Nat.div_add_mod' (r.1 - c2Off) b; dsimp [j, w, b, c2Off] at hdm ⊢; omega)
      · rw [dite_eq_right hrC]
        by_cases hrR : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * s
        · rw [dite_eq_left hrR]
          have hspos : 0 < s := by
            by_contra h0; push Not at h0; have hs0 : s = 0 := by omega
            have h0' : r2Off ≤ r.1 ∧ r.1 < r2Off + t n * 0 := hs0 ▸ hrR; omega
          let j : Fin (t n) := ⟨(r.1 - r2Off) / s, (Nat.div_lt_iff_lt_mul hspos).mpr (by omega)⟩
          let w : Fin s := ⟨(r.1 - r2Off) % s, Nat.mod_lt _ hspos⟩
          have hL : eSB.symm (c2', r2') j ⟨w.1, by omega⟩ = r2' j w := by
            have hw' : (⟨w.1, by omega⟩ : Fin (s + b)) = Fin.castAdd b w := Fin.ext (by simp)
            change (splitBitsEquiv s b).symm (r2' j, c2' j) _ = r2' j w
            rw [hw', splitBitsEquiv_symm_castAdd]
          rw [hL]
          symm; convert hFull_r2 k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (fun _ => false) j w using 2
          exact Fin.ext (by have := Nat.div_add_mod' (r.1 - r2Off) s; dsimp [j, w]; omega)
        · rw [dite_eq_right hrR]
          by_cases h0 : r.1 < n
          · trans k' ⟨r.1, h0⟩
            · exact hFull_k k' junk' h' _ h' _ _ _ ⟨r.1, h0⟩
            · exact (hFull_k k' junk' h' _ h' _ _ _ ⟨r.1, h0⟩).symm
          · by_cases h1 : r.1 < n + ka
            · trans junk' ⟨r.1 - n, by omega⟩
              · convert hFull_junk k' junk' h' _ h' _ _ _ ⟨r.1 - n, by omega⟩ using 2
                exact Fin.ext (by dsimp; omega)
              · symm; convert hFull_junk k' junk' h' _ h' _ _ _ ⟨r.1 - n, by omega⟩ using 2
                exact Fin.ext (by dsimp; omega)
            · by_cases h2 : r.1 < c2Off
              · trans h' ⟨r.1 - (n + ka), by dsimp only [c2Off] at h2; omega⟩
                · convert hFull_hC k' junk' h' _ h' _ _ _ ⟨r.1 - (n + ka), by
                    dsimp only [c2Off] at h2; omega⟩ using 2
                  exact Fin.ext (by dsimp; omega)
                · symm; convert hFull_hC k' junk' h' _ h' _ _ _ ⟨r.1 - (n + ka), by
                    dsimp only [c2Off] at h2; omega⟩ using 2
                  exact Fin.ext (by dsimp; omega)
              · by_cases h3 : r.1 < r1yOff
                · trans h' ⟨r.1 - r1hOff,
                    by dsimp only [r1hOff, r1yOff, cW, b] at hrC h2 h3 ⊢; omega⟩
                  · convert hFull_hR k' junk' h' _ h' _ _ _ ⟨r.1 - r1hOff, by
                      dsimp only [r1hOff, r1yOff, cW, b] at hrC h2 h3 ⊢; omega⟩ using 2
                    exact Fin.ext (by dsimp [r1hOff, cW, b] at hrC h2 ⊢; omega)
                  · symm; convert hFull_hR k' junk' h' _ h' _ _ _ ⟨r.1 - r1hOff, by
                      dsimp only [r1hOff, r1yOff, cW, b] at hrC h2 h3 ⊢; omega⟩ using 2
                    exact Fin.ext (by dsimp [r1hOff, cW, b] at hrC h2 ⊢; omega)
                · by_cases h4 : r.1 < r2Off
                  · trans flatAffineHash n (m n) h' k' ⟨r.1 - r1yOff, by
                      dsimp only [r1yOff, r2Off] at h3 h4 ⊢; omega⟩
                    · convert hFull_y k' junk' h' _ h' _ _ _ ⟨r.1 - r1yOff, by
                        dsimp only [r1yOff, r2Off] at h3 h4 ⊢; omega⟩ using 2
                      exact Fin.ext (by dsimp [r1yOff]; omega)
                    · symm; convert hFull_y k' junk' h' _ h' _ _ _ ⟨r.1 - r1yOff, by
                        dsimp only [r1yOff, r2Off] at h3 h4 ⊢; omega⟩ using 2
                      exact Fin.ext (by dsimp [r1yOff]; omega)
                  · trans false
                    · convert hFull_r3 k' junk' h' _ h' _ _ (fun _ => false) ⟨r.1 - r3Off, by
                        have := r.2; dsimp only [N, r3Off, r2Off,
                          rW] at this hrR h4 ⊢; omega⟩ using 2
                      exact Fin.ext (by dsimp [r3Off, r2Off] at hrR h4 ⊢; omega)
                    · symm; convert hFull_r3 k' junk' h' _ h' _ _ (fun _ => false) ⟨r.1 - r3Off, by
                        have := r.2; dsimp only [N, r3Off, r2Off,
                          rW] at this hrR h4 ⊢; omega⟩ using 2
                      exact Fin.ext (by dsimp [r3Off, r2Off] at hrR h4 ⊢; omega)
    rw [hbase]
    congr 1
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, QGateCode.eval_nil]
    · simp only [↓reduceIte]
      rw [eval_copyLayer_ket (by dsimp only [N, cW, c2Off]; omega)
        (by dsimp only [N, rW, cW, c2Off, hLen, sa, s]; omega) (Or.inl (by omega))]
      congr 1; funext r
      rw [glue_blockEmb_apply]
      by_cases hr : r3Off ≤ r.1 ∧ r.1 < r3Off + n
      · rw [dite_eq_left hr]
        have h1 : mkFull k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (fun _ => false)
            (blockEmb (m := n) r3Off (by dsimp only [N, r3Off, rW]; omega)
              ⟨r.1 - r3Off, by omega⟩) = false := by
          convert hFull_r3 k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (fun _ => false) ⟨r.1 - r3Off, by omega⟩ using 2
          exact Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega)
        have h2 : mkFull k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (fun _ => false)
            (blockEmb (m := n) 0 (by omega)
              ⟨r.1 - r3Off, by omega⟩) = k' ⟨r.1 - r3Off, by omega⟩ := by
          convert hFull_k k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
            (fun _ => false) ⟨r.1 - r3Off, by omega⟩ using 2
          exact Fin.ext (by rw [blockEmb_apply_val]; rfl)
        have h3 := hFull_r3 k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2' k'
          ⟨r.1 - r3Off, by omega⟩
        rw [h1, h2, Bool.false_xor, ← h3]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right hr]
        by_cases hC : r.1 < cW
        · have hr' : r = Fin.castAdd rW ⟨r.1, hC⟩ := Fin.ext (by simp)
          rw [hr']; dsimp only [mkFull, ivMkFull]
          rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
        · have hrR : r.1 - cW < hLen + m n + t n * s := by
            have := r.2; dsimp only [r3Off] at hr; omega
          have hr' : r = Fin.natAdd cW (Fin.castAdd n ⟨r.1 - cW, hrR⟩) :=
            Fin.ext (by dsimp; omega)
          rw [hr']; dsimp only [mkFull, ivMkFull, ivCommitREquiv, cW, c2Off, hLen, rW]
          simp only [Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
            Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply,
            splitBitsEquiv_symm_natAdd, splitBitsEquiv_symm_castAdd]
  -- Extract the coordinate at `mkFull k junk h c2 hR y r2 r3`
  change ((ivCommit G m t hm ht).commitPure bit n).ofLp (mkFull k junk h c2 hR y r2 r3) = _
  rw [hstate]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hInj (k' : Fin n → Bool) (junk' : Fin ka → Bool) (h' : Fin hLen → Bool)
      (c2' : Fin (t n) → Fin b → Bool) (r2' : Fin (t n) → Fin s → Bool) :
      mkFull k junk h c2 hR y r2 r3 =
        mkFull k' junk' h' c2' h' (flatAffineHash n (m n) h' k') r2'
          (if bit then k' else fun _ => false) ↔
      (k' = k ∧ junk' = junk ∧ h' = h ∧ c2' = c2 ∧ r2' = r2) ∧
        (hR = h ∧ y = flatAffineHash n (m n) h k ∧ r3 = (if bit then k else fun _ => false)) := by
    constructor
    · intro heq
      have hsub : ((ivCommitCEquiv n ka (m n) (t n) sa).symm ((k, junk), h, c2),
            (ivCommitREquiv n (m n) (t n) s).symm (hR, y, r2, r3)) =
          ((ivCommitCEquiv n ka (m n) (t n) sa).symm ((k', junk'), h', c2'),
            (ivCommitREquiv n (m n) (t n) s).symm
              (h', flatAffineHash n (m n) h' k', r2', if bit then k' else fun _ => false)) :=
        (splitBitsEquiv cW rW).symm.injective heq
      have hCeq := (ivCommitCEquiv n ka (m n) (t n) sa).symm.injective (Prod.mk.inj hsub).1
      have hReq := (ivCommitREquiv n (m n) (t n) s).symm.injective (Prod.mk.inj hsub).2
      have hk1 : k = k' := (Prod.mk.inj (Prod.mk.inj hCeq).1).1
      have hj1 : junk = junk' := (Prod.mk.inj (Prod.mk.inj hCeq).1).2
      have hh1 : h = h' := (Prod.mk.inj (Prod.mk.inj hCeq).2).1
      have hc1 : c2 = c2' := (Prod.mk.inj (Prod.mk.inj hCeq).2).2
      have hhR1 : hR = h' := (Prod.mk.inj hReq).1
      have hy1 : y = flatAffineHash n (m n) h' k' := (Prod.mk.inj (Prod.mk.inj hReq).2).1
      have hr21 : r2 = r2' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hReq).2).2).1
      have hr31 : r3 = (if bit then k' else fun _ => false) :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hReq).2).2).2
      subst hk1 hj1 hh1 hc1 hr21
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hhR1, hy1, hr31⟩
    · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hhR, hy, hr3⟩
      rw [hhR, hy, hr3]
  rw [Finset.sum_eq_single k
    (fun k' _ hk' => Finset.sum_eq_zero fun junk' _ => Finset.sum_eq_zero fun h' _ =>
      Finset.sum_eq_zero fun c2' _ => Finset.sum_eq_zero fun r2' _ =>
        ite_eq_right fun heq => hk' ((hInj k' junk' h' c2' r2').mp heq).1.1)
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single junk
    (fun junk' _ hj' => Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun c2' _ =>
      Finset.sum_eq_zero fun r2' _ =>
        ite_eq_right fun heq => hj' ((hInj k junk' h' c2' r2').mp heq).1.2.1)
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single h
    (fun h' _ hh' => Finset.sum_eq_zero fun c2' _ => Finset.sum_eq_zero fun r2' _ =>
      ite_eq_right fun heq => hh' ((hInj k junk h' c2' r2').mp heq).1.2.2.1)
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single c2
    (fun c2' _ hc' => Finset.sum_eq_zero fun r2' _ =>
      ite_eq_right fun heq => hc' ((hInj k junk h c2' r2').mp heq).1.2.2.2.1)
    (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single r2
    (fun r2' _ hr' => ite_eq_right fun heq => hr' ((hInj k junk h c2 r2').mp heq).1.2.2.2.2)
    (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hcond : hR = h ∧ y = flatAffineHash n (m n) h k ∧
    r3 = (if bit then k else fun _ => false)
  · rw [ite_eq_left hcond,
      ite_eq_left ((hInj k junk h c2 r2).mpr ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hcond⟩)]
  · rw [ite_eq_right hcond, ite_eq_right fun heq => hcond ((hInj k junk h c2 r2).mp heq).2]

end Papers.arxiv_2404_13699
