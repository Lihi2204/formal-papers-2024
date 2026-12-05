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

public import Papers.arxiv_2404_13699.IVOWSGCommit
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Key-Recovery Reduction Adversary for Computational Binding

This helper module constructs the non-uniform QPT key-recovery adversary `bindToKeyAdversary`
used in the computational-binding proof of Theorem 3 (`main.tex:1479–1508` of Malavolta, Morimae,
Walter, and Yamakawa, *"Exponential Quantum One-Wayness and EFI Pairs"*, `arXiv:2404.13699`) and
establishes its exact output probability formula `bindToKeyAdversary_outputProb`.

## Main definitions

* `Papers.arxiv_2404_13699.bindToKeyRZEquiv`
* `Papers.arxiv_2404_13699.bindToKeyAmpOut`
* `Papers.arxiv_2404_13699.bindToKeyAdversary`

## Main results

* `Papers.arxiv_2404_13699.bindToKeyAdversary_outputProb`
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder

/-! ### Wire Map and Packing Equivalences -/

/-- Wire map embedding `(R, Z) = (h_R, y, R_2, R_3, Z)` of size `(hLen + mLen + r2Len + n) + z`
into the key adversary's workspace `(R_2, Z, pad[n], (h_anc, y_anc), h_R, y, R_3)`, leaving
`pad` and `(h_anc, y_anc)` untouched so `(h_R, y)` is a classical uniform mixture. -/
private def bindToKeyWireMap (hLen mLen r2Len n z w : ℕ) : ℕ :=
  let hOff := r2Len + z + n + (hLen + mLen)
  let yOff := hOff + hLen
  let r3Off := yOff + mLen
  let rW := hLen + mLen + r2Len + n
  if w < hLen then hOff + w
  else if w < hLen + mLen then yOff + (w - hLen)
  else if w < hLen + mLen + r2Len then w - (hLen + mLen)
  else if w < rW then r3Off + (w - (hLen + mLen + r2Len))
  else r2Len + (w - rW)

private lemma bindToKeyWireMap_lt {hLen mLen r2Len n z w : ℕ}
    (hw : w < (hLen + mLen + r2Len + n) + z) :
    bindToKeyWireMap hLen mLen r2Len n z w <
      r2Len + (z + (n + (hLen + mLen) + hLen + mLen + n)) := by
  dsimp only [bindToKeyWireMap]
  split_ifs <;> omega

private lemma bindToKeyWireMap_inj {hLen mLen r2Len n z w₁ w₂ : ℕ}
    (hw₁ : w₁ < (hLen + mLen + r2Len + n) + z)
    (hw₂ : w₂ < (hLen + mLen + r2Len + n) + z)
    (heq : bindToKeyWireMap hLen mLen r2Len n z w₁ =
      bindToKeyWireMap hLen mLen r2Len n z w₂) : w₁ = w₂ := by
  dsimp only [bindToKeyWireMap] at heq
  split_ifs at heq <;> omega

private def bindToKeyEmb (hLen mLen r2Len n z : ℕ) :
    Fin ((hLen + mLen + r2Len + n) + z) ↪
      Fin (r2Len + (z + (n + (hLen + mLen) + hLen + mLen + n))) where
  toFun w := ⟨bindToKeyWireMap hLen mLen r2Len n z w.1, bindToKeyWireMap_lt w.2⟩
  inj' w₁ w₂ h := Fin.ext (bindToKeyWireMap_inj w₁.2 w₂.2 (congrArg Fin.val h))

private lemma bindToKeyEmb_val (hLen mLen r2Len n z : ℕ)
    (w : Fin ((hLen + mLen + r2Len + n) + z)) :
    (bindToKeyEmb hLen mLen r2Len n z w).1 = bindToKeyWireMap hLen mLen r2Len n z w.1 := rfl

/-- Register equivalence packing `((h_R, y, R_2, R_3), Z)` into the domain of the binding
adversary's unitary `U_{R, Z}`. -/
abbrev bindToKeyRZEquiv (n ml t s z : ℕ) :
    ((Fin (ml * n + ml) → Bool) × (Fin ml → Bool) × (Fin t → Fin s → Bool) × (Fin n → Bool)) ×
      (Fin z → Bool) ≃
    (Fin (((ml * n + ml) + ml + t * s + n) + z) → Bool) :=
  (Equiv.prodCongr (ivCommitREquiv n ml t s).symm (Equiv.refl _)).trans
    (splitBitsEquiv ((ml * n + ml) + ml + t * s + n) z).symm

/-- Output amplitude of `U_{R, Z}` applied to `|h, y⟩_{R_1} |Φ_k^{⊗t}⟩_{C_2, R_2} |0⟩_{R_3} |τ⟩_Z`
at slice `c2` and output basis configuration `(hR', y', r2', r3', z')`. -/
noncomputable abbrev bindToKeyAmpOut (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (n : ℕ)
    (k : Fin n → Bool) (h : Fin (m n * n + m n) → Bool) (y : Fin (m n) → Bool)
    (c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool)
    (hR' : Fin (m n * n + m n) → Bool) (y' : Fin (m n) → Bool)
    (r2' : Fin (t n) → Fin (G.stateWires n) → Bool)
    (r3' : Fin n → Bool) (z' : Fin (B.zWires n) → Bool) : ℂ :=
  ∑ r2 : Fin (t n) → Fin (G.stateWires n) → Bool, ∑ z0 : Fin (B.zWires n) → Bool,
    (B.unitary n).1
        (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n) ((hR', y', r2', r3'), z'))
        (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n)
          ((h, y, r2, fun _ => false), z0)) *
      (∏ j : Fin (t n), (G.stateGenPure n k).ofLp
        ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2 j, c2 j))) *
      (τ n).ofLp z0

theorem bindToKeyAmpOut_eq (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (n : ℕ)
    (k : Fin n → Bool) (h : Fin (m n * n + m n) → Bool) (y : Fin (m n) → Bool)
    (c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool)
    (hR' : Fin (m n * n + m n) → Bool) (y' : Fin (m n) → Bool)
    (r2' : Fin (t n) → Fin (G.stateWires n) → Bool)
    (r3' : Fin n → Bool) (z' : Fin (B.zWires n) → Bool) :
    bindToKeyAmpOut G m t hm ht B τ n k h y c2 hR' y' r2' r3' z' =
      ∑ r2 : Fin (t n) → Fin (G.stateWires n) → Bool, ∑ z0 : Fin (B.zWires n) → Bool,
        (B.unitary n).1
            (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n)
              ((hR', y', r2', r3'), z'))
            (bindToKeyRZEquiv n (m n) (t n) (G.stateWires n) (B.zWires n)
              ((h, y, r2, fun _ => false), z0)) *
          (∏ j : Fin (t n), (G.stateGenPure n k).ofLp
            ((splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm (r2 j, c2 j))) *
          (τ n).ofLp z0 := rfl

/-- Non-uniform QPT key-recovery adversary `A` built from a binding adversary `B` and advice
state `τ` (`main.tex:1479–1489`). -/
noncomputable def bindToKeyAdversary (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (hτ_norm : ∀ n, ‖τ n‖ = 1) :
    NonUniformQPTKeyAdversary (fun n => t n * G.stateWires n) id where
  adviceWires := B.zWires
  ancWires := fun n =>
    let hl := m n * n + m n
    n + (hl + m n) + hl + m n + n
  adviceWires_poly := B.zWires_poly
  ancWires_poly := by
    have h1 : PolynomiallyBounded m := hm.polynomiallyBounded
    have h3 : PolynomiallyBounded (fun n => m n * n + m n) :=
      (h1.mul PolynomiallyBounded.id).add h1
    exact ((((PolynomiallyBounded.id.add (h3.add h1)).add h3).add h1).add
      PolynomiallyBounded.id)
  gates := fun n =>
    let r2 := t n * G.stateWires n
    let z := B.zWires n
    let hl := m n * n + m n
    let ml := m n
    let hAncOff := r2 + z + n
    let hOff := hAncOff + (hl + ml)
    let r3Off := hOff + hl + ml
    hadamardLayer hAncOff (hl + ml) ++
      copyLayer hAncOff hOff (hl + ml) ++
      (B.gates n).map (QGateCode.mapWires (bindToKeyWireMap hl ml r2 n z)) ++
      swapLayer 0 r3Off n
  gates_poly := by
    have hm_p : PolynomiallyBounded m := hm.polynomiallyBounded
    have hl_p : PolynomiallyBounded (fun n => m n * n + m n) :=
      (hm_p.mul PolynomiallyBounded.id).add hm_p
    have hbound : PolynomiallyBounded
        (fun n => 2 * ((m n * n + m n) + m n) + (B.gates n).length + 3 * n) :=
      (((PolynomiallyBounded.const 2).mul (hl_p.add hm_p)).add B.gates_poly).add
        ((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id)
    exact hbound.mono (Filter.Eventually.of_forall fun n => by
      dsimp only
      simp only [List.length_append, List.length_map, length_hadamardLayer, length_copyLayer,
        length_swapLayer]
      omega)
  wellFormed := fun n g hg => by
    let r2 := t n * G.stateWires n
    let z := B.zWires n
    let hl := m n * n + m n
    let ml := m n
    let hAncOff := r2 + z + n
    let hOff := hAncOff + (hl + ml)
    let r3Off := hOff + hl + ml
    let N := r2 + (z + (n + (hl + ml) + hl + ml + n))
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact wellFormed_hadamardLayer (N := N) (by dsimp only [N, hAncOff]; omega) g hg
    · exact wellFormed_copyLayer (N := N) (by dsimp only [N, hAncOff]; omega)
        (by dsimp only [N, hOff, hAncOff]; omega) (Or.inl (by omega)) g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact QGateCode.wellFormed_mapWires
        (fun _ hw => bindToKeyWireMap_lt hw)
        (fun _ hw1 _ hw2 heq => bindToKeyWireMap_inj hw1 hw2 heq)
        (B.wellFormed n g' hg')
    · exact wellFormed_swapLayer (N := N) (by dsimp only [N, r3Off, hOff, hAncOff]; omega)
        (by dsimp only [N, r3Off, hOff, hAncOff]; omega) (Or.inl (by omega)) g hg
  advice := τ
  norm_advice := hτ_norm
  out_le := fun n => by dsimp only [id]; omega

/-! ### Workspace Packing Helpers -/

section WorkspacePacking

private abbrev btkPackWS (n ml t s z : ℕ)
    (r2' : Fin t → Fin s → Bool) (z' : Fin z → Bool) (pad' : Fin n → Bool)
    (hyA : (Fin (ml * n + ml) → Bool) × (Fin ml → Bool))
    (hR' : Fin (ml * n + ml) → Bool) (y' : Fin ml → Bool) (r3' : Fin n → Bool) :
    Fin (t * s + (z + (n + ((ml * n + ml) + ml) + (ml * n + ml) + ml + n))) → Bool :=
  let hl := ml * n + ml
  let r2l := t * s
  let hAncOff := r2l + z + n
  let hOff := hAncOff + (hl + ml)
  let yOff := hOff + hl
  let r3Off := yOff + ml
  fun r =>
    if h1 : r.1 < r2l then (tensorBitsEquiv s t).symm r2' ⟨r.1, h1⟩
    else if h2 : r.1 < r2l + z then z' ⟨r.1 - r2l, by omega⟩
    else if h3 : r.1 < hAncOff then pad' ⟨r.1 - (r2l + z), by dsimp only [hAncOff] at h3; omega⟩
    else if h4 : r.1 < hAncOff + hl then hyA.1 ⟨r.1 - hAncOff, by omega⟩
    else if h5 : r.1 < hOff then hyA.2 ⟨r.1 - (hAncOff + hl), by dsimp only [hOff] at h5; omega⟩
    else if h6 : r.1 < yOff then hR' ⟨r.1 - hOff, by dsimp only [yOff, hOff] at h5 h6; omega⟩
    else if h7 : r.1 < r3Off then y' ⟨r.1 - yOff, by dsimp only [r3Off, yOff] at h6 h7; omega⟩
    else r3' ⟨r.1 - r3Off, by
      have := r.2; dsimp only [r3Off, yOff, hOff, hAncOff, hl, r2l] at this h7 ⊢; omega⟩

private abbrev btkUnpackWS (n ml t s z : ℕ)
    (x : Fin (t * s + (z + (n + ((ml * n + ml) + ml) + (ml * n + ml) + ml + n))) → Bool) :
    (Fin t → Fin s → Bool) × (Fin z → Bool) × (Fin n → Bool) ×
      ((Fin (ml * n + ml) → Bool) × (Fin ml → Bool)) ×
      (Fin (ml * n + ml) → Bool) × (Fin ml → Bool) × (Fin n → Bool) :=
  let hl := ml * n + ml
  let r2l := t * s
  let hAncOff := r2l + z + n
  let hOff := hAncOff + (hl + ml)
  let yOff := hOff + hl
  let r3Off := yOff + ml
  (tensorBitsEquiv s t fun i => x ⟨i.1, by omega⟩,
   fun i => x ⟨r2l + i.1, by omega⟩,
   fun i => x ⟨r2l + z + i.1, by omega⟩,
   (fun i => x ⟨hAncOff + i.1, by dsimp only [hAncOff]; omega⟩,
    fun i => x ⟨hAncOff + hl + i.1, by dsimp only [hAncOff]; omega⟩),
   fun i => x ⟨hOff + i.1, by dsimp only [hOff, hAncOff]; omega⟩,
   fun i => x ⟨yOff + i.1, by dsimp only [yOff, hOff, hAncOff]; omega⟩,
   fun i => x ⟨r3Off + i.1, by dsimp only [r3Off, yOff, hOff, hAncOff]; omega⟩)

private def btkPackEquiv (n ml t s z : ℕ) :
    (Fin (t * s + (z + (n + ((ml * n + ml) + ml) + (ml * n + ml) + ml + n))) → Bool) ≃
      (Fin t → Fin s → Bool) × (Fin z → Bool) × (Fin n → Bool) ×
        ((Fin (ml * n + ml) → Bool) × (Fin ml → Bool)) ×
        (Fin (ml * n + ml) → Bool) × (Fin ml → Bool) × (Fin n → Bool) where
  toFun := btkUnpackWS n ml t s z
  invFun p := btkPackWS n ml t s z p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
    p.2.2.2.2.2.2
  left_inv x := by
    funext r
    dsimp only [btkPackWS, btkUnpackWS]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rw [Equiv.symm_apply_apply]
    all_goals (congr 1; exact Fin.ext (by dsimp; omega))
  right_inv := fun ⟨r2', z', pad', ⟨hA, yA⟩, hR', y', r3'⟩ => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_)
      (Prod.ext ?_ (Prod.ext ?_ ?_)))))
    · apply (tensorBitsEquiv s t).symm.injective
      rw [Equiv.symm_apply_apply]; funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_left i.2]
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
    · funext i; dsimp only [btkPackWS, btkUnpackWS]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

private lemma btkPackWS_r3 (n ml t s z : ℕ)
    (r2' : Fin t → Fin s → Bool) (z' : Fin z → Bool) (pad' : Fin n → Bool)
    (hyA : (Fin (ml * n + ml) → Bool) × (Fin ml → Bool))
    (hR' : Fin (ml * n + ml) → Bool) (y' : Fin ml → Bool) (r3' : Fin n → Bool) (i : Fin n) :
    btkPackWS n ml t s z r2' z' pad' hyA hR' y' r3'
      ⟨t * s + z + n + ((ml * n + ml) + ml) + (ml * n + ml) + ml + i.1, by omega⟩ = r3' i := by
  dsimp only [btkPackWS]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma btkPackWS_comp (n ml t s z : ℕ)
    (r2' : Fin t → Fin s → Bool) (z' : Fin z → Bool) (pad' : Fin n → Bool)
    (hyA : (Fin (ml * n + ml) → Bool) × (Fin ml → Bool))
    (hR' : Fin (ml * n + ml) → Bool) (y' : Fin ml → Bool) (r3' : Fin n → Bool) :
    btkPackWS n ml t s z r2' z' pad' hyA hR' y' r3' ∘
        bindToKeyEmb (ml * n + ml) ml (t * s) n z =
      bindToKeyRZEquiv n ml t s z ((hR', y', r2', r3'), z') := by
  let hl := ml * n + ml
  let r2l := t * s
  let rW := hl + ml + r2l + n
  let hAncOff := r2l + z + n
  let hOff := hAncOff + (hl + ml)
  let yOff := hOff + hl
  let r3Off := yOff + ml
  funext w
  dsimp only [Function.comp_apply, bindToKeyRZEquiv, btkPackWS]
  rw [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    ivCommitREquiv_symm_eq]
  by_cases h1 : w.1 < hl
  · have hw : w = Fin.castAdd z (Fin.castAdd n (Fin.castAdd (t * s)
        (Fin.castAdd ml ⟨w.1, h1⟩))) := Fin.ext (by simp)
    have hval : (bindToKeyEmb hl ml r2l n z w).1 = hOff + w.1 := by
      rw [bindToKeyEmb_val, bindToKeyWireMap, ite_eq_left h1]
    rw [dite_eq_right (by rw [hval]; dsimp only [hOff, hAncOff]; omega),
      dite_eq_right (by rw [hval]; dsimp only [hOff, hAncOff]; omega),
      dite_eq_right (by rw [hval]; dsimp only [hOff, hAncOff]; omega),
      dite_eq_right (by rw [hval]; dsimp only [hOff]; omega),
      dite_eq_right (by rw [hval]; omega),
      dite_eq_left (by rw [hval]; dsimp only [hOff, hAncOff, hl]; omega)]
    conv_rhs => rw [hw]
    simp only [splitBitsEquiv_symm_castAdd]
    congr 1; exact Fin.ext (by dsimp only; rw [hval]; dsimp only [hOff, hAncOff, hl, r2l]; omega)
  · by_cases h2 : w.1 < hl + ml
    · have hw : w = Fin.castAdd z (Fin.castAdd n (Fin.castAdd (t * s)
          (Fin.natAdd (ml * n + ml) ⟨w.1 - hl, by omega⟩))) :=
        Fin.ext (by dsimp only [Fin.val_castAdd, Fin.val_natAdd, hl]; omega)
      have hval : (bindToKeyEmb hl ml r2l n z w).1 = yOff + (w.1 - hl) := by
        rw [bindToKeyEmb_val, bindToKeyWireMap, ite_eq_right h1, ite_eq_left h2]
      rw [dite_eq_right (by rw [hval]; dsimp only [yOff, hOff, hAncOff]; omega),
        dite_eq_right (by rw [hval]; dsimp only [yOff, hOff, hAncOff]; omega),
        dite_eq_right (by rw [hval]; dsimp only [yOff, hOff, hAncOff]; omega),
        dite_eq_right (by rw [hval]; dsimp only [yOff, hOff]; omega),
        dite_eq_right (by rw [hval]; dsimp only [yOff]; omega),
        dite_eq_right (by rw [hval]; dsimp only [yOff, hOff, hAncOff]; omega),
        dite_eq_left (by rw [hval]; dsimp only [yOff, hOff, hAncOff, hl]; omega)]
      conv_rhs => rw [hw]
      simp only [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
      congr 1
      exact Fin.ext (by dsimp only; rw [hval]; dsimp only [yOff, hOff, hAncOff, hl, r2l]; omega)
    · by_cases h3 : w.1 < hl + ml + r2l
      · have hw : w = Fin.castAdd z (Fin.castAdd n
            (Fin.natAdd ((ml * n + ml) + ml) ⟨w.1 - (hl + ml), by omega⟩)) :=
          Fin.ext (by dsimp only [Fin.val_castAdd, Fin.val_natAdd, hl]; omega)
        have hval : (bindToKeyEmb hl ml r2l n z w).1 = w.1 - (hl + ml) := by
          rw [bindToKeyEmb_val, bindToKeyWireMap, ite_eq_right h1, ite_eq_right h2,
            ite_eq_left h3]
        rw [dite_eq_left (by rw [hval]; omega)]
        conv_rhs => rw [hw]
        simp only [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
        exact congrArg ((tensorBitsEquiv s t).symm r2')
          (Fin.ext (by dsimp only; exact hval))
      · by_cases h4 : w.1 < rW
        · have hw : w = Fin.castAdd z (Fin.natAdd ((ml * n + ml) + ml + t * s)
              ⟨w.1 - (hl + ml + r2l), by dsimp only [rW] at h4; omega⟩) :=
            Fin.ext (by dsimp only [Fin.val_castAdd, Fin.val_natAdd, hl, r2l]; omega)
          have hval : (bindToKeyEmb hl ml r2l n z w).1 =
              r3Off + (w.1 - (hl + ml + r2l)) := by
            rw [bindToKeyEmb_val, bindToKeyWireMap, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right h3, ite_eq_left h4]
          rw [dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff]; omega),
            dite_eq_right (by rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff]; omega)]
          conv_rhs => rw [hw]
          simp only [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
          congr 1
          exact Fin.ext
            (by dsimp only; rw [hval]; dsimp only [r3Off, yOff, hOff, hAncOff, hl, r2l]; omega)
        · have hw : w = Fin.natAdd ((ml * n + ml) + ml + t * s + n) ⟨w.1 - rW,
              by have := w.2; dsimp only [rW, hl, r2l] at this ⊢; omega⟩ :=
            Fin.ext (by dsimp only [Fin.val_natAdd, rW, hl, r2l]; omega)
          have hval : (bindToKeyEmb hl ml r2l n z w).1 = r2l + (w.1 - rW) := by
            rw [bindToKeyEmb_val, bindToKeyWireMap, ite_eq_right h1, ite_eq_right h2,
              ite_eq_right h3, ite_eq_right h4]
          rw [dite_eq_right (by rw [hval]; omega),
            dite_eq_left (by rw [hval]; have := w.2; dsimp only [rW, hl, r2l] at this ⊢; omega)]
          conv_rhs => rw [hw]
          simp only [splitBitsEquiv_symm_natAdd]
          congr 1; exact Fin.ext (by dsimp only; rw [hval]; dsimp only [rW, hl, r2l]; omega)

end WorkspacePacking

/-! ### Exact Circuit Evaluation Before Final Swap -/

private lemma btk_eval_copyLayer (n ml t s z : ℕ)
    (r2 : Fin t → Fin s → Bool) (z0 : Fin z → Bool)
    (h : Fin (ml * n + ml) → Bool) (y : Fin ml → Bool) :
    let hl := ml * n + ml
    let r2l := t * s
    let N := r2l + (z + (n + (hl + ml) + hl + ml + n))
    let hAncOff := r2l + z + n
    let hOff := hAncOff + (hl + ml)
    QGateCode.eval N (copyLayer hAncOff hOff (hl + ml))
      (ket (btkPackWS n ml t s z r2 z0 (fun _ => false) (h, y) (fun _ => false) (fun _ => false)
        (fun _ => false))) =
    ket (btkPackWS n ml t s z r2 z0 (fun _ => false) (h, y) h y (fun _ => false)) := by
  intro hl r2l N hAncOff hOff
  let yOff := hOff + hl
  have hhA_le : hAncOff + (hl + ml) ≤ N := by dsimp only [N, hAncOff]; omega
  have hhO_le : hOff + (hl + ml) ≤ N := by dsimp only [N, hOff, hAncOff]; omega
  rw [eval_copyLayer_ket hhA_le hhO_le (Or.inl (by dsimp only [hOff, hAncOff]; omega))]
  congr 1; funext r
  rw [glue_blockEmb_apply]; dsimp only [btkPackWS]
  by_cases hr : hOff ≤ r.1 ∧ r.1 < hOff + (hl + ml)
  · have hr' : t * s + z + n + ((ml * n + ml) + ml) ≤ r.1 ∧
        r.1 < t * s + z + n + ((ml * n + ml) + ml) + ((ml * n + ml) + ml) := hr
    rw [dite_eq_left hr]
    have hd_val : (blockEmb (m := hl + ml) hOff hhO_le ⟨r.1 - hOff, by omega⟩).1 = r.1 := by
      rw [blockEmb_apply_val]; dsimp only [hOff, hAncOff, hl, r2l] at hr ⊢; omega
    have hs_val : (blockEmb (m := hl + ml) hAncOff hhA_le ⟨r.1 - hOff, by omega⟩).1 =
        (t * s + z + n) + (r.1 - (t * s + z + n + ((ml * n + ml) + ml))) := by
      rw [blockEmb_apply_val]; dsimp only [hOff, hAncOff, hl, r2l]; omega
    by_cases hr1 : r.1 < yOff
    · have hr1' : r.1 < t * s + z + n + ((ml * n + ml) + ml) + (ml * n + ml) := hr1
      conv_lhs =>
        arg 1
        rw [dite_eq_right (by rw [hd_val]; omega), dite_eq_right (by rw [hd_val]; omega),
          dite_eq_right (by rw [hd_val]; omega), dite_eq_right (by rw [hd_val]; omega),
          dite_eq_right (by rw [hd_val]; omega), dite_eq_left (by rw [hd_val]; omega)]
      conv_lhs =>
        arg 2
        rw [dite_eq_right (by rw [hs_val]; omega), dite_eq_right (by rw [hs_val]; omega),
          dite_eq_right (by rw [hs_val]; omega), dite_eq_left (by rw [hs_val]; omega)]
      conv_rhs =>
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [Bool.false_xor]
      congr 1; exact Fin.ext (by dsimp only; rw [hs_val]; omega)
    · have hr1' : ¬ r.1 < t * s + z + n + ((ml * n + ml) + ml) + (ml * n + ml) := hr1
      conv_lhs =>
        arg 1
        rw [dite_eq_right (by rw [hd_val]; omega), dite_eq_right (by rw [hd_val]; omega),
          dite_eq_right (by rw [hd_val]; omega), dite_eq_right (by rw [hd_val]; omega),
          dite_eq_right (by rw [hd_val]; omega), dite_eq_right (by rw [hd_val]; omega),
          dite_eq_left (by rw [hd_val]; omega)]
      conv_lhs =>
        arg 2
        rw [dite_eq_right (by rw [hs_val]; omega), dite_eq_right (by rw [hs_val]; omega),
          dite_eq_right (by rw [hs_val]; omega), dite_eq_right (by rw [hs_val]; omega),
          dite_eq_left (by rw [hs_val]; omega)]
      conv_rhs =>
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]
      rw [Bool.false_xor]
      congr 1; exact Fin.ext (by dsimp only; rw [hs_val]; omega)
  · have hr' : ¬ (t * s + z + n + ((ml * n + ml) + ml) ≤ r.1 ∧
        r.1 < t * s + z + n + ((ml * n + ml) + ml) + ((ml * n + ml) + ml)) := hr
    rw [dite_eq_right hr]
    by_cases c1 : r.1 < t * s
    · rw [dite_eq_left c1, dite_eq_left c1]
    · rw [dite_eq_right c1, dite_eq_right c1]
      by_cases c2 : r.1 < t * s + z
      · rw [dite_eq_left c2, dite_eq_left c2]
      · rw [dite_eq_right c2, dite_eq_right c2]
        by_cases c3 : r.1 < t * s + z + n
        · rw [dite_eq_left c3, dite_eq_left c3]
        · rw [dite_eq_right c3, dite_eq_right c3]
          by_cases c4 : r.1 < t * s + z + n + (ml * n + ml)
          · rw [dite_eq_left c4, dite_eq_left c4]
          · rw [dite_eq_right c4, dite_eq_right c4]
            by_cases c5 : r.1 < t * s + z + n + ((ml * n + ml) + ml)
            · rw [dite_eq_left c5, dite_eq_left c5]
            · rw [dite_eq_right c5, dite_eq_right c5,
                dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega)]

private abbrev btkN (n ml t s z : ℕ) : ℕ :=
  t * s + (z + (n + ((ml * n + ml) + ml) + (ml * n + ml) + ml + n))

private lemma btk_eval_B (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires) (n : ℕ)
    (r2 : Fin (t n) → Fin (G.stateWires n) → Bool) (z0 : Fin (B.zWires n) → Bool)
    (h : Fin (m n * n + m n) → Bool) (y : Fin (m n) → Bool) :
    let s := G.stateWires n
    let ml := m n
    let hl := ml * n + ml
    let z := B.zWires n
    let N := btkN n ml (t n) s z
    let eRZ := bindToKeyRZEquiv n ml (t n) s z
    QGateCode.eval N ((B.gates n).map (QGateCode.mapWires (bindToKeyWireMap hl ml (t n * s) n z)))
      (ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) (h, y) h y (fun _ => false))) =
    ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
      ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool,
        (B.unitary n).1 (eRZ ((hR', y', r2', r3'), z'))
          (eRZ ((h, y, r2, fun _ => false), z0)) •
        ket (btkPackWS n ml (t n) s z r2' z' (fun _ => false) (h, y) hR' y' r3') := by
  intro s ml hl z N eRZ
  let r2l := t n * s
  let hAncOff := r2l + z + n
  let hOff := hAncOff + (hl + ml)
  let yOff := hOff + hl
  let r3Off := yOff + ml
  let rW := hl + ml + r2l + n
  rw [QGateCode.eval_mapWires_ket (bindToKeyEmb hl ml r2l n z)
    (bindToKeyWireMap hl ml r2l n z) (fun _ => rfl) (B.wellFormed n),
    btkPackWS_comp, ← eRZ.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun hR' _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun r2' _ => Finset.sum_congr rfl fun r3' _ =>
      Finset.sum_congr rfl fun z' _ => ?_
  congr 1
  · rw [QGateCode.eval_eq_unitaryEquiv, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (eRZ ((h, y, r2, fun _ => false), z0))
      (fun w _ hw => by rw [ket_apply, ite_eq_right hw, mul_zero])
      (fun h' => (h' (Finset.mem_univ _)).elim)]
    rw [ket_apply, ite_eq_left rfl, mul_one, NonUniformQPTBindingAdversary.unitary_eq]
  · congr 1; funext r
    by_cases huntouch : r2l + z ≤ r.1 ∧ r.1 < hOff
    · have hnot : ∀ w, bindToKeyEmb hl ml r2l n z w ≠ r := fun w heq => by
        have hv := (bindToKeyEmb_val hl ml r2l n z w).symm.trans (congrArg Fin.val heq)
        dsimp only [bindToKeyWireMap] at hv
        split_ifs at hv <;> dsimp only [hOff, hAncOff] at huntouch <;> omega
      rw [glue_of_not _ _ _ hnot]; dsimp only [btkPackWS]
      have hu' : t n * s + z ≤ r.1 ∧
          r.1 < t n * s + z + n + ((ml * n + ml) + ml) := huntouch
      conv_lhs => rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      conv_rhs => rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      by_cases c3 : r.1 < t n * s + z + n
      · conv_lhs => rw [dite_eq_left c3]
        conv_rhs => rw [dite_eq_left c3]
      · conv_lhs => rw [dite_eq_right c3]
        conv_rhs => rw [dite_eq_right c3]
        by_cases c4 : r.1 < t n * s + z + n + (ml * n + ml)
        · conv_lhs => rw [dite_eq_left c4]
          conv_rhs => rw [dite_eq_left c4]
        · conv_lhs => rw [dite_eq_right c4, dite_eq_left (by omega)]
          conv_rhs => rw [dite_eq_right c4, dite_eq_left (by omega)]
    · have hmem : ∃ w, bindToKeyEmb hl ml r2l n z w = r := by
        by_cases h1 : r.1 < r2l
        · refine ⟨⟨hl + ml + r.1, by omega⟩, Fin.ext ?_⟩
          rw [bindToKeyEmb_val, bindToKeyWireMap]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        · by_cases h2 : r.1 < r2l + z
          · refine ⟨⟨rW + (r.1 - r2l), by dsimp only [rW]; omega⟩, Fin.ext ?_⟩
            rw [bindToKeyEmb_val, bindToKeyWireMap]; dsimp only
            rw [ite_eq_right (by dsimp only [rW]; omega),
              ite_eq_right (by dsimp only [rW]; omega),
              ite_eq_right (by dsimp only [rW]; omega),
              ite_eq_right (by dsimp only [rW]; omega)]
            dsimp only [rW]; omega
          · by_cases h3 : r.1 < yOff
            · refine ⟨⟨r.1 - hOff,
                  by dsimp only [hOff, yOff, hAncOff, rW] at huntouch h1 h2 h3 ⊢; omega⟩,
                Fin.ext ?_⟩
              rw [bindToKeyEmb_val, bindToKeyWireMap]; dsimp only
              rw [ite_eq_left (by dsimp only [hOff, yOff, hAncOff] at huntouch h1 h2 h3 ⊢; omega)]
              dsimp only [hOff, hAncOff] at huntouch h1 h2 ⊢; omega
            · by_cases h4 : r.1 < r3Off
              · refine ⟨⟨hl + (r.1 - yOff),
                    by dsimp only [r3Off, yOff, hOff, hAncOff, rW] at h3 h4 ⊢; omega⟩,
                  Fin.ext ?_⟩
                rw [bindToKeyEmb_val, bindToKeyWireMap]; dsimp only
                rw [ite_eq_right (by dsimp only [r3Off, yOff, hOff, hAncOff] at h3 h4 ⊢; omega),
                  ite_eq_left (by dsimp only [r3Off, yOff, hOff, hAncOff] at h3 h4 ⊢; omega)]
                dsimp only [yOff, hOff, hAncOff] at h3 ⊢; omega
              · refine ⟨⟨hl + ml + r2l + (r.1 - r3Off),
                    by have := r.2; dsimp only [N, r3Off, yOff, hOff, hAncOff,
                      rW] at this h4 ⊢; omega⟩,
                  Fin.ext ?_⟩
                rw [bindToKeyEmb_val, bindToKeyWireMap]; dsimp only
                rw [ite_eq_right (by dsimp only [r3Off, yOff, hOff, hAncOff] at h4 ⊢; omega),
                  ite_eq_right (by dsimp only [r3Off, yOff, hOff, hAncOff] at h4 ⊢; omega),
                  ite_eq_right (by dsimp only [r3Off, yOff, hOff, hAncOff] at h4 ⊢; omega),
                  ite_eq_left (by
                    have := r.2
                    dsimp only [N, r3Off, yOff, hOff, hAncOff, rW] at this h4 ⊢; omega)]
                dsimp only [r3Off, yOff, hOff, hAncOff] at h4 ⊢; omega
      obtain ⟨w, rfl⟩ := hmem
      rw [glue_apply_emb]
      exact (congrFun (btkPackWS_comp n ml (t n) s z r2' z' (fun _ => false) (h, y) hR' y' r3')
        w).symm

private lemma btk_eval_hadamardLayer (n ml t s z : ℕ)
    (r2 : Fin t → Fin s → Bool) (z0 : Fin z → Bool) :
    let hl := ml * n + ml
    let r2l := t * s
    let N := r2l + (z + (n + (hl + ml) + hl + ml + n))
    let hAncOff := r2l + z + n
    let z0_anc : (Fin hl → Bool) × (Fin ml → Bool) := (fun _ => false, fun _ => false)
    QGateCode.eval N (hadamardLayer hAncOff (hl + ml))
      (ket (btkPackWS n ml t s z r2 z0 (fun _ => false) z0_anc (fun _ => false)
        (fun _ => false) (fun _ => false))) =
    ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml) •
      ket (btkPackWS n ml t s z r2 z0 (fun _ => false) (h, y) (fun _ => false)
        (fun _ => false) (fun _ => false)) := by
  intro hl r2l N hAncOff z0_anc
  rw [eval_hadamardLayer_ket (by dsimp only [N, hAncOff]; omega) _ (fun i => by
    dsimp only [btkPackWS, z0_anc]
    rw [dite_eq_right (by rw [blockEmb_apply_val]; dsimp only [hAncOff]; omega),
      dite_eq_right (by rw [blockEmb_apply_val]; dsimp only [hAncOff]; omega),
      dite_eq_right (by rw [blockEmb_apply_val]; dsimp only [hAncOff]; omega)]
    split_ifs <;> rfl)]
  rw [← (splitBitsEquiv hl ml).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => ?_
  congr 2; funext r
  rw [glue_blockEmb_apply]; dsimp only [btkPackWS, z0_anc]
  by_cases hr : hAncOff ≤ r.1 ∧ r.1 < hAncOff + (hl + ml)
  · rw [dite_eq_left hr, dite_eq_right (by dsimp only [hAncOff] at hr; omega),
      dite_eq_right (by dsimp only [hAncOff] at hr; omega),
      dite_eq_right (by dsimp only [hAncOff] at hr; omega)]
    by_cases hr1 : r.1 < hAncOff + hl
    · rw [dite_eq_left (by dsimp only [hAncOff] at hr1; omega)]
      have hi : (⟨r.1 - hAncOff, by omega⟩ : Fin (hl + ml)) =
          Fin.castAdd ml ⟨r.1 - hAncOff, by omega⟩ := Fin.ext rfl
      rw [hi, splitBitsEquiv_symm_castAdd]
    · rw [dite_eq_right (by dsimp only [hAncOff] at hr1; omega),
        dite_eq_left (by dsimp only [hAncOff] at hr; omega)]
      have hi : (⟨r.1 - hAncOff, by omega⟩ : Fin (hl + ml)) =
          Fin.natAdd hl ⟨r.1 - (hAncOff + hl), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, splitBitsEquiv_symm_natAdd]
  · rw [dite_eq_right hr]
    split_ifs <;> first | rfl | (dsimp only [hAncOff] at hr; omega)

private lemma sum_swap_2_7 {α₁ α₂ β₁ β₂ β₃ β₄ β₅ β₆ β₇ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype β₄] [Fintype β₅] [Fintype β₆] [Fintype β₇]
    (f : α₁ → α₂ → β₁ → β₂ → β₃ → β₄ → β₅ → β₆ → β₇ → ℂ) :
    (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, ∑ b₇, f a₁ a₂ b₁ b₂ b₃ b₄ b₅ b₆ b₇) =
    ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, ∑ b₇, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ b₃ b₄ b₅ b₆ b₇ := by
  calc _ = ∑ a₁, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ b₅, ∑ b₆, ∑ b₇, ∑ a₂,
            f a₁ a₂ b₁ b₂ b₃ b₄ b₅ b₆ b₇ := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]
    _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]

private lemma bindToKeyAdversary_evalPre (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (n : ℕ)
    (k : Fin n → Bool) (c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool) :
    let s := G.stateWires n
    let b := n + G.stateAnc n
    let ml := m n
    let hl := ml * n + ml
    let z := B.zWires n
    let N := btkN n ml (t n) s z
    let hAncOff := t n * s + z + n
    let hOff := hAncOff + (hl + ml)
    let z0_anc : (Fin hl → Bool) × (Fin ml → Bool) := (fun _ => false, fun _ => false)
    QGateCode.eval N ((B.gates n).map (QGateCode.mapWires (bindToKeyWireMap hl ml (t n * s) n z)))
      (QGateCode.eval N (copyLayer hAncOff hOff (hl + ml))
        (QGateCode.eval N (hadamardLayer hAncOff (hl + ml))
          (∑ r2 : Fin (t n) → Fin s → Bool, ∑ z0 : Fin z → Bool,
            ((∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                ((splitBitsEquiv s b).symm (r2 j, c2 j))) * (τ n).ofLp z0) •
            ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) z0_anc (fun _ => false)
              (fun _ => false) (fun _ => false))))) =
    ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
      ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
        ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml) *
            bindToKeyAmpOut G m t hm ht B τ n k h y c2 hR' y' r2' r3' z') •
          ket (btkPackWS n ml (t n) s z r2' z' (fun _ => false) (h, y) hR' y' r3') := by
  intro s b ml hl z N hAncOff hOff z0_anc
  let r2l := t n * s
  let rW := hl + ml + r2l + n
  let eRZ := bindToKeyRZEquiv n ml (t n) s z
  let U : (Fin (rW + z) → Bool) → (Fin (rW + z) → Bool) → ℂ := fun a c => (B.unitary n).1 a c
  have hlin {ι : Type} (S : Finset ι) (gs : List QGateCode) (f : ι → Qubits N) :
      QGateCode.eval N gs (∑ x ∈ S, f x) = ∑ x ∈ S, QGateCode.eval N gs (f x) := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_sum]; simp only [← QGateCode.eval_eq_unitaryEquiv]
  have hsmul (gs : List QGateCode) (c : ℂ) (ψ : Qubits N) :
      QGateCode.eval N gs (c • ψ) = c • QGateCode.eval N gs ψ := by
    rw [QGateCode.eval_eq_unitaryEquiv, map_smul, ← QGateCode.eval_eq_unitaryEquiv]
  simp_rw [hlin, hsmul]
  have hhad_term (r2 : Fin (t n) → Fin s → Bool) (z0 : Fin z → Bool) :
      QGateCode.eval N (hadamardLayer hAncOff (hl + ml))
        (ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) z0_anc (fun _ => false)
          (fun _ => false) (fun _ => false))) =
      ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml) •
        ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) (h, y) (fun _ => false)
          (fun _ => false) (fun _ => false)) :=
    btk_eval_hadamardLayer n ml (t n) s z r2 z0
  have hcopy_term (r2 : Fin (t n) → Fin s → Bool) (z0 : Fin z → Bool)
      (h : Fin hl → Bool) (y : Fin ml → Bool) :
      QGateCode.eval N (copyLayer hAncOff hOff (hl + ml))
        (ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) (h, y) (fun _ => false)
          (fun _ => false) (fun _ => false))) =
      ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) (h, y) h y (fun _ => false)) :=
    btk_eval_copyLayer n ml (t n) s z r2 z0 h y
  have hB_term (r2 : Fin (t n) → Fin s → Bool) (z0 : Fin z → Bool)
      (h : Fin hl → Bool) (y : Fin ml → Bool) :
      QGateCode.eval N
        ((B.gates n).map (QGateCode.mapWires (bindToKeyWireMap hl ml (t n * s) n z)))
        (ket (btkPackWS n ml (t n) s z r2 z0 (fun _ => false) (h, y) h y (fun _ => false))) =
      ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
        ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool,
          U (eRZ ((hR', y', r2', r3'), z')) (eRZ ((h, y, r2, fun _ => false), z0)) •
          ket (btkPackWS n ml (t n) s z r2' z' (fun _ => false) (h, y) hR' y' r3') :=
    btk_eval_B G m t hm ht B n r2 z0 h y
  simp_rw [hhad_term, hlin, hsmul, hcopy_term, hB_term]
  ext x
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  dsimp only [bindToKeyAmpOut]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum_swap_2_7]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by
            dsimp only [U]
            ring

/-! ### Exact Output Probability of `bindToKeyAdversary` -/

/-- Exact output probability of `bindToKeyAdversary` on `φ_k^{⊗t}` (`main.tex:1491–1496`). -/
theorem bindToKeyAdversary_outputProb (G : IVOWSG) (m t : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (B : NonUniformQPTBindingAdversary (ivCommit G m t hm ht).rWires)
    (τ : ∀ n, Qubits (B.zWires n)) (hτ_norm : ∀ n, ‖τ n‖ = 1)
    (n : ℕ) (k k' : Fin n → Bool) :
    (bindToKeyAdversary G m t hm ht B τ hτ_norm).outputProb n (G.tensorState t n k) k' =
      (1 / 2 : ℝ) ^ ((m n * n + m n) + m n) *
        ∑ h : Fin (m n * n + m n) → Bool, ∑ y : Fin (m n) → Bool,
          ∑ c2 : Fin (t n) → Fin (n + G.stateAnc n) → Bool,
            ∑ hR' : Fin (m n * n + m n) → Bool, ∑ y' : Fin (m n) → Bool,
              ∑ r2' : Fin (t n) → Fin (G.stateWires n) → Bool, ∑ z' : Fin (B.zWires n) → Bool,
                ‖bindToKeyAmpOut G m t hm ht B τ n k h y c2 hR' y' r2' k' z'‖ ^ 2 := by
  let A := bindToKeyAdversary G m t hm ht B τ hτ_norm
  let s := G.stateWires n
  let b := n + G.stateAnc n
  let ml := m n
  let hl := ml * n + ml
  let r2l := t n * s
  let z := B.zWires n
  let N := r2l + (z + (n + (hl + ml) + hl + ml + n))
  let hAncOff := r2l + z + n
  let hOff := hAncOff + (hl + ml)
  let yOff := hOff + hl
  let r3Off := yOff + ml
  let packWS := btkPackWS n ml (t n) s z
  let ePack := btkPackEquiv n ml (t n) s z
  let ampOut := bindToKeyAmpOut G m t hm ht B τ n
  rw [NonUniformQPTKeyAdversary.outputProb_eq_outputState, NonUniformQPTAdversary.outputState_eq]
  let slice (c2 : Fin (t n) → Fin b → Bool) : Qubits r2l :=
    WithLp.toLp 2 fun r2flat =>
      let r2 := tensorBitsEquiv s (t n) r2flat
      ∏ j : Fin (t n), (G.stateGenPure n k).ofLp ((splitBitsEquiv s b).symm (r2 j, c2 j))
  have hdecomp : G.tensorState t n k = ∑ c2 : Fin (t n) → Fin b → Bool, pureState (slice c2) := by
    ext x y
    rw [Matrix.sum_apply]
    have hx : x = (tensorBitsEquiv s (t n)).symm (tensorBitsEquiv s (t n) x) :=
      ((tensorBitsEquiv s (t n)).symm_apply_apply x).symm
    have hy : y = (tensorBitsEquiv s (t n)).symm (tensorBitsEquiv s (t n) y) :=
      ((tensorBitsEquiv s (t n)).symm_apply_apply y).symm
    conv_lhs => rw [hx, hy]
    rw [tensorState_eq_sum_c2]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [pureState_apply]
  rw [hdecomp, Matrix.mul_sum, Matrix.sum_mul, POVM.densityProb, Finset.mul_sum,
    Matrix.trace_sum, Complex.re_sum]
  have hperSlice (c2 : Fin (t n) → Fin b → Bool) :
      (((measPrefixPOVM (A.totalWires n) n (A.out_le n)).effect k' *
        (A.execIsometry n * pureState (slice c2) * (A.execIsometry n)ᴴ)).trace).re =
      (1 / 2 : ℝ) ^ (hl + ml) *
        ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
          ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
            ∑ z' : Fin z → Bool, ‖ampOut k h y c2 hR' y' r2' k' z'‖ ^ 2 := by
    let outV : Qubits (A.totalWires n) := WithLp.toLp 2 (A.execIsometry n *ᵥ (slice c2).ofLp)
    have hconj : A.execIsometry n * pureState (slice c2) * (A.execIsometry n)ᴴ =
        pureState outV := by
      let V : (Fin (A.totalWires n) → Bool) → (Fin r2l → Bool) → ℂ :=
        fun x j => A.execIsometry n x j
      have hmul (x y : Fin (A.totalWires n) → Bool) :
          (A.execIsometry n * pureState (slice c2) * (A.execIsometry n)ᴴ) x y =
          ∑ j, (∑ i, V x i * ((slice c2).ofLp i * star ((slice c2).ofLp j))) * star (V y j) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pureState_apply]
      have hrhs (x y : Fin (A.totalWires n) → Bool) :
          pureState outV x y =
          (∑ i, V x i * (slice c2).ofLp i) * star (∑ j, V y j * (slice c2).ofLp j) := by
        rw [pureState_apply]; rfl
      ext x y; rw [hmul, hrhs]
      simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change (measPrefixPOVM (A.totalWires n) n (A.out_le n)).densityProb
      (A.execIsometry n * pureState (slice c2) * (A.execIsometry n)ᴴ) k' = _
    rw [hconj, measPrefixPOVM_densityProb_pureState]
    let z0_anc : (Fin hl → Bool) × (Fin ml → Bool) := (fun _ => false, fun _ => false)
    let ψPre : Qubits N :=
      ∑ h : Fin hl → Bool, ∑ y : Fin ml → Bool,
        ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r2' : Fin (t n) → Fin s → Bool,
          ∑ r3' : Fin n → Bool, ∑ z' : Fin z → Bool,
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml) * ampOut k h y c2 hR' y' r2' r3' z') •
            ket (packWS r2' z' (fun _ => false) (h, y) hR' y' r3')
    have houtV_swap : outV = QGateCode.eval N (swapLayer 0 r3Off n) ψPre := by
      have hin : WithLp.toLp 2 ((reindexMatrix
            (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n))).symm *
            appendPureIsometry (A.auxState n)) *ᵥ (slice c2).ofLp) =
          ∑ r2 : Fin (t n) → Fin s → Bool, ∑ z0 : Fin z → Bool,
            ((∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                ((splitBitsEquiv s b).symm (r2 j, c2 j))) * (τ n).ofLp z0) •
            ket (packWS r2 z0 (fun _ => false) z0_anc (fun _ => false) (fun _ => false)
              (fun _ => false)) := by
        ext x
        rw [WithLp.ofLp_toLp]
        have hmv : ((reindexMatrix
              (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n))).symm *
              appendPureIsometry (A.auxState n)) *ᵥ (slice c2).ofLp) x =
            (reindexMatrix
              (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n))).symm *ᵥ
              (WithLp.toLp 2 (appendPureIsometry (A.auxState n) *ᵥ (slice c2).ofLp)).ofLp) x := by
          rw [WithLp.ofLp_toLp]
          exact congrFun (Matrix.mulVec_mulVec (slice c2).ofLp _ _).symm x
        rw [hmv, reindexMatrix_mulVec, Equiv.symm_symm, WithLp.ofLp_toLp (p := 2)]
        have happ : (appendPureIsometry (A.auxState n) *ᵥ (slice c2).ofLp)
              (splitBitsEquiv r2l (A.adviceWires n + A.ancWires n) x) =
            (slice c2).ofLp (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).1 *
              (A.auxState n).ofLp
                (splitBitsEquiv r2l (A.adviceWires n + A.ancWires n) x).2 :=
          appendPureIsometry_mulVec (A.auxState n) (slice c2) _
        have haux := A.auxState_apply n (splitBitsEquiv r2l (A.adviceWires n + A.ancWires n) x).2
        rw [show (appendPureIsometry (A.auxState n) *ᵥ (slice c2).ofLp)
            (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x) =
          (slice c2).ofLp (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).1 *
            ((τ n).ofLp
                (splitBitsEquiv z (n + (hl + ml) + hl + ml + n)
                  (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).2).1 *
              (ket (fun _ => false)).ofLp
                (splitBitsEquiv z (n + (hl + ml) + hl + ml + n)
                  (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).2).2) from
          happ.trans (congrArg _ haux)]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        let p := btkUnpackWS n ml (t n) s z x
        have htail_iff :
            (splitBitsEquiv z (n + (hl + ml) + hl + ml + n)
              (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).2).2 =
                (fun _ => false) ↔
              ∀ r : Fin N, r2l + z ≤ r.1 → x r = false := by
          constructor
          · intro h r hr
            have hi := congrFun h ⟨r.1 - (r2l + z), by have := r.2; omega⟩
            rw [splitBitsEquiv_snd, splitBitsEquiv_snd] at hi
            exact (congrArg x (Fin.ext (by dsimp; omega))).trans hi
          · intro h; funext i
            rw [splitBitsEquiv_snd, splitBitsEquiv_snd]
            exact h _ (by dsimp; omega)
        have hiff (r2 : Fin (t n) → Fin s → Bool) (z0 : Fin z → Bool) :
            x = packWS r2 z0 (fun _ => false) z0_anc (fun _ => false) (fun _ => false)
                (fun _ => false) ↔
              (r2 = p.1 ∧ z0 = p.2.1) ∧ ∀ r : Fin N, r2l + z ≤ r.1 → x r = false := by
          constructor
          · intro hx
            have hp' : p = (r2, z0, fun _ => false, z0_anc, fun _ => false, fun _ => false,
                fun _ => false) := by
              have := ePack.apply_symm_apply (r2, z0, fun _ => false, z0_anc, fun _ => false,
                fun _ => false, fun _ => false)
              exact (congrArg (btkUnpackWS n ml (t n) s z) hx).trans this
            refine ⟨⟨(Prod.mk.inj hp').1.symm, (Prod.mk.inj (Prod.mk.inj hp').2).1.symm⟩,
              fun r hr => ?_⟩
            rw [hx]; dsimp only [packWS, btkPackWS, z0_anc]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            split_ifs <;> rfl
          · rintro ⟨⟨rfl, rfl⟩, ht0⟩
            funext r; dsimp only [packWS, btkPackWS, p, btkUnpackWS, z0_anc]
            by_cases h1 : r.1 < r2l
            · rw [dite_eq_left h1, Equiv.symm_apply_apply]
            · rw [dite_eq_right h1]
              by_cases h2 : r.1 < r2l + z
              · rw [dite_eq_left h2]; congr 1; exact Fin.ext (by dsimp; omega)
              · rw [dite_eq_right h2, ht0 r (by omega)]; split_ifs <;> rfl
        rw [Finset.sum_eq_single p.1
          (fun r2 _ hr2 => Finset.sum_eq_zero fun z0 _ =>
            ite_eq_right fun h => hr2 ((hiff r2 z0).mp h).1.1)
          (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Finset.sum_eq_single p.2.1
          (fun z0 _ hz0 => ite_eq_right fun h => hz0 ((hiff p.1 z0).mp h).1.2)
          (fun h => (h (Finset.mem_univ _)).elim)]
        have hr2_eq : (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).1 =
            (tensorBitsEquiv s (t n)).symm p.1 := by
          dsimp only [p, btkUnpackWS]; rw [Equiv.symm_apply_apply]
          funext i; rw [splitBitsEquiv_fst]; rfl
        have hz_eq : (splitBitsEquiv z (n + (hl + ml) + hl + ml + n)
            (splitBitsEquiv r2l (z + (n + (hl + ml) + hl + ml + n)) x).2).1 = p.2.1 := by
          funext i; rw [splitBitsEquiv_fst, splitBitsEquiv_snd]; rfl
        rw [hr2_eq, hz_eq]
        by_cases ht0 : ∀ r : Fin N, r2l + z ≤ r.1 → x r = false
        · rw [ite_eq_left (htail_iff.mpr ht0), ite_eq_left ((hiff p.1 p.2.1).mpr ⟨⟨rfl, rfl⟩, ht0⟩)]
          dsimp only [slice]
          rw [Equiv.apply_symm_apply]
        · rw [ite_eq_right (fun h => ht0 (htail_iff.mp h)),
            ite_eq_right (fun h => ht0 ((hiff p.1 p.2.1).mp h).2)]
      have hstep0 : outV = QGateCode.eval N (A.gates n)
          (∑ r2 : Fin (t n) → Fin s → Bool, ∑ z0 : Fin z → Bool,
            ((∏ j : Fin (t n), (G.stateGenPure n k).ofLp
                ((splitBitsEquiv s b).symm (r2 j, c2 j))) * (τ n).ofLp z0) •
            ket (packWS r2 z0 (fun _ => false) z0_anc (fun _ => false) (fun _ => false)
              (fun _ => false))) := by
        ext x
        dsimp only [outV]
        rw [WithLp.ofLp_toLp, NonUniformQPTAdversary.execIsometry_eq, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, QGateCode.eval_eq_unitaryEquiv, unitaryEquiv_apply, ← hin]
        rfl
      rw [hstep0]
      simp only [A, bindToKeyAdversary, QGateCode.eval_append]
      rw [bindToKeyAdversary_evalPre G m t hm ht B τ n k c2]
    let swapBits (x : Fin N → Bool) : Fin N → Bool := fun r =>
      if h1 : r.1 < n then x ⟨r3Off + r.1, by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega⟩
      else if h2 : r3Off ≤ r.1 ∧ r.1 < r3Off + n then x ⟨r.1 - r3Off, by omega⟩
      else x r
    have hswap_invol (x : Fin N → Bool) : swapBits (swapBits x) = x := by
      funext r; dsimp only [swapBits]
      by_cases h1 : r.1 < n
      · rw [dite_eq_left h1, dite_eq_right (by dsimp only [r3Off, yOff, hOff, hAncOff]; omega),
          dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases h2 : r3Off ≤ r.1 ∧ r.1 < r3Off + n
        · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
    let eSwap : (Fin N → Bool) ≃ (Fin N → Bool) := ⟨swapBits, swapBits, hswap_invol, hswap_invol⟩
    have heval_swap (x : Fin N → Bool) :
        QGateCode.eval N (swapLayer 0 r3Off n) (ket x) = ket (swapBits x) := by
      rw [eval_swapLayer_ket (by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega)
        (by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega)
        (Or.inl (by dsimp only [r3Off, yOff, hOff, hAncOff]; omega))]
      congr 1; funext r; dsimp only [swapBits]
      by_cases h1 : r.1 < n
      · rw [dite_eq_left h1, glue_blockEmb_apply, dite_eq_left (by omega)]
        congr 1; exact Fin.ext (by rw [blockEmb_apply_val]; dsimp only; omega)
      · by_cases h2 : r3Off ≤ r.1 ∧ r.1 < r3Off + n
        · rw [dite_eq_right h1, dite_eq_left h2, glue_blockEmb_apply,
            dite_eq_right (by omega), glue_blockEmb_apply, dite_eq_left h2]
          congr 1
        · rw [dite_eq_right h1, dite_eq_right h2, glue_blockEmb_apply,
            dite_eq_right (by omega), glue_blockEmb_apply, dite_eq_right h2]
    have houtV_ofLp (x : Fin N → Bool) : outV.ofLp (swapBits x) = ψPre.ofLp x := by
      rw [houtV_swap, show ψPre = ∑ y : Fin N → Bool, ψPre.ofLp y • ket y from by
        ext u; simp [WithLp.ofLp_sum, Finset.sum_apply, ket_apply],
        QGateCode.eval_eq_unitaryEquiv, map_sum]
      simp_rw [map_smul, ← QGateCode.eval_eq_unitaryEquiv, heval_swap]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single x
        (fun y _ hy => by
          rw [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul,
            ite_eq_right fun h => hy (eSwap.injective h.symm), mul_zero])
        (by simp)]
      simp [ket_apply]
    have hn_le_N : n ≤ N := by dsimp only [N]; omega
    change (∑ x : Fin N → Bool,
      if (fun i : Fin n => x ⟨i.1, lt_of_lt_of_le i.2 hn_le_N⟩) = k' then
        ‖outV.ofLp x‖ ^ 2
      else 0) = _
    rw [← eSwap.sum_comp]
    have hstep_sum :
        (∑ x : Fin N → Bool,
          if (fun i : Fin n => eSwap x ⟨i.1, by omega⟩) = k' then
            ‖outV.ofLp (eSwap x)‖ ^ 2
          else 0) =
        ∑ x : Fin N → Bool,
          if (fun i : Fin n => x ⟨r3Off + i.1,
              by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega⟩) = k'
          then ‖ψPre.ofLp x‖ ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpref : (fun i : Fin n => eSwap x ⟨i.1, by omega⟩) =
          (fun i : Fin n => x ⟨r3Off + i.1,
            by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega⟩) := by
        funext i; dsimp only [eSwap, Equiv.coe_fn_mk, swapBits]; rw [dite_eq_left i.2]
      rw [hpref]; dsimp only [eSwap, Equiv.coe_fn_mk]; rw [houtV_ofLp x]
    rw [hstep_sum, ← ePack.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hψPre_at (r2' : Fin (t n) → Fin s → Bool) (z' : Fin z → Bool) (pad' : Fin n → Bool)
        (hA : Fin hl → Bool) (yA : Fin ml → Bool)
        (hR' : Fin hl → Bool) (y' : Fin ml → Bool) (r3' : Fin n → Bool) :
        ψPre.ofLp (packWS r2' z' pad' (hA, yA) hR' y' r3') =
          if pad' = (fun _ => false) then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml) * ampOut k hA yA c2 hR' y' r2' r3' z'
          else 0 := by
      dsimp only [ψPre]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hI (h'' : Fin hl → Bool) (y'' : Fin ml → Bool)
          (hR'' : Fin hl → Bool) (yR'' : Fin ml → Bool) (r2'' : Fin (t n) → Fin s → Bool)
          (r3'' : Fin n → Bool) (z'' : Fin z → Bool) :
          packWS r2' z' pad' (hA, yA) hR' y' r3' =
              packWS r2'' z'' (fun _ => false) (h'', y'') hR'' yR'' r3'' ↔
            (h'' = hA ∧ y'' = yA ∧ hR'' = hR' ∧ yR'' = y' ∧ r2'' = r2' ∧ r3'' = r3' ∧ z'' = z') ∧
              pad' = (fun _ => false) := by
        constructor
        · intro h
          have he := ePack.symm.injective
            (show ePack.symm (r2', z', pad', (hA, yA), hR', y', r3') =
              ePack.symm (r2'', z'', fun _ => false, (h'', y''), hR'', yR'', r3'') from h)
          have h1 := Prod.mk.inj he
          have h2 := Prod.mk.inj h1.2
          have h3 := Prod.mk.inj h2.2
          have h4 := Prod.mk.inj h3.2
          have hhy := Prod.mk.inj h4.1
          have h5 := Prod.mk.inj h4.2
          have h6 := Prod.mk.inj h5.2
          exact ⟨⟨hhy.1.symm, hhy.2.symm, h5.1.symm, h6.1.symm, h1.1.symm, h6.2.symm, h2.1.symm⟩,
            h3.1⟩
        · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
      rw [Finset.sum_eq_single hA
        (fun h'' _ hh => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              ite_eq_right fun he => hh ((hI ..).mp he).1.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single yA
        (fun y'' _ hy => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => ite_eq_right fun he => hy ((hI ..).mp he).1.2.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single hR'
        (fun hR'' _ hhR => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            ite_eq_right fun he => hhR ((hI ..).mp he).1.2.2.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single y'
        (fun yR'' _ hyR => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => ite_eq_right fun he => hyR ((hI ..).mp he).1.2.2.2.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single r2'
        (fun r2'' _ hr2 => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right fun he => hr2 ((hI ..).mp he).1.2.2.2.2.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single r3'
        (fun r3'' _ hr3 => Finset.sum_eq_zero fun _ _ =>
          ite_eq_right fun he => hr3 ((hI ..).mp he).1.2.2.2.2.2.1)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single z'
        (fun z'' _ hz => ite_eq_right fun he => hz ((hI ..).mp he).1.2.2.2.2.2.2)
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      by_cases hpad : pad' = fun _ => false
      · rw [ite_eq_left hpad, ite_eq_left ((hI ..).mpr ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpad⟩)]
      · rw [ite_eq_right hpad, ite_eq_right fun he => hpad ((hI ..).mp he).2]
    have hcoeff_norm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (hl + ml)‖ ^ 2 =
      (1 / 2 : ℝ) ^ (hl + ml) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), ← pow_mul, mul_comm,
        pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hterm_norm (r2' : Fin (t n) → Fin s → Bool) (z' : Fin z → Bool)
        (pad' : Fin n → Bool) (hA : Fin hl → Bool) (yA : Fin ml → Bool)
        (hR' : Fin hl → Bool) (y' : Fin ml → Bool) (r3' : Fin n → Bool) :
        (if (fun i : Fin n =>
              packWS r2' z' pad' (hA, yA) hR' y' r3'
                ⟨r3Off + i.1, by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega⟩) = k' then
            ‖ψPre.ofLp (packWS r2' z' pad' (hA, yA) hR' y' r3')‖ ^ 2
          else 0) =
        if r3' = k' ∧ pad' = (fun _ => false) then
          (1 / 2 : ℝ) ^ (hl + ml) * ‖ampOut k hA yA c2 hR' y' r2' r3' z'‖ ^ 2
        else 0 := by
      have hr3_eq : (fun i : Fin n =>
            packWS r2' z' pad' (hA, yA) hR' y' r3'
              ⟨r3Off + i.1, by dsimp only [N, r3Off, yOff, hOff, hAncOff]; omega⟩) = r3' :=
        funext fun i => btkPackWS_r3 n ml (t n) s z r2' z' pad' (hA, yA) hR' y' r3' i
      rw [hr3_eq, hψPre_at]
      by_cases hr3 : r3' = k'
      · by_cases hp : pad' = fun _ => false
        · rw [ite_eq_left hr3, ite_eq_left hp, ite_eq_left ⟨hr3, hp⟩, norm_mul, mul_pow,
            hcoeff_norm]
        · simp [hr3, hp]
      · simp [hr3]
    simp_rw [show ∀ (r2' : Fin (t n) → Fin s → Bool) (z' : Fin z → Bool) (pad' : Fin n → Bool)
        (hA : Fin hl → Bool) (yA : Fin ml → Bool) (hR' : Fin hl → Bool) (y' : Fin ml → Bool)
        (r3' : Fin n → Bool),
        ePack.symm (r2', z', pad', (hA, yA), hR', y', r3') =
          packWS r2' z' pad' (hA, yA) hR' y' r3' from fun _ _ _ _ _ _ _ _ => rfl, hterm_norm]
    have hcol (r2' : Fin (t n) → Fin s → Bool) (z' : Fin z → Bool) :
        (∑ pad' : Fin n → Bool, ∑ hA : Fin hl → Bool, ∑ yA : Fin ml → Bool,
          ∑ hR' : Fin hl → Bool, ∑ y' : Fin ml → Bool, ∑ r3' : Fin n → Bool,
            if r3' = k' ∧ pad' = (fun _ => false) then
              (1 / 2 : ℝ) ^ (hl + ml) * ‖ampOut k hA yA c2 hR' y' r2' r3' z'‖ ^ 2
            else 0) =
        (1 / 2 : ℝ) ^ (hl + ml) *
          ∑ hA : Fin hl → Bool, ∑ yA : Fin ml → Bool, ∑ hR' : Fin hl → Bool,
            ∑ y' : Fin ml → Bool, ‖ampOut k hA yA c2 hR' y' r2' k' z'‖ ^ 2 := by
      rw [Finset.sum_eq_single (fun _ => false)
        (fun pad' _ hp => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hp])
        (fun habs => (habs (Finset.mem_univ _)).elim)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun hA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun yA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun hR' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_eq_single k' (fun r3' _ hr => by simp [hr]) (by simp)]
      simp
    refine (Finset.sum_congr rfl fun r2' _ => Finset.sum_congr rfl fun z' _ => hcol r2' z').trans ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    calc _ = ∑ r2', ∑ hA, ∑ yA, ∑ hR', ∑ y', ∑ z', ‖ampOut k hA yA c2 hR' y' r2' k' z'‖ ^ 2 := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ hA, ∑ yA, ∑ hR', ∑ y', ∑ r2', ∑ z', ‖ampOut k hA yA c2 hR' y' r2' k' z'‖ ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c2 _ => hperSlice c2).trans ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

end Papers.arxiv_2404_13699
