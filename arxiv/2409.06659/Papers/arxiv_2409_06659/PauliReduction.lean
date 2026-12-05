module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.Defs

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symplectic Pauli Reduction via Clifford Conjugation

Helper wire embeddings, single-qubit and two-qubit Clifford conjugation formulas (`S`, `H`, `CNOT`),
the symplectic reduction of any non-identity signed Pauli string to `Z_{m-1}`, and the eigenstate
factorization peeling off a `|0⟩` qubit.

## Main results

* `Papers.arxiv_2409_06659.exists_clifford_conj_eq_pauliZ_last`
* `Papers.arxiv_2409_06659.pauliExpect_eq_signVal_iff`
* `Papers.arxiv_2409_06659.abs_pauliExpect_eq_one_iff`
* `Papers.arxiv_2409_06659.eq_tensorState_zero_of_stabilized_pauliZ_last`
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker BigOperators ComplexConjugate ComplexOrder

private theorem bool_zero_eq' : (0 : Bool) = false := rfl
private theorem bool_add_eq' (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq' (a b : Bool) : a * b = (a && b) := rfl

/-! ### Helper wire embeddings and single-qubit / two-qubit Clifford conjugations -/

/-- Embedding of a single wire `i : Fin m`. -/
def singleWire {m : ℕ} (i : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Embedding of two distinct wires `(i, j)` for two-qubit gates such as `CNOT`. -/
def pairWire {m : ℕ} (i j : Fin m) (hij : i ≠ j) : Fin 2 ↪ Fin m :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl⟩

@[simp] theorem pairWire_zero {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    pairWire i j hij 0 = i := by rfl

@[simp] theorem pairWire_one {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    pairWire i j hij 1 = j := by rfl

/-- Conjugating a pure `Z`-string `hermPauli 0 b` by `CNOT` with control `i` and target `j`
replaces `b i` by `b i ^^ b j`. -/
theorem place_cnot_conj_pauliZ {m : ℕ} {i j : Fin m} (hij : i ≠ j) (b : Fin m → Bool) :
    (place (pairWire i j hij) Gate.cnot).1 * hermPauli 0 b *
        (place (pairWire i j hij) Gate.cnot).1ᴴ =
      hermPauli 0 (Function.update b i (b i ^^ b j)) := by
  let f : (Fin m → Bool) → (Fin m → Bool) := fun x => Function.update x j (x j ^^ x i)
  have hf_inv : ∀ x : Fin m → Bool, f (f x) = x := by
    intro x; funext k
    by_cases hkj : k = j
    · subst hkj
      have hi_eq : f x i = x i := Function.update_of_ne hij _ x
      simp [f, hi_eq]
    · simp [f, hkj]
  have hC : ∀ y x : Fin m → Bool,
      (place (pairWire i j hij) Gate.cnot).1 y x = if y = f x then 1 else 0 := by
    intro y x
    rw [place_apply, Gate.cnot_apply]
    have hiff : (∀ k, (¬∃ t, pairWire i j hij t = k) → y k = x k) ∧
        y ∘ pairWire i j hij = Function.update (x ∘ pairWire i j hij) 1
          ((x ∘ pairWire i j hij) 1 ^^ (x ∘ pairWire i j hij) 0) ↔ y = f x := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext k
        by_cases hkj : k = j
        · subst hkj
          have h1 := congrFun hon 1
          simpa [f, Function.update] using h1
        · by_cases hki : k = i
          · subst hki
            have h0 := congrFun hon 0
            simpa [f, Function.update, hij] using h0
          · have hno : ¬∃ t, pairWire i j hij t = k := by
              rintro ⟨t, ht⟩; fin_cases t
              · exact hki (pairWire_zero i j hij ▸ ht).symm
              · exact hkj (pairWire_one i j hij ▸ ht).symm
            simpa [f, hkj] using hoff k hno
      · intro hy; subst hy
        refine ⟨fun k hk => ?_, ?_⟩
        · have hkj : k ≠ j := fun h => hk ⟨1, by simp [h]⟩
          simp [f, hkj]
        · funext t; fin_cases t
          · simp [f, hij]
          · simp [f]
    by_cases h1 : ∀ k, (¬∃ t, pairWire i j hij t = k) → y k = x k
    · rw [ite_eq_left h1]
      refine if_congr ⟨fun h2 => hiff.mp ⟨h1, h2⟩, fun h => (hiff.mpr h).2⟩ rfl rfl
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mpr h).1)]
  have hCh : ∀ y x : Fin m → Bool,
      (place (pairWire i j hij) Gate.cnot).1ᴴ y x = if x = f y then 1 else 0 := by
    intro y x; rw [conjTranspose_apply, hC]; split_ifs <;> simp
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x) (fun w _ hw => by
    rw [hCh, ite_eq_right (fun heq => hw (by rw [← hf_inv w, ← heq])), mul_zero]) (by simp)]
  rw [hCh, ite_eq_left (hf_inv x).symm, mul_one, Matrix.mul_apply,
    Finset.sum_eq_single (f y) (fun w _ hw => by
      rw [hC, ite_eq_right (fun heq => hw (by rw [heq, hf_inv])), zero_mul]) (by simp)]
  rw [hC, ite_eq_left (hf_inv y).symm, one_mul, hermPauli_apply, hermPauli_apply]
  rw [bitOverlapCount_zero_left, bitOverlapCount_zero_left, pow_zero, one_mul, one_mul, add_zero,
    add_zero]
  have heq : (f x = f y) ↔ x = y :=
    ⟨fun h => by rw [← hf_inv x, ← hf_inv y, h], fun h => by rw [h]⟩
  rw [if_congr heq rfl rfl]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    congr 1; congr 1
    simp only [dotProduct]
    have hsplit : ∀ g : Fin m → Bool,
        ∑ k : Fin m, g k = g i + g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
      intro g
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) g hjmem, add_assoc]
    rw [hsplit (fun k => b k * f x k), hsplit (fun k => Function.update b i (b i ^^ b j) k * x k)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, b k * f x k =
        ∑ k ∈ (Finset.univ.erase i).erase j, Function.update b i (b i ^^ b j) k * x k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [f, hkj, hki]
    rw [hrest]
    congr 1
    simp only [f, Function.update, hij, hij.symm, bool_add_eq', bool_mul_eq']
    cases b i <;> cases b j <;> cases x i <;> cases x j <;> rfl
  · rw [ite_eq_right hxy, ite_eq_right hxy]

/-- Conjugating `hermPauli a b` by `phaseS` on wire `i` updates `b i ↦ a i ^^ b i` up to sign. -/
theorem place_phaseS_conj_hermPauli {m : ℕ} (i : Fin m) (a b : Fin m → Bool) :
    (place (singleWire i) phaseS).1 * hermPauli a b * (place (singleWire i) phaseS).1ᴴ =
      (signVal (a i && b i) : ℂ) • hermPauli a (Function.update b i (a i ^^ b i)) := by
  have hS : ∀ y x : Fin m → Bool,
      (place (singleWire i) phaseS).1 y x =
        if y = x then (if x i then Complex.I else 1) else 0 := by
    intro y x
    rw [place_apply, phaseS_apply]
    have hiff : (y = x) ↔ (∀ j, (¬∃ t, singleWire i t = j) → y j = x j) ∧ y i = x i := by
      constructor
      · intro h; subst h; exact ⟨fun _ _ => rfl, rfl⟩
      · rintro ⟨hoff, hi⟩; funext j
        by_cases hj : j = i
        · subst hj; exact hi
        · exact hoff j fun ⟨t, ht⟩ => hj ht.symm
    by_cases h1 : ∀ j, (¬∃ t, singleWire i t = j) → y j = x j
    · rw [ite_eq_left h1]
      change (if y i = x i then if x i then Complex.I else 1 else 0) = _
      exact if_congr ⟨fun h2 => hiff.mpr ⟨h1, h2⟩, fun h => (hiff.mp h).2⟩ rfl rfl
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff.mp h).1)]
  have hSh : ∀ y x : Fin m → Bool,
      (place (singleWire i) phaseS).1ᴴ y x =
        if y = x then (if x i then -Complex.I else 1) else 0 := by
    intro y x; rw [conjTranspose_apply, hS]
    by_cases h : x = y
    · subst h; cases x i <;> simp
    · simp [h, Ne.symm h]
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x (fun w _ hw => by
    rw [hSh, ite_eq_right hw, mul_zero]) (by simp)]
  rw [hSh, ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single y (fun w _ hw => by
    rw [hS, ite_eq_right hw.symm, zero_mul]) (by simp)]
  rw [hS, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul, hermPauli_apply, hermPauli_apply]
  by_cases hxy : x = y + a
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    have hxi : x i = (y i ^^ a i) := by
      have := congrFun hxy i; simpa [bool_add_eq'] using this
    let b' : Fin m → Bool := Function.update b i (a i ^^ b i)
    have hcnt : ∀ u : Fin m → Bool,
        bitOverlapCount a u = (if a i && u i then 1 else 0) +
          ((Finset.univ.erase i).filter fun k => a k && u k).card := by
      intro u
      conv_lhs =>
        rw [bitOverlapCount_eq_card, ← Finset.insert_erase (Finset.mem_univ i),
          Finset.filter_insert]
      by_cases h : (a i && u i) = true
      · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp), add_comm]
      · rw [ite_eq_right h, ite_eq_right h, zero_add]
    have hrest_cnt : ((Finset.univ.erase i).filter fun k => a k && b' k).card =
        ((Finset.univ.erase i).filter fun k => a k && b k).card := by
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      refine and_congr_right fun hk => ?_
      simp [b', hk.1]
    have hdot : ∀ u : Fin m → Bool,
        u ⬝ᵥ x = (u i && x i) + ∑ k ∈ Finset.univ.erase i, u k * x k := by
      intro u
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun k => u k * x k) (Finset.mem_univ i),
        bool_mul_eq']
    have hrest_dot : ∑ k ∈ Finset.univ.erase i, b' k * x k =
        ∑ k ∈ Finset.univ.erase i, b k * x k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [b', (Finset.mem_erase.mp hk).1]
    rw [hcnt b, hcnt b', hrest_cnt, pow_add, pow_add, hdot b, hdot b', hrest_dot]
    have hx1 : (signVal ((b i && x i) + ∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) =
        (signVal (b i && x i) : ℂ) * (signVal (∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) := by
      exact_mod_cast signVal_xor _ _
    have hx2 : (signVal ((b' i && x i) + ∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) =
        (signVal (b' i && x i) : ℂ) * (signVal (∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) := by
      exact_mod_cast signVal_xor _ _
    rw [hx1, hx2, hxi]
    have hb'i : b' i = (a i ^^ b i) := Function.update_self i _ b
    rw [hb'i]
    generalize Complex.I ^ ((Finset.univ.erase i).filter fun k => a k && b k).card = cI
    generalize (signVal (∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) = cS
    cases a i <;> cases b i <;> cases y i <;> simp <;> ring_nf <;>
      simp [Complex.I_sq]
  · rw [ite_eq_right hxy, ite_eq_right hxy]; simp

/-- Conjugating `hermPauli a b` by `Gate.hadamard` on wire `i` swaps `a i` and `b i` up to sign. -/
theorem place_hadamard_conj_hermPauli {m : ℕ} (i : Fin m) (a b : Fin m → Bool) :
    (place (singleWire i) Gate.hadamard).1 * hermPauli a b *
        (place (singleWire i) Gate.hadamard).1ᴴ =
      (signVal (a i && b i) : ℂ) •
        hermPauli (Function.update a i (b i)) (Function.update b i (a i)) := by
  have h1m : 1 + (m - 1) = m := by have := i.isLt; omega
  let eCompl : {j : Fin m // ¬∃ t, singleWire i t = j} ≃ Fin (m - 1) := by
    classical
    have hcard : Fintype.card {j : Fin m // ¬∃ t, singleWire i t = j} = m - 1 := by
      have hsum : Fintype.card {j : Fin m // ∃ t, singleWire i t = j} +
          Fintype.card {j : Fin m // ¬∃ t, singleWire i t = j} = Fintype.card (Fin m) := by
        rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _)
      have h1 : Fintype.card {j : Fin m // ∃ t, singleWire i t = j} = 1 := by
        have e1 := (Equiv.ofInjective (singleWire i) (singleWire i).injective).symm
        convert (Fintype.card_congr e1).trans (Fintype.card_fin 1)
        exact Iff.rfl
      rw [h1, Fintype.card_fin] at hsum; omega
    exact Fintype.equivFinOfCardEq hcard
  -- Direct coordinate-by-coordinate proof using the 2-term sum on wire `i`!
  have hH : ∀ y x : Fin m → Bool,
      (place (singleWire i) Gate.hadamard).1 y x =
        if ∀ j, j ≠ i → y j = x j then
          (if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
        else 0 := by
    intro y x
    rw [place_apply, Gate.hadamard_apply]
    have hiff : (∀ j, (¬∃ t, singleWire i t = j) → y j = x j) ↔ (∀ j, j ≠ i → y j = x j) := by
      constructor
      · intro h j hj; exact h j fun ⟨_, ht⟩ => hj ht.symm
      · intro h j hj; exact h j fun hji => hj ⟨0, hji.symm⟩
    exact if_congr hiff rfl rfl
  have hHh : ∀ y x : Fin m → Bool,
      (place (singleWire i) Gate.hadamard).1ᴴ y x =
        if ∀ j, j ≠ i → y j = x j then
          (if x i && y i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
        else 0 := by
    intro y x; rw [conjTranspose_apply, hH]
    have hsym : (∀ j, j ≠ i → x j = y j) ↔ (∀ j, j ≠ i → y j = x j) :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    rw [if_congr hsym rfl rfl]
    by_cases h : ∀ j, j ≠ i → y j = x j
    · rw [ite_eq_left h]
      cases x i <;> cases y i <;> simp [Complex.conj_ofReal]
    · rw [ite_eq_right h, star_zero]
  have hsum_off : ∀ (u : Fin m → Bool) (F : (Fin m → Bool) → ℂ),
      (∑ w : Fin m → Bool, if (∀ j, j ≠ i → w j = u j) then F w else 0) =
        F (Function.update u i false) + F (Function.update u i true) := by
    intro u F
    let S : Finset (Fin m → Bool) := {Function.update u i false, Function.update u i true}
    have hne : Function.update u i false ≠ Function.update u i true := by
      intro h; have := congrFun h i; simp at this
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_pair hne]
      have h0 : ∀ j, j ≠ i → Function.update u i false j = u j := fun j hj => by simp [hj]
      have h1 : ∀ j, j ≠ i → Function.update u i true j = u j := fun j hj => by simp [hj]
      rw [ite_eq_left h0, ite_eq_left h1]
    · intro w _ hwS
      refine ite_eq_right fun hall => hwS ?_
      cases hwi : w i
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        funext j; by_cases hj : j = i
        · subst hj; simp [hwi]
        · simp [hj, hall j hj]
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        funext j; by_cases hj : j = i
        · subst hj; simp [hwi]
        · simp [hj, hall j hj]
  -- Now evaluate entry `(y, x)`!
  ext y x
  rw [Matrix.mul_apply]
  have h1 : ∀ w : Fin m → Bool,
      ((place (singleWire i) Gate.hadamard).1 * hermPauli a b) y w *
        (place (singleWire i) Gate.hadamard).1ᴴ w x =
        if ∀ j, j ≠ i → w j = x j then
          ((place (singleWire i) Gate.hadamard).1 * hermPauli a b) y w *
            ((if x i && w i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ))
        else 0 := fun w => by rw [hHh]; split_ifs <;> simp
  simp_rw [h1, hsum_off x]
  have h2 : ∀ w : Fin m → Bool,
      ((place (singleWire i) Gate.hadamard).1 * hermPauli a b) y w =
        (if y i && false then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) *
          hermPauli a b (Function.update y i false) w +
        (if y i && true then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) *
          hermPauli a b (Function.update y i true) w := by
    intro w
    rw [Matrix.mul_apply]
    have h2' : ∀ v : Fin m → Bool,
        (place (singleWire i) Gate.hadamard).1 y v * hermPauli a b v w =
          if ∀ j, j ≠ i → v j = y j then
            (if y i && v i then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) * hermPauli a b v w
          else 0 := fun v => by
      rw [hH]
      have hsym : (∀ j, j ≠ i → y j = v j) ↔ (∀ j, j ≠ i → v j = y j) :=
        ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      rw [if_congr hsym rfl rfl]
      split_ifs <;> simp
    simp_rw [h2', hsum_off y]
    simp
  simp_rw [h2]
  -- Off-wire condition: `∀ j ≠ i, x j = y j ^^ a j`.
  by_cases hoff : ∀ j, j ≠ i → x j = (y j ^^ a j)
  · -- Reduce `hermPauli a b` on updated wire `i` to off-wire factor times 1-qubit factor.
    have hsplit_hp : ∀ (a₀ b₀ : Fin m → Bool) (u v : Fin m → Bool),
        (∀ j, j ≠ i → v j = (u j ^^ a₀ j)) →
        hermPauli a₀ b₀ u v =
          (if v i = (u i ^^ a₀ i) then
            Complex.I ^ (if a₀ i && b₀ i then 1 else 0) * (signVal (b₀ i && v i) : ℂ)
          else 0) *
          (Complex.I ^ ((Finset.univ.erase i).filter fun k => a₀ k && b₀ k).card *
            (signVal (∑ k ∈ Finset.univ.erase i, b₀ k * v k) : ℂ)) := by
      intro a₀ b₀ u v hv
      rw [hermPauli_apply]
      have heq : (v = u + a₀) ↔ v i = (u i ^^ a₀ i) := by
        constructor
        · intro h; simpa [bool_add_eq'] using congrFun h i
        · intro hi; funext j
          by_cases hj : j = i
          · subst hj; simpa [bool_add_eq'] using hi
          · simpa [bool_add_eq'] using hv j hj
      rw [if_congr heq rfl rfl]
      by_cases hi : v i = (u i ^^ a₀ i)
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hcnt : bitOverlapCount a₀ b₀ = (if a₀ i && b₀ i then 1 else 0) +
            ((Finset.univ.erase i).filter fun k => a₀ k && b₀ k).card := by
          conv_lhs =>
            rw [bitOverlapCount_eq_card, ← Finset.insert_erase (Finset.mem_univ i),
              Finset.filter_insert]
          by_cases h : (a₀ i && b₀ i) = true
          · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp), add_comm]
          · rw [ite_eq_right h, ite_eq_right h, zero_add]
        have hdot : b₀ ⬝ᵥ v = (b₀ i && v i) + ∑ k ∈ Finset.univ.erase i, b₀ k * v k := by
          rw [dotProduct, ← Finset.add_sum_erase Finset.univ (fun k => b₀ k * v k)
            (Finset.mem_univ i), bool_mul_eq']
        have hx : (signVal ((b₀ i && v i) + ∑ k ∈ Finset.univ.erase i, b₀ k * v k) : ℂ) =
            (signVal (b₀ i && v i) : ℂ) * (signVal (∑ k ∈ Finset.univ.erase i,
              b₀ k * v k) : ℂ) := by
          exact_mod_cast signVal_xor _ _
        rw [hcnt, pow_add, hdot, hx]; ring
      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
    have hoff_upd : ∀ α β : Bool,
        ∀ j, j ≠ i → Function.update x i β j = (Function.update y i α j ^^ a j) :=
      fun α β j hj => by simp [hj, hoff j hj]
    have hoff_rhs : ∀ j, j ≠ i → x j = (y j ^^ Function.update a i (b i) j) :=
      fun j hj => by simp [hj, hoff j hj]
    have hrest_upd : ∀ β : Bool,
        ∑ k ∈ Finset.univ.erase i, b k * Function.update x i β k =
          ∑ k ∈ Finset.univ.erase i, b k * x k := fun β =>
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hrest_cnt :
        ((Finset.univ.erase i).filter fun k =>
            Function.update a i (b i) k && Function.update b i (a i) k).card =
          ((Finset.univ.erase i).filter fun k => a k && b k).card := by
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_erase]
      exact and_congr_right fun hk => by simp [hk.1]
    have hrest_dot :
        ∑ k ∈ Finset.univ.erase i, Function.update b i (a i) k * x k =
          ∑ k ∈ Finset.univ.erase i, b k * x k :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    rw [Matrix.smul_apply, smul_eq_mul,
      hsplit_hp a b (Function.update y i false) (Function.update x i false) (hoff_upd false false),
      hsplit_hp a b (Function.update y i true) (Function.update x i false) (hoff_upd true false),
      hsplit_hp a b (Function.update y i false) (Function.update x i true) (hoff_upd false true),
      hsplit_hp a b (Function.update y i true) (Function.update x i true) (hoff_upd true true),
      hsplit_hp (Function.update a i (b i)) (Function.update b i (a i)) y x hoff_rhs,
      hrest_upd false, hrest_upd true, hrest_cnt, hrest_dot]
    simp only [Function.update_self]
    have h2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    generalize Complex.I ^ ((Finset.univ.erase i).filter fun k => a k && b k).card *
      (signVal (∑ k ∈ Finset.univ.erase i, b k * x k) : ℂ) = C
    cases a i <;> cases b i <;> cases y i <;> cases x i <;>
      simp only [Bool.and_false, Bool.and_true,
        Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, pow_zero, pow_one,
        mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
        Complex.ofReal_inv] <;>
      ring_nf <;> norm_num [inv_pow, h2sq] <;> ring
  · -- Off-wire mismatch: both sides are `0`!
    push Not at hoff
    rcases hoff with ⟨j₀, hj₀i, hj₀ne⟩
    have hzero_l : ∀ α β : Bool,
        hermPauli a b (Function.update y i α) (Function.update x i β) = 0 := by
      intro α β; rw [hermPauli_apply, ite_eq_right]
      intro h; apply hj₀ne
      have := congrFun h j₀
      simpa [hj₀i, bool_add_eq'] using this
    have hzero_r : hermPauli (Function.update a i (b i)) (Function.update b i (a i)) y x = 0 := by
      rw [hermPauli_apply, ite_eq_right]
      intro h; apply hj₀ne
      have := congrFun h j₀
      simpa [hj₀i, bool_add_eq'] using this
    simp only [hzero_l, Matrix.smul_apply, smul_eq_mul, hzero_r, mul_zero, add_zero, zero_mul]

/-! ### Symplectic Pauli reduction to `Z_{m - 1}` -/

/-- Any non-identity signed Hermitian Pauli string `± P_{a, b}` on `m + 1` qubits is
Clifford-conjugate to `Z_m` (`hermPauli 0 (Pi.single (Fin.last m) true)`). -/
theorem exists_clifford_conj_eq_pauliZ_last {m : ℕ} (s : Bool) (a b : Fin (m + 1) → Bool)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ C ∈ CliffordGroup (m + 1),
      C.1 * ((signVal s : ℂ) • hermPauli a b) * C.1ᴴ =
        hermPauli 0 (Pi.single (Fin.last m) true) := by
  -- Step 1: Turn every `a i = true` coordinate into a pure `Z` coordinate using `S` then `H`.
  have hstep1 : ∀ (k : ℕ) (hk : k ≤ m + 1) (s₀ : Bool) (a₀ b₀ : Fin (m + 1) → Bool),
      (a₀ ≠ 0 ∨ b₀ ≠ 0) →
      (∀ i : Fin (m + 1), k ≤ i.1 → a₀ i = false) →
      ∃ C ∈ CliffordGroup (m + 1), ∃ s₁ : Bool, ∃ b₁ : Fin (m + 1) → Bool,
        b₁ ≠ 0 ∧ C.1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * C.1ᴴ =
          (signVal s₁ : ℂ) • hermPauli 0 b₁ := by
    intro k
    induction k with
    | zero =>
      intro _ s₀ a₀ b₀ hne₀ hzero
      have ha0 : a₀ = 0 := funext fun i => hzero i (Nat.zero_le _)
      have hb0 : b₀ ≠ 0 := hne₀.resolve_left (not_not.mpr ha0)
      exact ⟨1, one_mem _, s₀, b₀, hb0, by rw [ha0]; simp⟩
    | succ k ih =>
      intro hk s₀ a₀ b₀ hne₀ hzero
      let idx : Fin (m + 1) := ⟨k, hk⟩
      by_cases hai : a₀ idx = false
      · refine ih (by omega) s₀ a₀ b₀ hne₀ fun i hi => ?_
        by_cases hik : i.1 = k
        · have : i = idx := Fin.ext hik; rw [this, hai]
        · exact hzero i (by omega)
      · have hait : a₀ idx = true := by cases h : a₀ idx <;> simp_all
        -- If `b₀ idx = true`, apply `S` on `idx` to clear `b₀ idx` to `false`; then apply `H`!
        obtain ⟨C₁, hC₁, s₁, a₁, b₁, ha₁, hb₁, hconj1, hpres⟩ :
            ∃ C₁ ∈ CliffordGroup (m + 1), ∃ s₁ a₁ b₁,
              a₁ idx = true ∧ b₁ idx = false ∧
              C₁.1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * C₁.1ᴴ =
                (signVal s₁ : ℂ) • hermPauli a₁ b₁ ∧
              (∀ i : Fin (m + 1), k + 1 ≤ i.1 → a₁ i = false) := by
          by_cases hbi : b₀ idx = false
          · exact ⟨1, one_mem _, s₀, a₀, b₀, hait, hbi, by simp, hzero⟩
          · have hbit : b₀ idx = true := by cases h : b₀ idx <;> simp_all
            refine ⟨place (singleWire idx) phaseS,
              place_mem_cliffordGroup _ phaseS_mem_cliffordGroup,
              s₀ ^^ (a₀ idx && b₀ idx), a₀, Function.update b₀ idx (a₀ idx ^^ b₀ idx),
              hait, by simp [hait, hbit], ?_, hzero⟩
            rw [Matrix.mul_smul, Matrix.smul_mul, place_phaseS_conj_hermPauli, smul_smul]
            congr 1; exact_mod_cast (signVal_xor _ _).symm
        -- Apply `H` on `idx` to turn `(a₁ idx = true, b₁ idx = false)` into `(false, true)`.
        let C₂ : Gate (m + 1) := place (singleWire idx) Gate.hadamard
        have hC₂ : C₂ ∈ CliffordGroup (m + 1) :=
          place_mem_cliffordGroup _ hadamard_mem_cliffordGroup
        let a₂ := Function.update a₁ idx (b₁ idx)
        let b₂ := Function.update b₁ idx (a₁ idx)
        have hconj2 : (C₂ * C₁).1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * (C₂ * C₁).1ᴴ =
            (signVal (s₁ ^^ (a₁ idx && b₁ idx)) : ℂ) • hermPauli a₂ b₂ := by
          have hmul : (C₂ * C₁).1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * (C₂ * C₁).1ᴴ =
              C₂.1 * (C₁.1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * C₁.1ᴴ) * C₂.1ᴴ := by
            simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
          rw [hmul, hconj1, Matrix.mul_smul, Matrix.smul_mul, place_hadamard_conj_hermPauli,
            smul_smul]
          congr 1; exact_mod_cast (signVal_xor _ _).symm
        have hb₂_ne : b₂ ≠ 0 := by
          intro h0; have := congrFun h0 idx
          simp [b₂, ha₁, bool_zero_eq'] at this
        have ha₂_zero : ∀ i : Fin (m + 1), k ≤ i.1 → a₂ i = false := by
          intro i hi
          by_cases hik : i = idx
          · subst hik; simp [a₂, hb₁]
          · have hne' : i.1 ≠ k := fun h => hik (Fin.ext h)
            simp [a₂, hik, hpres i (by omega)]
        rcases ih (by omega) (s₁ ^^ (a₁ idx && b₁ idx)) a₂ b₂ (Or.inr hb₂_ne) ha₂_zero with
          ⟨C₃, hC₃, s₃, b₃, hb₃, hconj3⟩
        refine ⟨C₃ * (C₂ * C₁), mul_mem hC₃ (mul_mem hC₂ hC₁), s₃, b₃, hb₃, ?_⟩
        have hmul : (C₃ * (C₂ * C₁)).1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) *
            (C₃ * (C₂ * C₁)).1ᴴ =
            C₃.1 * ((C₂ * C₁).1 * ((signVal s₀ : ℂ) • hermPauli a₀ b₀) * (C₂ * C₁).1ᴴ) * C₃.1ᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
        rw [hmul, hconj2, hconj3]
  rcases hstep1 (m + 1) le_rfl s a b hne (fun i hi => absurd i.isLt (not_lt.mpr hi)) with
    ⟨C₁, hC₁, s₁, b₁, hb₁, hconj1⟩
  -- Step 2: Pick a pivot wire `j₀` with `b₁ j₀ = true` and clear other `b₁ i = true` via `CNOT`.
  have hex_piv : ∃ j₀ : Fin (m + 1), b₁ j₀ = true := by
    by_contra hall; push Not at hall
    exact hb₁ (funext fun j => by cases h : b₁ j <;> simp_all [bool_zero_eq'])
  rcases hex_piv with ⟨j₀, hj₀⟩
  have hstep2 : ∀ (k : ℕ) (hk : k ≤ m + 1) (b₀ : Fin (m + 1) → Bool),
      b₀ j₀ = true →
      (∀ i : Fin (m + 1), k ≤ i.1 → i ≠ j₀ → b₀ i = false) →
      ∃ C ∈ CliffordGroup (m + 1),
        C.1 * hermPauli 0 b₀ * C.1ᴴ = hermPauli 0 (Pi.single j₀ true) := by
    intro k
    induction k with
    | zero =>
      intro _ b₀ hb₀ hall
      have heq : b₀ = Pi.single j₀ true := by
        funext i
        by_cases hi : i = j₀
        · subst hi; simp [hb₀]
        · simp [Pi.single_eq_of_ne hi, hall i (Nat.zero_le _) hi, bool_zero_eq']
      exact ⟨1, one_mem _, by rw [heq]; simp⟩
    | succ k ih =>
      intro hk b₀ hb₀ hall
      let idx : Fin (m + 1) := ⟨k, hk⟩
      by_cases hcond : idx = j₀ ∨ b₀ idx = false
      · refine ih (by omega) b₀ hb₀ fun i hi hij => ?_
        by_cases hik : i.1 = k
        · have heq : i = idx := Fin.ext hik
          subst heq
          exact hcond.resolve_left hij
        · exact hall i (by omega) hij
      · push Not at hcond
        rcases hcond with ⟨hneq, htrue⟩
        have hbt : b₀ idx = true := by cases h : b₀ idx <;> simp_all
        let C_cnot : Gate (m + 1) := place (pairWire idx j₀ hneq) Gate.cnot
        have hCc : C_cnot ∈ CliffordGroup (m + 1) :=
          place_mem_cliffordGroup _ cnot_mem_cliffordGroup
        let b' : Fin (m + 1) → Bool := Function.update b₀ idx (b₀ idx ^^ b₀ j₀)
        have hb'j : b' j₀ = true := by simp [b', hneq.symm, hb₀]
        have hb'all : ∀ i : Fin (m + 1), k ≤ i.1 → i ≠ j₀ → b' i = false := by
          intro i hi hij
          by_cases hik : i = idx
          · subst hik; simp [b', hbt, hb₀]
          · have hne' : i.1 ≠ k := fun h => hik (Fin.ext h)
            simp [b', hik, hall i (by omega) hij]
        rcases ih (by omega) b' hb'j hb'all with ⟨C₂, hC₂, hconj2⟩
        refine ⟨C₂ * C_cnot, mul_mem hC₂ hCc, ?_⟩
        have hmul : (C₂ * C_cnot).1 * hermPauli 0 b₀ * (C₂ * C_cnot).1ᴴ =
            C₂.1 * (C_cnot.1 * hermPauli 0 b₀ * C_cnot.1ᴴ) * C₂.1ᴴ := by
          simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
        rw [hmul, place_cnot_conj_pauliZ, hconj2]
  rcases hstep2 (m + 1) le_rfl b₁ hj₀ (fun i hi _ => absurd i.isLt (not_lt.mpr hi)) with
    ⟨C₂, hC₂, hconj2⟩
  -- Step 3: Swap wire `j₀` to `Fin.last m`!
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
  let C₃ : Gate (m + 1) := wirePermGate σ
  have hC₃ : C₃ ∈ CliffordGroup (m + 1) := wirePermGate_mem_cliffordGroup σ
  have hconj3 : C₃.1 * hermPauli 0 (Pi.single j₀ true) * C₃.1ᴴ =
      hermPauli 0 (Pi.single (Fin.last m) true) := by
    have hspec : C₃.1 * hermPauli 0 (Pi.single j₀ true) * C₃.1ᴴ =
        hermPauli ((0 : Fin (m + 1) → Bool) ∘ σ.symm) (Pi.single j₀ true ∘ σ.symm) := by
      ext y x
      have hW : ∀ u v : Fin (m + 1) → Bool,
          C₃.1 u v = if u = v ∘ σ.symm then 1 else 0 := wirePermGate_apply σ
      have hWh : ∀ u v : Fin (m + 1) → Bool,
          C₃.1ᴴ u v = if v = u ∘ σ.symm then 1 else 0 := fun u v => by
        rw [conjTranspose_apply, hW]; split_ifs <;> simp
      rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ) (fun w _ hw => by
        rw [hWh, ite_eq_right (fun heq => hw (by rw [heq]; ext i; simp)), mul_zero]) (by simp)]
      rw [hWh, ite_eq_left (by ext i; simp), mul_one, Matrix.mul_apply,
        Finset.sum_eq_single (y ∘ σ) (fun w _ hw => by
          rw [hW, ite_eq_right (fun heq => hw (by rw [heq]; ext i; simp)), zero_mul]) (by simp)]
      rw [hW, ite_eq_left (by ext i; simp), one_mul, hermPauli_apply, hermPauli_apply]
      have h0 : (0 : Fin (m + 1) → Bool) ∘ σ.symm = 0 := rfl
      rw [h0, bitOverlapCount_zero_left, bitOverlapCount_zero_left, add_zero, add_zero]
      have hiff : (x ∘ σ = y ∘ σ) ↔ x = y :=
        ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), fun h => by rw [h]⟩
      have hdot : Pi.single j₀ true ⬝ᵥ (x ∘ σ) = (Pi.single j₀ true ∘ σ.symm) ⬝ᵥ x := by
        simp only [dotProduct]
        exact Fintype.sum_equiv σ _ _ fun i => by simp
      rw [if_congr hiff rfl rfl, hdot]
    rw [hspec]
    have h0 : (0 : Fin (m + 1) → Bool) ∘ σ.symm = 0 := rfl
    have hsing : Pi.single j₀ true ∘ σ.symm = Pi.single (Fin.last m) true := by
      funext k
      simp only [Function.comp_apply, σ, Equiv.symm_swap]
      by_cases hk : k = Fin.last m
      · subst hk; simp
      · have hne' : Equiv.swap j₀ (Fin.last m) k ≠ j₀ := by
          intro h; apply hk
          have := congrArg (Equiv.swap j₀ (Fin.last m)) h
          simpa using this
        simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne']
    rw [h0, hsing]
  -- Step 4: Fix the sign `s₁` using `X_{last}` if `s₁ = true`!
  let C₄ : Gate (m + 1) := if s₁ then hermPauliGate (Pi.single (Fin.last m) true) 0 else 1
  have hC₄ : C₄ ∈ CliffordGroup (m + 1) := by
    by_cases hs : s₁
    · simp [C₄, hs, hermPauliGate_mem_cliffordGroup]
    · simp [C₄, hs]
  have hconj4 : C₄.1 * ((signVal s₁ : ℂ) • hermPauli 0 (Pi.single (Fin.last m) true)) * C₄.1ᴴ =
      hermPauli 0 (Pi.single (Fin.last m) true) := by
    cases s₁
    · simp [C₄]
    · simp only [C₄, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, hermPauliGate_coe,
        (hermPauli_isHermitian _ _).eq]
      rw [hermPauli_comm, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hermPauli_mul_self,
        Matrix.mul_one]
      have hdot : Pi.single (Fin.last m) true ⬝ᵥ Pi.single (Fin.last m) true +
          (0 : Fin (m + 1) → Bool) ⬝ᵥ (0 : Fin (m + 1) → Bool) = true := by
        rw [pi_single_dotProduct, Pi.single_eq_same]
        have h0 : (0 : Fin (m + 1) → Bool) ⬝ᵥ (0 : Fin (m + 1) → Bool) = false := by
          simp [dotProduct, bool_mul_eq', bool_zero_eq']
        rw [h0]; rfl
      rw [hdot]; simp
  refine ⟨C₄ * (C₃ * (C₂ * C₁)), mul_mem hC₄ (mul_mem hC₃ (mul_mem hC₂ hC₁)), ?_⟩
  have hassoc : (C₄ * (C₃ * (C₂ * C₁))).1 * ((signVal s : ℂ) • hermPauli a b) *
      (C₄ * (C₃ * (C₂ * C₁))).1ᴴ =
      C₄.1 * (C₃.1 * (C₂.1 * (C₁.1 * ((signVal s : ℂ) • hermPauli a b) * C₁.1ᴴ) * C₂.1ᴴ) *
        C₃.1ᴴ) * C₄.1ᴴ := by
    simp only [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, hconj1, Matrix.mul_smul, Matrix.smul_mul, hconj2, Matrix.mul_smul, Matrix.smul_mul,
    hconj3, hconj4]

/-! ### Eigenstate characterization and peeling off a `|0⟩` factor -/

/-- A normalized pure state has `pauliExpect ψ a b = signVal s` iff it is a `+1` eigenstate of
`(signVal s) • hermPauli a b`. -/
theorem pauliExpect_eq_signVal_iff {n : ℕ} (ψ : PureState n) (s : Bool) (a b : Fin n → Bool) :
    pauliExpect ψ a b = signVal s ↔
      ((signVal s : ℂ) • hermPauli a b) *ᵥ ψ.vec.ofLp = ψ.vec.ofLp := by
  let P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (signVal s : ℂ) • hermPauli a b
  have hPunit : P ∈ unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [P, star_eq_conjTranspose, conjTranspose_smul, (hermPauli_isHermitian a b).eq,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hermPauli_mul_self]
    have hs : star (signVal s : ℂ) * (signVal s : ℂ) = 1 := by
      cases s <;> simp
    rw [hs, one_smul]
  let φ : Qubits n := unitaryEquiv ⟨P, hPunit⟩ ψ.vec
  have hφnorm : ‖φ‖ = 1 := by
    rw [(unitaryEquiv ⟨P, hPunit⟩).norm_map, ψ.norm_eq_one]
  have hinner : @inner ℂ _ _ ψ.vec φ = (signVal s * pauliExpect ψ a b : ℝ) := by
    have h1 : @inner ℂ _ _ ψ.vec φ = (pureState ψ.vec * P).trace := by
      rw [trace_pureState_mul_eq_inner]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, φ, unitaryEquiv_apply,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, show P = (signVal s : ℂ) • hermPauli a b from rfl, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, trace_pureState_mul_hermPauli_eq_ofReal]
    push_cast; rfl
  have hnorm_sub : ‖φ - ψ.vec‖ ^ 2 = 2 - 2 * (signVal s * pauliExpect ψ a b) := by
    rw [norm_sub_sq (𝕜 := ℂ), hφnorm, ψ.norm_eq_one]
    have hre : RCLike.re (@inner ℂ _ _ φ ψ.vec) = signVal s * pauliExpect ψ a b := by
      rw [← inner_conj_symm, RCLike.conj_re, hinner]
      simp
    rw [hre]; ring
  constructor
  · intro hexp
    have h0 : ‖φ - ψ.vec‖ ^ 2 = 0 := by
      rw [hnorm_sub, hexp, signVal_mul_self]; ring
    have hsub : φ - ψ.vec = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hfeq : φ = ψ.vec := sub_eq_zero.mp hsub
    change P *ᵥ ψ.vec.ofLp = ψ.vec.ofLp
    simpa [φ, unitaryEquiv_apply] using congrArg WithLp.ofLp hfeq
  · intro heig
    have heig' : P *ᵥ ψ.vec.ofLp = ψ.vec.ofLp := heig
    have hφeq : φ = ψ.vec := WithLp.ofLp_injective 2 (by simpa [φ, unitaryEquiv_apply] using heig')
    have h0 : ‖φ - ψ.vec‖ ^ 2 = 0 := by rw [hφeq, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hnorm_sub] at h0
    have h1 : signVal s * pauliExpect ψ a b = 1 := by linarith
    have := congrArg (signVal s * ·) h1
    rw [← mul_assoc, signVal_mul_self, one_mul, mul_one] at this
    exact this

theorem abs_pauliExpect_eq_one_iff {n : ℕ} (ψ : PureState n) (a b : Fin n → Bool) :
    |pauliExpect ψ a b| = 1 ↔
      ∃ s : Bool, ((signVal s : ℂ) • hermPauli a b) *ᵥ ψ.vec.ofLp = ψ.vec.ofLp := by
  constructor
  · intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · exact ⟨false, (pauliExpect_eq_signVal_iff ψ false a b).mp (by simpa using hpos)⟩
    · exact ⟨true, (pauliExpect_eq_signVal_iff ψ true a b).mp (by simpa using hneg)⟩
  · rintro ⟨s, hs⟩
    rw [(pauliExpect_eq_signVal_iff ψ s a b).mpr hs, abs_signVal]

/-- If `ψ : PureState (m + 1)` is stabilized by `Z_m`, then `ψ = tensorState φ (zeroState 1)` for
a unique `φ : PureState m`. -/
theorem eq_tensorState_zero_of_stabilized_pauliZ_last {m : ℕ} (ψ : PureState (m + 1))
    (hZ : hermPauli 0 (Pi.single (Fin.last m) true) *ᵥ ψ.vec.ofLp = ψ.vec.ofLp) :
    ∃ φ : PureState m, ψ = tensorState φ (zeroState 1) := by
  have hvanish : ∀ x : Fin (m + 1) → Bool, x (Fin.last m) = true → ψ.vec.ofLp x = 0 := by
    intro x hx
    have hrow := congrFun hZ x
    rw [mulVec, dotProduct, Finset.sum_eq_single x (fun z _ hz => by
      rw [hermPauli_apply, add_zero, ite_eq_right hz, zero_mul]) (by simp)] at hrow
    have hdot : Pi.single (Fin.last m) true ⬝ᵥ x = true := by
      rw [pi_single_dotProduct, hx]
    rw [hermPauli_apply, add_zero, ite_eq_left rfl, bitOverlapCount_zero_left, pow_zero, one_mul,
      hdot, signVal_true, Complex.ofReal_neg, Complex.ofReal_one] at hrow
    have h2 : (2 : ℂ) * ψ.vec.ofLp x = 0 := by linear_combination -hrow
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  let φvec : Qubits m := WithLp.toLp 2 fun u => ψ.vec.ofLp (Fin.append u (fun _ => false))
  have hφnorm : ‖φvec‖ = 1 := by
    have hsq : ‖φvec‖ ^ 2 = ‖ψ.vec‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      symm
      rw [(Fintype.sum_equiv (Fin.appendEquiv m 1).symm
        (fun x : Fin (m + 1) → Bool => ‖ψ.vec.ofLp x‖ ^ 2)
        (fun p : (Fin m → Bool) × (Fin 1 → Bool) => ‖ψ.vec.ofLp (Fin.append p.1 p.2)‖ ^ 2)
        fun x => by
          change ‖ψ.vec.ofLp x‖ ^ 2 = ‖ψ.vec.ofLp (Fin.append (fstBits x) (sndBits x))‖ ^ 2
          rw [append_fstBits_sndBits]).trans (Fintype.sum_prod_type _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
        (fun b : Fin 1 → Bool => ‖ψ.vec.ofLp (Fin.append u b)‖ ^ 2)
        (fun b : Bool => ‖ψ.vec.ofLp (Fin.append u (fun _ => b))‖ ^ 2)
        fun b => by
          have hb : b = fun _ => b 0 := funext fun k => by rw [Fin.eq_zero k]
          conv_lhs => rw [hb]
          rfl]
      rw [Fintype.sum_bool]
      have ht : ψ.vec.ofLp (Fin.append u (fun _ => true)) = 0 := by
        refine hvanish _ ?_
        have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp)
        rw [hlast, Fin.append_right]
      simp [φvec, ht]
    rw [ψ.norm_eq_one, one_pow] at hsq
    have hnn : 0 ≤ ‖φvec‖ := norm_nonneg _
    nlinarith
  refine ⟨⟨φvec, hφnorm⟩, ?_⟩
  ext x
  rw [tensorState_vec, tensorVec_apply, zeroState_vec, ket_apply]
  change ψ.vec.ofLp x = ψ.vec.ofLp (Fin.append (fstBits x) (fun _ => false)) *
    if sndBits x = fun _ => false then 1 else 0
  cases hlast : x (Fin.last m)
  · have hsnd : sndBits x = fun _ => false := by
      funext k; rw [Fin.eq_zero k, sndBits_apply]
      have hlast_eq : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
      rw [hlast_eq, hlast]
    rw [ite_eq_left hsnd, mul_one, ← hsnd, append_fstBits_sndBits]
  · have hsnd : sndBits x ≠ fun _ => false := by
      intro h
      have := congrFun h 0
      simp only [sndBits_apply, Fin.natAdd] at this
      have hlast' : x (Fin.last m) = false := by
        simpa [Fin.last] using this
      rw [hlast] at hlast'
      exact Bool.noConfusion hlast'
    rw [ite_eq_right hsnd, mul_zero, hvanish x hlast]


end Papers.arxiv_2409_06659
