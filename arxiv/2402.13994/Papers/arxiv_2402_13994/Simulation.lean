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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_13994.Defs
public import Papers.arxiv_2402_13994.StabilizerTheory
public import Papers.arxiv_2402_13994.SymplecticAction
public import Papers.arxiv_2402_13994.TableauModel

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13994.AbelianStructure
import Papers.arxiv_2402_13994.Gates
import Papers.arxiv_2402_13994.GeneratingSet
import Papers.arxiv_2402_13994.PauliClifford

/-!
# Generalized Gottesman–Knill Theorem over Finite Abelian Groups

This module proves the Section 3 Generalized Gottesman–Knill theorem (`main.tex:393-396`) of
Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki, *Clifford circuits over non-cyclic
abelian groups* (`arXiv:2402.13994`), unconditionally under standard Lean axioms.

Combining the computable classical tableau simulator in `TableauModel.lean` with Theorem
`main-theorem-1` (`clifford_generating_set_theorem`) and the stabilizer theory in
`StabilizerTheory.lean` (including intermediate projective Pauli measurements via
`stabilizer_pauli_measurement_update`), we prove exact Born-rule soundness of Hermite normal form
readout (`simMeasureProb_sound`) and the polynomial-time classical simulation theorems.

## Main results

- `simMeasureProb_sound`: exact equality of the computable rational readout `simMeasureProb` with
  `Cslib.Quantum.measureProb` for any stabilizer state over `ModGroup q`.
- `gottesman_knill_elementary_circuit`: exact classical simulation of every elementary Clifford
  circuit $L$ over any finite abelian group $G$ in $O((|L| + 1)(\log |G| + 1)^3)$ integer ops.
- `gottesman_knill_clifford_simulation`: Section 3 Theorem (`main.tex:393-396`) — every Clifford
  operator $U \in \mathrm{Cliff}(G)$ can be classically simulated on $\ket{1}$ with exact
  Born-rule probabilities `Cslib.Quantum.measureProb` in $O((\log |G| + 1)^4)$ integer ops
  (via Theorem `main-theorem-1`).
- `gottesman_knill_intermediate_measurement_step`: exact stabilizer evolution under arbitrary
  interleaved Clifford gates and intermediate finite-order projective Pauli measurements
  (`main.tex:395`).

## References

- Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
  *Clifford circuits over non-cyclic abelian groups*, `arXiv:2402.13994`, Section 3.
- M. Van den Nest, *Efficient classical simulations of quantum Fourier transforms and normalizer
  circuits over Abelian groups*, Quantum Inf. Comput. 13 (2013), 1007–1037.
- J. Bermejo-Vega and M. Van den Nest, *Classical simulations of Abelian-group normalizer
  circuits with intermediate measurements*, Quantum Inf. Comput. 14 (2014), 181–216.
-/

public section

namespace Papers.arxiv_2402_13994

open Cslib.Quantum

/-! ### Auxiliary lemmas for ordered products in abelian subgroups -/

/-- Lift an ordered `List.finRange` product of elements in a commutative subgroup `S` to a
`Finset.prod` inside `S`. -/
private theorem list_finRange_prod_eq_sub_prod {α : Type*} [Group α] {m : ℕ}
    {S : Subgroup α} (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (f : Fin m → α) (hf : ∀ i, f i ∈ S) :
    let _ : CommGroup S :=
      { (inferInstance : Group S) with
        mul_comm := fun x y ↦ Subtype.ext (hcomm x.1 x.2 y.1 y.2) }
    ((List.finRange m).map f).prod = (∏ i : Fin m, (⟨f i, hf i⟩ : S) : S).1 := by
  let : CommGroup S :=
    { (inferInstance : Group S) with
      mul_comm := fun x y ↦ Subtype.ext (hcomm x.1 x.2 y.1 y.2) }
  have hlift : ∀ (L : List (Fin m)),
      (L.map f).prod = ((L.map (fun i ↦ (⟨f i, hf i⟩ : S))).prod : S).1 := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih => simp [ih]
  rw [hlift (List.finRange m)]
  congr 1

/-- Integer power of a product of two commuting group elements. -/
private theorem commute_mul_zpow {α : Type*} [Group α] {a b : α} (h : Commute a b) (n : ℤ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, zpow_add_one, ih]
    have hk : Commute (b ^ (k : ℤ)) a := h.symm.zpow_left _
    rw [mul_assoc, ← mul_assoc (b ^ (k : ℤ)), hk.eq, mul_assoc, ← mul_assoc]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, zpow_sub_one, ih, mul_inv_rev, ← h.inv_left.inv_right.eq]
    have hk : Commute (b ^ (-(k : ℤ))) a⁻¹ := (h.symm.zpow_left _).inv_right
    rw [mul_assoc, ← mul_assoc (b ^ (-(k : ℤ))), hk.eq, mul_assoc, ← mul_assoc]

/-! ### Soundness of Hermite reduction and computable Born-rule readout -/

/-- Joint integer-shift and Pauli-product linear combination of $2d$ rows. -/
private noncomputable def evalCombo {d : ℕ} (q : Fin d → ℕ) [∀ k, NeZero (q k)] (q₀ : ℕ)
    (hq : ∀ k, 0 < q k ∧ q k ∣ q₀) (rows : Fin (2 * d) → PauliRow d)
    (c : Fin (2 * d) → ℤ) : (Fin d → ℤ) × UnitaryOp (ModGroup q) :=
  (fun j ↦ ∑ i : Fin (2 * d), c i * (rows i).xVec j,
   ((List.finRange (2 * d)).map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ (c i))).prod)

/-- Helper: in a commutative ambient subgroup, an `SL₂(ℤ)` / `GL₂(ℤ)` update on two distinct rows
preserves `Set.range (evalCombo ...)`. -/
private theorem evalCombo_range_bezout {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    {S : Subgroup (UnitaryOp (ModGroup q))} (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {rows : Fin (2 * d) → PauliRow d} (hmem : ∀ i, evalPauliRow q q₀ hq (rows i) ∈ S)
    {a b : Fin (2 * d)} (hab : a ≠ b) (j : Fin d) :
    (∀ i, evalPauliRow q q₀ hq (bezoutRowStep q q₀ rows a b j i) ∈ S) ∧
    Set.range (evalCombo q q₀ hq (bezoutRowStep q q₀ rows a b j)) =
      Set.range (evalCombo q q₀ hq rows) := by
  by_cases hv : (rows b).xVec j = 0
  · rw [bezoutRowStep_of_xVec_eq_zero q q₀ rows a b j hv]
    exact ⟨hmem, rfl⟩
  · rw [bezoutRowStep_of_xVec_ne_zero q q₀ rows a b j hv]
    set ra := rows a
    set rb := rows b
    set u := ra.xVec j
    set v := rb.xVec j
    set g : ℤ := (Int.gcd u v : ℤ)
    set α := Int.gcdA u v
    set β := Int.gcdB u v
    set p := -(v / g)
    set s := u / g
    set ra' := mulPauliRow q q₀ (zpowPauliRow q q₀ ra α) (zpowPauliRow q q₀ rb β)
    set rb' := mulPauliRow q q₀ (zpowPauliRow q q₀ ra p) (zpowPauliRow q q₀ rb s)
    set rows' := Function.update (Function.update rows a ra') b rb'
    have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right u hv)
    have hgu : g ∣ u := Int.gcd_dvd_left u v
    have hgv : g ∣ v := Int.gcd_dvd_right u v
    have hdet : α * s - β * p = 1 := by
      have hbez : g = u * α + v * β := Int.gcd_eq_gcd_ab u v
      have hu : g * s = u := Int.mul_ediv_cancel' hgu
      have hv' : g * (-p) = v := by simp only [p, neg_neg]; exact Int.mul_ediv_cancel' hgv
      have hmul : g * (α * s - β * p) = g * 1 := by
        calc g * (α * s - β * p) = (g * s) * α + (g * (-p)) * β := by ring
          _ = u * α + v * β := by rw [hu, hv']
          _ = g * 1 := by rw [← hbez, mul_one]
      exact mul_left_cancel₀ hg_pos.ne' hmul
    have hmem' : ∀ i, evalPauliRow q q₀ hq (rows' i) ∈ S := by
      intro i
      by_cases hib : i = b
      · rw [hib]; simp only [rows', Function.update_self]
        rw [evalPauliRow_mul hq₀ hq, evalPauliRow_zpow hq₀ hq, evalPauliRow_zpow hq₀ hq]
        exact S.mul_mem (S.zpow_mem (hmem a) p) (S.zpow_mem (hmem b) s)
      · by_cases hia : i = a
        · rw [hia]; simp only [rows', Function.update_of_ne hab, Function.update_self]
          rw [evalPauliRow_mul hq₀ hq, evalPauliRow_zpow hq₀ hq, evalPauliRow_zpow hq₀ hq]
          exact S.mul_mem (S.zpow_mem (hmem a) α) (S.zpow_mem (hmem b) β)
        · simp only [rows', Function.update_of_ne hib, Function.update_of_ne hia]
          exact hmem i
    have hcomm_ab : Commute (evalPauliRow q q₀ hq ra) (evalPauliRow q q₀ hq rb) :=
      hcomm _ (hmem a) _ (hmem b)
    have hpair_prod : ∀ (c : Fin (2 * d) → ℤ),
        evalCombo q q₀ hq rows' c =
          evalCombo q q₀ hq rows
            (Function.update (Function.update c a (c a * α + c b * p)) b (c a * β + c b * s)) := by
      intro c
      let c' := Function.update (Function.update c a (c a * α + c b * p)) b (c a * β + c b * s)
      have hsplit_sum : ∀ (f : Fin (2 * d) → ℤ),
          ∑ i : Fin (2 * d), f i = f a + f b +
            ∑ i ∈ (Finset.univ.erase a).erase b, f i := fun f ↦ by
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hb_mem, add_assoc]
      apply Prod.ext
      · ext k
        change ∑ i, c i * (rows' i).xVec k = ∑ i, c' i * (rows i).xVec k
        rw [hsplit_sum, hsplit_sum]
        have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, c i * (rows' i).xVec k =
            ∑ i ∈ (Finset.univ.erase a).erase b, c' i * (rows i).xVec k := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [rows', c', hib, hia]
        rw [hrest]
        simp only [rows', c', Function.update_of_ne hab, Function.update_self, ra', rb',
          mulPauliRow_xVec, zpowPauliRow_xVec]
        ring
      · let : CommGroup S :=
          { (inferInstance : Group S) with
            mul_comm := fun x y ↦ Subtype.ext (hcomm x.1 x.2 y.1 y.2) }
        have hf1 : ∀ i, evalPauliRow q q₀ hq (rows' i) ^ c i ∈ S :=
          fun i ↦ S.zpow_mem (hmem' i) _
        have hf2 : ∀ i, evalPauliRow q q₀ hq (rows i) ^ c' i ∈ S :=
          fun i ↦ S.zpow_mem (hmem i) _
        change ((List.finRange (2 * d)).map (fun i ↦ evalPauliRow q q₀ hq (rows' i) ^ c i)).prod =
          ((List.finRange (2 * d)).map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ c' i)).prod
        rw [list_finRange_prod_eq_sub_prod hcomm _ hf1,
          list_finRange_prod_eq_sub_prod hcomm _ hf2]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ hb_mem,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ _ hb_mem]
        have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
              (⟨evalPauliRow q q₀ hq (rows' i) ^ c i, hf1 i⟩ : S) =
            ∏ i ∈ (Finset.univ.erase a).erase b,
              (⟨evalPauliRow q q₀ hq (rows i) ^ c' i, hf2 i⟩ : S) := by
          refine Finset.prod_congr rfl fun i hi ↦ Subtype.ext ?_
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [rows', c', hib, hia]
        rw [hrest, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
          ← mul_assoc, ← mul_assoc]
        congr 1
        simp only [rows', c', Function.update_of_ne hab, Function.update_self, ra', rb']
        rw [evalPauliRow_mul hq₀ hq, evalPauliRow_mul hq₀ hq, evalPauliRow_zpow hq₀ hq,
          evalPauliRow_zpow hq₀ hq, evalPauliRow_zpow hq₀ hq, evalPauliRow_zpow hq₀ hq]
        have hc1 : Commute (evalPauliRow q q₀ hq ra ^ α) (evalPauliRow q q₀ hq rb ^ β) :=
          (hcomm_ab.zpow_left α).zpow_right β
        have hc2 : Commute (evalPauliRow q q₀ hq ra ^ p) (evalPauliRow q q₀ hq rb ^ s) :=
          (hcomm_ab.zpow_left p).zpow_right s
        rw [commute_mul_zpow hc1, commute_mul_zpow hc2, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          ← zpow_mul]
        have hc3 : Commute (evalPauliRow q q₀ hq rb ^ (β * c a))
            (evalPauliRow q q₀ hq ra ^ (p * c b)) :=
          (hcomm_ab.symm.zpow_left _).zpow_right _
        calc evalPauliRow q q₀ hq ra ^ (α * c a) * evalPauliRow q q₀ hq rb ^ (β * c a) *
              (evalPauliRow q q₀ hq ra ^ (p * c b) * evalPauliRow q q₀ hq rb ^ (s * c b))
            = evalPauliRow q q₀ hq ra ^ (α * c a) *
                (evalPauliRow q q₀ hq rb ^ (β * c a) * evalPauliRow q q₀ hq ra ^ (p * c b)) *
                evalPauliRow q q₀ hq rb ^ (s * c b) := by simp only [mul_assoc]
          _ = evalPauliRow q q₀ hq ra ^ (α * c a) *
                (evalPauliRow q q₀ hq ra ^ (p * c b) * evalPauliRow q q₀ hq rb ^ (β * c a)) *
                evalPauliRow q q₀ hq rb ^ (s * c b) := by rw [hc3.eq]
          _ = (evalPauliRow q q₀ hq ra ^ (α * c a) * evalPauliRow q q₀ hq ra ^ (p * c b)) *
                (evalPauliRow q q₀ hq rb ^ (β * c a) * evalPauliRow q q₀ hq rb ^ (s * c b)) := by
                  simp only [mul_assoc]
          _ = evalPauliRow q q₀ hq ra ^ (c a * α + c b * p) *
                evalPauliRow q q₀ hq rb ^ (c a * β + c b * s) := by
                  rw [← zpow_add, ← zpow_add, show α * c a + p * c b = c a * α + c b * p by ring,
                    show β * c a + s * c b = c a * β + c b * s by ring]
    refine ⟨hmem', ?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, (hpair_prod c).symm⟩
    · rintro _ ⟨c', rfl⟩
      let c := Function.update (Function.update c' a (c' a * s - c' b * p)) b
        (-c' a * β + c' b * α)
      refine ⟨c, ?_⟩
      rw [hpair_prod c]
      congr 1; ext i
      by_cases hib : i = b
      · rw [hib]
        simp only [c, Function.update_self, Function.update_of_ne hab]
        have h1 : (c' a * s - c' b * p) * β + (-c' a * β + c' b * α) * s =
            c' b * (α * s - β * p) := by ring
        rw [h1, hdet, mul_one]
      · by_cases hia : i = a
        · rw [hia]
          simp only [c, Function.update_of_ne hab, Function.update_self]
          have h1 : (c' a * s - c' b * p) * α + (-c' a * β + c' b * α) * p =
              c' a * (α * s - β * p) := by ring
          rw [h1, hdet, mul_one]
        · simp [c, hib, hia]

/-- Soundness of negating row `a` (`zpowPauliRow ... (-1)`): preserves `S` and
`Set.range evalCombo`. -/
private theorem evalCombo_range_negRow {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    {S : Subgroup (UnitaryOp (ModGroup q))}
    {rows : Fin (2 * d) → PauliRow d} (hmem : ∀ i, evalPauliRow q q₀ hq (rows i) ∈ S)
    (a : Fin (2 * d)) :
    let rows' := Function.update rows a (zpowPauliRow q q₀ (rows a) (-1))
    (∀ i, evalPauliRow q q₀ hq (rows' i) ∈ S) ∧
    Set.range (evalCombo q q₀ hq rows') = Set.range (evalCombo q q₀ hq rows) := by
  intro rows'
  have hmem' : ∀ i, evalPauliRow q q₀ hq (rows' i) ∈ S := fun i ↦ by
    by_cases hia : i = a
    · rw [hia]; simp only [rows', Function.update_self]
      rw [evalPauliRow_zpow hq₀ hq]; exact S.zpow_mem (hmem a) (-1)
    · simp only [rows', Function.update_of_ne hia]; exact hmem i
  have hflip : ∀ c : Fin (2 * d) → ℤ,
      evalCombo q q₀ hq rows' c = evalCombo q q₀ hq rows (Function.update c a (-c a)) := by
    intro c
    apply Prod.ext
    · ext k
      change ∑ i : Fin (2 * d), c i * (rows' i).xVec k =
        ∑ i : Fin (2 * d), Function.update c a (-c a) i * (rows i).xVec k
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hia : i = a
      · rw [hia]; simp only [rows', Function.update_self, zpowPauliRow_xVec]; ring
      · simp [rows', hia]
    · change ((List.finRange (2 * d)).map (fun i ↦ evalPauliRow q q₀ hq (rows' i) ^ c i)).prod =
        ((List.finRange (2 * d)).map
          (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ Function.update c a (-c a) i)).prod
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      by_cases hia : i = a
      · rw [hia]; simp only [rows', Function.update_self]
        rw [evalPauliRow_zpow hq₀ hq, ← zpow_mul, neg_one_mul]
      · simp [rows', hia]
  refine ⟨hmem', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨c, rfl⟩; exact ⟨_, (hflip c).symm⟩
  · rintro _ ⟨c', rfl⟩
    refine ⟨Function.update c' a (-c' a), ?_⟩
    rw [hflip]
    congr 1; ext i; by_cases hia : i = a <;> simp [hia]

/-- Main invariant of `hermiteReduce`: the reduced $2d$ rows preserve the joint `(xVec, Pauli)`
image of `augTableau q tab`, have strictly positive upper-triangular pivots in rows $0, \dots,
d - 1$, and vanish identically in `xVec` on rows $d, \dots, 2d - 1$. -/
private theorem hermiteReduce_spec {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    {S : Subgroup (UnitaryOp (ModGroup q))} (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {tab : Fin d → PauliRow d} (htab : ∀ k, evalPauliRow q q₀ hq (tab k) ∈ S) :
    let orig := augTableau q tab
    let red := hermiteReduce q q₀ orig
    (∀ i, evalPauliRow q q₀ hq (red i) ∈ S) ∧
    Set.range (evalCombo q q₀ hq red) = Set.range (evalCombo q q₀ hq orig) ∧
    (∀ j : Fin d, 0 < (red ⟨j.1, by omega⟩).xVec j ∧
      ∀ i : Fin (2 * d), j.1 < i.1 → (red i).xVec j = 0) := by
  intro orig
  have horig_mem : ∀ i, evalPauliRow q q₀ hq (orig i) ∈ S := by
    intro i
    by_cases hi : i.1 < d
    · rw [show orig i = tab ⟨i.1, hi⟩ from augTableau_of_lt q tab hi]; exact htab ⟨i.1, hi⟩
    · rw [show orig i = _ from augTableau_of_ge q tab hi, evalPauliRow_modRow_eq_one hq]
      exact S.one_mem
  have hprefix : ∀ (m : ℕ) (hm : m ≤ d),
      let cur := hermiteReduceAux q q₀ orig m hm
      (∀ i, evalPauliRow q q₀ hq (cur i) ∈ S) ∧
      Set.range (evalCombo q q₀ hq cur) = Set.range (evalCombo q q₀ hq orig) ∧
      (∀ j : Fin d, j.1 < m → 0 < (cur ⟨j.1, by omega⟩).xVec j ∧
        ∀ i : Fin (2 * d), j.1 < i.1 → (cur i).xVec j = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨horig_mem, rfl, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨hmem_m, hrange_m, hhnf_m⟩ := ih (by omega)
      set prev := hermiteReduceAux q q₀ orig m (by omega)
      let j : Fin d := ⟨m, hm⟩
      let a : Fin (2 * d) := ⟨m, by omega⟩
      let targets : List (Fin (2 * d)) := (List.finRange (2 * d)).filter (fun b ↦ m < b.1)
      have htargets_gt : ∀ b ∈ targets, m < b.1 := fun b hb ↦ by
        simpa [targets] using (List.mem_filter.mp hb).2
      have htargets_nd : targets.Nodup := (List.nodup_finRange (2 * d)).filter _
      have hsweep : ∀ (L : List (Fin (2 * d))), L.Nodup → (∀ b ∈ L, m < b.1) →
          let res := L.foldl (fun cur b ↦ bezoutRowStep q q₀ cur a b j) prev
          (∀ i, evalPauliRow q q₀ hq (res i) ∈ S) ∧
          Set.range (evalCombo q q₀ hq res) = Set.range (evalCombo q q₀ hq orig) ∧
          (∀ j' : Fin d, j'.1 < m → 0 < (res ⟨j'.1, by omega⟩).xVec j' ∧
            ∀ i : Fin (2 * d), j'.1 < i.1 → (res i).xVec j' = 0) ∧
          (∀ b ∈ L, (res b).xVec j = 0) := by
        intro L
        induction L using List.reverseRecOn with
        | nil =>
          intro _ _
          exact ⟨hmem_m, hrange_m, hhnf_m, fun _ hb ↦ (List.not_mem_nil hb).elim⟩
        | append_singleton rest b ihL =>
          intro hnd hgt
          have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd).1
          have hb_not_rest : b ∉ rest := by
            intro hmem_r
            exact (List.nodup_append.mp hnd).2.2 b hmem_r b (List.mem_singleton.mpr rfl) rfl
          have hgt_rest : ∀ x ∈ rest, m < x.1 := fun x hx ↦ hgt x (List.mem_append_left _ hx)
          have hb_gt : m < b.1 := hgt b (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega
          obtain ⟨hmem_r, hrange_r, hhnf_r, hzero_r⟩ := ihL hnd_rest hgt_rest
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          set cur := rest.foldl (fun r b ↦ bezoutRowStep q q₀ r a b j) prev
          obtain ⟨hmem_next, hrange_next⟩ :=
            evalCombo_range_bezout hq₀ hq hcomm hmem_r hab j
          refine ⟨hmem_next, hrange_next.trans hrange_r, ?_, ?_⟩
          · intro j' hj'
            have ha_gt : j'.1 < a.1 := hj'
            have hb_gt' : j'.1 < b.1 := lt_trans hj' hb_gt
            have ha0 : (cur a).xVec j' = 0 := (hhnf_r j' hj').2 a ha_gt
            have hb0 : (cur b).xVec j' = 0 := (hhnf_r j' hj').2 b hb_gt'
            have hj'a : (⟨j'.1, by omega⟩ : Fin (2 * d)) ≠ a := fun h ↦ by
              have := congrArg Fin.val h; dsimp [a] at this; omega
            have hj'b : (⟨j'.1, by omega⟩ : Fin (2 * d)) ≠ b := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            constructor
            · by_cases hv0 : (cur b).xVec j = 0
              · rw [bezoutRowStep_of_xVec_eq_zero q q₀ cur a b j hv0]
                exact (hhnf_r j' hj').1
              · rw [bezoutRowStep_of_xVec_ne_zero q q₀ cur a b j hv0]
                simp only [Function.update_of_ne hj'b, Function.update_of_ne hj'a]
                exact (hhnf_r j' hj').1
            · intro i hi
              by_cases hv0 : (cur b).xVec j = 0
              · rw [bezoutRowStep_of_xVec_eq_zero q q₀ cur a b j hv0]
                exact (hhnf_r j' hj').2 i hi
              · rw [bezoutRowStep_of_xVec_ne_zero q q₀ cur a b j hv0]
                by_cases hib : i = b
                · rw [hib]
                  simp only [Function.update_self, mulPauliRow_xVec, zpowPauliRow_xVec, ha0, hb0,
                    mul_zero, add_zero]
                · by_cases hia : i = a
                  · rw [hia]
                    simp only [Function.update_of_ne hab, Function.update_self, mulPauliRow_xVec,
                      zpowPauliRow_xVec, ha0, hb0, mul_zero, add_zero]
                  · simp only [Function.update_of_ne hib, Function.update_of_ne hia]
                    exact (hhnf_r j' hj').2 i hi
          · intro x hx
            rcases List.mem_append.mp hx with hx_rest | hx_b
            · have hxb : x ≠ b := fun h ↦ hb_not_rest (h ▸ hx_rest)
              have hxa : x ≠ a := fun h ↦ by
                have := hgt_rest x hx_rest; rw [h] at this; dsimp [a] at this; omega
              by_cases hv0 : (cur b).xVec j = 0
              · rw [bezoutRowStep_of_xVec_eq_zero q q₀ cur a b j hv0]
                exact hzero_r x hx_rest
              · rw [bezoutRowStep_of_xVec_ne_zero q q₀ cur a b j hv0]
                simp only [Function.update_of_ne hxb, Function.update_of_ne hxa]
                exact hzero_r x hx_rest
            · rw [List.mem_singleton.mp hx_b]
              by_cases hv0 : (cur b).xVec j = 0
              · rw [bezoutRowStep_of_xVec_eq_zero q q₀ cur a b j hv0]; exact hv0
              · rw [bezoutRowStep_of_xVec_ne_zero q q₀ cur a b j hv0]
                simp only [Function.update_self, mulPauliRow_xVec, zpowPauliRow_xVec]
                set u := (cur a).xVec j
                set v := (cur b).xVec j
                set g : ℤ := (Int.gcd u v : ℤ)
                have hu : g * (u / g) = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u v)
                have hv' : g * (v / g) = v := Int.mul_ediv_cancel' (Int.gcd_dvd_right u v)
                have hzero : -(v / g) * u + (u / g) * v = 0 := by
                  calc -(v / g) * u + (u / g) * v
                      = -(v / g) * (g * (u / g)) + (u / g) * (g * (v / g)) := by rw [hu, hv']
                    _ = 0 := by ring
                exact hzero
      obtain ⟨hmem_s, hrange_s, hhnf_s, hzero_s⟩ := hsweep targets htargets_nd htargets_gt
      set swept := targets.foldl (fun cur b ↦ bezoutRowStep q q₀ cur a b j) prev
      have hzero_all : ∀ i : Fin (2 * d), m < i.1 → (swept i).xVec j = 0 := fun i hi ↦
        hzero_s i (List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩)
      have hpivot_ne : (swept a).xVec j ≠ 0 := by
        let iMod : Fin (2 * d) := ⟨d + m, by omega⟩
        have hmod_in : evalCombo q q₀ hq orig (fun i ↦ if i = iMod then 1 else 0) ∈
            Set.range (evalCombo q q₀ hq swept) := by
          rw [hrange_s]; exact ⟨_, rfl⟩
        obtain ⟨c, hc⟩ := hmod_in
        have hvec : ∀ k : Fin d, ∑ i : Fin (2 * d), c i * (swept i).xVec k =
            if k.1 = m then (q k : ℤ) else 0 := by
          intro k
          have h1 := congrFun (congrArg Prod.fst hc) k
          change ∑ i, c i * (swept i).xVec k =
            ∑ i, (if i = iMod then (1 : ℤ) else 0) * (orig i).xVec k at h1
          rw [h1, Finset.sum_eq_single iMod]
          · have hnot : ¬ iMod.1 < d := by dsimp [iMod]; omega
            simp only [↓reduceIte, one_mul]
            rw [show orig iMod = _ from augTableau_of_ge q tab hnot]
            simp only [iMod, Nat.add_sub_cancel_left]
          · intro i _ hi; simp [hi]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        have hc_zero : ∀ r : ℕ, (hr : r < m) → c ⟨r, by omega⟩ = 0 := by
          intro r
          induction r using Nat.strong_induction_on with
          | ind r ihr =>
            intro hr
            have hcol := hvec ⟨r, by omega⟩
            have hne_m : r ≠ m := by omega
            simp only [hne_m, ↓reduceIte] at hcol
            have hsum_single : ∑ i : Fin (2 * d), c i * (swept i).xVec ⟨r, by omega⟩ =
                c ⟨r, by omega⟩ * (swept ⟨r, by omega⟩).xVec ⟨r, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨r, by omega⟩]
              · intro i _ hi
                have hlt_or_gt : i.1 < r ∨ r < i.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hi)
                rcases hlt_or_gt with hlt | hgt
                · have hci : c i = 0 := ihr i.1 hlt (by omega)
                  rw [hci, zero_mul]
                · rw [(hhnf_s ⟨r, by omega⟩ hr).2 i hgt, mul_zero]
              · intro hm'; exact absurd (Finset.mem_univ _) hm'
            rw [hsum_single] at hcol
            have hpos := (hhnf_s ⟨r, by omega⟩ hr).1
            exact (mul_eq_zero.mp hcol).resolve_right hpos.ne'
        have hcol_m := hvec j
        simp only [j, ↓reduceIte] at hcol_m
        have hsum_a : ∑ i : Fin (2 * d), c i * (swept i).xVec j = c a * (swept a).xVec j := by
          rw [Finset.sum_eq_single a]
          · intro i _ hi
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
            · rw [hc_zero i.1 hlt, zero_mul]
            · rw [hzero_all i hgt, mul_zero]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        rw [hsum_a] at hcol_m
        have hq_pos : (0 : ℤ) < (q j : ℤ) := Nat.cast_pos.mpr (hq j).1
        intro h0
        rw [h0, mul_zero] at hcol_m
        linarith
      change (∀ i, evalPauliRow q q₀ hq (elimCol q q₀ j prev i) ∈ S) ∧
        Set.range (evalCombo q q₀ hq (elimCol q q₀ j prev)) = Set.range (evalCombo q q₀ hq orig) ∧
        (∀ j' : Fin d, j'.1 < m + 1 → 0 < (elimCol q q₀ j prev ⟨j'.1, by omega⟩).xVec j' ∧
          ∀ i : Fin (2 * d), j'.1 < i.1 → (elimCol q q₀ j prev i).xVec j' = 0)
      rw [elimCol_eq_ite q q₀ j prev]
      change (∀ i, evalPauliRow q q₀ hq
          ((if (swept a).xVec j < 0 then
              Function.update swept a (zpowPauliRow q q₀ (swept a) (-1)) else swept) i) ∈ S) ∧
        Set.range (evalCombo q q₀ hq
          (if (swept a).xVec j < 0 then
            Function.update swept a (zpowPauliRow q q₀ (swept a) (-1)) else swept)) =
          Set.range (evalCombo q q₀ hq orig) ∧
        (∀ j' : Fin d, j'.1 < m + 1 →
          0 < ((if (swept a).xVec j < 0 then
                Function.update swept a (zpowPauliRow q q₀ (swept a) (-1)) else swept)
              ⟨j'.1, by omega⟩).xVec j' ∧
          ∀ i : Fin (2 * d), j'.1 < i.1 →
            ((if (swept a).xVec j < 0 then
                Function.update swept a (zpowPauliRow q q₀ (swept a) (-1)) else swept) i).xVec j' =
              0)
      split_ifs with hneg
      · obtain ⟨hmem_f, hrange_f⟩ := evalCombo_range_negRow hq₀ hq hmem_s a
        refine ⟨hmem_f, hrange_f.trans hrange_s, fun j' hj' ↦ ?_⟩
        by_cases hlt : j'.1 < m
        · have hj'a : (⟨j'.1, by omega⟩ : Fin (2 * d)) ≠ a := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a] at this; omega
          refine ⟨by simp [hj'a, (hhnf_s j' hlt).1], fun i hi ↦ ?_⟩
          by_cases hia : i = a
          · subst hia; simp [zpowPauliRow_xVec, (hhnf_s j' hlt).2 a hlt]
          · simp [hia, (hhnf_s j' hlt).2 i hi]
        · have heq : j' = j := Fin.ext (by dsimp [j]; omega)
          subst heq
          have ha_eq : (⟨j.1, by omega⟩ : Fin (2 * d)) = a := rfl
          refine ⟨by rw [ha_eq, Function.update_self, zpowPauliRow_xVec]; omega,
            fun i hi ↦ ?_⟩
          have hia : i ≠ a := fun h ↦ by rw [h] at hi; dsimp [a] at hi; omega
          simp [hia, hzero_all i hi]
      · refine ⟨hmem_s, hrange_s, fun j' hj' ↦ ?_⟩
        by_cases hlt : j'.1 < m
        · exact hhnf_s j' hlt
        · have heq : j' = j := Fin.ext (by dsimp [j]; omega)
          subst heq
          have ha_eq : (⟨j.1, by omega⟩ : Fin (2 * d)) = a := rfl
          exact ⟨by rw [ha_eq]; omega, fun i hi ↦ hzero_all i hi⟩
  obtain ⟨hmem_d, hrange_d, hhnf_d⟩ := hprefix d (le_refl d)
  exact ⟨hmem_d, hrange_d, fun j ↦ hhnf_d j j.2⟩

/-- Exact soundness of the computable Born-rule readout `simMeasureProb` against
`Cslib.Quantum.measureProb` for any stabilizer state whose stabilizer subgroup is generated by
`tab : Fin d → PauliRow d`. -/
public theorem simMeasureProb_sound {d : ℕ} {q : Fin d → ℕ} [∀ k, NeZero (q k)] {q₀ : ℕ}
    (hq₀ : 0 < q₀) (hq : ∀ k, 0 < q k ∧ q k ∣ q₀)
    {S : Subgroup (UnitaryOp (ModGroup q))} (hS : IsStabilizerSubgroup S)
    {tab : Fin d → PauliRow d}
    (hgen : Subgroup.closure (Set.range (fun k : Fin d ↦ evalPauliRow q q₀ hq (tab k))) = S)
    {ψ : EuclideanSpace ℂ (ModGroup q)} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) ψ = ψ)
    (g : ModGroup q) :
    ((simMeasureProb q q₀ tab (groupToVec q g) : ℚ) : ℝ) = measureProb ψ {g} := by
  classical
  have htab_mem : ∀ k, evalPauliRow q q₀ hq (tab k) ∈ S := fun k ↦
    hgen ▸ Subgroup.subset_closure ⟨k, rfl⟩
  let orig := augTableau q tab
  let red := hermiteReduce q q₀ orig
  obtain ⟨hred_mem, hred_range, hred_hnf⟩ := hermiteReduce_spec hq₀ hq hS.comm htab_mem
  have horig_mem : ∀ i, evalPauliRow q q₀ hq (orig i) ∈ S := by
    intro i
    by_cases hi : i.1 < d
    · rw [show orig i = tab ⟨i.1, hi⟩ from augTableau_of_lt q tab hi]; exact htab_mem ⟨i.1, hi⟩
    · rw [show orig i = _ from augTableau_of_ge q tab hi, evalPauliRow_modRow_eq_one hq]
      exact S.one_mem
  have hS_eq_eval : ∀ M ∈ S, ∃ c : Fin (2 * d) → ℤ, (evalCombo q q₀ hq orig c).2 = M := by
    let : CommGroup S :=
      { (inferInstance : Group S) with
        mul_comm := fun x y ↦ Subtype.ext (hS.comm x.1 x.2 y.1 y.2) }
    have hlift : ∀ (c : Fin (2 * d) → ℤ),
        (evalCombo q q₀ hq orig c).2 =
          (∏ i : Fin (2 * d), (⟨evalPauliRow q q₀ hq (orig i), horig_mem i⟩ : S) ^ c i : S).1 := by
      intro c
      have h1 := list_finRange_prod_eq_sub_prod hS.comm
        (fun i ↦ evalPauliRow q q₀ hq (orig i) ^ c i) (fun i ↦ S.zpow_mem (horig_mem i) (c i))
      exact h1
    let imSub : Subgroup (UnitaryOp (ModGroup q)) :=
      { carrier := { M | ∃ c : Fin (2 * d) → ℤ, (evalCombo q q₀ hq orig c).2 = M }
        one_mem' := ⟨0, by
          change ((List.finRange (2 * d)).map
            (fun i ↦ evalPauliRow q q₀ hq (orig i) ^ (0 : ℤ))).prod = 1
          exact List.prod_eq_one fun x hx ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; simp⟩
        mul_mem' := by
          rintro M₁ M₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          refine ⟨c₁ + c₂, ?_⟩
          rw [hlift, hlift, hlift, ← Subgroup.coe_mul, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Pi.add_apply, zpow_add]
        inv_mem' := by
          rintro M ⟨c, rfl⟩
          refine ⟨-c, ?_⟩
          rw [hlift, hlift, ← Subgroup.coe_inv, ← Finset.prod_inv_distrib]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Pi.neg_apply, zpow_neg] }
    have hle : S ≤ imSub := by
      rw [← hgen, Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨fun i ↦ if i.1 = k.1 then 1 else 0, ?_⟩
      rw [hlift]
      rw [Finset.prod_eq_single ⟨k.1, by omega⟩]
      · simp only [↓reduceIte, zpow_one]
        exact congrArg (evalPauliRow q q₀ hq) (augTableau_of_lt q tab (i := ⟨k.1, by omega⟩) k.2)
      · intro i _ hi
        have hne : i.1 ≠ k.1 := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact fun M hM ↦ hle hM
  have hcombo_x : ∀ (rows : Fin (2 * d) → PauliRow d) (c : Fin (2 * d) → ℤ)
      (hM : (evalCombo q q₀ hq rows c).2 ∈ pauliGroup (ModGroup q)),
      pauliXProj (ModGroup q) ⟨(evalCombo q q₀ hq rows c).2, hM⟩ =
        vecToGroup q (evalCombo q q₀ hq rows c).1 := by
    intro rows c hM
    have hprod_mem : ∀ (L : List (Fin (2 * d))),
        (L.map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ c i)).prod ∈
          pauliGroup (ModGroup q) := fun L ↦
      Subgroup.list_prod_mem _ fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Subgroup.zpow_mem _ (evalPauliRow_mem_pauliGroup hq _) _
    have haux : ∀ (L : List (Fin (2 * d))),
        pauliXProj (ModGroup q)
          ⟨(L.map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ c i)).prod, hprod_mem L⟩ =
          vecToGroup q (fun j ↦ (L.map (fun i ↦ c i * (rows i).xVec j)).sum) := by
      intro L
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil]
        change pauliXProj (ModGroup q) 1 = vecToGroup q 0
        rw [map_one, vecToGroup_zero]
      | cons a rest ih =>
        have h1 : (⟨((a :: rest).map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ c i)).prod,
            hprod_mem (a :: rest)⟩ : pauliGroup (ModGroup q)) =
            ⟨evalPauliRow q q₀ hq (rows a) ^ c a,
              Subgroup.zpow_mem _ (evalPauliRow_mem_pauliGroup hq _) _⟩ *
            ⟨(rest.map (fun i ↦ evalPauliRow q q₀ hq (rows i) ^ c i)).prod, hprod_mem rest⟩ :=
          Subtype.ext (by simp)
        rw [h1, map_mul, ih]
        have ha_x : pauliXProj (ModGroup q) ⟨evalPauliRow q q₀ hq (rows a) ^ c a,
              Subgroup.zpow_mem _ (evalPauliRow_mem_pauliGroup hq _) _⟩ =
            vecToGroup q (fun j ↦ c a * (rows a).xVec j) := by
          have hz := evalPauliRow_zpow hq₀ hq (rows a) (c a)
          have hmem_z : evalPauliRow q q₀ hq (zpowPauliRow q q₀ (rows a) (c a)) ∈
              pauliGroup (ModGroup q) := evalPauliRow_mem_pauliGroup hq _
          have hpx := pauliXProj_evalPauliRow hq (zpowPauliRow q q₀ (rows a) (c a)) hmem_z
          have hx_eq : (zpowPauliRow q q₀ (rows a) (c a)).xVec =
              fun j ↦ c a * (rows a).xVec j :=
            funext fun j ↦ zpowPauliRow_xVec q q₀ (rows a) (c a) j
          rw [hx_eq] at hpx
          exact (congrArg (pauliXProj (ModGroup q)) (Subtype.ext hz.symm)).trans hpx
        rw [ha_x, ← vecToGroup_add]
        rfl
    have hres := haux (List.finRange (2 * d))
    refine hres.trans ?_
    congr 1
  -- Step 1: Every `j : Fin d` satisfies `h_j ∣ q_j`, and `|H| = ∏ j, (q j / h j)`
  let hDiag : Fin d → ℤ := fun j ↦ (red ⟨j.1, by omega⟩).xVec j
  have hh_pos : ∀ j : Fin d, 0 < hDiag j := fun j ↦ (hred_hnf j).1
  have hh_dvd : ∀ j : Fin d, hDiag j ∣ (q j : ℤ) := by
    intro j
    let iMod : Fin (2 * d) := ⟨d + j.1, by omega⟩
    have hmem_r : evalCombo q q₀ hq orig (fun i ↦ if i = iMod then 1 else 0) ∈
        Set.range (evalCombo q q₀ hq red) := by rw [hred_range]; exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hmem_r
    have hvec : ∀ k : Fin d, ∑ i : Fin (2 * d), c i * (red i).xVec k =
        if k.1 = j.1 then (q k : ℤ) else 0 := by
      intro k
      have h1 := congrFun (congrArg Prod.fst hc) k
      change ∑ i, c i * (red i).xVec k =
        ∑ i, (if i = iMod then (1 : ℤ) else 0) * (orig i).xVec k at h1
      rw [h1, Finset.sum_eq_single iMod]
      · have hnot : ¬ iMod.1 < d := by dsimp [iMod]; omega
        simp only [↓reduceIte, one_mul]
        rw [show orig iMod = _ from augTableau_of_ge q tab hnot]
        simp only [iMod, Nat.add_sub_cancel_left]
      · intro i _ hi; simp [hi]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hc_zero : ∀ r : ℕ, (hr : r < j.1) → c ⟨r, by have := j.2; omega⟩ = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ihr =>
        intro hr
        have hcol := hvec ⟨r, by have := j.2; omega⟩
        have hne : r ≠ j.1 := by omega
        simp only [hne, ↓reduceIte] at hcol
        have hsum : ∑ i : Fin (2 * d), c i * (red i).xVec ⟨r, by have := j.2; omega⟩ =
            c ⟨r, by have := j.2; omega⟩ * hDiag ⟨r, by have := j.2; omega⟩ := by
          rw [Finset.sum_eq_single ⟨r, by have := j.2; omega⟩]
          · intro i _ hi
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
            · dsimp only at hlt
              have hci : c i = 0 := ihr i.1 hlt (by omega)
              rw [hci, zero_mul]
            · rw [(hred_hnf ⟨r, by have := j.2; omega⟩).2 i hgt, mul_zero]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        rw [hsum] at hcol
        exact (mul_eq_zero.mp hcol).resolve_right (hh_pos ⟨r, by have := j.2; omega⟩).ne'
    have hcol_j := hvec j
    simp only [↓reduceIte] at hcol_j
    have hsum_j : ∑ i : Fin (2 * d), c i * (red i).xVec j = c ⟨j.1, by omega⟩ * hDiag j := by
      rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
      · intro i _ hi
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
        · rw [hc_zero i.1 hlt, zero_mul]
        · rw [(hred_hnf j).2 i hgt, mul_zero]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    rw [hsum_j] at hcol_j
    exact ⟨c ⟨j.1, by omega⟩, by linarith⟩
  let qDiv : Fin d → ℕ := fun j ↦ ((q j : ℤ) / hDiag j).toNat
  have hqDiv_mul : ∀ j : Fin d, (qDiv j : ℤ) * hDiag j = (q j : ℤ) := fun j ↦ by
    have hnonneg : 0 ≤ (q j : ℤ) / hDiag j :=
      Int.ediv_nonneg (Nat.cast_nonneg _) (hh_pos j).le
    rw [Int.toNat_of_nonneg hnonneg, mul_comm, Int.mul_ediv_cancel' (hh_dvd j)]
  have hcard_H : Nat.card (stabilizerXHom hS).range = ∏ j : Fin d, qDiv j := by
    let φ : ((j : Fin d) → Fin (qDiv j)) → (stabilizerXHom hS).range := fun c ↦
      let cFull : Fin (2 * d) → ℤ := fun i ↦ if h : i.1 < d then (c ⟨i.1, h⟩).1 else 0
      let M := (evalCombo q q₀ hq red cFull).2
      have hM_S : M ∈ S := Subgroup.list_prod_mem _ fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Subgroup.zpow_mem _ (hred_mem i) _
      ⟨stabilizerXHom hS ⟨M, hM_S⟩, ⟨⟨M, hM_S⟩, rfl⟩⟩
    have hφ_val : ∀ c : (j : Fin d) → Fin (qDiv j),
        (φ c).1 =
          vecToGroup q (fun k ↦ ∑ j : Fin d, ((c j).1 : ℤ) * (red ⟨j.1, by omega⟩).xVec k) := by
      intro c
      let cFull : Fin (2 * d) → ℤ := fun i ↦ if h : i.1 < d then (c ⟨i.1, h⟩).1 else 0
      have hM_S : (evalCombo q q₀ hq red cFull).2 ∈ S := Subgroup.list_prod_mem _ fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact Subgroup.zpow_mem _ (hred_mem i) _
      rw [show (φ c).1 = stabilizerXHom hS ⟨(evalCombo q q₀ hq red cFull).2, hM_S⟩ from rfl,
        stabilizerXHom_apply]
      rw [hcombo_x red cFull (hS.le_pauli hM_S)]
      congr 1; ext k
      change ∑ i : Fin (2 * d), cFull i * (red i).xVec k = _
      rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter (fun i : Fin (2 * d) ↦ i.1 < d)))]
      · refine Finset.sum_bij (fun (j : Fin d) _ ↦ (⟨j.1, by omega⟩ : Fin (2 * d)))
          (fun j _ ↦ by simp [j.2])
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * d) → ℕ) h))
          (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by simp [cFull, j.2]) |>.symm
      · intro i _ hi
        have hnot : ¬ i.1 < d := by simpa using hi
        simp [cFull, hnot]
    have hinj : Function.Injective φ := by
      intro c₁ c₂ hEq
      have hv := congrArg Subtype.val hEq
      rw [hφ_val, hφ_val] at hv
      have hcoord_nat : ∀ r : ℕ, (hr : r < d) → (c₁ ⟨r, hr⟩).1 = (c₂ ⟨r, hr⟩).1 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr
          let j : Fin d := ⟨r, hr⟩
          have hj_eq := congrFun hv j
          have hdvd_j : (q j : ℤ) ∣
              (∑ i : Fin d, ((c₁ i).1 : ℤ) * (red ⟨i.1, by omega⟩).xVec j -
                ∑ i : Fin d, ((c₂ i).1 : ℤ) * (red ⟨i.1, by omega⟩).xVec j) := by
            have h1 := congrArg Multiplicative.toAdd hj_eq
            simp only [vecToGroup_apply, toAdd_ofAdd] at h1
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
              (by rw [Int.cast_sub]; exact sub_eq_zero.mpr h1)
          rw [← Finset.sum_sub_distrib] at hdvd_j
          have hsum_j : ∑ i : Fin d,
              (((c₁ i).1 : ℤ) * (red ⟨i.1, by omega⟩).xVec j -
                ((c₂ i).1 : ℤ) * (red ⟨i.1, by omega⟩).xVec j) =
              (((c₁ j).1 : ℤ) - ((c₂ j).1 : ℤ)) * hDiag j := by
            rw [Finset.sum_eq_single j]
            · ring
            · intro i _ hij
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
              · have hi_eq : (c₁ i).1 = (c₂ i).1 := ih i.1 hlt i.2
                rw [hi_eq]; ring
              · rw [(hred_hnf j).2 ⟨i.1, by omega⟩ hgt]; ring
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          rw [hsum_j, ← hqDiv_mul j] at hdvd_j
          have hdvd_div : (qDiv j : ℤ) ∣ (((c₁ j).1 : ℤ) - ((c₂ j).1 : ℤ)) :=
            (mul_dvd_mul_iff_right (hh_pos j).ne').mp hdvd_j
          obtain ⟨m, hm⟩ := hdvd_div
          have h1 := (c₁ j).2; have h2 := (c₂ j).2
          have hm0 : m = 0 := by
            by_contra hm_ne
            rcases lt_or_gt_of_ne hm_ne with hlt | hgt <;> nlinarith
          have hdiff0 : ((c₁ j).1 : ℤ) - ((c₂ j).1 : ℤ) = 0 := by rw [hm, hm0, mul_zero]
          exact Int.ofNat.inj (sub_eq_zero.mp hdiff0)
      ext j; exact hcoord_nat j.1 j.2
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, ⟨M, rfl⟩⟩
      obtain ⟨c0, hc0⟩ := hS_eq_eval M.1 M.2
      have hmem_red : evalCombo q q₀ hq orig c0 ∈ Set.range (evalCombo q q₀ hq red) := by
        rw [hred_range]; exact ⟨c0, rfl⟩
      obtain ⟨c, hc⟩ := hmem_red
      have hred_c : ∀ m : ℕ, m ≤ d →
          ∃ a : Fin d → ℤ,
            vecToGroup q (fun k ↦ ∑ j : Fin d, a j * (red ⟨j.1, by omega⟩).xVec k) =
              vecToGroup q (evalCombo q q₀ hq red c).1 ∧
            ∀ j : Fin d, j.1 < m → 0 ≤ a j ∧ a j < (qDiv j : ℤ) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨fun j ↦ c ⟨j.1, by omega⟩, ?_, fun j hj ↦ (Nat.not_lt_zero _ hj).elim⟩
          congr 1; ext k
          change ∑ j : Fin d, c ⟨j.1, by omega⟩ * (red ⟨j.1, by omega⟩).xVec k =
            ∑ i : Fin (2 * d), c i * (red i).xVec k
          rw [← Finset.sum_subset
            (Finset.subset_univ (Finset.univ.filter (fun i : Fin (2 * d) ↦ i.1 < d)))]
          · refine Finset.sum_bij (fun (j : Fin d) _ ↦ (⟨j.1, by omega⟩ : Fin (2 * d)))
              (fun j _ ↦ by simp [j.2])
              (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * d) → ℕ) h))
              (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          · intro i _ hi
            have hge : d ≤ i.1 := by
              have : ¬ i.1 < d := by simpa using hi
              omega
            rw [(hred_hnf k).2 i (lt_of_lt_of_le k.2 hge), mul_zero]
        | succ m ih =>
          intro hm
          obtain ⟨a, ha_eq, ha_bd⟩ := ih (by omega)
          let j₀ : Fin d := ⟨m, hm⟩
          have hqDiv_pos : (0 : ℤ) < (qDiv j₀ : ℤ) := by
            have h1 := hqDiv_mul j₀
            have h2 : (0 : ℤ) < (q j₀ : ℤ) := Nat.cast_pos.mpr (hq j₀).1
            have h3 := hh_pos j₀
            nlinarith
          let qm : ℤ := a j₀ / (qDiv j₀ : ℤ)
          let iMod : Fin (2 * d) := ⟨d + m, by omega⟩
          have hmod_in : evalCombo q q₀ hq orig (fun i ↦ if i = iMod then 1 else 0) ∈
              Set.range (evalCombo q q₀ hq red) := by rw [hred_range]; exact ⟨_, rfl⟩
          obtain ⟨b, hb⟩ := hmod_in
          have hb_vec : ∀ k : Fin d, ∑ i : Fin (2 * d), b i * (red i).xVec k =
              if k.1 = m then (q k : ℤ) else 0 := by
            intro k
            have h1 := congrFun (congrArg Prod.fst hb) k
            change ∑ i, b i * (red i).xVec k =
              ∑ i, (if i = iMod then (1 : ℤ) else 0) * (orig i).xVec k at h1
            rw [h1, Finset.sum_eq_single iMod]
            · have hnot : ¬ iMod.1 < d := by dsimp [iMod]; omega
              simp only [↓reduceIte, one_mul]
              rw [show orig iMod = _ from augTableau_of_ge q tab hnot]
              simp only [iMod, Nat.add_sub_cancel_left]
            · intro i _ hi; simp [hi]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          have hb_zero : ∀ r : ℕ, (hr : r < m) → b ⟨r, by omega⟩ = 0 := by
            intro r
            induction r using Nat.strong_induction_on with
            | ind r ihr =>
              intro hr
              have hcol := hb_vec ⟨r, by omega⟩
              have hne : r ≠ m := by omega
              simp only [hne, ↓reduceIte] at hcol
              have hsum : ∑ i : Fin (2 * d), b i * (red i).xVec ⟨r, by omega⟩ =
                  b ⟨r, by omega⟩ * hDiag ⟨r, by omega⟩ := by
                rw [Finset.sum_eq_single ⟨r, by omega⟩]
                · intro i _ hi
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
                  · dsimp only at hlt
                    have hbi : b i = 0 := ihr i.1 hlt (by omega)
                    rw [hbi, zero_mul]
                  · rw [(hred_hnf ⟨r, by omega⟩).2 i hgt, mul_zero]
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
              rw [hsum] at hcol
              exact (mul_eq_zero.mp hcol).resolve_right (hh_pos ⟨r, by omega⟩).ne'
          have hb_m : b ⟨m, by omega⟩ = (qDiv j₀ : ℤ) := by
            have hcol := hb_vec j₀
            simp only [j₀, ↓reduceIte] at hcol
            have hsum : ∑ i : Fin (2 * d), b i * (red i).xVec j₀ =
                b ⟨m, by omega⟩ * hDiag j₀ := by
              rw [Finset.sum_eq_single ⟨m, by omega⟩]
              · intro i _ hi
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
                · rw [hb_zero i.1 hlt, zero_mul]
                · rw [(hred_hnf j₀).2 i hgt, mul_zero]
              · intro hm'; exact absurd (Finset.mem_univ _) hm'
            rw [hsum, ← hqDiv_mul j₀] at hcol
            exact mul_right_cancel₀ (hh_pos j₀).ne' hcol
          let a' : Fin d → ℤ := fun j ↦ a j - qm * b ⟨j.1, by omega⟩
          refine ⟨a', ?_, ?_⟩
          · rw [← ha_eq]
            ext k
            have hsub : ∑ j : Fin d, a' j * (red ⟨j.1, by omega⟩).xVec k =
                (∑ j : Fin d, a j * (red ⟨j.1, by omega⟩).xVec k) -
                  qm * (if k.1 = m then (q k : ℤ) else 0) := by
              have htrunc : ∑ j : Fin d, b ⟨j.1, by omega⟩ * (red ⟨j.1, by omega⟩).xVec k =
                  if k.1 = m then (q k : ℤ) else 0 := by
                rw [← hb_vec k]
                rw [← Finset.sum_subset
                  (Finset.subset_univ (Finset.univ.filter (fun i : Fin (2 * d) ↦ i.1 < d)))]
                · refine Finset.sum_bij (fun (j : Fin d) _ ↦ (⟨j.1, by omega⟩ : Fin (2 * d)))
                    (fun j _ ↦ by simp [j.2])
                    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (2 * d) → ℕ) h))
                    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ ↦ rfl)
                · intro i _ hi
                  have hge : d ≤ i.1 := by
                    have : ¬ i.1 < d := by simpa using hi
                    omega
                  rw [(hred_hnf k).2 i (lt_of_lt_of_le k.2 hge), mul_zero]
              calc ∑ j : Fin d, a' j * (red ⟨j.1, by omega⟩).xVec k
                  = ∑ j : Fin d, (a j * (red ⟨j.1, by omega⟩).xVec k -
                      qm * (b ⟨j.1, by omega⟩ * (red ⟨j.1, by omega⟩).xVec k)) := by
                        refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a']; ring
                _ = (∑ j : Fin d, a j * (red ⟨j.1, by omega⟩).xVec k) -
                      qm * ∑ j : Fin d, b ⟨j.1, by omega⟩ * (red ⟨j.1, by omega⟩).xVec k := by
                        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
                _ = _ := by rw [htrunc]
            simp only [vecToGroup_apply, hsub]
            congr 1
            by_cases hkm : k.1 = m
            · simp [hkm]
            · simp [hkm]
          · intro j hj
            by_cases hlt : j.1 < m
            · have hb0 : b ⟨j.1, by omega⟩ = 0 := hb_zero j.1 hlt
              simp only [a', hb0, mul_zero, sub_zero]
              exact ha_bd j hlt
            · have heq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
              subst heq
              have hrem : a' j₀ = a j₀ % (qDiv j₀ : ℤ) := by
                dsimp only [a', qm]
                rw [hb_m]
                have := Int.emod_add_ediv_mul (a j₀) (qDiv j₀ : ℤ)
                linarith
              rw [hrem]
              exact ⟨Int.emod_nonneg _ hqDiv_pos.ne', Int.emod_lt_of_pos _ hqDiv_pos⟩
      obtain ⟨a, ha_eq, ha_bd⟩ := hred_c d (le_refl d)
      let cFin : (j : Fin d) → Fin (qDiv j) := fun j ↦
        ⟨(a j).toNat, by
          have h1 := ha_bd j j.2
          omega⟩
      refine ⟨cFin, Subtype.ext ?_⟩
      rw [hφ_val]
      have hcast : ∀ j : Fin d, ((cFin j).1 : ℤ) = a j := fun j ↦
        Int.toNat_of_nonneg (ha_bd j j.2).1
      simp_rw [hcast]
      rw [ha_eq]
      have hM_eq : (evalCombo q q₀ hq red c).2 = M.1 := (congrArg Prod.snd hc).trans hc0
      have hM_mem : (evalCombo q q₀ hq red c).2 ∈ pauliGroup (ModGroup q) :=
        hM_eq.symm ▸ hS.le_pauli M.2
      rw [← hcombo_x red c hM_mem, stabilizerXHom_apply]
      exact congrArg (pauliXProj (ModGroup q)) (Subtype.ext hM_eq)
    have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
    have hfin_H : Finite (stabilizerXHom hS).range := Fintype.finite inferInstance
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  -- Step 2: Bottom `d` rows generate all of `K = ker(stabilizerXHom hS)`
  have hK_iff : (∀ M ∈ (stabilizerXHom hS).ker,
      (M.1 : EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) = ket g) ↔
      ∀ i : Fin d,
        let r := red ⟨d + i.1, by omega⟩
        (r.phase + pauliRowPairing q q₀ r.zVec (groupToVec q g)) % (2 * (q₀ : ℤ)) = 0 := by
    have hbot_x : ∀ i : Fin d, (red ⟨d + i.1, by omega⟩).xVec = 0 := fun i ↦ by
      ext j
      exact (hred_hnf j).2 ⟨d + i.1, by have := i.2; omega⟩ (by
        change j.1 < d + i.1; have := j.2; omega)
    have hbot_act : ∀ i : Fin d,
        let r := red ⟨d + i.1, by omega⟩
        (evalPauliRow q q₀ hq r :
          EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) =
          ((root2q q₀ ^ (r.phase + pauliRowPairing q q₀ r.zVec (groupToVec q g)) : Circle) : ℂ) •
            ket g := fun i ↦
      evalPauliRow_apply_ket_of_xVec_zero hq (hbot_x i) g
    constructor
    · intro hK i
      have hM_ker : (⟨evalPauliRow q q₀ hq (red ⟨d + i.1, by omega⟩), hred_mem _⟩ : S) ∈
          (stabilizerXHom hS).ker := by
        rw [MonoidHom.mem_ker, stabilizerXHom_apply]
        rw [pauliXProj_evalPauliRow hq _ _, hbot_x i, vecToGroup_zero]
      have hfix_i := hK _ hM_ker
      rw [hbot_act i] at hfix_i
      have hcoord := congrArg (fun v : EuclideanSpace ℂ (ModGroup q) ↦ v.ofLp g) hfix_i
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hcoord
      have hdvd := (root2q_zpow_eq_one_iff hq₀ _).mp (Circle.ext hcoord)
      exact Int.emod_eq_zero_of_dvd hdvd
    · intro hbot M hM_ker
      obtain ⟨c0, hc0⟩ := hS_eq_eval M.1 M.2
      have hM_x1 : vecToGroup q (evalCombo q q₀ hq orig c0).1 = 1 := by
        have hmem_p : (evalCombo q q₀ hq orig c0).2 ∈ pauliGroup (ModGroup q) :=
          hc0.symm ▸ hS.le_pauli M.2
        rw [← hcombo_x orig c0 hmem_p]
        have hker : pauliXProj (ModGroup q) ⟨M.1, hS.le_pauli M.2⟩ = 1 := by
          rw [← stabilizerXHom_apply hS M]
          exact MonoidHom.mem_ker.mp hM_ker
        exact (congrArg (pauliXProj (ModGroup q)) (Subtype.ext hc0)).trans hker
      -- Subtract integer multiples of trivial modulus rows `orig (d + k)` so `xVec = 0` in `ℤ^d`
      have hdiv_k : ∀ k : Fin d, (q k : ℤ) ∣ (evalCombo q q₀ hq orig c0).1 k := fun k ↦ by
        have h1 := congrArg Multiplicative.toAdd (congrFun hM_x1 k)
        simp only [vecToGroup_apply, Pi.one_apply, toAdd_one, toAdd_ofAdd] at h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
      let cZero : Fin (2 * d) → ℤ := fun i ↦
        if h : i.1 < d then c0 i
        else c0 i - (evalCombo q q₀ hq orig c0).1 ⟨i.1 - d, by omega⟩ /
          (q ⟨i.1 - d, by omega⟩ : ℤ)
      have hcZero_eq : evalCombo q q₀ hq orig cZero = (0, M.1) := by
        apply Prod.ext
        · ext k
          change ∑ i : Fin (2 * d), cZero i * (orig i).xVec k = 0
          have hdiff : ∑ i : Fin (2 * d), (cZero i - c0 i) * (orig i).xVec k =
              -((evalCombo q q₀ hq orig c0).1 k) := by
            rw [Finset.sum_eq_single ⟨d + k.1, by omega⟩]
            · have hnot : ¬ (⟨d + k.1, by omega⟩ : Fin (2 * d)).1 < d := by dsimp; omega
              rw [show orig ⟨d + k.1, by omega⟩ = _ from augTableau_of_ge q tab hnot]
              simp only [cZero, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, ↓reduceIte]
              have hcancel := Int.ediv_mul_cancel (hdiv_k k)
              linarith
            · intro i _ hi
              by_cases hilt : i.1 < d
              · simp [cZero, hilt]
              · have hne : k.1 ≠ i.1 - d := fun h ↦ hi (Fin.ext (by
                  change i.1 = d + k.1; have := i.2; have := k.2; omega))
                rw [show orig i = _ from augTableau_of_ge q tab hilt]
                simp [hne]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          have hsum_add : ∑ i : Fin (2 * d), cZero i * (orig i).xVec k =
              (∑ i : Fin (2 * d), (cZero i - c0 i) * (orig i).xVec k) +
                (evalCombo q q₀ hq orig c0).1 k := by
            change _ = _ + ∑ i : Fin (2 * d), c0 i * (orig i).xVec k
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum_add, hdiff, neg_add_cancel]
        · rw [← hc0]
          change ((List.finRange (2 * d)).map (fun i ↦
              evalPauliRow q q₀ hq (orig i) ^ cZero i)).prod =
            ((List.finRange (2 * d)).map (fun i ↦
              evalPauliRow q q₀ hq (orig i) ^ c0 i)).prod
          congr 1
          refine List.map_congr_left fun i _ ↦ ?_
          by_cases hilt : i.1 < d
          · simp [cZero, hilt]
          · have h1 : evalPauliRow q q₀ hq (orig i) = 1 := by
              rw [show orig i = _ from augTableau_of_ge q tab hilt]
              exact evalPauliRow_modRow_eq_one hq (i.1 - d)
            rw [h1, one_zpow, one_zpow]
      have h0M_in : ((0 : Fin d → ℤ), M.1) ∈ Set.range (evalCombo q q₀ hq red) := by
        rw [hred_range]; exact ⟨cZero, hcZero_eq⟩
      obtain ⟨c', hc'⟩ := h0M_in
      have hc'_top : ∀ r : ℕ, (hr : r < d) → c' ⟨r, by omega⟩ = 0 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro hr
          have hcol := congrFun (congrArg Prod.fst hc') ⟨r, hr⟩
          change ∑ i : Fin (2 * d), c' i * (red i).xVec ⟨r, hr⟩ = 0 at hcol
          have hsum : ∑ i : Fin (2 * d), c' i * (red i).xVec ⟨r, hr⟩ =
              c' ⟨r, by omega⟩ * hDiag ⟨r, hr⟩ := by
            rw [Finset.sum_eq_single ⟨r, by omega⟩]
            · intro i _ hi
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
              · dsimp only at hlt
                have hci : c' i = 0 := ihr i.1 hlt (by omega)
                rw [hci, zero_mul]
              · rw [(hred_hnf ⟨r, hr⟩).2 i hgt, mul_zero]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          rw [hsum] at hcol
          exact (mul_eq_zero.mp hcol).resolve_right (hh_pos ⟨r, hr⟩).ne'
      have hbot_fix : ∀ i : Fin d,
          (evalPauliRow q q₀ hq (red ⟨d + i.1, by omega⟩) :
            EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) = ket g := by
        intro i
        rw [hbot_act i]
        have hdvd : (2 * (q₀ : ℤ)) ∣
            ((red ⟨d + i.1, by omega⟩).phase +
              pauliRowPairing q q₀ (red ⟨d + i.1, by omega⟩).zVec (groupToVec q g)) :=
          Int.dvd_of_emod_eq_zero (hbot i)
        rw [(root2q_zpow_eq_one_iff hq₀ _).mpr hdvd, Circle.coe_one, one_smul]
      have hfix_sub : ∀ (L : List (Fin (2 * d))),
          (((L.map (fun i ↦ evalPauliRow q q₀ hq (red i) ^ c' i)).prod : UnitaryOp (ModGroup q)) :
            EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) = ket g := by
        intro L
        induction L with
        | nil => simp
        | cons a rest ih =>
          rw [List.map_cons, List.prod_cons, unitaryOp_mul_apply, ih]
          by_cases hilt : a.1 < d
          · rw [hc'_top a.1 hilt, zpow_zero, unitaryOp_one_apply]
          · have hfix_a : (evalPauliRow q q₀ hq (red a) :
                EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) =
                ket g := by
              have ha_eq : a = ⟨d + (a.1 - d), by have := a.2; omega⟩ :=
                Fin.ext (by change a.1 = d + (a.1 - d); omega)
              rw [ha_eq]
              exact hbot_fix ⟨a.1 - d, by have := a.2; omega⟩
            have hzpow_fix : ∀ z : ℤ,
                ((evalPauliRow q q₀ hq (red a) ^ z : UnitaryOp (ModGroup q)) :
                  EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) =
                  ket g := fun z ↦ by
              induction z using Int.induction_on with
              | zero => simp
              | succ n ihn => rw [zpow_add_one, unitaryOp_mul_apply, hfix_a, ihn]
              | pred n ihn =>
                rw [zpow_sub_one, unitaryOp_mul_apply]
                have hinv : (((evalPauliRow q q₀ hq (red a))⁻¹ : UnitaryOp (ModGroup q)) :
                    EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) =
                    ket g := by
                  conv_lhs => rw [← hfix_a]
                  rw [← unitaryOp_mul_apply, inv_mul_cancel, unitaryOp_one_apply]
                rw [hinv, ihn]
            exact hzpow_fix (c' a)
      have hM_eq := congrArg Prod.snd hc'
      change ((List.finRange (2 * d)).map (fun i ↦ evalPauliRow q q₀ hq (red i) ^ c' i)).prod =
        M.1 at hM_eq
      rw [← hM_eq]
      exact hfix_sub (List.finRange (2 * d))
  -- Step 3: Compare `simMeasureProb` with `stabilizer_measureProb_eq`
  rw [stabilizer_measureProb_eq hS hψ hfix g, hcard_H, simMeasureProb_eq_ite]
  change ((if ((List.finRange d).all fun i ↦
      decide (((red ⟨d + i.1, by omega⟩).phase +
        pauliRowPairing q q₀ (red ⟨d + i.1, by omega⟩).zVec (groupToVec q g)) %
          (2 * (q₀ : ℤ)) = 0))
    then ((∏ j : Fin d, qDiv j : ℕ) : ℚ)⁻¹ else 0 : ℚ) : ℝ) = _
  have hall_iff : ((List.finRange d).all fun i ↦
      decide (((red ⟨d + i.1, by omega⟩).phase +
        pauliRowPairing q q₀ (red ⟨d + i.1, by omega⟩).zVec (groupToVec q g)) %
          (2 * (q₀ : ℤ)) = 0)) = true ↔
      ∀ M ∈ (stabilizerXHom hS).ker,
        (M.1 : EuclideanSpace ℂ (ModGroup q) →L[ℂ]
          EuclideanSpace ℂ (ModGroup q)) (ket g) = ket g := by
    rw [List.all_eq_true, hK_iff]
    constructor
    · intro h i; exact of_decide_eq_true (h i (List.mem_finRange i))
    · intro h i _; exact decide_eq_true (h i)
  by_cases hcond : ∀ M ∈ (stabilizerXHom hS).ker,
      (M.1 : EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket g) = ket g
  · have htrue := hall_iff.mpr hcond
    simp only [htrue, ↓reduceIte, iff_true_intro hcond, Rat.cast_inv, Rat.cast_natCast]
  · have hfalse : ((List.finRange d).all fun i ↦
      decide (((red ⟨d + i.1, by omega⟩).phase +
        pauliRowPairing q q₀ (red ⟨d + i.1, by omega⟩).zVec (groupToVec q g)) %
          (2 * (q₀ : ℤ)) = 0)) = false := by
      cases hb : ((List.finRange d).all fun i ↦
        decide (((red ⟨d + i.1, by omega⟩).phase +
          pauliRowPairing q q₀ (red ⟨d + i.1, by omega⟩).zVec (groupToVec q g)) %
            (2 * (q₀ : ℤ)) = 0))
      · rfl
      · exact (hcond (hall_iff.mp hb)).elim
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, iff_false_intro hcond, Rat.cast_zero]

/-! ### Transporting Born-rule probabilities along group isomorphisms -/

/-- Linear isometry equivalence induced by a group isomorphism `e : G ≃* H`. -/
private noncomputable def mulEquivLIE {G H : Type*} [Mul G] [Mul H] [Fintype G] [Fintype H]
    (e : G ≃* H) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ H where
  toFun ψ := WithLp.toLp 2 (fun h ↦ ψ.ofLp (e.symm h))
  map_add' _ _ := by ext h; rfl
  map_smul' _ _ := by ext h; rfl
  invFun φ := WithLp.toLp 2 (fun g ↦ φ.ofLp (e g))
  left_inv ψ := by ext g; simp
  right_inv φ := by ext h; simp
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm.toEquiv _ _ fun _ ↦ rfl

private theorem mulEquivLIE_ket {G H : Type*} [Mul G] [Mul H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃* H) (g : G) :
    mulEquivLIE e (ket g) = ket (e g) := by
  ext h
  change (ket g).ofLp (e.symm h) = (ket (e g)).ofLp h
  simp only [ket_apply]
  by_cases hh : h = e g
  · subst hh; simp
  · have h' : e.symm h ≠ g := fun h0 ↦ hh (by rw [← h0, MulEquiv.apply_symm_apply])
    simp [hh, h']

private def transportGateLocal {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) : ElementaryCliffordGate G → ElementaryCliffordGate H
  | .aut τ => .aut (e.symm.trans (τ.trans e))
  | .quadPhase ξ => .quadPhase (pullbackQuad e.symm.toMonoidHom ξ)
  | .fourier i => .fourier ((charCongr e).symm.trans (i.trans e))

private theorem mulEquivLIE_transport_gate {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H] (e : G ≃* H) (gate : ElementaryCliffordGate G)
    (ψ : EuclideanSpace ℂ G) :
    mulEquivLIE e ((evalElementaryGate gate :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
      (evalElementaryGate (transportGateLocal e gate) :
        EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) (mulEquivLIE e ψ) := by
  classical
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  cases gate with
  | aut τ =>
    simp only [transportGateLocal, evalElementaryGate_aut, autGate_ket, mulEquivLIE_ket]
    congr 1; simp
  | quadPhase ξ =>
    simp only [transportGateLocal, evalElementaryGate_quadPhase, quadPhaseGate_ket, map_smul,
      mulEquivLIE_ket, pullbackQuad_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  | fourier i =>
    simp only [transportGateLocal, evalElementaryGate_fourier, fourierGate_ket, map_smul,
      map_sum, mulEquivLIE_ket]
    have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv (charCongr e).toEquiv _ _ fun χ ↦ ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      charCongr_apply, MulEquiv.symm_apply_apply]
    congr 2
    simp [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

private theorem mulEquivLIE_transport_circuit {G H : Type*} [CommGroup G] [CommGroup H]
    [Fintype G] [Fintype H] (e : G ≃* H) (L : List (ElementaryCliffordGate G))
    (ψ : EuclideanSpace ℂ G) :
    mulEquivLIE e ((evalElementaryCircuit L :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ) =
      (evalElementaryCircuit (L.map (transportGateLocal e)) :
        EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ H) (mulEquivLIE e ψ) := by
  induction L with
  | nil => simp
  | cons g rest ih =>
    rw [List.map_cons, evalElementaryCircuit_cons, evalElementaryCircuit_cons, unitaryOp_mul_apply,
      unitaryOp_mul_apply, mulEquivLIE_transport_gate, ih]

/-! ### Headline Theorems: Generalized Gottesman–Knill (`main.tex:393-396`) -/

/-- Generalized Gottesman–Knill theorem for elementary Clifford circuits over an arbitrary finite
abelian group $G$ (`main.tex:393-396`): given any finite abelian group $G$ and any elementary
Clifford circuit $L$, there exist an invariant-factor presentation
$e : G \simeq \prod_{k=0}^{d-1} \mathbb{Z}_{q_k}$ ($d \le \lfloor \log_2 |G| \rfloor$) and a
computable list of classical Clifford gates `gates` of length `L.length` such that:
1. The computable classical tableau simulator `simCircuit` followed by `simMeasureProb` computes
   the **exact** Born-rule probability `Cslib.Quantum.measureProb` of every computational-basis
   outcome $g \in G$, and
2. The total number of integer operations `simTotalSteps d gates.length` is bounded by
   $20 (|L| + 1)(\lfloor \log_2 |G| \rfloor + 1)^3$. -/
public theorem gottesman_knill_elementary_circuit {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (L : List (ElementaryCliffordGate G)) :
    ∃ (d : ℕ) (q : Fin d → ℕ) (q₀ : ℕ) (e : G ≃* ModGroup q)
      (gates : List (ClassicalCliffordGate d)),
      d ≤ Nat.log 2 (Fintype.card G) ∧
      0 < q₀ ∧
      (∀ k : Fin d, 1 < q k ∧ q k ∣ q₀) ∧
      gates.length = L.length ∧
      simTotalSteps d gates.length ≤
        20 * (L.length + 1) * (Nat.log 2 (Fintype.card G) + 1) ^ 3 ∧
      ∀ g : G,
        ((simMeasureProb q q₀ (simCircuit q q₀ gates (initTableau d))
          (groupToVec q (e g)) : ℚ) : ℝ) =
          measureProb (((evalElementaryCircuit L : UnitaryOp G) :
            EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))) {g} := by
  classical
  obtain ⟨d, q, hq_gt, hq_dvd_next, hd_log, ⟨e⟩⟩ := exists_invariant_factor_equiv G
  let q₀ : ℕ := if h : 0 < d then q ⟨0, h⟩ else 1
  have hq₀_pos : 0 < q₀ := by
    by_cases h : 0 < d
    · simp only [q₀, h, ↓reduceDIte]; have := hq_gt ⟨0, h⟩; omega
    · simp [q₀, h]
  have hq_dvd_q0 : ∀ k : Fin d, q k ∣ q₀ := by
    intro k
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h ↦ by have := k.2; omega)
    simp only [q₀, hd_pos, ↓reduceDIte]
    have haux : ∀ r : ℕ, (hr : r < d) → q ⟨r, hr⟩ ∣ q ⟨0, hd_pos⟩ := by
      intro r
      induction r with
      | zero => intro _; exact dvd_refl _
      | succ m ih =>
        intro hm
        exact dvd_trans (hq_dvd_next ⟨m, by omega⟩ hm) (ih (by omega))
    exact haux k.1 k.2
  have hq_cond : ∀ k : Fin d, 0 < q k ∧ q k ∣ q₀ :=
    fun k ↦ ⟨by have := hq_gt k; omega, hq_dvd_q0 k⟩
  have : ∀ k : Fin d, NeZero (q k) := fun k ↦ ⟨(hq_cond k).1.ne'⟩
  let L' : List (ElementaryCliffordGate (ModGroup q)) := L.map (transportGateLocal e)
  have hbuild : ∀ (M : List (ElementaryCliffordGate (ModGroup q))),
      ∃ (gates : List (ClassicalCliffordGate d))
        (S : Subgroup (UnitaryOp (ModGroup q))),
        gates.length = M.length ∧
        IsStabilizerSubgroup S ∧
        Subgroup.closure (Set.range (fun k : Fin d ↦
          evalPauliRow q q₀ hq_cond (simCircuit q q₀ gates (initTableau d) k))) = S ∧
        ∀ N ∈ S, (N : EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q))
          (((evalElementaryCircuit M : UnitaryOp (ModGroup q)) :
            EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q))
              (ket (1 : ModGroup q))) =
          ((evalElementaryCircuit M : UnitaryOp (ModGroup q)) :
            EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q))
              (ket (1 : ModGroup q)) := by
    intro M
    induction M with
    | nil =>
      obtain ⟨hS0, hfix0⟩ := stabilizer_ket_one (ModGroup q)
      refine ⟨[], ketOneStabilizer (ModGroup q), rfl, hS0, closure_initTableau hq₀_pos hq_cond,
        fun N hN ↦ by simpa using hfix0 N hN⟩
    | cons gate rest ih =>
      obtain ⟨gates_r, S_r, hlen_r, hS_r, hgen_r, hfix_r⟩ := ih
      obtain ⟨cg, hcg⟩ := exists_classicalGate_of_elementary hq₀_pos hq_cond gate
      let U := evalElementaryGate gate
      have hU_cliff : U ∈ cliffordGroup (ModGroup q) := evalElementaryGate_mem_cliffordGroup gate
      obtain ⟨hS_new, hfix_new⟩ := stabilizer_clifford_conj hU_cliff hS_r hfix_r
      refine ⟨cg :: gates_r, conjSubgroup U S_r, by simp [hlen_r], hS_new, ?_, ?_⟩
      · have hmap : Subgroup.closure (Set.range (fun k : Fin d ↦
            evalPauliRow q q₀ hq_cond (simCircuit q q₀ (cg :: gates_r) (initTableau d) k))) =
            conjSubgroup U S_r := by
          have hset : Set.range (fun k : Fin d ↦
              evalPauliRow q q₀ hq_cond (simCircuit q q₀ (cg :: gates_r) (initTableau d) k)) =
              (MulAut.conj U).toMonoidHom '' Set.range (fun k : Fin d ↦
                evalPauliRow q q₀ hq_cond (simCircuit q q₀ gates_r (initTableau d) k)) := by
            ext x
            simp only [Set.mem_range, Set.mem_image]
            constructor
            · rintro ⟨k, rfl⟩
              refine ⟨evalPauliRow q q₀ hq_cond (simCircuit q q₀ gates_r (initTableau d) k),
                ⟨k, rfl⟩, ?_⟩
              exact (evalPauliRow_applyCliffordToRow hq₀_pos hq_cond hcg _).symm
            · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
              exact ⟨k, evalPauliRow_applyCliffordToRow hq₀_pos hq_cond hcg _⟩
          rw [hset, ← MonoidHom.map_closure, hgen_r, conjSubgroup_eq_map]
        exact hmap
      · intro N hN
        rw [evalElementaryCircuit_cons, unitaryOp_mul_apply]
        exact hfix_new N hN
  obtain ⟨gates, S, hlen, hS, hgen, hfix⟩ := hbuild L'
  have hlen_L : gates.length = L.length := by simpa [L'] using hlen
  have hsteps : simTotalSteps d gates.length ≤
      20 * (L.length + 1) * (Nat.log 2 (Fintype.card G) + 1) ^ 3 := by
    calc simTotalSteps d gates.length
        ≤ 20 * (gates.length + 1) * (d + 1) ^ 3 := simTotalSteps_le d gates.length
      _ = 20 * (L.length + 1) * (d + 1) ^ 3 := by rw [hlen_L]
      _ ≤ 20 * (L.length + 1) * (Nat.log 2 (Fintype.card G) + 1) ^ 3 := by
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hd_log 1) 3)
  refine ⟨d, q, q₀, e, gates, hd_log, hq₀_pos, fun k ↦ ⟨hq_gt k, hq_dvd_q0 k⟩, hlen_L, hsteps, ?_⟩
  intro g
  let ψ' := ((evalElementaryCircuit L' : UnitaryOp (ModGroup q)) :
    EuclideanSpace ℂ (ModGroup q) →L[ℂ] EuclideanSpace ℂ (ModGroup q)) (ket (1 : ModGroup q))
  have hψ'_norm : ‖ψ'‖ = 1 := by rw [Unitary.norm_map, norm_ket]
  rw [simMeasureProb_sound hq₀_pos hq_cond hS hgen hψ'_norm hfix (e g)]
  have hψ_transport : mulEquivLIE e
      (((evalElementaryCircuit L : UnitaryOp G) :
        EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))) = ψ' := by
    rw [mulEquivLIE_transport_circuit e L (ket (1 : G)), mulEquivLIE_ket, map_one]
  simp only [measureProb, Finset.sum_singleton]
  have hcoord : ψ'.ofLp (e g) =
      (((evalElementaryCircuit L : UnitaryOp G) :
        EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp g := by
    rw [← hψ_transport]
    change (((evalElementaryCircuit L : UnitaryOp G) :
      EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))).ofLp (e.symm (e g)) = _
    rw [MulEquiv.symm_apply_apply]
  rw [hcoord]

/-- Section 3 Theorem (`main.tex:393-396`, Generalized Gottesman–Knill Theorem):
Combining `gottesman_knill_elementary_circuit` with Theorem `main-theorem-1`
(`clifford_generating_set_theorem`), every Clifford operator $U \in \mathrm{Cliff}(G)$ over any
finite abelian group $G$ admits an exact polynomial-time computable classical simulation on
$\ket{1}$ computing `Cslib.Quantum.measureProb (U (ket 1)) {g}` for all $g \in G$ in at most
$560 (\lfloor \log_2 |G| \rfloor + 1)^4$ integer operations. -/
public theorem gottesman_knill_clifford_simulation {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (U : UnitaryOp G) (hU : U ∈ cliffordGroup G) :
    ∃ (d : ℕ) (q : Fin d → ℕ) (q₀ : ℕ) (e : G ≃* ModGroup q)
      (gates : List (ClassicalCliffordGate d)),
      d ≤ Nat.log 2 (Fintype.card G) ∧
      0 < q₀ ∧
      (∀ k : Fin d, 1 < q k ∧ q k ∣ q₀) ∧
      gates.length ≤ 23 * Nat.log 2 (Fintype.card G) + 4 ∧
      simTotalSteps d gates.length ≤ 560 * (Nat.log 2 (Fintype.card G) + 1) ^ 4 ∧
      ∀ g : G,
        ((simMeasureProb q q₀ (simCircuit q q₀ gates (initTableau d))
          (groupToVec q (e g)) : ℚ) : ℝ) =
          measureProb ((U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) (ket (1 : G))) {g} := by
  obtain ⟨ω, L, hL_len, hU_eq⟩ := clifford_generating_set_theorem U hU
  obtain ⟨d, q, q₀, e, gates, hd_log, hq₀_pos, hq_all, hglen, hsteps, hprob⟩ :=
    gottesman_knill_elementary_circuit L
  refine ⟨d, q, q₀, e, gates, hd_log, hq₀_pos, hq_all, by omega, ?_, ?_⟩
  · have h1 : L.length + 1 ≤ 28 * (Nat.log 2 (Fintype.card G) + 1) := by omega
    calc simTotalSteps d gates.length
        ≤ 20 * (L.length + 1) * (Nat.log 2 (Fintype.card G) + 1) ^ 3 := hsteps
      _ ≤ 20 * (28 * (Nat.log 2 (Fintype.card G) + 1)) *
            (Nat.log 2 (Fintype.card G) + 1) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h1)
      _ = 560 * (Nat.log 2 (Fintype.card G) + 1) ^ 4 := by ring
  · intro g
    rw [hprob g, hU_eq, unitaryOp_mul_apply, phaseOp_apply, measureProb_smul, Circle.norm_coe,
      one_pow, one_mul]

/-- Intermediate-measurement extension of the Generalized Gottesman–Knill theorem (`main.tex:395`,
Bermejo-Vega–Van den Nest): starting from any stabilizer state $(S, \psi)$, applying any Clifford
operator $U \in \mathrm{Cliff}(G)$ followed by a projective measurement of any finite-order Pauli
observable $Q \in \mathrm{Pauli}(G)$ ($Q^r = 1$, $r > 0$) produces exact rational outcome
probabilities $1/m$ ($m \mid r$) and transitions to a new stabilizer subgroup $S_\zeta$ stabilizing
the post-measurement state. -/
public theorem gottesman_knill_intermediate_measurement_step {G : Type*} [CommGroup G] [Fintype G]
    {S : Subgroup (UnitaryOp G)} (hS : IsStabilizerSubgroup S)
    {ψ : EuclideanSpace ℂ G} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ M ∈ S, (M : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ = ψ)
    {U : UnitaryOp G} (hU : U ∈ cliffordGroup G)
    {Q : UnitaryOp G} (hQ : Q ∈ pauliGroup G) {r : ℕ} (hr : 0 < r) (hQr : Q ^ r = 1) :
    let S' := conjSubgroup U S
    let ψ' := (U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ
    let hS' : IsStabilizerSubgroup S' := (stabilizer_clifford_conj hU hS hfix).1
    let c : S' →* Circle := (pauliCommHom ⟨Q, hQ⟩).comp (Subgroup.inclusion hS'.le_pauli)
    let m : ℕ := Nat.card c.range
    m ∣ r ∧ ∃ β : Circle,
      ((Q ^ m : UnitaryOp G) : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ' = (β : ℂ) • ψ' ∧
      ∀ ζ : Circle, ζ ^ r = 1 →
        (ζ ^ m = β →
          ‖pauliSpectralProj Q r ζ ψ'‖ ^ 2 = (m : ℝ)⁻¹ ∧
          let Sζ : Subgroup (UnitaryOp G) :=
            c.ker.map S'.subtype ⊔ Subgroup.zpowers (phaseOp ζ⁻¹ * Q)
          IsStabilizerSubgroup Sζ ∧
          ‖((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ'‖ = 1 ∧
          ∀ N ∈ Sζ, (N : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G)
            (((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ') =
            ((Real.sqrt m : ℝ) : ℂ) • pauliSpectralProj Q r ζ ψ') ∧
        (ζ ^ m ≠ β → pauliSpectralProj Q r ζ ψ' = 0) := by
  obtain ⟨hS', hfix'⟩ := stabilizer_clifford_conj hU hS hfix
  have hψ' : ‖(U : EuclideanSpace ℂ G →L[ℂ] EuclideanSpace ℂ G) ψ‖ = 1 := by
    rw [Unitary.norm_map, hψ]
  exact stabilizer_pauli_measurement_update hS' hψ' hfix' hQ hr hQr

end Papers.arxiv_2402_13994
