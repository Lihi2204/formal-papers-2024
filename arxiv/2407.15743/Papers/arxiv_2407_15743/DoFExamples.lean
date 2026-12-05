module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2407_15743.DoF

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Achievable DoF Benchmark Examples (Section III, Examples 1 and 3)

This module formalizes the two concrete MIMO coded-caching benchmark examples from Section III of
*Cache-Aided MIMO Communications: DoF Analysis and Transmitter Optimization* (`arXiv:2407.15743v3`)
under standard Lean axioms (Example 2 `\label{exmp:dof_behavior}` is the asymptotic/regime
behavior discussion):

1. **Example 1 (`\label{exmp:x2serv}`, `K = 3, L = 3, G = 2, t = 1, Ω = 3, β = 2`)**: exact
   maximum achievable DoF `maxAchievableDoF 3 3 2 1 = 6 > 2 * 1 + 3`, explicit full-rank `2 × 3`
   complex channel matrices `exmp1H`, ZF transmit beamformers `exmp1W`, invertible `2 × 2` receive
   combiners `exmp1U`, transmit/receive ZF verification `exmp1_zf_conditions`, and exact
   interference-free recovery `exmp1_exact_decoding`.
2. **Example 3 (`\label{exmp:x0serv}`, `K = 10, L = 6, G = 4, t = 1, Ω* = 3, β* = 4`)**: unique
   optimal pair `(Ω*, β*) = (3, 4)` attaining `maxAchievableDoF 10 6 4 1 = 12` with `S = 2` and
   subpacketization `32` (`exmp2_maxAchievableDoF_unique`), explicit full-rank `4 × 6` complex
   channels `exmp2H`, invertible `4 × 4` receive combiners `exmp2U`, 12 ZF transmit beamformers
   `exmp2W` with nullity `2` and pairwise orthogonality (`exmp2_nullity_and_orthogonality`), and
   exact 12-stream interference-free decoding (`exmp2_exact_decoding`).

## Main declarations

- `Papers.arxiv_2407_15743.exmp1_maxAchievableDoF`,
  `Papers.arxiv_2407_15743.exmp1H`, `Papers.arxiv_2407_15743.exmp1W`,
  `Papers.arxiv_2407_15743.exmp1U`, `Papers.arxiv_2407_15743.exmp1_zf_conditions`,
  `Papers.arxiv_2407_15743.exmp1_exact_decoding`
- `Papers.arxiv_2407_15743.exmp2_maxAchievableDoF_unique`,
  `Papers.arxiv_2407_15743.exmp2Target`, `Papers.arxiv_2407_15743.exmp2H`,
  `Papers.arxiv_2407_15743.exmp2U`, `Papers.arxiv_2407_15743.exmp2NullVec`,
  `Papers.arxiv_2407_15743.exmp2Slot1`, `Papers.arxiv_2407_15743.exmp2W`,
  `Papers.arxiv_2407_15743.exmp2_nullity_and_orthogonality`,
  `Papers.arxiv_2407_15743.exmp2_exact_decoding`

## Source correspondence

- `DoF.tex` (`\label{exmp:x2serv}` and `\label{exmp:x0serv}`).
-/

public section

namespace Papers.arxiv_2407_15743

section Examples

open Finset
open scoped Matrix Papers.arxiv_2407_15743

/-- On `(K = 3, L = 3, G = 2, t = 1)`, `maxAchievableDoF 3 3 2 1 = 6 > 2 * 1 + 3`. -/
theorem exmp1_maxAchievableDoF :
    maxAchievableDoF 3 3 2 1 = 6 ∧ 2 * 1 + 3 < maxAchievableDoF 3 3 2 1 := by
  have hfeas : IsDoFFeasible 3 2 1 3 2 := by decide
  have hge : 6 ≤ maxAchievableDoF 3 3 2 1 := mul_le_maxAchievableDoF (by norm_num) hfeas
  have hle : maxAchievableDoF 3 3 2 1 ≤ 6 := by
    rw [maxAchievableDoF_def, Finset.sup_le_iff]
    rintro ⟨Ω, β⟩ hp; obtain ⟨hK, hfp⟩ := mem_feasibleDoFPairs_iff.mp hp
    exact Nat.mul_le_mul hK ((isDoFFeasible_def 3 2 1 Ω β).mp hfp).2.2.1
  have heq : maxAchievableDoF 3 3 2 1 = 6 := le_antisymm hle hge
  exact ⟨heq, by omega⟩

/-- Explicit full-rank `2 × 3` complex channel matrices for `(K = 3, L = 3, G = 2)`. -/
def exmp1H (k : Fin 3) : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if k = 0 then (match i.val, j.val with | 0, 0 | 0, 2 | 1, 1 | 1, 2 => 1 | _, _ => 0)
    else if k = 1 then (match i.val, j.val with | 0, 0 | 0, 1 | 1, 1 | 1, 2 => 1 | _, _ => 0)
    else (match i.val, j.val with | 0, 0 | 0, 1 | 1, 0 | 1, 2 => 1 | _, _ => 0)

/-- Explicit ZF transmit beamformers `w_0, w_1, w_2 ∈ ℂ^3` where `w_k` nulls user `k`. -/
def exmp1W (k : Fin 3) : Fin 3 → ℂ :=
  if k = 0 then ![1, 1, -1] else if k = 1 then ![1, -1, 1] else ![-1, 1, 1]

/-- Explicit invertible `2 × 2` receive combiners `U_k = [u_{k,0}, u_{k,1}]` for the 3-user
benchmark. -/
noncomputable def exmp1U (_ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val ≠ j.val then (2 : ℂ)⁻¹ else 0

private lemma exmp1_channel_eval :
    (exmp1H 0 *ᵥ exmp1W 0 = ![0, 0] ∧ exmp1H 0 *ᵥ exmp1W 1 = ![2, 0] ∧
      exmp1H 0 *ᵥ exmp1W 2 = ![0, 2]) ∧
    (exmp1H 1 *ᵥ exmp1W 1 = ![0, 0] ∧ exmp1H 1 *ᵥ exmp1W 0 = ![2, 0] ∧
      exmp1H 1 *ᵥ exmp1W 2 = ![0, 2]) ∧
    (exmp1H 2 *ᵥ exmp1W 2 = ![0, 0] ∧ exmp1H 2 *ᵥ exmp1W 0 = ![2, 0] ∧
      exmp1H 2 *ᵥ exmp1W 1 = ![0, 2]) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext i; fin_cases i <;>
      simp [exmp1H, exmp1W, Matrix.mulVec, dotProduct, Fin.sum_univ_three, one_add_one_eq_two])

private lemma exmp1_U_mulVec (k : Fin 3) (v : Fin 2 → ℂ) :
    (exmp1U k)ᴴ *ᵥ v = ![(2 : ℂ)⁻¹ * v 1, (2 : ℂ)⁻¹ * v 0] := by
  have h2 : (starRingEnd ℂ) 2 = (2 : ℂ) := map_ofNat _ 2
  ext i; fin_cases i <;>
    simp [exmp1U, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, h2]

/-- Verification of all transmit and receive ZF conditions for the 3-user benchmark. -/
theorem exmp1_zf_conditions :
    (∀ k : Fin 3, (exmp1U k)ᴴ *ᵥ (exmp1H k *ᵥ exmp1W k) = 0) ∧
    (exmp1W 0 ∈ LinearMap.ker (equivInterfChannelMap exmp1H exmp1U Finset.univ 1 {2}) ∧
      exmp1W 1 ∈ LinearMap.ker (equivInterfChannelMap exmp1H exmp1U Finset.univ 0 {2}) ∧
      exmp1W 2 ∈ LinearMap.ker (equivInterfChannelMap exmp1H exmp1U Finset.univ 0 {1})) ∧
    (((exmp1U 0)ᴴ *ᵥ (exmp1H 0 *ᵥ exmp1W 1)) 0 = 0 ∧
      ((exmp1U 0)ᴴ *ᵥ (exmp1H 0 *ᵥ exmp1W 2)) 1 = 0 ∧
      ((exmp1U 1)ᴴ *ᵥ (exmp1H 1 *ᵥ exmp1W 0)) 0 = 0 ∧
      ((exmp1U 1)ᴴ *ᵥ (exmp1H 1 *ᵥ exmp1W 2)) 1 = 0 ∧
      ((exmp1U 2)ᴴ *ᵥ (exmp1H 2 *ᵥ exmp1W 0)) 0 = 0 ∧
      ((exmp1U 2)ᴴ *ᵥ (exmp1H 2 *ᵥ exmp1W 1)) 1 = 0) := by
  obtain ⟨⟨h00, h01, h02⟩, ⟨h11, h10, h12⟩, ⟨h22, h20, h21⟩⟩ := exmp1_channel_eval
  have hnull : ∀ k : Fin 3, (exmp1U k)ᴴ *ᵥ (exmp1H k *ᵥ exmp1W k) = 0 := by
    intro k; fin_cases k
    · change (exmp1U 0)ᴴ *ᵥ (exmp1H 0 *ᵥ exmp1W 0) = 0
      rw [h00, exmp1_U_mulVec]; ext i; fin_cases i <;> simp
    · change (exmp1U 1)ᴴ *ᵥ (exmp1H 1 *ᵥ exmp1W 1) = 0
      rw [h11, exmp1_U_mulVec]; ext i; fin_cases i <;> simp
    · change (exmp1U 2)ᴴ *ᵥ (exmp1H 2 *ᵥ exmp1W 2) = 0
      rw [h22, exmp1_U_mulVec]; ext i; fin_cases i <;> simp
  refine ⟨hnull, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_ker_equivInterfChannelMap_iff]; intro k' hk'; rw [mem_interfUsers_iff] at hk'
    have h0 : k' = 0 := by fin_cases k' <;> simp_all
    exact h0 ▸ hnull 0
  · rw [mem_ker_equivInterfChannelMap_iff]; intro k' hk'; rw [mem_interfUsers_iff] at hk'
    have h1 : k' = 1 := by fin_cases k' <;> simp_all
    exact h1 ▸ hnull 1
  · rw [mem_ker_equivInterfChannelMap_iff]; intro k' hk'; rw [mem_interfUsers_iff] at hk'
    have h2 : k' = 2 := by fin_cases k' <;> simp_all
    exact h2 ▸ hnull 2
  · rw [h01, exmp1_U_mulVec]; simp
  · rw [h02, exmp1_U_mulVec]; simp
  · rw [h10, exmp1_U_mulVec]; simp
  · rw [h12, exmp1_U_mulVec]; simp
  · rw [h20, exmp1_U_mulVec]; simp
  · rw [h21, exmp1_U_mulVec]; simp

private lemma exmp1_U_cancel_two (k : Fin 3) (a b : ℂ) (zv : Fin 2 → ℂ) :
    (exmp1U k)ᴴ *ᵥ (![2 * b, 2 * a] + zv) = ![a, b] + (exmp1U k)ᴴ *ᵥ zv := by
  have h2inv : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  rw [Matrix.mulVec_add, exmp1_U_mulVec]; congr 1
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one];
     rw [← mul_assoc, h2inv, one_mul])

/-- Exact interference-free decoding for the 3-user benchmark: after subtracting each user's two
cached fragments and applying `U_kᴴ`, users `0, 1, 2` recover `(A₂, A₃)`, `(B₁, B₃)`, and
`(C₁, C₂)` exactly up to filtered noise. -/
theorem exmp1_exact_decoding (A₂ A₃ B₁ B₃ C₁ C₂ : ℂ) (z : Fin 3 → Fin 2 → ℂ) :
    let x : Fin 3 → ℂ := (A₂ + B₁) • exmp1W 2 + (A₃ + C₁) • exmp1W 1 + (B₃ + C₂) • exmp1W 0
    (exmp1U 0)ᴴ *ᵥ (rxSignal (exmp1H 0) x (z 0) -
        B₁ • (exmp1H 0 *ᵥ exmp1W 2) - C₁ • (exmp1H 0 *ᵥ exmp1W 1)) =
      ![A₂, A₃] + (exmp1U 0)ᴴ *ᵥ (z 0) ∧
    (exmp1U 1)ᴴ *ᵥ (rxSignal (exmp1H 1) x (z 1) -
        A₂ • (exmp1H 1 *ᵥ exmp1W 2) - C₂ • (exmp1H 1 *ᵥ exmp1W 0)) =
      ![B₁, B₃] + (exmp1U 1)ᴴ *ᵥ (z 1) ∧
    (exmp1U 2)ᴴ *ᵥ (rxSignal (exmp1H 2) x (z 2) -
        A₃ • (exmp1H 2 *ᵥ exmp1W 1) - B₃ • (exmp1H 2 *ᵥ exmp1W 0)) =
      ![C₁, C₂] + (exmp1U 2)ᴴ *ᵥ (z 2) := by
  intro x
  obtain ⟨⟨h00, h01, h02⟩, ⟨h11, h10, h12⟩, ⟨h22, h20, h21⟩⟩ := exmp1_channel_eval
  refine ⟨?_, ?_, ?_⟩
  · rw [rxSignal_def, ← exmp1_U_cancel_two 0 A₂ A₃ (z 0)]; congr 1
    dsimp only [x]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h00, h01, h02]
    ext i; fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · rw [rxSignal_def, ← exmp1_U_cancel_two 1 B₁ B₃ (z 1)]; congr 1
    dsimp only [x]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h11, h10, h12]
    ext i; fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · rw [rxSignal_def, ← exmp1_U_cancel_two 2 C₁ C₂ (z 2)]; congr 1
    dsimp only [x]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h22, h20, h21]
    ext i; fin_cases i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- On `(K = 10, L = 6, G = 4, t = 1)`, `maxAchievableDoF 10 6 4 1 = 12` is attained uniquely at
`(Ω*, β*) = (3, 4)`, with `S = 2` and subpacketization factor `4 * choose 8 1 = 32`. -/
theorem exmp2_maxAchievableDoF_unique :
    maxAchievableDoF 10 6 4 1 = 12 ∧
    (∀ Ω β, Ω ≤ 10 → IsDoFFeasible 6 4 1 Ω β → Ω * β = 12 → Ω = 3 ∧ β = 4) ∧
    Nat.choose (3 - 1) 1 = 2 ∧
    4 * Nat.choose (10 - 1 - 1) (3 - 1 - 1) = 32 := by
  have hfeas34 : IsDoFFeasible 6 4 1 3 4 := by decide
  have hge : 12 ≤ maxAchievableDoF 10 6 4 1 := mul_le_maxAchievableDoF (by norm_num) hfeas34
  have hbound : ∀ Ω β, Ω ≤ 10 → IsDoFFeasible 6 4 1 Ω β →
      Ω * β ≤ 12 ∧ (Ω * β = 12 → Ω = 3 ∧ β = 4) := by
    intro Ω β hK hfp
    obtain ⟨hΩ, hβ1, hβ, _⟩ := (isDoFFeasible_def 6 4 1 Ω β).mp hfp
    have hlt := interfDim_lt_L_of_isDoFFeasible hfp
    have hcases : β = 1 ∨ β = 2 ∨ β = 3 ∨ β = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have hle : maxAchievableDoF 10 6 4 1 ≤ 12 := by
    rw [maxAchievableDoF_def, Finset.sup_le_iff]
    rintro ⟨Ω, β⟩ hp; obtain ⟨hK, hfp⟩ := mem_feasibleDoFPairs_iff.mp hp
    exact (hbound Ω β hK hfp).1
  exact ⟨le_antisymm hle hge, fun Ω β hK hfp heq ↦ (hbound Ω β hK hfp).2 heq, by decide, by decide⟩

/-- Target 3-user subset `{0, 1, 2} ⊆ Fin 10` for the 10-user benchmark slot `s = 1`. -/
def exmp2Target : Finset (Fin 10) := {0, 1, 2}

/-- Explicit full-rank `4 × 6` complex channel matrices for `(K = 10, L = 6, G = 4)`,
block-doubling the `2 × 3` channels `exmp1H`. -/
def exmp2H (k : Fin 10) : Matrix (Fin 4) (Fin 6) ℂ :=
  Matrix.of fun i j ↦
    if k.val % 3 = 0 then
      (match i.val, j.val with
      | 0, 0 | 0, 2 | 1, 1 | 1, 2 | 2, 3 | 2, 5 | 3, 4 | 3, 5 => 1 | _, _ => 0)
    else if k.val % 3 = 1 then
      (match i.val, j.val with
      | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 3 | 2, 4 | 3, 4 | 3, 5 => 1 | _, _ => 0)
    else
      (match i.val, j.val with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 3 | 2, 4 | 3, 3 | 3, 5 => 1 | _, _ => 0)

/-- Explicit invertible `4 × 4` receive combiners for the 10-user benchmark. -/
noncomputable def exmp2U (_ : Fin 10) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 | 3, 1 | 0, 2 | 2, 3 => (2 : ℂ)⁻¹
    | _, _ => 0

/-- Orthogonal basis vectors in `ℂ^6` spanning the 2-dimensional nullspace `ker (U_uᴴ * H_u)`. -/
def exmp2NullVec (u : Fin 3) (q : Fin 2) : Fin 6 → ℂ := fun l ↦
  if q = 0 then
    if u = 0 then (match l.val with | 0 | 1 => 1 | 2 => -1 | _ => 0)
    else if u = 1 then (match l.val with | 0 | 2 => 1 | 1 => -1 | _ => 0)
    else (match l.val with | 0 => -1 | 1 | 2 => 1 | _ => 0)
  else
    if u = 0 then (match l.val with | 3 | 4 => 1 | 5 => -1 | _ => 0)
    else if u = 1 then (match l.val with | 3 | 5 => 1 | 4 => -1 | _ => 0)
    else (match l.val with | 3 => -1 | 4 | 5 => 1 | _ => 0)

/-- Slot-1 stream assignment `M_k(1)` for the 10-user benchmark (`K = 10, t = 1, β = 4`). -/
def exmp2Slot1 (k : Fin 10) : Finset (Finset (Fin 10) × Fin 4) :=
  if k = 0 then {({1}, 0), ({1}, 1), ({2}, 0), ({2}, 1)}
  else if k = 1 then {({0}, 0), ({0}, 1), ({2}, 0), ({2}, 1)}
  else if k = 2 then {({0}, 0), ({0}, 1), ({1}, 0), ({1}, 1)}
  else ∅

/-- Explicit 12 ZF transmit beamformers for the 10-user benchmark slot `s = 1`. -/
def exmp2W (st : Fin 10 × Finset (Fin 10) × Fin 4) : Fin 6 → ℂ :=
  let q : Fin 2 := ⟨st.2.2.val % 2, Nat.mod_lt _ (by omega)⟩
  if st.1 = 0 ∧ st.2.1 = {1} then exmp2NullVec 2 q
  else if st.1 = 0 ∧ st.2.1 = {2} then exmp2NullVec 1 q
  else if st.1 = 1 ∧ st.2.1 = {0} then exmp2NullVec 2 q
  else if st.1 = 1 ∧ st.2.1 = {2} then exmp2NullVec 0 q
  else if st.1 = 2 ∧ st.2.1 = {0} then exmp2NullVec 1 q
  else if st.1 = 2 ∧ st.2.1 = {1} then exmp2NullVec 0 q
  else 0

private lemma exmp2_H_mulVec (v : Fin 6 → ℂ) :
    exmp2H 0 *ᵥ v = ![v 0 + v 2, v 1 + v 2, v 3 + v 5, v 4 + v 5] ∧
    exmp2H 1 *ᵥ v = ![v 0 + v 1, v 1 + v 2, v 3 + v 4, v 4 + v 5] ∧
    exmp2H 2 *ᵥ v = ![v 0 + v 1, v 0 + v 2, v 3 + v 4, v 3 + v 5] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [exmp2H, Matrix.mulVec, dotProduct, Fin.sum_univ_six])

private lemma exmp2_U_mulVec (k : Fin 10) (y : Fin 4 → ℂ) :
    (exmp2U k)ᴴ *ᵥ y = ![(2 : ℂ)⁻¹ * y 1, (2 : ℂ)⁻¹ * y 3, (2 : ℂ)⁻¹ * y 0, (2 : ℂ)⁻¹ * y 2] := by
  have h2 : (starRingEnd ℂ) 2 = (2 : ℂ) := map_ofNat _ 2
  ext i; fin_cases i <;>
    simp [exmp2U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four, h2]

private lemma exmp2_H_nullVec_eval :
    (exmp2H 0 *ᵥ exmp2NullVec 0 0 = 0 ∧ exmp2H 0 *ᵥ exmp2NullVec 0 1 = 0 ∧
      exmp2H 1 *ᵥ exmp2NullVec 1 0 = 0 ∧ exmp2H 1 *ᵥ exmp2NullVec 1 1 = 0 ∧
      exmp2H 2 *ᵥ exmp2NullVec 2 0 = 0 ∧ exmp2H 2 *ᵥ exmp2NullVec 2 1 = 0) ∧
    (((exmp2U 0)ᴴ * exmp2H 0) *ᵥ exmp2NullVec 2 0 = ![1, 0, 0, 0] ∧
      ((exmp2U 0)ᴴ * exmp2H 0) *ᵥ exmp2NullVec 2 1 = ![0, 1, 0, 0] ∧
      ((exmp2U 0)ᴴ * exmp2H 0) *ᵥ exmp2NullVec 1 0 = ![0, 0, 1, 0] ∧
      ((exmp2U 0)ᴴ * exmp2H 0) *ᵥ exmp2NullVec 1 1 = ![0, 0, 0, 1]) ∧
    (((exmp2U 1)ᴴ * exmp2H 1) *ᵥ exmp2NullVec 2 0 = ![1, 0, 0, 0] ∧
      ((exmp2U 1)ᴴ * exmp2H 1) *ᵥ exmp2NullVec 2 1 = ![0, 1, 0, 0] ∧
      ((exmp2U 1)ᴴ * exmp2H 1) *ᵥ exmp2NullVec 0 0 = ![0, 0, 1, 0] ∧
      ((exmp2U 1)ᴴ * exmp2H 1) *ᵥ exmp2NullVec 0 1 = ![0, 0, 0, 1]) ∧
    (((exmp2U 2)ᴴ * exmp2H 2) *ᵥ exmp2NullVec 1 0 = ![1, 0, 0, 0] ∧
      ((exmp2U 2)ᴴ * exmp2H 2) *ᵥ exmp2NullVec 1 1 = ![0, 1, 0, 0] ∧
      ((exmp2U 2)ᴴ * exmp2H 2) *ᵥ exmp2NullVec 0 0 = ![0, 0, 1, 0] ∧
      ((exmp2U 2)ᴴ * exmp2H 2) *ᵥ exmp2NullVec 0 1 = ![0, 0, 0, 1]) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (try rw [← Matrix.mulVec_mulVec, exmp2_U_mulVec]) <;>
    (first | rw [(exmp2_H_mulVec _).1] | rw [(exmp2_H_mulVec _).2.1]
           | rw [(exmp2_H_mulVec _).2.2]) <;>
    (ext i; fin_cases i <;> simp [exmp2NullVec, one_add_one_eq_two])

private lemma exmp2_U_mul_H_surj (k : Fin 10) (hk : k ∈ exmp2Target) :
    Function.Surjective (Matrix.mulVecLin ((exmp2U k)ᴴ * exmp2H k)) := by
  intro y
  have h2inv : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by simpa [exmp2Target] using hk
  rcases hk_cases with rfl | rfl | rfl
  · refine ⟨![2 * y 2, 2 * y 0, 0, 2 * y 3, 2 * y 1, 0], ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, (exmp2_H_mulVec _).1, exmp2_U_mulVec]
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, add_zero]; rw [← mul_assoc, h2inv, one_mul])
  · refine ⟨![2 * y 2, 0, 2 * y 0, 2 * y 3, 0, 2 * y 1], ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, (exmp2_H_mulVec _).2.1, exmp2_U_mulVec]
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]; rw [← mul_assoc, h2inv, one_mul])
  · refine ⟨![0, 2 * y 2, 2 * y 0, 0, 2 * y 3, 2 * y 1], ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, (exmp2_H_mulVec _).2.2, exmp2_U_mulVec]
    ext i; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_add]; rw [← mul_assoc, h2inv, one_mul])

private lemma exmp2_slot1_zf :
    ∀ k' ∈ exmp2Target, ∀ pq ∈ exmp2Slot1 k',
      exmp2W (k', pq) ∈
        LinearMap.ker (equivInterfChannelMap exmp2H exmp2U exmp2Target k' pq.1) := by
  obtain ⟨⟨h00, h01, h10, h11, h20, h21⟩, _, _, _⟩ := exmp2_H_nullVec_eval
  intro k' hk' pq hpq
  rw [mem_ker_equivInterfChannelMap_iff]; intro u hu; rw [mem_interfUsers_iff] at hu
  have hk_cases : k' = 0 ∨ k' = 1 ∨ k' = 2 := by simpa [exmp2Target] using hk'
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [exmp2Target] using hu.1
  rcases hk_cases with rfl | rfl | rfl
  · simp only [exmp2Slot1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl | rfl <;>
      (rcases hu_cases with rfl | rfl | rfl <;> simp [exmp2W, h10, h11, h20, h21] at hu ⊢)
  · simp only [exmp2Slot1, Fin.reduceEq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl | rfl <;>
      (rcases hu_cases with rfl | rfl | rfl <;> simp [exmp2W, h00, h01, h20, h21] at hu ⊢)
  · simp only [exmp2Slot1, Fin.reduceEq, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hpq
    rcases hpq with rfl | rfl | rfl | rfl <;>
      (rcases hu_cases with rfl | rfl | rfl <;> simp [exmp2W, h00, h01, h10, h11] at hu ⊢)

/-- Verification of the 10-user benchmark nullity (`6 - 4 = 2`), ZF membership of all 12 slot-1
beamformers, and exact orthogonality of the two beamformers sharing each packet index `P`. -/
theorem exmp2_nullity_and_orthogonality :
    (∀ k ∈ exmp2Target, ∀ P ∈ userPacketIndices exmp2Target 1 k,
      Module.finrank ℂ (LinearMap.ker (equivInterfChannelMap exmp2H exmp2U exmp2Target k P)) = 2) ∧
    (∀ k ∈ exmp2Target, ∀ pq ∈ exmp2Slot1 k,
      exmp2W (k, pq) ∈ LinearMap.ker (equivInterfChannelMap exmp2H exmp2U exmp2Target k pq.1)) ∧
    (∀ u : Fin 3, dotProduct (star (exmp2NullVec u 0)) (exmp2NullVec u 1) = 0) := by
  refine ⟨?_, exmp2_slot1_zf, fun u ↦ by simp [exmp2NullVec, dotProduct, Fin.sum_univ_six]⟩
  intro k hk P hP
  have hcard : #exmp2Target = 3 := by decide
  have hsurj : Function.Surjective (equivInterfChannelMap exmp2H exmp2U exmp2Target k P) := by
    intro y
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp (by simpa using card_interfUsers hcard hk hP)
    have hu_mem : u ∈ interfUsers exmp2Target k P := huEq ▸ Finset.mem_singleton_self u
    obtain ⟨x, hx⟩ := exmp2_U_mul_H_surj u (mem_interfUsers_iff.mp hu_mem).1
      fun j ↦ y (⟨u, hu_mem⟩, j)
    refine ⟨x, ?_⟩
    ext ⟨⟨v, hv⟩, j⟩
    have hvu : v = u := Finset.mem_singleton.mp (huEq ▸ hv)
    subst hvu
    rw [equivInterfChannelMap_def, Matrix.mulVecLin_apply]
    change (((exmp2U v)ᴴ * exmp2H v) *ᵥ x) j = y (⟨v, hv⟩, j)
    simpa only [Matrix.mulVecLin_apply] using congrFun hx j
  simpa using finrank_ker_equivInterfChannelMap_eq_of_surjective exmp2H exmp2U hcard hk hP hsurj

/-- Exact interference-free decoding of all 4 parallel streams at each of the 3 target users
`{0, 1, 2}` (12 streams total) in the 10-user benchmark slot `s = 1`, obtained directly via
`unicast_cache_cancel_zero_interference`. -/
theorem exmp2_exact_decoding (sym : Fin 10 × Finset (Fin 10) × Fin 4 → ℂ)
    (z : Fin 10 → Fin 4 → ℂ) :
    ((exmp2U 0)ᴴ *ᵥ
      (rxSignal (exmp2H 0) (unicastTxSignal exmp2W sym (activeStreams exmp2Target exmp2Slot1))
          (z 0) -
        ∑ st ∈ cachedInterfStreams exmp2Target exmp2Slot1 0, sym st • (exmp2H 0 *ᵥ exmp2W st))) =
      ![sym (0, {1}, 0), sym (0, {1}, 1), sym (0, {2}, 0), sym (0, {2}, 1)] +
        (exmp2U 0)ᴴ *ᵥ (z 0) ∧
    ((exmp2U 1)ᴴ *ᵥ
      (rxSignal (exmp2H 1) (unicastTxSignal exmp2W sym (activeStreams exmp2Target exmp2Slot1))
          (z 1) -
        ∑ st ∈ cachedInterfStreams exmp2Target exmp2Slot1 1, sym st • (exmp2H 1 *ᵥ exmp2W st))) =
      ![sym (1, {0}, 0), sym (1, {0}, 1), sym (1, {2}, 0), sym (1, {2}, 1)] +
        (exmp2U 1)ᴴ *ᵥ (z 1) ∧
    ((exmp2U 2)ᴴ *ᵥ
      (rxSignal (exmp2H 2) (unicastTxSignal exmp2W sym (activeStreams exmp2Target exmp2Slot1))
          (z 2) -
        ∑ st ∈ cachedInterfStreams exmp2Target exmp2Slot1 2, sym st • (exmp2H 2 *ᵥ exmp2W st))) =
      ![sym (2, {0}, 0), sym (2, {0}, 1), sym (2, {1}, 0), sym (2, {1}, 1)] +
        (exmp2U 2)ᴴ *ᵥ (z 2) := by
  obtain ⟨_, ⟨u00, u01, u02, u03⟩, ⟨u10, u11, u12, u13⟩, ⟨u20, u21, u22, u23⟩⟩ :=
    exmp2_H_nullVec_eval
  have h0 : (0 : Fin 10) ∈ exmp2Target := by decide
  have h1 : (1 : Fin 10) ∈ exmp2Target := by decide
  have h2 : (2 : Fin 10) ∈ exmp2Target := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [unicast_cache_cancel_zero_interference exmp2H exmp2U exmp2Target exmp2Slot1
      exmp2W exmp2_slot1_zf sym z h0]; congr 1
    simp [exmp2Slot1, exmp2W, u00, u01, u02, u03]
  · rw [unicast_cache_cancel_zero_interference exmp2H exmp2U exmp2Target exmp2Slot1
      exmp2W exmp2_slot1_zf sym z h1]; congr 1
    simp [exmp2Slot1, exmp2W, u10, u11, u12, u13]
  · rw [unicast_cache_cancel_zero_interference exmp2H exmp2U exmp2Target exmp2Slot1
      exmp2W exmp2_slot1_zf sym z h2]; congr 1
    simp [exmp2Slot1, exmp2W, u20, u21, u22, u23]

end Examples

end Papers.arxiv_2407_15743
