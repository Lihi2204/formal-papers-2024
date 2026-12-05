/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Sun, Iñaki Esnaola, H. Vincent Poor,
   "Stealth Attacks Against Moving Target Defense for Smart Grid", arXiv:2411.16024 (v1),
   https://arxiv.org/abs/2411.16024. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16024.SystemModel

import Mathlib.Tactic.Ring

/-!
# Single-Branch Moving Target Defense Stealth Attacks

Formalization of Section III and Appendices C–D of Ke Sun, Iñaki Esnaola, and H. Vincent Poor,
*"Stealth Attacks Against Moving Target Defense for Smart Grid"* (`arXiv:2411.16024v1`):

- **Branchwise invariance**: `branchUnitJacobian_submatrix_mulVec_eq_zero_of_cons_eq` and
  `mtdJacobian_singleton_mulVec_eq` prove that whenever the zero-padded state attack vector
  `padBus c` (`Fin.cons 0 c`) takes equal values at both endpoints of branch `k`,
  `H' *ᵥ c = H *ᵥ c` holds for every admittance perturbation `Δb k : ℝ`.
- **Theorem 2 (`Theorem:2`)**: `singleBranchMTD_stealthAttack_of_ne_ref` and
  `singleBranchMTD_stealthAttack_of_eq_ref` (together with `singleBranchMTD_stealthAttack`
  discharging WLS nonsingularity on connected grids) establish that `a = H *ᵥ c` (`c ≠ 0`) is an
  MTD-resilient stealth attack without knowledge of `Δb k`, both when `e_k` does not touch the
  reference bus (Eq. (18)) and when `e_k` is incident to the reference bus (Eq. (20)).
- **Lemma 3 (`lemma2`)**: `singleBranchMTD_flow_injection_eq_zero` proves that any attack
  constructed via Theorem 2 injects zero falsification into both directional active power flow
  measurements `(n + 1 + k)` and `(n + 1 + l + k)` on the protected branch `e_k` (Eq. (21)).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2411_16024

section BranchInvariance

variable {n l : ℕ}

/-- Zero-padding of reduced bus state vector `c : Fin n → ℝ` with `0` at reference bus `0`. -/
abbrev padBus (c : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (0 : ℝ) c

@[simp]
lemma padBus_zero (c : Fin n → ℝ) : padBus c 0 = 0 := rfl

@[simp]
lemma padBus_succ (c : Fin n → ℝ) (j : Fin n) : padBus c j.succ = c j := rfl

@[simp]
lemma padBus_apply_ne_zero (c : Fin n → ℝ) {u : Fin (n + 1)} (hu : u ≠ 0) :
    padBus c u = c (u.pred hu) := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hu
  simp

/-- Equivalence between endpoint equality of `padBus c` across branch `k` and the explicit
reference-bus case conditions of Eqs. (18) and (20) / Eqs. (23) and (26). -/
lemma padBus_branch_eq_iff (fromBus toBus : Fin l → Fin (n + 1)) (k : Fin l)
    (c : Fin n → ℝ) :
    padBus c (fromBus k) = padBus c (toBus k) ↔
      (∀ (hfrom : fromBus k ≠ 0) (hto : toBus k ≠ 0),
        c ((fromBus k).pred hfrom) = c ((toBus k).pred hto)) ∧
      (fromBus k = 0 → ∀ hto : toBus k ≠ 0, c ((toBus k).pred hto) = 0) ∧
      (toBus k = 0 → ∀ hfrom : fromBus k ≠ 0, c ((fromBus k).pred hfrom) = 0) := by
  constructor
  · intro h
    refine ⟨fun hfrom hto ↦ ?_, fun hfrom hto ↦ ?_, fun hto hfrom ↦ ?_⟩
    · simpa [hfrom, hto] using h
    · simpa [hfrom, hto] using h.symm
    · simpa [hfrom, hto] using h
  · rintro ⟨h1, h2, h3⟩
    by_cases hfrom : fromBus k = 0 <;> by_cases hto : toBus k = 0
    · simp [hfrom, hto]
    · simp [hfrom, hto, h2 hfrom hto]
    · simp [hfrom, hto, h3 hto hfrom]
    · simp [hfrom, hto, h1 hfrom hto]

/-- Closed-form action of `branchUnitJacobian fromBus toBus k` on any nodal angle vector `θ`. -/
theorem branchUnitJacobian_mulVec_inl (fromBus toBus : Fin l → Fin (n + 1))
    (k : Fin l) (θ : Fin (n + 1) → ℝ) (u : Fin (n + 1)) :
    (branchUnitJacobian fromBus toBus k *ᵥ θ) (Sum.inl u) =
      ((if fromBus k = u then (1 : ℝ) else 0) - (if toBus k = u then 1 else 0)) *
        (θ (fromBus k) - θ (toBus k)) := by
  by_cases hu : fromBus k = u <;> by_cases hv : toBus k = u <;>
    simp [mulVec, dotProduct, branchUnitJacobian_apply_inj, hu, hv, sub_mul,
      Finset.sum_sub_distrib]

theorem branchUnitJacobian_mulVec_flowPos (fromBus toBus : Fin l → Fin (n + 1))
    (k : Fin l) (θ : Fin (n + 1) → ℝ) (i : Fin l) :
    (branchUnitJacobian fromBus toBus k *ᵥ θ) (Sum.inr (Sum.inl i)) =
      (if k = i then (1 : ℝ) else 0) * (θ (fromBus k) - θ (toBus k)) := by
  by_cases hik : k = i <;>
    simp [mulVec, dotProduct, branchUnitJacobian_apply_flowPos, hik, sub_mul,
      Finset.sum_sub_distrib]

theorem branchUnitJacobian_mulVec_flowNeg (fromBus toBus : Fin l → Fin (n + 1))
    (k : Fin l) (θ : Fin (n + 1) → ℝ) (i : Fin l) :
    (branchUnitJacobian fromBus toBus k *ᵥ θ) (Sum.inr (Sum.inr i)) =
      -(if k = i then (1 : ℝ) else 0) * (θ (fromBus k) - θ (toBus k)) := by
  by_cases hik : k = i <;>
    simp [mulVec, dotProduct, branchUnitJacobian_apply_flowNeg, hik, sub_mul,
      Finset.sum_sub_distrib]

/-- Action of `systemJacobian` on `c` at the positive active power flow row of branch `k`. -/
theorem systemJacobian_mulVec_flowPos (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (c : Fin n → ℝ) (k : Fin l) :
    (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inl k)) =
      b k * (padBus c (fromBus k) - padBus c (toBus k)) := by
  have hrow : ∀ x : Fin (n + 1),
      (admittanceMatrix b * branchIncidenceMatrix fromBus toBus) k x =
        b k * ((if fromBus k = x then (1 : ℝ) else 0) - (if toBus k = x then 1 else 0)) :=
    fun x ↦ by simp [Matrix.mul_apply]
  rw [systemJacobian_mulVec_eq_cons]
  simp only [mulVec, dotProduct, unreducedJacobian_apply_inr_inl, hrow, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, padBus, mul_sub]

/-- Action of `systemJacobian` on `c` at the negative active power flow row of branch `k`. -/
theorem systemJacobian_mulVec_flowNeg (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (c : Fin n → ℝ) (k : Fin l) :
    (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inr k)) =
      -(b k * (padBus c (fromBus k) - padBus c (toBus k))) := by
  have hneg : (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inr k)) =
      -(systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inl k)) := by
    simp [mulVec, dotProduct]
  rw [hneg, systemJacobian_mulVec_flowPos]

/-- Key annihilation identity in Appendices C and E: if `padBus c` takes equal values at the
two endpoints of branch `k`, then `[H_k]_{\cdot, \{2, \dots, n+1\}} *ᵥ c = 0`. -/
theorem branchUnitJacobian_submatrix_mulVec_eq_zero_of_cons_eq
    (fromBus toBus : Fin l → Fin (n + 1)) (k : Fin l) {c : Fin n → ℝ}
    (hc : padBus c (fromBus k) = padBus c (toBus k)) :
    (branchUnitJacobian fromBus toBus k).submatrix id Fin.succ *ᵥ c = 0 := by
  ext r
  have hmul : ((branchUnitJacobian fromBus toBus k).submatrix id Fin.succ *ᵥ c) r =
      (branchUnitJacobian fromBus toBus k *ᵥ padBus c) r := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, padBus]
  rw [hmul, Pi.zero_apply]
  rcases r with u | i | i
  · rw [branchUnitJacobian_mulVec_inl, hc, sub_self, mul_zero]
  · rw [branchUnitJacobian_mulVec_flowPos, hc, sub_self, mul_zero]
  · rw [branchUnitJacobian_mulVec_flowNeg, hc, sub_self, mul_zero]

/-- Under Single-Branch MTD on branch `k`, `H' *ᵥ c = H *ᵥ c` for any admittance change `Δb`
whenever `padBus c` agrees on the endpoints of branch `k` (Eqs. (29) and (30)). -/
theorem mtdJacobian_singleton_mulVec_eq (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ)
    (k : Fin l) (Δb : Fin l → ℝ) {c : Fin n → ℝ}
    (hc : padBus c (fromBus k) = padBus c (toBus k)) :
    mtdJacobian fromBus toBus b {k} Δb *ᵥ c = systemJacobian fromBus toBus b *ᵥ c := by
  rw [mtdJacobian_singleton_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec,
    branchUnitJacobian_submatrix_mulVec_eq_zero_of_cons_eq fromBus toBus k hc, smul_zero,
    add_zero]

end BranchInvariance

/-! ### Theorem 2: Stealth Attacks Under Single-Branch MTD -/

section Theorem2

variable {n l : ℕ}

/-- Explicit Single-Branch MTD stealth attack condition on state perturbation `c ∈ ℝ^n` for
protected branch `e_k` (Eqs. (18) and (20)). -/
def SingleBranchStealthCond (fromBus toBus : Fin l → Fin (n + 1)) (k : Fin l)
    (c : Fin n → ℝ) : Prop :=
  padBus c (fromBus k) = padBus c (toBus k)

theorem singleBranchStealthCond_iff (fromBus toBus : Fin l → Fin (n + 1)) (k : Fin l)
    (c : Fin n → ℝ) :
    SingleBranchStealthCond fromBus toBus k c ↔
      (∀ (hfrom : fromBus k ≠ 0) (hto : toBus k ≠ 0),
        c ((fromBus k).pred hfrom) = c ((toBus k).pred hto)) ∧
      (fromBus k = 0 → ∀ hto : toBus k ≠ 0, c ((toBus k).pred hto) = 0) ∧
      (toBus k = 0 → ∀ hfrom : fromBus k ≠ 0, c ((fromBus k).pred hfrom) = 0) :=
  padBus_branch_eq_iff fromBus toBus k c

/-- **Theorem 2 (`Theorem:2`, Case 1 — non-reference branch)**: When `E_MTD = {e_k}` does not
connect the reference bus (`fromBus k ≠ 0` and `toBus k ≠ 0`), any `c ∈ ℝ^n \ {0}` satisfying
`c_{f(e_k)-1} = c_{t(e_k)-1}` (Eq. (18)) yields an MTD-resilient stealth attack `a = H *ᵥ c`
independent of `Δb k`. -/
theorem singleBranchMTD_stealthAttack_of_ne_ref
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ)
    (W : Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1) ⊕ Fin l ⊕ Fin l) ℝ)
    (k : Fin l) (hfrom : fromBus k ≠ 0) (hto : toBus k ≠ 0)
    (hdet : IsUnit ((mtdJacobian fromBus toBus b {k} Δb)ᵀ * W *
      mtdJacobian fromBus toBus b {k} Δb).det)
    {c : Fin n → ℝ} (hc0 : c ≠ 0)
    (hc : c ((fromBus k).pred hfrom) = c ((toBus k).pred hto))
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b {k} Δb) W y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hcons : padBus c (fromBus k) = padBus c (toBus k) := by
    simp [hfrom, hto, hc]
  rw [← mtdJacobian_singleton_mulVec_eq fromBus toBus b k Δb hcons]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

/-- **Theorem 2 (`Theorem:2`, Case 2 — reference-incident branch)**: When `E_MTD = {e_k}` connects
the reference bus (`fromBus k = 0` or `toBus k = 0`), any `c ∈ ℝ^n \ {0}` vanishing on the
non-reference endpoint of `e_k` (Eq. (20)) yields an MTD-resilient stealth attack `a = H *ᵥ c`
independent of `Δb k`. -/
theorem singleBranchMTD_stealthAttack_of_eq_ref
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ)
    (W : Matrix (Fin (n + 1) ⊕ Fin l ⊕ Fin l) (Fin (n + 1) ⊕ Fin l ⊕ Fin l) ℝ)
    (k : Fin l)
    (hdet : IsUnit ((mtdJacobian fromBus toBus b {k} Δb)ᵀ * W *
      mtdJacobian fromBus toBus b {k} Δb).det)
    {c : Fin n → ℝ} (hc0 : c ≠ 0)
    (hcTo : fromBus k = 0 → ∀ hto : toBus k ≠ 0, c ((toBus k).pred hto) = 0)
    (hcFrom : toBus k = 0 → ∀ hfrom : fromBus k ≠ 0, c ((fromBus k).pred hfrom) = 0)
    (href : fromBus k = 0 ∨ toBus k = 0)
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b {k} Δb) W y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hcons : padBus c (fromBus k) = padBus c (toBus k) := by
    rcases href with h0 | h0
    · by_cases hto : toBus k = 0
      · simp [h0, hto]
      · simp [h0, hto, hcTo h0 hto]
    · by_cases hfrom : fromBus k = 0
      · simp [hfrom, h0]
      · simp [hfrom, h0, hcFrom h0 hfrom]
  rw [← mtdJacobian_singleton_mulVec_eq fromBus toBus b k Δb hcons]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

/-- Unified Single-Branch MTD Theorem 2 (`Theorem:2`) with nonsingularity discharged from grid
connectivity, nonzero post-MTD admittances, and positive diagonal WLS weights. -/
theorem singleBranchMTD_stealthAttack
    (fromBus toBus : Fin l → Fin (n + 1)) (b Δb : Fin l → ℝ) (k : Fin l)
    (hconn : (gridMultigraph fromBus toBus).Connected)
    (hb' : ∀ i : Fin l, mtdAdmittance b {k} Δb i ≠ 0)
    (w : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) (hw : ∀ i, 0 < w i)
    {c : Fin n → ℝ} (hc0 : c ≠ 0) (hc : SingleBranchStealthCond fromBus toBus k c)
    (y : Fin (n + 1) ⊕ Fin l ⊕ Fin l → ℝ) :
    IsMtdStealthAttack (mtdJacobian fromBus toBus b {k} Δb) (Matrix.diagonal w) y
      (systemJacobian fromBus toBus b *ᵥ c) := by
  have hdet := isUnit_det_normal_mtdJacobian fromBus toBus b {k} Δb hconn hb' w hw
  rw [← mtdJacobian_singleton_mulVec_eq fromBus toBus b k Δb hc]
  exact (stealthAttack_of_mem_range hdet hc0 y).2

end Theorem2

/-! ### Lemma 3: Zero Flow Attack Injection on the Protected Branch -/

section Lemma3

variable {n l : ℕ}

/-- **Lemma 3 (`lemma2`, block-indexed form)**: Any attack vector `a = H *ᵥ c` constructed via
Theorem 2 injects zero power flow perturbation (`0`) into both directional flow measurements on
the MTD-protected branch `e_k` (Eq. (21)). -/
theorem singleBranchMTD_flow_injection_eq_zero_blocks
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) (k : Fin l)
    {c : Fin n → ℝ} (hc : SingleBranchStealthCond fromBus toBus k c) :
    (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inl k)) = 0 ∧
      (systemJacobian fromBus toBus b *ᵥ c) (Sum.inr (Sum.inr k)) = 0 := by
  rw [systemJacobian_mulVec_flowPos, systemJacobian_mulVec_flowNeg, hc, sub_self, mul_zero,
    neg_zero]
  exact ⟨rfl, rfl⟩

/-- **Lemma 3 (`lemma2`, flat 1D measurement indexing — Eq. (21))**: With measurements ordered as
in Eq. (8) via `measurementIndexEquiv n l`, `a_{n+1+k} = 0` and `a_{n+1+l+k} = 0`. -/
theorem singleBranchMTD_flow_injection_eq_zero
    (fromBus toBus : Fin l → Fin (n + 1)) (b : Fin l → ℝ) (k : Fin l)
    {c : Fin n → ℝ} (hc : SingleBranchStealthCond fromBus toBus k c) :
    let aFlat : Fin (n + 1 + l + l) → ℝ :=
      (systemJacobian fromBus toBus b *ᵥ c) ∘ (measurementIndexEquiv n l).symm
    aFlat ⟨n + 1 + k.1, by omega⟩ = 0 ∧ aFlat ⟨n + 1 + l + k.1, by omega⟩ = 0 := by
  intro aFlat
  have hblocks := singleBranchMTD_flow_injection_eq_zero_blocks fromBus toBus b k hc
  have h1 : (⟨n + 1 + k.1, by omega⟩ : Fin (n + 1 + l + l)) =
      measurementIndexEquiv n l (Sum.inr (Sum.inl k)) := by
    ext
    simp
  have h2 : (⟨n + 1 + l + k.1, by omega⟩ : Fin (n + 1 + l + l)) =
      measurementIndexEquiv n l (Sum.inr (Sum.inr k)) := by
    ext
    simp
  refine ⟨?_, ?_⟩
  · simpa [aFlat, h1] using hblocks.1
  · simpa [aFlat, h2] using hblocks.2

end Lemma3

end Papers.arxiv_2411_16024
