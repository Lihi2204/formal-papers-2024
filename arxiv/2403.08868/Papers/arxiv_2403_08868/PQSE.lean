module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom O'Leary, Lewis W. Anderson, Dieter
   Jaksch, Martin Kiffner, "Partitioned Quantum Subspace Expansion", arXiv:2403.08868,
   https://arxiv.org/abs/2403.08868, DOI: https://doi.org/10.22331/q-2025-05-05-1726. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2403_08868.QSE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partitioned Quantum Subspace Expansion (PQSE): Subspace Inclusion, Algorithm, and Symmetries

Formalization of Section 2.2, Section 2.2.1, and the
symmetry-sector conservation property of Section 4 (`\label{sec:disc}`, lines 613–617) of
O'Leary, Anderson, Jaksch, and Kiffner, *Partitioned Quantum Subspace Expansion*
(`arXiv:2403.08868`).

## Main definitions

* `Papers.arxiv_2403_08868.partitionOrder`: order `O(ℛ) = 1 - P + ∑_{k=1}^P r_k` of a partition
  sequence `ℛ = [r₁, …, r_P]` (Sec. 2.2, Eq. (11)).
* `Papers.arxiv_2403_08868.IsPQSEChain`: iterative PQSE state sequence
  `|ψ_k⟩ ∈ 𝒦_{r_k}(A, |ψ_{k-1}⟩)` starting from `|ψ_0⟩ = |φ_0⟩`.
* `Papers.arxiv_2403_08868.argminRange`: deterministic minimizer on a closed integer range
  `[lo, hi]`.
* `Papers.arxiv_2403_08868.LiteralPQSEStepState` and `literalPQSEStep`: one iteration of the
  literal Step 3 loop from Sec. 2.2.1 (`1 ≤ q ≤ r_max`).
* `Papers.arxiv_2403_08868.PQSEOutput`, `pqseLoop`, and `pqseRun`: repaired terminating PQSE
  algorithm searching `2 ≤ q ≤ r_max` (consistent with Appendix C.2, Eq. (39)).

## Main results

* `partitionOrder_eq_int_formula`: `O(ℛ)` equals `1 - P + ∑_{k=1}^P r_k` in `ℤ` whenever all
  `r_k ≥ 1`.
* `pqse_krylovSubspace_le_partitionOrder`: subspace inclusion
  `𝒦_{r_k}(A, |ψ_{k-1}⟩) ⊆ 𝒦_{O(ℛ)}(A, |φ_0⟩)` for every `k` (Sec. 2.2, Eq. (10)).
* `pqse_energy_ge_full_qse`, `pqse_step_energy_le`, and `pqse_chain_energy_le_init`: in exact
  arithmetic, full order-`R` QSE achieves energy at least as low as PQSE, and exact PQSE energies
  are monotonically non-increasing.
* `pqseChain_orthogonal_of_distinct_symmetry_sector`: if `Q` commutes with `A` and `|φ_0⟩` lies in
  a symmetry sector distinct from a ground state `|ψ_gs⟩`, every PQSE state is orthogonal to
  `|ψ_gs⟩` (Sec. 4).
* `literalPQSEStep_never_breaks_of_one_preserves`, `literalPQSEStep_stalls_when_one_optimal`, and
  `literalPQSE_nontermination_witness`: Formalization Note 2 showing that including `q = 1` in the
  literal Step 3 loop makes the strict `<` break unreachable and stalls whenever `r_P = 1` is
  chosen.
* `pqseRun_partitionOrder_le`, `pqseRun_partitions_length_le`, `pqseRun_score_le`,
  `pqseRun_energy_eq`, and `pqseRun_state_mem_krylovSubspace`: full correctness and termination
  invariants of the repaired PQSE algorithm.
-/

public section

namespace Papers.arxiv_2403_08868

open scoped InnerProductSpace
open PaperLib

section PartitionOrder

/-- Order `O(ℛ) = 1 + ∑_{k=1}^P (r_k - 1)` of a partition sequence `ℛ = [r₁, …, r_P]`
(Sec. 2.2, Eq. (11), `main.tex:265`). Written in natural-number arithmetic to avoid truncated
subtraction; equals `1 - P + ∑ r_k` in `ℤ` whenever every `r_k ≥ 1`. -/
def partitionOrder (r : List ℕ) : ℕ :=
  1 + (r.map (· - 1)).sum

/-- The empty partition sequence has order `1`. -/
@[simp]
theorem partitionOrder_nil : partitionOrder [] = 1 := by
  rfl

/-- Appending a single entry to the front shifts `partitionOrder` by `a - 1`. -/
@[simp]
theorem partitionOrder_cons (a : ℕ) (r : List ℕ) :
    partitionOrder (a :: r) = partitionOrder r + (a - 1) := by
  simp [partitionOrder]
  omega

/-- A single-step partition `[r₁]` has order `r₁` when `1 ≤ r₁`. -/
theorem partitionOrder_singleton {r₁ : ℕ} (h : 1 ≤ r₁) :
    partitionOrder [r₁] = r₁ := by
  simp [partitionOrder]
  omega

/-- A two-step partition `[r₁, r₂]` has order `r₁ + r₂ - 1` when `1 ≤ r₁` and `1 ≤ r₂`
(Fig. 1 caption, `main.tex:91`). -/
theorem partitionOrder_pair {r₁ r₂ : ℕ} (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) :
    partitionOrder [r₁, r₂] = r₁ + r₂ - 1 := by
  simp [partitionOrder]
  omega

/-- Concatenation formula: `O(r₁ ++ r₂) = O(r₁) + O(r₂) - 1`. -/
theorem partitionOrder_append (r₁ r₂ : List ℕ) :
    partitionOrder (r₁ ++ r₂) = partitionOrder r₁ + partitionOrder r₂ - 1 := by
  simp [partitionOrder, List.map_append, List.sum_append]
  omega

/-- Appending a single partition `q` adds `q - 1` to the partition order. -/
theorem partitionOrder_concat (r : List ℕ) (q : ℕ) :
    partitionOrder (r ++ [q]) = partitionOrder r + (q - 1) := by
  rw [partitionOrder_append]
  simp [partitionOrder]
  omega

/-- Every partition sequence has order at least `1`. -/
theorem partitionOrder_pos (r : List ℕ) : 1 ≤ partitionOrder r := by
  simp [partitionOrder]

/-- Exact integer identity matching Eq. (11) (`main.tex:265`):
`O(ℛ) = 1 - P + ∑_{k=1}^P r_k` whenever all `r_k ≥ 1`. -/
theorem partitionOrder_eq_int_formula {r : List ℕ} (hr : ∀ x ∈ r, 1 ≤ x) :
    (partitionOrder r : ℤ) = 1 - (r.length : ℤ) + (r.map Int.ofNat).sum := by
  induction r with
  | nil => simp [partitionOrder]
  | cons a t ih =>
    have ha : 1 ≤ a := hr a List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hr x (List.mem_cons_of_mem a hx)
    have ih' := ih ht
    rw [partitionOrder_cons]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast]
    omega

/-- Taking a prefix cannot increase `partitionOrder`. -/
theorem partitionOrder_take_le (r : List ℕ) (k : ℕ) :
    partitionOrder (r.take k) ≤ partitionOrder r := by
  have hsplit : r = r.take k ++ r.drop k := (List.take_append_drop k r).symm
  conv_rhs => rw [hsplit, partitionOrder_append]
  have hpos := partitionOrder_pos (r.drop k)
  omega

/-- Prefix monotonicity of `partitionOrder`. -/
theorem partitionOrder_le_of_prefix {r₁ r₂ : List ℕ} (h : r₁ <+: r₂) :
    partitionOrder r₁ ≤ partitionOrder r₂ := by
  obtain ⟨t, rfl⟩ := h
  rw [partitionOrder_append]
  have hpos := partitionOrder_pos t
  omega

/-- If every partition has size `r_k ≥ 2`, then `P + 1 ≤ O(ℛ)` (so `P ≤ R - 1` whenever
`O(ℛ) ≤ R`). -/
theorem length_add_one_le_partitionOrder {r : List ℕ} (hr : ∀ x ∈ r, 2 ≤ x) :
    r.length + 1 ≤ partitionOrder r := by
  induction r with
  | nil => simp [partitionOrder]
  | cons a t ih =>
    have ha : 2 ≤ a := hr a List.mem_cons_self
    have ht : ∀ x ∈ t, 2 ≤ x := fun x hx ↦ hr x (List.mem_cons_of_mem a hx)
    have ih' := ih ht
    rw [partitionOrder_cons, List.length_cons]
    omega

end PartitionOrder

section SubspaceInclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Composition of Krylov subspaces: if `|ψ⟩ ∈ 𝒦_m(A, |φ₀⟩)` with `1 ≤ m` and `1 ≤ q`, then
`𝒦_q(A, |ψ⟩) ⊆ 𝒦_{m + q - 1}(A, |φ₀⟩)`. -/
theorem krylovSubspace_le_of_mem_krylovSubspace (A : E →ₗ[ℂ] E) {φ₀ ψ : E} {m q : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (hψ : ψ ∈ krylovSubspace A φ₀ m) :
    krylovSubspace A ψ q ≤ krylovSubspace A φ₀ (m + q - 1) := by
  obtain ⟨p, hp_deg, hp_eq⟩ := (mem_krylovSubspace_iff_exists_poly A φ₀ m ψ).mp hψ
  intro χ hχ
  obtain ⟨r, hr_deg, hr_eq⟩ := (mem_krylovSubspace_iff_exists_poly A ψ q χ).mp hχ
  rw [mem_krylovSubspace_iff_exists_poly]
  refine ⟨r * p, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · simp [hr0]
    · by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_mul]
        have hr_nat : r.degree = (r.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hr0
        have hp_nat : p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hp0
        rw [hr_nat] at hr_deg
        rw [hp_nat] at hp_deg
        rw [hr_nat, hp_nat]
        have hr_lt : r.natDegree < q := WithBot.coe_lt_coe.mp hr_deg
        have hp_lt : p.natDegree < m := WithBot.coe_lt_coe.mp hp_deg
        norm_cast
        omega
  · rw [map_mul, mul_apply_eq_comp, hp_eq, hr_eq]

/-- An iterative PQSE state chain starting from `|ψ_0⟩ = |φ_0⟩` where each subsequent state lies
in the Krylov subspace `𝒦_{r_k}(A, |ψ_{k-1}⟩)` (Sec. 2.2, lines 248–255). -/
def IsPQSEChain (A : E →ₗ[ℂ] E) (φ₀ : E) (r : List ℕ) (ψ : Fin (r.length + 1) → E) : Prop :=
  ψ 0 = φ₀ ∧ ∀ k : Fin r.length, ψ k.succ ∈ krylovSubspace A (ψ k.castSucc) (r.get k)

/-- Characterization of `IsPQSEChain`. -/
theorem isPQSEChain_iff (A : E →ₗ[ℂ] E) (φ₀ : E) (r : List ℕ) (ψ : Fin (r.length + 1) → E) :
    IsPQSEChain A φ₀ r ψ ↔
      ψ 0 = φ₀ ∧ ∀ k : Fin r.length, ψ k.succ ∈ krylovSubspace A (ψ k.castSucc) (r.get k) := by
  rfl

/-- Inductive containment of every intermediate PQSE state:
`|ψ_k⟩ ∈ 𝒦_{O(r_1, …, r_k)}(A, |φ_0⟩)` for all `0 ≤ k ≤ P`. -/
theorem pqseChain_mem_krylovSubspace (A : E →ₗ[ℂ] E) {φ₀ : E} {r : List ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x) {ψ : Fin (r.length + 1) → E} (hchain : IsPQSEChain A φ₀ r ψ)
    (k : Fin (r.length + 1)) :
    ψ k ∈ krylovSubspace A φ₀ (partitionOrder (r.take k.1)) := by
  obtain ⟨h0, hstep⟩ := hchain
  obtain ⟨idx, hidx⟩ := k
  induction idx with
  | zero =>
    simpa [h0] using mem_krylovSubspace_self A φ₀ (show 1 ≤ 1 by omega)
  | succ j ih =>
    have hj_lt : j < r.length := by omega
    have hprev := ih (by omega)
    let jf : Fin r.length := ⟨j, hj_lt⟩
    have hnext : ψ ⟨j + 1, hidx⟩ ∈ krylovSubspace A (ψ ⟨j, by omega⟩) (r.get jf) := hstep jf
    have hrj : 1 ≤ r.get jf := hr (r.get jf) (List.get_mem r jf)
    have htake : r.take (j + 1) = r.take j ++ [r.get jf] :=
      List.take_succ_eq_append_getElem hj_lt
    have hsub := krylovSubspace_le_of_mem_krylovSubspace A
      (partitionOrder_pos (r.take j)) hrj hprev
    have hord : partitionOrder (r.take (j + 1)) = partitionOrder (r.take j) + r.get jf - 1 := by
      rw [htake, partitionOrder_concat]
      omega
    rw [hord]
    exact hsub hnext

/-- **Master PQSE Subspace Inclusion Theorem (Sec. 2.2, Eq. (10), `main.tex:259`)**:
For every partition step `k ∈ {1, …, P}`,
`𝒦_{r_k}(A, |ψ_{k-1}⟩) ⊆ 𝒦_{O(ℛ)}(A, |φ_0⟩)`. -/
theorem pqse_krylovSubspace_le_partitionOrder (A : E →ₗ[ℂ] E) {φ₀ : E} {r : List ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x) {ψ : Fin (r.length + 1) → E} (hchain : IsPQSEChain A φ₀ r ψ)
    (k : Fin r.length) :
    krylovSubspace A (ψ k.castSucc) (r.get k) ≤ krylovSubspace A φ₀ (partitionOrder r) := by
  have hprev := pqseChain_mem_krylovSubspace A hr hchain k.castSucc
  have hrk : 1 ≤ r.get k := hr (r.get k) (List.get_mem r k)
  have hstep := krylovSubspace_le_of_mem_krylovSubspace A
    (partitionOrder_pos (r.take k.1)) hrk hprev
  have htake : r.take (k.1 + 1) = r.take k.1 ++ [r.get k] :=
    List.take_succ_eq_append_getElem k.2
  have hord : partitionOrder (r.take k.1) + r.get k - 1 = partitionOrder (r.take (k.1 + 1)) := by
    rw [htake, partitionOrder_concat]
    omega
  rw [hord] at hstep
  exact hstep.trans (krylovSubspace_mono A φ₀ (partitionOrder_take_le r (k.1 + 1)))

/-- Under the PQSE order constraint `O(ℛ) ≤ R`, every intermediate Krylov subspace and the final
state `|ψ_P⟩` lie inside `𝒦_R(A, |φ_0⟩)`. -/
theorem pqse_krylovSubspace_le_of_order_le (A : E →ₗ[ℂ] E) {φ₀ : E} {r : List ℕ} {R : ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x) (hord : partitionOrder r ≤ R)
    {ψ : Fin (r.length + 1) → E} (hchain : IsPQSEChain A φ₀ r ψ) :
    (∀ k : Fin r.length, krylovSubspace A (ψ k.castSucc) (r.get k) ≤ krylovSubspace A φ₀ R) ∧
      ψ (Fin.last r.length) ∈ krylovSubspace A φ₀ R := by
  constructor
  · intro k
    exact (pqse_krylovSubspace_le_partitionOrder A hr hchain k).trans
      (krylovSubspace_mono A φ₀ hord)
  · have hmem := pqseChain_mem_krylovSubspace A hr hchain (Fin.last r.length)
    simp only [Fin.val_last, List.take_length] at hmem
    exact krylovSubspace_mono A φ₀ hord hmem

/-- Exact noiseless energy comparison (Sec. 2.2, `main.tex:273–275`):
without noise, the ground-state energy in the full Krylov subspace `𝒦_R(H, |φ_0⟩)` is always
less than or equal to the final PQSE energy `E(|ψ_P⟩)`. -/
theorem pqse_energy_ge_full_qse (H : E →ₗ[ℂ] E) {φ₀ ψR : E} {r : List ℕ} {R : ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x) (hord : partitionOrder r ≤ R)
    {ψ : Fin (r.length + 1) → E} (hchain : IsPQSEChain H φ₀ r ψ)
    (hlast_ne : ψ (Fin.last r.length) ≠ 0)
    (hminR : ∀ φ ∈ krylovSubspace H φ₀ R, φ ≠ 0 → ritzQuotient H ψR ≤ ritzQuotient H φ) :
    ritzQuotient H ψR ≤ ritzQuotient H (ψ (Fin.last r.length)) :=
  hminR (ψ (Fin.last r.length))
    (pqse_krylovSubspace_le_of_order_le H hr hord hchain).2 hlast_ne

/-- Stepwise energy monotonicity of exact PQSE: if each `|ψ_k⟩` minimizes the Ritz quotient on
`𝒦_{r_k}(H, |ψ_{k-1}⟩)` with `r_k ≥ 1` and `|ψ_{k-1}⟩ ≠ 0`, then
`E(|ψ_k⟩) ≤ E(|ψ_{k-1}⟩)`. -/
theorem pqse_step_energy_le (H : E →ₗ[ℂ] E) {ψ_prev ψ_next : E} {q : ℕ}
    (hq : 1 ≤ q) (hprev_ne : ψ_prev ≠ 0)
    (hmin : ∀ φ ∈ krylovSubspace H ψ_prev q, φ ≠ 0 → ritzQuotient H ψ_next ≤ ritzQuotient H φ) :
    ritzQuotient H ψ_next ≤ ritzQuotient H ψ_prev :=
  hmin ψ_prev (mem_krylovSubspace_self H ψ_prev hq) hprev_ne

/-- Global energy monotonicity across an exact PQSE chain: `E(|ψ_P⟩) ≤ E(|φ_0⟩)`. -/
theorem pqse_chain_energy_le_init (H : E →ₗ[ℂ] E) {φ₀ : E} {r : List ℕ}
    (hr : ∀ x ∈ r, 1 ≤ x) {ψ : Fin (r.length + 1) → E}
    (h0 : ψ 0 = φ₀) (hne : ∀ k : Fin (r.length + 1), ψ k ≠ 0)
    (hmin : ∀ k : Fin r.length, ∀ φ ∈ krylovSubspace H (ψ k.castSucc) (r.get k), φ ≠ 0 →
      ritzQuotient H (ψ k.succ) ≤ ritzQuotient H φ) :
    ritzQuotient H (ψ (Fin.last r.length)) ≤ ritzQuotient H φ₀ := by
  have hle : ∀ i : Fin (r.length + 1), ritzQuotient H (ψ i) ≤ ritzQuotient H φ₀ := by
    rintro ⟨idx, hidx⟩
    induction idx with
    | zero =>
      simp [h0]
    | succ j ih =>
      have hj_lt : j < r.length := by omega
      let jf : Fin r.length := ⟨j, hj_lt⟩
      have hstep := pqse_step_energy_le H (hr (r.get jf) (List.get_mem r jf))
        (hne ⟨j, by omega⟩) (hmin jf)
      exact hstep.trans (ih (by omega))
  exact hle (Fin.last r.length)

end SubspaceInclusion

section SymmetryConservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Symmetry invariance of Krylov subspaces (Sec. 4, `main.tex:613–617`):
if `Q` commutes with `A` and `|φ_0⟩` is an eigenvector of `Q` with eigenvalue `q`, then the
entire Krylov subspace `𝒦_R(A, |φ_0⟩)` lies inside `Module.End.eigenspace Q q`. -/
theorem krylovSubspace_le_eigenspace_of_commute {Q A : E →ₗ[ℂ] E} (hcomm : Commute Q A)
    {φ₀ : E} {q : ℂ} (hφ₀ : Q φ₀ = q • φ₀) (R : ℕ) :
    krylovSubspace A φ₀ R ≤ Module.End.eigenspace Q q := by
  intro ψ hψ
  obtain ⟨c, rfl⟩ := (mem_krylovSubspace_iff_exists_trialState A φ₀ R ψ).mp hψ
  rw [trialState_eq_sum]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) ?_
  rw [krylovBasis_apply, Module.End.mem_eigenspace_iff]
  have hpow : Commute Q (A ^ (j : ℕ)) := hcomm.pow_right j.1
  have happly : Q ((A ^ (j : ℕ)) φ₀) = (A ^ (j : ℕ)) (Q φ₀) := by
    have := LinearMap.congr_fun hpow φ₀
    simpa [mul_apply_eq_comp] using this
  rw [happly, hφ₀, map_smul]

/-- Symmetry invariance propagates across arbitrary PQSE chains: every state `|ψ_k⟩` stays in the
same symmetry sector `Module.End.eigenspace Q q`. -/
theorem pqseChain_mem_eigenspace_of_commute {Q A : E →ₗ[ℂ] E} (hcomm : Commute Q A)
    {φ₀ : E} {q : ℂ} (hφ₀ : Q φ₀ = q • φ₀) {r : List ℕ} (hr : ∀ x ∈ r, 1 ≤ x)
    {ψ : Fin (r.length + 1) → E} (hchain : IsPQSEChain A φ₀ r ψ) (k : Fin (r.length + 1)) :
    ψ k ∈ Module.End.eigenspace Q q :=
  krylovSubspace_le_eigenspace_of_commute hcomm hφ₀ (partitionOrder (r.take k.1))
    (pqseChain_mem_krylovSubspace A hr hchain k)

/-- If a symmetric symmetry operator `Q` commutes with `A`, `|φ_0⟩` lies in symmetry sector `q₁`,
and `|ψ_gs⟩` lies in a distinct symmetry sector `q₂ ≠ q₁`, then every state in any PQSE chain
generated from `|φ_0⟩` is orthogonal to `|ψ_gs⟩` (Sec. 4, `main.tex:614–617`). -/
theorem pqseChain_orthogonal_of_distinct_symmetry_sector {Q A : E →ₗ[ℂ] E}
    (hQ : Q.IsSymmetric) (hcomm : Commute Q A) {φ₀ ψ_gs : E} {q₁ q₂ : ℝ}
    (hφ₀ : Q φ₀ = (q₁ : ℂ) • φ₀) (hgs : Q ψ_gs = (q₂ : ℂ) • ψ_gs) (hne : q₁ ≠ q₂)
    {r : List ℕ} (hr : ∀ x ∈ r, 1 ≤ x) {ψ : Fin (r.length + 1) → E}
    (hchain : IsPQSEChain A φ₀ r ψ) (k : Fin (r.length + 1)) :
    ⟪ψ_gs, ψ k⟫_ℂ = 0 := by
  have hk : Q (ψ k) = (q₁ : ℂ) • ψ k :=
    Module.End.mem_eigenspace_iff.mp (pqseChain_mem_eigenspace_of_commute hcomm hφ₀ hr hchain k)
  have heq : ((q₂ : ℂ) - (q₁ : ℂ)) * ⟪ψ_gs, ψ k⟫_ℂ = 0 := by
    have hsym := hQ ψ_gs (ψ k)
    rw [hgs, hk, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    linear_combination hsym
  have hdiff : (q₂ : ℂ) - (q₁ : ℂ) ≠ 0 := by
    intro h0
    apply hne
    have := sub_eq_zero.mp h0
    exact (Complex.ofReal_inj.mp this).symm
  exact (mul_eq_zero.mp heq).resolve_left hdiff

end SymmetryConservation

section PQSEAlgorithm

/-- Deterministic argmin of `score : ℕ → ℝ` over the closed integer interval `[lo, hi]`,
breaking ties in favor of the smallest index (returns `lo` when `hi ≤ lo`). -/
noncomputable def argminRange (score : ℕ → ℝ) (lo hi : ℕ) : ℕ := by
  classical
  exact if lo < hi then
    let best := argminRange score (lo + 1) hi
    if score lo ≤ score best then lo else best
  else
    lo
termination_by hi - lo

/-- `argminRange` returns an element in `[lo, hi]` whenever `lo ≤ hi`. -/
theorem argminRange_mem (score : ℕ → ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    lo ≤ argminRange score lo hi ∧ argminRange score lo hi ≤ hi := by
  classical
  unfold argminRange
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    have ih := argminRange_mem score (lo + 1) hi hlt
    by_cases hle : score lo ≤ score (argminRange score (lo + 1) hi)
    · simp only [hle, ↓reduceIte]
      exact ⟨le_rfl, h⟩
    · simp only [hle, ↓reduceIte]
      exact ⟨by omega, ih.2⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨le_rfl, h⟩
termination_by hi - lo

/-- `argminRange` achieves the global minimum of `score` on `[lo, hi]`. -/
theorem argminRange_le (score : ℕ → ℝ) (lo hi : ℕ) {q : ℕ}
    (hq_lo : lo ≤ q) (hq_hi : q ≤ hi) :
    score (argminRange score lo hi) ≤ score q := by
  classical
  unfold argminRange
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    by_cases hle : score lo ≤ score (argminRange score (lo + 1) hi)
    · simp only [hle, ↓reduceIte]
      by_cases hq : q = lo
      · subst hq
        exact le_rfl
      · exact hle.trans (argminRange_le score (lo + 1) hi (by omega) hq_hi)
    · simp only [hle, ↓reduceIte]
      by_cases hq : q = lo
      · subst hq
        linarith
      · exact argminRange_le score (lo + 1) hi (by omega) hq_hi
  · simp only [hlt, ↓reduceIte]
    have hq : q = lo := by omega
    subst hq
    exact le_rfl
termination_by hi - lo

/-- If `score lo ≤ score q` for all `q ∈ [lo, hi]`, then `argminRange` returns `lo`. -/
theorem argminRange_eq_lo (score : ℕ → ℝ) (lo hi : ℕ)
    (hmin : ∀ q, lo ≤ q → q ≤ hi → score lo ≤ score q) :
    argminRange score lo hi = lo := by
  classical
  unfold argminRange
  by_cases hlt : lo < hi
  · simp only [hlt, ↓reduceIte]
    have hmem := argminRange_mem score (lo + 1) hi hlt
    have hle : score lo ≤ score (argminRange score (lo + 1) hi) :=
      hmin _ (by omega) hmem.2
    simp [hle]
  · simp [hlt]

/-- State after one iteration of the literal PQSE Step 3 loop (Sec. 2.2.1, `main.tex:296–322`). -/
@[ext]
structure LiteralPQSEStepState (E : Type*) where
  /-- Current reference state `|ψ⟩`. -/
  state : E
  /-- Remaining budget parameter `r_max`. -/
  rMax : ℕ
  /-- Accumulated partition sequence `ℛ`. -/
  partitions : List ℕ
  /-- Whether the `break` condition triggered on this iteration. -/
  broke : Bool

/-- One iteration of the literal Step 3 loop searching `1 ≤ q ≤ r_max` (Sec. 2.2.1,
`main.tex:301–322`). -/
noncomputable def literalPQSEStep {E : Type*} (solve : E → ℕ → E) (score : E → ℝ)
    (rMax : ℕ) (ψ : E) (acc : List ℕ) : LiteralPQSEStepState E := by
  classical
  let rP := argminRange (fun q ↦ score (solve ψ q)) 1 rMax
  let ψ' := solve ψ rP
  exact if score ψ < score ψ' then
    ⟨ψ', rMax, acc, true⟩
  else
    ⟨ψ', rMax - (rP - 1), acc ++ [rP], false⟩

/-- **Formalization Note 2 (unreachable `break` in literal Step 3)**:
Whenever `q = 1` preserves the variance score (`score (solve ψ 1) = score ψ`, which holds for any
exact solver since `𝒦_1(H, ψ) = ℂ ∙ ψ`), the literal `break` check
`score ψ < score (solve ψ r_P)` is always false. -/
theorem literalPQSEStep_never_breaks_of_one_preserves {E : Type*} (solve : E → ℕ → E)
    (score : E → ℝ) (rMax : ℕ) (h1 : 1 ≤ rMax) (ψ : E) (acc : List ℕ)
    (hone : score (solve ψ 1) = score ψ) :
    (literalPQSEStep solve score rMax ψ acc).broke = false := by
  classical
  have hle : score (solve ψ (argminRange (fun q ↦ score (solve ψ q)) 1 rMax)) ≤ score ψ := by
    rw [← hone]
    exact argminRange_le (fun q ↦ score (solve ψ q)) 1 rMax le_rfl h1
  have hnotlt : ¬ (score ψ < score (solve ψ (argminRange (fun q ↦ score (solve ψ q)) 1 rMax))) :=
    not_lt.mpr hle
  simp [literalPQSEStep, hnotlt]

/-- **Formalization Note 2 (loop non-termination when `r_P = 1` is selected)**:
Whenever `q = 1` preserves the score and no `q ∈ [2, r_max]` achieves a strictly smaller score,
the literal Step 3 loop selects `r_P = 1`, does not break, leaves `r_max` unchanged, and leaves
`partitionOrder` unchanged — so the `while (O(ℛ) < R)` loop never terminates. -/
theorem literalPQSEStep_stalls_when_one_optimal {E : Type*} (solve : E → ℕ → E) (score : E → ℝ)
    (rMax : ℕ) (ψ : E) (acc : List ℕ)
    (hone : score (solve ψ 1) = score ψ)
    (hopt : ∀ q, 1 ≤ q → q ≤ rMax → score ψ ≤ score (solve ψ q)) :
    let next := literalPQSEStep solve score rMax ψ acc
    next.broke = false ∧ next.rMax = rMax ∧
      partitionOrder next.partitions = partitionOrder acc := by
  classical
  have hmin : ∀ q, 1 ≤ q → q ≤ rMax → score (solve ψ 1) ≤ score (solve ψ q) := by
    intro q hq1 hqr
    rw [hone]
    exact hopt q hq1 hqr
  have harg : argminRange (fun q ↦ score (solve ψ q)) 1 rMax = 1 :=
    argminRange_eq_lo (fun q ↦ score (solve ψ q)) 1 rMax hmin
  simp only [literalPQSEStep, harg, hone, lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.sub_zero,
    partitionOrder_concat, add_zero, and_self]

/-- **Formalization Note 2 (concrete quantum witness of literal Step 3 stalling)**:
For `H = diag(1, -1)` and eigenstate `|φ_0⟩ = |0⟩` with target order `R = 2`, any solver returning
`|φ_0⟩` at `q = 1` stalls under literal Step 3 (`broke = false`, `rMax = 2`, `O(ℛ) = 1 < 2`). -/
theorem literalPQSE_nontermination_witness :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ₀ : EuclideanSpace ℂ (Fin 2))
      (solve : EuclideanSpace ℂ (Fin 2) → ℕ → EuclideanSpace ℂ (Fin 2)),
      H.IsSymmetric ∧ φ₀ ≠ 0 ∧ solve φ₀ 1 = φ₀ ∧
      let next := literalPQSEStep solve (energyVariance H) 2 φ₀ []
      next.broke = false ∧ next.rMax = 2 ∧ partitionOrder next.partitions = 1 ∧
      partitionOrder next.partitions < 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  let H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := D.toEuclideanLin
  have hH : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let φ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [φ₀] at this
  have heig : H φ₀ = (1 : ℂ) • φ₀ := by
    ext i
    fin_cases i <;>
      simp [H, D, φ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hvar0 : energyVariance H φ₀ = 0 :=
    (energyVariance_eq_zero_iff_exists_eigenvalue hH hφ₀_ne).mpr ⟨1, heig⟩
  let solve : EuclideanSpace ℂ (Fin 2) → ℕ → EuclideanSpace ℂ (Fin 2) := fun ψ _ ↦ ψ
  have hopt : ∀ q, 1 ≤ q → q ≤ 2 → energyVariance H φ₀ ≤ energyVariance H (solve φ₀ q) := by
    intro q _ _
    have hge : 0 ≤ energyVariance H (solve φ₀ q) := energyVariance_nonneg hH (solve φ₀ q)
    linarith [hvar0]
  have hstall := literalPQSEStep_stalls_when_one_optimal solve (energyVariance H) 2
    φ₀ [] rfl hopt
  have hord1 :
      partitionOrder (literalPQSEStep solve (energyVariance H) 2 φ₀ []).partitions = 1 := by
    simpa using hstall.2.2
  refine ⟨H, φ₀, solve, hH, hφ₀_ne, rfl, hstall.1, hstall.2.1, hord1, by omega⟩

/-- Output of the repaired terminating PQSE algorithm (Sec. 2.2.1 with `2 ≤ q ≤ r_max`, consistent
with Appendix C.2 Eq. (39), `main.tex:884`). -/
@[ext]
structure PQSEOutput (E : Type*) where
  /-- Final approximate ground state `|ψ_P⟩`. -/
  state : E
  /-- Ritz energy `E_g = ⟨ψ_P | H | ψ_P⟩ / ⟨ψ_P | ψ_P⟩` of the returned state. -/
  energy : ℝ
  /-- Selected partition sequence `ℛ = [r_1, …, r_P]`. -/
  partitions : List ℕ

/-- Recursive loop of the repaired PQSE algorithm searching `2 ≤ q ≤ r_max`.
Guaranteed to terminate because every accepted step satisfies `2 ≤ r_P ≤ r_max`, so
`r_max - (r_P - 1) < r_max`. When the variance increases (`score ψ < score ψ'`), the loop breaks
and returns the last accepted state `ψ` together with its matching Ritz energy. -/
noncomputable def pqseLoop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ)
    (rMax : ℕ) (ψ : E) (acc : List ℕ) : PQSEOutput E := by
  classical
  exact if h2 : 2 ≤ rMax then
    let rP := argminRange (fun q ↦ score (solve ψ q)) 2 rMax
    let ψ' := solve ψ rP
    if score ψ < score ψ' then
      ⟨ψ, ritzQuotient H ψ, acc⟩
    else
      have hdec : rMax - (rP - 1) < rMax := by
        have hmem := argminRange_mem (fun q ↦ score (solve ψ q)) 2 rMax h2
        omega
      pqseLoop H solve score (rMax - (rP - 1)) ψ' (acc ++ [rP])
  else
    ⟨ψ, ritzQuotient H ψ, acc⟩
termination_by rMax

/-- Top-level entry point of the repaired PQSE algorithm (Sec. 2.2.1, `main.tex:289–325`). -/
noncomputable def pqseRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) (R : ℕ) (φ₀ : E) : PQSEOutput E :=
  pqseLoop H solve score R φ₀ []

/-- Loop invariant bundle for `pqseLoop`. -/
private lemma pqseLoop_invariants {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ)
    (rMax : ℕ) (ψ : E) (acc : List ℕ)
    (hacc : ∀ q ∈ acc, 2 ≤ q) :
    let out := pqseLoop H solve score rMax ψ acc
    out.energy = ritzQuotient H out.state ∧
      score out.state ≤ score ψ ∧
      (∀ q ∈ out.partitions, 2 ≤ q) ∧
      (1 ≤ rMax → partitionOrder out.partitions + 1 ≤ partitionOrder acc + rMax) := by
  classical
  dsimp only
  unfold pqseLoop
  by_cases h2 : 2 ≤ rMax
  · simp only [h2, ↓reduceDIte]
    set rP := argminRange (fun q ↦ score (solve ψ q)) 2 rMax
    by_cases hlt : score ψ < score (solve ψ rP)
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, le_rfl, hacc, fun _ ↦ by omega⟩
    · simp only [hlt, ↓reduceIte]
      have hmem := argminRange_mem (fun q ↦ score (solve ψ q)) 2 rMax h2
      have hdec : rMax - (rP - 1) < rMax := by omega
      have hacc' : ∀ q ∈ acc ++ [rP], 2 ≤ q := by
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqb
        · exact hacc q hqa
        · rw [List.mem_singleton.mp hqb]
          exact hmem.1
      have ih := pqseLoop_invariants H solve score (rMax - (rP - 1)) (solve ψ rP)
        (acc ++ [rP]) hacc'
      have hscore_step : score (solve ψ rP) ≤ score ψ := not_lt.mp hlt
      refine ⟨ih.1, ih.2.1.trans hscore_step, ih.2.2.1, fun _ ↦ ?_⟩
      have hrmax' : 1 ≤ rMax - (rP - 1) := by omega
      have ih_ord := ih.2.2.2 hrmax'
      rw [partitionOrder_concat] at ih_ord
      omega
  · simp only [h2, ↓reduceDIte]
    exact ⟨trivial, le_rfl, hacc, fun hr ↦ by omega⟩
termination_by rMax

/-- The energy returned by `pqseRun` always matches the Ritz quotient of its returned state. -/
theorem pqseRun_energy_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) (R : ℕ) (φ₀ : E) :
    (pqseRun H solve score R φ₀).energy = ritzQuotient H (pqseRun H solve score R φ₀).state :=
  (pqseLoop_invariants H solve score R φ₀ [] (by simp)).1

/-- Early termination of `pqseRun` (Sec. 2.2.1, `main.tex:305–307`):
when `2 ≤ R` and every candidate partition order `q ∈ [2, R]` strictly increases the variance
score relative to `|φ_0⟩`, `pqseRun` terminates immediately with the initial state and empty
partition sequence `[]`. -/
theorem pqseRun_early_stop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) {R : ℕ} (hR : 2 ≤ R) (φ₀ : E)
    (hinc : ∀ q, 2 ≤ q → q ≤ R → score φ₀ < score (solve φ₀ q)) :
    pqseRun H solve score R φ₀ = ⟨φ₀, ritzQuotient H φ₀, []⟩ := by
  classical
  rw [pqseRun]
  unfold pqseLoop
  simp only [hR, ↓reduceDIte]
  have hmem := argminRange_mem (fun q ↦ score (solve φ₀ q)) 2 R hR
  have hlt : score φ₀ < score (solve φ₀ (argminRange (fun q ↦ score (solve φ₀ q)) 2 R)) :=
    hinc _ hmem.1 hmem.2
  simp only [hlt, ↓reduceIte]

/-- The variance score returned by `pqseRun` never exceeds the initial variance score of `|φ_0⟩`. -/
theorem pqseRun_score_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) (R : ℕ) (φ₀ : E) :
    score (pqseRun H solve score R φ₀).state ≤ score φ₀ :=
  (pqseLoop_invariants H solve score R φ₀ [] (by simp)).2.1

/-- Every partition chosen by `pqseRun` has size `r_k ≥ 2`. -/
theorem pqseRun_partitions_ge_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) (R : ℕ) (φ₀ : E) :
    ∀ q ∈ (pqseRun H solve score R φ₀).partitions, 2 ≤ q :=
  (pqseLoop_invariants H solve score R φ₀ [] (by simp)).2.2.1

/-- Order budget invariant (Sec. 2.2, Eq. (37)): for `1 ≤ R`, the partition returned by `pqseRun`
always satisfies `O(ℛ) ≤ R`. -/
theorem pqseRun_partitionOrder_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) {R : ℕ} (hR : 1 ≤ R) (φ₀ : E) :
    partitionOrder (pqseRun H solve score R φ₀).partitions ≤ R := by
  have h := (pqseLoop_invariants H solve score R φ₀ [] (by simp)).2.2.2 hR
  simp only [partitionOrder_nil] at h
  rw [pqseRun]
  omega

/-- Iteration count bound: for `1 ≤ R`, `pqseRun` terminates in at most `R - 1` partitions. -/
theorem pqseRun_partitions_length_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ) {R : ℕ} (hR : 1 ≤ R) (φ₀ : E) :
    (pqseRun H solve score R φ₀).partitions.length ≤ R - 1 := by
  have hlen := length_add_one_le_partitionOrder (pqseRun_partitions_ge_two H solve score R φ₀)
  have hord := pqseRun_partitionOrder_le H solve score hR φ₀
  omega

private lemma pqseLoop_state_mem_krylovSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ)
    (hsolve : ∀ ψ q, 2 ≤ q → solve ψ q ∈ krylovSubspace H ψ q)
    (φ₀ : E) (rMax : ℕ) (ψ : E) (acc : List ℕ)
    (hmem : ψ ∈ krylovSubspace H φ₀ (partitionOrder acc)) :
    (pqseLoop H solve score rMax ψ acc).state ∈
      krylovSubspace H φ₀ (partitionOrder (pqseLoop H solve score rMax ψ acc).partitions) := by
  classical
  unfold pqseLoop
  by_cases h2 : 2 ≤ rMax
  · simp only [h2, ↓reduceDIte]
    set rP := argminRange (fun q ↦ score (solve ψ q)) 2 rMax
    by_cases hlt : score ψ < score (solve ψ rP)
    · simp only [hlt, ↓reduceIte]
      exact hmem
    · simp only [hlt, ↓reduceIte]
      have hmem_arg := argminRange_mem (fun q ↦ score (solve ψ q)) 2 rMax h2
      have hdec : rMax - (rP - 1) < rMax := by omega
      have hsub := krylovSubspace_le_of_mem_krylovSubspace H (partitionOrder_pos acc)
        (by omega : 1 ≤ rP) hmem
      have hnext : solve ψ rP ∈ krylovSubspace H φ₀ (partitionOrder (acc ++ [rP])) := by
        have hord : partitionOrder (acc ++ [rP]) = partitionOrder acc + rP - 1 := by
          rw [partitionOrder_concat]
          omega
        rw [hord]
        exact hsub (hsolve ψ rP hmem_arg.1)
      exact pqseLoop_state_mem_krylovSubspace H solve score hsolve φ₀
        (rMax - (rP - 1)) (solve ψ rP) (acc ++ [rP]) hnext
  · simp only [h2, ↓reduceDIte]
    exact hmem
termination_by rMax

/-- Subspace containment for the output of `pqseRun`: whenever the sub-solver returns a state inside
`𝒦_q(H, |ψ⟩)` for `q ≥ 2`, the final state lies in `𝒦_{O(ℛ)}(H, |φ_0⟩) ⊆ 𝒦_R(H, |φ_0⟩)`. -/
theorem pqseRun_state_mem_krylovSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : E →ₗ[ℂ] E) (solve : E → ℕ → E) (score : E → ℝ)
    (hsolve : ∀ ψ q, 2 ≤ q → solve ψ q ∈ krylovSubspace H ψ q)
    {R : ℕ} (hR : 1 ≤ R) (φ₀ : E) :
    (pqseRun H solve score R φ₀).state ∈
        krylovSubspace H φ₀ (partitionOrder (pqseRun H solve score R φ₀).partitions) ∧
      (pqseRun H solve score R φ₀).state ∈ krylovSubspace H φ₀ R := by
  have hinit : φ₀ ∈ krylovSubspace H φ₀ (partitionOrder []) := by
    simpa using mem_krylovSubspace_self H φ₀ (by omega : 1 ≤ 1)
  have hmem := pqseLoop_state_mem_krylovSubspace H solve score hsolve φ₀ R φ₀ [] hinit
  refine ⟨hmem, krylovSubspace_mono H φ₀ (pqseRun_partitionOrder_le H solve score hR φ₀) hmem⟩

end PQSEAlgorithm

end Papers.arxiv_2403_08868
