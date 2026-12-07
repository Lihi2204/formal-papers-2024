module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.MultiHamiltonian

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bi-Hamiltonian Chains and Limit Cases

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module derives the
Casimir annihilation identities at both ends of each multi-Hamiltonian chain, constructs the
$\binom{\alpha + 1}{2}$ bi-Hamiltonian chains per block from the compact multi-Hamiltonian
representations, and specializes to the limit cases $m = n$ and $m = 1$.

## Main declarations

- **Chain endpoint annihilations**: `multiHamiltonianPoissonMatrix_mulVec_grad_casimir_eq_zero`,
  `multiHamiltonianPoissonMatrix_mulVec_grad_topHam_eq_zero`.
- **Bi-Hamiltonian chains & count**: `biHamiltonian_chains`, `biHamiltonian_chain_count`.
- **Limit cases**: `multiHamiltonian_limit_m_eq_n`, `multiHamiltonian_limit_m_eq_one`.

## Source correspondence

From `main.tex` (Section 5, lines 1427–1488):
- Corollary 9: `multiHamiltonianPoissonMatrix_mulVec_grad_casimir_eq_zero`,
  `multiHamiltonianPoissonMatrix_mulVec_grad_topHam_eq_zero`, `biHamiltonian_chains`,
  `biHamiltonian_chain_count`.
- Limit case $m = n$ (lines 1449–1470): `multiHamiltonian_limit_m_eq_n`.
- Limit case $m = 1$ (lines 1470–1488): `multiHamiltonian_limit_m_eq_one`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics
open scoped Matrix Topology

section BiHamiltonianChains

variable {n m α : ℕ}

/-- Top Casimir annihilation: for $0 \le i < \alpha$, $\pi_i(\xi) \, d c_{i+1}^{(k)}(\xi) = 0$,
corresponding to $\pi_i \, d h_{-i}^{(k)} = 0$. -/
theorem multiHamiltonianPoissonMatrix_mulVec_grad_casimir_eq_zero (blockLen : Fin m → ℕ)
    (hα : ∀ k, α ≤ blockLen k) (i : ℕ) (hi : i < α)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (ξ : Fin ((n + n) + m * α) → ℝ) (k : Fin m) :
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα i (Nat.le_of_lt hi) h)
      (extCasimirCoord k ⟨i, hi⟩) ξ = 0 := by
  ext idx
  rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun idx₂ _ ↦ ?_
  rw [grad_apply, extCasimirCoord_def]
  by_cases h2 : idx₂ = extCasimirIdx k ⟨i, hi⟩
  · subst h2; rw [partialDeriv_coord_self, mul_one]
    rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨l, j, rfl⟩
    · simp only [multiHamiltonianPoissonMatrix_extLam_extCasimir, lt_irrefl, ↓reduceDIte]
    · simp only [multiHamiltonianPoissonMatrix_extMu_extCasimir, lt_irrefl, ↓reduceDIte]
    · exact multiHamiltonianPoissonMatrix_extCasimir_extCasimir blockLen hα i (Nat.le_of_lt hi) h
        ξ l k j ⟨i, hi⟩
  · rw [partialDeriv_coord_of_ne h2, mul_zero]

/-- Bottom Casimir annihilation: for every $1 \le s \le \alpha$ and block $k$,
$\pi_s(\xi) \, d h_{n_k - s}^{(k)}(\xi) = 0$ (matching $0 = \pi_s \, d h_{-s + n_k + 1}^{(k)}$
in $1$-indexed notation). -/
theorem multiHamiltonianPoissonMatrix_mulVec_grad_topHam_eq_zero (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n)
    (hα : ∀ k, α ≤ blockLen k) (s : ℕ) (hs_pos : 0 < s) (hs : s ≤ α)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h hbar : (l : Fin m) → Fin (blockLen l) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (l : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ l (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (l : Fin m) (r : Fin (blockLen l)), DifferentiableAt ℝ (h l r) ξ)
    (hhbar : ∀ (l : Fin m) (r : Fin (blockLen l)),
      DifferentiableAt ℝ (hbar l r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun l r ↦ h l r y)
      (fun l j ↦ extCasimirCoord l j y) = 0)
    (hbar_curve : ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
      shiftedBlockSeparationCurve blockLen s φ₀ φ
        (extLamCoord i yBar) (extMuCoord i yBar) (fun l r ↦ hbar l r yBar)
        (fun l j ↦ extCasimirCoord l j yBar) = 0)
    (k : Fin m) :
    noncanonicalHamiltonianVec
      (multiHamiltonianPoissonMatrix blockLen hα s hs h)
      (h k ⟨blockLen k - s, by have := hα k; omega⟩) ξ = 0 := by
  have hpi := multiHamiltonianPoissonMatrix_eq_pushforward blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ₀ hφ hh hhbar hcurve hbar_curve
  have hdiff_map := differentiableAt_miuraMap blockLen hα s hs h hlam hh
  have hdiff_inv := differentiableAt_miuraInv blockLen hα s hs hbar hhbar
  have hleft_pt := miuraInv_left_inv blockLen hsum hα s hs φ₀ φ h hbar hlam hdet
    hcurve.self_of_nhds hbar_curve.self_of_nhds
  have hright := miuraMap_comp_miuraInv_eventuallyEq blockLen hsum hα s hs φ₀ φ h hbar
    hlam hdet hφ hhbar hcurve hbar_curve
  have hcomp : extCasimirCoord k ⟨s - 1, by omega⟩ ∘ miuraMap blockLen hα s hs h =
      h k ⟨blockLen k - s, by have := hα k; omega⟩ := by
    funext y; rw [Function.comp_apply, extCasimirCoord_miuraMap]
    split_ifs with hcond
    · congr 1; apply Fin.ext; dsimp; have := hα k; omega
    · dsimp at hcond; omega
  have hJ_id_r : coordJacobianMatrix (miuraMap blockLen hα s hs h) ξ *
      coordJacobianMatrix (miuraInv blockLen hα s hs hbar)
        (miuraMap blockLen hα s hs h ξ) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcomp_a :
        ((fun u ↦ miuraMap blockLen hα s hs h u a) ∘
          miuraInv blockLen hα s hs hbar) =ᶠ[𝓝 (miuraMap blockLen hα s hs h ξ)]
        fun v ↦ v a :=
      hright.mono fun v hv ↦ congrFun hv a
    have hdiff_a : DifferentiableAt ℝ (fun u ↦ miuraMap blockLen hα s hs h u a)
        (miuraInv blockLen hα s hs hbar (miuraMap blockLen hα s hs h ξ)) := by
      rw [hleft_pt]; exact differentiableAt_pi.mp hdiff_map a
    have hchain := partialDeriv_comp_vec hdiff_a hdiff_inv b
    rw [hleft_pt, partialDeriv_congr_eventuallyEq b hcomp_a] at hchain
    have hsum_eq :
        (∑ x, coordJacobianMatrix (miuraMap blockLen hα s hs h) ξ a x *
          coordJacobianMatrix (miuraInv blockLen hα s hs hbar)
            (miuraMap blockLen hα s hs h ξ) x b) =
        partialDeriv b (fun v ↦ v a) (miuraMap blockLen hα s hs h ξ) := by
      rw [hchain]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [coordJacobianMatrix_apply, coordJacobianMatrix_apply]
    rw [hsum_eq]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, partialDeriv_coord_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
      exact partialDeriv_coord_of_ne (Ne.symm hab) _
  have hgrad_cas : (coordJacobianMatrix (miuraInv blockLen hα s hs hbar)
      (miuraMap blockLen hα s hs h ξ)).transpose.mulVec
      (grad (h k ⟨blockLen k - s, by have := hα k; omega⟩) ξ) =
      grad (extCasimirCoord k ⟨s - 1, by omega⟩) (miuraMap blockLen hα s hs h ξ) := by
    rw [← hcomp, ← transpose_coordJacobianMatrix_mulVec_grad
      (differentiableAt_extCasimirCoord k ⟨s - 1, by omega⟩ _) hdiff_map,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJ_id_r, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hcas_zero : (piZeroMatrix n m α).mulVec
      (grad (extCasimirCoord k ⟨s - 1, by omega⟩) (miuraMap blockLen hα s hs h ξ)) = 0 := by
    have hc := isCasimirInvariant_piZeroMatrix_casimir (n := n) (m := m) (α := α)
      k ⟨s - 1, by omega⟩
    rw [isCasimirInvariant_iff] at hc
    ext idx
    have hbr := hc (fun y ↦ y idx) (miuraMap blockLen hα s hs h ξ)
    simp only [noncanonicalBracket_apply, grad_coord, Pi.zero_apply] at hbr ⊢
    rw [dotProduct_mulVec_of_transpose_eq_neg (piZeroMatrix_transpose n m α),
      dotProduct, Finset.sum_eq_single idx] at hbr
    · rw [Pi.single_eq_same, one_mul] at hbr; linarith
    · intro x _ hx; rw [Pi.single_eq_of_ne hx, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ idx)).elim
  rw [noncanonicalHamiltonianVec_def, ← hpi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hgrad_cas, hcas_zero, Matrix.mulVec_zero]

/-- For every block $k \in \{1, \dots, m\}$ and every pair $0 \le i < j \le \alpha$, the
multi-Hamiltonian representations generate a bi-Hamiltonian chain starting at
$\pi_i d h_{-1-i}^{(k)} = 0$, linking $\pi_i d h_{r-i}^{(k)} = X_r^{(k)} = \pi_j d h_{r-j}^{(k)}$
for $r \in \{0, \dots, n_k - 1\}$, and terminating unconditionally at
$\pi_j d h_{n_k - j}^{(k)} = 0$. -/
theorem biHamiltonian_chains (blockLen : Fin m → ℕ)
    (hsum : ∑ k : Fin m, blockLen k = n) (hα : ∀ k, α ≤ blockLen k)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin m → ℝ → ℝ → ℝ)
    (h : (k : Fin m) → Fin (blockLen k) → (Fin ((n + n) + m * α) → ℝ) → ℝ)
    (hbar : ∀ (s : ℕ), s ≤ α → (k : Fin m) → Fin (blockLen k) →
      (Fin ((n + n) + m * α) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + m * α) → ℝ}
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix blockLen hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin m) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin m) (r : Fin (blockLen k)), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (s : ℕ) (hs : s ≤ α) (k : Fin m) (r : Fin (blockLen k)),
      DifferentiableAt ℝ (hbar s hs k r) (miuraMap blockLen hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve blockLen φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ (s : ℕ) (hs : s ≤ α),
      ∀ᶠ yBar in 𝓝 (miuraMap blockLen hα s hs h ξ), ∀ i : Fin n,
        shiftedBlockSeparationCurve blockLen s φ₀ φ
          (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar s hs k r yBar)
          (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin m) {i j : ℕ} (hij : i < j) (hj : j ≤ α) :
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα i (by omega) h)
      (extendedHam blockLen h k (-1 - (i : ℤ))) ξ = 0 ∧
    (∀ r : Fin (blockLen k),
      noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα i (by omega) h)
        (extendedHam blockLen h k ((r.val : ℤ) - (i : ℤ))) ξ =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ ∧
      noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα j hj h)
        (extendedHam blockLen h k ((r.val : ℤ) - (j : ℤ))) ξ =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) (h k r) ξ) ∧
    noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix blockLen hα j hj h)
      (extendedHam blockLen h k ((blockLen k : ℤ) - (j : ℤ))) ξ = 0 := by
  have hi_lt : i < α := lt_of_lt_of_le hij hj
  refine ⟨?_, ?_, ?_⟩
  · have heq : extendedHam blockLen h k (-1 - (i : ℤ)) = extCasimirCoord k ⟨i, hi_lt⟩ := by
      rw [extendedHam_of_neg blockLen h k (by omega) (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact multiHamiltonianPoissonMatrix_mulVec_grad_casimir_eq_zero blockLen hα i hi_lt h ξ k
  · intro r
    refine ⟨?_, ?_⟩
    · exact multiHamiltonian_representation_unified blockLen hsum hα i (by omega) φ₀ φ h
        (hbar i (by omega)) hlam hdet hφ₀ hφ hh (hhbar i (by omega)) hcurve
        (hbar_curve i (by omega)) k r
    · exact multiHamiltonian_representation_unified blockLen hsum hα j hj φ₀ φ h
        (hbar j hj) hlam hdet hφ₀ hφ hh (hhbar j hj) hcurve (hbar_curve j hj) k r
  · have hα_k : α ≤ blockLen k := hα k
    have heq : extendedHam blockLen h k ((blockLen k : ℤ) - (j : ℤ)) =
        h k ⟨blockLen k - j, by omega⟩ := by
      rw [extendedHam_of_nonneg blockLen h k (by omega) (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    rw [heq]
    exact multiHamiltonianPoissonMatrix_mulVec_grad_topHam_eq_zero blockLen hsum hα j (by omega) hj
      φ₀ φ h (hbar j hj) hlam hdet hφ₀ hφ hh (hhbar j hj) hcurve (hbar_curve j hj) k

/-- For each block $k \in \{1, \dots, m\}$, there are $\binom{\alpha + 1}{2}$ pairs
$0 \le i < j \le \alpha$ indexing bi-Hamiltonian chains. -/
theorem biHamiltonian_chain_count (α : ℕ) :
    Fintype.card { p : Fin (α + 1) × Fin (α + 1) // p.1 < p.2 } = Nat.choose (α + 1) 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ j : Fin (α + 1),
      (∑ i : Fin (α + 1), if i < j then (1 : ℕ) else 0) = j.val := fun j ↦ by
    simp only [Fin.lt_def, Fin.sum_univ_eq_sum_range (fun i ↦ if i < j.val then 1 else 0) (α + 1),
      Finset.sum_boole, Nat.cast_id]
    have hflt : (Finset.range (α + 1)).filter (fun i ↦ i < j.val) = Finset.range j.val := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := j.isLt; omega
    rw [hflt, Finset.card_range]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ x) (α + 1), Finset.sum_range_id, Nat.choose_two_right]

/-- Limit case $m = n$: when every block has length $n_k = 1$ and $\alpha = 1$, there are $n$
one-field bi-Hamiltonian chains $\pi_0 d c_1^{(k)} = 0$,
$\pi_0 d h_0^{(k)} = X_0^{(k)} = \pi_1 d c_1^{(k)}$, and $\pi_1 d h_0^{(k)} = 0$. -/
theorem multiHamiltonian_limit_m_eq_n {n : ℕ}
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin n → ℝ → ℝ → ℝ)
    (h : (k : Fin n) → Fin 1 → (Fin ((n + n) + n * 1) → ℝ) → ℝ)
    (hbar : ∀ (s : ℕ), s ≤ 1 → (k : Fin n) → Fin 1 → (Fin ((n + n) + n * 1) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + n * 1) → ℝ}
    (hsum : ∑ _ : Fin n, (1 : ℕ) = n := by simp)
    (hα : ∀ _ : Fin n, (1 : ℕ) ≤ 1 := fun _ ↦ le_rfl)
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix (fun _ : Fin n ↦ 1) hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin n) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin n) (r : Fin 1), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (s : ℕ) (hs : s ≤ 1) (k : Fin n) (r : Fin 1),
      DifferentiableAt ℝ (hbar s hs k r) (miuraMap (fun _ : Fin n ↦ 1) hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve (fun _ : Fin n ↦ 1) φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ (s : ℕ) (hs : s ≤ 1),
      ∀ᶠ yBar in 𝓝 (miuraMap (fun _ : Fin n ↦ 1) hα s hs h ξ), ∀ i : Fin n,
        shiftedBlockSeparationCurve (fun _ : Fin n ↦ 1) s φ₀ φ
          (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar s hs k r yBar)
          (fun k j ↦ extCasimirCoord k j yBar) = 0)
    (k : Fin n) :
    let π₀ := multiHamiltonianPoissonMatrix (fun _ : Fin n ↦ 1) hα 0 (Nat.zero_le 1) h
    let π₁ := multiHamiltonianPoissonMatrix (fun _ : Fin n ↦ 1) hα 1 le_rfl h
    noncanonicalHamiltonianVec π₀ (extCasimirCoord k 0) ξ = 0 ∧
    (noncanonicalHamiltonianVec π₀ (h k 0) ξ =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n n 1) (h k 0) ξ ∧
     noncanonicalHamiltonianVec π₁ (extCasimirCoord k 0) ξ =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n n 1) (h k 0) ξ) ∧
    noncanonicalHamiltonianVec π₁ (h k 0) ξ = 0 := by
  obtain ⟨htop, hmid, hbot⟩ := biHamiltonian_chains (fun _ : Fin n ↦ 1) hsum hα φ₀ φ h hbar hlam
    hdet hφ₀ hφ hh hhbar hcurve hbar_curve k Nat.zero_lt_one le_rfl
  have htop' : extendedHam (fun _ : Fin n ↦ 1) h k (-1 - ((0 : ℕ) : ℤ)) =
      extCasimirCoord k 0 := by
    rw [extendedHam_of_neg (fun _ : Fin n ↦ 1) h k (by omega) (by omega)]; rfl
  have hmid0 : extendedHam (fun _ : Fin n ↦ 1) h k (((0 : Fin 1).val : ℤ) - ((0 : ℕ) : ℤ)) =
      h k 0 := by
    rw [extendedHam_of_nonneg (fun _ : Fin n ↦ 1) h k (by omega) (by omega)]; rfl
  have hmid1 : extendedHam (fun _ : Fin n ↦ 1) h k (((0 : Fin 1).val : ℤ) - ((1 : ℕ) : ℤ)) =
      extCasimirCoord k 0 := by
    rw [extendedHam_of_neg (fun _ : Fin n ↦ 1) h k (by omega) (by omega)]; rfl
  have hbot' : extendedHam (fun _ : Fin n ↦ 1) h k (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = h k 0 := by
    rw [extendedHam_of_nonneg (fun _ : Fin n ↦ 1) h k (by omega) (by omega)]; rfl
  have hm := hmid 0; rw [htop'] at htop; rw [hmid0, hmid1] at hm; rw [hbot'] at hbot
  exact ⟨htop, hm, hbot⟩

/-- Limit case $m = 1$: with a single block of length $n_1 = n$ and $N \le n$, the Stäckel
system is $(N + 1)$-Hamiltonian ($X_i = \pi_s \, d h_{i - s}$ for all $s \in \{0, \dots, N\}$ and
$i \in \{0, \dots, n - 1\}$, including $N = n$ which yields $(n + 1)$-Hamiltonianity) and generates
$\binom{N + 1}{2}$ bi-Hamiltonian chains for all $0 \le i < j \le N$ (covering $1 \le N \le n$). -/
theorem multiHamiltonian_limit_m_eq_one {n N : ℕ} (hN : N ≤ n)
    (φ₀ : ℝ → ℝ → ℝ) (φ : Fin 1 → ℝ → ℝ → ℝ)
    (h : (k : Fin 1) → Fin n → (Fin ((n + n) + 1 * N) → ℝ) → ℝ)
    (hbar : ∀ (s : ℕ), s ≤ N → (k : Fin 1) → Fin n → (Fin ((n + n) + 1 * N) → ℝ) → ℝ)
    {ξ : Fin ((n + n) + 1 * N) → ℝ}
    (hsum : ∑ _ : Fin 1, n = n := by simp)
    (hα : ∀ _ : Fin 1, N ≤ n := fun _ ↦ hN)
    (hlam : ∀ p : Fin n, extLamCoord p ξ ≠ 0)
    (hdet : IsUnit (blockSepMatrix (fun _ : Fin 1 ↦ n) hsum φ ξ).det)
    (hφ₀ : ∀ i : Fin n, DifferentiableAt ℝ (fun uv : Fin 2 → ℝ ↦ φ₀ (uv 0) (uv 1))
      ![extLamCoord i ξ, extMuCoord i ξ])
    (hφ : ∀ (k : Fin 1) (i : Fin n), DifferentiableAt ℝ
      (fun uv : Fin 2 → ℝ ↦ φ k (uv 0) (uv 1)) ![extLamCoord i ξ, extMuCoord i ξ])
    (hh : ∀ (k : Fin 1) (r : Fin n), DifferentiableAt ℝ (h k r) ξ)
    (hhbar : ∀ (s : ℕ) (hs : s ≤ N) (k : Fin 1) (r : Fin n),
      DifferentiableAt ℝ (hbar s hs k r) (miuraMap (fun _ : Fin 1 ↦ n) hα s hs h ξ))
    (hcurve : ∀ᶠ y in 𝓝 ξ, ∀ i : Fin n, blockSeparationCurve (fun _ : Fin 1 ↦ n) φ₀ φ
      (extLamCoord i y) (extMuCoord i y) (fun k r ↦ h k r y)
      (fun k j ↦ extCasimirCoord k j y) = 0)
    (hbar_curve : ∀ (s : ℕ) (hs : s ≤ N),
      ∀ᶠ yBar in 𝓝 (miuraMap (fun _ : Fin 1 ↦ n) hα s hs h ξ), ∀ i : Fin n,
        shiftedBlockSeparationCurve (fun _ : Fin 1 ↦ n) s φ₀ φ
          (extLamCoord i yBar) (extMuCoord i yBar) (fun k r ↦ hbar s hs k r yBar)
          (fun k j ↦ extCasimirCoord k j yBar) = 0) :
    (∀ (s : ℕ) (hs : s ≤ N) (i : Fin n),
      noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix (fun _ : Fin 1 ↦ n) hα s hs h)
        (extendedHam (fun _ : Fin 1 ↦ n) h 0 ((i.val : ℤ) - (s : ℤ))) ξ =
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n 1 N) (h 0 i) ξ) ∧
    (∀ {i j : ℕ} (hij : i < j) (hj : j ≤ N),
      noncanonicalHamiltonianVec
        (multiHamiltonianPoissonMatrix (fun _ : Fin 1 ↦ n) hα i (by omega) h)
        (extendedHam (fun _ : Fin 1 ↦ n) h 0 (-1 - (i : ℤ))) ξ = 0 ∧
      (∀ r : Fin n,
        noncanonicalHamiltonianVec
          (multiHamiltonianPoissonMatrix (fun _ : Fin 1 ↦ n) hα i (by omega) h)
          (extendedHam (fun _ : Fin 1 ↦ n) h 0 ((r.val : ℤ) - (i : ℤ))) ξ =
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n 1 N) (h 0 r) ξ ∧
        noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix (fun _ : Fin 1 ↦ n) hα j hj h)
          (extendedHam (fun _ : Fin 1 ↦ n) h 0 ((r.val : ℤ) - (j : ℤ))) ξ =
        noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n 1 N) (h 0 r) ξ) ∧
      noncanonicalHamiltonianVec (multiHamiltonianPoissonMatrix (fun _ : Fin 1 ↦ n) hα j hj h)
        (extendedHam (fun _ : Fin 1 ↦ n) h 0 ((n : ℤ) - (j : ℤ))) ξ = 0) ∧
    Fintype.card { p : Fin (N + 1) × Fin (N + 1) // p.1 < p.2 } = Nat.choose (N + 1) 2 :=
  ⟨fun s hs i ↦ multiHamiltonian_representation_unified (fun _ : Fin 1 ↦ n) hsum hα s hs φ₀ φ h
      (hbar s hs) hlam hdet hφ₀ hφ hh (hhbar s hs) hcurve (hbar_curve s hs) 0 i,
   fun hij hj ↦ biHamiltonian_chains (fun _ : Fin 1 ↦ n) hsum hα φ₀ φ h hbar hlam hdet hφ₀ hφ hh
      hhbar hcurve hbar_curve 0 hij hj,
   biHamiltonian_chain_count N⟩

end BiHamiltonianChains

end Papers.arxiv_2401_04673
