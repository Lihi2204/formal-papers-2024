module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.WalksAndDiameter

import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
import PaperLib.Algebra.Polynomial.Parity
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Spectral Diameter Bound, Principal Minors, and Bipartite Characterization

Formalizes Subsections 5.5--5.7 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over `MultiHypergraph V E`:

1. **Logarithmic spectral-gap bound on exact diameter (Theorem 5.2)**: `unifiedSecondAbsEigenvalue`,
   the repaired bound `exactDiam_le_ceil_log_chung` (with `0 < μ₂` derived automatically), the
   zero-totalization literal-statement counterexample `exactDiam_chung_literal_counterexample` on a
   double-loop `K₂`, and the `K₃` non-vacuity witness `exactDiam_le_ceil_log_chung_nonvacuity`.
2. **Principal minors of orders 2 and 3 (Theorem 5.3)**:
   `principalMinorSum_two_eq_unifiedCharpolyCoeff_two` (`c₂ = (∂(H) - ∑ d_H(S)) / 2`) and
   `principalMinorSum_three_eq_neg_unifiedCharpolyCoeff_three` (`-c₃ = 2 * exactTriangleCount H`).
3. **Bipartite / odd-exact-cycle characterization (Theorem 5.4)**: `no_odd_exactCycle_tfae`
   establishing equivalence among `oddExactGirth H = ⊤`, `(assocGraph H).IsBipartite`,
   vanishing of all odd reversed characteristic coefficients `unifiedCharpolyCoeff ℝ H (2 * r + 1)`,
   and spectral sign symmetry `unifiedEigenvalues H (Fin.rev i) = -unifiedEigenvalues H i`.

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 5 (`\label{sec5}`,
  lines 388--428): Subsections 5.5--5.7 and Theorems 5.2--5.4:
  - Theorem 5.2 (`Part1.tex`, lines 388--396): `exactDiam_le_ceil_log_chung` (repaired),
    `exactDiam_chung_literal_counterexample` (zero-totalization counterexample on double-loop
    `K₂`), and `exactDiam_le_ceil_log_chung_nonvacuity` (`K₃` joint-hypothesis witness).
  - Theorem 5.3 (`Part1.tex`, lines 397--414): uses the reversed characteristic polynomial
    `P(x) = x^k + c₁ x^{k-1} + ... + c_k`, matching `unifiedCharpolyCoeff ℝ H` (`c₂` and `-c₃`).
  - Theorem 5.4 (`Part1.tex`, lines 416--428): `no_odd_exactCycle_tfae`.

## Formalization notes

- **Theorem 5.2 (`Part1.tex`, lines 388--396)**: the stated theorem omits the simplicity,
  connectedness, non-bipartiteness, and Perron-positivity hypotheses needed for $\mathbf{U}(H) =
  A(G_H)$ and Chung's Theorem 2. On the loopy `2`-vertex, `5`-edge double-loop `K₂`,
  $\mathbf{U}(H) = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ has `|λ₁(H)| = 3 > μ₂ = 1 > 0`,
  `Real.log (|λ₁(H)| / μ₂) = Real.log 3 > 0`, and `ω = (Real.sqrt 2)⁻¹`, so the literal bound
  evaluates to `⌈0 / Real.log 3⌉ = 0 < 1 = exactDiam H` with strictly positive log argument and
  denominator (`exactDiam_chung_literal_counterexample`).
-/

public section

open scoped Finset BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_07214

/-! ### Subsection 5.5: Chung's Perron-eigenvector exact-diameter bound (Theorem 5.2) -/

section ChungExactDiameterBound

variable {V E : Type*}

/-- Second-largest absolute eigenvalue $\max_{i \ge 1} |\lambda_i(H)|$ among unified eigenvalues
other than the leading Perron eigenvalue `unifiedEigenvalues H ⟨0, _⟩` (for `2 ≤ eIndex H`). -/
noncomputable def unifiedSecondAbsEigenvalue (H : MultiHypergraph V E)
    (hk : 2 ≤ eIndex H) : ℝ :=
  (Finset.univ.erase ⟨0, by omega⟩).sup'
    ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0),
      Finset.mem_univ _⟩⟩
    (fun i ↦ |unifiedEigenvalues H i|)

/-- Definitional unfolding of `unifiedSecondAbsEigenvalue`. -/
lemma unifiedSecondAbsEigenvalue_def (H : MultiHypergraph V E) (hk : 2 ≤ eIndex H) :
    unifiedSecondAbsEigenvalue H hk =
      (Finset.univ.erase ⟨0, by omega⟩).sup'
        ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0),
          Finset.mem_univ _⟩⟩
        (fun i ↦ |unifiedEigenvalues H i|) := by rfl

private lemma unifiedSecondAbsEigenvalue_lt_of_connected_not_isBipartite
    {H : MultiHypergraph V E} (hH : IsSimple H) (hconn : (assocGraph H).Connected)
    (hnbip : ¬ (assocGraph H).IsBipartite) (hk : 2 ≤ eIndex H) :
    unifiedSecondAbsEigenvalue H hk < |unifiedEigenvalues H ⟨0, by omega⟩| := by
  classical
  have : Nonempty (unifiedIndex H) := hconn.nonempty
  set G := assocGraph H
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq (unifiedIndex H)
  have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
  have hnt : Nontrivial (unifiedIndex H) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcard_k]; omega
  have hρ_eq : G.adjSpectralRadius = unifiedEigenvalues H ⟨0, by omega⟩ := by
    rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero,
      ← adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH]
    rfl
  have hρ_pos : 0 < G.adjSpectralRadius := by
    obtain ⟨a⟩ := hconn.nonempty
    obtain ⟨b, hab⟩ := exists_ne a
    obtain ⟨p⟩ := hconn a b
    have hedg : ∃ u v : unifiedIndex H, G.Adj u v := by
      cases p with
      | nil => exact (hab rfl).elim
      | @cons _ c _ hadj _ => exact ⟨a, c, hadj⟩
    rcases hedg with ⟨u, v, huv⟩
    have hK2 : (⊤ : SimpleGraph (Fin 2)).adjSpectralRadius ≤ G.adjSpectralRadius :=
      SimpleGraph.Hom.adjSpectralRadius_le_of_injective
        { toFun := ![u, v]
          map_rel' := fun {i j} hij ↦ by
            fin_cases i <;> fin_cases j
            · exact (hij rfl).elim
            · exact huv
            · exact huv.symm
            · exact (hij rfl).elim }
        (fun i j h ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact (G.ne_of_adj huv h).elim
          · exact (G.ne_of_adj huv.symm h).elim
          · rfl)
    linarith [SimpleGraph.adjSpectralRadius_top_fin_two]
  have hex_sup : ∃ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (eIndex H)),
      unifiedSecondAbsEigenvalue H hk = |unifiedEigenvalues H i| := by
    rw [unifiedSecondAbsEigenvalue_def]
    exact Finset.exists_mem_eq_sup' _ (fun t ↦ |unifiedEigenvalues H t|)
  obtain ⟨i, hi, hisup⟩ := hex_sup
  rw [hisup]
  have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
  have h_le : |unifiedEigenvalues H i| ≤ unifiedEigenvalues H ⟨0, by omega⟩ := by
    have h := G.abs_adjEigenvalues_le_adjSpectralRadius (finCongr hcard_k.symm i)
    rw [show G.adjEigenvalues (finCongr hcard_k.symm i) = unifiedEigenvalues H i from
      congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH) i] at h
    exact h.trans_eq hρ_eq
  rw [abs_of_pos (hρ_eq ▸ hρ_pos : 0 < unifiedEigenvalues H ⟨0, by omega⟩)]
  refine lt_of_le_of_ne h_le fun hEq ↦ ?_
  rcases abs_eq (hρ_eq ▸ hρ_pos).le |>.mp hEq with hpos_eq | hneg_eq
  · -- `λ_i = λ₀` contradicts simplicity of `G.adjSpectralRadius`
    have hmult : G.eigenvalueMultiplicity G.adjSpectralRadius = 1 :=
      hconn.eigenvalueMultiplicity_adjSpectralRadius
    rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues G.adjSpectralRadius] at hmult
    let j₁ : Fin (Fintype.card (unifiedIndex H)) := finCongr hcard_k.symm i
    let j₀ : Fin (Fintype.card (unifiedIndex H)) := finCongr hcard_k.symm ⟨0, by omega⟩
    have hj_ne : j₁ ≠ j₀ := fun h ↦ hi0 ((finCongr hcard_k.symm).injective h)
    have hval0 : G.adjEigenvalues j₀ = G.adjSpectralRadius := by
      rw [show G.adjEigenvalues j₀ = unifiedEigenvalues H ⟨0, by omega⟩ from
        congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH)
          ⟨0, by rw [← eIndex_def]; omega⟩, ← hρ_eq]
    have hval1 : G.adjEigenvalues j₁ = G.adjSpectralRadius := by
      rw [show G.adjEigenvalues j₁ = unifiedEigenvalues H i from
        congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH) i, hpos_eq, ← hρ_eq]
    have hsub : ({j₁, j₀} : Finset (Fin (Fintype.card (unifiedIndex H)))) ⊆
        Finset.univ.filter fun j ↦ G.adjEigenvalues j = G.adjSpectralRadius := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval0⟩
    have hge2 : 2 ≤ (Finset.univ.filter fun j ↦
        G.adjEigenvalues j = G.adjSpectralRadius).card := by
      calc 2 = ({j₁, j₀} : Finset (Fin (Fintype.card (unifiedIndex H)))).card :=
            (Finset.card_pair hj_ne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · -- `λ_i = -λ₀` contradicts `neg_adjSpectralRadius_lt_adjEigenvalues` for non-bipartite `G`
    have hlt := hconn.neg_adjSpectralRadius_lt_adjEigenvalues hnbip (finCongr hcard_k.symm i)
    have hval1 : G.adjEigenvalues (finCongr hcard_k.symm i) = unifiedEigenvalues H i :=
      congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH) i
    linarith [hρ_eq, hneg_eq, hval1, hlt]

private lemma unifiedSecondAbsEigenvalue_pos_of_connected {H : MultiHypergraph V E}
    (hH : IsSimple H) (hconn : (assocGraph H).Connected) (hk : 2 ≤ eIndex H) :
    0 < unifiedSecondAbsEigenvalue H hk := by
  classical
  have : Nonempty (unifiedIndex H) := hconn.nonempty
  set G := assocGraph H
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq (unifiedIndex H)
  have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
  have hnt : Nontrivial (unifiedIndex H) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcard_k]; omega
  have hρ_eq : G.adjSpectralRadius = unifiedEigenvalues H ⟨0, by omega⟩ := by
    rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero,
      ← adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH]
    rfl
  have hlam0_pos : 0 < unifiedEigenvalues H ⟨0, by omega⟩ := by
    obtain ⟨a⟩ := hconn.nonempty
    obtain ⟨b, hab⟩ := exists_ne a
    obtain ⟨p⟩ := hconn a b
    have hedg : ∃ u v : unifiedIndex H, G.Adj u v := by
      cases p with
      | nil => exact (hab rfl).elim
      | @cons _ c _ hadj _ => exact ⟨a, c, hadj⟩
    rcases hedg with ⟨u, v, huv⟩
    have hK2 : (⊤ : SimpleGraph (Fin 2)).adjSpectralRadius ≤ G.adjSpectralRadius :=
      SimpleGraph.Hom.adjSpectralRadius_le_of_injective
        { toFun := ![u, v]
          map_rel' := fun {i j} hij ↦ by
            fin_cases i <;> fin_cases j
            · exact (hij rfl).elim
            · exact huv
            · exact huv.symm
            · exact (hij rfl).elim }
        (fun i j h ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact (G.ne_of_adj huv h).elim
          · exact (G.ne_of_adj huv.symm h).elim
          · rfl)
    linarith [SimpleGraph.adjSpectralRadius_top_fin_two, hρ_eq]
  have hsum0 : ∑ i : Fin (eIndex H), unifiedEigenvalues H i = 0 := by
    rw [sum_unifiedEigenvalues_eq_trace, trace_unifiedMatrix_of_isLoopless ℝ hH.1]
  have hex_neg : ∃ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (eIndex H)),
      unifiedEigenvalues H i < 0 := by
    by_contra hno
    push Not at hno
    have hrest_nn :
        0 ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (eIndex H)), unifiedEigenvalues H i :=
      Finset.sum_nonneg hno
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ unifiedEigenvalues H i)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (eIndex H)))
    linarith
  obtain ⟨i, hi, hi_neg⟩ := hex_neg
  have hle : |unifiedEigenvalues H i| ≤ unifiedSecondAbsEigenvalue H hk := by
    rw [unifiedSecondAbsEigenvalue_def]
    exact Finset.le_sup' (fun t ↦ |unifiedEigenvalues H t|) hi
  have habs_pos : 0 < |unifiedEigenvalues H i| := abs_pos.mpr hi_neg.ne
  linarith

/-- **Chung's Spectral-Gap Exact-Diameter Bound (Theorem 5.2, repaired)**: for a simple hypergraph
`H` whose associated graph `assocGraph H` is connected and non-bipartite with `2 ≤ eIndex H`, let
`x` be a strictly positive unit eigenvector for `λ₁(H) = unifiedSpectralRadius H` and
`ω = min_S x_S`. Writing `μ₂ = unifiedSecondAbsEigenvalue H hk` (which satisfies `0 < μ₂ < |λ₁(H)|`
automatically), we have
`exactDiam H ≤ ⌈Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (|λ₁(H)| / μ₂)⌉`.
See `exactDiam_chung_literal_counterexample` for a zero-totalization failure of the unguarded
statement (`Part1.tex:388--393`) on a double-loop `K₂`, and
`exactDiam_le_ceil_log_chung_nonvacuity` for a joint-hypothesis witness on `K₃`. -/
theorem exactDiam_le_ceil_log_chung {H : MultiHypergraph V E} (hH : IsSimple H)
    (hconn : (assocGraph H).Connected) (hnbip : ¬ (assocGraph H).IsBipartite)
    (hk : 2 ≤ eIndex H) (x : unifiedIndex H → ℝ) (hx_pos : ∀ S, 0 < x S)
    (hx_unit : x ⬝ᵥ x = 1)
    (hx_eig : unifiedMatrix ℝ H *ᵥ x = unifiedEigenvalues H ⟨0, by omega⟩ • x)
    {μ₂ : ℝ} (hμ₂_eq : μ₂ = unifiedSecondAbsEigenvalue H hk) :
    let ω := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hconn.nonempty) x
    (exactDiam H : ℝ) ≤
      ⌈Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (|unifiedEigenvalues H ⟨0, by omega⟩| / μ₂)⌉ := by
  classical
  intro ω
  have hμ₂_pos : 0 < μ₂ :=
    hμ₂_eq ▸ unifiedSecondAbsEigenvalue_pos_of_connected hH hconn hk
  have : Nonempty (unifiedIndex H) := hconn.nonempty
  set G := assocGraph H
  set lam0 := unifiedEigenvalues H ⟨0, by omega⟩
  have hρ_eq : G.adjSpectralRadius = lam0 := by
    dsimp [lam0]
    rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero,
      ← adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH]
    rfl
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableEq (unifiedIndex H) := Classical.decEq (unifiedIndex H)
  set A := unifiedMatrix ℝ H
  have hA_eq : A = G.adjMatrix ℝ := (adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH).symm
  have hA_herm := isHermitian_unifiedMatrix_real H
  have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
  have hμ₂_lt_lam0 : μ₂ < |lam0| :=
    hμ₂_eq ▸ unifiedSecondAbsEigenvalue_lt_of_connected_not_isBipartite hH hconn hnbip hk
  have hlam0_pos : 0 < lam0 := lt_of_le_of_lt hμ₂_pos.le (by
    have hnn := G.adjSpectralRadius_nonneg
    rw [abs_of_nonneg (hρ_eq ▸ hnn)] at hμ₂_lt_lam0; exact hμ₂_lt_lam0)
  have hω_pos : 0 < ω := by
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    simpa [ω, ← hS₀] using hx_pos S₀
  have hω_sq_le : ω ^ 2 ≤ 1 / 2 := by
    have hex : ∃ S₁ S₂ : unifiedIndex H, S₁ ≠ S₂ := by
      have hcard : 2 ≤ Fintype.card (unifiedIndex H) := by rwa [Fintype.card_coe, ← eIndex_def]
      exact Fintype.exists_pair_of_one_lt_card (by omega)
    rcases hex with ⟨S₁, S₂, hne⟩
    have hω₁ : ω ≤ x S₁ := Finset.inf'_le x (Finset.mem_univ S₁)
    have hω₂ : ω ≤ x S₂ := Finset.inf'_le x (Finset.mem_univ S₂)
    have hsum : x S₁ ^ 2 + x S₂ ^ 2 ≤ 1 := by
      rw [← hx_unit, dotProduct]
      calc x S₁ ^ 2 + x S₂ ^ 2
          = ∑ S ∈ ({S₁, S₂} : Finset (unifiedIndex H)), x S * x S := by
              rw [Finset.sum_pair hne, sq, sq]
        _ ≤ ∑ S : unifiedIndex H, x S * x S :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ mul_self_nonneg _
    nlinarith only [sq_nonneg (x S₁ - ω), sq_nonneg (x S₂ - ω), hω_pos, hω₁, hω₂, hsum]
  have hnum_ge : 1 ≤ (1 - ω ^ 2) / ω ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hω_pos)]; linarith only [hω_sq_le]
  have hrat_gt : 1 < |lam0| / μ₂ := (one_lt_div hμ₂_pos).mpr hμ₂_lt_lam0
  have hlog_den_pos : 0 < Real.log (|lam0| / μ₂) := Real.log_pos hrat_gt
  have hlog_num_nn : 0 ≤ Real.log ((1 - ω ^ 2) / ω ^ 2) := Real.log_nonneg hnum_ge
  have hceil_nn : 0 ≤
      ⌈Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (|lam0| / μ₂)⌉ :=
    Int.ceil_nonneg (div_nonneg hlog_num_nn hlog_den_pos.le)
  set M : ℤ := ⌈Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (|lam0| / μ₂)⌉
  suffices hM_ge : exactDiam H ≤ M.toNat by
    have hcast : (exactDiam H : ℝ) ≤ ((M.toNat : ℤ) : ℝ) := by exact_mod_cast hM_ge
    rwa [Int.toNat_of_nonneg hceil_nn] at hcast
  rw [exactDiam_def]
  refine Finset.sup_le fun u hu ↦ Finset.sup_le fun v hv ↦ ?_
  by_cases huv : u = v; · subst huv; simp
  let Su := singletonIndex H u hu; let Sv := singletonIndex H v hv
  have hSuv : Su ≠ Sv := fun h ↦ huv <| by
    simpa [Su, Sv, coe_singletonIndex] using congrArg (fun z : unifiedIndex H ↦ z.1) h
  have h_dist_le_M : G.dist Su Sv ≤ M.toNat := by
    -- If `G.dist Su Sv ≤ M.toNat` failed, then `m := M.toNat < G.dist Su Sv` gives
    -- `(A^m) Su Sv = 0`, contradicting the eigenbasis expansion `lam0^m x_Su x_Sv > 0`
    by_contra! hgt
    have hm_lt : M.toNat < G.dist Su Sv := hgt
    have hAm_zero : (A ^ M.toNat) Su Sv = 0 := by
      rw [hA_eq, G.adjMatrix_pow_apply_eq_zero_of_lt_dist ℝ (hconn Su Sv) hm_lt]
    -- Expand `e_Su ⬝ᵥ (A^m *ᵥ e_Sv) = (A^m) Su Sv` using `hA_herm.eigenvectorBasis`
    let b := hA_herm.eigenvectorBasis
    let e : Fin (Fintype.card (unifiedIndex H)) ≃ unifiedIndex H :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    have heig_val : ∀ j : Fin (eIndex H),
        hA_herm.eigenvalues (e (finCongr hcard_k.symm j)) = unifiedEigenvalues H j := fun j ↦ by
      rw [unifiedEigenvalues_def,
        Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
      simp only [e, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
      exact congrArg hA_herm.eigenvalues₀ (Fin.ext rfl)
    let j₀ : unifiedIndex H := e (finCongr hcard_k.symm ⟨0, by omega⟩)
    have h_j₀_val : hA_herm.eigenvalues j₀ = lam0 := heig_val ⟨0, by omega⟩
    have h_j₀_span : (b j₀ : unifiedIndex H → ℝ) = x ∨
        (b j₀ : unifiedIndex H → ℝ) = -x := by
      -- Since `G.eigenvalueMultiplicity lam0 = 1`, `hA_herm.eigenvectorBasis j₀` is `±x`
      have hmult1 : G.eigenvalueMultiplicity G.adjSpectralRadius = 1 :=
        hconn.eigenvalueMultiplicity_adjSpectralRadius
      have hx_mem : x ∈ G.eigenspace G.adjSpectralRadius := by
        rw [G.mem_eigenspace_iff, ← hA_eq, hρ_eq]
        exact hx_eig
      have hbj₀_mem : (b j₀ : unifiedIndex H → ℝ) ∈ G.eigenspace G.adjSpectralRadius := by
        rw [G.mem_eigenspace_iff, ← hA_eq, hρ_eq, ← h_j₀_val]
        exact hA_herm.mulVec_eigenvectorBasis j₀
      have hfin1 : Module.finrank ℝ (G.eigenspace G.adjSpectralRadius) = 1 := by
        rw [G.finrank_eigenspace_eq_eigenvalueMultiplicity, hmult1]
      have hx_ne : x ≠ 0 := fun h0 ↦ (hx_pos Su).ne' (congrFun h0 Su)
      have hspan : Submodule.span ℝ {x} = G.eigenspace G.adjSpectralRadius := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hx_mem
        · rw [finrank_span_singleton hx_ne, hfin1]
      rw [← hspan, Submodule.mem_span_singleton] at hbj₀_mem
      rcases hbj₀_mem with ⟨c, hc⟩
      have hnorm : ‖(b j₀ : EuclideanSpace ℝ (unifiedIndex H))‖ = 1 :=
        hA_herm.eigenvectorBasis.norm_eq_one j₀
      have hsq_b : (b j₀ : unifiedIndex H → ℝ) ⬝ᵥ (b j₀ : unifiedIndex H → ℝ) = 1 := by
        have h1 : ‖(b j₀ : EuclideanSpace ℝ (unifiedIndex H))‖ ^ 2 = 1 := by
          rw [hnorm, one_pow]
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simp only [Real.norm_eq_abs, sq_abs] at h1
        rw [dotProduct]
        simp_rw [← sq]
        exact h1
      have hsq_c : c ^ 2 = 1 := by
        calc c ^ 2 = c ^ 2 * (x ⬝ᵥ x) := by rw [hx_unit, mul_one]
          _ = (c • x) ⬝ᵥ (c • x) := by
                rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
          _ = 1 := by rw [hc, hsq_b]
      rcases sq_eq_one_iff.mp hsq_c with rfl | rfl
      · left; simpa using hc.symm
      · right; simpa using hc.symm
    have h_bj₀_sq : ∀ S : unifiedIndex H, (b j₀ S) ^ 2 = x S ^ 2 := fun S ↦ by
      rcases h_j₀_span with h | h <;> have hS := congrFun h S <;> simp [hS, sq]
    have h_bj₀_prod : (b j₀ Su) * (b j₀ Sv) = x Su * x Sv := by
      rcases h_j₀_span with h | h <;>
        have hu := congrFun h Su <;> have hv := congrFun h Sv <;>
        simp [hu, hv, mul_neg, neg_mul]
    let ev : EuclideanSpace ℝ (unifiedIndex H) := WithLp.toLp 2 (Pi.single Sv 1)
    have h_single : (Pi.single Sv (1 : ℝ) : unifiedIndex H → ℝ) =
        ∑ j : unifiedIndex H, (b j Sv) • (b j : unifiedIndex H → ℝ) := by
      change ev.ofLp = _
      rw [← b.sum_repr' ev, WithLp.ofLp_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [WithLp.ofLp_smul]
      simp [ev, PiLp.inner_apply]
    have hpow_vec : ∀ (m : ℕ) (j : unifiedIndex H),
        (A ^ m) *ᵥ (b j : unifiedIndex H → ℝ) = (hA_herm.eigenvalues j) ^ m • (b j : _ → ℝ) := by
      intro m j
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul,
          hA_herm.mulVec_eigenvectorBasis j, smul_smul, pow_succ',
          mul_comm _ (hA_herm.eigenvalues j)]
    have h_spec : (A ^ M.toNat) Su Sv =
        ∑ j : unifiedIndex H, (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv) := by
      calc (A ^ M.toNat) Su Sv
          = ((A ^ M.toNat) *ᵥ Pi.single Sv (1 : ℝ)) Su := by simp
        _ = ((A ^ M.toNat) *ᵥ ∑ j : unifiedIndex H, (b j Sv) • (b j : unifiedIndex H → ℝ)) Su := by
              rw [h_single]
        _ = (∑ j : unifiedIndex H,
              (b j Sv) • ((A ^ M.toNat) *ᵥ (b j : unifiedIndex H → ℝ))) Su := by
              simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ j : unifiedIndex H, (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv) := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpow_vec]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
    rw [h_spec, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_j₀_val, h_bj₀_prod] at hAm_zero
    have h_lead : lam0 ^ M.toNat * (x Su * x Sv) =
        -(∑ j ∈ Finset.univ.erase j₀,
          (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) := by
      linarith
    have h_le_abs : lam0 ^ M.toNat * (x Su * x Sv) ≤
        ∑ j ∈ Finset.univ.erase j₀,
          |hA_herm.eigenvalues j| ^ M.toNat * (|b j Su| * |b j Sv|) := by
      rw [h_lead]
      calc -(∑ j ∈ Finset.univ.erase j₀,
              (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv))
          ≤ |∑ j ∈ Finset.univ.erase j₀,
              (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)| := neg_le_abs _
        _ ≤ ∑ j ∈ Finset.univ.erase j₀,
              |(hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase j₀,
              |hA_herm.eigenvalues j| ^ M.toNat * (|b j Su| * |b j Sv|) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, abs_mul, abs_pow]
    have h_eig_le_μ₂ : ∀ j ∈ Finset.univ.erase j₀, |hA_herm.eigenvalues j| ≤ μ₂ := by
      intro j hj
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      let i : Fin (eIndex H) := (finCongr hcard_k.symm).symm (e.symm j)
      have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hj_ne <| by
        have h1 := congrArg (fun idx : Fin (eIndex H) ↦ e (finCongr hcard_k.symm idx)) h
        simpa [i, j₀] using h1
      have hval : hA_herm.eigenvalues j = unifiedEigenvalues H i := by
        simpa [i] using heig_val i
      rw [hval, hμ₂_eq, unifiedSecondAbsEigenvalue_def]
      exact Finset.le_sup' (fun t ↦ |unifiedEigenvalues H t|)
        (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩)
    have h_sum_b_sq : ∀ S : unifiedIndex H,
        ∑ j : unifiedIndex H, (b j S) ^ 2 = 1 := fun S ↦ by
      let evS : EuclideanSpace ℝ (unifiedIndex H) := WithLp.toLp 2 (Pi.single S 1)
      have h_norm := b.sum_sq_norm_inner_right evS
      have hnormS : ‖evS‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [evS, Pi.single_apply, Finset.sum_ite_eq']
      rw [hnormS] at h_norm
      rw [← h_norm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [evS, PiLp.inner_apply, Finset.sum_ite_eq']
    have h_tail_sq : ∀ S : unifiedIndex H,
        ∑ j ∈ Finset.univ.erase j₀, (b j S) ^ 2 = 1 - x S ^ 2 := fun S ↦ by
      have h1 := h_sum_b_sq S
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_bj₀_sq S] at h1
      linarith
    have h1_sub_Su : 0 ≤ 1 - x Su ^ 2 := by
      have hsq : x Su ^ 2 ≤ 1 := by
        have h1 := h_sum_b_sq Su
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_bj₀_sq Su] at h1
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, (b j Su) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      linarith
    have h1_sub_Sv : 0 ≤ 1 - x Sv ^ 2 := by
      have hsq : x Sv ^ 2 ≤ 1 := by
        have h1 := h_sum_b_sq Sv
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_bj₀_sq Sv] at h1
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, (b j Sv) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      linarith
    have hxSu_ge : ω ≤ x Su := Finset.inf'_le x (Finset.mem_univ Su)
    have hxSv_ge : ω ≤ x Sv := Finset.inf'_le x (Finset.mem_univ Sv)
    have h_term_nn : ∀ j ∈ Finset.univ.erase j₀,
        0 ≤ μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) +
          2 * ((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) := by
      intro j hj
      have hpow_le : |(hA_herm.eigenvalues j) ^ M.toNat| ≤ μ₂ ^ M.toNat := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_eig_le_μ₂ j hj) _
      have hmul_le : -((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) ≤
          μ₂ ^ M.toNat * (|b j Su| * |b j Sv|) := by
        calc -((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv))
            ≤ |(hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)| := neg_le_abs _
          _ = |(hA_herm.eigenvalues j) ^ M.toNat| * (|b j Su| * |b j Sv|) := by
                rw [abs_mul, abs_mul]
          _ ≤ μ₂ ^ M.toNat * (|b j Su| * |b j Sv|) :=
                mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h_amgm : 2 * (|b j Su| * |b j Sv|) ≤ (b j Su) ^ 2 + (b j Sv) ^ 2 := by
        nlinarith [sq_nonneg (|b j Su| - |b j Sv|), sq_abs (b j Su), sq_abs (b j Sv)]
      have h_mul2 : 2 * (μ₂ ^ M.toNat * (|b j Su| * |b j Sv|)) ≤
          μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) := by
        calc 2 * (μ₂ ^ M.toNat * (|b j Su| * |b j Sv|))
            = μ₂ ^ M.toNat * (2 * (|b j Su| * |b j Sv|)) := by ring
          _ ≤ μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) :=
                mul_le_mul_of_nonneg_left h_amgm (pow_nonneg hμ₂_pos.le _)
      linarith
    have h_sum_eq :
        (∑ j ∈ Finset.univ.erase j₀,
          (μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) +
            2 * ((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)))) =
          μ₂ ^ M.toNat * ((1 - x Su ^ 2) + (1 - x Sv ^ 2)) -
            2 * (lam0 ^ M.toNat * (x Su * x Sv)) := by
      have h_lead' :
          (∑ j ∈ Finset.univ.erase j₀,
            (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) =
            -(lam0 ^ M.toNat * (x Su * x Sv)) := by linarith only [h_lead]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        h_tail_sq Su, h_tail_sq Sv, ← Finset.mul_sum, h_lead']
      ring
    have h_sum_nn : 0 ≤
        μ₂ ^ M.toNat * ((1 - x Su ^ 2) + (1 - x Sv ^ 2)) -
          2 * (lam0 ^ M.toNat * (x Su * x Sv)) :=
      h_sum_eq ▸ Finset.sum_nonneg h_term_nn
    -- Also `(lam0 / μ₂) ^ M.toNat ≥ (1 - ω ^ 2) / ω ^ 2`, i.e.,
    -- `μ₂ ^ M.toNat * (1 - ω ^ 2) ≤ lam0 ^ M.toNat * ω ^ 2`:
    have h_ceil_ge :
        Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (lam0 / μ₂) ≤ (M.toNat : ℝ) := by
      have hM_le : Real.log ((1 - ω ^ 2) / ω ^ 2) / Real.log (|lam0| / μ₂) ≤ (M : ℝ) :=
        Int.le_ceil _
      rw [abs_of_pos hlam0_pos] at hM_le
      rwa [← Int.cast_natCast M.toNat, Int.toNat_of_nonneg hceil_nn]
    have h_pow_ge : (1 - ω ^ 2) / ω ^ 2 ≤ (lam0 / μ₂) ^ M.toNat := by
      have h1 : Real.log ((1 - ω ^ 2) / ω ^ 2) ≤ (M.toNat : ℝ) * Real.log (lam0 / μ₂) :=
        (div_le_iff₀ (by rwa [abs_of_pos hlam0_pos] at hlog_den_pos)).mp h_ceil_ge
      rw [← Real.log_pow] at h1
      exact (Real.log_le_log_iff (by positivity)
        (pow_pos (div_pos hlam0_pos hμ₂_pos) _)).mp h1
    have h_mul_pow : μ₂ ^ M.toNat * (1 - ω ^ 2) ≤ lam0 ^ M.toNat * ω ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hω_pos) (pow_pos hμ₂_pos _)] at h_pow_ge
      linarith only [h_pow_ge]
    have h_upper :
        μ₂ ^ M.toNat * ((1 - x Su ^ 2) + (1 - x Sv ^ 2)) -
          2 * (lam0 ^ M.toNat * (x Su * x Sv)) ≤
          2 * (μ₂ ^ M.toNat * (1 - ω ^ 2) - lam0 ^ M.toNat * ω ^ 2) := by
      have h_xu : 1 - x Su ^ 2 ≤ 1 - ω ^ 2 := by nlinarith only [hxSu_ge, hω_pos]
      have h_xv : 1 - x Sv ^ 2 ≤ 1 - ω ^ 2 := by nlinarith only [hxSv_ge, hω_pos]
      have h_prod : ω ^ 2 ≤ x Su * x Sv := by nlinarith only [hxSu_ge, hxSv_ge, hω_pos]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add h_xu h_xv) (pow_nonneg hμ₂_pos.le M.toNat)
      have h2 := mul_le_mul_of_nonneg_left h_prod (pow_nonneg hlam0_pos.le M.toNat)
      linarith only [h1, h2]
    have h_zero_diff :
        μ₂ ^ M.toNat * ((1 - x Su ^ 2) + (1 - x Sv ^ 2)) -
          2 * (lam0 ^ M.toNat * (x Su * x Sv)) = 0 := by
      linarith only [h_sum_nn, h_upper, h_mul_pow]
    have hx_eq_Su : x Su = ω := by
      by_contra hne
      have hlt : ω < x Su := lt_of_le_of_ne hxSu_ge (Ne.symm hne)
      have h_xu : 1 - x Su ^ 2 < 1 - ω ^ 2 := by nlinarith only [hlt, hω_pos]
      have h_xv : 1 - x Sv ^ 2 ≤ 1 - ω ^ 2 := by nlinarith only [hxSv_ge, hω_pos]
      have h_prod : ω ^ 2 < x Su * x Sv := by nlinarith only [hlt, hxSv_ge, hω_pos]
      have h_pos_lam : 0 < lam0 ^ M.toNat := pow_pos hlam0_pos M.toNat
      have h1 := mul_le_mul_of_nonneg_left (add_le_add h_xu.le h_xv) (pow_nonneg hμ₂_pos.le M.toNat)
      have h2 := mul_lt_mul_of_pos_left h_prod h_pos_lam
      linarith only [h_sum_nn, h_mul_pow, h1, h2]
    have hx_eq_Sv : x Sv = ω := by
      by_contra hne
      have hlt : ω < x Sv := lt_of_le_of_ne hxSv_ge (Ne.symm hne)
      have h_prod : ω ^ 2 < x Su * x Sv := by nlinarith only [hxSu_ge, hlt, hω_pos]
      have h_pos_lam : 0 < lam0 ^ M.toNat := pow_pos hlam0_pos M.toNat
      have h_xu : 1 - x Su ^ 2 ≤ 1 - ω ^ 2 := by nlinarith only [hxSu_ge, hω_pos]
      have h_xv : 1 - x Sv ^ 2 < 1 - ω ^ 2 := by nlinarith only [hlt, hω_pos]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add h_xu h_xv.le) (pow_nonneg hμ₂_pos.le M.toNat)
      have h2 := mul_lt_mul_of_pos_left h_prod h_pos_lam
      linarith only [h_sum_nn, h_mul_pow, h1, h2]
    have h_pow_eq : μ₂ ^ M.toNat * (1 - ω ^ 2) = lam0 ^ M.toNat * ω ^ 2 := by
      rw [hx_eq_Su, hx_eq_Sv] at h_zero_diff
      linarith only [h_zero_diff]
    -- Since `¬ G.IsBipartite`, `G` contains an odd cycle, so `3 ≤ Fintype.card (unifiedIndex H)`,
    -- hence `ω ^ 2 ≤ 1 / 3` and `1 - ω ^ 2 > ω ^ 2`, which forces `1 ≤ M.toNat`.
    have hcard_ge3 : 3 ≤ Fintype.card (unifiedIndex H) := by
      by_contra hlt3
      have hc2 : Fintype.card (unifiedIndex H) ≤ 2 := by omega
      have hbip : G.IsBipartite := by
        refine ⟨SimpleGraph.Coloring.mk
          (fun v ↦ ⟨(Fintype.equivFin (unifiedIndex H) v).1 % 2, Nat.mod_lt _ (by decide)⟩)
          fun {u v} huv ↦ ?_⟩
        have hne := G.ne_of_adj huv
        have h01 : ∀ w : unifiedIndex H, (Fintype.equivFin (unifiedIndex H) w).1 < 2 :=
          fun w ↦ lt_of_lt_of_le (Fintype.equivFin (unifiedIndex H) w).isLt hc2
        have hfin_ne : (Fintype.equivFin (unifiedIndex H) u).1 ≠
            (Fintype.equivFin (unifiedIndex H) v).1 := fun heq ↦
          hne ((Fintype.equivFin (unifiedIndex H)).injective (Fin.ext heq))
        have ha := h01 u; have hb := h01 v
        exact Fin.ne_of_val_ne (show (Fintype.equivFin (unifiedIndex H) u).1 % 2 ≠
          (Fintype.equivFin (unifiedIndex H) v).1 % 2 by omega)
      exact hnbip hbip
    have hω_sq_le_third : ω ^ 2 ≤ 1 / 3 := by
      have hex3 : ∃ a b c : unifiedIndex H, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        have h1 : ∃ a b : unifiedIndex H, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
        rcases h1 with ⟨a, b, hab⟩
        have hne_set : ({a, b} : Finset (unifiedIndex H)) ≠ Finset.univ := fun h ↦ by
          have := congrArg Finset.card h
          rw [Finset.card_pair hab, Finset.card_univ] at this
          omega
        obtain ⟨c, _, hc⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne_set)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2⟩
      rcases hex3 with ⟨a, b', c, hab, hac, hbc⟩
      have ha : ω ≤ x a := Finset.inf'_le x (Finset.mem_univ a)
      have hb' : ω ≤ x b' := Finset.inf'_le x (Finset.mem_univ b')
      have hc : ω ≤ x c := Finset.inf'_le x (Finset.mem_univ c)
      have hsum3 : x a ^ 2 + x b' ^ 2 + x c ^ 2 ≤ 1 := by
        rw [← hx_unit, dotProduct]
        have hsub : ({a, b', c} : Finset (unifiedIndex H)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard3 : ∑ S ∈ ({a, b', c} : Finset (unifiedIndex H)), x S * x S =
            x a ^ 2 + x b' ^ 2 + x c ^ 2 := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
            Finset.sum_singleton]
          ring
        rw [← hcard3]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_self_nonneg _
      nlinarith only [sq_nonneg (x a - ω), sq_nonneg (x b' - ω), sq_nonneg (x c - ω), hω_pos,
        ha, hb', hc, hsum3]
    have hM_ge1 : 1 ≤ M.toNat := by
      by_contra hM0
      have hM0' : M.toNat = 0 := by omega
      rw [hM0', pow_zero, pow_zero] at h_pow_eq
      linarith only [h_pow_eq, hω_sq_le_third, hω_pos]
    -- Every term in `h_sum_eq` vanishes!
    have h_all_zero : ∀ j ∈ Finset.univ.erase j₀,
        μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) +
          2 * ((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) = 0 := by
      have hsum0 : (∑ j ∈ Finset.univ.erase j₀,
          (μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) +
            2 * ((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)))) = 0 := by
        rw [h_sum_eq, h_zero_diff]
      exact fun j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg h_term_nn).mp hsum0 j hj
    -- Hence for every `j ≠ j₀`, `|b j Su| = |b j Sv|`, and whenever `b j Su ≠ 0`,
    -- `|(hA_herm.eigenvalues j)| = μ₂` and `(hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)
    -- = - (μ₂ ^ M.toNat) * (b j Su) ^ 2`:
    have h_term_char : ∀ j ∈ Finset.univ.erase j₀,
        |b j Su| = |b j Sv| ∧
          (hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv) =
            -(μ₂ ^ M.toNat * (b j Su) ^ 2) := by
      intro j hj
      have h0 := h_all_zero j hj
      have hpow_le : |(hA_herm.eigenvalues j) ^ M.toNat| ≤ μ₂ ^ M.toNat := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_eig_le_μ₂ j hj) _
      have hmul_le : -((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)) ≤
          μ₂ ^ M.toNat * (|b j Su| * |b j Sv|) := by
        calc -((hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv))
            ≤ |(hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)| := neg_le_abs _
          _ = |(hA_herm.eigenvalues j) ^ M.toNat| * (|b j Su| * |b j Sv|) := by
                rw [abs_mul, abs_mul]
          _ ≤ μ₂ ^ M.toNat * (|b j Su| * |b j Sv|) :=
                mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h_sq_diff : μ₂ ^ M.toNat * (|b j Su| - |b j Sv|) ^ 2 = 0 := by
        have h_eq1 : μ₂ ^ M.toNat * (|b j Su| - |b j Sv|) ^ 2 =
            μ₂ ^ M.toNat * ((b j Su) ^ 2 + (b j Sv) ^ 2) -
              2 * (μ₂ ^ M.toNat * (|b j Su| * |b j Sv|)) := by
          rw [sub_sq, sq_abs, sq_abs]; ring
        have h_nn : 0 ≤ μ₂ ^ M.toNat * (|b j Su| - |b j Sv|) ^ 2 :=
          mul_nonneg (pow_nonneg hμ₂_pos.le M.toNat) (sq_nonneg _)
        linarith only [h0, hmul_le, h_eq1, h_nn]
      have h_abs_eq : |b j Su| = |b j Sv| := by
        have h1 := mul_eq_zero.mp h_sq_diff
        have hpos : μ₂ ^ M.toNat ≠ 0 := (pow_pos hμ₂_pos M.toNat).ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h1.resolve_left hpos))
      refine ⟨h_abs_eq, ?_⟩
      have h_sq_eq : (b j Sv) ^ 2 = (b j Su) ^ 2 := by
        rw [← sq_abs (b j Sv), ← h_abs_eq, sq_abs]
      rw [h_sq_eq] at h0
      linarith only [h0]
    -- Now separate `j ∈ erase j₀` into `λ_j = +μ₂` and `λ_j = -μ₂` (for `b j Su ≠ 0`):
    have h_val_sq : ∀ j ∈ Finset.univ.erase j₀, b j Su ≠ 0 →
        |hA_herm.eigenvalues j| = μ₂ := by
      intro j hj hbj
      have h1 := (h_term_char j hj).2
      have h_ab : |b j Sv| = |b j Su| := (h_term_char j hj).1.symm
      have hpow_le : |(hA_herm.eigenvalues j) ^ M.toNat| ≤ μ₂ ^ M.toNat := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_eig_le_μ₂ j hj) _
      have h_abs1 : |(hA_herm.eigenvalues j) ^ M.toNat| * |b j Su| ^ 2 =
          μ₂ ^ M.toNat * (b j Su) ^ 2 := by
        calc |(hA_herm.eigenvalues j) ^ M.toNat| * |b j Su| ^ 2
            = |(hA_herm.eigenvalues j) ^ M.toNat| * (|b j Su| * |b j Sv|) := by
                rw [h_ab, sq]
          _ = |(hA_herm.eigenvalues j) ^ M.toNat * (b j Su * b j Sv)| := by
                rw [abs_mul, abs_mul]
          _ = |-(μ₂ ^ M.toNat * (b j Su) ^ 2)| := congrArg abs h1
          _ = μ₂ ^ M.toNat * (b j Su) ^ 2 := by
                rw [abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg hμ₂_pos.le _) (sq_nonneg _))]
      rw [sq_abs] at h_abs1
      have hpow_eq : |(hA_herm.eigenvalues j) ^ M.toNat| = μ₂ ^ M.toNat :=
        mul_right_cancel₀ (pow_ne_zero 2 hbj) h_abs1
      rw [abs_pow] at hpow_eq
      exact (pow_left_inj₀ (abs_nonneg _) hμ₂_pos.le (by omega : M.toNat ≠ 0)).mp hpow_eq
    have h_sign : ∀ j ∈ Finset.univ.erase j₀,
        (hA_herm.eigenvalues j = μ₂ → b j Su * b j Sv = -(b j Su) ^ 2) ∧
        (hA_herm.eigenvalues j = -μ₂ →
          b j Su * b j Sv = if Even M.toNat then -(b j Su) ^ 2 else (b j Su) ^ 2) := by
      intro j hj
      have h1 := (h_term_char j hj).2
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · rw [hpos] at h1
        exact mul_left_cancel₀ (pow_pos hμ₂_pos M.toNat).ne' (by linarith only [h1])
      · rw [hneg, neg_pow] at h1
        split_ifs with heven
        · rw [heven.neg_one_pow, one_mul] at h1
          exact mul_left_cancel₀ (pow_pos hμ₂_pos M.toNat).ne' (by linarith only [h1])
        · have hodd : Odd M.toNat := Nat.not_even_iff_odd.mp heven
          rw [hodd.neg_one_pow, neg_one_mul] at h1
          exact mul_left_cancel₀ (pow_pos hμ₂_pos M.toNat).ne' (by linarith only [h1])
    -- Also `∑ j : unifiedIndex H, b j Su * b j Sv = 0` since `Su ≠ Sv` (`I_{Su Sv} = 0`):
    have h_orth_Su_Sv : ∑ j : unifiedIndex H, b j Su * b j Sv = 0 := by
      have h0 : (A ^ 0) Su Sv = 0 := by simp [hSuv]
      have hpow0 : ∀ j : unifiedIndex H,
          (A ^ 0) *ᵥ (b j : unifiedIndex H → ℝ) = (hA_herm.eigenvalues j) ^ 0 • (b j : _ → ℝ) :=
        fun j ↦ by simp
      have hspec0 : (A ^ 0) Su Sv = ∑ j : unifiedIndex H, b j Su * b j Sv := by
        calc (A ^ 0) Su Sv = ((A ^ 0) *ᵥ Pi.single Sv (1 : ℝ)) Su := by simp
          _ = ((A ^ 0) *ᵥ ∑ j : unifiedIndex H, (b j Sv) • (b j : unifiedIndex H → ℝ)) Su := by
                rw [h_single]
          _ = (∑ j : unifiedIndex H, (b j Sv) • (b j : unifiedIndex H → ℝ)) Su := by simp
          _ = ∑ j : unifiedIndex H, b j Su * b j Sv := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      linarith
    have h_tail_orth : ∑ j ∈ Finset.univ.erase j₀, b j Su * b j Sv = - ω ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_bj₀_prod, hx_eq_Su,
        hx_eq_Sv] at h_orth_Su_Sv
      linarith
    -- Check `M.toNat` even vs odd!
    by_cases heven : Even M.toNat
    · -- When `M.toNat` is even, `b j Su * b j Sv = -(b j Su)^2` for ALL `j ≠ j₀`!
      have h_all_neg : ∑ j ∈ Finset.univ.erase j₀, b j Su * b j Sv = -(1 - ω ^ 2) := by
        rw [← hx_eq_Su, ← h_tail_sq Su, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hbj : b j Su = 0
        · simp [hbj]
        · rcases abs_eq hμ₂_pos.le |>.mp (h_val_sq j hj hbj) with hpos | hneg
          · exact (h_sign j hj).1 hpos
          · simpa [heven] using (h_sign j hj).2 hneg
      linarith
    · -- When `M.toNat` is odd and `1 ≤ M.toNat`, `(A ^ 1) Su Sv = 0` also holds
      have h1_lt : 1 < G.dist Su Sv := lt_of_le_of_lt hM_ge1 hm_lt
      have hA1_zero : (A ^ 1) Su Sv = 0 := by
        rw [hA_eq, G.adjMatrix_pow_apply_eq_zero_of_lt_dist ℝ (hconn Su Sv) h1_lt]
      have hA1_zero' : (A ^ 1) Su Sv = 0 := hA1_zero
      have hspec1 : (A ^ 1) Su Sv =
          ∑ j : unifiedIndex H, (hA_herm.eigenvalues j) * (b j Su * b j Sv) := by
        calc (A ^ 1) Su Sv = ((A ^ 1) *ᵥ Pi.single Sv (1 : ℝ)) Su := by simp
          _ = ((A ^ 1) *ᵥ ∑ j : unifiedIndex H, (b j Sv) • (b j : unifiedIndex H → ℝ)) Su := by
                rw [h_single]
          _ = (∑ j : unifiedIndex H, (b j Sv) • ((A ^ 1) *ᵥ (b j : unifiedIndex H → ℝ))) Su := by
                simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
          _ = ∑ j : unifiedIndex H, (hA_herm.eigenvalues j) * (b j Su * b j Sv) := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hpow_vec 1 j, pow_one, Pi.smul_apply, smul_eq_mul]
                ring
      rw [hspec1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), h_j₀_val, h_bj₀_prod,
        hx_eq_Su, hx_eq_Sv] at hA1_zero
      have h_odd_sum :
          ∑ j ∈ Finset.univ.erase j₀, hA_herm.eigenvalues j * (b j Su * b j Sv) =
            -(μ₂ * (1 - ω ^ 2)) := by
        rw [← hx_eq_Su, ← h_tail_sq Su, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hbj : b j Su = 0
        · simp [hbj]
        · rcases abs_eq hμ₂_pos.le |>.mp (h_val_sq j hj hbj) with hpos | hneg
          · rw [hpos, (h_sign j hj).1 hpos]; ring
          · have h2 := (h_sign j hj).2 hneg
            rw [ite_eq_right_iff.mpr fun h ↦ (heven h).elim] at h2
            rw [hneg, h2]; ring
      -- Hence `lam0 * ω ^ 2 = μ₂ * (1 - ω ^ 2)`, forcing `M.toNat = 1`
      have h_m1_eq : μ₂ * (1 - ω ^ 2) = lam0 * ω ^ 2 := by linarith
      have h_M1 : M.toNat = 1 := by
        have hrat1 : lam0 / μ₂ = (1 - ω ^ 2) / ω ^ 2 := by
          rw [div_eq_div_iff hμ₂_pos.ne' (sq_pos_of_pos hω_pos).ne']
          linarith
        have hpow_eq' : (lam0 / μ₂) ^ M.toNat = (lam0 / μ₂) ^ 1 := by
          calc (lam0 / μ₂) ^ M.toNat
              = lam0 ^ M.toNat / μ₂ ^ M.toNat := div_pow _ _ _
            _ = (1 - ω ^ 2) / ω ^ 2 := by
                rw [div_eq_div_iff (pow_ne_zero _ hμ₂_pos.ne') (sq_pos_of_pos hω_pos).ne']
                linarith [h_pow_eq]
            _ = (lam0 / μ₂) ^ 1 := by rw [pow_one, hrat1]
        have hrat_gt' : 1 < lam0 / μ₂ := by rwa [abs_of_pos hlam0_pos] at hrat_gt
        have hinj := pow_right_strictMono₀ hrat_gt'
        exact hinj.injective hpow_eq'
      -- Since `M.toNat = 1`, `b j Sv = -b j Su` when `λ_j = μ₂` and `b j Sv = b j Su` when
      -- `λ_j = -μ₂`. Thus `A *ᵥ (e_Su - e_Sv) = μ₂ • (e_Su - e_Sv)`.
      -- Evaluating at `Su` gives `A Su Su - A Su Sv = μ₂ * 1`, i.e. `0 = μ₂ > 0`, contradiction.
      have h_diff_eig :
          ∀ j : unifiedIndex H,
            (hA_herm.eigenvalues j - μ₂) * (b j Su - b j Sv) = 0 := by
        intro j
        by_cases hj0 : j = j₀
        · subst hj0
          have hbe : b j₀ Su = b j₀ Sv := by
            rcases h_j₀_span with h | h <;>
              have hu := congrFun h Su <;> have hv := congrFun h Sv <;>
              simp [hu, hv, hx_eq_Su, hx_eq_Sv]
          simp [hbe]
        · have hj : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
          by_cases hbj : b j Su = 0
          · have hbv : b j Sv = 0 :=
              abs_eq_zero.mp ((h_term_char j hj).1.symm.trans (abs_eq_zero.mpr hbj))
            simp [hbj, hbv]
          · rcases abs_eq hμ₂_pos.le |>.mp (h_val_sq j hj hbj) with hpos | hneg
            · simp [hpos]
            · have h2 := (h_sign j hj).2 hneg
              rw [ite_eq_right_iff.mpr fun h ↦ (heven h).elim] at h2
              have hbv : b j Sv = b j Su := by
                have h3 : b j Su * b j Sv = b j Su * b j Su := by linarith [sq (b j Su)]
                exact mul_left_cancel₀ hbj h3
              simp [hbv]
      let eu : unifiedIndex H → ℝ := Pi.single Su 1
      let ev' : unifiedIndex H → ℝ := Pi.single Sv 1
      have h_single_u : eu = ∑ j : unifiedIndex H, (b j Su) • (b j : unifiedIndex H → ℝ) := by
        let evU : EuclideanSpace ℝ (unifiedIndex H) := WithLp.toLp 2 eu
        change evU.ofLp = _
        rw [← b.sum_repr' evU, WithLp.ofLp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul]; simp [evU, eu, PiLp.inner_apply]
      have h_eval_u : (A *ᵥ (eu - ev')) Su = μ₂ * ((eu - ev') Su) := by
        have hLHS : (A *ᵥ (eu - ev')) Su =
            ∑ j : unifiedIndex H, hA_herm.eigenvalues j * (b j Su - b j Sv) * b j Su := by
          rw [Matrix.mulVec_sub, h_single_u]
          change (A *ᵥ ∑ j : unifiedIndex H, b j Su • (b j : unifiedIndex H → ℝ) -
              A *ᵥ Pi.single Sv 1) Su = _
          rw [h_single, Matrix.mulVec_sum, Matrix.mulVec_sum]
          simp only [Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj1 : A *ᵥ (b j : unifiedIndex H → ℝ) =
              hA_herm.eigenvalues j • (b j : unifiedIndex H → ℝ) := by
            simpa [pow_one] using hpow_vec 1 j
          rw [hj1, Pi.smul_apply, smul_eq_mul]
          ring
        have hRHS : μ₂ * ((eu - ev') Su) =
            ∑ j : unifiedIndex H, μ₂ * (b j Su - b j Sv) * b j Su := by
          have h_sub : (eu - ev') Su = ∑ j : unifiedIndex H, (b j Su - b j Sv) * b j Su := by
            conv_lhs => rw [Pi.sub_apply, h_single_u]
            change (∑ j : unifiedIndex H, b j Su • (b j : unifiedIndex H → ℝ)) Su -
                (Pi.single Sv (1 : ℝ) : unifiedIndex H → ℝ) Su = _
            rw [h_single]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
          rw [h_sub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        rw [hLHS, hRHS, ← sub_eq_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        calc hA_herm.eigenvalues j * (b j Su - b j Sv) * b j Su - μ₂ * (b j Su - b j Sv) * b j Su
            = (hA_herm.eigenvalues j - μ₂) * (b j Su - b j Sv) * b j Su := by ring
          _ = 0 := by rw [h_diff_eig j, zero_mul]
      have hA_Su_Su : A Su Su = 0 := by
        rw [hA_eq, SimpleGraph.adjMatrix_apply,
          ite_eq_right_iff.mpr fun h ↦ (G.loopless.irrefl Su h).elim]
      have hA_Su_Sv : A Su Sv = 0 := by
        simpa [pow_one] using hA1_zero'
      have hLHS0 : (A *ᵥ (eu - ev')) Su = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        simp only [eu, ev', Matrix.mulVec_single_one, Matrix.col_apply, hA_Su_Su, hA_Su_Sv,
          sub_zero]
      have hRHS_pos : μ₂ * ((eu - ev') Su) = μ₂ := by
        simp [eu, ev', hSuv.symm]
      linarith
  have hed_le : exactDist H u v ≤ (G.dist Su Sv : ℕ∞) := by
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist Su Sv
    let w := assocWalkToExactWalk p
    have hw_path : w.IsExactPath := by
      rwa [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
    rw [← hp_len, ← exactWalkToAssocWalk_assocWalkToExactWalk p,
      length_exactWalkToAssocWalk (assocWalkToExactWalk p)]
    exact exactDist_le_of_exactPath huv w (by simp [Su, coe_singletonIndex])
      (by simp [Sv, coe_singletonIndex]) (hw_path.one_le_length_iff_ne.mpr hSuv) hw_path
  exact (ENat.toNat_le_toNat hed_le (ENat.natCast_ne_top _)).trans
    (by simpa using h_dist_le_M)

/-- **Theorem 5.2 literal counterexample (`Part1.tex`, lines 388--396)**: the unguarded statement of
Theorem 5.2 omits the simplicity, connectedness, non-bipartiteness, and Perron-positivity
hypotheses required by Chung's Theorem 2. On the loopy `2`-vertex, `5`-edge hypergraph `H` with
one `2`-edge `{0, 1}` and two loops at each vertex (`1, 2 ↦ {0}`, `3, 4 ↦ {1}`), we have
`eIndex H = 2`, `unifiedMatrix ℝ H = !![2, 1; 1, 2]`, `λ₁(H) = 3`, `μ₂ = |λ₂(H)| = 1`,
`IsExactlyConnected H`, `exactDiam H = 1`, and strictly positive denominator
`Real.log (|λ₁(H)| / μ₂) = Real.log 3 > 0`. With the strictly positive unit Perron eigenvector
`x = fun _ ↦ (Real.sqrt 2)⁻¹`, `ω = (Real.sqrt 2)⁻¹` gives `(1 - ω ^ 2) / ω ^ 2 = 1`,
`Real.log 1 = 0`, and `⌈0 / Real.log 3⌉ = 0 < 1 = exactDiam H`, refuting the literal inequality
without any division-by-zero totalization. -/
theorem exactDiam_chung_literal_counterexample :
    let H : MultiHypergraph (Fin 2) (Fin 5) :=
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun
          | (0 : Fin 5) => ({0, 1} : Finset (Fin 2))
          | 1 => {0}
          | 2 => {0}
          | 3 => {1}
          | 4 => {1}
        inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ (h (Finset.mem_univ _)).elim }
    ∃ (hk : 2 ≤ eIndex H) (x : unifiedIndex H → ℝ),
      let ω := Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr
          (by
            have hc : 2 ≤ Fintype.card (unifiedIndex H) := by
              rwa [Fintype.card_coe, ← eIndex_def]
            exact Fintype.card_pos_iff.mp (by omega))) x
      IsExactlyConnected H ∧
      (∀ S, 0 < x S) ∧ x ⬝ᵥ x = 1 ∧
      unifiedMatrix ℝ H *ᵥ x = unifiedEigenvalues H ⟨0, by omega⟩ • x ∧
      0 < unifiedSecondAbsEigenvalue H hk ∧
      unifiedSecondAbsEigenvalue H hk < |unifiedEigenvalues H ⟨0, by omega⟩| ∧
      0 < Real.log (|unifiedEigenvalues H ⟨0, by omega⟩| / unifiedSecondAbsEigenvalue H hk) ∧
      ¬ ((exactDiam H : ℝ) ≤
        ⌈Real.log ((1 - ω ^ 2) / ω ^ 2) /
          Real.log (|unifiedEigenvalues H ⟨0, by omega⟩| / unifiedSecondAbsEigenvalue H hk)⌉) := by
  intro H
  classical
  have hidx : unifiedIndex H = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
    ext S
    rw [mem_unifiedIndex_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨v, _, rfl⟩ | ⟨e, _, hSne, hSsub⟩)
      · fin_cases v <;> simp
      · fin_cases e
        · have hcard : #S = 1 := by
            have h1 : 1 ≤ #S := Finset.card_pos.mpr hSne
            have h2 : #S < #({(0 : Fin 2), 1} : Finset (Fin 2)) := Finset.card_lt_card hSsub
            have h3 : #({(0 : Fin 2), 1} : Finset (Fin 2)) = 2 := by decide
            omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
          fin_cases v <;> simp
        · exfalso
          have h1 : 1 ≤ #S := Finset.card_pos.mpr hSne
          have h2 : #S < #({(0 : Fin 2)} : Finset (Fin 2)) := Finset.card_lt_card hSsub
          rw [Finset.card_singleton] at h2; omega
        · exfalso
          have h1 : 1 ≤ #S := Finset.card_pos.mpr hSne
          have h2 : #S < #({(0 : Fin 2)} : Finset (Fin 2)) := Finset.card_lt_card hSsub
          rw [Finset.card_singleton] at h2; omega
        · exfalso
          have h1 : 1 ≤ #S := Finset.card_pos.mpr hSne
          have h2 : #S < #({(1 : Fin 2)} : Finset (Fin 2)) := Finset.card_lt_card hSsub
          rw [Finset.card_singleton] at h2; omega
        · exfalso
          have h1 : 1 ≤ #S := Finset.card_pos.mpr hSne
          have h2 : #S < #({(1 : Fin 2)} : Finset (Fin 2)) := Finset.card_lt_card hSsub
          rw [Finset.card_singleton] at h2; omega
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, Finset.mem_univ _, rfl⟩
      · exact Or.inl ⟨1, Finset.mem_univ _, rfl⟩
  have hcard_idx : eIndex H = 2 := by
    rw [eIndex_def, hidx]; decide
  have hk : 2 ≤ eIndex H := by omega
  let s0 : unifiedIndex H := singletonIndex H 0 (Finset.mem_univ 0)
  let s1 : unifiedIndex H := singletonIndex H 1 (Finset.mem_univ 1)
  have hs01 : s0 ≠ s1 := by
    intro h
    have hval := congrArg Subtype.val h
    simp only [s0, s1, coe_singletonIndex] at hval
    exact absurd hval (by decide)
  have huniv : (Finset.univ : Finset (unifiedIndex H)) = {s0, s1} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hmem : S.1 ∈ ({({(0 : Fin 2)}), {(1 : Fin 2)}} : Finset (Finset (Fin 2))) := hidx ▸ S.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · exact Or.inl (Subtype.ext (h0.trans (coe_singletonIndex H 0 (Finset.mem_univ 0)).symm))
    · exact Or.inr (Subtype.ext (h1.trans (coe_singletonIndex H 1 (Finset.mem_univ 1)).symm))
  have he_decide : ∀ S : Finset (Fin 2),
      edgeMult H S = #(Finset.univ.filter fun e : Fin 5 ↦ H.inc e = S) := fun S ↦ by
    rw [edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance]
  have hm0 : edgeMult H {0} = 2 := by rw [he_decide]; decide
  have hm1 : edgeMult H {1} = 2 := by rw [he_decide]; decide
  have hm01 : edgeMult H {0, 1} = 1 := by rw [he_decide]; decide
  have hd01 : Disjoint s0.1 s1.1 := by simp [s0, s1, coe_singletonIndex]
  have hu01 : s0.1 ∪ s1.1 = ({0, 1} : Finset (Fin 2)) := by simp [s0, s1, coe_singletonIndex]
  have hu10 : s1.1 ∪ s0.1 = ({0, 1} : Finset (Fin 2)) := by rw [Finset.union_comm, hu01]
  set A := unifiedMatrix ℝ H
  have hA00 : A s0 s0 = 2 := by
    rw [show A s0 s0 = unifiedMatrix ℝ H s0 s0 from rfl,
      unifiedMatrix_apply_diag_singleton, hm0]
    norm_num
  have hA11 : A s1 s1 = 2 := by
    rw [show A s1 s1 = unifiedMatrix ℝ H s1 s1 from rfl,
      unifiedMatrix_apply_diag_singleton, hm1]
    norm_num
  have hA01 : A s0 s1 = 1 := by
    rw [show A s0 s1 = unifiedMatrix ℝ H s0 s1 from rfl,
      unifiedMatrix_apply_of_disjoint ℝ H hd01,
      Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
    change (edgeMult H (s0.1 ∪ s1.1) : ℝ) = 1
    rw [hu01, hm01]
    norm_num
  have hA10 : A s1 s0 = 1 := by
    rw [show A s1 s0 = unifiedMatrix ℝ H s1 s0 from rfl,
      unifiedMatrix_apply_of_disjoint ℝ H hd01.symm,
      Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
    change (edgeMult H (s1.1 ∪ s0.1) : ℝ) = 1
    rw [hu10, hm01]
    norm_num
  have htr : A.trace = 4 := by
    rw [Matrix.trace]
    change ∑ S : unifiedIndex H, A S S = 4
    rw [huniv, Finset.sum_pair hs01, hA00, hA11]
    norm_num
  have htr2 : (A * A).trace = 10 := by
    rw [Matrix.trace]
    change ∑ S : unifiedIndex H, (A * A) S S = 10
    rw [huniv, Finset.sum_pair hs01, Matrix.mul_apply, Matrix.mul_apply,
      huniv, Finset.sum_pair hs01, Finset.sum_pair hs01, hA00, hA01, hA10, hA11]
    norm_num
  have hpair : (Finset.univ : Finset (Fin (eIndex H))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
    omega
  have h01_ne : (⟨0, by omega⟩ : Fin (eIndex H)) ≠ ⟨1, by omega⟩ :=
    fun h ↦ absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 1)
  have hsum1 : unifiedEigenvalues H ⟨0, by omega⟩ + unifiedEigenvalues H ⟨1, by omega⟩ = 4 := by
    have h := sum_unifiedEigenvalues_eq_trace H
    rw [hpair, Finset.sum_pair h01_ne] at h
    exact h.trans htr
  have hsum2 : (unifiedEigenvalues H ⟨0, by omega⟩) ^ 2 +
      (unifiedEigenvalues H ⟨1, by omega⟩) ^ 2 = 10 := by
    let _ := Classical.decEq (unifiedIndex H)
    have h : ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ 2 = (A ^ 2).trace :=
      sum_sq_unifiedEigenvalues_eq_trace_sq H
    rw [sq, hpair, Finset.sum_pair h01_ne] at h
    exact h.trans htr2
  have hle_eig : unifiedEigenvalues H ⟨1, by omega⟩ ≤ unifiedEigenvalues H ⟨0, by omega⟩ :=
    unifiedEigenvalues_antitone H (by simp [Fin.le_def])
  have hdiff_sq :
      (unifiedEigenvalues H ⟨0, by omega⟩ - unifiedEigenvalues H ⟨1, by omega⟩) ^ 2 = 4 := by
    nlinarith
  have hdiff : unifiedEigenvalues H ⟨0, by omega⟩ - unifiedEigenvalues H ⟨1, by omega⟩ = 2 := by
    nlinarith
  have hlam0 : unifiedEigenvalues H ⟨0, by omega⟩ = 3 := by linarith
  have hlam1 : unifiedEigenvalues H ⟨1, by omega⟩ = 1 := by linarith
  have hμ₂_eq : unifiedSecondAbsEigenvalue H hk = 1 := by
    rw [unifiedSecondAbsEigenvalue_def]
    have herase : (Finset.univ.erase (⟨0, by omega⟩ : Fin (eIndex H))) = {⟨1, by omega⟩} := by
      ext ⟨m, hm⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton,
        Fin.mk.injEq, ne_eq]
      omega
    simp [herase, hlam1]
  have hadj01 : (assocGraph H).Adj s0 s1 := by
    rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq (Fin 2)) inferInstance]
    refine ⟨s0.2, s1.2, hd01, ?_⟩
    rw [hu01, hm01]
  have hexconn : IsExactlyConnected H := by
    intro u _ v _ huv
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · let w : ExactWalk H s0 s1 :=
        assocWalkToExactWalk (SimpleGraph.Walk.cons hadj01 SimpleGraph.Walk.nil)
      have hw : w.IsExactPath := by
        rw [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
        exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact hs01)
      have hlen : w.length = 1 := by
        rw [← length_exactWalkToAssocWalk, exactWalkToAssocWalk_assocWalkToExactWalk]; rfl
      exact ⟨s0, s1, w, by simp [s0, coe_singletonIndex], by simp [s1, coe_singletonIndex],
        by omega, hw⟩
    · let w : ExactWalk H s1 s0 :=
        assocWalkToExactWalk (SimpleGraph.Walk.cons hadj01.symm SimpleGraph.Walk.nil)
      have hw : w.IsExactPath := by
        rw [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
        exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact hs01.symm)
      have hlen : w.length = 1 := by
        rw [← length_exactWalkToAssocWalk, exactWalkToAssocWalk_assocWalkToExactWalk]; rfl
      exact ⟨s1, s0, w, by simp [s1, coe_singletonIndex], by simp [s0, coe_singletonIndex],
        by omega, hw⟩
    · exact (huv rfl).elim
  refine ⟨hk, fun _ ↦ (Real.sqrt 2)⁻¹, hexconn, fun _ ↦ by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct, huniv, Finset.sum_pair hs01]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [hsq]; norm_num
  · ext S
    rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_pair hs01, Pi.smul_apply, smul_eq_mul, hlam0]
    have hS : S = s0 ∨ S = s1 := by
      have hm : S ∈ ({s0, s1} : Finset (unifiedIndex H)) := huniv ▸ Finset.mem_univ S
      simpa using hm
    rcases hS with rfl | rfl
    · change A s0 s0 * (Real.sqrt 2)⁻¹ + A s0 s1 * (Real.sqrt 2)⁻¹ = 3 * (Real.sqrt 2)⁻¹
      rw [hA00, hA01]; ring
    · change A s1 s0 * (Real.sqrt 2)⁻¹ + A s1 s1 * (Real.sqrt 2)⁻¹ = 3 * (Real.sqrt 2)⁻¹
      rw [hA10, hA11]; ring
  · rw [hμ₂_eq]; norm_num
  · rw [hμ₂_eq, hlam0]; norm_num
  · rw [hlam0, hμ₂_eq]; norm_num; exact Real.log_pos (by norm_num)
  · have hω : Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr
          (by
            have hc : 2 ≤ Fintype.card (unifiedIndex H) := by
              rwa [Fintype.card_coe, ← eIndex_def]
            exact Fintype.card_pos_iff.mp (by omega)))
        (fun _ : unifiedIndex H ↦ (Real.sqrt 2)⁻¹) = (Real.sqrt 2)⁻¹ :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ s0))
        (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    rw [hω]
    have hω_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    have hnum : (1 - ((Real.sqrt 2)⁻¹ : ℝ) ^ 2) / ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 := by
      rw [hω_sq]; norm_num
    rw [hnum, Real.log_one, zero_div, Int.ceil_zero, Int.cast_zero, not_le]
    have hed_eq1 : exactDist H 0 1 = 1 := by
      refine le_antisymm ?_ ?_
      · let w : ExactWalk H s0 s1 :=
          assocWalkToExactWalk (SimpleGraph.Walk.cons hadj01 SimpleGraph.Walk.nil)
        have hw : w.IsExactPath := by
          rw [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
          exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact hs01)
        have hlen : w.length = 1 := by
          rw [← length_exactWalkToAssocWalk, exactWalkToAssocWalk_assocWalkToExactWalk]; rfl
        have hle := exactDist_le_of_exactPath (by decide : (0 : Fin 2) ≠ 1) w
          (by simp [s0, coe_singletonIndex]) (by simp [s1, coe_singletonIndex]) (by omega) hw
        simpa [hlen] using hle
      · by_contra hlt
        have h0 : exactDist H 0 1 = 0 := by
          rcases hdist : exactDist H 0 1 with _ | n
          · rw [hdist] at hlt; exact absurd (le_top : (1 : ℕ∞) ≤ ⊤) hlt
          · rw [hdist] at hlt
            have : n = 0 := by
              have hlt' : (n : ℕ∞) < 1 := lt_of_not_ge hlt
              exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hlt')
            subst this; rfl
        exact absurd ((exactDist_eq_zero_iff H 0 1).mp h0) (by decide)
    have hdiam_ge1 : 1 ≤ exactDiam H := by
      have hle : (exactDist H 0 1).toNat ≤ exactDiam H := by
        rw [exactDiam_def]
        exact le_trans (Finset.le_sup (f := fun v ↦ (exactDist H 0 v).toNat) (Finset.mem_univ 1))
          (Finset.le_sup (f := fun u ↦ H.verts.sup fun v ↦ (exactDist H u v).toNat)
            (Finset.mem_univ 0))
      rw [hed_eq1] at hle
      simpa using hle
    exact_mod_cast (by omega : 0 < exactDiam H)

/-- Unconditional non-degenerate joint-hypothesis witness for `exactDiam_le_ceil_log_chung`:
on `K₃ = ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`, all hypotheses of Theorem 5.2 (simplicity,
connectedness, non-bipartiteness, `2 ≤ eIndex H`, and a strictly positive unit eigenvector for
`λ₁(H) = 2`) hold simultaneously. -/
theorem exactDiam_le_ceil_log_chung_nonvacuity :
    let H := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    ∃ (hk : 2 ≤ eIndex H) (x : unifiedIndex H → ℝ),
      IsSimple H ∧ (assocGraph H).Connected ∧ ¬ (assocGraph H).IsBipartite ∧
      (∀ S, 0 < x S) ∧ x ⬝ᵥ x = 1 ∧
      unifiedMatrix ℝ H *ᵥ x = unifiedEigenvalues H ⟨0, by omega⟩ • x := by
  classical
  set G₀ : SimpleGraph (Fin 3) := ⊤
  set H := ofSimpleGraph G₀
  have hH : IsSimple H := isSimple_ofSimpleGraph G₀
  have hiso : assocGraph H ≃g G₀ := assocGraphOfSimpleGraphIso G₀
  have hcard_u : Fintype.card (unifiedIndex H) = 3 := by
    rw [Fintype.card_congr hiso.toEquiv, Fintype.card_fin]
  have hcard_idx : eIndex H = 3 := by
    rw [eIndex_def, ← Fintype.card_coe, hcard_u]
  have hk : 2 ≤ eIndex H := by omega
  have : Nonempty (unifiedIndex H) := ⟨hiso.symm 0⟩
  have hG₀_conn : G₀.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
  have hconn : (assocGraph H).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hG₀_conn (hiso u) (hiso v)
    exact ⟨(w.map hiso.symm.toHom).copy (by simp) (by simp)⟩
  have hnbip : ¬ (assocGraph H).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c (hiso.symm 0) ≠ c (hiso.symm 1) :=
      c.valid (hiso.symm.map_rel_iff.mpr (by decide : G₀.Adj 0 1))
    have h12 : c (hiso.symm 1) ≠ c (hiso.symm 2) :=
      c.valid (hiso.symm.map_rel_iff.mpr (by decide : G₀.Adj 1 2))
    have h02 : c (hiso.symm 0) ≠ c (hiso.symm 2) :=
      c.valid (hiso.symm.map_rel_iff.mpr (by decide : G₀.Adj 0 2))
    generalize c (hiso.symm 0) = a at h01 h02
    generalize c (hiso.symm 1) = b at h01 h12
    generalize c (hiso.symm 2) = d at h12 h02
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  have hρ_eq : unifiedEigenvalues H ⟨0, by omega⟩ = 2 := by
    have h1 : (assocGraph H).adjSpectralRadius = unifiedEigenvalues H ⟨0, by omega⟩ := by
      rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero,
        ← adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH]
      rfl
    have h2 : (assocGraph H).adjSpectralRadius = G₀.adjSpectralRadius :=
      SimpleGraph.Iso.adjSpectralRadius_eq hiso
    rw [← h1, h2, SimpleGraph.adjSpectralRadius_top]
    norm_num
  refine ⟨hk, fun _ ↦ (Real.sqrt 3)⁻¹, hH, hconn, hnbip, fun _ ↦ by positivity, ?_, ?_⟩
  · rw [dotProduct]
    have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsq]
    change (Fintype.card (unifiedIndex H) : ℝ) * (3 : ℝ)⁻¹ = 1
    rw [hcard_u]
    norm_num
  · ext S
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hρ_eq,
      ← adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH, ← Finset.sum_mul]
    have hdeg2 : (∑ S' : unifiedIndex H, (assocGraph H).adjMatrix ℝ S S') = 2 := by
      have heq :
          (∑ S' : unifiedIndex H, (assocGraph H).adjMatrix ℝ S S') =
            ∑ v : Fin 3, if G₀.Adj (hiso S) v then (1 : ℝ) else 0 := by
        refine Fintype.sum_equiv hiso.toEquiv _ _ fun S' ↦ ?_
        rw [SimpleGraph.adjMatrix_apply]
        change (if (assocGraph H).Adj S S' then (1 : ℝ) else 0) =
          if G₀.Adj (hiso S) (hiso S') then (1 : ℝ) else 0
        simp only [hiso.map_rel_iff]
      rw [heq, Fin.sum_univ_three]
      generalize hiso S = u
      fin_cases u <;> simp [G₀] <;> norm_num
    rw [hdeg2]

end ChungExactDiameterBound

/-! ### Subsection 5.6: Principal minor sums of orders 2 and 3 (Theorem 5.3) -/

section PrincipalMinorTheorems

variable {V E : Type*}

/-- **Theorem 5.3(i) (`Part1.tex`, lines 397--400)**: for a simple hypergraph `H` with
`eIndex H = k`, the $2 \times 2$ principal minor sum equals
`c₂ = ((includedEdgeCount H : ℝ) - ∑ S ∈ unifiedIndex H, unifiedDegree H S) / 2`. -/
theorem principalMinorSum_two_eq_unifiedCharpolyCoeff_two {H : MultiHypergraph V E}
    (hH : IsSimple H) :
    let _ := Classical.decEq (unifiedIndex H)
    ((unifiedMatrix ℝ H).principalMinorSum 2 = unifiedCharpolyCoeff ℝ H 2) ∧
      (unifiedCharpolyCoeff ℝ H 2 =
        ((includedEdgeCount H : ℝ) - ∑ S ∈ unifiedIndex H, (unifiedDegree H S : ℝ)) / 2) := by
  classical
  dsimp only
  have hc2 : unifiedCharpolyCoeff ℝ H 2 =
      @Matrix.principalMinorSum (unifiedIndex H) ℝ _ (Classical.decEq _) _
        (unifiedMatrix ℝ H) 2 := by
    rw [unifiedCharpolyCoeff_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  refine ⟨hc2.symm, ?_⟩
  have hp2 := principalMinorSum_two_unifiedMatrix hH.1
  dsimp only at hp2
  rw [hc2, hp2]
  have hdeg := congrArg (Nat.cast (R := ℝ)) (sum_unifiedIndex_unifiedDegree hH.1.hasNonemptyEdges)
  have h1 : (∑ S ∈ distinctEdges H, edgeMult H S * #(twoPartitions S)) =
      ∑ S ∈ distinctEdges H, #(twoPartitions S) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [edgeMult_eq_one_of_mem_distinctEdges hH.2 hS, one_mul]
  have h2 : (∑ S ∈ distinctEdges H, edgeMult H S ^ 2 * #(twoPartitions S)) =
      ∑ S ∈ distinctEdges H, #(twoPartitions S) :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [edgeMult_eq_one_of_mem_distinctEdges hH.2 hS, one_pow, one_mul]
  have hloops : ∑ v ∈ H.verts, (edgeMult H {v} : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hz : edgeMult H {v} = 0 := by
      apply edgeMult_eq_zero_of_notMem_distinctEdges
      intro hmem
      rcases mem_distinctEdges_iff.mp hmem with ⟨e, he, hinc⟩
      have := hH.1 he
      rw [hinc, Finset.card_singleton] at this
      omega
    simp [hz]
  rw [h2]
  rw [h1] at hdeg
  push_cast at hdeg ⊢
  rw [hloops, add_zero] at hdeg
  linarith

/-- **Theorem 5.3(ii) (`Part1.tex`, lines 401--402)**: for a simple hypergraph `H`, the sum of
all $3 \times 3$ principal minors of `unifiedMatrix ℝ H` equals `-unifiedCharpolyCoeff ℝ H 3 =
2 * exactTriangleCount H`. -/
theorem principalMinorSum_three_eq_neg_unifiedCharpolyCoeff_three {H : MultiHypergraph V E}
    (hH : IsSimple H) :
    let _ := Classical.decEq (unifiedIndex H)
    (unifiedMatrix ℝ H).principalMinorSum 3 = -unifiedCharpolyCoeff ℝ H 3 ∧
      -unifiedCharpolyCoeff ℝ H 3 = 2 * (exactTriangleCount H : ℝ) := by
  classical
  dsimp only
  have h1 :
      (@Matrix.principalMinorSum (unifiedIndex H) ℝ _ (Classical.decEq _) _
        (unifiedMatrix ℝ H) 3) = -unifiedCharpolyCoeff ℝ H 3 := by
    rw [unifiedCharpolyCoeff_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  refine ⟨h1, ?_⟩
  rw [← h1]
  have hG : (assocGraph H).adjMatrix ℝ = unifiedMatrix ℝ H :=
    adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH
  have hnewt := Matrix.mul_coeff_charpolyRev_eq_neg_sum (unifiedMatrix ℝ H) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hnewt
  have hc0 : (unifiedMatrix ℝ H).charpolyRev.coeff 0 = 1 := by simp
  have htr1 : (unifiedMatrix ℝ H ^ 1).trace = 0 := by
    simpa [pow_one] using trace_unifiedMatrix_of_isLoopless ℝ hH.1
  have hc1 : (unifiedMatrix ℝ H).charpolyRev.coeff 1 = 0 := by
    rw [Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum,
      Matrix.principalMinorSum_one, trace_unifiedMatrix_of_isLoopless ℝ hH.1, mul_zero]
  have hc3 : (unifiedMatrix ℝ H).charpolyRev.coeff 3 =
      -@Matrix.principalMinorSum (unifiedIndex H) ℝ _ (Classical.decEq _) _
        (unifiedMatrix ℝ H) 3 := by
    rw [Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum,
      Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
    norm_num
  have htr3 : (unifiedMatrix ℝ H ^ 3).trace = 6 * (exactTriangleCount H : ℝ) := by
    rw [← hG, SimpleGraph.trace_adjMatrix_cube_eq_six_mul_cycleCount,
      exactTriangleCount_eq_cycleCount_three hH]
  simp only [Nat.reduceSub, Nat.reduceAdd, hc0, hc1, htr1, zero_mul, mul_zero, add_zero, zero_add,
    one_mul, hc3, htr3] at hnewt
  norm_num at hnewt
  linarith only [hnewt]

end PrincipalMinorTheorems

/-! ### Subsection 5.7: Odd-exact-cycle and bipartite characterization (Theorem 5.4) -/

section BipartiteCharacterization

variable {V E : Type*}

/-- **Theorem 5.4 (`Part1.tex`, lines 416--428)**: for any simple hypergraph `H` with
`eIndex H = k`, the following are equivalent:
1. `oddExactGirth H = ⊤` (`H` has no odd exact cycle),
2. `(assocGraph H).IsBipartite`,
3. `∀ r : ℕ, unifiedCharpolyCoeff ℝ H (2 * r + 1) = 0`,
4. `∀ i : Fin (eIndex H), unifiedEigenvalues H (Fin.rev i) = -unifiedEigenvalues H i`. -/
theorem no_odd_exactCycle_tfae {H : MultiHypergraph V E} (hH : IsSimple H) :
    List.TFAE
      [oddExactGirth H = ⊤,
       (assocGraph H).IsBipartite,
       ∀ r : ℕ, unifiedCharpolyCoeff ℝ H (2 * r + 1) = 0,
       ∀ i : Fin (eIndex H), unifiedEigenvalues H (Fin.rev i) = -unifiedEigenvalues H i] := by
  classical
  set G := assocGraph H
  have hG_mat : G.adjMatrix ℝ = unifiedMatrix ℝ H := adjMatrix_assocGraph_eq_unifiedMatrix ℝ hH
  have hcard_k : Fintype.card (unifiedIndex H) = eIndex H := Fintype.card_coe (unifiedIndex H)
  have h_eig_eq : ∀ i : Fin (eIndex H),
      unifiedEigenvalues H i = G.adjEigenvalues (finCongr hcard_k.symm i) := fun i ↦
    (congrFun (adjEigenvalues_assocGraph_eq_unifiedEigenvalues hH) i).symm
  have h12 : oddExactGirth H = ⊤ ↔ G.IsBipartite := by
    rw [oddExactGirth_eq_eoddGirth_assocGraph, SimpleGraph.eoddGirth_eq_top]
  have h24 : G.IsBipartite →
      ∀ i : Fin (eIndex H), unifiedEigenvalues H (Fin.rev i) = -unifiedEigenvalues H i := by
    intro hbip i
    rw [h_eig_eq, h_eig_eq]
    have hrev : finCongr hcard_k.symm (Fin.rev i) = Fin.rev (finCongr hcard_k.symm i) := by
      ext; simp [Fin.rev, hcard_k]
    rw [hrev]
    exact hbip.adjEigenvalues_rev _
  have h43 : (∀ i : Fin (eIndex H), unifiedEigenvalues H (Fin.rev i) = -unifiedEigenvalues H i) →
      ∀ r : ℕ, unifiedCharpolyCoeff ℝ H (2 * r + 1) = 0 := by
    intro hsymm r
    have htr_odd : ∀ m : ℕ, Odd m → (unifiedMatrix ℝ H ^ m).trace = 0 := by
      intro m hm
      have hsum : (unifiedMatrix ℝ H ^ m).trace =
          ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m := by
        rw [(isHermitian_unifiedMatrix_real H).trace_pow_eq_sum_eigenvalues_pow m]
        have h1 :
            ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m =
              ∑ j : Fin (Fintype.card (unifiedIndex H)),
                ((isHermitian_unifiedMatrix_real H).eigenvalues₀ j) ^ m := by
          rw [unifiedEigenvalues_def,
            Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
          exact Fintype.sum_equiv (finCongr hcard_k.symm) _ _ fun _ ↦ rfl
        rw [h1]
        have h2 := Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
          (fun v ↦ ((isHermitian_unifiedMatrix_real H).eigenvalues v) ^ m)
          (fun j ↦ ((isHermitian_unifiedMatrix_real H).eigenvalues₀ j) ^ m) fun _ ↦ rfl
        simpa using h2
      rw [hsum]
      have hneg : ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m =
          -∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m := by
        calc ∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m
            = ∑ i : Fin (eIndex H), (unifiedEigenvalues H (Fin.rev i)) ^ m :=
                (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
          _ = ∑ i : Fin (eIndex H), (-unifiedEigenvalues H i) ^ m :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i]
          _ = ∑ i : Fin (eIndex H), -((unifiedEigenvalues H i) ^ m) :=
                Finset.sum_congr rfl fun i _ ↦ hm.neg_pow _
          _ = -∑ i : Fin (eIndex H), (unifiedEigenvalues H i) ^ m := by rw [Finset.sum_neg_distrib]
      linarith
    have hstrong : ∀ s : ℕ, Odd s → unifiedCharpolyCoeff ℝ H s = 0 := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ihs =>
        intro hs
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.pos.ne'
        have hnewt := Matrix.mul_coeff_charpolyRev_eq_neg_sum (unifiedMatrix ℝ H) (k + 1)
        have hterm0 : ∀ j ∈ Finset.range (k + 1),
            (unifiedMatrix ℝ H).charpolyRev.coeff (k + 1 - (j + 1)) *
              (unifiedMatrix ℝ H ^ (j + 1)).trace = 0 := by
          intro j hj
          have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          rcases Nat.even_or_odd (j + 1) with hev | hod
          · have hsub_odd : Odd (k + 1 - (j + 1)) := by
              rcases hs with ⟨a, ha⟩
              rcases hev with ⟨b, hb⟩
              exact ⟨a - b, by omega⟩
            have hih := ihs (k + 1 - (j + 1)) (by omega) hsub_odd
            rw [unifiedCharpolyCoeff_def,
              Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at hih
            rw [hih, zero_mul]
          · rw [htr_odd (j + 1) hod, mul_zero]
        rw [Finset.sum_eq_zero hterm0, neg_zero] at hnewt
        have hcast : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hcoeff0 := (mul_eq_zero.mp hnewt).resolve_left hcast
        rw [unifiedCharpolyCoeff_def,
          Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
        exact hcoeff0
    exact hstrong (2 * r + 1) ⟨r, by ring⟩
  have h32 : (∀ r : ℕ, unifiedCharpolyCoeff ℝ H (2 * r + 1) = 0) → G.IsBipartite := by
    intro hodd
    by_contra hnbip
    let g := G.oddGirth
    have hg_odd : Odd g := SimpleGraph.odd_oddGirth hnbip
    have hg_pos : 0 < g := hg_odd.pos
    have htr_pos : 0 < (G.adjMatrix ℝ ^ g).trace := by
      rw [SimpleGraph.trace_adjMatrix_pow_oddGirth hnbip]
      have hc_pos : 0 < G.cycleCount g := SimpleGraph.cycleCount_oddGirth_pos hnbip
      positivity
    have htr_lt : ∀ m : ℕ, Odd m → m < g → (G.adjMatrix ℝ ^ m).trace = 0 := fun m hm hmlt ↦
      SimpleGraph.trace_adjMatrix_pow_eq_zero_of_odd_lt_oddGirth hm hmlt
    have hnewt := Matrix.mul_coeff_charpolyRev_eq_neg_sum (unifiedMatrix ℝ H) g
    obtain ⟨r₀, hr₀⟩ := hg_odd
    have hc_g0 : (unifiedMatrix ℝ H).charpolyRev.coeff g = 0 := by
      have h := hodd r₀
      rw [unifiedCharpolyCoeff_def,
        Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance, ← hr₀] at h
      exact h
    have hsum_g :
        ∑ j ∈ Finset.range g, (unifiedMatrix ℝ H).charpolyRev.coeff (g - (j + 1)) *
          (unifiedMatrix ℝ H ^ (j + 1)).trace = (G.adjMatrix ℝ ^ g).trace := by
      have hrest0 : ∑ j ∈ Finset.range (g - 1),
          (unifiedMatrix ℝ H).charpolyRev.coeff (g - (j + 1)) *
            (unifiedMatrix ℝ H ^ (j + 1)).trace = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < g - 1 := Finset.mem_range.mp hj
        rcases Nat.even_or_odd (j + 1) with hev | hod
        · have hsub_odd : Odd (g - (j + 1)) := by
            rcases hev with ⟨a, ha⟩; exact ⟨r₀ - a, by omega⟩
          obtain ⟨q, hq⟩ := hsub_odd
          have hq0 := hodd q
          rw [unifiedCharpolyCoeff_def,
            Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance, ← hq] at hq0
          rw [hq0, zero_mul]
        · rw [← hG_mat, htr_lt (j + 1) hod (by omega), mul_zero]
      have hg_eq : g - 1 + 1 = g := Nat.sub_add_cancel hg_pos
      rw [show Finset.range g = Finset.range (g - 1 + 1) by rw [hg_eq], Finset.sum_range_succ,
        hg_eq, Nat.sub_self, Matrix.coeff_charpolyRev_zero, one_mul, hrest0, zero_add, ← hG_mat]
    rw [hc_g0, mul_zero] at hnewt
    linarith
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 3 := h43
  tfae_have 3 → 2 := h32
  tfae_finish

end BipartiteCharacterization

end Papers.arxiv_2411_07214
