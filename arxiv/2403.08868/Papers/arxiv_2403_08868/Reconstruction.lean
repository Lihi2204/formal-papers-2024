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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_08868.PQSE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PQSE Classical Post-Processing: Coefficient Reconstruction and Resource Cost

Formalization of Appendix C — specifically Appendix C.1
(`\label{app:recon_ham}`, Hamiltonian-power inner-product coefficient recursion), Appendix C.2
(`\label{app:cost}`, classical resource cost scaling `𝒪(R⁴)` per iteration and `𝒪(B R⁴)` overall),
and Appendix C.3 (`\label{app:recon}`, general Krylov-basis observable reconstruction) — of
O'Leary, Anderson, Jaksch, and Kiffner, *Partitioned Quantum Subspace Expansion*
(`arXiv:2403.08868`).

## Main definitions

* `Papers.arxiv_2403_08868.PQSEStep`: one PQSE step consisting of Krylov order `r_k ≥ 1` and
  expansion coefficients `c : Fin r_k → ℂ`.
* `Papers.arxiv_2403_08868.pqseState`: iteratively constructed state `|ψ_P⟩` after `P` steps.
* `Papers.arxiv_2403_08868.cauchyConv`: discrete Cauchy convolution on finite supports.
* `Papers.arxiv_2403_08868.accumulatedCoeffs`: iteratively updated general-basis coefficients
  `b_{m, ℛ}` (Appendix C.3, Eqs. (44) and repaired Eq. (49)).
* `Papers.arxiv_2403_08868.stepInnerCoeffs`, `innerCoeffCount`, and `accumulatedInnerCoeffs`:
  Hamiltonian-power inner-product coefficients `o_{m, ℛ}` and their count `N_P = 2 O(ℛ) - 1`
  (Appendix C.1, Eqs. (26), (34)–(36)).
* `Papers.arxiv_2403_08868.pqseIterationCost`: per-iteration classical operation count bound
  (Appendix C.2, Eq. (39)).

## Main results

* `pqse_observable_reconstruction`: general-basis observable expectation formula
  `⟨ψ_P | O | ψ_P⟩ = ∑_{m, m'} b*_{m, ℛ} b_{m', ℛ} ⟨φ_0 | (A^m)† O A^{m'} | φ_0⟩`
  (Appendix C.3, Eq. (50)).
* `pqse_general_qseHamMatrix_eq_sum` and `pqse_general_qseOverlapMatrix_eq_sum`: reconstruction of
  the `(P+1)`-th QSE matrices solely from initial order-`R` QSE matrix elements (Appendix C.3).
* `pqse_hamPower_expectation_eq_sum`, `pqse_ham_overlap_matrix_eq_sum`,
  `pqse_ham_matrix_eq_sum`, and `pqse_variance_max_moment_index`: exact Hamiltonian-power
  reconstruction using `{o_{m, ℛ}}`, confirming only moments up to `2R - 1` for QSE matrices and
  at most one additional moment `⟨φ_0 | H^{2R} | φ_0⟩` for the variance (Sec. 2.2.1 & App. C.1).
* `literal_eq22_unshifted_counterexample`, `innerCoeffCount_exceeds_two_mul_sub_two_at_budget`, and
  `literal_eq49_counterexample`: Formalization Notes 3 and 4 counterexamples to the unshifted
  Eq. (22), the line-873 `N_P ≤ 2R - 2` off-by-one, and the unconstrained literal Eq. (49).
* `pqseIterationCost_le` and `pqseIterationCost_isBigO`: explicit `(9 + w) R⁴` upper bound and
  asymptotic `𝒪(R⁴)` scaling per iteration (Appendix C.2).
-/

public section

namespace Papers.arxiv_2403_08868

open scoped InnerProductSpace Matrix
open PaperLib

section StepAndPoly

/-- One PQSE expansion step: a Krylov subspace order `r_k ≥ 1` and coefficient vector
`c : Fin r_k → ℂ` relative to the local Krylov basis `{|ψ_{k-1}⟩, …, A^{r_k - 1}|ψ_{k-1}⟩}`. -/
structure PQSEStep where
  /-- Local Krylov basis order `r_k`. -/
  order : ℕ
  /-- Positivity of the Krylov basis order (`1 ≤ r_k`). -/
  order_pos : 1 ≤ order
  /-- Expansion coefficients `c_0, …, c_{r_k - 1}`. -/
  coeffs : Fin order → ℂ

/-- Associated polynomial `p_k(X) = ∑_{j=0}^{r_k - 1} c_j X^j ∈ ℂ[X]` of a `PQSEStep`. -/
noncomputable def PQSEStep.toPoly (s : PQSEStep) : Polynomial ℂ :=
  ∑ j : Fin s.order, Polynomial.C (s.coeffs j) * Polynomial.X ^ (j : ℕ)

/-- Coefficient formula for `PQSEStep.toPoly`. -/
theorem PQSEStep.coeff_toPoly (s : PQSEStep) (m : ℕ) :
    s.toPoly.coeff m = if h : m < s.order then s.coeffs ⟨m, h⟩ else 0 := by
  have hsum : s.toPoly.coeff m =
      ∑ j : Fin s.order, (Polynomial.C (s.coeffs j) * Polynomial.X ^ (j : ℕ)).coeff m := by
    simp [PQSEStep.toPoly]
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < s.order
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hne
      have hval : m ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : m ≠ j.1 := fun h ↦ hm (h ▸ j.2)
    simp [hval]

/-- Every coefficient of `s.toPoly` at index `m ≥ s.order` vanishes. -/
theorem PQSEStep.coeff_toPoly_eq_zero_of_ge (s : PQSEStep) {m : ℕ} (hm : s.order ≤ m) :
    s.toPoly.coeff m = 0 := by
  rw [s.coeff_toPoly]
  exact dite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hm h).elim

/-- Degree bound `s.toPoly.degree < s.order`. -/
theorem PQSEStep.degree_toPoly_lt (s : PQSEStep) :
    s.toPoly.degree < (s.order : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s.order)).mpr fun j _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le j.1 (s.coeffs j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)

/-- Conjugated polynomial `p̄(X)` obtained by complex-conjugating every coefficient of `p`. -/
noncomputable def conjPoly (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

/-- Coefficient formula `(conjPoly p).coeff m = star (p.coeff m)`. -/
@[simp]
theorem coeff_conjPoly (p : Polynomial ℂ) (m : ℕ) :
    (conjPoly p).coeff m = star (p.coeff m) := by
  simp [conjPoly, Polynomial.coeff_map, RCLike.star_def]

/-- `conjPoly` is multiplicative: `conjPoly (p * q) = conjPoly p * conjPoly q`. -/
theorem conjPoly_mul (p q : Polynomial ℂ) :
    conjPoly (p * q) = conjPoly p * conjPoly q := by
  simp [conjPoly, Polynomial.map_mul]

/-- `conjPoly 1 = 1`. -/
@[simp]
theorem conjPoly_one : conjPoly 1 = 1 := by
  simp [conjPoly]

/-- `conjPoly` preserves polynomial products over lists. -/
theorem conjPoly_list_prod (ps : List (Polynomial ℂ)) :
    conjPoly ps.prod = (ps.map conjPoly).prod := by
  induction ps with
  | nil => simp
  | cons p t ih => simp [conjPoly_mul, ih]

/-- Applying a single `PQSEStep` to a reference state `|ψ⟩`. -/
def pqseStepApply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (ψ : E) (s : PQSEStep) : E :=
  trialState (krylovBasis A ψ s.order) s.coeffs

/-- `pqseStepApply` equals polynomial evaluation `s.toPoly(A) |ψ⟩`. -/
theorem pqseStepApply_eq_aeval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (ψ : E) (s : PQSEStep) :
    pqseStepApply A ψ s = Polynomial.aeval A s.toPoly ψ := by
  simp only [pqseStepApply, trialState_eq_sum, krylovBasis_apply, PQSEStep.toPoly, map_sum,
    map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, LinearMap.sum_apply, mul_apply_eq_comp,
    Module.algebraMap_end_apply]

/-- Every `pqseStepApply` output lies in the order-`s.order` Krylov subspace of `ψ`. -/
theorem pqseStepApply_mem_krylovSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (ψ : E) (s : PQSEStep) :
    pqseStepApply A ψ s ∈ krylovSubspace A ψ s.order :=
  (mem_krylovSubspace_iff_exists_trialState A ψ s.order _).mpr ⟨s.coeffs, rfl⟩

/-- Iterated PQSE state `|ψ_P⟩` obtained by applying `steps` sequentially starting from `|φ_0⟩`. -/
def pqseState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) : E :=
  steps.foldl (pqseStepApply A) φ₀

/-- Zero PQSE steps leave the initial reference state unchanged. -/
@[simp]
theorem pqseState_nil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (φ₀ : E) :
    pqseState A φ₀ [] = φ₀ := by
  rfl

/-- Appending one PQSE step applies `pqseStepApply` to the previous PQSE state. -/
theorem pqseState_concat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) (s : PQSEStep) :
    pqseState A φ₀ (steps ++ [s]) = pqseStepApply A (pqseState A φ₀ steps) s := by
  simp [pqseState]

/-- The partial states `k ↦ pqseState A φ₀ (steps.take k)` of any concrete sequence of
`PQSEStep`s form a valid `IsPQSEChain` for the order sequence `steps.map PQSEStep.order`. -/
theorem pqseState_take_isPQSEChain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) :
    IsPQSEChain A φ₀ (steps.map PQSEStep.order)
      (fun k ↦ pqseState A φ₀ (steps.take k.1)) := by
  rw [isPQSEChain_iff]
  refine ⟨by simp [pqseState], fun k ↦ ?_⟩
  have hk : k.1 < steps.length := by simpa using k.2
  have htake : steps.take (k.1 + 1) = steps.take k.1 ++ [steps[k.1]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hget : (steps.map PQSEStep.order).get k = (steps[k.1]).order := by
    simp
  rw [show k.succ.1 = k.1 + 1 from rfl, htake, pqseState_concat, hget]
  exact pqseStepApply_mem_krylovSubspace A (pqseState A φ₀ (steps.take k.1)) steps[k.1]

/-- Polynomial product identity: the `P`-step PQSE state equals
`(∏_{k=1}^P p_k)(A) |φ_0⟩`. -/
theorem pqseState_eq_aeval_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) :
    pqseState A φ₀ steps = Polynomial.aeval A (steps.map PQSEStep.toPoly).prod φ₀ := by
  induction steps using List.reverseRecOn with
  | nil => simp [pqseState]
  | append_singleton l s ih =>
    rw [pqseState_concat, pqseStepApply_eq_aeval, ih, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, mul_comm, map_mul, mul_apply_eq_comp]

end StepAndPoly

section ConvolutionAndGeneralRecon

/-- Discrete Cauchy convolution on supports `[0, m)` and `[0, n)`:
`(a * b)_k = ∑_{i < m} ∑_{j < n, i + j = k} a_i b_j`
(Appendix C.3, Eq. (44) & repaired Eq. (49); Appendix C.1, Eq. (35)). -/
def cauchyConv (m n : ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, if i + j = k then a i * b j else 0

/-- Support bound: `cauchyConv m n a b k = 0` whenever `m + n - 1 ≤ k` (with `1 ≤ m`, `1 ≤ n`). -/
theorem cauchyConv_eq_zero_of_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (a b : ℕ → ℂ)
    {k : ℕ} (hk : m + n - 1 ≤ k) :
    cauchyConv m n a b k = 0 := by
  rw [cauchyConv]
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hi' : i < m := Finset.mem_range.mp hi
  have hj' : j < n := Finset.mem_range.mp hj
  have hne : i + j ≠ k := by omega
  simp [hne]

/-- Polynomial multiplication identity for `cauchyConv`: if `p` is supported on `< m` and `q` is
supported on `< n`, then `cauchyConv m n p.coeff q.coeff k = (p * q).coeff k`. -/
theorem cauchyConv_eq_coeff_mul {p q : Polynomial ℂ} {m n : ℕ}
    (hp : ∀ i, m ≤ i → p.coeff i = 0) (hq : ∀ j, n ≤ j → q.coeff j = 0) (k : ℕ) :
    cauchyConv m n p.coeff q.coeff k = (p * q).coeff k := by
  rw [Polynomial.coeff_mul, cauchyConv, ← Finset.sum_product']
  have hfilter :
      ∑ x ∈ Finset.range m ×ˢ Finset.range n,
          (if x.1 + x.2 = k then p.coeff x.1 * q.coeff x.2 else 0) =
        ∑ x ∈ (Finset.range m ×ˢ Finset.range n).filter (fun x ↦ x.1 + x.2 = k),
          p.coeff x.1 * q.coeff x.2 := by
    rw [Finset.sum_filter]
  rw [hfilter]
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_antidiagonal.mpr hx.2
  · intro x hx hnot
    have hadd : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
    by_cases h1 : x.1 < m
    · have h2 : n ≤ x.2 := by
        by_contra hlt
        exact hnot ⟨⟨h1, Nat.lt_of_not_ge hlt⟩, hadd⟩
      simp [hq x.2 h2]
    · simp [hp x.1 (Nat.le_of_not_lt h1)]

/-- One update step of the general-basis expansion coefficients `{b_{m, ℛ}} ↦ {b_{m'', ℛ'}}`
(Appendix C.3, repaired Eq. (49)). -/
def updateBasisCoeffs (ord : ℕ) (b : ℕ → ℂ) (s : PQSEStep) : ℕ × (ℕ → ℂ) :=
  (ord + s.order - 1,
    cauchyConv s.order ord (fun k ↦ if h : k < s.order then s.coeffs ⟨k, h⟩ else 0) b)

/-- Iteratively accumulated general-basis expansion coefficients `b_{m, ℛ}` after `P` PQSE steps
(Appendix C.3, Eqs. (44) and repaired Eq. (49)). -/
def accumulatedCoeffs (steps : List PQSEStep) (m : ℕ) : ℂ :=
  (steps.foldl (fun st s ↦ updateBasisCoeffs st.1 st.2 s)
    (1, fun k ↦ if k = 0 then 1 else 0)).2 m

private lemma foldl_updateBasisCoeffs_spec (steps : List PQSEStep) :
    let st := steps.foldl (fun st s ↦ updateBasisCoeffs st.1 st.2 s)
      (1, fun k ↦ if k = 0 then 1 else 0)
    st.1 = partitionOrder (steps.map PQSEStep.order) ∧
      ∀ m, st.2 m = (steps.map PQSEStep.toPoly).prod.coeff m := by
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun m ↦ ?_⟩
    cases m <;> simp [Polynomial.coeff_one]
  | append_singleton l s ih =>
    rcases ih with ⟨hord, hcoeff⟩
    set st_l := l.foldl (fun st t ↦ updateBasisCoeffs st.1 st.2 t)
      (1, fun k ↦ if k = 0 then 1 else 0)
    have hstep_fold :
        (l ++ [s]).foldl (fun st t ↦ updateBasisCoeffs st.1 st.2 t)
          (1, fun k ↦ if k = 0 then 1 else 0) =
        updateBasisCoeffs st_l.1 st_l.2 s := by
      simp [st_l, List.foldl_append]
    rw [hstep_fold]
    have hprod_ge : ∀ m, partitionOrder (l.map PQSEStep.order) ≤ m →
        (l.map PQSEStep.toPoly).prod.coeff m = 0 := by
      clear hord hcoeff hstep_fold st_l
      induction l using List.reverseRecOn with
      | nil =>
        intro m hm
        simp only [List.map_nil, partitionOrder_nil] at hm
        simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
        have : m ≠ 0 := by omega
        simp [this]
      | append_singleton l' t iht =>
        intro m hm
        have hlt : partitionOrder (l'.map PQSEStep.order) + t.order - 1 ≤ m := by
          simp only [List.map_append, List.map_singleton, partitionOrder_concat] at hm
          have := t.order_pos
          omega
        rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          ← cauchyConv_eq_coeff_mul iht (fun j hj ↦ t.coeff_toPoly_eq_zero_of_ge hj)]
        exact cauchyConv_eq_zero_of_ge (partitionOrder_pos _) t.order_pos _ _ hlt
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [hord]
      simp only [updateBasisCoeffs, List.map_append, List.map_singleton, partitionOrder_concat]
      have := s.order_pos
      omega
    · have hb_eq : st_l.2 = (l.map PQSEStep.toPoly).prod.coeff := funext hcoeff
      have hfun_eq : (fun k ↦ if h : k < s.order then s.coeffs ⟨k, h⟩ else 0) = s.toPoly.coeff :=
        funext fun k ↦ (s.coeff_toPoly k).symm
      rw [hord, hb_eq]
      simp only [updateBasisCoeffs]
      rw [hfun_eq, cauchyConv_eq_coeff_mul (fun i hi ↦ s.coeff_toPoly_eq_zero_of_ge hi) hprod_ge,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, mul_comm]

/-- `accumulatedCoeffs steps m` equals the `m`-th coefficient of the product polynomial
`∏_{k=1}^P p_k(X)`. -/
theorem accumulatedCoeffs_eq_coeff_prod (steps : List PQSEStep) (m : ℕ) :
    accumulatedCoeffs steps m = (steps.map PQSEStep.toPoly).prod.coeff m :=
  (foldl_updateBasisCoeffs_spec steps).2 m

/-- `accumulatedCoeffs` vanishes outside `[0, O(ℛ))`. -/
theorem accumulatedCoeffs_eq_zero_of_ge (steps : List PQSEStep) {m : ℕ}
    (hm : partitionOrder (steps.map PQSEStep.order) ≤ m) :
    accumulatedCoeffs steps m = 0 := by
  rw [accumulatedCoeffs_eq_coeff_prod]
  induction steps using List.reverseRecOn generalizing m with
  | nil =>
    simp only [List.map_nil, partitionOrder_nil] at hm
    simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
    have : m ≠ 0 := by omega
    simp [this]
  | append_singleton l s ih =>
    have hlt : partitionOrder (l.map PQSEStep.order) + s.order - 1 ≤ m := by
      simp only [List.map_append, List.map_singleton, partitionOrder_concat] at hm
      have := s.order_pos
      omega
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      ← cauchyConv_eq_coeff_mul (fun i hi ↦ ih hi) (fun j hj ↦ s.coeff_toPoly_eq_zero_of_ge hj)]
    exact cauchyConv_eq_zero_of_ge (partitionOrder_pos _) s.order_pos _ _ hlt

/-- Recursive update equation for `accumulatedCoeffs` (Appendix C.3, repaired Eq. (49)):
`b_{m'', ℛ'} = ∑_{k < r_P} ∑_{m < O(ℛ), k + m = m''} c^{(P)}_k b_{m, ℛ}`. -/
theorem accumulatedCoeffs_concat (steps : List PQSEStep) (s : PQSEStep) (m'' : ℕ) :
    accumulatedCoeffs (steps ++ [s]) m'' =
      cauchyConv s.order (partitionOrder (steps.map PQSEStep.order))
        (fun k ↦ if h : k < s.order then s.coeffs ⟨k, h⟩ else 0)
        (accumulatedCoeffs steps) m'' := by
  set st := steps.foldl (fun st t ↦ updateBasisCoeffs st.1 st.2 t)
    (1, fun k ↦ if k = 0 then 1 else 0)
  have hspec := foldl_updateBasisCoeffs_spec steps
  have h1 : st.1 = partitionOrder (steps.map PQSEStep.order) := hspec.1
  have h2 : st.2 = accumulatedCoeffs steps := rfl
  rw [accumulatedCoeffs, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (updateBasisCoeffs st.1 st.2 s).2 m'' = _
  rw [h1, h2]
  simp only [updateBasisCoeffs]

/-- Explicit expansion of the `P`-step PQSE state in the initial Krylov basis
`{|φ_0⟩, …, A^{O(ℛ) - 1}|φ_0⟩}` (Appendix C.3). -/
theorem pqseState_eq_sum_accumulatedCoeffs {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) :
    pqseState A φ₀ steps =
      ∑ m ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        accumulatedCoeffs steps m • (A ^ m) φ₀ := by
  rw [pqseState_eq_aeval_prod]
  set p := (steps.map PQSEStep.toPoly).prod
  set ord := partitionOrder (steps.map PQSEStep.order)
  have hdeg : ∀ n, p.coeff n ≠ 0 → n < ord := by
    intro n hn
    by_contra hge
    have hzero : accumulatedCoeffs steps n = 0 :=
      accumulatedCoeffs_eq_zero_of_ge steps (Nat.le_of_not_lt hge)
    rw [accumulatedCoeffs_eq_coeff_prod] at hzero
    exact hn hzero
  by_cases hp0 : p = 0
  · rw [hp0, map_zero, LinearMap.zero_apply]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [accumulatedCoeffs_eq_coeff_prod, show (steps.map PQSEStep.toPoly).prod = p from rfl, hp0,
      Polynomial.coeff_zero, zero_smul]
  · have hnat : p.natDegree < ord := by
      have hne : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      exact hdeg p.natDegree hne
    rw [Polynomial.as_sum_range_C_mul_X_pow' p hnat]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, LinearMap.sum_apply,
      mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [accumulatedCoeffs_eq_coeff_prod]

/-- **Master General-Basis Observable Reconstruction Theorem (Appendix C.3, Eq. (50))**:
for any linear operators `A` and `O` and any initial reference state `|φ_0⟩`,
`⟨ψ_P | O | ψ_P⟩ = ∑_{m, m' < O(ℛ)} b*_{m, ℛ} b_{m', ℛ} ⟨A^m φ_0 | O | A^{m'} φ_0⟩`. -/
theorem pqse_observable_reconstruction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A O : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep) :
    ⟪pqseState A φ₀ steps, O (pqseState A φ₀ steps)⟫_ℂ =
      ∑ m ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        ∑ m' ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
          star (accumulatedCoeffs steps m) * accumulatedCoeffs steps m' *
            ⟪(A ^ m) φ₀, O ((A ^ m') φ₀)⟫_ℂ := by
  rw [pqseState_eq_sum_accumulatedCoeffs A φ₀ steps]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring

/-- General-basis reconstruction of the `(P+1)`-th QSE Hamiltonian matrix `H^{(P)}_{ij}` solely
from entries of the initial order-`R` QSE Hamiltonian matrix (Appendix C.3, `main.tex:965–966`). -/
theorem pqse_general_qseHamMatrix_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep)
    {q R : ℕ} (hbudget : partitionOrder (steps.map PQSEStep.order) + q - 1 ≤ R)
    (i j : Fin q) :
    krylovQSEHamMatrix H A (pqseState A φ₀ steps) q i j =
      ∑ m ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        ∑ m' ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
          star (accumulatedCoeffs steps m) * accumulatedCoeffs steps m' *
            (if h : m + i.1 < R ∧ m' + j.1 < R then
              krylovQSEHamMatrix H A φ₀ R ⟨m + i.1, h.1⟩ ⟨m' + j.1, h.2⟩
            else 0) := by
  rw [krylovQSEHamMatrix_apply, pqseState_eq_sum_accumulatedCoeffs A φ₀ steps]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hm_lt : m < partitionOrder (steps.map PQSEStep.order) := Finset.mem_range.mp hm
  have hm'_lt : m' < partitionOrder (steps.map PQSEStep.order) := Finset.mem_range.mp hm'
  have hbounds : m + i.1 < R ∧ m' + j.1 < R := ⟨by omega, by omega⟩
  simp only [hbounds, and_self, ↓reduceDIte, krylovQSEHamMatrix_apply]
  have hp1 : (A ^ i.1) ((A ^ m) φ₀) = (A ^ (m + i.1)) φ₀ := by
    rw [← mul_apply_eq_comp, ← pow_add, add_comm]
  have hp2 : (A ^ j.1) ((A ^ m') φ₀) = (A ^ (m' + j.1)) φ₀ := by
    rw [← mul_apply_eq_comp, ← pow_add, add_comm]
  rw [hp1, hp2]
  ring

/-- General-basis reconstruction of the `(P+1)`-th QSE overlap matrix `S^{(P)}_{ij}` solely from
entries of the initial order-`R` QSE overlap matrix (Appendix C.3, `main.tex:967`). -/
theorem pqse_general_qseOverlapMatrix_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (φ₀ : E) (steps : List PQSEStep)
    {q R : ℕ} (hbudget : partitionOrder (steps.map PQSEStep.order) + q - 1 ≤ R)
    (i j : Fin q) :
    krylovQSEOverlapMatrix A (pqseState A φ₀ steps) q i j =
      ∑ m ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        ∑ m' ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
          star (accumulatedCoeffs steps m) * accumulatedCoeffs steps m' *
            (if h : m + i.1 < R ∧ m' + j.1 < R then
              krylovQSEOverlapMatrix A φ₀ R ⟨m + i.1, h.1⟩ ⟨m' + j.1, h.2⟩
            else 0) := by
  have h := pqse_general_qseHamMatrix_eq_sum (LinearMap.id (R := ℂ) (M := E)) A φ₀ steps hbudget
    i j
  rw [krylovQSEOverlapMatrix_apply]
  rw [krylovQSEHamMatrix_apply] at h
  simp only [LinearMap.id_coe, id_eq] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  split_ifs with hbounds
  · simp only [krylovQSEHamMatrix_apply, krylovQSEOverlapMatrix_apply, LinearMap.id_coe, id_eq]
  · simp

/-- Literal unconstrained update rule of Eq. (49) (`main.tex:954`) omitting the convolution
constraint `k + m = m''`. -/
def literalUpdateBasisCoeffs (ord : ℕ) (b : ℕ → ℂ) (s : PQSEStep) (_m'' : ℕ) : ℂ :=
  ∑ k ∈ Finset.range s.order, ∑ m ∈ Finset.range ord,
    (if h : k < s.order then s.coeffs ⟨k, h⟩ else 0) * b m

/-- **Formalization Note 4 (counterexample to literal unconstrained Eq. (49), `main.tex:954`)**:
Omitting the constraint `k + m = m''` in Eq. (49) makes `b_{m'', ℛ'}` independent of `m''`. For
`A = diag(1, -1)`, `|φ_0⟩ = (1/√2, 1/√2)`, `c^{(1)} = (1, 0)`, `c^{(2)} = (0, 1)`, the true state
`|ψ_2⟩ = A|φ_0⟩` has `‖ψ_2‖² = 1`, whereas plugging the literal unconstrained Eq. (49) coefficients
into Eq. (50) with `O = I` yields `5 ≠ 1`. -/
theorem literal_eq49_counterexample :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ₀ : EuclideanSpace ℂ (Fin 2)) (s₁ s₂ : PQSEStep),
      let b₁ := accumulatedCoeffs [s₁]
      let b₂_lit := literalUpdateBasisCoeffs (partitionOrder [s₁.order]) b₁ s₂
      let eq50_lit :=
        ∑ m ∈ Finset.range (partitionOrder [s₁.order, s₂.order]),
          ∑ m' ∈ Finset.range (partitionOrder [s₁.order, s₂.order]),
            star (b₂_lit m) * b₂_lit m' * ⟪(A ^ m) φ₀, (A ^ m') φ₀⟫_ℂ
      ⟪pqseState A φ₀ [s₁, s₂], pqseState A φ₀ [s₁, s₂]⟫_ℂ = 1 ∧ eq50_lit = 5 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := D.toEuclideanLin
  let α : ℝ := (Real.sqrt 2)⁻¹
  have hα_sq : α ^ 2 = 1 / 2 := by
    simp only [α, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  let φ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(α : ℂ), (α : ℂ)]
  let s₁ : PQSEStep := ⟨2, by omega, ![1, 0]⟩
  let s₂ : PQSEStep := ⟨2, by omega, ![0, 1]⟩
  have hA0 : (A ^ 0) φ₀ = φ₀ := rfl
  have hA1 : (A ^ 1) φ₀ = WithLp.toLp 2 ![(α : ℂ), -(α : ℂ)] := by
    ext i
    fin_cases i <;>
      simp [A, D, φ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hA2 : (A ^ 2) φ₀ = φ₀ := by
    rw [sq, mul_apply_eq_comp, show A φ₀ = (A ^ 1) φ₀ by simp, hA1]
    ext i
    fin_cases i <;>
      simp [A, D, φ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have h2α : (α : ℂ) * (α : ℂ) + (α : ℂ) * (α : ℂ) = 1 := by
    have hcalc : (α : ℂ) * (α : ℂ) + (α : ℂ) * (α : ℂ) = ((2 * α ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcalc, hα_sq]
    norm_num
  have hφ_norm : ⟪φ₀, φ₀⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [φ₀, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact h2α
  have hA1_norm : ⟪(A ^ 1) φ₀, (A ^ 1) φ₀⟫_ℂ = 1 := by
    rw [hA1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, map_neg,
      Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hneg : (-(α : ℂ)) * (-(α : ℂ)) = (α : ℂ) * (α : ℂ) := by ring
    rw [hneg]
    exact h2α
  have hA0_A1 : ⟪φ₀, (A ^ 1) φ₀⟫_ℂ = 0 := by
    rw [hA1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [φ₀, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hA1_A0 : ⟪(A ^ 1) φ₀, φ₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hA0_A1, map_zero]
  have hstate : pqseState A φ₀ [s₁, s₂] = (A ^ 1) φ₀ := by
    simp only [pqseState, List.foldl_cons, List.foldl_nil, pqseStepApply, trialState_eq_sum,
      krylovBasis_apply, s₁, s₂, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_apply_eq_self, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_smul, zero_smul, add_zero, zero_add]
  have hb₁_0 : accumulatedCoeffs [s₁] 0 = 1 := by
    rw [accumulatedCoeffs_eq_coeff_prod]
    simp [s₁, PQSEStep.toPoly, Fin.sum_univ_two]
  have hb₁_1 : accumulatedCoeffs [s₁] 1 = 0 := by
    rw [accumulatedCoeffs_eq_coeff_prod]
    simp only [s₁, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      PQSEStep.toPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero,
      mul_one, zero_mul, add_zero, Polynomial.coeff_one]
    norm_num
  have hord1 : partitionOrder [s₁.order] = 2 := partitionOrder_singleton s₁.order_pos
  have hord2 : partitionOrder [s₁.order, s₂.order] = 3 :=
    partitionOrder_pair s₁.order_pos s₂.order_pos
  have hb2_lit : ∀ m, literalUpdateBasisCoeffs (partitionOrder [s₁.order])
      (accumulatedCoeffs [s₁]) s₂ m = 1 := by
    intro m
    rw [hord1]
    simp [literalUpdateBasisCoeffs, s₂, Finset.sum_range_succ, hb₁_0, hb₁_1]
  refine ⟨A, φ₀, s₁, s₂, ?_, ?_⟩
  · rw [hstate, hA1_norm]
  · rw [hord2]
    simp only [hb2_lit, star_one, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hA0, hA2, hφ_norm, hA1_norm, hA0_A1, hA1_A0]
    norm_num

end ConvolutionAndGeneralRecon

section HamPowerRecon

/-- Single-step inner-product coefficients `o_{y, r_P} = ∑_{k+l=y} c*_k c_l`
(Appendix C.1, Eqs. (26), (31), (36)). -/
def stepInnerCoeffs (s : PQSEStep) (y : ℕ) : ℂ :=
  ∑ k : Fin s.order, ∑ l : Fin s.order, if k.1 + l.1 = y then star (s.coeffs k) * s.coeffs l else 0

/-- Polynomial identification: `stepInnerCoeffs s y = (conjPoly s.toPoly * s.toPoly).coeff y`. -/
theorem stepInnerCoeffs_eq_coeff (s : PQSEStep) (y : ℕ) :
    stepInnerCoeffs s y = (conjPoly s.toPoly * s.toPoly).coeff y := by
  have h1 : stepInnerCoeffs s y =
      cauchyConv s.order s.order (conjPoly s.toPoly).coeff s.toPoly.coeff y := by
    rw [stepInnerCoeffs, cauchyConv, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [coeff_conjPoly, s.coeff_toPoly, k.2, l.2, ↓reduceDIte]
  rw [h1]
  refine cauchyConv_eq_coeff_mul ?_ (fun j hj ↦ s.coeff_toPoly_eq_zero_of_ge hj) y
  intro i hi
  rw [coeff_conjPoly, s.coeff_toPoly_eq_zero_of_ge hi, star_zero]

/-- Support bound: `stepInnerCoeffs s y = 0` for `2 * s.order - 1 ≤ y`. -/
theorem stepInnerCoeffs_eq_zero_of_ge (s : PQSEStep) {y : ℕ} (hy : 2 * s.order - 1 ≤ y) :
    stepInnerCoeffs s y = 0 := by
  rw [stepInnerCoeffs]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hne : k.1 + l.1 ≠ y := by omega
  simp [hne]

/-- Number of inner-product coefficients `N_P = 2 O(ℛ) - 1 = 2 ∑ r_i - 2 P + 1`
(Appendix C.1, Eq. (34a), `main.tex:850`). -/
def innerCoeffCount (rs : List ℕ) : ℕ :=
  2 * partitionOrder rs - 1

/-- Exact integer formula for `N_P` matching Eq. (34a) (`main.tex:850`):
`N_P = 2 ∑_{i=1}^P r_i - 2 P + 1`. -/
theorem innerCoeffCount_eq_int_formula {rs : List ℕ} (hrs : ∀ x ∈ rs, 1 ≤ x) :
    (innerCoeffCount rs : ℤ) = 2 * (rs.map Int.ofNat).sum - 2 * (rs.length : ℤ) + 1 := by
  have hpos := partitionOrder_pos rs
  have hord := partitionOrder_eq_int_formula hrs
  have hcast : (innerCoeffCount rs : ℤ) = 2 * (partitionOrder rs : ℤ) - 1 := by
    rw [innerCoeffCount, Nat.cast_sub (by omega : 1 ≤ 2 * partitionOrder rs)]
    push_cast
    ring
  linarith

/-- Under the PQSE order constraint `O(ℛ) ≤ R` (`1 ≤ R`), the number of inner-product
coefficients satisfies `1 ≤ N_P ≤ 2 R - 1` (Appendix C.1, `main.tex:864`) and the maximum index
satisfies `N_P - 1 ≤ 2 R - 2`. -/
theorem innerCoeffCount_le_two_mul_sub_one {rs : List ℕ} {R : ℕ}
    (hord : partitionOrder rs ≤ R) :
    1 ≤ innerCoeffCount rs ∧ innerCoeffCount rs ≤ 2 * R - 1 ∧
      innerCoeffCount rs - 1 ≤ 2 * R - 2 := by
  have hpos := partitionOrder_pos rs
  simp only [innerCoeffCount]
  omega

/-- **Formalization Note 3 (off-by-one at `main.tex:873`)**:
When `O(ℛ) = R` (`1 ≤ R`), the count `N_P = 2 R - 1` strictly exceeds `2 R - 2` (it is the
maximum index `N_P - 1` that satisfies `0 ≤ N_P - 1 ≤ 2 R - 2`). -/
theorem innerCoeffCount_exceeds_two_mul_sub_two_at_budget {rs : List ℕ} {R : ℕ}
    (hR : 1 ≤ R) (hord : partitionOrder rs = R) :
    innerCoeffCount rs = 2 * R - 1 ∧ 2 * R - 2 < innerCoeffCount rs := by
  rw [innerCoeffCount, hord]
  exact ⟨rfl, by omega⟩

/-- One update step of the Hamiltonian-power inner-product coefficients
`{o_{m, ℛ}} ↦ {o_{m', ℛ'}}` (Appendix C.1, Eq. (35)). -/
def updateInnerCoeffs (cnt : ℕ) (o : ℕ → ℂ) (s : PQSEStep) : ℕ × (ℕ → ℂ) :=
  (cnt + 2 * s.order - 2, cauchyConv (2 * s.order - 1) cnt (stepInnerCoeffs s) o)

/-- Iteratively updated Hamiltonian-power inner-product coefficients `o_{m, ℛ}` after `P` PQSE
steps (Appendix C.1, Eqs. (26), (34), (35)). -/
def accumulatedInnerCoeffs (steps : List PQSEStep) (m : ℕ) : ℂ :=
  (steps.foldl (fun st s ↦ updateInnerCoeffs st.1 st.2 s)
    (1, fun k ↦ if k = 0 then 1 else 0)).2 m

private lemma foldl_updateInnerCoeffs_spec (steps : List PQSEStep) :
    let st := steps.foldl (fun st s ↦ updateInnerCoeffs st.1 st.2 s)
      (1, fun k ↦ if k = 0 then 1 else 0)
    st.1 = innerCoeffCount (steps.map PQSEStep.order) ∧
      ∀ m, st.2 m =
        (conjPoly (steps.map PQSEStep.toPoly).prod * (steps.map PQSEStep.toPoly).prod).coeff m := by
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [innerCoeffCount], fun m ↦ ?_⟩
    cases m <;> simp [Polynomial.coeff_one]
  | append_singleton l s ih =>
    rcases ih with ⟨hcnt, hcoeff⟩
    set st_l := l.foldl (fun st t ↦ updateInnerCoeffs st.1 st.2 t)
      (1, fun k ↦ if k = 0 then 1 else 0)
    have hstep_fold :
        (l ++ [s]).foldl (fun st t ↦ updateInnerCoeffs st.1 st.2 t)
          (1, fun k ↦ if k = 0 then 1 else 0) =
        updateInnerCoeffs st_l.1 st_l.2 s := by
      simp [st_l, List.foldl_append]
    rw [hstep_fold]
    have hl_ge : ∀ m, innerCoeffCount (l.map PQSEStep.order) ≤ m →
        (conjPoly (l.map PQSEStep.toPoly).prod * (l.map PQSEStep.toPoly).prod).coeff m = 0 := by
      intro m hm
      have hpos := partitionOrder_pos (l.map PQSEStep.order)
      have hge : partitionOrder (l.map PQSEStep.order) +
          partitionOrder (l.map PQSEStep.order) - 1 ≤ m := by
        simp only [innerCoeffCount] at hm
        omega
      have hp_zero : ∀ i, partitionOrder (l.map PQSEStep.order) ≤ i →
          (l.map PQSEStep.toPoly).prod.coeff i = 0 := by
        intro i hi
        rw [← accumulatedCoeffs_eq_coeff_prod]
        exact accumulatedCoeffs_eq_zero_of_ge l hi
      have hcp_zero : ∀ i, partitionOrder (l.map PQSEStep.order) ≤ i →
          (conjPoly (l.map PQSEStep.toPoly).prod).coeff i = 0 := by
        intro i hi
        rw [coeff_conjPoly, hp_zero i hi, star_zero]
      rw [← cauchyConv_eq_coeff_mul hcp_zero hp_zero]
      exact cauchyConv_eq_zero_of_ge hpos hpos _ _ hge
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [hcnt]
      simp only [updateInnerCoeffs, innerCoeffCount, List.map_append, List.map_singleton,
        partitionOrder_concat]
      have h1 := partitionOrder_pos (l.map PQSEStep.order)
      have h2 := s.order_pos
      omega
    · have hs_eq : stepInnerCoeffs s = (conjPoly s.toPoly * s.toPoly).coeff :=
        funext (stepInnerCoeffs_eq_coeff s)
      have ho_eq : st_l.2 =
          (conjPoly (l.map PQSEStep.toPoly).prod * (l.map PQSEStep.toPoly).prod).coeff :=
        funext hcoeff
      have hs_ge : ∀ i, 2 * s.order - 1 ≤ i → (conjPoly s.toPoly * s.toPoly).coeff i = 0 := by
        intro i hi
        rw [← stepInnerCoeffs_eq_coeff]
        exact stepInnerCoeffs_eq_zero_of_ge s hi
      rw [hcnt, ho_eq]
      simp only [updateInnerCoeffs]
      rw [hs_eq, cauchyConv_eq_coeff_mul hs_ge hl_ge,
        List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, conjPoly_mul]
      exact congr_arg (fun p : Polynomial ℂ ↦ p.coeff m) (by ring)

/-- Polynomial identification of `accumulatedInnerCoeffs`:
`o_{m, ℛ}` is the `m`-th coefficient of `conjPoly(∏ p_k) * (∏ p_k)`. -/
theorem accumulatedInnerCoeffs_eq_coeff_prod (steps : List PQSEStep) (m : ℕ) :
    accumulatedInnerCoeffs steps m =
      (conjPoly (steps.map PQSEStep.toPoly).prod *
        (steps.map PQSEStep.toPoly).prod).coeff m :=
  (foldl_updateInnerCoeffs_spec steps).2 m

/-- Reconciliation between Appendix C.1 (`o_{m, ℛ}`) and Appendix C.3 (`b_{a, ℛ}`):
`o_{m, ℛ} = ∑_{a, a' < O(ℛ), a + a' = m} b*_{a, ℛ} b_{a', ℛ}`. -/
theorem accumulatedInnerCoeffs_eq_autocorrelation (steps : List PQSEStep) (m : ℕ) :
    accumulatedInnerCoeffs steps m =
      ∑ a ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
        ∑ a' ∈ Finset.range (partitionOrder (steps.map PQSEStep.order)),
          if a + a' = m then
            star (accumulatedCoeffs steps a) * accumulatedCoeffs steps a'
          else 0 := by
  rw [accumulatedInnerCoeffs_eq_coeff_prod]
  have hp_zero : ∀ i, partitionOrder (steps.map PQSEStep.order) ≤ i →
      (steps.map PQSEStep.toPoly).prod.coeff i = 0 := by
    intro i hi
    rw [← accumulatedCoeffs_eq_coeff_prod]
    exact accumulatedCoeffs_eq_zero_of_ge steps hi
  have hcp_zero : ∀ i, partitionOrder (steps.map PQSEStep.order) ≤ i →
      (conjPoly (steps.map PQSEStep.toPoly).prod).coeff i = 0 := by
    intro i hi
    rw [coeff_conjPoly, hp_zero i hi, star_zero]
  rw [← cauchyConv_eq_coeff_mul hcp_zero hp_zero, cauchyConv]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  simp only [coeff_conjPoly, accumulatedCoeffs_eq_coeff_prod]

/-- Every Hamiltonian-power inner-product coefficient `o_{m, ℛ}` is real (vanishing imaginary
part). -/
theorem im_accumulatedInnerCoeffs (steps : List PQSEStep) (m : ℕ) :
    (accumulatedInnerCoeffs steps m).im = 0 := by
  have hconj : starRingEnd ℂ (accumulatedInnerCoeffs steps m) =
      accumulatedInnerCoeffs steps m := by
    rw [accumulatedInnerCoeffs_eq_coeff_prod]
    change star _ = _
    rw [← coeff_conjPoly, conjPoly_mul]
    have hinv : conjPoly (conjPoly (steps.map PQSEStep.toPoly).prod) =
        (steps.map PQSEStep.toPoly).prod := by
      ext n
      simp [coeff_conjPoly]
    rw [hinv, mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Master Hamiltonian-Power Moment Reconstruction Theorem (Appendix C.1, Eqs. (22)–(23), (38))**:
For any symmetric operator `H`, reference state `|φ_0⟩`, PQSE step sequence `steps`, and power
`d : ℕ`:
`⟨ψ_P | H^d | ψ_P⟩ = ∑_{m=0}^{N_P - 1} o_{m, ℛ} ⟨φ_0 | H^{d + m} | φ_0⟩`. -/
theorem pqse_hamPower_expectation_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E)
    (steps : List PQSEStep) (d : ℕ) :
    ⟪pqseState H φ₀ steps, (H ^ d) (pqseState H φ₀ steps)⟫_ℂ =
      ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
        accumulatedInnerCoeffs steps m * hamPowerMoment H φ₀ (d + m) := by
  set ord := partitionOrder (steps.map PQSEStep.order)
  rw [pqse_observable_reconstruction H (H ^ d) φ₀ steps]
  have hterm : ∀ a a', ⟪(H ^ a) φ₀, (H ^ d) ((H ^ a') φ₀)⟫_ℂ =
      hamPowerMoment H φ₀ (d + (a + a')) := by
    intro a a'
    rw [(isSymmetric_pow hH a) φ₀ ((H ^ d) ((H ^ a') φ₀)), ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← pow_add, ← pow_add, hamPowerMoment_eq]
    have hexp : a + d + a' = d + (a + a') := by omega
    rw [hexp]
  simp only [hterm]
  have hbound : ∀ a ∈ Finset.range ord, ∀ a' ∈ Finset.range ord,
      a + a' ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)) := by
    intro a ha a' ha'
    have ha1 := Finset.mem_range.mp ha
    have ha2 := Finset.mem_range.mp ha'
    have hpos := partitionOrder_pos (steps.map PQSEStep.order)
    exact Finset.mem_range.mpr (by simp only [innerCoeffCount]; omega)
  calc ∑ a ∈ Finset.range ord, ∑ a' ∈ Finset.range ord,
        star (accumulatedCoeffs steps a) * accumulatedCoeffs steps a' *
          hamPowerMoment H φ₀ (d + (a + a'))
      = ∑ a ∈ Finset.range ord, ∑ a' ∈ Finset.range ord,
          ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
            if a + a' = m then
              star (accumulatedCoeffs steps a) * accumulatedCoeffs steps a' *
                hamPowerMoment H φ₀ (d + m)
            else 0 := by
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun a' ha' ↦ ?_
        have hmem := hbound a ha a' ha'
        rw [Finset.sum_ite_eq _ (a + a')]
        simp only [hmem, ↓reduceIte]
    _ = ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
          (∑ a ∈ Finset.range ord, ∑ a' ∈ Finset.range ord,
            if a + a' = m then
              star (accumulatedCoeffs steps a) * accumulatedCoeffs steps a'
            else 0) * hamPowerMoment H φ₀ (d + m) := by
        conv_lhs =>
          arg 2
          ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
          accumulatedInnerCoeffs steps m * hamPowerMoment H φ₀ (d + m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← accumulatedInnerCoeffs_eq_autocorrelation]

/-- Reconstruction of the `(P+1)`-th Hamiltonian-power QSE overlap matrix `S^{\{P+1\}}_{ij}`
(Appendix C.1, Eqs. (23) and (38)):
`S^{\{P+1\}}_{ij} = ∑_{m=0}^{N_P - 1} o_{m, ℛ} ⟨φ_0 | H^{i + j + m} | φ_0⟩`,
with maximum moment exponent `i + j + m ≤ 2 R - 2` when `O(ℛ) + q - 1 ≤ R`. -/
theorem pqse_ham_overlap_matrix_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E)
    (steps : List PQSEStep) (q : ℕ) (i j : Fin q) :
    krylovQSEOverlapMatrix H (pqseState H φ₀ steps) q i j =
      ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
        accumulatedInnerCoeffs steps m * hamPowerMoment H φ₀ (i.1 + j.1 + m) := by
  rw [krylovQSEOverlapMatrix_self_apply hH, hamPowerMoment_eq,
    pqse_hamPower_expectation_eq_sum hH φ₀ steps (i.1 + j.1)]

/-- Repaired reconstruction of the `(P+1)`-th Hamiltonian-power QSE Hamiltonian matrix
`H^{\{P+1\}}_{ij}` (Appendix C.1, repaired Eq. (22)):
`H^{\{P+1\}}_{ij} = ∑_{m=0}^{N_P - 1} o_{m, ℛ} ⟨φ_0 | H^{i + j + 1 + m} | φ_0⟩
                  = ∑_{m'=1}^{N_P} o_{m' - 1, ℛ} ⟨φ_0 | H^{i + j + m'} | φ_0⟩`. -/
theorem pqse_ham_matrix_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric) (φ₀ : E)
    (steps : List PQSEStep) (q : ℕ) (i j : Fin q) :
    krylovQSEHamMatrix H H (pqseState H φ₀ steps) q i j =
      ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
        accumulatedInnerCoeffs steps m * hamPowerMoment H φ₀ (i.1 + j.1 + 1 + m) ∧
    krylovQSEHamMatrix H H (pqseState H φ₀ steps) q i j =
      ∑ m' ∈ Finset.Icc 1 (innerCoeffCount (steps.map PQSEStep.order)),
        accumulatedInnerCoeffs steps (m' - 1) * hamPowerMoment H φ₀ (i.1 + j.1 + m') := by
  have h1 : krylovQSEHamMatrix H H (pqseState H φ₀ steps) q i j =
      ∑ m ∈ Finset.range (innerCoeffCount (steps.map PQSEStep.order)),
        accumulatedInnerCoeffs steps m * hamPowerMoment H φ₀ (i.1 + j.1 + 1 + m) := by
    rw [krylovQSEHamMatrix_self_apply hH, hamPowerMoment_eq,
      pqse_hamPower_expectation_eq_sum hH φ₀ steps (i.1 + j.1 + 1)]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m₁ _ m₂ _ h
    omega
  · intro m' hm'
    rw [Finset.mem_Icc] at hm'
    exact ⟨m' - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _
    simp only [Nat.add_sub_cancel]
    have hexp : i.1 + j.1 + 1 + m = i.1 + j.1 + (m + 1) := by omega
    rw [hexp]

/-- Moment exponent bounds for QSE matrices and the energy variance (Sec. 2.2.1 `main.tex:329–333`
and Appendix C.1):
under `O(ℛ) + q - 1 ≤ R`, `S^{\{P+1\}}_{ij}` uses moments `≤ 2 R - 2` and `H^{\{P+1\}}_{ij}` uses
moments `≤ 2 R - 1`. -/
theorem pqse_moment_exponent_bounds (steps : List PQSEStep) {q R : ℕ}
    (hbudget : partitionOrder (steps.map PQSEStep.order) + q - 1 ≤ R)
    (i j : Fin q) {m : ℕ} (hm : m < innerCoeffCount (steps.map PQSEStep.order)) :
    i.1 + j.1 + m ≤ 2 * R - 2 ∧ i.1 + j.1 + 1 + m ≤ 2 * R - 1 := by
  have hpos := partitionOrder_pos (steps.map PQSEStep.order)
  simp only [innerCoeffCount] at hm
  omega

/-- Variance moment exponent bound (Sec. 2.2.1, `main.tex:333`):
when `O(ℛ) ≤ R`, every moment index `2 + m` entering `⟨ψ_P | H² | ψ_P⟩` satisfies `2 + m ≤ 2 R`
(at most one additional moment `⟨φ_0 | H^{2R} | φ_0⟩` beyond order-`R` QSE). -/
theorem pqse_variance_max_moment_index (steps : List PQSEStep) {R : ℕ}
    (hord : partitionOrder (steps.map PQSEStep.order) ≤ R)
    {m : ℕ} (hm : m < innerCoeffCount (steps.map PQSEStep.order)) :
    2 + m ≤ 2 * R := by
  have hpos := partitionOrder_pos (steps.map PQSEStep.order)
  simp only [innerCoeffCount] at hm
  omega

/-- **Formalization Note 3 (counterexample to unshifted literal Eq. (22), `main.tex:811`)**:
Using the same coefficients `o_m` starting at `m = 1` without shifting `o_{m - 1}` yields `0`
instead of `⟨φ_0 | H | φ_0⟩ = 1` for `H = diag(1, -1)`, `|φ_0⟩ = |0⟩`, `P = 1`, `r_1 = 1`,
`c = [1]`. -/
theorem literal_eq22_unshifted_counterexample :
    ∃ (H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ₀ : EuclideanSpace ℂ (Fin 2)) (s₁ : PQSEStep),
      H.IsSymmetric ∧
      krylovQSEHamMatrix H H (pqseState H φ₀ [s₁]) 1 0 0 = 1 ∧
      (∑ m ∈ Finset.Icc 1 (innerCoeffCount [s₁.order]),
        accumulatedInnerCoeffs [s₁] m * hamPowerMoment H φ₀ m) = 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hD : D.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  let H : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := D.toEuclideanLin
  have hH : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  let φ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s₁ : PQSEStep := ⟨1, by omega, ![1]⟩
  have hstate : pqseState H φ₀ [s₁] = φ₀ := by
    simp [pqseState, pqseStepApply, trialState_eq_sum, krylovBasis_apply, s₁]
  have hHφ : H φ₀ = φ₀ := by
    ext i
    fin_cases i <;>
      simp [H, D, φ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hval : krylovQSEHamMatrix H H (pqseState H φ₀ [s₁]) 1 0 0 = 1 := by
    rw [hstate, krylovQSEHamMatrix_apply]
    simp only [Fin.val_zero, pow_zero, one_apply_eq_self, hHφ,
      EuclideanSpace.inner_eq_star_dotProduct, φ₀, dotProduct, Fin.sum_univ_two]
    simp
  have ho1 : accumulatedInnerCoeffs [s₁] 1 = 0 := by
    rw [accumulatedInnerCoeffs_eq_coeff_prod]
    simp [s₁, PQSEStep.toPoly, conjPoly, Polynomial.coeff_one]
  have hcnt1 : innerCoeffCount [s₁.order] = 1 := by
    rw [innerCoeffCount, partitionOrder_singleton s₁.order_pos]
    simp [s₁]
  refine ⟨H, φ₀, s₁, hH, hval, ?_⟩
  rw [hcnt1, Finset.Icc_self, Finset.sum_singleton, ho1, zero_mul]

end HamPowerRecon

section ResourceCost

/-- Operation count to compute `{o_{y, r_P}}` in Eq. (36) (`main.tex:875`):
exact number of `(k, l)` pairs is `r_P²`, bounded by `R²` when `r_P ≤ R`. -/
theorem stepInnerCoeffs_pair_count {rP R : ℕ} (h : rP ≤ R) :
    Fintype.card (Fin rP × Fin rP) = rP ^ 2 ∧ rP ^ 2 ≤ R ^ 2 := by
  refine ⟨by simp [sq], Nat.pow_le_pow_left h 2⟩

/-- Operation count to update `{o_{m', ℛ'}}` in Eq. (35) (`main.tex:875`):
exact number of `(y, m)` pairs is `(2 r_P - 1) N_{P-1} ≤ (2 R - 1)²` whenever `r_P ≤ R` and
`N_{P-1} ≤ 2 R - 1`. -/
theorem updateInnerCoeffs_pair_count {rP Nprev R : ℕ} (hr : rP ≤ R) (hN : Nprev ≤ 2 * R - 1) :
    (2 * rP - 1) * Nprev ≤ (2 * R - 1) ^ 2 := by
  have h1 : 2 * rP - 1 ≤ 2 * R - 1 := by omega
  calc (2 * rP - 1) * Nprev
      ≤ (2 * R - 1) * (2 * R - 1) := Nat.mul_le_mul h1 hN
    _ = (2 * R - 1) ^ 2 := (sq _).symm

/-- Number of distinct Hankel diagonals in an `r × r` matrix is `2 r - 1` (`1 ≤ r`), so building
both `S` and `H` from `N_P`-term inner-product sums uses at most `4 r N_P` multiply-add steps
(Appendix C.2, `main.tex:877–880`). -/
theorem hankel_construction_ops_le (r NP : ℕ) :
    2 * (2 * r - 1) * NP ≤ 4 * r * NP := by
  have h : 2 * (2 * r - 1) ≤ 4 * r := by omega
  exact Nat.mul_le_mul_right NP h

/-- Per-iteration classical cost bound `C(P)` covering all candidate orders `2 ≤ r ≤ R - A + 1`
permitted by Eq. (37) (`O(ℛ) + r - 1 ≤ R`, with `A = O(ℛ) ≥ 1`) (Appendix C.2, Eq. (39),
`main.tex:884`). -/
def pqseIterationCost (R A NP : ℕ) (w : ℝ) : ℝ :=
  (R : ℝ) ^ 2 + ∑ r ∈ Finset.Icc 2 (R - A + 1), (4 * (r : ℝ) * (NP : ℝ) + w * (r : ℝ) ^ 3)

/-- Literal Eq. (39) upper-limit expression summing `r` from `2` to `R - A` (`main.tex:884`). -/
def literalPQSEIterationCost (R A NP : ℕ) (w : ℝ) : ℝ :=
  (R : ℝ) ^ 2 + ∑ r ∈ Finset.Icc 2 (R - A), (4 * (r : ℝ) * (NP : ℝ) + w * (r : ℝ) ^ 3)

/-- The literal Eq. (39) sum is bounded above by the full permitted-range `pqseIterationCost`. -/
theorem literalPQSEIterationCost_le (R A NP : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    literalPQSEIterationCost R A NP w ≤ pqseIterationCost R A NP w := by
  rw [literalPQSEIterationCost, pqseIterationCost]
  have hsum :
      ∑ r ∈ Finset.Icc 2 (R - A), (4 * (r : ℝ) * (NP : ℝ) + w * (r : ℝ) ^ 3) ≤
        ∑ r ∈ Finset.Icc 2 (R - A + 1), (4 * (r : ℝ) * (NP : ℝ) + w * (r : ℝ) ^ 3) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ _)) ?_
    intro r _ _
    positivity
  linarith

/-- Explicit non-asymptotic `𝒪(R⁴)` upper bound on `pqseIterationCost` (Appendix C.2,
`main.tex:884–891`):
for all `1 ≤ R`, `1 ≤ A`, `N_P ≤ 2 R - 1`, and `0 ≤ w`,
`C(P) ≤ (9 + w) R⁴`. -/
theorem pqseIterationCost_le {R A NP : ℕ} (hR : 1 ≤ R) (hA : 1 ≤ A) (hNP : NP ≤ 2 * R - 1)
    {w : ℝ} (hw : 0 ≤ w) :
    pqseIterationCost R A NP w ≤ (9 + w) * (R : ℝ) ^ 4 := by
  have hM : R - A + 1 ≤ R := by omega
  have hR_pos : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hNP_le : (NP : ℝ) ≤ 2 * (R : ℝ) := by
    have : NP ≤ 2 * R := by omega
    exact_mod_cast this
  have hsum_le :
      ∑ r ∈ Finset.Icc 2 (R - A + 1), (4 * (r : ℝ) * (NP : ℝ) + w * (r : ℝ) ^ 3) ≤
        ∑ _r ∈ Finset.Icc 2 (R - A + 1), (8 * (R : ℝ) ^ 2 + w * (R : ℝ) ^ 3) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_le_nat : r ≤ R := (Finset.mem_Icc.mp hr).2.trans hM
    have hr_le : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_le_nat
    have hterm1 : 4 * (r : ℝ) * (NP : ℝ) ≤ 8 * (R : ℝ) ^ 2 := by
      have : 4 * (r : ℝ) * (NP : ℝ) ≤ 4 * (R : ℝ) * (2 * (R : ℝ)) := by
        gcongr
      linarith
    have hterm2 : w * (r : ℝ) ^ 3 ≤ w * (R : ℝ) ^ 3 := by
      gcongr
    linarith
  have hcard : ((Finset.Icc 2 (R - A + 1)).card : ℝ) ≤ (R : ℝ) := by
    have hc : (Finset.Icc 2 (R - A + 1)).card ≤ R := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hc
  rw [pqseIterationCost]
  have hsum_const :
      ∑ _r ∈ Finset.Icc 2 (R - A + 1), (8 * (R : ℝ) ^ 2 + w * (R : ℝ) ^ 3) =
        ((Finset.Icc 2 (R - A + 1)).card : ℝ) * (8 * (R : ℝ) ^ 2 + w * (R : ℝ) ^ 3) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hstep1 :
      ((Finset.Icc 2 (R - A + 1)).card : ℝ) * (8 * (R : ℝ) ^ 2 + w * (R : ℝ) ^ 3) ≤
        (R : ℝ) * (8 * (R : ℝ) ^ 2 + w * (R : ℝ) ^ 3) := by
    gcongr
  have hR_le_sq : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  have hR2_le_3 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by nlinarith
  have hR3_le_4 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 4 := by nlinarith
  have hR2_le_4 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := hR2_le_3.trans hR3_le_4
  nlinarith

/-- Asymptotic `𝒪(R⁴)` scaling of the per-iteration classical PQSE cost (Sec. 2.2.1 `main.tex:343`
and Appendix C.2 `main.tex:890`). -/
theorem pqseIterationCost_isBigO {w : ℝ} (hw : 0 ≤ w) :
    (fun R : ℕ ↦ pqseIterationCost R 1 (2 * R - 1) w) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (9 + w) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  have hnonneg : 0 ≤ pqseIterationCost R 1 (2 * R - 1) w := by
    rw [pqseIterationCost]
    refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ ↦ ?_)
    positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  exact pqseIterationCost_le hR le_rfl le_rfl hw

/-- Total classical cost bound over `B` partitions (Appendix C.2, `main.tex:892–894`):
bounded by `B * (9 + w) * R⁴` in general, and by `(9 + w) * R⁵` when `B ≤ R - 1` (as guaranteed
for `pqseRun`). -/
theorem pqseTotalCost_le {B R : ℕ} (hR : 1 ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (A NP : Fin B → ℕ) (hA : ∀ k, 1 ≤ A k) (hNP : ∀ k, NP k ≤ 2 * R - 1) :
    (∑ k : Fin B, pqseIterationCost R (A k) (NP k) w) ≤ (B : ℝ) * ((9 + w) * (R : ℝ) ^ 4) := by
  calc ∑ k : Fin B, pqseIterationCost R (A k) (NP k) w
      ≤ ∑ _k : Fin B, ((9 + w) * (R : ℝ) ^ 4) :=
        Finset.sum_le_sum fun k _ ↦ pqseIterationCost_le hR (hA k) (hNP k) hw
    _ = (B : ℝ) * ((9 + w) * (R : ℝ) ^ 4) := by simp

end ResourceCost

end Papers.arxiv_2403_08868
