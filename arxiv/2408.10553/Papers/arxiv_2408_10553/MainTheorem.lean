module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Guanzhong Li, Lvzhou Li,
   "Implementation of Continuous-Time Quantum Walk on Sparse Graph", arXiv:2408.10553,
   https://arxiv.org/abs/2408.10553, DOI: https://doi.org/10.1103/PhysRevA.110.052215. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10553.Defs
public import Papers.arxiv_2408_10553.GraphDecomposition
public import Papers.arxiv_2408_10553.MultiControlled
public import Papers.arxiv_2408_10553.ProductFormula
public import Papers.arxiv_2408_10553.StarCTQW

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem and Non-Vacuity Witnesses (`arXiv:2408.10553`, Theorem 2 & Algorithm 1)

Formalization of Algorithm 1 and Theorem 2 in Zhaoyang Chen,
Guanzhong Li, and Lvzhou Li, *Implementation of Continuous-Time Quantum Walk on Sparse Graph*
(`arXiv:2408.10553`, Sections 2–3), together with non-degenerate intended-domain joint
non-vacuity witnesses for every headline theorem and lemma.

## Main results

- `Papers.arxiv_2408_10553.ctqw_sparse_graph_implementation` (Theorem 2 / Algorithm 1):
  there exists a universal constant `C₀ > 0` such that for any `d`-sparse graph `G` on `N = 2^n`
  vertices, `H = γ A`, `k ≥ 1`, `0 < ε ≤ 1`, and `1 ≤ 12 d 5^(k-1) ‖H‖ t`, there exists an
  elementary `(n + 1)`-qubit quantum circuit `C` cleanly implementing a unitary `U` with one
  ancilla qubit such that `‖U - e^{-i H t}‖ ≤ ε` in spectral norm and
  `C.length ≤ C₀ * d^(3 + 1/(2k)) * 5^(2k) * (‖H‖ t)^(1 + 1/(2k)) * N * log N / ε^(1/(2k))`.
- `Papers.arxiv_2408_10553.ctqw_sparse_graph_witness_cycleFour`: concrete non-degenerate
  intended-domain joint-hypothesis witness on the 4-vertex 2-regular cycle graph `C₄` (`Q₂`)
  with `n = 2`, `N = 4`, `d = 2`, `k = 1`, `γ = 1`, `t = 1`, `ε = 1/2`.
- `Papers.arxiv_2408_10553.star_ctqw_witness_nonconnected`: concrete non-degenerate witness
  for Theorem 6 on a disconnected 4-vertex star graph (`c = 00`, `V' = {01, 10}`, isolated `11`).
- `Papers.arxiv_2408_10553.sparse_qsp_witness_bellState`: concrete non-degenerate witness for
  Lemma 5 preparing the 2-qubit Bell state `(|00⟩ + |11⟩) / √2`.
-/

public section

namespace Papers.arxiv_2408_10553

open Matrix Complex Cslib.Quantum SimpleGraph

/-! ### Theorem 2 / Algorithm 1: Sparse-Graph CTQW Implementation -/

/-- **Theorem 2 / Algorithm 1 (`arXiv:2408.10553`, `main.tex:123-126`):**
There exists a universal constant `C₀ > 0` (independent of `n, d, k, G, γ, t, ε`) such that for
any `d`-sparse simple graph `G` on `N = 2^n` vertices (`Fin n → Bool`), Hamiltonian `H = γ A`,
arbitrary positive integer `k ≥ 1`, and `0 < ε ≤ 1 ≤ 12 d 5^(k-1) ‖H‖ t`, there exists an
elementary `(n + 1)`-qubit quantum circuit `C` (using 1- and 2-qubit elementary gates and a
single ancilla qubit) cleanly implementing a unitary `U` such that:
1. `‖U - e^{-i H t}‖ ≤ ε` in spectral norm (in fact `< ε`), and
2. `(C.length : ℝ) ≤ C₀ * d^(3 + 1/(2k)) * 5^(2k) * (‖H‖ t)^(1 + 1/(2k)) * N * log N / ε^(1/(2k))`.
-/
theorem ctqw_sparse_graph_implementation :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n d k : ℕ) (G : SimpleGraph (Fin n → Bool)) [DecidableRel G.Adj] (γ t ε : ℝ),
        (∀ v : Fin n → Bool, G.degree v ≤ d) →
        1 ≤ k →
        0 < ε →
        ε ≤ 1 →
        let H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (γ : ℂ) • G.adjMatrix ℂ
        1 ≤ 12 * (d : ℝ) * (5 : ℝ) ^ (k - 1) * spectralOpNorm H * t →
        ∃ (C : Circuit (n + 1)) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ),
          IsElementaryCircuit C ∧
          ImplementsWithAncilla C U ∧
          spectralOpNorm ((U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - ctqwMatrix G γ t) ≤ ε ∧
          (C.length : ℝ) ≤
            C₀ * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
              (spectralOpNorm H * t) ^ (1 + 1 / (2 * k : ℝ)) *
              ((2 ^ n : ℕ) : ℝ) * Real.log ((2 ^ n : ℕ) : ℝ) /
              ε ^ (1 / (2 * k : ℝ)) := by
  refine ⟨4000000, by norm_num, ?_⟩
  intro n d k G _ γ t ε hsparse hk hε_pos hε_le H hcond
  -- Deduce `1 ≤ d`, `0 < ‖H‖`, `0 < t`, and `1 ≤ n` automatically from `hcond`!
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdeq : d = 0 := by omega
    subst hdeq
    simp at hcond
    linarith
  have hH_pos : 0 < spectralOpNorm H := by
    by_contra hle
    push Not at hle
    have h0 : spectralOpNorm H = 0 := le_antisymm hle (spectralOpNorm_nonneg H)
    rw [h0] at hcond
    norm_num at hcond
  have ht_pos : 0 < t := by
    by_contra hle
    push Not at hle
    have hnonpos : 12 * (d : ℝ) * (5 : ℝ) ^ (k - 1) * spectralOpNorm H * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hn : 1 ≤ n := by
    by_contra hn0
    have hneq : n = 0 := by omega
    subst hneq
    have hA0 : G.adjMatrix ℂ = 0 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp [SimpleGraph.adjMatrix_apply]
    have hH0 : H = 0 := by simp [H, hA0]
    rw [hH0, spectralOpNorm_zero] at hH_pos
    exact lt_irrefl 0 hH_pos
  -- Steps 1 & 2: Decompose `G` into `m = 6 * d` star forests `SF j ≤ G` summing to `G.adjMatrix ℂ`.
  obtain ⟨SF, hSF_le, hSF_sum⟩ := star_forest_decomposition G hsparse
  let Hj : Fin (6 * d) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun j ↦ (γ : ℂ) • @SimpleGraph.adjMatrix ℂ (Fin n → Bool) (SF j).graph (SF j).decAdj _ _
  have hHj_sum : ∑ j : Fin (6 * d), Hj j = H := by
    simp only [Hj, ← Finset.smul_sum, ← hSF_sum, H]
  have hHj_herm : ∀ j : Fin (6 * d), (Hj j).IsHermitian := fun j ↦
    @isHermitian_smul_adjMatrix (Fin n → Bool) (SF j).graph (SF j).decAdj γ
  have hHj_bound : ∀ j : Fin (6 * d),
      spectralOpNorm (Hj j) ≤ spectralOpNorm (∑ i : Fin (6 * d), Hj i) := by
    intro j
    rw [hHj_sum]
    exact @spectralOpNorm_smul_adjMatrix_le_of_le (Fin n → Bool) _ _ (SF j).graph G
      (SF j).decAdj _ (hSF_le j) γ
  have hcond_pf : 1 ≤ 2 * ((6 * d : ℕ) : ℝ) * (5 : ℝ) ^ (k - 1) *
      spectralOpNorm (∑ i : Fin (6 * d), Hj i) * t := by
    rw [hHj_sum]
    push_cast
    linarith
  -- Step 4 (Product Formula, Lemma 1): approximate `e^{-i H t}` by a product `L` of star-forest
  -- CTQWs.
  obtain ⟨L, hL_len, hL_err⟩ :=
    product_formula_bound hk Hj hHj_herm hHj_bound hε_pos hε_le hcond_pf
  rw [hHj_sum] at hL_len hL_err
  -- Step 3: Implement every factor `(j, s) ∈ L` via `ctqw_on_star_forest`, reusing 1 ancilla qubit!
  have hbuild : ∀ K : List (Fin (6 * d) × ℝ),
      ∃ (C : Circuit (n + 1)),
        IsElementaryCircuit C ∧
        C.length ≤ K.length * (4500 * 2 ^ n * n) ∧
        ImplementsWithAncilla C
          ⟨evalExpProduct Hj K, evalExpProduct_mem_unitaryGroup hHj_herm K⟩ := by
    intro K
    induction K with
    | nil =>
      refine ⟨[], isElementaryCircuit_nil, by simp, ?_⟩
      have h1 : (⟨evalExpProduct Hj ([] : List (Fin (6 * d) × ℝ)),
          evalExpProduct_mem_unitaryGroup hHj_herm []⟩ :
          Matrix.unitaryGroup (Fin n → Bool) ℂ) = 1 := Subtype.ext (evalExpProduct_nil Hj)
      rw [h1]
      exact implementsWithAncilla_nil
    | cons p K ih =>
      obtain ⟨CK, hCK_elem, hCK_len, hCK_impl⟩ := ih
      obtain ⟨Cp, hCp_elem, hCp_len, hCp_impl⟩ := ctqw_on_star_forest hn (SF p.1) γ p.2
      refine ⟨CK ++ Cp, isElementaryCircuit_append hCK_elem hCp_elem, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]
        omega
      · have hmul_eq :
            (⟨@ctqwMatrix (Fin n → Bool) _ _ (SF p.1).graph (SF p.1).decAdj γ p.2,
              @ctqwMatrix_mem_unitaryGroup (Fin n →
                Bool) _ _ (SF p.1).graph (SF p.1).decAdj γ p.2⟩ *
            ⟨evalExpProduct Hj K, evalExpProduct_mem_unitaryGroup hHj_herm K⟩ :
              Matrix.unitaryGroup (Fin n → Bool) ℂ) =
            ⟨evalExpProduct Hj (p :: K), evalExpProduct_mem_unitaryGroup hHj_herm (p :: K)⟩ := by
          apply Subtype.ext
          simp only [Submonoid.coe_mul, evalExpProduct_cons]
          congr 1
          rw [@ctqwMatrix_eq_exp_smul (Fin n → Bool) _ _ (SF p.1).graph (SF p.1).decAdj γ p.2]
        rw [← hmul_eq]
        exact hCK_impl.append hCp_impl
  obtain ⟨C, hC_elem, hC_len, hC_impl⟩ := hbuild L
  let U : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨evalExpProduct Hj L, evalExpProduct_mem_unitaryGroup hHj_herm L⟩
  refine ⟨C, U, hC_elem, hC_impl, ?_, ?_⟩
  · -- Spectral-norm error `≤ ε` (strictly `< ε` from Lemma 1):
    have hctqw : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) = ctqwMatrix G γ t :=
      (ctqwMatrix_eq_exp_smul G γ t).symm
    rw [← hctqw]
    exact hL_err.le
  · -- Gate complexity bound:
    set N : ℝ := ((2 ^ n : ℕ) : ℝ)
    set Λt : ℝ := spectralOpNorm H * t
    have hΛt_pos : 0 < Λt := mul_pos hH_pos ht_pos
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hlogN : Real.log N = (n : ℝ) * Real.log 2 := by
      simp only [N, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn_le_logN : (n : ℝ) ≤ 2 * Real.log N := by
      rw [hlogN]; nlinarith
    have hstep_cost : (4500 * 2 ^ n * n : ℝ) ≤ 9000 * N * Real.log N := by
      have hN_eq : (2 : ℝ) ^ n = N := by simp [N]
      rw [hN_eq]
      have hN_nonneg : 0 ≤ N := by positivity
      nlinarith
    have hCL_cast : (C.length : ℝ) ≤ (L.length : ℝ) * (9000 * N * Real.log N) := by
      have h1 : (C.length : ℝ) ≤ (L.length : ℝ) * (4500 * (2 : ℝ) ^ n * (n : ℝ)) := by
        exact_mod_cast hC_len
      exact h1.trans (mul_le_mul_of_nonneg_left hstep_cost (Nat.cast_nonneg _))
    -- Simplify `hL_len`: split `(6 * d * Λt / ε)^(1/(2k))`!
    have hexp_pos : 0 < (1 : ℝ) / (2 * k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      positivity
    have hexp_le1 : (1 : ℝ) / (2 * k : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_one (by linarith)]
      linarith
    have h6_rpow : (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
        _ = 6 := Real.rpow_one 6
    have hrpow_split :
        (((6 * d : ℕ) : ℝ) * spectralOpNorm H * t / ε) ^ ((1 : ℝ) / (2 * k : ℝ)) =
        (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) *
          Λt ^ ((1 : ℝ) / (2 * k : ℝ)) / ε ^ ((1 : ℝ) / (2 * k : ℝ)) := by
      have harg : ((6 * d : ℕ) : ℝ) * spectralOpNorm H * t / ε =
          (6 * (d : ℝ) * Λt) / ε := by
        push_cast; simp only [Λt]; ring
      rw [harg, Real.div_rpow (by positivity) hε_pos.le,
        Real.mul_rpow (by positivity) hΛt_pos.le,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hd_pow : (d : ℝ) ^ (2 : ℕ) * (d : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤
        (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) := by
      rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hd_ge1 ?_
      push_cast; linarith
    have hΛt_pow : Λt * Λt ^ ((1 : ℝ) / (2 * k : ℝ)) = Λt ^ (1 + 1 / (2 * k : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Λt]
      rw [← Real.rpow_add hΛt_pos]
    have hL_bound' : (L.length : ℝ) ≤
        432 * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
          Λt ^ (1 + 1 / (2 * k : ℝ)) / ε ^ (1 / (2 * k : ℝ)) := by
      rw [hrpow_split] at hL_len
      have h62 : ((6 * d : ℕ) : ℝ) ^ 2 = 36 * (d : ℝ) ^ 2 := by push_cast; ring
      rw [h62] at hL_len
      have hrearr : 2 * (36 * (d : ℝ) ^ 2) * (5 : ℝ) ^ (2 * k) * spectralOpNorm H * t *
          ((6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) *
            Λt ^ ((1 : ℝ) / (2 * k : ℝ)) / ε ^ ((1 : ℝ) / (2 * k : ℝ))) =
          (72 * (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ))) *
            ((d : ℝ) ^ (2 : ℕ) * (d : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ))) *
            (5 : ℝ) ^ (2 * k) * (Λt * Λt ^ ((1 : ℝ) / (2 * k : ℝ))) /
            ε ^ (1 / (2 * k : ℝ)) := by
        simp only [Λt]; ring
      rw [hrearr, hΛt_pow] at hL_len
      refine hL_len.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : 72 * (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ)) ≤ 432 := by linarith
      have h2 : (72 * (6 : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ))) *
          ((d : ℝ) ^ (2 : ℕ) * (d : ℝ) ^ ((1 : ℝ) / (2 * k : ℝ))) ≤
          432 * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) :=
        mul_le_mul h1 hd_pow (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    have hlogN_nonneg : 0 ≤ Real.log N := by
      rw [hlogN]; positivity
    calc (C.length : ℝ)
        ≤ (L.length : ℝ) * (9000 * N * Real.log N) := hCL_cast
      _ ≤ (432 * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
            Λt ^ (1 + 1 / (2 * k : ℝ)) / ε ^ (1 / (2 * k : ℝ))) * (9000 * N * Real.log N) :=
          mul_le_mul_of_nonneg_right hL_bound' (by positivity)
      _ = 3888000 * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
            Λt ^ (1 + 1 / (2 * k : ℝ)) * N * Real.log N / ε ^ (1 / (2 * k : ℝ)) := by ring
      _ ≤ 4000000 * (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
            Λt ^ (1 + 1 / (2 * k : ℝ)) * N * Real.log N / ε ^ (1 / (2 * k : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hcore : 0 ≤ (d : ℝ) ^ (3 + 1 / (2 * k : ℝ)) * (5 : ℝ) ^ (2 * k) *
              Λt ^ (1 + 1 / (2 * k : ℝ)) * N * Real.log N := by positivity
          nlinarith

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The 4-vertex 2-regular cycle graph `C₄` (2-dimensional hypercube `Q₂`) on `Fin 2 → Bool`,
where two bitstrings are adjacent iff they differ in exactly one coordinate. -/
def cycleFourGraph : SimpleGraph (Fin 2 → Bool) where
  Adj u v := (u 0 ≠ v 0 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 ≠ v 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> exact h1 rfl⟩

instance instDecidableRelCycleFourGraph : DecidableRel cycleFourGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u 0 ≠ v 0 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 ≠ v 1)))

/-- **Joint-hypothesis non-vacuity witness for Theorem 2 (`ctqw_sparse_graph_implementation`):**
On the 4-vertex 2-regular cycle graph `C₄` (`n = 2`, `N = 4`, `d = 2`, `k = 1`, `γ = 1`, `t = 1`,
`ε = 1/2`), all hypotheses of Theorem 2 hold jointly (`∀ v, G.degree v = 2 ≤ 2`, `‖H‖ ≥ 2`,
`1 ≤ 12 * 2 * 5^0 * ‖H‖ * 1`), so Theorem 2 produces an explicit elementary 3-qubit quantum
circuit approximating `e^{-i A}` within spectral-norm error `≤ 1/2`. -/
theorem ctqw_sparse_graph_witness_cycleFour :
    let H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ((1 : ℝ) : ℂ) • cycleFourGraph.adjMatrix ℂ
    (∀ v : Fin 2 → Bool, cycleFourGraph.degree v ≤ 2) ∧
    (1 : ℝ) / 2 ≤ 1 ∧
    1 ≤ 12 * (2 : ℝ) * (5 : ℝ) ^ (1 - 1) * spectralOpNorm H * 1 ∧
    ∃ (C : Circuit 3) (U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ),
      IsElementaryCircuit C ∧
      ImplementsWithAncilla C U ∧
      spectralOpNorm ((U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) -
        ctqwMatrix cycleFourGraph 1 1) ≤ 1 / 2 := by
  intro H
  have hdeg : ∀ v : Fin 2 → Bool, cycleFourGraph.degree v ≤ 2 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : cycleFourGraph.neighborFinset v ⊆
        {Function.update v 0 (!v 0), Function.update v 1 (!v 1)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i
        · cases hv0 : v 0 <;> cases hw0 : w 0 <;> simp_all
        · simp [h1]
      · right; ext i; fin_cases i
        · simp [h0]
        · cases hv1 : v 1 <;> cases hw1 : w 1 <;> simp_all
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  -- Show `spectralOpNorm H ≥ 2` by evaluating `H` on the all-ones vector `v = (1, 1, 1, 1)`.
  have hnorm_ge2 : (2 : ℝ) ≤ spectralOpNorm H := by
    let ones : EuclideanSpace ℂ (Fin 2 → Bool) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hones_norm : ‖ones‖ = 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [ones]
      norm_num
    have hHones : Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H ones = (2 : ℂ) • ones := by
      ext u
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      simp only [H, Complex.ofReal_one, one_smul, SimpleGraph.adjMatrix_apply,
        ones, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
      let e : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun x ↦ (x 0, x 1)
          invFun := fun p i ↦ if i = 0 then p.1 else p.2
          left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ by ext <;> rfl }
      rw [Fintype.sum_equiv e (fun x ↦ if cycleFourGraph.Adj u x then (1 : ℂ) else 0)
        (fun p ↦ if (u 0 ≠ p.1 ∧ u 1 = p.2) ∨ (u 0 = p.1 ∧ u 1 ≠ p.2) then (1 : ℂ) else 0)
        (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      cases u 0 <;> cases u 1 <;> norm_num
    have hle := norm_toEuclideanCLM_le H ones
    rw [hHones, norm_smul, hones_norm, show ‖(2 : ℂ)‖ = 2 by norm_num] at hle
    linarith
  have hcond : 1 ≤ 12 * (2 : ℝ) * (5 : ℝ) ^ (1 - 1) * spectralOpNorm H * 1 := by
    norm_num; linarith
  obtain ⟨C₀, _, hmain⟩ := ctqw_sparse_graph_implementation
  obtain ⟨C, U, hC_elem, hC_impl, hC_err, _⟩ :=
    hmain 2 2 1 cycleFourGraph 1 1 (1 / 2) hdeg le_rfl (by norm_num) (by norm_num) hcond
  exact ⟨hdeg, by norm_num, hcond, C, U, hC_elem, hC_impl, hC_err⟩

/-- **Joint-hypothesis non-vacuity witness for Theorem 6 (`ctqw_on_star`):**
On `n = 2` qubits (`N = 4` vertices), center `c = |00⟩`, leaf set `V' = {|01⟩, |10⟩}` (leaving
vertex `|11⟩` isolated, as in `arXiv:2408.10553` Section 3), Theorem 6 yields an elementary
3-qubit circuit cleanly implementing `e^{-i S}` with 1 ancilla qubit. -/
theorem star_ctqw_witness_nonconnected :
    let c : Fin 2 → Bool := ![false, false]
    let V' : Finset (Fin 2 → Bool) := {![false, true], ![true, false]}
    c ∉ V' ∧ V'.card = 2 ∧
    ∃ C : Circuit 3, IsElementaryCircuit C ∧ C.length ≤ 4500 * V'.card * 2 ∧
      ImplementsWithAncilla C
        ⟨ctqwMatrix (starSimpleGraph c V') 1 1, ctqwMatrix_mem_unitaryGroup _ _ _⟩ := by
  intro c V'
  have hc : c ∉ V' := by
    simp only [V', Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h
    · have := congrFun h 1; simp [c] at this
    · have := congrFun h 0; simp [c] at this
  have hcard : V'.card = 2 := by
    refine Finset.card_pair ?_
    intro h; have := congrFun h 0; simp at this
  obtain ⟨C, h1, h2, h3⟩ := ctqw_on_star (n := 2) (by omega) c V' hc 1 1
  exact ⟨hc, hcard, C, h1, h2, h3⟩

/-- **Joint-hypothesis non-vacuity witness for Lemma 5 (`sparse_state_preparation`):**
Prepares the entangled 2-qubit Bell state `(|00⟩ + |11⟩) / √2` (`V = {00, 11}`, `|V| = 2`) from
`|00⟩` using elementary 1- and 2-qubit gates and zero ancillas. -/
theorem sparse_qsp_witness_bellState :
    let V : Finset (Fin 2 → Bool) := {![false, false], ![true, true]}
    let amp : (Fin 2 → Bool) → ℂ := fun _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    V.card = 2 ∧
    ∃ C : Circuit 2, IsElementaryCircuit C ∧ C.length ≤ 343 * V.card * 2 ∧
      C.eval (ket (fun _ ↦ false)) = ∑ x ∈ V, amp x • ket x := by
  intro V amp
  have hne : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; have := congrFun h 0; simp at this
  have hcard : V.card = 2 := Finset.card_pair hne
  have hV : V.Nonempty := ⟨![false, false], by simp [V]⟩
  have hnorm : ∑ x ∈ V, ‖amp x‖ ^ 2 = 1 := by
    simp only [amp]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  obtain ⟨C, h1, h2, h3⟩ := sparse_state_preparation (n := 2) (by omega) V hV amp hnorm
  exact ⟨hcard, C, h1, h2, h3⟩

end NonVacuityWitnesses

end Papers.arxiv_2408_10553
