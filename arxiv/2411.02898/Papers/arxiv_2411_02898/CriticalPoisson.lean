module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2411_02898.ChangingVertexType
public import Papers.arxiv_2411_02898.Model

import PaperLib.Combinatorics.MatrixTree.Laplacian
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Labeled Tree Enumeration, Intermediate Component Absence, and Balanced-Cut Exclusion

This module formalizes Cayley's tree formula and the component-size and cut-exclusion estimates
for finite-type inhomogeneous random graphs in the critical connectivity regime
`p(n) = (log n + c + o(1)) / (b n)` under standard Lean axioms:

1. **Labeled tree enumeration (`card_trees_eq_pow`, `card_trees_le_pow`)**: Cayley's formula and
   upper bound `#trees(S) ≤ |S| ^ (|S| - 2)` on any finite linearly ordered vertex set `S` with
   `2 ≤ |S|`, derived via Kirchhoff's weighted Laplacian Matrix-Tree identity and rank-one
   determinant evaluation.
2. **Absence of intermediate components (`lemma_connectivity_critical`)**: in the critical regime
   `n * b * p(n) - log n → c`, with high probability no connected component has size between `2`
   and `(b / (3 C)) n`, where `C = GraphModelParams.maxInteraction`.
3. **Balanced-cut exclusion (`tendsto_exists_balanced_cut_zero`)**: under `P.IsConnectedCollapsed`
   in the critical regime `n * b * p(n) - log n → c`, for any `β > 0`, the probability that there
   exists a cut `(S, Sᶜ)` with `|S| ≥ β n`, `|Sᶜ| ≥ β n`, and no edges between `S` and `Sᶜ` tends
   to `0` as `n → ∞`.

## Main declarations

* `card_trees_eq_pow`, `card_trees_le_pow`.
* `GraphModelParams.maxInteraction`, `GraphModelParams.maxInteraction_def`,
  `GraphModelParams.c_le_maxInteraction`, `GraphModelParams.maxInteraction_nonneg`,
  `GraphModelParams.maxInteraction_pos`, `lemma_connectivity_critical`.
* `tendsto_exists_balanced_cut_zero`.

## Source correspondence

Corresponds to `MultiGraph.tex` (`arXiv:2411.02898v1`):
* Section 4.3, `\label{lemma: connectivity critical}`: `card_trees_le_pow`,
  `GraphModelParams.maxInteraction`, `lemma_connectivity_critical`.
* Section 4.3, argument following `\label{lemma: connectivity critical}` (used for
  `\label{main thm: critical connectivity}`): `tendsto_exists_balanced_cut_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset NNReal Nat ProbabilityTheory Topology

/-! ### 1. Labeled tree enumeration on finite linearly ordered vertex sets -/

/-- Exact Cayley formula `#trees(S) = |S| ^ (|S| - 2)` on a finite linearly ordered type `S`
with `2 ≤ |S|`. -/
theorem card_trees_eq_pow {S : Type*} [Fintype S] [LinearOrder S]
    (hS : 2 ≤ Fintype.card S) :
    Nat.card {T : SimpleGraph S // T.IsTree} =
      (Fintype.card S) ^ (Fintype.card S - 2) := by
  classical
  let r : ℕ := Fintype.card S
  have hr_pos : 0 < r := by omega
  have hr_q : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  have hne : Nonempty S := Fintype.card_pos_iff.mp hr_pos
  obtain ⟨x₀⟩ := hne
  let GTop : SimpleGraph S := ⊤
  let w : S → S → ℚ := fun _ _ ↦ 1
  have hw : ∀ i j : S, w i j = w j i := fun _ _ ↦ rfl
  have hadj := SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree GTop hw x₀ x₀
  have hprod : ∀ F : GTop.SpanningTree,
      (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight w e) = (1 : ℚ) :=
    fun F ↦ Finset.prod_eq_one fun e _ ↦ by simp [SimpleGraph.sym2Weight_def, w]
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hadj
  have hminor := SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate
    (SimpleGraph.weightedLapMatrix GTop w) x₀ x₀
  have hsign : (-1 : ℚ) ^ (SimpleGraph.ordRank x₀ + SimpleGraph.ordRank x₀) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul, hadj] at hminor
  let u : Fin (r - 1) → ℚ := fun _ ↦ -(1 / (r : ℚ))
  let v : Fin (r - 1) → ℚ := fun _ ↦ 1
  have hsub : (SimpleGraph.weightedLapMatrix GTop w).submatrix
      (SimpleGraph.eraseOrderEmb x₀) (SimpleGraph.eraseOrderEmb x₀) =
      (r : ℚ) • ((1 : Matrix (Fin (r - 1)) (Fin (r - 1)) ℚ) +
        Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.univ_ofSubsingleton, Finset.sum_singleton,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, u, v, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij
      rw [SimpleGraph.weightedLapMatrix_apply_same]
      have hsum : (∑ k : S, if GTop.Adj k (SimpleGraph.eraseOrderEmb x₀ i) then w k
          (SimpleGraph.eraseOrderEmb x₀ i) else 0) = ((r - 1 : ℕ) : ℚ) := by
        simp only [GTop, SimpleGraph.top_adj, w, Finset.sum_boole]
        congr 1
        have hflt : (Finset.univ.filter fun k : S ↦ k ≠ SimpleGraph.eraseOrderEmb x₀ i) =
            Finset.univ.erase (SimpleGraph.eraseOrderEmb x₀ i) := by
          ext k; simp
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [hsum, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hr_q]; ring
    · have hne_ij : SimpleGraph.eraseOrderEmb x₀ i ≠ SimpleGraph.eraseOrderEmb x₀ j :=
        fun h ↦ hij ((SimpleGraph.eraseOrderEmb x₀).injective h)
      have hadj_ij : GTop.Adj (SimpleGraph.eraseOrderEmb x₀ i)
          (SimpleGraph.eraseOrderEmb x₀ j) := by simp [GTop, hne_ij]
      rw [SimpleGraph.weightedLapMatrix_apply_of_adj GTop w hadj_ij,
        ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      dsimp [w]
      field_simp [hr_q]; ring
  rw [hsub, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow] at hminor
  have hdot : v ⬝ᵥ u = -(((r - 1 : ℕ) : ℚ) / (r : ℚ)) := by
    simp [dotProduct, u, v, div_eq_mul_inv]
  have hpow : (r : ℚ) ^ (r - 1) * (1 + v ⬝ᵥ u) = ((r ^ (r - 2) : ℕ) : ℚ) := by
    rw [hdot, Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (1 : ℚ) + -(((r : ℚ) - 1) / (r : ℚ)) = (r : ℚ)⁻¹ := by
      field_simp [hr_q]; ring
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    rw [h1, hr1, pow_succ, mul_inv_cancel_right₀ hr_q, Nat.cast_pow]
  rw [hpow] at hminor
  have hcard_span : Fintype.card GTop.SpanningTree = r ^ (r - 2) := Nat.cast_inj.mp hminor.symm
  let e1 := SimpleGraph.spanningTreeEquivSubtype GTop
  let e2 : {H : SimpleGraph S // H ≤ GTop ∧ H.IsTree} ≃ {T : SimpleGraph S // T.IsTree} :=
    { toFun := fun H ↦ ⟨H.1, H.2.2⟩
      invFun := fun T ↦ ⟨T.1, le_top, T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (e1.trans e2), hcard_span]

/-- Upper bound `#trees(S) ≤ |S| ^ (|S| - 2)` on a finite linearly ordered type `S` (`2 ≤ |S|`). -/
theorem card_trees_le_pow {S : Type*} [Fintype S] [LinearOrder S]
    (hS : 2 ≤ Fintype.card S) :
    Nat.card {T : SimpleGraph S // T.IsTree} ≤
      (Fintype.card S) ^ (Fintype.card S - 2) :=
  (card_trees_eq_pow hS).le

/-! ### 2. Absence of intermediate-size components in the critical regime -/

namespace GraphModelParams

/-- Maximum pairwise interaction entry `C = max_{k, l} P.c k l`. -/
noncomputable def maxInteraction (P : GraphModelParams) : ℝ :=
  Finset.univ.sup' P.univ_nonempty fun k ↦
    Finset.univ.sup' P.univ_nonempty fun l ↦ P.c k l

/-- Definitional unfolding of `GraphModelParams.maxInteraction`. -/
theorem maxInteraction_def (P : GraphModelParams) :
    P.maxInteraction = Finset.univ.sup' P.univ_nonempty fun k ↦
      Finset.univ.sup' P.univ_nonempty fun l ↦ P.c k l := by
  unfold maxInteraction; rfl

/-- Every interaction entry `P.c k l` is bounded above by `P.maxInteraction`. -/
theorem c_le_maxInteraction (P : GraphModelParams) (k l : Fin P.m) :
    P.c k l ≤ P.maxInteraction := by
  rw [maxInteraction_def]
  exact (Finset.le_sup' (fun j ↦ P.c k j) (Finset.mem_univ l)).trans
    (Finset.le_sup' (fun i ↦ Finset.univ.sup' P.univ_nonempty fun j ↦ P.c i j)
      (Finset.mem_univ k))

/-- Nonnegativity of `P.maxInteraction`. -/
theorem maxInteraction_nonneg (P : GraphModelParams) : 0 ≤ P.maxInteraction :=
  (P.hc_nonneg ⟨0, P.hm⟩ ⟨0, P.hm⟩).trans (P.c_le_maxInteraction _ _)

/-- Strict positivity of `P.maxInteraction` whenever `0 < P.bMin`. -/
theorem maxInteraction_pos (P : GraphModelParams) (hb : 0 < P.bMin) :
    0 < P.maxInteraction := by
  obtain ⟨l, hl⟩ := P.bMin_pos_iff.mp hb ⟨0, P.hm⟩
  exact hl.trans_le (P.c_le_maxInteraction ⟨0, P.hm⟩ l)

end GraphModelParams

private lemma totalVerts_le_sum_a_mul (P : GraphModelParams) (n : ℕ) :
    (P.totalVerts n : ℝ) ≤ (∑ k : Fin P.m, P.a k) * n := by
  rw [P.totalVerts_def, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [P.typeCard_def]
    exact Nat.floor_le (mul_nonneg (P.ha k).le (Nat.cast_nonneg n))

private lemma sum_vertex_c_eq (P : GraphModelParams) (n : ℕ) (k : Fin P.m) :
    ∑ v : P.Vertex n, P.c k v.type = ∑ l : Fin P.m, (P.typeCard n l : ℝ) * P.c k l := by
  rw [← P.biUnion_typeSet n, Finset.sum_biUnion fun i _ j _ hij ↦ P.disjoint_typeSet n hij]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hconst : ∀ v ∈ P.typeSet n l, P.c k v.type = P.c k l := fun v hv ↦ by
    rw [(P.mem_typeSet_iff n l v).mp hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, P.card_typeSet, nsmul_eq_mul]

private lemma sum_compl_c_ge (P : GraphModelParams) (n : ℕ) (S : Finset (P.Vertex n))
    (k : Fin P.m) :
    (n : ℝ) * P.bVec k - (P.m + S.card : ℝ) * P.maxInteraction ≤
      ∑ v ∈ Sᶜ, P.c k v.type := by
  have hpart : ∑ v ∈ S, P.c k v.type + ∑ v ∈ Sᶜ, P.c k v.type =
      ∑ v : P.Vertex n, P.c k v.type := Finset.sum_add_sum_compl S _
  have hS : ∑ v ∈ S, P.c k v.type ≤ (S.card : ℝ) * P.maxInteraction := by
    calc ∑ v ∈ S, P.c k v.type ≤ ∑ _v ∈ S, P.maxInteraction :=
          Finset.sum_le_sum fun v _ ↦ P.c_le_maxInteraction k v.type
      _ = (S.card : ℝ) * P.maxInteraction := by simp [nsmul_eq_mul]
  have huniv : (n : ℝ) * P.bVec k - (P.m : ℝ) * P.maxInteraction ≤
      ∑ v : P.Vertex n, P.c k v.type := by
    rw [sum_vertex_c_eq]
    have h1 : ∑ l : Fin P.m, (P.a l * n - 1) * P.c k l ≤
        ∑ l : Fin P.m, (P.typeCard n l : ℝ) * P.c k l := by
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (P.hc_nonneg k l)
      linarith [Nat.lt_floor_add_one (P.a l * n),
        show (P.typeCard n l : ℝ) = (⌊P.a l * n⌋₊ : ℝ) by rw [P.typeCard_def]]
    have h2 : ∑ l : Fin P.m, (P.a l * n - 1) * P.c k l =
        (n : ℝ) * P.bVec k - ∑ l : Fin P.m, P.c k l := by
      rw [P.bVec_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h3 : ∑ l : Fin P.m, P.c k l ≤ (P.m : ℝ) * P.maxInteraction := by
      calc ∑ l : Fin P.m, P.c k l ≤ ∑ _l : Fin P.m, P.maxInteraction :=
            Finset.sum_le_sum fun l _ ↦ P.c_le_maxInteraction k l
        _ = (P.m : ℝ) * P.maxInteraction := by simp [nsmul_eq_mul]
    linarith
  linarith

private lemma sum_compl_c_le (P : GraphModelParams) (n : ℕ) (S : Finset (P.Vertex n))
    (k : Fin P.m) :
    ∑ v ∈ Sᶜ, P.c k v.type ≤ (n : ℝ) * P.bVec k := by
  have hsub : ∑ v ∈ Sᶜ, P.c k v.type ≤ ∑ v : P.Vertex n, P.c k v.type :=
    Finset.sum_le_univ_sum_of_nonneg fun v ↦ P.hc_nonneg k v.type
  refine hsub.trans ?_
  rw [sum_vertex_c_eq, P.bVec_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hfl : (P.typeCard n l : ℝ) ≤ P.a l * n := by
    rw [P.typeCard_def]; exact Nat.floor_le (mul_nonneg (P.ha l).le (Nat.cast_nonneg n))
  calc (P.typeCard n l : ℝ) * P.c k l ≤ (P.a l * n) * P.c k l :=
        mul_le_mul_of_nonneg_right hfl (P.hc_nonneg k l)
    _ = (n : ℝ) * (P.a l * P.c k l) := by ring

private lemma critical_prob_asymptotics (P : GraphModelParams) (hb : 0 < P.bMin)
    {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ 2) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < p n ∧ P.maxInteraction * p n ≤ 1 / 2 ∧
        Real.log n + c - 1 ≤ (n : ℝ) * P.bMin * p n ∧
        (n : ℝ) * P.bMin * p n ≤ (5 / 4) * Real.log n ∧
        p n ≤ 2 * Real.log n / (P.bMin * n)) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hlog2_div : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦
        (((n : ℝ) * P.bMin * p n - Real.log n) * (n : ℝ)⁻¹ + Real.log n / (n : ℝ)) /
          P.bMin) atTop (𝓝 0) := by
      simpa using ((hp.mul hinv).add hlog_div).div_const P.bMin
    refine hnum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hnr, hb.ne']; ring
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_p : ∀ᶠ n in atTop, 0 < p n ∧ P.maxInteraction * p n ≤ 1 / 2 ∧
      Real.log n + c - 1 ≤ (n : ℝ) * P.bMin * p n ∧
      (n : ℝ) * P.bMin * p n ≤ (5 / 4) * Real.log n ∧
      p n ≤ 2 * Real.log n / (P.bMin * n) := by
    have hc1 := hp.eventually
      (Ioo_mem_nhds (by linarith : c - 1 < c) (by linarith : c < c + 1))
    have hC0 : Tendsto (fun n ↦ P.maxInteraction * p n) atTop (𝓝 0) := by
      simpa using hp0.const_mul P.maxInteraction
    filter_upwards [eventually_gt_atTop 2, hc1,
      hC0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog_top.eventually (eventually_gt_atTop (max (2 - c) (4 * (|c| + 1))))] with
      n hn ⟨hlo, hhi⟩ hCp hlogM
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbn : 0 < P.bMin * n := mul_pos hb hnr
    have hlog_lo : 2 - c < Real.log n := (le_max_left _ _).trans_lt hlogM
    have hlog_hi : 4 * (|c| + 1) < Real.log n := (le_max_right _ _).trans_lt hlogM
    have hbp_pos : 0 < (n : ℝ) * P.bMin * p n := by linarith
    have hp_pos : 0 < p n := by
      have : 0 < ((n : ℝ) * P.bMin) * p n := hbp_pos
      exact pos_of_mul_pos_right this (mul_nonneg hnr.le hb.le)
    have hc_le : c ≤ |c| := le_abs_self c
    have h54 : (n : ℝ) * P.bMin * p n ≤ (5 / 4) * Real.log n := by linarith
    have hp_le : p n ≤ 2 * Real.log n / (P.bMin * n) := by
      rw [le_div_iff₀ hbn]
      have : p n * (P.bMin * n) = (n : ℝ) * P.bMin * p n := by ring
      linarith
    exact ⟨hp_pos, hCp, by linarith, h54, hp_le⟩
  have hnp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n) ^ 2) atTop (𝓝 0) := by
    have hub : Tendsto (fun n : ℕ ↦ (4 / P.bMin ^ 2) * ((Real.log n) ^ 2 / (n : ℝ)))
        atTop (𝓝 0) := by simpa using hlog2_div.const_mul (4 / P.bMin ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 0, hev_p] with n hn ⟨hp_pos, _, _, _, hp_le⟩
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : (p n) ^ 2 ≤ (2 * Real.log n / (P.bMin * n)) ^ 2 :=
      pow_le_pow_left₀ hp_pos.le hp_le 2
    calc (n : ℝ) * (p n) ^ 2 ≤ (n : ℝ) * (2 * Real.log n / (P.bMin * n)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hnr.le
      _ = (4 / P.bMin ^ 2) * ((Real.log n) ^ 2 / (n : ℝ)) := by
          field_simp [hnr.ne', hb.ne']; ring
  exact ⟨hp0, hnp2, hev_p⟩

private lemma choose_mul_pow_sub_two_le {N r : ℕ} (hr : 2 ≤ r) :
    (N.choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ) ≤ (Real.exp 1 * N) ^ r := by
  have hexp : (r : ℝ) ^ r / (r ! : ℝ) ≤ (Real.exp 1) ^ r := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hrf : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hrr : (r : ℝ) ^ r ≤ (r ! : ℝ) * (Real.exp 1) ^ r :=
    ((div_le_iff₀ hrf).mp hexp).trans_eq (mul_comm _ _)
  have hch_nat : N.choose r * r ! ≤ N ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N r
  have hch : (N.choose r : ℝ) * (r ! : ℝ) ≤ (N : ℝ) ^ r := by exact_mod_cast hch_nat
  have hr2 : 1 ≤ (r : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr
    nlinarith
  have hpow : ((r ^ (r - 2) : ℕ) : ℝ) * (r : ℝ) ^ 2 = (r : ℝ) ^ r := by
    rw [Nat.cast_pow, ← pow_add, show r - 2 + 2 = r by omega]
  calc (N.choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ)
      ≤ (N.choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ) * (r : ℝ) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hr2
    _ = (N.choose r : ℝ) * (r : ℝ) ^ r := by rw [mul_assoc, hpow]
    _ ≤ (N.choose r : ℝ) * ((r ! : ℝ) * (Real.exp 1) ^ r) :=
        mul_le_mul_of_nonneg_left hrr (Nat.cast_nonneg _)
    _ = ((N.choose r : ℝ) * (r ! : ℝ)) * (Real.exp 1) ^ r := by ring
    _ ≤ (N : ℝ) ^ r * (Real.exp 1) ^ r := mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (Real.exp 1 * N) ^ r := by rw [mul_comm, mul_pow]

private lemma tree_and_cut_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (S : Finset V) (T : SimpleGraph ↥S)
    (hT : T.IsTree) {p_max : ℝ} (hp_max : 0 ≤ p_max)
    (hq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (q s(u, v) : ℝ) ≤ p_max) :
    (SimpleGraph.inhomogeneousRandomMeasure V q).real
        {G : SimpleGraph V | T ≤ G.induce (S : Set V) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} ≤
      p_max ^ (S.card - 1) * Real.exp (-(∑ v ∈ Sᶜ, ∑ u ∈ S, (q s(u, v) : ℝ))) := by
  classical
  let emb : Sym2 ↥S ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let A : Finset (Sym2 V) := T.edgeFinset.map emb
  let starS (v : V) : Finset (Sym2 V) := S.image fun u ↦ s(u, v)
  let B : Finset (Sym2 V) := Sᶜ.biUnion starS
  have hA_nd : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    induction e₀ using Sym2.ind with | _ u v =>
    have huv : u ≠ v := T.ne_of_adj (T.mem_edgeFinset.mp he₀)
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ huv (Subtype.ext h)
  have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hev
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ (Finset.mem_compl.mp hv) (h ▸ hu)
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp heA
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp heB
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hev
    induction e₀ using Sym2.ind with | _ x y =>
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact (Finset.mem_compl.mp hv) (by simp)
  have hev : {G : SimpleGraph V | T ≤ G.induce (S : Set V) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} =
      {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_ofPred_eq, A, B, starS, Finset.mem_map, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨hTle, hcut⟩
      refine ⟨?_, ?_⟩
      · rintro e ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ u v =>
        change s(u.1, v.1) ∈ G.edgeSet
        rw [G.mem_edgeSet]
        exact hTle (T.mem_edgeFinset.mp he₀)
      · rintro e ⟨v, hv, u, hu, rfl⟩ hmem
        exact hcut u hu v hv (G.mem_edgeSet.mp hmem)
    · rintro ⟨hA, hB⟩
      refine ⟨fun {u v} hadj ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
      · have hmem := hA (emb s(u, v)) ⟨s(u, v), T.mem_edgeFinset.mpr hadj, rfl⟩
        change s(u.1, v.1) ∈ G.edgeSet at hmem
        rwa [G.mem_edgeSet] at hmem
      · exact hB s(u, v) ⟨v, hv, u, hu, rfl⟩ (G.mem_edgeSet.mpr hadj)
  rw [hev, measureReal_def,
    SimpleGraph.inhomogeneousRandomMeasure_cylinder q hA_nd hB_nd hdisj_AB]
  have hprodA_nn : 0 ≤ ∏ e ∈ A, (q e : ℝ) := Finset.prod_nonneg fun e _ ↦ (q e).2.1
  have hprodB_nn : 0 ≤ ∏ e ∈ B, (1 - (q e : ℝ)) :=
    Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (q e).2.2
  rw [ENNReal.toReal_ofReal (mul_nonneg hprodA_nn hprodB_nn)]
  have hcardA : A.card = S.card - 1 := by
    have h1 := hT.card_edgeFinset
    rw [Fintype.card_coe] at h1
    rw [Finset.card_map]; omega
  have hA_le : (∏ e ∈ A, (q e : ℝ)) ≤ p_max ^ (S.card - 1) := by
    calc ∏ e ∈ A, (q e : ℝ) ≤ ∏ _e ∈ A, p_max := by
          refine Finset.prod_le_prod₀ (fun e _ ↦ (q e).2.1) fun e he ↦ ?_
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
          induction e₀ using Sym2.ind with | _ u v =>
          have huv : u.1 ≠ v.1 := fun h ↦
            T.ne_of_adj (T.mem_edgeFinset.mp he₀) (Subtype.ext h)
          exact hq u.1 u.2 v.1 v.2 huv
      _ = p_max ^ (S.card - 1) := by rw [Finset.prod_const, hcardA]
  have hpwd : Set.PairwiseDisjoint ((Sᶜ : Finset V) : Set V) starS :=
    fun v₁ hv₁ v₂ hv₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp he₂
    rcases Sym2.eq_iff.mp heq.symm with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hne rfl
    · exact (Finset.mem_compl.mp (Finset.mem_coe.mp hv₂)) (h1 ▸ hu₁)
  have hB_le : (∏ e ∈ B, (1 - (q e : ℝ))) ≤
      Real.exp (-(∑ v ∈ Sᶜ, ∑ u ∈ S, (q s(u, v) : ℝ))) := by
    rw [Finset.prod_biUnion hpwd]
    have hinner : ∀ v ∈ Sᶜ, ∏ e ∈ starS v, (1 - (q e : ℝ)) =
        ∏ u ∈ S, (1 - (q s(u, v) : ℝ)) := fun v hv ↦ by
      refine Finset.prod_image fun u₁ hu₁ u₂ _ heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact ((Finset.mem_compl.mp hv) (h ▸ hu₁)).elim
    rw [Finset.prod_congr rfl hinner]
    calc ∏ v ∈ Sᶜ, ∏ u ∈ S, (1 - (q s(u, v) : ℝ))
        ≤ ∏ v ∈ Sᶜ, ∏ u ∈ S, Real.exp (-(q s(u, v) : ℝ)) :=
          Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (q _).2.2)
            fun v _ ↦ Finset.prod_le_prod₀ (fun u _ ↦ sub_nonneg.mpr (q _).2.2)
              fun u _ ↦ by linarith [Real.add_one_le_exp (-(q s(u, v) : ℝ))]
      _ = Real.exp (-(∑ v ∈ Sᶜ, ∑ u ∈ S, (q s(u, v) : ℝ))) := by
          simp_rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  exact mul_le_mul hA_le hB_le hprodB_nn (pow_nonneg hp_max _)

private lemma exists_spanning_tree_of_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    ∃ S : Finset V, S.card = componentSize G x ∧
      (∃ T : SimpleGraph ↥S, T.IsTree ∧ T ≤ G.induce (S : Set V)) ∧
      (∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) := by
  classical
  let C := G.connectedComponentMk x
  let S : Finset V := (Set.toFinite C.supp).toFinset
  have hS_coe : (S : Set V) = C.supp := Set.Finite.coe_toFinset _
  have hcard : S.card = componentSize G x := by
    rw [componentSize_def, ← hS_coe, Set.ncard_coe_finset]
  have hconn : (G.induce (S : Set V)).Connected := by
    have hmax := SimpleGraph.ConnectedComponent.maximal_connected_induce_supp C
    rw [hS_coe]; exact hmax.prop
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  refine ⟨S, hcard, ⟨T, hTtree, hTle⟩, fun u hu v hv hadj ↦ ?_⟩
  have hu' : G.Reachable x u := by
    have : u ∈ C.supp := hS_coe ▸ hu
    exact SimpleGraph.ConnectedComponent.exact
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp this).symm
  have hv' : v ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (hu'.trans hadj.reachable).symm
  exact (Finset.mem_compl.mp hv) (Finset.mem_coe.mp (hS_coe.symm ▸ hv'))

/-- **Intermediate component absence (`lemma: connectivity critical`)**: in the critical
connectivity regime `n * b * p(n) - log n → c`, the probability that there exists a connected
component of size `r` with `2 ≤ r ≤ (b / (3 C)) n` tends to `0` as `n → ∞`. -/
theorem lemma_connectivity_critical (P : GraphModelParams) (hb : 0 < P.bMin) {c : ℝ}
    {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (P.measure p n).real
      {G : SimpleGraph (P.Vertex n) | ∃ x : P.Vertex n,
        2 ≤ componentSize G x ∧
          (componentSize G x : ℝ) ≤ (P.bMin / (3 * P.maxInteraction)) * n})
      atTop (𝓝 0) := by
  classical
  let C := P.maxInteraction
  have hC : 0 < C := P.maxInteraction_pos hb
  let A_sum : ℝ := ∑ k : Fin P.m, P.a k
  have hA_pos : 0 < A_sum := Finset.sum_pos (fun k _ ↦ P.ha k) P.univ_nonempty
  let K₁ : ℝ := max 1 (2 * C / P.bMin)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M_const : ℝ := (1 + |Real.log A_sum|) + Real.log K₁ + (|c| + 2) + P.m * C
  obtain ⟨hp0, _, hev_p⟩ := critical_prob_asymptotics P hb hp
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hub_tendsto : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -(1 / 12 : ℝ) * Real.log (n : ℝ)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 12 : ℝ) < 0) hlog_top
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 2, hev_p, hp0.eventually (Iic_mem_nhds zero_lt_one),
    hlog_top.eventually (eventually_gt_atTop
      (max 1 (max (24 * Real.log 2) (48 * (Real.log 48 + |M_const|)))))] with
    n hn ⟨hp_pos, hCp, hbp_lo, hbp_hi, hp_le⟩ hp_le_one hlog_big
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 < Real.log (n : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_24 : 24 * Real.log 2 < Real.log (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlog_big
  have hlog_48 : 48 * (Real.log 48 + |M_const|) < Real.log (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlog_big
  let N' : ℕ := ⌊(P.bMin / (3 * C)) * n⌋₊
  let E_r (r : ℕ) : Set (SimpleGraph (P.Vertex n)) :=
    ⋃ S ∈ (Finset.univ : Finset (P.Vertex n)).powersetCard r,
      ⋃ T : {T : SimpleGraph ↥S // T.IsTree},
        {G : SimpleGraph (P.Vertex n) |
          T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v}
  have hsub : {G : SimpleGraph (P.Vertex n) | ∃ x : P.Vertex n,
        2 ≤ componentSize G x ∧ (componentSize G x : ℝ) ≤ (P.bMin / (3 * C)) * n} ⊆
      ⋃ r ∈ Finset.Icc 2 N', E_r r := by
    rintro G ⟨x, hr2, hr_hi⟩
    obtain ⟨S, hScard, ⟨T, hTtree, hTle⟩, hcut⟩ := exists_spanning_tree_of_component G x
    have hr_le : S.card ≤ N' := Nat.le_floor (hScard.symm ▸ hr_hi)
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hScard.symm ▸ hr2, hr_le⟩) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) ?_
    exact Set.mem_iUnion.mpr ⟨⟨T, hTtree⟩, hTle, hcut⟩
  let q_exp : ℝ := Real.exp (-(1 / 24 : ℝ) * Real.log (n : ℝ))
  have hr_bound : ∀ r ∈ Finset.Icc 2 N', (P.measure p n).real (E_r r) ≤ q_exp ^ r := by
    intro r hr_mem
    obtain ⟨hr2, hrN⟩ := Finset.mem_Icc.mp hr_mem
    have hr_real : (r : ℝ) ≤ (P.bMin / (3 * C)) * n :=
      (Nat.cast_le.mpr hrN).trans (Nat.floor_le (by positivity))
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (P.Vertex n)).powersetCard r,
        (P.measure p n).real
          (⋃ T : {T : SimpleGraph ↥S // T.IsTree},
            {G : SimpleGraph (P.Vertex n) |
              T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v}) ≤
          ((r ^ (r - 2) : ℕ) : ℝ) *
            ((C * p n) ^ (r - 1) *
              Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) := by
      intro S hS
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      have hcard_coe : Fintype.card ↥S = r := by rw [Fintype.card_coe, hScard]
      have htree_prob : ∀ T : {T : SimpleGraph ↥S // T.IsTree},
          (P.measure p n).real
            {G : SimpleGraph (P.Vertex n) |
              T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} ≤
            (C * p n) ^ (r - 1) *
              Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n)) := by
        intro T
        rw [P.measure_def, ← hScard]
        refine (tree_and_cut_prob_le (P.edgeProb (p n) n) S T.1 T.2 (p_max := C * p n)
          (by positivity) fun u _ v _ _ ↦ ?_).trans ?_
        · rw [P.edgeProb_mk]
          exact (clampedProb_coe_le (mul_nonneg (P.hc_nonneg _ _) hp_pos.le)).trans
            (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction _ _) hp_pos.le)
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hq_eq : ∑ v ∈ Sᶜ, ∑ u ∈ S, (P.edgeProb (p n) n s(u, v) : ℝ) =
              ∑ u ∈ S, (∑ v ∈ Sᶜ, P.c u.type v.type) * p n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [P.edgeProb_mk, clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg _ _) hp_pos.le,
              (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction _ _) hp_pos.le).trans
                (by linarith)⟩]
          rw [hq_eq, hScard]
          have hrCp : (r : ℝ) * C * p n ≤ (5 / 12 : ℝ) * Real.log n := by
            have h1 : (r : ℝ) * C * p n ≤ ((P.bMin / (3 * C)) * n) * C * p n :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_real hC.le) hp_pos.le
            rw [show ((P.bMin / (3 * C)) * n) * C * p n =
                (1 / 3 : ℝ) * ((n : ℝ) * P.bMin * p n) by field_simp [hC.ne']] at h1
            linarith
          have hsum_lo : (r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n) ≤
              ∑ u ∈ S, (∑ v ∈ Sᶜ, P.c u.type v.type) * p n := by
            rw [← show (S.card : ℝ) = r by rw [hScard], ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have h1 := sum_compl_c_ge P n S u.type; rw [hScard] at h1
            have hnb : (n : ℝ) * P.bMin * p n ≤ (n : ℝ) * P.bVec u.type * p n :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (P.bMin_le_bVec u.type) hnr.le) hp_pos.le
            have hmul := mul_le_mul_of_nonneg_right h1 hp_pos.le
            linarith
          linarith
      calc (P.measure p n).real
            (⋃ T : {T : SimpleGraph ↥S // T.IsTree},
              {G | T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v})
          ≤ ∑ T : {T : SimpleGraph ↥S // T.IsTree},
              (P.measure p n).real
                {G | T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _T : {T : SimpleGraph ↥S // T.IsTree},
              (C * p n) ^ (r - 1) *
                Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n)) :=
            Finset.sum_le_sum fun T _ ↦ htree_prob T
        _ = (Fintype.card {T : SimpleGraph ↥S // T.IsTree} : ℝ) *
              ((C * p n) ^ (r - 1) *
                Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((r ^ (r - 2) : ℕ) : ℝ) *
              ((C * p n) ^ (r - 1) *
                Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have htree_card := card_trees_le_pow (S := ↥S) (by omega)
            rw [Nat.card_eq_fintype_card, hcard_coe] at htree_card
            exact_mod_cast htree_card
    calc (P.measure p n).real (E_r r)
        ≤ ∑ S ∈ (Finset.univ : Finset (P.Vertex n)).powersetCard r,
            (P.measure p n).real
              (⋃ T : {T : SimpleGraph ↥S // T.IsTree},
                {G | T.1 ≤ G.induce (S : Set (P.Vertex n)) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (P.Vertex n)).powersetCard r,
            ((r ^ (r - 2) : ℕ) : ℝ) *
              ((C * p n) ^ (r - 1) *
                Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) :=
          Finset.sum_le_sum hS_bound
      _ = (((P.totalVerts n).choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ)) *
            ((C * p n) ^ (r - 1) *
              Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, P.card_vertex,
            nsmul_eq_mul]
          ring
      _ ≤ q_exp ^ r := by
          have hch_le : ((P.totalVerts n).choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ) ≤
              Real.exp ((r : ℝ) * (1 + Real.log A_sum + Real.log n)) := by
            refine (choose_mul_pow_sub_two_le hr2).trans
              ((pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (totalVerts_le_sum_a_mul P n) (by positivity))
                r).trans_eq ?_)
            rw [← Real.exp_log (show 0 < Real.exp 1 * (A_sum * n) by positivity),
              ← Real.exp_nat_mul, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
              Real.log_mul hA_pos.ne' hnr.ne', Real.log_exp]
            congr 1; ring
          have hCp_le : (C * p n) ^ (r - 1) ≤
              Real.exp (((r : ℝ) - 1) *
                (Real.log K₁ + Real.log (Real.log n) - Real.log n)) := by
            have hbase : C * p n ≤ K₁ * Real.log n / n := by
              have h1 := mul_le_mul_of_nonneg_left hp_le hC.le
              have h2 : (2 * C / P.bMin) * (Real.log n / n) ≤ K₁ * (Real.log n / n) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
              linarith [show C * (2 * Real.log n / (P.bMin * n)) =
                  (2 * C / P.bMin) * (Real.log n / n) by ring,
                show K₁ * (Real.log n / n) = K₁ * Real.log n / n by ring]
            refine (pow_le_pow_left₀ (by positivity) hbase (r - 1)).trans_eq ?_
            have hpos : 0 < K₁ * Real.log n / n := by positivity
            rw [← Real.exp_log hpos, ← Real.exp_nat_mul, Real.log_div (by positivity) hnr.ne',
              Real.log_mul hK₁_pos.ne' (by linarith), Nat.cast_sub (by omega), Nat.cast_one]
          have hprod_le :
              (((P.totalVerts n).choose r : ℝ) * ((r ^ (r - 2) : ℕ) : ℝ)) *
                ((C * p n) ^ (r - 1) *
                  Real.exp (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) ≤
              Real.exp ((r : ℝ) * (1 + Real.log A_sum + Real.log n) +
                ((r : ℝ) - 1) * (Real.log K₁ + Real.log (Real.log n) - Real.log n) +
                (-(r : ℝ) * ((7 / 12 : ℝ) * Real.log n + (c - 1) - P.m * C * p n))) := by
            rw [Real.exp_add, Real.exp_add, mul_assoc (Real.exp _)]
            exact mul_le_mul hch_le
              (mul_le_mul_of_nonneg_right hCp_le (Real.exp_nonneg _))
              (by positivity) (Real.exp_nonneg _)
          refine hprod_le.trans ?_
          rw [show q_exp ^ r = Real.exp (-(1 / 24 : ℝ) * (r : ℝ) * Real.log n) by
            dsimp [q_exp]; rw [← Real.exp_nat_mul]; congr 1; ring]
          refine Real.exp_le_exp.mpr ?_
          have hll : Real.log (Real.log n) ≤ Real.log 48 + (1 / 48 : ℝ) * Real.log n := by
            have hy : 0 < Real.log n / 48 := by linarith
            have h1 := Real.log_le_sub_one_of_pos hy
            rw [show Real.log (Real.log n) = Real.log 48 + Real.log (Real.log n / 48) by
              rw [← Real.log_mul (by norm_num) hy.ne']; congr 1; ring]
            linarith
          have hmCp : (P.m : ℝ) * C * p n ≤ P.m * C :=
            mul_le_of_le_one_right (by positivity) hp_le_one
          have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have hlog_half : Real.log n ≤ (1 / 2 : ℝ) * (r : ℝ) * Real.log n := by
            have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr2; nlinarith
          have hr_sub_log : ((r : ℝ) - 1) * (Real.log K₁ + Real.log (Real.log n) - Real.log n) ≤
              (r : ℝ) * Real.log K₁ + (r : ℝ) * Real.log (Real.log n) -
                (r : ℝ) * Real.log n + Real.log n := by
            have h1 : ((r : ℝ) - 1) * (Real.log K₁ + Real.log (Real.log n)) ≤
                (r : ℝ) * (Real.log K₁ + Real.log (Real.log n)) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (add_nonneg (Real.log_nonneg (le_max_left 1 _)) (Real.log_pos hlog1).le)
            linarith
          have hM_in : Real.log 48 + ((1 + Real.log A_sum) + Real.log K₁ - (c - 1) +
              (P.m : ℝ) * C * p n) ≤ (1 / 48 : ℝ) * Real.log n := by
            have := le_abs_self (Real.log A_sum); have := neg_le_abs c
            have := le_abs_self M_const; dsimp [M_const] at *; linarith
          have hr_const : (r : ℝ) * (Real.log 48 + ((1 + Real.log A_sum) + Real.log K₁ -
              (c - 1) + (P.m : ℝ) * C * p n)) ≤ (1 / 48 : ℝ) * (r : ℝ) * Real.log n :=
            (mul_le_mul_of_nonneg_left hM_in hr_nn).trans_eq (by ring)
          have hr_ll : (r : ℝ) * Real.log (Real.log n) ≤
              (r : ℝ) * Real.log 48 + (1 / 48 : ℝ) * (r : ℝ) * Real.log n :=
            (mul_le_mul_of_nonneg_left hll hr_nn).trans_eq (by ring)
          linarith
  have hq_lt : q_exp < 1 / 2 := by
    have hexp : -(1 / 24 : ℝ) * Real.log n < Real.log (1 / 2) := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; linarith
    exact (Real.exp_lt_exp.mpr hexp).trans_eq (Real.exp_log (by norm_num))
  have hgeom : ∑ r ∈ Finset.Icc 2 N', q_exp ^ r ≤ 2 * q_exp ^ 2 := by
    have hterm : ∀ r ∈ Finset.Icc 2 N', q_exp ^ r ≤ q_exp ^ 2 * (1 / 2 : ℝ) ^ (r - 2) := by
      intro r hr; have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      calc q_exp ^ r = q_exp ^ 2 * q_exp ^ (r - 2) := by
            rw [← pow_add, show 2 + (r - 2) = r by omega]
        _ ≤ q_exp ^ 2 * (1 / 2 : ℝ) ^ (r - 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.exp_nonneg _) hq_lt.le _) (sq_nonneg _)
    have hsub_img : Finset.Icc 2 N' ⊆ (Finset.range (N' + 1)).image (· + 2) := fun r hr ↦
      Finset.mem_image.mpr ⟨r - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
        by have := Finset.mem_Icc.mp hr; omega⟩
    have hsum_half : ∑ r ∈ Finset.Icc 2 N', (1 / 2 : ℝ) ^ (r - 2) ≤ 2 := by
      calc ∑ r ∈ Finset.Icc 2 N', (1 / 2 : ℝ) ^ (r - 2)
          ≤ ∑ r ∈ (Finset.range (N' + 1)).image (· + 2), (1 / 2 : ℝ) ^ (r - 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity
        _ = ∑ j ∈ Finset.range (N' + 1), (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp
        _ = 2 * (1 - (1 / 2 : ℝ) ^ (N' + 1)) := by
            rw [geom_sum_eq (by norm_num) (N' + 1)]; ring
        _ ≤ 2 := by
            have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N' + 1) := pow_nonneg (by norm_num) _
            linarith
    calc ∑ r ∈ Finset.Icc 2 N', q_exp ^ r
        ≤ ∑ r ∈ Finset.Icc 2 N', q_exp ^ 2 * (1 / 2 : ℝ) ^ (r - 2) := Finset.sum_le_sum hterm
      _ = q_exp ^ 2 * ∑ r ∈ Finset.Icc 2 N', (1 / 2 : ℝ) ^ (r - 2) := by rw [← Finset.mul_sum]
      _ ≤ 2 * q_exp ^ 2 := by nlinarith [sq_nonneg q_exp]
  have hq2_eq : q_exp ^ 2 = Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) := by
    dsimp [q_exp]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc (P.measure p n).real
        {G : SimpleGraph (P.Vertex n) | ∃ x : P.Vertex n,
          2 ≤ componentSize G x ∧
            (componentSize G x : ℝ) ≤ (P.bMin / (3 * P.maxInteraction)) * n}
      ≤ (P.measure p n).real (⋃ r ∈ Finset.Icc 2 N', E_r r) :=
        measureReal_mono hsub (measure_ne_top (P.measure p n) _)
    _ ≤ ∑ r ∈ Finset.Icc 2 N', (P.measure p n).real (E_r r) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 2 N', q_exp ^ r := Finset.sum_le_sum hr_bound
    _ ≤ 2 * Real.exp (-(1 / 12 : ℝ) * Real.log (n : ℝ)) := hq2_eq ▸ hgeom

/-! ### 3. Balanced-cut exclusion in the critical connectivity regime -/

private lemma walk_first_exit {V : Type*} {G : SimpleGraph V} {J : Finset V} :
    ∀ {a b : V}, G.Walk a b → a ∈ J → b ∉ J → ∃ u v : V, u ∈ J ∧ v ∉ J ∧ G.Adj u v
  | a, _, .nil, ha, hb => (hb ha).elim
  | a, _, .cons (v := m) ham w', ha, hb => by
    by_cases hm : m ∈ J
    · exact walk_first_exit w' hm hb
    · exact ⟨a, m, ha, hm, ham⟩

private lemma exists_type_pair_balanced_cut (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {n : ℕ} (hn : (0 : ℝ) < n) {β ε : ℝ}
    (hε_m : (P.m : ℝ) * ε < β) (hε_a : ∀ k : Fin P.m, 2 * ε * n < (P.typeCard n k : ℝ))
    (S : Finset (P.Vertex n)) (hS : β * n ≤ (S.card : ℝ)) (hSc : β * n ≤ (Sᶜ.card : ℝ)) :
    ∃ j l : Fin P.m,
      ε * n ≤ ((S ∩ P.typeSet n j).card : ℝ) ∧
      ε * n ≤ ((Sᶜ ∩ P.typeSet n l).card : ℝ) ∧ 0 < P.c j l := by
  classical
  let J_S := Finset.univ.filter fun k : Fin P.m ↦ ε * n ≤ ((S ∩ P.typeSet n k).card : ℝ)
  let J_T := Finset.univ.filter fun k : Fin P.m ↦ ε * n ≤ ((Sᶜ ∩ P.typeSet n k).card : ℝ)
  have hnonempty : ∀ U : Finset (P.Vertex n), β * n ≤ (U.card : ℝ) →
      (Finset.univ.filter fun k : Fin P.m ↦ ε * n ≤ ((U ∩ P.typeSet n k).card : ℝ)).Nonempty := by
    intro U hU; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have hunion : Finset.univ.biUnion (fun k ↦ U ∩ P.typeSet n k) = U := by
      rw [← Finset.inter_biUnion, P.biUnion_typeSet, Finset.inter_univ]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.m))
        fun k ↦ U ∩ P.typeSet n k := fun k _ l _ hkl ↦
      (P.disjoint_typeSet n hkl).mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum : (U.card : ℝ) ≤ (P.m : ℝ) * (ε * n) := by
      rw [← hunion, Finset.card_biUnion hdisj, Nat.cast_sum]
      calc ∑ k : Fin P.m, ((U ∩ P.typeSet n k).card : ℝ)
          ≤ ∑ _k : Fin P.m, (ε * n) :=
            Finset.sum_le_sum fun k _ ↦ (not_le.mp (hemp (Finset.mem_univ k))).le
        _ = (P.m : ℝ) * (ε * n) := by simp [nsmul_eq_mul]
    nlinarith
  have hJS_ne : J_S.Nonempty := hnonempty S hS
  have hJT_ne : J_T.Nonempty := hnonempty Sᶜ hSc
  have huniv : ∀ k : Fin P.m, k ∈ J_S ∨ k ∈ J_T := fun k ↦ by
    by_contra hnot; obtain ⟨hkS, hkT⟩ := not_or.mp hnot
    simp only [J_S, J_T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hkS hkT
    have hunion : (S ∩ P.typeSet n k) ∪ (Sᶜ ∩ P.typeSet n k) = P.typeSet n k := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have hdisj : Disjoint (S ∩ P.typeSet n k) (Sᶜ ∩ P.typeSet n k) :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard : (P.typeCard n k : ℝ) =
        ((S ∩ P.typeSet n k).card : ℝ) + ((Sᶜ ∩ P.typeSet n k).card : ℝ) := by
      nth_rw 1 [← P.card_typeSet, ← hunion]
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    linarith [hε_a k]
  by_cases hinter : ∃ j : Fin P.m, j ∈ J_S ∧ j ∈ J_T
  · obtain ⟨j, hjS, hjT⟩ := hinter
    obtain ⟨l, hl⟩ := (P.bVec_pos_iff j).mp (hb.trans_le (P.bMin_le_bVec j))
    rcases huniv l with hlS | hlT
    · exact ⟨l, j, (Finset.mem_filter.mp hlS).2, (Finset.mem_filter.mp hjT).2,
        by rw [P.hc_symm.apply]; exact hl⟩
    · exact ⟨j, l, (Finset.mem_filter.mp hjS).2, (Finset.mem_filter.mp hlT).2, hl⟩
  · obtain ⟨j₀, hj₀⟩ := hJS_ne; obtain ⟨l₀, hl₀⟩ := hJT_ne
    obtain ⟨w⟩ := hconn.preconnected j₀ l₀
    obtain ⟨j₁, j₂, hj₁, hj₂_not, hadj⟩ := walk_first_exit w hj₀ fun h ↦ hinter ⟨l₀, h, hl₀⟩
    exact ⟨j₁, j₂, (Finset.mem_filter.mp hj₁).2,
      (Finset.mem_filter.mp ((huniv j₂).resolve_left hj₂_not)).2,
      ((P.collapsedGraph_adj j₁ j₂).mp hadj).2⟩

/-- **Balanced-cut exclusion in the critical regime**: under `P.IsConnectedCollapsed` and
`n * b * p(n) - log n → c`, for any `β > 0`, the probability that there exists a vertex subset
`S` with `|S| ≥ β n`, `|Sᶜ| ≥ β n`, and no edges crossing between `S` and `Sᶜ` tends to `0`. -/
theorem tendsto_exists_balanced_cut_zero (P : GraphModelParams) (hb : 0 < P.bMin)
    (hconn : P.IsConnectedCollapsed) {c : ℝ} {p : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.bMin * p n - Real.log n) atTop (𝓝 c))
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n ↦ (P.measure p n).real
      {G : SimpleGraph (P.Vertex n) | ∃ S : Finset (P.Vertex n),
        β * n ≤ (S.card : ℝ) ∧ β * n ≤ (Sᶜ.card : ℝ) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v})
      atTop (𝓝 0) := by
  classical
  let A_sum : ℝ := ∑ k : Fin P.m, P.a k
  let aMin : ℝ := Finset.univ.inf' P.univ_nonempty P.a
  have haMin_pos : 0 < aMin := (Finset.lt_inf'_iff P.univ_nonempty).mpr fun k _ ↦ P.ha k
  have haMin_le : ∀ k : Fin P.m, aMin ≤ P.a k := fun k ↦ Finset.inf'_le P.a (Finset.mem_univ k)
  let ε : ℝ := (1 / 4 : ℝ) * min (β / P.m) aMin
  have hm_pos : (0 : ℝ) < P.m := Nat.cast_pos.mpr P.hm
  have hε_m : (P.m : ℝ) * ε < β := by
    have h1 : ε ≤ (1 / 4 : ℝ) * (β / P.m) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
    rw [show (P.m : ℝ) * ((1 / 4 : ℝ) * (β / P.m)) = (1 / 4 : ℝ) * β by
      field_simp [hm_pos.ne']] at h2
    linarith
  let posPairs : Finset (Fin P.m × Fin P.m) := Finset.univ.filter fun kl ↦ 0 < P.c kl.1 kl.2
  have hpos_ne : posPairs.Nonempty := by
    obtain ⟨k₀⟩ := P.nonempty_fin; obtain ⟨l₀, hl₀⟩ := (P.bMin_pos_iff.mp hb) k₀
    exact ⟨(k₀, l₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩⟩
  let cMinPos : ℝ := posPairs.inf' hpos_ne fun kl ↦ P.c kl.1 kl.2
  have hcMin_pos : 0 < cMinPos :=
    (Finset.lt_inf'_iff hpos_ne).mpr fun kl hkl ↦ (Finset.mem_filter.mp hkl).2
  have hcMin_le : ∀ k l : Fin P.m, 0 < P.c k l → cMinPos ≤ P.c k l := fun k l hkl ↦
    Finset.inf'_le (s := posPairs) (fun q : Fin P.m × Fin P.m ↦ P.c q.1 q.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, l), hkl⟩)
  let K_cut : ℝ := ε ^ 2 * cMinPos / (2 * P.bMin)
  have hε_pos : 0 < ε := mul_pos (by norm_num) (lt_min (div_pos hβ hm_pos) haMin_pos)
  have hK_cut_pos : 0 < K_cut := by positivity
  obtain ⟨_, _, hev_p⟩ := critical_prob_asymptotics P hb hp
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hub_tendsto :
      Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * (Real.log 2 * A_sum - K_cut * Real.log n)))
        atTop (𝓝 0) := by
    have hexp_neg : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_neg
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    filter_upwards [(hlog_top.const_mul_atTop hK_cut_pos).eventually
      (eventually_ge_atTop (Real.log 2 * A_sum + 1))] with n hbig
    refine Real.exp_le_exp.mpr ?_
    have : Real.log 2 * A_sum - K_cut * Real.log n ≤ -1 := by linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (4 / aMin)), hev_p,
    hlog_top.eventually (eventually_gt_atTop (max 0 (2 * (1 - c))))] with
    n hn hna ⟨hp_pos, hCp, hbp_lo, _, _⟩ hlog_big
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log n := (le_max_left _ _).trans_lt hlog_big
  have hbp_half : (1 / 2 : ℝ) * Real.log n ≤ (n : ℝ) * P.bMin * p n := by
    have : 2 * (1 - c) < Real.log n := (le_max_right _ _).trans_lt hlog_big; linarith
  have hε_a : ∀ k : Fin P.m, 2 * ε * (n : ℝ) < (P.typeCard n k : ℝ) := fun k ↦ by
    have h1 : 4 < aMin * n := by linarith [(div_lt_iff₀ haMin_pos).mp hna]
    have h2 : 4 < P.a k * n := h1.trans_le (mul_le_mul_of_nonneg_right (haMin_le k) hnr.le)
    have hfl : P.a k * n - 1 < (P.typeCard n k : ℝ) := by
      rw [P.typeCard_def]; linarith [Nat.lt_floor_add_one (P.a k * n)]
    have h4 : ε ≤ (1 / 4 : ℝ) * P.a k :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (haMin_le k) (by norm_num))
    nlinarith [P.ha k]
  let Bal := Finset.univ.filter fun S : Finset (P.Vertex n) ↦
    β * n ≤ (S.card : ℝ) ∧ β * n ≤ (Sᶜ.card : ℝ)
  have hev_eq : {G : SimpleGraph (P.Vertex n) | ∃ S : Finset (P.Vertex n),
        β * n ≤ (S.card : ℝ) ∧ β * n ≤ (Sᶜ.card : ℝ) ∧ ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} =
      ⋃ S ∈ Bal, {G : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} := by
    ext G; simp [Bal, and_assoc]
  have hS_bound : ∀ S ∈ Bal,
      (P.measure p n).real {G : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} ≤
        Real.exp (-K_cut * n * Real.log n) := by
    intro S hS; obtain ⟨hScard, hSccard⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨j, l, hj, hl, hjl⟩ :=
      exists_type_pair_balanced_cut P hb hconn hnr hε_m hε_a S hScard hSccard
    let V_s := S ∩ P.typeSet n j; let W_s := Sᶜ ∩ P.typeSet n l
    have hdisj : Disjoint V_s W_s :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : {G : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} ⊆
        {G : SimpleGraph (P.Vertex n) | ∀ u ∈ V_s, ∀ v ∈ W_s, ¬ G.Adj u v} := fun G hG u hu v hv ↦
      hG u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
    have hprob : (P.measure p n).real
          {G : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v} ≤
        Real.exp (-(∑ v ∈ W_s, ∑ u ∈ V_s, (P.edgeProb (p n) n s(u, v) : ℝ))) := by
      refine (measureReal_mono hsub (measure_ne_top (P.measure p n) _)).trans ?_
      rw [P.measure_def]
      exact inhomogeneousRandomMeasure_real_no_edge_between_le_exp (P.edgeProb (p n) n) hdisj
    refine hprob.trans (Real.exp_le_exp.mpr ?_)
    have hsum_eq : ∑ v ∈ W_s, ∑ u ∈ V_s, (P.edgeProb (p n) n s(u, v) : ℝ) =
        (W_s.card : ℝ) * (V_s.card : ℝ) * (P.c j l * p n) := by
      have hterm : ∀ v ∈ W_s, ∀ u ∈ V_s,
          (P.edgeProb (p n) n s(u, v) : ℝ) = P.c j l * p n := fun v hv u hu ↦ by
        rw [P.edgeProb_mk, (P.mem_typeSet_iff n j u).mp (Finset.mem_inter.mp hu).2,
          (P.mem_typeSet_iff n l v).mp (Finset.mem_inter.mp hv).2,
          clampedProb_eq_of_mem_Icc ⟨mul_nonneg (P.hc_nonneg j l) hp_pos.le,
            (mul_le_mul_of_nonneg_right (P.c_le_maxInteraction j l) hp_pos.le).trans
              (by linarith)⟩]
      rw [Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u hu ↦ hterm v hv u hu]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp_lo : Real.log n / (2 * P.bMin * n) ≤ p n :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hcp_lo : cMinPos * Real.log n / (2 * P.bMin * n) ≤ P.c j l * p n := by
      rw [show cMinPos * Real.log n / (2 * P.bMin * n) =
        cMinPos * (Real.log n / (2 * P.bMin * n)) by ring]
      exact mul_le_mul (hcMin_le j l hjl) hp_lo (by positivity) (P.hc_nonneg j l)
    have hprod_lo : K_cut * n * Real.log n ≤
        (W_s.card : ℝ) * (V_s.card : ℝ) * (P.c j l * p n) := by
      rw [show K_cut * n * Real.log n =
          (ε * n) * (ε * n) * (cMinPos * Real.log n / (2 * P.bMin * n)) by
        dsimp [K_cut]; field_simp [hb.ne', hnr.ne']]
      exact mul_le_mul (mul_le_mul hl hj (by positivity) (Nat.cast_nonneg _))
        hcp_lo (by positivity) (by positivity)
    rw [hsum_eq]; linarith
  have hBal_card : (Bal.card : ℝ) ≤ Real.exp (Real.log 2 * A_sum * n) := by
    have h1 : (Bal.card : ℝ) ≤ (2 : ℝ) ^ P.totalVerts n := by
      exact_mod_cast (Bal.card_le_univ.trans_eq (by rw [Fintype.card_finset, P.card_vertex]))
    have h2 : (2 : ℝ) ^ P.totalVerts n = Real.exp ((P.totalVerts n : ℝ) * Real.log 2) := by
      nth_rw 1 [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; rw [← Real.exp_nat_mul]
    refine h1.trans (h2 ▸ Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_right (totalVerts_le_sum_a_mul P n)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  rw [hev_eq]
  refine (measureReal_biUnion_finset_le Bal _).trans ?_
  calc ∑ S ∈ Bal, (P.measure p n).real
          {G : SimpleGraph (P.Vertex n) | ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v}
      ≤ (Bal.card : ℝ) * Real.exp (-K_cut * n * Real.log n) :=
        (Finset.sum_le_sum hS_bound).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    _ ≤ Real.exp (Real.log 2 * A_sum * n) * Real.exp (-K_cut * n * Real.log n) :=
        mul_le_mul_of_nonneg_right hBal_card (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * (Real.log 2 * A_sum - K_cut * Real.log n)) := by
        rw [← Real.exp_add]; congr 1; ring

end Papers.arxiv_2411_02898
