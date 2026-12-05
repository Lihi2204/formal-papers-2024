module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2405_12876.Defs
public import Papers.arxiv_2405_12876.OTSPLP

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Estimator
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_12876.BridgeLemma
import Papers.arxiv_2405_12876.EulerianTours
import Papers.arxiv_2405_12876.LPRelaxation
import Papers.arxiv_2405_12876.PreflowDecomposition
import Papers.arxiv_2405_12876.RootedForest

/-!
# Approximating Ordered TSP (`OTSP`)

Formalizes Section 3 (`alg:otsp`, Lemmas 4–6) and **Theorem 2 (`thm:otsp`)** of
Böhm–Friggstad–Mömke–Spoerhase (`arXiv:2405.12876`), obtaining a randomized
`(3 / 2 + e⁻¹)`-approximation (`< 1.868`) for Ordered Traveling Salesman Problem.

## Main definitions

- `pmfOfWeights`: builds a `PMF α` from nonnegative real weights summing to `1`.

## Main results

- `prod_one_sub_le_exp`, `sum_pi_filter_not_mem_biUnion`, `expected_minRootedForestCost_of_pi`:
  product-distribution omission bound and Bridge Lemma specialization used by both OTSP and
  `k`-TSPP.
- `otsp_expected_branching_cost_le`: Lemma 4 (`main.tex:315-321`), expected total branching cost
  is at most `OPT_LP`.
- `otsp_expected_forest_cost_le`: Lemma 5 (`lem:cover`, `main.tex:323-332`), expected cost of the
  minimum `T'`-rooted spanning forest is at most `e⁻¹ * OPT_LP`.
- `otsp_parity_correction_lp`: Lemma 6 (`lem:parity`, `main.tex:334-351`), parity correction and
  shortcutting yields a feasible OTSP tour of cost at most
  `∑ i, c(B_i) + c(F_{T'}) + OPT_LP / 2`.
- `otsp_randomized_approx` & `otsp_deterministic_approx`: **Theorem 2 (`thm:otsp`,
  `main.tex:146-148`)**, plus numerical bound `3 / 2 + Real.exp (-1) < 1.868`
  (`otsp_approx_ratio_lt`).
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators ENNReal

section ProbabilityHelpers

/-- Construct a `PMF α` on a finite type from nonnegative real weights summing to `1`. -/
noncomputable def pmfOfWeights {α : Type*} [Fintype α] (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nn a), hw_sum, ENNReal.ofReal_one])

/-- Real-valued probability mass of `pmfOfWeights` equals the given weight. -/
theorem pmfOfWeights_toReal {α : Type*} [Fintype α] (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a, w a = 1) (a : α) :
    (pmfOfWeights w hw_nn hw_sum a).toReal = w a := by
  simp [pmfOfWeights, ENNReal.toReal_ofReal (hw_nn a)]

/-- AM-GM + exponential product bound (`main.tex:328, 469`): for `0 < k`, `p i ≤ 1`, and
`γ ≤ ∑ i, p i`, `∏ i : Fin k, (1 - p i) ≤ Real.exp (-γ)`. -/
theorem prod_one_sub_le_exp {k : ℕ} (hk : 0 < k) {p : Fin k → ℝ} (hp1 : ∀ i, p i ≤ 1)
    {γ : ℝ} (hγ : γ ≤ ∑ i : Fin k, p i) :
    ∏ i : Fin k, (1 - p i) ≤ Real.exp (-γ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let avg : ℝ := (∑ i : Fin k, p i) / k
  have havg1 : avg ≤ 1 := by
    rw [div_le_one hk_pos]
    calc
      ∑ i : Fin k, p i ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hp1 i
      _ = k := by simp
  have hgm : ∏ i : Fin k, (1 - p i) ^ ((k : ℝ)⁻¹) ≤ 1 - avg := by
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ (k : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.2 hk_pos.le
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
      simp [hk_pos.ne']
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ 1 - p i :=
      fun i _ ↦ sub_nonneg.2 (hp1 i)
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (k : ℝ)⁻¹)
      (fun i ↦ 1 - p i) hw_nn hw_sum hz_nn
    have hrhs : ∑ i : Fin k, (k : ℝ)⁻¹ * (1 - p i) = 1 - avg := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp only [avg]
      field_simp [hk_pos.ne']
    linarith
  have hpow : ∏ i : Fin k, (1 - p i) ≤ (1 - avg) ^ k := by
    have hnn_lhs : 0 ≤ ∏ i : Fin k, (1 - p i) ^ ((k : ℝ)⁻¹) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.2 (hp1 i)) _
    have h1 := pow_le_pow_left₀ hnn_lhs hgm k
    have h2 : (∏ i : Fin k, (1 - p i) ^ ((k : ℝ)⁻¹)) ^ k = ∏ i : Fin k, (1 - p i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.2 (hp1 i)),
        inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    rwa [h2] at h1
  have hexp : (1 - avg) ^ k ≤ Real.exp (-γ) := by
    refine Real.one_sub_pow_le_exp havg1 ?_
    dsimp only [avg]
    rwa [mul_div_cancel₀ _ hk_pos.ne']
  exact hpow.trans hexp

/-- Exact omission probability of a vertex `v` under an independent product `PMF.pi p` of
subset-valued random variables. -/
theorem sum_pi_filter_not_mem_biUnion {V : Type*} [DecidableEq V] {k : ℕ}
    {α : Fin k → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i))
    (S : ∀ i : Fin k, α i → Finset V) (v : V) :
    (∑ ω ∈ (Finset.univ : Finset (∀ i, α i)).filter
        (fun ω ↦ v ∉ Finset.univ.biUnion fun i ↦ S i (ω i)),
      (Cslib.Probability.PMF.pi p ω).toReal) =
    ∏ i : Fin k, (1 - ∑ a ∈ (Finset.univ : Finset (α i)).filter (fun a ↦ v ∈ S i a),
      (p i a).toReal) := by
  classical
  let f : ∀ i : Fin k, α i → ℝ := fun i a ↦ if v ∉ S i a then 1 else 0
  have hprod : ∀ ω : ∀ i, α i, (∏ i : Fin k, f i (ω i)) =
      if v ∉ Finset.univ.biUnion (fun i ↦ S i (ω i)) then 1 else 0 := by
    intro ω
    by_cases hmem : v ∈ Finset.univ.biUnion (fun i ↦ S i (ω i))
    · simp only [hmem, not_true_eq_false, ↓reduceIte]
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hmem
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : v ∉ S i (ω i) := fun h ↦ hmem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)
      simp [f, hi]
  have hL : ∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal * ∏ i : Fin k, f i (ω i) =
      ∑ ω ∈ (Finset.univ : Finset (∀ i, α i)).filter
        (fun ω ↦ v ∉ Finset.univ.biUnion fun i ↦ S i (ω i)),
      (Cslib.Probability.PMF.pi p ω).toReal := by
    simp_rw [hprod]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
  have hR : ∀ i : Fin k, ∑ a : α i, (p i a).toReal * f i a =
      1 - ∑ a ∈ (Finset.univ : Finset (α i)).filter (fun a ↦ v ∈ S i a), (p i a).toReal := by
    intro i
    have hsum1 : ∑ a : α i, (p i a).toReal = 1 := by
      have henn : ∑ a : α i, p i a = 1 := by rw [← (p i).tsum_coe, tsum_fintype]
      rw [← ENNReal.toReal_sum (fun a _ ↦ (p i).apply_ne_top a), henn, ENNReal.toReal_one]
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (α i)))
      (p := fun a ↦ v ∈ S i a) (f := fun a ↦ (p i a).toReal)
    have hfilt : ∑ a : α i, (p i a).toReal * f i a =
        ∑ a ∈ (Finset.univ : Finset (α i)).filter (fun a ↦ v ∉ S i a), (p i a).toReal := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp [f]; split_ifs <;> ring
    linarith
  rw [← hL, Cslib.Probability.PMF.sum_pi_mul_prod]
  exact Finset.prod_congr rfl fun i _ ↦ hR i

/-- Bridge Lemma applied to an independent product distribution `PMF.pi p` over random vertex sets
`S i : α i → Finset V`: if each `v ∉ T` is covered by `S i` with probability at least `z i v`
where `γ ≤ ∑ i, z i v`, then `E[c_{T ∪ ⋃_i S_i}] ≤ exp (-γ) * c_T`. -/
theorem expected_minRootedForestCost_of_pi {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {T : Finset V} (hT : T.Nonempty)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i))
    (S : ∀ i : Fin k, α i → Finset V) {γ : ℝ}
    (hcov : ∀ v : V, v ∉ T →
      γ ≤ ∑ i : Fin k, ∑ a ∈ (Finset.univ : Finset (α i)).filter (fun a ↦ v ∈ S i a),
        (p i a).toReal) :
    (∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal *
        minRootedForestCost ⊤ c (T ∪ Finset.univ.biUnion fun i ↦ S i (ω i))) ≤
      Real.exp (-γ) * minRootedForestCost ⊤ c T := by
  classical
  have : Nonempty V := hT.nonempty
  let unionS : (∀ i, α i) → Finset V := fun ω ↦ Finset.univ.biUnion fun i ↦ S i (ω i)
  let μ : PMF (Finset V) := (Cslib.Probability.PMF.pi p).map unionS
  have hbridge := expected_minRootedForestCost_le_pmf (G := (⊤ : SimpleGraph V))
    SimpleGraph.connected_top hc hT μ (γ := Real.exp (-γ)) (by
      intro v hvT
      have hmap_ind : ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A ↦ v ∉ A),
            (μ A).toReal =
          ∑ ω ∈ (Finset.univ : Finset (∀ i, α i)).filter (fun ω ↦ v ∉ unionS ω),
            (Cslib.Probability.PMF.pi p ω).toReal := by
        have h1 := Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.pi p) unionS
          (fun A : Finset V ↦ if v ∉ A then (1 : ℝ) else 0)
        have hL : ∑ A : Finset V, (μ A).toReal * (if v ∉ A then (1 : ℝ) else 0) =
            ∑ A ∈ (Finset.univ : Finset (Finset V)).filter (fun A ↦ v ∉ A), (μ A).toReal := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
        have hR : ∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal *
              (if v ∉ unionS ω then (1 : ℝ) else 0) =
            ∑ ω ∈ (Finset.univ : Finset (∀ i, α i)).filter (fun ω ↦ v ∉ unionS ω),
              (Cslib.Probability.PMF.pi p ω).toReal := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
        dsimp only [μ] at hL
        linarith
      rw [hmap_ind, sum_pi_filter_not_mem_biUnion]
      refine prod_one_sub_le_exp hk (fun i ↦ ?_) (hcov v hvT)
      have hsum1 : ∑ a : α i, (p i a).toReal = 1 := by
        have henn : ∑ a : α i, p i a = 1 := by rw [← (p i).tsum_coe, tsum_fintype]
        rw [← ENNReal.toReal_sum (fun a _ ↦ (p i).apply_ne_top a), henn, ENNReal.toReal_one]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a : α i ↦ (p i a).toReal)
        (Finset.filter_subset (fun a : α i ↦ v ∈ S i a) Finset.univ)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      linarith)
  have hpush := Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.pi p) unionS
    (fun A : Finset V ↦ minRootedForestCost ⊤ c (T ∪ A))
  dsimp only [μ] at hbridge
  linarith

/-- Helper: expectation of a real function under `μ.map f` for a `PMF` on a finite domain `Ω`
equals the finite expectation on `Ω`. -/
theorem tsum_map_mul_eq_sum {Ω β : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → β) (score : β → ℝ) :
    ∑' b : β, ((p.map f) b).toReal * score b = ∑ ω : Ω, (p ω).toReal * score (f ω) := by
  classical
  let img : Finset β := Finset.univ.image f
  have hzero : ∀ b : β, b ∉ img → ((p.map f) b).toReal * score b = 0 := by
    intro b hb
    have hmap0 : (p.map f) b = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hne : b ≠ f ω := fun h ↦ hb (Finset.mem_image.2 ⟨ω, Finset.mem_univ _, h.symm⟩)
      simp [hne]
    simp [hmap0]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ b ∈ img, ((p.map f) b).toReal * score b =
      ∑ ω ∈ (Finset.univ : Finset Ω).filter (fun ω ↦ f ω = b), (p ω).toReal * score (f ω) := by
    intro b _
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
      split_ifs <;> simp [p.apply_ne_top])]
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : f ω = b
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_fiberwise_of_maps_to (fun ω _ ↦ Finset.mem_image.2 ⟨ω, Finset.mem_univ _, rfl⟩) _

/-- Elementary Taylor lower bound on `Real.exp 1` giving `Real.exp (-1) ≤ 252 / 685`. -/
theorem exp_neg_one_le_rat : Real.exp (-1) ≤ 252 / 685 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 8
  have hval : (∑ i ∈ Finset.range 8, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 685 / 252 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < 685 / 252 := by norm_num
  calc
    (Real.exp 1)⁻¹ ≤ (685 / 252 : ℝ)⁻¹ := inv_anti₀ hpos hsum
    _ = 252 / 685 := by norm_num

/-- Numerical approximation ratio for OTSP (`main.tex:82, 147`): `3 / 2 + e⁻¹ < 1.868`. -/
theorem otsp_approx_ratio_lt : (3 : ℝ) / 2 + Real.exp (-1) < 1.868 := by
  linarith [exp_neg_one_le_rat]

end ProbabilityHelpers

section OTSPAlgorithm

/-- Every OTSP instance admits at least one feasible OTSP tour. -/
theorem exists_isOTSPTour {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) :
    ∃ tour : List V, IsOTSPTour I.ordered tour := by
  classical
  let rest : List V := (Finset.univ \ Finset.univ.image I.ordered).toList
  let tour : List V := List.ofFn I.ordered ++ rest
  have hnd_ord : (List.ofFn I.ordered).Nodup := List.nodup_ofFn.2 I.ordered_injective
  have hnd_rest : rest.Nodup := Finset.nodup_toList _
  have hnd : tour.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_ord, hnd_rest, fun x hx y hy hEq ↦ ?_⟩
    subst hEq
    have h1 := List.mem_ofFn.1 hx
    obtain ⟨i, rfl⟩ := h1
    have h2 := Finset.mem_toList.1 hy
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hcov : ∀ v : V, v ∈ tour := by
    intro v
    by_cases hv : v ∈ Finset.univ.image I.ordered
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact List.mem_append_right _
        (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩))
  exact ⟨tour, hnd, hcov, ⟨0, Or.inl (by simp [tour])⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 4** (`main.tex:315-321`): for a branching decomposition of an `(LP-kTSPP)` solution,
the expected total cost of the sampled branchings is at most `lpObj c' x`. -/
theorem otsp_expected_branching_cost_le {k : ℕ} {W : Type*} [Fintype W]
    {cW : W → W → ℝ} (hcW : ∀ u v, 0 ≤ cW u v) {s : Fin k → W} {x : Fin k → W × W → ℝ}
    {q : Fin k → ℕ} {B : ∀ i : Fin k, Fin (q i) → Digraph W} {lam : ∀ i : Fin k, Fin (q i) → ℝ}
    (hB : ∀ i j, IsRootedBranching (bidirectedComplete W) (s i) (B i j))
    (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1)
    (hlam_arc : ∀ i u v,
      ∑ j ∈ @Finset.filter _ (fun j ↦ (B i j).Adj u v) (Classical.decPred _)
        (Finset.univ : Finset (Fin (q i))), lam i j ≤ x i (u, v)) :
    (∑ ω : ∀ i : Fin k, Fin (q i),
        (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)) ω).toReal
          * ∑ i : Fin k, digraphArcCost cW (B i (ω i))) ≤
      lpObj cW x := by
  classical
  let p : ∀ i : Fin k, PMF (Fin (q i)) := fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)
  rw [Cslib.Probability.PMF.sum_pi_mul_sum p (fun i j ↦ digraphArcCost cW (B i j)), lpObj_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : ∑ j : Fin (q i), (p i j).toReal * digraphArcCost cW (B i j) =
      ∑ j : Fin (q i), lam i j * digraphArcCost cW (B i j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [pmfOfWeights_toReal]
  rw [h1, arcVecCost_eq_sum]
  have hL : ∑ j : Fin (q i), lam i j * digraphArcCost cW (B i j) =
      ∑ e ∈ (Finset.univ : Finset (W × W)).filter (fun e ↦ (bidirectedComplete W).Adj e.1 e.2),
        cW e.1 e.2 *
          ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ (B i j).Adj e.1 e.2),
            lam i j := by
    calc
      ∑ j : Fin (q i), lam i j * digraphArcCost cW (B i j)
        = ∑ j : Fin (q i), ∑ e ∈ (Finset.univ : Finset (W × W)).filter
              (fun e ↦ (bidirectedComplete W).Adj e.1 e.2),
            if (B i j).Adj e.1 e.2 then lam i j * cW e.1 e.2 else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [digraphArcCost_eq_sum, Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ ⟨(hB i j).le h, h⟩, fun h ↦ h.2⟩
      _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hL]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (hlam_arc i e.1 e.2) (hcW e.1 e.2)

/-- **Lemma 5 (`lem:cover`, `main.tex:323-332`)**: under independent branching sampling in
Algorithm 1, the expected minimum `T'`-rooted spanning forest cost on `V` is at most
`e⁻¹ * OPT_LP`. -/
theorem otsp_expected_forest_cost_le {k : ℕ} (I : OTSPInstance V k)
    {x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ} {z : Fin k → V ⊕ Fin k → ℝ}
    (hLP : IsLPFeasible (otspSplitSrc I) (otspSplitDst I) x z)
    {q : Fin k → ℕ} {B : ∀ i : Fin k, Fin (q i) → Digraph (V ⊕ Fin k)}
    {lam : ∀ i : Fin k, Fin (q i) → ℝ}
    (hlam_nn : ∀ i j, 0 ≤ lam i j) (hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1)
    (hlam_cov : ∀ i (v : V ⊕ Fin k),
      rootConnectivity (bidirectedComplete (V ⊕ Fin k)) (otspSplitSrc I i) (x i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (otspSplitSrc I i) (B i j)), lam i j) :
    (∑ ω : ∀ i : Fin k, Fin (q i),
        (Cslib.Probability.PMF.pi (fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)) ω).toReal
          * minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric)
              (Finset.univ.biUnion fun i ↦
                (branchingVerts (otspSplitSrc I i) (B i (ω i))).image (otspSplitProj I))) ≤
      Real.exp (-1) * lpObj (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) x := by
  classical
  let T : Finset V := Finset.univ.image I.ordered
  have hT_ne : T.Nonempty :=
    ⟨I.ordered ⟨0, I.hk⟩, Finset.mem_image.2 ⟨⟨0, I.hk⟩, Finset.mem_univ _, rfl⟩⟩
  let p : ∀ i : Fin k, PMF (Fin (q i)) := fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)
  let S : ∀ i : Fin k, Fin (q i) → Finset V :=
    fun i j ↦ (branchingVerts (otspSplitSrc I i) (B i j)).image (otspSplitProj I)
  have hT_sub : ∀ ω : ∀ i : Fin k, Fin (q i),
      T ∪ Finset.univ.biUnion (fun i ↦ S i (ω i)) = Finset.univ.biUnion (fun i ↦ S i (ω i)) := by
    intro ω
    rw [Finset.union_eq_right]
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ?_⟩
    exact ⟨otspSplitSrc I i, root_mem_branchingVerts _ _, rfl⟩
  have hbr := expected_minRootedForestCost_of_pi I.hk
    (edgeCostOfMetric_nonneg I.cost I.isPseudometric) hT_ne p S (γ := 1) (by
      intro v hvT
      have hv_nt : (Sum.inl v : V ⊕ Fin k) ∉ terminalSet (otspSplitSrc I) (otspSplitDst I) := by
        rw [mem_terminalSet]; push Not
        refine ⟨fun i h ↦ hvT (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Sum.inl.inj h⟩),
          fun _ h ↦ by cases h⟩
      rw [← hLP.cover_nonterm (Sum.inl v) hv_nt]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hz_le := (z_le_rootConnectivity hLP i hv_nt).trans (hlam_cov i (Sum.inl v))
      have hsub : (Finset.univ : Finset (Fin (q i))).filter
            (fun j ↦ Sum.inl v ∈ branchingVerts (otspSplitSrc I i) (B i j)) ⊆
          (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ v ∈ S i j) := by
        intro j hj
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ?_⟩
        exact ⟨Sum.inl v, (Finset.mem_filter.1 hj).2, rfl⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hlam_nn i j)
      have heq : ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ v ∈ S i j),
            (p i j).toReal =
          ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ v ∈ S i j), lam i j :=
        Finset.sum_congr rfl fun j _ ↦ pmfOfWeights_toReal (lam i) (hlam_nn i) (hlam_sum i) j
      linarith)
  simp_rw [hT_sub] at hbr
  have hcT_le := minRootedForestCost_otsp_le_lpObj I hLP
  have hexp_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  exact hbr.trans (mul_le_mul_of_nonneg_left hcT_le hexp_nn)

/-- **Lemma 6 (`lem:parity`, `main.tex:334-351`)**: given sampled split-terminal branchings `B_i`
each reaching `t'_i`, a `T'`-rooted spanning forest `F` on `V`, and a feasible split-terminal LP
solution `(x, z)`, produces a feasible OTSP tour of cost at most
`∑ i, c'(B_i) + c(F) + OPT_LP / 2`. -/
theorem otsp_parity_correction_lp {k : ℕ} (I : OTSPInstance V k)
    {x : Fin k → (V ⊕ Fin k) × (V ⊕ Fin k) → ℝ} {z : Fin k → V ⊕ Fin k → ℝ}
    (hLP : IsLPFeasible (otspSplitSrc I) (otspSplitDst I) x z)
    (B : Fin k → Digraph (V ⊕ Fin k))
    (hreach : ∀ i : Fin k, otspSplitDst I i ∈ branchingVerts (otspSplitSrc I i) (B i))
    (F : SimpleGraph V)
    (hF : IsRootedSpanningForest ⊤
      (Finset.univ.biUnion fun i : Fin k ↦
        (branchingVerts (otspSplitSrc I i) (B i)).image (otspSplitProj I)) F) :
    ∃ tour : List V, IsOTSPTour I.ordered tour ∧
      tourCost I.cost tour ≤
        (∑ i : Fin k,
          digraphArcCost (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) (B i)) +
        forestCost (edgeCostOfMetric I.cost I.isPseudometric) F +
        lpObj (fun u v ↦ I.cost (otspSplitProj I u) (otspSplitProj I v)) x / 2 := by
  obtain ⟨hy_nn, hy_cut, hy_cost⟩ := otsp_symmetrized_cut I hLP
  obtain ⟨tour, htour, hcost⟩ := otsp_parity_correction_projected I (otspSplitProj I)
    (otspSplitSrc I) (otspSplitDst I) (fun _ ↦ rfl) (fun _ ↦ rfl) B hreach F hF hy_nn hy_cut
  exact ⟨tour, htour, hy_cost ▸ hcost⟩

end OTSPAlgorithm

section OTSPMainTheorems

/-- **Theorem 2 (`thm:otsp`, randomized `PMF` form, `main.tex:146-148`)**: for every OTSP
instance `I`, Algorithm 1 yields a finitely-supported probability distribution `μ : PMF (List V)`
supported entirely on feasible OTSP tours whose expected cost is at most
`(3 / 2 + e⁻¹) * tourCost I.cost tourOpt` for every feasible OTSP tour `tourOpt`. -/
theorem otsp_randomized_approx {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) :
    ∃ μ : PMF (List V),
      μ.support.Finite ∧
      (∀ tour ∈ μ.support, IsOTSPTour I.ordered tour) ∧
      ∀ tourOpt : List V, IsOTSPTour I.ordered tourOpt →
        (∑' tour : List V, (μ tour).toReal * tourCost I.cost tour) ≤
          (3 / 2 + Real.exp (-1)) * tourCost I.cost tourOpt := by
  classical
  let π := otspSplitProj I
  let c' : (V ⊕ Fin k) → (V ⊕ Fin k) → ℝ := fun u v ↦ I.cost (π u) (π v)
  have hc' : IsPseudometric c' := I.isPseudometric.comp π
  have hdist := otspSplit_distinctEndpoints I
  -- 1. Obtain an optimal LP solution `(x*, z*)` via `exists_isOTSPTour` + `exists_opt_lp_solution`.
  obtain ⟨tour₀, htour₀⟩ := exists_isOTSPTour I
  obtain ⟨x₀, z₀, hLP₀, _⟩ := otsp_split_lp_validity I htour₀
  obtain ⟨xStar, zStar, hLP, hopt⟩ := exists_opt_lp_solution hc'.nonneg ⟨x₀, z₀, hLP₀⟩
  -- 2. Apply Bang-Jensen–Frank–Jackson (`thm:bj`) to each commodity `xStar i`.
  have hdecomp : ∀ i : Fin k,
      ∃ (q : ℕ) (B : Fin q → Digraph (V ⊕ Fin k)) (lam : Fin q → ℝ),
        (∀ j, IsRootedBranching (bidirectedComplete (V ⊕ Fin k)) (otspSplitSrc I i) (B j)) ∧
        (∀ j, 0 ≤ lam j) ∧
        (∑ j : Fin q, lam j = 1) ∧
        (∀ u v, ∑ j ∈ Finset.univ.filter (fun j ↦ (B j).Adj u v), lam j ≤ xStar i (u, v)) ∧
        (∀ v, rootConnectivity (bidirectedComplete (V ⊕ Fin k)) (otspSplitSrc I i) (xStar i) v ≤
          ∑ j ∈ Finset.univ.filter
            (fun j ↦ v ∈ branchingVerts (otspSplitSrc I i) (B j)), lam j) := fun i ↦
    exists_branching_decomposition_of_preflow (isPreflow_of_isLPFeasible hLP i)
      (fun v _ ↦ rootConnectivity_le_one hLP i v)
  let q : Fin k → ℕ := fun i ↦ (hdecomp i).choose
  let B : ∀ i : Fin k, Fin (q i) → Digraph (V ⊕ Fin k) := fun i ↦ (hdecomp i).choose_spec.choose
  let lam : ∀ i : Fin k, Fin (q i) → ℝ := fun i ↦ (hdecomp i).choose_spec.choose_spec.choose
  have hB : ∀ i j, IsRootedBranching (bidirectedComplete (V ⊕ Fin k)) (otspSplitSrc I i) (B i j) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.1
  have hlam_nn : ∀ i j, 0 ≤ lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.1
  have hlam_sum : ∀ i, ∑ j : Fin (q i), lam i j = 1 :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.1
  have hlam_arc : ∀ i u v,
      ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter (fun j ↦ (B i j).Adj u v), lam i j ≤
        xStar i (u, v) :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hlam_cov : ∀ i v,
      rootConnectivity (bidirectedComplete (V ⊕ Fin k)) (otspSplitSrc I i) (xStar i) v ≤
        ∑ j ∈ (Finset.univ : Finset (Fin (q i))).filter
          (fun j ↦ v ∈ branchingVerts (otspSplitSrc I i) (B i j)), lam i j :=
    fun i ↦ (hdecomp i).choose_spec.choose_spec.choose_spec.2.2.2.2
  -- 3. Every positive-weight branching reaches `otspSplitDst I i`.
  have hpos_reach : ∀ (i : Fin k) (j : Fin (q i)), 0 < lam i j →
      otspSplitDst I i ∈ branchingVerts (otspSplitSrc I i) (B i j) := by
    intro i j hj
    by_contra hnot
    have hcov_t : 1 ≤ ∑ l ∈ (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ otspSplitDst I i ∈ branchingVerts (otspSplitSrc I i) (B i l)), lam i l := by
      rw [← rootConnectivity_dst_eq_one hdist hLP i]
      exact hlam_cov i (otspSplitDst I i)
    have hsub : (Finset.univ : Finset (Fin (q i))).filter
        (fun l ↦ otspSplitDst I i ∈ branchingVerts (otspSplitSrc I i) (B i l)) ⊆
        Finset.univ.erase j := by
      intro l hl
      exact Finset.mem_erase.2 ⟨fun hEq ↦ hnot (hEq ▸ (Finset.mem_filter.1 hl).2),
        Finset.mem_univ _⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ ↦ hlam_nn i l)
    have her : ∑ l ∈ (Finset.univ : Finset (Fin (q i))).erase j, lam i l = 1 - lam i j := by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (q i))) (lam i) (Finset.mem_univ j),
        hlam_sum i]
    linarith
  -- 4. For each outcome `ω : ∀ i, Fin (q i)`, define the output OTSP tour `tourOf ω`.
  let p : ∀ i : Fin k, PMF (Fin (q i)) := fun i ↦ pmfOfWeights (lam i) (hlam_nn i) (hlam_sum i)
  let piP : PMF (∀ i : Fin k, Fin (q i)) := Cslib.Probability.PMF.pi p
  let T' : (∀ i : Fin k, Fin (q i)) → Finset V := fun ω ↦
    Finset.univ.biUnion fun i ↦ (branchingVerts (otspSplitSrc I i) (B i (ω i))).image π
  have hT'_ne : ∀ ω, (T' ω).Nonempty := fun ω ↦
    ⟨I.ordered ⟨0, I.hk⟩, Finset.mem_biUnion.2 ⟨⟨0, I.hk⟩, Finset.mem_univ _,
      Finset.mem_image.2 ⟨otspSplitSrc I ⟨0, I.hk⟩, root_mem_branchingVerts _ _, rfl⟩⟩⟩
  have htour_ex : ∀ ω : ∀ i : Fin k, Fin (q i),
      (∀ i, 0 < lam i (ω i)) →
      ∃ tour : List V, IsOTSPTour I.ordered tour ∧
        tourCost I.cost tour ≤
          (∑ i : Fin k, digraphArcCost c' (B i (ω i))) +
          minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric) (T' ω) +
          lpObj c' xStar / 2 := by
    intro ω hω
    have : Nonempty V := ⟨I.ordered ⟨0, I.hk⟩⟩
    obtain ⟨F, hFmin⟩ := exists_isMinRootedSpanningForest (G := (⊤ : SimpleGraph V))
      (edgeCostOfMetric I.cost I.isPseudometric)
      (exists_isRootedSpanningForest_of_connected SimpleGraph.connected_top (hT'_ne ω))
    obtain ⟨tour, htour, hcost⟩ := otsp_parity_correction_lp I hLP (fun i ↦ B i (ω i))
      (fun i ↦ hpos_reach i (ω i) (hω i)) F hFmin.isForest
    exact ⟨tour, htour, hFmin.forestCost_eq ▸ hcost⟩
  let tourOf : (∀ i : Fin k, Fin (q i)) → List V := fun ω ↦
    if h : ∀ i, 0 < lam i (ω i) then (htour_ex ω h).choose else tour₀
  have htourOf_feas : ∀ ω, IsOTSPTour I.ordered (tourOf ω) := by
    intro ω; dsimp only [tourOf]; split_ifs with h
    · exact (htour_ex ω h).choose_spec.1
    · exact htour₀
  have hpi_pos : ∀ ω, piP ω ≠ 0 → ∀ i, 0 < lam i (ω i) := by
    intro ω hne i
    have hpi_eq : piP ω = ∏ j : Fin k, p j (ω j) := Cslib.Probability.PMF.pi_apply p ω
    have hpi_i : p i (ω i) ≠ 0 := by
      intro h0
      exact hne (by rw [hpi_eq]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlam_ne : lam i (ω i) ≠ 0 := by
      intro h0
      exact hpi_i (by simp [p, pmfOfWeights, h0])
    exact lt_of_le_of_ne (hlam_nn i (ω i)) (Ne.symm hlam_ne)
  -- 5. Expected cost bound via Lemmas 4, 5, and 6.
  let μ : PMF (List V) := piP.map tourOf
  have hsupp_fin : μ.support.Finite := by
    refine (Set.finite_range tourOf).subset ?_
    intro tour htour
    rw [PMF.mem_support_iff] at htour
    by_contra hnot
    apply htour
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    have hne : tour ≠ tourOf ω := fun h ↦ hnot ⟨ω, h.symm⟩
    simp [hne]
  have hsupp_feas : ∀ tour ∈ μ.support, IsOTSPTour I.ordered tour := by
    intro tour htour
    rw [PMF.mem_support_iff] at htour
    by_contra hnot
    apply htour
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    have hne : tour ≠ tourOf ω := fun h ↦ hnot (h ▸ htourOf_feas ω)
    simp [hne]
  have hExp_lp : (∑' tour : List V, (μ tour).toReal * tourCost I.cost tour) ≤
      (3 / 2 + Real.exp (-1)) * lpObj c' xStar := by
    rw [tsum_map_mul_eq_sum piP tourOf (tourCost I.cost)]
    have hpoint : ∀ ω : ∀ i : Fin k, Fin (q i),
        (piP ω).toReal * tourCost I.cost (tourOf ω) ≤
        (piP ω).toReal * ((∑ i : Fin k, digraphArcCost c' (B i (ω i))) +
          minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric) (T' ω) +
          lpObj c' xStar / 2) := by
      intro ω
      by_cases h0 : piP ω = 0
      · simp [h0]
      · have hpos := hpi_pos ω h0
        have hcost := (htour_ex ω hpos).choose_spec.2
        have hEq : tourOf ω = (htour_ex ω hpos).choose := by simp [tourOf, hpos]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hcost ENNReal.toReal_nonneg
    have hsum_pi : ∑ ω : ∀ i : Fin k, Fin (q i), (piP ω).toReal = 1 := by
      have henn : ∑ ω : ∀ i : Fin k, Fin (q i), piP ω = 1 := by
        rw [← piP.tsum_coe, tsum_fintype]
      rw [← ENNReal.toReal_sum (fun ω _ ↦ piP.apply_ne_top ω), henn, ENNReal.toReal_one]
    have hlem4 := otsp_expected_branching_cost_le hc'.nonneg hB hlam_nn hlam_sum hlam_arc
    have hlem5 := otsp_expected_forest_cost_le I hLP hlam_nn hlam_sum hlam_cov
    calc
      ∑ ω, (piP ω).toReal * tourCost I.cost (tourOf ω)
        ≤ ∑ ω, (piP ω).toReal * ((∑ i : Fin k, digraphArcCost c' (B i (ω i))) +
            minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric) (T' ω) +
            lpObj c' xStar / 2) := Finset.sum_le_sum fun ω _ ↦ hpoint ω
      _ = (∑ ω, (piP ω).toReal * ∑ i : Fin k, digraphArcCost c' (B i (ω i))) +
          (∑ ω, (piP ω).toReal *
            minRootedForestCost ⊤ (edgeCostOfMetric I.cost I.isPseudometric) (T' ω)) +
          (∑ ω, (piP ω).toReal) * (lpObj c' xStar / 2) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ lpObj c' xStar + Real.exp (-1) * lpObj c' xStar + 1 * (lpObj c' xStar / 2) := by
            rw [hsum_pi]
            linarith [hlem4, hlem5]
      _ = (3 / 2 + Real.exp (-1)) * lpObj c' xStar := by ring
  refine ⟨μ, hsupp_fin, hsupp_feas, fun tourOpt hoptTour ↦ ?_⟩
  obtain ⟨xOpt, zOpt, hLPopt, hcostOpt⟩ := otsp_split_lp_validity I hoptTour
  have hle_opt : lpObj c' xStar ≤ tourCost I.cost tourOpt := (hopt xOpt zOpt hLPopt).trans hcostOpt
  have hratio_nn : 0 ≤ (3 : ℝ) / 2 + Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  exact hExp_lp.trans (mul_le_mul_of_nonneg_left hle_opt hratio_nn)

/-- **Theorem 2 (`thm:otsp`, deterministic existence corollary)**: every OTSP instance `I` admits
a feasible OTSP tour whose cost is at most `(3 / 2 + e⁻¹) * tourCost I.cost tourOpt` for every
feasible OTSP tour `tourOpt`. -/
theorem otsp_deterministic_approx {V : Type*} [Fintype V] {k : ℕ} (I : OTSPInstance V k) :
    ∃ tour : List V, IsOTSPTour I.ordered tour ∧
      ∀ tourOpt : List V, IsOTSPTour I.ordered tourOpt →
        tourCost I.cost tour ≤ (3 / 2 + Real.exp (-1)) * tourCost I.cost tourOpt := by
  classical
  obtain ⟨μ, hfin, hsupp, hexp⟩ := otsp_randomized_approx I
  let S : Finset (List V) := hfin.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht⟩ := μ.support_nonempty
    exact ⟨t, hfin.mem_toFinset.2 ht⟩
  -- Pick a minimum-cost tour `tourMin ∈ S`.
  obtain ⟨tourMin, hmemMin, hmin⟩ := S.exists_min_image (tourCost I.cost) hS_ne
  refine ⟨tourMin, hsupp tourMin (hfin.mem_toFinset.1 hmemMin), fun tourOpt hoptTour ↦ ?_⟩
  have hsum1 : ∑ t ∈ S, (μ t).toReal = 1 := by
    have henn : ∑ t ∈ S, μ t = 1 := by
      rw [← μ.tsum_coe]
      symm
      exact tsum_eq_sum fun t ht ↦ by
        have hnot : t ∉ μ.support := fun h ↦ ht (hfin.mem_toFinset.2 h)
        rwa [PMF.mem_support_iff, not_not] at hnot
    rw [← ENNReal.toReal_sum (fun t _ ↦ μ.apply_ne_top t), henn, ENNReal.toReal_one]
  have htsum_eq : ∑' t : List V, (μ t).toReal * tourCost I.cost t =
      ∑ t ∈ S, (μ t).toReal * tourCost I.cost t := by
    refine tsum_eq_sum fun t ht ↦ ?_
    have hnot : t ∉ μ.support := fun h ↦ ht (hfin.mem_toFinset.2 h)
    rw [PMF.mem_support_iff, not_not] at hnot
    simp [hnot]
  have hle_exp : tourCost I.cost tourMin ≤ ∑ t ∈ S, (μ t).toReal * tourCost I.cost t := by
    calc
      tourCost I.cost tourMin = (∑ t ∈ S, (μ t).toReal) * tourCost I.cost tourMin := by
        rw [hsum1, one_mul]
      _ = ∑ t ∈ S, (μ t).toReal * tourCost I.cost tourMin := Finset.sum_mul _ _ _
      _ ≤ ∑ t ∈ S, (μ t).toReal * tourCost I.cost t :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hmin t ht) ENNReal.toReal_nonneg
  linarith [hexp tourOpt hoptTour, htsum_eq]

end OTSPMainTheorems

end Papers.arxiv_2405_12876
