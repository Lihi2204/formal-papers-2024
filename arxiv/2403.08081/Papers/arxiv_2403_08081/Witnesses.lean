module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Yixiao Huang, M. Emrullah
   Ildiz, Ankit Singh Rawat, Samet Oymak, "Mechanics of Next Token Prediction with
   Self-Attention", arXiv:2403.08081 (v1), https://arxiv.org/abs/2403.08081. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2403_08081.GradientDescent
public import Papers.arxiv_2403_08081.RegularizationPath
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Pseudo-TPG Characterizations and Intended-Domain Joint Witnesses
Attention-positivity and asymptotic ray-selection pseudo-TPG characterizations together with
concrete multi-sample, multi-token joint witnesses instantiating the global gradient descent and
regularization-path theorems (`arXiv:2403.08081v1`), proved under standard Lean axioms.

## Main declarations
- `pseudoTPG_adj_iff`, `pseudoTPG_eq_pseudoTPG`, `tpg_le_pseudoTPG`: characterization of finite-`W`
  attention-positivity pseudo-TPGs by token co-occurrence, invariance in `(E, W)`, and inclusion of
  the ground-truth token-priority graph under realizability.
- `asympPseudoTPG`, `asympPseudoTPG_def`, `asympPseudoTPG_adj`,
  `asympPseudoTPG_selector_iff_forall_attnLogits_le`, `asympPseudoTPG_adj_iff`,
  `asympPseudoTPG_of_isGraphSVMFeasible`, `asympPseudoTPG_eq_tpg_of_isAcyclicDataset`: asymptotic
  saturated-softmax pseudo-TPG along rays `R • W`, argmax-logit equivalence, SCC vs. strict-priority
  logit separation under `IsGraphSVMFeasible`, and exact recovery of `tpg D` on acyclic datasets.
- `witness_mixed_gd_global_convergence`: non-degenerate mixed cyclic and strict-priority dataset
  (`n = 3, K = 4, d = 4`, `cyclicSubspace E D ≠ ⊥`, `graphSVMSol E D ≠ 0`) jointly instantiating
  `gd_global_convergence`, `gdIter_hard_soft_decomposition`, and
  `exists_radius_logErmRisk_smul_graphSVMSol_le`.
- `witness_mixed_general_reg_path`: non-log smooth strictly decreasing loss (`ℓ u = exp (-u)`) on
  the mixed dataset with `cyclicSolSet E c ℓ D = {0}` and explicit asymptotic coercivity gap,
  jointly instantiating `tendsto_regPathSol_div_atTop`,
  `tendsto_starProjection_regPathSol_of_eq_singleton`, and `tendsto_orthRegPathSol_div_atTop`.
- `witness_acyclic_strictMaxHead_reg_path`: non-degenerate acyclic dataset (`n = 2, K = 3, d = 3`)
  with a genuinely relaxed strict-argmax head (`IsStrictMaxHead E c` and `¬ IsAlignedHead E c`) and
  `acycSVMSol E D ≠ 0`, jointly instantiating `acycOptRisk_lt_ermRisk`,
  `tendsto_ermRisk_smul_of_isAcycSVMFeasible`, and
  `tendsto_regPathSol_div_atTop_of_isAcyclicDataset`.

## Source correspondence
- `arXiv:2403.08081v1`, Sec. 5 (`sec/local.tex`): `pseudoTPG_adj_iff`
  through `asympPseudoTPG_eq_tpg_of_isAcyclicDataset`.
- `arXiv:2403.08081v1`, Sec. 1, Sec. 3 & App. B.5: `witness_mixed_gd_global_convergence`.
- `arXiv:2403.08081v1`, Sec. 4 & App. C.1: `witness_mixed_general_reg_path`.
- `arXiv:2403.08081v1`, Sec. 4.1:
  `witness_acyclic_strictMaxHead_reg_path`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2403_08081
open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### 1. Finite-weight and asymptotic ray-selection pseudo-TPG characterizations -/
section PseudoTPG

/-- For any finite weight matrix `W`, `pseudoTPG E W D k` has a directed edge from `a` to `b` if and
only if `a ≠ b` and `a, b` co-occur in some sample ending with `k`. -/
theorem pseudoTPG_adj_iff {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n K) (k a b : Fin K) :
    (pseudoTPG E W D k).Adj a b ↔ a ≠ b ∧
      ∃ i : Fin n, (D i).lastToken = k ∧ ∃ t₁ t₂, (D i).tokens t₁ = a ∧ (D i).tokens t₂ = b := by
  simp [pseudoTPG_def, attnProb_pos]

/-- Because softmax attention probabilities are strictly positive at every finite weight matrix,
`pseudoTPG E W D` depends only on the dataset `D` and is invariant in `(E, W)`. -/
theorem pseudoTPG_eq_pseudoTPG {n K d₁ d₂ : ℕ} (E₁ : Matrix (Fin K) (Fin d₁) ℝ)
    (W₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (E₂ : Matrix (Fin K) (Fin d₂) ℝ)
    (W₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (D : Dataset n K) :
    pseudoTPG E₁ W₁ D = pseudoTPG E₂ W₂ D := by
  ext k a b; rw [pseudoTPG_adj_iff, pseudoTPG_adj_iff]

/-- Under label realizability, every edge of the ground-truth token-priority graph `tpg D k` is an
edge of `pseudoTPG E W D k` for every finite weight matrix `W`. -/
theorem tpg_le_pseudoTPG {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) {D : Dataset n K} (hD : IsRealizable D) (k a b : Fin K)
    (hadj : (tpg D k).Adj a b) : (pseudoTPG E W D k).Adj a b := by
  obtain ⟨hne, i, hlast, hlbl, t₂, ht₂⟩ := (tpg_adj D k a b).mp hadj
  obtain ⟨t₁, ht₁⟩ := hD i
  exact (pseudoTPG_adj_iff E W D k a b).mpr ⟨hne, i, hlast, t₁, t₂, ht₁.trans hlbl, ht₂⟩

/-- Asymptotic pseudo-TPG family induced along the ray `R • W` (`R → +∞`), selecting token positions
whose softmax attention probability does not vanish as `R → +∞`. -/
def asympPseudoTPG {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (D : Dataset n K) : Fin K → Digraph (Fin K) :=
  pseudoTPGFromSelector D
    (fun i t ↦ ¬ Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t) Filter.atTop (nhds 0))

/-- Unfolding identity for `asympPseudoTPG`. -/
theorem asympPseudoTPG_def {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n K) :
    asympPseudoTPG E W D = pseudoTPGFromSelector D
      (fun i t ↦ ¬ Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t) Filter.atTop (nhds 0)) := rfl

/-- Adjacency characterization for `asympPseudoTPG` directly in terms of its ray selector. -/
@[simp, grind =] theorem asympPseudoTPG_adj {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n K) (k a b : Fin K) :
    (asympPseudoTPG E W D k).Adj a b ↔ a ≠ b ∧ ∃ i : Fin n, (D i).lastToken = k ∧
      ∃ t₁ t₂, ¬ Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t₁) Filter.atTop (nhds 0) ∧
        (D i).tokens t₁ = a ∧ (D i).tokens t₂ = b := Iff.rfl

private lemma attnLogits_smul_eq {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (s : Sample K) (t : Fin s.len) :
    attnLogits E (R • W) s t = R * attnLogits E W s t := by
  simp [attnLogits_def, Matrix.smul_mulVec, dotProduct_smul]

private lemma not_tendsto_attnProb_smul_zero_iff {K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample K) (t : Fin s.len) :
    ¬ Tendsto (fun R : ℝ ↦ attnProb E (R • W) s t) Filter.atTop (nhds 0) ↔
      ∀ t' : Fin s.len, attnLogits E W s t' ≤ attnLogits E W s t := by
  refine ⟨fun hnot ↦ ?_, fun hall hlim ↦ ?_⟩
  · by_contra hlt; push Not at hlt; obtain ⟨t₀, ht₀⟩ := hlt
    set δ : ℝ := attnLogits E W s t₀ - attnLogits E W s t
    have hexp : Tendsto (fun R : ℝ ↦ Real.exp (R * (-δ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr (sub_pos.mpr ht₀)))
    refine hnot (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
      (fun R ↦ attnProb_nonneg E (R • W) s t) fun R ↦ ?_)
    rw [attnProb_apply]
    have hsingle : Real.exp (attnLogits E (R • W) s t₀) ≤
        ∑ t' : Fin s.len, Real.exp (attnLogits E (R • W) s t') :=
      Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ t₀)
    refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hsingle).trans_eq ?_
    rw [← Real.exp_sub, attnLogits_smul_eq, attnLogits_smul_eq]; congr 1; dsimp only [δ]; ring
  · have hlen_pos : (0 : ℝ) < (s.len : ℝ) := Nat.cast_pos.mpr s.len_pos
    have hlow : ∀ᶠ R : ℝ in Filter.atTop, (s.len : ℝ)⁻¹ ≤ attnProb E (R • W) s t := by
      refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ ?_
      rw [attnProb_apply]
      have hsum_le : ∑ t' : Fin s.len, Real.exp (attnLogits E (R • W) s t') ≤
          (s.len : ℝ) * Real.exp (attnLogits E (R • W) s t) := by
        calc ∑ t' : Fin s.len, Real.exp (attnLogits E (R • W) s t')
            ≤ ∑ _t' : Fin s.len, Real.exp (attnLogits E (R • W) s t) :=
              Finset.sum_le_sum fun t' _ ↦ Real.exp_le_exp.mpr <| by
                rw [attnLogits_smul_eq, attnLogits_smul_eq]
                exact mul_le_mul_of_nonneg_left (hall t') hR
          _ = (s.len : ℝ) * Real.exp (attnLogits E (R • W) s t) := by simp
      have hexp_pos : 0 < Real.exp (attnLogits E (R • W) s t) := Real.exp_pos _
      calc (s.len : ℝ)⁻¹
          = Real.exp (attnLogits E (R • W) s t) /
              ((s.len : ℝ) * Real.exp (attnLogits E (R • W) s t)) := by
            field_simp [hlen_pos.ne', hexp_pos.ne']
        _ ≤ Real.exp (attnLogits E (R • W) s t) /
              ∑ t' : Fin s.len, Real.exp (attnLogits E (R • W) s t') :=
            div_le_div_of_nonneg_left hexp_pos.le
              (Finset.sum_exp_pos s.univ_nonempty _) hsum_le
    linarith [ge_of_tendsto hlim hlow, inv_pos.mpr hlen_pos]

/-- Along the ray `R • W`, the softmax weight at token position `t` avoids converging to `0` as
`R → +∞` if and only if `t` maximizes `attnLogits E W (D i)` across all positions of `D i`. -/
theorem asympPseudoTPG_selector_iff_forall_attnLogits_le {n K d : ℕ}
    (E : Matrix (Fin K) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n K)
    (i : Fin n) (t : Fin (D i).len) :
    ¬ Tendsto (fun R : ℝ ↦ attnProb E (R • W) (D i) t) Filter.atTop (nhds 0) ↔
      ∀ t' : Fin (D i).len, attnLogits E W (D i) t' ≤ attnLogits E W (D i) t :=
  not_tendsto_attnProb_smul_zero_iff E W (D i) t

/-- Explicit adjacency characterization of `asympPseudoTPG E W D k` via argmax-logit positions. -/
theorem asympPseudoTPG_adj_iff {n K d : ℕ} (E : Matrix (Fin K) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n K) (k a b : Fin K) :
    (asympPseudoTPG E W D k).Adj a b ↔ a ≠ b ∧ ∃ i : Fin n, (D i).lastToken = k ∧
      ∃ t₁ t₂, (∀ t', attnLogits E W (D i) t' ≤ attnLogits E W (D i) t₁) ∧
        (D i).tokens t₁ = a ∧ (D i).tokens t₂ = b := by
  simp only [asympPseudoTPG_adj, asympPseudoTPG_selector_iff_forall_attnLogits_le]

/-- When `W` is Graph-SVM feasible on a realizable dataset `D`, every position in `sccPosSet D i`
maximizes `attnLogits E W (D i)`, every position in `strictPosSet D i` is strictly suboptimal, and
`asympPseudoTPG E W D` selects precisely `sccPosSet D i`. -/
theorem asympPseudoTPG_of_isGraphSVMFeasible {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ} {D : Dataset n K} (hW : IsGraphSVMFeasible E D W)
    (hD : IsRealizable D) :
    (∀ i : Fin n, ∀ t ∈ sccPosSet D i,
      ∀ t' : Fin (D i).len, attnLogits E W (D i) t' ≤ attnLogits E W (D i) t) ∧
    (∀ i : Fin n, ∀ t ∈ strictPosSet D i,
      ∃ t₀ ∈ sccPosSet D i, attnLogits E W (D i) t < attnLogits E W (D i) t₀) ∧
    asympPseudoTPG E W D = pseudoTPGFromSelector D (fun i t ↦ t ∈ sccPosSet D i) := by
  have hscc_eq (i : Fin n) {t : Fin (D i).len} (ht : t ∈ sccPosSet D i) :
      attnLogits E W (D i) t = dotProduct (E (D i).label) (W.mulVec (E (D i).lastToken)) :=
    (mem_orthogonal_cyclicSubspace_iff_toSCC_eq.mp hW.mem_orthogonal_cyclicSubspace)
      (D i).lastToken ((D i).tokens t) (D i).label (mem_sccPosSet.mp ht)
  have hstrict_le (i : Fin n) {t : Fin (D i).len} (ht : t ∈ strictPosSet D i) :
      attnLogits E W (D i) t ≤ dotProduct (E (D i).label) (W.mulVec (E (D i).lastToken)) - 1 := by
    have hm := hW.2 _ _ _ (mem_strictPosSet_iff_strictPriority.mp ht)
    rw [sub_dotProduct] at hm; rw [attnLogits_def]; linarith
  have hmax : ∀ i : Fin n, ∀ t ∈ sccPosSet D i,
      ∀ t' : Fin (D i).len, attnLogits E W (D i) t' ≤ attnLogits E W (D i) t := fun i t ht t' ↦ by
    rw [hscc_eq i ht]
    have hmem : t' ∈ sccPosSet D i ∪ strictPosSet D i := by
      rw [sccPosSet_union_strictPosSet]; exact Finset.mem_univ t'
    rcases Finset.mem_union.mp hmem with ht' | ht'
    exacts [(hscc_eq i ht').le, by linarith [hstrict_le i ht']]
  have hsub : ∀ i : Fin n, ∀ t ∈ strictPosSet D i,
      ∃ t₀ ∈ sccPosSet D i, attnLogits E W (D i) t < attnLogits E W (D i) t₀ := fun i t ht ↦ by
    obtain ⟨t₀, ht₀⟩ := hD.sccPosSet_nonempty i
    exact ⟨t₀, ht₀, by linarith [hstrict_le i ht, hscc_eq i ht₀]⟩
  refine ⟨hmax, hsub, ?_⟩
  ext k a b; simp only [asympPseudoTPG_adj_iff, pseudoTPGFromSelector_adj]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
    exists_congr fun t₁ ↦ exists_congr fun t₂ ↦ and_congr_left fun _ ↦ ⟨fun hall ↦ ?_, hmax i t₁⟩
  have hmem : t₁ ∈ sccPosSet D i ∪ strictPosSet D i := by
    rw [sccPosSet_union_strictPosSet]; exact Finset.mem_univ t₁
  rcases Finset.mem_union.mp hmem with ht₁ | ht₁
  · exact ht₁
  · obtain ⟨t₀, _, hlt⟩ := hsub i t₁ ht₁; linarith [hall t₀]

/-- On an acyclic realizable dataset, along any Acyc-SVM feasible ray `R • W`, `asympPseudoTPG`
coincides identically with the ground-truth token-priority graph family `tpg D`. -/
theorem asympPseudoTPG_eq_tpg_of_isAcyclicDataset {n K d : ℕ} {E : Matrix (Fin K) (Fin d) ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ} {D : Dataset n K} (hacyc : IsAcyclicDataset D)
    (hD : IsRealizable D) (hW : IsAcycSVMFeasible E D W) :
    asympPseudoTPG E W D = tpg D := by
  have hfeas : IsGraphSVMFeasible E D W :=
    (isAcycSVMFeasible_iff_isGraphSVMFeasible E hacyc W).mp hW
  rw [(asympPseudoTPG_of_isGraphSVMFeasible hfeas hD).2.2,
    ← pseudoTPGFromSelector_tokens_eq_label hD]
  have hsel : (fun i (t : Fin (D i).len) ↦ t ∈ sccPosSet D i) =
      (fun i t ↦ (D i).tokens t = (D i).label) := by
    ext i t; rw [mem_sccPosSet_iff]
    exact ⟨fun h ↦ h.resolve_right (isAcyclicDataset_iff_forall_not_sameSCC.mp hacyc _ _ _),
      Or.inl⟩
  rw [hsel]

end PseudoTPG

/-! ### 2. Concrete multi-sample, multi-token joint witnesses for all main theorems -/
section Witnesses

private lemma dotProduct_one_right {d : ℕ} (v : Fin d → ℝ) (k : Fin d) :
    dotProduct v ((1 : Matrix (Fin d) (Fin d) ℝ) k) = v k := by
  simp [dotProduct, Matrix.one_apply]
private lemma dotProduct_mulVec_one {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    dotProduct ((1 : Matrix (Fin d) (Fin d) ℝ) i)
      (W.mulVec ((1 : Matrix (Fin d) (Fin d) ℝ) k)) = W i k := by
  have hmv : W.mulVec ((1 : Matrix (Fin d) (Fin d) ℝ) k) = fun a ↦ W a k := by
    ext a; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hmv, dotProduct_comm, dotProduct_one_right]
private lemma isAlignedHead_one (d : ℕ) :
    IsAlignedHead (1 : Matrix (Fin d) (Fin d) ℝ)
      (fun y ↦ (1 : Matrix (Fin d) (Fin d) ℝ) y) := by
  intro y k; rw [dotProduct_one_right]; dsimp only; rw [Matrix.one_apply]
  exact if_congr eq_comm rfl rfl
private lemma norm_sq_tokenPairMat_one {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k‖ ^ 2 = 2 := by
  set M := tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k
  rw [← real_inner_self_eq_norm_sq, inner_tokenPairMat_left, sub_dotProduct,
    dotProduct_mulVec_one, dotProduct_mulVec_one]
  simp [M, tokenPairMat_def, Matrix.vecMulVec_apply, hij, hij.symm]; norm_num
private lemma tokenPairMat_one_ne_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k ≠ 0 := by
  intro h0; have hsq := norm_sq_tokenPairMat_one hij k; simp [h0] at hsq
private lemma norm_tokenPairMat_one_le_two {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k‖ ≤ 2 := by
  nlinarith [norm_sq_tokenPairMat_one hij k,
    norm_nonneg (tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k)]

private lemma eq_of_reflTransGen_of_forall_not_adj {V : Type*} {G : Digraph V} {u v : V}
    (hno : ∀ w, ¬ G.Adj u w) (hpath : ReflTransGen G.Adj u v) : u = v := by
  induction hpath with
  | refl => rfl
  | @tail b c _ hbc ih => rw [← ih] at hbc; exact (hno c hbc).elim
private lemma exists_sample_of_sameSCC {n K : ℕ} {D : Dataset n K} {k u v : Fin K}
    (hscc : SameSCC D k u v) :
    (∃ i : Fin n, (D i).lastToken = k ∧ (D i).label = u) ∧
      (∃ i : Fin n, (D i).lastToken = k ∧ (D i).label = v) := by
  have hleft {a b : Fin K} (h : SameSCC D k a b) :
      ∃ i : Fin n, (D i).lastToken = k ∧ (D i).label = a := by
    by_contra hno; push Not at hno
    have hadj : ∀ w, ¬ (tpg D k).Adj a w := fun w hw ↦
      let ⟨_, i, hl, hy, _⟩ := (tpg_adj D k a w).mp hw; hno i hl hy
    exact h.1 (eq_of_reflTransGen_of_forall_not_adj hadj (Digraph.toSCC_eq_iff.mp h.2).1)
  exact ⟨hleft hscc, hleft hscc.symm⟩
private lemma strictPriority_of_adj_of_forall_sample {n K : ℕ} {D : Dataset n K} {k u j : Fin K}
    (hadj : (tpg D k).Adj u j) (h : ∀ i : Fin n, ¬ ((D i).lastToken = k ∧ (D i).label = j)) :
    StrictPriority D k u j :=
  ⟨hadj, fun hpath ↦ hadj.1.symm <| eq_of_reflTransGen_of_forall_not_adj
    (fun w hw ↦ let ⟨_, i, hl, hy, _⟩ := (tpg_adj D k j w).mp hw; h i ⟨hl, hy⟩) hpath⟩

private noncomputable def expNegLoss (u : ℝ) : ℝ := Real.exp (-u)
private lemma contDiff_expNegLoss : ContDiff ℝ 1 expNegLoss := Real.contDiff_exp.comp contDiff_neg
private lemma deriv_expNegLoss_lt_zero (u : ℝ) : deriv expNegLoss u < 0 := by
  have hd : HasDerivAt expNegLoss (Real.exp (-u) * (-1)) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  rw [hd.deriv]; linarith [Real.exp_pos (-u)]
private lemma expNegLoss_ne_logLoss : expNegLoss ≠ logLoss := by
  intro h; have h1 := congrFun h 1
  simp only [expNegLoss, logLoss_one] at h1; exact (Real.exp_pos (-1)).ne' h1
private lemma expNegLoss_pair_sub_eq_sq (p : ℝ) :
    expNegLoss p + expNegLoss (1 - p) - 2 * expNegLoss (1 / 2) =
      (Real.exp (-p / 2) - Real.exp (-(1 - p) / 2)) ^ 2 := by
  have hp1 : Real.exp (-p / 2) ^ 2 = Real.exp (-p) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hp2 : Real.exp (-(1 - p) / 2) ^ 2 = Real.exp (-(1 - p)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hp3 : Real.exp (-p / 2) * Real.exp (-(1 - p) / 2) = Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [sub_sq, hp1, hp2, mul_assoc, hp3]; dsimp only [expNegLoss]; ring

private noncomputable def logisticProb (α : ℝ) : ℝ := Real.exp α / (Real.exp α + Real.exp (-α))
private lemma one_sub_logisticProb (α : ℝ) :
    1 - logisticProb α = Real.exp (-α) / (Real.exp α + Real.exp (-α)) := by
  dsimp only [logisticProb]
  have hpos : 0 < Real.exp α + Real.exp (-α) := by positivity
  field_simp [hpos.ne']; ring
private lemma logisticProb_neg (α : ℝ) : logisticProb (-α) = 1 - logisticProb α := by
  rw [one_sub_logisticProb]; dsimp only [logisticProb]; rw [neg_neg, add_comm]
private lemma logisticProb_zero : logisticProb 0 = 1 / 2 := by dsimp only [logisticProb]; norm_num
private lemma eq_zero_of_expNegLoss_logisticProb_le {α : ℝ}
    (hle : expNegLoss (logisticProb α) + expNegLoss (1 - logisticProb α) ≤
      2 * expNegLoss (1 / 2)) : α = 0 := by
  have hsq : (Real.exp (-logisticProb α / 2) - Real.exp (-(1 - logisticProb α) / 2)) ^ 2 ≤ 0 := by
    linarith [expNegLoss_pair_sub_eq_sq (logisticProb α)]
  have heq_exp : Real.exp (-logisticProb α / 2) = Real.exp (-(1 - logisticProb α) / 2) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hp : logisticProb α = 1 / 2 := by linarith [Real.exp_injective heq_exp]
  dsimp only [logisticProb] at hp
  have hden : 0 < Real.exp α + Real.exp (-α) := by positivity
  have hexp_eq : Real.exp α = Real.exp (-α) := by linarith [(div_eq_iff hden.ne').mp hp]
  linarith [Real.exp_injective hexp_eq]
private lemma gap_le_expNegLoss_logisticProb_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    (Real.exp (-1) / 6) ^ 2 ≤
      expNegLoss (logisticProb α) + expNegLoss (1 - logisticProb α) - 2 * expNegLoss (1 / 2) := by
  have hexp_ge : 2 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hexp_le : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp_ge : 2 / 3 ≤ logisticProb α := by
    dsimp only [logisticProb]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hp_le : logisticProb α ≤ 1 := by
    dsimp only [logisticProb]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-α)])
  set a : ℝ := -logisticProb α / 2; set b : ℝ := -(1 - logisticProb α) / 2
  have ha_ge : Real.exp (-1) ≤ Real.exp a := Real.exp_le_exp.mpr (by dsimp only [a]; linarith)
  have hba_ge : 1 / 6 ≤ b - a := by dsimp only [a, b]; linarith
  have hexp_ba : (b - a) + 1 ≤ Real.exp (b - a) := Real.add_one_le_exp (b - a)
  have hdiff : Real.exp (-1) / 6 ≤ Real.exp b - Real.exp a := by
    have hab : a + (b - a) = b := by ring
    have h1 : Real.exp b - Real.exp a = Real.exp a * (Real.exp (b - a) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, hab]
    rw [h1, div_eq_mul_inv]
    exact mul_le_mul ha_ge (by linarith) (by positivity) (Real.exp_pos a).le
  rw [expNegLoss_pair_sub_eq_sq, show (Real.exp a - Real.exp b) ^ 2 =
    (Real.exp b - Real.exp a) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) hdiff 2
private lemma gap_le_expNegLoss_logisticProb_of_one_le_abs {α : ℝ} (hα : 1 ≤ |α|) :
    (Real.exp (-1) / 6) ^ 2 ≤
      expNegLoss (logisticProb α) + expNegLoss (1 - logisticProb α) - 2 * expNegLoss (1 / 2) := by
  rcases le_or_gt 0 α with h0 | hneg
  · rw [abs_of_nonneg h0] at hα; exact gap_le_expNegLoss_logisticProb_of_one_le hα
  · rw [abs_of_neg hneg] at hα
    have h := gap_le_expNegLoss_logisticProb_of_one_le hα
    rwa [logisticProb_neg, sub_sub_cancel, add_comm (expNegLoss _)] at h

private def mixedSample0 : Sample 4 where
  len := 2; len_pos := Nat.succ_pos 1; label := 0
  tokens | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
private def mixedSample1 : Sample 4 where
  len := 3; len_pos := Nat.succ_pos 2; label := 1
  tokens | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
private def mixedSample2 : Sample 4 where
  len := 3; len_pos := Nat.succ_pos 2; label := 2
  tokens | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
private def mixedDataset : Dataset 3 4
  | ⟨0, _⟩ => mixedSample0 | ⟨1, _⟩ => mixedSample1 | ⟨2, _⟩ => mixedSample2
private lemma isRealizable_mixedDataset : IsRealizable mixedDataset := by
  intro i; fin_cases i
  exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩]
private lemma strictPriority_mixedDataset_001 : StrictPriority mixedDataset 0 0 1 := by
  refine strictPriority_of_adj_of_forall_sample
    ⟨by decide, ⟨0, by decide⟩, rfl, rfl, ⟨0, by decide⟩, rfl⟩ fun i ↦ ?_
  fin_cases i <;> decide
private lemma graphSVMSol_mixedDataset_ne_zero :
    graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) mixedDataset ≠ 0 := fun h0 ↦
  ((graphSVMSol_eq_zero_iff ((isAlignedHead_one 4).exists_isGraphSVMFeasible mixedDataset)).mp
    h0) 0 0 1 strictPriority_mixedDataset_001
private lemma sameSCC_mixedDataset_312 : SameSCC mixedDataset 3 1 2 := by
  have hadj12 : (tpg mixedDataset 3).Adj 1 2 :=
    ⟨by decide, ⟨1, by decide⟩, rfl, rfl, ⟨1, by decide⟩, rfl⟩
  have hadj21 : (tpg mixedDataset 3).Adj 2 1 :=
    ⟨by decide, ⟨2, by decide⟩, rfl, rfl, ⟨0, by decide⟩, rfl⟩
  exact ⟨by decide, Digraph.toSCC_eq_iff.mpr ⟨.single hadj12, .single hadj21⟩⟩
private lemma sameSCC_mixedDataset_iff (k u v : Fin 4) :
    SameSCC mixedDataset k u v ↔ k = 3 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) := by
  have hp {a : Fin 4} : (∃ i : Fin 3, (mixedDataset i).lastToken = k ∧ (mixedDataset i).label = a) →
      (k = 0 ∧ a = 0) ∨ (k = 3 ∧ a = 1) ∨ (k = 3 ∧ a = 2) := by
    rintro ⟨i, hl, hy⟩
    fin_cases i <;> simp only [Sample.lastToken_def, Sample.lastIdx_def, mixedDataset,
      mixedSample0, mixedSample1, mixedSample2] at hl hy
    exacts [.inl ⟨hl.symm, hy.symm⟩, .inr (.inl ⟨hl.symm, hy.symm⟩),
      .inr (.inr ⟨hl.symm, hy.symm⟩)]
  refine ⟨fun hscc ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := exists_sample_of_sameSCC hscc
    have hne := hscc.1
    rcases hp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hp h2 with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> simp_all
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [sameSCC_mixedDataset_312, sameSCC_mixedDataset_312.symm]

private abbrev mixedGenMat : Matrix (Fin 4) (Fin 4) ℝ :=
  tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 3
private lemma cyclicSubspace_mixedDataset_eq :
    cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) mixedDataset = ℝ ∙ mixedGenMat := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (tokenPairMat_mem_cyclicSubspace _ sameSCC_mixedDataset_312)))
  rw [cyclicSubspace_def, Submodule.span_le]; rintro _ ⟨k, u, v, hscc, rfl⟩
  rcases (sameSCC_mixedDataset_iff k u v).mp hscc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Submodule.mem_span_singleton_self mixedGenMat
  · rw [tokenPairMat_swap (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 3]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self mixedGenMat)
private lemma cyclicSubspace_mixedDataset_ne_bot :
    cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) mixedDataset ≠ ⊥ := by
  intro hbot
  have hmem : mixedGenMat ∈ (⊥ : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ)) :=
    hbot ▸ tokenPairMat_mem_cyclicSubspace _ sameSCC_mixedDataset_312
  rw [Submodule.mem_bot] at hmem; exact tokenPairMat_one_ne_zero (by decide) 3 hmem
private lemma cyclicSampleSet_mixedDataset : cyclicSampleSet mixedDataset = {1, 2} := by
  ext i; rw [mem_cyclicSampleSet]; fin_cases i
  · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), or_self, iff_false]
    rintro ⟨t, ht⟩
    exact absurd ((sameSCC_mixedDataset_iff _ _ _).mp (mem_sccPosSet_sdiff_labelPosSet.mp ht)).1
      (by decide)
  · simp only [Fin.mk_one, Finset.mem_insert, true_or, iff_true]
    exact ⟨⟨1, by decide⟩, mem_sccPosSet_sdiff_labelPosSet.mpr sameSCC_mixedDataset_312.symm⟩
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
    exact ⟨⟨0, by decide⟩, mem_sccPosSet_sdiff_labelPosSet.mpr sameSCC_mixedDataset_312⟩

private lemma sum_fin_eq_three {L : ℕ} (s : Finset (Fin L)) [DecidablePred (· ∈ s)]
    (hL : L = 3) (f : Fin L → ℝ) :
    ∑ t ∈ s, f t =
      (if (⟨0, by omega⟩ : Fin L) ∈ s then f ⟨0, by omega⟩ else 0) +
      (if (⟨1, by omega⟩ : Fin L) ∈ s then f ⟨1, by omega⟩ else 0) +
      (if (⟨2, by omega⟩ : Fin L) ∈ s then f ⟨2, by omega⟩ else 0) := by
  subst hL
  conv_lhs => rw [← Finset.univ_inter s, ← Finset.sum_ite_mem Finset.univ s f, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [h0, h1, h2]
private lemma cyclicErmRisk_mixedDataset_smul (α : ℝ) :
    cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y)
      expNegLoss mixedDataset (α • mixedGenMat) =
      (3 : ℝ)⁻¹ * (expNegLoss (logisticProb α) + expNegLoss (1 - logisticProb α)) := by
  classical
  have hc := isAlignedHead_one 4
  have hlog {s : Sample 4} (hlast : s.lastToken = 3) (t : Fin s.len) :
      attnLogits (1 : Matrix (Fin 4) (Fin 4) ℝ) (α • mixedGenMat) s t =
        α * ((if (1 : Fin 4) = s.tokens t then 1 else 0) -
          (if (2 : Fin 4) = s.tokens t then 1 else 0)) := by
    rw [attnLogits_smul_eq, attnLogits_def, dotProduct_mulVec_one, hlast]
    simp [mixedGenMat, tokenPairMat_def, Matrix.vecMulVec_apply, Matrix.one_apply]
  have hsc1 : cyclicSampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y) mixedDataset (α • mixedGenMat) 1 =
      logisticProb α := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp,
      sum_fin_eq_three (labelPosSet (mixedDataset 1)) rfl,
      sum_fin_eq_three (sccPosSet mixedDataset 1) rfl]
    simp only [mem_labelPosSet, mem_sccPosSet_iff, sameSCC_mixedDataset_iff, Sample.lastToken_def,
      Sample.lastIdx_def, hlog (s := mixedDataset 1) rfl]
    simp [logisticProb, mixedDataset, mixedSample1]
  have hsc2 : cyclicSampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ)
      (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y) mixedDataset (α • mixedGenMat) 2 =
      1 - logisticProb α := by
    rw [hc.cyclicSampleScore_eq_div_sum_exp,
      sum_fin_eq_three (labelPosSet (mixedDataset 2)) rfl,
      sum_fin_eq_three (sccPosSet mixedDataset 2) rfl]
    simp only [mem_labelPosSet, mem_sccPosSet_iff, sameSCC_mixedDataset_iff, Sample.lastToken_def,
      Sample.lastIdx_def, hlog (s := mixedDataset 2) rfl, one_sub_logisticProb]
    simp [mixedDataset, mixedSample2]
  rw [cyclicErmRisk_def, cyclicSampleSet_mixedDataset,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hsc1, hsc2]
  norm_num
private lemma cyclicErmRisk_mixedDataset_zero :
    cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y)
      expNegLoss mixedDataset 0 = (3 : ℝ)⁻¹ * (2 * expNegLoss (1 / 2)) := by
  have h := cyclicErmRisk_mixedDataset_smul 0
  rw [zero_smul, logisticProb_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul] at h
  exact h
private lemma cyclicSolSet_and_coercivity_mixedDataset :
    cyclicSolSet (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y)
        expNegLoss mixedDataset = {0} ∧
      ∃ M ≥ 0, ∃ δ > 0,
        ∀ W ∈ cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) mixedDataset, M < ‖W‖ →
          sInf (cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ)
            (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y) expNegLoss mixedDataset ''
              (cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) mixedDataset : Set _)) + δ ≤
            cyclicErmRisk (1 : Matrix (Fin 4) (Fin 4) ℝ)
              (fun y ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) y) expNegLoss mixedDataset W := by
  set E4 : Matrix (Fin 4) (Fin 4) ℝ := 1; set c4 : Fin 4 → Fin 4 → ℝ := fun y ↦ E4 y
  set S : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) := cyclicSubspace E4 mixedDataset
  have hmem_iff (W : Matrix (Fin 4) (Fin 4) ℝ) : W ∈ S ↔ ∃ α : ℝ, W = α • mixedGenMat := by
    rw [show S = ℝ ∙ mixedGenMat from cyclicSubspace_mixedDataset_eq, Submodule.mem_span_singleton]
    exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩
  have h0_le (W : Matrix (Fin 4) (Fin 4) ℝ) (hW : W ∈ S) :
      cyclicErmRisk E4 c4 expNegLoss mixedDataset 0 ≤
        cyclicErmRisk E4 c4 expNegLoss mixedDataset W := by
    obtain ⟨α, rfl⟩ := (hmem_iff W).mp hW
    rw [cyclicErmRisk_mixedDataset_zero, cyclicErmRisk_mixedDataset_smul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq := sq_nonneg (Real.exp (-logisticProb α / 2) - Real.exp (-(1 - logisticProb α) / 2))
    exact sub_nonneg.mp ((expNegLoss_pair_sub_eq_sq (logisticProb α)).symm ▸ hsq)
  have h0_sol : (0 : Matrix (Fin 4) (Fin 4) ℝ) ∈ cyclicSolSet E4 c4 expNegLoss mixedDataset :=
    ⟨S.zero_mem, h0_le⟩
  have hsol_eq : cyclicSolSet E4 c4 expNegLoss mixedDataset = {0} := by
    refine Set.ext fun W ↦ ⟨fun hW ↦ ?_, fun hW ↦ hW ▸ h0_sol⟩
    obtain ⟨α, rfl⟩ := (hmem_iff W).mp hW.1; have hle := hW.2 0 S.zero_mem
    rw [cyclicErmRisk_mixedDataset_smul, cyclicErmRisk_mixedDataset_zero] at hle
    simp [eq_zero_of_expNegLoss_logisticProb_le (le_of_mul_le_mul_left hle (by positivity))]
  have hbdd : BddBelow (cyclicErmRisk E4 c4 expNegLoss mixedDataset '' (S : Set _)) :=
    ⟨cyclicErmRisk E4 c4 expNegLoss mixedDataset 0, by rintro _ ⟨W, hW, rfl⟩; exact h0_le W hW⟩
  have hsInf : sInf (cyclicErmRisk E4 c4 expNegLoss mixedDataset '' (S : Set _)) =
      cyclicErmRisk E4 c4 expNegLoss mixedDataset 0 :=
    le_antisymm (csInf_le hbdd ⟨0, S.zero_mem, rfl⟩)
      (le_csInf ⟨_, 0, S.zero_mem, rfl⟩ (by rintro _ ⟨W, hW, rfl⟩; exact h0_le W hW))
  refine ⟨hsol_eq, 2, by norm_num, (3 : ℝ)⁻¹ * (Real.exp (-1) / 6) ^ 2, by positivity,
    fun W hW hnorm ↦ ?_⟩
  obtain ⟨α, rfl⟩ := (hmem_iff W).mp hW
  have hM_le : ‖mixedGenMat‖ ≤ 2 := norm_tokenPairMat_one_le_two (by decide) 3
  have habs : 1 ≤ |α| := by rw [norm_smul, Real.norm_eq_abs] at hnorm; nlinarith [abs_nonneg α]
  rw [hsInf, cyclicErmRisk_mixedDataset_zero, cyclicErmRisk_mixedDataset_smul, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le'.mp (gap_le_expNegLoss_logisticProb_of_one_le_abs habs)) (by positivity)

/-- Joint non-vacuity witness on a mixed 3-sample, 4-token dataset (`cyclicSubspace E D ≠ ⊥` and
`graphSVMSol E D ≠ 0`), proving all hypotheses simultaneously with explicit valid step size
`η = (2 * lipConst E D)⁻¹` and instantiating global gradient descent convergence, the asymptotic
hard-retrieval plus soft-composition iterate decomposition, and large-radius loss dominance. -/
theorem witness_mixed_gd_global_convergence :
    ∃ (E : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) (D : Dataset 3 4) (η : ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ cyclicSubspace E D ≠ ⊥ ∧ graphSVMSol E D ≠ 0 ∧
      0 < lipConst E D ∧ η = (2 * lipConst E D)⁻¹ ∧ 0 < η ∧ η ≤ 1 / lipConst E D ∧
      (∀ W₀ : Matrix (Fin 4) (Fin 4) ℝ,
        Tendsto (fun τ : ℕ ↦
            ((cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ) :
              Matrix (Fin 4) (Fin 4) ℝ)) atTop (nhds (cyclicLogSol E c D)) ∧
          Tendsto (fun τ : ℕ ↦ ‖gdIter E c logLoss D W₀ η τ‖) atTop atTop ∧
          Tendsto (fun τ : ℕ ↦
              (‖gdIter E c logLoss D W₀ η τ‖)⁻¹ • gdIter E c logLoss D W₀ η τ) atTop
            (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) ∧
          (let C : ℕ → ℝ := fun τ ↦
              ‖(cyclicSubspace E D)ᗮ.starProjection (gdIter E c logLoss D W₀ η τ)‖ /
                ‖graphSVMSol E D‖;
            Tendsto C atTop atTop ∧
              Tendsto (fun τ : ℕ ↦
                (C τ)⁻¹ • (gdIter E c logLoss D W₀ η τ -
                  (C τ • graphSVMSol E D + cyclicLogSol E c D))) atTop (nhds 0))) ∧
      (∀ {π : ℝ}, 0 < π → ∀ B : ℝ, ∃ R_π > 0, ∀ W : Matrix (Fin 4) (Fin 4) ℝ,
        ‖(cyclicSubspace E D).starProjection W‖ ≤ B →
        R_π < ‖(cyclicSubspace E D)ᗮ.starProjection W‖ →
        logErmRisk E c D
          (((1 + π) * (‖(cyclicSubspace E D)ᗮ.starProjection W‖ / ‖graphSVMSol E D‖)) •
            graphSVMSol E D + (cyclicSubspace E D).starProjection W) ≤
          logErmRisk E c D W) := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1; let c : Fin 4 → Fin 4 → ℝ := fun y ↦ E y
  let D : Dataset 3 4 := mixedDataset
  have hc : IsAlignedHead E c := isAlignedHead_one 4
  have hD : IsRealizable D := isRealizable_mixedDataset
  have hn : 0 < 3 := Nat.succ_pos 2
  have hcyc : cyclicSubspace E D ≠ ⊥ := cyclicSubspace_mixedDataset_ne_bot
  have hWmm : graphSVMSol E D ≠ 0 := graphSVMSol_mixedDataset_ne_zero
  have hL : 0 < lipConst E D := lipConst_pos hc hn
  let η : ℝ := (2 * lipConst E D)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_le : η ≤ 1 / lipConst E D := by
    dsimp only [η]; rw [one_div]; exact inv_anti₀ hL (by linarith)
  refine ⟨E, c, D, η, hc, hD, hcyc, hWmm, hL, rfl, hη_pos, hη_le, fun W₀ ↦ ?_,
    fun hπ B ↦ exists_radius_logErmRisk_smul_graphSVMSol_le hc hD hn hWmm hπ B⟩
  obtain ⟨hsoft, hnorm_dir, _⟩ := gd_global_convergence hc hD hn hη_pos hη_le W₀
  obtain ⟨hnorm, hdir⟩ := hnorm_dir hWmm
  exact ⟨hsoft, hnorm, hdir, gdIter_hard_soft_decomposition hc hD hn hWmm hη_pos hη_le W₀⟩

/-- Joint non-vacuity witness on the mixed 3-sample, 4-token dataset (`cyclicSubspace E D ≠ ⊥` and
`graphSVMSol E D ≠ 0`) with smooth non-logarithmic loss `ℓ u = exp (-u)`, verifying
`cyclicSolSet E c ℓ D = {0}` and the asymptotic coercivity gap and instantiating directional and
cyclic-projection convergence of the regularization path and orthogonal regularization path. -/
theorem witness_mixed_general_reg_path :
    ∃ (E : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) (ℓ : ℝ → ℝ) (D : Dataset 3 4),
      IsAlignedHead E c ∧ IsRealizable D ∧ cyclicSubspace E D ≠ ⊥ ∧ graphSVMSol E D ≠ 0 ∧
      ℓ ≠ logLoss ∧ ContDiff ℝ 1 ℓ ∧ (∀ u, deriv ℓ u < 0) ∧
      cyclicSolSet E c ℓ D = {0} ∧
      (∃ M ≥ 0, ∃ δ > 0, ∀ W ∈ cyclicSubspace E D, M < ‖W‖ →
        sInf (cyclicErmRisk E c ℓ D '' (cyclicSubspace E D : Set _)) + δ ≤
          cyclicErmRisk E c ℓ D W) ∧
      Tendsto (fun R : ℝ ↦ R⁻¹ • regPathSol E c ℓ D R) Filter.atTop
        (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D)) ∧
      Tendsto (fun R : ℝ ↦
        ((cyclicSubspace E D).starProjection (regPathSol E c ℓ D R) : Matrix (Fin 4) (Fin 4) ℝ))
        Filter.atTop (nhds (0 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      (∀ Wpar : Matrix (Fin 4) (Fin 4) ℝ,
        Tendsto (fun R : ℝ ↦ R⁻¹ • orthRegPathSol E c ℓ D Wpar R) Filter.atTop
          (nhds ((‖graphSVMSol E D‖)⁻¹ • graphSVMSol E D))) := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1; let c : Fin 4 → Fin 4 → ℝ := fun y ↦ E y
  let D : Dataset 3 4 := mixedDataset
  have hc : IsAlignedHead E c := isAlignedHead_one 4
  have hD : IsRealizable D := isRealizable_mixedDataset
  have hcyc : cyclicSubspace E D ≠ ⊥ := cyclicSubspace_mixedDataset_ne_bot
  have hWmm : graphSVMSol E D ≠ 0 := graphSVMSol_mixedDataset_ne_zero
  obtain ⟨hsol, hcoer⟩ := cyclicSolSet_and_coercivity_mixedDataset
  exact ⟨E, c, expNegLoss, D, hc, hD, hcyc, hWmm, expNegLoss_ne_logLoss, contDiff_expNegLoss,
    deriv_expNegLoss_lt_zero, hsol, hcoer,
    tendsto_regPathSol_div_atTop hc hD contDiff_expNegLoss deriv_expNegLoss_lt_zero hWmm hcoer,
    tendsto_starProjection_regPathSol_of_eq_singleton hc hD contDiff_expNegLoss
      deriv_expNegLoss_lt_zero hWmm hcoer hsol,
    fun Wpar ↦ tendsto_orthRegPathSol_div_atTop hc hD contDiff_expNegLoss deriv_expNegLoss_lt_zero
      hWmm Wpar⟩

private def acycSample0 : Sample 3 where
  len := 2; len_pos := Nat.succ_pos 1; label := 0
  tokens | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
private def acycSample1 : Sample 3 where
  len := 2; len_pos := Nat.succ_pos 1; label := 1
  tokens | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
private def acycDataset : Dataset 2 3
  | ⟨0, _⟩ => acycSample0 | ⟨1, _⟩ => acycSample1
private noncomputable def relaxedHead (y a : Fin 3) : ℝ := if a = y then 2 else 1 / 2
private lemma isAcyclicDataset_acycDataset : IsAcyclicDataset acycDataset := by
  rw [isAcyclicDataset_iff_forall_not_sameSCC]; intro k u v hscc
  obtain ⟨⟨i₁, hl₁, hy₁⟩, ⟨i₂, hl₂, hy₂⟩⟩ := exists_sample_of_sameSCC hscc
  have hne := hscc.1
  fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Sample.lastToken_def, Sample.lastIdx_def,
    acycDataset, acycSample0, acycSample1]
private lemma isRealizable_acycDataset : IsRealizable acycDataset := by
  intro i; fin_cases i; exacts [⟨⟨1, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, rfl⟩]
private lemma isStrictMaxHead_relaxedHead :
    IsStrictMaxHead (1 : Matrix (Fin 3) (Fin 3) ℝ) relaxedHead := by
  intro y k hky; rw [dotProduct_one_right, dotProduct_one_right]; simp [relaxedHead, hky]; norm_num
private lemma not_isAlignedHead_relaxedHead :
    ¬ IsAlignedHead (1 : Matrix (Fin 3) (Fin 3) ℝ) relaxedHead := by
  intro h; have h01 := h 0 1; rw [dotProduct_one_right] at h01; simp [relaxedHead] at h01
private lemma tpg_adj_acycDataset_001 : (tpg acycDataset 0).Adj 0 1 :=
  ⟨by decide, ⟨0, by decide⟩, rfl, rfl, ⟨0, by decide⟩, rfl⟩

/-- Joint non-vacuity witness on a 2-sample, 3-token acyclic dataset with a genuinely relaxed
strict-argmax prediction head (`IsStrictMaxHead E c` and `¬ IsAlignedHead E c`) and
`acycSVMSol E D ≠ 0`, instantiating strict risk suboptimality at all finite matrices, asymptotic
risk attainment along feasible rays, and directional convergence of the regularization path to
`acycSVMSol E D`. -/
theorem witness_acyclic_strictMaxHead_reg_path :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → ℝ) (ℓ : ℝ → ℝ) (D : Dataset 2 3),
      IsAcyclicDataset D ∧ IsRealizable D ∧ IsStrictMaxHead E c ∧ ¬ IsAlignedHead E c ∧
      (∃ k i j : Fin 3, (tpg D k).Adj i j) ∧
      (∃ W : Matrix (Fin 3) (Fin 3) ℝ, IsAcycSVMFeasible E D W) ∧
      acycSVMSol E D ≠ 0 ∧ ContDiff ℝ 1 ℓ ∧ (∀ u, deriv ℓ u < 0) ∧
      (∀ W : Matrix (Fin 3) (Fin 3) ℝ, acycOptRisk E c ℓ D < ermRisk E c ℓ D W) ∧
      Tendsto (fun R : ℝ ↦ ermRisk E c ℓ D (R • acycSVMSol E D)) Filter.atTop
        (nhds (acycOptRisk E c ℓ D)) ∧
      Tendsto (fun R : ℝ ↦ R⁻¹ • regPathSol E c ℓ D R) Filter.atTop
        (nhds ((‖acycSVMSol E D‖)⁻¹ • acycSVMSol E D)) := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := 1; let D : Dataset 2 3 := acycDataset
  have hacyc : IsAcyclicDataset D := isAcyclicDataset_acycDataset
  have hD : IsRealizable D := isRealizable_acycDataset
  have hc : IsStrictMaxHead E relaxedHead := isStrictMaxHead_relaxedHead
  have hnot_al : ¬ IsAlignedHead E relaxedHead := not_isAlignedHead_relaxedHead
  have hedges : ∃ k i j : Fin 3, (tpg D k).Adj i j := ⟨0, 0, 1, tpg_adj_acycDataset_001⟩
  obtain ⟨W₀, hW₀_g⟩ :=
    isGraphSVMFeasible_of_linearIndependent (isAlignedHead_one 3).linearIndependent D
  have hfeas : ∃ W : Matrix (Fin 3) (Fin 3) ℝ, IsAcycSVMFeasible E D W :=
    ⟨W₀, (isAcycSVMFeasible_iff_isGraphSVMFeasible E hacyc W₀).mpr hW₀_g⟩
  have hsol_feas : IsAcycSVMFeasible E D (acycSVMSol E D) := (isAcycSVMSol_acycSVMSol hfeas).1
  have hWmm : acycSVMSol E D ≠ 0 := by
    intro h0
    have hsp : StrictPriority D 0 0 1 :=
      (strictPriority_iff_adj_of_isAcyclicDataset hacyc 0 0 1).mpr tpg_adj_acycDataset_001
    have h1 := hsol_feas 0 0 1 hsp; simp [h0] at h1; linarith
  have hanti : StrictAnti expNegLoss := strictAnti_of_deriv_neg deriv_expNegLoss_lt_zero
  exact ⟨E, relaxedHead, expNegLoss, D, hacyc, hD, hc, hnot_al, hedges, hfeas, hWmm,
    contDiff_expNegLoss, deriv_expNegLoss_lt_zero,
    fun W ↦ acycOptRisk_lt_ermRisk hc hanti hedges W,
    tendsto_ermRisk_smul_of_isAcycSVMFeasible hacyc hD contDiff_expNegLoss.continuous hsol_feas,
    tendsto_regPathSol_div_atTop_of_isAcyclicDataset hacyc hD hc contDiff_expNegLoss
      deriv_expNegLoss_lt_zero hfeas hWmm⟩

end Witnesses
end Papers.arxiv_2403_08081
