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
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2403_08081.ConvexityAndSmoothness
public import Papers.arxiv_2403_08081.CyclicDecomposition

/-!
# Counterexamples for Risk Decomposition and Gradient Descent Errata

Concrete, machine-checked counterexamples on genuine non-degenerate datasets (`n ≥ 1`, `K ≥ 2`,
`d ≥ K`) satisfying all standing and local assumptions of the corresponding risk-decomposition and
gradient-descent statements in `arXiv:2403.08081v1`, proved under standard Lean axioms.

## Main declarations
- `counterexample_lemma_loss_eq_strict`: refutes strict inequality in `\label{lemma loss eq}` when
  `cyclicSampleSet D` is strictly smaller than the full dataset but no `StrictPriority` edge
  exists.
- `counterexample_lemma_loss_eq_discontinuous`: refutes asymptotic equality in
  `\label{lemma loss eq}` (`\eqref{eq cyc 1}`) for discontinuous strictly decreasing losses.
- `counterexample_lemma_smaller_loss_unbounded_cyclic`: refutes a uniform radius `R_π > 0` in
  `\label{lemma smaller loss}` without a bound on `‖(cyclicSubspace E D).starProjection W‖`.
- `counterexample_thm_diverge_zero_wmm`: refutes critical-point nonexistence and norm divergence in
  `\label{thm diverge}` and `\label{thm cyclic gd}` when `graphSVMSol E D = 0`.
- `counterexample_thm_cyclic_gd_large_stepsize`: refutes cyclic-component gradient descent
  convergence in `\label{thm cyclic gd}` without an upper bound on the step size `η`.

## Source correspondence
- `arXiv:2403.08081v1`, App. A.5 (`supp/support.tex`):
  `counterexample_lemma_loss_eq_strict`, `counterexample_lemma_loss_eq_discontinuous`.
- `arXiv:2403.08081v1`, App. B.5 (`supp/gd_proof.tex`):
  `counterexample_lemma_smaller_loss_unbounded_cyclic`.
- `arXiv:2403.08081v1`, Sec. 3 & App. B.3 (`sec/global_gd.tex`;
  `supp/gd_proof.tex`): `counterexample_thm_diverge_zero_wmm`,
  `counterexample_thm_cyclic_gd_large_stepsize`.

## Formalization Notes
- Strict inequality in `\label{lemma loss eq}` requires at least one `StrictPriority` edge rather
  than merely `(cyclicSampleSet D).card < n`, and asymptotic risk decomposition `\eqref{eq cyc 1}`
  requires continuity of `ℓ` at `1`.
- Existence of a uniform radius `R_π > 0` in `\label{lemma smaller loss}` requires a uniform bound
  on `‖(cyclicSubspace E D).starProjection W‖`.
- Critical-point nonexistence and norm divergence in `\label{thm diverge}` and
  `\label{thm cyclic gd}` require `graphSVMSol E D ≠ 0`, and iterate convergence requires a step
  size upper bound `0 < η ≤ 1 / lipConst E D`.
-/

@[expose] public section
namespace Papers.arxiv_2403_08081

open Filter Finset Function Matrix Metric Relation Set Topology WithLp
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### Shared Standard-Basis and Projection Helpers -/

private abbrev stdHead (d : ℕ) : Fin d → Fin d → ℝ := fun i ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i

private lemma isAlignedHead_one (d : ℕ) :
    IsAlignedHead (1 : Matrix (Fin d) (Fin d) ℝ) (stdHead d) := fun y k ↦ by
  simp [stdHead, dotProduct, Matrix.one_apply, eq_comm]

private lemma dotProduct_one_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    dotProduct ((1 : Matrix (Fin d) (Fin d) ℝ) i)
      (W.mulVec ((1 : Matrix (Fin d) (Fin d) ℝ) k)) = W i k := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

private lemma dotProduct_sub_one_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (i j k : Fin d) :
    dotProduct ((1 : Matrix (Fin d) (Fin d) ℝ) i - (1 : Matrix (Fin d) (Fin d) ℝ) j)
      (W.mulVec ((1 : Matrix (Fin d) (Fin d) ℝ) k)) = W i k - W j k := by
  rw [sub_dotProduct, dotProduct_one_mulVec, dotProduct_one_mulVec]

private lemma attnLogits_one {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (s : Sample d)
    (t : Fin s.len) :
    attnLogits (1 : Matrix (Fin d) (Fin d) ℝ) W s t = W (s.tokens t) s.lastToken :=
  dotProduct_one_mulVec W (s.tokens t) s.lastToken

private lemma norm_tokenPairMat_one_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
  simp only [tokenPairMat_def, Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, hij,
    hij.symm, ↓reduceIte]
  ring

private lemma norm_tokenPairMat_one {d : ℕ} {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    ‖tokenPairMat (1 : Matrix (Fin d) (Fin d) ℝ) i j k‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_tokenPairMat_one_sq hij k]

private lemma strictAnti_neg_id : StrictAnti (fun u : ℝ ↦ -u) := fun _ _ h ↦ neg_lt_neg h

private lemma starProjection_eq_zero_of_mem_orthogonal {d : ℕ}
    (K : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) {v : Matrix (Fin d) (Fin d) ℝ}
    (hv : v ∈ Kᗮ) : K.starProjection v = 0 := by
  have h := Submodule.starProjection_add_starProjection_orthogonal (K := K) v
  rwa [Submodule.starProjection_eq_self_iff.mpr hv, add_eq_right] at h

/-! ### 1. Counterexamples for Risk Decomposition -/

private def homoSample2 : Sample 2 := ⟨2, by omega, ![0, 0], 0⟩
private def homoDataset : Dataset 1 2 := fun _ ↦ homoSample2

private lemma homoSample2_tokens (t : Fin homoSample2.len) : homoSample2.tokens t = 0 := by
  fin_cases t <;> rfl

private lemma isRealizable_homoDataset : IsRealizable homoDataset :=
  fun _ ↦ ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩

private lemma cyclicSampleSet_homoDataset : cyclicSampleSet homoDataset = ∅ := by
  ext i; simp only [mem_cyclicSampleSet, Finset.notMem_empty, iff_false]
  rintro ⟨t, ht⟩; exact (Finset.mem_sdiff.mp ht).2 (mem_labelPosSet.mpr (homoSample2_tokens t))

private lemma nonCyclicSampleSet_card_homoDataset :
    (nonCyclicSampleSet homoDataset).card = 1 := by
  have h := card_cyclicSampleSet_add_card_nonCyclicSampleSet homoDataset
  rwa [cyclicSampleSet_homoDataset, Finset.card_empty, zero_add] at h

private lemma sampleScore_homoDataset (W : Matrix (Fin 2) (Fin 2) ℝ) :
    sampleScore (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) W (homoDataset 0) = 1 := by
  change sampleScore (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) W homoSample2 = 1
  rw [(isAlignedHead_one 2).sampleScore_eq_sum_filter]
  have hfilt : (Finset.univ.filter fun t : Fin homoSample2.len ↦
      homoSample2.tokens t = homoSample2.label) = Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, homoSample2_tokens]
    exact iff_of_true rfl trivial
  rw [hfilt, sum_attnProb]

/-- An aligned, realizable dataset (`n = 1, K = 2, d = 2`) with smooth strictly decreasing loss
`ℓ u = -u` where `cyclicSampleSet D` is strictly smaller than the full dataset (`0 ≠ 1`), yet
`ermRisk` equals `((nonCyclicSampleSet D).card / n) * ℓ 1 + cyclicErmRisk` at every finite `W`. -/
theorem counterexample_lemma_loss_eq_strict :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → Fin 2 → ℝ) (D : Dataset 1 2) (ℓ : ℝ → ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ StrictAnti ℓ ∧ ContDiff ℝ 1 ℓ ∧
      (∀ u, deriv ℓ u = -1) ∧ cyclicSampleSet D = ∅ ∧ (cyclicSampleSet D).card ≠ 1 ∧
      ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        ermRisk E c ℓ D W =
          ((nonCyclicSampleSet D).card : ℝ) / 1 * ℓ 1 + cyclicErmRisk E c ℓ D W := by
  refine ⟨1, stdHead 2, homoDataset, fun u ↦ -u, isAlignedHead_one 2, isRealizable_homoDataset,
    strictAnti_neg_id, contDiff_neg, fun u ↦ by simp, cyclicSampleSet_homoDataset,
    by simp [cyclicSampleSet_homoDataset], fun W ↦ ?_⟩
  rw [ermRisk_def, Fin.sum_univ_one, sampleScore_homoDataset, cyclicErmRisk_def,
    cyclicSampleSet_homoDataset, Finset.sum_empty, nonCyclicSampleSet_card_homoDataset]
  norm_num

/-- A discontinuous strictly decreasing loss on an aligned, realizable dataset (`n = 1, K = 2,
d = 2`) possessing a strict-priority edge, for which both `asympErmRisk` and the orthogonal
subspace infimum equal `-1` while `((nonCyclicSampleSet D).card / n) * ℓ 1 + cyclicErmRisk`
equals `-2`. -/
theorem counterexample_lemma_loss_eq_discontinuous :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → Fin 2 → ℝ) (D : Dataset 1 2) (ℓ : ℝ → ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ StrictAnti ℓ ∧ StrictPriority D 1 0 1 ∧
      asympErmRisk E c ℓ D 0 = -1 ∧
      sInf ((fun W' : Matrix (Fin 2) (Fin 2) ℝ ↦ ermRisk E c ℓ D (W' + 0)) ''
        ((cyclicSubspace E D)ᗮ : Set (Matrix (Fin 2) (Fin 2) ℝ))) = -1 ∧
      ((nonCyclicSampleSet D).card : ℝ) / 1 * ℓ 1 + cyclicErmRisk E c ℓ D 0 = -2 := by
  let s₀ : Sample 2 := ⟨2, by omega, ![0, 1], 0⟩
  let D : Dataset 1 2 := fun _ ↦ s₀
  let ℓ : ℝ → ℝ := fun u ↦ if u < 1 then -u else -u - 1
  have hc := isAlignedHead_one 2
  have hD : IsRealizable D := fun _ ↦ ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
  have hℓ : StrictAnti ℓ := by
    intro x y hxy
    dsimp only [ℓ]
    split_ifs <;> linarith
  have hadj01 : (tpg D 1).Adj 0 1 := ⟨by decide, 0, rfl, rfl, ⟨1, by decide⟩, rfl⟩
  have hno1 : ∀ x : Fin 2, ¬ (tpg D 1).Adj 1 x := by
    rintro x ⟨_, idx, _, hlbl, _⟩
    exact absurd hlbl (by decide)
  have hsp : StrictPriority D 1 0 1 := by
    refine ⟨hadj01, fun hpath ↦ ?_⟩
    rcases Relation.ReflTransGen.cases_head_iff.mp hpath with h10 | ⟨z, h1z, _⟩
    · exact absurd h10 (by decide)
    · exact hno1 z h1z
  have hacyc : IsAcyclicDataset D := by
    intro k v hv
    obtain ⟨w, hadj, hwv⟩ := Relation.TransGen.head'_iff.mp hv
    fin_cases k
    · obtain ⟨_, idx, hlast, _⟩ := hadj
      exact absurd hlast (by decide)
    · fin_cases v
      · fin_cases w
        · exact hadj.1 rfl
        · exact hsp.2 hwv
      · exact hno1 w hadj
  have hcyc_empty : cyclicSampleSet D = ∅ := by
    ext i
    simp only [mem_cyclicSampleSet, Finset.notMem_empty, iff_false]
    rintro ⟨t, ht⟩
    exact isAcyclicDataset_iff_forall_not_sameSCC.mp hacyc _ _ _
      (mem_sccPosSet_sdiff_labelPosSet.mp ht)
  have hnon_card : (nonCyclicSampleSet D).card = 1 := by
    have h := card_cyclicSampleSet_add_card_nonCyclicSampleSet D
    rw [hcyc_empty, Finset.card_empty, zero_add] at h
    exact h
  have hscore_lt (W : Matrix (Fin 2) (Fin 2) ℝ) :
      sampleScore (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) W (D 0) < 1 := by
    have h1 := (sampleScore_lt_cyclicSampleScore_iff hc hD W 0).mpr
      ⟨⟨1, Nat.one_lt_two⟩, mem_strictPosSet_iff_strictPriority.mpr (by exact hsp)⟩
    have h0mem : (0 : Fin 1) ∈ nonCyclicSampleSet D := by
      have hu := cyclicSampleSet_union_nonCyclicSampleSet D
      rw [hcyc_empty, Finset.empty_union] at hu
      exact hu ▸ Finset.mem_univ 0
    rwa [cyclicSampleScore_eq_one_of_mem_nonCyclicSampleSet hc hD W h0mem] at h1
  have herm_eq (W : Matrix (Fin 2) (Fin 2) ℝ) :
      ermRisk (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) ℓ D W =
        ermRisk (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) (fun u ↦ -u) D W := by
    simp [ermRisk_def, ℓ, hscore_lt W]
  have htend : Tendsto (fun R : ℝ ↦
      ermRisk (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) ℓ D
        (0 + R • graphSVMSol (1 : Matrix (Fin 2) (Fin 2) ℝ) D))
      Filter.atTop (nhds (-1)) := by
    simp_rw [herm_eq]
    have hlim := tendsto_ermRisk_add_smul_graphSVMSol_of_continuous hc hD
      (continuous_neg : Continuous fun u : ℝ ↦ -u) (0 : Matrix (Fin 2) (Fin 2) ℝ) (D := D)
    simpa [cyclicErmRisk_def, hcyc_empty, hnon_card] using hlim
  have hsInf : sInf ((fun W' : Matrix (Fin 2) (Fin 2) ℝ ↦
      ermRisk (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) ℓ D (W' + 0)) ''
        ((cyclicSubspace (1 : Matrix (Fin 2) (Fin 2) ℝ) D)ᗮ : Set (Matrix (Fin 2) (Fin 2) ℝ))) =
      -1 := by
    simp_rw [herm_eq]
    have hcs := csInf_ermRisk_orthogonal_add hc hD (fun _ _ _ _ h ↦ neg_le_neg h)
      continuous_neg.continuousOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (D := D)
    simpa [cyclicErmRisk_def, hcyc_empty, hnon_card] using hcs
  refine ⟨1, stdHead 2, D, ℓ, hc, hD, hℓ, hsp, htend.limUnder_eq, hsInf, ?_⟩
  simp only [cyclicErmRisk_def, hcyc_empty, Finset.sum_empty, mul_zero, add_zero, hnon_card,
    Nat.cast_one, div_one, one_mul, ℓ, lt_self_iff_false, ↓reduceIte]
  norm_num

/-! ### 2. Shared 4-Token Mixed Cyclic/Strict-Priority Dataset and `\label{lemma smaller loss}` -/

private def cex4Dataset : Dataset 3 4 :=
  ![⟨2, by omega, ![1, 0], 0⟩,
    ⟨3, by omega, ![1, 2, 3], 1⟩,
    ⟨3, by omega, ![1, 2, 3], 2⟩]

private lemma isRealizable_cex4Dataset : IsRealizable cex4Dataset := fun i ↦ by
  fin_cases i
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩

private lemma cex4_adj_iff (k i j : Fin 4) :
    (tpg cex4Dataset k).Adj i j ↔
      (k = 0 ∧ i = 0 ∧ j = 1) ∨
      (k = 3 ∧ ((i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ (j = 1 ∨ j = 3)))) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [tpg_adj, cex4Dataset, Sample.lastToken_def, Sample.lastIdx_def, Fin.exists_fin_succ]

private lemma cex4_sameSCC_iff (k i j : Fin 4) :
    SameSCC cex4Dataset k i j ↔ k = 3 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
  refine ⟨fun hscc ↦ ?_, ?_⟩
  · obtain ⟨z, hiz, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp
      (Digraph.toSCC_eq_iff.mp hscc.2).1).resolve_left hscc.1
    obtain ⟨w, hjw, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp
      (Digraph.toSCC_eq_iff.mp hscc.2).2).resolve_left hscc.1.symm
    rw [cex4_adj_iff] at hiz hjw
    rcases hiz with ⟨rfl, rfl, _⟩ | ⟨rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      rcases hjw with ⟨hk, rfl, _⟩ | ⟨hk, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      simp_all
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, Digraph.toSCC_eq_iff.mpr
        ⟨.single ((cex4_adj_iff 3 1 2).mpr (by simp)),
         .single ((cex4_adj_iff 3 2 1).mpr (by simp))⟩⟩
    · exact ⟨by decide, Digraph.toSCC_eq_iff.mpr
        ⟨.single ((cex4_adj_iff 3 2 1).mpr (by simp)),
         .single ((cex4_adj_iff 3 1 2).mpr (by simp))⟩⟩

private lemma cex4_not_reflTransGen_of_no_out {k u v : Fin 4} (huv : u ≠ v)
    (hno : ∀ z : Fin 4, ¬ (tpg cex4Dataset k).Adj u z) :
    ¬ Relation.ReflTransGen (tpg cex4Dataset k).Adj u v := by
  intro hpath
  rcases Relation.ReflTransGen.cases_head_iff.mp hpath with rfl | ⟨z, huz, _⟩
  · exact huv rfl
  · exact hno z huz

private lemma cex4_strictPriority_iff (k i j : Fin 4) :
    StrictPriority cex4Dataset k i j ↔
      (k = 0 ∧ i = 0 ∧ j = 1) ∨ (k = 3 ∧ (i = 1 ∨ i = 2) ∧ j = 3) := by
  refine ⟨fun ⟨hadj, hback⟩ ↦ ?_, ?_⟩
  · rw [cex4_adj_iff] at hadj
    rcases hadj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
    · simp
    · exact (hback (.single ((cex4_adj_iff 3 2 1).mpr (by simp)))).elim
    · simp
    · exact (hback (.single ((cex4_adj_iff 3 1 2).mpr (by simp)))).elim
    · simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩)
    · exact ⟨(cex4_adj_iff 0 0 1).mpr (by simp), cex4_not_reflTransGen_of_no_out (by decide)
        fun z hz ↦ by rw [cex4_adj_iff] at hz; simp at hz⟩
    · exact ⟨(cex4_adj_iff 3 1 3).mpr (by simp), cex4_not_reflTransGen_of_no_out (by decide)
        fun z hz ↦ by rw [cex4_adj_iff] at hz; simp at hz⟩
    · exact ⟨(cex4_adj_iff 3 2 3).mpr (by simp), cex4_not_reflTransGen_of_no_out (by decide)
        fun z hz ↦ by rw [cex4_adj_iff] at hz; simp at hz⟩

private lemma cyclicSubspace_cex4Dataset :
    cyclicSubspace (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset =
      ℝ ∙ tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 3 := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (tokenPairMat_mem_cyclicSubspace _ ((cex4_sameSCC_iff 3 1 2).mpr (by simp))))
  rw [cyclicSubspace_def, Submodule.span_le]
  rintro _ ⟨k, i, j, hscc, rfl⟩
  rcases (cex4_sameSCC_iff k i j).mp hscc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Submodule.mem_span_singleton_self _
  · rw [tokenPairMat_swap _ 1 2 3]
    exact (ℝ ∙ tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 2 3).neg_mem
      (Submodule.mem_span_singleton_self _)

private noncomputable def cex4Wmm : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 0 +
    (3 : ℝ)⁻¹ • (tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 3 3 +
      tokenPairMat (1 : Matrix (Fin 4) (Fin 4) ℝ) 2 3 3)

private lemma inner_cex4Wmm_left (W : Matrix (Fin 4) (Fin 4) ℝ) :
    ⟪cex4Wmm, W⟫_ℝ =
      (2 : ℝ)⁻¹ * (W 0 0 - W 1 0) + (3 : ℝ)⁻¹ * (W 1 3 - W 3 3 + (W 2 3 - W 3 3)) := by
  simp [cex4Wmm, inner_add_left, inner_smul_left, inner_tokenPairMat_left,
    dotProduct_one_mulVec, mul_add]

private lemma cex4Wmm_apply_diff :
    cex4Wmm 0 0 - cex4Wmm 1 0 = 1 ∧ cex4Wmm 1 3 = 3⁻¹ ∧ cex4Wmm 2 3 = 3⁻¹ ∧
      cex4Wmm 3 3 = -(2 / 3) := by
  simp only [cex4Wmm, tokenPairMat_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Matrix.one_apply, smul_eq_mul]
  norm_num

private lemma norm_cex4Wmm_sq : ‖cex4Wmm‖ ^ 2 = 7 / 6 := by
  rw [← real_inner_self_eq_norm_sq, inner_cex4Wmm_left]
  obtain ⟨h0, h1, h2, h3⟩ := cex4Wmm_apply_diff
  rw [h0, h1, h2, h3]
  norm_num

private lemma graphSVMSol_cex4Dataset :
    graphSVMSol (1 : Matrix (Fin 4) (Fin 4) ℝ) cex4Dataset = cex4Wmm := by
  symm
  refine eq_graphSVMSol_of_isGraphSVMSol (isGraphSVMSol_iff_forall_norm_sq_le_inner.mpr ⟨?_, ?_⟩)
  · obtain ⟨h0, h1, h2, h3⟩ := cex4Wmm_apply_diff
    refine ⟨fun k i j hscc ↦ ?_, fun k i j hsp ↦ ?_⟩
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex4_sameSCC_iff k i j).mp hscc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> linarith
    · rw [dotProduct_sub_one_mulVec]
      rcases (cex4_strictPriority_iff k i j).mp hsp with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩ <;> linarith
  · intro W' hW'
    rw [norm_cex4Wmm_sq, inner_cex4Wmm_left]
    have hm0 := hW'.2 0 0 1 ((cex4_strictPriority_iff 0 0 1).mpr (by simp))
    have hm1 := hW'.2 3 1 3 ((cex4_strictPriority_iff 3 1 3).mpr (by simp))
    have hm2 := hW'.2 3 2 3 ((cex4_strictPriority_iff 3 2 3).mpr (by simp))
    rw [dotProduct_sub_one_mulVec] at hm0 hm1 hm2
    linarith

private lemma cex4_logLoss_sampleScore (M : Matrix (Fin 4) (Fin 4) ℝ) (idx : Fin 3) :
    logLoss (sampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) M (cex4Dataset idx)) =
      (Finset.univ : Finset (Fin (cex4Dataset idx).len)).logSumExp
        (attnLogits (1 : Matrix (Fin 4) (Fin 4) ℝ) M (cex4Dataset idx)) -
      M (cex4Dataset idx).label (cex4Dataset idx).lastToken := by
  rw [logLoss_sampleScore_eq (isAlignedHead_one 4) (isRealizable_cex4Dataset idx) M,
    dotProduct_one_mulVec]
  have hcard : (Finset.univ.filter fun t : Fin (cex4Dataset idx).len ↦
      (cex4Dataset idx).tokens t = (cex4Dataset idx).label).card = 1 := by
    fin_cases idx <;> decide
  rw [hcard, Nat.cast_one, Real.log_one]
  ring

private lemma cex4_logLoss_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    logLoss (sampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) M (cex4Dataset 0)) =
      Real.log (1 + Real.exp (M 1 0 - M 0 0)) := by
  rw [cex4_logLoss_sampleScore M 0, Finset.logSumExp_def]
  have hsum : (∑ t : Fin (cex4Dataset 0).len,
      Real.exp (attnLogits (1 : Matrix (Fin 4) (Fin 4) ℝ) M (cex4Dataset 0) t)) =
      Real.exp (M 1 0) + Real.exp (M 0 0) := by
    simp_rw [attnLogits_one]
    change (∑ t : Fin 2, Real.exp (M (![1, 0] t) 0)) = _
    rw [Fin.sum_univ_two]
    rfl
  have hlbl : M (cex4Dataset 0).label (cex4Dataset 0).lastToken = M 0 0 := rfl
  rw [hsum, hlbl]
  calc Real.log (Real.exp (M 1 0) + Real.exp (M 0 0)) - M 0 0
      = Real.log (Real.exp (M 1 0) + Real.exp (M 0 0)) - Real.log (Real.exp (M 0 0)) := by
          rw [Real.log_exp]
    _ = Real.log ((Real.exp (M 1 0) + Real.exp (M 0 0)) / Real.exp (M 0 0)) :=
          (Real.log_div (by positivity) (Real.exp_pos _).ne').symm
    _ = Real.log (1 + Real.exp (M 1 0 - M 0 0)) := by
          rw [add_div, div_self (Real.exp_pos _).ne', ← Real.exp_sub, add_comm]

private lemma cex4_logLoss_one_add_two (M : Matrix (Fin 4) (Fin 4) ℝ) :
    logLoss (sampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) M (cex4Dataset 1)) +
      logLoss (sampleScore (1 : Matrix (Fin 4) (Fin 4) ℝ) (stdHead 4) M (cex4Dataset 2)) =
      2 * Real.log (Real.exp (M 1 3) + Real.exp (M 2 3) + Real.exp (M 3 3)) - M 1 3 - M 2 3 := by
  rw [cex4_logLoss_sampleScore M 1, cex4_logLoss_sampleScore M 2, Finset.logSumExp_def,
    Finset.logSumExp_def]
  have hsum1 : (∑ t : Fin (cex4Dataset 1).len,
      Real.exp (attnLogits (1 : Matrix (Fin 4) (Fin 4) ℝ) M (cex4Dataset 1) t)) =
      Real.exp (M 1 3) + Real.exp (M 2 3) + Real.exp (M 3 3) := by
    simp_rw [attnLogits_one]
    change (∑ t : Fin 3, Real.exp (M (![1, 2, 3] t) 3)) = _
    rw [Fin.sum_univ_three]
    rfl
  have hsum2 : (∑ t : Fin (cex4Dataset 2).len,
      Real.exp (attnLogits (1 : Matrix (Fin 4) (Fin 4) ℝ) M (cex4Dataset 2) t)) =
      Real.exp (M 1 3) + Real.exp (M 2 3) + Real.exp (M 3 3) := by
    simp_rw [attnLogits_one]
    change (∑ t : Fin 3, Real.exp (M (![1, 2, 3] t) 3)) = _
    rw [Fin.sum_univ_three]
    rfl
  have hlbl1 : M (cex4Dataset 1).label (cex4Dataset 1).lastToken = M 1 3 := rfl
  have hlbl2 : M (cex4Dataset 2).label (cex4Dataset 2).lastToken = M 2 3 := rfl
  rw [hsum1, hsum2, hlbl1, hlbl2]
  ring

/-- An aligned, realizable dataset (`n = 3, K = 4, d = 4`) with `graphSVMSol E D ≠ 0` showing that
for `π = 1 / 10 > 0` there is no uniform threshold `R_π > 0` above which scaling `graphSVMSol E D`
by `(1 + π) * ‖P⊥ W‖ / ‖Wmm‖` reduces `logErmRisk` across all finite `W` when
`‖(cyclicSubspace E D).starProjection W‖` is allowed to vary freely. -/
theorem counterexample_lemma_smaller_loss_unbounded_cyclic :
    ∃ (E : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → Fin 4 → ℝ) (D : Dataset 3 4) (π : ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ graphSVMSol E D ≠ 0 ∧ 0 < π ∧
      ¬ ∃ R_π > 0, ∀ W : Matrix (Fin 4) (Fin 4) ℝ,
        R_π < ‖(cyclicSubspace E D)ᗮ.starProjection W‖ →
        logErmRisk E c D
          (((1 + π) * (‖(cyclicSubspace E D)ᗮ.starProjection W‖ / ‖graphSVMSol E D‖)) •
            graphSVMSol E D + (cyclicSubspace E D).starProjection W) ≤
          logErmRisk E c D W := by
  let E : Matrix (Fin 4) (Fin 4) ℝ := 1
  let c := stdHead 4
  let D := cex4Dataset
  let π : ℝ := 1 / 10
  have hWmm_eq : graphSVMSol E D = cex4Wmm := graphSVMSol_cex4Dataset
  have hWmm_norm : ‖graphSVMSol E D‖ = Real.sqrt (7 / 6) := by
    rw [hWmm_eq, ← Real.sqrt_sq (norm_nonneg _), norm_cex4Wmm_sq]
  have hWmm_ne : graphSVMSol E D ≠ 0 := by
    intro h0
    have hsq := norm_cex4Wmm_sq
    rw [← hWmm_eq, h0, norm_zero] at hsq
    norm_num at hsq
  refine ⟨E, c, D, π, isAlignedHead_one 4, isRealizable_cex4Dataset, hWmm_ne, by norm_num, ?_⟩
  rintro ⟨R_π, hR_pos, hall⟩
  set r : ℝ := R_π + 1
  have hr_pos : 0 < r := by linarith
  let M0 : Matrix (Fin 4) (Fin 4) ℝ := tokenPairMat E 0 1 0
  let Mcyc : Matrix (Fin 4) (Fin 4) ℝ := tokenPairMat E 1 2 3
  have hM0_orth : M0 ∈ (cyclicSubspace E D)ᗮ := by
    rw [cyclicSubspace_cex4Dataset, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [M0, E, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hMcyc_mem : Mcyc ∈ cyclicSubspace E D := by
    rw [cyclicSubspace_cex4Dataset]
    exact Submodule.mem_span_singleton_self _
  let Wperp : Matrix (Fin 4) (Fin 4) ℝ := (r / Real.sqrt 2) • M0
  have hWperp_mem : Wperp ∈ (cyclicSubspace E D)ᗮ := Submodule.smul_mem _ _ hM0_orth
  have hWperp_norm : ‖Wperp‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (Real.sqrt_nonneg 2)),
      norm_tokenPairMat_one (d := 4) (by decide : (0 : Fin 4) ≠ 1) 0,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  set θ : ℝ := (1 + π) * (r / ‖graphSVMSol E D‖)
  have hθ_lt : θ < Real.sqrt 2 * r := by
    dsimp only [θ, π]
    rw [hWmm_norm]
    have hsq : ((1 + 1 / 10 : ℝ) / Real.sqrt (7 / 6)) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt : (1 + 1 / 10 : ℝ) / Real.sqrt (7 / 6) < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, show 0 ≤ (1 + 1 / 10 : ℝ) / Real.sqrt (7 / 6) by positivity]
    have hmul := mul_lt_mul_of_pos_right hlt hr_pos
    linarith [show (1 + 1 / 10 : ℝ) * (r / Real.sqrt (7 / 6)) =
      ((1 + 1 / 10) / Real.sqrt (7 / 6)) * r by ring]
  set Δ₀ : ℝ := Real.log (1 + Real.exp (-θ)) - Real.log (1 + Real.exp (-(Real.sqrt 2 * r)))
  have hΔ₀_pos : 0 < Δ₀ := by
    dsimp only [Δ₀]
    rw [sub_pos]
    exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hθ_lt)])
  set B : ℝ := max 1 (-Real.log (Δ₀ / 5))
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let W : Matrix (Fin 4) (Fin 4) ℝ := Wperp + B • Mcyc
  have hP_par : (cyclicSubspace E D).starProjection W = B • Mcyc := by
    rw [map_add, starProjection_eq_zero_of_mem_orthogonal _ hWperp_mem, zero_add,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ B hMcyc_mem)]
  have hP_perp : (cyclicSubspace E D)ᗮ.starProjection W = Wperp := by
    rw [Submodule.starProjection_orthogonal_val, hP_par]
    simp [W]
  have hle := hall W (by rw [hP_perp, hWperp_norm]; linarith)
  rw [hP_par, hP_perp, hWperp_norm] at hle
  set Wstar : Matrix (Fin 4) (Fin 4) ℝ := θ • graphSVMSol E D + B • Mcyc
  change ermRisk E c logLoss D Wstar ≤ ermRisk E c logLoss D W at hle
  obtain ⟨hWmm0, hWmm1, hWmm2, _⟩ := cex4Wmm_apply_diff
  have h0_W : logLoss (sampleScore E c W (D 0)) =
      Real.log (1 + Real.exp (-(Real.sqrt 2 * r))) := by
    rw [cex4_logLoss_zero W]
    have hW00 : W 0 0 = r / Real.sqrt 2 := by
      simp [W, Wperp, M0, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    have hW10 : W 1 0 = -(r / Real.sqrt 2) := by
      simp [W, Wperp, M0, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    congr 3
    rw [hW10, hW00]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  have h0_Wstar : logLoss (sampleScore E c Wstar (D 0)) = Real.log (1 + Real.exp (-θ)) := by
    rw [cex4_logLoss_zero Wstar]
    have hMcyc0 (i : Fin 4) : Mcyc i 0 = 0 := by
      simp [Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    congr 3
    simp only [Wstar, hWmm_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hMcyc0, mul_zero,
      add_zero]
    calc θ * cex4Wmm 1 0 - θ * cex4Wmm 0 0 = -(θ * (cex4Wmm 0 0 - cex4Wmm 1 0)) := by ring
      _ = -θ := by rw [hWmm0, mul_one]
  have h12_W : logLoss (sampleScore E c W (D 1)) + logLoss (sampleScore E c W (D 2)) =
      2 * B + 2 * Real.log (1 + Real.exp (-2 * B) + Real.exp (-B)) := by
    rw [cex4_logLoss_one_add_two W]
    have hW13 : W 1 3 = B := by
      simp [W, Wperp, M0, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    have hW23 : W 2 3 = -B := by
      simp [W, Wperp, M0, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    have hW33 : W 3 3 = 0 := by
      simp [W, Wperp, M0, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    rw [hW13, hW23, hW33, Real.exp_zero]
    have heq : Real.exp B + Real.exp (-B) + 1 =
        Real.exp B * (1 + Real.exp (-2 * B) + Real.exp (-B)) := by
      rw [mul_add, mul_add, mul_one, ← Real.exp_add, ← Real.exp_add,
        show B + -2 * B = -B by ring, add_neg_cancel, Real.exp_zero]
    rw [heq, Real.log_mul (Real.exp_pos B).ne' (by positivity), Real.log_exp]
    ring
  have h12_Wstar : 2 * B ≤
      logLoss (sampleScore E c Wstar (D 1)) + logLoss (sampleScore E c Wstar (D 2)) := by
    rw [cex4_logLoss_one_add_two Wstar]
    have hS13 : Wstar 1 3 = θ * 3⁻¹ + B := by
      simp [Wstar, hWmm_eq, hWmm1, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply]
    have hS23 : Wstar 2 3 = θ * 3⁻¹ - B := by
      simp [Wstar, hWmm_eq, hWmm2, Mcyc, E, tokenPairMat_def, Matrix.vecMulVec_apply,
        sub_eq_add_neg]
    have hge : Real.exp (Wstar 1 3) ≤
        Real.exp (Wstar 1 3) + Real.exp (Wstar 2 3) + Real.exp (Wstar 3 3) := by
      linarith [Real.exp_pos (Wstar 2 3), Real.exp_pos (Wstar 3 3)]
    have hlog_ge : Wstar 1 3 ≤
        Real.log (Real.exp (Wstar 1 3) + Real.exp (Wstar 2 3) + Real.exp (Wstar 3 3)) := by
      simpa using Real.log_le_log (Real.exp_pos _) hge
    rw [hS13, hS23] at hlog_ge ⊢
    linarith
  have htail_lt : 2 * Real.log (1 + Real.exp (-2 * B) + Real.exp (-B)) < Δ₀ := by
    have h1 : Real.log (1 + Real.exp (-2 * B) + Real.exp (-B)) ≤
        Real.exp (-2 * B) + Real.exp (-B) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity :
        0 < 1 + Real.exp (-2 * B) + Real.exp (-B))]
    have h2 : Real.exp (-2 * B) ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-B) ≤ Δ₀ / 5 := by
      have hle_B : -Real.log (Δ₀ / 5) ≤ B := le_max_right _ _
      calc Real.exp (-B) ≤ Real.exp (Real.log (Δ₀ / 5)) := Real.exp_le_exp.mpr (by linarith)
        _ = Δ₀ / 5 := Real.exp_log (by positivity)
    linarith
  simp only [ermRisk_def, Fin.sum_univ_three] at hle
  linarith

/-! ### 3. Counterexamples for Gradient Descent -/

/-- A genuinely cyclic dataset (`n = 2, K = 2, d = 2`, `cyclicSubspace E D ≠ ⊥`) satisfying
`IsAlignedHead` and `IsRealizable` with `graphSVMSol E D = 0` and step size
`0 < η ≤ 1 / lipConst E D`, where `W = 0` is a finite critical point of `logErmRisk` and gradient
descent initialized at `0` stays bounded (`= 0`) for all iterations. -/
theorem counterexample_thm_diverge_zero_wmm :
    ∃ (E : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → Fin 2 → ℝ) (D : Dataset 2 2) (η : ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ cyclicSubspace E D ≠ ⊥ ∧ graphSVMSol E D = 0 ∧
      0 < η ∧ η ≤ 1 / lipConst E D ∧ gradient (logErmRisk E c D) 0 = 0 ∧
      (∀ τ : ℕ, gdIter E c logLoss D 0 η τ = 0) ∧
      ¬ Filter.Tendsto (fun τ : ℕ ↦
          ‖(svmSubspace E D).starProjection (gdIter E c logLoss D 0 η τ)‖)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun τ : ℕ ↦ ‖gdIter E c logLoss D 0 η τ‖)
        Filter.atTop Filter.atTop := by
  let D : Dataset 2 2 := ![⟨2, by omega, ![0, 1], 0⟩, ⟨2, by omega, ![0, 1], 1⟩]
  have hc := isAlignedHead_one 2
  have hD : IsRealizable D := fun i ↦ by
    fin_cases i
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  have hadj01 : (tpg D 1).Adj 0 1 := ⟨by decide, 0, rfl, rfl, ⟨1, by decide⟩, rfl⟩
  have hadj10 : (tpg D 1).Adj 1 0 := ⟨by decide, 1, rfl, rfl, ⟨0, by decide⟩, rfl⟩
  have hscc01 : SameSCC D 1 0 1 :=
    ⟨by decide, Digraph.toSCC_eq_iff.mpr ⟨.single hadj01, .single hadj10⟩⟩
  have hcyc_ne : cyclicSubspace (1 : Matrix (Fin 2) (Fin 2) ℝ) D ≠ ⊥ := by
    intro hbot
    have hmem := tokenPairMat_mem_cyclicSubspace (1 : Matrix (Fin 2) (Fin 2) ℝ) hscc01
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := norm_tokenPairMat_one_sq (d := 2) (by decide : (0 : Fin 2) ≠ 1) 1
    rw [hmem, norm_zero] at hnorm
    norm_num at hnorm
  have hno_sp : ∀ k i j : Fin 2, ¬ StrictPriority D k i j := by
    rintro k i j ⟨hadj, hback⟩
    fin_cases k
    · obtain ⟨_, idx, hlast, _⟩ := hadj
      fin_cases idx <;> exact absurd hlast (by decide)
    · fin_cases i <;> fin_cases j
      · exact hadj.1 rfl
      · exact hback (.single hadj10)
      · exact hback (.single hadj01)
      · exact hadj.1 rfl
  have hWmm : graphSVMSol (1 : Matrix (Fin 2) (Fin 2) ℝ) D = 0 :=
    (graphSVMSol_eq_zero_iff (hc.exists_isGraphSVMFeasible D)).mpr hno_sp
  have hLpos : 0 < lipConst (1 : Matrix (Fin 2) (Fin 2) ℝ) D := lipConst_pos hc (by omega)
  let η : ℝ := 1 / lipConst (1 : Matrix (Fin 2) (Fin 2) ℝ) D
  have hgrad0 : gradient (logErmRisk (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) D) 0 = 0 := by
    rw [gradient_logErmRisk hc hD 0, Fin.sum_univ_two]
    have hprob (i : Fin 2) (t : Fin (D i).len) :
        attnProb (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (D i) t = (2 : ℝ)⁻¹ := by
      simp only [attnProb_apply, attnLogits_one, Matrix.zero_apply, Real.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      fin_cases i <;> norm_num [D]
    have hf0 : (Finset.univ.filter fun t : Fin (D 0).len ↦ (D 0).tokens t ≠ (D 0).label) =
        {⟨1, by decide⟩} := by ext t; fin_cases t <;> decide
    have hf1 : (Finset.univ.filter fun t : Fin (D 1).len ↦ (D 1).tokens t ≠ (D 1).label) =
        {⟨0, by decide⟩} := by ext t; fin_cases t <;> decide
    rw [hf0, hf1, Finset.sum_singleton, Finset.sum_singleton, hprob 0 ⟨1, by decide⟩,
      hprob 1 ⟨0, by decide⟩]
    change (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • tokenPairMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 1 +
      (2 : ℝ)⁻¹ • tokenPairMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1) = 0
    rw [tokenPairMat_swap (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1, smul_neg, neg_add_cancel,
      smul_zero]
  have hgd : ∀ τ : ℕ, gdIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdHead 2) logLoss D 0 η τ = 0 := by
    intro τ
    induction τ with
    | zero => rfl
    | succ τ ih => simp [gdIter_succ, ih, hgrad0]
  have hnot_atTop : ¬ Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop Filter.atTop := by
    intro ht
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp ht) 1
    linarith [hN N le_rfl]
  refine ⟨1, stdHead 2, D, η, hc, hD, hcyc_ne, hWmm, div_pos zero_lt_one hLpos, le_rfl, hgrad0,
    hgd, ?_, ?_⟩
  · simpa [hgd] using hnot_atTop
  · simpa [hgd] using hnot_atTop

private def osc3Dataset : Dataset 3 3 :=
  ![⟨2, by omega, ![0, 1], 0⟩, ⟨2, by omega, ![0, 1], 1⟩, ⟨2, by omega, ![2, 0], 2⟩]

private abbrev osc3Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 1

private lemma isRealizable_osc3Dataset : IsRealizable osc3Dataset := fun i ↦ by
  fin_cases i
  · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
  · exact ⟨⟨1, Nat.one_lt_two⟩, rfl⟩
  · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩

private lemma osc3_sameSCC_zero_one : SameSCC osc3Dataset 1 0 1 :=
  ⟨by decide, Digraph.toSCC_eq_iff.mpr
    ⟨.single ⟨by decide, 0, rfl, rfl, ⟨1, by decide⟩, rfl⟩,
     .single ⟨by decide, 1, rfl, rfl, ⟨0, by decide⟩, rfl⟩⟩⟩

private lemma cyclicSubspace_osc3Dataset :
    cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset = ℝ ∙ osc3Mat := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (tokenPairMat_mem_cyclicSubspace _ osc3_sameSCC_zero_one))
  rw [cyclicSubspace_def, Submodule.span_le]
  rintro _ ⟨k, i, j, hscc, rfl⟩
  obtain ⟨z, hadj_iz, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp
    (Digraph.toSCC_eq_iff.mp hscc.2).1).resolve_left hscc.1
  obtain ⟨w, hadj_jw, _⟩ := (Relation.ReflTransGen.cases_head_iff.mp
    (Digraph.toSCC_eq_iff.mp hscc.2).2).resolve_left hscc.1.symm
  have hsrc {u v : Fin 3} (huv : (tpg osc3Dataset k).Adj u v) :
      (k = 0 ∧ u = 2) ∨ (k = 1 ∧ (u = 0 ∨ u = 1)) := by
    obtain ⟨_, idx, hlast, hlbl, _⟩ := huv
    fin_cases idx <;>
      simp [osc3Dataset, Sample.lastToken_def, Sample.lastIdx_def] at hlast hlbl <;> simp_all
  rcases hsrc hadj_iz with ⟨rfl, rfl⟩ | ⟨rfl, hi01⟩
  · rcases hsrc hadj_jw with ⟨_, rfl⟩ | ⟨hk, _⟩
    · exact (hscc.1 rfl).elim
    · exact absurd hk (by decide)
  · rcases hsrc hadj_jw with ⟨hk, _⟩ | ⟨_, hj01⟩
    · exact absurd hk (by decide)
    · rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
      · exact (hscc.1 rfl).elim
      · exact Submodule.mem_span_singleton_self osc3Mat
      · rw [tokenPairMat_swap]
        exact (ℝ ∙ osc3Mat).neg_mem (Submodule.mem_span_singleton_self osc3Mat)
      · exact (hscc.1 rfl).elim

private lemma starProjection_gradient_osc3Dataset (W : Matrix (Fin 3) (Fin 3) ℝ) :
    (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset).starProjection
      (gradient (logErmRisk (1 : Matrix (Fin 3) (Fin 3) ℝ) (stdHead 3) osc3Dataset) W) =
    ((3 : ℝ)⁻¹ * ((Real.exp (W 0 1 - W 1 1) - 1) / (Real.exp (W 0 1 - W 1 1) + 1))) • osc3Mat := by
  let N0 : Matrix (Fin 3) (Fin 3) ℝ := tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 0
  have hN0_orth : N0 ∈ (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset)ᗮ := by
    rw [cyclicSubspace_osc3Dataset, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_tokenPairMat_left, dotProduct_sub_one_mulVec]
    simp [N0, tokenPairMat_def, Matrix.vecMulVec_apply]
  have hP_M : (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset).starProjection osc3Mat =
      osc3Mat :=
    Submodule.starProjection_eq_self_iff.mpr
      (tokenPairMat_mem_cyclicSubspace _ osc3_sameSCC_zero_one)
  have hP_N0 : (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset).starProjection N0 = 0 :=
    starProjection_eq_zero_of_mem_orthogonal _ hN0_orth
  rw [gradient_logErmRisk (isAlignedHead_one 3) isRealizable_osc3Dataset W, Fin.sum_univ_three]
  have hf0 : (Finset.univ.filter fun t : Fin (osc3Dataset 0).len ↦
      (osc3Dataset 0).tokens t ≠ (osc3Dataset 0).label) = {⟨1, by decide⟩} := by
    ext t; fin_cases t <;> decide
  have hf1 : (Finset.univ.filter fun t : Fin (osc3Dataset 1).len ↦
      (osc3Dataset 1).tokens t ≠ (osc3Dataset 1).label) = {⟨0, by decide⟩} := by
    ext t; fin_cases t <;> decide
  have hf2 : (Finset.univ.filter fun t : Fin (osc3Dataset 2).len ↦
      (osc3Dataset 2).tokens t ≠ (osc3Dataset 2).label) = {⟨1, by decide⟩} := by
    ext t; fin_cases t <;> decide
  rw [hf0, hf1, hf2, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  change (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) osc3Dataset).starProjection
    ((3 : ℝ)⁻¹ • (attnProb 1 W (osc3Dataset 0) ⟨1, by decide⟩ • tokenPairMat 1 1 0 1 +
      attnProb 1 W (osc3Dataset 1) ⟨0, by decide⟩ • osc3Mat +
      attnProb 1 W (osc3Dataset 2) ⟨1, by decide⟩ • N0)) = _
  rw [tokenPairMat_swap (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 1, smul_neg, map_smul, map_add,
    map_add, map_neg, map_smul, map_smul, map_smul, hP_M, hP_N0, smul_zero, add_zero]
  have hp0 : attnProb (1 : Matrix (Fin 3) (Fin 3) ℝ) W (osc3Dataset 0) ⟨1, by decide⟩ =
      1 / (Real.exp (W 0 1 - W 1 1) + 1) := by
    simp only [osc3Dataset, Matrix.cons_val_zero, attnProb_apply, Fin.sum_univ_two, attnLogits_one,
      Sample.lastToken_def, Sample.lastIdx_def]
    change Real.exp (W 1 1) / (Real.exp (W 0 1) + Real.exp (W 1 1)) = _
    rw [← mul_div_mul_right _ _ (Real.exp_pos (-W 1 1)).ne', add_mul, ← Real.exp_add,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_eq_add_neg]
  have hp1 : attnProb (1 : Matrix (Fin 3) (Fin 3) ℝ) W (osc3Dataset 1) ⟨0, by decide⟩ =
      Real.exp (W 0 1 - W 1 1) / (Real.exp (W 0 1 - W 1 1) + 1) := by
    simp only [osc3Dataset, Matrix.cons_val_one, Matrix.cons_val_zero, attnProb_apply,
      Fin.sum_univ_two, attnLogits_one, Sample.lastToken_def, Sample.lastIdx_def]
    change Real.exp (W 0 1) / (Real.exp (W 0 1) + Real.exp (W 1 1)) = _
    rw [← mul_div_mul_right _ _ (Real.exp_pos (-W 1 1)).ne', add_mul, ← Real.exp_add,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_eq_add_neg]
  rw [hp0, hp1, ← neg_smul, ← add_smul, smul_smul]
  congr 1
  ring

/-- An aligned, realizable dataset (`n = 3, K = 3, d = 3`) with `graphSVMSol E D ≠ 0` together with
a positive constant step size `η > 0` and initialization `W₀` for which the cyclic projection of
the gradient descent iterates oscillates in a non-degenerate period-2 orbit `W₀, -W₀` (`W₀ ≠ 0`)
and fails to converge. -/
theorem counterexample_thm_cyclic_gd_large_stepsize :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → ℝ) (D : Dataset 3 3)
      (W₀ : Matrix (Fin 3) (Fin 3) ℝ) (η : ℝ),
      IsAlignedHead E c ∧ IsRealizable D ∧ graphSVMSol E D ≠ 0 ∧ 0 < η ∧
      W₀ ∈ cyclicSubspace E D ∧ W₀ ≠ 0 ∧
      (∀ τ : ℕ, (cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ) =
        ((-1 : ℝ) ^ τ) • W₀) ∧
      ∀ Wfin : Matrix (Fin 3) (Fin 3) ℝ,
        ¬ Filter.Tendsto
          (fun τ : ℕ ↦ (cyclicSubspace E D).starProjection (gdIter E c logLoss D W₀ η τ))
          Filter.atTop (nhds Wfin) := by
  let D := osc3Dataset
  let M := osc3Mat
  have hc := isAlignedHead_one 3
  have hD := isRealizable_osc3Dataset
  have hadj20 : (tpg D 0).Adj 2 0 := ⟨by decide, 2, rfl, rfl, ⟨1, by decide⟩, rfl⟩
  have hsp20 : StrictPriority D 0 2 0 := by
    refine ⟨hadj20, fun hpath ↦ ?_⟩
    rcases Relation.ReflTransGen.cases_head_iff.mp hpath with h02 | ⟨z, h0z, _⟩
    · exact absurd h02 (by decide)
    · obtain ⟨_, idx, hlast, hlbl, _⟩ := h0z
      fin_cases idx <;>
        simp [D, osc3Dataset, Sample.lastToken_def, Sample.lastIdx_def] at hlast hlbl
  have hWmm_ne : graphSVMSol (1 : Matrix (Fin 3) (Fin 3) ℝ) D ≠ 0 := by
    intro h0
    exact (graphSVMSol_eq_zero_iff (hc.exists_isGraphSVMFeasible D)).mp h0 0 2 0 hsp20
  have hM_mem : M ∈ cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D :=
    tokenPairMat_mem_cyclicSubspace _ osc3_sameSCC_zero_one
  have hM_ne : M ≠ 0 := by
    intro h0
    have hsq := norm_tokenPairMat_one_sq (d := 3) (by decide : (0 : Fin 3) ≠ 1) 1
    rw [show tokenPairMat (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 1 = M from rfl, h0, norm_zero] at hsq
    norm_num at hsq
  have hdiff_eq (W : Matrix (Fin 3) (Fin 3) ℝ) (c_par : ℝ)
      (hP : (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection W = c_par • M) :
      W 0 1 - W 1 1 = 2 * c_par := by
    have horth := Submodule.sub_starProjection_mem_orthogonal
      (K := cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D) W
    have h0 := (Submodule.mem_orthogonal _ _).mp horth M hM_mem
    rw [hP, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_tokenPairMat_one_sq (d := 3) (by decide : (0 : Fin 3) ≠ 1) 1, inner_tokenPairMat_left,
      dotProduct_sub_one_mulVec] at h0
    linarith
  let η : ℝ := 6 * (Real.exp 2 + 1) / (Real.exp 2 - 1)
  have hexp2_gt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hη_pos : 0 < η := div_pos (by positivity) (by linarith)
  have horbit : ∀ τ : ℕ, (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
      (gdIter (1 : Matrix (Fin 3) (Fin 3) ℝ) (stdHead 3) logLoss D M η τ) =
      ((-1 : ℝ) ^ τ) • M := by
    intro τ
    induction τ with
    | zero => simp [Submodule.starProjection_eq_self_iff.mpr hM_mem]
    | succ τ ih =>
      set Wτ := gdIter (1 : Matrix (Fin 3) (Fin 3) ℝ) (stdHead 3) logLoss D M η τ
      have hdiff := hdiff_eq Wτ ((-1 : ℝ) ^ τ) ih
      rw [gdIter_succ, map_sub, map_smul, ih]
      change _ - η • (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
        (gradient (logErmRisk (1 : Matrix (Fin 3) (Fin 3) ℝ) (stdHead 3) D) Wτ) = _
      rw [starProjection_gradient_osc3Dataset Wτ, hdiff, smul_smul, ← sub_smul]
      congr 1
      have hne1 : Real.exp 2 - 1 ≠ 0 := by linarith
      have hne2 : Real.exp 2 + 1 ≠ 0 := by positivity
      rcases Nat.even_or_odd' τ with ⟨k, rfl | rfl⟩
      · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_one, mul_neg]
        dsimp only [η]
        field_simp
        ring
      · simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_one, mul_neg]
        have hneg2 : (Real.exp (-2) - 1) / (Real.exp (-2) + 1) =
            -(Real.exp 2 - 1) / (Real.exp 2 + 1) := by
          rw [← mul_div_mul_right (Real.exp (-2) - 1) (Real.exp (-2) + 1) (Real.exp_pos 2).ne',
            sub_mul, add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
          ring
        rw [hneg2]
        dsimp only [η]
        field_simp
        ring
  refine ⟨1, stdHead 3, D, M, η, hc, hD, hWmm_ne, hη_pos, hM_mem, hM_ne, horbit, fun Wfin ht ↦ ?_⟩
  have heven : Tendsto (fun k : ℕ ↦
      (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
        (gdIter 1 (stdHead 3) logLoss D M η (2 * k))) atTop (nhds M) := by
    have hfun : (fun k : ℕ ↦ (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
        (gdIter 1 (stdHead 3) logLoss D M η (2 * k))) = fun _ ↦ M := by
      ext k : 1
      rw [horbit (2 * k)]
      simp [pow_mul]
    rw [hfun]; exact tendsto_const_nhds
  have hodd : Tendsto (fun k : ℕ ↦
      (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
        (gdIter 1 (stdHead 3) logLoss D M η (2 * k + 1))) atTop (nhds (-M)) := by
    have hfun : (fun k : ℕ ↦ (cyclicSubspace (1 : Matrix (Fin 3) (Fin 3) ℝ) D).starProjection
        (gdIter 1 (stdHead 3) logLoss D M η (2 * k + 1))) = fun _ ↦ -M := by
      ext k : 1
      rw [horbit (2 * k + 1)]
      simp [pow_add, pow_mul]
    rw [hfun]; exact tendsto_const_nhds
  have heq1 : Wfin = M := tendsto_nhds_unique
    (ht.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)) heven
  have heq2 : Wfin = -M := tendsto_nhds_unique
    (ht.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩)) hodd
  have h2M : (2 : ℝ) • M = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (heq1.symm.trans heq2)
  exact hM_ne ((smul_eq_zero.mp h2M).resolve_left (by norm_num))

end Papers.arxiv_2403_08081
end
