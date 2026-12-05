module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lénaïc Chizat, "Annealed Sinkhorn for
   Optimal Transport: convergence, regularization path and debiasing", arXiv:2408.11620 (v1),
   https://arxiv.org/abs/2408.11620v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11620.Defs
import Papers.arxiv_2408_11620.KLDivergence
import Papers.arxiv_2408_11620.OnlineMirrorDescent
import Papers.arxiv_2408_11620.EntropicOT
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Qualitative and Quantitative Convergence of Annealed Sinkhorn

Formalization of Section 2.1 (`thm:AS-qualitative`, `eq:doubly-regularized`, lines 165-224) and
Section 2.3 (`eq:error-decomp-discussion` and polynomial schedule rates, lines 335-356) of
`main.tex`: cost-shift invariance, concave schedule limits,
accumulation-point existence, all three convergence regimes, universal if-and-only-if
characterization (plus fixed-cost converse counterexample), and quantitative rates.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2408_11620

/-! ### Cost-shift invariance (`main.tex:197`) -/

private lemma annealedSinkhornFactors_cost_shift_aux {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (s : ℝ) :
    ∀ t : ℕ, ∃ lam : ℝ, 0 < lam ∧
      (∀ j, (annealedSinkhornFactors (Matrix.of fun i j ↦ c i j + s) p q β t).b j =
        lam * (annealedSinkhornFactors c p q β t).b j) ∧
      (1 ≤ t → annealedSinkhornPlan (Matrix.of fun i j ↦ c i j + s) p q β t =
        annealedSinkhornPlan c p q β t) := by
  let c' : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + s
  have hK : ∀ (r : ℝ) i j, gibbsKernel r c' i j = Real.exp (-r * s) * gibbsKernel r c i j :=
    fun r i j ↦ by simp only [c', gibbsKernel_apply, Matrix.of_apply, ← Real.exp_add]; congr 1; ring
  have hdiv : ∀ (x y r d : ℝ),
      x / ((Real.exp (-r * s) * y) * d) = (Real.exp (r * s) / y) * (x / d) := fun _ _ _ _ ↦ by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul, mul_inv, ← Real.exp_neg, div_eq_mul_inv]
    congr 2; ring
  intro t; induction t with
  | zero => exact ⟨1, zero_lt_one, fun _ ↦ by simp [annealedSinkhornFactors_zero], fun h ↦ by omega⟩
  | succ t ih =>
    obtain ⟨lam, hlam_pos, hb_prev, -⟩ := ih
    let μA := Real.exp (β t * s) / lam; have hμA : 0 < μA := div_pos (Real.exp_pos _) hlam_pos
    have ha : ∀ i, (annealedSinkhornFactors c' p q β (t + 1)).a i =
        μA * (annealedSinkhornFactors c p q β (t + 1)).a i := fun i ↦ by
      rw [annealedSinkhornFactors_succ_a, annealedSinkhornFactors_succ_a,
        show ∑ j, gibbsKernel (β t) c' i j * (annealedSinkhornFactors c' p q β t).b j =
          (Real.exp (-β t * s) * lam) * ∑ j, gibbsKernel (β t) c i j *
            (annealedSinkhornFactors c p q β t).b j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hK, hb_prev j]; ring]
      exact hdiv _ _ _ _
    let μB := Real.exp (β (t + 1) * s) / μA
    have hb : ∀ j, (annealedSinkhornFactors c' p q β (t + 1)).b j =
        μB * (annealedSinkhornFactors c p q β (t + 1)).b j := fun j ↦ by
      rw [annealedSinkhornFactors_succ_b, annealedSinkhornFactors_succ_b,
        show ∑ i, gibbsKernel (β (t + 1)) c' i j * (annealedSinkhornFactors c' p q β (t + 1)).a i =
          (Real.exp (-β (t + 1) * s) * μA) * ∑ i, gibbsKernel (β (t + 1)) c i j *
            (annealedSinkhornFactors c p q β (t + 1)).a i from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hK, ha i]; ring]
      exact hdiv _ _ _ _
    refine ⟨μB, div_pos (Real.exp_pos _) hμA, hb, fun _ ↦ Matrix.ext fun i j ↦ ?_⟩
    rw [annealedSinkhornPlan_def, annealedSinkhornPlan_def, diagScale_apply, diagScale_apply,
      ha i, hb j, hK]
    have hcan : μA * Real.exp (-β (t + 1) * s) * μB = 1 := by
      dsimp only [μB]; rw [neg_mul]; field_simp [hμA.ne']; rw [← Real.exp_add]; simp
    linear_combination ((annealedSinkhornFactors c p q β (t + 1)).a i *
      gibbsKernel (β (t + 1)) c i j * (annealedSinkhornFactors c p q β (t + 1)).b j) * hcan

/-- Invariance of Annealed Sinkhorn plans under adding a constant `s` to `c` (`main.tex:197`). -/
theorem annealedSinkhornPlan_cost_shift {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) (β : ℕ → ℝ) (s : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    annealedSinkhornPlan (Matrix.of fun i j ↦ c i j + s) p q β t =
      annealedSinkhornPlan c p q β t :=
  let ⟨_, _, _, h⟩ := annealedSinkhornFactors_cost_shift_aux c p q β s t; h ht

private lemma exists_nonneg_costShift {m n : ℕ} [NeZero m] [NeZero n]
    (c : Matrix (Fin m) (Fin n) ℝ) :
    ∃ cMin : ℝ, let cShift : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cMin)
      (∀ i j, 0 ≤ cShift i j) ∧ (∀ i j, cShift i j ≤ oscNorm c) ∧
      (∀ γ, InMatSimplex γ → matInner cShift γ = matInner c γ - cMin) := by
  let cMin := Finset.inf' Finset.univ Finset.univ_nonempty fun x : Fin m × Fin n ↦ c x.1 x.2
  refine ⟨cMin, ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    linarith [Finset.inf'_le (fun x : Fin m × Fin n ↦ c x.1 x.2) (Finset.mem_univ (i, j))]
  · intro i j
    simp only [Matrix.of_apply, oscNorm_def]
    linarith [Finset.le_sup' (fun x : Fin m × Fin n ↦ c x.1 x.2) (Finset.mem_univ (i, j))]
  · intro γ hγ
    rw [matInner_def, matInner_def]
    simp only [Matrix.of_apply, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ((inMatSimplex_def γ).mp hγ).2, mul_one]
    ring

/-! ### Concave schedule limits (`main.tex:172-176`) -/
private lemma sum_Icc_scheduleDiff_eq (β : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, scheduleDiff β k = β t - β 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih, scheduleDiff_succ]; ring
private lemma IsConcaveSchedule.antitone_diff_succ {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) :
    Antitone fun k : ℕ ↦ scheduleDiff β (k + 1) :=
  antitone_nat_of_succ_le fun k ↦ ((isConcaveSchedule_def β).mp hβ).2.2 (k + 1) (by omega)
private lemma IsConcaveSchedule.scheduleDiff_nonneg {β : ℕ → ℝ} (hβ : IsConcaveSchedule β)
    (t : ℕ) : 0 ≤ scheduleDiff β t :=
  (scheduleDiff_def β t).symm ▸
    sub_nonneg.mpr (((isConcaveSchedule_def β).mp hβ).2.1 (Nat.sub_le t 1))
private lemma IsConcaveSchedule.le_scheduleDiff {β : ℕ → ℝ} (hβ : IsConcaveSchedule β)
    {αInf : ℝ} (hα : Tendsto (scheduleDiff β) atTop (𝓝 αInf)) {k : ℕ} (hk : 1 ≤ k) :
    αInf ≤ scheduleDiff β k :=
  le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr hα) (eventually_atTop.mpr ⟨k - 1, fun j hj ↦ by
    have hm := hβ.antitone_diff_succ hj; dsimp only at hm; rwa [Nat.sub_add_cancel hk] at hm⟩)

/-- A concave annealing schedule has a finite nonnegative increment limit `α_∞ = lim α_t`. -/
theorem IsConcaveSchedule.exists_alpha_lim {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) :
    ∃ αInf : ℝ, 0 ≤ αInf ∧ Tendsto (scheduleDiff β) atTop (𝓝 αInf) :=
  ⟨⨅ k, scheduleDiff β (k + 1), le_ciInf fun k ↦ hβ.scheduleDiff_nonneg _,
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hβ.antitone_diff_succ
      ⟨0, by rintro _ ⟨k, rfl⟩; exact hβ.scheduleDiff_nonneg _⟩)⟩

/-- Cesàro convergence `(β_t - β_0) / t → α_∞` for a concave annealing schedule. -/
theorem IsConcaveSchedule.tendsto_cesaro {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) {αInf : ℝ}
    (hα : Tendsto (scheduleDiff β) atTop (𝓝 αInf)) :
    Tendsto (fun t : ℕ ↦ (β t - β 0) / (t : ℝ)) atTop (𝓝 αInf) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hα) (ε / 2) (half_pos hε)
  let N := max N₀ 1; let C := ∑ k ∈ Finset.Icc 1 N, (scheduleDiff β k - αInf)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N (max M 1), fun t ht ↦ ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have htM : M ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hdiff : (β t - β 0) / (t : ℝ) - αInf =
      (∑ k ∈ Finset.Icc 1 t, (scheduleDiff β k - αInf)) / (t : ℝ) := by
    rw [← sum_Icc_scheduleDiff_eq β t, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
  have htail : ∑ k ∈ Finset.Icc (N + 1) t, (scheduleDiff β k - αInf) ≤ (t : ℝ) * (ε / 2) :=
    (Finset.sum_le_sum fun k hk ↦ (le_abs_self _).trans (Real.dist_eq _ _ ▸
      (hN₀ k (le_trans (le_max_left N₀ 1) (by have := (Finset.mem_Icc.mp hk).1; omega))).le)).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; rw [Nat.card_Icc]
          exact_mod_cast (by omega : t + 1 - (N + 1) ≤ t))
  have hC_lt : C / (t : ℝ) < ε / 2 := (div_lt_iff₀ ht_pos).mpr <| by
    linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr htM))]
  rw [Real.dist_eq, abs_of_nonneg (hdiff.symm ▸ div_nonneg (Finset.sum_nonneg fun k hk ↦
      sub_nonneg.mpr (hβ.le_scheduleDiff hα (Finset.mem_Icc.mp hk).1)) ht_pos.le), hdiff,
    show Finset.Icc 1 t = Finset.Icc 1 N ∪ Finset.Icc (N + 1) t from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega), add_div]
  dsimp only [C] at hC_lt
  rw [mul_comm (t : ℝ) (ε / 2)] at htail
  linarith [(div_le_iff₀ ht_pos).mpr htail]

/-- If `α_∞ > 0` for a concave schedule `β`, then `β_t → +∞`. -/
theorem IsConcaveSchedule.beta_tendsto_atTop_of_alpha_pos {β : ℕ → ℝ} (hβ : IsConcaveSchedule β)
    {αInf : ℝ} (hα_pos : 0 < αInf) (hα : Tendsto (scheduleDiff β) atTop (𝓝 αInf)) :
    Tendsto β atTop atTop :=
  tendsto_atTop_mono (fun t ↦ by
    have := (by simp [Finset.sum_const, Nat.card_Icc] :
      (t : ℝ) * αInf = ∑ _ ∈ Finset.Icc 1 t, αInf).trans_le ((Finset.sum_le_sum fun k hk ↦
      hβ.le_scheduleDiff hα (Finset.mem_Icc.mp hk).1).trans_eq (sum_Icc_scheduleDiff_eq β t))
    linarith)
    (tendsto_atTop_add_const_left atTop (β 0) (tendsto_natCast_atTop_atTop.atTop_mul_const hα_pos))

/-- If a schedule `β` converges to a finite limit `β_∞`, then `α_t → 0`. -/
theorem tendsto_scheduleDiff_zero_of_tendsto {β : ℕ → ℝ}
    {βInf : ℝ} (hβ_lim : Tendsto β atTop (𝓝 βInf)) : Tendsto (scheduleDiff β) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp <| by
    simpa only [scheduleDiff_succ, Function.comp_apply, sub_self] using
      (hβ_lim.comp (tendsto_add_atTop_nat 1)).sub hβ_lim

private lemma IsConcaveSchedule.dichotomy {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) :
    (∃ βInf : ℝ, 0 < βInf ∧ Tendsto β atTop (𝓝 βInf)) ∨ Tendsto β atTop atTop := by
  have hmono : Monotone β := ((isConcaveSchedule_def β).mp hβ).2.1
  by_cases hbdd : BddAbove (Set.range β)
  · exact Or.inl ⟨⨆ t, β t, lt_of_lt_of_le (((isConcaveSchedule_def β).mp hβ).1 0)
      (le_ciSup hbdd 0), tendsto_atTop_ciSup hmono hbdd⟩
  · refine Or.inr (tendsto_atTop_atTop.mpr fun b ↦ ?_)
    rw [bddAbove_def] at hbdd; push Not at hbdd
    obtain ⟨_, ⟨N, rfl⟩, hN⟩ := hbdd b; exact ⟨N, fun t ht ↦ le_trans hN.le (hmono ht)⟩

/-! ### Existence of accumulation points (`main.tex:172, 197`) -/
/-- Existence of a convergent subsequence of Annealed Sinkhorn iterates in `Γ(*, q)`. -/
theorem annealedSinkhornPlan_exists_subseq {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (β : ℕ → ℝ) (hp : InOpenSimplex p) (hq : InOpenSimplex q) :
    ∃ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ), StrictMono φ ∧ InRowFreePolytope q πInf ∧
      Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf) := by
  have := hp.neZero
  have : FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))
  obtain ⟨πInf, hπInf, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_inRowFreePolytope (m := m) q).tendsto_subseq fun t ↦
      annealedSinkhornPlan_inRowFreePolytope c β ((inOpenSimplex_def p).mp hp).1
        (fun j ↦ (((inOpenSimplex_def q).mp hq).1 j).le) (by omega : 1 ≤ t + 1)
  exact ⟨fun k ↦ ψ k + 1, πInf, fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) 1, hπInf, hψ_lim⟩

/-! ### Qualitative convergence (`thm:AS-qualitative`, `main.tex:171-224`) -/
private lemma continuous_matInner_local {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ) :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ matInner c π := by
  simp_rw [matInner_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
private lemma continuous_rowMarginals {m n : ℕ} :
    Continuous fun π : Matrix (Fin m) (Fin n) ℝ ↦ rowMarginals π :=
  continuous_pi fun i ↦ by
    simp_rw [rowMarginals_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_apply i)

private lemma annealedSinkhorn_subseq_limit_ineq {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) {αInf : ℝ} (hα : Tendsto (scheduleDiff β) atTop (𝓝 αInf))
    {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    InRowFreePolytope q πInf ∧ ∀ π, InRowFreePolytope q π →
      αInf * matInner c πInf + klVec (rowMarginals πInf) p ≤
        αInf * matInner c π + klVec (rowMarginals π) p := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hπInf_in : InRowFreePolytope q πInf :=
    (isCompact_inRowFreePolytope (m := m) q).isClosed.mem_of_tendsto hlim
      (by filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
          exact annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le) hk)
  refine ⟨hπInf_in, fun π hπ ↦ ?_⟩
  obtain ⟨cMin, hcShift, -, hshift⟩ := exists_nonneg_costShift c
  let cS : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cMin)
  have hls : Tendsto (fun k ↦ annealedSinkhornPlan cS p q β (φ k)) atTop (𝓝 πInf) := hlim.congr'
    (by filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
        exact (annealedSinkhornPlan_cost_shift c p q β (-cMin) hk).symm)
  have hrhs : Tendsto (fun k ↦ klVec (rowMarginals π) p + ((β (φ k) - β 0) / (φ k : ℝ)) *
      matInner cS π + klMat π (annealedSinkhornPlan cS p q β 0) / (φ k : ℝ))
      atTop (𝓝 (klVec (rowMarginals π) p + αInf * matInner cS π)) := by
    have h1 := ((hβ.tendsto_cesaro hα).comp hφ).mul_const (matInner cS π)
    have h2 : Tendsto (fun k ↦ klMat π (annealedSinkhornPlan cS p q β 0) / (φ k : ℝ))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := klMat π (annealedSinkhornPlan cS p q β 0))).mul
          (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ))
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (tendsto_const_nhds.add h1).add h2
  have hle := le_of_tendsto_of_tendsto
    (((hα.comp hφ).mul ((continuous_matInner_local cS).continuousAt.tendsto.comp hls)).add
      (((continuous_klVec_left hp').comp continuous_rowMarginals).continuousAt.tendsto.comp hls))
    hrhs (by filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
             exact omdStepObj_annealedSinkhorn_le_pos (c := cS) β hp hq hcShift
               ((isConcaveSchedule_def β).mp hβ).2.2 hk hπ)
  have hle' : αInf * matInner cS πInf + klVec (rowMarginals πInf) p ≤
      klVec (rowMarginals π) p + αInf * matInner cS π := hle
  rw [hshift πInf (hπInf_in.inMatSimplex hq.inSimplex),
    hshift π (hπ.inMatSimplex hq.inSimplex)] at hle'
  linarith

private lemma annealedSinkhorn_rowMarginals_tendsto_of_alpha_zero {m n : ℕ}
    (c : Matrix (Fin m) (Fin n) ℝ) {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ}
    (hp : InOpenSimplex p) (hq : InOpenSimplex q) (hβ : IsConcaveSchedule β)
    (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0)) :
    Tendsto (fun t ↦ rowMarginals (annealedSinkhornPlan c p q β t)) atTop (𝓝 p) := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  obtain ⟨cMin, hcS, -, -⟩ := exists_nonneg_costShift c
  let cS : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cMin)
  obtain ⟨π₀, hπ₀⟩ := inTransportPolytope_nonempty hp.inSimplex hq.inSimplex
  have hkl₀ : klVec (rowMarginals π₀) p = 0 := (klVec_eq_zero_iff (fun i ↦
    (rowMarginals_apply _ i).symm ▸ Finset.sum_nonneg fun j _ ↦
      ((inTransportPolytope_def _ _ _).mp hπ₀).1 i j) hp').mpr (funext fun i ↦
        (rowMarginals_apply π₀ i).trans
          (((Matrix.hasMarginals_def _ _ _).mp ((inTransportPolytope_def _ _ _).mp hπ₀).2).1 i))
  have hkl_tend :
      Tendsto (fun t ↦ klVec (rowMarginals (annealedSinkhornPlan c p q β t)) p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t : ℕ ↦ ((β t - β 0) / (t : ℝ)) * matInner cS π₀ +
          klMat π₀ (annealedSinkhornPlan cS p q β 0) / (t : ℝ)) atTop (𝓝 0) by
        simpa only [div_eq_mul_inv, Function.comp_apply, zero_mul, mul_zero, add_zero] using
          ((hβ.tendsto_cesaro hα_zero).mul_const (matInner cS π₀)).add (tendsto_const_nhds.mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))))
      (Eventually.of_forall fun t ↦ klVec_nonneg (fun i ↦ (rowMarginals_apply _ i).symm ▸
        Finset.sum_nonneg fun j _ ↦ annealedSinkhornPlan_nonneg c β
          (fun i' ↦ (hp' i').le) (fun j' ↦ (hq' j').le) t i j) hp')
      (by filter_upwards [eventually_ge_atTop 1] with t ht
          have hb := omdStepObj_annealedSinkhorn_le_pos (c := cS) β hp hq hcS
            ((isConcaveSchedule_def β).mp hβ).2.2 ht hπ₀.inRowFreePolytope
          rw [annealedSinkhornPlan_cost_shift c p q β (-cMin) ht, hkl₀, zero_add] at hb
          linarith [mul_nonneg (hβ.scheduleDiff_nonneg t) ((matInner_def _ _).symm ▸
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcS i j)
              (annealedSinkhornPlan_nonneg c β (fun i' ↦ (hp' i').le)
                (fun j' ↦ (hq' j').le) t i j))])
  have hl1 : Tendsto (fun t ↦
      l1NormVec (fun i ↦ rowMarginals (annealedSinkhornPlan c p q β t) i - p i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hkl_tend.const_mul (2 : ℝ)))
      (Eventually.of_forall fun _ ↦
        (l1NormVec_def _).symm ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by filter_upwards [eventually_ge_atTop 1] with t ht
          exact l1NormVec_sub_le_sqrt_two_mul_klVec ((annealedSinkhornPlan_inRowFreePolytope c β hp'
            (fun j ↦ (hq' j).le) ht).rowMarginals_inSimplex hq.inSimplex) hp)
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1 (fun _ ↦ norm_nonneg _)
      fun t ↦ (Real.norm_eq_abs _).symm ▸ (l1NormVec_def _).symm ▸ Finset.single_le_sum
        (f := fun i' ↦ |rowMarginals (annealedSinkhornPlan c p q β t) i' - p i'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- Theorem `thm:AS-qualitative` (Case 3, `α_∞ > 0`): every accumulation point of Annealed
Sinkhorn minimizes the relaxed OT objective `⟨c, π⟩ + α_∞⁻¹ KL(π 1 | p)` over `Γ(*, q)`. -/
theorem thm_AS_qualitative_relaxed {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) {αInf : ℝ} (hα_pos : 0 < αInf)
    (hα : Tendsto (scheduleDiff β) atTop (𝓝 αInf))
    {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    InRowFreePolytope q πInf ∧
      ∀ π, InRowFreePolytope q π →
        matInner c πInf + αInf⁻¹ * klVec (rowMarginals πInf) p ≤
          matInner c π + αInf⁻¹ * klVec (rowMarginals π) p := by
  obtain ⟨hπInf_in, hineq⟩ := annealedSinkhorn_subseq_limit_ineq c hp hq hβ hα hφ hlim
  exact ⟨hπInf_in, fun π hπ ↦ by
    simpa only [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] using
      mul_le_mul_of_nonneg_left (hineq π hπ) (inv_pos.mpr hα_pos).le⟩

private lemma thm_AS_qualitative_eot_cluster {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) {βInf : ℝ} (hβInf : 0 < βInf) (hβ_lim : Tendsto β atTop (𝓝 βInf))
    {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    InTransportPolytope p q πInf ∧ eotObj c βInf πInf = eotVal c p q βInf ∧
      ∀ γ, InTransportPolytope p q γ → eotObj c βInf πInf ≤ eotObj c βInf γ := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hα0 := tendsto_scheduleDiff_zero_of_tendsto hβ_lim
  have hrow_t := annealedSinkhorn_rowMarginals_tendsto_of_alpha_zero c hp hq hβ hα0
  obtain ⟨hπInf_rf, -⟩ := annealedSinkhorn_subseq_limit_ineq c hp hq hβ hα0 hφ hlim
  have hrow_eq : rowMarginals πInf = p := tendsto_nhds_unique
    (continuous_rowMarginals.continuousAt.tendsto.comp hlim) (hrow_t.comp hφ)
  have hπInf_in : InTransportPolytope p q πInf :=
    (inTransportPolytope_def p q πInf).mpr ⟨((inRowFreePolytope_def q πInf).mp hπInf_rf).1,
      (Matrix.hasMarginals_def _ _ _).mpr ⟨fun i ↦ by rw [← rowMarginals_apply, hrow_eq],
        fun j ↦ (colMarginals_apply πInf j).symm ▸
          ((inRowFreePolytope_def q πInf).mp hπInf_rf).2 j⟩⟩
  have href_pos : ∀ i j, 0 < refPlan m n i j := fun i j ↦ (refPlan_apply m n i j).symm ▸
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n)))
  have hmin : ∀ γ, InTransportPolytope p q γ → eotObj c βInf πInf ≤ eotObj c βInf γ := by
    intro γ hγ
    let πk := fun k ↦ annealedSinkhornPlan c p q β (φ k)
    let γk := fun k ↦ projectTransportPlan (rowMarginals (πk k)) q γ
    have hγm := (Matrix.hasMarginals_def _ _ _).mp ((inTransportPolytope_def _ _ _).mp hγ).2
    have hγ_row : rowMarginals γ = p := funext fun i ↦ (rowMarginals_apply γ i).trans (hγm.1 i)
    have hcol0 : l1NormVec (fun j ↦ colMarginals γ j - q j) = 0 := (l1NormVec_def _).symm ▸
      Finset.sum_eq_zero fun j _ ↦ by rw [colMarginals_apply, hγm.2 j, sub_self, abs_zero]
    have hl1_γk : Tendsto (fun k ↦ l1NormMat (fun i j ↦ γk k i j - γ i j)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun k ↦ 2 * l1NormVec (fun i ↦ p i - rowMarginals (πk k) i)) atTop (𝓝 0) by
          simpa only [mul_zero] using (show Tendsto (fun k ↦
              l1NormVec (fun i ↦ p i - rowMarginals (πk k) i)) atTop (𝓝 0) from by
            simp_rw [l1NormVec_def]
            exact (Finset.sum_const_zero : (∑ _ : Fin m, (0 : ℝ)) = 0) ▸
              tendsto_finsetSum Finset.univ fun i _ ↦ by
                simpa only [Function.comp_apply, sub_self, abs_zero] using
                  ((tendsto_const_nhds (x := p i)).sub
                    ((tendsto_pi_nhds.mp (hrow_t.comp hφ)) i)).abs).const_mul (2 : ℝ))
        (Eventually.of_forall fun _ ↦ (l1NormMat_def _).symm ▸
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
            simpa only [γk, hγ_row, hcol0, add_zero] using l1NormMat_projectTransportPlan_sub_le
              ((annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le)
                hk).rowMarginals_inSimplex hq.inSimplex) hq.inSimplex
              (hγ.inRowFreePolytope.inMatSimplex hq.inSimplex))
    have hγk_t : Tendsto γk atTop (𝓝 γ) := tendsto_pi_nhds.mpr fun i ↦
      tendsto_pi_nhds.mpr fun j ↦ tendsto_iff_norm_sub_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_γk (fun _ ↦ norm_nonneg _)
          fun k ↦ (Real.norm_eq_abs _).symm ▸ (l1NormMat_def _).symm ▸
            (Finset.single_le_sum (f := fun j' ↦ |γk k i j' - γ i j'|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i' ↦
              ∑ j', |γk k i' j' - γ i' j'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ i)))
    have heot_t : ∀ {seq : ℕ → Matrix (Fin m) (Fin n) ℝ} {lim : Matrix (Fin m) (Fin n) ℝ},
        Tendsto seq atTop (𝓝 lim) →
        Tendsto (fun k ↦ eotObj c (β (φ k)) (seq k)) atTop (𝓝 (eotObj c βInf lim)) := fun hseq ↦ by
      simp_rw [eotObj_def]
      exact ((continuous_matInner_local c).continuousAt.tendsto.comp hseq).add
        (((hβ_lim.comp hφ).inv₀ hβInf.ne').mul
          ((continuous_klMat_left href_pos).continuousAt.tendsto.comp hseq))
    refine le_of_tendsto_of_tendsto (heot_t hlim) (heot_t hγk_t) ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
    have hf := annealedSinkhornFactors_pos c β hp' hq' (φ k)
    have hrf := annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le) hk
    have hγk_in : InTransportPolytope (rowMarginals (πk k)) (colMarginals (πk k)) (γk k) := by
      rw [show colMarginals (πk k) = q from funext ((inRowFreePolytope_def q _).mp hrf).2]
      exact projectTransportPlan_inTransportPolytope (hrf.rowMarginals_inSimplex hq.inSimplex)
        hq.inSimplex ((inTransportPolytope_def _ _ _).mp hγ).1
    have hopt := (diagScale_gibbs_isMinOn_eotObj c (((isConcaveSchedule_def β).mp hβ).1 (φ k))
      hf.1 hf.2).2.1
    dsimp only [πk] at hγk_in ⊢; rw [annealedSinkhornPlan_def] at hγk_in ⊢; exact hopt (γk k) hγk_in
  exact ⟨hπInf_in, (eotVal_def c p q βInf).symm ▸ le_antisymm
    (le_csInf ⟨eotObj c βInf πInf, πInf, hπInf_in, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hmin γ hγ)
    (csInf_le ⟨eotObj c βInf πInf, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ hmin γ hγ⟩ ⟨πInf, hπInf_in, rfl⟩), hmin⟩

/-- Theorem `thm:AS-qualitative` (Case 1, `β_t → β_∞ ∈ (0, ∞)`): `π_∞` is the unique minimizer
of `EOT_{β_∞}(p, q)` and the entire Annealed Sinkhorn sequence converges to `π_∞`. -/
theorem thm_AS_qualitative_eot {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) {βInf : ℝ} (hβInf : 0 < βInf) (hβ_lim : Tendsto β atTop (𝓝 βInf))
    {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    InTransportPolytope p q πInf ∧ eotObj c βInf πInf = eotVal c p q βInf ∧
      (∀ γ, InTransportPolytope p q γ → eotObj c βInf πInf ≤ eotObj c βInf γ) ∧
      Tendsto (annealedSinkhornPlan c p q β) atTop (𝓝 πInf) := by
  have := hp.neZero; have := hq.neZero
  obtain ⟨hπInf_in, hπInf_val, hπInf_min⟩ :=
    thm_AS_qualitative_eot_cluster c hp hq hβ hβInf hβ_lim hφ hlim
  refine ⟨hπInf_in, hπInf_val, hπInf_min, ?_⟩
  by_contra hnot; rw [tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨U, hU_open, hπInf_U, hfreq⟩ := hnot
  change ¬ ∀ᶠ t in atTop, annealedSinkhornPlan c p q β t ∈ U at hfreq
  rw [Filter.not_eventually] at hfreq
  have : FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))
  obtain ⟨π', hπ'_mem, ψ, hψ_mono, hψ_lim⟩ :=
    ((isCompact_inRowFreePolytope (m := m) q).diff hU_open).tendsto_subseq'
      (Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨t, ht, htU⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
        exact ⟨t, le_trans (le_max_left N 1) ht, ⟨annealedSinkhornPlan_inRowFreePolytope c β
          ((inOpenSimplex_def p).mp hp).1 (fun j ↦ (((inOpenSimplex_def q).mp hq).1 j).le)
          (le_trans (le_max_right N 1) ht), htU⟩⟩)
  obtain ⟨hπ'_in, hπ'_val, hπ'_min⟩ := thm_AS_qualitative_eot_cluster c hp hq hβ hβInf hβ_lim
    hψ_mono.tendsto_atTop hψ_lim
  obtain ⟨_, -, huniq⟩ := eotVal_exists_unique_min c hp.inSimplex hq.inSimplex hβInf
  exact hπ'_mem.2 (((huniq π' ⟨hπ'_in, hπ'_val, hπ'_min⟩).trans
    (huniq πInf ⟨hπInf_in, hπInf_val, hπInf_min⟩).symm) ▸ hπInf_U)

/-- Theorem `thm:AS-qualitative` (Case 2, `β_t → +∞` and `α_t → 0`): every accumulation point of
Annealed Sinkhorn is an optimal transport plan in `Γ(p, q)`. -/
theorem thm_AS_qualitative_ot {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) (hβ_top : Tendsto β atTop atTop)
    (hα_zero : Tendsto (scheduleDiff β) atTop (𝓝 0))
    {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hstab := gibbs_stability c hp hq
    (β := fun t ↦ β (t + 1)) (fun t ↦ ((isConcaveSchedule_def β).mp hβ).1 (t + 1))
    (hβ_top.comp (tendsto_add_atTop_nat 1))
    (a := fun t ↦ (annealedSinkhornFactors c p q β (t + 1)).a)
    (b := fun t ↦ (annealedSinkhornFactors c p q β (t + 1)).b)
    (fun t i ↦ (annealedSinkhornFactors_pos c β hp' hq' (t + 1)).1 i)
    (fun t j ↦ (annealedSinkhornFactors_pos c β hp' hq' (t + 1)).2 j)
    (fun t ↦ (annealedSinkhornPlan_def c p q β (t + 1)).symm ▸
      annealedSinkhornPlan_inMatSimplex c β hp' hq.inSimplex (by omega))
    (by
      have hrow : (fun t ↦ rowMarginals (diagScale (annealedSinkhornFactors c p q β (t + 1)).a
          (gibbsKernel (β (t + 1)) c) (annealedSinkhornFactors c p q β (t + 1)).b)) =
          (fun t ↦ rowMarginals (annealedSinkhornPlan c p q β (t + 1))) := by
        ext t i; rw [annealedSinkhornPlan_def]
      rw [hrow]
      exact (annealedSinkhorn_rowMarginals_tendsto_of_alpha_zero c hp hq hβ hα_zero).comp
        (tendsto_add_atTop_nat 1))
    (by
      have hcol : ∀ t, colMarginals (diagScale (annealedSinkhornFactors c p q β (t + 1)).a
          (gibbsKernel (β (t + 1)) c) (annealedSinkhornFactors c p q β (t + 1)).b) = q := fun t ↦
        (annealedSinkhornPlan_def c p q β (t + 1)).symm ▸ funext ((inRowFreePolytope_def q _).mp
          (annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le)
            (by omega : 1 ≤ t + 1))).2
      simp_rw [hcol]; exact tendsto_const_nhds)
  refine hstab.2.2.1 (fun k ↦ φ k - 1) πInf (tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hφ) (N + 1)
    exact ⟨K, fun k hk ↦ by have := hK k hk; omega⟩) ?_
  refine hlim.congr' ?_
  filter_upwards [hφ.eventually (eventually_ge_atTop 1)] with k hk
  rw [← annealedSinkhornPlan_def, Nat.sub_add_cancel hk]

/-- Universal "if and only if" characterization in `thm:AS-qualitative` (`main.tex:80, 177`). -/
theorem thm_AS_qualitative_iff_universal {β : ℕ → ℝ} (hβ : IsConcaveSchedule β) :
    (∀ (m n : ℕ) (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ),
      InOpenSimplex p → InOpenSimplex q → ∀ (φ : ℕ → ℕ) (πInf : Matrix (Fin m) (Fin n) ℝ),
        Tendsto φ atTop atTop →
        Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf) →
        InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q) ↔
    Tendsto β atTop atTop ∧ Tendsto (scheduleDiff β) atTop (𝓝 0) := by
  refine ⟨fun hall ↦ ?_, fun ⟨hβ_top, hα_zero⟩ m n c p q hp hq φ πInf hφ hlim ↦
    thm_AS_qualitative_ot c hp hq hβ hβ_top hα_zero hφ hlim⟩
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  obtain ⟨αInf, hαInf_nn, hα_lim⟩ := hβ.exists_alpha_lim
  have hα_zero : αInf = 0 := by
    rcases hαInf_nn.eq_or_lt with h0 | hα_pos
    · exact h0.symm
    · exfalso
      let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i.val = 0 then 0 else 1
      obtain ⟨φ, πInf, hφ_m, -, hφ_lim⟩ := annealedSinkhornPlan_exists_subseq c β hp hp
      obtain ⟨hπ_tp, -⟩ := hall 2 2 c p p hp hp φ πInf hφ_m.tendsto_atTop hφ_lim
      have hrel := (thm_AS_qualitative_relaxed c hp hp hβ hα_pos hα_lim
        hφ_m.tendsto_atTop hφ_lim).2
      have hrow : rowMarginals πInf = p := funext fun i ↦ (rowMarginals_apply πInf i).trans
        (((Matrix.hasMarginals_def _ _ _).mp ((inTransportPolytope_def _ _ _).mp hπ_tp).2).1 i)
      have hval : matInner c πInf + αInf⁻¹ * klVec (rowMarginals πInf) p = 1 / 2 := by
        rw [hrow, (klVec_eq_zero_iff (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).mpr rfl]
        have hr1 : πInf 1 0 + πInf 1 1 = 1 / 2 := by
          simpa [rowMarginals_apply, Fin.sum_univ_two, p] using congrFun hrow 1
        simp [matInner_def, Fin.sum_univ_two, c]; linarith
      let u := Real.exp αInf; have hu : 0 < u := Real.exp_pos αInf
      let r := u / (1 + u); have h1u : 0 < 1 + u := by linarith
      have h1r_eq : 1 - r = 1 / (1 + u) := by dsimp [r]; field_simp [h1u.ne']; ring
      let πT : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i _ ↦ (if i.val = 0 then r else 1 - r) * (1 / 2)
      have hπT_rf : InRowFreePolytope p πT := (inRowFreePolytope_def _ _).mpr
        ⟨fun i _ ↦ by
          simp only [πT, Matrix.of_apply]; split_ifs
          · positivity
          · rw [h1r_eq]; positivity,
         fun j ↦ by simp [colMarginals_apply, πT, p]; ring⟩
      have hval_T : matInner c πT + αInf⁻¹ * klVec (rowMarginals πT) p =
          1 + αInf⁻¹ * Real.log (2 / (1 + u)) := by
        have hmT : matInner c πT = 1 - r := by simp [matInner_def, c, πT]; ring
        have hklT : klVec (rowMarginals πT) p = r * αInf + Real.log (2 / (1 + u)) := by
          rw [klVec_def, Fin.sum_univ_two,
            show rowMarginals πT 0 = r from by simp [rowMarginals_apply, πT]; ring,
            show rowMarginals πT 1 = 1 - r from by simp [rowMarginals_apply, πT]; ring,
            show r / p 0 = u * (2 / (1 + u)) from by dsimp [r, p]; field_simp [h1u.ne'],
            show (1 - r) / p 1 = 2 / (1 + u) from by rw [h1r_eq]; dsimp [p]; field_simp [h1u.ne'],
            Real.log_mul hu.ne' (div_pos (by norm_num) h1u).ne',
            show Real.log u = αInf from Real.log_exp αInf]; dsimp [p]; ring
        rw [hmT, hklT, mul_add, mul_left_comm αInf⁻¹ r αInf, inv_mul_cancel₀ hα_pos.ne',
          mul_one]; ring
      have hlog_lt : Real.log (2 / (1 + u)) < -(αInf / 2) := by
        rw [Real.log_lt_iff_lt_exp (div_pos (by norm_num) h1u), div_lt_iff₀ h1u]
        let x := Real.exp (αInf / 2); have hxp : 0 < x := Real.exp_pos _
        have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (half_pos hα_pos)
        rw [Real.exp_neg, show u = x * x from by dsimp [u, x]; rw [← Real.exp_add]; congr 1; ring]
        have hid : x⁻¹ * (1 + x * x) - 2 = (x - 1) ^ 2 / x := by field_simp [hxp.ne']; ring
        linarith [hid ▸ div_pos (sq_pos_of_pos (by linarith : 0 < x - 1)) hxp]
      have hcan : αInf⁻¹ * -(αInf / 2) = -(1 / 2) := by field_simp [hα_pos.ne']
      linarith [hrel πT hπT_rf, mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr hα_pos)]
  have hβ_top : Tendsto β atTop atTop := by
    rcases hβ.dichotomy with ⟨βInf, hβInf, hβ_lim⟩ | htop
    · exfalso
      let c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
      obtain ⟨φ, πInf, hφ_m, -, hφ_lim⟩ := annealedSinkhornPlan_exists_subseq c β hp hp
      obtain ⟨hπ_tp, hπ_ot⟩ := hall 2 2 c p p hp hp φ πInf hφ_m.tendsto_atTop hφ_lim
      obtain ⟨-, hπ_eot, -, -⟩ :=
        thm_AS_qualitative_eot c hp hp hβ hβInf hβ_lim hφ_m.tendsto_atTop hφ_lim
      have hot0 : otVal c p p = 0 := by
        let πI : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
        have hπI_tp : InTransportPolytope p p πI := (inTransportPolytope_def _ _ _).mpr
          ⟨fun i j ↦ by dsimp only [πI]; rw [Matrix.of_apply]; split_ifs <;> norm_num,
           (Matrix.hasMarginals_def _ _ _).mpr
             ⟨fun i ↦ by fin_cases i <;> simp [πI, p],
              fun j ↦ by fin_cases j <;> simp [πI, p]⟩⟩
        refine le_antisymm ((otVal_le_matInner c hπI_tp).trans_eq
          (by simp [matInner_def, c, πI]))
          ((otVal_def c p p).symm ▸ Real.sInf_nonneg fun _ ⟨γ, hγ, h⟩ ↦ h ▸
            (matInner_def _ _).symm ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg (by simp only [c, Matrix.of_apply]; split_ifs <;> norm_num)
                (((inTransportPolytope_def _ _ _).mp hγ).1 i j))
      have hπ01 : πInf 0 1 = 0 := by
        have h0 := hπ_ot.trans hot0; simp [matInner_def, Fin.sum_univ_two, c] at h0
        linarith [((inTransportPolytope_def _ _ _).mp hπ_tp).1 0 1,
          ((inTransportPolytope_def _ _ _).mp hπ_tp).1 1 0]
      let s := (Real.sqrt (2 * (1 + Real.exp (-βInf))))⁻¹
      have hdp : 0 < 2 * (1 + Real.exp (-βInf)) := by positivity
      have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hdp)
      let πg := diagScale (fun _ : Fin 2 ↦ s) (gibbsKernel βInf c) (fun _ : Fin 2 ↦ s)
      have hπg : ∀ i j : Fin 2, πg i j = s * (if i = j then 1 else Real.exp (-βInf)) * s :=
        fun i j ↦ by simp only [πg, diagScale_apply, gibbsKernel_apply, c, Matrix.of_apply]
                     split_ifs <;> simp
      have hsum_eq : s * 1 * s + s * Real.exp (-βInf) * s = 1 / 2 := by
        rw [show s * 1 * s + s * Real.exp (-βInf) * s = (s * s) * (1 + Real.exp (-βInf)) by ring,
          show s * s = (2 * (1 + Real.exp (-βInf)))⁻¹ from by
            dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt hdp.le]]
        field_simp [(show 0 < 1 + Real.exp (-βInf) by positivity).ne']
      have hrg : rowMarginals πg = p := funext fun i ↦ by
        fin_cases i <;> simp [rowMarginals_apply, hπg, p] <;> linarith
      have hcg : colMarginals πg = p := funext fun j ↦ by
        fin_cases j <;> simp [colMarginals_apply, hπg, p] <;> linarith
      have huniq := (diagScale_gibbs_isMinOn_eotObj c hβInf
        (a := fun _ : Fin 2 ↦ s) (b := fun _ : Fin 2 ↦ s) (fun _ ↦ hs) (fun _ ↦ hs)).2.2.1
      change ∀ γ, InTransportPolytope (rowMarginals πg) (colMarginals πg) γ →
        (eotObj c βInf γ = eotVal c (rowMarginals πg) (colMarginals πg) βInf ↔ γ = πg) at huniq
      rw [hrg, hcg] at huniq
      have hpos01 : 0 < πg 0 1 := by
        rw [hπg]; simp only [Fin.isValue, zero_ne_one, ↓reduceIte]; positivity
      linarith [hπ01 ▸ congrFun (congrFun ((huniq πInf hπ_tp).mp hπ_eot) 0) 1]
    · exact htop
  exact ⟨hβ_top, hα_zero ▸ hα_lim⟩

/-- Counterexample to the literal fixed-cost "only if" reading of `thm:AS-qualitative`
(`main.tex:177`): for `c = 0` and constant `β_t = 1`, `π_t → π_∞` is an OT plan. -/
theorem not_only_if_fixed_cost_thm_AS_qualitative :
    ∃ (m n : ℕ) (c : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ)
      (β : ℕ → ℝ) (πInf : Matrix (Fin m) (Fin n) ℝ),
      InOpenSimplex p ∧ InOpenSimplex q ∧ IsConcaveSchedule β ∧
      Tendsto (annealedSinkhornPlan c p q β) atTop (𝓝 πInf) ∧
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q ∧ ¬ Tendsto β atTop atTop := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let c : Matrix (Fin 2) (Fin 2) ℝ := 0; let β : ℕ → ℝ := fun _ ↦ 1
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hβ : IsConcaveSchedule β := (isConcaveSchedule_def β).mpr
    ⟨fun _ ↦ zero_lt_one, monotone_const, fun _ _ ↦ by simp [scheduleDiff_def, β]⟩
  obtain ⟨φ, πInf, hφ_m, -, hφ_lim⟩ := annealedSinkhornPlan_exists_subseq c β hp hp
  obtain ⟨hπ_tp, -, -, hfull⟩ := thm_AS_qualitative_eot c hp hp hβ zero_lt_one
    tendsto_const_nhds hφ_m.tendsto_atTop hφ_lim
  have hot : matInner c πInf = otVal c p p := by
    have h0 : ∀ γ : Matrix (Fin 2) (Fin 2) ℝ, matInner c γ = 0 := fun _ ↦ by simp [matInner_def, c]
    rw [h0 πInf, otVal_def, show { r : ℝ | ∃ π, InTransportPolytope p p π ∧ r = matInner c π } =
      {0} from Set.ext fun r ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h0]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨πInf, hπ_tp, hr⟩⟩, csInf_singleton]
  refine ⟨2, 2, c, p, p, β, πInf, hp, hp, hβ, hfull, hπ_tp, hot, fun htop ↦ ?_⟩
  obtain ⟨t, ht⟩ := (tendsto_atTop_atTop.mp htop) 2; have := ht t le_rfl; dsimp only [β] at this
  linarith

/-! ### Section 2.3 quantitative error decomposition and polynomial schedule rates -/

private lemma sqrt_two_sum3_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    Real.sqrt (2 * (a + b + d)) ≤ 3 * Real.sqrt a + 3 * Real.sqrt b + 3 * Real.sqrt d :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    have h1 := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    have h2 := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg d)
    have h3 := mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg d)
    have hexp : (3 * Real.sqrt a + 3 * Real.sqrt b + 3 * Real.sqrt d) ^ 2 =
        9 * (Real.sqrt a) ^ 2 + 9 * (Real.sqrt b) ^ 2 + 9 * (Real.sqrt d) ^ 2 +
        18 * (Real.sqrt a * Real.sqrt b) + 18 * (Real.sqrt a * Real.sqrt d) +
        18 * (Real.sqrt b * Real.sqrt d) := by ring
    rw [hexp, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hd]; linarith⟩

/-- Marginal `ℓ₁` error decomposition (`eq:error-decomp-discussion`, `main.tex:345`). -/
theorem annealedSinkhorn_marginal_l1_decomp {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hc : ∀ i j, 0 ≤ c i j) (hβ : IsConcaveSchedule β)
    {πstar : Matrix (Fin m) (Fin n) ℝ} (hπstar : InTransportPolytope p q πstar)
    {t : ℕ} (ht : 1 ≤ t) :
    l1NormVec (fun i ↦ rowMarginals (annealedSinkhornPlan c p q β t) i - p i) ≤
      3 * Real.sqrt (scheduleDiff β t *
          |matInner c πstar - matInner c (annealedSinkhornPlan c p q β t)|) +
        3 * Real.sqrt (|(β t - β 0) / (t : ℝ) - scheduleDiff β t| * |matInner c πstar|) +
        3 * Real.sqrt (klMat πstar (annealedSinkhornPlan c p q β 0) / (t : ℝ)) := by
  have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have homd := omdStepObj_annealedSinkhorn_le_pos (c := c) β hp hq hc
    ((isConcaveSchedule_def β).mp hβ).2.2 ht hπstar.inRowFreePolytope
  have hkl_star : klVec (rowMarginals πstar) p = 0 := (klVec_eq_zero_iff (fun i ↦
    (rowMarginals_apply _ i).symm ▸ Finset.sum_nonneg fun j _ ↦
      ((inTransportPolytope_def _ _ _).mp hπstar).1 i j) hp').mpr (funext fun i ↦
        (rowMarginals_apply πstar i).trans
          (((Matrix.hasMarginals_def _ _ _).mp ((inTransportPolytope_def _ _ _).mp hπstar).2).1 i))
  let a := scheduleDiff β t * |matInner c πstar - matInner c (annealedSinkhornPlan c p q β t)|
  let b := |(β t - β 0) / (t : ℝ) - scheduleDiff β t| * |matInner c πstar|
  let d := klMat πstar (annealedSinkhornPlan c p q β 0) / (t : ℝ)
  have hkl_le : klVec (rowMarginals (annealedSinkhornPlan c p q β t)) p ≤ a + b + d := by
    rw [hkl_star, zero_add] at homd
    have h1 := mul_le_mul_of_nonneg_left
      (le_abs_self (matInner c πstar - matInner c (annealedSinkhornPlan c p q β t)))
      (hβ.scheduleDiff_nonneg t)
    have h2 : ((β t - β 0) / (t : ℝ) - scheduleDiff β t) * matInner c πstar ≤ b :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    dsimp only [a, d] at h1 ⊢; linarith
  exact (l1NormVec_sub_le_sqrt_two_mul_klVec ((annealedSinkhornPlan_inRowFreePolytope c β hp'
    (fun j ↦ (hq' j).le) ht).rowMarginals_inSimplex hq.inSimplex) hp).trans
    ((Real.sqrt_le_sqrt (by linarith : 2 * klVec (rowMarginals
      (annealedSinkhornPlan c p q β t)) p ≤ 2 * (a + b + d))).trans
      (sqrt_two_sum3_le (mul_nonneg (hβ.scheduleDiff_nonneg t) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg
          (klMat_nonneg ((inTransportPolytope_def _ _ _).mp hπstar).1
            (annealedSinkhornPlan_pos c β hp' hq' 0)) (Nat.cast_nonneg t))))

private lemma rpow_mvt_diff {κ x : ℝ} (hx : 0 < x) :
    ∃ c ∈ Set.Ioo x (x + 1), (x + 1) ^ κ - x ^ κ = κ * c ^ (κ - 1) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ κ)
    (fun y : ℝ ↦ κ * y ^ (κ - 1)) (by linarith : x < x + 1)
    (fun y hy ↦ (Real.continuousAt_rpow_const y κ
      (Or.inl (lt_of_lt_of_le hx hy.1).ne')).continuousWithinAt)
    (fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hx hy.1).ne'))
  exact ⟨c, hc, by rw [show x + 1 - x = 1 from by ring, div_one] at hslope; exact hslope.symm⟩

/-- Polynomial annealing schedule `β_t = (1 + t)^κ` (`κ ∈ (0, 1)`) is a concave schedule. -/
theorem polySchedule_isConcaveSchedule {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    IsConcaveSchedule (fun t : ℕ ↦ (1 + (t : ℝ)) ^ κ) := by
  refine (isConcaveSchedule_def _).mpr ⟨fun t ↦ Real.rpow_pos_of_pos (by positivity) κ,
    fun a b hab ↦ Real.rpow_le_rpow (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hab]) hκ.1.le, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [scheduleDiff_succ, scheduleDiff_def,
    show 1 + ((t - 1 : ℕ) : ℝ) = (t : ℝ) from by rw [Nat.cast_sub ht, Nat.cast_one]; ring,
    show 1 + ((t + 1 : ℕ) : ℝ) = ((t : ℝ) + 1) + 1 from by rw [Nat.cast_add, Nat.cast_one]; ring,
    show 1 + (t : ℝ) = (t : ℝ) + 1 from add_comm _ _]
  obtain ⟨c₁, hc₁, h1⟩ := rpow_mvt_diff (κ := κ) ht_pos
  obtain ⟨c₂, hc₂, h2⟩ := rpow_mvt_diff (κ := κ) (by linarith : (0 : ℝ) < (t : ℝ) + 1)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (lt_trans ht_pos hc₁.1)
    (le_trans hc₁.2.le hc₂.1.le) (by linarith [hκ.2])) hκ.1.le

/-- Polynomial annealing schedule `β_t = (1 + t)^κ` diverges to `+∞` for `κ > 0`. -/
theorem polySchedule_tendsto_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℕ ↦ (1 + (t : ℝ)) ^ κ) atTop atTop :=
  (tendsto_rpow_atTop hκ).comp (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)

private lemma polySchedule_diff_le {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} (ht : 1 ≤ t) :
    scheduleDiff (fun s : ℕ ↦ (1 + (s : ℝ)) ^ κ) t ≤ (t : ℝ) ^ (κ - 1) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [scheduleDiff_def,
    show 1 + ((t - 1 : ℕ) : ℝ) = (t : ℝ) from by rw [Nat.cast_sub ht, Nat.cast_one]; ring,
    show 1 + (t : ℝ) = (t : ℝ) + 1 from add_comm _ _]
  obtain ⟨c₁, hc₁, h1⟩ := rpow_mvt_diff (κ := κ) ht_pos; rw [h1]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos hc₁.1.le
    (by linarith [hκ.2])) hκ.1.le).trans
    ((mul_le_mul_of_nonneg_right hκ.2.le (Real.rpow_nonneg ht_pos.le _)).trans_eq (one_mul _))

/-- Increment sequence of `β_t = (1 + t)^κ` (`κ ∈ (0, 1)`) converges to `0`. -/
theorem polySchedule_scheduleDiff_tendsto_zero {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (scheduleDiff (fun t : ℕ ↦ (1 + (t : ℝ)) ^ κ)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((tendsto_rpow_neg_atTop (by linarith [hκ.2] : 0 < 1 - κ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun _ ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring)
    (Eventually.of_forall fun t ↦ (polySchedule_isConcaveSchedule hκ).scheduleDiff_nonneg t)
    (eventually_atTop.mpr ⟨1, fun _ ht ↦ polySchedule_diff_le hκ ht⟩)

/-- Non-vacuity witness: there exists a concave schedule satisfying `β_t → +∞` and `α_t → 0`. -/
theorem exists_concaveSchedule_ot_convergent :
    ∃ β : ℕ → ℝ, IsConcaveSchedule β ∧ Tendsto β atTop atTop ∧
      Tendsto (scheduleDiff β) atTop (𝓝 0) :=
  ⟨fun t ↦ (1 + (t : ℝ)) ^ ((1 : ℝ) / 2), polySchedule_isConcaveSchedule ⟨by norm_num, by norm_num⟩,
    polySchedule_tendsto_atTop (by norm_num),
    polySchedule_scheduleDiff_tendsto_zero ⟨by norm_num, by norm_num⟩⟩

/-- Quantitative suboptimality rate for polynomial annealing schedules `β_t = (1 + t)^κ`
(`κ ∈ (0, 1)`) from Section 2.3 (`main.tex:347-353`). -/
theorem annealedSinkhorn_poly_schedule_rate {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    let β : ℕ → ℝ := fun t ↦ (1 + (t : ℝ)) ^ κ
    IsConcaveSchedule β ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      matInner c (projectTransportPlan p q (annealedSinkhornPlan c p q β t)) - otVal c p q ≤
        C * ((t : ℝ) ^ (-κ) + (t : ℝ) ^ ((κ - 1) / 2) + (t : ℝ) ^ (-(1 : ℝ) / 2)) := by
  intro β; have := hp.neZero; have := hq.neZero
  have hp' := ((inOpenSimplex_def p).mp hp).1; have hq' := ((inOpenSimplex_def q).mp hq).1
  have hβ : IsConcaveSchedule β := polySchedule_isConcaveSchedule hκ
  refine ⟨hβ, ?_⟩
  obtain ⟨cMin, hcS_nn, hcS_osc, -⟩ := exists_nonneg_costShift c
  let cS : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ c i j + (-cMin)
  obtain ⟨πstar, hπstar_in, -, -⟩ := exists_isMinOn_otVal c hp.inSimplex hq.inSimplex
  have hmb : ∀ γ, InMatSimplex γ → 0 ≤ matInner cS γ ∧ matInner cS γ ≤ oscNorm c := fun γ hγ ↦
    let ⟨hγ0, hγs⟩ := (inMatSimplex_def γ).mp hγ
    ⟨(matInner_def _ _).symm ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hcS_nn i j) (hγ0 i j), (matInner_def _ _).symm ▸ (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcS_osc i j) (hγ0 i j)).trans_eq
      (by simp only [← Finset.mul_sum, hγs, mul_one])⟩
  let K₀ := klMat πstar (annealedSinkhornPlan cS p q β 0)
  have hK₀_nn : 0 ≤ K₀ := klMat_nonneg ((inTransportPolytope_def _ _ _).mp hπstar_in).1
    (annealedSinkhornPlan_pos cS β hp' hq' 0)
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) * (n : ℝ)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m))
    (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)))
  have hosc_nn : 0 ≤ oscNorm c := oscNorm_nonneg c
  let C := Real.log ((m : ℝ) * (n : ℝ)) +
    32 * oscNorm c * Real.sqrt (oscNorm c) + 12 * oscNorm c * Real.sqrt K₀
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hπt_rf := annealedSinkhornPlan_inRowFreePolytope c β hp' (fun j ↦ (hq' j).le) ht
  have hf_nn := annealedSinkhornFactors_nonneg c β (fun i ↦ (hp' i).le) (fun j ↦ (hq' j).le) t
  have halt := lem_altschuler c hp.inSimplex hq.inSimplex (hπt_rf.inMatSimplex hq.inSimplex)
    (((isConcaveSchedule_def β).mp hβ).1 t) hf_nn.1 hf_nn.2 (annealedSinkhornPlan_def c p q β t)
  rw [show l1NormVec (fun j ↦ colMarginals (annealedSinkhornPlan c p q β t) j - q j) = 0 from
    (l1NormVec_def _).symm ▸ Finset.sum_eq_zero fun j _ ↦ by
      rw [((inRowFreePolytope_def q _).mp hπt_rf).2 j, sub_self, abs_zero], add_zero] at halt
  have hdecomp := annealedSinkhorn_marginal_l1_decomp cS hp hq hcS_nn hβ hπstar_in ht
  rw [annealedSinkhornPlan_cost_shift c p q β (-cMin) ht] at hdecomp
  have hces : |(β t - β 0) / (t : ℝ) - scheduleDiff β t| ≤ 2 * (t : ℝ) ^ (κ - 1) := by
    have hge_α : scheduleDiff β t ≤ (β t - β 0) / (t : ℝ) := (le_div_iff₀ ht_pos).mpr <| by
      rw [← sum_Icc_scheduleDiff_eq]
      have hle : ∀ k ∈ Finset.Icc 1 t, scheduleDiff β t ≤ scheduleDiff β k := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hm := hβ.antitone_diff_succ (Nat.sub_le_sub_right hk.2 1)
        dsimp only at hm; rwa [Nat.sub_add_cancel hk.1, Nat.sub_add_cancel ht] at hm
      simpa [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum hle
    have hβt : β t ≤ 2 * (t : ℝ) ^ κ := (Real.rpow_le_rpow (by positivity) (by linarith)
      hκ.1.le).trans ((Real.mul_rpow (by norm_num) ht_pos.le).trans_le (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ.2.le).trans_eq (Real.rpow_one 2))
      (Real.rpow_nonneg ht_pos.le _)))
    have hβ0 : β 0 = 1 := by simp [β]
    have hdiv : (β t - β 0) / (t : ℝ) ≤ 2 * (t : ℝ) ^ (κ - 1) := by
      rw [← show (t : ℝ) ^ κ / (t : ℝ) = (t : ℝ) ^ (κ - 1) from by
        rw [Real.rpow_sub ht_pos, Real.rpow_one], ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr hge_α)]; linarith [hβ.scheduleDiff_nonneg t]
  have hmb_s := hmb πstar (hπstar_in.inRowFreePolytope.inMatSimplex hq.inSimplex)
  have hmb_t := hmb _ (hπt_rf.inMatSimplex hq.inSimplex)
  have hsq1 : Real.sqrt ((t : ℝ) ^ (κ - 1)) = (t : ℝ) ^ ((κ - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hsqi : Real.sqrt (K₀ / (t : ℝ)) = Real.sqrt K₀ * (t : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_div hK₀_nn, div_eq_mul_inv, Real.sqrt_eq_rpow (t : ℝ), ← Real.rpow_neg ht_pos.le]
    congr 2; ring
  have ht1 := (Real.sqrt_le_sqrt (mul_le_mul (polySchedule_diff_le hκ ht)
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |matInner cS πstar -
      matInner cS (annealedSinkhornPlan c p q β t)| ≤ oscNorm c) (abs_nonneg _)
    (Real.rpow_nonneg ht_pos.le _))).trans_eq
    (by rw [Real.sqrt_mul (Real.rpow_nonneg ht_pos.le _), hsq1, mul_comm])
  have ht2 := (Real.sqrt_le_sqrt (mul_le_mul hces
    (by rw [abs_of_nonneg hmb_s.1]; exact hmb_s.2 : |matInner cS πstar| ≤ oscNorm c)
    (abs_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg ht_pos.le _)))).trans
    (show Real.sqrt (2 * (t : ℝ) ^ (κ - 1) * oscNorm c) ≤
      (3 / 2 : ℝ) * Real.sqrt (oscNorm c) * (t : ℝ) ^ ((κ - 1) / 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsq1, mul_assoc,
        mul_comm ((t : ℝ) ^ ((κ - 1) / 2)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht_pos.le _))
  have hl1_le : l1NormVec (fun i ↦ rowMarginals (annealedSinkhornPlan c p q β t) i - p i) ≤
      8 * Real.sqrt (oscNorm c) * (t : ℝ) ^ ((κ - 1) / 2) +
        3 * Real.sqrt K₀ * (t : ℝ) ^ (-(1 : ℝ) / 2) := by
    dsimp only [K₀] at hsqi ⊢
    linarith [mul_nonneg (Real.sqrt_nonneg (oscNorm c)) (Real.rpow_nonneg ht_pos.le ((κ - 1) / 2))]
  have h1 := mul_le_mul_of_nonneg_right (show (β t)⁻¹ ≤ (t : ℝ) ^ (-κ) from by
    rw [Real.rpow_neg ht_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos κ)
      (Real.rpow_le_rpow ht_pos.le (by linarith) hκ.1.le)) hlog_nn
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl1_le (by norm_num : (0 : ℝ) ≤ 4)) hosc_nn
  have hc1 : 0 ≤ 32 * oscNorm c * Real.sqrt (oscNorm c) := by positivity
  have hc2 : 0 ≤ 12 * oscNorm c * Real.sqrt K₀ := by positivity
  linarith [mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith :
      Real.log ((m : ℝ) * (n : ℝ)) ≤ C) (Real.rpow_nonneg ht_pos.le (-κ)),
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith :
      32 * oscNorm c * Real.sqrt (oscNorm c) ≤ C) (Real.rpow_nonneg ht_pos.le ((κ - 1) / 2)),
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith :
      12 * oscNorm c * Real.sqrt K₀ ≤ C) (Real.rpow_nonneg ht_pos.le (-(1 : ℝ) / 2))]

/-- Specialization of `annealedSinkhorn_poly_schedule_rate` to `κ = 1 / 3` (`main.tex:353`),
yielding an `O(t^{-1/3})` suboptimality bound. -/
theorem annealedSinkhorn_poly_schedule_rate_one_third {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q) :
    let β : ℕ → ℝ := fun t ↦ (1 + (t : ℝ)) ^ ((1 : ℝ) / 3)
    IsConcaveSchedule β ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      matInner c (projectTransportPlan p q (annealedSinkhornPlan c p q β t)) - otVal c p q ≤
        C * (t : ℝ) ^ (-(1 : ℝ) / 3) := by
  obtain ⟨hβ, C, hC_nn, hbound⟩ := annealedSinkhorn_poly_schedule_rate c hp hq
    (κ := (1 : ℝ) / 3) ⟨by norm_num, by norm_num⟩
  refine ⟨hβ, 3 * C, by linarith, fun t ht ↦ ?_⟩
  have hbt := hbound t ht
  rw [show -((1 : ℝ) / 3) = -(1 : ℝ) / 3 from by ring,
    show ((1 : ℝ) / 3 - 1) / 2 = -(1 : ℝ) / 3 from by ring] at hbt
  have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast ht : (1 : ℝ) ≤ t) (by norm_num : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 3)) hC_nn
  linarith

/-- Unified statement of `thm:AS-qualitative` (`main.tex:171-191`): for any concave annealing
schedule `(β_t)`, every accumulation point `π_∞` of Annealed Sinkhorn solves one of the three
limiting variational problems (`EOT_{β_∞}(p, q)`, `OT(p, q)`, or
`⟨c, π⟩ + α_∞⁻¹ KL(π 1 | p)` over `Γ(*, q)`). -/
theorem thm_AS_qualitative {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
    {p : Fin m → ℝ} {q : Fin n → ℝ} {β : ℕ → ℝ} (hp : InOpenSimplex p) (hq : InOpenSimplex q)
    (hβ : IsConcaveSchedule β) {φ : ℕ → ℕ} {πInf : Matrix (Fin m) (Fin n) ℝ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun k ↦ annealedSinkhornPlan c p q β (φ k)) atTop (𝓝 πInf)) :
    (∃ βInf : ℝ, 0 < βInf ∧ Tendsto β atTop (𝓝 βInf) ∧ InTransportPolytope p q πInf ∧
      eotObj c βInf πInf = eotVal c p q βInf ∧
      (∀ γ, InTransportPolytope p q γ → eotObj c βInf πInf ≤ eotObj c βInf γ) ∧
      Tendsto (annealedSinkhornPlan c p q β) atTop (𝓝 πInf)) ∨
    (Tendsto β atTop atTop ∧ Tendsto (scheduleDiff β) atTop (𝓝 0) ∧
      InTransportPolytope p q πInf ∧ matInner c πInf = otVal c p q) ∨
    (∃ αInf : ℝ, 0 < αInf ∧ Tendsto β atTop atTop ∧ Tendsto (scheduleDiff β) atTop (𝓝 αInf) ∧
      InRowFreePolytope q πInf ∧
      ∀ π, InRowFreePolytope q π →
        matInner c πInf + αInf⁻¹ * klVec (rowMarginals πInf) p ≤
          matInner c π + αInf⁻¹ * klVec (rowMarginals π) p) := by
  rcases hβ.dichotomy with ⟨βInf, hβInf, hβ_lim⟩ | hβ_top
  · exact Or.inl ⟨βInf, hβInf, hβ_lim, thm_AS_qualitative_eot c hp hq hβ hβInf hβ_lim hφ hlim⟩
  · obtain ⟨αInf, hαInf_nn, hα_lim⟩ := hβ.exists_alpha_lim
    rcases hαInf_nn.eq_or_lt with rfl | hα_pos
    · exact Or.inr (Or.inl ⟨hβ_top, hα_lim,
        thm_AS_qualitative_ot c hp hq hβ hβ_top hα_lim hφ hlim⟩)
    · have hrel := thm_AS_qualitative_relaxed c hp hq hβ hα_pos hα_lim hφ hlim
      exact Or.inr (Or.inr ⟨αInf, hα_pos, hβ_top, hα_lim, hrel.1, hrel.2⟩)

/-- Joint non-vacuity witness for all three regimes of `thm_AS_qualitative` and
`annealedSinkhorn_poly_schedule_rate` on a non-degenerate `2 × 2` problem. -/
theorem thm_AS_qualitative_nonvacuity :
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 4]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let β₁ : ℕ → ℝ := fun t ↦ 2 - (1 / 2 : ℝ) ^ t
    let β₂ : ℕ → ℝ := fun t ↦ (1 + (t : ℝ)) ^ (1 / 2 : ℝ)
    let β₃ : ℕ → ℝ := fun t ↦ 1 + (t : ℝ)
    c 0 0 ≠ c 1 1 ∧ InOpenSimplex p ∧ InOpenSimplex q ∧
      (IsConcaveSchedule β₁ ∧ Tendsto β₁ atTop (𝓝 2)) ∧
      (IsConcaveSchedule β₂ ∧ Tendsto β₂ atTop atTop ∧
        Tendsto (scheduleDiff β₂) atTop (𝓝 0)) ∧
      (IsConcaveSchedule β₃ ∧ Tendsto β₃ atTop atTop ∧
        Tendsto (scheduleDiff β₃) atTop (𝓝 1)) := by
  intro c p q β₁ β₂ β₃
  have hcne : c 0 0 ≠ c 1 1 := by simp [c]
  have hp : InOpenSimplex p := (inOpenSimplex_def p).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : InOpenSimplex q := (inOpenSimplex_def q).mpr
    ⟨fun j ↦ by fin_cases j <;> norm_num [q], by simp [Fin.sum_univ_two, q]; norm_num⟩
  have hβ₁ : IsConcaveSchedule β₁ := (isConcaveSchedule_def β₁).mpr
    ⟨fun t ↦ by
      have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [β₁]; linarith,
     fun a b hab ↦ by
      have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
      dsimp only [β₁]; linarith,
     fun t ht ↦ by
      cases t with
      | zero => omega
      | succ s =>
        simp only [scheduleDiff_succ, β₁, pow_succ]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
        linarith⟩
  have hβ₁_lim : Tendsto β₁ atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  have hβ₃ : IsConcaveSchedule β₃ := (isConcaveSchedule_def β₃).mpr
    ⟨fun t ↦ by dsimp only [β₃]; positivity,
     fun a b hab ↦ by dsimp only [β₃]; linarith [Nat.cast_le (α := ℝ).mpr hab],
     fun t ht ↦ by
      simp only [scheduleDiff_succ, scheduleDiff_def, β₃, Nat.cast_sub ht,
        Nat.cast_add, Nat.cast_one]
      norm_num⟩
  have hβ₃_top : Tendsto β₃ atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  have hβ₃_diff : Tendsto (scheduleDiff β₃) atTop (𝓝 1) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
    simp only [scheduleDiff_def, β₃, Nat.cast_sub ht, Nat.cast_one]; ring
  refine ⟨hcne, hp, hq, ⟨hβ₁, hβ₁_lim⟩, ?_, ⟨hβ₃, hβ₃_top, hβ₃_diff⟩⟩
  have hκ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨polySchedule_isConcaveSchedule hκ, polySchedule_tendsto_atTop hκ.1,
    polySchedule_scheduleDiff_tendsto_zero hκ⟩

end Papers.arxiv_2408_11620
