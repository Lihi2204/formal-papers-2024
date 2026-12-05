module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2406_16787.StaticSIS

import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import PaperLib.Analysis.ODE.ComplexCare
import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.LinearAlgebra.Matrix.Substochastic
import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Static SIS CTMC Persistence Bounds and Epidemic Threshold Dynamics

Formalization of the exact $2^N$-state CTMC persistence upper bound (Eq. (5)), its irreducible
non-symmetric counterexample, and the static linear epidemic threshold characterizations from
Section `\label{sec:SIS_static}` of `manuscript_final.tex`
(`arXiv:2406.16787v3`).

## Main declarations

* `isMarkovGenerator_sisGenerator`, `ctmc_persistence_upper_bound`: Markov generator property of
  the exact CTMC SIS rate kernel and Eq. (5) under symmetry of `A`.
* `ctmc_persistence_upper_bound_counterexample_irreducible`: counterexample showing that dropping
  `A.IsSymm` violates Eq. (5) even when `A` is nonnegative and irreducible (`perronRoot A > 0`).
* `perronRoot_smul_of_nonneg`, `spectralBound_staticLinMatrix`,
  `zero_lt_spectralBound_staticLinMatrix_iff`,
  `zero_lt_spectralBound_staticLinMatrix_iff_gt_threshold`: static spectral bound and epidemic
  threshold equivalences (Sec. 2.1, Eq. (6)).
* `staticLinearSISSol_tendsto_zero_iff_spectralBound_lt_zero`,
  `exists_staticLinearSISSol_norm_tendsto_atTop_of_spectralBound_pos`: subcritical asymptotic
  extinction and supercritical exponential growth of static linearized SIS solutions.

## Formalization notes

See `Papers/arxiv_2406_16787/README.md` (`## Formalization Notes`) for the compiled-source
statement discrepancy on Eq. (5) (missing symmetry hypothesis).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2406_16787

section CTMCAndStaticThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conservative rate matrix of `sisGenerator A beta mu` is a Markov generator when
`A` is entrywise nonnegative and `0 ≤ beta`, `0 ≤ mu`. -/
theorem isMarkovGenerator_sisGenerator {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) :
    (ProbabilityTheory.jumpRateMatrix (sisGenerator A beta mu)).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff (sisGenerator A beta mu)).mpr
    (hasNonnegOffDiag_sisGenerator hA hb hm)

private theorem reactivity_staticLinMatrix_le_of_isSymm [Nonempty ι] {A : Matrix ι ι ℝ}
    (hAs : A.IsSymm) {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    (staticLinMatrix A beta mu).reactivity ≤ beta * Matrix.perronRoot A - mu := by
  obtain ⟨x, hx1, hxeq⟩ := Matrix.exists_norm_one_re_inner_eq_reactivity (staticLinMatrix A beta mu)
  rw [← hxeq]
  have hnorm_sq : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa [dotProduct, sq] using h1
  have hinner : RCLike.re ⟪x, (staticLinMatrix A beta mu).toEuclideanLin x⟫ =
      x.ofLp ⬝ᵥ (staticLinMatrix A beta mu *ᵥ x.ofLp) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, mul_comm]
  have hherm : A.IsHermitian := by simpa [Matrix.IsHermitian] using hAs.eq
  have hray := hherm.dotProduct_mulVec_le_perronRoot_mul_dotProduct x.ofLp
  rw [hnorm_sq, mul_one] at hray
  rw [hinner, staticLinMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hnorm_sq, mul_one]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hray hb) mu

/-- Exact CTMC persistence upper bound (Eq. (5)) under symmetry of
the weighted adjacency matrix `A`:
`Pr[X(t) ≠ 0 | X(0) = s₀] ≤ √(N * ‖s₀‖₁) * exp((β λ_max(A) - μ) t)`. -/
theorem ctmc_persistence_upper_bound {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    (hAs : A.IsSymm) {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) {t : ℝ} (ht : 0 ≤ t)
    (s₀ : ι → Bool) :
    ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s ≠ fun _ ↦ false),
        NormedSpace.exp (t • ProbabilityTheory.jumpRateMatrix (sisGenerator A beta mu)) s₀ s ≤
      Real.sqrt ((Fintype.card ι : ℝ) * ∑ i : ι, if s₀ i then (1 : ℝ) else 0) *
        Real.exp ((beta * Matrix.perronRoot A - mu) * t) := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have hzero : Finset.univ.filter (fun s : ι → Bool ↦ s ≠ fun _ ↦ false) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      exact funext fun i ↦ IsEmpty.elim hempty i
    rw [hzero, Finset.sum_empty]; positivity
  set Q := ProbabilityTheory.jumpRateMatrix (sisGenerator A beta mu)
  set M := staticLinMatrix A beta mu
  have hQ_mg : Q.IsMarkovGenerator := isMarkovGenerator_sisGenerator hA hb hm
  let ind : ι → (ι → Bool) → ℝ := fun i s ↦ if s i then 1 else 0
  let y : ℝ → ι → ℝ := fun u i ↦ (NormedSpace.exp (u • Q) *ᵥ ind i) s₀
  have hy_deriv (u : ℝ) (i : ι) : HasDerivAt (fun r ↦ y r i)
      ((NormedSpace.exp (u • Q) *ᵥ ProbabilityTheory.jumpGenerator (sisGenerator A beta mu)
        (ind i)) s₀) u := by
    have heq : (fun r ↦ y r i) =
        fun r ↦ ProbabilityTheory.jumpSemigroup (sisGenerator A beta mu) r (ind i) s₀ := by
      ext r; dsimp [y]; rw [Matrix.exp_smul_jumpRateMatrix_mulVec]
    rw [heq]
    exact (ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (sisGenerator A beta mu)
      (ind i) s₀ u).congr_deriv (by rw [Matrix.exp_smul_jumpRateMatrix_mulVec])
  have hjg_le (i : ι) (s : ι → Bool) :
      ProbabilityTheory.jumpGenerator (sisGenerator A beta mu) (ind i) s ≤
        beta * (∑ j : ι, A i j * ind j s) - mu * ind i s := by
    rw [ProbabilityTheory.jumpGenerator_apply]
    let sFlip : ι → Bool := Function.update s i (!s i)
    have hsum : ∑ s' : ι → Bool, sisGenerator A beta mu s s' * (ind i s' - ind i s) =
        sisGenerator A beta mu s sFlip * (ind i sFlip - ind i s) := by
      refine Finset.sum_eq_single sFlip (fun s' _ hs'_ne ↦ ?_) (by simp)
      by_cases hsi : s' i = s i
      · simp [ind, hsi]
      · have hnot_uniq : ¬ ∃! k : ι, s' k ≠ s k := by
          rintro ⟨k, _, hu⟩
          have hki : k = i := (hu i hsi).symm
          apply hs'_ne; ext j
          by_cases hji : j = i
          · subst hji; cases hsj : s j <;> simp_all [sFlip]
          · dsimp [sFlip]; rw [Function.update_of_ne hji]
            by_contra hne_j; exact hji (hki ▸ hu j hne_j)
        rw [sisGenerator_of_not_unique A beta mu hnot_uniq, zero_mul]
    rw [hsum, sisGenerator_update]
    have hsum_nn : 0 ≤ beta * ∑ j : ι, A i j * ind j s :=
      mul_nonneg hb (Finset.sum_nonneg fun j _ ↦ by dsimp [ind]; split_ifs <;> simp [hA i j])
    cases hsi : s i with
    | true =>
      have hf : sFlip i = false := by simp [sFlip, hsi]
      simp only [ind, hsi, hf, ↓reduceIte, Bool.false_eq_true]; linarith
    | false =>
      have hf : sFlip i = true := by simp [sFlip, hsi]
      simp only [ind, hsi, hf, ↓reduceIte, Bool.false_eq_true, sub_zero, mul_one, mul_zero]
      refine le_of_eq (congrArg (beta * ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
      cases s j <;> simp
  have hy_ineq (u : ℝ) (hu : 0 ≤ u) (i : ι) :
      (NormedSpace.exp (u • Q) *ᵥ
        ProbabilityTheory.jumpGenerator (sisGenerator A beta mu) (ind i)) s₀ ≤ (M *ᵥ y u) i := by
    have hstoch := Matrix.isStochasticMatrix_exp_smul hQ_mg hu
    refine (Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hjg_le i s) (hstoch.1 s₀ s)).trans_eq ?_
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, y, M,
      staticLinMatrix_apply, sub_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : (∑ s : ι → Bool, NormedSpace.exp (u • Q) s₀ s * (beta * ∑ j : ι, A i j * ind j s)) =
        ∑ j : ι, (beta * A i j) * ∑ s : ι → Bool, NormedSpace.exp (u • Q) s₀ s * ind j s := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h1, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hM_metz : M.IsMetzler := fun i j hij ↦ by
    dsimp [M]
    rw [staticLinMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
    exact mul_nonneg hb (hA i j)
  have hy_bound (i : ι) : y t i ≤ (NormedSpace.exp (t • M) *ᵥ y 0) i := by
    let z : ℝ → ι → ℝ := fun u ↦ NormedSpace.exp ((t - u) • M) *ᵥ y u
    have hzi (u : ℝ) : HasDerivAt (fun r ↦ z r i)
        ((NormedSpace.exp ((t - u) • M) *ᵥ
          ((fun k ↦ (NormedSpace.exp (u • Q) *ᵥ
            ProbabilityTheory.jumpGenerator (sisGenerator A beta mu) (ind k)) s₀) - M *ᵥ y u)) i)
        u :=
      hasDerivAt_pi.mp (hasDerivAt_exp_sub_mulVec M t (hasDerivAt_pi.mpr fun k ↦ hy_deriv u k)) i
    have hanti : AntitoneOn (fun u ↦ z u i) (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun u _ ↦ (hzi u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hzi u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hzi u).deriv]
          have hexp_nn := (Matrix.isMetzler_iff_forall_exp_nonneg M).mp hM_metz (t - u)
            (sub_nonneg.mpr (interior_subset hu).2)
          exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hexp_nn i j)
            (sub_nonpos.mpr (hy_ineq u (interior_subset hu).1 j))
    simpa [z] using hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hunion : ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s ≠ fun _ ↦ false),
      NormedSpace.exp (t • Q) s₀ s ≤ ∑ i : ι, (NormedSpace.exp (t • M) *ᵥ y 0) i := by
    have hstoch := Matrix.isStochasticMatrix_exp_smul hQ_mg ht
    calc ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s ≠ fun _ ↦ false),
          NormedSpace.exp (t • Q) s₀ s
      _ ≤ ∑ s : ι → Bool, NormedSpace.exp (t • Q) s₀ s * (∑ i : ι, ind i s) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hs : s = fun _ ↦ false
          · simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte]
            exact mul_nonneg (hstoch.1 s₀ _) (Finset.sum_nonneg fun i _ ↦ by simp [ind])
          · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, s i = true := by
              by_contra hall; push Not at hall
              exact hs (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
            have h1 : (1 : ℝ) ≤ ∑ i : ι, ind i s := by
              simpa [ind, hi₀] using Finset.single_le_sum (f := fun i : ι ↦ ind i s)
                (fun i _ ↦ by dsimp [ind]; split_ifs <;> simp) (Finset.mem_univ i₀)
            simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte]
            exact le_mul_of_one_le_right (hstoch.1 s₀ s) h1
      _ = ∑ i : ι, y t i := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
      _ ≤ ∑ i : ι, (NormedSpace.exp (t • M) *ᵥ y 0) i := Finset.sum_le_sum fun i _ ↦ hy_bound i
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  let u₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (y 0)
  have hdot : ∑ i : ι, (NormedSpace.exp (t • M) *ᵥ y 0) i =
      ⟪ones, (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))) u₀⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (NormedSpace.exp (t • M) *ᵥ y 0) i =
        ((NormedSpace.exp (t • M) *ᵥ u₀.ofLp) i) * ones.ofLp i
      simp [ones, u₀]
  have hones : ‖ones‖ = Real.sqrt (Fintype.card ι) := by
    rw [← Real.sqrt_sq (norm_nonneg ones), EuclideanSpace.real_norm_sq_eq]; simp [ones]
  have hu0 : ‖u₀‖ = Real.sqrt (∑ i : ι, if s₀ i then (1 : ℝ) else 0) := by
    rw [← Real.sqrt_sq (norm_nonneg u₀), EuclideanSpace.real_norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (y 0 i) ^ 2 = _; simp only [y, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, ind]
    split_ifs <;> norm_num
  have hop : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))) u₀‖ ≤
      Real.exp (t * M.reactivity) * ‖u₀‖ := by
    open scoped Matrix.Norms.L2Operator in
    have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))).le_opNorm u₀
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h2
    open scoped Matrix.Norms.L2Operator in
    have h3 : ‖NormedSpace.exp (t • M)‖ ≤ Real.exp (t * M.reactivity) := by
      simpa using Matrix.l2_opNorm_exp_le_exp_smul_reactivity M ht
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have hcs := (real_inner_le_norm ones _).trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
  rw [hones, hu0] at hcs
  have hexp_le : Real.exp (t * M.reactivity) ≤ Real.exp ((beta * Matrix.perronRoot A - mu) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [reactivity_staticLinMatrix_le_of_isSymm hAs hb mu, ht])
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s ≠ fun _ ↦ false),
        NormedSpace.exp (t • Q) s₀ s
    _ ≤ ⟪ones, (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))) u₀⟫ := hdot ▸ hunion
    _ ≤ Real.sqrt (Fintype.card ι) * (Real.exp (t * M.reactivity) *
          Real.sqrt (∑ i : ι, if s₀ i then (1 : ℝ) else 0)) := hcs
    _ ≤ Real.sqrt (Fintype.card ι) * (Real.exp ((beta * Matrix.perronRoot A - mu) * t) *
          Real.sqrt (∑ i : ι, if s₀ i then (1 : ℝ) else 0)) := by gcongr
    _ = _ := by ring

private theorem sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ s : Fin 2 → Bool, f s =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
    cases h0 : s 0 <;> cases h1 : s 1 <;>
      · rw [hs, h0, h1]; simp
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem filter_nz_fin_two_bool :
    Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false) =
      {![false, true], ![true, false], ![true, true]} := by
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
  constructor
  · intro hne; cases h0 : s 0 <;> cases h1 : s 1
    · exfalso; apply hne; ext i; fin_cases i <;> simp [h0, h1]
    · left; rw [hs, h0, h1]
    · right; left; rw [hs, h0, h1]
    · right; right; rw [hs, h0, h1]
  · rintro (rfl | rfl | rfl) <;> decide

private theorem sisGenerator_fin_two_eval (r : ℝ) (a b c d : Bool) :
    sisGenerator (Matrix.of ![![0, 3], ![r, 0]]) 1 1 ![a, b] ![c, d] =
      if a = c ∧ b = d then 0 else if a ≠ c ∧ b ≠ d then 0
      else if a ≠ c then (if a then 1 else if b then 3 else 0)
      else (if b then 1 else if a then r else 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![r, 0]]
  change sisGenerator A 1 1 ![a, b] ![c, d] = _
  have hup0 : Function.update ![a, b] (0 : Fin 2) (!a) = ![!a, b] := by
    ext i; fin_cases i <;> simp
  have hup1 : Function.update ![a, b] (1 : Fin 2) (!b) = ![a, !b] := by
    ext i; fin_cases i <;> simp
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
    | exact sisGenerator_self A 1 1 _
    | (refine (sisGenerator_of_not_unique A 1 1 ?_).trans (by simp); rintro ⟨k, _, hk⟩
       exact absurd ((hk 0 (by decide)).trans (hk 1 (by decide)).symm) (by decide))
    | (have heq : sisGenerator A 1 1 _ _ = _ := hup0 ▸ sisGenerator_update A 1 1 _ 0
       simpa [A] using heq)
    | (have heq : sisGenerator A 1 1 _ _ = _ := hup1 ▸ sisGenerator_update A 1 1 _ 1
       simpa [A] using heq)

private theorem jumpRateMatrix_sis_fin_two_00 (r : ℝ) (s : Fin 2 → Bool) :
    ProbabilityTheory.jumpRateMatrix (sisGenerator (Matrix.of ![![0, 3], ![r, 0]]) 1 1)
      ![false, false] s = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![r, 0]]
  have hall (z : Fin 2 → Bool) : sisGenerator A 1 1 ![false, false] z = 0 := by
    have hz : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    rw [hz]; dsimp only [A]; rw [sisGenerator_fin_two_eval]; cases z 0 <;> cases z 1 <;> simp
  by_cases hs : s = ![false, false]
  · subst hs; rw [ProbabilityTheory.jumpRateMatrix_diag]
    exact neg_eq_zero.mpr (Finset.sum_eq_zero fun z _ ↦ hall z)
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne _ (Ne.symm hs)]; exact hall s

private theorem jumpRateMatrix_sis_fin_two_diag (r : ℝ) :
    let Q := ProbabilityTheory.jumpRateMatrix (sisGenerator (Matrix.of ![![0, 3], ![r, 0]]) 1 1)
    Q ![false, true] ![false, true] = -4 ∧
      Q ![true, false] ![true, false] = -(1 + r) ∧
      Q ![true, true] ![true, true] = -2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![r, 0]]
  have hsum_erase (x : Fin 2 → Bool) :
      ∑ z ∈ Finset.univ.erase x, sisGenerator A 1 1 x z =
        ∑ z : Fin 2 → Bool, sisGenerator A 1 1 x z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sisGenerator_self, zero_add]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [ProbabilityTheory.jumpRateMatrix_diag, hsum_erase, sum_fin_two_bool]
      dsimp only [A]
      simp only [sisGenerator_fin_two_eval]; norm_num

private theorem unperturbed_ctmc_exact_prob :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![0, 0]]
    let s₀ : Fin 2 → Bool := ![false, true]
    (37 / 16 : ℝ) * Real.exp (-2) <
      ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
        NormedSpace.exp ((2 : ℝ) • ProbabilityTheory.jumpRateMatrix (sisGenerator A 1 1)) s₀ s := by
  intro A s₀
  let Q := ProbabilityTheory.jumpRateMatrix (sisGenerator A 1 1)
  let q01 : ℝ → ℝ := fun u ↦ (Real.exp (-u) + 3 * Real.exp (-5 * u)) / 4
  let q11 : ℝ → ℝ := fun u ↦ 3 * (Real.exp (-u) - Real.exp (-5 * u)) / 4
  let q10 : ℝ → ℝ := fun u ↦
    (3 / 4 : ℝ) * (u * Real.exp (-u) - (Real.exp (-u) - Real.exp (-5 * u)) / 4)
  let q00 : ℝ → ℝ := fun u ↦ 1 - Real.exp (-u) - q10 u
  let q : ℝ → (Fin 2 → Bool) → ℝ := fun u s ↦
    if s 0 then (if s 1 then q11 u else q10 u) else (if s 1 then q01 u else q00 u)
  have hd1 (u : ℝ) : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hd5 (u : ℝ) : HasDerivAt (fun r ↦ Real.exp (-5 * r)) (-5 * Real.exp (-5 * u)) u :=
    ((hasDerivAt_id' u).const_mul (-5)).exp.congr_deriv (by ring)
  have hd_q10 (u : ℝ) : HasDerivAt q10 (q11 u - q10 u) u :=
    ((((hasDerivAt_id' u).mul (hd1 u)).sub (((hd1 u).sub (hd5 u)).div_const 4)).const_mul
      (3 / 4 : ℝ)).congr_deriv (by dsimp [q11, q10]; ring)
  have hoff (x y : Fin 2 → Bool) (hxy : x ≠ y) :=
    ProbabilityTheory.jumpRateMatrix_of_ne (sisGenerator A 1 1) hxy
  have hdiag := jumpRateMatrix_sis_fin_two_diag 0
  have hq_deriv (u : ℝ) (_ : 0 ≤ u) : HasDerivAt q (Qᵀ *ᵥ q u) u := by
    refine hasDerivAt_pi.mpr fun s ↦ ?_
    have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
    have hQmul : (Qᵀ *ᵥ q u) s =
        Q ![false, false] s * q00 u + Q ![false, true] s * q01 u +
          Q ![true, false] s * q10 u + Q ![true, true] s * q11 u := by
      change ∑ s' : Fin 2 → Bool, Q s' s * q u s' = _
      rw [sum_fin_two_bool]; simp [q]
    rw [hQmul, hs]; dsimp only [Q]
    cases hs0 : s 0 <;> cases hs1 : s 1
    · rw [show (fun r ↦ q r ![false, false]) = q00 from funext fun _ ↦ by simp [q],
        jumpRateMatrix_sis_fin_two_00, hoff _ _ (by decide), hoff _ _ (by decide),
        hoff _ _ (by decide)]
      dsimp only [A]; simp only [sisGenerator_fin_two_eval]
      exact (((hasDerivAt_const u (1 : ℝ)).sub (hd1 u)).sub (hd_q10 u)).congr_deriv
        (by dsimp [q01, q10]; ring)
    · rw [show (fun r ↦ q r ![false, true]) = q01 from funext fun _ ↦ by simp [q],
        jumpRateMatrix_sis_fin_two_00, hdiag.1, hoff _ _ (by decide), hoff _ _ (by decide)]
      dsimp only [A]; simp only [sisGenerator_fin_two_eval]
      exact (((hd1 u).add ((hd5 u).const_mul 3)).div_const 4).congr_deriv
        (by dsimp [q01, q11]; ring)
    · rw [show (fun r ↦ q r ![true, false]) = q10 from funext fun _ ↦ by simp [q],
        jumpRateMatrix_sis_fin_two_00, hoff _ _ (by decide), hdiag.2.1, hoff _ _ (by decide)]
      dsimp only [A]; simp only [sisGenerator_fin_two_eval]
      exact (hd_q10 u).congr_deriv (by dsimp [q10, q11]; ring)
    · rw [show (fun r ↦ q r ![true, true]) = q11 from funext fun _ ↦ by simp [q],
        jumpRateMatrix_sis_fin_two_00, hoff _ _ (by decide), hoff _ _ (by decide), hdiag.2.2]
      dsimp only [A]; simp only [sisGenerator_fin_two_eval]
      exact ((((hd1 u).sub (hd5 u)).const_mul 3).div_const 4).congr_deriv
        (by dsimp [q01, q11]; ring)
  have hq0 : q 0 = Pi.single s₀ (1 : ℝ) := by
    ext s; have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
    rw [hs]; cases s 0 <;> cases s 1 <;> simp [q, q00, q01, q10, q11, s₀]; norm_num
  have hq_exp := Matrix.MetzlerPerron.eq_exp_smul_mulVec_of_hasDerivAt hq0 hq_deriv zero_le_two
  have hexp_eq (s : Fin 2 → Bool) : NormedSpace.exp ((2 : ℝ) • Q) s₀ s = q 2 s := by
    have htr : NormedSpace.exp ((2 : ℝ) • Qᵀ) = (NormedSpace.exp ((2 : ℝ) • Q))ᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    have hsingle : (NormedSpace.exp ((2 : ℝ) • Qᵀ) *ᵥ Pi.single s₀ (1 : ℝ)) s =
        NormedSpace.exp ((2 : ℝ) • Q) s₀ s := by
      rw [htr, Matrix.mulVec, dotProduct]; simp [Matrix.transpose_apply, Pi.single_apply]
    rw [← hsingle, ← hq_exp]
  rw [filter_nz_fin_two_bool, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hexp_eq, hexp_eq, hexp_eq]
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
  dsimp [q01, q10, q11]; linarith [Real.exp_pos (-10)]

/-- Counterexample witness for Eq. (5) (`\label{bound_of_solution}`, L291--298): even when `A` is
nonnegative and irreducible (`perronRoot A > 0`), dropping `A.IsSymm` still violates Eq. (5). -/
theorem ctmc_persistence_upper_bound_counterexample_irreducible :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![1 / 1000, 0]]
    let s₀ : Fin 2 → Bool := ![false, true]
    A.IsIrreducible ∧ 0 < Matrix.perronRoot A ∧ ¬ A.IsSymm ∧
      Real.sqrt ((Fintype.card (Fin 2) : ℝ) * ∑ i : Fin 2, if s₀ i then (1 : ℝ) else 0) *
          Real.exp (((1 : ℝ) * Matrix.perronRoot A - 1) * 2) <
        ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
          NormedSpace.exp ((2 : ℝ) • ProbabilityTheory.jumpRateMatrix (sisGenerator A 1 1))
            s₀ s := by
  intro A s₀
  let A0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![0, 0]]
  have hAnn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hsq_A : A ^ 2 = (3 / 1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAirr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hAnn]; intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, zero_lt_two, by rw [hsq_A]; norm_num⟩
    · exact ⟨1, zero_lt_one, by simp [A]⟩
    · exact ⟨1, zero_lt_one, by simp [A]⟩
    · exact ⟨2, zero_lt_two, by rw [hsq_A]; norm_num⟩
  have hperr_lt : Matrix.perronRoot A < 6 / 100 := by
    have hpow := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := A) hAnn zero_lt_two
      (M := (6 / 100 : ℝ) ^ 2) fun i ↦ by rw [hsq_A]; fin_cases i <;> norm_num [Fin.sum_univ_two]
    exact (pow_lt_pow_iff_left₀ (Matrix.perronRoot_nonneg A) (by norm_num) two_ne_zero).mp hpow
  have hnot_symm : ¬ A.IsSymm := fun h ↦ by
    have := congrFun (congrFun h.eq 0) 1; norm_num [A] at this
  let Q0 := ProbabilityTheory.jumpRateMatrix (sisGenerator A0 1 1)
  let Q := ProbabilityTheory.jumpRateMatrix (sisGenerator A 1 1)
  have hQ0_mg := isMarkovGenerator_sisGenerator (A := A0)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A0]) zero_le_one zero_le_one
  have hQ_mg := isMarkovGenerator_sisGenerator hAnn zero_le_one zero_le_one
  let ind_nz : (Fin 2 → Bool) → ℝ := fun s ↦ if s = fun _ ↦ false then 0 else 1
  have hsum_eq (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ) :
      ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false), M s₀ s =
        (M *ᵥ ind_nz) s₀ := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [ind_nz]; split_ifs <;> ring
  have hQ_eq (s s' : Fin 2 → Bool) : Q0 s s' - Q s s' =
      if s = ![true, false] then
        if s' = ![true, false] then 1 / 1000 else if s' = ![true, true] then -(1 / 1000) else 0
      else 0 := by
    have hs : s = ![s 0, s 1] := by ext i; fin_cases i <;> rfl
    have hs' : s' = ![s' 0, s' 1] := by ext i; fin_cases i <;> rfl
    have hd0 := jumpRateMatrix_sis_fin_two_diag 0
    have hd1 := jumpRateMatrix_sis_fin_two_diag (1 / 1000)
    have ho0 (x y : Fin 2 → Bool) (h : x ≠ y) := ProbabilityTheory.jumpRateMatrix_of_ne
      (sisGenerator A0 1 1) h.symm
    have ho1 (x y : Fin 2 → Bool) (h : x ≠ y) := ProbabilityTheory.jumpRateMatrix_of_ne
      (sisGenerator A 1 1) h.symm
    rw [hs, hs']; dsimp only [Q0, Q, A0, A]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs'0 : s' 0 <;> cases hs'1 : s' 1 <;>
      first
      | (rw [jumpRateMatrix_sis_fin_two_00, jumpRateMatrix_sis_fin_two_00]; simp)
      | (rw [hd0.1, hd1.1]; norm_num)
      | (rw [hd0.2.1, hd1.2.1]; norm_num)
      | (rw [hd0.2.2, hd1.2.2]; norm_num)
      | (rw [ho0 _ _ (by decide), ho1 _ _ (by decide)]
         dsimp only [A0, A]; simp only [sisGenerator_fin_two_eval]; simp)
  have hQ_diff (v : (Fin 2 → Bool) → ℝ) (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1) (s : Fin 2 → Bool) :
      |((Q0 - Q) *ᵥ v) s| ≤ 1 / 1000 := by
    change |∑ s' : Fin 2 → Bool, (Q0 s s' - Q s s') * v s'| ≤ 1 / 1000
    simp only [hQ_eq]
    by_cases hs : s = ![true, false]
    · simp only [hs, ↓reduceIte, sum_fin_two_bool]
      have heq : (0 : ℝ) * v ![false, false] + 0 * v ![false, true] +
          1 / 1000 * v ![true, false] + -(1 / 1000) * v ![true, true] =
          (1 / 1000 : ℝ) * (v ![true, false] - v ![true, true]) := by ring
      have h00 : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by decide
      have h00' : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by decide
      have h01 : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
      have h01' : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := by decide
      have h11 : (![true, true] : Fin 2 → Bool) ≠ ![true, false] := by decide
      simp only [↓reduceIte, h00, h00', h01, h01', h11]
      rw [heq, abs_mul, show |(1 / 1000 : ℝ)| = 1 / 1000 by norm_num]
      exact mul_le_of_le_one_right (by norm_num)
        (abs_le.mpr ⟨by linarith [hv ![true, false], hv ![true, true]],
          by linarith [hv ![true, false], hv ![true, true]]⟩)
    · simp [hs]
  let H : ℝ → (Fin 2 → Bool) → ℝ := fun u ↦
    NormedSpace.exp ((2 - u) • Q) *ᵥ (NormedSpace.exp (u • Q0) *ᵥ ind_nz)
  have hH_deriv (u : ℝ) : HasDerivAt (fun r ↦ H r s₀)
      ((NormedSpace.exp ((2 - u) • Q) *ᵥ
        ((Q0 - Q) *ᵥ (NormedSpace.exp (u • Q0) *ᵥ ind_nz))) s₀) u := by
    have hH_pi := hasDerivAt_exp_sub_mulVec Q 2
      (Matrix.MetzlerPerron.hasDerivAt_exp_smul_mulVec Q0 ind_nz u)
    refine (hasDerivAt_pi.mp hH_pi s₀).congr_deriv ?_
    rw [← Matrix.sub_mulVec]
  have hH_bound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :
      |((NormedSpace.exp ((2 - u) • Q) *ᵥ
        ((Q0 - Q) *ᵥ (NormedSpace.exp (u • Q0) *ᵥ ind_nz))) s₀)| ≤ 1 / 1000 := by
    have hst0 := Matrix.isStochasticMatrix_exp_smul hQ0_mg hu.1
    have hst2 := Matrix.isStochasticMatrix_exp_smul hQ_mg (sub_nonneg.mpr hu.2)
    have hv01 (s : Fin 2 → Bool) :
        0 ≤ (NormedSpace.exp (u • Q0) *ᵥ ind_nz) s ∧
        (NormedSpace.exp (u • Q0) *ᵥ ind_nz) s ≤ 1 := by
      have h12 (s' : Fin 2 → Bool) : 0 ≤ ind_nz s' ∧ ind_nz s' ≤ 1 := by
        dsimp [ind_nz]; split_ifs <;> norm_num
      constructor
      · rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hst0.1 s s') (h12 s').1
      · rw [Matrix.mulVec, dotProduct]
        exact (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (h12 s').2 (hst0.1 s s')).trans_eq (by simpa using hst0.2 s)
    change |∑ s, NormedSpace.exp ((2 - u) • Q) s₀ s *
      ((Q0 - Q) *ᵥ (NormedSpace.exp (u • Q0) *ᵥ ind_nz)) s| ≤ 1 / 1000
    calc _ ≤ ∑ s : Fin 2 → Bool, |NormedSpace.exp ((2 - u) • Q) s₀ s *
          ((Q0 - Q) *ᵥ (NormedSpace.exp (u • Q0) *ᵥ ind_nz)) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin 2 → Bool, NormedSpace.exp ((2 - u) • Q) s₀ s * (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg (hst2.1 s₀ s)]
            exact mul_le_mul_of_nonneg_left (hQ_diff _ hv01 s) (hst2.1 s₀ s)
      _ = 1 / 1000 := by rw [← Finset.sum_mul, hst2.2 s₀, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hH_deriv u).differentiableAt)
    (fun u hu ↦ by rw [(hH_deriv u).deriv, Real.norm_eq_abs]; exact hH_bound u hu)
    (convex_Icc 0 2) ⟨le_rfl, zero_le_two⟩ ⟨zero_le_two, le_rfl⟩
  have hdiff_H : |H 2 s₀ - H 0 s₀| ≤ 1 / 500 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt; norm_num at hmvt; exact hmvt
  have hprob_lb : (37 / 16 : ℝ) * Real.exp (-2) - 1 / 500 <
      ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
        NormedSpace.exp ((2 : ℝ) • Q) s₀ s := by
    have h0 := unperturbed_ctmc_exact_prob; dsimp only at h0
    change (37 / 16 : ℝ) * Real.exp (-2) <
      ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
        NormedSpace.exp ((2 : ℝ) • Q0) s₀ s at h0
    have hH2 : H 2 s₀ =
        ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
          NormedSpace.exp ((2 : ℝ) • Q0) s₀ s := by rw [hsum_eq]; simp [H]
    have hH0 : H 0 s₀ =
        ∑ s ∈ Finset.univ.filter (fun s : Fin 2 → Bool ↦ s ≠ fun _ ↦ false),
          NormedSpace.exp ((2 : ℝ) • Q) s₀ s := by rw [hsum_eq]; simp [H]
    linarith [(abs_le.mp hdiff_H).2, hH2, hH0]
  have he2_gt : (1 / 8 : ℝ) < Real.exp (-2) := by
    have he1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
    have he2 : Real.exp (2 : ℝ) < 8 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le two_ne_zero).trans (by norm_num)
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (Real.exp_pos 2) he2
  have hexp_12 : Real.exp ((1 * Matrix.perronRoot A - 1) * 2) <
      (1 : ℝ) / (1 - 12 / 100) * Real.exp (-2) := by
    rw [show (1 * Matrix.perronRoot A - 1) * 2 = 2 * Matrix.perronRoot A + (-2 : ℝ) by ring,
      Real.exp_add]
    exact mul_lt_mul_of_pos_right ((Real.exp_lt_exp.mpr (by linarith)).trans_le
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))) (Real.exp_pos (-2))
  have hs0_sum : (∑ i : Fin 2, if s₀ i then (1 : ℝ) else 0) = 1 := by
    rw [Fin.sum_univ_two]; simp [s₀]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hbound : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * ∑ i : Fin 2, if s₀ i then (1 : ℝ) else 0) *
      Real.exp (((1 : ℝ) * Matrix.perronRoot A - 1) * 2) <
      (37 / 16 : ℝ) * Real.exp (-2) - 1 / 500 := by
    rw [hs0_sum, Fintype.card_fin]; norm_num
    have h1 : Real.sqrt 2 * Real.exp ((Matrix.perronRoot A - 1) * 2) <
        (3 / 2 : ℝ) * (1 / (1 - 12 / 100 : ℝ) * Real.exp (-2)) :=
      mul_lt_mul'' hsqrt2_lt (by simpa using hexp_12) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    nlinarith [he2_gt]
  exact ⟨hAirr, Matrix.perronRoot_pos_of_isIrreducible hAirr, hnot_symm, hbound.trans hprob_lb⟩

omit [DecidableEq ι] in
/-- Positive scalar homogeneity of `Matrix.perronRoot`: for `0 ≤ c`,
`perronRoot (c • A) = c * perronRoot A`. -/
theorem perronRoot_smul_of_nonneg (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [Matrix.perronRoot_def]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
  let u : (Matrix ι ι ℂ)ˣ :=
    ⟨(c : ℂ) • (1 : Matrix ι ι ℂ), (c : ℂ)⁻¹ • (1 : Matrix ι ι ℂ),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hcC, one_smul, mul_one],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hcC, one_smul, mul_one]⟩
  have hunit (X : Matrix ι ι ℂ) : IsUnit ((c : ℂ) • X) ↔ IsUnit X := by
    have hux : (c : ℂ) • X = (u : Matrix ι ι ℂ) * X := by simp [u]
    rw [hux, IsUnit.mul_iff]
    simp [u.isUnit]
  have hspec : spectrum ℂ ((c • A).map Complex.ofReal) =
      ((c : ℂ) * ·) '' spectrum ℂ (A.map Complex.ofReal) := by
    ext z
    rw [hmap, Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hnot
      refine ⟨(c : ℂ)⁻¹ * z, ?_, by field_simp [hcC]⟩
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      apply hnot
      rw [show z • (1 : Matrix ι ι ℂ) - (c : ℂ) • A.map Complex.ofReal =
          (c : ℂ) • (((c : ℂ)⁻¹ * z) • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal) by
        rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hcC]]
      exact (hunit _).mpr hu
    · rintro ⟨w, hw, rfl⟩ hu
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hw
      apply hw
      rw [show ((c : ℂ) * w) • (1 : Matrix ι ι ℂ) - (c : ℂ) • A.map Complex.ofReal =
          (c : ℂ) • (w • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal) by
        rw [smul_sub, smul_smul]] at hu
      exact (hunit _).mp hu
  have hmul : (⨆ z ∈ (fun x ↦ (c : ℂ) * x) '' spectrum ℂ (A.map Complex.ofReal),
      (‖z‖₊ : ENNReal)) =
      ENNReal.ofReal c * ⨆ w ∈ spectrum ℂ (A.map Complex.ofReal), (‖w‖₊ : ENNReal) := by
    rw [iSup_image, ENNReal.mul_iSup]; refine iSup_congr fun w ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
    rw [nnNorm_mul, Complex.nnNorm_real, Real.nnNorm_of_nonneg hcpos.le, ENNReal.coe_mul]
    congr 1; simp [ENNReal.ofReal, Real.toNNReal_of_nonneg hcpos.le]
  have hsr : (⨆ w ∈ spectrum ℂ (A.map Complex.ofReal), (‖w‖₊ : ENNReal)) =
      ENNReal.ofReal (Matrix.perronRoot A) :=
    (spectralRadius_eq_of_unital _).symm.trans
      (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A).symm
  rw [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec, hmul, hsr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hcpos.le, ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg A)]

/-- Exact formula for the spectral bound of the static linearized SIS matrix (Sec. 2.1):
`spectralBound (staticLinMatrix A beta mu) = beta * perronRoot A - mu`. -/
theorem spectralBound_staticLinMatrix [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    Matrix.spectralBound (staticLinMatrix A beta mu) = beta * Matrix.perronRoot A - mu := by
  have hsplit : staticLinMatrix A beta mu = beta • A + (-mu) • (1 : Matrix ι ι ℝ) := by
    rw [staticLinMatrix_def, sub_eq_add_neg, neg_smul]
  rw [hsplit, Matrix.spectralBound_add_smul_one,
    (Matrix.spectralBound_eq_perronRoot_of_nonneg (hA.smul hb)).1,
    perronRoot_smul_of_nonneg A hb, sub_eq_add_neg]

/-- Static SIS growth criterion (Eq. (6) & Sec. 2.1):
`0 < spectralBound M ↔ mu < beta * λ_max(A)`. -/
theorem zero_lt_spectralBound_staticLinMatrix_iff [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    0 < Matrix.spectralBound (staticLinMatrix A beta mu) ↔ mu < beta * Matrix.perronRoot A := by
  rw [spectralBound_staticLinMatrix hA hb mu, sub_pos]

/-- Static epidemic threshold equivalence (Sec. 2.1, L310): when `0 < perronRoot A`,
`0 < spectralBound (staticLinMatrix A beta mu) ↔ staticThreshold A mu < beta`. -/
theorem zero_lt_spectralBound_staticLinMatrix_iff_gt_threshold [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hpos : 0 < Matrix.perronRoot A) {beta : ℝ} (hb : 0 ≤ beta)
    (mu : ℝ) :
    0 < Matrix.spectralBound (staticLinMatrix A beta mu) ↔ staticThreshold A mu < beta := by
  rw [zero_lt_spectralBound_staticLinMatrix_iff hA hb mu, staticThreshold_def, div_lt_iff₀ hpos]

private theorem tendsto_sum_zero {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Asymptotic extinction criterion for the static linearized SIS ODE (Sec. 2.1, Eq. (6)):
every linearized solution decays to `0` as `t → ∞` if and only if
`spectralBound (staticLinMatrix A beta mu) < 0`. -/
theorem staticLinearSISSol_tendsto_zero_iff_spectralBound_lt_zero [Nonempty ι]
    (A : Matrix ι ι ℝ) (beta mu : ℝ) :
    (∀ x : ℝ → ι → ℝ, IsStaticLinearSISSol A beta mu x → Tendsto x atTop (𝓝 0)) ↔
      Matrix.spectralBound (staticLinMatrix A beta mu) < 0 := by
  set M := staticLinMatrix A beta mu
  have hsa : M.spectralAbscissa = Matrix.spectralBound M := by
    rw [← Matrix.spectralAbscissa_toComplex, Matrix.spectralAbscissa_complex_eq,
      Matrix.toComplex_real, Matrix.spectralBound_def]
  constructor
  · intro hall
    have hentry (i j : ι) : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • M) i j) atTop (𝓝 0) := by
      let xj : ℝ → ι → ℝ := fun t ↦ NormedSpace.exp (t • M) *ᵥ Pi.single j (1 : ℝ)
      have hxj : IsStaticLinearSISSol A beta mu xj :=
        (isStaticLinearSISSol_iff_eq_exp A beta mu xj).mpr fun t ↦ by
          change xj t = NormedSpace.exp (t • M) *ᵥ
            (NormedSpace.exp ((0 : ℝ) • M) *ᵥ Pi.single j (1 : ℝ))
          simp only [xj, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      have hti : Tendsto (fun t : ℝ ↦ xj t i) atTop (𝓝 0) :=
        (tendsto_pi_nhds.mp (hall xj hxj)) i
      have heq (t : ℝ) : xj t i = NormedSpace.exp (t • M) i j := by simp [xj]
      simpa only [heq] using hti
    have hsum0 : Tendsto (fun t : ℝ ↦ ∑ i : ι, ∑ j : ι, |NormedSpace.exp (t • M) i j|)
        atTop (𝓝 0) :=
      tendsto_sum_zero Finset.univ _ fun i _ ↦
        tendsto_sum_zero Finset.univ _ fun j _ ↦ by simpa using (hentry i j).abs
    have hop_le (B : Matrix ι ι ℝ) :
        (open scoped Matrix.Norms.L2Operator in ‖B‖) ≤ ∑ i : ι, ∑ j : ι, |B i j| := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun u ↦ ?_
      have hcoord (i : ι) : |(B *ᵥ u.ofLp) i| ≤ (∑ j : ι, |B i j|) * ‖u‖ := by
        calc |(B *ᵥ u.ofLp) i|
          _ = |∑ j : ι, B i j * u.ofLp j| := rfl
          _ ≤ ∑ j : ι, |B i j * u.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : ι, |B i j| * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j) (abs_nonneg _)
          _ = (∑ j : ι, |B i j|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
      have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B) u‖ ^ 2 ≤
          ((∑ i : ι, ∑ j : ι, |B i j|) * ‖u‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hS : 0 ≤ ∑ i : ι, ∑ j : ι, |B i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        calc ∑ i : ι, ((B *ᵥ u.ofLp) i) ^ 2
          _ = ∑ i : ι, |(B *ᵥ u.ofLp) i| * |(B *ᵥ u.ofLp) i| :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
          _ ≤ ∑ i : ι, ((∑ j : ι, |B i j|) * ‖u‖) * ((∑ k : ι, ∑ j : ι, |B k j|) * ‖u‖) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul (hcoord i)
                ((hcoord i).trans (mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (f := fun k ↦ ∑ j, |B k j|)
                    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
                  (norm_nonneg u)))
                (abs_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                  (norm_nonneg u))
          _ = ((∑ i : ι, ∑ j : ι, |B i j|) * ‖u‖) ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (norm_nonneg u))).mp hsq
    have hnorm0 : Tendsto (fun t : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        ‖NormedSpace.exp (t • M)‖) atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ by open scoped Matrix.Norms.L2Operator in exact norm_nonneg _)
        (fun t ↦ hop_le (NormedSpace.exp (t • M))) hsum0
    by_contra hge
    push Not at hge
    have hge1 : ∀ᶠ t : ℝ in atTop,
        (1 : ℝ) ≤ (open scoped Matrix.Norms.L2Operator in ‖NormedSpace.exp (t • M)‖) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 : (1 : ℝ) ≤ Real.exp (t * M.spectralAbscissa) :=
        Real.one_le_exp (mul_nonneg ht (hsa.symm ▸ hge))
      exact h1.trans (Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp M ht)
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm0 hge1
    linarith
  · intro hneg x hx
    have hH : M.IsHurwitzStable :=
      (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero M).mpr (hsa.symm ▸ hneg)
    have hCH : Matrix.IsComplexHurwitz (M.map (algebraMap ℝ ℂ)) :=
      (Matrix.isComplexHurwitz_map_algebraMap_iff M).mpr hH
    have hct := hCH.tendsto_exp_smul_mulVec_atTop_zero (fun j ↦ (x 0 j : ℂ))
    have hcexp (t : ℝ) (i : ι) :
        (NormedSpace.exp (t • M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (x 0 j : ℂ))) i =
          (x t i : ℂ) := by
      have hmap_eq : t • M.map (algebraMap ℝ ℂ) = (t • M).toComplex := by
        rw [Matrix.toComplex_real]; ext a b; simp [Complex.real_smul]
      rw [hmap_eq, ← Matrix.toComplex_exp, Matrix.toComplex_real,
        (isStaticLinearSISSol_iff_eq_exp A beta mu x).mp hx t]
      simp [Matrix.mulVec, dotProduct, M]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hre : Tendsto (fun t : ℝ ↦
        ((NormedSpace.exp (t • M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (x 0 j : ℂ))) i).re)
        atTop (𝓝 0) :=
      (Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hct) i)).congr
        fun _ ↦ rfl
    exact hre.congr fun t ↦ by rw [hcexp, Complex.ofReal_re]

/-- Exponential growth of a nonnegative static linearized SIS trajectory in the supercritical
regime `0 < spectralBound (staticLinMatrix A beta mu)` (Sec. 2.1, Eq. (6)). -/
theorem exists_staticLinearSISSol_norm_tendsto_atTop_of_spectralBound_pos [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {beta : ℝ} (hb : 0 ≤ beta) {mu : ℝ}
    (hpos : 0 < Matrix.spectralBound (staticLinMatrix A beta mu)) :
    ∃ x : ℝ → ι → ℝ,
      IsStaticLinearSISSol A beta mu x ∧ (∀ i : ι, 0 ≤ x 0 i) ∧ x 0 ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (x t)‖) atTop atTop := by
  set M := staticLinMatrix A beta mu
  set r := Matrix.spectralBound M
  have hM_metz : M.IsMetzler := fun i j hij ↦ by
    dsimp [M]
    rw [staticLinMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
    exact mul_nonneg hb (hA i j)
  obtain ⟨_, v, hv_nn, hv_ne, hMv⟩ := Matrix.IsMetzler.exists_mulVec_eq_smul_spectralBound hM_metz
  let x : ℝ → ι → ℝ := fun t ↦ Real.exp (r * t) • v
  have hx0 : x 0 = v := by simp [x]
  refine ⟨x, ?_, fun i ↦ by simpa [hx0] using hv_nn i, by simpa [hx0] using hv_ne, ?_⟩
  · rw [isStaticLinearSISSol_iff]
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t :=
      ((hasDerivAt_id' t).const_mul r).exp.congr_deriv (by ring)
    refine (hexp.smul_const v).congr_deriv ?_
    change (r * Real.exp (r * t)) • v = M *ᵥ (Real.exp (r * t) • v)
    rw [Matrix.mulVec_smul, hMv, smul_smul, mul_comm]
  · have hnorm (t : ℝ) : ‖WithLp.toLp 2 (x t)‖ = Real.exp (r * t) * ‖WithLp.toLp 2 v‖ := by
      have hsmul : WithLp.toLp 2 (x t) = Real.exp (r * t) • WithLp.toLp 2 v := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
    simp_rw [hnorm]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)).atTop_mul_const
      hv_norm_pos

end CTMCAndStaticThreshold

end Papers.arxiv_2406_16787
