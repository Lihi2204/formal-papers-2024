module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08294.Asymptotics
public import Papers.arxiv_2408_08294.Decomposition
public import Papers.arxiv_2408_08294.DimensionMonotonicity
public import Papers.arxiv_2408_08294.InterlacingAndMain

/-!
# Capstone Main Theorem, Interpolation-Threshold Peak, and Random Feature Models

Synthesizes the four parts of Theorem `\label{thm:main}` (`arXiv:2408.08294`, Section 2.3.3),
formalizes the generic double-descent peak of `‖M_TM(m)⁺‖` at the interpolation threshold `m = n`
(`main.tex:571–574`), global antitone decay of model insufficiency (`sec:model_insufficiency`), and
the Random ReLU / Random Fourier feature design matrices (`sec:RandomExamples`), including the
half-space vanishing mechanism responsible for early rank deficiency of ReLU designs.

## Main declarations

- `Papers.«arxiv-2408.08294».gad_main_theorem`: bundled four-part main theorem (`thm:main`)
  combining `‖M_TU(m)‖` monotonicity, `‖M_TM(m)⁺‖` nondecreasingness on independent columns,
  `‖M_TM(m)⁺‖` nonincreasingness on dependent columns, and almost-sure decay `‖M_TM(m)⁺‖ → 0`
  as `m → ∞` on a single i.i.d. column process `φ`.
- `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_tailOp_ae`: almost-sure decay
  `‖M_TM(m)⁺ ∘ tailOp (M_T ω) m‖ → 0` for `ℓ²`-bounded training-row operators with no separate
  uniform-bound assumption.
- `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_mono_of_linearIndependent`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_antitone_of_fullRowRank`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_le_threshold`,
  `Papers.«arxiv-2408.08294».exists_double_descent_peak_witness`: double-descent peak at `m = n`.
- `Papers.«arxiv-2408.08294».sq_norm_modelInsufficiency_antitone`,
  `Papers.«arxiv-2408.08294».tsum_sq_norm_modelInsufficiency_antitone`: global antitone decay of
  model insufficiency `‖θ_U(m)‖²` in `m`.
- `Papers.«arxiv-2408.08294».reluActivation`, `Papers.«arxiv-2408.08294».rffActivation`,
  `Papers.«arxiv-2408.08294».randomFeatureDesignMatrix`,
  `Papers.«arxiv-2408.08294».reluDesignMatrix_not_injective_of_nonpos_halfspace`: random feature
  design matrices and early rank deficiency of ReLU features (`sec:RandomExamples`).

## Source correspondence

- Theorem `\label{thm:main}` (complete statement, `main.tex:558–566`, `580`, `690`):
  `Papers.«arxiv-2408.08294».gad_main_theorem`,
  `Papers.«arxiv-2408.08294».tendsto_l2_opNorm_aliasing_tailOp_ae`.
- Section `\ref{sec:GAD_overview}` (`main.tex:571–574`, interpolation threshold peak at `m = n`):
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_mono_of_linearIndependent`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_antitone_of_fullRowRank`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_le_threshold`,
  `Papers.«arxiv-2408.08294».exists_double_descent_peak_witness`.
- Section `\ref{sec:model_insufficiency}` (`main.tex:544`, antitone decay of `‖θ_U‖²`):
  `Papers.«arxiv-2408.08294».sq_norm_modelInsufficiency_antitone`,
  `Papers.«arxiv-2408.08294».tsum_sq_norm_modelInsufficiency_antitone`.
- Section `\ref{sec:RandomExamples}` (`main.tex:752–763`, `fig:belkin-MM-plot`):
  `Papers.«arxiv-2408.08294».reluActivation`, `Papers.«arxiv-2408.08294».rffActivation`,
  `Papers.«arxiv-2408.08294».randomFeatureDesignMatrix`,
  `Papers.«arxiv-2408.08294».reluDesignMatrix_not_injective_of_nonpos_halfspace`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2408_08294

/-! ### 1. Global Antitone Decay of Model Insufficiency -/

section ModelInsufficiencyAntitone

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-dimensional model insufficiency `‖θ_U(m)‖²` is antitone in `m ≤ N`. -/
theorem sq_norm_modelInsufficiency_antitone {N : ℕ} (θ : Fin N → 𝕜) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ N) :
    ‖(WithLp.toLp 2 (fun j : Fin (N - m₂) ↦ θ ⟨m₂ + j.1, by omega⟩) :
        EuclideanSpace 𝕜 (Fin (N - m₂)))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (fun j : Fin (N - m₁) ↦ θ ⟨m₁ + j.1, by omega⟩) :
        EuclideanSpace 𝕜 (Fin (N - m₁)))‖ ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := sq_norm_modelInsufficiency_step θ (m := m₁ + k) (by omega)
    have hnn : 0 ≤ ‖θ ⟨m₁ + k, by omega⟩‖ ^ 2 := sq_nonneg _
    have h1 : ‖(WithLp.toLp 2 (fun j : Fin (N - (m₁ + k + 1)) ↦
          θ ⟨m₁ + k + 1 + j.1, by omega⟩) :
        EuclideanSpace 𝕜 (Fin (N - (m₁ + k + 1))))‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (fun j : Fin (N - (m₁ + k)) ↦ θ ⟨m₁ + k + j.1, by omega⟩) :
        EuclideanSpace 𝕜 (Fin (N - (m₁ + k))))‖ ^ 2 := by
      linarith
    exact h1.trans (ih (by omega) (by omega))

/-- Infinite-dimensional (`ℓ²`) model insufficiency `∑' j, ‖θ (m + j)‖²` is antitone in `m`. -/
theorem tsum_sq_norm_modelInsufficiency_antitone (θ : ℕ → 𝕜)
    (hs : Summable fun k ↦ ‖θ k‖ ^ 2) :
    Antitone fun m : ℕ ↦ ∑' j : ℕ, ‖θ (m + j)‖ ^ 2 := by
  intro m₁ m₂ hm
  dsimp only
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := tsum_sq_norm_modelInsufficiency_step θ hs (m₁ + k)
    have hnn : 0 ≤ ‖θ (m₁ + k)‖ ^ 2 := sq_nonneg _
    have h1 : (∑' j : ℕ, ‖θ (m₁ + k + 1 + j)‖ ^ 2) ≤
        ∑' j : ℕ, ‖θ (m₁ + k + j)‖ ^ 2 := by
      linarith
    exact h1.trans (ih (by omega))

end ModelInsufficiencyAntitone

/-! ### 2. Double-Descent Peak at the Interpolation Threshold `m = n` -/

section InterpolationThresholdPeak

variable {𝕜 : Type*} [RCLike 𝕜]

/-- When the first `n` columns `φ 0, ..., φ (n - 1)` are linearly independent in `𝕜ⁿ`,
`‖M_TM(m)⁺‖` is nondecreasing for `m ≤ n`. -/
theorem l2_opNorm_pinv_prefixMatrix_mono_of_linearIndependent {n : ℕ} (φ : ℕ → Fin n → 𝕜)
    (hind : LinearIndependent 𝕜 fun k : Fin n ↦
      (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    ‖(prefixMatrix n φ m₁).pinv‖ ≤ ‖(prefixMatrix n φ m₂).pinv‖ := by
  have hstep : ∀ k : ℕ, k < n →
      ‖(prefixMatrix n φ k).pinv‖ ≤ ‖(prefixMatrix n φ (k + 1)).pinv‖ := by
    intro k hk
    refine l2_opNorm_pinv_prefixMatrix_ge_of_not_mem n φ k fun hmem ↦ ?_
    obtain ⟨x, hx⟩ := hmem
    have hlin : (prefixMatrix n φ k).toEuclideanLin x =
        ∑ j : Fin k, x j • (WithLp.toLp 2 (φ j.1) : EuclideanSpace 𝕜 (Fin n)) := by
      apply WithLp.ofLp_injective 2
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        prefixMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hlin] at hx
    let c : Fin n → 𝕜 := fun r ↦
      if hr : r.1 < k then x ⟨r.1, hr⟩ else if r.1 = k then -1 else 0
    have hsum0 : ∑ r : Fin n,
        c r • (WithLp.toLp 2 (φ r.1) : EuclideanSpace 𝕜 (Fin n)) = 0 := by
      let emb : Fin k ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      let kl : Fin n := ⟨k, hk⟩
      have hkl_not_mem : kl ∉ Finset.univ.image emb := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have hval : j.1 = k := congrArg Fin.val hj
        exact j.2.ne hval
      have hsplit : ∑ r : Fin n,
          c r • (WithLp.toLp 2 (φ r.1) : EuclideanSpace 𝕜 (Fin n)) =
          (∑ r ∈ insert kl (Finset.univ.image emb),
            c r • (WithLp.toLp 2 (φ r.1) : EuclideanSpace 𝕜 (Fin n))) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not ↦ ?_
        have hne_kl : r ≠ kl := fun h ↦
          hr_not (h ▸ Finset.mem_insert_self _ _)
        have hnot_lt : ¬ r.1 < k := fun hlt ↦
          hr_not (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))
        have hne_k : r.1 ≠ k := fun heq ↦ hne_kl (Fin.ext heq)
        simp [c, hnot_lt, hne_k]
      rw [hsplit, Finset.sum_insert hkl_not_mem, Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
      have hkl_term : c kl • (WithLp.toLp 2 (φ kl.1) : EuclideanSpace 𝕜 (Fin n)) =
          -(WithLp.toLp 2 (φ k) : EuclideanSpace 𝕜 (Fin n)) := by
        simp [c, kl]
      have hemb_sum : (∑ j : Fin k,
          c (emb j) • (WithLp.toLp 2 (φ (emb j).1) : EuclideanSpace 𝕜 (Fin n))) =
          ∑ j : Fin k, x j • (WithLp.toLp 2 (φ j.1) : EuclideanSpace 𝕜 (Fin n)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (emb j).1 < k := j.2
        simp only [c, dite_eq_left hj]
        rfl
      rw [hkl_term, hemb_sum, hx, neg_add_cancel]
    have hc0 := Fintype.linearIndependent_iff.mp hind c hsum0 ⟨k, hk⟩
    simp [c] at hc0
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : m₁ ≤ m₁ + d := Nat.le_add_right m₁ d
    exact (ih h1 (by omega)).trans (hstep (m₁ + d) (by omega))

/-- When `M_TM(n)` has full row rank `n`, `‖M_TM(m)⁺‖` is nonincreasing for all `m ≥ n`. -/
theorem l2_opNorm_pinv_prefixMatrix_antitone_of_fullRowRank {n : ℕ} (φ : ℕ → Fin n → 𝕜)
    (hrank : (prefixMatrix n φ n).rank = n) {m₁ m₂ : ℕ} (hn : n ≤ m₁) (hm : m₁ ≤ m₂) :
    ‖(prefixMatrix n φ m₂).pinv‖ ≤ ‖(prefixMatrix n φ m₁).pinv‖ := by
  have hstep : ∀ k : ℕ, n ≤ k →
      ‖(prefixMatrix n φ (k + 1)).pinv‖ ≤ ‖(prefixMatrix n φ k).pinv‖ := by
    intro k hk
    have hfull : (prefixMatrix n φ k).rank = n := by
      have hle1 : (prefixMatrix n φ n).rank ≤ (prefixMatrix n φ k).rank := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
          Matrix.rank_eq_finrank_range_toEuclideanLin]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, rfl⟩
        refine ⟨WithLp.toLp 2 fun j : Fin k ↦ if h : j.1 < n then x ⟨j.1, h⟩ else 0, ?_⟩
        apply WithLp.ofLp_injective 2
        ext i
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, prefixMatrix_apply]
        let emb : Fin n ↪ Fin k := ⟨fun j ↦ ⟨j.1, by omega⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have heq_img : ∑ j ∈ Finset.image emb Finset.univ,
            (φ j.1 i * if h : j.1 < n then x.ofLp ⟨j.1, h⟩ else 0) =
            ∑ j : Fin n, φ j.1 i * x.ofLp j := by
          rw [Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : (emb j).1 < n := j.2
          simp only [emb, dite_eq_left hj]
          rfl
        rw [← heq_img]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj_ge : ¬ j.1 < n := fun hjn ↦
          hj (Finset.mem_image.mpr ⟨⟨j.1, hjn⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hj_ge]
      have hle2 : (prefixMatrix n φ k).rank ≤ n := by
        simpa only [Fintype.card_fin] using (prefixMatrix n φ k).rank_le_card_height
      omega
    have htop : LinearMap.range (prefixMatrix n φ k).toEuclideanLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hfull, finrank_euclideanSpace_fin]
    exact l2_opNorm_pinv_prefixMatrix_le_of_mem n φ k (htop ▸ Submodule.mem_top)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : m₁ ≤ m₁ + d := Nat.le_add_right m₁ d
    exact (hstep (m₁ + d) (by omega)).trans (ih h1)

/-- **Double-descent peak at `m = n`**: when the first `n` columns are linearly independent,
`‖M_TM(m)⁺‖ ≤ ‖M_TM(n)⁺‖` for every `m : ℕ` (both `m ≤ n` and `m ≥ n`). -/
theorem l2_opNorm_pinv_prefixMatrix_le_threshold {n : ℕ} (φ : ℕ → Fin n → 𝕜)
    (hind : LinearIndependent 𝕜 fun k : Fin n ↦
      (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    (m : ℕ) :
    ‖(prefixMatrix n φ m).pinv‖ ≤ ‖(prefixMatrix n φ n).pinv‖ := by
  rcases le_total m n with hm | hm
  · exact l2_opNorm_pinv_prefixMatrix_mono_of_linearIndependent φ hind hm le_rfl
  · have hinj : Function.Injective (prefixMatrix n φ n).toEuclideanLin := by
      intro x y hxy
      suffices h0 : x - y = 0 from sub_eq_zero.mp h0
      have hv : (prefixMatrix n φ n).toEuclideanLin (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hsum : ∑ j : Fin n,
          (x - y) j • (WithLp.toLp 2 (φ j.1) : EuclideanSpace 𝕜 (Fin n)) = 0 := by
        apply WithLp.ofLp_injective 2
        ext i
        have hvi : ((prefixMatrix n φ n).toEuclideanLin (x - y)) i = 0 :=
          congrArg (fun v ↦ v i) hv
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          prefixMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hvi ⊢
        simpa only [mul_comm] using hvi
      have hc0 := Fintype.linearIndependent_iff.mp hind (fun j ↦ (x - y) j) hsum
      apply WithLp.ofLp_injective 2
      ext j
      exact hc0 j
    have hrank : (prefixMatrix n φ n).rank = n := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
        finrank_euclideanSpace_fin]
    exact l2_opNorm_pinv_prefixMatrix_antitone_of_fullRowRank φ hrank le_rfl hm

/-- Non-degenerate `n = 2` witness exhibiting a strict double-descent peak at `m = 2`:
`‖M_TM(1)⁺‖ = 1`, `‖M_TM(2)⁺‖ > 1` (`‖M_TM(2)⁺‖ = 10√2`), and `‖M_TM(m)⁺‖ ≤ ‖M_TM(2)⁺‖`
for all `m : ℕ`, with columns `φ₀ = (1, 0)ᵀ`, `φ₁ = (1, 1/10)ᵀ`, `φ₂ = (0, 1)ᵀ`. -/
theorem exists_double_descent_peak_witness :
    let φ : ℕ → Fin 2 → ℝ := fun k i ↦
      if k = 0 then (if i = 0 then 1 else 0)
      else if k = 1 then (if i = 0 then 1 else 1 / 10)
      else if i = 0 then 0 else 1
    ‖(prefixMatrix 2 φ 1).pinv‖ = 1 ∧
      1 < ‖(prefixMatrix 2 φ 2).pinv‖ ∧
      ∀ m : ℕ, ‖(prefixMatrix 2 φ m).pinv‖ ≤ ‖(prefixMatrix 2 φ 2).pinv‖ := by
  intro φ
  have hind : LinearIndependent ℝ fun k : Fin 2 ↦
      (WithLp.toLp 2 (φ k.1) : EuclideanSpace ℝ (Fin 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (∑ k : Fin 2, c k • (WithLp.toLp 2 (φ k.1) : EuclideanSpace ℝ (Fin 2))) 0 = 0 :=
      congrArg (fun v ↦ v 0) hc
    have h1 : (∑ k : Fin 2, c k • (WithLp.toLp 2 (φ k.1) : EuclideanSpace ℝ (Fin 2))) 1 = 0 :=
      congrArg (fun v ↦ v 1) hc
    simp [Fin.sum_univ_two, φ] at h0 h1
    have hc1 : c 1 = 0 := by linarith
    have hc0 : c 0 = 0 := by linarith
    intro i
    fin_cases i <;> assumption
  have h1 : ‖(prefixMatrix 2 φ 1).pinv‖ = 1 := by
    have hpinv : (prefixMatrix 2 φ 1).pinv = (prefixMatrix 2 φ 1)ᵀ := by
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [prefixMatrix_apply, Matrix.mul_apply, φ]
      · ext i j; fin_cases i; fin_cases j <;>
          simp [prefixMatrix_apply, Matrix.mul_apply, φ]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [prefixMatrix_apply, Matrix.mul_apply, φ]
      · ext i j; fin_cases i; fin_cases j;
          simp [prefixMatrix_apply, Matrix.mul_apply, φ]
    rw [Matrix.l2_opNorm_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (prefixMatrix 2 φ 1).pinv x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
        have hcalc : ∑ i : Fin 1, ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
            LinearMap.toContinuousLinearMap) (prefixMatrix 2 φ 1)ᵀ x i‖ ^ 2 = x 0 ^ 2 := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            prefixMatrix_apply, φ]
        rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hpinv, hcalc,
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg x))).mp hsq
    · let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he : ‖e‖ = 1 := by
        have hsq : ‖e‖ ^ 2 = 1 := by simp [e, EuclideanSpace.norm_sq_eq]
        exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith [norm_nonneg e]
      have hval : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (prefixMatrix 2 φ 1).pinv e‖ = 1 := by
        have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
            (prefixMatrix 2 φ 1).pinv e‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, hpinv]
          simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            prefixMatrix_apply, φ]
        have hnn : 0 ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
            (prefixMatrix 2 φ 1).pinv e‖ := norm_nonneg _
        exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith
      have hle := (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        (prefixMatrix 2 φ 1).pinv).le_opNorm e
      rwa [he, mul_one, hval] at hle
  have h2_gt : 1 < ‖(prefixMatrix 2 φ 2).pinv‖ := by
    let M2 := prefixMatrix 2 φ 2
    let Minv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -10) else (if j = 0 then 0 else 10)
    have hmul1 : M2 * Minv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M2, Minv, prefixMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, φ]
    have hmul2 : Minv * M2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M2, Minv, prefixMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, φ]
    have hpinv2 : M2.pinv = Minv := by
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hmul1, Matrix.one_mul]
      · rw [hmul2, Matrix.one_mul]
      · rw [hmul1]; exact Matrix.isHermitian_one
      · rw [hmul2]; exact Matrix.isHermitian_one
    let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
    have he2 : ‖e2‖ = 1 := by
      have hsq : ‖e2‖ ^ 2 = 1 := by simp [e2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith [norm_nonneg e2]
    have hle := (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      M2.pinv).le_opNorm e2
    rw [he2, mul_one, ← Matrix.l2_opNorm_def] at hle
    have hval_sq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        M2.pinv e2‖ ^ 2 = 200 := by
      rw [EuclideanSpace.norm_sq_eq, hpinv2]
      simp [e2, Minv, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    have hgt : 1 < ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        M2.pinv e2‖ := by
      nlinarith [norm_nonneg
        (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M2.pinv e2)]
    exact hgt.trans_le hle
  exact ⟨h1, h2_gt, l2_opNorm_pinv_prefixMatrix_le_threshold φ hind⟩

end InterpolationThresholdPeak

/-! ### 3. Capstone Bundled Theorem -/

section CapstoneMainTheorem

/-- **Almost-sure aliasing decay for infinite-dimensional `ℓ²` tails**: for i.i.d. columns `φ_i`
with integrable positive-definite second moment `Σ₀ = 𝔼[φ₀ φ₀ᵀ]` and any samplewise bounded
training-row operator `M_T : Ω → (ℓ²(ℕ, ℝ) →L[ℝ] ℝⁿ)`, `‖M_TM(m)⁺ ∘ tailOp (M_T ω) m‖ → 0`
almost surely as `m → ∞` with no auxiliary uniform-bound assumption. -/
theorem tendsto_l2_opNorm_aliasing_tailOp_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef)
    (M_T : Ω → (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦
      ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
        (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (tailOp (M_T ω) m)‖) atTop (𝓝 0) := by
  filter_upwards [tendsto_l2_opNorm_pinv_prefixMatrix_ae φ hint hindep hident hSigma] with ω hω
  refine squeeze_zero (g := fun m ↦ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_T ω‖)
    (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa only [zero_mul] using hω.mul_const ‖M_T ω‖)
  calc ‖(((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
          (prefixMatrix n (fun k ↦ φ k ω) m).pinv).comp (tailOp (M_T ω) m)‖
      ≤ ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
            (prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖tailOp (M_T ω) m‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖tailOp (M_T ω) m‖ := by
        rw [← Matrix.l2_opNorm_def]
    _ ≤ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ * ‖M_T ω‖ :=
        mul_le_mul_of_nonneg_left (norm_tailOp_le (M_T ω) m) (norm_nonneg _)

/-- **Main Theorem of Generalized Aliasing Decomposition**: moving one column out of `M_TU` and
into `M_TM` (1) never increases `‖M_TU‖` (for both finite truncations `tailMatrix` and
infinite-dimensional `ℓ²` tails `tailOp`), (2a) cannot decrease `‖M_TM⁺‖` when the added column is
linearly independent of the existing columns of `M_TM`, (2b) cannot increase `‖M_TM⁺‖` when the
added column lies in the column space of `M_TM`, and (3) for i.i.d. random columns with integrable
positive-definite second moment `Σ₀ = 𝔼[φ₀ φ₀ᵀ]`, `‖M_TM(m)⁺‖ → 0` almost surely as `m → ∞`. -/
theorem gad_main_theorem {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} (φ : ℕ → Ω → (Fin n → ℝ))
    (hint : Integrable (fun ω ↦ Matrix.vecMulVec (φ 0 ω) (φ 0 ω)) μ)
    (hindep : Pairwise fun i j ↦ φ i ⟂ᵢ[μ] φ j)
    (hident : ∀ i, IdentDistrib (φ i) (φ 0) μ μ)
    (hSigma : (∫ ω', Matrix.vecMulVec (φ 0 ω') (φ 0 ω') ∂μ).PosDef) :
    (∀ ω : Ω, ∀ N : ℕ, Antitone fun m ↦ ‖tailMatrix n (fun k ↦ φ k ω) N m‖) ∧
      (∀ M_T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin n),
        Antitone fun m ↦ ‖tailOp M_T m‖) ∧
      (∀ ω : Ω, ∀ m : ℕ,
        (WithLp.toLp 2 (φ m ω) : EuclideanSpace ℝ (Fin n)) ∉
            LinearMap.range (prefixMatrix n (fun k ↦ φ k ω) m).toEuclideanLin →
          ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖ ≤
            ‖(prefixMatrix n (fun k ↦ φ k ω) (m + 1)).pinv‖) ∧
      (∀ ω : Ω, ∀ m : ℕ,
        (WithLp.toLp 2 (φ m ω) : EuclideanSpace ℝ (Fin n)) ∈
            LinearMap.range (prefixMatrix n (fun k ↦ φ k ω) m).toEuclideanLin →
          ‖(prefixMatrix n (fun k ↦ φ k ω) (m + 1)).pinv‖ ≤
            ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun m : ℕ ↦ ‖(prefixMatrix n (fun k ↦ φ k ω) m).pinv‖) atTop (𝓝 0)) :=
  ⟨fun ω N ↦ l2_opNorm_tailMatrix_antitone n (fun k ↦ φ k ω) N,
    fun M_T ↦ norm_tailOp_antitone M_T,
    fun ω ↦ l2_opNorm_pinv_prefixMatrix_ge_of_not_mem n (fun k ↦ φ k ω),
    fun ω ↦ l2_opNorm_pinv_prefixMatrix_le_of_mem n (fun k ↦ φ k ω),
    tendsto_l2_opNorm_pinv_prefixMatrix_ae φ hint hindep hident hSigma⟩

end CapstoneMainTheorem

/-! ### 4. Random Feature Models and Early Rank Deficiency of ReLU -/

section RandomFeatureModels

/-- ReLU activation `σ(x) = max 0 x`. -/
def reluActivation (x : ℝ) : ℝ := max 0 x

/-- Defining equation for `reluActivation`. -/
theorem reluActivation_def : reluActivation = fun x : ℝ ↦ max 0 x := by rfl

@[simp, grind =]
theorem reluActivation_apply (x : ℝ) : reluActivation x = max 0 x := by rfl

/-- Random Fourier feature activation `σ(x) = exp(i π x)`. -/
noncomputable def rffActivation (x : ℝ) : ℂ := Complex.exp (Real.pi * Complex.I * x)

/-- Defining equation for `rffActivation`. -/
theorem rffActivation_def :
    rffActivation = fun x : ℝ ↦ Complex.exp (Real.pi * Complex.I * x) := by rfl

@[simp, grind =]
theorem rffActivation_apply (x : ℝ) :
    rffActivation x = Complex.exp (Real.pi * Complex.I * x) := by rfl

/-- Random feature design matrix `(M_TM)_{i,k} = σ(⟪t_i, v_k⟫)`. -/
noncomputable def randomFeatureDesignMatrix {𝕜 : Type*} {d n m : ℕ} (σ : ℝ → 𝕜)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i k ↦ σ ⟪t i, v k.1⟫_ℝ

/-- Defining equation for `randomFeatureDesignMatrix`. -/
theorem randomFeatureDesignMatrix_def {𝕜 : Type*} {d n m : ℕ} (σ : ℝ → 𝕜)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin d)) :
    randomFeatureDesignMatrix (m := m) σ t v = Matrix.of fun i k ↦ σ ⟪t i, v k.1⟫_ℝ := by rfl

@[simp, grind =]
theorem randomFeatureDesignMatrix_apply {𝕜 : Type*} {d n m : ℕ} (σ : ℝ → 𝕜)
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (k : Fin m) :
    randomFeatureDesignMatrix (m := m) σ t v i k = σ ⟪t i, v k.1⟫_ℝ := by rfl

/-- **Early rank deficiency of ReLU random features**: whenever some feature direction `v_k`
(`k < m`) satisfies `⟪t_i, v_k⟫ ≤ 0` for all `n` training points `t_i`, column `k` of the ReLU
design matrix vanishes identically, so `M_TM(m)` fails to be injective and has data insufficiency
norm `‖P_N‖ = 1` even when `m ≤ n`. -/
theorem reluDesignMatrix_not_injective_of_nonpos_halfspace {d n m : ℕ}
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (v : ℕ → EuclideanSpace ℝ (Fin d))
    {k : Fin m} (hk : ∀ i : Fin n, ⟪t i, v k.1⟫_ℝ ≤ 0) :
    ¬ Function.Injective (randomFeatureDesignMatrix (m := m) reluActivation t v).toEuclideanLin ∧
      ‖1 - (randomFeatureDesignMatrix (m := m) reluActivation t v).pinv *
        randomFeatureDesignMatrix (m := m) reluActivation t v‖ = 1 := by
  let M := randomFeatureDesignMatrix (m := m) reluActivation t v
  let e : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have he_ne : e ≠ 0 := by
    intro h0
    have hk0 : e k = (0 : EuclideanSpace ℝ (Fin m)) k := congrArg (fun x ↦ x k) h0
    simp [e] at hk0
  have hMe : M.toEuclideanLin e = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    change (M *ᵥ e.ofLp) i = 0
    simp only [M, Matrix.mulVec, dotProduct, randomFeatureDesignMatrix_apply, reluActivation_apply,
      e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, max_eq_left (hk i)]
  have hnot : ¬ Function.Injective M.toEuclideanLin := fun hinj ↦
    he_ne (hinj (hMe.trans (map_zero M.toEuclideanLin).symm))
  have hproj : (1 - M.pinv * M).toEuclideanLin =
      (LinearMap.ker M.toEuclideanLin).starProjection.toLinearMap :=
    one_sub_pinv_mul_toEuclideanLin_eq_starProjection_ker M
  have hker : LinearMap.ker M.toEuclideanLin ≠ ⊥ := fun hbot ↦
    hnot ((LinearMap.ker_eq_bot (f := M.toEuclideanLin)).mp hbot)
  rw [Matrix.l2_opNorm_def]
  have hclm : ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (1 - M.pinv * M) = (LinearMap.ker M.toEuclideanLin).starProjection := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    exact congrArg (fun f ↦ f x) hproj
  rw [hclm]
  exact ⟨hnot, Submodule.norm_starProjection _ hker⟩

end RandomFeatureModels

end Papers.arxiv_2408_08294
