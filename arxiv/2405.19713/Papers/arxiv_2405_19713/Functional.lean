module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Section 4.0 and 4.1 (Abelian Means): Functional Matrix Summation Methods

Formalization of Section 4.0 (`thm:functionalCharacterization`) and Section 4.1 Corollary 4.3
(regularity of matrix Abelian means for arbitrary non-commuting Loewner-increasing positive
definite weights) of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series*
(`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.functional_summation_regular`: regularity of left-multiplicative
  functional matrix summation methods for any filter `l ≤ 𝓟 Ω` with `l.NeBot` (Theorem 4.1).
* `Papers.arxiv_2405_19713.functional_summation_regular_right`: right-multiplicative
  counterpart of Theorem 4.1.
* `Papers.arxiv_2405_19713.functional_summation_regular_nhdsWithin` and
  `Papers.arxiv_2405_19713.functional_summation_regular_atTop`: specializations to
  `x_* ∈ closure Ω` and `x_* = ∞`.
* `Papers.arxiv_2405_19713.sum_norm_exp_neg_sub_le`: uniform `4 d` total-variation bound
  `∑_{k=0}^{N-1} ‖exp (-x P_k) - exp (-x P_{k+1})‖ ≤ 4 d` for arbitrary non-commuting
  `0 ≺ P_0 ≺ P_1 ≺ ⋯`, proved via Duhamel's formula and unitary diagonalization.
* `Papers.arxiv_2405_19713.abelianMeanSummable_of_convSummable`: regularity of matrix Abelian
  means (Corollary 4.3).

## Source correspondence

Corresponds to Section 4.0 (Theorem 4.1, lines 629–698) and Section 4.1 Corollary 4.3
(lines 699–725) of `arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix MeasureTheory

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

private theorem l2_opNorm_sq_le_sum_normSq_conj_unitary {d : ℕ}
    (M U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (@Norm.norm (Matrix (Fin d) (Fin d) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm M) ^ 2 ≤
      ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * M * U) i j‖ ^ 2 := by
  have h1 : @Norm.norm (Matrix (Fin d) (Fin d) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm M ≤
      ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
    rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hx : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M x :
        EuclideanSpace ℂ (Fin d)) = (EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ x.ofLp) := rfl
    rw [hx, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ‖((EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ x.ofLp)).ofLp i‖ ≤
        ∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖ := by
      simpa [Matrix.mulVec, dotProduct, norm_mul] using
        norm_sum_le (Finset.univ : Finset (Fin d)) fun j ↦ M i j * x.ofLp j
    have hcs : (∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 ≤
        (∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖x.ofLp j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖)
    have hsq1 : ‖((EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ x.ofLp)).ofLp i‖ ^ 2 ≤
        (∑ j : Fin d, Complex.normSq (M i j)) * ‖x‖ ^ 2 := by
      have h' : ‖((EuclideanSpace.equiv (Fin d) ℂ).symm (M *ᵥ x.ofLp)).ofLp i‖ ^ 2 ≤
          (∑ j : Fin d, ‖M i j‖ ^ 2) * (∑ j : Fin d, ‖x.ofLp j‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) hrow 2).trans hcs
      simpa only [Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq] using h'
    exact hsq1
  have hnonneg :
      0 ≤ @Norm.norm (Matrix (Fin d) (Fin d) ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm M := by
    rw [Matrix.l2_opNorm_def]
    exact norm_nonneg _
  have hsq : (@Norm.norm (Matrix (Fin d) (Fin d) ℂ)
      Matrix.instL2OpNormedAddCommGroup.toNorm M) ^ 2 ≤ ‖M‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg M]) h1
  rw [← Matrix.frobenius_norm_sq_conj_unitary U M hU, Matrix.frobenius_norm_sq_eq_sum_normSq] at hsq
  simpa only [Complex.normSq_eq_norm_sq] using hsq

end FrobeniusBridge

open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### Section 4.0: Functional Matrix Summation (Theorem 4.1) -/

private theorem partialSum_mul_sub_eq_abp {d : ℕ}
    (D : ℕ → Matrix (Fin d) (Fin d) ℂ) (A S : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (L : Matrix (Fin d) (Fin d) ℂ) (hS0 : S 0 = A 0)
    (hSsucc : ∀ k, S (k + 1) = S k + A (k + 1)) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), D k * A k) - L =
      (D 0 - 1) * L +
        (∑ k ∈ Finset.range n, (D k - D (k + 1)) * (S k - L)) +
        D n * (S n - L) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero, ← hS0]
    noncomm_ring
  | succ n ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm, ih, Finset.sum_range_succ]
    have hA : A (n + 1) = S (n + 1) - S n := eq_sub_of_add_eq' (hSsucc n).symm
    rw [hA]
    noncomm_ring

private theorem norm_le_of_bounded_diff_sum {d : ℕ}
    (D : ℕ → Matrix (Fin d) (Fin d) ℂ) {η₀ η₁ : ℝ}
    (h0 : ‖D 0‖ ≤ η₀)
    (h1 : Summable (fun k ↦ ‖D k - D (k + 1)‖) ∧ ∑' k, ‖D k - D (k + 1)‖ < η₁) (n : ℕ) :
    ‖D n‖ ≤ η₀ + η₁ := by
  have htel : ‖D n‖ ≤ ‖D 0‖ + ∑ k ∈ Finset.range n, ‖D k - D (k + 1)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have htri : ‖D (n + 1)‖ ≤ ‖D n‖ + ‖D n - D (n + 1)‖ := by
        calc ‖D (n + 1)‖ = ‖D n - (D n - D (n + 1))‖ := by simp
          _ ≤ ‖D n‖ + ‖D n - D (n + 1)‖ := norm_sub_le _ _
      linarith
  have hpart : ∑ k ∈ Finset.range n, ‖D k - D (k + 1)‖ ≤ ∑' k, ‖D k - D (k + 1)‖ :=
    h1.1.sum_le_tsum (Finset.range n) fun k _ ↦ norm_nonneg _
  linarith [h1.2]

private theorem l2_opNorm_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ‖Mᵀ‖ = ‖M‖ := by
  have hmulVec : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
      Xᵀ *ᵥ v = star (Xᴴ *ᵥ star v) := fun X v ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
  have hop : ∀ A : Matrix (Fin d) (Fin d) ℂ, ‖Aᵀ‖ ≤ ‖A‖ := fun A ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    have hv_norm : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (star v.ofLp)‖ = ‖v‖ := by
      simp [EuclideanSpace.norm_eq]
    have hres_norm : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (Aᵀ *ᵥ v.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (Aᴴ *ᵥ star v.ofLp)‖ := by
      rw [hmulVec A v.ofLp]
      simp [EuclideanSpace.norm_eq]
    change ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (Aᵀ *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖
    rw [hres_norm, ← Matrix.l2_opNorm_conjTranspose A, ← hv_norm]
    exact Matrix.l2_opNorm_mulVec Aᴴ ((EuclideanSpace.equiv (Fin d) ℂ).symm (star v.ofLp))
  exact le_antisymm (hop M) (by simpa [Matrix.transpose_transpose] using hop Mᵀ)

private noncomputable def transposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun c M ↦ Matrix.transpose_smul c M }

/-- **Theorem 4.1** (`thm:functionalCharacterization`, left-multiplicative form):
under uniform boundedness `(i)` of `D 0`, convergence `(ii)` of each `D k` to `1` along a `NeBot`
filter `l ≤ 𝓟 Ω`, and uniform `ℓ¹` variation bound `(iii)` on `k ↦ D k x - D (k + 1) x`, every
conventionally summable matrix series `A` with sum `S` yields a sequence `k ↦ D k x * A k`
conventionally summable at every `x : Ω` whose sum defines `F ∈ C_b(Ω)^{d × d}` tending to `S`
along `comap Subtype.val l`. -/
theorem functional_summation_regular {d : ℕ} {Ω : Set ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓟 Ω) (hl_ne : l.NeBot)
    (D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ))
    (h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀)
    (h2 : ∀ k, Tendsto (fun x : Ω ↦ D k x) (Filter.comap Subtype.val l) (𝓝 1))
    (h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    (Filter.comap (Subtype.val : Ω → ℝ) l).NeBot ∧
      (∀ x : Ω, ∃ L, ConvSummable (fun k ↦ D k x * A k) L) ∧
      ∃ F : BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ),
        (∀ x : Ω, F x = convSum (fun k ↦ D k x * A k)) ∧
        Tendsto F (Filter.comap Subtype.val l) (𝓝 S) := by
  have hcomap_ne : (Filter.comap (Subtype.val : Ω → ℝ) l).NeBot :=
    Filter.comap_neBot fun t ht ↦ by
      obtain ⟨x, hxt, hxΩ⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem ht (hl (Filter.mem_principal_self Ω)))
      exact ⟨⟨x, hxΩ⟩, hxt⟩
  obtain ⟨η₀, hη₀, hD0⟩ := h1
  obtain ⟨η₁, hη₁, hDvar⟩ := h3
  have hS_lim : Tendsto (partialSum A) atTop (𝓝 S) := convSummable_iff.mp hA
  have hD_bdd : ∀ x : Ω, ∀ n : ℕ, ‖D n x‖ ≤ η₀ + η₁ := fun x n ↦
    norm_le_of_bounded_diff_sum (fun k ↦ D k x) (hD0 x) (hDvar x) n
  let g : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ) :=
    fun n ↦ ∑ k ∈ Finset.range (n + 1), D k * BoundedContinuousFunction.const Ω (A k)
  have hg_apply : ∀ n (x : Ω), g n x = partialSum (fun k ↦ D k x * A k) n := fun n x ↦ by
    rw [partialSum_def]
    simp [g]
  have h_abp : ∀ (x : Ω) (n : ℕ), g n x - S =
      (D 0 x - 1) * S +
        (∑ k ∈ Finset.range n, (D k x - D (k + 1) x) * (partialSum A k - S)) +
        D n x * (partialSum A n - S) := fun x n ↦ by
    rw [hg_apply, partialSum_def]
    exact partialSum_mul_sub_eq_abp (fun k ↦ D k x) A (partialSum A) S
      (partialSum_zero A) (partialSum_succ A) n
  have h_cauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (η₀ + η₁) + η₁ + 1)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS_lim δ hδ_pos
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    wlog hmn : m ≤ n generalizing n m
    · rw [dist_comm]
      exact this m hm n hn (le_of_not_ge hmn)
    have hle : dist (g n) (g m) ≤ (2 * (η₀ + η₁) + η₁) * δ := by
      rw [BoundedContinuousFunction.dist_le (by positivity)]
      intro x
      rw [dist_eq_norm]
      have hdiff : g n x - g m x =
          (∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)) +
            D n x * (partialSum A n - S) - D m x * (partialSum A m - S) := by
        have h1_eq := h_abp x n
        have h2_eq := h_abp x m
        have hIco : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) hmn
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
          rw [Finset.range_eq_Ico]
          exact Finset.Ico_disjoint_Ico_consecutive 0 m n
        have hsum_split :
            ∑ k ∈ Finset.range n, (D k x - D (k + 1) x) * (partialSum A k - S) =
              (∑ k ∈ Finset.range m, (D k x - D (k + 1) x) * (partialSum A k - S)) +
                (∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)) := by
          rw [← hIco, Finset.sum_union hdisj]
        calc g n x - g m x = (g n x - S) - (g m x - S) := by abel
          _ = _ := by rw [h1_eq, h2_eq, hsum_split]; abel
      have hS_bd : ∀ k, N ≤ k → ‖partialSum A k - S‖ < δ := fun k hk ↦ by
        simpa [dist_eq_norm] using hN k hk
      have hterm_n : ‖D n x * (partialSum A n - S)‖ ≤ (η₀ + η₁) * δ := by
        calc ‖D n x * (partialSum A n - S)‖
            ≤ ‖D n x‖ * ‖partialSum A n - S‖ := norm_mul_le _ _
          _ ≤ (η₀ + η₁) * δ := mul_le_mul (hD_bdd x n) (le_of_lt (hS_bd n hn))
              (norm_nonneg _) (by positivity)
      have hterm_m : ‖D m x * (partialSum A m - S)‖ ≤ (η₀ + η₁) * δ := by
        calc ‖D m x * (partialSum A m - S)‖
            ≤ ‖D m x‖ * ‖partialSum A m - S‖ := norm_mul_le _ _
          _ ≤ (η₀ + η₁) * δ := mul_le_mul (hD_bdd x m) (le_of_lt (hS_bd m hm))
              (norm_nonneg _) (by positivity)
      have hsum_bd :
          ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖ ≤ η₁ * δ := by
        calc ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖
            ≤ ∑ k ∈ Finset.Ico m n, ‖(D k x - D (k + 1) x) * (partialSum A k - S)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Ico m n, ‖D k x - D (k + 1) x‖ * δ := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkN : N ≤ k := le_trans hm (Finset.mem_Ico.mp hk).1
              exact (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_left (le_of_lt (hS_bd k hkN)) (norm_nonneg _))
          _ = (∑ k ∈ Finset.Ico m n, ‖D k x - D (k + 1) x‖) * δ := by rw [Finset.sum_mul]
          _ ≤ (∑' k, ‖D k x - D (k + 1) x‖) * δ := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ_pos)
              exact (hDvar x).1.sum_le_tsum (Finset.Ico m n) fun k _ ↦ norm_nonneg _
          _ ≤ η₁ * δ := mul_le_mul_of_nonneg_right (le_of_lt (hDvar x).2) (le_of_lt hδ_pos)
      calc ‖g n x - g m x‖
          ≤ ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S) +
                D n x * (partialSum A n - S)‖ + ‖D m x * (partialSum A m - S)‖ := by
            rw [hdiff]
            exact norm_sub_le _ _
        _ ≤ ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖ +
              ‖D n x * (partialSum A n - S)‖ + ‖D m x * (partialSum A m - S)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ η₁ * δ + (η₀ + η₁) * δ + (η₀ + η₁) * δ := by linarith
        _ = (2 * (η₀ + η₁) + η₁) * δ := by ring
    refine hle.trans_lt ?_
    calc (2 * (η₀ + η₁) + η₁) * δ
        < (2 * (η₀ + η₁) + η₁ + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ_pos
      _ = ε := by
          dsimp [δ]
          have hden : 2 * (η₀ + η₁) + η₁ + 1 ≠ 0 := by positivity
          field_simp [hden]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hpt : ∀ x : Ω, Tendsto (fun n ↦ g n x) atTop (𝓝 (F x)) := fun x ↦
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF).tendsto_at x
  have hconv : ∀ x : Ω, ConvSummable (fun k ↦ D k x * A k) (F x) := fun x ↦ by
    rw [convSummable_iff]
    exact (hpt x).congr (fun n ↦ hg_apply n x)
  refine ⟨hcomap_ne, fun x ↦ ⟨F x, hconv x⟩, F, fun x ↦ (hconv x).convSum_eq.symm, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * (η₀ + η₁ + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hS_lim δ hδ_pos
  let head : Ω → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    (D 0 x - 1) * S + ∑ k ∈ Finset.range m, (D k x - D (k + 1) x) * (partialSum A k - S)
  have hhead_lim : Tendsto head (Filter.comap Subtype.val l) (𝓝 0) := by
    have h0_lim : Tendsto (fun x : Ω ↦ (D 0 x - 1) * S) (Filter.comap Subtype.val l) (𝓝 0) := by
      have hsub : Tendsto (fun x : Ω ↦ D 0 x - 1) (Filter.comap Subtype.val l)
          (𝓝 ((1 : Matrix (Fin d) (Fin d) ℂ) - 1)) :=
        (h2 0).sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa using hsub.mul_const S
    have hsum_lim : Tendsto
        (fun x : Ω ↦ ∑ k ∈ Finset.range m, (D k x - D (k + 1) x) * (partialSum A k - S))
        (Filter.comap Subtype.val l) (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range m) fun k _ ↦
        (((h2 k).sub (h2 (k + 1))).mul_const (partialSum A k - S))
    simpa [head] using h0_lim.add hsum_lim
  have htail_le : ∀ x : Ω, ‖(F x - S) - head x‖ ≤ ε / 2 := fun x ↦ by
    have hlim_sub : Tendsto (fun n ↦ ‖(g n x - S) - head x‖) atTop
        (𝓝 ‖(F x - S) - head x‖) :=
      ((hpt x).sub tendsto_const_nhds |>.sub tendsto_const_nhds).norm
    refine le_of_tendsto hlim_sub ?_
    rw [eventually_atTop]
    refine ⟨m + 1, fun n hn ↦ ?_⟩
    have hIco : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega)
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive 0 m n
    have hdiff_eq : (g n x - S) - head x =
        (∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)) +
          D n x * (partialSum A n - S) := by
      rw [h_abp x n, ← hIco, Finset.sum_union hdisj]
      dsimp [head]
      abel
    have hS_bd : ∀ k, m ≤ k → ‖partialSum A k - S‖ < δ := fun k hk ↦ by
      simpa [dist_eq_norm] using hm k hk
    have h1_bd :
        ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖ ≤ η₁ * δ := by
      calc ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖
          ≤ ∑ k ∈ Finset.Ico m n, ‖(D k x - D (k + 1) x) * (partialSum A k - S)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico m n, ‖D k x - D (k + 1) x‖ * δ := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (le_of_lt (hS_bd k (Finset.mem_Ico.mp hk).1))
                (norm_nonneg _))
        _ = (∑ k ∈ Finset.Ico m n, ‖D k x - D (k + 1) x‖) * δ := by rw [Finset.sum_mul]
        _ ≤ (∑' k, ‖D k x - D (k + 1) x‖) * δ := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hδ_pos)
            exact (hDvar x).1.sum_le_tsum (Finset.Ico m n) fun k _ ↦ norm_nonneg _
        _ ≤ η₁ * δ := mul_le_mul_of_nonneg_right (le_of_lt (hDvar x).2) (le_of_lt hδ_pos)
    have h2_bd : ‖D n x * (partialSum A n - S)‖ ≤ (η₀ + η₁) * δ := by
      calc ‖D n x * (partialSum A n - S)‖
          ≤ ‖D n x‖ * ‖partialSum A n - S‖ := norm_mul_le _ _
        _ ≤ (η₀ + η₁) * δ := mul_le_mul (hD_bdd x n) (le_of_lt (hS_bd n (by omega)))
            (norm_nonneg _) (by positivity)
    rw [hdiff_eq]
    calc ‖(∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)) +
            D n x * (partialSum A n - S)‖
        ≤ ‖∑ k ∈ Finset.Ico m n, (D k x - D (k + 1) x) * (partialSum A k - S)‖ +
            ‖D n x * (partialSum A n - S)‖ := norm_add_le _ _
      _ ≤ η₁ * δ + (η₀ + η₁) * δ := add_le_add h1_bd h2_bd
      _ ≤ (2 * (η₀ + η₁ + 1)) * δ := by
          have hcoeff : η₁ + (η₀ + η₁) ≤ 2 * (η₀ + η₁ + 1) := by linarith
          calc η₁ * δ + (η₀ + η₁) * δ = (η₁ + (η₀ + η₁)) * δ := by ring
            _ ≤ (2 * (η₀ + η₁ + 1)) * δ := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hδ_pos)
      _ = ε / 2 := by
          dsimp [δ]
          have hden : η₀ + η₁ + 1 ≠ 0 := by positivity
          field_simp [hden]
          ring
  have hhead_ev : ∀ᶠ x : Ω in Filter.comap Subtype.val l, ‖head x‖ < ε / 2 := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hhead_lim) (ε / 2) (half_pos hε)
  filter_upwards [hhead_ev] with x hx
  rw [dist_eq_norm]
  calc ‖F x - S‖ = ‖((F x - S) - head x) + head x‖ := by simp
    _ ≤ ‖(F x - S) - head x‖ + ‖head x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (htail_le x) hx
    _ = ε := add_halves ε

/-- **Theorem 4.1 (right-multiplicative form)**: regularity of `∑_{k=0}^∞ A_k B_k(x)`. -/
theorem functional_summation_regular_right {d : ℕ} {Ω : Set ℝ} {l : Filter ℝ}
    (hl : l ≤ 𝓟 Ω) (hl_ne : l.NeBot)
    (D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ))
    (h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀)
    (h2 : ∀ k, Tendsto (fun x : Ω ↦ D k x) (Filter.comap Subtype.val l) (𝓝 1))
    (h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    (Filter.comap (Subtype.val : Ω → ℝ) l).NeBot ∧
      (∀ x : Ω, ∃ L, ConvSummable (fun k ↦ A k * D k x) L) ∧
      ∃ F : BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ),
        (∀ x : Ω, F x = convSum (fun k ↦ A k * D k x)) ∧
        Tendsto F (Filter.comap Subtype.val l) (𝓝 S) := by
  let T : Matrix (Fin d) (Fin d) ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ := transposeCLM d
  have hT_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ Mᵀ) := T.continuous
  let DT : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ) := fun k ↦
    { toFun := fun x ↦ (D k x)ᵀ
      continuous_toFun := hT_cont.comp (D k).continuous
      map_bounded' := by
        obtain ⟨C, hC⟩ := (D k).bounded
        refine ⟨C, fun x y ↦ ?_⟩
        simpa only [dist_eq_norm, ← Matrix.transpose_sub, l2_opNorm_transpose] using hC x y }
  have h1T : ∃ η₀ > 0, ∀ x : Ω, ‖DT 0 x‖ ≤ η₀ := by
    obtain ⟨η₀, hη₀, hD0⟩ := h1
    refine ⟨η₀, hη₀, fun x ↦ ?_⟩
    simpa [DT, l2_opNorm_transpose] using hD0 x
  have h2T : ∀ k, Tendsto (fun x : Ω ↦ DT k x) (Filter.comap Subtype.val l) (𝓝 1) := fun k ↦ by
    have h := (hT_cont.tendsto 1).comp (h2 k)
    have h1_eq : (1 : Matrix (Fin d) (Fin d) ℂ)ᵀ = 1 := Matrix.transpose_one
    rw [h1_eq] at h
    exact h
  have h3T : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖DT k x - DT (k + 1) x‖) ∧ ∑' k, ‖DT k x - DT (k + 1) x‖ < η₁ := by
    obtain ⟨η₁, hη₁, hDvar⟩ := h3
    refine ⟨η₁, hη₁, fun x ↦ ?_⟩
    have heq : (fun k ↦ ‖DT k x - DT (k + 1) x‖) = fun k ↦ ‖D k x - D (k + 1) x‖ := by
      ext k
      simp only [DT, BoundedContinuousFunction.coe_mk, ← Matrix.transpose_sub, l2_opNorm_transpose]
    rw [heq]
    exact hDvar x
  have hAT : ConvSummable (fun k ↦ (A k)ᵀ) Sᵀ := by
    rw [convSummable_iff]
    have hlim : Tendsto (fun n ↦ (partialSum A n)ᵀ) atTop (𝓝 Sᵀ) :=
      (hT_cont.tendsto S).comp (convSummable_iff.mp hA)
    refine hlim.congr fun n ↦ ?_
    simp [partialSum_def, Matrix.transpose_sum]
  obtain ⟨hcomap_ne, hconvT, FT, hFT_eq, hFT_lim⟩ :=
    functional_summation_regular hl hl_ne DT h1T h2T h3T hAT
  have htrans_conv : ∀ x : Ω,
      (∀ L, ConvSummable (fun k ↦ (D k x)ᵀ * (A k)ᵀ) L ↔
        ConvSummable (fun k ↦ A k * D k x) Lᵀ) := fun x L ↦ by
    constructor <;> intro h
    · rw [convSummable_iff]
      have hlim := (hT_cont.tendsto L).comp (convSummable_iff.mp h)
      refine hlim.congr fun n ↦ ?_
      simp [partialSum_def, Matrix.transpose_sum, Matrix.transpose_mul]
    · rw [convSummable_iff]
      have hlim := (hT_cont.tendsto Lᵀ).comp (convSummable_iff.mp h)
      refine hlim.congr fun n ↦ ?_
      simp [partialSum_def, Matrix.transpose_sum, Matrix.transpose_mul]
  let F : BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ) :=
    { toFun := fun x ↦ (FT x)ᵀ
      continuous_toFun := hT_cont.comp FT.continuous
      map_bounded' := by
        obtain ⟨C, hC⟩ := FT.bounded
        refine ⟨C, fun x y ↦ ?_⟩
        simpa only [dist_eq_norm, ← Matrix.transpose_sub, l2_opNorm_transpose] using hC x y }
  refine ⟨hcomap_ne, fun x ↦ ?_, F, fun x ↦ ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hconvT x
    exact ⟨Lᵀ, (htrans_conv x L).mp hL⟩
  · obtain ⟨L, hL⟩ := hconvT x
    have hFTx : FT x = L := by
      have h1_eq : FT x = convSum (fun k ↦ DT k x * (A k)ᵀ) := hFT_eq x
      rw [h1_eq]
      exact hL.convSum_eq
    have hFx : F x = Lᵀ := by simp [F, hFTx]
    have hL' : ConvSummable (fun k ↦ A k * D k x) Lᵀ := (htrans_conv x L).mp hL
    rw [hFx, hL'.convSum_eq]
  · have hlim := (hT_cont.tendsto Sᵀ).comp hFT_lim
    exact hlim.congr fun _ ↦ rfl

/-- **Theorem 4.1 (`nhdsWithin` specialization)**: regularity for a finite limit point
`x_* ∈ closure Ω`. -/
theorem functional_summation_regular_nhdsWithin {d : ℕ} {Ω : Set ℝ} {x_star : ℝ}
    (hx_star : x_star ∈ closure Ω)
    (D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ))
    (h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀)
    (h2 : ∀ k, Tendsto (fun x : Ω ↦ D k x) (Filter.comap Subtype.val (𝓝[Ω] x_star)) (𝓝 1))
    (h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    (Filter.comap (Subtype.val : Ω → ℝ) (𝓝[Ω] x_star)).NeBot ∧
      (∀ x : Ω, ∃ L, ConvSummable (fun k ↦ D k x * A k) L) ∧
      ∃ F : BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ),
        (∀ x : Ω, F x = convSum (fun k ↦ D k x * A k)) ∧
        Tendsto F (Filter.comap Subtype.val (𝓝[Ω] x_star)) (𝓝 S) :=
  functional_summation_regular inf_le_right
    (mem_closure_iff_nhdsWithin_neBot.mp hx_star) D h1 h2 h3 hA

/-- **Theorem 4.1 (`atTop` specialization)**: regularity for `x_* = ∞` when `Ω` is unbounded
above. -/
theorem functional_summation_regular_atTop {d : ℕ} {Ω : Set ℝ}
    (hΩ : ∀ M : ℝ, ∃ x ∈ Ω, M ≤ x)
    (D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ))
    (h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀)
    (h2 : ∀ k,
      Tendsto (fun x : Ω ↦ D k x) (Filter.comap Subtype.val (atTop ⊓ 𝓟 Ω)) (𝓝 1))
    (h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : ConvSummable A S) :
    (Filter.comap (Subtype.val : Ω → ℝ) (atTop ⊓ 𝓟 Ω)).NeBot ∧
      (∀ x : Ω, ∃ L, ConvSummable (fun k ↦ D k x * A k) L) ∧
      ∃ F : BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ),
        (∀ x : Ω, F x = convSum (fun k ↦ D k x * A k)) ∧
        Tendsto F (Filter.comap Subtype.val (atTop ⊓ 𝓟 Ω)) (𝓝 S) := by
  have hl_ne : (atTop ⊓ 𝓟 Ω).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨x, hxΩ, hxM⟩ := hΩ M
    exact ⟨x, hM x hxM, hxΩ⟩
  exact functional_summation_regular inf_le_right hl_ne D h1 h2 h3 hA

/-! ### Section 4.1: Uniform Total Variation Bound and Regularity of Abelian Means (Cor 4.3) -/

private theorem scalar_duhamel_integral_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b) ≤
      2 * Real.exp (-a / 2) / (1 + b) := by
  have h1b_pos : 0 < 1 + b := by linarith
  have hhalf : 1 + a / 2 ≤ Real.exp (a / 2) := by
    simpa [add_comm] using Real.add_one_le_exp (a / 2)
  have htwo_exp : 2 + a ≤ 2 * Real.exp (a / 2) := by linarith
  have hexp_split : Real.exp (-a) = Real.exp (-a / 2) / Real.exp (a / 2) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]
    congr 1
    ring
  by_cases hba : b ≤ a + 1
  · have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Real.exp (-s * a - (1 - s) * b) ≤ Real.exp (-a) := fun s hs ↦ by
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have harg : -s * a - (1 - s) * b ≤ -a := by nlinarith
      exact Real.exp_le_exp.mpr harg
    have hint_le : ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b) ≤ Real.exp (-a) := by
      have h1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * a - (1 - s) * b)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-a)) volume 0 1 :=
        intervalIntegrable_const
      calc ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b)
          ≤ ∫ _ in (0 : ℝ)..1, Real.exp (-a) :=
            intervalIntegral.integral_mono_on zero_le_one h1 h2 fun s hs ↦ hbound s hs
        _ = Real.exp (-a) := by simp
    have h1b_le : 1 + b ≤ 2 * Real.exp (a / 2) := by linarith
    refine hint_le.trans ?_
    rw [le_div_iff₀ h1b_pos, hexp_split, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    calc Real.exp (-a / 2) * (1 + b)
        ≤ Real.exp (-a / 2) * (2 * Real.exp (a / 2)) :=
          mul_le_mul_of_nonneg_left h1b_le (Real.exp_pos _).le
      _ = 2 * Real.exp (-a / 2) * Real.exp (a / 2) := by ring
  · have hba_gt : 1 < b - a := by linarith
    have hba_pos : 0 < b - a := by linarith
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.exp ((b - a) * t - b) / (b - a))
          (Real.exp (-s * a - (1 - s) * b)) s := fun s _ ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ (b - a) * t - b) (b - a) s := by
        simpa using ((hasDerivAt_id s).const_mul (b - a)).sub_const b
      have hcomp := (Real.hasDerivAt_exp ((b - a) * s - b)).comp s harg
      have hdiv := hcomp.div_const (b - a)
      refine hdiv.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hba_pos.ne']
      congr 1
      ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s * a - (1 - s) * b)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hint_le :
        ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b) ≤ Real.exp (-a) / (b - a) := by
      rw [hftc]
      have hneg : 0 ≤ Real.exp ((b - a) * 0 - b) / (b - a) := by positivity
      have h1_eq : (b - a) * 1 - b = -a := by ring
      rw [h1_eq]
      linarith
    have h1b_le : (1 + b) / (b - a) ≤ 2 * Real.exp (a / 2) := by
      have hsplit : (1 + b) / (b - a) = 1 + (1 + a) / (b - a) := by
        field_simp [hba_pos.ne']
        ring
      have hdiv_le : (1 + a) / (b - a) ≤ 1 + a :=
        div_le_self (by linarith) (le_of_lt hba_gt)
      linarith
    refine hint_le.trans ?_
    rw [le_div_iff₀ h1b_pos, div_mul_eq_mul_div, div_le_iff₀ hba_pos]
    have h1 : Real.exp (-a) * (1 + b) / (b - a) ≤ Real.exp (-a) * (2 * Real.exp (a / 2)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1b_le (Real.exp_pos _).le
    have h2 : Real.exp (-a) * (2 * Real.exp (a / 2)) = 2 * Real.exp (-a / 2) := by
      rw [hexp_split]
      have hne : Real.exp (a / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    rw [h2, div_le_iff₀ hba_pos] at h1
    exact h1

private theorem scalar_duhamel_integral_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b) ≤
      2 * Real.exp (-a / 2) / (1 + b) + 2 * Real.exp (-b / 2) / (1 + a) := by
  by_cases hab : a ≤ b
  · have h1 := scalar_duhamel_integral_le_of_le ha hab
    have h2 : 0 ≤ 2 * Real.exp (-b / 2) / (1 + a) := by positivity
    linarith
  · have hba : b ≤ a := le_of_not_ge hab
    have hsymm :
        ∫ s in (0 : ℝ)..1, Real.exp (-s * a - (1 - s) * b) =
          ∫ s in (0 : ℝ)..1, Real.exp (-s * b - (1 - s) * a) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ Real.exp (-s * b - (1 - s) * a)) 1 (a := 0) (b := 1)
      simp only [sub_zero, sub_self] at h
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h
      congr 1
      ring
    rw [hsymm]
    have h1 := scalar_duhamel_integral_le_of_le hb hba
    have h2 : 0 ≤ 2 * Real.exp (-a / 2) / (1 + b) := by positivity
    linarith

private theorem posDef_conj_unitary_func {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : (Uᴴ * A * U).PosDef := by
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmul : (Uᴴ * U).det = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hmul)
  exact hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU_unit)

private theorem posDef_ofReal_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) {x : ℝ} (hx : 0 < x) : ((x : ℂ) • A).PosDef := by
  have heq : (x : ℂ) • A = x • A := by simp
  rw [heq]
  exact hA.smul hx

private theorem posDef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (A + B).PosDef :=
  hA.add_posSemidef hB.posSemidef

private theorem matrix_exp_neg_diag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (μ : Fin d → ℝ) (c : ℂ) :
    NormedSpace.exp (c • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ)) =
      U * diagonal (fun i ↦ Complex.exp (c * (μ i : ℂ))) * Uᴴ := by
  let uU : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
    ⟨U, Uᴴ, by simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU,
      by simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU⟩
  have hsmul : c • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) =
      (uU : Matrix (Fin d) (Fin d) ℂ) * diagonal (fun i ↦ c * (μ i : ℂ)) *
        ((uU⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) := by
    have hdiag : c • diagonal (fun i ↦ (μ i : ℂ)) = diagonal (fun i ↦ c * (μ i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    calc c • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ)
        = (U * (c • diagonal (fun i ↦ (μ i : ℂ)))) * Uᴴ := by
          rw [← Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      _ = (uU : Matrix (Fin d) (Fin d) ℂ) * diagonal (fun i ↦ c * (μ i : ℂ)) *
            ((uU⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) := by
          rw [hdiag]
          rfl
  rw [hsmul, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2
  ext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

private theorem matrix_inv_one_add_diag {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i) :
    (1 + U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ)⁻¹ =
      U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)⁻¹) * Uᴴ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine Matrix.inv_eq_right_inv ?_
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) + U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ =
      U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * Uᴴ := by
    calc (1 : Matrix (Fin d) (Fin d) ℂ) + U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ
        = U * 1 * Uᴴ + U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by rw [Matrix.mul_one, hUU]
      _ = U * (1 + diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  rw [h1]
  calc (U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)⁻¹) * Uᴴ)
      = U * (diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * (Uᴴ * U) *
          diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)⁻¹)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) *
          diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)⁻¹)) * Uᴴ := by
          rw [hUU', Matrix.mul_one]
    _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            have hne : ((1 + μ i : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by linarith [hμ i] : 1 + μ i ≠ 0)
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            exact mul_inv_cancel₀ hne
          · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hUU]

private theorem trace_conj_unitary_diagonal_mul {d : ℕ} (U H : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    (U * diagonal v * Uᴴ * H).trace = ∑ i : Fin d, v i * (Uᴴ * H * U) i i := by
  calc (U * diagonal v * Uᴴ * H).trace
      = ((U * diagonal v) * (Uᴴ * H)).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᴴ * H * (U * diagonal v)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * H * U) * diagonal v).trace := by simp only [Matrix.mul_assoc]
    _ = (diagonal v * (Uᴴ * H * U)).trace := Matrix.trace_mul_comm _ _
    _ = ∑ i : Fin d, v i * (Uᴴ * H * U) i i := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem exists_unitary_spectral_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (∀ i, 0 < μ i) ∧
      M = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
  let hH := hM.isHermitian
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, hH.eigenvectorUnitary.prop, hM.eigenvalues_pos, ?_⟩
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hH.spectral_theorem

private theorem exp_neg_posDef_eq_conj_diagonal {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (μ : Fin d → ℝ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (∀ i, 0 < μ i) ∧
      NormedSpace.exp (-M) = U * diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ))) * Uᴴ := by
  obtain ⟨U, μ, hU, hμ, hspec⟩ := exists_unitary_spectral_posDef hM
  refine ⟨U, μ, hU, hμ, ?_⟩
  rw [hspec, show -(U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) =
    (-1 : ℂ) • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) by simp]
  simpa using matrix_exp_neg_diag U hU μ (-1 : ℂ)

private theorem trace_re_exp_neg_posDef_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) :
    0 ≤ (NormedSpace.exp (-M)).trace.re ∧ (NormedSpace.exp (-M)).trace.re ≤ d := by
  obtain ⟨U, μ, hU, hμ, hexp⟩ := exp_neg_posDef_eq_conj_diagonal hM
  have hUU' : Uᴴ * U = 1 := by
    simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : (NormedSpace.exp (-M)).trace = ∑ i : Fin d, Complex.exp (-((μ i : ℝ) : ℂ)) := by
    rw [hexp, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  have htr_re : (NormedSpace.exp (-M)).trace.re = ∑ i : Fin d, Real.exp (-μ i) := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [htr_re]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le, ?_⟩
  calc ∑ i : Fin d, Real.exp (-μ i)
      ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Real.exp_le_one_iff.mpr (by linarith [hμ i])
    _ = d := by simp

private theorem trace_re_inv_one_add_posDef_bounds {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) :
    0 ≤ (1 + M)⁻¹.trace.re ∧ (1 + M)⁻¹.trace.re ≤ d := by
  obtain ⟨U, μ, hU, hμ, hspec⟩ := exists_unitary_spectral_posDef hM
  have hinv : (1 + M)⁻¹ = U * diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)⁻¹) * Uᴴ := by
    rw [hspec]
    exact matrix_inv_one_add_diag U hU μ hμ
  have hUU' : Uᴴ * U = 1 := by
    simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : (1 + M)⁻¹.trace = ∑ i : Fin d, ((1 + μ i : ℝ) : ℂ)⁻¹ := by
    rw [hinv, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  have htr_re : (1 + M)⁻¹.trace.re = ∑ i : Fin d, (1 + μ i)⁻¹ := by
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [htr_re]
  refine ⟨Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hμ i]), ?_⟩
  calc ∑ i : Fin d, (1 + μ i)⁻¹
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        exact inv_le_one_of_one_le₀ (by linarith [hμ i])
    _ = d := by simp

private theorem norm_exp_neg_sub_exp_neg_le_trace_diff {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) (hBA : (B - A).PosDef) :
    ‖NormedSpace.exp (-A) - NormedSpace.exp (-B)‖ ≤
      2 * ((NormedSpace.exp (-A)).trace.re - (NormedSpace.exp (-B)).trace.re) +
        2 * ((1 + A)⁻¹.trace.re - (1 + B)⁻¹.trace.re) := by
  let Δ : Matrix (Fin d) (Fin d) ℂ := B - A
  let Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦ A + t • Δ
  have hQ0 : Q 0 = A := by simp [Q]
  have hQ1 : Q 1 = B := by simp [Q, Δ]
  have hQ_pd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).PosDef := fun t ht ↦ by
    have hsmul : (t • Δ).PosSemidef := hBA.posSemidef.smul ht.1
    exact hA.add_posSemidef hsmul
  let Duh : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦
    ∫ s in (0 : ℝ)..1,
      NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t))
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q Δ t := fun t ↦ by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const Δ).const_add A
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ NormedSpace.exp (-Q s)) (-Duh t) t := fun t ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ -Q s) (-Δ) t := (hQ_deriv t).neg
    have hcomp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (-Q t)).comp_hasDerivAt t hneg
    have heq : TauCeti.expFDeriv ℝ (-Q t) (-Δ) = -Duh t := by
      rw [TauCeti.expFDeriv_apply_eq_integral]
      dsimp [Duh]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [mul_neg, neg_mul]
    rwa [heq] at hcomp
  have hDuh_cont : Continuous Duh := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hQ_cont : Continuous Q := continuous_const.add (continuous_id.smul continuous_const)
    fun_prop
  have hnorm_le : ‖NormedSpace.exp (-A) - NormedSpace.exp (-B)‖ ≤ ∫ t in (0 : ℝ)..1, ‖Duh t‖ := by
    rw [← hQ0, ← hQ1, norm_sub_rev]
    have hint : IntervalIntegrable (fun t : ℝ ↦ -Duh t) volume 0 1 :=
      hDuh_cont.neg.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hexp_deriv t) hint
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
      (μ := volume) (f := fun t ↦ -Duh t) zero_le_one
    simpa only [norm_neg] using hnorm
  let trRe : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.trace.re
        map_add' := fun M N ↦ by simp [Matrix.trace_add]
        map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }
  let f : ℝ → ℝ := fun t ↦ (NormedSpace.exp (-Q t) * Δ).trace.re
  let g : ℝ → ℝ := fun t ↦ ((1 + Q t)⁻¹ ^ 2 * Δ).trace.re
  have htr_exp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (NormedSpace.exp (-Q s)).trace.re) (-f t) t := fun t ↦ by
    have hc := trRe.hasFDerivAt.comp_hasDerivAt t (hexp_deriv t)
    have hDuh_tr : (Duh t).trace = (NormedSpace.exp (-Q t) * Δ).trace := by
      let trC : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.trace
            map_add' := fun M N ↦ Matrix.trace_add M N
            map_smul' := fun (r : ℝ) M ↦ by simp [Matrix.trace_smul] }
      have hint_d : IntervalIntegrable (fun s : ℝ ↦
          NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t))) volume 0 1 :=
        TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul (-Q t) Δ (-Q t)
      have hcomm_int := trC.intervalIntegral_comp_comm hint_d
      change trC (Duh t) = (NormedSpace.exp (-Q t) * Δ).trace
      rw [show Duh t = ∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t)) from rfl,
        ← hcomm_int]
      have hconst_int : (fun s : ℝ ↦ trC (NormedSpace.exp ((1 - s) • (-Q t)) * Δ *
          NormedSpace.exp (s • (-Q t)))) = fun _ ↦ (NormedSpace.exp (-Q t) * Δ).trace := by
        ext s
        change (NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t))).trace =
          (NormedSpace.exp (-Q t) * Δ).trace
        rw [Matrix.trace_mul_cycle]
        have hcomm_Q : Commute (s • (-Q t)) ((1 - s) • (-Q t)) :=
          (Commute.refl (-Q t)).smul_left s |>.smul_right (1 - s)
        rw [← Matrix.exp_add_of_commute _ _ hcomm_Q, ← add_smul,
          show s + (1 - s) = (1 : ℝ) by ring, one_smul]
      rw [hconst_int, intervalIntegral.integral_const, sub_zero, one_smul]
    refine hc.congr_deriv ?_
    change trRe (-Duh t) = -f t
    have htr_neg : trRe (-Duh t) = -(Duh t).trace.re := by simp [trRe]
    rw [htr_neg, hDuh_tr]
  have hinv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (1 + Q s)⁻¹) (-((1 + Q t)⁻¹ * Δ * (1 + Q t)⁻¹)) t := fun t ht ↦ by
    have h1Q_pd : (1 + Q t).PosDef := posDef_add_posDef Matrix.PosDef.one (hQ_pd t ht)
    have h1Q_unit : IsUnit (1 + Q t) := h1Q_pd.isUnit
    let u : (Matrix (Fin d) (Fin d) ℂ)ˣ := h1Q_unit.unit
    have hQ1_deriv : HasDerivAt (fun s : ℝ ↦ 1 + Q s) Δ t := (hQ_deriv t).const_add 1
    have hring_inv := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t hQ1_deriv
    have hring_eq : (fun s ↦ (1 + Q s)⁻¹) = fun s : ℝ ↦ Ring.inverse (1 + Q s) := by
      funext s
      exact Matrix.nonsing_inv_eq_ringInverse (1 + Q s)
    rw [hring_eq]
    refine hring_inv.congr_deriv ?_
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
    have hu_inv : (↑u⁻¹ : Matrix (Fin d) (Fin d) ℂ) = (1 + Q t)⁻¹ := by
      have h1 : (↑u : Matrix (Fin d) (Fin d) ℂ) = 1 + Q t := rfl
      rw [← h1]
      exact Matrix.inv_eq_right_inv u.val_inv |>.symm
    rw [hu_inv]
  have htr_inv_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (1 + Q s)⁻¹.trace.re) (-g t) t := fun t ht ↦ by
    have hc := trRe.hasFDerivAt.comp_hasDerivAt t (hinv_deriv t ht)
    refine hc.congr_deriv ?_
    change trRe (-((1 + Q t)⁻¹ * Δ * (1 + Q t)⁻¹)) = -g t
    have htr_neg : trRe (-((1 + Q t)⁻¹ * Δ * (1 + Q t)⁻¹)) =
        -((1 + Q t)⁻¹ * Δ * (1 + Q t)⁻¹).trace.re := by simp [trRe]
    rw [htr_neg, Matrix.trace_mul_cycle, ← sq]
  have hpt_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Duh t‖ ≤ 2 * (f t + g t) := fun t ht ↦ by
    have hQt_pd := hQ_pd t ht
    let hH := hQt_pd.isHermitian
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.prop
    let μ : Fin d → ℝ := hH.eigenvalues
    have hμ : ∀ i, 0 < μ i := hQt_pd.eigenvalues_pos
    have hspec : Q t = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hH.spectral_theorem
    have hUU' : Uᴴ * U = 1 := by
      simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    let H : Matrix (Fin d) (Fin d) ℂ := Uᴴ * Δ * U
    have hH_pd : H.PosDef := posDef_conj_unitary_func hBA hU
    have hH_diag_nonneg : ∀ i, 0 ≤ (H i i).re := fun i ↦ by
      have h0 := hH_pd.posSemidef.diag_nonneg (i := i)
      exact (Complex.nonneg_iff.mp (by simpa using h0)).1
    have hH_cs : ∀ i j, ‖H i j‖ ^ 2 ≤ (H i i).re * (H j j).re := fun i j ↦ by
      have hns := hH_pd.posSemidef.normSq_le i j
      simpa [Complex.normSq_eq_norm_sq] using hns
    have hf_eq : f t = ∑ i : Fin d, Real.exp (-μ i) * (H i i).re := by
      have hexp_Qt : NormedSpace.exp (-Q t) =
          U * diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ))) * Uᴴ := by
        rw [hspec, show -(U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) =
          (-1 : ℂ) • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) by simp]
        simpa using matrix_exp_neg_diag U hU μ (-1 : ℂ)
      have htr : (NormedSpace.exp (-Q t) * Δ).trace =
          ∑ i : Fin d, Complex.exp (-((μ i : ℝ) : ℂ)) * H i i := by
        rw [hexp_Qt]
        exact trace_conj_unitary_diagonal_mul U Δ (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ)))
      dsimp [f]
      rw [htr, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    have hg_eq : g t = ∑ j : Fin d, (H j j).re / (1 + μ j) ^ 2 := by
      have hinv_Qt : (1 + Q t)⁻¹ = U * diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹) * Uᴴ := by
        rw [hspec]
        exact matrix_inv_one_add_diag U hU μ hμ
      have hinv_sq : (1 + Q t)⁻¹ ^ 2 =
          U * diagonal (fun j ↦ (((1 + μ j) ^ 2 : ℝ) : ℂ)⁻¹) * Uᴴ := by
        rw [pow_two, hinv_Qt]
        calc (U * diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹) * Uᴴ) *
              (U * diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹) * Uᴴ)
            = U * (diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹) * (Uᴴ * U) *
                diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹)) * Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹) *
                diagonal (fun j ↦ ((1 + μ j : ℝ) : ℂ)⁻¹)) * Uᴴ := by
                rw [hUU', Matrix.mul_one]
          _ = U * diagonal (fun j ↦ (((1 + μ j) ^ 2 : ℝ) : ℂ)⁻¹) * Uᴴ := by
                congr 2
                rw [Matrix.diagonal_mul_diagonal]
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [pow_two]
                · simp [hij]
      have htr : ((1 + Q t)⁻¹ ^ 2 * Δ).trace =
          ∑ j : Fin d, (((1 + μ j) ^ 2 : ℝ) : ℂ)⁻¹ * H j j := by
        rw [hinv_sq]
        exact trace_conj_unitary_diagonal_mul U Δ (fun j ↦ (((1 + μ j) ^ 2 : ℝ) : ℂ)⁻¹)
      dsimp [g]
      rw [htr, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, inv_mul_eq_div]
    have hf_nonneg : 0 ≤ f t := by
      rw [hf_eq]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hH_diag_nonneg i)
    have hg_nonneg : 0 ≤ g t := by
      rw [hg_eq]
      exact Finset.sum_nonneg fun j _ ↦ div_nonneg (hH_diag_nonneg j) (sq_nonneg _)
    have hconj_Duh : ∀ i j : Fin d, (Uᴴ * Duh t * U) i j =
        H i j * ((∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j) : ℝ) : ℂ) := by
      let conjL : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ Uᴴ * M * U
            map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun (r : ℝ) M ↦ by
              simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
      have hint_d : IntervalIntegrable (fun s : ℝ ↦
          NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t))) volume 0 1 :=
        TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul (-Q t) Δ (-Q t)
      have hcomm1 := conjL.intervalIntegral_comp_comm hint_d
      have hconj_eq : Uᴴ * Duh t * U = ∫ s in (0 : ℝ)..1,
          diagonal (fun i ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ i : ℂ))) * H *
            diagonal (fun j ↦ Complex.exp ((-(s : ℂ)) * (μ j : ℂ))) := by
        change conjL (Duh t) = _
        change conjL (∫ s in (0 : ℝ)..1,
          NormedSpace.exp ((1 - s) • (-Q t)) * Δ * NormedSpace.exp (s • (-Q t))) = _
        rw [← hcomm1]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change Uᴴ * (NormedSpace.exp ((1 - s) • (-Q t)) * Δ *
          NormedSpace.exp (s • (-Q t))) * U = _
        have hexp1 : NormedSpace.exp ((1 - s) • (-Q t)) =
            U * diagonal (fun i ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ i : ℂ))) * Uᴴ := by
          have harg : (1 - s) • (-Q t) =
              (-((1 - s : ℝ) : ℂ)) • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) := by
            rw [hspec, smul_neg, ← neg_smul, ← Complex.ofReal_neg, Complex.coe_smul]
          rw [harg]
          exact matrix_exp_neg_diag U hU μ (-((1 - s : ℝ) : ℂ))
        have hexp2 : NormedSpace.exp (s • (-Q t)) =
            U * diagonal (fun j ↦ Complex.exp ((-(s : ℂ)) * (μ j : ℂ))) * Uᴴ := by
          have harg : s • (-Q t) =
              (-(s : ℂ)) • (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) := by
            rw [hspec, smul_neg, ← neg_smul, ← Complex.ofReal_neg, Complex.coe_smul]
          rw [harg]
          exact matrix_exp_neg_diag U hU μ (-(s : ℂ))
        rw [hexp1, hexp2]
        calc Uᴴ * ((U * diagonal (fun i ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ i : ℂ))) * Uᴴ) *
              Δ * (U * diagonal (fun j ↦ Complex.exp ((-(s : ℂ)) * (μ j : ℂ))) * Uᴴ)) * U
            = (Uᴴ * U) * diagonal (fun i ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ i : ℂ))) *
                (Uᴴ * Δ * U) *
                diagonal (fun j ↦ Complex.exp ((-(s : ℂ)) * (μ j : ℂ))) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun i ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ i : ℂ))) * H *
                diagonal (fun j ↦ Complex.exp ((-(s : ℂ)) * (μ j : ℂ))) := by
                rw [hUU', Matrix.one_mul, Matrix.mul_one]
      intro i j
      let evalIJ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun (_ : ℝ) _ ↦ rfl }
      have hint_diag : IntervalIntegrable (fun s : ℝ ↦
          diagonal (fun a ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
            diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ)))) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hcomm2 := evalIJ.intervalIntegral_comp_comm hint_diag
      rw [hconj_eq]
      have hLHS :
          (∫ s in (0 : ℝ)..1,
            diagonal (fun a ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
              diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ)))) i j =
          evalIJ (∫ s in (0 : ℝ)..1,
            diagonal (fun a ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
              diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ)))) := rfl
      rw [hLHS, ← hcomm2]
      have hentry : (fun s : ℝ ↦ evalIJ (diagonal (fun a ↦
            Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
            diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ))))) =
          fun s : ℝ ↦ H i j * ((Real.exp (-(1 - s) * μ i - s * μ j) : ℝ) : ℂ) := by
        ext s
        have heval : evalIJ (diagonal (fun a ↦
              Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
              diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ)))) =
            (diagonal (fun a ↦ Complex.exp (-((1 - s : ℝ) : ℂ) * (μ a : ℂ))) * H *
              diagonal (fun b ↦ Complex.exp ((-(s : ℂ)) * (μ b : ℂ)))) i j := rfl
        rw [heval]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [mul_right_comm, mul_comm _ (H i j), ← Complex.exp_add, Complex.ofReal_exp]
        congr 2
        push_cast
        ring
      rw [hentry, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hentry_sq : ∀ i j : Fin d, ‖(Uᴴ * Duh t * U) i j‖ ^ 2 ≤
        8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2) +
          8 * (Real.exp (-μ j) * (H j j).re) * ((H i i).re / (1 + μ i) ^ 2) := by
      intro i j
      rw [hconj_Duh i j, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ (Real.exp_pos _).le)]
      have hsymm : ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j) =
          ∫ s in (0 : ℝ)..1, Real.exp (-s * μ i - (1 - s) * μ j) := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun s : ℝ ↦ Real.exp (-s * μ i - (1 - s) * μ j)) 1 (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at h
        refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h
        congr 1
        ring
      have hint_le : ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j) ≤
          2 * Real.exp (-μ i / 2) / (1 + μ j) + 2 * Real.exp (-μ j / 2) / (1 + μ i) := by
        rw [hsymm]
        exact scalar_duhamel_integral_le (hμ i).le (hμ j).le
      let α : ℝ := Real.exp (-μ i / 2) / (1 + μ j)
      let β : ℝ := Real.exp (-μ j / 2) / (1 + μ i)
      have hα_nn : 0 ≤ α := div_nonneg (Real.exp_pos _).le (by linarith [hμ j])
      have hβ_nn : 0 ≤ β := div_nonneg (Real.exp_pos _).le (by linarith [hμ i])
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j) :=
        intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ (Real.exp_pos _).le
      have hint_le' : ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j) ≤
          2 * (α + β) := by
        have : 2 * Real.exp (-μ i / 2) / (1 + μ j) + 2 * Real.exp (-μ j / 2) / (1 + μ i) =
            2 * (α + β) := by dsimp [α, β]; ring
        linarith
      have hsq_int : (∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j)) ^ 2 ≤
          8 * α ^ 2 + 8 * β ^ 2 := by
        have h1 : (∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j)) ^ 2 ≤
            (2 * (α + β)) ^ 2 :=
          sq_le_sq' (by linarith) hint_le'
        nlinarith [sq_nonneg (α - β)]
      have hexp_sq : ∀ x : ℝ, Real.exp (-x / 2) ^ 2 = Real.exp (-x) := fun x ↦ by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hα_sq : α ^ 2 = Real.exp (-μ i) / (1 + μ j) ^ 2 := by
        dsimp [α]
        rw [div_pow, hexp_sq]
      have hβ_sq : β ^ 2 = Real.exp (-μ j) / (1 + μ i) ^ 2 := by
        dsimp [β]
        rw [div_pow, hexp_sq]
      calc (‖H i j‖ * ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j)) ^ 2
          = ‖H i j‖ ^ 2 * (∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * μ i - s * μ j)) ^ 2 := by
            ring
        _ ≤ ((H i i).re * (H j j).re) * (8 * α ^ 2 + 8 * β ^ 2) :=
            mul_le_mul (hH_cs i j) hsq_int (sq_nonneg _)
              (mul_nonneg (hH_diag_nonneg i) (hH_diag_nonneg j))
        _ = 8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2) +
              8 * (Real.exp (-μ j) * (H j j).re) * ((H i i).re / (1 + μ i) ^ 2) := by
            rw [hα_sq, hβ_sq]
            ring
    have hfrob := l2_opNorm_sq_le_sum_normSq_conj_unitary (Duh t) U hU
    have hnorm_sq : ‖Duh t‖ ^ 2 ≤ 16 * f t * g t := by
      calc ‖Duh t‖ ^ 2
          ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(Uᴴ * Duh t * U) i j‖ ^ 2 := hfrob
        _ ≤ ∑ i : Fin d, ∑ j : Fin d,
              (8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2) +
                8 * (Real.exp (-μ j) * (H j j).re) * ((H i i).re / (1 + μ i) ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry_sq i j
        _ = (∑ i : Fin d, ∑ j : Fin d,
              8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2)) +
            (∑ i : Fin d, ∑ j : Fin d,
              8 * (Real.exp (-μ j) * (H j j).re) * ((H i i).re / (1 + μ i) ^ 2)) := by
            simp only [Finset.sum_add_distrib]
        _ = 16 * f t * g t := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i j ↦ 8 * (Real.exp (-μ j) * (H j j).re) * ((H i i).re / (1 + μ i) ^ 2))]
            have hfac :
                (∑ i : Fin d, ∑ j : Fin d,
                  8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2)) =
                8 * (∑ i : Fin d, Real.exp (-μ i) * (H i i).re) *
                  (∑ j : Fin d, (H j j).re / (1 + μ j) ^ 2) := by
              calc (∑ i : Fin d, ∑ j : Fin d,
                    8 * (Real.exp (-μ i) * (H i i).re) * ((H j j).re / (1 + μ j) ^ 2))
                  = ∑ i : Fin d, (8 * (Real.exp (-μ i) * (H i i).re)) *
                      (∑ j : Fin d, (H j j).re / (1 + μ j) ^ 2) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [← Finset.mul_sum]
                _ = (∑ i : Fin d, 8 * (Real.exp (-μ i) * (H i i).re)) *
                      (∑ j : Fin d, (H j j).re / (1 + μ j) ^ 2) := by
                    rw [← Finset.sum_mul]
                _ = 8 * (∑ i : Fin d, Real.exp (-μ i) * (H i i).re) *
                      (∑ j : Fin d, (H j j).re / (1 + μ j) ^ 2) := by
                    rw [← Finset.mul_sum]
            rw [hfac, hf_eq, hg_eq]
            ring
    have ham_gm : ‖Duh t‖ ^ 2 ≤ (2 * (f t + g t)) ^ 2 := by
      nlinarith [sq_nonneg (f t - g t)]
    exact le_of_sq_le_sq ham_gm (by linarith)
  have hf_cont : Continuous f := by
    have hQ_cont : Continuous Q := continuous_const.add (continuous_id.smul continuous_const)
    have hexp_cont : Continuous (fun t ↦ NormedSpace.exp (-Q t)) := by fun_prop
    exact trRe.continuous.comp (hexp_cont.mul continuous_const)
  have hg_contOn : ContinuousOn g (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    have hinv_cont : ContinuousAt (fun s ↦ (1 + Q s)⁻¹) t := (hinv_deriv t ht).continuousAt
    exact (trRe.continuous.continuousAt.comp
      ((hinv_cont.pow 2).mul continuousAt_const)).continuousWithinAt
  have hint_Duh : IntervalIntegrable (fun t : ℝ ↦ ‖Duh t‖) volume 0 1 :=
    hDuh_cont.norm.intervalIntegrable 0 1
  have hint_f : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hint_g : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg_contOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_rhs : IntervalIntegrable (fun t ↦ 2 * (f t + g t)) volume 0 1 :=
    (hint_f.add hint_g).const_mul 2
  have hmono : ∫ t in (0 : ℝ)..1, ‖Duh t‖ ≤ ∫ t in (0 : ℝ)..1, 2 * (f t + g t) :=
    intervalIntegral.integral_mono_on zero_le_one hint_Duh hint_rhs fun t ht ↦
      hpt_bound t ht
  have hftc_f : ∫ t in (0 : ℝ)..1, f t =
      (NormedSpace.exp (-A)).trace.re - (NormedSpace.exp (-B)).trace.re := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ htr_exp_deriv t) hint_f.neg
    rw [intervalIntegral.integral_neg, hQ0, hQ1] at hftc
    linarith
  have hftc_g : ∫ t in (0 : ℝ)..1, g t = (1 + A)⁻¹.trace.re - (1 + B)⁻¹.trace.re := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
      exact htr_inv_deriv t ht_mem) hint_g.neg
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, hQ0, hQ1] at hftc
    linarith
  calc ‖NormedSpace.exp (-A) - NormedSpace.exp (-B)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖Duh t‖ := hnorm_le
    _ ≤ ∫ t in (0 : ℝ)..1, 2 * (f t + g t) := hmono
    _ = 2 * ((∫ t in (0 : ℝ)..1, f t) + (∫ t in (0 : ℝ)..1, g t)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_f hint_g]
    _ = 2 * ((NormedSpace.exp (-A)).trace.re - (NormedSpace.exp (-B)).trace.re) +
          2 * ((1 + A)⁻¹.trace.re - (1 + B)⁻¹.trace.re) := by
        rw [hftc_f, hftc_g]
        ring

/-- **Total-variation bound for non-commuting Abelian mean weights**: for any `0 ≺ P_0 ≺ P_1 ≺ ⋯`,
any `x > 0`, and any `N : ℕ`,
`∑_{k=0}^{N-1} ‖exp (-x P_k) - exp (-x P_{k+1})‖ ≤ 4 d`. -/
theorem sum_norm_exp_neg_sub_le {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (hP0 : (P 0).PosDef) (hPinc : ∀ k, (P (k + 1) - P k).PosDef)
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ Finset.range N,
      ‖NormedSpace.exp ((-(x : ℂ)) • P k) - NormedSpace.exp ((-(x : ℂ)) • P (k + 1))‖ ≤
        4 * (d : ℝ) := by
  have hP_pd : ∀ k, (P k).PosDef := fun k ↦ by
    induction k with
    | zero => exact hP0
    | succ k ih =>
      rw [show P (k + 1) = P k + (P (k + 1) - P k) by abel]
      exact posDef_add_posDef ih (hPinc k)
  let F : ℕ → ℝ := fun k ↦ (NormedSpace.exp (-((x : ℂ) • P k))).trace.re
  let G : ℕ → ℝ := fun k ↦ (1 + (x : ℂ) • P k)⁻¹.trace.re
  have hstep : ∀ k : ℕ,
      ‖NormedSpace.exp ((-(x : ℂ)) • P k) - NormedSpace.exp ((-(x : ℂ)) • P (k + 1))‖ ≤
        2 * (F k - F (k + 1)) + 2 * (G k - G (k + 1)) := fun k ↦ by
    have hAk : ((x : ℂ) • P k).PosDef := posDef_ofReal_smul (hP_pd k) hx
    have hdiff_pd : ((x : ℂ) • P (k + 1) - (x : ℂ) • P k).PosDef := by
      rw [← smul_sub]
      exact posDef_ofReal_smul (hPinc k) hx
    simpa only [F, G, neg_smul] using norm_exp_neg_sub_exp_neg_le_trace_diff hAk hdiff_pd
  have hsum_le :
      ∑ k ∈ Finset.range N,
        ‖NormedSpace.exp ((-(x : ℂ)) • P k) - NormedSpace.exp ((-(x : ℂ)) • P (k + 1))‖ ≤
        2 * (F 0 - F N) + 2 * (G 0 - G N) := by
    calc ∑ k ∈ Finset.range N,
          ‖NormedSpace.exp ((-(x : ℂ)) • P k) - NormedSpace.exp ((-(x : ℂ)) • P (k + 1))‖
        ≤ ∑ k ∈ Finset.range N, (2 * (F k - F (k + 1)) + 2 * (G k - G (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 2 * (∑ k ∈ Finset.range N, (F k - F (k + 1))) +
            2 * (∑ k ∈ Finset.range N, (G k - G (k + 1))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (F 0 - F N) + 2 * (G 0 - G N) := by
          rw [Finset.sum_range_sub' F N, Finset.sum_range_sub' G N]
  have hF0 := (trace_re_exp_neg_posDef_bounds (posDef_ofReal_smul (hP_pd 0) hx)).2
  have hFN := (trace_re_exp_neg_posDef_bounds (posDef_ofReal_smul (hP_pd N) hx)).1
  have hG0 := (trace_re_inv_one_add_posDef_bounds (posDef_ofReal_smul (hP_pd 0) hx)).2
  have hGN := (trace_re_inv_one_add_posDef_bounds (posDef_ofReal_smul (hP_pd N) hx)).1
  dsimp [F, G] at hsum_le hF0 hFN hG0 hGN
  linarith

private theorem l2_opNorm_exp_neg_posDef_le_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) : ‖NormedSpace.exp (-M)‖ ≤ 1 := by
  obtain ⟨U, μ, hU, hμ, hexp⟩ := exp_neg_posDef_eq_conj_diagonal hM
  have h1_le : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hU_le : ‖U‖ ≤ 1 := by
    have hUU' : Uᴴ * U = 1 := by
      simpa [← Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUU']
      exact h1_le
    nlinarith [norm_nonneg U]
  have hUh_le : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU_le
  have hdiag_le : ‖diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ)))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hμ i])
  rw [hexp]
  calc ‖U * diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ))) * Uᴴ‖
      ≤ ‖U * diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ)))‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖diagonal (fun i ↦ Complex.exp (-((μ i : ℝ) : ℂ)))‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := by
        refine mul_le_mul (mul_le_mul hU_le hdiag_le (norm_nonneg _) zero_le_one) hUh_le
          (norm_nonneg _) (by positivity)
    _ = 1 := by ring

/-- **Corollary 4.3 (Regularity of matrix Abelian means)**: for any `AbelianMeanWeight P`
(possibly non-commuting), every conventionally summable matrix series `∑ A_k = S` is summable in
Abelian means with respect to `P` to the same sum `S`. -/
theorem abelianMeanSummable_of_convSummable {d : ℕ} {P A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hP : AbelianMeanWeight P) {S : Matrix (Fin d) (Fin d) ℂ} (hA : ConvSummable A S) :
    AbelianMeanSummable P A S := by
  obtain ⟨hP0, hPinc, _⟩ := abelianMeanWeight_iff.mp hP
  have hP_pd : ∀ k, (P k).PosDef := hP.posDef
  let Ω : Set ℝ := Set.Ioi 0
  let D : ℕ → BoundedContinuousFunction Ω (Matrix (Fin d) (Fin d) ℂ) := fun k ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ω ↦ NormedSpace.exp ((-(x.1 : ℂ)) • P k))
      (by fun_prop) 1 fun x ↦ by
        rw [neg_smul]
        exact l2_opNorm_exp_neg_posDef_le_one (posDef_ofReal_smul (hP_pd k) x.2)
  have hD_apply : ∀ k (x : Ω), D k x = NormedSpace.exp ((-(x.1 : ℂ)) • P k) :=
    fun _ _ ↦ rfl
  have h1 : ∃ η₀ > 0, ∀ x : Ω, ‖D 0 x‖ ≤ η₀ := ⟨1, one_pos, fun x ↦ by
    rw [hD_apply, neg_smul]
    exact l2_opNorm_exp_neg_posDef_le_one (posDef_ofReal_smul (hP_pd 0) x.2)⟩
  have h2 : ∀ k, Tendsto (fun x : Ω ↦ D k x) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 1) :=
    fun k ↦ by
      have hcont : Continuous (fun t : ℝ ↦ NormedSpace.exp ((-(t : ℂ)) • P k)) := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((-(t : ℂ)) • P k))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        simpa using ht
      exact h0.comp tendsto_comap
  have h3 : ∃ η₁ > 0, ∀ x : Ω,
      Summable (fun k ↦ ‖D k x - D (k + 1) x‖) ∧ ∑' k, ‖D k x - D (k + 1) x‖ < η₁ := by
    refine ⟨4 * (d : ℝ) + 1, by positivity, fun x ↦ ?_⟩
    have hbd : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖D k x - D (k + 1) x‖ ≤ 4 * (d : ℝ) := fun N ↦
      sum_norm_exp_neg_sub_le P hP0 hPinc x.2 N
    have hsumm : Summable (fun k ↦ ‖D k x - D (k + 1) x‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hbd
    have htsum : ∑' k, ‖D k x - D (k + 1) x‖ ≤ 4 * (d : ℝ) :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hbd
    exact ⟨hsumm, htsum.trans_lt (by linarith)⟩
  have hl : (𝓝[>] (0 : ℝ)) ≤ 𝓟 Ω := inf_le_right
  have hl_ne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  obtain ⟨_, hconv, F, hF_eq, hF_lim⟩ :=
    functional_summation_regular_right hl hl_ne D h1 h2 h3 hA
  rw [abelianMeanSummable_iff]
  refine ⟨fun x hx ↦ hconv ⟨x, hx⟩, ?_⟩
  have hrng : Set.range (Subtype.val : Ω → ℝ) = Set.Ioi 0 := Subtype.range_coe
  have hmap : Filter.map (Subtype.val : Ω → ℝ) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) =
      𝓝[>] (0 : ℝ) :=
    Filter.map_comap_of_mem (hrng ▸ self_mem_nhdsWithin)
  have hF_eq' : ∀ x : Ω, F x =
      convSum (fun k ↦ A k * NormedSpace.exp ((-(x.1 : ℂ)) • P k)) := hF_eq
  have hlim_comap : Tendsto
      (fun x : Ω ↦ convSum (fun k ↦ A k * NormedSpace.exp ((-(x.1 : ℂ)) • P k)))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 S) :=
    hF_lim.congr hF_eq'
  rwa [← hmap, Filter.tendsto_map'_iff]

end Papers.arxiv_2405_19713
