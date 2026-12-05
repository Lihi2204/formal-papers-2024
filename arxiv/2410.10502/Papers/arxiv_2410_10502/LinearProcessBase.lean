module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Defs
public import Papers.arxiv_2410_10502.VARPoly
public import Papers.arxiv_2410_10502.WoldMA

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# General MA(∞) Linear Processes and Two-Sided Autocovariance Identities

Formalizes general absolutely summable `MA(∞)` linear processes, two-sided autocovariances,
`L²` truncation convergence, and the two-sided autocovariance sum identity
(`eq:autocovariance_to_response`) from `arXiv:2410.10502v1`
(`appendices/B-svar-properties.tex`, lines 80–108):

1. **Definitions & VAR bridge**: `maSeries`, `maSum`, `maAutocov`,
   `VectorAR.woldSeries_eq_maSeries`, and `VectorAR.IsStable.maSum_irf`.
2. **`L²` bounds and summability**: `summable_toEuclideanLin_opNorm_of_entry_abs`,
   `maSum_toEuclideanLin_apply`, `eLpNorm_tsum_le_of_bound`, `eLpNorm_clm_le`,
   `eLpNorm_two_le_sqrt_of_integral_sq_le`, `integral_norm_sum_smul_whiteNoise_sq`,
   `covU_trace_nonneg`, `aestronglyMeasurable_maSeries`, and `maSeries_memLp_and_tendsto`.
3. **Autocovariance formulas**: `maAutocov_neg_eq_transpose`, `tsum_maAutocov_eq`, and
   `cov_maSeries_eq_maAutocov`.

## Source correspondence

- `appendices/B-svar-properties.tex`: Section B.1
  (`\label{autocovariance_to_response}`, lines 80–108).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix NNReal ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2410_10502

section MAProcess

/-- General `MA(∞)` linear process `μ + ∑_{l=0}^∞ Ψ_l u_{t-l}`. -/
def maSeries {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (Ψ : ℕ → Matrix ι ι ℝ) (u : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  μ + ∑' l : ℕ, (Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)

lemma maSeries_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι)
    (Ψ : ℕ → Matrix ι ι ℝ) (u : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    maSeries μ Ψ u t ω = μ + ∑' l : ℕ, (Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω) := rfl

/-- Long-run multiplier sum `Ψ(1) = ∑_{l=0}^∞ Ψ_l`. -/
def maSum {ι : Type*} (Ψ : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ := ∑' l : ℕ, Ψ l

lemma maSum_def {ι : Type*} (Ψ : ℕ → Matrix ι ι ℝ) : maSum Ψ = ∑' l : ℕ, Ψ l := rfl

/-- Lag-`i` autocovariance matrix `γ_i` of the linear process `∑ Ψ_l u_{t-l}` (`i : ℤ`). -/
def maAutocov {ι : Type*} [Fintype ι] (Ψ : ℕ → Matrix ι ι ℝ) (covU : Matrix ι ι ℝ)
    (i : ℤ) : Matrix ι ι ℝ :=
  if 0 ≤ i then ∑' l : ℕ, Ψ (l + i.toNat) * covU * (Ψ l)ᵀ
  else ∑' k : ℕ, Ψ k * covU * (Ψ (k + (-i).toNat))ᵀ

lemma VectorAR.woldSeries_eq_maSeries {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) {Ω : Type*} (u : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℤ) (ω : Ω) :
    V.woldSeries u t ω = maSeries V.woldMean V.irf u t ω := rfl

theorem VectorAR.IsStable.maSum_irf {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V : VectorAR ι p} (hV : V.IsStable) : maSum V.irf = V.lagOne⁻¹ :=
  hV.tsum_irf_eq_lagOne_inv

/-- Entrywise absolute summability implies summability of the Euclidean operator norms. -/
lemma summable_toEuclideanLin_opNorm_of_entry_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) :
    Summable fun l : ℕ ↦ ‖(Ψ l).toEuclideanLin.toContinuousLinearMap‖ := by
  have hle (A : Matrix ι ι ℝ) :
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : ι, ∑ j : ι, |A i j| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.norm_sq_eq]
    have hrow (i : ι) : ‖(A.toEuclideanLin x) i‖ ≤ (∑ j : ι, |A i j|) * ‖x‖ := by
      simp only [Real.norm_eq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _))
    calc ∑ i : ι, ‖(A.toEuclideanLin x) i‖ ^ 2
        ≤ ∑ i : ι, ((∑ j : ι, |A i j|) * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ ≤ (∑ i : ι, (∑ j : ι, |A i j|) * ‖x‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ by positivity
      _ = ((∑ i : ι, ∑ j : ι, |A i j|) * ‖x‖) ^ 2 := by rw [← Finset.sum_mul]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hle (Ψ l))
    (summable_sum fun i _ ↦ summable_sum fun j _ ↦ hΨ i j)

private lemma summable_matrix_of_entry_abs {ι : Type*} {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) : Summable Ψ :=
  Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ (hΨ i j).of_abs

private lemma tsum_matrix_apply {ι α : Type*} {f : α → Matrix ι ι ℝ} (hf : Summable f)
    (i j : ι) : (∑' a : α, f a) i j = ∑' a : α, f a i j := by
  let L : Matrix ι ι ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous fun M : Matrix ι ι ℝ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hf.hasSum.map L hcont).tsum_eq.symm

private lemma summable_prod_mul_cov_transpose {ι : Type*} [Fintype ι] {Ψ : ℕ → Matrix ι ι ℝ}
    (covU : Matrix ι ι ℝ) (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) :
    Summable fun p : ℕ × ℕ ↦ Ψ p.1 * covU * (Ψ p.2)ᵀ := by
  refine Pi.summable.mpr fun a ↦ Pi.summable.mpr fun b ↦ ?_
  have hentry : (fun p : ℕ × ℕ ↦ (Ψ p.1 * covU * (Ψ p.2)ᵀ) a b) =
      fun p : ℕ × ℕ ↦ ∑ c : ι, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d) := by
    ext p; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hentry]
  refine summable_sum fun c _ ↦ summable_sum fun d _ ↦ ?_
  refine ((Summable.mul_of_nonneg (hΨ a c) (hΨ b d) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _)).mul_left |covU c d|).of_norm_bounded ?_
  intro p; simp only [Real.norm_eq_abs, abs_mul]; exact le_rfl

/-- Applying `maSum Ψ` as a linear map equals summing `(Ψ l).toEuclideanLin v`. -/
lemma maSum_toEuclideanLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) (v : EuclideanSpace ℝ ι) :
    (maSum Ψ).toEuclideanLin v = ∑' l : ℕ, (Ψ l).toEuclideanLin v := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun M ↦ M.toEuclideanLin v
      map_add' := fun M N ↦ by ext i; simp [Matrix.toLpLin_apply]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.toLpLin_apply] }
  exact ((summable_matrix_of_entry_abs hΨ).hasSum.map L.toAddMonoidHom
    L.continuous_of_finiteDimensional).tsum_eq.symm

private def natProdEquivDiff : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  invFun q := if 0 ≤ q.1 then (q.2 + q.1.toNat, q.2) else (q.2, q.2 + (-q.1).toNat)
  left_inv p := by
    dsimp; split_ifs with h <;> ext <;> simp <;> omega
  right_inv q := by
    dsimp; split_ifs with h <;> ext <;> simp <;> omega

/-- Symmetry of two-sided autocovariances `γ_{-i} = γ_iᵀ` when `covU` is symmetric. -/
theorem maAutocov_neg_eq_transpose {ι : Type*} [Fintype ι] {Ψ : ℕ → Matrix ι ι ℝ}
    {covU : Matrix ι ι ℝ} (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    (hcov : covU.IsSymm) (i : ℤ) :
    maAutocov Ψ covU (-i) = (maAutocov Ψ covU i)ᵀ := by
  have hp := summable_prod_mul_cov_transpose covU hΨ
  have hs1 (m : ℕ) : Summable fun l : ℕ ↦ Ψ (l + m) * covU * (Ψ l)ᵀ :=
    hp.comp_injective (i := fun l : ℕ ↦ (l + m, l)) fun _ _ h ↦ congrArg Prod.snd h
  have hs2 (m : ℕ) : Summable fun k : ℕ ↦ Ψ k * covU * (Ψ (k + m))ᵀ :=
    hp.comp_injective (i := fun k : ℕ ↦ (k, k + m)) fun _ _ h ↦ congrArg Prod.fst h
  have hterm (k l : ℕ) (a b : ι) :
      (Ψ k * covU * (Ψ l)ᵀ) a b = (Ψ l * covU * (Ψ k)ᵀ) b a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hc : covU d c = covU c d := (congrFun (congrFun hcov.eq d) c).symm
    rw [hc]; ring
  ext a b
  change maAutocov Ψ covU (-i) a b = maAutocov Ψ covU i b a
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have hni : 0 ≤ -i := by omega
    have hnot : ¬ (0 ≤ i) := by omega
    simp only [maAutocov, hni, hnot, ↓reduceIte]
    rw [tsum_matrix_apply (hs1 (-i).toNat) a b, tsum_matrix_apply (hs2 (-i).toNat) b a]
    exact tsum_congr fun k ↦ hterm (k + (-i).toNat) k a b
  · have hs0 : Summable fun l : ℕ ↦ Ψ l * covU * (Ψ l)ᵀ := by simpa using hs1 0
    simp only [neg_zero, maAutocov, le_refl, ↓reduceIte, Int.toNat_zero, add_zero]
    rw [tsum_matrix_apply hs0 a b, tsum_matrix_apply hs0 b a]
    exact tsum_congr fun l ↦ hterm l l a b
  · have hnot : ¬ (0 ≤ -i) := by omega
    have hi0 : 0 ≤ i := by omega
    simp only [maAutocov, hnot, hi0, ↓reduceIte, neg_neg]
    rw [tsum_matrix_apply (hs2 i.toNat) a b, tsum_matrix_apply (hs1 i.toNat) b a]
    exact tsum_congr fun l ↦ hterm l (l + i.toNat) a b

/-- Two-sided autocovariance sum (`eq:autocovariance_to_response`):
`∑_{i=-∞}^∞ γ_i = Ψ(1) Σ_u Ψ(1)ᵀ`. -/
theorem tsum_maAutocov_eq {ι : Type*} [Fintype ι] {Ψ : ℕ → Matrix ι ι ℝ} (covU : Matrix ι ι ℝ)
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) :
    (∑' i : ℤ, maAutocov Ψ covU i) = maSum Ψ * covU * (maSum Ψ)ᵀ := by
  let F : ℕ × ℕ → Matrix ι ι ℝ := fun p ↦ Ψ p.1 * covU * (Ψ p.2)ᵀ
  have hF : Summable F := summable_prod_mul_cov_transpose covU hΨ
  have hsΨ : Summable Ψ := summable_matrix_of_entry_abs hΨ
  have hprod_eq : maSum Ψ * covU * (maSum Ψ)ᵀ = ∑' p : ℕ × ℕ, F p := by
    ext a b
    rw [tsum_matrix_apply hF a b]
    have hma (r c : ι) : maSum Ψ r c = ∑' k : ℕ, Ψ k r c := tsum_matrix_apply hsΨ r c
    have hprod_cd (c d : ι) : Summable fun p : ℕ × ℕ ↦ Ψ p.1 a c * Ψ p.2 b d :=
      (Summable.mul_of_nonneg (hΨ a c) (hΨ b d) (fun _ ↦ abs_nonneg _)
        (fun _ ↦ abs_nonneg _)).of_norm_bounded fun p ↦ by simp
    have hcd (c d : ι) :
        Summable fun p : ℕ × ℕ ↦ covU c d * (Ψ p.1 a c * Ψ p.2 b d) :=
      (hprod_cd c d).mul_left (covU c d)
    have hmab (c d : ι) :
        covU c d * (maSum Ψ a c * maSum Ψ b d) =
          ∑' p : ℕ × ℕ, covU c d * (Ψ p.1 a c * Ψ p.2 b d) := by
      rw [hma a c, hma b d, (hΨ a c).of_abs.tsum_mul_tsum (hΨ b d).of_abs (hprod_cd c d),
        ← (hprod_cd c d).tsum_mul_left (covU c d)]
    have h1 : (maSum Ψ * covU * (maSum Ψ)ᵀ) a b =
        ∑ c : ι, ∑ d : ι, ∑' p : ℕ × ℕ, covU c d * (Ψ p.1 a c * Ψ p.2 b d) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hmab c d]; ring
    rw [h1]
    have hc_sum (c : ι) : (∑ d : ι, ∑' p : ℕ × ℕ, covU c d * (Ψ p.1 a c * Ψ p.2 b d)) =
        ∑' p : ℕ × ℕ, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d) :=
      (hasSum_sum fun d _ ↦ (hcd c d).hasSum).tsum_eq.symm
    have h_all : (∑ c : ι, ∑' p : ℕ × ℕ, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d)) =
        ∑' p : ℕ × ℕ, ∑ c : ι, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d) :=
      (hasSum_sum fun c _ ↦ (summable_sum fun d _ ↦ hcd c d).hasSum).tsum_eq.symm
    calc ∑ c : ι, ∑ d : ι, ∑' p : ℕ × ℕ, covU c d * (Ψ p.1 a c * Ψ p.2 b d)
        = ∑ c : ι, ∑' p : ℕ × ℕ, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d) :=
          Finset.sum_congr rfl fun c _ ↦ hc_sum c
      _ = ∑' p : ℕ × ℕ, ∑ c : ι, ∑ d : ι, covU c d * (Ψ p.1 a c * Ψ p.2 b d) := h_all
      _ = ∑' p : ℕ × ℕ, F p a b := tsum_congr fun p ↦ by
          simp only [F, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  let G : ℤ × ℕ → Matrix ι ι ℝ := fun q ↦ F (natProdEquivDiff.symm q)
  have hG : Summable G := natProdEquivDiff.symm.summable_iff.2 hF
  have hfib : (∑' i : ℤ, maAutocov Ψ covU i) = ∑' q : ℤ × ℕ, G q := by
    calc (∑' i : ℤ, maAutocov Ψ covU i)
        = ∑' i : ℤ, ∑' m : ℕ, G (i, m) := tsum_congr fun i ↦ by
          by_cases hi : 0 ≤ i
          · simp only [maAutocov, hi, ↓reduceIte, G, natProdEquivDiff, Equiv.coe_fn_symm_mk]; rfl
          · simp only [maAutocov, hi, ↓reduceIte, G, natProdEquivDiff, Equiv.coe_fn_symm_mk]; rfl
      _ = ∑' q : ℤ × ℕ, G q := hG.tsum_prod.symm
  rw [hfib, natProdEquivDiff.symm.tsum_eq F, hprod_eq]

/-- `L²` convergence and summability criterion for infinite series in a Banach space. -/
lemma eLpNorm_tsum_le_of_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [CompleteSpace E] {f : ℕ → Ω → E} {g : ℕ → ℝ}
    (hf : ∀ l, AEStronglyMeasurable (f l) P) (hg0 : ∀ l, 0 ≤ g l) (hg : Summable g)
    (hbd : ∀ l, eLpNorm (f l) 2 P ≤ ENNReal.ofReal (g l)) :
    (∀ᵐ ω ∂P, Summable fun l : ℕ ↦ f l ω) ∧
      AEStronglyMeasurable (fun ω ↦ ∑' l : ℕ, f l ω) P ∧
      eLpNorm (fun ω ↦ ∑' l : ℕ, f l ω) 2 P ≤ ENNReal.ofReal (∑' l : ℕ, g l) := by
  have htsum_ne : (∑' l : ℕ, eLpNorm (f l) 2 P) ≠ ∞ := by
    refine ((tsum_le_tsum hbd).trans_lt ?_).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P, Summable fun l : ℕ ↦ f l ω :=
    (summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) htsum_ne).mono fun _ h ↦ h.of_norm
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑' l : ℕ, f l ω) P := by
    refine aestronglyMeasurable_of_tendsto_ae (f := fun N ω ↦ ∑ l ∈ Finset.range N, f l ω) atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hf l) ?_
    filter_upwards [hae] with ω hω
    exact hω.hasSum.tendsto_sum_nat
  have hS (N : ℕ) : eLpNorm (fun ω ↦ ∑ l ∈ Finset.range N, f l ω) 2 P ≤
      ENNReal.ofReal (∑' l : ℕ, g l) := by
    have hsum_fn : (fun ω ↦ ∑ l ∈ Finset.range N, f l ω) = ∑ l ∈ Finset.range N, f l := by
      ext ω; simp
    rw [hsum_fn]
    calc eLpNorm (∑ l ∈ Finset.range N, f l) 2 P
        ≤ ∑ l ∈ Finset.range N, eLpNorm (f l) 2 P := eLpNorm_sum_le one_le_two
      _ ≤ ∑ l ∈ Finset.range N, ENNReal.ofReal (g l) := Finset.sum_le_sum fun l _ ↦ hbd l
      _ = ENNReal.ofReal (∑ l ∈ Finset.range N, g l) :=
          (ENNReal.ofReal_sum_of_nonneg fun l _ ↦ hg0 l).symm
      _ ≤ ENNReal.ofReal (∑' l : ℕ, g l) :=
          ENNReal.ofReal_le_ofReal (hg.sum_le_tsum (Finset.range N) fun l _ ↦ hg0 l)
  have heLp : eLpNorm (fun ω ↦ ∑' l : ℕ, f l ω) 2 P ≤ ENNReal.ofReal (∑' l : ℕ, g l) :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hS)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ hf l) hmeas
      (hae.mono fun _ h ↦ h.hasSum.tendsto_sum_nat)
  exact ⟨hae, hmeas, heLp⟩

/-- `L²` operator-norm contraction for continuous linear maps. -/
lemma eLpNorm_clm_le {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (f : Ω → E) (hf : AEStronglyMeasurable f P) :
    eLpNorm (fun ω ↦ T (f ω)) 2 P ≤ ENNReal.ofReal ‖T‖ * eLpNorm f 2 P := by
  calc eLpNorm (fun ω ↦ T (f ω)) 2 P
      ≤ eLpNorm (fun ω ↦ ‖T‖ * ‖f ω‖) 2 P :=
        eLpNorm_mono_real (T.continuous.comp_aestronglyMeasurable hf) fun ω ↦ T.le_opNorm (f ω)
    _ = ‖‖T‖‖ₑ * eLpNorm (fun ω ↦ ‖f ω‖) 2 P := by
        simpa [Pi.smul_def, smul_eq_mul] using eLpNorm_const_smul ‖T‖ (fun ω ↦ ‖f ω‖) 2 P
    _ = ENNReal.ofReal ‖T‖ * eLpNorm f 2 P := by
        rw [eLpNorm_norm _ hf, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg T)]

/-- Bound on `eLpNorm f 2 P` from an integral squared-norm bound. -/
lemma eLpNorm_two_le_sqrt_of_integral_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) {B : ℝ}
    (hint : ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ B) : eLpNorm f 2 P ≤ ENNReal.ofReal (Real.sqrt B) := by
  have hnorm : lpNorm f 2 P = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    norm_num [Real.sqrt_eq_rpow]
  rw [← ofReal_lpNorm hf, hnorm]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint)

private lemma integral_inner_whiteNoise {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι}
    {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P) (j₁ j₂ : ℤ) :
    Integrable (fun ω ↦ ⟪u j₁ ω, u j₂ ω⟫) P ∧
      ∫ ω, ⟪u j₁ ω, u j₂ ω⟫ ∂P = if j₁ = j₂ then covU.trace else 0 := by
  have hmem (j : ℤ) (a : ι) : MemLp (fun ω ↦ u j ω a) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hu.1 j)
  have hmean0 (j : ℤ) (a : ι) : ∫ ω, u j ω a ∂P = 0 := by
    have heq : ∫ ω, u j ω a ∂P = (EuclideanSpace.proj (𝕜 := ℝ) a) (∫ ω, u j ω ∂P) := by
      simpa only [PiLp.proj_apply] using
        (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm ((hu.1 j).integrable one_le_two)
    rw [heq, hu.2.1 j, map_zero]
  have hint_a (a : ι) : Integrable (fun ω ↦ u j₁ ω a * u j₂ ω a) P :=
    (hmem j₁ a).integrable_mul (hmem j₂ a)
  have hinner_eq : (fun ω ↦ ⟪u j₁ ω, u j₂ ω⟫) = fun ω ↦ ∑ a : ι, u j₁ ω a * u j₂ ω a := by
    ext ω; simp [PiLp.inner_apply, mul_comm]
  refine ⟨by rw [hinner_eq]; exact integrable_finsetSum _ fun a _ ↦ hint_a a, ?_⟩
  rw [hinner_eq, integral_finsetSum _ fun a _ ↦ hint_a a]
  have hterm (a : ι) : ∫ ω, u j₁ ω a * u j₂ ω a ∂P = if j₁ = j₂ then covU a a else 0 := by
    have hcov_sub := ProbabilityTheory.covariance_eq_sub (hmem j₁ a) (hmem j₂ a)
    change cov[fun ω ↦ u j₁ ω a, fun ω ↦ u j₂ ω a; P] =
      (∫ ω, u j₁ ω a * u j₂ ω a ∂P) - (∫ ω, u j₁ ω a ∂P) * (∫ ω, u j₂ ω a ∂P) at hcov_sub
    rw [hmean0 j₁ a, hmean0 j₂ a, mul_zero, sub_zero] at hcov_sub
    rw [← hcov_sub]
    split_ifs with heq
    · subst heq
      have hpa : Continuous (fun z : EuclideanSpace ℝ ι ↦ z a) :=
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
      have hc : cov[fun ω ↦ u j₁ ω a, fun ω ↦ u j₁ ω a; P] =
          cov[fun z : EuclideanSpace ℝ ι ↦ z a, fun z ↦ z a; P.map (u j₁)] :=
        (covariance_map_fun hpa.aestronglyMeasurable hpa.aestronglyMeasurable
          (hu.1 j₁).aestronglyMeasurable.aemeasurable).symm
      rw [hc, ← TauCeti.covMatrix_apply, hu.2.2.1 j₁]
    · exact hu.2.2.2 j₁ j₂ heq a a
  simp only [hterm]; split_ifs with heq
  · rfl
  · simp

/-- Exact second moment of a linear combination of vector white noise terms. -/
lemma integral_norm_sum_smul_whiteNoise_sq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι}
    {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P) (s : Finset ℤ) (c : ℤ → ℝ) :
    ∫ ω, ‖∑ j ∈ s, c j • u j ω‖ ^ 2 ∂P = (∑ j ∈ s, c j ^ 2) * covU.trace := by
  have hexp (ω : Ω) : ‖∑ j ∈ s, c j • u j ω‖ ^ 2 =
      ∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ * c j₂) * ⟪u j₁ ω, u j₂ ω⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint (j₁ j₂ : ℤ) : Integrable (fun ω ↦ (c j₁ * c j₂) * ⟪u j₁ ω, u j₂ ω⟫) P :=
    (integral_inner_whiteNoise hu j₁ j₂).1.const_mul (c j₁ * c j₂)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint j₁ j₂]
  calc ∑ j₁ ∈ s, ∫ ω, ∑ j₂ ∈ s, (c j₁ * c j₂) * ⟪u j₁ ω, u j₂ ω⟫ ∂P
      = ∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ * c j₂) * ∫ ω, ⟪u j₁ ω, u j₂ ω⟫ ∂P := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [integral_finsetSum _ fun j₂ _ ↦ hint j₁ j₂]
        exact Finset.sum_congr rfl fun j₂ _ ↦ integral_const_mul _ _
    _ = ∑ j₁ ∈ s, ∑ j₂ ∈ s, (c j₁ * c j₂) * (if j₁ = j₂ then covU.trace else 0) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [(integral_inner_whiteNoise hu j₁ j₂).2]
    _ = (∑ j ∈ s, c j ^ 2) * covU.trace := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ by simp [hne.symm]) (fun hm ↦ absurd hj₁ hm)]
        simp [sq]

/-- Nonnegativity of `covU.trace` for any white noise innovation covariance. -/
lemma covU_trace_nonneg {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsVecWhiteNoise u covU P) : 0 ≤ covU.trace := by
  have h := integral_norm_sum_smul_whiteNoise_sq hu {0} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, one_pow, one_mul] at h
  rw [← h]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Summability, `MemLp 2`, and `L²` truncation convergence for a general `MA(∞)` series. -/
lemma maSeries_memLp_and_tendsto {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    (s : ℤ) :
    (∀ᵐ ω ∂P, Summable fun l : ℕ ↦ (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) ∧
      MemLp (fun ω ↦ ∑' l : ℕ, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) 2 P ∧
      Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦
        (∑' l : ℕ, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) -
          ∑ l ∈ Finset.range N, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) 2 P) atTop (𝓝 0) := by
  obtain ⟨C, hCu⟩ := hu.exists_eLpNorm_le
  have hop := summable_toEuclideanLin_opNorm_of_entry_abs hΨ
  let g : ℕ → ℝ := fun l ↦ ‖(Ψ l).toEuclideanLin.toContinuousLinearMap‖ * max C 0
  have hg0 (l : ℕ) : 0 ≤ g l := mul_nonneg (norm_nonneg _) (le_max_right C 0)
  have hg : Summable g := hop.mul_right (max C 0)
  have hterm_bd (l : ℕ) :
      eLpNorm (fun ω ↦ (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) 2 P ≤ ENNReal.ofReal (g l) := by
    have h1 := eLpNorm_clm_le ((Ψ l).toEuclideanLin.toContinuousLinearMap) (u (s - (l : ℤ)))
      (hu.1 (s - (l : ℤ))).aestronglyMeasurable
    have h2 : ENNReal.ofReal ‖(Ψ l).toEuclideanLin.toContinuousLinearMap‖ *
          eLpNorm (u (s - (l : ℤ))) 2 P ≤
        ENNReal.ofReal ‖(Ψ l).toEuclideanLin.toContinuousLinearMap‖ * ENNReal.ofReal (max C 0) :=
      mul_le_mul_of_nonneg_left
        ((hCu (s - (l : ℤ))).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))) (by positivity)
    exact h1.trans (h2.trans_eq (ENNReal.ofReal_mul (norm_nonneg _)).symm)
  let f : ℕ → Ω → EuclideanSpace ℝ ι := fun l ω ↦ (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)
  have hf (l : ℕ) : AEStronglyMeasurable (f l) P :=
    ((Ψ l).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      (hu.1 (s - (l : ℤ))).aestronglyMeasurable)
  obtain ⟨hae, hmeas, heLp⟩ := eLpNorm_tsum_le_of_bound hf hg0 hg hterm_bd
  have hmem : MemLp (fun ω ↦ ∑' l : ℕ, f l ω) 2 P := heLp.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hae, hmem, ?_⟩
  have htail_bd (N : ℕ) : eLpNorm (fun ω ↦ (∑' l : ℕ, f l ω) -
      ∑ l ∈ Finset.range N, f l ω) 2 P ≤ ENNReal.ofReal (∑' k : ℕ, g (k + N)) := by
    have hae_eq : (fun ω ↦ (∑' l : ℕ, f l ω) - ∑ l ∈ Finset.range N, f l ω) =ᵐ[P]
        fun ω ↦ ∑' k : ℕ, f (k + N) ω := hae.mono fun ω hω ↦ by
      dsimp only
      rw [← hω.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [eLpNorm_congr_ae hae_eq]
    have hbd_shift (k : ℕ) : eLpNorm (f (k + N)) 2 P ≤ ENNReal.ofReal (g (k + N)) :=
      hterm_bd (k + N)
    exact (eLpNorm_tsum_le_of_bound (fun k ↦ hf (k + N)) (fun k ↦ hg0 (k + N))
      ((summable_nat_add_iff N).2 hg) hbd_shift).2.2
  have htail_sum : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, g (k + N)) =
        fun N ↦ (∑' l : ℕ, g l) - ∑ l ∈ Finset.range N, g l := funext fun N ↦ by
      rw [← hg.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [heq, ← sub_self (∑' l : ℕ, g l)]
    exact tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal htail_sum)
    (fun _ ↦ bot_le) htail_bd

/-- Measurability of a stationary `MA(∞)` process. -/
lemma aestronglyMeasurable_maSeries {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ ι) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    (t : ℤ) : AEStronglyMeasurable (maSeries μ Ψ u t) P :=
  aestronglyMeasurable_const.add (maSeries_memLp_and_tendsto hΨ hu t).2.1.aestronglyMeasurable

/-- Mean-zero check for `L²` limits of centered partial sums. -/
private lemma integral_eq_zero_of_tendsto_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (S : ℕ → Ω → ℝ)
    (hS : ∀ N, MemLp (S N) 2 P) (hS0 : ∀ N, ∫ ω, S N ω ∂P = 0)
    (hlim : Tendsto (fun N ↦ (hS N).toLp (S N)) atTop (𝓝 (hY.toLp Y))) :
    ∫ ω, Y ω ∂P = 0 := by
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hcont : Tendsto (fun N ↦ ⟪oneLp, (hS N).toLp (S N)⟫) atTop (𝓝 ⟪oneLp, hY.toLp Y⟫) :=
    tendsto_const_nhds.inner hlim
  have heq1 (Z : Ω → ℝ) (hZ : MemLp Z 2 P) : ⟪oneLp, hZ.toLp Z⟫ = ∫ ω, Z ω ∂P := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hZ.coeFn_toLp] with ω h1 h2
    rw [h1, h2]; simp
  have hz : (fun N ↦ ⟪oneLp, (hS N).toLp (S N)⟫) = fun _ ↦ 0 := funext fun N ↦ by
    rw [heq1 _ (hS N), hS0 N]
  rw [hz] at hcont
  rw [← heq1 Y hY]
  exact tendsto_nhds_unique hcont tendsto_const_nhds

private lemma whiteNoise_lin_integral_zero {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    (M : Matrix ι ι ℝ) (c : ι) (s : ℤ) :
    ∫ ω, (M.toEuclideanLin (u s ω)) c ∂P = 0 := by
  let T : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) c).comp M.toEuclideanLin.toContinuousLinearMap
  have heq : (fun ω ↦ (M.toEuclideanLin (u s ω)) c) = fun ω ↦ T (u s ω) := rfl
  rw [heq, T.integral_comp_comm ((hu.1 s).integrable one_le_two), hu.2.1 s, map_zero]

private lemma maSeries_trunc_cov_term {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Ψ : ℕ → Matrix ι ι ℝ) {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsVecWhiteNoise u covU P) (t i : ℤ) (a b : ι) (l m : ℕ) :
    ∫ ω, ((Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a *
      ((Ψ m).toEuclideanLin (u (t - i - (m : ℤ)) ω)) b ∂P =
      if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0 := by
  have hexp (ω : Ω) : ((Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a *
      ((Ψ m).toEuclideanLin (u (t - i - (m : ℤ)) ω)) b =
      ∑ c : ι, ∑ d : ι, (Ψ l a c * Ψ m b d) *
        (u (t - (l : ℤ)) ω c * u (t - i - (m : ℤ)) ω d) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hu_int (s₁ s₂ : ℤ) (c d : ι) :
      Integrable (fun ω ↦ u s₁ ω c * u s₂ ω d) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' (hu.1 s₁)).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) d).comp_memLp' (hu.1 s₂))
  have hu_mean0 (s : ℤ) (c : ι) : ∫ ω, u s ω c ∂P = 0 := by
    have heq : ∫ ω, u s ω c ∂P = (EuclideanSpace.proj (𝕜 := ℝ) c) (∫ ω, u s ω ∂P) := by
      simpa only [PiLp.proj_apply] using
        (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm ((hu.1 s).integrable one_le_two)
    rw [heq, hu.2.1 s, map_zero]
  have hu_cov (c d : ι) :
      ∫ ω, u (t - (l : ℤ)) ω c * u (t - i - (m : ℤ)) ω d ∂P =
        if (l : ℤ) - (m : ℤ) = i then covU c d else 0 := by
    have hcs := ProbabilityTheory.covariance_eq_sub
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' (hu.1 (t - (l : ℤ))))
      ((EuclideanSpace.proj (𝕜 := ℝ) d).comp_memLp' (hu.1 (t - i - (m : ℤ))))
    change cov[fun ω ↦ u (t - (l : ℤ)) ω c, fun ω ↦ u (t - i - (m : ℤ)) ω d; P] =
      (∫ ω, u (t - (l : ℤ)) ω c * u (t - i - (m : ℤ)) ω d ∂P) -
        (∫ ω, u (t - (l : ℤ)) ω c ∂P) * (∫ ω, u (t - i - (m : ℤ)) ω d ∂P) at hcs
    rw [hu_mean0, hu_mean0, mul_zero, sub_zero] at hcs
    rw [← hcs]; split_ifs with hlm
    · have hidx : t - (l : ℤ) = t - i - (m : ℤ) := by omega
      have hpc : Continuous (fun z : EuclideanSpace ℝ ι ↦ z c) :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous
      have hpd : Continuous (fun z : EuclideanSpace ℝ ι ↦ z d) :=
        (EuclideanSpace.proj (𝕜 := ℝ) d).continuous
      have hc : cov[fun ω ↦ u (t - (l : ℤ)) ω c,
            fun ω ↦ u (t - i - (m : ℤ)) ω d; P] =
          cov[fun z : EuclideanSpace ℝ ι ↦ z c,
            fun z ↦ z d; P.map (u (t - i - (m : ℤ)))] := by
        rw [hidx]
        exact (covariance_map_fun hpc.aestronglyMeasurable hpd.aestronglyMeasurable
          (hu.1 (t - i - (m : ℤ))).aestronglyMeasurable.aemeasurable).symm
      rw [hc, ← TauCeti.covMatrix_apply, hu.2.2.1 (t - i - (m : ℤ))]
    · exact hu.2.2.2 _ _ (by omega) c d
  simp_rw [hexp]
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
    (hu_int _ _ c d).const_mul _]
  calc ∑ c : ι, ∫ ω, ∑ d : ι, (Ψ l a c * Ψ m b d) *
        (u (t - (l : ℤ)) ω c * u (t - i - (m : ℤ)) ω d) ∂P
      = ∑ c : ι, ∑ d : ι, (Ψ l a c * Ψ m b d) *
          (if (l : ℤ) - (m : ℤ) = i then covU c d else 0) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finsetSum _ fun d _ ↦ (hu_int _ _ c d).const_mul _]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [integral_const_mul, hu_cov c d]
    _ = if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0 := by
        split_ifs with hlm
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
        · simp

private lemma tendsto_trunc_maAutocov {ι : Type*} [Fintype ι] {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|) (covU : Matrix ι ι ℝ) (i : ℤ) (a b : ι) :
    Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
      if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0)
      atTop (𝓝 (maAutocov Ψ covU i a b)) := by
  have hp := summable_prod_mul_cov_transpose covU hΨ
  have hs1 : Summable fun l : ℕ ↦ (Ψ (l + i.toNat) * covU * (Ψ l)ᵀ) a b := by
    have hs := hp.comp_injective (i := fun l : ℕ ↦ (l + i.toNat, l))
      fun _ _ h ↦ congrArg Prod.snd h
    exact (Pi.summable.mp (Pi.summable.mp hs a) b)
  have hs2 : Summable fun k : ℕ ↦ (Ψ k * covU * (Ψ (k + (-i).toNat))ᵀ) a b := by
    have hs := hp.comp_injective (i := fun k : ℕ ↦ (k, k + (-i).toNat))
      fun _ _ h ↦ congrArg Prod.fst h
    exact (Pi.summable.mp (Pi.summable.mp hs a) b)
  by_cases hi : 0 ≤ i
  · have hsum_N (N : ℕ) (hN : i.toNat ≤ N) :
        (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0) =
          ∑ m ∈ Finset.range (N - i.toNat), (Ψ (m + i.toNat) * covU * (Ψ m)ᵀ) a b := by
      rw [Finset.sum_comm]
      have heq (m : ℕ) (_ : m ∈ Finset.range N) :
          (∑ l ∈ Finset.range N,
            if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0) =
            if m < N - i.toNat then (Ψ (m + i.toNat) * covU * (Ψ m)ᵀ) a b else 0 := by
        split_ifs with hlt
        · rw [Finset.sum_eq_single (m + i.toNat)]
          · exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          · intro l _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
        · exact Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.2 fun heq ↦
            absurd (Finset.mem_range.1 hl) (by omega)
      rw [Finset.sum_congr rfl heq, ← Finset.sum_filter]
      have hf : Finset.filter (fun m ↦ m < N - i.toNat) (Finset.range N) =
          Finset.range (N - i.toNat) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have hts : maAutocov Ψ covU i a b = ∑' l : ℕ, (Ψ (l + i.toNat) * covU * (Ψ l)ᵀ) a b := by
      simp only [maAutocov, hi, ↓reduceIte]
      exact tsum_matrix_apply
        (hp.comp_injective (i := fun l : ℕ ↦ (l + i.toNat, l))
          fun _ _ h ↦ congrArg Prod.snd h) a b
    rw [hts]
    refine (hs1.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat i.toNat)).congr' ?_
    exact (eventually_ge_atTop i.toNat).mono fun N hN ↦ (hsum_N N hN).symm
  · have hsum_N (N : ℕ) (hN : (-i).toNat ≤ N) :
        (∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0) =
          ∑ l ∈ Finset.range (N - (-i).toNat), (Ψ l * covU * (Ψ (l + (-i).toNat))ᵀ) a b := by
      have heq (l : ℕ) (_ : l ∈ Finset.range N) :
          (∑ m ∈ Finset.range N,
            if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0) =
            if l < N - (-i).toNat then (Ψ l * covU * (Ψ (l + (-i).toNat))ᵀ) a b else 0 := by
        split_ifs with hlt
        · rw [Finset.sum_eq_single (l + (-i).toNat)]
          · exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          · intro m _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
          · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
        · exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.2 fun heq ↦
            absurd (Finset.mem_range.1 hm) (by omega)
      rw [Finset.sum_congr rfl heq, ← Finset.sum_filter]
      have hf : Finset.filter (fun l ↦ l < N - (-i).toNat) (Finset.range N) =
          Finset.range (N - (-i).toNat) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    have hts : maAutocov Ψ covU i a b = ∑' k : ℕ, (Ψ k * covU * (Ψ (k + (-i).toNat))ᵀ) a b := by
      simp only [maAutocov, hi, ↓reduceIte]
      exact tsum_matrix_apply
        (hp.comp_injective (i := fun k : ℕ ↦ (k, k + (-i).toNat))
          fun _ _ h ↦ congrArg Prod.fst h) a b
    rw [hts]
    refine (hs2.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat (-i).toNat)).congr' ?_
    exact (eventually_ge_atTop (-i).toNat).mono fun N hN ↦ (hsum_N N hN).symm

/-- Exact coordinatewise covariance of a stationary `MA(∞)` process driven by vector white noise:
`cov[(maSeries μ Ψ u t) a, (maSeries μ Ψ u (t - i)) b; P] = maAutocov Ψ covU i a b`. -/
theorem cov_maSeries_eq_maAutocov {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ ι) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P)
    (t i : ℤ) (a b : ι) :
    cov[fun ω ↦ maSeries μ Ψ u t ω a, fun ω ↦ maSeries μ Ψ u (t - i) ω b; P] =
      maAutocov Ψ covU i a b := by
  have hst := maSeries_memLp_and_tendsto hΨ hu t
  have hsi := maSeries_memLp_and_tendsto hΨ hu (t - i)
  let Y₁ : Ω → ℝ := fun ω ↦ (∑' l : ℕ, (Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a
  let Y₂ : Ω → ℝ := fun ω ↦ (∑' l : ℕ, (Ψ l).toEuclideanLin (u (t - i - (l : ℤ)) ω)) b
  have hY₁_mem : MemLp Y₁ 2 P := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hst.2.1
  have hY₂_mem : MemLp Y₂ 2 P := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hsi.2.1
  have hcov_shift :
      cov[fun ω ↦ maSeries μ Ψ u t ω a, fun ω ↦ maSeries μ Ψ u (t - i) ω b; P] =
        cov[Y₁, Y₂; P] := by
    have hL : (fun ω ↦ maSeries μ Ψ u t ω a) = fun ω ↦ μ a + Y₁ ω := rfl
    have hR : (fun ω ↦ maSeries μ Ψ u (t - i) ω b) = fun ω ↦ μ b + Y₂ ω := rfl
    rw [hL, hR, ProbabilityTheory.covariance_const_add_left (hY₁_mem.integrable one_le_two),
      ProbabilityTheory.covariance_const_add_right (hY₂_mem.integrable one_le_two)]
  let S₁ : ℕ → Ω → ℝ := fun N ω ↦ ∑ l ∈ Finset.range N, ((Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a
  let S₂ : ℕ → Ω → ℝ := fun N ω ↦
    ∑ l ∈ Finset.range N, ((Ψ l).toEuclideanLin (u (t - i - (l : ℤ)) ω)) b
  have hS₁_mem (N : ℕ) : MemLp (S₁ N) 2 P := memLp_finsetSum _ fun l _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp'
      ((Ψ l).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _))
  have hS₂_mem (N : ℕ) : MemLp (S₂ N) 2 P := memLp_finsetSum _ fun l _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp'
      ((Ψ l).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _))
  have hS_lim (s : ℤ) (c : ι) (hs_lim : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦
        (∑' l : ℕ, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) -
          ∑ l ∈ Finset.range N, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) 2 P) atTop (𝓝 0))
      (S : ℕ → Ω → ℝ) (hS_meas : ∀ N, AEStronglyMeasurable (S N) P)
      (hS_eq : ∀ N ω, S N ω =
        (∑ l ∈ Finset.range N, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) c)
      (Y : Ω → ℝ) (hY_meas : AEStronglyMeasurable Y P)
      (hY_eq : ∀ ω, Y ω = (∑' l : ℕ, (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) c) :
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ S N ω - Y ω) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_lim
      (fun _ ↦ bot_le) fun N ↦ eLpNorm_mono ((hS_meas N).sub hY_meas) fun ω ↦ ?_
    rw [hS_eq N ω, hY_eq ω, norm_sub_rev, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le _ c
  have hS₁_lim : Tendsto (fun N ↦ (hS₁_mem N).toLp (S₁ N)) atTop (𝓝 (hY₁_mem.toLp Y₁)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S₁ hS₁_mem Y₁ hY₁_mem).2
      (hS_lim t a hst.2.2 S₁ (fun N ↦ (hS₁_mem N).aestronglyMeasurable)
        (fun N ω ↦ by simp [S₁]) Y₁ hY₁_mem.aestronglyMeasurable (fun _ ↦ rfl))
  have hS₂_lim : Tendsto (fun N ↦ (hS₂_mem N).toLp (S₂ N)) atTop (𝓝 (hY₂_mem.toLp Y₂)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S₂ hS₂_mem Y₂ hY₂_mem).2
      (hS_lim (t - i) b hsi.2.2 S₂ (fun N ↦ (hS₂_mem N).aestronglyMeasurable)
        (fun N ω ↦ by simp [S₂]) Y₂ hY₂_mem.aestronglyMeasurable (fun _ ↦ rfl))
  have hS_int0 (s : ℤ) (c : ι) (N : ℕ) :
      ∫ ω, ∑ l ∈ Finset.range N, ((Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) c ∂P = 0 := by
    have hmem_l (l : ℕ) : Integrable (fun ω ↦ ((Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω)) c) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp'
        ((Ψ l).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _))).integrable one_le_two
    rw [integral_finsetSum _ fun l _ ↦ hmem_l l]
    exact Finset.sum_eq_zero fun l _ ↦ whiteNoise_lin_integral_zero hu (Ψ l) c (s - (l : ℤ))
  have hY₁_0 : ∫ ω, Y₁ ω ∂P = 0 :=
    integral_eq_zero_of_tendsto_lp hY₁_mem S₁ hS₁_mem (hS_int0 t a) hS₁_lim
  have hY₂_0 : ∫ ω, Y₂ ω ∂P = 0 :=
    integral_eq_zero_of_tendsto_lp hY₂_mem S₂ hS₂_mem (hS_int0 (t - i) b) hS₂_lim
  have hinner_eq : cov[Y₁, Y₂; P] = ⟪hY₁_mem.toLp Y₁, hY₂_mem.toLp Y₂⟫ := by
    rw [ProbabilityTheory.covariance_eq_sub hY₁_mem hY₂_mem, hY₁_0, hY₂_0, mul_zero, sub_zero,
      MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hY₁_mem.coeFn_toLp, hY₂_mem.coeFn_toLp] with ω h1 h2
    rw [h1, h2]; simp [mul_comm]
  have hinner_lim : Tendsto (fun N : ℕ ↦ ⟪(hS₁_mem N).toLp (S₁ N), (hS₂_mem N).toLp (S₂ N)⟫)
      atTop (𝓝 ⟪hY₁_mem.toLp Y₁, hY₂_mem.toLp Y₂⟫) := hS₁_lim.inner hS₂_lim
  have hS_inner_eq (N : ℕ) :
      ⟪(hS₁_mem N).toLp (S₁ N), (hS₂_mem N).toLp (S₂ N)⟫ =
        ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          if (l : ℤ) - (m : ℤ) = i then (Ψ l * covU * (Ψ m)ᵀ) a b else 0 := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun ω ↦ ⟪((hS₁_mem N).toLp (S₁ N)) ω, ((hS₂_mem N).toLp (S₂ N)) ω⟫) =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a *
            ((Ψ m).toEuclideanLin (u (t - i - (m : ℤ)) ω)) b := by
      filter_upwards [(hS₁_mem N).coeFn_toLp, (hS₂_mem N).coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      simp only [S₁, S₂, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]
    rw [integral_congr_ae hae]
    have hint_lm (l m : ℕ) : Integrable (fun ω ↦
        ((Ψ l).toEuclideanLin (u (t - (l : ℤ)) ω)) a *
          ((Ψ m).toEuclideanLin (u (t - i - (m : ℤ)) ω)) b) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp'
        ((Ψ l).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _))).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp'
          ((Ψ m).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hu.1 _)))
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hint_lm l m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hint_lm l m]
    exact Finset.sum_congr rfl fun m _ ↦ maSeries_trunc_cov_term Ψ hu t i a b l m
  rw [hcov_shift, hinner_eq]
  simp_rw [hS_inner_eq] at hinner_lim
  exact tendsto_nhds_unique hinner_lim (tendsto_trunc_maAutocov hΨ covU i a b)

end MAProcess

end Papers.arxiv_2410_10502
