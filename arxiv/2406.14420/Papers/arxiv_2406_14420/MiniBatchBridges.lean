module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v1), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.StochasticQuantization
public import PaperLib.Optimization.Compression.TopK
public import Papers.arxiv_2406_14420.Defs

/-!
# Mini-Batch Uniform Sampling Bridges and Block-Embedding Compressors

Uniform without-replacement mini-batch sampling unbiasedness and $O(\sigma^2 / B)$ bounded-variance
bridges for `miniBatchSurrogateGrad` and `miniBatchPrivateSurrogateGrad` under
`Optimization.randKMeasure`, together with Top-$k$ (`Optimization.topKApply`) and stochastic
quantization (`Optimization.qsgdApply`) contractive compressor bridges on `BlockEmbed`
(`arXiv:2406.14420v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».integral_miniBatchSurrogateGrad_randKMeasure`,
  `Papers.«arxiv-2406.14420».integral_miniBatchPrivateSurrogateGrad_randKMeasure`,
  `Papers.«arxiv-2406.14420».integral_norm_miniBatchSurrogateGrad_sub_sq_le`,
  `Papers.«arxiv-2406.14420».integral_norm_miniBatchPrivateSurrogateGrad_sub_sq_le`:
  unbiasedness and $O(\sigma^2 / B)$ bounded-variance bridges for uniform without-replacement
  mini-batch sampling over `Optimization.randKMeasure`.
* `Papers.«arxiv-2406.14420».isDetContractiveCompressor_topK_blockEmbed`,
  `Papers.«arxiv-2406.14420».isContractiveCompressor_qsgd_blockEmbed`:
  deterministic Top-$k$ and stochastic QSGD contractive compressor bridges on `BlockEmbed`.

## Source correspondence

* `training_method.tex:84-118`, `convergence_guarantees.tex:8-43`:
  `integral_miniBatchSurrogateGrad_randKMeasure`,
  `integral_miniBatchPrivateSurrogateGrad_randKMeasure`,
  `integral_norm_miniBatchSurrogateGrad_sub_sq_le`,
  `integral_norm_miniBatchPrivateSurrogateGrad_sub_sq_le`.
* `experiments.tex:5-27`: `isDetContractiveCompressor_topK_blockEmbed`,
  `isContractiveCompressor_qsgd_blockEmbed`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Mini-batch uniform sampling unbiasedness and bounded-variance bridges -/

section MiniBatchBridges

private lemma card_filter_mem_powersetCard_fin {N B : ℕ} (hB : 1 ≤ B) (n : Fin N) :
    ((Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S)).card =
      Nat.choose (N - 1) (B - 1) := by
  rw [show (Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S) =
      (Finset.univ.powersetCard B).filter ({n} ⊆ ·) from by ext S; simp,
    Finset.card_filter_powersetCard_subset {n} Finset.univ B (Finset.subset_univ _)
      (by simpa using hB), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

private lemma card_filter_pair_mem_powersetCard_fin {N B : ℕ} (hB : 2 ≤ B) {n m : Fin N}
    (hnm : n ≠ m) :
    ((Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S ∧ m ∈ S)).card =
      Nat.choose (N - 2) (B - 2) := by
  have hc : ({n, m} : Finset (Fin N)).card = 2 := Finset.card_pair hnm
  rw [show (Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S ∧ m ∈ S) =
      (Finset.univ.powersetCard B).filter ({n, m} ⊆ ·) from by
      ext S; simp [Finset.insert_subset_iff],
    Finset.card_filter_powersetCard_subset {n, m} Finset.univ B (Finset.subset_univ _)
      (hc ▸ hB), Finset.card_univ, Fintype.card_fin, hc]

private lemma choose_pred_div_choose_real {N B : ℕ} (hB : 1 ≤ B) (hBN : B ≤ N) :
    (Nat.choose (N - 1) (B - 1) : ℝ) / (Nat.choose N B : ℝ) = (B : ℝ) / (N : ℝ) := by
  have hnat : N * Nat.choose (N - 1) (B - 1) = Nat.choose N B * B := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (B - 1)
    rwa [Nat.sub_add_cancel (hB.trans hBN), Nat.sub_add_cancel hB] at h
  have hcast : (N : ℝ) * (Nat.choose (N - 1) (B - 1) : ℝ) = (Nat.choose N B : ℝ) * (B : ℝ) := by
    exact_mod_cast hnat
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hBN).ne')
    (Nat.cast_ne_zero.mpr (by omega))).mpr (by linarith)

private lemma choose_pred_two_div_choose_real {N B : ℕ} (hB : 2 ≤ B) (hBN : B ≤ N) :
    (Nat.choose (N - 2) (B - 2) : ℝ) / (Nat.choose N B : ℝ) =
      ((B : ℝ) * ((B : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have h1 := choose_pred_div_choose_real (N := N) (B := B) (by omega) hBN
  have h2 := choose_pred_div_choose_real (N := N - 1) (B := B - 1) (by omega) (by omega)
  rw [show (N - 1 - 1 : ℕ) = N - 2 by omega, show (B - 1 - 1 : ℕ) = B - 2 by omega,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at h2
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hB.trans hBN
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hC1_ne : (Nat.choose (N - 1) (B - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hC_ne : (Nat.choose N B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBN).ne'
  calc (Nat.choose (N - 2) (B - 2) : ℝ) / (Nat.choose N B : ℝ)
    _ = ((Nat.choose (N - 2) (B - 2) : ℝ) / (Nat.choose (N - 1) (B - 1) : ℝ)) *
          ((Nat.choose (N - 1) (B - 1) : ℝ) / (Nat.choose N B : ℝ)) := by field_simp [hC1_ne, hC_ne]
    _ = (((B : ℝ) - 1) / ((N : ℝ) - 1)) * ((B : ℝ) / (N : ℝ)) := by rw [h2, h1]
    _ = ((B : ℝ) * ((B : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
        field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), hN1_ne]

private lemma integral_randKMeasure_sampleAvg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {N B : ℕ} (hB : 1 ≤ B) (hBN : B ≤ Fintype.card (Fin N)) (v : Fin N → V) :
    ∫ S, (S.card : ℝ)⁻¹ • ∑ n ∈ S, v n ∂(Optimization.randKMeasure (Fin N) hBN) =
      (N : ℝ)⁻¹ • ∑ n : Fin N, v n := by
  have hBN' : B ≤ N := by simpa using hBN
  rw [Optimization.integral_randKMeasure hBN]
  have hcongr : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
      (S.card : ℝ)⁻¹ • ∑ n ∈ S, v n = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
        (B : ℝ)⁻¹ • ∑ n : Fin N, if n ∈ S then v n else 0 :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
  have hinner : (∑ n : Fin N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
      if n ∈ S then v n else 0) = (Nat.choose (N - 1) (B - 1) : ℝ) • ∑ n : Fin N, v n := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_powersetCard_fin hB n,
      ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hcongr, ← Finset.smul_sum, Finset.sum_comm, hinner, smul_smul, smul_smul, mul_assoc]
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat := choose_pred_div_choose_real hB hBN'
  rw [show (Nat.choose (Fintype.card (Fin N)) B : ℝ)⁻¹ *
      ((B : ℝ)⁻¹ * (Nat.choose (N - 1) (B - 1) : ℝ)) = (N : ℝ)⁻¹ by
    rw [Fintype.card_fin, show (Nat.choose N B : ℝ)⁻¹ * ((B : ℝ)⁻¹ *
      (Nat.choose (N - 1) (B - 1) : ℝ)) = (B : ℝ)⁻¹ * ((Nat.choose (N - 1) (B - 1) : ℝ) /
        (Nat.choose N B : ℝ)) by ring, hrat]; field_simp [hB_ne, hN_ne]]

private lemma integral_randKMeasure_sampleAvg_sub_sq_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N B : ℕ} (hB : 1 ≤ B) (hBN : B ≤ Fintype.card (Fin N)) (v : Fin N → V) :
    ∫ S, ‖(S.card : ℝ)⁻¹ • ∑ n ∈ S, v n - (N : ℝ)⁻¹ • ∑ n : Fin N, v n‖ ^ 2
        ∂(Optimization.randKMeasure (Fin N) hBN) ≤
      (B : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖v n - (N : ℝ)⁻¹ • ∑ m : Fin N, v m‖ ^ 2) := by
  have hBN' : B ≤ N := by simpa using hBN
  have hN : 1 ≤ N := hB.trans hBN'
  let μ_v : V := (N : ℝ)⁻¹ • ∑ m : Fin N, v m
  let w : Fin N → V := fun n ↦ v n - μ_v
  have hw_sum : ∑ n : Fin N, w n = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, μ_v, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul, sub_self]
  rw [Optimization.integral_randKMeasure hBN, smul_eq_mul, Fintype.card_fin]
  have hcongr : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
      ‖(S.card : ℝ)⁻¹ • ∑ n ∈ S, v n - μ_v‖ ^ 2 =
      (B : ℝ)⁻¹ ^ 2 * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, ‖∑ n ∈ S, w n‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hdiff : (S.card : ℝ)⁻¹ • ∑ n ∈ S, v n - μ_v = (B : ℝ)⁻¹ • ∑ n ∈ S, w n := by
      simp only [w, (Finset.mem_powersetCard.mp hS).2, Finset.sum_sub_distrib, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  rw [hcongr]
  by_cases hB1 : B = 1
  · subst hB1
    rw [show (Finset.univ : Finset (Fin N)).powersetCard 1 =
        Finset.univ.image (fun n : Fin N ↦ ({n} : Finset (Fin N))) from by
        ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
          Finset.mem_univ, Finset.card_eq_one]; tauto,
      Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
    simp only [Nat.choose_one_right, Nat.cast_one, inv_one, one_pow, one_mul, Finset.sum_singleton]
    exact le_rfl
  · have hB2 : 2 ≤ B := by omega
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hB2.trans hBN'
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hdouble : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, ‖∑ n ∈ S, w n‖ ^ 2 =
        ((Nat.choose (N - 1) (B - 1) : ℝ) - (Nat.choose (N - 2) (B - 2) : ℝ)) *
          ∑ n : Fin N, ‖w n‖ ^ 2 := by
      have hS1 (S : Finset (Fin N)) (g : Fin N → ℝ) :
          (∑ x ∈ S, g x) = ∑ x : Fin N, if x ∈ S then g x else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hexp : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, ‖∑ n ∈ S, w n‖ ^ 2 =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
            ∑ n : Fin N, ∑ m : Fin N, if n ∈ S ∧ m ∈ S then ⟪w n, w m⟫ else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]; rw [hS1 S]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n ∈ S
        · simp only [hn, ↓reduceIte, true_and]; exact hS1 S _
        · simp [hn]
      rw [hexp, Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)).powersetCard B)]
      let c1 : ℝ := Nat.choose (N - 1) (B - 1)
      let c2 : ℝ := Nat.choose (N - 2) (B - 2)
      have hterm : ∀ n m : Fin N,
          (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B,
            if n ∈ S ∧ m ∈ S then ⟪w n, w m⟫ else 0) =
            c2 * ⟪w n, w m⟫ + (if n = m then (c1 - c2) * ‖w n‖ ^ 2 else 0) := by
        intro n m; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hnm : n = m
        · subst hnm
          rw [show (Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S ∧ n ∈ S) =
              (Finset.univ.powersetCard B).filter (fun S : Finset (Fin N) ↦ n ∈ S) from by
              ext S; simp,
            card_filter_mem_powersetCard_fin hB n, real_inner_self_eq_norm_sq]
          simp only [↓reduceIte, c1]; ring
        · rw [card_filter_pair_mem_powersetCard_fin hB2 hnm]; simp [c2, hnm]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [show (∑ n : Fin N, ∑ m : Fin N, c2 * ⟪w n, w m⟫) = 0 by
          simp [← Finset.mul_sum, ← inner_sum, hw_sum],
        zero_add, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; rfl
    have hcoeff_eq : (Nat.choose N B : ℝ)⁻¹ * ((B : ℝ)⁻¹ ^ 2 *
        ((Nat.choose (N - 1) (B - 1) : ℝ) - (Nat.choose (N - 2) (B - 2) : ℝ))) =
        (B : ℝ)⁻¹ * (((N : ℝ) - (B : ℝ)) / ((N : ℝ) - 1)) * (N : ℝ)⁻¹ := by
      rw [show (Nat.choose N B : ℝ)⁻¹ * ((B : ℝ)⁻¹ ^ 2 *
            ((Nat.choose (N - 1) (B - 1) : ℝ) - (Nat.choose (N - 2) (B - 2) : ℝ))) =
          (B : ℝ)⁻¹ ^ 2 * ((Nat.choose (N - 1) (B - 1) : ℝ) / (Nat.choose N B : ℝ) -
            (Nat.choose (N - 2) (B - 2) : ℝ) / (Nat.choose N B : ℝ)) by ring,
        choose_pred_div_choose_real hB hBN', choose_pred_two_div_choose_real hB2 hBN']
      field_simp [hB_pos.ne', hN_pos.ne', hN1_pos.ne']; ring
    have hB_cast : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hfrac : ((N : ℝ) - (B : ℝ)) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
    have hcoeff_le : (B : ℝ)⁻¹ * (((N : ℝ) - (B : ℝ)) / ((N : ℝ) - 1)) * (N : ℝ)⁻¹ ≤
        (B : ℝ)⁻¹ * (N : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by positivity))
        (by positivity)).trans_eq (by ring)
    calc (Nat.choose N B : ℝ)⁻¹ * ((B : ℝ)⁻¹ ^ 2 *
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard B, ‖∑ n ∈ S, w n‖ ^ 2)
      _ = ((Nat.choose N B : ℝ)⁻¹ * ((B : ℝ)⁻¹ ^ 2 *
            ((Nat.choose (N - 1) (B - 1) : ℝ) - (Nat.choose (N - 2) (B - 2) : ℝ)))) *
            ∑ n : Fin N, ‖w n‖ ^ 2 := by rw [hdouble]; ring
      _ ≤ ((B : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ n : Fin N, ‖w n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hcoeff_eq ▸ hcoeff_le)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = (B : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ n : Fin N, ‖v n - μ_v‖ ^ 2) := by ring

private lemma miniBatchSum_eq {K N : ℕ} {d : Fin (K + 1) → ℕ}
    (f : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k)) (S : Finset (Fin N)) :
    (WithLp.toLp 2 fun k ↦ (S.card : ℝ)⁻¹ • ∑ n ∈ S, f k n : ParamSpace K d) =
      (S.card : ℝ)⁻¹ • ∑ n ∈ S, (WithLp.toLp 2 fun k ↦ f k n : ParamSpace K d) :=
  PiLp.ext fun k ↦ by
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- Express `miniBatchSurrogateGrad` as the mini-batch sample average of per-sample adjoint
surrogate gradients in `ParamSpace K d`. -/
theorem miniBatchSurrogateGrad_eq_sampleAvg {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (S : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchSurrogateGrad dh h grad_φ S x G =
      (S.card : ℝ)⁻¹ • ∑ n ∈ S, (WithLp.toLp 2 fun k : Fin (K + 1) ↦
        (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k) : ParamSpace K d) := by
  rw [miniBatchSurrogateGrad_def]; exact miniBatchSum_eq _ S

/-- Express `miniBatchPrivateSurrogateGrad` as the mini-batch sample average of per-sample adjoint
private surrogate gradients in `ParamSpace K d`. -/
theorem miniBatchPrivateSurrogateGrad_eq_sampleAvg {K N : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (S : Finset (Fin N)) (x : ParamSpace K d) (G : JointEmbed K N E) :
    miniBatchPrivateSurrogateGrad dh h grad_φ S x G =
      (S.card : ℝ)⁻¹ • ∑ n ∈ S, (WithLp.toLp 2 fun k : Fin (K + 1) ↦
        (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k) :
        ParamSpace K d) := by
  rw [miniBatchPrivateSurrogateGrad_def]; exact miniBatchSum_eq _ S

/-- Unbiasedness of uniform without-replacement mini-batch sampling for `miniBatchSurrogateGrad`:
for `1 ≤ B ≤ N`, the expectation over `Optimization.randKMeasure` equals the full-batch
`surrogateGrad`. -/
theorem integral_miniBatchSurrogateGrad_randKMeasure
    {K N B : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (hB : 1 ≤ B) (hBN : B ≤ N) (x : ParamSpace K d) (G : JointEmbed K N E) :
    ∫ S, miniBatchSurrogateGrad dh h grad_φ S x G
        ∂(Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) =
      surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G := by
  rw [show (fun S ↦ miniBatchSurrogateGrad dh h grad_φ S x G) = _ from
      funext fun S ↦ miniBatchSurrogateGrad_eq_sampleAvg dh h grad_φ S x G,
    integral_randKMeasure_sampleAvg hB (hBN.trans_eq (Fintype.card_fin N).symm),
    ← miniBatchSurrogateGrad_univ dh h grad_φ x G, miniBatchSurrogateGrad_eq_sampleAvg,
    Finset.card_univ, Fintype.card_fin]

/-- Unbiasedness of uniform without-replacement mini-batch sampling for
`miniBatchPrivateSurrogateGrad`: for `1 ≤ B ≤ N`, the expectation over
`Optimization.randKMeasure` equals the full-batch `privateSurrogateGrad`. -/
theorem integral_miniBatchPrivateSurrogateGrad_randKMeasure
    {K N B : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (hB : 1 ≤ B) (hBN : B ≤ N) (x : ParamSpace K d) (G : JointEmbed K N E) :
    ∫ S, miniBatchPrivateSurrogateGrad dh h grad_φ S x G
        ∂(Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) =
      privateSurrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G := by
  rw [show (fun S ↦ miniBatchPrivateSurrogateGrad dh h grad_φ S x G) = _ from
      funext fun S ↦ miniBatchPrivateSurrogateGrad_eq_sampleAvg dh h grad_φ S x G,
    integral_randKMeasure_sampleAvg hB (hBN.trans_eq (Fintype.card_fin N).symm),
    ← miniBatchPrivateSurrogateGrad_univ dh h grad_φ x G,
    miniBatchPrivateSurrogateGrad_eq_sampleAvg, Finset.card_univ, Fintype.card_fin]

private lemma integral_randKMeasure_sampleAvg_sub_sq_le_of_pointwise {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N B : ℕ} (hB : 1 ≤ B) (hBN : B ≤ N) (v : Fin N → V) {g : V}
    (hg : g = (N : ℝ)⁻¹ • ∑ n : Fin N, v n) {σ : ℝ} (hvar : ∀ n : Fin N, ‖v n - g‖ ≤ σ) :
    ∫ S, ‖(S.card : ℝ)⁻¹ • ∑ n ∈ S, v n - g‖ ^ 2
        ∂(Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) ≤
      σ ^ 2 / (B : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : ∑ n : Fin N, ‖v n - (N : ℝ)⁻¹ • ∑ m : Fin N, v m‖ ^ 2 ≤ (N : ℝ) * σ ^ 2 := by
    rw [← hg]
    exact (Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hvar n) 2).trans_eq
      (by simp)
  have hsum : (N : ℝ)⁻¹ * ∑ n : Fin N, ‖v n - (N : ℝ)⁻¹ • ∑ m : Fin N, v m‖ ^ 2 ≤ σ ^ 2 :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hN_ne])
  simpa only [← hg] using
    (integral_randKMeasure_sampleAvg_sub_sq_le hB (hBN.trans_eq (Fintype.card_fin N).symm) v).trans
      ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

/-- Bounded variance of uniform without-replacement mini-batch sampling for
`miniBatchSurrogateGrad`: if every centered per-sample surrogate gradient has norm at most `σ`,
then the expected squared deviation over `Optimization.randKMeasure` is at most `σ ^ 2 / B`. -/
theorem integral_norm_miniBatchSurrogateGrad_sub_sq_le
    {K N B : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (hB : 1 ≤ B) (hBN : B ≤ N) (x : ParamSpace K d) (G : JointEmbed K N E) {σ : ℝ}
    (hvar : ∀ n : Fin N,
      ‖(WithLp.toLp 2 fun k : Fin (K + 1) ↦ (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (surrogateInput (blockMap h) G x k) n) k) : ParamSpace K d) -
        surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G‖ ≤ σ) :
    ∫ S, ‖miniBatchSurrogateGrad dh h grad_φ S x G -
        surrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G‖ ^ 2
        ∂(Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) ≤
      σ ^ 2 / (B : ℝ) := by
  simpa only [miniBatchSurrogateGrad_eq_sampleAvg] using
    integral_randKMeasure_sampleAvg_sub_sq_le_of_pointwise hB hBN _ (by
      rw [← miniBatchSurrogateGrad_univ dh h grad_φ x G, miniBatchSurrogateGrad_eq_sampleAvg,
        Finset.card_univ, Fintype.card_fin]) hvar

/-- Bounded variance of uniform without-replacement mini-batch sampling for
`miniBatchPrivateSurrogateGrad`: if every centered per-sample private surrogate gradient has norm
at most `σ`, then the expected squared deviation over `Optimization.randKMeasure` is at most
`σ ^ 2 / B`. -/
theorem integral_norm_miniBatchPrivateSurrogateGrad_sub_sq_le
    {K N B : ℕ} {d E : Fin (K + 1) → ℕ}
    (dh : ∀ k : Fin (K + 1),
      Fin N → ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] EuclideanSpace ℝ (Fin (E k))))
    (h : ∀ k : Fin (K + 1), Fin N → ParamBlock (d k) → EuclideanSpace ℝ (Fin (E k)))
    (grad_φ : Fin N → SampleEmbed K E → SampleEmbed K E)
    (hB : 1 ≤ B) (hBN : B ≤ N) (x : ParamSpace K d) (G : JointEmbed K N E) {σ : ℝ}
    (hvar : ∀ n : Fin N,
      ‖(WithLp.toLp 2 fun k : Fin (K + 1) ↦ (dh k n (x k)).adjoint
          (grad_φ n (sampleRow (privateSurrogateInput (blockMap h) G x) n) k) :
          ParamSpace K d) -
        privateSurrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G‖ ≤ σ) :
    ∫ S, ‖miniBatchPrivateSurrogateGrad dh h grad_φ S x G -
        privateSurrogateGrad (blockMap h) (blockDeriv dh) (fusionGrad grad_φ) x G‖ ^ 2
        ∂(Optimization.randKMeasure (Fin N) (hBN.trans_eq (Fintype.card_fin N).symm)) ≤
      σ ^ 2 / (B : ℝ) := by
  simpa only [miniBatchPrivateSurrogateGrad_eq_sampleAvg] using
    integral_randKMeasure_sampleAvg_sub_sq_le_of_pointwise hB hBN _ (by
      rw [← miniBatchPrivateSurrogateGrad_univ dh h grad_φ x G,
        miniBatchPrivateSurrogateGrad_eq_sampleAvg, Finset.card_univ, Fintype.card_fin]) hvar

end MiniBatchBridges

/-! ### Top-k and QSGD compressor bridges on BlockEmbed -/

section CompressorBridges

/-- Top-$k$ sparsification on `BlockEmbed N E_k` is deterministically
`(k_keep / (N * E_k))`-contractive and Borel measurable whenever `1 ≤ k_keep ≤ N * E_k`. -/
theorem isDetContractiveCompressor_topK_blockEmbed
    {N E_k k_keep : ℕ} (hk_pos : 1 ≤ k_keep) (hk : k_keep ≤ N * E_k) :
    Optimization.IsDetContractiveCompressor (H := BlockEmbed N E_k)
        (Optimization.topKApply (Fin N × Fin E_k) k_keep)
        ((k_keep : ℝ) / ((N : ℝ) * (E_k : ℝ))) ∧
      Measurable (Optimization.topKApply (Fin N × Fin E_k) k_keep) := by
  have hcard : Fintype.card (Fin N × Fin E_k) = N * E_k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hd : 1 ≤ Fintype.card (Fin N × Fin E_k) := by rw [hcard]; exact hk_pos.trans hk
  have hk' : k_keep ≤ Fintype.card (Fin N × Fin E_k) := by rw [hcard]; exact hk
  refine ⟨?_, Optimization.measurable_topKApply (Fin N × Fin E_k) k_keep⟩
  rw [Optimization.isDetContractiveCompressor_iff]; intro u
  have hbound := Optimization.norm_topKApply_sub_sq_le_div hd hk' u
  rwa [hcard, Nat.cast_mul] at hbound

/-- Stochastic quantization (`Optimization.qsgdApply s`) on `BlockEmbed N E_k` is a stochastic
`(qsgdScale (N * E_k) s)⁻¹`-contractive compressor under `unitCubeMeasure (Fin N × Fin E_k)` and
is jointly strongly measurable for every `0 < s`. -/
theorem isContractiveCompressor_qsgd_blockEmbed
    {N E_k : ℕ} {s : ℝ} (hs : 0 < s) :
    Optimization.IsContractiveCompressor (H := BlockEmbed N E_k)
        (Optimization.qsgdApply (ι := Fin N × Fin E_k) s)
        (Optimization.unitCubeMeasure (Fin N × Fin E_k))
        (Optimization.qsgdScale (N * E_k) s)⁻¹ ∧
      StronglyMeasurable
        (Function.uncurry (Optimization.qsgdApply (ι := Fin N × Fin E_k) s)) := by
  have hcard : Fintype.card (Fin N × Fin E_k) = N * E_k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcomp := Optimization.isContractiveCompressor_qsgd (ι := Fin N × Fin E_k) hs
  rw [hcard] at hcomp
  exact ⟨hcomp, Optimization.stronglyMeasurable_uncurry_qsgdApply (ι := Fin N × Fin E_k) s⟩

end CompressorBridges

end Papers.arxiv_2406_14420
