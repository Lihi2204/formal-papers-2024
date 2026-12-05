module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.RegularPhi
public import Papers.arxiv_2404_09073.Uniqueness

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Regular-Domain Commutant Lifting Theorem

Self-contained proof of the commutant lifting theorem on regular noncommutative domains
(cited in Section 5 of Gelu Popescu, *Noncommutative domains, universal operator models, and
operator algebras, II*, `arXiv:2404.09073v1`), verified under standard Lean axioms via the
lurking-isometry and Redheffer transfer-function construction.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology ContinuousLinearMap HilbertTensor
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal

universe u

private abbrev FM (n : ℕ) := FreeMonoid (Fin n)
private abbrev NonTrivWord (n : ℕ) := {w : FM n // w ≠ 1}
private abbrev HT (n : ℕ) (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  HilbertTensor ℂ (FullFockSpace n) K
private abbrev L2W (n : ℕ) (K : Type u) [NormedAddCommGroup K] := lp (fun _ : NonTrivWord n ↦ K) 2

/-! ### Section 1: Fourier-Coordinate Parseval, $\ell^2$-Column Lifting, and Abel Limit -/

section Helpers

variable {n : ℕ} {E F K H H₁ H₂ : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace K] in
private theorem tensorModel_eq {b : FM n → ℝ} (hb : HasPositiveBoundedWeights b) (i : Fin n) :
    tensorModel b hb K i = mapL (weightedLeftCreation b hb i) (.id ℂ K) := rfl
private theorem re_inner_self_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (x : X) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast
private theorem le_of_sq_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith
private theorem hasSum_inner_fockCoord (u v : HT n K) :
    HasSum (fun α ↦ ⟪fockCoord n K α u, fockCoord n K α v⟫_ℂ) ⟪u, v⟫_ℂ := by
  have hs := Complex.conjCLE.toContinuousLinearMap.hasSum
    ((innerSL ℂ v).hasSum (hasSum_tmul_fockCoord n K u))
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, innerSL_apply_apply,
    inner_conj_symm] at hs
  exact hs.congr_fun fun α ↦ by rw [← tmulRight_apply, ← fockCoord_adjoint, adjoint_inner_left]
private theorem hasSum_norm_sq_fockCoord (u : HT n K) :
    HasSum (fun α ↦ ‖fockCoord n K α u‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [Complex.reCLM_apply, re_inner_self_sq] using
    Complex.reCLM.hasSum (hasSum_inner_fockCoord u u)
private theorem fockCoord_mapL_id_left (T : E →L[ℂ] F) (α : FM n) (z : HT n E) :
    fockCoord n F α (mapL (.id ℂ (FullFockSpace n)) T z) = T (fockCoord n E α z) :=
  DFunLike.congr_fun (fockCoord_comp_mapL_id n E α T) z
private theorem vacSlice_norm_le (z : HT n K) : ‖vacSlice n K z‖ ≤ ‖z‖ := by
  rw [← norm_mapL_vacProj_id_apply]
  have hp : IsStarProjection (mapL (vacProj n) (.id ℂ K)) := by
    rw [← includeLeftStarAlgHom_apply]
    exact (vacProj_isStarProjection n).map (includeLeftStarAlgHom ℂ (FullFockSpace n) K)
  exact ((mapL (vacProj n) (.id ℂ K)).le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg z) hp.norm_le)
private theorem cauchy_schwarz_tsum {ι : Type*} {f g : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : Summable fun i ↦ f i ^ 2) (hg : Summable fun i ↦ g i ^ 2) :
    Summable (fun i ↦ f i * g i) ∧ (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := by
  have hsum : Summable (fun i ↦ f i * g i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hf0 i) (hg0 i))
      (fun i ↦ by nlinarith [sq_nonneg (f i - g i)]) ((hf.add hg).div_const 2)
  refine ⟨hsum, le_of_tendsto ((continuous_pow 2).continuousAt.tendsto.comp hsum.hasSum)
    (Eventually.of_forall fun s ↦ (Finset.sum_mul_sq_le_sq_mul_sq s f g).trans <|
      mul_le_mul (hf.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hg.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))⟩
private noncomputable def lpEvalCLM {ι : Type*} (i : ι) : lp (fun _ : ι ↦ K) 2 →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i)
private theorem lp_norm_sq_eq_tsum {ι : Type*} {X : Type u} [NormedAddCommGroup X]
    (x : lp (fun _ : ι ↦ X) 2) : ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
private theorem lp_hasSum_norm_sq {ι : Type*} {X : Type u} [NormedAddCommGroup X]
    (x : lp (fun _ : ι ↦ X) 2) :
    HasSum (fun i : ι ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
private theorem ofReal_hasSum_eq {ι : Type*} {f : ι → ℝ} {a : ℝ} (h0 : ∀ i, 0 ≤ f i)
    (hs : HasSum f a) : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal a := by
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h0 hs.summable]
private noncomputable def liftCol {ι : Type*} (L : E →L[ℂ] lp (fun _ : ι ↦ K) 2) :
    HT n E →L[ℂ] lp (fun _ : ι ↦ HT n K) 2 := by
  have hmem : ∀ z : HT n E,
      Memℓp (fun i : ι ↦ mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z) 2 ∧
        ∑' i : ι, ‖mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z‖ ^ 2 ≤
          ‖L‖ ^ 2 * ‖z‖ ^ 2 := fun z ↦ by
    have h1 : ∀ i, ENNReal.ofReal (‖mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z‖ ^ 2) =
        ∑' γ : FM n, ENNReal.ofReal (‖L (fockCoord n E γ z) i‖ ^ 2) := fun i ↦ by
      rw [← ofReal_hasSum_eq (fun _ ↦ sq_nonneg _) (hasSum_norm_sq_fockCoord _)]
      exact tsum_congr fun γ ↦ by rw [fockCoord_mapL_id_left, comp_apply]; rfl
    have hle : ∑' i : ι, ENNReal.ofReal
          (‖mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z‖ ^ 2) ≤
        ENNReal.ofReal (‖L‖ ^ 2 * ‖z‖ ^ 2) := by
      simp_rw [h1]; rw [tsum_comm, ← ofReal_hasSum_eq (fun _ ↦ by positivity)
        ((hasSum_norm_sq_fockCoord z).mul_left (‖L‖ ^ 2))]
      refine tsum_le_tsum fun γ ↦ ?_
      rw [ofReal_hasSum_eq (fun _ ↦ sq_nonneg _) (lp_hasSum_norm_sq _)]
      exact ENNReal.ofReal_le_ofReal <| by
        rw [← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (L.le_opNorm _)
    obtain ⟨hsumm, htsum⟩ := summable_of_tsum_ofReal_le (fun _ ↦ sq_nonneg _) (by positivity) hle
    exact ⟨(memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsumm), htsum⟩
  let toFun : HT n E → lp (fun _ : ι ↦ HT n K) 2 :=
    fun z ↦ ⟨fun i ↦ mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z, (hmem z).1⟩
  exact LinearMap.mkContinuous
    { toFun, map_add' := fun x y ↦ by ext i; exact map_add _ x y,
      map_smul' := fun c x ↦ by ext i; exact map_smul _ c x }
    ‖L‖ fun z ↦ le_of_sq_le (norm_nonneg _) (by positivity) <| by
      change ‖toFun z‖ ^ 2 ≤ _; rw [lp_norm_sq_eq_tsum, mul_pow]; exact (hmem z).2
private theorem liftCol_apply {ι : Type*} (L : E →L[ℂ] lp (fun _ : ι ↦ K) 2) (z : HT n E) (i : ι) :
    liftCol L z i = mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L) z := rfl
private theorem norm_liftCol_le {ι : Type*} (L : E →L[ℂ] lp (fun _ : ι ↦ K) 2) :
    ‖liftCol (n := n) L‖ ≤ ‖L‖ := by
  unfold liftCol; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

private theorem hasSum_norm_sq_liftCol_add {ι : Type*}
    (L₁ : E →L[ℂ] lp (fun _ : ι ↦ K) 2) (L₂ : F →L[ℂ] lp (fun _ : ι ↦ K) 2)
    (u : HT n E) (z : HT n F) :
    HasSum (fun γ : FM n ↦ ‖L₁ (fockCoord n E γ u) + L₂ (fockCoord n F γ z)‖ ^ 2)
      (‖liftCol L₁ u + liftCol L₂ z‖ ^ 2) := by
  have henn : ∑' γ : FM n, ENNReal.ofReal (‖L₁ (fockCoord n E γ u) + L₂ (fockCoord n F γ z)‖ ^ 2) =
      ENNReal.ofReal (‖liftCol L₁ u + liftCol L₂ z‖ ^ 2) := by
    have h1 : ∀ γ, ENNReal.ofReal (‖L₁ (fockCoord n E γ u) + L₂ (fockCoord n F γ z)‖ ^ 2) =
        ∑' i : ι, ENNReal.ofReal (‖L₁ (fockCoord n E γ u) i + L₂ (fockCoord n F γ z) i‖ ^ 2) :=
      fun γ ↦ (ofReal_hasSum_eq (fun _ ↦ sq_nonneg _)
        (lp_hasSum_norm_sq (L₁ (fockCoord n E γ u) + L₂ (fockCoord n F γ z)))).symm
    simp_rw [h1]; rw [tsum_comm, ← ofReal_hasSum_eq (fun _ ↦ sq_nonneg _)
      (lp_hasSum_norm_sq (liftCol L₁ u + liftCol L₂ z))]
    refine tsum_congr fun i ↦ ((ofReal_hasSum_eq (fun _ ↦ sq_nonneg _)
      (hasSum_norm_sq_fockCoord ((liftCol L₁ u + liftCol L₂ z) i))).symm.trans <|
        tsum_congr fun γ ↦ by
          change ENNReal.ofReal (‖fockCoord n K γ
            (mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L₁) u +
              mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM i ∘L L₂) z)‖ ^ 2) = _
          rw [map_add, fockCoord_mapL_id_left, fockCoord_mapL_id_left, comp_apply, comp_apply]; rfl
      ).symm
  obtain ⟨hsumm, htsum⟩ := summable_of_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) (sq_nonneg _) henn
  exact htsum ▸ hsumm.hasSum

private theorem abel_telescoping_tendsto {s w : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 0))
    (hw : ∀ m, w m = s m - s (m + 1)) :
    Tendsto (fun k : ℕ ↦ ∑' m : ℕ, ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) ^ m * w m)
      atTop (𝓝 (s 0)) := by
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr : ∀ k, 0 < rk k ∧ rk k < 1 := fun k ↦ by
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨?_, ?_⟩
    · dsimp [rk]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]
    · dsimp [rk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto s hs).subset_closedBall 0
  let C : ℝ := max M 1
  have hC : ∀ m, ‖s m‖ ≤ C := fun m ↦
    (mem_closedBall_zero_iff.mp (hM ⟨m, rfl⟩)).trans (le_max_left _ _)
  have hsum_s : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ t : ℕ → ℂ, (∀ m, ‖t m‖ ≤ C) →
      Summable fun m : ℕ ↦ (r : ℂ) ^ m * t m := fun {r} hr0 hr1 t ht ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_right C) fun m ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_left (ht m) (pow_nonneg hr0 m)
  have heq : ∀ k, (∑' m : ℕ, (rk k : ℂ) ^ m * w m) =
      s 0 - ((1 - rk k : ℝ) : ℂ) * ∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1) := fun k ↦ by
    have hs0 := hsum_s (hr k).1.le (hr k).2 s hC
    have hs1 := hsum_s (hr k).1.le (hr k).2 (fun m ↦ s (m + 1)) (fun m ↦ hC (m + 1))
    rw [show (∑' m : ℕ, (rk k : ℂ) ^ m * w m) =
        (∑' m : ℕ, (rk k : ℂ) ^ m * s m) - ∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1) by
      rw [← hs0.tsum_sub hs1]; exact tsum_congr fun m ↦ by rw [hw m, mul_sub],
      hs0.tsum_eq_zero_add, pow_zero, one_mul,
      show (∑' m : ℕ, (rk k : ℂ) ^ (m + 1) * s (m + 1)) =
        (rk k : ℂ) * ∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1) by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_succ', mul_assoc]]
    push_cast; ring
  change Tendsto (fun k ↦ ∑' m : ℕ, (rk k : ℂ) ^ m * w m) _ _; simp_rw [heq]
  suffices htail : Tendsto (fun k ↦ ((1 - rk k : ℝ) : ℂ) *
      ∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1)) atTop (𝓝 0) by
    simpa only [sub_zero] using (tendsto_const_nhds (x := s 0)).sub htail
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hs (ε / 2) (by positivity))
  let S₀ : ℝ := ∑ m ∈ Finset.range N, ‖s (m + 1)‖
  have htend0 : Tendsto (fun k : ℕ ↦ (1 - rk k) * S₀) atTop (𝓝 0) := by
    simp_rw [show ∀ k : ℕ, 1 - rk k = 1 / ((k : ℝ) + 2) from fun k ↦ by simp [rk]]
    simpa only [zero_mul] using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).mul_const S₀
  filter_upwards [Metric.tendsto_nhds.mp htend0 (ε / 2) (by positivity)] with k hk
  rw [dist_zero_right] at hk ⊢
  have hr0 := (hr k).1.le; have hr1 := (hr k).2; have h1r : 0 < 1 - rk k := sub_pos.mpr hr1
  have hs1 := hsum_s hr0 hr1 (fun m ↦ s (m + 1)) (fun m ↦ hC (m + 1))
  have hns : Summable (fun m : ℕ ↦ rk k ^ m * ‖s (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ mul_le_mul_of_nonneg_left (hC (m + 1)) (pow_nonneg hr0 m))
      ((summable_geometric_of_lt_one hr0 hr1).mul_right C)
  have hbound : ‖∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1)‖ ≤ S₀ + (1 - rk k)⁻¹ * (ε / 2) := by
    have h1 : ‖∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1)‖ ≤
        (∑ m ∈ Finset.range N, rk k ^ m * ‖s (m + 1)‖) +
          ∑' m : ℕ, rk k ^ (m + N) * ‖s (m + N + 1)‖ := by
      rw [hns.sum_add_tsum_nat_add N]
      exact (norm_tsum_le_tsum_norm hs1.norm).trans_eq (tsum_congr fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0])
    have h2 : ∑ m ∈ Finset.range N, rk k ^ m * ‖s (m + 1)‖ ≤ S₀ :=
      Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0 hr1.le)
    have h3 : (∑' m : ℕ, rk k ^ (m + N) * ‖s (m + N + 1)‖) ≤ (1 - rk k)⁻¹ * (ε / 2) := by
      refine ((hns.comp_injective (add_left_injective N)).tsum_le_tsum (fun m ↦ ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_right (ε / 2))).trans_eq
        (by rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1])
      have hm := hN (m + N + 1) (by omega); rw [dist_zero_right] at hm
      have hpow : rk k ^ (m + N) ≤ rk k ^ m := by
        rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg hr0 m) (pow_le_one₀ hr0 hr1.le)
      exact mul_le_mul hpow hm.le (norm_nonneg _) (pow_nonneg hr0 m)
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r.le]
  have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hk' : (1 - rk k) * S₀ < ε / 2 := by rwa [Real.norm_of_nonneg (mul_nonneg h1r.le hS0)] at hk
  calc (1 - rk k) * ‖∑' m : ℕ, (rk k : ℂ) ^ m * s (m + 1)‖
      ≤ (1 - rk k) * (S₀ + (1 - rk k)⁻¹ * (ε / 2)) := mul_le_mul_of_nonneg_left hbound h1r.le
    _ = (1 - rk k) * S₀ + ε / 2 := by rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h1r.ne', one_mul]
    _ < ε := by linarith

private theorem wordOp_adjoint_intertwine {S : Fin n → (H₂ →L[ℂ] H₂)} {T : Fin n → (H₁ →L[ℂ] H₁)}
    {Y : H₂ →L[ℂ] H₁} (hY : ∀ i : Fin n, Y ∘L (S i)† = (T i)† ∘L Y) (α : FM n) :
    Y ∘L (wordOp S α)† = (wordOp T α)† ∘L Y := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [one_def, adjoint_id]
  | of_mul i α ih =>
    rw [wordOp_adjoint_mul, wordOp_adjoint_mul, wordOp_of, wordOp_of, mul_def, mul_def,
      ← comp_assoc, ih, comp_assoc, hY i, ← comp_assoc]

private theorem re_inner_regularPhi_iterate_nonneg {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H →L[ℂ] H)} (hS : InNoncommDomain bg S) (m : ℕ) (x : H) :
    0 ≤ (⟪x, (regularPhi bg S)^[m] 1 x⟫_ℂ).re := by
  rw [← norm_sqrt_apply_sq (regularPhi_iterate_one_bounds hreg
    (regular_sum_le_of_inNoncommDomain hreg hS) m).1 x]; exact sq_nonneg _

private theorem isometry_defect_re_inner {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H →L[ℂ] H)} (V : H →ₗᵢ[ℂ] HT n K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 K i)† ∘L V.toContinuousLinearMap) (h : H) :
    ‖h‖ ^ 2 - (⟪h, regularPhi bg S 1 h⟫_ℂ).re = ‖vacSlice n K (V h)‖ ^ 2 := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  have hV' : ∀ i : Fin n, V.toContinuousLinearMap ∘L (S i)† =
      mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ K) ∘L V.toContinuousLinearMap :=
    fun i ↦ by rw [← adjoint_mapL_id_right]; exact hV i
  have hSpure := isPureTuple_of_isometry_intertwine bg hbg S V hV' hreg.isAdmissible
  have heq := (defectOp_eq_of_hasDefectOp (hasDefectOp_one_sub_regularPhi hreg
    (regular_sum_le_of_inNoncommDomain hreg hSpure.inNoncommDomain)).1).symm.trans
    (defectOp_of_isometry_intertwine bg hbg S V hV' hreg.isAdmissible)
  have hre : ‖h‖ ^ 2 - (⟪h, regularPhi bg S 1 h⟫_ℂ).re =
      (⟪V h, mapL (vacProj n) (.id ℂ K) (V h)⟫_ℂ).re := by
    have h1 := congrArg (fun A : H →L[ℂ] H ↦ (⟪h, A h⟫_ℂ).re) heq
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, re_inner_self_sq,
      comp_apply, comp_apply, adjoint_inner_right] at h1; exact h1
  have hp : IsStarProjection (mapL (vacProj n) (.id ℂ K)) := by
    rw [← includeLeftStarAlgHom_apply]
    exact (vacProj_isStarProjection n).map (includeLeftStarAlgHom ℂ (FullFockSpace n) K)
  rw [hre, show ⟪V h, mapL (vacProj n) (.id ℂ K) (V h)⟫_ℂ =
      ⟪mapL (vacProj n) (.id ℂ K) (V h), mapL (vacProj n) (.id ℂ K) (V h)⟫_ℂ by
    conv_lhs => rw [← hp.isIdempotentElem.eq]
    rw [mul_apply_eq_comp, ← adjoint_inner_left, isSelfAdjoint_iff'.mp hp.isSelfAdjoint],
    re_inner_self_sq, norm_mapL_vacProj_id_apply]

private theorem vacSlice_wordOp_tensorModel_adjoint {bg : FM n → ℝ}
    (hbg : HasPositiveBoundedWeights bg) (γ : FM n) (z : HT n K) :
    vacSlice n K ((wordOp (tensorModel bg hbg K) γ).adjoint z) =
      (((Real.sqrt (bg γ))⁻¹ : ℝ) : ℂ) • fockCoord n K γ z := by
  refine DFunLike.congr_fun (hom_ext fun _ _ ↦ ?_ :
    vacSlice n K ∘L (wordOp (tensorModel bg hbg K) γ).adjoint =
      (((Real.sqrt (bg γ))⁻¹ : ℝ) : ℂ) • fockCoord n K γ) z
  simp only [comp_apply, smul_apply, wordOp_mapL_id, adjoint_mapL_id_right, mapL_tmul,
    id_apply, vacSlice_tmul, fockCoord_tmul, smul_smul]; congr 1
  rw [← inner_fockBasisVec_left, ← fockVac_def, adjoint_inner_right,
    wordOp_weightedLeftCreation_apply_vac, inner_smul_left, Complex.conj_ofReal,
    inner_fockBasisVec_left]

/-! ### Section 2: Weighted Right Step Operators and the Row Contraction $R_{\mathrm{row}}$ -/

private def regCoeff (bg : FM n → ℝ) (α : FM n) : ℝ := if α = 1 then 0 else -formalInv bg α

private theorem regCoeff_nonneg {bg : FM n → ℝ} (hreg : IsRegular bg) (α : FM n) :
    0 ≤ regCoeff bg α := by
  unfold regCoeff; split_ifs with h
  · exact le_rfl
  · exact neg_nonneg.mpr (((isRegular_iff bg).mp hreg).2.2.1 α h)
private theorem drop_ne_one {γ : FM n} {j : ℕ} (hj : j < γ.toList.length) :
    FreeMonoid.ofList (γ.toList.drop j) ≠ 1 := fun h1 ↦ by
  have := congrArg (fun w : FM n ↦ w.toList.length) h1
  simp only [List.length_drop, FreeMonoid.toList_one, List.length_nil] at this; omega
private def dropWord (γ : FM n) (j : Fin γ.toList.length) : NonTrivWord n :=
  ⟨FreeMonoid.ofList (γ.toList.drop j.1), drop_ne_one j.2⟩
private theorem dropWord_injective (γ : FM n) : Function.Injective (dropWord γ) := fun j₁ j₂ h ↦ by
  have := congrArg (fun w : NonTrivWord n ↦ w.1.toList.length) h
  simp only [dropWord, List.length_drop] at this; exact Fin.ext (by omega)

private theorem mem_image_dropWord_of_mul_eq {γ β : FM n} {α : NonTrivWord n} (h : β * α.1 = γ) :
    α ∈ Finset.univ.image (dropWord γ) := by
  have hpos : 0 < α.1.toList.length :=
    List.length_pos_iff.mpr fun hnil ↦ α.2 (FreeMonoid.ext_iff.mpr hnil)
  have hlen : β.toList.length < γ.toList.length := by
    have := congrArg (fun w : FM n ↦ w.toList.length) h
    simp only [FreeMonoid.toList_mul, List.length_append] at this; omega
  refine Finset.mem_image.mpr ⟨⟨β.toList.length, hlen⟩, Finset.mem_univ _, ?_⟩
  ext : 1; exact FreeMonoid.ext_iff.mpr (by simp [dropWord, ← h])

private theorem sum_prefix_regCoeff_eq {bg : FM n → ℝ} (hb1 : bg 1 = 1) {η : FM n} (hη : η ≠ 1) :
    ∑ j ∈ Finset.range η.toList.length,
      bg (FreeMonoid.ofList (η.toList.take j)) *
        regCoeff bg (FreeMonoid.ofList (η.toList.drop j)) = bg η := by
  have h := seriesMul_formalInv_right hb1 η
  rw [ite_eq_right hη, seriesMul_def, Finset.sum_range_succ, List.take_length, List.drop_length,
    FreeMonoid.ofList_toList, FreeMonoid.ofList_nil, formalInv_one, mul_one] at h
  have hneg : ∑ j ∈ Finset.range η.toList.length,
      bg (FreeMonoid.ofList (η.toList.take j)) *
        regCoeff bg (FreeMonoid.ofList (η.toList.drop j)) =
      -∑ j ∈ Finset.range η.toList.length,
        bg (FreeMonoid.ofList (η.toList.take j)) *
          formalInv bg (FreeMonoid.ofList (η.toList.drop j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [regCoeff, drop_ne_one (Finset.mem_range.mp hj)]
  linarith

private theorem regCoeff_mul_le {bg : FM n → ℝ} (hreg : IsRegular bg) (γ : FM n) {α : FM n}
    (hα : α ≠ 1) : regCoeff bg α * bg γ ≤ bg (γ * α) := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  have hαlen : 0 < α.toList.length := List.length_pos_iff.mpr fun h ↦ hα (FreeMonoid.ext_iff.mpr h)
  have hne : γ * α ≠ 1 := fun h ↦ by
    have := congrArg (fun w : FM n ↦ w.toList.length) h
    simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
      List.length_nil] at this; omega
  have hmem : γ.toList.length ∈ Finset.range (γ * α).toList.length := by
    rw [Finset.mem_range, FreeMonoid.toList_mul, List.length_append]; omega
  have hsingle := Finset.single_le_sum
    (f := fun j ↦ bg (FreeMonoid.ofList ((γ * α).toList.take j)) *
      regCoeff bg (FreeMonoid.ofList ((γ * α).toList.drop j)))
    (fun j _ ↦ mul_nonneg (hbg.nonneg _) (regCoeff_nonneg hreg _)) hmem
  rw [show FreeMonoid.ofList ((γ * α).toList.take γ.toList.length) = γ from
      FreeMonoid.ext_iff.mpr (by simp),
    show FreeMonoid.ofList ((γ * α).toList.drop γ.toList.length) = α from
      FreeMonoid.ext_iff.mpr (by simp), mul_comm] at hsingle
  linarith [sum_prefix_regCoeff_eq hbg.one hne]

private noncomputable def rightStepDiag (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) : FullFockSpace n →L[ℂ] FullFockSpace n := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  let d : FM n → ℂ := fun γ ↦ (Real.sqrt (regCoeff bg α.1 * bg γ / bg (γ * α.1)) : ℂ)
  have hd : ∀ γ, ‖d γ‖ ≤ 1 := fun γ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact (div_le_one (hbg.pos (γ * α.1))).mpr (regCoeff_mul_le hreg γ α.2)
  let toFun : FullFockSpace n → FullFockSpace n := fun x ↦
    ⟨fun γ ↦ d γ * x γ, (lp.memℓp x).mono' fun γ ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hd γ)⟩
  exact LinearMap.mkContinuous
    { toFun, map_add' := fun x y ↦ by ext γ; change d γ * (x γ + y γ) = d γ * x γ + d γ * y γ; ring,
      map_smul' := fun c x ↦ by ext γ; change d γ * (c * x γ) = c * (d γ * x γ); ring }
    1 fun x ↦ by
      rw [one_mul]; refine le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
      change ‖toFun x‖ ^ 2 ≤ ‖x‖ ^ 2; rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun γ ↦ ?_) (lp_hasSum_norm_sq (toFun x)).summable
        (lp_hasSum_norm_sq x).summable
      change ‖d γ * x γ‖ ^ 2 ≤ ‖x γ‖ ^ 2; rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hd γ) |>.trans_eq (one_pow 2))

private noncomputable def weightedRightStep (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  let ho : Orthonormal ℂ (fun γ : FM n ↦ fockBasisVec n (γ * α.1)) :=
    orthonormal_iff_ite.mpr fun _ _ ↦ by simp
  ho.orthogonalFamily.linearIsometry.toContinuousLinearMap ∘L rightStepDiag bg hreg α

private theorem weightedRightStep_apply_basis (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) (γ : FM n) :
    weightedRightStep bg hreg α (fockBasisVec n γ) =
      (Real.sqrt (regCoeff bg α.1 * bg γ / bg (γ * α.1)) : ℂ) • fockBasisVec n (γ * α.1) := by
  have hdiag : rightStepDiag bg hreg α (fockBasisVec n γ) =
      (Real.sqrt (regCoeff bg α.1 * bg γ / bg (γ * α.1)) : ℂ) • fockBasisVec n γ := by
    ext β
    change (Real.sqrt (regCoeff bg α.1 * bg β / bg (β * α.1)) : ℂ) * fockBasisVec n γ β = _
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasisVec_apply]
    split_ifs with h <;> [subst h; skip] <;> simp
  rw [weightedRightStep, comp_apply, hdiag, map_smul, LinearIsometry.coe_toContinuousLinearMap,
    fockBasisVec_def, OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]

private theorem weightedRightStep_comm_weightedLeftCreation (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) (i : Fin n) :
    weightedRightStep bg hreg α ∘L weightedLeftCreation bg ((isRegular_iff bg).mp hreg).1 i =
      weightedLeftCreation bg ((isRegular_iff bg).mp hreg).1 i ∘L weightedRightStep bg hreg α := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  refine HilbertBasis.ext_inner_apply (fockHilbertBasis n) (fockHilbertBasis n) fun β γ ↦ ?_
  simp only [fockHilbertBasis_apply, comp_apply, weightedLeftCreation_apply_basis, map_smul,
    weightedRightStep_apply_basis, smul_smul, mul_assoc]; congr 2
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (div_nonneg (mul_nonneg (regCoeff_nonneg hreg α.1) (hbg.nonneg _))
      (hbg.nonneg _)), ← Real.sqrt_mul (div_nonneg (hbg.nonneg _) (hbg.nonneg _))]
  congr 2
  have h1 := (hbg.pos (FreeMonoid.of i * γ)).ne'; have h2 := (hbg.pos (γ * α.1)).ne'
  have h3 := (hbg.pos (FreeMonoid.of i * (γ * α.1))).ne'; field_simp

private theorem weightedRightStep_adjoint_apply_basis (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) (γ : FM n) :
    (weightedRightStep bg hreg α).adjoint (fockBasisVec n (γ * α.1)) =
      (Real.sqrt (regCoeff bg α.1 * bg γ / bg (γ * α.1)) : ℂ) • fockBasisVec n γ := by
  ext β; rw [← inner_fockBasisVec_left, adjoint_inner_right, weightedRightStep_apply_basis,
    inner_smul_left, Complex.conj_ofReal, inner_fockBasisVec, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fockBasisVec_apply]; by_cases h : β = γ <;> simp [h]

private theorem weightedRightStep_adjoint_apply_of_not_suffix (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) {η : FM n} (h : ∀ γ, η ≠ γ * α.1) :
    (weightedRightStep bg hreg α).adjoint (fockBasisVec n η) = 0 := by
  ext β; rw [← inner_fockBasisVec_left, adjoint_inner_right, weightedRightStep_apply_basis,
    inner_smul_left, inner_fockBasisVec, ite_eq_right (Ne.symm (h β)), mul_zero]; rfl

private theorem fockCoord_weightedRightStep_adjoint (bg : FM n → ℝ) (hreg : IsRegular bg)
    (α : NonTrivWord n) (γ : FM n) (z : HT n K) :
    fockCoord n K γ (mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z) =
      (Real.sqrt (regCoeff bg α.1 * bg γ / bg (γ * α.1)) : ℂ) • fockCoord n K (γ * α.1) z := by
  refine ext_inner_left ℂ fun k ↦ ?_
  rw [fockCoord_def, adjoint_inner_right, tmulRight_apply, ← adjoint_mapL_id_right,
    adjoint_inner_right, mapL_tmul, id_apply, weightedRightStep_apply_basis, smul_tmul',
    inner_smul_left, Complex.conj_ofReal, inner_smul_right, ← tmulRight_apply, ← fockCoord_adjoint,
    adjoint_inner_left]

private noncomputable def rightColOp (bg : FM n → ℝ) (hreg : IsRegular bg) :
    HT n K →L[ℂ] L2W n (HT n K) := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  have hmem : ∀ z : HT n K,
      Memℓp (fun α : NonTrivWord n ↦ mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z) 2 ∧
        ∑' α : NonTrivWord n,
          ‖mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
    have hnorm_α : ∀ α : NonTrivWord n,
        ENNReal.ofReal (‖mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z‖ ^ 2) =
          ∑' γ : FM n, ENNReal.ofReal
            (regCoeff bg α.1 * bg γ / bg (γ * α.1) * ‖fockCoord n K (γ * α.1) z‖ ^ 2) := fun α ↦ by
      rw [← ofReal_hasSum_eq (fun _ ↦ sq_nonneg _) (hasSum_norm_sq_fockCoord _)]
      exact tsum_congr fun γ ↦ by
        rw [fockCoord_weightedRightStep_adjoint, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (div_nonneg (mul_nonneg (regCoeff_nonneg hreg α.1) (hbg.nonneg _))
            (hbg.nonneg _))]
    have hprod : ∑' α : NonTrivWord n,
          ENNReal.ofReal (‖mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z‖ ^ 2) =
        ∑' p : FM n × FM n, ENNReal.ofReal
          (regCoeff bg p.2 * bg p.1 / bg (p.1 * p.2) * ‖fockCoord n K (p.1 * p.2) z‖ ^ 2) := by
      simp_rw [hnorm_α]; rw [tsum_prod', tsum_comm]
      exact tsum_congr fun γ ↦ tsum_subtype_eq_of_support_subset (s := {α : FM n | α ≠ 1})
        (f := fun α ↦ ENNReal.ofReal
          (regCoeff bg α * bg γ / bg (γ * α) * ‖fockCoord n K (γ * α) z‖ ^ 2))
        fun α hα h1 ↦ by subst h1; exact hα (by simp [regCoeff])
    have henn : ∑' α : NonTrivWord n,
          ENNReal.ofReal (‖mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z‖ ^ 2) ≤
        ENNReal.ofReal (‖z‖ ^ 2) := by
      rw [hprod, ← (wordSplitEquiv n).tsum_eq, tsum_sigma',
        ← ofReal_hasSum_eq (fun _ ↦ sq_nonneg _) (hasSum_norm_sq_fockCoord z)]
      simp_rw [wordSplitEquiv_apply]; refine tsum_le_tsum fun η ↦ ?_; dsimp only
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (div_nonneg (mul_nonneg (regCoeff_nonneg hreg _) (hbg.nonneg _))
          (hbg.nonneg _)) (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : ∀ j : Fin (η.toList.length + 1),
          FreeMonoid.ofList (η.toList.take j.1) * FreeMonoid.ofList (η.toList.drop j.1) = η :=
        fun j ↦ FreeMonoid.ext_iff.mpr (by simp)
      simp_rw [hmul, ← Finset.sum_mul, ← Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun j ↦ regCoeff bg (FreeMonoid.ofList (η.toList.drop j)) *
          bg (FreeMonoid.ofList (η.toList.take j))),
        Finset.sum_range_succ, List.drop_length, FreeMonoid.ofList_nil,
        show regCoeff bg 1 = 0 by simp [regCoeff], zero_mul, add_zero]
      by_cases hη : η = 1
      · subst hη; simp
      · have hcomm : ∑ j ∈ Finset.range η.toList.length,
            regCoeff bg (FreeMonoid.ofList (η.toList.drop j)) *
              bg (FreeMonoid.ofList (η.toList.take j)) = bg η :=
          (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans (sum_prefix_regCoeff_eq hbg.one hη)
        rw [hcomm, div_self (hbg.pos η).ne', one_mul]
    obtain ⟨hsumm, htsum⟩ := summable_of_tsum_ofReal_le (fun _ ↦ sq_nonneg _) (sq_nonneg _) henn
    exact ⟨(memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsumm), htsum⟩
  let toFun : HT n K → L2W n (HT n K) :=
    fun z ↦ ⟨fun α ↦ mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z, (hmem z).1⟩
  exact LinearMap.mkContinuous
    { toFun, map_add' := fun x y ↦ by ext α; exact map_add _ x y,
      map_smul' := fun c x ↦ by ext α; exact map_smul _ c x }
    1 fun z ↦ by
      rw [one_mul]; refine le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
      change ‖toFun z‖ ^ 2 ≤ ‖z‖ ^ 2; rw [lp_norm_sq_eq_tsum]; exact (hmem z).2

private theorem rightColOp_apply (bg : FM n → ℝ) (hreg : IsRegular bg)
    (z : HT n K) (α : NonTrivWord n) :
    rightColOp bg hreg z α = mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) z := rfl

private noncomputable def rightRowOp (bg : FM n → ℝ) (hreg : IsRegular bg) :
    L2W n (HT n K) →L[ℂ] HT n K := (rightColOp bg hreg).adjoint

private theorem norm_rightRowOp_le_one (bg : FM n → ℝ) (hreg : IsRegular bg) :
    ‖rightRowOp (K := K) bg hreg‖ ≤ 1 := by
  rw [rightRowOp, ContinuousLinearMap.adjoint.norm_map]
  unfold rightColOp; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem rightRowOp_comp_liftCol_intertwines (bg : FM n → ℝ) (hreg : IsRegular bg)
    (L : E →L[ℂ] L2W n K) (i : Fin n) :
    (rightRowOp bg hreg ∘L liftCol L) ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
      tensorModel bg ((isRegular_iff bg).mp hreg).1 K i ∘L (rightRowOp bg hreg ∘L liftCol L) := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  ext u; refine ext_inner_left ℂ fun w ↦ ?_
  simp only [comp_apply, rightRowOp, adjoint_inner_right]
  rw [show ⟪w, tensorModel bg hbg K i ((rightColOp bg hreg).adjoint (liftCol L u))⟫_ℂ =
    ⟪rightColOp bg hreg ((tensorModel bg hbg K i).adjoint w), liftCol L u⟫_ℂ by
      rw [← adjoint_inner_left, adjoint_inner_right]]
  refine (lp.hasSum_inner (𝕜 := ℂ) (rightColOp bg hreg w)
    (liftCol L (tensorModel bg hbg E i u))).unique
    ((lp.hasSum_inner (𝕜 := ℂ) (rightColOp bg hreg ((tensorModel bg hbg K i).adjoint w))
      (liftCol L u)).congr_fun fun α ↦ ?_)
  simp only [rightColOp_apply, liftCol_apply, tensorModel_eq, adjoint_mapL_id_right]
  have hcomm : (weightedLeftCreation bg hbg i).adjoint ∘L (weightedRightStep bg hreg α).adjoint =
      (weightedRightStep bg hreg α).adjoint ∘L (weightedLeftCreation bg hbg i).adjoint := by
    simpa only [adjoint_comp] using
      congrArg adjoint (weightedRightStep_comm_weightedLeftCreation bg hreg α i)
  have hleft : mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K)
        (mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ K) w) =
      mapL (weightedLeftCreation bg hbg i).adjoint (.id ℂ K)
        (mapL (weightedRightStep bg hreg α).adjoint (.id ℂ K) w) := by
    rw [← comp_apply, ← mapL_comp, ← hcomm, ← comp_apply, ← mapL_comp]
  have hright : mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM α ∘L L)
        (mapL (weightedLeftCreation bg hbg i) (.id ℂ E) u) =
      mapL (weightedLeftCreation bg hbg i) (.id ℂ K)
        (mapL (.id ℂ (FullFockSpace n)) (lpEvalCLM α ∘L L) u) := by
    rw [← comp_apply, ← mapL_comp, id_comp, comp_id, ← comp_apply, ← mapL_comp, comp_id, id_comp]
  rw [hleft, hright, ← adjoint_mapL_id_right (weightedLeftCreation bg hbg i), adjoint_inner_left]

private theorem fockCoord_rightRowOp_liftCol (bg : FM n → ℝ) (hreg : IsRegular bg)
    (L : E →L[ℂ] L2W n K) (γ : FM n) (z : HT n E) :
    fockCoord n K γ (rightRowOp bg hreg (liftCol L z)) =
      ∑ j : Fin γ.toList.length,
        (Real.sqrt (regCoeff bg (dropWord γ j).1 *
          bg (FreeMonoid.ofList (γ.toList.take j.1)) / bg γ) : ℂ) •
          L (fockCoord n E (FreeMonoid.ofList (γ.toList.take j.1)) z) (dropWord γ j) := by
  refine ext_inner_left ℂ fun k ↦ ?_
  rw [fockCoord_def, adjoint_inner_right, tmulRight_apply, rightRowOp, adjoint_inner_right]
  have hs := lp.hasSum_inner (𝕜 := ℂ) (rightColOp bg hreg (tmul ℂ (fockBasisVec n γ) k))
    (liftCol L z)
  have hzero : ∀ α : NonTrivWord n, α ∉ Finset.univ.image (dropWord γ) →
      ⟪rightColOp bg hreg (tmul ℂ (fockBasisVec n γ) k) α, liftCol L z α⟫_ℂ = 0 := fun α hnot ↦ by
    rw [rightColOp_apply, mapL_tmul, id_apply, weightedRightStep_adjoint_apply_of_not_suffix]
    · simp
    · exact fun β hEq ↦ hnot (mem_image_dropWord_of_mul_eq hEq.symm)
  rw [← hs.tsum_eq, tsum_eq_sum hzero, Finset.sum_image fun _ _ _ _ h ↦ dropWord_injective γ h,
    inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let αj := dropWord γ j; let βj := FreeMonoid.ofList (γ.toList.take j.1)
  have hγ : γ = βj * αj.1 := FreeMonoid.ext_iff.mpr (by simp [βj, αj, dropWord])
  have hbasis : (weightedRightStep bg hreg αj).adjoint (fockBasisVec n γ) =
      (Real.sqrt (regCoeff bg αj.1 * bg βj / bg γ) : ℂ) • fockBasisVec n βj := by
    rw [hγ, weightedRightStep_adjoint_apply_basis, ← hγ]
  rw [rightColOp_apply, liftCol_apply, mapL_tmul, id_apply, hbasis, smul_tmul', inner_smul_left,
    Complex.conj_ofReal, inner_smul_right, ← tmulRight_apply, ← fockCoord_adjoint,
    adjoint_inner_left, fockCoord_mapL_id_left, comp_apply]; rfl

/-! ### Section 3: Lurking Blocks, Redheffer Transfer Function, and Commutant Lifting -/

private def snocEquiv (n m : ℕ) :
    (Fin (m + 2) → NonTrivWord n) ≃ (Fin (m + 1) → NonTrivWord n) × NonTrivWord n where
  toFun α := (fun j ↦ α j.castSucc, α (Fin.last (m + 1)))
  invFun p := Fin.snoc (α := fun _ ↦ NonTrivWord n) p.1 p.2
  left_inv α := Fin.snoc_init_self α
  right_inv p := Prod.ext (by ext j; simp) (by simp)

private def tupleWord : {m : ℕ} → (Fin (m + 1) → NonTrivWord n) → FM n
  | 0, α => (α 0).1
  | _ + 1, α => tupleWord (fun j ↦ α j.castSucc) * (α (Fin.last _)).1
private def tupleCoeff (bg : FM n → ℝ) : {m : ℕ} → (Fin (m + 1) → NonTrivWord n) → ℝ
  | 0, α => regCoeff bg (α 0).1
  | _ + 1, α => tupleCoeff bg (fun j ↦ α j.castSucc) * regCoeff bg (α (Fin.last _)).1
private theorem tupleCoeff_nonneg {bg : FM n → ℝ} (hreg : IsRegular bg) :
    ∀ {m : ℕ} (α : Fin (m + 1) → NonTrivWord n), 0 ≤ tupleCoeff bg α
  | 0, α => regCoeff_nonneg hreg (α 0).1
  | _ + 1, _ => mul_nonneg (tupleCoeff_nonneg hreg _) (regCoeff_nonneg hreg _)
private theorem snoc_castSucc {m : ℕ} (α' : Fin (m + 1) → NonTrivWord n) (β : NonTrivWord n) :
    (fun j : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β j.castSucc) = α' := by
  ext j; simp
private theorem tupleWord_snoc {m : ℕ} (α' : Fin (m + 1) → NonTrivWord n) (β : NonTrivWord n) :
    tupleWord ((snocEquiv n m).symm (α', β)) = tupleWord α' * β.1 := by
  change tupleWord (fun j ↦ Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β j.castSucc) *
    (Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β (Fin.last _)).1 = _
  rw [snoc_castSucc, Fin.snoc_last]
private theorem tupleCoeff_snoc (bg : FM n → ℝ) {m : ℕ}
    (α' : Fin (m + 1) → NonTrivWord n) (β : NonTrivWord n) :
    tupleCoeff bg ((snocEquiv n m).symm (α', β)) = tupleCoeff bg α' * regCoeff bg β.1 := by
  change tupleCoeff bg (fun j ↦ Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β j.castSucc) *
    regCoeff bg (Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β (Fin.last _)).1 = _
  rw [snoc_castSucc, Fin.snoc_last]

private theorem finite_tupleWord_eq :
    ∀ (m : ℕ) (γ : FM n), Set.Finite {α : Fin (m + 1) → NonTrivWord n | tupleWord α = γ}
  | 0, γ => Set.Subsingleton.finite fun α₁ h₁ α₂ h₂ ↦ by
      funext j; fin_cases j; exact Subtype.ext (h₁.trans h₂.symm)
  | m + 1, γ => by
      refine Set.Finite.of_finite_image (f := snocEquiv n m) ?_ (snocEquiv n m).injective.injOn
      refine (Set.finite_iUnion fun j : Fin γ.toList.length ↦
        (finite_tupleWord_eq m (FreeMonoid.ofList (γ.toList.take j.1))).prod
          (Set.finite_singleton (dropWord γ j))).subset ?_
      rintro _ ⟨α, hα, rfl⟩
      have hα' : tupleWord (fun j ↦ α j.castSucc) * (α (Fin.last (m + 1))).1 = γ := hα
      have hlt : (tupleWord (fun j ↦ α j.castSucc)).toList.length < γ.toList.length := by
        have hpos : 0 < (α (Fin.last (m + 1))).1.toList.length :=
          List.length_pos_iff.mpr fun h ↦ (α (Fin.last (m + 1))).2 (FreeMonoid.ext_iff.mpr h)
        have := congrArg (fun w : FM n ↦ w.toList.length) hα'
        simp only [FreeMonoid.toList_mul, List.length_append] at this; omega
      refine Set.mem_iUnion.mpr ⟨⟨(tupleWord (fun j ↦ α j.castSucc)).toList.length, hlt⟩, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq]; apply FreeMonoid.ext_iff.mpr
        change (tupleWord (fun j ↦ α j.castSucc)).toList = _; dsimp only; rw [← hα']; simp
      · rw [Set.mem_singleton_iff]; apply Subtype.ext; apply FreeMonoid.ext_iff.mpr
        change (α (Fin.last (m + 1))).1.toList = _; dsimp only [dropWord]; rw [← hα']; simp

private theorem summable_if_tupleWord_eq {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (m : ℕ) (γ : FM n) (f : (Fin (m + 1) → NonTrivWord n) → M) :
    Summable fun α ↦ if tupleWord α = γ then f α else 0 :=
  summable_of_ne_finset_zero (s := (finite_tupleWord_eq m γ).toFinset) fun α hnot ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hnot; exact ite_eq_right hnot

private theorem cons_castSucc {m : ℕ} (β : NonTrivWord n) (α' : Fin (m + 2) → NonTrivWord n) :
    (fun j : Fin (m + 2) ↦ Fin.cons (α := fun _ ↦ NonTrivWord n) β α' j.castSucc) =
      Fin.cons (α := fun _ ↦ NonTrivWord n) β (fun j : Fin (m + 1) ↦ α' j.castSucc) := by
  ext j; cases j using Fin.cases <;> rfl

private theorem tupleWord_cons {m : ℕ} (β : NonTrivWord n) (α' : Fin (m + 1) → NonTrivWord n) :
    tupleWord (Fin.cons (α := fun _ ↦ NonTrivWord n) β α') = β.1 * tupleWord α' := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change tupleWord (fun j ↦ Fin.cons (α := fun _ ↦ NonTrivWord n) β α' j.castSucc) *
      (Fin.cons (α := fun _ ↦ NonTrivWord n) β α' (Fin.last (k + 2))).1 = _
    rw [cons_castSucc, ih, Fin.cons_last, mul_assoc]; rfl

private theorem tupleCoeff_cons (bg : FM n → ℝ) {m : ℕ} (β : NonTrivWord n)
    (α' : Fin (m + 1) → NonTrivWord n) :
    tupleCoeff bg (Fin.cons (α := fun _ ↦ NonTrivWord n) β α') =
      regCoeff bg β.1 * tupleCoeff bg α' := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change tupleCoeff bg (fun j ↦ Fin.cons (α := fun _ ↦ NonTrivWord n) β α' j.castSucc) *
      regCoeff bg (Fin.cons (α := fun _ ↦ NonTrivWord n) β α' (Fin.last (k + 2))).1 = _
    rw [cons_castSucc, ih, Fin.cons_last, mul_assoc]; rfl

private theorem hasSum_re_regularPhi_nonTriv {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H →L[ℂ] H)} (hS : InNoncommDomain bg S) (A : H →L[ℂ] H) (h : H) :
    HasSum (fun α : NonTrivWord n ↦ regCoeff bg α.1 *
        (⟪(wordOp S α.1).adjoint h, A ((wordOp S α.1).adjoint h)⟫_ℂ).re)
      (⟪h, regularPhi bg S A h⟫_ℂ).re := by
  have h1 : HasSum (fun α : FM n ↦ if α = 1 then (0 : ℝ)
      else regCoeff bg α * (⟪(wordOp S α).adjoint h, A ((wordOp S α).adjoint h)⟫_ℂ).re)
      (⟪h, regularPhi bg S A h⟫_ℂ).re :=
    (Complex.reCLM.hasSum (hasSum_inner_regularPhi hreg
      (regular_sum_le_of_inNoncommDomain hreg hS) A h h)).congr_fun fun α ↦ by
      dsimp only [Complex.reCLM_apply]; split_ifs with hα
      · simp
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simp [regCoeff, hα]
  exact ((hasSum_subtype_iff_of_support_subset (s := {α : FM n | α ≠ 1})
    fun α hα h1' ↦ hα (by simp [h1'])).mpr h1).congr_fun fun α ↦ by
      simp only [Function.comp_apply, ite_eq_right α.2]

private theorem hasSum_regularPhi_tuple {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H →L[ℂ] H)} (hS : InNoncommDomain bg S) :
    ∀ (m : ℕ) (h : H),
      HasSum (fun α : Fin (m + 1) → NonTrivWord n ↦
          tupleCoeff bg α * ‖(wordOp S (tupleWord α)).adjoint h‖ ^ 2)
        (⟪h, (regularPhi bg S)^[m + 1] 1 h⟫_ℂ).re := by
  intro m; induction m with
  | zero =>
    intro h
    exact ((Equiv.funUnique (Fin 1) (NonTrivWord n)).hasSum_iff.mpr <|
      (hasSum_re_regularPhi_nonTriv hreg hS 1 h).congr_fun fun α ↦ by
        rw [one_apply_eq_self, re_inner_self_sq]).congr_fun fun _ ↦ rfl
  | succ m ih =>
    intro h
    have hstep' := hasSum_re_regularPhi_nonTriv hreg hS ((regularPhi bg S)^[m + 1] 1) h
    rw [← Function.iterate_succ_apply' (regularPhi bg S) (m + 1) 1] at hstep'
    let e : (Fin (m + 2) → NonTrivWord n) ≃ NonTrivWord n × (Fin (m + 1) → NonTrivWord n) :=
      { toFun := fun α ↦ (α 0, Fin.tail α)
        invFun := fun p ↦ Fin.cons (α := fun _ ↦ NonTrivWord n) p.1 p.2
        left_inv := fun α ↦ Fin.cons_self_tail α
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext j; simp) }
    have henn : ∑' α : Fin (m + 2) → NonTrivWord n,
          ENNReal.ofReal (tupleCoeff bg α * ‖(wordOp S (tupleWord α)).adjoint h‖ ^ 2) =
        ENNReal.ofReal (⟪h, (regularPhi bg S)^[m + 2] 1 h⟫_ℂ).re := by
      have hnn : ∀ β : NonTrivWord n, 0 ≤ regCoeff bg β.1 *
          (⟪(wordOp S β.1).adjoint h,
            (regularPhi bg S)^[m + 1] 1 ((wordOp S β.1).adjoint h)⟫_ℂ).re :=
        fun β ↦ mul_nonneg (regCoeff_nonneg hreg β.1)
          (re_inner_regularPhi_iterate_nonneg hreg hS (m + 1) ((wordOp S β.1).adjoint h))
      rw [← e.symm.tsum_eq, tsum_prod', ← ofReal_hasSum_eq hnn hstep']
      refine tsum_congr fun β ↦ ?_
      rw [← ofReal_hasSum_eq (fun α' ↦ mul_nonneg (regCoeff_nonneg hreg β.1)
        (mul_nonneg (tupleCoeff_nonneg hreg α') (sq_nonneg _)))
        ((ih ((wordOp S β.1).adjoint h)).mul_left (regCoeff bg β.1))]
      refine tsum_congr fun α' ↦ congrArg ENNReal.ofReal ?_
      change tupleCoeff bg (Fin.cons (α := fun _ ↦ NonTrivWord n) β α') *
        ‖(wordOp S (tupleWord (Fin.cons (α := fun _ ↦ NonTrivWord n) β α'))).adjoint h‖ ^ 2 = _
      rw [tupleCoeff_cons, tupleWord_cons, wordOp_adjoint_mul, mul_apply_eq_comp, mul_assoc]
    obtain ⟨hsumm, htsum⟩ := summable_of_tsum_ofReal_eq
      (fun α ↦ mul_nonneg (tupleCoeff_nonneg hreg α) (sq_nonneg _))
      (re_inner_regularPhi_iterate_nonneg hreg hS (m + 2) h) henn
    exact htsum ▸ hsumm.hasSum

/-- Bundled lurking-isometry colligation blocks `(A, B, C, D)` on abstract Hilbert spaces. -/
private structure LurkingBlocks (bg : FM n → ℝ) (S : Fin n → (H₂ →L[ℂ] H₂))
    (V₁ : H₁ →ₗᵢ[ℂ] HT n E) (V₂ : H₂ →ₗᵢ[ℂ] HT n F) (Y : H₂ →L[ℂ] H₁) where
  DY : H₂ →L[ℂ] H₂
  DY_le : ∀ h : H₂, ‖DY h‖ ≤ ‖h‖
  Aop : E →L[ℂ] F
  Cop : H₂ →L[ℂ] F
  Bop : E →L[ℂ] L2W n H₂
  Dop : H₂ →L[ℂ] L2W n H₂
  energy : ∀ (e : E) (k : H₂), ‖Aop e + Cop k‖ ^ 2 + ‖Bop e + Dop k‖ ^ 2 ≤ ‖e‖ ^ 2 + ‖k‖ ^ 2
  Bop_norm : ‖Bop‖ ≤ 1
  Cop_norm : ‖Cop‖ ≤ 1
  Dop_norm : ‖Dop‖ ≤ 1
  id1 : ∀ (e : E) (h : H₂),
    ⟪Aop e, vacSlice n F (V₂ h)⟫_ℂ + (∑' α : NonTrivWord n, (Real.sqrt (regCoeff bg α.1) : ℂ) *
      ⟪Bop e α, DY ((wordOp S α.1).adjoint h)⟫_ℂ) = ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ
  id2 : ∀ (k h : H₂),
    ⟪Cop k, vacSlice n F (V₂ h)⟫_ℂ + (∑' α : NonTrivWord n, (Real.sqrt (regCoeff bg α.1) : ℂ) *
      ⟪Dop k α, DY ((wordOp S α.1).adjoint h)⟫_ℂ) = ⟪k, DY h⟫_ℂ

private noncomputable def buildLurkingBlocks {bg : FM n → ℝ} (hreg : IsRegular bg)
    {T : Fin n → (H₁ →L[ℂ] H₁)} {S : Fin n → (H₂ →L[ℂ] H₂)}
    (V₁ : H₁ →ₗᵢ[ℂ] HT n E) (V₂ : H₂ →ₗᵢ[ℂ] HT n F)
    (hV₁ : ∀ i : Fin n, V₁.toContinuousLinearMap ∘L (T i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 E i)† ∘L V₁.toContinuousLinearMap)
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 F i)† ∘L V₂.toContinuousLinearMap)
    (X : H₁ →L[ℂ] H₂) (hXnorm : ‖X‖ ≤ 1) (hX : ∀ i : Fin n, X ∘L T i = S i ∘L X) :
    LurkingBlocks bg S V₁ V₂ X.adjoint := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  have hTpure := isPureTuple_of_isometry_intertwine bg hbg T V₁
    (fun i ↦ by rw [← adjoint_mapL_id_right]; exact hV₁ i) hreg.isAdmissible
  have hSpure := isPureTuple_of_isometry_intertwine bg hbg S V₂
    (fun i ↦ by rw [← adjoint_mapL_id_right]; exact hV₂ i) hreg.isAdmissible
  let Y : H₂ →L[ℂ] H₁ := X†
  have hYnorm : ‖Y‖ ≤ 1 := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hYword := wordOp_adjoint_intertwine (S := S) (T := T) (Y := Y) fun i ↦ by
    simpa only [adjoint_comp] using (congrArg adjoint (hX i)).symm
  let Q : H₂ →L[ℂ] H₂ := 1 - Y† ∘L Y
  have hQ0 : 0 ≤ Q := le_of_re_inner_le (IsSelfAdjoint.zero _)
    (by rw [isSelfAdjoint_iff', map_sub, one_def, adjoint_id, adjoint_comp, adjoint_adjoint Y,
      ← one_def]) fun h ↦ by
      rw [zero_apply, inner_zero_right, Complex.zero_re, sub_apply, one_apply_eq_self, comp_apply,
        inner_sub_right, Complex.sub_re, re_inner_self_sq, adjoint_inner_right, re_inner_self_sq,
        sub_nonneg]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        ((Y.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hYnorm))
  let DY : H₂ →L[ℂ] H₂ := CFC.sqrt Q
  have hDY_sq : ∀ h : H₂, ‖DY h‖ ^ 2 = ‖h‖ ^ 2 - ‖Y h‖ ^ 2 := fun h ↦ by
    rw [norm_sqrt_apply_sq hQ0 h, sub_apply, one_apply_eq_self, comp_apply, inner_sub_right,
      Complex.sub_re, re_inner_self_sq, adjoint_inner_right, re_inner_self_sq]
  have hDY_le : ∀ h : H₂, ‖DY h‖ ≤ ‖h‖ := fun h ↦
    le_of_sq_le (norm_nonneg _) (norm_nonneg _) (by rw [hDY_sq]; linarith [sq_nonneg ‖Y h‖])
  have hlurk : ∀ h : H₂,
      HasSum (fun α : NonTrivWord n ↦ regCoeff bg α.1 * ‖DY ((wordOp S α.1).adjoint h)‖ ^ 2)
        (‖DY h‖ ^ 2 + ‖vacSlice n E (V₁ (Y h))‖ ^ 2 - ‖vacSlice n F (V₂ h)‖ ^ 2) := fun h ↦ by
    have hsub := (hasSum_re_regularPhi_nonTriv hreg hSpure.inNoncommDomain 1 h).sub
      (hasSum_re_regularPhi_nonTriv hreg hTpure.inNoncommDomain 1 (Y h))
    rw [show (⟪h, regularPhi bg S 1 h⟫_ℂ).re - (⟪Y h, regularPhi bg T 1 (Y h)⟫_ℂ).re =
        ‖DY h‖ ^ 2 + ‖vacSlice n E (V₁ (Y h))‖ ^ 2 - ‖vacSlice n F (V₂ h)‖ ^ 2 by
      linarith [isometry_defect_re_inner hreg V₂ hV₂ h, isometry_defect_re_inner hreg V₁ hV₁ (Y h),
        hDY_sq h]] at hsub
    exact hsub.congr_fun fun α ↦ by
      have hYh : Y ((wordOp S α.1).adjoint h) = (wordOp T α.1).adjoint (Y h) :=
        DFunLike.congr_fun (hYword α.1) h
      rw [one_apply_eq_self, one_apply_eq_self, re_inner_self_sq, re_inner_self_sq, hDY_sq, hYh]
      ring
  let Dom := WithLp 2 (F × L2W n H₂); let Cod := WithLp 2 (E × H₂)
  have hterm_sq : ∀ (h : H₂) (α : NonTrivWord n),
      ‖(Real.sqrt (regCoeff bg α.1) : ℂ) • DY ((wordOp S α.1).adjoint h)‖ ^ 2 =
        regCoeff bg α.1 * ‖DY ((wordOp S α.1).adjoint h)‖ ^ 2 := fun h α ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (regCoeff_nonneg hreg α.1)]
  let seqH : H₂ → L2W n H₂ := fun h ↦
    ⟨fun α ↦ (Real.sqrt (regCoeff bg α.1) : ℂ) • DY ((wordOp S α.1).adjoint h),
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
        (hlurk h).summable.congr fun α ↦ by
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, hterm_sq]⟩
  have hseqH_sq : ∀ h : H₂, ‖seqH h‖ ^ 2 =
      ‖DY h‖ ^ 2 + ‖vacSlice n E (V₁ (Y h))‖ ^ 2 - ‖vacSlice n F (V₂ h)‖ ^ 2 := fun h ↦ by
    rw [lp_norm_sq_eq_tsum, ← (hlurk h).tsum_eq]; exact tsum_congr (hterm_sq h)
  let seqH_clm : H₂ →L[ℂ] L2W n H₂ := LinearMap.mkContinuous
    { toFun := seqH
      map_add' := fun x y ↦ by
        ext α
        change (Real.sqrt (regCoeff bg α.1) : ℂ) • DY ((wordOp S α.1).adjoint (x + y)) = _ + _
        simp only [map_add, smul_add]; rfl
      map_smul' := fun c x ↦ by
        ext α
        change (Real.sqrt (regCoeff bg α.1) : ℂ) • DY ((wordOp S α.1).adjoint (c • x)) =
          c • ((Real.sqrt (regCoeff bg α.1) : ℂ) • DY ((wordOp S α.1).adjoint x))
        rw [map_smul, map_smul, smul_comm] }
    (Real.sqrt 2) fun h ↦ le_of_sq_le (norm_nonneg _) (by positivity) <| by
      have h1 : ‖vacSlice n E (V₁ (Y h))‖ ≤ ‖h‖ := (vacSlice_norm_le _).trans <|
        (V₁.norm_map _).le.trans <|
          (Y.le_opNorm h).trans (mul_le_of_le_one_left (norm_nonneg h) hYnorm)
      have h1sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
      have h2sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hDY_le h)
      change ‖seqH h‖ ^ 2 ≤ _
      rw [hseqH_sq h, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_nonneg ‖vacSlice n F (V₂ h)‖]
  let eCod := (WithLp.prodContinuousLinearEquiv 2 ℂ E H₂).symm.toContinuousLinearMap
  let eDom := (WithLp.prodContinuousLinearEquiv 2 ℂ F (L2W n H₂)).symm.toContinuousLinearMap
  let vFun : H₂ →L[ℂ] Cod := eCod ∘L ((vacSlice n E ∘L V₁.toContinuousLinearMap ∘L Y).prod DY)
  let uFun : H₂ →L[ℂ] Dom := eDom ∘L ((vacSlice n F ∘L V₂.toContinuousLinearMap).prod seqH_clm)
  have huv : ∀ h : H₂, ‖vFun h‖ ≤ 1 * ‖uFun h‖ := fun h ↦ by
    rw [one_mul]; refine le_of_sq_le (norm_nonneg _) (norm_nonneg _) (le_of_eq ?_)
    change ‖(WithLp.toLp 2 (vacSlice n E (V₁ (Y h)), DY h) : Cod)‖ ^ 2 =
      ‖(WithLp.toLp 2 (vacSlice n F (V₂ h), seqH h) : Dom)‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖vacSlice n E (V₁ (Y h))‖ ^ 2 + ‖DY h‖ ^ 2 = ‖vacSlice n F (V₂ h)‖ ^ 2 + ‖seqH h‖ ^ 2
    rw [hseqH_sq h]; ring
  let C : Dom →L[ℂ] Cod := vFun.factorThru uFun; let M : Cod →L[ℂ] Dom := C†
  have hMnorm : ‖M‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_factorThru_le zero_le_one huv
  have hCapply : ∀ h : H₂, C (uFun h) = vFun h := factorThru_apply_apply ⟨1, huv⟩
  let fst₂ := ContinuousLinearMap.fst ℂ F (L2W n H₂) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ F (L2W n H₂)).toContinuousLinearMap
  let snd₂ := ContinuousLinearMap.snd ℂ F (L2W n H₂) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ F (L2W n H₂)).toContinuousLinearMap
  let inl₁ := eCod ∘L ContinuousLinearMap.inl ℂ E H₂
  let inr₁ := eCod ∘L ContinuousLinearMap.inr ℂ E H₂
  let Aop := fst₂ ∘L M ∘L inl₁; let Cop := fst₂ ∘L M ∘L inr₁
  let Bop := snd₂ ∘L M ∘L inl₁; let Dop := snd₂ ∘L M ∘L inr₁
  have hM_split : ∀ (e : E) (k : H₂),
      M (WithLp.toLp 2 (e, k)) = WithLp.toLp 2 (Aop e + Cop k, Bop e + Dop k) := fun e k ↦ by
    rw [show (WithLp.toLp 2 (e, k) : Cod) = inl₁ e + inr₁ k by
      change eCod (e, k) = eCod (e, 0) + eCod (0, k)
      rw [← map_add]; congr 1; exact Prod.ext (by simp) (by simp), map_add]
    exact (WithLp.prodContinuousLinearEquiv 2 ℂ F (L2W n H₂)).injective (Prod.ext rfl rfl)
  have hM_energy : ∀ (e : E) (k : H₂),
      ‖Aop e + Cop k‖ ^ 2 + ‖Bop e + Dop k‖ ^ 2 ≤ ‖e‖ ^ 2 + ‖k‖ ^ 2 := fun e k ↦ by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((M.le_opNorm (WithLp.toLp 2 (e, k))).trans (mul_le_of_le_one_left (norm_nonneg _) hMnorm))
    rwa [hM_split, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hsq
  have hID : ∀ (e : E) (k h : H₂),
      ⟪Aop e + Cop k, vacSlice n F (V₂ h)⟫_ℂ +
        (∑' α : NonTrivWord n, (Real.sqrt (regCoeff bg α.1) : ℂ) *
          ⟪(Bop e + Dop k) α, DY ((wordOp S α.1).adjoint h)⟫_ℂ) =
        ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ + ⟪k, DY h⟫_ℂ := fun e k h ↦ by
    have h1 : ⟪M (WithLp.toLp 2 (e, k)), uFun h⟫_ℂ = ⟪WithLp.toLp 2 (e, k), vFun h⟫_ℂ := by
      rw [← hCapply h]; exact adjoint_inner_left C _ _
    rw [hM_split] at h1
    change ⟪(WithLp.toLp 2 (Aop e + Cop k, Bop e + Dop k) : Dom),
        (WithLp.toLp 2 (vacSlice n F (V₂ h), seqH h) : Dom)⟫_ℂ =
      ⟪(WithLp.toLp 2 (e, k) : Cod), (WithLp.toLp 2 (vacSlice n E (V₁ (Y h)), DY h) : Cod)⟫_ℂ at h1
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
    change ⟪Aop e + Cop k, vacSlice n F (V₂ h)⟫_ℂ + ⟪Bop e + Dop k, seqH h⟫_ℂ = _ at h1
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (Bop e + Dop k) (seqH h)).tsum_eq] at h1
    rw [← h1]; congr 1; exact tsum_congr fun α ↦ by
      change (Real.sqrt (regCoeff bg α.1) : ℂ) * _ = ⟪_, (Real.sqrt (regCoeff bg α.1) : ℂ) • _⟫_ℂ
      rw [inner_smul_right]
  refine ⟨DY, hDY_le, Aop, Cop, Bop, Dop, hM_energy,
    opNorm_le_bound _ zero_le_one fun e ↦ le_of_sq_le (norm_nonneg _) (by simp) <| by
      have h := hM_energy e 0; simp only [map_zero, add_zero, norm_zero, sq] at h
      nlinarith [sq_nonneg ‖Aop e‖],
    opNorm_le_bound _ zero_le_one fun k ↦ le_of_sq_le (norm_nonneg _) (by simp) <| by
      have h := hM_energy 0 k; simp only [map_zero, zero_add, norm_zero, sq] at h
      nlinarith [sq_nonneg ‖Dop k‖],
    opNorm_le_bound _ zero_le_one fun k ↦ le_of_sq_le (norm_nonneg _) (by simp) <| by
      have h := hM_energy 0 k; simp only [map_zero, zero_add, norm_zero, sq] at h
      nlinarith [sq_nonneg ‖Cop k‖],
    fun e h ↦ by simpa using hID e 0 h, fun k h ↦ by simpa using hID 0 k h⟩

private def redhefferVec (Bop : E →L[ℂ] L2W n K) (Dop : K →L[ℂ] L2W n K) (e : E) :
    (m : ℕ) → (Fin (m + 1) → NonTrivWord n) → K
  | 0, α => Bop e (α 0)
  | m + 1, α => Dop (redhefferVec Bop Dop e m (fun j ↦ α j.castSucc)) (α (Fin.last (m + 1)))

omit [CompleteSpace E] [CompleteSpace K] in
private theorem redhefferVec_snoc (Bop : E →L[ℂ] L2W n K) (Dop : K →L[ℂ] L2W n K) (e : E) {m : ℕ}
    (α' : Fin (m + 1) → NonTrivWord n) (β : NonTrivWord n) :
    redhefferVec Bop Dop e (m + 1) ((snocEquiv n m).symm (α', β)) =
      Dop (redhefferVec Bop Dop e m α') β := by
  change Dop (redhefferVec Bop Dop e m
      (fun j ↦ Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β j.castSucc))
    (Fin.snoc (α := fun _ ↦ NonTrivWord n) α' β (Fin.last _)) = _
  rw [snoc_castSucc, Fin.snoc_last]

omit [CompleteSpace E] [CompleteSpace K] in
private theorem redhefferVec_norm_sq_le {Bop : E →L[ℂ] L2W n K} (hB : ‖Bop‖ ≤ 1)
    {Dop : K →L[ℂ] L2W n K} (hD : ‖Dop‖ ≤ 1) (e : E) :
    ∀ m : ℕ, Summable (fun α : Fin (m + 1) → NonTrivWord n ↦ ‖redhefferVec Bop Dop e m α‖ ^ 2) ∧
      ∑' α : Fin (m + 1) → NonTrivWord n, ‖redhefferVec Bop Dop e m α‖ ^ 2 ≤ ‖e‖ ^ 2 := by
  intro m; induction m with
  | zero =>
    have hs := (Equiv.funUnique (Fin 1) (NonTrivWord n)).hasSum_iff.mpr (lp_hasSum_norm_sq (Bop e))
    exact ⟨hs.summable, hs.tsum_eq.le.trans <| (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((Bop.le_opNorm e).trans (mul_le_of_le_one_left (norm_nonneg e) hB))⟩
  | succ m ih =>
    have henn : ∑' α : Fin (m + 2) → NonTrivWord n,
          ENNReal.ofReal (‖redhefferVec Bop Dop e (m + 1) α‖ ^ 2) ≤ ENNReal.ofReal (‖e‖ ^ 2) := by
      rw [← (snocEquiv n m).symm.tsum_eq, tsum_prod']
      refine (tsum_le_tsum fun α' ↦ ?_).trans <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ih.1]
        exact ENNReal.ofReal_le_ofReal ih.2
      simp_rw [redhefferVec_snoc]
      rw [ofReal_hasSum_eq (fun _ ↦ sq_nonneg _) (lp_hasSum_norm_sq _)]
      exact ENNReal.ofReal_le_ofReal <| (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        ((Dop.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hD))
    exact summable_of_tsum_ofReal_le (fun _ ↦ sq_nonneg _) (sq_nonneg _) henn

private theorem fockCoord_redheffer_iter {bg : FM n → ℝ} (hreg : IsRegular bg)
    (Bop : E →L[ℂ] L2W n K) (Dop : K →L[ℂ] L2W n K) (e : E) :
    let ZB := rightRowOp bg hreg ∘L liftCol Bop
    let ZD := rightRowOp bg hreg ∘L liftCol Dop
    ∀ (m : ℕ) (γ : FM n),
      (Real.sqrt (bg γ) : ℂ) • fockCoord n K γ ((ZD ^ m) (ZB (tmul ℂ (fockVac n) e))) =
        ∑' α : Fin (m + 1) → NonTrivWord n,
          if tupleWord α = γ then
            (Real.sqrt (tupleCoeff bg α) : ℂ) • redhefferVec Bop Dop e m α
          else 0 := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  intro ZB ZD m; induction m with
  | zero =>
    intro γ
    change (Real.sqrt (bg γ) : ℂ) • fockCoord n K γ (rightRowOp bg hreg (liftCol Bop _)) = _
    rw [fockCoord_rightRowOp_liftCol bg hreg Bop γ _, Finset.smul_sum]
    by_cases hγ : γ = 1
    · subst hγ; rw [Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by simp)]
      exact ((tsum_congr fun α ↦ ite_eq_right (α 0).2).trans tsum_zero).symm
    · have hpos : 0 < γ.toList.length :=
        List.length_pos_iff.mpr fun h ↦ hγ (FreeMonoid.ext_iff.mpr h)
      rw [Finset.sum_eq_single ⟨0, hpos⟩]
      · have hdrop0 : dropWord γ ⟨0, hpos⟩ = ⟨γ, hγ⟩ :=
          Subtype.ext (FreeMonoid.ext_iff.mpr (by simp [dropWord]))
        have htake0 : FreeMonoid.ofList (γ.toList.take 0) = 1 := FreeMonoid.ext_iff.mpr (by simp)
        have hsq : Real.sqrt (bg γ) * Real.sqrt (regCoeff bg γ / bg γ) =
            Real.sqrt (regCoeff bg γ) := by
          rw [← Real.sqrt_mul (hbg.nonneg γ), mul_div_cancel₀ _ (hbg.pos γ).ne']
        simp only [hdrop0, htake0, fockVac_def, fockCoord_tmul_fockBasisVec,
          hbg.one, mul_one, smul_smul, ← Complex.ofReal_mul, hsq]
        rw [tsum_eq_single (fun _ : Fin 1 ↦ (⟨γ, hγ⟩ : NonTrivWord n))]
        · simp only [tupleWord, tupleCoeff, ite_true, redhefferVec]
        · intro α hne; rw [ite_eq_right_iff]; intro heq
          exact False.elim (hne (by funext j; fin_cases j; exact Subtype.ext heq))
      · intro j _ hj0
        have hne1 : FreeMonoid.ofList (γ.toList.take j.1) ≠ 1 := fun h1 ↦ by
          have := congrArg (fun w : FM n ↦ w.toList.length) h1
          simp only [List.length_take_of_le j.2.le, FreeMonoid.toList_one, List.length_nil] at this
          exact hj0 (Fin.ext this)
        simp [fockVac_def, ite_eq_right hne1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ m ih =>
    intro γ
    rw [show (ZD ^ (m + 1)) (ZB (tmul ℂ (fockVac n) e)) =
        ZD ((ZD ^ m) (ZB (tmul ℂ (fockVac n) e))) by rw [pow_succ', mul_apply_eq_comp]]
    change (Real.sqrt (bg γ) : ℂ) • fockCoord n K γ (rightRowOp bg hreg (liftCol Dop _)) = _
    rw [fockCoord_rightRowOp_liftCol bg hreg Dop γ _, Finset.smul_sum]
    have hterm : ∀ j : Fin γ.toList.length,
        (Real.sqrt (bg γ) : ℂ) •
          ((Real.sqrt (regCoeff bg (dropWord γ j).1 *
            bg (FreeMonoid.ofList (γ.toList.take j.1)) / bg γ) : ℂ) •
            Dop (fockCoord n K (FreeMonoid.ofList (γ.toList.take j.1))
              ((ZD ^ m) (ZB (tmul ℂ (fockVac n) e)))) (dropWord γ j)) =
        ∑' α' : Fin (m + 1) → NonTrivWord n,
          if tupleWord α' * (dropWord γ j).1 = γ then
            (Real.sqrt (tupleCoeff bg α' * regCoeff bg (dropWord γ j).1) : ℂ) •
              Dop (redhefferVec Bop Dop e m α') (dropWord γ j)
          else 0 := fun j ↦ by
      set αj := dropWord γ j; set βj := FreeMonoid.ofList (γ.toList.take j.1)
      have hγeq : βj * αj.1 = γ := FreeMonoid.ext_iff.mpr (by simp [βj, αj, dropWord])
      have hsq : Real.sqrt (bg γ) * Real.sqrt (regCoeff bg αj.1 * bg βj / bg γ) =
          Real.sqrt (regCoeff bg αj.1) * Real.sqrt (bg βj) := by
        rw [← Real.sqrt_mul (hbg.nonneg γ), mul_div_cancel₀ _ (hbg.pos γ).ne',
          Real.sqrt_mul (regCoeff_nonneg hreg αj.1)]
      rw [smul_smul, ← Complex.ofReal_mul, hsq, Complex.ofReal_mul, ← smul_smul,
        show ∀ v : K, (Real.sqrt (bg βj) : ℂ) • Dop v αj =
          (lpEvalCLM αj ∘L Dop) ((Real.sqrt (bg βj) : ℂ) • v) from fun v ↦ by rw [map_smul]; rfl,
        ih βj]
      have hfin := summable_if_tupleWord_eq m βj
        fun α' ↦ (Real.sqrt (tupleCoeff bg α') : ℂ) • redhefferVec Bop Dop e m α'
      rw [((lpEvalCLM αj ∘L Dop).hasSum hfin.hasSum).tsum_eq.symm,
        ← ((lpEvalCLM αj ∘L Dop).summable hfin).tsum_const_smul]
      refine tsum_congr fun α' ↦ ?_
      have hiff : tupleWord α' = βj ↔ tupleWord α' * αj.1 = γ := by
        rw [← hγeq]; exact ⟨fun h ↦ by rw [h], fun h ↦ mul_right_cancel h⟩
      split_ifs with h1 h2 h2
      · rw [comp_apply, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul,
          mul_comm (Real.sqrt (regCoeff bg αj.1)),
          ← Real.sqrt_mul (tupleCoeff_nonneg hreg α')]; rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    let ep := (snocEquiv n m).trans (Equiv.prodComm _ _)
    let F_α : (Fin (m + 2) → NonTrivWord n) → K := fun α ↦
      if tupleWord α = γ then
        (Real.sqrt (tupleCoeff bg α) : ℂ) • redhefferVec Bop Dop e (m + 1) α
      else 0
    symm; rw [← ep.symm.tsum_eq F_α]
    change ∑' c, (F_α ∘ ep.symm) c = _
    rw [(ep.symm.summable_iff.mpr (summable_if_tupleWord_eq (m + 1) γ fun α ↦
      (Real.sqrt (tupleCoeff bg α) : ℂ) • redhefferVec Bop Dop e (m + 1) α)).tsum_prod]
    refine (tsum_congr fun β ↦ tsum_congr fun α' ↦ by
      simp only [Function.comp_apply, ep, Equiv.symm_trans_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, tupleWord_snoc, tupleCoeff_snoc,
        redhefferVec_snoc]; rfl).trans ?_
    rw [tsum_eq_sum (s := Finset.univ.image (dropWord γ))]
    · exact Finset.sum_image fun _ _ _ _ h ↦ dropWord_injective γ h
    · exact fun β hnot ↦ (tsum_congr fun α' ↦
        ite_eq_right fun hEq ↦ hnot (mem_image_dropWord_of_mul_eq hEq)).trans tsum_zero

omit [CompleteSpace H₁] in
private theorem redheffer_vacuum_limit {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H₂ →L[ℂ] H₂)} (V₁ : H₁ →ₗᵢ[ℂ] HT n E) (V₂ : H₂ →ₗᵢ[ℂ] HT n F)
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 F i)† ∘L V₂.toContinuousLinearMap)
    (Y : H₂ →L[ℂ] H₁) (blk : LurkingBlocks bg S V₁ V₂ Y) (e : E) (h : H₂) :
    let ZB := rightRowOp bg hreg ∘L liftCol blk.Bop
    let ZD := rightRowOp bg hreg ∘L liftCol blk.Dop
    let wm : ℕ → ℂ := fun m ↦ match m with
      | 0 => ⟪mapL (.id ℂ (FullFockSpace n)) blk.Aop (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ
      | m + 1 => ⟪mapL (.id ℂ (FullFockSpace n)) blk.Cop
          ((ZD ^ m) (ZB (tmul ℂ (fockVac n) e))), V₂ h⟫_ℂ
    Tendsto (fun k : ℕ ↦ ∑' m : ℕ, ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) ^ m * wm m)
      atTop (𝓝 ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ) := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  have hSpure := isPureTuple_of_isometry_intertwine bg hbg S V₂
    (fun i ↦ by rw [← adjoint_mapL_id_right]; exact hV₂ i) hreg.isAdmissible
  have hV₂word : ∀ (α : FM n) (h : H₂),
      V₂ ((wordOp S α).adjoint h) = (wordOp (tensorModel bg hbg F) α).adjoint (V₂ h) :=
    fun α h ↦ DFunLike.congr_fun (wordOp_adjoint_intertwine hV₂ α) h
  intro ZB ZD wm
  let v₀ : HT n E := tmul ℂ (fockVac n) e; let Ctilde := mapL (.id ℂ (FullFockSpace n)) blk.Cop
  let zm : ℕ → HT n H₂ := fun m ↦ (ZD ^ m) (ZB v₀); let vecE := redhefferVec blk.Bop blk.Dop e
  have hvecE := redhefferVec_norm_sq_le blk.Bop_norm blk.Dop_norm e
  have hcs_bound : ∀ (m : ℕ) (f : (Fin (m + 1) → NonTrivWord n) → ℂ),
      (∀ α, ‖f α‖ ≤ ‖vecE m α‖ *
        (Real.sqrt (tupleCoeff bg α) * ‖(wordOp S (tupleWord α)).adjoint h‖)) →
      Summable f ∧ ‖∑' α, f α‖ ^ 2 ≤ ‖e‖ ^ 2 * (⟪h, (regularPhi bg S)^[m + 1] 1 h⟫_ℂ).re := by
    intro m f hf
    have hphi := hasSum_regularPhi_tuple hreg hSpure.inNoncommDomain m h
    have hcs := cauchy_schwarz_tsum
      (f := fun α ↦ ‖vecE m α‖)
      (g := fun α ↦ Real.sqrt (tupleCoeff bg α) * ‖(wordOp S (tupleWord α)).adjoint h‖)
      (fun α ↦ norm_nonneg (vecE m α))
      (fun α ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (hvecE m).1
      (hphi.summable.congr fun α ↦ by rw [mul_pow, Real.sq_sqrt (tupleCoeff_nonneg hreg α)])
    have hfs : Summable f := Summable.of_norm_bounded hcs.1 hf
    refine ⟨hfs, ?_⟩
    have hsq := (sq_le_sq₀ (norm_nonneg _) (tsum_nonneg fun α ↦ by positivity)).mpr
      ((norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hf hcs.1))
    rw [show (∑' α, (Real.sqrt (tupleCoeff bg α) * ‖(wordOp S (tupleWord α)).adjoint h‖) ^ 2) =
        (⟪h, (regularPhi bg S)^[m + 1] 1 h⟫_ℂ).re by
      rw [← hphi.tsum_eq]; exact tsum_congr fun α ↦ by
        rw [mul_pow, Real.sq_sqrt (tupleCoeff_nonneg hreg α)]] at hcs
    exact hsq.trans (hcs.2.trans (mul_le_mul_of_nonneg_right (hvecE m).2
      (re_inner_regularPhi_iterate_nonneg hreg hSpure.inNoncommDomain (m + 1) h)))
  have hsm_bound : ∀ m, Summable (fun α : Fin (m + 1) → NonTrivWord n ↦
        (Real.sqrt (tupleCoeff bg α) : ℂ) *
          ⟪vecE m α, blk.DY ((wordOp S (tupleWord α)).adjoint h)⟫_ℂ) ∧
      ‖∑' α : Fin (m + 1) → NonTrivWord n, (Real.sqrt (tupleCoeff bg α) : ℂ) *
          ⟪vecE m α, blk.DY ((wordOp S (tupleWord α)).adjoint h)⟫_ℂ‖ ^ 2 ≤
        ‖e‖ ^ 2 * (⟪h, (regularPhi bg S)^[m + 1] 1 h⟫_ℂ).re := fun m ↦
    hcs_bound m _ fun α ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (vecE m α)
        (blk.DY ((wordOp S (tupleWord α)).adjoint h))
      have h2 := blk.DY_le ((wordOp S (tupleWord α)).adjoint h)
      have h12 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg _)).trans_eq (by ring)
  let sm : ℕ → ℂ := fun m ↦ match m with
    | 0 => ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ
    | m + 1 => ∑' α : Fin (m + 1) → NonTrivWord n, (Real.sqrt (tupleCoeff bg α) : ℂ) *
        ⟪vecE m α, blk.DY ((wordOp S (tupleWord α)).adjoint h)⟫_ℂ
  have hsm_tend : Tendsto sm atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
    have ht_re : Tendsto (fun m : ℕ ↦ ‖e‖ ^ 2 * (⟪h, (regularPhi bg S)^[m + 1] 1 h⟫_ℂ).re)
        atTop (𝓝 0) := by
      have h2 := Complex.reCLM.continuous.continuousAt.tendsto.comp
        (((isPureTuple_iff_tendsto_inner_regularPhi_pow_one hreg
          hSpure.inNoncommDomain).mp hSpure h).comp (tendsto_add_atTop_nat 1))
      rw [Complex.reCLM_apply, Complex.zero_re] at h2; simpa using h2.const_mul (‖e‖ ^ 2)
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ (hsm_bound m).2) ht_re)).congr
      fun m ↦ Real.sqrt_sq (norm_nonneg (sm (m + 1)))
    rwa [Real.sqrt_zero] at hrt
  refine abel_telescoping_tendsto hsm_tend fun m ↦ ?_
  cases m with
  | zero =>
    have hw0 : wm 0 = ⟪blk.Aop e, vacSlice n F (V₂ h)⟫_ℂ := by
      change ⟪mapL (.id ℂ (FullFockSpace n)) blk.Aop (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ = _
      rw [mapL_tmul, id_apply, ← tmulRight_apply, ← vacSlice_adjoint, adjoint_inner_left]
    have hs1 : sm 1 = ∑' α : NonTrivWord n, (Real.sqrt (regCoeff bg α.1) : ℂ) *
        ⟪blk.Bop e α, blk.DY ((wordOp S α.1).adjoint h)⟫_ℂ := by
      change ∑' α : Fin 1 → NonTrivWord n, _ = _
      rw [← (Equiv.funUnique (Fin 1) (NonTrivWord n)).symm.tsum_eq]; exact tsum_congr fun _ ↦ rfl
    exact eq_sub_of_add_eq (by rw [hw0, hs1]; exact blk.id1 e h)
  | succ m =>
    let g : (Fin (m + 1) → NonTrivWord n) → ℂ := fun α ↦ (Real.sqrt (tupleCoeff bg α) : ℂ) *
      ⟪blk.Cop (vecE m α), vacSlice n F (V₂ ((wordOp S (tupleWord α)).adjoint h))⟫_ℂ
    have hgs : Summable g := (hcs_bound m g fun α ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : ‖blk.Cop (vecE m α)‖ ≤ ‖vecE m α‖ :=
        (blk.Cop.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) blk.Cop_norm)
      have h2 : ‖vacSlice n F (V₂ ((wordOp S (tupleWord α)).adjoint h))‖ ≤
          ‖(wordOp S (tupleWord α)).adjoint h‖ := (vacSlice_norm_le _).trans (V₂.norm_map _).le
      have h3 := norm_inner_le_norm (𝕜 := ℂ) (blk.Cop (vecE m α))
        (vacSlice n F (V₂ ((wordOp S (tupleWord α)).adjoint h)))
      have h12 := h3.trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg _)).trans_eq (by ring)).1
    have hwm_eq : wm (m + 1) = ∑' α : Fin (m + 1) → NonTrivWord n, g α := by
      have hfock_h : ∀ γ : FM n, fockCoord n F γ (V₂ h) =
          (Real.sqrt (bg γ) : ℂ) • vacSlice n F (V₂ ((wordOp S γ).adjoint h)) := fun γ ↦ by
        rw [hV₂word γ h, vacSlice_wordOp_tensorModel_adjoint hbg γ (V₂ h), smul_smul,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hbg.pos γ)).ne',
          Complex.ofReal_one, one_smul]
      have hcoord_inner : ∀ γ : FM n, ⟪fockCoord n F γ (Ctilde (zm m)), fockCoord n F γ (V₂ h)⟫_ℂ =
            ∑' α : Fin (m + 1) → NonTrivWord n, if tupleWord α = γ then g α else 0 := fun γ ↦ by
        rw [fockCoord_mapL_id_left, hfock_h γ, inner_smul_right,
          show (Real.sqrt (bg γ) : ℂ) * ⟪blk.Cop (fockCoord n H₂ γ (zm m)),
            vacSlice n F (V₂ ((wordOp S γ).adjoint h))⟫_ℂ =
          ⟪blk.Cop ((Real.sqrt (bg γ) : ℂ) • fockCoord n H₂ γ (zm m)),
            vacSlice n F (V₂ ((wordOp S γ).adjoint h))⟫_ℂ by
            rw [map_smul, inner_smul_left, Complex.conj_ofReal],
          fockCoord_redheffer_iter hreg blk.Bop blk.Dop e m γ]
        have hhs := Complex.conjCLE.toContinuousLinearMap.hasSum
          ((innerSL ℂ (vacSlice n F (V₂ ((wordOp S γ).adjoint h)))).hasSum (blk.Cop.hasSum
            (summable_if_tupleWord_eq m γ
              fun α ↦ (Real.sqrt (tupleCoeff bg α) : ℂ) • vecE m α).hasSum))
        simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, innerSL_apply_apply,
          inner_conj_symm] at hhs
        rw [← hhs.tsum_eq]; refine tsum_congr fun α ↦ ?_
        split_ifs with h1
        · rw [map_smul, inner_smul_left, Complex.conj_ofReal, ← h1]
        · simp
      change ⟪Ctilde (zm m), V₂ h⟫_ℂ = _
      rw [← (hasSum_inner_fockCoord (Ctilde (zm m)) (V₂ h)).tsum_eq]; simp_rw [hcoord_inner]
      let ef := Equiv.sigmaFiberEquiv (tupleWord (n := n) (m := m))
      rw [← ef.tsum_eq g]
      change _ = ∑' c, (g ∘ ef) c
      rw [(ef.summable_iff.mpr hgs).tsum_sigma]
      refine tsum_congr fun γ ↦ ?_
      rw [← tsum_subtype_eq_of_support_subset (s := {α | tupleWord α = γ})
        (f := fun α ↦ if tupleWord α = γ then g α else 0)
        (fun α hα ↦ by_contra fun hn ↦ by rw [Set.mem_ofPred_eq] at hn; exact hα (by simp [hn]))]
      exact tsum_congr fun ⟨α, hα⟩ ↦ by rw [Set.mem_ofPred_eq] at hα; simp [ef, hα]
    let f₂ : (Fin (m + 2) → NonTrivWord n) → ℂ := fun α ↦ (Real.sqrt (tupleCoeff bg α) : ℂ) *
      ⟪vecE (m + 1) α, blk.DY ((wordOp S (tupleWord α)).adjoint h)⟫_ℂ
    have hf₂s : Summable (f₂ ∘ (snocEquiv n m).symm) :=
      (snocEquiv n m).symm.summable_iff.mpr (hsm_bound (m + 1)).1
    have hhs_sm2 : HasSum (fun α : Fin (m + 1) → NonTrivWord n ↦
          (Real.sqrt (tupleCoeff bg α) : ℂ) *
            ∑' β : NonTrivWord n, (Real.sqrt (regCoeff bg β.1) : ℂ) *
              ⟪blk.Dop (vecE m α) β,
                blk.DY ((wordOp S β.1).adjoint ((wordOp S (tupleWord α)).adjoint h))⟫_ℂ)
        (sm (m + 2)) := by
      have hprod : HasSum (fun α' ↦ ∑' β, (f₂ ∘ (snocEquiv n m).symm) (α', β)) (sm (m + 2)) := by
        have h1 := hf₂s.hasSum.prod_fiberwise fun α' ↦ (hf₂s.prod_factor α').hasSum
        have heq : ∑' b, (f₂ ∘ (snocEquiv n m).symm) b = sm (m + 2) :=
          (snocEquiv n m).symm.tsum_eq f₂
        exact heq ▸ h1
      refine hprod.congr_fun fun α' ↦ Eq.symm ?_
      rw [← tsum_mul_left]; refine tsum_congr fun β ↦ ?_
      dsimp only [Function.comp_apply, f₂, vecE]
      rw [tupleWord_snoc, tupleCoeff_snoc, redhefferVec_snoc, wordOp_adjoint_mul, mul_apply_eq_comp,
        Real.sqrt_mul (tupleCoeff_nonneg hreg α'), Complex.ofReal_mul, mul_assoc]
    refine eq_sub_of_add_eq ?_
    rw [hwm_eq, ← hhs_sm2.tsum_eq, ← hgs.tsum_add hhs_sm2.summable]
    exact tsum_congr fun α ↦ by
      dsimp only [g]; rw [← mul_add, blk.id2 (vecE m α) ((wordOp S (tupleWord α)).adjoint h)]

private theorem neumann_inv_props {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    HasSum (fun m : ℕ ↦ T ^ m) (∑' m : ℕ, T ^ m) ∧
      (1 - T) ∘L (∑' m : ℕ, T ^ m) = 1 ∧ (∑' m : ℕ, T ^ m) ∘L (1 - T) = 1 := by
  have hs : HasSum (fun m : ℕ ↦ T ^ m) (∑' m : ℕ, T ^ m) :=
    (Summable.of_norm_bounded_eventually_nat (g := fun m ↦ ‖T‖ ^ m)
      (summable_geometric_of_lt_one (opNorm_nonneg T) hT)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ norm_pow_le' _ (by omega)⟩)).hasSum
  have hshift : HasSum (fun m : ℕ ↦ T ^ (m + 1)) ((∑' m : ℕ, T ^ m) - 1) := by
    simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hs
  refine ⟨hs, (hs.mul_left (1 - T)).unique <| ?_, (hs.mul_right (1 - T)).unique <| ?_⟩
  · simpa only [sub_sub_cancel] using (hs.sub hshift).congr_fun fun m ↦ by
      rw [sub_mul, one_mul, pow_succ']
  · simpa only [sub_sub_cancel] using (hs.sub hshift).congr_fun fun m ↦ by
      rw [mul_sub, mul_one, pow_succ]

omit [CompleteSpace H₁] in
private theorem redheffer_transfer_sequence {bg : FM n → ℝ} (hreg : IsRegular bg)
    {S : Fin n → (H₂ →L[ℂ] H₂)} (V₁ : H₁ →ₗᵢ[ℂ] HT n E) (V₂ : H₂ →ₗᵢ[ℂ] HT n F)
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 F i)† ∘L V₂.toContinuousLinearMap)
    (Y : H₂ →L[ℂ] H₁) (blk : LurkingBlocks bg S V₁ V₂ Y) :
    ∃ Φk : ℕ → (HT n E →L[ℂ] HT n F),
      (∀ k, ‖Φk k‖ ≤ 1) ∧
      (∀ k i, Φk k ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
        tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φk k) ∧
      (∀ (e : E) (h : H₂),
        Tendsto (fun k ↦ ⟪Φk k (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ)
          atTop (𝓝 ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ)) := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  let Atilde := mapL (.id ℂ (FullFockSpace n)) blk.Aop
  let Ctilde := mapL (.id ℂ (FullFockSpace n)) blk.Cop
  let Btilde := liftCol (n := n) blk.Bop; let Dtilde := liftCol (n := n) blk.Dop
  let Rrow := rightRowOp (K := H₂) bg hreg; let ZB := Rrow ∘L Btilde; let ZD := Rrow ∘L Dtilde
  have hZD_norm : ‖ZD‖ ≤ 1 := (opNorm_comp_le _ _).trans <|
    (mul_le_mul (norm_rightRowOp_le_one bg hreg)
      ((norm_liftCol_le blk.Dop).trans blk.Dop_norm) (opNorm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hLiftEnergy : ∀ (u : HT n E) (z : HT n H₂),
      ‖Atilde u + Ctilde z‖ ^ 2 + ‖Btilde u + Dtilde z‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖z‖ ^ 2 := fun u z ↦ by
    have hAC : HasSum (fun γ ↦ ‖blk.Aop (fockCoord n E γ u) + blk.Cop (fockCoord n H₂ γ z)‖ ^ 2)
        (‖Atilde u + Ctilde z‖ ^ 2) := (hasSum_norm_sq_fockCoord (Atilde u + Ctilde z)).congr_fun
      fun γ ↦ by rw [map_add, fockCoord_mapL_id_left, fockCoord_mapL_id_left]
    have hBD := hasSum_norm_sq_liftCol_add blk.Bop blk.Dop u z
    have hUZ := (hasSum_norm_sq_fockCoord u).add (hasSum_norm_sq_fockCoord z)
    rw [← (hAC.add hBD).tsum_eq, ← hUZ.tsum_eq]
    exact (hAC.add hBD).summable.tsum_le_tsum (fun γ ↦ blk.energy _ _) hUZ.summable
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk : ∀ k, 0 < rk k ∧ rk k < 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [rk]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk],
      by dsimp [rk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩
  have hnorm_rk : ∀ k : ℕ, ‖(rk k : ℂ) • ZD‖ < 1 := fun k ↦
    (opNorm_le_bound _ (hrk k).1.le fun u ↦ by
      rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hrk k).1.le]
      exact mul_le_mul_of_nonneg_left ((ZD.le_opNorm u).trans
        (mul_le_of_le_one_left (norm_nonneg u) hZD_norm)) (hrk k).1.le).trans_lt (hrk k).2
  let invRD : ℕ → (HT n H₂ →L[ℂ] HT n H₂) := fun k ↦ ∑' m : ℕ, ((rk k : ℂ) • ZD) ^ m
  have hinv_props := fun k ↦ neumann_inv_props (hnorm_rk k)
  let Φk : ℕ → (HT n E →L[ℂ] HT n F) := fun k ↦ Atilde + Ctilde ∘L invRD k ∘L ((rk k : ℂ) • ZB)
  refine ⟨Φk, fun k ↦ opNorm_le_bound _ zero_le_one fun u ↦ ?_, fun k i ↦ ?_, fun e h ↦ ?_⟩
  · rw [one_mul]; set z := invRD k (((rk k : ℂ) • ZB) u)
    have hz_eq : z = (rk k : ℂ) • Rrow (Btilde u + Dtilde z) := by
      have h1 : (1 - (rk k : ℂ) • ZD) z = ((rk k : ℂ) • ZB) u := by
        simpa only [z, comp_apply, one_apply_eq_self] using
          DFunLike.congr_fun (hinv_props k).2.1 (((rk k : ℂ) • ZB) u)
      rw [sub_apply, one_apply_eq_self, smul_apply, smul_apply] at h1
      exact (show z = (rk k : ℂ) • (ZB u + ZD z) by rw [smul_add]; exact eq_add_of_sub_eq h1).trans
        (by rw [map_add]; rfl)
    have hz_sq : ‖z‖ ^ 2 ≤ ‖Btilde u + Dtilde z‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr <| by
        conv_lhs => rw [hz_eq]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hrk k).1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hrk k).2.le).trans
          ((Rrow.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
            (norm_rightRowOp_le_one bg hreg)))
    change ‖Atilde u + Ctilde z‖ ≤ ‖u‖
    nlinarith [hLiftEnergy u z, norm_nonneg (Atilde u + Ctilde z), norm_nonneg u]
  · have hA : Atilde ∘L tensorModel bg hbg E i = tensorModel bg hbg F i ∘L Atilde := by
      simp only [Atilde, tensorModel_eq, ← mapL_comp, id_comp, comp_id]
    have hC : Ctilde ∘L tensorModel bg hbg H₂ i = tensorModel bg hbg F i ∘L Ctilde := by
      simp only [Ctilde, tensorModel_eq, ← mapL_comp, id_comp, comp_id]
    have hZB := rightRowOp_comp_liftCol_intertwines bg hreg blk.Bop i
    have hZD := rightRowOp_comp_liftCol_intertwines bg hreg blk.Dop i
    have h1RD : (1 - (rk k : ℂ) • ZD) ∘L tensorModel bg hbg H₂ i =
        tensorModel bg hbg H₂ i ∘L (1 - (rk k : ℂ) • ZD) := by
      rw [sub_comp, comp_sub, one_def, id_comp, comp_id, smul_comp, comp_smul, hZD]
    have hinv : invRD k ∘L tensorModel bg hbg H₂ i = tensorModel bg hbg H₂ i ∘L invRD k := by
      calc invRD k ∘L tensorModel bg hbg H₂ i
          = invRD k ∘L tensorModel bg hbg H₂ i ∘L ((1 - (rk k : ℂ) • ZD) ∘L invRD k) := by
            rw [(hinv_props k).2.1, one_def, comp_id]
        _ = (invRD k ∘L (1 - (rk k : ℂ) • ZD)) ∘L (tensorModel bg hbg H₂ i ∘L invRD k) := by
            rw [← comp_assoc (tensorModel bg hbg H₂ i), ← h1RD]; simp only [comp_assoc]
        _ = tensorModel bg hbg H₂ i ∘L invRD k := by rw [(hinv_props k).2.2, one_def, id_comp]
    simp only [Φk, add_comp, comp_add, hA, comp_smul, smul_comp]; congr 2
    calc (Ctilde ∘L invRD k ∘L ZB) ∘L tensorModel bg hbg E i
        = Ctilde ∘L invRD k ∘L (ZB ∘L tensorModel bg hbg E i) := by simp only [comp_assoc]
      _ = Ctilde ∘L (invRD k ∘L tensorModel bg hbg H₂ i) ∘L ZB := by
          rw [hZB]; simp only [comp_assoc]; rfl
      _ = (Ctilde ∘L tensorModel bg hbg H₂ i) ∘L invRD k ∘L ZB := by
          rw [hinv]; simp only [comp_assoc]
      _ = tensorModel bg hbg F i ∘L Ctilde ∘L invRD k ∘L ZB := by rw [hC]; simp only [comp_assoc]
  · let v₀ : HT n E := tmul ℂ (fockVac n) e
    let wm : ℕ → ℂ := fun m ↦ match m with
      | 0 => ⟪Atilde v₀, V₂ h⟫_ℂ | m + 1 => ⟪Ctilde ((ZD ^ m) (ZB v₀)), V₂ h⟫_ℂ
    refine (redheffer_vacuum_limit hreg V₁ V₂ hV₂ Y blk e h).congr fun k ↦ Eq.symm ?_
    have h2 := Complex.conjCLE.toContinuousLinearMap.hasSum
      ((innerSL ℂ (V₂ h)).hasSum (Ctilde.hasSum
        ((ContinuousLinearMap.apply ℂ _ (((rk k : ℂ) • ZB) v₀)).hasSum (hinv_props k).1)))
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, innerSL_apply_apply,
      inner_conj_symm] at h2
    have h4 : HasSum (fun m : ℕ ↦ (rk k : ℂ) ^ m * wm m)
        (wm 0 + ⟪Ctilde (invRD k (((rk k : ℂ) • ZB) v₀)), V₂ h⟫_ℂ) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, one_mul, add_sub_cancel_left]
      exact h2.congr_fun fun m ↦ by
        rw [ContinuousLinearMap.apply_apply, smul_pow, smul_apply, smul_apply, map_smul, map_smul,
          map_smul, smul_smul, ← pow_succ, inner_smul_left, map_pow, Complex.conj_ofReal]
    change ⟪Atilde v₀ + Ctilde (invRD k (((rk k : ℂ) • ZB) v₀)), V₂ h⟫_ℂ = _
    rw [inner_add_left, h4.tsum_eq]

private theorem regular_commutant_lifting_isometry_contractive {bg : FM n → ℝ} (hreg : IsRegular bg)
    {T : Fin n → (H₁ →L[ℂ] H₁)} {S : Fin n → (H₂ →L[ℂ] H₂)}
    (V₁ : H₁ →ₗᵢ[ℂ] HT n E) (V₂ : H₂ →ₗᵢ[ℂ] HT n F)
    (hV₁ : ∀ i : Fin n, V₁.toContinuousLinearMap ∘L (T i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 E i)† ∘L V₁.toContinuousLinearMap)
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 F i)† ∘L V₂.toContinuousLinearMap)
    (X : H₁ →L[ℂ] H₂) (hXnorm : ‖X‖ ≤ 1) (hX : ∀ i : Fin n, X ∘L T i = S i ∘L X) :
    ∃ Φ : HT n E →L[ℂ] HT n F,
      (∀ i : Fin n, Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
        tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
      (∀ y : H₂, Φ.adjoint (V₂ y) = V₁ (X.adjoint y)) ∧ ‖Φ‖ ≤ 1 := by
  have hbg := ((isRegular_iff bg).mp hreg).1
  let Y : H₂ →L[ℂ] H₁ := X†
  have hYword := wordOp_adjoint_intertwine (S := S) (T := T) (Y := Y) fun i ↦ by
    simpa only [adjoint_comp] using (congrArg adjoint (hX i)).symm
  have hV₂word : ∀ (α : FM n) (h : H₂),
      V₂ ((wordOp S α).adjoint h) = (wordOp (tensorModel bg hbg F) α).adjoint (V₂ h) :=
    fun α h ↦ DFunLike.congr_fun (wordOp_adjoint_intertwine hV₂ α) h
  have hV₁word : ∀ (α : FM n) (g : H₁),
      V₁ ((wordOp T α).adjoint g) = (wordOp (tensorModel bg hbg E) α).adjoint (V₁ g) :=
    fun α g ↦ DFunLike.congr_fun (wordOp_adjoint_intertwine hV₁ α) g
  obtain ⟨Φk, hΦk_norm, hΦk_inter, hΦk_lim⟩ := redheffer_transfer_sequence hreg V₁ V₂ hV₂ Y
    (buildLurkingBlocks hreg V₁ V₂ hV₁ hV₂ X hXnorm hX)
  obtain ⟨𝒰, h𝒰le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hlim : ∀ (u : HT n E) (w : HT n F),
      ∃ c : ℂ, Tendsto (fun k ↦ ⟪w, Φk k u⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 c) := fun u w ↦ by
    have hmem : Metric.closedBall (0 : ℂ) (‖w‖ * ‖u‖) ∈ 𝒰.map (fun k ↦ ⟪w, Φk k u⟫_ℂ) :=
      Ultrafilter.mem_map.mpr <| Filter.univ_mem' fun k ↦ by
        rw [Set.mem_preimage, mem_closedBall_zero_iff]
        exact (norm_inner_le_norm w (Φk k u)).trans <| mul_le_mul_of_nonneg_left
          ((Φk k).le_opNorm u |>.trans (mul_le_of_le_one_left (norm_nonneg u) (hΦk_norm k)))
          (norm_nonneg w)
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (‖w‖ * ‖u‖)).ultrafilter_le_nhds _
      (le_principal_iff.mpr hmem)
    exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩
  obtain ⟨Φ, hΦnorm, h𝒰tend⟩ := ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
    (Filter.Eventually.of_forall hΦk_norm) hlim
  have hΦtend_inner : ∀ (u : HT n E) (w : HT n F),
      Tendsto (fun k ↦ ⟪w, Φk k u⟫_ℂ) 𝒰 (𝓝 ⟪w, Φ u⟫_ℂ) := fun u w ↦
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h𝒰tend u w
  have hΦinter : ∀ i : Fin n, Φ ∘L tensorModel bg hbg E i = tensorModel bg hbg F i ∘L Φ := by
    intro i; ext u; refine ext_inner_left ℂ fun w ↦ ?_
    have heq := tendsto_nhds_unique (hΦtend_inner (tensorModel bg hbg E i u) w)
      ((hΦtend_inner u ((tensorModel bg hbg F i).adjoint w)).congr fun k ↦ by
        have hki := DFunLike.congr_fun (hΦk_inter k i) u
        simp only [comp_apply] at hki; rw [hki, adjoint_inner_left])
    rw [comp_apply, comp_apply]; exact heq.trans (adjoint_inner_left _ _ _)
  have hΦvac : ∀ (e : E) (h : H₂),
      ⟪Φ (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ = ⟪e, vacSlice n E (V₁ (Y h))⟫_ℂ := fun e h ↦ by
    have h1 : Tendsto (fun k ↦ ⟪Φk k (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ) 𝒰
        (𝓝 ⟪Φ (tmul ℂ (fockVac n) e), V₂ h⟫_ℂ) := by
      have hc := (Complex.continuous_conj.continuousAt.tendsto.comp
        (hΦtend_inner (tmul ℂ (fockVac n) e) (V₂ h))).congr fun k ↦ inner_conj_symm _ _
      rwa [inner_conj_symm] at hc
    exact tendsto_nhds_unique h1 ((hΦk_lim e h).mono_left h𝒰le)
  refine ⟨Φ, hΦinter, fun h ↦ HilbertTensor.ext_inner_tmul_left fun x e ↦ ?_, hΦnorm⟩
  have hbasis : ∀ β : FM n, ⟪tmul ℂ (fockBasisVec n β) e, Φ.adjoint (V₂ h)⟫_ℂ =
      ⟪tmul ℂ (fockBasisVec n β) e, V₁ (Y h)⟫_ℂ := fun β ↦ by
    have hvec : tmul ℂ (fockBasisVec n β) e = (Real.sqrt (bg β) : ℂ) •
        wordOp (tensorModel bg hbg E) β (tmul ℂ (fockVac n) e) := by
      rw [wordOp_mapL_id, mapL_tmul, id_apply, wordOp_weightedLeftCreation_apply_vac,
        smul_tmul', smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hbg.pos β)).ne', Complex.ofReal_one, one_smul]
    have hΦword := ((isMultiAnalytic_iff bg hbg (tensorModel bg hbg F) Φ).mpr hΦinter).wordOp β
    rw [hvec, inner_smul_left, inner_smul_left]; congr 1
    have hYh : Y ((wordOp S β).adjoint h) = (wordOp T β).adjoint (Y h) :=
      DFunLike.congr_fun (hYword β) h
    rw [adjoint_inner_right, ← comp_apply, hΦword, comp_apply, ← adjoint_inner_right,
      ← hV₂word β h, hΦvac e ((wordOp S β).adjoint h), hYh,
      hV₁word β (Y h), vacSlice_def, fockCoord_def, adjoint_inner_right, tmulRight_apply,
      ← fockVac_def, adjoint_inner_right]
  let f₁ : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ (Φ.adjoint (V₂ h))).comp (tmulLeft ℂ e)
  let f₂ : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ (V₁ (Y h))).comp (tmulLeft ℂ e)
  have heq : f₁ x = f₂ x := (f₁.hasSum ((fockHilbertBasis n).hasSum_repr x)).unique
    ((f₂.hasSum ((fockHilbertBasis n).hasSum_repr x)).congr_fun fun β ↦ by
      simp only [f₁, f₂, map_smul, comp_apply, tmulLeft_apply, innerSL_apply_apply,
        fockHilbertBasis_apply]
      congr 1; rw [← inner_conj_symm _ (tmul ℂ _ _), ← inner_conj_symm _ (tmul ℂ _ _), hbasis β])
  simpa only [f₁, f₂, comp_apply, tmulLeft_apply, innerSL_apply_apply,
    inner_conj_symm] using congrArg conj heq

end Helpers

section PublicAPI

variable {n : ℕ}

/-- Abstract isometry form of the regular-domain commutant lifting theorem (any bounded `X`). -/
theorem regular_commutant_lifting_isometry {bg : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular bg)
    {E F H₁ H₂ : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : Fin n → (H₁ →L[ℂ] H₁)} {S : Fin n → (H₂ →L[ℂ] H₂)}
    (V₁ : H₁ →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E)
    (V₂ : H₂ →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) F)
    (hV₁ : ∀ i : Fin n, V₁.toContinuousLinearMap ∘L (T i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 E i)† ∘L V₁.toContinuousLinearMap)
    (hV₂ : ∀ i : Fin n, V₂.toContinuousLinearMap ∘L (S i)† =
      (tensorModel bg ((isRegular_iff bg).mp hreg).1 F i)† ∘L V₂.toContinuousLinearMap)
    (X : H₁ →L[ℂ] H₂) (hX : ∀ i : Fin n, X ∘L T i = S i ∘L X) :
    ∃ Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F,
      (∀ i : Fin n, Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
        tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
      (∀ y : H₂, Φ.adjoint (V₂ y) = V₁ (X.adjoint y)) ∧
      ‖Φ‖ = ‖X‖ := by
  by_cases hX0 : X = 0
  · subst hX0; exact ⟨0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩
  · have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    let X' : H₁ →L[ℂ] H₂ := ((‖X‖⁻¹ : ℝ) : ℂ) • X
    have hX'norm : ‖X'‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    obtain ⟨Φ', hΦ'inter, hΦ'adj, hΦ'norm⟩ :=
      regular_commutant_lifting_isometry_contractive hreg V₁ V₂ hV₁ hV₂ X' hX'norm
        (fun i ↦ by simp only [X', smul_comp, comp_smul, hX i])
    let Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F :=
      (‖X‖ : ℂ) • Φ'
    have hΦadj : ∀ y : H₂, Φ.adjoint (V₂ y) = V₁ (X.adjoint y) := fun y ↦ by
      rw [map_smulₛₗ, Complex.conj_ofReal, smul_apply, hΦ'adj y]
      have hX'adj : X'.adjoint = ((‖X‖⁻¹ : ℝ) : ℂ) • X.adjoint := by
        simp only [X', map_smulₛₗ, Complex.conj_ofReal]
      rw [hX'adj, smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    have hle : ‖Φ‖ ≤ ‖X‖ := opNorm_le_bound _ hpos.le fun u ↦ by
      rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact mul_le_mul_of_nonneg_left
        ((Φ'.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) hΦ'norm)) hpos.le
    have hge : ‖X‖ ≤ ‖Φ‖ := by
      rw [← ContinuousLinearMap.adjoint.norm_map X, ← ContinuousLinearMap.adjoint.norm_map Φ]
      refine opNorm_le_bound _ (norm_nonneg Φ.adjoint) fun y ↦ ?_
      rw [← V₁.norm_map (X.adjoint y), ← hΦadj y, ← V₂.norm_map y]
      exact Φ.adjoint.le_opNorm (V₂ y)
    exact ⟨Φ, fun i ↦ by simp only [Φ, smul_comp, comp_smul, hΦ'inter i], hΦadj,
      le_antisymm hle hge⟩

/-- **Regular-Domain Commutant Lifting Theorem** (Popescu `[Po-domains]` Thm 4.2, cited at
`main.tex:1921`): for a regular noncommutative domain $\mathcal{D}_{g^{-1}}$, jointly co-invariant
closed subspaces $\mathcal{G}_1 \subseteq F^2(H_n) \widehat{\otimes} \mathcal{E}$ and
$\mathcal{G}_2 \subseteq F^2(H_n) \widehat{\otimes} \mathcal{F}$, and any bounded intertwiner
$X : \mathcal{G}_1 \to \mathcal{G}_2$ of the compressions of $\mathbf{W}^{(g)} \otimes I$,
there exists a multi-analytic lift
$\Phi : F^2(H_n) \widehat{\otimes} \mathcal{E} \to F^2(H_n) \widehat{\otimes} \mathcal{F}$
satisfying $\Phi^*|_{\mathcal{G}_2} = X^*$ and $\|\Phi\| = \|X\|$. -/
theorem regular_commutant_lifting {bg : FreeMonoid (Fin n) → ℝ} (hreg : IsRegular bg)
    {E F : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G₁ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) E)}
    {G₂ : Submodule ℂ (HilbertTensor ℂ (FullFockSpace n) F)}
    [CompleteSpace G₁] [CompleteSpace G₂]
    (hG₁ : IsJointCoinvariant (tensorModel bg ((isRegular_iff bg).mp hreg).1 E) G₁)
    (hG₂ : IsJointCoinvariant (tensorModel bg ((isRegular_iff bg).mp hreg).1 F) G₂)
    (X : G₁ →L[ℂ] G₂)
    (hX : ∀ i : Fin n,
      X ∘L coinvCompression (tensorModel bg ((isRegular_iff bg).mp hreg).1 E) G₁ i =
        coinvCompression (tensorModel bg ((isRegular_iff bg).mp hreg).1 F) G₂ i ∘L X) :
    ∃ Φ : HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) F,
      (∀ i : Fin n, Φ ∘L tensorModel bg ((isRegular_iff bg).mp hreg).1 E i =
        tensorModel bg ((isRegular_iff bg).mp hreg).1 F i ∘L Φ) ∧
      (∀ y : G₂, Φ.adjoint (y : HilbertTensor ℂ (FullFockSpace n) F) =
        (X.adjoint y : HilbertTensor ℂ (FullFockSpace n) E)) ∧
      ‖Φ‖ = ‖X‖ :=
  regular_commutant_lifting_isometry hreg G₁.subtypeₗᵢ G₂.subtypeₗᵢ
    (fun i ↦ subtypeL_comp_coinvCompression_adjoint _ hG₁ i)
    (fun i ↦ subtypeL_comp_coinvCompression_adjoint _ hG₂ i) X hX

end PublicAPI

end Papers.arxiv_2404_09073
