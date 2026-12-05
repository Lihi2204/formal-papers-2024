module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.WienerAlgebra

import PaperLib.Analysis.Gabor.RonShen
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Quantitative Gabor Bessel Bound on the Wiener Algebra `W`

Formalization of Lemma 2.1 (W lemma, citing Gröchenig Corollary 6.2.3) from
Aleksei Kulikov, *Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`): for every
`α, β > 0` there exists `c = c(α, β) > 0` such that for all `G ∈ W` and all `f ∈ L²(ℝ)`,
`∑' (n, m) : ℤ × ℤ, ‖⟪G_{n,m}, f⟫‖ ^ 2 ≤ c * ‖f‖ ^ 2 * ‖G‖_W ^ 2`.

## Main declarations

- `Papers.arxiv_2404_00585.wiener_bessel_bound`: quantitative Gabor Bessel inequality for `G ∈ W`.

## Source correspondence

From `main.tex`:
- Lemma (W lemma, `main.tex:249-253`, citing Gröchenig Corollary 6.2.3):
  `wiener_bessel_bound`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2404_00585

private lemma sub_floor_mem_Ico' (x : ℝ) : x - ⌊x⌋ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

private lemma iUnion_Ico_int_paper : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
    mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int_paper :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int_paper (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume = ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int_paper,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int_paper]

private lemma preimage_Ico_add_int_paper (k : ℤ) :
    (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 :=
  Set.ext fun _ ↦ by
    simp only [mem_preimage, mem_Ico]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma setLIntegral_Ico_int_shift_paper (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  rw [← preimage_Ico_add_int_paper k,
    ← (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (k : ℝ)) f]

private lemma setIntegral_Ico_int_shift_paper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  rw [← (measurePreserving_add_right volume (k : ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (k : ℝ)), preimage_Ico_add_int_paper k]

private lemma qmp_add_restrict_paper (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x + c) (volume.restrict (Set.Ico (0 : ℝ) 1)) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨measurable_id.aemeasurable, by
      rw [Measure.map_id']
      intro s hs
      rw [Measure.restrict_apply' measurableSet_Ico]
      exact measure_mono_null Set.inter_subset_left hs⟩

private lemma tendsto_sum_Icc_of_hasSum_paper {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma weighted_cs_finset_paper {ι : Type*} (s : Finset ι) (u : ι → ℝ) (v : ι → ℂ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i * ‖v i‖) ^ 2 ≤ (∑ i ∈ s, u i) * (∑ i ∈ s, u i * ‖v i‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (u i))
    (fun i ↦ Real.sqrt (u i) * ‖v i‖)
  refine (le_of_eq ?_).trans (hcs.trans (le_of_eq ?_))
  · congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hu i hi)]
  · congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hu i hi)
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hu i hi)]

private lemma norm_sq_tsum_le_weighted_paper {ι : Type*} (a c : ι → ℂ)
    (hsa : Summable (fun i ↦ ‖a i‖)) (hsc : Summable (fun i ↦ ‖a i‖ * ‖c i‖ ^ 2)) :
    ‖∑' i, a i * c i‖ ^ 2 ≤ (∑' i, ‖a i‖) * (∑' i, ‖a i‖ * ‖c i‖ ^ 2) := by
  have hsum_norm : Summable (fun i ↦ ‖a i‖ * ‖c i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by nlinarith [sq_nonneg (1 - ‖c i‖), norm_nonneg (a i)])
      ((hsa.add hsc).mul_left (1 / 2))
  have hsum_ac : Summable (fun i ↦ ‖a i * c i‖) := by simpa only [norm_mul] using hsum_norm
  exact (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_ac) 2).trans
    (le_of_tendsto (hsum_norm.hasSum.pow 2) (.of_forall fun s ↦
      (weighted_cs_finset_paper s (fun i ↦ ‖a i‖) c fun _ _ ↦ norm_nonneg _).trans
        (mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ norm_nonneg _)
          (hsc.sum_le_tsum s fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (tsum_nonneg fun _ ↦ norm_nonneg _))))

private lemma shift_sum_le_of_dom {h : ℝ → ℂ} {w : ℤ → ℝ}
    (hwsum : Summable w) (hdom : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖h (x + k)‖ ≤ w k)
    (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖h (t - k)‖) ∧ (∑' k : ℤ, ‖h (t - k)‖) ≤ ∑' m : ℤ, w m := by
  let n : ℤ := ⌊t⌋
  have hshift : Summable (fun k : ℤ ↦ w (n - k)) := (Equiv.subLeft n).summable_iff.mpr hwsum
  have hle : ∀ k : ℤ, ‖h (t - k)‖ ≤ w (n - k) := fun k ↦ by
    simpa only [show (t - (n : ℝ)) + ((n - k : ℤ) : ℝ) = t - (k : ℝ) by push_cast; ring] using
      hdom (n - k) (t - n) (sub_floor_mem_Ico' t)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hshift
  exact ⟨hsum, (hsum.tsum_le_tsum hle hshift).trans_eq ((Equiv.subLeft n).tsum_eq w)⟩

private lemma scaled_shift_sum_le_of_dom {h : ℝ → ℂ} {w : ℤ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hwsum : Summable w) (hdom : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖h (x + k)‖ ≤ w k)
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖h (t + a * k)‖) ∧
      (∑' k : ℤ, ‖h (t + a * k)‖) ≤ ((⌊a⁻¹⌋₊ : ℝ) + 4) * ∑' m : ℤ, w m := by
  let I : ℤ → Finset ℤ := fun k ↦ Finset.Icc ⌊t + a * (k : ℝ)⌋ ⌊t + a * ((k : ℝ) + 1)⌋
  let N : ℕ := ⌊a⁻¹⌋₊ + 4
  have hcard : ∀ (s : Finset ℤ) (m : ℤ), (s.filter fun k ↦ m ∈ I k).card ≤ N := fun s m ↦ by
    let lo : ℤ := ⌊((m : ℝ) - t - a) / a⌋
    let hi : ℤ := ⌈((m : ℝ) - t + 1) / a⌉
    have hsub : (s.filter fun k ↦ m ∈ I k) ⊆ Finset.Icc lo hi := fun k hk ↦ by
      simp only [Finset.mem_filter, I, Finset.mem_Icc] at hk
      have h1' : t + a * (k : ℝ) - 1 < m :=
        (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hk.2.1)
      have h2' : (m : ℝ) ≤ t + a * ((k : ℝ) + 1) :=
        (by exact_mod_cast hk.2.2 : (m : ℝ) ≤ ⌊t + a * ((k : ℝ) + 1)⌋).trans (Int.floor_le _)
      exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ ha]; nlinarith),
        Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ ha]; nlinarith)⟩
    refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Icc]
    have hsimp : ((m : ℝ) - t + 1) / a - ((m : ℝ) - t - a) / a = a⁻¹ + 1 := by
      field_simp [ha.ne']; ring
    have hlt : hi + 1 - lo < (N : ℤ) + 1 := by
      exact_mod_cast (show ((hi + 1 - lo : ℤ) : ℝ) < ((N + 1 : ℕ) : ℝ) by
        simp only [N]; push_cast; linarith [Int.ceil_lt_add_one (((m : ℝ) - t + 1) / a),
          Int.sub_one_lt_floor (((m : ℝ) - t - a) / a), Nat.lt_floor_add_one a⁻¹])
    omega
  have hle_k : ∀ k : ℤ, ‖h (t + a * k)‖ ≤ ∑ m ∈ I k, w m := fun k ↦ by
    let m : ℤ := ⌊t + a * (k : ℝ)⌋
    have hm : m ∈ I k := Finset.mem_Icc.mpr ⟨le_rfl, Int.floor_mono (by nlinarith)⟩
    have hgm : ‖h (t + a * (k : ℝ))‖ ≤ w m := by
      simpa only [sub_add_cancel] using hdom m (t + a * (k : ℝ) - m) (sub_floor_mem_Ico' _)
    exact hgm.trans (Finset.single_le_sum (fun j _ ↦ hw0 j) hm)
  have hfin : ∀ s : Finset ℤ, ∑ k ∈ s, ‖h (t + a * k)‖ ≤ (N : ℝ) * ∑' m : ℤ, w m := fun s ↦ by
    calc ∑ k ∈ s, ‖h (t + a * k)‖
        ≤ ∑ k ∈ s, ∑ m ∈ I k, w m := Finset.sum_le_sum fun k _ ↦ hle_k k
      _ = ∑ k ∈ s, ∑ m ∈ s.biUnion I, if m ∈ I k then w m else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem I hk)]
      _ = ∑ m ∈ s.biUnion I, ∑ k ∈ s, if m ∈ I k then w m else 0 := Finset.sum_comm
      _ = ∑ m ∈ s.biUnion I, ((s.filter fun k ↦ m ∈ I k).card : ℝ) * w m :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ s.biUnion I, (N : ℝ) * w m := Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard s m) (hw0 m)
      _ = (N : ℝ) * ∑ m ∈ s.biUnion I, w m := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * ∑' m : ℤ, w m := mul_le_mul_of_nonneg_left
          (hwsum.sum_le_tsum _ fun m _ ↦ hw0 m) (Nat.cast_nonneg N)
  have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hsum, (hsum.tsum_le_of_sum_le hfin).trans_eq (by dsimp only [N]; push_cast; rfl)⟩

private lemma quantitative_ronShenPreGramian_bound {h : ℝ → ℂ} {w : ℤ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwsum : Summable w)
    (hdom : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖h (x + k)‖ ≤ w k)
    {a : ℝ} (ha : 0 < a) (ξ : ℝ) (c : ℤ → ℂ) (hc : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2)) :
    Summable (fun j : ℤ ↦ ‖Gabor.ronShenPreGramian h a ξ c j‖ ^ 2) ∧
      (∑' j : ℤ, ‖Gabor.ronShenPreGramian h a ξ c j‖ ^ 2) ≤
        (((⌊a⁻¹⌋₊ : ℝ) + 4) * (∑' m : ℤ, w m) ^ 2) * ∑' k : ℤ, ‖c k‖ ^ 2 := by
  let W : ℝ := ∑' m : ℤ, w m
  have hW0 : 0 ≤ W := tsum_nonneg hw0
  let Ca : ℝ := ((⌊a⁻¹⌋₊ : ℝ) + 4) * W
  have hCa0 : 0 ≤ Ca := mul_nonneg (by positivity) hW0
  have hh_bound : ∀ t : ℝ, ‖h t‖ ≤ W := fun t ↦ by
    have h0 := shift_sum_le_of_dom hwsum hdom t
    simpa only [Int.cast_zero, sub_zero] using (h0.1.le_tsum 0 fun _ _ ↦ norm_nonneg _).trans h0.2
  have hsh : ∀ k j : ℤ, ξ + a * (j : ℝ) - (k : ℝ) = (ξ - k) + a * j := fun _ _ ↦ by ring
  have hrow : ∀ j : ℤ, ‖Gabor.ronShenPreGramian h a ξ c j‖ ^ 2 ≤
      W * ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 := fun j ↦ by
    rw [Gabor.ronShenPreGramian_apply]
    have h1 := shift_sum_le_of_dom hwsum hdom (ξ + a * j)
    have hcs := norm_sq_tsum_le_weighted_paper (fun k : ℤ ↦ h (ξ + a * j - k)) c h1.1
      (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hh_bound _) (sq_nonneg _)) (hc.mul_left W))
    exact hcs.trans (mul_le_mul_of_nonneg_right h1.2
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  have hswap : Summable (fun kj : ℤ × ℤ ↦ ‖h (ξ + a * kj.2 - kj.1)‖ * ‖c kj.1‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr
      ⟨fun k ↦ by simpa only [hsh k] using
          (scaled_shift_sum_le_of_dom hw0 hwsum hdom ha (ξ - k)).1.mul_right (‖c k‖ ^ 2),
       Summable.of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun k ↦ by
          dsimp only; rw [tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (by simpa only [hsh k] using
            (scaled_shift_sum_le_of_dom hw0 hwsum hdom ha (ξ - k)).2) (sq_nonneg _))
        (hc.mul_left Ca)⟩
  have hprod_sum : Summable (fun jk : ℤ × ℤ ↦ ‖h (ξ + a * jk.1 - jk.2)‖ * ‖c jk.2‖ ^ 2) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mp hswap
  have houter_dom : Summable (fun j : ℤ ↦ W * ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2) :=
    ((summable_prod_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp
      hprod_sum).2.mul_left W
  have houter : Summable (fun j : ℤ ↦ ‖Gabor.ronShenPreGramian h a ξ c j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ hrow j) houter_dom
  refine ⟨houter, ?_⟩
  calc ∑' j : ℤ, ‖Gabor.ronShenPreGramian h a ξ c j‖ ^ 2
      ≤ W * ∑' j : ℤ, ∑' k : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 :=
        (houter.tsum_le_tsum (fun j ↦ hrow j) houter_dom).trans_eq tsum_mul_left
    _ = W * ∑' k : ℤ, ∑' j : ℤ, ‖h (ξ + a * j - k)‖ * ‖c k‖ ^ 2 := by
        congr 1; rw [← hprod_sum.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
        exact hswap.tsum_prod
    _ ≤ (W * Ca) * ∑' k : ℤ, ‖c k‖ ^ 2 := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hW0; rw [← tsum_mul_left]
        exact ((summable_prod_of_nonneg (fun _ ↦
          mul_nonneg (norm_nonneg _) (sq_nonneg _))).mp hswap).2.tsum_le_tsum (fun k ↦ by
            rw [tsum_mul_right]
            exact mul_le_mul_of_nonneg_right (by simpa only [hsh k] using
              (scaled_shift_sum_le_of_dom hw0 hwsum hdom ha (ξ - k)).2) (sq_nonneg _))
          (hc.mul_left Ca)
    _ = (((⌊a⁻¹⌋₊ : ℝ) + 4) * W ^ 2) * ∑' k : ℤ, ‖c k‖ ^ 2 := by
        dsimp only [Ca]; ring

private lemma quantitative_gabor_bessel_one {h : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace h)
    {w : ℤ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hwsum : Summable w)
    (hdom : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖h (x + k)‖ ≤ w k)
    {a : ℝ} (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun jm : ℤ × ℤ ↦ ‖⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) ∧
      (∑' jm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) ≤
        (((⌊a⁻¹⌋₊ : ℝ) + 4) * (2 * ∑' m : ℤ, w m) ^ 2) * ‖f‖ ^ 2 := by
  let h' : ℝ → ℂ := fun x ↦ star (h (-x))
  let w' : ℤ → ℝ := fun k ↦ w (-k) + w (-k - 1)
  have hw'0 : ∀ k, 0 ≤ w' k := fun k ↦ add_nonneg (hw0 _) (hw0 _)
  have hw'sum : Summable w' :=
    ((Equiv.neg ℤ).summable_iff.mpr hwsum).add
      ((Equiv.neg ℤ).summable_iff.mpr ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum))
  have hdom' : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖h' (x + k)‖ ≤ w' k := fun k x hx ↦ by
    dsimp only [h', w']; rw [norm_star]
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · rw [show -((0 : ℝ) + (k : ℝ)) = (0 : ℝ) + ((-k : ℤ) : ℝ) by push_cast; ring]
      exact (hdom (-k) 0 ⟨le_rfl, zero_lt_one⟩).trans (le_add_of_nonneg_right (hw0 _))
    · rw [show -(x + (k : ℝ)) = (1 - x) + ((-k - 1 : ℤ) : ℝ) by push_cast; ring]
      exact (hdom (-k - 1) (1 - x) ⟨by linarith [hx.2], by linarith⟩).trans
        (le_add_of_nonneg_left (hw0 _))
  have hW'_eq : ∑' m : ℤ, w' m = 2 * ∑' m : ℤ, w m := by
    have hs1 : Summable (fun m : ℤ ↦ w (-m)) := (Equiv.neg ℤ).summable_iff.mpr hwsum
    have hs2 : Summable (fun m : ℤ ↦ w (-m - 1)) :=
      (Equiv.neg ℤ).summable_iff.mpr ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum)
    have hts : ∑' m : ℤ, w' m = ∑' m : ℤ, (w (-m) + w (-m - 1)) := rfl
    rw [hts, hs1.tsum_add hs2]
    have hneg1 : ∑' m : ℤ, w (-m) = ∑' m : ℤ, w m := (Equiv.neg ℤ).tsum_eq w
    have hneg2 : ∑' m : ℤ, w (-m - 1) = ∑' m : ℤ, w m :=
      ((Equiv.neg ℤ).tsum_eq (fun m ↦ w (m - 1))).trans ((Equiv.subRight (1 : ℤ)).tsum_eq w)
    linarith
  let M : ℝ := ((⌊a⁻¹⌋₊ : ℝ) + 4) * (2 * ∑' m : ℤ, w m) ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hf_norm_sq : ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  have hf_lint : ∫⁻ x : ℝ, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict_paper n)).norm.pow 2
  have hmeas_en : ∀ n : ℤ, AEMeasurable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun n ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (qmp_add_restrict_paper n)).eNorm.pow_const 2
  have hf_lintegral : ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
      ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2) hmeas_en, ← hf_lint,
      lintegral_eq_tsum_Ico_int_paper]
    exact tsum_congr fun n ↦
      (setLIntegral_Ico_int_shift_paper (fun x ↦ ‖(f : ℝ → ℂ) x‖ₑ ^ 2) n).symm
  have hfib_summable : ∀ᵐ ξ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en)
      (hf_lintegral.trans_lt ENNReal.ofReal_lt_top).ne] with ξ hξ
    simp_rw [show ∀ n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2) from fun n ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at hξ
    exact (ENNReal.summable_toReal hξ.ne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hlint_eq : ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
      ‖∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2‖ₑ ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_lintegral]; refine lintegral_congr_ae (hfib_summable.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ]
    exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfib_int_able : Integrable (fun ξ : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hmeas_n n)
      (hfib_summable.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum_paper hξ.hasSum),
      hlint_eq.trans_lt ENNReal.ofReal_lt_top⟩
  have hfib_int :
      ∫ ξ in Set.Ico (0 : ℝ) 1, ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    refine (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hfib_int_able
      (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _), ← hlint_eq]
    exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  obtain ⟨_, _, hM_gen⟩ := (hg.comp_neg.comp_star).summable_ronShenPreGramian_sq ha
  let P : ℤ → ℝ → ℂ := fun j ξ ↦ ∑' n : ℤ, star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)
  have hP_eq : ∀ (j : ℤ) (ξ : ℝ),
      P j ξ = Gabor.ronShenPreGramian h' a (-ξ) (fun n ↦ (f : ℝ → ℂ) (ξ + n)) j :=
    fun _ _ ↦ by
      rw [Gabor.ronShenPreGramian_apply]
      exact tsum_congr fun _ ↦ by dsimp only [h']; congr 3; ring
  have hP_ae : ∀ᵐ ξ ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      (∀ j : ℤ, Summable (fun n : ℤ ↦ star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))) ∧
      Summable (fun j : ℤ ↦ ‖P j ξ‖ ^ 2) ∧
      (∑' j : ℤ, ‖P j ξ‖ ^ 2) ≤ M * ∑' n : ℤ, ‖(f : ℝ → ℂ) (ξ + n)‖ ^ 2 := by
    filter_upwards [hfib_summable] with ξ hξ
    obtain ⟨h1, _, _⟩ := hM_gen (-ξ) (fun n ↦ (f : ℝ → ℂ) (ξ + n)) hξ
    obtain ⟨h2, h3⟩ := quantitative_ronShenPreGramian_bound hw'0 hw'sum hdom' ha (-ξ)
      (fun n ↦ (f : ℝ → ℂ) (ξ + n)) hξ
    rw [hW'_eq] at h3
    exact ⟨fun j ↦ (h1 j).congr fun _ ↦ by congr 3; ring,
      by simpa only [← hP_eq] using h2, by simpa only [← hP_eq] using h3⟩
  have hterm_meas : ∀ j n : ℤ, AEStronglyMeasurable
      (fun ξ : ℝ ↦ star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun j n ↦
    (continuous_star.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (by
        simpa only [show (fun ξ : ℝ ↦ ξ + (n : ℝ) - a * (j : ℝ)) =
          (fun ξ : ℝ ↦ ξ + ((n : ℝ) - a * (j : ℝ))) from funext fun _ ↦ by ring] using
          qmp_add_restrict_paper ((n : ℝ) - a * (j : ℝ))))).mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict_paper n))
  have hP_meas : ∀ j : ℤ, AEStronglyMeasurable (P j) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun j ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hterm_meas j n)
      (hP_ae.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum_paper (hξ.1 j).hasSum)
  have hP_memLp : ∀ j : ℤ, MemLp (P j) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hP_meas j)).mpr
      ((hfib_int_able.const_mul M).mono' ((hP_meas j).norm.pow 2) (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hξ.2.1.le_tsum j fun _ _ ↦ sq_nonneg _).trans hξ.2.2))
  have houter_int : Integrable (fun ξ : ℝ ↦ ∑' j : ℤ, ‖P j ξ‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (hfib_int_able.const_mul M).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hP_meas j).norm.pow 2)
        (hP_ae.mono fun _ hξ ↦ tendsto_sum_Icc_of_hasSum_paper hξ.2.1.hasSum))
      (hP_ae.mono fun _ hξ ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hξ.2.2)
  have hcoeff : ∀ j m : ℤ, fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (P j) m =
      ⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 (j, m), f⟫_ℂ := fun j m ↦ by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      Gabor.gaborSystemLp_apply, one_mul, L2.inner_def]
    have hint_hf : Integrable (fun x : ℝ ↦ star (h (x - a * j)) * (f : ℝ → ℂ) x) volume :=
      ((hg.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume (a * j))).norm.mono'
        (continuous_star.comp_aestronglyMeasurable
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume (a * j)).quasiMeasurePreserving))
        (.of_forall fun _ ↦ by simp)).integrable_mul (Lp.memLp f)
    simp_rw [show ∀ ξ : ℝ, fourier (-m) (ξ : AddCircle (1 : ℝ)) • P j ξ =
        ∑' n : ℤ, Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)) from fun ξ ↦ by
      simp only [fourier_coe_apply, smul_eq_mul, P, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; congr 1
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((ξ + (n : ℝ) : ℝ) : ℂ)) =
          -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ξ : ℂ)) +
            ((-(m * n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; congr 1; push_cast; ring]
    have htot : ∑' n : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
        ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume ≠ ⊤ := by
      rw [show ∑' n : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1,
            ‖Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
              (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n))‖ₑ ∂volume =
            ∫⁻ x : ℝ, ‖star (h (x - a * j)) * (f : ℝ → ℂ) x‖ₑ ∂volume by
        rw [lintegral_eq_tsum_Ico_int_paper]; refine tsum_congr fun n ↦ ?_
        rw [setLIntegral_Ico_int_shift_paper]
        exact setLIntegral_congr_fun measurableSet_Ico fun y _ ↦ by
          rw [← ofReal_norm, norm_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((y + (n : ℝ) : ℝ) : ℂ)) =
              ((-2 * Real.pi * (m : ℝ) * (y + (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, ofReal_norm]]
      exact hint_hf.2.ne
    rw [integral_tsum (f := fun (n : ℤ) (ξ : ℝ) ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)))
      (fun n ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
          ((ξ + n : ℝ) : ℂ)))).aestronglyMeasurable).mul (hterm_meas j n)) htot]
    simp_rw [show ∀ n : ℤ, ∫ ξ in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * ((ξ + n : ℝ) : ℂ))) *
          (star (h (ξ + n - a * j)) * (f : ℝ → ℂ) (ξ + n)) ∂volume =
        ∫ x in Set.Ico (n : ℝ) ((n : ℝ) + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
            (star (h (x - a * j)) * (f : ℝ → ℂ) x) ∂volume from fun n ↦
      (setIntegral_Ico_int_shift_paper (fun x ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (h (x - a * j)) * (f : ℝ → ℂ) x)) n).symm]
    have hint_all : Integrable (fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          (star (h (x - a * j)) * (f : ℝ → ℂ) x)) volume :=
      hint_hf.norm.mono' ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))).aestronglyMeasurable.mul
        hint_hf.aestronglyMeasurable) (.of_forall fun x ↦ by
          rw [norm_mul,
            show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
              ((-2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul])
    have hsum_int := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico)
      pairwiseDisjoint_Ico_int_paper hint_all.integrableOn
    rw [iUnion_Ico_int_paper, Measure.restrict_univ] at hsum_int
    rw [hsum_int.tsum_eq]; refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (a * j) (m : ℝ) hg.memLp_two] with x hx
    rw [RCLike.inner_apply, hx, Gabor.timeFreqShiftFun_apply, map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_intCast,
      ← Complex.star_def, star_intCast]
    rw [show Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (x : ℂ)) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) by congr 1; ring]; ring
  have hrow : ∀ j : ℤ, HasSum
      (fun m : ℤ ↦ ‖⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 (j, m), f⟫_ℂ‖ ^ 2)
      (∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) := fun j ↦ by
    have hP' := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (by rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]; exact hP_memLp j :
        MemLp (P j) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    simp only [sub_zero, inv_one, one_smul, hcoeff] at hP'
    rwa [intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP'
  have hlint_fin : ∑' j : ℤ, ∫⁻ ξ in Set.Ico (0 : ℝ) 1, ‖‖P j ξ‖ ^ 2‖ₑ ∂volume < ⊤ := by
    rw [← lintegral_tsum (f := fun (j : ℤ) (ξ : ℝ) ↦ ‖‖P j ξ‖ ^ 2‖ₑ)
      fun j ↦ ((hP_meas j).norm.pow 2).eNorm]
    refine (lintegral_mono_ae (hP_ae.mono fun _ hξ ↦ ?_)).trans_lt houter_int.2
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hξ.2.1]
    exact le_of_eq (tsum_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
  have houter_summable : Summable (fun j : ℤ ↦ ∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) := by
    have heq : ∀ j : ℤ, ENNReal.ofReal (∫ ξ in Set.Ico (0 : ℝ) 1, ‖P j ξ‖ ^ 2 ∂volume) =
        ∫⁻ ξ in Set.Ico (0 : ℝ) 1, ‖‖P j ξ‖ ^ 2‖ₑ ∂volume := fun j ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hP_memLp j).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact (ENNReal.summable_toReal (by simpa only [heq] using hlint_fin.ne)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_prod : Summable (fun jm : ℤ × ℤ ↦
      ‖⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun j ↦ (hrow j).summable,
      by simpa only [fun j ↦ (hrow j).tsum_eq] using houter_summable⟩
  have htsum_eq : ∑' jm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg.memLp_two.toLp h) a 1 jm, f⟫_ℂ‖ ^ 2 =
      ∫ ξ in Set.Ico (0 : ℝ) 1, ∑' j : ℤ, ‖P j ξ‖ ^ 2 ∂volume := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow _).tsum_eq]
    exact (integral_tsum (fun j ↦ (hP_meas j).norm.pow 2) hlint_fin.ne).symm
  refine ⟨hsum_prod, ?_⟩
  rw [htsum_eq, ← hfib_int]
  exact (integral_mono_ae houter_int (hfib_int_able.const_mul M)
    (hP_ae.mono fun _ hξ ↦ hξ.2.2)).trans_eq (integral_const_mul _ _)

/-- **Quantitative Wiener Bessel Bound (`Lemma 2.1` / Gröchenig Corollary 6.2.3)**: for every
`α, β > 0` there exists `c = c(α, β) > 0` such that for all `G ∈ W` and all `f ∈ L²(ℝ)`,
`∑' (n, m) : ℤ × ℤ, ‖⟪G_{n,m}, f⟫‖ ^ 2 ≤ c * ‖f‖ ^ 2 * ‖G‖_W ^ 2`. -/
theorem wiener_bessel_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : ℝ → ℂ), MemWienerAlgebra G →
      ∀ (hG : MemLp G 2 volume) (f : Lp ℂ 2 (volume : Measure ℝ)),
        Summable (fun nm : ℤ × ℤ ↦ ‖⟪Gabor.gaborSystemLp (hG.toLp G) α β nm, f⟫_ℂ‖ ^ 2) ∧
        (∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hG.toLp G) α β nm, f⟫_ℂ‖ ^ 2) ≤
          c * ‖f‖ ^ 2 * wienerNorm G ^ 2 := by
  let c : ℝ := 4 * β⁻¹ * ((⌊(α * β)⁻¹⌋₊ : ℝ) + 4) * ((⌊β⌋₊ : ℝ) + 4) ^ 2
  refine ⟨c, by positivity, fun G hG_mem hG_lp f ↦ ?_⟩
  obtain ⟨G', hae, hG', hdom⟩ := hG_mem.exists_ae_eq_memWienerShiftSpace
  have hlp_eq : hG_lp.toLp G = hG'.memLp_two.toLp G' := Lp.ext (by
    filter_upwards [hG_lp.coeFn_toLp, hG'.memLp_two.coeFn_toLp, hae] with x h1 h2 h3
    rw [h1, h2, h3])
  rw [hlp_eq]
  let w : ℤ → ℝ := fun k ↦ (wienerBlock G k).toReal
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hwsum : Summable w := hG_mem.summable_wienerBlock_toReal
  have hW_eq : ∑' m : ℤ, w m = wienerNorm G := hG_mem.wienerNorm_eq_tsum.symm
  let Gb : ℝ → ℂ := fun x ↦ G' (x / β)
  have hGb : Gabor.MemWienerShiftSpace Gb := hG'.comp_div hβ.ne'
  let Ib : ℤ → Finset ℤ := fun k ↦ Finset.Icc ⌊β⁻¹ * (k : ℝ)⌋ ⌊β⁻¹ * ((k : ℝ) + 1)⌋
  let wb : ℤ → ℝ := fun k ↦ ∑ m ∈ Ib k, w m
  let Nb : ℕ := ⌊β⁻¹⁻¹⌋₊ + 4
  have hcard : ∀ (s : Finset ℤ) (m : ℤ), (s.filter fun k ↦ m ∈ Ib k).card ≤ Nb := fun s m ↦ by
    let lo : ℤ := ⌊((m : ℝ) - β⁻¹) / β⁻¹⌋
    let hi : ℤ := ⌈((m : ℝ) + 1) / β⁻¹⌉
    have hsub : (s.filter fun k ↦ m ∈ Ib k) ⊆ Finset.Icc lo hi := fun k hk ↦ by
      simp only [Finset.mem_filter, Ib, Finset.mem_Icc] at hk
      have h1' : β⁻¹ * (k : ℝ) - 1 < m :=
        (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hk.2.1)
      have h2' : (m : ℝ) ≤ β⁻¹ * ((k : ℝ) + 1) :=
        (by exact_mod_cast hk.2.2 : (m : ℝ) ≤ ⌊β⁻¹ * ((k : ℝ) + 1)⌋).trans (Int.floor_le _)
      have hβinv : 0 < β⁻¹ := inv_pos.mpr hβ
      exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ hβinv]; nlinarith),
        Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ hβinv]; nlinarith)⟩
    refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Icc]
    have hsimp : ((m : ℝ) + 1) / β⁻¹ - ((m : ℝ) - β⁻¹) / β⁻¹ = β⁻¹⁻¹ + 1 := by
      field_simp [(inv_ne_zero hβ.ne')]; ring
    have hlt : hi + 1 - lo < (Nb : ℤ) + 1 := by
      exact_mod_cast (show ((hi + 1 - lo : ℤ) : ℝ) < ((Nb + 1 : ℕ) : ℝ) by
        simp only [Nb]; push_cast; linarith [Int.ceil_lt_add_one (((m : ℝ) + 1) / β⁻¹),
          Int.sub_one_lt_floor (((m : ℝ) - β⁻¹) / β⁻¹), Nat.lt_floor_add_one β⁻¹⁻¹])
    omega
  have hwb0 : ∀ k, 0 ≤ wb k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ hw0 _
  have hwbfin : ∀ s : Finset ℤ, ∑ k ∈ s, wb k ≤ (Nb : ℝ) * ∑' m : ℤ, w m := fun s ↦ by
    calc ∑ k ∈ s, ∑ m ∈ Ib k, w m
        = ∑ k ∈ s, ∑ m ∈ s.biUnion Ib, if m ∈ Ib k then w m else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem Ib hk)]
      _ = ∑ m ∈ s.biUnion Ib, ∑ k ∈ s, if m ∈ Ib k then w m else 0 := Finset.sum_comm
      _ = ∑ m ∈ s.biUnion Ib, ((s.filter fun k ↦ m ∈ Ib k).card : ℝ) * w m :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ s.biUnion Ib, (Nb : ℝ) * w m := Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard s m) (hw0 m)
      _ = (Nb : ℝ) * ∑ m ∈ s.biUnion Ib, w m := (Finset.mul_sum _ _ _).symm
      _ ≤ (Nb : ℝ) * ∑' m : ℤ, w m := mul_le_mul_of_nonneg_left
          (hwsum.sum_le_tsum _ fun m _ ↦ hw0 m) (Nat.cast_nonneg Nb)
  have hwbsum : Summable wb := summable_of_sum_le hwb0 hwbfin
  have hdom_b : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖Gb (x + k)‖ ≤ wb k := fun k x hx ↦ by
    dsimp only [Gb]
    rw [div_eq_inv_mul]
    let m : ℤ := ⌊β⁻¹ * (x + (k : ℝ))⌋
    have hm : m ∈ Ib k := Finset.mem_Icc.mpr
      ⟨Int.floor_mono (by nlinarith [hx.1, inv_pos.mpr hβ]),
        Int.floor_mono (by nlinarith [hx.2, inv_pos.mpr hβ])⟩
    have hgm : ‖G' (β⁻¹ * (x + (k : ℝ)))‖ ≤ w m := by
      simpa only [sub_add_cancel] using hdom m (β⁻¹ * (x + (k : ℝ)) - m) (sub_floor_mem_Ico' _)
    exact hgm.trans (Finset.single_le_sum (fun j _ ↦ hw0 j) hm)
  obtain ⟨hsum1, hbound1⟩ := quantitative_gabor_bessel_one hGb hwb0 hwbsum hdom_b
    (mul_pos hα hβ) (Lp.dilateLinearIsometryEquiv ℝ ℂ β⁻¹ (inv_ne_zero hβ.ne') f)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  let s : ℂ := ((|β⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ β⁻¹ (inv_ne_zero hβ.ne')
  have hdil : D (hG'.memLp_two.toLp G') = s • hGb.memLp_two.toLp Gb := Lp.ext (by
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv β⁻¹ (inv_ne_zero hβ.ne')
        (hG'.memLp_two.toLp G'),
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')).ae_eq_comp
        hG'.memLp_two.coeFn_toLp,
      Lp.coeFn_smul s (hGb.memLp_two.toLp Gb),
      hGb.memLp_two.coeFn_toLp] with x h1 h2 h3 h4
    simp only [D, Gb, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin, s,
      inv_mul_eq_div] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4])
  have hterm_eq : ∀ km : ℤ × ℤ,
      ‖⟪Gabor.gaborSystemLp (hG'.memLp_two.toLp G') α β km, f⟫_ℂ‖ ^ 2 =
        β⁻¹ * ‖⟪Gabor.gaborSystemLp (hGb.memLp_two.toLp Gb) (α * β) 1 km, D f⟫_ℂ‖ ^ 2 := by
    rintro ⟨k, m⟩
    have hsnorm : ‖s‖ ^ 2 = β⁻¹ := by
      dsimp only [s]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), abs_of_pos (inv_pos.mpr hβ)]
      norm_num
    rw [← D.inner_map_map, show D (Gabor.gaborSystemLp (hG'.memLp_two.toLp G') α β (k, m)) =
        s • Gabor.gaborSystemLp (hGb.memLp_two.toLp Gb) (α * β) 1 (k, m) by
      simp only [Gabor.gaborSystemLp_apply, D,
        Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero hβ.ne'), hdil, map_smul]
      rw [show α * (k : ℝ) / β⁻¹ = α * β * (k : ℝ) by field_simp [hβ.ne'],
        show β⁻¹ * (β * (m : ℝ)) = 1 * (m : ℝ) by field_simp [hβ.ne']],
      inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, hsnorm]
  simp_rw [hterm_eq]
  refine ⟨hsum1.mul_left β⁻¹, ?_⟩
  rw [tsum_mul_left]
  have hwb_le : ∑' m : ℤ, wb m ≤ ((⌊β⌋₊ : ℝ) + 4) * wienerNorm G := by
    have h1 := hwbsum.tsum_le_of_sum_le hwbfin
    have hNb : (Nb : ℝ) = (⌊β⌋₊ : ℝ) + 4 := by
      dsimp only [Nb]; rw [inv_inv]; push_cast; rfl
    rw [hW_eq, hNb] at h1
    exact h1
  calc β⁻¹ * ∑' km : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hGb.memLp_two.toLp Gb) (α * β) 1 km, D f⟫_ℂ‖ ^ 2
      ≤ β⁻¹ * ((((⌊(α * β)⁻¹⌋₊ : ℝ) + 4) * (2 * ∑' m : ℤ, wb m) ^ 2) * ‖D f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound1 (inv_nonneg.mpr hβ.le)
    _ ≤ β⁻¹ * ((((⌊(α * β)⁻¹⌋₊ : ℝ) + 4) * (2 * (((⌊β⌋₊ : ℝ) + 4) * wienerNorm G)) ^ 2) *
          ‖f‖ ^ 2) := by
        rw [D.norm_map]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hwb_le zero_le_two) 2)
            (by positivity)) (sq_nonneg _)) (inv_nonneg.mpr hβ.le)
    _ ≤ c * ‖f‖ ^ 2 * wienerNorm G ^ 2 := by
        dsimp only [c]; ring_nf; rfl

end Papers.arxiv_2404_00585
