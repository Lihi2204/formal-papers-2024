module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.SchurAlgebra

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Inverse-Closedness and Spectral Invariance of Schur Algebras for arXiv:2407.16416

Formalization of the second half of Section 3 (`\label{thm47}`,
repaired `\label{lemma9}`, and `\label{Schurspectraltheorem}`) of Köhldorfer and Balazs,
*Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416`), proved purely
under standard Lean axioms.

## Main declarations

* `SchurMatrix.barnes_spectralRadius_polyWeight_eq_unweighted`,
  `SchurMatrix.barnes_polyWeight_isWienerPair`,
  `SchurMatrix.barnes_polyWeight_isSymmetricStarAlgebra`: vector-valued Barnes' lemma for
  polynomial weights `(1 + ‖x‖)^δ` with `δ ∈ (0, 1]`.
* `SchurMatrix.toApproxSchur`, `SchurMatrix.approx_properties`,
  `SchurMatrix.spectralRadius_approx_eq`: decreasing sequence of admissible approximating weights
  and norm-equivalence spectral-radius preservation.
* `SchurMatrix.tendsto_norm_approx_schur_unweighted`: repaired norm-convergence lemma
  `‖A‖_{S_{ν_n}^1} → ‖A‖_{S^1}`.
* `SchurMatrix.schur_spectralRadius_eq`, `SchurMatrix.schur_isWienerPair`,
  `SchurMatrix.schur_isSymmetricStarAlgebra`: main Schur spectral-invariance and Wiener-pair
  theorem for admissible weights with weak polynomial growth.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

namespace SchurMatrix

section HelperLemmas

private lemma tendsto_rpow_inv_nhds_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 := ((Real.continuousAt_const_rpow (a := c) (b := (0 : ℝ)) hc.ne').tendsto.comp h0)
  simpa only [Function.comp_def, Real.rpow_zero] using h1

private lemma tendsto_const_rpow_inv_succ {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ c ^ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_rpow_inv_nhds_one hc).comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun n ↦ by push_cast; rw [one_div]

private lemma tendsto_rpow_div_succ {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ r ^ ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 r) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h1 := (Real.continuousAt_const_rpow (a := r) (b := (1 : ℝ)) hr.ne').tendsto.comp hdiv
  simpa only [Function.comp_def, Real.rpow_one] using h1

private lemma rpow_add3_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (a + b + c) ^ p ≤ a ^ p + b ^ p + c ^ p := by
  have h1 := Real.rpow_add_le_add_rpow (add_nonneg ha hb) hc hp0 hp1
  have h2 := Real.rpow_add_le_add_rpow ha hb hp0 hp1
  linarith

private lemma unit_vec_approx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (T : H →L[ℂ] H) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : H, ‖v‖ = 1 ∧ ‖T‖ ^ 2 - ε < ‖T v‖ ^ 2 := by
  rcases (norm_nonneg T).eq_or_lt with h0 | hpos
  · obtain ⟨w, hw⟩ := exists_ne (0 : H)
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [← h0, sq, zero_mul, zero_sub]
      exact lt_of_lt_of_le (neg_lt_zero.mpr hε) (sq_nonneg _)
  · obtain ⟨y, hy⟩ :=
      exists_between (max_lt (by linarith : ‖T‖ ^ 2 - ε < ‖T‖ ^ 2) (sq_pos_of_pos hpos))
    set r := Real.sqrt y
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg y
    have hy_pos : 0 < y := (le_max_right _ _).trans_lt hy.1
    have hr_sq : r ^ 2 = y := Real.sq_sqrt hy_pos.le
    have hr_lt : r < ‖T‖ := by
      rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_lt_sqrt hy_pos.le hy.2
    have hnot : ¬ ∀ w : H, ‖T w‖ ≤ r * ‖w‖ := fun hle ↦
      hr_lt.not_ge (ContinuousLinearMap.opNorm_le_bound T hr_nn hle)
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    have hw0 : w ≠ 0 := by
      rintro rfl; simp only [map_zero, norm_zero, mul_zero] at hw; exact hw.false
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm),
        inv_mul_cancel₀ hwnorm.ne']
    · have h1 : r < ‖T (((‖w‖⁻¹ : ℝ) : ℂ) • w)‖ := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hwnorm)]
        exact (lt_inv_mul_iff₀ hwnorm).mpr (by simpa [mul_comm] using hw)
      have h2 : y < ‖T (((‖w‖⁻¹ : ℝ) : ℂ) • w)‖ ^ 2 := by
        rw [← hr_sq]; exact pow_lt_pow_left₀ h1 hr_nn (by norm_num)
      exact ((le_max_left _ _).trans_lt hy.1).trans h2

private lemma clm_norm_pow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  rcases n with _ | k
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T (Nat.succ_pos k)

private lemma norm_unweightedSchur_eq_col_iSup {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H)
    (hU : IsSelfAdjoint U) :
    ‖U‖ = ⨆ l : X, ∑' k : X, ‖U k l‖ := by
  have hrc : schurRowENorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X U.toMatrix =
      schurColENorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X U.toMatrix :=
    schurRowENorm_eq_schurColENorm_of_isSelfAdjoint hU
  have heq : ENNReal.ofReal ‖U‖ =
      ⨆ l : X, ∑' k : X, ENNReal.ofReal ‖U k l‖ := by
    rw [ofReal_norm_eq_schurENorm, schurENorm_def, hrc, max_self, schurColENorm_one]
    exact iSup_congr fun l ↦ tsum_congr fun k ↦ by simp only [one_mul, toMatrix_apply]
  have hbdd : BddAbove (Set.range fun l : X ↦ ∑' k : X, ‖U k l‖) := by
    refine ⟨‖U‖, ?_⟩; rintro _ ⟨l, rfl⟩
    simpa only [one_mul] using tsum_col_norm_le_of_one U l
  have hiSup_nn : 0 ≤ ⨆ l : X, ∑' k : X, ‖U k l‖ :=
    Real.iSup_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg U) hiSup_nn).mp ?_
  rw [heq]
  by_cases hX : Nonempty X
  · have hsum_eq (l : X) :
        (∑' k : X, ENNReal.ofReal ‖U k l‖) = ENNReal.ofReal (∑' k : X, ‖U k l‖) := by
      have hs : Summable fun k : X ↦ ‖U k l‖ := by
        simpa only [one_mul] using summable_col_norm_of_one U l
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs).symm
    simp_rw [hsum_eq]
    refine le_antisymm (iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd l)) ?_
    set S : ℝ≥0∞ := ⨆ m : X, ENNReal.ofReal (∑' k : X, ‖U k m‖)
    have htop : S ≤ ENNReal.ofReal ‖U‖ := by
      refine iSup_le fun m ↦ ?_
      rw [heq]
      have hm : ENNReal.ofReal (∑' k : X, ‖U k m‖) = ∑' k : X, ENNReal.ofReal ‖U k m‖ :=
        (hsum_eq m).symm
      rw [hm]
      exact le_iSup (fun l : X ↦ ∑' k : X, ENNReal.ofReal ‖U k l‖) m
    have hne : S ≠ ⊤ := (htop.trans_lt ENNReal.ofReal_lt_top).ne
    have hle : (⨆ l : X, ∑' k : X, ‖U k l‖) ≤ S.toReal := Real.iSup_le (fun l ↦ by
      have hpt : ENNReal.ofReal (∑' k : X, ‖U k l‖) ≤ S :=
        le_iSup (fun m : X ↦ ENNReal.ofReal (∑' k : X, ‖U k m‖)) l
      simpa only [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)] using
        ENNReal.toReal_mono hne hpt) ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le
  · rw [not_nonempty_iff] at hX; simp

end HelperLemmas

/-! ### Vector-Valued Barnes' Lemma -/

section BarnesLemma

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_toUnweightedSchur {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)] (h1 : ∀ x, 1 ≤ ν x)
    {A : SchurMatrix ν 1 X H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (toUnweightedSchur h1 A) := by
  rw [isSelfAdjoint_iff]
  refine ext fun k l ↦ ?_
  have hst := congrArg (fun M : SchurMatrix ν 1 X H ↦ M k l) hA.star_eq
  simpa only [star_apply, toUnweightedSchur_apply] using hst

private lemma barnes_closedBall_finset (hX : WeightSpace.IsRelativelySeparated X)
    (l : X) {R : ℝ} :
    ∃ s : Finset X, ∀ k : X, k ∈ s ↔ ‖k.1 - l.1‖ ≤ R := by
  classical
  have hfin : {k : X | ‖k.1 - l.1‖ ≤ R}.Finite := by
    have hsub : Subtype.val '' {k : X | ‖k.1 - l.1‖ ≤ R} ⊆
        X ∩ Metric.closedBall l.1 R := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k.2, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
    exact ((hX.finite_inter_closedBall l.1 R).subset hsub).of_finite_image
      Subtype.val_injective.injOn
  exact ⟨hfin.toFinset, fun k ↦ by rw [Set.Finite.mem_toFinset]; rfl⟩

private lemma barnes_closedBall_card_bound (hX : WeightSpace.IsRelativelySeparated X) :
    ∃ C₁ > 0, ∀ (n : ℕ) (l : X) (s : Finset X),
      (∀ k ∈ s, ‖k.1 - l.1‖ ≤ (2 : ℝ) ^ n) →
      (s.card : ℝ) ≤ C₁ * (2 : ℝ) ^ (n * d) := by
  classical
  obtain ⟨C₀, hC₀, hball⟩ := hX.ncard_inter_closedBall_le
  refine ⟨C₀ * (2 : ℝ) ^ d, by positivity, fun n l s hs ↦ ?_⟩
  have hsub : Subtype.val '' (s : Set X) ⊆ X ∩ Metric.closedBall l.1 ((2 : ℝ) ^ n) := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k.2, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs k hk)⟩
  have hcard : s.card = (Subtype.val '' (s : Set X)).ncard := by
    rw [← Set.ncard_coe_finset s, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  have hncard_le : (s.card : ℝ) ≤ ((X ∩ Metric.closedBall l.1 ((2 : ℝ) ^ n)).ncard : ℝ) := by
    exact_mod_cast hcard ▸ Set.ncard_le_ncard hsub (hX.finite_inter_closedBall l.1 ((2 : ℝ) ^ n))
  have hpow : (1 + (2 : ℝ) ^ n) ^ d ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (n * d) := by
    have h12 : 1 + (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ n := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    calc (1 + (2 : ℝ) ^ n) ^ d ≤ (2 * (2 : ℝ) ^ n) ^ d :=
          pow_le_pow_left₀ (by positivity) h12 d
      _ = (2 : ℝ) ^ d * (2 : ℝ) ^ (n * d) := by
          rw [mul_pow, ← pow_mul, mul_comm n d]
  have hball_n := hball l.1 ((2 : ℝ) ^ n) (by positivity)
  calc (s.card : ℝ) ≤ ((X ∩ Metric.closedBall l.1 ((2 : ℝ) ^ n)).ncard : ℝ) := hncard_le
    _ ≤ C₀ * (1 + (2 : ℝ) ^ n) ^ d := hball_n
    _ ≤ C₀ * ((2 : ℝ) ^ d * (2 : ℝ) ^ (n * d)) := mul_le_mul_of_nonneg_left hpow hC₀.le
    _ = C₀ * (2 : ℝ) ^ d * (2 : ℝ) ^ (n * d) := by ring

private lemma tsum_split_finset_le {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (s : Finset ι) {A B : ℝ}
    (hA : ∑ i ∈ s, f i ≤ A) (hB : ∑' i : ↑(s : Set ι)ᶜ, f i ≤ B) :
    ∑' i : ι, f i ≤ A + B := by
  have heq := hf.sum_add_tsum_compl (s := s)
  linarith [heq]

private lemma norm_toOp_pos_of_ne_zero {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    {A : SchurMatrix ν 1 X H} (hA : A ≠ 0) :
    0 < ‖(toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hA (toOpStarAlgHom_injective ?_)
  simpa only [map_zero] using h0

omit [CompleteSpace H] in
private lemma colVec_from_toSchurTwo
    (U : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H)
    (l : X) (v : H) :
    ∃ (g : HilbertSeq X H), (∀ m : X, g m = U m l v) ∧ ‖g‖ ≤ ‖toSchurTwo U‖ * ‖v‖ := by
  obtain ⟨hmem, hnorm_vec⟩ := colVec_memℓp_two_and_norm_le (toSchurTwo U) l v
  have hmemU : Memℓp (fun m : X ↦ U m l v) 2 := by
    simpa only [toSchurTwo_apply] using hmem
  let g : HilbertSeq X H := ⟨fun m ↦ U m l v, hmemU⟩
  have heq : g = ⟨fun m ↦ toSchurTwo U m l v, hmem⟩ :=
    lp.ext (funext fun m ↦ by dsimp only [g]; rw [toSchurTwo_apply])
  exact ⟨g, fun _ ↦ rfl, heq ▸ hnorm_vec⟩

private lemma pow_succ_entry_apply
    (U : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H)
    (T : BoundedHilbertSeqOp X H) (hT : toOpAlgHom (fun _ ↦ le_rfl) U = T)
    (n : ℕ) (j l : X) (v : H) (g : HilbertSeq X H) (hg : ∀ m : X, g m = U m l v) :
    (U ^ (n + 1)) j l v = (T ^ n) g j := by
  have hpow : toOpAlgHom (fun _ ↦ le_rfl) (U ^ n) = T ^ n := by rw [map_pow, hT]
  have hs := summable_mul_entry (U ^ n) U j l
  have hsmul := hs.hasSum.map (ContinuousLinearMap.apply ℂ H v)
    (ContinuousLinearMap.apply ℂ H v).continuous
  have hev : (∑' m : X, ((U ^ n) j m ∘L U m l)) v = ∑' m : X, (U ^ n) j m (U m l v) :=
    hsmul.tsum_eq.symm
  have hop : HasSum (fun m : X ↦ (U ^ n) j m (g m)) (((T ^ n) g) j) := by
    have hhas := InnerProductSpace.hasSum_opMatrix_apply (T ^ n) g j
    refine hhas.congr_fun fun m ↦ ?_
    rw [← hpow, toOpAlgHom_apply, opMatrix_toOpCLM_apply]
  calc (U ^ (n + 1)) j l v = ((U ^ n * U) j l) v := by rw [pow_succ]
    _ = (∑' m : X, ((U ^ n) j m ∘L U m l)) v := by rw [mul_apply]
    _ = ∑' m : X, (U ^ n) j m (U m l v) := hev
    _ = ∑' m : X, (U ^ n) j m (g m) := tsum_congr fun m ↦ by rw [hg m]
    _ = ((T ^ n) g) j := hop.tsum_eq

private lemma tsum_col_sq_A_pow_mul_le
    (U : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H)
    (T : BoundedHilbertSeqOp X H) (hT : toOpAlgHom (fun _ ↦ le_rfl) U = T)
    (n : ℕ) (l : X) (v : H) (hv : ‖v‖ = 1) :
    ∑' j : X, ‖(U ^ (n + 1)) j l v‖ ^ 2 ≤ ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2 := by
  obtain ⟨g, hg, hgnorm⟩ := colVec_from_toSchurTwo U l v
  rw [hv, mul_one] at hgnorm
  have htsum_eq : ∑' j : X, ‖(U ^ (n + 1)) j l v‖ ^ 2 = ‖(T ^ n) g‖ ^ 2 := by
    simp_rw [pow_succ_entry_apply U T hT n _ l v g hg]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (E := fun _ : X ↦ H) hp ((T ^ n) g)).symm
  rw [htsum_eq]
  have h1 : ‖(T ^ n) g‖ ≤ ‖T‖ ^ n * ‖toSchurTwo U‖ :=
    ((T ^ n).le_opNorm g).trans
      (mul_le_mul (clm_norm_pow_le T n) hgnorm (norm_nonneg g) (by positivity))
  calc ‖(T ^ n) g‖ ^ 2 ≤ (‖T‖ ^ n * ‖toSchurTwo U‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2]

private lemma polyWeight_one_le (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x :=
  (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d)) hδ).one_le x

private lemma barnes_pow_succ_unweighted_norm_le
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    [Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    (A : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H)
    (hA_sa : IsSelfAdjoint A) (hA_ne : A ≠ 0) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ n : ℕ,
      let U := toUnweightedSchur (polyWeight_one_le d hδ.1.le) A
      let T := (toOpStarAlgHom (d := d)
        (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A
      ‖U ^ (n + 1)‖ ≤
        (C₁ * C₂) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n * d : ℕ) * (1 / 2 : ℝ)) * ‖T‖ ^ n +
        C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖ +
        (2 : ℝ) ^ (-(n : ℝ) * δ) * ‖A ^ (n + 1)‖ := by
  set U := toUnweightedSchur (X := X) (H := H) (polyWeight_one_le d hδ.1.le) A
  set T := (toOpStarAlgHom (d := d)
    (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A
  have hT_pos : 0 < ‖T‖ := norm_toOp_pos_of_ne_zero hA_ne
  have hT_eq : toOpAlgHom (fun _ ↦ le_rfl) U = T := by
    apply InnerProductSpace.eq_of_opMatrix_eq
    funext k l
    rw [toOpAlgHom_apply, opMatrix_toOpCLM_apply]
    change U k l = InnerProductSpace.opMatrix ((toOpStarAlgHom (d := d)
      (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A) k l
    rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
    exact toUnweightedSchur_apply (polyWeight_one_le d hδ.1.le) A k l
  obtain ⟨C₁, hC₁, hcard_bd⟩ := barnes_closedBall_card_bound hX
  obtain ⟨C₂, hC₂, hsep_bd⟩ := hX.exists_tsum_one_add_norm_rpow_neg_le
    (s := (d : ℝ) + 1) (by linarith)
  refine ⟨C₁, hC₁, C₂, hC₂, fun n ↦ ?_⟩
  change ‖U ^ (n + 1)‖ ≤ _
  have hU_sa : IsSelfAdjoint (U ^ (n + 1)) :=
    (isSelfAdjoint_toUnweightedSchur (polyWeight_one_le d hδ.1.le) hA_sa).pow (n + 1)
  rw [norm_unweightedSchur_eq_col_iSup (U ^ (n + 1)) hU_sa]
  refine Real.iSup_le (fun l ↦ ?_) (by positivity)
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hzero : (∑' k : X, ‖(U ^ (n + 1)) k l‖) = 0 := by
      simp only [Subsingleton.elim ((U ^ (n + 1)) _ l) 0, norm_zero, tsum_zero]
    rw [hzero]; positivity
  · obtain ⟨s, hs_iff⟩ := barnes_closedBall_finset hX l (R := (2 : ℝ) ^ n)
    have hcard_s : (s.card : ℝ) ≤ C₁ * (2 : ℝ) ^ (n * d) :=
      hcard_bd n l s fun k hk ↦ (hs_iff k).mp hk
    have hs_col : Summable fun k : X ↦ ‖(U ^ (n + 1)) k l‖ := by
      simpa only [one_mul] using summable_col_norm_of_one (U ^ (n + 1)) l
    have hhead : ∑ k ∈ s, ‖(U ^ (n + 1)) k l‖ ≤
        (C₁ * C₂) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n * d : ℕ) * (1 / 2 : ℝ)) * ‖T‖ ^ n +
        C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun k : X ↦ ‖(U ^ (n + 1)) k l‖) (fun _ : X ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
      have heps (k : X) :
          0 < ‖T‖ ^ (2 * n) * (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) := by positivity
      have hvec : ∀ k : X, ∃ f : H, ‖f‖ = 1 ∧
          ‖(U ^ (n + 1)) k l‖ ^ 2 -
            ‖T‖ ^ (2 * n) * (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) <
            ‖(U ^ (n + 1)) k l f‖ ^ 2 :=
        fun k ↦ unit_vec_approx ((U ^ (n + 1)) k l) (heps k)
      choose f hf_norm hf_lt using hvec
      have hsq_pt (k : X) : ‖(U ^ (n + 1)) k l‖ ^ 2 ≤
          ‖T‖ ^ (2 * n) * (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) +
            ‖(U ^ (n + 1)) k l (f k)‖ ^ 2 := by
        linarith [hf_lt k]
      have hcol_bound (k : X) : ‖(U ^ (n + 1)) k l (f k)‖ ^ 2 ≤
          ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2 := by
        obtain ⟨gk, hgk_eq, _⟩ := colVec_from_toSchurTwo U l (f k)
        have hsj : Summable fun j : X ↦ ‖(U ^ (n + 1)) j l (f k)‖ ^ 2 := by
          have hcoord_s : Summable fun j : X ↦ ‖((T ^ n) gk) j‖ ^ 2 := by
            simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
              (lp.memℓp _).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          exact hcoord_s.congr fun j ↦ by
            rw [pow_succ_entry_apply U T hT_eq n j l (f k) gk hgk_eq]
        have hle_j : ‖(U ^ (n + 1)) k l (f k)‖ ^ 2 ≤
            ∑' j : X, ‖(U ^ (n + 1)) j l (f k)‖ ^ 2 :=
          hsj.le_tsum k fun _ _ ↦ sq_nonneg _
        exact hle_j.trans (tsum_col_sq_A_pow_mul_le U T hT_eq n l (f k) (hf_norm k))
      have hsep_sum : ∑ k ∈ s, (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) ≤ C₂ := by
        have hsumm_sep := hX.summable_one_add_norm_rpow_neg
          (s := (d : ℝ) + 1) (by linarith) 0
        have hs0 := hsumm_sep.sum_le_tsum s fun k _ ↦
          Real.rpow_nonneg (by linarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin d)) - k.1)]) _
        have h0 : ∑' k : X, (1 + ‖(0 : EuclideanSpace ℝ (Fin d)) - k.1‖) ^ (-((d : ℝ) + 1)) ≤
            C₂ := hsep_bd 0
        simp only [zero_sub, norm_neg] at hs0 h0
        exact hs0.trans h0
      have hsum_sq : ∑ k ∈ s, ‖(U ^ (n + 1)) k l‖ ^ 2 ≤
          C₂ * ‖T‖ ^ (2 * n) + C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2 := by
        calc ∑ k ∈ s, ‖(U ^ (n + 1)) k l‖ ^ 2
            ≤ ∑ k ∈ s, (‖T‖ ^ (2 * n) * (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) +
                ‖(U ^ (n + 1)) k l (f k)‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hsq_pt k
          _ = ‖T‖ ^ (2 * n) * ∑ k ∈ s, (1 + ‖k.1‖) ^ (-((d : ℝ) + 1)) +
                ∑ k ∈ s, ‖(U ^ (n + 1)) k l (f k)‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ ‖T‖ ^ (2 * n) * C₂ + ∑ _ ∈ s, (‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hsep_sum (by positivity))
                (Finset.sum_le_sum fun k _ ↦ hcol_bound k)
          _ = C₂ * ‖T‖ ^ (2 * n) + (s.card : ℝ) * (‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ C₂ * ‖T‖ ^ (2 * n) +
                (C₁ * (2 : ℝ) ^ (n * d)) * (‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2) := by
              gcongr
          _ = C₂ * ‖T‖ ^ (2 * n) +
                C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2 := by ring
      have hsq_prod : (∑ k ∈ s, ‖(U ^ (n + 1)) k l‖) ^ 2 ≤
          (C₁ * C₂ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) +
            (C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖) ^ 2) := by
        calc (∑ k ∈ s, ‖(U ^ (n + 1)) k l‖) ^ 2
            ≤ (∑ k ∈ s, ‖(U ^ (n + 1)) k l‖ ^ 2) * (s.card : ℝ) := hcs
          _ ≤ (C₂ * ‖T‖ ^ (2 * n) +
                C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) * ‖toSchurTwo U‖ ^ 2) *
                (C₁ * (2 : ℝ) ^ (n * d)) :=
              mul_le_mul hsum_sq hcard_s (Nat.cast_nonneg _) (by positivity)
          _ = C₁ * C₂ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) +
                (C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖) ^ 2 := by
              have h2n : ‖T‖ ^ (2 * n) = (‖T‖ ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]
              rw [h2n]; ring
      have hrhs_sqrt : (∑ k ∈ s, ‖(U ^ (n + 1)) k l‖) ≤
          (C₁ * C₂ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n) +
            (C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖) ^ 2) ^ (1 / 2 : ℝ) := by
        have := Real.rpow_le_rpow (sq_nonneg _) hsq_prod (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      refine hrhs_sqrt.trans ((Real.rpow_add_le_add_rpow (by positivity) (sq_nonneg _)
        (by norm_num) (by norm_num)).trans ?_)
      have ht1 : (C₁ * C₂ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ (2 * n)) ^ (1 / 2 : ℝ) =
          (C₁ * C₂) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n * d : ℕ) * (1 / 2 : ℝ)) * ‖T‖ ^ n := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (n * d), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ‖T‖ (2 * n), ← Real.rpow_mul (norm_nonneg T),
          show ((2 * n : ℕ) : ℝ) * (1 / 2 : ℝ) = n by push_cast; ring,
          Real.rpow_natCast, mul_assoc]
      have ht2 : ((C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖) ^ 2) ^ (1 / 2 : ℝ) =
          C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [ht1, ht2]
    have htail : ∑' k : ↑(s : Set X)ᶜ, ‖(U ^ (n + 1)) k.1 l‖ ≤
        (2 : ℝ) ^ (-(n : ℝ) * δ) * ‖A ^ (n + 1)‖ := by
      have hcomp_summ : Summable fun k : ↑(s : Set X)ᶜ ↦ ‖(U ^ (n + 1)) k.1 l‖ :=
        hs_col.comp_injective Subtype.val_injective
      have hcomp_wt : Summable fun k : ↑(s : Set X)ᶜ ↦
          WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) *
            ‖(A ^ (n + 1)) k.1 l‖ :=
        (summable_col_norm_of_one (A ^ (n + 1)) l).comp_injective Subtype.val_injective
      have hterm (k : ↑(s : Set X)ᶜ) :
          ‖(U ^ (n + 1)) k.1 l‖ ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) *
            (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) *
              ‖(A ^ (n + 1)) k.1 l‖) := by
        have hnot : (2 : ℝ) ^ n < ‖k.1.1 - l.1‖ := by
          by_contra hle; push Not at hle
          exact k.2 ((hs_iff k.1).mpr hle)
        have h2d : (2 : ℝ) ^ ((n : ℝ) * δ) ≤
            WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) := by
          rw [WeightSpace.polyWeight_apply, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hδ.1.le
        have hinv : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) *
            WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) := by
          rw [neg_mul, Real.rpow_neg (by norm_num), one_le_inv_mul₀ (by positivity)]
          exact h2d
        have hUeq : (U ^ (n + 1)) k.1 l = (A ^ (n + 1)) k.1 l := by
          have hpow : U ^ (n + 1) = toUnweightedSchur (polyWeight_one_le d hδ.1.le) (A ^ (n + 1)) :=
            (map_pow (toUnweightedSchur (polyWeight_one_le d hδ.1.le)) A (n + 1)).symm
          rw [hpow, toUnweightedSchur_apply]
        rw [hUeq, ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) hinv
      calc ∑' k : ↑(s : Set X)ᶜ, ‖(U ^ (n + 1)) k.1 l‖
          ≤ ∑' k : ↑(s : Set X)ᶜ, (2 : ℝ) ^ (-(n : ℝ) * δ) *
              (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) *
                ‖(A ^ (n + 1)) k.1 l‖) := hcomp_summ.tsum_le_tsum hterm (hcomp_wt.mul_left _)
        _ = (2 : ℝ) ^ (-(n : ℝ) * δ) * ∑' k : ↑(s : Set X)ᶜ,
              (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1.1 - l.1) *
                ‖(A ^ (n + 1)) k.1 l‖) := tsum_mul_left
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) * ∑' k : X,
              (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (k.1 - l.1) *
                ‖(A ^ (n + 1)) k l‖) := by
            gcongr
            exact hcomp_wt.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
              (fun _ _ ↦ mul_nonneg (WeightSpace.isPosWeight_polyWeight δ _).le (norm_nonneg _))
              (fun _ ↦ le_rfl) (summable_col_norm_of_one (A ^ (n + 1)) l)
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) * ‖A ^ (n + 1)‖ := by
            gcongr; exact tsum_col_norm_le_of_one (A ^ (n + 1)) l
    exact tsum_split_finset_le hs_col s hhead htail

private lemma barnes_gelfand_almostfinal
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    [Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    (A : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H)
    (hA_sa : IsSelfAdjoint A) :
    gelfandRadius (toUnweightedSchur (polyWeight_one_le d hδ.1.le) A) ≤
      (1 - (2 : ℝ) ^ (-δ))⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) + (2 : ℝ) ^ d) *
        ‖(toOpStarAlgHom (d := d)
          (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)
          (X := X) (H := H)) A‖ := by
  set U := toUnweightedSchur (X := X) (H := H) (polyWeight_one_le d hδ.1.le) A
  set T := (toOpStarAlgHom (d := d)
    (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A
  have h2d_lt : (2 : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ.1)
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-δ) := sub_pos.mpr h2d_lt
  rcases eq_or_ne A 0 with rfl | hA_ne
  · simp only [U, T, map_zero, gelfandRadius_zero, norm_zero, mul_zero, le_refl]
  have hT_pos : 0 < ‖T‖ := norm_toOp_pos_of_ne_zero hA_ne
  obtain ⟨C₁, hC₁, C₂, hC₂, hbd⟩ := barnes_pow_succ_unweighted_norm_le hX hδ A hA_sa hA_ne
  let term1 : ℕ → ℝ := fun n ↦
    ((C₁ * C₂) ^ (1 / 2 : ℝ)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
      ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
      ‖T‖ ^ ((n : ℝ) / ((n : ℝ) + 1))
  let term2 : ℕ → ℝ := fun n ↦
    C₁ ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
      ((2 : ℝ) ^ (d : ℝ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
      ‖T‖ ^ ((n : ℝ) / ((n : ℝ) + 1)) *
      ‖toSchurTwo U‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))
  let term3 : ℕ → ℝ := fun n ↦
    ((2 : ℝ) ^ (-δ)) ^ ((n : ℝ) / ((n : ℝ) + 1)) *
      (‖A ^ (n + 1)‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹))
  have hrhs_le (n : ℕ) : ‖U ^ (n + 1)‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤
      term1 n + term2 n + term3 n := by
    have hpow_le := Real.rpow_le_rpow (norm_nonneg _) (hbd n)
      (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹)
    have ha_nn : 0 ≤ (C₁ * C₂) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n * d : ℕ) * (1 / 2 : ℝ)) *
        ‖T‖ ^ n := by positivity
    have hb_nn : 0 ≤ C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖ := by positivity
    have hc_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) * δ) * ‖A ^ (n + 1)‖ := by positivity
    have hadd := rpow_add3_le ha_nn hb_nn hc_nn
      (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
    refine hpow_le.trans (hadd.trans_eq ?_)
    have hp_eq : ((n + 1 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / ((n : ℝ) + 1) := by push_cast; rw [one_div]
    have ht1 : ((C₁ * C₂) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n * d : ℕ) * (1 / 2 : ℝ)) *
        ‖T‖ ^ n) ^ ((n + 1 : ℕ) : ℝ)⁻¹ = term1 n := by
      have hC_nn : 0 ≤ C₁ * C₂ := mul_nonneg hC₁.le hC₂.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hC_nn _) (by positivity), hp_eq,
        ← Real.rpow_natCast ‖T‖ n, ← Real.rpow_mul (norm_nonneg T),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [term1]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      · congr 1
        rw [show ((n * d : ℕ) : ℝ) * (1 / 2 : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) =
          ((d : ℝ) / 2) * ((n : ℝ) / ((n : ℝ) + 1)) by push_cast; ring]
      · rw [show (n : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) by ring]
    have ht2 : (C₁ * (2 : ℝ) ^ (n * d) * ‖T‖ ^ n * ‖toSchurTwo U‖) ^
        ((n + 1 : ℕ) : ℝ)⁻¹ = term2 n := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC₁.le (by positivity), hp_eq,
        ← Real.rpow_natCast (2 : ℝ) (n * d), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ‖T‖ n, ← Real.rpow_mul (norm_nonneg T)]
      dsimp only [term2]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2
      · congr 1
        rw [show ((n * d : ℕ) : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) =
          (d : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) by push_cast; ring]
      · rw [show (n : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) by ring]
    have ht3 : ((2 : ℝ) ^ (-(n : ℝ) * δ) * ‖A ^ (n + 1)‖) ^ ((n + 1 : ℕ) : ℝ)⁻¹ = term3 n := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      congr 1
      rw [hp_eq, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [ht1, ht2, ht3]
  have hlim_U : Tendsto (fun n : ℕ ↦ ‖U ^ (n + 1)‖ ^ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop
      (𝓝 (gelfandRadius U)) :=
    (tendsto_gelfandRadius U).comp (tendsto_add_atTop_nat 1)
  have hlim_t1 : Tendsto term1 atTop (𝓝 ((2 : ℝ) ^ ((d : ℝ) / 2) * ‖T‖)) := by
    have ha := tendsto_const_rpow_inv_succ (Real.rpow_pos_of_pos (mul_pos hC₁ hC₂) (1 / 2))
    have hb := tendsto_rpow_div_succ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2))
    have hc := tendsto_rpow_div_succ hT_pos
    simpa only [one_mul] using (ha.mul hb).mul hc
  have hlim_t2 : Tendsto term2 atTop (𝓝 ((2 : ℝ) ^ (d : ℝ) * ‖T‖)) := by
    have ha := tendsto_const_rpow_inv_succ hC₁
    have hb := tendsto_rpow_div_succ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d : ℝ))
    have hc := tendsto_rpow_div_succ hT_pos
    have hd : Tendsto (fun n : ℕ ↦ ‖toSchurTwo U‖ ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      by_cases hU2 : ‖toSchurTwo U‖ = 0
      · have hU0 : U = 0 := ext fun k l ↦ by
          have hle := weight_mul_norm_apply_le_norm (toSchurTwo U) k l
          rw [hU2, one_mul] at hle
          have hz : toSchurTwo U k l = 0 := norm_le_zero_iff.mp hle
          rw [← toSchurTwo_apply U k l, hz, zero_apply]
        exact absurd (ext fun k l ↦ by
          have h := congrArg (fun M : SchurMatrix _ 1 X H ↦ M k l) hU0
          rw [toUnweightedSchur_apply, zero_apply] at h
          rw [h, zero_apply]) hA_ne
      · exact tendsto_const_rpow_inv_succ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hU2))
    simpa only [one_mul, mul_one] using ((ha.mul hb).mul hc).mul hd
  have hlim_t3 : Tendsto term3 atTop (𝓝 ((2 : ℝ) ^ (-δ) * gelfandRadius A)) := by
    have ha := tendsto_rpow_div_succ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-δ))
    have hb := (tendsto_gelfandRadius A).comp (tendsto_add_atTop_nat 1)
    exact ha.mul hb
  have hle_sum : gelfandRadius U ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * ‖T‖ + (2 : ℝ) ^ (d : ℝ) * ‖T‖) +
        (2 : ℝ) ^ (-δ) * gelfandRadius A :=
    le_of_tendsto_of_tendsto hlim_U ((hlim_t1.add hlim_t2).add hlim_t3)
      (Eventually.of_forall hrhs_le)
  have hspec_eq : gelfandRadius A = gelfandRadius U := by
    have hsp := spectralRadius_polyWeight_eq_unweighted (X := X) (H := H) hδ A
    rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius] at hsp
    exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg A) (gelfandRadius_nonneg U)).mp hsp
  rw [hspec_eq] at hle_sum
  have hmul_le : (1 - (2 : ℝ) ^ (-δ)) * gelfandRadius U ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) + (2 : ℝ) ^ d) * ‖T‖ := by
    have hpowd : (2 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ d := Real.rpow_natCast 2 d
    rw [hpowd] at hle_sum
    linarith
  have hdiv : gelfandRadius U ≤
      (1 - (2 : ℝ) ^ (-δ))⁻¹ * (((2 : ℝ) ^ ((d : ℝ) / 2) + (2 : ℝ) ^ d) * ‖T‖) :=
    (le_inv_mul_iff₀ h1sub_pos).mpr hmul_le
  simpa only [mul_assoc] using hdiv

/-- **Vector-valued Barnes' lemma**: for `δ ∈ (0, 1]` and
`ν_δ(x) = (1 + ‖x‖)^δ`, we have `r_{S_{ν_δ}^1}(A) = r_{S^1}(A) = r_{B(ℓ²(X; H))}(A)` for every
self-adjoint `A ∈ S_{ν_δ}^1(X; B(H))`. -/
theorem barnes_spectralRadius_polyWeight_eq_unweighted
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    [Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    (A : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H)
    (hA_sa : IsSelfAdjoint A) :
    spectralRadius ℂ A =
      spectralRadius ℂ (toUnweightedSchur (X := X) (H := H)
        (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d)) hδ.1.le).one_le
        A) ∧
      spectralRadius ℂ A =
        spectralRadius ℂ ((toOpStarAlgHom (d := d)
          (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)
          (X := X) (H := H)) A) := by
  set U := toUnweightedSchur (X := X) (H := H) (polyWeight_one_le d hδ.1.le) A
  set T := (toOpStarAlgHom (d := d)
    (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A
  have hlemma46 : spectralRadius ℂ A = spectralRadius ℂ U :=
    spectralRadius_polyWeight_eq_unweighted (X := X) (H := H) hδ A
  have hT_eq_U : toOpAlgHom (fun _ ↦ le_rfl) U = T := by
    apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    rw [toOpAlgHom_apply, opMatrix_toOpCLM_apply]
    change U k l = InnerProductSpace.opMatrix ((toOpStarAlgHom (d := d)
      (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A) k l
    rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
    exact toUnweightedSchur_apply (polyWeight_one_le d hδ.1.le) A k l
  have hge : spectralRadius ℂ T ≤ spectralRadius ℂ U := by
    rw [← hT_eq_U]
    exact StarAlgebra.spectralRadius_map_le_of_algHom (toOpAlgHom (fun _ ↦ le_rfl)) U
  have hle : gelfandRadius U ≤ gelfandRadius T := by
    set C : ℝ := (1 - (2 : ℝ) ^ (-δ))⁻¹ * ((2 : ℝ) ^ ((d : ℝ) / 2) + (2 : ℝ) ^ d)
    have h2d_lt : (2 : ℝ) ^ (-δ) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ.1)
    have hC_pos : 0 < C := by positivity
    have hpow_le (n : ℕ) (hn : 1 ≤ n) :
        gelfandRadius U ≤ C ^ ((n : ℝ)⁻¹) * (‖T ^ n‖ ^ ((n : ℝ)⁻¹)) := by
      have hn0 : n ≠ 0 := by omega
      have hAm_sa : IsSelfAdjoint (A ^ n) := hA_sa.pow n
      have halm := barnes_gelfand_almostfinal hX hδ (A ^ n) hAm_sa
      have hU_pow : toUnweightedSchur (polyWeight_one_le d hδ.1.le) (A ^ n) = U ^ n :=
        map_pow (toUnweightedSchur (polyWeight_one_le d hδ.1.le)) A n
      have hT_pow : (toOpStarAlgHom (d := d)
          (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)
          (X := X) (H := H)) (A ^ n) = T ^ n := map_pow _ A n
      rw [hU_pow, hT_pow] at halm
      have hg_pow : (gelfandRadius U) ^ n ≤ C * ‖T ^ n‖ := by
        rw [← gelfandRadius_pow_of_ne_zero U hn0]
        exact halm
      calc gelfandRadius U = ((gelfandRadius U) ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast_mul (gelfandRadius_nonneg U),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
        _ ≤ (C * ‖T ^ n‖) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg_pow (by positivity)
        _ = C ^ ((n : ℝ)⁻¹) * ‖T ^ n‖ ^ ((n : ℝ)⁻¹) := Real.mul_rpow hC_pos.le (norm_nonneg _)
    have hlim : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * ‖T ^ n‖ ^ ((n : ℝ)⁻¹)) atTop
        (𝓝 (1 * gelfandRadius T)) :=
      (tendsto_rpow_inv_nhds_one hC_pos).mul (tendsto_gelfandRadius T)
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hpow_le n hn⟩)
  have hsp_le : spectralRadius ℂ U ≤ spectralRadius ℂ T := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
    exact ENNReal.ofReal_le_ofReal hle
  have hUT : spectralRadius ℂ U = spectralRadius ℂ T := le_antisymm hsp_le hge
  exact ⟨hlemma46, hlemma46.trans hUT⟩

/-- **Barnes' Wiener-pair & symmetry theorem**: for `X` relatively separated and
`δ ∈ (0, 1]`, `S_{ν_δ}^1(X; B(H))` forms a Wiener pair in `B(ℓ²(X; H))` and is a symmetric
complex Banach `⋆`-algebra. -/
theorem barnes_polyWeight_isWienerPair
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    [Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))] :
    IsWienerPair (toOpStarAlgHom (d := d)
      (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)
      (X := X) (H := H)).toAlgHom := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact (isWienerPair_and_isSymmetric_of_spectralRadius_le
    (toOpStarAlgHom (d := d)
      (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H))
    toOpStarAlgHom_injective
    fun A hA ↦ (barnes_spectralRadius_polyWeight_eq_unweighted hX hδ A hA).2.le).1

/-- Symmetry of `S_{ν_δ}^1(X; B(H))`. -/
theorem barnes_polyWeight_isSymmetricStarAlgebra
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    [Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))] :
    StarAlgebra.IsSymmetricStarAlgebra
      (SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H) := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact isSymmetricStarAlgebra_of_isWienerPair _ (barnes_polyWeight_isWienerPair hX hδ)

end BarnesLemma

/-! ### Approximating Admissible Weights and Main Schur Theorem
(`\label{admissiblesequence}`–`\label{Schurspectraltheorem}`) -/

section AdmissibleApproximationAndMain

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

scoped instance instFactApproxPos (hν : WeightSpace.IsAdmissibleWeight ν) (n : ℕ) :
    Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < hν.approx n x) :=
  ⟨(hν.isAdmissibleWeight_approx n).isPosWeight⟩
scoped instance instFactApproxSubmult (hν : WeightSpace.IsAdmissibleWeight ν) (n : ℕ) :
    Fact (WeightSpace.IsSubmultWeight (hν.approx n)) :=
  ⟨(hν.isAdmissibleWeight_approx n).isSubmultWeight⟩
scoped instance instFactApproxSymm (hν : WeightSpace.IsAdmissibleWeight ν) (n : ℕ) :
    Fact (WeightSpace.IsSymmWeight (hν.approx n)) :=
  ⟨(hν.isAdmissibleWeight_approx n).isSymmWeight⟩

/-- Contractive algebra inclusion `S_ν^1 →ₐ[ℂ] S_{ν_n}^1` into the `n`-th approximating Schur
algebra. -/
def toApproxSchur (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (n : ℕ) :
    SchurMatrix ν 1 X H →ₐ[ℂ] SchurMatrix (hν.approx n) 1 X H :=
  inclusionWeightAlgHom zero_le_one fun x ↦ by rw [one_mul]; exact hν.approx_le n x

/-- Definitional unfolding of `toApproxSchur`. -/
theorem toApproxSchur_def (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (n : ℕ) :
    (toApproxSchur (X := X) (H := H) hν n) =
      inclusionWeightAlgHom zero_le_one (fun x ↦ by rw [one_mul]; exact hν.approx_le n x) := by
  rw [toApproxSchur]

/-- Entrywise evaluation of `toApproxSchur`. -/
@[simp, grind =] theorem toApproxSchur_apply (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (n : ℕ)
    (A : SchurMatrix ν 1 X H) (k l : X) :
    toApproxSchur hν n A k l = A k l := by
  rw [toApproxSchur_def, inclusionWeightAlgHom_apply]

/-- **Admissible approximating weights (`\label{admissiblesequence}`, Lemma 3.8)**:
`hν.approx` gives admissible weights with (a) `ν_{n+1} ≤ ν_n ≤ ν`, (b) `ν ≤ c_n ν_n`,
(c) `ν_n → 1` uniformly on compact sets, and spectral-radius preservation
`r_{S_ν^1}(A) = r_{S_{ν_n}^1}(A)`. -/
theorem approx_properties_and_spectralRadius_eq (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] :
    (∀ n, WeightSpace.IsAdmissibleWeight (hν.approx n)) ∧
      (∀ n x, hν.approx (n + 1) x ≤ hν.approx n x ∧ hν.approx n x ≤ ν x) ∧
      (∀ n, ∃ c > 0, ∀ x, ν x ≤ c * hν.approx n x) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        TendstoUniformlyOn hν.approx (fun _ ↦ 1) atTop K) ∧
      (∀ (A : SchurMatrix ν 1 X H) (n : ℕ),
        spectralRadius ℂ A = spectralRadius ℂ (toApproxSchur hν n A)) := by
  refine ⟨hν.isAdmissibleWeight_approx,
    fun n x ↦ ⟨hν.approx_antitone n x, hν.approx_le n x⟩,
    hν.exists_le_mul_approx,
    fun _ hK ↦ hν.tendsto_approx_uniformOn_isCompact hK,
    fun A n ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_le⟩ := hν.exists_le_mul_approx n
  exact (spectralRadius_inclusionWeightAlgHom_eq (X := X) (H := H)
    zero_le_one (fun x ↦ by rw [one_mul]; exact hν.approx_le n x) hc_pos.le hc_le A).symm

/-- **Norm convergence along approximating weights (repaired `\label{lemma9}`, Lemma 3.9)**:
for any admissible weight `ν` and any `A ∈ S_ν^1(X; B(H))`,
`‖A‖_{S_{ν_n}^1} → ‖A‖_{S^1}` as `n → ∞`. -/
theorem tendsto_norm_approx_schur_unweighted (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    (A : SchurMatrix ν 1 X H) :
    Tendsto (fun n ↦ ‖toApproxSchur hν n A‖) atTop (𝓝 ‖toUnweightedSchur hν.one_le A‖) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1_approx (n : ℕ) : ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ hν.approx n x :=
    (hν.isAdmissibleWeight_approx n).one_le
  have hlow (n : ℕ) : ‖toUnweightedSchur hν.one_le A‖ ≤ ‖toApproxSchur hν n A‖ := by
    let U₁ : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H :=
      toUnweightedSchur hν.one_le A
    let An : SchurMatrix (hν.approx n) 1 X H := toApproxSchur hν n A
    have hUeq : toUnweightedSchur (h1_approx n) An = U₁ :=
      ext fun k l ↦ by simp only [U₁, An, toUnweightedSchur_apply, toApproxSchur_apply]
    simpa only [hUeq] using norm_toUnweightedSchur_le (h1_approx n) An
  let η : ℝ := ε / (2 * (‖A‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hν.exists_approx_sub_one_le_mul hη
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpt (x : EuclideanSpace ℝ (Fin d)) : hν.approx n x ≤ 1 + η * ν x := by
    linarith [hN n hn x]
  have hnorm_le : ‖toApproxSchur hν n A‖ ≤ ‖toUnweightedSchur hν.one_le A‖ + η * ‖A‖ := by
    refine norm_le_of_schurENorm_le (by positivity) (toApproxSchur hν n A) ?_
    rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
    refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
    · have hs1 : Summable fun l : X ↦ ‖A k l‖ := by
        simpa only [one_mul, toUnweightedSchur_apply] using
          summable_row_norm_of_one (toUnweightedSchur hν.one_le A) k
      have hs2 : Summable fun l : X ↦ ν (k.1 - l.1) * ‖A k l‖ := summable_row_norm_of_one A k
      have hts1 : ∑' l : X, ‖A k l‖ ≤ ‖toUnweightedSchur hν.one_le A‖ := by
        simpa only [one_mul, toUnweightedSchur_apply] using
          tsum_row_norm_le_of_one (toUnweightedSchur hν.one_le A) k
      have hts2 : ∑' l : X, ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ := tsum_row_norm_le_of_one A k
      calc ∑' l : X, ENNReal.ofReal (hν.approx n (k.1 - l.1) * ‖toApproxSchur hν n A k l‖)
          ≤ ∑' l : X, ENNReal.ofReal (1 * ‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖)) :=
            tsum_le_tsum fun l ↦ ENNReal.ofReal_le_ofReal (by
              rw [toApproxSchur_apply, one_mul]
              calc hν.approx n (k.1 - l.1) * ‖A k l‖
                  ≤ (1 + η * ν (k.1 - l.1)) * ‖A k l‖ :=
                    mul_le_mul_of_nonneg_right (hpt (k.1 - l.1)) (norm_nonneg _)
                _ = ‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖) := by ring)
        _ = ENNReal.ofReal (∑' l : X, (‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖))) := by
            simp_rw [one_mul]
            exact (ENNReal.ofReal_tsum_of_nonneg (fun l ↦
              add_nonneg (norm_nonneg _) (mul_nonneg hη.le
                (mul_nonneg (hν.isPosWeight _).le (norm_nonneg _))))
              (hs1.add (hs2.mul_left η))).symm
        _ ≤ ENNReal.ofReal (‖toUnweightedSchur hν.one_le A‖ + η * ‖A‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hs1.tsum_add (hs2.mul_left η), tsum_mul_left]
            exact add_le_add hts1 (mul_le_mul_of_nonneg_left hts2 hη.le)
    · have hs1 : Summable fun k : X ↦ ‖A k l‖ := by
        simpa only [one_mul, toUnweightedSchur_apply] using
          summable_col_norm_of_one (toUnweightedSchur hν.one_le A) l
      have hs2 : Summable fun k : X ↦ ν (k.1 - l.1) * ‖A k l‖ := summable_col_norm_of_one A l
      have hts1 : ∑' k : X, ‖A k l‖ ≤ ‖toUnweightedSchur hν.one_le A‖ := by
        simpa only [one_mul, toUnweightedSchur_apply] using
          tsum_col_norm_le_of_one (toUnweightedSchur hν.one_le A) l
      have hts2 : ∑' k : X, ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ := tsum_col_norm_le_of_one A l
      calc ∑' k : X, ENNReal.ofReal (hν.approx n (k.1 - l.1) * ‖toApproxSchur hν n A k l‖)
          ≤ ∑' k : X, ENNReal.ofReal (1 * ‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖)) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (by
              rw [toApproxSchur_apply, one_mul]
              calc hν.approx n (k.1 - l.1) * ‖A k l‖
                  ≤ (1 + η * ν (k.1 - l.1)) * ‖A k l‖ :=
                    mul_le_mul_of_nonneg_right (hpt (k.1 - l.1)) (norm_nonneg _)
                _ = ‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖) := by ring)
        _ = ENNReal.ofReal (∑' k : X, (‖A k l‖ + η * (ν (k.1 - l.1) * ‖A k l‖))) := by
            simp_rw [one_mul]
            exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦
              add_nonneg (norm_nonneg _) (mul_nonneg hη.le
                (mul_nonneg (hν.isPosWeight _).le (norm_nonneg _))))
              (hs1.add (hs2.mul_left η))).symm
        _ ≤ ENNReal.ofReal (‖toUnweightedSchur hν.one_le A‖ + η * ‖A‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hs1.tsum_add (hs2.mul_left η), tsum_mul_left]
            exact add_le_add hts1 (mul_le_mul_of_nonneg_left hts2 hη.le)
  have hηA : η * ‖A‖ < ε := by
    have hlt : ‖A‖ / (‖A‖ + 1) < 1 := (div_lt_one (by linarith [norm_nonneg A])).mpr (by linarith)
    have heq : η * ‖A‖ = (ε / 2) * (‖A‖ / (‖A‖ + 1)) := by
      dsimp only [η]; rw [div_mul_div_comm, mul_comm (ε : ℝ) _, ← div_div, mul_div_mul_comm]; ring
    calc η * ‖A‖ = (ε / 2) * (‖A‖ / (‖A‖ + 1)) := heq
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ < ε := by linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlow n))]
  linarith

/-- **Main Schur spectral-invariance theorem (`\label{Schurspectraltheorem}`, Theorem 3.10)**: for
any relatively separated `X ⊆ ℝ^d` and admissible weight `ν` with weak polynomial growth
`ν(x) ≥ C (1 + ‖x‖)^δ` (`δ ∈ (0, 1]`, `C > 0`), `r_{S_ν^1}(A) = r_{B(ℓ²(X; H))}(A)` for all
self-adjoint `A ∈ S_ν^1(X; B(H))`. -/
theorem schur_spectralRadius_eq (hX : WeightSpace.IsRelativelySeparated X)
    (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (hweak : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ x, C * WeightSpace.polyWeight δ x ≤ ν x)
    (A : SchurMatrix ν 1 X H) (hA_sa : IsSelfAdjoint A) :
    spectralRadius ℂ A =
      spectralRadius ℂ ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A) := by
  obtain ⟨δ, hδ, C, hC_pos, hC_le⟩ := hweak
  have : Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x) :=
    ⟨WeightSpace.isPosWeight_polyWeight δ⟩
  have : Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨WeightSpace.isSubmultWeight_polyWeight hδ.1.le⟩
  have : Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨WeightSpace.isSymmWeight_polyWeight δ⟩
  let φ : SchurMatrix ν 1 X H →ₐ[ℂ]
      SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H :=
    inclusionWeightAlgHom (inv_nonneg.mpr hC_pos.le) fun x ↦ by
      have h := mul_le_mul_of_nonneg_left (hC_le x) (inv_pos.mpr hC_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at h
  let A_δ := φ A
  have hA_δ_sa : IsSelfAdjoint A_δ := by
    rw [isSelfAdjoint_iff]
    refine ext fun k l ↦ ?_
    have hst := congrArg (fun M : SchurMatrix ν 1 X H ↦ M k l) hA_sa.star_eq
    simpa only [star_apply, A_δ, φ, inclusionWeightAlgHom_apply] using hst
  have h1_poly : ∀ x : EuclideanSpace ℝ (Fin d),
      1 ≤ WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x :=
    (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d)) hδ.1.le).one_le
  have hU_eq : toUnweightedSchur h1_poly A_δ = toUnweightedSchur hν.one_le A :=
    ext fun k l ↦ by simp only [A_δ, φ, toUnweightedSchur_apply, inclusionWeightAlgHom_apply]
  have hT_eq : (toOpStarAlgHom (d := d)
      (ν := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (X := X) (H := H)) A_δ =
      (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A := by
    apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply, toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
    simp only [A_δ, φ, inclusionWeightAlgHom_apply]
  have hbarnes := (barnes_spectralRadius_polyWeight_eq_unweighted hX hδ A_δ hA_δ_sa).2
  have hbarnes1 := (barnes_spectralRadius_polyWeight_eq_unweighted hX hδ A_δ hA_δ_sa).1
  rw [hU_eq] at hbarnes1
  rw [hT_eq] at hbarnes
  have hU_eq_T : spectralRadius ℂ (toUnweightedSchur hν.one_le A) =
      spectralRadius ℂ ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A) :=
    hbarnes1.symm.trans hbarnes
  have hle_U : gelfandRadius A ≤ gelfandRadius (toUnweightedSchur hν.one_le A) := by
    have hpow_le (m : ℕ) (hm : 1 ≤ m) :
        (gelfandRadius A) ^ m ≤ ‖(toUnweightedSchur hν.one_le A) ^ m‖ := by
      have hm0 : m ≠ 0 := by omega
      have hspec_approx (n : ℕ) :
          gelfandRadius A ≤ ‖(toApproxSchur hν n A) ^ m‖ ^ ((m : ℝ)⁻¹) := by
        have hsp_eq := (approx_properties_and_spectralRadius_eq (X := X) (H := H) hν).2.2.2.2 A n
        have hg_eq : gelfandRadius A = gelfandRadius (toApproxSchur hν n A) := by
          rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
            at hsp_eq
          exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg _)
            (gelfandRadius_nonneg _)).mp hsp_eq
        rw [hg_eq]
        have hgn : gelfandRadius (toApproxSchur hν n A) ^ m =
            gelfandRadius ((toApproxSchur hν n A) ^ m) :=
          (gelfandRadius_pow_of_ne_zero _ hm0).symm
        calc gelfandRadius (toApproxSchur hν n A)
            = (gelfandRadius (toApproxSchur hν n A) ^ m) ^ ((m : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast_mul (gelfandRadius_nonneg _),
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0), Real.rpow_one]
          _ = gelfandRadius ((toApproxSchur hν n A) ^ m) ^ ((m : ℝ)⁻¹) := by rw [hgn]
          _ ≤ ‖(toApproxSchur hν n A) ^ m‖ ^ ((m : ℝ)⁻¹) :=
              Real.rpow_le_rpow (gelfandRadius_nonneg _) (gelfandRadius_le_norm _) (by positivity)
      have hpow_g (n : ℕ) : gelfandRadius A ^ m ≤ ‖toApproxSchur hν n (A ^ m)‖ := by
        rw [map_pow (toApproxSchur hν n) A m]
        calc gelfandRadius A ^ m
            ≤ (‖(toApproxSchur hν n A) ^ m‖ ^ ((m : ℝ)⁻¹)) ^ m :=
              pow_le_pow_left₀ (gelfandRadius_nonneg _) (hspec_approx n) m
          _ = ‖(toApproxSchur hν n A) ^ m‖ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0), Real.rpow_one]
      have hlim := tendsto_norm_approx_schur_unweighted hν (A ^ m)
      rw [map_pow (toUnweightedSchur hν.one_le) A m] at hlim
      exact ge_of_tendsto hlim (Eventually.of_forall hpow_g)
    refine ge_of_tendsto (tendsto_gelfandRadius (toUnweightedSchur hν.one_le A))
      (Filter.eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
    have hm0 : m ≠ 0 := by omega
    calc gelfandRadius A = (gelfandRadius A ^ m) ^ ((m : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast_mul (gelfandRadius_nonneg A),
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm0), Real.rpow_one]
      _ ≤ ‖(toUnweightedSchur hν.one_le A) ^ m‖ ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hpow_le m hm) (by positivity)
  have hle_sp : spectralRadius ℂ A ≤ spectralRadius ℂ (toUnweightedSchur hν.one_le A) := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
    exact ENNReal.ofReal_le_ofReal hle_U
  have hge_sp : spectralRadius ℂ ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A) ≤
      spectralRadius ℂ A :=
    StarAlgebra.spectralRadius_map_le_of_algHom
      (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)).toAlgHom A
  exact le_antisymm (hle_sp.trans_eq hU_eq_T) hge_sp

/-- **Main Schur Wiener-pair theorem (`\label{Schurspectraltheorem}`, Theorem 3.10)**:
`S_ν^1(X; B(H)) ⊆ B(ℓ²(X; H))` forms a Wiener pair whenever `X ⊆ ℝ^d` is relatively separated
and `ν` is admissible with weak polynomial growth `ν(x) ≥ C (1 + ‖x‖)^δ` (`δ ∈ (0, 1]`,
`C > 0`). -/
theorem schur_isWienerPair (hX : WeightSpace.IsRelativelySeparated X)
    (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (hweak : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ x, C * WeightSpace.polyWeight δ x ≤ ν x) :
    IsWienerPair (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)).toAlgHom := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact (isWienerPair_and_isSymmetric_of_spectralRadius_le
    (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) toOpStarAlgHom_injective
    fun A hA ↦ (schur_spectralRadius_eq hX hν hweak A hA).le).1

/-- Symmetry of `S_ν^1(X; B(H))` under weak polynomial growth. -/
theorem schur_isSymmetricStarAlgebra (hX : WeightSpace.IsRelativelySeparated X)
    (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (hweak : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ x, C * WeightSpace.polyWeight δ x ≤ ν x) :
    StarAlgebra.IsSymmetricStarAlgebra (SchurMatrix ν 1 X H) := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact isSymmetricStarAlgebra_of_isWienerPair _ (schur_isWienerPair hX hν hweak)

/-- Wiener-pair statement for `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_isWienerPair (hX : WeightSpace.IsRelativelySeparated X)
    (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
    [Fact (WeightSpace.IsSymmWeight ν)]
    (hweak : ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0, ∀ x, C * WeightSpace.polyWeight δ x ≤ ν x) :
    IsWienerPair (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).toOp.toAlgHom :=
  solidMatrixAlgebra_isWienerPair_iff.mpr (schur_isWienerPair hX hν hweak)

end AdmissibleApproximationAndMain

end SchurMatrix

end Papers.arxiv_2407_16416
