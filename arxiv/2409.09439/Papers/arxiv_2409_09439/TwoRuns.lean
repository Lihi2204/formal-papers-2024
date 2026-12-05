module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09439.SecondOrderPoincare
public import Papers.arxiv_2409_09439.TwoRunsSeries

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Non-Uniform Berry–Esseen Bound for Infinite Weighted 2-Runs (Section 5.3, Theorem 5.6)

Second-order Rademacher Poincaré quantities `B₁..B₅` on finite-support 2-run truncations, uniform
sixth-moment bound `two_runs_sixth_moment_le` (`(5.2)`, `\eqref{SixthMomentTwoRuns}`,
`main.tex:959-1006`), `L²` passage to the infinite series, and Theorem 5.6 (`theorem_5_6`,
`theorem_5_6_tsum`, `theorem_5_6_sequence`, `exists_theorem_5_6_witness`, `main.tex:1009-1020` of
`arXiv:2409.09439`).

## Implementation Notes

* In Theorem 5.6 (`main.tex:1019`), `C` is stated as depending on `(a^{(n)}_i)_{i ∈ ℤ}`; because
  `E[F^6] ≤ 1024000` holds uniformly across all `a ∈ ℓ²(ℤ) \ {0}`, we prove Theorem 5.6 with a
  single universal constant `C > 0` independent of `a`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09439

/-! ### 3. Discrete Gradients and `B₁..B₅` Bounds on Finite-Support 2-Runs -/

private lemma rademacherGrad_twoRunsFinSum {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0)
    (j : ℤ) (x : ℕ → ℝ) :
    rademacherGrad symRademacherParam (Equiv.intEquivNat j) (twoRunsFinSum I c) x =
      (1 / 4) * (c j + c (j - 1) + c j * twoRunsRademacher (j + 1) x +
        c (j - 1) * twoRunsRademacher (j - 1) x) := by
  classical
  have hsqrt : Real.sqrt (symRademacherParam (Equiv.intEquivNat j) *
      (1 - symRademacherParam (Equiv.intEquivNat j))) = 1 / 2 := by
    rw [symRademacherParam_apply, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [rademacherGrad_apply, hsqrt, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  simp only [twoRunsFinSum_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hterm (i : ℤ) : c i * (twoRunsRademacher i (Function.update x (Equiv.intEquivNat j) 1) +
        twoRunsRademacher i (Function.update x (Equiv.intEquivNat j) 1) *
          twoRunsRademacher (i + 1) (Function.update x (Equiv.intEquivNat j) 1) +
        twoRunsRademacher (i + 1) (Function.update x (Equiv.intEquivNat j) 1)) -
      c i * (twoRunsRademacher i (Function.update x (Equiv.intEquivNat j) (-1)) +
        twoRunsRademacher i (Function.update x (Equiv.intEquivNat j) (-1)) *
          twoRunsRademacher (i + 1) (Function.update x (Equiv.intEquivNat j) (-1)) +
        twoRunsRademacher (i + 1) (Function.update x (Equiv.intEquivNat j) (-1))) =
      (if i = j then 2 * c j * (1 + twoRunsRademacher (j + 1) x) else 0) +
        (if i = j - 1 then 2 * c (j - 1) * (1 + twoRunsRademacher (j - 1) x) else 0) := by
    by_cases hij : i = j
    · subst hij
      have hne1 : i ≠ i - 1 := by omega
      have hne2 : Equiv.intEquivNat (i + 1) ≠ Equiv.intEquivNat i :=
        Equiv.intEquivNat.injective.ne (by omega)
      simp only [↓reduceIte, hne1, twoRunsRademacher_apply, Function.update_self,
        Function.update_of_ne hne2]
      ring
    · by_cases hij1 : i = j - 1
      · subst hij1
        have h1 : j - 1 + 1 = j := by omega
        have hne2 : Equiv.intEquivNat (j - 1) ≠ Equiv.intEquivNat j :=
          Equiv.intEquivNat.injective.ne (by omega)
        simp only [hij, ↓reduceIte, h1, twoRunsRademacher_apply, Function.update_self,
          Function.update_of_ne hne2]
        ring
      · have hne1 : Equiv.intEquivNat i ≠ Equiv.intEquivNat j :=
          Equiv.intEquivNat.injective.ne hij
        have hne2 : Equiv.intEquivNat (i + 1) ≠ Equiv.intEquivNat j :=
          Equiv.intEquivNat.injective.ne (by omega)
        simp only [hij, hij1, ↓reduceIte, twoRunsRademacher_apply, Function.update_of_ne hne1,
          Function.update_of_ne hne2]
        ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ i ∈ I, if i = j then 2 * c j * (1 + twoRunsRademacher (j + 1) x) else 0) =
      2 * c j * (1 + twoRunsRademacher (j + 1) x) := by
    by_cases hj : j ∈ I
    · simp [hj]
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ j from fun h ↦ hj (h ▸ hi)],
        hc j hj, mul_zero, zero_mul]
  have hs2 : (∑ i ∈ I, if i = j - 1 then
        2 * c (j - 1) * (1 + twoRunsRademacher (j - 1) x) else 0) =
      2 * c (j - 1) * (1 + twoRunsRademacher (j - 1) x) := by
    by_cases hj : j - 1 ∈ I
    · simp [hj]
    · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ j - 1 from fun h ↦ hj (h ▸ hi)],
        hc (j - 1) hj, mul_zero, zero_mul]
  rw [hs1, hs2]
  ring

private lemma rademacherGrad2_twoRunsFinSum {I : Finset ℤ} {c : ℤ → ℝ} (hc : ∀ i ∉ I, c i = 0)
    (l j : ℤ) (x : ℕ → ℝ) :
    rademacherGrad2 symRademacherParam (Equiv.intEquivNat l) (Equiv.intEquivNat j)
        (twoRunsFinSum I c) x =
      if j = l - 1 then c (l - 1) / 4 else if j = l + 1 then c l / 4 else 0 := by
  have hsqrt : Real.sqrt (symRademacherParam (Equiv.intEquivNat l) *
      (1 - symRademacherParam (Equiv.intEquivNat l))) = 1 / 2 := by
    rw [symRademacherParam_apply, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [rademacherGrad2_apply, rademacherGrad_apply, hsqrt, rademacherFlipPos_apply,
    rademacherFlipNeg_apply, rademacherGrad_twoRunsFinSum hc j,
    rademacherGrad_twoRunsFinSum hc j]
  by_cases h1 : j = l - 1
  · subst h1
    have h_eq : l - 1 + 1 = l := by omega
    have h_ne : Equiv.intEquivNat (l - 1 - 1) ≠ Equiv.intEquivNat l :=
      Equiv.intEquivNat.injective.ne (by omega)
    simp only [↓reduceIte, h_eq, twoRunsRademacher_apply, Function.update_self,
      Function.update_of_ne h_ne]
    ring
  · by_cases h2 : j = l + 1
    · subst h2
      have h_eq : l + 1 - 1 = l := by omega
      have h_ne : Equiv.intEquivNat (l + 1 + 1) ≠ Equiv.intEquivNat l :=
        Equiv.intEquivNat.injective.ne (by omega)
      simp only [h1, ↓reduceIte, h_eq, twoRunsRademacher_apply, Function.update_self,
        Function.update_of_ne h_ne]
      ring
    · have h_ne1 : Equiv.intEquivNat (j + 1) ≠ Equiv.intEquivNat l :=
        Equiv.intEquivNat.injective.ne (by omega)
      have h_ne2 : Equiv.intEquivNat (j - 1) ≠ Equiv.intEquivNat l :=
        Equiv.intEquivNat.injective.ne (by omega)
      simp only [h1, h2, ↓reduceIte, twoRunsRademacher_apply, Function.update_of_ne h_ne1,
        Function.update_of_ne h_ne2]
      ring

private lemma twoRunsFinSum_sobolev_div_and_secondOrder {I : Finset ℤ} {c : ℤ → ℝ}
    (hc : ∀ i ∉ I, c i = 0) :
    let p := symRademacherParam
    let F := twoRunsFinSum I c
    InRademacherSobolev p F ∧
      InRademacherDivDomain p (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ *
        rademacherGrad p k F x * |rademacherGrad p k (rademacherPseudoInvOU p F) x|) ∧
      rademacherSecondOrderB1ENN p F ≤ ENNReal.ofReal (4 * ∑ i ∈ I, (c i) ^ 4) ∧
      rademacherSecondOrderB2ENN p F ≤ ENNReal.ofReal (2 * ∑ i ∈ I, (c i) ^ 4) ∧
      rademacherSecondOrderB3ENN p F ≤ ENNReal.ofReal (8 * ∑ i ∈ I, (c i) ^ 4) ∧
      rademacherSecondOrderB4ENN p F ≤ ENNReal.ofReal (4 * ∑ i ∈ I, (c i) ^ 4) ∧
      rademacherSecondOrderB5ENN p F ≤ ENNReal.ofReal (2 * ∑ i ∈ I, (c i) ^ 4) := by
  classical
  let p := symRademacherParam
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let F := twoRunsFinSum I c
  let J : Finset ℤ := I ∪ I.image (· + 1)
  let S_nat : Finset ℕ := J.map e.toEmbedding
  have hp : ∀ k, p k ∈ Set.Ioo 0 1 := symRademacherParam_mem_Ioo
  have hpIcc : ∀ k, p k ∈ Set.Icc 0 1 := symRademacherParam_mem_Icc
  have _ := isProbabilityMeasure_rademacherSeqMeasure_of_mem_Ioo hp
  let g1 : ℤ → ℝ := fun j ↦ (1 / 2) * (|c j| + |c (j - 1)|)
  let g2 : ℤ → ℤ → ℝ := fun l j ↦
    if j = l - 1 then |c (l - 1)| / 4 else if j = l + 1 then |c l| / 4 else 0
  have hg1_nn (j : ℤ) : 0 ≤ g1 j := by dsimp only [g1]; positivity
  have hg2_nn (l j : ℤ) : 0 ≤ g2 l j := by
    dsimp only [g2]; split_ifs <;> positivity
  have hg1_zero {j : ℤ} (hj : j ∉ J) : g1 j = 0 := by
    have hjI : j ∉ I := fun h ↦ hj (Finset.mem_union_left _ h)
    have hjmI : j - 1 ∉ I := fun h ↦
      hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 1, h, sub_add_cancel j 1⟩))
    simp [g1, hc j hjI, hc (j - 1) hjmI]
  have hg2_zero_J {l : ℤ} (hl : l ∉ J) (j : ℤ) : g2 l j = 0 := by
    have hlI : l ∉ I := fun h ↦ hl (Finset.mem_union_left _ h)
    have hlmI : l - 1 ∉ I := fun h ↦
      hl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l - 1, h, sub_add_cancel l 1⟩))
    dsimp only [g2]
    rw [hc l hlI, hc (l - 1) hlmI]
    split_ifs <;> simp
  have hg2_zero_pair (l j : ℤ) (hj : j ∉ ({l - 1, l + 1} : Finset ℤ)) : g2 l j = 0 := by
    have h1 : j ≠ l - 1 := fun h ↦ hj (by simp [h])
    have h2 : j ≠ l + 1 := fun h ↦ hj (by simp [h])
    simp [g2, h1, h2]
  have hgrad_zero_nat {k : ℕ} (hk : k ∉ S_nat) : rademacherGrad p k F = 0 := by
    ext x
    let j : ℤ := e.symm k
    have hj : j ∉ J := fun h ↦ hk (Finset.mem_map.mpr ⟨j, h, e.apply_symm_apply k⟩)
    have hjI : j ∉ I := fun h ↦ hj (Finset.mem_union_left _ h)
    have hjmI : j - 1 ∉ I := fun h ↦
      hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 1, h, sub_add_cancel j 1⟩))
    change rademacherGrad symRademacherParam k F x = 0
    rw [← e.apply_symm_apply k, rademacherGrad_twoRunsFinSum hc j x, hc j hjI, hc (j - 1) hjmI]
    ring
  have hgrad_ae (j : ℤ) :
      ∀ᵐ x ∂(rademacherSeqLaw p), |rademacherGrad p (e j) F x| ≤ g1 j := by
    filter_upwards [(symRademacherLaw_def ▸ ae_sq_coord_eq_one (e (j + 1))),
      (symRademacherLaw_def ▸ ae_sq_coord_eq_one (e (j - 1)))] with x h1 h2
    rw [rademacherGrad_twoRunsFinSum hc j x, abs_mul, abs_of_nonneg (by norm_num)]
    have ha : |c j + c (j - 1) + c j * twoRunsRademacher (j + 1) x +
        c (j - 1) * twoRunsRademacher (j - 1) x| ≤ 2 * (|c j| + |c (j - 1)|) := by
      have t1 : |c j + c (j - 1)| ≤ |c j| + |c (j - 1)| := abs_add_le _ _
      have t2 : |c j * twoRunsRademacher (j + 1) x| = |c j| := by
        rw [abs_mul, twoRunsRademacher_apply, h1.2, mul_one]
      have t3 : |c (j - 1) * twoRunsRademacher (j - 1) x| = |c (j - 1)| := by
        rw [abs_mul, twoRunsRademacher_apply, h2.2, mul_one]
      have t12 : |c j + c (j - 1) + c j * twoRunsRademacher (j + 1) x| ≤
          2 * |c j| + |c (j - 1)| := (abs_add_le _ _).trans (by linarith)
      exact (abs_add_le _ _).trans (by linarith)
    dsimp only [g1]; linarith
  have hgrad2_abs (l j : ℤ) (x : ℕ → ℝ) :
      |rademacherGrad2 p (e l) (e j) F x| = g2 l j := by
    rw [rademacherGrad2_twoRunsFinSum hc l j x]
    dsimp only [g2]
    split_ifs <;> simp [abs_div]
  have hF_mem : MemLp F 2 (rademacherSeqLaw p) :=
    symRademacherLaw_def ▸ bdd_ae_memLp (measurable_twoRunsFinSum I c)
      (ae_abs_twoRunsFinSum_le I c) 2
  have hF_sob : InRademacherSobolev p F := by
    refine (inRademacherSobolev_iff p F).mpr ⟨hF_mem,
      summable_of_ne_finset_zero (s := S_nat) fun k hk ↦ ?_⟩
    rw [hgrad_zero_nat hk]; simp
  have hdiv_dom : InRademacherDivDomain p (fun k x ↦ (Real.sqrt (p k * (1 - p k)))⁻¹ *
      rademacherGrad p k F x * |rademacherGrad p k (rademacherPseudoInvOU p F) x|) := by
    have hL_sob := inRademacherSobolev_rademacherPseudoInvOU hp hF_mem
    have hL_m := ((inRademacherSobolev_iff p _).mp hL_sob).1
    refine inRademacherDivDomain_of_support_subset_finset hp (S := S_nat)
      (fun k hk ↦ by ext x; rw [hgrad_zero_nat hk]; simp) (fun k _ ↦ ?_)
    let j : ℤ := e.symm k
    have hgradL : MemLp (fun x ↦ |rademacherGrad p k (rademacherPseudoInvOU p F) x|) 2
        (rademacherSeqLaw p) := by
      simpa only [Real.norm_eq_abs] using (memLp_rademacherGrad hp k hL_m).norm
    have hmeas_g : Measurable (rademacherGrad p k F) :=
      Measurable.rademacherGrad (measurable_twoRunsFinSum I c) p k
    refine MemLp.of_le_mul (c := 2 * g1 j) hgradL
      ((measurable_const.mul hmeas_g).aestronglyMeasurable.mul hgradL.aestronglyMeasurable) ?_
    have hk_eq : e j = k := e.apply_symm_apply k
    filter_upwards [hk_eq ▸ hgrad_ae j] with x hx
    have hsqrt_inv : (Real.sqrt (p k * (1 - p k)))⁻¹ = 2 := by
      dsimp only [p]
      rw [symRademacherParam_apply, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsqrt_inv, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx zero_le_two) (abs_nonneg _)
  have hp_inv (k : ℕ) : (ENNReal.ofReal (p k * (1 - p k)))⁻¹ = ENNReal.ofReal 4 := by
    dsimp only [p]; rw [symRademacherParam_apply]
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hp2_inv (k l : ℕ) :
      (ENNReal.ofReal (p k * (1 - p k) * (p l * (1 - p l))))⁻¹ = ENNReal.ofReal 16 := by
    dsimp only [p]; rw [symRademacherParam_apply, symRademacherParam_apply]
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * ((1 / 2) * (1 - 1 / 2)) = 1 / 16 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hrpow_half {u : ℝ} (hu : 0 ≤ u) :
      (ENNReal.ofReal (u ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal u := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg u) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hu]
  have hlint_g1_mul (j k : ℤ) :
      (∫⁻ x, ENNReal.ofReal ((rademacherGrad p (e j) F x) ^ 2 *
        (rademacherGrad p (e k) F x) ^ 2) ∂(rademacherSeqLaw p)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (g1 j * g1 k) := by
    have hle : ∫⁻ x, ENNReal.ofReal ((rademacherGrad p (e j) F x) ^ 2 *
          (rademacherGrad p (e k) F x) ^ 2) ∂(rademacherSeqLaw p) ≤
        ENNReal.ofReal ((g1 j * g1 k) ^ 2) := by
      calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad p (e j) F x) ^ 2 *
            (rademacherGrad p (e k) F x) ^ 2) ∂(rademacherSeqLaw p)
          ≤ ∫⁻ _x, ENNReal.ofReal ((g1 j * g1 k) ^ 2) ∂(rademacherSeqLaw p) :=
            lintegral_mono_ae (((hgrad_ae j).and (hgrad_ae k)).mono fun x ⟨hj, hk⟩ ↦
              ENNReal.ofReal_le_ofReal (by
                have h1 : (rademacherGrad p (e j) F x) ^ 2 ≤ (g1 j) ^ 2 :=
                  sq_le_sq.mpr (hj.trans_eq (abs_of_nonneg (hg1_nn j)).symm)
                have h2 : (rademacherGrad p (e k) F x) ^ 2 ≤ (g1 k) ^ 2 :=
                  sq_le_sq.mpr (hk.trans_eq (abs_of_nonneg (hg1_nn k)).symm)
                calc (rademacherGrad p (e j) F x) ^ 2 * (rademacherGrad p (e k) F x) ^ 2
                    ≤ (g1 j) ^ 2 * (g1 k) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
                  _ = (g1 j * g1 k) ^ 2 := by ring))
        _ = ENNReal.ofReal ((g1 j * g1 k) ^ 2) := by simp
    exact (ENNReal.rpow_le_rpow hle (by norm_num)).trans_eq
      (hrpow_half (mul_nonneg (hg1_nn j) (hg1_nn k)))
  have hlint_g1_4 (k : ℤ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad p (e k) F x) ^ 4) ∂(rademacherSeqLaw p) ≤
        ENNReal.ofReal ((g1 k) ^ 4) := by
    calc ∫⁻ x, ENNReal.ofReal ((rademacherGrad p (e k) F x) ^ 4) ∂(rademacherSeqLaw p)
        ≤ ∫⁻ _x, ENNReal.ofReal ((g1 k) ^ 4) ∂(rademacherSeqLaw p) :=
          lintegral_mono_ae ((hgrad_ae k).mono fun x hk ↦ ENNReal.ofReal_le_ofReal (by
            have hpow_eq : (rademacherGrad p (e k) F x) ^ 4 =
                |rademacherGrad p (e k) F x| ^ 4 := by
              rw [← abs_pow, abs_of_nonneg (by positivity)]
            rw [hpow_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) hk 4))
      _ = ENNReal.ofReal ((g1 k) ^ 4) := by simp
  have hlint_g2_mul (l j k : ℤ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p (e l) (e j) F x) ^ 2 *
        (rademacherGrad2 p (e l) (e k) F x) ^ 2) ∂(rademacherSeqLaw p) =
      ENNReal.ofReal ((g2 l j * g2 l k) ^ 2) := by
    have hpt (x : ℕ → ℝ) : (rademacherGrad2 p (e l) (e j) F x) ^ 2 *
        (rademacherGrad2 p (e l) (e k) F x) ^ 2 = (g2 l j * g2 l k) ^ 2 := by
      have h1 := hgrad2_abs l j x; have h2 := hgrad2_abs l k x
      calc (rademacherGrad2 p (e l) (e j) F x) ^ 2 * (rademacherGrad2 p (e l) (e k) F x) ^ 2
          = |rademacherGrad2 p (e l) (e j) F x| ^ 2 * |rademacherGrad2 p (e l) (e k) F x| ^ 2 := by
            rw [sq_abs, sq_abs]
        _ = (g2 l j * g2 l k) ^ 2 := by rw [h1, h2]; ring
    simp_rw [hpt]
    simp
  have hlint_g2_4 (l k : ℤ) :
      ∫⁻ x, ENNReal.ofReal ((rademacherGrad2 p (e l) (e k) F x) ^ 4) ∂(rademacherSeqLaw p) =
      ENNReal.ofReal ((g2 l k) ^ 4) := by
    have hpt (x : ℕ → ℝ) : (rademacherGrad2 p (e l) (e k) F x) ^ 4 = (g2 l k) ^ 4 := by
      rw [← hgrad2_abs l k x, ← abs_pow, abs_of_nonneg (by positivity)]
    simp_rw [hpt]
    simp
  let S4 : ℝ := ∑ i ∈ I, (c i) ^ 4
  have hsum_shift4 (d : ℤ) : ∑ l ∈ J, (c (l + d)) ^ 4 ≤ S4 := by
    let emb : ℤ ↪ ℤ := ⟨fun l ↦ l + d, add_left_injective d⟩
    rw [show (∑ l ∈ J, (c (l + d)) ^ 4) = ∑ m ∈ J.map emb, (c m) ^ 4 by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ rfl]
    calc ∑ m ∈ J.map emb, (c m) ^ 4
        = ∑ m ∈ (J.map emb) ∩ I, (c m) ^ 4 := by
          refine (Finset.sum_subset Finset.inter_subset_left fun m _ hm ↦ ?_).symm
          have hmI : m ∉ I := fun h ↦ hm (Finset.mem_inter.mpr ⟨‹_›, h⟩)
          simp [hc m hmI]
      _ ≤ ∑ i ∈ I, (c i) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ by positivity
  have hg1_pow4_le (k : ℤ) : (g1 k) ^ 4 ≤ (c k) ^ 4 + (c (k - 1)) ^ 4 := by
    dsimp only [g1]
    have hconv : ((|c k| + |c (k - 1)|) / 2) ^ 4 ≤ ((c k) ^ 4 + (c (k - 1)) ^ 4) / 2 := by
      have hid : 8 * (|c k| ^ 4 + |c (k - 1)| ^ 4) - (|c k| + |c (k - 1)|) ^ 4 =
          (|c k| - |c (k - 1)|) ^ 2 *
            (2 * (|c k| ^ 2 + |c (k - 1)| ^ 2) + 5 * (|c k| + |c (k - 1)|) ^ 2) := by ring
      have hnn : 0 ≤ (|c k| - |c (k - 1)|) ^ 2 *
          (2 * (|c k| ^ 2 + |c (k - 1)| ^ 2) + 5 * (|c k| + |c (k - 1)|) ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have h4a : |c k| ^ 4 = (c k) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have h4b : |c (k - 1)| ^ 4 = (c (k - 1)) ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      linarith
    linarith [show (1 / 2 : ℝ) * (|c k| + |c (k - 1)|) = (|c k| + |c (k - 1)|) / 2 by ring,
      show 0 ≤ (c k) ^ 4 + (c (k - 1)) ^ 4 by positivity]
  dsimp only [p, F] at hp_inv hp2_inv hlint_g1_mul hlint_g1_4 hlint_g2_mul hlint_g2_4
  refine ⟨hF_sob, hdiv_dom, ?_, ?_, ?_, ?_, ?_⟩
  · -- B₁ ≤ 4 * S4
    rw [rademacherSecondOrderB1ENN_def, ← Equiv.tsum_eq e]
    simp_rw [← Equiv.tsum_eq e]
    have hle : (∑' j : ℤ, ∑' k : ℤ, ∑' l : ℤ,
        (∫⁻ x, ENNReal.ofReal ((rademacherGrad symRademacherParam (e j) (twoRunsFinSum I c) x) ^ 2 *
          (rademacherGrad symRademacherParam (e k) (twoRunsFinSum I c) x) ^ 2)
            ∂(rademacherSeqLaw symRademacherParam)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal
          ((rademacherGrad2 symRademacherParam (e l) (e j) (twoRunsFinSum I c) x) ^ 2 *
            (rademacherGrad2 symRademacherParam (e l) (e k) (twoRunsFinSum I c) x) ^ 2)
              ∂(rademacherSeqLaw symRademacherParam)) ^ (1 / 2 : ℝ)) ≤
        ∑' j : ℤ, ∑' k : ℤ, ∑' l : ℤ,
          ENNReal.ofReal (g1 j * g1 k * (g2 l j * g2 l k)) :=
      tsum_le_tsum fun j ↦ tsum_le_tsum fun k ↦ tsum_le_tsum fun l ↦ by
        rw [hlint_g2_mul l j k, hrpow_half (mul_nonneg (hg2_nn l j) (hg2_nn l k)),
          ENNReal.ofReal_mul (mul_nonneg (hg1_nn j) (hg1_nn k))]
        exact mul_le_mul_of_nonneg_right (hlint_g1_mul j k) zero_le
    refine hle.trans ?_
    rw [tsum_comm]
    have hcomm : (∑' k : ℤ, ∑' j : ℤ, ∑' l : ℤ,
          ENNReal.ofReal (g1 j * g1 k * (g2 l j * g2 l k))) =
        ∑' l : ℤ, ∑' k : ℤ, ∑' j : ℤ, ENNReal.ofReal (g1 j * g1 k * (g2 l j * g2 l k)) := by
      simp_rw [tsum_comm (f := fun j l ↦
        ENNReal.ofReal (g1 j * _ * (g2 l j * g2 l _)))]
      exact tsum_comm
    rw [hcomm, tsum_eq_sum (s := J) fun l hl ↦ by
      simp [hg2_zero_J hl]]
    have hpair_eval (l : ℤ) :
        (∑' k : ℤ, ∑' j : ℤ, ENNReal.ofReal (g1 j * g1 k * (g2 l j * g2 l k))) =
          ENNReal.ofReal ((g1 (l - 1) * (|c (l - 1)| / 4) + g1 (l + 1) * (|c l| / 4)) ^ 2) := by
      let P : Finset ℤ := {l - 1, l + 1}
      have hne : l - 1 ≠ l + 1 := by omega
      rw [tsum_eq_sum (s := P) fun k hk ↦ by simp [hg2_zero_pair l k hk]]
      have hin (k : ℤ) : (∑' j : ℤ, ENNReal.ofReal (g1 j * g1 k * (g2 l j * g2 l k))) =
          ENNReal.ofReal ((g1 (l - 1) * g2 l (l - 1) + g1 (l + 1) * g2 l (l + 1)) *
            (g1 k * g2 l k)) := by
        rw [tsum_eq_sum (s := P) fun j hj ↦ by simp [hg2_zero_pair l j hj],
          Finset.sum_pair hne, ← ENNReal.ofReal_add
            (by positivity) (by positivity)]
        congr 1; ring
      simp_rw [hin]
      rw [Finset.sum_pair hne, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hv1 : g2 l (l - 1) = |c (l - 1)| / 4 := by simp [g2]
      have hv2 : g2 l (l + 1) = |c l| / 4 := by simp [g2, show l + 1 ≠ l - 1 by omega]
      rw [hv1, hv2]; ring
    simp_rw [hpair_eval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt4 (l : ℤ) :
        (g1 (l - 1) * (|c (l - 1)| / 4) + g1 (l + 1) * (|c l| / 4)) ^ 2 ≤
          (c (l - 2)) ^ 4 + (c (l - 1)) ^ 4 + (c l) ^ 4 + (c (l + 1)) ^ 4 := by
      have hm1 : l - 1 - 1 = l - 2 := by omega
      have hp1 : l + 1 - 1 = l := by omega
      dsimp only [g1]
      rw [hm1, hp1]
      let u0 := |c (l - 2)|; let u1 := |c (l - 1)|; let u2 := |c l|; let u3 := |c (l + 1)|
      have hsum_le : (1 / 2) * (u1 + u0) * (u1 / 4) + (1 / 2) * (u3 + u2) * (u2 / 4) ≤
          ((u0 + u1) + (u2 + u3)) ^ 2 / 8 := by
        nlinarith [abs_nonneg (c (l - 2)), abs_nonneg (c (l - 1)),
          abs_nonneg (c l), abs_nonneg (c (l + 1))]
      have hsq_le := pow_le_pow_left₀ (by positivity) hsum_le 2
      have hcs1 : ((u0 + u1) + (u2 + u3)) ^ 2 ≤ 4 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by
        nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u2 - u3),
          sq_nonneg ((u0 + u1) - (u2 + u3))]
      have hcs2 : (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) ^ 2 ≤
          4 * (u0 ^ 4 + u1 ^ 4 + u2 ^ 4 + u3 ^ 4) := by
        nlinarith [sq_nonneg (u0 ^ 2 - u1 ^ 2), sq_nonneg (u2 ^ 2 - u3 ^ 2),
          sq_nonneg ((u0 ^ 2 + u1 ^ 2) - (u2 ^ 2 + u3 ^ 2))]
      have h4_le : (((u0 + u1) + (u2 + u3)) ^ 2 / 8) ^ 2 ≤
          u0 ^ 4 + u1 ^ 4 + u2 ^ 4 + u3 ^ 4 := by
        have hstep1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        linarith
      have heq4 (y : ℝ) : |y| ^ 4 = y ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      dsimp only [u0, u1, u2, u3] at hsq_le h4_le
      rw [heq4, heq4, heq4, heq4] at h4_le
      exact hsq_le.trans h4_le
    calc ∑ l ∈ J, (g1 (l - 1) * (|c (l - 1)| / 4) + g1 (l + 1) * (|c l| / 4)) ^ 2
        ≤ ∑ l ∈ J, ((c (l + (-2))) ^ 4 + (c (l + (-1))) ^ 4 +
            (c (l + 0)) ^ 4 + (c (l + 1)) ^ 4) :=
          Finset.sum_le_sum fun l _ ↦ by
            simpa [sub_eq_add_neg] using hpt4 l
      _ = (∑ l ∈ J, (c (l + (-2))) ^ 4) + (∑ l ∈ J, (c (l + (-1))) ^ 4) +
            (∑ l ∈ J, (c (l + 0)) ^ 4) + (∑ l ∈ J, (c (l + 1)) ^ 4) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 4 * S4 := by
          linarith [hsum_shift4 (-2), hsum_shift4 (-1), hsum_shift4 0, hsum_shift4 1]
  · -- B₂ ≤ 2 * S4
    rw [rademacherSecondOrderB2ENN_def, ← Equiv.tsum_eq e]
    simp_rw [← Equiv.tsum_eq e, hp_inv, hlint_g2_mul,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [tsum_comm]
    have hcomm : (∑' k : ℤ, ∑' j : ℤ, ∑' l : ℤ, ENNReal.ofReal (4 * (g2 l j * g2 l k) ^ 2)) =
        ∑' l : ℤ, ∑' k : ℤ, ∑' j : ℤ, ENNReal.ofReal (4 * (g2 l j * g2 l k) ^ 2) := by
      simp_rw [tsum_comm (f := fun j l ↦ ENNReal.ofReal (4 * (g2 l j * g2 l _) ^ 2))]
      exact tsum_comm
    rw [hcomm, tsum_eq_sum (s := J) fun l hl ↦ by simp [hg2_zero_J hl]]
    have hpair_eval (l : ℤ) :
        (∑' k : ℤ, ∑' j : ℤ, ENNReal.ofReal (4 * (g2 l j * g2 l k) ^ 2)) =
          ENNReal.ofReal (4 * ((|c (l - 1)| / 4) ^ 2 + (|c l| / 4) ^ 2) ^ 2) := by
      let P : Finset ℤ := {l - 1, l + 1}
      have hne : l - 1 ≠ l + 1 := by omega
      rw [tsum_eq_sum (s := P) fun k hk ↦ by simp [hg2_zero_pair l k hk]]
      have hin (k : ℤ) : (∑' j : ℤ, ENNReal.ofReal (4 * (g2 l j * g2 l k) ^ 2)) =
          ENNReal.ofReal (4 * ((g2 l (l - 1)) ^ 2 + (g2 l (l + 1)) ^ 2) * (g2 l k) ^ 2) := by
        rw [tsum_eq_sum (s := P) fun j hj ↦ by simp [hg2_zero_pair l j hj],
          Finset.sum_pair hne, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      simp_rw [hin]
      rw [Finset.sum_pair hne, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hv1 : g2 l (l - 1) = |c (l - 1)| / 4 := by simp [g2]
      have hv2 : g2 l (l + 1) = |c l| / 4 := by simp [g2, show l + 1 ≠ l - 1 by omega]
      rw [hv1, hv2]; ring
    simp_rw [hpair_eval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ l ∈ J, 4 * ((|c (l - 1)| / 4) ^ 2 + (|c l| / 4) ^ 2) ^ 2
        ≤ ∑ l ∈ J, ((c (l + (-1))) ^ 4 + (c (l + 0)) ^ 4) :=
          Finset.sum_le_sum fun l _ ↦ by
            have h1 : (|c (l - 1)| / 4) ^ 2 = (c (l - 1)) ^ 2 / 16 := by
              rw [div_pow, sq_abs]; norm_num
            have h2 : (|c l| / 4) ^ 2 = (c l) ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
            rw [h1, h2]
            have h3 : (c (l + (-1))) ^ 4 = (c (l - 1)) ^ 4 := by ring_nf
            have h4 : (c (l + 0)) ^ 4 = (c l) ^ 4 := by ring_nf
            rw [h3, h4]
            nlinarith [sq_nonneg ((c (l - 1)) ^ 2 - (c l) ^ 2),
              show 0 ≤ (c (l - 1)) ^ 4 by positivity, show 0 ≤ (c l) ^ 4 by positivity]
      _ = (∑ l ∈ J, (c (l + (-1))) ^ 4) + ∑ l ∈ J, (c (l + 0)) ^ 4 := Finset.sum_add_distrib
      _ ≤ 2 * S4 := by linarith [hsum_shift4 (-1), hsum_shift4 0]
  · -- B₃ ≤ 8 * S4
    rw [rademacherSecondOrderB3ENN_def, ← Equiv.tsum_eq e]
    simp_rw [hp_inv]
    have hle : (∑' k : ℤ, ENNReal.ofReal 4 *
          ∫⁻ x, ENNReal.ofReal
            ((rademacherGrad symRademacherParam (e k) (twoRunsFinSum I c) x) ^ 4)
              ∂(rademacherSeqLaw symRademacherParam)) ≤
        ∑' k : ℤ, ENNReal.ofReal (4 * (g1 k) ^ 4) :=
      tsum_le_tsum fun k ↦ (mul_le_mul_of_nonneg_left (hlint_g1_4 k) zero_le).trans_eq
        (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)).symm
    refine hle.trans ?_
    rw [tsum_eq_sum (s := J) fun k hk ↦ by simp [hg1_zero hk],
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k ∈ J, 4 * (g1 k) ^ 4
        ≤ ∑ k ∈ J, 4 * ((c (k + 0)) ^ 4 + (c (k + (-1))) ^ 4) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [add_zero, ← sub_eq_add_neg]
            linarith [hg1_pow4_le k]
      _ = 4 * (∑ k ∈ J, (c (k + 0)) ^ 4) + 4 * (∑ k ∈ J, (c (k + (-1))) ^ 4) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 8 * S4 := by linarith [hsum_shift4 0, hsum_shift4 (-1)]
  · -- B₄ ≤ 4 * S4
    rw [rademacherSecondOrderB4ENN_def, ← Equiv.tsum_eq e]
    simp_rw [← Equiv.tsum_eq e, hp_inv, hlint_g2_4]
    have hle : (∑' k : ℤ, ∑' l : ℤ, ENNReal.ofReal 4 *
          (∫⁻ x, ENNReal.ofReal
            ((rademacherGrad symRademacherParam (e k) (twoRunsFinSum I c) x) ^ 4)
              ∂(rademacherSeqLaw symRademacherParam)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal ((g2 l k) ^ 4)) ^ (1 / 2 : ℝ)) ≤
        ∑' k : ℤ, ∑' l : ℤ, ENNReal.ofReal (4 * (g1 k) ^ 2 * (g2 l k) ^ 2) :=
      tsum_le_tsum fun k ↦ tsum_le_tsum fun l ↦ by
        have h1 : (∫⁻ x, ENNReal.ofReal
            ((rademacherGrad symRademacherParam (e k) (twoRunsFinSum I c) x) ^ 4)
              ∂(rademacherSeqLaw symRademacherParam)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal ((g1 k) ^ 2) :=
          (ENNReal.rpow_le_rpow (hlint_g1_4 k) (by norm_num)).trans_eq
            (by rw [show (g1 k) ^ 4 = ((g1 k) ^ 2) ^ 2 by ring, hrpow_half (sq_nonneg _)])
        have h2 : (ENNReal.ofReal ((g2 l k) ^ 4)) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal ((g2 l k) ^ 2) := by
          rw [show (g2 l k) ^ 4 = ((g2 l k) ^ 2) ^ 2 by ring, hrpow_half (sq_nonneg _)]
        rw [h2, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (g1 k) ^ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le) zero_le
    refine hle.trans ?_
    rw [tsum_comm, tsum_eq_sum (s := J) fun l hl ↦ by simp [hg2_zero_J hl]]
    have hpair_eval (l : ℤ) :
        (∑' k : ℤ, ENNReal.ofReal (4 * (g1 k) ^ 2 * (g2 l k) ^ 2)) =
          ENNReal.ofReal (4 * (g1 (l - 1)) ^ 2 * (|c (l - 1)| / 4) ^ 2 +
            4 * (g1 (l + 1)) ^ 2 * (|c l| / 4) ^ 2) := by
      let P : Finset ℤ := {l - 1, l + 1}
      have hne : l - 1 ≠ l + 1 := by omega
      rw [tsum_eq_sum (s := P) fun k hk ↦ by simp [hg2_zero_pair l k hk],
        Finset.sum_pair hne, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hv1 : g2 l (l - 1) = |c (l - 1)| / 4 := by simp [g2]
      have hv2 : g2 l (l + 1) = |c l| / 4 := by simp [g2, show l + 1 ≠ l - 1 by omega]
      rw [hv1, hv2]
    simp_rw [hpair_eval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ l ∈ J, (4 * (g1 (l - 1)) ^ 2 * (|c (l - 1)| / 4) ^ 2 +
            4 * (g1 (l + 1)) ^ 2 * (|c l| / 4) ^ 2)
        ≤ ∑ l ∈ J, ((c (l + (-2))) ^ 4 + (c (l + (-1))) ^ 4 +
            (c (l + 0)) ^ 4 + (c (l + 1)) ^ 4) :=
          Finset.sum_le_sum fun l _ ↦ by
            have hm1 : l - 1 - 1 = l - 2 := by omega
            have hp1 : l + 1 - 1 = l := by omega
            dsimp only [g1]; rw [hm1, hp1]
            have hg1a : ((1 / 2) * (|c (l - 1)| + |c (l - 2)|)) ^ 2 ≤
                ((c (l - 1)) ^ 2 + (c (l - 2)) ^ 2) / 2 := by
              nlinarith [sq_nonneg (|c (l - 1)| - |c (l - 2)|),
                sq_abs (c (l - 1)), sq_abs (c (l - 2))]
            have hg1b : ((1 / 2) * (|c (l + 1)| + |c l|)) ^ 2 ≤
                ((c (l + 1)) ^ 2 + (c l) ^ 2) / 2 := by
              nlinarith [sq_nonneg (|c (l + 1)| - |c l|),
                sq_abs (c (l + 1)), sq_abs (c l)]
            have hq1 : (|c (l - 1)| / 4) ^ 2 = (c (l - 1)) ^ 2 / 16 := by
              rw [div_pow, sq_abs]; norm_num
            have hq2 : (|c l| / 4) ^ 2 = (c l) ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
            rw [hq1, hq2]
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg1a
              (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ (c (l - 1)) ^ 2 / 16)
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg1b
              (by norm_num : (0 : ℝ) ≤ 4)) (by positivity : 0 ≤ (c l) ^ 2 / 16)
            have he2 : (c (l + (-2))) ^ 4 = (c (l - 2)) ^ 4 := by ring_nf
            have he1 : (c (l + (-1))) ^ 4 = (c (l - 1)) ^ 4 := by ring_nf
            have he0 : (c (l + 0)) ^ 4 = (c l) ^ 4 := by ring_nf
            rw [he2, he1, he0]
            nlinarith [sq_nonneg ((c (l - 1)) ^ 2 - (c (l - 2)) ^ 2),
              sq_nonneg ((c (l + 1)) ^ 2 - (c l) ^ 2),
              show 0 ≤ (c (l - 2)) ^ 4 by positivity,
              show 0 ≤ (c (l - 1)) ^ 4 by positivity,
              show 0 ≤ (c l) ^ 4 by positivity,
              show 0 ≤ (c (l + 1)) ^ 4 by positivity]
      _ = (∑ l ∈ J, (c (l + (-2))) ^ 4) + (∑ l ∈ J, (c (l + (-1))) ^ 4) +
            (∑ l ∈ J, (c (l + 0)) ^ 4) + (∑ l ∈ J, (c (l + 1)) ^ 4) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 4 * S4 := by
          linarith [hsum_shift4 (-2), hsum_shift4 (-1), hsum_shift4 0, hsum_shift4 1]
  · -- B₅ ≤ 2 * S4
    rw [rademacherSecondOrderB5ENN_def, ← Equiv.tsum_eq e]
    simp_rw [← Equiv.tsum_eq e, hp2_inv, hlint_g2_4,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    rw [tsum_comm, tsum_eq_sum (s := J) fun l hl ↦ by simp [hg2_zero_J hl]]
    have hpair_eval (l : ℤ) :
        (∑' k : ℤ, ENNReal.ofReal (16 * (g2 l k) ^ 4)) =
          ENNReal.ofReal (16 * (|c (l - 1)| / 4) ^ 4 + 16 * (|c l| / 4) ^ 4) := by
      let P : Finset ℤ := {l - 1, l + 1}
      have hne : l - 1 ≠ l + 1 := by omega
      rw [tsum_eq_sum (s := P) fun k hk ↦ by simp [hg2_zero_pair l k hk],
        Finset.sum_pair hne, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hv1 : g2 l (l - 1) = |c (l - 1)| / 4 := by simp [g2]
      have hv2 : g2 l (l + 1) = |c l| / 4 := by simp [g2, show l + 1 ≠ l - 1 by omega]
      rw [hv1, hv2]
    simp_rw [hpair_eval]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ l ∈ J, (16 * (|c (l - 1)| / 4) ^ 4 + 16 * (|c l| / 4) ^ 4)
        ≤ ∑ l ∈ J, ((c (l + (-1))) ^ 4 + (c (l + 0)) ^ 4) :=
          Finset.sum_le_sum fun l _ ↦ by
            have h1 : |c (l - 1)| ^ 4 = (c (l - 1)) ^ 4 := by
              rw [← abs_pow, abs_of_nonneg (by positivity)]
            have h2 : |c l| ^ 4 = (c l) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
            rw [div_pow, div_pow, h1, h2]
            have he1 : (c (l + (-1))) ^ 4 = (c (l - 1)) ^ 4 := by ring_nf
            have he0 : (c (l + 0)) ^ 4 = (c l) ^ 4 := by ring_nf
            rw [he1, he0]
            linarith [show 0 ≤ (c (l - 1)) ^ 4 by positivity, show 0 ≤ (c l) ^ 4 by positivity]
      _ = (∑ l ∈ J, (c (l + (-1))) ^ 4) + ∑ l ∈ J, (c (l + 0)) ^ 4 := Finset.sum_add_distrib
      _ ≤ 2 * S4 := by linarith [hsum_shift4 (-1), hsum_shift4 0]


/-! ### 5. Uniform 6th-Moment Inequality `(5.5)` and Theorem 5.5 -/

private lemma exists_trunc_var_pos {a : lp (fun _ : ℤ ↦ ℝ) 2} (ha : a ≠ 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      0 < ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (Equiv.intEquivNat.symm k)) ^ 2 ∧
      0 < ∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw := by
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  have hpos_tsum : 0 < ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 := by
    rw [← norm_sq_lp_two_eq_tsum a]; exact pow_pos (norm_pos_iff.mpr ha) 2
  have hs_nat : Summable (fun k : ℕ ↦ ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
    e.symm.summable_iff.mpr (summable_sq_of_lp_two a)
  have htend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) atTop
      (𝓝 (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)) := by
    rw [← Equiv.tsum_eq e.symm (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2)]
    exact hs_nat.hasSum.tendsto_sum_nat
  rcases Filter.eventually_atTop.mp
      ((tendsto_order.mp htend).1 ((1 / 2) * ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) (by linarith)) with
    ⟨N₁, hN₁⟩
  refine ⟨N₁, fun N hN ↦ ?_⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 :=
    lt_trans (by positivity) (hN₁ N hN)
  refine ⟨hsum_pos, ?_⟩
  classical
  let I : Finset ℤ := (Finset.range N).map e.symm.toEmbedding
  let c : ℤ → ℝ := fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0
  have heq : twoRunsTrunc a N = twoRunsFinSum I c := by
    ext x; simp only [twoRunsTrunc_apply, twoRunsFinSum_apply]
    congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
  have hlow := (sum_shifted_sq_bounds (I := I) (c := c) fun i hi ↦ by
    dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim).2.1
  have hc_sum : ∑ i ∈ I, (c i) ^ 2 = ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
    calc ∑ i ∈ I, (c i) ^ 2 = ∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      _ = ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
          simp only [I, Finset.sum_map, Equiv.coe_toEmbedding]
  rw [heq]
  rw [hc_sum] at hlow
  linarith

private lemma tendsto_normalized_trunc_toLp {a : lp (fun _ : ℤ ↦ ℝ) 2} (ha : a ≠ 0) :
    let σN : ℕ → ℝ := fun N ↦ Real.sqrt (∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw)
    Tendsto (fun N : ℕ ↦ (σN N)⁻¹ • (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)) atTop
      (𝓝 ((memLp_twoRunsNormalized a).toLp (twoRunsNormalized a))) := by
  let u : ℕ → Lp ℝ 2 symRademacherLaw :=
    fun N ↦ (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)
  let σN : ℕ → ℝ := fun N ↦ Real.sqrt (∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw)
  have hnorm_sq (N : ℕ) : ∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw = ‖u N‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_twoRunsTrunc a N).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have htend_σ : Tendsto σN atTop (𝓝 (Real.sqrt (twoRunsVar a))) := by
    have ht1 : Tendsto (fun N ↦ ‖u N‖ ^ 2) atTop (𝓝 (‖twoRunsCenteredLp a‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto _).comp (tendsto_twoRunsTrunc_toLp a)
    have hv : ‖twoRunsCenteredLp a‖ ^ 2 = twoRunsVar a := by
      rw [← variance_twoRunsCenteredLp_eq a, variance_eq_sub (Lp.memLp _),
        integral_twoRunsCenteredLp_eq_zero a, zero_pow two_ne_zero, sub_zero,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
    rw [← hv]
    simpa only [σN, hnorm_sq, Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp ht1
  have hσ_ne : Real.sqrt (twoRunsVar a) ≠ 0 := (Real.sqrt_pos.mpr (twoRunsVar_pos ha)).ne'
  have htend_smul := (htend_σ.inv₀ hσ_ne).smul (tendsto_twoRunsTrunc_toLp a)
  have hlim_eq : (Real.sqrt (twoRunsVar a))⁻¹ • twoRunsCenteredLp a =
      (memLp_twoRunsNormalized a).toLp (twoRunsNormalized a) := by
    ext1
    filter_upwards [Lp.coeFn_smul (Real.sqrt (twoRunsVar a))⁻¹ (twoRunsCenteredLp a),
      (memLp_twoRunsNormalized a).coeFn_toLp] with x h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, twoRunsNormalized_apply, div_eq_inv_mul]
  rwa [hlim_eq] at htend_smul

/-- **Uniform 6th-Moment Bound (`\eqref{SixthMomentTwoRuns}`, `main.tex:959-1006`)**:
for every nonzero `a ∈ ℓ²(ℤ)`, `(twoRunsNormalized a)^6` is integrable under `symRademacherLaw`
with expectation bounded by the universal constant `1024000` (independent of `a`). -/
theorem two_runs_sixth_moment_le {a : lp (fun _ : ℤ ↦ ℝ) 2} (ha : a ≠ 0) :
    Integrable (fun x ↦ (twoRunsNormalized a x) ^ 6) symRademacherLaw ∧
      ∫ x, (twoRunsNormalized a x) ^ 6 ∂symRademacherLaw ≤ 1024000 := by
  classical
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let σN : ℕ → ℝ := fun N ↦ Real.sqrt (∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw)
  let FN : ℕ → (ℕ → ℝ) → ℝ := fun N x ↦ (σN N)⁻¹ * twoRunsTrunc a N x
  let vLp : ℕ → Lp ℝ 2 symRademacherLaw :=
    fun N ↦ (σN N)⁻¹ • (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)
  let FLp : Lp ℝ 2 symRademacherLaw := (memLp_twoRunsNormalized a).toLp (twoRunsNormalized a)
  have htend_lp := tendsto_normalized_trunc_toLp ha
  have htend_inm : TendstoInMeasure symRademacherLaw (fun N ↦ (vLp N : (ℕ → ℝ) → ℝ)) atTop FLp :=
    tendstoInMeasure_of_tendsto_Lp htend_lp
  obtain ⟨ns, hns_mono, hns_ae⟩ := htend_inm.exists_seq_tendsto_ae
  obtain ⟨N₀, hN₀⟩ := exists_trunc_var_pos ha
  have hFN_ae_all : ∀ᵐ x ∂symRademacherLaw, ∀ m : ℕ, vLp (ns m) x = FN (ns m) x := by
    rw [ae_all_iff]
    intro m
    filter_upwards [Lp.coeFn_smul (σN (ns m))⁻¹
      ((memLp_twoRunsTrunc a (ns m)).toLp (twoRunsTrunc a (ns m))),
      (memLp_twoRunsTrunc a (ns m)).coeFn_toLp] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hFN_bdd (N : ℕ) (hN : N₀ ≤ N) :
      ∫⁻ x, ENNReal.ofReal ((FN N x) ^ 6) ∂symRademacherLaw ≤ ENNReal.ofReal 1024000 := by
    obtain ⟨hS_pos, hvar_pos⟩ := hN₀ N hN
    let I : Finset ℤ := (Finset.range N).map e.symm.toEmbedding
    let c : ℤ → ℝ := fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0
    have hc_supp : ∀ i ∉ I, c i = 0 := fun i hi ↦ by
      dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    have heq : twoRunsTrunc a N = twoRunsFinSum I c := by
      ext x; simp only [twoRunsTrunc_apply, twoRunsFinSum_apply]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    have h6 := twoRunsFinSum_sixth_moment_le hc_supp
    have hlow := (sum_shifted_sq_bounds hc_supp).2.1
    have hint6 : Integrable (fun x ↦ (FN N x) ^ 6) symRademacherLaw := by
      dsimp only [FN]
      simp_rw [mul_pow, heq]
      exact ((bdd_ae_memLp ((measurable_twoRunsFinSum I c).pow_const 6)
        (B := (∑ i ∈ I, |c i|) ^ 6) ((ae_abs_twoRunsFinSum_le I c).mono fun x hx ↦ by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 6) 1).integrable le_rfl).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint6
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [FN]
    simp_rw [mul_pow]
    rw [integral_const_mul, inv_pow]
    have hσ6 : (σN N) ^ 6 = (∫ x, (twoRunsFinSum I c x) ^ 2 ∂symRademacherLaw) ^ 3 := by
      dsimp only [σN]
      rw [heq, show (6 : ℕ) = 2 * 3 from rfl, pow_mul,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [hσ6, heq, inv_mul_le_iff₀ (pow_pos (heq ▸ hvar_pos) 3)]
    have hpow3 := pow_le_pow_left₀ (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hlow 3
    linarith [show ((1 / 16 : ℝ) * ∑ i ∈ I, (c i) ^ 2) ^ 3 * 1024000 =
      250 * (∑ i ∈ I, (c i) ^ 2) ^ 3 by ring]
  have hmeas_m (m : ℕ) : Measurable (fun x ↦ ENNReal.ofReal ((FN (ns m) x) ^ 6)) := by
    have hm_trunc : Measurable (twoRunsTrunc a (ns m)) := by
      let I : Finset ℤ := (Finset.range (ns m)).map e.symm.toEmbedding
      let c : ℤ → ℝ := fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0
      have heq : twoRunsTrunc a (ns m) = twoRunsFinSum I c := by
        ext x; simp only [twoRunsTrunc_apply, twoRunsFinSum_apply]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      rw [heq]; exact measurable_twoRunsFinSum I c
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul hm_trunc).pow_const 6)
  have hae_lim : ∀ᵐ x ∂symRademacherLaw,
      ENNReal.ofReal ((twoRunsNormalized a x) ^ 6) =
        liminf (fun m ↦ ENNReal.ofReal ((FN (ns m) x) ^ 6)) atTop := by
    filter_upwards [hns_ae, hFN_ae_all, (memLp_twoRunsNormalized a).coeFn_toLp] with x hlim hv hF
    have ht : Tendsto (fun m ↦ ENNReal.ofReal ((FN (ns m) x) ^ 6)) atTop
        (𝓝 (ENNReal.ofReal ((twoRunsNormalized a x) ^ 6))) := by
      have hcongr : (fun m ↦ vLp (ns m) x) = fun m ↦ FN (ns m) x := funext hv
      rw [hcongr, hF] at hlim
      exact (ENNReal.continuous_ofReal.comp (continuous_pow 6)).continuousAt.tendsto.comp hlim
    exact ht.liminf_eq.symm
  have hlint_le : ∫⁻ x, ENNReal.ofReal ((twoRunsNormalized a x) ^ 6) ∂symRademacherLaw ≤
      ENNReal.ofReal 1024000 := by
    calc ∫⁻ x, ENNReal.ofReal ((twoRunsNormalized a x) ^ 6) ∂symRademacherLaw
        = ∫⁻ x, liminf (fun m ↦ ENNReal.ofReal ((FN (ns m) x) ^ 6)) atTop ∂symRademacherLaw :=
          lintegral_congr_ae hae_lim
      _ ≤ liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal ((FN (ns m) x) ^ 6) ∂symRademacherLaw) atTop :=
          lintegral_liminf_le hmeas_m
      _ ≤ ENNReal.ofReal 1024000 := by
          refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
          rw [Filter.eventually_atTop]
          refine ⟨N₀, fun m hm ↦ hFN_bdd (ns m) (hm.trans (hns_mono.id_le m))⟩
  have hasm6 : AEStronglyMeasurable (fun x ↦ (twoRunsNormalized a x) ^ 6) symRademacherLaw :=
    (memLp_twoRunsNormalized a).aestronglyMeasurable.pow 6
  have hint_norm6 : Integrable (fun x ↦ (twoRunsNormalized a x) ^ 6) symRademacherLaw := by
    refine ⟨hasm6, ?_⟩
    have heq_lint : (∫⁻ x, ‖(twoRunsNormalized a x) ^ 6‖ₑ ∂symRademacherLaw) =
        ∫⁻ x, ENNReal.ofReal ((twoRunsNormalized a x) ^ 6) ∂symRademacherLaw :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [hasFiniteIntegral_def, heq_lint]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_norm6, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_norm6
    (Filter.Eventually.of_forall fun _ ↦ by positivity)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlint_le

/-- **`tsum` Form of Theorem 5.6 (`\label{Theorem:NU_TwoRuns}`, `main.tex:1009-1020`)**:
universal-constant non-uniform `(1 + |z|)⁻³` Kolmogorov Berry–Esseen bound for standardized
infinite weighted 2-runs `twoRunsNormalized a`. -/
theorem theorem_5_6_tsum :
    ∃ C > 0, ∀ {a : lp (fun _ : ℤ ↦ ℝ) 2}, a ≠ 0 → ∀ z : ℝ,
      |symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (C / (1 + |z|) ^ 3) *
          (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) / (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)) := by
  let C_stein : ℝ :=
    max (steinIndicatorDerivMomentConst 3 1024000) (steinIndicatorFactorMomentConst 3 1024000)
  let C_coeff : ℝ := 16 * ((Real.sqrt 15 / 2) * Real.sqrt 4 + (Real.sqrt 3 / 2) * Real.sqrt 2 +
    2 * Real.sqrt 8 + 2 * Real.sqrt 6 * Real.sqrt 4 + 2 * Real.sqrt 3 * Real.sqrt 2)
  let C : ℝ := C_stein * C_coeff + 1
  have hC_stein_nn : 0 ≤ C_stein :=
    (steinIndicatorDerivMomentConst_nonneg 3 1024000).trans (le_max_left _ _)
  have hC_coeff_nn : 0 ≤ C_coeff := by dsimp only [C_coeff]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; nlinarith
  refine ⟨C, hC_pos, ?_⟩
  intro a ha z
  classical
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let p := symRademacherParam
  let σN : ℕ → ℝ := fun N ↦ Real.sqrt (∫ x, (twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw)
  let FN : ℕ → (ℕ → ℝ) → ℝ := fun N x ↦ (σN N)⁻¹ * twoRunsTrunc a N x
  obtain ⟨N₀, hN₀⟩ := exists_trunc_var_pos ha
  have htrunc_be (N : ℕ) (hN : N₀ ≤ N) (z' : ℝ) :
      |symRademacherLaw.real {x | FN N x ≤ z'} - cdf (gaussianReal 0 1) z'| ≤
        (C / (1 + |z'|) ^ 3) *
          (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
            (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) := by
    obtain ⟨hSN_pos, hvarN_pos⟩ := hN₀ N hN
    have hσN_pos : 0 < σN N := Real.sqrt_pos.mpr hvarN_pos
    let I : Finset ℤ := (Finset.range N).map e.symm.toEmbedding
    let c : ℤ → ℝ := fun i ↦ if i ∈ I then (σN N)⁻¹ * (a : ℤ → ℝ) i else 0
    have hc_supp : ∀ i ∉ I, c i = 0 := fun i hi ↦ by
      dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    have hFN_eq : FN N = twoRunsFinSum I c := by
      ext x; dsimp only [FN]; simp only [twoRunsTrunc_apply, twoRunsFinSum_apply]
      rw [← mul_assoc, mul_comm (σN N)⁻¹ (1 / 4), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]; ring
    obtain ⟨hsob, hdiv_dom, hB1, hB2, hB3, hB4, hB5⟩ :=
      twoRunsFinSum_sobolev_div_and_secondOrder hc_supp
    have hmeanN : ∫ x, twoRunsFinSum I c x ∂(rademacherSeqLaw p) = 0 :=
      symRademacherLaw_def ▸ (twoRunsFinSum_mean_and_sq hc_supp).1
    have hvarN : Var[twoRunsFinSum I c; rademacherSeqLaw p] = 1 := by
      rw [← symRademacherLaw_def, ← hFN_eq]
      have hmem : MemLp (FN N) 2 symRademacherLaw := (memLp_twoRunsTrunc a N).const_mul _
      rw [variance_eq_sub hmem]
      have hm0 : ∫ x, FN N x ∂symRademacherLaw = 0 := by
        rw [hFN_eq, symRademacherLaw_def]; exact hmeanN
      rw [hm0, zero_pow two_ne_zero, sub_zero]
      dsimp only [FN]
      have hsq : (fun x ↦ ((σN N)⁻¹ * twoRunsTrunc a N x) ^ 2) =
          fun x ↦ ((σN N) ^ 2)⁻¹ * (twoRunsTrunc a N x) ^ 2 := by ext x; ring
      change ∫ x, ((σN N)⁻¹ * twoRunsTrunc a N x) ^ 2 ∂symRademacherLaw = 1
      rw [hsq, integral_const_mul, Real.sq_sqrt hvarN_pos.le, inv_mul_cancel₀ hvarN_pos.ne']
    have hint6 : Integrable (fun x ↦ (twoRunsFinSum I c x) ^ (2 * 3)) (rademacherSeqLaw p) := by
      rw [← symRademacherLaw_def]
      exact (bdd_ae_memLp ((measurable_twoRunsFinSum I c).pow_const 6)
        (B := (∑ i ∈ I, |c i|) ^ 6) ((ae_abs_twoRunsFinSum_le I c).mono fun x hx ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 6) 1).integrable le_rfl
    have hm6 : ∫ x, (twoRunsFinSum I c x) ^ (2 * 3) ∂(rademacherSeqLaw p) ≤ 1024000 := by
      rw [← symRademacherLaw_def]
      have h6 := twoRunsFinSum_sixth_moment_le hc_supp
      have hlow := (sum_shifted_sq_bounds hc_supp).2.1
      have h1 : ∫ x, (twoRunsFinSum I c x) ^ 2 ∂symRademacherLaw = 1 := by
        have hm0_sym : ∫ x, twoRunsFinSum I c x ∂symRademacherLaw = 0 := by
          rw [symRademacherLaw_def]; exact hmeanN
        have hmem_sym : MemLp (twoRunsFinSum I c) 2 symRademacherLaw := by
          rw [symRademacherLaw_def]; exact ((inRademacherSobolev_iff p _).mp hsob).1
        have hv : Var[twoRunsFinSum I c; symRademacherLaw] = 1 := by
          rw [symRademacherLaw_def]; exact hvarN
        rw [variance_eq_sub hmem_sym, hm0_sym, zero_pow two_ne_zero, sub_zero] at hv
        exact hv
      rw [h1] at hlow
      have hS2_le : ∑ i ∈ I, (c i) ^ 2 ≤ 16 := by linarith
      have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS2_le 3
      change ∫ x, (twoRunsFinSum I c x) ^ 6 ∂symRademacherLaw ≤ 1024000
      linarith [show 250 * (16 : ℝ) ^ 3 = 1024000 by norm_num]
    have h43 := theorem_4_3_combined symRademacherParam_mem_Ioo hsob hmeanN hvarN
      hdiv_dom.hasRademacherDiv
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB3)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB4)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB5)
      hint6 hm6 z'
    rw [hFN_eq, symRademacherLaw_def]
    refine h43.trans ?_
    let Sc4 : ℝ := ∑ i ∈ I, (c i) ^ 4
    have hSc4_nn : 0 ≤ Sc4 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB1_r : Real.sqrt (rademacherSecondOrderB1 p (twoRunsFinSum I c)) ≤
        Real.sqrt 4 * Real.sqrt Sc4 := by
      rw [← Real.sqrt_mul (by norm_num), rademacherSecondOrderB1_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hB1)
    have hB2_r : Real.sqrt (rademacherSecondOrderB2 p (twoRunsFinSum I c)) ≤
        Real.sqrt 2 * Real.sqrt Sc4 := by
      rw [← Real.sqrt_mul (by norm_num), rademacherSecondOrderB2_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hB2)
    have hB3_r : Real.sqrt (rademacherSecondOrderB3 p (twoRunsFinSum I c)) ≤
        Real.sqrt 8 * Real.sqrt Sc4 := by
      rw [← Real.sqrt_mul (by norm_num), rademacherSecondOrderB3_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hB3)
    have hB4_r : Real.sqrt (rademacherSecondOrderB4 p (twoRunsFinSum I c)) ≤
        Real.sqrt 4 * Real.sqrt Sc4 := by
      rw [← Real.sqrt_mul (by norm_num), rademacherSecondOrderB4_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hB4)
    have hB5_r : Real.sqrt (rademacherSecondOrderB5 p (twoRunsFinSum I c)) ≤
        Real.sqrt 2 * Real.sqrt Sc4 := by
      rw [← Real.sqrt_mul (by norm_num), rademacherSecondOrderB5_def]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hB5)
    have hSc4_le : Real.sqrt Sc4 ≤ 16 *
        (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
          (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) := by
      let c0 : ℤ → ℝ := fun i ↦ if i ∈ I then (a : ℤ → ℝ) i else 0
      have hc0_supp : ∀ i ∉ I, c0 i = 0 := fun i hi ↦ by
        dsimp only [c0]; exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
      have htrunc0 : twoRunsTrunc a N = twoRunsFinSum I c0 := by
        ext x; simp only [twoRunsTrunc_apply, twoRunsFinSum_apply]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [c0]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
      have hσ_ge : (1 / 16 : ℝ) * (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) ≤
          (σN N) ^ 2 := by
        dsimp only [σN]
        rw [Real.sq_sqrt hvarN_pos.le, htrunc0]
        have hlow := (sum_shifted_sq_bounds hc0_supp).2.1
        have hsum_eq : ∑ i ∈ I, (c0 i) ^ 2 =
            ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
          calc ∑ i ∈ I, (c0 i) ^ 2 = ∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 2 :=
                Finset.sum_congr rfl fun i hi ↦ by
                  dsimp only [c0]; rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
            _ = ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2 := by
                simp only [I, Finset.sum_map, Equiv.coe_toEmbedding]
        rwa [hsum_eq] at hlow
      have hSc4_eq : Sc4 = (∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 4) / ((σN N) ^ 2) ^ 2 := by
        calc Sc4 = ∑ i ∈ I, ((σN N)⁻¹ ^ 4 * ((a : ℤ → ℝ) i) ^ 4) :=
              Finset.sum_congr rfl fun i hi ↦ by
                dsimp only [c]
                rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, mul_pow]
          _ = (σN N)⁻¹ ^ 4 * ∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 4 := (Finset.mul_sum _ _ _).symm
          _ = (∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 4) / ((σN N) ^ 2) ^ 2 := by rw [inv_pow]; ring
      have hsum4_le : ∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 4 ≤ ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4 :=
        (summable_pow_four_of_lp_two a).sum_le_tsum I fun _ _ ↦ by positivity
      rw [hSc4_eq, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Real.sqrt_sq (sq_nonneg _)]
      have hnum := Real.sqrt_le_sqrt hsum4_le
      calc Real.sqrt (∑ i ∈ I, ((a : ℤ → ℝ) i) ^ 4) / (σN N) ^ 2
          ≤ Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              ((1 / 16 : ℝ) * ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
            div_le_div₀ (Real.sqrt_nonneg _) hnum (by positivity) hσ_ge
        _ = 16 * (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) := by ring
    have hsum_B : (Real.sqrt 15 / 2) * Real.sqrt (rademacherSecondOrderB1 p (twoRunsFinSum I c)) +
        (Real.sqrt 3 / 2) * Real.sqrt (rademacherSecondOrderB2 p (twoRunsFinSum I c)) +
        2 * Real.sqrt (rademacherSecondOrderB3 p (twoRunsFinSum I c)) +
        2 * Real.sqrt 6 * Real.sqrt (rademacherSecondOrderB4 p (twoRunsFinSum I c)) +
        2 * Real.sqrt 3 * Real.sqrt (rademacherSecondOrderB5 p (twoRunsFinSum I c)) ≤
        C_coeff * (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
          (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hB1_r (by positivity : 0 ≤ Real.sqrt 15 / 2)
      have h2 := mul_le_mul_of_nonneg_left hB2_r (by positivity : 0 ≤ Real.sqrt 3 / 2)
      have h3 := mul_le_mul_of_nonneg_left hB3_r (by norm_num : (0 : ℝ) ≤ 2)
      have h4 := mul_le_mul_of_nonneg_left hB4_r (by positivity : 0 ≤ 2 * Real.sqrt 6)
      have h5 := mul_le_mul_of_nonneg_left hB5_r (by positivity : 0 ≤ 2 * Real.sqrt 3)
      let K : ℝ := (Real.sqrt 15 / 2) * Real.sqrt 4 + (Real.sqrt 3 / 2) * Real.sqrt 2 +
        2 * Real.sqrt 8 + 2 * Real.sqrt 6 * Real.sqrt 4 + 2 * Real.sqrt 3 * Real.sqrt 2
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      have h6 := mul_le_mul_of_nonneg_left hSc4_le hK_nn
      have hK_mul : K * Real.sqrt Sc4 =
          (Real.sqrt 15 / 2) * (Real.sqrt 4 * Real.sqrt Sc4) +
            (Real.sqrt 3 / 2) * (Real.sqrt 2 * Real.sqrt Sc4) +
            2 * (Real.sqrt 8 * Real.sqrt Sc4) +
            2 * Real.sqrt 6 * (Real.sqrt 4 * Real.sqrt Sc4) +
            2 * Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt Sc4) := by
        dsimp only [K]; ring
      have hCK : C_coeff = 16 * K := rfl
      rw [hCK]
      have h6_eq : K * (16 * (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
          ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) =
          (16 * K) * (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
            ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) := by ring
      linarith
    have hpref := mul_le_mul_of_nonneg_left hsum_B
      (div_nonneg hC_stein_nn (by positivity : 0 ≤ (1 + |z'|) ^ 3))
    refine hpref.trans ?_
    have hr_nn : 0 ≤ Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
        (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
      div_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hc_le : C_stein * C_coeff / (1 + |z'|) ^ 3 ≤ C / (1 + |z'|) ^ 3 :=
      div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
    calc (C_stein / (1 + |z'|) ^ 3) * (C_coeff *
            (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2))
        = (C_stein * C_coeff / (1 + |z'|) ^ 3) *
            (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) := by ring
      _ ≤ (C / (1 + |z'|) ^ 3) *
            (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
          mul_le_mul_of_nonneg_right hc_le hr_nn
  -- Pass from `FN N` to `twoRunsNormalized a` in `L²` via Slutsky/Chebyshev + `ε → 0⁺`
  let R : ℝ := Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) / (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)
  have htend_inm_fn : TendstoInMeasure symRademacherLaw FN atTop (twoRunsNormalized a) := by
    have ht1 : TendstoInMeasure symRademacherLaw
        (fun N ↦ (((σN N)⁻¹ • (memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N) :
          Lp ℝ 2 symRademacherLaw) : (ℕ → ℝ) → ℝ))
        atTop ((memLp_twoRunsNormalized a).toLp (twoRunsNormalized a)) :=
      tendstoInMeasure_of_tendsto_Lp (tendsto_normalized_trunc_toLp ha)
    exact (ht1.congr' (Filter.Eventually.of_forall fun N ↦ by
        filter_upwards [Lp.coeFn_smul (σN N)⁻¹
          ((memLp_twoRunsTrunc a N).toLp (twoRunsTrunc a N)),
          (memLp_twoRunsTrunc a N).coeFn_toLp] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2])
      (memLp_twoRunsNormalized a).coeFn_toLp)
  have htend_prob_err {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun N ↦ symRademacherLaw.real {x | ε ≤ |FN N x - twoRunsNormalized a x|}) atTop
        (𝓝 0) := by
    have hm := (tendstoInMeasure_iff_measureReal_norm.mp htend_inm_fn) ε hε
    refine hm.congr fun N ↦ congrArg symRademacherLaw.real ?_
    ext x
    simp only [Real.norm_eq_abs]
  have hs_nat : Summable (fun k : ℕ ↦ ((a : ℤ → ℝ) (e.symm k)) ^ 2) :=
    e.symm.summable_iff.mpr (summable_sq_of_lp_two a)
  have htend_S : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2) atTop
      (𝓝 (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2)) := by
    rw [← Equiv.tsum_eq e.symm (fun i : ℤ ↦ ((a : ℤ → ℝ) i) ^ 2)]
    exact hs_nat.hasSum.tendsto_sum_nat
  have hS_ne : (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2) ≠ 0 := by
    rw [← norm_sq_lp_two_eq_tsum a]; exact (pow_pos (norm_pos_iff.mpr ha) 2).ne'
  have htend_rate : Tendsto (fun N ↦ Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
      (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) atTop (𝓝 R) :=
    tendsto_const_nhds.div htend_S hS_ne
  have heps_upper {ε : ℝ} (hε : 0 < ε) :
      symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} - cdf (gaussianReal 0 1) z ≤
        (C / (1 + |z + ε|) ^ 3) * R +
          (cdf (gaussianReal 0 1) (z + ε) - cdf (gaussianReal 0 1) z) := by
    have hstepN : ∀ᶠ N in atTop,
        symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} - cdf (gaussianReal 0 1) z ≤
          (C / (1 + |z + ε|) ^ 3) *
            (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) +
          (cdf (gaussianReal 0 1) (z + ε) - cdf (gaussianReal 0 1) z) +
          symRademacherLaw.real {x | ε ≤ |FN N x - twoRunsNormalized a x|} := by
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hsub : {x | twoRunsNormalized a x ≤ z} ⊆
          {x | FN N x ≤ z + ε} ∪ {x | ε ≤ |FN N x - twoRunsNormalized a x|} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        by_cases h1 : FN N x ≤ z + ε
        · exact Or.inl h1
        · exact Or.inr (le_trans (by linarith) (le_abs_self _))
      have hm := (measureReal_mono (μ := symRademacherLaw) hsub
        (measure_ne_top symRademacherLaw _)).trans (measureReal_union_le _ _)
      have hb := (le_abs_self _).trans (htrunc_be N hN (z + ε))
      linarith
    have htend_rhs := ((htend_rate.const_mul (C / (1 + |z + ε|) ^ 3)).add
      (tendsto_const_nhds (x := cdf (gaussianReal 0 1) (z + ε) - cdf (gaussianReal 0 1) z))).add
      (htend_prob_err hε)
    simpa only [add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hstepN
  have heps_lower {ε : ℝ} (hε : 0 < ε) :
      cdf (gaussianReal 0 1) z - symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} ≤
        (C / (1 + |z - ε|) ^ 3) * R +
          (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - ε)) := by
    have hstepN : ∀ᶠ N in atTop,
        cdf (gaussianReal 0 1) z - symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} ≤
          (C / (1 + |z - ε|) ^ 3) *
            (Real.sqrt (∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4) /
              (∑ k ∈ Finset.range N, ((a : ℤ → ℝ) (e.symm k)) ^ 2)) +
          (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - ε)) +
          symRademacherLaw.real {x | ε ≤ |FN N x - twoRunsNormalized a x|} := by
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hsub : {x | FN N x ≤ z - ε} ⊆
          {x | twoRunsNormalized a x ≤ z} ∪ {x | ε ≤ |FN N x - twoRunsNormalized a x|} :=
        fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
          by_cases h1 : twoRunsNormalized a x ≤ z
          · exact Or.inl h1
          · exact Or.inr (le_trans (by linarith) (neg_le_abs _))
      have hm := (measureReal_mono (μ := symRademacherLaw) hsub
        (measure_ne_top symRademacherLaw _)).trans (measureReal_union_le _ _)
      have hb := (neg_le_abs _).trans (htrunc_be N hN (z - ε))
      linarith
    have htend_rhs := ((htend_rate.const_mul (C / (1 + |z - ε|) ^ 3)).add
      (tendsto_const_nhds (x := cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - ε)))).add
      (htend_prob_err hε)
    simpa only [add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hstepN
  have hcdf_cont : ContinuousAt (cdf (gaussianReal 0 1)) z :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
  have hseq_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hseq_tend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} - cdf (gaussianReal 0 1) z ≤
      (C / (1 + |z|) ^ 3) * R := by
    have ht1 : Tendsto (fun m : ℕ ↦ z + 1 / ((m : ℝ) + 1)) atTop (𝓝 z) := by
      simpa only [add_zero] using tendsto_const_nhds.add hseq_tend
    have ht_den : Tendsto (fun m : ℕ ↦ (1 + |z + 1 / ((m : ℝ) + 1)|) ^ 3) atTop
        (𝓝 ((1 + |z|) ^ 3)) :=
      ((continuous_const.add continuous_abs).pow 3).continuousAt.tendsto.comp ht1
    have ht_main : Tendsto (fun m : ℕ ↦
        (C / (1 + |z + 1 / ((m : ℝ) + 1)|) ^ 3) * R +
          (cdf (gaussianReal 0 1) (z + 1 / ((m : ℝ) + 1)) - cdf (gaussianReal 0 1) z)) atTop
        (𝓝 ((C / (1 + |z|) ^ 3) * R)) := by
      have hq : Tendsto (fun m : ℕ ↦ (C / (1 + |z + 1 / ((m : ℝ) + 1)|) ^ 3) * R) atTop
          (𝓝 ((C / (1 + |z|) ^ 3) * R)) :=
        (tendsto_const_nhds.div ht_den (by positivity)).mul tendsto_const_nhds
      have hcdf_m : Tendsto (fun m : ℕ ↦
          cdf (gaussianReal 0 1) (z + 1 / ((m : ℝ) + 1)) - cdf (gaussianReal 0 1) z) atTop
          (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) z)) :=
        (hcdf_cont.tendsto.comp ht1).sub tendsto_const_nhds
      simpa only [sub_self, add_zero] using hq.add hcdf_m
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_main
      (Filter.Eventually.of_forall fun m ↦ heps_upper (hseq_pos m))
  have hlow : cdf (gaussianReal 0 1) z - symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} ≤
      (C / (1 + |z|) ^ 3) * R := by
    have ht1 : Tendsto (fun m : ℕ ↦ z - 1 / ((m : ℝ) + 1)) atTop (𝓝 z) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hseq_tend
    have ht_den : Tendsto (fun m : ℕ ↦ (1 + |z - 1 / ((m : ℝ) + 1)|) ^ 3) atTop
        (𝓝 ((1 + |z|) ^ 3)) :=
      ((continuous_const.add continuous_abs).pow 3).continuousAt.tendsto.comp ht1
    have ht_main : Tendsto (fun m : ℕ ↦
        (C / (1 + |z - 1 / ((m : ℝ) + 1)|) ^ 3) * R +
          (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - 1 / ((m : ℝ) + 1)))) atTop
        (𝓝 ((C / (1 + |z|) ^ 3) * R)) := by
      have hq : Tendsto (fun m : ℕ ↦ (C / (1 + |z - 1 / ((m : ℝ) + 1)|) ^ 3) * R) atTop
          (𝓝 ((C / (1 + |z|) ^ 3) * R)) :=
        (tendsto_const_nhds.div ht_den (by positivity)).mul tendsto_const_nhds
      have hcdf_m : Tendsto (fun m : ℕ ↦
          cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (z - 1 / ((m : ℝ) + 1))) atTop
          (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) z)) :=
        tendsto_const_nhds.sub (hcdf_cont.tendsto.comp ht1)
      simpa only [sub_self, add_zero] using hq.add hcdf_m
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht_main
      (Filter.Eventually.of_forall fun m ↦ heps_lower (hseq_pos m))
  exact abs_sub_le_iff.mpr ⟨hup, hlow⟩

/-- **Theorem 5.6 (`\label{Theorem:NU_TwoRuns}`, `main.tex:1009-1020`, `ℓ⁴(ℤ)`/`ℓ²(ℤ)` Norm Form)**:
for standardized infinite weighted 2-runs `F = twoRunsNormalized a` (`a ∈ ℓ²(ℤ)`, `a ≠ 0`),
`|P(F ≤ z) - Φ(z)| ≤ (C / (1 + |z|) ^ 3) * (‖a‖_{ℓ⁴(ℤ)}^2 / ‖a‖_{ℓ²(ℤ)}^2)` for all `z ∈ ℝ` with
a universal constant `C > 0`. -/
theorem theorem_5_6 :
    ∃ C > 0, ∀ {a : lp (fun _ : ℤ ↦ ℝ) 2}, a ≠ 0 → ∀ z : ℝ,
      |symRademacherLaw.real {x | twoRunsNormalized a x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (C / (1 + |z|) ^ 3) * (‖twoRunsCoeffFourth a‖ ^ 2 / ‖a‖ ^ 2) := by
  obtain ⟨C, hC, hthm⟩ := theorem_5_6_tsum
  refine ⟨C, hC, fun ha z ↦ ?_⟩
  rw [twoRunsCoeffFourth_norm_sq_div_norm_sq]
  exact hthm ha z

/-- **Sequence-Indexed Form of Theorem 5.6 (`main.tex:947-951, 1009-1020`)**:
for any sequence `(a^{(n)})_{n ∈ ℕ}` of nonzero doubly-infinite square-summable coefficient
sequences, `F_n = twoRunsNormalized (a n)` satisfies Theorem 5.6 uniformly across all `n ∈ ℕ` and
`z ∈ ℝ`. -/
theorem theorem_5_6_sequence (a : ℕ → lp (fun _ : ℤ ↦ ℝ) 2) (ha : ∀ n, a n ≠ 0) :
    ∃ C > 0, ∀ (n : ℕ) (z : ℝ),
      |symRademacherLaw.real {x | twoRunsNormalized (a n) x ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (C / (1 + |z|) ^ 3) * (‖twoRunsCoeffFourth (a n)‖ ^ 2 / ‖a n‖ ^ 2) := by
  obtain ⟨C, hC, hthm⟩ := theorem_5_6
  exact ⟨C, hC, fun n z ↦ hthm (ha n) z⟩

/-- **Non-Vacuity Witness for Theorem 5.6 (Doubly-Infinite Geometric Sequence)**:
exhibits `a ∈ ℓ²(ℤ)` with `a_i > 0` for every `i ∈ ℤ` (infinitely many active coordinates in both
directions), satisfying `a ≠ 0`, `∫ F = 0`, `Var(F) = 1`, and
`0 < ‖a‖_{ℓ⁴(ℤ)}^2 / ‖a‖ ^ 2`. -/
theorem exists_theorem_5_6_witness :
    ∃ a : lp (fun _ : ℤ ↦ ℝ) 2,
      (∀ i : ℤ, 0 < (a : ℤ → ℝ) i) ∧
      a ≠ 0 ∧
      ∫ x, twoRunsNormalized a x ∂symRademacherLaw = 0 ∧
      Var[twoRunsNormalized a; symRademacherLaw] = 1 ∧
      0 < ‖twoRunsCoeffFourth a‖ ^ 2 / ‖a‖ ^ 2 := by
  let g : ℤ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (Equiv.intEquivNat i)
  have hg_pos (i : ℤ) : 0 < g i := pow_pos (by norm_num) _
  have hsum_g2 : Summable (fun i : ℤ ↦ ‖g i‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hgeom : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine (Equiv.intEquivNat.summable_iff.mpr hgeom).congr fun k ↦ ?_
    dsimp only [Function.comp_apply, g]
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm, pow_mul]
    norm_num
  let a : lp (fun _ : ℤ ↦ ℝ) 2 := ⟨g, memℓp_gen hsum_g2⟩
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have happ : (a : ℤ → ℝ) 0 = 0 := by rw [h0]; rfl
    exact (hg_pos 0).ne' happ
  refine ⟨a, hg_pos, ha_ne, integral_twoRunsNormalized_eq_zero a,
    variance_twoRunsNormalized_eq_one ha_ne, ?_⟩
  rw [twoRunsCoeffFourth_norm_sq_div_norm_sq a]
  have hpos4 : 0 < ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 4 :=
    (summable_pow_four_of_lp_two a).tsum_pos (fun _ ↦ by positivity) 0
      (by change 0 < (g 0) ^ 4; exact pow_pos (hg_pos 0) 4)
  have hpos2 : 0 < ∑' i : ℤ, ((a : ℤ → ℝ) i) ^ 2 := by
    rw [← norm_sq_lp_two_eq_tsum a]; exact pow_pos (norm_pos_iff.mpr ha_ne) 2
  exact div_pos (Real.sqrt_pos.mpr hpos4) hpos2

end Papers.arxiv_2409_09439

end
