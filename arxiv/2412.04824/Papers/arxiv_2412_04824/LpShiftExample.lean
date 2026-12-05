/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.Defs
public import Papers.arxiv_2412_04824.ProjectionProperty
public import Papers.arxiv_2412_04824.LpShiftOperators

/-!
# Left and Right Spectra of the $\ell^p$ Shift and Diagonal $q$-Operator (`arXiv:2412.04824`)

Assembles the left-spectrum annulus bounds, finiteness of the right spectrum, and exact
determination of the right spectrum and its Słodkowski invariants for the shift `lpShift p`
and compact diagonal $q$-operator `lpDiagQ p q` on $\ell^p(\mathbb{N}, \mathbb{C})$.

## Source correspondence
`main.tex` (lines 1139–1389):
- `propEx1` (`proposition_propEx1`): left-complex cohomology on the annulus
  $1 < |\lambda| \le |q|^{-1}$, the annulus containment
  $\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1 \subseteq \sigma_l(T, S) \subseteq
  \mathbb{D}_{|q|^{-1}}$, and $(0, 0) \notin \sigma(T, S)$.
- `corRSQ` (`corollary_corRSQ`): finiteness bound
  $\sigma_r(T, S) \subseteq \{q^m, q^{m-1}, \dots, q, 1\}$ for some $m \ge 0$.
- `propEx2` (`proposition_propEx2`): $\sigma_r(T, S) = \{1\}$, cohomology and Fredholmness of
  $\mathcal{R}_1(T, S)$, and the Słodkowski spectra $\sigma_r^{\pi, m}(T, S)$ and
  $\sigma_r^{\delta, n}(T, S)$ (together with their vertical slices $\sigma_y^{\pi, m}$ and
  $\sigma_y^{\delta, n}$).
-/

public section

namespace Papers.arxiv_2412_04824

open Filter Topology
open scoped ENNReal Pointwise

section LeftSpectrumExample

noncomputable section

/-- Scaling a closed centered disk by a nonzero complex scalar `c` multiplies its radius by
`‖c‖`. -/
theorem smul_closedDisk {c : ℂ} (hc : c ≠ 0) (r : ℝ) :
    c • closedDisk r = closedDisk (‖c‖ * r) := by
  ext z
  rw [Set.mem_smul_set]
  simp only [mem_closedDisk_iff, smul_eq_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg c)
  · intro hz
    refine ⟨c⁻¹ * z, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩
    rw [norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hc)).mpr hz

/-- Rescaling the closed unit disk by `q⁻¹` produces the closed disk of radius `‖q‖⁻¹`. -/
theorem inv_smul_closedDisk_one {q : ℂ} (hq0 : q ≠ 0) :
    q⁻¹ • closedDisk 1 = closedDisk (‖q‖⁻¹) := by
  rw [smul_closedDisk (inv_ne_zero hq0) 1, norm_inv, mul_one]

/-- The spectrum of `q⁻¹ • lpShift p` is the closed disk of radius `‖q‖⁻¹`. -/
theorem spectrum_inv_smul_lpShift (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq0 : q ≠ 0) :
    spectrum ℂ (q⁻¹ • lpShift p) = closedDisk (‖q‖⁻¹) := by
  have hunit : q⁻¹ • lpShift p = Units.mk0 q⁻¹ (inv_ne_zero hq0) • lpShift p := rfl
  rw [hunit, spectrum.unit_smul_eq_smul, spectrum_lpShift_eq_closedDisk]
  exact inv_smul_closedDisk_one hq0

/-- Upper inclusion $\sigma_l(T, S) \subseteq \mathbb{D}_{|q|^{-1}}$ for $\|q\| \le 1$,
$q \neq 0$. -/
theorem leftSpectrum_subset_closedDisk (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hq0 : q ≠ 0) :
    leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) ⊆
      closedDisk (‖q‖⁻¹) := by
  refine (leftSpectrum_subset_union q (lpShift p) (lpDiagQ p q hq)
    (lpShift_comp_lpDiagQ p hq hq0)).trans ?_
  rw [spectrum_lpShift_eq_closedDisk p, spectrum_inv_smul_lpShift p hq0]
  refine Set.union_subset ?_ Set.Subset.rfl
  intro z hz
  rw [mem_closedDisk_iff] at hz ⊢
  exact hz.trans ((one_le_inv₀ (norm_pos_iff.mpr hq0)).mpr hq)

/-- Zero does not belong to the left spectrum $\sigma_l(T, S)$ of the shift–diagonal pair. -/
theorem zero_notMem_leftSpectrum (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hq0 : q ≠ 0) :
    (0 : ℂ) ∉ leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) := by
  intro h0
  apply zero_zero_notMem_jointSpectrum p hq hq0
  have hmem : ((0 : ℂ), (0 : ℂ)) ∈
      sigmaX q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) hq0 := by
    rw [sigmaX_eq_leftSpectrum_prod]
    exact ⟨0, h0, rfl⟩
  rw [sigmaX_def] at hmem
  exact hmem.1

/-- Some open ball centered at the origin is disjoint from $\sigma_l(T, S)$. -/
theorem exists_ball_disjoint_leftSpectrum (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hq0 : q ≠ 0) :
    ∃ ε > 0, Disjoint
      (leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0))
      (Metric.ball 0 ε) := by
  have h0 : (0 : ℂ) ∉
      leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) :=
    zero_notMem_leftSpectrum p hq hq0
  have hopen : IsOpen
      (leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0))ᶜ :=
    (isCompact_leftSpectrum q (lpShift p) (lpDiagQ p q hq)
      (lpShift_comp_lpDiagQ p hq hq0)).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  exact ⟨ε, hε, Set.disjoint_left.mpr fun z hz hzb ↦ hball hzb hz⟩

/-- Left-spectrum bounds and non-membership of `(0, 0)` for the shift–diagonal pair `(T, S)` on
$\ell^p$ with $1 \le p < \infty$, $q \neq 0$, and $\|q\| < 1$:
- for $1 < |\lambda| \le |q|^{-1}$, $H^0(\mathcal{L}_\lambda) = H^2(\mathcal{L}_\lambda) = \{0\}$
  and $H^1(\mathcal{L}_\lambda) \neq \{0\}$;
- $\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1 \subseteq \sigma_l(T, S) \subseteq
  \mathbb{D}_{|q|^{-1}}$;
- $(0, 0) \notin \sigma(T, S)$. -/
theorem proposition_propEx1 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    (∀ {lam : ℂ}, 1 < ‖lam‖ → ‖lam‖ ≤ ‖q‖⁻¹ →
      Subsingleton (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H0 ∧
      Subsingleton (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H2 ∧
      Nontrivial (leftComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) lam).H1) ∧
    (closedDisk (‖q‖⁻¹) \ closedDisk 1 ⊆
      leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0)) ∧
    (leftSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) ⊆ closedDisk (‖q‖⁻¹)) ∧
    (((0 : ℂ), (0 : ℂ)) ∉
      jointSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0) := by
  refine ⟨fun hgt hle ↦ ?_,
    annulus_subset_leftSpectrum p hp_top hq_lt.le hq0,
    leftSpectrum_subset_closedDisk p hq_lt.le hq0,
    zero_zero_notMem_jointSpectrum p hq_lt.le hq0⟩
  exact ⟨subsingleton_leftComplex_H0 p hq_lt.le hq0 _,
    subsingleton_leftComplex_H2 p hq_lt.le hq0 hgt,
    nontrivial_leftComplex_H1 p hp_top hq_lt.le hq0 hgt hle⟩

end

end LeftSpectrumExample

section RightSpectrumFiniteness

noncomputable section

/-- For $\|q\| < 1$ and $q \neq 0$, the spectrum of $q S$ is contained in
$\{0\} \cup \{q^n : n \in \mathbb{N}\}$. -/
theorem spectrum_smul_lpDiagQ_subset (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    spectrum ℂ (q • lpDiagQ p q hq_lt.le) ⊆ {0} ∪ Set.range (fun n : ℕ ↦ q ^ n) := by
  have hunit : q • lpDiagQ p q hq_lt.le = Units.mk0 q hq0 • lpDiagQ p q hq_lt.le := rfl
  rw [hunit, spectrum.unit_smul_eq_smul, spectrum_lpDiagQ p hq_lt]
  rintro w ⟨z, hz, rfl⟩
  change q * z ∈ {0} ∪ Set.range (fun n : ℕ ↦ q ^ n)
  rcases hz with rfl | ⟨n, rfl⟩
  · exact Or.inl (mul_zero q)
  · exact Or.inr ⟨n + 1, pow_succ' q n⟩

/-- For $\|q\| < 1$ and $q \neq 0$, $\sigma_r(T, S) \subseteq \{0\} \cup \{q^n : n \in
\mathbb{N}\}$. -/
theorem rightSpectrum_subset_singleton_or_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 ⊆
      {0} ∪ Set.range (fun n : ℕ ↦ q ^ n) := by
  refine (rightSpectrum_subset_union q (lpShift p) (lpDiagQ p q hq_lt.le)
    (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0).trans ?_
  rw [spectrum_lpDiagQ p hq_lt]
  exact Set.union_subset Set.Subset.rfl (spectrum_smul_lpDiagQ_subset p hq0 hq_lt)

/-- Zero does not belong to the right spectrum $\sigma_r(T, S)$ of the shift–diagonal pair. -/
theorem zero_notMem_rightSpectrum (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hq0 : q ≠ 0) :
    (0 : ℂ) ∉ rightSpectrum q (lpShift p) (lpDiagQ p q hq)
      (lpShift_comp_lpDiagQ p hq hq0) hq0 := by
  intro h0
  apply zero_zero_notMem_jointSpectrum p hq hq0
  have hmem : ((0 : ℂ), (0 : ℂ)) ∈
      sigmaY q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) hq0 := by
    rw [sigmaY_eq_rightSpectrum_prod]
    exact ⟨0, h0, rfl⟩
  rw [sigmaY_def] at hmem
  exact hmem.1

/-- Finiteness of the right spectrum for $\|q\| < 1$ and $q \neq 0$:
$\sigma_r(T, S) \subseteq \{1, q, \dots, q^m\}$ for some $m \in \mathbb{N}$. -/
theorem corollary_corRSQ (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) :
    ∃ m : ℕ,
      rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 ⊆
        ((Finset.range (m + 1)).image (fun k : ℕ ↦ q ^ k) : Set ℂ) := by
  have h0 : (0 : ℂ) ∉
      rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 :=
    zero_notMem_rightSpectrum p hq_lt.le hq0
  have hopen : IsOpen
      (rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0)ᶜ :=
    (isCompact_rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
      (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0).isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have htend : Tendsto (fun n : ℕ ↦ ‖q ^ n‖) atTop (𝓝 0) := by
    simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq_lt
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨m, fun μ hμ ↦ ?_⟩
  rcases rightSpectrum_subset_singleton_or_pow p hq0 hq_lt hμ with rfl | ⟨k, rfl⟩
  · exact absurd hμ h0
  · have hge : ε ≤ ‖q ^ k‖ := by
      by_contra hlt
      exact hball (Metric.mem_ball.mpr (by simpa [dist_zero_right] using not_le.mp hlt)) hμ
    have hk : k < m + 1 := by
      by_contra hnot
      have hkm : m ≤ k := by omega
      have hlt : ‖q ^ k‖ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hm k hkm
      linarith
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)

end

end RightSpectrumFiniteness

section RightSpectrumExact

noncomputable section

/-- Vertical spectral slice identity $\sigma_y(T, S) = \{(0, 1)\}$ for the shift–diagonal pair. -/
theorem sigmaY_lpShift_lpDiagQ_eq_singleton (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq : ‖q‖ ≤ 1)
    (hq0 : q ≠ 0) :
    sigmaY q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) hq0 =
      {((0 : ℂ), (1 : ℂ))} := by
  rw [sigmaY_eq_rightSpectrum_prod, rightSpectrum_eq_singleton_one p hq hq0, Set.image_singleton]

private lemma mem_slodkowskiPi_quantumKoszul_iff_right {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (n : ℕ)
    (mu : ℂ) :
    (⟨((0 : ℂ), mu), by simp⟩ : cxy) ∈
        BanachComplex.slodkowskiPi (quantumKoszulComplex q T S hTS hq0) n ↔
      mu ∈ BanachComplex.slodkowskiPi (rightComplex q T S hTS hq0) n := by
  have hiso := quantumKoszulComplexRightIso q T S hTS hq0 mu
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · simp only [BanachComplex.slodkowskiPi_zero, Set.mem_ofPred_eq]
    exact or_congr hiso.equivH0.toEquiv.nontrivial_congr
      (not_congr hiso.isClosed_range_d0_iff)
  · simp only [BanachComplex.slodkowskiPi_one, Set.mem_ofPred_eq]
    exact or_congr hiso.equivH0.toEquiv.nontrivial_congr
      (or_congr hiso.equivH1.toEquiv.nontrivial_congr (not_congr hiso.isClosed_range_d1_iff))
  · simp only [BanachComplex.slodkowskiPi_of_two_le _ hn2, Set.mem_ofPred_eq]
    exact not_congr hiso.isExact_iff

private lemma mem_slodkowskiDelta_quantumKoszul_iff_right {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (n : ℕ)
    (mu : ℂ) :
    (⟨((0 : ℂ), mu), by simp⟩ : cxy) ∈
        BanachComplex.slodkowskiDelta (quantumKoszulComplex q T S hTS hq0) n ↔
      mu ∈ BanachComplex.slodkowskiDelta (rightComplex q T S hTS hq0) n := by
  have hiso := quantumKoszulComplexRightIso q T S hTS hq0 mu
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n) with rfl | rfl | rfl | hn
  · simp only [BanachComplex.slodkowskiDelta_zero, Set.mem_ofPred_eq]
    exact not_congr hiso.isExact_iff
  · simp only [BanachComplex.slodkowskiDelta_one, Set.mem_ofPred_eq]
    exact or_congr hiso.equivH1.toEquiv.nontrivial_congr hiso.equivH2.toEquiv.nontrivial_congr
  · simp only [BanachComplex.slodkowskiDelta_two, Set.mem_ofPred_eq]
    exact hiso.equivH2.toEquiv.nontrivial_congr
  · simp only [BanachComplex.slodkowskiDelta_of_two_lt _ hn, Set.mem_empty_iff_false]

private lemma jointSlodkowskiPi_inter_cy_eq_right {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (n : ℕ) :
    jointSlodkowskiPi q T S hTS hq0 n ∩ cy =
      (fun mu ↦ ((0 : ℂ), mu)) '' rightSlodkowskiPi q T S hTS hq0 n := by
  ext z
  simp only [jointSlodkowskiPi_def, rightSlodkowskiPi_def, Set.mem_inter_iff, Set.mem_image,
    mem_cy_iff, Subtype.exists]
  constructor
  · rintro ⟨⟨w, hw, hmem, rfl⟩, hz1⟩
    refine ⟨w.2, ?_, Prod.ext hz1.symm rfl⟩
    rw [← mem_slodkowskiPi_quantumKoszul_iff_right]
    have hw_eq : (⟨((0 : ℂ), w.2), by simp⟩ : cxy) = ⟨w, hw⟩ :=
      Subtype.ext (Prod.ext hz1.symm rfl)
    rwa [hw_eq]
  · rintro ⟨mu, hmem, rfl⟩
    exact ⟨⟨(0, mu), by simp,
      (mem_slodkowskiPi_quantumKoszul_iff_right q T S hTS hq0 n mu).mpr hmem, rfl⟩, rfl⟩

private lemma jointSlodkowskiDelta_inter_cy_eq_right {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    (q : ℂ) (T S : X →L[ℂ] X) (hTS : T.comp S = q⁻¹ • S.comp T) (hq0 : q ≠ 0) (n : ℕ) :
    jointSlodkowskiDelta q T S hTS hq0 n ∩ cy =
      (fun mu ↦ ((0 : ℂ), mu)) '' rightSlodkowskiDelta q T S hTS hq0 n := by
  ext z
  simp only [jointSlodkowskiDelta_def, rightSlodkowskiDelta_def, Set.mem_inter_iff, Set.mem_image,
    mem_cy_iff, Subtype.exists]
  constructor
  · rintro ⟨⟨w, hw, hmem, rfl⟩, hz1⟩
    refine ⟨w.2, ?_, Prod.ext hz1.symm rfl⟩
    rw [← mem_slodkowskiDelta_quantumKoszul_iff_right]
    have hw_eq : (⟨((0 : ℂ), w.2), by simp⟩ : cxy) = ⟨w, hw⟩ :=
      Subtype.ext (Prod.ext hz1.symm rfl)
    rwa [hw_eq]
  · rintro ⟨mu, hmem, rfl⟩
    exact ⟨⟨(0, mu), by simp,
      (mem_slodkowskiDelta_quantumKoszul_iff_right q T S hTS hq0 n mu).mpr hmem, rfl⟩, rfl⟩

/-- Vertical slice $\sigma_y^{\pi, 0}(T, S) = \varnothing$ for the shift–diagonal pair. -/
theorem jointSlodkowskiPi_lpShift_lpDiagQ_zero_inter_cy (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ}
    (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) :
    jointSlodkowskiPi q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) hq0 0 ∩ cy =
      ∅ := by
  rw [jointSlodkowskiPi_inter_cy_eq_right, rightSlodkowskiPi_zero_eq_empty p hq hq0,
    Set.image_empty]

/-- Vertical slice $\sigma_y^{\pi, m}(T, S) = \{(0, 1)\}$ for all $m \ge 1$. -/
theorem jointSlodkowskiPi_lpShift_lpDiagQ_inter_cy (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ}
    (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    jointSlodkowskiPi q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) hq0 m ∩ cy =
      {((0 : ℂ), (1 : ℂ))} := by
  rw [jointSlodkowskiPi_inter_cy_eq_right, rightSlodkowskiPi_eq_singleton_one p hq hq0 hm,
    Set.image_singleton]

/-- Vertical slice $\sigma_y^{\delta, n}(T, S) = \{(0, 1)\}$ for all $n \le 2$. -/
theorem jointSlodkowskiDelta_lpShift_lpDiagQ_inter_cy (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ}
    (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) {n : ℕ} (hn : n ≤ 2) :
    jointSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq)
        (lpShift_comp_lpDiagQ p hq hq0) hq0 n ∩ cy =
      {((0 : ℂ), (1 : ℂ))} := by
  rw [jointSlodkowskiDelta_inter_cy_eq_right, rightSlodkowskiDelta_eq_singleton_one p hq hq0 hn,
    Set.image_singleton]

/-- Exact determination of the right spectrum $\sigma_r(T, S) = \{1\}$ (and $\sigma_y(T, S) =
\{(0, 1)\}$), cohomology of $\mathcal{R}_1(T, S)$ ($H^0 = \{0\}$, $H^1 \simeq \mathbb{C}$,
$H^2 \simeq \mathbb{C}$), non-exactness and Fredholmness of $\mathcal{R}_1(T, S)$, and the
right Słodkowski spectra $\sigma_r^{\pi, m}$ and $\sigma_r^{\delta, n}$. -/
theorem proposition_propEx2 (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℂ} (hq0 : q ≠ 0)
    (hq_lt : ‖q‖ < 1) :
    sigmaY q (lpShift p) (lpDiagQ p q hq_lt.le) (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 =
        {((0 : ℂ), (1 : ℂ))} ∧
      rightSpectrum q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 = {1} ∧
      Subsingleton (rightComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 1).H0 ∧
      Nonempty ((rightComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 1).H1 ≃L[ℂ] ℂ) ∧
      Nonempty ((rightComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 1).H2 ≃L[ℂ] ℂ) ∧
      ¬ (rightComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 1).IsExact ∧
      (rightComplex q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 1).IsFredholmComplex ∧
      rightSlodkowskiPi q (lpShift p) (lpDiagQ p q hq_lt.le)
        (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 0 = ∅ ∧
      (∀ m : ℕ, 1 ≤ m →
        rightSlodkowskiPi q (lpShift p) (lpDiagQ p q hq_lt.le)
          (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 m = {1}) ∧
      (∀ n : ℕ, n ≤ 2 →
        rightSlodkowskiDelta q (lpShift p) (lpDiagQ p q hq_lt.le)
          (lpShift_comp_lpDiagQ p hq_lt.le hq0) hq0 n = {1}) :=
  ⟨sigmaY_lpShift_lpDiagQ_eq_singleton p hq_lt.le hq0,
    rightSpectrum_eq_singleton_one p hq_lt.le hq0,
    subsingleton_rightComplex_one_H0 p hq_lt.le hq0,
    nonempty_equiv_rightComplex_one_H1 p hq_lt.le hq0,
    nonempty_equiv_rightComplex_one_H2 p hq_lt.le hq0,
    not_isExact_rightComplex_one p hq_lt.le hq0,
    isFredholmComplex_rightComplex_one p hq_lt.le hq0,
    rightSlodkowskiPi_zero_eq_empty p hq_lt.le hq0,
    fun _ hm ↦ rightSlodkowskiPi_eq_singleton_one p hq_lt.le hq0 hm,
    fun _ hn ↦ rightSlodkowskiDelta_eq_singleton_one p hq_lt.le hq0 hn⟩

end

end RightSpectrumExact

end Papers.arxiv_2412_04824
