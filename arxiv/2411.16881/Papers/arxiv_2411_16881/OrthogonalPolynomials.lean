module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16881.Monomials

/-!
# Orthogonal and Legendre Polynomials on Bubble-Diamond Fractals

This module formalizes Section 4.2 of Axinn, Osborne, Okoudjou, Rigatti, and Shi
(`arXiv:2411.16881`):

- **Strict positivity of the $L^2(K_b, \mu)$ inner product on nonzero continuous functions**
  (`integral_sq_pos_of_continuous_ne_zero`).
- **Linearly indexed monomials $P_n$ and linear independence** (`monoSeq`,
  `monoSeq_linearIndependent`).
- **Gram-Schmidt orthogonal polynomials $\{p_j\}$ and Legendre polynomials $\{\pi_j\}$**
  (`orthoPoly`, `orthoNormConst`, `legendrePoly`, `orthoPoly_orthogonal`,
  `legendrePoly_orthonormal`, Definitions `def:opbdf` and `def:ONP`).
- **Green-iterated recursion formulas, stride-$2$ normalization products, and coefficient bounds**
  (`greenIterPoly`, `greenIterLegendre`, `greenIterPoly_recursion`,
  `orthoNormConst_even_prod`, `orthoNormConst_odd_prod`, `orthoNormConst_stride2_prod`,
  `greenIterLegendre_recursion`, `greenIterCoeff_bounds`, `orthoPoly_norm_stride2_le`,
  Theorem `3termsrec`, Corollary `3termrecON`, Corollary `cor:bdseq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### $L^2(K_b, \mu)$ Inner Product and Strict Positivity -/

/-- The $L^2(K_b, \mu)$ inner product $\langle f, g \rangle = \int_{K_b} f g\,d\mu$. -/
def l2Inner (b : ℕ) (f g : BubbleDiamondFractal b → ℝ) : ℝ :=
  ∫ p, f p * g p ∂(selfSimilarMeasure b)

theorem l2Inner_comm (b : ℕ) (f g : BubbleDiamondFractal b → ℝ) :
    l2Inner b f g = l2Inner b g f := by
  unfold l2Inner
  refine integral_congr_ae (ae_of_all _ fun p ↦ mul_comm _ _)

theorem l2Inner_self_nonneg (b : ℕ) (f : BubbleDiamondFractal b → ℝ) :
    0 ≤ l2Inner b f f := by
  unfold l2Inner
  exact integral_nonneg fun p ↦ mul_self_nonneg _

theorem l2Inner_add_left {b : ℕ} (hb : 1 ≤ b)
    {f₁ f₂ g : BubbleDiamondFractal b → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    l2Inner b (f₁ + f₂) g = l2Inner b f₁ g + l2Inner b f₂ g := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  unfold l2Inner
  have h1 : Integrable (fun p ↦ f₁ p * g p) (selfSimilarMeasure b) :=
    (hf₁.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun p ↦ f₂ p * g p) (selfSimilarMeasure b) :=
    (hf₂.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ (f₁ + f₂) p * g p) = fun p ↦ f₁ p * g p + f₂ p * g p := by
    ext p; simp [add_mul]
  rw [hfn, integral_add h1 h2]

theorem l2Inner_sub_left {b : ℕ} (hb : 1 ≤ b)
    {f₁ f₂ g : BubbleDiamondFractal b → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    l2Inner b (f₁ - f₂) g = l2Inner b f₁ g - l2Inner b f₂ g := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  unfold l2Inner
  have h1 : Integrable (fun p ↦ f₁ p * g p) (selfSimilarMeasure b) :=
    (hf₁.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun p ↦ f₂ p * g p) (selfSimilarMeasure b) :=
    (hf₂.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : (fun p ↦ (f₁ - f₂) p * g p) = fun p ↦ f₁ p * g p - f₂ p * g p := by
    ext p; simp [sub_mul]
  rw [hfn, integral_sub h1 h2]

theorem l2Inner_smul_left (b : ℕ) (c : ℝ) (f g : BubbleDiamondFractal b → ℝ) :
    l2Inner b (c • f) g = c * l2Inner b f g := by
  unfold l2Inner
  have hfn : (fun p ↦ (c • f) p * g p) = fun p ↦ c * (f p * g p) := by
    ext p; simp [mul_assoc]
  rw [hfn, integral_const_mul]

private theorem codingMap_word_shift {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → (ω : ℕ → Fin (b + 2)) →
      codingMap b ω =
        wordMap b (List.ofFn (fun k : Fin m ↦ ω k.val)) (codingMap b (fun n ↦ ω (n + m)))
  | 0, ω => by simp
  | m + 1, ω => by
      have hcons : addrCons (ω 0) (fun n ↦ ω (n + 1)) = ω := by
        ext (_ | n) <;> rfl
      have h1 : codingMap b ω = fractalCellMap b (ω 0) (codingMap b (fun n ↦ ω (n + 1))) := by
        conv_lhs => rw [← hcons]
        exact codingMap_addrCons hb (ω 0) (fun n ↦ ω (n + 1))
      rw [h1, codingMap_word_shift hb m (fun n ↦ ω (n + 1)), List.ofFn_succ]
      rfl

/-- Strict positivity of $\langle f, f \rangle = \int_{K_b} f^2\,d\mu$ for any nonzero continuous
function $f : K_b \to \mathbb{R}$. -/
theorem integral_sq_pos_of_continuous_ne_zero {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (hne : f ≠ 0) :
    0 < l2Inner b f f := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, f p₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hε : 0 < |f p₀| / 2 := half_pos (abs_pos.mpr hp₀)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (|f p₀| / 2) hε
  let D : ℝ := 2 * (cellStepDiam b / (1 - renormConst b)) + 1
  have hq1_dist : ∀ z : BubbleDiamondFractal b,
      dist (q1Fractal b) z ≤ cellStepDiam b / (1 - renormConst b) := by
    intro z
    obtain ⟨ω, rfl⟩ := codingMap_surjective hb z
    simpa [codingApprox_def] using dist_codingApprox_codingMap_le hb ω 0
  have hD_pos : 0 < D := by
    have h0 := dist_nonneg.trans (hq1_dist (q1Fractal b))
    dsimp only [D]
    linarith
  have hD : ∀ z w : BubbleDiamondFractal b, dist z w ≤ D := by
    intro z w
    calc
      dist z w ≤ dist z (q1Fractal b) + dist (q1Fractal b) w := dist_triangle _ _ _
      _ = dist (q1Fractal b) z + dist (q1Fractal b) w := by rw [dist_comm]
      _ ≤ cellStepDiam b / (1 - renormConst b) + cellStepDiam b / (1 - renormConst b) :=
          add_le_add (hq1_dist z) (hq1_dist w)
      _ ≤ D := by dsimp only [D]; linarith
  have hr_pos : 0 < renormConst b := renormConst_pos hb
  have hr_lt : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hD_pos) hr_lt
  obtain ⟨ω₀, hω₀⟩ := codingMap_surjective hb p₀
  let w₀ : Fin m → Fin (b + 2) := fun k ↦ ω₀ k.val
  have hcell_bound : ∀ z : BubbleDiamondFractal b,
      (|f p₀| / 2) ^ 2 ≤ (f (wordMap b (List.ofFn w₀) z)) ^ 2 := by
    intro z
    have hp₀_eq := codingMap_word_shift hb m ω₀
    have hdist : dist (wordMap b (List.ofFn w₀) z) p₀ < δ := by
      rw [← hω₀, hp₀_eq]
      calc
        dist (wordMap b (List.ofFn w₀) z)
            (wordMap b (List.ofFn w₀) (codingMap b (fun n ↦ ω₀ (n + m)))) ≤
          (renormConst b) ^ (List.ofFn w₀).length *
            dist z (codingMap b (fun n ↦ ω₀ (n + m))) :=
          (wordMap_lipschitz hb _).dist_le_mul _ _
        _ ≤ (renormConst b) ^ m * D := by
          rw [List.length_ofFn]
          exact mul_le_mul_of_nonneg_left (hD _ _) (pow_nonneg hr_pos.le m)
        _ < (δ / D) * D := mul_lt_mul_of_pos_right hm hD_pos
        _ = δ := div_mul_cancel₀ δ hD_pos.ne'
    have hfdist := hδ hdist
    rw [Real.dist_eq] at hfdist
    have habs : |f p₀| / 2 ≤ |f (wordMap b (List.ofFn w₀) z)| := by
      have htri := abs_sub_abs_le_abs_sub (f p₀) (f (wordMap b (List.ofFn w₀) z))
      rw [abs_sub_comm] at htri
      linarith
    have hsq := mul_self_le_mul_self (by positivity) habs
    rwa [← sq, ← sq, sq_abs] at hsq
  let φ : ContinuousMap (BubbleDiamondFractal b) ℝ := ⟨fun p ↦ f p * f p, hf.mul hf⟩
  have hw := selfSimilarMeasure_word_integral hb φ m
  change l2Inner b f f = _ at hw
  rw [hw]
  have hb2_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  refine mul_pos (pow_pos (one_div_pos.mpr hb2_pos) m) ?_
  have hsum_ge :
      ∫ z, φ (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) ≤
      ∑ w : Fin m → Fin (b + 2),
        ∫ z, φ (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b) :=
    Finset.single_le_sum
      (f := fun w : Fin m → Fin (b + 2) ↦
        ∫ z, φ (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b))
      (fun _ _ ↦ integral_nonneg fun _ ↦ mul_self_nonneg _) (Finset.mem_univ w₀)
  have hint_w₀ : 0 < ∫ z, φ (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) := by
    have hmono : ∫ _ : BubbleDiamondFractal b, (|f p₀| / 2) ^ 2 ∂(selfSimilarMeasure b) ≤
        ∫ z, φ (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) := by
      refine integral_mono (integrable_const _) ?_ fun z ↦ ?_
      · exact (φ.continuous.comp
          (wordMap_lipschitz hb _).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · dsimp only [φ, ContinuousMap.coe_mk]
        rw [← sq]
        exact hcell_bound z
    rw [integral_const] at hmono
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmono
    linarith [sq_pos_of_pos hε]
  linarith

/-! ### Linearly Indexed Monomials $P_n$ and Linear Independence -/

/-- Linearly indexed monomial sequence $P_{2j+k} = P_{jk} \in \mathcal{H}_j$ on $K_b$
(Section 4.2 of `arXiv:2411.16881`). -/
def monoSeq (b n : ℕ) : BubbleDiamondFractal b → ℝ :=
  monomialPoly b (n / 2) ⟨n % 2, Nat.mod_lt n (by decide)⟩

theorem monoSeq_def (b n : ℕ) :
    monoSeq b n = monomialPoly b (n / 2) ⟨n % 2, Nat.mod_lt n (by decide)⟩ :=
  rfl

theorem continuous_monoSeq {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Continuous (monoSeq b n) :=
  continuous_monomialPoly hb (n / 2) _

theorem monoSeq_inMultiharmonicSpace {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    InMultiharmonicSpace b (n / 2) (monoSeq b n) :=
  monomialPoly_inMultiharmonicSpace hb (n / 2) _

theorem hasWeakLaplacian_monoSeq_add_two {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    HasWeakLaplacian b (monoSeq b (n + 2)) (monoSeq b n) := by
  unfold monoSeq
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  have hmod : (n + 2) % 2 = n % 2 := by omega
  have hfin : (⟨(n + 2) % 2, Nat.mod_lt (n + 2) (by decide)⟩ : Fin 2) =
      ⟨n % 2, Nat.mod_lt n (by decide)⟩ := Fin.ext hmod
  simp only [hdiv, hfin]
  exact hasWeakLaplacian_monomialPoly_succ hb (n / 2) _

private theorem hasIteratedWeakLaplacian_sum {b : ℕ} (hb : 1 ≤ b) (m : ℕ)
    (s : Finset ℕ) (f : ℕ → BubbleDiamondFractal b → ℝ)
    (g : ℕ → BubbleDiamondFractal b → ℝ)
    (hfg : ∀ r ∈ s, HasIteratedWeakLaplacian b m (f r) (g r)) :
    HasIteratedWeakLaplacian b m (∑ r ∈ s, f r) (∑ r ∈ s, g r) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasIteratedWeakLaplacian_zero hb m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hasIteratedWeakLaplacian_add hb m
        (hfg a (Finset.mem_insert_self a s))
        (ih fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr))

private theorem hasIteratedWeakLaplacian_monoSeq_gt {b : ℕ} (hb : 1 ≤ b)
    (m r : ℕ) (hm : r / 2 < m) :
    HasIteratedWeakLaplacian b m (monoSeq b r) 0 := by
  have hzero_step : ∀ (d : ℕ) {u : BubbleDiamondFractal b → ℝ},
      HasIteratedWeakLaplacian b d u 0 → HasIteratedWeakLaplacian b (d + 1) u 0 := by
    intro d
    induction d with
    | zero =>
        intro u ⟨_, hu⟩
        subst hu
        exact ⟨0, hasWeakLaplacian_zero hb 0, continuous_const, rfl⟩
    | succ d ihd =>
        intro u ⟨g', hg', hgm'⟩
        exact ⟨g', hg', ihd hgm'⟩
  have hsub : m = (r / 2 + 1) + (m - (r / 2 + 1)) := by omega
  rw [hsub]
  have h0 : InMultiharmonicSpace b (r / 2) (monoSeq b r) := monoSeq_inMultiharmonicSpace hb r
  rw [InMultiharmonicSpace_def] at h0
  induction (m - (r / 2 + 1)) with
  | zero => simpa using h0
  | succ k ih => exact hzero_step _ ih

/-- Linear independence of $\{P_0, P_1, \dots, P_n\}$ on $K_b$. -/
theorem monoSeq_linearIndependent {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (c : ℕ → ℝ) (hsum : ∑ r ∈ Finset.range (n + 1), c r • monoSeq b r = 0) :
    ∀ r ≤ n, c r = 0 := by
  have hstep : ∀ (m : ℕ), (∀ r ≤ n, m < r / 2 → c r = 0) →
      ∀ r ≤ n, m ≤ r / 2 → c r = 0 := by
    intro m hgt
    have hiter : HasIteratedWeakLaplacian b m
        (∑ r ∈ Finset.range (n + 1), c r • monoSeq b r)
        (∑ r ∈ Finset.range (n + 1),
          c r • if hm : r / 2 = m then
            monomialPoly b 0 ⟨r % 2, Nat.mod_lt r (by decide)⟩
          else 0) := by
      refine hasIteratedWeakLaplacian_sum hb m (Finset.range (n + 1)) _ _ fun r hr ↦ ?_
      have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hlt : r / 2 < m
      · simp only [Nat.ne_of_lt hlt, ↓reduceDIte]
        simpa only [smul_zero] using
          hasIteratedWeakLaplacian_smul hb (c r) m (hasIteratedWeakLaplacian_monoSeq_gt hb m r hlt)
      · by_cases heq : r / 2 = m
        · simp only [heq, ↓reduceDIte]
          have hle := hasIteratedWeakLaplacian_monomialPoly_le hb (r / 2) (r / 2)
            le_rfl ⟨r % 2, Nat.mod_lt r (by decide)⟩
          rw [Nat.sub_self, heq] at hle
          have hmono : monoSeq b r = monomialPoly b m ⟨r % 2, Nat.mod_lt r (by decide)⟩ := by
            simp [monoSeq, heq]
          rw [hmono]
          exact hasIteratedWeakLaplacian_smul hb (c r) m hle
        · have hgt' : m < r / 2 := by omega
          rw [hgt r hr_le hgt', zero_smul]
          by_cases heq' : r / 2 = m
          · omega
          · simp only [heq', ↓reduceDIte, zero_smul]
            exact hasIteratedWeakLaplacian_zero hb m
    have hval := hiter.eq_iteratedWeakLaplacian hb m
    rw [hsum] at hval
    have hzero_iter : iteratedWeakLaplacian b m (0 : BubbleDiamondFractal b → ℝ) = 0 :=
      (hasIteratedWeakLaplacian_zero hb m).eq_iteratedWeakLaplacian hb m
    rw [hzero_iter] at hval
    have h_even : ∀ r ≤ n, r / 2 = m → r % 2 = 0 → c r = 0 := by
      intro r hr hdiv hmod
      have hq1 := congrFun hval (q1Fractal b)
      simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq1
      have hterm_eq : ∀ s ∈ Finset.range (n + 1),
              c s * (if hm : s / 2 = m then
                monomialPoly b 0 ⟨s % 2, Nat.mod_lt s (by decide)⟩
              else 0) (q1Fractal b) = if s = r then c r else 0 := by
        intro s _
        by_cases hsm : s / 2 = m
        · simp only [hsm, ↓reduceDIte]
          by_cases hsr : s = r
          · subst hsr
            simp [monomialPoly_zero_q1 hb, hmod]
          · simp only [hsr, ↓reduceIte]
            by_cases hmod_s : s % 2 = 0
            · omega
            · have hfin_ne : (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) ≠ 0 := by
                intro h; exact hmod_s (Fin.mk.inj h)
              simp [monomialPoly_zero_q1 hb, hfin_ne]
        · simp only [hsm, ↓reduceDIte, Pi.zero_apply, mul_zero]
          by_cases hsr : s = r
          · subst hsr; exact False.elim (hsm hdiv)
          · simp [hsr]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq'] at hq1
      have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      simp only [hr_mem, ↓reduceIte] at hq1
      exact hq1.symm
    have h_odd : ∀ r ≤ n, r / 2 = m → r % 2 ≠ 0 → c r = 0 := by
      intro r hr hdiv hmod
      have hlap_sum : ∀ s : Finset ℕ, HasWeakLaplacian b
          (∑ i ∈ s, c i • if hm : i / 2 = m then
            monomialPoly b 0 ⟨i % 2, Nat.mod_lt i (by decide)⟩ else 0) 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact hasWeakLaplacian_zero hb 0
        | insert a s ha ihs =>
            rw [Finset.sum_insert ha]
            have hterm_lap : HasWeakLaplacian b
                (c a • if hm : a / 2 = m then
                  monomialPoly b 0 ⟨a % 2, Nat.mod_lt a (by decide)⟩ else 0) 0 := by
              by_cases ha_m : a / 2 = m
              · simp only [ha_m, ↓reduceDIte]
                have hsm := hasWeakLaplacian_smul hb (c a)
                  (hasWeakLaplacian_monomialPoly_zero hb ⟨a % 2, Nat.mod_lt a (by decide)⟩)
                convert hsm using 1
                ext p; simp
              · simp only [ha_m, ↓reduceDIte, smul_zero]
                exact hasWeakLaplacian_zero hb 0
            have hadd := hasWeakLaplacian_add hb hterm_lap ihs
            convert hadd using 1
            ext p; simp
      have hnd_sum : ∀ s : Finset ℕ,
          normalDerivQ1 b (∑ i ∈ s, c i • if hm : i / 2 = m then
            monomialPoly b 0 ⟨i % 2, Nat.mod_lt i (by decide)⟩ else 0) =
          ∑ i ∈ s, c i * (if hm : i / 2 = m then
            normalDerivQ1 b (monomialPoly b 0 ⟨i % 2, Nat.mod_lt i (by decide)⟩) else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            have h0 : (0 : BubbleDiamondFractal b → ℝ) = (0 : ℝ) • harmonicBasis01 b := by
              ext p; simp
            rw [h0, normalDerivQ1_smul hb 0 (hasWeakLaplacian_harmonicBasis01 hb)]
            ring
        | insert a s ha ihs =>
            have hterm_lap : HasWeakLaplacian b
                (c a • if hm : a / 2 = m then
                  monomialPoly b 0 ⟨a % 2, Nat.mod_lt a (by decide)⟩ else 0) 0 := by
              by_cases ha_m : a / 2 = m
              · simp only [ha_m, ↓reduceDIte]
                have hsm := hasWeakLaplacian_smul hb (c a)
                  (hasWeakLaplacian_monomialPoly_zero hb ⟨a % 2, Nat.mod_lt a (by decide)⟩)
                convert hsm using 1
                ext p; simp
              · simp only [ha_m, ↓reduceDIte, smul_zero]
                exact hasWeakLaplacian_zero hb 0
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              normalDerivQ1_add hb hterm_lap (hlap_sum s), ihs]
            congr 1
            by_cases ha_m : a / 2 = m
            · simp only [ha_m, ↓reduceDIte]
              exact normalDerivQ1_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb _)
            · simp only [ha_m, ↓reduceDIte, smul_zero, mul_zero]
              have h0 : (0 : BubbleDiamondFractal b → ℝ) = (0 : ℝ) • harmonicBasis01 b := by
                ext p; simp
              rw [h0, normalDerivQ1_smul hb 0 (hasWeakLaplacian_harmonicBasis01 hb)]
              ring
      have hn0 : normalDerivQ1 b (0 : BubbleDiamondFractal b → ℝ) = 0 := by
        have h0 : (0 : BubbleDiamondFractal b → ℝ) = (0 : ℝ) • harmonicBasis01 b := by
          ext p; simp
        rw [h0, normalDerivQ1_smul hb 0 (hasWeakLaplacian_harmonicBasis01 hb)]
        ring
      have hnd := congrArg (normalDerivQ1 b) hval
      rw [hn0, hnd_sum] at hnd
      have hterm_eq : ∀ s ∈ Finset.range (n + 1),
              c s * (if hm : s / 2 = m then
                normalDerivQ1 b (monomialPoly b 0 ⟨s % 2, Nat.mod_lt s (by decide)⟩) else 0) =
              if s = r then c r else 0 := by
        intro s _
        by_cases hsm : s / 2 = m
        · simp only [hsm, ↓reduceDIte]
          by_cases hsr : s = r
          · subst hsr
            have hmod_lt : s % 2 < 2 := Nat.mod_lt s (by decide)
            have h1 : s % 2 = 1 := by omega
            have hfin1 : (⟨s % 2, hmod_lt⟩ : Fin 2) = 1 := Fin.ext h1
            rw [hfin1, normalDerivQ1_monomialPoly_zero hb]
            simp
          · simp only [hsr, ↓reduceIte]
            by_cases hmod_s : s % 2 = 0
            · have hfin0 : (⟨s % 2, Nat.mod_lt s (by decide)⟩ : Fin 2) = 0 := Fin.ext hmod_s
              rw [hfin0, normalDerivQ1_monomialPoly_zero hb]
              simp
            · omega
        · simp only [hsm, ↓reduceDIte, mul_zero]
          by_cases hsr : s = r
          · subst hsr; exact False.elim (hsm hdiv)
          · simp [hsr]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq'] at hnd
      have hr_mem : r ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      simp only [hr_mem, ↓reduceIte] at hnd
      exact hnd.symm
    intro r hr hm
    by_cases heq : r / 2 = m
    · by_cases hmod : r % 2 = 0
      · exact h_even r hr heq hmod
      · exact h_odd r hr heq hmod
    · exact hgt r hr (by omega)
  have hdown : ∀ d : ℕ, ∀ r ≤ n, (n / 2 + 1) - d ≤ r / 2 → c r = 0 := by
    intro d
    induction d with
    | zero => intro r hr hge; omega
    | succ d ihd =>
        intro r hr hge
        refine hstep (n / 2 - d) (fun s hs hgt ↦ ihd s hs (by omega)) r hr (by omega)
  exact fun r hr ↦ hdown (n / 2 + 1) r hr (by omega)

/-! ### Gram-Schmidt Orthogonal Polynomials $\{p_j\}$ and Legendre Polynomials $\{\pi_j\}$ -/

/-- Monic-leading Gram-Schmidt orthogonal polynomials $\{p_j\}_{j \ge 0}$ on $K_b$
(Definition `def:opbdf`): $p_0 = P_0$ and
$p_{j+1} = P_{j+1} -
\sum_{\ell=0}^j \frac{\langle P_{j+1}, p_\ell \rangle}{\langle p_\ell, p_\ell \rangle} p_\ell$. -/
def orthoPoly (b : ℕ) : ℕ → BubbleDiamondFractal b → ℝ
  | 0 => monoSeq b 0
  | j + 1 =>
      monoSeq b (j + 1) -
        ∑ ℓ ∈ (Finset.range (j + 1)).attach,
          (l2Inner b (monoSeq b (j + 1)) (orthoPoly b ℓ.1) /
            l2Inner b (orthoPoly b ℓ.1) (orthoPoly b ℓ.1)) •
            orthoPoly b ℓ.1
termination_by j => j
decreasing_by
  exact Finset.mem_range.mp ℓ.2

@[simp]
theorem orthoPoly_zero (b : ℕ) : orthoPoly b 0 = monoSeq b 0 := by
  rw [orthoPoly]

theorem orthoPoly_succ (b j : ℕ) :
    orthoPoly b (j + 1) =
      monoSeq b (j + 1) -
        ∑ ℓ ∈ Finset.range (j + 1),
          (l2Inner b (monoSeq b (j + 1)) (orthoPoly b ℓ) /
            l2Inner b (orthoPoly b ℓ) (orthoPoly b ℓ)) • orthoPoly b ℓ := by
  rw [orthoPoly]
  congr 1
  exact Finset.sum_attach (Finset.range (j + 1)) fun ℓ ↦
    (l2Inner b (monoSeq b (j + 1)) (orthoPoly b ℓ) /
      l2Inner b (orthoPoly b ℓ) (orthoPoly b ℓ)) • orthoPoly b ℓ

/-- Normalization constants $d_j = \|p_j\|_{L^2(K_b, \mu)}^{-1}$ (Definition `def:opbdf`). -/
def orthoNormConst (b j : ℕ) : ℝ :=
  (Real.sqrt (l2Inner b (orthoPoly b j) (orthoPoly b j)))⁻¹

/-- Normalized Legendre polynomials $\pi_j = d_j p_j$ on $K_b$ (Definition `def:ONP`). -/
def legendrePoly (b j : ℕ) : BubbleDiamondFractal b → ℝ :=
  orthoNormConst b j • orthoPoly b j

private theorem continuous_finset_sum_nat {b : ℕ} (s : Finset ℕ)
    (f : ℕ → BubbleDiamondFractal b → ℝ) (hf : ∀ r ∈ s, Continuous (f r)) :
    Continuous (∑ r ∈ s, f r) :=
  Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb) continuous_const hf

theorem continuous_orthoPoly {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    Continuous (orthoPoly b j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      cases j with
      | zero =>
          rw [orthoPoly_zero]
          exact continuous_monoSeq hb 0
      | succ k =>
          rw [orthoPoly_succ]
          exact (continuous_monoSeq hb (k + 1)).sub
            (continuous_finset_sum_nat _ _ fun ℓ hℓ ↦
              (ih ℓ (Finset.mem_range.mp hℓ)).const_smul _)

theorem orthoPoly_sub_monoSeq_expansion {b : ℕ} :
    (j : ℕ) → ∃ c : ℕ → ℝ,
      orthoPoly b j = monoSeq b j + ∑ r ∈ Finset.range j, c r • monoSeq b r
  | 0 => ⟨fun _ ↦ 0, by simp⟩
  | j + 1 => by
      have hexp : ∀ ℓ ∈ Finset.range (j + 1),
          ∃ c : ℕ → ℝ, orthoPoly b ℓ = ∑ r ∈ Finset.range (j + 1), c r • monoSeq b r := by
        intro ℓ hℓ
        have hℓ_le : ℓ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        obtain ⟨c₀, hc₀⟩ := orthoPoly_sub_monoSeq_expansion ℓ
        refine ⟨fun r ↦ if r < ℓ then c₀ r else if r = ℓ then 1 else 0, ?_⟩
        rw [hc₀]
        have hsplit : Finset.range (j + 1) =
            Finset.range ℓ ∪ insert ℓ (Finset.Ioo ℓ (j + 1)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
          omega
        have hdisj : Disjoint (Finset.range ℓ) (insert ℓ (Finset.Ioo ℓ (j + 1))) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_range] at hr1
          simp only [Finset.mem_insert, Finset.mem_Ioo] at hr2
          omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        have h1 : ∑ r ∈ Finset.range ℓ,
            (if r < ℓ then c₀ r else if r = ℓ then 1 else 0) • monoSeq b r =
            ∑ r ∈ Finset.range ℓ, c₀ r • monoSeq b r :=
          Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
        have h2 : ∑ r ∈ Finset.Ioo ℓ (j + 1),
            (if r < ℓ then c₀ r else if r = ℓ then 1 else 0) • monoSeq b r = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            have hgt : ℓ < r := (Finset.mem_Ioo.mp hr).1
            simp [Nat.not_lt_of_gt hgt, Nat.ne_of_gt hgt]
        rw [h1, h2]
        simp [add_comm]
      choose c_coeff hc_coeff using hexp
      let α : ℕ → ℝ := fun ℓ ↦
        -(l2Inner b (monoSeq b (j + 1)) (orthoPoly b ℓ) /
          l2Inner b (orthoPoly b ℓ) (orthoPoly b ℓ))
      refine ⟨fun r ↦ ∑ ℓ ∈ Finset.range (j + 1),
        if hℓ : ℓ ∈ Finset.range (j + 1) then α ℓ * c_coeff ℓ hℓ r else 0, ?_⟩
      rw [orthoPoly_succ]
      ext p
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_eq_add_neg]
      congr 1
      have hlhs : -∑ ℓ ∈ Finset.range (j + 1),
          l2Inner b (monoSeq b (j + 1)) (orthoPoly b ℓ) /
            l2Inner b (orthoPoly b ℓ) (orthoPoly b ℓ) * orthoPoly b ℓ p =
          ∑ ℓ ∈ Finset.range (j + 1),
            ∑ r ∈ Finset.range (j + 1),
              (if hℓ : ℓ ∈ Finset.range (j + 1) then
                α ℓ * c_coeff ℓ hℓ r * monoSeq b r p
               else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        simp only [hℓ, ↓reduceDIte, α]
        have hp := congrFun (hc_coeff ℓ hℓ) p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
        rw [hp, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      simp only [hℓ, ↓reduceDIte, α]

theorem orthoPoly_ne_zero {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    orthoPoly b j ≠ 0 := by
  intro hzero
  obtain ⟨c, hc⟩ := orthoPoly_sub_monoSeq_expansion (b := b) j
  rw [hzero] at hc
  let d : ℕ → ℝ := fun r ↦ if r < j then c r else 1
  have hsum : ∑ r ∈ Finset.range (j + 1), d r • monoSeq b r = 0 := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ r ∈ Finset.range j, d r • monoSeq b r =
        ∑ r ∈ Finset.range j, c r • monoSeq b r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [d, Finset.mem_range.mp hr]
    rw [h1]
    simp only [d, lt_irrefl, ↓reduceIte, one_smul]
    rw [add_comm]
    exact hc.symm
  have hd_j := monoSeq_linearIndependent hb j d hsum j le_rfl
  simp [d] at hd_j

theorem orthoPoly_normSq_pos {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    0 < l2Inner b (orthoPoly b j) (orthoPoly b j) :=
  integral_sq_pos_of_continuous_ne_zero hb (continuous_orthoPoly hb j) (orthoPoly_ne_zero hb j)

theorem orthoNormConst_pos {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    0 < orthoNormConst b j :=
  inv_pos.mpr (Real.sqrt_pos.mpr (orthoPoly_normSq_pos hb j))

theorem orthoNormConst_sq_inv {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    (orthoNormConst b j) ^ 2 = (l2Inner b (orthoPoly b j) (orthoPoly b j))⁻¹ := by
  unfold orthoNormConst
  rw [inv_pow, Real.sq_sqrt (orthoPoly_normSq_pos hb j).le]

private theorem l2Inner_finset_sum_left {b : ℕ} (hb : 1 ≤ b)
    (s : Finset ℕ) (f : ℕ → BubbleDiamondFractal b → ℝ) (g : BubbleDiamondFractal b → ℝ)
    (hf : ∀ r ∈ s, Continuous (f r)) (hg : Continuous g) :
    l2Inner b (∑ r ∈ s, f r) g = ∑ r ∈ s, l2Inner b (f r) g := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold l2Inner
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        l2Inner_add_left hb (hf a (Finset.mem_insert_self a s))
          (continuous_finset_sum_nat s _ fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)) hg,
        ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

/-- Pairwise orthogonality $\langle p_j, p_\ell \rangle = 0$ for all $j \ne \ell$
(Definition `def:opbdf`). -/
theorem orthoPoly_orthogonal {b : ℕ} (hb : 1 ≤ b) :
    (j ℓ : ℕ) → j ≠ ℓ → l2Inner b (orthoPoly b j) (orthoPoly b ℓ) = 0 := by
  have hlt_zero : ∀ j ℓ : ℕ, ℓ < j → l2Inner b (orthoPoly b j) (orthoPoly b ℓ) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        intro ℓ hℓ
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [orthoPoly_succ]
        rw [l2Inner_sub_left hb (continuous_monoSeq hb (k + 1))
            (continuous_finset_sum_nat _ _ fun r _ ↦ (continuous_orthoPoly hb r).const_smul _)
            (continuous_orthoPoly hb ℓ),
          l2Inner_finset_sum_left hb _ _ _
            (fun r _ ↦ (continuous_orthoPoly hb r).const_smul _) (continuous_orthoPoly hb ℓ)]
        have hterm : ∀ r ∈ Finset.range (k + 1),
            l2Inner b ((l2Inner b (monoSeq b (k + 1)) (orthoPoly b r) /
              l2Inner b (orthoPoly b r) (orthoPoly b r)) • orthoPoly b r) (orthoPoly b ℓ) =
            if r = ℓ then l2Inner b (monoSeq b (k + 1)) (orthoPoly b ℓ) else 0 := by
          intro r hr
          have hr_lt : r < k + 1 := Finset.mem_range.mp hr
          rw [l2Inner_smul_left]
          split_ifs with hrl
          · subst hrl
            exact div_mul_cancel₀ _ (orthoPoly_normSq_pos hb r).ne'
          · by_cases hlt' : ℓ < r
            · rw [ih r hr_lt ℓ hlt', mul_zero]
            · rw [l2Inner_comm b (orthoPoly b r) (orthoPoly b ℓ), ih ℓ hℓ r (by omega), mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hℓ_mem : ℓ ∈ Finset.range (k + 1) := Finset.mem_range.mpr hℓ
        simp [hℓ_mem]
  intro j ℓ hne
  rcases Nat.lt_trichotomy j ℓ with hlt | rfl | hgt
  · rw [l2Inner_comm]; exact hlt_zero ℓ j hlt
  · exact False.elim (hne rfl)
  · exact hlt_zero j ℓ hgt

/-- Orthonormality of the Legendre polynomials $\langle \pi_j, \pi_{j'} \rangle = \delta_{jj'}$
(Definition `def:ONP`). -/
theorem legendrePoly_orthonormal {b : ℕ} (hb : 1 ≤ b) (j j' : ℕ) :
    l2Inner b (legendrePoly b j) (legendrePoly b j') = if j = j' then 1 else 0 := by
  unfold legendrePoly
  rw [l2Inner_smul_left, l2Inner_comm, l2Inner_smul_left, l2Inner_comm]
  split_ifs with hjj
  · subst hjj
    rw [← mul_assoc, ← sq, orthoNormConst_sq_inv hb j]
    exact inv_mul_cancel₀ (orthoPoly_normSq_pos hb j).ne'
  · rw [orthoPoly_orthogonal hb j j' hjj, mul_zero, mul_zero]

/-! ### Green-Iterated Recursion and Bounds (`Theorem 4.7`, `Corollary 4.8`, `Corollary 4.9`) -/

/-- Auxiliary Green-iterated polynomial sequence $g_0 = 0$,
$g_{j+1}(x) = -\int_{K_b} G(x, y) p_j(y)\,d\mu(y) = G_{\mathrm{op}}(p_j)(x)$
(Theorem `3termsrec`). -/
def greenIterPoly (b : ℕ) : ℕ → BubbleDiamondFractal b → ℝ
  | 0 => 0
  | j + 1 => greenOperator b (orthoPoly b j)

/-- Orthonormalized Green-iterated sequence $\tilde{g}_0 = 0$,
$\tilde{g}_{j+1}(x) = -\int_{K_b} G(x, y) \pi_j(y)\,d\mu(y) = G_{\mathrm{op}}(\pi_j)(x)$
(Corollary `3termrecON`). -/
def greenIterLegendre (b : ℕ) : ℕ → BubbleDiamondFractal b → ℝ
  | 0 => 0
  | j + 1 => greenOperator b (legendrePoly b j)

/-- Recursion coefficients $c_{j,m} = d_m^2 \langle g_{j+1}, p_m \rangle$ in Theorem `3termsrec`
(in particular $s_j = c_{j,j} = d_j^2 \langle g_{j+1}, p_j \rangle$). -/
def greenRecCoeff (b j m : ℕ) : ℝ :=
  (orthoNormConst b m) ^ 2 * l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b m)

/-- Bottom recursion coefficient $t_j = d_{j-2}^2 d_j^{-2}$ ($j \ge 2$) in Theorem `3termsrec`. -/
def greenRecT (b j : ℕ) : ℝ :=
  if j < 2 then 0 else (orthoNormConst b (j - 2)) ^ 2 * (orthoNormConst b j) ^ (-2 : ℤ)

theorem hasWeakLaplacian_greenIterPoly_succ {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    HasWeakLaplacian b (greenIterPoly b (j + 1)) (orthoPoly b j) :=
  (dirichlet_solver hb (continuous_orthoPoly hb j)).1

theorem greenIterPoly_symm {b : ℕ} (hb : 1 ≤ b) (j ℓ : ℕ) :
    l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b ℓ) =
      l2Inner b (orthoPoly b j) (greenIterPoly b (ℓ + 1)) := by
  unfold l2Inner greenIterPoly
  exact greenOperator_symm hb (continuous_orthoPoly hb j) (continuous_orthoPoly hb ℓ)

private theorem monoSeq_mem_orthoPoly_span {b : ℕ} :
    (n : ℕ) → ∃ c : ℕ → ℝ, monoSeq b n = ∑ r ∈ Finset.range (n + 1), c r • orthoPoly b r
  | 0 => ⟨fun _ ↦ 1, by simp⟩
  | n + 1 => by
      refine ⟨fun r ↦ if r = n + 1 then 1
        else l2Inner b (monoSeq b (n + 1)) (orthoPoly b r) /
          l2Inner b (orthoPoly b r) (orthoPoly b r), ?_⟩
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, one_smul]
      have h1 : ∑ r ∈ Finset.range (n + 1),
          (if r = n + 1 then (1 : ℝ)
           else l2Inner b (monoSeq b (n + 1)) (orthoPoly b r) /
             l2Inner b (orthoPoly b r) (orthoPoly b r)) • orthoPoly b r =
          ∑ r ∈ Finset.range (n + 1),
            (l2Inner b (monoSeq b (n + 1)) (orthoPoly b r) /
              l2Inner b (orthoPoly b r) (orthoPoly b r)) • orthoPoly b r :=
        Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_range.mp hr).ne]
      rw [h1, orthoPoly_succ]
      ext p
      simp only [Pi.add_apply, Pi.sub_apply]
      ring

private theorem greenIterPoly_span_expansion {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    ∃ c : ℕ → ℝ,
      greenIterPoly b (j + 1) =
        orthoPoly b (j + 2) + ∑ r ∈ Finset.range (j + 2), c r • orthoPoly b r := by
  have hG_add : ∀ {f g : BubbleDiamondFractal b → ℝ},
      Continuous f → Continuous g →
      greenOperator b (f + g) = greenOperator b f + greenOperator b g := by
    intro f g hf hg
    refine dirichlet_unique hb
      (dirichlet_solver hb (hf.add hg)).1
      (hasWeakLaplacian_add hb (dirichlet_solver hb hf).1 (dirichlet_solver hb hg).1)
      (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
  have hG_smul : ∀ (c : ℝ) {f : BubbleDiamondFractal b → ℝ},
      Continuous f → greenOperator b (c • f) = c • greenOperator b f := by
    intro c f hf
    refine dirichlet_unique hb
      (dirichlet_solver hb (hf.const_smul c)).1
      (hasWeakLaplacian_smul hb c (dirichlet_solver hb hf).1)
      (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
  have hG_mono : ∀ r : ℕ, ∃ h : BubbleDiamondFractal b → ℝ,
      greenOperator b (monoSeq b r) = monoSeq b (r + 2) + h ∧
      InMultiharmonicSpace b 0 h := by
    intro r
    let h := greenOperator b (monoSeq b r) - monoSeq b (r + 2)
    refine ⟨h, by ext p; simp [h], ?_⟩
    rw [InMultiharmonicSpace_def]
    have hsub := hasWeakLaplacian_sub hb
      (dirichlet_solver hb (continuous_monoSeq hb r)).1
      (hasWeakLaplacian_monoSeq_add_two hb r)
    rw [sub_self] at hsub
    exact ⟨0, hsub, ⟨(hasWeakLaplacian_zero hb 0).2.1, rfl⟩⟩
  have hharm_span : ∀ h : BubbleDiamondFractal b → ℝ,
      InMultiharmonicSpace b 0 h →
      ∃ a₀ a₁ : ℝ, h = a₀ • monoSeq b 0 + a₁ • monoSeq b 1 := by
    intro h hh
    refine ⟨h (q1Fractal b), normalDerivQ1 b h, ?_⟩
    refine sub_eq_zero.mp (monomialPoly_unique hb 0
      (inMultiharmonicSpace_sub hb 0 hh
        (inMultiharmonicSpace_add hb 0
          (inMultiharmonicSpace_smul hb 0 _ (monoSeq_inMultiharmonicSpace hb 0))
          (inMultiharmonicSpace_smul hb 0 _ (monoSeq_inMultiharmonicSpace hb 1))))
      fun m hm ↦ ?_)
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    obtain ⟨g, hg, _, h0⟩ := hh
    rw [h0] at hg
    simp only [iteratedWeakLaplacian_zero]
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monoSeq]
      simp [monomialPoly_zero_q1 hb]
    · have hm0 : monoSeq b 0 = monomialPoly b 0 0 := rfl
      have hm1 : monoSeq b 1 = monomialPoly b 0 1 := rfl
      rw [hm0, hm1,
          normalDerivQ1_sub hb hg
            (hasWeakLaplacian_add hb
              (hasWeakLaplacian_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 0))
              (hasWeakLaplacian_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 1))),
          normalDerivQ1_add hb
            (hasWeakLaplacian_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 0))
            (hasWeakLaplacian_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 1)),
          normalDerivQ1_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 0),
          normalDerivQ1_smul hb _ (hasWeakLaplacian_monomialPoly_zero hb 1)]
      have h0' : normalDerivQ1 b (monomialPoly b 0 0) = 0 := by
        simpa using normalDerivQ1_monomialPoly_zero hb 0
      have h1' : normalDerivQ1 b (monomialPoly b 0 1) = 1 := by
        simpa using normalDerivQ1_monomialPoly_zero hb 1
      rw [h0', h1']
      ring
  obtain ⟨c_p, hc_p⟩ := orthoPoly_sub_monoSeq_expansion (b := b) j
  obtain ⟨c_top, hc_top⟩ := orthoPoly_sub_monoSeq_expansion (b := b) (j + 2)
  have hG_sum : ∀ (n : ℕ) (a : ℕ → ℝ),
      ∃ d : ℕ → ℝ,
        greenOperator b (∑ r ∈ Finset.range n, a r • monoSeq b r) =
          ∑ s ∈ Finset.range (n + 2), d s • monoSeq b s := by
    intro n
    induction n with
    | zero =>
        intro a
        refine ⟨fun _ ↦ 0, ?_⟩
        simp only [Finset.range_zero, Finset.sum_empty]
        have hG0 := dirichlet_unique hb (dirichlet_solver hb continuous_const).1
          (hasWeakLaplacian_zero hb 0) (greenOperator_q1 hb 0) (greenOperator_q2 hb 0)
        ext p
        simp only [Finset.sum_apply, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
        exact congrFun hG0 p
    | succ n ih =>
        intro a
        obtain ⟨d₀, hd₀⟩ := ih a
        obtain ⟨h, hh_eq, hh_harm⟩ := hG_mono n
        obtain ⟨a₀, a₁, hh_exp⟩ := hharm_span h hh_harm
        rw [Finset.sum_range_succ,
          hG_add (continuous_finset_sum_nat _ _ fun r _ ↦ (continuous_monoSeq hb r).const_smul _)
            ((continuous_monoSeq hb n).const_smul _),
          hd₀, hG_smul (a n) (continuous_monoSeq hb n), hh_eq, hh_exp]
        refine ⟨fun s ↦
          (if s < n + 2 then d₀ s else 0) +
          (if s = n + 2 then a n else 0) +
          (if s = 0 then a n * a₀ else 0) +
          (if s = 1 then a n * a₁ else 0), ?_⟩
        ext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, add_smul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ s ∈ Finset.range (n + 3), (if s < n + 2 then d₀ s else 0) * monoSeq b s p =
            ∑ s ∈ Finset.range (n + 2), d₀ s * monoSeq b s p := by
          rw [Finset.sum_range_succ]
          simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun s hs ↦ by simp [Finset.mem_range.mp hs]
        have hs2 : ∑ s ∈ Finset.range (n + 3), (if s = n + 2 then a n else 0) * monoSeq b s p =
            a n * monoSeq b (n + 2) p := by
          simp [Finset.sum_ite_eq']
        have hs3 : ∑ s ∈ Finset.range (n + 3), (if s = 0 then a n * a₀ else 0) * monoSeq b s p =
            a n * (a₀ * monoSeq b 0 p) := by
          simp [Finset.sum_ite_eq', mul_assoc]
        have hs4 : ∑ s ∈ Finset.range (n + 3), (if s = 1 then a n * a₁ else 0) * monoSeq b s p =
            a n * (a₁ * monoSeq b 1 p) := by
          simp [Finset.sum_ite_eq', mul_assoc]
        rw [hs1, hs2, hs3, hs4]
        ring
  obtain ⟨d₀, hd₀⟩ := hG_sum j c_p
  obtain ⟨h_top, hh_top_eq, hh_top_harm⟩ := hG_mono j
  obtain ⟨a₀, a₁, hh_top_exp⟩ := hharm_span h_top hh_top_harm
  have hG_pj : ∃ e : ℕ → ℝ,
      greenIterPoly b (j + 1) - monoSeq b (j + 2) =
        ∑ s ∈ Finset.range (j + 2), e s • monoSeq b s := by
    refine ⟨fun s ↦ d₀ s + (if s = 0 then a₀ else 0) + (if s = 1 then a₁ else 0), ?_⟩
    simp only [greenIterPoly]
    rw [hc_p,
      hG_add (continuous_monoSeq hb j)
        (continuous_finset_sum_nat _ _ fun r _ ↦ (continuous_monoSeq hb r).const_smul _),
      hh_top_eq, hh_top_exp, hd₀]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ s ∈ Finset.range (j + 2), (if s = 0 then a₀ else 0) * monoSeq b s p =
        a₀ * monoSeq b 0 p := by simp [Finset.sum_ite_eq']
    have hs2 : ∑ s ∈ Finset.range (j + 2), (if s = 1 then a₁ else 0) * monoSeq b s p =
        a₁ * monoSeq b 1 p := by simp [Finset.sum_ite_eq']
    rw [hs1, hs2]
    ring
  obtain ⟨e, he⟩ := hG_pj
  have hmono_to_ortho : ∀ (m : ℕ) (f : ℕ → ℝ),
      ∃ g : ℕ → ℝ, ∑ s ∈ Finset.range m, f s • monoSeq b s =
        ∑ r ∈ Finset.range m, g r • orthoPoly b r := by
    intro m f
    choose q hq using fun s ↦ monoSeq_mem_orthoPoly_span s
    refine ⟨fun r ↦ ∑ s ∈ Finset.range m, if r ≤ s then f s * q s r else 0, ?_⟩
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∀ s ∈ Finset.range m,
        f s * monoSeq b s p =
          ∑ r ∈ Finset.range m, (if r ≤ s then f s * q s r else 0) * orthoPoly b r p := by
      intro s hs
      have hs_lt : s < m := Finset.mem_range.mp hs
      have hsp := congrFun (hq s) p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsp
      rw [hsp, Finset.mul_sum]
      have hsplit : Finset.range m = Finset.range (s + 1) ∪ Finset.Ico (s + 1) m := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Ico (s + 1) m) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_range] at hr1
        simp only [Finset.mem_Ico] at hr2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have h1 : ∑ r ∈ Finset.range (s + 1),
          (if r ≤ s then f s * q s r else 0) * orthoPoly b r p =
          ∑ r ∈ Finset.range (s + 1), f s * (q s r * orthoPoly b r p) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          simp [hr_le, mul_assoc]
      have h2 : ∑ r ∈ Finset.Ico (s + 1) m,
          (if r ≤ s then f s * q s r else 0) * orthoPoly b r p = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr_gt : s < r := (Finset.mem_Ico.mp hr).1
          simp [Nat.not_le_of_gt hr_gt]
      rw [h1, h2, add_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
  obtain ⟨g, hg⟩ := hmono_to_ortho (j + 2) (fun s ↦ e s - c_top s)
  refine ⟨g, ?_⟩
  ext p
  have hep := congrFun he p
  have htopp := congrFun hc_top p
  have hgp := congrFun hg p
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    at hep htopp hgp ⊢
  have hsum_sub : ∑ s ∈ Finset.range (j + 2), (e s - c_top s) * monoSeq b s p =
      ∑ s ∈ Finset.range (j + 2), e s * monoSeq b s p -
      ∑ s ∈ Finset.range (j + 2), c_top s * monoSeq b s p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum_sub] at hgp
  linarith

/-- **Theorem 4.7** (`Theorem 3termsrec`): for all $j \ge 0$, the Green-iterated polynomial
$g_{j+1} = G_{\mathrm{op}}(p_j)$ satisfies the recursion
$$g_{j+1} = p_{j+2} + c_{j,j+1} p_{j+1} + c_{j,j} p_j +
  (if\ 1 \le j\ then\ c_{j,j-1} p_{j-1}\ else\ 0) +
  (if\ 2 \le j\ then\ t_j p_{j-2}\ else\ 0),$$
where $c_{j,m} = d_m^2 \langle g_{j+1}, p_m \rangle$ (with diagonal coefficient $s_j = c_{j,j}$)
and $t_j = d_{j-2}^2 d_j^{-2}$ ($j \ge 2$). -/
theorem greenIterPoly_recursion {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    greenIterPoly b (j + 1) =
      orthoPoly b (j + 2) +
        greenRecCoeff b j (j + 1) • orthoPoly b (j + 1) +
        greenRecCoeff b j j • orthoPoly b j +
        (if 1 ≤ j then greenRecCoeff b j (j - 1) • orthoPoly b (j - 1) else 0) +
        (if 2 ≤ j then greenRecT b j • orthoPoly b (j - 2) else 0) := by
  obtain ⟨c, hc⟩ := greenIterPoly_span_expansion hb j
  have horth_lt : ∀ ℓ < j - 2, l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b ℓ) = 0 := by
    intro ℓ hℓ
    rw [greenIterPoly_symm hb j ℓ]
    obtain ⟨c', hc'⟩ := greenIterPoly_span_expansion hb ℓ
    rw [hc', l2Inner_comm]
    have hcont_sum : Continuous (∑ r ∈ Finset.range (ℓ + 2), c' r • orthoPoly b r) :=
      continuous_finset_sum_nat _ _ fun r _ ↦ (continuous_orthoPoly hb r).const_smul _
    rw [l2Inner_add_left hb (continuous_orthoPoly hb (ℓ + 2)) hcont_sum
          (continuous_orthoPoly hb j),
        l2Inner_finset_sum_left hb _ _ _
          (fun r _ ↦ (continuous_orthoPoly hb r).const_smul _) (continuous_orthoPoly hb j),
        orthoPoly_orthogonal hb (ℓ + 2) j (by omega), zero_add]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt : r < ℓ + 2 := Finset.mem_range.mp hr
    rw [l2Inner_smul_left, orthoPoly_orthogonal hb r j (by omega), mul_zero]
  have hz2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x ↦ by norm_cast
  have hc_val : ∀ m ∈ Finset.range (j + 2), c m = greenRecCoeff b j m := by
    intro m hm
    have hm_lt : m < j + 2 := Finset.mem_range.mp hm
    have hip := congrArg (fun u ↦ l2Inner b u (orthoPoly b m)) hc
    have hcont_sum : Continuous (∑ r ∈ Finset.range (j + 2), c r • orthoPoly b r) :=
      Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.add hb) continuous_const
        fun r _ ↦ (continuous_orthoPoly hb r).const_smul _
    rw [l2Inner_add_left hb (continuous_orthoPoly hb (j + 2)) hcont_sum
          (continuous_orthoPoly hb m),
        l2Inner_finset_sum_left hb _ _ _
          (fun r _ ↦ (continuous_orthoPoly hb r).const_smul _) (continuous_orthoPoly hb m)] at hip
    have htop_in : l2Inner b (orthoPoly b (j + 2)) (orthoPoly b m) = 0 :=
      orthoPoly_orthogonal hb (j + 2) m (by omega)
    have hsum_eq : ∑ r ∈ Finset.range (j + 2),
        l2Inner b (c r • orthoPoly b r) (orthoPoly b m) =
        c m * l2Inner b (orthoPoly b m) (orthoPoly b m) := by
      have hterm : ∀ r ∈ Finset.range (j + 2),
          l2Inner b (c r • orthoPoly b r) (orthoPoly b m) =
          if r = m then c m * l2Inner b (orthoPoly b m) (orthoPoly b m) else 0 := by
        intro r _
        rw [l2Inner_smul_left]
        split_ifs with hrm
        · subst hrm; rfl
        · rw [orthoPoly_orthogonal hb r m hrm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hm]
    rw [htop_in, zero_add, hsum_eq, mul_comm (c m)] at hip
    unfold greenRecCoeff
    rw [orthoNormConst_sq_inv hb m, hip]
    exact (inv_mul_cancel_left₀ (orthoPoly_normSq_pos hb m).ne' (c m)).symm
  have ht_eq : 2 ≤ j → greenRecCoeff b j (j - 2) = greenRecT b j := by
    intro hj2
    unfold greenRecCoeff greenRecT
    simp only [Nat.not_lt_of_ge hj2, ↓reduceIte]
    rw [greenIterPoly_symm hb j (j - 2)]
    obtain ⟨c', hc'⟩ := greenIterPoly_span_expansion hb (j - 2)
    have hsub2 : j - 2 + 2 = j := Nat.sub_add_cancel hj2
    rw [hsub2] at hc'
    rw [hc', l2Inner_comm]
    have hcont_sum : Continuous (∑ r ∈ Finset.range j, c' r • orthoPoly b r) :=
      Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.add hb) continuous_const
        fun r _ ↦ (continuous_orthoPoly hb r).const_smul _
    rw [l2Inner_add_left hb (continuous_orthoPoly hb j) hcont_sum (continuous_orthoPoly hb j),
        l2Inner_finset_sum_left hb _ _ _
          (fun r _ ↦ (continuous_orthoPoly hb r).const_smul _) (continuous_orthoPoly hb j)]
    have hsum0 : ∑ r ∈ Finset.range j, l2Inner b (c' r • orthoPoly b r) (orthoPoly b j) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [l2Inner_smul_left, orthoPoly_orthogonal hb r j (Finset.mem_range.mp hr).ne, mul_zero]
    rw [hsum0, add_zero, hz2, orthoNormConst_sq_inv hb j, inv_inv]
  rw [hc]
  have hsum_split : ∑ r ∈ Finset.range (j + 2), c r • orthoPoly b r =
      greenRecCoeff b j (j + 1) • orthoPoly b (j + 1) +
      greenRecCoeff b j j • orthoPoly b j +
      (if 1 ≤ j then greenRecCoeff b j (j - 1) • orthoPoly b (j - 1) else 0) +
      (if 2 ≤ j then greenRecT b j • orthoPoly b (j - 2) else 0) := by
    rw [Finset.sum_range_succ, hc_val (j + 1) (Finset.mem_range.mpr (by omega))]
    cases j with
    | zero =>
        rw [Finset.sum_range_one, hc_val 0 (Finset.mem_range.mpr (by omega))]
        simp [add_comm]
    | succ k =>
        rw [Finset.sum_range_succ, hc_val (k + 1) (Finset.mem_range.mpr (by omega))]
        cases k with
        | zero =>
            rw [Finset.sum_range_one, hc_val 0 (Finset.mem_range.mpr (by omega))]
            simp only [Nat.add_sub_cancel, le_refl, ↓reduceIte, Nat.reduceLeDiff]
            abel
        | succ m =>
            rw [Finset.sum_range_succ, hc_val (m + 1) (Finset.mem_range.mpr (by omega)),
              Finset.sum_range_succ, hc_val m (Finset.mem_range.mpr (by omega))]
            have hrem : ∑ r ∈ Finset.range m, c r • orthoPoly b r = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by
                have hr_lt : r < m := Finset.mem_range.mp hr
                rw [hc_val r (Finset.mem_range.mpr (by omega))]
                unfold greenRecCoeff
                rw [horth_lt r (by omega), mul_zero, zero_smul]
            have ht_m := ht_eq (by omega)
            have hsub_m : m + 1 + 1 - 2 = m := by omega
            have hsub_m1 : m + 1 + 1 - 1 = m + 1 := by omega
            rw [hsub_m] at ht_m
            rw [hrem, zero_add, ht_m]
            simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, ↓reduceIte]
            rw [hsub_m1, hsub_m]
            abel
  rw [hsum_split]
  abel

/-- Even-index stride-$2$ product formula $d_{2m}^{-2} = d_0^{-2} \prod_{r=1}^m t_{2r}$
(`Theorem 4.7`). -/
theorem orthoNormConst_even_prod {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) →
      (orthoNormConst b (2 * m)) ^ (-2 : ℤ) =
        (orthoNormConst b 0) ^ (-2 : ℤ) *
          ∏ r ∈ Finset.Icc 1 m, greenRecT b (2 * r)
  | 0 => by simp
  | m + 1 => by
      have ih := orthoNormConst_even_prod hb m
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm (greenRecT b (2 * (m + 1))),
        ← mul_assoc, ← ih]
      unfold greenRecT
      have hge : ¬ (2 * (m + 1) < 2) := by omega
      have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
      simp only [hge, ↓reduceIte, hsub]
      have hd_ne : orthoNormConst b (2 * m) ≠ 0 := (orthoNormConst_pos hb (2 * m)).ne'
      have hz2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x ↦ by norm_cast
      rw [hz2, hz2]
      field_simp [hd_ne]

/-- Odd-index stride-$2$ product formula $d_{2m+1}^{-2} = d_1^{-2} \prod_{r=1}^m t_{2r+1}$
(`Theorem 4.7`). -/
theorem orthoNormConst_odd_prod {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) →
      (orthoNormConst b (2 * m + 1)) ^ (-2 : ℤ) =
        (orthoNormConst b 1) ^ (-2 : ℤ) *
          ∏ r ∈ Finset.Icc 1 m, greenRecT b (2 * r + 1)
  | 0 => by simp
  | m + 1 => by
      have ih := orthoNormConst_odd_prod hb m
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm (greenRecT b (2 * (m + 1) + 1)),
        ← mul_assoc, ← ih]
      unfold greenRecT
      have hge : ¬ (2 * (m + 1) + 1 < 2) := by omega
      have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
      simp only [hge, ↓reduceIte, hsub]
      have hd_ne : orthoNormConst b (2 * m + 1) ≠ 0 :=
        (orthoNormConst_pos hb (2 * m + 1)).ne'
      have hz2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x ↦ by norm_cast
      rw [hz2, hz2]
      field_simp [hd_ne]

/-- Unified stride-$2$ product formula for $d_j^{-2}$ across all $j \ge 0$ (`Theorem 4.7`):
$d_j^{-2} = d_{j \bmod 2}^{-2} \prod_{r=1}^{\lfloor j/2 \rfloor} t_{2r + (j \bmod 2)}$. -/
theorem orthoNormConst_stride2_prod {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    (orthoNormConst b j) ^ (-2 : ℤ) =
      (orthoNormConst b (j % 2)) ^ (-2 : ℤ) *
        ∏ r ∈ Finset.Icc 1 (j / 2), greenRecT b (2 * r + j % 2) := by
  rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
  · have hj : j = 2 * (j / 2) := by omega
    conv_lhs => rw [hj]
    simpa [hmod] using orthoNormConst_even_prod hb (j / 2)
  · have hj : j = 2 * (j / 2) + 1 := by omega
    conv_lhs => rw [hj]
    simpa [hmod] using orthoNormConst_odd_prod hb (j / 2)

/-- **Corollary 4.8** (`Corollary 3termrecON`): for all $j \ge 0$, the orthonormalized
Green-iterated sequence $\tilde{g}_{j+1} = G_{\mathrm{op}}(\pi_j)$ satisfies
$$\tilde{g}_{j+1} = \sqrt{t_{j+2}}\,\pi_{j+2} +
  d_j d_{j+1}^{-1} c_{j,j+1} \pi_{j+1} + c_{j,j} \pi_j +
  (if\ 1 \le j\ then\ d_j d_{j-1}^{-1} c_{j,j-1} \pi_{j-1}\ else\ 0) +
  (if\ 2 \le j\ then\ \sqrt{t_j}\,\pi_{j-2}\ else\ 0).$$ -/
theorem greenIterLegendre_recursion {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    greenIterLegendre b (j + 1) =
      Real.sqrt (greenRecT b (j + 2)) • legendrePoly b (j + 2) +
        (orthoNormConst b j * (orthoNormConst b (j + 1))⁻¹ * greenRecCoeff b j (j + 1)) •
          legendrePoly b (j + 1) +
        greenRecCoeff b j j • legendrePoly b j +
        (if 1 ≤ j then
          (orthoNormConst b j * (orthoNormConst b (j - 1))⁻¹ * greenRecCoeff b j (j - 1)) •
            legendrePoly b (j - 1)
         else 0) +
        (if 2 ≤ j then Real.sqrt (greenRecT b j) • legendrePoly b (j - 2) else 0) := by
  have hz2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x ↦ by norm_cast
  have hG_smul : greenIterLegendre b (j + 1) = orthoNormConst b j • greenIterPoly b (j + 1) := by
    simp only [greenIterLegendre, greenIterPoly, legendrePoly]
    exact dirichlet_unique hb
      (dirichlet_solver hb ((continuous_orthoPoly hb j).const_smul (orthoNormConst b j))).1
      (hasWeakLaplacian_smul hb (orthoNormConst b j)
        (dirichlet_solver hb (continuous_orthoPoly hb j)).1)
      (by simp [greenOperator_q1 hb]) (by simp [greenOperator_q2 hb])
  rw [hG_smul, greenIterPoly_recursion hb j]
  have hd_pos : ∀ m, 0 < orthoNormConst b m := orthoNormConst_pos hb
  have hpi : ∀ (m : ℕ) (a : ℝ),
      orthoNormConst b j • (a • orthoPoly b m) =
        (orthoNormConst b j * (orthoNormConst b m)⁻¹ * a) • legendrePoly b m := by
    intro m a
    unfold legendrePoly
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [(hd_pos m).ne']
  have hsqrt_top :
      orthoNormConst b j * (orthoNormConst b (j + 2))⁻¹ =
        Real.sqrt (greenRecT b (j + 2)) := by
    unfold greenRecT
    have hj2 : ¬ (j + 2 < 2) := by omega
    simp only [hj2, ↓reduceIte, Nat.add_sub_cancel, hz2]
    have hsq : (orthoNormConst b j) ^ 2 * ((orthoNormConst b (j + 2)) ^ 2)⁻¹ =
        (orthoNormConst b j * (orthoNormConst b (j + 2))⁻¹) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (hd_pos _).le (inv_nonneg.mpr (hd_pos _).le))]
  have hsqrt_bot : 2 ≤ j →
      orthoNormConst b j * (orthoNormConst b (j - 2))⁻¹ * greenRecT b j =
        Real.sqrt (greenRecT b j) := by
    intro hj2
    unfold greenRecT
    simp only [Nat.not_lt_of_ge hj2, ↓reduceIte, hz2]
    have hsq : (orthoNormConst b (j - 2)) ^ 2 * ((orthoNormConst b j) ^ 2)⁻¹ =
        (orthoNormConst b (j - 2) * (orthoNormConst b j)⁻¹) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (hd_pos _).le (inv_nonneg.mpr (hd_pos _).le))]
    field_simp [(hd_pos _).ne']
  ext p
  have hp0 := congrFun (hpi (j + 2) 1) p
  have hp1 := congrFun (hpi (j + 1) (greenRecCoeff b j (j + 1))) p
  have hp2 := congrFun (hpi j (greenRecCoeff b j j)) p
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul, mul_one,
    apply_ite (fun f : BubbleDiamondFractal b → ℝ ↦ f p), Pi.zero_apply] at hp0 hp1 hp2 ⊢
  rw [hsqrt_top] at hp0
  rw [mul_inv_cancel₀ (hd_pos j).ne', one_mul] at hp2
  have h1_term : (orthoNormConst b j *
      (if 1 ≤ j then greenRecCoeff b j (j - 1) * orthoPoly b (j - 1) p else 0)) =
      if 1 ≤ j then
        orthoNormConst b j * (orthoNormConst b (j - 1))⁻¹ * greenRecCoeff b j (j - 1) *
          legendrePoly b (j - 1) p
      else 0 := by
    split_ifs with hj1
    · have hp3 := congrFun (hpi (j - 1) (greenRecCoeff b j (j - 1))) p
      simp only [Pi.smul_apply, smul_eq_mul] at hp3
      linarith
    · ring
  have h2_term : (orthoNormConst b j *
      (if 2 ≤ j then greenRecT b j * orthoPoly b (j - 2) p else 0)) =
      if 2 ≤ j then Real.sqrt (greenRecT b j) * legendrePoly b (j - 2) p else 0 := by
    split_ifs with hj2
    · have hp4 := congrFun (hpi (j - 2) (greenRecT b j)) p
      simp only [Pi.smul_apply, smul_eq_mul] at hp4
      rw [hsqrt_bot hj2] at hp4
      linarith
    · ring
  repeat rw [mul_add]
  rw [hp0, hp1, hp2, h1_term, h2_term]

theorem orthoPoly_norm_eq_inv_orthoNormConst (b j : ℕ) :
    Real.sqrt (l2Inner b (orthoPoly b j) (orthoPoly b j)) = (orthoNormConst b j)⁻¹ := by
  unfold orthoNormConst
  exact (inv_inv _).symm

/-- **Corollary 4.9** (`Corollary cor:bdseq`): for all $j \ge 0$, the recursion coefficients
$t_j = d_{j-2}^2 d_j^{-2}$ ($j \ge 2$, $t_0 = t_1 = 0$) and
$s_j = c_{j,j} = d_j^2 \langle g_{j+1}, p_j \rangle$ satisfy
$$0 \le t_j \le \|G\|_2^2, \qquad -\|G\|_2 \le s_j \le 0,$$
and for all $m \ge 0$,
$$\|p_{2m}\|_{L^2(K_b, \mu)} = d_{2m}^{-1} \le d_0^{-1} \|G\|_2^m, \qquad
  \|p_{2m+1}\|_{L^2(K_b, \mu)} = d_{2m+1}^{-1} \le d_1^{-1} \|G\|_2^m.$$ -/
theorem greenIterCoeff_bounds {b : ℕ} (hb : 1 ≤ b) :
    (∀ j : ℕ, 0 ≤ greenRecT b j ∧ greenRecT b j ≤ greenL2NormSq b) ∧
    (∀ j : ℕ, -Real.sqrt (greenL2NormSq b) ≤ greenRecCoeff b j j ∧ greenRecCoeff b j j ≤ 0) ∧
    (∀ m : ℕ, (orthoNormConst b (2 * m))⁻¹ ≤
      (orthoNormConst b 0)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m) ∧
    (∀ m : ℕ, (orthoNormConst b (2 * m + 1))⁻¹ ≤
      (orthoNormConst b 1)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hd_pos : ∀ k, 0 < orthoNormConst b k := orthoNormConst_pos hb
  have hz2 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x ↦ by norm_cast
  have hcs_gl2 : ∀ j m : ℕ,
      (l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b m)) ^ 2 ≤
        greenL2NormSq b * l2Inner b (orthoPoly b j) (orthoPoly b j) *
          l2Inner b (orthoPoly b m) (orthoPoly b m) := by
    intro j m
    set A := l2Inner b (greenIterPoly b (j + 1)) (greenIterPoly b (j + 1))
    set B := l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b m)
    set C := l2Inner b (orthoPoly b m) (orthoPoly b m)
    have hg_cont : Continuous (greenIterPoly b (j + 1)) :=
      continuous_greenOperator hb (continuous_orthoPoly hb j)
    have hA_pos : 0 < A := by
      have hne : greenIterPoly b (j + 1) ≠ 0 := fun hz ↦ by
        have hlap := hasWeakLaplacian_greenIterPoly_succ hb j
        rw [hz] at hlap
        exact orthoPoly_ne_zero hb j (HasWeakLaplacian.unique hb hlap (hasWeakLaplacian_zero hb 0))
      exact integral_sq_pos_of_continuous_ne_zero hb hg_cont hne
    have hquad : 0 ≤ l2Inner b ((B / A) • greenIterPoly b (j + 1) - orthoPoly b m)
        ((B / A) • greenIterPoly b (j + 1) - orthoPoly b m) :=
      l2Inner_self_nonneg b _
    have hq1 := l2Inner_sub_left hb (hg_cont.const_smul (B / A)) (continuous_orthoPoly hb m)
      ((hg_cont.const_smul (B / A)).sub (continuous_orthoPoly hb m))
    have hq2 := l2Inner_sub_left hb (hg_cont.const_smul (B / A)) (continuous_orthoPoly hb m)
      (hg_cont.const_smul (B / A))
    have hq3 := l2Inner_sub_left hb (hg_cont.const_smul (B / A)) (continuous_orthoPoly hb m)
      (continuous_orthoPoly hb m)
    have hq2' := l2Inner_comm b ((B / A) • greenIterPoly b (j + 1) - orthoPoly b m)
      ((B / A) • greenIterPoly b (j + 1))
    have hq3' := l2Inner_comm b ((B / A) • greenIterPoly b (j + 1) - orthoPoly b m)
      (orthoPoly b m)
    have hq2_rhs :
        l2Inner b ((B / A) • greenIterPoly b (j + 1)) ((B / A) • greenIterPoly b (j + 1)) -
          l2Inner b (orthoPoly b m) ((B / A) • greenIterPoly b (j + 1)) =
        (B / A) * ((B / A) * A) - (B / A) * B := by
      rw [l2Inner_smul_left, l2Inner_comm b (greenIterPoly b (j + 1)), l2Inner_smul_left,
        l2Inner_comm b (orthoPoly b m), l2Inner_smul_left]
    simp only [l2Inner_smul_left] at hq3
    have hcalc : (B / A) * ((B / A) * A) - (B / A) * B - ((B / A) * B - C) =
        (A * C - B ^ 2) / A := by field_simp [hA_pos.ne']; ring
    have hquad' : 0 ≤ (A * C - B ^ 2) / A := by linarith
    have hcs : B ^ 2 ≤ A * C := by
      have := (div_nonneg_iff.mp hquad').resolve_right (fun h ↦ by linarith) |>.1
      linarith
    have hGl2 : A ≤ greenL2NormSq b * l2Inner b (orthoPoly b j) (orthoPoly b j) := by
      have hbnd := greenOperator_l2_bound hb (continuous_orthoPoly hb j)
      have heq : A = ∫ p, (greenOperator b (orthoPoly b j) p) ^ 2 ∂(selfSimilarMeasure b) := by
        unfold A l2Inner greenIterPoly
        exact integral_congr_ae (ae_of_all _ fun p ↦ (sq _).symm)
      rw [heq]
      convert hbnd using 2
      unfold l2Inner
      exact integral_congr_ae (ae_of_all _ fun p ↦ (sq (orthoPoly b j p)).symm)
    exact hcs.trans (mul_le_mul_of_nonneg_right hGl2 (l2Inner_self_nonneg b _))
  have ht_bounds : ∀ j : ℕ, 0 ≤ greenRecT b j ∧ greenRecT b j ≤ greenL2NormSq b := by
    intro j
    by_cases hj2 : j < 2
    · unfold greenRecT
      simp only [hj2, ↓reduceIte]
      exact ⟨le_rfl, greenL2NormSq_nonneg b⟩
    have hj2_ge : 2 ≤ j := Nat.le_of_not_lt hj2
    have hnonneg : 0 ≤ greenRecT b j := by
      unfold greenRecT; simp only [hj2, ↓reduceIte, hz2]; positivity
    refine ⟨hnonneg, ?_⟩
    have hsym : greenRecT b j * (orthoNormConst b (j - 2)) ^ (-2 : ℤ) =
        |l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b (j - 2))| := by
      rw [greenIterPoly_symm hb j (j - 2)]
      obtain ⟨c', hc'⟩ := greenIterPoly_span_expansion hb (j - 2)
      rw [Nat.sub_add_cancel hj2_ge] at hc'
      rw [hc', l2Inner_comm]
      have hcont_sum : Continuous (∑ r ∈ Finset.range j, c' r • orthoPoly b r) :=
        Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.add hb) continuous_const
          fun r _ ↦ (continuous_orthoPoly hb r).const_smul _
      rw [l2Inner_add_left hb (continuous_orthoPoly hb j) hcont_sum (continuous_orthoPoly hb j),
          l2Inner_finset_sum_left hb _ _ _
            (fun r _ ↦ (continuous_orthoPoly hb r).const_smul _) (continuous_orthoPoly hb j)]
      have hsum0 : ∑ r ∈ Finset.range j, l2Inner b (c' r • orthoPoly b r) (orthoPoly b j) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          rw [l2Inner_smul_left, orthoPoly_orthogonal hb r j (Finset.mem_range.mp hr).ne, mul_zero]
      rw [hsum0, add_zero, abs_of_pos (orthoPoly_normSq_pos hb j)]
      unfold greenRecT
      simp only [hj2, ↓reduceIte, hz2]
      rw [orthoNormConst_sq_inv hb j, inv_inv]
      field_simp [(hd_pos (j - 2)).ne']
    have hprod_sq : (greenRecT b j * (orthoNormConst b (j - 2)) ^ (-2 : ℤ)) ^ 2 ≤
        greenL2NormSq b *
          ((orthoNormConst b j) ^ (-2 : ℤ) * (orthoNormConst b (j - 2)) ^ (-2 : ℤ)) := by
      rw [hsym, sq_abs]
      have hd_j : l2Inner b (orthoPoly b j) (orthoPoly b j) = (orthoNormConst b j) ^ (-2 : ℤ) := by
        rw [hz2, orthoNormConst_sq_inv hb j, inv_inv]
      have hd_jm2 : l2Inner b (orthoPoly b (j - 2)) (orthoPoly b (j - 2)) =
          (orthoNormConst b (j - 2)) ^ (-2 : ℤ) := by
        rw [hz2, orthoNormConst_sq_inv hb (j - 2), inv_inv]
      simpa [hd_j, hd_jm2, mul_assoc] using hcs_gl2 j (j - 2)
    have ht_def : greenRecT b j =
        (orthoNormConst b (j - 2)) ^ 2 * (orthoNormConst b j) ^ (-2 : ℤ) := by
      unfold greenRecT; simp [hj2]
    have h_pos_factor : 0 < greenRecT b j * ((orthoNormConst b (j - 2)) ^ (-2 : ℤ)) ^ 2 := by
      have ht_pos : 0 < greenRecT b j := by
        rw [ht_def]; exact mul_pos (pow_pos (hd_pos _) 2) (zpow_pos (hd_pos _) _)
      exact mul_pos ht_pos (pow_pos (zpow_pos (hd_pos _) _) 2)
    have hdiff_le : greenRecT b j * ((orthoNormConst b (j - 2)) ^ (-2 : ℤ)) ^ 2 *
        (greenRecT b j - greenL2NormSq b) ≤ 0 := by
      have hid : greenRecT b j * ((orthoNormConst b (j - 2)) ^ (-2 : ℤ)) ^ 2 *
          (greenRecT b j - greenL2NormSq b) =
          (greenRecT b j * (orthoNormConst b (j - 2)) ^ (-2 : ℤ)) ^ 2 -
            greenL2NormSq b *
              ((orthoNormConst b j) ^ (-2 : ℤ) * (orthoNormConst b (j - 2)) ^ (-2 : ℤ)) := by
        rw [ht_def]
        have hd_ne : orthoNormConst b (j - 2) ≠ 0 := (hd_pos (j - 2)).ne'
        have hdj_ne : orthoNormConst b j ≠ 0 := (hd_pos j).ne'
        simp only [hz2]; field_simp [hd_ne, hdj_ne]
      linarith
    linarith [nonpos_of_mul_nonpos_right hdiff_le h_pos_factor]
  have hs_bounds : ∀ j : ℕ,
      -Real.sqrt (greenL2NormSq b) ≤ greenRecCoeff b j j ∧ greenRecCoeff b j j ≤ 0 := by
    intro j
    have hhip_nonpos : l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b j) ≤ 0 := by
      have hlap := hasWeakLaplacian_greenIterPoly_succ hb j
      have hgg := gauss_green hb hlap hlap.1
      have hq1 : greenIterPoly b (j + 1) (q1Fractal b) = 0 := greenOperator_q1 hb _
      have hq2 : greenIterPoly b (j + 1) (q2Fractal b) = 0 := greenOperator_q2 hb _
      rw [hq1, hq2] at hgg
      simp only [zero_mul, add_zero] at hgg
      have hE_nonneg : 0 ≤ energyForm b (restrictStar (greenIterPoly b (j + 1)))
          (restrictStar (greenIterPoly b (j + 1))) := by
        change 0 ≤ (1 / 4 : ℝ) * (graphEnergy b _ - graphEnergy b _)
        have h0 : graphEnergy b 0 = 0 := by
          rw [graphEnergy_def]; simp [energySeq_def, graphEnergyLevel_def]
        rw [sub_self, h0, sub_zero]
        exact mul_nonneg (by norm_num) (graphEnergy_nonneg hb _)
      have hip_eq : l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b j) =
          ∫ p, orthoPoly b j p * greenIterPoly b (j + 1) p ∂(selfSimilarMeasure b) :=
        l2Inner_comm b _ _
      linarith
    refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hhip_nonpos⟩
    set B := l2Inner b (greenIterPoly b (j + 1)) (orthoPoly b j)
    set C := l2Inner b (orthoPoly b j) (orthoPoly b j)
    have hC_pos : 0 < C := orthoPoly_normSq_pos hb j
    have hB_sq : B ^ 2 ≤ (Real.sqrt (greenL2NormSq b) * C) ^ 2 := by
      calc
        B ^ 2 ≤ greenL2NormSq b * C * C := hcs_gl2 j j
        _ = (Real.sqrt (greenL2NormSq b) * C) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (greenL2NormSq_nonneg b)]; ring
    have hB_ge : -(Real.sqrt (greenL2NormSq b) * C) ≤ B := by
      have hR_nonneg : 0 ≤ Real.sqrt (greenL2NormSq b) * C :=
        mul_nonneg (Real.sqrt_nonneg _) hC_pos.le
      nlinarith
    unfold greenRecCoeff
    rw [orthoNormConst_sq_inv hb j]
    change -Real.sqrt (greenL2NormSq b) ≤ C⁻¹ * B
    calc
      -Real.sqrt (greenL2NormSq b) = C⁻¹ * (-(Real.sqrt (greenL2NormSq b) * C)) := by
        field_simp [hC_pos.ne']
      _ ≤ C⁻¹ * B := mul_le_mul_of_nonneg_left hB_ge (inv_nonneg.mpr hC_pos.le)
  have hprod_icc : ∀ (f : ℕ → ℕ) (s : Finset ℕ),
      ∏ r ∈ s, greenRecT b (f r) ≤ ∏ _r ∈ s, greenL2NormSq b := by
    intro f s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (ht_bounds (f a)).2 ih
          (Finset.prod_nonneg fun r _ ↦ (ht_bounds (f r)).1)
          (greenL2NormSq_nonneg b)
  refine ⟨ht_bounds, hs_bounds, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hprod := orthoNormConst_even_prod hb m
    have hprod_le : (orthoNormConst b (2 * m)) ^ (-2 : ℤ) ≤
        (orthoNormConst b 0) ^ (-2 : ℤ) * (greenL2NormSq b) ^ m := by
      rw [hprod]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (hd_pos 0).le _)
      calc
        ∏ r ∈ Finset.Icc 1 m, greenRecT b (2 * r) ≤
            ∏ _r ∈ Finset.Icc 1 m, greenL2NormSq b := hprod_icc (fun r ↦ 2 * r) (Finset.Icc 1 m)
        _ = (greenL2NormSq b) ^ m := by simp
    have hsq_le : ((orthoNormConst b (2 * m))⁻¹) ^ 2 ≤
        ((orthoNormConst b 0)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (greenL2NormSq_nonneg b)]
      simpa [hz2, inv_pow] using hprod_le
    have hL_nonneg : 0 ≤ (orthoNormConst b (2 * m))⁻¹ := inv_nonneg.mpr (hd_pos _).le
    have hR_nonneg : 0 ≤ (orthoNormConst b 0)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m :=
      mul_nonneg (inv_nonneg.mpr (hd_pos _).le) (pow_nonneg (Real.sqrt_nonneg _) _)
    nlinarith
  · have hprod := orthoNormConst_odd_prod hb m
    have hprod_le : (orthoNormConst b (2 * m + 1)) ^ (-2 : ℤ) ≤
        (orthoNormConst b 1) ^ (-2 : ℤ) * (greenL2NormSq b) ^ m := by
      rw [hprod]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (hd_pos 1).le _)
      calc
        ∏ r ∈ Finset.Icc 1 m, greenRecT b (2 * r + 1) ≤
            ∏ _r ∈ Finset.Icc 1 m, greenL2NormSq b :=
          hprod_icc (fun r ↦ 2 * r + 1) (Finset.Icc 1 m)
        _ = (greenL2NormSq b) ^ m := by simp
    have hsq_le : ((orthoNormConst b (2 * m + 1))⁻¹) ^ 2 ≤
        ((orthoNormConst b 1)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (greenL2NormSq_nonneg b)]
      simpa [hz2, inv_pow] using hprod_le
    have hL_nonneg : 0 ≤ (orthoNormConst b (2 * m + 1))⁻¹ := inv_nonneg.mpr (hd_pos _).le
    have hR_nonneg : 0 ≤ (orthoNormConst b 1)⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ m :=
      mul_nonneg (inv_nonneg.mpr (hd_pos _).le) (pow_nonneg (Real.sqrt_nonneg _) _)
    nlinarith

/-- Unified $L^2(K_b, \mu)$ norm bound across all $j \ge 0$ (`Corollary 4.9`):
$\|p_j\|_{L^2(K_b, \mu)} = d_j^{-1} \le d_{j \bmod 2}^{-1} \|G\|_2^{\lfloor j/2 \rfloor}$. -/
theorem orthoPoly_norm_stride2_le {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    Real.sqrt (l2Inner b (orthoPoly b j) (orthoPoly b j)) ≤
      (orthoNormConst b (j % 2))⁻¹ * (Real.sqrt (greenL2NormSq b)) ^ (j / 2) := by
  rw [orthoPoly_norm_eq_inv_orthoNormConst]
  obtain ⟨_, _, heven, hodd⟩ := greenIterCoeff_bounds hb
  rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
  · have hj : j = 2 * (j / 2) := by omega
    conv_lhs => rw [hj]
    simpa [hmod] using heven (j / 2)
  · have hj : j = 2 * (j / 2) + 1 := by omega
    conv_lhs => rw [hj]
    simpa [hmod] using hodd (j / 2)

end Papers.arxiv_2411_16881
