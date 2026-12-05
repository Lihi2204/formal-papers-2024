module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Marimuthu, A. Jeeva, Nasir Ali,
   "Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions",
   arXiv:2408.01466 (v1), https://arxiv.org/abs/2408.01466. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01466.PowerSeries

/-!
# Coefficient Characterizations and Sufficient Criteria for Univalent Subclasses

Proves the coefficient criteria of Section 1 of `arXiv:2408.01466v1`:

- **Lemmas 1.2 & 1.3** (`isClassSj_iff_tsum_le`, `isClassS_iff_tsum_le`,
  `isClassRj_iff_tsum_le`, `isClassR_iff_tsum_le`): Necessary and sufficient coefficient
  inequalities for negative-coefficient functions in $\mathcal{A}(j)$ and $\mathcal{H}$ to belong
  to $\mathcal{S}_j(\delta, \eta, \tau)$, $\mathcal{S}(\delta, \eta, \tau)$,
  $\mathcal{R}_j(\delta, \eta, \tau)$, and $\mathcal{R}(\delta, \eta, \tau)$.
- **Lemma 1.5** (`isClassK_of_summable_tsum_le`, `isClassK_of_hasSum_tsum_le`): Sufficient
  coefficient inequality for $f \in \mathcal{A}$ to belong to $\mathcal{K}(\eta, \delta)$.
- **Lemma 1.6** (`isClassREta_of_summable_tsum_le`, `isClassREta_of_hasSum_tsum_le`,
  `counterexample_lemma_1_6_printed`): Sharp sufficient coefficient inequality
  $\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| \le |\delta|$ for $f \in \mathcal{R}(\eta, \delta)$
  together with an explicit counterexample showing that the printed bound $2|\delta|$ in
  `main.tex:187` does not suffice.

## Main declarations

- `isClassSj_iff_tsum_le`, `isClassS_iff_tsum_le`: Lemma 1.2.
- `isClassRj_iff_tsum_le`, `isClassR_iff_tsum_le`: Lemma 1.3.
- `isClassK_of_summable_tsum_le`, `isClassK_of_hasSum_tsum_le`: Lemma 1.5.
- `isClassREta_of_summable_tsum_le`, `isClassREta_of_hasSum_tsum_le`,
  `counterexample_lemma_1_6_printed`: Lemma 1.6 (repaired bound and counterexample).

## Source correspondence

* `main.tex` (`arXiv:2408.01466v1`):
  - Lemma 1.2 (`main.tex:158-161`): `isClassSj_iff_tsum_le`, `isClassS_iff_tsum_le`.
  - Lemma 1.3 (`main.tex:162-165`): `isClassRj_iff_tsum_le`, `isClassR_iff_tsum_le`.
  - Lemma 1.5 (`main.tex:180-184`): `isClassK_of_summable_tsum_le`, `isClassK_of_hasSum_tsum_le`.
  - Lemma 1.6 (`main.tex:185-188`): `isClassREta_of_summable_tsum_le`,
    `isClassREta_of_hasSum_tsum_le`, `counterexample_lemma_1_6_printed`.

## Formalization Notes

- In `main.tex:185-188` (Lemma 1.6), the hypothesis is printed with right-hand side $2|\delta|$
  instead of $|\delta|$. For $\eta = 0$, $\delta = 1$, and $f(z) = z + \frac{3}{4}z^2 \in
  \mathcal{A}$, the coefficient sum equals $\frac{3}{2} \le 2|\delta|$ while
  $\mathrm{Re}(1 + \delta^{-1}(f'(-3/4) - 1)) = -\frac{1}{8} \le 0$
  (`counterexample_lemma_1_6_printed`). The sharp bound
  $\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| \le |\delta|$ (`isClassREta_of_summable_tsum_le`) is
  proved and matches the bound applied in Theorems 2.4 and 3.2 (`main.tex:383, 423`).
-/

public section

open Filter Metric Set Topology
open scoped Real Topology

namespace Papers.arxiv_2408_01466

/-! ### Common Summation Helpers -/

private lemma hasSum_eq_of_sum_eq {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {s₁ s₂ : α} (h : HasSum f s₁) (heq : s₁ = s₂) : HasSum f s₂ :=
  heq ▸ h

private lemma strict_tsum_pow_lt_of_le {c : ℕ → ℝ} {B : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hc0 : ∀ n : ℕ, 0 ≤ c n) (hsum : Summable c) (hle : (∑' n : ℕ, c n) ≤ B) (hB : 0 < B)
    {z : ℂ} (hz : z ∈ puncturedUnitDisc) :
    (∑' n : ℕ, c n * ‖z‖ ^ (n + j)) < B := by
  rw [mem_puncturedUnitDisc_iff] at hz
  by_cases hall : ∀ n : ℕ, c n = 0
  · simp [hall, hB]
  · push Not at hall
    obtain ⟨n₀, hn₀⟩ := hall
    have hcn₀ : 0 < c n₀ := lt_of_le_of_ne (hc0 n₀) (Ne.symm hn₀)
    have hpow_le : ∀ n : ℕ, ‖z‖ ^ (n + j) ≤ 1 := fun n ↦ pow_le_one₀ (norm_nonneg z) hz.2.le
    have hpow_lt : ‖z‖ ^ (n₀ + j) < 1 := pow_lt_one₀ (norm_nonneg z) hz.2 (by omega)
    have hsum_z : Summable fun n : ℕ ↦ c n * ‖z‖ ^ (n + j) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hc0 n) (hpow_le n)) hsum
    have hlt : (∑' n : ℕ, c n * ‖z‖ ^ (n + j)) < ∑' n : ℕ, c n :=
      Summable.tsum_lt_tsum (fun n ↦ mul_le_of_le_one_right (hc0 n) (hpow_le n))
        (i := n₀) (mul_lt_of_lt_one_right hcn₀ hpow_lt) hsum_z hsum
    exact hlt.trans_le hle

private lemma summable_and_tsum_le_of_Ioo {w : ℕ → ℝ} {B : ℝ} {j : ℕ}
    (hw0 : ∀ n : ℕ, 0 ≤ w n)
    (hIoo : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      Summable (fun n : ℕ ↦ w n * r ^ (n + j)) ∧ (∑' n : ℕ, w n * r ^ (n + j)) ≤ B) :
    Summable w ∧ (∑' n : ℕ, w n) ≤ B := by
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, w n ≤ B := fun N ↦ by
    have hcont : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, w n * r ^ (n + j) := by
      induction N with
      | zero => simp [continuous_const]
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (continuous_const.mul (continuous_pow (N + j)))
    let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    have hr_tendsto : Tendsto r atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [r] using tendsto_const_nhds.sub h0
    have htend : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range N, w n * r k ^ (n + j))
        atTop (𝓝 (∑ n ∈ Finset.range N, w n)) := by
      simpa [Function.comp_def] using (hcont.tendsto 1).comp hr_tendsto
    refine le_of_tendsto' htend fun k ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hr_mem : r k ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [r]; rw [sub_pos, div_lt_one hk_pos]; linarith
      · dsimp only [r]; rw [sub_lt_self_iff]; positivity
    obtain ⟨hsum_r, hle_r⟩ := hIoo (r k) hr_mem
    exact (hsum_r.sum_le_tsum (Finset.range N) fun n _ ↦
      mul_nonneg (hw0 n) (pow_nonneg hr_mem.1.le _)).trans hle_r
  exact ⟨summable_of_sum_range_le hw0 hpart, Real.tsum_le_of_sum_range_le hw0 hpart⟩

/-! ### Lemma 1.2: Characterization of $\mathcal{S}_j(\delta, \eta, \tau)$ -/

private def coeffSC (j : ℕ) (η : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (η * ((n + j : ℕ) : ℝ) + 1) * a (n + j + 1)

private def coeffSD (j : ℕ) (η : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + j : ℕ) : ℝ) * coeffSC j η a n

private noncomputable def coeffSW (j : ℕ) (η τ : ℝ) (δ : ℂ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (η * ((n + j : ℕ) : ℝ) + 1) * (((n + j + 1 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * a (n + j + 1)

private noncomputable def classSDen (η : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (η : ℂ) * z * deriv f z + ((1 - η : ℝ) : ℂ) * f z

private noncomputable def classSNum (η : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) - classSDen η f z

private lemma coeffSW_eq (j : ℕ) (η τ : ℝ) (δ : ℂ) (a : ℕ → ℝ) (n : ℕ) :
    coeffSW j η τ δ a n = coeffSD j η a n + (τ * ‖δ‖) * coeffSC j η a n := by
  dsimp only [coeffSW, coeffSD, coeffSC]
  push_cast
  ring

private lemma hasSum_classS_den_num {j : ℕ} {η : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hf : IsInClassAj j f a) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (coeffSC j η a n : ℂ) * z ^ (n + j + 1)) (z - classSDen η f z) ∧
      HasSum (fun n : ℕ ↦ (coeffSD j η a n : ℂ) * z ^ (n + j + 1)) (-classSNum η f z) := by
  obtain ⟨hj, ha0, hsum_f⟩ := hf
  have hpad := hasSum_of_isInClassAj ⟨hj, ha0, hsum_f⟩
  obtain ⟨-, hsum_df, hsum_ddf⟩ :=
    hasSum_sub_one_mul_of_hasSum_sub (c := fun m : ℕ ↦ (shiftedCoeffAj j a m : ℂ)) hpad
  intro z hz
  have h1 := hpad z hz
  have h2 := (hsum_df z hz).mul_left ((η : ℂ) * z)
  have h3 := h1.mul_left ((1 - η : ℝ) : ℂ)
  have h4 := (hsum_ddf z hz).mul_left ((η : ℂ) * z ^ 2)
  have h5 := (hsum_df z hz).mul_left z
  let p : ℕ → ℝ := fun m ↦ if m < j + 1 then 0 else a m
  let f₁ : ℕ → ℂ := fun n ↦ ((η * ((n + 1 : ℕ) : ℝ) + 1) * p (n + 2) : ℂ) * z ^ (n + 2)
  have hcomb1 := h2.add h3
  have hcomb1' : HasSum f₁ (z - classSDen η f z) :=
    hasSum_eq_of_sum_eq
      (hcomb1.congr_fun fun n ↦ by dsimp only [f₁, p]; rw [shiftedCoeffAj_def]; push_cast; ring)
      (by dsimp only [classSDen]; push_cast; ring)
  have hden : HasSum (fun n : ℕ ↦ (coeffSC j η a n : ℂ) * z ^ (n + j + 1))
      (z - classSDen η f z) := by
    have hzero : ∑ n ∈ Finset.range (j - 1), f₁ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn' : n < j - 1 := Finset.mem_range.mp hn
        dsimp only [f₁, p]; rw [ite_eq_left (by omega)]; simp
    have htail : HasSum (fun m : ℕ ↦ f₁ (m + (j - 1))) (z - classSDen η f z) := by
      have hshift := (hasSum_nat_add_iff' (j - 1) (f := f₁)).mpr hcomb1'
      rwa [hzero, sub_zero] at hshift
    refine htail.congr_fun fun m ↦ ?_
    dsimp only [f₁, coeffSC, p]
    rw [ite_eq_right (by omega), show m + (j - 1) + 1 = m + j by omega,
      show m + (j - 1) + 2 = m + j + 1 by omega]
    push_cast; ring
  have hcomb2 := (h5.add h4).sub hcomb1
  let f₂ : ℕ → ℂ := fun n ↦
    (((n + 1 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * p (n + 2) : ℂ) * z ^ (n + 2)
  have hcomb2' : HasSum f₂ (-classSNum η f z) :=
    hasSum_eq_of_sum_eq
      (hcomb2.congr_fun fun n ↦ by dsimp only [f₂, p]; rw [shiftedCoeffAj_def]; push_cast; ring)
      (by dsimp only [classSNum, classSDen]; push_cast; ring)
  have hnum : HasSum (fun n : ℕ ↦ (coeffSD j η a n : ℂ) * z ^ (n + j + 1))
      (-classSNum η f z) := by
    have hzero : ∑ n ∈ Finset.range (j - 1), f₂ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn' : n < j - 1 := Finset.mem_range.mp hn
        dsimp only [f₂, p]; rw [ite_eq_left (by omega)]; simp
    have htail : HasSum (fun m : ℕ ↦ f₂ (m + (j - 1))) (-classSNum η f z) := by
      have hshift := (hasSum_nat_add_iff' (j - 1) (f := f₂)).mpr hcomb2'
      rwa [hzero, sub_zero] at hshift
    refine htail.congr_fun fun m ↦ ?_
    dsimp only [f₂, coeffSD, coeffSC, p]
    rw [ite_eq_right (by omega), show m + (j - 1) + 1 = m + j by omega,
      show m + (j - 1) + 2 = m + j + 1 by omega]
    push_cast; ring
  exact ⟨hden, hnum⟩

private lemma classSDen_im_eq_zero_of_real {j : ℕ} {η : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hf : IsInClassAj j f a) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (classSDen η f t).im = 0 := by
  have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  obtain ⟨hs1, -⟩ := hasSum_classS_den_num (η := η) hf t htb
  have him := Complex.imCLM.hasSum hs1
  have h0 : (fun n : ℕ ↦ Complex.imCLM ((coeffSC j η a n : ℂ) * (t : ℂ) ^ (n + j + 1))) =
      fun _ ↦ 0 := by
    ext n
    change ((coeffSC j η a n : ℂ) * (t : ℂ) ^ (n + j + 1)).im = 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [h0] at him
  have heq := (him.unique hasSum_zero).symm
  change 0 = ((t : ℂ) - classSDen η f t).im at heq
  rw [Complex.sub_im, Complex.ofReal_im] at heq
  linarith

private lemma classSNum_im_eq_zero_of_real {j : ℕ} {η : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hf : IsInClassAj j f a) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (classSNum η f t).im = 0 := by
  have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  obtain ⟨-, hs2⟩ := hasSum_classS_den_num (η := η) hf t htb
  have him := Complex.imCLM.hasSum hs2
  have h0 : (fun n : ℕ ↦ Complex.imCLM ((coeffSD j η a n : ℂ) * (t : ℂ) ^ (n + j + 1))) =
      fun _ ↦ 0 := by
    ext n
    change ((coeffSD j η a n : ℂ) * (t : ℂ) ^ (n + j + 1)).im = 0
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [h0] at him
  have heq := (him.unique hasSum_zero).symm
  change 0 = (-classSNum η f t).im at heq
  rw [Complex.neg_im] at heq
  linarith

private lemma classSDen_re_pos_on_Ioo {j : ℕ} {η : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hf : IsInClassAj j f a) (hden_ne : ∀ z ∈ puncturedUnitDisc, classSDen η f z ≠ 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (classSDen η f r).re := by
  have hD_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (classSDen η f t).re ≠ 0 := by
    intro t ht hzero
    have ht_disc : (t : ℂ) ∈ puncturedUnitDisc := by
      rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht
    exact hden_ne t ht_disc (Complex.ext hzero (classSDen_im_eq_zero_of_real hf ht))
  obtain ⟨hfA_diff, hf0, hdf0⟩ := isInClassA_iff.mp hf.isInClassA
  obtain ⟨-, hdg1, -, -⟩ := tailSeries_differentiableOn_and_hasSum
    (c := fun m : ℕ ↦ (shiftedCoeffAj j a m : ℂ)) (hasSum_of_isInClassAj hf)
  have hdf_ball : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := by
    have hsub : DifferentiableOn ℂ (fun w ↦ 1 - deriv (fun z ↦ z - f z) w) (Metric.ball 0 1) :=
      (differentiableOn_const 1).sub hdg1
    refine hsub.congr fun w hw ↦ ?_
    have h1 : HasDerivAt (fun z ↦ z - f z) (1 - deriv f w) w :=
      (hasDerivAt_id w).sub
        (hfA_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    rw [h1.deriv]; ring
  have hφ_cont : ContinuousOn (fun t : ℝ ↦ (classSDen η f t).re) (Set.Icc 0 r) := by
    have hsub : Set.Icc (0 : ℝ) r ⊆ (fun t : ℝ ↦ (t : ℂ)) ⁻¹' Metric.ball 0 1 := fun t ht ↦ by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg ht.1]
      linarith [ht.2, hr.2]
    have hφ_c : DifferentiableOn ℂ (classSDen η f) (Metric.ball 0 1) :=
      (((differentiableOn_const _).mul differentiableOn_id).mul hdf_ball).add
        ((differentiableOn_const _).mul hfA_diff)
    exact Complex.continuous_re.comp_continuousOn
      (hφ_c.continuousOn.comp Complex.continuous_ofReal.continuousOn hsub)
  have hφ_deriv0 : HasDerivAt (fun t : ℝ ↦ (classSDen η f t).re) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ classSDen η f t)
        ((η : ℂ) * 1 + ((1 - η : ℝ) : ℂ) * 1) 0 := by
      have hd1 := ((hasDerivAt_const (0 : ℝ) (η : ℂ)).mul Complex.ofRealCLM.hasDerivAt).mul
        ((hdf_ball.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self zero_lt_one))).hasDerivAt.comp_ofReal)
      have hd2 := (hfA_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one))).hasDerivAt.comp_ofReal.const_mul
        ((1 - η : ℝ) : ℂ)
      have hsum := hd1.add hd2
      change HasDerivAt (fun t : ℝ ↦ classSDen η f t) _ 0 at hsum
      simpa [hf0, hdf0] using hsum
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
    change (((η : ℂ) * 1 + ((1 - η : ℝ) : ℂ) * 1)).re = 1
    simp
  have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (classSDen η f t).re := by
    have hlim := hφ_deriv0.tendsto_slope_zero
    have h0 : (classSDen η f (0 : ℝ)).re = 0 := by simp [classSDen, hf0]
    rw [h0] at hlim
    have hlim' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < t⁻¹ • ((classSDen η f ↑(0 + t)).re - 0) :=
      nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) (t := {0}ᶜ) (fun x hx ↦ hx.ne')
        (hlim.eventually (lt_mem_nhds zero_lt_one))
    filter_upwards [hlim', self_mem_nhdsWithin] with t ht ht0
    rw [Set.mem_Ioi] at ht0
    rw [zero_add, smul_eq_mul, sub_zero, inv_mul_eq_div, div_pos_iff_of_pos_right ht0] at ht
    exact ht
  obtain ⟨t₀, ht₀_pos, ht₀_lt⟩ := (hev_pos.and (Ioo_mem_nhdsGT hr.1)).exists
  by_contra hle0
  have hle0' : (classSDen η f r).re ≤ 0 := not_lt.mp hle0
  rcases eq_or_lt_of_le hle0' with heq0 | hlt0
  · exact hD_ne r hr heq0
  · obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ := intermediate_value_Icc' ht₀_lt.2.le
      (hφ_cont.mono (Set.Icc_subset_Icc ht₀_lt.1.le le_rfl)) ⟨hlt0.le, ht₀_pos.le⟩
    exact hD_ne t₁ ⟨lt_of_lt_of_le ht₀_lt.1 ht₁_mem.1, lt_of_le_of_lt ht₁_mem.2 hr.2⟩ ht₁_zero

private lemma isClassSj_imp_tsum_le {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hη0 : 0 ≤ η) (hf : IsInClassAj j f a)
    (hS : IsClassSj j δ η τ f) :
    Summable (coeffSW j η τ δ a) ∧ (∑' n : ℕ, coeffSW j η τ δ a n) ≤ τ * ‖δ‖ := by
  have ha0 := hf.2.1
  obtain ⟨-, -, -, -, -, -, hden_ne, hnorm_lt⟩ := isClassSj_def.mp hS
  have hc0 : ∀ n : ℕ, 0 ≤ coeffSC j η a n := fun n ↦
    mul_nonneg (by positivity) (ha0 _)
  have hd0 : ∀ n : ℕ, 0 ≤ coeffSD j η a n := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (hc0 n)
  have hw0 : ∀ n : ℕ, 0 ≤ coeffSW j η τ δ a n := fun n ↦ by
    rw [coeffSW_eq]
    exact add_nonneg (hd0 n) (mul_nonneg (mul_nonneg hτ0.le (norm_nonneg δ)) (hc0 n))
  refine summable_and_tsum_le_of_Ioo (j := j) hw0 fun r hr ↦ ?_
  have hz : (r : ℂ) ∈ puncturedUnitDisc := by
    rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr
  have hzb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
  obtain ⟨hs1, hs2⟩ := hasSum_classS_den_num (η := η) hf r hzb
  have hs1_r : HasSum (fun n : ℕ ↦ coeffSC j η a n * r ^ (n + j + 1))
      (r - (classSDen η f r).re) := by
    refine Complex.hasSum_ofReal.mp ?_
    have hcast : ((r - (classSDen η f r).re : ℝ) : ℂ) = (r : ℂ) - classSDen η f r := by
      apply Complex.ext
      · simp
      · simp [classSDen_im_eq_zero_of_real hf hr]
    rw [hcast]
    refine hs1.congr_fun fun n ↦ ?_
    push_cast; rfl
  have hs2_r : HasSum (fun n : ℕ ↦ coeffSD j η a n * r ^ (n + j + 1)) (-(classSNum η f r).re) := by
    refine Complex.hasSum_ofReal.mp ?_
    have hcast : ((-(classSNum η f r).re : ℝ) : ℂ) = -classSNum η f r := by
      apply Complex.ext
      · simp
      · simp [classSNum_im_eq_zero_of_real hf hr]
    rw [hcast]
    refine hs2.congr_fun fun n ↦ ?_
    push_cast; rfl
  have hD_pos : 0 < (classSDen η f r).re := classSDen_re_pos_on_Ioo hf hden_ne hr
  have hD_ne : classSDen η f r ≠ 0 := fun h0 ↦ by simp [h0] at hD_pos
  have hlt := hnorm_lt r hz
  change ‖δ⁻¹ * (((r : ℂ) * deriv f r + (η : ℂ) * (r : ℂ) ^ 2 * deriv (deriv f) r) /
    classSDen η f r - 1)‖ < τ at hlt
  have hND : ((r : ℂ) * deriv f r + (η : ℂ) * (r : ℂ) ^ 2 * deriv (deriv f) r) /
      classSDen η f r - 1 = classSNum η f r / classSDen η f r := by
    dsimp only [classSNum]; field_simp [hD_ne]
  rw [hND, norm_mul, norm_inv, norm_div] at hlt
  have hN_norm : ‖classSNum η f r‖ = ∑' n : ℕ, coeffSD j η a n * r ^ (n + j + 1) := by
    have hN_real : classSNum η f r = (((classSNum η f r).re : ℝ) : ℂ) :=
      Complex.ext rfl (classSNum_im_eq_zero_of_real hf hr)
    rw [hN_real, Complex.norm_real, Real.norm_of_nonpos]
    · linarith [hs2_r.tsum_eq]
    · have : 0 ≤ ∑' n : ℕ, coeffSD j η a n * r ^ (n + j + 1) :=
        tsum_nonneg fun n ↦ mul_nonneg (hd0 n) (pow_nonneg hr.1.le _)
      linarith [hs2_r.tsum_eq]
  have hD_norm : ‖classSDen η f r‖ = (classSDen η f r).re := by
    have hD_real : classSDen η f r = (((classSDen η f r).re : ℝ) : ℂ) :=
      Complex.ext rfl (classSDen_im_eq_zero_of_real hf hr)
    calc ‖classSDen η f r‖ = ‖(((classSDen η f r).re : ℝ) : ℂ)‖ := congrArg norm hD_real
      _ = (classSDen η f r).re := by rw [Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  rw [← div_eq_inv_mul, div_div, mul_comm ‖classSDen η f r‖, hN_norm, hD_norm,
    div_lt_iff₀ (mul_pos (norm_pos_iff.mpr hδ) hD_pos)] at hlt
  have hsum_c : Summable fun n : ℕ ↦ coeffSC j η a n * r ^ (n + j) := by
    refine (hs1_r.summable.mul_left r⁻¹).congr fun n ↦ ?_
    rw [pow_succ]; field_simp [hr.1.ne']
  have hsum_d : Summable fun n : ℕ ↦ coeffSD j η a n * r ^ (n + j) := by
    refine (hs2_r.summable.mul_left r⁻¹).congr fun n ↦ ?_
    rw [pow_succ]; field_simp [hr.1.ne']
  have hsum_w : Summable fun n : ℕ ↦ coeffSW j η τ δ a n * r ^ (n + j) := by
    refine (hsum_d.add (hsum_c.mul_left (τ * ‖δ‖))).congr fun n ↦ ?_
    rw [coeffSW_eq]; ring
  refine ⟨hsum_w, ?_⟩
  have htsum_eq : r * (∑' n : ℕ, coeffSW j η τ δ a n * r ^ (n + j)) =
      (∑' n : ℕ, coeffSD j η a n * r ^ (n + j + 1)) +
        (τ * ‖δ‖) * (∑' n : ℕ, coeffSC j η a n * r ^ (n + j + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← hs2_r.summable.tsum_add (hs1_r.summable.mul_left (τ * ‖δ‖))]
    congr 1; ext n; rw [coeffSW_eq, pow_succ]; ring
  have hD_re : (classSDen η f r).re = r - ∑' n : ℕ, coeffSC j η a n * r ^ (n + j + 1) := by
    linarith [hs1_r.tsum_eq]
  rw [hD_re] at hlt
  have hmul_le : r * (∑' n : ℕ, coeffSW j η τ δ a n * r ^ (n + j)) ≤ r * (τ * ‖δ‖) := by
    rw [htsum_eq]; nlinarith [norm_nonneg δ]
  exact le_of_mul_le_mul_left hmul_le hr.1

private lemma tsum_le_imp_isClassSj {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hf : IsInClassAj j f a)
    (hsum_w : Summable (coeffSW j η τ δ a)) (hle_w : (∑' n : ℕ, coeffSW j η τ δ a n) ≤ τ * ‖δ‖) :
    IsClassSj j δ η τ f := by
  have hj := hf.1
  have ha0 := hf.2.1
  have hc0 : ∀ n : ℕ, 0 ≤ coeffSC j η a n := fun n ↦
    mul_nonneg (by positivity) (ha0 _)
  have hd0 : ∀ n : ℕ, 0 ≤ coeffSD j η a n := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (hc0 n)
  have hw0 : ∀ n : ℕ, 0 ≤ coeffSW j η τ δ a n := fun n ↦ by
    rw [coeffSW_eq]
    exact add_nonneg (hd0 n) (mul_nonneg (mul_nonneg hτ0.le (norm_nonneg δ)) (hc0 n))
  have hτδ_pos : 0 < τ * ‖δ‖ := mul_pos hτ0 (norm_pos_iff.mpr hδ)
  have hsum_c : Summable (coeffSC j η a) := by
    refine Summable.of_nonneg_of_le hc0 (fun n ↦ ?_) (hsum_w.mul_left (τ * ‖δ‖)⁻¹)
    have hle1 : (τ * ‖δ‖) * coeffSC j η a n ≤ coeffSW j η τ δ a n := by
      rw [coeffSW_eq]; linarith [hd0 n]
    exact (le_inv_mul_iff₀ hτδ_pos).mpr (by linarith)
  have hsum_d : Summable (coeffSD j η a) := by
    refine Summable.of_nonneg_of_le hd0 (fun n ↦ ?_) hsum_w
    rw [coeffSW_eq]; linarith [mul_nonneg hτδ_pos.le (hc0 n)]
  have htsum_w : (∑' n : ℕ, coeffSW j η τ δ a n) =
      (∑' n : ℕ, coeffSD j η a n) + (τ * ‖δ‖) * (∑' n : ℕ, coeffSC j η a n) := by
    rw [← tsum_mul_left, ← hsum_d.tsum_add (hsum_c.mul_left (τ * ‖δ‖))]
    congr 1; ext n; exact coeffSW_eq j η τ δ a n
  have hle_c : (∑' n : ℕ, coeffSC j η a n) ≤ 1 := by
    have hdn : 0 ≤ ∑' n : ℕ, coeffSD j η a n := tsum_nonneg hd0
    have : (τ * ‖δ‖) * (∑' n : ℕ, coeffSC j η a n) ≤ (τ * ‖δ‖) * 1 := by linarith
    exact le_of_mul_le_mul_left this hτδ_pos
  have hden_ne : ∀ z ∈ puncturedUnitDisc, classSDen η f z ≠ 0 := by
    intro z hz hzero
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
    obtain ⟨hs1, -⟩ := hasSum_classS_den_num (η := η) hf z hzb
    rw [hzero, sub_zero] at hs1
    have hsum_cz : Summable fun n : ℕ ↦ ‖(coeffSC j η a n : ℂ) * z ^ (n + j + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_c
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 n), norm_pow]
      exact mul_le_of_le_one_right (hc0 n)
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hle_sum : ‖z‖ ≤ ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j + 1) := by
      have h1 : ‖∑' n : ℕ, (coeffSC j η a n : ℂ) * z ^ (n + j + 1)‖ ≤
          ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j + 1) := by
        refine (norm_tsum_le_tsum_norm hsum_cz).trans_eq ?_
        congr 1; ext n; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 n), norm_pow]
      rwa [hs1.tsum_eq] at h1
    have hstrict := strict_tsum_pow_lt_of_le hj hc0 hsum_c hle_c zero_lt_one hz
    have hmul_lt : ‖z‖ * (∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) < ‖z‖ * 1 :=
      mul_lt_mul_of_pos_left hstrict (norm_pos_iff.mpr hz0)
    have hfac : ‖z‖ * (∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) =
        ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j + 1) := by
      rw [← tsum_mul_left]; congr 1; ext n; rw [pow_succ']; ring
    linarith
  refine isClassSj_def.mpr ⟨hδ, hτ0, hτ1, hη0, hη1, ⟨a, hf⟩, hden_ne, fun z hz ↦ ?_⟩
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
  have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
  obtain ⟨hs1, hs2⟩ := hasSum_classS_den_num (η := η) hf z hzb
  have hD_ne : classSDen η f z ≠ 0 := hden_ne z hz
  have hND : (z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
      classSDen η f z - 1 = classSNum η f z / classSDen η f z := by
    dsimp only [classSNum]; field_simp [hD_ne]
  change ‖δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
    classSDen η f z - 1)‖ < τ
  rw [hND, norm_mul, norm_inv, norm_div, ← div_eq_inv_mul, div_div, mul_comm ‖classSDen η f z‖,
    div_lt_iff₀ (mul_pos (norm_pos_iff.mpr hδ) (norm_pos_iff.mpr hD_ne))]
  have hN_le : ‖classSNum η f z‖ ≤ ‖z‖ * (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j)) := by
    have hN_eq : classSNum η f z = -(∑' n : ℕ, (coeffSD j η a n : ℂ) * z ^ (n + j + 1)) := by
      rw [hs2.tsum_eq]; ring
    rw [hN_eq, norm_neg]
    have hsum_dz : Summable fun n : ℕ ↦ ‖(coeffSD j η a n : ℂ) * z ^ (n + j + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_d
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 n), norm_pow]
      exact mul_le_of_le_one_right (hd0 n)
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    refine (norm_tsum_le_tsum_norm hsum_dz).trans_eq ?_
    rw [← tsum_mul_left]; congr 1; ext n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 n), norm_pow, pow_succ']; ring
  have hD_ge : ‖z‖ * (1 - ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) ≤ ‖classSDen η f z‖ := by
    have hD_eq : classSDen η f z = z - ∑' n : ℕ, (coeffSC j η a n : ℂ) * z ^ (n + j + 1) := by
      rw [hs1.tsum_eq]; ring
    have hsum_cz : Summable fun n : ℕ ↦ ‖(coeffSC j η a n : ℂ) * z ^ (n + j + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_c
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 n), norm_pow]
      exact mul_le_of_le_one_right (hc0 n)
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hle_c_sum : ‖∑' n : ℕ, (coeffSC j η a n : ℂ) * z ^ (n + j + 1)‖ ≤
        ‖z‖ * (∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) := by
      refine (norm_tsum_le_tsum_norm hsum_cz).trans_eq ?_
      rw [← tsum_mul_left]; congr 1; ext n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 n), norm_pow, pow_succ']; ring
    have hrev := norm_sub_norm_le z (∑' n : ℕ, (coeffSC j η a n : ℂ) * z ^ (n + j + 1))
    rw [← hD_eq] at hrev
    linarith
  have hw_strict : (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j)) +
      (τ * ‖δ‖) * (∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) < τ * ‖δ‖ := by
    have hsum_wz : Summable fun n : ℕ ↦ coeffSW j η τ δ a n * ‖z‖ ^ (n + j) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hw0 n)
          (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)) hsum_w
    have hsum_dz : Summable fun n : ℕ ↦ coeffSD j η a n * ‖z‖ ^ (n + j) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hd0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hd0 n)
          (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)) hsum_d
    have hsum_cz : Summable fun n : ℕ ↦ coeffSC j η a n * ‖z‖ ^ (n + j) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hc0 n)
          (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)) hsum_c
    have htsum_wz : (∑' n : ℕ, coeffSW j η τ δ a n * ‖z‖ ^ (n + j)) =
        (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j)) +
          (τ * ‖δ‖) * (∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) := by
      rw [← tsum_mul_left, ← hsum_dz.tsum_add (hsum_cz.mul_left (τ * ‖δ‖))]
      congr 1; ext n; rw [coeffSW_eq]; ring
    rw [← htsum_wz]
    exact strict_tsum_pow_lt_of_le hj hw0 hsum_w hle_w hτδ_pos hz
  have hstep1 : ‖z‖ * (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j)) <
      τ * (‖δ‖ * (‖z‖ * (1 - ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)))) := by
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hlin : (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j)) <
        (τ * ‖δ‖) * (1 - ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)) := by linarith
    calc ‖z‖ * (∑' n : ℕ, coeffSD j η a n * ‖z‖ ^ (n + j))
        < ‖z‖ * ((τ * ‖δ‖) * (1 - ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j))) :=
          mul_lt_mul_of_pos_left hlin hz_pos
      _ = τ * (‖δ‖ * (‖z‖ * (1 - ∑' n : ℕ, coeffSC j η a n * ‖z‖ ^ (n + j)))) := by ring
  exact hN_le.trans_lt (hstep1.trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_ge (norm_nonneg δ)) hτ0.le))

/-- **Lemma 1.2** (general index $j \ge 1$): For $f(z) = z - \sum_{s=j+1}^\infty a_s z^s \in
\mathcal{A}(j)$, $f \in \mathcal{S}_j(\delta, \eta, \tau)$ if and only if
$\sum_{s=j+1}^\infty [\eta(s-1)+1][s + \tau|\delta| - 1] a_s \le \tau|\delta|$. -/
theorem isClassSj_iff_tsum_le {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hf : IsInClassAj j f a) :
    IsClassSj j δ η τ f ↔
      Summable (fun n : ℕ ↦
        (η * ((n + j : ℕ) : ℝ) + 1) *
          (((n + j + 1 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * a (n + j + 1)) ∧
      (∑' n : ℕ,
        (η * ((n + j : ℕ) : ℝ) + 1) *
          (((n + j + 1 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * a (n + j + 1)) ≤ τ * ‖δ‖ :=
  ⟨isClassSj_imp_tsum_le hδ hτ0 hη0 hf,
    fun ⟨hs, hl⟩ ↦ tsum_le_imp_isClassSj hδ hτ0 hτ1 hη0 hη1 hf hs hl⟩

/-- **Lemma 1.2** ($j = 1$): For $f(z) = z - \sum_{s=2}^\infty a_s z^s \in \mathcal{H}$,
$f \in \mathcal{S}(\delta, \eta, \tau)$ if and only if
$\sum_{s=2}^\infty [\eta(s-1)+1][s + \tau|\delta| - 1] a_s \le \tau|\delta|$. -/
theorem isClassS_iff_tsum_le {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hf : IsInClassH f a) :
    IsClassS δ η τ f ↔
      Summable (fun n : ℕ ↦
        (η * ((n + 1 : ℕ) : ℝ) + 1) *
          (((n + 2 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * a (n + 2)) ∧
      (∑' n : ℕ,
        (η * ((n + 1 : ℕ) : ℝ) + 1) *
          (((n + 2 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * a (n + 2)) ≤ τ * ‖δ‖ := by
  rw [← isClassSj_one_iff]
  exact isClassSj_iff_tsum_le hδ hτ0 hτ1 hη0 hη1 (isInClassAj_one_iff.mpr hf)

/-! ### Lemma 1.3: Characterization of $\mathcal{R}_j(\delta, \eta, \tau)$ -/

private def coeffR (j : ℕ) (η : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + j + 1 : ℕ) : ℝ) * (η * ((n + j : ℕ) : ℝ) + 1) * a (n + j + 1)

private lemma hasSum_classR_term {j : ℕ} {η : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hf : IsInClassAj j f a) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (coeffR j η a n : ℂ) * z ^ (n + j))
        (1 - (deriv f z + (η : ℂ) * z * deriv (deriv f) z)) := by
  obtain ⟨hj, ha0, hsum_f⟩ := hf
  have hpad := hasSum_of_isInClassAj ⟨hj, ha0, hsum_f⟩
  obtain ⟨-, hsum_df, hsum_ddf⟩ :=
    hasSum_sub_one_mul_of_hasSum_sub (c := fun m : ℕ ↦ (shiftedCoeffAj j a m : ℂ)) hpad
  intro z hz
  have hcomb := (hsum_df z hz).add ((hsum_ddf z hz).mul_left ((η : ℂ) * z))
  have hcomb' : HasSum (fun n : ℕ ↦
      (((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) *
        shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 1))
      (1 - (deriv f z + (η : ℂ) * z * deriv (deriv f) z)) :=
    hasSum_eq_of_sum_eq (hcomb.congr_fun fun n ↦ by push_cast; ring) (by ring)
  have hzero : ∑ n ∈ Finset.range (j - 1),
      (((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) *
        shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 1) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hn' : n < j - 1 := Finset.mem_range.mp hn
      rw [shiftedCoeffAj_def, ite_eq_left (by omega)]; simp
  have htail : HasSum (fun m : ℕ ↦
      (((m + (j - 1) + 2 : ℕ) : ℝ) *
        (η * ((m + (j - 1) + 1 : ℕ) : ℝ) + 1) *
        shiftedCoeffAj j a (m + (j - 1) + 2) : ℂ) * z ^ (m + (j - 1) + 1))
      (1 - (deriv f z + (η : ℂ) * z * deriv (deriv f) z)) := by
    have hshift := (hasSum_nat_add_iff' (j - 1) (f := fun n : ℕ ↦
      (((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) *
        shiftedCoeffAj j a (n + 2) : ℂ) * z ^ (n + 1))).mpr hcomb'
    rwa [hzero, sub_zero] at hshift
  refine htail.congr_fun fun m ↦ ?_
  dsimp only [coeffR]
  rw [shiftedCoeffAj_def, ite_eq_right (by omega), show m + (j - 1) + 2 = m + j + 1 by omega,
    show m + (j - 1) + 1 = m + j by omega]
  push_cast; rfl

/-- **Lemma 1.3** (general index $j \ge 1$): For $f(z) = z - \sum_{s=j+1}^\infty a_s z^s \in
\mathcal{A}(j)$, $f \in \mathcal{R}_j(\delta, \eta, \tau)$ if and only if
$\sum_{s=j+1}^\infty s[\eta(s-1)+1] a_s \le \tau|\delta|$. -/
theorem isClassRj_iff_tsum_le {j : ℕ} {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hf : IsInClassAj j f a) :
    IsClassRj j δ η τ f ↔
      Summable (fun n : ℕ ↦
        ((n + j + 1 : ℕ) : ℝ) * (η * ((n + j : ℕ) : ℝ) + 1) * a (n + j + 1)) ∧
      (∑' n : ℕ,
        ((n + j + 1 : ℕ) : ℝ) * (η * ((n + j : ℕ) : ℝ) + 1) * a (n + j + 1)) ≤ τ * ‖δ‖ := by
  have hj := hf.1
  have ha0 := hf.2.1
  have hw0 : ∀ n : ℕ, 0 ≤ coeffR j η a n := fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (ha0 _)
  have hτδ_pos : 0 < τ * ‖δ‖ := mul_pos hτ0 (norm_pos_iff.mpr hδ)
  change IsClassRj j δ η τ f ↔ Summable (coeffR j η a) ∧ (∑' n : ℕ, coeffR j η a n) ≤ τ * ‖δ‖
  constructor
  · intro hR
    obtain ⟨-, -, -, -, -, -, hnorm_lt⟩ := isClassRj_def.mp hR
    refine summable_and_tsum_le_of_Ioo (j := j) hw0 fun r hr ↦ ?_
    have hz : (r : ℂ) ∈ puncturedUnitDisc := by
      rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr
    have hzb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hs := hasSum_classR_term (η := η) hf r hzb
    have hsum_r : Summable fun n : ℕ ↦ coeffR j η a n * r ^ (n + j) := by
      refine Complex.summable_ofReal.mp ?_
      refine hs.summable.congr fun n ↦ ?_
      push_cast; rfl
    refine ⟨hsum_r, ?_⟩
    have hval : deriv f r + (η : ℂ) * r * deriv (deriv f) r - 1 =
        -((∑' n : ℕ, coeffR j η a n * r ^ (n + j) : ℝ) : ℂ) := by
      have hts := hs.tsum_eq
      have hcast : (∑' n : ℕ, (coeffR j η a n : ℂ) * (r : ℂ) ^ (n + j)) =
          ((∑' n : ℕ, coeffR j η a n * r ^ (n + j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; congr 1; ext n; push_cast; rfl
      rw [hcast] at hts
      rw [hts]; ring
    have hlt := hnorm_lt r hz
    rw [hval, norm_mul, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hw0 n) (pow_nonneg hr.1.le _)),
      ← div_eq_inv_mul, div_lt_iff₀ (norm_pos_iff.mpr hδ)] at hlt
    exact hlt.le
  · rintro ⟨hsum_w, hle_w⟩
    refine isClassRj_def.mpr ⟨hδ, hτ0, hτ1, hη0, hη1, ⟨a, hf⟩, fun z hz ↦ ?_⟩
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hs := hasSum_classR_term (η := η) hf z hzb
    have hval : deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1 =
        -(∑' n : ℕ, (coeffR j η a n : ℂ) * z ^ (n + j)) := by
      rw [hs.tsum_eq]; ring
    rw [hval, norm_mul, norm_inv, norm_neg, ← div_eq_inv_mul,
      div_lt_iff₀ (norm_pos_iff.mpr hδ)]
    have hsum_wz : Summable fun n : ℕ ↦ ‖(coeffR j η a n : ℂ) * z ^ (n + j)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n), norm_pow]
      exact mul_le_of_le_one_right (hw0 n)
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hle_norm : ‖∑' n : ℕ, (coeffR j η a n : ℂ) * z ^ (n + j)‖ ≤
        ∑' n : ℕ, coeffR j η a n * ‖z‖ ^ (n + j) := by
      refine (norm_tsum_le_tsum_norm hsum_wz).trans_eq ?_
      congr 1; ext n; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 n), norm_pow]
    exact hle_norm.trans_lt (strict_tsum_pow_lt_of_le hj hw0 hsum_w hle_w hτδ_pos hz)

/-- **Lemma 1.3** ($j = 1$): For $f(z) = z - \sum_{s=2}^\infty a_s z^s \in \mathcal{H}$,
$f \in \mathcal{R}(\delta, \eta, \tau)$ if and only if
$\sum_{s=2}^\infty s[\eta(s-1)+1] a_s \le \tau|\delta|$. -/
theorem isClassR_iff_tsum_le {δ : ℂ} {η τ : ℝ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hf : IsInClassH f a) :
    IsClassR δ η τ f ↔
      Summable (fun n : ℕ ↦
        ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) ∧
      (∑' n : ℕ,
        ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) ≤ τ * ‖δ‖ := by
  rw [← isClassRj_one_iff]
  exact isClassRj_iff_tsum_le hδ hτ0 hτ1 hη0 hη1 (isInClassAj_one_iff.mpr hf)

/-! ### Lemmas 1.5 and 1.6: Sufficient Criteria for $\mathcal{K}(\eta, \delta)$ and
$\mathcal{R}(\eta, \delta)$ -/

private lemma re_one_add_inv_mul_pos_of_norm_lt {δ w : ℂ} (hδ : δ ≠ 0)
    (hlt : ‖w‖ < ‖2 * δ + w‖) :
    0 < (1 + δ⁻¹ * w).re := by
  have hsq : ‖w‖ ^ 2 < ‖2 * δ + w‖ ^ 2 := by gcongr
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
  have hexp : Complex.normSq (2 * δ + w) =
      4 * Complex.normSq δ + 4 * (star δ * w).re + Complex.normSq w := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hexp] at hsq
  have hpos : 0 < Complex.normSq δ + (star δ * w).re := by linarith
  have hdiv : (1 + δ⁻¹ * w).re = (Complex.normSq δ + (star δ * w).re) / Complex.normSq δ := by
    have h1 : δ⁻¹ * w = ((Complex.normSq δ)⁻¹ : ℝ) * (star δ * w) := by
      rw [Complex.inv_def]
      change ((starRingEnd ℂ) δ * ↑(Complex.normSq δ)⁻¹) * w =
        ↑(Complex.normSq δ)⁻¹ * ((starRingEnd ℂ) δ * w)
      rw [mul_assoc, mul_left_comm]
    rw [Complex.add_re, Complex.one_re, h1, Complex.re_ofReal_mul]
    field_simp [(Complex.normSq_pos.mpr hδ).ne']
  rw [hdiv]
  exact div_pos hpos (Complex.normSq_pos.mpr hδ)

private lemma hasSum_taylorCoeffZero_tail_of_isInClassA {f : ℂ → ℂ} (hf : IsInClassA f) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)) (f z - z) := by
  obtain ⟨hf_diff, hf0, hdf0⟩ := isInClassA_iff.mp hf
  intro z hz
  have h : HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2))
      (f z - ∑ i ∈ Finset.range 2, Complex.taylorCoeffZero f i * z ^ i) :=
    (hasSum_nat_add_iff' 2).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hf_diff hz)
  have hfin : ∑ i ∈ Finset.range 2, Complex.taylorCoeffZero f i * z ^ i = z := by
    simp [Finset.sum_range_succ, hf0, hdf0]
  exact hasSum_eq_of_sum_eq h (by rw [hfin])

private lemma taylorCoeffZero_norm_eq_of_hasSum_add {f : ℂ → ℂ} {a : ℕ → ℝ}
    (ha0 : ∀ s : ℕ, 0 ≤ a s)
    (hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (f z - z)) (n : ℕ) :
    ‖Complex.taylorCoeffZero f (n + 2)‖ = a (n + 2) := by
  let b : ℕ → ℂ := fun m ↦ if m = 0 then 0 else if m = 1 then 1 else (a m : ℂ)
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ b m * z ^ m) (f z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 2]
    have hfin : ∑ i ∈ Finset.range 2, b i * z ^ i = z := by
      simp [Finset.sum_range_succ, b]
    refine hasSum_eq_of_sum_eq ((hsum_f z hz).congr_fun fun m ↦ ?_) (by rw [hfin])
    dsimp only [b]
    simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte]
  have heq := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hb (n + 2)
  dsimp only [b] at heq
  simp only [show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte] at heq
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (ha0 (n + 2))]

/-- **Lemma 1.5**: If $f \in \mathcal{A}$ satisfies
$\sum_{s=2}^\infty [\eta(s-1)+1][(s-1) + |2\delta + s - 1|]|a_s| \le 2|\delta|$, then
$f \in \mathcal{K}(\eta, \delta)$. -/
theorem isClassK_of_summable_tsum_le {η : ℝ} {δ : ℂ} {f : ℂ → ℂ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hf : IsInClassA f)
    (hsum : Summable fun n : ℕ ↦
      (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) *
        ‖Complex.taylorCoeffZero f (n + 2)‖)
    (hle : (∑' n : ℕ,
      (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) *
        ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 2 * ‖δ‖) :
    IsClassK η δ f := by
  let a : ℕ → ℂ := fun m ↦ -Complex.taylorCoeffZero f m
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a (n + 2) * z ^ (n + 2)) (z - f z) := fun z hz ↦
    hasSum_eq_of_sum_eq
      ((hasSum_taylorCoeffZero_tail_of_isInClassA hf z hz).neg.congr_fun fun n ↦ by
        dsimp only [a]; ring) (by ring)
  obtain ⟨-, hsum_df, hsum_ddf⟩ := hasSum_sub_one_mul_of_hasSum_sub hsub
  let c : ℕ → ℝ := fun n ↦
    (η * ((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖
  let u : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖
  let v : ℕ → ℝ := fun n ↦
    ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖ * (η * ((n + 1 : ℕ) : ℝ) + 1) *
      ‖Complex.taylorCoeffZero f (n + 2)‖
  let w : ℕ → ℝ := fun n ↦
    (η * ((n + 1 : ℕ) : ℝ) + 1) *
      (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) *
      ‖Complex.taylorCoeffZero f (n + 2)‖
  have hc0 : ∀ n : ℕ, 0 ≤ c n := fun n ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hu0 : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (norm_nonneg _)
  have hv0 : ∀ n : ℕ, 0 ≤ v n := fun n ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n ↦
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (norm_nonneg _)
  have hw_eq : ∀ n : ℕ, w n = u n + v n := fun n ↦ by dsimp only [w, u, v]; ring
  have h2δ_le : ∀ n : ℕ, (2 * ‖δ‖) * c n ≤ w n := fun n ↦ by
    have htri : 2 * ‖δ‖ ≤ ((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖ := by
      have h1 : ‖2 * δ‖ ≤ ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖ + ‖((n + 1 : ℕ) : ℂ)‖ := by
        simpa using norm_sub_le (2 * δ + ((n + 1 : ℕ) : ℂ)) ((n + 1 : ℕ) : ℂ)
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at h1
      linarith
    dsimp only [c, w]
    calc (2 * ‖δ‖) * ((η * ((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖)
        = (η * ((n + 1 : ℕ) : ℝ) + 1) * (2 * ‖δ‖) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
          ring
      _ ≤ (η * ((n + 1 : ℕ) : ℝ) + 1) *
            (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) *
            ‖Complex.taylorCoeffZero f (n + 2)‖ := by gcongr
  have h2δ_pos : 0 < 2 * ‖δ‖ := mul_pos two_pos (norm_pos_iff.mpr hδ)
  have hsum_c : Summable c := Summable.of_nonneg_of_le hc0
    (fun n ↦ (le_inv_mul_iff₀ h2δ_pos).mpr (by linarith [h2δ_le n])) (hsum.mul_left (2 * ‖δ‖)⁻¹)
  have hsum_u : Summable u := Summable.of_nonneg_of_le hu0
    (fun n ↦ by change u n ≤ w n; rw [hw_eq n]; linarith [hv0 n]) hsum
  have hsum_v : Summable v := Summable.of_nonneg_of_le hv0
    (fun n ↦ by change v n ≤ w n; rw [hw_eq n]; linarith [hu0 n]) hsum
  have hle_c : (∑' n : ℕ, c n) ≤ 1 := by
    have h1 : (2 * ‖δ‖) * (∑' n : ℕ, c n) ≤ (2 * ‖δ‖) * 1 := by
      rw [← tsum_mul_left, mul_one]
      exact (Summable.tsum_le_tsum h2δ_le (hsum_c.mul_left (2 * ‖δ‖)) hsum).trans hle
    exact le_of_mul_le_mul_left h1 h2δ_pos
  have hseries : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 2))
        (classSDen η f z - z) ∧
      HasSum (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
          Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 2))
        (classSNum η f z) := by
    intro z hz
    have h1 := hasSum_taylorCoeffZero_tail_of_isInClassA hf z hz
    have h2 : HasSum (fun n : ℕ ↦
        ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) (deriv f z - 1) :=
      hasSum_eq_of_sum_eq ((hsum_df z hz).neg.congr_fun fun n ↦ by dsimp only [a]; ring) (by ring)
    have h3 : HasSum (fun n : ℕ ↦
        ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ n)
        (deriv (deriv f) z) :=
      hasSum_eq_of_sum_eq ((hsum_ddf z hz).neg.congr_fun fun n ↦ by dsimp only [a]; ring) (by ring)
    refine ⟨?_, ?_⟩
    · refine hasSum_eq_of_sum_eq
        (((h2.mul_left ((η : ℂ) * z)).add (h1.mul_left ((1 - η : ℝ) : ℂ))).congr_fun fun n ↦ ?_)
        (by dsimp only [classSDen]; push_cast; ring)
      push_cast; ring
    · refine hasSum_eq_of_sum_eq
        ((((h2.mul_left z).add (h3.mul_left ((η : ℂ) * z ^ 2))).sub
          ((h2.mul_left ((η : ℂ) * z)).add (h1.mul_left ((1 - η : ℝ) : ℂ)))).congr_fun fun n ↦ ?_)
        (by dsimp only [classSNum, classSDen]; push_cast; ring)
      push_cast; ring
  have hc_norm : ∀ n : ℕ,
      ‖(η : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) + 1‖ = η * ((n + 1 : ℕ) : ℝ) + 1 := fun n ↦ by
    have hcast : (η : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) + 1 =
        ((η * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden_ne : ∀ z ∈ puncturedUnitDisc, classSDen η f z ≠ 0 := by
    intro z hz hzero
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
    obtain ⟨hs1, -⟩ := hseries z hzb
    rw [hzero, zero_sub] at hs1
    have hznorm : ‖z‖ = ‖∑' n : ℕ,
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 2)‖ := by
      rw [hs1.tsum_eq, norm_neg]
    have hsum_cz : Summable fun n : ℕ ↦
        ‖(((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) *
          z ^ (n + 2)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_c
      rw [norm_mul, norm_mul, hc_norm n, norm_pow]
      dsimp only [c]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hle_sum : ‖∑' n : ℕ,
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 2)‖ ≤
        ‖z‖ * (∑' n : ℕ, c n * ‖z‖ ^ (n + 1)) := by
      refine (norm_tsum_le_tsum_norm hsum_cz).trans_eq ?_
      rw [← tsum_mul_left]
      congr 1; ext n
      rw [norm_mul, norm_mul, hc_norm n, norm_pow, pow_succ']
      dsimp only [c]; ring
    have hstrict := strict_tsum_pow_lt_of_le (j := 1) le_rfl hc0 hsum_c hle_c zero_lt_one hz
    have hmul_lt : ‖z‖ * (∑' n : ℕ, c n * ‖z‖ ^ (n + 1)) < ‖z‖ * 1 :=
      mul_lt_mul_of_pos_left hstrict (norm_pos_iff.mpr hz0)
    linarith
  refine isClassK_def.mpr ⟨hδ, hη0, hη1, hf, hden_ne, fun z hz ↦ ?_⟩
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
  have hz0 : z ≠ 0 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).2
  obtain ⟨hs1, hs2⟩ := hseries z hzb
  have hD_ne : classSDen η f z ≠ 0 := hden_ne z hz
  change 0 < (1 + δ⁻¹ * ((z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
    classSDen η f z - 1)).re
  have hND : (z * deriv f z + (η : ℂ) * z ^ 2 * deriv (deriv f) z) /
      classSDen η f z - 1 = classSNum η f z / classSDen η f z := by
    dsimp only [classSNum]; field_simp [hD_ne]
  rw [hND]
  refine re_one_add_inv_mul_pos_of_norm_lt hδ ?_
  let A : ℂ := ∑' n : ℕ,
    (((n + 1 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
      Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)
  let B : ℂ := ∑' n : ℕ,
    ((2 * δ + ((n + 1 : ℕ) : ℂ)) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
      Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)
  have hts2 : z * A = classSNum η f z := by
    dsimp only [A]; rw [← tsum_mul_left, ← hs2.tsum_eq]
    congr 1; ext n; rw [pow_succ']; ring
  have hW_eq : classSNum η f z / classSDen η f z = (z * A) / classSDen η f z := by
    rw [hts2]
  have h2δW_eq : 2 * δ + classSNum η f z / classSDen η f z =
      (z * (2 * δ + B)) / classSDen η f z := by
    have hts1 : z * (∑' n : ℕ,
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)) =
        classSDen η f z - z := by
      rw [← tsum_mul_left, ← hs1.tsum_eq]
      congr 1; ext n; rw [pow_succ']; ring
    have hsum_A : Summable fun n : ℕ ↦
        (((n + 1 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
          Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1) := by
      refine Summable.of_norm_bounded hsum_u fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc_norm n, norm_pow]
      dsimp only [u]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (norm_nonneg _)) (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hsum_C : Summable fun n : ℕ ↦
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1) := by
      refine Summable.of_norm_bounded hsum_c fun n ↦ ?_
      rw [norm_mul, norm_mul, hc_norm n, norm_pow]
      dsimp only [c]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    have hB_eq : B = (2 * δ) * (∑' n : ℕ,
        (((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) * Complex.taylorCoeffZero f (n + 2)) *
          z ^ (n + 1)) + A := by
      dsimp only [B, A]
      rw [← tsum_mul_left, ← (hsum_C.mul_left (2 * δ)).tsum_add hsum_A]
      congr 1; ext n; ring
    have hD_rel : z * (2 * δ + B) = 2 * δ * classSDen η f z + z * A := by
      rw [hB_eq]; linear_combination (2 * δ) * hts1
    rw [hD_rel, hts2]; field_simp [hD_ne]
  rw [h2δW_eq, hW_eq, norm_div, norm_div, norm_mul, norm_mul]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr hz0))
    (norm_pos_iff.mpr hD_ne)
  have hA_le : ‖A‖ ≤ ∑' n : ℕ, u n * ‖z‖ ^ (n + 1) := by
    have hsum_Az : Summable fun n : ℕ ↦
        ‖(((n + 1 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
          Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_u
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc_norm n, norm_pow]
      dsimp only [u]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (norm_nonneg _)) (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    refine (norm_tsum_le_tsum_norm hsum_Az).trans_eq ?_
    congr 1; ext n
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc_norm n, norm_pow]
  have hB_le : ‖B‖ ≤ ∑' n : ℕ, v n * ‖z‖ ^ (n + 1) := by
    have hsum_Bz : Summable fun n : ℕ ↦
        ‖((2 * δ + ((n + 1 : ℕ) : ℂ)) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
          Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_v
      rw [norm_mul, norm_mul, norm_mul, hc_norm n, norm_pow]
      dsimp only [v]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (norm_nonneg _)) (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
    refine (norm_tsum_le_tsum_norm hsum_Bz).trans_eq ?_
    congr 1; ext n
    rw [norm_mul, norm_mul, norm_mul, hc_norm n, norm_pow]
  have hw_strict : (∑' n : ℕ, u n * ‖z‖ ^ (n + 1)) + (∑' n : ℕ, v n * ‖z‖ ^ (n + 1)) < 2 * ‖δ‖ := by
    have hsum_uz : Summable fun n : ℕ ↦ u n * ‖z‖ ^ (n + 1) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hu0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hu0 n)
          (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)) hsum_u
    have hsum_vz : Summable fun n : ℕ ↦ v n * ‖z‖ ^ (n + 1) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hv0 n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hv0 n)
          (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)) hsum_v
    rw [← hsum_uz.tsum_add hsum_vz]
    have hcongr : (fun n : ℕ ↦ u n * ‖z‖ ^ (n + 1) + v n * ‖z‖ ^ (n + 1)) =
        fun n : ℕ ↦ w n * ‖z‖ ^ (n + 1) := funext fun n ↦ by
      rw [hw_eq n]; ring
    rw [hcongr]
    exact strict_tsum_pow_lt_of_le (j := 1) le_rfl hw0 hsum hle h2δ_pos hz
  have hB_rev : ‖2 * δ‖ - ‖B‖ ≤ ‖2 * δ + B‖ := by
    simpa using norm_sub_norm_le (2 * δ) (-B)
  rw [norm_mul, Complex.norm_ofNat] at hB_rev
  linarith

/-- **Lemma 1.5** (explicit non-negative series form): For
$f(z) = z + \sum_{s=2}^\infty a_s z^s \in \mathcal{A}$ with $a_s \ge 0$, if
$\sum_{s=2}^\infty [\eta(s-1)+1][(s-1) + |2\delta + s - 1|] a_s \le 2|\delta|$, then
$f \in \mathcal{K}(\eta, \delta)$. -/
theorem isClassK_of_hasSum_tsum_le {η : ℝ} {δ : ℂ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : ∀ s : ℕ, 0 ≤ a s)
    (hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (f z - z))
    (hsum : Summable fun n : ℕ ↦
      (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) * a (n + 2))
    (hle : (∑' n : ℕ,
      (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) * a (n + 2)) ≤ 2 * ‖δ‖) :
    IsClassK η δ f := by
  have hf : IsInClassA f := by
    have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((-a (n + 2) : ℝ) : ℂ) * z ^ (n + 2)) (z - f z) := fun z hz ↦
      hasSum_eq_of_sum_eq ((hsum_f z hz).neg.congr_fun fun n ↦ by push_cast; ring) (by ring)
    exact (hasSum_sub_one_mul_of_hasSum_sub (c := fun m : ℕ ↦ ((-a m : ℝ) : ℂ)) hsub).1
  have hcoeff := taylorCoeffZero_norm_eq_of_hasSum_add ha0 hsum_f
  refine isClassK_of_summable_tsum_le hδ hη0 hη1 hf ?_ ?_
  · refine hsum.congr fun n ↦ ?_; rw [hcoeff n]
  · simpa only [hcoeff] using hle

/-- **Lemma 1.6** (repaired sharp bound): If $f \in \mathcal{A}$ satisfies
$\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| \le |\delta|$, then $f \in \mathcal{R}(\eta, \delta)$. -/
theorem isClassREta_of_summable_tsum_le {η : ℝ} {δ : ℂ} {f : ℂ → ℂ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hf : IsInClassA f)
    (hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) *
        ‖Complex.taylorCoeffZero f (n + 2)‖)
    (hle : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) *
        ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ ‖δ‖) :
    IsClassREta η δ f := by
  let a : ℕ → ℂ := fun m ↦ -Complex.taylorCoeffZero f m
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a (n + 2) * z ^ (n + 2)) (z - f z) := fun z hz ↦
    hasSum_eq_of_sum_eq
      ((hasSum_taylorCoeffZero_tail_of_isInClassA hf z hz).neg.congr_fun fun n ↦ by
        dsimp only [a]; ring) (by ring)
  obtain ⟨-, hsum_df, hsum_ddf⟩ := hasSum_sub_one_mul_of_hasSum_sub hsub
  let w : ℕ → ℝ := fun n ↦
    ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * ‖Complex.taylorCoeffZero f (n + 2)‖
  have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (norm_nonneg _)
  have hc_norm : ∀ n : ℕ,
      ‖(η : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) + 1‖ = η * ((n + 1 : ℕ) : ℝ) + 1 := fun n ↦ by
    have hcast : (η : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) + 1 =
        ((η * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine isClassREta_def.mpr ⟨hδ, hη0, hη1, hf, fun z hz ↦ ?_⟩
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
  have h2 : HasSum (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) (deriv f z - 1) :=
    hasSum_eq_of_sum_eq ((hsum_df z hzb).neg.congr_fun fun n ↦ by dsimp only [a]; ring) (by ring)
  have h3 : HasSum (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ n)
      (deriv (deriv f) z) :=
    hasSum_eq_of_sum_eq ((hsum_ddf z hzb).neg.congr_fun fun n ↦ by dsimp only [a]; ring) (by ring)
  have hs : HasSum (fun n : ℕ ↦
      (((n + 2 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
        Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1))
      (deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1) := by
    refine hasSum_eq_of_sum_eq ((h2.add (h3.mul_left ((η : ℂ) * z))).congr_fun fun n ↦ ?_)
      (by ring)
    push_cast; ring
  let W : ℂ := deriv f z + (η : ℂ) * z * deriv (deriv f) z - 1
  refine re_one_add_inv_mul_pos_of_norm_lt hδ ?_
  have hsum_Wz : Summable fun n : ℕ ↦
      ‖(((n + 2 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
        Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc_norm n, norm_pow]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (norm_nonneg _)) (pow_le_one₀ (norm_nonneg z) (mem_puncturedUnitDisc_iff.mp hz).2.le)
  have hW_lt : ‖W‖ < ‖δ‖ := by
    have hW_le : ‖W‖ ≤ ∑' n : ℕ, w n * ‖z‖ ^ (n + 1) := by
      have : ‖W‖ = ‖∑' n : ℕ, (((n + 2 : ℕ) : ℂ) * ((η * ((n + 1 : ℕ) : ℝ) + 1) : ℂ) *
          Complex.taylorCoeffZero f (n + 2)) * z ^ (n + 1)‖ := by rw [hs.tsum_eq]
      rw [this]
      refine (norm_tsum_le_tsum_norm hsum_Wz).trans_eq ?_
      congr 1; ext n
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc_norm n, norm_pow]
    exact hW_le.trans_lt (strict_tsum_pow_lt_of_le (j := 1) le_rfl hw0 hsum hle
      (norm_pos_iff.mpr hδ) hz)
  have hrev : ‖2 * δ‖ - ‖W‖ ≤ ‖2 * δ + W‖ := by
    simpa using norm_sub_norm_le (2 * δ) (-W)
  rw [norm_mul, Complex.norm_ofNat] at hrev
  linarith

/-- **Lemma 1.6** (explicit non-negative series form): For
$f(z) = z + \sum_{s=2}^\infty a_s z^s \in \mathcal{A}$ with $a_s \ge 0$, if
$\sum_{s=2}^\infty s[\eta(s-1)+1] a_s \le |\delta|$, then $f \in \mathcal{R}(\eta, \delta)$. -/
theorem isClassREta_of_hasSum_tsum_le {η : ℝ} {δ : ℂ} {f : ℂ → ℂ} {a : ℕ → ℝ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha0 : ∀ s : ℕ, 0 ≤ a s)
    (hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (f z - z))
    (hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) ≤ ‖δ‖) :
    IsClassREta η δ f := by
  have hf : IsInClassA f := by
    have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((-a (n + 2) : ℝ) : ℂ) * z ^ (n + 2)) (z - f z) := fun z hz ↦
      hasSum_eq_of_sum_eq ((hsum_f z hz).neg.congr_fun fun n ↦ by push_cast; ring) (by ring)
    exact (hasSum_sub_one_mul_of_hasSum_sub (c := fun m : ℕ ↦ ((-a m : ℝ) : ℂ)) hsub).1
  have hcoeff := taylorCoeffZero_norm_eq_of_hasSum_add ha0 hsum_f
  refine isClassREta_of_summable_tsum_le hδ hη0 hη1 hf ?_ ?_
  · refine hsum.congr fun n ↦ ?_; rw [hcoeff n]
  · simpa only [hcoeff] using hle

/-- **Counterexample to printed Lemma 1.6 (`main.tex:185-188`)**: For $\eta = 0$, $\delta = 1$,
and $f(z) = z + \frac{3}{4}z^2 \in \mathcal{A}$, the printed coefficient sum
$\sum_{s=2}^\infty s[\eta(s-1)+1]|a_s| = \frac{3}{2} \le 2|\delta|$ holds, yet
$f \notin \mathcal{R}(0, 1)$ since
$\mathrm{Re}(1 + \delta^{-1}(f'(-3/4) - 1)) = -\frac{1}{8} \le 0$. -/
theorem counterexample_lemma_1_6_printed :
    ∃ (f : ℂ → ℂ),
      IsInClassA f ∧
      (∑' n : ℕ,
        ((n + 2 : ℕ) : ℝ) * (0 * ((n + 1 : ℕ) : ℝ) + 1) *
          ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 2 * ‖(1 : ℂ)‖ ∧
      ¬ IsClassREta 0 1 f := by
  let f : ℂ → ℂ := fun z ↦ z + (3 / 4 : ℂ) * z ^ 2
  have hf_diff : Differentiable ℂ f :=
    differentiable_id.add ((differentiable_pow 2).const_mul (3 / 4 : ℂ))
  have hdf : ∀ z : ℂ, deriv f z = 1 + (3 / 2 : ℂ) * z := fun z ↦ by
    have h1 : HasDerivAt f (1 + (3 / 4 : ℂ) * (2 * z ^ 1)) z :=
      (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (3 / 4 : ℂ))
    rw [h1.deriv]; ring
  have hfA : IsInClassA f := by
    rw [isInClassA_iff]
    refine ⟨hf_diff.differentiableOn, by simp [f], by simp [hdf]⟩
  let b : ℕ → ℂ := fun m ↦ if m = 1 then 1 else if m = 2 then (3 / 4 : ℂ) else 0
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ b m * z ^ m) (f z) := fun z _ ↦ by
    have hfin : (∑ m ∈ Finset.range 3, b m * z ^ m) = f z := by
      simp [Finset.sum_range_succ, b, f]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      dsimp only [b]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  have hc0 : Complex.taylorCoeffZero f 2 = (3 / 4 : ℂ) := by
    simpa [b] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hb 2
  have hc_succ : ∀ n : ℕ, Complex.taylorCoeffZero f (n + 3) = 0 := fun n ↦ by
    have h := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hb (n + 3)
    dsimp only [b] at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact h
  have htsum : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * (0 * ((n + 1 : ℕ) : ℝ) + 1) *
        ‖Complex.taylorCoeffZero f (n + 2)‖) = 3 / 2 := by
    rw [tsum_eq_single 0]
    · simp only [zero_add, zero_mul, mul_one, hc0, norm_div, Complex.norm_ofNat]
      norm_num
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [hc_succ k]
  refine ⟨f, hfA, ?_, fun hR ↦ ?_⟩
  · rw [htsum]; norm_num
  · obtain ⟨-, -, -, -, hre⟩ := isClassREta_def.mp hR
    have hz : ((-3 / 4 : ℝ) : ℂ) ∈ puncturedUnitDisc := by
      rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hpos := hre _ hz
    rw [hdf] at hpos
    norm_num at hpos

end Papers.arxiv_2408_01466
