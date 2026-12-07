module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v4, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01339.Boundedness
public import Papers.arxiv_2411_01339.ComplexSymmetry
public import Papers.arxiv_2411_01339.KernelCyclicity

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cyclicity, Non-Supercyclicity, and Complete Table 1 Classification

This module formalizes Theorem 3.3 (`\label{cyclic}`, `main.tex:510–522`), the global parameter
equivalence for Theorem 3.4 (`\label{cyclic vector}`, `main.tex:525–540`), and the complete Table 1
classification (`main.tex:143–162`) of `arXiv:2411.01339v4` on the Paley–Wiener spaces $B^2_\sigma$
(`MeasureTheory.PaleyWienerSpace`, $\sigma > 0$), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01339.IsAeInjExpIcc`, `isAeInjExpIcc_iff_regime`: essential injectivity of
  $\Phi(t) = e^{i b t}$ on $[-\sigma, \sigma]$.
- `isCyclic_expMulCLM_of_im_eq_zero_of_norm_eq`,
  `not_isCyclic_expMulCLM_of_im_eq_zero_of_norm_gt`, `not_isCyclic_expMulCLM_zero`,
  `isCyclic_expMulCLM_iff_regime`, `isCyclic_expMulCLM_iff`: cyclicity of $M_{e^{i b t}}$ on
  $L^2[-\sigma, \sigma]$ across critical Nyquist and supercritical regimes.
- `not_isCyclic_compOp_neg_one`, `isCyclic_compOp_one_iff`, `isCyclic_compOp_iff`,
  `isCyclic_compOp_iff'`, `not_isSupercyclic_compOp`, `isCyclic_adjoint_compOp_iff`,
  `isCyclic_adjoint_compOp_iff_regime`, `thm_cyclic`: cyclicity of $C_\phi$, non-supercyclicity of
  $C_\phi$, and cyclicity of $C_\phi^\dagger$ on $B^2_\sigma$.
- `isCyclicVector_compOp_one_reproducingKernel_iff`,
  `isCyclicVector_compOp_one_reproducingKernel_iff'`: two-way reproducing-kernel cyclicity
  characterization across all $b, w \in \mathbb{C}$.
- `table_one_summary`, `nyquist_critical_cyclic_without_cyclic_reproducingKernel_pi`,
  `table_one_regime_witnesses_pi`: five-property classification and concrete witnesses on $B^2_\pi$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v4`), Sections 1 & 3:
- Essential injectivity and multiplication-operator cyclicity (`main.tex:517–520`):
  `IsAeInjExpIcc`, `isAeInjExpIcc_iff_regime`, `isCyclic_expMulCLM_iff`.
- Theorem 3.3 (`\label{cyclic}`, `main.tex:510–522`): `isCyclic_compOp_iff`, `isCyclic_compOp_iff'`,
  `not_isSupercyclic_compOp`, `isCyclic_adjoint_compOp_iff`, `thm_cyclic`.
- Global Theorem 3.4 equivalence (`\label{cyclic vector}`, `main.tex:525–540`):
  `isCyclicVector_compOp_one_reproducingKernel_iff`,
  `isCyclicVector_compOp_one_reproducingKernel_iff'`.
- Table 1 (`\label{tab:example}`, `main.tex:143–162`): `table_one_summary`,
  `nyquist_critical_cyclic_without_cyclic_reproducingKernel_pi`, `table_one_regime_witnesses_pi`.

## Formalization Notes

None in Theorem 3.3 or Table 1 (see `KernelCyclicity.lean` and `README.md#formalization-notes` for
Theorem 3.4(2)).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open ComplexConjugate ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProductSpace Topology

/-! ### 1. Essential Injectivity of `t ↦ exp (i b t)` on `[-σ, σ]` -/

/-- Essential injectivity of $t \mapsto e^{i b t}$ on $[-\sigma, \sigma]$: injectivity on a subset
of full restricted Lebesgue measure on $[-\sigma, \sigma]$. -/
def IsAeInjExpIcc (σ : ℝ) (b : ℂ) : Prop :=
  ∃ S : Set ℝ, S ∈ MeasureTheory.ae (volume.restrict (Set.Icc (-σ) σ)) ∧
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ))) S

theorem isAeInjExpIcc_def (σ : ℝ) (b : ℂ) :
    IsAeInjExpIcc σ b = (∃ S : Set ℝ, S ∈ MeasureTheory.ae (volume.restrict (Set.Icc (-σ) σ)) ∧
      Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ))) S) := by
  unfold IsAeInjExpIcc; rfl

@[simp, grind =]
theorem isAeInjExpIcc_iff {σ : ℝ} {b : ℂ} :
    IsAeInjExpIcc σ b ↔ ∃ S : Set ℝ, S ∈ MeasureTheory.ae (volume.restrict (Set.Icc (-σ) σ)) ∧
      Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * b * (t : ℂ))) S := by
  unfold IsAeInjExpIcc; rfl

private lemma Ioo_mem_ae_restrict_Icc (σ : ℝ) :
    Set.Ioo (-σ) σ ∈ MeasureTheory.ae (volume.restrict (Set.Icc (-σ) σ)) := by
  rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null (fun t ⟨ht_not, ht_Icc⟩ ↦ ?_)
    (Set.Countable.measure_zero (Set.toFinite ({-σ, σ} : Set ℝ)).countable volume)
  by_contra hpair; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpair
  exact ht_not ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm hpair.1), lt_of_le_of_ne ht_Icc.2 hpair.2⟩

private lemma exp_I_real_period {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    Complex.exp (Complex.I * (r : ℂ) * ((t + 2 * Real.pi / |r| : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · have harg : Complex.I * (r : ℂ) * ((t + 2 * Real.pi / |r| : ℝ) : ℂ) =
        Complex.I * (r : ℂ) * (t : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [abs_of_neg hneg]; push_cast; field_simp [hrC]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have harg : Complex.I * (r : ℂ) * ((t + 2 * Real.pi / |r| : ℝ) : ℂ) =
        Complex.I * (r : ℂ) * (t : ℂ) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [abs_of_pos hpos]; push_cast; field_simp [hrC]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exists_supercritical_shift {σ : ℝ} (hσ : 0 < σ) {b : ℂ} (hb_im : b.im = 0)
    (hb_gt : Real.pi / σ < ‖b‖) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ δ < T ∧ T + δ < 2 * σ ∧
      ∀ t : ℝ, Complex.exp (Complex.I * b * ((t + T : ℝ) : ℂ)) =
        Complex.exp (Complex.I * b * (t : ℂ)) := by
  let r : ℝ := b.re
  have hr : b = (r : ℂ) := by apply Complex.ext <;> simp [r, hb_im]
  have hr_gt : Real.pi / σ < |r| := by rwa [hr, Complex.norm_real, Real.norm_eq_abs] at hb_gt
  have hr_pos : 0 < |r| := (div_pos Real.pi_pos hσ).trans hr_gt
  let T : ℝ := 2 * Real.pi / |r|
  have hT_pos : 0 < T := div_pos (by positivity) hr_pos
  have hT_lt : T < 2 * σ := (div_lt_iff₀ hr_pos).mpr <| by
    have := (div_lt_iff₀ hσ).mp hr_gt; linarith
  let δ : ℝ := min T (2 * σ - T) / 2
  refine ⟨T, δ, hT_pos, half_pos (lt_min hT_pos (sub_pos.mpr hT_lt)),
    by dsimp only [δ]; linarith [min_le_left T (2 * σ - T)],
    by dsimp only [δ]; linarith [min_le_right T (2 * σ - T)], fun t ↦ ?_⟩
  rw [hr]; exact exp_I_real_period (abs_pos.mp hr_pos) t

/-- Exact parameter characterization of essential injectivity of $t \mapsto e^{i b t}$ on
$[-\sigma, \sigma]$ ($\sigma > 0$). -/
theorem isAeInjExpIcc_iff_regime {σ : ℝ} (hσ : 0 < σ) (b : ℂ) :
    IsAeInjExpIcc σ b ↔ b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ) := by
  constructor
  · rintro ⟨S, hS_ae, hS_inj⟩
    by_cases hbim : b.im ≠ 0
    · exact Or.inl hbim
    push Not at hbim
    have hdiff0 : volume (Set.Icc (-σ) σ \ S) = 0 := by
      have h1 := mem_ae_iff.mp hS_ae
      rw [Measure.restrict_apply' measurableSet_Icc] at h1; rwa [Set.sdiff_eq, Set.inter_comm]
    refine Or.inr ⟨hbim, ?_, ?_⟩
    · by_contra hb0_le
      have hb0 : b = 0 := norm_le_zero_iff.mp (le_of_not_gt hb0_le)
      subst hb0
      have hne_sub (A : Set ℝ) (hA : A ⊆ Set.Icc (-σ) σ) (hvol : 0 < volume A) :
          (A ∩ S).Nonempty := by
        refine nonempty_of_measure_ne_zero (μ := volume) fun h0 ↦ (not_le_of_gt hvol) ?_
        calc volume A = volume (A ∩ S ∪ A \ S) := by rw [Set.inter_union_sdiff]
          _ ≤ volume (A ∩ S) + volume (A \ S) := measure_union_le _ _
          _ ≤ 0 + volume (Set.Icc (-σ) σ \ S) := by
              rw [h0]; exact add_le_add_right (measure_mono (Set.sdiff_subset_sdiff_left hA)) 0
          _ = 0 := by rw [zero_add, hdiff0]
      obtain ⟨t₁, ht₁J, ht₁S⟩ := hne_sub (Set.Icc (-σ) 0) (fun x hx ↦ ⟨hx.1, hx.2.trans hσ.le⟩)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith))
      obtain ⟨t₂, ht₂J, ht₂S⟩ := hne_sub (Set.Ioc 0 σ) (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith))
      exact (by linarith [ht₁J.2, ht₂J.1] : t₁ ≠ t₂) (hS_inj ht₁S ht₂S (by simp))
    · by_contra hb_gt
      obtain ⟨T, δ, hT_pos, hδ_pos, hδ_T, hTδ, hper⟩ :=
        exists_supercritical_shift hσ hbim (lt_of_not_ge hb_gt)
      let J : Set ℝ := Set.Icc (-σ) (-σ + δ)
      have hex : ∃ t ∈ J, t ∈ S ∧ t + T ∈ S := by
        by_contra hno; push Not at hno
        have hcov : J ⊆ (Set.Icc (-σ) σ \ S) ∪
            (MeasurableEquiv.addRight T) ⁻¹' (Set.Icc (-σ) σ \ S) := fun t ht ↦ by
          have ht_Icc : t ∈ Set.Icc (-σ) σ := ⟨ht.1, by linarith [ht.2]⟩
          have htT_Icc : t + T ∈ Set.Icc (-σ) σ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          by_cases htS : t ∈ S
          · exact Or.inr ⟨htT_Icc, hno t ht htS⟩
          · exact Or.inl ⟨ht_Icc, htS⟩
        have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) T
        have hemb : MeasurableEmbedding (fun x : ℝ ↦ x + T) :=
          MeasurableEquiv.coe_addRight T ▸ (MeasurableEquiv.addRight T).measurableEmbedding
        have hpre0 : volume ((MeasurableEquiv.addRight T) ⁻¹' (Set.Icc (-σ) σ \ S)) = 0 := by
          rw [MeasurableEquiv.coe_addRight, hmp.measure_preimage_emb hemb, hdiff0]
        have hvolJ_le : volume J ≤ 0 := (measure_mono hcov).trans
          ((measure_union_le _ _).trans (by rw [hdiff0, hpre0, add_zero]))
        have hvolJ_pos : 0 < volume J := by
          dsimp only [J]; rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith)
        exact (not_le_of_gt hvolJ_pos) hvolJ_le
      obtain ⟨t, _, htS, htTS⟩ := hex
      exact (by linarith : t ≠ t + T) (hS_inj htS htTS (hper t).symm)
  · rintro (hbim | ⟨hbim, hb0, hble⟩)
    · refine ⟨Set.univ, Filter.univ_mem, fun t₁ _ t₂ _ hexp ↦ ?_⟩
      have hnorm := congrArg norm hexp
      simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hnorm
      exact mul_left_cancel₀ (neg_ne_zero.mpr hbim) (Real.exp_injective hnorm)
    · refine ⟨Set.Ioo (-σ) σ, Ioo_mem_ae_restrict_Icc σ, fun t₁ ht₁ t₂ ht₂ hexp ↦ ?_⟩
      let r : ℝ := b.re
      have hr : b = (r : ℂ) := by apply Complex.ext <;> simp [r, hbim]
      rw [hr] at hb0 hble hexp; rw [Complex.norm_real, Real.norm_eq_abs] at hb0 hble
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, one_mul, zero_add, Complex.add_im,
        Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero, mul_one, add_zero,
        Complex.intCast_im] at him
      have hrel : r * (t₁ - t₂) = (k : ℝ) * (2 * Real.pi) := by linarith
      have hk0 : k = 0 := by
        by_contra hkne
        have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hdiff_lt : |t₁ - t₂| < 2 * σ :=
          abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
        have hlhs_lt : |r * (t₁ - t₂)| < 2 * Real.pi := by
          rw [abs_mul]
          calc |r| * |t₁ - t₂| < |r| * (2 * σ) := mul_lt_mul_of_pos_left hdiff_lt hb0
            _ ≤ (Real.pi / σ) * (2 * σ) := mul_le_mul_of_nonneg_right hble (by positivity)
            _ = 2 * Real.pi := by field_simp [hσ.ne']
        have hrhs_ge : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos]
        exact (not_le_of_gt (hrel ▸ hlhs_lt)) hrhs_ge
      rw [hk0, Int.cast_zero, zero_mul] at hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (abs_pos.mp hb0))

/-! ### 2. Critical Nyquist Cyclicity (`b ∈ ℝ`, `|b| = π / σ`) via Shell-Weighted Vector -/

private lemma norm_sq_lpIcc_eq_integral {σ : ℝ} (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    ‖F‖ ^ 2 = ∫ t in Set.Icc (-σ) σ, ‖F t‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) F).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner F F)]
  exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (F t))

private def nyquistSubinterval (σ : ℝ) (m : ℕ) : Set ℝ :=
  Set.Icc (-(σ - σ / (2 : ℝ) ^ (m + 1))) (σ - σ / (2 : ℝ) ^ (m + 1))

private def nyquistShell (σ : ℝ) : ℕ → Set ℝ
  | 0 => nyquistSubinterval σ 0
  | k + 1 => nyquistSubinterval σ (k + 1) \ nyquistSubinterval σ k

private def shellWeights (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => min (shellWeights B k) ((((k + 1 : ℕ) : ℝ) * (B k) ^ (k + 1))⁻¹)

private def shellWeightFn (σ : ℝ) (B : ℕ → ℝ) (t : ℝ) : ℂ := by
  classical
  exact ∑' k : ℕ, (nyquistShell σ k).indicator (fun _ ↦ ((shellWeights B k : ℝ) : ℂ)) t

private lemma nyquistSubinterval_mono {σ : ℝ} (hσ : 0 < σ) {m n : ℕ} (hmn : m ≤ n) :
    nyquistSubinterval σ m ⊆ nyquistSubinterval σ n := fun t ht ↦ by
  have hdiv : σ / (2 : ℝ) ^ (n + 1) ≤ σ / (2 : ℝ) ^ (m + 1) :=
    div_le_div_of_nonneg_left hσ.le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hmn 1))
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma nyquistShell_subset_subinterval (σ : ℝ) :
    ∀ k : ℕ, nyquistShell σ k ⊆ nyquistSubinterval σ k
  | 0 => Subset.rfl
  | _ + 1 => Set.sdiff_subset

private lemma measurableSet_nyquistShell (σ : ℝ) : ∀ k : ℕ, MeasurableSet (nyquistShell σ k)
  | 0 => measurableSet_Icc
  | _ + 1 => measurableSet_Icc.diff measurableSet_Icc

private lemma disjoint_nyquistShell {σ : ℝ} (hσ : 0 < σ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (nyquistShell σ j) (nyquistShell σ k) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (nyquistShell σ a) (nyquistShell σ b)
    | _, 0, hab => by omega
    | a, b + 1, hab => Set.disjoint_left.mpr fun _ hta htb ↦ htb.2
        (nyquistSubinterval_mono hσ (Nat.lt_succ_iff.mp hab)
          (nyquistShell_subset_subinterval σ a hta))
  exact (lt_or_gt_of_ne hjk).elim hlt fun h ↦ (hlt h).symm

private lemma exists_mem_nyquistShell_of_mem_Ioo {σ : ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (-σ) σ) : ∃ k : ℕ, t ∈ nyquistShell σ k := by
  classical
  have hex_sub : ∃ m : ℕ, t ∈ nyquistSubinterval σ m := by
    have hgap : 0 < σ - |t| := sub_pos.mpr (abs_lt.mpr ht)
    obtain ⟨m, hm⟩ := exists_nat_gt (σ / (σ - |t|))
    have hm_pow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_succ_self m).trans (Nat.lt_pow_self one_lt_two)
    have hdiv_lt : σ / (2 : ℝ) ^ (m + 1) < σ - |t| := (div_lt_iff₀ (by positivity)).mpr <|
      ((div_lt_iff₀' hgap).mp hm).trans (mul_lt_mul_of_pos_left hm_pow hgap)
    exact ⟨m, abs_le.mp (by linarith)⟩
  let k : ℕ := Nat.find hex_sub
  have hk_mem : t ∈ nyquistSubinterval σ k := Nat.find_spec hex_sub
  rcases hkeq : k with _ | k'
  · rw [hkeq] at hk_mem; exact ⟨0, hk_mem⟩
  · rw [hkeq] at hk_mem
    exact ⟨k' + 1, hk_mem, Nat.find_min hex_sub (by omega : k' < k)⟩

private lemma shellWeights_pos {B : ℕ → ℝ} (hB : ∀ m, 2 ≤ B m) : ∀ k : ℕ, 0 < shellWeights B k
  | 0 => zero_lt_one
  | k + 1 => lt_min (shellWeights_pos hB k)
      (inv_pos.mpr (mul_pos (by positivity) (pow_pos (by linarith [hB k]) _)))

private lemma shellWeights_le_one (B : ℕ → ℝ) : ∀ k : ℕ, shellWeights B k ≤ 1
  | 0 => le_rfl
  | k + 1 => (min_le_left _ _).trans (shellWeights_le_one B k)

private lemma shellWeights_antitone (B : ℕ → ℝ) : Antitone (shellWeights B) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

private lemma shellWeightFn_of_mem {σ : ℝ} (hσ : 0 < σ) (B : ℕ → ℝ) {k : ℕ} {t : ℝ}
    (ht : t ∈ nyquistShell σ k) : shellWeightFn σ B t = ((shellWeights B k : ℝ) : ℂ) := by
  classical
  dsimp only [shellWeightFn]
  refine (tsum_eq_single k fun j hj ↦ indicator_of_notMem
    (Set.disjoint_left.mp (disjoint_nyquistShell hσ hj.symm) ht) _).trans (indicator_of_mem ht _)

private lemma norm_shellWeightFn_le_one {σ : ℝ} (hσ : 0 < σ) {B : ℕ → ℝ} (hB : ∀ m, 2 ≤ B m)
    (t : ℝ) : ‖shellWeightFn σ B t‖ ≤ 1 := by
  classical
  by_cases hex : ∃ k : ℕ, t ∈ nyquistShell σ k
  · obtain ⟨k, hk⟩ := hex
    rw [shellWeightFn_of_mem hσ B hk, Complex.norm_real,
      Real.norm_of_nonneg (shellWeights_pos hB k).le]
    exact shellWeights_le_one B k
  · push Not at hex
    have hzero : shellWeightFn σ B t = 0 := by unfold shellWeightFn; simp [hex]
    rw [hzero, norm_zero]; exact zero_le_one

private lemma aestronglyMeasurable_shellWeightFn {σ : ℝ} (hσ : 0 < σ) (B : ℕ → ℝ) :
    AEStronglyMeasurable (shellWeightFn σ B) (volume.restrict (Set.Icc (-σ) σ)) := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun N t ↦ ∑ k ∈ Finset.range N,
      (nyquistShell σ k).indicator (fun _ ↦ ((shellWeights B k : ℝ) : ℂ)) t)
    (fun N ↦ (Finset.measurable_sum (Finset.range N) fun k _ ↦
      measurable_const.indicator (measurableSet_nyquistShell σ k)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  have hsum : Summable (fun k : ℕ ↦
      (nyquistShell σ k).indicator (fun _ ↦ ((shellWeights B k : ℝ) : ℂ)) t) := by
    by_cases hex : ∃ k₀ : ℕ, t ∈ nyquistShell σ k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      exact summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_nyquistShell hσ (Finset.notMem_singleton.mp hk).symm) hk₀) _
    · push Not at hex
      exact summable_of_ne_finset_zero (s := ∅) fun k _ ↦ indicator_of_notMem (hex k) _
  simpa only [shellWeightFn] using hsum.hasSum.tendsto_sum_nat

private lemma coeFn_aeval_expMulCLM (σ : ℝ) (b : ℂ) (P : Polynomial ℂ)
    (F : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) :
    ((Polynomial.aeval (MeasureTheory.Lp.expMulCLM σ b) P) F : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Icc (-σ) σ)]
      fun t : ℝ ↦ Polynomial.aeval (Complex.exp (Complex.I * b * (t : ℂ))) P * F t := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    filter_upwards [Lp.coeFn_add ((Polynomial.aeval (MeasureTheory.Lp.expMulCLM σ b) P₁) F)
        ((Polynomial.aeval (MeasureTheory.Lp.expMulCLM σ b) P₂) F), ih₁, ih₂] with t hadd h1 h2
    rw [map_add, add_apply, hadd, Pi.add_apply, h1, h2, map_add, add_mul]
  | monomial n α =>
    have hop : (Polynomial.aeval (MeasureTheory.Lp.expMulCLM σ b) (Polynomial.monomial n α)) F =
        α • (MeasureTheory.Lp.expMulCLM σ ((n : ℂ) * b) F) := by
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply, MeasureTheory.Lp.expMulCLM_pow]
    rw [hop]
    filter_upwards [Lp.coeFn_smul α (MeasureTheory.Lp.expMulCLM σ ((n : ℂ) * b) F),
      MeasureTheory.Lp.coeFn_expMulCLM σ ((n : ℂ) * b) F] with t hsmul hexp
    rw [hsmul, Pi.smul_apply, hexp, smul_eq_mul, Polynomial.aeval_monomial,
      Algebra.algebraMap_self, RingHom.id_apply, ← Complex.exp_nat_mul]; ring

private lemma norm_pow_sub_pow_le_of_le_two {u v : ℂ} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    ∀ q : ℕ, ‖u ^ q - v ^ q‖ ≤ (q : ℝ) * (2 : ℝ) ^ q * ‖u - v‖
  | 0 => by simp
  | q + 1 => by
    have hsplit : u ^ (q + 1) - v ^ (q + 1) = (u - v) * u ^ q + v * (u ^ q - v ^ q) := by ring
    have h1 : ‖(u - v) * u ^ q‖ ≤ ‖u - v‖ * (2 : ℝ) ^ q := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu q) (norm_nonneg _)
    have h2 : ‖v * (u ^ q - v ^ q)‖ ≤ 2 * ((q : ℝ) * (2 : ℝ) ^ q * ‖u - v‖) := by
      rw [norm_mul]
      exact mul_le_mul hv (norm_pow_sub_pow_le_of_le_two hu hv q) (norm_nonneg _) zero_le_two
    have hle : 1 + 2 * (q : ℝ) ≤ 2 * ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ‖u ^ (q + 1) - v ^ (q + 1)‖
        ≤ ‖(u - v) * u ^ q‖ + ‖v * (u ^ q - v ^ q)‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖u - v‖ * (2 : ℝ) ^ q + 2 * ((q : ℝ) * (2 : ℝ) ^ q * ‖u - v‖) := add_le_add h1 h2
      _ = (1 + 2 * (q : ℝ)) * (2 : ℝ) ^ q * ‖u - v‖ := by ring
      _ ≤ (2 * ((q + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ q * ‖u - v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (by positivity)) (norm_nonneg _)
      _ = ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (q + 1) * ‖u - v‖ := by rw [pow_succ]; ring

/-- At the critical real Nyquist spacing ($\mathrm{Im}(b) = 0$ and $\|b\| = \pi / \sigma$,
$\sigma > 0$), `MeasureTheory.Lp.expMulCLM σ b` is cyclic on $L^2[-\sigma, \sigma]$. -/
theorem isCyclic_expMulCLM_of_im_eq_zero_of_norm_eq {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb_im : b.im = 0) (hb_eq : ‖b‖ = Real.pi / σ) :
    Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ b) := by
  let r : ℝ := b.re
  have hr : b = (r : ℂ) := by apply Complex.ext <;> simp [r, hb_im]
  have hr_abs : |r| = Real.pi / σ := by rw [← hb_eq, hr, Complex.norm_real, Real.norm_eq_abs]
  have hex_poly (m : ℕ) : ∃ P : Polynomial ℂ, ∀ t ∈ nyquistSubinterval σ m,
      ‖Polynomial.aeval (Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) P -
        Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ))‖ ≤ (((m + 1 : ℕ) : ℝ)⁻¹) :=
    ContinuousMap.exists_poly_approx_inv_expIcc_subinterval hσ (div_pos hσ (by positivity))
      (div_lt_self hσ (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero m))) hr_abs
      (inv_pos.mpr (by positivity))
  let p : ℕ → Polynomial ℂ := fun m ↦ Classical.choose (hex_poly m)
  have hp_spec (m : ℕ) := Classical.choose_spec (hex_poly m)
  let B : ℕ → ℝ := fun m ↦ 2 + ∑ i ∈ Finset.range ((p m).natDegree + 1), ‖(p m).coeff i‖
  have hB_ge (m : ℕ) : 2 ≤ B m := by
    dsimp only [B]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range ((p m).natDegree + 1)) ↦
      norm_nonneg ((p m).coeff i)]
  have hp_bound (m : ℕ) (t : ℝ) :
      ‖Polynomial.aeval (Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) (p m)‖ ≤ B m := by
    let z : ℂ := Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))
    have hz : ‖z‖ = 1 := by dsimp only [z]; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id, Polynomial.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range ((p m).natDegree + 1), (p m).coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range ((p m).natDegree + 1), ‖(p m).coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range ((p m).natDegree + 1), ‖(p m).coeff i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      _ ≤ B m := by dsimp only [B]; linarith
  let μ : Measure ℝ := volume.restrict (Set.Icc (-σ) σ)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hw_memLp : MemLp (shellWeightFn σ B) 2 μ :=
    MemLp.of_bound (aestronglyMeasurable_shellWeightFn hσ B) 1
      (.of_forall fun t ↦ norm_shellWeightFn_le_one hσ hB_ge t)
  let W : Lp ℂ 2 μ := hw_memLp.toLp (shellWeightFn σ B)
  refine ⟨W, ?_⟩
  let T := MeasureTheory.Lp.expMulCLM σ b
  let S : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) W)
  let V : Submodule ℂ (Lp ℂ 2 μ) := S.topologicalClosure
  have haeval_mem (P : Polynomial ℂ) : (Polynomial.aeval T P) W ∈ V := by
    refine S.le_topologicalClosure ?_
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ => rw [map_add, add_apply]; exact S.add_mem ih₁ ih₂
    | monomial n α =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_apply]
      exact S.smul_mem α (Submodule.subset_span ⟨n, rfl⟩)
  have hneg_mem (q : ℕ) (hq1 : 1 ≤ q) : MeasureTheory.Lp.expMulCLM σ (-(q : ℂ) * b) W ∈ V := by
    let Cq : ℝ := (q : ℝ) * (2 : ℝ) ^ q
    have hCq_ge : 1 ≤ Cq := by
      dsimp only [Cq]
      have hq_ge : (1 : ℝ) ≤ (q : ℝ) := mod_cast hq1
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := q)]
    have htend : Tendsto (fun m : ℕ ↦ (Polynomial.aeval T ((p m) ^ q)) W) atTop
        (𝓝 (MeasureTheory.Lp.expMulCLM σ (-(q : ℂ) * b) W)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun m : ℕ ↦
          Real.sqrt (2 * σ) * (Cq * (((m + 1 : ℕ) : ℝ)⁻¹))) ?_ ?_
      · rw [Filter.eventually_atTop]; refine ⟨q, fun m hqm ↦ ?_⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        let D : Lp ℂ 2 μ :=
          (Polynomial.aeval T ((p m) ^ q)) W - MeasureTheory.Lp.expMulCLM σ (-(q : ℂ) * b) W
        let εm : ℝ := Cq * (((m + 1 : ℕ) : ℝ)⁻¹)
        have hpt_ae : ∀ᵐ t ∂μ, ‖D t‖ ≤ εm := by
          filter_upwards [Lp.coeFn_sub ((Polynomial.aeval T ((p m) ^ q)) W)
              (MeasureTheory.Lp.expMulCLM σ (-(q : ℂ) * b) W),
            coeFn_aeval_expMulCLM σ b ((p m) ^ q) W,
            MeasureTheory.Lp.coeFn_expMulCLM σ (-(q : ℂ) * b) W,
            hw_memLp.coeFn_toLp, Ioo_mem_ae_restrict_Icc σ] with t hsub haev hexp hw ht_Ioo
          change ‖(((Polynomial.aeval T ((p m) ^ q)) W -
            MeasureTheory.Lp.expMulCLM σ (-(q : ℂ) * b) W : Lp ℂ 2 μ) : ℝ → ℂ) t‖ ≤ εm
          rw [hsub, Pi.sub_apply, haev, hexp, hw, map_pow, ← sub_mul, norm_mul, hr]
          let u : ℂ := Polynomial.aeval (Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) (p m)
          let v : ℂ := Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ))
          have hv_pow : Complex.exp (Complex.I * (-(q : ℂ) * (r : ℂ)) * (t : ℂ)) = v ^ q := by
            dsimp only [v]; rw [← Complex.exp_nat_mul]; congr 1; ring
          have hv_norm : ‖v‖ = 1 := by
            dsimp only [v]; rw [Complex.norm_exp]; simp [Complex.mul_re]
          rw [hv_pow]
          by_cases htK : t ∈ nyquistSubinterval σ m
          · have huv : ‖u - v‖ ≤ (((m + 1 : ℕ) : ℝ)⁻¹) := hp_spec m t htK
            have hinv_le1 : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 :=
              inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
            have hu_le2 : ‖u‖ ≤ 2 := by
              calc ‖u‖ = ‖(u - v) + v‖ := by ring_nf
                _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
                _ ≤ 2 := by linarith [huv.trans hinv_le1, hv_norm]
            have hpow_le := (norm_pow_sub_pow_le_of_le_two hu_le2 (by linarith [hv_norm]) q).trans
              (mul_le_mul_of_nonneg_left huv (by positivity))
            exact (mul_le_mul hpow_le (norm_shellWeightFn_le_one hσ hB_ge t)
              (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
          · obtain ⟨k, htk⟩ := exists_mem_nyquistShell_of_mem_Ioo ht_Ioo
            have hmk : m + 1 ≤ k := by
              by_contra hlt
              exact htK (nyquistSubinterval_mono hσ (by omega)
                (nyquistShell_subset_subinterval σ k htk))
            have hBm2 : 2 ≤ B m := hB_ge m
            have hBm1 : 1 ≤ B m := by linarith
            have hu_pow : ‖u‖ ^ q ≤ (B m) ^ m :=
              (pow_le_pow_left₀ (norm_nonneg u) (hp_bound m t) q).trans (pow_le_pow_right₀ hBm1 hqm)
            have hdiff_pow : ‖u ^ q - v ^ q‖ ≤ (B m) ^ (m + 1) := by
              calc ‖u ^ q - v ^ q‖ ≤ ‖u ^ q‖ + ‖v ^ q‖ := norm_sub_le _ _
                _ = ‖u‖ ^ q + 1 := by rw [norm_pow, norm_pow, hv_norm, one_pow]
                _ ≤ (B m) ^ m + (B m) ^ m := add_le_add hu_pow (one_le_pow₀ hBm1)
                _ ≤ B m * (B m) ^ m := by nlinarith [pow_nonneg (by linarith : 0 ≤ B m) m]
                _ = (B m) ^ (m + 1) := (pow_succ' (B m) m).symm
            have hw_le : ‖shellWeightFn σ B t‖ ≤ ((((m + 1 : ℕ) : ℝ) * (B m) ^ (m + 1))⁻¹) := by
              rw [shellWeightFn_of_mem hσ B htk, Complex.norm_real,
                Real.norm_of_nonneg (shellWeights_pos hB_ge k).le]
              exact (shellWeights_antitone B hmk).trans (min_le_right _ _)
            have hBm_ne : (B m) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by linarith)
            have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            calc ‖u ^ q - v ^ q‖ * ‖shellWeightFn σ B t‖
                ≤ (B m) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) * (B m) ^ (m + 1))⁻¹) :=
                  mul_le_mul hdiff_pow hw_le (norm_nonneg _) (by positivity)
              _ = (((m + 1 : ℕ) : ℝ)⁻¹) := by field_simp [hBm_ne, hm1_ne]
              _ ≤ εm := le_mul_of_one_le_left (by positivity) hCq_ge
        have hD_sq : ‖D‖ ^ 2 ≤ 2 * σ * εm ^ 2 := by
          rw [norm_sq_lpIcc_eq_integral]
          calc (∫ t in Set.Icc (-σ) σ, ‖D t‖ ^ 2)
              ≤ ∫ _ in Set.Icc (-σ) σ, εm ^ 2 :=
                integral_mono_ae (Lp.memLp D).norm.integrable_sq (integrable_const _)
                  (hpt_ae.mono fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2)
            _ = 2 * σ * εm ^ 2 := by
                rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
        have hrhs_sq : (Real.sqrt (2 * σ) * εm) ^ 2 = 2 * σ * εm ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact (abs_le_of_sq_le_sq' (hrhs_sq ▸ hD_sq) (by positivity)).2
      · have h0 : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using (h0.const_mul Cq).const_mul (Real.sqrt (2 * σ))
    exact S.isClosed_topologicalClosure.mem_of_tendsto htend
      (.of_forall fun m ↦ haeval_mem ((p m) ^ q))
  have hint_mem (k : ℤ) : MeasureTheory.Lp.expMulCLM σ ((k : ℂ) * b) W ∈ V := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [Int.cast_natCast, ← MeasureTheory.Lp.expMulCLM_pow]
      exact S.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)
    · rcases n with _ | q
      · simp only [Nat.cast_zero, neg_zero, Int.cast_zero, zero_mul,
          MeasureTheory.Lp.expMulCLM_zero]
        simpa [T] using S.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
      · rw [Int.cast_neg, Int.cast_natCast]; exact hneg_mem (q + 1) (Nat.succ_pos q)
  rw [Dynamics.isCyclicVector_iff_forall_inner_eq_zero]
  intro G hG
  have hclosed : IsClosed {F : Lp ℂ 2 μ | ⟪F, G⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (S : Set (Lp ℂ 2 μ)) ⊆ {F | ⟪F, G⟫_ℂ = 0} := fun F hF ↦
    Submodule.span_induction (p := fun x _ ↦ ⟪x, G⟫_ℂ = 0) (by rintro _ ⟨n, rfl⟩; exact hG n)
      (inner_zero_left G) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun α x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hF
  have hV_orth (F : Lp ℂ 2 μ) (hF : F ∈ V) : ⟪F, G⟫_ℂ = 0 := by
    have hF' : F ∈ (S.topologicalClosure : Set (Lp ℂ 2 μ)) := hF
    rw [S.topologicalClosure_coe] at hF'; exact closure_minimal hsub hclosed hF'
  have hHG_memLp : MemLp (fun t : ℝ ↦ star (shellWeightFn σ B t) * G t) 2 μ := by
    refine ((Lp.memLp G).norm.const_mul 1).mono'
      (((continuous_star.comp_aestronglyMeasurable
        (aestronglyMeasurable_shellWeightFn hσ B))).mul (Lp.aestronglyMeasurable G)) ?_
    filter_upwards with t; rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (norm_shellWeightFn_le_one hσ hB_ge t) (norm_nonneg _)
  let H : Lp ℂ 2 μ := hHG_memLp.toLp (fun t : ℝ ↦ star (shellWeightFn σ B t) * G t)
  have hH_orth (k : ℤ) : ⟪MeasureTheory.Lp.expIccLp σ (((k : ℝ) * r : ℝ) : ℂ), H⟫_ℂ = 0 := by
    have hk0 := hV_orth _ (hint_mem k); rw [L2.inner_def] at hk0
    rw [MeasureTheory.Lp.inner_expIccLp_eq_integral, ← hk0]
    refine integral_congr_ae ?_
    filter_upwards [hHG_memLp.coeFn_toLp, MeasureTheory.Lp.coeFn_expMulCLM σ ((k : ℂ) * b) W,
      hw_memLp.coeFn_toLp] with t hH hexp hw
    change Complex.exp (-Complex.I * star (((k : ℝ) * r : ℝ) : ℂ) * (t : ℂ)) * H t = _
    rw [hH, RCLike.inner_apply, hexp, hw, hr, Complex.star_def, Complex.conj_ofReal, map_mul,
      ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]; push_cast; ring
  have hH_zero : H = 0 :=
    MeasureTheory.Lp.eq_zero_of_forall_inner_expIccLp_of_abs_eq hσ hr_abs hH_orth
  apply Lp.ext_iff.mpr
  filter_upwards [hHG_memLp.coeFn_toLp, hH_zero ▸ Lp.coeFn_zero ℂ 2 μ,
    Lp.coeFn_zero ℂ 2 μ, Ioo_mem_ae_restrict_Icc σ] with t hH1 hH0 hz0 ht_Ioo
  obtain ⟨k, htk⟩ := exists_mem_nyquistShell_of_mem_Ioo ht_Ioo
  have hw_ne : star (shellWeightFn σ B t) ≠ 0 := by
    rw [shellWeightFn_of_mem hσ B htk, star_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (shellWeights_pos hB_ge k).ne'
  change G t = (0 : Lp ℂ 2 μ) t; rw [hz0, Pi.zero_apply]
  exact (mul_eq_zero.mp (hH1.symm.trans hH0)).resolve_left hw_ne

/-! ### 3. Supercritical Non-Cyclicity (`b ∈ ℝ`, `π / σ < |b|`) -/

/-- When $\mathrm{Im}(b) = 0$ and $\|b\| > \pi / \sigma$ ($\sigma > 0$),
`MeasureTheory.Lp.expMulCLM σ b` is not cyclic on $L^2[-\sigma, \sigma]$. -/
theorem not_isCyclic_expMulCLM_of_im_eq_zero_of_norm_gt {σ : ℝ} (hσ : 0 < σ) {b : ℂ}
    (hb_im : b.im = 0) (hb_gt : Real.pi / σ < ‖b‖) :
    ¬ Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ b) := by
  classical
  rw [Dynamics.isCyclic_iff]; rintro ⟨F, hF⟩
  rw [Dynamics.isCyclicVector_iff_forall_inner_left_eq_zero] at hF
  let μ : Measure ℝ := volume.restrict (Set.Icc (-σ) σ)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨T, δ, hT_pos, hδ_pos, hδ_T, hTδ, hper⟩ := exists_supercritical_shift hσ hb_im hb_gt
  let Jm : Set ℝ := Set.Icc (-σ) (-σ + δ)
  let Jp : Set ℝ := Set.Icc (-σ + T) (-σ + T + δ)
  have hJm_sub : Jm ⊆ Set.Icc (-σ) σ := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hJp_sub : Jp ⊆ Set.Icc (-σ) σ := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let f : ℝ → ℂ := (Set.Icc (-σ) σ).indicator ⇑F
  have hf_l2 : MemLp f 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp F)
  have hf_shift (c : ℝ) : MemLp (fun t : ℝ ↦ f (t + c)) 2 (volume : Measure ℝ) := by
    simpa [Function.comp_def] using hf_l2.comp_measurePreserving
      (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) c)
  have hmem_ind {J : Set ℝ} (hJ : MeasurableSet J) {u : ℝ → ℂ} (hu : MemLp u 2 volume) :
      MemLp (J.indicator u) 2 μ :=
    MeasureTheory.MemLp.restrict (Set.Icc (-σ) σ)
      (MeasureTheory.MemLp.indicator hJ.nullMeasurableSet hu)
  have hmem_star {u : ℝ → ℂ} (hu : MemLp u 2 volume) : MemLp (fun t ↦ star (u t)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_star.comp_aestronglyMeasurable hu.aestronglyMeasurable)).mpr
      (by simpa [norm_star] using hu.norm.integrable_sq)
  have hf_add0 := hf_shift T
  have hf_sub0 : MemLp (fun s : ℝ ↦ f (s - T)) 2 volume := by
    simpa [sub_eq_add_neg] using hf_shift (-T)
  let g₁ : ℝ → ℂ := Jm.indicator (fun t ↦ star (f (t + T)))
  let g₂ : ℝ → ℂ := Jp.indicator (fun s ↦ star (f (s - T)))
  have hg₁_mem : MemLp g₁ 2 μ := hmem_ind measurableSet_Icc (hmem_star hf_add0)
  have hg₂_mem : MemLp g₂ 2 μ := hmem_ind measurableSet_Icc (hmem_star hf_sub0)
  let G₂ : Lp ℂ 2 μ := (hg₁_mem.sub hg₂_mem).toLp (g₁ - g₂)
  by_cases hG₂ : G₂ = 0
  · have hG₂_zero : (G₂ : ℝ → ℂ) =ᵐ[μ] 0 := by rw [hG₂]; exact Lp.coeFn_zero ℂ 2 μ
    have hg_zero_Icc : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Icc (-σ) σ → (g₁ - g₂) s = 0 :=
      (ae_restrict_iff' measurableSet_Icc).mp ((hg₁_mem.sub hg₂_mem).coeFn_toLp.symm.trans hG₂_zero)
    have hqmp := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) T)
      |>.quasiMeasurePreserving
    have hF_Jm_zero : ∀ᵐ t ∂μ, t ∈ Jm → F t = 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hqmp.ae hg_zero_Icc] with t ht hJm
      have htT_Jp : t + T ∈ Jp := ⟨by linarith [hJm.1], by linarith [hJm.2]⟩
      have htT_not_Jm : t + T ∉ Jm := fun h ↦ by linarith [h.2, hJm.1]
      have hval := ht (hJp_sub htT_Jp)
      simp only [Pi.sub_apply, g₁, g₂, indicator_of_notMem htT_not_Jm, indicator_of_mem htT_Jp,
        add_sub_cancel_right, zero_sub, neg_eq_zero, star_eq_zero] at hval
      simpa [f, indicator_of_mem (hJm_sub hJm)] using hval
    have hG₁_mem : MemLp (Jm.indicator fun _ ↦ (1 : ℂ)) 2 μ :=
      memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
        (Or.inr (measure_ne_top _ _))
    let G₁ : Lp ℂ 2 μ := hG₁_mem.toLp (Jm.indicator fun _ ↦ (1 : ℂ))
    have hG₁_ne : G₁ ≠ 0 := fun h0 ↦ by
      have hsq : ‖G₁‖ ^ 2 = δ := by
        have hcongr : (∫ t in Set.Icc (-σ) σ, ‖G₁ t‖ ^ 2) =
            ∫ t in Set.Icc (-σ) σ, Jm.indicator (fun _ : ℝ ↦ (1 : ℝ)) t :=
          integral_congr_ae (hG₁_mem.coeFn_toLp.mono fun t ht ↦ by
            change ‖G₁ t‖ ^ 2 = _; rw [ht]; by_cases htJ : t ∈ Jm <;> simp [htJ])
        rw [norm_sq_lpIcc_eq_integral, hcongr, setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_self_of_subset_right hJm_sub, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]; ring
      have hsq0 : ‖G₁‖ ^ 2 = 0 := by rw [h0]; simp
      linarith
    refine hG₁_ne (hF G₁ fun n ↦ ?_)
    rw [MeasureTheory.Lp.expMulCLM_pow, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hG₁_mem.coeFn_toLp,
      MeasureTheory.Lp.coeFn_expMulCLM σ ((n : ℂ) * b) F, hF_Jm_zero] with t hG₁ hexp hFt
    change ⟪G₁ t, ((MeasureTheory.Lp.expMulCLM σ ((n : ℂ) * b) F : Lp ℂ 2 μ) : ℝ → ℂ) t⟫_ℂ = 0
    rw [hG₁, hexp]
    by_cases htJ : t ∈ Jm
    · rw [hFt htJ, mul_zero, inner_zero_right]
    · rw [indicator_of_notMem htJ, inner_zero_left]
  · refine hG₂ (hF G₂ fun n ↦ ?_)
    rw [MeasureTheory.Lp.expMulCLM_pow, L2.inner_def]
    let φ (J : Set ℝ) (u : ℝ → ℂ) : ℝ → ℂ := J.indicator fun t ↦
      u t * (Complex.exp (Complex.I * ((n : ℂ) * b) * (t : ℂ)) * f t)
    let φ₁ := φ Jm (fun t ↦ f (t + T))
    let φ₂ := φ Jp (fun s ↦ f (s - T))
    have hcongr : (∫ t in Set.Icc (-σ) σ,
        ⟪G₂ t, (MeasureTheory.Lp.expMulCLM σ ((n : ℂ) * b) F) t⟫_ℂ) =
        ∫ t in Set.Icc (-σ) σ, (φ₁ t - φ₂ t) := by
      refine integral_congr_ae ?_
      filter_upwards [(hg₁_mem.sub hg₂_mem).coeFn_toLp,
        MeasureTheory.Lp.coeFn_expMulCLM σ ((n : ℂ) * b) F,
        ae_restrict_mem measurableSet_Icc] with t hG hexp ht_Icc
      rw [hG, hexp, Pi.sub_apply, RCLike.inner_apply, map_sub, mul_sub,
        show F t = f t from (indicator_of_mem ht_Icc _).symm]
      congr 1
      · dsimp only [g₁, φ₁, φ]
        by_cases htJ : t ∈ Jm
        · rw [indicator_of_mem htJ, indicator_of_mem htJ, ← Complex.star_def, star_star]; ring
        · rw [indicator_of_notMem htJ, indicator_of_notMem htJ, map_zero, mul_zero]
      · dsimp only [g₂, φ₂, φ]
        by_cases htJ : t ∈ Jp
        · rw [indicator_of_mem htJ, indicator_of_mem htJ, ← Complex.star_def, star_star]; ring
        · rw [indicator_of_notMem htJ, indicator_of_notMem htJ, map_zero, mul_zero]
    have hint {J : Set ℝ} (hJ : MeasurableSet J) {u : ℝ → ℂ} (hu : MemLp u 2 volume) :
        IntegrableOn (φ J u) (Set.Icc (-σ) σ) volume := by
      refine ((hmem_ind hJ hu).integrable_mul
        (Lp.memLp (MeasureTheory.Lp.expMulCLM σ ((n : ℂ) * b) F))).congr ?_
      filter_upwards [MeasureTheory.Lp.coeFn_expMulCLM σ ((n : ℂ) * b) F,
        ae_restrict_mem measurableSet_Icc] with t hexp ht_Icc
      dsimp only [φ, Pi.mul_apply]; rw [hexp, show F t = f t from (indicator_of_mem ht_Icc _).symm]
      by_cases htJ : t ∈ J <;> simp [htJ]
    have hset {J : Set ℝ} (hJ : MeasurableSet J) (hsubJ : J ⊆ Set.Icc (-σ) σ) (u : ℝ → ℂ) :
        (∫ t in Set.Icc (-σ) σ, φ J u t) = ∫ t : ℝ, φ J u t := by
      dsimp only [φ]
      rw [setIntegral_indicator hJ, Set.inter_eq_self_of_subset_right hsubJ,
        ← integral_indicator hJ]
    rw [hcongr, integral_sub (hint measurableSet_Icc hf_add0) (hint measurableSet_Icc hf_sub0),
      hset measurableSet_Icc hJm_sub _, hset measurableSet_Icc hJp_sub _,
      ← (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) T).integral_comp
        (MeasurableEquiv.addRight T).measurableEmbedding φ₂]
    have hfun : (fun t : ℝ ↦ φ₂ (t + T)) = φ₁ := by
      ext t
      have hmem_iff : t + T ∈ Jp ↔ t ∈ Jm := by
        simp only [Jp, Jm, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      by_cases htJ : t ∈ Jm
      · simp only [φ₁, φ₂, φ, indicator_of_mem htJ, indicator_of_mem (hmem_iff.mpr htJ),
          add_sub_cancel_right]
        rw [show Complex.I * ((n : ℂ) * b) * ((t + T : ℝ) : ℂ) =
              (n : ℂ) * (Complex.I * b * ((t + T : ℝ) : ℂ)) by ring,
          show Complex.I * ((n : ℂ) * b) * (t : ℂ) = (n : ℂ) * (Complex.I * b * (t : ℂ)) by ring,
          Complex.exp_nat_mul, Complex.exp_nat_mul, hper t]; ring
      · simp [φ₁, φ₂, φ, indicator_of_notMem htJ, indicator_of_notMem (mt hmem_iff.mp htJ)]
    rw [hfun, sub_self]

/-! ### 4. Complete Cyclicity Classification, Non-Supercyclicity, and Table 1 -/

private lemma exists_two_linearIndependent_lpIcc {σ : ℝ} (hσ : 0 < σ) :
    ∃ u v : Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ)), LinearIndependent ℂ ![u, v] := by
  let e := MeasureTheory.Lp.nyquistHilbertBasis hσ
  have hinj : Function.Injective (![(0 : ℤ), 1] : Fin 2 → ℤ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hcomp : (e ∘ ![(0 : ℤ), 1]) = ![e 0, e 1] := by ext i; fin_cases i <;> rfl
  exact ⟨e 0, e 1, hcomp ▸ e.orthonormal.linearIndependent.comp (![(0 : ℤ), 1] : Fin 2 → ℤ) hinj⟩

private lemma exists_three_linearIndependent_paleyWienerSpace {σ : ℝ} (hσ : 0 < σ) :
    ∃ u v w : PaleyWienerSpace σ, LinearIndependent ℂ ![u, v, w] := by
  let s : ℤ → PaleyWienerSpace σ := fun n ↦ ((Real.sqrt (Real.pi / σ) : ℝ) : ℂ) •
    PaleyWienerSpace.reproducingKernel hσ.le (((n : ℝ) * (Real.pi / σ) : ℝ) : ℂ)
  have hinj : Function.Injective (![(0 : ℤ), 1, 2] : Fin 3 → ℤ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hli : LinearIndependent ℂ (s ∘ ![(0 : ℤ), 1, 2]) :=
    (PaleyWienerSpace.orthonormal_shannonKernel hσ).linearIndependent.comp
      (![(0 : ℤ), 1, 2] : Fin 3 → ℤ) hinj
  have hcomp : (s ∘ ![(0 : ℤ), 1, 2]) = ![s 0, s 1, s 2] := by ext i; fin_cases i <;> rfl
  exact ⟨s 0, s 1, s 2, hcomp ▸ hli⟩

private lemma im_ne_zero_or_iff_notMem_range_ofReal (P : ℝ → Prop) (b : ℂ) :
    (b.im ≠ 0 ∨ (b.im = 0 ∧ P ‖b‖)) ↔
      (b ∉ Set.range Complex.ofReal ∨ ∃ r : ℝ, b = r ∧ P |r|) := by
  constructor
  · rintro (hbim | ⟨hbim, hP⟩)
    · exact Or.inl fun ⟨r, hr⟩ ↦ hbim (by subst hr; simp)
    · have hb_re : (b.re : ℂ) = b := by apply Complex.ext <;> simp [hbim]
      exact Or.inr ⟨b.re, hb_re.symm, by rwa [← hb_re, Complex.norm_real, Real.norm_eq_abs] at hP⟩
  · rintro (hnot | ⟨r, rfl, hPr⟩)
    · exact Or.inl fun hbim ↦ hnot ⟨b.re, by apply Complex.ext <;> simp [hbim]⟩
    · exact Or.inr ⟨Complex.ofReal_im r, by simpa [Complex.norm_real] using hPr⟩

/-- At $b = 0$, `MeasureTheory.Lp.expMulCLM σ 0` is not cyclic on $L^2[-\sigma, \sigma]$
($\sigma > 0$). -/
theorem not_isCyclic_expMulCLM_zero {σ : ℝ} (hσ : 0 < σ) :
    ¬ Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ 0) := by
  have hid : MeasureTheory.Lp.expMulCLM σ 0 =
      (1 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (-σ) σ))) := by
    rw [MeasureTheory.Lp.expMulCLM_zero, one_smul]
  exact hid ▸ Dynamics.not_isCyclic_smul_one 1 (exists_two_linearIndependent_lpIcc hσ)

/-- Parameter characterization of cyclicity for `MeasureTheory.Lp.expMulCLM σ b` ($\sigma > 0$). -/
theorem isCyclic_expMulCLM_iff_regime {σ : ℝ} (hσ : 0 < σ) (b : ℂ) :
    Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ b) ↔
      b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ) := by
  have hequiv : Dynamics.IsCyclic (compOp hσ.le one_ne_zero (by norm_num) b) ↔
      Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ b) :=
    Dynamics.isCyclic_iff_of_linearIsometryEquiv (e := PaleyWienerSpace.paleyWienerFourier hσ.le)
      (fun f ↦ by rw [paleyWienerFourier_compOp_apply, fourierCompOp_one_eq_expMulCLM])
  constructor
  · intro hcyc
    by_cases hbim : b.im ≠ 0
    · exact Or.inl hbim
    push Not at hbim
    refine Or.inr ⟨hbim, ?_, ?_⟩
    · by_contra hb0
      exact not_isCyclic_expMulCLM_zero hσ (norm_le_zero_iff.mp (le_of_not_gt hb0) ▸ hcyc)
    · by_contra hb_gt
      exact not_isCyclic_expMulCLM_of_im_eq_zero_of_norm_gt hσ hbim (lt_of_not_ge hb_gt) hcyc
  · rintro (hbim | ⟨hbim, hb0, hble⟩)
    · exact hequiv.mp (isCyclic_compOp_one_of_im_ne_zero_or_norm_lt hσ (Or.inl hbim))
    · exact (lt_or_eq_of_le hble).elim
        (fun hblt ↦ hequiv.mp (isCyclic_compOp_one_of_im_ne_zero_or_norm_lt hσ
          (Or.inr ⟨hbim, hb0, hblt⟩)))
        (isCyclic_expMulCLM_of_im_eq_zero_of_norm_eq hσ hbim)

/-- Spectral characterization of cyclicity for `MeasureTheory.Lp.expMulCLM σ b` ($\sigma > 0$). -/
theorem isCyclic_expMulCLM_iff {σ : ℝ} (hσ : 0 < σ) (b : ℂ) :
    Dynamics.IsCyclic (MeasureTheory.Lp.expMulCLM σ b) ↔ IsAeInjExpIcc σ b := by
  rw [isCyclic_expMulCLM_iff_regime hσ, isAeInjExpIcc_iff_regime hσ]

/-- Reflection composition operators ($\phi(z) = -z + b$) are never cyclic when $\sigma > 0$. -/
theorem not_isCyclic_compOp_neg_one {σ : ℝ} (hσ : 0 < σ) (b : ℂ) :
    ¬ Dynamics.IsCyclic (compOp hσ.le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) b) :=
  Dynamics.not_isCyclic_of_sq_eq_one (compOp_neg_one_sq hσ.le b)
    (exists_three_linearIndependent_paleyWienerSpace hσ)

/-- Cyclicity characterization for translation composition operators $C_{z+b}$ ($\sigma > 0$). -/
theorem isCyclic_compOp_one_iff {σ : ℝ} (hσ : 0 < σ) (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le one_ne_zero (by norm_num) b) ↔
      b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ) := by
  rw [Dynamics.isCyclic_iff_of_linearIsometryEquiv (e := PaleyWienerSpace.paleyWienerFourier hσ.le)
      (fun f ↦ by rw [paleyWienerFourier_compOp_apply, fourierCompOp_one_eq_expMulCLM]),
    isCyclic_expMulCLM_iff_regime hσ]

/-- Complete parameter characterization of cyclicity for $C_\phi$ on $B^2_\sigma$ ($\sigma > 0$). -/
theorem isCyclic_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le ha0 ha1 b) ↔
      a = 1 ∧ (b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ)) := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · exact ⟨fun h ↦ (not_isCyclic_compOp_of_abs_lt_one hσ ha0 ha_lt b h).elim,
      by rintro ⟨rfl, _⟩; norm_num at ha_lt⟩
  · rcases abs_eq zero_le_one |>.mp ha_eq with rfl | rfl
    · simp only [true_and]; exact isCyclic_compOp_one_iff hσ b
    · exact ⟨fun h ↦ (not_isCyclic_compOp_neg_one hσ b h).elim, by rintro ⟨h1, _⟩; norm_num at h1⟩

/-- Set-membership formulation of the cyclicity characterization for $C_\phi$ ($\sigma > 0$). -/
theorem isCyclic_compOp_iff' {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le ha0 ha1 b) ↔
      a = 1 ∧ (b ∉ Set.range Complex.ofReal ∨
        ∃ r : ℝ, b = r ∧ 0 < |r| ∧ |r| ≤ Real.pi / σ) := by
  rw [isCyclic_compOp_iff hσ ha0 ha1 b]
  exact and_congr_right' (im_ne_zero_or_iff_notMem_range_ofReal (fun x ↦ 0 < x ∧ x ≤ Real.pi / σ) b)

/-- No bounded composition operator $C_\phi$ is supercyclic on $B^2_\sigma$ ($\sigma > 0$). -/
theorem not_isSupercyclic_compOp {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) : ¬ Dynamics.IsSupercyclic (compOp hσ.le ha0 ha1 b) := by
  by_cases ha : a = 1
  · subst ha
    have : IsStarNormal (compOp hσ.le ha0 ha1 b) :=
      (isStarNormal_compOp_iff hσ ha0 ha1 b).mpr (Or.inl rfl)
    exact Dynamics.IsStarNormal.not_isSupercyclic_of_exists_orthonormal_pair
      (PaleyWienerSpace.exists_two_orthonormal_paleyWienerSpace hσ)
  · exact fun hsup ↦ ha ((isCyclic_compOp_iff hσ ha0 ha1 b).mp hsup.isCyclic).1

/-- Cyclicity characterization for the Hilbert-space adjoint $C_\phi^\dagger$ ($\sigma > 0$). -/
theorem isCyclic_adjoint_compOp_iff {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1)
    (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le ha0 ha1 b).adjoint ↔
      |a| < 1 ∨ Dynamics.IsCyclic (compOp hσ.le ha0 ha1 b) := by
  rcases lt_or_eq_of_le ha1 with ha_lt | ha_eq
  · exact ⟨fun _ ↦ Or.inl ha_lt, fun _ ↦ isCyclic_adjoint_compOp_of_abs_lt_one hσ ha0 ha_lt b⟩
  · simp only [show ¬ |a| < 1 by rw [ha_eq]; exact lt_irrefl 1, false_or]
    exact (isComplexSymmetric_compOp_of_abs_eq_one hσ.le ha0 ha1 ha_eq b).isCyclic_iff_adjoint.symm

/-- Explicit parameter characterization of cyclicity for $C_\phi^\dagger$ ($\sigma > 0$). -/
theorem isCyclic_adjoint_compOp_iff_regime {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    Dynamics.IsCyclic (compOp hσ.le ha0 ha1 b).adjoint ↔
      |a| < 1 ∨ (a = 1 ∧ (b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ))) := by
  rw [isCyclic_adjoint_compOp_iff hσ ha0 ha1 b, isCyclic_compOp_iff hσ ha0 ha1 b]

/-- Bundled statement of cyclicity of $C_\phi$, non-supercyclicity of $C_\phi$, and cyclicity of
$C_\phi^\dagger$ on $B^2_\sigma$ ($\sigma > 0$). -/
theorem thm_cyclic {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    let C := compOp hσ.le ha0 ha1 b
    (Dynamics.IsCyclic C ↔
        a = 1 ∧ (b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ))) ∧
      ¬ Dynamics.IsSupercyclic C ∧
      (Dynamics.IsCyclic C.adjoint ↔ |a| < 1 ∨ Dynamics.IsCyclic C) :=
  ⟨isCyclic_compOp_iff hσ ha0 ha1 b, not_isSupercyclic_compOp hσ ha0 ha1 b,
    isCyclic_adjoint_compOp_iff hσ ha0 ha1 b⟩

/-- Complete two-way characterization of reproducing-kernel cyclicity for $C_{z+b}$ across all
$b, w \in \mathbb{C}$ ($\sigma > 0$). -/
theorem isCyclicVector_compOp_one_reproducingKernel_iff {σ : ℝ} (hσ : 0 < σ) (b w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
        (PaleyWienerSpace.reproducingKernel hσ.le w) ↔
      b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ < Real.pi / σ) := by
  refine ⟨fun hk ↦ ?_, fun hb ↦ thm_cyclic_vector_part1 hσ hb w⟩
  rcases (isCyclic_compOp_one_iff hσ b).mp ⟨_, hk⟩ with hbim | ⟨hbim, hb0, hble⟩
  · exact Or.inl hbim
  · exact Or.inr ⟨hbim, hb0, lt_of_le_of_ne hble fun hbeq ↦
      not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq hσ hbim hbeq w hk⟩

/-- Set-membership formulation of the global reproducing-kernel cyclicity equivalence across all
$b, w \in \mathbb{C}$ ($\sigma > 0$). -/
theorem isCyclicVector_compOp_one_reproducingKernel_iff' {σ : ℝ} (hσ : 0 < σ) (b w : ℂ) :
    Dynamics.IsCyclicVector (compOp hσ.le one_ne_zero (by norm_num) b)
        (PaleyWienerSpace.reproducingKernel hσ.le w) ↔
      b ∉ Set.range Complex.ofReal ∨ ∃ r : ℝ, b = r ∧ 0 < |r| ∧ |r| < Real.pi / σ := by
  rw [isCyclicVector_compOp_one_reproducingKernel_iff hσ b w]
  exact im_ne_zero_or_iff_notMem_range_ofReal (fun x ↦ 0 < x ∧ x < Real.pi / σ) b

/-- Complete five-property classification of bounded composition operators $C_\phi$ on $B^2_\sigma$
($\sigma > 0$). -/
theorem table_one_summary {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≤ 1) (b : ℂ) :
    let C := compOp hσ.le ha0 ha1 b
    (Dynamics.IsCyclic C ↔
        a = 1 ∧ (b.im ≠ 0 ∨ (b.im = 0 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Real.pi / σ))) ∧
      (Dynamics.IsCyclic C.adjoint ↔ |a| < 1 ∨ Dynamics.IsCyclic C) ∧
      ¬ Dynamics.IsSupercyclic C ∧
      (HilbertConjugation.IsComplexSymmetric C ↔ a = 1 ∨ a = -1) ∧
      (IsStarNormal C ↔ a = 1 ∨ (a = -1 ∧ b.im = 0)) :=
  ⟨isCyclic_compOp_iff hσ ha0 ha1 b, isCyclic_adjoint_compOp_iff hσ ha0 ha1 b,
    not_isSupercyclic_compOp hσ ha0 ha1 b, isComplexSymmetric_compOp_iff hσ ha0 ha1 b,
    isStarNormal_compOp_iff hσ ha0 ha1 b⟩

/-- On $B^2_\pi$ at the critical real Nyquist shift $\phi(z) = z + 1$, $C_{z+1}$ is cyclic yet no
reproducing kernel $k_w$ ($w \in \mathbb{C}$) is a cyclic vector. -/
theorem nyquist_critical_cyclic_without_cyclic_reproducingKernel_pi :
    Dynamics.IsCyclic (compOp Real.pi_pos.le one_ne_zero (by norm_num) (1 : ℂ)) ∧
      ∀ w : ℂ, ¬ Dynamics.IsCyclicVector
        (compOp Real.pi_pos.le one_ne_zero (by norm_num) (1 : ℂ))
        (PaleyWienerSpace.reproducingKernel Real.pi_pos.le w) := by
  have h1 : ‖(1 : ℂ)‖ = Real.pi / Real.pi := by rw [norm_one, div_self Real.pi_ne_zero]
  exact ⟨(isCyclic_compOp_one_iff Real.pi_pos 1).mpr (Or.inr ⟨Complex.one_im, by norm_num, h1.le⟩),
    not_isCyclicVector_compOp_one_reproducingKernel_of_im_eq_zero_of_norm_eq
      Real.pi_pos Complex.one_im h1⟩

/-- Concrete regime-separating witnesses on $B^2_\pi$ across contractions, reflections, and
supercritical translations. -/
theorem table_one_regime_witnesses_pi :
    let C_half := compOp Real.pi_pos.le (by norm_num : (1 / 2 : ℝ) ≠ 0) (by norm_num) 0
    let C_refl_I := compOp Real.pi_pos.le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) Complex.I
    let C_refl_1 := compOp Real.pi_pos.le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num) 1
    let C_shift_2 := compOp Real.pi_pos.le one_ne_zero (by norm_num) (2 : ℂ)
    (¬ Dynamics.IsCyclic C_half ∧ Dynamics.IsCyclic C_half.adjoint ∧
        ¬ HilbertConjugation.IsComplexSymmetric C_half) ∧
      (¬ Dynamics.IsCyclic C_refl_I ∧ ¬ Dynamics.IsCyclic C_refl_I.adjoint ∧
        HilbertConjugation.IsComplexSymmetric C_refl_I ∧ ¬ IsStarNormal C_refl_I) ∧
      (¬ Dynamics.IsCyclic C_refl_1 ∧ HilbertConjugation.IsComplexSymmetric C_refl_1 ∧
        IsStarNormal C_refl_1) ∧
      (¬ Dynamics.IsCyclic C_shift_2 ∧ ¬ Dynamics.IsCyclic C_shift_2.adjoint ∧
        IsStarNormal C_shift_2) := by
  refine ⟨⟨not_isCyclic_compOp_of_abs_lt_one Real.pi_pos (by norm_num) (by norm_num) 0,
      isCyclic_adjoint_compOp_of_abs_lt_one Real.pi_pos (by norm_num) (by norm_num) 0,
      not_isComplexSymmetric_compOp_of_abs_lt_one Real.pi_pos (by norm_num) (by norm_num) 0⟩,
    ?_, ⟨not_isCyclic_compOp_neg_one Real.pi_pos 1,
      (isComplexSymmetric_compOp_iff Real.pi_pos _ _ 1).mpr (Or.inr rfl),
      (isStarNormal_compOp_iff Real.pi_pos _ _ 1).mpr (Or.inr ⟨rfl, Complex.one_im⟩)⟩, ?_⟩
  · have hnc := not_isCyclic_compOp_neg_one Real.pi_pos Complex.I
    have hcs_nn := isComplexSymmetric_and_not_isStarNormal_compOp_neg_one_I Real.pi_pos
    refine ⟨hnc, ?_, hcs_nn.1, hcs_nn.2⟩
    rw [isCyclic_adjoint_compOp_iff Real.pi_pos]; push Not; exact ⟨by norm_num, hnc⟩
  · have hnc : ¬ Dynamics.IsCyclic (compOp Real.pi_pos.le one_ne_zero (by norm_num) (2 : ℂ)) := by
      rw [isCyclic_compOp_one_iff Real.pi_pos]; push Not
      refine ⟨by simp, fun _ _ ↦ ?_⟩
      rw [Complex.norm_ofNat, div_self Real.pi_ne_zero]; norm_num
    refine ⟨hnc, ?_, (isStarNormal_compOp_iff Real.pi_pos _ _ 2).mpr (Or.inl rfl)⟩
    rw [isCyclic_adjoint_compOp_iff Real.pi_pos]; push Not; exact ⟨by norm_num, hnc⟩

end Papers.arxiv_2411_01339
