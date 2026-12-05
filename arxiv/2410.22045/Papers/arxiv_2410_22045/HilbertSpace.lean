module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tseganesh Getachew Gebrehana and Hunduma Legesse
Geleta, "Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc", arXiv:2410.22045
(v1), https://arxiv.org/abs/2410.22045v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2410_22045/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2410_22045.Defs

/-!
# Harmonic Hardy Space $H_h^2(\mathbb{D})$: Norm, Inner Product, and Hilbert Structure

This module formalizes Section 2 of Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta,
*"Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc"* (`arXiv:2410.22045v1`),
proving that the series norm on $H_h^2(\mathbb{D})$ is a genuine norm induced by a Hermitian inner
product, establishing the complex-linear isometric equivalence with $\ell^2(\mathbb{N},
\mathbb{C})$, endowing $H_h^2(\mathbb{D})$ with complete Hilbert space and reproducing kernel
Hilbert space (`RKHS`) structures, and providing canonical elements and orthogonal component
projections.

## Main declarations

* `Papers.arxiv_2410_22045.HarmonicHardySpace.instNorm`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.norm_eq_sqrt_tsum`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.norm_sq_eq_tsum`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.isNorm_harmonicHardySpace`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.instNormedAddCommGroup`: series norm and normed
  vector space axioms on $H_h^2(\mathbb{D})$.
* `Papers.arxiv_2410_22045.HarmonicHardySpace.summable_inner_term`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.instInner`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.inner_eq_tsum`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.instInnerProductSpace`: Hermitian inner product
  (conjugate-linear in the first slot and complex-linear in the second slot, matching Mathlib's
  `InnerProductSpace ℂ` convention).
* `Papers.arxiv_2410_22045.HarmonicHardySpace.equivLp`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.instCompleteSpace`,
  `Papers.arxiv_2410_22045.HarmonicHardySpace.instRKHS`: isometric isomorphism
  `HarmonicHardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`, completeness, and `RKHS` structure.
* `Papers.arxiv_2410_22045.HarmonicHardySpace.const`, `monomial`, `antiMonomial`,
  `analyticComponent`, `antiAnalyticComponent`, `tsum_norm_analyticCoeff_mul_pow_le`,
  `tsum_norm_antiAnalyticCoeff_mul_pow_le`: canonical basis elements, orthogonal projections, and
  Cauchy–Schwarz coefficient bounds.

## Source correspondence

Corresponds to `arXiv:2410.22045v1`, Section 2 (`main.tex`, lines 106–153):

* Section 2, first theorem (`main.tex`, lines 106–137, proof that
  $\|f\|_{H_h^2} = (\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2))^{1/2}$ is a norm):
  `HarmonicHardySpace.isNorm_harmonicHardySpace`, `HarmonicHardySpace.norm_eq_sqrt_tsum`,
  `HarmonicHardySpace.norm_sq_eq_tsum`, `HarmonicHardySpace.instNormedAddCommGroup`.
* Section 2, inner product (`main.tex`, lines 138–143):
  `HarmonicHardySpace.summable_inner_term`, `HarmonicHardySpace.inner_eq_tsum`,
  `HarmonicHardySpace.instInnerProductSpace`.
* Section 2, second theorem (`main.tex`, lines 145–152, isometric isomorphism with $\ell^2$ and
  completeness as a Hilbert space):
  `HarmonicHardySpace.equivLp`, `HarmonicHardySpace.inner_equivLp`,
  `HarmonicHardySpace.instCompleteSpace`, `HarmonicHardySpace.instRKHS`.

## Formalization Notes

* **Index shift and conjugation in the $\ell^2$ isomorphism (`main.tex`, lines 150–151)**:
  The proof of the second theorem in Section 2 defines $c_{2n} = a_n$ ($n \ge 0$) and
  $c_{2n-1} = b_{n-1}$ ($n \ge 1$). Under the canonical normalization $b_0 = 0$, the free
  anti-analytic coefficients are $(b_{n+1})_{n \ge 0}$, and because pointwise complex scalar
  multiplication acts on anti-analytic coefficients by $(\alpha \cdot f) \mapsto \overline{\alpha}
  b_n$, complex-linearity and inner-product preservation require $c_{2n} = a_n$ and
  $c_{2n+1} = \overline{b_{n+1}}$ (`HarmonicHardySpace.equivLp`).
-/

public section

namespace Papers.arxiv_2410_22045

open Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate ENNReal Topology

/-! ### Private `lp 2` and Cauchy–Schwarz helpers -/

private lemma memℓp_two_iff_summable_sq {x : ℕ → ℂ} :
    Memℓp x 2 ↔ Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  simp

private lemma lp_two_norm_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by simp) x

private lemma lp_two_norm_eq_sqrt (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ = Real.sqrt (∑' n : ℕ, ‖x n‖ ^ 2) := by
  rw [← lp_two_norm_sq, Real.sqrt_sq (norm_nonneg x)]

private lemma summable_norm_mul_pow_and_le_of_summable_sq {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) ∧
      (∑' n : ℕ, ‖c n * z ^ n‖) ≤
        Real.sqrt (∑' n : ℕ, ‖c n‖ ^ 2) / Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hz2_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hz_geom : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg ‖z‖) hz2_lt
  have hz_sq : Summable (fun n : ℕ ↦ ‖z ^ n‖ ^ 2) :=
    hz_geom.congr fun n ↦ by rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
  let fc : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, memℓp_two_iff_summable_sq.mpr hc⟩
  let fz : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n : ℕ ↦ z ^ n, memℓp_two_iff_summable_sq.mpr hz_sq⟩
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal :=
    Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨hsum_mul, hle_mul⟩ := lp.tsum_mul_le_mul_norm hpq fc fz
  have hcongr : (fun n : ℕ ↦ ‖c n * z ^ n‖) = fun n : ℕ ↦ ‖fc n‖ * ‖fz n‖ :=
    funext fun n ↦ norm_mul (c n) (z ^ n)
  refine ⟨hcongr ▸ hsum_mul, ?_⟩
  rw [hcongr]
  have hfz_norm : ‖fz‖ = 1 / Real.sqrt (1 - ‖z‖ ^ 2) := by
    rw [lp_two_norm_eq_sqrt]
    have heq : (fun n : ℕ ↦ ‖fz n‖ ^ 2) = fun n : ℕ ↦ (‖z‖ ^ 2) ^ n := funext fun n ↦ by
      change ‖z ^ n‖ ^ 2 = (‖z‖ ^ 2) ^ n
      rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    rw [heq, tsum_geometric_of_lt_one (sq_nonneg ‖z‖) hz2_lt, Real.sqrt_inv, one_div]
  calc
    (∑' n : ℕ, ‖fc n‖ * ‖fz n‖) ≤ ‖fc‖ * ‖fz‖ := hle_mul
    _ = Real.sqrt (∑' n : ℕ, ‖c n‖ ^ 2) * (1 / Real.sqrt (1 - ‖z‖ ^ 2)) := by
          rw [lp_two_norm_eq_sqrt fc, hfz_norm]
    _ = Real.sqrt (∑' n : ℕ, ‖c n‖ ^ 2) / Real.sqrt (1 - ‖z‖ ^ 2) := mul_one_div _ _

private lemma summable_mul_of_summable_sq (u v : ℕ → ℂ)
    (hu : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) (hv : Summable (fun n : ℕ ↦ ‖v n‖ ^ 2)) :
    Summable (fun n : ℕ ↦ u n * v n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (‖u n‖ ^ 2 + ‖v n‖ ^ 2) / 2)
    ((hu.add hv).div_const 2) fun n ↦ ?_
  rw [norm_mul]
  linarith [sq_nonneg (‖u n‖ - ‖v n‖)]

namespace HarmonicHardySpace

/-! ### Linear bijection with `lp 2`, series norm, and inner product -/

private noncomputable def toLpSeq (f : HarmonicHardySpace) : ℕ → ℂ :=
  fun k ↦ if k % 2 = 0 then f.analyticCoeff (k / 2) else conj (f.antiAnalyticCoeff (k / 2 + 1))

private lemma toLpSeq_even (f : HarmonicHardySpace) (n : ℕ) :
    toLpSeq f (2 * n) = f.analyticCoeff n := by simp [toLpSeq]

private lemma toLpSeq_odd (f : HarmonicHardySpace) (n : ℕ) :
    toLpSeq f (2 * n + 1) = conj (f.antiAnalyticCoeff (n + 1)) := by
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [toLpSeq, hmod, hdiv]

private lemma memℓp_toLpSeq (f : HarmonicHardySpace) : Memℓp (toLpSeq f) 2 := by
  rw [memℓp_two_iff_summable_sq]
  refine Summable.even_add_odd ?_ ?_
  · simpa only [toLpSeq_even] using f.summable_analyticCoeff_sq
  · simpa only [toLpSeq_odd, Complex.norm_conj] using
      (summable_nat_add_iff 1).mpr f.summable_antiAnalyticCoeff_sq

private lemma tsum_toLpSeq_norm_sq (f : HarmonicHardySpace) :
    (∑' k : ℕ, ‖toLpSeq f k‖ ^ 2) =
      ∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) := by
  have he : Summable (fun n : ℕ ↦ ‖toLpSeq f (2 * n)‖ ^ 2) := by
    simpa only [toLpSeq_even] using f.summable_analyticCoeff_sq
  have ho : Summable (fun n : ℕ ↦ ‖toLpSeq f (2 * n + 1)‖ ^ 2) := by
    simpa only [toLpSeq_odd, Complex.norm_conj] using
      (summable_nat_add_iff 1).mpr f.summable_antiAnalyticCoeff_sq
  rw [← tsum_even_add_odd he ho]
  have he_eq : (∑' n : ℕ, ‖toLpSeq f (2 * n)‖ ^ 2) = ∑' n : ℕ, ‖f.analyticCoeff n‖ ^ 2 := by
    simp only [toLpSeq_even]
  have ho_eq : (∑' n : ℕ, ‖toLpSeq f (2 * n + 1)‖ ^ 2) =
      ∑' n : ℕ, ‖f.antiAnalyticCoeff n‖ ^ 2 := by
    simp only [toLpSeq_odd, Complex.norm_conj]
    rw [f.summable_antiAnalyticCoeff_sq.tsum_eq_zero_add, f.antiAnalyticCoeff_zero, norm_zero,
      zero_pow two_ne_zero, zero_add]
  rw [he_eq, ho_eq, ← f.summable_analyticCoeff_sq.tsum_add f.summable_antiAnalyticCoeff_sq]

private noncomputable def toLpLinearMap : HarmonicHardySpace →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨toLpSeq f, memℓp_toLpSeq f⟩
  map_add' f g := by
    ext k; change toLpSeq (f + g) k = toLpSeq f k + toLpSeq g k
    by_cases hk : k % 2 = 0 <;> simp [toLpSeq, hk]
  map_smul' c f := by
    ext k; change toLpSeq (c • f) k = c * toLpSeq f k
    by_cases hk : k % 2 = 0 <;> simp [toLpSeq, hk]

@[simp]
private lemma toLpLinearMap_apply (f : HarmonicHardySpace) (k : ℕ) :
    toLpLinearMap f k = toLpSeq f k := rfl

/-- Series norm $\|f\|_{H_h^2} = \left(\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2)\right)^{1/2}$ on
`HarmonicHardySpace`. -/
noncomputable instance instNorm : Norm HarmonicHardySpace where
  norm f := Real.sqrt (∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2))

/-- Explicit series formula for the norm on `HarmonicHardySpace`. -/
theorem norm_eq_sqrt_tsum (f : HarmonicHardySpace) :
    ‖f‖ = Real.sqrt (∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2)) := by rfl

private lemma norm_toLpLinearMap (f : HarmonicHardySpace) : ‖toLpLinearMap f‖ = ‖f‖ := by
  rw [lp_two_norm_eq_sqrt, norm_eq_sqrt_tsum]; congr 1; exact tsum_toLpSeq_norm_sq f

/-- Squared-norm identity `‖f‖^2 = ∑' n, (‖f.analyticCoeff n‖^2 + ‖f.antiAnalyticCoeff n‖^2)`. -/
theorem norm_sq_eq_tsum (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, (‖f.analyticCoeff n‖ ^ 2 + ‖f.antiAnalyticCoeff n‖ ^ 2) := by
  rw [norm_eq_sqrt_tsum, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]

/-- Squared-norm splitting isolating `‖f.analyticCoeff 0‖^2` and positive indices `n + 1`. -/
theorem norm_sq_eq_analyticCoeff_zero_add_tsum_succ (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ‖f.analyticCoeff 0‖ ^ 2 +
      ∑' n : ℕ, (‖f.analyticCoeff (n + 1)‖ ^ 2 + ‖f.antiAnalyticCoeff (n + 1)‖ ^ 2) := by
  rw [norm_sq_eq_tsum, f.summable_coeff_norm_sq.tsum_eq_zero_add, f.antiAnalyticCoeff_zero,
    norm_zero, zero_pow two_ne_zero, add_zero]

/-- The series functional `f ↦ √(∑' n, (‖a_n‖^2 + ‖b_n‖^2))` satisfies all normed vector space
axioms (`NormedSpace.Core ℂ HarmonicHardySpace`). -/
theorem isNorm_harmonicHardySpace : NormedSpace.Core ℂ HarmonicHardySpace where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul c f := by rw [← norm_toLpLinearMap, map_smul, norm_smul, norm_toLpLinearMap]
  norm_triangle f g := by
    rw [← norm_toLpLinearMap (f + g), map_add, ← norm_toLpLinearMap f, ← norm_toLpLinearMap g]
    exact norm_add_le (toLpLinearMap f) (toLpLinearMap g)
  norm_eq_zero_iff f := by
    rw [← norm_toLpLinearMap, norm_eq_zero]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ map_zero toLpLinearMap⟩
    have ha : ∀ n : ℕ, f.analyticCoeff n = 0 := fun n ↦ by
      simpa [toLpSeq_even] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (2 * n)) h0
    have hb : ∀ n : ℕ, f.antiAnalyticCoeff n = 0 := fun n ↦ by
      cases n with
      | zero => exact f.antiAnalyticCoeff_zero
      | succ m =>
        have hc : conj (f.antiAnalyticCoeff (m + 1)) = 0 := by
          simpa [toLpSeq_odd] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (2 * m + 1)) h0
        simpa using congrArg conj hc
    ext z
    have hdisk : f.diskFunction z = 0 := by
      rw [diskFunction_eq_add_conj, analyticPart_eq_tsum, antiAnalyticPart_eq_tsum]
      simp [ha, hb]
    rw [toFun_zero, Pi.zero_apply]
    exact (f.diskFunction_eq_toFun z).symm.trans hdisk

/-- `NormedAddCommGroup` structure on `HarmonicHardySpace` induced by the series norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup HarmonicHardySpace :=
  NormedAddCommGroup.ofCore isNorm_harmonicHardySpace

/-- Summability of the inner-product coefficient series for any `F, f : HarmonicHardySpace`. -/
theorem summable_inner_term (F f : HarmonicHardySpace) :
    Summable (fun n : ℕ ↦
      f.analyticCoeff n * conj (F.analyticCoeff n) +
        conj (f.antiAnalyticCoeff n) * F.antiAnalyticCoeff n) := by
  have hF_an : Summable (fun n : ℕ ↦ ‖conj (F.analyticCoeff n)‖ ^ 2) := by
    simpa only [Complex.norm_conj] using F.summable_analyticCoeff_sq
  have hf_anti : Summable (fun n : ℕ ↦ ‖conj (f.antiAnalyticCoeff n)‖ ^ 2) := by
    simpa only [Complex.norm_conj] using f.summable_antiAnalyticCoeff_sq
  exact (summable_mul_of_summable_sq f.analyticCoeff (fun n ↦ conj (F.analyticCoeff n))
    f.summable_analyticCoeff_sq hF_an).add
    (summable_mul_of_summable_sq (fun n ↦ conj (f.antiAnalyticCoeff n)) F.antiAnalyticCoeff
      hf_anti F.summable_antiAnalyticCoeff_sq)

/-- Hermitian inner product on `HarmonicHardySpace` (conjugate-linear in the first slot and
complex-linear in the second slot, so `⟪F, f⟫_ℂ` matches the sesquilinear sum
$\sum_{n=0}^\infty (a_n \overline{A_n} + \overline{b_n} B_n)$). -/
noncomputable instance instInner : Inner ℂ HarmonicHardySpace where
  inner F f :=
    ∑' n : ℕ,
      (f.analyticCoeff n * conj (F.analyticCoeff n) +
        conj (f.antiAnalyticCoeff n) * F.antiAnalyticCoeff n)

/-- Series formula for the complex inner product on `HarmonicHardySpace`. -/
theorem inner_eq_tsum (F f : HarmonicHardySpace) :
    ⟪F, f⟫_ℂ =
      ∑' n : ℕ,
        (f.analyticCoeff n * conj (F.analyticCoeff n) +
          conj (f.antiAnalyticCoeff n) * F.antiAnalyticCoeff n) := by rfl

private lemma inner_toLpLinearMap (F f : HarmonicHardySpace) :
    ⟪toLpLinearMap F, toLpLinearMap f⟫_ℂ = ⟪F, f⟫_ℂ := by
  rw [lp.inner_eq_tsum, inner_eq_tsum]
  have hF_an : Summable (fun n : ℕ ↦ ‖conj (F.analyticCoeff n)‖ ^ 2) := by
    simpa only [Complex.norm_conj] using F.summable_analyticCoeff_sq
  have hf_anti : Summable (fun n : ℕ ↦ ‖conj (f.antiAnalyticCoeff n)‖ ^ 2) := by
    simpa only [Complex.norm_conj] using f.summable_antiAnalyticCoeff_sq
  have ha_sum := summable_mul_of_summable_sq f.analyticCoeff
    (fun n ↦ conj (F.analyticCoeff n)) f.summable_analyticCoeff_sq hF_an
  have hb_sum := summable_mul_of_summable_sq
    (fun n ↦ conj (f.antiAnalyticCoeff n)) F.antiAnalyticCoeff
    hf_anti F.summable_antiAnalyticCoeff_sq
  have he_eq : ∀ n : ℕ,
      ⟪toLpLinearMap F (2 * n), toLpLinearMap f (2 * n)⟫_ℂ =
        f.analyticCoeff n * conj (F.analyticCoeff n) := fun n ↦ by
    rw [toLpLinearMap_apply, toLpLinearMap_apply, toLpSeq_even, toLpSeq_even, RCLike.inner_apply]
  have ho_eq : ∀ n : ℕ,
      ⟪toLpLinearMap F (2 * n + 1), toLpLinearMap f (2 * n + 1)⟫_ℂ =
        conj (f.antiAnalyticCoeff (n + 1)) * F.antiAnalyticCoeff (n + 1) := fun n ↦ by
    rw [toLpLinearMap_apply, toLpLinearMap_apply, toLpSeq_odd, toLpSeq_odd, RCLike.inner_apply,
      Complex.conj_conj]
  have he_sum : Summable (fun n : ℕ ↦ ⟪toLpLinearMap F (2 * n), toLpLinearMap f (2 * n)⟫_ℂ) :=
    ha_sum.congr fun n ↦ (he_eq n).symm
  have ho_sum :
      Summable (fun n : ℕ ↦ ⟪toLpLinearMap F (2 * n + 1), toLpLinearMap f (2 * n + 1)⟫_ℂ) :=
    ((summable_nat_add_iff 1).mpr hb_sum).congr fun n ↦ (ho_eq n).symm
  rw [← tsum_even_add_odd (f := fun k : ℕ ↦ ⟪toLpLinearMap F k, toLpLinearMap f k⟫_ℂ)
    he_sum ho_sum, tsum_congr he_eq, tsum_congr ho_eq]
  have hb_zero : (∑' n : ℕ, conj (f.antiAnalyticCoeff n) * F.antiAnalyticCoeff n) =
      ∑' n : ℕ, conj (f.antiAnalyticCoeff (n + 1)) * F.antiAnalyticCoeff (n + 1) := by
    rw [hb_sum.tsum_eq_zero_add, f.antiAnalyticCoeff_zero, map_zero, zero_mul, zero_add]
  rw [← hb_zero, ← ha_sum.tsum_add hb_sum]

/-- `InnerProductSpace ℂ` structure on `HarmonicHardySpace`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ HarmonicHardySpace :=
  { NormedSpace.ofCore isNorm_harmonicHardySpace with
    norm_sq_eq_re_inner := fun f ↦ by
      rw [← norm_toLpLinearMap, ← inner_toLpLinearMap, norm_sq_eq_re_inner (𝕜 := ℂ)]
    conj_inner_symm := fun F f ↦ by
      rw [← inner_toLpLinearMap, ← inner_toLpLinearMap, inner_conj_symm]
    add_left := fun F₁ F₂ f ↦ by
      rw [← inner_toLpLinearMap, map_add, inner_add_left, inner_toLpLinearMap, inner_toLpLinearMap]
    smul_left := fun F f c ↦ by
      rw [← inner_toLpLinearMap, map_smul, inner_smul_left, inner_toLpLinearMap] }

/-! ### Isometric isomorphism with `ℓ²(ℕ, ℂ)`, Hilbert completeness, and `RKHS` -/

private noncomputable def fromLp (c : lp (fun _ : ℕ ↦ ℂ) 2) : HarmonicHardySpace :=
  let a : ℕ → ℂ := fun n ↦ c (2 * n)
  let b : ℕ → ℂ := fun n ↦ Nat.casesOn n 0 fun m ↦ conj (c (2 * m + 1))
  ofCoeffs a b rfl <| by
    have hc : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2) := memℓp_two_iff_summable_sq.mp (lp.memℓp c)
    have ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2) :=
      hc.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hb_succ : Summable (fun m : ℕ ↦ ‖b (m + 1)‖ ^ 2) :=
      (hc.comp_injective
        ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))).congr
        fun m ↦ by simp [b]
    exact ha.add ((summable_nat_add_iff 1).mp hb_succ)

private lemma left_inv_fromLp_toLp (f : HarmonicHardySpace) : fromLp (toLpLinearMap f) = f := by
  have ha : (fromLp (toLpLinearMap f)).analyticCoeff = f.analyticCoeff := by
    ext n; simp [fromLp, toLpSeq_even]
  have hb : (fromLp (toLpLinearMap f)).antiAnalyticCoeff = f.antiAnalyticCoeff := by
    ext n; cases n with
    | zero => simp [fromLp]
    | succ m => simp [fromLp, toLpSeq_odd]
  ext z
  rw [← (fromLp (toLpLinearMap f)).diskFunction_eq_toFun z, ← f.diskFunction_eq_toFun z,
    diskFunction_eq_add_conj, diskFunction_eq_add_conj, analyticPart_eq_tsum, analyticPart_eq_tsum,
    antiAnalyticPart_eq_tsum, antiAnalyticPart_eq_tsum, ha, hb]

private lemma right_inv_toLp_fromLp (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    toLpLinearMap (fromLp c) = c := by
  ext k; rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [toLpLinearMap_apply, toLpSeq_even]; simp [fromLp]
  · rw [toLpLinearMap_apply, toLpSeq_odd]; simp [fromLp]

/-- Complex-linear isometric isomorphism `HarmonicHardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` sending
`f` to the interleaved coefficient sequence `2n ↦ a_n`, `2n + 1 ↦ conj (b_{n + 1})`. -/
noncomputable def equivLp : HarmonicHardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toLinearEquiv :=
    { toLpLinearMap with
      invFun := fromLp
      left_inv := left_inv_fromLp_toLp
      right_inv := right_inv_toLp_fromLp }
  norm_map' := norm_toLpLinearMap

/-- Even-index evaluation of `equivLp`: `equivLp f (2 * n) = f.analyticCoeff n`. -/
@[simp, grind =]
theorem equivLp_apply_even (f : HarmonicHardySpace) (n : ℕ) :
    equivLp f (2 * n) = f.analyticCoeff n := toLpSeq_even f n

/-- Odd-index evaluation of `equivLp`:
`equivLp f (2 * n + 1) = conj (f.antiAnalyticCoeff (n + 1))`. -/
@[simp, grind =]
theorem equivLp_apply_odd (f : HarmonicHardySpace) (n : ℕ) :
    equivLp f (2 * n + 1) = conj (f.antiAnalyticCoeff (n + 1)) := toLpSeq_odd f n

/-- `equivLp` preserves the complex inner product. -/
theorem inner_equivLp (F f : HarmonicHardySpace) : ⟪equivLp F, equivLp f⟫_ℂ = ⟪F, f⟫_ℂ :=
  inner_toLpLinearMap F f

/-- Analytic coefficients of `equivLp.symm c`. -/
@[simp, grind =]
theorem analyticCoeff_equivLp_symm (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (equivLp.symm c).analyticCoeff n = c (2 * n) := by
  have h := equivLp_apply_even (equivLp.symm c) n
  rw [equivLp.apply_symm_apply] at h
  exact h.symm

/-- Positive-index anti-analytic coefficients of `equivLp.symm c`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_equivLp_symm_succ (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (equivLp.symm c).antiAnalyticCoeff (n + 1) = conj (c (2 * n + 1)) := by
  have h := equivLp_apply_odd (equivLp.symm c) n
  rw [equivLp.apply_symm_apply] at h
  simpa only [Complex.conj_conj] using congrArg conj h.symm

/-- `HarmonicHardySpace` is a complete metric space, hence a complex Hilbert space. -/
instance instCompleteSpace : CompleteSpace HarmonicHardySpace :=
  equivLp.toIsometryEquiv.completeSpace

private lemma norm_toFun_le (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    ‖f.toFun z‖ ≤ (2 / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2)) * ‖f‖ := by
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have hden_nonneg : 0 ≤ Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := Real.sqrt_nonneg _
  obtain ⟨hsa, hlea⟩ :=
    summable_norm_mul_pow_and_le_of_summable_sq f.summable_analyticCoeff_sq hz
  obtain ⟨hsb, hleb⟩ :=
    summable_norm_mul_pow_and_le_of_summable_sq f.summable_antiAnalyticCoeff_sq hz
  have ha_le : Real.sqrt (∑' n : ℕ, ‖f.analyticCoeff n‖ ^ 2) ≤ ‖f‖ := by
    rw [norm_eq_sqrt_tsum]
    exact Real.sqrt_le_sqrt <| Summable.tsum_le_tsum
      (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _))
      f.summable_analyticCoeff_sq f.summable_coeff_norm_sq
  have hb_le : Real.sqrt (∑' n : ℕ, ‖f.antiAnalyticCoeff n‖ ^ 2) ≤ ‖f‖ := by
    rw [norm_eq_sqrt_tsum]
    exact Real.sqrt_le_sqrt <| Summable.tsum_le_tsum
      (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _))
      f.summable_antiAnalyticCoeff_sq f.summable_coeff_norm_sq
  rw [← f.diskFunction_eq_toFun z, diskFunction_eq_add_conj]
  calc
    ‖f.analyticPart z + conj (f.antiAnalyticPart z)‖
        ≤ ‖f.analyticPart z‖ + ‖conj (f.antiAnalyticPart z)‖ := norm_add_le _ _
    _ = ‖∑' n : ℕ, f.analyticCoeff n * (z : ℂ) ^ n‖ +
          ‖∑' n : ℕ, f.antiAnalyticCoeff n * (z : ℂ) ^ n‖ := by
          rw [Complex.norm_conj, analyticPart_eq_tsum, antiAnalyticPart_eq_tsum]
    _ ≤ (∑' n : ℕ, ‖f.analyticCoeff n * (z : ℂ) ^ n‖) +
          (∑' n : ℕ, ‖f.antiAnalyticCoeff n * (z : ℂ) ^ n‖) :=
          add_le_add (norm_tsum_le_tsum_norm hsa) (norm_tsum_le_tsum_norm hsb)
    _ ≤ Real.sqrt (∑' n : ℕ, ‖f.analyticCoeff n‖ ^ 2) / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) +
          Real.sqrt (∑' n : ℕ, ‖f.antiAnalyticCoeff n‖ ^ 2) / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
          add_le_add hlea hleb
    _ ≤ ‖f‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) + ‖f‖ / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) :=
          add_le_add (div_le_div_of_nonneg_right ha_le hden_nonneg)
            (div_le_div_of_nonneg_right hb_le hden_nonneg)
    _ = (2 / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2)) * ‖f‖ := by ring

/-- Reproducing kernel Hilbert space (`RKHS`) structure on `HarmonicHardySpace` over
`Metric.ball (0 : ℂ) 1` with values in `ℂ`. -/
noncomputable instance instRKHS : RKHS ℂ HarmonicHardySpace (ball (0 : ℂ) 1) ℂ where
  coeCLM :=
    { toFun := HarmonicHardySpace.toFun
      map_add' := fun f g ↦ toFun_add f g
      map_smul' := fun c f ↦ by simp only [RingHom.id_apply]; exact toFun_smul c f
      cont := continuous_pi fun z ↦ by
        let evalLM : HarmonicHardySpace →ₗ[ℂ] ℂ :=
          { toFun := fun f ↦ f.toFun z
            map_add' := fun f g ↦ congrFun (toFun_add f g) z
            map_smul' := fun c f ↦ by
              simp only [RingHom.id_apply]
              exact congrFun (toFun_smul c f) z }
        exact (evalLM.mkContinuous (2 / Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2))
          fun f ↦ norm_toFun_le f z).continuous }
  coeCLM_injective := fun _ _ ↦ HarmonicHardySpace.ext

/-- Coercing `f : HarmonicHardySpace` to `Metric.ball (0 : ℂ) 1 → ℂ` agrees with `f.toFun`. -/
@[simp]
theorem toFun_eq_coe (f : HarmonicHardySpace) : f.toFun = (f : ball (0 : ℂ) 1 → ℂ) :=
  RKHS.coeCLM_apply (𝕜 := ℂ) f

/-- `f.diskFunction` agrees with `(f : Metric.ball (0 : ℂ) 1 → ℂ)` on the unit disc. -/
@[simp, grind =]
theorem diskFunction_coe (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f.diskFunction z = f z := by rw [← toFun_eq_coe]; exact f.diskFunction_eq_toFun z

/-- Series expansion of `f z` for `z : Metric.ball (0 : ℂ) 1`. -/
theorem apply_eq_tsum (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f z = (∑' n : ℕ, f.analyticCoeff n * (z : ℂ) ^ n) +
      ∑' n : ℕ, conj (f.antiAnalyticCoeff n * (z : ℂ) ^ n) := by
  rw [← f.diskFunction_coe z, f.diskFunction_eq_add_conj, f.analyticPart_eq_tsum,
    (f.hasSum_conj_antiAnalyticPart z.2).tsum_eq]

/-- Decomposition `f z = f.analyticPart z + conj (f.antiAnalyticPart z)` on the unit disc. -/
theorem apply_eq_add_conj (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f z = f.analyticPart z + conj (f.antiAnalyticPart z) :=
  (f.diskFunction_coe z).symm.trans (f.diskFunction_eq_add_conj z)

/-- Evaluating `f : HarmonicHardySpace` at `0 ∈ Metric.ball (0 : ℂ) 1` returns
`f.analyticCoeff 0`. -/
@[simp, grind =]
theorem apply_zero (f : HarmonicHardySpace) :
    f ⟨0, mem_ball_self zero_lt_one⟩ = f.analyticCoeff 0 := by
  rw [← diskFunction_coe, diskFunction_zero]

/-- Pointwise evaluation of `ofCoeffs a b hb0 hs` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem ofCoeffs_apply (a b : ℕ → ℂ) (hb0 : b 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 + ‖b n‖ ^ 2)) (z : ball (0 : ℂ) 1) :
    ofCoeffs a b hb0 hs z =
      (∑' n : ℕ, a n * (z : ℂ) ^ n) + ∑' n : ℕ, conj (b n * (z : ℂ) ^ n) := by
  rw [← toFun_eq_coe, toFun_ofCoeffs]

/-- Uniqueness characterization of `analyticCoeff` and `antiAnalyticCoeff` from
`(f : Metric.ball (0 : ℂ) 1 → ℂ)`. -/
theorem coeff_eq_of_hasSum (f : HarmonicHardySpace) {a b : ℕ → ℂ} (hb0 : b 0 = 0)
    (hrep : ∀ z : ball (0 : ℂ) 1,
      ∃ s₁ s₂ : ℂ,
        HasSum (fun n : ℕ ↦ a n * (z : ℂ) ^ n) s₁ ∧
        HasSum (fun n : ℕ ↦ conj (b n * (z : ℂ) ^ n)) s₂ ∧
        f z = s₁ + s₂) :
    f.analyticCoeff = a ∧ f.antiAnalyticCoeff = b := by
  refine f.coeff_eq_of_hasSum_toFun hb0 ?_
  simpa only [toFun_eq_coe] using hrep

/-! ### Canonical elements and analytic / anti-analytic component projections -/

private lemma summable_single_norm_sq_left (n : ℕ) (c : ℂ) :
    Summable (fun k : ℕ ↦ ‖(if k = n then c else 0)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) :=
  (hasSum_ite_eq n (‖c‖ ^ 2)).summable.congr fun k ↦ by
    rcases eq_or_ne k n with rfl | hk; · simp
    · simp [hk]

private lemma summable_single_norm_sq_right (n : ℕ) (c : ℂ) :
    Summable (fun k : ℕ ↦ ‖(0 : ℂ)‖ ^ 2 + ‖(if k = n then c else 0)‖ ^ 2) :=
  (hasSum_ite_eq n (‖c‖ ^ 2)).summable.congr fun k ↦ by
    rcases eq_or_ne k n with rfl | hk; · simp
    · simp [hk]

private lemma tsum_conj_single_mul_pow (n : ℕ) (c z : ℂ) :
    (∑' k : ℕ, conj ((if k = n then c else 0) * z ^ k)) = conj (c * z ^ n) := by
  have hfun : (fun k : ℕ ↦ conj ((if k = n then c else 0) * z ^ k)) =
      fun k : ℕ ↦ if k = n then conj (c * z ^ n) else 0 := by
    ext k; rcases eq_or_ne k n with rfl | hk; · simp
    · simp [hk]
  rw [hfun, tsum_ite_eq]

/-- Constant function `z ↦ c` in `HarmonicHardySpace`. -/
noncomputable def const (c : ℂ) : HarmonicHardySpace :=
  ofCoeffs (fun n ↦ if n = 0 then c else 0) 0 rfl (summable_single_norm_sq_left 0 c)

/-- Analytic coefficients of `const c`. -/
@[simp, grind =]
theorem analyticCoeff_const (c : ℂ) (n : ℕ) :
    (const c).analyticCoeff n = if n = 0 then c else 0 := by simp [const]

/-- Anti-analytic coefficients of `const c`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_const (c : ℂ) (n : ℕ) : (const c).antiAnalyticCoeff n = 0 := by
  simp [const]

/-- Pointwise evaluation of `const c` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem const_apply (c : ℂ) (z : ball (0 : ℂ) 1) : const c z = c := by simp [const]

/-- Analytic part of `const c`. -/
@[simp, grind =]
theorem analyticPart_const (c : ℂ) (z : ℂ) : (const c).analyticPart z = c := by
  simp [analyticPart_eq_tsum]

/-- Anti-analytic part of `const c`. -/
@[simp, grind =]
theorem antiAnalyticPart_const (c : ℂ) (z : ℂ) : (const c).antiAnalyticPart z = 0 := by
  simp [antiAnalyticPart_eq_tsum]

/-- Norm of `const c`: `‖const c‖ = ‖c‖`. -/
@[simp, grind =]
theorem norm_const (c : ℂ) : ‖const c‖ = ‖c‖ := by
  rw [norm_eq_sqrt_tsum]
  have hfun : (fun n : ℕ ↦ ‖(const c).analyticCoeff n‖ ^ 2 +
      ‖(const c).antiAnalyticCoeff n‖ ^ 2) = fun n : ℕ ↦ if n = 0 then ‖c‖ ^ 2 else 0 := by
    ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
    · simp [hn]
  rw [hfun, tsum_ite_eq, Real.sqrt_sq (norm_nonneg c)]

/-- Analytic monomial `z ↦ z^n` (`n : ℕ`) in `HarmonicHardySpace`. -/
noncomputable def monomial (n : ℕ) : HarmonicHardySpace :=
  ofCoeffs (fun k ↦ if k = n then 1 else 0) 0 rfl (summable_single_norm_sq_left n 1)

/-- Analytic coefficients of `monomial n`. -/
@[simp, grind =]
theorem analyticCoeff_monomial (n k : ℕ) :
    (monomial n).analyticCoeff k = if k = n then 1 else 0 := by simp [monomial]

/-- Anti-analytic coefficients of `monomial n`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_monomial (n k : ℕ) : (monomial n).antiAnalyticCoeff k = 0 := by
  simp [monomial]

/-- Pointwise evaluation of `monomial n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem monomial_apply (n : ℕ) (z : ball (0 : ℂ) 1) : monomial n z = (z : ℂ) ^ n := by
  simp [monomial]

/-- Unit norm of `monomial n`. -/
@[simp, grind =]
theorem norm_monomial (n : ℕ) : ‖monomial n‖ = 1 := by
  rw [norm_eq_sqrt_tsum]
  have hfun : (fun k : ℕ ↦ ‖(monomial n).analyticCoeff k‖ ^ 2 +
      ‖(monomial n).antiAnalyticCoeff k‖ ^ 2) = fun k : ℕ ↦ if k = n then (1 : ℝ) else 0 := by
    ext k; rcases eq_or_ne k n with rfl | hk; · simp
    · simp [hk]
  rw [hfun, tsum_ite_eq, Real.sqrt_one]

/-- Anti-analytic monomial `z ↦ conj (z^n)` (`1 ≤ n`) in `HarmonicHardySpace`. -/
noncomputable def antiMonomial (n : ℕ) (hn : 1 ≤ n) : HarmonicHardySpace :=
  ofCoeffs 0 (fun k ↦ if k = n then 1 else 0) (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega))
    (summable_single_norm_sq_right n 1)

/-- Analytic coefficients of `antiMonomial n hn`. -/
@[simp, grind =]
theorem analyticCoeff_antiMonomial (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (antiMonomial n hn).analyticCoeff k = 0 := by simp [antiMonomial]

/-- Anti-analytic coefficients of `antiMonomial n hn`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_antiMonomial (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (antiMonomial n hn).antiAnalyticCoeff k = if k = n then 1 else 0 := by simp [antiMonomial]

/-- Pointwise evaluation of `antiMonomial n hn` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem antiMonomial_apply (n : ℕ) (hn : 1 ≤ n) (z : ball (0 : ℂ) 1) :
    antiMonomial n hn z = conj ((z : ℂ) ^ n) := by
  rw [antiMonomial, ofCoeffs_apply, tsum_conj_single_mul_pow]; simp

/-- Unit norm of `antiMonomial n hn`. -/
@[simp, grind =]
theorem norm_antiMonomial (n : ℕ) (hn : 1 ≤ n) : ‖antiMonomial n hn‖ = 1 := by
  rw [norm_eq_sqrt_tsum]
  have hfun : (fun k : ℕ ↦ ‖(antiMonomial n hn).analyticCoeff k‖ ^ 2 +
      ‖(antiMonomial n hn).antiAnalyticCoeff k‖ ^ 2) =
      fun k : ℕ ↦ if k = n then (1 : ℝ) else 0 := by
    ext k; rcases eq_or_ne k n with rfl | hk; · simp
    · simp [hk]
  rw [hfun, tsum_ite_eq, Real.sqrt_one]

/-- The pure analytic component `z ↦ f.analyticPart z` of `f : HarmonicHardySpace`. -/
noncomputable def analyticComponent (f : HarmonicHardySpace) : HarmonicHardySpace :=
  ofCoeffs f.analyticCoeff 0 rfl (by simpa using f.summable_analyticCoeff_sq)

/-- Analytic coefficients of `f.analyticComponent`. -/
@[simp, grind =]
theorem analyticCoeff_analyticComponent (f : HarmonicHardySpace) :
    f.analyticComponent.analyticCoeff = f.analyticCoeff := by simp [analyticComponent]

/-- Anti-analytic coefficients of `f.analyticComponent`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_analyticComponent (f : HarmonicHardySpace) :
    f.analyticComponent.antiAnalyticCoeff = 0 := by simp [analyticComponent]

/-- Pointwise evaluation of `f.analyticComponent` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem analyticComponent_apply (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f.analyticComponent z = f.analyticPart z := by simp [analyticComponent, analyticPart_eq_tsum]

/-- The pure anti-analytic component `z ↦ conj (f.antiAnalyticPart z)` of `f`. -/
noncomputable def antiAnalyticComponent (f : HarmonicHardySpace) : HarmonicHardySpace :=
  ofCoeffs 0 f.antiAnalyticCoeff f.antiAnalyticCoeff_zero
    (by simpa using f.summable_antiAnalyticCoeff_sq)

/-- Analytic coefficients of `f.antiAnalyticComponent`. -/
@[simp, grind =]
theorem analyticCoeff_antiAnalyticComponent (f : HarmonicHardySpace) :
    f.antiAnalyticComponent.analyticCoeff = 0 := by simp [antiAnalyticComponent]

/-- Anti-analytic coefficients of `f.antiAnalyticComponent`. -/
@[simp, grind =]
theorem antiAnalyticCoeff_antiAnalyticComponent (f : HarmonicHardySpace) :
    f.antiAnalyticComponent.antiAnalyticCoeff = f.antiAnalyticCoeff := by
  simp [antiAnalyticComponent]

/-- Pointwise evaluation of `f.antiAnalyticComponent` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem antiAnalyticComponent_apply (f : HarmonicHardySpace) (z : ball (0 : ℂ) 1) :
    f.antiAnalyticComponent z = conj (f.antiAnalyticPart z) := by
  rw [antiAnalyticComponent, ofCoeffs_apply, (f.hasSum_conj_antiAnalyticPart z.2).tsum_eq]; simp

/-- Canonical decomposition `f.analyticComponent + f.antiAnalyticComponent = f`. -/
@[simp, grind =]
theorem analyticComponent_add_antiAnalyticComponent (f : HarmonicHardySpace) :
    f.analyticComponent + f.antiAnalyticComponent = f := by
  apply RKHS.ext; intro z
  rw [RKHS.coe_add, Pi.add_apply, analyticComponent_apply, antiAnalyticComponent_apply,
    ← apply_eq_add_conj]

/-- Squared norm of `f.analyticComponent`:
`‖f.analyticComponent‖^2 = ∑' n, ‖f.analyticCoeff n‖^2`. -/
theorem norm_analyticComponent_sq (f : HarmonicHardySpace) :
    ‖f.analyticComponent‖ ^ 2 = ∑' n : ℕ, ‖f.analyticCoeff n‖ ^ 2 := by
  rw [norm_sq_eq_tsum]; simp

/-- Squared norm of `f.antiAnalyticComponent`. -/
theorem norm_antiAnalyticComponent_sq (f : HarmonicHardySpace) :
    ‖f.antiAnalyticComponent‖ ^ 2 = ∑' n : ℕ, ‖f.antiAnalyticCoeff n‖ ^ 2 := by
  rw [norm_sq_eq_tsum]; simp

/-- Orthogonality of analytic and anti-analytic components in `HarmonicHardySpace`. -/
@[simp]
theorem inner_analyticComponent_antiAnalyticComponent (F f : HarmonicHardySpace) :
    ⟪F.analyticComponent, f.antiAnalyticComponent⟫_ℂ = 0 := by
  rw [inner_eq_tsum]; simp

/-- Pythagorean identity `‖f‖^2 = ‖f.analyticComponent‖^2 + ‖f.antiAnalyticComponent‖^2`. -/
theorem norm_sq_eq_norm_analyticComponent_sq_add_norm_antiAnalyticComponent_sq
    (f : HarmonicHardySpace) :
    ‖f‖ ^ 2 = ‖f.analyticComponent‖ ^ 2 + ‖f.antiAnalyticComponent‖ ^ 2 := by
  rw [norm_sq_eq_tsum, norm_analyticComponent_sq, norm_antiAnalyticComponent_sq,
    f.summable_analyticCoeff_sq.tsum_add f.summable_antiAnalyticCoeff_sq]

/-- Norm bound `‖f.analyticComponent‖ ≤ ‖f‖`. -/
theorem norm_analyticComponent_le (f : HarmonicHardySpace) : ‖f.analyticComponent‖ ≤ ‖f‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg f) ?_
  nlinarith [f.norm_sq_eq_norm_analyticComponent_sq_add_norm_antiAnalyticComponent_sq,
    sq_nonneg ‖f.antiAnalyticComponent‖]

/-- Norm bound `‖f.antiAnalyticComponent‖ ≤ ‖f‖`. -/
theorem norm_antiAnalyticComponent_le (f : HarmonicHardySpace) :
    ‖f.antiAnalyticComponent‖ ≤ ‖f‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg f) ?_
  nlinarith [f.norm_sq_eq_norm_analyticComponent_sq_add_norm_antiAnalyticComponent_sq,
    sq_nonneg ‖f.analyticComponent‖]

/-- Cauchy–Schwarz bound on the analytic series:
`∑' n, ‖f.analyticCoeff n * z^n‖ ≤ ‖f.analyticComponent‖ / √(1 - ‖z‖^2)` for `‖z‖ < 1`. -/
theorem tsum_norm_analyticCoeff_mul_pow_le (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, ‖f.analyticCoeff n * z ^ n‖) ≤
      ‖f.analyticComponent‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hle := (summable_norm_mul_pow_and_le_of_summable_sq f.summable_analyticCoeff_sq hz).2
  rwa [← f.norm_analyticComponent_sq, Real.sqrt_sq (norm_nonneg _)] at hle

/-- Cauchy–Schwarz bound on the anti-analytic series:
`∑' n, ‖f.antiAnalyticCoeff n * z^n‖ ≤ ‖f.antiAnalyticComponent‖ / √(1 - ‖z‖^2)` for `‖z‖ < 1`. -/
theorem tsum_norm_antiAnalyticCoeff_mul_pow_le (f : HarmonicHardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, ‖f.antiAnalyticCoeff n * z ^ n‖) ≤
      ‖f.antiAnalyticComponent‖ / Real.sqrt (1 - ‖z‖ ^ 2) := by
  have hle := (summable_norm_mul_pow_and_le_of_summable_sq f.summable_antiAnalyticCoeff_sq hz).2
  rwa [← f.norm_antiAnalyticComponent_sq, Real.sqrt_sq (norm_nonneg _)] at hle

end HarmonicHardySpace

end Papers.arxiv_2410_22045
