module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.ChannelMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Epoch Signal Energy and Achievable Closed-Form Radar SINR (Theorem 1)

Formalization of the correlated BS–radar link, epoch received signal energy (`L215–218`), and
Theorem 1 (`\label{Theorem1}`, `\label{SINR10}`, Appendix A `\label{Theor1}`) in both the
Gaussian-equivalent effective-channel model and the exact cascaded-Rayleigh model of
Papazafeiropoulos, Kourtessis, and Chatzinotas (`arXiv:2404.16394v1`).

## Main declarations

- `fastFadingHBR`, `EpochSignalSample`, `epochSignalMeasure`, `sum_Icc_norm_sq_radarPulse`,
  `epoch_received_energy_eq`: fast-fading BS–radar channel and deterministic/stochastic epoch
  received signal energy over `l ∈ Finset.Icc 1 (Z * L)`.
- `theorem1_radarSINR_gauss`, `theorem1_radarSINR_cascaded`: closed-form achievable radar SINRs
  under `gaussChannelMeasure` and `fastFadingMeasure` (including the fourth-moment cascaded term).
- `ofReal_re_trace_sandwich_prod`, `integral_dotProduct_corrRayleighMatrix_conjTranspose_mul`,
  `integral_quadForm_add_of_measurePreserving`, `integral_norm_sq_finset_sum_of_odd`,
  `hasLaw_mulVec_corrRayleighVec_local`, `hasLaw_corrRayleighVec_local`,
  `measurePreserving_fastFading_neg_user`: reusable moment and symmetry lemmas for `Theorem 2`.
-/

public section

namespace Papers.arxiv_2404_16394

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix ComplexOrder MatrixOrder BigOperators ENNReal

noncomputable section

/-! ### 1. BS–Radar Channel and Epoch Signal Energy -/

/-- Correlated Rayleigh BS–radar channel `\mathbf{H}_{BR}(\omega)` on `FastFadingSample`. -/
def fastFadingHBR {M N Q K : ℕ} (βBR : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (ω : FastFadingSample M N Q K) : Matrix (Fin M) (Fin Q) ℂ :=
  corrRayleighMatrix βBR Rbs (Matrix.of fun m q ↦ ω.2.2.2.1 (m, q)) Rr
theorem fastFadingHBR_def {M N Q K : ℕ} (βBR : ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (ω : FastFadingSample M N Q K) :
    fastFadingHBR βBR Rbs Rr ω =
      corrRayleighMatrix βBR Rbs (Matrix.of fun m q ↦ ω.2.2.2.1 (m, q)) Rr := by rfl

/-- Sample space of fast time-slot data symbols, radar waveform symbols, and AWGN over one
epoch. -/
abbrev EpochSignalSample (Z L K : ℕ) : Type :=
  (Fin (Z * L + 1) × Fin K → ℂ) × (Fin Z → ℂ) × (Fin (Z * L + 1) → ℂ)

/-- Product probability measure of independent unit-variance data/radar symbols and variance-`σcSq`
communication noise over one radar detection epoch (`L212–218`). -/
def epochSignalMeasure (Z L K : ℕ) (σcSq : ℝ) : Measure (EpochSignalSample Z L K) :=
  (properComplexGaussianMeasure 0 1).prod <|
    (properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 ((σcSq : ℂ) • 1))
theorem epochSignalMeasure_def (Z L K : ℕ) (σcSq : ℝ) :
    epochSignalMeasure Z L K σcSq = (properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod
        (properComplexGaussianMeasure 0 ((σcSq : ℂ) • 1))) := by rfl

/-- `epochSignalMeasure Z L K σcSq` is a probability measure. -/
instance instIsProbabilityMeasureEpochSignalMeasure (Z L K : ℕ) (σcSq : ℝ) :
    IsProbabilityMeasure (epochSignalMeasure Z L K σcSq) := by
  rw [epochSignalMeasure_def]; infer_instance

/-- Deterministic radar pulse epoch sum over `l ∈ Finset.Icc 1 (Z * L)` for `L > 0`. -/
theorem sum_Icc_norm_sq_radarPulse {Z Q L : ℕ} (hL : 0 < L) (hRSk : Fin Q → ℂ)
    (uBar : Fin Z → Fin Q → ℂ) (sBar : Fin Z → ℂ) :
    (∑ l ∈ Finset.Icc 1 (Z * L), ‖star hRSk ⬝ᵥ radarPulse L uBar sBar l‖ ^ 2) =
      ∑ z : Fin Z, ‖sBar z‖ ^ 2 * ‖star hRSk ⬝ᵥ uBar z‖ ^ 2 := by
  let g : Fin Z ↪ ℕ := ⟨fun z ↦ z.1 * L + 1,
    fun z₁ z₂ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hL (Nat.add_right_cancel h))⟩
  have hsub : Finset.univ.map g ⊆ Finset.Icc 1 (Z * L) := fun l hl ↦ by
    rcases Finset.mem_map.mp hl with ⟨z, _, rfl⟩
    refine Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, ?_⟩
    calc z.1 * L + 1 ≤ z.1 * L + L := Nat.add_le_add_left hL _
      _ = (z.1 + 1) * L := (Nat.succ_mul z.1 L).symm
      _ ≤ Z * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt z.2)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    change ‖star hRSk ⬝ᵥ radarPulse L uBar sBar (z.1 * L + 1)‖ ^ 2 = _
    rw [radarPulse_at_pri hL, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  · intro l _ hlnot
    rw [radarPulse_eq_zero_of_forall_ne uBar sBar fun z h ↦
      hlnot (Finset.mem_map.mpr ⟨z, Finset.mem_univ z, h.symm⟩), dotProduct_zero, norm_zero, sq,
      mul_zero]

/-- Epoch received communication-plus-radar-interference-plus-noise energy identity over
`l ∈ Finset.Icc 1 (Z * L)` (`RIS_RADAR.tex` lines 215–218). -/
theorem epoch_received_energy_eq {M N Q K Z L : ℕ} (hL : 0 < L)
    {lamBar ρ σcSq : ℝ} (hlam : 0 ≤ lamBar) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σcSq)
    (hBk : Fin M → ℂ) (HBS : Matrix (Fin M) (Fin N) ℂ) (hSk : Fin N → ℂ)
    (hRk : Fin Q → ℂ) (HSR : Matrix (Fin N) (Fin Q) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin K → Fin M → ℂ) (uBar : Fin Z → Fin Q → ℂ) :
    (∫ ω, ∑ l ∈ Finset.Icc 1 (Z * L),
        ‖ueReceivedSignal hBk HBS hSk hRk HSR Φ
          (((Real.sqrt (lamBar * ρ / (K : ℝ)) : ℝ) : ℂ) •
            ∑ i : Fin K, ω.1 (⟨l % (Z * L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, i) • f i)
          (radarPulse L uBar ω.2.1 l)
          (ω.2.2 ⟨l % (Z * L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)‖ ^ 2
      ∂epochSignalMeasure Z L K σcSq) =
      ((Z : ℝ) * (L : ℝ) * lamBar * ρ / (K : ℝ)) *
        (∑ i : Fin K, ‖star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ f i‖ ^ 2) +
        (∑ z : Fin Z, ‖star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ uBar z‖ ^ 2) +
        (Z : ℝ) * (L : ℝ) * σcSq := by
  have h1 : HasLaw (fun ω : EpochSignalSample Z L K ↦ ω.1)
      (properComplexGaussianMeasure 0 1) (epochSignalMeasure Z L K σcSq) := by
    rw [epochSignalMeasure_def]; exact MeasurePreserving.hasLaw measurePreserving_fst
  have h2 : HasLaw (fun ω : EpochSignalSample Z L K ↦ ω.2.1)
      (properComplexGaussianMeasure 0 1) (epochSignalMeasure Z L K σcSq) := by
    rw [epochSignalMeasure_def]; exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have h3 : HasLaw (fun ω : EpochSignalSample Z L K ↦ ω.2.2)
      (properComplexGaussianMeasure 0 ((σcSq : ℂ) • 1)) (epochSignalMeasure Z L K σcSq) := by
    rw [epochSignalMeasure_def]; exact (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  let idx (l : ℕ) : Fin (Z * L + 1) := ⟨l % (Z * L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let sigC (l : ℕ) (ω : EpochSignalSample Z L K) : ℂ :=
    star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ
      (((Real.sqrt (lamBar * ρ / (K : ℝ)) : ℝ) : ℂ) • ∑ i : Fin K, ω.1 (idx l, i) • f i)
  let sigR (l : ℕ) (ω : EpochSignalSample Z L K) : ℂ :=
    star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ radarPulse L uBar ω.2.1 l
  let sigN (l : ℕ) (ω : EpochSignalSample Z L K) : ℂ := ω.2.2 (idx l)
  have hmC (l : ℕ) : AllMomentsLp (epochSignalMeasure Z L K σcSq) (sigC l) := by
    have heq : sigC l = fun ω ↦ ((Real.sqrt (lamBar * ρ / (K : ℝ)) : ℝ) : ℂ) *
        ∑ i : Fin K, (star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ f i) * ω.1 (idx l, i) := by
      ext ω; simp only [sigC, dotProduct_smul, dotProduct_sum, smul_eq_mul]
      exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [heq]
    exact (allMomentsLp_finset_sum _ fun i _ ↦
      (allMomentsLp_coord h1 (idx l, i)).const_mul _).const_mul _
  have hmR (l : ℕ) : AllMomentsLp (epochSignalMeasure Z L K σcSq) (sigR l) := by
    simp only [sigR, radarPulse_def]; split_ifs with hc
    · have heq : (fun ω : EpochSignalSample Z L K ↦
          star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ (ω.2.1 ⟨(l - 1) / L, hc.2.2.2⟩ •
            uBar ⟨(l - 1) / L, hc.2.2.2⟩)) =
          fun ω ↦ (star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ uBar ⟨(l - 1) / L, hc.2.2.2⟩) *
            ω.2.1 ⟨(l - 1) / L, hc.2.2.2⟩ := by
        ext ω; simp only [dotProduct_smul, smul_eq_mul, mul_comm]
      rw [heq]; exact (allMomentsLp_coord h2 _).const_mul _
    · simpa only [dotProduct_zero] using allMomentsLp_const 0
  have hmN (l : ℕ) : AllMomentsLp (epochSignalMeasure Z L K σcSq) (sigN l) :=
    allMomentsLp_coord h3 (idx l)
  have hτN : MeasurePreserving (fun ω : EpochSignalSample Z L K ↦ (ω.1, ω.2.1, -ω.2.2))
      (epochSignalMeasure Z L K σcSq) (epochSignalMeasure Z L K σcSq) := by
    rw [epochSignalMeasure_def]
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      (measurePreserving_neg_gaussian _))
  have hτR : MeasurePreserving (fun ω : EpochSignalSample Z L K ↦ (ω.1, -ω.2.1, ω.2.2))
      (epochSignalMeasure Z L K σcSq) (epochSignalMeasure Z L K σcSq) := by
    rw [epochSignalMeasure_def]
    exact (MeasurePreserving.id _).prod ((measurePreserving_neg_gaussian _).prod
      (MeasurePreserving.id _))
  have hslot (l : ℕ) :
      ∫ ω, ‖sigC l ω + sigR l ω + sigN l ω‖ ^ 2 ∂epochSignalMeasure Z L K σcSq =
        (lamBar * ρ / (K : ℝ)) * (∑ i : Fin K, ‖star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ f i‖ ^ 2) +
          (∫ ω, ‖sigR l ω‖ ^ 2 ∂epochSignalMeasure Z L K σcSq) + σcSq := by
    rw [integral_norm_sq_add_of_measurePreserving hτN ((hmC l).add (hmR l)) (hmN l)
        (fun ω ↦ by simp [sigC, sigR, sigN]),
      integral_norm_sq_add_of_measurePreserving hτR (hmC l) (hmR l) (fun ω ↦ by
        have hr : radarPulse L uBar (-ω.2.1) l = -radarPulse L uBar ω.2.1 l := by
          simp only [radarPulse_def]; split_ifs <;> simp
        simp [sigC, sigR, hr])]
    have hvalC : ∫ ω, ‖sigC l ω‖ ^ 2 ∂epochSignalMeasure Z L K σcSq =
        (lamBar * ρ / (K : ℝ)) * ∑ i : Fin K, ‖star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ f i‖ ^ 2 := by
      let c := Real.sqrt (lamBar * ρ / (K : ℝ))
      let v : Fin K → ℂ := fun i ↦ star (effChannelBS hBk HBS Φ hSk) ⬝ᵥ f i
      have hc2 : c ^ 2 = lamBar * ρ / (K : ℝ) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg hlam hρ) (Nat.cast_nonneg K))
      have hsig (ω : EpochSignalSample Z L K) :
          ‖sigC l ω‖ ^ 2 = c ^ 2 * ‖star (fun i : Fin K ↦ star (ω.1 (idx l, i))) ⬝ᵥ v‖ ^ 2 := by
        have hdot : sigC l ω = (c : ℂ) * (star (fun i : Fin K ↦ star (ω.1 (idx l, i))) ⬝ᵥ v) := by
          simp only [sigC, c, v, dotProduct_smul, dotProduct_sum, smul_eq_mul]
          exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by
            simp only [dotProduct, Pi.star_apply, star_star])
        rw [hdot, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hsig]; rw [integral_const_mul, hc2]; congr 1
      have hslice := hasLaw_slice_stdComplexGaussian h1 (idx l)
      have hcov_st (i j : Fin K) :
          ∫ ω, star (ω.1 (idx l, i)) * star (star (ω.1 (idx l, j)))
            ∂epochSignalMeasure Z L K σcSq = (1 : Matrix (Fin K) (Fin K) ℂ) i j := by
        simpa only [star_star, mul_comm, Matrix.one_apply, eq_comm] using
          hslice.integral_mul_conj_properComplexGaussianMeasure_zero Matrix.PosSemidef.one j i
      have hint_st (i j : Fin K) : Integrable (fun ω : EpochSignalSample Z L K ↦
          star (ω.1 (idx l, i)) * star (star (ω.1 (idx l, j)))) (epochSignalMeasure Z L K σcSq) :=
        ((allMomentsLp_coord h1 (idx l, i)).conj.mul
          (allMomentsLp_coord h1 (idx l, j)).conj.conj).integrable
      rw [integral_norm_sq_star_dotProduct_of_cov hint_st hcov_st v]
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (star (v i) * v i).re = ‖v i‖ ^ 2
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hvalN : ∫ ω, ‖sigN l ω‖ ^ 2 ∂epochSignalMeasure Z L K σcSq = σcSq := by
      have hpsd : ((σcSq : ℂ) • (1 : Matrix (Fin (Z * L + 1)) (Fin (Z * L + 1)) ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hσ, rfl⟩)
      have hv := h3.integral_mul_conj_properComplexGaussianMeasure_zero hpsd (idx l) (idx l)
      have hptN (ω : EpochSignalSample Z L K) :
          ‖sigN l ω‖ ^ 2 = (ω.2.2 (idx l) * star (ω.2.2 (idx l))).re := by
        change ‖ω.2.2 (idx l)‖ ^ 2 = _
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hptN]
      rw [show (∫ ω, (ω.2.2 (idx l) * star (ω.2.2 (idx l))).re ∂epochSignalMeasure Z L K σcSq) =
          (∫ ω, ω.2.2 (idx l) * star (ω.2.2 (idx l)) ∂epochSignalMeasure Z L K σcSq).re from
          by simpa only [RCLike.re_eq_complex_re] using
            integral_re ((hmN l).mul (hmN l).conj).integrable, hv]
      simp
    rw [hvalC, hvalN]
  simp_rw [ueReceivedSignal_def]
  change ∫ ω, ∑ l ∈ Finset.Icc 1 (Z * L), ‖sigC l ω + sigR l ω + sigN l ω‖ ^ 2
    ∂epochSignalMeasure Z L K σcSq = _
  rw [integral_finsetSum _ fun l _ ↦ (((hmC l).add (hmR l)).add (hmN l)).integrable_norm_sq]
  simp_rw [hslot, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
  have hrad : (∑ l ∈ Finset.Icc 1 (Z * L), ∫ ω, ‖sigR l ω‖ ^ 2 ∂epochSignalMeasure Z L K σcSq) =
      ∑ z : Fin Z, ‖star (effChannelRS hRk HSR Φ hSk) ⬝ᵥ uBar z‖ ^ 2 := by
    rw [← integral_finsetSum _ fun l _ ↦ (hmR l).integrable_norm_sq]
    simp_rw [sigR, sum_Icc_norm_sq_radarPulse hL]
    rw [integral_finsetSum _ fun z _ ↦ ((allMomentsLp_coord h2 z).integrable_norm_sq.mul_const _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_mul_const]
    have hv := h2.integral_mul_conj_properComplexGaussianMeasure_zero Matrix.PosSemidef.one z z
    have hptz (ω : EpochSignalSample Z L K) : ‖ω.2.1 z‖ ^ 2 = (ω.2.1 z * star (ω.2.1 z)).re := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hptz]
    rw [show (∫ ω, (ω.2.1 z * star (ω.2.1 z)).re ∂epochSignalMeasure Z L K σcSq) =
        (∫ ω, ω.2.1 z * star (ω.2.1 z) ∂epochSignalMeasure Z L K σcSq).re from
        by simpa only [RCLike.re_eq_complex_re] using
          integral_re ((allMomentsLp_coord h2 z).mul (allMomentsLp_coord h2 z).conj).integrable,
      hv]
    simp
  rw [hrad]; ring

/-! ### 2. Shared Matrix, Symmetry, and Gaussian-Law Helpers -/

private lemma sqrt_isHermitian_loc {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    (CFC.sqrt R).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian

private lemma sqrt_mul_self_loc {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) :
    CFC.sqrt R * CFC.sqrt R = R :=
  CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR)

private lemma ofReal_re_trace_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ((A.trace).re : ℂ) = A.trace := by
  simpa only [one_mul] using ofReal_re_trace_mul_of_posSemidef Matrix.PosSemidef.one hA

private lemma ofReal_re_quadForm_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (x : Fin n → ℂ) :
    ((star x ⬝ᵥ (A *ᵥ x)).re : ℂ) = star x ⬝ᵥ (A *ᵥ x) :=
  Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).2])

private lemma trace_vecMulVec_mul {m : ℕ} (x : Fin m → ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.vecMulVec x (star x) * B).trace = star x ⬝ᵥ (B *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem ofReal_re_trace_sandwich_prod {n : ℕ} {R A B : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((((R * A) * (R * B)).trace).re : ℂ) = ((R * A) * (R * B)).trace := by
  have hS := (sqrt_isHermitian_loc R).eq
  have h1 : (CFC.sqrt R * A * CFC.sqrt R).PosSemidef := by
    simpa only [hS] using hA.mul_mul_conjTranspose_same (CFC.sqrt R)
  have h2 : (CFC.sqrt R * B * CFC.sqrt R).PosSemidef := by
    simpa only [hS] using hB.mul_mul_conjTranspose_same (CFC.sqrt R)
  have heq : ((R * A) * (R * B)).trace =
      ((CFC.sqrt R * A * CFC.sqrt R) * (CFC.sqrt R * B * CFC.sqrt R)).trace := by
    calc ((R * A) * (R * B)).trace
        = ((CFC.sqrt R * CFC.sqrt R * A) * (R * B)).trace := by rw [sqrt_mul_self_loc hR]
      _ = (CFC.sqrt R * (CFC.sqrt R * A * R * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((CFC.sqrt R * A * R * B) * CFC.sqrt R).trace := Matrix.trace_mul_comm _ _
      _ = ((CFC.sqrt R * A * (CFC.sqrt R * CFC.sqrt R) * B) * CFC.sqrt R).trace := by
          rw [sqrt_mul_self_loc hR]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [heq, ofReal_re_trace_mul_of_posSemidef h1 h2]

theorem integral_dotProduct_corrRayleighMatrix_conjTranspose_mul
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin m × Fin n → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) {β : ℝ} (hβ : 0 ≤ β)
    {Rleft : Matrix (Fin m) (Fin m) ℂ} (hL : Rleft.PosSemidef)
    {Rright : Matrix (Fin n) (Fin n) ℂ} (hR : Rright.PosSemidef)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (x : Fin m → ℂ) :
    ∫ ω, (star ((corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ *ᵥ x) ⬝ᵥ
        (M *ᵥ ((corrRayleighMatrix β Rleft (Matrix.of fun a b ↦ Z ω (a, b)) Rright)ᴴ *ᵥ x))).re ∂P =
      β * (Rright * M).trace.re * (star x ⬝ᵥ (Rleft *ᵥ x)).re := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.vecMulVec x (star x)
  let Zm (ω : Ω) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun a b ↦ Z ω (a, b)
  let H (ω : Ω) := corrRayleighMatrix β Rleft (Zm ω) Rright
  have hpt (ω : Ω) : (star ((H ω)ᴴ *ᵥ x) ⬝ᵥ (M *ᵥ ((H ω)ᴴ *ᵥ x))).re =
      ((A * (H ω * M * (H ω)ᴴ)).trace).re := by
    congr 1
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← trace_vecMulVec_mul]
  have hint : Integrable (fun ω ↦ (A * (H ω * M * (H ω)ᴴ)).trace) P := by
    have hH := allMomentsLpMat_corrRayleigh hZ β Rleft Rright
    exact ((allMomentsLpMat_const A).mul ((hH.mul (allMomentsLpMat_const M)).mul
      hH.conjTranspose)).trace.integrable
  rw [show (fun ω ↦ (star ((H ω)ᴴ *ᵥ x) ⬝ᵥ (M *ᵥ ((H ω)ᴴ *ᵥ x))).re) =
      fun ω ↦ ((A * (H ω * M * (H ω)ᴴ)).trace).re from funext hpt,
    show (∫ ω, ((A * (H ω * M * (H ω)ᴴ)).trace).re ∂P) =
      (∫ ω, (A * (H ω * M * (H ω)ᴴ)).trace ∂P).re from
      by simpa only [RCLike.re_eq_complex_re] using integral_re hint,
    integral_trace_mul_corrRayleighMatrix_sandwich hZ hβ hL hR A M,
    ← ofReal_re_trace_mul_of_posSemidef hR hM, trace_vecMulVec_mul,
    ← ofReal_re_quadForm_posSemidef hL x]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]; ring

theorem hasLaw_mulVec_corrRayleighVec_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} {z : Ω → Fin n → ℂ} (hz : HasLaw z (properComplexGaussianMeasure 0 1) P)
    (A : Matrix (Fin d) (Fin n) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) :
    HasLaw (fun ω ↦ A *ᵥ corrRayleighVec β R (z ω))
      (properComplexGaussianMeasure 0 ((β : ℂ) • (A * R * Aᴴ))) P := by
  let L : Matrix (Fin d) (Fin n) ℂ := (Real.sqrt β : ℂ) • (A * CFC.sqrt R)
  have h := hz.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  have hcov : L * (1 : Matrix (Fin n) (Fin n) ℂ) * Lᴴ = (β : ℂ) • (A * R * Aᴴ) := by
    have hmid : (A * CFC.sqrt R) * (A * CFC.sqrt R)ᴴ = A * R * Aᴴ := by
      rw [Matrix.conjTranspose_mul, (sqrt_isHermitian_loc R).eq]
      calc A * CFC.sqrt R * (CFC.sqrt R * Aᴴ)
          = A * (CFC.sqrt R * CFC.sqrt R) * Aᴴ := by simp only [Matrix.mul_assoc]
        _ = A * R * Aᴴ := by rw [sqrt_mul_self_loc hR]
    rw [Matrix.mul_one]
    simp only [L, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hβ,
      hmid]
  have heq : (fun ω ↦ L *ᵥ z ω + 0) = fun ω ↦ A *ᵥ corrRayleighVec β R (z ω) := by
    ext ω i; simp [L, corrRayleighVec_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec]
  rw [mulVec_zero, add_zero, hcov, heq] at h; exact h

theorem hasLaw_corrRayleighVec_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {z : Ω → Fin m → ℂ} (hz : HasLaw z (properComplexGaussianMeasure 0 1) P)
    {β : ℝ} (hβ : 0 ≤ β) {R : Matrix (Fin m) (Fin m) ℂ} (hR : R.PosSemidef) :
    HasLaw (fun ω ↦ corrRayleighVec β R (z ω))
      (properComplexGaussianMeasure 0 ((β : ℂ) • R)) P := by
  simpa only [Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
    hasLaw_mulVec_corrRayleighVec_local hz (1 : Matrix (Fin m) (Fin m) ℂ) hβ hR

theorem integral_quadForm_add_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {τ : Ω → Ω} (hτ : MeasurePreserving τ P P) {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) {u v : Ω → Fin m → ℂ}
    (hu : AllMomentsLpVec P u) (hv : AllMomentsLpVec P v)
    (hodd : ∀ ω, (star (u (τ ω)) ⬝ᵥ (M *ᵥ v (τ ω))).re = -(star (u ω) ⬝ᵥ (M *ᵥ v ω)).re) :
    ∫ ω, (star (u ω + v ω) ⬝ᵥ (M *ᵥ (u ω + v ω))).re ∂P =
      (∫ ω, (star (u ω) ⬝ᵥ (M *ᵥ u ω)).re ∂P) +
        (∫ ω, (star (v ω) ⬝ᵥ (M *ᵥ v ω)).re ∂P) := by
  have hint_quad {x y : Ω → Fin m → ℂ} (hx : AllMomentsLpVec P x) (hy : AllMomentsLpVec P y) :
      AllMomentsLp P (fun ω ↦ star (x ω) ⬝ᵥ (M *ᵥ y ω)) :=
    hx.star_dotProduct ((allMomentsLpMat_const M).mulVec hy)
  have hpt (ω : Ω) : (star (u ω + v ω) ⬝ᵥ (M *ᵥ (u ω + v ω))).re =
      ((star (u ω) ⬝ᵥ (M *ᵥ u ω)).re + (star (v ω) ⬝ᵥ (M *ᵥ v ω)).re) +
        2 * (star (u ω) ⬝ᵥ (M *ᵥ v ω)).re := by
    have hsym : (star (v ω) ⬝ᵥ (M *ᵥ u ω)).re = (star (u ω) ⬝ᵥ (M *ᵥ v ω)).re := by
      rw [show star (v ω) ⬝ᵥ (M *ᵥ u ω) = star (star (u ω) ⬝ᵥ (M *ᵥ v ω)) from by
        rw [star_dotProduct, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec],
        RCLike.star_def, Complex.conj_re]
    rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Complex.add_re, Complex.add_re, Complex.add_re, hsym]; ring
  have ic := (hint_quad hu hv).integrable_re
  have iu := (hint_quad hu hu).integrable_re
  have iv := (hint_quad hv hv).integrable_re
  simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ (star (u ω) ⬝ᵥ (M *ᵥ u ω)).re + (star (v ω) ⬝ᵥ (M *ᵥ v ω)).re)
      (g := fun ω ↦ 2 * (star (u ω) ⬝ᵥ (M *ᵥ v ω)).re) (iu.add iv) (ic.const_mul 2),
    integral_add (f := fun ω ↦ (star (u ω) ⬝ᵥ (M *ᵥ u ω)).re)
      (g := fun ω ↦ (star (v ω) ⬝ᵥ (M *ᵥ v ω)).re) iu iv,
    integral_const_mul, integral_eq_zero_of_measurePreserving_neg hτ ic.aestronglyMeasurable hodd,
    mul_zero, add_zero]

theorem integral_norm_sq_finset_sum_of_odd {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (τ : Fin K → Ω → Ω)
    (hτ : ∀ i, MeasurePreserving (τ i) P P) {g : Fin K → Ω → ℂ}
    (hg : ∀ i, AllMomentsLp P (g i)) (hodd : ∀ i ω, g i (τ i ω) = -g i ω)
    (heven : ∀ i j ω, j ≠ i → g j (τ i ω) = g j ω) :
    ∫ ω, ‖∑ i : Fin K, g i ω‖ ^ 2 ∂P = ∑ i : Fin K, ∫ ω, ‖g i ω‖ ^ 2 ∂P := by
  have hs (s : Finset (Fin K)) :
      ∫ ω, ‖∑ i ∈ s, g i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖g i ω‖ ^ 2 ∂P := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_norm_sq_add_of_measurePreserving (hτ a) (hg a)
          (allMomentsLp_finset_sum s fun j _ ↦ hg j) fun ω ↦ ?_, ih]
      have hs_eq : (∑ j ∈ s, g j (τ a ω)) = ∑ j ∈ s, g j ω :=
        Finset.sum_congr rfl fun j hj ↦ heven a j ω (ne_of_mem_of_not_mem hj ha)
      rw [hodd a ω, hs_eq, neg_mul, Complex.neg_re]
  exact hs Finset.univ

theorem measurePreserving_gaussChannel_neg_f {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ) (i : Fin K) :
    MeasurePreserving (fun ω : GaussChannelSample M N Q K ↦
        (ω.1, ω.2.1, ω.2.2.1, fun j ↦ if j = i then -ω.2.2.2.1 j else ω.2.2.2.1 j, ω.2.2.2.2))
      (gaussChannelMeasure N Rbsi Rrsk) (gaussChannelMeasure N Rbsi Rrsk) := by
  rw [gaussChannelMeasure_def]
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    ((MeasurePreserving.id _).prod ((measurePreserving_neg_pi_coord Rbsi i).prod
      (MeasurePreserving.id _))))

theorem measurePreserving_fastFading_neg_user {M N Q K : ℕ} (i : Fin K) :
    MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
        (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
          fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
          ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p))
      (fastFadingMeasure M N Q K) (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  exact (MeasurePreserving.id _).prod ((measurePreserving_neg_row_stdComplexGaussian i).prod
    ((measurePreserving_neg_row_stdComplexGaussian i).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod (measurePreserving_neg_row_stdComplexGaussian i)))))

private lemma allMomentsLpMat_fastFadingHBR {M N Q K : ℕ} (βBR : ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) :
    AllMomentsLpMat (fastFadingMeasure M N Q K) (fastFadingHBR (N := N) (K := K) βBR Rbs Rr) :=
  allMomentsLpMat_corrRayleigh (hasLaw_fastFading_ZBR M N Q K) βBR Rbs Rr

private lemma allMomentsLpMat_fastFadingHBS {M N Q K : ℕ} (βBS : ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ) :
    AllMomentsLpMat (fastFadingMeasure M N Q K) (fastFadingHBS (Q := Q) (K := K) βBS Rbs Rris) :=
  (allMomentsLpMat_iff _ _).mpr fun i j ↦ by
    simpa only [fastFadingHBS_def] using
      (allMomentsLpMat_iff _ _).mp
        (allMomentsLpMat_corrRayleigh (hasLaw_fastFading_ZBS M N Q K) βBS Rbs Rris) i j

private lemma allMomentsLpMat_fastFadingHSR {M N Q K : ℕ} (βSR : ℝ)
    (Rris : Matrix (Fin N) (Fin N) ℂ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) :
    AllMomentsLpMat (fastFadingMeasure M N Q K) (fastFadingHSR (M := M) (K := K) βSR Rris Rr) :=
  (allMomentsLpMat_iff _ _).mpr fun i j ↦ by
    simpa only [fastFadingHSR_def] using
      (allMomentsLpMat_iff _ _).mp
        (allMomentsLpMat_corrRayleigh (hasLaw_fastFading_ZSR M N Q K) βSR Rris Rr) i j

/-! ### 3. Theorem 1 (`\label{Theorem1}`, `\label{SINR10}`, Appendix A) -/

private lemma hasLaw_id_fn {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    HasLaw (fun x ↦ x) μ μ := ⟨aemeasurable_id, Measure.map_id⟩

private lemma theorem1_gauss_t1_val {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) {βBR : ℝ} (hBR : 0 ≤ βBR)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) (wz : Fin Q → ℂ) (i : Fin K) :
    ∫ ω : GaussChannelSample M N Q K, ‖star wz ⬝ᵥ
        ((corrRayleighMatrix βBR Rbs (Matrix.of fun a b ↦ ω.2.1 (a, b)) Rr)ᴴ *ᵥ
          ω.2.2.2.1 i)‖ ^ 2 ∂gaussChannelMeasure N Rbsi Rrsk =
      βBR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re * ((Rbsi i * Rbs).trace).re := by
  let P2 : Measure ((Fin M × Fin Q → ℂ) × (Fin M → ℂ)) :=
    (properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 (Rbsi i))
  have hLaw : HasLaw (fun ω : GaussChannelSample M N Q K ↦ (ω.2.1, ω.2.2.2.1 i)) P2
      (gaussChannelMeasure N Rbsi Rrsk) := by
    rw [gaussChannelMeasure_def]
    let P1 := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
    let P2' := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
    let P3 := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
    let P4 := Measure.pi fun j ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi j)
    let P5 := properComplexGaussianMeasure (0 : Fin Q → ℂ) Rrsk
    have hp : MeasurePreserving (fun ω : GaussChannelSample M N Q K ↦ (ω.2.1, ω.2.2.2.1))
        (P1.prod (P2'.prod (P3.prod (P4.prod P5)))) (P2'.prod P4) :=
      ((MeasurePreserving.id P2').prod (measurePreserving_fst.comp measurePreserving_snd)).comp
        measurePreserving_snd
    exact ((MeasurePreserving.id P2').prod (measurePreserving_eval _ i) |>.comp hp).hasLaw
  let φ (q : (Fin M × Fin Q → ℂ) × (Fin M → ℂ)) : ℝ :=
    ‖star wz ⬝ᵥ ((corrRayleighMatrix βBR Rbs (Matrix.of fun a b ↦ q.1 (a, b)) Rr)ᴴ *ᵥ q.2)‖ ^ 2
  have hφ_int : Integrable φ P2 := by
    have hp1 : HasLaw Prod.fst (properComplexGaussianMeasure 0 1) P2 :=
      MeasurePreserving.hasLaw measurePreserving_fst
    have hp2 : HasLaw Prod.snd (properComplexGaussianMeasure 0 (Rbsi i)) P2 :=
      MeasurePreserving.hasLaw measurePreserving_snd
    have hm1 := (allMomentsLpMat_corrRayleigh hp1 βBR Rbs Rr).conjTranspose
    have hm2 : AllMomentsLpVec P2 Prod.snd :=
      (allMomentsLpVec_iff P2 Prod.snd).mpr fun m ↦ allMomentsLp_coord hp2 m
    have hwz : AllMomentsLpVec P2 (fun _ ↦ wz) :=
      (allMomentsLpVec_iff P2 (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
    exact (hwz.star_dotProduct (hm1.mulVec hm2)).integrable_norm_sq
  change ∫ ω, (φ ∘ fun ω ↦ (ω.2.1, ω.2.2.2.1 i)) ω ∂gaussChannelMeasure N Rbsi Rrsk = _
  rw [hLaw.integral_comp hφ_int.aestronglyMeasurable, integral_prod_symm _ hφ_int]
  have hin (v : Fin M → ℂ) : ∫ z : Fin M × Fin Q → ℂ, φ (z, v) ∂properComplexGaussianMeasure 0 1 =
      βBR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re * (star v ⬝ᵥ (Rbs *ᵥ v)).re :=
    integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1)) hBR hRbs hRr wz v
  simp_rw [hin, integral_const_mul]; congr 1
  have hLawB := hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi i))
  have hint := hLawB.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure Rbs
  have hre := congrArg Complex.re
    (hLawB.integral_star_dotProduct_mulVec_properComplexGaussianMeasure (hRbsi i) Rbs)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re,
    Matrix.trace_mul_comm] at hre
  exact hre

private lemma theorem1_gauss_t2_val {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) {βBS βSR : ℝ} (hBS : 0 ≤ βBS) (hSR : 0 ≤ βSR)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) (Φrad : Matrix (Fin N) (Fin N) ℂ)
    (wz : Fin Q → ℂ) (i : Fin K) :
    ∫ ω : GaussChannelSample M N Q K, ‖star wz ⬝ᵥ
        (((corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ ω.2.2.1 (a, b)) Rr)ᴴ * Φradᴴ *
          (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ ω.1 (a, b)) Rris)ᴴ) *ᵥ
          ω.2.2.2.1 i)‖ ^ 2 ∂gaussChannelMeasure N Rbsi Rrsk =
      βBS * βSR * risQuadTrace Rris Φrad * (star wz ⬝ᵥ (Rr *ᵥ wz)).re *
        ((Rbsi i * Rbs).trace).re := by
  let Q₁ := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
  let Q₂ := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let Q₃ := properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi i)
  let P23 : Measure ((Fin M × Fin N → ℂ) × (Fin M → ℂ)) := Q₂.prod Q₃
  have : IsProbabilityMeasure P23 := Measure.prod.instIsProbabilityMeasure Q₂ Q₃
  have : SFinite Q₂ := inferInstance
  have : SFinite Q₃ := inferInstance
  have : SFinite P23 := Measure.prod.instSFinite (μ := Q₂) (ν := Q₃)
  let P3 : Measure ((Fin N × Fin Q → ℂ) × (Fin M × Fin N → ℂ) × (Fin M → ℂ)) := Q₁.prod P23
  have hLaw : HasLaw (fun ω : GaussChannelSample M N Q K ↦ (ω.2.2.1, (ω.1, ω.2.2.2.1 i)))
      P3 (gaussChannelMeasure N Rbsi Rrsk) := by
    rw [gaussChannelMeasure_def]
    let P1 := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
    let P2 := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
    let P3' := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
    let P4 := Measure.pi fun j ↦ properComplexGaussianMeasure (0 : Fin M → ℂ) (Rbsi j)
    let P5 := properComplexGaussianMeasure (0 : Fin Q → ℂ) Rrsk
    have hp : MeasurePreserving (fun ω : GaussChannelSample M N Q K ↦ (ω.1, (ω.2.2.1, ω.2.2.2.1)))
        (P1.prod (P2.prod (P3'.prod (P4.prod P5)))) (P1.prod (P3'.prod P4)) :=
      (MeasurePreserving.id P1).prod
        (((MeasurePreserving.id P3').prod measurePreserving_fst).comp measurePreserving_snd)
    have hsw : MeasurePreserving (fun q : (Fin M × Fin N → ℂ) × (Fin N × Fin Q → ℂ) ×
        (Fin K → Fin M → ℂ) ↦ (q.2.1, (q.1, q.2.2)))
        (P1.prod (P3'.prod P4)) (P3'.prod (P1.prod P4)) :=
      ((MeasureTheory.measurePreserving_prodAssoc P3' P1 P4).comp
        ((MeasureTheory.Measure.measurePreserving_swap (μ := P1) (ν := P3')).prod
          (MeasurePreserving.id P4))).comp
        (MeasureTheory.measurePreserving_prodAssoc P1 P3' P4).symm
    exact (((MeasurePreserving.id P3').prod ((MeasurePreserving.id P1).prod
      (measurePreserving_eval _ i))).comp (hsw.comp hp)).hasLaw
  let φ (q : (Fin N × Fin Q → ℂ) × (Fin M × Fin N → ℂ) × (Fin M → ℂ)) : ℝ :=
    ‖star wz ⬝ᵥ (((corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ q.1 (a, b)) Rr)ᴴ *
      Φradᴴ * (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ q.2.1 (a, b)) Rris)ᴴ) *ᵥ
      q.2.2)‖ ^ 2
  have hφ_int : Integrable φ P3 := by
    have hp1 : HasLaw Prod.fst Q₁ P3 := MeasurePreserving.hasLaw measurePreserving_fst
    have hp2 : HasLaw (fun q : (Fin N × Fin Q → ℂ) × (Fin M × Fin N → ℂ) × (Fin M → ℂ) ↦
        q.2.1) Q₂ P3 :=
      (measurePreserving_fst.comp measurePreserving_snd).hasLaw
    have hp3 : HasLaw (fun q : (Fin N × Fin Q → ℂ) × (Fin M × Fin N → ℂ) × (Fin M → ℂ) ↦
        q.2.2) Q₃ P3 :=
      (measurePreserving_snd.comp measurePreserving_snd).hasLaw
    have hSR3 := (allMomentsLpMat_corrRayleigh hp1 βSR Rris Rr).conjTranspose
    have hBS3 := (allMomentsLpMat_corrRayleigh hp2 βBS Rbs Rris).conjTranspose
    have hf3 : AllMomentsLpVec P3 (fun q ↦ q.2.2) :=
      (allMomentsLpVec_iff P3 (fun q ↦ q.2.2)).mpr fun m ↦ allMomentsLp_coord hp3 m
    have hwz : AllMomentsLpVec P3 (fun _ ↦ wz) :=
      (allMomentsLpVec_iff P3 (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
    exact (hwz.star_dotProduct
      (((hSR3.mul (allMomentsLpMat_const Φradᴴ)).mul hBS3).mulVec hf3)).integrable_norm_sq
  change ∫ ω, (φ ∘ fun ω ↦ (ω.2.2.1, (ω.1, ω.2.2.2.1 i))) ω ∂gaussChannelMeasure N Rbsi Rrsk = _
  rw [hLaw.integral_comp hφ_int.aestronglyMeasurable, integral_prod_symm _ hφ_int]
  let Mrad : Matrix (Fin N) (Fin N) ℂ := Φrad * Rris * Φradᴴ
  have hMrad : Mrad.PosSemidef := hRris.mul_mul_conjTranspose_same Φrad
  have hin1 (p : (Fin M × Fin N → ℂ) × (Fin M → ℂ)) :
      ∫ zSR : Fin N × Fin Q → ℂ, φ (zSR, p) ∂Q₁ =
        βSR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re *
          (star ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ p.2) ⬝ᵥ
            (Mrad *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b))
              Rris)ᴴ *ᵥ p.2))).re := by
    let u := Φradᴴ *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ
      p.2)
    have hu : ∀ zSR, φ (zSR, p) = ‖star wz ⬝ᵥ
        ((corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ zSR (a, b)) Rr)ᴴ *ᵥ u)‖ ^ 2 :=
      fun zSR ↦ by simp [φ, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp_rw [hu]
    rw [integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose
      (hasLaw_id_fn Q₁) hSR hRris hRr wz u]
    congr 1; simp only [u, Matrix.star_mulVec, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Mrad,
      Matrix.mul_assoc]
  simp_rw [hin1, integral_const_mul]
  let ψ (p : (Fin M × Fin N → ℂ) × (Fin M → ℂ)) : ℝ :=
    (star ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ p.2) ⬝ᵥ
      (Mrad *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ p.2))).re
  have hψ_int : Integrable ψ P23 := by
    have hp1 : HasLaw Prod.fst Q₂ P23 := MeasurePreserving.hasLaw measurePreserving_fst
    have hp2 : HasLaw Prod.snd Q₃ P23 := MeasurePreserving.hasLaw measurePreserving_snd
    have hBS23 := (allMomentsLpMat_corrRayleigh hp1 βBS Rbs Rris).conjTranspose
    have hf23 : AllMomentsLpVec P23 Prod.snd :=
      (allMomentsLpVec_iff P23 Prod.snd).mpr fun m ↦ allMomentsLp_coord hp2 m
    exact ((hBS23.mulVec hf23).star_dotProduct
      ((allMomentsLpMat_const Mrad).mulVec (hBS23.mulVec hf23))).integrable_re
  change βSR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re * ∫ p, ψ p ∂P23 = _
  rw [integral_prod_symm _ hψ_int]
  have hin2 (v : Fin M → ℂ) :
      ∫ zBS : Fin M × Fin N → ℂ, ψ (zBS, v) ∂Q₂ =
        βBS * risQuadTrace Rris Φrad * (star v ⬝ᵥ (Rbs *ᵥ v)).re := by
    rw [integral_dotProduct_corrRayleighMatrix_conjTranspose_mul
      (hasLaw_id_fn Q₂) hBS hRbs hRris hMrad v]
    congr 2; rw [risQuadTrace_def]; simp only [Mrad, Matrix.mul_assoc]
  simp_rw [hin2, integral_const_mul]
  have hLawB := hasLaw_id_fn Q₃
  have hint := hLawB.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure Rbs
  have hre := congrArg Complex.re
    (hLawB.integral_star_dotProduct_mulVec_properComplexGaussianMeasure (hRbsi i) Rbs)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re,
    Matrix.trace_mul_comm] at hre
  rw [hre]; ring

/-- **Theorem 1 (`\label{Theorem1}`, Gaussian-equivalent model)**: exact closed-form radar SINR
under `gaussChannelMeasure N Rbsi Rrsk`. -/
theorem theorem1_radarSINR_gauss {M N Q K : ℕ}
    (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ) (Rrsk : Matrix (Fin Q) (Fin Q) ℂ)
    (hRbsi : ∀ i, (Rbsi i).PosSemidef) {βBR βBS βSR : ℝ} (hBR : 0 ≤ βBR)
    (hBS : 0 ≤ βBS) (hSR : 0 ≤ βSR) {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef) (Φrad : Matrix (Fin N) (Fin N) ℂ)
    (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (lamBar ρ σrSq : ℝ) :
    stochRadarSINR (gaussChannelMeasure N Rbsi Rrsk) wz uBarz az αz lamBar ρ σrSq
      (fun ω ↦ corrRayleighMatrix βBR Rbs (Matrix.of fun a b ↦ ω.2.1 (a, b)) Rr)
      (fun ω ↦ corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ ω.2.2.1 (a, b)) Rr)
      (fun ω ↦ corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ ω.1 (a, b)) Rris)
      Φrad (fun i ω ↦ ω.2.2.2.1 i) =
      closedFormRadarSINR wz uBarz az αz σrSq
        (radarInterfMatrix lamBar ρ Rbsi Rbs βBR (βBS * βSR) Rris Φrad Rr) := by
  let P := gaussChannelMeasure N Rbsi Rrsk
  let HBR (ω : GaussChannelSample M N Q K) :=
    corrRayleighMatrix βBR Rbs (Matrix.of fun a b ↦ ω.2.1 (a, b)) Rr
  let HSR (ω : GaussChannelSample M N Q K) :=
    corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ ω.2.2.1 (a, b)) Rr
  let HBS (ω : GaussChannelSample M N Q K) :=
    corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ ω.1 (a, b)) Rris
  have hmBR : AllMomentsLpMat P HBR :=
    allMomentsLpMat_corrRayleigh (hasLaw_gaussChannel_ZBR N Rbsi Rrsk) βBR Rbs Rr
  have hmSR : AllMomentsLpMat P HSR :=
    allMomentsLpMat_corrRayleigh (hasLaw_gaussChannel_ZSR N Rbsi Rrsk) βSR Rris Rr
  have hmBS : AllMomentsLpMat P HBS :=
    allMomentsLpMat_corrRayleigh (hasLaw_gaussChannel_ZBS N Rbsi Rrsk) βBS Rbs Rris
  have hmf (i : Fin K) : AllMomentsLpVec P (fun ω ↦ ω.2.2.2.1 i) :=
    (allMomentsLpVec_iff P (fun ω ↦ ω.2.2.2.1 i)).mpr fun m ↦
      allMomentsLp_coord (hasLaw_gaussChannel_f_coord N Rbsi Rrsk i) m
  have hwz : AllMomentsLpVec P (fun _ ↦ wz) :=
    (allMomentsLpVec_iff P (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
  let t1 (i : Fin K) (ω : GaussChannelSample M N Q K) : ℂ :=
    star wz ⬝ᵥ ((HBR ω)ᴴ *ᵥ ω.2.2.2.1 i)
  let t2 (i : Fin K) (ω : GaussChannelSample M N Q K) : ℂ :=
    star wz ⬝ᵥ (((HSR ω)ᴴ * Φradᴴ * (HBS ω)ᴴ) *ᵥ ω.2.2.2.1 i)
  have ht1 (i : Fin K) : AllMomentsLp P (t1 i) :=
    hwz.star_dotProduct (hmBR.conjTranspose.mulVec (hmf i))
  have ht2 (i : Fin K) : AllMomentsLp P (t2 i) :=
    hwz.star_dotProduct (((hmSR.conjTranspose.mul (allMomentsLpMat_const Φradᴴ)).mul
      hmBS.conjTranspose).mulVec (hmf i))
  let F1 (ω : GaussChannelSample M N Q K) : ℂ := ∑ i : Fin K, t1 i ω
  let F2 (ω : GaussChannelSample M N Q K) : ℂ := ∑ i : Fin K, t2 i ω
  have hsplit_fun (ω : GaussChannelSample M N Q K) :
      star wz ⬝ᵥ (((HBR ω)ᴴ + (HSR ω)ᴴ * Φradᴴ * (HBS ω)ᴴ) *ᵥ ∑ i : Fin K, ω.2.2.2.1 i) =
        F1 ω + F2 ω := by
    simp only [Matrix.add_mulVec, dotProduct_add, F1, F2, t1, t2, Matrix.mulVec_sum, dotProduct_sum,
      Finset.sum_add_distrib]
  have hτBR : MeasurePreserving (fun ω : GaussChannelSample M N Q K ↦
      (ω.1, -ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)) P P := by
    rw [show P = _ from gaussChannelMeasure_def N Rbsi Rrsk]
    exact (MeasurePreserving.id _).prod ((measurePreserving_neg_gaussian 1).prod
      (MeasurePreserving.id _))
  have hsum_add : ∫ ω, ‖F1 ω + F2 ω‖ ^ 2 ∂P = (∫ ω, ‖F1 ω‖ ^ 2 ∂P) + ∫ ω, ‖F2 ω‖ ^ 2 ∂P :=
    integral_norm_sq_add_of_measurePreserving hτBR (allMomentsLp_finset_sum _ fun i _ ↦ ht1 i)
      (allMomentsLp_finset_sum _ fun i _ ↦ ht2 i) fun ω ↦ by
      have hHBR : HBR (ω.1, -ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2) = -HBR ω := by
        simp only [HBR, corrRayleighMatrix_def]
        rw [show (Matrix.of fun a b ↦ (-ω.2.1) (a, b)) = -Matrix.of fun a b ↦ ω.2.1 (a, b)
          from rfl, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
      have hF1 : F1 (ω.1, -ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2) = -F1 ω := by
        simp only [F1, t1, hHBR, Matrix.conjTranspose_neg, Matrix.neg_mulVec, dotProduct_neg,
          Finset.sum_neg_distrib]
      have hF2 : F2 (ω.1, -ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2) = F2 ω := rfl
      rw [hF1, hF2, neg_mul, Complex.neg_re]
  have hF1_sum : ∫ ω, ‖F1 ω‖ ^ 2 ∂P = ∑ i : Fin K, ∫ ω, ‖t1 i ω‖ ^ 2 ∂P :=
    integral_norm_sq_finset_sum_of_odd _ (measurePreserving_gaussChannel_neg_f Rbsi Rrsk) ht1
      (fun i ω ↦ by simp [t1, HBR, Matrix.mulVec_neg, dotProduct_neg])
      (fun i j ω hji ↦ by simp [t1, HBR, hji])
  have hF2_sum : ∫ ω, ‖F2 ω‖ ^ 2 ∂P = ∑ i : Fin K, ∫ ω, ‖t2 i ω‖ ^ 2 ∂P :=
    integral_norm_sq_finset_sum_of_odd _ (measurePreserving_gaussChannel_neg_f Rbsi Rrsk) ht2
      (fun i ω ↦ by simp [t2, HSR, HBS, Matrix.mulVec_neg, dotProduct_neg])
      (fun i j ω hji ↦ by simp [t2, HSR, HBS, hji])
  rw [stochRadarSINR_def, closedFormRadarSINR_def]; congr 1; congr 1
  dsimp only [HBR, HSR, HBS] at hsplit_fun
  simp_rw [hsplit_fun]
  rw [hsum_add, hF1_sum, hF2_sum]
  simp_rw [show ∀ i, ∫ ω, ‖t1 i ω‖ ^ 2 ∂P = _ from
      fun i ↦ theorem1_gauss_t1_val Rbsi Rrsk hRbsi hBR hRbs hRr wz i,
    show ∀ i, ∫ ω, ‖t2 i ω‖ ^ 2 ∂P = _ from
      fun i ↦ theorem1_gauss_t2_val Rbsi Rrsk hRbsi hBS hSR hRbs hRris hRr Φrad wz i,
    radarInterfMatrix_def, radarInterfScale_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
  ring

private lemma hasLaw_fastFading_ZBR_proj123 (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ (ω.2.2.2.1, (ω.1, (ω.2.1, ω.2.2.1))))
      ((properComplexGaussianMeasure 0 1).prod ((properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))))
      (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  let P1 := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let P2 := properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1
  let P3 := properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1
  let P4 := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
  let P5 := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
  let P6 := properComplexGaussianMeasure (0 : Fin K × Fin Q → ℂ) 1
  have hp : MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
      (ω.1, (ω.2.1, (ω.2.2.1, ω.2.2.2.1))))
      (P1.prod (P2.prod (P3.prod (P4.prod (P5.prod P6))))) (P1.prod (P2.prod (P3.prod P4))) :=
    (MeasurePreserving.id P1).prod ((MeasurePreserving.id P2).prod
      ((MeasurePreserving.id P3).prod (measurePreserving_fst (μ := P4) (ν := P5.prod P6))))
  have ha1 : MeasurePreserving (fun c : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) × (Fin M × Fin Q → ℂ) ↦ (c.1, ((c.2.1, c.2.2.1), c.2.2.2)))
      (P1.prod (P2.prod (P3.prod P4))) (P1.prod ((P2.prod P3).prod P4)) :=
    (MeasurePreserving.id P1).prod (MeasureTheory.measurePreserving_prodAssoc P2 P3 P4).symm
  have ha2 : MeasurePreserving (fun c : (Fin M × Fin N → ℂ) ×
      ((Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) × (Fin M × Fin Q → ℂ) ↦
      ((c.1, (c.2.1.1, c.2.1.2)), c.2.2))
      (P1.prod ((P2.prod P3).prod P4)) ((P1.prod (P2.prod P3)).prod P4) :=
    (MeasureTheory.measurePreserving_prodAssoc P1 (P2.prod P3) P4).symm
  exact ((MeasureTheory.Measure.measurePreserving_swap
    (μ := P1.prod (P2.prod P3)) (ν := P4)).comp (ha2.comp (ha1.comp hp))).hasLaw

private lemma hasLaw_fastFading_ZSR_proj123 (M N Q K : ℕ) :
    HasLaw (fun ω : FastFadingSample M N Q K ↦ (ω.2.2.2.2.1, (ω.1, (ω.2.1, ω.2.2.1))))
      ((properComplexGaussianMeasure 0 1).prod ((properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))))
      (fastFadingMeasure M N Q K) := by
  rw [fastFadingMeasure_def]
  let P1 := properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1
  let P2 := properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1
  let P3 := properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1
  let P4 := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
  let P5 := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
  let P6 := properComplexGaussianMeasure (0 : Fin K × Fin Q → ℂ) 1
  have h45 : MeasurePreserving (fun c : (Fin M × Fin Q → ℂ) × (Fin N × Fin Q → ℂ) ×
      (Fin K × Fin Q → ℂ) ↦ c.2.1) (P4.prod (P5.prod P6)) P5 :=
    measurePreserving_fst.comp measurePreserving_snd
  have hp : MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
      (ω.1, (ω.2.1, (ω.2.2.1, ω.2.2.2.2.1))))
      (P1.prod (P2.prod (P3.prod (P4.prod (P5.prod P6))))) (P1.prod (P2.prod (P3.prod P5))) :=
    (MeasurePreserving.id P1).prod ((MeasurePreserving.id P2).prod
      ((MeasurePreserving.id P3).prod h45))
  have ha1 : MeasurePreserving (fun c : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) × (Fin N × Fin Q → ℂ) ↦ (c.1, ((c.2.1, c.2.2.1), c.2.2.2)))
      (P1.prod (P2.prod (P3.prod P5))) (P1.prod ((P2.prod P3).prod P5)) :=
    (MeasurePreserving.id P1).prod (MeasureTheory.measurePreserving_prodAssoc P2 P3 P5).symm
  have ha2 : MeasurePreserving (fun c : (Fin M × Fin N → ℂ) ×
      ((Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) × (Fin N × Fin Q → ℂ) ↦
      ((c.1, (c.2.1.1, c.2.1.2)), c.2.2))
      (P1.prod ((P2.prod P3).prod P5)) ((P1.prod (P2.prod P3)).prod P5) :=
    (MeasureTheory.measurePreserving_prodAssoc P1 (P2.prod P3) P5).symm
  exact ((MeasureTheory.Measure.measurePreserving_swap
    (μ := P1.prod (P2.prod P3)) (ν := P5)).comp (ha2.comp (ha1.comp hp))).hasLaw

private lemma theorem1_cascaded_quad_effBS {M N Q K : ℕ}
    (βBk : Fin K → ℝ) (hBk : ∀ i, 0 ≤ βBk i) (βBS : ℝ) (hBS : 0 ≤ βBS)
    (βSk : Fin K → ℝ) (hSk : ∀ i, 0 ≤ βSk i)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion) (i : Fin K) :
    let P123 : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :=
      (properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
    let f123 := fun q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
      effBSCond βBk βBS βSk Rbs Rris Φ w i q.1 (fun m ↦ q.2.1 (i, m), fun n ↦ q.2.2 (i, n))
    ∫ q, (star (f123 q) ⬝ᵥ (Rbs *ᵥ f123 q)).re ∂P123 =
      ((covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i)) * Rbs).trace).re := by
  intro P123 f123
  have hm := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w i
  have hcov (m₁ m₂ : Fin M) : ∫ q, f123 q m₁ * star (f123 q m₂) ∂P123 =
      covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i)) m₁ m₂ := by
    have hint := (((allMomentsLpVec_iff P123 f123).mp hm m₁).mul
      ((allMomentsLpVec_iff P123 f123).mp hm m₂).conj).integrable.aestronglyMeasurable
    rw [← (hasLaw_proj123 M N Q K).integral_comp hint]
    simpa only [Function.comp_def, f123, fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def,
      effBSCond_def, condG_def] using
      integral_fastFadingEffBS_mul_star (Q := Q) Φ w i (hBk i) hBS (hSk i) hRbs hRris m₁ m₂
  have hintq : Integrable (fun q ↦ star (f123 q) ⬝ᵥ (Rbs *ᵥ f123 q)) P123 :=
    (hm.star_dotProduct ((allMomentsLpMat_const Rbs).mulVec hm)).integrable
  have hre := congrArg Complex.re (show ∫ q, star (f123 q) ⬝ᵥ (Rbs *ᵥ f123 q) ∂P123 =
      (covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i)) * Rbs).trace from by
    have hexp (q) : star (f123 q) ⬝ᵥ (Rbs *ᵥ f123 q) =
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, Rbs m₁ m₂ * (f123 q m₂ * star (f123 q m₁)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_finsetSum Finset.univ fun m₁ _ ↦ integrable_finsetSum Finset.univ fun m₂ _ ↦
        ((((allMomentsLpVec_iff P123 f123).mp hm m₂).mul
          ((allMomentsLpVec_iff P123 f123).mp hm m₁).conj).const_mul (Rbs m₁ m₂)).integrable]
    simp_rw [integral_finsetSum Finset.univ fun m₂ _ ↦
        ((((allMomentsLpVec_iff P123 f123).mp hm _).mul
          ((allMomentsLpVec_iff P123 f123).mp hm _).conj).const_mul _).integrable,
      integral_const_mul, hcov]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [← RCLike.re_eq_complex_re, ← integral_re hintq, RCLike.re_eq_complex_re] at hre
  exact hre

private lemma theorem1_cascaded_t1_val {M N Q K : ℕ}
    (βBk : Fin K → ℝ) (hBk : ∀ i, 0 ≤ βBk i) (βSk : Fin K → ℝ) (hSk : ∀ i, 0 ≤ βSk i)
    {βBR βBS : ℝ} (hBR : 0 ≤ βBR) (hBS : 0 ≤ βBS)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (wz : Fin Q → ℂ) (i : Fin K) :
    ∫ ω : FastFadingSample M N Q K, ‖star wz ⬝ᵥ ((fastFadingHBR βBR Rbs Rr ω)ᴴ *ᵥ
        fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)‖ ^ 2 ∂fastFadingMeasure M N Q K =
      βBR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re *
        ((covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i)) * Rbs).trace).re := by
  let QBR := properComplexGaussianMeasure (0 : Fin M × Fin Q → ℂ) 1
  let P123 : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :=
    (properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
  have : IsProbabilityMeasure ((properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure P123 := Measure.prod.instIsProbabilityMeasure _ _
  have : SFinite P123 := inferInstance
  let f123 := fun q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
    effBSCond βBk βBS βSk Rbs Rris Φ w i q.1 (fun m ↦ q.2.1 (i, m), fun n ↦ q.2.2 (i, n))
  let φ (q : (Fin M × Fin Q → ℂ) ×
      ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ))) : ℝ :=
    ‖star wz ⬝ᵥ ((corrRayleighMatrix βBR Rbs (Matrix.of fun a b ↦ q.1 (a, b)) Rr)ᴴ *ᵥ
      f123 q.2)‖ ^ 2
  have hφ_int : Integrable φ (QBR.prod P123) := by
    have hp1 : HasLaw Prod.fst QBR (QBR.prod P123) := MeasurePreserving.hasLaw measurePreserving_fst
    have hp2 : MeasurePreserving Prod.snd (QBR.prod P123) P123 := measurePreserving_snd
    have hm123 := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w i
    have hmf2 : AllMomentsLpVec (QBR.prod P123) (fun q ↦ f123 q.2) :=
      (allMomentsLpVec_iff (QBR.prod P123) (fun q ↦ f123 q.2)).mpr fun m ↦
        (allMomentsLp_iff (QBR.prod P123) _).mpr fun p hp ↦
          hp2.hasLaw.memLp_comp ((allMomentsLp_iff P123 _).mp
            ((allMomentsLpVec_iff P123 f123).mp hm123 m) p hp)
    have hwz : AllMomentsLpVec (QBR.prod P123) (fun _ ↦ wz) :=
      (allMomentsLpVec_iff (QBR.prod P123) (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
    exact (hwz.star_dotProduct
      ((allMomentsLpMat_corrRayleigh hp1 βBR Rbs Rr).conjTranspose.mulVec hmf2)).integrable_norm_sq
  have hφ_eq (ω : FastFadingSample M N Q K) :
      ‖star wz ⬝ᵥ ((fastFadingHBR βBR Rbs Rr ω)ᴴ *ᵥ
        fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)‖ ^ 2 =
        (φ ∘ fun ω ↦ (ω.2.2.2.1, (ω.1, (ω.2.1, ω.2.2.1)))) ω := by
    simp only [Function.comp_def, φ, fastFadingHBR_def, fastFadingEffBS_def, effChannelBS_def,
      fastFadingHBS_def, f123, effBSCond_def, condG_def]
  simp_rw [hφ_eq]
  rw [(hasLaw_fastFading_ZBR_proj123 M N Q K).integral_comp hφ_int.aestronglyMeasurable,
    integral_prod_symm _ hφ_int]
  have hin (y) : ∫ zBR : Fin M × Fin Q → ℂ, φ (zBR, y) ∂QBR =
      βBR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re * (star (f123 y) ⬝ᵥ (Rbs *ᵥ f123 y)).re :=
    integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose
      (hasLaw_id_fn QBR) hBR hRbs hRr wz (f123 y)
  have hq := theorem1_cascaded_quad_effBS (Q := Q) βBk hBk βBS hBS βSk hSk hRbs hRris Φ w i
  dsimp only at hq
  simp_rw [hin, integral_const_mul]
  rw [hq]

private lemma theorem1_cascaded_t2_u_val {M N K : ℕ}
    (βBk : Fin K → ℝ) (hBk : ∀ i, 0 ≤ βBk i) {βBS : ℝ} (hBS : 0 ≤ βBS)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φrad : Matrix (Fin N) (Fin N) ℂ) (i : Fin K) :
    let P123 : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :=
      (properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
    let Mrad := Φrad * Rris * Φradᴴ
    let u (y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin N → ℂ :=
      (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ
        corrRayleighVec (βBk i) Rbs (fun m ↦ y.2.1 (i, m))
    ∫ y, (star (u y) ⬝ᵥ (Mrad *ᵥ u y)).re ∂P123 =
      βBS * risQuadTrace Rris Φrad * (βBk i * ((Rbs * Rbs).trace).re) := by
  intro P123 Mrad u
  have hMrad : Mrad.PosSemidef := hRris.mul_mul_conjTranspose_same Φrad
  let P12 : Measure ((Fin M × Fin N → ℂ) × (Fin M → ℂ)) :=
    (properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)
  have hL12 : HasLaw (fun y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) ↦ (y.1, fun m ↦ y.2.1 (i, m))) P12 P123 := by
    have hsl := hasLaw_slice_stdComplexGaussian
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1)) i
    have hsmp : MeasurePreserving (fun p : Fin K × Fin M → ℂ ↦ fun m ↦ p (i, m))
        (properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1)
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := ⟨by fun_prop, hsl.map_eq⟩
    have h2 : MeasurePreserving (fun p : (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
        fun m ↦ p.1 (i, m))
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
        (properComplexGaussianMeasure 0 1) :=
      hsmp.comp measurePreserving_fst
    exact ((MeasurePreserving.id _).prod h2).hasLaw
  let χ (p : (Fin M × Fin N → ℂ) × (Fin M → ℂ)) : ℝ :=
    (star ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ
      corrRayleighVec (βBk i) Rbs p.2) ⬝ᵥ
      (Mrad *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.1 (a, b)) Rris)ᴴ *ᵥ
        corrRayleighVec (βBk i) Rbs p.2))).re
  have hχ_int : Integrable χ P12 := by
    have ha1 : HasLaw Prod.fst (properComplexGaussianMeasure 0 1) P12 :=
      MeasurePreserving.hasLaw measurePreserving_fst
    have ha2 : HasLaw Prod.snd (properComplexGaussianMeasure 0 1) P12 :=
      MeasurePreserving.hasLaw measurePreserving_snd
    have hv1 := (allMomentsLpMat_corrRayleigh ha1 βBS Rbs Rris).conjTranspose.mulVec
      (allMomentsLpVec_corrRayleigh ha2 (βBk i) Rbs)
    exact (hv1.star_dotProduct ((allMomentsLpMat_const Mrad).mulVec hv1)).integrable_re
  rw [show (fun y ↦ (star (u y) ⬝ᵥ (Mrad *ᵥ u y)).re) =
      χ ∘ fun y ↦ (y.1, fun m ↦ y.2.1 (i, m)) from rfl,
    hL12.integral_comp hχ_int.aestronglyMeasurable, integral_prod_symm _ hχ_int]
  have hin_z (z : Fin M → ℂ) : ∫ zBS : Fin M × Fin N → ℂ, χ (zBS, z)
      ∂properComplexGaussianMeasure 0 1 =
      βBS * risQuadTrace Rris Φrad * (star (corrRayleighVec (βBk i) Rbs z) ⬝ᵥ
        (Rbs *ᵥ corrRayleighVec (βBk i) Rbs z)).re := by
    dsimp only [χ]
    rw [integral_dotProduct_corrRayleighMatrix_conjTranspose_mul
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1))
      hBS hRbs hRris hMrad _]
    congr 2; rw [risQuadTrace_def]; simp only [Mrad, Matrix.mul_assoc]
  simp_rw [hin_z, integral_const_mul]
  have hzb : ∫ z : Fin M → ℂ, (star (corrRayleighVec (βBk i) Rbs z) ⬝ᵥ
      (Rbs *ᵥ corrRayleighVec (βBk i) Rbs z)).re ∂properComplexGaussianMeasure 0 1 =
      βBk i * ((Rbs * Rbs).trace).re := by
    have hLawB := hasLaw_corrRayleighVec_local
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) (hBk i) hRbs
    have hint := hLawB.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure Rbs
    have hval := hLawB.integral_star_dotProduct_mulVec_properComplexGaussianMeasure
      (hRbs.smul (Complex.nonneg_iff.mpr ⟨hBk i, rfl⟩)) Rbs
    have hre := congrArg Complex.re hval
    rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
    simpa [Matrix.smul_mul] using hre
  rw [hzb]

private lemma theorem1_cascaded_t2_v_val {M N K : ℕ}
    {βBS : ℝ} (hBS : 0 ≤ βBS) (βSk : Fin K → ℝ) (hSk : ∀ i, 0 ≤ βSk i)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (Φrad : Matrix (Fin N) (Fin N) ℂ) (i : Fin K) :
    let P123 : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :=
      (properComplexGaussianMeasure 0 1).prod
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
    let Mrad := Φrad * Rris * Φradᴴ
    let v (y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin N → ℂ :=
      (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ
        ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris * Φ (w i)) *ᵥ
          corrRayleighVec (βSk i) Rris (fun n ↦ y.2.2 (i, n)))
    ∫ y, (star (v y) ⬝ᵥ (Mrad *ᵥ v y)).re ∂P123 =
      βSk i * βBS ^ 2 * (((Rbs * Rbs).trace).re * risQuadTrace Rris Φrad *
        risQuadTrace Rris (Φ (w i)) + ((Rbs.trace).re) ^ 2 *
        (((Rris * Φrad * Rris * Φradᴴ) * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re) := by
  intro P123 Mrad v
  have hMrad : Mrad.PosSemidef := hRris.mul_mul_conjTranspose_same Φrad
  let P13 : Measure ((Fin N → ℂ) × (Fin M × Fin N → ℂ)) :=
    (properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)
  have hL13 : HasLaw (fun y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) ↦ (fun n ↦ y.2.2 (i, n), y.1)) P13 P123 := by
    have hsl := hasLaw_slice_stdComplexGaussian
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)) i
    have hp : MeasurePreserving (fun y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
        (Fin K × Fin N → ℂ) ↦ (y.2.2, y.1)) P123
        ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1)) :=
      MeasureTheory.Measure.measurePreserving_swap.comp
        ((MeasurePreserving.id _).prod measurePreserving_snd)
    exact ((MeasurePreserving.prod ⟨by fun_prop, hsl.map_eq⟩ (MeasurePreserving.id _)).comp
      hp).hasLaw
  let χ (p : (Fin N → ℂ) × (Fin M × Fin N → ℂ)) : ℝ :=
    (star ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.2 (a, b)) Rris)ᴴ *ᵥ
      ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.2 (a, b)) Rris * Φ (w i)) *ᵥ
        corrRayleighVec (βSk i) Rris p.1)) ⬝ᵥ (Mrad *ᵥ
      ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.2 (a, b)) Rris)ᴴ *ᵥ
        ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ p.2 (a, b)) Rris * Φ (w i)) *ᵥ
          corrRayleighVec (βSk i) Rris p.1)))).re
  have hχ_int : Integrable χ P13 := by
    have ha1 : HasLaw Prod.fst (properComplexGaussianMeasure 0 1) P13 :=
      MeasurePreserving.hasLaw measurePreserving_fst
    have ha2 : HasLaw Prod.snd (properComplexGaussianMeasure 0 1) P13 :=
      MeasurePreserving.hasLaw measurePreserving_snd
    have hBS13 := allMomentsLpMat_corrRayleigh ha2 βBS Rbs Rris
    have hv13 := hBS13.conjTranspose.mulVec
      ((hBS13.mul (allMomentsLpMat_const (Φ (w i)))).mulVec
        (allMomentsLpVec_corrRayleigh ha1 (βSk i) Rris))
    exact (hv13.star_dotProduct ((allMomentsLpMat_const Mrad).mulVec hv13)).integrable_re
  rw [show (fun y ↦ (star (v y) ⬝ᵥ (Mrad *ᵥ v y)).re) =
      χ ∘ fun y ↦ (fun n ↦ y.2.2 (i, n), y.1) from rfl,
    hL13.integral_comp hχ_int.aestronglyMeasurable, integral_prod_symm _ hχ_int]
  let Mi : Matrix (Fin N) (Fin N) ℂ := Φ (w i) * Rris * (Φ (w i))ᴴ
  have hMi : Mi.PosSemidef := hRris.mul_mul_conjTranspose_same (Φ (w i))
  have hin_zS (zBS : Fin M × Fin N → ℂ) : ∫ zS : Fin N → ℂ, χ (zS, zBS)
      ∂properComplexGaussianMeasure 0 1 =
      βSk i * (((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mrad *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ) *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mi *
          (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ)).trace).re := by
    let H := corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris
    let Qmat : Matrix (Fin N) (Fin N) ℂ := (Φ (w i))ᴴ * Hᴴ * H * Mrad * Hᴴ * H * Φ (w i)
    have hpt_zS (zS : Fin N → ℂ) : χ (zS, zBS) =
        (star (corrRayleighVec (βSk i) Rris zS) ⬝ᵥ
          (Qmat *ᵥ corrRayleighVec (βSk i) Rris zS)).re := by
      simp only [χ, H, Qmat, Matrix.star_mulVec, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    simp_rw [hpt_zS]
    have hLawS := hasLaw_corrRayleighVec_local
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin N → ℂ) 1)) (hSk i) hRris
    have hint := hLawS.integrable_star_dotProduct_mulVec_properComplexGaussianMeasure Qmat
    have hval := hLawS.integral_star_dotProduct_mulVec_properComplexGaussianMeasure
      (hRris.smul (Complex.nonneg_iff.mpr ⟨hSk i, rfl⟩)) Qmat
    have hre := congrArg Complex.re hval
    rw [← RCLike.re_eq_complex_re, ← integral_re hint, RCLike.re_eq_complex_re] at hre
    rw [hre, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.trace_mul_comm Qmat Rris]
    have htr : (Rris * Qmat).trace =
        ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mrad *
          (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ) *
          (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mi *
            (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ)).trace := by
      calc (Rris * Qmat).trace
          = ((Rris * (Φ (w i))ᴴ * Hᴴ * H * Mrad * Hᴴ * H) * Φ (w i)).trace := by
            simp only [Qmat, Matrix.mul_assoc]
        _ = (Φ (w i) * (Rris * (Φ (w i))ᴴ * Hᴴ * H * Mrad * Hᴴ * H)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Mi * Hᴴ * H * Mrad * Hᴴ) * H).trace := by simp only [Mi, Matrix.mul_assoc]
        _ = (H * (Mi * Hᴴ * H * Mrad * Hᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((H * Mi * Hᴴ) * (H * Mrad * Hᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((H * Mrad * Hᴴ) * (H * Mi * Hᴴ)).trace := Matrix.trace_mul_comm _ _
    rw [htr]
  simp_rw [hin_zS, integral_const_mul]
  have hBS_int : Integrable (fun zBS : Fin M × Fin N → ℂ ↦
      ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mrad *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ) *
        (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris * Mi *
          (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ zBS (a, b)) Rris)ᴴ)).trace)
      (properComplexGaussianMeasure 0 1) := by
    have hH := allMomentsLpMat_corrRayleigh
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1)) βBS Rbs Rris
    exact (((hH.mul (allMomentsLpMat_const Mrad)).mul hH.conjTranspose).mul
      ((hH.mul (allMomentsLpMat_const Mi)).mul hH.conjTranspose)).trace.integrable
  have hsand := congrArg Complex.re
    (integral_trace_sandwich_mul_sandwich_corrRayleighMatrix
      (hasLaw_id_fn (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) 1))
      hBS hBS hRbs hRris Mrad Mi)
  rw [← RCLike.re_eq_complex_re, ← integral_re hBS_int, RCLike.re_eq_complex_re] at hsand
  rw [hsand, ← ofReal_re_trace_mul_of_posSemidef hRbs hRbs, ← ofReal_re_trace_self hRbs,
    ← ofReal_re_trace_mul_of_posSemidef hRris hMrad,
    ← ofReal_re_trace_mul_of_posSemidef hRris hMi,
    ← ofReal_re_trace_sandwich_prod hRris hMrad hMi,
    show (Rris * Mrad).trace.re = risQuadTrace Rris Φrad from by
      rw [risQuadTrace_def]; simp only [Mrad, Matrix.mul_assoc],
    show (Rris * Mi).trace.re = risQuadTrace Rris (Φ (w i)) from by
      rw [risQuadTrace_def]; simp only [Mi, Matrix.mul_assoc]]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Mrad, Mi,
    Matrix.mul_assoc]
  ring

private lemma theorem1_cascaded_t2_val {M N Q K : ℕ}
    (βBk : Fin K → ℝ) (hBk : ∀ i, 0 ≤ βBk i) (βSk : Fin K → ℝ) (hSk : ∀ i, 0 ≤ βSk i)
    {βBS βSR : ℝ} (hBS : 0 ≤ βBS) (hSR : 0 ≤ βSR)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (Φrad : Matrix (Fin N) (Fin N) ℂ) (wz : Fin Q → ℂ) (i : Fin K) :
    ∫ ω : FastFadingSample M N Q K, ‖star wz ⬝ᵥ (((fastFadingHSR βSR Rris Rr ω)ᴴ * Φradᴴ *
        (fastFadingHBS βBS Rbs Rris ω)ᴴ) *ᵥ fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)‖ ^ 2
        ∂fastFadingMeasure M N Q K =
      βSR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re * (βBS * risQuadTrace Rris Φrad *
        (βBk i * ((Rbs * Rbs).trace).re) + βSk i * βBS ^ 2 *
        (((Rbs * Rbs).trace).re * risQuadTrace Rris Φrad * risQuadTrace Rris (Φ (w i)) +
          ((Rbs.trace).re) ^ 2 *
          (((Rris * Φrad * Rris * Φradᴴ) * (Rris * Φ (w i) * Rris * (Φ (w i))ᴴ)).trace).re)) := by
  let QSR := properComplexGaussianMeasure (0 : Fin N × Fin Q → ℂ) 1
  let P123 : Measure ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) :=
    (properComplexGaussianMeasure 0 1).prod
      ((properComplexGaussianMeasure 0 1).prod (properComplexGaussianMeasure 0 1))
  have : IsProbabilityMeasure ((properComplexGaussianMeasure (0 : Fin K × Fin M → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure P123 := Measure.prod.instIsProbabilityMeasure _ _
  have : SFinite P123 := inferInstance
  let f123 := fun q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ) ↦
    effBSCond βBk βBS βSk Rbs Rris Φ w i q.1 (fun m ↦ q.2.1 (i, m), fun n ↦ q.2.2 (i, n))
  let Mrad : Matrix (Fin N) (Fin N) ℂ := Φrad * Rris * Φradᴴ
  have hMrad : Mrad.PosSemidef := hRris.mul_mul_conjTranspose_same Φrad
  let φ (q : (Fin N × Fin Q → ℂ) ×
      ((Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ))) : ℝ :=
    ‖star wz ⬝ᵥ (((corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ q.1 (a, b)) Rr)ᴴ *
      Φradᴴ * (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ q.2.1 (a, b)) Rris)ᴴ) *ᵥ
      f123 q.2)‖ ^ 2
  have hφ_int : Integrable φ (QSR.prod P123) := by
    have hp1 : HasLaw Prod.fst QSR (QSR.prod P123) := MeasurePreserving.hasLaw measurePreserving_fst
    have hp2 : MeasurePreserving Prod.snd (QSR.prod P123) P123 := measurePreserving_snd
    have hBS2 : AllMomentsLpMat (QSR.prod P123)
        (fun q ↦ corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ q.2.1 (a, b)) Rris) :=
      allMomentsLpMat_corrRayleigh
        ((MeasurePreserving.hasLaw (P := P123) measurePreserving_fst).comp hp2.hasLaw)
        βBS Rbs Rris
    have hm123 := allMomentsLpVec_effBSCond_prod βBk βBS βSk Rbs Rris Φ w i
    have hmf2 : AllMomentsLpVec (QSR.prod P123) (fun q ↦ f123 q.2) :=
      (allMomentsLpVec_iff (QSR.prod P123) (fun q ↦ f123 q.2)).mpr fun m ↦
        (allMomentsLp_iff (QSR.prod P123) _).mpr fun p hp ↦
          hp2.hasLaw.memLp_comp ((allMomentsLp_iff P123 _).mp
            ((allMomentsLpVec_iff P123 f123).mp hm123 m) p hp)
    have hwz : AllMomentsLpVec (QSR.prod P123) (fun _ ↦ wz) :=
      (allMomentsLpVec_iff (QSR.prod P123) (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
    exact (hwz.star_dotProduct ((((allMomentsLpMat_corrRayleigh hp1 βSR Rris Rr).conjTranspose.mul
      (allMomentsLpMat_const Φradᴴ)).mul hBS2.conjTranspose).mulVec hmf2)).integrable_norm_sq
  have hφ_eq (ω : FastFadingSample M N Q K) :
      ‖star wz ⬝ᵥ (((fastFadingHSR βSR Rris Rr ω)ᴴ * Φradᴴ *
          (fastFadingHBS βBS Rbs Rris ω)ᴴ) *ᵥ
          fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i ω)‖ ^ 2 =
        (φ ∘ fun ω ↦ (ω.2.2.2.2.1, (ω.1, (ω.2.1, ω.2.2.1)))) ω := by
    simp only [Function.comp_def, φ, fastFadingHSR_def, fastFadingEffBS_def, effChannelBS_def,
      fastFadingHBS_def, f123, effBSCond_def, condG_def]
  simp_rw [hφ_eq]
  rw [(hasLaw_fastFading_ZSR_proj123 M N Q K).integral_comp hφ_int.aestronglyMeasurable,
    integral_prod_symm _ hφ_int]
  have hin (y) : ∫ zSR : Fin N × Fin Q → ℂ, φ (zSR, y) ∂QSR =
      βSR * (star wz ⬝ᵥ (Rr *ᵥ wz)).re *
        (star ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ f123 y) ⬝ᵥ
          (Mrad *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b))
            Rris)ᴴ *ᵥ f123 y))).re := by
    let u := Φradᴴ *ᵥ ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ
      f123 y)
    have hu : ∀ zSR, φ (zSR, y) = ‖star wz ⬝ᵥ
        ((corrRayleighMatrix βSR Rris (Matrix.of fun a b ↦ zSR (a, b)) Rr)ᴴ *ᵥ u)‖ ^ 2 :=
      fun zSR ↦ by simp [φ, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp_rw [hu]
    rw [integral_norm_sq_dotProduct_corrRayleighMatrix_conjTranspose
      (hasLaw_id_fn QSR) hSR hRris hRr wz u]
    congr 1; simp only [u, Matrix.star_mulVec, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Mrad,
      Matrix.mul_assoc]
  simp_rw [hin, integral_const_mul]; congr 1
  let u (y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin N → ℂ :=
    (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ
      corrRayleighVec (βBk i) Rbs (fun m ↦ y.2.1 (i, m))
  let v (y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) × (Fin K × Fin N → ℂ)) : Fin N → ℂ :=
    (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ
      ((corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris * Φ (w i)) *ᵥ
        corrRayleighVec (βSk i) Rris (fun n ↦ y.2.2 (i, n)))
  have hq1 : HasLaw Prod.fst (properComplexGaussianMeasure 0 1) P123 :=
    MeasurePreserving.hasLaw measurePreserving_fst
  have hq2 : HasLaw (fun q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) ↦ q.2.1) (properComplexGaussianMeasure 0 1) P123 :=
    (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have hq3 : HasLaw (fun q : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) ↦ q.2.2) (properComplexGaussianMeasure 0 1) P123 :=
    (measurePreserving_snd.comp measurePreserving_snd).hasLaw
  have hBS123 := allMomentsLpMat_corrRayleigh hq1 βBS Rbs Rris
  have hmu : AllMomentsLpVec P123 u :=
    hBS123.conjTranspose.mulVec
      (allMomentsLpVec_corrRayleigh (hasLaw_slice_stdComplexGaussian hq2 i) (βBk i) Rbs)
  have hmv : AllMomentsLpVec P123 v :=
    hBS123.conjTranspose.mulVec ((hBS123.mul (allMomentsLpMat_const (Φ (w i)))).mulVec
      (allMomentsLpVec_corrRayleigh (hasLaw_slice_stdComplexGaussian hq3 i) (βSk i) Rris))
  have hsplit_uv (y) :
      (corrRayleighMatrix βBS Rbs (Matrix.of fun a b ↦ y.1 (a, b)) Rris)ᴴ *ᵥ f123 y =
        u y + v y := by
    simp [u, v, f123, effBSCond_def, condG_def, Matrix.mulVec_add]
  have hτB : MeasurePreserving (fun y : (Fin M × Fin N → ℂ) × (Fin K × Fin M → ℂ) ×
      (Fin K × Fin N → ℂ) ↦ (y.1, -y.2.1, y.2.2)) P123 P123 :=
    (MeasurePreserving.id _).prod ((measurePreserving_neg_gaussian 1).prod (MeasurePreserving.id _))
  simp_rw [hsplit_uv]
  rw [integral_quadForm_add_of_measurePreserving hτB hMrad.isHermitian hmu hmv fun y ↦ by
    have hu' : u (y.1, -y.2.1, y.2.2) = -u y := by
      simp only [u, corrRayleighVec_def,
        show (fun m ↦ (-y.2.1) (i, m)) = -fun m ↦ y.2.1 (i, m) from rfl,
        Matrix.mulVec_neg, smul_neg]
    rw [hu', star_neg, neg_dotProduct, Complex.neg_re]]
  rw [theorem1_cascaded_t2_u_val βBk hBk hBS hRbs hRris Φrad i,
    theorem1_cascaded_t2_v_val hBS βSk hSk hRbs hRris Φ w Φrad i]

/-- **Theorem 1 (Exact cascaded-Rayleigh model)**: exact closed-form radar SINR under
`fastFadingMeasure M N Q K` capturing the fourth-moment BS–RIS coupling term. -/
theorem theorem1_radarSINR_cascaded {M N Q K : ℕ}
    (βBk βSk : Fin K → ℝ) (hBk : ∀ i, 0 ≤ βBk i) (hSk : ∀ i, 0 ≤ βSk i)
    {βBR βBS βSR : ℝ} (hBR : 0 ≤ βBR) (hBS : 0 ≤ βBS) (hSR : 0 ≤ βSR)
    {Rbs : Matrix (Fin M) (Fin M) ℂ} (hRbs : Rbs.PosSemidef)
    {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.PosSemidef)
    {Rr : Matrix (Fin Q) (Fin Q) ℂ} (hRr : Rr.PosSemidef)
    (Φ : RisRegion → Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (Φrad : Matrix (Fin N) (Fin N) ℂ)
    (wz uBarz az : Fin Q → ℂ) (αz : ℂ) (lamBar ρ σrSq : ℝ) :
    let Rbsi := fun i ↦ covBSk (βBk i) (βBS * βSk i) Rbs Rris (Φ (w i))
    stochRadarSINR (fastFadingMeasure M N Q K) wz uBarz az αz lamBar ρ σrSq
      (fastFadingHBR βBR Rbs Rr) (fastFadingHSR βSR Rris Rr) (fastFadingHBS βBS Rbs Rris) Φrad
      (fun i ↦ fastFadingEffBS βBk βBS βSk Rbs Rris Φ w i) =
      closedFormRadarSINR wz uBarz az αz σrSq
        ((radarInterfScaleCascaded lamBar ρ Rbsi Rbs βBR βBS βSR βSk Rris Φ w Φrad : ℂ) • Rr) := by
  intro Rbsi
  let P := fastFadingMeasure M N Q K
  let f (i : Fin K) :=
    fastFadingEffBS (M := M) (N := N) (Q := Q) (K := K) βBk βBS βSk Rbs Rris Φ w i
  have hmBR := allMomentsLpMat_fastFadingHBR (N := N) (K := K) βBR Rbs Rr
  have hmSR := allMomentsLpMat_fastFadingHSR (M := M) (K := K) βSR Rris Rr
  have hmBS := allMomentsLpMat_fastFadingHBS (Q := Q) (K := K) βBS Rbs Rris
  have hmf (i : Fin K) := allMomentsLpVec_fastFadingEffBS (Q := Q) βBk βBS βSk Rbs Rris Φ w i
  have hwz : AllMomentsLpVec P (fun _ ↦ wz) :=
    (allMomentsLpVec_iff P (fun _ ↦ wz)).mpr fun _ ↦ allMomentsLp_const _
  let t1 (i : Fin K) (ω : FastFadingSample M N Q K) : ℂ :=
    star wz ⬝ᵥ ((fastFadingHBR βBR Rbs Rr ω)ᴴ *ᵥ f i ω)
  let t2 (i : Fin K) (ω : FastFadingSample M N Q K) : ℂ :=
    star wz ⬝ᵥ (((fastFadingHSR βSR Rris Rr ω)ᴴ * Φradᴴ * (fastFadingHBS βBS Rbs Rris ω)ᴴ) *ᵥ
      f i ω)
  have ht1 (i : Fin K) : AllMomentsLp P (t1 i) :=
    hwz.star_dotProduct (hmBR.conjTranspose.mulVec (hmf i))
  have ht2 (i : Fin K) : AllMomentsLp P (t2 i) :=
    hwz.star_dotProduct (((hmSR.conjTranspose.mul (allMomentsLpMat_const Φradᴴ)).mul
      hmBS.conjTranspose).mulVec (hmf i))
  let F1 (ω : FastFadingSample M N Q K) : ℂ := ∑ i : Fin K, t1 i ω
  let F2 (ω : FastFadingSample M N Q K) : ℂ := ∑ i : Fin K, t2 i ω
  have hsplit_fun (ω : FastFadingSample M N Q K) :
      star wz ⬝ᵥ (((fastFadingHBR βBR Rbs Rr ω)ᴴ + (fastFadingHSR βSR Rris Rr ω)ᴴ * Φradᴴ *
        (fastFadingHBS βBS Rbs Rris ω)ᴴ) *ᵥ ∑ i : Fin K, f i ω) = F1 ω + F2 ω := by
    simp only [Matrix.add_mulVec, dotProduct_add, F1, F2, t1, t2, Matrix.mulVec_sum, dotProduct_sum,
      Finset.sum_add_distrib]
  have hτBR : MeasurePreserving (fun ω : FastFadingSample M N Q K ↦
      (ω.1, ω.2.1, ω.2.2.1, -ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2)) P P := by
    rw [show P = _ from fastFadingMeasure_def M N Q K]
    exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod ((measurePreserving_neg_gaussian 1).prod
        (MeasurePreserving.id _))))
  have hsum_add : ∫ ω, ‖F1 ω + F2 ω‖ ^ 2 ∂P = (∫ ω, ‖F1 ω‖ ^ 2 ∂P) + ∫ ω, ‖F2 ω‖ ^ 2 ∂P :=
    integral_norm_sq_add_of_measurePreserving hτBR (allMomentsLp_finset_sum _ fun i _ ↦ ht1 i)
      (allMomentsLp_finset_sum _ fun i _ ↦ ht2 i) fun ω ↦ by
      have hHBR : fastFadingHBR βBR Rbs Rr
          (ω.1, ω.2.1, ω.2.2.1, -ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2) =
          -fastFadingHBR βBR Rbs Rr ω := by
        simp only [fastFadingHBR_def, corrRayleighMatrix_def]
        rw [show (Matrix.of fun m q ↦ (-ω.2.2.2.1) (m, q)) = -Matrix.of fun m q ↦ ω.2.2.2.1 (m, q)
          from rfl, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
      have hf_eq (i : Fin K) : f i (ω.1, ω.2.1, ω.2.2.1, -ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2) =
          f i ω := by simp only [f, fastFadingEffBS_def, fastFadingHBS_def]
      have hF1 : F1 (ω.1, ω.2.1, ω.2.2.1, -ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2) = -F1 ω := by
        simp only [F1, t1, hHBR, hf_eq, Matrix.conjTranspose_neg, Matrix.neg_mulVec, dotProduct_neg,
          Finset.sum_neg_distrib]
      have hF2 : F2 (ω.1, ω.2.1, ω.2.2.1, -ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2) = F2 ω := by
        simp only [F2, t2, hf_eq, fastFadingHSR_def, fastFadingHBS_def]
      rw [hF1, hF2, neg_mul, Complex.neg_re]
  have hf_neg_odd (i : Fin K) (ω : FastFadingSample M N Q K) :
      f i (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
        fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
        ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p) =
      -f i ω := by
    simp only [f, fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def, corrRayleighVec_def,
      ↓reduceIte, show (fun m ↦ -ω.2.1 (i, m)) = -fun m ↦ ω.2.1 (i, m) from rfl,
      show (fun n ↦ -ω.2.2.1 (i, n)) = -fun n ↦ ω.2.2.1 (i, n) from rfl,
      Matrix.mulVec_neg, smul_neg, neg_add_rev, add_comm]
  have hf_neg_even (i j : Fin K) (hji : j ≠ i) (ω : FastFadingSample M N Q K) :
      f j (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
        fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
        ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p) =
      f j ω := by
    simp [f, fastFadingEffBS_def, effChannelBS_def, fastFadingHBS_def, corrRayleighVec_def, hji]
  have hBR_eq (i : Fin K) (ω : FastFadingSample M N Q K) :
      fastFadingHBR βBR Rbs Rr (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
        fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
        ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p) =
        fastFadingHBR βBR Rbs Rr ω := by simp only [fastFadingHBR_def]
  have hBS_eq (i : Fin K) (ω : FastFadingSample M N Q K) :
      fastFadingHBS βBS Rbs Rris (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
        fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
        ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p) =
        fastFadingHBS βBS Rbs Rris ω := by simp only [fastFadingHBS_def]
  have hSR_eq (i : Fin K) (ω : FastFadingSample M N Q K) :
      fastFadingHSR βSR Rris Rr (ω.1, fun p ↦ if p.1 = i then -ω.2.1 p else ω.2.1 p,
        fun p ↦ if p.1 = i then -ω.2.2.1 p else ω.2.2.1 p,
        ω.2.2.2.1, ω.2.2.2.2.1, fun p ↦ if p.1 = i then -ω.2.2.2.2.2 p else ω.2.2.2.2.2 p) =
        fastFadingHSR βSR Rris Rr ω := by simp only [fastFadingHSR_def]
  have hF1_sum : ∫ ω, ‖F1 ω‖ ^ 2 ∂P = ∑ i : Fin K, ∫ ω, ‖t1 i ω‖ ^ 2 ∂P :=
    integral_norm_sq_finset_sum_of_odd _ (measurePreserving_fastFading_neg_user (M := M)
        (N := N) (Q := Q)) ht1
      (fun i ω ↦ by simp [t1, hBR_eq i ω, hf_neg_odd i ω, Matrix.mulVec_neg, dotProduct_neg])
      (fun i j ω hji ↦ by simp [t1, hBR_eq i ω, hf_neg_even i j hji ω])
  have hF2_sum : ∫ ω, ‖F2 ω‖ ^ 2 ∂P = ∑ i : Fin K, ∫ ω, ‖t2 i ω‖ ^ 2 ∂P :=
    integral_norm_sq_finset_sum_of_odd _ (measurePreserving_fastFading_neg_user (M := M)
        (N := N) (Q := Q)) ht2
      (fun i ω ↦ by simp [t2, hBS_eq i ω, hSR_eq i ω, hf_neg_odd i ω, Matrix.mulVec_neg,
        dotProduct_neg])
      (fun i j ω hji ↦ by simp [t2, hBS_eq i ω, hSR_eq i ω, hf_neg_even i j hji ω])
  rw [stochRadarSINR_def, closedFormRadarSINR_def]; congr 1; congr 1
  dsimp only [f] at hsplit_fun
  simp_rw [hsplit_fun]
  rw [hsum_add, hF1_sum, hF2_sum]
  dsimp only [Rbsi]
  simp only [show ∀ i, ∫ ω, ‖t1 i ω‖ ^ 2 ∂P = _ from
      fun i ↦ theorem1_cascaded_t1_val βBk hBk βSk hSk hBR hBS hRbs hRris hRr Φ w wz i,
    show ∀ i, ∫ ω, ‖t2 i ω‖ ^ 2 ∂P = _ from
      fun i ↦ theorem1_cascaded_t2_val βBk hBk βSk hSk hBS hSR hRbs hRris hRr Φ w Φrad wz i,
    radarInterfScaleCascaded_def, radarInterfScale_def, covBSk_def, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_mul, mul_add]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end

end Papers.arxiv_2404_16394
