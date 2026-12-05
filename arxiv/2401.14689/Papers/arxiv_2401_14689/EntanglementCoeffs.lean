module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.StokesOperators
public import Papers.arxiv_2401_14689.UnperturbedResolvent
public import Papers.arxiv_2401_14689.UnperturbedSpectrum

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2401_14689.KatoProjection
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Entanglement Coefficients, Multilinear Resolvent Chains, and Representation Formulas

Section 3–4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1424–1662):
separating contour radii `IsSeparatingRadius`, multilinear unperturbed resolvent contour integral
`calPAt` / `calP` (`hP`), unperturbed Riesz projection `P0_proj` / `P0_Y` and action on `f_j^σ` at
`p = 2`, entanglement coefficients `entCoeffAt` / `entCoeff` (`entcoeff`, `entprop`), general
contour residues `generalResidueAt` / `generalResidue` (`generalresidue`, `revres`), abstract
representation formulas (`actionofL`: `cJX_modeShift_fEig`, `calPAt_modeShift_fEig`,
`calP_modeShift_fEig`, `sesqForm_modeShift_calPAt`, `sesqForm_modeShift_calPAt_right`), and the
symmetry identity (`psmirabilis`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate Interval

/-! ### 1. Separating contour radii and unperturbed resolvent action -/

/-- Finite enumeration `{.pos, .neg}` of `Sign`. -/
scoped instance instFintypeSign : Fintype Sign where
  elems := {.pos, .neg}
  complete := by rintro (_ | _) <;> simp

@[simp] theorem sum_sign {M : Type*} [AddCommMonoid M] (f : Sign → M) :
    ∑ σ : Sign, f σ = f .pos + f .neg := by
  change ({Sign.pos, Sign.neg} : Finset Sign).sum f = _
  rw [Finset.sum_pair (by decide)]

/-- A radius `r > 0` separates the colliding eigenvalue `i ω_*^{(p)}` from all other unperturbed
eigenvalues `i ω_j^σ(μ̄_p)`. -/
def IsSeparatingRadius (p : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ (j : ℤ) (σ : Sign),
    (((j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos)) →
      |omegaVal j σ (muBar p) - omegaStar p| < r) ∧
    ((j, σ) ≠ (kIdx p, .neg) → (j, σ) ≠ (kPrimeIdx p, .pos) →
      r < |omegaVal j σ (muBar p) - omegaStar p|)

theorem isSeparatingRadius_def (p : ℕ) (r : ℝ) :
    IsSeparatingRadius p r ↔
      0 < r ∧ ∀ (j : ℤ) (σ : Sign),
        (((j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos)) →
          |omegaVal j σ (muBar p) - omegaStar p| < r) ∧
        ((j, σ) ≠ (kIdx p, .neg) → (j, σ) ≠ (kPrimeIdx p, .pos) →
          r < |omegaVal j σ (muBar p) - omegaStar p|) :=
  Iff.rfl

theorem exists_isSeparatingRadius {p : ℕ} (hp : 2 ≤ p) :
    ∃ r > 0, IsSeparatingRadius p r := by
  obtain ⟨r₀, hr₀, hgap⟩ := spectral_gap hp
  refine ⟨r₀, hr₀, hr₀, fun j σ ↦ ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_⟩⟩
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · simpa [omegaVal_kIdx_neg hp] using hr₀
    · simpa [omegaVal_kPrimeIdx_pos hp] using hr₀
  · linarith [hgap j σ h1 h2]

theorem IsSeparatingRadius.not_mem_trace {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (j : ℤ) (σ : Sign) :
    I * (omegaVal j σ (muBar p) : ℂ) ∉
      TauCeti.Contour.Cycle.trace
        (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) := by
  rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos hr.1,
    Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  intro heq
  by_cases hcol : (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos)
  · linarith [(hr.2 j σ).1 hcol]
  · push Not at hcol
    linarith [(hr.2 j σ).2 hcol.1 hcol.2]

private theorem exists_larger_radius_of_isSeparatingRadius {p : ℕ} (hp : 2 ≤ p) {r : ℝ}
    (hr : IsSeparatingRadius p r) :
    ∃ R > r, ∀ (j : ℤ) (σ : Sign), (j, σ) ≠ (kIdx p, .neg) → (j, σ) ≠ (kPrimeIdx p, .pos) →
      R ≤ |omegaVal j σ (muBar p) - omegaStar p| := by
  set μ := muBar p; set ω := omegaStar p
  have habsμ : |μ| ≤ 1 / 4 := by by_cases hev : Even p <;> simp [μ, muBar_def, hev]
  let N : ℕ := Nat.ceil (4 * (ω + r + 1)) + 8
  have hlarge {j : ℤ} (hj : (N : ℝ) < |(j : ℝ)|) (σ : Sign) : r + 1 ≤ |omegaVal j σ μ - ω| := by
    have htriJ : |(j : ℝ)| ≤ |(j : ℝ) + μ| + |μ| := by simpa using abs_add_le ((j : ℝ) + μ) (-μ)
    have h4 : 4 ≤ |(j : ℝ) + μ| := by
      have h8 : (8 : ℝ) ≤ N := by exact_mod_cast (by omega : 8 ≤ N)
      have hce : (0 : ℝ) ≤ Nat.ceil (4 * (ω + r + 1)) := Nat.cast_nonneg _
      have hNR : (N : ℝ) = Nat.ceil (4 * (ω + r + 1)) + 8 := by push_cast [N]; rfl
      linarith [abs_nonneg μ]
    have hsqrt : Real.sqrt |(j : ℝ) + μ| ≤ |(j : ℝ) + μ| / 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have hdiff : |(j : ℝ) + μ| / 2 ≤ |omegaVal j σ μ| := by
      have htri : |(j : ℝ) + μ| ≤ |omegaVal j σ μ| + |σ.toReal * OmegaVal j μ| := by
        simpa [omegaVal_def] using abs_add_le ((j : ℝ) + μ - σ.toReal * OmegaVal j μ)
          (σ.toReal * OmegaVal j μ)
      have hs : |σ.toReal * OmegaVal j μ| = OmegaVal j μ := by
        rw [OmegaVal_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; cases σ <;> simp
      rw [hs, OmegaVal_def] at htri; linarith
    have h1 : |ω| + r + 1 ≤ |omegaVal j σ μ| := by
      have hωpos : 0 ≤ ω := by
        have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
        dsimp [ω]; rw [omegaStar_def]; nlinarith
      rw [abs_of_nonneg hωpos]
      have hNR : (N : ℝ) = Nat.ceil (4 * (ω + r + 1)) + 8 := by push_cast [N]; rfl
      linarith [Nat.le_ceil (4 * (ω + r + 1))]
    have h2 : |omegaVal j σ μ| - |ω| ≤ |omegaVal j σ μ - ω| := abs_sub_abs_le_abs_sub _ _
    linarith
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let T := (S ×ˢ ({Sign.pos, Sign.neg} : Finset Sign)).filter
    (fun q ↦ q ≠ (kIdx p, .neg) ∧ q ≠ (kPrimeIdx p, .pos))
  let vals : Finset ℝ := insert (r + 1) (T.image fun q ↦ |omegaVal q.1 q.2 μ - ω|)
  let R : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hR_gt : r < R := (Finset.lt_min'_iff _ _).2 fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hyT; · linarith
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hyT
    have hfq := (Finset.mem_filter.1 hq).2
    exact (hr.2 q.1 q.2).2 hfq.1 hfq.2
  refine ⟨R, hR_gt, fun j σ hj1 hj2 ↦ ?_⟩
  by_cases hjS : j ∈ S
  · exact Finset.min'_le vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hjS, by cases σ <;> simp⟩, hj1, hj2⟩)))
  · have hNlt : (N : ℝ) < |(j : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hjS
      by_cases hjle : -(N : ℤ) ≤ j
      · exact_mod_cast (by have := hjS hjle; rw [abs_of_nonneg (by omega)]; omega : (N : ℤ) < |j|)
      · exact_mod_cast (by rw [abs_of_neg (by omega)]; omega : (N : ℤ) < |j|)
    exact (Finset.min'_le vals (r + 1) (Finset.mem_insert_self _ _)).trans (hlarge hNlt σ)

theorem IsSeparatingRadius.isSpectralCycle {p : ℕ} {r : ℝ} (hp : 2 ≤ p)
    (hr : IsSeparatingRadius p r) (S : StokesWaveFamily) :
    (LUnbounded S (muBar p) 0).IsSpectralCycle {I * (omegaStar p : ℂ)}
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) := by
  obtain ⟨R, hRr, hR⟩ := exists_larger_radius_of_isSeparatingRadius hp hr
  refine LinearPMap.isSpectralCycle_circleCycle ?_ hr.1 hRr
  ext z; simp only [Set.mem_inter_iff, Metric.mem_ball, spectrum_LUnbounded_zero,
    Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzR, ⟨j, σ⟩, rfl⟩
    rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hzR
    by_cases h1 : (j, σ) = (kIdx p, .neg)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1; rw [omegaVal_kIdx_neg hp]
    · by_cases h2 : (j, σ) = (kPrimeIdx p, .pos)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2; rw [omegaVal_kPrimeIdx_pos hp]
      · linarith [hR j σ h1 h2]
  · rintro rfl
    exact ⟨by simpa using hr.1.trans hRr, ⟨(kIdx p, .neg), by simp [omegaVal_kIdx_neg hp]⟩⟩

theorem isSeparatingRadius_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    IsSeparatingRadius 2 r := by
  have hk0 : kIdx 2 = 0 := by simp [kIdx_def]
  have hk2 : kPrimeIdx 2 = 2 := by simp [kPrimeIdx_def, kIdx_def]
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hω : omegaStar 2 = 3 / 4 := by norm_num [omegaStar_def]
  refine ⟨hr0, fun j σ ↦ ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_⟩⟩
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · simpa [← hk0, omegaVal_kIdx_neg (p := 2) (by norm_num)] using hr0
    · simpa [← hk2, omegaVal_kPrimeIdx_pos (p := 2) (by norm_num)] using hr0
  · rw [hk0] at h1; rw [hk2] at h2; rw [hmu, hω]
    have hgt : 1 / 2 < |omegaVal j σ (1 / 4) - 3 / 4| := by
      rcases (by omega : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with
        hj | rfl | rfl | rfl | rfl | rfl | hj
      · have hjR : (j : ℝ) ≤ -2 := by
          have h := Int.cast_le (R := ℝ).2 hj
          norm_num at h
          exact h
        have habs : |(j : ℝ) + 1 / 4| = -((j : ℝ) + 1 / 4) := abs_of_neg (by linarith)
        have hOm2 : OmegaVal j (1 / 4) < -((j : ℝ) + 1 / 4) := by
          rw [OmegaVal_def, habs]
          exact (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
        have hOm0 : 0 ≤ OmegaVal j (1 / 4) := OmegaVal_nonneg _ _
        cases σ <;> simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul,
          sub_neg_eq_add]
        · rw [abs_of_neg (by linarith [hOm0, hjR])]; linarith [hOm0, hjR]
        · rw [abs_of_neg (by linarith [hOm2, hjR])]; linarith [hOm2, hjR]
      · have hOm1 : OmegaVal (-1) (1 / 4) < 1 := by
          rw [OmegaVal_def]; exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        have hOm0 : 0 ≤ OmegaVal (-1) (1 / 4) := OmegaVal_nonneg _ _
        cases σ <;> simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul,
          sub_neg_eq_add, Int.cast_neg, Int.cast_one] <;>
          rw [abs_of_neg (by linarith)] <;> linarith
      · cases σ
        · have hOm : OmegaVal 0 (1 / 4) = 1 / 2 := by
            rw [OmegaVal_def, Int.cast_zero, show |(0 : ℝ) + 1 / 4| = (1 / 2 : ℝ) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          simp only [omegaVal_def, hOm, Sign.toReal_pos, Int.cast_zero]; norm_num
        · exfalso; exact h1 rfl
      · have hOm2 : 11 / 10 < OmegaVal 1 (1 / 4) := by
          rw [OmegaVal_def]; exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
        cases σ <;> simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul,
          sub_neg_eq_add, Int.cast_one]
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · cases σ
        · exfalso; exact h2 rfl
        · have hOm : OmegaVal 2 (1 / 4) = 3 / 2 := by
            rw [OmegaVal_def, Int.cast_ofNat,
              show |(2 : ℝ) + 1 / 4| = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          simp only [omegaVal_def, hOm, Sign.toReal_neg, Int.cast_ofNat]; norm_num
      · have hOm0 : 0 ≤ OmegaVal 3 (1 / 4) := OmegaVal_nonneg _ _
        have hOm2 : OmegaVal 3 (1 / 4) < 2 := by
          rw [OmegaVal_def]; exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        cases σ <;> simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul,
          sub_neg_eq_add, Int.cast_ofNat] <;> rw [abs_of_pos (by linarith)] <;> linarith
      · have hjR : (4 : ℝ) ≤ j := by
          have h := Int.cast_le (R := ℝ).2 hj
          norm_num at h
          exact h
        have habs : |(j : ℝ) + 1 / 4| = (j : ℝ) + 1 / 4 := abs_of_nonneg (by linarith)
        have hOm0 : 0 ≤ OmegaVal j (1 / 4) := OmegaVal_nonneg _ _
        have hOm2 : OmegaVal j (1 / 4) ≤ ((j : ℝ) + 1 / 4) / 2 := by
          rw [OmegaVal_def, habs]; exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
        cases σ <;> simp only [omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, one_mul, neg_mul,
          sub_neg_eq_add] <;> rw [abs_of_pos (by linarith)] <;> linarith
    linarith

theorem omegaVal_two_eq_three_fourths_iff {j : ℤ} {σ : Sign} :
    omegaVal j σ (muBar 2) = 3 / 4 ↔ (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos) := by
  have hk0 : kIdx 2 = 0 := by simp [kIdx_def]
  have hk2 : kPrimeIdx 2 = 2 := by simp [kPrimeIdx_def, kIdx_def]
  have hω : omegaStar 2 = 3 / 4 := by norm_num [omegaStar_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsp : fEig j σ (muBar 2) ∈
        Submodule.span ℂ ({fEig (kIdx 2) .neg (muBar 2), fEig (kPrimeIdx 2) .pos (muBar 2)} :
          Set YSpace) :=
      (unperturbed_eigenspace_eq_span (p := 2) (by norm_num) _).1 <| by
        rw [L0_fEig, h, hω]
    by_contra hnot
    push Not at hnot
    have hmu : muBar 2 ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨n, hn⟩; rw [muBar_def] at hn; simp only [even_two, ↓reduceIte] at hn
      have h4 : (4 : ℝ) * n = 1 := by linarith
      have h4z : 4 * n = 1 := by exact_mod_cast h4
      omega
    have hli := linearIndependent_fEig hmu
    rw [Submodule.mem_span_pair] at hsp
    obtain ⟨a, b, hab⟩ := hsp
    have hfin : ∑ q ∈ ({(j, σ), (kIdx 2, .neg), (kPrimeIdx 2, .pos)} : Finset (ℤ × Sign)),
        (if q = (j, σ) then (-1 : ℂ) else if q = (kIdx 2, .neg) then a else b) •
          fEig q.1 q.2 (muBar 2) = 0 := by
      rw [Finset.sum_insert (by simp [hk0, hk2, hnot.1, hnot.2]),
        Finset.sum_pair (by simp [hk0, hk2])]
      have hne1 : (kIdx 2, Sign.neg) ≠ (j, σ) := by rw [hk0]; exact hnot.1.symm
      have hne2 : (kPrimeIdx 2, Sign.pos) ≠ (j, σ) := by rw [hk2]; exact hnot.2.symm
      have hne12 : (kPrimeIdx 2, Sign.pos) ≠ (kIdx 2, Sign.neg) := by simp [hk0, hk2]
      simp only [↓reduceIte, hne1, hne2, hne12]
      rw [neg_one_smul, ← hab]; abel
    have hc := linearIndependent_iff'.1 hli _ _ hfin (j, σ) (Finset.mem_insert_self _ _)
    simp at hc
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · rw [← hω, ← hk0]; exact omegaVal_kIdx_neg (p := 2) (by norm_num)
    · rw [← hω, ← hk2]; exact omegaVal_kPrimeIdx_pos (p := 2) (by norm_num)

/-! ### 2. Multilinear resolvent operator `calP` and Riesz projection `P₀` -/

/-- Chain product `R₀(λ) J A₁ R₀(λ) … J A_k R₀(λ) : X →L[ℂ] Y`. -/
def resChain (μ : ℝ) (lam : ℂ) : List (YSpace →L[ℂ] XSpace) → (XSpace →L[ℂ] YSpace)
  | [] => R0_XY μ lam
  | A :: As => (R0_XY μ lam).comp (cJX.comp (A.comp (resChain μ lam As)))
@[simp] theorem resChain_nil (μ : ℝ) (lam : ℂ) : resChain μ lam [] = R0_XY μ lam := by rfl
@[simp] theorem resChain_cons (μ : ℝ) (lam : ℂ) (A : YSpace →L[ℂ] XSpace)
    (As : List (YSpace →L[ℂ] XSpace)) : resChain μ lam (A :: As) =
      (R0_XY μ lam).comp (cJX.comp (A.comp (resChain μ lam As))) := by rfl

/-- Uncancelled resolvent chain `(L_{μ,0} - λ)⁻¹ J A₁ … J A_k (L_{μ,0} - λ)⁻¹`. -/
def negResChain (μ : ℝ) (lam : ℂ) : List (YSpace →L[ℂ] XSpace) → (XSpace →L[ℂ] YSpace)
  | [] => -R0_XY μ lam
  | A :: As => (-R0_XY μ lam).comp (cJX.comp (A.comp (negResChain μ lam As)))

theorem negResChain_eq_smul_resChain (μ : ℝ) (lam : ℂ) (As : List (YSpace →L[ℂ] XSpace)) :
    negResChain μ lam As = ((-1 : ℂ) ^ (As.length + 1)) • resChain μ lam As := by
  induction As with
  | nil => simp [negResChain, resChain]
  | cons A As ih => ext x : 1; simp [negResChain, resChain, ih, pow_succ]

/-- Multilinear unperturbed resolvent contour integral `\mathcal{P}[A₁, …, A_k]` (`hP`) at
`(μ, ω₀)`. -/
def calPAt (μ ω₀ r : ℝ) (As : List (YSpace →L[ℂ] XSpace)) : XSpace →L[ℂ] YSpace :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • TauCeti.Contour.Cycle.integral
    (fun lam ↦ resChain μ lam As) (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)

theorem calPAt_def (μ ω₀ r : ℝ) (As : List (YSpace →L[ℂ] XSpace)) :
    calPAt μ ω₀ r As = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • TauCeti.Contour.Cycle.integral
      (fun lam ↦ resChain μ lam As) (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) := by rfl

/-- Multilinear unperturbed resolvent contour integral `\mathcal{P}[A₁, …, A_k]` (`hP`)
at `μ̄_p`. -/
def calP (p : ℕ) (r : ℝ) (As : List (YSpace →L[ℂ] XSpace)) : XSpace →L[ℂ] YSpace :=
  calPAt (muBar p) (omegaStar p) r As
theorem calP_def (p : ℕ) (r : ℝ) (As : List (YSpace →L[ℂ] XSpace)) :
    calP p r As = calPAt (muBar p) (omegaStar p) r As := by rfl

theorem calPAt_eq_negResChain (μ ω₀ r : ℝ) (As : List (YSpace →L[ℂ] XSpace)) :
    calPAt μ ω₀ r As = (((-1 : ℂ) ^ (As.length + 1)) / (2 * (Real.pi : ℂ) * Complex.I)) •
      TauCeti.Contour.Cycle.integral (fun lam ↦ negResChain μ lam As)
        (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) := by
  have h1 : ((-1 : ℂ) ^ (As.length + 1)) * ((-1 : ℂ) ^ (As.length + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [calPAt, negResChain_eq_smul_resChain, TauCeti.Contour.Cycle.integral_smul,
    smul_smul, div_eq_inv_mul, ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ _), h1, one_mul]

/-- Unperturbed Riesz projection `P₀` on `X = L^2(𝕋, ℂ^2)` around `i ω_*^{(p)}`. -/
def P0_proj (S : StokesWaveFamily) (p : ℕ) (r : ℝ) : XSpace →L[ℂ] XSpace :=
  (LUnbounded S (muBar p) 0).rieszProjection
    (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r)
theorem P0_proj_def (S : StokesWaveFamily) (p : ℕ) (r : ℝ) :
    P0_proj S p r = (LUnbounded S (muBar p) 0).rieszProjection
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) := by rfl

/-- Unperturbed Riesz projection `P₀` restricted to `Y = H^1(𝕋, ℂ^2)`. -/
def P0_Y (p : ℕ) (r : ℝ) : YSpace →L[ℂ] YSpace := (calP p r []).comp inclYX
theorem P0_Y_def (p : ℕ) (r : ℝ) : P0_Y p r = (calP p r []).comp inclYX := by rfl

theorem inclYX_comp_calP_nil {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (S : StokesWaveFamily) : inclYX.comp (calP p r []) = P0_proj S p r := by
  have hcont : ContinuousOn (R0_XY (muBar p))
      (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r)) :=
    fun lam htr ↦ (analyticAt_R0_XY fun j σ h ↦
      hr.not_mem_trace j σ (h ▸ htr)).continuousAt.continuousWithinAt
  rw [P0_proj, LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, calP, calPAt,
    ContinuousLinearMap.comp_smul]
  congr 1
  have hcomm := TauCeti.Contour.Cycle.integral_comp_comm
    (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX)
  simp only [resChain]
  change (ContinuousLinearMap.compL ℂ XSpace YSpace XSpace inclYX)
    (TauCeti.Contour.Cycle.integral (R0_XY (muBar p)) _) = _
  rw [← hcomm]
  refine TauCeti.Contour.Cycle.integral_congr fun lam htr ↦ ?_
  have hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ (muBar p) : ℂ) := fun j σ h ↦
    hr.not_mem_trace j σ (h ▸ htr)
  simp [ContinuousLinearMap.compL_apply, inclYX_comp_R0_XY_eq_resolvent S hlam]

/-! ### 3. Entanglement coefficients and contour residue coefficients -/

/-- Entanglement coefficient `(A f_j^σ(μ), f_{j'}^{σ'}(μ))` (`entcoeff`) at parameter `μ`. -/
def entCoeffAt (μ : ℝ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) : ℂ :=
  sesqForm (A (fEig j σ μ)) (inclYX (fEig j' σ' μ))
theorem entCoeffAt_def (μ : ℝ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) :
    entCoeffAt μ A j' j σ' σ = sesqForm (A (fEig j σ μ)) (inclYX (fEig j' σ' μ)) := by rfl

/-- Entanglement coefficient `(A f_j^σ(μ̄_p), f_{j'}^{σ'}(μ̄_p))` (`entcoeff`). -/
def entCoeff (p : ℕ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) : ℂ :=
  entCoeffAt (muBar p) A j' j σ' σ
theorem entCoeff_def (p : ℕ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) :
    entCoeff p A j' j σ' σ = entCoeffAt (muBar p) A j' j σ' σ := by rfl

theorem entCoeffAt_smul (μ : ℝ) (c : ℂ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) :
    entCoeffAt μ (c • A) j' j σ' σ = c * entCoeffAt μ A j' j σ' σ := by simp [entCoeffAt]

theorem entCoeff_smul (p : ℕ) (c : ℂ) (A : YSpace →L[ℂ] XSpace) (j' j : ℤ) (σ' σ : Sign) :
    entCoeff p (c • A) j' j σ' σ = c * entCoeff p A j' j σ' σ := by simp [entCoeff, entCoeffAt]

theorem entCoeffAt_eq_zero_of_ne {μ : ℝ} {κ : ℤ} {A : YSpace →L[ℂ] XSpace}
    (hA : IsModeShift κ A) {j j' : ℤ} (hjj' : j' ≠ j + κ) (σ' σ : Sign) :
    entCoeffAt μ A j' j σ' σ = 0 := by
  rw [entCoeffAt, sesqForm_eq_tsum, tsum_eq_single j']
  · simp [fEig_def, hA.coeff_eq_zero _ hjj']
  · intro k hk; simp [hk]

theorem entCoeff_eq_zero_of_ne (p : ℕ) {κ : ℤ} {A : YSpace →L[ℂ] XSpace}
    (hA : IsModeShift κ A) {j j' : ℤ} (hjj' : j' ≠ j + κ) (σ' σ : Sign) :
    entCoeff p A j' j σ' σ = 0 := entCoeffAt_eq_zero_of_ne hA hjj' σ' σ

theorem star_entCoeffAt (μ : ℝ) {A A' : YSpace →L[ℂ] XSpace}
    (hA : ∀ u v : YSpace, sesqForm (A u) (inclYX v) = sesqForm (inclYX u) (A' v))
    (j' j : ℤ) (σ' σ : Sign) :
    star (entCoeffAt μ A j' j σ' σ) = entCoeffAt μ A' j j' σ σ' := by
  rw [entCoeffAt, entCoeffAt, hA, sesqForm_symm, star_star]

theorem star_entCoeff_BJetModeOp (p i n : ℕ) (κ : ℤ) (j' j : ℤ) (σ' σ : Sign) :
    star (entCoeff p (BJetModeOp p i n κ) j' j σ' σ) =
      entCoeff p (BJetModeOp p i n (-κ)) j j' σ σ' :=
  star_entCoeffAt (muBar p) (sesqForm_BJetModeOp p i n κ) j' j σ' σ

theorem star_entCoeff_BJetMode (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) (j' j : ℤ) (σ' σ : Sign) :
    star (entCoeff p (BJetMode p i n κ δ ε) j' j σ' σ) =
      entCoeff p (BJetMode p i n (-κ) δ ε) j j' σ σ' :=
  star_entCoeffAt (muBar p) (sesqForm_BJetMode p i n κ δ ε) j' j σ' σ

/-- Contour residue coefficient `\mathcal{R}_{j_0,\dots,j_q}^{\sigma_0,\dots,\sigma_q}`
(`generalresidue`) at `(μ, ω₀)`. -/
def generalResidueAt (μ ω₀ r : ℝ) (js : List (ℤ × Sign)) : ℂ :=
  (((-I) ^ (js.length - 1)) / (2 * (Real.pi : ℂ) * Complex.I)) *
    TauCeti.Contour.Cycle.integral
      (fun lam ↦ ((js.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod)⁻¹)
      (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)

theorem generalResidueAt_def (μ ω₀ r : ℝ) (js : List (ℤ × Sign)) :
    generalResidueAt μ ω₀ r js =
      (((-I) ^ (js.length - 1)) / (2 * (Real.pi : ℂ) * Complex.I)) *
        TauCeti.Contour.Cycle.integral
          (fun lam ↦ ((js.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod)⁻¹)
          (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) := by rfl

/-- Contour residue coefficient `\mathcal{R}_{j_0,\dots,j_q}^{\sigma_0,\dots,\sigma_q}`
(`generalresidue`) at `(μ̄_p, ω_*^{(p)})`. -/
def generalResidue (p : ℕ) (r : ℝ) (js : List (ℤ × Sign)) : ℂ :=
  generalResidueAt (muBar p) (omegaStar p) r js

theorem generalResidue_def (p : ℕ) (r : ℝ) (js : List (ℤ × Sign)) :
    generalResidue p r js = generalResidueAt (muBar p) (omegaStar p) r js := by rfl

theorem generalResidueAt_nil (μ ω₀ r : ℝ) : generalResidueAt μ ω₀ r [] = 0 := by
  simp only [generalResidueAt, List.length_nil, Nat.zero_sub, pow_zero, List.map_nil,
    List.prod_nil, inv_one]
  rw [TauCeti.Contour.Cycle.homologyCauchyTheorem isOpen_univ
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _)) (differentiableOn_const 1)
    (TauCeti.Contour.Cycle.isNullHomologous_univ _), mul_zero]

theorem generalResidueAt_perm (μ ω₀ r : ℝ) {js₁ js₂ : List (ℤ × Sign)} (hp : js₁.Perm js₂) :
    generalResidueAt μ ω₀ r js₁ = generalResidueAt μ ω₀ r js₂ := by
  simp only [generalResidueAt, hp.length_eq, (hp.map _).prod_eq]

theorem generalResidue_perm (p : ℕ) (r : ℝ) {js₁ js₂ : List (ℤ × Sign)} (hp : js₁.Perm js₂) :
    generalResidue p r js₁ = generalResidue p r js₂ :=
  generalResidueAt_perm (muBar p) (omegaStar p) r hp

theorem generalResidueAt_congr_omega (μ ω₀ r : ℝ) {js₁ js₂ : List (ℤ × Sign)}
    (h : List.Forall₂ (fun q₁ q₂ ↦ omegaVal q₁.1 q₁.2 μ = omegaVal q₂.1 q₂.2 μ) js₁ js₂) :
    generalResidueAt μ ω₀ r js₁ = generalResidueAt μ ω₀ r js₂ := by
  have hmap : (js₁.map fun q ↦ omegaVal q.1 q.2 μ) = (js₂.map fun q ↦ omegaVal q.1 q.2 μ) := by
    induction h with
    | nil => rfl
    | cons hq _ ih => simp [hq, ih]
  have hlen : js₁.length = js₂.length := by simpa using congrArg List.length hmap
  have hprod (lam : ℂ) :
      (js₁.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod =
      (js₂.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod := by
    have h1 : (js₁.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)) =
        (js₁.map fun q ↦ omegaVal q.1 q.2 μ).map fun w : ℝ ↦ lam - I * (w : ℂ) := by
      rw [List.map_map]; rfl
    have h2 : (js₂.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)) =
        (js₂.map fun q ↦ omegaVal q.1 q.2 μ).map fun w : ℝ ↦ lam - I * (w : ℂ) := by
      rw [List.map_map]; rfl
    rw [h1, h2, hmap]
  simp only [generalResidueAt, hlen, hprod]

/-- Reality of the contour residue coefficient (`revres`). -/
theorem star_generalResidueAt (μ ω₀ r : ℝ) (js : List (ℤ × Sign)) :
    star (generalResidueAt μ ω₀ r js) = generalResidueAt μ ω₀ r js := by
  rcases js with _ | ⟨q₀, qs⟩
  · simp [generalResidueAt_nil]
  set js : List (ℤ × Sign) := q₀ :: qs
  set c : ℂ := I * (ω₀ : ℂ)
  set g : ℂ → ℂ := fun lam ↦ ((js.map fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod)⁻¹
  have hlen : js.length - 1 = qs.length := by simp [js]
  have hexp (θ : ℝ) : star (exp ((θ : ℂ) * I)) = -exp (((Real.pi - θ : ℝ) : ℂ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show (θ : ℂ) * -I = -((θ : ℂ) * I) by ring, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_eq_mul_inv, ← Complex.exp_neg]
    ring
  have hstar_circle (θ : ℝ) : -star (circleMap c r θ) = circleMap c r (Real.pi - θ) := by
    simp only [circleMap, c, star_add, star_mul, Complex.star_def]
    simp only [← Complex.star_def, hexp]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  have hstar_deriv (θ : ℝ) :
      star (deriv (circleMap c r) θ) = deriv (circleMap c r) (Real.pi - θ) := by
    simp only [deriv_circleMap, circleMap, zero_add, star_mul, hexp]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hstar_g (θ : ℝ) :
      star (g (circleMap c r θ)) = (-1 : ℂ) ^ js.length * g (circleMap c r (Real.pi - θ)) := by
    have hprod : star ((js.map fun q ↦ circleMap c r θ - I * (omegaVal q.1 q.2 μ : ℂ)).prod) =
        (-1 : ℂ) ^ js.length *
          (js.map fun q ↦ circleMap c r (Real.pi - θ) - I * (omegaVal q.1 q.2 μ : ℂ)).prod := by
      induction js with
      | nil => simp
      | cons a l ih =>
        have ha : star (circleMap c r θ - I * (omegaVal a.1 a.2 μ : ℂ)) =
            -(circleMap c r (Real.pi - θ) - I * (omegaVal a.1 a.2 μ : ℂ)) := by
          have hsc := hstar_circle θ
          rw [star_sub, star_mul]
          simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal] at hsc ⊢
          linear_combination -hsc
        rw [List.map_cons, List.prod_cons, star_mul, ha, ih, List.map_cons, List.prod_cons,
          List.length_cons, pow_succ]
        ring
    have hinv1 : ((-1 : ℂ) ^ js.length)⁻¹ = (-1 : ℂ) ^ js.length := by
      rw [← inv_pow, inv_neg, inv_one]
    dsimp only [g]
    rw [star_inv₀, hprod, mul_inv, hinv1]
  set H : ℝ → ℂ := fun θ ↦ deriv (circleMap c r) θ * g (circleMap c r θ)
  have hper : Function.Periodic H (2 * Real.pi) := fun θ ↦ by
    have h1 := periodic_circleMap c r θ
    have h2 : deriv (circleMap c r) (θ + 2 * Real.pi) = deriv (circleMap c r) θ := by
      have : circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r θ
      simp [deriv_circleMap, this]
    simp only [H, h1, h2]
  have hint_star : star (∫ θ in (0 : ℝ)..2 * Real.pi, H θ) =
      (-1 : ℂ) ^ js.length * ∫ θ in (0 : ℝ)..2 * Real.pi, H θ := by
    change RCLike.conjLIE.toLinearIsometry (∫ θ in (0 : ℝ)..2 * Real.pi, H θ) = _
    rw [← RCLike.conjLIE.toLinearIsometry.intervalIntegral_comp_comm H]
    have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi, RCLike.conjLIE.toLinearIsometry (H θ)) =
        (-1 : ℂ) ^ js.length * ∫ θ in (0 : ℝ)..2 * Real.pi, H (Real.pi - θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      change star (H θ) = _; dsimp only [H]; rw [star_mul, hstar_deriv, hstar_g]; ring
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left H Real.pi (a := 0) (b := 2 * Real.pi)
    rw [sub_zero, show Real.pi - 2 * Real.pi = -Real.pi by ring] at hsub
    have hper2 := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper2
    rw [hsub, hper2]
  have hpre : star (((-I) ^ qs.length) / (2 * (Real.pi : ℂ) * Complex.I)) * (-1 : ℂ) ^ js.length =
      ((-I) ^ qs.length) / (2 * (Real.pi : ℂ) * Complex.I) := by
    have hlen_js : (-1 : ℂ) ^ js.length = (-1 : ℂ) ^ qs.length * (-1) := by
      simp [js, pow_succ]
    have hI : I ^ qs.length = (-1 : ℂ) ^ qs.length * (-I) ^ qs.length := by
      rw [← mul_pow]; congr 1; ring
    have h1 : (-1 : ℂ) ^ qs.length * (-1 : ℂ) ^ qs.length = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hlen_js, star_div₀, star_pow, star_neg, star_mul, star_mul]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_neg]
    rw [hI, div_mul_eq_mul_div,
      show (-1 : ℂ) ^ qs.length * (-I) ^ qs.length * ((-1 : ℂ) ^ qs.length * (-1)) =
        ((-1 : ℂ) ^ qs.length * (-1 : ℂ) ^ qs.length) * (-I) ^ qs.length * (-1) by ring,
      h1, one_mul, show (-I * ((Real.pi : ℂ) * 2)) = (2 * (Real.pi : ℂ) * I) * (-1) by ring,
      mul_div_mul_right _ _ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [generalResidueAt, hlen, TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral,
    smul_eq_mul]
  change star ((((-I) ^ qs.length) / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, H θ) =
    ((-I) ^ qs.length) / (2 * (Real.pi : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..2 * Real.pi, H θ
  rw [star_mul, hint_star]
  linear_combination (∫ θ in (0 : ℝ)..2 * Real.pi, H θ) * hpre

theorem star_generalResidue (p : ℕ) (r : ℝ) (js : List (ℤ × Sign)) :
    star (generalResidue p r js) = generalResidue p r js :=
  star_generalResidueAt (muBar p) (omegaStar p) r js

/-! ### 4. Abstract representation formulas (`actionofL`) and symmetry (`psmirabilis`) -/

/-- Action of `J A` on `f_j^σ(μ)` when `A` shifts mode `j` to `j + κ` (`Lsacts`). -/
theorem cJX_modeShift_fEig {μ : ℝ} {κ : ℤ} {A : YSpace →L[ℂ] XSpace} (hA : IsModeShift κ A)
    {j : ℤ} (hj' : ((j + κ : ℤ) : ℝ) + μ ≠ 0) (σ : Sign) :
    cJX (A (fEig j σ μ)) =
      ∑ σ₁ : Sign, (-I * σ₁.toComplex * entCoeffAt μ A (j + κ) j σ₁ σ) •
        inclYX (fEig (j + κ) σ₁ μ) := by
  have hOm : 0 < OmegaVal (j + κ) μ := by rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj')
  have hr2 : ((1 / Real.sqrt (2 * OmegaVal (j + κ) μ) : ℝ) : ℂ) ^ 2 *
      (OmegaVal (j + κ) μ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), ← Complex.ofReal_mul]
    simpa using congrArg Complex.ofReal
      (by field_simp [hOm.ne'] : (1 / (2 * OmegaVal (j + κ) μ)) * OmegaVal (j + κ) μ = 1 / 2)
  set v : E2 := (A (fEig j σ μ)).coeff (j + κ)
  have hent (σ₁ : Sign) : entCoeffAt μ A (j + κ) j σ₁ σ =
      v 0 * star (fEigVec (j + κ) σ₁ μ 0) + v 1 * star (fEigVec (j + κ) σ₁ μ 1) := by
    rw [entCoeffAt, sesqForm_eq_tsum, tsum_eq_single (j + κ)]
    · simp only [v, coeff_inclYX, coeff_fEig, ↓reduceIte]
    · intro k hk; simp [hk]
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n = j + κ
  · subst hn
    have hc (σ₁ : Sign) (i : Fin 2) :
        (inclYX (fEig (j + κ) σ₁ μ)).coeff (j + κ) i = fEigVec (j + κ) σ₁ μ i := by simp
    refine ext_E2 ?_ ?_
    · rw [sum_sign, CircleSobolev.coeff_add, CircleSobolev.coeff_smul, CircleSobolev.coeff_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, coeff_cJX, cJ2_apply_zero, hc, hc, smul_eq_mul, smul_eq_mul, hent, hent]
      simp only [fEigVec_apply_zero, fEigVec_apply_one, Sign.toComplex_pos, Sign.toComplex_neg,
        Sign.cSqrt_pos, Sign.cSqrt_neg, Sign.flip_pos, Sign.flip_neg, star_neg, star_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_one]
      generalize ((1 / Real.sqrt (2 * OmegaVal (j + κ) μ) : ℝ) : ℂ) = s at hr2 ⊢
      change v 1 = _
      ring_nf; simp only [I_sq, I_pow_three]
      linear_combination -2 * v 1 * hr2
    · rw [sum_sign, CircleSobolev.coeff_add, CircleSobolev.coeff_smul, CircleSobolev.coeff_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, coeff_cJX, cJ2_apply_one, hc, hc, smul_eq_mul, smul_eq_mul, hent, hent]
      simp only [fEigVec_apply_zero, fEigVec_apply_one, Sign.toComplex_pos, Sign.toComplex_neg,
        Sign.cSqrt_pos, Sign.cSqrt_neg, Sign.flip_pos, Sign.flip_neg, star_neg, star_mul,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_one]
      generalize ((1 / Real.sqrt (2 * OmegaVal (j + κ) μ) : ℝ) : ℂ) = s at hr2 ⊢
      change -v 0 = _
      ring_nf; simp only [I_sq, I_pow_three]
      linear_combination 2 * v 0 * hr2
  · refine ext_E2 ?_ ?_ <;>
      simp [sum_sign, hn, fEig_def, hA.coeff_eq_zero _ hn]

/-- Cumulative mode shift `j + κ₁ + … + κ_m` along the first `m` operators in execution order. -/
def modePrefix (j : ℤ) (fwd : List (ℤ × (YSpace →L[ℂ] XSpace))) (m : ℕ) : ℤ :=
  j + ((fwd.take m).map Prod.fst).sum
theorem modePrefix_def (j : ℤ) (fwd : List (ℤ × (YSpace →L[ℂ] XSpace))) (m : ℕ) :
    modePrefix j fwd m = j + ((fwd.take m).map Prod.fst).sum := by rfl

/-- Sign sequence `(σ, σ₁, …, σ_q)` indexed by `0, 1, …, q`. -/
def sigAt (σ : Sign) {q : ℕ} (σs : Fin q → Sign) : ℕ → Sign
  | 0 => σ
  | m + 1 => if hm : m < q then σs ⟨m, hm⟩ else σ
@[simp] theorem sigAt_zero (σ : Sign) {q : ℕ} (σs : Fin q → Sign) : sigAt σ σs 0 = σ := by rfl
@[simp] theorem sigAt_succ_lt (σ : Sign) {q : ℕ} (σs : Fin q → Sign) {m : ℕ} (hm : m < q) :
    sigAt σ σs (m + 1) = σs ⟨m, hm⟩ := by simp [sigAt, hm]
@[simp] theorem sigAt_succ_not_lt (σ : Sign) {q : ℕ} (σs : Fin q → Sign) {m : ℕ} (hm : ¬ m < q) :
    sigAt σ σs (m + 1) = σ := by simp [sigAt, hm]

theorem modePrefix_zero (j : ℤ) (fwd : List (ℤ × (YSpace →L[ℂ] XSpace))) :
    modePrefix j fwd 0 = j := by simp [modePrefix]

theorem modePrefix_succ (j : ℤ) (fwd : List (ℤ × (YSpace →L[ℂ] XSpace))) {m : ℕ}
    (hm : m < fwd.length) :
    modePrefix j fwd (m + 1) = modePrefix j fwd m + (fwd[m]).1 := by
  rw [modePrefix, modePrefix, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  ring

theorem modePrefix_length (j : ℤ) (fwd : List (ℤ × (YSpace →L[ℂ] XSpace))) :
    modePrefix j fwd fwd.length = j + (fwd.map Prod.fst).sum := by
  simp [modePrefix]

private theorem resChain_fEig {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ))
    (ops : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (hops : ∀ p ∈ ops, IsModeShift p.1 p.2)
    (j : ℤ) (hj : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + μ ≠ 0) (σ : Sign) :
    resChain μ lam (ops.map Prod.snd) (inclYX (fEig j σ μ)) =
      ∑ σs : Fin ops.length → Sign,
        ((-I) ^ ops.length *
          (∏ m : Fin ops.length,
            (σs m).toComplex *
              entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
                (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
          ((lam - I * (omegaVal j σ μ : ℂ)) ::
            List.ofFn fun m : Fin ops.length ↦
              lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod⁻¹) •
        fEig (modePrefix j ops.reverse ops.length) (sigAt σ σs ops.length) μ := by
  induction ops with
  | nil =>
    simp only [List.length_nil, List.map_nil, resChain, pow_zero, one_mul, List.reverse_nil,
      modePrefix_zero, sigAt, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    exact R0_XY_fEig hlam j σ
  | cons p ops ih =>
    have hp : IsModeShift p.1 p.2 := hops p (List.mem_cons_self ..)
    have hops' : ∀ q ∈ ops, IsModeShift q.1 q.2 := fun q hq ↦ hops q (List.mem_cons_of_mem _ hq)
    have hpre_eq : ∀ m ≤ ops.length,
        modePrefix j (p :: ops).reverse m = modePrefix j ops.reverse m := by
      intro m hm
      rw [modePrefix, modePrefix, List.reverse_cons,
        List.take_append_of_le_length (by simpa using hm)]
    have hj' : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + μ ≠ 0 := fun m hm ↦ by
      rw [← hpre_eq m hm]; exact hj m (Nat.le_succ_of_le hm)
    have hlast_idx : modePrefix j (p :: ops).reverse (ops.length + 1) =
        modePrefix j ops.reverse ops.length + p.1 := by
      rw [modePrefix_succ j _ (by simp), hpre_eq ops.length le_rfl]
      simp [List.getElem_append_right]
    have hj_last : ((modePrefix j ops.reverse ops.length + p.1 : ℤ) : ℝ) + μ ≠ 0 := by
      rw [← hlast_idx]; exact hj (ops.length + 1) le_rfl
    simp only [List.map_cons, List.length_cons, resChain, ContinuousLinearMap.comp_apply,
      ih hops' hj', map_sum, map_smul]
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (ops.length + 1) ↦ Sign) _]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σs _ ↦ ?_
    rw [cJX_modeShift_fEig hp hj_last, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ_last _ ↦ ?_
    rw [map_smul, R0_XY_fEig hlam, smul_smul, smul_smul]
    let τs : Fin (ops.length + 1) → Sign :=
      (Fin.snocEquiv fun _ : Fin (ops.length + 1) ↦ Sign) (σ_last, σs)
    have hτ_cast (m : Fin ops.length) : τs m.castSucc = σs m := by simp [τs]
    have hτ_last : τs (Fin.last ops.length) = σ_last := by simp [τs]
    have hsig_eq (m : ℕ) (hm : m ≤ ops.length) : sigAt σ τs m = sigAt σ σs m := by
      rcases m with _ | m
      · rfl
      · simp only [sigAt, Nat.lt_of_succ_le hm, Nat.lt_succ_of_le (Nat.le_of_succ_le hm),
          ↓reduceDIte]
        exact hτ_cast ⟨m, Nat.lt_of_succ_le hm⟩
    have hsig_top : sigAt σ τs (ops.length + 1) = σ_last := by
      simp only [sigAt, Nat.lt_succ_self, ↓reduceDIte]; exact hτ_last
    have hrev_cast (m : Fin ops.length) : (p :: ops).reverse[m.1] = ops.reverse[m.1] := by simp
    have hrev_last : (p :: ops).reverse[ops.length] = p := by
      simp [List.getElem_append_right]
    have hprod_ent :
        (∏ m : Fin (ops.length + 1),
          (τs m).toComplex *
            entCoeffAt μ ((p :: ops).reverse[m.1]).2 (modePrefix j (p :: ops).reverse (m.1 + 1))
              (modePrefix j (p :: ops).reverse m.1) (τs m) (sigAt σ τs m.1)) =
        (∏ m : Fin ops.length,
          (σs m).toComplex *
            entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
              (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
          (σ_last.toComplex *
            entCoeffAt μ p.2 (modePrefix j ops.reverse ops.length + p.1)
              (modePrefix j ops.reverse ops.length) σ_last (sigAt σ σs ops.length)) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun m _ ↦ ?_
        simp only [Fin.val_castSucc]
        rw [hτ_cast, hrev_cast, hpre_eq (m.1 + 1) m.2, hpre_eq m.1 (Nat.le_of_lt m.2),
          hsig_eq m.1 (Nat.le_of_lt m.2)]
      · simp only [Fin.val_last, hτ_last, hrev_last, hlast_idx, hpre_eq ops.length le_rfl,
          hsig_eq ops.length le_rfl]
    have hprod_den :
        ((lam - I * (omegaVal j σ μ : ℂ)) ::
          List.ofFn fun m : Fin (ops.length + 1) ↦
            lam - I * (omegaVal (modePrefix j (p :: ops).reverse (m.1 + 1)) (τs m) μ : ℂ)).prod⁻¹ =
        ((lam - I * (omegaVal j σ μ : ℂ)) ::
          List.ofFn fun m : Fin ops.length ↦
            lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod⁻¹ *
          (lam - I * (omegaVal (modePrefix j ops.reverse ops.length + p.1) σ_last μ : ℂ))⁻¹ := by
      rw [List.ofFn_succ_last, List.prod_cons, List.prod_append, List.prod_singleton,
        Fin.val_last, hτ_last, hlast_idx, mul_inv, mul_inv]
      have hofn : (List.ofFn fun m : Fin ops.length ↦
          lam - I * (omegaVal (modePrefix j (p :: ops).reverse (m.castSucc.1 + 1))
            (τs m.castSucc) μ : ℂ)) =
          List.ofFn fun m : Fin ops.length ↦
            lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ) := by
        refine List.ofFn_inj.2 (funext fun m ↦ ?_)
        change lam - I * (omegaVal (modePrefix j (p :: ops).reverse (m.1 + 1))
          (τs m.castSucc) μ : ℂ) = _
        rw [hτ_cast, hpre_eq (m.1 + 1) m.2]
      rw [hofn, List.prod_cons, mul_inv]; ring
    rw [hlast_idx, hsig_top, hprod_ent, hprod_den]
    congr 1
    simp only [pow_succ]
    ring

private theorem continuousOn_sum {ι : Type*} {X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {t : Set X} {f : ι → X → E} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem cycleIntegral_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (s : Finset ι) (f : ι → ℂ → E) (C : TauCeti.Contour.Cycle)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (TauCeti.Contour.Cycle.trace C)) :
    TauCeti.Contour.Cycle.integral (fun lam ↦ ∑ i ∈ s, f i lam) C =
      ∑ i ∈ s, TauCeti.Contour.Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using TauCeti.Contour.Cycle.integral_smul (0 : ℂ) (fun _ ↦ (0 : E)) C
  | insert a s ha ih =>
    have hsum_cont : ContinuousOn (fun lam ↦ ∑ i ∈ s, f i lam) (TauCeti.Contour.Cycle.trace C) :=
      continuousOn_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [TauCeti.Contour.Cycle.integral_add (hf a (Finset.mem_insert_self a s)) hsum_cont,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem continuousAt_resChain {μ : ℝ} (l : List (YSpace →L[ℂ] XSpace)) {lam : ℂ}
    (hlam : ∀ k : ℤ, ∀ τ : Sign, lam ≠ I * (omegaVal k τ μ : ℂ)) :
    ContinuousAt (fun z ↦ resChain μ z l) lam := by
  induction l with
  | nil => exact (analyticAt_R0_XY hlam).continuousAt
  | cons A l ihl =>
    have h1 : ContinuousAt (fun z ↦ A.comp (resChain μ z l)) lam :=
      ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace A).continuous.continuousAt).comp ihl
    have h2 : ContinuousAt (fun z ↦ cJX.comp (A.comp (resChain μ z l))) lam :=
      ((ContinuousLinearMap.compL ℂ XSpace XSpace XSpace cJX).continuous.continuousAt).comp h1
    exact (analyticAt_R0_XY hlam).continuousAt.clm_comp h2

private theorem continuousOn_inv_modeProd {μ ω₀ r : ℝ} (ops : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (j : ℤ) (σ : Sign) (σs : Fin ops.length → Sign)
    (hoff : ∀ (k : ℤ) (τ : Sign),
      I * (omegaVal k τ μ : ℂ) ∉
        TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :
    ContinuousOn
      (fun lam ↦
        (((lam - I * (omegaVal j σ μ : ℂ)) ::
          List.ofFn fun m : Fin ops.length ↦
            lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod)⁻¹)
      (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) := by
  have hprod_cont : Continuous fun z : ℂ ↦
      ((z - I * (omegaVal j σ μ : ℂ)) ::
        List.ofFn fun m : Fin ops.length ↦
          z - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod := by
    have heq :
        (fun z : ℂ ↦
          ((z - I * (omegaVal j σ μ : ℂ)) ::
            List.ofFn fun m : Fin ops.length ↦
              z - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod) =
        fun z : ℂ ↦ (z - I * (omegaVal j σ μ : ℂ)) *
          ∏ m : Fin ops.length,
            (z - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)) :=
      funext fun z ↦ by simp [List.prod_ofFn]
    rw [heq]; fun_prop
  refine hprod_cont.continuousOn.inv₀ fun lam htr h0 ↦ ?_
  simp only [List.prod_cons, mul_eq_zero, sub_eq_zero, List.prod_eq_zero_iff,
    List.mem_ofFn] at h0
  rcases h0 with rfl | ⟨m, hm⟩
  · exact hoff j σ htr
  · exact hoff (modePrefix j ops.reverse (m.1 + 1)) (σs m) (hm ▸ htr)

private theorem calPAt_apply_eq_integral (μ ω₀ r : ℝ) (As : List (YSpace →L[ℂ] XSpace))
    (x : XSpace)
    (hcont : ContinuousOn (fun lam ↦ resChain μ lam As)
      (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r))) :
    calPAt μ ω₀ r As x =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        TauCeti.Contour.Cycle.integral (fun lam ↦ resChain μ lam As x)
          (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) := by
  set c : ℂ := I * (ω₀ : ℂ)
  have hderiv : Continuous (deriv (circleMap c r)) := by
    rw [funext (deriv_circleMap c r)]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hcomp : Continuous (fun θ : ℝ ↦ resChain μ (circleMap c r θ) As) :=
    hcont.comp_continuous (continuous_circleMap c r) fun θ ↦ by
      rw [TauCeti.Contour.Cycle.trace_circleCycle]; exact circleMap_mem_sphere' c r θ
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap c r) θ • resChain μ (circleMap c r θ) As)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (hderiv.smul hcomp).intervalIntegrable 0 (2 * Real.pi)
  rw [calPAt, smul_apply, TauCeti.Contour.Cycle.integral_circleCycle,
    TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral, circleIntegral,
    ContinuousLinearMap.intervalIntegral_apply hint]
  simp only [smul_apply]

/-- Action of `\mathcal{P}[A_q, …, A_1]` on `f_j^σ(μ)` (`actionofL` `(ii)`, `\eqref{hppar}`). -/
theorem calPAt_modeShift_fEig {μ ω₀ r : ℝ}
    (ops : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (hops : ∀ p ∈ ops, IsModeShift p.1 p.2)
    (j : ℤ) (hj : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + μ ≠ 0) (σ : Sign)
    (hoff : ∀ (k : ℤ) (τ : Sign),
      I * (omegaVal k τ μ : ℂ) ∉
        TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :
    calPAt μ ω₀ r (ops.map Prod.snd) (inclYX (fEig j σ μ)) =
      ∑ σs : Fin ops.length → Sign,
        ((∏ m : Fin ops.length,
            (σs m).toComplex *
              entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
                (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
          generalResidueAt μ ω₀ r
            ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
              (modePrefix j ops.reverse (m.1 + 1), σs m))) •
        fEig (modePrefix j ops.reverse ops.length) (sigAt σ σs ops.length) μ := by
  have hcont_res : ContinuousOn (fun lam ↦ resChain μ lam (ops.map Prod.snd))
      (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :=
    fun lam htr ↦ (continuousAt_resChain _ fun k τ h ↦ hoff k τ (h ▸ htr)).continuousWithinAt
  let termFn (σs : Fin ops.length → Sign) (lam : ℂ) : YSpace :=
    (((-I) ^ ops.length *
      (∏ m : Fin ops.length,
        (σs m).toComplex *
          entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
            (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1))) *
      (((lam - I * (omegaVal j σ μ : ℂ)) ::
        List.ofFn fun m : Fin ops.length ↦
          lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod)⁻¹) •
    fEig (modePrefix j ops.reverse ops.length) (sigAt σ σs ops.length) μ
  have hcont_term (σs : Fin ops.length → Sign) :
      ContinuousOn (termFn σs)
        (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :=
    (continuousOn_const.mul (continuousOn_inv_modeProd ops j σ σs hoff)).smul continuousOn_const
  calc
    calPAt μ ω₀ r (ops.map Prod.snd) (inclYX (fEig j σ μ))
        = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
            TauCeti.Contour.Cycle.integral
              (fun lam ↦ resChain μ lam (ops.map Prod.snd) (inclYX (fEig j σ μ)))
              (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) :=
        calPAt_apply_eq_integral _ _ _ _ _ hcont_res
    _ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
          TauCeti.Contour.Cycle.integral
            (fun lam ↦ ∑ σs : Fin ops.length → Sign, termFn σs lam)
            (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) :=
        congrArg _ <| TauCeti.Contour.Cycle.integral_congr fun lam htr ↦
          resChain_fEig (fun k τ h ↦ hoff k τ (h ▸ htr)) ops hops j hj σ
    _ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
          ∑ σs : Fin ops.length → Sign,
            TauCeti.Contour.Cycle.integral (termFn σs)
              (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r) :=
        congrArg _ <| cycleIntegral_finset_sum Finset.univ termFn _ fun σs _ ↦ hcont_term σs
    _ = ∑ σs : Fin ops.length → Sign,
          ((∏ m : Fin ops.length,
              (σs m).toComplex *
                entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
                  (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
            generalResidueAt μ ω₀ r
              ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
                (modePrefix j ops.reverse (m.1 + 1), σs m))) •
          fEig (modePrefix j ops.reverse ops.length) (sigAt σ σs ops.length) μ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σs _ ↦ ?_
        have hlen : (((j, σ) :: List.ofFn fun m : Fin ops.length ↦
            (modePrefix j ops.reverse (m.1 + 1), σs m)).length - 1) = ops.length := by simp
        have hden_eq :
            (fun lam ↦ (((((j, σ) :: List.ofFn fun m : Fin ops.length ↦
              (modePrefix j ops.reverse (m.1 + 1), σs m)).map
              fun q ↦ lam - I * (omegaVal q.1 q.2 μ : ℂ)).prod)⁻¹)) =
            fun lam ↦
              (((lam - I * (omegaVal j σ μ : ℂ)) ::
                List.ofFn fun m : Fin ops.length ↦
                  lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1))
                    (σs m) μ : ℂ)).prod)⁻¹ := by
          ext lam; simp [Function.comp_def]
        dsimp only [termFn]
        rw [TauCeti.Contour.Cycle.integral_smul_const, smul_smul, generalResidueAt, hlen, hden_eq]
        have hsmul := TauCeti.Contour.Cycle.integral_smul (𝕜 := ℂ) (E := ℂ)
          ((-I) ^ ops.length *
            ∏ m : Fin ops.length,
              (σs m).toComplex *
                entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
                  (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1))
          (fun lam ↦ (((lam - I * (omegaVal j σ μ : ℂ)) ::
            List.ofFn fun m : Fin ops.length ↦
              lam - I * (omegaVal (modePrefix j ops.reverse (m.1 + 1)) (σs m) μ : ℂ)).prod)⁻¹)
          (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)
        simp only [smul_eq_mul] at hsmul
        rw [hsmul]
        congr 1
        simp only [div_eq_inv_mul]; ring

/-- Action of `\mathcal{P}[A_q, …, A_1]` on `f_j^σ(μ̄_p)` (`actionofL` `(ii)`, `\eqref{hppar}`). -/
theorem calP_modeShift_fEig {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (ops : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (hops : ∀ q ∈ ops, IsModeShift q.1 q.2)
    (j : ℤ) (hj : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + muBar p ≠ 0) (σ : Sign) :
    calP p r (ops.map Prod.snd) (inclYX (fEig j σ (muBar p))) =
      ∑ σs : Fin ops.length → Sign,
        ((∏ m : Fin ops.length,
            (σs m).toComplex *
              entCoeff p (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
                (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
          generalResidue p r
            ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
              (modePrefix j ops.reverse (m.1 + 1), σs m))) •
        fEig (modePrefix j ops.reverse ops.length) (sigAt σ σs ops.length) (muBar p) :=
  calPAt_modeShift_fEig ops hops j hj σ hr.not_mem_trace

private theorem sesqForm_sum_left {ι : Type*} (s : Finset ι) (f : ι → XSpace) (g : XSpace) :
    sesqForm (∑ i ∈ s, f i) g = ∑ i ∈ s, sesqForm (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Matrix element `(B_{q+1} \mathcal{P}[B_q, …, B_1] f_j^σ, f_{j'}^{σ'})` (`\eqref{cBactspar}`). -/
theorem sesqForm_modeShift_calPAt {μ ω₀ r : ℝ}
    (B_last : YSpace →L[ℂ] XSpace) (ops : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (hops : ∀ q ∈ ops, IsModeShift q.1 q.2)
    (j j' : ℤ) (hj : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + μ ≠ 0) (σ σ' : Sign)
    (hoff : ∀ (k : ℤ) (τ : Sign),
      I * (omegaVal k τ μ : ℂ) ∉
        TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :
    sesqForm (B_last (calPAt μ ω₀ r (ops.map Prod.snd) (inclYX (fEig j σ μ))))
        (inclYX (fEig j' σ' μ)) =
      ∑ σs : Fin ops.length → Sign,
        (∏ m : Fin ops.length, (σs m).toComplex) *
          entCoeffAt μ B_last j' (modePrefix j ops.reverse ops.length) σ'
            (sigAt σ σs ops.length) *
          (∏ m : Fin ops.length,
            entCoeffAt μ (ops.reverse[m.1]).2 (modePrefix j ops.reverse (m.1 + 1))
              (modePrefix j ops.reverse m.1) (σs m) (sigAt σ σs m.1)) *
          generalResidueAt μ ω₀ r
            ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
              (modePrefix j ops.reverse (m.1 + 1), σs m)) := by
  rw [calPAt_modeShift_fEig ops hops j hj σ hoff, map_sum, sesqForm_sum_left]
  refine Finset.sum_congr rfl fun σs _ ↦ ?_
  rw [map_smul, sesqForm_smul_left, Finset.prod_mul_distrib]
  change _ * entCoeffAt μ B_last j' (modePrefix j ops.reverse ops.length) σ'
    (sigAt σ σs ops.length) = _
  ring

/-- Conjugate matrix element `(B₁ f_j^σ, \mathcal{P}[B₂*, …, B_{q+1}*] f_{j'}^{σ'})`
(`\eqref{cBactsparbis}`). -/
theorem sesqForm_modeShift_calPAt_right {μ ω₀ r : ℝ}
    (B_first : YSpace →L[ℂ] XSpace)
    (fwdOps adjOps : List (ℤ × (YSpace →L[ℂ] XSpace)))
    (hlen : adjOps.length = fwdOps.length)
    (hadj_shift : ∀ q ∈ adjOps, IsModeShift q.1 q.2)
    (hadj_rel : ∀ (m : ℕ) (hm : m < fwdOps.length) (u v : YSpace),
      sesqForm ((fwdOps[m]).2 u) (inclYX v) =
        sesqForm (inclYX u) ((adjOps[m]'(hlen ▸ hm)).2 v))
    (j j' : ℤ) (hj' : ∀ m ≤ adjOps.length, (modePrefix j' adjOps m : ℝ) + μ ≠ 0)
    (σ σ' : Sign)
    (hoff : ∀ (k : ℤ) (τ : Sign),
      I * (omegaVal k τ μ : ℂ) ∉
        TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :
    sesqForm (B_first (fEig j σ μ))
        (inclYX (calPAt μ ω₀ r (adjOps.reverse.map Prod.snd) (inclYX (fEig j' σ' μ)))) =
      ∑ σs : Fin adjOps.length → Sign,
        (∏ m : Fin adjOps.length, (σs m).toComplex) *
          (∏ m : Fin adjOps.length,
            entCoeffAt μ (fwdOps[m.1]'(hlen ▸ m.2)).2
              (modePrefix j' adjOps m.1) (modePrefix j' adjOps (m.1 + 1))
              (sigAt σ' σs m.1) (σs m)) *
          entCoeffAt μ B_first (modePrefix j' adjOps adjOps.length) j
            (sigAt σ' σs adjOps.length) σ *
          generalResidueAt μ ω₀ r
            ((j', σ') :: List.ofFn fun m : Fin adjOps.length ↦
              (modePrefix j' adjOps (m.1 + 1), σs m)) := by
  have hadj_rev : ∀ q ∈ adjOps.reverse, IsModeShift q.1 q.2 :=
    fun q hq ↦ hadj_shift q (List.mem_reverse.1 hq)
  have hj'_rev : ∀ m ≤ adjOps.reverse.length,
      (modePrefix j' adjOps.reverse.reverse m : ℝ) + μ ≠ 0 := by
    simpa using hj'
  rw [sesqForm_symm, calPAt_modeShift_fEig adjOps.reverse hadj_rev j' hj'_rev σ' hoff, map_sum,
    sesqForm_sum_left, star_sum]
  simp only [List.reverse_reverse]
  let e : (Fin adjOps.length → Sign) ≃ (Fin adjOps.reverse.length → Sign) :=
    Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (List.length_reverse (as := adjOps)).symm)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σs _ ↦ ?_
  set τs : Fin adjOps.reverse.length → Sign := e σs
  have hτ (m : Fin adjOps.length) : τs ⟨m.1, by simp [m.2]⟩ = σs m := by
    dsimp [τs, e, Equiv.piCongrLeft']; simp
  have hsig_eq (k : ℕ) : sigAt σ' τs k = sigAt σ' σs k := by
    rcases k with _ | k
    · rfl
    · by_cases hk : k < adjOps.length
      · have hk' : k < adjOps.reverse.length := by simpa using hk
        simp only [sigAt, hk, hk', ↓reduceDIte]; exact hτ ⟨k, hk⟩
      · have hk' : ¬k < adjOps.reverse.length := by simpa using hk
        simp only [sigAt, hk, hk', ↓reduceDIte]
  rw [map_smul, sesqForm_smul_left, star_mul, star_mul, Finset.prod_mul_distrib, star_mul,
    star_prod, star_prod, star_generalResidueAt]
  have hprod1 : (∏ m : Fin adjOps.reverse.length, star (τs m).toComplex) =
      ∏ m : Fin adjOps.length, (σs m).toComplex := by
    rw [← (finCongr (List.length_reverse (as := adjOps)).symm).prod_comp]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change star (τs ⟨m.1, by simp [m.2]⟩).toComplex = (σs m).toComplex
    rw [hτ]; cases σs m <;> simp
  have hprod2 : (∏ m : Fin adjOps.reverse.length,
        star (entCoeffAt μ (adjOps[m.1]'(by simpa using m.2)).2
          (modePrefix j' adjOps (m.1 + 1)) (modePrefix j' adjOps m.1) (τs m) (sigAt σ' τs m.1))) =
      ∏ m : Fin adjOps.length, entCoeffAt μ (fwdOps[m.1]'(hlen ▸ m.2)).2
        (modePrefix j' adjOps m.1) (modePrefix j' adjOps (m.1 + 1)) (sigAt σ' σs m.1) (σs m) := by
    rw [← (finCongr (List.length_reverse (as := adjOps)).symm).prod_comp]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change star (entCoeffAt μ (adjOps[m.1]).2 (modePrefix j' adjOps (m.1 + 1))
      (modePrefix j' adjOps m.1) (τs ⟨m.1, by simp [m.2]⟩) (sigAt σ' τs m.1)) = _
    have hst := congrArg star (star_entCoeffAt μ (hadj_rel m.1 (hlen ▸ m.2))
      (modePrefix j' adjOps m.1) (modePrefix j' adjOps (m.1 + 1)) (sigAt σ' σs m.1) (σs m))
    rw [star_star] at hst; rw [hτ, hsig_eq, ← hst]
  have hfirst : star (sesqForm (inclYX (fEig (modePrefix j' adjOps adjOps.reverse.length)
        (sigAt σ' τs adjOps.reverse.length) μ)) (B_first (fEig j σ μ))) =
      entCoeffAt μ B_first (modePrefix j' adjOps adjOps.length) j
        (sigAt σ' σs adjOps.length) σ := by
    rw [hsig_eq, List.length_reverse, ← sesqForm_symm]; rfl
  have hres : generalResidueAt μ ω₀ r ((j', σ') :: List.ofFn fun m : Fin adjOps.reverse.length ↦
          (modePrefix j' adjOps (m.1 + 1), τs m)) =
      generalResidueAt μ ω₀ r ((j', σ') :: List.ofFn fun m : Fin adjOps.length ↦
          (modePrefix j' adjOps (m.1 + 1), σs m)) := by
    congr 2; refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]; exact Prod.ext rfl (hτ ⟨i, by simpa using hi2⟩)
  rw [hfirst, hres, hprod1, hprod2]; ring

/-- Symmetry identity (`psmirabilis`): if `ω_j^σ = ω_{j'}^{σ'}`, then
`(B_{q+1} \mathcal{P}[B_q, …, B_1] f_j^σ, f_{j'}^{σ'}) =
(B_1 f_j^σ, \mathcal{P}[B_2*, …, B_{q+1}*] f_{j'}^{σ'})`. -/
theorem psmirabilisAt {μ ω₀ r : ℝ}
    (ops adjOps : List (ℤ × (YSpace →L[ℂ] XSpace))) (hlen : adjOps.length = ops.length)
    (hops : ∀ p ∈ ops, IsModeShift p.1 p.2) (hadj : ∀ p ∈ adjOps, IsModeShift p.1 p.2)
    (hadj_neg : ∀ (m : ℕ) (hm : m < ops.length), (adjOps[m]'(hlen ▸ hm)).1 = -(ops[m]).1)
    (hadj_rel : ∀ (m : ℕ) (hm : m < ops.length) (u v : YSpace),
      sesqForm ((ops[m]).2 u) (inclYX v) = sesqForm (inclYX u) ((adjOps[m]'(hlen ▸ hm)).2 v))
    (hne : ops ≠ []) {j j' : ℤ} {σ σ' : Sign} (hω : omegaVal j σ μ = omegaVal j' σ' μ)
    (hj : ∀ m ≤ ops.tail.length, (modePrefix j ops.tail.reverse m : ℝ) + μ ≠ 0)
    (hj' : ∀ m ≤ adjOps.dropLast.length, (modePrefix j' adjOps.dropLast m : ℝ) + μ ≠ 0)
    (hoff : ∀ (k : ℤ) (τ : Sign),
      I * (omegaVal k τ μ : ℂ) ∉
        TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (ω₀ : ℂ)) r)) :
    sesqForm ((ops.head hne).2 (calPAt μ ω₀ r ((ops.tail).map Prod.snd) (inclYX (fEig j σ μ))))
        (inclYX (fEig j' σ' μ)) =
      sesqForm ((ops.getLast hne).2 (fEig j σ μ))
        (inclYX (calPAt μ ω₀ r ((adjOps.dropLast.reverse).map Prod.snd)
          (inclYX (fEig j' σ' μ)))) := by
  have hops_tail : ∀ p ∈ ops.tail, IsModeShift p.1 p.2 :=
    fun p hp ↦ hops p (List.mem_of_mem_tail hp)
  have hadj_dl : ∀ p ∈ adjOps.dropLast, IsModeShift p.1 p.2 :=
    fun p hp ↦ hadj p (List.dropLast_subset _ hp)
  have hhead_shift : IsModeShift (ops.head hne).1 (ops.head hne).2 := hops _ (List.head_mem hne)
  have hlast_shift : IsModeShift (ops.getLast hne).1 (ops.getLast hne).2 :=
    hops _ (List.getLast_mem hne)
  have hlen_pos : 0 < ops.length := List.length_pos_of_ne_nil hne
  have htl : ops.tail.length = ops.length - 1 := List.length_tail
  have hq : ops.tail.length = adjOps.dropLast.length := by
    simp [List.length_tail, List.length_dropLast, hlen]
  have hrev_len : ops.tail.reverse.length = ops.tail.length := List.length_reverse
  have hsum_all : (ops.map Prod.fst).sum = (ops.tail.map Prod.fst).sum + (ops.head hne).1 := by
    conv_lhs => rw [(List.cons_head_tail hne).symm]
    simp only [List.map_cons, List.sum_cons]; ring
  have hsum_all2 :
      (ops.map Prod.fst).sum = (ops.dropLast.map Prod.fst).sum + (ops.getLast hne).1 := by
    conv_lhs => rw [(List.dropLast_append_getLast hne).symm]
    simp
  have hadj_sum_dl : (adjOps.dropLast.map Prod.fst).sum = -(ops.dropLast.map Prod.fst).sum := by
    have h1 : (adjOps.dropLast.map Prod.fst).sum =
        ∑ m : Fin adjOps.dropLast.length, (adjOps.dropLast[m.1]).1 := by
      rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have h2 : (ops.dropLast.map Prod.fst).sum =
        ∑ m : Fin adjOps.dropLast.length,
          (ops.dropLast[m.1]'(by
            have := m.2; simp only [List.length_dropLast, hlen] at this ⊢; exact this)).1 := by
      rw [← List.sum_ofFn]; congr 1
      exact List.ext_getElem (by simp [List.length_dropLast, hlen]) fun _ _ _ ↦ by simp
    rw [h1, h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hm_lt : m.1 < ops.length := by
        have := m.2; simp only [List.length_dropLast, hlen] at this; omega
      simp only [List.getElem_dropLast]; exact hadj_neg m.1 hm_lt
  rw [sesqForm_modeShift_calPAt (ops.head hne).2 ops.tail hops_tail j j' hj σ σ' hoff,
    sesqForm_modeShift_calPAt_right (ops.getLast hne).2 ops.dropLast adjOps.dropLast
      (by simp [List.length_dropLast, hlen]) hadj_dl
      (fun m hm u v ↦ by
        simp only [List.getElem_dropLast]
        exact hadj_rel m (by simp only [List.length_dropLast] at hm; omega) u v)
      j j' hj' σ σ' hoff]
  by_cases hj_match : j' = j + (ops.map Prod.fst).sum
  · subst hj_match
    let ePerm : (Fin ops.tail.length → Sign) ≃ (Fin adjOps.dropLast.length → Sign) :=
      Equiv.piCongrLeft' (fun _ ↦ Sign) (Fin.revPerm.trans (finCongr hq))
    rw [← Equiv.sum_comp ePerm]
    refine Finset.sum_congr rfl fun σs _ ↦ ?_
    set τs : Fin adjOps.dropLast.length → Sign := ePerm σs
    have hτ (m : Fin adjOps.dropLast.length) :
        τs m = σs ⟨ops.tail.length - 1 - m.1, by omega⟩ := by
      dsimp [τs, ePerm, Equiv.piCongrLeft', Fin.revPerm, finCongr]
      exact congrArg σs (Fin.ext (by simp; omega))
    have hpre_rel (k : ℕ) (hk : k ≤ ops.tail.length) :
        modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast k =
          if k = 0 then j + (ops.map Prod.fst).sum
          else modePrefix j ops.tail.reverse (ops.tail.length + 1 - k) := by
      induction k with
      | zero => simp [modePrefix_zero]
      | succ k ih =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [modePrefix_succ _ _ (by omega), ih (Nat.le_of_succ_le hk)]
        have hadj_k : (adjOps.dropLast[k]'(by omega)).1 = -(ops[k]'(by omega)).1 := by
          simp only [List.getElem_dropLast]; exact hadj_neg k (by omega)
        rw [hadj_k]
        rcases k with _ | k
        · simp only [↓reduceIte]
          have h0 : (ops[0]'hlen_pos).1 = (ops.head hne).1 := by
            cases ops with | nil => exact absurd rfl hne | cons _ _ => rfl
          rw [h0, show ops.tail.length + 1 - 1 = ops.tail.reverse.length by omega,
            modePrefix_length, List.map_reverse, List.sum_reverse, hsum_all]; ring
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hstep : modePrefix j ops.tail.reverse (ops.tail.length + 1 - (k + 1)) =
              modePrefix j ops.tail.reverse (ops.tail.length - (k + 1)) +
                (ops.tail.reverse[ops.tail.length - (k + 1)]'(by omega)).1 := by
            rw [show ops.tail.length + 1 - (k + 1) = (ops.tail.length - (k + 1)) + 1 by omega]
            exact modePrefix_succ j ops.tail.reverse (by omega)
          have htail_elem : (ops.tail.reverse[ops.tail.length - (k + 1)]'(by omega)).1 =
              (ops[k + 1]'(by omega)).1 := by
            rw [List.getElem_reverse]
            have hidx : ops.tail.length - 1 - (ops.tail.length - (k + 1)) = k := by omega
            simp only [hidx, List.getElem_tail]
          rw [show ops.tail.length + 1 - (k + 1 + 1) = ops.tail.length - (k + 1) by omega,
            hstep, htail_elem]; ring
    have hprod_sig : (∏ m : Fin ops.tail.length, (σs m).toComplex) =
          ∏ m : Fin adjOps.dropLast.length, (τs m).toComplex := by
      rw [← (Fin.revPerm.trans (finCongr hq)).prod_comp]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hidx : (Fin.revPerm.trans (finCongr hq)) m = ⟨ops.tail.length - 1 - m.1, by omega⟩ := by
        ext; simp [Fin.revPerm]; omega
      rw [hidx, hτ]; congr 2; ext; simp; omega
    let fL : Fin (ops.tail.length + 1) → ℂ := fun i ↦
      if hi : i.1 = 0 then
        entCoeffAt μ (ops.head hne).2 (j + (ops.map Prod.fst).sum)
          (modePrefix j ops.tail.reverse ops.tail.length) σ' (sigAt σ σs ops.tail.length)
      else
        entCoeffAt μ (ops.tail.reverse[ops.tail.length - i.1]'(by omega)).2
          (modePrefix j ops.tail.reverse (ops.tail.length - i.1 + 1))
          (modePrefix j ops.tail.reverse (ops.tail.length - i.1))
          (σs ⟨ops.tail.length - i.1, by omega⟩) (sigAt σ σs (ops.tail.length - i.1))
    let fR : Fin (ops.tail.length + 1) → ℂ := fun i ↦
      if hi : i.1 < ops.tail.length then
        entCoeffAt μ (ops.dropLast[i.1]'(by simp [List.length_dropLast]; omega)).2
          (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast i.1)
          (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (i.1 + 1))
          (sigAt σ' τs i.1) (τs ⟨i.1, by omega⟩)
      else
        entCoeffAt μ (ops.getLast hne).2
          (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast adjOps.dropLast.length) j
          (sigAt σ' τs adjOps.dropLast.length) σ
    have sigAt_eq_of_eq {σ₀ : Sign} {q : ℕ} (v : Fin q → Sign) {a b : ℕ} (hab : a = b) :
        sigAt σ₀ v a = sigAt σ₀ v b := hab ▸ rfl
    have hfLR (i : Fin (ops.tail.length + 1)) : fL i = fR i := by
      by_cases hi0 : i.1 = 0
      · by_cases hq0 : ops.tail.length = 0
        · simp only [fL, fR, hi0, ↓reduceDIte]
          have hdl0 : adjOps.dropLast.length = 0 := by omega
          have hops1 : ops.head hne = ops.getLast hne := by
            rcases List.length_eq_one_iff.1 (by omega : ops.length = 1) with ⟨x, hx⟩; simp [hx]
          simp [hq0, hdl0, modePrefix_zero, sigAt, hops1]
        · simp only [fL, fR, hi0, ↓reduceDIte]
          have hd0 : (ops.dropLast[0]'(by simp [List.length_dropLast]; omega)).2 =
              (ops.head hne).2 := by
            simp only [List.getElem_dropLast]
            cases ops with | nil => exact absurd rfl hne | cons _ _ => rfl
          have hm1 : modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (0 + 1) =
              modePrefix j ops.tail.reverse ops.tail.length := by
            rw [zero_add, hpre_rel 1 (by omega)]; simp
          have hs1 : τs ⟨0, by omega⟩ = sigAt σ σs ops.tail.length := by
            rw [hτ]; obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq0
            rw [sigAt_eq_of_eq σs hq']
            simp only [sigAt, show q' < ops.tail.length by omega, ↓reduceDIte]
            congr 1; ext; simp [hq']
          have hpos0 : 0 < ops.tail.length := by omega
          simp only [hpos0, ↓reduceDIte]
          rw [hd0, modePrefix_zero, hm1, show sigAt σ' τs 0 = σ' by rfl, hs1]
      · by_cases hiq : i.1 < ops.tail.length
        · simp only [fL, fR, hi0, hiq, ↓reduceDIte]
          have hop_eq : (ops.tail.reverse[ops.tail.length - i.1]'(by omega)).2 =
              (ops.dropLast[i.1]'(by simp [List.length_dropLast]; omega)).2 := by
            rw [List.getElem_reverse, List.getElem_dropLast]
            have hidx : ops.tail.length - 1 - (ops.tail.length - i.1) = i.1 - 1 := by omega
            simp only [hidx, List.getElem_tail, show i.1 - 1 + 1 = i.1 by omega]
          have hm1 : modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast i.1 =
              modePrefix j ops.tail.reverse (ops.tail.length - i.1 + 1) := by
            rw [hpre_rel i.1 (Nat.le_of_lt hiq), ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
            congr 1; omega
          have hm2 : modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (i.1 + 1) =
              modePrefix j ops.tail.reverse (ops.tail.length - i.1) := by
            rw [hpre_rel (i.1 + 1) hiq,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _)]; congr 1; omega
          have hs1 : sigAt σ' τs i.1 = σs ⟨ops.tail.length - i.1, by omega⟩ := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            rw [sigAt_eq_of_eq τs hk]
            simp only [sigAt, show k < adjOps.dropLast.length by omega, ↓reduceDIte]
            rw [hτ]; congr 1; ext; simp; omega
          have hs2 : τs ⟨i.1, by omega⟩ = sigAt σ σs (ops.tail.length - i.1) := by
            rw [hτ]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ops.tail.length - i.1 ≠ 0)
            rw [sigAt_eq_of_eq σs hm]
            simp only [sigAt, show m < ops.tail.length by omega, ↓reduceDIte]
            congr 1; ext; simp; omega
          rw [hop_eq, hm1, hm2, hs1, hs2]
        · have hi_eq : i.1 = ops.tail.length := by omega
          have hq_pos : 0 < ops.tail.length := by omega
          simp only [fL, fR, hi0, hiq, ↓reduceDIte]
          have hop_eq : (ops.tail.reverse[ops.tail.length - i.1]'(by omega)).2 =
              (ops.getLast hne).2 := by
            have h0 : ops.tail.length - i.1 = 0 := by omega
            simp only [h0]; rw [List.getElem_reverse]
            simp only [Nat.sub_zero, List.getElem_tail]; rw [List.getLast_eq_getElem]
            congr 2; rw [htl]; omega
          have hm1 : modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast
              adjOps.dropLast.length =
              modePrefix j ops.tail.reverse (ops.tail.length - i.1 + 1) := by
            rw [← hq, hpre_rel _ le_rfl, ite_eq_right_iff.mpr fun h ↦ absurd h hq_pos.ne',
              hi_eq, Nat.sub_self, zero_add]; congr 1; omega
          have hs1 : sigAt σ' τs adjOps.dropLast.length =
              σs ⟨ops.tail.length - i.1, by omega⟩ := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
            rw [sigAt_eq_of_eq τs (show adjOps.dropLast.length = k + 1 by omega)]
            simp only [sigAt, show k < adjOps.dropLast.length by omega, ↓reduceDIte]
            rw [hτ]; congr 1; ext; simp [hi_eq, hk]
          rw [hop_eq, hm1,
            show modePrefix j ops.tail.reverse (ops.tail.length - i.1) = j by
              simp [hi_eq, modePrefix_zero],
            hs1, show sigAt σ σs (ops.tail.length - i.1) = σ by simp [hi_eq, sigAt] ]
    have hprodL : ∏ i : Fin (ops.tail.length + 1), fL i =
        entCoeffAt μ (ops.head hne).2 (j + (ops.map Prod.fst).sum)
          (modePrefix j ops.tail.reverse ops.tail.length) σ' (sigAt σ σs ops.tail.length) *
        ∏ m : Fin ops.tail.length, entCoeffAt μ
          (ops.tail.reverse[m.1]'(by rw [hrev_len]; exact m.2)).2
          (modePrefix j ops.tail.reverse (m.1 + 1))
          (modePrefix j ops.tail.reverse m.1) (σs m) (sigAt σ σs m.1) := by
      rw [Fin.prod_univ_succ]; congr 1
      rw [← Equiv.prod_comp Fin.revPerm]; refine Finset.prod_congr rfl fun m _ ↦ ?_
      dsimp only [fL]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hsub : ops.tail.length - ((Fin.revPerm m : ℕ) + 1) = m.1 := by simp [Fin.revPerm]; omega
      have hm_eq : (⟨ops.tail.length - ((Fin.revPerm m : ℕ) + 1), by omega⟩ :
          Fin ops.tail.length) = m := by ext; exact hsub
      have hop_sub : (ops.tail.reverse[ops.tail.length - ((Fin.revPerm m : ℕ) + 1)]'
          (by omega)).2 = (ops.tail.reverse[m.1]'(by rw [hrev_len]; exact m.2)).2 := by
        congr 2
      rw [hop_sub, hm_eq, hsub]
    have hprodR : ∏ i : Fin (ops.tail.length + 1), fR i =
        (∏ m : Fin adjOps.dropLast.length,
          entCoeffAt μ (ops.dropLast[m.1]'(by simp [List.length_dropLast]; omega)).2
            (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast m.1)
            (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (m.1 + 1))
            (sigAt σ' τs m.1) (τs m)) *
        entCoeffAt μ (ops.getLast hne).2
          (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast adjOps.dropLast.length) j
          (sigAt σ' τs adjOps.dropLast.length) σ := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · rw [← (finCongr hq.symm).prod_comp]; refine Finset.prod_congr rfl fun m _ ↦ ?_
        dsimp only [fR]
        have hval : ((finCongr hq.symm m).castSucc : ℕ) = m.1 := by simp
        have hlt : ((finCongr hq.symm m).castSucc : ℕ) < ops.tail.length := by rw [hval]; omega
        simp only [hlt, ↓reduceDIte]
        have hm_fin :
            (⟨((finCongr hq.symm m).castSucc : ℕ), by omega⟩ : Fin adjOps.dropLast.length) =
            m := by ext; exact hval
        have hd_eq : (ops.dropLast[((finCongr hq.symm m).castSucc : ℕ)]'(by
            simp [List.length_dropLast]; omega)).2 =
            (ops.dropLast[m.1]'(by simp [List.length_dropLast]; omega)).2 := by congr 2
        rw [hd_eq, hm_fin, hval]
      · dsimp only [fR]; simp
    have hent_all := hprodL.symm.trans ((Finset.prod_congr rfl fun i _ ↦ hfLR i).trans hprodR)
    have hres_eq : generalResidueAt μ ω₀ r
          ((j, σ) :: List.ofFn fun m : Fin ops.tail.length ↦
            (modePrefix j ops.tail.reverse (m.1 + 1), σs m)) =
        generalResidueAt μ ω₀ r
          ((j + (ops.map Prod.fst).sum, σ') :: List.ofFn fun m : Fin adjOps.dropLast.length ↦
            (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (m.1 + 1), τs m)) := by
      have htail_eq : (List.ofFn fun m : Fin adjOps.dropLast.length ↦
            (modePrefix (j + (ops.map Prod.fst).sum) adjOps.dropLast (m.1 + 1), τs m)) =
          (List.ofFn fun m : Fin ops.tail.length ↦
            (modePrefix j ops.tail.reverse (m.1 + 1), σs m)).reverse := by
        refine List.ext_getElem (by simp [hq]) fun i hi1 hi2 ↦ ?_
        simp only [List.length_ofFn, List.length_reverse] at hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
        rw [hpre_rel (i + 1) (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _), hτ]
        exact Prod.ext (congrArg (modePrefix j ops.tail.reverse) (by omega))
          (congrArg σs (Fin.ext (by simp)))
      rw [htail_eq]
      have hperm : ((j + (ops.map Prod.fst).sum, σ') :: List.ofFn fun m : Fin ops.tail.length ↦
            (modePrefix j ops.tail.reverse (m.1 + 1), σs m)).Perm
          ((j + (ops.map Prod.fst).sum, σ') :: (List.ofFn fun m : Fin ops.tail.length ↦
            (modePrefix j ops.tail.reverse (m.1 + 1), σs m)).reverse) :=
        List.Perm.cons _ (List.reverse_perm _).symm
      rw [← generalResidueAt_perm μ ω₀ r hperm]
      exact generalResidueAt_congr_omega μ ω₀ r
        (List.Forall₂.cons hω (List.forall₂_same.2 fun _ _ ↦ rfl))
    rw [hprod_sig, hres_eq, mul_assoc (∏ m : Fin adjOps.dropLast.length, (τs m).toComplex),
      hent_all, ← mul_assoc (∏ m : Fin adjOps.dropLast.length, (τs m).toComplex)]
  · refine Eq.trans (Finset.sum_eq_zero fun σs _ ↦ ?_) (Finset.sum_eq_zero fun σs _ ↦ ?_).symm
    · have hne1 : j' ≠ modePrefix j ops.tail.reverse ops.tail.length + (ops.head hne).1 := by
        rw [← hrev_len, modePrefix_length, List.map_reverse, List.sum_reverse, add_assoc,
          ← hsum_all]; exact hj_match
      rw [entCoeffAt_eq_zero_of_ne hhead_shift hne1]; simp
    · have hne2 : modePrefix j' adjOps.dropLast adjOps.dropLast.length ≠
          j + (ops.getLast hne).1 := by
        rw [modePrefix_length, hadj_sum_dl]; intro heq; apply hj_match; linarith [hsum_all2]
      rw [entCoeffAt_eq_zero_of_ne hlast_shift hne2]; simp

/-- Symmetry identity (`psmirabilis`) specialized to `BJetModeOp` at `μ̄_p`. -/
theorem psmirabilis {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ [])
    {j j' : ℤ} {σ σ' : Sign} (hω : omegaVal j σ (muBar p) = omegaVal j' σ' (muBar p))
    (hmu : muBar p ∉ Set.range (Int.cast : ℤ → ℝ)) :
    sesqForm
        (BJetModeOp p (ls.head hne).1.1 (ls.head hne).1.2 (ls.head hne).2
          (calP p r (ls.tail.map fun x ↦ BJetModeOp p x.1.1 x.1.2 x.2)
            (inclYX (fEig j σ (muBar p)))))
        (inclYX (fEig j' σ' (muBar p))) =
      sesqForm
        (BJetModeOp p (ls.getLast hne).1.1 (ls.getLast hne).1.2 (ls.getLast hne).2
          (fEig j σ (muBar p)))
        (inclYX (calP p r
          (ls.dropLast.reverse.map fun x ↦ BJetModeOp p x.1.1 x.1.2 (-x.2))
          (inclYX (fEig j' σ' (muBar p))))) := by
  let ops : List (ℤ × (YSpace →L[ℂ] XSpace)) :=
    ls.map fun x ↦ (x.2, BJetModeOp p x.1.1 x.1.2 x.2)
  let adjOps : List (ℤ × (YSpace →L[ℂ] XSpace)) :=
    ls.map fun x ↦ (-x.2, BJetModeOp p x.1.1 x.1.2 (-x.2))
  have hops_ne : ops ≠ [] := fun h ↦ hne (List.map_eq_nil_iff.1 h)
  have hnot_zero (n : ℤ) : (n : ℝ) + muBar p ≠ 0 := fun h ↦ hmu ⟨-n, by push_cast; linarith⟩
  have h1 := psmirabilisAt ops adjOps (by simp [ops, adjOps])
    (fun q hq ↦ by
      rcases List.mem_map.1 hq with ⟨x, _, rfl⟩
      exact isModeShift_BJetModeOp p x.1.1 x.1.2 x.2)
    (fun q hq ↦ by
      rcases List.mem_map.1 hq with ⟨x, _, rfl⟩
      exact isModeShift_BJetModeOp p x.1.1 x.1.2 (-x.2))
    (fun m hm ↦ by simp [ops, adjOps])
    (fun m hm u v ↦ by simp [ops, adjOps, sesqForm_BJetModeOp])
    hops_ne hω (fun _ _ ↦ hnot_zero _) (fun _ _ ↦ hnot_zero _) hr.not_mem_trace
  have hhead : (ops.head hops_ne).2 =
      BJetModeOp p (ls.head hne).1.1 (ls.head hne).1.2 (ls.head hne).2 := by
    simp [ops, List.head_map]
  have hlast : (ops.getLast hops_ne).2 =
      BJetModeOp p (ls.getLast hne).1.1 (ls.getLast hne).1.2 (ls.getLast hne).2 := by
    simp [ops, List.getLast_map]
  have htail : ops.tail.map Prod.snd = ls.tail.map fun x ↦ BJetModeOp p x.1.1 x.1.2 x.2 := by
    simp [ops, List.map_tail, Function.comp_def]
  have hdl : adjOps.dropLast.reverse.map Prod.snd =
      ls.dropLast.reverse.map fun x ↦ BJetModeOp p x.1.1 x.1.2 (-x.2) := by
    have hmap_dl : adjOps.dropLast =
        ls.dropLast.map fun x ↦ (-x.2, BJetModeOp p x.1.1 x.1.2 (-x.2)) := by
      simp [adjOps, List.dropLast_eq_take, List.map_take]
    rw [hmap_dl, ← List.map_reverse, List.map_map]; rfl
  simpa only [calP, hhead, hlast, htail, hdl] using h1

/-! ### 5. Singleton contour residue and action of `P₀` on `f_j^σ(1/4)` at `p = 2` -/

theorem generalResidue_singleton {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (j : ℤ) (σ : Sign) :
    generalResidue p r [(j, σ)] =
      if (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos) then 1 else 0 := by
  let c : ℂ := I * (omegaStar p : ℂ)
  let z₀ : ℂ := I * (omegaVal j σ (muBar p) : ℂ)
  have hoff : z₀ ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle c r) :=
    hr.not_mem_trace j σ
  have hcauchy := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous
    (f := fun _ : ℂ ↦ (1 : ℂ)) (z := z₀) isOpen_univ (differentiableOn_const 1)
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _))
    (TauCeti.Contour.Cycle.isNullHomologous_univ _) hoff
  have hint_eq : TauCeti.Contour.Cycle.integral
      (fun lam ↦ ((([(j, σ)].map fun q ↦
        lam - I * (omegaVal q.1 q.2 (muBar p) : ℂ)).prod)⁻¹))
      (TauCeti.Contour.circleCycle c r) =
      2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.Cycle.windingNumber z₀ (TauCeti.Contour.circleCycle c r) := by
    simpa [z₀, one_div] using hcauchy
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  rw [generalResidue, generalResidueAt, show ([(j, σ)].length - 1) = 0 by rfl, pow_zero, hint_eq,
    ← mul_assoc, one_div_mul_cancel hpiI, one_mul]
  change TauCeti.Contour.Cycle.windingNumber z₀ (TauCeti.Contour.circleCycle c r) = _
  have hdist : dist z₀ c = |omegaVal j σ (muBar p) - omegaStar p| := by
    rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  by_cases hcol : (j, σ) = (kIdx p, .neg) ∨ (j, σ) = (kPrimeIdx p, .pos)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcol h]
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (hdist.trans_lt ((hr.2 j σ).1 hcol))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcol]
    push Not at hcol
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.1.le
      (((hr.2 j σ).2 hcol.1 hcol.2).trans_eq hdist.symm)

/-- Action of the unperturbed Riesz projection `P₀` on `f_j^σ(1/4)` at `p = 2`. -/
theorem P0_Y_fEig_two {r : ℝ} (hr : IsSeparatingRadius 2 r) (j : ℤ) (σ : Sign) :
    P0_Y 2 r (fEig j σ (1 / 4)) =
      if (j, σ) = (0, .neg) ∨ (j, σ) = (2, .pos) then fEig j σ (1 / 4) else 0 := by
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  have hk0 : kIdx 2 = 0 := by simp [kIdx_def]
  have hk2 : kPrimeIdx 2 = 2 := by simp [kPrimeIdx_def, kIdx_def]
  have hj_ne : ∀ m ≤ ([] : List (ℤ × (YSpace →L[ℂ] XSpace))).length,
      (modePrefix j ([] : List (ℤ × (YSpace →L[ℂ] XSpace))).reverse m : ℝ) + muBar 2 ≠ 0 := by
    intro m _; rw [modePrefix]; simp only [List.reverse_nil, List.take_nil, List.map_nil,
      List.sum_nil, add_zero, hmu]
    intro h0
    have h4 : (4 : ℝ) * j = -1 := by linarith
    have h4z : 4 * j = -1 := by exact_mod_cast h4
    omega
  have h1 := calP_modeShift_fEig hr [] (by simp) j hj_ne σ
  simp only [List.map_nil, List.length_nil, List.reverse_nil, modePrefix_zero, sigAt,
    List.ofFn_zero, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, generalResidue_singleton hr j σ, hk0, hk2, hmu] at h1
  rw [P0_Y, ContinuousLinearMap.comp_apply, h1]
  split_ifs <;> simp

end Papers.arxiv_2401_14689

end
