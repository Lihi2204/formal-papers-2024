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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import Papers.arxiv_2401_14689.Defs

import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Unperturbed Eigenmodes, Symplectic Basis, and Resolvent `R₀ : X →L[ℂ] Y`

Section 1 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex`):
unperturbed eigenvectors `{f_j^σ(μ)}`, reversibility (`baserev`), symplectic orthogonality
(`sympbas`), completeness in `Y` and `X`, explicit bounded resolvent
`R0_XY : X →L[ℂ] Y` of `L_{μ,0}`, closedness and exact spectrum of `L_{μ,0}`
(`initialspectrum`), and complex analyticity of `λ ↦ R0_XY μ λ`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Unperturbed eigenmodes and symplectic basis -/

/-- Eigenvector identity `L_{μ,0} f_j^σ(μ) = i ω_j^σ(μ) f_j^σ(μ)` (`def:fsigmaj`). -/
theorem L0_fEig (j : ℤ) (σ : Sign) (μ : ℝ) :
    L0 μ (fEig j σ μ) = (I * (omegaVal j σ μ : ℂ)) • inclYX (fEig j σ μ) := by
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n = j
  · subst hn
    have hsq : ((|(n : ℝ) + μ| : ℝ) : ℂ) = (OmegaVal n μ : ℂ) ^ 2 := by
      rw [OmegaVal_def]; exact_mod_cast (Real.sq_sqrt (abs_nonneg _)).symm
    refine ext_E2 ?_ ?_
    · simp only [coeff_L0_zero, coeff_fEig, ↓reduceIte, fEigVec_apply_zero, fEigVec_apply_one,
        hsq, CircleSobolev.coeff_smul, Pi.smul_apply, coeff_inclYX, omegaVal_def]
      cases σ
      · simp; ring
      · simp; ring_nf; simp [I_sq]
    · simp only [coeff_L0_one, coeff_fEig, ↓reduceIte, fEigVec_apply_zero, fEigVec_apply_one,
        CircleSobolev.coeff_smul, Pi.smul_apply, coeff_inclYX, omegaVal_def]
      cases σ
      · simp; ring_nf; simp [I_sq]
      · simp; ring
  · refine ext_E2 ?_ ?_ <;> simp [hn]

/-- Reversibility of positive-branch eigenvectors: `ρ̄ f_j^+(μ) = f_j^+(μ)` (`baserev`). -/
theorem revRho_fEig_pos (j : ℤ) (μ : ℝ) : revRhoY (fEig j .pos μ) = fEig j .pos μ :=
  CircleSobolev.ext <| funext fun n ↦ ext_E2
    (by by_cases hn : n = j <;> simp [hn])
    (by by_cases hn : n = j <;> simp [hn])

/-- Reversibility of negative-branch eigenvectors: `ρ̄ f_j^-(μ) = -f_j^-(μ)` (`baserev`). -/
theorem revRho_fEig_neg (j : ℤ) (μ : ℝ) : revRhoY (fEig j .neg μ) = -fEig j .neg μ :=
  CircleSobolev.ext <| funext fun n ↦ ext_E2
    (by by_cases hn : n = j <;> simp [hn])
    (by by_cases hn : n = j <;> simp [hn])

/-- Symplectic orthogonality and normalization of `{f_j^σ(μ)}` (`sympbas`). -/
theorem sympForm_fEig {j j' : ℤ} {σ σ' : Sign} {μ : ℝ} (hj : (j : ℝ) + μ ≠ 0) :
    sympForm (inclYX (fEig j σ μ)) (inclYX (fEig j' σ' μ)) =
      if j = j' ∧ σ = σ' then -I * σ.toComplex else 0 := by
  have hOm : 0 < OmegaVal j μ := by rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
  have hr : ((1 / Real.sqrt (2 * OmegaVal j μ) : ℝ) : ℂ) ^ 2 * (OmegaVal j μ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
      ← Complex.ofReal_mul]
    simpa using congrArg Complex.ofReal
      (by field_simp [hOm.ne'] : (1 / (2 * OmegaVal j μ)) * OmegaVal j μ = 1 / 2)
  have hsum : sympForm (inclYX (fEig j σ μ)) (inclYX (fEig j' σ' μ)) =
      (cJ2 (fEigVec j σ μ)) 0 * star ((if j = j' then fEigVec j' σ' μ else 0) 0) +
        (cJ2 (fEigVec j σ μ)) 1 * star ((if j = j' then fEigVec j' σ' μ else 0) 1) := by
    rw [sympForm_def, sesqForm_eq_tsum, tsum_eq_single j]
    · simp
    · intro n hn; simp [hn]
  rw [hsum]
  by_cases hjj' : j = j'
  · subst hjj'
    cases σ <;> cases σ' <;>
      simp only [and_self, ↓reduceIte, cJ2_apply_zero, cJ2_apply_one, fEigVec_apply_zero,
        fEigVec_apply_one, Sign.cSqrt_pos, Sign.cSqrt_neg, Sign.flip_pos, Sign.flip_neg,
        Sign.toComplex_pos, Sign.toComplex_neg, star_mul, star_neg, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, neg_neg, mul_one, mul_neg, neg_mul]
    · linear_combination -2 * I * hr
    · ring_nf; simp [I_sq]
    · ring_nf; simp [I_sq]
    · linear_combination 2 * I * hr
  · simp [hjj']

private theorem not_int_add_ne_zero {μ : ℝ} (hμ : μ ∉ Set.range (Int.cast : ℤ → ℝ)) (j : ℤ) :
    (j : ℝ) + μ ≠ 0 := fun h ↦ hμ ⟨-j, by push_cast; linarith⟩

/-- Linear independence of the unperturbed eigenvectors `{f_j^σ(μ)}` for `μ ∉ ℤ`. -/
theorem linearIndependent_fEig {μ : ℝ} (hμ : μ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    LinearIndependent ℂ (fun p : ℤ × Sign ↦ fEig p.1 p.2 μ) := by
  refine linearIndependent_iff'.2 fun s g hg q hq ↦ ?_
  let φ : XSpace →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ sympForm f (inclYX (fEig q.1 q.2 μ))
      map_add' := fun _ _ ↦ sympForm_add_left _ _ _
      map_smul' := fun _ _ ↦ sympForm_smul_left _ _ _ }
  have h0 : φ (inclYX (∑ p ∈ s, g p • fEig p.1 p.2 μ)) = 0 := by rw [hg, map_zero, map_zero]
  rw [map_sum, map_sum] at h0
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
    sympForm_fEig (not_int_add_ne_zero hμ _), smul_eq_mul] at h0
  rw [Finset.sum_eq_single q (fun p _ hpq ↦ by
    have : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    simp [this]) (fun h ↦ absurd hq h)] at h0
  simp only [and_self, ↓reduceIte] at h0
  exact (mul_eq_zero.1 h0).resolve_right (by cases q.2 <;> simp [I_ne_zero])

private theorem single_mem_span_fEig {j : ℤ} {μ : ℝ} (hj : (j : ℝ) + μ ≠ 0) (v : E2) :
    CircleSobolev.single j v ∈
      Submodule.span ℂ (Set.range fun p : ℤ × Sign ↦ fEig p.1 p.2 μ) := by
  let Ω := OmegaVal j μ
  have hOm : 0 < Ω := by dsimp only [Ω]; rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
  let r := Real.sqrt (2 * Ω)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hr2 : ((r / 2 : ℝ) : ℂ) * ((1 / r : ℝ) : ℂ) = 1 / 2 := by
    simpa using congrArg Complex.ofReal (by field_simp [hr0] : (r / 2) * (1 / r) = 1 / 2)
  let α : ℂ := ((r / 2 : ℝ) : ℂ) * (-v 0 / (Ω : ℂ) - I * v 1)
  let β : ℂ := ((r / 2 : ℝ) : ℂ) * (I * v 0 / (Ω : ℂ) + v 1)
  have hα : α * ((1 / r : ℝ) : ℂ) = (1 / 2 : ℂ) * (-v 0 / (Ω : ℂ) - I * v 1) := by
    dsimp only [α]; rw [mul_right_comm, hr2]
  have hβ : β * ((1 / r : ℝ) : ℂ) = (1 / 2 : ℂ) * (I * v 0 / (Ω : ℂ) + v 1) := by
    dsimp only [β]; rw [mul_right_comm, hr2]
  have hv : α • fEigVec j .pos μ + β • fEigVec j .neg μ = v := by
    have hOmC : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hOm.ne'
    refine ext_E2 ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fEigVec_apply_zero,
        Sign.cSqrt_pos, Sign.cSqrt_neg]
      change α * -(((1 / r : ℝ) : ℂ) * 1 * (Ω : ℂ)) +
          β * -(((1 / r : ℝ) : ℂ) * I * (Ω : ℂ)) = v 0
      rw [mul_one, mul_neg, mul_neg, ← mul_assoc, hα,
        show β * (((1 / r : ℝ) : ℂ) * I * (Ω : ℂ)) = β * ((1 / r : ℝ) : ℂ) * I * (Ω : ℂ) by
          ring, hβ]
      field_simp [hOmC]; ring_nf; simp [I_sq]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fEigVec_apply_one,
        Sign.flip_pos, Sign.flip_neg, Sign.cSqrt_pos, Sign.cSqrt_neg]
      change α * (((1 / r : ℝ) : ℂ) * I) + β * (((1 / r : ℝ) : ℂ) * 1) = v 1
      rw [← mul_assoc, hα, mul_one, hβ]; field_simp [hOmC]; ring_nf; simp [I_sq]; ring
  rw [show CircleSobolev.single j v = α • fEig j .pos μ + β • fEig j .neg μ by
    rw [fEig_def, fEig_def, ← map_smul, ← map_smul, ← map_add, hv]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, .pos), rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, .neg), rfl⟩))

/-- Density of `span {f_j^σ(μ)}` in `Y = H^1(𝕋, ℂ^2)` for `μ ∉ ℤ`. -/
theorem dense_span_fEig_Y {μ : ℝ} (hμ : μ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Dense (Submodule.span ℂ (Set.range fun p : ℤ × Sign ↦ fEig p.1 p.2 μ) : Set YSpace) :=
  fun u ↦ mem_closure_of_tendsto (CircleSobolev.hasSum_single u) <| Filter.Eventually.of_forall
    fun _ ↦ Submodule.sum_mem _ fun j _ ↦ single_mem_span_fEig (not_int_add_ne_zero hμ j) _

/-- Density of `span {f_j^σ(μ)}` in `X = L^2(𝕋, ℂ^2)` for `μ ∉ ℤ`. -/
theorem dense_span_fEig_X {μ : ℝ} (hμ : μ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Dense (Submodule.span ℂ (Set.range fun p : ℤ × Sign ↦ inclYX (fEig p.1 p.2 μ)) :
      Set XSpace) := by
  let SY := Submodule.span ℂ (Set.range fun p : ℤ × Sign ↦ fEig p.1 p.2 μ)
  let SX := Submodule.span ℂ (Set.range fun p : ℤ × Sign ↦ inclYX (fEig p.1 p.2 μ))
  have himg : inclYX '' (SY : Set YSpace) ⊆ (SX : Set XSpace) := by
    rintro _ ⟨u, hu, rfl⟩; change inclYX u ∈ SX
    exact Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ Submodule.subset_span ⟨p, hp ▸ rfl⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact SX.add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact SX.smul_mem c hx) hu
  have h1 : Set.range inclYX ⊆ closure (SX : Set XSpace) := by
    rintro _ ⟨u, rfl⟩
    exact closure_mono himg (image_closure_subset_closure_image inclYX.continuous
      ⟨u, dense_span_fEig_Y hμ u, rfl⟩)
  exact dense_iff_closure_eq.2 <| Set.eq_univ_iff_forall.2 fun x ↦
    (denseRange_inclYX.closure_eq ▸ closure_minimal h1 isClosed_closure) (Set.mem_univ x)

/-! ### 2. Explicit resolvent `R₀ : X →L[ℂ] Y`, closedness, and spectrum of `L_{μ,0}` -/

private def r0Det (μ : ℝ) (lam : ℂ) (j : ℤ) : ℂ :=
  (lam - I * ((j : ℂ) + (μ : ℂ))) ^ 2 + ((|(j : ℝ) + μ| : ℝ) : ℂ)

private theorem r0Det_eq_mul (μ : ℝ) (lam : ℂ) (j : ℤ) :
    r0Det μ lam j =
      (lam - I * (omegaVal j .pos μ : ℂ)) * (lam - I * (omegaVal j .neg μ : ℂ)) := by
  have hsq : ((|(j : ℝ) + μ| : ℝ) : ℂ) = (OmegaVal j μ : ℂ) ^ 2 := by
    rw [OmegaVal_def]; exact_mod_cast (Real.sq_sqrt (abs_nonneg _)).symm
  simp only [r0Det, omegaVal_def, Sign.toReal_pos, Sign.toReal_neg, hsq]; push_cast
  ring_nf; simp [I_sq]

private theorem r0Det_ne_zero_iff (μ : ℝ) (lam : ℂ) (j : ℤ) :
    r0Det μ lam j ≠ 0 ↔
      lam ≠ I * (omegaVal j .pos μ : ℂ) ∧ lam ≠ I * (omegaVal j .neg μ : ℂ) := by
  rw [r0Det_eq_mul, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

private def r0ModeInv (μ : ℝ) (lam : ℂ) (j : ℤ) (v : E2) : E2 :=
  let a := lam - I * ((j : ℂ) + (μ : ℂ))
  let r : ℂ := ((|(j : ℝ) + μ| : ℝ) : ℂ)
  let Δ := r0Det μ lam j
  WithLp.toLp 2 ![(a * v 0 + r * v 1) / Δ, (-v 0 + a * v 1) / Δ]

private theorem norm_r0ModeInv_le (μ : ℝ) (lam : ℂ) :
    ∃ C ≥ 0, ∀ (j : ℤ) (v : E2),
      CircleSobolev.weight 1 j * ‖r0ModeInv μ lam j v‖ ≤ C * ‖v‖ := by
  let N : ℕ := Nat.ceil (2 * ‖lam‖ + 2 * |μ| + 8)
  have norm_E2_le (c₀ c₁ : ℂ) : ‖(WithLp.toLp 2 ![c₀, c₁] : E2)‖ ≤ ‖c₀‖ + ‖c₁‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [norm_nonneg c₀, norm_nonneg c₁]
  have mode_bound (j : ℤ) (v : E2) : ‖r0ModeInv μ lam j v‖ ≤
      ((2 * ‖lam - I * ((j : ℂ) + (μ : ℂ))‖ + |(j : ℝ) + μ| + 1) / ‖r0Det μ lam j‖) * ‖v‖ := by
    have hv0 : ‖v 0‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg ‖v 1‖]
    have hv1 : ‖v 1‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg ‖v 0‖]
    have h0 : ‖(lam - I * ((j : ℂ) + (μ : ℂ))) * v 0 +
        ((|(j : ℝ) + μ| : ℝ) : ℂ) * v 1‖ ≤
        (‖lam - I * ((j : ℂ) + (μ : ℂ))‖ + |(j : ℝ) + μ|) * ‖v‖ :=
      (norm_add_le _ _).trans <| by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
        nlinarith [abs_nonneg ((j : ℝ) + μ), norm_nonneg (lam - I * ((j : ℂ) + (μ : ℂ)))]
    have h2 : ‖-v 0 + (lam - I * ((j : ℂ) + (μ : ℂ))) * v 1‖ ≤
        (1 + ‖lam - I * ((j : ℂ) + (μ : ℂ))‖) * ‖v‖ :=
      (norm_add_le _ _).trans <| by
        simp only [norm_neg, norm_mul]; nlinarith [norm_nonneg (lam - I * ((j : ℂ) + (μ : ℂ)))]
    have h1 : ‖r0ModeInv μ lam j v‖ ≤
        ‖((lam - I * ((j : ℂ) + (μ : ℂ))) * v 0 + ((|(j : ℝ) + μ| : ℝ) : ℂ) * v 1) /
            r0Det μ lam j‖ +
          ‖(-v 0 + (lam - I * ((j : ℂ) + (μ : ℂ))) * v 1) / r0Det μ lam j‖ :=
      norm_E2_le _ _
    simp only [norm_div] at h1
    exact h1.trans ((add_le_add (div_le_div_of_nonneg_right h0 (norm_nonneg _))
      (div_le_div_of_nonneg_right h2 (norm_nonneg _))).trans_eq (by ring))
  have htail {j : ℤ} (hj : (N : ℝ) < |(j : ℝ)|) (v : E2) :
      CircleSobolev.weight 1 j * ‖r0ModeInv μ lam j v‖ ≤ 80 * ‖v‖ := by
    have hN : 2 * ‖lam‖ + 2 * |μ| + 8 ≤ N := Nat.le_ceil _
    set r : ℝ := |(j : ℝ) + μ|
    have h1j : 1 + |(j : ℝ)| ≤ 2 * r := by
      have : |(j : ℝ)| - |μ| ≤ r := by simpa [r] using abs_sub_abs_le_abs_sub (j : ℝ) (-μ)
      linarith [norm_nonneg lam]
    have hr8 : 8 ≤ r := by
      have : |(j : ℝ)| - |μ| ≤ r := by simpa [r] using abs_sub_abs_le_abs_sub (j : ℝ) (-μ)
      linarith [norm_nonneg lam, abs_nonneg μ]
    have hrlam : 2 * ‖lam‖ ≤ r := by
      have : |(j : ℝ)| - |μ| ≤ r := by simpa [r] using abs_sub_abs_le_abs_sub (j : ℝ) (-μ)
      linarith [abs_nonneg μ]
    set a : ℂ := lam - I * ((j : ℂ) + (μ : ℂ))
    have ha_up : ‖a‖ ≤ 3 / 2 * r := (norm_sub_le _ _).trans <| by
      rw [norm_mul, Complex.norm_I, one_mul, show ((j : ℂ) + (μ : ℂ)) = ((j + μ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]; linarith
    have ha_lo : r / 2 ≤ ‖a‖ := by
      have hnorm : ‖((j : ℂ) + (μ : ℂ))‖ = r := by
        rw [show (j : ℂ) + (μ : ℂ) = ((j + μ : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      have hsub := norm_sub_norm_le (I * ((j : ℂ) + (μ : ℂ))) lam
      rw [norm_sub_rev, norm_mul, Complex.norm_I, one_mul, hnorm] at hsub
      change r - ‖lam‖ ≤ ‖a‖ at hsub; linarith
    have hdet : r ^ 2 / 8 ≤ ‖r0Det μ lam j‖ := by
      have hsub := norm_sub_norm_le (a ^ 2) (-((r : ℝ) : ℂ))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _),
        norm_pow] at hsub
      have hsq : r ^ 2 / 4 ≤ ‖a‖ ^ 2 := by nlinarith [ha_lo, hr8]
      have hr2 : r ≤ r ^ 2 / 8 := by nlinarith
      exact (by linarith : r ^ 2 / 8 ≤ ‖a‖ ^ 2 - r).trans hsub
    have hnum : 2 * ‖a‖ + r + 1 ≤ 5 * r := by linarith
    have hw : CircleSobolev.weight 1 j = 1 + |(j : ℝ)| := by
      rw [CircleSobolev.weight_def, Real.rpow_one]
    have hfrac : (2 * ‖a‖ + r + 1) / ‖r0Det μ lam j‖ ≤ (5 * r) / (r ^ 2 / 8) :=
      div_le_div₀ (by positivity) hnum (by positivity) hdet
    have hmul := mul_le_mul h1j ((mode_bound j v).trans (mul_le_mul_of_nonneg_right hfrac
      (norm_nonneg v))) (by positivity) (by positivity)
    rw [hw]; refine hmul.trans_eq ?_; field_simp [(by linarith : r ≠ 0)]; ring
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let coeffBound : ℤ → ℝ := fun j ↦ CircleSobolev.weight 1 j *
    ((2 * ‖lam - I * ((j : ℂ) + (μ : ℂ))‖ + |(j : ℝ) + μ| + 1) / ‖r0Det μ lam j‖)
  let C := max 80 (S.sup' (Finset.nonempty_Icc.2 (by omega)) coeffBound)
  refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun j v ↦ ?_⟩
  by_cases hj : j ∈ S
  · have hle : coeffBound j ≤ C := (Finset.le_sup' coeffBound hj).trans (le_max_right _ _)
    calc CircleSobolev.weight 1 j * ‖r0ModeInv μ lam j v‖
        ≤ CircleSobolev.weight 1 j * (((2 * ‖lam - I * ((j : ℂ) + (μ : ℂ))‖ +
            |(j : ℝ) + μ| + 1) / ‖r0Det μ lam j‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mode_bound j v) (CircleSobolev.weight_nonneg 1 j)
      _ = coeffBound j * ‖v‖ := by simp only [coeffBound, mul_assoc]
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
  · have hjN : (N : ℝ) < |(j : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hj
      by_cases h1 : -(N : ℤ) ≤ j
      · exact_mod_cast (by have := hj h1; rw [abs_of_nonneg (by omega)]; omega : (N : ℤ) < |j|)
      · exact_mod_cast (by rw [abs_of_neg (by omega)]; omega : (N : ℤ) < |j|)
    exact (htail hjN v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))

/-- Explicit unperturbed resolvent `(λI - L_{μ,0})⁻¹ : X →L[ℂ] Y` (0 if `λ ∈ σ(L_{μ,0})`). -/
def R0_XY (μ : ℝ) (lam : ℂ) : XSpace →L[ℂ] YSpace := by
  classical
  exact if hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ) then
    let C := (norm_r0ModeInv_le μ lam).choose
    have hC := (norm_r0ModeInv_le μ lam).choose_spec
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨fun j ↦ r0ModeInv μ lam j (x.coeff j),
          CircleSobolev.memℓp_of_forall_le (s := 0) (t := 1) (a := x) (C := C) fun j ↦ by
            rw [CircleSobolev.weight_zero_left, one_mul]; exact hC.2 j (x.coeff j)⟩
        map_add' := fun x y ↦ CircleSobolev.ext <| funext fun j ↦ ext_E2
          (by simp [r0ModeInv, mul_add, add_div]; ring)
          (by simp [r0ModeInv, mul_add, add_div]; ring)
        map_smul' := fun c x ↦ CircleSobolev.ext <| funext fun j ↦ ext_E2
          (by simp [r0ModeInv, smul_eq_mul]; ring)
          (by simp [r0ModeInv, smul_eq_mul]; ring) }
      C fun x ↦ CircleSobolev.norm_le_of_forall_le (s := 0) (t := 1) (a := x) (b := _) (C := C)
        fun j ↦ by rw [CircleSobolev.weight_zero_left, one_mul]; exact hC.2 j (x.coeff j)
  else 0

private theorem coeff_R0_XY_eq {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) (x : XSpace) (j : ℤ) :
    (R0_XY μ lam x).coeff j = r0ModeInv μ lam j (x.coeff j) := by
  simp [R0_XY, hlam]

@[simp] theorem coeff_R0_XY_zero {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) (x : XSpace) (j : ℤ) :
    (R0_XY μ lam x).coeff j 0 =
      ((lam - I * ((j : ℂ) + (μ : ℂ))) * x.coeff j 0 + ((|(j : ℝ) + μ| : ℝ) : ℂ) * x.coeff j 1) /
        ((lam - I * ((j : ℂ) + (μ : ℂ))) ^ 2 + ((|(j : ℝ) + μ| : ℝ) : ℂ)) := by
  rw [coeff_R0_XY_eq hlam]; rfl

@[simp] theorem coeff_R0_XY_one {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) (x : XSpace) (j : ℤ) :
    (R0_XY μ lam x).coeff j 1 =
      (-x.coeff j 0 + (lam - I * ((j : ℂ) + (μ : ℂ))) * x.coeff j 1) /
        ((lam - I * ((j : ℂ) + (μ : ℂ))) ^ 2 + ((|(j : ℝ) + μ| : ℝ) : ℂ)) := by
  rw [coeff_R0_XY_eq hlam]; rfl

theorem L0_R0_XY_eq {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) (x : XSpace) :
    lam • inclYX (R0_XY μ lam x) - L0 μ (R0_XY μ lam x) = x := by
  refine CircleSobolev.ext <| funext fun j ↦ ?_
  have hΔ : (lam - I * ((j : ℂ) + (μ : ℂ))) ^ 2 + ((|(j : ℝ) + μ| : ℝ) : ℂ) ≠ 0 :=
    (r0Det_ne_zero_iff μ lam j).2 ⟨hlam j .pos, hlam j .neg⟩
  refine ext_E2 ?_ ?_
  · simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, coeff_inclYX, coeff_L0_zero,
      coeff_R0_XY_zero hlam, coeff_R0_XY_one hlam, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ]; ring
  · simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, coeff_inclYX, coeff_L0_one,
      coeff_R0_XY_zero hlam, coeff_R0_XY_one hlam, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ]; ring

theorem R0_XY_L0_eq {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) (u : YSpace) :
    R0_XY μ lam (lam • inclYX u - L0 μ u) = u := by
  refine CircleSobolev.ext <| funext fun j ↦ ?_
  have hΔ : (lam - I * ((j : ℂ) + (μ : ℂ))) ^ 2 + ((|(j : ℝ) + μ| : ℝ) : ℂ) ≠ 0 :=
    (r0Det_ne_zero_iff μ lam j).2 ⟨hlam j .pos, hlam j .neg⟩
  refine ext_E2 ?_ ?_
  · simp only [coeff_R0_XY_zero hlam, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      coeff_inclYX, coeff_L0_zero, coeff_L0_one, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ]; ring
  · simp only [coeff_R0_XY_one hlam, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
      coeff_inclYX, coeff_L0_zero, coeff_L0_one, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ]; ring

/-- On the unperturbed resolvent set, `inclYX ∘ R0_XY μ λ` inverts `λ I - L_{μ,0}`. -/
theorem isResolventAt_LUnbounded_zero (S : StokesWaveFamily) {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) :
    (LUnbounded S μ 0).IsResolventAt lam (inclYX.comp (R0_XY μ lam)) where
  mem_domain y := (mem_domain_LUnbounded S μ 0 _).2 ⟨R0_XY μ lam y, rfl⟩
  smul_sub_apply y := by
    have hcomp : (inclYX.comp (R0_XY μ lam)) y = inclYX (R0_XY μ lam y) := rfl
    rw [show (⟨(inclYX.comp (R0_XY μ lam)) y, _⟩ : (LUnbounded S μ 0).domain) =
        ⟨inclYX (R0_XY μ lam y), (mem_domain_LUnbounded S μ 0 _).2 ⟨R0_XY μ lam y, rfl⟩⟩ from
      Subtype.ext hcomp, LUnbounded_apply, LOp_zero, ContinuousLinearMap.comp_apply,
      L0_R0_XY_eq hlam]
  apply_smul_sub x := by
    obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ 0 _).1 x.2
    obtain rfl : x = ⟨inclYX u, (mem_domain_LUnbounded S μ 0 _).2 ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    rw [LUnbounded_apply, LOp_zero, ContinuousLinearMap.coe_comp, Function.comp_apply,
      R0_XY_L0_eq hlam]

theorem inclYX_comp_R0_XY_eq_resolvent (S : StokesWaveFamily) {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) :
    (LUnbounded S μ 0).resolvent lam = inclYX.comp (R0_XY μ lam) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_LUnbounded_zero S hlam)

/-- Closedness of the unperturbed operator `L_{μ,0}` on `X`. -/
theorem closed_LUnbounded_zero (S : StokesWaveFamily) (μ : ℝ) : (LUnbounded S μ 0).IsClosed := by
  refine LinearPMap.isClosed_of_mem_resolventSet
    (isResolventAt_LUnbounded_zero S (lam := (1 : ℂ)) fun j σ h ↦ ?_).mem_resolventSet
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self] at hre
  norm_num at hre

/-- Exact spectrum `σ(L_{μ,0}) = {i ω_j^σ(μ) : j ∈ ℤ, σ = ±}` (`initialspectrum`). -/
theorem spectrum_LUnbounded_zero (S : StokesWaveFamily) (μ : ℝ) :
    (LUnbounded S μ 0).spectrum = Set.range fun q : ℤ × Sign ↦ I * (omegaVal q.1 q.2 μ : ℂ) := by
  ext lam; constructor
  · intro hmem; rw [LinearPMap.mem_spectrum_iff] at hmem; by_contra hnot
    exact hmem (isResolventAt_LUnbounded_zero S (fun j σ heq ↦
      hnot ⟨(j, σ), heq.symm⟩)).mem_resolventSet
  · rintro ⟨⟨j, σ⟩, h⟩; dsimp only at h; subst h; rw [LinearPMap.mem_spectrum_iff]; intro hres
    by_cases hj : (j : ℝ) + μ = 0
    · have hjc : (j : ℂ) + (μ : ℂ) = 0 := by exact_mod_cast hj
      have hω : omegaVal j σ μ = 0 := by simp [omegaVal_def, OmegaVal_def, hj]
      let u : YSpace := CircleSobolev.single j (WithLp.toLp 2 ![0, 1])
      have hu0 : u ≠ 0 := fun h ↦ by
        have := congrArg (fun x : YSpace ↦ x.coeff j 1) h; simp [u] at this
      have heig : LUnbounded S μ 0 ⟨inclYX u, (mem_domain_LUnbounded S μ 0 _).2 ⟨u, rfl⟩⟩ =
          (I * (omegaVal j σ μ : ℂ)) • inclYX u := by
        rw [LUnbounded_apply, LOp_zero, hω, Complex.ofReal_zero, mul_zero, zero_smul]
        refine CircleSobolev.ext <| funext fun n ↦ ?_
        by_cases hn : n = j
        · subst hn; refine ext_E2 ?_ ?_ <;> simp [u, hj, hjc]
        · refine ext_E2 ?_ ?_ <;> simp [u, hn]
      have hz := LinearPMap.eq_zero_of_apply_eq_smul hres _ heig
      exact hu0 (inclYX_injective ((congrArg Subtype.val hz).trans (map_zero inclYX).symm))
    · have hOm : 0 < OmegaVal j μ := by rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
      have hf0 : fEig j σ μ ≠ 0 := fun h ↦ by
        have hc := congrArg (fun x : YSpace ↦ x.coeff j 1) h
        simp only [coeff_fEig, ↓reduceIte, fEigVec_apply_one, CircleSobolev.coeff_zero,
          Pi.zero_apply, PiLp.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, one_div,
          inv_eq_zero] at hc
        rcases hc with hsq | hcs
        · exact (Real.sqrt_pos.2 (by positivity)).ne' hsq
        · cases σ <;> simp [I_ne_zero] at hcs
      have heig : LUnbounded S μ 0 ⟨inclYX (fEig j σ μ),
            (mem_domain_LUnbounded S μ 0 _).2 ⟨fEig j σ μ, rfl⟩⟩ =
          (I * (omegaVal j σ μ : ℂ)) • inclYX (fEig j σ μ) := by
        rw [LUnbounded_apply, LOp_zero, L0_fEig]
      have hz := LinearPMap.eq_zero_of_apply_eq_smul hres _ heig
      exact hf0 (inclYX_injective ((congrArg Subtype.val hz).trans (map_zero inclYX).symm))

/-- Analyticity of `λ ↦ R0_XY μ λ : X →L[ℂ] Y` on `(LUnbounded S μ 0).resolventSet`. -/
theorem analyticAt_R0_XY {μ : ℝ} {lam₀ : ℂ}
    (hlam₀ : ∀ j : ℤ, ∀ σ : Sign, lam₀ ≠ I * (omegaVal j σ μ : ℂ)) :
    AnalyticAt ℂ (R0_XY μ) lam₀ := by
  let R₀ := R0_XY μ lam₀
  let R := inclYX.comp R₀
  let localR0 : ℂ → XSpace →L[ℂ] YSpace := fun lam ↦
    R₀.comp (Ring.inverse (1 - (lam₀ - lam) • R))
  have hinner : AnalyticAt ℂ (fun lam : ℂ ↦ (lam₀ - lam) • R) lam₀ := by fun_prop
  have hinv : AnalyticAt ℂ (fun lam : ℂ ↦ Ring.inverse (1 - (lam₀ - lam) • R)) lam₀ :=
    (analyticAt_inverse_one_sub ℂ (XSpace →L[ℂ] XSpace)).comp_of_eq hinner (by simp)
  have hloc : AnalyticAt ℂ localR0 lam₀ :=
    ((ContinuousLinearMap.compL ℂ XSpace XSpace YSpace).analyticAt_bilinear _).comp₂
      analyticAt_const hinv
  have heq : R0_XY μ =ᶠ[𝓝 lam₀] localR0 := by
    filter_upwards [hinner.continuousAt.norm.eventually_lt
        (continuousAt_const (y := (1 : ℝ))) (by simp)] with lam hmu
    have hunit : IsUnit (1 - (lam₀ - lam) • R) := isUnit_one_sub_of_norm_lt_one hmu
    let U : XSpace →L[ℂ] XSpace := Ring.inverse (1 - (lam₀ - lam) • R)
    have hUr : (1 - (lam₀ - lam) • R) * U = 1 := Ring.mul_inverse_cancel _ hunit
    have hUl : U * (1 - (lam₀ - lam) • R) = 1 := Ring.inverse_mul_cancel _ hunit
    have hright (y : XSpace) : lam • inclYX (localR0 lam y) - L0 μ (localR0 lam y) = y := by
      have h1 : U y - (lam₀ - lam) • inclYX (R₀ (U y)) = y := by
        simpa [R] using congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T y) hUr
      calc
        lam • inclYX (localR0 lam y) - L0 μ (localR0 lam y)
            = lam • inclYX (R₀ (U y)) - L0 μ (R₀ (U y)) := rfl
        _ = (lam₀ • inclYX (R₀ (U y)) - L0 μ (R₀ (U y))) -
              (lam₀ - lam) • inclYX (R₀ (U y)) := by module
        _ = U y - (lam₀ - lam) • inclYX (R₀ (U y)) := by
              rw [L0_R0_XY_eq hlam₀ (U y)]
        _ = y := h1
    have hleft (u : YSpace) : localR0 lam (lam • inclYX u - L0 μ u) = u := by
      have h1 : U (lam • inclYX u - L0 μ u) = lam₀ • inclYX u - L0 μ u := by
        have hstep : (1 - (lam₀ - lam) • R) (lam₀ • inclYX u - L0 μ u) =
            lam • inclYX u - L0 μ u := by
          have hr0 : R (lam₀ • inclYX u - L0 μ u) = inclYX u := by
            simp [R, R₀, R0_XY_L0_eq hlam₀ u]
          simp only [sub_apply, one_apply_eq_self, smul_apply, hr0]; module
        rw [← hstep]; exact congrArg (fun T : XSpace →L[ℂ] XSpace ↦ T _) hUl
      change R₀ (U (lam • inclYX u - L0 μ u)) = u
      rw [h1]; exact R0_XY_L0_eq hlam₀ u
    have hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ) := by
      intro j σ heq; subst heq
      by_cases hj : (j : ℝ) + μ = 0
      · have hjc : (j : ℂ) + (μ : ℂ) = 0 := by exact_mod_cast hj
        have hω : omegaVal j σ μ = 0 := by simp [omegaVal_def, OmegaVal_def, hj]
        let u : YSpace := CircleSobolev.single j (WithLp.toLp 2 ![0, 1])
        have hlu : (I * (omegaVal j σ μ : ℂ)) • inclYX u - L0 μ u = 0 := by
          rw [hω, Complex.ofReal_zero, mul_zero, zero_smul, zero_sub, neg_eq_zero]
          refine CircleSobolev.ext <| funext fun n ↦ ?_
          by_cases hn : n = j
          · subst hn; refine ext_E2 ?_ ?_ <;> simp [u, hj, hjc]
          · refine ext_E2 ?_ ?_ <;> simp [u, hn]
        have hu0 := hleft u; rw [hlu, map_zero] at hu0
        have := congrArg (fun x : YSpace ↦ x.coeff j 1) hu0; simp [u] at this
      · have hOm : 0 < OmegaVal j μ := by rw [OmegaVal_def]; exact Real.sqrt_pos.2 (abs_pos.2 hj)
        have hu0 := hleft (fEig j σ μ)
        rw [← L0_fEig, sub_self, map_zero] at hu0
        have hc := congrArg (fun x : YSpace ↦ x.coeff j 1) hu0.symm
        simp only [coeff_fEig, ↓reduceIte, fEigVec_apply_one, CircleSobolev.coeff_zero,
          Pi.zero_apply, PiLp.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, one_div,
          inv_eq_zero] at hc
        rcases hc with hsq | hcs
        · exact (Real.sqrt_pos.2 (by positivity)).ne' hsq
        · cases σ <;> simp [I_ne_zero] at hcs
    ext1 y
    have h := hleft (R0_XY μ lam y)
    rw [L0_R0_XY_eq hlam y] at h
    exact h.symm
  exact hloc.congr heq.symm

end Papers.arxiv_2401_14689

end
