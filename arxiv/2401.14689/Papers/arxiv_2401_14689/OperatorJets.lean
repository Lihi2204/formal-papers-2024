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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.Defs

/-!
# Fourier Harmonic Decomposition, Operator Jets, and Parity

Section 3 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1338–1422 and L1667–1715):
Fourier harmonic extraction `fourierHarmonicPart` (`notazione`), mode-shift predicate
`IsModeShift`, Taylor jet operators `BJetOp` / `BJet` and harmonic components
`BJetModeOp` / `BJetMode` (`Bsani`, `calB1`, `paritymatters`), adjoint symmetry (`Pellk*`),
Stokes coefficient harmonic support (`pklakl`), and even/odd Fourier parity (`cB evodd`).

## Formalization notes

* Erratum 2 (`paritymatters` / `entexp2`, `PD7.tex` L1710–1714 and L1745–1747): the source
  prints `B_{1,n}^{[\kappa]}` for `n = 1, 2, 3` with `p_{n-1}^{[\kappa]} \delta \varepsilon^{n-1}`
  and `κ ≢ n (mod 2)`, `|κ| ≤ n - 1`, which conflicts with `B2sano`–`B4sano` (`PD7.tex`
  L1398–1409), `cB evodd` (`PD7.tex` L1415–1420), and the `p_2^{[2]}` evaluation of `Θ`
  (`PD7.tex` L2165). The corrected jet `BJetMode p 1 n κ δ ε` has
  `p_n^{[\kappa]} \delta \varepsilon^n` supported on `κ ≡ n (mod 2)` with `|κ| ≤ n`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Fourier harmonic decomposition and mode-shift operators -/

private def fourierHarmonicMem (κ : ℤ) (A : YSpace →L[ℂ] XSpace) (u : YSpace) : XSpace :=
  ⟨fun n ↦ (A (CircleSobolev.single (n - κ) (u.coeff (n - κ)))).coeff n,
    (CircleSobolev.memℓp_weight_smul_iff _).2 <| by
      have hu : Summable fun n : ℤ ↦
          (‖A‖ * (CircleSobolev.weight 1 (n - κ) * ‖u.coeff (n - κ)‖)) ^ 2 := by
        simpa [mul_pow] using ((Equiv.subRight κ).summable_iff.2
          (CircleSobolev.hasSum_sq_weight_mul_norm_coeff u).summable).mul_left (‖A‖ ^ 2)
      refine hu.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
      have h1 : CircleSobolev.weight 0 n *
          ‖(A (CircleSobolev.single (n - κ) (u.coeff (n - κ)))).coeff n‖ ≤
          ‖A‖ * (CircleSobolev.weight 1 (n - κ) * ‖u.coeff (n - κ)‖) := by
        rw [CircleSobolev.weight_zero_left, one_mul]
        have hnc := CircleSobolev.norm_coeff_le
          (A (CircleSobolev.single (n - κ) (u.coeff (n - κ)))) n
        rw [neg_zero, CircleSobolev.weight_zero_left, one_mul] at hnc
        exact hnc.trans ((A.le_opNorm _).trans_eq (by rw [CircleSobolev.norm_single]))
      exact pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) h1 2⟩

/-- Extract the `κ`-th Fourier harmonic part `A^{[κ]} : Y →L[ℂ] X` of `A : Y →L[ℂ] X`,
shifting Fourier mode `j` to `j + κ` (`notazione`). -/
def fourierHarmonicPart (κ : ℤ) (A : YSpace →L[ℂ] XSpace) : YSpace →L[ℂ] XSpace :=
  LinearMap.mkContinuous
    { toFun := fourierHarmonicMem κ A
      map_add' := fun u v ↦ CircleSobolev.ext <| funext fun n ↦ by simp [fourierHarmonicMem]
      map_smul' := fun c u ↦ CircleSobolev.ext <| funext fun n ↦ by simp [fourierHarmonicMem] }
    ‖A‖ fun u ↦ by
      have hsq : ‖fourierHarmonicMem κ A u‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have hsum : HasSum
            (fun n : ℤ ↦ (‖A‖ * (CircleSobolev.weight 1 (n - κ) * ‖u.coeff (n - κ)‖)) ^ 2)
            (‖A‖ ^ 2 * ‖u‖ ^ 2) := by
          simpa [mul_pow] using ((Equiv.subRight κ).hasSum_iff.2
            (CircleSobolev.hasSum_sq_weight_mul_norm_coeff u)).mul_left (‖A‖ ^ 2)
        refine hasSum_le (fun n ↦ ?_)
          (CircleSobolev.hasSum_sq_weight_mul_norm_coeff (fourierHarmonicMem κ A u)) hsum
        have h1 : CircleSobolev.weight 0 n * ‖(fourierHarmonicMem κ A u).coeff n‖ ≤
            ‖A‖ * (CircleSobolev.weight 1 (n - κ) * ‖u.coeff (n - κ)‖) := by
          rw [CircleSobolev.weight_zero_left, one_mul]
          have hnc := CircleSobolev.norm_coeff_le
            (A (CircleSobolev.single (n - κ) (u.coeff (n - κ)))) n
          rw [neg_zero, CircleSobolev.weight_zero_left, one_mul] at hnc
          exact hnc.trans ((A.le_opNorm _).trans_eq (by rw [CircleSobolev.norm_single]))
        exact pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) h1 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        two_ne_zero).1 hsq

@[simp] theorem coeff_fourierHarmonicPart (κ : ℤ) (A : YSpace →L[ℂ] XSpace)
    (u : YSpace) (n : ℤ) :
    (fourierHarmonicPart κ A u).coeff n =
      (A (CircleSobolev.single (n - κ) (u.coeff (n - κ)))).coeff n := by
  rfl

@[simp] theorem fourierHarmonicPart_single (κ : ℤ) (A : YSpace →L[ℂ] XSpace)
    (j : ℤ) (v : E2) :
    fourierHarmonicPart κ A (CircleSobolev.single j v) =
      CircleSobolev.single (j + κ) ((A (CircleSobolev.single j v)).coeff (j + κ)) := by
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n = j + κ
  · subst hn; simp
  · have hnk : n - κ ≠ j := by omega
    simp [hn, hnk]

@[simp] theorem fourierHarmonicPart_zero (κ : ℤ) :
    fourierHarmonicPart κ (0 : YSpace →L[ℂ] XSpace) = 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

@[simp] theorem fourierHarmonicPart_add (κ : ℤ) (A B : YSpace →L[ℂ] XSpace) :
    fourierHarmonicPart κ (A + B) = fourierHarmonicPart κ A + fourierHarmonicPart κ B := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

@[simp] theorem fourierHarmonicPart_smul (κ : ℤ) (c : ℂ) (A : YSpace →L[ℂ] XSpace) :
    fourierHarmonicPart κ (c • A) = c • fourierHarmonicPart κ A := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

@[simp] theorem fourierHarmonicPart_neg (κ : ℤ) (A : YSpace →L[ℂ] XSpace) :
    fourierHarmonicPart κ (-A) = -fourierHarmonicPart κ A := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

/-- Predicate asserting that `A : Y →L[ℂ] X` shifts Fourier mode `j` exclusively to `j + κ`. -/
def IsModeShift (κ : ℤ) (A : YSpace →L[ℂ] XSpace) : Prop :=
  ∀ (j : ℤ) (v : E2) (n : ℤ), n ≠ j + κ → (A (CircleSobolev.single j v)).coeff n = 0

theorem isModeShift_def (κ : ℤ) (A : YSpace →L[ℂ] XSpace) :
    IsModeShift κ A ↔
      ∀ (j : ℤ) (v : E2) (n : ℤ), n ≠ j + κ → (A (CircleSobolev.single j v)).coeff n = 0 :=
  Iff.rfl

theorem isModeShift_fourierHarmonicPart (κ : ℤ) (A : YSpace →L[ℂ] XSpace) :
    IsModeShift κ (fourierHarmonicPart κ A) := fun j v n hn ↦ by
  simp [hn]

theorem IsModeShift.smul {κ : ℤ} {A : YSpace →L[ℂ] XSpace} (hA : IsModeShift κ A) (c : ℂ) :
    IsModeShift κ (c • A) := fun j v n hn ↦ by
  simp [hA j v n hn]

theorem IsModeShift.add {κ : ℤ} {A B : YSpace →L[ℂ] XSpace}
    (hA : IsModeShift κ A) (hB : IsModeShift κ B) :
    IsModeShift κ (A + B) := fun j v n hn ↦ by
  simp [hA j v n hn, hB j v n hn]

theorem IsModeShift.coeff_eq_zero {κ : ℤ} {A : YSpace →L[ℂ] XSpace} (hA : IsModeShift κ A)
    {j n : ℤ} (v : E2) (hn : n ≠ j + κ) : (A (CircleSobolev.single j v)).coeff n = 0 :=
  hA j v n hn

private theorem sesqForm_single (n m : ℤ) (x y : E2) :
    sesqForm (CircleSobolev.single n x) (inclYX (CircleSobolev.single m y)) =
      if n = m then x 0 * star (y 0) + x 1 * star (y 1) else 0 := by
  rw [sesqForm_eq_tsum, tsum_eq_single n]
  · by_cases h : n = m <;> simp [h]
  · intro k hk; simp [hk]

private theorem sesqForm_single_left (n m : ℤ) (x y : E2) :
    sesqForm (inclYX (CircleSobolev.single n x)) (CircleSobolev.single m y) =
      if n = m then x 0 * star (y 0) + x 1 * star (y 1) else 0 := by
  rw [sesqForm_eq_tsum, tsum_eq_single n]
  · by_cases h : n = m <;> simp [h]
  · intro k hk; simp [hk]

private theorem sesqForm_eq_of_single {F G : YSpace →L[ℂ] XSpace}
    (h : ∀ (j j' : ℤ) (x y : E2),
      sesqForm (F (CircleSobolev.single j x)) (inclYX (CircleSobolev.single j' y)) =
        sesqForm (inclYX (CircleSobolev.single j x)) (G (CircleSobolev.single j' y)))
    (u v : YSpace) : sesqForm (F u) (inclYX v) = sesqForm (inclYX u) (G v) := by
  have step1 (u' : YSpace) (j' : ℤ) (y : E2) :
      sesqForm (F u') (inclYX (CircleSobolev.single j' y)) =
        sesqForm (inclYX u') (G (CircleSobolev.single j' y)) := by
    let L1 : YSpace →L[ℂ] ℂ := (innerSL ℂ (inclYX (CircleSobolev.single j' y))).comp F
    let L2 : YSpace →L[ℂ] ℂ := (innerSL ℂ (G (CircleSobolev.single j' y))).comp inclYX
    have hL : L1 = L2 := CircleSobolev.continuousLinearMap_ext_single fun j x ↦ by
      simpa only [L1, L2, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← sesqForm_def]
        using h j j' x y
    simpa only [L1, L2, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← sesqForm_def]
      using congrArg (fun T : YSpace →L[ℂ] ℂ ↦ T u') hL
  let R1 : YSpace →L[ℂ] ℂ := (innerSL ℂ (F u)).comp inclYX
  let R2 : YSpace →L[ℂ] ℂ := (innerSL ℂ (inclYX u)).comp G
  have hR : R1 = R2 := CircleSobolev.continuousLinearMap_ext_single fun j' y ↦ by
    have hs := congrArg star (step1 u j' y)
    rw [← sesqForm_symm, ← sesqForm_symm] at hs
    simpa only [R1, R2, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← sesqForm_def]
      using hs
  have hval := congrArg (fun T : YSpace →L[ℂ] ℂ ↦ star (T v)) hR
  simpa only [R1, R2, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← sesqForm_def,
    sesqForm_symm (F u), sesqForm_symm (inclYX u), star_star] using hval

theorem sesqForm_fourierHarmonicPart {A A' : YSpace →L[ℂ] XSpace}
    (hA : ∀ u v : YSpace, sesqForm (A u) (inclYX v) = sesqForm (inclYX u) (A' v))
    (κ : ℤ) (u v : YSpace) :
    sesqForm (fourierHarmonicPart κ A u) (inclYX v) =
      sesqForm (inclYX u) (fourierHarmonicPart (-κ) A' v) := by
  refine sesqForm_eq_of_single (fun j j' x y ↦ ?_) u v
  rw [fourierHarmonicPart_single, fourierHarmonicPart_single, sesqForm_single,
    sesqForm_single_left]
  by_cases hjj' : j + κ = j'
  · subst hjj'
    have hjj'' : j = j + κ + -κ := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd hjj'' h]
    have h1 := hA (CircleSobolev.single j x) (CircleSobolev.single (j + κ) y)
    have hL : sesqForm (A (CircleSobolev.single j x))
        (inclYX (CircleSobolev.single (j + κ) y)) =
        (A (CircleSobolev.single j x)).coeff (j + κ) 0 * star (y 0) +
          (A (CircleSobolev.single j x)).coeff (j + κ) 1 * star (y 1) := by
      rw [sesqForm_eq_tsum, tsum_eq_single (j + κ)]
      · simp
      · intro k hk; simp [hk]
    have hR : sesqForm (inclYX (CircleSobolev.single j x))
        (A' (CircleSobolev.single (j + κ) y)) =
        x 0 * star ((A' (CircleSobolev.single (j + κ) y)).coeff j 0) +
          x 1 * star ((A' (CircleSobolev.single (j + κ) y)).coeff j 1) := by
      rw [sesqForm_eq_tsum, tsum_eq_single j]
      · simp
      · intro k hk; simp [hk]
    rw [← hjj'', ← hL, h1, hR]
  · have hjj'' : j ≠ j' + -κ := by omega
    simp [hjj', hjj'']

/-! ### 2. Operator jets `B_{i,n}` and harmonic components `B_{i,n}^{[κ]}` -/

/-- Pure operator coefficient `B_{i,n}` of `δ^i ε^n` in `B(μ̄_p + δ, ε)` (`Bsani`), without the
scalar factor `δ^i ε^n`. -/
def BJetOp (p i n : ℕ) : YSpace →L[ℂ] XSpace :=
  let i10 := CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)
  match i, n with
  | 0, 0 => B0 (muBar p)
  | 0, n + 1 =>
    blockMatOp
      ((mulOpCLM (by norm_num) (stokesA (n + 1))).comp i10)
      (-((mulOpCLM (by norm_num) (stokesP (n + 1))).comp (derivMuOp (muBar p))))
      ((derivMuOp (muBar p)).comp (mulOpCLM (by norm_num) (stokesP (n + 1))))
      0
  | 1, 0 => blockMatOp 0 (-(I • i10)) (I • i10) sgnPlusOp
  | 1, n + 1 =>
    blockMatOp
      0
      (-((I • (mulOpCLM (by norm_num) (stokesP (n + 1)))).comp i10))
      ((I • (mulOpCLM (by norm_num) (stokesP (n + 1)))).comp i10)
      0
  | _ + 2, _ => 0

theorem BJetOp_zero_zero (p : ℕ) : BJetOp p 0 0 = B0 (muBar p) := by rfl

theorem BJetOp_zero_succ (p n : ℕ) :
    BJetOp p 0 (n + 1) =
      blockMatOp
        ((mulOpCLM (by norm_num) (stokesA (n + 1))).comp
          (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)))
        (-((mulOpCLM (by norm_num) (stokesP (n + 1))).comp (derivMuOp (muBar p))))
        ((derivMuOp (muBar p)).comp (mulOpCLM (by norm_num) (stokesP (n + 1))))
        0 := by rfl

theorem BJetOp_one_zero (p : ℕ) :
    BJetOp p 1 0 =
      blockMatOp 0 (-(I • CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)))
        (I • CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)) sgnPlusOp := by rfl

theorem BJetOp_one_succ (p n : ℕ) :
    BJetOp p 1 (n + 1) =
      blockMatOp
        0
        (-((I • (mulOpCLM (by norm_num) (stokesP (n + 1)))).comp
          (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1))))
        ((I • (mulOpCLM (by norm_num) (stokesP (n + 1)))).comp
          (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)))
        0 := by rfl

theorem BJetOp_add_two (p i n : ℕ) : BJetOp p (i + 2) n = 0 := by rfl

/-- The `κ`-th Fourier harmonic operator `B_{i,n}^{[κ]}` (`calB1`, `paritymatters`), without the
scalar factor `δ^i ε^n`. -/
def BJetModeOp (p i n : ℕ) (κ : ℤ) : YSpace →L[ℂ] XSpace :=
  fourierHarmonicPart κ (BJetOp p i n)

theorem BJetModeOp_def (p i n : ℕ) (κ : ℤ) :
    BJetModeOp p i n κ = fourierHarmonicPart κ (BJetOp p i n) := by rfl

/-- The Taylor jet operator `B_{i,n}(δ, ε) = δ^i ε^n B_{i,n}` (`Bsani`). -/
def BJet (p i n : ℕ) (δ ε : ℝ) : YSpace →L[ℂ] XSpace :=
  ((δ ^ i * ε ^ n : ℝ) : ℂ) • BJetOp p i n

theorem BJet_def (p i n : ℕ) (δ ε : ℝ) :
    BJet p i n δ ε = ((δ ^ i * ε ^ n : ℝ) : ℂ) • BJetOp p i n := by rfl

/-- The `κ`-th Fourier harmonic jet `B_{i,n}^{[κ]}(δ, ε) = δ^i ε^n B_{i,n}^{[κ]}` (`calB1`,
repaired `paritymatters`). -/
def BJetMode (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) : YSpace →L[ℂ] XSpace :=
  ((δ ^ i * ε ^ n : ℝ) : ℂ) • BJetModeOp p i n κ

theorem BJetMode_def (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) :
    BJetMode p i n κ δ ε = ((δ ^ i * ε ^ n : ℝ) : ℂ) • BJetModeOp p i n κ := by rfl

theorem BJetMode_eq_fourierHarmonicPart (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) :
    BJetMode p i n κ δ ε = fourierHarmonicPart κ (BJet p i n δ ε) := by
  rw [BJetMode_def, BJetModeOp_def, BJet_def, fourierHarmonicPart_smul]

theorem isModeShift_BJetModeOp (p i n : ℕ) (κ : ℤ) : IsModeShift κ (BJetModeOp p i n κ) :=
  isModeShift_fourierHarmonicPart κ _

theorem isModeShift_BJetMode (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) :
    IsModeShift κ (BJetMode p i n κ δ ε) :=
  (isModeShift_BJetModeOp p i n κ).smul _

private theorem coeff_mulOpCLM_single {s : ℝ} (hs : |s| ≤ 1) (g : CircleSobolev 2 ℂ)
    (j m : ℤ) (c : ℂ) :
    (mulOpCLM hs g (CircleSobolev.single j c)).coeff m = g.coeff (m - j) * c := by
  rw [coeff_mulOpCLM, tsum_eq_single (m - j)]
  · simp
  · intro k hk; simp [show m - k ≠ j by omega]

private theorem compS_single (s : ℝ) (i : Fin 2) (j : ℤ) (v : E2) :
    compS s i (CircleSobolev.single j v) = CircleSobolev.single j (v i) :=
  CircleSobolev.ext <| funext fun n ↦ by by_cases h : n = j <;> simp [h]

private theorem derivMuOp_single (μ : ℂ) (j : ℤ) (c : ℂ) :
    derivMuOp μ (CircleSobolev.single j c) =
      CircleSobolev.single j (I * ((j : ℂ) + μ) * c) :=
  CircleSobolev.ext <| funext fun n ↦ by by_cases h : n = j <;> simp [h]

theorem coeff_stokesP (n : ℕ) (κ : ℤ) :
    (stokesP n).coeff κ =
      if κ ∈ Finset.Icc (-4 : ℤ) 4 then ((stokesPCoeff n κ / 2 : ℝ) : ℂ) else 0 := by
  rw [stokesP_def, CircleSobolev.coeff_sum]
  simp only [Finset.sum_apply, CircleSobolev.coeff_single, Pi.single_apply]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · rw [Finset.sum_eq_single κ (fun m _ hm ↦ by simp [Ne.symm hm]) (fun h ↦ absurd hκ h)]
    simp [hκ]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show κ ≠ m from fun h ↦ hκ (h ▸ hm)]]
    simp [hκ]

theorem coeff_stokesA (n : ℕ) (κ : ℤ) :
    (stokesA n).coeff κ =
      if κ ∈ Finset.Icc (-4 : ℤ) 4 then ((stokesACoeff n κ / 2 : ℝ) : ℂ) else 0 := by
  rw [stokesA_def, CircleSobolev.coeff_sum]
  simp only [Finset.sum_apply, CircleSobolev.coeff_single, Pi.single_apply]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · rw [Finset.sum_eq_single κ (fun m _ hm ↦ by simp [Ne.symm hm]) (fun h ↦ absurd hκ h)]
    simp [hκ]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show κ ≠ m from fun h ↦ hκ (h ▸ hm)]]
    simp [hκ]

theorem isRealEvenCoeff_stokesP (n : ℕ) : IsRealEvenCoeff (stokesP n) := by
  rw [isRealEvenCoeff_def]; intro κ; rw [coeff_stokesP, coeff_stokesP]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · have hneg : -κ ∈ Finset.Icc (-4 : ℤ) 4 := by simp only [Finset.mem_Icc] at hκ ⊢; omega
    simp [hκ, hneg, stokesPCoeff_neg]
  · have hneg : -κ ∉ Finset.Icc (-4 : ℤ) 4 := by simp only [Finset.mem_Icc] at hκ ⊢; omega
    simp [hκ, hneg]

theorem isRealEvenCoeff_stokesA (n : ℕ) : IsRealEvenCoeff (stokesA n) := by
  rw [isRealEvenCoeff_def]; intro κ; rw [coeff_stokesA, coeff_stokesA]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · have hneg : -κ ∈ Finset.Icc (-4 : ℤ) 4 := by simp only [Finset.mem_Icc] at hκ ⊢; omega
    simp [hκ, hneg, stokesACoeff_neg]
  · have hneg : -κ ∉ Finset.Icc (-4 : ℤ) 4 := by simp only [Finset.mem_Icc] at hκ ⊢; omega
    simp [hκ, hneg]

theorem BJetModeOp_one_zero_zero (p : ℕ) : BJetModeOp p 1 0 0 = BJetOp p 1 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_def, BJetOp_one_zero]

theorem BJetModeOp_one_zero_of_ne (p : ℕ) {κ : ℤ} (hκ : κ ≠ 0) : BJetModeOp p 1 0 κ = 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_def, BJetOp_one_zero, show n ≠ n - κ by omega]

theorem BJetModeOp_zero_zero_zero (p : ℕ) : BJetModeOp p 0 0 0 = B0 (muBar p) := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_def, BJetOp_zero_zero]

theorem BJetModeOp_zero_zero_of_ne (p : ℕ) {κ : ℤ} (hκ : κ ≠ 0) : BJetModeOp p 0 0 κ = 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_def, BJetOp_zero_zero, show n ≠ n - κ by omega]

theorem coeff_BJetOp_one_zero_zero (p : ℕ) (u : YSpace) (m : ℤ) :
    (BJetOp p 1 0 u).coeff m 0 = -I * u.coeff m 1 := by
  simp [BJetOp_one_zero]

theorem coeff_BJetOp_one_zero_one (p : ℕ) (u : YSpace) (m : ℤ) :
    (BJetOp p 1 0 u).coeff m 1 = I * u.coeff m 0 + (sgnPlus m : ℂ) * u.coeff m 1 := by
  simp [BJetOp_one_zero]

theorem BJetModeOp_zero_succ_coeff_zero (p n : ℕ) (κ : ℤ) (u : YSpace) (m : ℤ) :
    (BJetModeOp p 0 (n + 1) κ u).coeff m 0 =
      (stokesA (n + 1)).coeff κ * u.coeff (m - κ) 0 -
        (stokesP (n + 1)).coeff κ * (I * ((m - κ : ℂ) + (muBar p : ℂ)) * u.coeff (m - κ) 1) := by
  simp only [BJetModeOp_def, coeff_fourierHarmonicPart, BJetOp_zero_succ, coeff_blockMatOp_zero,
    ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, CircleSobolev.coeff_neg,
    Pi.neg_apply, compS_single, CircleSobolev.inclusion_single, derivMuOp_single,
    coeff_mulOpCLM_single]
  rw [show m - (m - κ) = κ by ring]; push_cast; ring

theorem BJetModeOp_zero_succ_coeff_one (p n : ℕ) (κ : ℤ) (u : YSpace) (m : ℤ) :
    (BJetModeOp p 0 (n + 1) κ u).coeff m 1 =
      I * ((m : ℂ) + (muBar p : ℂ)) * ((stokesP (n + 1)).coeff κ * u.coeff (m - κ) 0) := by
  simp only [BJetModeOp_def, coeff_fourierHarmonicPart, BJetOp_zero_succ, coeff_blockMatOp_one,
    ContinuousLinearMap.coe_comp, Function.comp_apply, compS_single, coeff_derivMuOp,
    coeff_mulOpCLM_single, zero_apply, CircleSobolev.coeff_zero, Pi.zero_apply, add_zero]
  rw [show m - (m - κ) = κ by ring]

theorem BJetModeOp_one_succ_coeff_zero (p n : ℕ) (κ : ℤ) (u : YSpace) (m : ℤ) :
    (BJetModeOp p 1 (n + 1) κ u).coeff m 0 =
      -I * ((stokesP (n + 1)).coeff κ * u.coeff (m - κ) 1) := by
  simp only [BJetModeOp_def, coeff_fourierHarmonicPart, BJetOp_one_succ, coeff_blockMatOp_zero,
    ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply, CircleSobolev.coeff_zero,
    Pi.zero_apply, neg_apply, smul_apply, CircleSobolev.coeff_neg, Pi.neg_apply,
    CircleSobolev.coeff_smul, Pi.smul_apply, compS_single, CircleSobolev.inclusion_single,
    coeff_mulOpCLM_single, zero_add, smul_eq_mul]
  rw [show m - (m - κ) = κ by ring]; ring

theorem BJetModeOp_one_succ_coeff_one (p n : ℕ) (κ : ℤ) (u : YSpace) (m : ℤ) :
    (BJetModeOp p 1 (n + 1) κ u).coeff m 1 =
      I * ((stokesP (n + 1)).coeff κ * u.coeff (m - κ) 0) := by
  simp only [BJetModeOp_def, coeff_fourierHarmonicPart, BJetOp_one_succ, coeff_blockMatOp_one,
    ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    CircleSobolev.coeff_smul, Pi.smul_apply, compS_single, CircleSobolev.inclusion_single,
    coeff_mulOpCLM_single, zero_apply, CircleSobolev.coeff_zero, Pi.zero_apply, add_zero,
    smul_eq_mul]
  rw [show m - (m - κ) = κ by ring]

theorem BJetModeOp_eq_zero_of_abs_gt_four (p i n : ℕ) {κ : ℤ} (hκ : 4 < |κ|) :
    BJetModeOp p i n κ = 0 := by
  have hne0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  have hnotin : κ ∉ Finset.Icc (-4 : ℤ) 4 := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le]
    rcases le_or_gt 0 κ with h | h <;>
      [rw [abs_of_nonneg h] at hκ; rw [abs_of_neg h] at hκ] <;> omega
  rcases i with _ | _ | i
  · rcases n with _ | n
    · exact BJetModeOp_zero_zero_of_ne p hne0
    · ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_ <;>
        simp [BJetModeOp_zero_succ_coeff_zero, BJetModeOp_zero_succ_coeff_one,
          coeff_stokesA, coeff_stokesP, hnotin]
  · rcases n with _ | n
    · exact BJetModeOp_one_zero_of_ne p hne0
    · ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_ <;>
        simp [BJetModeOp_one_succ_coeff_zero, BJetModeOp_one_succ_coeff_one,
          coeff_stokesP, hnotin]
  · ext u : 1; refine CircleSobolev.ext <| funext fun _ ↦ by simp [BJetModeOp_def, BJetOp_add_two]

theorem BJetModeOp_zero_succ_eq_zero_of_coeff_eq_zero (p n : ℕ) (κ : ℤ)
    (hp : stokesPCoeff (n + 1) κ = 0) (ha : stokesACoeff (n + 1) κ = 0) :
    BJetModeOp p 0 (n + 1) κ = 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_zero_succ_coeff_zero, BJetModeOp_zero_succ_coeff_one,
      coeff_stokesA, coeff_stokesP, hp, ha]

theorem BJetModeOp_one_succ_eq_zero_of_coeff_eq_zero (p n : ℕ) (κ : ℤ)
    (hp : stokesPCoeff (n + 1) κ = 0) :
    BJetModeOp p 1 (n + 1) κ = 0 := by
  ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_ <;>
    simp [BJetModeOp_one_succ_coeff_zero, BJetModeOp_one_succ_coeff_one, coeff_stokesP, hp]

private theorem E2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E2) (i : Fin 2) :
    (∑ κ ∈ s, f κ) i = ∑ κ ∈ s, f κ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem coeff_sum_CLM {ι : Type*} (s : Finset ι) (T : ι → YSpace →L[ℂ] XSpace)
    (u : YSpace) (m : ℤ) (i : Fin 2) :
    ((∑ κ ∈ s, T κ) u).coeff m i = ∑ κ ∈ s, (T κ u).coeff m i := by
  rw [sum_apply, CircleSobolev.coeff_sum, Finset.sum_apply, E2_sum_apply]

theorem sum_BJetModeOp_eq_BJetOp (p i n : ℕ) :
    ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, BJetModeOp p i n κ = BJetOp p i n := by
  have h0in : (0 : ℤ) ∈ Finset.Icc (-4 : ℤ) 4 := by simp
  have hconv (g : CircleSobolev 2 ℂ) (hg : ∀ k ∉ Finset.Icc (-4 : ℤ) 4, g.coeff k = 0)
      (s : ℝ) (hs : |s| ≤ 1) (a : CircleSobolev s ℂ) (m : ℤ) :
      (mulOpCLM hs g a).coeff m = ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, g.coeff κ * a.coeff (m - κ) := by
    rw [coeff_mulOpCLM, tsum_eq_sum fun κ hκ ↦ by simp [hg κ hκ]]
  have hPa (k : ℕ) : ∀ κ ∉ Finset.Icc (-4 : ℤ) 4, (stokesA k).coeff κ = 0 := fun κ hκ ↦ by
    simp [coeff_stokesA, hκ]
  have hPp (k : ℕ) : ∀ κ ∉ Finset.Icc (-4 : ℤ) 4, (stokesP k).coeff κ = 0 := fun κ hκ ↦ by
    simp [coeff_stokesP, hκ]
  rcases i with _ | _ | i
  · rcases n with _ | n
    · rw [Finset.sum_eq_single 0 (fun κ _ hκ ↦ BJetModeOp_zero_zero_of_ne p hκ)
        (fun h ↦ absurd h0in h)]
      exact BJetModeOp_zero_zero_zero p
    · ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_
      · rw [coeff_sum_CLM]
        simp only [BJetModeOp_zero_succ_coeff_zero, BJetOp_zero_succ, coeff_blockMatOp_zero,
          ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, CircleSobolev.coeff_neg,
          Pi.neg_apply]
        rw [hconv _ (hPa (n + 1)) 0 (by norm_num), hconv _ (hPp (n + 1)) 0 (by norm_num),
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun κ _ ↦ by simp [sub_eq_add_neg]
      · rw [coeff_sum_CLM]
        simp only [BJetModeOp_zero_succ_coeff_one, BJetOp_zero_succ, coeff_blockMatOp_one,
          ContinuousLinearMap.coe_comp, Function.comp_apply, coeff_derivMuOp,
          zero_apply, CircleSobolev.coeff_zero, Pi.zero_apply, add_zero]
        rw [hconv _ (hPp (n + 1)) 1 (by norm_num), Finset.mul_sum]
        exact Finset.sum_congr rfl fun κ _ ↦ by simp
  · rcases n with _ | n
    · rw [Finset.sum_eq_single 0 (fun κ _ hκ ↦ BJetModeOp_one_zero_of_ne p hκ)
        (fun h ↦ absurd h0in h)]
      exact BJetModeOp_one_zero_zero p
    · ext u : 1; refine CircleSobolev.ext <| funext fun m ↦ ext_E2 ?_ ?_
      · rw [coeff_sum_CLM]
        simp only [BJetModeOp_one_succ_coeff_zero, BJetOp_one_succ, coeff_blockMatOp_zero,
          ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply, CircleSobolev.coeff_zero,
          Pi.zero_apply, neg_apply, smul_apply, CircleSobolev.coeff_neg, Pi.neg_apply,
          CircleSobolev.coeff_smul, Pi.smul_apply, zero_add, smul_eq_mul]
        rw [hconv _ (hPp (n + 1)) 0 (by norm_num), Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun κ _ ↦ by simp
      · rw [coeff_sum_CLM]
        simp only [Nat.zero_add, BJetModeOp_one_succ_coeff_one, BJetOp_one_succ,
          coeff_blockMatOp_one, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
          CircleSobolev.coeff_smul, Pi.smul_apply, zero_apply, CircleSobolev.coeff_zero,
          Pi.zero_apply, add_zero, smul_eq_mul]
        rw [hconv _ (hPp (n + 1)) 0 (by norm_num), Finset.mul_sum]
        exact Finset.sum_congr rfl fun κ _ ↦ by simp
  · simp [BJetModeOp_def, BJetOp_add_two]

theorem sum_BJetMode_eq_BJet (p i n : ℕ) (δ ε : ℝ) :
    ∑ κ ∈ Finset.Icc (-4 : ℤ) 4, BJetMode p i n κ δ ε = BJet p i n δ ε := by
  simp only [BJetMode_def, BJet_def, ← Finset.smul_sum, sum_BJetModeOp_eq_BJetOp]

/-! ### 3. Adjoint symmetry of operator jets -/

private theorem star_realEven_coeff {g : CircleSobolev 2 ℂ} (hg : IsRealEvenCoeff g) (k : ℤ) :
    starRingEnd ℂ (g.coeff (-k)) = g.coeff k := by
  have hk := (isRealEvenCoeff_def g).1 hg k
  rw [hk.2, Complex.conj_eq_iff_im.2 hk.1]

theorem sesqForm_BJetOp (p i n : ℕ) (u v : YSpace) :
    sesqForm (BJetOp p i n u) (inclYX v) = sesqForm (inclYX u) (BJetOp p i n v) := by
  refine sesqForm_eq_of_single (fun j j' x y ↦ ?_) u v
  rcases i with _ | _ | i
  · rcases n with _ | n
    · rw [sesqForm_eq_tsum, sesqForm_eq_tsum]; refine tsum_congr fun k ↦ ?_
      by_cases hkj : k = j
      · subst hkj; by_cases hkj' : k = j' <;> simp [BJetOp_zero_zero, hkj']; ring
      · by_cases hkj' : k = j'
        · subst hkj'; simp [BJetOp_zero_zero, Ne.symm hkj]
        · simp [BJetOp_zero_zero, hkj, hkj']
    · have hAc := star_realEven_coeff (isRealEvenCoeff_stokesA (n + 1)) (j' - j)
      have hPc := star_realEven_coeff (isRealEvenCoeff_stokesP (n + 1)) (j' - j)
      rw [show -(j' - j) = j - j' by ring] at hAc hPc
      have hL : sesqForm (BJetOp p 0 (n + 1) (CircleSobolev.single j x))
          (inclYX (CircleSobolev.single j' y)) =
          ((stokesA (n + 1)).coeff (j' - j) * x 0 -
            (stokesP (n + 1)).coeff (j' - j) * (I * ((j : ℂ) + muBar p) * x 1)) * star (y 0) +
          (I * ((j' : ℂ) + muBar p) * ((stokesP (n + 1)).coeff (j' - j) * x 0)) * star (y 1) := by
        rw [sesqForm_eq_tsum, tsum_eq_single j']
        · simp only [BJetOp_zero_succ, coeff_blockMatOp_zero, coeff_blockMatOp_one,
            ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, CircleSobolev.coeff_neg,
            Pi.neg_apply, compS_single, CircleSobolev.inclusion_single, derivMuOp_single,
            coeff_mulOpCLM_single, coeff_derivMuOp, zero_apply, CircleSobolev.coeff_zero,
            Pi.zero_apply, add_zero, coeff_inclYX, CircleSobolev.coeff_single, Pi.single_apply,
            ↓reduceIte, sub_eq_add_neg]
        · intro k hk; simp [hk]
      have hR : sesqForm (inclYX (CircleSobolev.single j x))
          (BJetOp p 0 (n + 1) (CircleSobolev.single j' y)) =
          x 0 * star ((stokesA (n + 1)).coeff (j - j') * y 0 -
            (stokesP (n + 1)).coeff (j - j') * (I * ((j' : ℂ) + muBar p) * y 1)) +
          x 1 * star (I * ((j : ℂ) + muBar p) * ((stokesP (n + 1)).coeff (j - j') * y 0)) := by
        rw [sesqForm_eq_tsum, tsum_eq_single j]
        · simp only [BJetOp_zero_succ, coeff_blockMatOp_zero, coeff_blockMatOp_one,
            ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply, CircleSobolev.coeff_neg,
            Pi.neg_apply, compS_single, CircleSobolev.inclusion_single, derivMuOp_single,
            coeff_mulOpCLM_single, coeff_derivMuOp, zero_apply, CircleSobolev.coeff_zero,
            Pi.zero_apply, add_zero, coeff_inclYX, CircleSobolev.coeff_single, Pi.single_apply,
            ↓reduceIte, sub_eq_add_neg]
        · intro k hk; simp [hk]
      rw [hL, hR]
      simp only [Complex.star_def, map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_intCast, hAc, hPc]
      ring
  · rcases n with _ | n
    · rw [sesqForm_eq_tsum, sesqForm_eq_tsum]; refine tsum_congr fun k ↦ ?_
      by_cases hkj : k = j
      · subst hkj; by_cases hkj' : k = j' <;> simp [BJetOp_one_zero, hkj']; ring
      · by_cases hkj' : k = j'
        · subst hkj'; simp [BJetOp_one_zero, Ne.symm hkj]
        · simp [BJetOp_one_zero, hkj, hkj']
    · have hPc := star_realEven_coeff (isRealEvenCoeff_stokesP (n + 1)) (j' - j)
      rw [show -(j' - j) = j - j' by ring] at hPc
      have hL : sesqForm (BJetOp p 1 (n + 1) (CircleSobolev.single j x))
          (inclYX (CircleSobolev.single j' y)) =
          (-(I * ((stokesP (n + 1)).coeff (j' - j) * x 1))) * star (y 0) +
          (I * ((stokesP (n + 1)).coeff (j' - j) * x 0)) * star (y 1) := by
        rw [sesqForm_eq_tsum, tsum_eq_single j']
        · simp only [BJetOp_one_succ, coeff_blockMatOp_zero, coeff_blockMatOp_one,
            ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
            CircleSobolev.coeff_zero, Pi.zero_apply, neg_apply, smul_apply,
            CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
            compS_single, CircleSobolev.inclusion_single, coeff_mulOpCLM_single, coeff_inclYX,
            CircleSobolev.coeff_single, Pi.single_apply, ↓reduceIte, zero_add, add_zero,
            smul_eq_mul]
        · intro k hk; simp [hk]
      have hR : sesqForm (inclYX (CircleSobolev.single j x))
          (BJetOp p 1 (n + 1) (CircleSobolev.single j' y)) =
          x 0 * star (-(I * ((stokesP (n + 1)).coeff (j - j') * y 1))) +
          x 1 * star (I * ((stokesP (n + 1)).coeff (j - j') * y 0)) := by
        rw [sesqForm_eq_tsum, tsum_eq_single j]
        · simp only [BJetOp_one_succ, coeff_blockMatOp_zero, coeff_blockMatOp_one,
            ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply,
            CircleSobolev.coeff_zero, Pi.zero_apply, neg_apply, smul_apply,
            CircleSobolev.coeff_neg, Pi.neg_apply, CircleSobolev.coeff_smul, Pi.smul_apply,
            compS_single, CircleSobolev.inclusion_single, coeff_mulOpCLM_single, coeff_inclYX,
            CircleSobolev.coeff_single, Pi.single_apply, ↓reduceIte, zero_add, add_zero,
            smul_eq_mul]
        · intro k hk; simp [hk]
      rw [hL, hR]
      simp only [Complex.star_def, map_neg, map_mul, Complex.conj_I, hPc]
      ring
  · simp [BJetOp_add_two]

/-- Adjoint symmetry for harmonic jets `[B_{i,n}^{[κ]}]^* = B_{i,n}^{[-κ]}` (`Pellk*`). -/
theorem sesqForm_BJetModeOp (p i n : ℕ) (κ : ℤ) (u v : YSpace) :
    sesqForm (BJetModeOp p i n κ u) (inclYX v) =
      sesqForm (inclYX u) (BJetModeOp p i n (-κ) v) := by
  rw [BJetModeOp_def, BJetModeOp_def]
  exact sesqForm_fourierHarmonicPart (sesqForm_BJetOp p i n) κ u v

theorem sesqForm_BJetMode (p i n : ℕ) (κ : ℤ) (δ ε : ℝ) (u v : YSpace) :
    sesqForm (BJetMode p i n κ δ ε u) (inclYX v) =
      sesqForm (inclYX u) (BJetMode p i n (-κ) δ ε v) := by
  simp only [BJetMode_def, smul_apply, sesqForm_smul_left,
    sesqForm_smul_right, Complex.star_def, Complex.conj_ofReal, sesqForm_BJetModeOp]

/-! ### 4. Stokes harmonic support and even/odd Fourier parity (`cB evodd`) -/

/-- Vanishing of `p_n^{[κ]}` outside harmonics of the same parity as `n` or for `|κ| > n`
(`pklakl`, `cB evodd`). -/
theorem stokesPCoeff_eq_zero_of_parity (n : ℕ) (κ : ℤ)
    (h : ¬ (κ % 2 = (n : ℤ) % 2) ∨ (n : ℤ) < |κ|) :
    stokesPCoeff n κ = 0 := by
  rcases le_or_gt 0 κ with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [stokesPCoeff_def, abs_of_nonneg h0] <;>
      split_ifs <;> first | rfl | omega
  · rw [abs_of_neg h0] at h
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [stokesPCoeff_def, abs_of_neg h0] <;>
      split_ifs <;> first | rfl | omega

/-- Vanishing of `a_n^{[κ]}` outside harmonics of the same parity as `n` or for `|κ| > n`
(`pklakl`, `cB evodd`). -/
theorem stokesACoeff_eq_zero_of_parity (n : ℕ) (κ : ℤ)
    (h : ¬ (κ % 2 = (n : ℤ) % 2) ∨ (n : ℤ) < |κ|) :
    stokesACoeff n κ = 0 := by
  rcases le_or_gt 0 κ with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [stokesACoeff_def, abs_of_nonneg h0] <;>
      split_ifs <;> first | rfl | omega
  · rw [abs_of_neg h0] at h
    rcases n with _ | _ | _ | _ | _ | n <;> simp only [stokesACoeff_def, abs_of_neg h0] <;>
      split_ifs <;> first | rfl | omega

/-- Vanishing of `B_{i,n}^{[κ]}` when `κ ≢ n (mod 2)` or `|κ| > n` (repaired `paritymatters`). -/
theorem BJetModeOp_eq_zero_of_parity (p i n : ℕ) (κ : ℤ)
    (h : ¬ ((κ - (n : ℤ)) % 2 = 0) ∨ (n : ℤ) < |κ|) :
    BJetModeOp p i n κ = 0 := by
  have hpar : ¬ (κ % 2 = (n : ℤ) % 2) ∨ (n : ℤ) < |κ| := by
    rcases h with h | h
    · left; omega
    · right; exact h
  rcases n with _ | n
  · have hne : κ ≠ 0 := by
      rintro rfl
      rcases hpar with h1 | h2
      · exact h1 rfl
      · norm_num at h2
    rcases i with _ | _ | i
    · exact BJetModeOp_zero_zero_of_ne p hne
    · exact BJetModeOp_one_zero_of_ne p hne
    · simp [BJetModeOp_def, BJetOp_add_two]
  · have hp := stokesPCoeff_eq_zero_of_parity (n + 1) κ hpar
    have ha := stokesACoeff_eq_zero_of_parity (n + 1) κ hpar
    rcases i with _ | _ | i
    · exact BJetModeOp_zero_succ_eq_zero_of_coeff_eq_zero p n κ hp ha
    · exact BJetModeOp_one_succ_eq_zero_of_coeff_eq_zero p n κ hp
    · simp [BJetModeOp_def, BJetOp_add_two]

theorem BJetMode_eq_zero_of_parity (p i n : ℕ) (κ : ℤ) (δ ε : ℝ)
    (h : ¬ ((κ - (n : ℤ)) % 2 = 0) ∨ (n : ℤ) < |κ|) :
    BJetMode p i n κ δ ε = 0 := by
  rw [BJetMode_def, BJetModeOp_eq_zero_of_parity p i n κ h, smul_zero]

private theorem projOdd_eq_one_sub {s : ℝ} :
    (projOdd (s := s)) = 1 - projEven :=
  eq_sub_of_add_eq' projEven_add_projOdd

/-- Even-harmonic part `T^{[ev]}` of a bounded operator `T : H^s(𝕋, ℂ^2) →L[ℂ] H^t(𝕋, ℂ^2)`. -/
def evenHarmonicOp {s t : ℝ} (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    CircleSobolev s E2 →L[ℂ] CircleSobolev t E2 :=
  projEven.comp (T.comp projEven) + projOdd.comp (T.comp projOdd)

theorem evenHarmonicOp_def {s t : ℝ} (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    evenHarmonicOp T = projEven.comp (T.comp projEven) + projOdd.comp (T.comp projOdd) := by rfl

/-- Odd-harmonic part `T^{[odd]}` of a bounded operator `T : H^s(𝕋, ℂ^2) →L[ℂ] H^t(𝕋, ℂ^2)`. -/
def oddHarmonicOp {s t : ℝ} (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    CircleSobolev s E2 →L[ℂ] CircleSobolev t E2 :=
  projOdd.comp (T.comp projEven) + projEven.comp (T.comp projOdd)

theorem oddHarmonicOp_def {s t : ℝ} (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    oddHarmonicOp T = projOdd.comp (T.comp projEven) + projEven.comp (T.comp projOdd) := by rfl

theorem evenHarmonicOp_add_oddHarmonicOp {s t : ℝ}
    (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    evenHarmonicOp T + oddHarmonicOp T = T := by
  ext u : 1
  simp only [evenHarmonicOp_def, oddHarmonicOp_def, add_apply, ContinuousLinearMap.comp_apply,
    projOdd_eq_one_sub, sub_apply, one_apply_eq_self, map_sub]
  abel

/-- Fourier harmonic parity predicate (`cB evodd`, `P evodd`, `kB evodd`): `T` preserves
`projEven`/`projOdd` when `n` is even and swaps them when `n` is odd. -/
def HasFourierParity {s t : ℝ} (n : ℕ)
    (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) : Prop :=
  if Even n then T.comp projEven = projEven.comp T
  else T.comp projEven = projOdd.comp T

theorem hasFourierParity_def {s t : ℝ} (n : ℕ)
    (T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) :
    HasFourierParity n T ↔
      (if Even n then T.comp projEven = projEven.comp T
       else T.comp projEven = projOdd.comp T) :=
  Iff.rfl

theorem HasFourierParity.comp_projEven_of_even {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Even n) :
    T.comp projEven = projEven.comp T := by
  simpa [HasFourierParity, hn] using hT

theorem HasFourierParity.comp_projOdd_of_even {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Even n) :
    T.comp projOdd = projOdd.comp T := by
  have hev := hT.comp_projEven_of_even hn
  ext u : 1
  have h1 : T (projEven u) = projEven (T u) := by
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (· u) hev
  simp only [projOdd_eq_one_sub, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    map_sub, h1]

theorem HasFourierParity.comp_projEven_of_odd {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Odd n) :
    T.comp projEven = projOdd.comp T := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.2 hn
  simpa [HasFourierParity, hne] using hT

theorem HasFourierParity.comp_projOdd_of_odd {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Odd n) :
    T.comp projOdd = projEven.comp T := by
  have hod := hT.comp_projEven_of_odd hn
  ext u : 1
  have h1 : T (projEven u) = projOdd (T u) := by
    simpa only [ContinuousLinearMap.comp_apply] using congrArg (· u) hod
  simp only [projOdd_eq_one_sub, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self,
    map_sub] at h1 ⊢
  rw [h1, sub_sub_cancel]

theorem HasFourierParity.projEven_comp_comp_projEven_of_odd {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Odd n) :
    projEven.comp (T.comp projEven) = 0 := by
  rw [hT.comp_projEven_of_odd hn, ← ContinuousLinearMap.comp_assoc, projEven_comp_projOdd,
    ContinuousLinearMap.zero_comp]

theorem HasFourierParity.projOdd_comp_comp_projOdd_of_odd {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) (hn : Odd n) :
    projOdd.comp (T.comp projOdd) = 0 := by
  rw [hT.comp_projOdd_of_odd hn, ← ContinuousLinearMap.comp_assoc, projOdd_comp_projEven,
    ContinuousLinearMap.zero_comp]

theorem HasFourierParity.evenHarmonicOp_eq {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) :
    evenHarmonicOp T = if Even n then T else 0 := by
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    rw [evenHarmonicOp_def, hT.comp_projEven_of_even hn, hT.comp_projOdd_of_even hn,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, projEven_comp_projEven,
      projOdd_comp_projOdd, ← ContinuousLinearMap.add_comp, projEven_add_projOdd]
    ext u : 1; rfl
  · have hod : Odd n := Nat.not_even_iff_odd.1 hn
    simp only [hn, ↓reduceIte]
    rw [evenHarmonicOp_def, hT.projEven_comp_comp_projEven_of_odd hod,
      hT.projOdd_comp_comp_projOdd_of_odd hod, add_zero]

theorem HasFourierParity.oddHarmonicOp_eq {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) :
    oddHarmonicOp T = if Even n then 0 else T := by
  have hsum := evenHarmonicOp_add_oddHarmonicOp T
  rw [hT.evenHarmonicOp_eq] at hsum
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte] at hsum ⊢
    exact add_left_cancel (hsum.trans (add_zero T).symm)
  · simp only [hn, ↓reduceIte, zero_add] at hsum ⊢
    exact hsum

theorem HasFourierParity.zero {s t : ℝ} (n : ℕ) :
    HasFourierParity n (0 : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2) := by
  by_cases hn : Even n <;> simp [HasFourierParity, hn]

theorem HasFourierParity.add {s t : ℝ} {n : ℕ}
    {T₁ T₂ : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2}
    (h₁ : HasFourierParity n T₁) (h₂ : HasFourierParity n T₂) :
    HasFourierParity n (T₁ + T₂) := by
  by_cases hn : Even n
  · simp only [HasFourierParity, hn, ↓reduceIte] at h₁ h₂ ⊢
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h₁, h₂]
  · simp only [HasFourierParity, hn, ↓reduceIte] at h₁ h₂ ⊢
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h₁, h₂]

theorem HasFourierParity.smul {s t : ℝ} {n : ℕ} (c : ℂ)
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) :
    HasFourierParity n (c • T) := by
  by_cases hn : Even n
  · simp only [HasFourierParity, hn, ↓reduceIte] at hT ⊢
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT]
  · simp only [HasFourierParity, hn, ↓reduceIte] at hT ⊢
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hT]

theorem HasFourierParity.neg {s t : ℝ} {n : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2} (hT : HasFourierParity n T) :
    HasFourierParity n (-T) := by
  simpa using hT.smul (-1 : ℂ)

theorem HasFourierParity.sub {s t : ℝ} {n : ℕ}
    {T₁ T₂ : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2}
    (h₁ : HasFourierParity n T₁) (h₂ : HasFourierParity n T₂) :
    HasFourierParity n (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem HasFourierParity.sum {ι : Type*} {s t : ℝ} {n : ℕ} (S : Finset ι)
    {F : ι → CircleSobolev s E2 →L[ℂ] CircleSobolev t E2}
    (hF : ∀ x ∈ S, HasFourierParity n (F x)) :
    HasFourierParity n (∑ x ∈ S, F x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HasFourierParity.zero n
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

theorem HasFourierParity.comp {s t r : ℝ} {n₁ n₂ : ℕ}
    {T₁ : CircleSobolev t E2 →L[ℂ] CircleSobolev r E2}
    {T₂ : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2}
    (h₁ : HasFourierParity n₁ T₁) (h₂ : HasFourierParity n₂ T₂) :
    HasFourierParity (n₁ + n₂) (T₁.comp T₂) := by
  by_cases he₁ : Even n₁ <;> by_cases he₂ : Even n₂
  · have he12 : Even (n₁ + n₂) := he₁.add he₂
    simp only [HasFourierParity, he12, ↓reduceIte]
    rw [ContinuousLinearMap.comp_assoc, h₂.comp_projEven_of_even he₂,
      ← ContinuousLinearMap.comp_assoc, h₁.comp_projEven_of_even he₁,
      ContinuousLinearMap.comp_assoc]
  · have ho₂ : Odd n₂ := Nat.not_even_iff_odd.1 he₂
    have hne12 : ¬ Even (n₁ + n₂) := Nat.not_even_iff_odd.2 (he₁.add_odd ho₂)
    simp only [HasFourierParity, hne12, ↓reduceIte]
    rw [ContinuousLinearMap.comp_assoc, h₂.comp_projEven_of_odd ho₂,
      ← ContinuousLinearMap.comp_assoc, h₁.comp_projOdd_of_even he₁,
      ContinuousLinearMap.comp_assoc]
  · have ho₁ : Odd n₁ := Nat.not_even_iff_odd.1 he₁
    have hne12 : ¬ Even (n₁ + n₂) := Nat.not_even_iff_odd.2 (ho₁.add_even he₂)
    simp only [HasFourierParity, hne12, ↓reduceIte]
    rw [ContinuousLinearMap.comp_assoc, h₂.comp_projEven_of_even he₂,
      ← ContinuousLinearMap.comp_assoc, h₁.comp_projEven_of_odd ho₁,
      ContinuousLinearMap.comp_assoc]
  · have ho₁ : Odd n₁ := Nat.not_even_iff_odd.1 he₁
    have ho₂ : Odd n₂ := Nat.not_even_iff_odd.1 he₂
    have he12 : Even (n₁ + n₂) := ho₁.add_odd ho₂
    simp only [HasFourierParity, he12, ↓reduceIte]
    rw [ContinuousLinearMap.comp_assoc, h₂.comp_projEven_of_odd ho₂,
      ← ContinuousLinearMap.comp_assoc, h₁.comp_projOdd_of_odd ho₁,
      ContinuousLinearMap.comp_assoc]

theorem HasFourierParity.of_even_eq {s t : ℝ} {n₁ n₂ : ℕ}
    {T : CircleSobolev s E2 →L[ℂ] CircleSobolev t E2}
    (hT : HasFourierParity n₁ T) (hpar : (Even n₁ ↔ Even n₂)) :
    HasFourierParity n₂ T := by
  by_cases hn₂ : Even n₂
  · have hn₁ : Even n₁ := hpar.2 hn₂
    simpa [HasFourierParity, hn₁, hn₂] using hT
  · have hn₁ : ¬ Even n₁ := fun h ↦ hn₂ (hpar.1 h)
    simpa [HasFourierParity, hn₁, hn₂] using hT

private theorem projEven_X_adjoint :
    ContinuousLinearMap.adjoint (projEven : XSpace →L[ℂ] XSpace) = projEven := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simpa only [← sesqForm_def] using (sesqForm_projEven_left y x).symm

private theorem projOdd_X_adjoint :
    ContinuousLinearMap.adjoint (projOdd : XSpace →L[ℂ] XSpace) = projOdd := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp only [projOdd_eq_one_sub, sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right]
  congr 1
  simpa only [← sesqForm_def] using (sesqForm_projEven_left y x).symm

theorem HasFourierParity.adjoint {n : ℕ} {T : XSpace →L[ℂ] XSpace}
    (hT : HasFourierParity n T) :
    HasFourierParity n (ContinuousLinearMap.adjoint T) := by
  by_cases hn : Even n
  · simp only [HasFourierParity, hn, ↓reduceIte]
    have h1 := congrArg ContinuousLinearMap.adjoint (hT.comp_projEven_of_even hn)
    simpa only [ContinuousLinearMap.adjoint_comp, projEven_X_adjoint] using h1.symm
  · have hod : Odd n := Nat.not_even_iff_odd.1 hn
    simp only [HasFourierParity, hn, ↓reduceIte]
    have h1 := congrArg ContinuousLinearMap.adjoint (hT.comp_projOdd_of_odd hod)
    simpa only [ContinuousLinearMap.adjoint_comp, projEven_X_adjoint, projOdd_X_adjoint]
      using h1.symm

theorem hasFourierParity_inclYX : HasFourierParity 0 inclYX := by
  simp only [HasFourierParity, Even.zero, ↓reduceIte]
  ext u : 1; exact inclYX_projEven u

theorem hasFourierParity_cJX : HasFourierParity 0 cJX := by
  simp only [HasFourierParity, Even.zero, ↓reduceIte]
  ext f : 1; exact cJX_projEven f

theorem hasFourierParity_cJY : HasFourierParity 0 cJY := by
  simp only [HasFourierParity, Even.zero, ↓reduceIte]
  ext u : 1; exact cJY_projEven u

theorem hasFourierParity_one {s : ℝ} :
    HasFourierParity 0 (1 : CircleSobolev s E2 →L[ℂ] CircleSobolev s E2) := by
  simp only [HasFourierParity, Even.zero, ↓reduceIte]
  ext u : 1; rfl

private theorem projEven_single {s : ℝ} (j : ℤ) (v : E2) :
    projEven (CircleSobolev.single j v : CircleSobolev s E2) =
      if Even j then CircleSobolev.single j v else 0 := by
  refine CircleSobolev.ext <| funext fun m ↦ ?_
  by_cases hm : m = j
  · subst hm; by_cases hj : Even m <;> simp [hj]
  · by_cases hj : Even j <;> by_cases hme : Even m <;> simp [hm, hj, hme]

theorem IsModeShift.hasFourierParity {κ : ℤ} {n : ℕ} {A : YSpace →L[ℂ] XSpace}
    (hA : IsModeShift κ A) (hpar : κ % 2 = (n : ℤ) % 2) :
    HasFourierParity n A := by
  by_cases hn : Even n
  · have hκ : Even κ := by
      rcases hn with ⟨k, rfl⟩
      exact Int.even_iff.2 (by omega)
    simp only [HasFourierParity, hn, ↓reduceIte]
    refine CircleSobolev.continuousLinearMap_ext_single fun j v ↦ ?_
    refine CircleSobolev.ext <| funext fun m ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, projEven_single, coeff_projEven]
    by_cases hj : Even j
    · simp only [hj, ↓reduceIte]
      by_cases hm : m = j + κ
      · subst hm; simp [hj.add hκ]
      · simp [hA j v m hm]
    · simp only [hj, ↓reduceIte, map_zero, CircleSobolev.coeff_zero, Pi.zero_apply]
      by_cases hm : Even m
      · have hne : m ≠ j + κ := by
          rintro rfl
          rcases hκ with ⟨k, rfl⟩
          rcases hm with ⟨l, hl⟩
          exact hj ⟨l - k, by omega⟩
        simp [hm, hA j v m hne]
      · simp [hm]
  · have hod_n : Odd n := Nat.not_even_iff_odd.1 hn
    have hκ : ¬ Even κ := by
      rw [Int.even_iff]
      rcases hod_n with ⟨k, rfl⟩
      omega
    simp only [HasFourierParity, hn, ↓reduceIte]
    refine CircleSobolev.continuousLinearMap_ext_single fun j v ↦ ?_
    refine CircleSobolev.ext <| funext fun m ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, projEven_single, coeff_projOdd]
    by_cases hj : Even j
    · simp only [hj, ↓reduceIte]
      by_cases hm : m = j + κ
      · subst hm
        have hnot_m : ¬ Even (j + κ) := by
          intro hjk
          rcases hj with ⟨a, rfl⟩
          rcases hjk with ⟨b, hb⟩
          exact hκ ⟨b - a, by omega⟩
        simp [hnot_m]
      · simp [hA j v m hm]
    · simp only [hj, ↓reduceIte, map_zero, CircleSobolev.coeff_zero, Pi.zero_apply]
      by_cases hm : Even m
      · simp [hm]
      · have hne : m ≠ j + κ := by
          rintro rfl
          have hod_j : Odd j := Int.not_even_iff_odd.1 hj
          have hod_k : Odd κ := Int.not_even_iff_odd.1 hκ
          exact hm (hod_j.add_odd hod_k)
        simp [hm, hA j v m hne]

/-- Fourier harmonic parity (`cB evodd`) for `BJetOp p i n`. -/
theorem hasFourierParity_BJetOp (p i n : ℕ) : HasFourierParity n (BJetOp p i n) := by
  rw [← sum_BJetModeOp_eq_BJetOp p i n]
  refine HasFourierParity.sum _ fun κ _ ↦ ?_
  by_cases hpar : κ % 2 = (n : ℤ) % 2
  · exact (isModeShift_BJetModeOp p i n κ).hasFourierParity hpar
  · rw [BJetModeOp_eq_zero_of_parity p i n κ (Or.inl (by omega))]
    exact HasFourierParity.zero n

theorem hasFourierParity_BJet (p i n : ℕ) (δ ε : ℝ) : HasFourierParity n (BJet p i n δ ε) :=
  (hasFourierParity_BJetOp p i n).smul _

theorem BJetOp_comp_projEven_of_even (p i : ℕ) {n : ℕ} (hn : Even n) :
    (BJetOp p i n).comp projEven = projEven.comp (BJetOp p i n) :=
  (hasFourierParity_BJetOp p i n).comp_projEven_of_even hn

theorem BJetOp_comp_projOdd_of_even (p i : ℕ) {n : ℕ} (hn : Even n) :
    (BJetOp p i n).comp projOdd = projOdd.comp (BJetOp p i n) :=
  (hasFourierParity_BJetOp p i n).comp_projOdd_of_even hn

theorem BJetOp_comp_projEven_of_odd (p i : ℕ) {n : ℕ} (hn : Odd n) :
    (BJetOp p i n).comp projEven = projOdd.comp (BJetOp p i n) :=
  (hasFourierParity_BJetOp p i n).comp_projEven_of_odd hn

theorem BJetOp_comp_projOdd_of_odd (p i : ℕ) {n : ℕ} (hn : Odd n) :
    (BJetOp p i n).comp projOdd = projEven.comp (BJetOp p i n) :=
  (hasFourierParity_BJetOp p i n).comp_projOdd_of_odd hn

theorem projEven_comp_BJetOp_comp_projEven_of_odd (p i : ℕ) {n : ℕ} (hn : Odd n) :
    projEven.comp ((BJetOp p i n).comp projEven) = 0 :=
  (hasFourierParity_BJetOp p i n).projEven_comp_comp_projEven_of_odd hn

theorem projOdd_comp_BJetOp_comp_projOdd_of_odd (p i : ℕ) {n : ℕ} (hn : Odd n) :
    projOdd.comp ((BJetOp p i n).comp projOdd) = 0 :=
  (hasFourierParity_BJetOp p i n).projOdd_comp_comp_projOdd_of_odd hn

/-- Even-harmonic part of `B_{i,n}` (`cB evodd`). -/
theorem evenHarmonicOp_BJetOp (p i n : ℕ) :
    evenHarmonicOp (BJetOp p i n) = if Even n then BJetOp p i n else 0 :=
  (hasFourierParity_BJetOp p i n).evenHarmonicOp_eq

/-- Odd-harmonic part of `B_{i,n}` (`cB evodd`). -/
theorem oddHarmonicOp_BJetOp (p i n : ℕ) :
    oddHarmonicOp (BJetOp p i n) = if Even n then 0 else BJetOp p i n :=
  (hasFourierParity_BJetOp p i n).oddHarmonicOp_eq

theorem coeff_stokesP_of_le_four {n : ℕ} (hn : n ≤ 4) (κ : ℤ) :
    (stokesP n).coeff κ = ((stokesPCoeff n κ / 2 : ℝ) : ℂ) := by
  rw [coeff_stokesP]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · simp [hκ]
  · have habs : 4 < |κ| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hκ
      rcases le_or_gt 0 κ with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    have hp0 : stokesPCoeff n κ = 0 :=
      stokesPCoeff_eq_zero_of_parity n κ (Or.inr (by omega))
    simp [hκ, hp0]

theorem coeff_stokesA_of_le_four {n : ℕ} (hn : n ≤ 4) (κ : ℤ) :
    (stokesA n).coeff κ = ((stokesACoeff n κ / 2 : ℝ) : ℂ) := by
  rw [coeff_stokesA]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · simp [hκ]
  · have habs : 4 < |κ| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hκ
      rcases le_or_gt 0 κ with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    have ha0 : stokesACoeff n κ = 0 :=
      stokesACoeff_eq_zero_of_parity n κ (Or.inr (by omega))
    simp [hκ, ha0]

/-- Homogeneous degree-`k` jet `\mathcal{B}_k(\delta, \varepsilon) = \sum_{i+n=k}
\mathcal{B}_{i,n}(\delta, \varepsilon)` (`Bsani`). -/
def BDegOp (p k : ℕ) (δ ε : ℝ) : YSpace →L[ℂ] XSpace :=
  ∑ ij ∈ Finset.antidiagonal k, BJet p ij.1 ij.2 δ ε

theorem BDegOp_def (p k : ℕ) (δ ε : ℝ) :
    BDegOp p k δ ε = ∑ ij ∈ Finset.antidiagonal k, BJet p ij.1 ij.2 δ ε := by rfl

theorem BDegOp_zero (p : ℕ) (δ ε : ℝ) : BDegOp p 0 δ ε = B0 (muBar p) := by
  have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [BDegOp_def, hS, Finset.sum_singleton, BJet_def, BJetOp_zero_zero]; simp

theorem BDegOp_one (p : ℕ) (δ ε : ℝ) :
    BDegOp p 1 δ ε = BJet p 0 1 δ ε + BJet p 1 0 δ ε := by
  have hS : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [BDegOp_def, hS, Finset.sum_pair (by decide)]

theorem BDegOp_two (p : ℕ) (δ ε : ℝ) :
    BDegOp p 2 δ ε = BJet p 0 2 δ ε + BJet p 1 1 δ ε := by
  have hS : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [BDegOp_def, hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [BJet_def, BJetOp_add_two]

theorem BDegOp_three (p : ℕ) (δ ε : ℝ) :
    BDegOp p 3 δ ε = BJet p 0 3 δ ε + BJet p 1 2 δ ε := by
  have hS : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [BDegOp_def, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp [BJet_def, BJetOp_add_two]

theorem BDegOp_four (p : ℕ) (δ ε : ℝ) :
    BDegOp p 4 δ ε = BJet p 0 4 δ ε + BJet p 1 3 δ ε := by
  have hS : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [BDegOp_def, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [BJet_def, BJetOp_add_two]

private def fourierHarmonicMemXY (κ : ℤ) (T : XSpace →L[ℂ] YSpace) (f : XSpace) : YSpace :=
  ⟨fun n ↦ (T (CircleSobolev.single (n - κ) (f.coeff (n - κ)))).coeff n,
    (CircleSobolev.memℓp_weight_smul_iff _).2 <| by
      have hf : Summable fun n : ℤ ↦
          (‖T‖ * (CircleSobolev.weight 0 (n - κ) * ‖f.coeff (n - κ)‖)) ^ 2 := by
        simpa [mul_pow] using ((Equiv.subRight κ).summable_iff.2
          (CircleSobolev.hasSum_sq_weight_mul_norm_coeff f).summable).mul_left (‖T‖ ^ 2)
      refine hf.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
      have h1 : CircleSobolev.weight 1 n *
          ‖(T (CircleSobolev.single (n - κ) (f.coeff (n - κ)))).coeff n‖ ≤
          ‖T‖ * (CircleSobolev.weight 0 (n - κ) * ‖f.coeff (n - κ)‖) := by
        have hnc := mul_le_mul_of_nonneg_left
          (CircleSobolev.norm_coeff_le
            (T (CircleSobolev.single (n - κ) (f.coeff (n - κ)))) n)
          (CircleSobolev.weight_nonneg 1 n)
        rw [← mul_assoc, CircleSobolev.weight_mul_weight_neg 1 n, one_mul] at hnc
        exact hnc.trans ((T.le_opNorm _).trans_eq (by rw [CircleSobolev.norm_single]))
      exact pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) h1 2⟩

/-- Extract the `\kappa`-th Fourier harmonic part `T^{[\kappa]} : X →L[ℂ] Y` of `T : X →L[ℂ] Y`
(`notazione`). -/
def fourierHarmonicPartXY (κ : ℤ) (T : XSpace →L[ℂ] YSpace) : XSpace →L[ℂ] YSpace :=
  LinearMap.mkContinuous
    { toFun := fourierHarmonicMemXY κ T
      map_add' := fun f g ↦ CircleSobolev.ext <| funext fun n ↦ by simp [fourierHarmonicMemXY]
      map_smul' := fun c f ↦ CircleSobolev.ext <| funext fun n ↦ by simp [fourierHarmonicMemXY] }
    ‖T‖ fun f ↦ by
      have hsq : ‖fourierHarmonicMemXY κ T f‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        rw [mul_pow]
        have hsum : HasSum
            (fun n : ℤ ↦ (‖T‖ * (CircleSobolev.weight 0 (n - κ) * ‖f.coeff (n - κ)‖)) ^ 2)
            (‖T‖ ^ 2 * ‖f‖ ^ 2) := by
          simpa [mul_pow] using ((Equiv.subRight κ).hasSum_iff.2
            (CircleSobolev.hasSum_sq_weight_mul_norm_coeff f)).mul_left (‖T‖ ^ 2)
        refine hasSum_le (fun n ↦ ?_)
          (CircleSobolev.hasSum_sq_weight_mul_norm_coeff (fourierHarmonicMemXY κ T f)) hsum
        have h1 : CircleSobolev.weight 1 n * ‖(fourierHarmonicMemXY κ T f).coeff n‖ ≤
            ‖T‖ * (CircleSobolev.weight 0 (n - κ) * ‖f.coeff (n - κ)‖) := by
          have hnc := mul_le_mul_of_nonneg_left
            (CircleSobolev.norm_coeff_le
              (T (CircleSobolev.single (n - κ) (f.coeff (n - κ)))) n)
            (CircleSobolev.weight_nonneg 1 n)
          rw [← mul_assoc, CircleSobolev.weight_mul_weight_neg 1 n, one_mul] at hnc
          exact hnc.trans ((T.le_opNorm _).trans_eq (by rw [CircleSobolev.norm_single]))
        exact pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) h1 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        two_ne_zero).1 hsq

@[simp] theorem coeff_fourierHarmonicPartXY (κ : ℤ) (T : XSpace →L[ℂ] YSpace)
    (f : XSpace) (n : ℤ) :
    (fourierHarmonicPartXY κ T f).coeff n =
      (T (CircleSobolev.single (n - κ) (f.coeff (n - κ)))).coeff n := by
  rfl

@[simp] theorem fourierHarmonicPartXY_single (κ : ℤ) (T : XSpace →L[ℂ] YSpace)
    (j : ℤ) (v : E2) :
    fourierHarmonicPartXY κ T (CircleSobolev.single j v) =
      CircleSobolev.single (j + κ) ((T (CircleSobolev.single j v)).coeff (j + κ)) := by
  refine CircleSobolev.ext <| funext fun n ↦ ?_
  by_cases hn : n = j + κ
  · subst hn; simp
  · have hnk : n - κ ≠ j := by omega
    simp [hn, hnk]

@[simp] theorem fourierHarmonicPartXY_zero (κ : ℤ) :
    fourierHarmonicPartXY κ (0 : XSpace →L[ℂ] YSpace) = 0 := by
  ext f : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

@[simp] theorem fourierHarmonicPartXY_add (κ : ℤ) (T₁ T₂ : XSpace →L[ℂ] YSpace) :
    fourierHarmonicPartXY κ (T₁ + T₂) =
      fourierHarmonicPartXY κ T₁ + fourierHarmonicPartXY κ T₂ := by
  ext f : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

@[simp] theorem fourierHarmonicPartXY_smul (κ : ℤ) (c : ℂ) (T : XSpace →L[ℂ] YSpace) :
    fourierHarmonicPartXY κ (c • T) = c • fourierHarmonicPartXY κ T := by
  ext f : 1; refine CircleSobolev.ext <| funext fun n ↦ by simp

theorem fourierHarmonicPartXY_sum {ι : Type*} (κ : ℤ) (S : Finset ι)
    (G : ι → XSpace →L[ℂ] YSpace) :
    fourierHarmonicPartXY κ (∑ m ∈ S, G m) = ∑ m ∈ S, fourierHarmonicPartXY κ (G m) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, fourierHarmonicPartXY_add, ih, Finset.sum_insert ha]

/-- Bivariate Cauchy composition sum `\sum_{i₁+i₂=i, n₁+n₂=n, i₁+n₁=d₁} F_{i₁,n₁} \circ
G_{i₂,n₂}`. -/
def bivCompSum {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (d₁ : ℕ) (F : ℕ → ℕ → (E₂ →L[ℂ] E₃)) (G : ℕ → ℕ → (E₁ →L[ℂ] E₂)) (i n : ℕ) :
    E₁ →L[ℂ] E₃ :=
  ∑ pq ∈ (Finset.antidiagonal i ×ˢ Finset.antidiagonal n).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = d₁),
    (F pq.1.1 pq.2.1).comp (G pq.1.2 pq.2.2)

theorem bivCompSum_def {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (d₁ : ℕ) (F : ℕ → ℕ → (E₂ →L[ℂ] E₃)) (G : ℕ → ℕ → (E₁ →L[ℂ] E₂)) (i n : ℕ) :
    bivCompSum d₁ F G i n =
      ∑ pq ∈ (Finset.antidiagonal i ×ˢ Finset.antidiagonal n).filter
          (fun pq ↦ pq.1.1 + pq.2.1 = d₁),
        (F pq.1.1 pq.2.1).comp (G pq.1.2 pq.2.2) := by rfl

theorem clm_sum_comp {ι E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (S : Finset ι) (F : ι → (E₂ →L[ℂ] E₃)) (G : E₁ →L[ℂ] E₂) :
    (∑ x ∈ S, F x).comp G = ∑ x ∈ S, (F x).comp G := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.add_comp, ih, Finset.sum_insert ha]

theorem clm_comp_sum {ι E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (F : E₂ →L[ℂ] E₃) (S : Finset ι) (G : ι → (E₁ →L[ℂ] E₂)) :
    F.comp (∑ x ∈ S, G x) = ∑ x ∈ S, F.comp (G x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih, Finset.sum_insert ha]

theorem sum_antidiagonal_bivCompSum {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (d₁ d₂ : ℕ) (F : ℕ → ℕ → (E₂ →L[ℂ] E₃)) (G : ℕ → ℕ → (E₁ →L[ℂ] E₂)) (δ ε : ℝ) :
    ∑ ij ∈ Finset.antidiagonal (d₁ + d₂),
        ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • bivCompSum d₁ F G ij.1 ij.2 =
      (∑ ij₁ ∈ Finset.antidiagonal d₁,
          ((δ ^ ij₁.1 * ε ^ ij₁.2 : ℝ) : ℂ) • F ij₁.1 ij₁.2).comp
        (∑ ij₂ ∈ Finset.antidiagonal d₂,
          ((δ ^ ij₂.1 * ε ^ ij₂.2 : ℝ) : ℂ) • G ij₂.1 ij₂.2) := by
  simp only [bivCompSum, Finset.smul_sum]
  have hsig := Finset.sum_sigma' (Finset.antidiagonal (d₁ + d₂))
    (fun ij ↦ (Finset.antidiagonal ij.1 ×ˢ Finset.antidiagonal ij.2).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = d₁))
    (fun ij pq ↦ ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) •
      ((F pq.1.1 pq.2.1).comp (G pq.1.2 pq.2.2)))
  rw [hsig, clm_sum_comp]
  simp only [clm_comp_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun ab _ ↦ ⟨(ab.1.1 + ab.2.1, ab.1.2 + ab.2.2), ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))⟩)
    (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun ab _ ↦ ?_)
  · rcases ab with ⟨⟨i₁, n₁⟩, ⟨i₂, n₂⟩⟩
    simp at hab ⊢; omega
  · rcases ab₁ with ⟨⟨i₁, n₁⟩, ⟨i₂, n₂⟩⟩
    rcases ab₂ with ⟨⟨i₁', n₁'⟩, ⟨i₂', n₂'⟩⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · rcases x with ⟨⟨i, n⟩, ⟨⟨i₁, i₂⟩, ⟨n₁, n₂⟩⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_product] at hx
    rcases hx with ⟨hin, ⟨⟨rfl, rfl⟩, hd₁⟩⟩
    refine ⟨((i₁, n₁), (i₂, n₂)), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_antidiagonal]
    exact ⟨hd₁, by omega⟩
  · simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, pow_add]
    congr 1; push_cast; ring

theorem hasFourierParity_bivCompSum {s₁ s₂ s₃ : ℝ} (d₁ : ℕ)
    {F : ℕ → ℕ → (CircleSobolev s₂ E2 →L[ℂ] CircleSobolev s₃ E2)}
    {G : ℕ → ℕ → (CircleSobolev s₁ E2 →L[ℂ] CircleSobolev s₂ E2)}
    (hF : ∀ a b, HasFourierParity b (F a b))
    (hG : ∀ a b, HasFourierParity b (G a b)) (i n : ℕ) :
    HasFourierParity n (bivCompSum d₁ F G i n) := by
  refine HasFourierParity.sum _ fun pq hpq ↦ ?_
  have hn : pq.2.1 + pq.2.2 = n :=
    Finset.mem_antidiagonal.1 (Finset.mem_product.1 (Finset.mem_filter.1 hpq).1).2
  simpa only [hn] using (hF pq.1.1 pq.2.1).comp (hG pq.1.2 pq.2.2)

end Papers.arxiv_2401_14689

end
