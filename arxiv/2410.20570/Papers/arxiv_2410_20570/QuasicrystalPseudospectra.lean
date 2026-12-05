module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20570.QuasicrystalBenchmarks
public import Papers.arxiv_2410_20570.StructuredPseudospectra

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex and Structured Pseudospectra of $9 \times 9$ Quasicrystal Evolution Matrices

Rigorous complex $\varepsilon$-pseudospectrum bounds and structured $\varepsilon$-pseudospectrum
instability analyses for icosahedral Al-Pd-Mn quasicrystals (`arXiv:2410.20570v1`,
`MB_DLP_PMM.tex`, Section 7 and Abstract/Section 8), under standard Lean axioms:

- Exact $3 \times 3$ adjugate formulas for `quasicrystalModeBlock` yielding elementary Frobenius
  exclusion and column-vector inclusion criteria for `Matrix.pseudospectrum`.
- **Errata Note 6** (`MB_DLP_PMM.tex` line 991): at $\chi = 0.1\ \mathrm{GPa}$, $\phi = 19$,
  $\sigma_{10^{-6}}(A)$ actually crosses into the open right half-plane (witnessed near
  $10^{-3} + i\sqrt{215 \cdot 10^9 / 5100}$), whereas for $\varepsilon \le 10^{-8}$ (including
  IEEE-754 double precision) $\sigma_\varepsilon(A)$ stays strictly inside $\{\Re z < 0\}$; in
  the complete regime $\chi = 1.5\ \mathrm{GPa}$, $k_0 = 10^{-3}\ \mathrm{GPa/m^2}$,
  $\phi = 17$ (line 1092), $\sigma_\varepsilon(A) \subseteq \{\Re z < 0\}$ holds for all
  $\varepsilon \le 10^{-5}$.
- Exact pure-$E_3$ structured destabilization threshold, its strict monotonicity in $k_0$ and
  $\chi \ge 0$, and the headline $5\%$-$\chi$ structured instability results while $A$ remains
  Hurwitz stable (`§§7.3–7.4`, lines 1001, 1043, 1166, 1178–1201, and Errata Note 7).

## Main declarations

- `Papers.arxiv_2410_20570.quasicrystalModeBlock_not_mem_pseudospectrum`,
  `quasicrystalModeBlock_mem_pseudospectrum_of_col0`: $3 \times 3$ modal resolvent bounds.
- `Papers.arxiv_2410_20570.alPdMn_chi01_phi19_complexPseudospectrum_eps_1e6_crosses`:
  Errata Note 6 disproof at $\varepsilon = 10^{-6}$.
- `Papers.arxiv_2410_20570.alPdMn_chi01_phi19_complexPseudospectrum_leftHalfPlane_of_le_1e8`,
  `alPdMn_chi15_k0001_phi17_complexPseudospectrum_leftHalfPlane`: machine-precision complex
  pseudospectral stability in Sections 7.3–7.4.
- `Papers.arxiv_2410_20570.pureE3CriticalThreshold`,
  `alPdMn_pureE3_structured_instability`, `alPdMn_pureE3_stability_threshold_iff`: exact
  pure-$E_3$ destabilization threshold and monotonicity in $k_0$ and $\chi$.
- In `Papers.arxiv_2410_20570`,
  `alPdMn_dissipative_5pct_structured_instability_while_spectrally_stable`:
  headline dissipative $5\%$-$\chi$ structured instability (`§7.3`).
- In `Papers.arxiv_2410_20570`,
  `alPdMn_complete_5pct_structured_instability_while_spectrally_stable` and
  `alPdMn_literal_structuredPseudospectrum_instability_at_chi01`: complete $5\%$-$\chi$ structured
  instability (`§7.4`) and Errata Note 7.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v1`), Sections 7.3–7.4 (lines 983–1201, Figures 1–8) and
  `README.md#formalization-notes` Notes 6–7.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Matrix Polynomial Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Part 1: Exact $3 \times 3$ Modal Adjugate and Resolvent Bounds -/

private def modeBlockAdj (c₁ c₂ c₃ rho ς : ℝ) (z : ℂ) : Mat3C :=
  ![ ![z * (z - (c₃ : ℂ)), z - (c₃ : ℂ), ((c₂ / rho : ℝ) : ℂ)],
     ![(c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ),
       z * (z - (c₃ : ℂ)), ((c₂ / rho : ℝ) : ℂ) * z],
     ![((c₂ / ς : ℝ) : ℂ) * z, ((c₂ / ς : ℝ) : ℂ), z ^ 2 - (c₁ : ℂ)] ]

private lemma sub_modeBlock_mul_modeBlockAdj (c₁ c₂ c₃ rho ς : ℝ) (z : ℂ) :
    (z • (1 : Mat3C) - (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex) *
        modeBlockAdj c₁ c₂ c₃ rho ς z =
      Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly • (1 : Mat3C) := by
  rw [charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [modeBlockAdj] <;> ring

private lemma modeBlockAdj_mul_sub_modeBlock (c₁ c₂ c₃ rho ς : ℝ) (z : ℂ) :
    modeBlockAdj c₁ c₂ c₃ rho ς z *
        (z • (1 : Mat3C) - (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex) =
      Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly • (1 : Mat3C) := by
  rw [charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [modeBlockAdj] <;> ring

private lemma norm_sq_toEuclideanLin_le_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (w : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin w‖ ^ 2 ≤ (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow (i : ι) : ‖(A.toEuclideanLin w).ofLp i‖ ^ 2 ≤
      (∑ j : ι, ‖A i j‖ ^ 2) * ∑ j : ι, ‖w.ofLp j‖ ^ 2 := by
    have hact : (A.toEuclideanLin w).ofLp i = ∑ j : ι, A i j * w.ofLp j := by
      change (A *ᵥ w.ofLp) i = _
      simp [mulVec, dotProduct]
    rw [hact]
    have htri : ‖∑ j : ι, A i j * w.ofLp j‖ ≤ ∑ j : ι, ‖A i j‖ * ‖w.ofLp j‖ := by
      simpa [norm_mul] using norm_sum_le (Finset.univ : Finset ι) fun j ↦ A i j * w.ofLp j
    have hsq : ‖∑ j : ι, A i j * w.ofLp j‖ ^ 2 ≤ (∑ j : ι, ‖A i j‖ * ‖w.ofLp j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖w.ofLp j‖))
  calc ∑ i : ι, ‖(A.toEuclideanLin w).ofLp i‖ ^ 2
      ≤ ∑ i : ι, (∑ j : ι, ‖A i j‖ ^ 2) * ∑ j : ι, ‖w.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) * ∑ j : ι, ‖w.ofLp j‖ ^ 2 := by rw [← Finset.sum_mul]

private lemma not_mem_pseudospectrum_modeBlock_of_adj {c₁ c₂ c₃ rho ς ε : ℝ} (hε : 0 < ε)
    (z : ℂ)
    (hp : Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly ≠ 0)
    (hbound : ε ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ‖modeBlockAdj c₁ c₂ c₃ rho ς z i j‖ ^ 2) ≤
      ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly‖ ^ 2) :
    z ∉ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.pseudospectrum ε := by
  set M := quasicrystalModeBlock c₁ c₂ c₃ rho ς
  set adj := modeBlockAdj c₁ c₂ c₃ rho ς z
  set p := Polynomial.aeval z M.charpoly
  intro hz
  obtain ⟨v, hv1, hvlt⟩ := ((mem_pseudospectrum_tfae M.toComplex hε z).out 1 4).mp hz
  set w : Vec3C := (z • (1 : Mat3C) - M.toComplex).toEuclideanLin v
  have hadj_w : adj.toEuclideanLin w = p • v := by
    apply WithLp.ofLp_injective 2
    change adj *ᵥ ((z • (1 : Mat3C) - M.toComplex) *ᵥ v.ofLp) = (p • v).ofLp
    rw [mulVec_mulVec, modeBlockAdj_mul_sub_modeBlock, smul_mulVec, one_mulVec]
    rfl
  have hp_sq : ‖p‖ ^ 2 = ‖adj.toEuclideanLin w‖ ^ 2 := by
    rw [hadj_w, norm_smul, hv1, mul_one]
  have hfrob := norm_sq_toEuclideanLin_le_frob adj w
  set F : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ‖adj i j‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hF_nn with hF0 | hFpos
  · rw [← hF0, zero_mul] at hfrob
    have hp0 : ‖p‖ ^ 2 ≤ 0 := by linarith only [hp_sq, hfrob]
    exact hp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hp0 (sq_nonneg _))))
  · have hw_sq : ‖w‖ ^ 2 < ε ^ 2 := pow_lt_pow_left₀ hvlt (norm_nonneg w) two_ne_zero
    have hlt : F * ‖w‖ ^ 2 < F * ε ^ 2 := mul_lt_mul_of_pos_left hw_sq hFpos
    linarith only [hp_sq, hfrob, hbound, hlt]

private lemma mem_pseudospectrum_modeBlock_of_col0 {c₁ c₂ c₃ rho ς ε : ℝ} (hε : 0 < ε)
    (z : ℂ)
    (hv0 : WithLp.toLp 2 ((modeBlockAdj c₁ c₂ c₃ rho ς z) *ᵥ Pi.single 0 1) ≠ (0 : Vec3C))
    (hlt : ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly‖ <
      ε * ‖WithLp.toLp 2 ((modeBlockAdj c₁ c₂ c₃ rho ς z) *ᵥ Pi.single 0 1)‖) :
    z ∈ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.pseudospectrum ε := by
  set M := quasicrystalModeBlock c₁ c₂ c₃ rho ς
  set adj := modeBlockAdj c₁ c₂ c₃ rho ς z
  set p := Polynomial.aeval z M.charpoly
  set vRaw : Vec3C := WithLp.toLp 2 (adj *ᵥ Pi.single 0 1)
  have hv_pos : 0 < ‖vRaw‖ := norm_pos_iff.mpr hv0
  let v : Vec3C := ((‖vRaw‖ : ℂ)⁻¹) • vRaw
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hact_raw : (z • (1 : Mat3C) - M.toComplex).toEuclideanLin vRaw =
      WithLp.toLp 2 (p • Pi.single (0 : Fin 3) (1 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    change (z • (1 : Mat3C) - M.toComplex) *ᵥ (adj *ᵥ Pi.single 0 1) =
      p • Pi.single (0 : Fin 3) (1 : ℂ)
    rw [mulVec_mulVec, sub_modeBlock_mul_modeBlockAdj, smul_mulVec, one_mulVec]
  have hnorm_p : ‖WithLp.toLp 2 (p • Pi.single (0 : Fin 3) (1 : ℂ))‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hvlt : ‖(z • (1 : Mat3C) - M.toComplex).toEuclideanLin v‖ < ε := by
    dsimp [v]
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      hact_raw, hnorm_p, inv_mul_lt_iff₀ hv_pos]
    linarith only [hlt]
  refine ((mem_pseudospectrum_tfae M.toComplex hε z).out 1 4).mpr ?_
  exact ⟨v, hv1, hvlt⟩

/-- Frobenius adjugate exclusion criterion for `quasicrystalModeBlock`: if $p(z) \neq 0$ and
$\varepsilon^2 \|\mathrm{adj}(z I - M)\|_{\mathrm{F}}^2 \le |p(z)|^2$, then $z \notin
\sigma_\varepsilon(M)$. -/
theorem quasicrystalModeBlock_not_mem_pseudospectrum {c₁ c₂ c₃ rho ς ε : ℝ} (hε : 0 < ε)
    (z : ℂ)
    (hp : Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly ≠ 0)
    (hbound : ε ^ 2 *
        (2 * ‖z * (z - (c₃ : ℂ))‖ ^ 2 + ‖z - (c₃ : ℂ)‖ ^ 2 +
          ‖((c₂ / rho : ℝ) : ℂ)‖ ^ 2 +
          ‖(c₁ : ℂ) * (z - (c₃ : ℂ)) +
            ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ)‖ ^ 2 +
          ‖((c₂ / rho : ℝ) : ℂ) * z‖ ^ 2 +
          ‖((c₂ / ς : ℝ) : ℂ) * z‖ ^ 2 +
          ‖((c₂ / ς : ℝ) : ℂ)‖ ^ 2 +
          ‖z ^ 2 - (c₁ : ℂ)‖ ^ 2) ≤
      ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly‖ ^ 2) :
    z ∉ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.pseudospectrum ε := by
  refine not_mem_pseudospectrum_modeBlock_of_adj hε z hp ?_
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖modeBlockAdj c₁ c₂ c₃ rho ς z i j‖ ^ 2) =
      2 * ‖z * (z - (c₃ : ℂ))‖ ^ 2 + ‖z - (c₃ : ℂ)‖ ^ 2 +
        ‖((c₂ / rho : ℝ) : ℂ)‖ ^ 2 +
        ‖(c₁ : ℂ) * (z - (c₃ : ℂ)) +
          ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ)‖ ^ 2 +
        ‖((c₂ / rho : ℝ) : ℂ) * z‖ ^ 2 +
        ‖((c₂ / ς : ℝ) : ℂ) * z‖ ^ 2 +
        ‖((c₂ / ς : ℝ) : ℂ)‖ ^ 2 +
        ‖z ^ 2 - (c₁ : ℂ)‖ ^ 2 := by
    simp only [Fin.sum_univ_three, modeBlockAdj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hsum]
  exact hbound

/-- First-column adjugate inclusion criterion for `quasicrystalModeBlock`: if the first column
$v_{\mathrm{raw}}$ of $\mathrm{adj}(z I - M)$ is nonzero and $|p(z)| < \varepsilon
\|v_{\mathrm{raw}}\|_2$, then $z \in \sigma_\varepsilon(M)$. -/
theorem quasicrystalModeBlock_mem_pseudospectrum_of_col0 {c₁ c₂ c₃ rho ς ε : ℝ} (hε : 0 < ε)
    (z : ℂ)
    (hv0 : (WithLp.toLp 2
      ![z * (z - (c₃ : ℂ)),
        (c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ),
        ((c₂ / ς : ℝ) : ℂ) * z] : Vec3C) ≠ 0)
    (hlt : ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly‖ <
      ε * ‖(WithLp.toLp 2
        ![z * (z - (c₃ : ℂ)),
          (c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ),
          ((c₂ / ς : ℝ) : ℂ) * z] : Vec3C)‖) :
    z ∈ (quasicrystalModeBlock c₁ c₂ c₃ rho ς).toComplex.pseudospectrum ε := by
  have hcol : WithLp.toLp 2 ((modeBlockAdj c₁ c₂ c₃ rho ς z) *ᵥ Pi.single 0 1) =
      (WithLp.toLp 2
        ![z * (z - (c₃ : ℂ)),
          (c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ),
          ((c₂ / ς : ℝ) : ℂ) * z] : Vec3C) := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [modeBlockAdj, mulVec, dotProduct, Fin.sum_univ_three]
  refine mem_pseudospectrum_modeBlock_of_col0 hε z ?_ ?_ <;> rwa [hcol]

/-! ### Part 2: Exponential Bounds, General Polynomial Exclusion, and Machine-Precision Results -/

private lemma exp_nat_bounds_ps (m : ℕ) :
    (2718281828 / 1000000000 : ℝ) ^ m ≤ Real.exp m ∧
      Real.exp m ≤ (2718281829 / 1000000000 : ℝ) ^ m := by
  have h1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  rw [hexp]
  exact ⟨pow_le_pow_left₀ (by norm_num) h1.le m,
    pow_le_pow_left₀ (Real.exp_pos 1).le h2.le m⟩

private lemma exp15_ge_3e6 : (3000000 : ℝ) ≤ Real.exp 15 :=
  le_trans (by norm_num) (exp_nat_bounds_ps 15).1

private lemma exp17_bounds_ps :
    (24154952 : ℝ) ≤ Real.exp 17 ∧ Real.exp 17 ≤ (24154953 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_nat_bounds_ps 17
  exact ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

private lemma exp19_bounds_ps :
    (178482300 : ℝ) ≤ Real.exp 19 ∧ Real.exp 19 ≤ (178482302 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_nat_bounds_ps 19
  exact ⟨le_trans (by norm_num) hlo, hhi.trans (by norm_num)⟩

private lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - b)]

private lemma sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma modeBlock_normSq_charpoly (c₁ c₂ c₃ rho ς : ℝ) (z : ℂ) :
    let p₁ := -c₁
    let p₃ := -c₃
    let bd := c₂ ^ 2 / (rho * ς)
    let p₀ := p₁ * p₃ - bd
    let u := z.re
    let v := z.im ^ 2
    ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ c₃ rho ς).charpoly‖ ^ 2 =
      (u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - (3 * u + p₃) * v) ^ 2 +
        v * (3 * u ^ 2 + 2 * p₃ * u + p₁ - v) ^ 2 := by
  dsimp only
  rw [charpoly_quasicrystalModeBlock_eq_cubicCharPoly, aeval_cubicCharPoly, Complex.sq_norm,
    Complex.normSq_apply]
  have hz2re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hz2im : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring
  have hz3re : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    rw [pow_succ, Complex.mul_re, hz2re, hz2im]; ring
  have hz3im : (z ^ 3).im = 3 * z.re ^ 2 * z.im - z.im ^ 3 := by
    rw [pow_succ, Complex.mul_im, hz2re, hz2im]; ring
  have hre : (z ^ 3 + ((-c₃ : ℝ) : ℂ) * z ^ 2 + ((-c₁ : ℝ) : ℂ) * z +
      ((c₁ * c₃ - c₂ ^ 2 / (rho * ς) : ℝ) : ℂ)).re =
      z.re ^ 3 + (-c₃) * z.re ^ 2 + (-c₁) * z.re + ((-c₁) * (-c₃) - c₂ ^ 2 / (rho * ς)) -
        (3 * z.re + (-c₃)) * z.im ^ 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz2re,
      hz2im, hz3re, zero_mul, sub_zero]
    ring
  have him : (z ^ 3 + ((-c₃ : ℝ) : ℂ) * z ^ 2 + ((-c₁ : ℝ) : ℂ) * z +
      ((c₁ * c₃ - c₂ ^ 2 / (rho * ς) : ℝ) : ℂ)).im =
      z.im * (3 * z.re ^ 2 + 2 * (-c₃) * z.re + (-c₁) - z.im ^ 2) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hz2re,
      hz2im, hz3im, zero_mul, add_zero]
    ring
  rw [hre, him]; ring

private lemma modeBlockAdj_frob_le_coarse {c₁ c₂ c₃ rho ς : ℝ}
    (hbd : c₂ ^ 2 / (rho * ς) = (c₂ / rho) * (c₂ / ς))
    (hp₁ : 0 ≤ -c₁) (hp₃_nn : 0 ≤ -c₃) (hp₃ : -c₃ ≤ 3)
    (hr : |c₂ / rho| ^ 2 + |c₂ / ς| ^ 2 + 38 ≤ (1 / 10 : ℝ) * (-c₁) ^ 2)
    (hr2 : |c₂ / rho| ^ 2 + |c₂ / ς| ^ 2 + 18 ≤ (-c₁) ^ 2)
    (z : ℂ) :
    let p₁ := -c₁
    let p₃ := -c₃
    let bd := c₂ ^ 2 / (rho * ς)
    let p₀ := p₁ * p₃ - bd
    let u := z.re
    let v := z.im ^ 2
    (∑ i : Fin 3, ∑ j : Fin 3, ‖modeBlockAdj c₁ c₂ c₃ rho ς z i j‖ ^ 2) ≤
      12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
        3 * p₁ ^ 2 + 2 * p₀ ^ 2 := by
  dsimp only
  set p₁ := -c₁; set p₃ := -c₃; set bd := c₂ ^ 2 / (rho * ς); set p₀ := p₁ * p₃ - bd
  set u := z.re; set v := z.im ^ 2; set r₁ := |c₂ / rho|; set r₂ := |c₂ / ς|
  have hv_nn : 0 ≤ v := sq_nonneg z.im
  have hz_sq : ‖z‖ ^ 2 = u ^ 2 + v := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hzc_sq : ‖z - (c₃ : ℂ)‖ ^ 2 = (u + p₃) ^ 2 + v := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    dsimp [u, v, p₃]; ring
  have h00 : ‖z * (z - (c₃ : ℂ))‖ ^ 2 = (u ^ 2 + v) * ((u + p₃) ^ 2 + v) := by
    rw [norm_mul, mul_pow, hz_sq, hzc_sq]
  have h02 : ‖((c₂ / rho : ℝ) : ℂ)‖ ^ 2 = r₁ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h21 : ‖((c₂ / ς : ℝ) : ℂ)‖ ^ 2 = r₂ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h12 : ‖((c₂ / rho : ℝ) : ℂ) * z‖ ^ 2 = r₁ ^ 2 * (u ^ 2 + v) := by
    rw [norm_mul, mul_pow, h02, hz_sq]
  have h20 : ‖((c₂ / ς : ℝ) : ℂ) * z‖ ^ 2 = r₂ ^ 2 * (u ^ 2 + v) := by
    rw [norm_mul, mul_pow, h21, hz_sq]
  have h10 : ‖(c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / rho : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ)‖ ^ 2 =
      (p₁ * u + p₀) ^ 2 + p₁ ^ 2 * v := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
    dsimp [p₁, p₀, p₃, u, v]; rw [← hbd]; ring
  have h22 : ‖z ^ 2 - (c₁ : ℂ)‖ ^ 2 ≤ (u ^ 2 + v + p₁) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    have hid : (z.re * z.re - z.im * z.im - c₁) * (z.re * z.re - z.im * z.im - c₁) +
        (z.re * z.im + z.im * z.re) * (z.re * z.im + z.im * z.re) =
        (u ^ 2 + v + p₁) ^ 2 - 4 * p₁ * v := by dsimp [u, v, p₁]; ring
    rw [hid]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hp₁) hv_nn)
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖modeBlockAdj c₁ c₂ c₃ rho ς z i j‖ ^ 2) ≤
      2 * (u ^ 2 + v) * ((u + p₃) ^ 2 + v) + ((u + p₃) ^ 2 + v) + r₁ ^ 2 +
        ((p₁ * u + p₀) ^ 2 + p₁ ^ 2 * v) + r₁ ^ 2 * (u ^ 2 + v) +
        r₂ ^ 2 * (u ^ 2 + v) + r₂ ^ 2 + (u ^ 2 + v + p₁) ^ 2 := by
    simp only [Fin.sum_univ_three, modeBlockAdj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [h00, hzc_sq, h02, h10, h12, h20, h21]; linarith only [h22]
  have hp₃_sq : p₃ ^ 2 ≤ 9 := (pow_le_pow_left₀ hp₃_nn hp₃ 2).trans (by norm_num)
  have hup3 : (u + p₃) ^ 2 ≤ 2 * u ^ 2 + 18 := by
    linarith only [sq_add_le_two_sq u p₃, hp₃_sq]
  have hup3_v : (u + p₃) ^ 2 + v ≤ 2 * (u ^ 2 + v) + 18 := by
    linarith only [hup3, hv_nn, show 2 * (u ^ 2 + v) + 18 = 2 * u ^ 2 + 2 * v + 18 by ring]
  have hterm1 : 2 * (u ^ 2 + v) * ((u + p₃) ^ 2 + v) ≤
      4 * (u ^ 2 + v) ^ 2 + 36 * (u ^ 2 + v) := by
    have hb := mul_le_mul_of_nonneg_left hup3_v (by positivity : 0 ≤ 2 * (u ^ 2 + v))
    linarith only [hb, show 2 * (u ^ 2 + v) * (2 * (u ^ 2 + v) + 18) =
      4 * (u ^ 2 + v) ^ 2 + 36 * (u ^ 2 + v) by ring]
  have hsq1 : (u ^ 2 + v) ^ 2 ≤ 2 * u ^ 4 + 2 * v ^ 2 := by
    calc (u ^ 2 + v) ^ 2 ≤ 2 * (u ^ 2) ^ 2 + 2 * v ^ 2 := sq_add_le_two_sq (u ^ 2) v
      _ = 2 * u ^ 4 + 2 * v ^ 2 := by ring
  have hsq2 : (p₁ * u + p₀) ^ 2 ≤ 2 * p₁ ^ 2 * u ^ 2 + 2 * p₀ ^ 2 := by
    calc (p₁ * u + p₀) ^ 2 ≤ 2 * (p₁ * u) ^ 2 + 2 * p₀ ^ 2 := sq_add_le_two_sq (p₁ * u) p₀
      _ = 2 * p₁ ^ 2 * u ^ 2 + 2 * p₀ ^ 2 := by ring
  have hsq3 : (u ^ 2 + v + p₁) ^ 2 ≤ 2 * (u ^ 2 + v) ^ 2 + 2 * p₁ ^ 2 :=
    sq_add_le_two_sq (u ^ 2 + v) p₁
  have hlin : (38 + r₁ ^ 2 + r₂ ^ 2) * (u ^ 2 + v) ≤
      (1 / 10 : ℝ) * p₁ ^ 2 * u ^ 2 + (1 / 10 : ℝ) * p₁ ^ 2 * v := by
    have hr' : 38 + r₁ ^ 2 + r₂ ^ 2 ≤ (1 / 10 : ℝ) * p₁ ^ 2 := by
      dsimp [r₁, r₂, p₁]; linarith only [hr]
    have ha := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ u ^ 2 + v)
    linarith only [ha, show (1 / 10 : ℝ) * p₁ ^ 2 * (u ^ 2 + v) =
      (1 / 10 : ℝ) * p₁ ^ 2 * u ^ 2 + (1 / 10 : ℝ) * p₁ ^ 2 * v by ring]
  have hp1_sq : (1 / 10 : ℝ) * p₁ ^ 2 * u ^ 2 ≤ p₁ ^ 2 * u ^ 2 := by
    have hnn : 0 ≤ p₁ ^ 2 * u ^ 2 := by positivity
    linarith only [hnn]
  have hr2' : r₁ ^ 2 + r₂ ^ 2 + 18 ≤ p₁ ^ 2 := by dsimp [r₁, r₂, p₁]; exact hr2
  have hid : 36 * (u ^ 2 + v) + r₁ ^ 2 * (u ^ 2 + v) + r₂ ^ 2 * (u ^ 2 + v) + 2 * (u ^ 2 + v) =
      (38 + r₁ ^ 2 + r₂ ^ 2) * (u ^ 2 + v) := by ring
  linarith only [hsum, hup3_v, hterm1, hsq1, hsq2, hsq3, hlin, hp1_sq, hr2', hid]

private abbrev modeBlockAdjSC (p₁ p₀ u v : ℝ) : ℝ :=
  12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
    3 * p₁ ^ 2 + 2 * p₀ ^ 2

private abbrev modeBlockPolySq (p₁ p₃ p₀ u v : ℝ) : ℝ :=
  (u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - (3 * u + p₃) * v) ^ 2 +
    v * (3 * u ^ 2 + 2 * p₃ * u + p₁ - v) ^ 2

private lemma modeBlock_poly_regime0 {p₁ p₃ bd ε u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp₁_lo : 10 ^ 7 ≤ p₁) (hp₃_nn : 0 ≤ p₃) (hp₃_le : p₃ ≤ 3)
    (hp₀_pos : 0 < p₁ * p₃ - bd) (hp₀_hi : p₁ * p₃ - bd ≤ 10 ^ 8) (hε2_le : ε ^ 2 ≤ 10 ^ (-10 : ℤ))
    (hv_lo : v ≤ p₁ / 2) (hu_big : p₁ ≤ u ^ 2) :
    ε ^ 2 * modeBlockAdjSC p₁ (p₁ * p₃ - bd) u v <
      modeBlockPolySq p₁ p₃ (p₁ * p₃ - bd) u v := by
  set p₀ := p₁ * p₃ - bd
  set adjSC := 12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
    3 * p₁ ^ 2 + 2 * p₀ ^ 2
  set re_p := u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - (3 * u + p₃) * v
  set q := 3 * u ^ 2 + 2 * p₃ * u + p₁ - v
  have hu2_1e7 : 10 ^ 7 ≤ u ^ 2 := hp₁_lo.trans hu_big
  have hu_ge : (3000 : ℝ) ≤ u := by
    have hu2_9e6 : (3000 : ℝ) ^ 2 ≤ u ^ 2 := le_trans (by norm_num) hu2_1e7
    by_contra! hlt
    exact (pow_lt_pow_left₀ hlt hu two_ne_zero).not_ge hu2_9e6
  have hp₁u_le : p₁ * u ≤ u ^ 3 := (mul_le_mul_of_nonneg_right hu_big hu).trans_eq (by ring)
  have hre_lb : (1 / 4 : ℝ) * u ^ 3 ≤ re_p := by
    have hwv : (3 * u + p₃) * v ≤ (3 * u + 3) * (p₁ / 2) :=
      mul_le_mul (by linarith only [hp₃_le]) hv_lo hv (by positivity)
    have hu3 : 3000 * u ^ 2 ≤ u ^ 3 :=
      (mul_le_mul_of_nonneg_right hu_ge (sq_nonneg u)).trans_eq (by ring)
    have h3p : (3 / 2 : ℝ) * p₁ ≤ (1 / 4 : ℝ) * u ^ 3 := by linarith only [hu_big, hu3, sq_nonneg u]
    have hp3u2 : 0 ≤ p₃ * u ^ 2 := by positivity
    have hmul : (3 * u + 3) * (p₁ / 2) = (3 / 2 : ℝ) * (p₁ * u) + (3 / 2 : ℝ) * p₁ := by ring
    dsimp [re_p]; linarith only [hwv, hp₁u_le, h3p, hp3u2, hp₀_pos, hmul]
  have hp_lb : (1 / 16 : ℝ) * u ^ 6 ≤ re_p ^ 2 + v * q ^ 2 := by
    have ha := pow_le_pow_left₀ (by positivity) hre_lb 2
    linarith only [ha, mul_nonneg hv (sq_nonneg q),
      show ((1 / 4 : ℝ) * u ^ 3) ^ 2 = (1 / 16 : ℝ) * u ^ 6 by ring]
  have hadj_ub : adjSC ≤ 6 * u ^ 6 := by
    have hv_u2 : v ≤ u ^ 2 / 2 := by linarith only [hv_lo, hu_big]
    have h17 : 18 * u ^ 4 ≤ u ^ 6 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hu2_1e7] : (18 : ℝ) ≤ u ^ 2)
        (by positivity)).trans_eq (by ring)
    have h2 : 12 * v ^ 2 ≤ 3 * u ^ 4 := by
      have ha := pow_le_pow_left₀ hv hv_u2 2
      linarith only [ha, show (u ^ 2 / 2) ^ 2 = u ^ 4 / 4 by ring]
    have h3 : 3 * p₁ ^ 2 * u ^ 2 ≤ 3 * u ^ 6 := by
      have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu_big 2)
        (sq_nonneg u)
      linarith only [ha, show (u ^ 2) ^ 2 * u ^ 2 = u ^ 6 by ring]
    have h4 : (11 / 10 : ℝ) * p₁ ^ 2 * v ≤ (11 / 20 : ℝ) * u ^ 6 := by
      have ha := mul_le_mul (pow_le_pow_left₀ (by positivity) hu_big 2) hv_u2 hv (by positivity)
      linarith only [ha, show (u ^ 2) ^ 2 * (u ^ 2 / 2) = u ^ 6 / 2 by ring]
    have h5 : 3 * p₁ ^ 2 ≤ 3 * u ^ 4 := by
      have ha := pow_le_pow_left₀ (by positivity) hu_big 2
      linarith only [ha, show (u ^ 2) ^ 2 = u ^ 4 by ring]
    have h6 : 2 * p₀ ^ 2 ≤ u ^ 6 / 4 := by
      have ha : p₀ ^ 2 ≤ (10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ hp₀_pos.le hp₀_hi 2
      have hb := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 10 ^ 7) hu2_1e7 3
      linarith only [ha, hb, show (u ^ 2) ^ 3 = u ^ 6 by ring]
    have hu6_nn : 0 ≤ u ^ 6 := by positivity
    dsimp [adjSC]; linarith only [h17, h2, h3, h4, h5, h6, hu6_nn]
  have h8 : ε ^ 2 * adjSC ≤ (10 ^ (-10 : ℤ) : ℝ) * (6 * u ^ 6) :=
    (mul_le_mul_of_nonneg_left hadj_ub (sq_nonneg ε)).trans
      (mul_le_mul_of_nonneg_right hε2_le (by positivity))
  have h9 : (10 ^ (-10 : ℤ) : ℝ) * (6 * u ^ 6) < (1 / 16 : ℝ) * u ^ 6 := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact (h8.trans_lt h9).trans_le hp_lb

private lemma modeBlock_poly_regime34 {p₁ p₃ bd ε u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp₁_lo : 10 ^ 7 ≤ p₁) (hp₃_pos : 0 < p₃) (hp₃_le : p₃ ≤ 3) (hbd_pos : 0 < bd)
    (hp₀_pos : 0 < p₁ * p₃ - bd) (hp₀_hi : p₁ * p₃ - bd ≤ 10 ^ 8)
    (hε_pos : 0 < ε) (hε2_le : ε ^ 2 ≤ 10 ^ (-10 : ℤ))
    (hC_bd : ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * (p₁ * p₃ - bd) ^ 2) < bd ^ 2 / 4)
    (hU_bd : ε ^ 2 * 20 * p₁ ≤ bd) (hv_hi : p₁ / 2 < v) :
    ε ^ 2 * modeBlockAdjSC p₁ (p₁ * p₃ - bd) u v <
      modeBlockPolySq p₁ p₃ (p₁ * p₃ - bd) u v := by
  set p₀ := p₁ * p₃ - bd
  set adjSC := 12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
    3 * p₁ ^ 2 + 2 * p₀ ^ 2
  set S := 3 * u ^ 2 + 2 * p₃ * u + p₁; set W := 3 * u + p₃
  set R := 8 * u ^ 3 + 8 * p₃ * u ^ 2 + 2 * (p₃ ^ 2 + p₁) * u + bd
  set q := S - v; set re_p := u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - W * v
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_num : ε ^ 2 ≤ 1 / 10000000000 := by norm_num at hε2_le; exact hε2_le
  have hW_pos : 0 < W := by dsimp [W]; linarith only [hu, hp₃_pos]
  have hre_id : re_p = -R + W * q := by dsimp [re_p, R, W, q, S, p₀]; ring
  by_cases hWq : |W * q| ≤ R / 2
  · have hR_lt_mul : R / 2 < W * (3 * u ^ 2 + 3 * p₃ * u + p₁ / 2) := by
      have hnn : 0 ≤ 5 * u ^ 3 + 8 * p₃ * u ^ 2 + (2 * p₃ ^ 2 + p₁ / 2) * u := by positivity
      linarith only [hnn, hp₀_pos, show W * (3 * u ^ 2 + 3 * p₃ * u + p₁ / 2) - R / 2 =
        5 * u ^ 3 + 8 * p₃ * u ^ 2 + (2 * p₃ ^ 2 + p₁ / 2) * u + p₀ / 2 by dsimp [R, W, p₀]; ring]
    have hWq_le : W * (-q) ≤ R / 2 := by
      rw [show W * (-q) = -(W * q) by ring]; exact (neg_le_abs _).trans hWq
    have hnq : -q ≤ 3 * u ^ 2 + 3 * p₃ * u + p₁ / 2 :=
      (lt_of_mul_lt_mul_left (hWq_le.trans_lt hR_lt_mul) hW_pos.le).le
    have hv_ub : v ≤ 6 * u ^ 2 + 15 * u + (3 / 2 : ℝ) * p₁ := by
      have hp3u : p₃ * u ≤ 3 * u := mul_le_mul_of_nonneg_right hp₃_le hu
      dsimp [q, S] at hnq ⊢; linarith only [hnq, hp3u]
    have hv2_ub : v ^ 2 ≤ 108 * u ^ 4 + 675 * u ^ 2 + (27 / 4 : ℝ) * p₁ ^ 2 := by
      have ha := (pow_le_pow_left₀ hv hv_ub 2).trans (sq_add_three_le _ _ _)
      linarith only [ha, show 3 * (6 * u ^ 2) ^ 2 + 3 * (15 * u) ^ 2 +
        3 * ((3 / 2 : ℝ) * p₁) ^ 2 = 108 * u ^ 4 + 675 * u ^ 2 + (27 / 4 : ℝ) * p₁ ^ 2 by ring]
    have hlin_v : (11 / 10 : ℝ) * p₁ ^ 2 * v ≤
        (11 / 10 : ℝ) * p₁ ^ 2 * (6 * u ^ 2 + 15 * u + (3 / 2 : ℝ) * p₁) :=
      mul_le_mul_of_nonneg_left hv_ub (by positivity)
    have hadj_ub : adjSC ≤ 1308 * u ^ 4 + (8100 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 +
        (33 / 2 : ℝ) * p₁ ^ 2 * u + (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2) := by
      have hid : 12 * u ^ 4 + 12 * (108 * u ^ 4 + 675 * u ^ 2 + (27 / 4 : ℝ) * p₁ ^ 2) +
          3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * (6 * u ^ 2 + 15 * u + (3 / 2 : ℝ) * p₁) +
          3 * p₁ ^ 2 + 2 * p₀ ^ 2 =
          1308 * u ^ 4 + (8100 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 + (33 / 2 : ℝ) * p₁ ^ 2 * u +
          ((33 / 20 : ℝ) * p₁ ^ 3 + 84 * p₁ ^ 2 + 2 * p₀ ^ 2) := by ring
      dsimp [adjSC]
      linarith only [hv2_ub, hlin_v, hid, (by positivity : 0 ≤ p₁ ^ 3), sq_nonneg p₁]
    have hre_lb : R / 2 ≤ -re_p := by linarith only [hre_id, le_abs_self (W * q), hWq]
    have hR_lb : 8 * u ^ 3 + 2 * p₁ * u + bd ≤ R := by
      have hnn : 0 ≤ 8 * p₃ * u ^ 2 + 2 * p₃ ^ 2 * u := by positivity
      dsimp [R]; linarith only [hnn]
    have h1 : (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 / 4 ≤ re_p ^ 2 := by
      have ha := pow_le_pow_left₀ (by positivity) hR_lb 2
      have hb := pow_le_pow_left₀ (by positivity : 0 ≤ R / 2) hre_lb 2
      linarith only [ha, hb, show (-re_p) ^ 2 = re_p ^ 2 by ring,
        show (R / 2) ^ 2 = R ^ 2 / 4 by ring]
    have hpoly : 16 * u ^ 6 + 8 * p₁ * u ^ 4 + p₁ ^ 2 * u ^ 2 + p₁ * bd * u + bd ^ 2 / 4 ≤
        (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 / 4 := by
      have ha : 0 ≤ 4 * u ^ 3 * bd := by positivity
      linarith only [ha, show (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 / 4 =
        16 * u ^ 6 + 8 * p₁ * u ^ 4 + p₁ ^ 2 * u ^ 2 + p₁ * bd * u + bd ^ 2 / 4 +
          4 * u ^ 3 * bd by ring]
    have hu4_cmp : ε ^ 2 * 1308 * u ^ 4 ≤ 8 * p₁ * u ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith only [hε2_num, hp₁_lo]) (by positivity)
    have hu2_cmp : ε ^ 2 * (8100 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 ≤ p₁ ^ 2 * u ^ 2 := by
      have h1e14 : (10 ^ 14 : ℝ) ≤ p₁ ^ 2 := by nlinarith only [hp₁_lo]
      have hc := mul_le_mul hε2_num (by linarith only [h1e14] :
        8100 + (48 / 5 : ℝ) * p₁ ^ 2 ≤ 10 * p₁ ^ 2) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [hc, sq_nonneg p₁]) (sq_nonneg u)
    have hu1_cmp : ε ^ 2 * ((33 / 2 : ℝ) * p₁ ^ 2) * u ≤ p₁ * bd * u := by
      have h33 : ε ^ 2 * (33 / 2 : ℝ) * p₁ ≤ ε ^ 2 * 20 * p₁ := by nlinarith only [hε2_pos, hp₁_lo]
      have hb := mul_le_mul_of_nonneg_left (h33.trans hU_bd) (by linarith only [hp₁_lo] : 0 ≤ p₁)
      exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hu
    have hmul := mul_le_mul_of_nonneg_left hadj_ub hε2_pos.le
    linarith only [hmul, hu4_cmp, hu2_cmp, hu1_cmp, hC_bd, hpoly, h1,
      (by positivity : 0 ≤ 16 * u ^ 6), mul_nonneg hv (sq_nonneg q),
      show ε ^ 2 * (1308 * u ^ 4 + (8100 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 +
        (33 / 2 : ℝ) * p₁ ^ 2 * u + (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2)) =
        ε ^ 2 * 1308 * u ^ 4 + ε ^ 2 * (8100 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 +
        ε ^ 2 * ((33 / 2 : ℝ) * p₁ ^ 2) * u +
        ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2) by ring]
  · push Not at hWq
    by_cases hv_big : 2 * S ≤ v
    · have hv_ge : 2 * p₁ ≤ v := by
        have ha : 0 ≤ 3 * u ^ 2 + 2 * p₃ * u := by positivity
        dsimp [S] at hv_big; linarith only [hv_big, ha]
      have hu2_le : 6 * u ^ 2 ≤ v := by
        have ha : 0 ≤ 4 * p₃ * u + 2 * p₁ := by positivity
        dsimp [S] at hv_big; linarith only [hv_big, ha]
      have hq_le : v / 2 ≤ -q := by dsimp [q]; linarith only [hv_big]
      have hp_lb : v ^ 3 / 4 ≤ re_p ^ 2 + v * q ^ 2 := by
        have ha := pow_le_pow_left₀ (by positivity) hq_le 2
        have hb : (v / 2) ^ 2 ≤ q ^ 2 := by linarith only [ha, show (-q) ^ 2 = q ^ 2 by ring]
        have hc := mul_le_mul_of_nonneg_left hb hv
        linarith only [hc, sq_nonneg re_p, show v * (v / 2) ^ 2 = v ^ 3 / 4 by ring]
      have hadj_ub : adjSC ≤ v ^ 3 := by
        have hu4 : u ^ 4 ≤ (v / 6) ^ 2 := by
          have ha := pow_le_pow_left₀ (sq_nonneg u) (by linarith only [hu2_le] : u ^ 2 ≤ v / 6) 2
          linarith only [ha, show (u ^ 2) ^ 2 = u ^ 4 by ring]
        have hp1_sq : p₁ ^ 2 ≤ (v / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hv_ge]) 2
        have h2 : p₁ ^ 2 * u ^ 2 ≤ (v / 2) ^ 2 * (v / 6) :=
          mul_le_mul hp1_sq (by linarith only [hu2_le]) (sq_nonneg u) (by positivity)
        have h3 : p₁ ^ 2 * v ≤ (v / 2) ^ 2 * v := mul_le_mul_of_nonneg_right hp1_sq hv
        have hp0_sq : p₀ ^ 2 ≤ (5 * v) ^ 2 :=
          pow_le_pow_left₀ hp₀_pos.le (by linarith only [hp₀_hi, hp₁_lo, hv_ge]) 2
        have hv2_v3 : 64 * v ^ 2 ≤ (1 / 2 : ℝ) * v ^ 3 := by
          have ha := mul_le_mul_of_nonneg_right
            (by linarith only [hv_ge, hp₁_lo] : (128 : ℝ) ≤ v) (sq_nonneg v)
          linarith only [ha, show (1 / 2 : ℝ) * 128 * v ^ 2 = 64 * v ^ 2 by ring,
            show (1 / 2 : ℝ) * v * v ^ 2 = (1 / 2 : ℝ) * v ^ 3 by ring]
        dsimp [adjSC]
        linarith only [hu4, hp1_sq, h2, h3, hp0_sq, hv2_v3, sq_nonneg v,
          (by positivity : 0 ≤ v ^ 3),
          show (v / 6) ^ 2 = v ^ 2 / 36 by ring, show (v / 2) ^ 2 = v ^ 2 / 4 by ring,
          show (v / 2) ^ 2 * (v / 6) = v ^ 3 / 24 by ring,
          show (v / 2) ^ 2 * v = v ^ 3 / 4 by ring, show (5 * v) ^ 2 = 25 * v ^ 2 by ring]
      have h7 : ε ^ 2 * adjSC ≤ (10 ^ (-10 : ℤ) : ℝ) * v ^ 3 :=
        (mul_le_mul_of_nonneg_left hadj_ub hε2_pos.le).trans
          (mul_le_mul_of_nonneg_right hε2_le (by positivity))
      have hv_pos : 0 < v := by linarith only [hv_ge, hp₁_lo]
      have h8 : (10 ^ (-10 : ℤ) : ℝ) * v ^ 3 < v ^ 3 / 4 := by
        rw [show v ^ 3 / 4 = (1 / 4 : ℝ) * v ^ 3 by ring]
        exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos hv_pos 3)
      exact (h7.trans_lt h8).trans_le hp_lb
    · push Not at hv_big
      have hv_ub : v ≤ 6 * u ^ 2 + 12 * u + 2 * p₁ := by
        have ha : p₃ * u ≤ 3 * u := mul_le_mul_of_nonneg_right hp₃_le hu
        dsimp [S] at hv_big; linarith only [hv_big, ha]
      have hv2_ub : v ^ 2 ≤ 108 * u ^ 4 + 432 * u ^ 2 + 12 * p₁ ^ 2 := by
        have ha := (pow_le_pow_left₀ hv hv_ub 2).trans (sq_add_three_le _ _ _)
        linarith only [ha, show 3 * (6 * u ^ 2) ^ 2 + 3 * (12 * u) ^ 2 +
          3 * (2 * p₁) ^ 2 = 108 * u ^ 4 + 432 * u ^ 2 + 12 * p₁ ^ 2 by ring]
      have hlin_v : (11 / 10 : ℝ) * p₁ ^ 2 * v ≤
          (11 / 10 : ℝ) * p₁ ^ 2 * (6 * u ^ 2 + 12 * u + 2 * p₁) :=
        mul_le_mul_of_nonneg_left hv_ub (by positivity)
      have hadj_ub : adjSC ≤ 1308 * u ^ 4 + (5184 + 10 * p₁ ^ 2) * u ^ 2 + 14 * p₁ ^ 2 * u +
          (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) := by
        have hid : 12 * u ^ 4 + 12 * (108 * u ^ 4 + 432 * u ^ 2 + 12 * p₁ ^ 2) +
            3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * (6 * u ^ 2 + 12 * u + 2 * p₁) +
            3 * p₁ ^ 2 + 2 * p₀ ^ 2 =
            1308 * u ^ 4 + (5184 + (48 / 5 : ℝ) * p₁ ^ 2) * u ^ 2 + (66 / 5 : ℝ) * p₁ ^ 2 * u +
            ((11 / 5 : ℝ) * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) := by ring
        dsimp [adjSC]
        linarith only [hv2_ub, hlin_v, hid, (by positivity : 0 ≤ p₁ ^ 2 * u),
          (by positivity : 0 ≤ p₁ ^ 2 * u ^ 2), (by positivity : 0 ≤ p₁ ^ 3)]
      have hW2_ub : 4 * W ^ 2 ≤ 72 * u ^ 2 + 72 := by
        have hp3_sq : p₃ ^ 2 ≤ 9 := (pow_le_pow_left₀ hp₃_pos.le hp₃_le 2).trans (by norm_num)
        dsimp [W]
        linarith only [hp3_sq, sq_add_le_two_sq (3 * u) p₃, show (3 * u) ^ 2 = 9 * u ^ 2 by ring]
      have hWp_lb : (p₁ / 2) * (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 ≤
          4 * W ^ 2 * (re_p ^ 2 + v * q ^ 2) := by
        have ha := pow_le_pow_left₀ (by positivity) hWq.le 2
        rw [sq_abs] at ha
        have hc : (p₁ / 2) * R ^ 2 ≤ v * (4 * (W * q) ^ 2) :=
          mul_le_mul hv_hi.le (by linarith only [ha, show (R / 2) ^ 2 = R ^ 2 / 4 by ring])
            (by positivity) (by positivity)
        have hd : (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 ≤ R ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by
            have hnn : 0 ≤ 8 * p₃ * u ^ 2 + 2 * p₃ ^ 2 * u := by positivity
            dsimp [R]; linarith only [hnn]) 2
        have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ p₁ / 2)
        have hg : 0 ≤ 4 * W ^ 2 * re_p ^ 2 := by positivity
        linarith only [he, hc, hg, show 4 * W ^ 2 * (re_p ^ 2 + v * q ^ 2) =
          4 * W ^ 2 * re_p ^ 2 + v * (4 * (W * q) ^ 2) by ring]
      have hpoly : 32 * p₁ * u ^ 6 + 16 * p₁ ^ 2 * u ^ 4 + 2 * p₁ ^ 3 * u ^ 2 +
          (p₁ / 2) * bd ^ 2 ≤ (p₁ / 2) * (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 := by
        have ha : 0 ≤ p₁ / 2 * (16 * u ^ 3 * bd + 4 * p₁ * u * bd) := by positivity
        linarith only [ha, show (p₁ / 2) * (8 * u ^ 3 + 2 * p₁ * u + bd) ^ 2 =
          32 * p₁ * u ^ 6 + 16 * p₁ ^ 2 * u ^ 4 + 2 * p₁ ^ 3 * u ^ 2 + (p₁ / 2) * bd ^ 2 +
            p₁ / 2 * (16 * u ^ 3 * bd + 4 * p₁ * u * bd) by ring]
      have hL1 : 4 * W ^ 2 * (ε ^ 2 * adjSC) ≤ (72 * u ^ 2 + 72) * (ε ^ 2 * adjSC) :=
        mul_le_mul_of_nonneg_right hW2_ub (by dsimp [adjSC]; positivity)
      have hL2 : (72 * u ^ 2 + 72) * adjSC ≤
          94176 * u ^ 6 + (467424 + 1224 * p₁ ^ 2) * u ^ 4 +
            (373248 + 216 * p₁ ^ 3 + 12312 * p₁ ^ 2 + 144 * p₀ ^ 2) * u ^ 2 +
            (72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) + 504 * p₁ ^ 2) := by
        have ha := mul_le_mul_of_nonneg_left hadj_ub (by positivity : 0 ≤ 72 * u ^ 2 + 72)
        have hu3 : 1008 * p₁ ^ 2 * u ^ 3 ≤ 504 * p₁ ^ 2 * u ^ 4 + 504 * p₁ ^ 2 * u ^ 2 := by
          have hs : 0 ≤ 504 * (p₁ ^ 2 * u ^ 2 * (u - 1) ^ 2) := by positivity
          linarith only [hs, show 504 * (p₁ ^ 2 * u ^ 2 * (u - 1) ^ 2) =
            504 * p₁ ^ 2 * u ^ 4 - 1008 * p₁ ^ 2 * u ^ 3 + 504 * p₁ ^ 2 * u ^ 2 by ring]
        have hu1 : 1008 * p₁ ^ 2 * u ≤ 504 * p₁ ^ 2 * u ^ 2 + 504 * p₁ ^ 2 := by
          have hs : 0 ≤ 504 * (p₁ ^ 2 * (u - 1) ^ 2) := by positivity
          linarith only [hs, show 504 * (p₁ ^ 2 * (u - 1) ^ 2) =
            504 * p₁ ^ 2 * u ^ 2 - 1008 * p₁ ^ 2 * u + 504 * p₁ ^ 2 by ring]
        have hid : (72 * u ^ 2 + 72) * (1308 * u ^ 4 + (5184 + 10 * p₁ ^ 2) * u ^ 2 +
              14 * p₁ ^ 2 * u + (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2)) =
            94176 * u ^ 6 + (467424 + 720 * p₁ ^ 2) * u ^ 4 + 1008 * p₁ ^ 2 * u ^ 3 +
              (373248 + 216 * p₁ ^ 3 + 11304 * p₁ ^ 2 + 144 * p₀ ^ 2) * u ^ 2 +
              1008 * p₁ ^ 2 * u + 72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) := by ring
        linarith only [ha, hu3, hu1, hid]
      have hp2_p3 : p₁ ^ 2 ≤ p₁ ^ 3 := by nlinarith only [hp₁_lo, sq_nonneg p₁]
      have h1e14 : (10 ^ 14 : ℝ) ≤ p₁ ^ 2 := by nlinarith only [hp₁_lo]
      have h1e21 : (10 ^ 21 : ℝ) ≤ p₁ ^ 3 := by nlinarith only [hp₁_lo, h1e14]
      have h6 : ε ^ 2 * 94176 * u ^ 6 ≤ 32 * p₁ * u ^ 6 :=
        mul_le_mul_of_nonneg_right (by linarith only [hε2_num, hp₁_lo]) (by positivity)
      have h4 : ε ^ 2 * (467424 + 1224 * p₁ ^ 2) * u ^ 4 ≤ 16 * p₁ ^ 2 * u ^ 4 := by
        have hc := mul_le_mul hε2_num (by linarith only [h1e14] :
          467424 + 1224 * p₁ ^ 2 ≤ 2000 * p₁ ^ 2) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith only [hc, sq_nonneg p₁]) (by positivity)
      have h2 : ε ^ 2 * (373248 + 216 * p₁ ^ 3 + 12312 * p₁ ^ 2 + 144 * p₀ ^ 2) * u ^ 2 ≤
          2 * p₁ ^ 3 * u ^ 2 := by
        have hp0_sq : p₀ ^ 2 ≤ (10 ^ 8 : ℝ) ^ 2 := pow_le_pow_left₀ hp₀_pos.le hp₀_hi 2
        have ha : 373248 + 216 * p₁ ^ 3 + 12312 * p₁ ^ 2 + 144 * p₀ ^ 2 ≤ 12530 * p₁ ^ 3 := by
          linarith only [h1e21, hp2_p3, hp0_sq]
        have hc := mul_le_mul hε2_num ha (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith only [hc, (by positivity : 0 ≤ p₁ ^ 3)])
          (sq_nonneg u)
      have h0 : ε ^ 2 * (72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) + 504 * p₁ ^ 2) <
          (p₁ / 2) * bd ^ 2 := by
        have ha : 72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) + 504 * p₁ ^ 2 ≤
            123 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2) := by
          linarith only [hp2_p3, sq_nonneg p₁, sq_nonneg p₀]
        have hb := mul_le_mul_of_nonneg_left ha hε2_pos.le
        have hC' : 123 * (ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2)) <
            123 * (bd ^ 2 / 4) := by gcongr
        have hc := mul_le_mul_of_nonneg_right (by linarith only [hp₁_lo] : (123 : ℝ) / 4 ≤ p₁ / 2)
          (sq_nonneg bd)
        linarith only [hb, hC', hc,
          show ε ^ 2 * (123 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2)) =
            123 * (ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2)) by ring,
          show 123 * (bd ^ 2 / 4) = ((123 : ℝ) / 4) * bd ^ 2 by ring]
      have hL3 := mul_le_mul_of_nonneg_left hL2 hε2_pos.le
      have hcomb : 4 * W ^ 2 * (ε ^ 2 * adjSC) < 4 * W ^ 2 * (re_p ^ 2 + v * q ^ 2) := by
        linarith only [hL1, hL3, h6, h4, h2, h0, hpoly, hWp_lb,
          show (72 * u ^ 2 + 72) * (ε ^ 2 * adjSC) = ε ^ 2 * ((72 * u ^ 2 + 72) * adjSC) by ring,
          show ε ^ 2 * (94176 * u ^ 6 + (467424 + 1224 * p₁ ^ 2) * u ^ 4 +
              (373248 + 216 * p₁ ^ 3 + 12312 * p₁ ^ 2 + 144 * p₀ ^ 2) * u ^ 2 +
              (72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) + 504 * p₁ ^ 2)) =
            ε ^ 2 * 94176 * u ^ 6 + ε ^ 2 * (467424 + 1224 * p₁ ^ 2) * u ^ 4 +
              ε ^ 2 * (373248 + 216 * p₁ ^ 3 + 12312 * p₁ ^ 2 + 144 * p₀ ^ 2) * u ^ 2 +
              ε ^ 2 * (72 * (3 * p₁ ^ 3 + 147 * p₁ ^ 2 + 2 * p₀ ^ 2) + 504 * p₁ ^ 2) by ring]
      exact lt_of_mul_lt_mul_left hcomb (by positivity)

private lemma modeBlock_poly_domination {p₁ p₃ bd ε u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp₁_lo : 10 ^ 7 ≤ p₁) (hp₁_hi : p₁ ≤ 43 * 10 ^ 6) (hp₃_pos : 0 < p₃) (hp₃_le : p₃ ≤ 3)
    (hbd_pos : 0 < bd) (hp₀_lo : 3 * 10 ^ 6 ≤ p₁ * p₃ - bd) (hp₀_hi : p₁ * p₃ - bd ≤ 10 ^ 8)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 10 ^ (-5 : ℤ))
    (hC_bd : ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * (p₁ * p₃ - bd) ^ 2) < bd ^ 2 / 4)
    (hC_p₀ : ε ^ 2 * (4 * p₁ ^ 3 + 20 * p₁ ^ 2 + 2 * (p₁ * p₃ - bd) ^ 2) <
      (p₁ * p₃ - bd) ^ 2 / 4)
    (hU_bd : ε ^ 2 * 20 * p₁ ≤ bd) :
    let p₀ := p₁ * p₃ - bd
    ε ^ 2 * (12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
        3 * p₁ ^ 2 + 2 * p₀ ^ 2) <
      (u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - (3 * u + p₃) * v) ^ 2 +
        v * (3 * u ^ 2 + 2 * p₃ * u + p₁ - v) ^ 2 := by
  have hp₀_pos : 0 < p₁ * p₃ - bd := by linarith only [hp₀_lo]
  have hε2_le : ε ^ 2 ≤ 10 ^ (-10 : ℤ) := by
    have ha := pow_le_pow_left₀ hε_pos.le hε_le 2
    norm_num at ha ⊢; exact ha
  by_cases hv_lo : v ≤ p₁ / 2
  · by_cases hu_big : p₁ ≤ u ^ 2
    · exact modeBlock_poly_regime0 hu hv hp₁_lo hp₃_pos.le hp₃_le hp₀_pos hp₀_hi hε2_le hv_lo hu_big
    · push Not at hu_big
      dsimp only
      set p₀ := p₁ * p₃ - bd
      set adjSC := 12 * u ^ 4 + 12 * v ^ 2 + 3 * p₁ ^ 2 * u ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * v +
        3 * p₁ ^ 2 + 2 * p₀ ^ 2
      set W := 3 * u + p₃
      set q := 3 * u ^ 2 + 2 * p₃ * u + p₁ - v
      set re_p := u ^ 3 + p₃ * u ^ 2 + p₁ * u + p₀ - W * v
      have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
      have hadj_p₁ : adjSC ≤ 4 * p₁ ^ 3 + 20 * p₁ ^ 2 + 2 * p₀ ^ 2 := by
        have h1 : 12 * u ^ 4 ≤ 12 * p₁ ^ 2 := by
          have ha := pow_le_pow_left₀ (sq_nonneg u) hu_big.le 2
          linarith only [ha, show (u ^ 2) ^ 2 = u ^ 4 by ring]
        have h2 : 12 * v ^ 2 ≤ 3 * p₁ ^ 2 := by
          have ha := pow_le_pow_left₀ hv hv_lo 2
          linarith only [ha, show (p₁ / 2) ^ 2 = p₁ ^ 2 / 4 by ring]
        have h3 : 3 * p₁ ^ 2 * u ^ 2 ≤ 3 * p₁ ^ 3 := by
          have ha := mul_le_mul_of_nonneg_left hu_big.le (by positivity : 0 ≤ 3 * p₁ ^ 2)
          linarith only [ha, show 3 * p₁ ^ 2 * p₁ = 3 * p₁ ^ 3 by ring]
        have h4 : (11 / 10 : ℝ) * p₁ ^ 2 * v ≤ (11 / 20 : ℝ) * p₁ ^ 3 := by
          have ha := mul_le_mul_of_nonneg_left hv_lo (by positivity : 0 ≤ (11 / 10 : ℝ) * p₁ ^ 2)
          linarith only [ha,
            show (11 / 10 : ℝ) * p₁ ^ 2 * (p₁ / 2) = (11 / 20 : ℝ) * p₁ ^ 3 by ring]
        dsimp [adjSC]; linarith only [h1, h2, h3, h4, sq_nonneg p₁, (by positivity : 0 ≤ p₁ ^ 3)]
      by_cases hWv : W * v ≤ p₀ / 2
      · have hre_lb : p₀ / 2 ≤ re_p := by
          have h1 : 0 ≤ u ^ 3 + p₃ * u ^ 2 + p₁ * u := by positivity
          dsimp [re_p]; linarith only [h1, hWv]
        have hp_lb : p₀ ^ 2 / 4 ≤ re_p ^ 2 + v * q ^ 2 := by
          have ha := pow_le_pow_left₀ (by positivity) hre_lb 2
          linarith only [ha, mul_nonneg hv (sq_nonneg q), show (p₀ / 2) ^ 2 = p₀ ^ 2 / 4 by ring]
        exact ((mul_le_mul_of_nonneg_left hadj_p₁ hε2_pos.le).trans_lt hC_p₀).trans_le hp_lb
      · push Not at hWv
        have hu_lt : u < 7000 :=
          lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hu_big.trans_le (by linarith only [hp₁_hi]))
        have hW_le : W ≤ 21003 := by dsimp [W]; linarith only [hu_lt, hp₃_le]
        have hq_lb : p₁ / 2 ≤ q := by
          have h1 : 0 ≤ 3 * u ^ 2 + 2 * p₃ * u := by positivity
          dsimp [q]; linarith only [h1, hv_lo]
        have hWim : p₀ * p₁ ^ 2 / 8 ≤ 21003 * (re_p ^ 2 + v * q ^ 2) := by
          have hq2 := pow_le_pow_left₀ (by positivity) hq_lb 2
          have hvq1 := mul_le_mul_of_nonneg_right hWv.le (sq_nonneg q)
          have hvq2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ p₀ / 2)
          have h21 := mul_le_mul_of_nonneg_right hW_le (mul_nonneg hv (sq_nonneg q))
          linarith only [hvq1, hvq2, h21, (by positivity : 0 ≤ 21003 * re_p ^ 2),
            show (p₀ / 2) * (p₁ / 2) ^ 2 = p₀ * p₁ ^ 2 / 8 by ring,
            show W * v * q ^ 2 = W * (v * q ^ 2) by ring]
        have hadj_ub2 : 21003 * (ε ^ 2 * adjSC) < p₀ * p₁ ^ 2 / 8 := by
          have h1 : 20 * p₁ ^ 2 ≤ p₁ ^ 3 := by nlinarith only [hp₁_lo, sq_nonneg p₁]
          have h3 : adjSC ≤ 5 * (43 * 10 ^ 6) ^ 3 + 2 * (10 ^ 8) ^ 2 := by
            have h4 := pow_le_pow_left₀ (by positivity) hp₁_hi 3
            have h5 := pow_le_pow_left₀ hp₀_pos.le hp₀_hi 2
            linarith only [hadj_p₁, h1, h4, h5, (by positivity : 0 ≤ p₁ ^ 3)]
          have h6 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 hε2_pos.le).trans
            (mul_le_mul_of_nonneg_right hε2_le (by positivity))) (by norm_num : (0 : ℝ) ≤ 21003)
          have h7 : (3 * 10 ^ 6 : ℝ) * (10 ^ 7) ^ 2 / 8 ≤ p₀ * p₁ ^ 2 / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul hp₀_lo
              (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 10 ^ 7) hp₁_lo 2)
              (by positivity) (by positivity)) (by norm_num)
          exact (h6.trans_lt (by norm_num : 21003 * ((10 ^ (-10 : ℤ) : ℝ) *
            (5 * (43 * 10 ^ 6) ^ 3 + 2 * (10 ^ 8) ^ 2)) <
            (3 * 10 ^ 6 : ℝ) * (10 ^ 7) ^ 2 / 8)).trans_le h7
        exact lt_of_mul_lt_mul_left (hadj_ub2.trans_le hWim) (by norm_num)
  · push Not at hv_lo
    exact modeBlock_poly_regime34 hu hv hp₁_lo hp₃_pos hp₃_le hbd_pos hp₀_pos hp₀_hi
      hε_pos hε2_le hC_bd hU_bd hv_lo

private lemma modeBlock_pseudospectrum_leftHalfPlane_of_bounds
    {c₁ c₂ d₃ rho ς ς_lo ς_hi ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 10 ^ (-5 : ℤ))
    (hrho : 0 < rho) (hς : 0 < ς) (hς_lo : ς_lo ≤ ς) (hς_hi : ς ≤ ς_hi) (hς_lo_pos : 0 < ς_lo)
    (hp₁_lo : 10 ^ 7 ≤ -c₁) (hp₁_hi : -c₁ ≤ 43 * 10 ^ 6)
    (hd₃_pos : 0 < d₃) (hp₃_hi : d₃ / ς_lo ≤ 3) (hc₂_ne : c₂ ≠ 0)
    (hp₀_lo : 3 * 10 ^ 6 ≤ (-c₁) * (d₃ / ς_hi) - c₂ ^ 2 / (rho * ς_lo))
    (hp₀_hi : (-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi) ≤ 10 ^ 8)
    (hr : |c₂ / rho| ^ 2 + |c₂ / ς_lo| ^ 2 + 38 ≤ (1 / 10 : ℝ) * (-c₁) ^ 2)
    (hC_bd : ε ^ 2 * (2 * (-c₁) ^ 3 + 90 * (-c₁) ^ 2 +
        2 * ((-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi)) ^ 2) <
      (c₂ ^ 2 / (rho * ς_hi)) ^ 2 / 4)
    (hC_p₀ : ε ^ 2 * (4 * (-c₁) ^ 3 + 20 * (-c₁) ^ 2 +
        2 * ((-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi)) ^ 2) <
      ((-c₁) * (d₃ / ς_hi) - c₂ ^ 2 / (rho * ς_lo)) ^ 2 / 4)
    (hU_bd : ε ^ 2 * 20 * (-c₁) ≤ c₂ ^ 2 / (rho * ς_hi)) :
    ∀ z ∈ (quasicrystalModeBlock c₁ c₂ (-d₃ / ς) rho ς).toComplex.pseudospectrum ε, z.re < 0 := by
  set p₁ := -c₁; set p₃ := -(-d₃ / ς); set bd := c₂ ^ 2 / (rho * ς); set p₀ := p₁ * p₃ - bd
  have hς_hi_pos : 0 < ς_hi := lt_of_lt_of_le hς_lo_pos (hς_lo.trans hς_hi)
  have hp₁_pos : 0 < p₁ := by linarith
  have hp₃_eq : p₃ = d₃ / ς := by dsimp [p₃]; ring
  have hp₃_pos : 0 < p₃ := hp₃_eq ▸ div_pos hd₃_pos hς
  have hp₃_le : p₃ ≤ 3 :=
    (hp₃_eq ▸ div_le_div_of_nonneg_left hd₃_pos.le hς_lo_pos hς_lo).trans hp₃_hi
  have hp₃_lo : d₃ / ς_hi ≤ p₃ := hp₃_eq ▸ div_le_div_of_nonneg_left hd₃_pos.le hς hς_hi
  have hp₃_hi2 : p₃ ≤ d₃ / ς_lo := hp₃_eq ▸ div_le_div_of_nonneg_left hd₃_pos.le hς_lo_pos hς_lo
  have hbd_pos : 0 < bd := div_pos (sq_pos_of_ne_zero hc₂_ne) (mul_pos hrho hς)
  have hbd_lo : c₂ ^ 2 / (rho * ς_hi) ≤ bd := div_le_div_of_nonneg_left (sq_nonneg c₂)
    (mul_pos hrho hς) (mul_le_mul_of_nonneg_left hς_hi hrho.le)
  have hbd_hi : bd ≤ c₂ ^ 2 / (rho * ς_lo) := div_le_div_of_nonneg_left (sq_nonneg c₂)
    (mul_pos hrho hς_lo_pos) (mul_le_mul_of_nonneg_left hς_lo hrho.le)
  have hp₀_min_le : (-c₁) * (d₃ / ς_hi) - c₂ ^ 2 / (rho * ς_lo) ≤ p₀ := by
    have := mul_le_mul_of_nonneg_left hp₃_lo hp₁_pos.le; dsimp [p₀]; linarith
  have hp₀_le_max : p₀ ≤ (-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi) := by
    have := mul_le_mul_of_nonneg_left hp₃_hi2 hp₁_pos.le; dsimp [p₀]; linarith
  have hp₀_lb : 3 * 10 ^ 6 ≤ p₀ := hp₀_lo.trans hp₀_min_le
  have hp₀_ub : p₀ ≤ 10 ^ 8 := hp₀_le_max.trans hp₀_hi
  have hp₀_pos : 0 < p₀ := by linarith
  have hr₂_sq : |c₂ / ς| ^ 2 ≤ |c₂ / ς_lo| ^ 2 := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_div, abs_div, abs_of_pos hς, abs_of_pos hς_lo_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg c₂) hς_lo_pos hς_lo
  have hr_bd : |c₂ / rho| ^ 2 + |c₂ / ς| ^ 2 + 38 ≤ (1 / 10 : ℝ) * p₁ ^ 2 := by linarith
  have hr2_bd : |c₂ / rho| ^ 2 + |c₂ / ς| ^ 2 + 18 ≤ p₁ ^ 2 := by linarith [sq_nonneg p₁]
  have hp₀_sq_le := pow_le_pow_left₀ hp₀_pos.le hp₀_le_max 2
  have hp₀_sq_ge := pow_le_pow_left₀ (by linarith [hp₀_lo]) hp₀_min_le 2
  have hbd_sq_ge : (c₂ ^ 2 / (rho * ς_hi)) ^ 2 ≤ bd ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (sq_nonneg c₂) (mul_pos hrho hς_hi_pos).le) hbd_lo 2
  have hC_bd' : ε ^ 2 * (2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2) < bd ^ 2 / 4 := by
    have ha := mul_le_mul_of_nonneg_left (by linarith only [hp₀_sq_le] :
      2 * p₁ ^ 3 + 90 * p₁ ^ 2 + 2 * p₀ ^ 2 ≤ 2 * (-c₁) ^ 3 + 90 * (-c₁) ^ 2 +
        2 * ((-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi)) ^ 2) (sq_nonneg ε)
    linarith only [ha, hC_bd, hbd_sq_ge]
  have hC_p₀' : ε ^ 2 * (4 * p₁ ^ 3 + 20 * p₁ ^ 2 + 2 * p₀ ^ 2) < p₀ ^ 2 / 4 := by
    have ha := mul_le_mul_of_nonneg_left (by linarith only [hp₀_sq_le] :
      4 * p₁ ^ 3 + 20 * p₁ ^ 2 + 2 * p₀ ^ 2 ≤ 4 * (-c₁) ^ 3 + 20 * (-c₁) ^ 2 +
        2 * ((-c₁) * (d₃ / ς_lo) - c₂ ^ 2 / (rho * ς_hi)) ^ 2) (sq_nonneg ε)
    linarith only [ha, hC_p₀, hp₀_sq_ge]
  intro z hz; by_contra! hre
  have hdom := modeBlock_poly_domination (u := z.re) (v := z.im ^ 2) hre (sq_nonneg z.im)
    hp₁_lo hp₁_hi hp₃_pos hp₃_le hbd_pos (by dsimp [p₀] at hp₀_lb; linarith)
    (by dsimp [p₀] at hp₀_ub; linarith) hε_pos hε_le (by dsimp [p₀] at hC_bd'; exact hC_bd')
    (by dsimp [p₀] at hC_p₀'; exact hC_p₀') (hU_bd.trans hbd_lo)
  have hp_sq := modeBlock_normSq_charpoly c₁ c₂ (-d₃ / ς) rho ς z
  have hfrob := modeBlockAdj_frob_le_coarse (by ring) hp₁_pos.le hp₃_pos.le hp₃_le
    hr_bd hr2_bd z
  have hp_pos : 0 < ‖Polynomial.aeval z
      (quasicrystalModeBlock c₁ c₂ (-d₃ / ς) rho ς).charpoly‖ ^ 2 := by
    rw [hp_sq]
    exact (by positivity : 0 ≤ ε ^ 2 * (12 * z.re ^ 4 + 12 * (z.im ^ 2) ^ 2 +
      3 * p₁ ^ 2 * z.re ^ 2 + (11 / 10 : ℝ) * p₁ ^ 2 * z.im ^ 2 +
      3 * p₁ ^ 2 + 2 * p₀ ^ 2)).trans_lt hdom
  have hp_ne : Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ (-d₃ / ς) rho ς).charpoly ≠ 0 :=
    fun h ↦ by simp [h] at hp_pos
  have hbound : ε ^ 2 *
      (∑ i : Fin 3, ∑ j : Fin 3, ‖modeBlockAdj c₁ c₂ (-d₃ / ς) rho ς z i j‖ ^ 2) ≤
      ‖Polynomial.aeval z (quasicrystalModeBlock c₁ c₂ (-d₃ / ς) rho ς).charpoly‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hfrob (sq_nonneg ε), hdom, hp_sq]
  exact not_mem_pseudospectrum_modeBlock_of_adj hε_pos z hp_ne hbound hz

private lemma alPdMn_pseudospectrum_split (chiGPa k0GPa ς : ℝ) {n : Vec3} (hn : ‖n‖ = 1)
    (ε : ℝ) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let c₁L := -((10 ^ 9 : ℝ) * 215 / 5100)
    let c₁T := -((10 ^ 9 : ℝ) * 65 / 5100)
    let c₂ := -((10 ^ 9 : ℝ) * chiGPa)
    let d₃L := (10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)
    let d₃T := (10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)
    A.toComplex.pseudospectrum ε =
      (quasicrystalModeBlock c₁L c₂ (-d₃L / ς) 5100 ς).toComplex.pseudospectrum ε ∪
      (quasicrystalModeBlock c₁T c₂ (-d₃T / ς) 5100 ς).toComplex.pseudospectrum ε := by
  have hs := (waveMatrix9Complete_spectral_and_pseudospectrum_split
    ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
    ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
    5100 ς 1 hn ε).2.2.2.2
  dsimp only at hs ⊢
  rw [alPdMnWaveMatrix9Complete_def]
  simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
    alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero]
  have hL : quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
      (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς =
      quasicrystalModeBlock
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) / 5100))
        (-(1 ^ 2) * ((10 ^ 9 : ℝ) * chiGPa + 0))
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * (198 / 10000) +
          (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς)) 5100 ς := by congr 1 <;> ring
  have hT : quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) (-((10 ^ 9 : ℝ) * chiGPa))
      (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς =
      quasicrystalModeBlock (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 65) / 5100))
        (-(1 ^ 2) * ((10 ^ 9 : ℝ) * chiGPa))
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) + (10 ^ 9 : ℝ) * k0GPa / 1 ^ 2) / ς))
        5100 ς := by congr 1 <;> ring
  rw [hL, hT]; exact hs

/-- **Errata Note 6** (`MB_DLP_PMM.tex`, line 991): at $\chi = 0.1\ \mathrm{GPa}$, $\phi = 19$,
and $\varepsilon = 10^{-6}$, the complex $\varepsilon$-pseudospectrum $\sigma_\varepsilon(A)$
crosses into the open right half-plane (witnessed at $z = 10^{-3} + i\sqrt{215 \cdot 10^9 /
5100}$), so $\alpha_{10^{-6}}(A) > 0$. -/
theorem alPdMn_chi01_phi19_complexPseudospectrum_eps_1e6_crosses {n : Vec3} (hn : ‖n‖ = 1) :
    let A := alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 19) 1 n
    (∃ z : ℂ, 0 < z.re ∧ z ∈ A.toComplex.pseudospectrum (10 ^ (-6 : ℤ))) ∧
      0 < A.toComplex.pseudospectralAbscissa (10 ^ (-6 : ℤ)) := by
  dsimp only
  set ς := Real.exp 19; have hς_pos : 0 < ς := Real.exp_pos 19
  obtain ⟨hς_lo, hς_hi⟩ := exp19_bounds_ps
  set c₁ : ℝ := -((10 ^ 9 : ℝ) * 215 / 5100); set c₂ : ℝ := -((10 ^ 9 : ℝ) * (1 / 10))
  set d₃ : ℝ := (10 ^ 9 : ℝ) * (638 / 10000); set c₃ : ℝ := -d₃ / ς
  set M_L := quasicrystalModeBlock c₁ c₂ c₃ 5100 ς
  set p₁ : ℝ := (10 ^ 9 : ℝ) * 215 / 5100; set p₃ : ℝ := d₃ / ς
  set bd : ℝ := c₂ ^ 2 / (5100 * ς); set x : ℝ := 1 / 1000
  set y : ℝ := Real.sqrt p₁; set z : ℂ := ⟨x, y⟩
  have hp₁_pos : 0 < p₁ := by norm_num [p₁]
  have hy_sq : y ^ 2 = p₁ := Real.sq_sqrt hp₁_pos.le
  have hε : (0 : ℝ) < 10 ^ (-6 : ℤ) := by positivity
  have hp_sq : ‖Polynomial.aeval z M_L.charpoly‖ ^ 2 =
      (x ^ 3 + p₃ * x ^ 2 - 2 * p₁ * x - bd) ^ 2 + p₁ * (3 * x ^ 2 + 2 * p₃ * x) ^ 2 := by
    have h1 := modeBlock_normSq_charpoly c₁ c₂ c₃ 5100 ς z
    dsimp only at h1
    rw [show -c₁ = p₁ by dsimp [c₁, p₁]; ring, show -c₃ = p₃ by dsimp [c₃, p₃]; ring] at h1
    change ‖Polynomial.aeval z M_L.charpoly‖ ^ 2 = _ at h1
    rw [h1, show z.re = x from rfl, show z.im = y from rfl, hy_sq]; ring
  have hp₃_lo : (0 : ℝ) < p₃ := div_pos (by norm_num [d₃]) hς_pos
  have hp₃_hi : p₃ ≤ 4 / 10 := by dsimp [p₃, d₃]; rw [div_le_iff₀ hς_pos]; linarith
  have hbd_pos : 0 < bd :=
    div_pos (sq_pos_of_ne_zero (by norm_num [c₂])) (mul_pos (by norm_num) hς_pos)
  have hbd_hi : bd ≤ 12000 := by
    dsimp [bd, c₂]; rw [div_le_iff₀ (mul_pos (by norm_num) hς_pos)]; linarith
  have hp_ub : ‖Polynomial.aeval z M_L.charpoly‖ ^ 2 ≤ 10 ^ 10 + 100 := by
    rw [hp_sq]
    have hre1 : -100000 ≤ x ^ 3 + p₃ * x ^ 2 - 2 * p₁ * x - bd := by
      dsimp [x, p₁]; linarith [hp₃_lo, hbd_hi]
    have hre2 : x ^ 3 + p₃ * x ^ 2 - 2 * p₁ * x - bd ≤ 0 := by
      dsimp [x, p₁]; linarith [hp₃_hi, hbd_pos]
    have hre_sq : (x ^ 3 + p₃ * x ^ 2 - 2 * p₁ * x - bd) ^ 2 ≤ 10 ^ 10 := by nlinarith
    have him2 : 3 * x ^ 2 + 2 * p₃ * x ≤ 1 / 1000 := by dsimp [x]; linarith [hp₃_hi]
    have him_sq : p₁ * (3 * x ^ 2 + 2 * p₃ * x) ^ 2 ≤ 100 := by
      have ha := pow_le_pow_left₀ (by dsimp [x]; positivity) him2 2
      dsimp [p₁] at *; nlinarith
    linarith
  set vRaw : Vec3C := WithLp.toLp 2 ![z * (z - (c₃ : ℂ)),
    (c₁ : ℂ) * (z - (c₃ : ℂ)) + ((c₂ / 5100 : ℝ) : ℂ) * ((c₂ / ς : ℝ) : ℂ),
    ((c₂ / ς : ℝ) : ℂ) * z]
  have hv_lb : p₁ ^ 3 ≤ ‖vRaw‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h1 : ‖vRaw.ofLp 1‖ ^ 2 = (p₁ * x + (p₁ * p₃ - bd)) ^ 2 + p₁ ^ 2 * y ^ 2 := by
      dsimp [vRaw]; rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
      rw [show z.re = x from rfl, show z.im = y from rfl, show c₁ = -p₁ from rfl,
        show c₃ = -p₃ by dsimp [c₃, p₃]; ring]
      dsimp [z] at *; rw [show (c₂ / 5100) * (c₂ / ς) = bd by dsimp [bd]; ring]; ring
    have h1_ge : p₁ ^ 3 ≤ ‖vRaw.ofLp 1‖ ^ 2 := by
      rw [h1, hy_sq]; nlinarith [sq_nonneg (p₁ * x + (p₁ * p₃ - bd))]
    nlinarith [sq_nonneg ‖vRaw.ofLp 0‖, sq_nonneg ‖vRaw.ofLp 2‖]
  have hv0 : vRaw ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hv_lb; linarith [pow_pos hp₁_pos 3]
  have hlt_sq : ‖Polynomial.aeval z M_L.charpoly‖ ^ 2 < ((10 ^ (-6 : ℤ) : ℝ) * ‖vRaw‖) ^ 2 := by
    have h1 : (10 ^ 10 + 100 : ℝ) < (10 ^ (-6 : ℤ) : ℝ) ^ 2 * p₁ ^ 3 := by dsimp [p₁]; norm_num
    nlinarith [hp_ub, hv_lb]
  have hz_ML : z ∈ M_L.toComplex.pseudospectrum (10 ^ (-6 : ℤ)) :=
    quasicrystalModeBlock_mem_pseudospectrum_of_col0 hε z hv0
      (lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq)
  have hsp := alPdMn_pseudospectrum_split (1 / 10) 0 ς hn (10 ^ (-6 : ℤ))
  dsimp only at hsp; rw [alPdMnWaveMatrix9Complete_zero] at hsp
  have hML_eq : quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) (-((10 ^ 9 : ℝ) * (1 / 10)))
      (-((10 ^ 9 : ℝ) * (638 / 10000 + 0)) / ς) 5100 ς = M_L := by
    dsimp [M_L, c₁, c₂, c₃, d₃]; congr 1; ring
  have hz_A : z ∈ (alPdMnWaveMatrix9Dissipative (1 / 10) 0 ς 1 n).toComplex.pseudospectrum
      (10 ^ (-6 : ℤ)) := by rw [hsp, hML_eq]; exact Set.mem_union_left _ hz_ML
  have hz_re : (0 : ℝ) < z.re := by dsimp [z, x]; norm_num
  exact ⟨⟨z, hz_re, hz_A⟩, hz_re.trans_le (Matrix.re_le_pseudospectralAbscissa hz_A)⟩

private lemma eps_sq_mul_lt {ε εmax A B : ℝ} (hε : 0 ≤ ε) (hε_le : ε ≤ εmax) (hA : 0 ≤ A)
    (hlt : εmax ^ 2 * A < B) : ε ^ 2 * A < B :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hε_le 2) hA).trans_lt hlt

private lemma eps_sq_mul20_le {ε εmax A B : ℝ} (hε : 0 ≤ ε) (hε_le : ε ≤ εmax) (hA : 0 ≤ A)
    (hle : εmax ^ 2 * 20 * A ≤ B) : ε ^ 2 * 20 * A ≤ B :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hε_le 2) (by norm_num)) hA).trans hle

private lemma alPdMn_complexPseudospectrum_leftHalfPlane_of_nonpos {chiGPa k0GPa ς ε : ℝ}
    (hε_np : ε ≤ 0) {n : Vec3} :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    (∀ z ∈ A.toComplex.pseudospectrum ε, z.re < 0) ∧
      A.toComplex.pseudospectralAbscissa ε ≤ 0 ∧
      structuredPseudospectralAbscissa 5100 ς A ε ≤ 0 :=
  ⟨fun z hz ↦ False.elim (by rwa [Matrix.pseudospectrum_of_nonpos _ hε_np] at hz),
    by rw [Matrix.pseudospectralAbscissa_of_nonpos _ hε_np],
    by rw [structuredPseudospectralAbscissa_of_nonpos 5100 ς _ hε_np]⟩

private lemma alPdMn_complexPseudospectrum_leftHalfPlane_of_block_bounds
    {chiGPa k0GPa ς ε : ℝ} (hε_pos : 0 < ε) {n : Vec3} (hn : ‖n‖ = 1)
    (hL : ∀ z ∈ (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100))
        (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (638 / 10000 + k0GPa)) / ς) 5100 ς).toComplex.pseudospectrum ε,
      z.re < 0)
    (hT : ∀ z ∈ (quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100))
        (-((10 ^ 9 : ℝ) * chiGPa))
        (-((10 ^ 9 : ℝ) * (44 / 1000 + k0GPa)) / ς) 5100 ς).toComplex.pseudospectrum ε,
      z.re < 0) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    (∀ z ∈ A.toComplex.pseudospectrum ε, z.re < 0) ∧
      A.toComplex.pseudospectralAbscissa ε ≤ 0 ∧
      structuredPseudospectralAbscissa 5100 ς A ε ≤ 0 := by
  dsimp only
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  have hsp := alPdMn_pseudospectrum_split chiGPa k0GPa ς hn ε
  dsimp only at hsp
  have hz_lt : ∀ z ∈ A.toComplex.pseudospectrum ε, z.re < 0 := fun z hz ↦ by
    rw [hsp] at hz; exact hz.elim (hL z) (hT z)
  have habs : A.toComplex.pseudospectralAbscissa ε ≤ 0 := by
    rw [Matrix.pseudospectralAbscissa_def]
    exact csSup_le ((A.toComplex.nonempty_pseudospectrum hε_pos).image Complex.re)
      (by rintro _ ⟨z, hz, rfl⟩; exact (hz_lt z hz).le)
  exact ⟨hz_lt, habs, (robust_stability_of_pseudospectralAbscissa_nonpos 5100 ς A ε habs).1⟩

/-- **Repaired Section 7.3 complex pseudospectral stability** (`MB_DLP_PMM.tex`, line 991): at
$\chi = 0.1\ \mathrm{GPa}$, $\phi = 19$, for all perturbations $\varepsilon \le 10^{-8}$ (covering
IEEE-754 double machine precision $\approx 2.22 \times 10^{-16}$), $\sigma_\varepsilon(A)
\subseteq \{\Re z < 0\}$, hence $\alpha_\varepsilon(A) \le 0$ and
$\alpha_\varepsilon^{\mathrm{Str}}(A) \le 0$. -/
theorem alPdMn_chi01_phi19_complexPseudospectrum_leftHalfPlane_of_le_1e8 {n : Vec3} (hn : ‖n‖ = 1)
    {ε : ℝ} (hε : ε ≤ 10 ^ (-8 : ℤ)) :
    let A := alPdMnWaveMatrix9Dissipative (1 / 10) 0 (Real.exp 19) 1 n
    (∀ z ∈ A.toComplex.pseudospectrum ε, z.re < 0) ∧
      A.toComplex.pseudospectralAbscissa ε ≤ 0 ∧
      structuredPseudospectralAbscissa 5100 (Real.exp 19) A ε ≤ 0 := by
  dsimp only
  set ς := Real.exp 19
  rcases le_or_gt ε 0 with hε_np | hε_pos
  · have h := alPdMn_complexPseudospectrum_leftHalfPlane_of_nonpos
      (chiGPa := 1 / 10) (k0GPa := 0) (ς := ς) hε_np (n := n)
    dsimp only at h; rwa [alPdMnWaveMatrix9Complete_zero] at h
  · have hε_le5 : ε ≤ 10 ^ (-5 : ℤ) := hε.trans (by norm_num)
    have hς_pos : 0 < ς := Real.exp_pos 19
    obtain ⟨hς_lo, hς_hi⟩ := exp19_bounds_ps
    have hmain := alPdMn_complexPseudospectrum_leftHalfPlane_of_block_bounds
      (chiGPa := 1 / 10) (k0GPa := 0) (ς := ς) hε_pos hn
      (modeBlock_pseudospectrum_leftHalfPlane_of_bounds hε_pos hε_le5 (by norm_num) hς_pos
        hς_lo hς_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul20_le hε_pos.le hε (by norm_num) (by norm_num)))
      (modeBlock_pseudospectrum_leftHalfPlane_of_bounds hε_pos hε_le5 (by norm_num) hς_pos
        hς_lo hς_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul20_le hε_pos.le hε (by norm_num) (by norm_num)))
    dsimp only at hmain; rwa [alPdMnWaveMatrix9Complete_zero] at hmain

/-- **Section 7.4 complex pseudospectral stability** (`MB_DLP_PMM.tex`, line 1092): at
$\chi = 1.5\ \mathrm{GPa}$, $k_0 = 10^{-3}\ \mathrm{GPa/m^2}$, $\phi = 17$, for all
$\varepsilon \le 10^{-5}$ (covering machine precision), $\sigma_\varepsilon(A) \subseteq
\{\Re z < 0\}$, hence $\alpha_\varepsilon(A) \le 0$ and $\alpha_\varepsilon^{\mathrm{Str}}(A)
\le 0$. -/
theorem alPdMn_chi15_k0001_phi17_complexPseudospectrum_leftHalfPlane {n : Vec3} (hn : ‖n‖ = 1)
    {ε : ℝ} (hε : ε ≤ 10 ^ (-5 : ℤ)) :
    let A := alPdMnWaveMatrix9Complete (3 / 2) 0 (1 / 1000) (Real.exp 17) 1 n
    (∀ z ∈ A.toComplex.pseudospectrum ε, z.re < 0) ∧
      A.toComplex.pseudospectralAbscissa ε ≤ 0 ∧
      structuredPseudospectralAbscissa 5100 (Real.exp 17) A ε ≤ 0 := by
  dsimp only
  set ς := Real.exp 17
  rcases le_or_gt ε 0 with hε_np | hε_pos
  · exact alPdMn_complexPseudospectrum_leftHalfPlane_of_nonpos hε_np
  · have hς_pos : 0 < ς := Real.exp_pos 17
    obtain ⟨hς_lo, hς_hi⟩ := exp17_bounds_ps
    exact alPdMn_complexPseudospectrum_leftHalfPlane_of_block_bounds
      (chiGPa := 3 / 2) (k0GPa := 1 / 1000) (ς := ς) hε_pos hn
      (modeBlock_pseudospectrum_leftHalfPlane_of_bounds hε_pos hε (by norm_num) hς_pos
        hς_lo hς_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul20_le hε_pos.le hε (by norm_num) (by norm_num)))
      (modeBlock_pseudospectrum_leftHalfPlane_of_bounds hε_pos hε (by norm_num) hς_pos
        hς_lo hς_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul_lt hε_pos.le hε (by norm_num) (by norm_num))
        (eps_sq_mul20_le hε_pos.le hε (by norm_num) (by norm_num)))

/-! ### Part 3: Structured Pseudospectrum Instability vs. Spectral Stability -/

/-- Exact critical pure-$E_3$ destabilization operator $2$-norm threshold
$\varepsilon_{\mathrm{crit}}(\chi, k_0, \varsigma) = ((0.044 + k_0 - \chi^2 / 65)\cdot 10^9) /
\varsigma$ for `alPdMnWaveMatrix9Complete`. -/
def pureE3CriticalThreshold (chiGPa k0GPa ς : ℝ) : ℝ :=
  ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 / ς

theorem pureE3CriticalThreshold_def (chiGPa k0GPa ς : ℝ) :
    pureE3CriticalThreshold chiGPa k0GPa ς =
      ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 / ς := by rfl

@[simp]
theorem pureE3CriticalThreshold_apply (chiGPa k0GPa ς : ℝ) :
    pureE3CriticalThreshold chiGPa k0GPa ς =
      ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 / ς := by rfl

private lemma alPdMn_add_pureE3_eq (chiGPa k0GPa ς c : ℝ) (hς : 0 < ς) (n : Vec3) :
    alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n +
        structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3)) =
      alPdMnWaveMatrix9Complete chiGPa 0 (k0GPa - c / 10 ^ 9) ς 1 n := by
  have hsplit := waveMatrix9Complete_add_perturbation
    ((10 ^ 9 : ℝ) * 85) 0 ((10 ^ 9 : ℝ) * 65) 0 ((10 ^ 9 : ℝ) * (44 / 1000)) 0
    ((10 ^ 9 : ℝ) * (198 / 10000)) 0 ((10 ^ 9 : ℝ) * chiGPa) 0 0 0
    ((10 ^ 9 : ℝ) * k0GPa) (-c) 5100 ς 1 n (by norm_num) hς.ne' one_ne_zero
  have he1 : perturbationE1 0 0 1 n = 0 := by rw [perturbationE1_def]; simp
  have he2 : perturbationE2 0 0 1 n = 0 := by rw [perturbationE2_def, waveK2_def]; simp
  have he3 : perturbationE3 0 0 (-c) 1 n = c • (1 : Mat3) := by
    rw [perturbationE3_def]; simp
  have hk0 : (10 ^ 9 : ℝ) * k0GPa + (-c) = (10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9) := by ring
  rw [he1, he2, he3, hk0] at hsplit
  simp only [add_zero, alPdMnWaveMatrix9Complete_def, alPdMnSIModuli_lam, alPdMnSIModuli_mu,
    alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_chi, alPdMnSIModuli_alpha,
    alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero] at hsplit ⊢
  exact hsplit.symm

private lemma l2_opNorm_pureE3_le {ς c : ℝ} (hς : 0 < ς) :
    ‖structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3))‖ ≤ |c| / ς := by
  rw [l2_opNorm_structuredPerturbation_E3, abs_div, abs_one, abs_of_pos hς, norm_smul,
    Real.norm_eq_abs, one_div]
  calc ς⁻¹ * (|c| * ‖(1 : Mat3)‖) ≤ ς⁻¹ * (|c| * 1) := by
        gcongr; exact Matrix.l2_opNorm_one_le
    _ = |c| / ς := by rw [mul_one, ← div_eq_inv_mul]

/-- Any pure-$E_3$ scalar perturbation $E = \mathrm{structuredPerturbation}\ 5100\ \varsigma\ 0\ 0\
(c I)$ with $|c| / \varsigma < \varepsilon$ and $c > (0.044 + k_0 - \chi^2 / 65) \cdot 10^9$
is admissible and shifts a real eigenvalue into $(0, +\infty)$, forcing $0 <
\alpha_\varepsilon^{\mathrm{Str}}(A)$. -/
theorem alPdMn_pureE3_structured_instability {chiGPa k0GPa ς c ε : ℝ} (hς : 0 < ς)
    {n : Vec3} (hn : ‖n‖ = 1) (hε : |c| / ς < ε)
    (hc : ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 < c) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let E := structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3))
    IsAdmissibleStructuredPerturbation 5100 ς ε E ∧
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (A + E).toComplex) ∧
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A ε) ∧
      0 < structuredPseudospectralAbscissa 5100 ς A ε := by
  dsimp only
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set E := structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3))
  have hE_adm : IsAdmissibleStructuredPerturbation 5100 ς ε E :=
    (isAdmissibleStructuredPerturbation_iff).mpr
      ⟨(l2_opNorm_pureE3_le hς).trans_lt hε, 0, 0, c • (1 : Mat3), Matrix.isSymm_zero,
        Matrix.isSymm_zero, Matrix.isSymm_one.smul c, rfl⟩
  have hsum : A + E = alPdMnWaveMatrix9Complete chiGPa 0 (k0GPa - c / 10 ^ 9) ς 1 n :=
    alPdMn_add_pureE3_eq chiGPa k0GPa ς c hς n
  set c₁T : ℝ := -((10 ^ 9 : ℝ) * 65 / 5100)
  set c₂ : ℝ := -((10 ^ 9 : ℝ) * chiGPa)
  set c₃T : ℝ := -((10 ^ 9 : ℝ) * (44 / 1000 + (k0GPa - c / 10 ^ 9))) / ς
  have hc_const : c₁T * c₃T - c₂ ^ 2 / (5100 * ς) < 0 := by
    have hid : c₁T * c₃T - c₂ ^ 2 / (5100 * ς) =
        ((10 ^ 9 : ℝ) * 65 / (5100 * ς)) *
          (((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 - c) := by
      dsimp [c₁T, c₂, c₃T]; ring
    rw [hid]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hc)
  obtain ⟨r, hr_pos, hr_spec⟩ := quasicrystalModeBlock_exists_pos_root_of_neg_const hc_const
  have hsp := (waveMatrix9Complete_spectral_and_pseudospectrum_split
    ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
    ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0
    ((10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9)) 5100 ς 1 hn 1).2.1
  have hMT : quasicrystalModeBlock c₁T c₂ c₃T 5100 ς =
      quasicrystalModeBlock (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 65) / 5100))
        (-(1 ^ 2) * ((10 ^ 9 : ℝ) * chiGPa))
        (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) +
          (10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9) / 1 ^ 2) / ς)) 5100 ς := by
    dsimp [c₁T, c₂, c₃T]; congr 1 <;> ring
  have hr_AE : (r : ℂ) ∈ spectrum ℂ (A + E).toComplex := by
    rw [hsum, alPdMnWaveMatrix9Complete_def]
    simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta, alPdMnSIModuli_gamma,
      alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0, alPdMnRho_eq, mul_zero]
    rw [hsp, ← hMT]; exact Set.mem_union_right _ hr_spec
  have hr_ps : (r : ℂ) ∈ structuredPseudospectrum 5100 ς A ε :=
    mem_structuredPseudospectrum_iff.mpr ⟨E, hE_adm, hr_AE⟩
  have hr_abs : 0 < structuredPseudospectralAbscissa 5100 ς A ε := by
    have h1 := re_le_structuredPseudospectralAbscissa hr_ps
    simp only [Complex.ofReal_re] at h1; linarith
  exact ⟨hE_adm, ⟨r, hr_pos, hr_AE⟩, ⟨r, hr_pos, hr_ps⟩, hr_abs⟩

/-- Exact pure-$E_3$ stability thresholds for `alPdMnWaveMatrix9Complete`: Hurwitz stability holds
iff $c < \varsigma\,\varepsilon_{\mathrm{crit}}$ (for $\chi \neq 0$), spectral stability holds iff
$c \le \varsigma\,\varepsilon_{\mathrm{crit}}$, and $\varepsilon_{\mathrm{crit}}$ is strictly
increasing in $k_0$ and strictly decreasing in $\chi \ge 0$ (`Section 7.4`). -/
theorem alPdMn_pureE3_stability_threshold_iff {chiGPa k0GPa ς c : ℝ}
    (hς : 0 < ς) {n : Vec3} (hn : ‖n‖ = 1)
    (hstab : chiGPa ^ 2 < 65 * (44 / 1000 + k0GPa)) :
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let E := structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3))
    let cCrit := ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9
    (chiGPa ≠ 0 → ((A + E).IsHurwitzStable ↔ c < cCrit)) ∧
      (IsSpectrallyStable (A + E) ↔ c ≤ cCrit) ∧
      (∀ k0' : ℝ, k0GPa < k0' →
        pureE3CriticalThreshold chiGPa k0GPa ς < pureE3CriticalThreshold chiGPa k0' ς) ∧
      (0 ≤ chiGPa → ∀ chi' : ℝ, chiGPa < chi' →
        pureE3CriticalThreshold chi' k0GPa ς < pureE3CriticalThreshold chiGPa k0GPa ς) := by
  dsimp only
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set E := structuredPerturbation 5100 ς 0 0 (c • (1 : Mat3))
  set cCrit := ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9
  have hsum : A + E = alPdMnWaveMatrix9Complete chiGPa 0 (k0GPa - c / 10 ^ 9) ς 1 n :=
    alPdMn_add_pureE3_eq chiGPa k0GPa ς c hς n
  have hmono_k0 : ∀ k0' : ℝ, k0GPa < k0' →
      pureE3CriticalThreshold chiGPa k0GPa ς < pureE3CriticalThreshold chiGPa k0' ς := fun k0' hk ↦
    div_lt_div_of_pos_right (by nlinarith) hς
  have hanti_chi : 0 ≤ chiGPa → ∀ chi' : ℝ, chiGPa < chi' →
      pureE3CriticalThreshold chi' k0GPa ς < pureE3CriticalThreshold chiGPa k0GPa ς := by
    intro h0 chi' hlt
    have hsq : chiGPa ^ 2 < chi' ^ 2 := by nlinarith only [h0, hlt]
    exact div_lt_div_of_pos_right (by linarith only [hsq]) hς
  have hzTL (c' : ℝ)
      (hc'_pos : 0 < chiGPa ^ 2 ∨ chiGPa ^ 2 < 65 * (44 / 1000 + (k0GPa - c' / 10 ^ 9)))
      (hc' : chiGPa ^ 2 ≤ 65 * (44 / 1000 + (k0GPa - c' / 10 ^ 9))) :
      0 < (alPdMnSIModuli chiGPa 0 (k0GPa - c' / 10 ^ 9)).zeta +
        (alPdMnSIModuli chiGPa 0 (k0GPa - c' / 10 ^ 9)).k0 / 1 ^ 2 ∧
      0 < (alPdMnSIModuli chiGPa 0 (k0GPa - c' / 10 ^ 9)).zeta +
        (alPdMnSIModuli chiGPa 0 (k0GPa - c' / 10 ^ 9)).gamma +
        (alPdMnSIModuli chiGPa 0 (k0GPa - c' / 10 ^ 9)).k0 / 1 ^ 2 := by
    rcases hc'_pos with h | h <;> exact
      ⟨by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_k0]; nlinarith,
       by rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_k0]; nlinarith⟩
  have hinst_gt (hc_gt : cCrit < c) :
      ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (A + E).toComplex :=
    (alPdMn_pureE3_structured_instability hς hn (ε := |c| / ς + 1) (lt_add_one _) hc_gt).2.1
  have hhurw : chiGPa ≠ 0 → ((A + E).IsHurwitzStable ↔ c < cCrit) := fun hchi_ne ↦ by
    have hlt_iff : c < cCrit ↔ chiGPa ^ 2 < 65 * (44 / 1000 + (k0GPa - c / 10 ^ 9)) := by
      dsimp [cCrit]; constructor <;> intro h <;> linarith
    constructor
    · intro hH; by_contra! hc_ge
      rcases eq_or_lt_of_le hc_ge with rfl | hc_gt
      · obtain ⟨hzT, hzL⟩ := hzTL cCrit (Or.inl (sq_pos_of_ne_zero hchi_ne))
          (by dsimp [cCrit]; nlinarith)
        rw [hsum, alPdMnWaveMatrix9Complete_def,
          waveMatrix9Complete_isHurwitzStable_iff (by norm_num) hς one_ne_zero hzT hzL hn] at hH
        simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
          alPdMnSIModuli_zeta, alPdMnSIModuli_k0, mul_zero, add_zero, one_pow, div_one] at hH
        exact (lt_irrefl cCrit (hlt_iff.mpr (by nlinarith [hH.2.2.1]))).elim
      · obtain ⟨r, hr_pos, hr_spec⟩ := hinst_gt hc_gt
        have hre : (r : ℂ).re < 0 :=
          ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hH).trans_le'
            (Matrix.re_le_spectralAbscissa hr_spec)
        simp only [Complex.ofReal_re] at hre; linarith
    · intro hc_lt
      have hk0_lt := hlt_iff.mp hc_lt
      obtain ⟨hzT, hzL⟩ := hzTL c (Or.inr hk0_lt) hk0_lt.le
      rw [hsum, alPdMnWaveMatrix9Complete_def,
        waveMatrix9Complete_isHurwitzStable_iff (by norm_num) hς one_ne_zero hzT hzL hn]
      simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
        alPdMnSIModuli_zeta, alPdMnSIModuli_k0, alPdMnSIModuli_lam, alPdMnSIModuli_gamma,
        mul_zero, add_zero, one_pow, div_one]
      exact ⟨mul_ne_zero (by norm_num) hchi_ne, mul_ne_zero (by norm_num) hchi_ne,
        by nlinarith, by nlinarith⟩
  have hspec : IsSpectrallyStable (A + E) ↔ c ≤ cCrit := by
    constructor
    · intro hss; by_contra! hc_gt
      obtain ⟨r, hr_pos, hr_spec⟩ := hinst_gt hc_gt
      have hle := isSpectrallyStable_iff.mp hss (r : ℂ) hr_spec
      simp only [Complex.ofReal_re] at hle; linarith
    · intro hc_le
      have hk0_le : chiGPa ^ 2 ≤ 65 * (44 / 1000 + (k0GPa - c / 10 ^ 9)) := by
        dsimp [cCrit] at hc_le; linarith
      by_cases hchi_ne : chiGPa ≠ 0
      · obtain ⟨hzT, hzL⟩ := hzTL c (Or.inl (sq_pos_of_ne_zero hchi_ne)) hk0_le
        rw [hsum, alPdMnWaveMatrix9Complete_def,
          waveMatrix9Complete_isSpectrallyStable_iff (by norm_num) hς one_ne_zero
            (by rw [alPdMnSIModuli_mu]; norm_num)
            (by rw [alPdMnSIModuli_lam, alPdMnSIModuli_mu]; norm_num) hzT hzL hn]
        simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
          alPdMnSIModuli_zeta, alPdMnSIModuli_k0, alPdMnSIModuli_lam, alPdMnSIModuli_gamma,
          mul_zero, one_pow, div_one]
        exact ⟨by nlinarith, by nlinarith⟩
      · push Not at hchi_ne; subst hchi_ne
        have hsp := (waveMatrix9Complete_spectral_and_pseudospectrum_split
          ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
          ((10 ^ 9 : ℝ) * (198 / 10000)) 0 0 ((10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9))
          5100 ς 1 hn 1).2.1
        rw [isSpectrallyStable_iff]; intro z hz
        rw [hsum, alPdMnWaveMatrix9Complete_def] at hz
        simp only [alPdMnSIModuli_lam, alPdMnSIModuli_mu, alPdMnSIModuli_zeta,
          alPdMnSIModuli_gamma, alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_k0,
          alPdMnRho_eq, mul_zero] at hz
        rw [hsp] at hz
        have hzero_block (p₁ p₃ : ℝ) (hp₁ : 0 < p₁) (hp₃ : 0 ≤ p₃) (w : ℂ)
            (hw : w ∈ spectrum ℂ (quasicrystalModeBlock (-p₁) 0 (-p₃) 5100 ς).toComplex) :
            w.re ≤ 0 := by
          rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
            charpoly_quasicrystalModeBlock_eq_cubicCharPoly, cubicCharPoly_def] at hw
          simp only [neg_neg] at hw
          rw [show (-p₁) * (-p₃) - 0 ^ 2 / (5100 * ς) = p₁ * p₃ by ring,
            show X ^ 3 + C p₃ * X ^ 2 + C p₁ * X + C (p₁ * p₃) =
              (X + C p₃) * (X ^ 2 + C p₁) by rw [map_mul]; ring, map_mul, mul_eq_zero] at hw
          rcases hw with h1 | h2
          · simp [eq_neg_of_add_eq_zero_left (by simpa using h1), hp₃]
          · have hw2 : w ^ 2 = -(p₁ : ℂ) := eq_neg_of_add_eq_zero_left (by simpa using h2)
            have him : (w ^ 2).im = 0 := by rw [hw2]; simp
            have hre : (w ^ 2).re = -p₁ := by rw [hw2]; simp
            rw [sq, Complex.mul_im] at him; rw [sq, Complex.mul_re] at hre
            rcases mul_eq_zero.mp (by linarith : w.re * w.im = 0) with hr | hi
            · linarith
            · exfalso; rw [hi] at hre; nlinarith [sq_nonneg w.re]
        have hT0 : 0 ≤ (44 / 1000 : ℝ) + (k0GPa - c / 10 ^ 9) := by nlinarith
        have hL0 : 0 ≤ (638 / 10000 : ℝ) + (k0GPa - c / 10 ^ 9) := by linarith
        rcases hz with hzL | hzT
        · rw [show quasicrystalModeBlock
              (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 85 + 2 * ((10 ^ 9 : ℝ) * 65)) / 5100))
              (-(1 ^ 2) * (0 + 0)) (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) +
                (10 ^ 9 : ℝ) * (198 / 10000) + (10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9) / 1 ^ 2) / ς))
              5100 ς = quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 215 / 5100)) 0
                (-((10 ^ 9 : ℝ) * (638 / 10000 + (k0GPa - c / 10 ^ 9)) / ς)) 5100 ς by
            congr 1 <;> ring] at hzL
          exact hzero_block _ _ (by norm_num) (div_nonneg (by positivity) hς.le) z hzL
        · rw [show quasicrystalModeBlock (-(1 ^ 2) * (((10 ^ 9 : ℝ) * 65) / 5100))
              (-(1 ^ 2) * 0) (-(1 ^ 2) * (((10 ^ 9 : ℝ) * (44 / 1000) +
                (10 ^ 9 : ℝ) * (k0GPa - c / 10 ^ 9) / 1 ^ 2) / ς)) 5100 ς =
              quasicrystalModeBlock (-((10 ^ 9 : ℝ) * 65 / 5100)) 0
                (-((10 ^ 9 : ℝ) * (44 / 1000 + (k0GPa - c / 10 ^ 9)) / ς)) 5100 ς by
            congr 1 <;> ring] at hzT
          exact hzero_block _ _ (by norm_num) (div_nonneg (by positivity) hς.le) z hzT
  exact ⟨hhurw, hspec, hmono_k0, hanti_chi⟩

private abbrev alPdMnFivePctInstabilityProp (phi k0GPa chiGPa : ℝ) (n : Vec3) : Prop :=
  let ς := Real.exp phi
  let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  let ε₅ := ‖structuredPerturbation 5100 ς 0
    (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * chiGPa)) 0 1 n) 0‖
  A.IsHurwitzStable ∧ IsSpectrallyStable A ∧ A.spectralAbscissa < 0 ∧
    (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A ε₅) ∧
    0 < structuredPseudospectralAbscissa 5100 ς A ε₅

private lemma alPdMn_complete_5pct_structured_helper (phi k0GPa chiGPa : ℝ)
    (hphi15 : 15 ≤ phi) (hk0 : 0 ≤ k0GPa) (hchi_pos : 0 < chiGPa)
    (hstab : chiGPa ^ 2 < 65 * (44 / 1000 + k0GPa))
    (h5pct : ((44 / 1000 : ℝ) + k0GPa) * 10 ^ 9 / 3000000 < chiGPa * 10 ^ 9 / 102000)
    {n : Vec3} (hn : ‖n‖ = 1) : alPdMnFivePctInstabilityProp phi k0GPa chiGPa n := by
  dsimp only [alPdMnFivePctInstabilityProp]
  set ς := Real.exp phi
  set A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
  set ε₅ := ‖structuredPerturbation 5100 ς 0
    (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * chiGPa)) 0 1 n) 0‖
  have hς_pos : 0 < ς := Real.exp_pos phi
  have hς_lo : (3000000 : ℝ) ≤ ς := exp15_ge_3e6.trans (Real.exp_le_exp.mpr hphi15)
  have hzT : 0 < (alPdMnSIModuli chiGPa 0 k0GPa).zeta +
      (alPdMnSIModuli chiGPa 0 k0GPa).k0 / 1 ^ 2 := by
    rw [alPdMnSIModuli_zeta, alPdMnSIModuli_k0]; positivity
  have hzL : 0 < (alPdMnSIModuli chiGPa 0 k0GPa).zeta + (alPdMnSIModuli chiGPa 0 k0GPa).gamma +
      (alPdMnSIModuli chiGPa 0 k0GPa).k0 / 1 ^ 2 := by
    rw [alPdMnSIModuli_zeta, alPdMnSIModuli_gamma, alPdMnSIModuli_k0]; positivity
  have hA_hurw : A.IsHurwitzStable := by
    rw [show A = alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n from rfl,
      alPdMnWaveMatrix9Complete_def,
      waveMatrix9Complete_isHurwitzStable_iff (by norm_num) hς_pos one_ne_zero hzT hzL hn]
    simp only [alPdMnSIModuli_chi, alPdMnSIModuli_alpha, alPdMnSIModuli_mu,
      alPdMnSIModuli_zeta, alPdMnSIModuli_k0, alPdMnSIModuli_lam, alPdMnSIModuli_gamma,
      mul_zero, add_zero, one_pow, div_one]
    refine ⟨mul_ne_zero (by norm_num) hchi_pos.ne', mul_ne_zero (by norm_num) hchi_pos.ne',
      by nlinarith, by nlinarith⟩
  have hA_ss : IsSpectrallyStable A := isSpectrallyStable_of_isHurwitzStable hA_hurw
  have hA_abs : A.spectralAbscissa < 0 :=
    (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero A).mp hA_hurw
  have hnorm_eq : ε₅ = chiGPa * 10 ^ 9 / 102000 := by
    have h1 := (l2_opNorm_chi_relative_perturbation
      ((10 ^ 9 : ℝ) * 85) ((10 ^ 9 : ℝ) * 65) ((10 ^ 9 : ℝ) * (44 / 1000))
      ((10 ^ 9 : ℝ) * (198 / 10000)) ((10 ^ 9 : ℝ) * chiGPa) 0 ((10 ^ 9 : ℝ) * k0GPa)
      5100 ς 1 (1 / 20) n).2.2.1
    have hmax : max |(1 : ℝ) / 5100| |(1 : ℝ) / ς| = 1 / 5100 := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5100), abs_of_pos (div_pos one_pos hς_pos)]
      exact max_eq_left (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    dsimp [ε₅]; rw [h1, hmax, one_pow, mul_one, abs_of_pos (by positivity)]; ring
  set c : ℝ := ((44 / 1000 : ℝ) + k0GPa) * 10 ^ 9
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : ((44 / 1000 : ℝ) + k0GPa - chiGPa ^ 2 / 65) * 10 ^ 9 < c := by
    have : 0 < chiGPa ^ 2 / 65 := div_pos (sq_pos_of_ne_zero hchi_pos.ne') (by norm_num)
    dsimp [c]; linarith
  have hε_lt : |c| / ς < ε₅ := by
    rw [abs_of_pos hc_pos, hnorm_eq]
    exact (div_le_div_of_nonneg_left hc_pos.le (by norm_num) hς_lo).trans_lt h5pct
  have hinst := alPdMn_pureE3_structured_instability hς_pos hn hε_lt hc_lt
  exact ⟨hA_hurw, hA_ss, hA_abs, hinst.2.2.1, hinst.2.2.2⟩

/-- **Headline Section 7.3 result** (`MB_DLP_PMM.tex`, line 1001 & Abstract): for all
$\phi \in [15, 20]$ ($\varsigma = e^\phi$) and $\chi \in [0.4, 1.5]\ \mathrm{GPa}$, the purely
dissipative $9 \times 9$ matrix $A$ is Hurwitz stable while $\sigma_{\varepsilon_5}^{\mathrm{Str}}
(A)$ (at the $2$-norm of the $5\%$ $\chi$-perturbation) contains a strictly positive real value,
so $\alpha_{\varepsilon_5}^{\mathrm{Str}}(A) > 0$. -/
theorem alPdMn_dissipative_5pct_structured_instability_while_spectrally_stable
    {phi chiGPa : ℝ} (hphi : phi ∈ Set.Icc (15 : ℝ) 20)
    (hchi : chiGPa ∈ Set.Icc (4 / 10 : ℝ) (3 / 2)) {n : Vec3} (hn : ‖n‖ = 1) :
    let ς := Real.exp phi
    let A := alPdMnWaveMatrix9Dissipative chiGPa 0 ς 1 n
    let ε₅ := ‖structuredPerturbation 5100 ς 0
      (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * chiGPa)) 0 1 n) 0‖
    A.IsHurwitzStable ∧ IsSpectrallyStable A ∧ A.spectralAbscissa < 0 ∧
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A ε₅) ∧
      0 < structuredPseudospectralAbscissa 5100 ς A ε₅ := by
  have h := alPdMn_complete_5pct_structured_helper phi 0 chiGPa hphi.1 le_rfl
    (by linarith [hchi.1]) (by nlinarith [hchi.1, hchi.2]) (by linarith [hchi.1]) hn
  dsimp only [alPdMnFivePctInstabilityProp] at h
  dsimp only
  rw [alPdMnWaveMatrix9Complete_zero] at h
  exact h

/-- **Headline Section 7.4 result** (`MB_DLP_PMM.tex`, lines 1178–1201, Figures 7–8): for all
$\phi \in [15, 20]$ in both regimes ($k_0 = 0.01\ \mathrm{GPa/m^2}$, $\chi \in [0.7, 1.8]\
\mathrm{GPa}$ and $k_0 = 0.1\ \mathrm{GPa/m^2}$, $\chi \in [1.2, 3]\ \mathrm{GPa}$), $A$ is
Hurwitz stable while $\sigma_{\varepsilon_5}^{\mathrm{Str}}(A)$ already crosses into the open
right half-plane with $\alpha_{\varepsilon_5}^{\mathrm{Str}}(A) > 0$. -/
theorem alPdMn_complete_5pct_structured_instability_while_spectrally_stable
    {phi k0GPa chiGPa : ℝ} (hphi : phi ∈ Set.Icc (15 : ℝ) 20)
    (hreg : (k0GPa = 1 / 100 ∧ chiGPa ∈ Set.Icc (7 / 10 : ℝ) (18 / 10)) ∨
      (k0GPa = 1 / 10 ∧ chiGPa ∈ Set.Icc (12 / 10 : ℝ) 3))
    {n : Vec3} (hn : ‖n‖ = 1) :
    let ς := Real.exp phi
    let A := alPdMnWaveMatrix9Complete chiGPa 0 k0GPa ς 1 n
    let ε₅ := ‖structuredPerturbation 5100 ς 0
      (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * chiGPa)) 0 1 n) 0‖
    A.IsHurwitzStable ∧ IsSpectrallyStable A ∧ A.spectralAbscissa < 0 ∧
      (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A ε₅) ∧
      0 < structuredPseudospectralAbscissa 5100 ς A ε₅ := by
  rcases hreg with ⟨rfl, hchi⟩ | ⟨rfl, hchi⟩
  · exact alPdMn_complete_5pct_structured_helper phi (1 / 100) chiGPa hphi.1 (by norm_num)
      (by linarith [hchi.1]) (by nlinarith [hchi.1, hchi.2]) (by linarith [hchi.1]) hn
  · exact alPdMn_complete_5pct_structured_helper phi (1 / 10) chiGPa hphi.1 (by norm_num)
      (by linarith [hchi.1]) (by nlinarith [hchi.1, hchi.2]) (by linarith [hchi.1]) hn

/-- **Errata Note 7** (`MB_DLP_PMM.tex`, lines 856–869, 879–880, 1043, 1166): under the literal
definition of `structuredPseudospectrum` (constraining only $\|E\|_2 < \varepsilon_5$ with
symmetric $E_1, E_2, E_3$), instability occurs even at $(\chi, k_0) = (0.1, 0)$ (Figure 3 / line
1043) and $(\chi, k_0) = (0.4, 0.09)$ (Figure 6 / line 1166) across all $\phi \in [15, 20]$ via
a pure-$E_3$ perturbation of $2$-norm $< 45 \ll \varepsilon_5$ (and $< 6$ for $\phi \ge 17$), while
$A$ remains Hurwitz stable. -/
theorem alPdMn_literal_structuredPseudospectrum_instability_at_chi01
    {phi : ℝ} (hphi : phi ∈ Set.Icc (15 : ℝ) 20) {n : Vec3} (hn : ‖n‖ = 1) :
    let ς := Real.exp phi
    let A₁ := alPdMnWaveMatrix9Dissipative (1 / 10) 0 ς 1 n
    let ε₅₁ := ‖structuredPerturbation 5100 ς 0
      (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * (1 / 10))) 0 1 n) 0‖
    let A₂ := alPdMnWaveMatrix9Complete (4 / 10) 0 (9 / 100) ς 1 n
    let ε₅₂ := ‖structuredPerturbation 5100 ς 0
      (perturbationE2 ((1 / 20 : ℝ) * ((10 ^ 9 : ℝ) * (4 / 10))) 0 1 n) 0‖
    (A₁.IsHurwitzStable ∧ (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A₁ ε₅₁) ∧
        0 < structuredPseudospectralAbscissa 5100 ς A₁ ε₅₁) ∧
      (A₂.IsHurwitzStable ∧
        (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ structuredPseudospectrum 5100 ς A₂ ε₅₂) ∧
        0 < structuredPseudospectralAbscissa 5100 ς A₂ ε₅₂) := by
  have h1 := alPdMn_complete_5pct_structured_helper phi 0 (1 / 10) hphi.1 le_rfl
    (by norm_num) (by norm_num) (by norm_num) hn
  have h2 := alPdMn_complete_5pct_structured_helper phi (9 / 100) (4 / 10) hphi.1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hn
  dsimp only [alPdMnFivePctInstabilityProp] at h1 h2
  dsimp only
  rw [alPdMnWaveMatrix9Complete_zero] at h1
  exact ⟨⟨h1.1, h1.2.2.2.1, h1.2.2.2.2⟩, ⟨h2.1, h2.2.2.2.1, h2.2.2.2.2⟩⟩

end Papers.arxiv_2410_20570

end
