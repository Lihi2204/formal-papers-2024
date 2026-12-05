module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilie Chouzenoux, Cecile Della Valle,
   Jean-Christophe Pesquet, "Stability Bounds for the Unfolded Forward-Backward Algorithm",
   arXiv:2412.17888, https://arxiv.org/abs/2412.17888, DOI:
   https://doi.org/10.1007/s10851-025-01258-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17888.SeminormAndSISO

/-!
# Stationary Case, Source Erratum, and Witnesses (`arXiv:2412.17888`)

Formalization of Appendix B, the Section 5 (`section:numerics`) spectral and
weighted-norm framework, a counterexample and sharp repairs for the stationary leakage implication
at `sn-article.tex:2130`, and concrete infinite-dimensional and finite-dimensional witnesses for E.
Chouzenoux, C. Della Valle, and J.-C. Pesquet, *Stability Bounds for the Unfolded Forward-Backward
Algorithm* (`arXiv:2412.17888`):

- **Stationary multipliers and necessary/sufficient conditions (Appendix B, `secA1`)**:
  exact stationary reductions of $\beta_p^{(n)}$, $\beta_{i,n,p}$, $\eta_{i,n}$, and
  $\widetilde{\beta}_{1,m,p}$ (`statEigBeta`, `eigBeta_stationary`, `eigBetaProd_stationary_eq`,
  `eigBetaProd_stationary_one`, `eigTildeBeta_stationary`), necessary conditions from
  `\eqref{e:looserLipb}` (`stat_necessary_conditions`), sharp characterization
  `abs_statEigBeta_le_one_iff`, 1-Lipschitz sufficient condition `stat_sufcond_one_lipschitz`
  (`\eqref{e:sufcondetasstat}` via `stat_sufcond_iff`), $\chi = 0$ quadratic reduction and root
  bounds (`statLambdaLo`, `statLambdaHi`, `stat_chi_zero_quadratic_iff`,
  `stat_chi_zero_eta_bound_iff`, `stat_chi_zero_sup_lo_le_inf_hi`).
- **Source Erratum 1 (`sn-article.tex:2130`)**:
  concrete counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ (`erratum1_line2130_counterexample`)
  with $T = \mathrm{id}$, $D_0 = 0$, $\lambda = 2$, $\chi = 0$, $\varpi \equiv 1$, $\eta = 1$,
  $m = 2$, together with weak bound $|\eta| \le 1$ (`erratum1_weak_eta_le_one`), odd-layer repair
  (`erratum1_repair_odd_m`), and exact $\theta_m / 2^{m-1} \le 1$ repair
  (`erratum1_repair_theta_le_one`).
- **Joint intended-domain witnesses (Section 5 and Sections 1–4)**:
  `stdL2_infiniteDim_witness` on $\ell^2(\mathbb{N}, \mathbb{R})$ (compact $T$, non-compact
  $D_n$, $\varpi_p = \beta_{T,p}^2 + 1/100$, $g_0 = \|\cdot\|$, $\overline{\chi} = 1/10$, $m = 3$)
  and `euclidean4_averaged_and_leakage_witness` on `EuclideanSpace ℝ (Fin 4)` jointly
  inhabiting `prop_ab_bias` (strict $\alpha = 3/4 < 1$) and `prop_leakage_not_nonexpansive`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace lp

namespace UnfoldedFB

/-! ### Private Arithmetic and Spectral Helpers -/

private lemma diagQuadMaxEig_zero_left {c d : ℝ} (hcd : 0 ≤ c + d) :
    Real.diagQuadMaxEig 0 c d = c + d := by
  rw [Real.diagQuadMaxEig_def, zero_add, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hcd]
  ring

private lemma diagonalCLM_adjoint_comp_self_basis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : HilbertBasis ι ℝ H) (μ : ι → ℝ)
    (hμ : BddAbove (Set.range fun p ↦ |μ p|)) (p : ι) :
    let L := v.diagonalCLM μ hμ
    (L.adjoint.comp L) (v p) = (μ p ^ 2) • v p := by
  intro L
  have hsa : L.adjoint = L := (v.isSelfAdjoint_diagonalCLM μ hμ).adjoint_eq
  rw [ContinuousLinearMap.comp_apply, hsa]
  change v.diagonalCLM μ hμ (v.diagonalCLM μ hμ (v p)) = _
  rw [v.diagonalCLM_basis, map_smul, v.diagonalCLM_basis, smul_smul, sq]

private lemma eigval_nonneg_of_basis {ι X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (v : HilbertBasis ι ℝ X) (A : X →L[ℝ] Y) (β : ι → ℝ)
    (hA : ∀ p, (A.adjoint.comp A) (v p) = β p • v p) (p : ι) : 0 ≤ β p :=
  eigval_nonneg_of_adjoint_comp_self A (v.orthonormal.1 p) (hA p)

private lemma inGamma0_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    VariationalAnalysis.InGamma0 (fun z : X ↦ (‖z‖ : EReal)) := by
  have hconv : Convex ℝ {p : X × ℝ | ((‖p.1‖ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    have hcon : ConvexOn ℝ Set.univ (fun z : X ↦ ‖z‖) := convexOn_norm convex_univ
    convert hcon.convex_epigraph using 1
    ext ⟨z, r⟩
    simp [EReal.coe_le_coe_iff]
  exact ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, hconv⟩

private lemma two_mul_le_sq_add_of_pos {s w : ℝ} (hw : 0 < w) :
    2 * s ≤ (s ^ 2 + w) / Real.sqrt w := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 hw)]
  have hsq : 0 ≤ (s - Real.sqrt w) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hw.le]

private lemma one_add_sum_Icc_two_pow_two_sub_two (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) + ∑ i ∈ Finset.Icc 2 (k + 1), (2 : ℝ) ^ (i - 2) = (2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with heq | hm_lt
    · have hm0 : m = 0 := by omega
      subst hm0
      norm_num
    · have hm : 1 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, ← add_assoc,
        add_comm (1 : ℝ) ((2 : ℝ) ^ m), add_assoc, ih hm, pow_succ]
      ring

/-! ### Appendix B (`secA1`): Stationary Case -/

section StationaryMultipliers

variable {ι : Type*}

/-- Stationary spectral multiplier
$\beta_p = \frac{1}{1 + \lambda\chi}\bigl(1 - \lambda(\beta_{T,p} + \beta_{D_0,p})\bigr)$. -/
noncomputable def statEigBeta (βT βD₀ : ι → ℝ) (lam chi : ℝ) (p : ι) : ℝ :=
  (1 + lam * chi)⁻¹ * (1 - lam * (βT p + βD₀ p))

/-- Definitional unfolding of `statEigBeta`. -/
theorem statEigBeta_def (βT βD₀ : ι → ℝ) (lam chi : ℝ) (p : ι) :
    statEigBeta βT βD₀ lam chi p = (1 + lam * chi)⁻¹ * (1 - lam * (βT p + βD₀ p)) := rfl

/-- In the stationary case, `eigBeta` coincides with `statEigBeta` at every layer `n`. -/
theorem eigBeta_stationary (βT βD₀ : ι → ℝ) (lam μ chiBar : ℝ) (n : ℕ) (p : ι) :
    eigBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n p =
      statEigBeta βT βD₀ lam (μ * chiBar) p := rfl

/-- Stationary identity `etaProd (fun _ ↦ η) i n = η ^ (n + 1 - i)`. -/
theorem etaProd_stationary_eq (η : ℝ) (i n : ℕ) :
    etaProd (fun _ ↦ η) i n = η ^ (n + 1 - i) := by
  rw [etaProd_eq_prod_Icc, Finset.prod_const, Nat.card_Icc]

/-- Stationary identity `etaProd (fun _ ↦ η) 1 n = η ^ n`. -/
theorem etaProd_stationary_one (η : ℝ) (n : ℕ) :
    etaProd (fun _ ↦ η) 1 n = η ^ n := by
  simpa using etaProd_stationary_eq η 1 n

/-- Stationary identity `eigBetaProd ... i n p = statEigBeta ... p ^ (n + 1 - i)`. -/
theorem eigBetaProd_stationary_eq (βT βD₀ : ι → ℝ) (lam μ chiBar : ℝ) (i n : ℕ) (p : ι) :
    eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar i n p =
      statEigBeta βT βD₀ lam (μ * chiBar) p ^ (n + 1 - i) := by
  rw [eigBetaProd_def]
  simp only [eigBeta_def, rescaledChi_def, statEigBeta_def, Finset.prod_const, Nat.card_Icc]

/-- Stationary product formula $\beta_{1,m,p} = \beta_p^m$. -/
theorem eigBetaProd_stationary_one (βT βD₀ : ι → ℝ) (lam μ chiBar : ℝ) (m : ℕ) (p : ι) :
    eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar 1 m p =
      statEigBeta βT βD₀ lam (μ * chiBar) p ^ m := by
  simpa using eigBetaProd_stationary_eq βT βD₀ lam μ chiBar 1 m p

/-- Stationary bias multiplier formula (`sn-article.tex:2120`):
$\widetilde{\beta}_{1,m,p} = \frac{\lambda}{1 + \lambda\chi}
\sum_{j=0}^{m-1} \beta_p^j \eta^{m - j - 1}$. -/
theorem eigTildeBeta_stationary (βT βD₀ : ι → ℝ) (lam μ η chiBar : ℝ) (m : ℕ) (p : ι) :
    eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar 1 m p =
      (lam / (1 + lam * (μ * chiBar))) *
        ∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1) := by
  rw [eigTildeBeta_def, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ m - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun j hj ↦ ⟨m - j, ?_, ?_⟩) (fun k hk ↦ ?_)
  · have := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · have h1 := Finset.mem_Icc.mp hk₁
    have h2 := Finset.mem_Icc.mp hk₂
    omega
  · have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_range.mp hj
    omega
  · have hk_mem := Finset.mem_Icc.mp hk
    rw [eigBetaProd_stationary_eq βT βD₀ lam μ chiBar (k + 1) m p,
      etaProd_stationary_one η (k - 1), rescaledChi_def]
    have hpow1 : m + 1 - (k + 1) = m - k := by omega
    have hpow2 : m - (m - k) - 1 = k - 1 := by omega
    rw [hpow1, hpow2]
    ring

end StationaryMultipliers

section StationaryTheorems

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Appendix B (`secA1`, lines 2123–2132) necessary conditions** from `\eqref{e:looserLipb}`:
whenever `[Nonempty ι]`, $m \ge 1$, and $\theta_m / 2^{m-1} \le 1$ (in particular when
$\theta_m / 2^{m-1} = 1$), every eigenmode $p$ satisfies $|\beta_p| \le 1$ and
$\varpi_p (\frac{\lambda}{1+\lambda\chi})^2
(\sum_{j=0}^{m-1} \beta_p^j \eta^{m-j-1})^2 + \eta^{2m} \le 1$, and consequently $|\eta| \le 1$.
(See `erratum1_line2130_counterexample` for why the compiled implication `⇒ η < 1` from the second
inequality alone requires additional hypotheses such as `Odd m`, while `θ_m / 2^(m-1) ≤ 1` itself
implies `|η| < 1` in `erratum1_repair_theta_le_one`.) -/
theorem stat_necessary_conditions [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D₀ : X →L[ℝ] Z) (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ chiBar η : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hθ : vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
      (fun _ ↦ η) chiBar m / (2 : ℝ) ^ (m - 1) ≤ 1) :
    (∀ p, |statEigBeta βT βD₀ lam (μ * chiBar) p| ≤ 1) ∧
      (∀ p, ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
          (∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
          η ^ (2 * m) ≤ 1) ∧
      |η| ≤ 1 := by
  have hlooser := (cor_looserLipb v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
    hpos hwMin hlow hwMax hup (fun _ ↦ lam) (fun _ ↦ μ) chiBar (fun _ ↦ η) hm).1.trans hθ
  have h1 : BddAbove (Set.range fun p ↦
      |eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _
      (rangeProdW_rescaled_eig v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
        (fun _ ↦ lam) (fun _ ↦ μ) chiBar 1 m)
  have h2 : BddAbove (Set.range fun p ↦
      |eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar 1 m p|) :=
    bddAbove_abs_of_eigenvector v _ _
      (leakageBiasOp_rescaled_eig v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
        (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar 1 m)
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  have hbdd : BddAbove (Set.range fun p : ι ↦
      max |eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar 1 m p|
        (Real.sqrt (ϖ p *
          eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar 1 m p ^ 2 +
          etaProd (fun _ ↦ η) 1 m ^ 2))) := by
    refine ⟨max (max C₁ 0) (Real.sqrt (wMax * max C₂ 0 ^ 2 + etaProd (fun _ ↦ η) 1 m ^ 2)), ?_⟩
    rintro _ ⟨p, rfl⟩
    refine max_le ((hC₁ ⟨p, rfl⟩).trans (le_max_left _ _) |>.trans (le_max_left _ _)) ?_
    refine (Real.sqrt_le_sqrt ?_).trans (le_max_right _ _)
    have hs : eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η)
        chiBar 1 m p ^ 2 ≤ max C₂ 0 ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        ((hC₂ ⟨p, rfl⟩).trans (le_max_left _ _)) 2
    exact add_le_add (mul_le_mul (hup p) hs (sq_nonneg _) hwMax.le) le_rfl
  have hpt : ∀ p : ι,
      max |statEigBeta βT βD₀ lam (μ * chiBar) p ^ m|
        (Real.sqrt (ϖ p * ((lam / (1 + lam * (μ * chiBar))) *
            ∑ j ∈ Finset.range m,
              statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
          (η ^ m) ^ 2)) ≤ 1 := by
    intro p
    simpa only [eigBetaProd_stationary_one, eigTildeBeta_stationary, etaProd_stationary_one] using
      (le_ciSup hbdd p).trans hlooser
  have hβ : ∀ p, |statEigBeta βT βD₀ lam (μ * chiBar) p| ≤ 1 := fun p ↦ by
    have hm0 : m ≠ 0 := by omega
    have hpow : |statEigBeta βT βD₀ lam (μ * chiBar) p| ^ m ≤ (1 : ℝ) ^ m := by
      simpa [abs_pow] using (le_max_left _ _).trans (hpt p)
    exact le_of_pow_le_pow_left₀ hm0 zero_le_one hpow
  have hsum : ∀ p, ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
      (∑ j ∈ Finset.range m,
        statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
      η ^ (2 * m) ≤ 1 := fun p ↦ by
    have hsq : Real.sqrt (ϖ p * ((lam / (1 + lam * (μ * chiBar))) *
          ∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
        (η ^ m) ^ 2) ≤ 1 := (le_max_right _ _).trans (hpt p)
    have hle1 : ϖ p * ((lam / (1 + lam * (μ * chiBar))) *
          ∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
        (η ^ m) ^ 2 ≤ 1 := by
      have hp := Real.sqrt_le_iff.mp hsq
      simpa only [one_pow] using hp.2
    have heq : ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
          (∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
          η ^ (2 * m) =
        ϖ p * ((lam / (1 + lam * (μ * chiBar))) *
          ∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
          (η ^ m) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2]
      ring
    linarith
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have hη : |η| ≤ 1 := by
    have hp0 := hsum p₀
    have hϖ0 := hpos p₀
    have hη_pow : |η| ^ (2 * m) ≤ (1 : ℝ) ^ (2 * m) := by
      have hterm : 0 ≤ ϖ p₀ * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
          (∑ j ∈ Finset.range m,
            statEigBeta βT βD₀ lam (μ * chiBar) p₀ ^ j * η ^ (m - j - 1)) ^ 2 := by
        positivity
      have h2m : η ^ (2 * m) = |η| ^ (2 * m) := by
        rw [pow_mul, ← sq_abs η, ← pow_mul]
      rw [one_pow]
      linarith
    exact le_of_pow_le_pow_left₀ (by omega) zero_le_one hη_pow
  exact ⟨hβ, hsum, hη⟩

/-- **Appendix B (`secA1`, lines 2133–2135)**:
for stationary $\lambda > 0$ and $\chi \ge 0$, the first condition $\forall p,\; |\beta_p| \le 1$
holds if and only if $\lambda \bigl(\sup_p (\beta_{T,p} + \beta_{D_0,p}) - \chi\bigr) \le 2$. -/
theorem abs_statEigBeta_le_one_iff [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D₀ : X →L[ℝ] Z) (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {lam chi : ℝ} (hlam : 0 < lam) (hχ : 0 ≤ chi) :
    (∀ p, |statEigBeta βT βD₀ lam chi p| ≤ 1) ↔
      lam * ((⨆ p : ι, (βT p + βD₀ p)) - chi) ≤ 2 := by
  obtain ⟨C₁, hC₁⟩ := bddAbove_abs_of_eigenvector v (T.adjoint.comp T) βT hT
  obtain ⟨C₂, hC₂⟩ := bddAbove_abs_of_eigenvector v (D₀.adjoint.comp D₀) βD₀ hD₀
  have hbdd : BddAbove (Set.range fun p : ι ↦ βT p + βD₀ p) := by
    refine ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact add_le_add ((le_abs_self _).trans (hC₁ ⟨p, rfl⟩))
      ((le_abs_self _).trans (hC₂ ⟨p, rfl⟩))
  have hden : 0 < 1 + lam * chi := by positivity
  have hpt : ∀ p, |statEigBeta βT βD₀ lam chi p| ≤ 1 ↔ lam * (βT p + βD₀ p - chi) ≤ 2 := by
    intro p
    have hβT := eigval_nonneg_of_basis v T βT hT p
    have hβD := eigval_nonneg_of_basis v D₀ βD₀ hD₀ p
    rw [statEigBeta_def, abs_mul, abs_of_pos (inv_pos.mpr hden), ← div_eq_inv_mul,
      div_le_one hden, abs_le]
    constructor
    · intro ⟨hle, _⟩
      linarith
    · intro hle
      refine ⟨by linarith, ?_⟩
      have hpos_sum : 0 ≤ lam * (βT p + βD₀ p + chi) := by positivity
      linarith
  simp only [hpt]
  constructor
  · intro h
    have hsup : ⨆ p : ι, (βT p + βD₀ p) ≤ 2 / lam + chi := by
      refine ciSup_le fun p ↦ ?_
      have hp := h p
      have hdiv : βT p + βD₀ p - chi ≤ 2 / lam := (le_div_iff₀ hlam).2 (by linarith)
      linarith
    have hmul : lam * ((⨆ p : ι, (βT p + βD₀ p)) - chi) ≤ lam * (2 / lam) := by
      gcongr
      linarith
    rwa [mul_div_cancel₀ _ hlam.ne'] at hmul
  · intro h p
    have hle := le_ciSup hbdd p
    nlinarith

/-- **Appendix B (`secA1`, lines 2137–2142) sufficient condition** for the stationary VNN to have
$\theta_m / 2^{m-1} \le 1$ and be $1$-Lipschitz (`LipschitzWith 1`):
if $\beta_p^2 + \varpi_p \bigl(\frac{\lambda}{1+\lambda\chi}\bigr)^2 + \eta^2 \le 1$ for all $p$,
then $\theta_m / 2^{m-1} \le 1$ and $S$ is $1$-Lipschitz. -/
theorem stat_sufcond_one_lipschitz (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D₀ : X →L[ℝ] Z)
    (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (chiBar : ℝ) (hχ : 0 ≤ chiBar) (η : ℝ)
    {m : ℕ} (hm : 1 ≤ m)
    (hsuf : ∀ p, statEigBeta βT βD₀ lam (μ * chiBar) p ^ 2 +
      ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 + η ^ 2 ≤ 1) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let S := vnnLayer e (rescaledStateOp T (fun _ ↦ D₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar)
      (rescaledBiasOp (fun _ ↦ lam) (fun _ ↦ μ) chiBar) (fun _ ↦ η)
      (rescaledProxOp g₀ (fun _ ↦ lam) (fun _ ↦ μ) chiBar) m
    let θ := vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar m
    θ / (2 : ℝ) ^ (m - 1) ≤ 1 ∧ LipschitzWith 1 S := by
  intro e S θ
  have hcor := (cor_looserLipb v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
    hpos hwMin hlow hwMax hup (fun _ ↦ lam) (fun _ ↦ μ) chiBar (fun _ ↦ η) hm).2
  have hterm_le : ∀ n ∈ Finset.Icc 1 m,
      (⨆ p : ι, (eigBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n p ^ 2 +
        ϖ p * (lam / (1 + lam * rescaledChi (fun _ ↦ μ) chiBar n)) ^ 2 + η ^ 2)) ^ (1 / 2 : ℝ) ≤
      1 := by
    intro n _
    have hsup_le :
        ⨆ p : ι, (eigBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n p ^ 2 +
          ϖ p * (lam / (1 + lam * rescaledChi (fun _ ↦ μ) chiBar n)) ^ 2 + η ^ 2) ≤ 1 := by
      by_cases hne : Nonempty ι
      · refine ciSup_le fun p ↦ ?_
        simpa only [eigBeta_stationary, rescaledChi_def] using hsuf p
      · have : IsEmpty ι := not_nonempty_iff.mp hne
        simp
    exact (Real.rpow_le_rpow (by
      by_cases hne : Nonempty ι
      · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
      · have : IsEmpty ι := not_nonempty_iff.mp hne; simp) hsup_le (by norm_num)).trans_eq
      (Real.one_rpow _)
  have hprod_le :
      ∏ n ∈ Finset.Icc 1 m,
        (⨆ p : ι, (eigBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n p ^ 2 +
          ϖ p * (lam / (1 + lam * rescaledChi (fun _ ↦ μ) chiBar n)) ^ 2 + η ^ 2)) ^
          (1 / 2 : ℝ) ≤ 1 :=
    Finset.prod_le_one₀ (fun n _ ↦ Real.rpow_nonneg (by
      by_cases hne : Nonempty ι
      · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
      · have : IsEmpty ι := not_nonempty_iff.mp hne; simp) _) hterm_le
  have hθ_le : θ / (2 : ℝ) ^ (m - 1) ≤ 1 := hcor.trans hprod_le
  have hLip := (prop_lipVNN_bias_weighted v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
    hpos hwMin hlow hwMax hup hg₀ (fun _ ↦ hlam) (fun _ ↦ hμ) chiBar hχ (fun _ ↦ η) hm).1
  have hnn : Real.toNNReal (θ / (2 : ℝ) ^ (m - 1)) ≤ 1 :=
    Real.toNNReal_le_iff_le_coe.mpr (by simpa using hθ_le)
  exact ⟨hθ_le, hLip.weaken hnn⟩

/-- **Eq. `\eqref{e:sufcondetasstat}` (`sn-article.tex:2144-2150`)**:
equivalence between the stationary sufficient condition
$\beta_p^2 + \varpi_p (\frac{\lambda}{1+\lambda\chi})^2 + \eta^2 \le 1$ and
$(1 - \lambda(\beta_{T,p} + \beta_{D_0,p}))^2 + \varpi_p \lambda^2 + (1 + \lambda\chi)^2(\eta^2 - 1)
\le 0$. -/
theorem stat_sufcond_iff (βT βD₀ ϖ : ι → ℝ) {lam chi : ℝ} (hlam : 0 < lam) (hχ : 0 ≤ chi)
    (η : ℝ) (p : ι) :
    statEigBeta βT βD₀ lam chi p ^ 2 + ϖ p * (lam / (1 + lam * chi)) ^ 2 + η ^ 2 ≤ 1 ↔
      (1 - lam * (βT p + βD₀ p)) ^ 2 + ϖ p * lam ^ 2 +
        (1 + lam * chi) ^ 2 * (η ^ 2 - 1) ≤ 0 := by
  have hden1 : 0 < 1 + lam * chi := by positivity
  have hden : 0 < (1 + lam * chi) ^ 2 := by positivity
  rw [statEigBeta_def, ← mul_le_mul_iff_right₀ hden, mul_one]
  have hid : (1 + lam * chi) ^ 2 *
        (((1 + lam * chi)⁻¹ * (1 - lam * (βT p + βD₀ p))) ^ 2 +
          ϖ p * (lam / (1 + lam * chi)) ^ 2 + η ^ 2) - (1 + lam * chi) ^ 2 =
      (1 - lam * (βT p + βD₀ p)) ^ 2 + ϖ p * lam ^ 2 + (1 + lam * chi) ^ 2 * (η ^ 2 - 1) := by
    field_simp [hden1.ne']
    ring
  rw [← sub_nonpos, hid]

/-- Specialization of `\eqref{e:sufcondetasstat}` at $\chi = 0$ (`sn-article.tex:2155-2162`):
$\bigl((\beta_{T,p} + \beta_{D_0,p})^2 + \varpi_p\bigr)\lambda^2 - 2(\beta_{T,p} +
\beta_{D_0,p})\lambda + \eta^2 \le 0$. -/
theorem stat_sufcond_chi_zero_iff (βT βD₀ ϖ : ι → ℝ) (lam η : ℝ) (p : ι) :
    (1 - lam * (βT p + βD₀ p)) ^ 2 + ϖ p * lam ^ 2 +
        (1 + lam * 0) ^ 2 * (η ^ 2 - 1) ≤ 0 ↔
      ((βT p + βD₀ p) ^ 2 + ϖ p) * lam ^ 2 - 2 * (βT p + βD₀ p) * lam + η ^ 2 ≤ 0 := by
  have hid : (1 - lam * (βT p + βD₀ p)) ^ 2 + ϖ p * lam ^ 2 +
        (1 + lam * 0) ^ 2 * (η ^ 2 - 1) =
      ((βT p + βD₀ p) ^ 2 + ϖ p) * lam ^ 2 - 2 * (βT p + βD₀ p) * lam + η ^ 2 := by ring
  rw [hid]

/-- Smaller quadratic root $\lambda_{1,p}(\eta)$ in Appendix B (`secA1`, lines 2169–2178). -/
noncomputable def statLambdaLo (βT βD₀ ϖ : ι → ℝ) (η : ℝ) (p : ι) : ℝ :=
  let s := βT p + βD₀ p
  (s - Real.sqrt (s ^ 2 - η ^ 2 * (s ^ 2 + ϖ p))) / (s ^ 2 + ϖ p)

/-- Definitional unfolding of `statLambdaLo`. -/
theorem statLambdaLo_def (βT βD₀ ϖ : ι → ℝ) (η : ℝ) (p : ι) :
    statLambdaLo βT βD₀ ϖ η p =
      ((βT p + βD₀ p) -
        Real.sqrt ((βT p + βD₀ p) ^ 2 - η ^ 2 * ((βT p + βD₀ p) ^ 2 + ϖ p))) /
      ((βT p + βD₀ p) ^ 2 + ϖ p) := rfl

/-- Larger quadratic root $\lambda_{2,p}(\eta)$ in Appendix B (`secA1`, lines 2169–2178). -/
noncomputable def statLambdaHi (βT βD₀ ϖ : ι → ℝ) (η : ℝ) (p : ι) : ℝ :=
  let s := βT p + βD₀ p
  (s + Real.sqrt (s ^ 2 - η ^ 2 * (s ^ 2 + ϖ p))) / (s ^ 2 + ϖ p)

/-- Definitional unfolding of `statLambdaHi`. -/
theorem statLambdaHi_def (βT βD₀ ϖ : ι → ℝ) (η : ℝ) (p : ι) :
    statLambdaHi βT βD₀ ϖ η p =
      ((βT p + βD₀ p) +
        Real.sqrt ((βT p + βD₀ p) ^ 2 - η ^ 2 * ((βT p + βD₀ p) ^ 2 + ϖ p))) /
      ((βT p + βD₀ p) ^ 2 + ϖ p) := rfl

/-- Exact quadratic-factorization and root-interval characterization for the $\chi = 0$
stationary inequality (`sn-article.tex:2163-2178`): for $\varpi_p > 0$,
1. there exists $\lambda$ satisfying $(s_p^2 + \varpi_p)\lambda^2 - 2 s_p \lambda + \eta^2 \le 0$
   iff the reduced discriminant $s_p^2 - \eta^2(s_p^2 + \varpi_p) \ge 0$;
2. whenever $s_p^2 - \eta^2(s_p^2 + \varpi_p) \ge 0$, `statLambdaLo` and `statLambdaHi` are roots
   of the quadratic polynomial, satisfy `statLambdaLo ≤ statLambdaHi`, and the quadratic is
   nonpositive iff `statLambdaLo ... p ≤ lam ∧ lam ≤ statLambdaHi ... p`. -/
theorem stat_chi_zero_quadratic_iff (βT βD₀ ϖ : ι → ℝ) {p : ι} (hϖ : 0 < ϖ p) (η : ℝ) :
    let s := βT p + βD₀ p
    let A := s ^ 2 + ϖ p
    ((∃ lam : ℝ, A * lam ^ 2 - 2 * s * lam + η ^ 2 ≤ 0) ↔
        0 ≤ s ^ 2 - η ^ 2 * A) ∧
      (0 ≤ s ^ 2 - η ^ 2 * A →
        A * statLambdaLo βT βD₀ ϖ η p ^ 2 - 2 * s * statLambdaLo βT βD₀ ϖ η p + η ^ 2 = 0 ∧
        A * statLambdaHi βT βD₀ ϖ η p ^ 2 - 2 * s * statLambdaHi βT βD₀ ϖ η p + η ^ 2 = 0 ∧
        statLambdaLo βT βD₀ ϖ η p ≤ statLambdaHi βT βD₀ ϖ η p ∧
        ∀ lam : ℝ, (A * lam ^ 2 - 2 * s * lam + η ^ 2 ≤ 0 ↔
          statLambdaLo βT βD₀ ϖ η p ≤ lam ∧ lam ≤ statLambdaHi βT βD₀ ϖ η p)) := by
  intro s A
  have hA : 0 < A := by dsimp [A]; positivity
  have hident : ∀ lam : ℝ,
      A * (A * lam ^ 2 - 2 * s * lam + η ^ 2) =
        (A * lam - s) ^ 2 - (s ^ 2 - η ^ 2 * A) := fun lam ↦ by
    dsimp [A]; ring
  have hroot_iff : (∃ lam : ℝ, A * lam ^ 2 - 2 * s * lam + η ^ 2 ≤ 0) ↔
      0 ≤ s ^ 2 - η ^ 2 * A := by
    constructor
    · rintro ⟨lam, hle⟩
      have hmul : A * (A * lam ^ 2 - 2 * s * lam + η ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA.le hle
      rw [hident lam] at hmul
      linarith [sq_nonneg (A * lam - s)]
    · intro hdiscr
      refine ⟨s / A, ?_⟩
      have hmul : A * (A * (s / A) ^ 2 - 2 * s * (s / A) + η ^ 2) ≤ 0 := by
        rw [hident (s / A), mul_div_cancel₀ _ hA.ne', sub_self, zero_pow two_ne_zero]
        linarith
      exact nonpos_of_mul_nonpos_right hmul hA
  refine ⟨hroot_iff, fun hdiscr ↦ ?_⟩
  set δ := Real.sqrt (s ^ 2 - η ^ 2 * A)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = s ^ 2 - η ^ 2 * A := Real.sq_sqrt hdiscr
  have hfact : ∀ lam : ℝ,
      A * lam ^ 2 - 2 * s * lam + η ^ 2 =
        A * (lam - statLambdaLo βT βD₀ ϖ η p) * (lam - statLambdaHi βT βD₀ ϖ η p) := fun lam ↦ by
    rw [statLambdaLo_def, statLambdaHi_def]
    change A * lam ^ 2 - 2 * s * lam + η ^ 2 = A * (lam - (s - δ) / A) * (lam - (s + δ) / A)
    have hexp : A * (lam - (s - δ) / A) * (lam - (s + δ) / A) =
        A * lam ^ 2 - 2 * s * lam + (s ^ 2 - δ ^ 2) / A := by
      field_simp [hA.ne']
      ring
    rw [hexp, hδ_sq]
    have hrem : (s ^ 2 - (s ^ 2 - η ^ 2 * A)) / A = η ^ 2 := by
      field_simp [hA.ne']
      ring
    rw [hrem]
  have hlo_root : A * statLambdaLo βT βD₀ ϖ η p ^ 2 -
      2 * s * statLambdaLo βT βD₀ ϖ η p + η ^ 2 = 0 := by
    rw [hfact]; ring
  have hhi_root : A * statLambdaHi βT βD₀ ϖ η p ^ 2 -
      2 * s * statLambdaHi βT βD₀ ϖ η p + η ^ 2 = 0 := by
    rw [hfact]; ring
  have hlo_le_hi : statLambdaLo βT βD₀ ϖ η p ≤ statLambdaHi βT βD₀ ϖ η p := by
    rw [statLambdaLo_def, statLambdaHi_def]
    exact div_le_div_of_nonneg_right (by linarith) hA.le
  refine ⟨hlo_root, hhi_root, hlo_le_hi, fun lam ↦ ?_⟩
  rw [hfact]
  set r₁ := statLambdaLo βT βD₀ ϖ η p
  set r₂ := statLambdaHi βT βD₀ ϖ η p
  constructor
  · intro hle
    have hmul : (lam - r₁) * (lam - r₂) ≤ 0 := by nlinarith
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hlt
    · have hp1 : lam - r₁ < 0 := by linarith
      have hp2 : lam - r₂ < 0 := by linarith
      linarith [mul_pos_of_neg_of_neg hp1 hp2]
    · have hp1 : 0 < lam - r₁ := by linarith
      have hp2 : 0 < lam - r₂ := by linarith
      linarith [mul_pos hp1 hp2]
  · intro ⟨h1, h2⟩
    have hp1 : 0 ≤ lam - r₁ := sub_nonneg.2 h1
    have hp2 : lam - r₂ ≤ 0 := sub_nonpos.2 h2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp1 hp2]

/-- **Appendix B (`secA1`, lines 2179–2183)**:
under the standing nonnegativity $\eta \ge 0$ of the leakage factor, the discriminant
condition $\forall p,\; (\beta_{T,p} + \beta_{D_0,p})^2 - \eta^2((\beta_{T,p} + \beta_{D_0,p})^2 +
\varpi_p) \ge 0$ holds if and only if
$\eta \le \inf_p \frac{\beta_{T,p} + \beta_{D_0,p}}{\sqrt{(\beta_{T,p} + \beta_{D_0,p})^2 +
\varpi_p}}$. -/
theorem stat_chi_zero_eta_bound_iff [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D₀ : X →L[ℝ] Z) (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {η : ℝ} (hη : 0 ≤ η) :
    (∀ p, 0 ≤ (βT p + βD₀ p) ^ 2 - η ^ 2 * ((βT p + βD₀ p) ^ 2 + ϖ p)) ↔
      η ≤ ⨅ p : ι, (βT p + βD₀ p) / Real.sqrt ((βT p + βD₀ p) ^ 2 + ϖ p) := by
  have hbdd : BddBelow (Set.range fun p : ι ↦
      (βT p + βD₀ p) / Real.sqrt ((βT p + βD₀ p) ^ 2 + ϖ p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hβT := eigval_nonneg_of_basis v T βT hT p
    have hβD := eigval_nonneg_of_basis v D₀ βD₀ hD₀ p
    have := hpos p
    positivity
  rw [le_ciInf_iff hbdd]
  refine forall_congr' fun p ↦ ?_
  have hβT := eigval_nonneg_of_basis v T βT hT p
  have hβD := eigval_nonneg_of_basis v D₀ βD₀ hD₀ p
  have hs : 0 ≤ βT p + βD₀ p := add_nonneg hβT hβD
  have hA : 0 < (βT p + βD₀ p) ^ 2 + ϖ p := by have := hpos p; positivity
  have hsqrt_pos : 0 < Real.sqrt ((βT p + βD₀ p) ^ 2 + ϖ p) := Real.sqrt_pos.2 hA
  rw [le_div_iff₀ hsqrt_pos]
  constructor
  · intro hdiscr
    have hsq : (η * Real.sqrt ((βT p + βD₀ p) ^ 2 + ϖ p)) ^ 2 ≤ (βT p + βD₀ p) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA.le]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero hs hsq
  · intro hle
    have hsq : (η * Real.sqrt ((βT p + βD₀ p) ^ 2 + ϖ p)) ^ 2 ≤ (βT p + βD₀ p) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη hsqrt_pos.le) hle 2
    rw [mul_pow, Real.sq_sqrt hA.le] at hsq
    linarith

/-- **Appendix B (`secA1`, lines 2184–2186)**:
under `[Nonempty ι]`, positive weights $0 < w_{\min} \le \varpi_p$, and the $\chi = 0$
discriminant condition, `statLambdaLo` is bounded above, `statLambdaHi` is bounded below, and the
root intervals $\lambda_{1,p}(\eta) \le \lambda \le \lambda_{2,p}(\eta)$ have a common $\lambda$
only if $\sup_p \lambda_{1,p}(\eta) \le \inf_p \lambda_{2,p}(\eta)$. -/
theorem stat_chi_zero_sup_lo_le_inf_hi [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D₀ : X →L[ℝ] Z) (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {ϖ : ι → ℝ} {wMin : ℝ} (hwMin : 0 < wMin) (hlow : ∀ p, wMin ≤ ϖ p) {η : ℝ} :
    BddAbove (Set.range (statLambdaLo βT βD₀ ϖ η)) ∧
      BddBelow (Set.range (statLambdaHi βT βD₀ ϖ η)) ∧
      ((∃ lam : ℝ, ∀ p, statLambdaLo βT βD₀ ϖ η p ≤ lam ∧ lam ≤ statLambdaHi βT βD₀ ϖ η p) →
        (⨆ p : ι, statLambdaLo βT βD₀ ϖ η p) ≤ ⨅ p : ι, statLambdaHi βT βD₀ ϖ η p) := by
  have hlo_bdd : BddAbove (Set.range (statLambdaLo βT βD₀ ϖ η)) := by
    refine ⟨1 / Real.sqrt wMin, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hβT := eigval_nonneg_of_basis v T βT hT p
    have hβD := eigval_nonneg_of_basis v D₀ βD₀ hD₀ p
    have hs : 0 ≤ βT p + βD₀ p := add_nonneg hβT hβD
    have hϖ : wMin ≤ ϖ p := hlow p
    have hA : 0 < (βT p + βD₀ p) ^ 2 + ϖ p := by linarith [sq_nonneg (βT p + βD₀ p)]
    have hsqrt_le : 0 ≤ Real.sqrt ((βT p + βD₀ p) ^ 2 - η ^ 2 * ((βT p + βD₀ p) ^ 2 + ϖ p)) :=
      Real.sqrt_nonneg _
    have hnum_le : (βT p + βD₀ p) -
        Real.sqrt ((βT p + βD₀ p) ^ 2 - η ^ 2 * ((βT p + βD₀ p) ^ 2 + ϖ p)) ≤
        2 * (βT p + βD₀ p) := by linarith
    have hle1 : statLambdaLo βT βD₀ ϖ η p ≤ (2 * (βT p + βD₀ p)) / ((βT p + βD₀ p) ^ 2 + ϖ p) :=
      div_le_div_of_nonneg_right hnum_le hA.le
    have hle2 : (2 * (βT p + βD₀ p)) / ((βT p + βD₀ p) ^ 2 + ϖ p) ≤
        ((βT p + βD₀ p) ^ 2 + wMin) / Real.sqrt wMin / ((βT p + βD₀ p) ^ 2 + ϖ p) :=
      div_le_div_of_nonneg_right (two_mul_le_sq_add_of_pos hwMin) hA.le
    have hle3 : ((βT p + βD₀ p) ^ 2 + wMin) / Real.sqrt wMin / ((βT p + βD₀ p) ^ 2 + ϖ p) ≤
        1 / Real.sqrt wMin := by
      rw [div_right_comm, div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hwMin)]
      exact div_le_one_of_le₀ (by linarith) hA.le
    exact hle1.trans (hle2.trans hle3)
  have hhi_bdd : BddBelow (Set.range (statLambdaHi βT βD₀ ϖ η)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hβT := eigval_nonneg_of_basis v T βT hT p
    have hβD := eigval_nonneg_of_basis v D₀ βD₀ hD₀ p
    have hs : 0 ≤ βT p + βD₀ p := add_nonneg hβT hβD
    have hϖ : 0 < ϖ p := hwMin.trans_le (hlow p)
    rw [statLambdaHi_def]
    positivity
  refine ⟨hlo_bdd, hhi_bdd, ?_⟩
  rintro ⟨lam, hlam⟩
  exact (ciSup_le fun p ↦ (hlam p).1).trans (le_ciInf fun p ↦ (hlam p).2)

end StationaryTheorems

/-! ### Source Erratum 1 (`sn-article.tex:2130`) Counterexample and Repairs -/

section Erratum1

/-- **Counterexample to `sn-article.tex:2130`** on the genuine infinite-dimensional real Hilbert
space $\ell^2(\mathbb{N}, \mathbb{R})$ (`stdL2Basis`) satisfying all standing hypotheses of the
paper ($T = \mathrm{id}$, $D_0 = 0$, $\beta_{T,p} = 1$, $\beta_{D_0,p} = 0$, $\varpi \equiv 1$,
$g_0 = \|\cdot\| \in \Gamma_0$, $\lambda = 2 > 0$, $\mu = 1 > 0$, $\overline{\chi} = 0$, $\eta = 1$,
$m = 2 \ge 1$):
both stationary conditions at `sn-article.tex:2129-2130` hold (with $\beta_p = -1$ and
$\sum_{j=0}^{1} (-1)^j \cdot 1^{1-j} = 0$), yet $\eta = 1$ violates $\eta < 1$. -/
theorem erratum1_line2130_counterexample :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let v := HilbertBasis.stdL2Basis
    let T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let D₀ : H →L[ℝ] H := 0
    let βT : ℕ → ℝ := fun _ ↦ 1
    let βD₀ : ℕ → ℝ := fun _ ↦ 0
    let ϖ : ℕ → ℝ := fun _ ↦ 1
    let g₀ : H → EReal := fun z ↦ (‖z‖ : EReal)
    let lam : ℝ := 2
    let μ : ℝ := 1
    let chiBar : ℝ := 0
    let η : ℝ := 1
    let m : ℕ := 2
    (∀ p, (T.adjoint.comp T) (v p) = βT p • v p) ∧
      (∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p) ∧
      VariationalAnalysis.InGamma0 g₀ ∧
      0 < lam ∧ 0 < μ ∧ 0 ≤ chiBar ∧ 0 < η ∧ 1 ≤ m ∧
      (∀ p, |statEigBeta βT βD₀ lam (μ * chiBar) p| ≤ 1) ∧
      (∀ p, ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
        (∑ j ∈ Finset.range m,
          statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
        η ^ (2 * m) ≤ 1) ∧
      ¬ (η < 1) := by
  intro H v T D₀ βT βD₀ ϖ g₀ lam μ chiBar η m
  have hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p := fun p ↦ by
    simp [T, βT, ContinuousLinearMap.adjoint_id]
  have hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p := fun p ↦ by
    simp [D₀, βD₀]
  have hβ : ∀ p, statEigBeta βT βD₀ lam (μ * chiBar) p = -1 := fun p ↦ by
    simp [statEigBeta, βT, βD₀, lam, μ, chiBar]
    norm_num
  have hcond1 : ∀ p, |statEigBeta βT βD₀ lam (μ * chiBar) p| ≤ 1 := fun p ↦ by
    rw [hβ p]
    norm_num
  have hcond2 : ∀ p, ϖ p * (lam / (1 + lam * (μ * chiBar))) ^ 2 *
      (∑ j ∈ Finset.range m,
        statEigBeta βT βD₀ lam (μ * chiBar) p ^ j * η ^ (m - j - 1)) ^ 2 +
      η ^ (2 * m) ≤ 1 := fun p ↦ by
    simp only [hβ p, m, η, ϖ, lam, μ, chiBar, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    norm_num
  exact ⟨hT, hD₀, inGamma0_norm, by norm_num, by norm_num, le_rfl, by norm_num, by omega,
    hcond1, hcond2, by norm_num⟩

/-- Weak consequence that holds unconditionally from the second inequality of
`sn-article.tex:2130` for any $m \ge 1$ and $\varpi_p > 0$: $|\eta| \le 1$. -/
theorem erratum1_weak_eta_le_one {ι : Type*} [Nonempty ι] {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p)
    {βT βD₀ : ι → ℝ} {lam chi η : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcond : ∀ p, ϖ p * (lam / (1 + lam * chi)) ^ 2 *
      (∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j * η ^ (m - j - 1)) ^ 2 +
      η ^ (2 * m) ≤ 1) :
    |η| ≤ 1 := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have hp0 := hcond p₀
  have hϖ0 := hpos p₀
  have hterm : 0 ≤ ϖ p₀ * (lam / (1 + lam * chi)) ^ 2 *
      (∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p₀ ^ j * η ^ (m - j - 1)) ^ 2 := by
    positivity
  have hpow : |η| ^ (2 * m) ≤ (1 : ℝ) ^ (2 * m) := by
    have h2m : η ^ (2 * m) = |η| ^ (2 * m) := by
      rw [pow_mul, ← sq_abs η, ← pow_mul]
    rw [one_pow]
    linarith
  exact le_of_pow_le_pow_left₀ (by omega) zero_le_one hpow

private lemma sum_pow_ne_zero_of_odd {m : ℕ} (hm_odd : Odd m) (β : ℝ) :
    ∑ j ∈ Finset.range m, β ^ j ≠ 0 := by
  have hm_pos : 0 < m := hm_odd.pos
  by_cases hβ1 : β = 1
  · subst hβ1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr hm_pos.ne'
  · intro hsum_zero
    have hgeom : (1 - β) * ∑ j ∈ Finset.range m, β ^ j = 1 - β ^ m := by
      have h := geom_sum_mul_neg β m
      linarith
    rw [hsum_zero, mul_zero] at hgeom
    have hβm : β ^ m = 1 := by linarith
    rcases lt_trichotomy β 0 with hneg | rfl | hpos_β
    · linarith [hm_odd.pow_neg hneg]
    · simp [hm_pos.ne'] at hβm
    · have h1m : β ^ m = 1 ^ m := by simpa using hβm
      exact hβ1 ((pow_left_inj₀ hpos_β.le zero_le_one hm_pos.ne').mp h1m)

/-- **Sharp Repair 1 of `sn-article.tex:2130`**: for every **odd** layer count $m$ (`Odd m`),
if $\varpi_p > 0$, $\lambda > 0$, $\chi \ge 0$, and the second condition of `sn-article.tex:2130`
holds at any eigenmode $p$, then $|\eta| < 1$ (and in particular $\eta < 1$). -/
theorem erratum1_repair_odd_m {ι : Type*} {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p)
    {βT βD₀ : ι → ℝ} {lam chi η : ℝ} (hlam : 0 < lam) (hχ : 0 ≤ chi)
    {m : ℕ} (hm_odd : Odd m) {p : ι}
    (hcond : ϖ p * (lam / (1 + lam * chi)) ^ 2 *
      (∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j * η ^ (m - j - 1)) ^ 2 +
      η ^ (2 * m) ≤ 1) :
    |η| < 1 ∧ η < 1 := by
  have hm_pos : 0 < m := hm_odd.pos
  have hϖp := hpos p
  have hratio_pos : 0 < lam / (1 + lam * chi) := div_pos hlam (by positivity)
  have hterm : 0 ≤ ϖ p * (lam / (1 + lam * chi)) ^ 2 *
      (∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j * η ^ (m - j - 1)) ^ 2 := by
    positivity
  have hη_le : |η| ≤ 1 := by
    have hpow : |η| ^ (2 * m) ≤ (1 : ℝ) ^ (2 * m) := by
      have h2m : η ^ (2 * m) = |η| ^ (2 * m) := by
        rw [pow_mul, ← sq_abs η, ← pow_mul]
      rw [one_pow]
      linarith
    exact le_of_pow_le_pow_left₀ (by omega) zero_le_one hpow
  have hη_ne1 : η ≠ 1 := by
    intro hη1
    subst hη1
    simp only [one_pow, mul_one] at hcond
    have hsq_nonpos : ϖ p * (lam / (1 + lam * chi)) ^ 2 *
        (∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j) ^ 2 ≤ 0 := by linarith
    have hsum_zero : ∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j = 0 :=
      sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hsq_nonpos (mul_pos hϖp (pow_pos hratio_pos 2)))
        (sq_nonneg _))
    exact sum_pow_ne_zero_of_odd hm_odd _ hsum_zero
  have hη_neg1 : η ≠ -1 := by
    intro hηm1
    subst hηm1
    have hpow2m : ((-1 : ℝ) ^ (2 * m)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow2m] at hcond
    have hsq_nonpos : ϖ p * (lam / (1 + lam * chi)) ^ 2 *
        (∑ j ∈ Finset.range m,
          statEigBeta βT βD₀ lam chi p ^ j * (-1 : ℝ) ^ (m - j - 1)) ^ 2 ≤ 0 := by linarith
    have hsum_zero :
        ∑ j ∈ Finset.range m, statEigBeta βT βD₀ lam chi p ^ j * (-1 : ℝ) ^ (m - j - 1) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hsq_nonpos (mul_pos hϖp (pow_pos hratio_pos 2)))
        (sq_nonneg _))
    set β := statEigBeta βT βD₀ lam chi p
    have hrewrite :
        ∑ j ∈ Finset.range m, β ^ j * (-1 : ℝ) ^ (m - j - 1) =
          ∑ j ∈ Finset.range m, (-β) ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have hpar : (-1 : ℝ) ^ (m - j - 1) = (-1 : ℝ) ^ j := by
        obtain ⟨k, rfl⟩ := hm_odd
        have heq : 2 * k + 1 - j - 1 + j = 2 * k := by omega
        calc (-1 : ℝ) ^ (2 * k + 1 - j - 1)
            = (-1 : ℝ) ^ (2 * k + 1 - j - 1) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
                rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
          _ = ((-1 : ℝ) ^ (2 * k + 1 - j - 1) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
          _ = (-1 : ℝ) ^ (2 * k + 1 - j - 1 + j) * (-1 : ℝ) ^ j := by rw [← pow_add]
          _ = (-1 : ℝ) ^ (2 * k) * (-1 : ℝ) ^ j := by rw [heq]
          _ = (-1 : ℝ) ^ j := by rw [pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpar, ← mul_pow, mul_neg_one]
    rw [hrewrite] at hsum_zero
    exact sum_pow_ne_zero_of_odd hm_odd (-β) hsum_zero
  have habs_lt : |η| < 1 := by
    refine lt_of_le_of_ne hη_le fun h ↦ ?_
    rcases (abs_eq zero_le_one).mp h with rfl | rfl
    · exact hη_ne1 rfl
    · exact hη_neg1 rfl
  exact ⟨habs_lt, (abs_lt.mp habs_lt).2⟩

/-- **Sharp Repair 2 of `sn-article.tex:2130`**: for **all** $m \ge 1$ (even or odd), assuming
`[Nonempty ι]`, bounded joint eigenbasis $T^*T, D_0^*D_0$, $0 < \varpi_p \le w_{\max}$,
$\lambda > 0$, $\mu \ge 0$, $\overline{\chi} \ge 0$, the stationary Lipschitz hypothesis
$\theta_m / 2^{m-1} \le 1$ itself (rather than only the weaker bound `\eqref{e:looserLipb}`) implies
$|\eta| < 1$ (and hence $\eta < 1$). -/
theorem erratum1_repair_theta_le_one {ι X Y Z : Type*} [Nonempty ι] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D₀ : X →L[ℝ] Z) (βT βD₀ : ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD₀ : ∀ p, (D₀.adjoint.comp D₀) (v p) = βD₀ p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMax : ℝ} (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {lam μ chiBar η : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) (hχ : 0 ≤ chiBar)
    {m : ℕ} (hm : 1 ≤ m)
    (hθ : vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
      (fun _ ↦ η) chiBar m / (2 : ℝ) ^ (m - 1) ≤ 1) :
    |η| < 1 ∧ η < 1 := by
  obtain ⟨p₀⟩ := ‹Nonempty ι›
  have habs_lt : |η| < 1 := by
    by_contra hnot
    have hη_ge : 1 ≤ |η| := not_lt.mp hnot
    have hη_sq : 1 ≤ η ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 ≤ |η| ^ 2 := pow_le_pow_left₀ zero_le_one hη_ge 2
      simpa [sq_abs] using h1
    have hbdd_a : ∀ i n,
        BddAbove (Set.range fun p : ι ↦
          Real.diagQuadMaxEig
            (eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar i n p ^ 2)
            (ϖ p * eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
              (fun _ ↦ η) chiBar i n p ^ 2)
            (etaProd (fun _ ↦ η) i n ^ 2)) := fun i n ↦
      bddAbove_vnnSpectralA_range ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η)
        chiBar i n hpos
        (bddAbove_abs_of_eigenvector v _ _
          (rangeProdW_rescaled_eig v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
            (fun _ ↦ lam) (fun _ ↦ μ) chiBar i n))
        (bddAbove_abs_of_eigenvector v _ _
          (leakageBiasOp_rescaled_eig v T (fun _ ↦ D₀) βT (fun _ ↦ βD₀) hT (fun _ ↦ hD₀)
            (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar i n))
        hwMax hup
    have ha_ge_one : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n →
        1 ≤ Real.sqrt (vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
          (fun _ ↦ η) chiBar i n) := fun {i n} hi hin ↦ by
      have hle_p0 := le_ciSup (hbdd_a i n) p₀
      have hadd : etaProd (fun _ ↦ η) i n ^ 2 ≤
          vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar i n := by
        have hϖ := hpos p₀
        have hdiag := Real.add_le_diagQuadMaxEig (d := etaProd (fun _ ↦ η) i n ^ 2)
          (sq_nonneg (eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar i n p₀))
          (by positivity :
            0 ≤ ϖ p₀ * eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
              (fun _ ↦ η) chiBar i n p₀ ^ 2)
        have hdrop : etaProd (fun _ ↦ η) i n ^ 2 ≤
            ϖ p₀ * eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
              (fun _ ↦ η) chiBar i n p₀ ^ 2 + etaProd (fun _ ↦ η) i n ^ 2 :=
          le_add_of_nonneg_left (by positivity)
        exact hdrop.trans (hdiag.trans hle_p0)
      have hpow_ge : 1 ≤ etaProd (fun _ ↦ η) i n ^ 2 := by
        rw [etaProd_stationary_eq η i n, ← pow_mul]
        have h1 : (1 : ℝ) ^ (n + 1 - i) ≤ (η ^ 2) ^ (n + 1 - i) :=
          pow_le_pow_left₀ zero_le_one hη_sq _
        simpa [← pow_mul, mul_comm 2 (n + 1 - i)] using h1
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hpow_ge.trans hadd)
    have hdiag_gt_one : ∀ {n : ℕ}, 1 ≤ n →
        1 < Real.sqrt (vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
          (fun _ ↦ η) chiBar n n) := fun {n} hn ↦ by
      have hle_p0 : Real.diagQuadMaxEig
          (eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n n p₀ ^ 2)
          (ϖ p₀ * eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
            (fun _ ↦ η) chiBar n n p₀ ^ 2)
          (etaProd (fun _ ↦ η) n n ^ 2) ≤
          vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar n n :=
        le_ciSup (hbdd_a n n) p₀
      have hϖ := hpos p₀
      have hdiag := (Real.add_le_diagQuadMaxEig (d := etaProd (fun _ ↦ η) n n ^ 2)
        (sq_nonneg (eigBetaProd βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) chiBar n n p₀))
        (by positivity :
          0 ≤ ϖ p₀ * eigTildeBeta βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
            (fun _ ↦ η) chiBar n n p₀ ^ 2)).trans hle_p0
      rw [eigTildeBeta_self _ _ _ _ _ _ hn p₀, etaProd_self, rescaledChi_def] at hdiag
      have hden_pos : 0 < 1 + lam * (μ * chiBar) := by positivity
      have hratio_pos : 0 < lam / (1 + lam * (μ * chiBar)) := div_pos hlam hden_pos
      have hterm_pos : 0 < ϖ p₀ * (lam / (1 + lam * (μ * chiBar))) ^ 2 := by positivity
      have hgt : 1 < vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
          (fun _ ↦ η) chiBar n n := by linarith
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hgt
    have hθ_gt : ∀ n : ℕ, 1 ≤ n →
        (2 : ℝ) ^ (n - 1) <
          vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar n := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            rw [vnnSpectralTheta_succ]
            simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, vnnSpectralTheta_zero,
              one_mul, pow_zero]
            exact hdiag_gt_one (le_refl 1)
          | succ r =>
            have hk : 1 ≤ r + 1 := Nat.succ_pos r
            rw [vnnSpectralTheta_succ]
            have hIcc : Finset.Icc 1 (r + 1 + 1) =
                insert 1 (Finset.Icc 2 (r + 1 + 1)) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnot : (1 : ℕ) ∉ Finset.Icc 2 (r + 1 + 1) := by simp
            rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, vnnSpectralTheta_zero, one_mul]
            have hfirst : 1 ≤ Real.sqrt (vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
                (fun _ ↦ η) chiBar 1 (r + 1 + 1)) := ha_ge_one (le_refl 1) (by omega)
            have hrest :
                ∑ i ∈ Finset.Icc 2 (r + 1 + 1), (2 : ℝ) ^ (i - 2) <
                  ∑ i ∈ Finset.Icc 2 (r + 1 + 1),
                    vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η)
                      chiBar (i - 1) *
                      Real.sqrt (vnnSpectralA ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ)
                        (fun _ ↦ η) chiBar i (r + 1 + 1)) := by
              refine Finset.sum_lt_sum (fun i hi ↦ ?_)
                ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩, ?_⟩
              · have hi_mem := Finset.mem_Icc.mp hi
                have hih := ih (i - 1) (by omega) (by omega)
                have hsqrt := ha_ge_one (by omega : 1 ≤ i) hi_mem.2
                have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (i - 2) := by positivity
                have hpow_eq : i - 1 - 1 = i - 2 := by omega
                rw [hpow_eq] at hih
                simpa only [mul_one] using
                  mul_le_mul hih.le hsqrt zero_le_one (hpow_nonneg.trans hih.le)
              · have hih := ih 1 (by omega) (le_refl 1)
                have hsqrt := ha_ge_one (by omega : 1 ≤ 2) (by omega : 2 ≤ r + 1 + 1)
                simp only [Nat.sub_self, pow_zero] at hih ⊢
                have hprod := mul_lt_mul_of_pos_right hih (lt_of_lt_of_le zero_lt_one hsqrt)
                nlinarith
            have hpow_eq := one_add_sum_Icc_two_pow_two_sub_two (r + 1) hk
            rw [Nat.add_sub_cancel]
            linarith
    have hgt_m := hθ_gt m hm
    have hdiv_gt : 1 <
        vnnSpectralTheta ϖ βT (fun _ ↦ βD₀) (fun _ ↦ lam) (fun _ ↦ μ) (fun _ ↦ η) chiBar m /
          (2 : ℝ) ^ (m - 1) := (lt_div_iff₀ (by positivity)).mpr (by simpa using hgt_m)
    linarith
  exact ⟨habs_lt, (abs_lt.mp habs_lt).2⟩

end Erratum1

/-! ### Section 5 and Joint Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- **Infinite-dimensional joint non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$
(`stdL2Basis`)** modeled on Section 5 (`\eqref{e:defnormwex}`):
- forward operator $T = \mathrm{diag}(n \mapsto (n + 1)^{-1})$ is compact (`IsCompactOperator T`)
  with $\beta_{T,p} = (p + 1)^{-2}$;
- regularization operator $D_0 = \mathrm{id}$ is non-compact (`¬ IsCompactOperator D₀`) and
  $D_n = \sqrt{\tau_n} D_0$ with $\tau_n = 10^{-2}$;
- weights $\varpi_p = \beta_{T,p}^2 + 10^{-2} \in [10^{-2}, 101/100]$ match `\eqref{e:defnormwex}`;
- regularizer $g = \|\cdot\| + \overline{\chi} \frac{1}{2}\|\cdot\|^2$ ($\overline{\chi} = 1/10$,
  $\lambda_n = 1/2$, $\mu_n = 1$, $\eta_n = 1/2$, $m = 3$);
verifying simultaneously the Algorithm 1 / raw-to-rescaled identities, `prop_lipVNN_bias_weighted`,
`cor_looserLipb`, `prop_lipVNN_proj`, `vnnProjTheta_le_vnnSpectralTheta`, `prop_lipVNN_proj2`, and
`prop_influencephi` (`vnnHatThetaTerm_zero_le_one`). -/
theorem stdL2_infiniteDim_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let v := HilbertBasis.stdL2Basis
    let cT : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let hcT : BddAbove (Set.range fun n ↦ |cT n|) :=
      ⟨1, by
        rintro _ ⟨n, rfl⟩
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        dsimp [cT]
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ hn (by positivity)⟩
    let T : H →L[ℝ] H := v.diagonalCLM cT hcT
    let D₀ : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let τ : ℕ → ℝ := fun _ ↦ 1 / 100
    let D : ℕ → H →L[ℝ] H := fun k ↦ Real.sqrt (τ k) • D₀
    let βT : ℕ → ℝ := fun p ↦ cT p ^ 2
    let βD : ℕ → ℕ → ℝ := fun _ _ ↦ 1 / 100
    let ϖ : ℕ → ℝ := fun p ↦ βT p ^ 2 + 1 / 100
    let hpos : ∀ p, 0 < ϖ p := fun p ↦ by dsimp [ϖ]; positivity
    let hlow : ∀ p, (1 / 100 : ℝ) ≤ ϖ p := fun p ↦ by
      dsimp [ϖ]; linarith [sq_nonneg (βT p)]
    let hup : ∀ p, ϖ p ≤ 101 / 100 := fun p ↦ by
      dsimp [ϖ, βT, cT]
      have hn : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
      have hc : 1 / ((p : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
      have hc0 : 0 ≤ 1 / ((p : ℝ) + 1) := by positivity
      have hsq1 : (1 / ((p : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
      have hsq : ((1 / ((p : ℝ) + 1)) ^ 2) ^ 2 ≤ 1 := by nlinarith
      linarith
    let g₀ : H → EReal := fun z ↦ (‖z‖ : EReal)
    let chiBar : ℝ := 1 / 10
    let g : H → EReal := fun z ↦ g₀ z + (chiBar : EReal) * VariationalAnalysis.halfNormSq z
    let lam : ℕ → ℝ := fun _ ↦ 1 / 2
    let μ : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun _ ↦ 1 / 2
    let m : ℕ := 3
    let e := v.weightedEquiv hpos (by norm_num : (0 : ℝ) < 1 / 100) hlow
      (by norm_num : (0 : ℝ) < 101 / 100) hup
    let S := vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
      (rescaledProxOp g₀ lam μ chiBar) m
    let netOut : WithLp 2 (H × v.WeightedScale ϖ hpos) → H := fun z ↦
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp g₀ lam μ chiBar) (e z.snd) z.fst m
    let F1 := ContinuousLinearMap.id ℝ H
    let sisoOut : v.WeightedScale ϖ hpos → H := fun b₀ ↦
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp g₀ lam μ chiBar) (e b₀) (F1 (e b₀)) m
    let θ := vnnSpectralTheta ϖ βT βD lam μ η chiBar m
    let θBar := vnnProjTheta ϖ βT βD lam μ η chiBar m
    let θHat1 := vnnHatThetaTerm ϖ βT βD lam μ η chiBar (fun _ ↦ (1 : ℝ)) m
    let θHat0 := vnnHatThetaTerm ϖ βT βD lam μ η chiBar (fun _ ↦ (0 : ℝ)) m
    IsCompactOperator T ∧ ¬ IsCompactOperator D₀ ∧
      (∀ p, (T.adjoint.comp T) (v p) = βT p • v p) ∧
      (∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p) ∧
      (∀ (y : H) (n : ℕ) (x : H),
        VariationalAnalysis.proximalOp g (Real.toNNReal (lam n * μ n))
          (x - lam n • gradient (tikhonovObj T D₀ y (τ n)) x) =
          unfoldedRawStep T D g lam μ (T.adjoint y) n x) ∧
      (∀ b₀ x₀ n, unfoldedRawNet T D g lam μ b₀ x₀ n =
        unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n) ∧
      (LipschitzWith (Real.toNNReal (θ / (2 : ℝ) ^ (m - 1))) S ∧
        Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar 1 m) ≤ θ / (2 : ℝ) ^ (m - 1) ∧
        θ / (2 : ℝ) ^ (m - 1) ≤
          (∏ n ∈ Finset.Icc 1 m, vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ)) ∧
      (LipschitzWith (Real.toNNReal (θBar / (2 : ℝ) ^ (m - 1))) netOut ∧
        θBar ≤ θ) ∧
      (LipschitzWith (Real.toNNReal (θHat1 / (2 : ℝ) ^ (m - 1))) sisoOut ∧
        θHat0 ≤ θHat1) := by
  intro H v cT hcT T D₀ τ D βT βD ϖ hpos hlow hup g₀ chiBar g lam μ η m e S netOut F1
    sisoOut θ θBar θHat1 θHat0
  have hcT_lim : Tendsto cT cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_comp : IsCompactOperator T := v.isCompactOperator_diagonalCLM hcT_lim hcT
  have hD₀_noncomp : ¬ IsCompactOperator D₀ := by
    have hone := HilbertBasis.not_isCompactOperator_diagonalCLM_one_stdL2
    rw [HilbertBasis.stdL2Basis.diagonalCLM_one] at hone
    exact hone
  have hT_eig : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p := fun p ↦
    diagonalCLM_adjoint_comp_self_basis v cT hcT p
  have hD_eig : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p := fun n p ↦ by
    have hadj : (D n).adjoint = Real.sqrt (τ n) • D₀ := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
      simp [D, D₀, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    have hsqrt : Real.sqrt (τ n) * Real.sqrt (τ n) = 1 / 100 :=
      Real.mul_self_sqrt (by norm_num [τ])
    rw [ContinuousLinearMap.comp_apply, hadj]
    simp only [D, D₀, smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_smul, hsqrt, βD]
  have hτ_nn : ∀ n, 0 ≤ τ n := fun _ ↦ by norm_num [τ]
  have hgrad := fun (y : H) (n : ℕ) (x : H) ↦
    tikhonovGradStep_eq_unfoldedRawStep T D₀ g lam μ τ hτ_nn y n x
  have hraw : ∀ b₀ x₀ n, unfoldedRawNet T D g lam μ b₀ x₀ n =
      unfoldedRescaledNet T D g₀ lam μ chiBar b₀ x₀ n := fun b₀ x₀ n ↦
    unfoldedRawNet_eq_unfoldedRescaledNet T D (inGamma0_norm (X := H)) (by norm_num [chiBar])
      (fun _ ↦ rfl) (fun _ ↦ by norm_num [lam]) (fun _ ↦ by norm_num [μ]) b₀ x₀ n
  have hwMin : (0 : ℝ) < 1 / 100 := by norm_num
  have hwMax : (0 : ℝ) < 101 / 100 := by norm_num
  have hlam : ∀ n, 0 < lam n := fun _ ↦ by norm_num [lam]
  have hμ : ∀ n, 0 < μ n := fun _ ↦ by norm_num [μ]
  have hχ : 0 ≤ chiBar := by norm_num [chiBar]
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hbias := prop_lipVNN_bias_weighted v T D βT βD hT_eig hD_eig hpos hwMin hlow hwMax hup
    inGamma0_norm hlam hμ chiBar hχ η hm1
  have hproj := prop_lipVNN_proj v T D βT βD hT_eig hD_eig hpos hwMin hlow hwMax hup
    inGamma0_norm hlam hμ chiBar hχ η hm1
  have hproj_le := vnnProjTheta_le_vnnSpectralTheta v T D βT βD hT_eig hD_eig hpos hwMin hlow
    hwMax hup lam μ η chiBar hm1
  have hφ1 : BddAbove (Set.range fun _ : ℕ ↦ |(1 : ℝ)|) := ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩
  have hsiso := prop_lipVNN_proj2 v T D βT βD hT_eig hD_eig hpos hwMin hlow hwMax hup
    inGamma0_norm hlam hμ chiBar hχ η hφ1 hm2
  have hsiso_eq : v.diagonalCLM (fun _ ↦ (1 : ℝ)) hφ1 = F1 := by
    ext1 u
    apply v.repr.injective
    ext p
    rw [HilbertBasis.repr_diagonalCLM_apply, one_mul]
    rfl
  have hs_out_eq : sisoOut = fun b₀ ↦
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp (fun z : H ↦ (‖z‖ : EReal)) lam μ chiBar)
        (v.weightedEquiv hpos hwMin hlow hwMax hup b₀)
        ((v.diagonalCLM (fun _ ↦ (1 : ℝ)) hφ1)
          (v.weightedEquiv hpos hwMin hlow hwMax hup b₀)) m := by
    ext b₀
    dsimp only [sisoOut]
    rw [← hsiso_eq]
  have hsiso_lip : LipschitzWith (Real.toNNReal (θHat1 / (2 : ℝ) ^ (m - 1))) sisoOut := by
    have h1 : LipschitzWith (Real.toNNReal (θHat1 / (2 : ℝ) ^ (m - 1)))
        (fun b₀ ↦ unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar)
          (rescaledBiasOp lam μ chiBar) η
          (rescaledProxOp (fun z : H ↦ (‖z‖ : EReal)) lam μ chiBar)
          (v.weightedEquiv hpos hwMin hlow hwMax hup b₀)
          ((v.diagonalCLM (fun _ ↦ (1 : ℝ)) hφ1)
            (v.weightedEquiv hpos hwMin hlow hwMax hup b₀)) m) := hsiso.1
    rwa [← hs_out_eq] at h1
  have hstep : ∀ n ∈ Finset.Icc 1 m, ∀ p, lam n * (βT p + βD n p) ≤ 1 := fun n _ p ↦ by
    have hn : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hc : 1 / ((p : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn (by positivity)
    have hc0 : 0 ≤ 1 / ((p : ℝ) + 1) := by positivity
    have hβp : βT p ≤ 1 := by dsimp [βT, cT]; nlinarith
    dsimp [lam, βD]
    linarith
  have hmono : θHat0 ≤ θHat1 := vnnHatThetaTerm_zero_le_one v T D βT βD hT_eig hD_eig hpos hwMax
    hup hlam (fun n ↦ (hμ n).le) hχ (fun _ ↦ by norm_num [η]) hstep
  exact ⟨hT_comp, hD₀_noncomp, hT_eig, hD_eig, hgrad, hraw, hbias, ⟨hproj.1, hproj_le⟩,
    ⟨hsiso_lip, hmono⟩⟩

/-- **Joint intended-domain witness on `EuclideanSpace ℝ (Fin 4)`** for both **Proposition
`prop:ab-bias`** (strict $\alpha$-averagedness with $\alpha = 3/4 < 1$, non-scalar $T$ and $D_0$,
non-constant positive weights $\varpi = [3/16, 1/8, 1/16, 3/16]$, non-smooth norm activation
$g_0 = \|\cdot\|$, $m = 2$, leakage $\eta \equiv 1/4$) and **Proposition `prop:leakage`**
(non-existence of a $1$-Lipschitz or $\alpha$-averaged constant at $\eta \equiv 1$ on the same
model). -/
theorem euclidean4_averaged_and_leakage_witness :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let v4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toHilbertBasis
    let cT : Fin 4 → ℝ := ![1, 3 / 5, 4 / 5, 0]
    let cD : Fin 4 → ℝ := ![0, 4 / 5, 3 / 5, 1]
    let hcT : BddAbove (Set.range fun p ↦ |cT p|) :=
      ⟨1, by rintro _ ⟨p, rfl⟩; fin_cases p <;> norm_num [cT]⟩
    let hcD : BddAbove (Set.range fun p ↦ |cD p|) :=
      ⟨1, by rintro _ ⟨p, rfl⟩; fin_cases p <;> norm_num [cD]⟩
    let T : E4 →L[ℝ] E4 := v4.diagonalCLM cT hcT
    let D₀ : E4 →L[ℝ] E4 := v4.diagonalCLM cD hcD
    let D : ℕ → E4 →L[ℝ] E4 := fun _ ↦ D₀
    let ϖ : Fin 4 → ℝ := ![3 / 16, 1 / 8, 1 / 16, 3 / 16]
    let hpos : ∀ p, 0 < ϖ p := fun p ↦ by fin_cases p <;> norm_num [ϖ]
    let hlow : ∀ p, (1 / 16 : ℝ) ≤ ϖ p := fun p ↦ by fin_cases p <;> norm_num [ϖ]
    let hup : ∀ p, ϖ p ≤ 3 / 16 := fun p ↦ by fin_cases p <;> norm_num [ϖ]
    let g₀ : E4 → EReal := fun z ↦ (‖z‖ : EReal)
    let lam : ℕ → ℝ := fun _ ↦ 1
    let μ : ℕ → ℝ := fun _ ↦ 1
    let chiBar : ℝ := 0
    let η_leak : ℕ → ℝ := fun _ ↦ 1 / 4
    let η_unit : ℕ → ℝ := fun _ ↦ 1
    let m : ℕ := 2
    let e := v4.weightedEquiv hpos (by norm_num : (0 : ℝ) < 1 / 16) hlow
      (by norm_num : (0 : ℝ) < 3 / 16) hup
    let S_leak := vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar)
      η_leak (rescaledProxOp g₀ lam μ chiBar) m
    let S_unit := vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar)
      η_unit (rescaledProxOp g₀ lam μ chiBar) m
    IsAveraged (3 / 4 : ℝ) S_leak ∧ LipschitzWith 1 S_leak ∧
      ¬ LipschitzWith 1 S_unit ∧ ∀ α : ℝ, ¬ IsAveraged α S_unit := by
  intro E4 v4 cT cD hcT hcD T D₀ D ϖ hpos hlow hup g₀ lam μ chiBar η_leak η_unit m e
    S_leak S_unit
  let βT : Fin 4 → ℝ := fun p ↦ cT p ^ 2
  let βD : ℕ → Fin 4 → ℝ := fun _ p ↦ cD p ^ 2
  have hT_eig : ∀ p, (T.adjoint.comp T) (v4 p) = βT p • v4 p := fun p ↦
    diagonalCLM_adjoint_comp_self_basis v4 cT hcT p
  have hD_eig : ∀ n p, ((D n).adjoint.comp (D n)) (v4 p) = βD n p • v4 p := fun _ p ↦
    diagonalCLM_adjoint_comp_self_basis v4 cD hcD p
  have hβ_sum : ∀ p : Fin 4, βT p + βD 0 p = 1 := fun p ↦ by
    fin_cases p <;> norm_num [βT, βD, cT, cD]
  have heig0 : ∀ n p, eigBeta βT βD lam μ chiBar n p = 0 := fun n p ↦ by
    rw [eigBeta_def, rescaledChi_def]
    have hsum : βT p + βD n p = 1 := by
      have hp := hβ_sum p
      simpa [βD] using hp
    rw [hsum]
    norm_num [lam, μ, chiBar]
  have hprod0 : ∀ {i n : ℕ}, i ≤ n → ∀ p, eigBetaProd βT βD lam μ chiBar i n p = 0 := by
    intro i n hin p
    rw [eigBetaProd_def]
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hin, le_refl n⟩) (heig0 n p)
  have htilde : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n → ∀ p,
      eigTildeBeta βT βD lam μ η_leak chiBar i n p = (1 / 4 : ℝ) ^ (n - i) := by
    intro i n hi hin p
    rw [eigTildeBeta_eq_sum_Ico_add βT βD lam μ η_leak chiBar hin p]
    have hsum0 : ∑ j ∈ Finset.Ico i n,
        eigBetaProd βT βD lam μ chiBar (j + 1) n p *
          (lam j * etaProd η_leak i (j - 1) / (1 + lam j * rescaledChi μ chiBar j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j + 1 ≤ n := (Finset.mem_Ico.mp hj).2
      rw [hprod0 hj_le p, zero_mul]
    rw [hsum0, zero_add]
    have heta : etaProd η_leak i (n - 1) = (1 / 4 : ℝ) ^ (n - i) := by
      have heq := etaProd_stationary_eq (1 / 4 : ℝ) i (n - 1)
      have hpow : (n - 1) + 1 - i = n - i := by omega
      rwa [hpow] at heq
    rw [heta, rescaledChi_def]
    simp [lam, μ, chiBar]
  have hA11 : vnnSpectralA ϖ βT βD lam μ η_leak chiBar 1 1 = 1 / 4 := by
    rw [vnnSpectralA_def]
    have hfn : (fun p : Fin 4 ↦ Real.diagQuadMaxEig
        (eigBetaProd βT βD lam μ chiBar 1 1 p ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η_leak chiBar 1 1 p ^ 2)
        (etaProd η_leak 1 1 ^ 2)) = fun p ↦ ϖ p + 1 / 16 := by
      ext p
      rw [hprod0 (le_refl 1) p, htilde (le_refl 1) (le_refl 1) p, etaProd_self]
      have hη1 : η_leak 1 = 1 / 4 := rfl
      rw [zero_pow two_ne_zero, hη1, diagQuadMaxEig_zero_left (by have := hpos p; positivity)]
      norm_num
    rw [hfn]
    refine le_antisymm (ciSup_le fun p ↦ by fin_cases p <;> norm_num [ϖ]) ?_
    have hle := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun p : Fin 4 ↦ ϖ p + 1 / 16)) 0
    have h0 : ϖ 0 + 1 / 16 = 1 / 4 := by norm_num [ϖ]
    linarith
  have hA22 : vnnSpectralA ϖ βT βD lam μ η_leak chiBar 2 2 = 1 / 4 := by
    rw [vnnSpectralA_def]
    have hfn : (fun p : Fin 4 ↦ Real.diagQuadMaxEig
        (eigBetaProd βT βD lam μ chiBar 2 2 p ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η_leak chiBar 2 2 p ^ 2)
        (etaProd η_leak 2 2 ^ 2)) = fun p ↦ ϖ p + 1 / 16 := by
      ext p
      rw [hprod0 (le_refl 2) p, htilde (by omega) (le_refl 2) p, etaProd_self]
      have hη2 : η_leak 2 = 1 / 4 := rfl
      rw [zero_pow two_ne_zero, hη2, diagQuadMaxEig_zero_left (by have := hpos p; positivity)]
      norm_num
    rw [hfn]
    refine le_antisymm (ciSup_le fun p ↦ by fin_cases p <;> norm_num [ϖ]) ?_
    have hle := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun p : Fin 4 ↦ ϖ p + 1 / 16)) 0
    have h0 : ϖ 0 + 1 / 16 = 1 / 4 := by norm_num [ϖ]
    linarith
  have hA12 : vnnSpectralA ϖ βT βD lam μ η_leak chiBar 1 2 = 1 / 64 := by
    rw [vnnSpectralA_def]
    have hfn : (fun p : Fin 4 ↦ Real.diagQuadMaxEig
        (eigBetaProd βT βD lam μ chiBar 1 2 p ^ 2)
        (ϖ p * eigTildeBeta βT βD lam μ η_leak chiBar 1 2 p ^ 2)
        (etaProd η_leak 1 2 ^ 2)) = fun p ↦ ϖ p / 16 + 1 / 256 := by
      ext p
      rw [hprod0 (by omega) p, htilde (le_refl 1) (by omega) p]
      have heta : etaProd η_leak 1 2 = 1 / 16 := by
        simpa [η_leak] using (etaProd_stationary_one (1 / 4 : ℝ) 2).trans (by norm_num)
      rw [zero_pow two_ne_zero, heta, diagQuadMaxEig_zero_left (by have := hpos p; positivity)]
      ring
    rw [hfn]
    refine le_antisymm (ciSup_le fun p ↦ by fin_cases p <;> norm_num [ϖ]) ?_
    have hle := le_ciSup
      (Set.Finite.bddAbove (Set.finite_range fun p : Fin 4 ↦ ϖ p / 16 + 1 / 256)) 0
    have h0 : ϖ 0 / 16 + 1 / 256 = 1 / 64 := by norm_num [ϖ]
    linarith
  have hθ1 : vnnSpectralTheta ϖ βT βD lam μ η_leak chiBar 1 = 1 / 2 := by
    rw [vnnSpectralTheta_succ]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, vnnSpectralTheta_zero, one_mul,
      hA11]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hθ2 : vnnSpectralTheta ϖ βT βD lam μ η_leak chiBar 2 = 3 / 8 := by
    rw [vnnSpectralTheta_succ, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by omega), Nat.sub_self, show 2 - 1 = 1 from rfl, vnnSpectralTheta_zero,
      one_mul, hθ1, hA12, hA22]
    rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hB_le : vnnSpectralB ϖ βT βD lam μ η_leak chiBar 2 (3 / 4) ≤ (11 / 8) ^ 2 := by
    rw [vnnSpectralB_def]
    refine ciSup_le fun p ↦ ?_
    rw [hprod0 (by omega : 1 ≤ 2) p, htilde (le_refl 1) (by omega : 1 ≤ 2) p]
    have heta : etaProd η_leak 1 2 = 1 / 16 := by
      simpa [η_leak] using (etaProd_stationary_one (1 / 4 : ℝ) 2).trans (by norm_num)
    rw [heta]
    have hdiag : Real.diagQuadMaxEig ((0 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2)
        (ϖ p * ((1 / 4 : ℝ) ^ (2 - 1)) ^ 2) ((1 / 16 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2) ≤
        (0 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 + ϖ p * ((1 / 4 : ℝ) ^ (2 - 1)) ^ 2 +
          (1 / 16 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 := by
      have hp := hpos p
      have hdiscr : ((0 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 + ϖ p * ((1 / 4 : ℝ) ^ (2 - 1)) ^ 2 +
            (1 / 16 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2) ^ 2 -
          4 * (0 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 * (1 / 16 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 ≤
          ((0 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2 + ϖ p * ((1 / 4 : ℝ) ^ (2 - 1)) ^ 2 +
            (1 / 16 - (2 : ℝ) ^ 2 * (1 - 3 / 4)) ^ 2) ^ 2 :=
        sub_le_self _ (by positivity)
      have hsqrt := (Real.sqrt_le_sqrt hdiscr).trans_eq (Real.sqrt_sq (by positivity))
      rw [Real.diagQuadMaxEig_def]
      linarith
    refine hdiag.trans ?_
    fin_cases p <;> norm_num [ϖ]
  have hcond : Real.sqrt (vnnSpectralB ϖ βT βD lam μ η_leak chiBar 2 (3 / 4)) -
      Real.sqrt (vnnSpectralA ϖ βT βD lam μ η_leak chiBar 1 2) ≤
      (2 : ℝ) ^ 2 * (3 / 4) - 2 * vnnSpectralTheta ϖ βT βD lam μ η_leak chiBar 2 := by
    have hB_sqrt : Real.sqrt (vnnSpectralB ϖ βT βD lam μ η_leak chiBar 2 (3 / 4)) ≤ 11 / 8 :=
      (Real.sqrt_le_sqrt hB_le).trans_eq (Real.sqrt_sq (by norm_num))
    have hA_sqrt : Real.sqrt (vnnSpectralA ϖ βT βD lam μ η_leak chiBar 1 2) = 1 / 8 := by
      rw [hA12, show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hA_sqrt, hθ2]
    linarith
  have havg := prop_ab_bias v4 T D βT βD hT_eig hD_eig hpos (by norm_num) hlow (by norm_num) hup
    inGamma0_norm (fun _ ↦ by norm_num [lam]) (fun _ ↦ by norm_num [μ]) chiBar (le_refl 0)
    η_leak (by omega : 1 ≤ 2) ⟨by norm_num, by norm_num⟩ hcond
  have hsens : ∃ (x : E4) (b b' : v4.WeightedScale ϖ hpos),
      (vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η_unit
        (rescaledProxOp g₀ lam μ chiBar) m (WithLp.toLp 2 (x, b))).fst ≠
      (vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η_unit
        (rescaledProxOp g₀ lam μ chiBar) m (WithLp.toLp 2 (x, b'))).fst := by
    refine ⟨0, 0, e.symm ((10 : ℝ) • v4 0), ?_⟩
    rw [vnnLayer_fst_eq_unfoldedLeakageNet, vnnLayer_fst_eq_unfoldedLeakageNet, e.apply_symm_apply,
      map_zero]
    have hstep1 : rescaledProxStep lam μ chiBar 1 = 1 := by
      ext; simp [rescaledProxStep_def, rescaledChi_def, lam, μ, chiBar]
    have hstep2 : rescaledProxStep lam μ chiBar 2 = 1 := by
      ext; simp [rescaledProxStep_def, rescaledChi_def, lam, μ, chiBar]
    have hR0 : ∀ n, rescaledProxOp g₀ lam μ chiBar n (0 : E4) = 0 := fun n ↦ by
      have hn : rescaledProxStep lam μ chiBar n = 1 := by
        ext; simp [rescaledProxStep_def, rescaledChi_def, lam, μ, chiBar]
      rw [rescaledProxOp_def, hn]
      exact VariationalAnalysis.proximalOp_norm_of_norm_le zero_lt_one (by simp)
    have hW0 : ∀ n, rescaledStateOp T D lam μ chiBar n (v4 0) = 0 := fun n ↦ by
      rw [rescaledStateOp_eig v4 T D βT βD hT_eig hD_eig lam μ chiBar n 0, heig0 n 0, zero_smul]
    have hnet0 : unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar)
        (rescaledBiasOp lam μ chiBar) η_unit (rescaledProxOp g₀ lam μ chiBar) 0 0 2 = 0 := by
      simp [unfoldedLeakageNet_succ, hR0]
    have hprox10 : rescaledProxOp g₀ lam μ chiBar 1 ((10 : ℝ) • v4 0) = (9 : ℝ) • v4 0 := by
      rw [rescaledProxOp_def, hstep1]
      have hnorm : ‖(10 : ℝ) • v4 0‖ = 10 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), v4.orthonormal.1 0, mul_one]
      have hprox := VariationalAnalysis.proximalOp_norm_of_lt_norm zero_lt_one
        (by rw [hnorm]; norm_num : ((1 : ℝ≥0) : ℝ) < ‖(10 : ℝ) • v4 0‖)
      rw [hnorm] at hprox
      change VariationalAnalysis.proximalOp g₀ 1 ((10 : ℝ) • v4 0) = (9 : ℝ) • v4 0
      rw [hprox, smul_smul]
      norm_num
    have hprox10_2 : rescaledProxOp g₀ lam μ chiBar 2 ((10 : ℝ) • v4 0) = (9 : ℝ) • v4 0 := by
      have hstep_eq : rescaledProxOp g₀ lam μ chiBar 2 = rescaledProxOp g₀ lam μ chiBar 1 := by
        rw [rescaledProxOp_def, rescaledProxOp_def, hstep1, hstep2]
      rw [hstep_eq, hprox10]
    have hcoef1 : lam 1 / (1 + lam 1 * rescaledChi μ chiBar 1) = 1 := by
      simp [lam, rescaledChi_def, chiBar]
    have hcoef2 : lam 2 / (1 + lam 2 * rescaledChi μ chiBar 2) = 1 := by
      simp [lam, rescaledChi_def, chiBar]
    have hnet1_step : unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar)
        (rescaledBiasOp lam μ chiBar) η_unit (rescaledProxOp g₀ lam μ chiBar)
        ((10 : ℝ) • v4 0) 0 1 = (9 : ℝ) • v4 0 := by
      rw [unfoldedLeakageNet_succ, unfoldedLeakageNet_zero, map_zero, leakageBiasStepOp_apply,
        Nat.sub_self, etaProd_of_lt η_unit zero_lt_one, one_smul, rescaledBiasOp_apply, hcoef1,
        one_smul, zero_add ((10 : ℝ) • v4 0), hprox10]
    have hnet1 : unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar)
        (rescaledBiasOp lam μ chiBar) η_unit (rescaledProxOp g₀ lam μ chiBar)
        ((10 : ℝ) • v4 0) 0 2 = (9 : ℝ) • v4 0 := by
      rw [unfoldedLeakageNet_succ, hnet1_step, map_smul, hW0 2, smul_zero, zero_add,
        leakageBiasStepOp_apply, show 1 + 1 - 1 = 1 from rfl, etaProd_self,
        show η_unit 1 = 1 from rfl, one_smul, rescaledBiasOp_apply, hcoef2, one_smul, hprox10_2]
    rw [hnet0, hnet1]
    intro heq
    have hnorm9 : ‖(9 : ℝ) • v4 0‖ = 9 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), v4.orthonormal.1 0, mul_one]
    have h0 : ‖(0 : E4)‖ = ‖(9 : ℝ) • v4 0‖ := congrArg norm heq
    rw [norm_zero, hnorm9] at h0
    norm_num at h0
  have hleak := prop_leakage_not_nonexpansive e (rescaledStateOp T D lam μ chiBar)
    (rescaledBiasOp lam μ chiBar) (rescaledProxOp g₀ lam μ chiBar) (fun _ _ ↦ rfl) hsens
  exact ⟨havg, havg.lipschitzWith_one, hleak.2.1, hleak.2.2⟩

end IntendedDomainWitnesses

end UnfoldedFB

end
