module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Causality

import Papers.arxiv_2402_01563.AppendixProbability
import Papers.arxiv_2402_01563.SpectralMeasure
import Papers.arxiv_2402_01563.TjostheimCounterexample

/-!
# Pure Nondeterminism of First-Order Planar Autoregressive Random Fields

Sufficient condition for Tjøstheim pure nondeterminism of wide-sense stationary solutions to the
first-order planar autoregressive equation
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on $\mathbb{Z}^2$ under standard Lean axioms:

1. For any causal planar AR(1) solution $X$ driven by planar white noise $\eta$ with positive
   variance $\sigma^2 > 0$, the half-plane and full-plane closed $L^2(\Omega, P)$ spans of $X$
   coincide with those of $\eta$, each four-way axial innovation intersection collapses to the
   one-dimensional span $\mathrm{span}_{\mathbb{R}}\{\eta_{i,j}\}$, and $X$ is purely
   nondeterministic (`isPlanarPurelyNondeterministic_of_isPlanarCausal`).
2. Whenever $D(a, b, c) > 0$ and $a^2 + b^2 < 1 + c^2$ in the non-causal sign regimes
   $f_1 f_4 < 0, f_2 f_3 > 0$ ($c \ne 0$), the dual forward-causal residual field
   $$\tilde\epsilon_{i,j} = X_{i,j} + \frac{b}{c} X_{i-1,j} + \frac{a}{c} X_{i,j-1} -
   \frac{1}{c} X_{i-1,j-1}$$
   is planar white noise with variance $c^{-2}\sigma^2 > 0$ and $X$ is causal with respect to
   $\tilde\epsilon$ under transformed AR(1) coefficients $(-b/c, -a/c, 1/c)$.
3. Consequently, every wide-sense stationary planar AR(1) solution driven by positive-variance (in
   particular unit-variance) planar white noise satisfying $a^2 + b^2 < 1 + c^2$ is purely
   nondeterministic (`isPlanarPurelyNondeterministic_of_sq_add_sq_lt_one_add_sq`,
   `isPlanarPurelyNondeterministic_of_unit_whiteNoise`), strictly extending the causal regime as
   witnessed on concrete jointly Gaussian planar AR(1) probability spaces.

## Main declarations

- `planarFieldSpan_fst_le_of_isPlanarCausal`, `planarFieldSpan_fst_lt_of_isPlanarCausal`,
  `planarFieldSpan_snd_le_of_isPlanarCausal`, `planarFieldSpan_snd_lt_of_isPlanarCausal`,
  `planarFieldSpan_univ_of_isPlanarCausal`: half-plane and full-plane closed-span identities
  between a causal planar AR(1) solution and its driving white noise.
- `IsPlanarWhiteNoise.planarFieldSpan_fst_le_inf_lt_orth_of_pos`,
  `IsPlanarWhiteNoise.planarFieldSpan_snd_le_inf_lt_orth_of_pos`,
  `IsPlanarWhiteNoise.planarFieldSpan_slice_inf_eq_span`: axial innovation slice identities and
  one-dimensional column-row intersection for positive-variance planar white noise.
- `planarFieldSpan_axial_innovation_of_isPlanarCausal`,
  `isPlanarPurelyNondeterministic_of_isPlanarCausal`: four-way axial innovation identification and
  pure nondeterminism of causal planar AR(1) solutions.
- `planarDualCausalNoise`, `isPlanarARSol_planarDualCausalNoise`,
  `isPlanarStationary_planarDualCausalNoise`, `integral_planarDualCausalNoise_eq_zero`,
  `hasPlanarSpectralDensity_planarDualCausalNoise`, `isPlanarWhiteNoise_planarDualCausalNoise`,
  `isPlanarCausal_planarDualCausalNoise`: dual forward-causal innovation field $\tilde\epsilon$,
  its spectral density $c^{-2}\sigma^2$, white-noise property, and causality of $X$ with respect
  to $\tilde\epsilon$.
- `isPlanarPurelyNondeterministic_of_sq_add_sq_lt_one_add_sq`,
  `isPlanarPurelyNondeterministic_of_unit_whiteNoise`: pure nondeterminism under
  $a^2 + b^2 < 1 + c^2$ for general positive variance and unit variance.
- `exists_gaussian_causal_purelyNondeterministic_planarARSol`,
  `exists_gaussian_noncausal_purelyNondeterministic_planarARSol`: concrete jointly Gaussian
  realizations in both the causal regime and the non-causal purely nondeterministic regime.

## Source correspondence

- `\label{sec:pnd}`, `\label{eq:defpndT}` (`L2062–2150`, `arXiv:2402.01563v1`):
  - `L2108–2135`: `planarFieldSpan_fst_le_of_isPlanarCausal`,
    `planarFieldSpan_fst_lt_of_isPlanarCausal`, `planarFieldSpan_snd_le_of_isPlanarCausal`,
    `planarFieldSpan_snd_lt_of_isPlanarCausal`, `planarFieldSpan_univ_of_isPlanarCausal`,
    `IsPlanarWhiteNoise.planarFieldSpan_slice_inf_eq_span`,
    `planarFieldSpan_axial_innovation_of_isPlanarCausal`,
    `isPlanarPurelyNondeterministic_of_isPlanarCausal`.
  - `L2138–2148`: `planarDualCausalNoise`, `isPlanarARSol_planarDualCausalNoise`,
    `isPlanarStationary_planarDualCausalNoise`, `integral_planarDualCausalNoise_eq_zero`,
    `hasPlanarSpectralDensity_planarDualCausalNoise`, `isPlanarWhiteNoise_planarDualCausalNoise`,
    `isPlanarCausal_planarDualCausalNoise`.
  - `L2093–2107`: `isPlanarPurelyNondeterministic_of_sq_add_sq_lt_one_add_sq`,
    `isPlanarPurelyNondeterministic_of_unit_whiteNoise`,
    `exists_gaussian_causal_purelyNondeterministic_planarARSol`,
    `exists_gaussian_noncausal_purelyNondeterministic_planarARSol`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

/-! ### Closed-span identities and pure nondeterminism of causal planar AR(1) solutions -/

section CausalPureNondeterminism

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma toLp_noise_of_isPlanarARSol {a b c : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hX : ∀ p, MemLp (X p) 2 P) (hsol : IsPlanarARSol a b c η X P)
    (r s : ℤ) (hη : MemLp (η (r, s)) 2 P) :
    hη.toLp (η (r, s)) =
      (hX (r, s)).toLp (X (r, s)) -
        a • (hX (r - 1, s)).toLp (X (r - 1, s)) -
        b • (hX (r, s - 1)).toLp (X (r, s - 1)) -
        c • (hX (r - 1, s - 1)).toLp (X (r - 1, s - 1)) := by
  let u₀ : Lp ℝ 2 P := (hX (r, s)).toLp (X (r, s))
  let u₁ : Lp ℝ 2 P := (hX (r - 1, s)).toLp (X (r - 1, s))
  let u₂ : Lp ℝ 2 P := (hX (r, s - 1)).toLp (X (r, s - 1))
  let u₃ : Lp ℝ 2 P := (hX (r - 1, s - 1)).toLp (X (r - 1, s - 1))
  change hη.toLp (η (r, s)) = u₀ - a • u₁ - b • u₂ - c • u₃
  apply Lp.ext
  filter_upwards [hη.coeFn_toLp, hsol r s,
    Lp.coeFn_sub (u₀ - a • u₁ - b • u₂) (c • u₃),
    Lp.coeFn_sub (u₀ - a • u₁) (b • u₂),
    Lp.coeFn_sub u₀ (a • u₁),
    (hX (r, s)).coeFn_toLp,
    Lp.coeFn_smul a u₁, (hX (r - 1, s)).coeFn_toLp,
    Lp.coeFn_smul b u₂, (hX (r, s - 1)).coeFn_toLp,
    Lp.coeFn_smul c u₃, (hX (r - 1, s - 1)).coeFn_toLp] with ω hηω har hsub3 hsub2 hsub1
      hx0 hsm1 hx1 hsm2 hx2 hsm3 hx3
  rw [hηω, hsub3, Pi.sub_apply, hsub2, Pi.sub_apply, hsub1, Pi.sub_apply]
  dsimp only [u₀, u₁, u₂, u₃] at hx0 hsm1 hx1 hsm2 hx2 hsm3 hx3 ⊢
  rw [hx0, hsm1, Pi.smul_apply, smul_eq_mul, hx1, hsm2, Pi.smul_apply, smul_eq_mul, hx2,
    hsm3, Pi.smul_apply, smul_eq_mul, hx3]
  linarith

private lemma planarFieldSpan_eq_of_downward_closed {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) {S : Set (ℤ × ℤ)}
    (hdown : ∀ ⦃r s : ℤ⦄, (r, s) ∈ S → ∀ k l : ℕ, (r - (k : ℤ), s - (l : ℤ)) ∈ S) :
    planarFieldSpan X P S = planarFieldSpan η P S := by
  let hX := hc.memLp hη
  obtain ⟨ψ, hψ, hrep⟩ := hc
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan η P S)
    rintro _ ⟨⟨r, s⟩, hrs, hp, rfl⟩
    refine (isClosed_planarFieldSpan η P S).mem_of_tendsto
      (hasSum_toLp_of_causal_series hη hψ hrep r s (hlp := hp))
      (Filter.Eventually.of_forall fun F ↦ sum_mem fun p _ ↦ ?_)
    exact Submodule.smul_mem _ (ψ p)
      (mem_planarFieldSpan (hdown hrs p.1 p.2) (hη.memLp (r - p.1, s - p.2)))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan X P S)
    rintro _ ⟨⟨r, s⟩, hrs, hp, rfl⟩
    rw [toLp_noise_of_isPlanarARSol hX hsol r s hp]
    have h00 : (hX (r, s)).toLp (X (r, s)) ∈ planarFieldSpan X P S :=
      mem_planarFieldSpan hrs (hX (r, s))
    have h10 : (hX (r - 1, s)).toLp (X (r - 1, s)) ∈ planarFieldSpan X P S :=
      mem_planarFieldSpan (by simpa using hdown hrs 1 0) (hX (r - 1, s))
    have h01 : (hX (r, s - 1)).toLp (X (r, s - 1)) ∈ planarFieldSpan X P S :=
      mem_planarFieldSpan (by simpa using hdown hrs 0 1) (hX (r, s - 1))
    have h11 : (hX (r - 1, s - 1)).toLp (X (r - 1, s - 1)) ∈ planarFieldSpan X P S :=
      mem_planarFieldSpan (by simpa using hdown hrs 1 1) (hX (r - 1, s - 1))
    exact Submodule.sub_mem _
      (Submodule.sub_mem _
        (Submodule.sub_mem _ h00 (Submodule.smul_mem _ a h10))
        (Submodule.smul_mem _ b h01))
      (Submodule.smul_mem _ c h11)

/-- Closed left half-plane span identity
$\overline{\mathrm{span}}\{X_{r,s} : r \le i\} = \overline{\mathrm{span}}\{\eta_{r,s} : r \le i\}$
for a causal planar AR(1) solution $X$ driven by white noise $\eta$. -/
theorem planarFieldSpan_fst_le_of_isPlanarCausal {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) (i : ℤ) :
    planarFieldSpan X P {q | q.1 ≤ i} = planarFieldSpan η P {q | q.1 ≤ i} :=
  planarFieldSpan_eq_of_downward_closed hη hsol hc fun _ _ hri k _ ↦ by
    change _ ≤ i at hri ⊢; omega

/-- Strict left half-plane span identity
$\overline{\mathrm{span}}\{X_{r,s} : r < i\} = \overline{\mathrm{span}}\{\eta_{r,s} : r < i\}$
for a causal planar AR(1) solution $X$ driven by white noise $\eta$. -/
theorem planarFieldSpan_fst_lt_of_isPlanarCausal {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) (i : ℤ) :
    planarFieldSpan X P {q | q.1 < i} = planarFieldSpan η P {q | q.1 < i} :=
  planarFieldSpan_eq_of_downward_closed hη hsol hc fun _ _ hri k _ ↦ by
    change _ < i at hri ⊢; omega

/-- Closed lower half-plane span identity
$\overline{\mathrm{span}}\{X_{r,s} : s \le j\} = \overline{\mathrm{span}}\{\eta_{r,s} : s \le j\}$
for a causal planar AR(1) solution $X$ driven by white noise $\eta$. -/
theorem planarFieldSpan_snd_le_of_isPlanarCausal {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) (j : ℤ) :
    planarFieldSpan X P {q | q.2 ≤ j} = planarFieldSpan η P {q | q.2 ≤ j} :=
  planarFieldSpan_eq_of_downward_closed hη hsol hc fun _ _ hsj _ l ↦ by
    change _ ≤ j at hsj ⊢; omega

/-- Strict lower half-plane span identity
$\overline{\mathrm{span}}\{X_{r,s} : s < j\} = \overline{\mathrm{span}}\{\eta_{r,s} : s < j\}$
for a causal planar AR(1) solution $X$ driven by white noise $\eta$. -/
theorem planarFieldSpan_snd_lt_of_isPlanarCausal {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) (j : ℤ) :
    planarFieldSpan X P {q | q.2 < j} = planarFieldSpan η P {q | q.2 < j} :=
  planarFieldSpan_eq_of_downward_closed hη hsol hc fun _ _ hsj _ l ↦ by
    change _ < j at hsj ⊢; omega

/-- Full-lattice closed-span identity
$\overline{\mathrm{span}}_{p \in \mathbb{Z}^2} X_p =
\overline{\mathrm{span}}_{p \in \mathbb{Z}^2} \eta_p$ for a causal planar AR(1) solution $X$
driven by white noise $\eta$. -/
theorem planarFieldSpan_univ_of_isPlanarCausal {a b c σSq : ℝ} {η X : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hsol : IsPlanarARSol a b c η X P)
    (hc : IsPlanarCausal η X P) :
    planarFieldSpan X P Set.univ = planarFieldSpan η P Set.univ :=
  planarFieldSpan_eq_of_downward_closed hη hsol hc fun _ _ _ _ _ ↦ Set.mem_univ _

private lemma planarFieldSpan_const_mul_eq {s : ℝ} (hs : s ≠ 0) {η : ℤ × ℤ → Ω → ℝ}
    (hη : ∀ p, MemLp (η p) 2 P) (S : Set (ℤ × ℤ)) :
    planarFieldSpan (fun p ω ↦ s * η p ω) P S = planarFieldSpan η P S := by
  have htoLp (p : ℤ × ℤ) (hp : MemLp (fun ω ↦ s * η p ω) 2 P) :
      hp.toLp (fun ω ↦ s * η p ω) = s • (hη p).toLp (η p) := by
    apply Lp.ext
    filter_upwards [hp.coeFn_toLp, Lp.coeFn_smul s ((hη p).toLp (η p)),
      (hη p).coeFn_toLp] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan η P S)
    rintro _ ⟨p, hpS, hp, rfl⟩
    rw [htoLp p hp]
    exact Submodule.smul_mem _ s (mem_planarFieldSpan hpS (hη p))
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_planarFieldSpan (fun p ω ↦ s * η p ω) P S)
    rintro _ ⟨p, hpS, hp, rfl⟩
    have hmul : hp.toLp (η p) =
        s⁻¹ • (((hη p).const_mul s).toLp (fun ω ↦ s * η p ω)) := by
      rw [htoLp p ((hη p).const_mul s), inv_smul_smul₀ hs]
    rw [hmul]
    exact Submodule.smul_mem _ s⁻¹ (mem_planarFieldSpan hpS ((hη p).const_mul s))

private lemma isPlanarWhiteNoise_inv_sqrt_mul {σSq : ℝ} {η : ℤ × ℤ → Ω → ℝ}
    (hσ : 0 < σSq) (hη : IsPlanarWhiteNoise η σSq P) :
    IsPlanarWhiteNoise (fun p ω ↦ (Real.sqrt σSq)⁻¹ * η p ω) 1 P := by
  refine ⟨fun p ↦ (hη.memLp p).const_mul (Real.sqrt σSq)⁻¹,
    fun p ↦ by rw [integral_const_mul, hη.integral_eq_zero p, mul_zero],
    fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [variance_const_mul, hη.variance_eq p, inv_pow, Real.sq_sqrt hσ.le,
      inv_mul_cancel₀ hσ.ne']
  · rw [covariance_const_mul_left, covariance_const_mul_right, hη.cov_eq_zero hpq,
      mul_zero, mul_zero]

private lemma topologicalClosure_iSup_span_singleton_eq_planarFieldSpan_univ
    {η : ℤ × ℤ → Ω → ℝ} (hη : ∀ p, MemLp (η p) 2 P) :
    (⨆ p : ℤ × ℤ, Submodule.span ℝ {(hη p).toLp (η p)}).topologicalClosure =
      planarFieldSpan η P Set.univ := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun p ↦ ?_)
      (isClosed_planarFieldSpan η P Set.univ)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_planarFieldSpan (Set.mem_univ p) (hη p)
  · refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨p, -, hp, rfl⟩
    have hp_eq : hp.toLp (η p) = (hη p).toLp (η p) := rfl
    rw [hp_eq]
    exact le_iSup (fun q : ℤ × ℤ ↦ Submodule.span ℝ {(hη q).toLp (η q)}) p
      (Submodule.subset_span (Set.mem_singleton _))

variable [IsProbabilityMeasure P]

/-- For any positive-variance planar white noise $\eta$ ($\sigma^2 > 0$), the vertical innovation
subspace $\overline{\mathrm{span}}\{\eta_q : q_1 \le i\} \cap
(\overline{\mathrm{span}}\{\eta_q : q_1 < i\})^\perp$ equals the column closed span
$\overline{\mathrm{span}}\{\eta_q : q_1 = i\}$. -/
theorem IsPlanarWhiteNoise.planarFieldSpan_fst_le_inf_lt_orth_of_pos {σSq : ℝ}
    {η : ℤ × ℤ → Ω → ℝ} (hη : IsPlanarWhiteNoise η σSq P) (hσ : 0 < σSq) (i : ℤ) :
    planarFieldSpan η P {q | q.1 ≤ i} ⊓ (planarFieldSpan η P {q | q.1 < i})ᗮ =
      planarFieldSpan η P {q | q.1 = i} := by
  have hs : (Real.sqrt σSq)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hσ).ne'
  rw [← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.1 ≤ i},
    ← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.1 < i},
    ← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.1 = i}]
  exact (isPlanarWhiteNoise_inv_sqrt_mul hσ hη).planarFieldSpan_fst_le_inf_lt_orth i

/-- For any positive-variance planar white noise $\eta$ ($\sigma^2 > 0$), the horizontal
innovation subspace $\overline{\mathrm{span}}\{\eta_q : q_2 \le j\} \cap
(\overline{\mathrm{span}}\{\eta_q : q_2 < j\})^\perp$ equals the row closed span
$\overline{\mathrm{span}}\{\eta_q : q_2 = j\}$. -/
theorem IsPlanarWhiteNoise.planarFieldSpan_snd_le_inf_lt_orth_of_pos {σSq : ℝ}
    {η : ℤ × ℤ → Ω → ℝ} (hη : IsPlanarWhiteNoise η σSq P) (hσ : 0 < σSq) (j : ℤ) :
    planarFieldSpan η P {q | q.2 ≤ j} ⊓ (planarFieldSpan η P {q | q.2 < j})ᗮ =
      planarFieldSpan η P {q | q.2 = j} := by
  have hs : (Real.sqrt σSq)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hσ).ne'
  rw [← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.2 ≤ j},
    ← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.2 < j},
    ← planarFieldSpan_const_mul_eq hs hη.memLp {q | q.2 = j}]
  exact (isPlanarWhiteNoise_inv_sqrt_mul hσ hη).planarFieldSpan_snd_le_inf_lt_orth j

/-- For any positive-variance planar white noise $\eta$ ($\sigma^2 > 0$), the intersection of the
column closed span $\{q : q_1 = i\}$ and the row closed span $\{q : q_2 = j\}$ is the
one-dimensional subspace spanned by $\eta_{i, j}$. -/
theorem IsPlanarWhiteNoise.planarFieldSpan_slice_inf_eq_span {σSq : ℝ} {η : ℤ × ℤ → Ω → ℝ}
    (hη : IsPlanarWhiteNoise η σSq P) (hσ : 0 < σSq) (i j : ℤ) :
    planarFieldSpan η P {q | q.1 = i} ⊓ planarFieldSpan η P {q | q.2 = j} =
      Submodule.span ℝ {(hη.memLp (i, j)).toLp (η (i, j))} := by
  let w : ℤ × ℤ → Lp ℝ 2 P := fun p ↦ (hη.memLp p).toLp (η p)
  apply le_antisymm
  · rintro x ⟨hxi, hxj⟩
    have horth_row {s : ℤ} (hsj : s ≠ j) : ⟪w (i, s), x⟫ = 0 := by
      let K₁ : Submodule ℝ (Lp ℝ 2 P) := LinearMap.ker (innerSL ℝ (w (i, s))).toLinearMap
      have hK₁_closed : IsClosed (K₁ : Set (Lp ℝ 2 P)) :=
        isClosed_eq (innerSL ℝ (w (i, s))).continuous continuous_const
      have hle : planarFieldSpan η P {q | q.2 = j} ≤ K₁ := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK₁_closed
        rintro _ ⟨⟨r, t⟩, rfl : t = j, hp, rfl⟩
        have hne : (i, s) ≠ (r, t) := fun h ↦ hsj (Prod.mk.inj h).2
        exact hη.inner_toLp_eq_zero hne
      exact hle hxj
    let c : ℝ := σSq⁻¹ * ⟪w (i, j), x⟫
    let y : Lp ℝ 2 P := x - c • w (i, j)
    have horth_col (s : ℤ) : ⟪y, w (i, s)⟫ = 0 := by
      dsimp only [y]
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm (w (i, s)) x]
      by_cases hsj : s = j
      · subst hsj
        rw [real_inner_self_eq_norm_sq, hη.norm_toLp_sq (i, s)]
        dsimp only [c]
        rw [mul_assoc, mul_comm ⟪w (i, s), x⟫ σSq, inv_mul_cancel_left₀ hσ.ne', sub_self]
      · have hne : (i, j) ≠ (i, s) := fun h ↦ hsj (Prod.mk.inj h).2.symm
        rw [horth_row hsj, hη.inner_toLp_eq_zero hne, mul_zero, sub_zero]
    let K₂ : Submodule ℝ (Lp ℝ 2 P) := LinearMap.ker (innerSL ℝ y).toLinearMap
    have hK₂_closed : IsClosed (K₂ : Set (Lp ℝ 2 P)) :=
      isClosed_eq (innerSL ℝ y).continuous continuous_const
    have hle₂ : planarFieldSpan η P {q | q.1 = i} ≤ K₂ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK₂_closed
      rintro _ ⟨⟨r, s⟩, rfl : r = i, hp, rfl⟩
      exact horth_col s
    have hy_mem : y ∈ planarFieldSpan η P {q | q.1 = i} :=
      Submodule.sub_mem _ hxi
        (Submodule.smul_mem _ c (mem_planarFieldSpan (rfl : (i, j).1 = i) (hη.memLp (i, j))))
    have hy0 : y = 0 := inner_self_eq_zero.mp (hle₂ hy_mem)
    rw [Submodule.mem_span_singleton]
    exact ⟨c, (sub_eq_zero.mp hy0).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨mem_planarFieldSpan (rfl : (i, j).1 = i) (hη.memLp (i, j)),
      mem_planarFieldSpan (rfl : (i, j).2 = j) (hη.memLp (i, j))⟩

/-- Four-way axial innovation subspace identity for a causal planar AR(1) solution $X$ driven by
positive-variance white noise $\eta$: at every lattice site $(i, j) \in \mathbb{Z}^2$, the axial
innovation intersection equals $\mathrm{span}_{\mathbb{R}}\{\eta_{i, j}\}$. -/
theorem planarFieldSpan_axial_innovation_of_isPlanarCausal {a b c σSq : ℝ}
    {η X : ℤ × ℤ → Ω → ℝ} (hσ : 0 < σSq) (hη : IsPlanarWhiteNoise η σSq P)
    (hsol : IsPlanarARSol a b c η X P) (hc : IsPlanarCausal η X P) (i j : ℤ) :
    planarFieldSpan X P {q | q.1 ≤ i} ⊓ (planarFieldSpan X P {q | q.1 < i})ᗮ ⊓
        planarFieldSpan X P {q | q.2 ≤ j} ⊓ (planarFieldSpan X P {q | q.2 < j})ᗮ =
      Submodule.span ℝ {(hη.memLp (i, j)).toLp (η (i, j))} := by
  rw [planarFieldSpan_fst_le_of_isPlanarCausal hη hsol hc i,
    planarFieldSpan_fst_lt_of_isPlanarCausal hη hsol hc i,
    planarFieldSpan_snd_le_of_isPlanarCausal hη hsol hc j,
    planarFieldSpan_snd_lt_of_isPlanarCausal hη hsol hc j,
    hη.planarFieldSpan_fst_le_inf_lt_orth_of_pos hσ i,
    inf_assoc,
    hη.planarFieldSpan_snd_le_inf_lt_orth_of_pos hσ j,
    hη.planarFieldSpan_slice_inf_eq_span hσ i j]

/-- **Pure nondeterminism of causal planar AR(1) solutions.** Any planar random field $X$ that
solves `IsPlanarARSol a b c η X P` and is causal with respect to positive-variance planar white
noise $\eta$ is purely nondeterministic. -/
theorem isPlanarPurelyNondeterministic_of_isPlanarCausal {a b c σSq : ℝ}
    {η X : ℤ × ℤ → Ω → ℝ} (hσ : 0 < σSq) (hη : IsPlanarWhiteNoise η σSq P)
    (hsol : IsPlanarARSol a b c η X P) (hc : IsPlanarCausal η X P) :
    IsPlanarPurelyNondeterministic X P := by
  refine ⟨hc.memLp hη, ?_⟩
  simp_rw [fun p : ℤ × ℤ ↦
    planarFieldSpan_axial_innovation_of_isPlanarCausal hσ hη hsol hc p.1 p.2]
  rw [topologicalClosure_iSup_span_singleton_eq_planarFieldSpan_univ hη.memLp,
    planarFieldSpan_univ_of_isPlanarCausal hη hsol hc]

end CausalPureNondeterminism

/-! ### Dual forward-causal white noise for $f_1 f_4 < 0$, $f_2 f_3 > 0$ -/

section DualCausalNoise

variable {Ω : Type*}

/-- Dual forward-causal innovation residual field
$$\tilde\epsilon_{i,j}(\omega) = X_{i,j}(\omega) + \frac{b}{c} X_{i-1,j}(\omega) +
\frac{a}{c} X_{i,j-1}(\omega) - \frac{1}{c} X_{i-1,j-1}(\omega)$$
associated with a planar random field $X$. -/
noncomputable def planarDualCausalNoise (a b c : ℝ) (X : ℤ × ℤ → Ω → ℝ)
    (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  X p ω + (b / c) * X (p.1 - 1, p.2) ω + (a / c) * X (p.1, p.2 - 1) ω -
    (1 / c) * X (p.1 - 1, p.2 - 1) ω

lemma planarDualCausalNoise_def (a b c : ℝ) (X : ℤ × ℤ → Ω → ℝ) :
    planarDualCausalNoise a b c X = fun p ω ↦
      X p ω + (b / c) * X (p.1 - 1, p.2) ω + (a / c) * X (p.1, p.2 - 1) ω -
        (1 / c) * X (p.1 - 1, p.2 - 1) ω := by rfl

@[simp, grind =]
lemma planarDualCausalNoise_apply (a b c : ℝ) (X : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    planarDualCausalNoise a b c X p ω =
      X p ω + (b / c) * X (p.1 - 1, p.2) ω + (a / c) * X (p.1, p.2 - 1) ω -
        (1 / c) * X (p.1 - 1, p.2 - 1) ω := by rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- Every planar random field $X$ satisfies the transformed first-order planar AR(1) equation
with coefficients $(-b/c, -a/c, 1/c)$ and residual field `planarDualCausalNoise a b c X`. -/
theorem isPlanarARSol_planarDualCausalNoise (a b c : ℝ) (X : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) :
    IsPlanarARSol (-b / c) (-a / c) (1 / c) (planarDualCausalNoise a b c X) X P := fun i j ↦
  Filter.Eventually.of_forall fun ω ↦ by
    rw [planarDualCausalNoise_apply]
    ring

variable [IsProbabilityMeasure P]

/-- Wide-sense stationarity of `planarDualCausalNoise a b c X` whenever $X$ is wide-sense
stationary. -/
theorem isPlanarStationary_planarDualCausalNoise (a b c : ℝ) {X : ℤ × ℤ → Ω → ℝ}
    (hX : IsPlanarStationary X P) :
    IsPlanarStationary (planarDualCausalNoise a b c X) P :=
  IsPlanarARSol.isPlanarStationary_noise hX (isPlanarARSol_planarDualCausalNoise a b c X P)

/-- Zero expectation of `planarDualCausalNoise a b c X` at every site for a centered wide-sense
stationary field $X$. -/
theorem integral_planarDualCausalNoise_eq_zero (a b c : ℝ) {X : ℤ × ℤ → Ω → ℝ}
    (hX : IsPlanarStationary X P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, X p ω ∂P = 0) (p : ℤ × ℤ) :
    ∫ ω, planarDualCausalNoise a b c X p ω ∂P = 0 := by
  have hint (q : ℤ × ℤ) : Integrable (X q) P := (hX.memLp q).integrable one_le_two
  have h1 : Integrable (fun ω ↦ (b / c) * X (p.1 - 1, p.2) ω) P := (hint _).const_mul (b / c)
  have h2 : Integrable (fun ω ↦ (a / c) * X (p.1, p.2 - 1) ω) P := (hint _).const_mul (a / c)
  have h3 : Integrable (fun ω ↦ (1 / c) * X (p.1 - 1, p.2 - 1) ω) P := (hint _).const_mul (1 / c)
  have h01 : Integrable (fun ω ↦ X p ω + (b / c) * X (p.1 - 1, p.2) ω) P := (hint p).add h1
  have h012 : Integrable (fun ω ↦
      X p ω + (b / c) * X (p.1 - 1, p.2) ω + (a / c) * X (p.1, p.2 - 1) ω) P := h01.add h2
  rw [planarDualCausalNoise_def, integral_sub h012 h3, integral_add h01 h2,
    integral_add (hint p) h1, integral_const_mul, integral_const_mul, integral_const_mul,
    hmean, hmean, hmean, hmean]
  ring

/-- Constant spectral density $c^{-2}\sigma^2$ of `planarDualCausalNoise a b c X` when $c \ne 0$,
$D(a, b, c) > 0$, and $X$ is a wide-sense stationary planar AR(1) solution driven by white noise
with variance $\sigma^2$. -/
theorem hasPlanarSpectralDensity_planarDualCausalNoise {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hc : c ≠ 0) (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    HasPlanarSpectralDensity (planarDualCausalNoise a b c X) (fun _ ↦ c⁻¹ ^ 2 * σSq) P := by
  have hX_sd :=
    (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX hsol).2
  have hrel := (hasPlanarSpectralDensity_ar_relation hX
    (isPlanarARSol_planarDualCausalNoise a b c X P) hX_sd).1
  have hfun : (fun ν ↦ planarDenom (-b / c) (-a / c) (1 / c) ν *
      planarSpectralDensity a b c σSq ν) = fun _ ↦ c⁻¹ ^ 2 * σSq := by
    ext ν
    rw [planarDenom_transform_one hc ν, planarSpectralDensity_apply, mul_assoc,
      mul_div_cancel₀ _ (planarDenom_pos_of_planarDiscriminant_pos hD ν).ne']
  rwa [hfun] at hrel

/-- When $c \ne 0$ and $D(a, b, c) > 0$, `planarDualCausalNoise a b c X` is planar white noise
with variance $c^{-2}\sigma^2$. -/
theorem isPlanarWhiteNoise_planarDualCausalNoise {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hc : c ≠ 0) (hD : 0 < planarDiscriminant a b c) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarWhiteNoise (planarDualCausalNoise a b c X) (c⁻¹ ^ 2 * σSq) P := by
  have hmean :=
    (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos hD hε hX hsol).1
  exact isPlanarWhiteNoise_of_integral_eq_zero_of_hasPlanarSpectralDensity_const
    (isPlanarStationary_planarDualCausalNoise a b c hX)
    (integral_planarDualCausalNoise_eq_zero a b c hX hmean)
    (hasPlanarSpectralDensity_planarDualCausalNoise hc hD hε hX hsol)

/-- When $c \ne 0$, $D(a, b, c) > 0$, and the transformed coefficients $(-b/c, -a/c, 1/c)$ satisfy
`IsPlanarCausalCoeffs (-b / c) (-a / c) (1 / c)` (i.e., $f_1 f_4 < 0$ and $f_2 f_3 > 0$), any
wide-sense stationary solution $X$ of `IsPlanarARSol a b c ε X P` is causal with respect to
`planarDualCausalNoise a b c X`. -/
theorem isPlanarCausal_planarDualCausalNoise {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hc : c ≠ 0) (hcaus : IsPlanarCausalCoeffs (-b / c) (-a / c) (1 / c))
    (hε : IsPlanarWhiteNoise ε σSq P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarCausal (planarDualCausalNoise a b c X) X P := by
  have hD : 0 < planarDiscriminant a b c := by
    have hD' := hcaus.planarDiscriminant_pos
    rw [planarDiscriminant_transform_one hc] at hD'
    exact (div_pos_iff_of_pos_right (by positivity : 0 < c ^ 4)).mp hD'
  rw [isPlanarCausalCoeffs_iff] at hcaus
  exact isPlanarCausal_of_planarFactors_pos
    (isPlanarWhiteNoise_planarDualCausalNoise hc hD hε hX hsol)
    hX (isPlanarARSol_planarDualCausalNoise a b c X P)
    hcaus.1 hcaus.2.1 hcaus.2.2.1 hcaus.2.2.2

end DualCausalNoise

/-! ### Sufficient condition $a^2 + b^2 < 1 + c^2$ for pure nondeterminism -/

section SufficientCondition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Sufficient condition for pure nondeterminism (general positive variance).** Let $X$ be a
wide-sense stationary planar random field and $\epsilon$ be planar white noise with variance
$\sigma^2 > 0$ satisfying `IsPlanarARSol a b c ε X P`. If $a^2 + b^2 < 1 + c^2$, then $X$ is
purely nondeterministic. -/
theorem isPlanarPurelyNondeterministic_of_sq_add_sq_lt_one_add_sq {a b c σSq : ℝ}
    {ε X : ℤ × ℤ → Ω → ℝ} (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hineq : a ^ 2 + b ^ 2 < 1 + c ^ 2) :
    IsPlanarPurelyNondeterministic X P := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  rcases (sq_add_sq_lt_one_add_sq_iff_three_sign_cases hD).mp hineq with
    ⟨hf₁, hf₂, hf₃, hf₄⟩ | hdual
  · exact isPlanarPurelyNondeterministic_of_isPlanarCausal hσ hε hsol
      (isPlanarCausal_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄)
  · obtain ⟨hc_valid, hcaus⟩ :=
      (isPlanarCausalCoeffs_transform_one_iff (a, b, c, σSq)).mpr hdual
    have hc : c ≠ 0 := by simpa using hc_valid
    simp only [planarParamTransform_one] at hcaus
    exact isPlanarPurelyNondeterministic_of_isPlanarCausal (by positivity : 0 < c⁻¹ ^ 2 * σSq)
      (isPlanarWhiteNoise_planarDualCausalNoise hc hD hε hX hsol)
      (isPlanarARSol_planarDualCausalNoise a b c X P)
      (isPlanarCausal_planarDualCausalNoise hc hcaus hε hX hsol)

/-- **Sufficient condition for pure nondeterminism (unit-variance white noise).** Let $X$ be a
wide-sense stationary planar field and $\epsilon$ be unit-variance planar white noise satisfying
`IsPlanarARSol a b c ε X P`. If $a^2 + b^2 < 1 + c^2$, then $X$ is purely nondeterministic. -/
theorem isPlanarPurelyNondeterministic_of_unit_whiteNoise {a b c : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) (hX : IsPlanarStationary X P)
    (hsol : IsPlanarARSol a b c ε X P) (hineq : a ^ 2 + b ^ 2 < 1 + c ^ 2) :
    IsPlanarPurelyNondeterministic X P :=
  isPlanarPurelyNondeterministic_of_sq_add_sq_lt_one_add_sq one_pos hε hX hsol hineq

end SufficientCondition

/-! ### Concrete jointly Gaussian realizations in causal and non-causal PND regimes -/

/-- Concrete jointly Gaussian realization in the causal purely nondeterministic regime
$(a, b, c, \sigma^2) = (1/4, 1/3, 1/5, 1)$: there exist a probability space $(\Omega, P)$ and a
centered jointly Gaussian pair $(X, \epsilon)$ such that $\epsilon$ is unit-variance planar white
noise, $X$ is a wide-sense stationary solution to `IsPlanarARSol (1/4) (1/3) (1/5) ε X P`,
$(1/4)^2 + (1/3)^2 < 1 + (1/5)^2$, $X$ is causal with respect to $\epsilon$, and $X$ is purely
nondeterministic. -/
theorem exists_gaussian_causal_purelyNondeterministic_planarARSol :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess (Sum.elim X ε) P ∧
        IsPlanarWhiteNoise ε 1 P ∧
        IsPlanarStationary X P ∧
        IsPlanarARSol (1 / 4) (1 / 3) (1 / 5) ε X P ∧
        (1 / 4 : ℝ) ^ 2 + (1 / 3) ^ 2 < 1 + (1 / 5) ^ 2 ∧
        IsPlanarCausal ε X P ∧
        IsPlanarPurelyNondeterministic X P := by
  have hD : 0 < planarDiscriminant (1 / 4) (1 / 3) (1 / 5) := by
    rw [planarDiscriminant_apply]; norm_num
  have hineq : (1 / 4 : ℝ) ^ 2 + (1 / 3) ^ 2 < 1 + (1 / 5) ^ 2 := by norm_num
  obtain ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol, -, -, hgp, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (σSq := 1) one_pos hD
  have hc : IsPlanarCausal ε X P :=
    isPlanarCausal_of_planarFactors_pos hε hX hsol
      (by rw [planarFactor1_apply]; norm_num)
      (by rw [planarFactor2_apply]; norm_num)
      (by rw [planarFactor3_apply]; norm_num)
      (by rw [planarFactor4_apply]; norm_num)
  exact ⟨Ω, mΩ, P, hP, ε, X, hgp, hε, hX, hsol, hineq, hc,
    isPlanarPurelyNondeterministic_of_unit_whiteNoise hε hX hsol hineq⟩

/-- Concrete jointly Gaussian realization in the non-causal purely nondeterministic regime
$(a, b, c, \sigma^2) = (1/3, 1/2, 2, 1)$, demonstrating that the condition $a^2 + b^2 < 1 + c^2$
strictly extends causality with respect to $\epsilon$: there exist a probability space
$(\Omega, P)$ and a centered jointly Gaussian pair $(X, \epsilon)$ such that $\epsilon$ is
unit-variance planar white noise, $X$ is a wide-sense stationary solution to
`IsPlanarARSol (1/3) (1/2) 2 ε X P`, $(1/3)^2 + (1/2)^2 < 1 + 2^2$, $X$ is NOT causal with
respect to $\epsilon$, $X$ IS causal with respect to `planarDualCausalNoise (1/3) (1/2) 2 X`
(which has white-noise variance $1/4$), and $X$ is purely nondeterministic. -/
theorem exists_gaussian_noncausal_purelyNondeterministic_planarARSol :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε X : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess (Sum.elim X ε) P ∧
        IsPlanarWhiteNoise ε 1 P ∧
        IsPlanarStationary X P ∧
        IsPlanarARSol (1 / 3) (1 / 2) 2 ε X P ∧
        (1 / 3 : ℝ) ^ 2 + (1 / 2) ^ 2 < 1 + (2 : ℝ) ^ 2 ∧
        ¬ IsPlanarCausal ε X P ∧
        IsPlanarWhiteNoise (planarDualCausalNoise (1 / 3) (1 / 2) 2 X) (1 / 4) P ∧
        IsPlanarCausal (planarDualCausalNoise (1 / 3) (1 / 2) 2 X) X P ∧
        IsPlanarPurelyNondeterministic X P := by
  have hD : 0 < planarDiscriminant (1 / 3) (1 / 2) 2 := by
    rw [planarDiscriminant_apply]; norm_num
  have hineq : (1 / 3 : ℝ) ^ 2 + (1 / 2) ^ 2 < 1 + (2 : ℝ) ^ 2 := by norm_num
  obtain ⟨Ω, mΩ, P, hP, ε, X, hε, hX, hsol, -, -, hgp, -⟩ :=
    exists_jointly_gaussian_stationary_planarARSol (σSq := 1) one_pos hD
  have hnot_causal : ¬ IsPlanarCausal ε X P := by
    rw [isPlanarCausal_iff_planarFactors_pos one_pos hε hX hsol]
    rintro ⟨hf₁, -⟩
    rw [planarFactor1_apply] at hf₁
    norm_num at hf₁
  have hc_ne : (2 : ℝ) ≠ 0 := by norm_num
  have hdual_wn : IsPlanarWhiteNoise (planarDualCausalNoise (1 / 3) (1 / 2) 2 X) (1 / 4) P := by
    convert isPlanarWhiteNoise_planarDualCausalNoise hc_ne hD hε hX hsol using 2
    norm_num
  have hcaus_dual : IsPlanarCausalCoeffs (-(1 / 2 : ℝ) / 2) (-(1 / 3 : ℝ) / 2) (1 / 2) := by
    rw [isPlanarCausalCoeffs_iff, planarFactor1_apply, planarFactor2_apply, planarFactor3_apply,
      planarFactor4_apply]
    norm_num
  have hdual_causal : IsPlanarCausal (planarDualCausalNoise (1 / 3) (1 / 2) 2 X) X P :=
    isPlanarCausal_planarDualCausalNoise hc_ne hcaus_dual hε hX hsol
  exact ⟨Ω, mΩ, P, hP, ε, X, hgp, hε, hX, hsol, hineq, hnot_causal, hdual_wn, hdual_causal,
    isPlanarPurelyNondeterministic_of_unit_whiteNoise hε hX hsol hineq⟩

end Papers.arxiv_2402_01563
