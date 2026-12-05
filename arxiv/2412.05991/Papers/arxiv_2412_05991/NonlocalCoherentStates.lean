module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05991.FockBosonArray
public import Papers.arxiv_2412_05991.NumberTheoreticSeries

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Nonlocal Coherent States, Minimal Uncertainty, and Half-Plane Geometry

Formalizes nonlocal coherent states $|s\rangle \in \ell^2(\mathbb{N}_+, \mathbb{C})$ for
$\mathrm{Re}(s) > 1/2$, symmetric-Fock equivalence (`bosonFockSymFockEquiv_ncs`), vacuum limit
(`tendsto_ncs_ofReal_atTop`), Poisson sector statistics (`inner_ncs_sectorProj`), simultaneous
$\hat{a}_n$-eigenstate equations (`annihilNat_ncs`, `norm_inner_ncs_annihilNat_lt`), site
quadrature CCR and minimal-uncertainty saturation (`sitePosOp`, `siteMomOp`,
`heisenberg_uncertainty_site`, `sitePosVariance_ncs`, `siteMomVariance_ncs`), and overlap,
smoothness, diagonal cusp, and Lipschitz asymptotics (`inner_ncs`, `ncs_eq_iff`,
`contDiffOn_norm_ncs_sub_sq`, `contDiffOn_norm_ncs_sub_sdiff`,
`not_differentiableAt_norm_ncs_sub`, `isBigO_norm_ncs_sub`) under standard Lean axioms.
Corresponds to `arXiv:2412.05991v1`, Subsections 2.2, 2.3, and 2.4.
-/

public section
noncomputable section

open Complex Filter Finset PaperLib
open scoped Asymptotics ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Nonlocal coherent states and symmetric-Fock identification -/

private def primeInd : ℕ → ℂ := fun n ↦ if n.Prime then 1 else 0
private lemma complexPrimeZeta_eq_LSeries : Complex.primeZeta = LSeries primeInd := by
  ext s; rw [Complex.primeZeta_eq_tsum_ite, LSeries]; refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_def₀ (by simp [primeInd, Nat.not_prime_zero])]
  by_cases hn : n.Prime <;> simp [primeInd, hn]
private lemma abscissaOfAbsConv_primeInd_le : LSeries.abscissaOfAbsConv primeInd ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ by dsimp [primeInd]; split_ifs <;> simp⟩

/-- Prime-site amplitude vector $(p^{-s})_{p} \in \ell^2(\mathrm{Primes}, \mathbb{C})$. -/
def primeAmpLp (s : ℂ) (hs : 1 / 2 < s.re) : lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
  ⟨fun p : Nat.Primes ↦ (p : ℂ) ^ (-s), memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (Real.summable_prime_rpow_neg_iff.mpr (by linarith : 1 < 2 * s.re)).congr fun p ↦ ?_
    have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re,
      ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp.le]; ring_nf⟩
@[simp] theorem primeAmpLp_apply (s : ℂ) (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    primeAmpLp s hs p = (p : ℂ) ^ (-s) := by rfl

/-- Inner product $\langle (p^{-s_1}), (p^{-s_2})\rangle = P_1(s_1^* + s_2)$. -/
theorem inner_primeAmpLp {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    ⟪primeAmpLp s₁ hs₁, primeAmpLp s₂ hs₂⟫_ℂ = Complex.primeZeta (star s₁ + s₂) := by
  rw [lp.inner_eq_tsum, Complex.primeZeta_def]; refine tsum_congr fun p ↦ ?_
  have harg : ((p : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  have hconj : star (((p : ℝ) : ℂ) ^ (-s₁)) = ((p : ℝ) : ℂ) ^ (-(star s₁)) := by
    symm; rw [Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  rw [RCLike.inner_apply, primeAmpLp_apply, primeAmpLp_apply, mul_comm, starRingEnd_apply]
  simp only [← Complex.ofReal_natCast]
  rw [hconj, ← Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)), neg_add]

/-- Squared $\ell^2$-norm $\|(p^{-s})\|_2^2 = P_1(2\mathrm{Re}(s))$ for $\mathrm{Re}(s) > 1/2$. -/
theorem norm_sq_primeAmpLp {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖primeAmpLp s hs‖ ^ 2 = Real.primeZeta (2 * s.re) := by
  have h := congrArg Complex.re (inner_primeAmpLp hs hs)
  have harg : star s + s = ((2 * s.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  rw [inner_self_eq_norm_sq_to_K, harg, Complex.primeZeta_ofReal] at h; simpa [sq] using h

/-- Unnormalized nonlocal coherent state, totalized to $0$ outside $\mathrm{Re}(s) > 1/2$. -/
def ncsUnnorm (s : ℂ) : BosonFock :=
  if hs : 1 / 2 < s.re then bosonExpVec (primeAmpLp s hs) else 0
theorem ncsUnnorm_def (s : ℂ) :
    ncsUnnorm s = if hs : 1 / 2 < s.re then bosonExpVec (primeAmpLp s hs) else 0 := by rfl

/-- Normalized nonlocal coherent state $|s\rangle$ in `BosonFock`. -/
def ncs (s : ℂ) : BosonFock :=
  (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) • ncsUnnorm s
theorem ncs_def (s : ℂ) :
    ncs s = (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) • ncsUnnorm s := by rfl
theorem ncsUnnorm_eq_bosonExpVec {s : ℂ} (hs : 1 / 2 < s.re) :
    ncsUnnorm s = bosonExpVec (primeAmpLp s hs) := by rw [ncsUnnorm, dite_eq_left hs]
@[simp] theorem ncsUnnorm_apply {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    ncsUnnorm s k = (k : ℂ) ^ (-s) / (factWeight k : ℂ) := by
  rw [ncsUnnorm_eq_bosonExpVec hs, bosonExpVec_apply]; congr 1
  simp_rw [primeAmpLp_apply]; rw [← pnatPrimeProd_def, pnatPrimeProd_cpow_neg]

private lemma norm_ncsUnnorm_apply_sq {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    ‖ncsUnnorm s k‖ ^ 2 = (k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ) := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr k.pos
  rw [ncsUnnorm_apply hs, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.neg_re, Complex.norm_real,
    Real.norm_of_nonneg (factWeight_pos k).le, div_pow, ← pnatFactSq_cast_real,
    ← Real.rpow_natCast ((k : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hk.le]; ring_nf

/-- Norm-convergent basis expansion of the unnormalized nonlocal coherent state. -/
theorem hasSum_ncsUnnorm {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun k : ℕ+ ↦ ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) • ket k) (ncsUnnorm s) := by
  simpa only [ncsUnnorm_apply hs] using hasSum_ket_repr (ncsUnnorm s)
@[simp] theorem ncs_apply {s : ℂ} (hs : 1 / 2 < s.re) (k : ℕ+) :
    ncs s k =
      (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) * ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) := by
  rw [ncs_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ncsUnnorm_apply hs]

/-- Norm-convergent basis expansion of $|s\rangle$. -/
theorem hasSum_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun k : ℕ+ ↦ ((Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) *
      ((k : ℂ) ^ (-s) / (factWeight k : ℂ))) • ket k) (ncs s) := by
  simpa only [ncs_apply hs] using hasSum_ket_repr (ncs s)

/-- Identification of $|s\rangle$ with the symmetric-Fock coherent state at $(p^{-s})_{p}$. -/
theorem bosonFockSymFockEquiv_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    bosonFockSymFockEquiv (ncs s) = SymmetricFock.coherentState (primeAmpLp s hs) := by
  rw [ncs_def, ncsUnnorm_eq_bosonExpVec hs, map_smul, bosonFockSymFockEquiv_bosonExpVec,
    SymmetricFock.coherentState_def, norm_sq_primeAmpLp hs, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Unit normalization $\||s\rangle\| = 1$ for $\mathrm{Re}(s) > 1/2$. -/
theorem norm_ncs {s : ℂ} (hs : 1 / 2 < s.re) : ‖ncs s‖ = 1 := by
  rw [← bosonFockSymFockEquiv.norm_map, bosonFockSymFockEquiv_ncs hs,
    SymmetricFock.norm_coherentState]

/-- Reproducing-kernel inner product $\langle s_1 | s_2\rangle$ on the open half-plane. -/
theorem inner_ncs {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    ⟪ncs s₁, ncs s₂⟫_ℂ =
      Complex.exp (-((Real.primeZeta (2 * s₁.re) : ℂ) / 2) -
        ((Real.primeZeta (2 * s₂.re) : ℂ) / 2) + Complex.primeZeta (star s₁ + s₂)) := by
  rw [← bosonFockSymFockEquiv.inner_map_map, bosonFockSymFockEquiv_ncs hs₁,
    bosonFockSymFockEquiv_ncs hs₂, SymmetricFock.inner_coherentState, norm_sq_primeAmpLp hs₁,
    norm_sq_primeAmpLp hs₂, inner_primeAmpLp hs₁ hs₂]; congr 1; push_cast; ring

/-- Vacuum limit $\lim_{\sigma \to +\infty} |\sigma\rangle = |1\rangle$ in `BosonFock`. -/
theorem tendsto_ncs_ofReal_atTop :
    Tendsto (fun σ : ℝ ↦ ncs (σ : ℂ)) atTop (𝓝 (ket 1)) := by
  have hL := LSeries.tendsto_atTop
    (lt_of_le_of_lt abscissaOfAbsConv_primeInd_le (EReal.coe_lt_top 1))
  simp only [← complexPrimeZeta_eq_LSeries, primeInd, Nat.not_prime_one, ↓reduceIte] at hL
  have hre : Tendsto Real.primeZeta atTop (𝓝 0) := by
    simpa [Function.comp_def, ← Real.primeZeta_eq_re_complex] using
      (Complex.continuous_re.tendsto 0).comp hL
  have hpz_lim := hre.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hfun : ∀ᶠ σ : ℝ in atTop, ‖ncs (σ : ℂ) - ket 1‖ ^ 2 =
      2 - 2 * Real.exp (-Real.primeZeta (2 * σ) / 2) := by
    filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with σ hσ
    have hre' : 1 / 2 < (σ : ℂ).re := by simpa using hσ
    rw [norm_sub_sq (𝕜 := ℂ), norm_ncs hre', norm_ket, inner_ket_right, ncs_apply hre' 1]
    simp only [PNat.one_coe, Nat.cast_one, Complex.one_cpow, factWeight_one, Complex.ofReal_one,
      div_one, mul_one, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re,
      RCLike.re_to_complex]; ring
  have hexp : Tendsto (fun σ : ℝ ↦ Real.exp (-Real.primeZeta (2 * σ) / 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (by simpa using hpz_lim.neg.div_const 2)
  have h2 : Tendsto (fun σ : ℝ ↦ 2 - 2 * Real.exp (-Real.primeZeta (2 * σ) / 2))
      atTop (𝓝 (2 - 2 * 1)) := tendsto_const_nhds.sub (hexp.const_mul 2)
  norm_num at h2
  have hsqrt0 : Tendsto (fun σ : ℝ ↦ Real.sqrt (‖ncs (σ : ℂ) - ket 1‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ((tendsto_congr' hfun).mpr h2)
  exact hsqrt0.congr fun σ ↦ Real.sqrt_sq (norm_nonneg _)

/-! ### Poisson particle-number distribution -/

/-- Squared norm $\|\Pi_n |s\rangle\|^2 = e^{-P_1(2\sigma)} P_1(2\sigma)^n / n!$ on sector $n$. -/
theorem norm_sq_sectorProj_ncs {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    ‖sectorProj n (ncs s)‖ ^ 2 =
      Real.exp (-Real.primeZeta (2 * s.re)) *
        Real.primeZeta (2 * s.re) ^ n / (n.factorial : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n (ncs s))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hterm : (fun k : ℕ+ ↦ ‖sectorProj n (ncs s) k‖ ^ 2) = fun k : ℕ+ ↦
      Real.exp (-Real.primeZeta (2 * s.re)) *
        (if primeOmega k = n then (k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ) else 0) := by
    ext k; rw [sectorProj_apply]; split_ifs with hk; swap; · simp
    rw [ncs_def, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
      norm_ncsUnnorm_apply_sq hs k]; congr 2; ring
  rw [h, hterm, tsum_mul_left, tsum_sector_pnat_rpow_neg_div_pnatFactSq n hs, mul_div_assoc]

/-- Expectation value $\langle s | \Pi_n | s\rangle = e^{-P_1(2\sigma)} P_1(2\sigma)^n / n!$. -/
theorem inner_ncs_sectorProj {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    ⟪ncs s, sectorProj n (ncs s)⟫_ℂ =
      ((Real.exp (-Real.primeZeta (2 * s.re)) * Real.primeZeta (2 * s.re) ^ n /
        (n.factorial : ℝ) : ℝ) : ℂ) := by
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n (ncs s))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  rw [← norm_sq_sectorProj_ncs hs n, hn, Complex.ofReal_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_; rw [sectorProj_apply]; split_ifs
  · rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp

/-- Total probability $\sum_{n=0}^\infty \|\Pi_n |s\rangle\|^2 = 1$ of the Poisson sector law. -/
theorem hasSum_norm_sq_sectorProj_ncs {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ ‖sectorProj n (ncs s)‖ ^ 2) 1 := by
  simp_rw [norm_sq_sectorProj_ncs hs, mul_div_assoc]
  have hexp : HasSum (fun n : ℕ ↦ Real.primeZeta (2 * s.re) ^ n / (n.factorial : ℝ))
      (Real.exp (Real.primeZeta (2 * s.re))) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (Real.primeZeta (2 * s.re))
  simpa [← Real.exp_add] using hexp.mul_left (Real.exp (-Real.primeZeta (2 * s.re)))

/-! ### Simultaneous eigenstate property for all $\hat{a}_n$ -/

private lemma pmap_apply_congr {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v₁ v₂ : BosonFock} (hv : v₁ = v₂) (h₁ : v₁ ∈ T₁.domain) (h₂ : v₂ ∈ T₂.domain) :
    T₁ ⟨v₁, h₁⟩ = T₂ ⟨v₂, h₂⟩ := by subst hT hv; rfl

/-- Domain membership of `ncsUnnorm s` in $D(\hat{a}_n)$ for every $n \in \mathbb{N}_+$. -/
theorem ncsUnnorm_mem_annihilNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    ncsUnnorm s ∈ annihilNatDomain n := by
  rw [mem_annihilNatDomain_iff]
  refine ((summable_pnat_rpow_neg_div_pnatFactSq hs).mul_left ((n : ℝ) ^ (-2 * s.re))).congr
    fun k ↦ ?_
  rw [norm_ncsUnnorm_apply_sq hs (k * n), pnatFactSq_cast_real (k * n), div_pow,
    div_mul_div_cancel₀ (pow_ne_zero 2 (factWeight_ne_zero (k * n))), ← pnatFactSq_cast_real k,
    PNat.mul_coe, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring

/-- Unnormalized eigenstate identity for every composite annihilation operator $\hat{a}_n$. -/
theorem annihilNat_ncsUnnorm {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    annihilNat n ⟨ncsUnnorm s, ncsUnnorm_mem_annihilNatDomain hs n⟩ =
      ((n : ℂ) ^ (-s)) • ncsUnnorm s := by
  ext k; erw [annihilNat_apply]; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * ncsUnnorm s (k * n) =
    (n : ℂ) ^ (-s) * ncsUnnorm s k
  have hfw1 : (factWeight (k * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero _)
  have hfw2 : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero _)
  rw [ncsUnnorm_apply hs, ncsUnnorm_apply hs, Complex.ofReal_div, PNat.mul_coe, Nat.cast_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp [hfw1, hfw2]

/-- Domain membership $|s\rangle \in D(\hat{a}_n)$ for every $n \in \mathbb{N}_+$. -/
theorem ncs_mem_annihilNatDomain {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    ncs s ∈ annihilNatDomain n :=
  (annihilNatDomain n).smul_mem _ (ncsUnnorm_mem_annihilNatDomain hs n)

/-- Simultaneous eigenstate equation $\hat{a}_n |s\rangle = n^{-s} |s\rangle$ on $D(\hat{a}_n)$. -/
theorem annihilNat_ncs {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩ = ((n : ℂ) ^ (-s)) • ncs s := by
  have hsmul : (⟨ncs s, ncs_mem_annihilNatDomain hs n⟩ : (annihilNat n).domain) =
      (Real.exp (-Real.primeZeta (2 * s.re) / 2) : ℂ) •
        (⟨ncsUnnorm s, ncsUnnorm_mem_annihilNatDomain hs n⟩ : (annihilNat n).domain) :=
    Subtype.ext (ncs_def s)
  erw [hsmul, LinearPMap.map_smul, annihilNat_ncsUnnorm hs n]; rw [smul_comm, ← ncs_def]

/-- Site-domain membership $|s\rangle \in D(\hat{a}_p)$ for every prime $p$. -/
theorem ncs_mem_siteDomain {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    ncs s ∈ siteDomain p := by
  have h := ncs_mem_annihilNatDomain hs (p : ℕ+)
  rwa [← annihilNat_domain, annihilNat_prime p, annihilSite_domain] at h

/-- Prime-site eigenstate equation $\hat{a}_p |s\rangle = p^{-s} |s\rangle$. -/
theorem annihilSite_ncs {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ = ((p : ℂ) ^ (-s)) • ncs s :=
  (pmap_apply_congr (annihilNat_prime p).symm rfl _ _).trans (annihilNat_ncs hs (p : ℕ+))

/-- Expectation value $\langle s | \hat{a}_n | s\rangle = n^{-s}$ for $\mathrm{Re}(s) > 1/2$. -/
theorem inner_ncs_annihilNat {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    ⟪ncs s, annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩⟫_ℂ = (n : ℂ) ^ (-s) := by
  rw [annihilNat_ncs hs n, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_ncs hs]; simp

/-- Uniform expectation bound $|\langle s | \hat{a}_n | s\rangle| \le n^{-1/2}$. -/
theorem norm_inner_ncs_annihilNat_le {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ+) :
    ‖⟪ncs s, annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩⟫_ℂ‖ ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [inner_ncs_annihilNat hs n, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt n.pos) (by linarith)

/-- Strict expectation bound $|\langle s | \hat{a}_n | s\rangle| < n^{-1/2}$ for $n \ge 2$. -/
theorem norm_inner_ncs_annihilNat_lt {s : ℂ} (hs : 1 / 2 < s.re) {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    ‖⟪ncs s, annihilNat n ⟨ncs s, ncs_mem_annihilNatDomain hs n⟩⟫_ℂ‖ <
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [inner_ncs_annihilNat hs n, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos), Complex.neg_re]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < (n : ℕ))) (by linarith)

/-- Boundary equality $|\langle 1 | \hat{a}_1 | 1\rangle| = 1 = 1^{-1/2}$ at $n = 1$. -/
theorem not_norm_inner_ncs_annihilNat_one_lt :
    ¬ ‖⟪ncs 1, annihilNat 1 ⟨ncs 1, ncs_mem_annihilNatDomain (by norm_num) 1⟩⟫_ℂ‖ <
      ((1 : ℕ+) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [inner_ncs_annihilNat (by norm_num) 1]; simp

/-! ### Site quadratures, Heisenberg uncertainty, and minimal-uncertainty saturation -/

private def annihilLM (p : Nat.Primes) : siteDomain p →ₗ[ℂ] BosonFock := (annihilSite p).toFun
private def createLM (p : Nat.Primes) : siteDomain p →ₗ[ℂ] BosonFock := (createSite p).toFun
private def siteQuadOp (p : Nat.Primes) (c s : ℂ) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := siteDomain p
  toFun := c • (annihilLM p + s • createLM p)
private lemma inner_annihilLM_eq_inner_createLM (p : Nat.Primes) (u v : siteDomain p) :
    ⟪annihilLM p u, (v : BosonFock)⟫_ℂ = ⟪(u : BosonFock), createLM p v⟫_ℂ :=
  inner_annihilSite_eq_inner_createSite p u v

private lemma isSymmetric_siteQuadOp (p : Nat.Primes) {c s : ℂ} (hcs : star c = c * s)
    (hs_inv : star s * s = 1) : (siteQuadOp p c s).IsFormalAdjoint (siteQuadOp p c s) := by
  intro (u : siteDomain p) (v : siteDomain p)
  change ⟪c • (annihilLM p u + s • createLM p u), v.1⟫_ℂ =
    ⟪u.1, c • (annihilLM p v + s • createLM p v)⟫_ℂ
  have hcs' : star (c * s) = c := by rw [star_mul, hcs]; linear_combination c * hs_inv
  rw [smul_add, smul_add, smul_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, starRingEnd_apply,
    starRingEnd_apply, hcs, hcs', inner_annihilLM_eq_inner_createLM p u v,
    ← inner_conj_symm _ v.1, ← inner_annihilLM_eq_inner_createLM p v u, inner_conj_symm]; ring

private lemma siteQuadOp_mem_siteDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) (c s : ℂ) :
    siteQuadOp q c s ⟨v, totalNumberDomain_le_siteDomain q hv⟩ ∈ siteDomain p :=
  (siteDomain p).smul_mem _ ((siteDomain p).add_mem
    (annihilSite_mem_siteDomain_of_mem_totalNumberDomain p q hv)
    ((siteDomain p).smul_mem _ (createSite_mem_siteDomain_of_mem_totalNumberDomain p q hv)))

private lemma siteQuadOp_comm (p q : Nat.Primes) {v : BosonFock} (hv : v ∈ totalNumberDomain)
    (c₁ c₂ s₁ s₂ : ℂ) :
    siteQuadOp p c₁ s₁ ⟨siteQuadOp q c₂ s₂ ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
        siteQuadOp_mem_siteDomain p q hv c₂ s₂⟩ -
      siteQuadOp q c₂ s₂ ⟨siteQuadOp p c₁ s₁ ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
        siteQuadOp_mem_siteDomain q p hv c₁ s₁⟩ =
      if p = q then (c₁ * c₂ * (s₂ - s₁)) • v else 0 := by
  let a_qp : siteDomain p := ⟨annihilLM q ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
    annihilSite_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩
  let c_qp : siteDomain p := ⟨createLM q ⟨v, totalNumberDomain_le_siteDomain q hv⟩,
    createSite_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩
  let a_pq : siteDomain q := ⟨annihilLM p ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
    annihilSite_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩
  let c_pq : siteDomain q := ⟨createLM p ⟨v, totalNumberDomain_le_siteDomain p hv⟩,
    createSite_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩
  change c₁ • (annihilLM p (c₂ • (a_qp + s₂ • c_qp)) + s₁ • createLM p (c₂ • (a_qp + s₂ • c_qp))) -
    c₂ • (annihilLM q (c₁ • (a_pq + s₁ • c_pq)) + s₂ • createLM q (c₁ • (a_pq + s₁ • c_pq))) = _
  have haa : annihilLM p a_qp = annihilLM q a_pq := annihilSite_comm_of_mem_totalNumberDomain p q hv
  have hcc : createLM p c_qp = createLM q c_pq := createSite_comm_of_mem_totalNumberDomain p q hv
  have hccr1 : annihilLM p c_qp - createLM q a_pq = if p = q then v else 0 :=
    annihilSite_createSite_sub_of_mem_totalNumberDomain p q hv
  have hccr2 : annihilLM q c_pq - createLM p a_qp = if q = p then v else 0 :=
    annihilSite_createSite_sub_of_mem_totalNumberDomain q p hv
  have halg : c₁ • (annihilLM p (c₂ • (a_qp + s₂ • c_qp)) +
        s₁ • createLM p (c₂ • (a_qp + s₂ • c_qp))) - c₂ • (annihilLM q (c₁ • (a_pq + s₁ • c_pq)) +
        s₂ • createLM q (c₁ • (a_pq + s₁ • c_pq))) =
      (c₁ * c₂ * s₂) • (annihilLM p c_qp - createLM q a_pq) -
        (c₁ * c₂ * s₁) • (annihilLM q c_pq - createLM p a_qp) := by
    simp only [map_smul, map_add, haa, hcc]; module
  rw [halg, hccr1, hccr2]
  by_cases hpq : p = q
  · subst hpq; simp only [ite_true]; module
  · simp [hpq, Ne.symm hpq]

private lemma quad_comm_eq {p q : Nat.Primes} {T S : Nat.Primes → BosonFock →ₗ.[ℂ] BosonFock}
    {c₁ c₂ s₁ s₂ : ℂ} (hT : ∀ r, T r = siteQuadOp r c₁ s₁) (hS : ∀ r, S r = siteQuadOp r c₂ s₂)
    {v : BosonFock} (hv : v ∈ totalNumberDomain) (hvS : v ∈ (S q).domain)
    (hvT : v ∈ (T p).domain) (hvTS : S q ⟨v, hvS⟩ ∈ (T p).domain)
    (hvST : T p ⟨v, hvT⟩ ∈ (S q).domain) :
    T p ⟨S q ⟨v, hvS⟩, hvTS⟩ - S q ⟨T p ⟨v, hvT⟩, hvST⟩ =
      if p = q then (c₁ * c₂ * (s₂ - s₁)) • v else 0 := by
  rw [pmap_apply_congr (hT p) (pmap_apply_congr (hS q) rfl hvS
      (totalNumberDomain_le_siteDomain q hv)) hvTS (siteQuadOp_mem_siteDomain p q hv _ _),
    pmap_apply_congr (hS q) (pmap_apply_congr (hT p) rfl hvT
      (totalNumberDomain_le_siteDomain p hv)) hvST (siteQuadOp_mem_siteDomain q p hv _ _),
    siteQuadOp_comm p q hv]

/-- Site position operator $\hat{X}_p = \frac{1}{\sqrt{2}}(\hat{a}_p + \hat{a}_p^\dagger)$. -/
def sitePosOp (p : Nat.Primes) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := siteDomain p
  toFun := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (annihilLM p + createLM p)

/-- Site momentum operator $\hat{P}_p = \frac{1}{\sqrt{2} i}(\hat{a}_p - \hat{a}_p^\dagger)$. -/
def siteMomOp (p : Nat.Primes) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := siteDomain p
  toFun := (1 / (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) • (annihilLM p - createLM p)

private lemma sitePosOp_eq_siteQuadOp (p : Nat.Primes) :
    sitePosOp p = siteQuadOp p ((1 / Real.sqrt 2 : ℝ) : ℂ) 1 := by
  dsimp [sitePosOp, siteQuadOp]; congr 1; ext u; simp
private lemma siteMomOp_eq_siteQuadOp (p : Nat.Primes) :
    siteMomOp p = siteQuadOp p (1 / (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) (-1) := by
  dsimp [siteMomOp, siteQuadOp]; congr 1; ext u; simp [sub_eq_add_neg]

@[simp] theorem sitePosOp_domain (p : Nat.Primes) : (sitePosOp p).domain = siteDomain p := by rfl
@[simp] theorem siteMomOp_domain (p : Nat.Primes) : (siteMomOp p).domain = siteDomain p := by rfl
theorem sitePosOp_apply (p : Nat.Primes) (u : siteDomain p) :
    sitePosOp p ⟨u.1, (sitePosOp_domain p).symm ▸ u.2⟩ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (annihilSite p u + createSite p u) := by rfl
theorem siteMomOp_apply (p : Nat.Primes) (u : siteDomain p) :
    siteMomOp p ⟨u.1, (siteMomOp_domain p).symm ▸ u.2⟩ =
      (1 / (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) • (annihilSite p u - createSite p u) := by rfl

/-- Symmetry (`IsFormalAdjoint` with itself) of $\hat{X}_p$. -/
theorem isSymmetric_sitePosOp (p : Nat.Primes) :
    (sitePosOp p).IsFormalAdjoint (sitePosOp p) := by
  rw [sitePosOp_eq_siteQuadOp]; exact isSymmetric_siteQuadOp p (by simp) (by simp)

/-- Symmetry (`IsFormalAdjoint` with itself) of $\hat{P}_p$. -/
theorem isSymmetric_siteMomOp (p : Nat.Primes) :
    (siteMomOp p).IsFormalAdjoint (siteMomOp p) := by
  rw [siteMomOp_eq_siteQuadOp]; exact isSymmetric_siteQuadOp p (by simp) (by simp)

theorem sitePosOp_mem_siteDomain_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    sitePosOp q ⟨v, (sitePosOp_domain q).symm ▸ totalNumberDomain_le_siteDomain q hv⟩ ∈
      siteDomain p := by
  rw [pmap_apply_congr (sitePosOp_eq_siteQuadOp q) rfl _ (totalNumberDomain_le_siteDomain q hv)]
  exact siteQuadOp_mem_siteDomain p q hv _ _
theorem siteMomOp_mem_siteDomain_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    siteMomOp q ⟨v, (siteMomOp_domain q).symm ▸ totalNumberDomain_le_siteDomain q hv⟩ ∈
      siteDomain p := by
  rw [pmap_apply_congr (siteMomOp_eq_siteQuadOp q) rfl _ (totalNumberDomain_le_siteDomain q hv)]
  exact siteQuadOp_mem_siteDomain p q hv _ _

/-- Canonical commutation relation $[\hat{X}_p, \hat{P}_q] v = i \delta_{p,q} v$ on $D(\hat{N})$. -/
theorem sitePosOp_siteMomOp_comm_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    sitePosOp p
        ⟨siteMomOp q ⟨v, (siteMomOp_domain q).symm ▸ totalNumberDomain_le_siteDomain q hv⟩,
          (sitePosOp_domain p).symm ▸ siteMomOp_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ -
      siteMomOp q
        ⟨sitePosOp p ⟨v, (sitePosOp_domain p).symm ▸ totalNumberDomain_le_siteDomain p hv⟩,
          (siteMomOp_domain q).symm ▸ sitePosOp_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ =
      if p = q then Complex.I • v else 0 := by
  rw [quad_comm_eq sitePosOp_eq_siteQuadOp siteMomOp_eq_siteQuadOp hv]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_cast
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 / (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) *
      ((-1 : ℂ) - 1) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hs2, Complex.I_ne_zero]; rw [hsq]; linear_combination -2 * Complex.I_sq
  rw [hc]

/-- Commutativity $[\hat{X}_p, \hat{X}_q] v = 0$ on $D(\hat{N})$. -/
theorem sitePosOp_comm_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    sitePosOp p
        ⟨sitePosOp q ⟨v, (sitePosOp_domain q).symm ▸ totalNumberDomain_le_siteDomain q hv⟩,
          (sitePosOp_domain p).symm ▸ sitePosOp_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ -
      sitePosOp q
        ⟨sitePosOp p ⟨v, (sitePosOp_domain p).symm ▸ totalNumberDomain_le_siteDomain p hv⟩,
          (sitePosOp_domain q).symm ▸ sitePosOp_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ =
      0 := by
  rw [quad_comm_eq sitePosOp_eq_siteQuadOp sitePosOp_eq_siteQuadOp hv]; simp

/-- Commutativity $[\hat{P}_p, \hat{P}_q] v = 0$ on $D(\hat{N})$. -/
theorem siteMomOp_comm_of_mem_totalNumberDomain (p q : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) :
    siteMomOp p
        ⟨siteMomOp q ⟨v, (siteMomOp_domain q).symm ▸ totalNumberDomain_le_siteDomain q hv⟩,
          (siteMomOp_domain p).symm ▸ siteMomOp_mem_siteDomain_of_mem_totalNumberDomain p q hv⟩ -
      siteMomOp q
        ⟨siteMomOp p ⟨v, (siteMomOp_domain p).symm ▸ totalNumberDomain_le_siteDomain p hv⟩,
          (siteMomOp_domain q).symm ▸ siteMomOp_mem_siteDomain_of_mem_totalNumberDomain q p hv⟩ =
      0 := by
  rw [quad_comm_eq siteMomOp_eq_siteQuadOp siteMomOp_eq_siteQuadOp hv]; simp

/-- Quantum variance $\sigma_T^2(v)$ of an unbounded observable $T$ at state $v$. -/
def siteObsVariance (T : BosonFock →ₗ.[ℂ] BosonFock) (v : BosonFock)
    (hv1 : v ∈ T.domain) (hv2 : T ⟨v, hv1⟩ ∈ T.domain) : ℝ :=
  (⟪v, T ⟨T ⟨v, hv1⟩, hv2⟩⟫_ℂ).re - ((⟪v, T ⟨v, hv1⟩⟫_ℂ).re) ^ 2
theorem siteObsVariance_def (T : BosonFock →ₗ.[ℂ] BosonFock) (v : BosonFock)
    (hv1 : v ∈ T.domain) (hv2 : T ⟨v, hv1⟩ ∈ T.domain) :
    siteObsVariance T v hv1 hv2 =
      (⟪v, T ⟨T ⟨v, hv1⟩, hv2⟩⟫_ℂ).re - ((⟪v, T ⟨v, hv1⟩⟫_ℂ).re) ^ 2 := by rfl

/-- Shifted-norm variance formula $\|T v - \langle v, T v\rangle v\|^2$ for symmetric $T$. -/
theorem siteObsVariance_eq_norm_sub_sq {T : BosonFock →ₗ.[ℂ] BosonFock}
    (hT : T.IsFormalAdjoint T) {v : BosonFock} (hv_norm : ‖v‖ = 1)
    (hv1 : v ∈ T.domain) (hv2 : T ⟨v, hv1⟩ ∈ T.domain) :
    siteObsVariance T v hv1 hv2 = ‖T ⟨v, hv1⟩ - (⟪v, T ⟨v, hv1⟩⟫_ℂ) • v‖ ^ 2 := by
  have hreal : ⟪v, T ⟨v, hv1⟩⟫_ℂ = (((⟪v, T ⟨v, hv1⟩⟫_ℂ).re : ℝ) : ℂ) :=
    Complex.ext rfl (hT.im_inner_self_apply ⟨v, hv1⟩)
  have hT2 : (⟪v, T ⟨T ⟨v, hv1⟩, hv2⟩⟫_ℂ).re = ‖T ⟨v, hv1⟩‖ ^ 2 := by
    rw [← hT ⟨v, hv1⟩ ⟨T ⟨v, hv1⟩, hv2⟩, inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [siteObsVariance_def, hT2, norm_sub_sq (𝕜 := ℂ), norm_smul, hv_norm, mul_one, inner_smul_right,
    ← inner_conj_symm _ v, hreal, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, RCLike.re_to_complex]; ring

/-- Position variance $\sigma_{\hat{X}_p}^2(v)$ on `totalNumberDomain`. -/
def sitePosVariance (p : Nat.Primes) (v : BosonFock) (hv : v ∈ totalNumberDomain) : ℝ :=
  siteObsVariance (sitePosOp p) v (totalNumberDomain_le_siteDomain p hv)
    (sitePosOp_mem_siteDomain_of_mem_totalNumberDomain p p hv)

/-- Momentum variance $\sigma_{\hat{P}_p}^2(v)$ on `totalNumberDomain`. -/
def siteMomVariance (p : Nat.Primes) (v : BosonFock) (hv : v ∈ totalNumberDomain) : ℝ :=
  siteObsVariance (siteMomOp p) v (totalNumberDomain_le_siteDomain p hv)
    (siteMomOp_mem_siteDomain_of_mem_totalNumberDomain p p hv)

/-- Heisenberg uncertainty principle $\sigma_{\hat{X}_p}^2(v)\, \sigma_{\hat{P}_p}^2(v) \ge 1/4$. -/
theorem heisenberg_uncertainty_site (p : Nat.Primes) {v : BosonFock}
    (hv : v ∈ totalNumberDomain) (hnorm : ‖v‖ = 1) :
    1 / 4 ≤ sitePosVariance p v hv * siteMomVariance p v hv := by
  let hvS := totalNumberDomain_le_siteDomain p hv
  let hvXS := sitePosOp_mem_siteDomain_of_mem_totalNumberDomain p p hv
  let hvPS := siteMomOp_mem_siteDomain_of_mem_totalNumberDomain p p hv
  rw [sitePosVariance, siteMomVariance]
  erw [siteObsVariance_eq_norm_sub_sq (isSymmetric_sitePosOp p) hnorm hvS hvXS,
    siteObsVariance_eq_norm_sub_sq (isSymmetric_siteMomOp p) hnorm hvS hvPS]
  set μX : ℂ := ⟪v, sitePosOp p ⟨v, hvS⟩⟫_ℂ with hμX_def
  set μP : ℂ := ⟪v, siteMomOp p ⟨v, hvS⟩⟫_ℂ with hμP_def
  set x : BosonFock := sitePosOp p ⟨v, hvS⟩ - μX • v
  set y : BosonFock := siteMomOp p ⟨v, hvS⟩ - μP • v
  have hμX : starRingEnd ℂ μX = μX :=
    Complex.conj_eq_iff_im.mpr ((isSymmetric_sitePosOp p).im_inner_self_apply ⟨v, hvS⟩)
  have hμP : starRingEnd ℂ μP = μP :=
    Complex.conj_eq_iff_im.mpr ((isSymmetric_siteMomOp p).im_inner_self_apply ⟨v, hvS⟩)
  have hX_self : ⟪sitePosOp p ⟨v, hvS⟩, v⟫_ℂ = μX := by rw [← inner_conj_symm _ v, hμX]
  have hP_self : ⟪siteMomOp p ⟨v, hvS⟩, v⟫_ℂ = μP := by rw [← inner_conj_symm _ v, hμP]
  have hsub : ⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ = ⟪sitePosOp p ⟨v, hvS⟩, siteMomOp p ⟨v, hvS⟩⟫_ℂ -
      ⟪siteMomOp p ⟨v, hvS⟩, sitePosOp p ⟨v, hvS⟩⟫_ℂ := by
    dsimp only [x, y]; simp only [inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hμX, hμP, hX_self, hP_self, ← hμX_def, ← hμP_def]; ring
  have hccr := sitePosOp_siteMomOp_comm_of_mem_totalNumberDomain p p hv
  rw [ite_eq_left rfl] at hccr
  have hcomm : ⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ = Complex.I := by
    rw [hsub, isSymmetric_sitePosOp p ⟨v, hvS⟩ ⟨siteMomOp p ⟨v, hvS⟩, hvPS⟩,
      isSymmetric_siteMomOp p ⟨v, hvS⟩ ⟨sitePosOp p ⟨v, hvS⟩, hvXS⟩, ← inner_sub_right]
    erw [hccr]; rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]; simp
  have him : (⟪x, y⟫_ℂ).im = 1 / 2 := by
    have h := congrArg Complex.im hcomm
    rw [← inner_conj_symm _ x, Complex.sub_im, Complex.conj_im, Complex.I_im] at h; linarith
  have hle : (1 / 2 : ℝ) ≤ ‖x‖ * ‖y‖ :=
    (show (1 / 2 : ℝ) = |(⟪x, y⟫_ℂ).im| by rw [him]; norm_num).trans_le
      ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm x y))
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Total number operator domain membership $|s\rangle \in D(\hat{N})$. -/
theorem ncs_mem_totalNumberDomain {s : ℂ} (hs : 1 / 2 < s.re) : ncs s ∈ totalNumberDomain := by
  rw [mem_totalNumberDomain_iff_summable_sectorProj]
  set x : ℝ := Real.primeZeta (2 * s.re); have hx : 0 ≤ x := Real.primeZeta_nonneg (2 * s.re)
  simp_rw [norm_sq_sectorProj_ncs hs]; rw [← summable_nat_add_iff 2]
  have hexp : Summable (fun m : ℕ ↦ (2 * Real.exp (-x) * x ^ 2) * (x ^ m / (m.factorial : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ] at *; exact (NormedSpace.expSeries_div_hasSum_exp x).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hexp
  have hdiv : ((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by push_cast; nlinarith)
  have hfact : ((m + 2).factorial : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
  have hrew : ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.exp (-x) * x ^ (m + 2) / ((m + 2).factorial : ℝ)) =
      (Real.exp (-x) * x ^ 2 * (x ^ m / (m.factorial : ℝ))) *
        (((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
    rw [pow_add, hfact]; ring
  rw [hrew]; linarith [mul_le_mul_of_nonneg_left hdiv
    (by positivity : 0 ≤ Real.exp (-x) * x ^ 2 * (x ^ m / (m.factorial : ℝ)))]

private lemma siteQuad_variance_ncs {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) {p : Nat.Primes}
    {T : BosonFock →ₗ.[ℂ] BosonFock} {c s : ℂ} (hT : T = siteQuadOp p c s)
    (hcs : star c = c * s) (hs_inv : star s * s = 1) (hc : ‖c‖ ^ 2 = 1 / 2)
    (hv1 : ncs s₀ ∈ T.domain) (hv2 : T ⟨ncs s₀, hv1⟩ ∈ T.domain) :
    siteObsVariance T (ncs s₀) hv1 hv2 = 1 / 2 := by
  subst hT; let v : siteDomain p := ⟨ncs s₀, hv1⟩
  have hnorm : ‖(v : BosonFock)‖ = 1 := norm_ncs hs₀
  set α : ℂ := (p : ℂ) ^ (-s₀)
  have heig : annihilLM p v = α • (v : BosonFock) := annihilSite_ncs hs₀ p
  rw [siteObsVariance_eq_norm_sub_sq (isSymmetric_siteQuadOp p hcs hs_inv) hnorm hv1 hv2]
  have hinner_cr : ⟪(v : BosonFock), createLM p v⟫_ℂ = star α := by
    rw [← inner_annihilLM_eq_inner_createLM p v v, heig, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hnorm]; simp
  let u : BosonFock := createLM p v - star α • (v : BosonFock)
  have horth : ⟪(v : BosonFock), u⟫_ℂ = 0 := by
    dsimp [u]; rw [inner_sub_right, hinner_cr, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hnorm_cr : ‖createLM p v‖ ^ 2 = ‖α‖ ^ 2 + 1 := by
    change ‖createSite p v‖ ^ 2 = _; rw [norm_sq_createSite p v]
    change ‖annihilLM p v‖ ^ 2 + ‖(v : BosonFock)‖ ^ 2 = _; rw [heig, norm_smul, hnorm]; simp
  have hre_α : ((starRingEnd ℂ) α * α).re = ‖α‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    dsimp [u]; rw [norm_sub_sq (𝕜 := ℂ), hnorm_cr, norm_smul, hnorm, mul_one, inner_smul_right,
      ← inner_conj_symm _ (v : BosonFock), hinner_cr]
    simp only [Complex.star_def, Complex.norm_conj, Complex.conj_conj, RCLike.re_to_complex, hre_α]
    ring
  have hw : siteQuadOp p c s v = star c • u + (c * α + star c * star α) • (v : BosonFock) := by
    change c • (annihilLM p v + s • createLM p v) = _
    dsimp [u]; rw [heig, smul_add, smul_smul c s, ← hcs, Complex.star_def]; module
  have hmean : ⟪(v : BosonFock), siteQuadOp p c s v⟫_ℂ = c * α + star c * star α := by
    rw [hw, inner_add_right, inner_smul_right, horth, mul_zero, zero_add, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnorm]; simp
  change ‖siteQuadOp p c s v - ⟪(v : BosonFock), siteQuadOp p c s v⟫_ℂ • (v : BosonFock)‖ ^ 2 = _
  rw [hmean, hw, add_sub_cancel_right, norm_smul, Complex.star_def, Complex.norm_conj, mul_pow, hc,
    hu_norm, mul_one]

/-- Minimal position-uncertainty identity $\sigma_{\hat{X}_p}^2(|s\rangle) = 1/2$. -/
theorem sitePosVariance_ncs {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    sitePosVariance p (ncs s) (ncs_mem_totalNumberDomain hs) = 1 / 2 :=
  siteQuad_variance_ncs hs (sitePosOp_eq_siteQuadOp p) (by simp) (by simp)
    (by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
          Real.sq_sqrt zero_le_two]; norm_num) _ _

/-- Minimal momentum-uncertainty identity $\sigma_{\hat{P}_p}^2(|s\rangle) = 1/2$. -/
theorem siteMomVariance_ncs {s : ℂ} (hs : 1 / 2 < s.re) (p : Nat.Primes) :
    siteMomVariance p (ncs s) (ncs_mem_totalNumberDomain hs) = 1 / 2 :=
  siteQuad_variance_ncs hs (siteMomOp_eq_siteQuadOp p) (by simp) (by simp)
    (by rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, Real.sq_sqrt zero_le_two]) _ _

/-! ### Half-plane distance, injectivity, smoothness, cusp, and Lipschitz asymptotics -/

/-- Squared norm distance $\||s_1\rangle - |s_2\rangle\|^2$ from overlap real part. -/
theorem norm_ncs_sub_sq {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    ‖ncs s₁ - ncs s₂‖ ^ 2 = 2 - 2 * (⟪ncs s₁, ncs s₂⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_ncs hs₁, norm_ncs hs₂]; simp only [RCLike.re_to_complex]; ring

/-- Injectivity $|s_1\rangle = |s_2\rangle \iff s_1 = s_2$ on $\mathrm{Re}(s) > 1/2$. -/
theorem ncs_eq_iff {s₁ s₂ : ℂ} (hs₁ : 1 / 2 < s₁.re) (hs₂ : 1 / 2 < s₂.re) :
    ncs s₁ = ncs s₂ ↔ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hc_eq : ncs s₁ 1 = ncs s₂ 1 := congrArg (fun v : BosonFock ↦ v 1) h
  simp only [ncs_apply hs₁ 1, ncs_apply hs₂ 1, PNat.one_coe, Nat.cast_one, Complex.one_cpow,
    factWeight_one, Complex.ofReal_one, div_one, mul_one] at hc_eq
  have heig : ∀ k : ℕ+, (k : ℂ) ^ (-s₁) = (k : ℂ) ^ (-s₂) := fun k ↦ by
    have hk := congrArg (fun v : BosonFock ↦ v k) h
    rw [ncs_apply hs₁ k, ncs_apply hs₂ k, hc_eq] at hk
    exact div_left_inj₀ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)) |>.mp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hk)
  have hre : s₁.re = s₂.re := by
    have hnorm := congrArg norm (heig 2)
    simp only [PNat.val_ofNat, Nat.cast_ofNat, ← Complex.ofReal_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re] at hnorm
    linarith [(Real.rpow_right_inj zero_lt_two (by norm_num)).mp hnorm]
  have hlog : ∀ k : ℕ+, ∃ m : ℤ, (s₂.im - s₁.im) * Real.log k = m * (2 * Real.pi) := fun k ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (by simpa only [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr k.ne_zero)] using heig k)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_pos.mpr k.pos).le] at hm
    refine ⟨m, ?_⟩; have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      add_zero, mul_one] at him; linarith
  obtain ⟨m, hm⟩ := hlog 2; obtain ⟨n, hn⟩ := hlog 3
  simp only [PNat.val_ofNat, Nat.cast_ofNat] at hm hn
  have hrel : (m : ℝ) * Real.log 3 = (n : ℝ) * Real.log 2 :=
    mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (by linarith [congrArg (· * Real.log 3) hm, congrArg (· * Real.log 2) hn])
  have h1 := congrArg abs hrel
  rw [abs_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num)),
    abs_of_pos (Real.log_pos one_lt_two), ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast] at h1
  have hexp := congrArg Real.exp (by linarith : Real.log 3 * (m.natAbs : ℝ) =
    Real.log 2 * (n.natAbs : ℝ))
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.rpow_def_of_pos zero_lt_two,
    Real.rpow_natCast, Real.rpow_natCast] at hexp
  have hpow_nat : 3 ^ m.natAbs = 2 ^ n.natAbs := by exact_mod_cast hexp
  have hn0 : n = 0 := by
    by_contra hne_n
    have h23 := Nat.prime_two.dvd_of_dvd_pow
      (hpow_nat ▸ dvd_pow_self 2 (Int.natAbs_pos.mpr hne_n).ne'); omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  exact Complex.ext hre (by
    linarith [(mul_eq_zero.mp hn).resolve_right (Real.log_pos (by norm_num)).ne'])

/-- Holomorphy (`AnalyticOnNhd ℂ`) of `Complex.primeZeta` on $\mathrm{Re}(s) > 1$. -/
theorem analyticOnNhd_complexPrimeZeta :
    AnalyticOnNhd ℂ Complex.primeZeta {s : ℂ | 1 < s.re} := by
  rw [complexPrimeZeta_eq_LSeries]
  exact (LSeries_analyticOnNhd primeInd).mono fun s (hs : 1 < s.re) ↦
    lt_of_le_of_lt abscissaOfAbsConv_primeInd_le (by exact_mod_cast hs)

/-- Real $C^\infty$-smoothness of `Complex.primeZeta` on $\mathrm{Re}(s) > 1$. -/
theorem contDiffOn_complexPrimeZeta :
    ContDiffOn ℝ (⊤ : ℕ∞) Complex.primeZeta {s : ℂ | 1 < s.re} :=
  analyticOnNhd_complexPrimeZeta.restrictScalars.contDiffOn
    (isOpen_lt continuous_const Complex.continuous_re).uniqueDiffOn

/-- Real $C^\infty$-smoothness of $s_1 \mapsto \||s_1\rangle - |s_2\rangle\|^2$. -/
theorem contDiffOn_norm_ncs_sub_sq {s₂ : ℂ} (hs₂ : 1 / 2 < s₂.re) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ ‖ncs s₁ - ncs s₂‖ ^ 2) {s₁ : ℂ | 1 / 2 < s₁.re} := by
  let U : Set ℂ := {s₁ : ℂ | 1 / 2 < s₁.re}
  have hreal_pz : ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ (Real.primeZeta (2 * s₁.re) : ℂ)) U := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ ((2 * s₁.re : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)
    have hmaps : Set.MapsTo (fun s₁ : ℂ ↦ ((2 * s₁.re : ℝ) : ℂ)) U {w : ℂ | 1 < w.re} :=
      fun s₁ (hs₁ : 1 / 2 < s₁.re) ↦ by rw [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
    exact (contDiffOn_complexPrimeZeta.comp hlin.contDiffOn hmaps).congr fun s₁ _ ↦
      (Complex.primeZeta_ofReal (2 * s₁.re)).symm
  have hshift_pz : ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ Complex.primeZeta (star s₁ + s₂)) U :=
    contDiffOn_complexPrimeZeta.comp
      (Complex.conjCLE.toContinuousLinearMap.contDiff.add contDiff_const).contDiffOn
      fun s₁ (hs₁ : 1 / 2 < s₁.re) ↦ by
        rw [Set.mem_ofPred_eq, Complex.add_re, Complex.star_def, Complex.conj_re]; linarith
  have hexp_arg : ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ -((Real.primeZeta (2 * s₁.re) : ℂ) / 2) -
      ((Real.primeZeta (2 * s₂.re) : ℂ) / 2) + Complex.primeZeta (star s₁ + s₂)) U :=
    ((hreal_pz.div_const 2).neg.sub contDiffOn_const).add hshift_pz
  have hinner_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦
      2 - 2 * (Complex.exp (-((Real.primeZeta (2 * s₁.re) : ℂ) / 2) -
        ((Real.primeZeta (2 * s₂.re) : ℂ) / 2) + Complex.primeZeta (star s₁ + s₂))).re) U :=
    contDiffOn_const.sub (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn
      (Complex.contDiff_exp.comp_contDiffOn hexp_arg)))
  exact hinner_smooth.congr fun s₁ hs₁ ↦ by rw [norm_ncs_sub_sq hs₁ hs₂, inner_ncs hs₁ hs₂]

/-- Real $C^\infty$-smoothness of $s_1 \mapsto \||s_1\rangle - |s_2\rangle\|$ off $s_2$. -/
theorem contDiffOn_norm_ncs_sub_sdiff {s₂ : ℂ} (hs₂ : 1 / 2 < s₂.re) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s₁ : ℂ ↦ ‖ncs s₁ - ncs s₂‖)
      ({s₁ : ℂ | 1 / 2 < s₁.re} \ {s₂}) := by
  have hsq := (contDiffOn_norm_ncs_sub_sq hs₂).mono
    (fun s₁ (h : s₁ ∈ {w : ℂ | 1 / 2 < w.re} \ {s₂}) ↦ h.1)
  refine (hsq.sqrt fun s₁ ⟨hs₁_re, hs₁_ne⟩ ↦ ?_).congr fun s₁ _ ↦
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [Set.mem_singleton_iff] at hs₁_ne
  exact pow_ne_zero 2
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mt (ncs_eq_iff hs₁_re hs₂).mp hs₁_ne)))

/-- Non-differentiable cusp of $s_1 \mapsto \||s_1\rangle - |s_2\rangle\|$ at $s_1 = s_2$. -/
theorem not_differentiableAt_norm_ncs_sub {s₂ : ℂ} (hs₂ : 1 / 2 < s₂.re) :
    ¬ DifferentiableAt ℝ (fun s₁ : ℂ ↦ ‖ncs s₁ - ncs s₂‖) s₂ := by
  intro hd; let γ : ℝ → ℂ := fun t ↦ s₂ + (t : ℂ) * Complex.I
  have hγ0 : γ 0 = s₂ := by simp [γ]
  have hγ_re : ∀ t : ℝ, 1 / 2 < (γ t).re := fun t ↦ by simpa [γ] using hs₂
  let φ : ℝ → ℝ := fun t ↦ ‖ncs (γ t) - ncs s₂‖
  have hd' : DifferentiableAt ℝ (fun s₁ : ℂ ↦ ‖ncs s₁ - ncs s₂‖) (γ 0) := by rw [hγ0]; exact hd
  have hφ_diff : DifferentiableAt ℝ φ 0 := hd'.comp 0 ((differentiableAt_const s₂).add
    ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).mul_const Complex.I))
  have hmin : IsLocalMin φ 0 := Eventually.of_forall fun t ↦ by simp [φ, hγ0]
  have hderiv0 : HasDerivAt φ 0 0 := by
    have hf := hφ_diff.hasDerivAt; rwa [hmin.hasDerivAt_eq_zero hf] at hf
  let c₀ : ℝ := Real.exp (-Real.primeZeta (2 * s₂.re) / 2)
  let f : ℝ → ℂ := fun t ↦ ncs (γ t) 2
  have hf_eq : f = fun t ↦ (c₀ : ℂ) * Complex.exp (Complex.log 2 * -γ t) := by
    ext t; dsimp [f]
    have hfw2 : factWeight 2 = 1 :=
      (show (2 : ℕ+) = Nat.Primes.toPNat ⟨2, Nat.prime_two⟩ from rfl) ▸
        factWeight_prime ⟨2, Nat.prime_two⟩
    rw [ncs_apply (hγ_re t) 2, show (γ t).re = s₂.re by simp [γ], hfw2, Complex.ofReal_one,
      div_one, PNat.val_ofNat, Nat.cast_ofNat, Complex.cpow_def_of_ne_zero two_ne_zero]
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.log 2 * -γ t)
      (Complex.log 2 * -(0 + (1 : ℂ) * Complex.I)) 0 :=
    (((hasDerivAt_const (0 : ℝ) s₂).add
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I)).neg).const_mul _
  have hf_der : HasDerivAt f ((c₀ : ℂ) * (Complex.exp (Complex.log 2 * -γ 0) *
      (Complex.log 2 * -(0 + (1 : ℂ) * Complex.I)))) 0 := by
    rw [hf_eq]; exact ((Complex.hasDerivAt_exp _).comp 0 hlin).const_mul (c₀ : ℂ)
  have hle_all : ∀ t : ℝ, ‖slope f 0 t‖ ≤ ‖slope φ 0 t‖ := fun t ↦ by
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show φ 0 = 0 by simp [φ, hγ0], sub_zero, Real.norm_of_nonneg (norm_nonneg _)]
    simpa [f, hγ0, φ] using lp.norm_apply_le_norm (by norm_num) (ncs (γ t) - ncs s₂) 2
  have hle_lim := le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hf_der).norm
    (by simpa using (hasDerivAt_iff_tendsto_slope.mp hderiv0).norm) (Eventually.of_forall hle_all)
  have hlog2 : Complex.log 2 ≠ 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hL_ne : (c₀ : ℂ) * (Complex.exp (Complex.log 2 * -γ 0) *
      (Complex.log 2 * -(0 + (1 : ℂ) * Complex.I))) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
      (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hlog2 (by simp [Complex.I_ne_zero])))
  linarith [norm_pos_iff.mpr hL_ne]

/-- Local Lipschitz bound $\||s_1\rangle - |s_2\rangle\| = O(|s_1 - s_2|)$ as $s_1 \to s_2$. -/
theorem isBigO_norm_ncs_sub {s₂ : ℂ} (hs₂ : 1 / 2 < s₂.re) :
    (fun s₁ : ℂ ↦ ‖ncs s₁ - ncs s₂‖) =O[𝓝 s₂] (fun s₁ : ℂ ↦ ‖s₁ - s₂‖) := by
  let U : Set ℂ := {s₁ : ℂ | 1 / 2 < s₁.re}
  let g : ℂ → ℝ := fun s₁ ↦ ‖ncs s₁ - ncs s₂‖ ^ 2
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_norm_ncs_sub_sq hs₂
  have hg_min : IsLocalMin g s₂ := Eventually.of_forall fun s₁ ↦ by simp [g]
  have hfderiv0 : fderiv ℝ g s₂ = 0 := hg_min.fderiv_eq_zero
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) s₂ :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen hU_open).mp hg_smooth).2.contDiffAt
      (hU_open.mem_nhds hs₂)).differentiableAt (by simp)
  obtain ⟨C, hC_pos, hC_ev⟩ :=
    (show (fun z : ℂ ↦ fderiv ℝ g z) =O[𝓝 s₂] (fun z : ℂ ↦ z - s₂) by
      simpa [hfderiv0] using hfderiv_diff.isBigO_sub).exists_pos
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.eventually_and.mpr ⟨hU_open.mem_nhds hs₂, Asymptotics.isBigOWith_iff.mp hC_ev⟩)
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt C, Metric.eventually_nhds_iff_ball.mpr ⟨r, hr_pos, fun s₁ hs₁ ↦ ?_⟩⟩
  let B : Set ℂ := Metric.closedBall s₂ ‖s₁ - s₂‖
  have hB_in : B ⊆ Metric.ball s₂ r :=
    Metric.closedBall_subset_ball (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs₁)
  have hB_diff : ∀ z ∈ B, DifferentiableAt ℝ g z := fun z hz ↦
    (hg_smooth.contDiffAt (hU_open.mem_nhds (hr_bound z (hB_in hz)).1)).differentiableAt (by simp)
  have hB_fderiv : ∀ z ∈ B, ‖fderiv ℝ g z‖ ≤ C * ‖s₁ - s₂‖ := fun z hz ↦
    (hr_bound z (hB_in hz)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz) hC_pos.le)
  have hmvt : ‖g s₁ - g s₂‖ ≤ (C * ‖s₁ - s₂‖) * ‖s₁ - s₂‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hB_diff hB_fderiv
      (convex_closedBall s₂ ‖s₁ - s₂‖) (Metric.mem_closedBall_self (norm_nonneg _))
      (by simp [B, dist_eq_norm])
  have hg_le : ‖ncs s₁ - ncs s₂‖ ^ 2 ≤ C * ‖s₁ - s₂‖ ^ 2 := by
    rw [show g s₂ = 0 by simp [g], sub_zero, Real.norm_of_nonneg (sq_nonneg _)] at hmvt; nlinarith
  have hsqrt := Real.sqrt_le_sqrt hg_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_pos.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsqrt

end Papers.arxiv_2412_05991

end
