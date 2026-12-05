module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2406_17505.DiscreteTraceFormulas
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import Papers.arxiv_2406_17505.PrimeCircuits
public import Papers.arxiv_2406_17505.PrimeHyperbolicBijection
public import Papers.arxiv_2406_17505.TreeHarmonicAnalysis
public import Papers.arxiv_2406_17505.TreeQuotients
public import TauCeti.Combinatorics.Graph.Serre.Line
public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.GroupTheory.GTree.Line

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2406_17505.FunctionalCalculus

/-!
# Terras–Wallace Trace Formula and Consistency with the Prime-Circuit Trace Formula

This module formalizes **Theorem 5.4** (`Theorem \ref{terrastrace}`, `\eqref{eq:TerrasWallace}`,
`main.tex:742-802`) of Gong, Li, and Liu (*Discrete trace formulas and holomorphic functional
calculus for the adjacency matrix of regular graphs*, `arXiv:2406.17505v3`) and its consistency
with **Theorem 5.3** via **Theorem 5.5**, under standard Lean axioms:

- Spectral parameter existence (`exists_joukowsky_eq`, `exists_cpow_add_cpow_eq`).
- Consistency bridge (`terrasWallace_consistent_with_theorem53`) identifying term-for-term the
  spectral sum, Kesten–McKay bulk term, and prime-circuit sum of Theorem 5.3 with Theorem 5.4.
- **Theorem 5.4** in Joukowsky parameter $z_i$ (`sum_sphericalTransform_eq_terrasWallace`),
  complex parameter $s_i$ (`sum_sphericalTransform_cpow_eq_terrasWallace`), and radial vertex
  function `f : T.V → ℝ` (`sum_sphericalTransform_radial_eq_terrasWallace`) forms.
- Joint non-vacuity sanity check (`threeLineGTree_quotient_nonvacuous`) on the finite $2$-regular
  quotient $C_3 = 3\mathbb{Z} \backslash \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Polynomial Set TauCeti TauCeti.SerreGraph
open PaperLib PaperLib.Polynomial
open scoped BigOperators

section TerrasWallace

/-- Every $w \in \mathbb{C}$ lies in the image of $\mathbb{C}^{\times}$ under the Joukowsky
map $z \mapsto z + z^{-1}$. -/
theorem exists_joukowsky_eq (w : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = w := by
  rcases Complex.isSquare (w ^ 2 - 4) with ⟨d, hd⟩
  have hprod : (w + d) * (w - d) = 4 := by
    calc (w + d) * (w - d) = w ^ 2 - d * d := by ring
      _ = w ^ 2 - (w ^ 2 - 4) := by rw [← hd]
      _ = 4 := by ring
  have hne : w + d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod
  let z : ℂ := (w + d) / 2
  have hz0 : z ≠ 0 := div_ne_zero hne two_ne_zero
  have hzinv : z⁻¹ = (w - d) / 2 := inv_eq_of_mul_eq_one_right (by
    dsimp [z]; rw [div_mul_div_comm, hprod]; norm_num)
  refine ⟨z, hz0, ?_⟩
  dsimp [z] at *; rw [hzinv]; ring

/-- For every $q \ge 2$ and $w \in \mathbb{C}$, the equation $q^s + q^{1 - s} = w$ has a
solution $s \in \mathbb{C}$, confirming joint non-vacuity of the spectral parameter hypothesis in
Theorem 5.4 (`main.tex:751`). -/
theorem exists_cpow_add_cpow_eq {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    ∃ s : ℂ, (q : ℂ) ^ s + (q : ℂ) ^ (1 - s) = w := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨z, hz0, hzw⟩ := exists_joukowsky_eq ((q : ℂ) ^ (-(1 / 2 : ℂ)) * w)
  have hlog_ne : Complex.log (q : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [← Complex.ofReal_natCast, Complex.log_ofReal_re, Complex.zero_re] at hre
    have hgt : (0 : ℝ) < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
    linarith
  let s : ℂ := Complex.log z / Complex.log (q : ℂ) + 1 / 2
  refine ⟨s, ?_⟩
  have hpow : (q : ℂ) ^ (s - 1 / 2) = z := by
    dsimp [s]
    rw [add_sub_cancel_right, Complex.cpow_def_of_ne_zero hqC,
      mul_div_cancel₀ _ hlog_ne, Complex.exp_log hz0]
  have hs_mul : (q : ℂ) ^ (-(1 / 2 : ℂ)) * ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)) =
      z + z⁻¹ := by
    rw [mul_add, ← Complex.cpow_add _ _ hqC, ← Complex.cpow_add _ _ hqC,
      show -(1 / 2 : ℂ) + s = s - 1 / 2 by ring,
      show -(1 / 2 : ℂ) + (1 - s) = -(s - 1 / 2) by ring, Complex.cpow_neg, hpow]
  rw [hzw] at hs_mul
  have hhalf_ne : (q : ℂ) ^ (-(1 / 2 : ℂ)) ≠ 0 :=
    (Complex.cpow_def_of_ne_zero hqC _).symm ▸ Complex.exp_ne_zero _
  exact mul_left_cancel₀ hhalf_ne hs_mul

private lemma cpow_sub_half_add_inv {q : ℕ} (hq : 1 ≤ q) (s : ℂ) :
    let z := (q : ℂ) ^ (s - 1 / 2)
    z ≠ 0 ∧ z + z⁻¹ = (q : ℂ) ^ (-(1 / 2 : ℂ)) * ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨(Complex.cpow_def_of_ne_zero hqC _).symm ▸ Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.cpow_neg, mul_add, ← Complex.cpow_add _ _ hqC, ← Complex.cpow_add _ _ hqC]
  congr 2 <;> ring

private lemma rpow_half_lt_add_two (q : ℕ) : (q : ℝ) ^ (1 / 2 : ℝ) < (q : ℝ) + 2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · norm_num
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    have hle : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith

private lemma primeTerm_eq_horocycle_of_poly {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} {f : ℕ → ℂ}
    (hN : ∀ m ≥ N, f m = 0) :
    let h : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range N,
      horocycleTransform q f k * (q : ℂ) ^ ((k : ℂ) / 2) * (Polynomial.vietaLucas ℂ k).eval w
    ∑' γ : PrimeCircuitClass (gTreeQuotient T), ∑' n : ℕ,
        (classLength γ : ℂ) *
          ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
            h (2 * Complex.cos (θ : ℂ)) *
              Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ)) *
          (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) =
      ∑' ρ : PrimeHyperbolicClass G T, (hyperbolicClassLength ρ : ℂ) *
        ∑' k : ℕ, horocycleTransform q f (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ) := by
  intro h
  have hh_diff : DifferentiableOn ℂ h (joukowskyEllipse ((q : ℝ) + 2)) := by
    have hdiff : Differentiable ℂ h := by fun_prop
    exact hdiff.differentiableOn
  have hq2 : (1 : ℝ) < (q : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    linarith
  have hcos : ∀ (m : ℕ),
      ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        h (2 * Complex.cos (θ : ℂ)) * Complex.cos ((m : ℂ) * θ)) *
        (q : ℂ) ^ (-(m : ℂ) / 2) = horocycleTransform q f (m : ℤ) := fun m ↦ by
    rw [← chebyshevContourCoeff_one_eq_cos_integral hq2 hh_diff m]
    exact (chebyshevContourCoeff_eq_sphericalTransform_poly hq hN m).1.symm
  rw [← (primeHyperbolicClassEquivPrimeCircuitClass hfree).tsum_eq]
  refine tsum_congr fun ρ ↦ ?_
  rw [classLength_primeHyperbolicClassEquivPrimeCircuitClass, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_assoc, hcos ((k + 1) * hyperbolicClassLength ρ)]

/-- **Theorem 5.4 ↔ Theorem 5.3 consistency (`thm:relation`, `main.tex:768-802`)**: for any
finitely supported radial data `f` and its associated Chebyshev–Vieta–Lucas polynomial
$h(w) = \sum_{k=0}^{N-1} \mathrm{H}f(k)\,q^{k/2}\,Y_k(w)$, the eigenvalue sum, Kesten–McKay bulk
integral, and prime-circuit sum in Theorem 5.3 match term-for-term the spherical-transform sum,
$f(0)|X|$, and prime-hyperbolic horocycle sum in Theorem 5.4. -/
theorem terrasWallace_consistent_with_theorem53 {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {q : ℕ} (hq : 1 ≤ q)
    [Fintype (gTreeQuotient T).V] [DecidableEq (gTreeQuotient T).V]
    {N : ℕ} {f : ℕ → ℂ} (hN : ∀ m ≥ N, f m = 0)
    (z : (gTreeQuotient T).V → ℂ) (hz0 : ∀ i, z i ≠ 0)
    (hz : ∀ i, z i + (z i)⁻¹ =
      (q : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((isHermitian_adjMatrix (gTreeQuotient T)).eigenvalues i : ℂ)) :
    let h : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range N,
      horocycleTransform q f k * (q : ℂ) ^ ((k : ℂ) / 2) * (Polynomial.vietaLucas ℂ k).eval w
    (∑ k : (gTreeQuotient T).V,
        h ((q : ℂ) ^ (-(1 / 2 : ℂ)) *
          ((isHermitian_adjMatrix (gTreeQuotient T)).eigenvalues k : ℂ)) =
      ∑ i : (gTreeQuotient T).V, sphericalTransform q f (z i)) ∧
    ((Fintype.card (gTreeQuotient T).V : ℂ) * (∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ)) =
      f 0 * (Fintype.card (gTreeQuotient T).V : ℂ)) ∧
    (∑' γ : PrimeCircuitClass (gTreeQuotient T), ∑' n : ℕ,
        (classLength γ : ℂ) *
          ((Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
            h (2 * Complex.cos (θ : ℂ)) *
              Complex.cos ((((n + 1) * classLength γ : ℕ) : ℂ) * θ)) *
          (q : ℂ) ^ (-(((n + 1) * classLength γ : ℕ) : ℂ) / 2) =
      ∑' ρ : PrimeHyperbolicClass G T, (hyperbolicClassLength ρ : ℂ) *
        ∑' k : ℕ, horocycleTransform q f (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ)) := by
  intro h
  refine ⟨Finset.sum_congr rfl fun i _ ↦ ?_, ?_, primeTerm_eq_horocycle_of_poly hfree hq hN⟩
  · rw [← hz i]
    dsimp only [h]
    rw [← sphericalTransform_eq_sum_vietaLucas q hN (hz0 i)]
  · have hq2 : (1 : ℝ) < (q : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; linarith
    have hh_diff : DifferentiableOn ℂ h (joukowskyEllipse ((q : ℝ) + 2)) :=
      (by fun_prop : Differentiable ℂ h).differentiableOn
    have h0 : ∫ x : ℝ, h x ∂kestenMcKayMeasure (q : ℝ) = f 0 := by
      rw [← chebyshevContourCoeff_zero_eq_integral_kestenMcKayMeasure hq hq2 hh_diff]
      have hspec := (chebyshevContourCoeff_eq_sphericalTransform_poly hq hN 0).2
      simp only [Nat.cast_zero, neg_zero, zero_div, Complex.cpow_zero, mul_one] at hspec
      exact hspec.symm
    rw [h0, mul_comm]

/-- **Theorem 5.4 (Terras–Wallace trace formula, `Theorem \ref{terrastrace}`,
`\eqref{eq:TerrasWallace}`, Joukowsky parameter form)**: for a finite free quotient
$X = G \backslash T$ of a $(q+1)$-regular tree ($q \ge 1$) and finitely supported radial data
`f : ℕ → ℂ`, with $z_i \neq 0$ satisfying $z_i + z_i^{-1} = q^{-1/2}\lambda_i$,
$$\sum_{i=1}^{|X|} \widehat{f}(z_i) =
  f(0)|X| + \sum_{\{\rho\} \in \mathcal{P}_G} v(\rho) \sum_{k \ge 1} \mathrm{H}f(k v(\rho)).$$ -/
theorem sum_sphericalTransform_eq_terrasWallace {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {q : ℕ} (hq : 1 ≤ q)
    (hReg : IsRegular T.toSerreGraph (q + 1))
    [Fintype (gTreeQuotient T).V] [DecidableEq (gTreeQuotient T).V]
    {f : ℕ → ℂ} (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0)
    (z : (gTreeQuotient T).V → ℂ) (hz0 : ∀ i, z i ≠ 0)
    (hz : ∀ i, z i + (z i)⁻¹ =
      (q : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((isHermitian_adjMatrix (gTreeQuotient T)).eigenvalues i : ℂ)) :
    ∑ i : (gTreeQuotient T).V, sphericalTransform q f (z i) =
      f 0 * (Fintype.card (gTreeQuotient T).V : ℂ) +
        ∑' ρ : PrimeHyperbolicClass G T, (hyperbolicClassLength ρ : ℂ) *
          ∑' k : ℕ, horocycleTransform q f (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ) := by
  obtain ⟨N, hN⟩ := hfin
  let h : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range N,
    horocycleTransform q f k * (q : ℂ) ^ ((k : ℂ) / 2) * (Polynomial.vietaLucas ℂ k).eval w
  have hh_diff : DifferentiableOn ℂ h (joukowskyEllipse ((q : ℝ) + 2)) :=
    (by fun_prop : Differentiable ℂ h).differentiableOn
  have hqReg := isRegular_gTreeQuotient hfree hReg
  have h53 := sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass hqReg hq
    (rpow_half_lt_add_two q) hh_diff
  obtain ⟨hspec, hbulk, hprime⟩ := terrasWallace_consistent_with_theorem53 hfree hq hN z hz0 hz
  rw [← hspec, h53, hbulk, hprime]

/-- **Theorem 5.4 (Terras–Wallace trace formula, `Theorem \ref{terrastrace}`,
`\eqref{eq:TerrasWallace}`, complex $s_i$ form)**: with $q^{s_i} + q^{1 - s_i} = \lambda_i$,
$$\sum_{i=1}^{|X|} \widehat{f}(q^{s_i - 1/2}) =
  f(0)|X| + \sum_{\{\rho\} \in \mathcal{P}_G} v(\rho) \sum_{k \ge 1} \mathrm{H}f(k v(\rho)).$$ -/
theorem sum_sphericalTransform_cpow_eq_terrasWallace {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {q : ℕ} (hq : 1 ≤ q)
    (hReg : IsRegular T.toSerreGraph (q + 1))
    [Fintype (gTreeQuotient T).V] [DecidableEq (gTreeQuotient T).V]
    {f : ℕ → ℂ} (hfin : ∃ N : ℕ, ∀ m ≥ N, f m = 0)
    (s : (gTreeQuotient T).V → ℂ)
    (hs : ∀ i, (q : ℂ) ^ (s i) + (q : ℂ) ^ (1 - s i) =
      ((isHermitian_adjMatrix (gTreeQuotient T)).eigenvalues i : ℂ)) :
    ∑ i : (gTreeQuotient T).V, sphericalTransform q f ((q : ℂ) ^ (s i - 1 / 2)) =
      f 0 * (Fintype.card (gTreeQuotient T).V : ℂ) +
        ∑' ρ : PrimeHyperbolicClass G T, (hyperbolicClassLength ρ : ℂ) *
          ∑' k : ℕ, horocycleTransform q f (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ) :=
  sum_sphericalTransform_eq_terrasWallace hfree hq hReg hfin
    (fun i ↦ (q : ℂ) ^ (s i - 1 / 2))
    (fun i ↦ (cpow_sub_half_add_inv hq (s i)).1)
    (fun i ↦ (cpow_sub_half_add_inv hq (s i)).2.trans (congrArg _ (hs i)))

/-- Canonical radial profile on $\mathbb{N}$ of a rotation-invariant function `f : T.V → ℝ` on
a `(q + 1)`-regular `GTree` (`1 ≤ q`) about root `o`. -/
noncomputable def treeRadialProfile {G : Type*} [Group G] (T : GTree G) {q : ℕ}
    (hReg : IsRegular T.toSerreGraph (q + 1)) (hq : 1 ≤ q) (o : T.V) (f : T.V → ℝ)
    (n : ℕ) : ℂ :=
  ((f (nonempty_sphere_of_isTree T.isTree hReg hq o n).some : ℝ) : ℂ)

private lemma treeRadialProfile_eq {G : Type*} [Group G] (T : GTree G) {q : ℕ}
    (hReg : IsRegular T.toSerreGraph (q + 1)) (hq : 1 ≤ q) (o : T.V) {f : T.V → ℝ}
    (hf_rad : ∀ u v : T.V, T.dist o u = T.dist o v → f u = f v) (u : T.V) :
    treeRadialProfile T hReg hq o f (T.dist o u) = (f u : ℂ) := by
  dsimp [treeRadialProfile]
  congr 1
  exact hf_rad _ u ((nonempty_sphere_of_isTree T.isTree hReg hq o (T.dist o u)).some_mem)

/-- **Theorem 5.4 (Terras–Wallace trace formula, `Theorem \ref{terrastrace}`, radial vertex
function form)**: for a finitely supported, rotation-invariant function $f : T.V \to \mathbb{R}$
about root $o \in T.V$,
$$\sum_{i=1}^{|X|} \widehat{f}(q^{s_i - 1/2}) =
  f(o)|X| + \sum_{\{\rho\} \in \mathcal{P}_G} v(\rho) \sum_{k \ge 1} \mathrm{H}f(k v(\rho)).$$ -/
theorem sum_sphericalTransform_radial_eq_terrasWallace {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {q : ℕ} (hq : 1 ≤ q)
    (hReg : IsRegular T.toSerreGraph (q + 1))
    [Fintype (gTreeQuotient T).V] [DecidableEq (gTreeQuotient T).V]
    (o : T.V) {f : T.V → ℝ} (hf_supp : (Function.support f).Finite)
    (hf_rad : ∀ u v : T.V, T.dist o u = T.dist o v → f u = f v)
    (s : (gTreeQuotient T).V → ℂ)
    (hs : ∀ i, (q : ℂ) ^ (s i) + (q : ℂ) ^ (1 - s i) =
      ((isHermitian_adjMatrix (gTreeQuotient T)).eigenvalues i : ℂ)) :
    let f₀ := treeRadialProfile T hReg hq o f
    ∑ i : (gTreeQuotient T).V, sphericalTransform q f₀ ((q : ℂ) ^ (s i - 1 / 2)) =
      (f o : ℂ) * (Fintype.card (gTreeQuotient T).V : ℂ) +
        ∑' ρ : PrimeHyperbolicClass G T, (hyperbolicClassLength ρ : ℂ) *
          ∑' k : ℕ, horocycleTransform q f₀ (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ) := by
  intro f₀
  let N : ℕ := hf_supp.toFinset.sup (fun v ↦ T.dist o v) + 1
  have hfin : ∃ N₀ : ℕ, ∀ m ≥ N₀, f₀ m = 0 := by
    refine ⟨N, fun m hm ↦ ?_⟩
    dsimp [f₀, treeRadialProfile]
    set w := (nonempty_sphere_of_isTree T.isTree hReg hq o m).some
    have hw_mem : w ∈ sphere T.toSerreGraph o m :=
      (nonempty_sphere_of_isTree T.isTree hReg hq o m).some_mem
    have hnot : w ∉ Function.support f := by
      intro hmem
      have hle := Finset.le_sup (f := fun v ↦ T.dist o v) (hf_supp.mem_toFinset.mpr hmem)
      rw [mem_sphere_iff.mp hw_mem] at hle
      omega
    rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]
  have hf0 : f₀ 0 = (f o : ℂ) := by
    have h0 := treeRadialProfile_eq T hReg hq o hf_rad o
    rwa [T.toSerreGraph.dist_self o] at h0
  simpa only [hf0] using sum_sphericalTransform_cpow_eq_terrasWallace hfree hq hReg hfin s hs

end TerrasWallace

section FiniteQuotientSanityCheck

/-- Subgroup action of $\mathbb{Z}$ on `TauCeti.GTree.line` by shifts of $3k$, yielding a finite
$2$-regular tree quotient isomorphic to the $3$-cycle $C_3$. -/
@[expose] def threeLineGTree : GTree.{0, 0} (Multiplicative ℤ) where
  toSerreGraph := TauCeti.SerreGraph.line
  isTree := TauCeti.SerreGraph.line_isTree
  action :=
    { toFun := fun g ↦ TauCeti.SerreGraph.lineShift (g ^ (3 : ℤ))
      map_one' := by simp
      map_mul' := fun g h ↦ by rw [mul_zpow, map_mul] }
  action_smul_ne_rev := fun g e ↦ TauCeti.GTree.line.action_smul_ne_rev (g ^ (3 : ℤ)) e

private def threeLineVertexToInt (v : threeLineGTree.V) : ℤ :=
  lineVertexEquiv v

private noncomputable def threeLineIntToVertex (z : ℤ) : threeLineGTree.V :=
  lineVertexEquiv.symm z

private lemma threeLineVertexToInt_injective : Function.Injective threeLineVertexToInt :=
  lineVertexEquiv.injective

private lemma threeLineVertexToInt_intToVertex (z : ℤ) :
    threeLineVertexToInt (threeLineIntToVertex z) = z :=
  lineVertexEquiv.apply_symm_apply z

private lemma threeLineGTree_lineVertexEquiv_smul (g : Multiplicative ℤ) (v : threeLineGTree.V) :
    threeLineVertexToInt (g • v) = 3 * g.toAdd + threeLineVertexToInt v := by
  let v' : TauCeti.SerreGraph.line.V := v
  have h : (g • v : threeLineGTree.V) = TauCeti.SerreGraph.lineShift (g ^ (3 : ℤ)) • v' := rfl
  change lineVertexEquiv (g • v) = 3 * g.toAdd + lineVertexEquiv v'
  rw [h, TauCeti.SerreGraph.lineVertexEquiv_lineShift_smul, toAdd_zpow, zsmul_eq_mul]
  dsimp only [v']
  norm_cast

/-- `threeLineGTree` has a free vertex action. -/
theorem isFreeVertexAction_threeLineGTree : IsFreeVertexAction threeLineGTree := by
  intro g v hv
  have h := congrArg threeLineVertexToInt hv
  rw [threeLineGTree_lineVertexEquiv_smul] at h
  exact toAdd_eq_zero.mp (by omega)

/-- `threeLineGTree.toSerreGraph` (= `TauCeti.SerreGraph.line`) is `(1 + 1)`-regular. -/
theorem isRegular_threeLineGTree : IsRegular threeLineGTree.toSerreGraph (1 + 1) := by
  intro v
  let z : ℤ := threeLineVertexToInt v
  let e₁ : threeLineGTree.E := ((z, true) : ℤ × Bool)
  let e₂ : threeLineGTree.E := ((z - 1, false) : ℤ × Bool)
  have hv : outDarts threeLineGTree.toSerreGraph v = ({e₁, e₂} : Set threeLineGTree.E) := by
    ext e
    rw [mem_outDarts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    let p : ℤ × Bool := e
    have h1 : threeLineVertexToInt (threeLineGTree.toSerreGraph.src e) =
        if p.2 then p.1 else p.1 + 1 :=
      lineVertexEquiv_src p
    have hsrc : threeLineGTree.toSerreGraph.src e = v ↔
        (if p.2 then p.1 else p.1 + 1) = z := by
      rw [← h1]
      exact threeLineVertexToInt_injective.eq_iff.symm
    have he12 : (e = e₁ ∨ e = e₂) ↔ (p = (z, true) ∨ p = (z - 1, false)) := Iff.rfl
    rw [hsrc, he12]
    rcases p with ⟨a, b⟩
    cases b <;> simp [Prod.ext_iff]; omega
  rw [hv]
  refine ⟨(Set.finite_singleton _).insert _, Set.ncard_pair fun h ↦ ?_⟩
  have h2 : (true : Bool) = false := congrArg (fun (x : ℤ × Bool) ↦ x.2) h
  simp at h2

/-- Explicit bijection `(gTreeQuotient threeLineGTree).V ≃ ZMod 3`. -/
noncomputable def threeLineQuotientEquivZMod3 :
    (gTreeQuotient threeLineGTree).V ≃ ZMod 3 where
  toFun :=
    @Quotient.lift threeLineGTree.V (ZMod 3)
      (MulAction.orbitRel (Multiplicative ℤ) threeLineGTree.V)
      (fun v ↦ (threeLineVertexToInt v : ZMod 3))
      (fun v₁ v₂ ⟨g, hg⟩ ↦ by
        dsimp only at hg ⊢
        rw [ZMod.intCast_eq_intCast_iff, ← hg, threeLineGTree_lineVertexEquiv_smul]
        exact Int.modEq_iff_dvd.mpr ⟨-g.toAdd, by ring⟩)
  invFun a := (gTreeQuotientHom threeLineGTree).mapV (threeLineIntToVertex (a.val : ℤ))
  left_inv v := by
    obtain ⟨x, rfl⟩ := quotientHom_mapV_surjective threeLineGTree v
    dsimp only
    let instA := gTree_isGraphAction threeLineGTree
    let instN := gTree_hasNoInversions threeLineGTree
    have hmap : (gTreeQuotientHom threeLineGTree).mapV x =
        @Quotient.mk threeLineGTree.V (MulAction.orbitRel (Multiplicative ℤ) threeLineGTree.V) x :=
      @SerreGraph.quotientHom_mapV_def threeLineGTree.toSerreGraph (Multiplicative ℤ) _ _ _
        instA instN x
    rw [hmap, Quotient.lift_mk, ← hmap, quotientHom_mapV_eq_iff]
    have hz : ((threeLineVertexToInt x : ZMod 3).val : ℤ) ≡
        threeLineVertexToInt x [ZMOD ((3 : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz
    refine ⟨Multiplicative.ofAdd k, threeLineVertexToInt_injective ?_⟩
    rw [threeLineGTree_lineVertexEquiv_smul, toAdd_ofAdd, threeLineVertexToInt_intToVertex]
    omega
  right_inv a := by
    dsimp only
    let instA := gTree_isGraphAction threeLineGTree
    let instN := gTree_hasNoInversions threeLineGTree
    have hmap : (gTreeQuotientHom threeLineGTree).mapV (threeLineIntToVertex (a.val : ℤ)) =
        @Quotient.mk threeLineGTree.V (MulAction.orbitRel (Multiplicative ℤ) threeLineGTree.V)
          (threeLineIntToVertex (a.val : ℤ)) :=
      @SerreGraph.quotientHom_mapV_def threeLineGTree.toSerreGraph (Multiplicative ℤ) _ _ _
        instA instN _
    rw [hmap, Quotient.lift_mk, threeLineVertexToInt_intToVertex]
    simp

/-- Non-vacuous joint verification of regularity descent, primitive hyperbolic length
$v(\rho) = 3$, cardinality $3$, and Theorem 5.4 on the finite quotient
$C_3 = 3\mathbb{Z} \backslash \mathbb{Z}$. -/
theorem threeLineGTree_quotient_nonvacuous :
    let X := gTreeQuotient threeLineGTree
    let instF : Fintype X.V := Fintype.ofEquiv (ZMod 3) threeLineQuotientEquivZMod3.symm
    let instD : DecidableEq X.V := Classical.decEq X.V
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    IsRegular X (1 + 1) ∧
      @Fintype.card X.V instF = 3 ∧
      ∃ (hg : IsPrimitiveHyperbolic threeLineGTree g),
        hyperbolicClassLength (Quotient.mk (hyperbolicConjSetoid _ threeLineGTree) ⟨g, hg⟩) = 3 ∧
        ∃ (z : X.V → ℂ), (∀ i, z i ≠ 0) ∧
          (∀ i, z i + (z i)⁻¹ = ((1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((@Matrix.IsHermitian.eigenvalues _ _ _ instF _ instD
              (isHermitian_adjMatrix X) i : ℝ) : ℂ)) ∧
          ∀ (f : ℕ → ℂ), (∃ N : ℕ, ∀ m ≥ N, f m = 0) →
            ∑ i : X.V, sphericalTransform 1 f (z i) =
              f 0 * (@Fintype.card X.V instF : ℂ) +
                ∑' ρ : PrimeHyperbolicClass (Multiplicative ℤ) threeLineGTree,
                  (hyperbolicClassLength ρ : ℂ) *
                    ∑' k : ℕ, horocycleTransform 1 f
                      (((k + 1) * hyperbolicClassLength ρ : ℕ) : ℤ) := by
  intro X instF instD g
  have hreg_X : IsRegular X (1 + 1) :=
    isRegular_gTreeQuotient isFreeVertexAction_threeLineGTree isRegular_threeLineGTree
  have hcard : @Fintype.card X.V instF = 3 := by
    rw [@Fintype.card_congr X.V (ZMod 3) instF _ threeLineQuotientEquivZMod3]
    exact ZMod.card 3
  have hg_hyp : threeLineGTree.IsHyperbolic g :=
    isHyperbolic_of_ne_one isFreeVertexAction_threeLineGTree (by decide)
  have hg_prim : IsPrimitiveHyperbolic threeLineGTree g := by
    refine ⟨hg_hyp, fun h k hk heq ↦ ?_⟩
    have hadd := congrArg Multiplicative.toAdd heq
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hadd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hadd with ⟨hk1, _⟩ | ⟨hk1, _⟩ <;> omega
  have hlen3 : threeLineGTree.translationLength g = 3 := by
    obtain ⟨v, hv⟩ := threeLineGTree.exists_dist_eq_translationLength g
    let v' : TauCeti.GTree.line.V := v
    have hsmul : (g • v : threeLineGTree.V) = ((g ^ (3 : ℤ)) • v' : TauCeti.GTree.line.V) := by
      apply threeLineVertexToInt_injective
      have h1 : threeLineVertexToInt (g • v) = 3 * g.toAdd + threeLineVertexToInt v :=
        threeLineGTree_lineVertexEquiv_smul g v
      have h2 : lineVertexEquiv ((g ^ (3 : ℤ)) • v') =
          (g ^ (3 : ℤ)).toAdd + lineVertexEquiv v' :=
        TauCeti.GTree.lineVertexEquiv_line_smul (g ^ (3 : ℤ)) v'
      rw [h1]
      change _ = lineVertexEquiv ((g ^ (3 : ℤ)) • v')
      rw [h2, toAdd_zpow, zsmul_eq_mul]
      rfl
    have hdist : threeLineGTree.dist v (g • v) =
        TauCeti.GTree.line.dist v' ((g ^ (3 : ℤ)) • v') := by
      change TauCeti.SerreGraph.dist TauCeti.SerreGraph.line v' (g • v) =
        TauCeti.SerreGraph.dist TauCeti.SerreGraph.line v' ((g ^ (3 : ℤ)) • v')
      exact congrArg (TauCeti.SerreGraph.dist TauCeti.SerreGraph.line v') hsmul
    rw [← hv, hdist, TauCeti.GTree.line_dist_smul]
    simp [g]
  have hz_all : ∀ i : X.V, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ z₀ + z₀⁻¹ = ((1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((@Matrix.IsHermitian.eigenvalues _ _ _ instF _ instD
        (isHermitian_adjMatrix X) i : ℝ) : ℂ) :=
    fun i ↦ exists_joukowsky_eq _
  choose z hz0 hz using hz_all
  refine ⟨hreg_X, hcard, hg_prim, hlen3, z, hz0, hz, fun f hfin ↦ ?_⟩
  exact @sum_sphericalTransform_eq_terrasWallace (Multiplicative ℤ) _ threeLineGTree
    isFreeVertexAction_threeLineGTree 1 le_rfl isRegular_threeLineGTree instF instD f hfin z hz0 hz

end FiniteQuotientSanityCheck

end Papers.arxiv_2406_17505
