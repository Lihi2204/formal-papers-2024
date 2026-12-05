module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Papers.arxiv_2401_06314.SymbolicConjugacy
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

import TauCeti.NumberTheory.LocalField.Padic

/-!
# Empty Fatou Set of $p$-Adic Rational Maps

This module defines the spherical Fatou and Julia sets (`fatouSetNormed`, `juliaSetNormed`,
`fatouSet`, `juliaSet`) of rational maps on $\mathbb{P}^1(K)$ and proves the main dynamical results
of `main.tex` (`arXiv:2401.06314`):

1. **Fatou and Julia sets**: For any ultrametric normed field $L$ (and via `spectralNormedField` on
   any finite algebraic extension $K / \mathbb{Q}_p$), $\mathcal{F}(\phi)$ consists of all points
   $z_0 \in \mathbb{P}^1(L)$ having a spherical neighborhood $U \in \mathcal{N}(z_0)$ on which the
   iterate family $\{(\phi.\mathrm{evalP1}\ L)^{[k]}\}_{k \ge 0}$ is equicontinuous
   (`EquicontinuousOn`) with respect to `P1.sphericalMetricSpace L`, and
   $\mathcal{J}(\phi) = \mathbb{P}^1(L) \setminus \mathcal{F}(\phi)$.
2. **Empty Fatou set over finite extensions $K / \mathbb{Q}_p$**: Combining the symbolic shift
   conjugacy $(\mathcal{O}_K, \phi) \simeq_t (\kappa_K^{\mathbb{N}}, \sigma)$ from
   `SymbolicConjugacy` with the attraction $\phi(\mathbb{P}^1(K) \setminus \mathcal{O}_K) \subseteq
   \mathfrak{m}_K$, `main_thm_empty_fatouSet` and `main_thm_empty_fatouSet_of_padicAbs_eq` prove
   $\mathcal{F}(\phi) = \emptyset$ and $\mathcal{J}(\phi) = \mathbb{P}^1(K)$ for every finite
   extension $K / \mathbb{Q}_p$, uniformizer $\pi$ ($|\pi|_p = p^{-1/e}$), and integers
   $m > n \ge 1$.
3. **Specialization to $\mathbb{Q}_p$ and concrete witnesses**: `main_thm_Qp` specializes to
   $\phi(z) = (z^p - z)/(p + z^{p^m} - z^{p^n}) \in \mathbb{Q}_p(z)$ under Mathlib's global norm on
   $\mathbb{Q}_p$, and `main_thm_Q2_m2_n1`, `main_thm_dyadicSqrtTwo_m2_n1`, and
   `main_thm_unramifiedQuadratic_m2_n1` instantiate the theorem on $\mathbb{Q}_2$ ($e = 1, f = 1$),
   $\mathbb{Q}_2(\sqrt{2})$ ($e = 2, f = 1$), and $\mathbb{Q}_2(\zeta_3)$ ($e = 1, f = 2$).

## Main declarations

- `Papers.arxiv_2401_06314.fatouSetNormed`, `Papers.arxiv_2401_06314.juliaSetNormed`,
  `Papers.arxiv_2401_06314.fatouSet`, `Papers.arxiv_2401_06314.juliaSet`,
  `Papers.arxiv_2401_06314.fatouSetNormed_X_pow`,
  `Papers.arxiv_2401_06314.juliaSetNormed_X_pow`: spherical Fatou and Julia sets on
  $\mathbb{P}^1(L)$ and $\mathbb{P}^1(K)$, plus the positive good-reduction benchmark
  $\mathcal{F}(z^d) = \mathbb{P}^1(L)$, $\mathcal{J}(z^d) = \emptyset$ ($d \ge 1$).
- `Papers.arxiv_2401_06314.not_equicontinuousAt_targetRatFunc_of_mem_integerRing`,
  `Papers.arxiv_2401_06314.not_equicontinuousAt_targetRatFunc`: failure of spherical
  equicontinuity on $\mathcal{O}_K$ and everywhere on $\mathbb{P}^1(K)$.
- `Papers.arxiv_2401_06314.main_thm_empty_fatouSet`,
  `Papers.arxiv_2401_06314.main_thm_juliaSet_eq_univ`,
  `Papers.arxiv_2401_06314.main_thm_empty_fatouSet_of_padicAbs_eq`,
  `Papers.arxiv_2401_06314.main_thm_juliaSet_eq_univ_of_padicAbs_eq`,
  `Papers.arxiv_2401_06314.main_thm_empty_fatouSet_of_padicLogValuation_eq`,
  `Papers.arxiv_2401_06314.main_thm_juliaSet_eq_univ_of_padicLogValuation_eq`: empty Fatou set
  and full Julia set over arbitrary finite extensions $K / \mathbb{Q}_p$.
- `Papers.arxiv_2401_06314.targetRatFuncQp`, `Papers.arxiv_2401_06314.main_thm_Qp`,
  `Papers.arxiv_2401_06314.main_thm_Qp_juliaSet_eq_univ`: empty Fatou set over $\mathbb{Q}_p$.
- `Papers.arxiv_2401_06314.main_thm_Q2_m2_n1`,
  `Papers.arxiv_2401_06314.main_thm_dyadicSqrtTwo_m2_n1`,
  `Papers.arxiv_2401_06314.main_thm_unramifiedQuadratic_m2_n1`: concrete witnesses over
  $\mathbb{Q}_2$, $\mathbb{Q}_2(\sqrt{2})$, and $\mathbb{Q}_2(\zeta_3)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Sections 1 & 3:
- Fatou and Julia set definitions and good-reduction full-Fatou remark (`main.tex:92-93, 264-266`,
  where `main.tex:266` prints $\mathcal{F}(\phi)$ as a typographical slip for $\mathcal{J}(\phi)$):
  `fatouSetNormed`, `juliaSetNormed`, `fatouSet`, `juliaSet`,
  `equicontinuousAt_of_mem_fatouSetNormed`, `fatouSetNormed_X_pow`, `juliaSetNormed_X_pow`.
- Theorem 1.1 (`\label{main-thm}`, `main.tex:78, 102-106, 300-324`):
  `not_equicontinuousAt_targetRatFunc_of_mem_integerRing`, `not_equicontinuousAt_targetRatFunc`,
  `main_thm_empty_fatouSet`, `main_thm_juliaSet_eq_univ`,
  `main_thm_empty_fatouSet_of_padicAbs_eq`, `main_thm_juliaSet_eq_univ_of_padicAbs_eq`,
  `main_thm_empty_fatouSet_of_padicLogValuation_eq`,
  `main_thm_juliaSet_eq_univ_of_padicLogValuation_eq`.
- Corollary 1.2 (`\label{main-thm-Qp}`, `main.tex:108-112`): `targetRatFuncQp`, `main_thm_Qp`,
  `main_thm_Qp_juliaSet_eq_univ`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open Filter Function IsLocalRing IsNonarchimedeanLocalField Metric Polynomial Set Topology
  ValuativeRel
open scoped P1.Spherical

section FatouAndJuliaDefs

/-- The Fatou set $\mathcal{F}(\phi) \subseteq \mathbb{P}^1(L)$ of a rational map $\phi \in L(z)$
over an ultrametric normed field $L$, consisting of all points $z_0 \in \mathbb{P}^1(L)$ admitting
a spherical neighborhood $U \in \mathcal{N}(z_0)$ on which the iterate family
$\{(\phi.\mathrm{evalP1}\ L)^{[k]}\}_{k \in \mathbb{N}}$ is equicontinuous with respect to
`P1.sphericalMetricSpace L`. -/
noncomputable def fatouSetNormed {L : Type*} [NormedField L] [IsUltrametricDist L]
    (φ : RatFunc L) : Set (P1 L) :=
  let _instMS : MetricSpace (P1 L) := P1.sphericalMetricSpace L
  {z₀ : P1 L | ∃ U ∈ 𝓝 z₀, EquicontinuousOn (fun k : ℕ ↦ (φ.evalP1 L)^[k]) U}

/-- The Julia set $\mathcal{J}(\phi) = \mathbb{P}^1(L) \setminus \mathcal{F}(\phi)$ of a rational
map $\phi \in L(z)$ over an ultrametric normed field $L$. -/
noncomputable def juliaSetNormed {L : Type*} [NormedField L] [IsUltrametricDist L]
    (φ : RatFunc L) : Set (P1 L) :=
  (fatouSetNormed φ)ᶜ

/-- Definitional unfolding of `fatouSetNormed`. -/
lemma fatouSetNormed_def {L : Type*} [NormedField L] [IsUltrametricDist L] (φ : RatFunc L) :
    fatouSetNormed φ =
      let _instMS : MetricSpace (P1 L) := P1.sphericalMetricSpace L
      {z₀ : P1 L | ∃ U ∈ 𝓝 z₀, EquicontinuousOn (fun k : ℕ ↦ (φ.evalP1 L)^[k]) U} := rfl

/-- Definitional unfolding of `juliaSetNormed`. -/
lemma juliaSetNormed_def {L : Type*} [NormedField L] [IsUltrametricDist L] (φ : RatFunc L) :
    juliaSetNormed φ = (fatouSetNormed φ)ᶜ := rfl

/-- Membership in `fatouSetNormed φ` implies pointwise equicontinuity `EquicontinuousAt` at $z_0$
with respect to `P1.sphericalMetricSpace L`. -/
theorem equicontinuousAt_of_mem_fatouSetNormed {L : Type*} [NormedField L] [IsUltrametricDist L]
    {φ : RatFunc L} {z₀ : P1 L} (hz₀ : z₀ ∈ fatouSetNormed φ) :
    let _instMS : MetricSpace (P1 L) := P1.sphericalMetricSpace L
    EquicontinuousAt (fun k : ℕ ↦ (φ.evalP1 L)^[k]) z₀ := by
  dsimp only
  let _instMS : MetricSpace (P1 L) := P1.sphericalMetricSpace L
  intro E hE
  obtain ⟨U, hU, heq⟩ := hz₀
  have hzU : z₀ ∈ U := mem_of_mem_nhds hU
  exact (nhdsWithin_eq_nhds.mpr hU) ▸ heq z₀ hzU E hE

/-- Over a finite extension $K / \mathbb{Q}_p$, the Fatou set $\mathcal{F}(\phi) \subseteq
\mathbb{P}^1(K)$ with respect to the canonical spectral norm `spectralNormedField p K`. -/
noncomputable def fatouSet (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (φ : RatFunc K) : Set (P1 K) :=
  let _instNF : NormedField K := spectralNormedField p K
  have _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
  fatouSetNormed φ

/-- Over a finite extension $K / \mathbb{Q}_p$, the Julia set $\mathcal{J}(\phi) =
\mathbb{P}^1(K) \setminus \mathcal{F}(\phi)$. -/
noncomputable def juliaSet (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (φ : RatFunc K) : Set (P1 K) :=
  (fatouSet p K φ)ᶜ

/-- Definitional unfolding of `fatouSet`. -/
lemma fatouSet_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (φ : RatFunc K) :
    fatouSet p K φ =
      let _instNF : NormedField K := spectralNormedField p K
      have _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
      fatouSetNormed φ := rfl

/-- Definitional unfolding of `juliaSet`. -/
lemma juliaSet_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (φ : RatFunc K) :
    juliaSet p K φ = (fatouSet p K φ)ᶜ := rfl

/-- `juliaSet p K φ = Set.univ` if and only if `fatouSet p K φ = ∅`. -/
@[simp]
lemma juliaSet_eq_univ_iff (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (φ : RatFunc K) :
    juliaSet p K φ = Set.univ ↔ fatouSet p K φ = ∅ :=
  compl_univ_iff

/-- `juliaSetNormed φ = Set.univ` if and only if `fatouSetNormed φ = ∅`. -/
@[simp]
lemma juliaSetNormed_eq_univ_iff {L : Type*} [NormedField L] [IsUltrametricDist L]
    (φ : RatFunc L) :
    juliaSetNormed φ = Set.univ ↔ fatouSetNormed φ = ∅ :=
  compl_univ_iff

private lemma norm_sum_le_of_ultrametric {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (f : ι → L) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma max_norm_pow_one_eq {L : Type*} [NormedField L] (x : L) (d : ℕ) :
    max ‖x ^ d‖ 1 = (max ‖x‖ 1) ^ d := by
  rw [norm_pow]
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [max_eq_right hx, one_pow, max_eq_right (pow_le_one₀ (norm_nonneg x) hx)]
  · rw [max_eq_left hx, max_eq_left (one_le_pow₀ hx)]

private lemma sphericalDist_evalP1_X_pow_le {L : Type*} [NormedField L] [IsUltrametricDist L]
    {d : ℕ} (hd : 1 ≤ d) (z w : P1 L) :
    P1.sphericalDist ((algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L z)
      ((algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L w) ≤ P1.sphericalDist z w := by
  have hdeg : 1 ≤ ((X : L[X]) ^ d).natDegree := by simpa [natDegree_X_pow] using hd
  have hfin : ∀ x : L,
      (algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L (P1.finite x) = P1.finite (x ^ d) := fun x ↦ by
    rw [RatFunc.evalP1_algebraMap_finite, map_pow, aeval_X]
  have hinf : (algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L P1.infty = P1.infty :=
    RatFunc.evalP1_algebraMap_infty hdeg
  have hinf_fin : ∀ y : L,
      P1.sphericalDist ((algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L P1.infty)
        ((algebraMap L[X] (RatFunc L) (X ^ d)).evalP1 L (P1.finite y)) ≤
        P1.sphericalDist P1.infty (P1.finite y) := fun y ↦ by
    rw [hinf, hfin, P1.sphericalDist_infty_finite, P1.sphericalDist_infty_finite,
      max_norm_pow_one_eq]
    have hM : 1 ≤ max ‖y‖ 1 := le_max_right _ _
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le hM) (le_self_pow₀ hM (by omega))
  cases z with
  | infty =>
    cases w with
    | infty => rw [hinf, P1.sphericalDist_self]
    | finite y => exact hinf_fin y
  | finite x =>
    cases w with
    | infty =>
      rw [P1.sphericalDist_comm, P1.sphericalDist_comm (P1.finite x)]
      exact hinf_fin x
    | finite y =>
      rw [hfin, hfin, P1.sphericalDist_finite_finite, P1.sphericalDist_finite_finite,
        max_norm_pow_one_eq, max_norm_pow_one_eq]
      set Mx : ℝ := max ‖x‖ 1
      set My : ℝ := max ‖y‖ 1
      have hMx1 : 1 ≤ Mx := le_max_right _ _
      have hMy1 : 1 ≤ My := le_max_right _ _
      have hMxy_pos : 0 < Mx * My := mul_pos (zero_lt_one.trans_le hMx1) (zero_lt_one.trans_le hMy1)
      have hpow_pos : 0 < (Mx * My) ^ (d - 1) := pow_pos hMxy_pos _
      have hsum_le : ‖∑ i ∈ Finset.range d, x ^ i * y ^ (d - 1 - i)‖ ≤ (Mx * My) ^ (d - 1) := by
        refine norm_sum_le_of_ultrametric _ _ hpow_pos.le fun i hi ↦ ?_
        have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, norm_pow, norm_pow, mul_pow]
        have hx_i : ‖x‖ ^ i ≤ Mx ^ (d - 1) :=
          (pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) i).trans
            (pow_le_pow_right₀ hMx1 hi_le)
        have hy_i : ‖y‖ ^ (d - 1 - i) ≤ My ^ (d - 1) :=
          (pow_le_pow_left₀ (norm_nonneg y) (le_max_left _ _) _).trans
            (pow_le_pow_right₀ hMy1 (Nat.sub_le _ _))
        exact mul_le_mul hx_i hy_i (pow_nonneg (norm_nonneg y) _)
          (pow_nonneg (zero_le_one.trans hMx1) _)
      have hnum_le : ‖x ^ d - y ^ d‖ ≤ (Mx * My) ^ (d - 1) * ‖x - y‖ := by
        rw [(geom_sum₂_mul x y d).symm, norm_mul]
        exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
      rw [show Mx ^ d * My ^ d = (Mx * My) ^ (d - 1) * (Mx * My) by
        rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hd]]
      exact (div_le_div_of_nonneg_right hnum_le (mul_pos hpow_pos hMxy_pos).le).trans_eq
        (mul_div_mul_left _ _ hpow_pos.ne')

/-- Positive benchmark for `fatouSetNormed` (`main.tex:92-93`): for any ultrametric normed field
$L$ and degree $d \ge 1$ (in particular $d \ge 2$), the good-reduction monomial map
$\psi(z) = z^d \in L(z)$ is $1$-Lipschitz on $\mathbb{P}^1(L)$ with respect to
`P1.sphericalMetricSpace L`, so its Fatou set is the entire projective line $\mathbb{P}^1(L)$. -/
theorem fatouSetNormed_X_pow {L : Type*} [NormedField L] [IsUltrametricDist L] {d : ℕ}
    (hd : 1 ≤ d) :
    fatouSetNormed (algebraMap L[X] (RatFunc L) (X ^ d)) = Set.univ := by
  let _instMS : MetricSpace (P1 L) := P1.sphericalMetricSpace L
  set φ : RatFunc L := algebraMap L[X] (RatFunc L) (X ^ d)
  have hiter_le : ∀ (k : ℕ) (z w : P1 L),
      P1.sphericalDist ((φ.evalP1 L)^[k] z) ((φ.evalP1 L)^[k] w) ≤ P1.sphericalDist z w := by
    intro k
    induction k with
    | zero => intro z w; simp
    | succ k ih =>
      intro z w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (sphericalDist_evalP1_X_pow_le hd _ _).trans (ih z w)
  ext z₀
  simp only [Set.mem_univ, iff_true]
  refine ⟨Set.univ, Filter.univ_mem, Equicontinuous.equicontinuousOn (fun z ↦ ?_) Set.univ⟩
  exact Metric.equicontinuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun w hw k ↦ (hiter_le k z w).trans_lt (by rwa [P1.sphericalDist_comm])⟩

/-- For any ultrametric normed field $L$ and $d \ge 1$, the good-reduction monomial map
$\psi(z) = z^d \in L(z)$ has empty Julia set on $\mathbb{P}^1(L)$. -/
theorem juliaSetNormed_X_pow {L : Type*} [NormedField L] [IsUltrametricDist L] {d : ℕ}
    (hd : 1 ≤ d) :
    juliaSetNormed (algebraMap L[X] (RatFunc L) (X ^ d)) = ∅ := by
  rw [juliaSetNormed_def, fatouSetNormed_X_pow hd, Set.compl_univ]

end FatouAndJuliaDefs

section GeneralLocalField

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

/-- No point of $\mathcal{O}_K \subseteq \mathbb{P}^1(K)$ is a spherical equicontinuity point of
the iterate family of `targetRatFunc p K m n π`. -/
theorem not_equicontinuousAt_targetRatFunc_of_mem_integerRing {m n : ℕ} (hn : 1 ≤ n)
    (hmn : n < m) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (x₀ : 𝒪[K]) :
    let _instNF : NormedField K := spectralNormedField p K
    let _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
    let _instMS : MetricSpace (P1 K) := P1.sphericalMetricSpace K
    ¬ EquicontinuousAt (fun k : ℕ ↦ ((targetRatFunc p K m n (π : K)).evalP1 K)^[k])
        (P1.finite (x₀ : K)) := by
  classical
  dsimp only
  let _instNF : NormedField K := spectralNormedField p K
  let _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
  let _instMS : MetricSpace (P1 K) := P1.sphericalMetricSpace K
  let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
  have _instDisc : DiscreteTopology 𝓀[K] := ⟨rfl⟩
  intro hequi
  rw [Metric.equicontinuousAt_iff] at hequi
  obtain ⟨δ, hδ_pos, hδ⟩ := hequi (1 : ℝ) zero_lt_one
  obtain ⟨a, b, hab⟩ := exists_pair_ne 𝓀[K]
  let H := symbolicConjugacy p hn hmn hπ
  let altSym : 𝓀[K] → 𝓀[K] := fun c ↦ if c = a then b else a
  have halt_ne : ∀ c : 𝓀[K], altSym c ≠ c := fun c ↦ by
    dsimp [altSym]
    split_ifs with hca
    · subst hca; exact hab.symm
    · exact fun hac ↦ hca hac.symm
  let seqS : ℕ → (ℕ → 𝓀[K]) := fun N i ↦ if i = N then altSym (H x₀ N) else H x₀ i
  have htendS : Tendsto seqS atTop (𝓝 (H x₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with N hN
    simp [seqS, hN.ne]
  have htendZ_sub : Tendsto (fun N ↦ H.symm (seqS N)) atTop (𝓝 x₀) := by
    simpa only [Function.comp_def, H.symm_apply_apply] using
      (H.symm.continuous.tendsto (H x₀)).comp htendS
  have htendZ_K : Tendsto (fun N ↦ ((H.symm (seqS N) : 𝒪[K]) : K)) atTop (𝓝 (x₀ : K)) := by
    simpa only [Function.comp_def] using (continuous_subtype_val.tendsto x₀).comp htendZ_sub
  have htop : _instNF.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace K› :=
    spectralNormedField_topology_eq p K
  have htendZ_nf : @Tendsto ℕ K (fun N ↦ ((H.symm (seqS N) : 𝒪[K]) : K)) atTop
      (@nhds K _instNF.toUniformSpace.toTopologicalSpace (x₀ : K)) := by
    rwa [htop]
  have hball :=
    htendZ_nf.eventually (@Metric.ball_mem_nhds K _instNF.toPseudoMetricSpace (x₀ : K) δ hδ_pos)
  rw [Filter.eventually_atTop] at hball
  obtain ⟨N, hN_norm⟩ := hball
  have hN_dist : @dist (P1 K) _instMS.toDist
      (P1.finite ((H.symm (seqS N) : 𝒪[K]) : K)) (P1.finite (x₀ : K)) < δ := by
    refine (@P1.sphericalDist_finite_finite_le K _instNF _ _).trans_lt ?_
    simpa only [Metric.mem_ball, dist_eq_norm] using hN_norm N le_rfl
  have hlt1 : @dist (P1 K) _instMS.toDist
      (((targetRatFunc p K m n (π : K)).evalP1 K)^[N] (P1.finite (x₀ : K)))
      (((targetRatFunc p K m n (π : K)).evalP1 K)^[N]
        (P1.finite ((H.symm (seqS N) : 𝒪[K]) : K))) < 1 :=
    hδ (P1.finite ((H.symm (seqS N) : 𝒪[K]) : K)) hN_dist N
  set zN : 𝒪[K] := H.symm (seqS N)
  set φ₀ := restrictedRatMap p hn hmn hπ
  have hH_zN : symbolicCodingMap p hn hmn hπ zN = seqS N := by
    change H zN = seqS N
    exact H.apply_symm_apply (seqS N)
  have hres_ne : residue 𝒪[K] (φ₀^[N] zN) ≠ residue 𝒪[K] (φ₀^[N] x₀) := by
    have h1 : residue 𝒪[K] (φ₀^[N] zN) = seqS N N := by
      rw [← symbolicCodingMap_apply, hH_zN]
    have h2 : seqS N N = altSym (H x₀ N) := by simp [seqS]
    rw [h1, h2]
    exact halt_ne (H x₀ N)
  have hnot_mem : φ₀^[N] x₀ - φ₀^[N] zN ∉ 𝓂[K] := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hres_ne.symm
  have hge1 : 1 ≤ padicAbs p K (((φ₀^[N] x₀ : 𝒪[K]) : K) - ((φ₀^[N] zN : 𝒪[K]) : K)) := by
    by_contra! hlt
    exact hnot_mem ((mem_maximalIdeal_iff_padicAbs_lt_one (p := p) _).mpr hlt)
  have hsph_eq : @dist (P1 K) _instMS.toDist
      (((targetRatFunc p K m n (π : K)).evalP1 K)^[N] (P1.finite (x₀ : K)))
      (((targetRatFunc p K m n (π : K)).evalP1 K)^[N] (P1.finite (zN : K))) =
      padicAbs p K (((φ₀^[N] x₀ : 𝒪[K]) : K) - ((φ₀^[N] zN : 𝒪[K]) : K)) := by
    rw [P1.sphericalMetricSpace_dist,
      evalP1_targetRatFunc_iterate_coe_integerRing hn hmn hπ N x₀,
      evalP1_targetRatFunc_iterate_coe_integerRing hn hmn hπ N zN]
    have hle1 : ‖((φ₀^[N] x₀ : 𝒪[K]) : K)‖ ≤ 1 :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (φ₀^[N] x₀).2
    have hle2 : ‖((φ₀^[N] zN : 𝒪[K]) : K)‖ ≤ 1 :=
      (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (φ₀^[N] zN).2
    exact P1.sphericalDist_finite_finite_of_norm_le_one hle1 hle2
  rw [hsph_eq] at hlt1
  exact not_lt_of_ge hge1 hlt1

variable (p) in
private noncomputable def firstStepInteger {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z : P1 K) : 𝒪[K] := by
  classical
  exact if hz : ∃ x : 𝒪[K], z = P1.finite (x : K)
    then restrictedRatMap p hn hmn hπ (Classical.choose hz)
    else Classical.choose (targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing (p := p)
      hn hmn hπ (fun x hx ↦ hz ⟨x, hx⟩))

private lemma evalP1_targetRatFunc_eq_firstStepInteger {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z : P1 K) :
    (targetRatFunc p K m n (π : K)).evalP1 K z =
      P1.finite ((firstStepInteger p hn hmn hπ z : 𝒪[K]) : K) := by
  classical
  dsimp [firstStepInteger]
  split_ifs with hz
  · have hzx : z = P1.finite ((Classical.choose hz : 𝒪[K]) : K) := Classical.choose_spec hz
    conv_lhs => rw [hzx]
    exact evalP1_targetRatFunc_coe_integerRing hn hmn hπ (Classical.choose hz)
  · exact (Classical.choose_spec (targetRatFunc_mapsTo_maximalIdeal_of_not_mem_integerRing
      (p := p) hn hmn hπ (fun x hx ↦ hz ⟨x, hx⟩))).2

private lemma evalP1_targetRatFunc_iterate_succ_eq_firstStepInteger {m n : ℕ} (hn : 1 ≤ n)
    (hmn : n < m) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (N : ℕ) (z : P1 K) :
    ((targetRatFunc p K m n (π : K)).evalP1 K)^[N + 1] z =
      P1.finite (((restrictedRatMap p hn hmn hπ)^[N] (firstStepInteger p hn hmn hπ z) : 𝒪[K]) :
        K) := by
  rw [Function.iterate_succ_apply, evalP1_targetRatFunc_eq_firstStepInteger hn hmn hπ,
    evalP1_targetRatFunc_iterate_coe_integerRing hn hmn hπ]

private lemma exists_iterate_sphericalDist_ge_one_of_ne {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) {u v : 𝒪[K]} (huv : u ≠ v) :
    let _instNF : NormedField K := spectralNormedField p K
    ∃ N : ℕ, 1 ≤ P1.sphericalDist
      (P1.finite (((restrictedRatMap p hn hmn hπ)^[N] u : 𝒪[K]) : K))
      (P1.finite (((restrictedRatMap p hn hmn hπ)^[N] v : 𝒪[K]) : K)) := by
  let _instNF : NormedField K := spectralNormedField p K
  set φ₀ := restrictedRatMap p hn hmn hπ
  have hne_code : symbolicCodingMap p hn hmn hπ u ≠ symbolicCodingMap p hn hmn hπ v :=
    fun h ↦ huv (injective_symbolicCodingMap hn hmn hπ h)
  have hex : ∃ N : ℕ, symbolicCodingMap p hn hmn hπ u N ≠
      symbolicCodingMap p hn hmn hπ v N := by
    by_contra! hall
    exact hne_code (funext hall)
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, ?_⟩
  simp only [symbolicCodingMap_apply] at hN
  have hnot_mem : φ₀^[N] u - φ₀^[N] v ∉ 𝓂[K] := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hN
  have hge1 : 1 ≤ padicAbs p K (((φ₀^[N] u : 𝒪[K]) : K) - ((φ₀^[N] v : 𝒪[K]) : K)) := by
    by_contra! hlt
    exact hnot_mem ((mem_maximalIdeal_iff_padicAbs_lt_one (p := p) _).mpr hlt)
  have hle1 : ‖((φ₀^[N] u : 𝒪[K]) : K)‖ ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (φ₀^[N] u).2
  have hle2 : ‖((φ₀^[N] v : 𝒪[K]) : K)‖ ≤ 1 :=
    (mem_integerRing_iff_padicAbs_le_one (p := p) _).mp (φ₀^[N] v).2
  rwa [P1.sphericalDist_finite_finite_of_norm_le_one hle1 hle2]

private lemma exists_injective_affine_seq_in_sphericalBall {π : Kˣ}
    (hπ : TauCeti.IsUniformizer K π) (z₀ : P1 K) {δ : ℝ} (hδ : 0 < δ) :
    let _instNF : NormedField K := spectralNormedField p K
    ∃ seq : ℕ → K, Function.Injective seq ∧
      ∀ j : ℕ, P1.sphericalDist (P1.finite (seq j)) z₀ < δ := by
  let _instNF : NormedField K := spectralNormedField p K
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
  rw [hϖπ] at hπ_pos hπ_lt
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hδ hπ_lt
  cases z₀ with
  | finite w₀ =>
    refine ⟨fun j ↦ w₀ + (π : K) ^ (K₀ + j), ?_, fun j ↦ ?_⟩
    · intro i j hij
      have hpow_eq : (π : K) ^ (K₀ + i) = (π : K) ^ (K₀ + j) := add_left_cancel hij
      have hnorm_eq : padicAbs p K (π : K) ^ (K₀ + i) = padicAbs p K (π : K) ^ (K₀ + j) := by
        simpa only [padicAbs_pow] using congrArg (padicAbs p K) hpow_eq
      have hidx := (pow_right_strictAnti₀ hπ_pos hπ_lt).injective hnorm_eq
      omega
    · refine (P1.sphericalDist_finite_finite_le _ _).trans_lt ?_
      change padicAbs p K ((w₀ + (π : K) ^ (K₀ + j)) - w₀) < δ
      rw [add_sub_cancel_left, padicAbs_pow]
      calc padicAbs p K (π : K) ^ (K₀ + j)
          ≤ padicAbs p K (π : K) ^ K₀ :=
            pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (Nat.le_add_right K₀ j)
        _ < δ := hK₀
  | infty =>
    have hinv_gt : 1 < (padicAbs p K (π : K))⁻¹ := (one_lt_inv₀ hπ_pos).mpr hπ_lt
    refine ⟨fun j ↦ ((π : K)⁻¹) ^ (K₀ + 1 + j), ?_, fun j ↦ ?_⟩
    · intro i j hij
      have hnorm_eq : (padicAbs p K (π : K))⁻¹ ^ (K₀ + 1 + i) =
          (padicAbs p K (π : K))⁻¹ ^ (K₀ + 1 + j) := by
        simpa only [padicAbs_pow, padicAbs_inv] using congrArg (padicAbs p K) hij
      have hidx := (pow_right_strictMono₀ hinv_gt).injective hnorm_eq
      omega
    · rw [P1.sphericalDist_finite_infty]
      have hnorm : ‖((π : K)⁻¹) ^ (K₀ + 1 + j)‖ = (padicAbs p K (π : K))⁻¹ ^ (K₀ + 1 + j) := by
        change padicAbs p K (((π : K)⁻¹) ^ (K₀ + 1 + j)) = _
        rw [padicAbs_pow, padicAbs_inv]
      have hge1 : 1 ≤ ‖((π : K)⁻¹) ^ (K₀ + 1 + j)‖ := by
        rw [hnorm]
        exact one_le_pow₀ hinv_gt.le
      rw [max_eq_left hge1, hnorm, one_div, inv_pow, inv_inv]
      calc padicAbs p K (π : K) ^ (K₀ + 1 + j)
          ≤ padicAbs p K (π : K) ^ K₀ :=
            pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
        _ < δ := hK₀

/-- Nowhere equicontinuity (`main.tex:78`): for any finite algebraic extension $K / \mathbb{Q}_p$,
uniformizer $\pi \in K^\times$, integers $m > n \ge 1$, and point $z_0 \in \mathbb{P}^1(K)$, the
iterate family of `targetRatFunc p K m n π` is not equicontinuous at $z_0$ with respect to
`P1.sphericalMetricSpace K`. -/
theorem not_equicontinuousAt_targetRatFunc {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z₀ : P1 K) :
    let _instNF : NormedField K := spectralNormedField p K
    let _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
    let _instMS : MetricSpace (P1 K) := P1.sphericalMetricSpace K
    ¬ EquicontinuousAt (fun k : ℕ ↦ ((targetRatFunc p K m n (π : K)).evalP1 K)^[k]) z₀ := by
  classical
  dsimp only
  let _instNF : NormedField K := spectralNormedField p K
  let _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
  let _instMS : MetricSpace (P1 K) := P1.sphericalMetricSpace K
  set φ := targetRatFunc p K m n (π : K)
  intro hequi_z0
  by_cases hz_int : ∃ x₀ : 𝒪[K], z₀ = P1.finite (x₀ : K)
  · obtain ⟨x₀, rfl⟩ := hz_int
    exact not_equicontinuousAt_targetRatFunc_of_mem_integerRing hn hmn hπ x₀ hequi_z0
  · rw [Metric.equicontinuousAt_iff] at hequi_z0
    obtain ⟨δ, hδ_pos, hδ⟩ := hequi_z0 (1 : ℝ) zero_lt_one
    set y₀ : 𝒪[K] := firstStepInteger p hn hmn hπ z₀
    have hconst_ball : ∀ z : P1 K, P1.sphericalDist z z₀ < δ →
        φ.evalP1 K z = P1.finite (y₀ : K) := by
      intro z hz_dist
      have heq_step : firstStepInteger p hn hmn hπ z = y₀ := by
        by_contra hne
        obtain ⟨N, hN_ge⟩ :=
          exists_iterate_sphericalDist_ge_one_of_ne (p := p) hn hmn hπ hne
        have hlt1 : @dist (P1 K) _instMS.toDist ((φ.evalP1 K)^[N + 1] z₀)
            ((φ.evalP1 K)^[N + 1] z) < 1 :=
          hδ z hz_dist (N + 1)
        rw [P1.sphericalMetricSpace_dist, P1.sphericalDist_comm,
          evalP1_targetRatFunc_iterate_succ_eq_firstStepInteger hn hmn hπ N z,
          evalP1_targetRatFunc_iterate_succ_eq_firstStepInteger hn hmn hπ N z₀] at hlt1
        exact not_lt_of_ge hN_ge hlt1
      rw [evalP1_targetRatFunc_eq_firstStepInteger hn hmn hπ z, heq_step]
    obtain ⟨seq, hseq_inj, hseq_ball⟩ :=
      exists_injective_affine_seq_in_sphericalBall (p := p) hπ z₀ hδ_pos
    let P : K[X] := targetNumPoly p K - C (y₀ : K) * targetDenomPoly p K m n (π : K)
    have hP_ne_zero : P ≠ 0 := by
      intro hP0
      have heqP : targetNumPoly p K = C (y₀ : K) * targetDenomPoly p K m n (π : K) :=
        sub_eq_zero.mp hP0
      by_cases hy0 : (y₀ : K) = 0
      · rw [hy0, map_zero, zero_mul] at heqP
        have hdeg := natDegree_targetNumPoly p K
        rw [heqP, natDegree_zero] at hdeg
        exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne' hdeg.symm
      · have hdeg_num := natDegree_targetNumPoly p K
        rw [heqP, natDegree_C_mul hy0, natDegree_targetDenomPoly p K hmn (π : K)] at hdeg_num
        have hf : 0 < TauCeti.inertiaDegree ℚ_[p] K := TauCeti.inertiaDegree_pos
        have hlt : TauCeti.inertiaDegree ℚ_[p] K < m * TauCeti.inertiaDegree ℚ_[p] K :=
          lt_mul_of_one_lt_left hf (by omega)
        exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt).ne hdeg_num.symm
    have hseq_mem_roots : ∀ j : ℕ, seq j ∈ P.roots := fun j ↦ by
      rw [mem_roots hP_ne_zero, IsRoot.def]
      have hj_eq : φ.evalP1 K (P1.finite (seq j)) = P1.finite (y₀ : K) :=
        hconst_ball (P1.finite (seq j)) (hseq_ball j)
      rw [evalP1_targetRatFunc_finite hn hmn π.ne_zero] at hj_eq
      set num_j := monomialPow p K 1 (seq j) - seq j
      set den_j := (π : K) + (monomialPow p K m (seq j) - monomialPow p K n (seq j))
      have hden_ne : den_j ≠ 0 := by
        intro hd0
        rw [hd0, P1.mkHom_zero_right] at hj_eq
        exact nomatch hj_eq
      rw [P1.mkHom_of_ne_zero _ hden_ne] at hj_eq
      have hval_eq : num_j / den_j = (y₀ : K) := P1.finite.inj hj_eq
      have hnum_eq : num_j = (y₀ : K) * den_j := (div_eq_iff hden_ne).mp hval_eq
      simp only [P, eval_sub, eval_mul, eval_C, eval_targetNumPoly, eval_targetDenomPoly]
      exact sub_eq_zero.mpr hnum_eq
    let f_fin : Fin (P.roots.toFinset.card + 1) → P.roots.toFinset :=
      fun i ↦ ⟨seq i.1, Multiset.mem_toFinset.mpr (hseq_mem_roots i.1)⟩
    have hf_inj : Function.Injective f_fin := fun i j hij ↦
      Fin.ext (hseq_inj (congrArg Subtype.val hij))
    have hcard_le := Fintype.card_le_of_injective f_fin hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
    omega

/-- For any finite algebraic extension $K / \mathbb{Q}_p$, uniformizer $\pi \in K^\times$, and
integers $m > n \ge 1$, the rational map
$\phi(z) = (z^{p^f} - z) / (\pi + z^{p^{mf}} - z^{p^{nf}})$ has empty Fatou set on
$\mathbb{P}^1(K)$. -/
theorem main_thm_empty_fatouSet {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    fatouSet p K (targetRatFunc p K m n (π : K)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z₀ hz₀
  let _instNF : NormedField K := spectralNormedField p K
  let _instUltra : IsUltrametricDist K := spectralNormedField_isUltrametricDist p K
  exact not_equicontinuousAt_targetRatFunc hn hmn hπ z₀ (equicontinuousAt_of_mem_fatouSetNormed hz₀)

/-- For any finite algebraic extension $K / \mathbb{Q}_p$, uniformizer $\pi \in K^\times$, and
integers $m > n \ge 1$, the Julia set $\mathcal{J}(\phi)$ of `targetRatFunc p K m n π` equals the
entire projective line $\mathbb{P}^1(K)$. -/
theorem main_thm_juliaSet_eq_univ {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    juliaSet p K (targetRatFunc p K m n (π : K)) = Set.univ :=
  (juliaSet_eq_univ_iff p K _).mpr (main_thm_empty_fatouSet hn hmn hπ)

/-- Field-element uniformizer formulation: for any finite algebraic extension $K / \mathbb{Q}_p$,
element $\pi \in K$ satisfying $|\pi|_p = p^{-1/e}$, and integers $m > n \ge 1$, the dynamical
system $(\mathbb{P}^1(K), \phi)$ for $\phi(z) = (z^{p^f} - z) / (\pi + z^{p^{mf}} - z^{p^{nf}})$
has empty Fatou set. -/
theorem main_thm_empty_fatouSet_of_padicAbs_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K}
    (hπ : padicAbs p K π = (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p)) :
    fatouSet p K (targetRatFunc p K m n π) = ∅ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hπ_ne : π ≠ 0 := (padicAbs_pos_iff (p := p)).mp (hπ ▸ Real.rpow_pos_of_pos hp_pos _)
  let u : Kˣ := Units.mk0 π hπ_ne
  have hu_val : (u : K) = π := rfl
  have hu : TauCeti.IsUniformizer K u := (isUniformizer_iff_padicAbs_eq (p := p)).mpr hπ
  rw [← hu_val]
  exact main_thm_empty_fatouSet hn hmn hu

/-- Field-element uniformizer formulation for the Julia set: for any $\pi \in K$ with
$|\pi|_p = p^{-1/e}$ and integers $m > n \ge 1$, $\mathcal{J}(\phi) = \mathbb{P}^1(K)$. -/
theorem main_thm_juliaSet_eq_univ_of_padicAbs_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K}
    (hπ : padicAbs p K π = (p : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex K p)) :
    juliaSet p K (targetRatFunc p K m n π) = Set.univ :=
  (juliaSet_eq_univ_iff p K _).mpr (main_thm_empty_fatouSet_of_padicAbs_eq hn hmn hπ)

/-- Additive-valuation uniformizer formulation (`main.tex:102-106, 140-141`): for any finite
algebraic extension $K / \mathbb{Q}_p$, element $\pi \in K$ with $v_p(\pi) = 1 / e$, and integers
$m > n \ge 1$, `targetRatFunc p K m n π` has empty Fatou set on $\mathbb{P}^1(K)$. -/
theorem main_thm_empty_fatouSet_of_padicLogValuation_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K}
    (hπ : padicLogValuation p K π =
      (((1 : ℝ) / TauCeti.absoluteRamificationIndex K p : ℝ) : WithTop ℝ)) :
    fatouSet p K (targetRatFunc p K m n π) = ∅ := by
  obtain ⟨u, rfl, hu⟩ := (padicLogValuation_eq_inv_ramificationIndex_iff (p := p)).mp hπ
  exact main_thm_empty_fatouSet hn hmn hu

/-- Additive-valuation uniformizer formulation for the Julia set: for any $\pi \in K$ with
$v_p(\pi) = 1 / e$ and integers $m > n \ge 1$, $\mathcal{J}(\phi) = \mathbb{P}^1(K)$. -/
theorem main_thm_juliaSet_eq_univ_of_padicLogValuation_eq {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : K}
    (hπ : padicLogValuation p K π =
      (((1 : ℝ) / TauCeti.absoluteRamificationIndex K p : ℝ) : WithTop ℝ)) :
    juliaSet p K (targetRatFunc p K m n π) = Set.univ :=
  (juliaSet_eq_univ_iff p K _).mpr (main_thm_empty_fatouSet_of_padicLogValuation_eq hn hmn hπ)

end GeneralLocalField

section QpSpecialization

/-- The explicit rational map over $\mathbb{Q}_p$:
$\phi(z) = (z^p - z) / (p + z^{p^m} - z^{p^n}) \in \mathbb{Q}_p(z)$. -/
noncomputable def targetRatFuncQp (p : ℕ) [Fact p.Prime] (m n : ℕ) : RatFunc ℚ_[p] :=
  algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ p - X) /
    algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (C (p : ℚ_[p]) + X ^ (p ^ m) - X ^ (p ^ n))

/-- Definitional unfolding of `targetRatFuncQp`. -/
lemma targetRatFuncQp_def (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    targetRatFuncQp p m n =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (X ^ p - X) /
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (C (p : ℚ_[p]) + X ^ (p ^ m) - X ^ (p ^ n)) := rfl

/-- The inertia degree of $\mathbb{Q}_p$ over $\mathbb{Q}_p$ equals $1$. -/
theorem inertiaDegree_padic_self (p : ℕ) [Fact p.Prime] :
    let _instSelf := finitePadicExtensionSelf p
    TauCeti.inertiaDegree ℚ_[p] ℚ_[p] = 1 := by
  let _instSelf := finitePadicExtensionSelf p
  have hc : Nat.card 𝓀[ℚ_[p]] = p ^ TauCeti.inertiaDegree ℚ_[p] ℚ_[p] :=
    natCard_residueField_eq p ℚ_[p]
  rw [Padic.natCard_residueField p] at hc
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hc.symm.trans (pow_one p).symm)

/-- Under `finitePadicExtensionSelf p`, `targetRatFuncQp p m n` coincides with
`targetRatFunc p ℚ_[p] m n p`. -/
theorem targetRatFuncQp_eq_targetRatFunc (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    let _instSelf := finitePadicExtensionSelf p
    targetRatFuncQp p m n = targetRatFunc p ℚ_[p] m n (p : ℚ_[p]) := by
  let _instSelf := finitePadicExtensionSelf p
  have hf : TauCeti.inertiaDegree ℚ_[p] ℚ_[p] = 1 := inertiaDegree_padic_self p
  simp [targetRatFuncQp_def, targetRatFunc_def, targetNumPoly_def, targetDenomPoly_def, hf]

private lemma sphericalMetricSpace_padic_eq (p : ℕ) [Fact p.Prime] :
    let _instSelf := finitePadicExtensionSelf p
    @P1.sphericalMetricSpace ℚ_[p] (spectralNormedField p ℚ_[p])
        (spectralNormedField_isUltrametricDist p ℚ_[p]) =
      P1.sphericalMetricSpace ℚ_[p] := by
  let _instSelf := finitePadicExtensionSelf p
  apply MetricSpace.ext
  ext z w
  change @P1.sphericalDist ℚ_[p] (spectralNormedField p ℚ_[p]) z w = P1.sphericalDist z w
  simp only [P1.sphericalDist_def]
  have hnorm : ∀ x : ℚ_[p], @norm ℚ_[p] (spectralNormedField p ℚ_[p]).toNorm x = ‖x‖ :=
    padicAbs_padic_eq_norm
  simp only [hnorm]

/-- For any prime $p$ and integers $m > n \ge 1$, the rational map
$\phi(z) = (z^p - z) / (p + z^{p^m} - z^{p^n}) \in \mathbb{Q}_p(z)$ has empty Fatou set on
$\mathbb{P}^1(\mathbb{Q}_p)$ with respect to Mathlib's global $p$-adic norm. -/
theorem main_thm_Qp (p : ℕ) [Fact p.Prime] {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m) :
    fatouSetNormed (targetRatFuncQp p m n) = ∅ := by
  let _instSelf := finitePadicExtensionSelf p
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let π : (ℚ_[p])ˣ := Units.mk0 (p : ℚ_[p]) hp_ne
  have hπ : TauCeti.IsUniformizer ℚ_[p] π := TauCeti.Padic.isUniformizer_natCast_self p
  have hπ_val : (π : ℚ_[p]) = (p : ℚ_[p]) := rfl
  have hm_eq : @fatouSet p _ ℚ_[p] _ _ _ _ _instSelf (targetRatFunc p ℚ_[p] m n (π : ℚ_[p])) =
      fatouSetNormed (targetRatFuncQp p m n) := by
    dsimp [fatouSet, fatouSetNormed]
    rw [sphericalMetricSpace_padic_eq p, hπ_val, ← targetRatFuncQp_eq_targetRatFunc p m n]
  rw [← hm_eq]
  exact main_thm_empty_fatouSet hn hmn hπ

/-- For any prime $p$ and integers $m > n \ge 1$, the Julia set of `targetRatFuncQp p m n` equals
$\mathbb{P}^1(\mathbb{Q}_p)$. -/
theorem main_thm_Qp_juliaSet_eq_univ (p : ℕ) [Fact p.Prime] {m n : ℕ} (hn : 1 ≤ n)
    (hmn : n < m) :
    juliaSetNormed (targetRatFuncQp p m n) = Set.univ :=
  (juliaSetNormed_eq_univ_iff _).mpr (main_thm_Qp p hn hmn)

end QpSpecialization

section ConcreteNonVacuity

/-- Concrete instantiation over $\mathbb{Q}_2$ at $p = 2$, $m = 2$, $n = 1$:
$\phi(z) = (z^2 - z)/(2 + z^4 - z^2) \in \mathbb{Q}_2(z)$ has degree $4$, empty Fatou set, and
Julia set equal to $\mathbb{P}^1(\mathbb{Q}_2)$. -/
theorem main_thm_Q2_m2_n1 :
    (targetRatFuncQp 2 2 1).natDegree = 4 ∧
      fatouSetNormed (targetRatFuncQp 2 2 1) = ∅ ∧
      juliaSetNormed (targetRatFuncQp 2 2 1) = Set.univ := by
  let _instSelf := finitePadicExtensionSelf 2
  have hdeg : (targetRatFuncQp 2 2 1).natDegree = 4 := by
    rw [targetRatFuncQp_eq_targetRatFunc 2 2 1,
      natDegree_targetRatFunc (by omega) (by omega)
        (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)),
      inertiaDegree_padic_self 2]
    norm_num
  exact ⟨hdeg, main_thm_Qp 2 (by omega) (by omega),
    main_thm_Qp_juliaSet_eq_univ 2 (by omega) (by omega)⟩

/-- Concrete ramified instantiation over $K = \mathbb{Q}_2(\sqrt{2})$ (`TauCeti.DyadicSqrtTwo`,
with $e = 2$, $f = 1$, and uniformizer $\pi = \sqrt{2}$) at $m = 2$, $n = 1$:
$\phi(z) = (z^2 - z)/(\sqrt{2} + z^4 - z^2)$ has degree $4$, $|\sqrt{2}|_2 = 2^{-1/2}$, empty
Fatou set, and Julia set equal to $\mathbb{P}^1(\mathbb{Q}_2(\sqrt{2}))$. -/
theorem main_thm_dyadicSqrtTwo_m2_n1 :
    TauCeti.absoluteRamificationIndex TauCeti.DyadicSqrtTwo 2 = 2 ∧
      TauCeti.inertiaDegree ℚ_[2] TauCeti.DyadicSqrtTwo = 1 ∧
      padicAbs 2 TauCeti.DyadicSqrtTwo TauCeti.DyadicSqrtTwo.sqrtTwo = (2 : ℝ) ^ (-(1 : ℝ) / 2) ∧
      (targetRatFunc 2 TauCeti.DyadicSqrtTwo 2 1 TauCeti.DyadicSqrtTwo.sqrtTwo).natDegree = 4 ∧
      fatouSet 2 TauCeti.DyadicSqrtTwo
        (targetRatFunc 2 TauCeti.DyadicSqrtTwo 2 1 TauCeti.DyadicSqrtTwo.sqrtTwo) = ∅ ∧
      juliaSet 2 TauCeti.DyadicSqrtTwo
        (targetRatFunc 2 TauCeti.DyadicSqrtTwo 2 1 TauCeti.DyadicSqrtTwo.sqrtTwo) = Set.univ := by
  have he : TauCeti.absoluteRamificationIndex TauCeti.DyadicSqrtTwo 2 = 2 :=
    TauCeti.DyadicSqrtTwo.absoluteRamificationIndex_eq_two
  have hf : TauCeti.inertiaDegree ℚ_[2] TauCeti.DyadicSqrtTwo = 1 :=
    TauCeti.DyadicSqrtTwo.inertiaDegree_eq_one
  have hπ_abs : padicAbs 2 TauCeti.DyadicSqrtTwo TauCeti.DyadicSqrtTwo.sqrtTwo =
      (2 : ℝ) ^ (-(1 : ℝ) / TauCeti.absoluteRamificationIndex TauCeti.DyadicSqrtTwo 2) := by
    rw [← TauCeti.DyadicSqrtTwo.coe_integerSqrtTwo]
    exact padicAbs_irreducible (p := 2) TauCeti.DyadicSqrtTwo.irreducible_integerSqrtTwo
  have hπ_ne : TauCeti.DyadicSqrtTwo.sqrtTwo ≠ 0 :=
    (padicAbs_pos_iff (p := 2)).mp (by rw [hπ_abs]; positivity)
  have hdeg :
      (targetRatFunc 2 TauCeti.DyadicSqrtTwo 2 1 TauCeti.DyadicSqrtTwo.sqrtTwo).natDegree = 4 := by
    rw [natDegree_targetRatFunc (by omega) (by omega) hπ_ne, hf]; norm_num
  exact ⟨he, hf, by rwa [he] at hπ_abs, hdeg,
    main_thm_empty_fatouSet_of_padicAbs_eq (by omega) (by omega) hπ_abs,
    main_thm_juliaSet_eq_univ_of_padicAbs_eq (by omega) (by omega) hπ_abs⟩

/-- Concrete unramified instantiation over $K = \mathbb{Q}_2(\zeta_3)$
(`TauCeti.UnramifiedQuadratic`, with $e = 1$, $f = 2$, and uniformizer $\pi = 2$) at $m = 2$,
$n = 1$: $\phi(z) = (z^4 - z)/(2 + z^{16} - z^4)$ has degree $16$, empty Fatou set, and Julia set
equal to $\mathbb{P}^1(\mathbb{Q}_2(\zeta_3))$. -/
theorem main_thm_unramifiedQuadratic_m2_n1 :
    TauCeti.absoluteRamificationIndex TauCeti.UnramifiedQuadratic 2 = 1 ∧
      TauCeti.inertiaDegree ℚ_[2] TauCeti.UnramifiedQuadratic = 2 ∧
      (targetRatFunc 2 TauCeti.UnramifiedQuadratic 2 1 2).natDegree = 16 ∧
      fatouSet 2 TauCeti.UnramifiedQuadratic
        (targetRatFunc 2 TauCeti.UnramifiedQuadratic 2 1 2) = ∅ ∧
      juliaSet 2 TauCeti.UnramifiedQuadratic
        (targetRatFunc 2 TauCeti.UnramifiedQuadratic 2 1 2) = Set.univ := by
  have hf : TauCeti.inertiaDegree ℚ_[2] TauCeti.UnramifiedQuadratic = 2 := by
    rw [TauCeti.IsUnramified.inertiaDegree_eq_finrank,
      TauCeti.UnramifiedQuadratic.finrank_eq_two]
  have he : TauCeti.absoluteRamificationIndex TauCeti.UnramifiedQuadratic 2 = 1 := by
    have hef := absoluteRamificationIndex_mul_inertiaDegree 2 TauCeti.UnramifiedQuadratic
    rw [hf, TauCeti.UnramifiedQuadratic.finrank_eq_two] at hef; omega
  have hπ_abs : padicAbs 2 TauCeti.UnramifiedQuadratic (2 : TauCeti.UnramifiedQuadratic) =
      (2 : ℝ) ^
        (-(1 : ℝ) / TauCeti.absoluteRamificationIndex TauCeti.UnramifiedQuadratic 2) := by
    rw [show (2 : TauCeti.UnramifiedQuadratic) = ((2 : ℕ) : TauCeti.UnramifiedQuadratic)
      by norm_num, padicAbs_natCast_prime, he]
    norm_num
  have hdeg : (targetRatFunc 2 TauCeti.UnramifiedQuadratic 2 1 2).natDegree = 16 := by
    rw [natDegree_targetRatFunc (by omega) (by omega)
      (two_ne_zero : (2 : TauCeti.UnramifiedQuadratic) ≠ 0), hf]; norm_num
  exact ⟨he, hf, hdeg,
    main_thm_empty_fatouSet_of_padicAbs_eq (by omega) (by omega) hπ_abs,
    main_thm_juliaSet_eq_univ_of_padicAbs_eq (by omega) (by omega) hπ_abs⟩

end ConcreteNonVacuity

end Papers.arxiv_2401_06314
