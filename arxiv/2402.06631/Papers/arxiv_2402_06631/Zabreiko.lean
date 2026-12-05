module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, Mandar Thatte, "Zabreiko's
   Lemma with Bicomplex and hyperbolic scalars and its applications", arXiv:2402.06631,
   https://arxiv.org/abs/2402.06631v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.Bicomplex.Seminorm

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Zabreiko's Lemma for Hyperbolic Seminorms on Bicomplex Modules

This module formalizes Sections 1–3 of Akshay S. Rane and Mandar Thatte,
*"Zabreiko's Lemma with Bicomplex and hyperbolic scalars and its applications"*
(`arXiv:2402.06631v1`, `main.tex` compiled lines 1–309).

Specifically, we establish:
1. Algebraic identities for bicomplex units $i, j, k = i j$, Peirce idempotent decompositions
   in $\mathbb{BC}$ (`Bicomplex ℝ`) and $\mathbb{D}$ (`SplitComplex ℝ`), inversion on the
   strictly positive hyperbolic cone $\mathbb{D}^{++}$, pullback seminorms along
   $\mathbb{BC}$-linear maps, hyperbolic-Cauchy completeness, and $\mathbb{D}$-absolute summability
   in complete hyperbolic normed $\mathbb{BC}$-modules ($\mathrm{F}$-$\mathbb{BC}$ modules).
2. The Baire category theorem for $\mathrm{F}$-$\mathbb{BC}$ modules (`baire_category_theorem`).
3. Continuity characterization (`hyperbolicSeminorm_continuous_iff_exists_bound`) and countable
   subadditivity (`hyperbolicSeminorm_countable_subadditive_of_continuous`,
   `hyperbolicSeminorm_countable_subadditive_of_tendsto_sum`) of hyperbolic seminorms.
4. Sublevel-closure centering and $\mathbb{D}^+$-rescaling for hyperbolic closed and open balls
   (`hyperbolicClosedBall_subset_closure_sublevel`, `hyperbolicOpenBall_subset_closure_sublevel`,
   `hyperbolicClosedBall_real_subset_closure_sublevel`), handling zero-divisor scalars via the
   idempotent pseudoinverse `SplitComplex.pseudoInv`.
5. Zabreiko's lemma (`zabreiko_lemma`, `zabreiko_lemma_exists_bound`): every countably subadditive
   hyperbolic seminorm on an $\mathrm{F}$-$\mathbb{BC}$ module is continuous and
   $\mathbb{D}$-bounded.
6. Genuine-carrier counterexamples for statement discrepancies in Sections 1–3
   (`erratum_ePlus_add_eMinus_ne_zero`, `erratum_hnorm_strict_triangle_fails`,
   `erratum_zero_divisor_norm_not_unit`, `erratum_open_ball_zero_empty`).

## Main declarations

- `Papers.arxiv_2402_06631.bicomplex_units`,
  `Papers.arxiv_2402_06631.bicomplex_idempotent_props`,
  `Papers.arxiv_2402_06631.bicomplex_idempotent_decomp`,
  `Papers.arxiv_2402_06631.hyperbolic_habs_eq_self_of_nonneg`,
  `Papers.arxiv_2402_06631.hyperbolic_strictPos_inv`: algebraic and order-theoretic foundations
  of $\mathbb{BC}$ and $\mathbb{D}$.
- `Papers.arxiv_2402_06631.hyperbolicSeminorm_compLinearMap`,
  `Papers.arxiv_2402_06631.hyperbolicNormedModule_completeSpace_iff`,
  `Papers.arxiv_2402_06631.summable_of_summable_hnorm`,
  `Papers.arxiv_2402_06631.baire_category_theorem`: operator-induced seminorms,
  $\mathbb{D}$-absolute summability, and Baire category in $\mathrm{F}$-$\mathbb{BC}$ modules.
- `Papers.arxiv_2402_06631.hyperbolicSeminorm_continuous_iff_exists_bound`,
  `Papers.arxiv_2402_06631.hyperbolicSeminorm_countable_subadditive_of_continuous`,
  `Papers.arxiv_2402_06631.hyperbolicSeminorm_countable_subadditive_of_tendsto_sum`: continuity
  criterion and countable subadditivity of hyperbolic seminorms.
- `Papers.arxiv_2402_06631.hyperbolicClosedBall_subset_closure_sublevel`,
  `Papers.arxiv_2402_06631.hyperbolicOpenBall_subset_closure_sublevel`,
  `Papers.arxiv_2402_06631.hyperbolicClosedBall_real_subset_closure_sublevel`: centering and
  scaling of sublevel closures for hyperbolic balls.
- `Papers.arxiv_2402_06631.zabreiko_lemma_exists_bound`,
  `Papers.arxiv_2402_06631.zabreiko_lemma`: Zabreiko's lemma for $\mathrm{F}$-$\mathbb{BC}$
  modules.
- `Papers.arxiv_2402_06631.erratum_ePlus_add_eMinus_ne_zero`,
  `Papers.arxiv_2402_06631.erratum_hnorm_strict_triangle_fails`,
  `Papers.arxiv_2402_06631.erratum_zero_divisor_norm_not_unit`,
  `Papers.arxiv_2402_06631.erratum_open_ball_zero_empty`: genuine-carrier counterexamples for
  Section 1–3 statement discrepancies.

## Source correspondence

- `main.tex` (`arXiv:2402.06631v1`, compiled lines 158–309):
  - Section 1 (ll. 162–189): `bicomplex_units`, `bicomplex_idempotent_props`,
    `bicomplex_idempotent_decomp`, `hyperbolic_habs_eq_self_of_nonneg`, `hyperbolic_strictPos_inv`
  - Section 2 (ll. 192–225): `hyperbolicSeminorm_compLinearMap`,
    `hyperbolicNormedModule_completeSpace_iff`, `summable_of_summable_hnorm`,
    `baire_category_theorem` (Theorem 2.1)
  - Section 3 (ll. 226–309): `hyperbolicSeminorm_continuous_iff_exists_bound` (Lemma 3.1),
    `hyperbolicSeminorm_countable_subadditive_of_continuous`,
    `hyperbolicSeminorm_countable_subadditive_of_tendsto_sum` (Lemma 3.2),
    `hyperbolicClosedBall_subset_closure_sublevel`,
    `hyperbolicOpenBall_subset_closure_sublevel`,
    `hyperbolicClosedBall_real_subset_closure_sublevel` (Theorem 3.3),
    `zabreiko_lemma_exists_bound`, `zabreiko_lemma` (Theorem 3.4)

## Formalization Notes

- Section 1, l. 170 prints $e_1 + e_2 = 0$; the orthogonal idempotents satisfy $e_1 + e_2 = 1$
  (`bicomplex_idempotent_props`, `erratum_ePlus_add_eMinus_ne_zero`).
- Section 1, l. 188 and Section 2, l. 195 print strict `<` in the triangle inequality for
  hyperbolic norms and seminorms; non-strict `≤` is required
  (`erratum_hnorm_strict_triangle_fails`).
- Section 3, l. 235 (proof of Lemma 3.1) negates a universal $\le$-bound as strict `>` and divides
  by $\|x_n\|_{\mathbb{D}}$ for $x_n \neq 0$, and l. 267 (proof of Theorem 3.3) divides by
  $\delta$; in $\mathbb{D}$, $\le$ is not total and nonzero elements on the null lines have
  non-invertible hyperbolic norms (`erratum_zero_divisor_norm_not_unit`), repaired via
  `SplitComplex.pseudoInv`.
- Section 3, l. 252 (Theorem 3.3) writes half-open notation $B[0, \delta r)$ while proving and
  using the closed-ball inclusion $B[0, \delta r] \subseteq \overline{V_{\delta \alpha}}$; at
  $\delta = 0$, $0 \in B_{\mathbb{D}}[0, 0]$ whereas $B_{\mathbb{D}}(0, 0) = \emptyset$
  (`erratum_open_ball_zero_empty`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06631

open PaperLib
open Filter Topology HyperbolicNormedModule
open scoped SplitComplexOrder

/-! ### 1. Bicomplex and hyperbolic algebraic foundations (Sections 1–2) -/

/-- Multiplication and commutation relations for the imaginary units $i, j$ and hyperbolic unit
$k = i j$ in $\mathbb{BC}$: $i^2 = -1$, $j^2 = -1$, $k^2 = 1$, $i j = j i = k$, $i k = -j$,
$j k = -i$, and every $Z \in \mathbb{BC}$ splits as $w_1 + w_2 j$ with $w_1, w_2 \in
\mathbb{C}(i)$. -/
theorem bicomplex_units :
    Bicomplex.ofComplexIReal Complex.I = (Bicomplex.i : Bicomplex ℝ) ∧
      (Bicomplex.i : Bicomplex ℝ) ^ 2 = -1 ∧
      (Bicomplex.j : Bicomplex ℝ) ^ 2 = -1 ∧
      (Bicomplex.ij : Bicomplex ℝ) ^ 2 = 1 ∧
      (Bicomplex.i : Bicomplex ℝ) * Bicomplex.j = Bicomplex.ij ∧
      (Bicomplex.j : Bicomplex ℝ) * Bicomplex.i = Bicomplex.ij ∧
      (Bicomplex.i : Bicomplex ℝ) * Bicomplex.ij = -Bicomplex.j ∧
      (Bicomplex.j : Bicomplex ℝ) * Bicomplex.ij = -Bicomplex.i ∧
      (∀ Z : Bicomplex ℝ, ∃ w₁ w₂ : ℂ,
        Z = Bicomplex.ofComplexIReal w₁ + Bicomplex.ofComplexIReal w₂ * Bicomplex.j) := by
  refine ⟨by ext <;> simp,
    by rw [sq, Bicomplex.i_mul_i],
    by rw [sq, Bicomplex.j_mul_j],
    by rw [sq, Bicomplex.ij_mul_ij],
    Bicomplex.i_mul_j, Bicomplex.j_mul_i, Bicomplex.i_mul_ij, Bicomplex.j_mul_ij,
    fun Z ↦ ⟨⟨Z.re, Z.imI⟩, ⟨Z.imJ, Z.imIJ⟩, by ext <;> simp⟩⟩

/-- Fundamental idempotent identities $e_1^2 = e_1$, $e_2^2 = e_2$, $e_1 + e_2 = 1$, $e_1 e_2 = 0$,
hyperbolic embedding compatibility, and $\mathbb{C}(i)$-linear independence of $\{e_1, e_2\}$ in
$\mathbb{BC}$. -/
theorem bicomplex_idempotent_props :
    (Bicomplex.ePlus : Bicomplex ℝ) * Bicomplex.ePlus = Bicomplex.ePlus ∧
      (Bicomplex.eMinus : Bicomplex ℝ) * Bicomplex.eMinus = Bicomplex.eMinus ∧
      (Bicomplex.ePlus : Bicomplex ℝ) + Bicomplex.eMinus = 1 ∧
      (Bicomplex.ePlus : Bicomplex ℝ) * Bicomplex.eMinus = 0 ∧
      Bicomplex.coeHyperbolic SplitComplex.ePlus = Bicomplex.ePlus ∧
      Bicomplex.coeHyperbolic SplitComplex.eMinus = Bicomplex.eMinus ∧
      (∀ c₁ c₂ : ℂ,
        Bicomplex.ofComplexIReal c₁ * Bicomplex.ePlus +
          Bicomplex.ofComplexIReal c₂ * Bicomplex.eMinus = 0 →
        c₁ = 0 ∧ c₂ = 0) :=
  ⟨Bicomplex.isIdempotentElem_ePlus.eq, Bicomplex.isIdempotentElem_eMinus.eq,
    Bicomplex.ePlus_add_eMinus, Bicomplex.ePlus_mul_eMinus,
    Bicomplex.coeHyperbolic_ePlus, Bicomplex.coeHyperbolic_eMinus,
    fun _ _ h ↦ Bicomplex.peirce_linear_independent h⟩

/-- Every bicomplex number $Z \in \mathbb{BC}$ decomposes uniquely into idempotent coordinates as
$Z = z_1 e_1 + z_2 e_2$, with $\mathbb{D}^+$-valued hyperbolic modulus
$|Z|_k = |z_1| e_1 + |z_2| e_2$. -/
theorem bicomplex_idempotent_decomp (Z : Bicomplex ℝ) :
    Z = Bicomplex.ofComplexIReal Z.peircePlus * Bicomplex.ePlus +
        Bicomplex.ofComplexIReal Z.peirceMinus * Bicomplex.eMinus ∧
      (∃! p : ℂ × ℂ,
        Z = Bicomplex.ofComplexIReal p.1 * Bicomplex.ePlus +
          Bicomplex.ofComplexIReal p.2 * Bicomplex.eMinus) ∧
      Z.hmod = ‖Z.peircePlus‖ • SplitComplex.ePlus + ‖Z.peirceMinus‖ • SplitComplex.eMinus :=
  ⟨Bicomplex.eq_peircePlus_mul_ePlus_add_peirceMinus_mul_eMinus Z,
    Bicomplex.exists_unique_peirce_idempotent Z, Bicomplex.hmod_def Z⟩

/-- Every positive hyperbolic number $\alpha \in \mathbb{D}^+$ equals its own hyperbolic modulus
in both $\mathbb{D}$ and $\mathbb{BC}$. -/
theorem hyperbolic_habs_eq_self_of_nonneg {α : SplitComplex ℝ} (hα : 0 ≤ α) :
    SplitComplex.habs α = α ∧ Bicomplex.hmod (Bicomplex.coeHyperbolic α) = α :=
  ⟨SplitComplex.habs_of_nonneg hα, Bicomplex.hmod_coeHyperbolic_of_nonneg hα⟩

/-- For any strictly positive hyperbolic number $0 \prec \alpha$, both idempotent coordinates are
strictly positive, its multiplicative inverse has idempotent decomposition
$\alpha^{-1} = \alpha_1^{-1} e_1 + \alpha_2^{-1} e_2$, remains strictly positive, and satisfies
$\alpha \alpha^{-1} = 1$. -/
theorem hyperbolic_strictPos_inv {α : SplitComplex ℝ} (hα : (0 : SplitComplex ℝ) ≺ α) :
    0 < α.idempPlus ∧
      0 < α.idempMinus ∧
      Ring.inverse α = α.idempPlus⁻¹ • SplitComplex.ePlus +
        α.idempMinus⁻¹ • SplitComplex.eMinus ∧
      (0 : SplitComplex ℝ) ≺ Ring.inverse α ∧
      α * Ring.inverse α = 1 := by
  have hu : IsUnit α :=
    (SplitComplex.isUnit_iff_strictPos_of_nonneg (SplitComplex.le_of_strictLt hα)).mpr hα
  have hpos := (SplitComplex.strictLt_iff).mp hα
  rw [SplitComplex.idempPlus_zero, SplitComplex.idempMinus_zero] at hpos
  exact ⟨hpos.1, hpos.2, SplitComplex.ringInverse_eq_of_isUnit hu,
    SplitComplex.strictPos_ringInverse hα, Ring.mul_inverse_cancel α hu⟩

/-- Pulling back the hyperbolic norm on $Y$ along a $\mathbb{BC}$-linear map $T : X \to Y$ yields
the hyperbolic seminorm $p_{\mathbb{D}}(x) = \|T x\|_{\mathbb{D}, Y}$ on $X$. -/
theorem hyperbolicSeminorm_compLinearMap {X Y : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]
    [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]
    (T : X →ₗ[Bicomplex ℝ] Y) (x : X) :
    ((hnormSeminorm Y).compLinearMap T) x = hnorm (T x) := by
  rw [HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply]

/-- A hyperbolic normed $\mathbb{BC}$-module is complete ($\mathrm{F}$-$\mathbb{BC}$ module) if and
only if every Cauchy sequence with respect to the hyperbolic norm converges. -/
theorem hyperbolicNormedModule_completeSpace_iff {X : Type*} [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] :
    CompleteSpace X ↔
      ∀ u : ℕ → X,
        (∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε →
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hnorm (u m - u n) ≺ ε) →
        ∃ x : X, ∀ ε : SplitComplex ℝ, (0 : SplitComplex ℝ) ≺ ε →
          ∀ᶠ n in atTop, hnorm (u n - x) ≺ ε :=
  completeSpace_iff_hyperbolicCauchy

/-- In a complete hyperbolic normed $\mathbb{BC}$-module ($\mathrm{F}$-$\mathbb{BC}$ module),
every $\mathbb{D}$-absolutely summable series is summable and satisfies the countable triangle
inequality $\|\sum_{n=0}^\infty x_n\|_{\mathbb{D}} \le \sum_{n=0}^\infty \|x_n\|_{\mathbb{D}}$.
-/
theorem summable_of_summable_hnorm {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [CompleteSpace X] {x : ℕ → X}
    (hx : Summable (fun n ↦ hnorm (x n))) :
    Summable x ∧ hnorm (∑' n, x n) ≤ ∑' n, hnorm (x n) := by
  obtain ⟨s, hs, hle⟩ := hasSum_of_summable_hnorm hx
  exact ⟨hs.summable, hs.tsum_eq.symm ▸ hle⟩

/-! ### 2. Baire category theorem for $\mathrm{F}$-$\mathbb{BC}$ modules (Section 2) -/

/-- Baire category theorem for complete hyperbolic normed $\mathbb{BC}$-modules: the countable
intersection of open dense subsets of an $\mathrm{F}$-$\mathbb{BC}$ module is dense. -/
theorem baire_category_theorem {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [CompleteSpace X] {U : ℕ → Set X}
    (hU_open : ∀ n, IsOpen (U n)) (hU_dense : ∀ n, Dense (U n)) :
    Dense (⋂ n : ℕ, U n) := fun x ↦
  (mem_closure_iff_nhds_basis (nhds_basis_hyperbolicOpenBall x)).mpr fun r hr ↦
    let ⟨y, hy_ball, hy_U⟩ :=
      (dense_iInter_of_isOpen_nat hU_open hU_dense).inter_open_nonempty (hyperbolicOpenBall x r)
        (isOpen_hyperbolicOpenBall x r) ⟨x, by simpa [mem_hyperbolicOpenBall] using hr⟩
    ⟨y, hy_U, hy_ball⟩

/-! ### 3. Continuity, countable subadditivity, and ball centering/scaling (Section 3) -/

/-- A hyperbolic seminorm $p_{\mathbb{D}}$ on a hyperbolic normed $\mathbb{BC}$-module $X$ is
continuous if and only if there exists $\alpha \in \mathbb{D}^+$ such that
$p_{\mathbb{D}}(x) \le \alpha \|x\|_{\mathbb{D}}$ for all $x \in X$. -/
theorem hyperbolicSeminorm_continuous_iff_exists_bound {X : Type*} [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] (p : HyperbolicSeminorm X) :
    Continuous p ↔ ∃ α : SplitComplex ℝ, 0 ≤ α ∧ ∀ x : X, p x ≤ α * hnorm x :=
  p.continuous_iff_exists_bound

/-- Every continuous hyperbolic seminorm on a hyperbolic normed $\mathbb{BC}$-module is countably
subadditive on convergent series whose seminorm series converges in $\mathbb{D}$. -/
theorem hyperbolicSeminorm_countable_subadditive_of_continuous {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module (Bicomplex ℝ) X] (p : HyperbolicSeminorm X) (hp : Continuous p)
    {x : ℕ → X} {s : X} (hs : HasSum x s) (hsum : Summable (fun n ↦ p (x n))) :
    p s ≤ ∑' n, p (x n) :=
  p.countable_subadditive_of_continuous hp hs hsum

/-- Sequential partial-sum form of countable subadditivity for continuous hyperbolic seminorms. -/
theorem hyperbolicSeminorm_countable_subadditive_of_tendsto_sum {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module (Bicomplex ℝ) X] (p : HyperbolicSeminorm X) (hp : Continuous p)
    {x : ℕ → X} {s : X} (hs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, x n) atTop (𝓝 s))
    (hsum : Summable (fun n ↦ p (x n))) :
    p s ≤ ∑' n, p (x n) := by
  have hlim₁ : Tendsto (fun N ↦ p (∑ n ∈ Finset.range N, x n)) atTop (𝓝 (p s)) :=
    hp.continuousAt.tendsto.comp hs
  have hlim₂ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, p (x n)) atTop (𝓝 (∑' n, p (x n))) :=
    hsum.hasSum.tendsto_sum_nat
  exact SplitComplex.le_of_tendsto_le hlim₁ hlim₂
    (Eventually.of_forall fun N ↦ p.map_sum_le (Finset.range N) x)

private lemma hyperbolicClosedBall_zero_subset_closure_sublevel {X : Type*}
    [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
    {p : HyperbolicSeminorm X} {a : X} {α r : SplitComplex ℝ}
    (hsub : hyperbolicClosedBall a r ⊆ closure {x : X | p x ≤ α}) :
    hyperbolicClosedBall (0 : X) r ⊆ closure {x : X | p x ≤ α} := by
  intro y hy
  rw [mem_hyperbolicClosedBall, sub_zero] at hy
  have hya : y + a ∈ closure {z : X | p z ≤ α} :=
    hsub (mem_hyperbolicClosedBall.mpr (by simpa [add_sub_cancel_right] using hy))
  have hnya : -y + a ∈ closure {z : X | p z ≤ α} :=
    hsub (mem_hyperbolicClosedBall.mpr (by simpa [add_sub_cancel_right] using hy))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu_p, hu_dist⟩ := Metric.mem_closure_iff.mp hya (ε / 2) (half_pos hε)
  obtain ⟨v, hv_p, hv_dist⟩ := Metric.mem_closure_iff.mp hnya (ε / 2) (half_pos hε)
  let halfH : SplitComplex ℝ := algebraMap ℝ (SplitComplex ℝ) (2⁻¹ : ℝ)
  let halfBC : Bicomplex ℝ := Bicomplex.coeHyperbolic halfH
  have hhalf_nonneg : 0 ≤ halfH := SplitComplex.algebraMap_nonneg_iff.mpr (by norm_num)
  refine ⟨halfBC • (u - v), ?_, ?_⟩
  · change p (halfBC • (u - v)) ≤ α
    have hmul_two : halfH * (α + α) = α := by
      refine SplitComplex.ext_idempotent ?_ ?_
      · simp [halfH]; ring
      · simp [halfH]; ring
    calc
      p (halfBC • (u - v)) = Bicomplex.hmod halfBC * p (u - v) := p.map_smul_hmod _ _
      _ = halfH * p (u - v) := by
        rw [Bicomplex.hmod_coeHyperbolic_of_nonneg hhalf_nonneg]
      _ ≤ halfH * (p u + p v) :=
        mul_le_mul_of_nonneg_left (p.map_sub_le u v) hhalf_nonneg
      _ ≤ halfH * (α + α) :=
        mul_le_mul_of_nonneg_left (add_le_add hu_p hv_p) hhalf_nonneg
      _ = α := hmul_two
  · have htwo : halfBC + halfBC = 1 := by
      dsimp only [halfBC, halfH]
      rw [← map_add, ← map_add]
      norm_num
    have hy_eq : y - halfBC • (u - v) = halfBC • (((y + a) - u) - ((-y + a) - v)) := by
      have hdiff : ((y + a) - u) - ((-y + a) - v) = (y + y) - (u - v) := by abel
      have hy2 : halfBC • (y + y) = y := by
        rw [smul_add, ← add_smul, htwo, one_smul]
      rw [hdiff, smul_sub halfBC (y + y) (u - v), hy2]
    have hnorm_half : ‖halfBC‖ = (2⁻¹ : ℝ) := by
      dsimp only [halfBC, halfH]
      rw [Bicomplex.norm_coeHyperbolic, SplitComplex.norm_ofReal, abs_of_pos (by norm_num)]
    rw [dist_eq_norm, hy_eq, norm_eq_norm_hnorm, hnorm_smul,
      Bicomplex.hmod_coeHyperbolic_of_nonneg hhalf_nonneg]
    have hhalf_eq : halfH = (2⁻¹ : ℝ) • (1 : SplitComplex ℝ) := by
      simp [halfH, Algebra.smul_def]
    rw [hhalf_eq, smul_mul_assoc, one_mul, norm_smul, Real.norm_of_nonneg (by norm_num),
      ← norm_eq_norm_hnorm]
    rw [dist_eq_norm] at hu_dist hv_dist
    calc
      (2⁻¹ : ℝ) * ‖((y + a) - u) - ((-y + a) - v)‖
          ≤ (2⁻¹ : ℝ) * (‖(y + a) - u‖ + ‖(-y + a) - v‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ < (2⁻¹ : ℝ) * (ε / 2 + ε / 2) :=
        mul_lt_mul_of_pos_left (add_lt_add hu_dist hv_dist) (by norm_num)
      _ = ε / 2 := by ring
      _ < ε := half_lt_self hε

/-- If a closed hyperbolic ball $B_{\mathbb{D}}[a, r]$ ($r \in \mathbb{D}^+$) is contained in the
closure of the sublevel set $\{x \in X \mid p_{\mathbb{D}}(x) \le \alpha\}$, then for every
$\delta \in \mathbb{D}^+$ (including zero divisors) the centered closed ball
$B_{\mathbb{D}}[0, \delta r]$ is contained in the closure of
$\{x \in X \mid p_{\mathbb{D}}(x) \le \delta \alpha\}$. -/
theorem hyperbolicClosedBall_subset_closure_sublevel {X : Type*} [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] {p : HyperbolicSeminorm X} {a : X}
    {α r : SplitComplex ℝ} (hr : 0 ≤ r)
    (hsub : hyperbolicClosedBall a r ⊆ closure {x : X | p x ≤ α})
    {δ : SplitComplex ℝ} (hδ : 0 ≤ δ) :
    hyperbolicClosedBall (0 : X) (δ * r) ⊆ closure {x : X | p x ≤ δ * α} := by
  have hzero := hyperbolicClosedBall_zero_subset_closure_sublevel hsub
  intro x hx
  rw [mem_hyperbolicClosedBall, sub_zero] at hx
  let y : X := Bicomplex.coeHyperbolic (SplitComplex.pseudoInv δ) • x
  have hy_ball : y ∈ hyperbolicClosedBall (0 : X) r := by
    rw [mem_hyperbolicClosedBall, sub_zero]
    dsimp only [y]
    rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg (SplitComplex.pseudoInv_nonneg δ)]
    calc
      SplitComplex.pseudoInv δ * hnorm x
          ≤ SplitComplex.pseudoInv δ * (δ * r) :=
        mul_le_mul_of_nonneg_left hx (SplitComplex.pseudoInv_nonneg δ)
      _ = (SplitComplex.pseudoInv δ * δ) * r := (mul_assoc _ _ _).symm
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (SplitComplex.pseudoInv_mul_le_one hδ) hr
      _ = r := one_mul r
  have hy_cl : y ∈ closure {z : X | p z ≤ α} := hzero hy_ball
  set γ : SplitComplex ℝ := δ * SplitComplex.pseudoInv δ
  have he₁ : (Bicomplex.coeHyperbolic γ * Bicomplex.ePlus) • x =
      (Bicomplex.ePlus : Bicomplex ℝ) • x := by
    by_cases h1 : 0 < δ.idempPlus
    · have hγ : γ.idempPlus = 1 := by
        simpa [γ, mul_comm] using SplitComplex.idempPlus_pseudoInv_mul_of_pos h1
      have hmul : Bicomplex.coeHyperbolic γ * Bicomplex.ePlus = Bicomplex.ePlus :=
        Bicomplex.ext_peirce (by simp [hγ]) (by simp)
      rw [hmul]
    · have hδ1 : δ.idempPlus = 0 :=
        le_antisymm (not_lt.mp h1) (SplitComplex.nonneg_iff.mp hδ).1
      have hx1_le : hnorm₁ x ≤ 0 := by
        have hle := (SplitComplex.le_def.mp hx).1
        simpa [← hnorm₁_def, hδ1] using hle
      have hx1 : hnorm₁ x = 0 := le_antisymm hx1_le (hnorm₁_nonneg x)
      have he0 : (Bicomplex.ePlus : Bicomplex ℝ) • x = 0 := by
        rw [← hnorm_eq_zero_iff, hnorm_smul, Bicomplex.hmod_ePlus]
        exact SplitComplex.ext_idempotent (by simp [← hnorm₁_def, hx1]) (by simp)
      rw [mul_smul, he0, smul_zero]
  have he₂ : (Bicomplex.coeHyperbolic γ * Bicomplex.eMinus) • x =
      (Bicomplex.eMinus : Bicomplex ℝ) • x := by
    by_cases h2 : 0 < δ.idempMinus
    · have hγ : γ.idempMinus = 1 := by
        simpa [γ, mul_comm] using SplitComplex.idempMinus_pseudoInv_mul_of_pos h2
      have hmul : Bicomplex.coeHyperbolic γ * Bicomplex.eMinus = Bicomplex.eMinus :=
        Bicomplex.ext_peirce (by simp) (by simp [hγ])
      rw [hmul]
    · have hδ2 : δ.idempMinus = 0 :=
        le_antisymm (not_lt.mp h2) (SplitComplex.nonneg_iff.mp hδ).2
      have hx2_le : hnorm₂ x ≤ 0 := by
        have hle := (SplitComplex.le_def.mp hx).2
        simpa [← hnorm₂_def, hδ2] using hle
      have hx2 : hnorm₂ x = 0 := le_antisymm hx2_le (hnorm₂_nonneg x)
      have he0 : (Bicomplex.eMinus : Bicomplex ℝ) • x = 0 := by
        rw [← hnorm_eq_zero_iff, hnorm_smul, Bicomplex.hmod_eMinus]
        exact SplitComplex.ext_idempotent (by simp) (by simp [← hnorm₂_def, hx2])
      rw [mul_smul, he0, smul_zero]
  have hx_eq : Bicomplex.coeHyperbolic δ • y = x := by
    dsimp only [y]
    rw [← mul_smul, ← map_mul]
    calc
      Bicomplex.coeHyperbolic γ • x
          = (Bicomplex.coeHyperbolic γ *
              ((Bicomplex.ePlus : Bicomplex ℝ) + Bicomplex.eMinus)) • x := by
            rw [Bicomplex.ePlus_add_eMinus, mul_one]
      _ = (Bicomplex.coeHyperbolic γ * Bicomplex.ePlus) • x +
            (Bicomplex.coeHyperbolic γ * Bicomplex.eMinus) • x := by
            rw [mul_add, add_smul]
      _ = (Bicomplex.ePlus : Bicomplex ℝ) • x + (Bicomplex.eMinus : Bicomplex ℝ) • x := by
            rw [he₁, he₂]
      _ = x := by rw [← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
  let f : X → X := fun z ↦ Bicomplex.coeHyperbolic δ • z
  have hf_cont : Continuous f := continuous_const_smul_bicomplex (Bicomplex.coeHyperbolic δ)
  have hf_mem : f y ∈ closure (f '' {z : X | p z ≤ α}) :=
    image_closure_subset_closure_image hf_cont ⟨y, hy_cl, rfl⟩
  have hf_sub : f '' {z : X | p z ≤ α} ⊆ {z : X | p z ≤ δ * α} := by
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [f]
    rw [Set.mem_ofPred_eq, p.map_smul_hmod, Bicomplex.hmod_coeHyperbolic_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left hz hδ
  rw [← hx_eq]
  exact closure_mono hf_sub hf_mem

/-- Open-ball corollary of `hyperbolicClosedBall_subset_closure_sublevel`: if
$B_{\mathbb{D}}[a, r] \subseteq \overline{\{x \mid p_{\mathbb{D}}(x) \le \alpha\}}$ with
$r \in \mathbb{D}^+$, then for every $\delta \in \mathbb{D}^+$,
$B_{\mathbb{D}}(0, \delta r) \subseteq
\overline{\{x \mid p_{\mathbb{D}}(x) \le \delta \alpha\}}$. -/
theorem hyperbolicOpenBall_subset_closure_sublevel {X : Type*} [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] {p : HyperbolicSeminorm X} {a : X}
    {α r : SplitComplex ℝ} (hr : 0 ≤ r)
    (hsub : hyperbolicClosedBall a r ⊆ closure {x : X | p x ≤ α})
    {δ : SplitComplex ℝ} (hδ : 0 ≤ δ) :
    hyperbolicOpenBall (0 : X) (δ * r) ⊆ closure {x : X | p x ≤ δ * α} := fun _ hx ↦
  hyperbolicClosedBall_subset_closure_sublevel hr hsub hδ
    (mem_hyperbolicClosedBall.mpr (SplitComplex.le_of_strictLt (mem_hyperbolicOpenBall.mp hx)))

/-- Real-scalar specialization of `hyperbolicClosedBall_subset_closure_sublevel` for non-negative
real parameters $r, \delta \ge 0$ and real threshold $\alpha$. -/
theorem hyperbolicClosedBall_real_subset_closure_sublevel {X : Type*} [NormedAddCommGroup X]
    [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X] {p : HyperbolicSeminorm X} {a : X}
    {α r : ℝ} (hr : 0 ≤ r)
    (hsub : hyperbolicClosedBall a (algebraMap ℝ (SplitComplex ℝ) r) ⊆
      closure {x : X | p x ≤ algebraMap ℝ (SplitComplex ℝ) α})
    {δ : ℝ} (hδ : 0 ≤ δ) :
    hyperbolicClosedBall (0 : X) (algebraMap ℝ (SplitComplex ℝ) (δ * r)) ⊆
      closure {x : X | p x ≤ algebraMap ℝ (SplitComplex ℝ) (δ * α)} := by
  rw [map_mul, map_mul]
  exact hyperbolicClosedBall_subset_closure_sublevel
    (SplitComplex.algebraMap_nonneg_iff.mpr hr) hsub (SplitComplex.algebraMap_nonneg_iff.mpr hδ)

/-! ### 4. Zabreiko's Lemma for $\mathrm{F}$-$\mathbb{BC}$ modules (Section 3) -/

private lemma hasSum_mul_right_splitComplex {u : ℕ → SplitComplex ℝ} {s : SplitComplex ℝ}
    (hu : HasSum u s) (c : SplitComplex ℝ) :
    HasSum (fun n ↦ u n * c) (s * c) :=
  hu.mul_right c

private lemma hasSum_smul_real_splitComplex {u : ℕ → SplitComplex ℝ} {s : SplitComplex ℝ}
    (hu : HasSum u s) (r : ℝ) :
    HasSum (fun n ↦ r • u n) (r • s) :=
  hu.const_smul r

/-- Quantitative form of Zabreiko's lemma: every countably subadditive hyperbolic seminorm on a
complete hyperbolic normed $\mathbb{BC}$-module ($\mathrm{F}$-$\mathbb{BC}$ module) admits a
uniform bound $p_{\mathbb{D}}(x) \le \alpha \|x\|_{\mathbb{D}}$ with $\alpha \in \mathbb{D}^+$. -/
theorem zabreiko_lemma_exists_bound {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [CompleteSpace X] (p : HyperbolicSeminorm X)
    (hp : ∀ (u : ℕ → X) (s : X), HasSum u s → Summable (fun n ↦ p (u n)) →
      p s ≤ ∑' n, p (u n)) :
    ∃ α : SplitComplex ℝ, 0 ≤ α ∧ ∀ x : X, p x ≤ α * hnorm x := by
  let V : ℕ → Set X := fun n ↦
    {x : X | p x ≤ algebraMap ℝ (SplitComplex ℝ) ((n : ℝ) + 1)}
  have hcov : (⋂ n : ℕ, (closure (V n))ᶜ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (SplitComplex.idempMaxNorm (p x))
    have hpx : p x ≤ algebraMap ℝ (SplitComplex ℝ) ((n : ℝ) + 1) := by
      have h1 := SplitComplex.le_algebraMap_idempMaxNorm (p x)
      rw [SplitComplex.habs_of_nonneg (p.apply_nonneg x)] at h1
      exact h1.trans (SplitComplex.algebraMap_mono (by linarith))
    exact Set.mem_iInter.mp hx n (subset_closure hpx)
  have hex_not_dense : ∃ n₀ : ℕ, ¬ Dense ((closure (V n₀))ᶜ) := by
    by_contra h_all
    push Not at h_all
    have hd := baire_category_theorem (fun n ↦ isClosed_closure.isOpen_compl) h_all
    have hne : (⋂ n : ℕ, (closure (V n))ᶜ).Nonempty := hd.nonempty
    rw [hcov] at hne
    exact Set.not_nonempty_empty hne
  obtain ⟨n₀, hn₀⟩ := hex_not_dense
  have hex_a : ∃ a : X, a ∉ closure ((closure (V n₀))ᶜ) := by
    by_contra hall
    push Not at hall
    exact hn₀ hall
  obtain ⟨a, ha⟩ := hex_a
  have hopen_compl : IsOpen ((closure ((closure (V n₀))ᶜ))ᶜ) := isClosed_closure.isOpen_compl
  obtain ⟨R, hR, hballR⟩ := Metric.mem_nhds_iff.mp (hopen_compl.mem_nhds ha)
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR
  let m : ℝ := (n₀ : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  let rH : SplitComplex ℝ := algebraMap ℝ (SplitComplex ℝ) r
  let mH : SplitComplex ℝ := algebraMap ℝ (SplitComplex ℝ) m
  have hrH_nonneg : 0 ≤ rH := SplitComplex.algebraMap_nonneg_iff.mpr hr_pos.le
  have hrH_strict : (0 : SplitComplex ℝ) ≺ rH := SplitComplex.strictPos_algebraMap_iff.mpr hr_pos
  have hsub_base : hyperbolicClosedBall a rH ⊆ closure {z : X | p z ≤ mH} := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall a r :=
      hyperbolicClosedBall_algebraMap_subset_closedBall a r hz
    have hz_b : z ∈ Metric.ball a R :=
      Metric.closedBall_subset_ball (half_lt_self hR) hz_cb
    have hz_not_cl : z ∉ closure ((closure (V n₀))ᶜ) := hballR hz_b
    have hz_not_compl : z ∉ (closure (V n₀))ᶜ :=
      fun h ↦ hz_not_cl (subset_closure h)
    exact not_not.mp hz_not_compl
  let α : SplitComplex ℝ := algebraMap ℝ (SplitComplex ℝ) (m / r)
  refine ⟨α, SplitComplex.algebraMap_nonneg_iff.mpr (div_nonneg hm_pos.le hr_pos.le), fun x ↦ ?_⟩
  refine SplitComplex.le_of_forall_strictPos_add_le fun ε hε ↦ ?_
  let δ : ℕ → SplitComplex ℝ := fun k ↦
    match k with
    | 0 => r⁻¹ • hnorm x
    | n + 1 => m⁻¹ • (((2 : ℝ)⁻¹ ^ (n + 1)) • ε)
  have hδ_strict_succ : ∀ n : ℕ, (0 : SplitComplex ℝ) ≺ δ (n + 1) := fun n ↦
    (SplitComplex.strictPos_smul_iff (inv_pos.mpr hm_pos)).mpr
      (SplitComplex.strictPos_dyadic_term hε n)
  have hδ_nonneg : ∀ k : ℕ, 0 ≤ δ k := by
    intro k
    cases k with
    | zero =>
      dsimp only [δ]
      rw [SplitComplex.nonneg_iff, SplitComplex.idempPlus_smul, SplitComplex.idempMinus_smul,
        ← hnorm₁_def, ← hnorm₂_def]
      exact ⟨mul_nonneg (inv_nonneg.mpr hr_pos.le) (hnorm₁_nonneg x),
        mul_nonneg (inv_nonneg.mpr hr_pos.le) (hnorm₂_nonneg x)⟩
    | succ n => exact SplitComplex.le_of_strictLt (hδ_strict_succ n)
  have hu₀_mem : x ∈ hyperbolicClosedBall (0 : X) (δ 0 * rH) := by
    rw [mem_hyperbolicClosedBall, sub_zero]
    have hmul : δ 0 * rH = hnorm x := by
      dsimp only [δ, rH]
      refine SplitComplex.ext_idempotent ?_ ?_ <;>
        simp only [SplitComplex.idempPlus_mul, SplitComplex.idempMinus_mul,
          SplitComplex.idempPlus_smul, SplitComplex.idempMinus_smul,
          SplitComplex.idempPlus_algebraMap, SplitComplex.idempMinus_algebraMap] <;>
        rw [mul_right_comm, inv_mul_cancel₀ hr_pos.ne', one_mul]
    rw [hmul]
  have hstep_ex : ∀ (k : ℕ) (u : {u : X // u ∈ hyperbolicClosedBall (0 : X) (δ k * rH)}),
      ∃ z : X, p z ≤ δ k * mH ∧
        u.1 - z ∈ hyperbolicClosedBall (0 : X) (δ (k + 1) * rH) := by
    intro k u
    have hu_cl : u.1 ∈ closure {z : X | p z ≤ δ k * mH} :=
      hyperbolicClosedBall_subset_closure_sublevel hrH_nonneg hsub_base (hδ_nonneg k) u.2
    have hrad_pos : (0 : SplitComplex ℝ) ≺ δ (k + 1) * rH :=
      SplitComplex.mul_strictPos (hδ_strict_succ k) hrH_strict
    have hu_in_open : u.1 ∈ hyperbolicOpenBall u.1 (δ (k + 1) * rH) := by
      simpa [mem_hyperbolicOpenBall] using hrad_pos
    obtain ⟨z, hz_open, hz_p⟩ :=
      mem_closure_iff.mp hu_cl _ (isOpen_hyperbolicOpenBall u.1 _) hu_in_open
    refine ⟨z, hz_p, ?_⟩
    rw [mem_hyperbolicClosedBall, sub_zero, ← hnorm_neg, neg_sub]
    exact SplitComplex.le_of_strictLt (mem_hyperbolicOpenBall.mp hz_open)
  let state : ∀ k : ℕ, {u : X // u ∈ hyperbolicClosedBall (0 : X) (δ k * rH)} :=
    Nat.rec ⟨x, hu₀_mem⟩ fun k u ↦
      ⟨u.1 - Classical.choose (hstep_ex k u), (Classical.choose_spec (hstep_ex k u)).2⟩
  let z : ℕ → X := fun k ↦ Classical.choose (hstep_ex k (state k))
  have hz_p : ∀ k : ℕ, p (z k) ≤ δ k * mH :=
    fun k ↦ (Classical.choose_spec (hstep_ex k (state k))).1
  have hstate_succ : ∀ k : ℕ, (state (k + 1)).1 = (state k).1 - z k := fun _ ↦ rfl
  have hz_eq_sub : ∀ k : ℕ, z k = (state k).1 - (state (k + 1)).1 := fun k ↦ by
    rw [hstate_succ k, sub_sub_cancel]
  have hstate_bound : ∀ k : ℕ, hnorm (state k).1 ≤ δ k * rH := fun k ↦ by
    have hk := (state k).2
    rwa [mem_hyperbolicClosedBall, sub_zero] at hk
  have hδ_succ_sum : HasSum (fun n : ℕ ↦ δ (n + 1)) (m⁻¹ • ε) :=
    hasSum_smul_real_splitComplex (SplitComplex.hasSum_dyadic ε) m⁻¹
  have hδ_sum : HasSum δ (δ 0 + m⁻¹ • ε) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, add_comm] using hδ_succ_sum
  have hδr_sum : HasSum (fun k ↦ δ k * rH) ((δ 0 + m⁻¹ • ε) * rH) :=
    hasSum_mul_right_splitComplex hδ_sum rH
  have hδr_succ_sum : HasSum (fun k ↦ δ (k + 1) * rH) ((m⁻¹ • ε) * rH) :=
    hasSum_mul_right_splitComplex hδ_succ_sum rH
  have hz_hnorm_summable : Summable (fun k ↦ hnorm (z k)) := by
    refine SplitComplex.summable_of_le_of_nonneg (fun k ↦ hnorm_nonneg (z k)) (fun k ↦ ?_)
      (hδr_sum.add hδr_succ_sum).summable
    rw [hz_eq_sub k, sub_eq_add_neg]
    exact (hnorm_add_le _ _).trans
      (by simpa using add_le_add (hstate_bound k) (hstate_bound (k + 1)))
  obtain ⟨hz_summable, _⟩ := summable_of_summable_hnorm hz_hnorm_summable
  have hpartial : ∀ N : ℕ, (∑ k ∈ Finset.range N, z k) = x - (state N).1 := by
    intro N
    induction N with
    | zero => simp [state]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hz_eq_sub N]
      abel
  have hstate_tendsto : Tendsto (fun N : ℕ ↦ (state N).1) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    have hgeom :
        Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ (n + 1)) * ‖m⁻¹ • (ε * rH)‖) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).mul_const ‖m⁻¹ • (ε * rH)‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    rw [sub_zero, norm_eq_norm_hnorm]
    have hle_n := SplitComplex.norm_le_norm_of_nonneg_of_le
      (hnorm_nonneg (state (n + 1)).1) (hstate_bound (n + 1))
    have hδ_norm : ‖δ (n + 1) * rH‖ = ((2 : ℝ)⁻¹ ^ (n + 1)) * ‖m⁻¹ • (ε * rH)‖ := by
      have h_eq : δ (n + 1) * rH = ((2 : ℝ)⁻¹ ^ (n + 1)) • (m⁻¹ • (ε * rH)) := by
        dsimp only [δ]
        ext <;> simp <;> ring
      rw [h_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hle_n.trans_eq hδ_norm
  have hsum_tendsto : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, z k) atTop (𝓝 x) := by
    have hlim : Tendsto (fun N : ℕ ↦ x - (state N).1) atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub hstate_tendsto
    simpa [sub_zero, ← hpartial] using hlim
  have hx_eq_tsum : ∑' k, z k = x :=
    tendsto_nhds_unique hz_summable.hasSum.tendsto_sum_nat hsum_tendsto
  have hz_hasSum : HasSum z x := hx_eq_tsum ▸ hz_summable.hasSum
  have hδm_sum : HasSum (fun k ↦ δ k * mH) (α * hnorm x + ε) := by
    have h1 := hasSum_mul_right_splitComplex hδ_sum mH
    have hrhs : (δ 0 + m⁻¹ • ε) * mH = α * hnorm x + ε := by
      dsimp only [δ, mH, α]
      refine SplitComplex.ext_idempotent ?_ ?_
      · simp only [SplitComplex.idempPlus_mul, SplitComplex.idempPlus_add,
          SplitComplex.idempPlus_smul, SplitComplex.idempPlus_algebraMap, add_mul, div_eq_mul_inv]
        calc
          r⁻¹ * (hnorm x).idempPlus * m + m⁻¹ * ε.idempPlus * m
              = m * r⁻¹ * (hnorm x).idempPlus + m⁻¹ * m * ε.idempPlus := by ring
          _ = m * r⁻¹ * (hnorm x).idempPlus + ε.idempPlus := by
              rw [inv_mul_cancel₀ hm_pos.ne', one_mul]
      · simp only [SplitComplex.idempMinus_mul, SplitComplex.idempMinus_add,
          SplitComplex.idempMinus_smul, SplitComplex.idempMinus_algebraMap, add_mul, div_eq_mul_inv]
        calc
          r⁻¹ * (hnorm x).idempMinus * m + m⁻¹ * ε.idempMinus * m
              = m * r⁻¹ * (hnorm x).idempMinus + m⁻¹ * m * ε.idempMinus := by ring
          _ = m * r⁻¹ * (hnorm x).idempMinus + ε.idempMinus := by
              rw [inv_mul_cancel₀ hm_pos.ne', one_mul]
    rwa [hrhs] at h1
  have hpz_summable : Summable (fun k ↦ p (z k)) :=
    SplitComplex.summable_of_le_of_nonneg (fun k ↦ p.apply_nonneg (z k)) hz_p hδm_sum.summable
  calc
    p x ≤ ∑' k, p (z k) := hp z x hz_hasSum hpz_summable
    _ ≤ ∑' k, (δ k * mH) :=
      SplitComplex.tsum_le_tsum_of_nonneg (fun k ↦ p.apply_nonneg (z k)) hz_p hδm_sum.summable
    _ = α * hnorm x + ε := hδm_sum.tsum_eq

/-- Zabreiko's lemma for complete hyperbolic normed $\mathbb{BC}$-modules: every countably
subadditive hyperbolic seminorm on an $\mathrm{F}$-$\mathbb{BC}$ module is continuous. -/
theorem zabreiko_lemma {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [HyperbolicNormedModule X] [CompleteSpace X] (p : HyperbolicSeminorm X)
    (hp : ∀ (u : ℕ → X) (s : X), HasSum u s → Summable (fun n ↦ p (u n)) →
      p s ≤ ∑' n, p (u n)) :
    Continuous p :=
  (hyperbolicSeminorm_continuous_iff_exists_bound p).mpr (zabreiko_lemma_exists_bound p hp)

/-! ### 5. Section 1–3 statement discrepancy counterexamples -/

/-- The fundamental orthogonal idempotents satisfy $e_1 + e_2 = 1 \neq 0$ in both $\mathbb{D}$ and
$\mathbb{BC}$, refuting the typographical identity $e_1 + e_2 = 0$. -/
theorem erratum_ePlus_add_eMinus_ne_zero :
    (SplitComplex.ePlus : SplitComplex ℝ) + SplitComplex.eMinus ≠ 0 ∧
      (Bicomplex.ePlus : Bicomplex ℝ) + Bicomplex.eMinus ≠ 0 := by
  have hs : (SplitComplex.ePlus : SplitComplex ℝ) + SplitComplex.eMinus = 1 :=
    SplitComplex.ext_idempotent (by simp) (by simp)
  rw [hs, Bicomplex.ePlus_add_eMinus]
  exact ⟨one_ne_zero, one_ne_zero⟩

/-- The hyperbolic norm on $\mathbb{BC}$ does not satisfy a strict triangle inequality `<`:
at $x = y = 1$, $\|1 + 1\|_{\mathbb{D}} = \|1\|_{\mathbb{D}} + \|1\|_{\mathbb{D}}$. -/
theorem erratum_hnorm_strict_triangle_fails :
    ¬ (hnorm ((1 : Bicomplex ℝ) + 1) < hnorm (1 : Bicomplex ℝ) + hnorm (1 : Bicomplex ℝ)) := by
  have heq : hnorm ((1 : Bicomplex ℝ) + 1) =
      hnorm (1 : Bicomplex ℝ) + hnorm (1 : Bicomplex ℝ) := by
    simp only [Bicomplex.hnorm_eq_hmod, Bicomplex.hmod_one]
    exact SplitComplex.ext_idempotent (by simp; norm_num) (by simp; norm_num)
  rw [heq]
  exact lt_irrefl _

/-- On $\mathbb{BC}$, the nonzero idempotent $e_1 \neq 0$ has hyperbolic norm
$\|e_1\|_{\mathbb{D}} = e_1$, which is not a unit in $\mathbb{D}$, while $e_1$ and $e_2$ are
incomparable in $(\mathbb{D}, \le)$. -/
theorem erratum_zero_divisor_norm_not_unit :
    (Bicomplex.ePlus : Bicomplex ℝ) ≠ 0 ∧
      ¬ IsUnit (hnorm (Bicomplex.ePlus : Bicomplex ℝ)) ∧
      ¬ ((SplitComplex.ePlus : SplitComplex ℝ) ≤ SplitComplex.eMinus) ∧
      ¬ ((SplitComplex.eMinus : SplitComplex ℝ) ≤ SplitComplex.ePlus) := by
  have hePlus_ne : (Bicomplex.ePlus : Bicomplex ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrArg Bicomplex.peircePlus h
    simp at h1
  refine ⟨hePlus_ne, ?_, SplitComplex.incomparable_ePlus_eMinus.1,
    SplitComplex.incomparable_ePlus_eMinus.2⟩
  rw [Bicomplex.hnorm_eq_hmod, Bicomplex.hmod_ePlus, SplitComplex.isUnit_iff_idemp]
  simp

/-- At zero radius $\rho = 0 \in \mathbb{D}^+$, the closed hyperbolic ball $B_{\mathbb{D}}[0, 0]$
in $\mathbb{BC}$ contains $0$, whereas the open hyperbolic ball $B_{\mathbb{D}}(0, 0)$ is empty. -/
theorem erratum_open_ball_zero_empty :
    (0 : Bicomplex ℝ) ∈ hyperbolicClosedBall (0 : Bicomplex ℝ) 0 ∧
      hyperbolicOpenBall (0 : Bicomplex ℝ) 0 = ∅ := by
  refine ⟨mem_hyperbolicClosedBall_self le_rfl, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  rw [mem_hyperbolicOpenBall, SplitComplex.strictLt_iff, SplitComplex.idempPlus_zero] at hx
  exact hx.1.not_ge (SplitComplex.nonneg_iff.mp (hnorm_nonneg _)).1

end Papers.arxiv_2402_06631

end

