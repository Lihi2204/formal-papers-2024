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

public import PaperLib.Analysis.Normed.Bicomplex.Module

import Papers.arxiv_2402_06631.Zabreiko

/-!
# Fundamental Functional-Analytic Theorems for Bicomplex and Hyperbolic Modules

This module formalizes Section 4 ("Application") of Rane and Thatte (`arXiv:2402.06631v1`),
deriving the fundamental theorems of functional analysis for complete hyperbolic normed
$\mathbb{BC}$-modules ($\mathrm{F}$-$\mathbb{BC}$ modules) directly from Zabreiko's lemma for
countably subadditive hyperbolic seminorms (`zabreiko_lemma`):

* Closed $\mathbb{BC}$-linear operators and their sequential graph characterization
  (`IsClosedBicomplexLinearMap`, `isClosedBicomplexLinearMap_iff_sequential`).
* The Closed Graph Theorem (`closed_graph_theorem`, `continuous_of_isClosedBicomplexLinearMap`,
  `isDBoundedLinearMap_of_isClosedBicomplexLinearMap`).
* The Uniform Boundedness Principle for families of continuous hyperbolic seminorms
  (`uniform_boundedness_seminorms`) and families of continuous $\mathbb{BC}$-linear operators
  (`uniform_boundedness_operators`).
* The open-mapping preimage-bound characterization (`isOpenMap_iff_exists_bound`), quotient
  hyperbolic seminorm (`quotientHyperbolicSeminorm`), and the Open Mapping Theorem
  (`open_mapping_theorem`), plus the counterexample `erratum_open_mapping_strict_lt_fails` for
  the strict preimage inequality in the source proof.

## Main declarations

* `Papers.arxiv_2402_06631.IsClosedBicomplexLinearMap`,
  `Papers.arxiv_2402_06631.isClosedBicomplexLinearMap_def`,
  `Papers.arxiv_2402_06631.isClosedBicomplexLinearMap_iff_sequential`
* `Papers.arxiv_2402_06631.closed_graph_theorem`,
  `Papers.arxiv_2402_06631.continuous_of_isClosedBicomplexLinearMap`,
  `Papers.arxiv_2402_06631.isDBoundedLinearMap_of_isClosedBicomplexLinearMap`
* `Papers.arxiv_2402_06631.uniform_boundedness_seminorms`,
  `Papers.arxiv_2402_06631.uniform_boundedness_operators`
* `Papers.arxiv_2402_06631.isOpenMap_iff_exists_bound`,
  `Papers.arxiv_2402_06631.isHyperbolicSeminorm_quotient`,
  `Papers.arxiv_2402_06631.quotientHyperbolicSeminorm`,
  `Papers.arxiv_2402_06631.open_mapping_theorem`,
  `Papers.arxiv_2402_06631.erratum_open_mapping_strict_lt_fails`

## Source correspondence

* `main.tex` (`arXiv:2402.06631v1`, Section 4, lines 310–365):
  * Definition 4.1 (lines 312–314): `IsClosedBicomplexLinearMap`,
    `isClosedBicomplexLinearMap_def`, `isClosedBicomplexLinearMap_iff_sequential`
  * Theorem 4.2 (lines 315–321): `closed_graph_theorem`,
    `continuous_of_isClosedBicomplexLinearMap`,
    `isDBoundedLinearMap_of_isClosedBicomplexLinearMap`
  * Theorem 4.3 (lines 324–329): `uniform_boundedness_seminorms`
  * Theorem 4.4 (lines 330–336): `uniform_boundedness_operators`
  * Lemma 4.5 (lines 339–352): `isOpenMap_iff_exists_bound`
  * Theorem 4.6 (lines 354–364): `isHyperbolicSeminorm_quotient`, `quotientHyperbolicSeminorm`,
    `open_mapping_theorem`

## Formalization Notes

* In the proof of Lemma 4.5 (`main.tex`, lines 345–349) and
  Theorem 4.6 (line 363, `arXiv:2402.06631v1`), division by $\|y\|_{\mathbb{D}}$ and $\delta$
  implicitly assumes invertibility (avoided here via `SplitComplex.pseudoInv` and strictly
  positive $\rho$); moreover, from $q(y) \le \alpha \|y\|_{\mathbb{D}}$ line 363 writes a strict
  inequality $\|x\|_{\mathbb{D}} < \alpha \|y\|_{\mathbb{D}}$ for all $y \in Y$. At $y = 0$ (or
  when an idempotent coordinate of $\|y\|_{\mathbb{D}}$ vanishes), the strict bound fails because
  $0 \le \|x\|_{\mathbb{D}}$ while $\alpha \|0\|_{\mathbb{D}} = 0$
  (`erratum_open_mapping_strict_lt_fails`). Passing to the non-strict margin
  $\|x\|_{\mathbb{D}} \le (\alpha + 1) \|y\|_{\mathbb{D}}$ ($\delta = \alpha + 1 \in \mathbb{D}^+$)
  matches Lemma 4.5 and yields `open_mapping_theorem` unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06631

open PaperLib
open Filter Topology HyperbolicNormedModule
open scoped SplitComplexOrder

/-! ### 1. Closed bicomplex-linear operators and the Closed Graph Theorem -/

section ClosedGraphDef

/-- A $\mathbb{BC}$-linear operator $T : X \to Y$ between hyperbolic normed $\mathbb{BC}$-modules
is closed if its graph $\{(x, y) \in X \times Y \mid T x = y\}$ is a closed subset of
$X \times Y$. -/
def IsClosedBicomplexLinearMap
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (T : X →ₗ[Bicomplex ℝ] Y) : Prop :=
  IsClosed { p : X × Y | T p.1 = p.2 }

theorem isClosedBicomplexLinearMap_def
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (T : X →ₗ[Bicomplex ℝ] Y) :
    IsClosedBicomplexLinearMap T ↔ IsClosed { p : X × Y | T p.1 = p.2 } :=
  Iff.rfl

/-- Sequential characterization of a closed $\mathbb{BC}$-linear operator: $T$ has closed graph if
and only if whenever $u_n \to x$ in $X$ and $T u_n \to y$ in $Y$, one has $T x = y$. -/
theorem isClosedBicomplexLinearMap_iff_sequential
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X]
    [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y]
    (T : X →ₗ[Bicomplex ℝ] Y) :
    IsClosedBicomplexLinearMap T ↔
      ∀ (u : ℕ → X) (x : X) (y : Y),
        Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ T (u n)) atTop (𝓝 y) → T x = y := by
  rw [isClosedBicomplexLinearMap_def]
  constructor
  · intro hclosed u x y hu hTu
    exact hclosed.mem_of_tendsto (hu.prodMk_nhds hTu) (Eventually.of_forall fun _ ↦ rfl)
  · intro hseq
    refine IsSeqClosed.isClosed fun p q hp hlim ↦ ?_
    have h1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun n ↦ T (p n).1) atTop (𝓝 q.2) := by
      have hcongr : (fun n ↦ T (p n).1) = fun n ↦ (p n).2 := funext fun n ↦ hp n
      rw [hcongr]
      exact continuous_snd.continuousAt.tendsto.comp hlim
    exact hseq (fun n ↦ (p n).1) q.1 q.2 h1 h2

end ClosedGraphDef

section ClosedGraphTheorem

/-- The Closed Graph Theorem for $\mathrm{F}$-$\mathbb{BC}$ modules: every closed
$\mathbb{BC}$-linear operator between complete hyperbolic normed $\mathbb{BC}$-modules is
continuous and $\mathbb{D}$-bounded. -/
theorem closed_graph_theorem
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
    [CompleteSpace X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]
    [CompleteSpace Y] {T : X →ₗ[Bicomplex ℝ] Y} (hT : IsClosedBicomplexLinearMap T) :
    Continuous T ∧ IsDBoundedLinearMap T := by
  let p : HyperbolicSeminorm X := (hnormSeminorm Y).compLinearMap T
  have hp_csa : ∀ (x : ℕ → X) (s : X), HasSum x s → Summable (fun n ↦ p (x n)) →
      p s ≤ ∑' n, p (x n) := by
    intro x s hs hsum
    have hsum' : Summable (fun n ↦ hnorm (T (x n))) := by
      simpa only [p, HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply] using hsum
    obtain ⟨y, hy_hasSum, hy_le⟩ := hasSum_of_summable_hnorm hsum'
    have hS : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, x k) atTop (𝓝 s) :=
      hs.tendsto_sum_nat
    have hTS : Tendsto (fun N ↦ T (∑ k ∈ Finset.range N, x k)) atTop (𝓝 y) := by
      simp_rw [map_sum]
      exact hy_hasSum.tendsto_sum_nat
    have hTs_eq : T s = y :=
      (isClosedBicomplexLinearMap_iff_sequential T).mp hT _ s y hS hTS
    simpa only [p, HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply, hTs_eq] using hy_le
  have hp_cont : Continuous p := zabreiko_lemma p hp_csa
  obtain ⟨α, hα, hbound⟩ := p.continuous_iff_exists_bound.mp hp_cont
  have hdbdd : IsDBoundedLinearMap T := (isDBoundedLinearMap_def T).mpr
    ⟨α, hα, fun x ↦ by
      simpa only [p, HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply] using hbound x⟩
  exact ⟨(BoundedBicomplexLinearMap.continuous_iff_isDBounded T).mpr hdbdd, hdbdd⟩

/-- Continuity half of the Closed Graph Theorem for $\mathrm{F}$-$\mathbb{BC}$ modules. -/
theorem continuous_of_isClosedBicomplexLinearMap
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
    [CompleteSpace X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]
    [CompleteSpace Y] {T : X →ₗ[Bicomplex ℝ] Y} (hT : IsClosedBicomplexLinearMap T) :
    Continuous T :=
  (closed_graph_theorem hT).1

/-- $\mathbb{D}$-boundedness half of the Closed Graph Theorem for $\mathrm{F}$-$\mathbb{BC}$
modules. -/
theorem isDBoundedLinearMap_of_isClosedBicomplexLinearMap
    {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
    [CompleteSpace X] [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]
    [CompleteSpace Y] {T : X →ₗ[Bicomplex ℝ] Y} (hT : IsClosedBicomplexLinearMap T) :
    IsDBoundedLinearMap T :=
  (closed_graph_theorem hT).2

end ClosedGraphTheorem

/-! ### 2. Uniform Boundedness Principles -/

section UniformBoundedness

variable {X : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [CompleteSpace X]

/-- Uniform Boundedness Principle for continuous hyperbolic seminorms on an
$\mathrm{F}$-$\mathbb{BC}$ module: if $\{p(x) \mid p \in P_0\}$ is $\mathbb{D}$-bounded for every
$x \in X$, then there exists $\delta \in \mathbb{D}^+$ with $p(x) \le \delta \|x\|_{\mathbb{D}}$
for all $p \in P_0$ and all $x \in X$. -/
theorem uniform_boundedness_seminorms {P₀ : Set (HyperbolicSeminorm X)}
    (hcont : ∀ p ∈ P₀, Continuous p)
    (hbdd : ∀ x : X, SplitComplex.IsDBounded ((fun p : HyperbolicSeminorm X ↦ p x) '' P₀)) :
    ∃ δ : SplitComplex ℝ, 0 ≤ δ ∧ ∀ p ∈ P₀, ∀ x : X, p x ≤ δ * hnorm x := by
  by_cases hne : P₀.Nonempty
  · have hb : ∀ x : X, BddAbove ((fun p : HyperbolicSeminorm X ↦ p x) '' P₀) :=
      fun x ↦ (SplitComplex.isDBounded_iff_bddAbove_and_bddBelow.mp (hbdd x)).1
    let pStar : HyperbolicSeminorm X := HyperbolicSeminorm.hSup P₀ hb
    have hpStar_csa : ∀ (x : ℕ → X) (s : X), HasSum x s → Summable (fun k ↦ pStar (x k)) →
        pStar s ≤ ∑' k, pStar (x k) := by
      intro x s hs hsum
      refine HyperbolicSeminorm.hSup_apply_le hne hb fun p hp ↦ ?_
      have hle : ∀ k : ℕ, p (x k) ≤ pStar (x k) :=
        fun k ↦ HyperbolicSeminorm.le_hSup_apply hb hp (x k)
      have hp_sum : Summable (fun k ↦ p (x k)) :=
        SplitComplex.summable_of_le_of_nonneg (fun k ↦ p.apply_nonneg (x k)) hle hsum
      calc
        p s ≤ ∑' k, p (x k) :=
          HyperbolicSeminorm.countable_subadditive_of_continuous (hcont p hp) hs hp_sum
        _ ≤ ∑' k, pStar (x k) :=
          SplitComplex.tsum_le_tsum_of_nonneg (fun k ↦ p.apply_nonneg (x k)) hle hsum
    have hpStar_cont : Continuous pStar := zabreiko_lemma pStar hpStar_csa
    obtain ⟨δ, hδ, hbound⟩ := pStar.continuous_iff_exists_bound.mp hpStar_cont
    exact ⟨δ, hδ, fun p hp x ↦ (HyperbolicSeminorm.le_hSup_apply hb hp x).trans (hbound x)⟩
  · exact ⟨0, le_rfl, fun p hp _ ↦ False.elim (hne ⟨p, hp⟩)⟩

/-- Uniform Boundedness Principle (Banach–Steinhaus theorem) for continuous $\mathbb{BC}$-linear
operators from an $\mathrm{F}$-$\mathbb{BC}$ module into a family of hyperbolic normed
$\mathbb{BC}$-modules: pointwise $\mathbb{D}$-boundedness implies $\mathbb{D}$-boundedness of the
family of hyperbolic operator norms. -/
theorem uniform_boundedness_operators {S : Type*} {Y : S → Type*}
    [∀ s, NormedAddCommGroup (Y s)] [∀ s, Module (Bicomplex ℝ) (Y s)]
    [∀ s, HyperbolicNormedModule (Y s)] {T : ∀ s : S, X →ₗ[Bicomplex ℝ] Y s}
    (hcont : ∀ s : S, Continuous (T s))
    (hbdd : ∀ x : X, SplitComplex.IsDBounded (Set.range fun s : S ↦ hnorm (T s x))) :
    SplitComplex.IsDBounded
      (Set.range fun s : S ↦ (BoundedBicomplexLinearMap.ofContinuous (T s) (hcont s)).hOpNorm) := by
  let ps : S → HyperbolicSeminorm X := fun s ↦ (hnormSeminorm (Y s)).compLinearMap (T s)
  let P₀ : Set (HyperbolicSeminorm X) := Set.range ps
  have hP₀_cont : ∀ p ∈ P₀, Continuous p := by
    rintro _ ⟨s, rfl⟩
    exact (continuous_hnorm.comp (hcont s)).congr fun x ↦ by
      simp only [ps, Function.comp_apply, HyperbolicSeminorm.compLinearMap_apply,
        hnormSeminorm_apply]
  have hP₀_bdd : ∀ x : X, SplitComplex.IsDBounded ((fun p : HyperbolicSeminorm X ↦ p x) '' P₀) :=
    by
    intro x
    have himg : ((fun p : HyperbolicSeminorm X ↦ p x) '' P₀) =
        Set.range (fun s : S ↦ hnorm (T s x)) := by
      rw [← Set.range_comp]
      congr 1
      funext s
      simp only [ps, Function.comp_apply, HyperbolicSeminorm.compLinearMap_apply,
        hnormSeminorm_apply]
    rw [himg]
    exact hbdd x
  obtain ⟨δ, hδ, hbound⟩ := uniform_boundedness_seminorms hP₀_cont hP₀_bdd
  refine (SplitComplex.isDBounded_def _).mpr ⟨δ, hδ, ?_⟩
  rintro _ ⟨s, rfl⟩
  let Bs := BoundedBicomplexLinearMap.ofContinuous (T s) (hcont s)
  rw [SplitComplex.habs_of_nonneg Bs.hOpNorm_nonneg]
  exact (Bs.hOpNorm_le_iff hδ).mpr fun x ↦ by
    simpa only [Bs, BoundedBicomplexLinearMap.ofContinuous_apply, ps,
      HyperbolicSeminorm.compLinearMap_apply, hnormSeminorm_apply] using hbound (ps s) ⟨s, rfl⟩ x

end UniformBoundedness

/-! ### 3. Open Mapping Characterization, Quotient Seminorm, and the Open Mapping Theorem -/

section OpenMappingLemma

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]

/-- Preimage-bound characterization of open $\mathbb{BC}$-linear operators between hyperbolic normed
$\mathbb{BC}$-modules: $T : X \to Y$ is an open map if and only if there exists $\delta \in
\mathbb{D}^+$ such that every $y \in Y$ admits a preimage $x \in X$ with $T x = y$ and
$\|x\|_{\mathbb{D}} \le \delta \|y\|_{\mathbb{D}}$. -/
theorem isOpenMap_iff_exists_bound (T : X →ₗ[Bicomplex ℝ] Y) :
    IsOpenMap T ↔
      ∃ δ : SplitComplex ℝ, 0 ≤ δ ∧ ∀ y : Y, ∃ x : X, T x = y ∧ hnorm x ≤ δ * hnorm y := by
  constructor
  · intro hopen
    let U : Set X := hyperbolicOpenBall (0 : X) 1
    have hU_open : IsOpen (T '' U) := hopen U (isOpen_hyperbolicOpenBall 0 1)
    have h0_mem : (0 : Y) ∈ T '' U :=
      ⟨0, by simp [U, mem_hyperbolicOpenBall, SplitComplex.strictLt_iff], map_zero T⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      (nhds_basis_hyperbolicOpenBall (0 : Y)).mem_iff.mp (hU_open.mem_nhds h0_mem)
    let r : SplitComplex ℝ := (2⁻¹ : ℝ) • ρ
    have hr_pos : (0 : SplitComplex ℝ) ≺ r :=
      (SplitComplex.strictPos_smul_iff (by norm_num)).mpr hρ_pos
    have hr_nonneg : 0 ≤ r := SplitComplex.le_of_strictLt hr_pos
    have hr_lt_ρ : r ≺ ρ := by
      obtain ⟨h1, h2⟩ := SplitComplex.strictLt_iff.mp hρ_pos
      rw [SplitComplex.strictLt_iff]
      refine ⟨?_, ?_⟩
      · dsimp [r]
        simp only [SplitComplex.idempPlus_smul]
        linarith [SplitComplex.idempPlus_zero ▸ h1]
      · dsimp [r]
        simp only [SplitComplex.idempMinus_smul]
        linarith [SplitComplex.idempMinus_zero ▸ h2]
    let δ : SplitComplex ℝ := Ring.inverse r
    have hδ_pos : (0 : SplitComplex ℝ) ≺ δ := SplitComplex.strictPos_ringInverse hr_pos
    have hδ_nonneg : 0 ≤ δ := SplitComplex.le_of_strictLt hδ_pos
    have hr_unit : IsUnit r :=
      (SplitComplex.isUnit_iff_strictPos_of_nonneg hr_nonneg).mpr hr_pos
    have hrδ : r * δ = 1 := Ring.mul_inverse_cancel r hr_unit
    refine ⟨δ, hδ_nonneg, fun y ↦ ?_⟩
    let lam : SplitComplex ℝ := SplitComplex.pseudoInv (hnorm y)
    have hrlam_nonneg : 0 ≤ r * lam := mul_nonneg hr_nonneg (SplitComplex.pseudoInv_nonneg _)
    let w : Y := Bicomplex.coeHyperbolic (r * lam) • y
    have hw_le : hnorm w ≤ r := by
      dsimp only [w]
      rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg hrlam_nonneg, mul_assoc]
      calc
        r * (lam * hnorm y) ≤ r * 1 :=
          mul_le_mul_of_nonneg_left (SplitComplex.pseudoInv_mul_le_one (hnorm_nonneg y)) hr_nonneg
        _ = r := mul_one r
    have hw_mem : w ∈ T '' U :=
      hρ_sub (by simpa [mem_hyperbolicOpenBall] using
        SplitComplex.strictLt_of_le_of_strictLt hw_le hr_lt_ρ)
    obtain ⟨u, hu_mem, hTu⟩ := hw_mem
    have hu_le : hnorm u ≤ 1 :=
      SplitComplex.le_of_strictLt (by simpa [U, mem_hyperbolicOpenBall] using hu_mem)
    let x : X := Bicomplex.coeHyperbolic (δ * hnorm y) • u
    have hδy_nonneg : 0 ≤ δ * hnorm y := mul_nonneg hδ_nonneg (hnorm_nonneg y)
    refine ⟨x, ?_, ?_⟩
    · dsimp only [x]
      rw [map_smul, hTu, ← mul_smul, ← map_mul]
      have hprod : (δ * hnorm y) * (r * lam) = hnorm y * lam := by
        calc
          (δ * hnorm y) * (r * lam) = (r * δ) * (hnorm y * lam) := by ring
          _ = hnorm y * lam := by rw [hrδ, one_mul]
      rw [hprod]
      exact coeHyperbolic_hnorm_mul_pseudoInv_smul y
    · dsimp only [x]
      rw [hnorm_smul, Bicomplex.hmod_coeHyperbolic_of_nonneg hδy_nonneg]
      calc
        (δ * hnorm y) * hnorm u ≤ (δ * hnorm y) * 1 :=
          mul_le_mul_of_nonneg_left hu_le hδy_nonneg
        _ = δ * hnorm y := mul_one _
  · rintro ⟨δ, hδ, hex⟩
    let γ : SplitComplex ℝ := 1 + δ
    have hγ_pos : (0 : SplitComplex ℝ) ≺ γ := by
      obtain ⟨h1, h2⟩ := SplitComplex.nonneg_iff.mp hδ
      rw [SplitComplex.strictLt_iff]
      simp only [γ, SplitComplex.idempPlus_add, SplitComplex.idempPlus_one,
        SplitComplex.idempPlus_zero, SplitComplex.idempMinus_add, SplitComplex.idempMinus_one,
        SplitComplex.idempMinus_zero]
      exact ⟨by linarith, by linarith⟩
    have hδ_le_γ : δ ≤ γ := by
      dsimp [γ]
      exact le_add_of_nonneg_left zero_le_one
    have hγ_unit : IsUnit γ :=
      (SplitComplex.isUnit_iff_strictPos_of_nonneg (SplitComplex.le_of_strictLt hγ_pos)).mpr hγ_pos
    have hγγinv : γ * Ring.inverse γ = 1 := Ring.mul_inverse_cancel γ hγ_unit
    intro E hE
    rw [isOpen_iff_mem_nhds]
    rintro y₀ ⟨x₀, hx₀, rfl⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      (nhds_basis_hyperbolicOpenBall x₀).mem_iff.mp (hE.mem_nhds hx₀)
    have hr_pos : (0 : SplitComplex ℝ) ≺ ρ * Ring.inverse γ :=
      SplitComplex.mul_strictPos hρ_pos (SplitComplex.strictPos_ringInverse hγ_pos)
    refine Filter.mem_of_superset
      ((nhds_basis_hyperbolicOpenBall (T x₀)).mem_of_mem hr_pos) ?_
    intro y hy
    rw [mem_hyperbolicOpenBall] at hy
    obtain ⟨x, hTx, hx_le⟩ := hex (y - T x₀)
    have hx_le_γ : hnorm x ≤ γ * hnorm (y - T x₀) :=
      hx_le.trans (mul_le_mul_of_nonneg_right hδ_le_γ (hnorm_nonneg _))
    have hγ_lt : γ * hnorm (y - T x₀) ≺ ρ := by
      have hprod : γ * (ρ * Ring.inverse γ) = ρ := by
        calc
          γ * (ρ * Ring.inverse γ) = ρ * (γ * Ring.inverse γ) := by ring
          _ = ρ := by rw [hγγinv, mul_one]
      rw [← hprod]
      obtain ⟨hg1, hg2⟩ := SplitComplex.strictLt_iff.mp hγ_pos
      obtain ⟨hy1, hy2⟩ := SplitComplex.strictLt_iff.mp hy
      rw [SplitComplex.strictLt_iff]
      exact ⟨by simpa using mul_lt_mul_of_pos_left hy1 (SplitComplex.idempPlus_zero ▸ hg1),
        by simpa using mul_lt_mul_of_pos_left hy2 (SplitComplex.idempMinus_zero ▸ hg2)⟩
    have hx_in_E : x + x₀ ∈ E := by
      refine hρ_sub ?_
      rw [mem_hyperbolicOpenBall, add_sub_cancel_right]
      exact SplitComplex.strictLt_of_le_of_strictLt hx_le_γ hγ_lt
    exact ⟨x + x₀, hx_in_E, by rw [map_add, hTx, sub_add_cancel]⟩

end OpenMappingLemma

section QuotientSeminorm

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [AddCommGroup Y] [Module (Bicomplex ℝ) Y]

private theorem preimageHNormSet_nonempty {T : X →ₗ[Bicomplex ℝ] Y} (hsurj : Function.Surjective T)
    (y : Y) : ({ hnorm x | (x : X) (_ : T x = y) } : Set (SplitComplex ℝ)).Nonempty := by
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨hnorm x, x, hx, rfl⟩

private theorem preimageHNormSet_bddBelow (T : X →ₗ[Bicomplex ℝ] Y) (y : Y) :
    BddBelow ({ hnorm x | (x : X) (_ : T x = y) } : Set (SplitComplex ℝ)) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hnorm_nonneg x⟩

/-- The hyperbolic infimum $q(y) = \inf_{\mathbb{D}} \{\|x\|_{\mathbb{D}} \mid T x = y\}$ along a
surjective $\mathbb{BC}$-linear operator $T : X \to Y$ satisfies the hyperbolic seminorm axioms. -/
theorem isHyperbolicSeminorm_quotient {T : X →ₗ[Bicomplex ℝ] Y}
    (hsurj : Function.Surjective T) :
    IsHyperbolicSeminorm
      (fun y : Y ↦ SplitComplex.hInf { hnorm x | (x : X) (_ : T x = y) }) := by
  let S : Y → Set (SplitComplex ℝ) := fun y ↦ { hnorm x | (x : X) (_ : T x = y) }
  rw [isHyperbolicSeminorm_def]
  constructor
  · intro μ y
    refine le_antisymm ?_ ?_
    · have hsub : ((fun β ↦ Bicomplex.hmod μ * β) '' S y).Nonempty :=
        (preimageHNormSet_nonempty hsurj y).image _
      rw [← SplitComplex.hInf_smul_of_nonneg (Bicomplex.hmod_nonneg μ)
        (preimageHNormSet_nonempty hsurj y) (preimageHNormSet_bddBelow T y)]
      refine SplitComplex.le_hInf hsub ?_
      rintro _ ⟨_, ⟨u, rfl, rfl⟩, rfl⟩
      dsimp only
      rw [← hnorm_smul]
      exact SplitComplex.hInf_le (preimageHNormSet_bddBelow T (μ • T u))
        ⟨μ • u, map_smul T μ u, rfl⟩
    · rw [SplitComplex.le_def, SplitComplex.idempPlus_mul, SplitComplex.idempMinus_mul,
        Bicomplex.idempPlus_hmod, Bicomplex.idempMinus_hmod, SplitComplex.idempPlus_hInf,
        SplitComplex.idempMinus_hInf, SplitComplex.idempPlus_hInf, SplitComplex.idempMinus_hInf]
      obtain ⟨u₀, hu₀⟩ := hsurj y
      refine ⟨?_, ?_⟩
      · by_cases hz₁ : μ.peircePlus = 0
        · simp only [hz₁, norm_zero, zero_mul]
          exact le_csInf ((preimageHNormSet_nonempty hsurj (μ • y)).image SplitComplex.idempPlus)
            (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact hnorm₁_def x ▸ hnorm₁_nonneg x)
        · refine le_csInf
            ((preimageHNormSet_nonempty hsurj (μ • y)).image SplitComplex.idempPlus) ?_
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          let ν₁ : Bicomplex ℝ := Bicomplex.ofComplexIReal μ.peircePlus⁻¹ * Bicomplex.ePlus
          let u : X := ν₁ • x + (Bicomplex.eMinus : Bicomplex ℝ) • u₀
          have hν₁μ : ν₁ * μ = Bicomplex.ePlus := by
            apply Bicomplex.ext_peirce
            · rw [Bicomplex.peircePlus_mul, Bicomplex.peircePlus_mul,
                Bicomplex.peircePlus_ofComplexIReal, Bicomplex.peircePlus_ePlus, mul_one,
                inv_mul_cancel₀ hz₁]
            · simp [ν₁]
          have hTu : T u = y := by
            dsimp only [u]
            rw [map_add, map_smul, map_smul, hx, hu₀, ← mul_smul, hν₁μ, ← add_smul,
              Bicomplex.ePlus_add_eMinus, one_smul]
          have hu_mem : (hnorm u).idempPlus ∈ SplitComplex.idempPlus '' S y :=
            ⟨hnorm u, ⟨u, hTu, rfl⟩, rfl⟩
          have hb_fst : BddBelow (SplitComplex.idempPlus '' S y) :=
            ⟨0, by rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩; exact hnorm₁_def w ▸ hnorm₁_nonneg w⟩
          have hle_inf : sInf (SplitComplex.idempPlus '' S y) ≤ (hnorm u).idempPlus :=
            csInf_le hb_fst hu_mem
          have he₁u : (Bicomplex.ePlus : Bicomplex ℝ) • u = ν₁ • x := by
            dsimp only [u, ν₁]
            rw [smul_add, ← mul_smul, ← mul_smul, Bicomplex.ePlus_mul_eMinus, zero_smul, add_zero,
              mul_left_comm, Bicomplex.isIdempotentElem_ePlus.eq]
          have hu_fst : (hnorm u).idempPlus = ‖μ.peircePlus‖⁻¹ * (hnorm x).idempPlus := by
            have h1 : (hnorm ((Bicomplex.ePlus : Bicomplex ℝ) • u)).idempPlus =
                (hnorm u).idempPlus := by
              simp [hnorm_smul]
            rw [← h1, he₁u, hnorm_smul, Bicomplex.hmod_mul, Bicomplex.hmod_ofComplexIReal,
              Bicomplex.hmod_ePlus]
            simp
          calc
            ‖μ.peircePlus‖ * sInf (SplitComplex.idempPlus '' S y)
                ≤ ‖μ.peircePlus‖ * (hnorm u).idempPlus :=
              mul_le_mul_of_nonneg_left hle_inf (norm_nonneg _)
            _ = (hnorm x).idempPlus := by
              rw [hu_fst, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₁), one_mul]
      · by_cases hz₂ : μ.peirceMinus = 0
        · simp only [hz₂, norm_zero, zero_mul]
          exact le_csInf ((preimageHNormSet_nonempty hsurj (μ • y)).image SplitComplex.idempMinus)
            (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact hnorm₂_def x ▸ hnorm₂_nonneg x)
        · refine le_csInf
            ((preimageHNormSet_nonempty hsurj (μ • y)).image SplitComplex.idempMinus) ?_
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          let ν₂ : Bicomplex ℝ := Bicomplex.ofComplexIReal μ.peirceMinus⁻¹ * Bicomplex.eMinus
          let u : X := (Bicomplex.ePlus : Bicomplex ℝ) • u₀ + ν₂ • x
          have hν₂μ : ν₂ * μ = Bicomplex.eMinus := by
            apply Bicomplex.ext_peirce
            · simp [ν₂]
            · rw [Bicomplex.peirceMinus_mul, Bicomplex.peirceMinus_mul,
                Bicomplex.peirceMinus_ofComplexIReal, Bicomplex.peirceMinus_eMinus, mul_one,
                inv_mul_cancel₀ hz₂]
          have hTu : T u = y := by
            dsimp only [u]
            rw [map_add, map_smul, map_smul, hx, hu₀, ← mul_smul, hν₂μ, ← add_smul,
              Bicomplex.ePlus_add_eMinus, one_smul]
          have hu_mem : (hnorm u).idempMinus ∈ SplitComplex.idempMinus '' S y :=
            ⟨hnorm u, ⟨u, hTu, rfl⟩, rfl⟩
          have hb_snd : BddBelow (SplitComplex.idempMinus '' S y) :=
            ⟨0, by rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩; exact hnorm₂_def w ▸ hnorm₂_nonneg w⟩
          have hle_inf : sInf (SplitComplex.idempMinus '' S y) ≤ (hnorm u).idempMinus :=
            csInf_le hb_snd hu_mem
          have he₂u : (Bicomplex.eMinus : Bicomplex ℝ) • u = ν₂ • x := by
            dsimp only [u, ν₂]
            rw [smul_add, ← mul_smul, Bicomplex.eMinus_mul_ePlus, zero_smul, zero_add, ← mul_smul,
              mul_left_comm, Bicomplex.isIdempotentElem_eMinus.eq]
          have hu_snd : (hnorm u).idempMinus = ‖μ.peirceMinus‖⁻¹ * (hnorm x).idempMinus := by
            have h2 : (hnorm ((Bicomplex.eMinus : Bicomplex ℝ) • u)).idempMinus =
                (hnorm u).idempMinus := by
              simp [hnorm_smul]
            rw [← h2, he₂u, hnorm_smul, Bicomplex.hmod_mul, Bicomplex.hmod_ofComplexIReal,
              Bicomplex.hmod_eMinus]
            simp
          calc
            ‖μ.peirceMinus‖ * sInf (SplitComplex.idempMinus '' S y)
                ≤ ‖μ.peirceMinus‖ * (hnorm u).idempMinus :=
              mul_le_mul_of_nonneg_left hle_inf (norm_nonneg _)
            _ = (hnorm x).idempMinus := by
              rw [hu_snd, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₂), one_mul]
  · intro y₁ y₂
    suffices h1 : SplitComplex.hInf (S (y₁ + y₂)) - SplitComplex.hInf (S y₂) ≤
        SplitComplex.hInf (S y₁) from sub_le_iff_le_add.mp h1
    refine SplitComplex.le_hInf (preimageHNormSet_nonempty hsurj y₁) ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    suffices h2 : SplitComplex.hInf (S (y₁ + y₂)) - hnorm x₁ ≤ SplitComplex.hInf (S y₂) from
      sub_le_comm.mp h2
    refine SplitComplex.le_hInf (preimageHNormSet_nonempty hsurj y₂) ?_
    rintro _ ⟨x₂, hx₂, rfl⟩
    rw [sub_le_iff_le_add', ← hx₁, ← hx₂, ← map_add]
    exact (SplitComplex.hInf_le (preimageHNormSet_bddBelow T _) ⟨x₁ + x₂, rfl, rfl⟩).trans
      (hnorm_add_le x₁ x₂)

/-- Quotient hyperbolic seminorm $q(y) = \inf_{\mathbb{D}} \{\|x\|_{\mathbb{D}} \mid T x = y\}$
induced on $Y$ by a surjective $\mathbb{BC}$-linear operator $T : X \to Y$. -/
def quotientHyperbolicSeminorm {T : X →ₗ[Bicomplex ℝ] Y} (hsurj : Function.Surjective T) :
    HyperbolicSeminorm Y :=
  HyperbolicSeminorm.of
    (fun y ↦ SplitComplex.hInf { hnorm x | (x : X) (_ : T x = y) })
    ((isHyperbolicSeminorm_def _).mp (isHyperbolicSeminorm_quotient hsurj)).1
    ((isHyperbolicSeminorm_def _).mp (isHyperbolicSeminorm_quotient hsurj)).2

theorem quotientHyperbolicSeminorm_def {T : X →ₗ[Bicomplex ℝ] Y} (hsurj : Function.Surjective T) :
    (quotientHyperbolicSeminorm hsurj : Y → SplitComplex ℝ) =
      fun y ↦ SplitComplex.hInf { hnorm x | (x : X) (_ : T x = y) } :=
  HyperbolicSeminorm.of_def _ _ _

@[simp]
theorem quotientHyperbolicSeminorm_apply {T : X →ₗ[Bicomplex ℝ] Y}
    (hsurj : Function.Surjective T) (y : Y) :
    quotientHyperbolicSeminorm hsurj y =
      SplitComplex.hInf { hnorm x | (x : X) (_ : T x = y) } :=
  HyperbolicSeminorm.of_apply _ _ _ y

private theorem exists_preimage_hnorm_le_quotient_add {T : X →ₗ[Bicomplex ℝ] Y}
    (hsurj : Function.Surjective T) (y : Y) {ε : SplitComplex ℝ}
    (hε : (0 : SplitComplex ℝ) ≺ ε) :
    ∃ x : X, T x = y ∧ hnorm x ≤ quotientHyperbolicSeminorm hsurj y + ε := by
  let S : Set (SplitComplex ℝ) := { hnorm x | (x : X) (_ : T x = y) }
  have hne : S.Nonempty := preimageHNormSet_nonempty hsurj y
  obtain ⟨hε₁, hε₂⟩ := SplitComplex.strictLt_iff.mp hε
  have hlt₁ : sInf (SplitComplex.idempPlus '' S) <
      sInf (SplitComplex.idempPlus '' S) + ε.idempPlus :=
    lt_add_of_pos_right _ (SplitComplex.idempPlus_zero ▸ hε₁)
  have hlt₂ : sInf (SplitComplex.idempMinus '' S) <
      sInf (SplitComplex.idempMinus '' S) + ε.idempMinus :=
    lt_add_of_pos_right _ (SplitComplex.idempMinus_zero ▸ hε₂)
  obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ha_lt⟩ :=
    exists_lt_of_csInf_lt (hne.image SplitComplex.idempPlus) hlt₁
  obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hb_lt⟩ :=
    exists_lt_of_csInf_lt (hne.image SplitComplex.idempMinus) hlt₂
  let x : X := (Bicomplex.ePlus : Bicomplex ℝ) • a + (Bicomplex.eMinus : Bicomplex ℝ) • b
  refine ⟨x, ?_, ?_⟩
  · dsimp only [x]
    rw [map_add, map_smul, map_smul, ha, hb, ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
  · have he₁x : hnorm₁ x = hnorm₁ a := by
      have h1 : hnorm₁ ((Bicomplex.ePlus : Bicomplex ℝ) • x) = hnorm₁ x := by
        simp [hnorm₁_def, hnorm_smul]
      have h2 : (Bicomplex.ePlus : Bicomplex ℝ) • x = (Bicomplex.ePlus : Bicomplex ℝ) • a := by
        dsimp only [x]
        rw [smul_add, ← mul_smul, Bicomplex.isIdempotentElem_ePlus.eq,
          ← mul_smul, Bicomplex.ePlus_mul_eMinus, zero_smul, add_zero]
      rw [← h1, h2]
      simp [hnorm₁_def, hnorm_smul]
    have he₂x : hnorm₂ x = hnorm₂ b := by
      have h2 : hnorm₂ ((Bicomplex.eMinus : Bicomplex ℝ) • x) = hnorm₂ x := by
        simp [hnorm₂_def, hnorm_smul]
      have h2' : (Bicomplex.eMinus : Bicomplex ℝ) • x = (Bicomplex.eMinus : Bicomplex ℝ) • b := by
        dsimp only [x]
        rw [smul_add, ← mul_smul, Bicomplex.eMinus_mul_ePlus, zero_smul, zero_add,
          ← mul_smul, Bicomplex.isIdempotentElem_eMinus.eq]
      rw [← h2, h2']
      simp [hnorm₂_def, hnorm_smul]
    rw [SplitComplex.le_def, quotientHyperbolicSeminorm_apply]
    exact ⟨by simpa [S, ← hnorm₁_def, he₁x] using ha_lt.le,
      by simpa [S, ← hnorm₂_def, he₂x] using hb_lt.le⟩

end QuotientSeminorm

section OpenMappingTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [Module (Bicomplex ℝ) X] [HyperbolicNormedModule X]
  [NormedAddCommGroup Y] [Module (Bicomplex ℝ) Y] [HyperbolicNormedModule Y]

/-- The Open Mapping Theorem for $\mathrm{F}$-$\mathbb{BC}$ modules: every surjective closed
$\mathbb{BC}$-linear operator between complete hyperbolic normed $\mathbb{BC}$-modules is
$\mathbb{D}$-bounded, continuous, and an open map. -/
theorem open_mapping_theorem [CompleteSpace X] [CompleteSpace Y] {T : X →ₗ[Bicomplex ℝ] Y}
    (hsurj : Function.Surjective T) (hclosed : IsClosedBicomplexLinearMap T) :
    IsDBoundedLinearMap T ∧ Continuous T ∧ IsOpenMap T := by
  obtain ⟨hcont, hbdd⟩ := closed_graph_theorem hclosed
  let q : HyperbolicSeminorm Y := quotientHyperbolicSeminorm hsurj
  have hq_csa : ∀ (y : ℕ → Y) (s : Y), HasSum y s → Summable (fun k ↦ q (y k)) →
      q s ≤ ∑' k, q (y k) := by
    intro y s hs hq_sum
    refine SplitComplex.le_of_forall_strictPos_add_le fun ε hε ↦ ?_
    let εseq : ℕ → SplitComplex ℝ := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) • ε
    have hεseq_pos : ∀ k : ℕ, (0 : SplitComplex ℝ) ≺ εseq k :=
      fun k ↦ SplitComplex.strictPos_dyadic_term hε k
    choose x hxT hx_le using fun k ↦
      exists_preimage_hnorm_le_quotient_add hsurj (y k) (hεseq_pos k)
    have hmaj : Summable (fun k ↦ q (y k) + εseq k) :=
      hq_sum.add (SplitComplex.summable_dyadic ε)
    have hx_sum : Summable (fun k ↦ hnorm (x k)) :=
      SplitComplex.summable_of_le_of_nonneg (fun k ↦ hnorm_nonneg _) hx_le hmaj
    obtain ⟨xLim, hx_hasSum, hxLim_le⟩ := hasSum_of_summable_hnorm hx_sum
    have hTx_lim : Tendsto (fun N ↦ T (∑ k ∈ Finset.range N, x k)) atTop (𝓝 (T xLim)) :=
      hcont.continuousAt.tendsto.comp hx_hasSum.tendsto_sum_nat
    have hTy_lim : Tendsto (fun N ↦ T (∑ k ∈ Finset.range N, x k)) atTop (𝓝 s) := by
      simp_rw [map_sum, hxT]
      exact hs.tendsto_sum_nat
    have hTxLim_eq : T xLim = s := tendsto_nhds_unique hTx_lim hTy_lim
    have hqs_le : q s ≤ hnorm xLim := by
      rw [quotientHyperbolicSeminorm_apply]
      exact SplitComplex.hInf_le (preimageHNormSet_bddBelow T s) ⟨xLim, hTxLim_eq, rfl⟩
    calc
      q s ≤ hnorm xLim := hqs_le
      _ ≤ ∑' k, hnorm (x k) := hxLim_le
      _ ≤ ∑' k, (q (y k) + εseq k) :=
        SplitComplex.tsum_le_tsum_of_nonneg (fun k ↦ hnorm_nonneg _) hx_le hmaj
      _ = (∑' k, q (y k)) + ε := by
        rw [hq_sum.tsum_add (SplitComplex.summable_dyadic ε), SplitComplex.tsum_dyadic]
  have hq_cont : Continuous q := zabreiko_lemma q hq_csa
  obtain ⟨α, hα, hq_bound⟩ := q.continuous_iff_exists_bound.mp hq_cont
  refine ⟨hbdd, hcont, (isOpenMap_iff_exists_bound T).mpr ⟨α + 1, add_nonneg hα zero_le_one, ?_⟩⟩
  intro y
  obtain ⟨x₀, hx₀⟩ := hsurj y
  let S : Set (SplitComplex ℝ) := { hnorm x | (x : X) (_ : T x = y) }
  have hne : S.Nonempty := ⟨hnorm x₀, x₀, hx₀, rfl⟩
  have hex₁ : ∃ a : X, T a = y ∧ hnorm₁ a ≤ (α.idempPlus + 1) * hnorm₁ y := by
    by_cases hy₁ : 0 < hnorm₁ y
    · have hq₁ : sInf (SplitComplex.idempPlus '' S) ≤ α.idempPlus * hnorm₁ y := by
        simpa [q, S, ← hnorm₁_def] using (SplitComplex.le_def.mp (hq_bound y)).1
      have hlt : sInf (SplitComplex.idempPlus '' S) < (α.idempPlus + 1) * hnorm₁ y :=
        hq₁.trans_lt (by linarith)
      obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, ha_lt⟩ :=
        exists_lt_of_csInf_lt (hne.image SplitComplex.idempPlus) hlt
      exact ⟨a, ha, by simpa [← hnorm₁_def] using ha_lt.le⟩
    · have hy₁0 : hnorm₁ y = 0 := le_antisymm (not_lt.mp hy₁) (hnorm₁_nonneg y)
      have he₁y : (Bicomplex.ePlus : Bicomplex ℝ) • y = 0 := by
        rw [← norm_eq_zero, norm_ePlus_smul, hy₁0, mul_zero]
      refine ⟨(Bicomplex.eMinus : Bicomplex ℝ) • x₀, ?_, ?_⟩
      · rw [map_smul, hx₀, ← zero_add ((Bicomplex.eMinus : Bicomplex ℝ) • y), ← he₁y,
          ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
      · simp [hy₁0]
  have hex₂ : ∃ b : X, T b = y ∧ hnorm₂ b ≤ (α.idempMinus + 1) * hnorm₂ y := by
    by_cases hy₂ : 0 < hnorm₂ y
    · have hq₂ : sInf (SplitComplex.idempMinus '' S) ≤ α.idempMinus * hnorm₂ y := by
        simpa [q, S, ← hnorm₂_def] using (SplitComplex.le_def.mp (hq_bound y)).2
      have hlt : sInf (SplitComplex.idempMinus '' S) < (α.idempMinus + 1) * hnorm₂ y :=
        hq₂.trans_lt (by linarith)
      obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hb_lt⟩ :=
        exists_lt_of_csInf_lt (hne.image SplitComplex.idempMinus) hlt
      exact ⟨b, hb, by simpa [← hnorm₂_def] using hb_lt.le⟩
    · have hy₂0 : hnorm₂ y = 0 := le_antisymm (not_lt.mp hy₂) (hnorm₂_nonneg y)
      have he₂y : (Bicomplex.eMinus : Bicomplex ℝ) • y = 0 := by
        rw [← norm_eq_zero, norm_eMinus_smul, hy₂0, mul_zero]
      refine ⟨(Bicomplex.ePlus : Bicomplex ℝ) • x₀, ?_, ?_⟩
      · rw [map_smul, hx₀, ← add_zero ((Bicomplex.ePlus : Bicomplex ℝ) • y), ← he₂y,
          ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
      · simp [hy₂0]
  obtain ⟨a, haT, ha_le⟩ := hex₁
  obtain ⟨b, hbT, hb_le⟩ := hex₂
  let x : X := (Bicomplex.ePlus : Bicomplex ℝ) • a + (Bicomplex.eMinus : Bicomplex ℝ) • b
  refine ⟨x, ?_, ?_⟩
  · dsimp only [x]
    rw [map_add, map_smul, map_smul, haT, hbT, ← add_smul, Bicomplex.ePlus_add_eMinus, one_smul]
  · have he₁x : hnorm₁ x = hnorm₁ a := by
      have h1 : hnorm₁ ((Bicomplex.ePlus : Bicomplex ℝ) • x) = hnorm₁ x := by
        simp [hnorm₁_def, hnorm_smul]
      have h2 : (Bicomplex.ePlus : Bicomplex ℝ) • x = (Bicomplex.ePlus : Bicomplex ℝ) • a := by
        dsimp only [x]
        rw [smul_add, ← mul_smul, Bicomplex.isIdempotentElem_ePlus.eq,
          ← mul_smul, Bicomplex.ePlus_mul_eMinus, zero_smul, add_zero]
      rw [← h1, h2]
      simp [hnorm₁_def, hnorm_smul]
    have he₂x : hnorm₂ x = hnorm₂ b := by
      have h2 : hnorm₂ ((Bicomplex.eMinus : Bicomplex ℝ) • x) = hnorm₂ x := by
        simp [hnorm₂_def, hnorm_smul]
      have h2' : (Bicomplex.eMinus : Bicomplex ℝ) • x = (Bicomplex.eMinus : Bicomplex ℝ) • b := by
        dsimp only [x]
        rw [smul_add, ← mul_smul, Bicomplex.eMinus_mul_ePlus, zero_smul, zero_add,
          ← mul_smul, Bicomplex.isIdempotentElem_eMinus.eq]
      rw [← h2, h2']
      simp [hnorm₂_def, hnorm_smul]
    rw [SplitComplex.le_def]
    exact ⟨by simpa [← hnorm₁_def, he₁x] using ha_le,
      by simpa [← hnorm₂_def, he₂x] using hb_le⟩

end OpenMappingTheorem

/-! ### 4. Source Erratum Counterexample for Strict Open-Mapping Bounds -/

/-- Counterexample witnessing that no hyperbolic scalar $\alpha \in \mathbb{D}$ satisfies the
strict preimage bound $\|x\|_{\mathbb{D}} < \alpha \|y\|_{\mathbb{D}}$ for all $y \in \mathbb{BC}$
along the surjective closed identity operator $\mathrm{id}_{\mathbb{BC}}$, since evaluating at
$y = 0$ forces $x = 0$ and the impossible strict inequality $0 < 0$. -/
theorem erratum_open_mapping_strict_lt_fails :
    ∀ α : SplitComplex ℝ,
      ¬ (∀ y : Bicomplex ℝ, ∃ x : Bicomplex ℝ,
        LinearMap.id (R := Bicomplex ℝ) x = y ∧ hnorm x < α * hnorm y) := by
  intro α h
  obtain ⟨x, hx, hlt⟩ := h 0
  rw [LinearMap.id_apply] at hx
  subst hx
  simp only [hnorm_zero, mul_zero, lt_self_iff_false] at hlt

end Papers.arxiv_2402_06631

end
