module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics II. N-Body Central Configurations", arXiv:2410.14736 (v1),
   https://arxiv.org/abs/2410.14736v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14736.PairConservation
public import PaperLib.Dynamics.NBody.WintnerConley

import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.Dziobek
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pair-Angular-Momentum Characterization of Central Configurations

Formalizes the pair-space characterization of $N$-body central configurations from Sections 4, 5
(lines 273–339), and 7 of Alon Drory, *Pair Space in Classical Mechanics II. N-Body Central
Configurations* (`arXiv:2410.14736v1`) under standard Lean axioms:

- **Triangle multiplier rigidity (Proposition 1)**: `pairTriangleLambda_cross` and
  `pairLambda_all_eq_or_collinear` proving that symmetric
  multipliers satisfying $\lambda_{ij}\bm{q}_{ij} + \lambda_{jk}\bm{q}_{jk} +
  \lambda_{ki}\bm{q}_{ki} = 0$ are either all equal off the diagonal or the configuration is
  collinear.
- **Central configuration equivalence and necessary-sufficient equations**:
  `pairMotion_central_iff_isCentralConfigWith`,
  `pairPos_cross_pairConstraintForce_eq_cccond`,
  `pairPos_cross_pairConstraintForce_eq_cceq`, and
  `isCentralConfig_iff_cceq_of_not_collinear`.
- **Non-collinear equivalence and regular simplex remark (Proposition 2)**:
  `pairAngularMomentum_const_of_isCentralConfig`,
  `isCentralConfig_of_pairAngularMomentum_const_of_not_collinear`,
  `isCentralConfig_iff_pairAngularMomentum_const_of_not_collinear`, equilateral simplex
  vanishing (`cceq_of_equilateral`, `isCentralConfig_of_equilateral`), realizability bound
  $N \le 4$ in $\mathbb{R}^3$ (`card_le_four_of_equilateral_real`,
  `not_realizable_equilateral_fin_five`), and explicit $N = 3$ and $N = 4$ regular simplex
  witnesses (`exists_equilateral_centralConfig_fin_three`,
  `exists_regular_tetrahedron_centralConfig_fin_four`).
- **Collinear configurations and fixed-line dichotomy (Propositions 3 and 4, Summary)**:
  `RemainsOnFixedLine` and `remainsOnFixedLine_barycentric_iff`, collinear cross-product
  vanishing,
  `isCentralConfig_of_collinear_not_remainsOnFixedLine` and
  `exists_const_collinear_ratios_of_not_remainsOnFixedLine`,
  `remainsOnFixedLine_or_isCentralConfig_of_pairAngularMomentum_const`,
  `isCentralConfig_iff_pairAngularMomentum_const_of_not_remainsOnFixedLine`, and non-vacuity
  witnesses including the lifted circular two-body solution.

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`):
- Sec. 4 (`\label{sec:central}`, lines 176–271): `\label{suff}`–`\label{ccsuff}`
  (`pairTriangleLambda_cross`), Proposition 1 (`pairLambda_all_eq_or_collinear`),
  `\label{centraldef}` (`pairMotion_central_iff_isCentralConfigWith`,
  `hasDerivAt_deriv_pairPos_of_isCentralConfigWith`), Proposition 2
  (`pairAngularMomentum_const_of_isCentralConfig`,
  `isCentralConfig_of_pairAngularMomentum_const_of_not_collinear`,
  `isCentralConfig_iff_pairAngularMomentum_const_of_not_collinear`), `\label{cccond}`–`\label{cceq}`
  (`pairPos_cross_pairConstraintForce_eq_cccond`, `pairPos_cross_pairConstraintForce_eq_cceq`,
  `isCentralConfig_iff_cceq_of_not_collinear`), and the regular simplex remark
  (`cceq_of_equilateral`, `isCentralConfig_of_equilateral`, `card_le_four_of_equilateral_real`,
  `not_realizable_equilateral_fin_five`, `exists_equilateral_centralConfig_fin_three`,
  `exists_regular_tetrahedron_centralConfig_fin_four`).
- Sec. 5 (lines 273–339): `\label{productij}`
  (`pairPos_cross_pairConstraintForce_eq_zero_of_collinear`), `\label{ratio12}`
  (`pairPos_cross_accel_eq_zero_of_collinear`), Proposition 3 (`\label{aijmn}`,
  `exists_const_collinear_ratios_of_not_remainsOnFixedLine`,
  `isCentralConfig_of_collinear_not_remainsOnFixedLine`), and Proposition 4
  (`remainsOnFixedLine_or_isCentralConfig_of_pairAngularMomentum_const`).
- Sec. 7 (lines 730–735): summary central-configuration dichotomy
  (`isCentralConfig_iff_pairAngularMomentum_const_of_not_remainsOnFixedLine`).
-/

public section

namespace Papers.arxiv_2410_14736

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Cross-product triangle identity and Proposition 1 -/

section PropositionOne

variable {N : ℕ}

private lemma collinear_range_of_le_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hN : N ≤ 2) (r : Fin N → E) : Collinear ℝ (Set.range r) := by
  rcases Nat.lt_or_ge N 2 with hN1 | hN2
  · have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hsub : Set.Subsingleton (Set.range r) := Set.subsingleton_range r
    rcases hsub.eq_empty_or_singleton with h | ⟨p, h⟩ <;> rw [h]
    · exact collinear_empty ℝ E
    · exact collinear_singleton ℝ p
  · obtain rfl : N = 2 := by omega
    refine (collinear_pair ℝ (r 0) (r 1)).subset ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp

/-- Equations (`\ref{suff}`)–(`\ref{ccsuff}`): the triangle multiplier relation
$-\lambda_{ij}\bm{q}_{ij} - \lambda_{jk}\bm{q}_{jk} - \lambda_{ki}\bm{q}_{ki} = 0$ implies
$(\lambda_{ki} - \lambda_{ij})(\bm{q}_{ij} \times \bm{q}_{jk}) = 0$ and
$(\lambda_{ki} - \lambda_{jk})(\bm{q}_{ij} \times \bm{q}_{jk}) = 0$. -/
theorem pairTriangleLambda_cross (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (lam : Fin N → Fin N → ℝ) (i j k : Fin N)
    (hsuff : -(lam i j • pairPos r i j) - lam j k • pairPos r j k -
      lam k i • pairPos r k i = 0) :
    (lam k i - lam i j) • (pairPos r i j).cross (pairPos r j k) = 0 ∧
      (lam k i - lam j k) • (pairPos r i j).cross (pairPos r j k) = 0 := by
  have htri : pairPos r k i = -(pairPos r i j + pairPos r j k) :=
    eq_neg_of_add_eq_zero_right (pairPos_triangle r i j k)
  have hlin : (lam k i - lam i j) • pairPos r i j + (lam k i - lam j k) • pairPos r j k = 0 := by
    rw [htri, smul_neg, sub_neg_eq_add] at hsuff
    calc (lam k i - lam i j) • pairPos r i j + (lam k i - lam j k) • pairPos r j k
        = -(lam i j • pairPos r i j) - lam j k • pairPos r j k +
            lam k i • (pairPos r i j + pairPos r j k) := by module
      _ = 0 := hsuff
  constructor
  · have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.cross (pairPos r j k)) hlin
    rw [EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero, add_zero,
      ← crossCLM_apply 0, map_zero, zero_apply] at hc
    exact hc
  · have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ (pairPos r i j).cross w) hlin
    rw [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, zero_add,
      ← crossCLM_apply _ 0, map_zero] at hc
    exact hc

/-- **Proposition 1**: for any collision-free configuration with symmetric pair multipliers
$\lambda_{ij} = \lambda_{ji}$ obeying the triangle condition (`\ref{suff}`) on distinct triples,
either all off-diagonal multipliers are equal or all bodies are collinear. -/
theorem pairLambda_all_eq_or_collinear {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : Dynamics.IsCollisionFree r) {lam : Fin N → Fin N → ℝ}
    (hlam_sym : ∀ i j, lam i j = lam j i)
    (hsuff : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      -(lam i j • pairPos r i j) - lam j k • pairPos r j k - lam k i • pairPos r k i = 0) :
    (∃ c : ℝ, ∀ α β : Fin N, α ≠ β → lam α β = c) ∨ Collinear ℝ (Set.range r) := by
  by_cases hcol : Collinear ℝ (Set.range r)
  · exact Or.inr hcol
  · left
    have hN3 : 3 ≤ N := by
      by_contra hlt
      exact hcol (collinear_range_of_le_two (by omega) r)
    have hcross_eq : ∀ a b c : Fin N, a ≠ b → b ≠ c → c ≠ a →
        (pairPos r a b).cross (pairPos r b c) ≠ 0 →
        lam a b = lam b c ∧ lam b c = lam c a := by
      intro a b c hab hbc hca hcr
      obtain ⟨h1, h2⟩ := pairTriangleLambda_cross r lam a b c (hsuff a b c hab hbc hca)
      have hki_ij : lam c a = lam a b := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hcr)
      have hki_jk : lam c a = lam b c := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hcr)
      exact ⟨hki_ij.symm.trans hki_jk, hki_jk.symm⟩
    have htri_eq : ∀ i j k : Fin N, i ≠ j → j ≠ k → k ≠ i →
        lam i j = lam j k ∧ lam j k = lam k i := by
      intro i j k hij hjk hki
      by_cases hcr : (pairPos r i j).cross (pairPos r j k) ≠ 0
      · exact hcross_eq i j k hij hjk hki hcr
      · push Not at hcr
        have hqij : pairPos r i j ≠ 0 := pairPos_ne_zero_of_isCollisionFree hr hij
        obtain ⟨s, hs⟩ := (cross_eq_zero_iff_exists_smul hqij).mp hcr
        have hs0 : s ≠ 0 := fun h0 ↦
          pairPos_ne_zero_of_isCollisionFree hr hjk (by rwa [h0, zero_smul] at hs)
        have hqik : pairPos r i k = (1 + s) • pairPos r i j := by
          have htri := pairPos_triangle r i j k
          rw [hs, pairPos_swap r i k, ← sub_eq_add_neg, sub_eq_zero] at htri
          calc pairPos r i k = pairPos r i j + s • pairPos r i j := htri.symm
            _ = (1 + s) • pairPos r i j := by module
        have h1s0 : 1 + s ≠ 0 := fun h0 ↦
          pairPos_ne_zero_of_isCollisionFree hr hki.symm (by rw [hqik, h0, zero_smul])
        have hnot_all : ∃ l : Fin N, ∀ t : ℝ, r l ≠ t • pairPos r i j +ᵥ r i := by
          by_contra hall
          push Not at hall
          apply hcol
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          exact ⟨r i, pairPos r i j, by rintro _ ⟨x, rfl⟩; exact hall x⟩
        obtain ⟨l, hl⟩ := hnot_all
        have hrj : r j = (-1 : ℝ) • pairPos r i j +ᵥ r i := by
          simp only [pairPos_apply, vadd_eq_add, neg_one_smul]; abel
        have hrk : r k = (-(1 + s)) • pairPos r i j +ᵥ r i := by
          have hsub : r i - r k = (1 + s) • pairPos r i j := by simpa [pairPos_apply] using hqik
          rw [vadd_eq_add, neg_smul, ← hsub]; abel
        have hli : l ≠ i := fun h ↦ hl 0 (by simp [h])
        have hlj : l ≠ j := fun h ↦ hl (-1) (by rw [h, hrj])
        have hlk : l ≠ k := fun h ↦ hl (-(1 + s)) (by rw [h, hrk])
        have hcr_of : ∀ x y : Fin N, ∀ c d : ℝ, c ≠ 0 →
            pairPos r x y = c • pairPos r i j → r y = d • pairPos r i j +ᵥ r i →
            (pairPos r x y).cross (pairPos r y l) ≠ 0 := by
          intro x y c d hc hxy hry h0
          have hqxy : pairPos r x y ≠ 0 := fun h ↦
            hqij ((smul_eq_zero.mp (hxy.symm.trans h)).resolve_left hc)
          obtain ⟨t, ht⟩ := (cross_eq_zero_iff_exists_smul hqxy).mp h0
          apply hl (d - t * c)
          calc r l = r y - pairPos r y l := by simp [pairPos_apply]
            _ = (d • pairPos r i j +ᵥ r i) - t • (c • pairPos r i j) := by rw [hry, ht, hxy]
            _ = (d - t * c) • pairPos r i j +ᵥ r i := by simp only [vadd_eq_add]; module
        have hijl := hcross_eq i j l hij hlj.symm hli
          (hcr_of i j 1 (-1) one_ne_zero (one_smul ℝ _).symm hrj)
        have hjkl := hcross_eq j k l hjk hlk.symm hlj
          (hcr_of j k s (-(1 + s)) hs0 hs hrk)
        have hikl := hcross_eq i k l hki.symm hlk.symm hli
          (hcr_of i k (1 + s) (-(1 + s)) h1s0 hqik hrk)
        have hij_li : lam i j = lam l i := hijl.1.trans hijl.2
        have hjk_lj : lam j k = lam l j := hjkl.1.trans hjkl.2
        have hik_li : lam i k = lam l i := hikl.1.trans hikl.2
        have hij_jk : lam i j = lam j k := by
          rw [hij_li, ← hijl.2, hlam_sym j l, ← hjk_lj]
        exact ⟨hij_jk, hij_jk.symm.trans (hij_li.trans (hik_li.symm.trans (hlam_sym i k)))⟩
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    have h_step : ∀ α β : Fin N, α ≠ β → α ≠ i₁ → lam α β = lam i₀ i₁ := by
      intro α β hαβ hα1
      have hαβ1 : lam α β = lam α i₁ := by
        by_cases hβ1 : β = i₁
        · subst hβ1; rfl
        · exact ((htri_eq α β i₁ hαβ hβ1 hα1.symm).1.trans
            (htri_eq α β i₁ hαβ hβ1 hα1.symm).2).trans (hlam_sym i₁ α)
      have hα01 : lam α i₁ = lam i₀ i₁ := by
        by_cases hα0 : α = i₀
        · subst hα0; rfl
        · exact (htri_eq α i₁ i₀ hα1 (Ne.symm h01) (Ne.symm hα0)).1.trans (hlam_sym i₁ i₀)
      exact hαβ1.trans hα01
    refine ⟨lam i₀ i₁, fun α β hαβ ↦ ?_⟩
    by_cases hα1 : α = i₁
    · subst hα1
      exact (hlam_sym i₁ β).trans (h_step β i₁ hαβ.symm hαβ.symm)
    · exact h_step α β hαβ hα1

end PropositionOne

/-! ### Central configuration equivalence and equations
-/

section CentralEquivalence

variable {N : ℕ}

/-- Equation (`\ref{centraldef}`): for $G \ne 0$, nonzero total mass $M \ne 0$, and a
collision-free configuration $q$, the pair-space proportionality
$G(\nabla_M U(q)_i - \nabla_M U(q)_j) = -\lambda \bm{q}_{ij}$ for all $i, j$ holds if and only
if $q$ is an unnormalized central configuration with multiplier $\lambda / G$. -/
theorem pairMotion_central_iff_isCentralConfigWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ} (hG : G ≠ 0) {m : Fin N → ℝ} (hM : Dynamics.totalMass m ≠ 0)
    {q : Fin N → E} (hq : Dynamics.IsCollisionFree q) (lam : ℝ) :
    (∀ i j : Fin N, G • (Dynamics.newtonianGrad m q i - Dynamics.newtonianGrad m q j) =
        -(lam • pairPos q i j)) ↔
      Dynamics.IsCentralConfigWith m q (lam / G) := by
  constructor
  · intro h
    refine Dynamics.isCentralConfigWith_iff.mpr ⟨hq, fun i ↦ ?_⟩
    have hinv : ∀ j : Fin N,
        Dynamics.newtonianGrad m q i - Dynamics.newtonianGrad m q j =
          -((lam / G) • (q i - q j)) := fun j ↦ by
      have hj := congr_arg (G⁻¹ • ·) (h i j)
      rw [smul_smul, inv_mul_cancel₀ hG, one_smul, smul_neg, smul_smul, pairPos_apply,
        inv_mul_eq_div] at hj
      exact hj
    have hsum : ∑ j : Fin N, m j • (Dynamics.newtonianGrad m q i - Dynamics.newtonianGrad m q j) =
        ∑ j : Fin N, m j • (-((lam / G) • (q i - q j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hinv j]
    have hlhs : ∑ j : Fin N, m j • (Dynamics.newtonianGrad m q i - Dynamics.newtonianGrad m q j) =
        Dynamics.totalMass m • Dynamics.newtonianGrad m q i := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Dynamics.totalMass_def,
        Dynamics.sum_smul_newtonianGrad, sub_zero]
    have hrhs : ∑ j : Fin N, m j • (-((lam / G) • (q i - q j))) =
        -(Dynamics.totalMass m • ((lam / G) • (q i - Dynamics.barycenter m q))) := by
      simp_rw [smul_neg, Finset.sum_neg_distrib, smul_comm (m _) (lam / G), ← Finset.smul_sum,
        ← Dynamics.totalMass_smul_sub_barycenter hM, smul_comm (lam / G) (Dynamics.totalMass m)]
    rw [hlhs, hrhs] at hsum
    have hsub : Dynamics.totalMass m •
        (Dynamics.newtonianGrad m q i + (lam / G) • (q i - Dynamics.barycenter m q)) = 0 := by
      rw [smul_add, hsum, neg_add_cancel]
    exact (smul_eq_zero.mp hsub).resolve_left hM
  · intro hcc i j
    rw [hcc.newtonianGrad_eq i, hcc.newtonianGrad_eq j, pairPos_apply]
    have hsub : -((lam / G) • (q i - Dynamics.barycenter m q)) -
        -((lam / G) • (q j - Dynamics.barycenter m q)) = -((lam / G) • (q i - q j)) := by
      module
    rw [hsub, smul_neg, smul_smul, mul_div_cancel₀ _ hG]

/-- Second derivative of `pairPos (r ·) i j` along a Newtonian $N$-body solution on an open set
$I \subseteq \mathbb{R}$. -/
theorem hasDerivAt_deriv_pairPos_of_isNewtonianSolutionWithGOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E} {I : Set ℝ}
    (hI : IsOpen I) (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    (i j : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s)
      (G • (Dynamics.newtonianGrad m (r t) i - Dynamics.newtonianGrad m (r t) j)) t := by
  have hev : (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s) =ᶠ[nhds t]
      fun s ↦ deriv (fun u ↦ r u i) s - deriv (fun u ↦ r u j) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have hd : HasDerivAt (fun u ↦ pairPos (r u) i j)
        (deriv (fun u ↦ r u i) s - deriv (fun u ↦ r u j) s) s := by
      refine ((hsol.differentiableAt hs i).hasDerivAt.sub
        (hsol.differentiableAt hs j).hasDerivAt).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
      simp [pairPos_apply]
    exact hd.deriv
  have hsub := (hsol.hasDerivAt_deriv ht i).sub (hsol.hasDerivAt_deriv ht j)
  rw [← smul_sub] at hsub
  exact hsub.congr_of_eventuallyEq hev

/-- Equation (`\ref{centraldef}`) along a trajectory: at any instant $t \in I$ where
`Dynamics.IsCentralConfigWith m (r t) lam` holds along a Newtonian solution on an open set $I$,
$\ddot{\bm{q}}_{ij}(t) = -(G\lambda)\bm{q}_{ij}(t)$. -/
theorem hasDerivAt_deriv_pairPos_of_isCentralConfigWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E} {I : Set ℝ}
    (hI : IsOpen I) (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I)
    {lam : ℝ} (hcc : Dynamics.IsCentralConfigWith m (r t) lam) (i j : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s)
      (-((G * lam) • pairPos (r t) i j)) t := by
  have hd := hasDerivAt_deriv_pairPos_of_isNewtonianSolutionWithGOn hI hsol ht i j
  refine hd.congr_deriv ?_
  rw [hcc.newtonianGrad_eq i, hcc.newtonianGrad_eq j, pairPos_apply]
  module

/-- Equation (`\ref{cccond}`): cross product of $\bm{q}_{ij}$ with the constraint force
$\bm{J}_{ij}$ expressed in terms of the Newtonian force triples $\bm{F}_{ijk}$. -/
theorem pairPos_cross_pairConstraintForce_eq_cccond (G : ℝ) {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r i j) =
      (pairMass m i j / Dynamics.totalMass m) •
        ∑ k ∈ (Finset.univ.erase i).erase j,
          m k • (pairPos r i j).cross
            (pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k) := by
  have hmu : pairMass m i j ≠ 0 := by
    rw [pairMass_apply]
    exact div_ne_zero (mul_ne_zero (hm i) (hm j)) hM
  have hJ : pairConstraintForce G m r i j =
      pairMass m i j • ∑ k ∈ (Finset.univ.erase i).erase j,
        (m k / Dynamics.totalMass m) •
          pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k := by
    rw [← inv_pairMass_smul_pairConstraintForce G hm hM, smul_inv_smul₀ hmu]
  rw [hJ, EuclideanSpace.cross_smul_right, ← crossCLM_apply, map_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [crossCLM_apply, EuclideanSpace.cross_smul_right, smul_smul, smul_smul]
  congr 1
  field_simp [hM]

/-- Equation (`\ref{cccond}`) zero-equivalence when $m_k \ne 0$ and $M \ne 0$. -/
theorem pairPos_cross_pairConstraintForce_zero_iff_cccond (G : ℝ)
    {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r i j) = 0 ↔
      ∑ k ∈ (Finset.univ.erase i).erase j,
        m k • (pairPos r i j).cross
          (pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k) = 0 := by
  have hmu : pairMass m i j / Dynamics.totalMass m ≠ 0 := by
    rw [pairMass_apply]
    exact div_ne_zero (div_ne_zero (mul_ne_zero (hm i) (hm j)) hM) hM
  rw [pairPos_cross_pairConstraintForce_eq_cccond G hm hM, smul_eq_zero, or_iff_right hmu]

/-- Equation (`\ref{cceq}`): static identity expressing $\bm{q}_{ij} \times \bm{J}_{ij}$ as
$-G\mu_{ij} \sum_{k \ne i,j} m_k \left(\frac{1}{q_{ik}^3} - \frac{1}{q_{jk}^3}\right)
(\bm{q}_{ij} \times \bm{q}_{jk})$. -/
theorem pairPos_cross_pairConstraintForce_eq_cceq (G : ℝ) {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r i j) =
      -(G * pairMass m i j) •
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (m k * (1 / ‖pairPos r i k‖ ^ 3 - 1 / ‖pairPos r j k‖ ^ 3)) •
            (pairPos r i j).cross (pairPos r j k) := by
  rw [pairPos_cross_pairConstraintForce_eq_cccond G hm hM, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hki_cross : (pairPos r i j).cross (pairPos r k i) =
      -((pairPos r i j).cross (pairPos r j k)) := by
    have hki : pairPos r k i = -(pairPos r i j + pairPos r j k) :=
      eq_neg_of_add_eq_zero_right (pairPos_triangle r i j k)
    rw [hki, ← neg_one_smul ℝ (pairPos r i j + pairPos r j k), EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_add_right, EuclideanSpace.cross_self, zero_add, neg_one_smul]
  have hnorm_ki : ‖pairPos r k i‖ = ‖pairPos r i k‖ := by
    rw [pairPos_swap r i k, norm_neg]
  rw [pairNewtonianForceTriple_apply, EuclideanSpace.cross_smul_right,
    EuclideanSpace.cross_add_right, EuclideanSpace.cross_add_right,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, zero_add,
    hki_cross, hnorm_ki, smul_neg, ← neg_smul, ← add_smul, smul_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  field_simp [hM]
  ring

/-- Vanishing of $\bm{q}_{ij} \times \bm{J}_{ij}$ is equivalent to Eq. (`\ref{cceq}`) when
$G \ne 0$, $m_k \ne 0$, and $M \ne 0$. -/
theorem pairPos_cross_pairConstraintForce_zero_iff_cceq {G : ℝ} (hG : G ≠ 0)
    {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r i j) = 0 ↔
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (m k * (1 / ‖pairPos r i k‖ ^ 3 - 1 / ‖pairPos r j k‖ ^ 3)) •
          (pairPos r i j).cross (pairPos r j k) = 0 := by
  have hcoef : -(G * pairMass m i j) ≠ 0 := by
    rw [pairMass_apply]
    exact neg_ne_zero.mpr (mul_ne_zero hG (div_ne_zero (mul_ne_zero (hm i) (hm j)) hM))
  rw [pairPos_cross_pairConstraintForce_eq_cceq G hm hM, smul_eq_zero, or_iff_right hcoef]

/-- A non-collinear collision-free configuration with $m_k \ne 0$ and $M \ne 0$ is a central
configuration if and only if Eqs. (`\ref{cceq}`) hold for every pair $(i, j)$. -/
theorem isCentralConfig_iff_cceq_of_not_collinear {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : Dynamics.IsCollisionFree r) (hncol : ¬ Collinear ℝ (Set.range r)) :
    Dynamics.IsCentralConfig m r ↔
      ∀ i j : Fin N,
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (m k * (1 / ‖pairPos r i k‖ ^ 3 - 1 / ‖pairPos r j k‖ ^ 3)) •
            (pairPos r i j).cross (pairPos r j k) = 0 := by
  constructor
  · intro hcc i j
    obtain ⟨lam, hcc⟩ := Dynamics.isCentralConfig_iff.mp hcc
    rw [← pairPos_cross_pairConstraintForce_zero_iff_cceq one_ne_zero hm hM]
    have hgrad := (pairMotion_central_iff_isCentralConfigWith one_ne_zero hM hr (lam * 1)).mpr
      (by simpa using hcc) i j
    rw [pairPos_cross_pairConstraintForce_eq_accel 1 hm hM, hgrad, ← neg_smul,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, smul_zero]
  · intro hcceq
    have hcross : ∀ i j : Fin N,
        (pairPos r i j).cross (Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j) =
          0 := by
      intro i j
      have hJ := (pairPos_cross_pairConstraintForce_zero_iff_cceq one_ne_zero hm hM r i j).mpr
        (hcceq i j)
      rw [pairPos_cross_pairConstraintForce_eq_accel 1 hm hM, one_smul] at hJ
      have hmu : pairMass m i j ≠ 0 := by
        rw [pairMass_apply]
        exact div_ne_zero (mul_ne_zero (hm i) (hm j)) hM
      exact (smul_eq_zero.mp hJ).resolve_left hmu
    have hex : ∀ i j : Fin N, i ≠ j →
        ∃ c : ℝ, Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j =
          -(c • pairPos r i j) := by
      intro i j hij
      obtain ⟨c, hc⟩ := (cross_eq_zero_iff_exists_smul
        (pairPos_ne_zero_of_isCollisionFree hr hij)).mp (hcross i j)
      exact ⟨-c, by rw [hc, neg_smul, neg_neg]⟩
    classical
    let lam : Fin N → Fin N → ℝ := fun i j ↦
      if hij : i = j then 0 else Classical.choose (hex i j hij)
    have hlam_eq : ∀ i j : Fin N, i ≠ j →
        Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j =
          -(lam i j • pairPos r i j) := by
      intro i j hij
      simpa [lam, hij] using Classical.choose_spec (hex i j hij)
    have hlam_sym : ∀ i j : Fin N, lam i j = lam j i := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have h1 := hlam_eq i j hij
        have h2 := hlam_eq j i (Ne.symm hij)
        have hsub : (lam i j - lam j i) • pairPos r i j = 0 := by
          have heq : -(lam i j • pairPos r i j) = -(lam j i • pairPos r i j) := by
            calc -(lam i j • pairPos r i j)
                = Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j := h1.symm
              _ = -(Dynamics.newtonianGrad m r j - Dynamics.newtonianGrad m r i) := by abel
              _ = -(-(lam j i • pairPos r j i)) := by rw [h2]
              _ = -(lam j i • pairPos r i j) := by rw [pairPos_swap r i j, smul_neg, neg_neg]
          rw [sub_smul]
          exact sub_eq_zero.mpr (neg_inj.mp heq)
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
          (pairPos_ne_zero_of_isCollisionFree hr hij))
    have hsuff : ∀ i j k : Fin N, i ≠ j → j ≠ k → k ≠ i →
        -(lam i j • pairPos r i j) - lam j k • pairPos r j k - lam k i • pairPos r k i = 0 := by
      intro i j k hij hjk hki
      rw [sub_eq_add_neg, sub_eq_add_neg, ← hlam_eq i j hij, ← hlam_eq j k hjk,
        ← hlam_eq k i hki]
      abel
    rcases pairLambda_all_eq_or_collinear hr hlam_sym hsuff with ⟨c, hc⟩ | hcol
    · refine Dynamics.isCentralConfig_iff.mpr
        ⟨c / 1, (pairMotion_central_iff_isCentralConfigWith one_ne_zero hM hr c).mp ?_⟩
      intro i j
      rw [one_smul]
      by_cases hij : i = j
      · subst hij; simp
      · rw [hlam_eq i j hij, hc i j hij]
    · exact absurd hcol hncol

end CentralEquivalence

/-! ### Proposition 2 and regular simplex remark -/

section PropositionTwoAndSimplex

variable {N : ℕ}

/-- **Proposition 2 (forward)**: every Newtonian solution that forms a central configuration at
each instant $t \in I$ conserves all individual pair angular momenta $\bm{L}_{ij}$. -/
theorem pairAngularMomentum_const_of_isCentralConfig {G : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hcc : ∀ t ∈ I, Dynamics.IsCentralConfig m (r t)) :
    ∀ i j : Fin N, ∀ t ∈ I, ∀ t₀ ∈ I,
      pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
        pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j := by
  intro i j
  have hm0 : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (Fin.pos i) hm
  refine (pairAngularMomentum_const_iff_cross_accel_zero hm0 hM hI hIc hsol i j).mpr
    fun t ht ↦ ?_
  obtain ⟨lam, hlam⟩ := Dynamics.isCentralConfig_iff.mp (hcc t ht)
  rw [hlam.newtonianGrad_eq i, hlam.newtonianGrad_eq j]
  have hsub : G • (-(lam • (r t i - Dynamics.barycenter m (r t))) -
      -(lam • (r t j - Dynamics.barycenter m (r t)))) = -((G * lam) • pairPos (r t) i j) := by
    rw [pairPos_apply]
    module
  rw [hsub, ← neg_smul, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero]

/-- **Proposition 2 (converse)**: along a Newtonian solution conserving all pair angular momenta
on an open order-connected set $I$, any non-collinear configuration at $t \in I$ is central. -/
theorem isCentralConfig_of_pairAngularMomentum_const_of_not_collinear {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hconst : ∀ i j : Fin N, ∀ t ∈ I, ∀ t₀ ∈ I,
      pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
        pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j)
    {t : ℝ} (ht : t ∈ I) (hncol : ¬ Collinear ℝ (Set.range (r t))) :
    Dynamics.IsCentralConfig m (r t) := by
  have hN3 : 3 ≤ N := by
    by_contra hlt
    exact hncol (collinear_range_of_le_two (by omega) (r t))
  have hm0 : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by omega) hm
  refine (isCentralConfig_iff_cceq_of_not_collinear hm0 hM (hsol.isCollisionFree ht) hncol).mpr
    fun i j ↦ ?_
  rw [← pairPos_cross_pairConstraintForce_zero_iff_cceq hG.ne' hm0 hM]
  exact (pairAngularMomentum_const_iff_cross_pairConstraintForce_zero hm0 hM hI hIc hsol i j).mp
    (hconst i j) t ht

/-- **Proposition 2 (equivalence)**: a Newtonian solution that stays non-collinear on $I$ forms a
central configuration at every $t \in I$ if and only if all pair angular momenta are conserved. -/
theorem isCentralConfig_iff_pairAngularMomentum_const_of_not_collinear {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hncol : ∀ t ∈ I, ¬ Collinear ℝ (Set.range (r t))) :
    (∀ t ∈ I, Dynamics.IsCentralConfig m (r t)) ↔
      ∀ i j : Fin N, ∀ t ∈ I, ∀ t₀ ∈ I,
        pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
          pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j :=
  ⟨fun hcc ↦ pairAngularMomentum_const_of_isCentralConfig hm hI hIc hsol hcc,
    fun hconst t ht ↦
      isCentralConfig_of_pairAngularMomentum_const_of_not_collinear hG hm hI hIc hsol hconst ht
        (hncol t ht)⟩

/-- Regular simplex remark (Eq. `\ref{cceq}`): if all mutual distances are equal, every term in
Eq. (`\ref{cceq}`) vanishes identically. -/
theorem cceq_of_equilateral (m : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (heq : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖)
    (i j : Fin N) :
    ∑ k ∈ (Finset.univ.erase i).erase j,
      (m k * (1 / ‖pairPos r i k‖ ^ 3 - 1 / ‖pairPos r j k‖ ^ 3)) •
        (pairPos r i j).cross (pairPos r j k) = 0 := by
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  rw [heq i k j k hik hjk, sub_self, mul_zero, zero_smul]

/-- Regular simplex remark: any collision-free equidistant configuration with $N \ge 2$ and
$M \ne 0$ is an unnormalized central configuration. -/
theorem isCentralConfig_of_equilateral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hN : 2 ≤ N) {m : Fin N → ℝ} (hM : Dynamics.totalMass m ≠ 0) {r : Fin N → E}
    (hr : Dynamics.IsCollisionFree r)
    (heq : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖) :
    Dynamics.IsCentralConfig m r := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let d : ℝ := ‖pairPos r i₀ i₁‖
  refine Dynamics.isCentralConfig_iff.mpr ⟨Dynamics.totalMass m / d ^ 3,
    (Dynamics.isCentralConfigWith_iff_pairwise hM).mpr ⟨hr, fun k ↦ ?_⟩⟩
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hdist : ‖r k - r j‖ = d := by
    simpa [d, pairPos_apply] using heq k j i₀ i₁ hkj h01
  rw [hdist, div_div_cancel_left₀ hM, one_div, sub_self, mul_zero, zero_smul]

/-- Regular simplex realizability bound: in $\mathbb{R}^3$, any collision-free equidistant
configuration has at most $N \le 4$ bodies (via `Dynamics.configDim_eq_of_equilateral`). -/
theorem card_le_four_of_equilateral_real {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : Dynamics.IsCollisionFree r)
    (heq : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖) :
    N ≤ 4 := by
  have heq' : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖r i - r j‖ = ‖r k - r l‖ := by
    simpa [pairPos_apply] using heq
  have hdim : Dynamics.configDim r = N - 1 := Dynamics.configDim_eq_of_equilateral hr heq'
  have hle : Dynamics.configDim r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Dynamics.configDim_def]
    exact Submodule.finrank_le _
  rw [finrank_euclideanSpace_fin (𝕜 := ℝ)] at hle
  omega

/-- Five equidistant bodies cannot be realized in physical three-dimensional space
`EuclideanSpace ℝ (Fin 3)` (violating the triangle conditions). -/
theorem not_realizable_equilateral_fin_five :
    ¬ ∃ r : Fin 5 → EuclideanSpace ℝ (Fin 3), ∀ i j : Fin 5, i ≠ j → ‖pairPos r i j‖ = 1 := by
  rintro ⟨r, hr1⟩
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := hr1 i j hij
    rw [pairPos_apply, heq, sub_self, norm_zero] at h0
    norm_num at h0
  have heq : ∀ i j k l : Fin 5, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖ :=
    fun i j k l hij hkl ↦ (hr1 i j hij).trans (hr1 k l hkl).symm
  have hle := card_le_four_of_equilateral_real hcf heq
  omega

/-- Witness for $N = 3$ (Lagrange equilateral triangle) in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_equilateral_centralConfig_fin_three :
    ∃ (m : Fin 3 → ℝ) (r : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ Dynamics.IsCollisionFree r ∧
      (∀ i j k l : Fin 3, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖) ∧
      ¬ Collinear ℝ (Set.range r) ∧ Dynamics.IsCentralConfig m r := by
  let m : Fin 3 → ℝ := fun _ ↦ 1
  let r : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
  have hsq : ∀ i j : Fin 3, i ≠ j → ‖r i - r j‖ ^ 2 = 2 := by
    intro i j hij
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> norm_num
  have hsqrt : ∀ i j : Fin 3, i ≠ j → ‖pairPos r i j‖ = Real.sqrt 2 := fun i j hij ↦ by
    rw [pairPos_apply, ← Real.sqrt_sq (norm_nonneg (r i - r j)), hsq i j hij]
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := hsq i j hij
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h0
    norm_num at h0
  have heq : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖ :=
    fun i j k l hij hkl ↦ (hsqrt i j hij).trans (hsqrt k l hkl).symm
  have hdim : Dynamics.configDim r = 2 := by
    simpa using Dynamics.configDim_eq_of_equilateral hcf (by simpa [pairPos_apply] using heq)
  have hncol : ¬ Collinear ℝ (Set.range r) := by
    rw [← Dynamics.configDim_le_one_iff, hdim]
    omega
  have hM : Dynamics.totalMass m ≠ 0 := by simp [m, Dynamics.totalMass_def]
  exact ⟨m, r, fun _ ↦ zero_lt_one, hcf, heq, hncol,
    isCentralConfig_of_equilateral (by decide) hM hcf heq⟩

/-- Witness for $N = 4$ (regular tetrahedron) in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_regular_tetrahedron_centralConfig_fin_four :
    ∃ (m : Fin 4 → ℝ) (r : Fin 4 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < m k) ∧ Dynamics.IsCollisionFree r ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖) ∧
      ¬ Collinear ℝ (Set.range r) ∧ Dynamics.IsCentralConfig m r := by
  let m : Fin 4 → ℝ := fun _ ↦ 1
  let r : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
      WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]]
  have hsq : ∀ i j : Fin 4, i ≠ j → ‖r i - r j‖ ^ 2 = 8 := by
    intro i j hij
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> norm_num
  have hsqrt : ∀ i j : Fin 4, i ≠ j → ‖pairPos r i j‖ = Real.sqrt 8 := fun i j hij ↦ by
    rw [pairPos_apply, ← Real.sqrt_sq (norm_nonneg (r i - r j)), hsq i j hij]
  have hcf : Dynamics.IsCollisionFree r := Dynamics.isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := hsq i j hij
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h0
    norm_num at h0
  have heq : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → ‖pairPos r i j‖ = ‖pairPos r k l‖ :=
    fun i j k l hij hkl ↦ (hsqrt i j hij).trans (hsqrt k l hkl).symm
  have hdim : Dynamics.configDim r = 3 := by
    simpa using Dynamics.configDim_eq_of_equilateral hcf (by simpa [pairPos_apply] using heq)
  have hncol : ¬ Collinear ℝ (Set.range r) := by
    rw [← Dynamics.configDim_le_one_iff, hdim]
    omega
  have hM : Dynamics.totalMass m ≠ 0 := by simp [m, Dynamics.totalMass_def]
  exact ⟨m, r, fun _ ↦ zero_lt_one, hcf, heq, hncol,
    isCentralConfig_of_equilateral (by decide) hM hcf heq⟩

end PropositionTwoAndSimplex

/-! ### Fixed-line motion, collinear identities, and Proposition 3 -/

section CollinearAndPropThree

variable {N : ℕ}

/-- A trajectory `r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)` **remains on a fixed line** on
$I \subseteq \mathbb{R}$ if there is a fixed nonzero direction $u \in \mathbb{R}^3$ such that all
pair position vectors $\bm{q}_{ij}(t)$ are scalar multiples of $u$ for every $t \in I$. -/
def RemainsOnFixedLine (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
    ∀ t ∈ I, ∀ i j : Fin N, ∃ c : ℝ, pairPos (r t) i j = c • u

lemma remainsOnFixedLine_def (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    RemainsOnFixedLine r I =
      (∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
        ∀ t ∈ I, ∀ i j : Fin N, ∃ c : ℝ, pairPos (r t) i j = c • u) := by rfl

@[simp, grind =]
lemma remainsOnFixedLine_iff {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    RemainsOnFixedLine r I ↔
      ∃ u : EuclideanSpace ℝ (Fin 3), ¬ u = 0 ∧
        ∀ t ∈ I, ∀ i j : Fin N, ∃ c : ℝ, r t i - r t j = c • u := by
  simp only [remainsOnFixedLine_def, pairPos_apply, ne_eq]

/-- When `Dynamics.totalMass m ≠ 0`, `RemainsOnFixedLine r I` is equivalent to all barycentric
displacements $\bm{r}_k(t) - \bm{R}(t)$ lying along a single fixed direction $u \ne 0$. -/
theorem remainsOnFixedLine_barycentric_iff {m : Fin N → ℝ} (hM : Dynamics.totalMass m ≠ 0)
    (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    RemainsOnFixedLine r I ↔
      ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧
        ∀ t ∈ I, ∀ k : Fin N, ∃ c : ℝ, r t k - Dynamics.barycenter m (r t) = c • u := by
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, fun t ht k ↦ ?_⟩
    choose c hc using fun j : Fin N ↦ h t ht k j
    refine ⟨(Dynamics.totalMass m)⁻¹ * ∑ j : Fin N, m j * c j, ?_⟩
    have hsum := Dynamics.totalMass_smul_sub_barycenter hM (r t) k
    have hcomb : ∑ j : Fin N, m j • (r t k - r t j) = (∑ j : Fin N, m j * c j) • u := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pairPos_apply, hc j, smul_smul]
    rw [hcomb] at hsum
    have hinv := congr_arg ((Dynamics.totalMass m)⁻¹ • ·) hsum
    simpa [smul_smul, inv_mul_cancel₀ hM] using hinv
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, fun t ht i j ↦ ?_⟩
    obtain ⟨ci, hci⟩ := h t ht i
    obtain ⟨cj, hcj⟩ := h t ht j
    refine ⟨ci - cj, ?_⟩
    calc pairPos (r t) i j
        = (r t i - Dynamics.barycenter m (r t)) - (r t j - Dynamics.barycenter m (r t)) := by
          rw [pairPos_apply]; abel
      _ = ci • u - cj • u := by rw [hci, hcj]
      _ = (ci - cj) • u := by rw [sub_smul]

private lemma collinear_exists_dir {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : Fin N → E} (hcol : Collinear ℝ (Set.range r)) :
    ∃ v : E, ∀ i j : Fin N, ∃ c : ℝ, pairPos r i j = c • v := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range r)).mp hcol
  refine ⟨v, fun i j ↦ ?_⟩
  obtain ⟨ci, hci⟩ := hv (r i) (Set.mem_range_self i)
  obtain ⟨cj, hcj⟩ := hv (r j) (Set.mem_range_self j)
  refine ⟨ci - cj, ?_⟩
  rw [pairPos_apply, hci, hcj, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, sub_smul]

/-- In a collinear configuration, $\bm{q}_{ij} \times \bm{F}_{abc} = 0$ for all index tuples
$(i, j, a, b, c)$. -/
theorem pairPos_cross_pairNewtonianForceTriple_eq_zero_of_collinear (G M : ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r))
    (i j a b c : Fin N) :
    (pairPos r i j).cross (pairNewtonianForceTriple G M (pairPos r) a b c) = 0 := by
  obtain ⟨v, hv⟩ := collinear_exists_dir hcol
  obtain ⟨cij, hcij⟩ := hv i j
  obtain ⟨cab, hcab⟩ := hv a b
  obtain ⟨cbc, hcbc⟩ := hv b c
  obtain ⟨cca, hcca⟩ := hv c a
  rw [pairNewtonianForceTriple_apply, hcij, hcab, hcbc, hcca, smul_smul, smul_smul, smul_smul,
    ← add_smul, ← add_smul, smul_smul, EuclideanSpace.cross_smul_left,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, smul_zero]

/-- Equation (`\ref{productij}`): in a collinear configuration, $\bm{q}_{ij} \times \bm{J}_{ab} = 0$
for all pairs $(i, j)$ and $(a, b)$. -/
theorem pairPos_cross_pairConstraintForce_eq_zero_of_collinear (G : ℝ) (m : Fin N → ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r))
    (i j a b : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r a b) = 0 := by
  rw [pairConstraintForce_def, ← crossCLM_apply, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [crossCLM_apply, pairMultiplier_def, EuclideanSpace.cross_smul_right,
    pairPos_cross_pairNewtonianForceTriple_eq_zero_of_collinear G (Dynamics.totalMass m) hcol,
    smul_zero]

/-- Equation (`\ref{ratio12}`): in a collinear configuration,
$\bm{q}_{ij} \times G(\nabla_M U(r)_a - \nabla_M U(r)_b) = 0$ for all pairs $(i, j)$ and $(a, b)$.
-/
theorem pairPos_cross_accel_eq_zero_of_collinear (G : ℝ) (m : Fin N → ℝ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range r))
    (i j a b : Fin N) :
    (pairPos r i j).cross (G • (Dynamics.newtonianGrad m r a - Dynamics.newtonianGrad m r b)) =
      0 := by
  obtain ⟨v, hv⟩ := collinear_exists_dir hcol
  have hgrad_smul : ∀ x : Fin N, ∃ cx : ℝ, Dynamics.newtonianGrad m r x = cx • v := by
    intro x
    have hchoose : ∀ y, r y - r x = Classical.choose (hv y x) • v :=
      fun y ↦ by simpa [pairPos_apply] using Classical.choose_spec (hv y x)
    have hsum : Dynamics.newtonianGrad m r x =
        (∑ y ∈ Finset.univ.erase x,
          (m y / ‖r x - r y‖ ^ 3) * Classical.choose (hv y x)) • v := by
      rw [Dynamics.newtonianGrad_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hchoose y, smul_smul]
    exact ⟨_, hsum⟩
  obtain ⟨cij, hcij⟩ := hv i j
  obtain ⟨ca, hca⟩ := hgrad_smul a
  obtain ⟨cb, hcb⟩ := hgrad_smul b
  rw [hcij, hca, hcb, ← sub_smul, smul_smul, EuclideanSpace.cross_smul_left,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, smul_zero]

private lemma unitVec_const_of_cross_deriv_zero
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hIc : I.OrdConnected)
    (hf_ne : ∀ t ∈ I, f t ≠ 0) (hf_diff : ∀ t ∈ I, DifferentiableAt ℝ f t)
    (hcross : ∀ t ∈ I, (f t).cross (deriv f t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ f t = c • f t₀ := by
  have hderiv0 : ∀ τ ∈ I, HasDerivAt (fun s ↦ ‖f s‖⁻¹ • f s) 0 τ := by
    intro τ hτ
    have hfτ := (hf_diff τ hτ).hasDerivAt
    have hne : f τ ≠ 0 := hf_ne τ hτ
    have hnorm_ne : ‖f τ‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hnorm : HasDerivAt (fun s ↦ ‖f s‖) (‖f τ‖⁻¹ * ⟪f τ, deriv f τ⟫_ℝ) τ := by
      have hsq : HasDerivAt (fun s ↦ √(‖f s‖ ^ 2))
          ((2 * ⟪f τ, deriv f τ⟫_ℝ) / (2 * √(‖f τ‖ ^ 2))) τ :=
        hfτ.norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)
      refine (hsq.congr_of_eventuallyEq
        (.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (f s))).symm)).congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (f τ))]
      field_simp [hnorm_ne]
    have hinv : HasDerivAt (fun s ↦ ‖f s‖⁻¹)
        (-(‖f τ‖⁻¹ * ⟪f τ, deriv f τ⟫_ℝ) / ‖f τ‖ ^ 2) τ :=
      hnorm.fun_inv hnorm_ne
    obtain ⟨α, hα⟩ := (cross_eq_zero_iff_exists_smul hne).mp (hcross τ hτ)
    have hsmul := hinv.smul hfτ
    refine hsmul.congr_deriv ?_
    have hinner : ⟪f τ, deriv f τ⟫_ℝ = α * ‖f τ‖ ^ 2 := by
      rw [hα, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
    rw [hinner, hα]
    have hcoef : ‖f τ‖⁻¹ * α + -(‖f τ‖⁻¹ * (α * ‖f τ‖ ^ 2)) / ‖f τ‖ ^ 2 = 0 := by
      field_simp [hnorm_ne]
      ring
    calc ‖f τ‖⁻¹ • α • f τ + (-(‖f τ‖⁻¹ * (α * ‖f τ‖ ^ 2)) / ‖f τ‖ ^ 2) • f τ
        = (‖f τ‖⁻¹ * α + -(‖f τ‖⁻¹ * (α * ‖f τ‖ ^ 2)) / ‖f τ‖ ^ 2) • f τ := by
          rw [smul_smul, ← add_smul]
      _ = 0 := by rw [hcoef, zero_smul]
  have hconst : ∀ t ∈ I, ‖f t‖⁻¹ • f t = ‖f t₀‖⁻¹ • f t₀ := by
    intro t ht
    have hle_eq : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b →
        ‖f b‖⁻¹ • f b = ‖f a‖⁻¹ • f a := by
      intro a b ha hb hab
      have hsub : Set.Icc a b ⊆ I := hIc.out ha hb
      have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ ↦ (hderiv0 τ (hsub hτ)).hasDerivWithinAt)
        (fun _ _ ↦ by rw [norm_zero])
        (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      rw [zero_mul] at hbound
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
    rcases le_total t₀ t with hle | hle
    · exact hle_eq ht₀ ht hle
    · exact (hle_eq ht ht₀ hle).symm
  intro t ht
  refine ⟨‖f t‖ / ‖f t₀‖, div_pos (norm_pos_iff.mpr (hf_ne t ht))
    (norm_pos_iff.mpr (hf_ne t₀ ht₀)), ?_⟩
  have h1 := congr_arg (‖f t‖ • ·) (hconst t ht)
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hf_ne t ht)), one_smul, smul_smul,
    ← div_eq_mul_inv] at h1
  exact h1

private lemma differentiableAt_pairPos {G : ℝ} {m : Fin N → ℝ}
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) (i j : Fin N) :
    DifferentiableAt ℝ (fun s ↦ pairPos (r s) i j) t :=
  ((hsol.differentiableAt ht i).sub (hsol.differentiableAt ht j)).congr_of_eventuallyEq
    (.of_forall fun s ↦ pairPos_apply (r s) i j)

private lemma hasDerivAt_pairPos {G : ℝ} {m : Fin N → ℝ}
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) (i j : Fin N) :
    HasDerivAt (fun s ↦ pairPos (r s) i j)
      (pairPos (fun k ↦ deriv (fun u ↦ r u k) t) i j) t := by
  refine (((hsol.differentiableAt ht i).hasDerivAt.sub
    (hsol.differentiableAt ht j).hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun s ↦ pairPos_apply (r s) i j)).congr_deriv
    (pairPos_apply (fun k ↦ deriv (fun u ↦ r u k) t) i j).symm

private lemma remainsOnFixedLine_empty (r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)) :
    RemainsOnFixedLine r ∅ := by
  refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, fun _ ht ↦ absurd ht (Set.notMem_empty _)⟩
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp at h0

private lemma remainsOnFixedLine_of_collinear_cross_deriv_zero
    {m : Fin N → ℝ} {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hIc : I.OrdConnected) {G : ℝ}
    (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hcol : ∀ t ∈ I, Collinear ℝ (Set.range (r t))) {i₀ j₀ : Fin N} (hij₀ : i₀ ≠ j₀)
    (hzero : ∀ t ∈ I, (pairPos (r t) i₀ j₀).cross (deriv (fun u ↦ pairPos (r u) i₀ j₀) t) = 0) :
    RemainsOnFixedLine r I := by
  by_cases hIne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hIne
    let u : EuclideanSpace ℝ (Fin 3) := pairPos (r t₀) i₀ j₀
    have hu : u ≠ 0 := pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht₀) hij₀
    have hline_pair : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ pairPos (r t) i₀ j₀ = c • u :=
      unitVec_const_of_cross_deriv_zero hIc
        (fun t ht ↦ pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht) hij₀)
        (fun t ht ↦ differentiableAt_pairPos hsol ht i₀ j₀) hzero ht₀
    refine ⟨u, hu, fun t ht i j ↦ ?_⟩
    obtain ⟨c₀, _, hc₀⟩ := hline_pair t ht
    obtain ⟨v, hv⟩ := collinear_exists_dir (hcol t ht)
    obtain ⟨c_ij, hc_ij⟩ := hv i j
    obtain ⟨c_01, hc_01⟩ := hv i₀ j₀
    have hc_01_ne : c_01 ≠ 0 := fun h0 ↦
      pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht) hij₀
        (by rwa [h0, zero_smul] at hc_01)
    refine ⟨(c_ij / c_01) * c₀, ?_⟩
    have hq : pairPos (r t) i j = (c_ij / c_01) • pairPos (r t) i₀ j₀ := by
      rw [hc_ij, hc_01, smul_smul, div_mul_cancel₀ _ hc_01_ne]
    rw [hq, hc₀, smul_smul]
  · rw [Set.not_nonempty_iff_eq_empty] at hIne
    subst hIne
    exact remainsOnFixedLine_empty r

/-- **Proposition 3 (constant collinear ratios and Eqs. `\ref{aijmn:a}`, `\ref{aijmn:b}`,
`\ref{aijmn:c}`)**: on an open order-connected interval $I$ where a Newtonian solution remains
collinear at every instant without remaining on a fixed line, all pairwise ratios
$\bm{q}_{ij}(t) = a^{m,n}_{i,j} \bm{q}_{mn}(t)$ ($m \ne n$) are constant on $I$ and satisfy
Eqs. (`\ref{aijmn:a}`)–(`\ref{aijmn:c}`). -/
theorem exists_const_collinear_ratios_of_not_remainsOnFixedLine (hN : 2 ≤ N)
    {G : ℝ} {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hcol : ∀ t ∈ I, Collinear ℝ (Set.range (r t))) (hnfix : ¬ RemainsOnFixedLine r I) :
    ∃ a : Fin N → Fin N → Fin N → Fin N → ℝ,
      (∀ t ∈ I, ∀ m' n' i j : Fin N, m' ≠ n' →
        pairPos (r t) i j = a m' n' i j • pairPos (r t) m' n') ∧
      (∀ m' n' i j : Fin N,
        a m' n' i j = -a m' n' j i ∧ a m' n' i j = -a n' m' i j) ∧
      (∀ m' n' p q i j : Fin N, p ≠ q →
        a m' n' p q * a p q i j = a m' n' i j) ∧
      (∀ m' n' i j k : Fin N,
        a m' n' i j + a m' n' j k + a m' n' k i = 0) := by
  have hIne : I.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnfix (hempty ▸ remainsOnFixedLine_empty r)
  obtain ⟨t₀, ht₀⟩ := hIne
  have hm0 : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by omega) hm
  have hL_const : ∀ i j : Fin N, ∀ t ∈ I, ∀ s ∈ I,
      pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
        pairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s) i j := fun i j ↦
    (pairAngularMomentum_const_iff_cross_pairConstraintForce_zero hm0 hM hI hIc hsol i j).mpr
      fun t ht ↦ pairPos_cross_pairConstraintForce_eq_zero_of_collinear G m (hcol t ht) i j i j
  have hcross_const : ∀ i j : Fin N, ∀ t ∈ I, ∀ s ∈ I,
      (pairPos (r t) i j).cross (deriv (fun u ↦ pairPos (r u) i j) t) =
        (pairPos (r s) i j).cross (deriv (fun u ↦ pairPos (r u) i j) s) := by
    intro i j t ht s hs
    have hL := hL_const i j t ht s hs
    simp only [pairAngularMomentum_apply] at hL
    have hmu : pairMass m i j ≠ 0 := by
      rw [pairMass_apply]
      exact div_ne_zero (mul_ne_zero (hm0 i) (hm0 j)) hM
    rw [(hasDerivAt_pairPos hsol ht i j).deriv, (hasDerivAt_pairPos hsol hs i j).deriv]
    exact smul_right_injective _ hmu hL
  have hcross_ne : ∀ m' n' : Fin N, m' ≠ n' → ∀ t ∈ I,
      (pairPos (r t) m' n').cross (deriv (fun u ↦ pairPos (r u) m' n') t) ≠ 0 := by
    intro m' n' hm'n' t ht h0
    apply hnfix
    refine remainsOnFixedLine_of_collinear_cross_deriv_zero hIc hsol hcol hm'n' fun s hs ↦ ?_
    rw [hcross_const m' n' s hs t ht, h0]
  classical
  let a : Fin N → Fin N → Fin N → Fin N → ℝ := fun m' n' i j ↦
    if m' = n' then 0
    else ⟪pairPos (r t₀) i j, pairPos (r t₀) m' n'⟫_ℝ / ‖pairPos (r t₀) m' n'‖ ^ 2
  have ha_t : ∀ t ∈ I, ∀ m' n' i j : Fin N, m' ≠ n' →
      pairPos (r t) i j = a m' n' i j • pairPos (r t) m' n' := by
    intro t ht m' n' i j hm'n'
    let q₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ pairPos (r s) m' n'
    let q₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ pairPos (r s) i j
    let α : ℝ → ℝ := fun s ↦ ⟪q₂ s, q₁ s⟫_ℝ / ‖q₁ s‖ ^ 2
    have hq₁_ne : ∀ s ∈ I, q₁ s ≠ 0 :=
      fun s hs ↦ pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree hs) hm'n'
    have hq₁_diff : ∀ s ∈ I, DifferentiableAt ℝ q₁ s :=
      fun s hs ↦ differentiableAt_pairPos hsol hs m' n'
    have hq₂_diff : ∀ s ∈ I, DifferentiableAt ℝ q₂ s :=
      fun s hs ↦ differentiableAt_pairPos hsol hs i j
    have hq₂_eq : ∀ s ∈ I, q₂ s = α s • q₁ s := by
      intro s hs
      obtain ⟨v, hv⟩ := collinear_exists_dir (hcol s hs)
      obtain ⟨c₂, hc₂⟩ := hv i j
      obtain ⟨c₁, hc₁⟩ := hv m' n'
      have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hq₁_ne s hs (by dsimp [q₁]; rwa [h0, zero_smul] at hc₁)
      have hq_sc : q₂ s = (c₂ / c₁) • q₁ s := by
        change pairPos (r s) i j = (c₂ / c₁) • pairPos (r s) m' n'
        rw [hc₂, hc₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]
      have hα_eq : α s = c₂ / c₁ := by
        dsimp [α]
        rw [hq_sc, real_inner_smul_left, real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq₁_ne s hs)))]
      rw [hq_sc, hα_eq]
    have hα_diff : ∀ s ∈ I, DifferentiableAt ℝ α s := fun s hs ↦
      (DifferentiableAt.inner ℝ (hq₂_diff s hs) (hq₁_diff s hs)).fun_div
        (DifferentiableAt.norm_sq ℝ (hq₁_diff s hs))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq₁_ne s hs)))
    have hcr : ∀ τ ∈ I,
        (q₂ τ).cross (deriv q₂ τ) = (α τ ^ 2) • ((q₁ τ).cross (deriv q₁ τ)) := by
      intro τ hτ
      have hev_eq : q₂ =ᶠ[nhds τ] fun u ↦ α u • q₁ u := by
        filter_upwards [hI.mem_nhds hτ] with u hu
        exact hq₂_eq u hu
      have hdq₂ := ((hα_diff τ hτ).hasDerivAt.smul
        (hq₁_diff τ hτ).hasDerivAt).congr_of_eventuallyEq hev_eq
      rw [hq₂_eq τ hτ, hdq₂.deriv]
      simp only [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_left,
        EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, add_zero,
        smul_smul, sq]
    have hsq_eq : ∀ s ∈ I, α s ^ 2 = α t₀ ^ 2 := fun s hs ↦ by
      have hcomb : (α s ^ 2 - α t₀ ^ 2) • ((q₁ t₀).cross (deriv q₁ t₀)) = 0 := by
        rw [sub_smul, ← hcr t₀ ht₀, ← hcross_const i j s hs t₀ ht₀, hcr s hs,
          hcross_const m' n' s hs t₀ ht₀, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right (hcross_ne m' n' hm'n' t₀ ht₀))
    have hconst_le : ∀ {u v : ℝ}, u ∈ I → v ∈ I → u ≤ v → α v = α u := by
      intro u v hu hv huv
      rcases eq_or_ne (α u) 0 with h0 | hne0
      · have hsq := (hsq_eq v hv).trans (hsq_eq u hu).symm
        rw [h0, zero_pow two_ne_zero] at hsq
        exact (sq_eq_zero_iff.mp hsq).trans h0.symm
      · by_contra hne
        have hneg : α v = -α u :=
          (sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq_eq v hv).trans (hsq_eq u hu).symm)).resolve_left hne
        have hsub : Set.Icc u v ⊆ I := hIc.out hu hv
        have hcont : ContinuousOn α (Set.Icc u v) :=
          fun τ hτ ↦ (hα_diff τ (hsub hτ)).continuousAt.continuousWithinAt
        have hzero : ∃ τ ∈ Set.Icc u v, α τ = 0 := by
          rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
          · exact intermediate_value_Icc huv hcont ⟨hlt0.le, by rw [hneg]; linarith⟩
          · exact intermediate_value_Icc' huv hcont ⟨by rw [hneg]; linarith, hgt0.le⟩
        obtain ⟨τ, hτ, hατ⟩ := hzero
        have hsq := (hsq_eq τ (hsub hτ)).trans (hsq_eq u hu).symm
        rw [hατ, zero_pow two_ne_zero] at hsq
        exact hne0 (sq_eq_zero_iff.mp hsq.symm)
    have hα_t : α t = α t₀ := by
      rcases le_total t₀ t with hle | hle
      · exact hconst_le ht₀ ht hle
      · exact (hconst_le ht ht₀ hle).symm
    have ha_val : a m' n' i j = α t₀ := by simp [a, hm'n', α, q₁, q₂]
    rw [ha_val, ← hα_t]
    exact hq₂_eq t ht
  refine ⟨a, ha_t, ?_, ?_, ?_⟩
  · intro m' n' i j
    by_cases hmn : m' = n'
    · subst hmn; simp [a]
    · constructor
      · simp only [a, hmn, ↓reduceIte, pairPos_swap (r t₀) i j, inner_neg_left, neg_div, neg_neg]
      · simp only [a, hmn, Ne.symm hmn, ↓reduceIte, pairPos_swap (r t₀) m' n', inner_neg_right,
          norm_neg, neg_div, neg_neg]
  · intro m' n' p q i j hpq
    by_cases hmn : m' = n'
    · simp [a, hmn]
    · have hq0 : pairPos (r t₀) m' n' ≠ 0 :=
        pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht₀) hmn
      have heq1 := ha_t t₀ ht₀ m' n' i j hmn
      have heq2 := ha_t t₀ ht₀ p q i j hpq
      have heq3 := ha_t t₀ ht₀ m' n' p q hmn
      rw [heq3, smul_smul] at heq2
      have hdiff : (a m' n' p q * a p q i j - a m' n' i j) • pairPos (r t₀) m' n' = 0 := by
        rw [sub_smul, mul_comm (a m' n' p q), ← heq2, ← heq1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hq0)
  · intro m' n' i j k
    by_cases hmn : m' = n'
    · simp [a, hmn]
    · have hq0 : pairPos (r t₀) m' n' ≠ 0 :=
        pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht₀) hmn
      have hcomb : (a m' n' i j + a m' n' j k + a m' n' k i) • pairPos (r t₀) m' n' = 0 := by
        rw [add_smul, add_smul, ← ha_t t₀ ht₀ m' n' i j hmn, ← ha_t t₀ ht₀ m' n' j k hmn,
          ← ha_t t₀ ht₀ m' n' k i hmn, pairPos_triangle]
      exact (smul_eq_zero.mp hcomb).resolve_right hq0

/-- **Proposition 3**: on an open order-connected set $I$, any collinear Newtonian $N$-body
solution ($N \ge 2$) that does not remain on a fixed line forms a central configuration at every
$t \in I$. -/
theorem isCentralConfig_of_collinear_not_remainsOnFixedLine (hN : 2 ≤ N)
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hcol : ∀ t ∈ I, Collinear ℝ (Set.range (r t))) (hnfix : ¬ RemainsOnFixedLine r I) :
    ∀ t ∈ I, Dynamics.IsCentralConfig m (r t) := by
  obtain ⟨a, ha_t, _, _, _⟩ :=
    exists_const_collinear_ratios_of_not_remainsOnFixedLine hN hm hI hIc hsol hcol hnfix
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by omega) hm
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  intro t ht
  have hcr01 : (pairPos (r t) i₀ i₁).cross
      (G • (Dynamics.newtonianGrad m (r t) i₀ - Dynamics.newtonianGrad m (r t) i₁)) = 0 :=
    pairPos_cross_accel_eq_zero_of_collinear G m (hcol t ht) i₀ i₁ i₀ i₁
  obtain ⟨c01, hc01⟩ := (cross_eq_zero_iff_exists_smul
    (pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht) h01)).mp hcr01
  let lam : ℝ := -c01
  have h01_eq : G • (Dynamics.newtonianGrad m (r t) i₀ - Dynamics.newtonianGrad m (r t) i₁) =
      -(lam • pairPos (r t) i₀ i₁) := by
    rw [hc01]
    simp [lam]
  refine Dynamics.isCentralConfig_iff.mpr ⟨lam / G,
    (pairMotion_central_iff_isCentralConfigWith hG.ne' hM (hsol.isCollisionFree ht) lam).mp
      fun i j ↦ ?_⟩
  have hev_vel : (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s) =ᶠ[nhds t]
      fun s ↦ a i₀ i₁ i j • deriv (fun u ↦ pairPos (r u) i₀ i₁) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    have hev_s : (fun u ↦ pairPos (r u) i j) =ᶠ[nhds s]
        fun u ↦ a i₀ i₁ i j • pairPos (r u) i₀ i₁ := by
      filter_upwards [hI.mem_nhds hs] with u hu
      exact ha_t u hu i₀ i₁ i j h01
    exact hev_s.deriv_eq.trans
      ((differentiableAt_pairPos hsol hs i₀ i₁).hasDerivAt.const_smul (a i₀ i₁ i j)).deriv
  have hd_ij := hasDerivAt_deriv_pairPos_of_isNewtonianSolutionWithGOn hI hsol ht i j
  have hd_01 : HasDerivAt (fun s ↦ a i₀ i₁ i j • deriv (fun u ↦ pairPos (r u) i₀ i₁) s)
      (a i₀ i₁ i j • (G • (Dynamics.newtonianGrad m (r t) i₀ -
        Dynamics.newtonianGrad m (r t) i₁))) t :=
    (hasDerivAt_deriv_pairPos_of_isNewtonianSolutionWithGOn hI hsol ht i₀ i₁).const_smul
      (a i₀ i₁ i j)
  have hacc_eq : G • (Dynamics.newtonianGrad m (r t) i - Dynamics.newtonianGrad m (r t) j) =
      a i₀ i₁ i j • (G • (Dynamics.newtonianGrad m (r t) i₀ -
        Dynamics.newtonianGrad m (r t) i₁)) :=
    hd_ij.unique (hd_01.congr_of_eventuallyEq hev_vel)
  rw [hacc_eq, h01_eq, smul_neg, smul_smul, mul_comm (a i₀ i₁ i j) lam, ← smul_smul,
    ← ha_t t ht i₀ i₁ i j h01]

end CollinearAndPropThree

/-! ### Proposition 4, Summary dichotomy, and non-vacuity witnesses -/

section PropFourAndSummary

variable {N : ℕ}

private lemma isCentralConfig_of_tendsto {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {q : ι → Fin N → E} {q₀ : Fin N → E}
    (hq : Filter.Tendsto q l (nhds q₀)) (hq₀ : Dynamics.IsCollisionFree q₀)
    (hcc : ∀ᶠ κ in l, Dynamics.IsCentralConfig m (q κ)) :
    Dynamics.IsCentralConfig m q₀ := by
  have hqk : ∀ k : Fin N, Filter.Tendsto (fun κ ↦ q κ k) l (nhds (q₀ k)) :=
    fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hq
  have hbary : Filter.Tendsto (fun κ ↦ Dynamics.barycenter m (q κ)) l
      (nhds (Dynamics.barycenter m q₀)) := by
    simp only [Dynamics.barycenter_def]
    exact (tendsto_finsetSum Finset.univ fun j _ ↦ (hqk j).const_smul (m j)).const_smul _
  have hnormSq : Filter.Tendsto
      (fun κ ↦ Dynamics.massNormSq m (fun k ↦ q κ k - Dynamics.barycenter m (q κ))) l
      (nhds (Dynamics.massNormSq m (fun k ↦ q₀ k - Dynamics.barycenter m q₀))) := by
    simp only [Dynamics.massNormSq_eq_sum]
    exact tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_const_nhds.mul ((((hqk k).sub hbary).norm).pow 2)
  have hpot : Filter.Tendsto (fun κ ↦ Dynamics.newtonianPotential m (q κ)) l
      (nhds (Dynamics.newtonianPotential m q₀)) := by
    simp only [Dynamics.newtonianPotential_def]
    refine tendsto_finsetSum _ fun p hp ↦ ?_
    exact tendsto_const_nhds.div (((hqk p.1).sub (hqk p.2)).norm)
      (hq₀.norm_sub_ne_zero (Finset.mem_filter.mp hp).2.ne)
  have hgrad : ∀ k : Fin N, Filter.Tendsto (fun κ ↦ Dynamics.newtonianGrad m (q κ) k) l
      (nhds (Dynamics.newtonianGrad m q₀ k)) := by
    intro k
    simp only [Dynamics.newtonianGrad_apply]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact (tendsto_const_nhds.div ((((hqk k).sub (hqk j)).norm).pow 3)
      (pow_ne_zero 3 (hq₀.norm_sub_ne_zero hkj))).smul ((hqk j).sub (hqk k))
  let lam : ι → ℝ := fun κ ↦ Dynamics.newtonianPotential m (q κ) /
    Dynamics.massNormSq m (fun k ↦ q κ k - Dynamics.barycenter m (q κ))
  let lam₀ : ℝ := Dynamics.newtonianPotential m q₀ /
    Dynamics.massNormSq m (fun k ↦ q₀ k - Dynamics.barycenter m q₀)
  have hI_pos : 0 < Dynamics.massNormSq m (fun k ↦ q₀ k - Dynamics.barycenter m q₀) :=
    Dynamics.massNormSq_recenter_pos hm hN hq₀
  have hlam : Filter.Tendsto lam l (nhds lam₀) := hpot.div hnormSq hI_pos.ne'
  refine Dynamics.isCentralConfig_iff.mpr
    ⟨lam₀, Dynamics.isCentralConfigWith_iff.mpr ⟨hq₀, fun k ↦ ?_⟩⟩
  have hev_zero : ∀ᶠ κ in l,
      Dynamics.newtonianGrad m (q κ) k + lam κ • (q κ k - Dynamics.barycenter m (q κ)) = 0 := by
    filter_upwards [hcc] with κ hκ
    obtain ⟨lam', hlam'⟩ := Dynamics.isCentralConfig_iff.mp hκ
    dsimp only [lam]
    rw [← hlam'.lam_eq_div_massNormSq hm hN]
    exact hlam'.eq_zero k
  have htend_res : Filter.Tendsto
      (fun κ ↦ Dynamics.newtonianGrad m (q κ) k + lam κ • (q κ k - Dynamics.barycenter m (q κ))) l
      (nhds (Dynamics.newtonianGrad m q₀ k + lam₀ • (q₀ k - Dynamics.barycenter m q₀))) :=
    (hgrad k).add (hlam.smul ((hqk k).sub hbary))
  exact tendsto_nhds_unique htend_res (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))

private lemma exists_cross_ne_zero_of_not_collinear {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : Dynamics.IsCollisionFree r) (hncol : ¬ Collinear ℝ (Set.range r)) :
    ∃ i j k : Fin N, i ≠ j ∧ j ≠ k ∧ (pairPos r i j).cross (pairPos r j k) ≠ 0 := by
  have hN3 : 3 ≤ N := by
    by_contra hlt
    exact hncol (collinear_range_of_le_two (by omega) r)
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hnot_all : ∃ k : Fin N, ∀ t : ℝ, r k ≠ t • pairPos r i₀ i₁ +ᵥ r i₀ := by
    by_contra hall
    push Not at hall
    apply hncol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨r i₀, pairPos r i₀ i₁, by rintro _ ⟨x, rfl⟩; exact hall x⟩
  obtain ⟨k, hk⟩ := hnot_all
  have h1k : i₁ ≠ k := fun h ↦ hk (-1) (by
    simp only [h, pairPos_apply, vadd_eq_add, neg_one_smul]
    abel)
  refine ⟨i₀, i₁, k, h01, h1k, fun hcr ↦ ?_⟩
  obtain ⟨t, ht⟩ := (cross_eq_zero_iff_exists_smul
    (pairPos_ne_zero_of_isCollisionFree hr h01)).mp hcr
  apply hk (-(1 + t))
  calc r k = r i₁ - pairPos r i₁ k := by simp [pairPos_apply]
    _ = r i₁ - t • pairPos r i₀ i₁ := by rw [ht]
    _ = -(1 + t) • pairPos r i₀ i₁ +ᵥ r i₀ := by simp only [pairPos_apply, vadd_eq_add]; module

/-- **Proposition 4**: on an open order-connected interval $I$, any Newtonian $N$-body solution
that conserves all individual pair angular momenta either remains on a fixed line throughout $I$ or
forms a central configuration at every instant $t \in I$. -/
theorem remainsOnFixedLine_or_isCentralConfig_of_pairAngularMomentum_const {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hconst : ∀ i j : Fin N, ∀ t ∈ I, ∀ t₀ ∈ I,
      pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
        pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j) :
    RemainsOnFixedLine r I ∨ ∀ t ∈ I, Dynamics.IsCentralConfig m (r t) := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · left
    refine ⟨WithLp.toLp 2 ![1, 0, 0], fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp at h0, fun _ _ i j ↦ ?_⟩
    have hij : i = j := by omega
    subst hij
    exact ⟨0, by simp⟩
  · by_cases hcol : ∀ t ∈ I, Collinear ℝ (Set.range (r t))
    · by_cases hrem : RemainsOnFixedLine r I
      · exact Or.inl hrem
      · exact Or.inr
          (isCentralConfig_of_collinear_not_remainsOnFixedLine hN2 hG hm hI hIc hsol hcol hrem)
    · right
      push Not at hcol
      obtain ⟨t₀, ht₀, hncol₀⟩ := hcol
      by_cases hall0 :
          ∀ a b : Fin N, pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) a b = 0
      · have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by omega) hm
        have hm0 : ∀ k, m k ≠ 0 := fun k ↦ (hm k).ne'
        have hcross0 : ∀ i j : Fin N, ∀ t ∈ I,
            (pairPos (r t) i j).cross (deriv (fun u ↦ pairPos (r u) i j) t) = 0 := by
          intro i j t ht
          have hL := (hconst i j t ht t₀ ht₀).trans (hall0 i j)
          have hmu : pairMass m i j ≠ 0 := by
            rw [pairMass_apply]
            exact div_ne_zero (mul_ne_zero (hm0 i) (hm0 j)) hM
          rw [pairAngularMomentum_apply, smul_eq_zero, or_iff_right hmu] at hL
          rwa [(hasDerivAt_pairPos hsol ht i j).deriv]
        obtain ⟨i, j, k, hij, hjk, hcr₀⟩ :=
          exists_cross_ne_zero_of_not_collinear (hsol.isCollisionFree ht₀) hncol₀
        have hline_ij : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ pairPos (r t) i j = c • pairPos (r t₀) i j :=
          unitVec_const_of_cross_deriv_zero hIc
            (fun t ht ↦ pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht) hij)
            (fun t ht ↦ differentiableAt_pairPos hsol ht i j) (hcross0 i j) ht₀
        have hline_jk : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ pairPos (r t) j k = c • pairPos (r t₀) j k :=
          unitVec_const_of_cross_deriv_zero hIc
            (fun t ht ↦ pairPos_ne_zero_of_isCollisionFree (hsol.isCollisionFree ht) hjk)
            (fun t ht ↦ differentiableAt_pairPos hsol ht j k) (hcross0 j k) ht₀
        intro t ht
        refine isCentralConfig_of_pairAngularMomentum_const_of_not_collinear hG hm hI hIc hsol
          hconst ht fun hcol_t ↦ ?_
        obtain ⟨c₁, hc₁_pos, hc₁⟩ := hline_ij t ht
        obtain ⟨c₂, hc₂_pos, hc₂⟩ := hline_jk t ht
        obtain ⟨v, hv⟩ := collinear_exists_dir hcol_t
        obtain ⟨a₁, ha₁⟩ := hv i j
        obtain ⟨a₂, ha₂⟩ := hv j k
        have hcr_t : (pairPos (r t) i j).cross (pairPos (r t) j k) = 0 := by
          rw [ha₁, ha₂, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
            EuclideanSpace.cross_self, smul_zero, smul_zero]
        rw [hc₁, hc₂, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, smul_smul,
          smul_eq_zero] at hcr_t
        exact hcr₀ (hcr_t.resolve_left (mul_pos hc₁_pos hc₂_pos).ne')
      · push Not at hall0
        obtain ⟨a, b, hab0⟩ := hall0
        let S_nc : Set ℝ := {s ∈ I | ¬ Collinear ℝ (Set.range (r s))}
        let S_c : Set ℝ := {s ∈ I | Collinear ℝ (Set.range (r s))}
        have hS_nc_cc : ∀ s ∈ S_nc, Dynamics.IsCentralConfig m (r s) := fun s hs ↦
          isCentralConfig_of_pairAngularMomentum_const_of_not_collinear hG hm hI hIc hsol hconst
            hs.1 hs.2
        intro t ht
        by_cases ht_nc : ¬ Collinear ℝ (Set.range (r t))
        · exact hS_nc_cc t ⟨ht, ht_nc⟩
        · push Not at ht_nc
          by_cases ht_int : t ∈ interior S_c
          · obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht_int
            have hball_sub : Metric.ball t δ ⊆ S_c := hball.trans interior_subset
            have hball_I : Metric.ball t δ ⊆ I := fun s hs ↦ (hball_sub hs).1
            have hnfix_ball : ¬ RemainsOnFixedLine r (Metric.ball t δ) := by
              intro ⟨u, hu, hline⟩
              have hd_ab := hasDerivAt_pairPos hsol ht a b
              have hsc : ∀ s ∈ Metric.ball t δ,
                  pairPos (r s) a b = (⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) • u := by
                intro s hs
                obtain ⟨c, hc⟩ := hline s hs a b
                rw [hc, real_inner_smul_left, real_inner_self_eq_norm_sq,
                  mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
              have hc_diff : DifferentiableAt ℝ (fun s ↦ ⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) t :=
                (hd_ab.differentiableAt.inner ℝ (differentiableAt_const u)).div_const _
              have hd_u : HasDerivAt (fun s ↦ (⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) • u)
                  (deriv (fun s ↦ ⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) t • u) t :=
                hc_diff.hasDerivAt.smul_const u
              have hev_u : (fun s ↦ (⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) • u) =ᶠ[nhds t]
                  fun s ↦ pairPos (r s) a b := by
                filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)]
                  with s hs
                exact (hsc s hs).symm
              have hvel_u : pairPos (fun k ↦ deriv (fun u ↦ r u k) t) a b =
                  deriv (fun s ↦ ⟪pairPos (r s) a b, u⟫_ℝ / ‖u‖ ^ 2) t • u :=
                hd_ab.unique (hd_u.congr_of_eventuallyEq hev_u.symm)
              obtain ⟨ct, hct⟩ := hline t (Metric.mem_ball_self hδ_pos) a b
              have hLt0 :
                  pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) a b = 0 := by
                rw [pairAngularMomentum_apply, hct, hvel_u, EuclideanSpace.cross_smul_left,
                  EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero,
                  smul_zero, smul_zero]
              exact hab0 ((hconst a b t₀ ht₀ t ht).trans hLt0)
            exact isCentralConfig_of_collinear_not_remainsOnFixedLine hN2 hG hm Metric.isOpen_ball
              (convex_ball t δ).ordConnected (hsol.mono hball_I)
              (fun s hs ↦ (hball_sub hs).2) hnfix_ball t (Metric.mem_ball_self hδ_pos)
          · have ht_cl : t ∈ closure S_nc := by
              rw [mem_closure_iff]
              intro U hU htU
              by_contra hdisj
              have hsub_c : U ∩ I ⊆ S_c := fun s ⟨hsU, hsI⟩ ↦ by
                by_contra hnot
                exact hdisj ⟨s, hsU, hsI, fun h ↦ hnot ⟨hsI, h⟩⟩
              exact ht_int (mem_interior.mpr ⟨U ∩ I, hsub_c, hU.inter hI, ⟨htU, ht⟩⟩)
            have hnebot : (nhdsWithin t S_nc).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
            have hr_cont : ContinuousAt r t :=
              continuousAt_pi.mpr fun k ↦ (hsol.differentiableAt ht k).continuousAt
            exact isCentralConfig_of_tendsto hN2 hm (hr_cont.tendsto.mono_left nhdsWithin_le_nhds)
              (hsol.isCollisionFree ht) (eventually_nhdsWithin_of_forall fun s hs ↦ hS_nc_cc s hs)

/-- **Summary dichotomy (Section 7)**: a Newtonian $N$-body solution that does not remain on a
fixed line forms a central configuration at every instant $t \in I$ if and only if it conserves
all individual pair angular momenta. -/
theorem isCentralConfig_iff_pairAngularMomentum_const_of_not_remainsOnFixedLine {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I)
    (hnfix : ¬ RemainsOnFixedLine r I) :
    (∀ t ∈ I, Dynamics.IsCentralConfig m (r t)) ↔
      ∀ i j : Fin N, ∀ t ∈ I, ∀ t₀ ∈ I,
        pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
          pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j :=
  ⟨fun hcc ↦ pairAngularMomentum_const_of_isCentralConfig hm hI hIc hsol hcc,
    fun hconst ↦
      (remainsOnFixedLine_or_isCentralConfig_of_pairAngularMomentum_const hG hm hI hIc hsol hconst
        ).resolve_left hnfix⟩

private noncomputable def complexToVec3 : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 ![z.re, z.im, 0]
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    have hsq : ‖WithLp.toLp 2 (![z.re, z.im, 0] : Fin 3 → ℝ)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
      simp [Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Non-vacuity witness for the main dichotomy: lifting the circular two-body solution
`Dynamics.isNewtonianSolutionOn_circularTwoBody` from $\mathbb{C}$ to `EuclideanSpace ℝ (Fin 3)`
gives a global Newtonian solution that does not remain on a fixed line, forms a central
configuration at all times, and conserves all pair angular momenta. -/
theorem exists_not_remainsOnFixedLine_centralConfig_solution :
    ∃ (G : ℝ) (m : Fin 2 → ℝ) (r : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
      0 < G ∧ (∀ k, 0 < m k) ∧ IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
      IsNewtonianSolutionWithGOn G m r I ∧ ¬ RemainsOnFixedLine r I ∧
      (∀ t ∈ I, Dynamics.IsCentralConfig m (r t)) ∧
      (∀ i j : Fin 2, ∀ t ∈ I, ∀ t₀ ∈ I,
        pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
          pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j) := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let q : ℝ → Fin 2 → ℂ :=
    fun t ↦ ![Complex.exp (Complex.I * ((t : ℂ) / 2)), -Complex.exp (Complex.I * ((t : ℂ) / 2))]
  let r : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t ↦ complexToVec3 ∘ q t
  have hq_sol := PaperLib.Dynamics.isNewtonianSolutionOn_circularTwoBody
  have hr_sol : IsNewtonianSolutionWithGOn 1 m r Set.univ := by
    rw [isNewtonianSolutionWithGOn_one_iff, Dynamics.isNewtonianSolutionOn_iff]
    intro t ht
    refine ⟨(Dynamics.isCollisionFree_comp_linearIsometry_iff complexToVec3).mpr
      (hq_sol.isCollisionFree ht), fun k ↦ ?_⟩
    have hd1 : ∀ s : ℝ, HasDerivAt (fun u ↦ r u k)
        (complexToVec3 (deriv (fun u ↦ q u k) s)) s := fun s ↦
      complexToVec3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hq_sol.differentiableAt (Set.mem_univ s) k).hasDerivAt
    have hev : (fun s ↦ deriv (fun u ↦ r u k) s) =
        fun s ↦ complexToVec3 (deriv (fun u ↦ q u k) s) := funext fun s ↦ (hd1 s).deriv
    refine ⟨(hd1 t).differentiableAt, ?_⟩
    rw [hev]
    have hd2 := complexToVec3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hq_sol.hasDerivAt_deriv ht k)
    refine hd2.congr_deriv ?_
    change complexToVec3 (Dynamics.newtonianGrad m (q t) k) =
      Dynamics.newtonianGrad m (complexToVec3 ∘ q t) k
    rw [Dynamics.newtonianGrad_comp_linearIsometry]
    rfl
  have hnfix : ¬ RemainsOnFixedLine r Set.univ := by
    rintro ⟨u, _, hline⟩
    obtain ⟨c₀, hc₀⟩ := hline 0 (Set.mem_univ 0) 0 1
    obtain ⟨c₁, hc₁⟩ := hline Real.pi (Set.mem_univ Real.pi) 0 1
    have hq0 : pairPos (r 0) 0 1 = WithLp.toLp 2 ![2, 0, 0] := by
      ext idx
      fin_cases idx <;> simp [r, q, complexToVec3, pairPos_apply, one_add_one_eq_two]
    have hqpi : pairPos (r Real.pi) 0 1 = WithLp.toLp 2 ![0, 2, 0] := by
      have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
        rw [mul_comm, show ((Real.pi : ℂ) / 2) = ↑(Real.pi / 2) by push_cast; rfl,
          Complex.exp_ofReal_mul_I]
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ext idx
      fin_cases idx <;> simp [r, q, complexToVec3, pairPos_apply, hexp, one_add_one_eq_two]
    have hc0_0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hq0.symm.trans hc₀)
    have hc0_1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hq0.symm.trans hc₀)
    have hc1_1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (hqpi.symm.trans hc₁)
    simp only [PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc0_0 hc0_1 hc1_1
    have hc₀_ne : c₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hc0_0; norm_num at hc0_0
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hc0_1.symm).resolve_left hc₀_ne
    rw [hu1, mul_zero] at hc1_1
    norm_num at hc1_1
  have hcc : ∀ t ∈ Set.univ, Dynamics.IsCentralConfig m (r t) := by
    intro t _
    let z : ℂ := Complex.exp (Complex.I * ((t : ℂ) / 2))
    have hz : ‖z‖ = 1 := by
      dsimp [z]
      rw [show Complex.I * ((t : ℂ) / 2) = ↑(t / 2) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (t / 2)
    have hswap : Dynamics.IsCentralConfig m (q t) := by
      have hcc0 := (Dynamics.isCentralConfigWith_pair_neg_self (E := ℂ) hz).isCentralConfig
      have hsw := (Dynamics.isCentralConfig_comp_equiv_iff (Equiv.swap 0 1) (m := m)
        (q := ![-z, z])).mpr hcc0
      have hm_eq : m ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = m := by ext i; rfl
      have hq_eq : (![-z, z] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = q t := by
        ext i; fin_cases i <;> rfl
      rwa [hm_eq, hq_eq] at hsw
    exact (Dynamics.isCentralConfig_comp_linearIsometry_iff complexToVec3).mpr hswap
  exact ⟨1, m, r, Set.univ, zero_lt_one, fun _ ↦ zero_lt_one, isOpen_univ,
    Set.ordConnected_univ, Set.univ_nonempty, hr_sol, hnfix, hcc,
    pairAngularMomentum_const_of_isCentralConfig (fun _ ↦ zero_lt_one) isOpen_univ
      Set.ordConnected_univ hr_sol hcc⟩

end PropFourAndSummary

end Papers.arxiv_2410_14736
