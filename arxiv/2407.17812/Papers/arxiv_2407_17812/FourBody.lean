module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17812.FourBodyAlgebra
public import Papers.arxiv_2407_17812.ThreeBody

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# The Four-Body Problem is Unhinged and Main Theorem

Section 4 completion of Moeckel's unhinged theorem for the Newtonian four-body problem in
$\mathbb{R}^d$ (and any real inner-product space $E$), the equivalence between absence of hinged
solutions and `FixesKDistancesForceRelEq`, the celestial rigidity bound $\rho(4, d) \le 5$, the
combined main Theorem for $n = 3, 4$, and intended-domain positive-mass
four-body relative-equilibrium non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2407_17812.hasConstantDistanceOn_of_five_const_fourBody_normalized`,
  `Papers.arxiv_2407_17812.hasConstantDistanceOn_of_five_const_fourBody`: Section-4 scaling
  reduction (`Unhinged8.tex:439`) and proof that fixing five mutual distances of a positive-mass
  four-body Newtonian solution forces the sixth distance $r_{23}$ to be constant.
- `Papers.arxiv_2407_17812.isRelativeEquilibriumDistOn_of_five_const_fourBody`,
  `Papers.arxiv_2407_17812.not_isHingedSolutionOn_fourBody_inner`,
  `Papers.arxiv_2407_17812.not_isHingedSolutionOn_fourBody`: permutation reduction to an
  arbitrary omitted pair and non-existence of positive-mass hinged four-body solutions.
- `Papers.arxiv_2407_17812.fixesKDistancesForceRelEq_sub_one_iff_not_isHingedSolutionOn`,
  `Papers.arxiv_2407_17812.fixesKDistancesForceRelEq_four_five`,
  `Papers.arxiv_2407_17812.celestialRigidityNumber_four_le_five`: exact equivalence between
  unhingedness and fixing $\binom{n}{2} - 1$ distances, and the bound $\rho(4, d) \le 5$.
- `Papers.arxiv_2407_17812.th_unhinged_inner`, `Papers.arxiv_2407_17812.th_unhinged`,
  `Papers.arxiv_2407_17812.th_unhinged_relEq`: combined main theorem
  across all ambient dimensions $d$ under standard Lean axioms.
- `Papers.arxiv_2407_17812.exists_positive_mass_relEq_fourBody`,
  `Papers.arxiv_2407_17812.exists_fourBody_five_const_hypotheses_witness`: positive-mass
  rotating regular tetrahedron relative equilibrium in $\mathbb{R}^4$ and joint non-vacuity of all
  four-body hypotheses.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- Main Theorem `\label{th_unhinged}` (`Unhinged8.tex:245-247`): `th_unhinged`,
  `th_unhinged_relEq`, `not_isHingedSolutionOn_fourBody`, `fixesKDistancesForceRelEq_four_five`,
  `fixesKDistancesForceRelEq_sub_one_iff_not_isHingedSolutionOn`.
- Celestial rigidity problem (`Unhinged8.tex:279-282`): `celestialRigidityNumber_four_le_five`,
  `celestialRigidityNumber_three_and_four_le`.
- Section 4 scaling normalization and conclusion (`Unhinged8.tex:438-440, 500`):
  `hasConstantDistanceOn_of_five_const_fourBody_normalized`,
  `hasConstantDistanceOn_of_five_const_fourBody`,
  `isRelativeEquilibriumDistOn_of_five_const_fourBody`.

## Formalization Notes

None in this module (Section 4 algebraic errata are documented and repaired in
`Papers/arxiv_2407_17812/FourBodyAlgebra.lean`).
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics Polynomial
open scoped InnerProductSpace Matrix

/-! ### 1. Scaling reduction and the four-body unhinged theorem (`Unhinged8.tex:438-500`) -/

section UnhingedFourBody

/-- Normalized Section-4 conclusion (`Unhinged8.tex:439-500`): along a positive-mass four-body
Newtonian solution on an open preconnected set $I \subseteq \mathbb{R}$ normalized so that
$m_3 = 1$ and $\|q_0(t) - q_1(t)\| = 1$ on $I$, if the four distances $r_{02}, r_{03}, r_{12},
r_{13}$ are constant on $I$, then the remaining distance $r_{23}$ is also constant on $I$. -/
theorem hasConstantDistanceOn_of_five_const_fourBody_normalized {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} {q : ℝ → Fin 4 → E}
    {I : Set ℝ} (hm : ∀ i, 0 < m i) (hm4 : m 3 = 1) (hopen : IsOpen I)
    (hconn : IsPreconnected I) (hsol : IsNewtonianSolutionOn m q I)
    (hr01 : ∀ t ∈ I, ‖q t 0 - q t 1‖ = 1)
    (h02 : HasConstantDistanceOn q I 0 2) (h03 : HasConstantDistanceOn q I 0 3)
    (h12 : HasConstantDistanceOn q I 1 2) (h13 : HasConstantDistanceOn q I 1 3) :
    HasConstantDistanceOn q I 2 3 := by
  by_cases hIne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hIne
    have h01 : HasConstantDistanceOn q I 0 1 :=
      hasConstantDistanceOn_iff.mpr fun s hs t ht ↦ (hr01 s hs).trans (hr01 t ht).symm
    have hcf₀ := hsol.isCollisionFree ht₀
    have hk_pos : ∀ {i j : Fin 4}, i ≠ j → 0 < ‖q t₀ i - q t₀ j‖⁻¹ := fun hij ↦
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hcf₀.ne hij)))
    obtain ⟨P, hP0, hP⟩ := exists_nonzero_poly_constraint_fourBody_of_g23_ne_zero
      (hm 0) (hm 1) (hm 2) (hk_pos (by decide : (0 : Fin 4) ≠ 2))
      (hk_pos (by decide : (0 : Fin 4) ≠ 3)) (hk_pos (by decide : (1 : Fin 4) ≠ 2))
      (hk_pos (by decide : (1 : Fin 4) ≠ 3))
    refine hasConstantDistanceOn_of_eval_inv_dist_eq_zero hopen hconn hsol
      (by decide : (2 : Fin 4) ≠ 3) hP0 fun t ht hg23 ↦ ?_
    obtain ⟨hg01, hdd01⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h01 ht
    obtain ⟨hg02, hdd02⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h02 ht
    obtain ⟨hg03, hdd03⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h03 ht
    obtain ⟨hg12, hdd12⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h12 ht
    obtain ⟨hg13, hdd13⟩ := coordGDdotRHS_eq_zero_of_hasConstantDistanceOn hopen hsol h13 ht
    have hsys := fourBodySysMatrix_mulVec_eq_zero_of_coordGDdotRHS_eq_zero
      m (q t) (velCurve q t) (hsol.isCollisionFree ht) hm4 (hr01 t ht)
      hg01 hg02 hg03 hg12 hg13 hdd01 hdd02 hdd03 hdd12 hdd13
    rw [hasConstantDistanceOn_iff.mp h02 t ht t₀ ht₀,
      hasConstantDistanceOn_iff.mp h03 t ht t₀ ht₀,
      hasConstantDistanceOn_iff.mp h12 t ht t₀ ht₀,
      hasConstantDistanceOn_iff.mp h13 t ht t₀ ht₀] at hsys
    exact hP ‖q t 2 - q t 3‖⁻¹
      (coordRho (q t) (velCurve q t) 0 1) (coordRho (q t) (velCurve q t) 0 2)
      (coordRho (q t) (velCurve q t) 1 2) (coordG (q t) (velCurve q t) 2 3) hg23 hsys
  · rw [Set.not_nonempty_iff_eq_empty.mp hIne, hasConstantDistanceOn_iff]
    exact fun s hs ↦ absurd hs (Set.notMem_empty s)

/-- **Four-body unhinged lemma (`Unhinged8.tex:438-500`)**: along any positive-mass Newtonian
four-body solution in a real inner-product space on an open preconnected set $I \subseteq
\mathbb{R}$, if the five mutual distances $r_{01}, r_{02}, r_{03}, r_{12}, r_{13}$ are constant on
$I$, then $r_{23}$ is constant on $I$. -/
theorem hasConstantDistanceOn_of_five_const_fourBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} {q : ℝ → Fin 4 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I)
    (h01 : HasConstantDistanceOn q I 0 1) (h02 : HasConstantDistanceOn q I 0 2)
    (h03 : HasConstantDistanceOn q I 0 3) (h12 : HasConstantDistanceOn q I 1 2)
    (h13 : HasConstantDistanceOn q I 1 3) :
    HasConstantDistanceOn q I 2 3 := by
  by_cases hIne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hIne
    set r01 := ‖q t₀ 0 - q t₀ 1‖
    have hr01_pos : 0 < r01 :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((hsol.isCollisionFree ht₀).ne (by decide)))
    let α : ℝ := r01⁻¹
    let μ : ℝ := (m 3)⁻¹
    let β : ℝ := Real.sqrt (μ / α ^ 3)
    have hα : 0 < α := inv_pos.mpr hr01_pos
    have hμ : 0 < μ := inv_pos.mpr (hm 3)
    have hdiv_pos : 0 < μ / α ^ 3 := div_pos hμ (pow_pos hα 3)
    have hβ : 0 < β := Real.sqrt_pos.mpr hdiv_pos
    have hμ_eq : μ = α ^ 3 * β ^ 2 := by
      dsimp only [β]
      rw [Real.sq_sqrt hdiv_pos.le, mul_div_cancel₀ _ (pow_ne_zero 3 hα.ne')]
    let I' : Set ℝ := (fun s ↦ β * s) ⁻¹' I
    have hopen' : IsOpen I' := hopen.preimage (continuous_const.mul continuous_id)
    have hI'_eq : I' = (fun t ↦ β⁻¹ * t) '' I := by
      ext s
      simp only [I', Set.mem_preimage, Set.mem_image]
      refine ⟨fun hs ↦ ⟨β * s, hs, inv_mul_cancel_left₀ hβ.ne' s⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      rwa [mul_inv_cancel_left₀ hβ.ne']
    have hconn' : IsPreconnected I' :=
      hI'_eq ▸ hconn.image _ (continuous_const.mul continuous_id).continuousOn
    have hm' : ∀ i : Fin 4, 0 < (μ • m) i := fun i ↦ mul_pos hμ (hm i)
    have hm4' : (μ • m) 3 = 1 := inv_mul_cancel₀ (hm 3).ne'
    have hsol' : IsNewtonianSolutionOn (μ • m) (fun s ↦ α • q (β * s)) I' :=
      isNewtonianSolutionOn_rescale hopen hα hμ_eq hsol
    have hr01' : ∀ s ∈ I', ‖(α • q (β * s)) 0 - (α • q (β * s)) 1‖ = 1 := by
      intro s hs
      have hmem : β * s ∈ I := hs
      simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hα.le,
        hasConstantDistanceOn_iff.mp h01 (β * s) hmem t₀ ht₀]
      exact inv_mul_cancel₀ hr01_pos.ne'
    have h23' : HasConstantDistanceOn (fun s ↦ α • q (β * s)) I' 2 3 :=
      hasConstantDistanceOn_of_five_const_fourBody_normalized hm' hm4' hopen' hconn' hsol' hr01'
        ((hasConstantDistanceOn_rescale_iff hα hβ.ne').mpr h02)
        ((hasConstantDistanceOn_rescale_iff hα hβ.ne').mpr h03)
        ((hasConstantDistanceOn_rescale_iff hα hβ.ne').mpr h12)
        ((hasConstantDistanceOn_rescale_iff hα hβ.ne').mpr h13)
    exact (hasConstantDistanceOn_rescale_iff hα hβ.ne').mp h23'
  · rw [Set.not_nonempty_iff_eq_empty.mp hIne, hasConstantDistanceOn_iff]
    exact fun s hs ↦ absurd hs (Set.notMem_empty s)

/-- **Four-body relative-equilibrium theorem (`Unhinged8.tex:245-247, 500`)**: for any
positive-mass Newtonian four-body solution in a real inner-product space on an open preconnected
set $I \subseteq \mathbb{R}$, if all unordered pairs except possibly one distinct pair
$\{i_0, j_0\}$ have constant mutual distance on $I$, then the motion is a relative equilibrium on
$I$. -/
theorem isRelativeEquilibriumDistOn_of_five_const_fourBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin 4 → ℝ} {q : ℝ → Fin 4 → E} {I : Set ℝ}
    (hm : ∀ i, 0 < m i) (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) {i₀ j₀ : Fin 4} (hne : i₀ ≠ j₀)
    (hrest : ∀ i j : Fin 4, ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) →
      HasConstantDistanceOn q I i j) :
    IsRelativeEquilibriumDistOn q I := by
  obtain ⟨σ, hσ2, hσ3⟩ := exists_perm_fin4_send_pair hne
  rw [← isRelativeEquilibriumDistOn_comp_equiv σ]
  have hsol_σ : IsNewtonianSolutionOn (m ∘ σ) (fun t ↦ q t ∘ σ) I :=
    (isNewtonianSolutionOn_comp_equiv σ).mpr hsol
  have hm_σ : ∀ i : Fin 4, 0 < (m ∘ σ) i := fun i ↦ hm (σ i)
  have hpair : ∀ a b : Fin 4, ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) →
      HasConstantDistanceOn (fun t ↦ q t ∘ σ) I a b := by
    intro a b hab
    rw [hasConstantDistanceOn_comp_equiv]
    refine hrest (σ a) (σ b) ?_
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hab (Or.inl ⟨σ.injective (ha.trans hσ2.symm), σ.injective (hb.trans hσ3.symm)⟩)
    · exact hab (Or.inr ⟨σ.injective (ha.trans hσ3.symm), σ.injective (hb.trans hσ2.symm)⟩)
  have h23 := hasConstantDistanceOn_of_five_const_fourBody hm_σ hopen hconn hsol_σ
    (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 0 3 (by decide))
    (hpair 1 2 (by decide)) (hpair 1 3 (by decide))
  rw [isRelativeEquilibriumDistOn_iff]
  intro a b
  by_cases hab : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h23
    · exact h23.symm
  · exact hpair a b hab

/-- Non-existence of positive-mass hinged four-body solutions in any real inner-product space on
any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem not_isHingedSolutionOn_fourBody_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : Fin 4 → ℝ) (q : ℝ → Fin 4 → E) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hm : ∀ i, 0 < m i) :
    ¬ IsHingedSolutionOn m q I := by
  rw [isHingedSolutionOn_iff, isHingedOn_iff]
  rintro ⟨hsol, i₀, j₀, hne, hnot, hrest⟩
  exact hnot (isRelativeEquilibriumDistOn_iff.mp
    (isRelativeEquilibriumDistOn_of_five_const_fourBody hm hopen hconn hsol hne hrest) i₀ j₀)

/-- **Theorem (`\label{th_unhinged}`, $n = 4$)**: there are no positive-mass hinged four-body
solutions in $\mathbb{R}^d$ on any open preconnected set $I \subseteq \mathbb{R}$. -/
theorem not_isHingedSolutionOn_fourBody (d : ℕ) (m : Fin 4 → ℝ)
    (q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ)
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hm : ∀ i, 0 < m i) :
    ¬ IsHingedSolutionOn m q I :=
  not_isHingedSolutionOn_fourBody_inner m q I hopen hconn hm

end UnhingedFourBody

/-! ### 2. Celestial rigidity equivalence and four-body upper bound -/

section CelestialRigidityFourBody

/-- Equivalence underlying the `"In other words"` reformulation in Theorem `\label{th_unhinged}`
(`Unhinged8.tex:245-247`): for $n \ge 2$ bodies in $\mathbb{R}^d$, fixing any $\binom{n}{2} - 1$
mutual distances forces a relative equilibrium if and only if no positive-mass hinged solutions
exist on open preconnected subsets of $\mathbb{R}$. -/
theorem fixesKDistancesForceRelEq_sub_one_iff_not_isHingedSolutionOn {n : ℕ} (hn : 2 ≤ n)
    (d : ℕ) :
    FixesKDistancesForceRelEq n d (n.choose 2 - 1) ↔
      ∀ (m : Fin n → ℝ) (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
        IsOpen I → IsPreconnected I → (∀ i, 0 < m i) → ¬ IsHingedSolutionOn m q I := by
  have hc : 1 ≤ n.choose 2 := by simpa using Nat.choose_le_choose 2 hn
  rw [fixesKDistancesForceRelEq_def]
  constructor
  · intro hfix m q I hopen hconn hm hhinged
    obtain ⟨hsol, hhinge⟩ := isHingedSolutionOn_iff.mp hhinged
    obtain ⟨i₀, j₀, hne, hnot, hrest⟩ := isHingedOn_iff.mp hhinge
    have hIne : I.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      exact hnot (hasConstantDistanceOn_iff.mpr fun s hs ↦ absurd hs (Set.notMem_empty s))
    let p₀ : Fin n × Fin n := if i₀ < j₀ then (i₀, j₀) else (j₀, i₀)
    have hp₀_mem : p₀ ∈ pairFinset n := by
      dsimp only [p₀]
      split_ifs with hij
      · simp [pairFinset_def, hij]
      · simp [pairFinset_def, lt_of_le_of_ne (not_lt.mp hij) hne.symm]
    let S := (pairFinset n).erase p₀
    have hrel : IsRelativeEquilibriumDistOn q I := by
      refine hfix m q I hIne hopen hconn hm hsol
        ⟨S, Finset.erase_subset _ _, ?_, fun p hp ↦ ?_⟩
      · rw [Finset.card_erase_of_mem hp₀_mem, card_pairFinset]
      · obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
        have hp_lt : p.1 < p.2 := by
          simpa [pairFinset_def] using hp_mem
        refine hrest p.1 p.2 ?_
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hij : i₀ < j₀ := h1 ▸ h2 ▸ hp_lt
          exact hp_ne (by simp [p₀, hij, Prod.ext_iff, h1, h2])
        · have hji : ¬ i₀ < j₀ := lt_asymm (h1 ▸ h2 ▸ hp_lt)
          exact hp_ne (by simp [p₀, hji, Prod.ext_iff, h1, h2])
    exact hnot (isRelativeEquilibriumDistOn_iff.mp hrel i₀ j₀)
  · intro hunhinged m q I _ hopen hconn hm hsol ⟨S, hSsub, hScard, hSconst⟩
    have hex_miss : ∃ p₀ ∈ pairFinset n, p₀ ∉ S := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card hall
      rw [card_pairFinset, hScard] at hle
      omega
    obtain ⟨⟨i₀, j₀⟩, hp₀_mem, hp₀_not⟩ := hex_miss
    have hi₀j₀ : i₀ < j₀ := by simpa [pairFinset_def] using hp₀_mem
    have hall_other : ∀ q₀ ∈ pairFinset n, q₀ ≠ (i₀, j₀) → q₀ ∈ S := by
      intro q₀ hq₀_mem hq₀_ne
      by_contra hq₀_not
      have hsub2 : insert (i₀, j₀) (insert q₀ S) ⊆ pairFinset n :=
        Finset.insert_subset_iff.mpr ⟨hp₀_mem, Finset.insert_subset_iff.mpr ⟨hq₀_mem, hSsub⟩⟩
      have hnot_ins : (i₀, j₀) ∉ insert q₀ S := by simp [hq₀_ne.symm, hp₀_not]
      have hle2 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hnot_ins, Finset.card_insert_of_notMem hq₀_not,
        hScard, card_pairFinset] at hle2
      omega
    have hrest : ∀ i j : Fin n, ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) →
        HasConstantDistanceOn q I i j := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · refine hSconst (i, j) (hall_other (i, j) (by simp [pairFinset_def, hlt]) fun heq ↦ ?_)
        exact hij (Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
      · exact hasConstantDistanceOn_self q I i
      · refine (hSconst (j, i) (hall_other (j, i) (by simp [pairFinset_def, hgt])
          fun heq ↦ ?_)).symm
        exact hij (Or.inr ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩)
    have hc₀ : HasConstantDistanceOn q I i₀ j₀ := by
      by_contra hnot
      exact hunhinged m q I hopen hconn hm (isHingedSolutionOn_iff.mpr
        ⟨hsol, isHingedOn_iff.mpr ⟨i₀, j₀, ne_of_lt hi₀j₀, hnot, hrest⟩⟩)
    rw [isRelativeEquilibriumDistOn_iff]
    intro i j
    by_cases hij : (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc₀
      · exact hc₀.symm
    · exact hrest i j hij

/-- Fixing any $5$ of the $6$ mutual distances of a positive-mass Newtonian four-body solution in
$\mathbb{R}^d$ forces a relative equilibrium (`FixesKDistancesForceRelEq 4 d 5`). -/
theorem fixesKDistancesForceRelEq_four_five (d : ℕ) : FixesKDistancesForceRelEq 4 d 5 := by
  have h5 : (4 : ℕ).choose 2 - 1 = 5 := by decide
  rw [← h5, fixesKDistancesForceRelEq_sub_one_iff_not_isHingedSolutionOn (by decide) d]
  exact not_isHingedSolutionOn_fourBody d

/-- Upper bound $\rho(4, d) \le 5$ for the celestial rigidity number in every dimension $d$. -/
theorem celestialRigidityNumber_four_le_five (d : ℕ) : celestialRigidityNumber 4 d ≤ 5 :=
  celestialRigidityNumber_le_of_fixes (by decide) (fixesKDistancesForceRelEq_four_five d)

/-- Combined celestial rigidity bounds $\rho(3, d) \le 2$ and $\rho(4, d) \le 5$ across all
ambient dimensions $d$. -/
theorem celestialRigidityNumber_three_and_four_le :
    (∀ d : ℕ, celestialRigidityNumber 3 d ≤ 2) ∧
      (∀ d : ℕ, celestialRigidityNumber 4 d ≤ 5) :=
  ⟨celestialRigidityNumber_three_le_two, celestialRigidityNumber_four_le_five⟩

end CelestialRigidityFourBody

/-! ### 3. Main Theorem combining $n = 3$ and $n = 4$ -/

section MainTheorem

/-- Inner-product-space generalization of Theorem `\label{th_unhinged}`: neither the three-body
nor the four-body problem in any real inner-product space $E$ admits a positive-mass hinged
solution on an open preconnected set $I \subseteq \mathbb{R}$. -/
theorem th_unhinged_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → E) (I : Set ℝ),
      IsOpen I → IsPreconnected I → (∀ i, 0 < m i) → ¬ IsHingedSolutionOn m q I) ∧
    (∀ (m : Fin 4 → ℝ) (q : ℝ → Fin 4 → E) (I : Set ℝ),
      IsOpen I → IsPreconnected I → (∀ i, 0 < m i) → ¬ IsHingedSolutionOn m q I) :=
  ⟨not_isHingedSolutionOn_threeBody_inner, not_isHingedSolutionOn_fourBody_inner⟩

/-- **Main Theorem (`\label{th_unhinged}`, `Unhinged8.tex:245-247`)**: the three- and four-body
problems in $\mathbb{R}^d$ are unhinged across all ambient dimensions $d$. -/
theorem th_unhinged :
    (∀ (d : ℕ) (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
      IsOpen I → IsPreconnected I → (∀ i, 0 < m i) → ¬ IsHingedSolutionOn m q I) ∧
    (∀ (d : ℕ) (m : Fin 4 → ℝ) (q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
      IsOpen I → IsPreconnected I → (∀ i, 0 < m i) → ¬ IsHingedSolutionOn m q I) :=
  ⟨not_isHingedSolutionOn_threeBody, not_isHingedSolutionOn_fourBody⟩

/-- **Main Theorem, relative-equilibrium form (`\label{th_unhinged}`, `Unhinged8.tex:245-247`)**:
for $n = 3$, any positive-mass Newtonian solution in $\mathbb{R}^d$ with $2$ constant mutual
distances is a relative equilibrium; for $n = 4$, any positive-mass Newtonian solution in
$\mathbb{R}^d$ with $5$ of the $6$ mutual distances constant is a relative equilibrium. -/
theorem th_unhinged_relEq :
    (∀ d : ℕ, FixesKDistancesForceRelEq 3 d 2) ∧
      (∀ d : ℕ, FixesKDistancesForceRelEq 4 d 5) :=
  ⟨fixesKDistancesForceRelEq_three_two, fixesKDistancesForceRelEq_four_five⟩

end MainTheorem

/-! ### 4. Intended-domain positive-mass four-body relative-equilibrium witness -/

section NonVacuityFourBody

private lemma norm_sq_orthonormal_triple {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ w₃ : E}
    (h11 : ⟪w₁, w₁⟫_ℝ = 1) (h22 : ⟪w₂, w₂⟫_ℝ = 1) (h33 : ⟪w₃, w₃⟫_ℝ = 1)
    (h12 : ⟪w₁, w₂⟫_ℝ = 0) (h13 : ⟪w₁, w₃⟫_ℝ = 0) (h23 : ⟪w₂, w₃⟫_ℝ = 0) (a b c : ℝ) :
    ‖a • w₁ + b • w₂ + c • w₃‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h21 : ⟪w₂, w₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have h31 : ⟪w₃, w₁⟫_ℝ = 0 := by rw [real_inner_comm, h13]
  have h32 : ⟪w₃, w₂⟫_ℝ = 0 := by rw [real_inner_comm, h23]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h11, h22, h33, h12, h13, h23, h21, h31, h32]
  ring

private lemma hasDerivAt_deriv_linComb_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u₁ v₁ u₂ v₂ : ℝ → E}
    (hu₁ : ∀ t, HasDerivAt u₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (-u₁ t) t)
    (hu₂ : ∀ t, HasDerivAt u₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (-u₂ t) t)
    (a b c t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ a • u₁ s + b • v₁ s + c • u₂ s) t ∧
      HasDerivAt (fun s ↦ deriv (fun r ↦ a • u₁ r + b • v₁ r + c • u₂ r) s)
        (-(a • u₁ t + b • v₁ t + c • u₂ t)) t := by
  have hd1 : ∀ s, HasDerivAt (fun r ↦ a • u₁ r + b • v₁ r + c • u₂ r)
      (a • v₁ s + b • (-u₁ s) + c • v₂ s) s := fun s ↦
    (((hu₁ s).const_smul a).add ((hv₁ s).const_smul b)).add ((hu₂ s).const_smul c)
  refine ⟨(hd1 t).differentiableAt, ?_⟩
  have hdeq : (fun s ↦ deriv (fun r ↦ a • u₁ r + b • v₁ r + c • u₂ r) s) =
      fun s ↦ a • v₁ s + b • (-u₁ s) + c • v₂ s := funext fun s ↦ (hd1 s).deriv
  rw [hdeq]
  exact ((((hv₁ t).const_smul a).add ((hu₁ t).neg.const_smul b)).add
    ((hv₂ t).const_smul c)).congr_deriv (by module)

/-- Positive-mass four-body relative-equilibrium witness in $\mathbb{R}^4$: with equal masses
$m_i = 4\sqrt{2}$ and angular frequency $1$, the uniformly rotating regular tetrahedron starting
at $p_0 = (1, 1, 1, 0)$, $p_1 = (1, -1, -1, 0)$, $p_2 = (-1, 1, -1, 0)$, $p_3 = (-1, -1, 1, 0)$
is a global Newtonian four-body solution on $\mathbb{R}$ with constant mutual distance
$2\sqrt{2}$. -/
theorem exists_positive_mass_relEq_fourBody :
    ∃ (m : Fin 4 → ℝ) (q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 4)),
      (∀ i, 0 < m i) ∧ IsNewtonianSolutionOn m q Set.univ ∧
        IsRelativeEquilibriumDistOn q Set.univ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let e₀ := b 0; let e₁ := b 1; let e₂ := b 2; let e₃ := b 3
  have hb_self : ∀ i : Fin 4, ⟪b i, b i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hb_ne : ∀ {i j : Fin 4}, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun hij ↦ b.orthonormal.2 hij
  let u₁ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
  let v₁ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (-Real.sin t) • e₀ + Real.cos t • e₁
  let u₂ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ Real.cos t • e₂ + Real.sin t • e₃
  let v₂ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (-Real.sin t) • e₂ + Real.cos t • e₃
  have hu₁_d : ∀ t, HasDerivAt u₁ (v₁ t) t := fun t ↦
    ((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁)
  have hv₁_d : ∀ t, HasDerivAt v₁ (-u₁ t) t := fun t ↦
    (((Real.hasDerivAt_sin t).neg.smul_const e₀).add
      ((Real.hasDerivAt_cos t).smul_const e₁)).congr_deriv (by dsimp only [u₁]; module)
  have hu₂_d : ∀ t, HasDerivAt u₂ (v₂ t) t := fun t ↦
    ((Real.hasDerivAt_cos t).smul_const e₂).add ((Real.hasDerivAt_sin t).smul_const e₃)
  have hv₂_d : ∀ t, HasDerivAt v₂ (-u₂ t) t := fun t ↦
    (((Real.hasDerivAt_sin t).neg.smul_const e₂).add
      ((Real.hasDerivAt_cos t).smul_const e₃)).congr_deriv (by dsimp only [u₂]; module)
  have hu₁_norm : ∀ t, ⟪u₁ t, u₁ t⟫_ℝ = 1 := fun t ↦ by
    dsimp only [u₁, e₀, e₁]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_self 0, hb_self 1, hb_ne (by decide : (0 : Fin 4) ≠ 1),
      hb_ne (by decide : (1 : Fin 4) ≠ 0)]
    linear_combination Real.cos_sq_add_sin_sq t
  have hv₁_norm : ∀ t, ⟪v₁ t, v₁ t⟫_ℝ = 1 := fun t ↦ by
    dsimp only [v₁, e₀, e₁]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_self 0, hb_self 1, hb_ne (by decide : (0 : Fin 4) ≠ 1),
      hb_ne (by decide : (1 : Fin 4) ≠ 0)]
    linear_combination Real.cos_sq_add_sin_sq t
  have hu₂_norm : ∀ t, ⟪u₂ t, u₂ t⟫_ℝ = 1 := fun t ↦ by
    dsimp only [u₂, e₂, e₃]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_self 2, hb_self 3, hb_ne (by decide : (2 : Fin 4) ≠ 3),
      hb_ne (by decide : (3 : Fin 4) ≠ 2)]
    linear_combination Real.cos_sq_add_sin_sq t
  have huv₁ : ∀ t, ⟪u₁ t, v₁ t⟫_ℝ = 0 := fun t ↦ by
    dsimp only [u₁, v₁, e₀, e₁]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_self 0, hb_self 1, hb_ne (by decide : (0 : Fin 4) ≠ 1),
      hb_ne (by decide : (1 : Fin 4) ≠ 0)]
    ring
  have hu₁u₂ : ∀ t, ⟪u₁ t, u₂ t⟫_ℝ = 0 := fun t ↦ by
    dsimp only [u₁, u₂, e₀, e₁, e₂, e₃]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_ne (by decide : (0 : Fin 4) ≠ 2), hb_ne (by decide : (0 : Fin 4) ≠ 3),
      hb_ne (by decide : (1 : Fin 4) ≠ 2), hb_ne (by decide : (1 : Fin 4) ≠ 3)]
    ring
  have hv₁u₂ : ∀ t, ⟪v₁ t, u₂ t⟫_ℝ = 0 := fun t ↦ by
    dsimp only [v₁, u₂, e₀, e₁, e₂, e₃]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hb_ne (by decide : (0 : Fin 4) ≠ 2), hb_ne (by decide : (0 : Fin 4) ≠ 3),
      hb_ne (by decide : (1 : Fin 4) ≠ 2), hb_ne (by decide : (1 : Fin 4) ≠ 3)]
    ring
  have hsub : ∀ {t a b c : ℝ}, ‖a • u₁ t + b • v₁ t + c • u₂ t‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 :=
    fun {t a b c} ↦ norm_sq_orthonormal_triple
      (hu₁_norm t) (hv₁_norm t) (hu₂_norm t) (huv₁ t) (hu₁u₂ t) (hv₁u₂ t) a b c
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let d0 : ℝ := 2 * s2
  have hd0_pos : 0 < d0 := by positivity
  have hd0_sq : d0 ^ 2 = 8 := by dsimp only [d0]; linear_combination 4 * hs2_sq
  let m : Fin 4 → ℝ := fun _ ↦ 4 * s2
  let q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun t ↦
    ![(1 : ℝ) • u₁ t + (1 : ℝ) • v₁ t + (1 : ℝ) • u₂ t,
      (1 : ℝ) • u₁ t + (-1 : ℝ) • v₁ t + (-1 : ℝ) • u₂ t,
      (-1 : ℝ) • u₁ t + (1 : ℝ) • v₁ t + (-1 : ℝ) • u₂ t,
      (-1 : ℝ) • u₁ t + (-1 : ℝ) • v₁ t + (1 : ℝ) • u₂ t]
  have hd_of_eq : ∀ {v : EuclideanSpace ℝ (Fin 4)} {t a b c : ℝ},
      v = a • u₁ t + b • v₁ t + c • u₂ t → a ^ 2 + b ^ 2 + c ^ 2 = 8 → ‖v‖ = d0 :=
    fun hv habc ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans <| by
      rw [hv, hsub, habc, ← hd0_sq, Real.sqrt_sq hd0_pos.le]
  have h01_d : ∀ t, ‖q t 0 - q t 1‖ = d0 := fun t ↦
    hd_of_eq (a := 0) (b := 2) (c := 2) (t := t) (by dsimp [q]; module) (by norm_num)
  have h02_d : ∀ t, ‖q t 0 - q t 2‖ = d0 := fun t ↦
    hd_of_eq (a := 2) (b := 0) (c := 2) (t := t) (by dsimp [q]; module) (by norm_num)
  have h03_d : ∀ t, ‖q t 0 - q t 3‖ = d0 := fun t ↦
    hd_of_eq (a := 2) (b := 2) (c := 0) (t := t) (by dsimp [q]; module) (by norm_num)
  have h12_d : ∀ t, ‖q t 1 - q t 2‖ = d0 := fun t ↦
    hd_of_eq (a := 2) (b := -2) (c := 0) (t := t) (by dsimp [q]; module) (by norm_num)
  have h13_d : ∀ t, ‖q t 1 - q t 3‖ = d0 := fun t ↦
    hd_of_eq (a := 2) (b := 0) (c := -2) (t := t) (by dsimp [q]; module) (by norm_num)
  have h23_d : ∀ t, ‖q t 2 - q t 3‖ = d0 := fun t ↦
    hd_of_eq (a := 0) (b := 2) (c := -2) (t := t) (by dsimp [q]; module) (by norm_num)
  have hdist : ∀ (t : ℝ) {i j : Fin 4}, i ≠ j → ‖q t i - q t j‖ = d0 := fun t i j hij ↦ by
    rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) i with
        rfl | rfl | rfl | rfl <;>
      rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) j with
        rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | exact h01_d t | exact h02_d t | exact h03_d t
        | exact h12_d t | exact h13_d t | exact h23_d t
        | exact (norm_sub_rev _ _).trans (h01_d t)
        | exact (norm_sub_rev _ _).trans (h02_d t)
        | exact (norm_sub_rev _ _).trans (h03_d t)
        | exact (norm_sub_rev _ _).trans (h12_d t)
        | exact (norm_sub_rev _ _).trans (h13_d t)
        | exact (norm_sub_rev _ _).trans (h23_d t)
  have hcf : ∀ t : ℝ, IsCollisionFree (q t) := fun t ↦
    isCollisionFree_iff.mpr fun i j hij heq ↦ by
      have h0 : ‖q t i - q t j‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hdist t hij] at h0
      exact hd0_pos.ne' h0
  have hsum_zero : ∀ t : ℝ, q t 0 + q t 1 + q t 2 + q t 3 = 0 := fun t ↦ by dsimp [q]; module
  have hcube : 4 * s2 / d0 ^ 3 = 1 / 4 := by
    have hd0_cube : d0 ^ 3 = 16 * s2 := by
      calc d0 ^ 3 = d0 ^ 2 * d0 := by ring
        _ = 8 * (2 * s2) := by rw [hd0_sq]
        _ = 16 * s2 := by ring
    rw [hd0_cube]
    field_simp [hs2_pos.ne']
    ring
  have hgrad_neg : ∀ (t : ℝ) (k : Fin 4), newtonianGrad m (q t) k = -q t k := fun t k ↦ by
    rw [newtonianGrad_apply]
    have hterm : ∀ j ∈ Finset.univ.erase k,
        (m j / ‖q t k - q t j‖ ^ 3) • (q t j - q t k) = (1 / 4 : ℝ) • (q t j - q t k) := by
      intro j hj
      rw [hdist t (Finset.mem_erase.mp hj).1.symm]
      change (4 * s2 / d0 ^ 3) • (q t j - q t k) = _
      rw [hcube]
    have hsum : ∑ x ∈ Finset.univ.erase k, (q t x - q t k) = -((4 : ℝ) • q t k) := by
      have hu : ∑ x : Fin 4, (q t x - q t k) = -((4 : ℝ) • q t k) := by
        rw [Finset.sum_sub_distrib, Fin.sum_univ_four, hsum_zero t, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 4, Nat.cast_ofNat,
          zero_sub]
      rw [← zero_add (∑ x ∈ Finset.univ.erase k, _), ← sub_self (q t k),
        Finset.add_sum_erase Finset.univ (fun x ↦ q t x - q t k) (Finset.mem_univ k), hu]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hsum]
    module
  have hsol : IsNewtonianSolutionOn m q Set.univ := by
    rw [isNewtonianSolutionOn_iff]
    intro t _
    refine ⟨hcf t, fun k ↦ ?_⟩
    rw [hgrad_neg t k]
    rcases (by decide : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) k with
      rfl | rfl | rfl | rfl
    · simpa [q] using hasDerivAt_deriv_linComb_three hu₁_d hv₁_d hu₂_d hv₂_d 1 1 1 t
    · simpa [q] using hasDerivAt_deriv_linComb_three hu₁_d hv₁_d hu₂_d hv₂_d 1 (-1) (-1) t
    · simpa [q] using hasDerivAt_deriv_linComb_three hu₁_d hv₁_d hu₂_d hv₂_d (-1) 1 (-1) t
    · simpa [q] using hasDerivAt_deriv_linComb_three hu₁_d hv₁_d hu₂_d hv₂_d (-1) (-1) 1 t
  refine ⟨m, q, fun _ ↦ by positivity, hsol, isRelativeEquilibriumDistOn_iff.mpr fun i j ↦ ?_⟩
  rw [hasConstantDistanceOn_iff]
  intro s _ t _
  by_cases hij : i = j
  · subst hij; simp
  · rw [hdist s hij, hdist t hij]

/-- Joint intended-domain non-vacuity witness for `fixesKDistancesForceRelEq_four_five`: all
hypotheses (`I.Nonempty`, `IsOpen I`, `IsPreconnected I`, positive masses, global Newtonian
four-body solution, and $5$ of $6$ fixed mutual distances) are jointly inhabited in
$\mathbb{R}^4$. -/
theorem exists_fourBody_five_const_hypotheses_witness :
    ∃ (m : Fin 4 → ℝ) (q : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 4)) (I : Set ℝ)
      (S : Finset (Fin 4 × Fin 4)),
      I.Nonempty ∧ IsOpen I ∧ IsPreconnected I ∧ (∀ i, 0 < m i) ∧
      IsNewtonianSolutionOn m q I ∧
      S ⊆ pairFinset 4 ∧ S.card = 5 ∧ (∀ p ∈ S, HasConstantDistanceOn q I p.1 p.2) ∧
      IsRelativeEquilibriumDistOn q I := by
  obtain ⟨m, q, hm, hsol, hrel⟩ := exists_positive_mass_relEq_fourBody
  let S : Finset (Fin 4 × Fin 4) := (pairFinset 4).erase (2, 3)
  have hmem : ((2 : Fin 4), (3 : Fin 4)) ∈ pairFinset 4 := by simp [pairFinset_def]
  refine ⟨m, q, Set.univ, S, Set.univ_nonempty, isOpen_univ, isPreconnected_univ, hm, hsol,
    Finset.erase_subset _ _, ?_, fun p _ ↦ isRelativeEquilibriumDistOn_iff.mp hrel p.1 p.2, hrel⟩
  rw [Finset.card_erase_of_mem hmem, card_pairFinset]
  decide

end NonVacuityFourBody

end Papers.arxiv_2407_17812
