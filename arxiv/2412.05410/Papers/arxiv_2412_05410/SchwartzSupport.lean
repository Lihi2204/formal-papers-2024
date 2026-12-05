/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.SchwartzSpace
public import Papers.arxiv_2412_05410.TwoNormSupport

/-!
# Length Functions, Schwartz Spaces, and Rapid Decay Support Recovery

Formalization of Section 3.2 of Fuller--Karmakar (`arXiv:2412.05410v1`),
*"Fourier coefficients and rapid decay in reduced groupoid C*-algebras"*, under standard Lean
axioms:

1. **Length functions and Schwartz spaces (`IsLengthFunction`, `schwartzNorm`,
   `SchwartzSobolevSpace`, `SchwartzSpace`, `SchwartzSpaceOn`)**:
   Groupoid length functions $L \colon G \to [0, \infty)$, weighted Sobolev–Schwartz norms
   $\|f\|_{2,p,L}$, completions $H^{2,L,p}(\Sigma; G)$ and $H^{2,L}(\Sigma; G)$, and the localized
   Schwartz space $H^{2,L}(\Sigma|_U; U) = \bigcap_{p \ge 1}
   \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_{2,p,L}} \cap C_0(\Sigma|_U; U)$ over an open subset
   $U \subseteq G$.
2. **Schwartz open-support recovery (`schwartzSobolev_openSupport_approx`,
   `schwartzSpace_openSupport_mem`, `schwartzSpace_mem_schwartzSpaceOn_sectionOpenSupport`)**:
   Rescaling by $(1 + L)^{\pm p}$ reduces open-support approximation in $H^{2,L,p}(\Sigma; G)$ to
   open-support approximation in $\ell^2(\Sigma; G)$, showing that every
   $f \in H^{2,L}(\Sigma; G)$ with $\mathrm{supp}(f) \subseteq U$ belongs to
   $H^{2,L}(\Sigma|_U; U)$.
3. **Rapid decay support recovery (`HasRapidDecay`,
   `exists_reducedCStar_of_schwartzSpace_of_hasRapidDecay`,
   `rapidDecay_schwartzSpace_exists_compactlySupported_lt`,
   `rapidDecay_schwartzSpace_openSupport_approx`)**:
   When $\Sigma \to G$ has the rapid decay property with respect to a continuous length function
   $L$, every $a \in C_r^*(\Sigma; G)$ whose Fourier-coefficient section belongs to
   $H^{2,L}(\Sigma; G)$ lies in $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where
   $U = \mathrm{supp}(a)$.
-/

public section

open scoped Topology
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section SchwartzAndRapidDecay

variable {G : Type*} [Category G] [IsGroupoid G]

/-- A length function $L \colon G \to [0, \infty)$ on a groupoid $G$: non-negative, vanishing on
units $G^{(0)}$, symmetric under inversion, and subadditive on composable pairs. -/
abbrev IsLengthFunction (L : Quiver.Total G → ℝ) : Prop :=
  CStarAlgebra.EtaleGroupoid.IsLengthFunction L

variable [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

/-- The weighted Sobolev–Schwartz norm $\|f\|_{2,p,L}$ for $p \in \mathbb{N}$. -/
@[expose] noncomputable def schwartzNorm (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) : ℝ :=
  CStarAlgebra.EtaleGroupoid.schwartzNorm E L p f

/-- Definitional formula for `schwartzNorm`. -/
theorem schwartzNorm_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ)
    (f : VanishingAtInfinitySection E) :
    schwartzNorm E L p f = CStarAlgebra.EtaleGroupoid.schwartzNorm E L p f := rfl

/-- The $p$-th Sobolev–Schwartz completion $H^{2,L,p}(\Sigma; G) \subseteq C_0(\Sigma; G)$. -/
@[expose] def SchwartzSobolevSpace (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    Set (VanishingAtInfinitySection E) :=
  CStarAlgebra.EtaleGroupoid.SchwartzSobolevSpace E L p

/-- Definitional formula for `SchwartzSobolevSpace`. -/
theorem schwartzSobolevSpace_def (E : Twist G) (L : Quiver.Total G → ℝ) (p : ℕ) :
    SchwartzSobolevSpace E L p = CStarAlgebra.EtaleGroupoid.SchwartzSobolevSpace E L p := rfl

/-- The Schwartz space $H^{2,L}(\Sigma; G) = \bigcap_{p \in \mathbb{N}} H^{2,L,p}(\Sigma; G)
\subseteq C_0(\Sigma; G)$. -/
@[expose] def SchwartzSpace (E : Twist G) (L : Quiver.Total G → ℝ) :
    Set (VanishingAtInfinitySection E) :=
  CStarAlgebra.EtaleGroupoid.SchwartzSpace E L

/-- Definitional formula for `SchwartzSpace`. -/
theorem schwartzSpace_def (E : Twist G) (L : Quiver.Total G → ℝ) :
    SchwartzSpace E L = CStarAlgebra.EtaleGroupoid.SchwartzSpace E L := rfl

/-- The localized Schwartz space
$H^{2,L}(\Sigma|_U; U) = \bigcap_{p \ge 1} \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_{2,p,L}} \cap
C_0(\Sigma|_U; U)$ over an open subset $U \subseteq G$: continuous sections supported in $U$
vanishing at infinity on the subspace $U$ and approximable in every $\|\cdot\|_{2,p,L}$ ($p \ge 1$)
by compactly supported sections supported in $U$. -/
@[expose] def SchwartzSpaceOn (E : Twist G) (L : Quiver.Total G → ℝ)
    (U : Set (Quiver.Total G)) : Set (VanishingAtInfinitySection E) :=
  {f : VanishingAtInfinitySection E |
    sectionOpenSupport E f.toFun ⊆ U ∧
    Tendsto (fun u : U ↦ ‖f u.1‖) (cocompact U) (𝓝 0) ∧
    ∀ p : ℕ, 1 ≤ p → HasFiniteSchwartzNorm E L p f ∧
      ∀ ε > 0, ∃ g : CompactlySupportedSection E,
        sectionSupport E g.toFun ⊆ U ∧
        schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε}

/-- Definitional formula for `SchwartzSpaceOn`. -/
theorem schwartzSpaceOn_def (E : Twist G) (L : Quiver.Total G → ℝ) (U : Set (Quiver.Total G)) :
    SchwartzSpaceOn E L U =
      {f : VanishingAtInfinitySection E |
        sectionOpenSupport E f.toFun ⊆ U ∧
        Tendsto (fun u : U ↦ ‖f u.1‖) (cocompact U) (𝓝 0) ∧
        ∀ p : ℕ, 1 ≤ p → HasFiniteSchwartzNorm E L p f ∧
          ∀ ε > 0, ∃ g : CompactlySupportedSection E,
            sectionSupport E g.toFun ⊆ U ∧
            schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε} := rfl

/-- Membership characterization for `SchwartzSpaceOn`. -/
@[simp] theorem mem_schwartzSpaceOn_iff {E : Twist G} {L : Quiver.Total G → ℝ}
    {U : Set (Quiver.Total G)} {f : VanishingAtInfinitySection E} :
    f ∈ SchwartzSpaceOn E L U ↔
      sectionOpenSupport E f.toFun ⊆ U ∧
      Tendsto (fun u : U ↦ ‖f u.1‖) (cocompact U) (𝓝 0) ∧
      ∀ p : ℕ, 1 ≤ p → HasFiniteSchwartzNorm E L p f ∧
        ∀ ε > 0, ∃ g : CompactlySupportedSection E,
          sectionSupport E g.toFun ⊆ U ∧
          schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε := Iff.rfl

/-- Open-support approximation in $H^{2,L,p}(\Sigma; G)$: if $L$ is a continuous length function on
$G$ and $f \in H^{2,L,p}(\Sigma; G)$ satisfies $\mathrm{supp}(f) = \{\gamma : f(\gamma) \ne 0\}
\subseteq U$ with $U \subseteq G$ open, then $f$ can be approximated in $\|\cdot\|_{2,p,L}$ by
sections in $C_c(\Sigma; G)$ with closed support in $U$. -/
theorem schwartzSobolev_openSupport_approx [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) (hLcont : Continuous L) {p : ℕ}
    {f : VanishingAtInfinitySection E} (hf : f ∈ SchwartzSobolevSpace E L p)
    {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E f.toFun ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CompactlySupportedSection E,
      sectionSupport E g.toFun ⊆ U ∧
      schwartzNorm E L p (f - g.toVanishingAtInfinitySection) < ε := by
  let wf := weightVanishingSection E L hL.nonneg p hLcont f hf
  obtain ⟨hwf_l2, hrescale⟩ :=
    mem_l2Section_weightVanishingSection L hL.nonneg p hLcont f hf
  have hwf_supp : sectionOpenSupport E wf.toFun ⊆ U := by
    rwa [sectionOpenSupport_weightVanishingSection E L hL.nonneg p hLcont f hf]
  obtain ⟨h, hh_supp, hh_lt⟩ := l2Section_openSupport_approx hwf_l2 hU hwf_supp hε
  refine ⟨unweightCompactSection E L hL.nonneg p hLcont h,
    (sectionSupport_unweightCompactSection_subset E L hL.nonneg p hLcont h).trans hh_supp, ?_⟩
  rw [schwartzNorm_def, hrescale h]
  exact hh_lt

/-- Membership in $H^{2,L}(\Sigma|_U; U)$ from open-support containment: if $L$ is a continuous
length function on $G$ and $f \in H^{2,L}(\Sigma; G)$ has open support
$\mathrm{supp}(f) \subseteq U$ for an open subset $U \subseteq G$, then
$f \in H^{2,L}(\Sigma|_U; U)$. -/
theorem schwartzSpace_openSupport_mem [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) (hLcont : Continuous L)
    {f : VanishingAtInfinitySection E} (hf : f ∈ SchwartzSpace E L)
    {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E f.toFun ⊆ U) :
    f ∈ SchwartzSpaceOn E L U := by
  refine ⟨hsupp, f.tendsto_norm_cocompact_subtype hsupp, fun p _ ↦ ?_⟩
  have hfp : f ∈ SchwartzSobolevSpace E L p := Set.mem_iInter.mp hf p
  exact ⟨hfp.1, fun ε hε ↦ schwartzSobolev_openSupport_approx hL hLcont hfp hU hsupp hε⟩

/-- Open-support specialization: for any continuous length function $L$ and any
$f \in H^{2,L}(\Sigma; G)$, setting $U = \mathrm{supp}(f) = \{\gamma : f(\gamma) \ne 0\}$ yields
$f \in H^{2,L}(\Sigma|_U; U)$. -/
theorem schwartzSpace_mem_schwartzSpaceOn_sectionOpenSupport [IsEtaleGroupoid G]
    [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}
    {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) (hLcont : Continuous L)
    {f : VanishingAtInfinitySection E} (hf : f ∈ SchwartzSpace E L) :
    f ∈ SchwartzSpaceOn E L (sectionOpenSupport E f.toFun) :=
  schwartzSpace_openSupport_mem hL hLcont hf
    (isOpen_sectionOpenSupport f.continuous_toFun) Set.Subset.rfl

/-- The rapid decay property of $\Sigma \to G$ with respect to a length function $L$: there exist
$c > 0$ and $p \ge 1$ such that $\|g\|_r \le c \|g\|_{2,p,L}$ for all $g \in C_c(\Sigma; G)$. -/
@[expose] def HasRapidDecay [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (E : Twist G) (L : Quiver.Total G → ℝ) : Prop :=
  CStarAlgebra.EtaleGroupoid.HasRapidDecay E L

/-- Definitional characterization of `HasRapidDecay`. -/
theorem hasRapidDecay_def [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] (E : Twist G) (L : Quiver.Total G → ℝ) :
    HasRapidDecay E L ↔ ∃ (c : ℝ) (p : ℕ), 0 < c ∧ 1 ≤ p ∧
      ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p := Iff.rfl

/-- Logical equivalence for `HasRapidDecay`. -/
theorem hasRapidDecay_iff [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {L : Quiver.Total G → ℝ} :
    HasRapidDecay E L ↔ ∃ (c : ℝ) (p : ℕ), 0 < c ∧ 1 ≤ p ∧
      ∀ g : CompactlySupportedSection E, g.reducedNorm ≤ c * g.schwartzNorm L p := Iff.rfl

/-- Canonical embedding $H^{2,L}(\Sigma; G) \hookrightarrow C_r^*(\Sigma; G)$ under the rapid decay
property: every $f \in H^{2,L}(\Sigma; G)$ is the Fourier-coefficient section of a unique element
$a \in C_r^*(\Sigma; G)$. -/
theorem exists_reducedCStar_of_schwartzSpace_of_hasRapidDecay [IsEtaleGroupoid G]
    [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}
    {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) (hLcont : Continuous L)
    (hrd : HasRapidDecay E L) {f : VanishingAtInfinitySection E} (hf : f ∈ SchwartzSpace E L) :
    ∃! a : ReducedGroupoidCStar E, fourierCoeff a = f := by
  obtain ⟨c, p, hc, _, hrd_ineq⟩ := hrd
  obtain ⟨a, ⟨ha, _, _⟩, huniq⟩ := exists_reducedCStar_fourierCoeff_eq_of_hasRapidDecay
    hL hLcont hc hrd_ineq (Set.mem_iInter.mp hf p)
  exact ⟨a, ha, fun b hb ↦ fourierCoeff_injective (hb.trans ha.symm)⟩

/-- Quantitative $\varepsilon$-approximation in reduced norm for Schwartz elements under the rapid
decay property: if $a \in C_r^*(\Sigma; G)$ satisfies `fourierCoeff a ∈ SchwartzSpace E L`, then
for every $\varepsilon > 0$ there exists $g \in C_c(\Sigma; G)$ supported in `openSupport a` with
$\|a - \Pi(g)\|_r < \varepsilon$. -/
theorem rapidDecay_schwartzSpace_exists_compactlySupported_lt [IsEtaleGroupoid G]
    [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] {E : Twist G}
    {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) (hLcont : Continuous L)
    (hrd : HasRapidDecay E L) {a : ReducedGroupoidCStar E}
    (hf : fourierCoeff a ∈ SchwartzSpace E L) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CompactlySupportedSection E,
      sectionSupport E g.toFun ⊆ openSupport a ∧
      ‖a - toReducedGroupoidCStar E g‖ < ε := by
  obtain ⟨c, p, hc, _, hrd_ineq⟩ := hrd
  have hfp : fourierCoeff a ∈ SchwartzSobolevSpace E L p := Set.mem_iInter.mp hf p
  obtain ⟨a', ⟨hfc', _, hbound'⟩, _⟩ :=
    exists_reducedCStar_fourierCoeff_eq_of_hasRapidDecay hL hLcont hc hrd_ineq hfp
  have ha_eq : a = a' := fourierCoeff_injective hfc'.symm
  obtain ⟨g, hg_supp, hg_lt⟩ := schwartzSobolev_openSupport_approx hL hLcont hfp
    (isOpen_openSupport a) (openSupport_eq_sectionOpenSupport a).symm.subset (div_pos hε hc)
  refine ⟨g, hg_supp, ?_⟩
  rw [ha_eq]
  exact (hbound' g).trans_lt ((mul_lt_mul_of_pos_left hg_lt hc).trans_eq (mul_div_cancel₀ ε hc.ne'))

/-- Rapid decay support recovery for $H^{2,L}(\Sigma; G)$: if $L$ is a continuous length function
on a locally compact Hausdorff étale groupoid $G$ for which $\Sigma \to G$ has the rapid decay
property, then every $a \in C_r^*(\Sigma; G)$ with `fourierCoeff a ∈ SchwartzSpace E L` belongs to
$\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where $U = \mathrm{supp}(a)$. -/
theorem rapidDecay_schwartzSpace_openSupport_approx [IsEtaleGroupoid G] [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {L : Quiver.Total G → ℝ}
    (hL : IsLengthFunction L) (hLcont : Continuous L) (hrd : HasRapidDecay E L)
    {a : ReducedGroupoidCStar E} (hf : fourierCoeff a ∈ SchwartzSpace E L) :
    a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg_supp, hg_lt⟩ :=
    rapidDecay_schwartzSpace_exists_compactlySupported_lt hL hLcont hrd hf hε
  exact ⟨toReducedGroupoidCStar E g, ⟨g, hg_supp, rfl⟩, by rwa [dist_eq_norm]⟩

end SchwartzAndRapidDecay

end Papers.arxiv_2412_05410
