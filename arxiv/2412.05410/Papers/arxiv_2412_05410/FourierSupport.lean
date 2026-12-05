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

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Amenability
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.HLSGroupoid
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.Subgroupoid

import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.PositiveDefiniteMultiplier
import Mathlib.Logic.Equiv.List

/-!
# Fourier Coefficients, Open Support, and Closed-Support Counterexamples

Formalization of Section 1 (Question 1) and Theorems 2.2–2.3 of Fuller--Karmakar
(`arXiv:2412.05410v1`), *"Fourier coefficients and rapid decay in reduced groupoid C*-algebras"*,
under standard Lean axioms (see `InvariantDiagram.lean` for the invariant subgroupoid diagram and
Example 2.4):

1. **Fourier coefficients, open support, and Question 1 (Definition 2.1)**:
   `fourierCoeffSection`, `openSupport`, `isOpen_openSupport`, `fourierCoeffSection_injective`,
   `norm_fourierCoeffSection_le`, `OpenSupportApproximation`, and `OpenSupportQuestion`.
2. **Amenable groupoids (Theorem 2.2)**:
   `amenable_openSupport_approx`, proving open-support approximation for every topologically
   amenable locally compact Hausdorff étale groupoid.
3. **Closed open support: counterexample and sharp repairs (Theorem 2.3)**:
   * `exists_closed_openSupport_not_mem_closure`: explicit counterexample on `HLSFreeGroupTwo`
     showing that merely having closed (clopen) open support does not suffice when $G$ is
     non-compact and the support is not a subgroupoid.
   * `clopenSubgroupoid_openSupport_approx`: positive recovery when $\mathrm{supp}(a) \subseteq H$
     for a clopen subgroupoid $H$ (cf. [DGNRW, Lemma 3.8]).
   * `compact_openSupport_approx`: positive recovery when $\mathrm{supp}(a)$ is compact.
-/

public section

open scoped Topology ComplexOrder ZeroAtInfty CompactlySupported InnerProductSpace
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section FourierCoefficientsAndOpenSupport

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

/-- The continuous $C_0$-section $j(a) \in C_0(\Sigma; G)$ of Fourier coefficients of
$a \in C_r^*(\Sigma; G)$ (Section 2.1 of Fuller--Karmakar). -/
@[expose] noncomputable def fourierCoeffSection (E : Twist G) (a : ReducedGroupoidCStar E) :
    VanishingAtInfinitySection E :=
  fourierCoeff a

/-- Definitional formula for `fourierCoeffSection`. -/
theorem fourierCoeffSection_def (E : Twist G) (a : ReducedGroupoidCStar E) :
    fourierCoeffSection E a = fourierCoeff a := rfl

/-- Evaluation formula for `fourierCoeffSection`. -/
@[simp] theorem fourierCoeffSection_apply (E : Twist G) (a : ReducedGroupoidCStar E)
    (γ : Quiver.Total G) : fourierCoeffSection E a γ = fourierCoeff a γ := rfl

/-- The open support $\mathrm{supp}(a) = \{\gamma \in G \colon j(a)(\gamma) \neq 0\}$ of
$a \in C_r^*(\Sigma; G)$ (Definition 2.1 of Fuller--Karmakar). -/
@[expose] def openSupport (E : Twist G) (a : ReducedGroupoidCStar E) : Set (Quiver.Total G) :=
  CStarAlgebra.EtaleGroupoid.openSupport a

/-- Definitional formula for `openSupport`. -/
theorem openSupport_def (E : Twist G) (a : ReducedGroupoidCStar E) :
    openSupport E a = CStarAlgebra.EtaleGroupoid.openSupport a := rfl

/-- Membership characterization for `openSupport`. -/
@[simp] theorem mem_openSupport_iff (E : Twist G) (a : ReducedGroupoidCStar E)
    (γ : Quiver.Total G) : γ ∈ openSupport E a ↔ fourierCoeff a γ ≠ 0 := Iff.rfl

/-- The support $\mathrm{supp}(a)$ is an open subset of $G$ for every $a \in C_r^*(\Sigma; G)$. -/
theorem isOpen_openSupport (E : Twist G) (a : ReducedGroupoidCStar E) :
    IsOpen (openSupport E a) := CStarAlgebra.EtaleGroupoid.isOpen_openSupport a

/-- Injectivity of the Fourier coefficient map $j \colon C_r^*(\Sigma; G) \to C_0(\Sigma; G)$. -/
theorem fourierCoeffSection_injective (E : Twist G) : Function.Injective (fourierCoeffSection E) :=
  fun _ _ h ↦ fourierCoeff_injective h

/-- Contractivity $\|j(a)\|_\infty \le \|a\|_r$ of the Fourier coefficient map. -/
theorem norm_fourierCoeffSection_le (E : Twist G) (a : ReducedGroupoidCStar E) :
    ‖fourierCoeffSection E a‖ ≤ ‖a‖ := norm_fourierCoeff_le a

/-- Open-support approximation property (Question 1 of Fuller--Karmakar) for a single element
$a \in C_r^*(\Sigma; G)$: $a \in \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where
$U = \mathrm{supp}(a)$. -/
@[expose] def OpenSupportApproximation (E : Twist G) (a : ReducedGroupoidCStar E) : Prop :=
  a ∈ closure (sectionsSupportedIn E (openSupport E a))

/-- Definitional formula for `OpenSupportApproximation`. -/
theorem openSupportApproximation_def (E : Twist G) (a : ReducedGroupoidCStar E) :
    OpenSupportApproximation E a ↔
      a ∈ closure (sectionsSupportedIn E (openSupport E a)) := Iff.rfl

/-- Characterization of `OpenSupportApproximation`. -/
@[simp] theorem openSupportApproximation_iff (E : Twist G) (a : ReducedGroupoidCStar E) :
    OpenSupportApproximation E a ↔
      a ∈ closure (sectionsSupportedIn E (openSupport E a)) := Iff.rfl

/-- Question 1 of Fuller--Karmakar for a twisted groupoid $\Sigma \to G$: every
$a \in C_r^*(\Sigma; G)$ lies in $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ for
$U = \mathrm{supp}(a)$. -/
@[expose] def OpenSupportQuestion (E : Twist G) : Prop :=
  ∀ a : ReducedGroupoidCStar E, OpenSupportApproximation E a

/-- Definitional formula for `OpenSupportQuestion`. -/
theorem openSupportQuestion_def (E : Twist G) :
    OpenSupportQuestion E ↔ ∀ a : ReducedGroupoidCStar E, OpenSupportApproximation E a := Iff.rfl

/-- **Theorem 2.2 of Fuller--Karmakar** (cf. [BEFP R21, Theorem 4.2]): if $G$ is a topologically
amenable locally compact Hausdorff étale groupoid, then every $a \in C_r^*(\Sigma; G)$ lies in
$\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ for $U = \mathrm{supp}(a)$. -/
theorem amenable_openSupport_approx (hG : IsTopologicallyAmenable G) (E : Twist G)
    (a : ReducedGroupoidCStar E) : OpenSupportApproximation E a :=
  mem_closure_sectionsSupportedIn_of_isTopologicallyAmenable hG E a

/-- Question 1 has an affirmative answer for every twist over a topologically amenable locally
compact Hausdorff étale groupoid. -/
theorem amenable_openSupportQuestion (hG : IsTopologicallyAmenable G) (E : Twist G) :
    OpenSupportQuestion E := fun a ↦ amenable_openSupport_approx hG E a

end FourierCoefficientsAndOpenSupport

/-! ### Clopen Subgroupoid and Compact Support Repairs (Theorem 2.3) -/

section ClopenAndCompactSupport

variable {G : Type*} [Groupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

private noncomputable def subgroupoidIndicator (H : CategoryTheory.Subgroupoid G) :
    Quiver.Total G → ℂ := by
  classical exact fun γ ↦ if γ ∈ H.arrowSet then 1 else 0

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
private lemma isGroupoidPositiveDefinite_subgroupoidIndicator
    (H : CategoryTheory.Subgroupoid G) : IsGroupoidPositiveDefinite (subgroupoidIndicator H) := by
  classical
  rw [isGroupoidPositiveDefinite_iff]; intro _ n γ; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  let rel : Fin n → Fin n → Prop := fun i j ↦
    gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]) ∈ H.arrowSet
  have hrel_symm : ∀ {i j}, rel i j → rel j i := fun {i j} hij ↦ by
    have hinv : ginv (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])) =
        gmul (γ j).1 (ginv (γ i).1) (by rw [ginv_right, (γ j).2, (γ i).2]) :=
      (ginv_gmul _ _ _).trans (gmul_congr (ginv_ginv _) rfl _ _)
    dsimp only [rel] at hij ⊢; rwa [← hinv, Subgroupoid.ginv_mem_arrowSet_iff]
  have hrel_trans : ∀ {i j k}, rel i j → rel j k → rel i k := fun {i j k} hij hjk ↦ by
    have hj : gmul (ginv (γ j).1) (gmul (γ j).1 (ginv (γ k).1)
          (by rw [ginv_right, (γ j).2, (γ k).2])) (by rw [gmul_right, ginv_left]) = ginv (γ k).1 :=
      ((gmul_assoc _ _ _ _ _).symm.trans (gmul_congr (ginv_gmul_cancel _) rfl _ _)).trans
        (gunit_gmul _ (by rw [ginv_right, (γ j).2, (γ k).2]))
    have hp : gmul (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))
        (gmul (γ j).1 (ginv (γ k).1) (by rw [ginv_right, (γ j).2, (γ k).2])) (by simp) =
        gmul (γ i).1 (ginv (γ k).1) (by rw [ginv_right, (γ i).2, (γ k).2]) :=
      (gmul_assoc _ _ _ _ _).trans (gmul_congr rfl hj _ _)
    dsimp only [rel] at hij hjk ⊢; rw [← hp]; exact Subgroupoid.gmul_mem_arrowSet hij hjk (by simp)
  refine ⟨by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, subgroupoidIndicator]
    split_ifs with h1 h2 h3 <;> simp only [star_one, star_zero]
    exacts [absurd (hrel_symm h1) h2, absurd (hrel_symm h3) h1], fun v ↦ ?_⟩
  let C : Fin n → Finset (Fin n) := fun j ↦ Finset.univ.filter (rel j)
  have hrel_iff : ∀ j k, rel j k ↔ rel j j ∧ rel k k ∧ C j = C k := fun j k ↦
    ⟨fun hjk ↦ ⟨hrel_trans hjk (hrel_symm hjk), hrel_trans (hrel_symm hjk) hjk, Finset.ext fun m ↦
      by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
         exact ⟨fun hjm ↦ hrel_trans (hrel_symm hjk) hjm, fun hkm ↦ hrel_trans hjk hkm⟩⟩,
      fun ⟨_, hkk, hC⟩ ↦ by
        have hk : k ∈ C k := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩
        rw [← hC] at hk; exact (Finset.mem_filter.mp hk).2⟩
  let u : Finset (Fin n) → ℂ := fun S ↦ ∑ j : Fin n, if rel j j ∧ C j = S then v j else 0
  have hsum_eq : (star v ⬝ᵥ ((Matrix.of fun i j : Fin n ↦ subgroupoidIndicator H
        (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2]))).mulVec v)) =
      ∑ S : Finset (Fin n), star (u S) * u S := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, subgroupoidIndicator, u]
    rw [show (∑ i : Fin n, star (v i) * ∑ j : Fin n, (if rel i j then (1 : ℂ) else 0) * v j) =
          ∑ j : Fin n, ∑ k : Fin n, star (v j) * ((if rel j k then (1 : ℂ) else 0) * v k) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      show (∑ S : Finset (Fin n), star (∑ j : Fin n, if rel j j ∧ C j = S then v j else 0) *
            ∑ k : Fin n, if rel k k ∧ C k = S then v k else 0) =
          ∑ j : Fin n, ∑ k : Fin n, ∑ S : Finset (Fin n),
            star (if rel j j ∧ C j = S then v j else 0) * (if rel k k ∧ C k = S then v k else 0)
        from by simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : rel j k
    · obtain ⟨hjj, hkk, hCjk⟩ := (hrel_iff j k).mp hjk
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hjk), one_mul]; symm
      exact (Finset.sum_eq_single (C j) (fun S _ hSC ↦ by simp [Ne.symm hSC])
        fun hn ↦ False.elim (hn (Finset.mem_univ _))).trans (by simp [hjj, hkk, hCjk])
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hjk h), zero_mul, mul_zero]; symm
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hj : rel j j ∧ C j = S
      · by_cases hk : rel k k ∧ C k = S
        · exact absurd ((hrel_iff j k).mpr ⟨hj.1, hk.1, hj.2.trans hk.2.symm⟩) hjk
        · simp [hk]
      · simp [hj]
  rw [hsum_eq]; exact Finset.sum_nonneg fun S _ ↦ star_mul_self_nonneg _

/-- **Sharp repair 1 of Theorem 2.3** (cf. [DGNRW, Lemma 3.8]): if $H \subseteq G$ is a clopen
subgroupoid of a locally compact Hausdorff étale groupoid $G$ and $a \in C_r^*(\Sigma; G)$ has
$\mathrm{supp}(a) \subseteq H$, then $a \in \overline{C_c(\Sigma|_H; H)}^{\|\cdot\|_r}$. -/
theorem clopenSubgroupoid_openSupport_approx (E : Twist G)
    (H : CategoryTheory.Subgroupoid G) (hH : IsClopenSubgroupoid H)
    (a : ReducedGroupoidCStar E) (hsupp : openSupport E a ⊆ H.arrowSet) :
    a ∈ closure (sectionsSupportedIn E H.arrowSet) := by
  classical
  let k := subgroupoidIndicator H
  have hkpd := isGroupoidPositiveDefinite_subgroupoidIndicator H
  have hkcont : Continuous k := continuous_iff_continuousAt.mpr fun γ ↦ by
    by_cases hγ : γ ∈ H.arrowSet
    · exact (continuousAt_const (y := (1 : ℂ))).congr (Filter.eventually_of_mem
        (hH.isOpen.mem_nhds hγ) fun η hη ↦ by
          simp [k, subgroupoidIndicator, show η ∈ H.arrowSet from hη])
    · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem
        (hH.isClosed.isOpen_compl.mem_nhds hγ) fun η hη ↦ by
          simp [k, subgroupoidIndicator, show η ∉ H.arrowSet from hη])
  have hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C :=
    ⟨1, fun _ ↦ by dsimp [k, subgroupoidIndicator]; split_ifs <;> norm_num⟩
  have hfix : schurMultiplier E k hkpd hkcont hkbdd a = a := by
    refine fourierCoeff_injective (VanishingAtInfinitySection.ext fun γ ↦ ?_)
    rw [fourierCoeff_schurMultiplier, VanishingAtInfinitySection.smulFun_apply]
    by_cases hγ : γ ∈ H.arrowSet
    · simp [k, subgroupoidIndicator, hγ]
    · have ha0 : fourierCoeff a γ = 0 := by_contra fun hne ↦ hγ (hsupp hne)
      simp [ha0]
  rw [← hfix, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (denseRange_toReducedGroupoidCStar E a) ε hε
  let g_H := g.smulFun k hkcont
  have hgH_supp : sectionSupport E g_H.toFun ⊆ H.arrowSet := closure_minimal (fun γ hγ ↦
    by_contra fun hγH ↦ hγ (by
      simp [g_H, CompactlySupportedSection.smulFun_apply, k, subgroupoidIndicator, hγH]))
    hH.isClosed_arrowSet
  refine ⟨toReducedGroupoidCStar E g_H, ⟨g_H, hgH_supp, rfl⟩, ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [← schurMultiplier_toReducedGroupoidCStar E k hkpd hkcont hkbdd g, ← map_sub]
  calc ‖schurMultiplier E k hkpd hkcont hkbdd (a - toReducedGroupoidCStar E g)‖
      ≤ ‖schurMultiplier E k hkpd hkcont hkbdd‖ * ‖a - toReducedGroupoidCStar E g‖ :=
        (schurMultiplier E k hkpd hkcont hkbdd).le_opNorm _
    _ ≤ 1 * ‖a - toReducedGroupoidCStar E g‖ := mul_le_mul_of_nonneg_right
        (norm_schurMultiplier_le E k hkpd hkcont hkbdd zero_le_one fun _ ↦ by
          dsimp [k, subgroupoidIndicator]; split_ifs <;> norm_num) (norm_nonneg _)
    _ < ε := by rwa [one_mul]

/-- **Sharp repair 2 of Theorem 2.3**: if the open support $U = \mathrm{supp}(a)$ of
$a \in C_r^*(\Sigma; G)$ is compact, then $j(a) \in C_c(\Sigma|_U; U)$ already satisfies
$\Pi(j(a)) = a$, so $a \in C_c(\Sigma|_U; U) \subseteq \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$.
-/
theorem compact_openSupport_approx (E : Twist G) (a : ReducedGroupoidCStar E)
    (hcomp : IsCompact (openSupport E a)) :
    a ∈ sectionsSupportedIn E (openSupport E a) ∧ OpenSupportApproximation E a := by
  have hsupp_eq : sectionSupport E (fourierCoeff a).toFun = openSupport E a :=
    hcomp.isClosed.closure_eq
  let g : CompactlySupportedSection E :=
    { toFun := (fourierCoeff a).toFun, continuous_toFun := (fourierCoeff a).continuous_toFun
      hasCompactSupport_toFun := hsupp_eq ▸ hcomp }
  have hga : toReducedGroupoidCStar E g = a :=
    fourierCoeff_injective (by rw [fourierCoeff_toReducedGroupoidCStar]; rfl)
  exact ⟨⟨g, hsupp_eq.subset, hga⟩, subset_closure ⟨g, hsupp_eq.subset, hga⟩⟩

/-- If $G$ has compact arrow space and $\mathrm{supp}(a)$ is closed, then $\mathrm{supp}(a)$ is
compact and $a \in C_c(\Sigma|_U; U) \subseteq \overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$. -/
theorem closed_openSupport_approx_of_compactSpace [CompactSpace (Quiver.Total G)]
    (E : Twist G) (a : ReducedGroupoidCStar E) (hclosed : IsClosed (openSupport E a)) :
    a ∈ sectionsSupportedIn E (openSupport E a) ∧ OpenSupportApproximation E a :=
  compact_openSupport_approx E a hclosed.isCompact

end ClopenAndCompactSupport

/-! ### Closed-Support Counterexample to Theorem 2.3 -/

section HLSCounterexamples

private lemma closed_openSupport_counterexample_bounds : 0 < 4 - 2 * Real.sqrt 3 := by
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma fiberRep_hls_eq_zero_of_left
    (g : CompactlySupportedSection (Twist.trivial HLSFreeGroupTwo))
    (x : HLSFreeGroupTwo) (hg : ∀ γ : Quiver.Total HLSFreeGroupTwo, γ.left = x → g γ = 0) :
    fiberRepOfCStar (Twist.trivial HLSFreeGroupTwo) x
      (toReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo) g) = 0 := by
  rw [fiberRepOfCStar_toReducedGroupoidCStar]
  refine ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun η ↦ ?_)
  rw [fiberRepCLM_apply, fiberRepFun_def]; simp only [zero_apply, lp.coeFn_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [hg α.1 (by rw [α.1.hom.2, α.2, ← η.1.hom.2, η.2]), LineFiber.zero_fiberMul,
    ← LineFiber.mk_zero (Classical.arbitrary ((Twist.trivial HLSFreeGroupTwo).Fiber _)),
    LineFiber.fiberCast_mk, LineFiber.mk_zero]

/-- **Counterexample to Theorem 2.3 of Fuller--Karmakar**: on the locally
compact Hausdorff étale groupoid `G = HLSFreeGroupTwo` with trivial twist, there exists
`b ∈ C_r^*(G)` whose open support `U = supp(b)` is nonempty and closed (hence clopen) in `G`, yet
`b ∉ closure (C_c(U))`. -/
theorem exists_closed_openSupport_not_mem_closure :
    ∃ b : ReducedGroupoidCStar (Twist.trivial HLSFreeGroupTwo),
      IsClosed (openSupport (Twist.trivial HLSFreeGroupTwo) b) ∧
        (openSupport (Twist.trivial HLSFreeGroupTwo) b).Nonempty ∧
        b ∉ closure (sectionsSupportedIn (Twist.trivial HLSFreeGroupTwo)
          (openSupport (Twist.trivial HLSFreeGroupTwo) b)) := by
  classical
  let E := Twist.trivial HLSFreeGroupTwo; let a₀ : ReducedGroupoidCStar E := hlsNonApproxElement
  have h4_gt : 0 < 4 - 2 * Real.sqrt 3 := closed_openSupport_counterexample_bounds
  let δ : ℝ := (4 - 2 * Real.sqrt 3) / 4; have hδ_pos : 0 < δ := by positivity
  let _ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have _ : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  have _ : Countable (FreeGroup (Fin 2)) :=
    (show Function.Surjective (FreeGroup.mk (α := Fin 2)) from Quot.mk_surjective).countable
  obtain ⟨g_enum, hg_surj⟩ := exists_surjective_nat (FreeGroup (Fin 2))
  let π := hlsProj (FreeGroup (Fin 2)) freeGroupFinTwoCongruence
  have htend : ∀ g : FreeGroup (Fin 2),
      Tendsto (fun k : ℕ ↦ ‖fourierCoeff a₀ (π (OnePoint.some k, g))‖) atTop (𝓝 0) := fun g ↦ by
    have hcoe : Tendsto (OnePoint.some : ℕ → OnePoint ℕ) atTop (𝓝 OnePoint.infty) := by
      simpa [Filter.coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        using (OnePoint.tendsto_coe_infty (X := ℕ))
    have hinf0 : ‖fourierCoeff a₀ (π (OnePoint.infty, g))‖ = 0 := by
      rw [fourierCoeff_hlsNonApproxElement_of_infty
        (congrArg HLSGroupoid.toOnePoint (hlsProj_left _ _ _)), norm_zero]
    exact hinf0 ▸ (fourierCoeff a₀).continuous_toFun.continuous_norm.continuousAt.tendsto.comp
      ((continuous_hlsProj (FreeGroup (Fin 2))
        freeGroupFinTwoCongruence).continuousAt.tendsto.comp (hcoe.prodMk_nhds tendsto_const_nhds))
  have hexB : ∀ m : ℕ, ∃ B : ℕ, ∀ k ≥ B, ∀ i ≤ m,
      ‖fourierCoeff a₀ (π (OnePoint.some k, g_enum i))‖ < δ / ((m : ℝ) + 2) ^ 2 := fun m ↦ by
    have hM : ∀ i : ℕ, ∃ M : ℕ, ∀ k ≥ M,
        ‖fourierCoeff a₀ (π (OnePoint.some k, g_enum i))‖ < δ / ((m : ℝ) + 2) ^ 2 := fun i ↦ by
      rcases eventually_atTop.mp ((htend (g_enum i)).eventually
        (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / ((m : ℝ) + 2) ^ 2))) with ⟨M, hM⟩
      exact ⟨M, fun k hk ↦ by simpa [Real.dist_eq] using hM k hk⟩
    choose M hM using hM
    exact ⟨(Finset.range (m + 1)).sup M, fun k hk i hi ↦
      hM i k ((Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans hk)⟩
  choose B hB using hexB
  let N : ℕ → ℕ := Nat.rec (B 0) fun m prev ↦ max (prev + 1) (B (m + 1))
  have hN_strictMono : StrictMono N :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_bound : ∀ m k i : ℕ, N m ≤ k → i ≤ m →
      ‖fourierCoeff a₀ (π (OnePoint.some k, g_enum i))‖ < δ / ((m : ℝ) + 2) ^ 2 :=
    fun m k i hk hi ↦ hB m k ((show B m ≤ N m by
      cases m with | zero => exact le_rfl | succ _ => exact le_max_right _ _).trans hk) i hi
  let idxSet : ℕ → Finset ℕ := fun k ↦
    @Finset.filter ℕ (fun i ↦ N i ≤ k) (fun i ↦ Nat.decLe (N i) k) (Finset.range (k + 1))
  have mem_idxSet : ∀ k i : ℕ, i ∈ idxSet k ↔ i ∈ Finset.range (k + 1) ∧ N i ≤ k :=
    fun k i ↦ @Finset.mem_filter ℕ (fun j ↦ N j ≤ k) (fun j ↦ Nat.decLe (N j) k) _ i
  let Z : ℕ → Finset (Quiver.Total HLSFreeGroupTwo) :=
    fun k ↦ (idxSet k).image fun i ↦ π (OnePoint.some k, g_enum i)
  have hZ_some : ∀ k : ℕ, ∀ γ ∈ Z k, γ.left.toOnePoint = OnePoint.some k := fun k γ hγ ↦ by
    rcases Finset.mem_image.mp hγ with ⟨i, _, rfl⟩
    exact congrArg HLSGroupoid.toOnePoint (hlsProj_left _ _ _)
  have hZ_clopen : ∀ k : ℕ, IsClopen (Z k : Set (Quiver.Total HLSFreeGroupTwo)) := fun k ↦
    ⟨(Z k).finite_toSet.isClosed, by
      rw [show (Z k : Set (Quiver.Total HLSFreeGroupTwo)) = ⋃ γ ∈ Z k, {γ} by ext; simp]
      exact isOpen_biUnion fun γ hγ ↦ (isClopen_singleton_of_some _ _ (hZ_some k γ hγ)).isOpen⟩
  let h : ℕ → CompactlySupportedSection E := fun k ↦
    { toFun := fun γ ↦ if γ ∈ Z k then fourierCoeff a₀ γ else 0
      continuous_toFun := fun B S _ _ hproj ↦ continuous_iff_continuousAt.mpr fun b ↦ by
        have hfc := (fourierCoeff a₀).continuous_toFun B S ‹_› ‹_› hproj
        by_cases hb : b.1 ∈ Z k
        · exact hfc.continuousAt.congr (Filter.eventually_of_mem
            (((hZ_clopen k).isOpen.preimage continuous_subtype_val).mem_nhds hb)
            fun x hx ↦ by simp [show x.1 ∈ Z k from hx])
        · exact (continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem
            (((hZ_clopen k).isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hb)
            fun x hx ↦ by simp [show x.1 ∉ Z k from hx])
      hasCompactSupport_toFun := (Z k).finite_toSet.isCompact.of_isClosed_subset isClosed_closure
        (closure_minimal (fun γ hγ ↦ by_contra fun hn ↦
          hγ (ite_eq_right_iff.mpr fun hm ↦ absurd hm hn)) (Z k).finite_toSet.isClosed) }
  have h_apply : ∀ k γ, h k γ = if γ ∈ Z k then fourierCoeff a₀ γ else 0 := fun _ _ ↦ rfl
  have h_supp_some : ∀ k γ, h k γ ≠ 0 → γ.left.toOnePoint = OnePoint.some k := fun k γ hne ↦ by
    by_cases hγ : γ ∈ Z k
    · exact hZ_some k γ hγ
    · exact False.elim (hne (by simp [h_apply, hγ]))
  have hiNorm_le_of_le : ∀ M k : ℕ, N M ≤ k → (h k).iNorm ≤ δ / ((M : ℝ) + 2) := fun M k hk ↦ by
    have hM_mem : M ∈ idxSet k := (mem_idxSet k M).mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_strictMono.id_le M).trans hk)), hk⟩
    let mk := (idxSet k).max' ⟨M, hM_mem⟩
    have hcard_Z : (Z k).card ≤ mk + 1 := Finset.card_image_le.trans ((Finset.card_le_card
      fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' (idxSet k) i hi))).trans_eq
      (Finset.card_range _))
    have hpt : ∀ γ ∈ Z k, ‖h k γ‖ ≤ δ / ((mk : ℝ) + 2) ^ 2 := fun γ hγ ↦ by
      rcases Finset.mem_image.mp hγ with ⟨i, hi, rfl⟩
      rw [h_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hγ)]
      exact (hN_bound mk k i ((mem_idxSet k mk).mp (Finset.max'_mem _ _)).2
        (Finset.le_max' (idxSet k) i hi)).le
    have hbound : (Z k).card * (δ / ((mk : ℝ) + 2) ^ 2) ≤ δ / ((M : ℝ) + 2) := by
      have hM_le_mk : M ≤ mk := Finset.le_max' (idxSet k) M hM_mem
      have : (0 : ℝ) < (mk : ℝ) + 2 := by positivity
      have : (0 : ℝ) < (M : ℝ) + 2 := by positivity
      calc ((Z k).card : ℝ) * (δ / ((mk : ℝ) + 2) ^ 2)
          ≤ ((mk : ℝ) + 1) * (δ / ((mk : ℝ) + 2) ^ 2) := by gcongr; exact_mod_cast hcard_Z
        _ ≤ ((mk : ℝ) + 2) * (δ / ((mk : ℝ) + 2) ^ 2) := by gcongr; linarith
        _ = δ / ((mk : ℝ) + 2) := by field_simp
        _ ≤ δ / ((M : ℝ) + 2) := by gcongr
    have hcl : sectionSupport E (h k).toFun ⊆ (Z k : Set _) := closure_minimal
      (fun γ hγ ↦ by_contra fun hn ↦ hγ (ite_eq_right_iff.mpr fun hm ↦ absurd hm hn))
      (Z k).finite_toSet.isClosed
    have hsum_Z : ∀ s : Finset (Quiver.Total HLSFreeGroupTwo),
        (∀ η ∈ s, η ∈ Z k) → ∑ η ∈ s, ‖h k η‖ ≤ δ / ((M : ℝ) + 2) := fun s hs ↦
      ((Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ norm_nonneg _).trans
        (Finset.sum_le_sum hpt)).trans (by simpa using hbound)
    have : Nonempty HLSFreeGroupTwo := ⟨⟨OnePoint.infty⟩⟩
    rw [CompactlySupportedSection.iNorm_def]
    refine max_le (ciSup_le fun x ↦ ?_) (ciSup_le fun x ↦ ?_)
    · rw [CompactlySupportedSection.sourceL1Norm_def,
        ← Finset.sum_image (f := fun γ ↦ ‖h k γ‖) fun _ _ _ _ he ↦ Subtype.ext he]
      refine hsum_Z _ fun γ hγ ↦ ?_
      rcases Finset.mem_image.mp hγ with ⟨η, hη, rfl⟩
      exact hcl (CompactlySupportedSection.mem_sourceSupportFinset_iff.mp hη)
    · rw [CompactlySupportedSection.rangeL1Norm_def,
        ← Finset.sum_image (f := fun γ ↦ ‖h k γ‖) fun _ _ _ _ he ↦ Subtype.ext he]
      refine hsum_Z _ fun γ hγ ↦ ?_
      rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
      exact hcl (CompactlySupportedSection.mem_rangeSupportFinset_iff.mp hα)
  have hiNorm_lt_delta : ∀ k : ℕ, (h k).iNorm < δ := fun k ↦ by
    rcases le_or_gt (N 0) k with hk | hk
    · have hle := hiNorm_le_of_le 0 k hk; norm_num at hle; exact hle.trans_lt (half_lt_self hδ_pos)
    · have hZ_empty : Z k = ∅ := by
        rw [Finset.image_eq_empty, @Finset.filter_eq_empty_iff ℕ (fun i ↦ N i ≤ k)
          (fun i ↦ Nat.decLe (N i) k)]
        exact fun i _ hiN ↦ hk.not_ge ((hN_strictMono.monotone (Nat.zero_le i)).trans hiN)
      have hh0 : h k = 0 := by ext γ; simp [h_apply, hZ_empty]
      rwa [hh0, CompactlySupportedSection.iNorm_zero]
  have hrep_other : ∀ (k : ℕ) {x : HLSFreeGroupTwo}, x ≠ ⟨OnePoint.some k⟩ →
      fiberRepOfCStar E x (toReducedGroupoidCStar E (h k)) = 0 := fun k x hx ↦
    fiberRep_hls_eq_zero_of_left (h k) x fun γ hγ ↦ by_contra fun hne ↦
      hx (hγ.symm.trans (HLSGroupoid.ext (h_supp_some k γ hne)))
  let S : ℕ → ReducedGroupoidCStar E := fun M ↦ ∑ k ∈ Finset.range M, toReducedGroupoidCStar E (h k)
  have hIco_norm : ∀ P Q M : ℕ, N M ≤ P → P ≤ Q → ‖S Q - S P‖ ≤ δ / ((M : ℝ) + 2) :=
    fun P Q M hMP hPQ ↦ by
      rw [show S Q - S P = ∑ k ∈ Finset.Ico P Q, toReducedGroupoidCStar E (h k) by
        dsimp only [S]; rw [← Finset.sum_range_add_sum_Ico _ hPQ, add_sub_cancel_left]]
      refine norm_le_of_forall_norm_fiberRepOfCStar_le (by positivity) fun x ↦ ?_
      rw [map_sum]
      cases hx : x.toOnePoint with
      | infty =>
        rw [Finset.sum_eq_zero fun k _ ↦ hrep_other k fun heq ↦
          OnePoint.infty_ne_coe k (hx ▸ congrArg HLSGroupoid.toOnePoint heq), norm_zero]; positivity
      | coe n =>
        by_cases hn : n ∈ Finset.Ico P Q
        · rw [Finset.sum_eq_single n (fun k _ hkn ↦ hrep_other k fun heq ↦ hkn
            ((OnePoint.some_eq_iff _ _).mp (hx ▸ congrArg HLSGroupoid.toOnePoint heq)).symm)
            fun hnot ↦ False.elim (hnot hn)]
          exact (norm_fiberRepOfCStar_le x _).trans ((CompactlySupportedSection.reducedNorm_le_iNorm
            (h n)).trans (hiNorm_le_of_le M n (hMP.trans (Finset.mem_Ico.mp hn).1)))
        · rw [Finset.sum_eq_zero fun k hk ↦ hrep_other k fun heq ↦
            hn (((OnePoint.some_eq_iff _ _).mp (hx ▸ congrArg HLSGroupoid.toOnePoint heq)) ▸ hk),
            norm_zero]; positivity
  have hS_cauchy : CauchySeq S := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε hδ_pos)
    have hM_lt : δ / ((M : ℝ) + 2) < ε := by
      have h1 : (1 : ℝ) / ((M : ℝ) + 2) ≤ 1 / ((M : ℝ) + 1) := by gcongr; linarith
      calc δ / ((M : ℝ) + 2) = δ * (1 / ((M : ℝ) + 2)) := div_eq_mul_one_div _ _
        _ ≤ δ * (1 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
        _ < δ * (ε / δ) := mul_lt_mul_of_pos_left hM hδ_pos
        _ = ε := mul_div_cancel₀ ε hδ_pos.ne'
    refine ⟨N M, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact (hIco_norm m n M hm hmn).trans_lt hM_lt
    · exact (hIco_norm n m M hn hnm).trans_lt hM_lt
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  let b : ReducedGroupoidCStar E := a₀ - c
  have hrep_c : ∀ k : ℕ, fiberRepOfCStar E ⟨OnePoint.some k⟩ c =
      fiberRepOfCStar E ⟨OnePoint.some k⟩ (toReducedGroupoidCStar E (h k)) := fun k ↦ by
    have hlim := (fiberRepOfCStar E ⟨OnePoint.some k⟩).continuous.continuousAt.tendsto.comp hc_lim
    have hev : ∀ᶠ M in atTop, fiberRepOfCStar E ⟨OnePoint.some k⟩ (S M) =
        fiberRepOfCStar E ⟨OnePoint.some k⟩ (toReducedGroupoidCStar E (h k)) :=
      eventually_atTop.mpr ⟨k + 1, fun M hM ↦ by
        dsimp only [S]; rw [map_sum]
        exact Finset.sum_eq_single k (fun j _ hjk ↦ hrep_other j fun heq ↦
          hjk ((OnePoint.some_eq_iff _ _).mp (congrArg HLSGroupoid.toOnePoint heq.symm)))
          fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ eq ↦ eq.symm))
  have hfc_lim : ∀ γ : Quiver.Total HLSFreeGroupTwo,
      Tendsto (fun M ↦ ∑ k ∈ Finset.range M, h k γ) atTop (𝓝 (fourierCoeff c γ)) := fun γ ↦ by
    have hcont_ev : Continuous (fun a : ReducedGroupoidCStar E ↦ fourierCoeff a γ) :=
      Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun {a'} ha' ↦ by
        rw [dist_eq_norm] at ha' ⊢
        calc ‖fourierCoeff a' γ - fourierCoeff a γ‖ = ‖fourierCoeff (a' - a) γ‖ := by
              rw [← VanishingAtInfinitySection.sub_apply, map_sub]
          _ ≤ ‖a' - a‖ :=
              (VanishingAtInfinitySection.norm_apply_le _ γ).trans (norm_fourierCoeff_le _)
          _ < ε := ha'⟩
    have heq : (fun M ↦ fourierCoeff (S M) γ) = fun M ↦ ∑ k ∈ Finset.range M, h k γ := by
      ext M; dsimp only [S]; rw [map_sum]
      induction Finset.range M using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, VanishingAtInfinitySection.add_apply,
          fourierCoeff_toReducedGroupoidCStar,
          CompactlySupportedSection.toVanishingAtInfinitySection_apply, ih]
    exact (hcont_ev.continuousAt.tendsto.comp hc_lim).congr (fun M ↦ congrFun heq M)
  have hfc_inf : ∀ γ, γ.left.toOnePoint = OnePoint.infty → fourierCoeff b γ = 0 := fun γ hγ ↦ by
    have hc0 : fourierCoeff c γ = 0 := tendsto_nhds_unique ((hfc_lim γ).congr fun M ↦
      Finset.sum_eq_zero fun k _ ↦ by_contra fun hne ↦
        OnePoint.infty_ne_coe k (hγ ▸ h_supp_some k γ hne)) tendsto_const_nhds
    change fourierCoeff (a₀ - c) γ = 0
    rw [map_sub, VanishingAtInfinitySection.sub_apply, fourierCoeff_hlsNonApproxElement_of_infty hγ,
      hc0, sub_zero]
  have hb_zero_Z : ∀ k γ, γ ∈ Z k → fourierCoeff b γ = 0 := fun k γ hγ ↦ by
    have hfc_some : fourierCoeff c γ = h k γ := tendsto_nhds_unique (hfc_lim γ)
      (tendsto_const_nhds.congr' ((eventually_atTop.mpr ⟨k + 1, fun M hM ↦ Finset.sum_eq_single k
        (fun j _ hjk ↦ by_contra fun hne ↦ hjk ((OnePoint.some_eq_iff _ _).mp
          (hZ_some k γ hγ ▸ h_supp_some j γ hne).symm))
        fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot⟩).mono fun _ eq ↦ eq.symm))
    have hc_eq : fourierCoeff c γ = fourierCoeff a₀ γ := by
      rw [hfc_some, h_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hγ)]
    change fourierCoeff (a₀ - c) γ = 0
    rw [map_sub, VanishingAtInfinitySection.sub_apply, hc_eq, sub_self]
  have hrep_b_ge : ∀ k : ℕ, 3 * δ ≤ ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ b‖ := fun k ↦ by
    have hc_lt : ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ c‖ < δ := by
      rw [hrep_c k]; exact (norm_fiberRepOfCStar_le _ _).trans_lt
        ((CompactlySupportedSection.reducedNorm_le_iNorm (h k)).trans_lt (hiNorm_lt_delta k))
    have ha_ge : 4 * δ ≤ ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ a₀‖ := by
      have h1 := norm_fiberRepOfCStar_hlsNonApproxElement_ge k; dsimp only [δ]; linarith
    have htri : ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ a₀‖ ≤
        ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ b‖ + ‖fiberRepOfCStar E ⟨OnePoint.some k⟩ c‖ := by
      rw [show fiberRepOfCStar E ⟨OnePoint.some k⟩ a₀ =
          fiberRepOfCStar E ⟨OnePoint.some k⟩ b + fiberRepOfCStar E ⟨OnePoint.some k⟩ c by
        dsimp only [b]; rw [map_sub, sub_add_cancel]]
      exact norm_add_le _ _
    linarith
  have hb_closed : IsClosed (openSupport E b) := by
    rw [← isOpen_compl_iff]; change IsOpen (π ⁻¹' (openSupport E b)ᶜ)
    let slice : FreeGroup (Fin 2) → Set (OnePoint ℕ) :=
      fun g ↦ {x : OnePoint ℕ | π (x, g) ∉ openSupport E b}
    have hslice_open : ∀ g : FreeGroup (Fin 2), IsOpen (slice g) := fun g ↦ by
      obtain ⟨i, rfl⟩ := hg_surj g
      have hcompl_sub : (slice (g_enum i))ᶜ ⊆ (Finset.range (N i)).image OnePoint.some := by
        intro x hx; simp only [slice, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
          mem_openSupport_iff] at hx
        cases x with
        | infty =>
          exact absurd (hfc_inf _ (congrArg HLSGroupoid.toOnePoint (hlsProj_left _ _ _))) hx
        | coe k =>
          by_contra hnot
          have hk_ge : N i ≤ k := not_lt.mp fun hlt ↦
            hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩))
          have hi_mem : i ∈ idxSet k := (mem_idxSet k i).mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_strictMono.id_le i).trans hk_ge)), hk_ge⟩
          exact hx (hb_zero_Z k _ (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩))
      simpa using ((Finset.finite_toSet _).subset hcompl_sub).isClosed.isOpen_compl
    rw [show π ⁻¹' (openSupport E b)ᶜ = ⋃ g, slice g ×ˢ ({g} : Set (FreeGroup (Fin 2))) by
      ext ⟨x, g⟩; simp [slice]]
    exact isOpen_iUnion fun g ↦ (hslice_open g).prod (isOpen_discrete _)
  have hb_nonempty : (openSupport E b).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hb0 : b = 0 := fourierCoeff_injective ((VanishingAtInfinitySection.ext fun γ ↦ by
      by_contra hne; have hmem : γ ∈ openSupport E b := hne; rw [hempty] at hmem; exact hmem).trans
      (map_zero fourierCoeff).symm)
    have hge := hrep_b_ge 0; rw [hb0, map_zero, norm_zero] at hge; linarith
  have hb_not_mem : b ∉ closure (sectionsSupportedIn E (openSupport E b)) := by
    have hsub_hls : openSupport E b ⊆
        hlsOpenInvariantSubgroupoid (FreeGroup (Fin 2)) freeGroupFinTwoCongruence := fun γ hγ ↦ by
      rw [mem_hlsOpenInvariantSubgroupoid_iff]
      exact fun hinf ↦ (mem_openSupport_iff E b γ).mp hγ (hfc_inf γ hinf)
    rw [Metric.mem_closure_iff]; intro hclos
    obtain ⟨_, ⟨g, hg_supp, rfl⟩, hy_dist⟩ := hclos (3 * δ / 2) (by positivity)
    rw [dist_eq_norm] at hy_dist
    obtain ⟨N₀, hN₀⟩ := exists_nat_bound_of_compact_subset_hlsOpenInvariantSubgroupoid
      (FreeGroup (Fin 2)) freeGroupFinTwoCongruence g.hasCompactSupport_toFun
      (hg_supp.trans hsub_hls)
    have hrep_g0 : fiberRepOfCStar E ⟨OnePoint.some (N₀ + 1)⟩ (toReducedGroupoidCStar E g) = 0 :=
      fiberRep_hls_eq_zero_of_left g ⟨OnePoint.some (N₀ + 1)⟩ fun γ hγ ↦ by_contra fun hne ↦ by
        have hle := hN₀ γ (subset_closure hne) (N₀ + 1) (congrArg HLSGroupoid.toOnePoint hγ); omega
    have hdist_ge : 3 * δ ≤ ‖b - toReducedGroupoidCStar E g‖ := by
      calc 3 * δ ≤ ‖fiberRepOfCStar E ⟨OnePoint.some (N₀ + 1)⟩ b‖ := hrep_b_ge (N₀ + 1)
        _ = ‖fiberRepOfCStar E ⟨OnePoint.some (N₀ + 1)⟩ (b - toReducedGroupoidCStar E g)‖ := by
            rw [map_sub (fiberRepOfCStar E ⟨OnePoint.some (N₀ + 1)⟩) b _, hrep_g0, sub_zero]
        _ ≤ ‖b - toReducedGroupoidCStar E g‖ := norm_fiberRepOfCStar_le _ _
    linarith
  exact ⟨b, hb_closed, hb_nonempty, hb_not_mem⟩

end HLSCounterexamples

end Papers.arxiv_2412_05410
