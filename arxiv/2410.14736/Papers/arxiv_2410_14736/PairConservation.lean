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

public import Papers.arxiv_2410_14736.PairSpace
public import PaperLib.Dynamics.NBody.Homothetic
public import PaperLib.Dynamics.Hamiltonian.NBodyConservation.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pair-Space Equations of Motion, Energy, and Angular Momentum Conservation

Formalizes the pair-space equations of motion from Section 1
(`\label{eqmotionq}`–`\label{eqmotionJ}`) and Section 2 of Alon
Drory, *Pair Space in Classical Mechanics II. N-Body Central Configurations* (`arXiv:2410.14736v1`):

- **Newtonian $N$-body solutions and pair-space equivalence**: `IsNewtonianSolutionWithGOn`
  (specializing to `Dynamics.IsNewtonianSolutionOn` at $G = 1$), the algebraic bridge
  `newtonianGrad_sub_eq_pairMotion`, and `isNewtonianSolutionWithGOn_iff_pairMotion` proving
  equivalence between Newton's $N$-body equations and the pair-space equations with constraint
  forces `pairConstraintForce`.
- **Pair energy and conservation**: `pairEnergy` ($e_{ij}$), `totalPairEnergy` ($E_\pi$),
  `totalPairEnergy_eq_standard` relating $E_\pi$ to total mechanical energy minus center-of-mass
  kinetic energy, and `totalPairEnergy_eq_of_isNewtonianSolutionWithGOn`.
- **Pair angular momentum and conservation**: `pairAngularMomentum` ($\bm{L}_{ij}$),
  `totalPairAngularMomentum`, `totalPairAngularMomentum_eq_standard`,
  `totalPairAngularMomentum_eq_of_barycenter_eq_zero`, and conservation
  `totalPairAngularMomentum_eq_of_isNewtonianSolutionWithGOn`.

## Source correspondence

From `main.tex` (`arXiv:2410.14736v1`):
- Sec. 1: `\label{eqmotionq}`–`\label{eqmotionJ}`
  (`newtonianGrad_sub_eq_pairMotion`, `isNewtonianSolutionWithGOn_iff_pairMotion`).
- Sec. 2: `\label{energy}` (`pairEnergy`, `totalPairEnergy`,
  `totalPairEnergy_eq_standard`, `totalPairEnergy_eq_of_isNewtonianSolutionWithGOn`), pair angular
  momentum (`pairAngularMomentum`, `totalPairAngularMomentum`,
  `totalPairAngularMomentum_eq_standard`, `totalPairAngularMomentum_eq_of_barycenter_eq_zero`,
  `totalPairAngularMomentum_eq_of_isNewtonianSolutionWithGOn`).
-/

public section

namespace Papers.arxiv_2410_14736

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Newtonian solutions with gravitational constant G and pair-space equivalence -/

section NewtonianSolutions

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory `r : ℝ → Fin N → E` solves the Newtonian $N$-body equations with gravitational
constant `G` on `I ⊆ ℝ` if at every `t ∈ I`, `r t` is collision-free and
`r''(t)_k = G • newtonianGrad m (r t) k`. -/
def IsNewtonianSolutionWithGOn (G : ℝ) (m : Fin N → ℝ) (r : ℝ → Fin N → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Dynamics.IsCollisionFree (r t) ∧
    ∀ k, DifferentiableAt ℝ (fun s ↦ r s k) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s) (G • Dynamics.newtonianGrad m (r t) k) t

lemma isNewtonianSolutionWithGOn_def (G : ℝ) (m : Fin N → ℝ) (r : ℝ → Fin N → E) (I : Set ℝ) :
    IsNewtonianSolutionWithGOn G m r I =
      (∀ t ∈ I, Dynamics.IsCollisionFree (r t) ∧
        ∀ k, DifferentiableAt ℝ (fun s ↦ r s k) t ∧
          HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s)
            (G • Dynamics.newtonianGrad m (r t) k) t) := by rfl

@[simp, grind =]
lemma isNewtonianSolutionWithGOn_iff {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E} {I : Set ℝ} :
    IsNewtonianSolutionWithGOn G m r I ↔
      ∀ t ∈ I, Dynamics.IsCollisionFree (r t) ∧
        ∀ k, DifferentiableAt ℝ (fun s ↦ r s k) t ∧
          HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s)
            (G • Dynamics.newtonianGrad m (r t) k) t := by rfl

/-- At `G = 1`, `IsNewtonianSolutionWithGOn 1 m r I` coincides with
`Dynamics.IsNewtonianSolutionOn m r I`. -/
theorem isNewtonianSolutionWithGOn_one_iff {m : Fin N → ℝ} {r : ℝ → Fin N → E} {I : Set ℝ} :
    IsNewtonianSolutionWithGOn 1 m r I ↔ Dynamics.IsNewtonianSolutionOn m r I := by
  simp [isNewtonianSolutionWithGOn_iff, Dynamics.isNewtonianSolutionOn_iff]

lemma IsNewtonianSolutionWithGOn.isCollisionFree {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E}
    {I : Set ℝ} (hr : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) :
    Dynamics.IsCollisionFree (r t) :=
  (hr t ht).1

lemma IsNewtonianSolutionWithGOn.differentiableAt {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E}
    {I : Set ℝ} (hr : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) (k : Fin N) :
    DifferentiableAt ℝ (fun s ↦ r s k) t :=
  ((hr t ht).2 k).1

lemma IsNewtonianSolutionWithGOn.hasDerivAt_deriv {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E}
    {I : Set ℝ} (hr : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) (k : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s) (G • Dynamics.newtonianGrad m (r t) k) t :=
  ((hr t ht).2 k).2

lemma IsNewtonianSolutionWithGOn.mono {G : ℝ} {m : Fin N → ℝ} {r : ℝ → Fin N → E}
    {I J : Set ℝ} (hr : IsNewtonianSolutionWithGOn G m r I) (hJI : J ⊆ I) :
    IsNewtonianSolutionWithGOn G m r J :=
  fun t ht ↦ hr t (hJI ht)

/-- Acceleration algebraic identity linking Newton's equations to the pair-space equations of motion
Eq. (`\ref{eqmotionq}`) and Eq. (`\ref{eqmotionJ}`). -/
theorem newtonianGrad_sub_eq_pairMotion (G : ℝ) {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) (r : Fin N → E) (i j : Fin N) :
    G • (Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j) =
      -((G * Dynamics.totalMass m / ‖pairPos r i j‖ ^ 3) • pairPos r i j) +
        (pairMass m i j)⁻¹ • pairConstraintForce G m r i j := by
  by_cases hij : i = j
  · subst hij
    have h2 : (2 : ℝ) • pairConstraintForce G m r i i = 0 := by
      rw [two_smul]
      nth_rw 2 [pairConstraintForce_swap G m r i i]
      exact add_neg_cancel _
    have hJ : pairConstraintForce G m r i i = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    simp [hJ]
  · rw [inv_pairMass_smul_pairConstraintForce G hm hM]
    have hgi : Dynamics.newtonianGrad m r i =
        (m j / ‖pairPos r i j‖ ^ 3) • (r j - r i) +
          ∑ k ∈ (Finset.univ.erase i).erase j, (m k / ‖pairPos r i k‖ ^ 3) • (r k - r i) := by
      rw [Dynamics.newtonianGrad_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      simp only [pairPos_apply]
    have hgj : Dynamics.newtonianGrad m r j =
        (m i / ‖pairPos r j i‖ ^ 3) • (r i - r j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, (m k / ‖pairPos r j k‖ ^ 3) • (r k - r j) := by
      rw [Dynamics.newtonianGrad_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
        Finset.erase_right_comm]
      simp only [pairPos_apply]
    rw [hgi, hgj,
      show r j - r i = -pairPos r i j from by rw [pairPos_apply, neg_sub],
      show r i - r j = pairPos r i j from (pairPos_apply r i j).symm, pairPos_swap r i j,
      norm_neg, smul_neg, ← neg_smul]
    have hFsum : (∑ k ∈ (Finset.univ.erase i).erase j,
        (m k / Dynamics.totalMass m) •
          pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k) =
        (G * (Dynamics.totalMass m - m i - m j) / ‖pairPos r i j‖ ^ 3) • pairPos r i j +
          G • ∑ k ∈ (Finset.univ.erase i).erase j,
            ((m k / ‖pairPos r j k‖ ^ 3) • (r j - r k) +
              (m k / ‖pairPos r k i‖ ^ 3) • (r k - r i)) := by
      have hterm : ∀ k ∈ (Finset.univ.erase i).erase j,
          (m k / Dynamics.totalMass m) •
            pairNewtonianForceTriple G (Dynamics.totalMass m) (pairPos r) i j k =
            (G * m k / ‖pairPos r i j‖ ^ 3) • pairPos r i j +
              G • ((m k / ‖pairPos r j k‖ ^ 3) • pairPos r j k +
                (m k / ‖pairPos r k i‖ ^ 3) • pairPos r k i) := by
        intro k _
        have hkm : m k / Dynamics.totalMass m * (G * Dynamics.totalMass m) = G * m k := by
          field_simp [hM]
        rw [pairNewtonianForceTriple_apply, smul_smul, hkm, smul_add, smul_add, add_assoc,
          smul_smul, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1 <;> [congr 1; congr 1] <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
      have hmsum : ∑ k ∈ (Finset.univ.erase i).erase j, G * m k / ‖pairPos r i j‖ ^ 3 =
          G * (Dynamics.totalMass m - m i - m j) / ‖pairPos r i j‖ ^ 3 := by
        have hm_all : m i + m j + ∑ k ∈ (Finset.univ.erase i).erase j, m k =
            Dynamics.totalMass m := by
          rw [Dynamics.totalMass_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            Finset.erase_right_comm]
          ring
        have hmk : ∑ k ∈ (Finset.univ.erase i).erase j, m k = Dynamics.totalMass m - m i - m j := by
          linarith
        calc ∑ k ∈ (Finset.univ.erase i).erase j, G * m k / ‖pairPos r i j‖ ^ 3
            = (G / ‖pairPos r i j‖ ^ 3) * ∑ k ∈ (Finset.univ.erase i).erase j, m k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
          _ = G * (Dynamics.totalMass m - m i - m j) / ‖pairPos r i j‖ ^ 3 := by
              rw [hmk]; ring
      rw [hmsum]
      simp only [pairPos_apply]
    rw [hFsum]
    have hdiff_sum : (∑ k ∈ (Finset.univ.erase i).erase j,
          (m k / ‖pairPos r i k‖ ^ 3) • (r k - r i) -
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (m k / ‖pairPos r j k‖ ^ 3) • (r k - r j)) =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          ((m k / ‖pairPos r j k‖ ^ 3) • (r j - r k) +
            (m k / ‖pairPos r k i‖ ^ 3) • (r k - r i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hn : ‖pairPos r k i‖ = ‖pairPos r i k‖ := by
        rw [pairPos_swap, norm_neg]
      rw [hn, ← neg_sub (r j) (r k), smul_neg, sub_neg_eq_add, add_comm]
    rw [add_sub_add_comm, hdiff_sum, smul_add, ← add_assoc]
    congr 1
    simp only [smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1
    ring

/-- **Equivalence with pair-space equations of motion**: for positive total mass and nonzero
masses on an open interval $I$, `r` satisfies the Newtonian $N$-body equations iff the barycenter
has zero acceleration, the configuration is collision-free, each $r_k$ is differentiable, and each
pair position `pairPos (r t) i j` satisfies Eq. (`\ref{eqmotionq}`). -/
theorem isNewtonianSolutionWithGOn_iff_pairMotion {G : ℝ} {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I) :
    IsNewtonianSolutionWithGOn G m r I ↔
      ∀ t ∈ I, Dynamics.IsCollisionFree (r t) ∧
        (∀ k, DifferentiableAt ℝ (fun s ↦ r s k) t) ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ Dynamics.barycenter m (r u)) s) 0 t ∧
        ∀ i j : Fin N,
          HasDerivAt (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s)
            (-((G * Dynamics.totalMass m / ‖pairPos (r t) i j‖ ^ 3) • pairPos (r t) i j) +
              (pairMass m i j)⁻¹ • pairConstraintForce G m (r t) i j) t := by
  constructor
  · intro hr t ht
    have hdiff : ∀ k, DifferentiableAt ℝ (fun s ↦ r s k) t := fun k ↦ hr.differentiableAt ht k
    have hd1 : ∀ s ∈ I, ∀ k, HasDerivAt (fun u ↦ r u k) (deriv (fun u ↦ r u k) s) s :=
      fun s hs k ↦ (hr.differentiableAt hs k).hasDerivAt
    have hbary_ev : (fun s ↦ deriv (fun u ↦ Dynamics.barycenter m (r u)) s) =ᶠ[nhds t]
        fun s ↦ Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hsum : HasDerivAt (fun u ↦ ∑ k, m k • r u k)
          (∑ k, m k • deriv (fun u ↦ r u k) s) s :=
        HasDerivAt.fun_sum fun k _ ↦ (hd1 s hs k).const_smul (m k)
      have hb : HasDerivAt (fun u ↦ Dynamics.barycenter m (r u))
          ((Dynamics.totalMass m)⁻¹ • ∑ k, m k • deriv (fun u ↦ r u k) s) s := by
        refine (hsum.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
          (.of_forall fun u ↦ ?_)
        simp [Dynamics.barycenter_def]
      exact hb.deriv.trans (Dynamics.barycenter_def m _).symm
    have hbary0 : HasDerivAt (fun s ↦ Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s))
        0 t := by
      have hsum : HasDerivAt (fun s ↦ ∑ k, m k • deriv (fun u ↦ r u k) s)
          (∑ k, m k • (G • Dynamics.newtonianGrad m (r t) k)) t :=
        HasDerivAt.fun_sum fun k _ ↦ (hr.hasDerivAt_deriv ht k).const_smul (m k)
      have hb : HasDerivAt (fun s ↦ Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s))
          ((Dynamics.totalMass m)⁻¹ • ∑ k, m k • (G • Dynamics.newtonianGrad m (r t) k)) t := by
        refine (hsum.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)
        simp [Dynamics.barycenter_def]
      refine hb.congr_deriv ?_
      have hgs : (∑ k, m k • G • Dynamics.newtonianGrad m (r t) k) = 0 := by
        simp_rw [smul_comm (m _) G, ← Finset.smul_sum, Dynamics.sum_smul_newtonianGrad, smul_zero]
      rw [hgs, smul_zero]
    refine ⟨hr.isCollisionFree ht, hdiff, hbary0.congr_of_eventuallyEq hbary_ev, fun i j ↦ ?_⟩
    have hpair_ev : (fun s ↦ deriv (fun u ↦ pairPos (r u) i j) s) =ᶠ[nhds t]
        fun s ↦ deriv (fun u ↦ r u i) s - deriv (fun u ↦ r u j) s := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hp : HasDerivAt (fun u ↦ pairPos (r u) i j)
          (deriv (fun u ↦ r u i) s - deriv (fun u ↦ r u j) s) s := by
        refine ((hd1 s hs i).sub (hd1 s hs j)).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
        simp [pairPos_apply]
      exact hp.deriv
    have hsub := (hr.hasDerivAt_deriv ht i).sub (hr.hasDerivAt_deriv ht j)
    rw [← smul_sub, newtonianGrad_sub_eq_pairMotion G hm hM (r t) i j] at hsub
    exact hsub.congr_of_eventuallyEq hpair_ev
  · intro hr t ht
    obtain ⟨hcf, hdiff, hbary, hpair⟩ := hr t ht
    refine ⟨hcf, fun k ↦ ⟨hdiff k, ?_⟩⟩
    have hsum_deriv2 : HasDerivAt
        (fun s ↦ ∑ j, m j • deriv (fun u ↦ pairPos (r u) k j) s)
        (∑ j, m j • (-((G * Dynamics.totalMass m / ‖pairPos (r t) k j‖ ^ 3) •
            pairPos (r t) k j) + (pairMass m k j)⁻¹ • pairConstraintForce G m (r t) k j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hpair k j).const_smul (m j)
    have hgrad_sum :
        (Dynamics.totalMass m)⁻¹ •
          (∑ j, m j • (-((G * Dynamics.totalMass m / ‖pairPos (r t) k j‖ ^ 3) •
              pairPos (r t) k j) + (pairMass m k j)⁻¹ • pairConstraintForce G m (r t) k j)) =
          G • Dynamics.newtonianGrad m (r t) k := by
      have hre : (∑ j, m j • (-((G * Dynamics.totalMass m / ‖pairPos (r t) k j‖ ^ 3) •
            pairPos (r t) k j) + (pairMass m k j)⁻¹ • pairConstraintForce G m (r t) k j)) =
          ∑ j, m j • (G • (Dynamics.newtonianGrad m (r t) k -
            Dynamics.newtonianGrad m (r t) j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [newtonianGrad_sub_eq_pairMotion G hm hM (r t) k j]
      rw [hre]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        ← Dynamics.totalMass_def, smul_comm (m _) G]
      have h0 : (∑ j, G • m j • Dynamics.newtonianGrad m (r t) j) = 0 := by
        rw [← Finset.smul_sum, Dynamics.sum_smul_newtonianGrad, smul_zero]
      rw [h0, sub_zero, inv_smul_smul₀ hM]
    have hcomb := (hsum_deriv2.const_smul (Dynamics.totalMass m)⁻¹).add hbary
    rw [hgrad_sum, add_zero] at hcomb
    have hev : (fun s ↦ (Dynamics.totalMass m)⁻¹ •
          ∑ j, m j • deriv (fun u ↦ pairPos (r u) k j) s +
          deriv (fun u ↦ Dynamics.barycenter m (r u)) s) =ᶠ[nhds t]
        fun s ↦ deriv (fun u ↦ r u k) s := by
      filter_upwards [hI.mem_nhds ht] with s hs
      obtain ⟨_, hdiff_s, _, _⟩ := hr s hs
      have hd_bary : HasDerivAt (fun u ↦ Dynamics.barycenter m (r u))
          (Dynamics.barycenter m (fun i ↦ deriv (fun u ↦ r u i) s)) s := by
        have h1 : HasDerivAt (fun u ↦ ∑ i, m i • r u i)
            (∑ i, m i • deriv (fun u ↦ r u i) s) s :=
          HasDerivAt.fun_sum fun i _ ↦ (hdiff_s i).hasDerivAt.const_smul (m i)
        have hb : HasDerivAt (fun u ↦ Dynamics.barycenter m (r u))
            ((Dynamics.totalMass m)⁻¹ • ∑ i, m i • deriv (fun u ↦ r u i) s) s := by
          refine (h1.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
            (.of_forall fun u ↦ ?_)
          simp [Dynamics.barycenter_def]
        simpa [Dynamics.barycenter_def] using hb
      have hd_pair : ∀ j, deriv (fun u ↦ pairPos (r u) k j) s =
          deriv (fun u ↦ r u k) s - deriv (fun u ↦ r u j) s := fun j ↦ by
        have hp : HasDerivAt (fun u ↦ pairPos (r u) k j)
            (deriv (fun u ↦ r u k) s - deriv (fun u ↦ r u j) s) s := by
          refine ((hdiff_s k).hasDerivAt.sub (hdiff_s j).hasDerivAt).congr_of_eventuallyEq
            (.of_forall fun u ↦ ?_)
          simp [pairPos_apply]
        exact hp.deriv
      simp_rw [hd_pair, hd_bary.deriv, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        ← Dynamics.totalMass_def, smul_sub, inv_smul_smul₀ hM, Dynamics.barycenter_def]
      abel
    exact hcomb.congr_of_eventuallyEq hev.symm

end NewtonianSolutions

/-! ### Pair energy and pair angular momentum (Section 2) -/

section EnergyAndAngularMomentum

variable {N : ℕ}

section PairEnergy

variable {E : Type*} [NormedAddCommGroup E]

/-- Pair energy $e_{ij} = \frac{1}{2} \mu_{ij} \|\dot{\bm{q}}_{ij}\|^2 -
\frac{G M \mu_{ij}}{q_{ij}}$ of Eq. (`\ref{energy}`). -/
noncomputable def pairEnergy (G : ℝ) (m : Fin N → ℝ) (r v : Fin N → E) (i j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * pairMass m i j * ‖pairPos v i j‖ ^ 2 -
    G * Dynamics.totalMass m * pairMass m i j / ‖pairPos r i j‖

lemma pairEnergy_def (G : ℝ) (m : Fin N → ℝ) (r v : Fin N → E) (i j : Fin N) :
    pairEnergy G m r v i j =
      (1 / 2 : ℝ) * pairMass m i j * ‖pairPos v i j‖ ^ 2 -
        G * Dynamics.totalMass m * pairMass m i j / ‖pairPos r i j‖ := by rfl

/-- Total pair energy $E_\pi = \sum_{[i,j]} e_{ij}$. -/
noncomputable def totalPairEnergy (G : ℝ) (m : Fin N → ℝ) (r v : Fin N → E) : ℝ :=
  ∑ p ∈ orderedPairs N, pairEnergy G m r v p.1 p.2

lemma totalPairEnergy_def (G : ℝ) (m : Fin N → ℝ) (r v : Fin N → E) :
    totalPairEnergy G m r v = ∑ p ∈ orderedPairs N, pairEnergy G m r v p.1 p.2 := by rfl

end PairEnergy

section PairEnergyInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Total pair energy equals total mechanical energy minus the center-of-mass kinetic energy
$\frac{1}{2} M \|\dot{\bm{R}}\|^2$. -/
theorem totalPairEnergy_eq_standard (G : ℝ) {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r v : Fin N → E) :
    totalPairEnergy G m r v =
      (1 / 2 : ℝ) * Dynamics.massNormSq m v - G * Dynamics.newtonianPotential m r -
        (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Dynamics.barycenter m v‖ ^ 2 := by
  rw [totalPairEnergy_def]
  simp only [pairEnergy_def, Finset.sum_sub_distrib]
  have hkin : (∑ p ∈ orderedPairs N, (1 / 2 : ℝ) * pairMass m p.1 p.2 * ‖pairPos v p.1 p.2‖ ^ 2) =
      (1 / 2 : ℝ) * Dynamics.massNormSq m v -
        (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Dynamics.barycenter m v‖ ^ 2 := by
    have hke := pairKineticEnergy_eq_standard hm v
    rw [pairKineticEnergy_def] at hke
    have htri : (∑ t ∈ orderedTriples N,
        (1 / 2 : ℝ) * tripleMass m t.1 t.2.1 t.2.2 *
          ‖pairPos v t.1 t.2.1 + pairPos v t.2.1 t.2.2 + pairPos v t.2.2 t.1‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [pairPos_triangle, norm_zero, sq, mul_zero, mul_zero]
    rw [htri, sub_zero] at hke
    linarith
  have hpot : (∑ p ∈ orderedPairs N,
        G * Dynamics.totalMass m * pairMass m p.1 p.2 / ‖pairPos r p.1 p.2‖) =
      G * Dynamics.newtonianPotential m r := by
    rw [Dynamics.newtonianPotential_def, Finset.mul_sum, orderedPairs_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pairMass_apply, pairPos_apply]
    field_simp [hm]
  rw [hkin, hpot]
  ring

private lemma eq_of_hasDerivAt_zero_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ τ ∈ I, HasDerivAt f 0 τ)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f t = f s := by
  have hle_eq : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ I := hI.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf τ (hsub hτ)).hasDerivWithinAt)
      (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total s t with hst | hts
  · exact hle_eq hs ht hst
  · exact (hle_eq ht hs hts).symm

/-- Conservation of total pair energy $E_\pi$ along any Newtonian $N$-body solution on an
order-connected set $I \subseteq \mathbb{R}$. -/
theorem totalPairEnergy_eq_of_isNewtonianSolutionWithGOn
    {G : ℝ} {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → E} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    totalPairEnergy G m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) =
      totalPairEnergy G m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) := by
  have hderiv : ∀ τ ∈ I, HasDerivAt
      (fun s ↦ totalPairEnergy G m (r s) (fun k ↦ deriv (fun u ↦ r u k) s)) 0 τ := by
    intro τ hτ
    have hev : (fun s ↦ totalPairEnergy G m (r s) (fun k ↦ deriv (fun u ↦ r u k) s)) =
        fun s ↦ (1 / 2 : ℝ) * Dynamics.massNormSq m (fun k ↦ deriv (fun u ↦ r u k) s) -
          G * Dynamics.newtonianPotential m (r s) -
          (1 / 2 : ℝ) * Dynamics.totalMass m *
            ‖Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s)‖ ^ 2 :=
      funext fun s ↦ totalPairEnergy_eq_standard G hm (r s) _
    rw [hev]
    set v : ℝ → Fin N → E := fun s k ↦ deriv (fun u ↦ r u k) s
    have hdv : HasDerivAt v (G • Dynamics.newtonianGrad m (r τ)) τ :=
      hasDerivAt_pi.mpr fun k ↦ hsol.hasDerivAt_deriv hτ k
    have hdr : HasDerivAt r (v τ) τ :=
      hasDerivAt_pi.mpr fun k ↦ (hsol.differentiableAt hτ k).hasDerivAt
    have hke' := (Dynamics.hasDerivAt_massNormSq m hdv).const_mul (1 / 2 : ℝ)
    have hU :=
      (Dynamics.hasDerivAt_newtonianPotential_comp m (hsol.isCollisionFree hτ) hdr).const_mul G
    have hP : HasDerivAt (fun s ↦ Dynamics.barycenter m (v s)) 0 τ := by
      have hsum : HasDerivAt (fun s ↦ ∑ k, m k • v s k)
          (∑ k, m k • (G • Dynamics.newtonianGrad m (r τ) k)) τ :=
        HasDerivAt.fun_sum fun k _ ↦ (hsol.hasDerivAt_deriv hτ k).const_smul (m k)
      have hb : HasDerivAt (fun s ↦ Dynamics.barycenter m (v s))
          ((Dynamics.totalMass m)⁻¹ • ∑ k, m k • (G • Dynamics.newtonianGrad m (r τ) k)) τ := by
        refine (hsum.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)
        simp [Dynamics.barycenter_def]
      refine hb.congr_deriv ?_
      have h0 : (∑ k, m k • G • Dynamics.newtonianGrad m (r τ) k) = 0 := by
        simp_rw [smul_comm (m _) G, ← Finset.smul_sum, Dynamics.sum_smul_newtonianGrad, smul_zero]
      rw [h0, smul_zero]
    have hcm : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Dynamics.totalMass m *
        ‖Dynamics.barycenter m (v s)‖ ^ 2) 0 τ := by
      refine ((hP.norm_sq).const_mul ((1 / 2 : ℝ) * Dynamics.totalMass m)).congr_deriv ?_
      simp only [inner_zero_right, mul_zero]
    have htot := (hke'.sub hU).sub hcm
    refine htot.congr_deriv ?_
    rw [Dynamics.massInner_smul_right, Dynamics.massInner_comm m (v τ)]
    ring
  exact eq_of_hasDerivAt_zero_on hI hderiv ht₀ ht

end PairEnergyInner

section PairAngularMomentum

/-- Pair angular momentum $\bm{L}_{ij} = \bm{q}_{ij} \times \mu_{ij} \dot{\bm{q}}_{ij}$. -/
noncomputable def pairAngularMomentum (m : Fin N → ℝ) (r v : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  pairMass m i j • (pairPos r i j).cross (pairPos v i j)

lemma pairAngularMomentum_def (m : Fin N → ℝ) (r v : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) :
    pairAngularMomentum m r v i j = pairMass m i j • (pairPos r i j).cross (pairPos v i j) := by
  rfl

@[simp, grind =]
lemma pairAngularMomentum_apply (m : Fin N → ℝ) (r v : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) :
    pairAngularMomentum m r v i j = pairMass m i j • (pairPos r i j).cross (pairPos v i j) := by
  rfl

lemma pairAngularMomentum_symm (m : Fin N → ℝ) (r v : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) :
    pairAngularMomentum m r v j i = pairAngularMomentum m r v i j := by
  rw [pairAngularMomentum_apply, pairAngularMomentum_apply, pairMass_symm, pairPos_swap r i j,
    pairPos_swap v i j, ← neg_one_smul ℝ (pairPos r i j), ← neg_one_smul ℝ (pairPos v i j),
    EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, smul_smul]
  norm_num

/-- Total pair angular momentum $\sum_{[i,j]} \bm{L}_{ij}$. -/
noncomputable def totalPairAngularMomentum (m : Fin N → ℝ)
    (r v : Fin N → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ p ∈ orderedPairs N, pairAngularMomentum m r v p.1 p.2

lemma totalPairAngularMomentum_def (m : Fin N → ℝ) (r v : Fin N → EuclideanSpace ℝ (Fin 3)) :
    totalPairAngularMomentum m r v =
      ∑ p ∈ orderedPairs N, pairAngularMomentum m r v p.1 p.2 := by rfl

/-- Total pair angular momentum equals standard angular momentum minus the center-of-mass term
$M (\bm{R} \times \dot{\bm{R}})$. -/
theorem totalPairAngularMomentum_eq_standard {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    (r v : Fin N → EuclideanSpace ℝ (Fin 3)) :
    totalPairAngularMomentum m r v =
      (∑ p : Fin N, m p • (r p).cross (v p)) -
        Dynamics.totalMass m • (Dynamics.barycenter m r).cross (Dynamics.barycenter m v) := by
  let F : Fin N → Fin N → EuclideanSpace ℝ (Fin 3) :=
    fun i j ↦ pairMass m i j • (pairPos r i j).cross (pairPos v i j)
  have hFsym : ∀ i j, F j i = F i j := pairAngularMomentum_symm m r v
  have hFdiag : ∀ i, F i i = 0 := fun i ↦ by simp [F]
  have hdouble : (2 : ℝ) • totalPairAngularMomentum m r v = ∑ i, ∑ j, F i j := by
    rw [totalPairAngularMomentum_def, two_smul]
    change (∑ p ∈ orderedPairs N, F p.1 p.2) + ∑ p ∈ orderedPairs N, F p.1 p.2 = ∑ i, ∑ j, F i j
    have hlt : ∑ p ∈ orderedPairs N, F p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2 := by
      rw [orderedPairs_def]
    have hgt : ∑ p ∈ orderedPairs N, F p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), F p.1 p.2 := by
      rw [orderedPairs_def, Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N))
        (fun p : Fin N × Fin N ↦ if p.1 < p.2 then F p.1 p.2 else 0)
        (fun p : Fin N × Fin N ↦ if p.2 < p.1 then F p.1 p.2 else 0)
        (fun p ↦ by simp [hFsym])
    nth_rw 1 [hlt]
    nth_rw 1 [hgt]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    have htrich : (∑ p : Fin N × Fin N,
        ((if p.1 < p.2 then F p.1 p.2 else 0) + (if p.2 < p.1 then F p.1 p.2 else 0))) =
        ∑ p : Fin N × Fin N, F p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
      · simp [h1, lt_asymm h1]
      · simp [h1, hFdiag]
      · simp [h1, lt_asymm h1]
    rw [htrich, Fintype.sum_prod_type]
  have hsum_expand : ∑ i : Fin N, ∑ j : Fin N, F i j =
      (2 : ℝ) • ((∑ p : Fin N, m p • (r p).cross (v p)) -
        Dynamics.totalMass m • (Dynamics.barycenter m r).cross (Dynamics.barycenter m v)) := by
    have hcross_expand : ∀ i j : Fin N,
        F i j = (m i * m j / Dynamics.totalMass m) •
          ((r i).cross (v i) - (r i).cross (v j) - (r j).cross (v i) + (r j).cross (v j)) := by
      intro i j
      simp only [F, pairMass_apply, pairPos_apply, sub_eq_add_neg,
        EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_right]
      congr 1
      have hneg1 : ∀ a b : EuclideanSpace ℝ (Fin 3), (-a).cross b = -a.cross b := fun a b ↦ by
        rw [← neg_one_smul ℝ a, EuclideanSpace.cross_smul_left, neg_one_smul]
      have hneg2 : ∀ a b : EuclideanSpace ℝ (Fin 3), a.cross (-b) = -a.cross b := fun a b ↦ by
        rw [← neg_one_smul ℝ b, EuclideanSpace.cross_smul_right, neg_one_smul]
      have hneg3 : ∀ a b : EuclideanSpace ℝ (Fin 3), (-a).cross (-b) = a.cross b := fun a b ↦ by
        rw [hneg1, hneg2, neg_neg]
      rw [hneg1, hneg2, hneg3]
      abel
    simp_rw [hcross_expand]
    have hsplit : ∀ i j : Fin N,
        (m i * m j / Dynamics.totalMass m) •
          ((r i).cross (v i) - (r i).cross (v j) - (r j).cross (v i) + (r j).cross (v j)) =
          ((m i * m j / Dynamics.totalMass m) • (r i).cross (v i) +
            (m i * m j / Dynamics.totalMass m) • (r j).cross (v j)) -
          ((m i * m j / Dynamics.totalMass m) • (r i).cross (v j) +
            (m i * m j / Dynamics.totalMass m) • (r j).cross (v i)) := fun i j ↦ by
      simp only [smul_add, smul_sub]
      abel
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, ∑ j : Fin N, (m i * m j / Dynamics.totalMass m) • (r i).cross (v i)) =
        ∑ p : Fin N, m p • (r p).cross (v p) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Dynamics.totalMass_def]
      field_simp [hm]
    have h2 : (∑ i : Fin N, ∑ j : Fin N, (m i * m j / Dynamics.totalMass m) • (r j).cross (v j)) =
        ∑ p : Fin N, m p • (r p).cross (v p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [div_eq_mul_inv, mul_right_comm (m _) (m j), ← Finset.sum_mul]
      rw [← Dynamics.totalMass_def]
      field_simp [hm]
    have h3 : (∑ i : Fin N, ∑ j : Fin N, (m i * m j / Dynamics.totalMass m) • (r i).cross (v j)) =
        Dynamics.totalMass m • (Dynamics.barycenter m r).cross (Dynamics.barycenter m v) := by
      rw [Dynamics.barycenter_def, Dynamics.barycenter_def, EuclideanSpace.cross_smul_left,
        EuclideanSpace.cross_smul_right, smul_smul, smul_smul]
      have hcr : (∑ i : Fin N, m i • r i).cross (∑ j : Fin N, m j • v j) =
          ∑ i : Fin N, ∑ j : Fin N, (m i * m j) • (r i).cross (v j) := by
        have hsum_l : ∀ x y : Fin N → EuclideanSpace ℝ (Fin 3),
            (∑ i, x i).cross (∑ j, y j) = ∑ i, ∑ j, (x i).cross (y j) := fun x y ↦ by
          have hadd : ∀ s : Finset (Fin N), (∑ i ∈ s, x i).cross (∑ j, y j) =
              ∑ i ∈ s, (x i).cross (∑ j, y j) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp [← crossCLM_apply]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, EuclideanSpace.cross_add_left, ih]
          have hadd_r : ∀ a : EuclideanSpace ℝ (Fin 3), ∀ s : Finset (Fin N),
              a.cross (∑ j ∈ s, y j) = ∑ j ∈ s, a.cross (y j) := fun a s ↦ by
            induction s using Finset.induction_on with
            | empty => simp [← crossCLM_apply]
            | @insert b s hb ih =>
              rw [Finset.sum_insert hb, Finset.sum_insert hb, EuclideanSpace.cross_add_right, ih]
          rw [hadd]
          exact Finset.sum_congr rfl fun i _ ↦ hadd_r (x i) Finset.univ
        rw [hsum_l]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right, smul_smul]
      rw [hcr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      field_simp [hm]
    have h4 : (∑ i : Fin N, ∑ j : Fin N, (m i * m j / Dynamics.totalMass m) • (r j).cross (v i)) =
        Dynamics.totalMass m • (Dynamics.barycenter m r).cross (Dynamics.barycenter m v) := by
      rw [Finset.sum_comm]
      simpa only [mul_comm (m _) (m _)] using h3
    rw [h1, h2, h3, h4, two_smul]
    abel
  exact (smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)) (hdouble.trans hsum_expand)

/-- In barycentric coordinates (`Dynamics.barycenter m r = 0`), total pair angular momentum equals
$\sum_p \bm{r}_p \times m_p \dot{\bm{r}}_p$ (Eq. of Sec. 2). -/
theorem totalPairAngularMomentum_eq_of_barycenter_eq_zero {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {r : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hb : Dynamics.barycenter m r = 0) (v : Fin N → EuclideanSpace ℝ (Fin 3)) :
    totalPairAngularMomentum m r v = ∑ p : Fin N, m p • (r p).cross (v p) := by
  rw [totalPairAngularMomentum_eq_standard hm, hb, ← crossCLM_apply, map_zero,
    zero_apply, smul_zero, sub_zero]

/-- Conservation of total pair angular momentum along any Newtonian $N$-body solution on an
order-connected interval $I \subseteq \mathbb{R}$. -/
theorem totalPairAngularMomentum_eq_of_isNewtonianSolutionWithGOn {G : ℝ} {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    totalPairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) =
      totalPairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) := by
  have hderiv : ∀ τ ∈ I, HasDerivAt
      (fun s ↦ totalPairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s)) 0 τ := by
    intro τ hτ
    have hev : (fun s ↦ totalPairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s)) =
        fun s ↦ (∑ p : Fin N, m p • (r s p).cross (deriv (fun u ↦ r u p) s)) -
          Dynamics.totalMass m •
            (Dynamics.barycenter m (r s)).cross
              (Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s)) :=
      funext fun s ↦ totalPairAngularMomentum_eq_standard hm (r s) _
    rw [hev]
    have hL : HasDerivAt (fun s ↦ ∑ p : Fin N, m p • (r s p).cross (deriv (fun u ↦ r u p) s))
        0 τ := by
      have hterm : ∀ p : Fin N,
          HasDerivAt (fun s ↦ m p • (r s p).cross (deriv (fun u ↦ r u p) s))
            (m p • (r τ p).cross (G • Dynamics.newtonianGrad m (r τ) p)) τ := fun p ↦ by
        have hcr := hasDerivAt_cross ((hsol.differentiableAt hτ p).hasDerivAt)
          (hsol.hasDerivAt_deriv hτ p)
        rw [EuclideanSpace.cross_self, zero_add] at hcr
        exact hcr.const_smul (m p)
      have hsum : HasDerivAt
          (fun s ↦ ∑ p : Fin N, m p • (r s p).cross (deriv (fun u ↦ r u p) s))
          (∑ p : Fin N, m p • (r τ p).cross (G • Dynamics.newtonianGrad m (r τ) p)) τ :=
        HasDerivAt.fun_sum fun p _ ↦ hterm p
      refine hsum.congr_deriv ?_
      have h0 : ∑ p : Fin N, m p • (r τ p).cross (G • Dynamics.newtonianGrad m (r τ) p) =
          G • ∑ p : Fin N, m p • crossCLM (r τ p) (Dynamics.newtonianGrad m (r τ) p) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [EuclideanSpace.cross_smul_right, smul_smul, smul_smul, mul_comm, crossCLM_apply]
      rw [h0, PaperLib.Dynamics.sum_smul_bilin_newtonianGrad crossCLM crossCLM_self, smul_zero]
    have hR : HasDerivAt (fun s ↦ Dynamics.barycenter m (r s))
        (Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) τ)) τ := by
      have hsum : HasDerivAt (fun s ↦ ∑ k, m k • r s k)
          (∑ k, m k • deriv (fun u ↦ r u k) τ) τ :=
        HasDerivAt.fun_sum fun k _ ↦ (hsol.differentiableAt hτ k).hasDerivAt.const_smul (m k)
      have hb : HasDerivAt (fun s ↦ Dynamics.barycenter m (r s))
          ((Dynamics.totalMass m)⁻¹ • ∑ k, m k • deriv (fun u ↦ r u k) τ) τ := by
        refine (hsum.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)
        simp [Dynamics.barycenter_def]
      simpa [Dynamics.barycenter_def] using hb
    have hV : HasDerivAt (fun s ↦ Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s)) 0 τ := by
      have hsum : HasDerivAt (fun s ↦ ∑ k, m k • deriv (fun u ↦ r u k) s)
          (∑ k, m k • (G • Dynamics.newtonianGrad m (r τ) k)) τ :=
        HasDerivAt.fun_sum fun k _ ↦ (hsol.hasDerivAt_deriv hτ k).const_smul (m k)
      have hb : HasDerivAt (fun s ↦ Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s))
          ((Dynamics.totalMass m)⁻¹ • ∑ k, m k • (G • Dynamics.newtonianGrad m (r τ) k)) τ := by
        refine (hsum.const_smul (Dynamics.totalMass m)⁻¹).congr_of_eventuallyEq
          (.of_forall fun s ↦ ?_)
        simp [Dynamics.barycenter_def]
      refine hb.congr_deriv ?_
      have h0 : (∑ k, m k • G • Dynamics.newtonianGrad m (r τ) k) = 0 := by
        simp_rw [smul_comm (m _) G, ← Finset.smul_sum, Dynamics.sum_smul_newtonianGrad, smul_zero]
      rw [h0, smul_zero]
    have hcm : HasDerivAt
        (fun s ↦ Dynamics.totalMass m •
          (Dynamics.barycenter m (r s)).cross
            (Dynamics.barycenter m (fun k ↦ deriv (fun u ↦ r u k) s))) 0 τ := by
      have hraw := (hasDerivAt_cross hR hV).const_smul (Dynamics.totalMass m)
      have hev_cm := hraw.congr_of_eventuallyEq (.of_forall fun s ↦ by rfl)
      refine hev_cm.congr_deriv ?_
      rw [EuclideanSpace.cross_self, zero_add, ← crossCLM_apply, map_zero, smul_zero]
    exact (hL.sub hcm).congr_deriv (sub_zero 0)
  exact eq_of_hasDerivAt_zero_on hI hderiv ht₀ ht

/-- Derivative of `pairAngularMomentum m (r s) (v s) i j` along differentiable curves. -/
theorem hasDerivAt_pairAngularMomentum (m : Fin N → ℝ)
    {r v : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)}
    {q' v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} {i j : Fin N}
    (hq : HasDerivAt (fun s ↦ pairPos (r s) i j) q' t)
    (hv : HasDerivAt (fun s ↦ pairPos (v s) i j) v' t) :
    HasDerivAt (fun s ↦ pairAngularMomentum m (r s) (v s) i j)
      (pairMass m i j •
        (q'.cross (pairPos (v t) i j) + (pairPos (r t) i j).cross v')) t := by
  exact ((hasDerivAt_cross hq hv).const_smul (pairMass m i j)).congr_of_eventuallyEq
    (.of_forall fun s ↦ by simp [pairAngularMomentum_apply])

/-- Bridge between $\bm{q}_{ij} \times \bm{J}_{ij}$ and
$\mu_{ij} \bm{q}_{ij} \times (\ddot{\bm{r}}_i - \ddot{\bm{r}}_j)$. -/
theorem pairPos_cross_pairConstraintForce_eq_accel (G : ℝ) {m : Fin N → ℝ} (hm : ∀ k, m k ≠ 0)
    (hM : Dynamics.totalMass m ≠ 0) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    (pairPos r i j).cross (pairConstraintForce G m r i j) =
      pairMass m i j • (pairPos r i j).cross
        (G • (Dynamics.newtonianGrad m r i - Dynamics.newtonianGrad m r j)) := by
  have hmu : pairMass m i j ≠ 0 := by
    rw [pairMass_apply]
    exact div_ne_zero (mul_ne_zero (hm i) (hm j)) hM
  rw [newtonianGrad_sub_eq_pairMotion G hm hM r i j, EuclideanSpace.cross_add_right, ← neg_smul,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, zero_add,
    EuclideanSpace.cross_smul_right, smul_smul, mul_inv_cancel₀ hmu, one_smul]

/-- Derivative of an individual pair angular momentum along a Newtonian $N$-body solution:
$\frac{d\bm{L}_{ij}}{dt} = \bm{q}_{ij} \times \bm{J}_{ij}$. -/
theorem hasDerivAt_pairAngularMomentum_of_isNewtonianSolutionWithGOn {G : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hsol : IsNewtonianSolutionWithGOn G m r I) {t : ℝ} (ht : t ∈ I) (i j : Fin N) :
    HasDerivAt
      (fun s ↦ pairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s) i j)
      ((pairPos (r t) i j).cross (pairConstraintForce G m (r t) i j)) t := by
  set v : ℝ → Fin N → EuclideanSpace ℝ (Fin 3) := fun s k ↦ deriv (fun u ↦ r u k) s
  have hq : HasDerivAt (fun s ↦ pairPos (r s) i j) (pairPos (v t) i j) t := by
    refine (((hsol.differentiableAt ht i).hasDerivAt.sub
      (hsol.differentiableAt ht j).hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun s ↦ pairPos_apply (r s) i j)).congr_deriv
      (pairPos_apply (v t) i j).symm
  have hv : HasDerivAt (fun s ↦ pairPos (v s) i j)
      (G • (Dynamics.newtonianGrad m (r t) i - Dynamics.newtonianGrad m (r t) j)) t := by
    have hsub := (hsol.hasDerivAt_deriv ht i).sub (hsol.hasDerivAt_deriv ht j)
    rw [← smul_sub] at hsub
    exact hsub.congr_of_eventuallyEq (.of_forall fun s ↦ pairPos_apply (v s) i j)
  have hraw := hasDerivAt_pairAngularMomentum m hq hv
  refine hraw.congr_deriv ?_
  rw [EuclideanSpace.cross_self, zero_add, ← pairPos_cross_pairConstraintForce_eq_accel G hm hM]

/-- Along a Newtonian $N$-body solution on an open interval $I$, $\bm{L}_{ij}$ is constant if
and only if $\bm{q}_{ij} \times \bm{J}_{ij} = 0$ on $I$. -/
theorem pairAngularMomentum_const_iff_cross_pairConstraintForce_zero {G : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I) (i j : Fin N) :
    (∀ t ∈ I, ∀ t₀ ∈ I,
        pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
          pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j) ↔
      ∀ t ∈ I, (pairPos (r t) i j).cross (pairConstraintForce G m (r t) i j) = 0 := by
  constructor
  · intro hconst t ht
    have hd := hasDerivAt_pairAngularMomentum_of_isNewtonianSolutionWithGOn hm hM hsol ht i j
    have hev : (fun s ↦ pairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s) i j) =ᶠ[
        nhds t] fun _ ↦ pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact hconst s hs t ht
    have h0 : HasDerivAt
        (fun s ↦ pairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s) i j) 0 t :=
      (hasDerivAt_const t _).congr_of_eventuallyEq hev
    exact hd.unique h0
  · intro hzero t ht t₀ ht₀
    have hderiv : ∀ τ ∈ I, HasDerivAt
        (fun s ↦ pairAngularMomentum m (r s) (fun k ↦ deriv (fun u ↦ r u k) s) i j) 0 τ := by
      intro τ hτ
      have hd := hasDerivAt_pairAngularMomentum_of_isNewtonianSolutionWithGOn hm hM hsol hτ i j
      rwa [hzero τ hτ] at hd
    exact eq_of_hasDerivAt_zero_on hIc hderiv ht₀ ht

/-- Along a Newtonian $N$-body solution on an open interval $I$, $\bm{L}_{ij}$ is constant if
and only if $\bm{q}_{ij} \times \ddot{\bm{q}}_{ij} = 0$ on $I$. -/
theorem pairAngularMomentum_const_iff_cross_accel_zero {G : ℝ} {m : Fin N → ℝ}
    (hm : ∀ k, m k ≠ 0) (hM : Dynamics.totalMass m ≠ 0)
    {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsNewtonianSolutionWithGOn G m r I) (i j : Fin N) :
    (∀ t ∈ I, ∀ t₀ ∈ I,
        pairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) i j =
          pairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) i j) ↔
      ∀ t ∈ I, (pairPos (r t) i j).cross
        (G • (Dynamics.newtonianGrad m (r t) i - Dynamics.newtonianGrad m (r t) j)) = 0 := by
  rw [pairAngularMomentum_const_iff_cross_pairConstraintForce_zero hm hM hI hIc hsol i j]
  have hmu : pairMass m i j ≠ 0 := by
    rw [pairMass_apply]
    exact div_ne_zero (mul_ne_zero (hm i) (hm j)) hM
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have ht0 := h t ht
    rw [pairPos_cross_pairConstraintForce_eq_accel G hm hM, smul_eq_zero] at ht0
    exact ht0.resolve_left hmu
  · rw [pairPos_cross_pairConstraintForce_eq_accel G hm hM, h t ht, smul_zero]

/-- Conservation of total pair energy ($G = 1$) along `Dynamics.IsNewtonianSolutionOn`. -/
theorem totalPairEnergy_eq_of_isNewtonianSolutionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → E}
    {I : Set ℝ} (hI : I.OrdConnected) (hsol : Dynamics.IsNewtonianSolutionOn m r I) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    totalPairEnergy 1 m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) =
      totalPairEnergy 1 m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) :=
  totalPairEnergy_eq_of_isNewtonianSolutionWithGOn hm hI
    (isNewtonianSolutionWithGOn_one_iff.mpr hsol) ht ht₀

/-- Conservation of total pair angular momentum ($G = 1$) along `Dynamics.IsNewtonianSolutionOn`.
-/
theorem totalPairAngularMomentum_eq_of_isNewtonianSolutionOn {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {r : ℝ → Fin N → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : Dynamics.IsNewtonianSolutionOn m r I) {t t₀ : ℝ} (ht : t ∈ I)
    (ht₀ : t₀ ∈ I) :
    totalPairAngularMomentum m (r t) (fun k ↦ deriv (fun u ↦ r u k) t) =
      totalPairAngularMomentum m (r t₀) (fun k ↦ deriv (fun u ↦ r u k) t₀) :=
  totalPairAngularMomentum_eq_of_isNewtonianSolutionWithGOn hm hI
    (isNewtonianSolutionWithGOn_one_iff.mpr hsol) ht ht₀

/-- Three-body barycentric identity for total pair angular momentum (Section 2). -/
theorem totalPairAngularMomentum_fin_three_barycenter {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) {r : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hb : Dynamics.barycenter m r = 0) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    totalPairAngularMomentum m r v = ∑ p : Fin 3, m p • (r p).cross (v p) :=
  totalPairAngularMomentum_eq_of_barycenter_eq_zero hm hb v

end PairAngularMomentum

end EnergyAndAngularMomentum

end Papers.arxiv_2410_14736
