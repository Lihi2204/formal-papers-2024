module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
public import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski.Main
public import Papers.arxiv_2410_04131.Defs
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Gleason–Kahane–Żelazko, Kowalski–Słodkowski, and the Polynomial KS Theorem (`arXiv:2410.04131`)

This module formalizes the following results of Jaikishan, Sneh Lata, and Dinesh Singh,
*"A several variables Kowalski-Słodkowski theorem for topological spaces"* (`arXiv:2410.04131`),
entirely under standard Lean axioms:

1. **Theorem 1.1 (`\label{GKZ}`, `KS-several-variables-3.tex`, lines 84–86)**:
   The Gleason–Kahane–Żelazko characterization of multiplicative linear functionals on a unital
   complex Banach algebra (`gleason_kahane_zelazko_thm`).
2. **Theorem 1.2 (`\label{KLS}`, `KS-several-variables-3.tex`, lines 92–98)**:
   The Kowalski–Słodkowski characterization of multiplicative linear functionals among arbitrary
   complex-valued maps on a unital complex Banach algebra (`kowalski_slodkowski_thm`,
   `kowalski_slodkowski_algHom`).
3. **Theorem 3.1 (`\label{Result1}`, `KS-several-variables-3.tex`, lines 298–370)**:
   Characterization of non-zero maps $\Lambda : \mathcal{P}_n^{\mathcal{A}} \to \mathbb{C}$ with
   $\Lambda(0) = 0$ such that $(\Lambda(p) - \Lambda(q)) e - (p - q)$ has a zero in a bounded set
   $D \subseteq \mathbb{C}^n$ as compositions $\Lambda(p) = \phi(p(w))$ for a character $\phi$ on
   $\mathcal{A}$ and a point $w \in \widehat{D}$, with $w \in D$ whenever $n = 1$, $D$ is a
   Cartesian product of bounded subsets of $\mathbb{C}$, or $D$ is an open or closed Euclidean
   ball in $\mathbb{C}^n$ (`polynomial_ks_hull`, `polynomial_ks_dim_one`, `polynomial_ks_pi`,
   `polynomial_ks_euclidean_openBall`, `polynomial_ks_euclidean_closedBall`, `polynomial_ks_thm`).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2410_04131

/-! ### 1. Gleason–Kahane–Żelazko and Kowalski–Słodkowski Theorems -/

/-- The Gleason–Kahane–Żelazko theorem: a unital complex linear functional on a unital complex
Banach algebra that never vanishes on invertible elements is multiplicative. -/
theorem gleason_kahane_zelazko_thm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (F : A →ₗ[ℂ] ℂ) (h1 : F 1 = 1)
    (hunit : ∀ x : A, IsUnit x → F x ≠ 0) :
    ∀ x y : A, F (x * y) = F x * F y :=
  LinearMap.gleason_kahane_zelazko h1 hunit

/-- The Kowalski–Słodkowski theorem: a complex-valued function on a unital complex Banach algebra
vanishing at `0` such that `(F x - F y) • 1 - (x - y)` is never invertible is additive,
`ℂ`-homogeneous, and multiplicative. -/
theorem kowalski_slodkowski_thm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (F : A → ℂ) (h0 : F 0 = 0)
    (hspec : ∀ x y : A, ¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))) :
    (∀ x y : A, F (x + y) = F x + F y) ∧
      (∀ (c : ℂ) (x : A), F (c • x) = c * F x) ∧
      (∀ x y : A, F (x * y) = F x * F y) :=
  NormedAlgebra.kowalski_slodkowski h0 hspec

/-- Bundled algebra-homomorphism form of the Kowalski–Słodkowski theorem. -/
theorem kowalski_slodkowski_algHom {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (F : A → ℂ) (h0 : F 0 = 0)
    (hspec : ∀ x y : A, ¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))) :
    ∃ φ : A →ₐ[ℂ] ℂ, ∀ x : A, F x = φ x := by
  have hF : NormedAlgebra.IsAdditiveSpectral F :=
    (NormedAlgebra.isAdditiveSpectral_iff F).mpr ⟨h0, fun x y ↦ spectrum.mem_iff.mpr (hspec x y)⟩
  exact ⟨hF.toAlgHom, fun x ↦ (hF.toAlgHom_apply x).symm⟩

/-! ### 2. Euclidean Norm on $\mathbb{C}^n$ and Basic Bounds -/

/-- The Euclidean norm `‖z‖₂ = √(∑ i, ‖z i‖ ^ 2)` on `Fin n → ℂ`. -/
noncomputable def euclideanNormCn {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ‖z i‖ ^ 2)

theorem euclideanNormCn_def {n : ℕ} (z : Fin n → ℂ) :
    euclideanNormCn z = Real.sqrt (∑ i : Fin n, ‖z i‖ ^ 2) := by
  rfl

theorem euclideanNormCn_nonneg {n : ℕ} (z : Fin n → ℂ) :
    0 ≤ euclideanNormCn z :=
  Real.sqrt_nonneg _

theorem sq_euclideanNormCn {n : ℕ} (z : Fin n → ℂ) :
    euclideanNormCn z ^ 2 = ∑ i : Fin n, ‖z i‖ ^ 2 := by
  rw [euclideanNormCn_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖z i‖

theorem norm_apply_le_euclideanNormCn {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    ‖z i‖ ≤ euclideanNormCn z := by
  rw [euclideanNormCn_def]
  have hsq : ‖z i‖ ^ 2 ≤ ∑ j : Fin n, ‖z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  simpa [Real.sqrt_sq (norm_nonneg (z i))] using Real.sqrt_le_sqrt hsq

/-- Cauchy–Schwarz inequality for the Euclidean norm on `Fin n → ℂ`. -/
theorem norm_sum_star_mul_le_euclideanNormCn {n : ℕ} (u v : Fin n → ℂ) :
    ‖∑ i : Fin n, starRingEnd ℂ (u i) * v i‖ ≤ euclideanNormCn u * euclideanNormCn v := by
  calc
    ‖∑ i : Fin n, starRingEnd ℂ (u i) * v i‖
      ≤ ∑ i : Fin n, ‖starRingEnd ℂ (u i) * v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖u i‖ * ‖v i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, Complex.norm_conj]
    _ ≤ Real.sqrt (∑ i : Fin n, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
    _ = euclideanNormCn u * euclideanNormCn v := by
      rw [euclideanNormCn_def, euclideanNormCn_def]

/-- Every open Euclidean ball in `Fin n → ℂ` is bounded. -/
theorem isBounded_euclideanOpenBall {n : ℕ} (b : Fin n → ℂ) (r : ℝ) :
    Bornology.IsBounded {z : Fin n → ℂ | euclideanNormCn (z - b) < r} := by
  refine Metric.isBounded_closedBall (x := b) (r := max r 0) |>.subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right r 0)]
  intro i
  exact le_trans (norm_apply_le_euclideanNormCn (z - b) i)
    (le_trans (le_of_lt hz) (le_max_left r 0))

/-- Every closed Euclidean ball in `Fin n → ℂ` is bounded. -/
theorem isBounded_euclideanClosedBall {n : ℕ} (b : Fin n → ℂ) (r : ℝ) :
    Bornology.IsBounded {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r} := by
  refine Metric.isBounded_closedBall (x := b) (r := max r 0) |>.subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right r 0)]
  intro i
  exact le_trans (norm_apply_le_euclideanNormCn (z - b) i) (le_trans hz (le_max_left r 0))

/-- A finite Cartesian product of bounded subsets of `ℂ` is bounded in `Fin n → ℂ`. -/
theorem isBounded_pi_of_isBounded {n : ℕ} {Ds : Fin n → Set ℂ}
    (hDs : ∀ i : Fin n, Bornology.IsBounded (Ds i)) :
    Bornology.IsBounded (Set.univ.pi Ds) := by
  choose R hR using fun i ↦ (hDs i).subset_closedBall (0 : ℂ)
  refine Metric.isBounded_closedBall (x := (0 : Fin n → ℂ))
    (r := ∑ i : Fin n, max (R i) 0) |>.subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)]
  intro i
  have hzi : ‖z i‖ ≤ R i := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR i (hz i trivial)
  exact le_trans hzi
    (le_trans (le_max_left _ _)
      (Finset.single_le_sum (fun j _ ↦ le_max_right (R j) 0) (Finset.mem_univ i)))

/-! ### 3. Standing Non-Degeneracy Deductions -/

/-- A non-zero map `Λ : AMvPoly n A → ℂ` with `Λ 0 = 0` forces `A` to be nontrivial. -/
theorem nontrivial_of_ks_hypotheses {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {Λ : AMvPoly n A → ℂ} (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0) :
    Nontrivial A := by
  refine nontrivial_iff.mpr ⟨1, 0, fun h10 ↦ ?_⟩
  obtain ⟨p, hp⟩ := hne
  have hp0 : p = 0 := by
    have h1poly : (1 : AMvPoly n A) = 0 := by
      simpa [map_one, map_zero] using congrArg (constAMvPoly (n := n)) h10
    calc
      p = 1 * p := (one_mul p).symm
      _ = 0 * p := by rw [h1poly]
      _ = 0 := zero_mul p
  exact hp (hp0 ▸ h0)

/-- The zero-existence hypothesis forces the domain `D` to be nonempty. -/
theorem nonempty_of_ks_hypotheses {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {D : Set (Fin n → ℂ)} {Λ : AMvPoly n A → ℂ}
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    D.Nonempty := by
  obtain ⟨z, hz, _⟩ := (hasZeroIn_iff.mp (hzero 0 0))
  exact ⟨z, hz⟩

/-! ### 4. Core Proof of the Polynomial Kowalski–Słodkowski Theorem -/

private lemma norm_le_norm_of_not_isUnit_sub {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {c : ℂ} {a : A} (h : ¬ IsUnit (algebraMap ℂ A c - a)) :
    ‖c‖ ≤ ‖a‖ := by
  by_contra! hlt
  have hc0 : c ≠ 0 := ne_zero_of_norm_ne_zero ((norm_nonneg a).trans_lt hlt).ne'
  have hlt1 : ‖c⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hc0)).mpr (by simpa using hlt)
  have hu1 : IsUnit ((1 : A) - c⁻¹ • a) := (Units.oneSub (c⁻¹ • a) hlt1).isUnit
  have huc : IsUnit (algebraMap ℂ A c) := (IsUnit.mk0 c hc0).map (algebraMap ℂ A)
  have hmul : algebraMap ℂ A c * ((1 : A) - c⁻¹ • a) = algebraMap ℂ A c - a := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  exact h (hmul ▸ huc.mul hu1)

private lemma norm_sub_le_of_hasNonUnitIn {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} [CompactSpace (closure D)]
    {Λ : AMvPoly n A → ℂ}
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q)))
    (p q : AMvPoly n A) :
    ‖Λ p - Λ q‖ ≤
      ‖evalAMvPolyOnContinuousMap (closure D) p -
        evalAMvPolyOnContinuousMap (closure D) q‖ := by
  obtain ⟨w, hwD, hwnot⟩ := hasNonUnitIn_iff.mp (hnonunit p q)
  have hnot' : ¬ IsUnit (algebraMap ℂ A (Λ p - Λ q) - (evalAMvPoly w p - evalAMvPoly w q)) := by
    simpa [map_sub, AlgHom.commutes] using hwnot
  calc
    ‖Λ p - Λ q‖ ≤ ‖evalAMvPoly w p - evalAMvPoly w q‖ := norm_le_norm_of_not_isUnit_sub hnot'
    _ = ‖(evalAMvPolyOnContinuousMap (closure D) p -
          evalAMvPolyOnContinuousMap (closure D) q) ⟨w, subset_closure hwD⟩‖ := by
      simp
    _ ≤ ‖evalAMvPolyOnContinuousMap (closure D) p -
          evalAMvPolyOnContinuousMap (closure D) q‖ :=
      ContinuousMap.norm_coe_le_norm _ _

private lemma exists_algHom_of_ks_spectral {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    {Λ : AMvPoly n A → ℂ} (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ Λ_alg : AMvPoly n A →ₐ[ℂ] ℂ, ∀ p : AMvPoly n A, Λ p = Λ_alg p := by
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.isCompact_closure
  have : Nontrivial A := nontrivial_of_ks_hypotheses hne h0
  let φK : AMvPoly n A →ₐ[ℂ] C(closure D, A) := evalAMvPolyOnContinuousMap (closure D)
  let B : Subalgebra ℂ C(closure D, A) := φK.range.topologicalClosure
  have : CompleteSpace B := (Subalgebra.isClosed_topologicalClosure φK.range).completeSpace_coe
  let j : AMvPoly n A →ₐ[ℂ] B :=
    { toFun := fun p ↦ ⟨φK p, Subalgebra.le_topologicalClosure _ ⟨p, rfl⟩⟩
      map_one' := Subtype.ext φK.map_one
      map_mul' := fun p q ↦ Subtype.ext (φK.map_mul p q)
      map_zero' := Subtype.ext φK.map_zero
      map_add' := fun p q ↦ Subtype.ext (φK.map_add p q)
      commutes' := fun c ↦ Subtype.ext (φK.commutes c) }
  let s : Set B := Set.range j
  have hs_dense : Dense s := by
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hf : f.1 ∈ closure (φK.range : Set C(closure D, A)) := f.2
    obtain ⟨g, ⟨p, hp⟩, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
    rw [← hp] at hdist
    refine ⟨j p, ⟨p, rfl⟩, ?_⟩
    simpa [j, Subtype.dist_eq] using hdist
  have hlip_poly : ∀ p q : AMvPoly n A, ‖Λ p - Λ q‖ ≤ ‖φK p - φK q‖ :=
    norm_sub_le_of_hasNonUnitIn hnonunit
  have hwell : ∀ {p q : AMvPoly n A}, φK p = φK q → Λ p = Λ q := by
    intro p q hpq
    have hle := hlip_poly p q
    rw [hpq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let Λ₀ : s → ℂ := fun x ↦ Λ (Classical.choose x.2)
  have hΛ₀_eq : ∀ p : AMvPoly n A, Λ₀ ⟨j p, ⟨p, rfl⟩⟩ = Λ p := by
    intro p
    refine hwell ?_
    have hspec := Classical.choose_spec (⟨p, rfl⟩ : j p ∈ s)
    exact congrArg Subtype.val hspec
  have hΛ₀_uc : UniformContinuous Λ₀ := by
    have hlip : LipschitzWith 1 Λ₀ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      let p := Classical.choose x.2
      let q := Classical.choose y.2
      have hp : φK p = x.1.1 := congrArg Subtype.val (Classical.choose_spec x.2)
      have hq : φK q = y.1.1 := congrArg Subtype.val (Classical.choose_spec y.2)
      have hdist : dist x y = ‖φK p - φK q‖ := by
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, hp, hq]
      rw [dist_eq_norm, hdist]
      simpa using hlip_poly p q
    exact hlip.uniformContinuous
  let Λ₁ : B → ℂ := hs_dense.extend Λ₀
  have hΛ₁_cont : Continuous Λ₁ := (hs_dense.uniformContinuous_extend hΛ₀_uc).continuous
  have hΛ₁_j : ∀ p : AMvPoly n A, Λ₁ (j p) = Λ p := fun p ↦ by
    simpa [Λ₁] using (hs_dense.extend_of_ind hΛ₀_uc ⟨j p, ⟨p, rfl⟩⟩).trans (hΛ₀_eq p)
  have hΛ₁_zero : Λ₁ 0 = 0 := by
    have h0j : (0 : B) = j 0 := (map_zero j).symm
    rw [h0j, hΛ₁_j, h0]
  have hΛ₁_spec : ∀ f g : B, ¬ IsUnit (algebraMap ℂ B (Λ₁ f - Λ₁ g) - (f - g)) := by
    intro f g hu
    let Ψ : B × B → B := fun pq ↦ algebraMap ℂ B (Λ₁ pq.1 - Λ₁ pq.2) - (pq.1 - pq.2)
    have hΨ_cont : Continuous Ψ := by
      have halg : Continuous (fun c : ℂ ↦ algebraMap ℂ B c) := by
        simp_rw [Algebra.algebraMap_eq_smul_one]
        exact continuous_id.smul continuous_const
      exact (halg.comp ((hΛ₁_cont.comp continuous_fst).sub (hΛ₁_cont.comp continuous_snd))).sub
        (continuous_fst.sub continuous_snd)
    have hU_open : IsOpen (Ψ ⁻¹' {x : B | IsUnit x}) := Units.isOpen.preimage hΨ_cont
    have hU_nonempty : (Ψ ⁻¹' {x : B | IsUnit x}).Nonempty := ⟨(f, g), hu⟩
    obtain ⟨⟨f₀, g₀⟩, hunit₀, ⟨hf₀, hg₀⟩⟩ :=
      (hs_dense.prod hs_dense).inter_open_nonempty _ hU_open hU_nonempty
    obtain ⟨p, rfl⟩ := hf₀
    obtain ⟨q, rfl⟩ := hg₀
    have hunit_pq : IsUnit (algebraMap ℂ B (Λ p - Λ q) - (j p - j q)) := by
      simpa [Ψ, hΛ₁_j] using hunit₀
    obtain ⟨w, hwD, hwnot⟩ := hasNonUnitIn_iff.mp (hnonunit p q)
    let ev : B →ₐ[ℂ] A :=
      { toFun := fun h ↦ h.1 ⟨w, subset_closure hwD⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    have hunit_ev : IsUnit (ev (algebraMap ℂ B (Λ p - Λ q) - (j p - j q))) :=
      hunit_pq.map ev
    have hevj : ∀ r : AMvPoly n A, ev (j r) = evalAMvPoly w r := fun r ↦
      evalAMvPolyOnContinuousMap_apply (closure D) r ⟨w, subset_closure hwD⟩
    have hsub : ev (algebraMap ℂ B (Λ p - Λ q) - (j p - j q)) =
        evalAMvPoly w (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q)) := by
      simp only [map_sub, AlgHom.commutes, hevj]
    rw [hsub] at hunit_ev
    exact hwnot hunit_ev
  have hadd : NormedAlgebra.IsAdditiveSpectral Λ₁ :=
    (NormedAlgebra.isAdditiveSpectral_iff Λ₁).mpr
      ⟨hΛ₁_zero, fun f g ↦ spectrum.mem_iff.mpr (hΛ₁_spec f g)⟩
  refine ⟨hadd.toAlgHom.comp j, fun p ↦ ?_⟩
  simp [hΛ₁_j]

private lemma exists_mem_eval_scalar_eq_of_spectral {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {D : Set (Fin n → ℂ)} {Λ : AMvPoly n A → ℂ}
    (h0 : Λ 0 = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q)))
    {w : Fin n → ℂ} {φ : A →ₐ[ℂ] ℂ}
    (hrepr : ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p))
    (p : MvPolynomial (Fin n) ℂ) :
    ∃ a ∈ D, MvPolynomial.eval w p = MvPolynomial.eval a p := by
  obtain ⟨a, haD, hanot⟩ := hasNonUnitIn_iff.mp (hnonunit (scalarAMvPoly A p) 0)
  refine ⟨a, haD, ?_⟩
  have hLp : Λ (scalarAMvPoly A p) = MvPolynomial.eval w p := by
    rw [hrepr, evalAMvPoly_scalarAMvPoly, map_smul, map_one, smul_eq_mul, mul_one]
  have heval :
      evalAMvPoly a (algebraMap ℂ (AMvPoly n A) (Λ (scalarAMvPoly A p) - Λ 0) -
        (scalarAMvPoly A p - 0)) =
      algebraMap ℂ A (MvPolynomial.eval w p - MvPolynomial.eval a p) := by
    simp [h0, hLp, map_sub, Algebra.algebraMap_eq_smul_one]
  rw [heval] at hanot
  by_contra hne
  exact hanot ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℂ A))

private lemma mem_hull_of_scalar_eq {n : ℕ} {D : Set (Fin n → ℂ)}
    (hD : Bornology.IsBounded D) {w : Fin n → ℂ}
    (hscalar : ∀ p : MvPolynomial (Fin n) ℂ,
      ∃ a ∈ D, MvPolynomial.eval w p = MvPolynomial.eval a p) :
    w ∈ polynomialConvexHull D := by
  rw [mem_polynomialConvexHull_iff]
  intro p
  obtain ⟨a, haD, hwa⟩ := hscalar p
  rw [hwa]
  exact le_csSup (bddAbove_image_norm_eval_of_isBounded hD p) (mem_image_of_mem _ haD)

private lemma mem_domain_of_dim_one {D : Set (Fin 1 → ℂ)} {w : Fin 1 → ℂ}
    (hscalar : ∀ p : MvPolynomial (Fin 1) ℂ,
      ∃ a ∈ D, MvPolynomial.eval w p = MvPolynomial.eval a p) :
    w ∈ D := by
  obtain ⟨a, haD, hwa⟩ := hscalar (MvPolynomial.X 0)
  have h0 : w 0 = a 0 := by simpa using hwa
  have hwa_eq : w = a := funext fun i ↦ by
    fin_cases i
    exact h0
  exact hwa_eq ▸ haD

private lemma mem_domain_of_pi {n : ℕ} {Ds : Fin n → Set ℂ} {w : Fin n → ℂ}
    (hscalar : ∀ p : MvPolynomial (Fin n) ℂ,
      ∃ a ∈ Set.univ.pi Ds, MvPolynomial.eval w p = MvPolynomial.eval a p) :
    w ∈ Set.univ.pi Ds := by
  intro i _
  obtain ⟨a, haD, hwa⟩ := hscalar (MvPolynomial.X i)
  have hi : w i = a i := by simpa using hwa
  rw [hi]
  exact haD i trivial

private lemma euclideanNormCn_le_of_scalar_eq {n : ℕ} {D : Set (Fin n → ℂ)}
    (b w : Fin n → ℂ)
    (hscalar : ∀ p : MvPolynomial (Fin n) ℂ,
      ∃ a ∈ D, MvPolynomial.eval w p = MvPolynomial.eval a p) :
    ∃ a ∈ D, euclideanNormCn (w - b) ≤ euclideanNormCn (a - b) := by
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ i : Fin n,
      MvPolynomial.C (starRingEnd ℂ (w i - b i)) * (MvPolynomial.X i - MvPolynomial.C (b i))
  obtain ⟨a, haD, hwa⟩ := hscalar p
  refine ⟨a, haD, ?_⟩
  have hval_w : MvPolynomial.eval w p = ((euclideanNormCn (w - b) ^ 2 : ℝ) : ℂ) := by
    rw [sq_euclideanNormCn]
    simp only [p, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.sub_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_sub, Complex.conj_mul', Complex.ofReal_pow]
  have hval_a : MvPolynomial.eval a p =
      ∑ i : Fin n, starRingEnd ℂ (w i - b i) * (a i - b i) := by
    simp [p, map_sum, map_mul, map_sub]
  have hnorm_le : euclideanNormCn (w - b) ^ 2 ≤
      euclideanNormCn (w - b) * euclideanNormCn (a - b) := by
    calc
      euclideanNormCn (w - b) ^ 2
        = ‖((euclideanNormCn (w - b) ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖MvPolynomial.eval w p‖ := by rw [hval_w]
      _ = ‖MvPolynomial.eval a p‖ := by rw [hwa]
      _ = ‖∑ i : Fin n, starRingEnd ℂ ((w - b) i) * (a - b) i‖ := by
        simp [hval_a, Pi.sub_apply]
      _ ≤ euclideanNormCn (w - b) * euclideanNormCn (a - b) :=
        norm_sum_star_mul_le_euclideanNormCn (w - b) (a - b)
  by_cases hwb : euclideanNormCn (w - b) = 0
  · rw [hwb]
    exact euclideanNormCn_nonneg _
  · have hpos : 0 < euclideanNormCn (w - b) :=
      lt_of_le_of_ne (euclideanNormCn_nonneg _) (Ne.symm hwb)
    nlinarith

/-! ### 5. Main Polynomial Kowalski–Słodkowski Theorems -/

/-- Sharp spectral form of **Theorem 3.1**: replacing literal vanishing
`HasZeroIn` by point non-invertibility `HasNonUnitIn` yields the non-vacuous Banach-algebra
polynomial Kowalski–Słodkowski theorem for arbitrary complex unital Banach algebras `A`
(coinciding with `HasZeroIn` when `A = ℂ`). -/
theorem polynomial_ks_spectral_hull {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ polynomialConvexHull D) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := by
  obtain ⟨Λ_alg, hΛ_alg⟩ := exists_algHom_of_ks_spectral hD hne h0 hnonunit
  let w : Fin n → ℂ := fun i ↦ Λ_alg (coordAMvPoly A i)
  let φ : A →ₐ[ℂ] ℂ := Λ_alg.comp constAMvPoly
  have hrepr : ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := fun p ↦ by
    rw [hΛ_alg p]
    exact algHom_amvPoly_eq_comp_evalAMvPoly Λ_alg p
  have hscalar := exists_mem_eval_scalar_eq_of_spectral h0 hnonunit hrepr
  exact ⟨w, mem_hull_of_scalar_eq hD hscalar, φ, hrepr⟩

/-- Combined spectral form of **Theorem 3.1** under `HasNonUnitIn`, including
the three `w ∈ D` domain refinements (`n = 1`, Cartesian product, open/closed Euclidean ball). -/
theorem polynomial_ks_spectral_thm {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hnonunit : ∀ p q : AMvPoly n A,
      HasNonUnitIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ polynomialConvexHull D) (φ : A →ₐ[ℂ] ℂ),
      (∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p)) ∧
      ((n = 1 ∨
        (∃ Ds : Fin n → Set ℂ, D = Set.univ.pi Ds) ∨
        (∃ (b : Fin n → ℂ) (r : ℝ),
          (0 < r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) ∨
          (0 ≤ r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}))) →
        w ∈ D) := by
  obtain ⟨Λ_alg, hΛ_alg⟩ := exists_algHom_of_ks_spectral hD hne h0 hnonunit
  let w : Fin n → ℂ := fun i ↦ Λ_alg (coordAMvPoly A i)
  let φ : A →ₐ[ℂ] ℂ := Λ_alg.comp constAMvPoly
  have hrepr : ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := fun p ↦ by
    rw [hΛ_alg p]
    exact algHom_amvPoly_eq_comp_evalAMvPoly Λ_alg p
  have hscalar := exists_mem_eval_scalar_eq_of_spectral h0 hnonunit hrepr
  refine ⟨w, mem_hull_of_scalar_eq hD hscalar, φ, hrepr, ?_⟩
  rintro (rfl | ⟨Ds, rfl⟩ | ⟨b, r, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩)
  · exact mem_domain_of_dim_one hscalar
  · exact mem_domain_of_pi hscalar
  · obtain ⟨a, haD, hle⟩ := euclideanNormCn_le_of_scalar_eq b w hscalar
    exact lt_of_le_of_lt hle haD
  · obtain ⟨a, haD, hle⟩ := euclideanNormCn_le_of_scalar_eq b w hscalar
    exact le_trans hle haD

/-- General polynomial convex hull form of the several-variables polynomial Kowalski–Słodkowski
theorem: for any bounded subset `D ⊆ ℂⁿ`, any non-zero map `Λ : AMvPoly n A → ℂ` with `Λ 0 = 0`
such that `(Λ p - Λ q) • 1 - (p - q)` always has a zero in `D` factors as `Λ p = φ (p(w))` for a
character `φ : A →ₐ[ℂ] ℂ` and a point `w ∈ polynomialConvexHull D`. -/
theorem polynomial_ks_hull {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ polynomialConvexHull D) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := by
  have : Nontrivial A := nontrivial_of_ks_hypotheses hne h0
  exact polynomial_ks_spectral_hull hD Λ hne h0 fun p q ↦ (hzero p q).hasNonUnitIn

/-- Combined statement of the several-variables polynomial Kowalski–Słodkowski theorem, yielding a
single evaluation point `w ∈ polynomialConvexHull D` and character `φ : A →ₐ[ℂ] ℂ` with `w ∈ D`
whenever `n = 1`, `D` is a Cartesian product, or `D` is an open or closed Euclidean ball. -/
theorem polynomial_ks_thm {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin n → ℂ)} (hD : Bornology.IsBounded D)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ polynomialConvexHull D) (φ : A →ₐ[ℂ] ℂ),
      (∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p)) ∧
      ((n = 1 ∨
        (∃ Ds : Fin n → Set ℂ, D = Set.univ.pi Ds) ∨
        (∃ (b : Fin n → ℂ) (r : ℝ),
          (0 < r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) ∨
          (0 ≤ r ∧ D = {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}))) →
        w ∈ D) := by
  have : Nontrivial A := nontrivial_of_ks_hypotheses hne h0
  exact polynomial_ks_spectral_thm hD Λ hne h0 fun p q ↦ (hzero p q).hasNonUnitIn

/-- Vacuity obstruction for the literal `HasZeroIn` hypothesis of Theorems 3.1 and 3.2
(`KS-several-variables-3.tex:286, 298-302`): applying it to constant polynomials `p = a`, `q = 0`
forces every `a ∈ A` to be a scalar multiple of `1`, so no such map exists whenever
`dim_ℂ A ≥ 2`. -/
theorem polynomial_ks_literal_forces_span_one {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    {D : Set (Fin n → ℂ)} {Λ : AMvPoly n A → ℂ} (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn D (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) (a : A) :
    a = Λ (constAMvPoly a) • (1 : A) := by
  obtain ⟨z, _, hz0⟩ := hasZeroIn_iff.mp (hzero (constAMvPoly a) 0)
  have h1 : algebraMap ℂ A (Λ (constAMvPoly a)) - a = 0 := by
    simpa [h0, map_sub, AlgHom.commutes] using hz0
  rw [Algebra.algebraMap_eq_smul_one, sub_eq_zero] at h1
  exact h1.symm

/-- For `A = Fin m → ℂ` with `2 ≤ m`, no map `Λ : AMvPoly n (Fin m → ℂ) → ℂ` satisfies `Λ 0 = 0`
and the literal `HasZeroIn` hypothesis of Theorem 3.1 / Corollary 3.6. -/
theorem not_exists_literal_ks_pi_complex_of_two_le {n m : ℕ} (hm : 2 ≤ m)
    {D : Set (Fin n → ℂ)} :
    ¬ ∃ Λ : AMvPoly n (Fin m → ℂ) → ℂ,
      Λ 0 = 0 ∧
      ∀ p q : AMvPoly n (Fin m → ℂ),
        HasZeroIn D (algebraMap ℂ (AMvPoly n (Fin m → ℂ)) (Λ p - Λ q) - (p - q)) := by
  rintro ⟨Λ, h0, hzero⟩
  let a : Fin m → ℂ := fun i ↦ if i.1 = 0 then 1 else 0
  have ha := polynomial_ks_literal_forces_span_one h0 hzero a
  have h0eq : (1 : ℂ) = Λ (constAMvPoly a) := by
    simpa [a] using congrFun ha ⟨0, by omega⟩
  have h1eq : (0 : ℂ) = Λ (constAMvPoly a) := by
    simpa [a] using congrFun ha ⟨1, by omega⟩
  exact one_ne_zero (h0eq.trans h1eq.symm)

/-- Unconditional non-degenerate joint-hypothesis witness for `polynomial_ks_spectral_thm`
with `n = 2`, `A = Fin 2 → ℂ`, `D = 𝔻²`, and `Λ p = (p (1/2, 1/2))₀`. -/
theorem nonvacuity_polynomial_ks_spectral :
    let D : Set (Fin 2 → ℂ) := Set.univ.pi (fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1)
    let w₀ : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)
    let Λ : AMvPoly 2 (Fin 2 → ℂ) → ℂ := fun p ↦ evalAMvPoly w₀ p 0
    Bornology.IsBounded D ∧
      (∃ p : AMvPoly 2 (Fin 2 → ℂ), Λ p ≠ 0) ∧
      Λ 0 = 0 ∧
      (∀ p q : AMvPoly 2 (Fin 2 → ℂ),
        HasNonUnitIn D (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ)) (Λ p - Λ q) - (p - q))) := by
  refine ⟨isBounded_pi_of_isBounded fun _ ↦ Metric.isBounded_ball,
    ⟨1, by simp⟩, by simp, fun p q ↦ ?_⟩
  rw [hasNonUnitIn_iff]
  refine ⟨fun _ ↦ (1 / 2 : ℂ), fun i _ ↦ ?_, fun hu ↦ ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right]
    norm_num
  · have h0 : IsUnit (evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ))
        (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ))
          (evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) p 0 -
            evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) q 0) - (p - q)) 0) :=
      (Pi.isUnit_iff.mp hu) 0
    have hzero : evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ))
        (algebraMap ℂ (AMvPoly 2 (Fin 2 → ℂ))
          (evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) p 0 -
            evalAMvPoly (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) q 0) - (p - q)) 0 = 0 := by
      rw [map_sub, AlgHom.commutes, map_sub]
      simp
    rw [hzero] at h0
    exact not_isUnit_zero h0

/-- One-variable case of the polynomial Kowalski–Słodkowski theorem: for any bounded
`D ⊆ ℂ¹`, the evaluation point lies in `D`. -/
theorem polynomial_ks_dim_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {D : Set (Fin 1 → ℂ)} (hD : Bornology.IsBounded D)
    (Λ : AMvPoly 1 A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly 1 A,
      HasZeroIn D (algebraMap ℂ (AMvPoly 1 A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin 1 → ℂ) (_ : w ∈ D) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly 1 A, Λ p = φ (evalAMvPoly w p) := by
  obtain ⟨w, _, φ, hrepr, hmem⟩ := polynomial_ks_thm hD Λ hne h0 hzero
  exact ⟨w, hmem (Or.inl rfl), φ, hrepr⟩

/-- Cartesian product case of the polynomial Kowalski–Słodkowski theorem: for a product of bounded
subsets `Ds i ⊆ ℂ`, the evaluation point lies in `Set.univ.pi Ds`. -/
theorem polynomial_ks_pi {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {Ds : Fin n → Set ℂ} (hDs : ∀ i : Fin n, Bornology.IsBounded (Ds i))
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn (Set.univ.pi Ds) (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ Set.univ.pi Ds) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := by
  obtain ⟨w, _, φ, hrepr, hmem⟩ :=
    polynomial_ks_thm (isBounded_pi_of_isBounded hDs) Λ hne h0 hzero
  exact ⟨w, hmem (Or.inr (Or.inl ⟨Ds, rfl⟩)), φ, hrepr⟩

/-- Open Euclidean ball case of the polynomial Kowalski–Słodkowski theorem. -/
theorem polynomial_ks_euclidean_openBall {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (b : Fin n → ℂ) {r : ℝ} (hr : 0 < r)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn {z : Fin n → ℂ | euclideanNormCn (z - b) < r}
        (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ {z : Fin n → ℂ | euclideanNormCn (z - b) < r}) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := by
  obtain ⟨w, _, φ, hrepr, hmem⟩ :=
    polynomial_ks_thm (isBounded_euclideanOpenBall b r) Λ hne h0 hzero
  exact ⟨w, hmem (Or.inr (Or.inr ⟨b, r, Or.inl ⟨hr, rfl⟩⟩)), φ, hrepr⟩

/-- Closed Euclidean ball case of the polynomial Kowalski–Słodkowski theorem. -/
theorem polynomial_ks_euclidean_closedBall {n : ℕ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (b : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (Λ : AMvPoly n A → ℂ) (hne : ∃ p, Λ p ≠ 0) (h0 : Λ 0 = 0)
    (hzero : ∀ p q : AMvPoly n A,
      HasZeroIn {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}
        (algebraMap ℂ (AMvPoly n A) (Λ p - Λ q) - (p - q))) :
    ∃ (w : Fin n → ℂ) (_ : w ∈ {z : Fin n → ℂ | euclideanNormCn (z - b) ≤ r}) (φ : A →ₐ[ℂ] ℂ),
      ∀ p : AMvPoly n A, Λ p = φ (evalAMvPoly w p) := by
  obtain ⟨w, _, φ, hrepr, hmem⟩ :=
    polynomial_ks_thm (isBounded_euclideanClosedBall b r) Λ hne h0 hzero
  exact ⟨w, hmem (Or.inr (Or.inr ⟨b, r, Or.inr ⟨hr, rfl⟩⟩)), φ, hrepr⟩

end Papers.arxiv_2410_04131
