module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Almost Auerbach,
   Markushevich and Schauder bases in Hilbert and Banach spaces", arXiv:2406.16467,
   https://arxiv.org/abs/2406.16467v1, DOI: https://doi.org/10.1016/j.jfa.2025.110895. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Probability.Distributions.Gaussian.Norm

/-!
# Simultaneous Quotient-Dvoretzky Embeddings, Helly Interpolation, and Day's Auerbach Extension

This module develops under standard Lean axioms the local Banach-space geometry tools over `ℝ`
and `ℂ` (`[RCLike 𝕜]`) required for Vershynin's inductive block perturbation method in Tselishchev's
construction of `(1 + εₙ)`-bounded Markushevich bases that fail to be Schauder bases in every
permutation:

1. Infinite-dimensionality of the strong dual `StrongDual 𝕜 X` and of finite intersections of
   continuous hyperplane kernels `⨅ k : Fin K, LinearMap.ker (f k : X →ₗ[𝕜] 𝕜)`.
2. Hahn–Banach dual extension vanishing on a given subspace `E` from a quotient distortion bound
   `(1 - δ) * ‖a‖ ≤ ‖T a + e‖`.
3. Day's Birkhoff–James Auerbach extension theorem producing a unit vector `u` in `⨅ k, ker (f k)`
   and a unit-norm functional `uStar` vanishing on a finite-dimensional subspace `E` with
   `uStar u = 1`, proved via strictly convex regularization and the Borsuk–Ulam theorem.
4. Helly's finite-functional interpolation lemma producing `x ∈ X` with `φ r x = c r` and
   `‖x‖ ≤ R + η` from the dual norm inequality `‖∑ r, β r * c r‖ ≤ R * ‖∑ r, β r • φ r‖`.
5. The simultaneous Quotient-Dvoretzky theorem producing `T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X`
   valued in `⨅ k, ker (f k)` with two-sided `(1 ± δ)` norm bounds in both `X` and `X ⧸ E`.

## Main declarations

* `Papers.arxiv_2406_16467.not_finiteDimensional_strongDual`: if `X` is infinite-dimensional over
  `𝕜`, then `StrongDual 𝕜 X` is infinite-dimensional over `𝕜`.
* `Papers.arxiv_2406_16467.not_finiteDimensional_iInf_ker`: any finite intersection of continuous
  linear functional kernels in an infinite-dimensional normed space remains infinite-dimensional.
* `Papers.arxiv_2406_16467.exists_dual_extension_vanishing_on_subspace`: Hahn–Banach extension of
  `ℓ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))` along `T` to `φ : StrongDual 𝕜 X` vanishing on `E`
  with `‖φ‖ ≤ (1 - δ)⁻¹ * ‖ℓ‖`.
* `Papers.arxiv_2406_16467.exists_isAuerbach_pair_ortho_subspace`: Day's Birkhoff–James Auerbach
  extension lemma orthogonal to finite-dimensional primal and dual subspaces.
* `Papers.arxiv_2406_16467.exists_helly_vector_of_dual_bound`: Helly's finite-functional
  interpolation lemma with norm `≤ R + η`.
* `Papers.arxiv_2406_16467.exists_quotient_dvoretzky_embedding`: simultaneous `(1 ± δ)` Euclidean
  embedding into `⨅ k, ker (f k)` and `X ⧸ E`.

## Source correspondence

* `main.tex`, Corollary 1 (Vershynin's `(1 + εₙ)`-bounded
  Markushevich basis transfer via Dvoretzky's theorem, lines 103–107).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_16467

/-! ### Infinite-dimensionality of strong duals and finite-codimension kernels -/

section InfiniteDimensional

private lemma exists_submodule_finrank_eq_aux {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (hV : ¬ FiniteDimensional F V) (n : ℕ) :
    ∃ M : Submodule F V, FiniteDimensional F M ∧ finrank F M = n := by
  have hrank : (n : Cardinal) ≤ Module.rank F V := by
    refine Cardinal.natCast_lt_aleph0.le.trans ?_
    by_contra! hlt
    exact hV (Module.rank_lt_aleph0_iff.mp hlt)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
  refine ⟨Submodule.span F (Set.range v),
    FiniteDimensional.span_of_finite F (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv, Fintype.card_fin]

private lemma not_finiteDimensional_real_of_rclike {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V]
    (hV : ¬ FiniteDimensional 𝕜 V) : ¬ FiniteDimensional ℝ V := by
  intro hfin
  have hfg : (⊤ : Submodule 𝕜 V).FG := by
    let b := Module.finBasis ℝ V
    refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨finrank ℝ V, b, ?_⟩
    refine eq_top_iff.mpr fun x _ ↦ ?_
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact hV (Module.finite_def.mpr hfg)

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If a normed space `X` over `𝕜` (`ℝ` or `ℂ`) is infinite-dimensional, then its strong dual
`StrongDual 𝕜 X` is also infinite-dimensional over `𝕜`. -/
theorem not_finiteDimensional_strongDual (hX : ¬ FiniteDimensional 𝕜 X) :
    ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 X) := by
  intro hfin
  set d := finrank 𝕜 (StrongDual 𝕜 X)
  obtain ⟨M, hM_fin, hM_dim⟩ := exists_submodule_finrank_eq_aux hX (d + 1)
  obtain ⟨b, φ, -, -, hsys⟩ := M.exists_isAuerbachSystem
  have hli : LinearIndependent 𝕜 φ := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have heval : (∑ j ∈ s, c j • φ j) (b i : X) = 0 := by rw [hsum]; rfl
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at heval
    have hterm : ∑ j ∈ s, c j * φ j (b i : X) = c i := by
      calc ∑ j ∈ s, c j * φ j (b i : X)
          = ∑ j ∈ s, if j = i then c j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsys.apply j i]
            split_ifs <;> simp
        _ = c i := by simp [hi]
    exact hterm.symm.trans heval
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hM_dim] at hcard
  omega

/-- In an infinite-dimensional normed space `X` over `𝕜`, the common kernel of any finite family
`f : Fin K → StrongDual 𝕜 X` of continuous linear functionals is infinite-dimensional. -/
theorem not_finiteDimensional_iInf_ker (hX : ¬ FiniteDimensional 𝕜 X) {K : ℕ}
    (f : Fin K → StrongDual 𝕜 X) :
    ¬ FiniteDimensional 𝕜 ↥(⨅ k : Fin K, LinearMap.ker (f k : X →ₗ[𝕜] 𝕜)) := by
  intro hfin
  let Φ : X →ₗ[𝕜] (Fin K → 𝕜) := LinearMap.pi fun k ↦ (f k : X →ₗ[𝕜] 𝕜)
  have hker : LinearMap.ker Φ = ⨅ k : Fin K, LinearMap.ker (f k : X →ₗ[𝕜] 𝕜) :=
    LinearMap.ker_pi fun k ↦ (f k : X →ₗ[𝕜] 𝕜)
  have : Module.Finite 𝕜 (LinearMap.ker Φ) := by rwa [hker]
  let liftΦ : (X ⧸ LinearMap.ker Φ) →ₗ[𝕜] (Fin K → 𝕜) :=
    (LinearMap.range Φ).subtype.comp (LinearMap.quotKerEquivRange Φ).toLinearMap
  have hinj : Function.Injective liftΦ :=
    Subtype.val_injective.comp (LinearMap.quotKerEquivRange Φ).injective
  have : Module.Finite 𝕜 (X ⧸ LinearMap.ker Φ) := FiniteDimensional.of_injective liftΦ hinj
  exact hX (Module.Finite.of_submodule_quotient (LinearMap.ker Φ))

end InfiniteDimensional

/-! ### Hahn–Banach dual extension vanishing on a subspace -/

section DualExtension

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Hahn–Banach dual extension vanishing on a subspace.** Given a subspace `E ≤ X`, an operator
`T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X`, and `δ < 1` satisfying `(1 - δ) * ‖a‖ ≤ ‖T a + e‖` for all
`a` and `e ∈ E`, every `ℓ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))` extends to `φ : StrongDual 𝕜 X`
vanishing on `E` with `φ (T a) = ℓ a` and `‖φ‖ ≤ (1 - δ)⁻¹ * ‖ℓ‖`. -/
theorem exists_dual_extension_vanishing_on_subspace
    (E : Submodule 𝕜 X) {N : ℕ} (T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X)
    {δ : ℝ} (hδ : δ < 1)
    (hquot : ∀ (a : EuclideanSpace 𝕜 (Fin N)) (e : X), e ∈ E → (1 - δ) * ‖a‖ ≤ ‖T a + e‖)
    (ℓ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin N))) :
    ∃ φ : StrongDual 𝕜 X,
      (∀ e ∈ E, φ e = 0) ∧
      (∀ a : EuclideanSpace 𝕜 (Fin N), φ (T a) = ℓ a) ∧
      ‖φ‖ ≤ (1 - δ)⁻¹ * ‖ℓ‖ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  let Φ : (EuclideanSpace 𝕜 (Fin N) × E) →ₗ[𝕜] X := T.toLinearMap.coprod E.subtype
  have hΦ_apply (a : EuclideanSpace 𝕜 (Fin N)) (e : E) : Φ (a, e) = T a + (e : X) := rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨a, e⟩ hae
    rw [LinearMap.mem_ker, hΦ_apply] at hae
    have ha0 : ‖a‖ ≤ 0 := by
      have hle := hquot a (e : X) e.2
      rw [hae, norm_zero] at hle
      exact nonpos_of_mul_nonpos_right hle h1δ
    have ha : a = 0 := norm_le_zero_iff.mp ha0
    subst ha
    simp only [map_zero, zero_add, Submodule.coe_eq_zero] at hae
    subst hae
    rfl
  let eqv : (EuclideanSpace 𝕜 (Fin N) × E) ≃ₗ[𝕜] LinearMap.range Φ :=
    LinearEquiv.ofInjective Φ hinj
  let l_alg : LinearMap.range Φ →ₗ[𝕜] 𝕜 :=
    ((ℓ : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] 𝕜).comp
      (LinearMap.fst 𝕜 (EuclideanSpace 𝕜 (Fin N)) E)).comp eqv.symm.toLinearMap
  have hl_bound (z : LinearMap.range Φ) : ‖l_alg z‖ ≤ ((1 - δ)⁻¹ * ‖ℓ‖) * ‖z‖ := by
    obtain ⟨⟨a, e⟩, rfl⟩ := eqv.surjective z
    have hcoe : ((eqv (a, e) : LinearMap.range Φ) : X) = T a + (e : X) := rfl
    have hval : l_alg (eqv (a, e)) = ℓ a := by simp [l_alg]
    rw [hval, ← Submodule.norm_coe, hcoe]
    calc ‖ℓ a‖ ≤ ‖ℓ‖ * ‖a‖ := ℓ.le_opNorm a
      _ = ((1 - δ)⁻¹ * ‖ℓ‖) * ((1 - δ) * ‖a‖) := by field_simp [h1δ.ne']
      _ ≤ ((1 - δ)⁻¹ * ‖ℓ‖) * ‖T a + (e : X)‖ :=
          mul_le_mul_of_nonneg_left (hquot a (e : X) e.2) (by positivity)
  let l₀ : LinearMap.range Φ →L[𝕜] 𝕜 := l_alg.mkContinuous ((1 - δ)⁻¹ * ‖ℓ‖) hl_bound
  have hl₀_norm : ‖l₀‖ ≤ (1 - δ)⁻¹ * ‖ℓ‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) hl_bound
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq (LinearMap.range Φ) l₀
  refine ⟨φ, fun e he ↦ ?_, fun a ↦ ?_, hφ_norm.le.trans hl₀_norm⟩
  · have hmem : e ∈ LinearMap.range Φ := ⟨(0, ⟨e, he⟩), by simp [Φ]⟩
    have heqv : eqv (0, ⟨e, he⟩) = ⟨e, hmem⟩ := by ext; simp [eqv, Φ]
    calc φ e = l₀ ⟨e, hmem⟩ := hφ_ext ⟨e, hmem⟩
      _ = l_alg (eqv (0, ⟨e, he⟩)) := by rw [← heqv]; rfl
      _ = 0 := by simp [l_alg]
  · have hmem : T a ∈ LinearMap.range Φ := ⟨(a, 0), by simp [Φ]⟩
    have heqv : eqv (a, 0) = ⟨T a, hmem⟩ := by ext; simp [eqv, Φ]
    calc φ (T a) = l₀ ⟨T a, hmem⟩ := hφ_ext ⟨T a, hmem⟩
      _ = l_alg (eqv (a, 0)) := by rw [← heqv]; rfl
      _ = ℓ a := by simp [l_alg]

end DualExtension

/-! ### Day's Birkhoff–James Auerbach extension lemma via Borsuk–Ulam -/

section AuerbachExtension

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma parallelogram_midpoint_sq {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    ‖(2⁻¹ : ℝ) • (z₁ + z₂)‖ ^ 2 + 4⁻¹ * ‖z₁ - z₂‖ ^ 2 =
      (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) / 2 := by
  have hp := parallelogram_law_with_norm ℝ ((2⁻¹ : ℝ) • z₁) ((2⁻¹ : ℝ) • z₂)
  rw [← smul_add, ← smul_sub] at hp
  simp only [norm_smul, Real.norm_eq_abs, show |(2⁻¹ : ℝ)| = 2⁻¹ by norm_num] at hp ⊢
  nlinarith

private lemma exists_sphere_zero_minimizer_reg {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {d : ℕ} (yL : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] Z)
    (eL : EuclideanSpace ℝ (Fin d) →L[ℝ] Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AntipodalSphere (d + 1), ∀ z : EuclideanSpace ℝ (Fin d),
      ‖yL s.1‖ ≤ ‖yL s.1 - eL z‖ + ε * ‖z‖ ^ 2 := by
  let Φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s z ↦ ‖yL s - eL z‖ + ε * ‖z‖ ^ 2
  have hmid (s : EuclideanSpace ℝ (Fin (d + 1))) (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
      Φ s ((2⁻¹ : ℝ) • (z₁ + z₂)) + (ε / 4) * ‖z₁ - z₂‖ ^ 2 ≤ (Φ s z₁ + Φ s z₂) / 2 := by
    have hlin : yL s - eL ((2⁻¹ : ℝ) • (z₁ + z₂)) =
        (2⁻¹ : ℝ) • (yL s - eL z₁) + (2⁻¹ : ℝ) • (yL s - eL z₂) := by
      have hy2 : yL s = (2⁻¹ : ℝ) • yL s + (2⁻¹ : ℝ) • yL s := by rw [← add_smul]; norm_num
      conv_lhs => rw [hy2]
      rw [map_smul, map_add, smul_add, smul_sub, smul_sub]
      abel
    have htri : ‖yL s - eL ((2⁻¹ : ℝ) • (z₁ + z₂))‖ ≤
        (‖yL s - eL z₁‖ + ‖yL s - eL z₂‖) / 2 := by
      rw [hlin]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, show |(2⁻¹ : ℝ)| = 2⁻¹ by norm_num]
      linarith
    have hpar := parallelogram_midpoint_sq z₁ z₂
    dsimp only [Φ]
    nlinarith
  have hexists (s : EuclideanSpace ℝ (Fin (d + 1))) :
      ∃ z₀ : EuclideanSpace ℝ (Fin d), ∀ z, Φ s z₀ ≤ Φ s z := by
    set R : ℝ := √(‖yL s‖ / ε) + 1
    have hR_pos : 0 < R := by positivity
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := mem_closedBall_self hR_pos.le
    have hcont : Continuous (Φ s) := by dsimp [Φ]; fun_prop
    obtain ⟨z₀, -, hz₀min⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0, h0B⟩ hcont.continuousOn
    refine ⟨z₀, fun z ↦ ?_⟩
    by_cases hzB : z ∈ B
    · exact hz₀min hzB
    · have hz₀_le : Φ s z₀ ≤ ‖yL s‖ := (hz₀min h0B).trans_eq (by simp [Φ])
      have hgt : R < ‖z‖ := by simpa [B, mem_closedBall_zero_iff] using hzB
      have hdiv_lt : ‖yL s‖ / ε < ‖z‖ ^ 2 := by
        have h1 := pow_lt_pow_left₀ (show √(‖yL s‖ / ε) < ‖z‖ by linarith) (by positivity)
          two_ne_zero
        rwa [sq_sqrt (by positivity)] at h1
      have hmul_lt : ‖yL s‖ < ε * ‖z‖ ^ 2 := by rwa [div_lt_iff₀ hε, mul_comm] at hdiv_lt
      dsimp [Φ]
      linarith [norm_nonneg (yL s - eL z)]
  choose P hP using hexists
  have hstrong (s : EuclideanSpace ℝ (Fin (d + 1))) (z : EuclideanSpace ℝ (Fin d)) :
      (ε / 2) * ‖P s - z‖ ^ 2 ≤ Φ s z - Φ s (P s) := by
    linarith [hP s ((2⁻¹ : ℝ) • (P s + z)), hmid s (P s) z]
  have hP_unique (s : EuclideanSpace ℝ (Fin (d + 1))) (z : EuclideanSpace ℝ (Fin d))
      (hz : ∀ w, Φ s z ≤ Φ s w) : z = P s := by
    have hsq : ‖P s - z‖ ^ 2 ≤ 0 := by nlinarith [hz (P s), hstrong s z]
    have h0 : ‖P s - z‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (P s - z)]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hP_odd (s : EuclideanSpace ℝ (Fin (d + 1))) : P (-s) = -P s := by
    refine (hP_unique (-s) (-P s) fun w ↦ ?_).symm
    have hsym (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin d)) :
        Φ (-u) (-v) = Φ u v := by
      dsimp [Φ]
      rw [map_neg, map_neg, show -yL u - -eL v = -(yL u - eL v) by abel, norm_neg, norm_neg]
    rw [hsym s (P s), ← neg_neg w, hsym s (-w)]
    exact hP s (-w)
  have hP_cont : Continuous P := by
    rw [Metric.continuous_iff]
    intro s₁ δ hδ
    obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp yL.continuous.continuousAt
      ((ε / 2) * δ ^ 2) (by positivity)
    refine ⟨η, hη, fun s₂ hs₂ ↦ ?_⟩
    have hy_diff : ‖yL s₂ - yL s₁‖ < (ε / 2) * δ ^ 2 := by
      simpa [dist_eq_norm] using hη_bound hs₂
    have hΦ_lip (z : EuclideanSpace ℝ (Fin d)) : |Φ s₁ z - Φ s₂ z| ≤ ‖yL s₂ - yL s₁‖ := by
      dsimp [Φ]
      rw [show ‖yL s₁ - eL z‖ + ε * ‖z‖ ^ 2 - (‖yL s₂ - eL z‖ + ε * ‖z‖ ^ 2) =
        ‖yL s₁ - eL z‖ - ‖yL s₂ - eL z‖ by ring]
      exact (abs_norm_sub_norm_le _ _).trans_eq
        (by rw [show (yL s₁ - eL z) - (yL s₂ - eL z) = -(yL s₂ - yL s₁) by abel, norm_neg])
    have h1 := hstrong s₁ (P s₂)
    have h2 := norm_sub_rev (P s₂) (P s₁) ▸ hstrong s₂ (P s₁)
    have h3 := (abs_le.mp (hΦ_lip (P s₂))).2
    have h4 := (abs_le.mp (hΦ_lip (P s₁))).1
    have hsq' : ‖P s₁ - P s₂‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left (a := ε) (by linarith) hε.le
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (P s₁ - P s₂)]
  by_contra! hno
  have hne (x : AntipodalSphere (d + 1)) : P x.1 ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := hno x
    have hle := hP x.1 z
    rw [h0] at hle
    dsimp [Φ] at hle
    simp only [map_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at hle
    exact hz.not_ge hle
  let f_sph : AntipodalSphere (d + 1) → AntipodalSphere d := fun x ↦
    ⟨‖P x.1‖⁻¹ • P x.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne x))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]⟩
  have hf_cont : Continuous f_sph := by
    refine Continuous.subtype_mk ?_ _
    have hPx : Continuous (fun x : AntipodalSphere (d + 1) ↦ P x.1) :=
      hP_cont.comp AntipodalSphere.continuous_val
    exact (hPx.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hne x))).smul hPx
  have hf_anti (g : Multiplicative (ZMod 2)) (x : AntipodalSphere (d + 1)) :
      f_sph (g • x) = g • f_sph x := by
    apply AntipodalSphere.ext
    intro i
    change (‖P (g • x).1‖⁻¹ • P (g • x).1) i = ((g • f_sph x).1) i
    rw [AntipodalSphere.val_smul, AntipodalSphere.val_smul]
    by_cases hg : g = 1
    · subst hg; simp [f_sph, AntipodalSphere.zmod2Sign_one]
    · rw [AntipodalSphere.zmod2Sign_of_ne_one hg]; simp [f_sph, hP_odd]
  exact no_antipodal_map_sphere_succ d f_sph hf_cont hf_anti

/-- **Day's Birkhoff–James Auerbach extension lemma.** In an infinite-dimensional normed space `X`
over `𝕜` (`ℝ` or `ℂ`), for any finite-dimensional subspace `E : Submodule 𝕜 X` and any finite
family `f : Fin K → StrongDual 𝕜 X`, there exist a unit vector `u ∈ X` and a unit-norm continuous
linear functional `uStar : StrongDual 𝕜 X` such that `f k u = 0` for all `k`, `uStar e = 0` for all
`e ∈ E`, and `uStar u = 1`. -/
theorem exists_isAuerbach_pair_ortho_subspace
    (hX : ¬ FiniteDimensional 𝕜 X) (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E]
    {K : ℕ} (f : Fin K → StrongDual 𝕜 X) :
    ∃ (u : X) (uStar : StrongDual 𝕜 X),
      (∀ k : Fin K, f k u = 0) ∧ (∀ e ∈ E, uStar e = 0) ∧
      uStar u = 1 ∧ ‖u‖ = 1 ∧ ‖uStar‖ = 1 := by
  let W : Submodule 𝕜 X := ⨅ k : Fin K, LinearMap.ker (f k : X →ₗ[𝕜] 𝕜)
  have hW_inf : ¬ FiniteDimensional 𝕜 W := not_finiteDimensional_iInf_ker hX f
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ W := .restrictScalars ℝ 𝕜 W
  have : IsScalarTower ℝ 𝕜 W := .restrictScalars ℝ 𝕜 W
  have hW_R : ¬ FiniteDimensional ℝ W := not_finiteDimensional_real_of_rclike (𝕜 := 𝕜) hW_inf
  let E_R : Submodule ℝ X := E.restrictScalars ℝ
  have : FiniteDimensional ℝ E_R := by
    change FiniteDimensional ℝ E
    exact FiniteDimensional.trans ℝ 𝕜 E
  set d := finrank ℝ E_R
  obtain ⟨Y₀, hY₀_fin, hY₀_dim⟩ := exists_submodule_finrank_eq_aux hW_R (d + 1)
  let bE : Module.Basis (Fin d) ℝ E_R := Module.finBasis ℝ E_R
  let isoE : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E_R :=
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equiv bE (Equiv.refl _)).toContinuousLinearEquiv
  let bY : Module.Basis (Fin (d + 1)) ℝ Y₀ :=
    (Module.finBasis ℝ Y₀).reindex (finCongr hY₀_dim)
  let isoY : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] Y₀ :=
    ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.equiv bY
      (Equiv.refl _)).toContinuousLinearEquiv
  let yL : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] X :=
    (W.subtypeL.restrictScalars ℝ).comp (Y₀.subtypeL.comp isoY.toContinuousLinearMap)
  let eL : EuclideanSpace ℝ (Fin d) →L[ℝ] X :=
    E_R.subtypeL.comp isoE.toContinuousLinearMap
  have hseq (n : ℕ) : ∃ s : AntipodalSphere (d + 1), ∀ z : EuclideanSpace ℝ (Fin d),
      ‖yL s.1‖ ≤ ‖yL s.1 - eL z‖ + (1 / ((n : ℝ) + 1)) * ‖z‖ ^ 2 :=
    exists_sphere_zero_minimizer_reg yL eL (by positivity)
  choose s hs using hseq
  obtain ⟨vStar, hvStar_mem, φ, hφ_mono, hs_val_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).tendsto_subseq fun n ↦ (s n).2
  have hyStar_le (z : EuclideanSpace ℝ (Fin d)) : ‖yL vStar‖ ≤ ‖yL vStar - eL z‖ := by
    have hlhs : Tendsto (fun j ↦ ‖yL (s (φ j)).1‖) atTop (𝓝 ‖yL vStar‖) :=
      (yL.continuous.norm.continuousAt.tendsto).comp hs_val_lim
    have h1 : Tendsto (fun j : ℕ ↦ 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hrhs : Tendsto
        (fun j ↦ ‖yL (s (φ j)).1 - eL z‖ + (1 / ((φ j : ℝ) + 1)) * ‖z‖ ^ 2)
        atTop (𝓝 (‖yL vStar - eL z‖ + 0 * ‖z‖ ^ 2)) :=
      (((yL.continuous.sub continuous_const).norm.continuousAt.tendsto).comp hs_val_lim).add
        (h1.mul_const _)
    rw [zero_mul, add_zero] at hrhs
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun j ↦ hs (φ j) z)
  have hvStar_ne : vStar ≠ 0 := by
    intro h0
    have hnorm1 : ‖vStar‖ = 1 := mem_sphere_zero_iff_norm.mp hvStar_mem
    rw [h0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  have hyStar_ne : yL vStar ≠ 0 := fun h0 ↦
    hvStar_ne (isoY.injective (Subtype.ext (Subtype.ext (by simpa [yL] using h0))))
  have hyStar_pos : 0 < ‖yL vStar‖ := norm_pos_iff.mpr hyStar_ne
  let u : X := ‖yL vStar‖⁻¹ • yL vStar
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyStar_pos),
      inv_mul_cancel₀ hyStar_pos.ne']
  have hu_mem : u ∈ W := by
    have hy_mem : yL vStar ∈ W := ((Y₀.subtypeL (isoY vStar) : W)).2
    change ‖yL vStar‖⁻¹ • yL vStar ∈ W
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact W.smul_mem _ hy_mem
  have hu_dist (e : X) (he : e ∈ E) : 1 ≤ ‖u + e‖ := by
    let eR : E_R := ⟨-‖yL vStar‖ • e, E_R.smul_mem (-‖yL vStar‖) he⟩
    have hle := hyStar_le (isoE.symm eR)
    have heL : eL (isoE.symm eR) = -‖yL vStar‖ • e := by simp [eL, eR]
    rw [heL, neg_smul, sub_neg_eq_add] at hle
    have hfactor : yL vStar + ‖yL vStar‖ • e = ‖yL vStar‖ • (u + e) := by
      rw [smul_add, smul_inv_smul₀ hyStar_pos.ne']
    rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos hyStar_pos] at hle
    exact (le_mul_iff_one_le_right hyStar_pos).mp hle
  let T₁ : EuclideanSpace 𝕜 (Fin 1) →L[𝕜] X := (EuclideanSpace.proj 0).smulRight u
  have hquot (a : EuclideanSpace 𝕜 (Fin 1)) (e : X) (he : e ∈ E) :
      (1 - (0 : ℝ)) * ‖a‖ ≤ ‖T₁ a + e‖ := by
    have ha_norm : ‖a‖ = ‖a 0‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    rw [sub_zero, one_mul, ha_norm]
    change ‖a 0‖ ≤ ‖a 0 • u + e‖
    rcases eq_or_ne (a 0) 0 with ha0 | ha0
    · simp [ha0]
    · have h1 := hu_dist ((a 0)⁻¹ • e) (E.smul_mem (a 0)⁻¹ he)
      have hsmul : a 0 • (u + (a 0)⁻¹ • e) = a 0 • u + e := by
        rw [smul_add, smul_inv_smul₀ ha0]
      calc ‖a 0‖ = ‖a 0‖ * 1 := (mul_one _).symm
        _ ≤ ‖a 0‖ * ‖u + (a 0)⁻¹ • e‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖a 0 • u + e‖ := by rw [← norm_smul, hsmul]
  let ℓ₁ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 1)) := EuclideanSpace.proj 0
  have hℓ₁_norm : ‖ℓ₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le a 0
  obtain ⟨uStar, huStar_E, huStar_T, huStar_le⟩ :=
    exists_dual_extension_vanishing_on_subspace E T₁ zero_lt_one hquot ℓ₁
  have huStar_u : uStar u = 1 := by
    have hT₁_one : T₁ (EuclideanSpace.single 0 1) = u := by simp [T₁, EuclideanSpace.single]
    rw [← hT₁_one, huStar_T]
    simp [ℓ₁, EuclideanSpace.single]
  have huStar_norm : ‖uStar‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc ‖uStar‖ ≤ (1 - 0)⁻¹ * ‖ℓ₁‖ := huStar_le
        _ ≤ 1 * 1 := by norm_num; exact hℓ₁_norm
        _ = 1 := one_mul 1
    · calc (1 : ℝ) = ‖uStar u‖ := by rw [huStar_u, norm_one]
        _ ≤ ‖uStar‖ * ‖u‖ := uStar.le_opNorm u
        _ = ‖uStar‖ := by rw [hu_norm, mul_one]
  exact ⟨u, uStar, fun k ↦ (Submodule.mem_iInf _).mp hu_mem k,
    huStar_E, huStar_u, hu_norm, huStar_norm⟩

end AuerbachExtension

/-! ### Helly's finite-functional interpolation lemma -/

section Helly

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Helly's finite-functional interpolation lemma.** Given `φ : Fin m → StrongDual 𝕜 X`, target
scalars `c : Fin m → 𝕜`, `0 ≤ R`, and `0 < η`, if
`‖∑ r, β r * c r‖ ≤ R * ‖∑ r, β r • φ r‖` holds for all `β : Fin m → 𝕜`, then there exists `x : X`
such that `φ r x = c r` for all `r : Fin m` and `‖x‖ ≤ R + η`. -/
theorem exists_helly_vector_of_dual_bound
    {m : ℕ} (φ : Fin m → StrongDual 𝕜 X) (c : Fin m → 𝕜) {R η : ℝ}
    (hR : 0 ≤ R) (hη : 0 < η)
    (hbound : ∀ β : Fin m → 𝕜, ‖∑ r : Fin m, β r * c r‖ ≤ R * ‖∑ r : Fin m, β r • φ r‖) :
    ∃ x : X, (∀ r : Fin m, φ r x = c r) ∧ ‖x‖ ≤ R + η := by
  let Λ : X →L[𝕜] (Fin m → 𝕜) := ContinuousLinearMap.pi φ
  have hΛ_apply (x : X) (r : Fin m) : Λ x r = φ r x := rfl
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  let B_R : Set X := Metric.closedBall (0 : X) R
  let C_set : Set (Fin m → 𝕜) := closure (Λ '' B_R)
  have hc_mem : c ∈ C_set := by
    by_contra hc_not
    have hconv : Convex ℝ C_set :=
      ((convex_closedBall (0 : X) R).linear_image (Λ.restrictScalars ℝ).toLinearMap).closure
    obtain ⟨L, u, hLu, huL⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv isClosed_closure hc_not
    let β : Fin m → 𝕜 := fun r ↦ L (Pi.single r (1 : 𝕜))
    have hL_eq (y : Fin m → 𝕜) : L y = ∑ r : Fin m, β r * y r := by
      have hy : y = ∑ r : Fin m, y r • Pi.single r (1 : 𝕜) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have h0C : (0 : Fin m → 𝕜) ∈ C_set :=
      subset_closure ⟨0, mem_closedBall_self hR, map_zero Λ⟩
    have hu_pos : 0 < u := by simpa using hLu 0 h0C
    have hLc_le : RCLike.re (L c) ≤ ‖∑ r : Fin m, β r * c r‖ := by
      rw [hL_eq c]
      exact (le_abs_self _).trans (RCLike.abs_re_le_norm _)
    let ψ : StrongDual 𝕜 X := ∑ r : Fin m, β r • φ r
    have hRψ_le : R * ‖ψ‖ ≤ u := by
      rcases hR.eq_or_lt with rfl | hR_pos
      · simp [hu_pos.le]
      · rw [← le_div_iff₀' hR_pos]
        refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hu_pos.le hR_pos.le)
          fun x hx ↦ ?_
        rcases eq_or_ne (ψ x) 0 with hψ0 | hψ_ne
        · simp [hψ0, div_nonneg hu_pos.le hR_pos.le]
        · let ω : 𝕜 := (‖ψ x‖ : 𝕜) * (ψ x)⁻¹
          have hω_norm : ‖ω‖ = 1 := by
            rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr hψ_ne)]
          let x' : X := ((R : 𝕜) * ω) • x
          have hx'B : x' ∈ B_R := by
            rw [mem_closedBall_zero_iff]
            simp [x', norm_smul, abs_of_pos hR_pos, hω_norm, hx]
          have hlt := hLu (Λ x') (subset_closure ⟨x', hx'B, rfl⟩)
          have hLΛ : L (Λ x') = ((R * ‖ψ x‖ : ℝ) : 𝕜) := by
            rw [hL_eq (Λ x')]
            have hsum_eq : (∑ r : Fin m, β r * Λ x' r) = ψ x' := by
              rw [FunLike.coe_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hΛ_apply]
            rw [hsum_eq]
            change ψ (((R : 𝕜) * ω) • x) = _
            rw [map_smul, smul_eq_mul]
            dsimp [ω]
            rw [mul_assoc (R : 𝕜), mul_assoc (‖ψ x‖ : 𝕜), inv_mul_cancel₀ hψ_ne, mul_one,
              RCLike.ofReal_mul]
          rw [hLΛ, RCLike.ofReal_re] at hlt
          exact (le_div_iff₀' hR_pos).mpr hlt.le
    linarith [hbound β]
  let Y : Submodule 𝕜 (Fin m → 𝕜) := LinearMap.range (Λ : X →ₗ[𝕜] (Fin m → 𝕜))
  have hcY : c ∈ Y :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) Y.isClosed_of_finiteDimensional hc_mem
  let bY : Module.Basis (Fin (finrank 𝕜 Y)) 𝕜 Y := Module.finBasis 𝕜 Y
  choose v hv using fun i : Fin (finrank 𝕜 Y) ↦ ((bY i).2 : ∃ v : X, Λ v = (bY i : Fin m → 𝕜))
  let σ : Y →L[𝕜] X := (bY.constr 𝕜 v).toContinuousLinearMap
  have hΛσ (y : Y) : Λ (σ y) = (y : Fin m → 𝕜) := by
    have heq : (Λ : X →ₗ[𝕜] (Fin m → 𝕜)).comp (bY.constr 𝕜 v) = Y.subtype :=
      bY.ext fun i ↦ by
        change Λ ((bY.constr 𝕜 v) (bY i)) = (bY i : Fin m → 𝕜)
        rw [Module.Basis.constr_basis]
        exact hv i
    exact LinearMap.congr_fun heq y
  obtain ⟨_, ⟨x₀, hx₀B, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp hc_mem (η / (‖σ‖ + 1)) (div_pos hη (by positivity))
  have hx₀_norm : ‖x₀‖ ≤ R := mem_closedBall_zero_iff.mp hx₀B
  let w : Y := ⟨c - Λ x₀, Y.sub_mem hcY ⟨x₀, rfl⟩⟩
  have hw_norm : ‖w‖ < η / (‖σ‖ + 1) := by simpa [w, dist_eq_norm] using hdist
  refine ⟨x₀ + σ w, fun r ↦ ?_, ?_⟩
  · exact congrFun (by rw [map_add, hΛσ w]; simp [w] : Λ (x₀ + σ w) = c) r
  · have hσw : ‖σ w‖ ≤ η :=
      calc ‖σ w‖ ≤ ‖σ‖ * ‖w‖ := σ.le_opNorm w
        _ ≤ (‖σ‖ + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
        _ ≤ (‖σ‖ + 1) * (η / (‖σ‖ + 1)) :=
            mul_le_mul_of_nonneg_left hw_norm.le (by positivity)
        _ = η := mul_div_cancel₀ η (by positivity)
    exact (norm_add_le x₀ (σ w)).trans (by linarith)

end Helly

/-! ### Simultaneous Quotient-Dvoretzky theorem -/

section QuotientDvoretzky

private noncomputable def rcDim (𝕜 : Type*) [RCLike 𝕜] : ℕ :=
  have := Classical.propDecidable ((RCLike.I : 𝕜) = 0)
  if (RCLike.I : 𝕜) = 0 then 1 else 2

private noncomputable def realProdEquivRCLike {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin (rcDim 𝕜)) ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin m) := by
  classical
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hdim : rcDim 𝕜 = 1 := by simp [rcDim, hI]
    have hre (z : 𝕜) : ((RCLike.re z : ℝ) : 𝕜) = z := by
      simpa [hI] using RCLike.re_add_im z
    exact
      { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ (u (i, ⟨0, by omega⟩) : 𝕜)
        invFun := fun x ↦ WithLp.toLp 2 fun p ↦ RCLike.re (x p.1)
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun r u ↦ by ext i; simp [RCLike.real_smul_eq_coe_mul]
        left_inv := fun u ↦ by
          ext ⟨i, s⟩
          have hs : s = ⟨0, by omega⟩ := by ext; omega
          subst hs; simp
        right_inv := fun x ↦ by ext i; simp [hre]
        norm_map' := fun u ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
            PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have huniv : (Finset.univ : Finset (Fin (rcDim 𝕜))) = {⟨0, by omega⟩} := by
            ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
          rw [huniv, Finset.sum_singleton]; simp }
  · have hdim : rcDim 𝕜 = 2 := by simp [rcDim, hI]
    have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      RCLike.I_eq_zero_or_im_I_eq_one.resolve_left hI
    let s₀ : Fin (rcDim 𝕜) := ⟨0, by omega⟩
    let s₁ : Fin (rcDim 𝕜) := ⟨1, by omega⟩
    have hfin2 (s : Fin (rcDim 𝕜)) : s = s₀ ∨ s = s₁ := by
      have hs2 : s.1 < 2 := hdim ▸ s.2
      by_cases hs0 : s.1 = 0
      · left; ext; exact hs0
      · right; ext; change s.1 = 1; omega
    exact
      { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ (u (i, s₀) : 𝕜) + (u (i, s₁) : 𝕜) * RCLike.I
        invFun := fun x ↦ WithLp.toLp 2 fun p ↦
          if p.2.1 = 0 then RCLike.re (x p.1) else RCLike.im (x p.1)
        map_add' := fun u v ↦ by ext i; simp only [PiLp.add_apply, RCLike.ofReal_add]; ring
        map_smul' := fun r u ↦ by
          ext i
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]; ring
        left_inv := fun u ↦ by
          ext ⟨i, s⟩
          rcases hfin2 s with rfl | rfl <;> simp [s₀, s₁, RCLike.I_re, himI]
        right_inv := fun x ↦ by ext i; simp [s₀, s₁, RCLike.re_add_im]
        norm_map' := fun u ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
            PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpair : (Finset.univ : Finset (Fin (rcDim 𝕜))) = {s₀, s₁} := by
            ext s; simp [hfin2 s]
          have hne : s₀ ≠ s₁ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [s₀, s₁] at hv; omega
          rw [hpair, Finset.sum_pair hne]
          dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          rw [RCLike.norm_sq_eq_def]
          simp [s₀, s₁, RCLike.I_re, himI, sq] }

private lemma real_inner_realProdEquivRCLike {𝕜 : Type*} [RCLike 𝕜] (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin m × Fin (rcDim 𝕜))) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪realProdEquivRCLike (𝕜 := 𝕜) m u,
      realProdEquivRCLike (𝕜 := 𝕜) m v⟫_𝕜 := by
  let ψ := realProdEquivRCLike (𝕜 := 𝕜) m
  have hpol : ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 = 2 * ⟪u, v⟫_ℝ := by
    rw [norm_add_sq_real]; ring
  have hpol_k : ‖ψ u + ψ v‖ ^ 2 - ‖ψ u‖ ^ 2 - ‖ψ v‖ ^ 2 = 2 * RCLike.re ⟪ψ u, ψ v⟫_𝕜 := by
    rw [norm_add_sq (𝕜 := 𝕜)]; ring
  have hnorm_sum : ‖ψ u + ψ v‖ ^ 2 - ‖ψ u‖ ^ 2 - ‖ψ v‖ ^ 2 =
      ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [← map_add, ψ.norm_map, ψ.norm_map, ψ.norm_map]
  linarith

private lemma map_coisometry_stdGaussian_local {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

private noncomputable def evalGaussianLin {𝕜 : Type*} [RCLike 𝕜] (D N : ℕ)
    (a : EuclideanSpace 𝕜 (Fin N)) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))) →L[ℝ]
      EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)) :=
  let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
  ψD.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (∑ j : Fin N, LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ a j • ψD (g j)
        map_add' := fun g₁ g₂ ↦ by
          change a j • ψD (g₁ j + g₂ j) = a j • ψD (g₁ j) + a j • ψD (g₂ j)
          rw [map_add, smul_add]
        map_smul' := fun r g ↦ by
          change a j • ψD (r • g j) = r • (a j • ψD (g j))
          rw [map_smul, smul_comm] })

private lemma map_evalGaussianLin_stdGaussian {𝕜 : Type*} [RCLike 𝕜] (D N : ℕ)
    (a : EuclideanSpace 𝕜 (Fin N)) (ha : ‖a‖ = 1) :
    (stdGaussian (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))))).map
      (evalGaussianLin D N a) =
      stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))) := by
  let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
  refine map_coisometry_stdGaussian_local (evalGaussianLin D N a) fun x ↦ ?_
  have hadj_eq : (evalGaussianLin D N a).adjoint x =
      WithLp.toLp 2 (fun j : Fin N ↦ ψD.symm (starRingEnd 𝕜 (a j) • ψD x)) := by
    apply ext_inner_left ℝ
    intro g
    have happly : evalGaussianLin D N a g = ψD.symm (∑ j : Fin N, a j • ψD (g j)) := by
      simp [evalGaussianLin, ψD]
    rw [ContinuousLinearMap.adjoint_inner_right, happly,
      real_inner_realProdEquivRCLike (𝕜 := 𝕜) D, ψD.apply_symm_apply, sum_inner, map_sum,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_realProdEquivRCLike (𝕜 := 𝕜) D, ψD.apply_symm_apply, inner_smul_left,
      inner_smul_right]
  rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp only [LinearIsometryEquiv.norm_map, norm_smul, RCLike.norm_conj, mul_pow,
    ← Finset.sum_mul, ← PiLp.norm_sq_eq_of_L2, ha, one_pow, one_mul]

private lemma bad_evalGaussianLin_prob_le {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {D N : ℕ}
    (B : EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)) →L[ℝ] F)
    {L η : ℝ} (hBL : ‖B‖ ≤ L) (hL : 0 < L) (hη : 0 < η)
    (a : EuclideanSpace 𝕜 (Fin N)) (ha : ‖a‖ = 1) :
    let ED := EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))
    let WN := PiLp 2 (fun _ : Fin N ↦ ED)
    let M := ∫ x : ED, ‖B x‖ ∂stdGaussian ED
    (stdGaussian WN).real {g : WN | η * M ≤ |‖B (evalGaussianLin D N a g)‖ - M|} ≤
      2 * exp (-2 * η ^ 2 * M ^ 2 / (π ^ 2 * L ^ 2)) := by
  intro ED WN M
  have hmap := map_evalGaussianLin_stdGaussian D N a ha
  have hmeas : MeasurableSet {x : ED | η * M ≤ |‖B x‖ - M|} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hreal : (stdGaussian WN).real {g : WN | η * M ≤ |‖B (evalGaussianLin D N a g)‖ - M|} =
      (stdGaussian ED).real {x : ED | η * M ≤ |‖B x‖ - M|} := by
    rw [← hmap, Measure.real, Measure.real,
      Measure.map_apply (evalGaussianLin D N a).measurable hmeas]
    rfl
  rw [hreal]
  exact TauCeti.Probability.measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le
    B hBL hL hη

private lemma norm_section_bounds_of_good {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {D N : ℕ}
    (A : EuclideanSpace 𝕜 (Fin D) →L[𝕜] F)
    (S₀ : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin D))
    (g : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))))
    (hS₀ : ∀ a, S₀ a = realProdEquivRCLike (𝕜 := 𝕜) D (evalGaussianLin D N a g))
    (N_sph : Finset (EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜))))
    {M η : ℝ} (hM : 0 < M) (hη_sixth : η ≤ 1 / 6)
    (hnear : ∀ w : EuclideanSpace 𝕜 (Fin N), ‖w‖ = 1 →
      ∃ v ∈ ((N_sph.image (realProdEquivRCLike (𝕜 := 𝕜) N)) : Set (EuclideanSpace 𝕜 (Fin N))),
        ‖w - v‖ < η)
    (hgood : ∀ u ∈ N_sph,
      ¬ η * M ≤ |‖A (realProdEquivRCLike (𝕜 := 𝕜) D
        (evalGaussianLin D N (realProdEquivRCLike (𝕜 := 𝕜) N u) g))‖ - M|) :
    (∀ a, (1 - 3 * η) * (M * ‖a‖) ≤ ‖A (S₀ a)‖) ∧
      ∀ a, ‖A (S₀ a)‖ ≤ (1 + 3 * η) * (M * ‖a‖) := by
  let ψN := realProdEquivRCLike (𝕜 := 𝕜) N
  let A_op : EuclideanSpace 𝕜 (Fin N) →L[𝕜] F := ((M⁻¹ : ℝ) : 𝕜) • (A.comp S₀)
  have hA_op_norm (a : EuclideanSpace 𝕜 (Fin N)) : ‖A_op a‖ = M⁻¹ * ‖A (S₀ a)‖ := by
    change ‖((M⁻¹ : ℝ) : 𝕜) • A (S₀ a)‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hM)]
  have hnet : ∀ v ∈ ((N_sph.image ψN) : Set (EuclideanSpace 𝕜 (Fin N))),
      1 - η < ‖A_op v‖ ∧ ‖A_op v‖ < 1 + η := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨u, huN, rfl⟩
    have hu := abs_sub_lt_iff.mp (lt_of_not_ge (hgood u huN))
    rw [hA_op_norm, hS₀ (ψN u)]
    exact ⟨(lt_inv_mul_iff₀ hM).mpr (by linarith), (inv_mul_lt_iff₀ hM).mpr (by linarith)⟩
  have hall := A_op.norm_apply_bounds_of_net hnear
    (fun v hv ↦ (hnet v hv).1) (fun v hv ↦ (hnet v hv).2) hη_sixth
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have h1 := hall.1 a
    rw [hA_op_norm, le_inv_mul_iff₀ hM] at h1
    linarith
  · have h2 := hall.2 a
    rw [hA_op_norm, inv_mul_le_iff₀ hM] at h2
    linarith

private lemma exists_simultaneous_section_rclike {𝕜 F₁ F₂ : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {D N : ℕ} (T₀ : EuclideanSpace 𝕜 (Fin D) →L[𝕜] F₁)
    (J : EuclideanSpace 𝕜 (Fin D) →L[𝕜] F₂)
    {L η : ℝ} (hL : 0 < L) (hη_pos : 0 < η) (hη_sixth : η ≤ 1 / 6)
    (hT₀_bound : ∀ x, ‖T₀ x‖ ≤ L * ‖x‖) (hJ_bound : ∀ x, ‖J x‖ ≤ L * ‖x‖)
    (N_sph : Finset (EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜))))
    (hNsph_sub : (N_sph : Set (EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜)))) ⊆ sphere 0 1)
    (hNsph_cov : IsCover ⟨η / 2, by positivity⟩
      (sphere (0 : EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜))) 1) N_sph)
    {p_tail : ℝ}
    (hp₀ : let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
      let M₀ := ∫ x, ‖T₀ (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
      0 < M₀ ∧ 2 * exp (-2 * η ^ 2 * M₀ ^ 2 / (π ^ 2 * L ^ 2)) ≤ p_tail)
    (hp₁ : let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
      let M₁ := ∫ x, ‖J (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
      0 < M₁ ∧ 2 * exp (-2 * η ^ 2 * M₁ ^ 2 / (π ^ 2 * L ^ 2)) ≤ p_tail)
    (hcard_prob : 2 * (N_sph.card : ℝ) * p_tail < 1) :
    let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
    let M₀ := ∫ x, ‖T₀ (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
    let M₁ := ∫ x, ‖J (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
    ∃ S₀ : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin D),
      (∀ a : EuclideanSpace 𝕜 (Fin N),
        (1 - 3 * η) * (M₀ * ‖a‖) ≤ ‖T₀ (S₀ a)‖ ∧ ‖T₀ (S₀ a)‖ ≤ (1 + 3 * η) * (M₀ * ‖a‖)) ∧
      (∀ a : EuclideanSpace 𝕜 (Fin N), (1 - 3 * η) * (M₁ * ‖a‖) ≤ ‖J (S₀ a)‖) := by
  let : NormedSpace ℝ F₁ := .restrictScalars ℝ 𝕜 F₁
  have : IsScalarTower ℝ 𝕜 F₁ := .restrictScalars ℝ 𝕜 F₁
  let : NormedSpace ℝ F₂ := .restrictScalars ℝ 𝕜 F₂
  have : IsScalarTower ℝ 𝕜 F₂ := .restrictScalars ℝ 𝕜 F₂
  let ED := EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))
  let KN := EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜))
  let WN := PiLp 2 (fun _ : Fin N ↦ ED)
  let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
  let ψN := realProdEquivRCLike (𝕜 := 𝕜) N
  let T₀_R : ED →L[ℝ] F₁ :=
    (T₀.restrictScalars ℝ).comp ψD.toContinuousLinearEquiv.toContinuousLinearMap
  let J_R : ED →L[ℝ] F₂ :=
    (J.restrictScalars ℝ).comp ψD.toContinuousLinearEquiv.toContinuousLinearMap
  have hT₀_R_norm : ‖T₀_R‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound _ hL.le fun x ↦ by
      change ‖T₀ (ψD x)‖ ≤ L * ‖x‖
      exact (hT₀_bound (ψD x)).trans_eq (by rw [ψD.norm_map])
  have hJ_R_norm : ‖J_R‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound _ hL.le fun x ↦ by
      change ‖J (ψD x)‖ ≤ L * ‖x‖
      exact (hJ_bound (ψD x)).trans_eq (by rw [ψD.norm_map])
  set M₀ : ℝ := ∫ x : ED, ‖T₀_R x‖ ∂stdGaussian ED
  set M₁ : ℝ := ∫ x : ED, ‖J_R x‖ ∂stdGaussian ED
  obtain ⟨hM₀_pos, hexp₀⟩ := hp₀
  obtain ⟨hM₁_pos, hexp₁⟩ := hp₁
  let badT : KN → Set WN := fun u ↦ {g | η * M₀ ≤ |‖T₀_R (evalGaussianLin D N (ψN u) g)‖ - M₀|}
  let badJ : KN → Set WN := fun u ↦ {g | η * M₁ ≤ |‖J_R (evalGaussianLin D N (ψN u) g)‖ - M₁|}
  have hbadT_prob (u : KN) (hu : u ∈ N_sph) : (stdGaussian WN).real (badT u) ≤ p_tail := by
    have hu1 : ‖ψN u‖ = 1 := by rw [ψN.norm_map]; exact mem_sphere_zero_iff_norm.mp (hNsph_sub hu)
    exact (bad_evalGaussianLin_prob_le T₀_R hT₀_R_norm hL hη_pos (ψN u) hu1).trans hexp₀
  have hbadJ_prob (u : KN) (hu : u ∈ N_sph) : (stdGaussian WN).real (badJ u) ≤ p_tail := by
    have hu1 : ‖ψN u‖ = 1 := by rw [ψN.norm_map]; exact mem_sphere_zero_iff_norm.mp (hNsph_sub hu)
    exact (bad_evalGaussianLin_prob_le J_R hJ_R_norm hL hη_pos (ψN u) hu1).trans hexp₁
  let Bad_sec : Set WN := (⋃ u ∈ N_sph, badT u) ∪ (⋃ u ∈ N_sph, badJ u)
  have hBad_sec_lt : (stdGaussian WN).real Bad_sec < 1 := by
    calc (stdGaussian WN).real Bad_sec
        ≤ (stdGaussian WN).real (⋃ u ∈ N_sph, badT u) +
            (stdGaussian WN).real (⋃ u ∈ N_sph, badJ u) := measureReal_union_le _ _
      _ ≤ (∑ u ∈ N_sph, (stdGaussian WN).real (badT u)) +
            ∑ u ∈ N_sph, (stdGaussian WN).real (badJ u) :=
          add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ _u ∈ N_sph, p_tail) + ∑ _u ∈ N_sph, p_tail :=
          add_le_add (Finset.sum_le_sum hbadT_prob) (Finset.sum_le_sum hbadJ_prob)
      _ = 2 * (N_sph.card : ℝ) * p_tail := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < 1 := hcard_prob
  have hcompl_ne : (univ \ Bad_sec).Nonempty := by
    by_contra hempty
    have hsub_univ : (univ : Set WN) ⊆ Bad_sec := fun g hg ↦ by
      by_contra hg'; exact hempty ⟨g, hg, hg'⟩
    have h1 : (1 : ℝ) ≤ (stdGaussian WN).real Bad_sec := by
      rw [← probReal_univ (μ := stdGaussian WN)]
      exact measureReal_mono hsub_univ
    linarith
  obtain ⟨g, -, hg_good⟩ := hcompl_ne
  simp only [Bad_sec, mem_union, mem_iUnion, not_or, not_exists] at hg_good
  let S₀ : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin D) :=
    ∑ j : Fin N, (EuclideanSpace.proj j).smulRight (ψD (g j))
  have hS₀_apply (a : EuclideanSpace 𝕜 (Fin N)) : S₀ a = ψD (evalGaussianLin D N a g) := by
    simp [S₀, evalGaussianLin, ψD]
  have hnear : ∀ w : EuclideanSpace 𝕜 (Fin N), ‖w‖ = 1 →
      ∃ v ∈ ((N_sph.image ψN) : Set (EuclideanSpace 𝕜 (Fin N))), ‖w - v‖ < η := by
    intro w hw
    have hw₀ : ‖ψN.symm w‖ = 1 := by rw [ψN.symm.norm_map, hw]
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp hNsph_cov
      (mem_sphere_zero_iff_norm.mpr hw₀)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨u, huN, hwu⟩ := hw_cov
    refine ⟨ψN u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huN), ?_⟩
    calc ‖w - ψN u‖ = ‖ψN (ψN.symm w - u)‖ := by rw [map_sub, ψN.apply_symm_apply]
      _ = ‖ψN.symm w - u‖ := ψN.norm_map _
      _ ≤ η / 2 := hwu
      _ < η := by linarith
  have hT_all := norm_section_bounds_of_good T₀ S₀ g hS₀_apply N_sph hM₀_pos hη_sixth hnear
    hg_good.1
  have hQ_all := norm_section_bounds_of_good J S₀ g hS₀_apply N_sph hM₁_pos hη_sixth hnear
    hg_good.2
  exact ⟨S₀, fun a ↦ ⟨hT_all.1 a, hT_all.2 a⟩, hQ_all.1⟩

private lemma quotient_norm_le_add_mem {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (E : Submodule 𝕜 X) (v e : X) (he : e ∈ E) :
    ‖(Submodule.Quotient.mk v : X ⧸ E)‖ ≤ ‖v + e‖ := by
  have heq : (Submodule.Quotient.mk v : X ⧸ E) = Submodule.Quotient.mk (v + e) := by
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero E).mpr he, add_zero]
  rw [heq]
  exact Submodule.Quotient.norm_mk_le E (v + e)

private lemma le_quotient_norm_of_forall_mem {𝕜 X : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (E : Submodule 𝕜 X) (v : X) {B : ℝ}
    (h : ∀ e ∈ E, B ≤ ‖v + e‖) :
    B ≤ ‖(Submodule.Quotient.mk v : X ⧸ E)‖ := by
  by_contra! hlt
  obtain ⟨m, hm_eq, hm_lt⟩ := Submodule.Quotient.norm_mk_lt (S := E)
    (Submodule.Quotient.mk v) (sub_pos.mpr hlt)
  have hge := h (m - v) ((Submodule.Quotient.eq E).mp hm_eq)
  rw [add_sub_cancel] at hge
  linarith

private lemma lipschitzWith_norm_apply_add {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {L : ℝ≥0} (hA : ‖A‖ ≤ L) (e₀ : F) :
    LipschitzWith L (fun x : E ↦ ‖A x + e₀‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (A x + e₀) - (A y + e₀) = A (x - y) by rw [map_sub]; abel]
    exact A.le_of_opNorm_le hA (x - y)

private lemma quotient_gaussian_mean_lower_bound {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E]
    {D : ℕ} (T₀ : EuclideanSpace 𝕜 (Fin D) →L[𝕜] X)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 16)
    (hT₀_up : ∀ x, ‖T₀ x‖ ≤ (1 + η) * ‖x‖)
    (N₁ : Finset E)
    (hN₁_cov : let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
      IsCover ⟨η / 4, by positivity⟩ (closedBall (0 : E) 1) N₁)
    {p_tail : ℝ}
    (hp₀ : let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
      let M₀ := ∫ x, ‖T₀ (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
      0 < M₀ ∧ 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail)
    (hcard_prob : ((N₁.card : ℝ) + 1) * p_tail ≤ η) :
    let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
    let M₀ := ∫ x, ‖T₀ (ψD x)‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜)))
    let q : X →L[𝕜] X ⧸ E :=
      E.mkQ.mkContinuous 1 fun x ↦ by simpa [one_mul] using Submodule.Quotient.norm_mk_le E x
    (1 - 3 * η) * M₀ ≤
      ∫ x, ‖q (T₀ (ψD x))‖ ∂stdGaussian (EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))) := by
  have : IsClosed (E : Set X) := E.isClosed_of_finiteDimensional
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ (X ⧸ E) := .restrictScalars ℝ 𝕜 (X ⧸ E)
  have : IsScalarTower ℝ 𝕜 (X ⧸ E) := .restrictScalars ℝ 𝕜 (X ⧸ E)
  let ED := EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))
  let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
  let q : X →L[𝕜] X ⧸ E :=
    E.mkQ.mkContinuous 1 fun x ↦ by simpa [one_mul] using Submodule.Quotient.norm_mk_le E x
  let T₀_R : ED →L[ℝ] X :=
    (T₀.restrictScalars ℝ).comp ψD.toContinuousLinearEquiv.toContinuousLinearMap
  let J_R : ED →L[ℝ] X ⧸ E :=
    ((q.comp T₀).restrictScalars ℝ).comp ψD.toContinuousLinearEquiv.toContinuousLinearMap
  let Lnn : ℝ≥0 := ⟨1 + η, by positivity⟩
  have hLnn_pos : 0 < Lnn := NNReal.coe_pos.mp (show (0 : ℝ) < 1 + η by positivity)
  have hT₀_R_norm : ‖T₀_R‖ ≤ Lnn :=
    ContinuousLinearMap.opNorm_le_bound _ Lnn.2 fun x ↦ by
      change ‖T₀ (ψD x)‖ ≤ (1 + η) * ‖x‖
      exact (hT₀_up (ψD x)).trans_eq (by rw [ψD.norm_map])
  have hJ_R_norm : ‖J_R‖ ≤ Lnn :=
    ContinuousLinearMap.opNorm_le_bound _ Lnn.2 fun x ↦ by
      change ‖q (T₀ (ψD x))‖ ≤ (1 + η) * ‖x‖
      exact (Submodule.Quotient.norm_mk_le E (T₀ (ψD x))).trans
        ((hT₀_up (ψD x)).trans_eq (by rw [ψD.norm_map]))
  have hint_T₀ : Integrable (fun x : ED ↦ ‖T₀_R x‖) (stdGaussian ED) := by
    simpa [add_zero] using (lipschitzWith_norm_apply_add T₀_R hT₀_R_norm 0).integrable_stdGaussian
  have hint_J : Integrable (fun x : ED ↦ ‖J_R x‖) (stdGaussian ED) := by
    simpa [add_zero] using (lipschitzWith_norm_apply_add J_R hJ_R_norm 0).integrable_stdGaussian
  set M₀ : ℝ := ∫ x : ED, ‖T₀_R x‖ ∂stdGaussian ED
  set M₁ : ℝ := ∫ x : ED, ‖J_R x‖ ∂stdGaussian ED
  have hM₀_pos : 0 < M₀ := hp₀.1
  have hexp_M₀_le : 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail := hp₀.2
  have hneg_map : (stdGaussian ED).map (-ContinuousLinearMap.id ℝ ED) = stdGaussian ED := by
    refine map_coisometry_stdGaussian_local (-ContinuousLinearMap.id ℝ ED) fun x ↦ ?_
    rw [map_neg, ContinuousLinearMap.adjoint_id, neg_apply,
      ContinuousLinearMap.id_apply, norm_neg]
  have hshift_mean (e₀ : X) : M₀ ≤ ∫ x : ED, ‖T₀_R x + e₀‖ ∂stdGaussian ED := by
    have hlip := lipschitzWith_norm_apply_add T₀_R hT₀_R_norm e₀
    have hint_shift := hlip.integrable_stdGaussian
    have hlip_neg : LipschitzWith Lnn (fun x : ED ↦ ‖(-T₀_R) x + e₀‖) :=
      lipschitzWith_norm_apply_add (-T₀_R) (by simpa using hT₀_R_norm) e₀
    have hint_neg : Integrable (fun x : ED ↦ ‖T₀_R (-x) + e₀‖) (stdGaussian ED) := by
      simpa using hlip_neg.integrable_stdGaussian
    have hsym_int : (∫ x : ED, ‖T₀_R (-x) + e₀‖ ∂stdGaussian ED) =
        ∫ x : ED, ‖T₀_R x + e₀‖ ∂stdGaussian ED := by
      have hm := integral_map (μ := stdGaussian ED)
        (-ContinuousLinearMap.id ℝ ED).continuous.aemeasurable hlip.continuous.aestronglyMeasurable
      rw [hneg_map] at hm
      exact hm.symm
    have hpt (x : ED) : ‖T₀_R x‖ ≤ (1 / 2 : ℝ) * (‖T₀_R x + e₀‖ + ‖T₀_R (-x) + e₀‖) := by
      have heq : (2 : ℝ) • T₀_R x = (T₀_R x + e₀) - (T₀_R (-x) + e₀) := by
        rw [map_neg, two_smul]; abel
      have htri := norm_sub_le (T₀_R x + e₀) (T₀_R (-x) + e₀)
      rw [← heq, norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num] at htri
      linarith
    calc M₀ ≤ ∫ x : ED, (1 / 2 : ℝ) * (‖T₀_R x + e₀‖ + ‖T₀_R (-x) + e₀‖) ∂stdGaussian ED :=
          integral_mono hint_T₀ ((hint_shift.add hint_neg).const_mul _) hpt
      _ = (1 / 2 : ℝ) * ((∫ x, ‖T₀_R x + e₀‖ ∂stdGaussian ED) +
            ∫ x, ‖T₀_R (-x) + e₀‖ ∂stdGaussian ED) := by
          rw [integral_const_mul, integral_add hint_shift hint_neg]
      _ = ∫ x : ED, ‖T₀_R x + e₀‖ ∂stdGaussian ED := by rw [hsym_int]; ring
  let bad₀ : Set ED := {x | 2 * M₀ < ‖T₀_R x‖}
  let badZ : E → Set ED := fun z ↦ {x | ‖T₀_R x + (4 * M₀) • (z : X)‖ ≤ (1 - η) * M₀}
  have hbad₀_prob : (stdGaussian ED).real bad₀ ≤ p_tail := by
    have hsub : bad₀ ⊆ {x : ED | η * M₀ ≤ |‖T₀_R x‖ - M₀|} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq] at hx ⊢
      exact (mul_le_of_le_one_left hM₀_pos.le (by linarith)).trans
        ((show M₀ ≤ ‖T₀_R x‖ - M₀ by linarith).trans (le_abs_self _))
    calc (stdGaussian ED).real bad₀
        ≤ (stdGaussian ED).real {x : ED | η * M₀ ≤ |‖T₀_R x‖ - M₀|} := measureReal_mono hsub
      _ ≤ 2 * exp (-2 * η ^ 2 * M₀ ^ 2 / (π ^ 2 * (1 + η) ^ 2)) :=
          TauCeti.Probability.measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le
            T₀_R hT₀_R_norm (by positivity) hη_pos
      _ = 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (1 + η) ^ 2)) := by congr 2; ring
      _ ≤ p_tail := hexp_M₀_le
  have hbadZ_prob (z : E) : (stdGaussian ED).real (badZ z) ≤ p_tail := by
    set e_z : X := (4 * M₀) • (z : X)
    have hlip := lipschitzWith_norm_apply_add T₀_R hT₀_R_norm e_z
    have hmean := hshift_mean e_z
    have hsub : badZ z ⊆
        {x : ED | η * M₀ ≤ |‖T₀_R x + e_z‖ - ∫ y, ‖T₀_R y + e_z‖ ∂stdGaussian ED|} :=
      fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        calc η * M₀ ≤ (∫ y, ‖T₀_R y + e_z‖ ∂stdGaussian ED) - ‖T₀_R x + e_z‖ := by linarith
          _ ≤ |(∫ y, ‖T₀_R y + e_z‖ ∂stdGaussian ED) - ‖T₀_R x + e_z‖| := le_abs_self _
          _ = |‖T₀_R x + e_z‖ - ∫ y, ‖T₀_R y + e_z‖ ∂stdGaussian ED| := abs_sub_comm _ _
    calc (stdGaussian ED).real (badZ z)
        ≤ (stdGaussian ED).real
            {x : ED | η * M₀ ≤ |‖T₀_R x + e_z‖ - ∫ y, ‖T₀_R y + e_z‖ ∂stdGaussian ED|} :=
          measureReal_mono hsub
      _ ≤ 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (Lnn : ℝ) ^ 2)) :=
          TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
            hlip hLnn_pos (by positivity)
      _ ≤ p_tail := hexp_M₀_le
  let Bad_quot : Set ED := bad₀ ∪ ⋃ z ∈ N₁, badZ z
  have hBad_quot_meas : MeasurableSet Bad_quot :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet.union
      (Finset.measurableSet_biUnion N₁ fun z _ ↦
        (isClosed_le (by fun_prop) continuous_const).measurableSet)
  have hBad_quot_prob : (stdGaussian ED).real Bad_quot ≤ η :=
    calc (stdGaussian ED).real Bad_quot
        ≤ (stdGaussian ED).real bad₀ + (stdGaussian ED).real (⋃ z ∈ N₁, badZ z) :=
          measureReal_union_le _ _
      _ ≤ p_tail + ∑ z ∈ N₁, (stdGaussian ED).real (badZ z) :=
          add_le_add hbad₀_prob (measureReal_biUnion_finset_le N₁ badZ)
      _ ≤ p_tail + ∑ _z ∈ N₁, p_tail :=
          add_le_add le_rfl (Finset.sum_le_sum fun z _ ↦ hbadZ_prob z)
      _ = ((N₁.card : ℝ) + 1) * p_tail := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ η := hcard_prob
  have hgood_quot (x : ED) (hx : x ∈ Bad_quotᶜ) : (1 - 2 * η) * M₀ ≤ ‖J_R x‖ := by
    simp only [Bad_quot, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hx
    have hx₀ : ‖T₀_R x‖ ≤ 2 * M₀ := not_lt.mp hx.1
    have hxZ : ∀ z ∈ N₁, (1 - η) * M₀ < ‖T₀_R x + (4 * M₀) • (z : X)‖ := fun z hz ↦
      not_le.mp (hx.2 z hz)
    refine le_quotient_norm_of_forall_mem E (T₀ (ψD x)) fun e he ↦ ?_
    change (1 - 2 * η) * M₀ ≤ ‖T₀_R x + e‖
    by_cases he_big : 4 * M₀ < ‖e‖
    · have htri : ‖e‖ ≤ ‖T₀_R x + e‖ + ‖T₀_R x‖ := by
        calc ‖e‖ = ‖(T₀_R x + e) - T₀_R x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖T₀_R x + e‖ + ‖T₀_R x‖ := norm_sub_le _ _
      nlinarith
    · push Not at he_big
      let yE : E := (4 * M₀)⁻¹ • ⟨e, he⟩
      have hyE_mem : yE ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
        change ‖(4 * M₀)⁻¹ • e‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
      have hcov := isCover_iff_subset_iUnion_closedBall.mp hN₁_cov hyE_mem
      simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hcov
      obtain ⟨z, hzN₁, hyz⟩ := hcov
      change ‖yE - z‖ ≤ η / 4 at hyz
      have hdiff : ‖e - (4 * M₀) • (z : X)‖ ≤ η * M₀ := by
        have heq : e - (4 * M₀) • (z : X) = (4 * M₀) • ((yE - z : E) : X) := by
          simp only [Submodule.coe_sub, smul_sub]
          change e - (4 * M₀) • (z : X) = (4 * M₀) • ((4 * M₀)⁻¹ • e) - (4 * M₀) • (z : X)
          rw [smul_inv_smul₀ (by positivity)]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), Submodule.norm_coe]
        calc (4 * M₀) * ‖yE - z‖ ≤ (4 * M₀) * (η / 4) :=
              mul_le_mul_of_nonneg_left hyz (by positivity)
          _ = η * M₀ := by ring
      have htri : ‖T₀_R x + (4 * M₀) • (z : X)‖ ≤
          ‖T₀_R x + e‖ + ‖e - (4 * M₀) • (z : X)‖ := by
        calc ‖T₀_R x + (4 * M₀) • (z : X)‖
            = ‖(T₀_R x + e) - (e - (4 * M₀) • (z : X))‖ := by abel_nf
          _ ≤ ‖T₀_R x + e‖ + ‖e - (4 * M₀) • (z : X)‖ := norm_sub_le _ _
      linarith [hxZ z hzN₁]
  have hcompl_prob : 1 - η ≤ (stdGaussian ED).real Bad_quotᶜ := by
    have hprob_compl : (stdGaussian ED).real Bad_quotᶜ =
        1 - (stdGaussian ED).real Bad_quot := by
      rw [measureReal_compl hBad_quot_meas, probReal_univ]
    linarith
  have hint_on : (∫ x in Bad_quotᶜ, (1 - 2 * η) * M₀ ∂stdGaussian ED) ≤
      ∫ x in Bad_quotᶜ, ‖J_R x‖ ∂stdGaussian ED :=
    setIntegral_mono_on integrableOn_const hint_J.integrableOn hBad_quot_meas.compl hgood_quot
  have hset_le : (∫ x in Bad_quotᶜ, ‖J_R x‖ ∂stdGaussian ED) ≤ M₁ :=
    setIntegral_le_integral hint_J (Eventually.of_forall fun _ ↦ norm_nonneg _)
  rw [setIntegral_const, smul_eq_mul] at hint_on
  calc (1 - 3 * η) * M₀ ≤ (1 - η) * ((1 - 2 * η) * M₀) := by nlinarith
    _ ≤ (stdGaussian ED).real Bad_quotᶜ * ((1 - 2 * η) * M₀) :=
        mul_le_mul_of_nonneg_right hcompl_prob (by nlinarith)
    _ ≤ M₁ := hint_on.trans hset_le

private lemma tendsto_exp_neg_const_mul_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun D : ℕ ↦ exp (-(c * log (D : ℝ)))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop hc (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Simultaneous Quotient-Dvoretzky theorem.** Let `X` be an infinite-dimensional normed space
over `𝕜` (`ℝ` or `ℂ`), `E : Submodule 𝕜 X` a finite-dimensional subspace,
`f : Fin K → StrongDual 𝕜 X` a finite family of continuous linear functionals, `N : ℕ`, and
`0 < δ < 1`. There exists a continuous linear map `T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X` such that
`f k (T a) = 0` for all `k` and `a`, `(1 - δ) * ‖a‖ ≤ ‖T a‖ ≤ (1 + δ) * ‖a‖` for all `a`, and
`(1 - δ) * ‖a‖ ≤ ‖T a + e‖` for all `a` and `e ∈ E`. -/
theorem exists_quotient_dvoretzky_embedding
    (hX : ¬ FiniteDimensional 𝕜 X) (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E]
    {K : ℕ} (f : Fin K → StrongDual 𝕜 X) (N : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X,
      (∀ (k : Fin K) (a : EuclideanSpace 𝕜 (Fin N)), f k (T a) = 0) ∧
      (∀ a : EuclideanSpace 𝕜 (Fin N), (1 - δ) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + δ) * ‖a‖) ∧
      (∀ (a : EuclideanSpace 𝕜 (Fin N)) (e : X), e ∈ E → (1 - δ) * ‖a‖ ≤ ‖T a + e‖) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨0, fun _ _ ↦ by simp, fun a ↦ ?_, fun a _ _ ↦ ?_⟩ <;>
      · have ha : a = 0 := Subsingleton.elim a 0; simp [ha]
  let W : Submodule 𝕜 X := ⨅ k : Fin K, LinearMap.ker (f k : X →ₗ[𝕜] 𝕜)
  have hW : ¬ FiniteDimensional 𝕜 W := not_finiteDimensional_iInf_ker hX f
  set η : ℝ := δ / 16
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 16 := by dsimp [η]; linarith
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ 𝕜 E
  let εE : ℝ≥0 := ⟨η / 4, by positivity⟩
  have hεE : εE ≠ 0 := NNReal.coe_ne_zero.mp (show η / 4 ≠ 0 by positivity)
  obtain ⟨N₁, -, hN₁_cov, _⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (E := E) (x := 0) (r := 1) hεE subset_rfl
  let KN := EuclideanSpace ℝ (Fin N × Fin (rcDim 𝕜))
  let εS : ℝ≥0 := ⟨η / 2, by positivity⟩
  have hεS : εS ≠ 0 := NNReal.coe_ne_zero.mp (show η / 2 ≠ 0 by positivity)
  obtain ⟨N_sph, hNsph_sub, hNsph_cov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := KN) hεS
  let q : X →L[𝕜] X ⧸ E :=
    E.mkQ.mkContinuous 1 fun x ↦ by simpa [one_mul] using Submodule.Quotient.norm_mk_le E x
  set c_exp : ℝ := η ^ 2 / (2048 * π ^ 2 * (1 + η) ^ 2)
  have hlim_exp := tendsto_exp_neg_const_mul_log_atTop (show 0 < c_exp by positivity)
  have hev1 : ∀ᶠ D : ℕ in atTop,
      ((N₁.card : ℝ) + 1) * (2 * exp (-(c_exp * log (D : ℝ)))) < η := by
    have h0 := ((hlim_exp.const_mul 2).const_mul ((N₁.card : ℝ) + 1))
    rw [mul_zero, mul_zero] at h0
    exact h0.eventually (gt_mem_nhds hη_pos)
  have hev2 : ∀ᶠ D : ℕ in atTop,
      2 * (N_sph.card : ℝ) * (2 * exp (-(c_exp * log (D : ℝ)))) < 1 := by
    have h0 := ((hlim_exp.const_mul 2).const_mul (2 * (N_sph.card : ℝ)))
    rw [mul_zero, mul_zero] at h0
    exact h0.eventually (gt_mem_nhds one_pos)
  obtain ⟨D, ⟨hD1, hD2⟩, hD_ge⟩ := (hev1.and hev2 |>.and (eventually_ge_atTop 2)).exists
  obtain ⟨T_W, hT_W⟩ := TauCeti.exists_almost_euclidean_embedding_rclike hW D hη_pos
  let T₀ : EuclideanSpace 𝕜 (Fin D) →L[𝕜] X := W.subtypeL.comp T_W
  have hT₀_W (k : Fin K) (x : EuclideanSpace 𝕜 (Fin D)) : f k (T₀ x) = 0 :=
    (Submodule.mem_iInf _).mp (T_W x).2 k
  have hT₀_bounds (x : EuclideanSpace 𝕜 (Fin D)) :
      (1 - η) * ‖x‖ ≤ ‖T₀ x‖ ∧ ‖T₀ x‖ ≤ (1 + η) * ‖x‖ := by
    simpa [T₀, Submodule.subtypeL_apply, Submodule.norm_coe] using hT_W x
  let J : EuclideanSpace 𝕜 (Fin D) →L[𝕜] X ⧸ E := q.comp T₀
  have hJ_bound (x : EuclideanSpace 𝕜 (Fin D)) : ‖J x‖ ≤ (1 + η) * ‖x‖ :=
    (Submodule.Quotient.norm_mk_le E (T₀ x)).trans (hT₀_bounds x).2
  let ED := EuclideanSpace ℝ (Fin D × Fin (rcDim 𝕜))
  let ψD := realProdEquivRCLike (𝕜 := 𝕜) D
  set M_id : ℝ := ∫ x : ED, ‖x‖ ∂stdGaussian ED
  set M₀ : ℝ := ∫ x : ED, ‖T₀ (ψD x)‖ ∂stdGaussian ED
  set M₁ : ℝ := ∫ x : ED, ‖J (ψD x)‖ ∂stdGaussian ED
  have hrc_pos : 1 ≤ rcDim 𝕜 := by
    classical dsimp [rcDim]; split_ifs <;> omega
  have hfin_ge : D ≤ finrank ℝ ED := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right D hrc_pos
  have : Nonempty (Fin D × Fin (rcDim 𝕜)) :=
    ⟨(⟨0, by omega⟩, ⟨0, lt_of_lt_of_le zero_lt_one hrc_pos⟩)⟩
  have hMid_ge : √(log (D : ℝ)) / 32 ≤ M_id := by
    let bED := EuclideanSpace.basisFun (Fin D × Fin (rcDim 𝕜)) ℝ
    have h1 :=
      (LinearMap.id : ED →ₗ[ℝ] ED).mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian
        bED zero_le_one (fun i ↦ (bED.orthonormal.1 i).ge)
    have hlog_le : log (D : ℝ) ≤ log (finrank ℝ ED : ℝ) :=
      log_le_log (by positivity) (Nat.cast_le.mpr hfin_ge)
    have hsqrt_le : √(log (D : ℝ)) / 32 ≤ 1 * √(log (finrank ℝ ED : ℝ)) / 32 := by
      rw [one_mul]; gcongr
    exact hsqrt_le.trans (by simpa [M_id] using h1)
  have hlogD_pos : 0 < log (D : ℝ) := log_pos (by exact_mod_cast (show 1 < D by omega))
  have hMid_pos : 0 < M_id := lt_of_lt_of_le (by positivity) hMid_ge
  have hMid_sq : log (D : ℝ) / 1024 ≤ M_id ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hMid_ge 2
    rwa [div_pow, sq_sqrt hlogD_pos.le, show (32 : ℝ) ^ 2 = 1024 by norm_num] at hsq
  have hint_norm : Integrable (fun x : ED ↦ ‖x‖) (stdGaussian ED) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      exact abs_norm_sub_norm_le x y).integrable_stdGaussian
  have hint_T₀ : Integrable (fun x : ED ↦ ‖T₀ (ψD x)‖) (stdGaussian ED) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1 + η, by positivity⟩) fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub T₀ (ψD x) (ψD y), ← map_sub ψD x y]
      exact (hT₀_bounds (ψD (x - y))).2.trans_eq
        (by rw [ψD.norm_map]; rfl)).integrable_stdGaussian
  have hM₀_low : (1 - η) * M_id ≤ M₀ := by
    rw [← integral_const_mul]
    exact integral_mono (hint_norm.const_mul _) hint_T₀ fun x ↦ by
      simpa [ψD.norm_map] using (hT₀_bounds (ψD x)).1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (mul_pos (by linarith) hMid_pos) hM₀_low
  set p_tail : ℝ := 2 * exp (-(c_exp * log (D : ℝ)))
  have hexp_bound (M : ℝ) (hM_half : M_id / 2 ≤ M) :
      2 * exp (-2 * η ^ 2 * M ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail := by
    dsimp [p_tail]
    gcongr
    have hM_sq : log (D : ℝ) / 4096 ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hM_half 2
      linarith
    have hc_le : c_exp * log (D : ℝ) ≤ 2 * η ^ 2 * M ^ 2 / (π ^ 2 * (1 + η) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hM_sq
        (show 0 ≤ 2 * η ^ 2 / (π ^ 2 * (1 + η) ^ 2) by positivity)
      have hlhs : (2 * η ^ 2 / (π ^ 2 * (1 + η) ^ 2)) * (log (D : ℝ) / 4096) =
          c_exp * log (D : ℝ) := by
        dsimp [c_exp]
        have hπ_ne : π ^ 2 ≠ 0 := (sq_pos_of_pos pi_pos).ne'
        have h1η_ne : (1 + η) ^ 2 ≠ 0 := by positivity
        field_simp [hπ_ne, h1η_ne]
        ring
      have hrhs : (2 * η ^ 2 / (π ^ 2 * (1 + η) ^ 2)) * M ^ 2 =
          2 * η ^ 2 * M ^ 2 / (π ^ 2 * (1 + η) ^ 2) := by ring
      linarith
    linarith [show -2 * η ^ 2 * M ^ 2 / (π ^ 2 * (1 + η) ^ 2) =
      -(2 * η ^ 2 * M ^ 2 / (π ^ 2 * (1 + η) ^ 2)) by ring]
  have hexp₀ : 2 * exp (-2 * η ^ 2 * M₀ ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail :=
    hexp_bound M₀ (by nlinarith)
  have hexp₀' : 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail :=
    (show 2 * exp (-2 * (η * M₀) ^ 2 / (π ^ 2 * (1 + η) ^ 2)) =
      2 * exp (-2 * η ^ 2 * M₀ ^ 2 / (π ^ 2 * (1 + η) ^ 2)) by congr 2; ring).trans_le hexp₀
  have hM₁_low : (1 - 3 * η) * M₀ ≤ M₁ :=
    quotient_gaussian_mean_lower_bound E T₀ hη_pos hη_lt (fun x ↦ (hT₀_bounds x).2)
      N₁ hN₁_cov ⟨hM₀_pos, hexp₀'⟩ hD1.le
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (mul_pos (by linarith) hM₀_pos) hM₁_low
  have hexp₁ : 2 * exp (-2 * η ^ 2 * M₁ ^ 2 / (π ^ 2 * (1 + η) ^ 2)) ≤ p_tail :=
    hexp_bound M₁ (by
      have h1 : (1 - 3 * η) * ((1 - η) * M_id) ≤ M₁ :=
        (mul_le_mul_of_nonneg_left hM₀_low (by linarith)).trans hM₁_low
      nlinarith)
  obtain ⟨S₀, hS₀_T, hS₀_J⟩ := exists_simultaneous_section_rclike T₀ J
    (show 0 < 1 + η by positivity) hη_pos (by linarith)
    (fun x ↦ (hT₀_bounds x).2) hJ_bound N_sph hNsph_sub hNsph_cov
    ⟨hM₀_pos, hexp₀⟩ ⟨hM₁_pos, hexp₁⟩ hD2
  let T : EuclideanSpace 𝕜 (Fin N) →L[𝕜] X := ((M₀⁻¹ : ℝ) : 𝕜) • (T₀.comp S₀)
  have hTa_norm (a : EuclideanSpace 𝕜 (Fin N)) : ‖T a‖ = M₀⁻¹ * ‖T₀ (S₀ a)‖ := by
    change ‖((M₀⁻¹ : ℝ) : 𝕜) • T₀ (S₀ a)‖ = _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hM₀_pos)]
  refine ⟨T, fun k a ↦ ?_, fun a ↦ ⟨?_, ?_⟩, fun a e he ↦ ?_⟩
  · change f k (((M₀⁻¹ : ℝ) : 𝕜) • T₀ (S₀ a)) = 0
    rw [map_smul, hT₀_W k (S₀ a), smul_zero]
  · rw [hTa_norm a, le_inv_mul_iff₀ hM₀_pos]
    calc M₀ * ((1 - δ) * ‖a‖) ≤ M₀ * ((1 - 3 * η) * ‖a‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by dsimp [η]; linarith) (norm_nonneg a)) hM₀_pos.le
      _ = (1 - 3 * η) * (M₀ * ‖a‖) := by ring
      _ ≤ ‖T₀ (S₀ a)‖ := (hS₀_T a).1
  · rw [hTa_norm a, inv_mul_le_iff₀ hM₀_pos]
    calc ‖T₀ (S₀ a)‖ ≤ (1 + 3 * η) * (M₀ * ‖a‖) := (hS₀_T a).2
      _ = M₀ * ((1 + 3 * η) * ‖a‖) := by ring
      _ ≤ M₀ * ((1 + δ) * ‖a‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by dsimp [η]; linarith) (norm_nonneg a)) hM₀_pos.le
  · have hqT : ‖q (T a)‖ = M₀⁻¹ * ‖J (S₀ a)‖ := by
      change ‖((M₀⁻¹ : ℝ) : 𝕜) • J (S₀ a)‖ = _
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hM₀_pos)]
    calc (1 - δ) * ‖a‖
        ≤ (1 - 3 * η) * (1 - 3 * η) * ‖a‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [η]; nlinarith) (norm_nonneg a)
      _ ≤ M₀⁻¹ * ((1 - 3 * η) * (M₁ * ‖a‖)) := by
          rw [le_inv_mul_iff₀ hM₀_pos]
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM₁_low (norm_nonneg a)) (show 0 ≤ 1 - 3 * η by linarith)
          linarith
      _ ≤ M₀⁻¹ * ‖J (S₀ a)‖ :=
          mul_le_mul_of_nonneg_left (hS₀_J a) (inv_nonneg.mpr hM₀_pos.le)
      _ = ‖q (T a)‖ := hqT.symm
      _ ≤ ‖T a + e‖ := quotient_norm_le_add_mem E (T a) e he

end QuotientDvoretzky

end Papers.arxiv_2406_16467
