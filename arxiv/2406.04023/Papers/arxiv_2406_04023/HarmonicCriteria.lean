module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2406_04023.Defs
public import Papers.arxiv_2406_04023.GegenbauerBasis
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Harmonic Criteria and Fully Even Harmonic Polynomials

Formalizes Section 2 (`\label{FH}`, `\label{HA}`, `\label{AAAC}`, and `\label{ABBB}`) of Béla
Bajnok, *Orbits of the hyperoctahedral group as Euclidean designs* (`arXiv:2406.04023`, lines
459–595):

1. **Neumaier–Seidel harmonic criterion (`\label{FH}`, `prop_FH`)**:
   characterizes Euclidean $t$-designs via the vanishing of weighted moments
   $\sum_{x \in \mathcal{X}} w(x) \|x\|^{2s_1} f(x) = 0$ on homogeneous harmonic polynomials
   $f \in \mathrm{Harm}_s(\mathbb{R}^n)$ for $1 \le s \le t - 2s_1$.
2. **Fully even and partially odd harmonics (`\label{HA}`, `prop_HA`, `\label{AAAC}`,
   `finrank_fEvenHarm`, `\label{ABBB}`, `prop_ABBB`)**:
   decomposes the Gegenbauer basis $\Phi_s^n$ (`GegenbauerBasis.lean`) under coordinate
   hyperplane reflections $\rho_i$, determines the basis $\mathrm{FEven}\Phi_s^n$ and dimension
   $\binom{n + s/2 - 2}{n - 2}$ of $\mathrm{FEvenHarm}_s(\mathbb{R}^n)$, and reduces the
   Euclidean design equations for fully symmetric weighted sets to even-degree fully even
   harmonics.

## Main declarations

* `Papers.«arxiv-2406.04023».prop_FH`
* `Papers.«arxiv-2406.04023».polyActOrtho`, `Papers.«arxiv-2406.04023».polyCoordRefl`,
  `Papers.«arxiv-2406.04023».polyCoordTransp`
* `Papers.«arxiv-2406.04023».IsFullyEvenPoly`, `Papers.«arxiv-2406.04023».IsPartiallyOddPoly`,
  `Papers.«arxiv-2406.04023».FEvenHarm`, `Papers.«arxiv-2406.04023».POddHarm`,
  `Papers.«arxiv-2406.04023».basisFEvenHarm`, `Papers.«arxiv-2406.04023».prop_HA`,
  `Papers.«arxiv-2406.04023».finrank_fEvenHarm`, `Papers.«arxiv-2406.04023».prop_ABBB`

## Source correspondence

* `main.tex`:
  * Section 2 (`\label{FH}`): `prop_FH`.
  * Section 2 (`\label{HA}`, `\label{AAAC}`, `\label{ABBB}`): `IsFullyEvenPoly`,
    `IsPartiallyOddPoly`, `FEvenHarm`, `POddHarm`, `basisFEvenHarm`, `prop_HA`,
    `finrank_fEvenHarm`, `prop_ABBB`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory Metric MvPolynomial ProbabilityTheory TauCeti TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

/-! ### 1. Neumaier–Seidel Harmonic Criterion -/

private lemma evalVec_normSq_pow_mul {n s₁ : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (normSq (Fin n) ℝ ^ s₁ * h) x = ‖x‖ ^ (2 * s₁) * evalVec h x := by
  rw [evalVec_mul, evalVec_def, map_pow, eval_normSq, ← EuclideanSpace.real_norm_sq_eq,
    ← pow_mul, evalVec_def]

private lemma sphereAverage_normSq_pow_mul_zero {n s₁ : ℕ} [Nonempty (Fin n)] (c : ℝ) (r : ℝ) :
    sphereAverage r (normSq (Fin n) ℝ ^ s₁ * C c) = r ^ (2 * s₁) * c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hhom : (normSq (Fin n) ℝ ^ s₁ * C c).IsHomogeneous (2 * s₁) := by
    simpa using ((isHomogeneous_normSq (Fin n) ℝ).pow s₁).mul (isHomogeneous_C (Fin n) c)
  rw [sphereAverage_of_isHomogeneous hhom r, sphereAverage_one]
  have hcongr :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        evalVec (normSq (Fin n) ℝ ^ s₁ * C c) u.1
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ _u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        c ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [evalVec_normSq_pow_mul, norm_eq_of_mem_sphere u, one_pow, one_mul, evalVec_C]
  rw [hcongr, integral_const, probReal_univ, one_smul]

private lemma sphereAverage_normSq_pow_mul_harmonic {n s₁ s : ℕ} (hs : 1 ≤ s)
    {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ harmonicSubmodule (Fin n) ℝ s) (r : ℝ) :
    sphereAverage r (normSq (Fin n) ℝ ^ s₁ * h) = 0 := by
  have hhom : (normSq (Fin n) ℝ ^ s₁ * h).IsHomogeneous (2 * s₁ + s) :=
    ((isHomogeneous_normSq (Fin n) ℝ).pow s₁).mul (mem_harmonicSubmodule_iff.mp hh).1
  rw [sphereAverage_of_isHomogeneous hhom r, sphereAverage_one]
  have hcongr :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        evalVec (normSq (Fin n) ℝ ^ s₁ * h) u.1
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphereEval h u * sphereEval (1 : MvPolynomial (Fin n) ℝ) u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [evalVec_normSq_pow_mul, norm_eq_of_mem_sphere u, one_pow, one_mul, sphereEval_apply,
      sphereEval_apply, map_one, mul_one, evalVec_def]
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ harmonicSubmodule (Fin n) ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one (Fin n) ℝ, by simpa using laplacian_C (1 : ℝ)⟩
  rw [hcongr, integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hh h1 (by omega),
    mul_zero]

private lemma integrable_eval_sphere {n : ℕ} (r : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      eval (fun i ↦ r * u.1 i) q) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hcont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      eval (fun i ↦ r * u.1 i) q) := by
    induction q using MvPolynomial.induction_on' with
    | monomial s a =>
      simp only [eval_monomial, Finsupp.prod]
      refine continuous_const.mul ?_
      induction s.support using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
          continuous_subtype_val)).pow _).mul ih
    | add p₁ p₂ hp₁ hp₂ =>
      exact (hp₁.add hp₂).congr (fun u ↦ by simp)
  exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma mem_span_fischer {n : ℕ} [Nonempty (Fin n)] (d : ℕ)
    {q : MvPolynomial (Fin n) ℝ} (hq : q.IsHomogeneous d) :
    q ∈ Submodule.span ℝ
      { p | ∃ (s₁ s : ℕ), 2 * s₁ + s = d ∧
        ∃ h ∈ harmonicSubmodule (Fin n) ℝ s, p = normSq (Fin n) ℝ ^ s₁ * h } := by
  induction d using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    rcases lt_or_ge d 2 with hd | hd
    · have hh : q ∈ harmonicSubmodule (Fin n) ℝ d :=
        (harmonicSubmodule_eq_of_le_one (R := ℝ) (σ := Fin n) (d := d) (by omega)).symm ▸ hq
      exact Submodule.subset_span ⟨0, d, by omega, q, hh, by simp⟩
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have hmem : q ∈ harmonicSubmodule (Fin n) ℝ (e + 2) ⊔
          (homogeneousSubmodule (Fin n) ℝ e).map (LinearMap.mulLeft ℝ (normSq (Fin n) ℝ)) := by
        rw [harmonicSubmodule_sup_map_mulLeft_normSq]
        exact hq
      rcases Submodule.mem_sup.mp hmem with ⟨h, hh, _, ⟨g, hg, rfl⟩, rfl⟩
      refine Submodule.add_mem _ (Submodule.subset_span ⟨0, e + 2, by omega, h, hh, by simp⟩) ?_
      have hg_span := ih e (by omega) hg
      have hmap : (LinearMap.mulLeft ℝ (normSq (Fin n) ℝ)) g ∈
          (Submodule.span ℝ
            { p | ∃ (s₁ s : ℕ), 2 * s₁ + s = e ∧
              ∃ h' ∈ harmonicSubmodule (Fin n) ℝ s, p = normSq (Fin n) ℝ ^ s₁ * h' }).map
            (LinearMap.mulLeft ℝ (normSq (Fin n) ℝ)) :=
        Submodule.mem_map_of_mem hg_span
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨s₁, s, hdeg, h', hh', rfl⟩, rfl⟩
      exact ⟨s₁ + 1, s, by omega, h', hh', by simp [LinearMap.mulLeft_apply, pow_succ', mul_assoc]⟩

private lemma weightDist_eq {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    weightDist X w r = ∑ x ∈ layer X r, w x := rfl

/-- **Neumaier–Seidel harmonic criterion**: for $n \ge 1$, a weighted finite set
$(\mathcal{X}, w)$ is a Euclidean $t$-design if and only if $\mathcal{X} \subset \mathbb{R}^n
\setminus \{0\}$, $w > 0$, and $\sum_{x \in \mathcal{X}} w(x) \|x\|^{2s_1} f(x) = 0$ for every
$0 \le 2s_1 \le t$ and $f \in \mathrm{Harm}_s(\mathbb{R}^n)$ with $1 \le s \le t - 2s_1$. -/
theorem prop_FH {n : ℕ} (hn : 1 ≤ n) (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) :
    IsEuclideanDesign X w t ↔
      (∀ x ∈ X, x ≠ 0) ∧
      (∀ x ∈ X, 0 < w x) ∧
      ∀ (s₁ s : ℕ), 2 * s₁ ≤ t → 1 ≤ s → s ≤ t - 2 * s₁ →
        ∀ f ∈ harmonicSubmodule (Fin n) ℝ s,
          ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  refine ⟨fun ⟨hx0, hw, hdes⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩,
    fun ⟨hx0, hw, hharm⟩ ↦ ⟨hx0, hw, fun p hp ↦ ?_⟩⟩
  · have hdeg : (normSq (Fin n) ℝ ^ s₁ * f).totalDegree ≤ t := by
      have hhom : (normSq (Fin n) ℝ ^ s₁ * f).IsHomogeneous (2 * s₁ + s) :=
        ((isHomogeneous_normSq (Fin n) ℝ).pow s₁).mul (mem_harmonicSubmodule_iff.mp hf).1
      exact hhom.totalDegree_le.trans (by omega)
    have h0 := hdes (normSq (Fin n) ℝ ^ s₁ * f) hdeg
    have havg : ∀ r, sphereAverage r (normSq (Fin n) ℝ ^ s₁ * f) = 0 :=
      sphereAverage_normSq_pow_mul_harmonic hs hf
    simp_rw [havg, mul_zero, sum_const_zero] at h0
    have hsum : ∑ x ∈ X, w x * evalVec (normSq (Fin n) ℝ ^ s₁ * f) x =
        ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [evalVec_normSq_pow_mul, mul_assoc]
    rwa [hsum, eq_comm] at h0
  · let L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
      ∑ r ∈ normSpectrum X, weightDist X w r •
        { toFun := fun q ↦ sphereAverage r q
          map_add' := fun q₁ q₂ ↦ by
            simp only [sphereAverage_def, map_add]
            exact integral_add (integrable_eval_sphere r q₁) (integrable_eval_sphere r q₂)
          map_smul' := fun c q ↦ by
            simp only [sphereAverage_def, smul_eq_mul, RingHom.id_apply]
            have hsmul : ∀ u : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
                eval (fun i ↦ r * (u : EuclideanSpace ℝ (Fin n)).ofLp i) (c • q) =
                  c * eval (fun i ↦ r * (u : EuclideanSpace ℝ (Fin n)).ofLp i) q := by
              intro u
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, eval_C]
            simp_rw [hsmul]
            exact integral_const_mul c _ }
    let R : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
      ∑ x ∈ X, w x •
        { toFun := fun q ↦ evalVec q x
          map_add' := fun q₁ q₂ ↦ evalVec_add q₁ q₂ x
          map_smul' := fun c q ↦ evalVec_smul c q x }
    suffices hLR : L p = R p by
      simpa [L, R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hLR
    have hpiece : ∀ (s₁ s : ℕ), 2 * s₁ + s ≤ t → ∀ h ∈ harmonicSubmodule (Fin n) ℝ s,
        L (normSq (Fin n) ℝ ^ s₁ * h) = R (normSq (Fin n) ℝ ^ s₁ * h) := by
      intro s₁ s hdeg h hh
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · have hh0 : h.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hh).1
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hh0
        rw [hh0]
        simp only [L, R, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul, sphereAverage_normSq_pow_mul_zero, evalVec_normSq_pow_mul,
          evalVec_C]
        rw [sum_eq_sum_normSpectrum_layer X]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [weightDist_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxr : ‖x‖ = r := (Finset.mem_filter.mp hx).2
        rw [hxr]
      · simp only [L, R, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_eq_mul, sphereAverage_normSq_pow_mul_harmonic hs hh, mul_zero,
          sum_const_zero]
        symm
        calc ∑ x ∈ X, w x * evalVec (normSq (Fin n) ℝ ^ s₁ * h) x
          _ = ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec h x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [evalVec_normSq_pow_mul, mul_assoc]
          _ = 0 := hharm s₁ s (by omega) hs (by omega) h hh
    rw [(sum_homogeneousComponent (φ := p)).symm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdt : d ≤ t := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hp
    refine Submodule.span_induction (p := fun q _ ↦ L q = R q) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ h₁ ↦ by simp [h₁])
      (mem_span_fischer d (homogeneousComponent_isHomogeneous d p))
    rintro _ ⟨s₁, s, hdeg, h, hh, rfl⟩
    exact hpiece s₁ s (by omega) h hh

/-! ### 2. Orthogonal Action, Fully Even Harmonics, and Full-Symmetry Reduction -/

/-- Left action of an orthogonal matrix $g \in O(n)$ on polynomials:
$(g \cdot f)(x) = f(g^{-1} x)$, realized via `MvPolynomial.linearSubst gᵀ`. -/
noncomputable def polyActOrtho {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ)ᵀ f

/-- Action of the $i$-th coordinate hyperplane reflection $\rho_i$ on polynomials. -/
noncomputable def polyCoordRefl {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  polyActOrtho (coordRefl i) f

/-- Action of the coordinate transposition $\sigma_{i, j}$ on polynomials. -/
noncomputable def polyCoordTransp {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  polyActOrtho (coordTransp i j) f

private lemma coordRefl_eq {n : ℕ} (i : Fin n) :
    coordRefl i = TauCeti.orthogonalDiagonalReflection ℝ i := rfl

/-- Coordinate reflection $\rho_i$ sends `X j` to `-X i` if `j = i` and fixes `X j` otherwise. -/
theorem polyCoordRefl_X {n : ℕ} (i j : Fin n) :
    polyCoordRefl i (X j) = if j = i then -X i else X j := by
  rw [polyCoordRefl, polyActOrtho, MvPolynomial.linearSubst_X]
  change ∑ k, C ((coordRefl i : Matrix (Fin n) (Fin n) ℝ) k j) * X k = _
  rw [Finset.sum_eq_single j]
  · by_cases hji : j = i
    · subst hji; simp [coordRefl_eq]
    · simp [coordRefl_eq, hji]
  · intro k _ hkj
    simp [coordRefl_eq, hkj]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Every coordinate hyperplane reflection preserves `normSq (Fin n) ℝ`. -/
theorem polyCoordRefl_normSq (n : ℕ) (i : Fin n) :
    polyCoordRefl i (normSq (Fin n) ℝ) = normSq (Fin n) ℝ := by
  rw [normSq_def, polyCoordRefl, polyActOrtho, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow]
  change polyCoordRefl i (X j) ^ 2 = X j ^ 2
  rw [polyCoordRefl_X]
  split_ifs with hji <;> simp [hji]

private lemma polyCoordRefl_rename_succ_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl 0 (rename Fin.succ f) = rename Fin.succ f := by
  have heq : (MvPolynomial.linearSubst (coordRefl (0 : Fin (n + 1)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ).comp
      (MvPolynomial.rename Fin.succ) =
      MvPolynomial.rename Fin.succ := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, rename_X]
    change polyCoordRefl 0 (X j.succ) = X j.succ
    rw [polyCoordRefl_X, ite_eq_right_iff]
    intro h
    exact absurd h (Fin.succ_ne_zero j)
  exact AlgHom.congr_fun heq f

private lemma polyCoordRefl_rename_succ_succ {n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    polyCoordRefl i.succ (rename Fin.succ f) = rename Fin.succ (polyCoordRefl i f) := by
  have heq : (MvPolynomial.linearSubst (coordRefl i.succ :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ).comp
      (MvPolynomial.rename Fin.succ) =
      (MvPolynomial.rename Fin.succ).comp
        (MvPolynomial.linearSubst (coordRefl i : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
    change polyCoordRefl i.succ (X j.succ) = rename Fin.succ (polyCoordRefl i (X j))
    rw [polyCoordRefl_X, polyCoordRefl_X]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.succ ≠ i.succ := fun h ↦ hji (Fin.succ_injective n h)
      simp [hji, hne]
  exact AlgHom.congr_fun heq f

/-- Coordinate transposition $\sigma_{i, j}$ permutes `X a` to `X (Equiv.swap i j a)`. -/
theorem polyCoordTransp_X {n : ℕ} (i j a : Fin n) :
    polyCoordTransp i j (X a) = X (Equiv.swap i j a) := by
  rw [polyCoordTransp, polyActOrtho, MvPolynomial.linearSubst_X]
  change ∑ k, C ((coordTransp i j : Matrix (Fin n) (Fin n) ℝ) k a) * X k = _
  have hentry : ∀ k : Fin n,
      (coordTransp i j : Matrix (Fin n) (Fin n) ℝ) k a =
        if k = Equiv.swap i j a then 1 else 0 := by
    intro k
    change ((Equiv.swap i j).permMatrix ℝ) k a = _
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Equiv.swap_apply_eq_iff]
  simp_rw [hentry]
  rw [Finset.sum_eq_single (Equiv.swap i j a)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Coordinate transposition $\sigma_{i, j}$ acts on polynomials by variable renaming via
`Equiv.swap i j`. -/
theorem polyCoordTransp_eq_rename {n : ℕ} (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    polyCoordTransp i j f = rename (Equiv.swap i j) f := by
  have heq : (MvPolynomial.linearSubst (coordTransp i j : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      MvPolynomial.rename (Equiv.swap i j) := by
    refine MvPolynomial.algHom_ext fun a ↦ ?_
    simpa [polyCoordTransp, polyActOrtho] using polyCoordTransp_X i j a
  exact AlgHom.congr_fun heq f

/-- Pointwise evaluation of `polyActOrtho g f` at `x` equals evaluation of `f` at
`actOrtho g⁻¹ x`. -/
theorem evalVec_polyActOrtho {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (polyActOrtho g f) x = evalVec f (actOrtho g⁻¹ x) := by
  rw [evalVec_def, polyActOrtho, eval_linearSubst]
  congr 1

/-- Weighted moments of $f \in \mathbb{R}[X_0, \dots, X_{n-1}]$ over a fully symmetric weighted set
$(\mathcal{X}, w)$ are invariant under `polyActOrtho g` for every $g \in H$. -/
theorem sum_evalVec_polyActOrtho_eq {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hfs : IsFullySymmetricDesign X w)
    {g : Matrix.orthogonalGroup (Fin n) ℝ} (hg : g ∈ hyperoctahedralGroup n)
    (s₁ : ℕ) (f : MvPolynomial (Fin n) ℝ) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (polyActOrtho g f) x =
      ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x := by
  have hginv : g⁻¹ ∈ hyperoctahedralGroup n := Subgroup.inv_mem _ hg
  refine Finset.sum_bij (fun x _ ↦ actOrtho g⁻¹ x)
    (fun x hx ↦ hfs.1 g⁻¹ hginv x hx)
    (fun x _ y _ hxy ↦ ?_)
    (fun y hy ↦ ⟨actOrtho g y, hfs.1 g hg y hy,
      by rw [← actOrtho_mul, inv_mul_cancel, actOrtho_one]⟩)
    (fun x hx ↦ ?_)
  · have h := congrArg (actOrtho g) hxy
    rwa [← actOrtho_mul, ← actOrtho_mul, mul_inv_cancel, actOrtho_one, actOrtho_one] at h
  · rw [hfs.2 g⁻¹ hginv x hx, norm_actOrtho, evalVec_polyActOrtho]

/-- If `polyCoordRefl i f = -f`, then all weighted radial moments of `f` over a fully symmetric
weighted set $(\mathcal{X}, w)$ vanish. -/
theorem sum_evalVec_eq_zero_of_polyCoordRefl_neg {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hfs : IsFullySymmetricDesign X w)
    (s₁ : ℕ) {f : MvPolynomial (Fin n) ℝ} {i : Fin n} (hneg : polyCoordRefl i f = -f) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x = 0 := by
  have hmem : coordRefl i ∈ hyperoctahedralGroup n :=
    Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  have heq := sum_evalVec_polyActOrtho_eq hfs hmem s₁ f
  change ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (polyCoordRefl i f) x = _ at heq
  rw [hneg] at heq
  have hsum_neg : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (-f) x =
      -(∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [evalVec_def]
  rw [hsum_neg] at heq
  linarith

/-- If `polyCoordTransp i j f = -f`, then all weighted radial moments of `f` over a fully symmetric
weighted set $(\mathcal{X}, w)$ vanish. -/
theorem sum_evalVec_eq_zero_of_polyCoordTransp_neg {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hfs : IsFullySymmetricDesign X w)
    (s₁ : ℕ) {f : MvPolynomial (Fin n) ℝ} {i j : Fin n} (hneg : polyCoordTransp i j f = -f) :
    ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x = 0 := by
  have hmem : coordTransp i j ∈ hyperoctahedralGroup n :=
    Subgroup.subset_closure (Or.inr ⟨i, j, rfl⟩)
  have heq := sum_evalVec_polyActOrtho_eq hfs hmem s₁ f
  change ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (polyCoordTransp i j f) x = _ at heq
  rw [hneg] at heq
  have hsum_neg : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (-f) x =
      -(∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [evalVec_def]
  rw [hsum_neg] at heq
  linarith

/-- A polynomial $f \in \mathbb{R}[X_0, \dots, X_{n-1}]$ is **fully even** if $f^{\rho_i} = f$
for every coordinate reflection $\rho_i$. -/
def IsFullyEvenPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, polyCoordRefl i f = f

/-- A polynomial $f \in \mathbb{R}[X_0, \dots, X_{n-1}]$ is **partially odd** if
$f^{\rho_i} = -f$ for some coordinate reflection $\rho_i$. -/
def IsPartiallyOddPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ i : Fin n, polyCoordRefl i f = -f

/-- The submodule $\mathrm{FEvenHarm}_s(\mathbb{R}^n) \le \mathrm{Harm}_s(\mathbb{R}^n)$ of
fully even homogeneous harmonic polynomials of degree $s$. -/
def FEvenHarm (n s : ℕ) : Submodule ℝ (harmonicSubmodule (Fin n) ℝ s) where
  carrier := { f | IsFullyEvenPoly (f : MvPolynomial (Fin n) ℝ) }
  zero_mem' i := by simp [polyCoordRefl, polyActOrtho]
  add_mem' {f g} hf hg i := by
    change polyCoordRefl i ((f : MvPolynomial (Fin n) ℝ) + (g : MvPolynomial (Fin n) ℝ)) =
      (f : MvPolynomial (Fin n) ℝ) + (g : MvPolynomial (Fin n) ℝ)
    rw [polyCoordRefl, polyActOrtho, map_add]
    exact congrArg₂ (· + ·) (hf i) (hg i)
  smul_mem' c {f} hf i := by
    change polyCoordRefl i (c • (f : MvPolynomial (Fin n) ℝ)) =
      c • (f : MvPolynomial (Fin n) ℝ)
    rw [polyCoordRefl, polyActOrtho, AlgHom.map_smul_of_tower]
    exact congrArg (c • ·) (hf i)

/-- The subset $\mathrm{POddHarm}_s(\mathbb{R}^n) \subseteq \mathrm{Harm}_s(\mathbb{R}^n)$ of
partially odd homogeneous harmonic polynomials of degree $s$. -/
def POddHarm (n s : ℕ) : Set (harmonicSubmodule (Fin n) ℝ s) :=
  { f | IsPartiallyOddPoly (f : MvPolynomial (Fin n) ℝ) }

/-- The fully even members $\mathrm{FEven}\Phi_s^{k + 2} =
\Phi_s^{k + 2} \cap \mathrm{FEvenHarm}_s(\mathbb{R}^{k + 2})$. -/
noncomputable def FEvenPhi (k s : ℕ) : Set (harmonicSubmodule (Fin (k + 2)) ℝ s) :=
  Set.range (gegenbauerBasis k s) ∩ (FEvenHarm (k + 2) s : Set _)

/-- The partially odd members $\mathrm{POdd}\Phi_s^{k + 2} =
\Phi_s^{k + 2} \cap \mathrm{POddHarm}_s(\mathbb{R}^{k + 2})$. -/
noncomputable def POddPhi (k s : ℕ) : Set (harmonicSubmodule (Fin (k + 2)) ℝ s) :=
  Set.range (gegenbauerBasis k s) ∩ POddHarm (k + 2) s

private lemma harm2Pair_zero_eq : harm2Pair 0 = (1, 0) := rfl

private lemma harm2Pair_succ_eq (m : ℕ) :
    harm2Pair (m + 1) =
      (X 0 * (harm2Pair m).1 - X 1 * (harm2Pair m).2,
        X 0 * (harm2Pair m).2 + X 1 * (harm2Pair m).1) := rfl

private lemma polyCoordRefl_zero_harm2Pair (m : ℕ) :
    polyCoordRefl 0 (harm2Pair m).1 = (-1 : ℝ) ^ m • (harm2Pair m).1 ∧
      polyCoordRefl 0 (harm2Pair m).2 = -((-1 : ℝ) ^ m) • (harm2Pair m).2 := by
  induction m with
  | zero => simp [harm2Pair_zero_eq, polyCoordRefl, polyActOrtho]
  | succ m ih =>
    simp only [harm2Pair_succ_eq, polyCoordRefl, polyActOrtho, map_sub, map_add, map_mul] at ih ⊢
    have hX0 : (MvPolynomial.linearSubst
        (coordRefl (0 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) (X 0) = -X 0 := polyCoordRefl_X 0 0
    have hX1 : (MvPolynomial.linearSubst
        (coordRefl (0 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) (X 1) = X 1 := polyCoordRefl_X 0 1
    rw [hX0, hX1, ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_mul, map_pow, map_one,
        pow_succ]
      ring
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_mul, map_pow, map_one,
        pow_succ]
      ring

private lemma polyCoordRefl_one_harm2Pair (m : ℕ) :
    polyCoordRefl 1 (harm2Pair m).1 = (harm2Pair m).1 ∧
      polyCoordRefl 1 (harm2Pair m).2 = -(harm2Pair m).2 := by
  induction m with
  | zero => simp [harm2Pair_zero_eq, polyCoordRefl, polyActOrtho]
  | succ m ih =>
    simp only [harm2Pair_succ_eq, polyCoordRefl, polyActOrtho, map_sub, map_add, map_mul] at ih ⊢
    have hX0 : (MvPolynomial.linearSubst
        (coordRefl (1 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) (X 0) = X 0 := polyCoordRefl_X 1 0
    have hX1 : (MvPolynomial.linearSubst
        (coordRefl (1 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) (X 1) = -X 1 := polyCoordRefl_X 1 1
    rw [hX0, hX1, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private lemma polyFactorG_eq (n d : ℕ) (lam : ℝ) :
    polyFactorG n d lam =
      ∑ j ∈ Finset.range (d + 1),
        C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j) *
          X (0 : Fin (n + 1)) ^ j * normSq (Fin (n + 1)) ℝ ^ ((d - j) / 2) := rfl

private lemma polyCoordRefl_zero_polyFactorG (n d : ℕ) (lam : ℝ) :
    polyCoordRefl 0 (polyFactorG n d lam) = (-1 : ℝ) ^ d • polyFactorG n d lam := by
  rw [polyFactorG_eq, polyCoordRefl, polyActOrtho, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hev : Even (d - j)
  · have hpar : (-1 : MvPolynomial (Fin (n + 1)) ℝ) ^ j = C ((-1 : ℝ) ^ d) := by
      have heq : Even d ↔ Even j := (Nat.even_sub hjd).mp hev
      by_cases hd : Even d
      · rw [hd.neg_one_pow, (heq.mp hd).neg_one_pow, map_one]
      · rw [(Nat.not_even_iff_odd.mp hd).neg_one_pow,
          (Nat.not_even_iff_odd.mp (fun h ↦ hd (heq.mpr h))).neg_one_pow, map_neg, map_one]
    rw [map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq]
    change C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j) *
      (polyCoordRefl 0 (X (0 : Fin (n + 1)))) ^ j *
      (polyCoordRefl 0 (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2) = _
    rw [polyCoordRefl_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), polyCoordRefl_normSq,
      neg_pow, hpar, smul_eq_C_mul]
    ring
  · rw [coeff_ultrasphericalPoly_eq_zero_of_odd_sub hjd hev]
    simp

private lemma polyCoordRefl_succ_polyFactorG (n d : ℕ) (lam : ℝ) (i : Fin n) :
    polyCoordRefl i.succ (polyFactorG n d lam) = polyFactorG n d lam := by
  rw [polyFactorG_eq, polyCoordRefl, polyActOrtho, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq]
  change C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j) *
    (polyCoordRefl i.succ (X (0 : Fin (n + 1)))) ^ j *
    (polyCoordRefl i.succ (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2) = _
  rw [polyCoordRefl_X, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero i).symm),
    polyCoordRefl_normSq]

/-- Reflection-parity exponent $e_i(\iota) \in \mathbb{N}$ such that
$\rho_i \cdot f_\iota = (-1)^{e_i(\iota)} f_\iota$. -/
def GegenbauerIndex.reflExp : {k s : ℕ} → GegenbauerIndex k s → Fin (k + 2) → ℕ
  | 0, s, .zero _ μ => Fin.cases (s + μ.1) (fun _ ↦ μ.1)
  | _ + 1, s, .succ m₁ rest => Fin.cases (s - m₁.1) (GegenbauerIndex.reflExp rest)

private lemma gegenbauerPolyElem_succ_eq {k s : ℕ} (m₁ : Fin (s + 1))
    (rest : GegenbauerIndex k m₁.1) :
    gegenbauerPolyElem (GegenbauerIndex.succ m₁ rest) =
      polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
        rename Fin.succ (gegenbauerPolyElem rest) := rfl

/-- Coordinate hyperplane reflection $\rho_i$ acts on `gegenbauerPolyElem ι` by scaling by
$(-1)^{e_i(\iota)}$. -/
theorem polyCoordRefl_gegenbauerPolyElem :
    {k s : ℕ} → (ι : GegenbauerIndex k s) → (i : Fin (k + 2)) →
      polyCoordRefl i (gegenbauerPolyElem ι) = (-1 : ℝ) ^ (ι.reflExp i) • gegenbauerPolyElem ι
  | 0, s, .zero _ μ, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change polyCoordRefl 0 (if μ.1 = 0 then harm2Re s else harm2Im s) =
        (-1 : ℝ) ^ (s + μ.1) • (if μ.1 = 0 then harm2Re s else harm2Im s)
      split_ifs with h0
      · rw [h0, add_zero]; exact (polyCoordRefl_zero_harm2Pair s).1
      · have hlt : μ.1 < 2 := lt_of_lt_of_le μ.2 (Nat.min_le_left _ _)
        have h1 : μ.1 = 1 := by omega
        rw [h1, pow_succ, mul_neg_one]
        exact (polyCoordRefl_zero_harm2Pair s).2
    · fin_cases j
      change polyCoordRefl 1 (if μ.1 = 0 then harm2Re s else harm2Im s) =
        (-1 : ℝ) ^ μ.1 • (if μ.1 = 0 then harm2Re s else harm2Im s)
      split_ifs with h0
      · rw [h0, pow_zero, one_smul]; exact (polyCoordRefl_one_harm2Pair s).1
      · have hlt : μ.1 < 2 := lt_of_lt_of_le μ.2 (Nat.min_le_left _ _)
        have h1 : μ.1 = 1 := by omega
        rw [h1, pow_one, neg_one_smul]
        exact (polyCoordRefl_one_harm2Pair s).2
  | k + 1, s, .succ m₁ rest, i => by
    simp only [gegenbauerPolyElem_succ_eq, GegenbauerIndex.reflExp]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero]
      rw [polyCoordRefl, polyActOrtho, map_mul]
      change polyCoordRefl 0
          (polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2)) *
        polyCoordRefl 0 (rename Fin.succ (gegenbauerPolyElem rest)) = _
      rw [polyCoordRefl_zero_polyFactorG, polyCoordRefl_rename_succ_zero, smul_mul_assoc]
    · simp only [Fin.cases_succ]
      rw [polyCoordRefl, polyActOrtho, map_mul]
      change polyCoordRefl j.succ
          (polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2)) *
        polyCoordRefl j.succ (rename Fin.succ (gegenbauerPolyElem rest)) = _
      rw [polyCoordRefl_succ_polyFactorG, polyCoordRefl_rename_succ_succ,
        polyCoordRefl_gegenbauerPolyElem rest j, map_smul, mul_smul_comm]

/-- Predicate characterizing the fully even indices in `GegenbauerIndex k s`:
$m_0, \dots, m_k$ are all even and $\mu = 1$. -/
def GegenbauerIndex.IsEvenParams {k s : ℕ} (ι : GegenbauerIndex k s) : Prop :=
  (∀ a : Fin (k + 1), Even (ι.coeffTuple a)) ∧ ι.muVal = 1

/-- An index `ι` satisfies `IsEvenParams` iff all its reflection-parity exponents
`ι.reflExp i` are even. -/
theorem GegenbauerIndex.isEvenParams_iff_forall_even_reflExp :
    {k s : ℕ} → (ι : GegenbauerIndex k s) →
      (ι.IsEvenParams ↔ ∀ i : Fin (k + 2), Even (ι.reflExp i))
  | 0, s, .zero _ μ => by
    have hlt : μ.1 < 2 := lt_of_lt_of_le μ.2 (Nat.min_le_left _ _)
    constructor
    · rintro ⟨hs, hμ⟩ i
      simp only [GegenbauerIndex.muVal_zero] at hμ
      have hμ0 : μ.1 = 0 := by omega
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [GegenbauerIndex.reflExp, Fin.cases_zero, hμ0, add_zero]
        exact hs 0
      · fin_cases j
        simp only [GegenbauerIndex.reflExp, Fin.cases_succ, hμ0]
        exact Even.zero
    · intro hall
      have h1 : Even μ.1 := hall 1
      have hμ0 : μ.1 = 0 := by rcases h1 with ⟨r, hr⟩; omega
      have h0 : Even s := by simpa [GegenbauerIndex.reflExp, hμ0] using hall 0
      exact ⟨fun _ ↦ h0, by simp [hμ0]⟩
  | k + 1, s, .succ m₁ rest => by
    have ih := GegenbauerIndex.isEvenParams_iff_forall_even_reflExp rest
    have hm_le : m₁.1 ≤ s := Nat.lt_succ_iff.mp m₁.2
    have hrest0 : rest.coeffTuple 0 = m₁.1 := by
      cases rest <;> simp
    constructor
    · rintro ⟨hall, hμ⟩
      have hs : Even s := by simpa using hall 0
      have hrest : ∀ a : Fin (k + 1), Even (rest.coeffTuple a) := fun a ↦ by
        simpa using hall a.succ
      have hm1 : Even m₁.1 := hrest0 ▸ hrest 0
      have hrest_even := ih.mp ⟨hrest, by simpa using hμ⟩
      refine Fin.cases ?_ (fun j ↦ ?_)
      · simp only [GegenbauerIndex.reflExp, Fin.cases_zero]
        exact (Nat.even_sub hm_le).mpr (iff_of_true hs hm1)
      · simp only [GegenbauerIndex.reflExp, Fin.cases_succ]
        exact hrest_even j
    · intro hall_even
      have h0 : Even (s - m₁.1) := hall_even 0
      have hj : ∀ j : Fin (k + 2), Even (rest.reflExp j) := fun j ↦ hall_even j.succ
      obtain ⟨hrest, hμ⟩ := ih.mpr hj
      have hm1 : Even m₁.1 := hrest0 ▸ hrest 0
      have hs : Even s := ((Nat.even_sub hm_le).mp h0).mpr hm1
      refine ⟨fun a ↦ Fin.cases ?_ (fun b ↦ ?_) a, by simpa using hμ⟩
      · simpa using hs
      · simpa using hrest b

/-- `gegenbauerPolyElem ι` is fully even if and only if `ι.IsEvenParams`. -/
theorem GegenbauerIndex.isFullyEvenPoly_iff {k s : ℕ} (ι : GegenbauerIndex k s) :
    IsFullyEvenPoly (gegenbauerPolyElem ι) ↔ ι.IsEvenParams := by
  rw [GegenbauerIndex.isEvenParams_iff_forall_even_reflExp]
  constructor
  · intro hfev i
    have hi := hfev i
    rw [polyCoordRefl_gegenbauerPolyElem] at hi
    by_contra hodd
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_smul] at hi
    have h0 : (2 : ℝ) • gegenbauerPolyElem ι = 0 := by
      have : gegenbauerPolyElem ι + gegenbauerPolyElem ι = 0 := by linear_combination -hi
      rwa [← two_smul ℝ] at this
    have hne : gegenbauerPolyElem ι ≠ 0 :=
      (gegenbauerPolyElem_linearIndependent (k := k) (s := s)).ne_zero ι
    exact hne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · intro hall i
    rw [polyCoordRefl_gegenbauerPolyElem, (hall i).neg_one_pow, one_smul]

/-- If `¬ ι.IsEvenParams`, then `gegenbauerPolyElem ι` is partially odd. -/
theorem GegenbauerIndex.isPartiallyOddPoly_of_not {k s : ℕ} {ι : GegenbauerIndex k s}
    (hnot : ¬ ι.IsEvenParams) : IsPartiallyOddPoly (gegenbauerPolyElem ι) := by
  rw [GegenbauerIndex.isEvenParams_iff_forall_even_reflExp, not_forall] at hnot
  rcases hnot with ⟨i, hodd⟩
  refine ⟨i, ?_⟩
  rw [polyCoordRefl_gegenbauerPolyElem, (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_smul]

private def evenGegenbauerIndexZeroEquiv (r : ℕ) :
    { ι : GegenbauerIndex 0 (2 * r) // ι.IsEvenParams } ≃ Unit where
  toFun _ := ()
  invFun _ :=
    ⟨.zero (2 * r) ⟨0, by omega⟩, ⟨fun _ ↦ ⟨r, by simp; omega⟩, rfl⟩⟩
  left_inv := fun ⟨ι, ⟨_, hμ⟩⟩ ↦ by
    cases ι with
    | zero _ μ =>
      simp only [GegenbauerIndex.muVal_zero] at hμ
      have hμ0 : μ.1 = 0 := by omega
      exact Subtype.ext (congrArg (GegenbauerIndex.zero (2 * r)) (Fin.ext hμ0.symm))
  right_inv _ := rfl

private lemma succ_isEvenParams_iff {k r : ℕ} (m₁ : Fin (2 * r + 1))
    (rest : GegenbauerIndex k m₁.1) :
    (GegenbauerIndex.succ m₁ rest).IsEvenParams ↔ Even m₁.1 ∧ rest.IsEvenParams := by
  have hrest0 : rest.coeffTuple 0 = m₁.1 := by cases rest <;> simp
  constructor
  · rintro ⟨hall, hμ⟩
    have hrest : ∀ a : Fin (k + 1), Even (rest.coeffTuple a) := fun a ↦ by
      simpa using hall a.succ
    have hm1 : Even m₁.1 := hrest0 ▸ hrest 0
    exact ⟨hm1, hrest, by simpa using hμ⟩
  · rintro ⟨_, hrest, hμ⟩
    refine ⟨fun a ↦ Fin.cases ?_ (fun b ↦ ?_) a, by simpa using hμ⟩
    · simp
    · simpa using hrest b

private lemma sum_range_even_choose (k r : ℕ) :
    ∑ m ∈ Finset.range (2 * r + 1), (if Even m then Nat.choose (k + m / 2) k else 0) =
      ∑ j ∈ Finset.range (r + 1), Nat.choose (j + k) k := by
  induction r with
  | zero => simp
  | succ r ihr =>
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ihr, Finset.sum_range_succ]
    have hev1 : ¬ Even (2 * r + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩
    have hev2 : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev1),
      ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), add_zero]
    have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hdiv, add_comm k (r + 1), Finset.sum_range_succ, Finset.sum_range_succ]

private lemma card_evenGegenbauerIndex_even (k r : ℕ) :
    Nat.card { ι : GegenbauerIndex k (2 * r) // ι.IsEvenParams } = Nat.choose (k + r) k := by
  induction k generalizing r with
  | zero =>
    rw [Nat.card_congr (evenGegenbauerIndexZeroEquiv r), Nat.card_unique, Nat.choose_zero_right]
  | succ k ih =>
    let e₁ : { ι : GegenbauerIndex (k + 1) (2 * r) // ι.IsEvenParams } ≃
        { p : Σ m₁ : Fin (2 * r + 1), GegenbauerIndex k m₁.1 //
          (GegenbauerIndex.succ p.1 p.2).IsEvenParams } :=
      Equiv.subtypeEquiv (gegenbauerIndexSuccEquiv k (2 * r)) fun ι ↦ by
        have hsymm : GegenbauerIndex.succ (gegenbauerIndexSuccEquiv k (2 * r) ι).1
            (gegenbauerIndexSuccEquiv k (2 * r) ι).2 = ι :=
          (gegenbauerIndexSuccEquiv k (2 * r)).symm_apply_apply ι
        rw [hsymm]
    let e₂ : { p : Σ m₁ : Fin (2 * r + 1), GegenbauerIndex k m₁.1 //
          (GegenbauerIndex.succ p.1 p.2).IsEvenParams } ≃
        Σ m₁ : Fin (2 * r + 1), { rest : GegenbauerIndex k m₁.1 //
          (GegenbauerIndex.succ m₁ rest).IsEvenParams } :=
      { toFun := fun ⟨⟨m₁, rest⟩, h⟩ ↦ ⟨m₁, ⟨rest, h⟩⟩
        invFun := fun ⟨m₁, ⟨rest, h⟩⟩ ↦ ⟨⟨m₁, rest⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr (e₁.trans e₂), Nat.card_sigma]
    have hfin : ∑ a : Fin (2 * r + 1),
        Nat.card { rest : GegenbauerIndex k a.1 //
          (GegenbauerIndex.succ a rest).IsEvenParams } =
        ∑ m ∈ Finset.range (2 * r + 1),
          if hm : m < 2 * r + 1 then
            Nat.card { rest : GegenbauerIndex k m //
              (GegenbauerIndex.succ ⟨m, hm⟩ rest).IsEvenParams }
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dite_eq_left a.2]
    rw [hfin]
    have hterm : ∀ m ∈ Finset.range (2 * r + 1),
        (if hm : m < 2 * r + 1 then
          Nat.card { rest : GegenbauerIndex k m //
            (GegenbauerIndex.succ ⟨m, hm⟩ rest).IsEvenParams }
        else 0) =
        if Even m then Nat.choose (k + m / 2) k else 0 := by
      intro m hm
      have hmlt : m < 2 * r + 1 := Finset.mem_range.mp hm
      rw [dite_eq_left hmlt]
      by_cases hev : Even m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
        obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by rcases hev with ⟨c, hc⟩; omega⟩
        have hcongr : { rest : GegenbauerIndex k (2 * j) //
            (GegenbauerIndex.succ ⟨2 * j, hmlt⟩ rest).IsEvenParams } ≃
            { rest : GegenbauerIndex k (2 * j) // rest.IsEvenParams } :=
          Equiv.subtypeEquivRight fun rest ↦
            ⟨fun h ↦ ((succ_isEvenParams_iff ⟨2 * j, hmlt⟩ rest).mp h).2,
              fun h ↦ (succ_isEvenParams_iff ⟨2 * j, hmlt⟩ rest).mpr ⟨even_two_mul j, h⟩⟩
        rw [Nat.card_congr hcongr, ih j]
        congr 2; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
        have : IsEmpty { rest : GegenbauerIndex k m //
            (GegenbauerIndex.succ ⟨m, hmlt⟩ rest).IsEvenParams } :=
          ⟨fun ⟨rest, h⟩ ↦ hev ((succ_isEvenParams_iff ⟨m, hmlt⟩ rest).mp h).1⟩
        exact Nat.card_of_isEmpty
    rw [Finset.sum_congr rfl hterm, sum_range_even_choose, Nat.sum_range_add_choose r k]
    congr 1; omega

/-- Canonical basis $\mathrm{FEven}\Phi_s^{k + 2}$ of $\mathrm{FEvenHarm}_s(\mathbb{R}^{k + 2})$. -/
noncomputable def basisFEvenHarm (k s : ℕ) :
    Module.Basis { ι : GegenbauerIndex k s // ι.IsEvenParams } ℝ (FEvenHarm (k + 2) s) :=
  let v : { ι : GegenbauerIndex k s // ι.IsEvenParams } → FEvenHarm (k + 2) s :=
    fun u ↦ ⟨gegenbauerBasis k s u.1, by
      change IsFullyEvenPoly (gegenbauerBasis k s u.1 : MvPolynomial (Fin (k + 2)) ℝ)
      rw [coe_gegenbauerBasis_apply]
      exact (GegenbauerIndex.isFullyEvenPoly_iff u.1).mpr u.2⟩
  have hv_li : LinearIndependent ℝ v :=
    (LinearIndependent.of_comp (FEvenHarm (k + 2) s).subtype)
      ((gegenbauerBasis k s).linearIndependent.comp Subtype.val Subtype.val_injective)
  Module.Basis.mk hv_li
    (by
      intro f _
      let g : harmonicSubmodule (Fin (k + 2)) ℝ s := f.1
      have hg_repr := (gegenbauerBasis k s).sum_repr g
      have hvanish : ∀ ι : GegenbauerIndex k s, ¬ ι.IsEvenParams →
          (gegenbauerBasis k s).repr g ι = 0 := by
        intro ι hnot
        rw [GegenbauerIndex.isEvenParams_iff_forall_even_reflExp, not_forall] at hnot
        rcases hnot with ⟨i, hodd⟩
        have hrefl : polyCoordRefl i (g : MvPolynomial (Fin (k + 2)) ℝ) =
            (g : MvPolynomial (Fin (k + 2)) ℝ) := f.2 i
        have hsum_refl :
            polyCoordRefl i (g : MvPolynomial (Fin (k + 2)) ℝ) =
              ∑ κ : GegenbauerIndex k s,
                ((gegenbauerBasis k s).repr g κ * (-1 : ℝ) ^ (κ.reflExp i)) •
                  gegenbauerPolyElem κ := by
          conv_lhs => rw [← hg_repr]
          rw [Submodule.coe_sum, polyCoordRefl, polyActOrtho, map_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [Submodule.coe_smul, coe_gegenbauerBasis_apply, AlgHom.map_smul_of_tower]
          change (gegenbauerBasis k s).repr g κ • polyCoordRefl i (gegenbauerPolyElem κ) = _
          rw [polyCoordRefl_gegenbauerPolyElem, smul_smul]
        have hsum_orig :
            (g : MvPolynomial (Fin (k + 2)) ℝ) =
              ∑ κ : GegenbauerIndex k s,
                (gegenbauerBasis k s).repr g κ • gegenbauerPolyElem κ := by
          conv_lhs => rw [← hg_repr]
          rw [Submodule.coe_sum]
          refine Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [Submodule.coe_smul, coe_gegenbauerBasis_apply]
        rw [hsum_refl, hsum_orig, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hrefl
        have hdiff : ∑ κ : GegenbauerIndex k s,
            ((gegenbauerBasis k s).repr g κ * ((-1 : ℝ) ^ (κ.reflExp i) - 1)) •
              gegenbauerPolyElem κ = 0 := by
          convert hrefl using 2 with κ
          rw [mul_sub, mul_one, sub_smul, mul_smul]
        have hcoord := Fintype.linearIndependent_iff.mp
          (gegenbauerPolyElem_linearIndependent (k := k) (s := s)) _ hdiff ι
        rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hcoord
        linarith
      classical
      have hsub : g = ∑ u : { ι : GegenbauerIndex k s // ι.IsEvenParams },
          (gegenbauerBasis k s).repr g u.1 •
            (⟨gegenbauerPolyElem u.1, gegenbauerPolyElem_mem_harmonicSubmodule u.1⟩ :
              harmonicSubmodule (Fin (k + 2)) ℝ s) := by
        calc g = ∑ ι : GegenbauerIndex k s, (gegenbauerBasis k s).repr g ι •
              (⟨gegenbauerPolyElem ι, gegenbauerPolyElem_mem_harmonicSubmodule ι⟩ :
                harmonicSubmodule (Fin (k + 2)) ℝ s) := by
              conv_lhs => rw [← hg_repr]
              refine Finset.sum_congr rfl fun ι _ ↦ ?_
              ext1
              simp [coe_gegenbauerBasis_apply]
          _ = ∑ ι ∈ Finset.univ.filter (fun ι : GegenbauerIndex k s ↦ ι.IsEvenParams),
              (gegenbauerBasis k s).repr g ι •
                (⟨gegenbauerPolyElem ι, gegenbauerPolyElem_mem_harmonicSubmodule ι⟩ :
                  harmonicSubmodule (Fin (k + 2)) ℝ s) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun ι _ hnot ↦ ?_
              have hnot' : ¬ ι.IsEvenParams := by simpa using hnot
              rw [hvanish ι hnot', zero_smul]
          _ = ∑ u : { ι : GegenbauerIndex k s // ι.IsEvenParams },
              (gegenbauerBasis k s).repr g u.1 •
                (⟨gegenbauerPolyElem u.1, gegenbauerPolyElem_mem_harmonicSubmodule u.1⟩ :
                  harmonicSubmodule (Fin (k + 2)) ℝ s) :=
              Finset.sum_subtype _ (fun _ ↦ by simp) _
      have hf_eq : f = ∑ u : { ι : GegenbauerIndex k s // ι.IsEvenParams },
          (gegenbauerBasis k s).repr g u.1 • v u := by
        apply Subtype.ext
        conv_lhs => change g; rw [hsub]
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        apply Subtype.ext
        simp [v, coe_gegenbauerBasis_apply]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun u _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))

/-- For even $s$ and $n = k + 2 \ge 2$,
$\dim \mathrm{FEvenHarm}_s(\mathbb{R}^n) = \binom{n + s/2 - 2}{n - 2} = \binom{k + s/2}{k}$. -/
theorem finrank_fEvenHarm (k s : ℕ) (hs : Even s) :
    Module.finrank ℝ (FEvenHarm (k + 2) s) = Nat.choose (k + s / 2) k := by
  rw [Module.finrank_eq_nat_card_basis (basisFEvenHarm k s)]
  obtain ⟨r, rfl⟩ : ∃ r, s = 2 * r := ⟨s / 2, by rcases hs with ⟨r, hr⟩; omega⟩
  rw [card_evenGegenbauerIndex_even]
  congr 1; omega

/-- Reflection-parity decomposition of $\Phi_s^n$ for $n = k + 2 \ge 2$:
1. $\Phi_s^n = \mathrm{FEven}\Phi_s^n \cup \mathrm{POdd}\Phi_s^n$;
2. $\mathrm{FEven}\Phi_s^n$ forms a basis of $\mathrm{FEvenHarm}_s(\mathbb{R}^n)$;
3. $f_{m_0,\dots,m_k,\mu} \in \mathrm{FEven}\Phi_s^n$ iff $m_0, \dots, m_k$ are even and $\mu = 1$;
4. if $s$ is even, $\dim \mathrm{FEvenHarm}_s(\mathbb{R}^n) = \binom{n + s/2 - 2}{n - 2}$. -/
theorem prop_HA (k s : ℕ) :
    (Set.range (gegenbauerBasis k s) = FEvenPhi k s ∪ POddPhi k s) ∧
    (∃ (I : Type) (b : Module.Basis I ℝ (FEvenHarm (k + 2) s)),
      Set.range (fun i : I ↦ (b i : harmonicSubmodule (Fin (k + 2)) ℝ s)) = FEvenPhi k s ∧
      Submodule.span ℝ (FEvenPhi k s) = FEvenHarm (k + 2) s) ∧
    (∀ ι : GegenbauerIndex k s,
      gegenbauerBasis k s ι ∈ FEvenPhi k s ↔
        (∀ a : Fin (k + 1), Even (ι.coeffTuple a)) ∧ ι.muVal = 1) ∧
    (Even s → Module.finrank ℝ (FEvenHarm (k + 2) s) = Nat.choose (k + s / 2) k) := by
  refine ⟨?_, ?_, ?_, finrank_fEvenHarm k s⟩
  · ext f
    simp only [FEvenPhi, POddPhi, POddHarm, Set.mem_union, Set.mem_inter_iff, Set.mem_range,
      SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ι, rfl⟩
      by_cases hp : ι.IsEvenParams
      · left
        refine ⟨⟨ι, rfl⟩, ?_⟩
        change IsFullyEvenPoly (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ)
        rw [coe_gegenbauerBasis_apply]
        exact (GegenbauerIndex.isFullyEvenPoly_iff ι).mpr hp
      · right
        refine ⟨⟨ι, rfl⟩, ?_⟩
        rw [coe_gegenbauerBasis_apply]
        exact GegenbauerIndex.isPartiallyOddPoly_of_not hp
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  · refine ⟨_, basisFEvenHarm k s, ?_, ?_⟩
    · ext f
      simp only [FEvenPhi, basisFEvenHarm, Module.Basis.coe_mk, Set.mem_range, Set.mem_inter_iff,
        SetLike.mem_coe]
      constructor
      · rintro ⟨⟨ι, hp⟩, rfl⟩
        refine ⟨⟨ι, rfl⟩, ?_⟩
        change IsFullyEvenPoly (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ)
        rw [coe_gegenbauerBasis_apply]
        exact (GegenbauerIndex.isFullyEvenPoly_iff ι).mpr hp
      · rintro ⟨⟨ι, rfl⟩, hfev⟩
        have hp : ι.IsEvenParams := by
          change IsFullyEvenPoly (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ) at hfev
          rw [coe_gegenbauerBasis_apply] at hfev
          exact (GegenbauerIndex.isFullyEvenPoly_iff ι).mp hfev
        exact ⟨⟨ι, hp⟩, rfl⟩
    · have hspan := (basisFEvenHarm k s).span_eq
      have hrange : (Submodule.subtype (FEvenHarm (k + 2) s) ''
          Set.range (basisFEvenHarm k s)) = FEvenPhi k s := by
        ext f
        simp only [FEvenPhi, basisFEvenHarm, Module.Basis.coe_mk, Set.mem_image, Set.mem_range,
          Set.mem_inter_iff, SetLike.mem_coe, Submodule.coe_subtype]
        constructor
        · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
          refine ⟨⟨u.1, rfl⟩, ?_⟩
          change IsFullyEvenPoly (gegenbauerBasis k s u.1 : MvPolynomial (Fin (k + 2)) ℝ)
          rw [coe_gegenbauerBasis_apply]
          exact (GegenbauerIndex.isFullyEvenPoly_iff u.1).mpr u.2
        · rintro ⟨⟨ι, rfl⟩, hfev⟩
          have hp : ι.IsEvenParams := by
            change IsFullyEvenPoly (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ) at hfev
            rw [coe_gegenbauerBasis_apply] at hfev
            exact (GegenbauerIndex.isFullyEvenPoly_iff ι).mp hfev
          exact ⟨⟨gegenbauerBasis k s ι, hfev⟩, ⟨⟨ι, hp⟩, rfl⟩, rfl⟩
      have hmap := congrArg (Submodule.map (FEvenHarm (k + 2) s).subtype) hspan
      rw [Submodule.map_span, hrange, Submodule.map_subtype_top] at hmap
      exact hmap
  · intro ι
    simp only [FEvenPhi, Set.mem_inter_iff, Set.mem_range, exists_apply_eq_apply, true_and,
      SetLike.mem_coe]
    change IsFullyEvenPoly (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ) ↔ _
    rw [coe_gegenbauerBasis_apply]
    exact GegenbauerIndex.isFullyEvenPoly_iff ι

/-- A fully symmetric weighted set $(\mathcal{X}, w)$ in $\mathbb{R}^n$ ($n \ge 1$) is a Euclidean
$t$-design if and only if $\mathcal{X} \subset \mathbb{R}^n \setminus \{0\}$, $w > 0$, and
$\sum_{x \in \mathcal{X}} w(x) \|x\|^{2s_1} f(x) = 0$ holds for every $0 \le 2s_1 \le t$ and
$f \in \mathrm{FEvenHarm}_s(\mathbb{R}^n)$ with $s$ even and $2 \le s \le t - 2s_1$. -/
theorem prop_ABBB {n : ℕ} (hn : 1 ≤ n) {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hfs : IsFullySymmetricDesign X w) (t : ℕ) :
    IsEuclideanDesign X w t ↔
      (∀ x ∈ X, x ≠ 0) ∧
      (∀ x ∈ X, 0 < w x) ∧
      ∀ (s₁ s : ℕ), 2 * s₁ ≤ t → Even s → 2 ≤ s → s ≤ t - 2 * s₁ →
        ∀ f ∈ FEvenHarm n s,
          ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (f : MvPolynomial (Fin n) ℝ) x = 0 := by
  rw [prop_FH hn X w t]
  refine ⟨fun ⟨hx0, hw, hharm⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ _ hs2 hst f hf ↦
      hharm s₁ s hs₁ (by omega) hst f.1 f.2⟩,
    fun ⟨hx0, hw, hfev⟩ ↦ ⟨hx0, hw, fun s₁ s hs₁ hs1 hst f hf ↦ ?_⟩⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
    · have hh0 : f.IsHomogeneous 1 := (mem_harmonicSubmodule_iff.mp hf).1
      have hrefl : polyCoordRefl (0 : Fin 1) f = -f := by
        rw [f.as_sum, polyCoordRefl, polyActOrtho, map_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd1 : d 0 = 1 := by
          have hdeg : (Finsupp.weight 1) d = 1 := hh0 (MvPolynomial.mem_support_iff.mp hd)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
            Fin.sum_univ_one] at hdeg
          simpa using hdeg
        rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, map_mul, AlgHom.commutes,
          MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_one, hd1, pow_one]
        change C (f.coeff d) * polyCoordRefl 0 (MvPolynomial.X 0) =
          -(C (f.coeff d) * MvPolynomial.X 0)
        rw [polyCoordRefl_X]
        simp
      exact sum_evalVec_eq_zero_of_polyCoordRefl_neg hfs s₁ hrefl
    · have hdim : Module.finrank ℝ (harmonicSubmodule (Fin 1) ℝ s) = 0 := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
        rw [finrank_harmonicSubmodule_add_two s', Fintype.card_fin]
        simp
      rw [Submodule.finrank_eq_zero] at hdim
      have hf_bot : f ∈ (⊥ : Submodule ℝ (MvPolynomial (Fin 1) ℝ)) := hdim ▸ hf
      rw [Submodule.mem_bot] at hf_bot
      rw [hf_bot]
      simp [evalVec_def]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let g : harmonicSubmodule (Fin (k + 2)) ℝ s := ⟨f, hf⟩
    have hg_repr := (gegenbauerBasis k s).sum_repr g
    have hf_eq : f = ∑ ι : GegenbauerIndex k s,
        (gegenbauerBasis k s).repr g ι • gegenbauerPolyElem ι := by
      have h := congrArg Subtype.val hg_repr
      rw [Submodule.coe_sum] at h
      simpa only [Submodule.coe_smul, coe_gegenbauerBasis_apply] using h.symm
    rw [hf_eq]
    have hsum : ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) *
        evalVec (∑ ι : GegenbauerIndex k s,
          (gegenbauerBasis k s).repr g ι • gegenbauerPolyElem ι) x =
        ∑ ι : GegenbauerIndex k s, (gegenbauerBasis k s).repr g ι *
          ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec (gegenbauerPolyElem ι) x := by
      have heval : ∀ x : EuclideanSpace ℝ (Fin (k + 2)),
          evalVec (∑ ι : GegenbauerIndex k s,
            (gegenbauerBasis k s).repr g ι • gegenbauerPolyElem ι) x =
            ∑ ι : GegenbauerIndex k s, (gegenbauerBasis k s).repr g ι *
              evalVec (gegenbauerPolyElem ι) x := by
        intro x
        rw [evalVec_def, map_sum]
        refine Finset.sum_congr rfl fun ι _ ↦ ?_
        rw [← evalVec_def, evalVec_smul]
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
      ring
    rw [hsum]
    refine Finset.sum_eq_zero fun ι _ ↦ ?_
    by_cases hp : ι.IsEvenParams
    · have hs_even : Even s := by
        have h0 := hp.1 (0 : Fin (k + 1))
        cases ι <;> simpa using h0
      have hs2 : 2 ≤ s := by
        rcases hs_even with ⟨r, hr⟩
        omega
      let fι : FEvenHarm (k + 2) s :=
        ⟨⟨gegenbauerPolyElem ι, gegenbauerPolyElem_mem_harmonicSubmodule ι⟩,
          (GegenbauerIndex.isFullyEvenPoly_iff ι).mpr hp⟩
      rw [hfev s₁ s hs₁ hs_even hs2 hst fι fι.2, mul_zero]
    · obtain ⟨i, hneg⟩ := GegenbauerIndex.isPartiallyOddPoly_of_not hp
      rw [sum_evalVec_eq_zero_of_polyCoordRefl_neg hfs s₁ hneg, mul_zero]

end Papers.arxiv_2406_04023
