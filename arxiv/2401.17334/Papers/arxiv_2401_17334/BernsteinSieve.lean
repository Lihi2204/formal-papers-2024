module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.BernsteinKantorovich
public import Papers.arxiv_2401_17334.Model

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Topology.MetricSpace.Holder

/-!
# Independence Specialization, Bernstein–Kantorovich Sieve, and Density Approximation

This module formalizes the quasi-MLE specialization under independence and the
Bernstein–Kantorovich copula sieve construction of Medovikov, Panchenko, and Prokhorov
(`arXiv:2401.17334v1`, Section `\label{section::sieve_mle}`, Subsection `\label{BersteinSieve}`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Independence / QMLE specialization**: `jointPDF_indep`, `logJointPDF_indep`,
   `componentScoreFun_indep`, `parametricScoreFun_indep`, and `empLogLik_indep` show that the
   copula density and score terms vanish under the independence copula density.
2. **Bernstein–Kantorovich sieve space**: `bernsteinSieveSpace` (`\Gamma_J`), membership of the
   independence and bivariate FGM copula densities, convexity, automatic inclusion in
   `copulaDensitySpace`, factored polynomial expansion, and interior Hölder log-copula
   regularity (`isHolderLogCopulaDensity_bernsteinKantorovichPDF`).
3. **Histogram grid cells and empirical weights**: `bernsteinHistCell` and
   `empiricalCopulaHistWeights`, `[0, 1]` bounds, and identification of population histogram cell
   probabilities `C.measure.real (bernsteinHistCell v)` with `copulaGridHyperrectWeights C J v`.
4. **Uniform sieve density approximation**: `exists_bernsteinSieveSpace_tendstoUniformlyOn` and
   `exists_bernsteinSieveSpace_uniform_approx`, showing uniform approximation of continuous copula
   densities on `[0, 1]^m` by `bernsteinSieveSpace m J` as `J → ∞`.

## Main declarations

* `Papers.«arxiv-2401.17334».jointPDF_indep`, `Papers.«arxiv-2401.17334».logJointPDF_indep`,
  `Papers.«arxiv-2401.17334».componentScoreFun_indep`,
  `Papers.«arxiv-2401.17334».parametricScoreFun_indep`,
  `Papers.«arxiv-2401.17334».empLogLik_indep`
* `Papers.«arxiv-2401.17334».bernsteinSieveSpace`,
  `Papers.«arxiv-2401.17334».indep_mem_bernsteinSieveSpace`,
  `Papers.«arxiv-2401.17334».fgm_mem_bernsteinSieveSpace_two`,
  `Papers.«arxiv-2401.17334».convex_bernsteinSieveSpace`,
  `Papers.«arxiv-2401.17334».bernsteinSieveSpace_subset_copulaDensitySpace`,
  `Papers.«arxiv-2401.17334».bernsteinKantorovich_eq_factored_sum`
* `Papers.«arxiv-2401.17334».isHolderLogCopulaDensity_bernsteinKantorovichPDF`,
  `Papers.«arxiv-2401.17334».bernsteinSieveSpace_subset_holderLogCopula`
* `Papers.«arxiv-2401.17334».bernsteinHistCell`,
  `Papers.«arxiv-2401.17334».empiricalCopulaHistWeights`,
  `Papers.«arxiv-2401.17334».measureReal_bernsteinHistCell_eq`,
  `Papers.«arxiv-2401.17334».isBernsteinCopulaWeights_measureReal_bernsteinHistCell`
* `Papers.«arxiv-2401.17334».exists_bernsteinSieveSpace_tendstoUniformlyOn`,
  `Papers.«arxiv-2401.17334».exists_bernsteinSieveSpace_uniform_approx`

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, lines 128–132, QMLE under independence): `jointPDF_indep`,
  `logJointPDF_indep`, `componentScoreFun_indep`, `parametricScoreFun_indep`, `empLogLik_indep`.
* `sieve_v2.tex` (`\label{section::sieve_mle}`, `\label{BersteinSieve}`, lines 200–201, 230–246,
  `\label{eq:bernstein-kantorovich-sieve}`): `bernsteinSieveSpace`,
  `indep_mem_bernsteinSieveSpace`, `fgm_mem_bernsteinSieveSpace_two`,
  `convex_bernsteinSieveSpace`, `bernsteinSieveSpace_subset_copulaDensitySpace`,
  `bernsteinKantorovich_eq_factored_sum`.
* `sieve_v2.tex` (lines 248–256, `\label{eq:hist}`): `bernsteinHistCell`,
  `empiricalCopulaHistWeights`, `empiricalCopulaHistWeights_nonneg`,
  `empiricalCopulaHistWeights_le_one`, `measureReal_bernsteinHistCell_eq`,
  `isBernsteinCopulaWeights_measureReal_bernsteinHistCell`.
* `sieve_v2.tex` (lines 201, 265–266, 336): `isHolderLogCopulaDensity_bernsteinKantorovichPDF`,
  `bernsteinSieveSpace_subset_holderLogCopula`, `exists_bernsteinSieveSpace_tendstoUniformlyOn`,
  `exists_bernsteinSieveSpace_uniform_approx`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Independence / QMLE Specialization -/

section IndependenceQMLE

variable {m p : ℕ}

/-- Under the independence copula density, the Sklar joint density reduces to the product of the
univariate marginal densities. -/
theorem jointPDF_indep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    jointPDF f β (MultivariateCopulaDensity.indep m) y = ∏ j : Fin m, f j β (y j) := by
  rw [jointPDF_apply, MultivariateCopulaDensity.indep_apply, mul_one]

/-- When all marginal densities are strictly positive at `y`, the Sklar joint log-density under
the independence copula equals the sum of the marginal log-densities. -/
theorem logJointPDF_indep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ)
    (hf_pos : ∀ j : Fin m, 0 < f j β (y j)) :
    logJointPDF f β (MultivariateCopulaDensity.indep m) y =
      ∑ j : Fin m, Real.log (f j β (y j)) := by
  have hc_pos : 0 < (MultivariateCopulaDensity.indep m : (Fin m → ℝ) → ℝ)
      (cdfTransform f β y) := by
    rw [MultivariateCopulaDensity.indep_apply]; exact zero_lt_one
  rw [logJointPDF_eq f β (MultivariateCopulaDensity.indep m) y hf_pos hc_pos,
    MultivariateCopulaDensity.indep_apply, Real.log_one, add_zero]

/-- Under the independence copula density, the copula derivative term in `componentScoreFun`
vanishes identically. -/
theorem componentScoreFun_indep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (q : Fin p) (y : Fin m → ℝ) :
    componentScoreFun f β₀ (MultivariateCopulaDensity.indep m) q y =
      ∑ j : Fin m,
        fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ (EuclideanSpace.single q 1) := by
  have hconst : (⇑(MultivariateCopulaDensity.indep m) : (Fin m → ℝ) → ℝ) = fun _ ↦ 1 :=
    funext (MultivariateCopulaDensity.indep_apply m)
  rw [componentScoreFun_apply, hconst]
  simp

/-- Under the independence copula density, `parametricScoreFun` simplifies to the sum of the
directional marginal log-density scores. -/
theorem parametricScoreFun_indep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (ν_β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    parametricScoreFun f β₀ (MultivariateCopulaDensity.indep m) ν_β y =
      ∑ j : Fin m, fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β := by
  have hconst : (⇑(MultivariateCopulaDensity.indep m) : (Fin m → ℝ) → ℝ) = fun _ ↦ 1 :=
    funext (MultivariateCopulaDensity.indep_apply m)
  rw [parametricScoreFun_apply, hconst]
  simp

/-- When all marginal densities are strictly positive on the sample `Y`, the empirical average
log-likelihood under the independence copula equals the QMLE marginal log-likelihood. -/
theorem empLogLik_indep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (N : ℕ)
    (Y : Fin N → Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p))
    (hf_pos : ∀ (i : Fin N) (j : Fin m), 0 < f j β (Y i j)) :
    empLogLik f N Y β (MultivariateCopulaDensity.indep m) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin m, Real.log (f j β (Y i j)) := by
  rw [empLogLik_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ logJointPDF_indep f β (Y i) (hf_pos i)

end IndependenceQMLE

/-! ### 2. Bernstein–Kantorovich Sieve Space and Interior Hölder Regularity -/

section BernsteinSieveSpace

/-- The `J`-th Bernstein–Kantorovich copula sieve space on `Fin m → ℝ`, consisting of
`bernsteinKantorovichPDF ω` for valid Bernstein–Kantorovich copula weight arrays `ω`. -/
def bernsteinSieveSpace (m J : ℕ) : Set ((Fin m → ℝ) → ℝ) :=
  {c | ∃ ω : (Fin m → Fin J) → ℝ,
    ProbabilityTheory.IsBernsteinCopulaWeights m J ω ∧
      c = ProbabilityTheory.bernsteinKantorovichPDF ω}

/-- Definitional unfolding of `bernsteinSieveSpace`. -/
theorem bernsteinSieveSpace_def (m J : ℕ) :
    bernsteinSieveSpace m J =
      {c | ∃ ω : (Fin m → Fin J) → ℝ,
        ProbabilityTheory.IsBernsteinCopulaWeights m J ω ∧
          c = ProbabilityTheory.bernsteinKantorovichPDF ω} := (rfl)

/-- Membership characterization for `bernsteinSieveSpace`. -/
@[simp, grind =]
theorem mem_bernsteinSieveSpace_iff {m J : ℕ} {c : (Fin m → ℝ) → ℝ} :
    c ∈ bernsteinSieveSpace m J ↔
      ∃ ω : (Fin m → Fin J) → ℝ,
        ProbabilityTheory.IsBernsteinCopulaWeights m J ω ∧
          c = ProbabilityTheory.bernsteinKantorovichPDF ω := Iff.rfl

/-- Every `bernsteinKantorovichPDF ω` with valid weights `ω` belongs to `bernsteinSieveSpace`. -/
theorem bernsteinKantorovichPDF_mem_bernsteinSieveSpace {m J : ℕ}
    {ω : (Fin m → Fin J) → ℝ} (hω : ProbabilityTheory.IsBernsteinCopulaWeights m J ω) :
    ProbabilityTheory.bernsteinKantorovichPDF ω ∈ bernsteinSieveSpace m J :=
  ⟨ω, hω, rfl⟩

/-- The independence copula density belongs to `bernsteinSieveSpace m J` for every `m` and
`J ≥ 1` (`[NeZero J]`). -/
theorem indep_mem_bernsteinSieveSpace (m J : ℕ) [NeZero J] :
    (MultivariateCopulaDensity.indep m : (Fin m → ℝ) → ℝ) ∈ bernsteinSieveSpace m J := by
  refine ⟨fun _ : Fin m → Fin J ↦ ((J : ℝ) ^ m)⁻¹,
    ProbabilityTheory.isBernsteinCopulaWeights_indep m J, funext fun u ↦ ?_⟩
  have h := congrFun
    (congrArg (fun d : MultivariateCopulaDensity m ↦ (d : (Fin m → ℝ) → ℝ))
      (ProbabilityTheory.bernsteinKantorovichCopulaDensity_indep m J)) u
  rw [ProbabilityTheory.bernsteinKantorovichCopulaDensity_apply] at h
  exact h.symm

/-- Every bivariate FGM copula density (`θ ∈ [-1, 1]`) lies in `bernsteinSieveSpace 2 2`. -/
theorem fgm_mem_bernsteinSieveSpace_two {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (MultivariateCopulaDensity.fgm (d := 2) θ hθ : (Fin 2 → ℝ) → ℝ) ∈
      bernsteinSieveSpace 2 2 := by
  refine ⟨fun v : Fin 2 → Fin 2 ↦ (1 + (-1 : ℝ) ^ ((v 0 : ℕ) + (v 1 : ℕ)) * θ) / 4,
    ProbabilityTheory.isBernsteinCopulaWeights_fgm hθ, funext fun u ↦ ?_⟩
  have h := congrFun
    (congrArg (fun d : MultivariateCopulaDensity 2 ↦ (d : (Fin 2 → ℝ) → ℝ))
      (ProbabilityTheory.bernsteinKantorovichCopulaDensity_two_eq_fgm hθ)) u
  rw [ProbabilityTheory.bernsteinKantorovichCopulaDensity_apply] at h
  exact h.symm

/-- `bernsteinSieveSpace m J` is a convex subset of `(Fin m → ℝ) → ℝ`. -/
theorem convex_bernsteinSieveSpace (m J : ℕ) : Convex ℝ (bernsteinSieveSpace m J) := by
  rintro _ ⟨ω₁, hω₁, rfl⟩ _ ⟨ω₂, hω₂, rfl⟩ a b ha hb hab
  let t : unitInterval := ⟨b, hb, by linarith⟩
  have ha_eq : a = 1 - (t : ℝ) := by dsimp [t]; linarith
  have hmix : ProbabilityTheory.IsBernsteinCopulaWeights m J
      (fun v ↦ a * ω₁ v + b * ω₂ v) := by
    simpa only [ha_eq] using hω₁.mix (t := t) hω₂
  refine ⟨fun v ↦ a * ω₁ v + b * ω₂ v, hmix, funext fun u ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.bernsteinKantorovichPDF_apply, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_assoc]

/-- Every element of `bernsteinSieveSpace m J` (`[NeZero J]`) is a genuine `m`-dimensional copula
density in `copulaDensitySpace m`, requiring no post-hoc normalization. -/
theorem bernsteinSieveSpace_subset_copulaDensitySpace (m J : ℕ) [NeZero J] :
    bernsteinSieveSpace m J ⊆ copulaDensitySpace m := by
  rintro c ⟨ω, hω, rfl⟩
  exact mem_copulaDensitySpace_iff.mpr
    (ProbabilityTheory.isMultivariateCopulaDensity_bernsteinKantorovichPDF hω)

/-- Every `c ∈ bernsteinSieveSpace m J` (`[NeZero J]`) admits the factored Bernstein–Beta
polynomial expansion with constrained weights `IsBernsteinCopulaWeights m J ω`. -/
theorem bernsteinKantorovich_eq_factored_sum {m J : ℕ} [NeZero J]
    {c : (Fin m → ℝ) → ℝ} (hc : c ∈ bernsteinSieveSpace m J) :
    ∃ ω : (Fin m → Fin J) → ℝ,
      ProbabilityTheory.IsBernsteinCopulaWeights m J ω ∧
      ∀ u : Fin m → ℝ,
        c u = (J : ℝ) ^ m * ∑ v : Fin m → Fin J,
          ω v * ∏ ℓ : Fin m,
            ((J - 1).choose (v ℓ : ℕ) : ℝ) * (u ℓ) ^ (v ℓ : ℕ) *
              (1 - u ℓ) ^ (J - 1 - (v ℓ : ℕ)) := by
  rcases mem_bernsteinSieveSpace_iff.mp hc with ⟨ω, hω, rfl⟩
  exact ⟨ω, hω, fun u ↦ ProbabilityTheory.bernsteinKantorovichPDF_eq_pow_mul_sum ω u⟩

private lemma isCompact_interiorBox (m : ℕ) (a b : ℝ) : IsCompact (interiorBox m a b) :=
  interiorBox_def m a b ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma convex_interiorBox (m : ℕ) (a b : ℝ) : Convex ℝ (interiorBox m a b) :=
  interiorBox_def m a b ▸ convex_pi fun _ _ ↦ convex_Icc a b

private lemma uniqueDiffOn_interiorBox {m : ℕ} {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (interiorBox m a b) := by
  refine uniqueDiffOn_convex (convex_interiorBox m a b) ?_
  let U : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo a b
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub : U ⊆ interiorBox m a b := fun x hx ↦
    mem_interiorBox_iff.mpr fun j ↦ Set.Ioo_subset_Icc_self (Set.mem_univ_pi.mp hx j)
  have hmid : (fun _ : Fin m ↦ (a + b) / 2) ∈ U :=
    Set.mem_univ_pi.mpr fun _ ↦ ⟨by linarith, by linarith⟩
  exact ⟨fun _ ↦ (a + b) / 2, interior_maximal hU_sub hU_open hmid⟩

/-- Every Bernstein–Kantorovich copula density with valid weights (`[NeZero J]`) satisfies the
interior Hölder log-copula regularity condition `IsHolderLogCopulaDensity m r` for every `r > 0`.
-/
theorem isHolderLogCopulaDensity_bernsteinKantorovichPDF {m J : ℕ} [NeZero J]
    {ω : (Fin m → Fin J) → ℝ} (hω : ProbabilityTheory.IsBernsteinCopulaWeights m J ω)
    {r : ℝ} (hr : 0 < r) :
    IsHolderLogCopulaDensity m r (ProbabilityTheory.bernsteinKantorovichPDF ω) := by
  let c := ProbabilityTheory.bernsteinKantorovichPDF ω
  let g : (Fin m → ℝ) → ℝ := fun u ↦ Real.log (c u)
  refine isHolderLogCopulaDensity_iff.mpr
    ⟨ProbabilityTheory.isMultivariateCopulaDensity_bernsteinKantorovichPDF hω, g, ?_, ?_⟩
  · intro u hu
    exact (Real.exp_log
      (ProbabilityTheory.bernsteinKantorovichPDF_pos_of_mem_copulaOpenCube hω.isProbDist hu)).symm
  · intro a b ha hab hb
    let K := interiorBox m a b
    let k : ℕ := Nat.ceil r - 1
    have hK_sub : K ⊆ copulaOpenCube (Fin m) := interiorBox_subset_copulaOpenCube ha hb
    have hK_compact : IsCompact K := isCompact_interiorBox m a b
    have hK_convex : Convex ℝ K := convex_interiorBox m a b
    have hK_ud : UniqueDiffOn ℝ K := uniqueDiffOn_interiorBox hab
    have hg_at : ∀ x ∈ K, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g x := fun x hx ↦
      ((ProbabilityTheory.contDiff_bernsteinKantorovichPDF ω _).contDiffAt).log
        (ProbabilityTheory.bernsteinKantorovichPDF_pos_of_mem_copulaOpenCube
          hω.isProbDist (hK_sub hx)).ne'
    have hg_k : ∀ x ∈ K, ContDiffAt ℝ k g x := fun x hx ↦
      (hg_at x hx).of_le (by exact_mod_cast Nat.le_succ k)
    have hg_on : ContDiffOn ℝ k g K := fun x hx ↦ (hg_k x hx).contDiffWithinAt
    refine ⟨hg_on, ?_⟩
    have hg_iter : ∀ x ∈ K, ContDiffAt ℝ 1 (iteratedFDeriv ℝ k g) x := fun x hx ↦
      (hg_at x hx).iteratedFDeriv_right (by norm_cast; omega)
    have hcont_iter : ContinuousOn (iteratedFDeriv ℝ k g) K := fun x hx ↦
      (hg_iter x hx).continuousAt.continuousWithinAt
    have hcont_fderiv : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ k g)) K := fun x hx ↦
      ((hg_iter x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
    obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hcont_iter
    obtain ⟨L₀, hL₀⟩ := hK_compact.exists_bound_of_continuousOn hcont_fderiv
    let M : ℝ≥0 := Real.toNNReal M₀
    let L : ℝ≥0 := Real.toNNReal L₀
    have hM_bound : ∀ x ∈ K, ‖iteratedFDeriv ℝ k g x‖ ≤ M := fun x hx ↦
      (hM₀ x hx).trans (Real.le_coe_toNNReal M₀)
    have hL_bound : ∀ x ∈ K, ‖fderiv ℝ (iteratedFDeriv ℝ k g) x‖₊ ≤ L := fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hL₀ x hx).trans (Real.le_coe_toNNReal L₀)
    have hLip : LipschitzOnWith L (iteratedFDeriv ℝ k g) K :=
      hK_convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x hx ↦ (hg_iter x hx).differentiableAt one_ne_zero) hL_bound
    have hceil_pos : 0 < Nat.ceil r := Nat.ceil_pos.mpr hr
    have hα_le : Real.toNNReal (r - (k : ℝ)) ≤ 1 := by
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one, sub_le_iff_le_add]
      have hk_eq : (k : ℝ) + 1 = (Nat.ceil r : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
      linarith [Nat.le_ceil r]
    have hHold : HolderOnWith (L + 2 * M) (Real.toNNReal (r - (k : ℝ)))
        (iteratedFDeriv ℝ k g) K :=
      hLip.holderOnWith_of_norm_le hM_bound hα_le
    refine ⟨L + 2 * M, fun x hx y hy ↦ ?_⟩
    have hfx : iteratedFDerivWithin ℝ k g K x = iteratedFDeriv ℝ k g x :=
      iteratedFDerivWithin_eq_iteratedFDeriv hK_ud (hg_k x hx) hx
    have hfy : iteratedFDerivWithin ℝ k g K y = iteratedFDeriv ℝ k g y :=
      iteratedFDerivWithin_eq_iteratedFDeriv hK_ud (hg_k y hy) hy
    dsimp only
    rw [hfx, hfy]
    exact hHold x hx y hy

/-- Every Bernstein–Kantorovich sieve space `bernsteinSieveSpace m J` (`[NeZero J]`) lies inside
the interior Hölder log-copula density class for every `r > 0`. -/
theorem bernsteinSieveSpace_subset_holderLogCopula (m J : ℕ) [NeZero J]
    {r : ℝ} (hr : 0 < r) :
    bernsteinSieveSpace m J ⊆ {c | IsHolderLogCopulaDensity m r c} := by
  rintro c ⟨ω, hω, rfl⟩
  exact isHolderLogCopulaDensity_bernsteinKantorovichPDF hω hr

end BernsteinSieveSpace

/-! ### 3. Histogram Grid Cells and Empirical Copula Weights -/

section HistogramCellsAndWeights

/-- Closed `m`-dimensional histogram grid cell
`∏ ℓ, [v ℓ / J, (v ℓ + 1) / J] ⊆ [0, 1]^m` indexed by `v : Fin m → Fin J`. -/
def bernsteinHistCell {m J : ℕ} (v : Fin m → Fin J) : Set (Fin m → ℝ) :=
  Set.univ.pi fun ℓ ↦ Set.Icc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ))

/-- Definitional unfolding of `bernsteinHistCell`. -/
theorem bernsteinHistCell_def {m J : ℕ} (v : Fin m → Fin J) :
    bernsteinHistCell v =
      Set.univ.pi fun ℓ ↦ Set.Icc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ)) := (rfl)

/-- Membership characterization for `bernsteinHistCell`. -/
@[simp, grind =]
theorem mem_bernsteinHistCell_iff {m J : ℕ} {v : Fin m → Fin J} {u : Fin m → ℝ} :
    u ∈ bernsteinHistCell v ↔
      ∀ ℓ : Fin m, u ℓ ∈ Set.Icc ((v ℓ : ℝ) / (J : ℝ)) (((v ℓ : ℝ) + 1) / (J : ℝ)) := by
  rw [bernsteinHistCell_def, Set.mem_univ_pi]

/-- Every histogram grid cell `bernsteinHistCell v` is Borel measurable. -/
theorem measurableSet_bernsteinHistCell {m J : ℕ} (v : Fin m → Fin J) :
    MeasurableSet (bernsteinHistCell v) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every histogram grid cell `bernsteinHistCell v` lies in `copulaUnitCube (Fin m)`. -/
theorem bernsteinHistCell_subset_copulaUnitCube {m J : ℕ} (v : Fin m → Fin J) :
    bernsteinHistCell v ⊆ copulaUnitCube (Fin m) := by
  intro u hu
  rw [mem_copulaUnitCube_iff]
  intro ℓ
  have hℓ := mem_bernsteinHistCell_iff.mp hu ℓ
  have h0 : 0 ≤ (v ℓ : ℝ) / (J : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : ((v ℓ : ℝ) + 1) / (J : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt (v ℓ).isLt) (Nat.cast_nonneg _)
  exact ⟨h0.trans hℓ.1, hℓ.2.trans h1⟩

/-- Empirical copula histogram weights `(1 / N) * ∑ i, 1_{H_v}(u_i)` over the `J^m` grid cells
`bernsteinHistCell v`. -/
def empiricalCopulaHistWeights {m J N : ℕ} (u : Fin N → Fin m → ℝ)
    (v : Fin m → Fin J) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i)

/-- Definitional unfolding of `empiricalCopulaHistWeights`. -/
theorem empiricalCopulaHistWeights_def {m J N : ℕ} (u : Fin N → Fin m → ℝ) :
    empiricalCopulaHistWeights (J := J) u = fun v : Fin m → Fin J ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i) := (rfl)

/-- Pointwise evaluation of `empiricalCopulaHistWeights`. -/
@[simp, grind =]
theorem empiricalCopulaHistWeights_apply {m J N : ℕ} (u : Fin N → Fin m → ℝ)
    (v : Fin m → Fin J) :
    empiricalCopulaHistWeights u v =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i) := (rfl)

/-- Empirical copula histogram weights are nonnegative. -/
theorem empiricalCopulaHistWeights_nonneg {m J N : ℕ} (u : Fin N → Fin m → ℝ)
    (v : Fin m → Fin J) : 0 ≤ empiricalCopulaHistWeights u v := by
  rw [empiricalCopulaHistWeights_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Empirical copula histogram weights are bounded above by `1`. -/
theorem empiricalCopulaHistWeights_le_one {m J N : ℕ} (u : Fin N → Fin m → ℝ)
    (v : Fin m → Fin J) : empiricalCopulaHistWeights u v ≤ 1 := by
  rw [empiricalCopulaHistWeights_apply]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum : ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i) ≤ (N : ℝ) := by
      calc ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i)
          ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, Set.indicator (bernsteinHistCell v) 1 (u i)
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- For any atomless copula `C : MultivariateCopula m` (`[NeZero m]`), the `C.measure`-probability
of the closed histogram cell `bernsteinHistCell v` equals `copulaGridHyperrectWeights C J v`,
since grid boundary hyperplanes have `C.measure`-measure zero. -/
theorem measureReal_bernsteinHistCell_eq {m J : ℕ} [NeZero m] (C : MultivariateCopula m)
    (v : Fin m → Fin J) :
    C.measure.real (bernsteinHistCell v) =
      ProbabilityTheory.copulaGridHyperrectWeights C J v := by
  rw [ProbabilityTheory.copulaGridHyperrectWeights_eq_measureReal]
  refine measureReal_congr ?_
  have hbd : ∀ ℓ : Fin m, ∀ᵐ x ∂C.measure, x ℓ ≠ (v ℓ : ℝ) / (J : ℝ) := fun ℓ ↦
    ae_iff.mpr (by simpa using C.measure_eval_eq_zero ℓ ((v ℓ : ℝ) / (J : ℝ)))
  filter_upwards [ae_all_iff.mpr hbd] with x hx
  simp only [mem_bernsteinHistCell_iff, Set.mem_univ_pi, Set.mem_Icc, Set.mem_Ioc]
  exact forall_congr' fun ℓ ↦
    ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (hx ℓ).symm, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩

/-- For any copula `C : MultivariateCopula m` (`[NeZero m]`, `[NeZero J]`), the closed histogram
cell probabilities `v ↦ C.measure.real (bernsteinHistCell v)` satisfy
`IsBernsteinCopulaWeights m J`. -/
theorem isBernsteinCopulaWeights_measureReal_bernsteinHistCell {m J : ℕ} [NeZero m] [NeZero J]
    (C : MultivariateCopula m) :
    ProbabilityTheory.IsBernsteinCopulaWeights m J
      (fun v ↦ C.measure.real (bernsteinHistCell v)) := by
  simpa only [measureReal_bernsteinHistCell_eq] using
    ProbabilityTheory.isBernsteinCopulaWeights_copulaGridHyperrectWeights C J

end HistogramCellsAndWeights

/-! ### 4. Uniform Sieve Density Approximation -/

section UniformSieveApproximation

/-- The Bernstein–Kantorovich copula density built from the hyperrectangle grid cell weights of
any `C : MultivariateCopula m` (`[NeZero m]`, `[NeZero J]`) lies in `bernsteinSieveSpace m J`. -/
theorem bernsteinKantorovichPDF_copulaGridHyperrectWeights_mem {m J : ℕ} [NeZero m] [NeZero J]
    (C : MultivariateCopula m) :
    ProbabilityTheory.bernsteinKantorovichPDF
      (ProbabilityTheory.copulaGridHyperrectWeights C J) ∈ bernsteinSieveSpace m J :=
  bernsteinKantorovichPDF_mem_bernsteinSieveSpace
    (ProbabilityTheory.isBernsteinCopulaWeights_copulaGridHyperrectWeights C J)

/-- Every continuous copula density `c ∈ copulaDensitySpace m` (`[NeZero m]`) is the uniform
limit on `copulaUnitCube (Fin m)` of a sequence `cSieve J ∈ bernsteinSieveSpace m J` (`J ≥ 1`). -/
theorem exists_bernsteinSieveSpace_tendstoUniformlyOn {m : ℕ} [NeZero m]
    {c : (Fin m → ℝ) → ℝ} (hc : c ∈ copulaDensitySpace m)
    (hc_cont : ContinuousOn c (copulaUnitCube (Fin m))) :
    ∃ cSieve : ℕ → (Fin m → ℝ) → ℝ,
      (∀ J : ℕ, 1 ≤ J → cSieve J ∈ bernsteinSieveSpace m J) ∧
        TendstoUniformlyOn cSieve c atTop (copulaUnitCube (Fin m)) := by
  have hc' : ProbabilityTheory.IsMultivariateCopulaDensity m c :=
    mem_copulaDensitySpace_iff.mp hc
  refine ⟨fun J ↦ ProbabilityTheory.bernsteinKantorovichPDF
      (ProbabilityTheory.copulaGridHyperrectWeights hc'.copula J), fun J hJ ↦ ?_, ?_⟩
  · let _ : NeZero J := ⟨by omega⟩
    exact bernsteinKantorovichPDF_copulaGridHyperrectWeights_mem hc'.copula
  · exact ProbabilityTheory.tendstoUniformlyOn_bernsteinKantorovichPDF hc' hc_cont

/-- Quantitative uniform density approximation: for every continuous copula density
`c ∈ copulaDensitySpace m` (`[NeZero m]`) and `ε > 0`, there exist `J ≥ 1` and
`cJ ∈ bernsteinSieveSpace m J` approximating `c` within `ε` uniformly on `[0, 1]^m`. -/
theorem exists_bernsteinSieveSpace_uniform_approx {m : ℕ} [NeZero m]
    {c : (Fin m → ℝ) → ℝ} (hc : c ∈ copulaDensitySpace m)
    (hc_cont : ContinuousOn c (copulaUnitCube (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ cJ ∈ bernsteinSieveSpace m J,
      ∀ u ∈ copulaUnitCube (Fin m), |cJ u - c u| < ε := by
  obtain ⟨cSieve, hcSieve_mem, hcSieve_tend⟩ :=
    exists_bernsteinSieveSpace_tendstoUniformlyOn hc hc_cont
  rw [Metric.tendstoUniformlyOn_iff] at hcSieve_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcSieve_tend ε hε)
  refine ⟨max N 1, le_max_right N 1, cSieve (max N 1), hcSieve_mem _ (le_max_right N 1),
    fun u hu ↦ ?_⟩
  simpa only [Real.dist_eq, abs_sub_comm] using hN (max N 1) (le_max_left N 1) u hu

end UniformSieveApproximation

end Papers.arxiv_2401_17334

end
