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

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardy
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Polynomial Density and Weak-* Carrier Properties for Polydisc Hardy Spaces

Establishes polynomial density and weak-* carrier properties of $H^p(\mathbb{D}^n)$
($0 < p < \infty$ and $p = \infty$ weak-*) for Corollary 3.6 and Theorem 3.8 of Jaikishan,
Sneh Lata, and Dinesh Singh, *"A several variables Kowalski-Słodkowski theorem for topological
spaces"* (`arXiv:2410.04131`). All proofs use only the standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2410_04131

/-! ### Section 1: Shared Analytic and Algebraic Helpers -/

section SharedHelpers

private abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)
private noncomputable def radialSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
private lemma radialSeq_nonneg (k : ℕ) : 0 ≤ radialSeq k := by
  dsimp [radialSeq]
  linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 2)
    (by positivity)]
private lemma radialSeq_lt_one (k : ℕ) : radialSeq k < 1 := by
  dsimp [radialSeq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
private lemma radialSeq_mono : Monotone radialSeq := fun k₁ k₂ hk ↦ by
  dsimp [radialSeq]
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k₁ + 2)
    (show (k₁ : ℝ) + 2 ≤ k₂ + 2 by exact_mod_cast Nat.add_le_add_right hk 2)]
private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  change Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within radialSeq tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)
private lemma tendsto_radialSeq_pow_complex (m : ℕ) :
    Tendsto (fun k : ℕ ↦ ((radialSeq k ^ m : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  simpa only [Function.comp_def, one_pow, Complex.ofReal_one] using
    ((Complex.continuous_ofReal.comp (continuous_pow m)).tendsto (1 : ℝ)).comp tendsto_radialSeq

private noncomputable def mvPolyLinearMap {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ)
    (v : (Fin n → ℕ) → E) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] E where
  toFun q := ∑ α ∈ q.support, q.coeff α • v (fun i ↦ α i)
  map_add' q₁ q₂ := by
    classical
    have hs : ∀ (p : MvPolynomial (Fin n) ℂ) (s : Finset (Fin n →₀ ℕ)), p.support ⊆ s →
        ∑ α ∈ p.support, p.coeff α • v (fun i ↦ α i) = ∑ α ∈ s, p.coeff α • v (fun i ↦ α i) :=
      fun _ _ h ↦ Finset.sum_subset h fun _ _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [hs _ (q₁.support ∪ q₂.support) MvPolynomial.support_add, hs _ _ Finset.subset_union_left,
      hs _ _ Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ add_smul (q₁.coeff α) (q₂.coeff α) _
  map_smul' c q := by
    classical
    have hsub : (c • q).support ⊆ q.support := fun α hα ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hα
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα)
    rw [RingHom.id_apply, Finset.sum_subset hsub fun _ _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul], Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma mvPolyLinearMap_monomial {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ)
    (v : (Fin n → ℕ) → E) (α : Fin n →₀ ℕ) (c : ℂ) :
    mvPolyLinearMap n v (MvPolynomial.monomial α c) = c • v (fun i ↦ α i) := by
  classical
  change ∑ β ∈ (MvPolynomial.monomial α c).support, _ = _
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma mvPolyLinearMap_eval {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ)
    (v : (Fin n → ℕ) → E) (ev : E →ₗ[ℂ] ℂ) (z : Fin n → ℂ)
    (hv : ∀ β : Fin n → ℕ, ev (v β) = ∏ i : Fin n, z i ^ β i) (q : MvPolynomial (Fin n) ℂ) :
    ev (mvPolyLinearMap n v q) = MvPolynomial.eval z q := by
  classical
  change ev (∑ α ∈ q.support, q.coeff α • v (fun i ↦ α i)) = _
  rw [map_sum, MvPolynomial.eval_eq']
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, hv]

private lemma summable_pi_prod_nonneg {α : Type*} {n : ℕ} {f : Fin n → α → ℝ}
    (hf0 : ∀ i k, 0 ≤ f i k) (hfs : ∀ i, Summable (f i)) :
    Summable (fun β : Fin n → α ↦ ∏ i : Fin n, f i (β i)) := by
  classical
  refine summable_of_sum_le (c := ∏ i : Fin n, ∑' k : α, f i k)
    (fun β ↦ Finset.prod_nonneg fun i _ ↦ hf0 i (β i)) fun S ↦ ?_
  let K : Fin n → Finset α := fun i ↦ S.image fun β ↦ β i
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun β hβ ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hβ)
    fun _ _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 i _).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 i k)
    fun i _ ↦ (hfs i).sum_le_tsum (K i) fun k _ ↦ hf0 i k

private lemma summable_pi_geom_nat {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun β : Fin n → ℕ ↦ ∏ i : Fin n, q ^ β i) :=
  summable_pi_prod_nonneg (fun _ _ ↦ pow_nonneg hq0 _) fun _ ↦
    (hasSum_geometric_of_lt_one hq0 hq1).summable

private lemma hasSum_taylor_unitPolydisc {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun β : Fin n → ℕ ↦ (∏ i : Fin n, z i ^ β i) * Complex.holomorphicTaylorCoeff f 0 β)
      (f z) := by
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i : Fin n, ‖z i‖ < R := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      set t₀ : ℝ := Finset.univ.sup' hne (fun i ↦ ‖z i‖)
      have ht₀0 : 0 ≤ t₀ := (norm_nonneg _).trans (Finset.le_sup' (f := fun i ↦ ‖z i‖)
        (Finset.mem_univ ⟨0, hn⟩))
      have ht₀1 : t₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ mem_unitPolydisc_iff.mp hz i
      exact ⟨(t₀ + 1) / 2, by linarith, by linarith, fun i ↦
        lt_of_le_of_lt (Finset.le_sup' (f := fun i ↦ ‖z i‖) (Finset.mem_univ i)) (by linarith)⟩
  obtain ⟨R, hR0, hR1, hzR⟩ := hR_ex
  simpa only [Pi.zero_apply, sub_zero, smul_eq_mul] using
    Complex.hasSum_holomorphicTaylorCoeff (isOpen_unitPolydisc n) hf (c := (0 : Fin n → ℂ))
      (fun _ ↦ hR0) (fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦
        (by simpa [Metric.mem_closedBall] using hw i trivial : ‖w i‖ ≤ R).trans_lt hR1)
      fun i _ ↦ by simpa [Metric.mem_ball] using hzR i

private lemma cauchy_radial_bound {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) {r ρ M : ℝ}
    (hr0 : 0 ≤ r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hbd : ∀ ζ ∈ Set.univ.pi (fun _ : Fin n ↦ Metric.sphere (0 : ℂ) ρ), ‖f ζ‖ ≤ M)
    (β : Fin n → ℕ) :
    r ^ (∑ i : Fin n, β i) * ‖Complex.holomorphicTaylorCoeff f 0 β‖ ≤
      M * ∏ i : Fin n, (r / ρ) ^ β i := by
  have hc := Complex.norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc n) hf
    (c := (0 : Fin n → ℂ)) (R := fun _ ↦ ρ) (fun _ ↦ hρ0)
    (fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ).trans_lt hρ1) hbd β
  refine (mul_le_mul_of_nonneg_left hc (pow_nonneg hr0 _)).trans_eq ?_
  rw [← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [mul_pow, div_eq_mul_inv]

private lemma isCompleteReinhardt_unitPolydisc (n : ℕ) :
    Complex.IsCompleteReinhardt (unitPolydisc n) :=
  Complex.isCompleteReinhardt_iff.mpr fun _ _ hz hw ↦
    mem_unitPolydisc_iff.mpr fun i ↦ (hw i).trans_lt (mem_unitPolydisc_iff.mp hz i)

end SharedHelpers

/-! ### Section 2: Torus Fourier Characters and Polydisc Poisson Kernel -/

section TorusAndPoisson

private lemma continuous_finset_prod_aux {ι X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha, Function.comp_def] using
      continuous_mul.comp ((hf a (Finset.mem_insert_self a s)).prodMk
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private noncomputable def torusChar (n : ℕ) (α : Fin n → ℤ) : C(Torus n, ℂ) :=
  ⟨fun θ ↦ ∏ i : Fin n, fourier (T := 1) (α i) (θ i),
    continuous_finset_prod_aux _ fun i _ ↦
      (fourier (T := 1) (α i)).continuous.comp (continuous_apply i)⟩
private lemma torusChar_apply (n : ℕ) (α : Fin n → ℤ) (θ : Torus n) :
    torusChar n α θ = ∏ i : Fin n, fourier (T := 1) (α i) (θ i) := rfl
private lemma torusChar_zero (n : ℕ) : torusChar n 0 = 1 := by ext θ; simp [torusChar_apply]
private lemma torusChar_add (n : ℕ) (α β : Fin n → ℤ) :
    torusChar n (α + β) = torusChar n α * torusChar n β := by
  ext θ; simp [torusChar_apply, Finset.prod_mul_distrib]
private lemma torusChar_neg (n : ℕ) (α : Fin n → ℤ) :
    torusChar n (-α) = star (torusChar n α) := by ext θ; simp [torusChar_apply, RCLike.star_def]
private lemma norm_torusChar_apply (n : ℕ) (α : Fin n → ℤ) (θ : Torus n) :
    ‖torusChar n α θ‖ = 1 := by
  rw [torusChar_apply, norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe]
private lemma norm_torusChar_le (n : ℕ) (α : Fin n → ℤ) : ‖torusChar n α‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun θ ↦ (norm_torusChar_apply n α θ).le

private lemma polydiscRadialPoint_pow_eq {n : ℕ} (r : ℝ) (θ : Torus n) (β : Fin n → ℕ) :
    (∏ i : Fin n, polydiscRadialPoint (fun _ ↦ r) θ i ^ β i) =
      ((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * torusChar n (fun i ↦ (β i : ℤ)) θ := by
  simp only [polydiscRadialPoint_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, torusChar_apply]
  congr 1
  · push_cast; rfl
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← PolydiscHardyCore.circleChar_def, PolydiscHardyCore.circleChar_pow]

private lemma integral_torusChar (n : ℕ) (α : Fin n → ℤ) :
    ∫ θ, torusChar n α θ ∂(polydiscTorusMeasure n) = if α = 0 then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [polydiscTorusMeasure_def]
  change ∫ θ : Torus n, (∏ i : Fin n, fourier (T := 1) (α i) (θ i))
    ∂(Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle (T := 1)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [show ∀ i : Fin n,
    ∫ t : AddCircle (1 : ℝ), fourier (T := 1) (α i) t ∂AddCircle.haarAddCircle =
      if α i = 0 then 1 else 0 from fun i ↦ by
    by_cases hk : α i = 0
    · simp [hk, MeasureTheory.probReal_univ]
    · have hfc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-(α i))
      simp only [Pi.single_apply, neg_eq_zero, hk, ↓reduceIte, fourierCoeff, neg_neg, smul_eq_mul,
        mul_one] at hfc
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; exact hfc]
  by_cases hα : α = 0
  · subst hα; simp
  · have ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! h; exact hα (funext h)
    simp only [hα, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma torusTrigSubalgebra_dense (n : ℕ) :
    (Submodule.span ℂ (Set.range (torusChar n))).topologicalClosure = ⊤ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let A : StarSubalgebra ℂ C(Torus n, ℂ) :=
    { toSubalgebra :=
      { carrier := (Submodule.span ℂ (Set.range (torusChar n)) : Set C(Torus n, ℂ))
        mul_mem' := fun {f g} hf hg ↦ by
          refine Submodule.span_induction (p := fun x _ ↦ x * g ∈ _) ?_ (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
            (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hf
          rintro _ ⟨α, rfl⟩
          refine Submodule.span_induction (p := fun y _ ↦ torusChar n α * y ∈ _) ?_ (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
            (fun c _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) hg
          rintro _ ⟨β, rfl⟩; rw [← torusChar_add]; exact Submodule.subset_span ⟨α + β, rfl⟩
        one_mem' := by rw [← torusChar_zero n]; exact Submodule.subset_span ⟨0, rfl⟩
        add_mem' := Submodule.add_mem _
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun c ↦ by
          rw [show algebraMap ℂ C(Torus n, ℂ) c = c • torusChar n 0 by
            ext θ; simp [torusChar_apply]]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩) }
      star_mem' := fun {f} hf ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ star x ∈ _) ?_ (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem _ hx hy)
          (fun c _ _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ (star c) hx) hf
        rintro _ ⟨α, rfl⟩; rw [← torusChar_neg]; exact Submodule.subset_span ⟨-α, rfl⟩ }
  have hsep : A.SeparatesPoints := fun θ φ hne ↦ by
    have ⟨i, hi⟩ : ∃ i : Fin n, θ i ≠ φ i := by by_contra! h; exact hne (funext h)
    obtain ⟨_, ⟨f, hf, rfl⟩, hne_f⟩ := fourierSubalgebra_separatesPoints (T := (1 : ℝ)) hi
    let lift : C(AddCircle (1 : ℝ), ℂ) →ₗ[ℂ] C(Torus n, ℂ) :=
      ⟨⟨fun g ↦ g.comp (ContinuousMap.eval i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    refine ⟨lift f, ⟨lift f, ?_, rfl⟩, hne_f⟩
    refine Submodule.span_induction (p := fun g _ ↦ lift g ∈ _) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
      (by rwa [← fourierSubalgebra_coe])
    rintro _ ⟨k, rfl⟩
    rw [show lift (fourier (T := 1) k) = torusChar n (Pi.single i k) by
      ext ψ; rw [torusChar_apply, Finset.prod_eq_single i]
      · simp [lift]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h]
    exact Submodule.subset_span ⟨Pi.single i k, rfl⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  ext f; simp only [Submodule.mem_top, iff_true]
  exact (htop.symm ▸ (trivial : f ∈ (⊤ : StarSubalgebra ℂ C(Torus n, ℂ))) :
    f ∈ A.topologicalClosure)

/-- The dual Fourier test character $\theta \mapsto \prod_{i=1}^n e^{-2\pi i \alpha_i \theta_i}$
viewed in $L^1(\mathbb{T}^n)$ with respect to `polydiscTorusMeasure n`. -/
noncomputable def torusFourierLp (n : ℕ) (α : Fin n → ℤ) : Lp ℂ 1 (polydiscTorusMeasure n) :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ContinuousMap.toLp 1 (polydiscTorusMeasure n) ℂ (torusChar n (-α))

theorem torusFourierLp_ae_eq (n : ℕ) (α : Fin n → ℤ) :
    (torusFourierLp n α : (Fin n → AddCircle (1 : ℝ)) → ℂ) =ᵐ[polydiscTorusMeasure n]
      fun θ ↦ ∏ i : Fin n, fourier (T := 1) (-(α i)) (θ i) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact ContinuousMap.coeFn_toLp (p := 1) (μ := polydiscTorusMeasure n) (𝕜 := ℂ)
    (torusChar n (-α))

private lemma norm_torusFourierLp (n : ℕ) (α : Fin n → ℤ) : ‖torusFourierLp n α‖ = 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hcongr : ∫ θ, ‖torusFourierLp n α θ‖ ∂(polydiscTorusMeasure n) =
      ∫ _θ, (1 : ℝ) ∂(polydiscTorusMeasure n) :=
    integral_congr_ae <| (torusFourierLp_ae_eq n α).mono fun θ hθ ↦ by
      dsimp only; rw [hθ]; exact norm_torusChar_apply n (-α) θ
  rw [hcongr, integral_const, MeasureTheory.probReal_univ, one_smul]

private lemma dense_span_torusFourierLp (n : ℕ) :
    (Submodule.span ℂ (Set.range (torusFourierLp n))).topologicalClosure = ⊤ := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let φ : C(Torus n, ℂ) →L[ℂ] Lp ℂ 1 (polydiscTorusMeasure n) :=
    ContinuousMap.toLp 1 (polydiscTorusMeasure n) ℂ
  have hdense_toLp : DenseRange φ :=
    ContinuousMap.toLp_denseRange (E := ℂ) (μ := polydiscTorusMeasure n) (𝕜 := ℂ) ENNReal.one_ne_top
  have hdense_span : Dense (Submodule.span ℂ (Set.range (torusChar n)) : Set C(Torus n, ℂ)) := by
    simpa [Submodule.topologicalClosure_coe, dense_iff_closure_eq] using
      congrArg (fun S : Submodule ℂ C(Torus n, ℂ) ↦ (S : Set C(Torus n, ℂ)))
        (torusTrigSubalgebra_dense n)
  have hsub : φ '' (Submodule.span ℂ (Set.range (torusChar n)) : Set C(Torus n, ℂ)) ⊆
      (Submodule.span ℂ (Set.range (torusFourierLp n)) :
        Set (Lp ℂ 1 (polydiscTorusMeasure n))) := by
    rintro _ ⟨g, hg, rfl⟩
    refine Submodule.span_induction (p := fun x _ ↦ φ x ∈ _) ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hg
    rintro _ ⟨α, rfl⟩; rw [show torusChar n α = torusChar n (-(-α)) by rw [neg_neg]]
    exact Submodule.subset_span ⟨-α, rfl⟩
  ext x; simp only [Submodule.mem_top, iff_true]
  exact ((hdense_toLp.dense_image φ.continuous hdense_span).mono hsub) x

private lemma strongDual_ext_of_torusFourierLp (n : ℕ)
    {Λ₁ Λ₂ : StrongDual ℂ (Lp ℂ 1 (polydiscTorusMeasure n))}
    (h : ∀ α : Fin n → ℤ, Λ₁ (torusFourierLp n α) = Λ₂ (torusFourierLp n α)) : Λ₁ = Λ₂ := by
  have hcl : (Submodule.span ℂ (Set.range (torusFourierLp n))).topologicalClosure ≤
      LinearMap.ker (Λ₁ - Λ₂).toLinearMap :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by rintro _ ⟨α, rfl⟩; simp [h α])
      (isClosed_eq (Λ₁ - Λ₂).continuous continuous_const)
  rw [dense_span_torusFourierLp n] at hcl
  ext x; exact sub_eq_zero.mp (hcl trivial)

private noncomputable def diskPoisson (w : ℂ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  (1 - ‖w‖ ^ 2) / ‖(1 : ℂ) - w * star (PolydiscHardyCore.circleChar θ)‖ ^ 2
private noncomputable def poissonCoeff (w : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then w ^ k.natAbs else star w ^ k.natAbs
private lemma norm_poissonCoeff (w : ℂ) (k : ℤ) : ‖poissonCoeff w k‖ = ‖w‖ ^ k.natAbs := by
  unfold poissonCoeff; split_ifs <;> simp

private lemma exists_diskPoisson_eq (w : ℂ) :
    ∃ φ : AddCircle (1 : ℝ), (‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ = w ∧
      ∀ θ, diskPoisson w θ = PolydiscHardyCore.poissonKernel ‖w‖ (φ - θ) := by
  set φ : AddCircle (1 : ℝ) := ((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have hφ : (‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ = w := by
    rw [PolydiscHardyCore.circleChar_def, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
      ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      (Complex.arg w : ℂ) * Complex.I by push_cast; field_simp [hpi]]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨φ, hφ, fun θ ↦ ?_⟩
  rw [diskPoisson, PolydiscHardyCore.poissonKernel_def, show w *
    star (PolydiscHardyCore.circleChar θ) = (‖w‖ : ℂ) * PolydiscHardyCore.circleChar (φ - θ) by
      conv_lhs => rw [← hφ]
      rw [mul_assoc, ← PolydiscHardyCore.circleChar_neg, ← PolydiscHardyCore.circleChar_add,
        ← sub_eq_add_neg]]

private lemma hasSum_diskPoisson {w : ℂ} (hw : ‖w‖ < 1) (θ : AddCircle (1 : ℝ)) :
    HasSum (fun k : ℤ ↦ poissonCoeff w k * fourier (T := 1) (-k) θ) (diskPoisson w θ : ℂ) := by
  obtain ⟨φ, hφ, heq⟩ := exists_diskPoisson_eq w
  rw [heq θ]
  refine (PolydiscHardyCore.hasSum_poissonKernel (norm_nonneg w) hw (φ - θ)).congr_fun fun k ↦ ?_
  rw [show fourier (T := 1) k (φ - θ) = PolydiscHardyCore.circleChar φ ^ k *
    fourier (T := 1) (-k) θ by
      rw [← PolydiscHardyCore.circleChar_zpow k (φ - θ), ← PolydiscHardyCore.circleChar_zpow (-k) θ,
        sub_eq_add_neg, PolydiscHardyCore.circleChar_add, mul_zpow, zpow_neg,
        PolydiscHardyCore.circleChar_neg, ← PolydiscHardyCore.circleChar_inv, inv_zpow],
    ← mul_assoc]
  congr 1; unfold poissonCoeff; split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.natAbs_natCast, zpow_natCast]; conv_lhs => rw [← hφ]
    rw [mul_pow]; push_cast; rfl
  · push Not at hk
    rw [show k = -(k.natAbs : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
      PolydiscHardyCore.circleChar_inv, Int.natAbs_neg, Int.natAbs_natCast]
    conv_lhs => rw [← hφ]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_pow]; push_cast; ring

private lemma hasSum_pi_prod_int : ∀ {n : ℕ} {f : Fin n → ℤ → ℂ} {L : Fin n → ℂ},
    (∀ i, Summable fun k : ℤ ↦ ‖f i k‖) → (∀ i, HasSum (f i) (L i)) →
    HasSum (fun α : Fin n → ℤ ↦ ∏ i : Fin n, f i (α i)) (∏ i : Fin n, L i)
  | 0, _, _, _, _ => by
    have hEq : (fun _ : Fin 0 → ℤ ↦ (1 : ℂ)) = fun α ↦ if α = 0 then (1 : ℂ) else 0 :=
      funext fun α ↦ by simp [Subsingleton.elim α 0]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, hEq] using hasSum_ite_eq (0 : Fin 0 → ℤ) 1
  | n + 1, f, L, hnorm, hsum => by
    have ih := hasSum_pi_prod_int (f := fun j : Fin n ↦ f j.succ) (L := fun j ↦ L j.succ)
      (fun j ↦ hnorm j.succ) (fun j ↦ hsum j.succ)
    have hnorm_tail : Summable (fun β : Fin n → ℤ ↦ ‖∏ j : Fin n, f j.succ (β j)‖) := by
      simpa only [norm_prod] using summable_pi_prod_nonneg (fun _ _ ↦ norm_nonneg _)
        (fun j ↦ hnorm j.succ)
    have hprod : HasSum (fun p : ℤ × (Fin n → ℤ) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
        (L 0 * ∏ j : Fin n, L j.succ) := by
      rw [← (hsum 0).tsum_eq, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm (hnorm 0) hnorm_tail]
      exact (summable_mul_of_summable_norm (hnorm 0) hnorm_tail).hasSum
    let e : (Fin (n + 1) → ℤ) ≃ ℤ × (Fin n → ℤ) :=
      ⟨fun α ↦ (α 0, fun j ↦ α j.succ), fun p ↦ Fin.cons p.1 p.2,
        fun α ↦ by ext i; cases i using Fin.cases <;> simp, fun p ↦ by ext <;> simp⟩
    rw [Fin.prod_univ_succ]
    exact (e.hasSum_iff.mpr hprod).congr_fun fun α ↦ by simp [e, Fin.prod_univ_succ]

private noncomputable def polydiscPoissonCont (n : ℕ) (z : Fin n → ℂ) : C(Torus n, ℂ) := by
  classical
  exact if hz : z ∈ unitPolydisc n then
    ⟨fun θ ↦ ((∏ i : Fin n, diskPoisson (z i) (θ i) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp <| continuous_finset_prod_aux _ fun i _ ↦ by
        obtain ⟨φ, _, heq⟩ := exists_diskPoisson_eq (z i)
        have hcont : Continuous (diskPoisson (z i)) := by
          rw [funext heq]
          exact (PolydiscHardyCore.continuous_poissonKernel (norm_nonneg _)
            (mem_unitPolydisc_iff.mp hz i)).comp (continuous_const.sub continuous_id)
        exact hcont.comp (continuous_apply i)⟩
  else 0
private lemma polydiscPoissonCont_apply_of_mem {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n)
    (θ : Torus n) :
    polydiscPoissonCont n z θ = ((∏ i : Fin n, diskPoisson (z i) (θ i) : ℝ) : ℂ) := by
  classical
  simp [polydiscPoissonCont, hz]

/-- The polydisc Poisson kernel at `z ∈ unitPolydisc n` viewed in `Lp ℂ 1 (polydiscTorusMeasure n)`
(and `0` for `z ∉ unitPolydisc n`). -/
noncomputable def polydiscPoissonKernelLp (n : ℕ) (z : Fin n → ℂ) :
    Lp ℂ 1 (polydiscTorusMeasure n) :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ContinuousMap.toLp 1 (polydiscTorusMeasure n) ℂ (polydiscPoissonCont n z)

theorem polydiscPoissonKernelLp_ae_eq (n : ℕ) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (polydiscPoissonKernelLp n z : (Fin n → AddCircle (1 : ℝ)) → ℂ) =ᵐ[polydiscTorusMeasure n]
      fun θ ↦ ((∏ i : Fin n,
        (1 - ‖z i‖ ^ 2) / ‖(1 : ℂ) - z i * star (fourier (T := 1) (1 : ℤ) (θ i))‖ ^ 2 : ℝ) :
        ℂ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  dsimp only [polydiscPoissonKernelLp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := polydiscTorusMeasure n) (𝕜 := ℂ)
    (polydiscPoissonCont n z)] with θ hθ
  rw [hθ, polydiscPoissonCont_apply_of_mem hz]; congr 1

private lemma norm_polydiscPoissonKernelLp {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖polydiscPoissonKernelLp n z‖ = 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  have hcongr : ∫ θ, ‖polydiscPoissonKernelLp n z θ‖ ∂(polydiscTorusMeasure n) =
      ∫ θ, ∏ i : Fin n, diskPoisson (z i) (θ i) ∂(polydiscTorusMeasure n) := by
    refine integral_congr_ae ?_; dsimp only [polydiscPoissonKernelLp]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (μ := polydiscTorusMeasure n) (𝕜 := ℂ)
      (polydiscPoissonCont n z)] with θ hθ
    rw [hθ, polydiscPoissonCont_apply_of_mem hz, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ by
        obtain ⟨φ, _, heq⟩ := exists_diskPoisson_eq (z i); rw [heq]
        exact (PolydiscHardyCore.poissonKernel_pos (norm_nonneg _)
          (mem_unitPolydisc_iff.mp hz i) _).le)]
  rw [hcongr, polydiscTorusMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    obtain ⟨φ, _, heq⟩ := exists_diskPoisson_eq (z i); simp_rw [heq]
    simpa [PolydiscHardyCore.unitCircleMeasure_def] using
      PolydiscHardyCore.integral_poissonKernel_sub (norm_nonneg _) (mem_unitPolydisc_iff.mp hz i) φ

private lemma hasSum_polydiscPoissonKernelLp {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun α : Fin n → ℤ ↦ (∏ i : Fin n, poissonCoeff (z i) (α i)) • torusFourierLp n α)
      (polydiscPoissonKernelLp n z) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hzi : ∀ i : Fin n, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  have hsumm_norm : Summable (fun α : Fin n → ℤ ↦
      ‖(∏ i : Fin n, poissonCoeff (z i) (α i)) • torusChar n (-α)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
      (summable_pi_prod_nonneg (fun i _ ↦ pow_nonneg (norm_nonneg (z i)) _)
        fun i ↦ PolydiscHardyCore.summable_rpow_natAbs (norm_nonneg (z i)) (hzi i))
    rw [norm_smul, norm_prod]
    exact (mul_le_mul_of_nonneg_left (norm_torusChar_le n (-α))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by simp [norm_poissonCoeff])
  obtain ⟨S, hS⟩ := hsumm_norm.of_norm
  have hEq : S = polydiscPoissonCont n z := by
    ext θ
    have hprod := hasSum_pi_prod_int
      (f := fun i k ↦ poissonCoeff (z i) k * fourier (T := 1) (-k) (θ i))
      (L := fun i ↦ (diskPoisson (z i) (θ i) : ℂ))
      (fun i ↦ by
        simpa only [norm_mul, norm_poissonCoeff, fourier_apply, Circle.norm_coe, mul_one] using
          PolydiscHardyCore.summable_rpow_natAbs (norm_nonneg (z i)) (hzi i))
      (fun i ↦ hasSum_diskPoisson (hzi i) (θ i))
    rw [← Complex.ofReal_prod, ← polydiscPoissonCont_apply_of_mem hz] at hprod
    exact ((ContinuousMap.evalCLM ℂ θ).hasSum hS).unique <| hprod.congr_fun fun α ↦ by
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
        torusChar_apply, ← Finset.prod_mul_distrib]; rfl
  rw [hEq] at hS
  simpa only [polydiscPoissonKernelLp, torusFourierLp, map_smul] using
    (ContinuousMap.toLp 1 (polydiscTorusMeasure n) ℂ).hasSum hS

private noncomputable def radialCont {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    C(Torus n, ℂ) :=
  ⟨fun θ ↦ F (polydiscRadialPoint (fun _ ↦ r) θ),
    hF.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hr0, hr1⟩)⟩

private lemma hasSum_radialCont {n : ℕ} {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun β : Fin n → ℕ ↦
      (((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) •
        torusChar n (fun i ↦ (β i : ℤ))) (radialCont hF hr0 hr1) := by
  set ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_closedBall (0 : ℂ) ρ
    ).exists_bound_of_continuousOn (hF.continuousOn.mono fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦
      (by simpa [Metric.mem_closedBall] using hz i trivial : ‖z i‖ ≤ ρ).trans_lt hρ1)
  have hsumm_norm : Summable (fun β : Fin n → ℕ ↦
      ‖(((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) •
        torusChar n (fun i ↦ (β i : ℤ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_)
      ((summable_pi_geom_nat (div_nonneg hr0 hρ0.le)
        ((div_lt_one hρ0).mpr (by dsimp [ρ]; linarith))).mul_left (max M₀ 0))
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact (mul_le_mul_of_nonneg_left (norm_torusChar_le n _) (by positivity)).trans <| by
      rw [mul_one]
      exact cauchy_radial_bound hF hr0 hρ0 hρ1 (fun ζ hζ ↦
        (hM₀ ζ fun i _ ↦ Metric.sphere_subset_closedBall (hζ i trivial)).trans (le_max_left _ _)) β
  obtain ⟨v, hv⟩ := hsumm_norm.of_norm
  have hv_eq : v = radialCont hF hr0 hr1 := by
    ext θ
    refine ((ContinuousMap.evalCLM ℂ θ).hasSum hv).unique
      ((hasSum_taylor_unitPolydisc hF
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr0, hr1⟩) θ)).congr_fun fun β ↦ by
          simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
            polydiscRadialPoint_pow_eq]; ring)
  rwa [hv_eq] at hv

end TorusAndPoisson

/-! ### Section 3: Polynomial Embedding and Density in `PolydiscHardy p n` ($0 < p < \infty$) -/

section PolydiscHardyDensitySection

/-- Canonical $\mathbb{C}$-linear embedding of multivariate complex polynomials
`MvPolynomial (Fin n) ℂ` into the polydisc Hardy space `PolydiscHardy p n` (`0 < p < ∞`). -/
noncomputable def mvPolyToPolydiscHardy (p : ℝ) (n : ℕ) [Fact (0 < p)] :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] PolydiscHardy p n :=
  mvPolyLinearMap n (PolydiscHardy.monomial p n)

theorem mvPolyToPolydiscHardy_def (p : ℝ) (n : ℕ) [Fact (0 < p)] (q : MvPolynomial (Fin n) ℂ) :
    mvPolyToPolydiscHardy p n q =
      ∑ α ∈ q.support, q.coeff α • PolydiscHardy.monomial p n (fun i ↦ α i) := by rfl

@[simp] theorem mvPolyToPolydiscHardy_monomial (p : ℝ) (n : ℕ) [Fact (0 < p)]
    (α : Fin n →₀ ℕ) (c : ℂ) :
    mvPolyToPolydiscHardy p n (MvPolynomial.monomial α c) =
      c • PolydiscHardy.monomial p n (fun i ↦ α i) :=
  mvPolyLinearMap_monomial n (PolydiscHardy.monomial p n) α c

@[simp] theorem mvPolyToPolydiscHardy_apply_of_mem (p : ℝ) (n : ℕ) [Fact (0 < p)]
    (q : MvPolynomial (Fin n) ℂ) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mvPolyToPolydiscHardy p n q z = MvPolynomial.eval z q :=
  mvPolyLinearMap_eval n (PolydiscHardy.monomial p n)
    ⟨⟨fun f ↦ f z, fun _ _ ↦ PolydiscHardy.add_apply _ _ z⟩,
      fun _ _ ↦ PolydiscHardy.smul_apply _ _ z⟩ z
    (fun β ↦ PolydiscHardy.monomial_apply_of_mem β hz) q

private lemma polydiscHardy_norm_le_of_bound {p : ℝ} {n : ℕ} [Fact (0 < p)]
    {f : PolydiscHardy p n} {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ z ∈ unitPolydisc n, ‖f z‖ ≤ B) : ‖f‖ ≤ B := by
  have hp : 0 < p := Fact.out
  have hrpow : ‖f‖ ^ p ≤ B ^ p := by
    rw [PolydiscHardy.norm_rpow_eq_iSup]
    have : Nonempty {s : Fin n → ℝ // ∀ i, s i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    rw [polydiscRadialMean_def]
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    refine (integral_mono
      (((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint s)
        (polydiscRadialPoint_mem_unitPolydisc hs)).norm.rpow_const fun _ ↦
          Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) fun θ ↦ Real.rpow_le_rpow (norm_nonneg _)
        (hf _ (polydiscRadialPoint_mem_unitPolydisc hs θ)) hp.le).trans_eq (by simp)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hrpow
    (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), ← Real.rpow_mul hB0,
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h1

private lemma exists_mvPoly_approx_radDil {p : ℝ} {n : ℕ} [Fact (0 < p)] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (f : PolydiscHardy p n) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MvPolynomial (Fin n) ℂ,
      ‖PolydiscHardy.radDil hr0 hr1 f - mvPolyToPolydiscHardy p n q‖ < ε := by
  classical
  set ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have ht0 : 0 ≤ r / ρ := div_nonneg hr0 hρ0.le
  set M : ℝ := (((1 + ρ) / (1 - ρ)) ^ n) ^ (1 / p) * ‖f‖
  have hM0 : 0 ≤ M := mul_nonneg (Real.rpow_nonneg (pow_nonneg
    (div_nonneg (by linarith) (sub_pos.mpr hρ1).le) n) _) (PolydiscHardy.norm_nonneg f)
  let b : (Fin n → ℕ) → ℝ := fun α ↦ M * ∏ j : Fin n, (r / ρ) ^ α j
  have hcauchy : ∀ α : Fin n → ℕ,
      ‖PolydiscHardy.taylorCoeffCLM p n α (PolydiscHardy.radDil hr0 hr1 f)‖ ≤ b α := fun α ↦ by
    rw [PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1 f α, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, PolydiscHardy.taylorCoeffCLM_apply]
    exact cauchy_radial_bound f.differentiableOn hr0 hρ0 hρ1
      (fun ζ hζ ↦ PolydiscHardy.norm_eval_le_of_le f hρ0.le hρ1 fun i ↦
        (mem_sphere_zero_iff_norm.mp (hζ i trivial)).le) α
  have hsumm_M : Summable b :=
    (summable_pi_geom_nat ht0 ((div_lt_one hρ0).mpr (by dsimp [ρ]; linarith))).mul_left M
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (hsumm_M.hasSum.eventually (Metric.ball_mem_nhds (∑' α, b α) (half_pos hε)))
  have htail : (∑' α, b α) - ∑ α ∈ S, b α < ε / 2 := by
    have h1 := Metric.mem_ball.mp (hS S le_rfl)
    rw [Real.dist_eq, abs_sub_comm] at h1; exact (le_abs_self _).trans_lt h1
  let q : MvPolynomial (Fin n) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α)
      (PolydiscHardy.taylorCoeffCLM p n α (PolydiscHardy.radDil hr0 hr1 f))
  refine ⟨q, lt_of_le_of_lt (polydiscHardy_norm_le_of_bound (half_pos hε).le fun z hz ↦ ?_)
    (half_lt_self hε)⟩
  have hzi : ∀ i : Fin n, ‖z i‖ < 1 := mem_unitPolydisc_iff.mp hz
  let g_z : (Fin n → ℕ) → ℂ := fun α ↦
    PolydiscHardy.taylorCoeffCLM p n α (PolydiscHardy.radDil hr0 hr1 f) * ∏ j : Fin n, z j ^ α j
  have hhas_g : HasSum g_z (PolydiscHardy.radDil hr0 hr1 f z) := by
    rw [PolydiscHardy.radDil_apply_of_mem hr0 hr1 f hz]
    refine (hasSum_taylor_unitPolydisc f.differentiableOn (mem_unitPolydisc_iff.mpr fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (hzi i).le).trans_lt hr1)).congr_fun fun α ↦ ?_
    dsimp only [g_z]; rw [PolydiscHardy.taylorCoeffCLM_dilate hr0 hr1 f α,
      PolydiscHardy.taylorCoeffCLM_apply]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  have hqz : mvPolyToPolydiscHardy p n q z = ∑ α ∈ S, g_z α := by
    rw [mvPolyToPolydiscHardy_apply_of_mem p n q hz]
    simp only [q, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (_ * ·) ?_
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
  refine le_of_tendsto (by rw [PolydiscHardy.sub_apply]; exact
    (Filter.Tendsto.sub hhas_g tendsto_const_nhds).norm)
    (Filter.eventually_atTop.mpr ⟨S, fun U hSU ↦ ?_⟩)
  rw [hqz, ← Finset.sum_sdiff hSU, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := b) fun α _ ↦ ?_).trans <| by
    have hsum_eq : ∑ i ∈ U \ S, b i = (∑ i ∈ U, b i) - ∑ i ∈ S, b i := by
      rw [← Finset.sum_sdiff hSU, add_sub_cancel_right]
    rw [hsum_eq]
    exact (sub_le_sub_right (hsumm_M.sum_le_tsum U fun α _ ↦
      mul_nonneg hM0 (Finset.prod_nonneg fun j _ ↦ pow_nonneg ht0 _)) _).trans htail.le
  dsimp only [g_z]; rw [norm_mul, norm_prod]
  exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun j _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hzi j).le)
    (norm_nonneg _)).trans <| by rw [mul_one]; exact hcauchy α

private lemma tendsto_norm_sub_radDil_oneD {p : ℝ} [Fact (0 < p)] (u : PolydiscHardy p 1) :
    Tendsto (fun k : ℕ ↦ ‖u - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) u‖ ^ p)
      atTop (𝓝 0) := by
  let v := Complex.DiskHardySpace.ofPolydisc u
  refine ((Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow v).comp
    tendsto_radialSeq_nhdsLT).congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  let w := Complex.DiskHardySpace.ofPolydisc
    (u - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) u)
  rw [← Complex.DiskHardySpace.norm_ofPolydisc
      (u - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) u),
    Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit]
  refine integral_congr_ae ?_
  filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit v] with ψ hψ
  have hw_lim : Tendsto (fun t : ℝ ↦ w ((t : ℂ) * PolydiscHardyCore.circleChar ψ))
      (𝓝[<] (1 : ℝ)) (𝓝 (Complex.DiskHardySpace.radialLimit v ψ -
        v ((radialSeq k : ℂ) * PolydiscHardyCore.circleChar ψ))) := by
    have hc : Continuous (fun t : ℝ ↦ ((radialSeq k * t : ℝ) : ℂ) *
        PolydiscHardyCore.circleChar ψ) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hcont_dil : Tendsto (fun t : ℝ ↦ v (((radialSeq k * t : ℝ) : ℂ) *
          PolydiscHardyCore.circleChar ψ)) (𝓝[<] (1 : ℝ))
        (𝓝 (v ((radialSeq k : ℂ) * PolydiscHardyCore.circleChar ψ))) :=
      ((v.differentiableOn.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds <| by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (radialSeq_nonneg k), PolydiscHardyCore.norm_circleChar, mul_one]
        exact radialSeq_lt_one k)).tendsto.comp
          (by simpa only [mul_one] using hc.tendsto (1 : ℝ))).mono_left nhdsWithin_le_nhds
    refine (hψ.sub hcont_dil).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hmem : (fun _ : Fin 1 ↦ (t : ℂ) * PolydiscHardyCore.circleChar ψ) ∈ unitPolydisc 1 :=
      mem_unitPolydisc_iff.mpr fun _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact ht.2
    simp only [w, v, Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.sub_apply,
      PolydiscHardy.radDil_apply_of_mem (radialSeq_nonneg k) (radialSeq_lt_one k) u hmem]
    congr 2; ext _; push_cast; ring
  rw [Complex.DiskHardySpace.radialLimit_eq_of_tendsto hw_lim, norm_sub_rev]

private noncomputable def sliceFun {p : ℝ} {n : ℕ} (h : PolydiscHardy p n)
    (θ : Torus n) (z : Fin 1 → ℂ) : ℂ := h (fun i ↦ z 0 * PolydiscHardyCore.circleChar (θ i))
private lemma differentiableOn_sliceFun {p : ℝ} {n : ℕ} (h : PolydiscHardy p n)
    (θ : Torus n) : DifferentiableOn ℂ (sliceFun h θ) (unitPolydisc 1) :=
  h.differentiableOn.comp (differentiable_pi.mpr fun _ ↦
    (differentiable_apply 0).mul (differentiable_const _)).differentiableOn fun _ hz ↦
    mem_unitPolydisc_iff.mpr fun _ ↦ by
      rw [norm_mul, PolydiscHardyCore.norm_circleChar, mul_one]; exact mem_unitPolydisc_iff.mp hz 0
private noncomputable def sliceMean (p : ℝ) {n : ℕ} (h : PolydiscHardy p n)
    (t : ℝ) (θ : Torus n) : ℝ :=
  ∫ ψ, ‖h (polydiscRadialPoint (fun _ ↦ t) (fun i ↦ θ i + ψ))‖ ^ p
    ∂PolydiscHardyCore.unitCircleMeasure
private lemma continuous_sliceIntegrand {p : ℝ} {n : ℕ} [Fact (0 < p)] (h : PolydiscHardy p n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Continuous (fun q : Torus n × AddCircle (1 : ℝ) ↦
      ‖h (polydiscRadialPoint (fun _ ↦ t) (fun i ↦ q.1 i + q.2))‖ ^ p) :=
  ((h.continuousOn.comp_continuous ((continuous_polydiscRadialPoint (fun _ ↦ t)).comp <|
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).add continuous_snd) fun _ ↦
      polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨ht0, ht1⟩) _).norm).rpow_const
        fun _ ↦ Or.inr (Fact.out : 0 < p).le
private lemma continuous_sliceMean {p : ℝ} {n : ℕ} [Fact (0 < p)] (h : PolydiscHardy p n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : Continuous (sliceMean p h t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hF_cont := continuous_sliceIntegrand h ht0 ht1
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ max B 0)
    (fun _ ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun θ ↦ Eventually.of_forall fun ψ ↦ (hB (θ, ψ) trivial).trans (le_max_left _ _))
    (integrable_const _)
    (Eventually.of_forall fun _ ↦ hF_cont.comp (continuous_id.prodMk continuous_const))

private lemma sliceMean_eq_polydiscRadialMean {p : ℝ} {n : ℕ}
    (h : PolydiscHardy p n) (t : ℝ) (θ : Torus n) :
    sliceMean p h t θ = polydiscRadialMean p (sliceFun h θ) (fun _ ↦ t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [polydiscRadialMean_def, polydiscTorusMeasure_def, sliceMean,
    PolydiscHardyCore.unitCircleMeasure_def]
  have hmp := MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  have h1 : ∫ φ : Fin 1 → AddCircle (1 : ℝ),
        ‖sliceFun h θ (polydiscRadialPoint (fun _ ↦ t) φ)‖ ^ p
        ∂(Measure.pi fun _ : Fin 1 ↦ AddCircle.haarAddCircle (T := 1)) =
      ∫ ψ : AddCircle (1 : ℝ),
        ‖sliceFun h θ (polydiscRadialPoint (fun _ ↦ t) (fun _ ↦ ψ))‖ ^ p
        ∂AddCircle.haarAddCircle := by
    have hcongr : ∫ φ : Fin 1 → AddCircle (1 : ℝ),
          ‖sliceFun h θ (polydiscRadialPoint (fun _ ↦ t) φ)‖ ^ p
          ∂(Measure.pi fun _ : Fin 1 ↦ AddCircle.haarAddCircle (T := 1)) =
        ∫ φ : Fin 1 → AddCircle (1 : ℝ),
          ‖sliceFun h θ (polydiscRadialPoint (fun _ ↦ t)
            (fun _ ↦ MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)) φ))‖ ^ p
          ∂(Measure.pi fun _ : Fin 1 ↦ AddCircle.haarAddCircle (T := 1)) :=
      integral_congr_ae (Eventually.of_forall fun φ ↦ by
        dsimp only
        rw [show (fun _ : Fin 1 ↦ MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)) φ) = φ from
          funext fun i ↦ by rw [Subsingleton.elim i (0 : Fin 1)]; rfl])
    rw [hcongr]
    exact hmp.integral_comp' (g := fun ψ ↦
      ‖sliceFun h θ (polydiscRadialPoint (fun _ ↦ t) (fun _ ↦ ψ))‖ ^ p)
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
  dsimp only [sliceFun]
  rw [show (fun i : Fin n ↦ polydiscRadialPoint (fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ ψ) 0 *
      PolydiscHardyCore.circleChar (θ i)) =
      polydiscRadialPoint (fun _ ↦ t) (fun i ↦ θ i + ψ) by
    ext i
    rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, ← PolydiscHardyCore.circleChar_def,
      ← PolydiscHardyCore.circleChar_def, PolydiscHardyCore.circleChar_add]; ring]

private lemma integral_sliceMean {p : ℝ} {n : ℕ} [Fact (0 < p)] (h : PolydiscHardy p n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∫ θ, sliceMean p h t θ ∂(polydiscTorusMeasure n) = polydiscRadialMean p h (fun _ ↦ t) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hF_int : Integrable (fun q : Torus n × AddCircle (1 : ℝ) ↦
      ‖h (polydiscRadialPoint (fun _ ↦ t) (fun i ↦ q.1 i + q.2))‖ ^ p)
      ((polydiscTorusMeasure n).prod PolydiscHardyCore.unitCircleMeasure) :=
    (continuous_sliceIntegrand h ht0 ht1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ∫ θ, ∫ ψ, _ ∂PolydiscHardyCore.unitCircleMeasure ∂(polydiscTorusMeasure n) = _
  rw [MeasureTheory.integral_integral_swap hF_int]
  simp_rw [show ∀ ψ : AddCircle (1 : ℝ),
    ∫ θ, ‖h (polydiscRadialPoint (fun _ ↦ t) (fun i ↦ θ i + ψ))‖ ^ p
      ∂(polydiscTorusMeasure n) = polydiscRadialMean p h (fun _ ↦ t) from fun ψ ↦ by
    change ∫ θ, ‖h (polydiscRadialPoint (fun _ ↦ t) (θ + fun _ ↦ ψ))‖ ^ p
      ∂(polydiscTorusMeasure n) = _
    rw [polydiscTorusMeasure_def, MeasureTheory.integral_add_right_eq_self
      (fun θ : Torus n ↦ ‖h (polydiscRadialPoint (fun _ ↦ t) θ)‖ ^ p) (fun _ ↦ ψ),
      ← polydiscTorusMeasure_def, ← polydiscRadialMean_def]]
  simp

private lemma lintegral_sliceNormPowE {p : ℝ} {n : ℕ} [Fact (0 < p)] (h : PolydiscHardy p n) :
    ∫⁻ θ, (⨆ k : ℕ, ENNReal.ofReal (sliceMean p h (radialSeq k) θ)) ∂(polydiscTorusMeasure n) =
      ENNReal.ofReal (‖h‖ ^ p) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : 0 < p := Fact.out
  rw [MeasureTheory.lintegral_iSup
    (f := fun k θ ↦ ENNReal.ofReal (sliceMean p h (radialSeq k) θ))
    (fun k ↦ (ENNReal.continuous_ofReal.comp
      (continuous_sliceMean h (radialSeq_nonneg k) (radialSeq_lt_one k))).measurable)
    (fun k₁ k₂ hk θ ↦ ENNReal.ofReal_le_ofReal <| by
      rw [sliceMean_eq_polydiscRadialMean, sliceMean_eq_polydiscRadialMean]
      exact PolydiscHardy.polydiscRadialMean_mono hp (differentiableOn_sliceFun h θ)
        (fun _ ↦ radialSeq_nonneg k₁) (fun _ ↦ radialSeq_mono hk) (fun _ ↦ radialSeq_lt_one k₂))]
  simp_rw [show ∀ k : ℕ,
    ∫⁻ θ, ENNReal.ofReal (sliceMean p h (radialSeq k) θ) ∂(polydiscTorusMeasure n) =
      ENNReal.ofReal (polydiscRadialMean p h (fun _ ↦ radialSeq k)) from fun k ↦ by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((continuous_sliceMean h (radialSeq_nonneg k) (radialSeq_lt_one k)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      integral_sliceMean h (radialSeq_nonneg k) (radialSeq_lt_one k)]]
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup fun k₁ k₂ hk ↦ ENNReal.ofReal_le_ofReal <|
      PolydiscHardy.polydiscRadialMean_mono hp h.differentiableOn
        (fun _ ↦ radialSeq_nonneg k₁) (fun _ ↦ radialSeq_mono hk) (fun _ ↦ radialSeq_lt_one k₂))
    ((ENNReal.continuous_ofReal.tendsto _).comp
      ((PolydiscHardy.tendsto_polydiscRadialMean_diag h).comp tendsto_radialSeq_nhdsLT))

private lemma sliceSup_eq_of_mean_eq {p : ℝ} {n : ℕ} [Fact (0 < p)] {h : PolydiscHardy p n}
    {θ : Torus n} {u : PolydiscHardy p 1}
    (hmean : ∀ j : ℕ, sliceMean p h (radialSeq j) θ =
      polydiscRadialMean p u (fun _ ↦ radialSeq j)) :
    (⨆ j : ℕ, ENNReal.ofReal (sliceMean p h (radialSeq j) θ)) = ENNReal.ofReal (‖u‖ ^ p) :=
  tendsto_nhds_unique
    (tendsto_atTop_iSup fun j₁ j₂ hj ↦ ENNReal.ofReal_le_ofReal <| by
      rw [hmean j₁, hmean j₂]
      exact PolydiscHardy.polydiscRadialMean_mono Fact.out u.differentiableOn
        (fun _ ↦ radialSeq_nonneg j₁) (fun _ ↦ radialSeq_mono hj) (fun _ ↦ radialSeq_lt_one j₂))
    (by
      simp_rw [hmean]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((PolydiscHardy.tendsto_polydiscRadialMean_diag u).comp tendsto_radialSeq_nhdsLT))

private lemma tendsto_norm_sub_radDil {p : ℝ} {n : ℕ} [Fact (0 < p)] (f : PolydiscHardy p n) :
    Tendsto (fun k : ℕ ↦
      ‖f - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f‖ ^ p) atTop (𝓝 0) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : 0 < p := Fact.out
  let rad : ∀ {m : ℕ}, ℕ → PolydiscHardy p m → PolydiscHardy p m := fun k h ↦
    PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) h
  let S : PolydiscHardy p n → Torus n → ℝ≥0∞ := fun h θ ↦
    ⨆ k : ℕ, ENNReal.ofReal (sliceMean p h (radialSeq k) θ)
  have hS_meas : ∀ h : PolydiscHardy p n, Measurable (S h) := fun h ↦
    Measurable.iSup fun k ↦ (ENNReal.continuous_ofReal.comp
      (continuous_sliceMean h (radialSeq_nonneg k) (radialSeq_lt_one k))).measurable
  have hS_int : ∀ h : PolydiscHardy p n,
      Integrable (fun θ ↦ (S h θ).toReal) (polydiscTorusMeasure n) ∧
        ∫ θ, (S h θ).toReal ∂(polydiscTorusMeasure n) = ‖h‖ ^ p := fun h ↦ by
    have hlt : ∫⁻ θ, S h θ ∂(polydiscTorusMeasure n) < ∞ := by
      rw [lintegral_sliceNormPowE h]; exact ENNReal.ofReal_lt_top
    have hae := (ae_lt_top (hS_meas h) hlt.ne).mono fun _ h ↦ h.ne
    have hint := MeasureTheory.integrable_toReal_of_lintegral_ne_top (hS_meas h).aemeasurable hlt.ne
    refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (PolydiscHardy.norm_nonneg h) p)).mp ?_⟩
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), ← lintegral_sliceNormPowE h]
    exact lintegral_congr_ae (hae.mono fun _ hθ ↦ ENNReal.ofReal_toReal hθ)
  have hslice : ∀ (θ : Torus n), S f θ ≠ ∞ →
      ∃ u : PolydiscHardy p 1,
        (∀ z ∈ unitPolydisc 1, u z = sliceFun f θ z) ∧ ‖u‖ ^ p = (S f θ).toReal := fun θ hfin ↦ by
    have hbd : SatisfiesPolydiscHardyBound p 1 (sliceFun f θ) := by
      rw [satisfiesPolydiscHardyBound_iff]
      refine ⟨(S f θ).toReal, fun s hs ↦ ?_⟩
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
        (tendsto_radialSeq.eventually (Ioi_mem_nhds (hs 0).2))
      refine ((by
        rw [sliceMean_eq_polydiscRadialMean]
        exact PolydiscHardy.polydiscRadialMean_mono hp (differentiableOn_sliceFun f θ)
          (fun i ↦ (hs i).1) (fun i ↦ by rw [Subsingleton.elim i 0]; exact (hk k le_rfl).le)
          (fun _ ↦ radialSeq_lt_one k) :
        polydiscRadialMean p (sliceFun f θ) s ≤ sliceMean p f (radialSeq k) θ)).trans ?_
      rw [← ENNReal.toReal_ofReal (show 0 ≤ sliceMean p f (radialSeq k) θ from
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.toReal_mono hfin
        (le_iSup (fun j ↦ ENNReal.ofReal (sliceMean p f (radialSeq j) θ)) k)
    let u := PolydiscHardy.mkOfDifferentiableOn (sliceFun f θ) (differentiableOn_sliceFun f θ) hbd
    refine ⟨u, fun z hz ↦ PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz, ?_⟩
    dsimp only [S]
    rw [sliceSup_eq_of_mean_eq (u := u) fun j ↦ by
        rw [sliceMean_eq_polydiscRadialMean, polydiscRadialMean_def, polydiscRadialMean_def]
        exact integral_congr_ae (Eventually.of_forall fun φ ↦ by
          dsimp only [u]; rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _
            (polydiscRadialPoint_mem_unitPolydisc
              (fun _ ↦ ⟨radialSeq_nonneg j, radialSeq_lt_one j⟩) φ)]),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (PolydiscHardy.norm_nonneg u) p)]
  have hae_f : ∀ᵐ θ ∂(polydiscTorusMeasure n), S f θ ≠ ∞ :=
    (ae_lt_top (hS_meas f) (by rw [lintegral_sliceNormPowE f]; exact ENNReal.ofReal_ne_top)).mono
      fun _ h ↦ h.ne
  set K : ℝ := (2 * max 2 ((2 : ℝ) ^ (1 / p - 1))) ^ p
  have hS_sub : ∀ (k : ℕ) (θ : Torus n) (u : PolydiscHardy p 1),
      (∀ z ∈ unitPolydisc 1, u z = sliceFun f θ z) →
      (S (f - rad k f) θ).toReal = ‖u - rad k u‖ ^ p := fun k θ u hu ↦ by
    dsimp only [S]
    rw [sliceSup_eq_of_mean_eq (u := u - rad k u) fun j ↦ by
        rw [sliceMean_eq_polydiscRadialMean, polydiscRadialMean_def, polydiscRadialMean_def]
        refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
        have hz := polydiscRadialPoint_mem_unitPolydisc
          (fun _ ↦ ⟨radialSeq_nonneg j, radialSeq_lt_one j⟩) φ
        have hzr : (fun i : Fin 1 ↦ (radialSeq k : ℂ) *
              polydiscRadialPoint (fun _ ↦ radialSeq j) φ i) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun i ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radialSeq_nonneg k)]
            exact (mul_le_of_le_one_right (radialSeq_nonneg k)
              (mem_unitPolydisc_iff.mp hz i).le).trans_lt (radialSeq_lt_one k)
        have hfull : (fun i : Fin n ↦ polydiscRadialPoint (fun _ ↦ radialSeq j) φ 0 *
              PolydiscHardyCore.circleChar (θ i)) ∈ unitPolydisc n :=
          mem_unitPolydisc_iff.mpr fun i ↦ by
            rw [norm_mul, PolydiscHardyCore.norm_circleChar, mul_one]
            exact mem_unitPolydisc_iff.mp hz 0
        dsimp only [sliceFun, rad]
        rw [PolydiscHardy.sub_apply, PolydiscHardy.sub_apply,
          PolydiscHardy.radDil_apply_of_mem (radialSeq_nonneg k) (radialSeq_lt_one k) f hfull,
          PolydiscHardy.radDil_apply_of_mem (radialSeq_nonneg k) (radialSeq_lt_one k) u hz,
          hu _ hz, hu _ hzr]
        dsimp only [sliceFun]
        rw [show (fun i : Fin n ↦ (radialSeq k : ℂ) *
            (polydiscRadialPoint (fun _ ↦ radialSeq j) φ 0 * PolydiscHardyCore.circleChar (θ i))) =
            fun i ↦ (radialSeq k : ℂ) * polydiscRadialPoint (fun _ ↦ radialSeq j) φ 0 *
              PolydiscHardyCore.circleChar (θ i) from funext fun _ ↦ by ring],
      ENNReal.toReal_ofReal (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p)]
  have hlim_int : Tendsto (fun k : ℕ ↦
        ∫ θ, (S (f - rad k f) θ).toReal ∂(polydiscTorusMeasure n))
      atTop (𝓝 (∫ _θ, (0 : ℝ) ∂(polydiscTorusMeasure n))) := by
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ K * (S f θ).toReal)
      (fun k ↦ (hS_int _).1.aestronglyMeasurable) ((hS_int f).1.const_mul K) (fun k ↦ ?_) ?_
    · filter_upwards [hae_f] with θ hfin
      obtain ⟨u, hu, hu_norm⟩ := hslice θ hfin
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, hS_sub k θ u hu]
      have htri : ‖u - rad k u‖ ≤ 2 * max 2 ((2 : ℝ) ^ (1 / p - 1)) * ‖u‖ := by
        have h1 := PolydiscHardy.norm_add_le_general u (-rad k u)
        rw [← sub_eq_add_neg, PolydiscHardy.norm_neg] at h1
        have h2 := PolydiscHardy.norm_radDil_le (radialSeq_nonneg k) (radialSeq_lt_one k) u
        have : 0 ≤ max 2 ((2 : ℝ) ^ (1 / p - 1)) := le_trans (by norm_num) (le_max_left _ _)
        nlinarith
      exact (Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) htri hp.le).trans_eq <| by
        rw [Real.mul_rpow (by positivity) (PolydiscHardy.norm_nonneg u), hu_norm]
    · filter_upwards [hae_f] with θ hfin
      obtain ⟨u, hu, _⟩ := hslice θ hfin
      rw [show (fun k : ℕ ↦ (S (f - rad k f) θ).toReal) = fun k ↦ ‖u - rad k u‖ ^ p from
        funext fun k ↦ hS_sub k θ u hu]
      exact tendsto_norm_sub_radDil_oneD u
  simp only [integral_zero] at hlim_int
  exact hlim_int.congr fun k ↦ (hS_int _).2

/-- Multivariate polynomials are dense in `PolydiscHardy p n` for every `0 < p < ∞` and every
dimension `n : ℕ`. -/
theorem dense_range_mvPolyToPolydiscHardy (p : ℝ) (n : ℕ) [Fact (0 < p)] :
    Dense (Set.range (mvPolyToPolydiscHardy p n)) := by
  have hp : 0 < p := Fact.out
  intro f; rw [mem_closure_iff_nhds_basis (PolydiscHardy.nhds_hasBasis f)]; intro ε hε
  set C : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (tendsto_norm_sub_radDil f)
    ((ε / (2 * C)) ^ p) (Real.rpow_pos_of_pos (by positivity) p)).imp fun k hk ↦ hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p)]
    at hk
  have hrad_close :
      ‖f - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f‖ < ε / (2 * C) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p) hk
      (by positivity : 0 < 1 / p)
    rwa [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at hlt
  obtain ⟨q, hq⟩ := exists_mvPoly_approx_radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f
    (ε := ε / (2 * C)) (by positivity)
  refine ⟨mvPolyToPolydiscHardy p n q, ⟨q, rfl⟩, ?_⟩
  change ‖f - mvPolyToPolydiscHardy p n q‖ < ε
  have hle := PolydiscHardy.norm_sub_le_general f
    (PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f) (mvPolyToPolydiscHardy p n q)
  have hsum_lt : ‖f - PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f‖ +
      ‖PolydiscHardy.radDil (radialSeq_nonneg k) (radialSeq_lt_one k) f -
        mvPolyToPolydiscHardy p n q‖ < ε / C := by
    linarith [show ε / (2 * C) + ε / (2 * C) = ε / C by ring]
  exact hle.trans_lt ((mul_lt_mul_of_pos_left hsum_lt hC_pos).trans_eq
    (mul_div_cancel₀ ε hC_pos.ne'))

end PolydiscHardyDensitySection

/-! ### Section 4: Canonical Weak-* Hardy Space `PolydiscHInfty n` ($H^\infty(\mathbb{D}^n)$) -/

section PolydiscHInftySection

/-- The canonical polydisc Hardy space $H^\infty(\mathbb{D}^n)$ equipped with the weak-* topology:
elements are weak-* functionals `Λ : WeakDual ℂ (Lp ℂ 1 (polydiscTorusMeasure n))` whose boundary
Fourier coefficients vanish outside $\mathbb{N}^n$. -/
structure PolydiscHInfty (n : ℕ) where
  /-- The underlying weak-* continuous linear functional on $L^1(\mathbb{T}^n)$. -/
  toWeakDual : WeakDual ℂ (Lp ℂ 1 (polydiscTorusMeasure n))
  /-- Analyticity condition: all negative-index boundary Fourier coefficients vanish. -/
  vanish_neg' : ∀ α : Fin n → ℤ, (∃ i, α i < 0) → toWeakDual (torusFourierLp n α) = 0

namespace PolydiscHInfty

variable {n : ℕ}

theorem vanish_neg (f : PolydiscHInfty n) {α : Fin n → ℤ} (hα : ∃ i, α i < 0) :
    f.toWeakDual (torusFourierLp n α) = 0 := f.vanish_neg' α hα

/-- Pointwise evaluation of a `PolydiscHInfty n` element via pairing with the polydisc Poisson
kernel on `unitPolydisc n` (extended by `0` outside `unitPolydisc n`). -/
noncomputable def evalFun (f : PolydiscHInfty n) (z : Fin n → ℂ) : ℂ := by
  classical
  exact if z ∈ unitPolydisc n then f.toWeakDual (polydiscPoissonKernelLp n z) else 0

theorem ext_toWeakDual {f g : PolydiscHInfty n} (h : f.toWeakDual = g.toWeakDual) : f = g := by
  cases f; cases g; simp_all
theorem toWeakDual_injective : Function.Injective (toWeakDual (n := n)) :=
  fun _ _ h ↦ ext_toWeakDual h

/-- Weak-* subtype topology on `PolydiscHInfty n`, induced by `toWeakDual`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (PolydiscHInfty n) :=
  TopologicalSpace.induced toWeakDual inferInstance
theorem isInducing_toWeakDual : Topology.IsInducing (toWeakDual (n := n)) := ⟨rfl⟩
theorem isEmbedding_toWeakDual : Topology.IsEmbedding (toWeakDual (n := n)) :=
  ⟨isInducing_toWeakDual, toWeakDual_injective⟩
instance instT2Space : T2Space (PolydiscHInfty n) := isEmbedding_toWeakDual.t2Space

noncomputable instance instZero : Zero (PolydiscHInfty n) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
noncomputable instance instAdd : Add (PolydiscHInfty n) :=
  ⟨fun f g ↦ ⟨f.toWeakDual + g.toWeakDual, fun α hα ↦ by
    change f.toWeakDual (torusFourierLp n α) + g.toWeakDual (torusFourierLp n α) = 0
    rw [f.vanish_neg hα, g.vanish_neg hα, add_zero]⟩⟩
noncomputable instance instNeg : Neg (PolydiscHInfty n) :=
  ⟨fun f ↦ ⟨-f.toWeakDual, fun α hα ↦ by
    change -(f.toWeakDual (torusFourierLp n α)) = 0; rw [f.vanish_neg hα, neg_zero]⟩⟩
noncomputable instance instSub : Sub (PolydiscHInfty n) :=
  ⟨fun f g ↦ ⟨f.toWeakDual - g.toWeakDual, fun α hα ↦ by
    change f.toWeakDual (torusFourierLp n α) - g.toWeakDual (torusFourierLp n α) = 0
    rw [f.vanish_neg hα, g.vanish_neg hα, sub_zero]⟩⟩
noncomputable instance instSMulComplex : SMul ℂ (PolydiscHInfty n) :=
  ⟨fun c f ↦ ⟨c • f.toWeakDual, fun α hα ↦ by
    change c * f.toWeakDual (torusFourierLp n α) = 0; rw [f.vanish_neg hα, mul_zero]⟩⟩

@[simp] theorem toWeakDual_zero : (0 : PolydiscHInfty n).toWeakDual = 0 := by rfl
@[simp] theorem toWeakDual_add (f g : PolydiscHInfty n) :
    (f + g).toWeakDual = f.toWeakDual + g.toWeakDual := by rfl
@[simp] theorem toWeakDual_neg (f : PolydiscHInfty n) : (-f).toWeakDual = -f.toWeakDual := by rfl
@[simp] theorem toWeakDual_sub (f g : PolydiscHInfty n) :
    (f - g).toWeakDual = f.toWeakDual - g.toWeakDual := by rfl
@[simp] theorem toWeakDual_smul (c : ℂ) (f : PolydiscHInfty n) :
    (c • f).toWeakDual = c • f.toWeakDual := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (PolydiscHInfty n) where
  add_assoc _ _ _ := ext_toWeakDual (add_assoc _ _ _)
  zero_add _ := ext_toWeakDual (zero_add _); add_zero _ := ext_toWeakDual (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext_toWeakDual (neg_add_cancel _)
  add_comm _ _ := ext_toWeakDual (add_comm _ _)
  sub_eq_add_neg _ _ := ext_toWeakDual (sub_eq_add_neg _ _)

noncomputable instance instModuleComplex : Module ℂ (PolydiscHInfty n) where
  one_smul _ := ext_toWeakDual (one_smul ℂ _)
  mul_smul c₁ c₂ _ := ext_toWeakDual (mul_smul c₁ c₂ _)
  smul_zero c := ext_toWeakDual (smul_zero c)
  smul_add c _ _ := ext_toWeakDual (smul_add c _ _)
  add_smul c₁ c₂ _ := ext_toWeakDual (add_smul c₁ c₂ _)
  zero_smul _ := ext_toWeakDual (zero_smul ℂ _)

instance instContinuousAdd : ContinuousAdd (PolydiscHInfty n) where
  continuous_add := by
    rw [isInducing_toWeakDual.continuous_iff]
    exact continuous_add.comp ((isInducing_toWeakDual.continuous.comp continuous_fst).prodMk
      (isInducing_toWeakDual.continuous.comp continuous_snd))

instance instContinuousSMulComplex : ContinuousSMul ℂ (PolydiscHInfty n) where
  continuous_smul := by
    rw [isInducing_toWeakDual.continuous_iff]
    exact continuous_smul.comp
      (continuous_fst.prodMk (isInducing_toWeakDual.continuous.comp continuous_snd))

private lemma hasSum_evalFun (f : PolydiscHInfty n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    HasSum (fun β : Fin n → ℕ ↦
      (∏ i : Fin n, z i ^ β i) * f.toWeakDual (torusFourierLp n (fun i ↦ (β i : ℤ))))
      (evalFun f z) := by
  classical
  rw [show evalFun f z = f.toWeakDual.toStrongDual (polydiscPoissonKernelLp n z) by
    simp [evalFun, hz, WeakDual.toStrongDual_apply]]
  have hsum_full : HasSum (fun α : Fin n → ℤ ↦
      (∏ i : Fin n, poissonCoeff (z i) (α i)) * f.toWeakDual (torusFourierLp n α))
      (f.toWeakDual.toStrongDual (polydiscPoissonKernelLp n z)) := by
    simpa only [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply] using
      f.toWeakDual.toStrongDual.hasSum (hasSum_polydiscPoissonKernelLp hz)
  let emb : (Fin n → ℕ) ↪ (Fin n → ℤ) :=
    ⟨fun β i ↦ (β i : ℤ), fun _ _ h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i)⟩
  have hsupp : Function.support (fun α : Fin n → ℤ ↦
      (∏ i : Fin n, poissonCoeff (z i) (α i)) * f.toWeakDual (torusFourierLp n α)) ⊆
      Set.range emb := fun α hα ↦ by
    by_contra hnot
    have hneg : ∃ i, α i < 0 := by
      by_contra! hall
      exact hnot ⟨fun i ↦ (α i).toNat, funext fun i ↦ Int.toNat_of_nonneg (hall i)⟩
    exact hα (by dsimp only; rw [f.vanish_neg hneg, mul_zero])
  refine ((Equiv.ofInjective emb emb.injective).hasSum_iff.mpr
    ((hasSum_subtype_iff_of_support_subset hsupp).mpr hsum_full)).congr_fun fun β ↦
      congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by
        change z i ^ β i = poissonCoeff (z i) (β i : ℤ); simp [poissonCoeff])

private lemma differentiableOn_evalFun (f : PolydiscHInfty n) :
    DifferentiableOn ℂ (evalFun f) (unitPolydisc n) := by
  let c : (Fin n → ℕ) → ℂ := fun β ↦ f.toWeakDual (torusFourierLp n (fun i ↦ (β i : ℤ)))
  have hdiff := Complex.differentiableOn_monomial_tsum_of_norm_smul_le (w := fun _ ↦ (1 : ℂ))
    (c := c) (M := ‖f.toWeakDual.toStrongDual‖) fun β ↦ by
      simpa [c] using (ContinuousLinearMap.le_opNorm f.toWeakDual.toStrongDual
        (torusFourierLp n (fun i ↦ (β i : ℤ)))).trans_eq (by rw [norm_torusFourierLp, mul_one])
  rw [show (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) ‖(1 : ℂ)‖) = unitPolydisc n by
    ext z; simp [mem_unitPolydisc_iff, Metric.mem_ball]] at hdiff
  exact hdiff.congr fun z hz ↦ by simpa [c, smul_eq_mul] using (hasSum_evalFun f hz).tsum_eq.symm

private lemma holomorphicTaylorCoeff_evalFun (f : PolydiscHInfty n) (β : Fin n → ℕ) :
    Complex.holomorphicTaylorCoeff (evalFun f) 0 β =
      f.toWeakDual (torusFourierLp n (fun i ↦ (β i : ℤ))) := by
  have huniq := Complex.existsUnique_hasSum_monomial_of_isCompleteReinhardt
    ⟨0, zero_mem_unitPolydisc n⟩ (isOpen_unitPolydisc n) (isCompleteReinhardt_unitPolydisc n)
    (differentiableOn_evalFun f)
  exact congrFun (huniq.unique
    (fun z hz ↦ by simpa only [smul_eq_mul] using
      hasSum_taylor_unitPolydisc (differentiableOn_evalFun f) hz)
    (fun z hz ↦ by simpa only [smul_eq_mul] using hasSum_evalFun f hz)) β

theorem evalFun_injective : Function.Injective (evalFun (n := n)) := fun f g hfg ↦ by
  apply ext_toWeakDual; rw [← WeakDual.toStrongDual_inj]
  apply strongDual_ext_of_torusFourierLp n; intro α
  by_cases hneg : ∃ i, α i < 0
  · rw [WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]
    exact (f.vanish_neg hneg).trans (g.vanish_neg hneg).symm
  · push Not at hneg
    set β : Fin n → ℕ := fun i ↦ (α i).toNat
    rw [show α = fun i ↦ (β i : ℤ) from funext fun i ↦ (Int.toNat_of_nonneg (hneg i)).symm,
      WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      ← holomorphicTaylorCoeff_evalFun f β, ← holomorphicTaylorCoeff_evalFun g β, hfg]

noncomputable instance instFunLike : FunLike (PolydiscHInfty n) (Fin n → ℂ) ℂ :=
  ⟨evalFun, evalFun_injective⟩

theorem apply_of_mem (f : PolydiscHInfty n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    f z = f.toWeakDual (polydiscPoissonKernelLp n z) := by
  classical
  change evalFun f z = _; simp [evalFun, hz]
@[simp] theorem apply_of_notMem (f : PolydiscHInfty n) {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) :
    f z = 0 := by
  classical
  change evalFun f z = _; simp [evalFun, hz]
@[simp] theorem zero_apply (z : Fin n → ℂ) : (0 : PolydiscHInfty n) z = 0 := by
  by_cases hz : z ∈ unitPolydisc n <;> [ (simp [apply_of_mem, hz]; rfl); simp [hz] ]
@[simp] theorem add_apply (f g : PolydiscHInfty n) (z : Fin n → ℂ) : (f + g) z = f z + g z := by
  by_cases hz : z ∈ unitPolydisc n <;> [ (simp [apply_of_mem, hz]; rfl); simp [hz] ]
@[simp] theorem neg_apply (f : PolydiscHInfty n) (z : Fin n → ℂ) : (-f) z = -f z := by
  by_cases hz : z ∈ unitPolydisc n <;> [ (simp [apply_of_mem, hz]; rfl); simp [hz] ]
@[simp] theorem sub_apply (f g : PolydiscHInfty n) (z : Fin n → ℂ) : (f - g) z = f z - g z := by
  by_cases hz : z ∈ unitPolydisc n <;> [ (simp [apply_of_mem, hz]; rfl); simp [hz] ]
@[simp] theorem smul_apply (c : ℂ) (f : PolydiscHInfty n) (z : Fin n → ℂ) :
    (c • f) z = c * f z := by
  by_cases hz : z ∈ unitPolydisc n <;> [ (simp [apply_of_mem, hz]; rfl); simp [hz] ]

/-- Extensionality on `PolydiscHInfty n`: two elements agreeing on `unitPolydisc n` are equal. -/
@[ext] theorem ext {f g : PolydiscHInfty n} (h : ∀ z ∈ unitPolydisc n, f z = g z) : f = g := by
  apply DFunLike.ext; intro z
  by_cases hz : z ∈ unitPolydisc n
  · exact h z hz
  · rw [apply_of_notMem f hz, apply_of_notMem g hz]

/-- Every element of `PolydiscHInfty n` is holomorphic on `unitPolydisc n`. -/
theorem differentiableOn (f : PolydiscHInfty n) : DifferentiableOn ℂ f (unitPolydisc n) :=
  differentiableOn_evalFun f

/-- Every element of `PolydiscHInfty n` is uniformly bounded on `unitPolydisc n`. -/
theorem bounded (f : PolydiscHInfty n) : ∃ C : ℝ, ∀ z ∈ unitPolydisc n, ‖f z‖ ≤ C :=
  ⟨‖f.toWeakDual.toStrongDual‖, fun z hz ↦ by
    rw [apply_of_mem f hz]
    exact (ContinuousLinearMap.le_opNorm f.toWeakDual.toStrongDual _).trans_eq
      (by rw [norm_polydiscPoissonKernelLp hz, mul_one])⟩

/-- Point evaluation at any `z ∈ unitPolydisc n` is weak-* continuous on `PolydiscHInfty n`. -/
theorem continuous_eval (z : Fin n → ℂ) (hz : z ∈ unitPolydisc n) :
    Continuous (fun f : PolydiscHInfty n ↦ f z) := by
  rw [show (fun f : PolydiscHInfty n ↦ f z) = fun f ↦ f.toWeakDual (polydiscPoissonKernelLp n z)
    from funext fun f ↦ apply_of_mem f hz]
  exact (WeakDual.eval_continuous (polydiscPoissonKernelLp n z)).comp
    isInducing_toWeakDual.continuous

private noncomputable def contToWeakDualL1 (n : ℕ) :
    C(Torus n, ℂ) →L[ℂ] WeakDual ℂ (Lp ℂ 1 (polydiscTorusMeasure n)) :=
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := ℂ)
      (E := Lp ℂ 1 (polydiscTorusMeasure n))).comp
    ((MeasureTheory.Lp.toDual ℂ (polydiscTorusMeasure n) ∞ 1).toContinuousLinearMap.comp
      (ContinuousMap.toLp ∞ (polydiscTorusMeasure n) ℂ))

private lemma contToWeakDualL1_apply (n : ℕ) (u : C(Torus n, ℂ))
    (h : Lp ℂ 1 (polydiscTorusMeasure n)) :
    contToWeakDualL1 n u h = ∫ θ, u θ * h θ ∂(polydiscTorusMeasure n) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change MeasureTheory.Lp.toDual ℂ (polydiscTorusMeasure n) ∞ 1
    (ContinuousMap.toLp ∞ (polydiscTorusMeasure n) ℂ u) h = _
  rw [MeasureTheory.Lp.toDual_apply]
  exact integral_congr_ae <|
    (ContinuousMap.coeFn_toLp (p := ∞) (μ := polydiscTorusMeasure n) (𝕜 := ℂ) u).mono fun θ hθ ↦ by
      dsimp only; rw [hθ]

private lemma norm_contToWeakDualL1_le (n : ℕ) (u : C(Torus n, ℂ)) {C : ℝ} (hC0 : 0 ≤ C)
    (hu : ∀ θ, ‖u θ‖ ≤ C) : ‖(contToWeakDualL1 n u).toStrongDual‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun h ↦ ?_
  rw [WeakDual.toStrongDual_apply]; change ‖contToWeakDualL1 n u h‖ ≤ C * ‖h‖
  rw [contToWeakDualL1_apply]
  have hh_int := (Lp.memLp h).integrable le_rfl
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono
    ((hh_int.norm.const_mul C).mono'
      (u.continuous.aestronglyMeasurable.mul hh_int.aestronglyMeasurable).norm
      (Eventually.of_forall fun ψ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hu ψ) (norm_nonneg _)))
    (hh_int.norm.const_mul C) fun θ ↦ by
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hu θ) (norm_nonneg _)).trans_eq <| by
    rw [integral_const_mul, ← MeasureTheory.L1.norm_eq_integral_norm]

private lemma contToWeakDualL1_torusChar_fourier (n : ℕ) (β : Fin n → ℕ) (α : Fin n → ℤ) :
    contToWeakDualL1 n (torusChar n (fun i ↦ (β i : ℤ))) (torusFourierLp n α) =
      if (fun i ↦ (β i : ℤ)) = α then 1 else 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [contToWeakDualL1_apply]
  have hcongr : ∫ θ, torusChar n (fun i ↦ (β i : ℤ)) θ * torusFourierLp n α θ
        ∂(polydiscTorusMeasure n) =
      ∫ θ, torusChar n ((fun i ↦ (β i : ℤ)) - α) θ ∂(polydiscTorusMeasure n) :=
    integral_congr_ae <| (torusFourierLp_ae_eq n α).mono fun θ hθ ↦ by
      dsimp only; rw [hθ]; exact congrFun (congrArg DFunLike.coe (torusChar_add n _ (-α)).symm) θ
  rw [hcongr, integral_torusChar]; simp [sub_eq_zero]

/-- Monomial function $z \mapsto \prod_{i=1}^n z_i^{\beta_i}$ as an element of
`PolydiscHInfty n`. -/
noncomputable def monomial (n : ℕ) (β : Fin n → ℕ) : PolydiscHInfty n where
  toWeakDual := contToWeakDualL1 n (torusChar n (fun i ↦ (β i : ℤ)))
  vanish_neg' α hα := by
    rw [contToWeakDualL1_torusChar_fourier]
    rcases hα with ⟨i, hi⟩
    have hne : (fun j ↦ (β j : ℤ)) ≠ α := fun h ↦ by have := congrFun h i; omega
    simp [hne]

@[simp] theorem monomial_apply_of_mem (n : ℕ) (β : Fin n → ℕ) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) : monomial n β z = ∏ i : Fin n, z i ^ β i := by
  have hsum := hasSum_evalFun (monomial n β) hz
  have hcoeff : ∀ γ : Fin n → ℕ,
      (monomial n β).toWeakDual (torusFourierLp n (fun i ↦ (γ i : ℤ))) =
        if β = γ then 1 else 0 := fun γ ↦ by
    change contToWeakDualL1 n (torusChar n (fun i ↦ (β i : ℤ))) _ = _
    rw [contToWeakDualL1_torusChar_fourier]
    have hiff : ((fun i ↦ (β i : ℤ)) = fun i ↦ (γ i : ℤ)) ↔ β = γ :=
      ⟨fun h ↦ funext fun i ↦ Int.ofNat.inj (congrFun h i), fun h ↦ by subst h; rfl⟩
    by_cases h : β = γ <;> [ (subst h; simp); simp [h, hiff.not.mpr h] ]
  simp_rw [hcoeff, mul_ite, mul_one, mul_zero] at hsum
  exact hsum.unique <| (hasSum_ite_eq β (∏ i : Fin n, z i ^ β i)).congr_fun fun γ ↦ by
    by_cases h : β = γ <;> [ (subst h; simp); simp [h, Ne.symm h] ]

private lemma contToWeakDualL1_radial_hasSum {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun β : Fin n → ℕ ↦
      (((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) •
        (monomial n β).toWeakDual) (contToWeakDualL1 n (radialCont hF hr0 hr1)) :=
  ((contToWeakDualL1 n).hasSum (hasSum_radialCont hF hr0 hr1)).congr_fun fun _ ↦ by
    rw [map_smul]; rfl

private lemma contToWeakDualL1_radial_fourier {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (α : Fin n → ℤ) :
    contToWeakDualL1 n (radialCont hF hr0 hr1) (torusFourierLp n α) =
      if ∀ i, 0 ≤ α i then
        ((r ^ (∑ i : Fin n, (α i).toNat) : ℝ) : ℂ) *
          Complex.holomorphicTaylorCoeff F 0 (fun i ↦ (α i).toNat)
      else 0 := by
  classical
  have hsum_α : HasSum (fun β : Fin n → ℕ ↦
      ((((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) •
        (monomial n β).toWeakDual) (torusFourierLp n α))
      (contToWeakDualL1 n (radialCont hF hr0 hr1) (torusFourierLp n α)) := by
    rw [HasSum]
    refine (((WeakDual.eval_continuous (torusFourierLp n α)).tendsto _).comp
      (contToWeakDualL1_radial_hasSum hF hr0 hr1)).congr fun S ↦ ?_
    dsimp only [Function.comp_def]
    induction S using Finset.induction_on with
    | empty => rfl
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb]; exact congrArg (_ + ·) ih
  simp_rw [show ∀ β : Fin n → ℕ,
      ((((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) •
        (monomial n β).toWeakDual) (torusFourierLp n α) =
        if (fun i ↦ (β i : ℤ)) = α then
          ((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β
        else 0 from fun β ↦ by
    change (((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β) *
      contToWeakDualL1 n (torusChar n (fun i ↦ (β i : ℤ))) (torusFourierLp n α) = _
    rw [contToWeakDualL1_torusChar_fourier]; split_ifs <;> simp] at hsum_α
  split_ifs with hα
  · set β₀ : Fin n → ℕ := fun i ↦ (α i).toNat
    have hβ₀ : (fun i ↦ (β₀ i : ℤ)) = α := funext fun i ↦ Int.toNat_of_nonneg (hα i)
    exact hsum_α.unique <| (hasSum_ite_eq β₀ _).congr_fun fun β ↦ by
      have hiff : ((fun i ↦ (β i : ℤ)) = α) ↔ β = β₀ :=
        ⟨fun h ↦ funext fun i ↦ by dsimp only [β₀]; have := congrFun h i; have := hα i; omega,
         fun h ↦ by subst h; exact hβ₀⟩
      by_cases h : β = β₀ <;> [ (subst h; simp [hβ₀]); simp [h, hiff.not.mpr h] ]
  · simp_rw [show ∀ β : Fin n → ℕ,
      (if (fun i ↦ (β i : ℤ)) = α then
        ((r ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff F 0 β else 0) = 0 from
      fun β ↦ by
        have hne : (fun i ↦ (β i : ℤ)) ≠ α := fun h ↦ hα fun i ↦ by
          rw [← congrFun h i]; exact Int.natCast_nonneg _
        simp [hne]] at hsum_α
    exact hsum_α.unique hasSum_zero

/-- Canonical equivalence with bounded holomorphic functions: every bounded holomorphic function
`F` on `unitPolydisc n` is represented on `unitPolydisc n` by a unique element of
`PolydiscHInfty n`. -/
theorem exists_of_bounded_differentiableOn {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (unitPolydisc n))
    (hbd : ∃ C : ℝ, ∀ z ∈ unitPolydisc n, ‖F z‖ ≤ C) :
    ∃! f : PolydiscHInfty n, ∀ z ∈ unitPolydisc n, f z = F z := by
  obtain ⟨C, hC⟩ := hbd
  set C' : ℝ := max C 0
  let Λk : ℕ → WeakDual ℂ (Lp ℂ 1 (polydiscTorusMeasure n)) := fun k ↦
    contToWeakDualL1 n (radialCont hF (radialSeq_nonneg k) (radialSeq_lt_one k))
  obtain ⟨Λ, _, hΛ_cl⟩ := (WeakDual.isCompact_closedBall 0 C').exists_clusterPt
    (f := Filter.map Λk atTop) (Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <|
      Filter.Eventually.of_forall fun k ↦ by
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        exact norm_contToWeakDualL1_le n _ (le_max_right C 0) fun θ ↦
          (hC _ (polydiscRadialPoint_mem_unitPolydisc
            (fun _ ↦ ⟨radialSeq_nonneg k, radialSeq_lt_one k⟩) θ)).trans (le_max_left _ _))
  have hΛ_fourier : ∀ α : Fin n → ℤ,
      Λ (torusFourierLp n α) =
        if ∀ i, 0 ≤ α i then Complex.holomorphicTaylorCoeff F 0 (fun i ↦ (α i).toNat)
        else 0 := fun α ↦ by
    have hlim_k : Tendsto (fun k : ℕ ↦ Λk k (torusFourierLp n α)) atTop
        (𝓝 (if ∀ i, 0 ≤ α i then Complex.holomorphicTaylorCoeff F 0 (fun i ↦ (α i).toNat)
          else 0)) := by
      simp_rw [Λk, contToWeakDualL1_radial_fourier hF (radialSeq_nonneg _) (radialSeq_lt_one _) α]
      split_ifs with hα
      · simpa using (tendsto_radialSeq_pow_complex _).mul tendsto_const_nhds
      · exact tendsto_const_nhds
    have hcl_eval : ClusterPt (Λ (torusFourierLp n α))
        (Filter.map (fun k ↦ Λk k (torusFourierLp n α)) atTop) := by
      have h1 := hΛ_cl.map (WeakDual.eval_continuous (torusFourierLp n α)).continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    exact eq_of_nhds_neBot (hcl_eval.mono hlim_k)
  let f : PolydiscHInfty n :=
    ⟨Λ, fun α ⟨i, hi⟩ ↦ by
      rw [hΛ_fourier α]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h i) hi.not_ge⟩
  have hf_eq : ∀ z ∈ unitPolydisc n, f z = F z := fun z hz ↦
    ((hasSum_evalFun f hz).congr_fun fun β ↦ by
      congr 1; symm; change Λ (torusFourierLp n (fun i ↦ (β i : ℤ))) = _
      rw [hΛ_fourier, ite_eq_left_iff.mpr fun h ↦ absurd (fun i ↦ Int.natCast_nonneg (β i)) h]
      rfl).unique (hasSum_taylor_unitPolydisc hF hz)
  exact ⟨f, hf_eq, fun g hg ↦ ext fun z hz ↦ (hg z hz).trans (hf_eq z hz).symm⟩

end PolydiscHInfty

/-- Canonical $\mathbb{C}$-linear embedding of multivariate complex polynomials
`MvPolynomial (Fin n) ℂ` into the weak-* polydisc Hardy space `PolydiscHInfty n`. -/
noncomputable def mvPolyToPolydiscHInfty (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] PolydiscHInfty n :=
  mvPolyLinearMap n (PolydiscHInfty.monomial n)

theorem mvPolyToPolydiscHInfty_def (n : ℕ) (q : MvPolynomial (Fin n) ℂ) :
    mvPolyToPolydiscHInfty n q =
      ∑ α ∈ q.support, q.coeff α • PolydiscHInfty.monomial n (fun i ↦ α i) := by rfl

@[simp] theorem mvPolyToPolydiscHInfty_monomial (n : ℕ) (α : Fin n →₀ ℕ) (c : ℂ) :
    mvPolyToPolydiscHInfty n (MvPolynomial.monomial α c) =
      c • PolydiscHInfty.monomial n (fun i ↦ α i) :=
  mvPolyLinearMap_monomial n (PolydiscHInfty.monomial n) α c

@[simp] theorem mvPolyToPolydiscHInfty_apply_of_mem (n : ℕ) (q : MvPolynomial (Fin n) ℂ)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mvPolyToPolydiscHInfty n q z = MvPolynomial.eval z q :=
  mvPolyLinearMap_eval n (PolydiscHInfty.monomial n)
    ⟨⟨fun f ↦ f z, fun _ _ ↦ PolydiscHInfty.add_apply _ _ z⟩,
      fun _ _ ↦ PolydiscHInfty.smul_apply _ _ z⟩ z
    (fun β ↦ PolydiscHInfty.monomial_apply_of_mem n β hz) q

/-- Multivariate polynomials are weak-* dense in `PolydiscHInfty n` for every dimension `n : ℕ`. -/
theorem dense_range_mvPolyToPolydiscHInfty (n : ℕ) :
    Dense (Set.range (mvPolyToPolydiscHInfty n)) := by
  classical
  intro f
  set C : ℝ := ‖f.toWeakDual.toStrongDual‖
  let gk : ℕ → PolydiscHInfty n := fun k ↦
    ⟨PolydiscHInfty.contToWeakDualL1 n
        (radialCont f.differentiableOn (radialSeq_nonneg k) (radialSeq_lt_one k)),
      fun α ⟨i, hi⟩ ↦ by
        rw [PolydiscHInfty.contToWeakDualL1_radial_fourier f.differentiableOn]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h i) hi.not_ge⟩
  have hgk_cl : ∀ k, gk k ∈ closure (Set.range (mvPolyToPolydiscHInfty n)) := fun k ↦ by
    have hsum_g : HasSum (fun β : Fin n → ℕ ↦
        (((radialSeq k ^ (∑ i : Fin n, β i) : ℝ) : ℂ) *
          Complex.holomorphicTaylorCoeff f 0 β) • PolydiscHInfty.monomial n β) (gk k) := by
      rw [HasSum, PolydiscHInfty.isInducing_toWeakDual.tendsto_nhds_iff]
      refine (PolydiscHInfty.contToWeakDualL1_radial_hasSum f.differentiableOn
        (radialSeq_nonneg k) (radialSeq_lt_one k)).congr fun S ↦ ?_
      dsimp only [Function.comp_def]
      induction S using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, PolydiscHInfty.toWeakDual_add,
          PolydiscHInfty.toWeakDual_smul, ih]
    exact isClosed_closure.mem_of_tendsto hsum_g <| Filter.Eventually.of_forall fun S ↦
      subset_closure ⟨∑ β ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β)
        (((radialSeq k ^ (∑ i : Fin n, β i) : ℝ) : ℂ) * Complex.holomorphicTaylorCoeff f 0 β),
        by simp only [map_sum, mvPolyToPolydiscHInfty_monomial]; rfl⟩
  have hgk_norm : ∀ k, ‖(gk k).toWeakDual.toStrongDual‖ ≤ C := fun k ↦
    PolydiscHInfty.norm_contToWeakDualL1_le n _ (norm_nonneg _) fun θ ↦ by
      have hz := polydiscRadialPoint_mem_unitPolydisc
        (fun _ ↦ ⟨radialSeq_nonneg k, radialSeq_lt_one k⟩) θ
      rw [show (radialCont f.differentiableOn (radialSeq_nonneg k) (radialSeq_lt_one k)) θ =
        f (polydiscRadialPoint (fun _ ↦ radialSeq k) θ) from rfl, PolydiscHInfty.apply_of_mem f hz]
      exact (ContinuousLinearMap.le_opNorm f.toWeakDual.toStrongDual _).trans_eq
        (by rw [norm_polydiscPoissonKernelLp hz, mul_one])
  have hgk_eval : ∀ k (α : Fin n → ℤ),
      (gk k).toWeakDual (torusFourierLp n α) =
        ((radialSeq k ^ (∑ i : Fin n, (α i).natAbs) : ℝ) : ℂ) *
          f.toWeakDual (torusFourierLp n α) := fun k α ↦ by
    change PolydiscHInfty.contToWeakDualL1 n _ _ = _
    rw [PolydiscHInfty.contToWeakDualL1_radial_fourier f.differentiableOn]
    split_ifs with hα
    · have hna : ∀ i : Fin n, (α i).toNat = (α i).natAbs := fun i ↦ by have := hα i; omega
      simp_rw [hna]
      rw [show Complex.holomorphicTaylorCoeff f 0 (fun i ↦ (α i).natAbs) =
          f.toWeakDual (torusFourierLp n (fun i ↦ ((α i).natAbs : ℤ))) from
        PolydiscHInfty.holomorphicTaylorCoeff_evalFun f _]
      congr 3; funext i; have := hα i; omega
    · push Not at hα; rw [f.vanish_neg hα, mul_zero]
  have hgk_span : ∀ x ∈ Submodule.span ℂ (Set.range (torusFourierLp n)),
      Tendsto (fun k : ℕ ↦ (gk k).toWeakDual x) atTop (𝓝 (f.toWeakDual x)) := fun x hx ↦ by
    refine Submodule.span_induction (p := fun y _ ↦
      Tendsto (fun k : ℕ ↦ (gk k).toWeakDual y) atTop (𝓝 (f.toWeakDual y))) ?_
      (by simpa only [map_zero] using tendsto_const_nhds)
      (fun _ _ _ _ iha ihb ↦ by simpa only [map_add] using iha.add ihb)
      (fun c _ _ iha ↦ by simpa only [map_smul] using iha.const_smul c) hx
    rintro _ ⟨α, rfl⟩
    simp_rw [hgk_eval]; simpa using (tendsto_radialSeq_pow_complex _).mul tendsto_const_nhds
  have hgk_tendsto : Tendsto gk atTop (𝓝 f) := by
    rw [PolydiscHInfty.isInducing_toWeakDual.tendsto_nhds_iff,
      tendsto_iff_forall_eval_tendsto_topDualPairing]
    intro h
    change Tendsto (fun k ↦ (gk k).toWeakDual h) atTop (𝓝 (f.toWeakDual h))
    rw [Metric.tendsto_atTop]; intro ε hε
    have hmem_cl : h ∈ closure (Submodule.span ℂ (Set.range (torusFourierLp n)) :
        Set (Lp ℂ 1 (polydiscTorusMeasure n))) := by
      change h ∈ (Submodule.span ℂ (Set.range (torusFourierLp n))).topologicalClosure
      rw [dense_span_torusFourierLp n]; trivial
    have hC1 : 0 < 2 * C + 1 := by positivity
    obtain ⟨g, hg_span, hg_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / (2 * (2 * C + 1)))
      (by positivity)
    rw [dist_eq_norm] at hg_dist
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hgk_span g hg_span) (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, show (gk k).toWeakDual h - f.toWeakDual h =
      (gk k).toWeakDual (h - g) + ((gk k).toWeakDual g - f.toWeakDual g) +
        f.toWeakDual (g - h) by rw [map_sub, map_sub]; ring]
    have h1 : ‖(gk k).toWeakDual (h - g)‖ ≤ C * ‖h - g‖ :=
      (ContinuousLinearMap.le_opNorm (gk k).toWeakDual.toStrongDual (h - g)).trans
        (mul_le_mul_of_nonneg_right (hgk_norm k) (norm_nonneg _))
    have h2 : ‖(gk k).toWeakDual g - f.toWeakDual g‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN k hk
    have h3 : ‖f.toWeakDual (g - h)‖ ≤ C * ‖h - g‖ := by
      rw [← norm_sub_rev]; exact ContinuousLinearMap.le_opNorm f.toWeakDual.toStrongDual (g - h)
    have h2C : 2 * C * ‖h - g‖ < ε / 2 := by
      have h4 : 2 * C * ‖h - g‖ ≤ (2 * C + 1) * ‖h - g‖ := by nlinarith [norm_nonneg (h - g)]
      have h5 := mul_lt_mul_of_pos_left hg_dist hC1
      rw [show (2 * C + 1) * (ε / (2 * (2 * C + 1))) = ε / 2 by field_simp [hC1.ne']] at h5
      linarith
    linarith [norm_add_le ((gk k).toWeakDual (h - g)) ((gk k).toWeakDual g - f.toWeakDual g),
      norm_add_le ((gk k).toWeakDual (h - g) + ((gk k).toWeakDual g - f.toWeakDual g))
        (f.toWeakDual (g - h))]
  exact isClosed_closure.mem_of_tendsto hgk_tendsto (Filter.Eventually.of_forall hgk_cl)

end PolydiscHInftySection

end Papers.arxiv_2410_04131
