module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction
public import PaperLib.Geometry.BlaschkePetkantschin.LinearBlaschkePetkantschin

import PaperLib.Geometry.BlaschkePetkantschin.LinearIntersectionBP
import PaperLib.Geometry.BlaschkePetkantschin.RelativeAffineGrassmannian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Section 4.1 & Section 7.1: Constant Telescoping and Disintegration Helpers

Formalization of Theorem 4.1 (`\label{ThmGeneral}`, `\eqref{eq:defJ}`, `\eqref{eq:Ddef}`,
`EmilMarkusChristoph.tex:390–413`) and its complete proof in Section 7.1
(`EmilMarkusChristoph.tex:886–1284`), including the Gamma/sphere-area telescoping identity
`\eqref{eq:!!!const}` (`bpInterConst_mul_ratajAxisConst_eq_bpConst`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace EuclideanSpace.AffineGrassmannian

/-! ### 1. Constant Telescoping Identity (`\eqref{eq:!!!const}`) -/

section ConstantTelescoping

private noncomputable def cumSphereArea (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, sphereArea (j + 1)

private lemma cumSphereArea_pos (k : ℕ) : 0 < cumSphereArea k :=
  Finset.prod_pos fun j _ ↦ sphereArea_pos (Nat.succ_pos j)

private lemma cumSphereArea_ne_zero (k : ℕ) : cumSphereArea k ≠ 0 :=
  (cumSphereArea_pos k).ne'

private lemma cumSphereArea_zero : cumSphereArea 0 = 1 :=
  Finset.prod_range_zero _

private lemma cumSphereArea_succ (k : ℕ) :
    cumSphereArea (k + 1) = cumSphereArea k * sphereArea (k + 1) :=
  Finset.prod_range_succ _ k

private lemma prod_Icc_sphereArea_sub_add_one {a b : ℕ} (hab : a ≤ b) :
    (∏ i ∈ Finset.Icc 1 a, sphereArea (b - i + 1)) =
      cumSphereArea b / cumSphereArea (b - a) := by
  have hbij : (∏ i ∈ Finset.Icc 1 a, sphereArea (b - i + 1)) =
      ∏ j ∈ Finset.Ico (b - a) b, sphereArea (j + 1) := by
    refine Finset.prod_bij (fun i _ ↦ b - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      exact ⟨b - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [show b - i + 1 = (b - i) + 1 by omega]
  have hmul : cumSphereArea (b - a) * (∏ j ∈ Finset.Ico (b - a) b, sphereArea (j + 1)) =
      cumSphereArea b :=
    Finset.prod_range_mul_prod_Ico (fun j ↦ sphereArea (j + 1)) (Nat.sub_le b a)
  rw [hbij, ← hmul, mul_div_cancel_left₀ _ (cumSphereArea_ne_zero (b - a))]

private lemma gamma_half_natCast_eq {m : ℕ} (hm : 0 < m) :
    Real.Gamma ((m : ℝ) / 2) = 2 * Real.pi ^ ((m : ℝ) / 2) / sphereArea m := by
  rw [sphereArea_def]
  have hG : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp

/-- **Constant telescoping identity (`\eqref{eq:!!!const}`, `EmilMarkusChristoph.tex:1144–1282`)**:
for $n \ge 2$, $1 \le q < n$, and $0 \le \gamma < q$,
$$\bar{b}(n, q, \gamma)\, a(n - \gamma, n - q, q - \gamma, \gamma + 1)\,
  \frac{\omega_{q-\gamma}}{\omega_{n-\gamma}}\,
  \frac{\omega_{n-q}\omega_{q-\gamma}}{\omega_{n-\gamma}} = D(n, q, \gamma).$$ -/
theorem bpInterConst_mul_ratajAxisConst_eq_bpConst {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) :
    bpInterConst n q γ *
        ratajAxisConst (n - γ) (n - q) (q - γ) ((γ + 1 : ℕ) : ℝ) *
        (sphereArea (q - γ) / sphereArea (n - γ)) *
        (sphereArea (n - q) * sphereArea (q - γ) / sphereArea (n - γ)) =
      bpConst n q γ := by
  let _ := hn; let _ := hq1
  have hrataj_fac : ∀ i ∈ Finset.Icc 1 (n - q),
      (Real.Gamma (((n - γ - i : ℕ) : ℝ) / 2) *
          Real.Gamma ((((n - γ - (q - γ) - i + 1 : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) / 2)) /
        (Real.Gamma ((((n - γ - i : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) / 2) *
          Real.Gamma (((n - γ - (q - γ) - i + 1 : ℕ) : ℝ) / 2)) =
      (sphereArea (n - i + 1) * sphereArea (n - q - i + 1)) /
        (sphereArea ((n - γ - 1) - i + 1) * sphereArea ((n - q + γ + 1) - i + 1)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hidx1 : (n - γ - 1) - i + 1 = n - γ - i := by omega
    have hidx2 : (n - q + γ + 1) - i + 1 = n - q + γ - i + 2 := by omega
    have hidx3 : n - γ - (q - γ) - i + 1 = n - q - i + 1 := by omega
    have hr1 : (((n - q - i + 1 : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) / 2 =
        (((n - q + γ - i + 2 : ℕ) : ℝ)) / 2 := by
      have hnat : (n - q - i + 1) + (γ + 1) = n - q + γ - i + 2 := by omega
      rw [show (((n - q - i + 1 : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) =
        ((n - q + γ - i + 2 : ℕ) : ℝ) from by exact_mod_cast hnat]
    have hr2 : (((n - γ - i : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) / 2 =
        (((n - i + 1 : ℕ) : ℝ)) / 2 := by
      have hnat : (n - γ - i) + (γ + 1) = n - i + 1 := by omega
      rw [show (((n - γ - i : ℕ) : ℝ) + ((γ + 1 : ℕ) : ℝ)) =
        ((n - i + 1 : ℕ) : ℝ) from by exact_mod_cast hnat]
    rw [hidx1, hidx2, hidx3, hr1, hr2,
      gamma_half_natCast_eq (by omega : 0 < n - γ - i),
      gamma_half_natCast_eq (by omega : 0 < n - q + γ - i + 2),
      gamma_half_natCast_eq (by omega : 0 < n - i + 1),
      gamma_half_natCast_eq (by omega : 0 < n - q - i + 1)]
    have hw1 := sphereArea_ne_zero (by omega : 0 < n - γ - i)
    have hw2 := sphereArea_ne_zero (by omega : 0 < n - q + γ - i + 2)
    have hw3 := sphereArea_ne_zero (by omega : 0 < n - i + 1)
    have hw4 := sphereArea_ne_zero (by omega : 0 < n - q - i + 1)
    have hpi : Real.pi ^ (((n - γ - i : ℕ) : ℝ) / 2) *
        Real.pi ^ (((n - q + γ - i + 2 : ℕ) : ℝ) / 2) =
        Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) *
          Real.pi ^ (((n - q - i + 1 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
      congr 1
      have hnat : (n - γ - i) + (n - q + γ - i + 2) = (n - i + 1) + (n - q - i + 1) := by omega
      have hcast : ((n - γ - i : ℕ) : ℝ) + ((n - q + γ - i + 2 : ℕ) : ℝ) =
          ((n - i + 1 : ℕ) : ℝ) + ((n - q - i + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hp3 := (Real.rpow_pos_of_pos Real.pi_pos (((n - i + 1 : ℕ) : ℝ) / 2)).ne'
    have hp4 := (Real.rpow_pos_of_pos Real.pi_pos (((n - q - i + 1 : ℕ) : ℝ) / 2)).ne'
    calc (2 * Real.pi ^ (((n - γ - i : ℕ) : ℝ) / 2) / sphereArea (n - γ - i)) *
          (2 * Real.pi ^ (((n - q + γ - i + 2 : ℕ) : ℝ) / 2) /
            sphereArea (n - q + γ - i + 2)) /
          ((2 * Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) / sphereArea (n - i + 1)) *
            (2 * Real.pi ^ (((n - q - i + 1 : ℕ) : ℝ) / 2) / sphereArea (n - q - i + 1)))
        = (4 * (Real.pi ^ (((n - γ - i : ℕ) : ℝ) / 2) *
            Real.pi ^ (((n - q + γ - i + 2 : ℕ) : ℝ) / 2))) /
          (4 * (Real.pi ^ (((n - i + 1 : ℕ) : ℝ) / 2) *
            Real.pi ^ (((n - q - i + 1 : ℕ) : ℝ) / 2))) *
          ((sphereArea (n - i + 1) * sphereArea (n - q - i + 1)) /
            (sphereArea (n - γ - i) * sphereArea (n - q + γ - i + 2))) := by field_simp
      _ = (sphereArea (n - i + 1) * sphereArea (n - q - i + 1)) /
            (sphereArea (n - γ - i) * sphereArea (n - q + γ - i + 2)) := by
          rw [hpi, div_self (mul_ne_zero (by norm_num) (mul_ne_zero hp3 hp4)), one_mul]
  have hrataj_eq : ratajAxisConst (n - γ) (n - q) (q - γ) ((γ + 1 : ℕ) : ℝ) =
      ((cumSphereArea n / cumSphereArea q) * (cumSphereArea (n - q) / cumSphereArea 0)) /
        ((cumSphereArea (n - γ - 1) / cumSphereArea (q - γ - 1)) *
          (cumSphereArea (n - q + γ + 1) / cumSphereArea (γ + 1))) := by
    rw [ratajAxisConst_def, Finset.prod_congr rfl hrataj_fac, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      prod_Icc_sphereArea_sub_add_one (Nat.sub_le n q),
      prod_Icc_sphereArea_sub_add_one (le_refl (n - q)),
      prod_Icc_sphereArea_sub_add_one (by omega : n - q ≤ n - γ - 1),
      prod_Icc_sphereArea_sub_add_one (by omega : n - q ≤ n - q + γ + 1)]
    rw [show n - (n - q) = q by omega,
      show (n - q) - (n - q) = 0 by omega,
      show (n - γ - 1) - (n - q) = q - γ - 1 by omega,
      show (n - q + γ + 1) - (n - q) = γ + 1 by omega]
  rw [hrataj_eq, bpInterConst_eq_prod_sphereArea_div hγq.le hqn.le, bpConst_def]
  change (cumSphereArea (n - γ) * cumSphereArea q * cumSphereArea (n - q + γ)) /
      (cumSphereArea n * cumSphereArea γ * cumSphereArea (n - q) * cumSphereArea (q - γ)) *
      (((cumSphereArea n / cumSphereArea q) * (cumSphereArea (n - q) / cumSphereArea 0)) /
        ((cumSphereArea (n - γ - 1) / cumSphereArea (q - γ - 1)) *
          (cumSphereArea (n - q + γ + 1) / cumSphereArea (γ + 1)))) *
      (sphereArea (q - γ) / sphereArea (n - γ)) *
      (sphereArea (n - q) * sphereArea (q - γ) / sphereArea (n - γ)) =
    (sphereArea (γ + 1) * sphereArea (q - γ) * sphereArea (n - q)) /
      (sphereArea (n - (q - γ) + 1) * sphereArea (n - γ))
  have h1 : cumSphereArea (n - γ) = cumSphereArea (n - γ - 1) * sphereArea (n - γ) := by
    have h := cumSphereArea_succ (n - γ - 1)
    rwa [show (n - γ - 1) + 1 = n - γ by omega] at h
  have h2 : cumSphereArea (q - γ) = cumSphereArea (q - γ - 1) * sphereArea (q - γ) := by
    have h := cumSphereArea_succ (q - γ - 1)
    rwa [show (q - γ - 1) + 1 = q - γ by omega] at h
  have h3 : cumSphereArea (n - q + γ + 1) =
      cumSphereArea (n - q + γ) * sphereArea (n - (q - γ) + 1) := by
    calc cumSphereArea (n - q + γ + 1)
        = cumSphereArea (n - q + γ) * sphereArea (n - q + γ + 1) := cumSphereArea_succ _
      _ = cumSphereArea (n - q + γ) * sphereArea (n - (q - γ) + 1) := by
          rw [show n - q + γ + 1 = n - (q - γ) + 1 by omega]
  have h4 : cumSphereArea (γ + 1) = cumSphereArea γ * sphereArea (γ + 1) :=
    cumSphereArea_succ γ
  rw [h1, h2, h3, h4, cumSphereArea_zero, div_one]
  have hc1 := cumSphereArea_ne_zero n
  have hc2 := cumSphereArea_ne_zero q
  have hc3 := cumSphereArea_ne_zero γ
  have hc4 := cumSphereArea_ne_zero (n - q)
  have hc5 := cumSphereArea_ne_zero (n - γ - 1)
  have hc6 := cumSphereArea_ne_zero (q - γ - 1)
  have hc7 := cumSphereArea_ne_zero (n - q + γ)
  have hw1 := sphereArea_ne_zero (Nat.succ_pos γ)
  have hw2 := sphereArea_ne_zero (Nat.sub_pos_of_lt hγq)
  have hw3 := sphereArea_ne_zero (Nat.sub_pos_of_lt hqn)
  have hw4 := sphereArea_ne_zero (Nat.succ_pos (n - (q - γ)))
  have hw5 := sphereArea_ne_zero (by omega : 0 < n - γ)
  field_simp

end ConstantTelescoping

/-! ### 2. Measure, Projection, and Orthogonal Disintegration Helpers -/

section Helpers

theorem finrank_orth_eq {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ Wᗮ = n - Module.finrank ℝ W := by
  have h := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at h
  omega

private lemma volume_closedBall_submodule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (hk : Module.finrank ℝ V = k) {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure V) (Metric.closedBall 0 R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr.symm
  have hpre : e ⁻¹' Metric.closedBall 0 R = Metric.closedBall 0 R := by ext x; simp
  rw [← e.measurePreserving.map_eq, Measure.map_apply e.continuous.measurable
    Metric.isClosed_closedBall.measurableSet, hpre, volume_closedBall_eq_ofReal k hR]

private lemma starProjection_eq_zero_iff_mem_orth {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Submodule ℝ V} {x : V} :
    W.starProjection x = 0 ↔ x ∈ Wᗮ := by
  refine ⟨fun h ↦ by simpa [h] using Submodule.sub_starProjection_mem_orthogonal (K := W) x,
    fun hx ↦ ?_⟩
  have h := Submodule.starProjection_eq_self_iff.mpr hx
  rwa [← ContinuousLinearMap.starProjection_orthCompl, ContinuousLinearMap.orthCompl_apply,
    sub_eq_self] at h

private lemma measurable_lintegral_subspace_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    {W : α → Grassmannian n d} (hW : Measurable W) {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.1) ∂volume := by
  let P : α × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (W p.1).starProjection p.2
  have hP : Measurable P := ContinuousLinearMap.measurable_apply₂.comp
    (((Grassmannian.measurable_starProjection n d).comp (hW.comp measurable_fst)).prodMk
      measurable_snd)
  let A : Set (α × EuclideanSpace ℝ (Fin n)) := {p | ‖p.2 - P p‖ ≤ 1}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_snd.sub hP)) measurable_const
  let G : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := A.indicator fun p ↦ F (p.1, P p)
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk hP)).indicator hA
  have heq : (fun a : α ↦ ∫⁻ x : (W a).toSubmodule, F (a, x.1) ∂volume) =
      fun a ↦ ENNReal.ofReal (unitBallVolume (n - d))⁻¹ *
        ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume := by
    funext a
    let L := W a
    let φ : EuclideanSpace ℝ (Fin n) → L.toSubmodule × L.toSubmoduleᗮ :=
      WithLp.ofLp ∘ L.toSubmodule.orthogonalDecomposition
    have hmp : MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((volume : Measure L.toSubmodule).prod (volume : Measure L.toSubmoduleᗮ)) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_ofLp L.toSubmodule L.toSubmoduleᗮ).comp
        L.toSubmodule.orthogonalDecomposition.measurePreserving
    let f1 : L.toSubmodule → ℝ≥0∞ := fun x ↦ F (a, x.1)
    let f2 : L.toSubmoduleᗮ → ℝ≥0∞ := (Metric.closedBall (0 : L.toSubmoduleᗮ) 1).indicator 1
    have hf1 : Measurable f1 := hF.comp (measurable_const.prodMk measurable_subtype_coe)
    have hf2 : Measurable f2 := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hdec : ∀ z : EuclideanSpace ℝ (Fin n), G (a, z) = f1 (φ z).1 * f2 (φ z).2 := fun z ↦ by
      have hz : z = (φ z).1.1 + (φ z).2.1 := by simp [φ]
      have hpr : L.starProjection z = (φ z).1.1 := by
        conv_lhs => rw [hz]
        rw [Grassmannian.starProjection_def, map_add,
          Submodule.starProjection_eq_self_iff.mpr (φ z).1.2,
          starProjection_eq_zero_iff_mem_orth.mpr (φ z).2.2, add_zero]
      have horth : z - L.starProjection z = (φ z).2.1 := by rw [hpr]; exact sub_eq_of_eq_add' hz
      by_cases hmem : (φ z).2 ∈ Metric.closedBall (0 : L.toSubmoduleᗮ) 1
      · have hA_mem : (a, z) ∈ A := by
          change ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f1, f2]
        rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact congrArg (fun x ↦ F (a, x)) hpr
      · have hA_nmem : (a, z) ∉ A := by
          change ¬ ‖z - L.starProjection z‖ ≤ 1; simpa [horth] using hmem
        dsimp only [G, f2]
        rw [Set.indicator_of_notMem hA_nmem, Set.indicator_of_notMem hmem, mul_zero]
    have hpos := unitBallVolume_pos (n - d)
    have hrew : (∫⁻ z : EuclideanSpace ℝ (Fin n), f1 (φ z).1 * f2 (φ z).2 ∂volume) =
        ∫⁻ p : L.toSubmodule × L.toSubmoduleᗮ, f1 p.1 * f2 p.2 ∂(volume.map φ) :=
      (lintegral_map ((hf1.comp measurable_fst).mul (hf2.comp measurable_snd))
        hmp.measurable).symm
    have hprod : ∫⁻ z : EuclideanSpace ℝ (Fin n), G (a, z) ∂volume =
        (∫⁻ x : L.toSubmodule, f1 x ∂volume) * ENNReal.ofReal (unitBallVolume (n - d)) := by
      rw [lintegral_congr hdec, hrew, hmp.map_eq,
        lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
        volume_closedBall_submodule (by rw [finrank_orth_eq, L.finrank_eq]) zero_le_one,
        one_pow, mul_one]
    rw [hprod, mul_comm (∫⁻ x : L.toSubmodule, f1 x ∂volume), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [heq]; exact measurable_const.mul hG.lintegral_prod_right'

theorem measurable_lintegral_orthCompl {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (hd : d ≤ n) {W : α → Grassmannian n d} (hW : Measurable W)
    {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : α ↦ ∫⁻ x : (W a).toSubmoduleᗮ, F (a, x.1) ∂volume := by
  have h1 := measurable_lintegral_subspace_family
    ((Grassmannian.orthComplEquiv hd).continuous.measurable.comp hW) hF
  have hcongr : (fun a : α ↦
      ∫⁻ x : (Grassmannian.orthComplEquiv hd (W a)).toSubmodule, F (a, x.1) ∂volume) =
      fun a ↦ ∫⁻ x : (W a).toSubmoduleᗮ, F (a, x.1) ∂volume := by
    funext a
    have heq : ∀ (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))), S₁ = S₂ →
        (∫⁻ x : S₁, F (a, x.1) ∂volume) = ∫⁻ x : S₂, F (a, x.1) ∂volume := by rintro _ _ rfl; rfl
    exact heq _ _ (Grassmannian.toSubmodule_orthComplEquiv hd (W a))
  exact hcongr ▸ h1

theorem lintegral_polar_submodule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℕ}
    (hV : Module.finrank ℝ V = m) (hm : 0 < m) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : V, f x ∂volume =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) *
        (∫⁻ u in Metric.sphere (0 : V) 1, f (r • u) ∂μHE[m - 1]) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hV.symm ▸ hm)
  have hm_prod : Measurable fun p : Metric.sphere (0 : V) 1 × ℝ ↦
      ENNReal.ofReal (p.2 ^ (m - 1)) * f (p.2 • p.1.1) :=
    ((measurable_snd.pow_const _).ennreal_ofReal).mul
      (hf.comp ((continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf, hV,
    lintegral_lintegral_swap hm_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hres := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := V)
  rw [hV] at hres
  have h1 : (∫⁻ x : Metric.sphere (0 : V) 1,
      ENNReal.ofReal (r ^ (m - 1)) * f (r • x.1) ∂(volume : Measure V).toSphere) =
      ENNReal.ofReal (r ^ (m - 1)) *
        ∫⁻ x : Metric.sphere (0 : V) 1, f (r • x.1) ∂(volume : Measure V).toSphere :=
    lintegral_const_mul (ENNReal.ofReal (r ^ (m - 1)))
      ((hf.comp (measurable_const_smul r)).comp measurable_subtype_coe)
  rw [h1, hres]
  congr 1
  exact (lintegral_map (hf.comp (measurable_const_smul r)) measurable_subtype_coe).symm

theorem measurable_lintegral_sphere_family {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (hd : 0 < d) {W : α → Grassmannian n d} (hW : Measurable W)
    {F : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.1) ∂μHE[d - 1] := by
  let S : Set (α × EuclideanSpace ℝ (Fin n)) := {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2}
  have hnorm : Measurable fun p : α × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖ :=
    continuous_norm.measurable.comp measurable_snd
  let H : α × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    S.indicator fun p ↦ F (p.1, ‖p.2‖⁻¹ • p.2) * ENNReal.ofReal (‖p.2‖ ^ (d - 1))⁻¹
  have hH : Measurable H := ((hF.comp (measurable_fst.prodMk (hnorm.inv.smul measurable_snd))).mul
    ((hnorm.pow_const _).inv).ennreal_ofReal).indicator
    ((measurableSet_lt measurable_const hnorm).inter (measurableSet_lt hnorm measurable_const))
  have heq : (fun a : α ↦
      ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.1) ∂μHE[d - 1]) =
      fun a ↦ ∫⁻ x : (W a).toSubmodule, H (a, x.1) ∂volume := by
    funext a
    symm
    rw [lintegral_polar_submodule (W a).finrank_eq hd (f := fun x : (W a).toSubmodule ↦ H (a, x.1))
      (hH.comp (measurable_const.prodMk measurable_subtype_coe))]
    have hstep : ∀ r ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
        (∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, H (a, (r • u).1) ∂μHE[d - 1]) =
        (Set.Ioo (1 : ℝ) 2).indicator
          (fun _ ↦ ∫⁻ u in Metric.sphere (0 : (W a).toSubmodule) 1, F (a, u.1) ∂μHE[d - 1]) r :=
      fun r hr ↦ by
        have hru : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1, ‖(r • u).1‖ = r := fun u hu ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hu
          rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
            show ‖u.1‖ = 1 from hu, mul_one]
        by_cases hr12 : r ∈ Set.Ioo (1 : ℝ) 2
        · rw [Set.indicator_of_mem hr12]
          have hcongr : ∀ u ∈ Metric.sphere (0 : (W a).toSubmodule) 1,
              H (a, (r • u).1) = F (a, u.1) * ENNReal.ofReal (r ^ (d - 1))⁻¹ := fun u hu ↦ by
            have hmem : (a, (r • u).1) ∈ S := by rw [Set.mem_ofPred_eq, hru u hu]; exact hr12
            dsimp only [H]
            rw [Set.indicator_of_mem hmem, hru u hu,
              Submodule.coe_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
          rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr,
            lintegral_mul_const' (ENNReal.ofReal (r ^ (d - 1))⁻¹)
              (fun x : (W a).toSubmodule ↦ F (a, x.1)) ENNReal.ofReal_ne_top,
            mul_left_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr _),
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
              ENNReal.ofReal_ne_top, mul_one]
        · rw [Set.indicator_of_notMem hr12,
            setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun u hu ↦
              Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hru u hu]; exact hr12) _]
          simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun _ (hr : _ ∈ Set.Ioo (1 : ℝ) 2) ↦ lt_trans zero_lt_one hr.1),
      setLIntegral_const, Real.volume_Ioo]
    norm_num
  rw [heq]
  exact measurable_lintegral_subspace_family hW hH

theorem measurable_subspaceDet_span_singleton {m p : ℕ} (hp : p < m) :
    Measurable fun q : Grassmannian m p × EuclideanSpace ℝ (Fin m) ↦
      subspaceDet (ℝ ∙ q.2) q.1.toSubmodule := by
  have heq : (fun q : Grassmannian m p × EuclideanSpace ℝ (Fin m) ↦
      subspaceDet (ℝ ∙ q.2) q.1.toSubmodule) =
      fun q ↦ if q.2 = 0 then 1
        else ‖(Grassmannian.orthComplEquiv hp.le q.1).starProjection (‖q.2‖⁻¹ • q.2)‖ := by
    funext ⟨W, u⟩
    by_cases hu : u = 0
    · subst hu
      simp [subspaceDet_bot_left]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
      let v : EuclideanSpace ℝ (Fin m) := ‖u‖⁻¹ • u
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hspan : (ℝ ∙ u) = (ℝ ∙ v) :=
        (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr hu)))
          u).symm
      have hW_dim : Module.finrank ℝ W.toSubmodule <
          Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
        rw [W.finrank_eq, finrank_euclideanSpace_fin]
        exact hp
      rw [hspan, subspaceDet_span_singleton hv_norm hW_dim, Grassmannian.starProjection_def,
        Grassmannian.toSubmodule_orthComplEquiv]
  rw [heq]
  have hS : MeasurableSet {q : Grassmannian m p × EuclideanSpace ℝ (Fin m) | q.2 = 0} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  have hP : Measurable fun q : Grassmannian m p × EuclideanSpace ℝ (Fin m) ↦
      (Grassmannian.orthComplEquiv hp.le q.1).starProjection (‖q.2‖⁻¹ • q.2) :=
    ContinuousLinearMap.measurable_apply₂.comp
      (((Grassmannian.measurable_starProjection m (m - p)).comp
        ((Grassmannian.orthComplEquiv hp.le).continuous.measurable.comp measurable_fst)).prodMk
        ((continuous_norm.measurable.comp measurable_snd).inv.smul measurable_snd))
  exact Measurable.ite hS measurable_const (continuous_norm.measurable.comp hP)

private lemma orthogonal_comap_inf_orthCompl {n : ℕ}
    {S W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hSW : S ≤ W) :
    ((W ⊓ Sᗮ).comap Sᗮ.subtype)ᗮ = Wᗮ.comap Sᗮ.subtype := by
  let K := Sᗮ
  ext ⟨x, hxK⟩
  simp only [Submodule.mem_orthogonal, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_inf]
  refine ⟨fun h w hwW ↦ ?_, fun h y hy ↦ h y.1 hy.1⟩
  have hw_decomp : w = S.starProjection w + K.starProjection w :=
    (Submodule.starProjection_add_starProjection_orthogonal w).symm
  have h1 : ⟪S.starProjection w, x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal S x).mp hxK _ (Submodule.starProjection_apply_mem S w)
  have h2 : K.starProjection w ∈ W ∧ K.starProjection w ∈ K := by
    refine ⟨?_, Submodule.starProjection_apply_mem K w⟩
    rw [Submodule.starProjection_orthogonal_val]
    exact W.sub_mem hwW (hSW (Submodule.starProjection_apply_mem S w))
  rw [hw_decomp, inner_add_left, h1, zero_add]
  exact h ⟨K.starProjection w, h2.2⟩ h2

private lemma coe_mem_of_mem_comap_orthCompl_orthogonal {n : ℕ}
    {S W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hSW : S ≤ W)
    {y : Sᗮ} (hy : y ∈ (Wᗮ.comap Sᗮ.subtype)ᗮ) :
    (y : EuclideanSpace ℝ (Fin n)) ∈ W := by
  rw [← Submodule.orthogonal_orthogonal W]
  intro v hv
  exact (Submodule.mem_orthogonal _ y).mp hy ⟨v, Submodule.orthogonal_le hSW hv⟩ hv

private lemma finrank_comap_subtype_eq_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A K : Submodule ℝ E} (hAK : A ≤ K) :
    Module.finrank ℝ (A.comap K.subtype) = Module.finrank ℝ A := by
  have hmap : (A.comap K.subtype).map K.subtype = A :=
    Submodule.map_comap_eq_of_le (hAK.trans_eq K.range_subtype.symm)
  have h1 := Submodule.finrank_map_subtype_eq K (A.comap K.subtype)
  rw [hmap] at h1
  exact h1.symm

theorem lintegral_orthCompl_interLinear_eq {n q γ : ℕ}
    (hqn : q < n) (hγq : γ < q)
    {f_I H_I : ℝ → ℝ≥0∞} (hf_I : Measurable f_I) (hH_I : Measurable H_I)
    (L₀ : Grassmannian n γ)
    (L₁ : Grassmannian.Containing L₀.toSubmodule q)
    (L₂ : Grassmannian.Containing L₀.toSubmodule (n - q + γ))
    (hsup : L₁.1.toSubmodule ⊔ L₂.1.toSubmodule = ⊤) :
    (∫⁻ x : L₂.1.toSubmoduleᗮ,
        f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          ((AffineGrassmannian.interLinear (by omega : γ ≤ n)
            (AffineGrassmannian.mkOfPoint L₂.1 x.1) L₁.1 : AffineGrassmannian n γ) : Set _)) *
          H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
            ((AffineGrassmannian.mkOfPoint L₂.1 x.1 : AffineGrassmannian n (n - q + γ)) :
              Set _)) ∂volume) =
      ENNReal.ofReal (subspaceDet L₁.1.toSubmodule L₂.1.toSubmodule) *
        ∫⁻ t' : ↥((L₁.1.toSubmodule ⊓ L₀.toSubmoduleᗮ).comap L₀.toSubmoduleᗮ.subtype),
          f_I ‖(t' : EuclideanSpace ℝ (Fin n))‖ *
            H_I ‖L₂.1.toSubmoduleᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n))‖ ∂volume := by
  have hγn : γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let E₀ := L₀.toSubmoduleᗮ
  let B₁' : Submodule ℝ E₀ := (L₁.1.toSubmodule ⊓ E₀).comap E₀.subtype
  let B₂ : Submodule ℝ E₀ := L₂.1.toSubmoduleᗮ.comap E₀.subtype
  have hfin_E₀ : Module.finrank ℝ E₀ = n - γ := by rw [finrank_orth_eq, L₀.finrank_eq]
  have hfin_B₁' : Module.finrank ℝ B₁' = q - γ := by
    rw [finrank_comap_subtype_eq_of_le inf_le_right]
    have hsup1 : L₀.toSubmodule ⊔ (L₁.1.toSubmodule ⊓ E₀) = L₁.1.toSubmodule := by
      rw [inf_comm]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection L₁.2
    have hinf1 : L₀.toSubmodule ⊓ (L₁.1.toSubmodule ⊓ E₀) = ⊥ :=
      disjoint_iff.mp (L₀.toSubmodule.orthogonal_disjoint.mono_right inf_le_right)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule (L₁.1.toSubmodule ⊓ E₀)
    rw [hsup1, hinf1, finrank_bot, add_zero, L₀.finrank_eq, L₁.1.finrank_eq] at hd
    omega
  have hfin_B₂ : Module.finrank ℝ B₂ = q - γ := by
    rw [finrank_comap_subtype_eq_of_le (Submodule.orthogonal_le L₂.2),
      finrank_orth_eq, L₂.1.finrank_eq]
    omega
  have hfin_B₂O : Module.finrank ℝ B₂ᗮ = n - q := by
    have hd := Submodule.finrank_add_finrank_orthogonal B₂
    rw [hfin_E₀, hfin_B₂] at hd
    omega
  have hL₁₂_inf : L₁.1.toSubmodule ⊓ L₂.1.toSubmodule = L₀.toSubmodule := by
    refine (Submodule.eq_of_le_of_finrank_eq (le_inf L₁.2 L₂.2) ?_).symm
    have hd := Submodule.finrank_sup_add_finrank_inf_eq L₁.1.toSubmodule L₂.1.toSubmodule
    rw [hsup, finrank_top, finrank_euclideanSpace_fin, L₁.1.finrank_eq, L₂.1.finrank_eq] at hd
    rw [L₀.finrank_eq]
    omega
  have hdisj : Disjoint B₂ᗮ B₁' := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx2, hx1⟩
    have hxL₂ : (x : EuclideanSpace ℝ (Fin n)) ∈ L₂.1.toSubmodule :=
      coe_mem_of_mem_comap_orthCompl_orthogonal L₂.2 hx2
    have hxL₀ : (x : EuclideanSpace ℝ (Fin n)) ∈ L₀.toSubmodule :=
      hL₁₂_inf ▸ ⟨hx1.1, hxL₂⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp
      (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hxL₀, x.2⟩))
  let eB₂ : B₂ ≃ₗᵢ[ℝ] L₂.1.toSubmoduleᗮ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, Submodule.orthogonal_le L₂.2 y.2⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let eO : B₂ᗮᗮ ≃ₗᵢ[ℝ] L₂.1.toSubmoduleᗮ :=
    (LinearIsometryEquiv.ofEq B₂ᗮᗮ B₂ (Submodule.orthogonal_orthogonal B₂)).trans eB₂
  let Ψ : B₂ᗮᗮ → ℝ≥0∞ := fun x ↦
    f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      ((AffineGrassmannian.interLinear hγn
        (AffineGrassmannian.mkOfPoint L₂.1 (eO x).1) L₁.1 : AffineGrassmannian n γ) : Set _)) *
      H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.mkOfPoint L₂.1 (eO x).1 : AffineGrassmannian n (n - q + γ)) :
          Set _))
  have hΨ : Measurable Ψ :=
    (hf_I.comp ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp
      ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
        (((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).comp
          (continuous_const.prodMk (continuous_subtype_val.comp eO.continuous))).measurable.prodMk
          measurable_const)))).mul
      (hH_I.comp ((AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable.comp
        ((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).comp
          (continuous_const.prodMk
            (continuous_subtype_val.comp eO.continuous))).measurable))
  have hm_x : Measurable fun x : L₂.1.toSubmoduleᗮ ↦
      f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear hγn
          (AffineGrassmannian.mkOfPoint L₂.1 x.1) L₁.1 : AffineGrassmannian n γ) : Set _)) *
        H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          ((AffineGrassmannian.mkOfPoint L₂.1 x.1 : AffineGrassmannian n (n - q + γ)) :
            Set _)) :=
    (hf_I.comp ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.comp
      ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
        (((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).comp
          (continuous_const.prodMk continuous_subtype_val)).measurable.prodMk
          measurable_const)))).mul
      (hH_I.comp ((AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable.comp
        ((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).comp
          (continuous_const.prodMk continuous_subtype_val)).measurable))
  have hdet_eq : subspaceDet B₁' B₂ᗮ = subspaceDet L₁.1.toSubmodule L₂.1.toSubmodule := by
    rw [← subspaceDet_orthogonal B₁' B₂ᗮ, orthogonal_comap_inf_orthCompl L₁.2,
      Submodule.orthogonal_orthogonal B₂,
      ← subspaceDet_of_le (Submodule.orthogonal_le L₁.2) (Submodule.orthogonal_le L₂.2)
        (by rw [finrank_orth_eq, finrank_orth_eq, hfin_E₀, L₁.1.finrank_eq, L₂.1.finrank_eq]
            omega)]
    exact subspaceDet_orthogonal L₁.1.toSubmodule L₂.1.toSubmodule
  rw [← eO.measurePreserving.map_eq, lintegral_map hm_x eO.continuous.measurable,
    lintegral_projOrth_complementary (by omega : Module.finrank ℝ B₂ᗮ + Module.finrank ℝ B₁' =
      Module.finrank ℝ E₀) hdisj hΨ,
    hdet_eq]
  congr 1
  refine lintegral_congr fun t' ↦ ?_
  let x_vec : EuclideanSpace ℝ (Fin n) := (eO (projOrthMap B₂ᗮ B₁' t')).1
  have hx_eq : x_vec = L₂.1.toSubmoduleᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n)) := by
    have hx₀ : ((projOrthMap B₂ᗮ B₁' t' : B₂ᗮᗮ) : E₀) = B₂.starProjection (t' : E₀) := by
      rw [coe_projOrthMap_apply]
      exact congrArg (fun S : Submodule ℝ E₀ ↦ S.starProjection (t' : E₀))
        (Submodule.orthogonal_orthogonal B₂)
    have hmem : x_vec ∈ L₂.1.toSubmoduleᗮ := (eO (projOrthMap B₂ᗮ B₁' t')).2
    have hsub : (t' : EuclideanSpace ℝ (Fin n)) - x_vec ∈ L₂.1.toSubmodule := by
      have hsubE₀ : (t' : E₀) - ((projOrthMap B₂ᗮ B₁' t' : B₂ᗮᗮ) : E₀) ∈ B₂ᗮ := by
        rw [hx₀]; exact Submodule.sub_starProjection_mem_orthogonal (t' : E₀)
      exact coe_mem_of_mem_comap_orthCompl_orthogonal L₂.2 hsubE₀
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun v hv ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (by simpa using hsub) v hv).symm
  have hdist_L₂ : Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      ((AffineGrassmannian.mkOfPoint L₂.1 x_vec : AffineGrassmannian n (n - q + γ)) : Set _) =
      ‖L₂.1.toSubmoduleᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n))‖ := by
    rw [AffineGrassmannian.infDist_zero_eq_norm_orthBasepoint,
      AffineGrassmannian.orthBasepoint_mkOfPoint,
      Submodule.starProjection_eq_self_iff.mpr (eO _).2]
    exact congrArg norm hx_eq
  have hdist_inter : Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      ((AffineGrassmannian.interLinear hγn
        (AffineGrassmannian.mkOfPoint L₂.1 x_vec) L₁.1 : AffineGrassmannian n γ) : Set _) =
      ‖(t' : EuclideanSpace ℝ (Fin n))‖ := by
    have hsup' : (AffineGrassmannian.mkOfPoint L₂.1 x_vec).toAffineSubspace.direction ⊔
        L₁.1.toSubmodule = ⊤ := by
      rw [← AffineGrassmannian.toSubmodule_directionGrassmannian,
        AffineGrassmannian.directionGrassmannian_mkOfPoint, sup_comm]
      exact hsup
    have hcoe : ((AffineGrassmannian.interLinear hγn
        (AffineGrassmannian.mkOfPoint L₂.1 x_vec) L₁.1 : AffineGrassmannian n γ) :
        Set (EuclideanSpace ℝ (Fin n))) =
        ((AffineGrassmannian.mkOfPoint L₂.1 x_vec : AffineGrassmannian n (n - q + γ)) :
          Set (EuclideanSpace ℝ (Fin n))) ∩
        (L₁.1 : Set (EuclideanSpace ℝ (Fin n))) :=
      AffineGrassmannian.coe_interLinear_of_sup_eq_top hγn hsum hsup'
    have ht'_mem : (t' : EuclideanSpace ℝ (Fin n)) ∈
        ((AffineGrassmannian.interLinear hγn
          (AffineGrassmannian.mkOfPoint L₂.1 x_vec) L₁.1 : AffineGrassmannian n γ) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hcoe]
      refine ⟨?_, t'.2.1⟩
      change (t' : EuclideanSpace ℝ (Fin n)) ∈ AffineGrassmannian.mkOfPoint L₂.1 x_vec
      rw [AffineGrassmannian.mem_mkOfPoint_iff, hx_eq, Submodule.starProjection_orthogonal_val,
        sub_sub_cancel]
      exact Submodule.starProjection_apply_mem L₂.1.toSubmodule _
    refine le_antisymm ?_ ?_
    · exact (Metric.infDist_le_dist_of_mem ht'_mem).trans_eq (dist_zero_left _)
    · refine (Metric.le_infDist ⟨_, ht'_mem⟩).mpr fun z hz ↦ ?_
      rw [hcoe] at hz
      have hzL₁ : z - (t' : EuclideanSpace ℝ (Fin n)) ∈ L₁.1.toSubmodule :=
        L₁.1.toSubmodule.sub_mem hz.2 t'.2.1
      have hzL₂ : z - (t' : EuclideanSpace ℝ (Fin n)) ∈ L₂.1.toSubmodule := by
        have h1 := AffineGrassmannian.mem_mkOfPoint_iff.mp hz.1
        have h2 := AffineGrassmannian.mem_mkOfPoint_iff.mp (hcoe ▸ ht'_mem).1
        simpa using L₂.1.toSubmodule.sub_mem h1 h2
      have hzL₀ : z - (t' : EuclideanSpace ℝ (Fin n)) ∈ L₀.toSubmodule :=
        hL₁₂_inf ▸ ⟨hzL₁, hzL₂⟩
      have horth :
          ⟪(t' : EuclideanSpace ℝ (Fin n)), z - (t' : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal L₀.toSubmodule _).mp t'.1.2 _ hzL₀
      have hpyth : ‖z‖ ^ 2 = ‖(t' : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
          ‖z - (t' : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        have hsq := norm_add_sq_real (t' : EuclideanSpace ℝ (Fin n))
          (z - (t' : EuclideanSpace ℝ (Fin n)))
        rw [add_sub_cancel, horth, mul_zero, add_zero] at hsq
        exact hsq
      have hle : ‖(t' : EuclideanSpace ℝ (Fin n))‖ ≤ ‖z‖ := by
        nlinarith [norm_nonneg (t' : EuclideanSpace ℝ (Fin n)), norm_nonneg z,
          sq_nonneg ‖z - (t' : EuclideanSpace ℝ (Fin n))‖]
      simpa [dist_zero_left] using hle
  change f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      ((AffineGrassmannian.interLinear hγn
        (AffineGrassmannian.mkOfPoint L₂.1 x_vec) L₁.1 : AffineGrassmannian n γ) : Set _)) *
      H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.mkOfPoint L₂.1 x_vec : AffineGrassmannian n (n - q + γ)) :
          Set _)) = _
  rw [hdist_inter, hdist_L₂]

theorem lintegral_containingProbMeasure_embed {n γ k : ℕ} (L₀ : Grassmannian n γ)
    (hγk : γ ≤ k) (hk : k ≤ n) (e₀ : EuclideanSpace ℝ (Fin (n - γ)) ≃ₗᵢ[ℝ] L₀.toSubmoduleᗮ)
    {φ : Grassmannian.Containing L₀.toSubmodule k → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ L : Grassmannian.Containing L₀.toSubmodule k, φ L
        ∂Grassmannian.containingProbMeasure L₀.toSubmodule k
          (L₀.finrank_eq.trans_le hγk) hk) =
      ∫⁻ W : Grassmannian (n - γ) (k - γ),
        φ ⟨⟨L₀.toSubmodule ⊔ W.toSubmodule.map
            (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap), by
          have hinj : Function.Injective
              (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap) :=
            Subtype.val_injective.comp e₀.injective
          have hdisj : Disjoint L₀.toSubmodule (W.toSubmodule.map
              (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap)) := by
            rw [disjoint_iff, Submodule.eq_bot_iff]
            rintro x ⟨hx0, w, _, rfl⟩
            exact (Submodule.mem_bot ℝ).mp
              (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
          have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule
            (W.toSubmodule.map (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap))
          rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
            (Submodule.equivMapOfInjective _ hinj W.toSubmodule).finrank_eq.symm,
            W.finrank_eq] at hd
          omega⟩, le_sup_left⟩
        ∂Grassmannian.probMeasure (n - γ) (k - γ) (by omega) := by
  have hle : Module.finrank ℝ L₀.toSubmodule ≤ k := L₀.finrank_eq.trans_le hγk
  have hsub : k - Module.finrank ℝ L₀.toSubmodule ≤ n - γ := by rw [L₀.finrank_eq]; omega
  rw [Grassmannian.containingProbMeasure_eq_map_embedContaining e₀ hle hk hsub,
    lintegral_map hφ (Grassmannian.embedContaining e₀ hle).continuous.measurable]
  have hd12 : k - Module.finrank ℝ L₀.toSubmodule = k - γ := by rw [L₀.finrank_eq]
  have h_transport : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ n - γ) (hb : b ≤ n - γ)
      (g : Grassmannian (n - γ) b → ℝ≥0∞),
      (∫⁻ W : Grassmannian (n - γ) a, g ⟨W.toSubmodule, W.finrank_eq.trans hab⟩
        ∂Grassmannian.probMeasure (n - γ) a ha) =
      ∫⁻ W : Grassmannian (n - γ) b, g W ∂Grassmannian.probMeasure (n - γ) b hb := by
    rintro a _ rfl ha hb g; rfl
  let g : Grassmannian (n - γ) (k - γ) → ℝ≥0∞ := fun W ↦
    φ ⟨⟨L₀.toSubmodule ⊔ W.toSubmodule.map
        (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap), by
      have hinj : Function.Injective
          (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap) :=
        Subtype.val_injective.comp e₀.injective
      have hdisj : Disjoint L₀.toSubmodule (W.toSubmodule.map
          (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap)) := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨hx0, w, _, rfl⟩
        exact (Submodule.mem_bot ℝ).mp
          (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
      have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule
        (W.toSubmodule.map (L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap))
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
        (Submodule.equivMapOfInjective _ hinj W.toSubmodule).finrank_eq.symm,
        W.finrank_eq] at hd
      omega⟩, le_sup_left⟩
  rw [← h_transport (k - Module.finrank ℝ L₀.toSubmodule) (k - γ) hd12 hsub (by omega) g]
  refine lintegral_congr fun W ↦ congrArg φ (Subtype.ext (Grassmannian.ext ?_))
  exact Grassmannian.toSubmodule_embedContaining e₀ hle W

end Helpers

/-! ### 3. Main Theorem 4.1 (`\label{ThmGeneral}`) — `ℝ≥0∞` Formulation -/

section MainTheoremLintegral

theorem lintegral_grassmannian_sphere_kernel {m s p γ : ℕ}
    (hm : 2 ≤ m) (hs : 1 ≤ s) (hp : 1 ≤ p) (hsp : s + p = m)
    {H_I : ℝ → ℝ≥0∞} (hH_I : Measurable H_I) (r : ℝ)
    (W₂ : Grassmannian m p) :
    (∫⁻ W₁ : Grassmannian m s,
        ∫⁻ u in Metric.sphere (0 : W₁.toSubmodule) 1,
          H_I (r * subspaceDet (ℝ ∙ u.1) W₂.toSubmodule) *
            ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1))
        ∂μHE[s - 1]
        ∂Grassmannian.probMeasure m s (by omega)) =
      ENNReal.ofReal (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
          (sphereArea s / sphereArea m) * (sphereArea s * sphereArea p)) *
        ∫⁻ z in Set.Ioo (0 : ℝ) 1,
          H_I (r * z) *
            ENNReal.ofReal (z ^ (s + γ) * (1 - z ^ 2) ^ (((p : ℕ) : ℝ) / 2 - 1)) := by
  let ψ : EuclideanSpace ℝ (Fin m) × Grassmannian m s → ℝ≥0∞ := fun q ↦
    H_I (r * subspaceDet (ℝ ∙ q.1) W₂.toSubmodule) *
      ENNReal.ofReal (subspaceDet q.2.toSubmodule W₂.toSubmodule ^ (γ + 1))
  have hψ : Measurable ψ :=
    (hH_I.comp (measurable_const.mul
      ((measurable_subspaceDet_span_singleton (by omega : p < m)).comp
        (measurable_const.prodMk measurable_fst)))).mul
      (((measurable_subspaceDet_grassmannian m s p).comp
        (measurable_snd.prodMk measurable_const)).pow_const _).ennreal_ofReal
  rw [Grassmannian.lintegral_sphere_grassmannian_incidence hs (by omega : s ≤ m) hψ]
  have h_inner_u : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      (∫⁻ W₁ : Grassmannian.Containing (ℝ ∙ u) s, ψ (u, W₁.1)
          ∂Grassmannian.containingProbMeasure (ℝ ∙ u) s
            (le_trans (by simpa using finrank_span_le_card ({u} : Set _)) hs) (by omega)) =
        ENNReal.ofReal (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ)) *
          (H_I (r * ‖W₂.toSubmoduleᗮ.starProjection u‖) *
            ENNReal.ofReal (‖W₂.toSubmoduleᗮ.starProjection u‖ ^ (γ + 1))) := by
    intro u hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hSq : Module.finrank ℝ (ℝ ∙ u) ≤ s :=
      le_trans (by simpa using finrank_span_le_card ({u} : Set _)) hs
    have hm_W₁ : Measurable fun W₁ : Grassmannian.Containing (ℝ ∙ u) s ↦
        ENNReal.ofReal (subspaceDet W₁.1.toSubmodule W₂.toSubmodule ^ (γ + 1)) :=
      (((measurable_subspaceDet_grassmannian m s p).comp
        (measurable_subtype_coe.prodMk measurable_const)).pow_const _).ennreal_ofReal
    dsimp only [ψ]
    rw [lintegral_const_mul _ hm_W₁]
    have hint_W₁ : Integrable
        (fun W₁ : Grassmannian.Containing (ℝ ∙ u) s ↦
          subspaceDet W₁.1.toSubmodule W₂.toSubmodule ^ ((γ + 1 : ℕ) : ℝ))
        (Grassmannian.containingProbMeasure (ℝ ∙ u) s hSq (by omega)) := by
      refine Integrable.of_bound
        (((measurable_subspaceDet_grassmannian m s p).comp
          (measurable_subtype_coe.prodMk measurable_const)).pow_const _).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun W₁ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (subspaceDet_nonneg _ _) _)]
      exact Real.rpow_le_one (subspaceDet_nonneg _ _) (subspaceDet_le_one _ _) (by positivity)
    have hnn_W₁ : 0 ≤ᵐ[Grassmannian.containingProbMeasure (ℝ ∙ u) s hSq (by omega)]
        fun W₁ : Grassmannian.Containing (ℝ ∙ u) s ↦
          subspaceDet W₁.1.toSubmodule W₂.toSubmodule ^ ((γ + 1 : ℕ) : ℝ) :=
      Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (subspaceDet_nonneg _ _) _
    have h_eval := lemma_integral_subspaceDet hm (by positivity : (0 : ℝ) ≤ ((γ + 1 : ℕ) : ℝ))
      hp hs (by omega : p + s ≤ m) hu W₂
    have h_ofReal :
        (∫⁻ W₁ : Grassmannian.Containing (ℝ ∙ u) s,
          ENNReal.ofReal (subspaceDet W₁.1.toSubmodule W₂.toSubmodule ^ (γ + 1))
          ∂Grassmannian.containingProbMeasure (ℝ ∙ u) s hSq (by omega)) =
        ENNReal.ofReal (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
          subspaceDet (ℝ ∙ u) W₂.toSubmodule ^ (γ + 1)) := by
      simp_rw [← Real.rpow_natCast]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_W₁ hnn_W₁, h_eval]
    have hW₂_dim : Module.finrank ℝ W₂.toSubmodule <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      rw [W₂.finrank_eq, finrank_euclideanSpace_fin]; omega
    rw [h_ofReal, subspaceDet_span_singleton hu hW₂_dim,
      ENNReal.ofReal_mul (ratajAxisConst_nonneg hs (by omega) (by positivity)),
      mul_left_comm, ← mul_assoc]
  rw [setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet h_inner_u]
  let g_sp : ℝ → ℝ≥0∞ := fun z ↦ H_I (r * z) * ENNReal.ofReal (z ^ (γ + 1))
  have hg_sp : Measurable g_sp :=
    (hH_I.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const _).ennreal_ofReal
  have hm_sp : Measurable fun u : EuclideanSpace ℝ (Fin m) ↦
      g_sp ‖W₂.toSubmoduleᗮ.starProjection u‖ :=
    hg_sp.comp (continuous_norm.comp W₂.toSubmoduleᗮ.starProjection.continuous).measurable
  have hfin_W₂O : Module.finrank ℝ W₂.toSubmoduleᗮ = s := by
    rw [finrank_orth_eq, W₂.finrank_eq]; omega
  rw [lintegral_const_mul _ hm_sp,
    setLIntegral_sphere_norm_starProjection hm hs (by omega : s < m) hfin_W₂O hg_sp]
  have h_z_eq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      g_sp z * ENNReal.ofReal (z ^ (s - 1) * (1 - z ^ 2) ^ (((m - s : ℕ) : ℝ) / 2 - 1)) =
        H_I (r * z) * ENNReal.ofReal (z ^ (s + γ) * (1 - z ^ 2) ^ (((p : ℕ) : ℝ) / 2 - 1)) := by
    intro z hz
    have hz_pos : 0 < z := hz.1
    have hpow_z : z ^ (γ + 1) * z ^ (s - 1) = z ^ (s + γ) := by
      rw [← pow_add]; congr 1; omega
    have hms : m - s = p := by omega
    dsimp only [g_sp]
    rw [hms, mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hz_pos.le _),
      ← mul_assoc (z ^ (γ + 1)), hpow_z]
  rw [setLIntegral_congr_fun measurableSet_Ioo h_z_eq, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (sphereArea_nonneg s) (sphereArea_nonneg m)),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (sphereArea_nonneg s) (sphereArea_nonneg m))
      (ratajAxisConst_nonneg hs (by omega) (by positivity)))]
  congr 2
  rw [show m - s = p by omega]
  ring

theorem measurable_jhWeightENNReal (n q : ℕ) {H_I : ℝ → ℝ≥0∞} (hH_I : Measurable H_I) :
    Measurable (jhWeightENNReal n q H_I) := by
  simp only [jhWeightENNReal_def]
  have hm : Measurable fun p : ℝ × ℝ ↦
      H_I (p.1 * p.2) * ENNReal.ofReal (p.2 ^ q * (1 - p.2 ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) :=
    (hH_I.comp (measurable_fst.mul measurable_snd)).mul
      ((measurable_snd.pow_const q).mul
        ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _)).ennreal_ofReal
  exact hm.lintegral_prod_right'


end MainTheoremLintegral

end Papers.arxiv_2404_14253
end
end
