module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.BoxReproduction
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2401_07562.ObjectivePriorSpace

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial Reproduction on Boxes and Higher-Order Convergence Guarantees

Formalizes hypercube polynomial reproduction and the finite-smoothness and infinite-smoothness
(spectral) higher-order convergence guarantees for Gauss–Richardson Extrapolation (GRE) from
Section 2.4 and Appendices B.3–B.5 of Oates, Karvonen,
Teckentrup, Strocchi, and Niederer, *Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`),
under standard Lean axioms.

## Source correspondence & main declarations

* **Appendix B.3 (Lemma 14 & Propositions 15–17)**:
  `boxSubcubePolyNormBound`, `polySamplingLinearMap`, `injective_polySamplingLinearMap`,
  `polySamplingLinearMap_norming_and_inv_bound`, `exists_globalBoxPolyReproWeights`,
  `exists_localBoxPolyReproWeights`.
* **Section 2.4 & Appendices B.4–B.5 (Theorem 2 & Theorem 4)**:
  `unitBox`, `scaledBox`, `unitBoxZero`, `scaledUnitBoxDesign`, `greOrderConst`,
  `sqrt_greUnitPosteriorCov_scaled_le_order`, `gre_convergence_order`, `finiteSmoothnessConst`,
  `greWorstCaseError_finiteSmoothness_le`, `gre_higherOrder_convergence_finiteSmoothness`,
  `spectralDerivBound`, `spectralConvergenceConst`, `gre_higherOrder_convergence_spectral`, and
  witness `exists_gre_higherOrder_convergence_witness`.
-/
public section
open Set Filter Function Matrix
open scoped Matrix Real Topology BigOperators ContDiff

namespace Papers.arxiv_2401_07562
private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Technical Results on Polynomial Reproduction on Hypercubes (Appendix B.3) -/
section BoxPolynomialReproduction
variable {d ℓ : ℕ} {ι : Type*}
/-- **Subcube polynomial norming bound on axis-aligned boxes**: when $q \ge \gamma_d (\ell + 1)$
and $X \subseteq Q(a, \lambda)$ meets every uniform subcube, $\|p\|_{L^\infty(Q(a, \lambda))} \le
\exp(2 d \gamma_d (\ell + 1)) \|p\|_{L^\infty(X)}$ for all $p \in \pi_\ell(\mathbb{R}^d)$. -/
theorem boxSubcubePolyNormBound {q : ℕ} [NeZero d] (hq : RadialBasis.madychGamma d * (ℓ + 1) ≤ q)
    (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_sub : X ⊆ Metric.euclideanBox a lam)
    (hX_subcube : ∀ k : Fin d → Fin q, (X ∩ Metric.euclideanSubcube a lam q k).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace d ℓ) :
    Shepard.supNormOn (Metric.euclideanBox a lam) p ≤
      Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) *
        Shepard.supNormOn X p :=
  RadialBasis.madych_nelson_box_poly_bound hq a hlam hX_sub hX_subcube hp
/-- Nodal polynomial sampling operator $T_{X_n} : \pi_\ell(\mathbb{R}^d) \to \mathbb{R}^\iota$. -/
def polySamplingLinearMap (x : ι → EuclideanSpace ℝ (Fin d)) :
    RadialBasis.euclideanPolySubspace d ℓ →ₗ[ℝ] (ι → ℝ) :=
  { toFun p i := p.1 (x i), map_add' _ _ := rfl, map_smul' _ _ := rfl }
/-- Definitional expansion of `polySamplingLinearMap`. -/
lemma polySamplingLinearMap_def (x : ι → EuclideanSpace ℝ (Fin d))
    (p : RadialBasis.euclideanPolySubspace d ℓ) :
    polySamplingLinearMap x p = fun i ↦ p.1 (x i) := by rfl
/-- Nodal evaluation of `polySamplingLinearMap`. -/
@[simp, grind =] lemma polySamplingLinearMap_apply (x : ι → EuclideanSpace ℝ (Fin d))
    (p : RadialBasis.euclideanPolySubspace d ℓ) (i : ι) :
    polySamplingLinearMap x p i = p.1 (x i) := by rfl
/-- Injectivity of `polySamplingLinearMap` when the box fill distance satisfies
$\rho_{X, Q(a, \lambda)} \le \lambda / (\gamma_d (\ell + 1))$. -/
theorem injective_polySamplingLinearMap [NeZero d] (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) [Finite ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) :
    Function.Injective (polySamplingLinearMap (ℓ := ℓ) x) := fun p₁ p₂ hp ↦
  Subtype.ext <| RadialBasis.eq_of_eqOn_range_of_boxFillDistance_le a hlam x hX_sub hrho p₁.2 p₂.2
    fun i ↦ congrFun hp i
/-- **Injectivity and $\ell^\infty$ / $\ell^2$ inverse norm bounds for the nodal polynomial
sampling operator** under $\rho_{X, Q(a, \lambda)} \le \lambda / (\gamma_d (\ell + 1))$. -/
theorem polySamplingLinearMap_norming_and_inv_bound [NeZero d] (a : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) :
    Function.Injective (polySamplingLinearMap (ℓ := ℓ) x) ∧
      (∀ p : RadialBasis.euclideanPolySubspace d ℓ,
        Shepard.supNormOn (Metric.euclideanBox a lam) p.1 ≤
          Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) *
            ‖polySamplingLinearMap x p‖) ∧
      (∀ p : RadialBasis.euclideanPolySubspace d ℓ,
        Shepard.supNormOn (Metric.euclideanBox a lam) p.1 ≤
          Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) *
            ‖WithLp.toLp 2 (polySamplingLinearMap x p)‖) := by
  have hnorm := RadialBasis.isNormingOn_euclideanPolySubspace_of_boxFillDistance_le a hlam x
    hX_sub hrho
  have hlinf (p : RadialBasis.euclideanPolySubspace d ℓ) :
      Shepard.supNormOn (Metric.euclideanBox a lam) p.1 ≤
        Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) *
          ‖polySamplingLinearMap x p‖ :=
    ((hnorm.2 p.1 p.2).2).trans <| mul_le_mul_of_nonneg_left (csSup_le (Set.range_nonempty _) <| by
      rintro _ ⟨i, rfl⟩
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (polySamplingLinearMap x p) i) hnorm.1.le
  refine ⟨injective_polySamplingLinearMap a hlam x hX_sub hrho, hlinf, fun p ↦ (hlinf p).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    PiLp.norm_apply_le (WithLp.toLp 2 (polySamplingLinearMap x p)) i) (Real.exp_nonneg _)
/-- **Global polynomial reproduction on an axis-aligned box** with $\ell^1$-bounded weights under
$\rho_{X, Q(a, \lambda)} \le \lambda / (\gamma_d (\ell + 1))$. -/
theorem exists_globalBoxPolyReproWeights [NeZero d] (a : EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hlam : 0 < lam) [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hX_sub : Set.range x ⊆ Metric.euclideanBox a lam)
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) ≤
      lam / ((RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.euclideanBox a lam) :
    ∃ u : ι → ℝ, (∀ p ∈ RadialBasis.euclideanPolySubspace d ℓ, ∑ i, u i * p (x i) = p z) ∧
      ∑ i, |u i| ≤ Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) :=
  RadialBasis.exists_globalBoxPolyReproduction_of_boxFillDistance_le a hlam x hX_sub hrho hz
/-- **Local polynomial reproduction on $[0, \gamma]^d$** with $\ell^1$-bounded weights supported
within coordinate distance $\lambda$ of $z$. -/
theorem exists_localBoxPolyReproWeights [NeZero d] {lam gam : ℝ} (hlam : 0 < lam) (hlg : lam ≤ gam)
    [Fintype ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (hrho : Metric.boxFillDistance (Set.range x) (Metric.euclideanBox 0 gam) ≤
      lam / ((RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.euclideanBox 0 gam) :
    ∃ u : ι → ℝ, (∀ p ∈ RadialBasis.euclideanPolySubspace d ℓ, ∑ i, u i * p (x i) = p z) ∧
      (∑ i, |u i| ≤ Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1))) ∧
      (∀ i : ι, (∃ k : Fin d, lam < |z k - x i k|) → u i = 0) := by
  obtain ⟨_, u, -, -, hu_repro, hu_l1, hu_supp⟩ :=
    RadialBasis.exists_localBoxPolyReproduction_of_boxFillDistance_le 0 hlam hlg x hrho hz
  refine ⟨u, hu_repro, hu_l1, fun i ⟨k, hk⟩ ↦ ?_⟩
  by_contra hui; rw [abs_sub_comm] at hk; linarith [(hu_supp i hui).2.1 k]
end BoxPolynomialReproduction
/-! ### 2. Box Fill-Distance Positivity and General Order-$m$ Extrapolation Engine -/
section OrderMConvergenceEngine
/-- The unit hypercube domain $\mathcal{X} = [\mathbf{0}, \mathbf{1}] \subset \mathbb{R}^d$. -/
abbrev unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.euclideanBox 0 1
/-- The scaled hypercube domain $\mathcal{X}_h = [\mathbf{0}, h \mathbf{1}]$. -/
abbrev scaledBox (d : ℕ) (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.euclideanBox 0 h
/-- Coordinate characterization of membership in `unitBox d`. -/
@[grind =] lemma mem_unitBox_iff {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ unitBox d ↔ ∀ k : Fin d, 0 ≤ z k ∧ z k ≤ 1 := by simp [unitBox]
/-- Coordinate characterization of membership in `scaledBox d h`. -/
@[grind =] lemma mem_scaledBox_iff {d : ℕ} {h : ℝ} {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ scaledBox d h ↔ ∀ k : Fin d, 0 ≤ z k ∧ z k ≤ h := by simp [scaledBox]
/-- The continuum-limit point $\mathbf{0} \in \mathcal{X} = [\mathbf{0}, \mathbf{1}]$. -/
def unitBoxZero (d : ℕ) : ↥(unitBox d) := ⟨0, Metric.self_mem_euclideanBox 0 zero_le_one⟩
/-- Underlying vector of `unitBoxZero d`. -/
@[simp, grind =] lemma coe_unitBoxZero (d : ℕ) :
    (unitBoxZero d : EuclideanSpace ℝ (Fin d)) = 0 := by rfl
/-- Scaled design $X_n^h = \{h \mathbf{x}_i\} \subseteq \mathcal{X}$ for $h \in (0, 1]$. -/
def scaledUnitBoxDesign {d : ℕ} {ι : Type*} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : Set.range x ⊆ unitBox d) {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) (i : ι) : ↥(unitBox d) :=
  ⟨h • x i, mem_unitBox_iff.mpr fun k ↦ ⟨mul_nonneg hh.1.le (mem_unitBox_iff.mp (hx ⟨i, rfl⟩) k).1,
    (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp (hx ⟨i, rfl⟩) k).2 hh.1.le).trans
      (by linarith [hh.2])⟩⟩
/-- Underlying vector of `scaledUnitBoxDesign hx hh i`. -/
@[simp, grind =] lemma coe_scaledUnitBoxDesign {d : ℕ} {ι : Type*}
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Set.range x ⊆ unitBox d) {h : ℝ}
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (i : ι) :
    (scaledUnitBoxDesign hx hh i : EuclideanSpace ℝ (Fin d)) = h • x i := by rfl
private lemma scaledBox_subset_unitBox {d : ℕ} {h : ℝ} (hh : h ≤ 1) :
    scaledBox d h ⊆ unitBox d := fun _ hz ↦ mem_unitBox_iff.mpr fun k ↦
  ⟨(mem_scaledBox_iff.mp hz k).1, (mem_scaledBox_iff.mp hz k).2.trans hh⟩
private lemma image_smul_unitBox {d : ℕ} {h : ℝ} (hh : 0 < h) :
    (fun z : Vec d ↦ h • z) '' unitBox d = scaledBox d h := by
  ext z; refine ⟨fun ⟨y, hy, hz⟩ ↦ hz ▸ mem_scaledBox_iff.mpr fun k ↦
    ⟨mul_nonneg hh.le (mem_unitBox_iff.mp hy k).1,
      (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp hy k).2 hh.le).trans_eq (mul_one h)⟩,
    fun hz ↦ ⟨h⁻¹ • z, mem_unitBox_iff.mpr fun k ↦ ?_, smul_inv_smul₀ hh.ne' z⟩⟩
  obtain ⟨h0, h1⟩ := mem_scaledBox_iff.mp hz k; change 0 ≤ h⁻¹ * z k ∧ h⁻¹ * z k ≤ 1
  exact ⟨mul_nonneg (inv_nonneg.mpr hh.le) h0, (inv_mul_le_iff₀ hh).mpr (by linarith)⟩
private lemma boxFillDistance_pos_of_finite {d : ℕ} [NeZero d] (a : Vec d) {lam : ℝ}
    (hlam : 0 < lam) {ι : Type*} [Finite ι] (x : ι → Vec d) :
    0 < Metric.boxFillDistance (Set.range x) (Metric.euclideanBox a lam) := by
  cases nonempty_fintype ι; by_contra hle; push Not at hle; let q : ℕ := 2 * (Fintype.card ι + 1)
  have hδ : 0 < lam / (q : ℝ) := div_pos hlam (by positivity)
  have hlt_sub {t₁ t₂ : Fin (Fintype.card ι + 1)} {y : Vec d} (hlt : t₁.1 < t₂.1)
      (h₁ : y ∈ Metric.euclideanSubcube a lam q (fun _ ↦ ⟨2 * t₁.1, by omega⟩))
      (h₂ : y ∈ Metric.euclideanSubcube a lam q (fun _ ↦ ⟨2 * t₂.1, by omega⟩)) : False := by
    have h₁0 := Metric.mem_euclideanSubcube_iff.mp h₁ 0; dsimp at h₁0
    have h₂0 := Metric.mem_euclideanSubcube_iff.mp h₂ 0; dsimp at h₂0
    have hs : (t₁.1 : ℝ) + 1 ≤ (t₂.1 : ℝ) := by exact_mod_cast hlt
    linarith [h₁0.2, h₂0.1, mul_lt_mul_of_pos_right
      (by push_cast; linarith : (((2 * t₁.1 : ℕ) : ℝ) + 1) < ((2 * t₂.1 : ℕ) : ℝ)) hδ]
  choose _ hg using fun t : Fin (Fintype.card ι + 1) ↦
    Metric.nonempty_inter_euclideanSubcube_range_of_boxFillDistance_le (a := a) hlam
      (by omega : 2 ≤ q) x (hle.trans hδ.le) (fun _ ↦ ⟨2 * t.1, by omega⟩)
  choose idx hidx using fun t ↦ (hg t).1
  have hinj : Function.Injective idx := fun t₁ t₂ heq ↦ by
    rcases lt_trichotomy t₁.1 t₂.1 with h | h | h
    · exact False.elim (hlt_sub h ((hidx t₁).symm ▸ (hg t₁).2) (heq ▸ (hidx t₂).symm ▸ (hg t₂).2))
    · exact Fin.ext h
    · exact False.elim (hlt_sub h ((hidx t₂).symm ▸ (hg t₂).2)
        (heq.symm ▸ (hidx t₁).symm ▸ (hg t₁).2))
  have hcard := Fintype.card_le_of_injective idx hinj; rw [Fintype.card_fin] at hcard; omega
private lemma one_le_deg_of_posDef_scaledErrorGram {d r : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {b : Vec d → ℝ} (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    {ke : Vec d → Vec d → ℝ} {z : ι → Vec d} (hKb : (scaledErrorGram b ke z).PosDef) : 1 ≤ r := by
  classical
  cases nonempty_fintype ι; rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; let e : ι → ℝ := Pi.single i₀ 1
    have hconst (p : Vec d → ℝ) (hp : p ∈ RadialBasis.euclideanPolySubspace d 0) :
        p (z i₀) = p 0 := by
      rw [RadialBasis.euclideanPolySubspace_def] at hp
      induction hp using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨α, rfl⟩ := hu
        have h0 : α.1 = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.2)
        simp [h0]
      | zero => rfl | add _ _ _ _ hu hv => simp [hu, hv] | smul _ _ _ hu => simp [hu]
    have he_ne : e ≠ 0 := fun h0 ↦ by have h := congrFun h0 i₀; simp [e] at h
    have hpos := hKb.dotProduct_mulVec_pos he_ne; rw [star_trivial] at hpos
    have hzero : dotProduct e (scaledErrorGram b ke z *ᵥ e) = 0 := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, scaledErrorKernel_def, hconst b hb, hb₀]
    linarith
  · exact hr
private lemma sqrt_pow_eq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Real.sqrt (a ^ m) = a ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_one_div]
/-- Explicit constant $C_{d, r, m, M}$ governing order-$m$ local box polynomial reproduction. -/
noncomputable def greOrderConst (d r m : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt M * (d : ℝ) ^ ((m : ℝ) / 2) *
    Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)) *
    ((RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)) ^ ((m : ℝ) / 2) / Real.sqrt m.factorial
/-- Definitional expansion of `greOrderConst`. -/
lemma greOrderConst_def (d r m : ℕ) (M : ℝ) :
    greOrderConst d r m M = Real.sqrt M * (d : ℝ) ^ ((m : ℝ) / 2) *
      Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)) *
      ((RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)) ^ ((m : ℝ) / 2) /
      Real.sqrt m.factorial := by rfl
/-- `greOrderConst d r m M` is always nonnegative. -/
theorem greOrderConst_nonneg (d r m : ℕ) (M : ℝ) : 0 ≤ greOrderConst d r m M :=
  have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) ((m : ℝ) / 2)
  have := Real.rpow_nonneg (by positivity : 0 ≤ (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ))
    ((m : ℝ) / 2)
  by rw [greOrderConst_def]; positivity
section
variable {d r m : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {x : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}
  {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- **Order-$m$ worst-case variance bound on scaled hypercubes**. -/
theorem sqrt_greUnitPosteriorCov_scaled_le_order (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hke_sec : ∀ z ∈ unitBox d, ContDiffOn ℝ m (ke z) (unitBox d)) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hke_bdd : ∀ z ∈ unitBox d, ∀ w ∈ unitBox d,
      ∀ β : RadialBasis.MultiIndex d m, |RadialBasis.multiDerivWithin (unitBox d) β (ke z) w| ≤ M)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ))) :
    √(greUnitPosteriorCov b ke (fun i ↦ h • x i) 0 0) ≤
      greOrderConst d r m M * (Metric.boxFillDistance (Set.range x) (unitBox d)) ^ ((m : ℝ) / 2) *
        h ^ ((m : ℝ) / 2) * Shepard.supNormOn (scaledBox d h) b := by
  have hr_pos : 1 ≤ r := one_le_deg_of_posDef_scaledErrorGram hb hb₀ hKb
  set ℓ : ℕ := r + m - 1; set ρ : ℝ := Metric.boxFillDistance (Set.range x) (unitBox d)
  have hℓ_cast : (ℓ : ℝ) + 1 = ((r + m : ℕ) : ℝ) := by exact_mod_cast (by omega : ℓ + 1 = r + m)
  have hρ_pos : 0 < ρ := boxFillDistance_pos_of_finite 0 zero_lt_one x
  have hγ_pos : 0 < (RadialBasis.madychGamma d : ℝ) :=
    Nat.cast_pos.mpr (RadialBasis.madychGamma_pos d)
  have hK_pos : 0 < (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ) :=
    mul_pos hγ_pos (by exact_mod_cast (by omega : 0 < r + m))
  set lam : ℝ := (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ) * h * ρ
  have hlam_pos : 0 < lam := mul_pos (mul_pos hK_pos hh.1) hρ_pos
  have hlam_le_h : lam ≤ h := (by dsimp [lam]; ring : lam = _ * h).trans_le
    ((mul_le_mul_of_nonneg_right ((le_div_iff₀' hK_pos).mp hrho) hh.1.le).trans_eq (one_mul h))
  let xh : ι → Vec d := fun i ↦ h • x i
  have hrho_xh : Metric.boxFillDistance (Set.range xh) (scaledBox d h) ≤
      lam / ((RadialBasis.madychGamma d : ℝ) * ((ℓ : ℝ) + 1)) := by
    rw [show Set.range xh = (fun z ↦ h • z) '' Set.range x from Set.range_comp (fun z ↦ h • z) x,
      ← image_smul_unitBox hh.1, Metric.boxFillDistance_smul hh.1, hℓ_cast]
    dsimp [lam, ρ]; exact le_of_eq (by field_simp [hK_pos.ne', hγ_pos.ne'])
  obtain ⟨a_z, u, -, hbox_sub, hu_repro, hu_l1, hu_supp⟩ :=
    RadialBasis.exists_localBoxPolyReproduction_of_boxFillDistance_le 0 hlam_pos hlam_le_h xh
      hrho_xh (Metric.self_mem_euclideanBox 0 hh.1.le)
  have hu_ones : dotProduct (fun _ ↦ 1) u = 1 := by
    simpa [dotProduct] using
      hu_repro (fun _ ↦ 1) (RadialBasis.const_mem_euclideanPolySubspace d ℓ 1)
  set Bb : ℝ := Shepard.supNormOn (scaledBox d h) b
  have hBb_nn : 0 ≤ Bb := Shepard.supNormOn_nonneg (scaledBox d h) b
  have hb_act (j : ι) (huj : u j ≠ 0) : |b (xh j)| ≤ Bb := Shepard.abs_le_supNormOn
    (((Metric.isCompact_euclideanBox (0 : Vec d) h).image
      (RadialBasis.continuous_of_mem_euclideanPolySubspace hb).abs).bddAbove)
    (hbox_sub (hu_supp j huj).1)
  set R : ℝ := ((d : ℝ) ^ m / (m.factorial : ℝ)) * lam ^ m * M
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hlam_pos.le m)) hM_nonneg
  have hinner (i : ι) (hui : u i ≠ 0) :
      |∑ j : ι, u j * (b (xh j) * ke (xh i) (xh j))| ≤ (∑ j : ι, |u j|) * (Bb * R) := by
    have hxi_az := (hu_supp i hui).1; have hxi_u := scaledBox_subset_unitBox hh.2 (hbox_sub hxi_az)
    let Ti : Vec d → ℝ :=
      if m = 0 then 0 else RadialBasis.taylorPolyWithin (m - 1) (unitBox d) (xh i) (ke (xh i))
    have hrepro0 : ∑ j : ι, u j * (b (xh j) * Ti (xh j)) = 0 := by
      refine (hu_repro (b * Ti) ?_).trans (by simp [hb₀])
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [Ti]
      · simp only [Ti, hm_pos.ne', ↓reduceIte]; rw [show ℓ = r + (m - 1) by omega]
        exact RadialBasis.mul_mem_euclideanPolySubspace hb
          (RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace (m - 1) (unitBox d) (xh i) _)
    rw [show (∑ j : ι, u j * (b (xh j) * ke (xh i) (xh j))) =
        ∑ j : ι, u j * (b (xh j) * (ke (xh i) (xh j) - Ti (xh j))) by
      rw [← sub_zero (∑ j : ι, u j * (b (xh j) * ke (xh i) (xh j))), ← hrepro0,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.sum_mul ..).symm)
    by_cases huj : u j = 0
    · simp [huj]
    · have hxj_az := (hu_supp j huj).1
      have hxj_u := scaledBox_subset_unitBox hh.2 (hbox_sub hxj_az)
      have hrem_le : |ke (xh i) (xh j) - Ti (xh j)| ≤ R := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp only [Ti, ↓reduceIte, Pi.zero_apply, sub_zero]; rw [show R = M by simp [R]]
          simpa [RadialBasis.multiDerivWithin_def] using hke_bdd (xh i) hxi_u (xh j) hxj_u
            ⟨0, by simp⟩
        · simp only [Ti, hm_pos.ne', ↓reduceIte]
          have htay := RadialBasis.abs_sub_taylorPolyWithin_le hm_pos
            (Metric.convex_euclideanBox 0 1) (Metric.nonempty_interior_euclideanBox 0 zero_lt_one)
            (hke_sec (xh i) hxi_u) hxi_u hxj_u hM_nonneg fun β t ht ↦ by
              rw [show xh i + t • (xh j - xh i) = (1 - t) • xh i + t • xh j by
                rw [sub_smul, one_smul, smul_sub]; abel]
              exact hke_bdd (xh i) hxi_u _ (Metric.convex_euclideanBox 0 1 hxi_u hxj_u
                (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)) β
          have hsqd : (Real.sqrt d) ^ m * (Real.sqrt d) ^ m = (d : ℝ) ^ m := by
            rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg d)]
          exact htay.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (Metric.norm_sub_le_of_mem_euclideanBox hxj_az hxi_az)
              m) (by positivity)) hM_nonneg).trans_eq <| by
                dsimp [R]; rw [mul_pow]; linear_combination (lam ^ m * M / (m.factorial : ℝ)) * hsqd
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hb_act j huj) hrem_le (abs_nonneg _) hBb_nn) (abs_nonneg _)
  set E_exp : ℝ := Real.exp (2 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ))
  have hu_l1' : ∑ i : ι, |u i| ≤ E_exp := by simpa [E_exp, hℓ_cast] using hu_l1
  have hQ_le : dotProduct u (scaledErrorGram b ke xh *ᵥ u) ≤ (E_exp * Bb) ^ 2 * R := by
    calc dotProduct u (scaledErrorGram b ke xh *ᵥ u)
        = ∑ i : ι, u i * b (xh i) * ∑ j : ι, u j * (b (xh j) * ke (xh i) (xh j)) := by
          simp only [dotProduct, Matrix.mulVec, scaledErrorGram_apply, scaledErrorKernel_def,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : ι, |u i| * (Bb * ((∑ j : ι, |u j|) * (Bb * R))) :=
          (le_abs_self _).trans <| (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hui : u i = 0
              · simp [hui]
              · rw [abs_mul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hb_act i hui) (hinner i hui) (abs_nonneg _) hBb_nn) (abs_nonneg _)
      _ = (∑ i : ι, |u i|) ^ 2 * Bb ^ 2 * R := by rw [← Finset.sum_mul]; ring
      _ ≤ (E_exp * Bb) ^ 2 * R := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu_l1' 2)
              (sq_nonneg Bb)) hR_nn
  have hsqrt_R : Real.sqrt R = (d : ℝ) ^ ((m : ℝ) / 2) *
      ((RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)) ^ ((m : ℝ) / 2) *
      h ^ ((m : ℝ) / 2) * ρ ^ ((m : ℝ) / 2) * Real.sqrt M / Real.sqrt (m.factorial : ℝ) := by
    dsimp [R, lam]; rw [Real.sqrt_mul (mul_nonneg (by positivity) (pow_nonneg hlam_pos.le m)),
      Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity : 0 ≤ (d : ℝ) ^ m),
      sqrt_pow_eq_rpow_div_two (Nat.cast_nonneg d) m, sqrt_pow_eq_rpow_div_two hlam_pos.le m,
      Real.mul_rpow (mul_nonneg hK_pos.le hh.1.le) hρ_pos.le, Real.mul_rpow hK_pos.le hh.1.le]; ring
  calc √(greUnitPosteriorCov b ke xh 0 0)
      ≤ √((E_exp * Bb) ^ 2 * R) := Real.sqrt_le_sqrt <| by
        rw [greUnitPosteriorCov_zero_eq b ke xh hb₀, ← oedPrecisionObjective_def]
        exact (inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one hKb hu_ones).trans hQ_le
    _ = E_exp * Bb * Real.sqrt R := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) hBb_nn)]
    _ = greOrderConst d r m M * ρ ^ ((m : ℝ) / 2) * h ^ ((m : ℝ) / 2) * Bb := by
        rw [hsqrt_R, greOrderConst_def]; dsimp [E_exp]; ring
/-- **General order-$m$ deterministic GRE convergence bound on `unitBox d`**. -/
theorem gre_convergence_order (hx : Set.range x ⊆ unitBox d) (hh : h ∈ Set.Ioc (0 : ℝ) 1)
    (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hke_sec : ∀ z ∈ unitBox d, ContDiffOn ℝ m (ke z) (unitBox d)) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hke_bdd : ∀ z ∈ unitBox d, ∀ w ∈ unitBox d,
      ∀ β : RadialBasis.MultiIndex d m, |RadialBasis.multiDerivWithin (unitBox d) β (ke z) w| ≤ M)
    (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
    [RKHS ℝ Hb ↥(unitBox d) ℝ]
    (hker : ∀ u v : ↥(unitBox d), RKHS.kernel Hb u v 1 =
      scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) u v)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + m : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ} (hf : f ∈ naInformedSpace Hb) :
    |f (unitBoxZero d) -
        grePosteriorMean b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
      greOrderConst d r m M * (Metric.boxFillDistance (Set.range x) (unitBox d)) ^ ((m : ℝ) / 2) *
        naInformedSeminorm Hb (unitBoxZero d) f * h ^ ((m : ℝ) / 2) *
        Shepard.supNormOn (scaledBox d h) b := by
  have hbX₀ : (fun z : ↥(unitBox d) ↦ b z.1) (unitBoxZero d) = 0 := hb₀
  obtain ⟨g, hfg⟩ := (mem_naInformedSpace_iff_exists_centered hker hbX₀).mp hf
  have hsemi : naInformedSeminorm Hb (unitBoxZero d) f = ‖g‖ := naInformedSeminorm_eq_norm hfg
  have hKbSub : (scaledErrorGram (fun z : ↥(unitBox d) ↦ b z.1)
    (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) (scaledUnitBoxDesign hx hh)).PosDef := hKb
  have herr := abs_sub_grePosteriorMean_zero_le_cov Hb hker hKbSub hbX₀ (f (unitBoxZero d)) g hfg
  change |f (unitBoxZero d) - grePosteriorMean b ke (fun i ↦ h • x i)
      (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
    √(greUnitPosteriorCov b ke (fun i ↦ h • x i) 0 0) * ‖g‖ at herr
  rw [← hsemi] at herr
  exact herr.trans <| (mul_le_mul_of_nonneg_right (sqrt_greUnitPosteriorCov_scaled_le_order hh hb
    hb₀ hKb hke_sec hM_nonneg hke_bdd hrho) (hsemi ▸ norm_nonneg g)).trans_eq (by ring)
end
end OrderMConvergenceEngine

/-! ### 3. Higher-Order Convergence: Finite Smoothness (Theorem 2) -/
section FiniteSmoothnessConvergence
/-- Explicit design-, scale-, and target-independent constant $C_{r, s}$ for finite-smoothness
extrapolation error bounds. -/
noncomputable def finiteSmoothnessConst (d r s : ℕ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  greOrderConst d r (2 * s) (RadialBasis.secondArgDerivMax (2 * s) (unitBox d) (unitBox d) ke)
/-- Definitional expansion of `finiteSmoothnessConst`. -/
lemma finiteSmoothnessConst_def (d r s : ℕ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    finiteSmoothnessConst d r s ke = greOrderConst d r (2 * s)
      (RadialBasis.secondArgDerivMax (2 * s) (unitBox d) (unitBox d) ke) := by rfl
/-- `finiteSmoothnessConst d r s ke` is nonnegative. -/
theorem finiteSmoothnessConst_nonneg (d r s : ℕ)
    (ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ finiteSmoothnessConst d r s ke := greOrderConst_nonneg d r (2 * s) _
private lemma rpow_two_mul_div_two (a : ℝ) (s : ℕ) : a ^ (((2 * s : ℕ) : ℝ) / 2) = a ^ s := by
  rw [show ((2 * s : ℕ) : ℝ) / 2 = (s : ℝ) by push_cast; ring, Real.rpow_natCast]
private lemma contDiffOn_ke_secondArg {d m : ℕ} {ke : Vec d → Vec d → ℝ}
    (hke : ContDiffOn ℝ m (Function.uncurry ke) (unitBox d ×ˢ unitBox d)) {z : Vec d}
    (hz : z ∈ unitBox d) : ContDiffOn ℝ m (ke z) (unitBox d) :=
  hke.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hw ↦ ⟨hz, hw⟩
private lemma bdd_multiDerivWithin_of_contDiffOn_unitBox {d m : ℕ} {ke : Vec d → Vec d → ℝ}
    (hke : ContDiffOn ℝ m (Function.uncurry ke) (unitBox d ×ˢ unitBox d)) {z w : Vec d}
    (hz : z ∈ unitBox d) (hw : w ∈ unitBox d) (β : RadialBasis.MultiIndex d m) :
    |RadialBasis.multiDerivWithin (unitBox d) β (ke z) w| ≤
      RadialBasis.secondArgDerivMax m (unitBox d) (unitBox d) ke :=
  RadialBasis.abs_multiDerivWithin_le_secondArgDerivMax (fun γ ↦
    RadialBasis.bddAbove_multiDerivWithin_secondArg_of_subset (Metric.isCompact_euclideanBox 0 1)
      (Metric.convex_euclideanBox 0 1) (Metric.nonempty_interior_euclideanBox 0 zero_lt_one)
      Subset.rfl γ hke) β hz hw
section
variable {d r s : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {x : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}
  {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
  [RKHS ℝ Hb ↥(unitBox d) ℝ]
/-- **Worst-case extrapolation error bound under $C^{2s}$ kernel smoothness** on `unitBox d`. -/
theorem greWorstCaseError_finiteSmoothness_le (hx : Set.range x ⊆ unitBox d)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke_smooth : ContDiffOn ℝ ((2 * s : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hker : ∀ u v : ↥(unitBox d), RKHS.kernel Hb u v 1 =
      scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) u v)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * s : ℕ) : ℝ))) :
    greWorstCaseError Hb (unitBoxZero d) (scaledUnitBoxDesign hx hh)
      (greWeights (fun z : ↥(unitBox d) ↦ b z.1) (fun z w : ↥(unitBox d) ↦ ke z.1 w.1)
        (scaledUnitBoxDesign hx hh)) ≤
      finiteSmoothnessConst d r s ke * (Metric.boxFillDistance (Set.range x) (unitBox d)) ^ s *
        h ^ s * Shepard.supNormOn (scaledBox d h) b := by
  have hbX₀ : (fun z : ↥(unitBox d) ↦ b z.1) (unitBoxZero d) = 0 := hb₀
  have hKbSub : (scaledErrorGram (fun z : ↥(unitBox d) ↦ b z.1)
    (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) (scaledUnitBoxDesign hx hh)).PosDef := hKb
  rw [greWorstCaseError_eq_sqrt Hb hker hbX₀ _ (dotProduct_ones_greWeights hKbSub),
    ← greWorstCaseError_sq Hb hker hbX₀ _ (dotProduct_ones_greWeights hKbSub),
    (greWorstCaseError_greWeights_sq Hb hker hKbSub hbX₀).2]
  change √(greUnitPosteriorCov b ke (fun i ↦ h • x i) 0 0) ≤ _
  have hcov := sqrt_greUnitPosteriorCov_scaled_le_order hh hb hb₀ hKb
    (fun _ ↦ contDiffOn_ke_secondArg hke_smooth) (RadialBasis.secondArgDerivMax_nonneg ..)
    (fun _ hz _ hw ↦ bdd_multiDerivWithin_of_contDiffOn_unitBox hke_smooth hz hw) hrho
  rwa [rpow_two_mul_div_two _ s, rpow_two_mul_div_two _ s, ← finiteSmoothnessConst_def] at hcov
/-- **Higher-order Gauss–Richardson convergence under finite smoothness**: when $b \in
\pi_r(\mathbb{R}^d)$ with $b(\mathbf{0}) = 0$, $k_e \in C^{2s}(\mathcal{X} \times \mathcal{X})$, and
$\rho_{X_n, \mathcal{X}} \le 1 / (\gamma_d (r + 2s))$, the GRE point estimator achieves an extra
$O(h^s \rho_{X_n, \mathcal{X}}^s)$ convergence factor over $\|b\|_{L^\infty(\mathcal{X}_h)}$. -/
theorem gre_higherOrder_convergence_finiteSmoothness (hx : Set.range x ⊆ unitBox d)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke_smooth : ContDiffOn ℝ ((2 * s : ℕ) : WithTop ℕ∞)
      (Function.uncurry ke) (unitBox d ×ˢ unitBox d))
    (hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hker : ∀ u v : ↥(unitBox d), RKHS.kernel Hb u v 1 =
      scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) u v)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      1 / ((RadialBasis.madychGamma d : ℝ) * ((r + 2 * s : ℕ) : ℝ)))
    {f : ↥(unitBox d) → ℝ} (hf : f ∈ naInformedSpace Hb) :
    |f (unitBoxZero d) -
        grePosteriorMean b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
      finiteSmoothnessConst d r s ke * (Metric.boxFillDistance (Set.range x) (unitBox d)) ^ s *
        naInformedSeminorm Hb (unitBoxZero d) f * h ^ s * Shepard.supNormOn (scaledBox d h) b := by
  have hconv := gre_convergence_order hx hh hb hb₀ hKb (fun _ ↦ contDiffOn_ke_secondArg hke_smooth)
    (RadialBasis.secondArgDerivMax_nonneg ..)
    (fun _ hz _ hw ↦ bdd_multiDerivWithin_of_contDiffOn_unitBox hke_smooth hz hw) Hb hker hrho hf
  rwa [rpow_two_mul_div_two _ s, rpow_two_mul_div_two _ s, ← finiteSmoothnessConst_def] at hconv
end
end FiniteSmoothnessConvergence
/-! ### 4. Higher-Order Convergence: Infinite Smoothness (Theorem 4) -/
section SpectralConvergence
private lemma landau_kolmogorov_Icc_one {φ φ' φ'' : ℝ → ℝ} {M₀ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hd₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Icc 0 1) t)
    (hd₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ' (φ'' t) (Set.Icc 0 1) t)
    (hb₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ t| ≤ M₀) (hb₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ M₂)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |φ' s| ≤ 2 * M₀ + M₂ := by
  have hd1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖φ' t - φ' s‖ ≤ M₂ := by
    have hts : ‖t - s‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd₂
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hb₂ u hu) (convex_Icc 0 1) hs ht).trans
      ((mul_le_mul_of_nonneg_left hts hM₂).trans_eq (mul_one M₂))
  let ψ : ℝ → ℝ := fun t ↦ φ t - t * φ' s
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (fun t ht ↦ (hd₁ t ht).sub (((hasDerivWithinAt_id t _).mul_const _).congr_deriv (one_mul _)))
    hd1 (convex_Icc 0 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  rw [show ψ 1 - ψ 0 = φ 1 - φ 0 - φ' s by dsimp [ψ]; ring, Real.norm_eq_abs,
    show ‖(1 : ℝ) - 0‖ = 1 by norm_num, mul_one] at hmvt
  linarith [show |φ' s| ≤ |φ 1 - φ 0| + |φ 1 - φ 0 - φ' s| by
    simpa [sub_sub_cancel] using abs_sub (φ 1 - φ 0) (φ 1 - φ 0 - φ' s),
    abs_sub (φ 1) (φ 0), hb₀ 0 ⟨le_rfl, zero_le_one⟩, hb₀ 1 ⟨zero_le_one, le_rfl⟩]
private lemma line_coord_mem_unitBox {d : ℕ} {y : Vec d} (hy : y ∈ unitBox d) (k : Fin d)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    y + (u - y k) • EuclideanSpace.single k 1 ∈ unitBox d :=
  mem_unitBox_iff.mpr fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa [show (y + (u - y j) • EuclideanSpace.single j (1 : ℝ)) j = u by
        simp [EuclideanSpace.single]] using hu
    · simpa [show (y + (u - y k) • EuclideanSpace.single k (1 : ℝ)) j = y j by
        simp [EuclideanSpace.single, hjk]] using mem_unitBox_iff.mp hy j
private lemma hasDerivWithinAt_multiDerivWithin_coord {d n : ℕ} {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (unitBox d)) (α : RadialBasis.MultiIndex d n) (k : Fin d)
    {y : Vec d} (hy : y ∈ unitBox d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u ↦ RadialBasis.multiDerivWithin (unitBox d) α g
        (y + (u - y k) • EuclideanSpace.single k 1))
      (RadialBasis.multiDerivWithin (unitBox d) (RadialBasis.wordMultiIndex
        (@Fin.cons n (fun _ ↦ Fin d) k (RadialBasis.multiIndexWord α))) g
        (y + (t - y k) • EuclideanSpace.single k 1)) (Set.Icc 0 1) t := by
  let γ : ℝ → Vec d := fun u ↦ y + (u - y k) • EuclideanSpace.single k 1
  simp_rw [RadialBasis.multiDerivWithin_def]
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) (unitBox d) := fun _ hu ↦ line_coord_mem_unitBox hy k hu
  have hg_succ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g (unitBox d) :=
    hg.of_le (WithTop.coe_le_coe.mpr le_top)
  let v : Fin n → Vec d := fun r ↦ EuclideanSpace.single (RadialBasis.multiIndexWord α r) 1
  have hγ : HasDerivWithinAt γ (EuclideanSpace.single k 1) (Set.Icc 0 1) t := by
    simpa [γ] using (((hasDerivWithinAt_id t (Set.Icc (0 : ℝ) 1)).sub_const (y k)).smul_const
      (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ))).const_add y
  refine (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Vec d) ℝ v
    ).hasFDerivAt.comp_hasFDerivWithinAt (γ t)
    (hg_succ.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_convex (Metric.convex_euclideanBox 0 1)
        (Metric.nonempty_interior_euclideanBox 0 zero_lt_one)) _ (hmaps ht)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt t hγ hmaps).congr_deriv ?_
  let w' : Fin (n + 1) → Fin d := @Fin.cons n (fun _ ↦ Fin d) k (RadialBasis.multiIndexWord α)
  rw [← RadialBasis.multiDerivWithin_def]; change iteratedFDerivWithin ℝ (n + 1) g (unitBox d) (γ t)
    (@Fin.cons n (fun _ ↦ Vec d) (EuclideanSpace.single k 1) v) = _
  rw [show (@Fin.cons n (fun _ ↦ Vec d) (EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)) v) =
      fun r : Fin (n + 1) ↦ EuclideanSpace.single (w' r) 1 by
    ext r j; cases r using Fin.cases <;> rfl]
  exact RadialBasis.iteratedFDerivWithin_single_eq_multiDerivWithin
    (Metric.convex_euclideanBox 0 1) (Metric.nonempty_interior_euclideanBox 0 zero_lt_one)
    hg_succ w' (hmaps ht)
private lemma abs_multiDerivWithin_odd_le_of_even {d s : ℕ} {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (unitBox d)) {M₀ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hb₀ : ∀ w ∈ unitBox d, ∀ α : RadialBasis.MultiIndex d (2 * s),
      |RadialBasis.multiDerivWithin (unitBox d) α g w| ≤ M₀)
    (hb₂ : ∀ w ∈ unitBox d, ∀ α : RadialBasis.MultiIndex d (2 * (s + 1)),
      |RadialBasis.multiDerivWithin (unitBox d) α g w| ≤ M₂)
    {y : Vec d} (hy : y ∈ unitBox d) (β : RadialBasis.MultiIndex d (2 * s + 1)) :
    |RadialBasis.multiDerivWithin (unitBox d) β g y| ≤ 2 * M₀ + M₂ := by
  have hex_k : ∃ k : Fin d, 1 ≤ β.1 k := by
    by_contra hall; push Not at hall
    linarith [β.2, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ Nat.lt_one_iff.mp (hall i)]
  obtain ⟨k, hk⟩ := hex_k
  let α₀ : RadialBasis.MultiIndex d (2 * s) := ⟨Function.update β.1 k (β.1 k - 1), by
    rw [Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]
    have := Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ k); omega⟩
  let w₁ : Fin (2 * s + 1) → Fin d := @Fin.cons (2 * s) _ k (RadialBasis.multiIndexWord α₀)
  let α₁ : RadialBasis.MultiIndex d (2 * s + 1) := RadialBasis.wordMultiIndex w₁
  have hα₁_eq : RadialBasis.wordMultiIndex
      (@Fin.cons (2 * s) (fun _ ↦ Fin d) k (RadialBasis.multiIndexWord α₀)) = β := by
    ext j; rw [RadialBasis.wordMultiIndex_apply, show (Finset.univ.filter fun r ↦ w₁ r = j).card =
      (if k = j then 1 else 0) + (Finset.univ.filter fun r ↦ RadialBasis.multiIndexWord α₀ r = j
        ).card by simp_rw [Finset.card_filter, Fin.sum_univ_succ]; simp [w₁],
      RadialBasis.card_filter_multiIndexWord_eq]
    by_cases hkj : k = j
    · subst hkj; simp [α₀]; omega
    · simp [α₀, hkj, Function.update_of_ne (Ne.symm hkj)]
  simpa [hα₁_eq] using landau_kolmogorov_Icc_one hM₂
    (fun t ht ↦ hasDerivWithinAt_multiDerivWithin_coord hg α₀ k hy ht)
    (fun t ht ↦ hasDerivWithinAt_multiDerivWithin_coord hg α₁ k hy ht)
    (fun t ht ↦ hb₀ _ (line_coord_mem_unitBox hy k ht) α₀)
    (fun t ht ↦ hb₂ _ (line_coord_mem_unitBox hy k ht) _) (mem_unitBox_iff.mp hy k)
/-- Explicit derivative bound $M_m(C_k)$ at order $m$ from the even-order Cauchy growth bound. -/
noncomputable def spectralDerivBound (C_k : ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then (C_k ^ 2) ^ (m / 2) * (m.factorial : ℝ)
  else 2 * (C_k ^ 2) ^ (m / 2) * ((2 * (m / 2)).factorial : ℝ) +
    (C_k ^ 2) ^ (m / 2 + 1) * ((2 * (m / 2 + 1)).factorial : ℝ)
/-- Definitional expansion of `spectralDerivBound`. -/
lemma spectralDerivBound_def (C_k : ℝ) (m : ℕ) :
    spectralDerivBound C_k m = if m % 2 = 0 then (C_k ^ 2) ^ (m / 2) * (m.factorial : ℝ)
      else 2 * (C_k ^ 2) ^ (m / 2) * ((2 * (m / 2)).factorial : ℝ) +
        (C_k ^ 2) ^ (m / 2 + 1) * ((2 * (m / 2 + 1)).factorial : ℝ) := by rfl
/-- `spectralDerivBound C_k m` is always nonnegative. -/
theorem spectralDerivBound_nonneg (C_k : ℝ) (m : ℕ) : 0 ≤ spectralDerivBound C_k m := by
  rw [spectralDerivBound_def]; split_ifs <;> positivity
private lemma multiDerivWithin_congr_order {d m₁ m₂ : ℕ} (hm : m₁ = m₂) (Ψ : Set (Vec d))
    (β₁ : RadialBasis.MultiIndex d m₁) (g : Vec d → ℝ) (x : Vec d) :
    RadialBasis.multiDerivWithin Ψ ⟨β₁.1, β₁.2.trans hm⟩ g x =
      RadialBasis.multiDerivWithin Ψ β₁ g x := by subst hm; rfl
private lemma abs_multiDerivWithin_le_spectralDerivBound {d : ℕ} {ke : Vec d → Vec d → ℝ}
    (hke_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ke) (unitBox d ×ˢ unitBox d)) {C_k : ℝ}
    (hke_growth : ∀ s : ℕ, ∀ x ∈ unitBox d, ∀ y ∈ unitBox d, ∑ β : RadialBasis.MultiIndex d (2 * s),
      |RadialBasis.multiDerivWithin (unitBox d) β (ke x) y| ≤ C_k ^ (2 * s) * (2 * s).factorial)
    (m : ℕ) {z w : Vec d} (hz : z ∈ unitBox d) (hw : w ∈ unitBox d)
    (β : RadialBasis.MultiIndex d m) :
    |RadialBasis.multiDerivWithin (unitBox d) β (ke z) w| ≤ spectralDerivBound C_k m := by
  have heven (s : ℕ) (y : Vec d) (hy : y ∈ unitBox d) (α : RadialBasis.MultiIndex d (2 * s)) :
      |RadialBasis.multiDerivWithin (unitBox d) α (ke z) y| ≤ (C_k ^ 2) ^ s * (2 * s).factorial :=
    (Finset.single_le_sum (f := fun γ ↦ |RadialBasis.multiDerivWithin (unitBox d) γ (ke z) y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)).trans
      ((hke_growth s z hz y hy).trans_eq (by rw [← pow_mul]))
  by_cases hm_even : m % 2 = 0
  · have hm_eq : m = 2 * (m / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm_even)).symm
    simp only [spectralDerivBound_def, hm_even, ↓reduceIte,
      ← multiDerivWithin_congr_order hm_eq (unitBox d) β (ke z) w]
    exact (heven (m / 2) w hw ⟨β.1, β.2.trans hm_eq⟩).trans_eq (by rw [← hm_eq])
  · have hm_eq : m = 2 * (m / 2) + 1 := by have := Nat.div_add_mod m 2; omega
    simp only [spectralDerivBound_def, hm_even, ↓reduceIte,
      ← multiDerivWithin_congr_order hm_eq (unitBox d) β (ke z) w]
    exact (abs_multiDerivWithin_odd_le_of_even
      (hke_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hu ↦ ⟨hz, hu⟩)
      (by positivity) (heven (m / 2)) (heven (m / 2 + 1)) hw ⟨β.1, β.2.trans hm_eq⟩).trans_eq
      (by ring)
/-- Explicit scale- and target-independent constant for super-algebraic spectral convergence. -/
noncomputable def spectralConvergenceConst (d r : ℕ) (C_k ρ : ℝ) : ℝ :=
  let mStar : ℕ := Nat.floor (1 / ((RadialBasis.madychGamma d : ℝ) * ρ) - (r : ℝ))
  greOrderConst d r mStar (spectralDerivBound C_k mStar) * ρ ^ ((mStar : ℝ) / 2)
/-- Definitional expansion of `spectralConvergenceConst`. -/
lemma spectralConvergenceConst_def (d r : ℕ) (C_k ρ : ℝ) :
    spectralConvergenceConst d r C_k ρ =
      let mStar : ℕ := Nat.floor (1 / ((RadialBasis.madychGamma d : ℝ) * ρ) - (r : ℝ))
      greOrderConst d r mStar (spectralDerivBound C_k mStar) * ρ ^ ((mStar : ℝ) / 2) := by rfl
/-- `spectralConvergenceConst d r C_k ρ` is nonnegative for $0 \le \rho$. -/
theorem spectralConvergenceConst_nonneg (d r : ℕ) (C_k : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ spectralConvergenceConst d r C_k ρ := by
  exact mul_nonneg (greOrderConst_nonneg ..) (Real.rpow_nonneg hρ _)
private lemma mStar_fillDistance_and_exponent {d r : ℕ} [NeZero d] {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_le : ρ ≤ 1 / (2 * (RadialBasis.madychGamma d : ℝ) * ((r : ℝ) + 1))) :
    let mStar : ℕ := Nat.floor (1 / ((RadialBasis.madychGamma d : ℝ) * ρ) - (r : ℝ))
    ρ ≤ 1 / ((RadialBasis.madychGamma d : ℝ) * ((r + mStar : ℕ) : ℝ)) ∧
      1 / (4 * (RadialBasis.madychGamma d : ℝ) * ρ) ≤ (mStar : ℝ) / 2 := by
  intro mStar; set Y : ℝ := 1 / ((RadialBasis.madychGamma d : ℝ) * ρ)
  have hγ_pos : 0 < (RadialBasis.madychGamma d : ℝ) :=
    Nat.cast_pos.mpr (RadialBasis.madychGamma_pos d)
  have hY_ge : 2 * ((r : ℝ) + 1) ≤ Y := by
    dsimp [Y]; rw [le_div_iff₀' (mul_pos hγ_pos hρ_pos)]
    linarith [(le_div_iff₀' (by positivity : 0 < 2 * (RadialBasis.madychGamma d : ℝ) * (r + 1))).mp
      hρ_le]
  have hmStar_le : (mStar : ℝ) ≤ Y - (r : ℝ) := Nat.floor_le (by linarith)
  have hrm_pos : 0 < (RadialBasis.madychGamma d : ℝ) * ((r + mStar : ℕ) : ℝ) :=
    have : 1 ≤ mStar := (Nat.one_le_floor_iff _).mpr (by linarith)
    mul_pos hγ_pos (by exact_mod_cast (by omega : 0 < r + mStar))
  refine ⟨(le_div_iff₀' hrm_pos).mpr <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by push_cast; linarith : ((r + mStar : ℕ) : ℝ) ≤ Y) hγ_pos.le) hρ_pos.le).trans_eq
    (by dsimp [Y]; field_simp [hγ_pos.ne', hρ_pos.ne']), ?_⟩
  rw [show 1 / (4 * (RadialBasis.madychGamma d : ℝ) * ρ) = Y / 4 by dsimp [Y]; ring]
  linarith [Nat.lt_floor_add_one (Y - (r : ℝ))]

section
variable {d r : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {x : ι → EuclideanSpace ℝ (Fin d)} {h : ℝ} {b : EuclideanSpace ℝ (Fin d) → ℝ}
  {ke : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
  [RKHS ℝ Hb ↥(unitBox d) ℝ]
/-- **Super-algebraic Gauss–Richardson convergence under infinite smoothness**: under
$k_e \in C^\infty(\mathcal{X} \times \mathcal{X})$ and factorial even-order derivative growth, GRE
achieves convergence rate $h^{1 / (4 \gamma_d \rho_{X_n, \mathcal{X}})}$ beyond
$\|b\|_{L^\infty(\mathcal{X}_h)}$. -/
theorem gre_higherOrder_convergence_spectral (hx : Set.range x ⊆ unitBox d)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ RadialBasis.euclideanPolySubspace d r) (hb₀ : b 0 = 0)
    (hke_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry ke) (unitBox d ×ˢ unitBox d)) {C_k : ℝ}
    (hke_growth : ∀ s : ℕ, ∀ z ∈ unitBox d, ∀ w ∈ unitBox d,
      ∑ β : RadialBasis.MultiIndex d (2 * s),
        |RadialBasis.multiDerivWithin (unitBox d) β (ke z) w| ≤
        C_k ^ (2 * s) * ((2 * s).factorial : ℝ))
    (hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef)
    (hker : ∀ u v : ↥(unitBox d), RKHS.kernel Hb u v 1 =
      scaledErrorKernel (fun z : ↥(unitBox d) ↦ b z.1) (fun z w : ↥(unitBox d) ↦ ke z.1 w.1) u v)
    (hrho : Metric.boxFillDistance (Set.range x) (unitBox d) ≤
      min (1 / (2 * (RadialBasis.madychGamma d : ℝ) * ((r : ℝ) + 1)))
        (1 / (2 * Real.sqrt d * (RadialBasis.madychGamma d : ℝ) *
          Real.exp (4 * (d : ℝ) * (RadialBasis.madychGamma d : ℝ) + 1))))
    {f : ↥(unitBox d) → ℝ} (hf : f ∈ naInformedSpace Hb) :
    |f (unitBoxZero d) -
        grePosteriorMean b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
      spectralConvergenceConst d r C_k (Metric.boxFillDistance (Set.range x) (unitBox d)) *
        naInformedSeminorm Hb (unitBoxZero d) f *
        h ^ (1 / (4 * (RadialBasis.madychGamma d : ℝ) *
          Metric.boxFillDistance (Set.range x) (unitBox d))) *
        Shepard.supNormOn (scaledBox d h) b := by
  set ρ : ℝ := Metric.boxFillDistance (Set.range x) (unitBox d)
  have hρ_pos : 0 < ρ := boxFillDistance_pos_of_finite 0 zero_lt_one x
  obtain ⟨hrho_mStar, hexp_le⟩ := mStar_fillDistance_and_exponent (d := d) (r := r) hρ_pos
    (hrho.trans (min_le_left _ _))
  set mStar : ℕ := Nat.floor (1 / ((RadialBasis.madychGamma d : ℝ) * ρ) - (r : ℝ))
  have hord := gre_convergence_order hx hh hb hb₀ hKb
    (fun _ ↦ contDiffOn_ke_secondArg (hke_smooth.of_le (WithTop.coe_le_coe.mpr le_top)))
    (spectralDerivBound_nonneg C_k mStar)
    (fun z hz w hw β ↦ abs_multiDerivWithin_le_spectralDerivBound hke_smooth hke_growth mStar
      hz hw β) Hb hker hrho_mStar hf
  have hbX₀ : (fun z : ↥(unitBox d) ↦ b z.1) (unitBoxZero d) = 0 := hb₀
  obtain ⟨g, hfg⟩ := (mem_naInformedSpace_iff_exists_centered hker hbX₀).mp hf
  refine hord.trans ?_; rw [spectralConvergenceConst_def]; dsimp only
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 hexp_le)
    (mul_nonneg (spectralConvergenceConst_nonneg d r C_k hρ_pos.le)
      ((naInformedSeminorm_eq_norm hfg) ▸ norm_nonneg g))) (Shepard.supNormOn_nonneg _ b)
end
end SpectralConvergence
/-! ### 5. Intended-Domain Non-Vacuity Witness on `unitBox 1` -/
section ConvergenceWitness
/-- **Concrete intended-domain witness for higher-order Gauss–Richardson convergence** on $[0, 1]$
with an 8-point grid, quadratic bound $b(z) = z_0^2$, and `paperGaussianKernel 1` using the unit
length-scale vector `(1 : Fin 1 → ℝ)`. -/
theorem exists_gre_higherOrder_convergence_witness :
    let b : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
    let ke : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := paperGaussianKernel 1
    let x : Fin 8 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ((i.1 : ℝ) + 1) / 8)
    let hke : Matrix.PosSemidef (fun u v : ↥(unitBox 1) ↦ ke u.1 v.1) :=
      ((isStrictlyPosDefKernel_paperGaussianKernel (d := 1)
        fun _ ↦ zero_lt_one).posSemidef).submatrix Subtype.val
    let hkb := posSemidef_scaledErrorKernel (fun u : ↥(unitBox 1) ↦ b u.1) hke
    let : RKHS ℝ hkb.KolmogorovSpace ↥(unitBox 1) ℝ := hkb.rkhs
    ∃ (hx : Set.range x ⊆ unitBox 1) (f : ↥(unitBox 1) → ℝ),
      b ∈ RadialBasis.euclideanPolySubspace 1 2 ∧ b 0 = 0 ∧
      Metric.boxFillDistance (Set.range x) (unitBox 1) ≤
        1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) ∧
      f ∈ naInformedSpace hkb.KolmogorovSpace ∧ f (unitBoxZero 1) = 10 ∧
      0 < naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f ∧
      ∀ {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1),
        (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef ∧
        Shepard.supNormOn (scaledBox 1 h) b = h ^ 2 ∧
        |f (unitBoxZero 1) -
            grePosteriorMean b ke (fun i ↦ h • x i) (fun i ↦ f (scaledUnitBoxDesign hx hh i)) 0| ≤
          finiteSmoothnessConst 1 2 1 ke * (Metric.boxFillDistance (Set.range x) (unitBox 1)) ^ 1 *
            naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f * h ^ 3 := by
  intro b ke x hke hkb _
  have hx : Set.range x ⊆ unitBox 1 := by
    rintro _ ⟨i, rfl⟩; refine mem_unitBox_iff.mpr fun _ ↦ ?_
    have hi : (i.1 : ℝ) ≤ 7 := by exact_mod_cast (by omega : i.1 ≤ 7)
    change 0 ≤ ((i.1 : ℝ) + 1) / 8 ∧ ((i.1 : ℝ) + 1) / 8 ≤ 1; constructor <;> linarith
  have hb_mem : b ∈ RadialBasis.euclideanPolySubspace 1 2 := by
    rw [show b = RadialBasis.euclideanMonomial 1 (fun _ ↦ 2) by
      ext z; simp [b, RadialBasis.euclideanMonomial_def]]
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp)
  have hb₀ : b 0 = 0 := by simp [b]
  have hrho : Metric.boxFillDistance (Set.range x) (unitBox 1) ≤
      1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) := by
    rw [show 1 / ((RadialBasis.madychGamma 1 : ℝ) * ((2 + 2 * 1 : ℕ) : ℝ)) = 1 / 8 by
      rw [RadialBasis.madychGamma_one]; norm_num, Metric.boxFillDistance_def]
    refine Real.sSup_le ?_ (by norm_num); rintro ν ⟨hν, z, hz_sub, hdisj⟩; by_contra hgt
    push Not at hgt
    have hz0 : 0 ≤ z 0 := (mem_unitBox_iff.mp (hz_sub (Metric.self_mem_euclideanBox z hν)) 0).1
    let z_top : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ z 0 + ν)
    have hz_top_box : z_top ∈ Metric.euclideanBox z ν := fun j ↦ by
      rw [Fin.eq_zero j]; exact ⟨by linarith, le_rfl⟩
    have hz_top : z 0 + ν ≤ 1 := (mem_unitBox_iff.mp (hz_sub hz_top_box) 0).2
    let k : ℕ := Nat.floor (8 * z 0); have hk_le : (k : ℝ) ≤ 8 * z 0 := Nat.floor_le (by positivity)
    have hk_lt1 : 8 * z 0 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk8 : k < 8 := by
      exact_mod_cast (hk_le.trans_lt (by linarith : 8 * z 0 < 7)).trans (by norm_num : (7 : ℝ) < 8)
    exact Set.disjoint_left.mp hdisj ⟨⟨k, hk8⟩, rfl⟩ fun j ↦ by
      rw [Fin.eq_zero j]; change z 0 ≤ ((k : ℝ) + 1) / 8 ∧ ((k : ℝ) + 1) / 8 ≤ z 0 + ν
      exact ⟨by linarith, by linarith⟩
  let g : hkb.KolmogorovSpace := hkb.kolmogorovFeature ⟨x 0, hx ⟨0, rfl⟩⟩
  let f : ↥(unitBox 1) → ℝ := fun u ↦ 10 + g u
  have hbX₀ : (fun u : ↥(unitBox 1) ↦ b u.1) (unitBoxZero 1) = 0 := hb₀
  have hf_zero : f (unitBoxZero 1) = 10 := by
    have hg0 := apply_eq_zero_of_scaledErrorKernel_zero hkb.KolmogorovSpace hkb.rkhs_kernel_one
      hbX₀ g; change 10 + g (unitBoxZero 1) = 10; rw [hg0, add_zero]
  have hf_mem : f ∈ naInformedSpace hkb.KolmogorovSpace :=
    (mem_naInformedSpace_iff_exists_centered hkb.rkhs_kernel_one hbX₀).mpr ⟨g, fun _ ↦ by
      rw [hf_zero]⟩
  have hsemi_pos : 0 < naInformedSeminorm hkb.KolmogorovSpace (unitBoxZero 1) f := by
    rw [naInformedSeminorm_const_add hkb.rkhs_kernel_one hbX₀ 10 g]
    have hsq : ‖g‖ ^ 2 = ((1 / 8 : ℝ) ^ 2) ^ 2 := by
      rw [hkb.norm_kolmogorovFeature_sq]
      simp [x, b, ke, paperGaussianKernel_def, scaledErrorKernel_def]; ring
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg g)] at hsq; norm_num at hsq
  refine ⟨hx, f, hb_mem, hb₀, hrho, hf_mem, hf_zero, hsemi_pos, fun {h} hh ↦ ?_⟩
  have hxh_inj : Function.Injective (fun i : Fin 8 ↦ h • x i) := fun i₁ i₂ heq ↦ by
    have h0 := congrArg (fun v : Vec 1 ↦ v 0) (smul_right_injective _ hh.1.ne' heq)
    change ((i₁.1 : ℝ) + 1) / 8 = ((i₂.1 : ℝ) + 1) / 8 at h0
    exact Fin.ext (Nat.cast_injective (by linarith : (i₁.1 : ℝ) = (i₂.1 : ℝ)))
  have hKb : (scaledErrorGram b ke (fun i ↦ h • x i)).PosDef :=
    posDef_scaledErrorGram
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 1) fun _ ↦ zero_lt_one) hxh_inj
      fun i ↦ pow_ne_zero 2 (mul_pos hh.1 (by positivity : (0 : ℝ) < ((i.1 : ℝ) + 1) / 8)).ne'
  have hsup_b : Shepard.supNormOn (scaledBox 1 h) b = h ^ 2 := by
    have hpt (y : Vec 1) (hy : y ∈ scaledBox 1 h) : |b y| ≤ h ^ 2 := by
      obtain ⟨h0, h1⟩ := mem_scaledBox_iff.mp hy 0
      dsimp [b]; rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ h0 h1 2
    refine le_antisymm (csSup_le ((Metric.nonempty_euclideanBox 0 hh.1.le).image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact hpt y hy)) ?_
    let yh : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ h)
    have hyh : yh ∈ scaledBox 1 h := mem_scaledBox_iff.mpr fun _ ↦ ⟨hh.1.le, le_rfl⟩
    have hval : h ^ 2 = |b yh| := by dsimp [b, yh]; rw [abs_of_nonneg (sq_nonneg _)]
    exact hval.trans_le
      (Shepard.abs_le_supNormOn ⟨h ^ 2, by rintro _ ⟨y, hy, rfl⟩; exact hpt y hy⟩ hyh)
  have hthm := gre_higherOrder_convergence_finiteSmoothness (ke := ke) hkb.KolmogorovSpace hx hh
    hb_mem hb₀ (contDiff_uncurry_paperGaussianKernel (d := 1) (fun _ ↦ zero_lt_one)
      ((2 * 1 : ℕ) : WithTop ℕ∞)).contDiffOn hKb hkb.rkhs_kernel_one hrho hf_mem
  exact ⟨hKb, hsup_b, by rw [hsup_b] at hthm; exact hthm.trans_eq (by ring)⟩
end ConvergenceWitness
end Papers.arxiv_2401_07562
