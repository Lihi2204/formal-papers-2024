module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Pair-Space Three-Body Problem and Angular Momentum Conservation

Formalization of Sections 3 and 4 of Alon Drory's *Pair Space in Classical Mechanics I. The
Three-Body Problem* (`arXiv:2410.14737v1`) under standard Lean axioms:

- **Configuration-space equivalence**: identification of the three-body pairwise potential with
  `-Dynamics.powerLawPotential`, packaging of cyclic relative coordinates via
  `threeBodyPairCoords`, and bidirectional equivalence between Newton's equations
  (`Dynamics.powerLawGrad`) and `IsThreeBodyPairSolution`.
- **Pair energy conservation**: exact derivative identity `hasDerivAt_threeBodyPairEnergy_of_eq`
  without assuming the triangle condition, conservation `threeBodyPairEnergy_eq_const` along
  realizable solutions, and decomposition `threeBodyPairEnergy_eq_configEnergy_sub_cm` into
  configuration energy minus center-of-mass kinetic energy.
- **Pair angular momentum conservation**: derivative formulas `hasDerivAt_pairAngMom_01`,
  `hasDerivAt_pairAngMom_12`, `hasDerivAt_pairAngMom_20`, total angular momentum conservation
  `hasDerivAt_totalPairAngMom` and `totalPairAngMom_eq_const`, the barycentric identity
  `totalPairAngMom_eq_barycentric`, general decomposition
  `totalAngMom_eq_cm_add_totalPairAngMom`, and total standard angular momentum conservation
  `totalAngMom_const_of_powerLawGrad`.
- **Fundamental conservation condition**: propagation of constancy from any two pair angular
  momenta to the third (`third_pairAngMom_const_of_two`), derivative characterization
  `pairAngMom_01_const_iff` (and cyclic analogs), the cross-product factorizations
  `cross3_q12_threeBodyPhi`, `cross3_q23_threeBodyPhi`, `cross3_q31_threeBodyPhi`, and the
  equilateral/collinear dichotomy `cross3_threeBodyPhi_all_zero_iff`.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 3 (L190-249, Eqs. `threeb:sub`, `energycon`, `angulmomen`, `totalang`):
  `threeBodyPotential_eq_neg_powerLawPotential`, `threeBodyPairSolution_of_powerLawGrad`,
  `powerLawGrad_of_threeBodyPairSolution`, `hasDerivAt_threeBodyPairEnergy_of_eq`,
  `threeBodyPairEnergy_eq_const`, `threeBodyPairEnergy_eq_configEnergy_sub_cm`,
  `hasDerivAt_pairAngMom_01`, `hasDerivAt_pairAngMom_12`, `hasDerivAt_pairAngMom_20`,
  `hasDerivAt_totalPairAngMom`, `totalPairAngMom_eq_const`, `totalPairAngMom_eq_barycentric`,
  `totalAngMom_eq_cm_add_totalPairAngMom`, `totalAngMom_const_of_powerLawGrad`.
- Section 4 (L250-265, Eq. `fundcond`):
  `third_pairAngMom_const_of_two`, `pairAngMom_01_const_iff`, `pairAngMom_12_const_iff`,
  `pairAngMom_20_const_iff`, `cross3_q12_threeBodyPhi`, `cross3_q23_threeBodyPhi`,
  `cross3_q31_threeBodyPhi`, `cross3_threeBodyPhi_all_zero_iff`.

## Formalization notes

None in Sections 3-4.
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Private algebraic and calculus helpers -/

private lemma totalMass_fin_three (m : Fin 3 → ℝ) :
    Dynamics.totalMass m = m 0 + m 1 + m 2 := by
  rw [Dynamics.totalMass_def, Fin.sum_univ_three]

private lemma pair01_ne_pair12 : pair01 ≠ pair12 := fun h ↦ by
  have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this

private lemma pair01_ne_pair02 : pair01 ≠ pair02 := fun h ↦ by
  have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this

private lemma pair12_ne_pair02 : pair12 ≠ pair02 := fun h ↦ by
  have := congrArg (fun p : OrderedPair 3 ↦ p.1) h; simp at this

private lemma powerLawPotential_fin_three (n : ℝ) (m : Fin 3 → ℝ) (r : Fin 3 → Space3) :
    Dynamics.powerLawPotential n m r =
      m 0 * m 1 / ‖r 0 - r 1‖ ^ n + m 0 * m 2 / ‖r 0 - r 2‖ ^ n +
        m 1 * m 2 / ‖r 1 - r 2‖ ^ n := by
  rw [Dynamics.powerLawPotential_def]
  have hfilter :
      Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp
  rw [hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp
  · simp

private lemma powerLawGrad_fin_three (n : ℝ) (m : Fin 3 → ℝ) (r : Fin 3 → Space3)
    {i j k : Fin 3} (h : Finset.univ.erase i = {j, k}) (hjk : j ≠ k) :
    Dynamics.powerLawGrad n m r i =
      (n * m j / ‖r i - r j‖ ^ (n + 2)) • (r j - r i) +
        (n * m k / ‖r i - r k‖ ^ (n + 2)) • (r k - r i) := by
  rw [Dynamics.powerLawGrad_apply, h, Finset.sum_pair hjk, smul_add, smul_smul, smul_smul]
  simp only [mul_div_assoc]

private lemma threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero (n : ℝ) {m : Fin 3 → ℝ}
    {i j : Fin 3} (hμ : pairReducedMass m i j = 0) (q12 q23 q31 : Space3) :
    threeBodyPhi n m q12 q23 q31 = 0 := by
  rw [pairReducedMass_def, div_eq_zero_iff, mul_eq_zero] at hμ
  rw [threeBodyPhi_def]
  rcases hμ with (hi | hj) | hM
  · have hprod : m 0 * m 1 * m 2 = 0 := by
      fin_cases i <;> dsimp at hi <;> simp [hi]
    simp [hprod]
  · have hprod : m 0 * m 1 * m 2 = 0 := by
      fin_cases j <;> dsimp at hj <;> simp [hj]
    simp [hprod]
  · simp [hM]

private lemma hasDerivAt_pairEnergy_of_eq {n M μ : ℝ} {q : ℝ → Space3} {φ : Space3} {t : ℝ}
    (hq_ne : q t ≠ 0) (hq_diff : DifferentiableAt ℝ q t)
    (hq_ode : HasDerivAt (deriv q) (-(n * M / ‖q t‖ ^ (n + 2)) • q t + μ⁻¹ • φ) t)
    (hμ_zero : μ = 0 → φ = 0) :
    HasDerivAt (fun s ↦ pairEnergy n M μ (q s) (deriv q s)) ⟪φ, deriv q t⟫_ℝ t := by
  by_cases hμ : μ = 0
  · have hφ : φ = 0 := hμ_zero hμ
    have heq : (fun s ↦ pairEnergy n M μ (q s) (deriv q s)) = fun _ ↦ (0 : ℝ) := by
      ext s; simp [pairEnergy_def, hμ]
    rw [heq, hφ, inner_zero_left]
    exact hasDerivAt_const t (0 : ℝ)
  · have hq : HasDerivAt q (deriv q t) t := hq_diff.hasDerivAt
    have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * μ * ‖deriv q s‖ ^ 2)
        (μ * ⟪deriv q t, -(n * M / ‖q t‖ ^ (n + 2)) • q t + μ⁻¹ • φ⟫_ℝ) t := by
      convert hq_ode.norm_sq.const_mul ((1 / 2 : ℝ) * μ) using 1; ring
    have hnorm_ne : ‖q t‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
    have hnorm_sq_ne : ‖q t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_ne
    have hrpow_eq : (fun s ↦ 1 / ‖q s‖ ^ n) = fun s ↦ (‖q s‖ ^ 2) ^ (-n / 2) := by
      ext s
      rw [one_div, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast ‖q s‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hrpow_deriv : HasDerivAt (fun s ↦ 1 / ‖q s‖ ^ n)
        ((2 * ⟪q t, deriv q t⟫_ℝ) * (-n / 2) * (‖q t‖ ^ 2) ^ (-n / 2 - 1)) t := by
      rw [hrpow_eq]; exact hq.norm_sq.rpow_const (Or.inl hnorm_sq_ne)
    have htotal := hkin.sub (hrpow_deriv.const_mul (M * μ))
    have hfun_eq : (fun s ↦ pairEnergy n M μ (q s) (deriv q s)) =
        fun s ↦ (1 / 2 : ℝ) * μ * ‖deriv q s‖ ^ 2 - M * μ * (1 / ‖q s‖ ^ n) := by
      ext s; rw [pairEnergy_def, mul_one_div]
    rw [hfun_eq]
    convert htotal using 1
    have hpow_simp : (‖q t‖ ^ 2) ^ (-n / 2 - 1) = (‖q t‖ ^ (n + 2))⁻¹ := by
      rw [← Real.rpow_natCast ‖q t‖ 2, ← Real.rpow_mul (norm_nonneg _),
        ← Real.rpow_neg (norm_nonneg _)]
      congr 1; ring
    rw [hpow_simp, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm (q t),
      real_inner_comm (deriv q t) φ]
    field_simp [hμ, hnorm_ne]
    ring

private lemma hasDerivAt_pairAngMom_of_eq {n M μ : ℝ} {q : ℝ → Space3} {φ : Space3} {t : ℝ}
    (hq_diff : DifferentiableAt ℝ q t)
    (hq_ode : HasDerivAt (deriv q) (-(n * M / ‖q t‖ ^ (n + 2)) • q t + μ⁻¹ • φ) t)
    (hμ_zero : μ = 0 → φ = 0) :
    HasDerivAt (fun s ↦ pairAngMom μ (q s) (deriv q s))
      (InnerProductGeometry.cross3 (q t) φ) t := by
  by_cases hμ : μ = 0
  · have hφ : φ = 0 := hμ_zero hμ
    simp only [pairAngMom_apply, hμ, zero_smul, hφ, InnerProductGeometry.cross3_zero_right]
    exact hasDerivAt_const t (0 : Space3)
  · have hsmul := (InnerProductGeometry.hasDerivAt_cross3 hq_diff.hasDerivAt hq_ode).const_smul μ
    simp only [pairAngMom_apply]
    convert hsmul using 1
    rw [InnerProductGeometry.cross3_self, zero_add, InnerProductGeometry.cross3_add_right,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero,
      zero_add, InnerProductGeometry.cross3_smul_right, smul_smul, mul_inv_cancel₀ hμ, one_smul]

private lemma exists_const_of_ordConnected_of_hasDerivAt_zero
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {I : Set ℝ} (hI : I.OrdConnected) (hf : ∀ t ∈ I, HasDerivAt f 0 t) :
    ∃ c : G, ∀ t ∈ I, f t = c := by
  by_cases hne : I.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    refine ⟨f t₀, fun t ht ↦ ?_⟩
    have hconst_icc : ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ I → f a = f b := by
      intro a b hab hsub
      have hdiff : DifferentiableOn ℝ f (Set.Icc a b) := fun x hx ↦
        (hf x (hsub hx)).differentiableAt.differentiableWithinAt
      have hzero : ∀ x ∈ Set.Icc a b, fderivWithin ℝ f (Set.Icc a b) x = 0 := by
        intro x hx
        have hx' : HasFDerivWithinAt f (0 : ℝ →L[ℝ] G) (Set.Icc a b) x := by
          simpa using (hf x (hsub hx)).hasDerivWithinAt.hasFDerivWithinAt
        exact hx'.fderivWithin (uniqueDiffOn_Icc hab x hx)
      exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hzero
        (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact hconst_icc hlt (hI.out ht ht₀)
    · rfl
    · exact (hconst_icc hgt (hI.out ht₀ ht)).symm
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

private lemma hasDerivAt_deriv_add_smul_add_smul {R f g : ℝ → Space3} (a b : ℝ)
    {R'' f'' g'' : Space3} {I : Set ℝ} {t : ℝ} (hI : IsOpen I) (ht : t ∈ I)
    (hR_diff : ∀ s ∈ I, DifferentiableAt ℝ R s)
    (hf_diff : ∀ s ∈ I, DifferentiableAt ℝ f s)
    (hg_diff : ∀ s ∈ I, DifferentiableAt ℝ g s)
    (hR'' : HasDerivAt (deriv R) R'' t)
    (hf'' : HasDerivAt (deriv f) f'' t)
    (hg'' : HasDerivAt (deriv g) g'' t) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ R u + a • f u + b • g u) s)
      (R'' + a • f'' + b • g'') t := by
  have hev : (fun s ↦ deriv (fun u ↦ R u + a • f u + b • g u) s) =ᶠ[nhds t]
      fun s ↦ deriv R s + a • deriv f s + b • deriv g s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (((hR_diff s hs).hasDerivAt.add ((hf_diff s hs).hasDerivAt.const_smul a)).add
      ((hg_diff s hs).hasDerivAt.const_smul b)).deriv
  exact ((hR''.add (hf''.const_smul a)).add (hg''.const_smul b)).congr_of_eventuallyEq hev

private lemma inv_pairReducedMass_smul_threeBodyPhi (n : ℝ) {m : Fin 3 → ℝ} (i j k : Fin 3)
    (hM : Dynamics.totalMass m ≠ 0) (hi : m i ≠ 0) (hj : m j ≠ 0)
    (hmul : m 0 * m 1 * m 2 = m i * m j * m k) (q12 q23 q31 : Space3) :
    (pairReducedMass m i j)⁻¹ • threeBodyPhi n m q12 q23 q31 =
      (n * m k / ‖q12‖ ^ (n + 2)) • q12 + (n * m k / ‖q23‖ ^ (n + 2)) • q23 +
        (n * m k / ‖q31‖ ^ (n + 2)) • q31 := by
  rw [threeBodyPhi_def, pairReducedMass_def, smul_smul]
  have hsc : (m i * m j / Dynamics.totalMass m)⁻¹ *
      (n * (m 0 * m 1 * m 2) / Dynamics.totalMass m) = n * m k := by
    rw [hmul]; field_simp [hM, hi, hj]
  rw [hsc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_one_div, mul_one_div,
    mul_one_div]

private lemma grad_sub_eq_pair_rhs (n a b c M : ℝ) (hM : M = a + b + c) (u v w : Space3) :
    ((n * b / ‖u‖ ^ (n + 2)) • (-u) + (n * c / ‖w‖ ^ (n + 2)) • w) -
        ((n * a / ‖u‖ ^ (n + 2)) • u + (n * c / ‖v‖ ^ (n + 2)) • (-v)) =
      -(n * M / ‖u‖ ^ (n + 2)) • u +
        ((n * c / ‖u‖ ^ (n + 2)) • u + (n * c / ‖v‖ ^ (n + 2)) • v +
          (n * c / ‖w‖ ^ (n + 2)) • w) := by
  have hc : -(n * M / ‖u‖ ^ (n + 2)) + n * c / ‖u‖ ^ (n + 2) =
      -(n * b / ‖u‖ ^ (n + 2)) - n * a / ‖u‖ ^ (n + 2) := by
    rw [hM]; simp only [mul_add, add_div]; ring
  simp only [smul_neg, neg_smul]
  calc
    _ = (-(n * b / ‖u‖ ^ (n + 2)) - n * a / ‖u‖ ^ (n + 2)) • u +
          (n * c / ‖v‖ ^ (n + 2)) • v + (n * c / ‖w‖ ^ (n + 2)) • w := by
        simp only [sub_smul, neg_smul]; abel
    _ = _ := by rw [← hc, add_smul, neg_smul]; abel

private lemma pair_accel_combine (n M mA mB μA μB mK : ℝ) (qA qB φ : Space3)
    (hM : M ≠ 0) (hcA : (mA / M) * μA⁻¹ = mK⁻¹) (hcB : (mB / M) * μB⁻¹ = mK⁻¹) :
    (0 : Space3) + (mA / M) • (-(n * M / ‖qA‖ ^ (n + 2)) • qA + μA⁻¹ • φ) +
        (-(mB / M)) • (-(n * M / ‖qB‖ ^ (n + 2)) • qB + μB⁻¹ • φ) =
      (n * mA / ‖qA‖ ^ (n + 2)) • (-qA) + (n * mB / ‖qB‖ ^ (n + 2)) • qB := by
  have hsA : (mA / M) * (n * M / ‖qA‖ ^ (n + 2)) = n * mA / ‖qA‖ ^ (n + 2) := by
    field_simp [hM]
  have hsB : (mB / M) * (n * M / ‖qB‖ ^ (n + 2)) = n * mB / ‖qB‖ ^ (n + 2) := by
    field_simp [hM]
  simp only [smul_add, smul_neg, neg_smul, neg_neg, zero_add]
  simp only [smul_smul, hcA, hcB, hsA, hsB]
  abel

private lemma pairReducedMass_lincomb {M a b c : ℝ} (hM_ne : M ≠ 0) (hM : M = a + b + c)
    {u v w : Space3} (hb : a • u + b • v + c • w = 0) :
    (a * b / M) • (u - v) - (c * a / M) • (w - u) = a • u := by
  have hvw : b • v + c • w = -(a • u) := by
    rw [show -(a • u) = (b • v + c • w) - (a • u + b • v + c • w) by abel, hb, sub_zero]
  have hsc : a * b / M + c * a / M + a / M * a = a := by
    field_simp [hM_ne]; rw [hM]; ring
  calc
    (a * b / M) • (u - v) - (c * a / M) • (w - u)
      = (a * b / M + c * a / M) • u - (a / M) • (b • v + c • w) := by
          simp only [smul_sub, smul_add, smul_smul, add_smul]
          rw [show a * b / M = a / M * b by ring, show c * a / M = a / M * c by ring]
          abel
    _ = (a * b / M + c * a / M + a / M * a) • u := by
          rw [hvw, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
    _ = a • u := by rw [hsc]

/-! ### Three-body pair coordinate packaging and `posFromPair` evaluation -/

/-- Pack cyclic three-body relative coordinates $(\mathbf{q}_{12}, \mathbf{q}_{23},
\mathbf{q}_{31})$ into an `OrderedPair 3 → Space3` coordinate vector by setting
$\mathbf{q}_{02} = -\mathbf{q}_{31}$. -/
def threeBodyPairCoords (q12 q23 q31 : Space3) : OrderedPair 3 → Space3 :=
  fun p ↦ if p = pair01 then q12 else if p = pair12 then q23 else -q31

lemma threeBodyPairCoords_def (q12 q23 q31 : Space3) :
    threeBodyPairCoords q12 q23 q31 =
      fun p ↦ if p = pair01 then q12 else if p = pair12 then q23 else -q31 := by rfl

lemma threeBodyPairCoords_apply (q12 q23 q31 : Space3) (p : OrderedPair 3) :
    threeBodyPairCoords q12 q23 q31 p =
      if p = pair01 then q12 else if p = pair12 then q23 else -q31 := by rfl

@[simp]
lemma threeBodyPairCoords_pair01 (q12 q23 q31 : Space3) :
    threeBodyPairCoords q12 q23 q31 pair01 = q12 := by
  simp [threeBodyPairCoords_apply]

@[simp]
lemma threeBodyPairCoords_pair12 (q12 q23 q31 : Space3) :
    threeBodyPairCoords q12 q23 q31 pair12 = q23 := by
  simp [threeBodyPairCoords_apply, pair01_ne_pair12.symm]

@[simp]
lemma threeBodyPairCoords_pair02 (q12 q23 q31 : Space3) :
    threeBodyPairCoords q12 q23 q31 pair02 = -q31 := by
  simp [threeBodyPairCoords_apply, pair01_ne_pair02.symm, pair12_ne_pair02.symm]

lemma pairVec_threeBodyPairCoords_01 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 0 1 = q12 := by
  rw [pairVec_of_lt _ (by decide : (0 : Fin 3) < 1),
    show (⟨(0, 1), by decide⟩ : OrderedPair 3) = pair01 from Subtype.ext (by simp),
    threeBodyPairCoords_pair01]

lemma pairVec_threeBodyPairCoords_10 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 1 0 = -q12 := by
  rw [pairVec_swap, pairVec_threeBodyPairCoords_01]

lemma pairVec_threeBodyPairCoords_12 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 1 2 = q23 := by
  rw [pairVec_of_lt _ (by decide : (1 : Fin 3) < 2),
    show (⟨(1, 2), by decide⟩ : OrderedPair 3) = pair12 from Subtype.ext (by simp),
    threeBodyPairCoords_pair12]

lemma pairVec_threeBodyPairCoords_21 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 2 1 = -q23 := by
  rw [pairVec_swap, pairVec_threeBodyPairCoords_12]

lemma pairVec_threeBodyPairCoords_02 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 0 2 = -q31 := by
  rw [pairVec_of_lt _ (by decide : (0 : Fin 3) < 2),
    show (⟨(0, 2), by decide⟩ : OrderedPair 3) = pair02 from Subtype.ext (by simp),
    threeBodyPairCoords_pair02]

lemma pairVec_threeBodyPairCoords_20 (q12 q23 q31 : Space3) :
    pairVec (threeBodyPairCoords q12 q23 q31) 2 0 = q31 := by
  rw [pairVec_swap, pairVec_threeBodyPairCoords_02, neg_neg]

lemma posFromPair_threeBodyPairCoords_zero (m : Fin 3 → ℝ) (R q12 q23 q31 : Space3) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 0 =
      R + (m 1 / Dynamics.totalMass m) • q12 - (m 2 / Dynamics.totalMass m) • q31 := by
  rw [posFromPair_apply, Fin.sum_univ_three]
  simp only [pairVec_self, smul_zero, zero_add, pairVec_threeBodyPairCoords_01,
    pairVec_threeBodyPairCoords_02, smul_neg]
  abel

lemma posFromPair_threeBodyPairCoords_one (m : Fin 3 → ℝ) (R q12 q23 q31 : Space3) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 1 =
      R - (m 0 / Dynamics.totalMass m) • q12 + (m 2 / Dynamics.totalMass m) • q23 := by
  rw [posFromPair_apply, Fin.sum_univ_three]
  simp only [pairVec_self, smul_zero, add_zero, pairVec_threeBodyPairCoords_10,
    pairVec_threeBodyPairCoords_12, smul_neg]
  abel

lemma posFromPair_threeBodyPairCoords_two (m : Fin 3 → ℝ) (R q12 q23 q31 : Space3) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 2 =
      R + (m 0 / Dynamics.totalMass m) • q31 - (m 1 / Dynamics.totalMass m) • q23 := by
  rw [posFromPair_apply, Fin.sum_univ_three]
  simp only [pairVec_self, smul_zero, add_zero, pairVec_threeBodyPairCoords_20,
    pairVec_threeBodyPairCoords_21, smul_neg]
  abel

lemma posFromPair_threeBodyPairCoords_sub_01 {m : Fin 3 → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    (R : Space3) {q12 q23 q31 : Space3} (htri : q12 + q23 + q31 = 0) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 0 -
        posFromPair m R (threeBodyPairCoords q12 q23 q31) 1 =
      q12 := by
  have hq31 : q31 = -q12 - q23 := by
    rw [show -q12 - q23 = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]
  have h1 : (m 0 + m 1 + m 2) / Dynamics.totalMass m = 1 := by
    rw [← totalMass_fin_three m, div_self hm]
  rw [posFromPair_threeBodyPairCoords_zero, posFromPair_threeBodyPairCoords_one, hq31]
  simp only [smul_sub, smul_neg]
  calc
    _ = ((m 0 + m 1 + m 2) / Dynamics.totalMass m) • q12 := by
          simp only [add_div, add_smul]; abel
    _ = q12 := by rw [h1, one_smul]

lemma posFromPair_threeBodyPairCoords_sub_12 {m : Fin 3 → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    (R : Space3) {q12 q23 q31 : Space3} (htri : q12 + q23 + q31 = 0) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 1 -
        posFromPair m R (threeBodyPairCoords q12 q23 q31) 2 =
      q23 := by
  have hq31 : q31 = -q12 - q23 := by
    rw [show -q12 - q23 = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]
  have h1 : (m 0 + m 1 + m 2) / Dynamics.totalMass m = 1 := by
    rw [← totalMass_fin_three m, div_self hm]
  rw [posFromPair_threeBodyPairCoords_one, posFromPair_threeBodyPairCoords_two, hq31]
  simp only [smul_sub, smul_neg]
  calc
    _ = ((m 0 + m 1 + m 2) / Dynamics.totalMass m) • q23 := by
          simp only [add_div, add_smul]; abel
    _ = q23 := by rw [h1, one_smul]

lemma posFromPair_threeBodyPairCoords_sub_20 {m : Fin 3 → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    (R : Space3) {q12 q23 q31 : Space3} (htri : q12 + q23 + q31 = 0) :
    posFromPair m R (threeBodyPairCoords q12 q23 q31) 2 -
        posFromPair m R (threeBodyPairCoords q12 q23 q31) 0 =
      q31 := by
  have h01 := posFromPair_threeBodyPairCoords_sub_01 hm R htri
  have h12 := posFromPair_threeBodyPairCoords_sub_12 hm R htri
  calc
    _ = -((posFromPair m R (threeBodyPairCoords q12 q23 q31) 0 -
            posFromPair m R (threeBodyPairCoords q12 q23 q31) 1) +
          (posFromPair m R (threeBodyPairCoords q12 q23 q31) 1 -
            posFromPair m R (threeBodyPairCoords q12 q23 q31) 2)) := by abel
    _ = -(q12 + q23) := by rw [h01, h12]
    _ = q31 := by rw [show -(q12 + q23) = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]

lemma isCollisionFree_posFromPair_threeBodyPairCoords {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (R : Space3) {q12 q23 q31 : Space3}
    (hq12 : q12 ≠ 0) (hq23 : q23 ≠ 0) (hq31 : q31 ≠ 0) (htri : q12 + q23 + q31 = 0) :
    Dynamics.IsCollisionFree (posFromPair m R (threeBodyPairCoords q12 q23 q31)) := by
  rw [Dynamics.isCollisionFree_iff]
  have h01 := posFromPair_threeBodyPairCoords_sub_01 hm R htri
  have h12 := posFromPair_threeBodyPairCoords_sub_12 hm R htri
  have h20 := posFromPair_threeBodyPairCoords_sub_20 hm R htri
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp
  · exact False.elim (hab rfl)
  · exact sub_ne_zero.mp (h01.symm ▸ hq12)
  · exact sub_ne_zero.mp (by rw [← neg_sub, h20]; exact neg_ne_zero.mpr hq31)
  · exact sub_ne_zero.mp (by rw [← neg_sub, h01]; exact neg_ne_zero.mpr hq12)
  · exact False.elim (hab rfl)
  · exact sub_ne_zero.mp (h12.symm ▸ hq23)
  · exact sub_ne_zero.mp (h20.symm ▸ hq31)
  · exact sub_ne_zero.mp (by rw [← neg_sub, h12]; exact neg_ne_zero.mpr hq23)
  · exact False.elim (hab rfl)

/-! ### Section 3: Potential, equivalence with `Dynamics.powerLawGrad`, and conservation laws -/

/-- The pair-space three-body potential coincides with `-Dynamics.powerLawPotential n m r`
when `Dynamics.totalMass m ≠ 0`. -/
theorem threeBodyPotential_eq_neg_powerLawPotential (n : ℝ) {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r : Fin 3 → Space3) :
    -(Dynamics.totalMass m *
        (pairReducedMass m 0 1 / ‖r 0 - r 1‖ ^ n +
          pairReducedMass m 1 2 / ‖r 1 - r 2‖ ^ n +
          pairReducedMass m 2 0 / ‖r 2 - r 0‖ ^ n)) =
      -Dynamics.powerLawPotential n m r := by
  rw [powerLawPotential_fin_three, pairReducedMass_def, pairReducedMass_def, pairReducedMass_def,
    norm_sub_rev (r 2) (r 0)]
  congr 1
  field_simp [hm]
  ring

/-- **Configuration-to-pair-space ODE equivalence**: if `r : ℝ → Fin 3 → Space3` is
collision-free and differentiable on an open set `I`, and satisfies Newton's power-law equations
with acceleration `Dynamics.powerLawGrad n m (r t) k`, then the cyclic relative positions
$(q_{12}, q_{23}, q_{31})$ satisfy `IsThreeBodyPairSolution n m q12 q23 q31 I`. -/
theorem threeBodyPairSolution_of_powerLawGrad {n : ℝ} {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin 3 → Space3} {I : Set ℝ} (hI : IsOpen I)
    (hcf : ∀ t ∈ I, Dynamics.IsCollisionFree (r t))
    (hr_diff : ∀ t ∈ I, ∀ k : Fin 3, DifferentiableAt ℝ (fun u ↦ r u k) t)
    (hode : ∀ t ∈ I, ∀ k : Fin 3,
      HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s)
        (Dynamics.powerLawGrad n m (r t) k) t) :
    IsThreeBodyPairSolution n m
      (fun s ↦ r s 0 - r s 1) (fun s ↦ r s 1 - r s 2) (fun s ↦ r s 2 - r s 0) I := by
  rw [isThreeBodyPairSolution_iff]
  intro t ht
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm1 : m 1 ≠ 0 := (hm 1).ne'
  have hm2 : m 2 ≠ 0 := (hm 2).ne'
  have hM_eq : Dynamics.totalMass m = m 0 + m 1 + m 2 := totalMass_fin_three m
  have hderiv_sub : ∀ i j : Fin 3,
      HasDerivAt (deriv (fun s ↦ r s i - r s j))
        (Dynamics.powerLawGrad n m (r t) i - Dynamics.powerLawGrad n m (r t) j) t := by
    intro i j
    have hev : deriv (fun s ↦ r s i - r s j) =ᶠ[nhds t]
        fun s ↦ deriv (fun u ↦ r u i) s - deriv (fun u ↦ r u j) s := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact deriv_sub (hr_diff s hs i) (hr_diff s hs j)
    exact ((hode t ht i).sub (hode t ht j)).congr_of_eventuallyEq hev
  let q12 := r t 0 - r t 1
  let q23 := r t 1 - r t 2
  let q31 := r t 2 - r t 0
  have h10 : r t 1 - r t 0 = -q12 := by dsimp [q12]; abel
  have h21 : r t 2 - r t 1 = -q23 := by dsimp [q23]; abel
  have h02 : r t 0 - r t 2 = -q31 := by dsimp [q31]; abel
  have hn10 : ‖r t 1 - r t 0‖ = ‖q12‖ := norm_sub_rev (r t 1) (r t 0)
  have hn21 : ‖r t 2 - r t 1‖ = ‖q23‖ := norm_sub_rev (r t 2) (r t 1)
  have hn02 : ‖r t 0 - r t 2‖ = ‖q31‖ := norm_sub_rev (r t 0) (r t 2)
  have heq01 :
      Dynamics.powerLawGrad n m (r t) 0 - Dynamics.powerLawGrad n m (r t) 1 =
        -(n * Dynamics.totalMass m / ‖q12‖ ^ (n + 2)) • q12 +
          (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m q12 q23 q31 := by
    rw [powerLawGrad_fin_three n m (r t) (i := 0) (j := 1) (k := 2)
        (by ext u; fin_cases u <;> simp) (by decide),
      powerLawGrad_fin_three n m (r t) (i := 1) (j := 0) (k := 2)
        (by ext u; fin_cases u <;> simp) (by decide),
      inv_pairReducedMass_smul_threeBodyPhi n 0 1 2 hM hm0 hm1 rfl, hn10, hn02, h10, h21]
    exact grad_sub_eq_pair_rhs n (m 0) (m 1) (m 2) (Dynamics.totalMass m) hM_eq q12 q23 q31
  have heq12 :
      Dynamics.powerLawGrad n m (r t) 1 - Dynamics.powerLawGrad n m (r t) 2 =
        -(n * Dynamics.totalMass m / ‖q23‖ ^ (n + 2)) • q23 +
          (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m q12 q23 q31 := by
    rw [powerLawGrad_fin_three n m (r t) (i := 1) (j := 2) (k := 0)
        (by ext u; fin_cases u <;> simp) (by decide),
      powerLawGrad_fin_three n m (r t) (i := 2) (j := 1) (k := 0)
        (by ext u; fin_cases u <;> simp) (by decide),
      inv_pairReducedMass_smul_threeBodyPhi n 1 2 0 hM hm1 hm2 (by ring), hn21, hn10, h21, h02]
    exact (grad_sub_eq_pair_rhs n (m 1) (m 2) (m 0) (Dynamics.totalMass m)
      (by rw [hM_eq]; ring) q23 q31 q12).trans (by abel)
  have heq20 :
      Dynamics.powerLawGrad n m (r t) 2 - Dynamics.powerLawGrad n m (r t) 0 =
        -(n * Dynamics.totalMass m / ‖q31‖ ^ (n + 2)) • q31 +
          (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m q12 q23 q31 := by
    rw [powerLawGrad_fin_three n m (r t) (i := 2) (j := 0) (k := 1)
        (by ext u; fin_cases u <;> simp) (by decide),
      powerLawGrad_fin_three n m (r t) (i := 0) (j := 2) (k := 1)
        (by ext u; fin_cases u <;> simp) (by decide),
      inv_pairReducedMass_smul_threeBodyPhi n 2 0 1 hM hm2 hm0 (by ring), hn02, hn21, h02, h10]
    exact (grad_sub_eq_pair_rhs n (m 2) (m 0) (m 1) (Dynamics.totalMass m)
      (by rw [hM_eq]; ring) q31 q12 q23).trans (by abel)
  refine ⟨(hcf t ht).sub_ne_zero (by decide), (hcf t ht).sub_ne_zero (by decide),
    (hcf t ht).sub_ne_zero (by decide), by abel, (hr_diff t ht 0).sub (hr_diff t ht 1),
    (hr_diff t ht 1).sub (hr_diff t ht 2), (hr_diff t ht 2).sub (hr_diff t ht 0), ?_, ?_, ?_⟩
  · convert hderiv_sub 0 1 using 1; exact heq01.symm
  · convert hderiv_sub 1 2 using 1; exact heq12.symm
  · convert hderiv_sub 2 0 using 1; exact heq20.symm

/-- **Pair-space-to-configuration-space ODE equivalence**: given `IsThreeBodyPairSolution`
on an open set `I`, positive masses, and a center-of-mass curve `R` with zero acceleration at
`t ∈ I`, reconstructing particle positions via `posFromPair` yields a collision-free
configuration solving Newton's `Dynamics.powerLawGrad` equations at `t`. -/
theorem powerLawGrad_of_threeBodyPairSolution {n : ℝ} {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    {R : ℝ → Space3} (hR_diff : ∀ s ∈ I, DifferentiableAt ℝ R s)
    {t : ℝ} (ht : t ∈ I) (hR_accel : HasDerivAt (deriv R) 0 t) :
    let r : ℝ → Fin 3 → Space3 :=
      fun s ↦ posFromPair m (R s) (threeBodyPairCoords (q12 s) (q23 s) (q31 s))
    Dynamics.IsCollisionFree (r t) ∧
      ∀ k : Fin 3,
        HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s)
          (Dynamics.powerLawGrad n m (r t) k) t := by
  intro r
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, _, _, _, hq12_ode, hq23_ode, hq31_ode⟩ := hsol t ht
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm1 : m 1 ≠ 0 := (hm 1).ne'
  have hm2 : m 2 ≠ 0 := (hm 2).ne'
  have hd12 : ∀ s ∈ I, DifferentiableAt ℝ q12 s := fun s hs ↦ (hsol s hs).2.2.2.2.1
  have hd23 : ∀ s ∈ I, DifferentiableAt ℝ q23 s := fun s hs ↦ (hsol s hs).2.2.2.2.2.1
  have hd31 : ∀ s ∈ I, DifferentiableAt ℝ q31 s := fun s hs ↦ (hsol s hs).2.2.2.2.2.2.1
  have hr01 : r t 0 - r t 1 = q12 t := posFromPair_threeBodyPairCoords_sub_01 hM (R t) htri
  have hr12 : r t 1 - r t 2 = q23 t := posFromPair_threeBodyPairCoords_sub_12 hM (R t) htri
  have hr20 : r t 2 - r t 0 = q31 t := posFromPair_threeBodyPairCoords_sub_20 hM (R t) htri
  refine ⟨isCollisionFree_posFromPair_threeBodyPairCoords hM (R t) hq12_ne hq23_ne hq31_ne htri,
    fun k ↦ ?_⟩
  fin_cases k <;> dsimp
  · have hpos : (fun u ↦ r u 0) =
        fun u ↦ R u + (m 1 / Dynamics.totalMass m) • q12 u +
          (-(m 2 / Dynamics.totalMass m)) • q31 u := by
      funext u; dsimp only [r]
      rw [posFromPair_threeBodyPairCoords_zero, neg_smul, ← sub_eq_add_neg]
    have hderiv := hasDerivAt_deriv_add_smul_add_smul (m 1 / Dynamics.totalMass m)
      (-(m 2 / Dynamics.totalMass m)) hI ht hR_diff hd12 hd31 hR_accel hq12_ode hq31_ode
    rw [← hpos] at hderiv
    convert hderiv using 1
    rw [powerLawGrad_fin_three n m (r t) (i := 0) (j := 1) (k := 2)
        (by ext j; fin_cases j <;> simp) (by decide),
      norm_sub_rev (r t 0) (r t 2), hr01, hr20,
      show r t 1 - r t 0 = -(r t 0 - r t 1) by abel, hr01]
    exact (pair_accel_combine n (Dynamics.totalMass m) (m 1) (m 2) (pairReducedMass m 0 1)
      (pairReducedMass m 2 0) (m 0) (q12 t) (q31 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))
      hM (by rw [pairReducedMass_def]; field_simp [hM, hm0, hm1])
      (by rw [pairReducedMass_def]; field_simp [hM, hm0, hm2])).symm
  · have hpos : (fun u ↦ r u 1) =
        fun u ↦ R u + (m 2 / Dynamics.totalMass m) • q23 u +
          (-(m 0 / Dynamics.totalMass m)) • q12 u := by
      funext u; dsimp only [r]
      rw [posFromPair_threeBodyPairCoords_one, neg_smul]; abel
    have hderiv := hasDerivAt_deriv_add_smul_add_smul (m 2 / Dynamics.totalMass m)
      (-(m 0 / Dynamics.totalMass m)) hI ht hR_diff hd23 hd12 hR_accel hq23_ode hq12_ode
    rw [← hpos] at hderiv
    convert hderiv using 1
    rw [powerLawGrad_fin_three n m (r t) (i := 1) (j := 2) (k := 0)
        (by ext j; fin_cases j <;> simp) (by decide),
      norm_sub_rev (r t 1) (r t 0), hr12, hr01,
      show r t 2 - r t 1 = -(r t 1 - r t 2) by abel, hr12]
    exact (pair_accel_combine n (Dynamics.totalMass m) (m 2) (m 0) (pairReducedMass m 1 2)
      (pairReducedMass m 0 1) (m 1) (q23 t) (q12 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))
      hM (by rw [pairReducedMass_def]; field_simp [hM, hm1, hm2])
      (by rw [pairReducedMass_def]; field_simp [hM, hm0, hm1])).symm
  · have hpos : (fun u ↦ r u 2) =
        fun u ↦ R u + (m 0 / Dynamics.totalMass m) • q31 u +
          (-(m 1 / Dynamics.totalMass m)) • q23 u := by
      funext u; dsimp only [r]
      rw [posFromPair_threeBodyPairCoords_two, neg_smul, ← sub_eq_add_neg]
    have hderiv := hasDerivAt_deriv_add_smul_add_smul (m 0 / Dynamics.totalMass m)
      (-(m 1 / Dynamics.totalMass m)) hI ht hR_diff hd31 hd23 hR_accel hq31_ode hq23_ode
    rw [← hpos] at hderiv
    convert hderiv using 1
    rw [powerLawGrad_fin_three n m (r t) (i := 2) (j := 0) (k := 1)
        (by ext j; fin_cases j <;> simp) (by decide),
      norm_sub_rev (r t 2) (r t 1), hr20, hr12,
      show r t 0 - r t 2 = -(r t 2 - r t 0) by abel, hr20]
    exact (pair_accel_combine n (Dynamics.totalMass m) (m 0) (m 1) (pairReducedMass m 2 0)
      (pairReducedMass m 1 2) (m 2) (q31 t) (q23 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))
      hM (by rw [pairReducedMass_def]; field_simp [hM, hm2, hm0])
      (by rw [pairReducedMass_def]; field_simp [hM, hm1, hm2])).symm

/-- **Pair energy derivative identity** (Eq. `energycon`): along any curves satisfying the
three-body pair equations of motion at `t` (without assuming the triangle condition at `t`), the
derivative of `threeBodyPairEnergy` equals
$\langle \boldsymbol{\phi}, \dot{\mathbf{q}}_{12} + \dot{\mathbf{q}}_{23} +
\dot{\mathbf{q}}_{31} \rangle$. -/
theorem hasDerivAt_threeBodyPairEnergy_of_eq {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {t : ℝ}
    (hq12_ne : q12 t ≠ 0) (hq23_ne : q23 t ≠ 0) (hq31_ne : q31 t ≠ 0)
    (hq12_diff : DifferentiableAt ℝ q12 t)
    (hq23_diff : DifferentiableAt ℝ q23 t)
    (hq31_diff : DifferentiableAt ℝ q31 t)
    (hq12_ode : HasDerivAt (deriv q12)
      (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t +
        (pairReducedMass m 0 1)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t)
    (hq23_ode : HasDerivAt (deriv q23)
      (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t +
        (pairReducedMass m 1 2)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t)
    (hq31_ode : HasDerivAt (deriv q31)
      (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t +
        (pairReducedMass m 2 0)⁻¹ • threeBodyPhi n m (q12 t) (q23 t) (q31 t)) t) :
    HasDerivAt
      (fun s ↦ threeBodyPairEnergy n m (q12 s) (q23 s) (q31 s)
        (deriv q12 s) (deriv q23 s) (deriv q31 s))
      ⟪threeBodyPhi n m (q12 t) (q23 t) (q31 t),
        deriv q12 t + deriv q23 t + deriv q31 t⟫_ℝ t := by
  have he12 := hasDerivAt_pairEnergy_of_eq hq12_ne hq12_diff hq12_ode
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)
  have he23 := hasDerivAt_pairEnergy_of_eq hq23_ne hq23_diff hq23_ode
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)
  have he31 := hasDerivAt_pairEnergy_of_eq hq31_ne hq31_diff hq31_ode
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)
  have hsum := (he12.add he23).add he31
  simp only [threeBodyPairEnergy_def]
  convert hsum using 1
  rw [inner_add_right, inner_add_right]

/-- **Pair energy conservation**: along any `IsThreeBodyPairSolution` on an open
`OrdConnected` set `I`, `threeBodyPairEnergy` is constant on `I`. -/
theorem threeBodyPairEnergy_eq_const {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    ∃ E₀ : ℝ, ∀ t ∈ I,
      threeBodyPairEnergy n m (q12 t) (q23 t) (q31 t)
        (deriv q12 t) (deriv q23 t) (deriv q31 t) = E₀ := by
  rw [isThreeBodyPairSolution_iff] at hsol
  refine exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ ?_
  obtain ⟨hq12_ne, hq23_ne, hq31_ne, _, hd12, hd23, hd31, hode12, hode23, hode31⟩ := hsol t ht
  have he := hasDerivAt_threeBodyPairEnergy_of_eq hq12_ne hq23_ne hq31_ne
    hd12 hd23 hd31 hode12 hode23 hode31
  have hsum_zero : (fun s ↦ q12 s + q23 s + q31 s) =ᶠ[nhds t] fun _ ↦ (0 : Space3) := by
    filter_upwards [hIo.mem_nhds ht] with s hs
    exact (hsol s hs).2.2.2.1
  have hderiv_sum : HasDerivAt (fun s ↦ q12 s + q23 s + q31 s)
      (deriv q12 t + deriv q23 t + deriv q31 t) t :=
    (hd12.hasDerivAt.add hd23.hasDerivAt).add hd31.hasDerivAt
  have hderiv_zero : HasDerivAt (fun s ↦ q12 s + q23 s + q31 s) 0 t :=
    (hasDerivAt_const t (0 : Space3)).congr_of_eventuallyEq hsum_zero
  have hvel_zero : deriv q12 t + deriv q23 t + deriv q31 t = 0 :=
    hderiv_sum.unique hderiv_zero
  simpa [hvel_zero] using he

/-- **Configuration-space energy decomposition**: for `Dynamics.totalMass m ≠ 0`, the pair
energy equals the total configuration-space energy `configKineticEnergy m v -
Dynamics.powerLawPotential n m r` minus the center-of-mass kinetic energy. -/
theorem threeBodyPairEnergy_eq_configEnergy_sub_cm (n : ℝ) {m : Fin 3 → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r v : Fin 3 → Space3) :
    threeBodyPairEnergy n m (r 0 - r 1) (r 1 - r 2) (r 2 - r 0)
        (v 0 - v 1) (v 1 - v 2) (v 2 - v 0) =
      configKineticEnergy m v - Dynamics.powerLawPotential n m r -
        (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Dynamics.barycenter m v‖ ^ 2 := by
  rw [threeBodyPairEnergy_def, pairEnergy_def, pairEnergy_def, pairEnergy_def]
  have hpot :
      Dynamics.totalMass m * pairReducedMass m 0 1 / ‖r 0 - r 1‖ ^ n +
        Dynamics.totalMass m * pairReducedMass m 1 2 / ‖r 1 - r 2‖ ^ n +
        Dynamics.totalMass m * pairReducedMass m 2 0 / ‖r 2 - r 0‖ ^ n =
        Dynamics.powerLawPotential n m r := by
    have hpos := neg_inj.mp (threeBodyPotential_eq_neg_powerLawPotential n hm r)
    simpa only [mul_add, mul_div_assoc] using hpos
  have hkin :
      (1 / 2 : ℝ) * pairReducedMass m 0 1 * ‖v 0 - v 1‖ ^ 2 +
        (1 / 2 : ℝ) * pairReducedMass m 1 2 * ‖v 1 - v 2‖ ^ 2 +
        (1 / 2 : ℝ) * pairReducedMass m 2 0 * ‖v 2 - v 0‖ ^ 2 =
        configKineticEnergy m v -
          (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Dynamics.barycenter m v‖ ^ 2 := by
    rw [configKineticEnergy_eq_sum, Fin.sum_univ_three, Dynamics.barycenter_def,
      Fin.sum_univ_three, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow,
      sq_abs (Dynamics.totalMass m)]
    have hcm_sq :
        ‖m 0 • v 0 + m 1 • v 1 + m 2 • v 2‖ ^ 2 =
          m 0 ^ 2 * ‖v 0‖ ^ 2 + m 1 ^ 2 * ‖v 1‖ ^ 2 + m 2 ^ 2 * ‖v 2‖ ^ 2 +
            2 * m 0 * m 1 * ⟪v 0, v 1⟫_ℝ + 2 * m 1 * m 2 * ⟪v 1, v 2⟫_ℝ +
            2 * m 2 * m 0 * ⟪v 2, v 0⟫_ℝ := by
      rw [norm_add_sq_real, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_comm (v 0) (v 2)]
      ring
    rw [hcm_sq, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_comm (v 0) (v 2), pairReducedMass_def, pairReducedMass_def, pairReducedMass_def]
    have hM := totalMass_fin_three m
    field_simp [hm]
    rw [hM]
    ring
  linarith [hpot, hkin]

/-- Derivative of the pair angular momentum $\mathbf{L}_{12}$ along `IsThreeBodyPairSolution`
(Eq. `angulmomen`). -/
theorem hasDerivAt_pairAngMom_01 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ}
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s))
      (InnerProductGeometry.cross3 (q12 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))) t := by
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨_, _, _, _, hd12, _, _, hode12, _, _⟩ := hsol t ht
  exact hasDerivAt_pairAngMom_of_eq hd12 hode12
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)

/-- Derivative of the pair angular momentum $\mathbf{L}_{23}$ along `IsThreeBodyPairSolution`
(Eq. `angulmomen`). -/
theorem hasDerivAt_pairAngMom_12 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ}
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s))
      (InnerProductGeometry.cross3 (q23 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))) t := by
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨_, _, _, _, _, hd23, _, _, hode23, _⟩ := hsol t ht
  exact hasDerivAt_pairAngMom_of_eq hd23 hode23
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)

/-- Derivative of the pair angular momentum $\mathbf{L}_{31}$ along `IsThreeBodyPairSolution`
(Eq. `angulmomen`). -/
theorem hasDerivAt_pairAngMom_20 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ}
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s))
      (InnerProductGeometry.cross3 (q31 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t))) t := by
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨_, _, _, _, _, _, hd31, _, _, hode31⟩ := hsol t ht
  exact hasDerivAt_pairAngMom_of_eq hd31 hode31
    (fun h ↦ threeBodyPhi_eq_zero_of_pairReducedMass_eq_zero n h _ _ _)

/-- **Conservation of total pair angular momentum** (Eq. `totalang`): the derivative of
$\mathbf{L}_{12} + \mathbf{L}_{23} + \mathbf{L}_{31}$ vanishes identically by the triangle
condition $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$. -/
theorem hasDerivAt_totalPairAngMom {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ}
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦
      pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) +
        pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) +
        pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s)) 0 t := by
  have hsum := ((hasDerivAt_pairAngMom_01 hsol ht).add
    (hasDerivAt_pairAngMom_12 hsol ht)).add (hasDerivAt_pairAngMom_20 hsol ht)
  rw [isThreeBodyPairSolution_iff] at hsol
  obtain ⟨_, _, _, htri, _⟩ := hsol t ht
  convert hsum using 1
  rw [← InnerProductGeometry.cross3_add_left, ← InnerProductGeometry.cross3_add_left, htri,
    InnerProductGeometry.cross3_zero_left]

/-- Total pair angular momentum $\mathbf{L}_{12} + \mathbf{L}_{23} + \mathbf{L}_{31}$ is
constant along any `IsThreeBodyPairSolution` on an `OrdConnected` set `I`. -/
theorem totalPairAngMom_eq_const {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    ∃ L₀ : Space3, ∀ t ∈ I,
      pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) +
        pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) +
        pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₀ :=
  exists_const_of_ordConnected_of_hasDerivAt_zero hI
    fun _ ht ↦ hasDerivAt_totalPairAngMom hsol ht

/-- **Barycentric angular momentum identity**: when $\mathbf{R} = \mathrm{barycenter}\, m\, r
= 0$ (and $M \ne 0$), total pair angular momentum equals total standard angular momentum
$\sum_{p=1}^3 \mathbf{r}_p \times (m_p \mathbf{v}_p)$. -/
theorem totalPairAngMom_eq_barycentric {m : Fin 3 → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    {r : Fin 3 → Space3} (hb : Dynamics.barycenter m r = 0) (v : Fin 3 → Space3) :
    pairAngMom (pairReducedMass m 0 1) (r 0 - r 1) (v 0 - v 1) +
        pairAngMom (pairReducedMass m 1 2) (r 1 - r 2) (v 1 - v 2) +
        pairAngMom (pairReducedMass m 2 0) (r 2 - r 0) (v 2 - v 0) =
      ∑ p : Fin 3, InnerProductGeometry.cross3 (r p) (m p • v p) := by
  have hb_sum : m 0 • r 0 + m 1 • r 1 + m 2 • r 2 = 0 := by
    rw [Dynamics.barycenter_eq_zero_iff hm, Fin.sum_univ_three] at hb
    exact hb
  have hM := totalMass_fin_three m
  have hc0 : (pairReducedMass m 0 1) • (r 0 - r 1) - (pairReducedMass m 2 0) • (r 2 - r 0) =
      m 0 • r 0 := by
    rw [pairReducedMass_def, pairReducedMass_def]
    exact pairReducedMass_lincomb hm hM hb_sum
  have hc1 : (pairReducedMass m 1 2) • (r 1 - r 2) - (pairReducedMass m 0 1) • (r 0 - r 1) =
      m 1 • r 1 := by
    rw [pairReducedMass_def, pairReducedMass_def]
    exact pairReducedMass_lincomb hm (by rw [hM]; ring)
      (by rw [← hb_sum]; abel)
  have hc2 : (pairReducedMass m 2 0) • (r 2 - r 0) - (pairReducedMass m 1 2) • (r 1 - r 2) =
      m 2 • r 2 := by
    rw [pairReducedMass_def, pairReducedMass_def]
    exact pairReducedMass_lincomb hm (by rw [hM]; ring)
      (by rw [← hb_sum]; abel)
  simp only [pairAngMom_apply, InnerProductGeometry.cross3_sub_right, smul_sub]
  rw [← InnerProductGeometry.cross3_smul_left, ← InnerProductGeometry.cross3_smul_left,
    ← InnerProductGeometry.cross3_smul_left, ← InnerProductGeometry.cross3_smul_left,
    ← InnerProductGeometry.cross3_smul_left, ← InnerProductGeometry.cross3_smul_left]
  rw [Fin.sum_univ_three]
  have hsum_v :
      (InnerProductGeometry.cross3 (pairReducedMass m 0 1 • (r 0 - r 1)) (v 0) -
          InnerProductGeometry.cross3 (pairReducedMass m 0 1 • (r 0 - r 1)) (v 1)) +
        (InnerProductGeometry.cross3 (pairReducedMass m 1 2 • (r 1 - r 2)) (v 1) -
          InnerProductGeometry.cross3 (pairReducedMass m 1 2 • (r 1 - r 2)) (v 2)) +
        (InnerProductGeometry.cross3 (pairReducedMass m 2 0 • (r 2 - r 0)) (v 2) -
          InnerProductGeometry.cross3 (pairReducedMass m 2 0 • (r 2 - r 0)) (v 0)) =
      InnerProductGeometry.cross3
        (pairReducedMass m 0 1 • (r 0 - r 1) - pairReducedMass m 2 0 • (r 2 - r 0)) (v 0) +
      InnerProductGeometry.cross3
        (pairReducedMass m 1 2 • (r 1 - r 2) - pairReducedMass m 0 1 • (r 0 - r 1)) (v 1) +
      InnerProductGeometry.cross3
        (pairReducedMass m 2 0 • (r 2 - r 0) - pairReducedMass m 1 2 • (r 1 - r 2)) (v 2) := by
    simp only [InnerProductGeometry.cross3_sub_left]; abel
  rw [hsum_v, hc0, hc1, hc2, InnerProductGeometry.cross3_smul_left,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_left,
    ← InnerProductGeometry.cross3_smul_right, ← InnerProductGeometry.cross3_smul_right,
    ← InnerProductGeometry.cross3_smul_right]

/-- **General angular momentum decomposition**: for `Dynamics.totalMass m ≠ 0`, total
standard angular momentum decomposes into center-of-mass orbital angular momentum
$\mathbf{R} \times (M\mathbf{V})$ plus total pair angular momentum
$\sum_{[i,j]} \mathbf{L}_{ij}$. -/
theorem totalAngMom_eq_cm_add_totalPairAngMom {m : Fin 3 → ℝ} (hm : Dynamics.totalMass m ≠ 0)
    (r v : Fin 3 → Space3) :
    ∑ p : Fin 3, InnerProductGeometry.cross3 (r p) (m p • v p) =
      InnerProductGeometry.cross3 (Dynamics.barycenter m r)
          (Dynamics.totalMass m • Dynamics.barycenter m v) +
        (pairAngMom (pairReducedMass m 0 1) (r 0 - r 1) (v 0 - v 1) +
          pairAngMom (pairReducedMass m 1 2) (r 1 - r 2) (v 1 - v 2) +
          pairAngMom (pairReducedMass m 2 0) (r 2 - r 0) (v 2 - v 0)) := by
  let R := Dynamics.barycenter m r
  let V := Dynamics.barycenter m v
  let r' : Fin 3 → Space3 := fun p ↦ r p - R
  let v' : Fin 3 → Space3 := fun p ↦ v p - V
  have hb' : Dynamics.barycenter m r' = 0 := Dynamics.barycenter_sub_barycenter hm r
  have hpair :
      pairAngMom (pairReducedMass m 0 1) (r 0 - r 1) (v 0 - v 1) +
          pairAngMom (pairReducedMass m 1 2) (r 1 - r 2) (v 1 - v 2) +
          pairAngMom (pairReducedMass m 2 0) (r 2 - r 0) (v 2 - v 0) =
        ∑ p : Fin 3, InnerProductGeometry.cross3 (r' p) (m p • v' p) := by
    have h := totalPairAngMom_eq_barycentric hm hb' v'
    simpa only [r', v', sub_sub_sub_cancel_right] using h
  have hr_sum : m 0 • r' 0 + m 1 • r' 1 + m 2 • r' 2 = 0 := by
    have h := Dynamics.sum_smul_sub_barycenter hm r
    rw [Fin.sum_univ_three] at h
    exact h
  have hv_sum : m 0 • v' 0 + m 1 • v' 1 + m 2 • v' 2 = 0 := by
    have h := Dynamics.sum_smul_sub_barycenter hm v
    rw [Fin.sum_univ_three] at h
    exact h
  have hterm : ∀ p : Fin 3,
      InnerProductGeometry.cross3 (r p) (m p • v p) =
        m p • InnerProductGeometry.cross3 R V +
          InnerProductGeometry.cross3 R (m p • v' p) +
          InnerProductGeometry.cross3 (m p • r' p) V +
          InnerProductGeometry.cross3 (r' p) (m p • v' p) := by
    intro p
    have hrp : r p = R + r' p := (add_sub_cancel R (r p)).symm
    have hvp : m p • v p = m p • V + m p • v' p := by
      rw [← smul_add, add_sub_cancel]
    rw [hrp, hvp, InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
      InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_smul_right (m p) R V,
      InnerProductGeometry.cross3_smul_right (m p) (r' p) V,
      ← InnerProductGeometry.cross3_smul_left (m p) (r' p) V]
    abel
  rw [hpair]
  simp_rw [hterm]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h1 :
      m 0 • InnerProductGeometry.cross3 R V + m 1 • InnerProductGeometry.cross3 R V +
          m 2 • InnerProductGeometry.cross3 R V =
        InnerProductGeometry.cross3 R (Dynamics.totalMass m • V) := by
    rw [← add_smul, ← add_smul, ← totalMass_fin_three, InnerProductGeometry.cross3_smul_right]
  have h2 :
      InnerProductGeometry.cross3 R (m 0 • v' 0) +
          InnerProductGeometry.cross3 R (m 1 • v' 1) +
          InnerProductGeometry.cross3 R (m 2 • v' 2) = 0 := by
    rw [← InnerProductGeometry.cross3_add_right, ← InnerProductGeometry.cross3_add_right,
      hv_sum, InnerProductGeometry.cross3_zero_right]
  have h3 :
      InnerProductGeometry.cross3 (m 0 • r' 0) V +
          InnerProductGeometry.cross3 (m 1 • r' 1) V +
          InnerProductGeometry.cross3 (m 2 • r' 2) V = 0 := by
    rw [← InnerProductGeometry.cross3_add_left, ← InnerProductGeometry.cross3_add_left,
      hr_sum, InnerProductGeometry.cross3_zero_left]
  calc
    (m 0 • InnerProductGeometry.cross3 R V + InnerProductGeometry.cross3 R (m 0 • v' 0) +
        InnerProductGeometry.cross3 (m 0 • r' 0) V +
        InnerProductGeometry.cross3 (r' 0) (m 0 • v' 0)) +
      (m 1 • InnerProductGeometry.cross3 R V + InnerProductGeometry.cross3 R (m 1 • v' 1) +
        InnerProductGeometry.cross3 (m 1 • r' 1) V +
        InnerProductGeometry.cross3 (r' 1) (m 1 • v' 1)) +
      (m 2 • InnerProductGeometry.cross3 R V + InnerProductGeometry.cross3 R (m 2 • v' 2) +
        InnerProductGeometry.cross3 (m 2 • r' 2) V +
        InnerProductGeometry.cross3 (r' 2) (m 2 • v' 2))
      = (m 0 • InnerProductGeometry.cross3 R V + m 1 • InnerProductGeometry.cross3 R V +
          m 2 • InnerProductGeometry.cross3 R V) +
        (InnerProductGeometry.cross3 R (m 0 • v' 0) +
          InnerProductGeometry.cross3 R (m 1 • v' 1) +
          InnerProductGeometry.cross3 R (m 2 • v' 2)) +
        (InnerProductGeometry.cross3 (m 0 • r' 0) V +
          InnerProductGeometry.cross3 (m 1 • r' 1) V +
          InnerProductGeometry.cross3 (m 2 • r' 2) V) +
        (InnerProductGeometry.cross3 (r' 0) (m 0 • v' 0) +
          InnerProductGeometry.cross3 (r' 1) (m 1 • v' 1) +
          InnerProductGeometry.cross3 (r' 2) (m 2 • v' 2)) := by abel
    _ = InnerProductGeometry.cross3 R (Dynamics.totalMass m • V) +
        (InnerProductGeometry.cross3 (r' 0) (m 0 • v' 0) +
          InnerProductGeometry.cross3 (r' 1) (m 1 • v' 1) +
          InnerProductGeometry.cross3 (r' 2) (m 2 • v' 2)) := by
      rw [h1, h2, h3, add_zero, add_zero]

/-- **Conservation of total standard angular momentum**: along any collision-free
`Dynamics.powerLawGrad` trajectory on an open `OrdConnected` set `I` with positive masses,
total standard angular momentum $\sum_{p=1}^3 \mathbf{r}_p \times (m_p \dot{\mathbf{r}}_p)$ is
constant on `I`. -/
theorem totalAngMom_const_of_powerLawGrad {n : ℝ} {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {r : ℝ → Fin 3 → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hcf : ∀ t ∈ I, Dynamics.IsCollisionFree (r t))
    (hr_diff : ∀ t ∈ I, ∀ k : Fin 3, DifferentiableAt ℝ (fun u ↦ r u k) t)
    (hode : ∀ t ∈ I, ∀ k : Fin 3,
      HasDerivAt (fun s ↦ deriv (fun u ↦ r u k) s)
        (Dynamics.powerLawGrad n m (r t) k) t) :
    ∃ L_tot : Space3, ∀ t ∈ I,
      ∑ p : Fin 3, InnerProductGeometry.cross3 (r t p)
        (m p • deriv (fun s ↦ r s p) t) = L_tot := by
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by decide) hm
  have hsol := threeBodyPairSolution_of_powerLawGrad hm hIo hcf hr_diff hode
  obtain ⟨L_pair, hL_pair⟩ := totalPairAngMom_eq_const hIc hsol
  let R : ℝ → Space3 := fun s ↦ Dynamics.barycenter m (r s)
  let V : ℝ → Space3 := fun s ↦ Dynamics.barycenter m (fun p ↦ deriv (fun u ↦ r u p) s)
  have hR_eq : R = fun s ↦ (Dynamics.totalMass m)⁻¹ •
      (m 0 • r s 0 + m 1 • r s 1 + m 2 • r s 2) := by
    funext s; dsimp only [R]; rw [Dynamics.barycenter_def, Fin.sum_univ_three]
  have hV_eq : V = fun s ↦ (Dynamics.totalMass m)⁻¹ •
      (m 0 • deriv (fun u ↦ r u 0) s + m 1 • deriv (fun u ↦ r u 1) s +
        m 2 • deriv (fun u ↦ r u 2) s) := by
    funext s; dsimp only [V]; rw [Dynamics.barycenter_def, Fin.sum_univ_three]
  have hcm_deriv : ∀ t ∈ I,
      HasDerivAt (fun s ↦ InnerProductGeometry.cross3 (R s) (Dynamics.totalMass m • V s)) 0 t := by
    intro t ht
    have hR : HasDerivAt R (V t) t := by
      rw [hR_eq, hV_eq]
      exact ((((hr_diff t ht 0).hasDerivAt.const_smul (m 0)).add
        ((hr_diff t ht 1).hasDerivAt.const_smul (m 1))).add
        ((hr_diff t ht 2).hasDerivAt.const_smul (m 2))).const_smul (Dynamics.totalMass m)⁻¹
    have hV : HasDerivAt V 0 t := by
      rw [hV_eq]
      have hd := ((((hode t ht 0).const_smul (m 0)).add
        ((hode t ht 1).const_smul (m 1))).add
        ((hode t ht 2).const_smul (m 2))).const_smul (Dynamics.totalMass m)⁻¹
      have hsum := Dynamics.sum_smul_powerLawGrad n m (r t)
      rw [Fin.sum_univ_three] at hsum
      have hzero : (Dynamics.totalMass m)⁻¹ •
          (m 0 • Dynamics.powerLawGrad n m (r t) 0 +
            m 1 • Dynamics.powerLawGrad n m (r t) 1 +
            m 2 • Dynamics.powerLawGrad n m (r t) 2) = 0 := by
        rw [hsum, smul_zero]
      exact hzero ▸ hd
    have hcross := InnerProductGeometry.hasDerivAt_cross3 hR (hV.const_smul (Dynamics.totalMass m))
    have hcross_zero :
        InnerProductGeometry.cross3 (V t) ((Dynamics.totalMass m • V) t) +
          InnerProductGeometry.cross3 (R t) (Dynamics.totalMass m • (0 : Space3)) = 0 := by
      simp only [Pi.smul_apply, InnerProductGeometry.cross3_smul_right,
        InnerProductGeometry.cross3_self, smul_zero, zero_add,
        InnerProductGeometry.cross3_zero_right]
    exact hcross_zero ▸ hcross
  obtain ⟨L_cm, hL_cm⟩ := exists_const_of_ordConnected_of_hasDerivAt_zero hIc hcm_deriv
  refine ⟨L_cm + L_pair, fun t ht ↦ ?_⟩
  rw [totalAngMom_eq_cm_add_totalPairAngMom hM (r t) (fun p ↦ deriv (fun s ↦ r s p) t)]
  have h1 :
      InnerProductGeometry.cross3 (Dynamics.barycenter m (r t))
          (Dynamics.totalMass m • Dynamics.barycenter m (fun p ↦ deriv (fun s ↦ r s p) t)) =
        L_cm := hL_cm t ht
  have hd01 : deriv (fun s ↦ r s 0 - r s 1) t =
      deriv (fun s ↦ r s 0) t - deriv (fun s ↦ r s 1) t :=
    deriv_sub (hr_diff t ht 0) (hr_diff t ht 1)
  have hd12 : deriv (fun s ↦ r s 1 - r s 2) t =
      deriv (fun s ↦ r s 1) t - deriv (fun s ↦ r s 2) t :=
    deriv_sub (hr_diff t ht 1) (hr_diff t ht 2)
  have hd20 : deriv (fun s ↦ r s 2 - r s 0) t =
      deriv (fun s ↦ r s 2) t - deriv (fun s ↦ r s 0) t :=
    deriv_sub (hr_diff t ht 2) (hr_diff t ht 0)
  have h2 := hL_pair t ht
  rw [hd01, hd12, hd20] at h2
  rw [h1, h2]

/-! ### Section 4: Pair angular momenta conservation and the fundamental condition -/

/-- If $\mathbf{L}_{12}$ and $\mathbf{L}_{23}$ are constant along `IsThreeBodyPairSolution` on
an `OrdConnected` set `I`, then $\mathbf{L}_{31}$ is constant on `I`. -/
lemma pairAngMom_20_const_of_01_12 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h01 : ∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁)
    (h12 : ∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂) :
    ∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃ := by
  obtain ⟨L₀, hL₀⟩ := totalPairAngMom_eq_const hI hsol
  obtain ⟨c₁, hc₁⟩ := h01
  obtain ⟨c₂, hc₂⟩ := h12
  exact ⟨L₀ - c₁ - c₂, fun t ht ↦ by
    have h := hL₀ t ht; rw [hc₁ t ht, hc₂ t ht] at h; rw [← h]; abel⟩

/-- If $\mathbf{L}_{23}$ and $\mathbf{L}_{31}$ are constant along `IsThreeBodyPairSolution` on
an `OrdConnected` set `I`, then $\mathbf{L}_{12}$ is constant on `I`. -/
lemma pairAngMom_01_const_of_12_20 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h12 : ∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂)
    (h20 : ∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃) :
    ∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁ := by
  obtain ⟨L₀, hL₀⟩ := totalPairAngMom_eq_const hI hsol
  obtain ⟨c₂, hc₂⟩ := h12
  obtain ⟨c₃, hc₃⟩ := h20
  exact ⟨L₀ - c₂ - c₃, fun t ht ↦ by
    have h := hL₀ t ht; rw [hc₂ t ht, hc₃ t ht] at h; rw [← h]; abel⟩

/-- If $\mathbf{L}_{31}$ and $\mathbf{L}_{12}$ are constant along `IsThreeBodyPairSolution` on
an `OrdConnected` set `I`, then $\mathbf{L}_{23}$ is constant on `I`. -/
lemma pairAngMom_12_const_of_20_01 {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h20 : ∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃)
    (h01 : ∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁) :
    ∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂ := by
  obtain ⟨L₀, hL₀⟩ := totalPairAngMom_eq_const hI hsol
  obtain ⟨c₃, hc₃⟩ := h20
  obtain ⟨c₁, hc₁⟩ := h01
  exact ⟨L₀ - c₁ - c₃, fun t ht ↦ by
    have h := hL₀ t ht; rw [hc₁ t ht, hc₃ t ht] at h; rw [← h]; abel⟩

/-- **Two-implies-three pair angular momentum conservation**: if any two of $\mathbf{L}_{12}$,
$\mathbf{L}_{23}$, $\mathbf{L}_{31}$ are constant along `IsThreeBodyPairSolution` on an
`OrdConnected` set `I`, then all three are constant on `I`. -/
theorem third_pairAngMom_const_of_two {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (htwo :
      ((∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁) ∧
        (∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂)) ∨
      ((∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂) ∧
        (∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃)) ∨
      ((∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃) ∧
        (∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁))) :
    (∃ c₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = c₁) ∧
      (∃ c₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = c₂) ∧
      (∃ c₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = c₃) := by
  rcases htwo with ⟨h01, h12⟩ | ⟨h12, h20⟩ | ⟨h20, h01⟩
  · exact ⟨h01, h12, pairAngMom_20_const_of_01_12 hI hsol h01 h12⟩
  · exact ⟨pairAngMom_01_const_of_12_20 hI hsol h12 h20, h12, h20⟩
  · exact ⟨h01, pairAngMom_12_const_of_20_01 hI hsol h20 h01, h20⟩

private lemma pairAngMom_const_iff_of_hasDerivAt {L dL : ℝ → Space3} {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hderiv : ∀ t ∈ I, HasDerivAt L (dL t) t) :
    (∃ L₀ : Space3, ∀ t ∈ I, L t = L₀) ↔ ∀ t ∈ I, dL t = 0 := by
  constructor
  · rintro ⟨L₀, hL₀⟩ t ht
    have hev : L =ᶠ[nhds t] fun _ ↦ L₀ := by
      filter_upwards [hIo.mem_nhds ht] with s hs; exact hL₀ s hs
    exact (hderiv t ht).unique ((hasDerivAt_const t L₀).congr_of_eventuallyEq hev)
  · intro hzero
    exact exists_const_of_ordConnected_of_hasDerivAt_zero hIc fun t ht ↦ by
      simpa [hzero t ht] using hderiv t ht

/-- On an open `OrdConnected` set `I`, $\mathbf{L}_{12}$ is constant along
`IsThreeBodyPairSolution` if and only if $\mathbf{q}_{12}(t) \times \boldsymbol{\phi}(t) = 0$
for all $t \in I$. -/
theorem pairAngMom_01_const_iff {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    (∃ L₀ : Space3, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = L₀) ↔
      ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) =
        0 :=
  pairAngMom_const_iff_of_hasDerivAt hIo hIc fun _ ht ↦ hasDerivAt_pairAngMom_01 hsol ht

/-- On an open `OrdConnected` set `I`, $\mathbf{L}_{23}$ is constant along
`IsThreeBodyPairSolution` if and only if $\mathbf{q}_{23}(t) \times \boldsymbol{\phi}(t) = 0$
for all $t \in I$. -/
theorem pairAngMom_12_const_iff {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    (∃ L₀ : Space3, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = L₀) ↔
      ∀ t ∈ I, InnerProductGeometry.cross3 (q23 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) =
        0 :=
  pairAngMom_const_iff_of_hasDerivAt hIo hIc fun _ ht ↦ hasDerivAt_pairAngMom_12 hsol ht

/-- On an open `OrdConnected` set `I`, $\mathbf{L}_{31}$ is constant along
`IsThreeBodyPairSolution` if and only if $\mathbf{q}_{31}(t) \times \boldsymbol{\phi}(t) = 0$
for all $t \in I$. -/
theorem pairAngMom_20_const_iff {n : ℝ} {m : Fin 3 → ℝ}
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    (∃ L₀ : Space3, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₀) ↔
      ∀ t ∈ I, InnerProductGeometry.cross3 (q31 t) (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) =
        0 :=
  pairAngMom_const_iff_of_hasDerivAt hIo hIc fun _ ht ↦ hasDerivAt_pairAngMom_20 hsol ht

/-- Under the triangle condition $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$,
$\mathbf{q}_{23} \times \mathbf{q}_{31} = \mathbf{q}_{12} \times \mathbf{q}_{23}$. -/
lemma cross3_q23_q31_of_add_eq_zero {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) :
    InnerProductGeometry.cross3 q23 q31 = InnerProductGeometry.cross3 q12 q23 := by
  have hq31 : q31 = -q12 - q23 := by
    rw [show -q12 - q23 = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]
  rw [hq31, InnerProductGeometry.cross3_sub_right, InnerProductGeometry.cross3_self, sub_zero,
    InnerProductGeometry.cross3_neg_right, InnerProductGeometry.cross3_anticomm q23 q12, neg_neg]

/-- Under the triangle condition $\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$,
$\mathbf{q}_{31} \times \mathbf{q}_{12} = \mathbf{q}_{12} \times \mathbf{q}_{23}$. -/
lemma cross3_q31_q12_of_add_eq_zero {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) :
    InnerProductGeometry.cross3 q31 q12 = InnerProductGeometry.cross3 q12 q23 := by
  have hq31 : q31 = -q12 - q23 := by
    rw [show -q12 - q23 = q31 - (q12 + q23 + q31) by abel, htri, sub_zero]
  rw [hq31, InnerProductGeometry.cross3_sub_left, InnerProductGeometry.cross3_neg_left,
    InnerProductGeometry.cross3_self, neg_zero, zero_sub,
    InnerProductGeometry.cross3_anticomm q23 q12, neg_neg]

private lemma cross3_add_smul_of_add_eq_zero {c1 c2 c3 : ℝ} {u v w : Space3}
    (htri : u + v + w = 0) :
    InnerProductGeometry.cross3 u (c1 • u + c2 • v + c3 • w) =
      (c2 - c3) • InnerProductGeometry.cross3 u v := by
  have hw : w = -u - v := by
    rw [show -u - v = w - (u + v + w) by abel, htri, sub_zero]
  rw [hw, InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_self, smul_zero,
    zero_add, InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_sub_right, InnerProductGeometry.cross3_neg_right,
    InnerProductGeometry.cross3_self, neg_zero, zero_sub, smul_neg, ← sub_eq_add_neg,
    ← sub_smul]

/-- **Fundamental condition** (Eq. `fundcond`): under the triangle condition
$\mathbf{q}_{12} + \mathbf{q}_{23} + \mathbf{q}_{31} = 0$,
$\mathbf{q}_{12} \times \boldsymbol{\phi} =
n m_3 \mu_{12} (q_{23}^{-(n+2)} - q_{31}^{-(n+2)}) (\mathbf{q}_{12} \times \mathbf{q}_{23})$. -/
theorem cross3_q12_threeBodyPhi (n : ℝ) (m : Fin 3 → ℝ) {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) :
    InnerProductGeometry.cross3 q12 (threeBodyPhi n m q12 q23 q31) =
      (n * m 2 * pairReducedMass m 0 1 * (1 / ‖q23‖ ^ (n + 2) - 1 / ‖q31‖ ^ (n + 2))) •
        InnerProductGeometry.cross3 q12 q23 := by
  rw [threeBodyPhi_def, InnerProductGeometry.cross3_smul_right,
    cross3_add_smul_of_add_eq_zero htri, smul_smul]
  congr 1; rw [pairReducedMass_def]; ring

/-- Cyclic fundamental condition for $\mathbf{q}_{23} \times \boldsymbol{\phi}$. -/
theorem cross3_q23_threeBodyPhi (n : ℝ) (m : Fin 3 → ℝ) {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) :
    InnerProductGeometry.cross3 q23 (threeBodyPhi n m q12 q23 q31) =
      (n * m 0 * pairReducedMass m 1 2 * (1 / ‖q31‖ ^ (n + 2) - 1 / ‖q12‖ ^ (n + 2))) •
        InnerProductGeometry.cross3 q23 q31 := by
  rw [threeBodyPhi_def, InnerProductGeometry.cross3_smul_right,
    show (1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
        (1 / ‖q31‖ ^ (n + 2)) • q31 =
      (1 / ‖q23‖ ^ (n + 2)) • q23 + (1 / ‖q31‖ ^ (n + 2)) • q31 +
        (1 / ‖q12‖ ^ (n + 2)) • q12 by abel,
    cross3_add_smul_of_add_eq_zero (by rw [← htri]; abel), smul_smul]
  congr 1; rw [pairReducedMass_def]; ring

/-- Cyclic fundamental condition for $\mathbf{q}_{31} \times \boldsymbol{\phi}$. -/
theorem cross3_q31_threeBodyPhi (n : ℝ) (m : Fin 3 → ℝ) {q12 q23 q31 : Space3}
    (htri : q12 + q23 + q31 = 0) :
    InnerProductGeometry.cross3 q31 (threeBodyPhi n m q12 q23 q31) =
      (n * m 1 * pairReducedMass m 2 0 * (1 / ‖q12‖ ^ (n + 2) - 1 / ‖q23‖ ^ (n + 2))) •
        InnerProductGeometry.cross3 q31 q12 := by
  rw [threeBodyPhi_def, InnerProductGeometry.cross3_smul_right,
    show (1 / ‖q12‖ ^ (n + 2)) • q12 + (1 / ‖q23‖ ^ (n + 2)) • q23 +
        (1 / ‖q31‖ ^ (n + 2)) • q31 =
      (1 / ‖q31‖ ^ (n + 2)) • q31 + (1 / ‖q12‖ ^ (n + 2)) • q12 +
        (1 / ‖q23‖ ^ (n + 2)) • q23 by abel,
    cross3_add_smul_of_add_eq_zero (by rw [← htri]; abel), smul_smul]
  congr 1; rw [pairReducedMass_def]; ring

/-- **Equilateral / collinear dichotomy**: for $n > 0$, positive masses, and nonzero vectors
$\mathbf{q}_{12}, \mathbf{q}_{23}, \mathbf{q}_{31}$ satisfying the triangle condition, all three
cross products $\mathbf{q}_{ij} \times \boldsymbol{\phi}$ vanish simultaneously if and only if
either the triangle is equilateral ($\|\mathbf{q}_{12}\| = \|\mathbf{q}_{23}\| =
\|\mathbf{q}_{31}\|$) or the bodies are collinear ($\mathbf{q}_{12} \times \mathbf{q}_{23} = 0$).
-/
theorem cross3_threeBodyPhi_all_zero_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : Space3}
    (hq12 : q12 ≠ 0) (hq23 : q23 ≠ 0) (hq31 : q31 ≠ 0) (htri : q12 + q23 + q31 = 0) :
    (InnerProductGeometry.cross3 q12 (threeBodyPhi n m q12 q23 q31) = 0 ∧
        InnerProductGeometry.cross3 q23 (threeBodyPhi n m q12 q23 q31) = 0 ∧
        InnerProductGeometry.cross3 q31 (threeBodyPhi n m q12 q23 q31) = 0) ↔
      ((‖q12‖ = ‖q23‖ ∧ ‖q23‖ = ‖q31‖) ∨ InnerProductGeometry.cross3 q12 q23 = 0) := by
  have hM : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hc12 : n * m 2 * pairReducedMass m 0 1 ≠ 0 :=
    (mul_pos (mul_pos hn (hm 2)) (pairReducedMass_pos hm hM 0 1)).ne'
  have hc23 : n * m 0 * pairReducedMass m 1 2 ≠ 0 :=
    (mul_pos (mul_pos hn (hm 0)) (pairReducedMass_pos hm hM 1 2)).ne'
  have hc31 : n * m 1 * pairReducedMass m 2 0 ≠ 0 :=
    (mul_pos (mul_pos hn (hm 1)) (pairReducedMass_pos hm hM 2 0)).ne'
  have hinv_eq : ∀ {x y : Space3}, x ≠ 0 → y ≠ 0 →
      (1 / ‖x‖ ^ (n + 2) - 1 / ‖y‖ ^ (n + 2) = 0 ↔ ‖x‖ = ‖y‖) := by
    intro x y hx hy
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hexp : n + 2 ≠ 0 := by linarith
    rw [sub_eq_zero, one_div, one_div, inv_inj, Real.rpow_left_inj hxp.le hyp.le hexp]
  rw [cross3_q12_threeBodyPhi n m htri, cross3_q23_threeBodyPhi n m htri,
    cross3_q31_threeBodyPhi n m htri, cross3_q23_q31_of_add_eq_zero htri,
    cross3_q31_q12_of_add_eq_zero htri]
  simp only [smul_eq_zero, mul_eq_zero, hc12, hc23, hc31, false_or,
    hinv_eq hq23 hq31, hinv_eq hq31 hq12, hinv_eq hq12 hq23]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hcol : InnerProductGeometry.cross3 q12 q23 = 0
    · exact Or.inr hcol
    · exact Or.inl ⟨h3.resolve_right hcol, h1.resolve_right hcol⟩
  · rintro (⟨h12, h23⟩ | hcol)
    · exact ⟨Or.inl h23, Or.inl (h12.trans h23).symm, Or.inl h12⟩
    · exact ⟨Or.inr hcol, Or.inr hcol, Or.inr hcol⟩

end Papers.arxiv_2410_14737

end
