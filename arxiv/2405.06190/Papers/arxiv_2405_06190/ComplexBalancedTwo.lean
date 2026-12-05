module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Papers.arxiv_2405_06190.DeformationRetract
public import Papers.arxiv_2405_06190.NilpotentTopology

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2405_06190.SubmanifoldPushoff
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Third Homotopy Group Discrepancy Between $\mathcal{U}\mathcal{N}_2$ and $\mathcal{U}\mathcal{B}_2$

This module establishes the $d = 2$ complex statement counterexample for §4.3
(`thm:topology_balanced_graphs`, `main.tex:884-890`) of Needham and Shonkwiler,
*Geometric Approaches to Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`),
under standard Lean axioms.

Specifically:
1. Over $\mathbb{C}$ at $d = 2$, $A \in M_2(\mathbb{C})$ is nilpotent iff $\mathrm{tr}(A) = 0$ and
   $\det(A) = 0$, giving a retraction-section pair between $\mathcal{M}_2$ and
   $S^3 \subset \mathbb{R}^4$. Transporting $\pi_3(S^3) \ne 0$ along
   $\mathcal{U}\mathcal{N}_2 \simeq_{\mathrm{h}} \mathcal{M}_2$ proves
   $\pi_3(\mathcal{U}\mathcal{N}_2, x_0)$ is nontrivial for every basepoint
   $x_0 \in \mathcal{U}\mathcal{N}_2$.
2. By contrast, $\mathcal{U}\mathcal{B}_2 = \{A \in M_2(\mathbb{C}) \mid \|A\|_{\mathrm{F}} = 1,\;
   \|A_{0,1}\| = \|A_{1,0}\|\} \cong S^3 \ast T^2$ is path-connected and satisfies
   $\pi_3(\mathcal{U}\mathcal{B}_2, x) = 0$ for every basepoint $x \in \mathcal{U}\mathcal{B}_2$:
   every $3$-loop based at $E_{0,0}$ can be pushed off the real-codimension-$4$ diagonal-zero locus
   $\{A_{0,0} = A_{1,1} = 0\}$ relative to $\partial I^3$ via `countable_plaque_pushoff`, deformed
   onto unit-norm diagonal matrices, and contracted through the closed $4$-ball.

## Main declarations

* `mem_unitBalancedMatrices_two_iff`: algebraic entrywise characterization of
  $\mathcal{U}\mathcal{B}_2$.
* `nontrivial_pi3_unitNormalMatrices_two`, `exists_nontrivial_pi3_unitNormalMatrices_two`:
  nontriviality of $\pi_3(\mathcal{U}\mathcal{N}_2, x_0)$.
* `pathConnectedSpace_unitBalancedMatrices_two`: path-connectedness of $\mathcal{U}\mathcal{B}_2$.
* `subsingleton_pi3_unitBalancedMatrices_two`: triviality of $\pi_3(\mathcal{U}\mathcal{B}_2, x)$.

## Source correspondence

* §4.3 (`thm:topology_balanced_graphs`, `main.tex:884-890`): complex $d = 2$ homotopy-group
  obstruction distinguishing $\mathcal{U}\mathcal{N}_2$ from unrestricted
  $\mathcal{U}\mathcal{B}_2$.

## Formalization Notes

See `README.md#formalization-notes` §2: `thm:topology_balanced_graphs` (`main.tex:884-890`)
states $\mathcal{U}\mathcal{N}_d \simeq \mathcal{U}\mathcal{B}_d$, which fails at $d = 2$ because
$\pi_3(\mathcal{U}\mathcal{N}_2)$ is nontrivial while $\pi_3(\mathcal{U}\mathcal{B}_2)$ is trivial
(`not_homotopyEquiv_unitNormal_unitBalanced_two` in `BalancedGraphTopology.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix Metric Set Topology unitInterval
open scoped ContinuousMap Matrix.Norms.Frobenius Topology unitInterval

/-! ### Helper Constructors and Algebraic Characterizations for $2 \times 2$ Complex Matrices -/

section Helpers

private def cmat2 (a b c e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else e)

private lemma continuous_cmat2 {α : Type*} [TopologicalSpace α] {fa fb fc fe : α → ℂ}
    (ha : Continuous fa) (hb : Continuous fb) (hc : Continuous fc) (he : Continuous fe) :
    Continuous fun x ↦ cmat2 (fa x) (fb x) (fc x) (fe x) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [cmat2]
  · exact ha
  · exact hb
  · exact hc
  · exact he

private lemma cmat2_self (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cmat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cmat2]

private lemma complex_frobenius_norm_eq_one_iff_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖ = 1 ↔ ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 = 1 := by
  have hsq : ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Complex.normSq_eq_norm_sq]
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ (sq_eq_sq₀ (norm_nonneg A) zero_le_one).mp (by simpa using h)⟩

/-- Algebraic characterization of $2 \times 2$ complex unit-norm balanced matrices:
$A \in \mathcal{U}\mathcal{B}_2$ iff the squared moduli of its four entries sum to $1$ and
$\|A_{0,1}\|^2 = \|A_{1,0}\|^2$. -/
theorem mem_unitBalancedMatrices_two_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ unitBalancedMatrices 2 ↔
      ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 = 1 ∧
        ‖A 0 1‖ ^ 2 = ‖A 1 0‖ ^ 2 := by
  rw [mem_unitBalancedMatrices_iff, ← mem_balancedMatrices_iff, mem_balancedMatrices_iff_forall,
    complex_frobenius_norm_eq_one_iff_sum, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two]
  constructor
  · rintro ⟨hnorm, h0, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hnorm, hbc⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma isNilpotent_complex_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsNilpotent A ↔ A.trace = 0 ∧ A.det = 0 := by
  rw [isNilpotent_iff_pow_eq_zero]
  have htr : A.trace = A 0 0 + A 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  constructor
  · intro hA2
    have h00 : (A ^ 2) 0 0 = 0 := by rw [hA2]; rfl
    have h01 : (A ^ 2) 0 1 = 0 := by rw [hA2]; rfl
    have h11 : (A ^ 2) 1 1 = 0 := by rw [hA2]; rfl
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    have hdet0 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
      by_cases hb : A 0 1 = 0
      · rw [hb, zero_mul, add_zero] at h00
        rw [hb, mul_zero, zero_add] at h11
        have ha : A 0 0 = 0 := sq_eq_zero_iff.mp (by linear_combination h00)
        have he : A 1 1 = 0 := sq_eq_zero_iff.mp (by linear_combination h11)
        simp [ha, he, hb]
      · have hprod : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination h01
        have hsum : A 0 0 + A 1 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hb
        linear_combination A 0 0 * hsum - h00
    have htr_sq : (A 0 0 + A 1 1) ^ 2 = 0 := by
      linear_combination h00 + h11 + 2 * hdet0
    exact ⟨htr.trans (sq_eq_zero_iff.mp htr_sq), hdet.trans hdet0⟩
  · rintro ⟨htr0, hdet0⟩
    rw [htr] at htr0
    rw [hdet] at hdet0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply]
    · linear_combination A 0 0 * htr0 - hdet0
    · linear_combination A 0 1 * htr0
    · linear_combination A 1 0 * htr0
    · linear_combination A 1 1 * htr0 - hdet0

end Helpers

/-! ### Part 1: Nontriviality of $\pi_3(\mathcal{U}\mathcal{N}_2)$ via $S^3$ Retraction-Section -/

section UnitNormalTwoPi3

private def traceDetVec (A : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k : Fin 4 ↦
    match k with
    | ⟨0, _⟩ => A.trace.re
    | ⟨1, _⟩ => A.trace.im
    | ⟨2, _⟩ => A.det.re
    | ⟨3, _⟩ => A.det.im

private lemma continuous_traceDetVec : Continuous traceDetVec := by
  have htr : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A.trace := by
    have h00 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0 :=
      (continuous_apply 0).comp (continuous_apply 0)
    have h11 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1 :=
      (continuous_apply 1).comp (continuous_apply 1)
    exact (h00.add h11).congr fun A ↦ by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A.det :=
    Continuous.matrix_det continuous_id
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact Complex.continuous_re.comp htr
  · exact Complex.continuous_im.comp htr
  · exact Complex.continuous_re.comp hdet
  · exact Complex.continuous_im.comp hdet

private lemma traceDetVec_ne_zero_of_mem_nonNilpotent {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ nonNilpotentMatrices 2) :
    traceDetVec A ≠ 0 := by
  intro h0
  apply hA
  rw [mem_nilpotentMatrices_iff, isNilpotent_complex_fin_two_iff]
  have hk (k : Fin 4) : (traceDetVec A).ofLp k = 0 := by
    rw [h0]
    rfl
  exact ⟨Complex.ext (hk 0) (hk 1), Complex.ext (hk 2) (hk 3)⟩

private def nonNilpotentTwoRetract :
    C(↥(nonNilpotentMatrices 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  { toFun := fun x ↦
      ⟨‖traceDetVec x.1‖⁻¹ • traceDetVec x.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (traceDetVec_ne_zero_of_mem_nonNilpotent x.2))]⟩
    continuous_toFun := by
      have hv : Continuous fun x : ↥(nonNilpotentMatrices 2) ↦ traceDetVec x.1 :=
        continuous_traceDetVec.comp continuous_subtype_val
      have hnv : ∀ x : ↥(nonNilpotentMatrices 2), ‖traceDetVec x.1‖ ≠ 0 := fun x ↦
        norm_ne_zero_iff.mpr (traceDetVec_ne_zero_of_mem_nonNilpotent x.2)
      exact ((hv.norm.inv₀ hnv).smul hv).subtype_mk _ }

private def companionMat (v : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  cmat2 ((v.ofLp 0 : ℂ) + (v.ofLp 1 : ℂ) * Complex.I) 1
    (-((v.ofLp 2 : ℂ) + (v.ofLp 3 : ℂ) * Complex.I)) 0

private lemma continuous_companionMat : Continuous companionMat := by
  have hc (k : Fin 4) : Continuous fun v : EuclideanSpace ℝ (Fin 4) ↦ (v.ofLp k : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
  exact continuous_cmat2 ((hc 0).add ((hc 1).mul continuous_const)) continuous_const
    (((hc 2).add ((hc 3).mul continuous_const)).neg) continuous_const

private lemma traceDetVec_companionMat (v : EuclideanSpace ℝ (Fin 4)) :
    traceDetVec (companionMat v) = v := by
  have htr : (companionMat v).trace = (v.ofLp 0 : ℂ) + (v.ofLp 1 : ℂ) * Complex.I := by
    simp [companionMat, cmat2, Matrix.trace, Fin.sum_univ_two]
  have hdet : (companionMat v).det = (v.ofLp 2 : ℂ) + (v.ofLp 3 : ℂ) * Complex.I := by
    simp [companionMat, cmat2, Matrix.det_fin_two]
  ext k
  fin_cases k <;> simp [traceDetVec, htr, hdet]

private lemma companionMat_mem_nonNilpotent
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    companionMat z.1 ∈ nonNilpotentMatrices 2 := by
  rw [mem_nonNilpotentMatrices_iff]
  intro hnil
  have hmem : companionMat z.1 ∈ nilpotentMatrices 2 := hnil
  rw [mem_nilpotentMatrices_iff, isNilpotent_complex_fin_two_iff] at hmem
  have hzero : traceDetVec (companionMat z.1) = 0 := by
    ext k
    fin_cases k <;> simp [traceDetVec, hmem.1, hmem.2]
  rw [traceDetVec_companionMat] at hzero
  have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  rw [hzero, norm_zero] at h1
  exact zero_ne_one h1

private def companionSection :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ↥(nonNilpotentMatrices 2)) :=
  ⟨fun z ↦ ⟨companionMat z.1, companionMat_mem_nonNilpotent z⟩,
    (continuous_companionMat.comp continuous_subtype_val).subtype_mk companionMat_mem_nonNilpotent⟩

private lemma nonNilpotentTwoRetract_comp_companionSection :
    nonNilpotentTwoRetract.comp companionSection =
      ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  ext z : 1
  apply Subtype.ext
  change ‖traceDetVec (companionMat z.1)‖⁻¹ • traceDetVec (companionMat z.1) = z.1
  rw [traceDetVec_companionMat, mem_sphere_zero_iff_norm.mp z.2, inv_one, one_smul]

private def sphere4Base : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 fun k : Fin 4 ↦ if k = 0 then 1 else 0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp⟩

/-- **Nontriviality of $\pi_3(\mathcal{U}\mathcal{N}_2)$**: for every basepoint
$x \in \mathcal{U}\mathcal{N}_2$, the third homotopy group $\pi_3(\mathcal{U}\mathcal{N}_2, x)$ is
nontrivial. -/
theorem nontrivial_pi3_unitNormalMatrices_two (x : ↥(unitNormalMatrices 2)) :
    Nontrivial (π_ 3 ↥(unitNormalMatrices 2) x) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 1 + 3 := by
    simp [finrank_euclideanSpace]
  have _ : Nontrivial (π_ 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) sphere4Base) :=
    TauCeti.nontrivial_homotopyGroup_sphere (n := 1) hfin sphere4Base
  let m₀ : ↥(nonNilpotentMatrices 2) := companionSection sphere4Base
  have hr₀ : nonNilpotentTwoRetract m₀ = sphere4Base :=
    ContinuousMap.congr_fun nonNilpotentTwoRetract_comp_companionSection sphere4Base
  have hleft : Function.LeftInverse
      (HomotopyGroup.map (N := Fin 3) nonNilpotentTwoRetract hr₀)
      (HomotopyGroup.map (N := Fin 3) companionSection rfl) :=
    HomotopyGroup.map_map_of_comp_eq_id nonNilpotentTwoRetract companionSection rfl hr₀
      nonNilpotentTwoRetract_comp_companionSection
  have hm₀_nt : Nontrivial (HomotopyGroup (Fin 3) ↥(nonNilpotentMatrices 2) m₀) :=
    hleft.injective.nontrivial
  let e := (unitNormalHomotopyEquivNonNilpotent 2).symm
  let x₀ : ↥(unitNormalMatrices 2) := e.toFun m₀
  have hx₀_nt : Nontrivial (HomotopyGroup (Fin 3) ↥(unitNormalMatrices 2) x₀) :=
    @Function.Injective.nontrivial _ _ hm₀_nt _
      (HomotopyGroup.equivOfHomotopyEquiv (N := Fin 3) e m₀).injective
  have hPC : PathConnectedSpace ↥(unitNormalMatrices 2) :=
    unitNormalMatrices_pathConnectedSpace (by decide)
  let γ : Path x₀ x := (hPC.joined x₀ x).somePath
  exact @Function.Injective.nontrivial _ _ hx₀_nt _
    (TauCeti.homotopyGroupEquivOfPath (N := Fin 3) γ).injective

/-- Existence of a basepoint in $\mathcal{U}\mathcal{N}_2$ with nontrivial $\pi_3$. -/
theorem exists_nontrivial_pi3_unitNormalMatrices_two :
    ∃ x₀ : ↥(unitNormalMatrices 2), Nontrivial (π_ 3 ↥(unitNormalMatrices 2) x₀) := by
  have hPC : PathConnectedSpace ↥(unitNormalMatrices 2) :=
    unitNormalMatrices_pathConnectedSpace (by decide)
  obtain ⟨x₀⟩ := hPC.nonempty
  exact ⟨x₀, nontrivial_pi3_unitNormalMatrices_two x₀⟩

end UnitNormalTwoPi3

/-! ### Part 2: Path-Connectedness and Vanishing $\pi_3$ of $\mathcal{U}\mathcal{B}_2$ -/

section UnitBalancedTwoPi3

private abbrev UB2 : Type := ↥(unitBalancedMatrices 2)

private lemma continuous_entry_ub2 (i j : Fin 2) :
    Continuous fun x : UB2 ↦ x.1 i j := by
  have hm : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact hm.comp continuous_subtype_val

private def ub2Base : UB2 :=
  ⟨cmat2 1 0 0 0, by
    rw [mem_unitBalancedMatrices_two_iff]
    simp [cmat2]⟩

private def diagVec (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  fun k ↦
    match k with
    | ⟨0, _⟩ => (A 0 0).re
    | ⟨1, _⟩ => (A 0 0).im
    | ⟨2, _⟩ => (A 1 1).re
    | ⟨3, _⟩ => (A 1 1).im

private lemma continuous_diagVec : Continuous diagVec := by
  have h00 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h11 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1 :=
    (continuous_apply 1).comp (continuous_apply 1)
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact Complex.continuous_re.comp h00
  · exact Complex.continuous_im.comp h00
  · exact Complex.continuous_re.comp h11
  · exact Complex.continuous_im.comp h11

private def vecSqSum (v : Fin 4 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

private lemma continuous_vecSqSum : Continuous vecSqSum := by
  have hc (k : Fin 4) : Continuous fun v : Fin 4 → ℝ ↦ v k ^ 2 := (continuous_apply k).pow 2
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

private lemma vecSqSum_nonneg (v : Fin 4 → ℝ) : 0 ≤ vecSqSum v := by
  dsimp [vecSqSum]
  positivity

private lemma vecSqSum_pos_of_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < vecSqSum v := by
  by_contra hle
  have h0 : vecSqSum v = 0 := le_antisymm (not_lt.mp hle) (vecSqSum_nonneg v)
  dsimp [vecSqSum] at h0
  have hv0 : v 0 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv1 : v 1 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv2 : v 2 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv3 : v 3 = 0 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  apply hv
  ext k
  fin_cases k
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

private lemma vecSqSum_smul (c : ℝ) (v : Fin 4 → ℝ) :
    vecSqSum (c • v) = c ^ 2 * vecSqSum v := by
  dsimp [vecSqSum]
  ring

private lemma complex_norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma vecSqSum_diagVec (A : Matrix (Fin 2) (Fin 2) ℂ) :
    vecSqSum (diagVec A) = ‖A 0 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
  rw [complex_norm_sq_eq_re_im, complex_norm_sq_eq_re_im]
  dsimp [vecSqSum, diagVec]
  ring

private def ballLiftMat (u w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let β : ℝ := Real.sqrt ((1 - ‖u‖ ^ 2 - ‖w‖ ^ 2) / 2)
  cmat2 u (β : ℂ) (β : ℂ) w

private lemma continuous_ballLiftMat {α : Type*} [TopologicalSpace α] {fu fw : α → ℂ}
    (hu : Continuous fu) (hw : Continuous fw) :
    Continuous fun x ↦ ballLiftMat (fu x) (fw x) := by
  have hβ : Continuous fun x ↦
      ((Real.sqrt ((1 - ‖fu x‖ ^ 2 - ‖fw x‖ ^ 2) / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (((continuous_const.sub (hu.norm.pow 2)).sub (hw.norm.pow 2)).div_const 2))
  exact continuous_cmat2 hu hβ hβ hw

private lemma ballLiftMat_mem_ub2 {u w : ℂ} (huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ 1) :
    ballLiftMat u w ∈ unitBalancedMatrices 2 := by
  rw [mem_unitBalancedMatrices_two_iff]
  dsimp only [ballLiftMat, cmat2, Matrix.of_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ (1 - ‖u‖ ^ 2 - ‖w‖ ^ 2) / 2 := by linarith
  rw [Real.sq_sqrt hnonneg]
  exact ⟨by linarith, trivial⟩

private lemma ballLiftMat_of_norm_sq_eq_one {u w : ℂ} (huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    ballLiftMat u w = cmat2 u 0 0 w := by
  have h0 : (1 - ‖u‖ ^ 2 - ‖w‖ ^ 2) / 2 = 0 := by linarith
  simp [ballLiftMat, h0]

private lemma ballLift_convex_norm_le_one {u w : ℂ} (huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1) (s : I) :
    ‖(1 - (s : ℝ)) • u + (s : ℝ) • (1 : ℂ)‖ ^ 2 + ‖(1 - (s : ℝ)) • w‖ ^ 2 ≤ 1 := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hu_re_le : u.re ≤ 1 := by
    have h1 : u.re ^ 2 ≤ 1 := by
      nlinarith [huw, complex_norm_sq_eq_re_im u, sq_nonneg u.im, sq_nonneg ‖w‖]
    nlinarith [sq_nonneg (u.re - 1)]
  have hsum_eq :
      ‖(1 - (s : ℝ)) • u + (s : ℝ) • (1 : ℂ)‖ ^ 2 + ‖(1 - (s : ℝ)) • w‖ ^ 2 =
        (1 - (s : ℝ)) ^ 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) +
          2 * (s : ℝ) * (1 - (s : ℝ)) * u.re + (s : ℝ) ^ 2 := by
    rw [complex_norm_sq_eq_re_im, complex_norm_sq_eq_re_im, complex_norm_sq_eq_re_im u,
      complex_norm_sq_eq_re_im w]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_one, Complex.add_im, Complex.mul_im, add_zero]
    ring
  rw [hsum_eq, huw]
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]

private lemma joined_ub2_to_base (x : UB2) : Joined x ub2Base := by
  obtain ⟨hnorm, hbc⟩ := mem_unitBalancedMatrices_two_iff.mp x.2
  by_cases hdiag : ‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2 = 0
  · have ha_norm : ‖x.1 0 0‖ = 0 := by
      nlinarith [sq_nonneg ‖x.1 0 0‖, sq_nonneg ‖x.1 1 1‖, norm_nonneg (x.1 0 0)]
    have he_norm : ‖x.1 1 1‖ = 0 := by
      nlinarith [sq_nonneg ‖x.1 0 0‖, sq_nonneg ‖x.1 1 1‖, norm_nonneg (x.1 1 1)]
    have ha0 : x.1 0 0 = 0 := norm_eq_zero.mp ha_norm
    have he0 : x.1 1 1 = 0 := norm_eq_zero.mp he_norm
    have hbc_sum : ‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2 = 1 := by linarith
    let γMat : I → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
      cmat2 (s : ℝ) (Real.sqrt (1 - (s : ℝ) ^ 2) • x.1 0 1)
        (Real.sqrt (1 - (s : ℝ) ^ 2) • x.1 1 0) 0
    have hγ_cont : Continuous γMat := by
      have hs : Continuous fun s : I ↦ (s : ℝ) := continuous_subtype_val
      have hrt : Continuous fun s : I ↦ Real.sqrt (1 - (s : ℝ) ^ 2) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hs.pow 2))
      exact continuous_cmat2 (Complex.continuous_ofReal.comp hs)
        (hrt.smul continuous_const) (hrt.smul continuous_const) continuous_const
    have hγ_mem : ∀ s : I, γMat s ∈ unitBalancedMatrices 2 := fun s ↦ by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have h1s : 0 ≤ 1 - (s : ℝ) ^ 2 := by nlinarith
      rw [mem_unitBalancedMatrices_two_iff]
      simp only [γMat, cmat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_smul, mul_pow, Real.sq_sqrt h1s,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨{
      toFun := fun s ↦ ⟨γMat s, hγ_mem s⟩
      continuous_toFun := hγ_cont.subtype_mk hγ_mem
      source' := by
        apply Subtype.ext
        change γMat 0 = x.1
        dsimp only [γMat]
        simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_pow, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, Real.sqrt_one, one_smul]
        conv_rhs => rw [← cmat2_self x.1, ha0, he0]
      target' := by
        apply Subtype.ext
        change γMat 1 = ub2Base.1
        dsimp only [γMat, ub2Base]
        simp [Set.Icc.coe_one] }⟩
  · have hρ2_pos : 0 < ‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hdiag)
    let ρ : ℝ := Real.sqrt (‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ2_pos
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hρ_sq : ρ ^ 2 = ‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2 := Real.sq_sqrt hρ2_pos.le
    let u : ℂ := ρ⁻¹ • x.1 0 0
    let w : ℂ := ρ⁻¹ • x.1 1 1
    have huw_norm : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      simp only [u, w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← mul_add, hρ_sq]
      exact inv_mul_cancel₀ hρ2_pos.ne'
    let γ₁Mat : I → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
      let α : ℝ := Real.sqrt (1 - (1 - (s : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2)) / ρ
      cmat2 (α • x.1 0 0) ((1 - (s : ℝ)) • x.1 0 1) ((1 - (s : ℝ)) • x.1 1 0) (α • x.1 1 1)
    have hγ₁_cont : Continuous γ₁Mat := by
      have hs1 : Continuous fun s : I ↦ 1 - (s : ℝ) := continuous_const.sub continuous_subtype_val
      have hα : Continuous fun s : I ↦
          Real.sqrt (1 - (1 - (s : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2)) / ρ :=
        (Real.continuous_sqrt.comp
          (continuous_const.sub ((hs1.pow 2).mul continuous_const))).div_const ρ
      exact continuous_cmat2 (hα.smul continuous_const) (hs1.smul continuous_const)
        (hs1.smul continuous_const) (hα.smul continuous_const)
    have hγ₁_mem : ∀ s : I, γ₁Mat s ∈ unitBalancedMatrices 2 := fun s ↦ by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have h1s_le : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
      have hbc_nonneg : 0 ≤ ‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2 := by positivity
      have hrad : 0 ≤ 1 - (1 - (s : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2) := by
        nlinarith [mul_le_of_le_one_left hbc_nonneg h1s_le]
      rw [mem_unitBalancedMatrices_two_iff]
      simp only [γ₁Mat, cmat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hrad, hρ_sq]
      have hdiv : (1 - (1 - (s : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2)) /
          (‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2) * (‖x.1 0 0‖ ^ 2 + ‖x.1 1 1‖ ^ 2) =
          1 - (1 - (s : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2) :=
        div_mul_cancel₀ _ hρ2_pos.ne'
      exact ⟨by linarith, by nlinarith⟩
    let dPoint : UB2 := ⟨cmat2 u 0 0 w, by
      rw [← ballLiftMat_of_norm_sq_eq_one huw_norm]
      exact ballLiftMat_mem_ub2 huw_norm.le⟩
    have hstep1 : Joined x dPoint := ⟨{
      toFun := fun s ↦ ⟨γ₁Mat s, hγ₁_mem s⟩
      continuous_toFun := hγ₁_cont.subtype_mk hγ₁_mem
      source' := by
        apply Subtype.ext
        change γ₁Mat 0 = x.1
        dsimp only [γ₁Mat]
        simp only [Set.Icc.coe_zero]
        have hrad0 : 1 - (1 - (0 : ℝ)) ^ 2 * (‖x.1 0 1‖ ^ 2 + ‖x.1 1 0‖ ^ 2) = ρ ^ 2 := by
          linarith [hρ_sq, hnorm]
        rw [hrad0, Real.sqrt_sq hρ_pos.le, div_self hρ_ne, sub_zero, one_smul, one_smul, one_smul,
          one_smul, cmat2_self]
      target' := by
        apply Subtype.ext
        change γ₁Mat 1 = dPoint.1
        dsimp only [γ₁Mat, dPoint, u, w]
        simp [Set.Icc.coe_one, div_eq_inv_mul] }⟩
    let γ₂Mat : I → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
      ballLiftMat ((1 - (s : ℝ)) • u + (s : ℝ) • (1 : ℂ)) ((1 - (s : ℝ)) • w)
    have hγ₂_cont : Continuous γ₂Mat := by
      have hs : Continuous fun s : I ↦ (s : ℝ) := continuous_subtype_val
      have hs1 : Continuous fun s : I ↦ 1 - (s : ℝ) := continuous_const.sub hs
      exact continuous_ballLiftMat
        ((hs1.smul continuous_const).add (hs.smul continuous_const))
        (hs1.smul continuous_const)
    have hγ₂_mem : ∀ s : I, γ₂Mat s ∈ unitBalancedMatrices 2 := fun s ↦
      ballLiftMat_mem_ub2 (ballLift_convex_norm_le_one huw_norm s)
    have h10_norm : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp
    have hstep2 : Joined dPoint ub2Base := ⟨{
      toFun := fun s ↦ ⟨γ₂Mat s, hγ₂_mem s⟩
      continuous_toFun := hγ₂_cont.subtype_mk hγ₂_mem
      source' := by
        apply Subtype.ext
        change γ₂Mat 0 = dPoint.1
        have h0u : (1 - ((0 : I) : ℝ)) • u + ((0 : I) : ℝ) • (1 : ℂ) = u := by simp
        have h0w : (1 - ((0 : I) : ℝ)) • w = w := by simp
        dsimp only [γ₂Mat, dPoint]
        rw [h0u, h0w, ballLiftMat_of_norm_sq_eq_one huw_norm]
      target' := by
        apply Subtype.ext
        change γ₂Mat 1 = ub2Base.1
        have h1u : (1 - ((1 : I) : ℝ)) • u + ((1 : I) : ℝ) • (1 : ℂ) = 1 := by simp
        have h1w : (1 - ((1 : I) : ℝ)) • w = 0 := by simp
        dsimp only [γ₂Mat, ub2Base]
        rw [h1u, h1w, ballLiftMat_of_norm_sq_eq_one h10_norm] }⟩
    exact hstep1.trans hstep2

/-- **Path-connectedness of $\mathcal{U}\mathcal{B}_2$**: the space of $2 \times 2$ complex
unit-norm balanced matrices is path-connected. -/
theorem pathConnectedSpace_unitBalancedMatrices_two :
    PathConnectedSpace ↥(unitBalancedMatrices 2) :=
  @PathConnectedSpace.mk UB2 _ ⟨ub2Base⟩ fun x y ↦
    (joined_ub2_to_base x).trans (joined_ub2_to_base y).symm

private lemma homotopic_const_of_diag_pos (g : GenLoop (Fin 3) UB2 ub2Base)
    (hg : ∀ t : (I^(Fin 3)), 0 < ‖(g t).1 0 0‖ ^ 2 + ‖(g t).1 1 1‖ ^ 2) :
    GenLoop.Homotopic g GenLoop.const := by
  let ρ : (I^(Fin 3)) → ℝ := fun t ↦ Real.sqrt (‖(g t).1 0 0‖ ^ 2 + ‖(g t).1 1 1‖ ^ 2)
  have h00_g : Continuous fun t : (I^(Fin 3)) ↦ (g t).1 0 0 :=
    (continuous_entry_ub2 0 0).comp g.1.continuous
  have h11_g : Continuous fun t : (I^(Fin 3)) ↦ (g t).1 1 1 :=
    (continuous_entry_ub2 1 1).comp g.1.continuous
  have hρ_cont : Continuous ρ :=
    Real.continuous_sqrt.comp ((h00_g.norm.pow 2).add (h11_g.norm.pow 2))
  have hρ_pos : ∀ t, 0 < ρ t := fun t ↦ Real.sqrt_pos.mpr (hg t)
  have hρ_ne : ∀ t, ρ t ≠ 0 := fun t ↦ (hρ_pos t).ne'
  have hρ_sq : ∀ t, ρ t ^ 2 = ‖(g t).1 0 0‖ ^ 2 + ‖(g t).1 1 1‖ ^ 2 :=
    fun t ↦ Real.sq_sqrt (hg t).le
  let u : (I^(Fin 3)) → ℂ := fun t ↦ (ρ t)⁻¹ • (g t).1 0 0
  let w : (I^(Fin 3)) → ℂ := fun t ↦ (ρ t)⁻¹ • (g t).1 1 1
  have hu_cont : Continuous u := (hρ_cont.inv₀ hρ_ne).smul h00_g
  have hw_cont : Continuous w := (hρ_cont.inv₀ hρ_ne).smul h11_g
  have huw_norm : ∀ t, ‖u t‖ ^ 2 + ‖w t‖ ^ 2 = 1 := fun t ↦ by
    simp only [u, w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← mul_add, hρ_sq t]
    exact inv_mul_cancel₀ (hg t).ne'
  have huw_bdry : ∀ t ∈ Cube.boundary (Fin 3), u t = 1 ∧ w t = 0 := fun t ht ↦ by
    have hgt : g t = ub2Base := GenLoop.boundary g t ht
    have hρ1 : ρ t = 1 := by
      dsimp only [ρ]
      rw [hgt]
      simp [ub2Base, cmat2]
    dsimp only [u, w]
    rw [hρ1, hgt]
    simp [ub2Base, cmat2]
  let H₁Mat : (I × (I^(Fin 3))) → Matrix (Fin 2) (Fin 2) ℂ := fun st ↦
    let s : ℝ := st.1
    let t := st.2
    let α : ℝ :=
      Real.sqrt (1 - (1 - s) ^ 2 * (‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2)) / ρ t
    cmat2 (α • (g t).1 0 0) ((1 - s) • (g t).1 0 1) ((1 - s) • (g t).1 1 0) (α • (g t).1 1 1)
  have hH₁_cont : Continuous H₁Mat := by
    have hs1 : Continuous fun st : (I × (I^(Fin 3))) ↦ 1 - (st.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h00 : Continuous fun st : (I × (I^(Fin 3))) ↦ (g st.2).1 0 0 := h00_g.comp continuous_snd
    have h01 : Continuous fun st : (I × (I^(Fin 3))) ↦ (g st.2).1 0 1 :=
      ((continuous_entry_ub2 0 1).comp g.1.continuous).comp continuous_snd
    have h10 : Continuous fun st : (I × (I^(Fin 3))) ↦ (g st.2).1 1 0 :=
      ((continuous_entry_ub2 1 0).comp g.1.continuous).comp continuous_snd
    have h11 : Continuous fun st : (I × (I^(Fin 3))) ↦ (g st.2).1 1 1 := h11_g.comp continuous_snd
    have hα : Continuous fun st : (I × (I^(Fin 3))) ↦
        Real.sqrt (1 - (1 - (st.1 : ℝ)) ^ 2 * (‖(g st.2).1 0 1‖ ^ 2 + ‖(g st.2).1 1 0‖ ^ 2)) /
          ρ st.2 :=
      (Real.continuous_sqrt.comp
        (continuous_const.sub ((hs1.pow 2).mul ((h01.norm.pow 2).add (h10.norm.pow 2))))).div
        (hρ_cont.comp continuous_snd) fun st ↦ hρ_ne st.2
    exact continuous_cmat2 (hα.smul h00) (hs1.smul h01) (hs1.smul h10) (hα.smul h11)
  have hH₁_mem : ∀ st : (I × (I^(Fin 3))), H₁Mat st ∈ unitBalancedMatrices 2 := fun ⟨s, t⟩ ↦ by
    obtain ⟨hnorm, hbc⟩ := mem_unitBalancedMatrices_two_iff.mp (g t).2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have h1s_le : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hbc_nonneg : 0 ≤ ‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2 := by positivity
    have hrad : 0 ≤ 1 - (1 - (s : ℝ)) ^ 2 * (‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2) := by
      nlinarith [mul_le_of_le_one_left hbc_nonneg h1s_le]
    rw [mem_unitBalancedMatrices_two_iff]
    simp only [H₁Mat, cmat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hrad, hρ_sq t]
    have hdiv : (1 - (1 - (s : ℝ)) ^ 2 * (‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2)) /
        (‖(g t).1 0 0‖ ^ 2 + ‖(g t).1 1 1‖ ^ 2) * (‖(g t).1 0 0‖ ^ 2 + ‖(g t).1 1 1‖ ^ 2) =
        1 - (1 - (s : ℝ)) ^ 2 * (‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2) :=
      div_mul_cancel₀ _ (hg t).ne'
    exact ⟨by linarith, by nlinarith⟩
  have hg₂_mem : ∀ t : (I^(Fin 3)), cmat2 (u t) 0 0 (w t) ∈ unitBalancedMatrices 2 := fun t ↦ by
    rw [← ballLiftMat_of_norm_sq_eq_one (huw_norm t)]
    exact ballLiftMat_mem_ub2 (huw_norm t).le
  let g₂ : GenLoop (Fin 3) UB2 ub2Base :=
    ⟨⟨fun t ↦ ⟨cmat2 (u t) 0 0 (w t), hg₂_mem t⟩,
      (continuous_cmat2 hu_cont continuous_const continuous_const hw_cont).subtype_mk hg₂_mem⟩,
      fun t ht ↦ by
        apply Subtype.ext
        obtain ⟨hu1, hw0⟩ := huw_bdry t ht
        change cmat2 (u t) 0 0 (w t) = ub2Base.1
        rw [hu1, hw0]
        rfl⟩
  have hhom1 : GenLoop.Homotopic g g₂ :=
    GenLoop.homotopic_of_continuousMap
      ⟨fun st ↦ ⟨H₁Mat st, hH₁_mem st⟩, hH₁_cont.subtype_mk hH₁_mem⟩
      (fun t ↦ by
        apply Subtype.ext
        change H₁Mat (0, t) = (g t).1
        dsimp only [H₁Mat]
        simp only [Set.Icc.coe_zero]
        obtain ⟨hnorm, _⟩ := mem_unitBalancedMatrices_two_iff.mp (g t).2
        have hrad0 :
            1 - (1 - (0 : ℝ)) ^ 2 * (‖(g t).1 0 1‖ ^ 2 + ‖(g t).1 1 0‖ ^ 2) = ρ t ^ 2 := by
          linarith [hρ_sq t, hnorm]
        rw [hrad0, Real.sqrt_sq (hρ_pos t).le, div_self (hρ_ne t), sub_zero, one_smul, one_smul,
          one_smul, one_smul, cmat2_self])
      (fun t ↦ by
        apply Subtype.ext
        change H₁Mat (1, t) = (g₂ t).1
        dsimp only [H₁Mat, g₂, u, w]
        simp [Set.Icc.coe_one, div_eq_inv_mul])
      (fun s t ht ↦ by
        apply Subtype.ext
        have hgt : g t = ub2Base := GenLoop.boundary g t ht
        have hρ1 : ρ t = 1 := by
          dsimp only [ρ]; rw [hgt]; simp [ub2Base, cmat2]
        change H₁Mat (s, t) = ub2Base.1
        dsimp only [H₁Mat]
        rw [hρ1, hgt]
        simp [ub2Base, cmat2])
  let H₂Mat : (I × (I^(Fin 3))) → Matrix (Fin 2) (Fin 2) ℂ := fun st ↦
    let s : ℝ := st.1
    let t := st.2
    ballLiftMat ((1 - s) • u t + s • (1 : ℂ)) ((1 - s) • w t)
  have hH₂_cont : Continuous H₂Mat := by
    have hs : Continuous fun st : (I × (I^(Fin 3))) ↦ (st.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hs1 : Continuous fun st : (I × (I^(Fin 3))) ↦ 1 - (st.1 : ℝ) := continuous_const.sub hs
    exact continuous_ballLiftMat
      ((hs1.smul (hu_cont.comp continuous_snd)).add (hs.smul continuous_const))
      (hs1.smul (hw_cont.comp continuous_snd))
  have hH₂_mem : ∀ st : (I × (I^(Fin 3))), H₂Mat st ∈ unitBalancedMatrices 2 := fun ⟨s, t⟩ ↦
    ballLiftMat_mem_ub2 (ballLift_convex_norm_le_one (huw_norm t) s)
  have h10_norm : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by simp
  have hhom2 : GenLoop.Homotopic g₂ GenLoop.const :=
    GenLoop.homotopic_of_continuousMap
      ⟨fun st ↦ ⟨H₂Mat st, hH₂_mem st⟩, hH₂_cont.subtype_mk hH₂_mem⟩
      (fun t ↦ by
        apply Subtype.ext
        change H₂Mat (0, t) = cmat2 (u t) 0 0 (w t)
        have h0u : (1 - ((0 : I) : ℝ)) • u t + ((0 : I) : ℝ) • (1 : ℂ) = u t := by simp
        have h0w : (1 - ((0 : I) : ℝ)) • w t = w t := by simp
        dsimp only [H₂Mat]
        rw [h0u, h0w, ballLiftMat_of_norm_sq_eq_one (huw_norm t)])
      (fun t ↦ by
        apply Subtype.ext
        change H₂Mat (1, t) = ub2Base.1
        have h1u : (1 - ((1 : I) : ℝ)) • u t + ((1 : I) : ℝ) • (1 : ℂ) = 1 := by simp
        have h1w : (1 - ((1 : I) : ℝ)) • w t = 0 := by simp
        dsimp only [H₂Mat, ub2Base]
        rw [h1u, h1w, ballLiftMat_of_norm_sq_eq_one h10_norm])
      (fun s t ht ↦ by
        apply Subtype.ext
        obtain ⟨hu1, hw0⟩ := huw_bdry t ht
        change H₂Mat (s, t) = ub2Base.1
        dsimp only [H₂Mat, ub2Base]
        rw [hu1, hw0]
        have h1 : (1 - (s : ℝ)) • (1 : ℂ) + (s : ℝ) • (1 : ℂ) = 1 := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [smul_zero, h1, ballLiftMat_of_norm_sq_eq_one h10_norm])
  exact hhom1.trans hhom2

private def homeo04 : (Fin 4 → ℝ) ≃ₜ ((Fin 0 → ℝ) × (Fin 4 → ℝ)) :=
  { toFun := fun v ↦ (0, v)
    invFun := fun p ↦ p.2
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
    continuous_toFun := continuous_const.prodMk continuous_id
    continuous_invFun := continuous_snd }

private lemma eq_const_pi3_ub2Base (a : π_ 3 UB2 ub2Base) :
    a = (⟦GenLoop.const⟧ : π_ 3 UB2 ub2Base) := by
  obtain ⟨ℓ, rfl⟩ := Quotient.exists_rep a
  let q : C(I^(Fin 3), Fin 4 → ℝ) :=
    ⟨fun t ↦ diagVec (ℓ t).1,
      (continuous_diagVec.comp continuous_subtype_val).comp ℓ.1.continuous⟩
  let K₁ : Set (I^(Fin 3)) := Cube.boundary (Fin 3) ∪ {t | 1 / 4 ≤ vecSqSum (q t)}
  have hK₁_closed : IsClosed K₁ :=
    Cube.isClosed_boundary.union (isClosed_le continuous_const (continuous_vecSqSum.comp q.2))
  let chart04 : OpenPartialHomeomorph (Fin 4 → ℝ) ((Fin 0 → ℝ) × (Fin 4 → ℝ)) :=
    homeo04.toOpenPartialHomeomorph
  have hdisj : ∀ _ : ℕ, ∀ t ∈ K₁, q t ∉ chart04.symm '' (closedBall 0 (3 / 2) ×ˢ {0}) := by
    rintro _ t ht ⟨_, ⟨_, hp2⟩, hpq⟩
    have hqt0 : q t = 0 := hpq.symm.trans (mem_singleton_iff.mp hp2)
    have hv0 : vecSqSum (q t) = 0 := by rw [hqt0]; simp [vecSqSum]
    rcases ht with htb | htge
    · have hℓb : ℓ t = ub2Base := GenLoop.boundary ℓ t htb
      have hv1 : vecSqSum (q t) = 1 := by
        change vecSqSum (diagVec (ℓ t).1) = 1
        rw [vecSqSum_diagVec, hℓb]
        simp [ub2Base, cmat2]
      linarith
    · change 1 / 4 ≤ vecSqSum (q t) at htge
      linarith
  obtain ⟨q₁, hq₁_miss, ⟨Q⟩⟩ := countable_plaque_pushoff hK₁_closed q
    (fun _ ↦ 0) (fun _ ↦ 4) (fun _ ↦ chart04) (fun _ ↦ by decide)
    (fun _ _ _ ↦ trivial) hdisj
  have hq₁_ne : ∀ t, q₁ t ≠ 0 := fun t h0 ↦
    hq₁_miss 0 t ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, rfl⟩, h0.symm⟩
  let M : (I^(Fin 3)) → ℝ := fun t ↦ max (1 / 2) (Real.sqrt (vecSqSum (q t)))
  have hM_cont : Continuous M :=
    continuous_const.max (Real.continuous_sqrt.comp (continuous_vecSqSum.comp q.2))
  have hM_pos : ∀ t, 0 < M t := fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let lam : (I × (I^(Fin 3))) → ℝ := fun st ↦
    max 1 (Real.sqrt (vecSqSum (Q st)) / M st.2)
  have hlam_cont : Continuous lam :=
    continuous_const.max
      ((Real.continuous_sqrt.comp (continuous_vecSqSum.comp Q.continuous)).div
        (hM_cont.comp continuous_snd) fun st ↦ (hM_pos st.2).ne')
  have hlam_pos : ∀ st, 0 < lam st := fun st ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Qtilde : (I × (I^(Fin 3))) → (Fin 4 → ℝ) := fun st ↦ (lam st)⁻¹ • Q st
  have hQtilde_cont : Continuous Qtilde :=
    (hlam_cont.inv₀ fun st ↦ (hlam_pos st).ne').smul Q.continuous
  have hQtilde_eq_q_of_Q_eq : ∀ st : (I × (I^(Fin 3))), Q st = q st.2 → Qtilde st = q st.2 := by
    intro st hQeq
    have hdiv_le : Real.sqrt (vecSqSum (Q st)) / M st.2 ≤ 1 := by
      rw [hQeq, div_le_one (hM_pos st.2)]
      exact le_max_right _ _
    have hlam1 : lam st = 1 := max_eq_left hdiv_le
    simp [Qtilde, hlam1, hQeq]
  have hQtilde_sq_le_M :
      ∀ st : (I × (I^(Fin 3))), vecSqSum (Qtilde st) ≤ M st.2 ^ 2 := fun st ↦ by
    dsimp only [Qtilde]
    rw [vecSqSum_smul, inv_pow]
    have h1 : Real.sqrt (vecSqSum (Q st)) ≤ lam st * M st.2 := by
      have hle : Real.sqrt (vecSqSum (Q st)) / M st.2 ≤ lam st := le_max_right _ _
      exact (div_le_iff₀ (hM_pos st.2)).mp hle
    have h2 : vecSqSum (Q st) ≤ (lam st * M st.2) ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rwa [Real.mul_self_sqrt (vecSqSum_nonneg _), ← sq] at hsq
    have hlam2_pos : 0 < lam st ^ 2 := sq_pos_of_pos (hlam_pos st)
    calc (lam st ^ 2)⁻¹ * vecSqSum (Q st)
        ≤ (lam st ^ 2)⁻¹ * (lam st ^ 2 * M st.2 ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hlam2_pos.le)
      _ = M st.2 ^ 2 := inv_mul_cancel_left₀ hlam2_pos.ne' _
  let denom : (I^(Fin 3)) → ℝ := fun t ↦
    1 - vecSqSum (q t) + max 0 (vecSqSum (q t) - 1 / 4)
  have hdenom_cont : Continuous denom :=
    (continuous_const.sub (continuous_vecSqSum.comp q.2)).add
      (continuous_const.max ((continuous_vecSqSum.comp q.2).sub continuous_const))
  have hdenom_ge : ∀ t, 3 / 4 ≤ denom t := fun t ↦ by
    dsimp only [denom]
    by_cases h : vecSqSum (q t) ≤ 1 / 4
    · have hm : max 0 (vecSqSum (q t) - 1 / 4) = 0 := max_eq_left (by linarith)
      linarith
    · have hm : max 0 (vecSqSum (q t) - 1 / 4) = vecSqSum (q t) - 1 / 4 :=
        max_eq_right (by linarith)
      linarith
  have hdenom_pos : ∀ t, 0 < denom t := fun t ↦ lt_of_lt_of_le (by norm_num) (hdenom_ge t)
  let scaleB : (I × (I^(Fin 3))) → ℝ := fun st ↦
    Real.sqrt ((1 - vecSqSum (Qtilde st) + max 0 (vecSqSum (q st.2) - 1 / 4)) / denom st.2)
  have hscaleB_cont : Continuous scaleB :=
    Real.continuous_sqrt.comp
      ((((continuous_const.sub (continuous_vecSqSum.comp hQtilde_cont)).add
        (continuous_const.max
          (((continuous_vecSqSum.comp q.2).comp continuous_snd).sub continuous_const)))).div
        (hdenom_cont.comp continuous_snd) fun st ↦ (hdenom_pos st.2).ne')
  let H₀Mat : (I × (I^(Fin 3))) → Matrix (Fin 2) (Fin 2) ℂ := fun st ↦
    cmat2 ((Qtilde st 0 : ℂ) + (Qtilde st 1 : ℂ) * Complex.I) (scaleB st • (ℓ st.2).1 0 1)
      (scaleB st • (ℓ st.2).1 1 0) ((Qtilde st 2 : ℂ) + (Qtilde st 3 : ℂ) * Complex.I)
  have hH₀_cont : Continuous H₀Mat := by
    have hc (k : Fin 4) : Continuous fun st : (I × (I^(Fin 3))) ↦ (Qtilde st k : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply k).comp hQtilde_cont)
    have h01 : Continuous fun st : (I × (I^(Fin 3))) ↦ (ℓ st.2).1 0 1 :=
      ((continuous_entry_ub2 0 1).comp ℓ.1.continuous).comp continuous_snd
    have h10 : Continuous fun st : (I × (I^(Fin 3))) ↦ (ℓ st.2).1 1 0 :=
      ((continuous_entry_ub2 1 0).comp ℓ.1.continuous).comp continuous_snd
    exact continuous_cmat2 ((hc 0).add ((hc 1).mul continuous_const)) (hscaleB_cont.smul h01)
      (hscaleB_cont.smul h10) ((hc 2).add ((hc 3).mul continuous_const))
  have hH₀_diag_norm : ∀ st : (I × (I^(Fin 3))),
      ‖(Qtilde st 0 : ℂ) + (Qtilde st 1 : ℂ) * Complex.I‖ ^ 2 +
        ‖(Qtilde st 2 : ℂ) + (Qtilde st 3 : ℂ) * Complex.I‖ ^ 2 = vecSqSum (Qtilde st) := by
    intro st
    rw [complex_norm_sq_eq_re_im, complex_norm_sq_eq_re_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, vecSqSum]
    ring
  have hH₀_eq_of_Q_eq : ∀ st : (I × (I^(Fin 3))), Q st = q st.2 → H₀Mat st = (ℓ st.2).1 := by
    intro st hQeq
    have hQt := hQtilde_eq_q_of_Q_eq st hQeq
    have hσ1 : scaleB st = 1 := by
      dsimp only [scaleB]
      rw [hQt]
      change Real.sqrt (denom st.2 / denom st.2) = 1
      rw [div_self (hdenom_pos st.2).ne', Real.sqrt_one]
    dsimp only [H₀Mat]
    rw [hQt, hσ1, one_smul, one_smul]
    have ha : (q st.2 0 : ℂ) + (q st.2 1 : ℂ) * Complex.I = (ℓ st.2).1 0 0 :=
      Complex.re_add_im _
    have he : (q st.2 2 : ℂ) + (q st.2 3 : ℂ) * Complex.I = (ℓ st.2).1 1 1 :=
      Complex.re_add_im _
    rw [ha, he, cmat2_self]
  have hH₀_mem : ∀ st : (I × (I^(Fin 3))), H₀Mat st ∈ unitBalancedMatrices 2 := fun st ↦ by
    by_cases hge : 1 / 4 ≤ vecSqSum (q st.2)
    · have hQeq : Q st = q st.2 := Q.eq_fst st.1 (Or.inr hge)
      rw [hH₀_eq_of_Q_eq st hQeq]
      exact (ℓ st.2).2
    · obtain ⟨hnorm, hbc⟩ := mem_unitBalancedMatrices_two_iff.mp (ℓ st.2).2
      have hlt : vecSqSum (q st.2) < 1 / 4 := not_le.mp hge
      have hq_eq_diag : vecSqSum (q st.2) = ‖(ℓ st.2).1 0 0‖ ^ 2 + ‖(ℓ st.2).1 1 1‖ ^ 2 :=
        vecSqSum_diagVec (ℓ st.2).1
      have hbc_sum : ‖(ℓ st.2).1 0 1‖ ^ 2 + ‖(ℓ st.2).1 1 0‖ ^ 2 = 1 - vecSqSum (q st.2) := by
        linarith
      have hM_half : M st.2 = 1 / 2 := by
        refine max_eq_left ?_
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hQt_le : vecSqSum (Qtilde st) ≤ 1 / 4 := by
        have h := hQtilde_sq_le_M st
        rw [hM_half] at h
        linarith
      have hmax0 : max 0 (vecSqSum (q st.2) - 1 / 4) = 0 := max_eq_left (by linarith)
      have hdenom_eq : denom st.2 = 1 - vecSqSum (q st.2) := by
        dsimp only [denom]; rw [hmax0, add_zero]
      have hσ_sq : scaleB st ^ 2 = (1 - vecSqSum (Qtilde st)) / (1 - vecSqSum (q st.2)) := by
        dsimp only [scaleB]
        rw [hmax0, add_zero, hdenom_eq,
          Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
      rw [mem_unitBalancedMatrices_two_iff]
      dsimp only [H₀Mat, cmat2, Matrix.of_apply]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      have hsum_diag := hH₀_diag_norm st
      have hprod : scaleB st ^ 2 * (‖(ℓ st.2).1 0 1‖ ^ 2 + ‖(ℓ st.2).1 1 0‖ ^ 2) =
          1 - vecSqSum (Qtilde st) := by
        rw [hσ_sq, hbc_sum]
        exact div_mul_cancel₀ _ (by linarith)
      exact ⟨by linarith, by nlinarith⟩
  let g₁ : GenLoop (Fin 3) UB2 ub2Base :=
    ⟨⟨fun t ↦ ⟨H₀Mat (1, t), hH₀_mem (1, t)⟩,
      (hH₀_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      fun t ht ↦ by
        apply Subtype.ext
        change H₀Mat (1, t) = ub2Base.1
        rw [hH₀_eq_of_Q_eq (1, t) (Q.eq_fst 1 (Or.inl ht))]
        exact congrArg Subtype.val (GenLoop.boundary ℓ t ht)⟩
  have hhom0 : GenLoop.Homotopic ℓ g₁ :=
    GenLoop.homotopic_of_continuousMap ⟨fun st ↦ ⟨H₀Mat st, hH₀_mem st⟩, hH₀_cont.subtype_mk _⟩
      (fun t ↦ Subtype.ext (hH₀_eq_of_Q_eq (0, t) (Q.apply_zero t)))
      (fun _ ↦ rfl)
      (fun s t ht ↦ by
        apply Subtype.ext
        change H₀Mat (s, t) = ub2Base.1
        rw [hH₀_eq_of_Q_eq (s, t) (Q.eq_fst s (Or.inl ht))]
        exact congrArg Subtype.val (GenLoop.boundary ℓ t ht))
  have hg₁_pos : ∀ t : (I^(Fin 3)), 0 < ‖(g₁ t).1 0 0‖ ^ 2 + ‖(g₁ t).1 1 1‖ ^ 2 := fun t ↦ by
    change 0 < ‖H₀Mat (1, t) 0 0‖ ^ 2 + ‖H₀Mat (1, t) 1 1‖ ^ 2
    dsimp only [H₀Mat, cmat2, Matrix.of_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hH₀_diag_norm (1, t)]
    dsimp only [Qtilde]
    rw [vecSqSum_smul, Q.apply_one t]
    exact mul_pos (pow_pos (inv_pos.mpr (hlam_pos (1, t))) 2) (vecSqSum_pos_of_ne_zero (hq₁_ne t))
  exact Quotient.sound (hhom0.trans (homotopic_const_of_diag_pos g₁ hg₁_pos))

private lemma subsingleton_pi3_ub2Base : Subsingleton (π_ 3 UB2 ub2Base) :=
  ⟨fun a b ↦ (eq_const_pi3_ub2Base a).trans (eq_const_pi3_ub2Base b).symm⟩

/-- **Triviality of $\pi_3(\mathcal{U}\mathcal{B}_2)$**: for every basepoint
$x \in \mathcal{U}\mathcal{B}_2$, the third homotopy group $\pi_3(\mathcal{U}\mathcal{B}_2, x)$ is a
subsingleton. -/
theorem subsingleton_pi3_unitBalancedMatrices_two (x : ↥(unitBalancedMatrices 2)) :
    Subsingleton (π_ 3 ↥(unitBalancedMatrices 2) x) := by
  have hsub : Subsingleton (HomotopyGroup (Fin 3) UB2 ub2Base) := subsingleton_pi3_ub2Base
  let γ : Path ub2Base x := (joined_ub2_to_base x).symm.somePath
  exact @Equiv.subsingleton _ _
    (TauCeti.homotopyGroupEquivOfPath (N := Fin 3) γ).symm hsub

end UnitBalancedTwoPi3

end Papers.arxiv_2405_06190

end
