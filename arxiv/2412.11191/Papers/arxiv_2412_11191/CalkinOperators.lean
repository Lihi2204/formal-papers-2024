module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.FiniteSpectrum
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Rat.Denumerable
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Operators on Separable Hilbert Spaces and Calkin Projections

This module formalizes Section 2.3 ("Operators on separable Hilbert spaces") and projection lifting
in the Calkin algebra (`[Farah, Lemma 3.1.13]`) from Damian Głodkowski and Piotr Koszmider,
*Products of C*-algebras that do not embed into the Calkin algebra* (`arXiv:2412.11191`), under
standard Lean axioms:

1. The essential projection preorder `EssentialProjLe` ($P \le^{\mathcal{K}} Q \iff QP - P \in
   \mathcal{K}(\ell_2)$) and its characterizations in $\mathcal{Q}(\ell_2)$.
2. The countable dense subset `FinOneSqrtRat` ($Fin_1(\sqrt{\mathbb{Q}})$) of unit vectors in
   $\ell_2$ with finite support and rational real/imaginary coordinate squares, together with the
   explicit countable code carrier `FinOneSqrtRatCode` and density in every sphere tail.
3. Very orthonormal sequences (`IsVeryOrthonormal`) and uniform decay of compact operators along
   orthonormal and very orthonormal sequences (`tendsto_norm_compact_orthonormal`,
   `exists_modulus_compact_veryOrthonormal`).
4. Construction of very orthonormal sequences nearly contained in the range of any non-compact
   orthogonal projection (`exists_veryOrthonormal_of_noncompact_proj`).
5. Inner-product lower bounds for unit vectors nearly fixed by two projections
   (`norm_proj_sub_lt_of_gt`, `norm_inner_proj_gt_of_gt`).
6. Lifting star projections from $\mathcal{Q}(\ell_2)$ to $\mathcal{B}(\ell_2)$
   (`exists_isStarProjection_calkinMk_eq`).
-/

public section

open Filter Set Topology
open scoped CStarAlgebra ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2412_11191

/-! ### 1. Separable Hilbert Space $\ell_2(\mathbb{N}, \mathbb{C})$ and Tail Projections -/

section L2Definitions

/-- The separable complex Hilbert space $\ell_2 = \ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The unit sphere in the $n$-th coordinate tail $\{v \in \ell_2 : \|v\| = 1 \wedge
\forall m < n,\, v(m) = 0\}$. -/
@[expose] def tailSphere (n : ℕ) : Set L2 :=
  {v : L2 | ‖v‖ = 1 ∧ ∀ m < n, v m = 0}

/-- Definitional unfolding of `tailSphere`. -/
theorem tailSphere_def (n : ℕ) :
    tailSphere n = {v : L2 | ‖v‖ = 1 ∧ ∀ m < n, v m = 0} := rfl

/-- Membership characterization of `tailSphere`. -/
@[simp, grind =]
theorem mem_tailSphere_iff {n : ℕ} {v : L2} :
    v ∈ tailSphere n ↔ ‖v‖ = 1 ∧ ∀ m < n, v m = 0 := Iff.rfl

/-- Orthogonal projection `P_n` onto the first `n` coordinates `Finset.range n`. -/
noncomputable def headProj (n : ℕ) : L2 →L[ℂ] L2 :=
  lp.diagonalTruncation (p := 2) (1 : ℓ^∞(ℕ, ℂ)) (Finset.range n)

/-- Orthogonal projection `Q_n = I - P_n` onto `{v ∈ L2 | ∀ m < n, v m = 0}`. -/
noncomputable def tailProj (n : ℕ) : L2 →L[ℂ] L2 :=
  ContinuousLinearMap.id ℂ L2 - headProj n

@[simp]
theorem headProj_apply (n : ℕ) (x : L2) (k : ℕ) :
    headProj n x k = if k < n then x k else 0 := by
  simp [headProj]

@[simp]
theorem tailProj_apply (n : ℕ) (x : L2) (k : ℕ) :
    tailProj n x k = if n ≤ k then x k else 0 := by
  simp only [tailProj, sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub,
    Pi.sub_apply, headProj_apply]
  by_cases h1 : n ≤ k <;> by_cases h2 : k < n
  · omega
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

theorem headProj_add_tailProj (n : ℕ) (x : L2) : headProj n x + tailProj n x = x := by
  simp [tailProj]

theorem isStarProjection_headProj (n : ℕ) : IsStarProjection (headProj n) := by
  rw [ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection,
    LinearMap.isSymmetricProjection_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · ext x k
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, headProj_apply]
    by_cases hk : k < n <;> simp [hk]
  · simp only [ContinuousLinearMap.coe_coe]
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun k ↦ by by_cases hk : k < n <;> simp [hk]

theorem isStarProjection_tailProj (n : ℕ) : IsStarProjection (tailProj n) :=
  (isStarProjection_headProj n).one_sub

theorem hasFiniteRange_headProj (n : ℕ) :
    ((headProj n : L2 →L[ℂ] L2) : L2 →ₗ[ℂ] L2).HasFiniteRange := by
  have hrank :
      Module.rank ℂ (LinearMap.range ((headProj n : L2 →L[ℂ] L2) : L2 →ₗ[ℂ] L2)) <
        Cardinal.aleph0 :=
    (lp.rank_diagonalTruncation_range_le (p := 2) (1 : ℓ^∞(ℕ, ℂ)) n).trans_lt
      Cardinal.natCast_lt_aleph0
  exact Module.Finite.iff_fg.mp (Module.rank_lt_aleph0_iff.mp hrank)

theorem headProj_eq_zero_of_forall_lt {m : ℕ} {x : L2} (hx : ∀ k < m, x k = 0) :
    headProj m x = 0 := by
  ext k; by_cases hk : k < m <;> simp [hk, hx]

theorem tailProj_apply_eq_self {m : ℕ} {x : L2} (hx : ∀ k < m, x k = 0) :
    tailProj m x = x := by
  simp [tailProj, headProj_eq_zero_of_forall_lt hx]

theorem tendsto_headProj_apply (x : L2) : Tendsto (fun n ↦ headProj n x) atTop (𝓝 x) := by
  have hsum := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat
  refine Tendsto.congr (fun n ↦ ?_) hsum
  ext k
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp [lp.single_apply, Finset.sum_pi_single]

theorem tendsto_tailProj_norm_apply (x : L2) :
    Tendsto (fun n ↦ ‖tailProj n x‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ‖x - headProj n x‖) atTop (𝓝 ‖x - x‖) :=
    (tendsto_const_nhds.sub (tendsto_headProj_apply x)).norm
  simpa [tailProj] using hlim

private lemma norm_sum_sq_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    {f : ι → L2} (hf : Pairwise fun i j ↦ inner ℂ (f i) (f j) = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, @norm_add_sq ℂ, ih]
      have horth : inner ℂ (f a) (∑ i ∈ s, f i) = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun i hi ↦ hf fun h ↦ ha (h ▸ hi)
      rw [horth, RCLike.zero_re, mul_zero, add_zero, add_comm]

private lemma norm_sq_sum_single (s : Finset ℕ) (f : ℕ → ℂ) :
    ‖∑ k ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (f k)‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  have horth : Pairwise fun a b : s ↦
      inner ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 a.1 (f a.1))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 b.1 (f b.1)) = 0 := by
    intro a b hab
    have hne : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
  rw [← Finset.sum_attach s (fun k ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (f k)),
    norm_sum_sq_of_pairwise_orthogonal s.attach horth,
    ← Finset.sum_attach s (fun k ↦ ‖f k‖ ^ 2)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := (2 : ℝ≥0∞)) (by norm_num) k (f k)]

end L2Definitions

/-! ### 2. Essential Projection Preorder $P \le^{\mathcal{K}} Q$ -/

section EssentialProjLe

/-- Essential projection preorder on $\mathcal{B}(\ell_2)$: $P \le^{\mathcal{K}} Q$ iff
$QP - P \in \mathcal{K}(\ell_2)$. -/
@[expose] def EssentialProjLe (P Q : L2 →L[ℂ] L2) : Prop :=
  Q * P - P ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2

/-- Definitional unfolding of `EssentialProjLe`. -/
theorem essentialProjLe_def (P Q : L2 →L[ℂ] L2) :
    EssentialProjLe P Q = (Q * P - P ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) := rfl

/-- Characterization of `EssentialProjLe`. -/
@[simp, grind =]
theorem essentialProjLe_iff {P Q : L2 →L[ℂ] L2} :
    EssentialProjLe P Q ↔ Q * P - P ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := Iff.rfl

/-- Essential projection preorder `P ≤^K Q` (`Q * P - P ∈ compactTwoSidedIdeal ℂ L2`). -/
scoped infix:50 " ≤^K " => EssentialProjLe

/-- Reflexivity of `≤^K` on projections. -/
theorem EssentialProjLe.refl {P : L2 →L[ℂ] L2} (hP : IsStarProjection P) : P ≤^K P := by
  rw [essentialProjLe_iff, hP.isIdempotentElem.eq, sub_self]
  exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).zero_mem

/-- Transitivity of `≤^K`. -/
theorem EssentialProjLe.trans {P Q R : L2 →L[ℂ] L2} (hPQ : P ≤^K Q) (hQR : Q ≤^K R) :
    P ≤^K R := by
  rw [essentialProjLe_iff] at hPQ hQR ⊢
  have hid : R * P - P = (R * Q - Q) * P - R * (Q * P - P) + (Q * P - P) := by noncomm_ring
  rw [hid]
  exact (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).add_mem
    ((ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).sub_mem
      ((ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).mul_mem_right _ P hQR)
      ((ContinuousLinearMap.compactTwoSidedIdeal ℂ L2).mul_mem_left R _ hPQ))
    hPQ

/-- $P \le^{\mathcal{K}} Q$ holds iff $\pi(Q)\pi(P) = \pi(P)$ in the Calkin algebra
$\mathcal{Q}(\ell_2)$. -/
theorem essentialProjLe_iff_calkinMk_mul_eq {P Q : L2 →L[ℂ] L2} :
    P ≤^K Q ↔
      ContinuousLinearMap.calkinMk ℂ L2 Q * ContinuousLinearMap.calkinMk ℂ L2 P =
        ContinuousLinearMap.calkinMk ℂ L2 P := by
  rw [essentialProjLe_iff, ← map_mul, ← sub_eq_zero, ← map_sub,
    ContinuousLinearMap.calkinMk_eq_zero_iff,
    ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]

/-- For star projections $P, Q \in \mathcal{B}(\ell_2)$, $P \le^{\mathcal{K}} Q$ iff
$\pi(Q) - \pi(P)$ is a star projection in $\mathcal{Q}(\ell_2)$. -/
theorem essentialProjLe_iff_isStarProjection_calkinMk_sub {P Q : L2 →L[ℂ] L2}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P ≤^K Q ↔
      IsStarProjection
        (ContinuousLinearMap.calkinMk ℂ L2 Q - ContinuousLinearMap.calkinMk ℂ L2 P) := by
  have hp : IsStarProjection (ContinuousLinearMap.calkinMk ℂ L2 P) := by
    rw [← ContinuousLinearMap.calkinStarAlgHom_apply]
    exact hP.map (ContinuousLinearMap.calkinStarAlgHom L2)
  have hq : IsStarProjection (ContinuousLinearMap.calkinMk ℂ L2 Q) := by
    rw [← ContinuousLinearMap.calkinStarAlgHom_apply]
    exact hQ.map (ContinuousLinearMap.calkinStarAlgHom L2)
  rw [essentialProjLe_iff_calkinMk_mul_eq]
  refine ⟨fun h ↦ hp.sub_of_mul_eq_right hq h, fun hsub ↦ ?_⟩
  set a := ContinuousLinearMap.calkinMk ℂ L2 P
  set b := ContinuousLinearMap.calkinMk ℂ L2 Q
  have ha2 : a * a = a := hp.isIdempotentElem.eq
  have hb2 : b * b = b := hq.isIdempotentElem.eq
  have hsum : b * a + a * b = a + a := by
    have h1 : b - b * a - a * b + a = b - a := by
      calc b - b * a - a * b + a = b * b - b * a - a * b + a * a := by rw [hb2, ha2]
        _ = (b - a) * (b - a) := by noncomm_ring
        _ = b - a := hsub.isIdempotentElem.eq
    calc b * a + a * b = (b - a) - (b - b * a - a * b + a) + (a + a) := by noncomm_ring
      _ = a + a := by rw [h1, sub_self, zero_add]
  have hleft : b * a + b * a * b = b * a + b * a := by
    calc b * a + b * a * b = b * (b * a + a * b) := by
          rw [mul_add, ← mul_assoc, hb2, mul_assoc]
      _ = b * (a + a) := by rw [hsum]
      _ = b * a + b * a := mul_add b a a
  have hright : b * a * b + a * b = a * b + a * b := by
    calc b * a * b + a * b = (b * a + a * b) * b := by
          rw [add_mul, mul_assoc, mul_assoc, hb2]
      _ = (a + a) * b := by rw [hsum]
      _ = a * b + a * b := add_mul a a b
  have hcomm : a * b = b * a := (add_right_cancel hright).symm.trans (add_left_cancel hleft)
  have h2ba : b * a + b * a = a + a := by rw [← hsum, hcomm]
  have hhalf : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = (1 : ℂ) := by norm_num
  calc b * a = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • (b * a) := by
          rw [hhalf]; exact (one_smul ℂ (b * a)).symm
    _ = (2 : ℂ)⁻¹ • (b * a) + (2 : ℂ)⁻¹ • (b * a) := add_smul _ _ _
    _ = (2 : ℂ)⁻¹ • (b * a + b * a) := (smul_add _ _ _).symm
    _ = (2 : ℂ)⁻¹ • (a + a) := by rw [h2ba]
    _ = (2 : ℂ)⁻¹ • a + (2 : ℂ)⁻¹ • a := smul_add _ _ _
    _ = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • a := (add_smul _ _ _).symm
    _ = a := by rw [hhalf]; exact one_smul ℂ a

/-- For star projections $P, Q \in \mathcal{B}(\ell_2)$, $P \le^{\mathcal{K}} Q$ iff
$\pi(P) \le \pi(Q)$ in the Calkin $C^*$-algebra $\mathcal{Q}(\ell_2)$. -/
theorem essentialProjLe_iff_calkinMk_le {P Q : L2 →L[ℂ] L2}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    let _ : PartialOrder (ContinuousLinearMap.CalkinAlgebra ℂ L2) :=
      CStarAlgebra.spectralOrder _
    P ≤^K Q ↔
      ContinuousLinearMap.calkinMk ℂ L2 P ≤ ContinuousLinearMap.calkinMk ℂ L2 Q := by
  let _ : PartialOrder (ContinuousLinearMap.CalkinAlgebra ℂ L2) :=
    CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (ContinuousLinearMap.CalkinAlgebra ℂ L2) :=
    CStarAlgebra.spectralOrderedRing _
  have hp : IsStarProjection (ContinuousLinearMap.calkinMk ℂ L2 P) := by
    rw [← ContinuousLinearMap.calkinStarAlgHom_apply]
    exact hP.map (ContinuousLinearMap.calkinStarAlgHom L2)
  have hq : IsStarProjection (ContinuousLinearMap.calkinMk ℂ L2 Q) := by
    rw [← ContinuousLinearMap.calkinStarAlgHom_apply]
    exact hQ.map (ContinuousLinearMap.calkinStarAlgHom L2)
  rw [essentialProjLe_iff_calkinMk_mul_eq, ← hp.le_iff_mul_eq_right hq]

end EssentialProjLe

/-! ### 3. The Countable Set $Fin_1(\sqrt{\mathbb{Q}})$ -/

section FinOneSqrtRat

/-- Definition `\label{def-fin}`: $Fin_1(\sqrt{\mathbb{Q}})$ is the set of finitely supported unit
vectors in $\ell_2$ whose coordinates have rational real and imaginary squares. -/
@[expose] def FinOneSqrtRat : Set L2 :=
  {v : L2 | ‖v‖ = 1 ∧
    (∀ n : ℕ, (v n).re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) ∧
      (v n).im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
    {n : ℕ | v n ≠ 0}.Finite}

/-- Definitional unfolding of `FinOneSqrtRat`. -/
theorem finOneSqrtRat_def :
    FinOneSqrtRat =
      {v : L2 | ‖v‖ = 1 ∧
        (∀ n : ℕ, (v n).re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) ∧
          (v n).im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
        {n : ℕ | v n ≠ 0}.Finite} := rfl

/-- Membership characterization of `FinOneSqrtRat`. -/
@[simp, grind =]
theorem mem_finOneSqrtRat_iff {v : L2} :
    v ∈ FinOneSqrtRat ↔ ‖v‖ = 1 ∧
      (∀ n : ℕ, (v n).re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) ∧
        (v n).im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
      {n : ℕ | v n ≠ 0}.Finite := Iff.rfl

theorem FinOneSqrtRat.norm_eq_one {v : L2} (hv : v ∈ FinOneSqrtRat) : ‖v‖ = 1 :=
  (mem_finOneSqrtRat_iff.mp hv).1

theorem FinOneSqrtRat.re_sq_mem_range_ratCast {v : L2} (hv : v ∈ FinOneSqrtRat) (n : ℕ) :
    (v n).re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) :=
  ((mem_finOneSqrtRat_iff.mp hv).2.1 n).1

theorem FinOneSqrtRat.im_sq_mem_range_ratCast {v : L2} (hv : v ∈ FinOneSqrtRat) (n : ℕ) :
    (v n).im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) :=
  ((mem_finOneSqrtRat_iff.mp hv).2.1 n).2

theorem FinOneSqrtRat.normSq_mem_range_ratCast {v : L2} (hv : v ∈ FinOneSqrtRat) (n : ℕ) :
    Complex.normSq (v n) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨q₁, hq₁⟩ := FinOneSqrtRat.re_sq_mem_range_ratCast hv n
  obtain ⟨q₂, hq₂⟩ := FinOneSqrtRat.im_sq_mem_range_ratCast hv n
  refine ⟨q₁ + q₂, ?_⟩
  rw [Rat.cast_add, hq₁, hq₂, Complex.normSq_apply]
  ring

theorem FinOneSqrtRat.finite_support {v : L2} (hv : v ∈ FinOneSqrtRat) :
    {n : ℕ | v n ≠ 0}.Finite :=
  (mem_finOneSqrtRat_iff.mp hv).2.2

theorem single_mem_finOneSqrtRat (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ FinOneSqrtRat := by
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · rw [lp.norm_single (by norm_num) n 1, norm_one]
  · by_cases hk : k = n
    · subst hk; exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · simp [lp.single_apply, hk]
  · refine (Set.finite_singleton n).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq, lp.single_apply, Pi.single_apply, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hk
    exact hk

/-- Explicit countable code for a single complex scalar with rational real/imaginary squares. -/
structure SignedSqrtRatComplex where
  /-- Whether the real part is negative. -/
  reNeg : Bool
  /-- Rational square of the real part. -/
  reSq : ℚ
  /-- Whether the imaginary part is negative. -/
  imNeg : Bool
  /-- Rational square of the imaginary part. -/
  imSq : ℚ
  reSq_nonneg : 0 ≤ reSq
  imSq_nonneg : 0 ≤ imSq
  reNeg_imp : reNeg = true → 0 < reSq
  imNeg_imp : imNeg = true → 0 < imSq
  deriving DecidableEq

/-- Realization of `SignedSqrtRatComplex` as a complex number. -/
noncomputable def SignedSqrtRatComplex.toComplex (c : SignedSqrtRatComplex) : ℂ :=
  ⟨if c.reNeg then -Real.sqrt c.reSq else Real.sqrt c.reSq,
   if c.imNeg then -Real.sqrt c.imSq else Real.sqrt c.imSq⟩

instance : Countable SignedSqrtRatComplex :=
  Function.Injective.countable
    (f := fun c : SignedSqrtRatComplex ↦ (c.reNeg, c.reSq, c.imNeg, c.imSq)) fun c₁ c₂ h ↦ by
      cases c₁; cases c₂; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

private lemma norm_sq_toComplex (c : SignedSqrtRatComplex) :
    ‖c.toComplex‖ ^ 2 = ((c.reSq + c.imSq : ℚ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Rat.cast_add]
  dsimp [SignedSqrtRatComplex.toComplex]
  have h1 : (if c.reNeg then -Real.sqrt c.reSq else Real.sqrt c.reSq) ^ 2 = (c.reSq : ℝ) := by
    cases c.reNeg <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr c.reSq_nonneg)]
  have h2 : (if c.imNeg then -Real.sqrt c.imSq else Real.sqrt c.imSq) ^ 2 = (c.imSq : ℝ) := by
    cases c.imNeg <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr c.imSq_nonneg)]
  nlinarith

private lemma signed_sqrt_rat_injective {b₁ b₂ : Bool} {q₁ q₂ : ℚ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hb₁ : b₁ = true → 0 < q₁) (hb₂ : b₂ = true → 0 < q₂)
    (heq : (if b₁ then -Real.sqrt q₁ else Real.sqrt q₁) =
      (if b₂ then -Real.sqrt q₂ else Real.sqrt q₂)) :
    b₁ = b₂ ∧ q₁ = q₂ := by
  have hsq : (q₁ : ℝ) = (q₂ : ℝ) := by
    have h1 : (if b₁ then -Real.sqrt q₁ else Real.sqrt q₁) ^ 2 = (q₁ : ℝ) := by
      cases b₁ <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr hq₁)]
    have h2 : (if b₂ then -Real.sqrt q₂ else Real.sqrt q₂) ^ 2 = (q₂ : ℝ) := by
      cases b₂ <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr hq₂)]
    rw [← h1, ← h2, heq]
  have hq : q₁ = q₂ := Rat.cast_injective hsq
  subst hq
  refine ⟨?_, rfl⟩
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have hpos : 0 < Real.sqrt (q₁ : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr (hb₂ rfl))
    simp only [Bool.false_eq_true, ↓reduceIte] at heq; linarith
  · exfalso
    have hpos : 0 < Real.sqrt (q₁ : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr (hb₁ rfl))
    simp only [↓reduceIte, Bool.false_eq_true] at heq; linarith
  · rfl

theorem SignedSqrtRatComplex.toComplex_injective :
    Function.Injective SignedSqrtRatComplex.toComplex := by
  intro c₁ c₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  dsimp [SignedSqrtRatComplex.toComplex] at hre him
  obtain ⟨hr1, hr2⟩ := signed_sqrt_rat_injective c₁.reSq_nonneg c₂.reSq_nonneg
    c₁.reNeg_imp c₂.reNeg_imp hre
  obtain ⟨hi1, hi2⟩ := signed_sqrt_rat_injective c₁.imSq_nonneg c₂.imSq_nonneg
    c₁.imNeg_imp c₂.imNeg_imp him
  cases c₁; cases c₂; simp only at hr1 hr2 hi1 hi2; subst hr1 hr2 hi1 hi2; rfl

private lemma exists_signedSqrtRat_real {x : ℝ} (hx : x ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ (b : Bool) (q : ℚ), 0 ≤ q ∧ (b = true → 0 < q) ∧
      (if b then -Real.sqrt q else Real.sqrt q) = x := by
  obtain ⟨q, hq⟩ := hx
  have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (hq ▸ sq_nonneg x)
  refine ⟨decide (x < 0), q, hq0, fun hb ↦ ?_, ?_⟩
  · rw [decide_eq_true_eq] at hb
    have hpos : 0 < x ^ 2 := sq_pos_of_neg hb
    rw [← hq] at hpos
    exact Rat.cast_pos.mp hpos
  · by_cases hlt : x < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [hq, Real.sqrt_sq_eq_abs, abs_of_neg hlt, neg_neg]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hq, Real.sqrt_sq_eq_abs, abs_of_nonneg (not_lt.mp hlt)]

theorem exists_signedSqrtRatComplex_toComplex_eq {z : ℂ}
    (hre : z.re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ))
    (him : z.im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ c : SignedSqrtRatComplex, c.toComplex = z := by
  obtain ⟨br, qr, hqr0, hbr, hreq⟩ := exists_signedSqrtRat_real hre
  obtain ⟨bi, qi, hqi0, hbi, himeq⟩ := exists_signedSqrtRat_real him
  exact ⟨⟨br, qr, bi, qi, hqr0, hqi0, hbr, hbi⟩, Complex.ext hreq himeq⟩

/-- Explicit countable carrier coding elements of $Fin_1(\sqrt{\mathbb{Q}})$ as finitely
supported lists of coordinates with signed rational square-root entries and unit $\ell_2$-norm. -/
structure FinOneSqrtRatCode where
  /-- Finset of `(coordinate, signed-square-root scalar)` entries. -/
  entries : Finset (ℕ × SignedSqrtRatComplex)
  nodup_fst : (entries : Set (ℕ × SignedSqrtRatComplex)).InjOn Prod.fst
  nonzero : ∀ p ∈ entries, 0 < p.2.reSq ∨ 0 < p.2.imSq
  sum_normSq_eq_one : ∑ p ∈ entries, (p.2.reSq + p.2.imSq) = 1

instance : Countable FinOneSqrtRatCode :=
  Function.Injective.countable (f := FinOneSqrtRatCode.entries) fun a b h ↦ by
    cases a; cases b; simp only at h; subst h; rfl

/-- Realization of a `FinOneSqrtRatCode` as a vector in $\ell_2$. -/
noncomputable def FinOneSqrtRatCode.toL2 (code : FinOneSqrtRatCode) : L2 :=
  ∑ p ∈ code.entries, lp.single (E := fun _ : ℕ ↦ ℂ) 2 p.1 p.2.toComplex

theorem FinOneSqrtRatCode.toL2_apply_of_mem {code : FinOneSqrtRatCode}
    {p : ℕ × SignedSqrtRatComplex} (hp : p ∈ code.entries) :
    code.toL2 p.1 = p.2.toComplex := by
  classical
  simp only [FinOneSqrtRatCode.toL2, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Pi.single_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    have hne : p.1 ≠ q.1 := fun h1 ↦ hqp (code.nodup_fst hq hp h1.symm)
    simp [hne]
  · intro hnot; exact absurd hp hnot

theorem FinOneSqrtRatCode.toL2_apply_of_notMem {code : FinOneSqrtRatCode} {n : ℕ}
    (hn : ∀ p ∈ code.entries, p.1 ≠ n) :
    code.toL2 n = 0 := by
  simp only [FinOneSqrtRatCode.toL2, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Pi.single_apply]
  exact Finset.sum_eq_zero fun q hq ↦ by simp [Ne.symm (hn q hq)]

theorem FinOneSqrtRatCode.toL2_mem (code : FinOneSqrtRatCode) :
    code.toL2 ∈ FinOneSqrtRat := by
  classical
  refine ⟨?_, fun n ↦ ?_, ?_⟩
  · have hnorm_sq : ‖code.toL2‖ ^ 2 = ∑ p ∈ code.entries, ‖p.2.toComplex‖ ^ 2 := by
      have horth : Pairwise fun p q : code.entries ↦
          inner ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 p.1.1 p.1.2.toComplex)
            (lp.single (E := fun _ : ℕ ↦ ℂ) 2 q.1.1 q.1.2.toComplex) = 0 := by
        intro p q hpq
        have hne : p.1.1 ≠ q.1.1 := fun h1 ↦ hpq (Subtype.ext (code.nodup_fst p.2 q.2 h1))
        rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
      have hsum : code.toL2 =
          ∑ p : code.entries, lp.single (E := fun _ : ℕ ↦ ℂ) 2 p.1.1 p.1.2.toComplex :=
        (Finset.sum_attach _ _).symm
      rw [hsum, norm_sum_sq_of_pairwise_orthogonal Finset.univ horth,
        ← Finset.sum_attach code.entries (fun p ↦ ‖p.2.toComplex‖ ^ 2)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [lp.norm_single (by norm_num)]
    rw [Finset.sum_congr rfl (fun p _ ↦ norm_sq_toComplex p.2), ← Rat.cast_sum,
      code.sum_normSq_eq_one, Rat.cast_one] at hnorm_sq
    nlinarith [norm_nonneg code.toL2]
  · by_cases hex : ∃ p ∈ code.entries, p.1 = n
    · obtain ⟨p, hp, rfl⟩ := hex
      rw [code.toL2_apply_of_mem hp]
      dsimp [SignedSqrtRatComplex.toComplex]
      refine ⟨⟨p.2.reSq, ?_⟩, ⟨p.2.imSq, ?_⟩⟩
      · cases p.2.reNeg <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr p.2.reSq_nonneg)]
      · cases p.2.imNeg <;> simp [Real.sq_sqrt (Rat.cast_nonneg.mpr p.2.imSq_nonneg)]
    · push Not at hex
      rw [code.toL2_apply_of_notMem hex]
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · refine (code.entries.image Prod.fst).finite_toSet.subset fun n hn ↦ ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.exists, exists_and_right,
      exists_eq_right]
    by_contra hnot
    push Not at hnot
    exact hn (code.toL2_apply_of_notMem fun p hp hpn ↦ hnot p.2 (hpn ▸ hp))

/-- Embedding of `FinOneSqrtRatCode` into `FinOneSqrtRat`. -/
noncomputable def FinOneSqrtRatCode.toFinOneSqrtRat (code : FinOneSqrtRatCode) :
    FinOneSqrtRat :=
  ⟨code.toL2, code.toL2_mem⟩

private lemma mem_entries_of_toL2_eq {c₁ c₂ : FinOneSqrtRatCode} (heq : c₁.toL2 = c₂.toL2)
    {p : ℕ × SignedSqrtRatComplex} (hp : p ∈ c₁.entries) : p ∈ c₂.entries := by
  classical
  have hval : c₂.toL2 p.1 = p.2.toComplex := by rw [← heq, c₁.toL2_apply_of_mem hp]
  have hnz : p.2.toComplex ≠ 0 := by
    intro h0
    have hnsq := norm_sq_toComplex p.2
    rw [h0, norm_zero, sq, mul_zero] at hnsq
    have hsum0 : p.2.reSq + p.2.imSq = 0 := Rat.cast_eq_zero.mp hnsq.symm
    rcases c₁.nonzero p hp with hpos | hpos <;>
      linarith [p.2.reSq_nonneg, p.2.imSq_nonneg]
  by_cases hex : ∃ q ∈ c₂.entries, q.1 = p.1
  · obtain ⟨q, hq, hq1⟩ := hex
    have hqval := c₂.toL2_apply_of_mem hq
    rw [hq1, hval] at hqval
    have hc : q.2 = p.2 := SignedSqrtRatComplex.toComplex_injective hqval.symm
    have hpq : p = q := Prod.ext hq1.symm hc.symm
    rwa [hpq]
  · push Not at hex
    rw [c₂.toL2_apply_of_notMem hex] at hval
    exact absurd hval.symm hnz

theorem FinOneSqrtRatCode.toFinOneSqrtRat_injective :
    Function.Injective FinOneSqrtRatCode.toFinOneSqrtRat := by
  intro c₁ c₂ h
  have hl2 : c₁.toL2 = c₂.toL2 := congrArg Subtype.val h
  have hent : c₁.entries = c₂.entries :=
    Finset.Subset.antisymm (fun _ hp ↦ mem_entries_of_toL2_eq hl2 hp)
      (fun _ hp ↦ mem_entries_of_toL2_eq hl2.symm hp)
  cases c₁; cases c₂; simp only at hent; subst hent; rfl

theorem FinOneSqrtRatCode.toFinOneSqrtRat_surjective :
    Function.Surjective FinOneSqrtRatCode.toFinOneSqrtRat := by
  classical
  rintro ⟨v, hv⟩
  have hre_rat : ∀ n : ℕ, (v n).re ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) :=
    fun n ↦ ((mem_finOneSqrtRat_iff.mp hv).2.1 n).1
  have him_rat : ∀ n : ℕ, (v n).im ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) :=
    fun n ↦ ((mem_finOneSqrtRat_iff.mp hv).2.1 n).2
  choose c hc using fun n : ℕ ↦ exists_signedSqrtRatComplex_toComplex_eq (hre_rat n) (him_rat n)
  let supp : Finset ℕ := (mem_finOneSqrtRat_iff.mp hv).2.2.toFinset
  let entries : Finset (ℕ × SignedSqrtRatComplex) := supp.image fun n ↦ (n, c n)
  have hnodup : (entries : Set (ℕ × SignedSqrtRatComplex)).InjOn Prod.fst := by
    rintro ⟨n₁, c₁⟩ h1 ⟨n₂, c₂⟩ h2 hfst
    simp only [entries, Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.mk.injEq] at h1 h2
    obtain ⟨m₁, -, rfl, rfl⟩ := h1
    obtain ⟨m₂, -, rfl, rfl⟩ := h2
    dsimp only at hfst; subst hfst; rfl
  have hnz : ∀ p ∈ entries, 0 < p.2.reSq ∨ 0 < p.2.imSq := by
    intro p hp
    simp only [entries, Finset.mem_image, supp, Set.Finite.mem_toFinset] at hp
    obtain ⟨n, hvn, rfl⟩ := hp
    by_contra hzero; push Not at hzero
    have hre0 : (c n).reSq = 0 := le_antisymm hzero.1 (c n).reSq_nonneg
    have him0 : (c n).imSq = 0 := le_antisymm hzero.2 (c n).imSq_nonneg
    have hcz : (c n).toComplex = 0 := Complex.ext
      (by dsimp [SignedSqrtRatComplex.toComplex]; simp [hre0])
      (by dsimp [SignedSqrtRatComplex.toComplex]; simp [him0])
    rw [hc n] at hcz
    exact hvn hcz
  have hsum_one : ∑ p ∈ entries, (p.2.reSq + p.2.imSq) = 1 := by
    have hinj : ∀ n ∈ supp, ∀ m ∈ supp, (n, c n) = (m, c m) → n = m :=
      fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    rw [Finset.sum_image hinj]
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sum, Rat.cast_one]
    have hterm : ∀ n ∈ supp, ((c n).reSq + (c n).imSq : ℚ) = ‖v n‖ ^ 2 := by
      intro n _
      rw [← hc n, norm_sq_toComplex]
    rw [Finset.sum_congr rfl hterm]
    have htsum : ∑' n : ℕ, ‖v n‖ ^ 2 = ‖v‖ ^ 2 := by
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
      simpa using h2.symm
    have hv1 : ‖v‖ = 1 := (mem_finOneSqrtRat_iff.mp hv).1
    calc
      ∑ x ∈ supp, ‖v x‖ ^ 2 = ∑' x : ℕ, ‖v x‖ ^ 2 := by
        refine (tsum_eq_sum fun n hn ↦ ?_).symm
        simp only [supp, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
        simp [hn]
      _ = ‖v‖ ^ 2 := htsum
      _ = 1 := by rw [hv1, one_pow]
  let code : FinOneSqrtRatCode := ⟨entries, hnodup, hnz, hsum_one⟩
  refine ⟨code, Subtype.ext ?_⟩
  ext n
  change code.toL2 n = v n
  by_cases hn : n ∈ supp
  · exact (code.toL2_apply_of_mem (Finset.mem_image_of_mem _ hn)).trans (hc n)
  · have hvn : v n = 0 := by
      simp only [supp, Set.Finite.mem_toFinset] at hn
      exact not_not.mp hn
    rw [code.toL2_apply_of_notMem, hvn]
    intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp
    exact fun hmn ↦ hn (hmn ▸ hm)

/-- $Fin_1(\sqrt{\mathbb{Q}})$ is countable. -/
instance instCountableFinOneSqrtRat : Countable FinOneSqrtRat :=
  Function.Surjective.countable FinOneSqrtRatCode.toFinOneSqrtRat_surjective

end FinOneSqrtRat

/-! ### 4. Density of $Fin_1(\sqrt{\mathbb{Q}}) \cap X_n$ in $X_n$ -/

section DenseFinOneSqrtRat

private lemma exists_ratSq_pos_approx {y η : ℝ} (hη : 0 < η) (hy : η < y) :
    ∃ r : ℝ, r ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) ∧ r ^ 2 ≤ y ^ 2 ∧ |r - y| ≤ η := by
  have hsq_lt : (y - η) ^ 2 < y ^ 2 := by nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsq_lt
  have hq0 : 0 ≤ (q : ℝ) := le_trans (sq_nonneg _) hq1.le
  refine ⟨Real.sqrt q, ⟨q, by simp [Real.sq_sqrt hq0]⟩, ?_, ?_⟩
  · simpa [Real.sq_sqrt hq0] using hq2.le
  · have h1 : y - η = Real.sqrt ((y - η) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    have h2 : y = Real.sqrt (y ^ 2) := (Real.sqrt_sq (by linarith)).symm
    have hsqrt : y - η < Real.sqrt q := by rw [h1]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hq1
    have hsqrt' : Real.sqrt q < y := by rw [h2]; exact Real.sqrt_lt_sqrt hq0 hq2
    rw [abs_le]; constructor <;> linarith

private lemma exists_ratSq_real_approx (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, r ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) ∧ r ^ 2 ≤ x ^ 2 ∧ |r - x| ≤ η := by
  by_cases hx : |x| ≤ η
  · exact ⟨0, ⟨0, by simp⟩, by simp [sq_nonneg x], by simpa using hx⟩
  · push Not at hx
    rcases lt_or_gt_of_ne (abs_pos.mp (hη.trans hx)) with hneg | hpos
    · have hy : η < -x := by rwa [abs_of_neg hneg] at hx
      obtain ⟨r, hr1, hr2, hr3⟩ := exists_ratSq_pos_approx hη hy
      refine ⟨-r, by simpa using hr1, by simpa using hr2, ?_⟩
      have heq : |-r - x| = |r - (-x)| := by rw [← abs_neg]; ring_nf
      rwa [heq]
    · have hy : η < x := by rwa [abs_of_pos hpos] at hx
      exact exists_ratSq_pos_approx hη hy

/-- Lemma `\label{dense}` (closure form): $X_n \subseteq \overline{Fin_1(\sqrt{\mathbb{Q}})
\cap X_n}$ for every $n \in \mathbb{N}$. -/
theorem tailSphere_subset_closure_finOneSqrtRat_inter (n : ℕ) :
    tailSphere n ⊆ closure (FinOneSqrtRat ∩ tailSphere n) := by
  classical
  intro v hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) ((ε / 2) ^ 2 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sq_pos_of_pos (half_pos hε)))
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_sq : 2 * δ ≤ (ε / 2) ^ 2 := by
    have := min_le_right (ε / 2) ((ε / 2) ^ 2 / 2)
    dsimp only [δ] at this ⊢; linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_headProj_apply v) (δ / 2) (half_pos hδ)
  set N : ℕ := max N₀ (n + 1)
  have hn_lt_N : n < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have hvN_dist : ‖v - headProj N v‖ < δ / 2 := by
    simpa [dist_eq_norm'] using hN₀ N (le_max_left _ _)
  have hM_pos : (0 : ℝ) < (N - n : ℝ) := by
    have : (n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hn_lt_N; linarith
  set η : ℝ := δ / (4 * (N - n : ℝ))
  have hη : 0 < η := div_pos hδ (by positivity)
  choose r_re hr_re using fun k : ℕ ↦ exists_ratSq_real_approx (v k).re hη
  choose r_im hr_im using fun k : ℕ ↦ exists_ratSq_real_approx (v k).im hη
  let z : ℕ → ℂ := fun k ↦ ⟨r_re k, r_im k⟩
  let u : L2 := ∑ k ∈ Finset.Ico n N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (z k)
  have hu_apply : ∀ k : ℕ, u k = if k ∈ Finset.Ico n N then z k else 0 := by
    intro k
    simp only [u, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
    by_cases hk : k ∈ Finset.Ico n N
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hnot; exact absurd hk hnot
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjk : k ≠ j := fun h ↦ hk (h ▸ hj); simp [hjk]
  have hu_sub_vN : ‖u - headProj N v‖ ≤ δ / 2 := by
    have hdiff : u - headProj N v =
        ∑ k ∈ Finset.Ico n N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (z k - v k) := by
      ext k
      simp only [lp.coeFn_sub, Pi.sub_apply, hu_apply, headProj_apply, Finset.mem_Ico,
        lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
      by_cases hkn : n ≤ k
      · by_cases hkN : k < N
        · rw [Finset.sum_eq_single k]
          · simp [hkn, hkN]
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hkn, hkN⟩) hnot
        · simp only [hkn, hkN, and_false, ↓reduceIte, sub_self]
          symm
          exact Finset.sum_eq_zero fun j hj ↦ by
            have hjN : j < N := (Finset.mem_Ico.mp hj).2
            have hkj : k ≠ j := by omega
            simp [hkj]
      · have hkn_lt : k < n := not_le.mp hkn
        have hkN : k < N := hkn_lt.trans hn_lt_N
        simp only [hkn, false_and, ↓reduceIte, hkN, hv.2 k hkn_lt, sub_self]
        symm
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hjn : n ≤ j := (Finset.mem_Ico.mp hj).1
          have hkj : k ≠ j := by omega
          simp [hkj]
    rw [hdiff]
    calc
      ‖∑ k ∈ Finset.Ico n N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (z k - v k)‖
        ≤ ∑ k ∈ Finset.Ico n N, ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (z k - v k)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.Ico n N, ‖z k - v k‖ :=
          Finset.sum_congr rfl fun k _ ↦
            lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := (2 : ℝ≥0∞)) (by norm_num) k _
      _ ≤ ∑ _k ∈ Finset.Ico n N, (2 * η) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc ‖z k - v k‖ ≤ |(z k - v k).re| + |(z k - v k).im| :=
                Complex.norm_le_abs_re_add_abs_im _
            _ ≤ η + η := add_le_add (hr_re k).2.2 (hr_im k).2.2
            _ = 2 * η := by ring
      _ = ((Finset.Ico n N).card : ℝ) * (2 * η) := by simp
      _ = δ / 2 := by
          rw [Nat.card_Ico, Nat.cast_sub hn_lt_N.le]
          dsimp only [η]; field_simp [hM_pos.ne']; ring
  have hu_dist : ‖u - v‖ < δ := by
    calc ‖u - v‖ = ‖(u - headProj N v) - (v - headProj N v)‖ := by abel_nf
      _ ≤ ‖u - headProj N v‖ + ‖v - headProj N v‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hu_sub_vN hvN_dist
      _ = δ := add_halves δ
  have hu_sq : ‖u‖ ^ 2 = ∑ k ∈ Finset.Ico n N, ‖z k‖ ^ 2 := norm_sq_sum_single _ z
  have hu_norm_sq_le : ‖u‖ ^ 2 ≤ 1 := by
    have hhead_sum : headProj N v =
        ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (v k) := by
      ext k
      rw [headProj_apply, lp.coeFn_sum, Finset.sum_apply]
      simp [lp.single_apply, Finset.sum_pi_single]
    have hh_sq : ‖headProj N v‖ ^ 2 = ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 := by
      rw [hhead_sum]; exact norm_sq_sum_single (Finset.range N) (fun k ↦ v k)
    have hhead_v_le : ‖headProj N v‖ ≤ 1 := by
      calc ‖headProj N v‖ ≤ ‖headProj N‖ * ‖v‖ := (headProj N).le_opNorm v
        _ ≤ 1 * 1 := mul_le_mul (isStarProjection_headProj N).norm_le hv.1.le
            (norm_nonneg v) zero_le_one
        _ = 1 := one_mul 1
    have hsub : Finset.Ico n N ⊆ Finset.range N :=
      fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    calc ‖u‖ ^ 2 = ∑ k ∈ Finset.Ico n N, ‖z k‖ ^ 2 := hu_sq
      _ ≤ ∑ k ∈ Finset.Ico n N, ‖v k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
          dsimp only [z]; nlinarith [(hr_re k).2.1, (hr_im k).2.1]
      _ ≤ ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ‖headProj N v‖ ^ 2 := hh_sq.symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhead_v_le 2
      _ = 1 := one_pow 2
  have hu_norm_sq_rat : ‖u‖ ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    choose q1 hq1 using fun k ↦ (hr_re k).1
    choose q2 hq2 using fun k ↦ (hr_im k).1
    refine ⟨∑ k ∈ Finset.Ico n N, (q1 k + q2 k), ?_⟩
    rw [hu_sq, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Rat.cast_add, hq1 k, hq2 k]
    dsimp only [z]; ring
  obtain ⟨qu, hqu⟩ := hu_norm_sq_rat
  have hrem_nonneg : 0 ≤ 1 - (qu : ℝ) := by linarith
  let rem : ℂ := ((Real.sqrt (1 - (qu : ℝ)) : ℝ) : ℂ)
  let w : L2 := u + lp.single (E := fun _ : ℕ ↦ ℂ) 2 N rem
  have hu_N : u N = 0 := by simp [hu_apply]
  have hw_orth : inner ℂ u (lp.single (E := fun _ : ℕ ↦ ℂ) 2 N rem) = 0 := by
    rw [lp.inner_single_right, hu_N, inner_zero_left]
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [@norm_add_sq ℂ, hw_orth, RCLike.zero_re, mul_zero, add_zero,
        lp.norm_single (by norm_num), Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrem_nonneg, hqu]
      ring
    nlinarith [norm_nonneg w]
  have hw_mem : w ∈ FinOneSqrtRat ∩ tailSphere n := by
    refine ⟨⟨hw_norm, fun k ↦ ?_, ?_⟩, hw_norm, fun m hm ↦ ?_⟩
    · by_cases hkN : k = N
      · have huk : u k = 0 := hkN ▸ hu_N
        have hwN : w k = rem := by simp [w, hkN, huk, lp.single_apply]
        rw [hwN]
        refine ⟨⟨1 - qu, ?_⟩, ⟨0, ?_⟩⟩
        · simp [rem, Real.sq_sqrt hrem_nonneg]
        · simp [rem]
      · have hwk : w k = u k := by simp [w, lp.single_apply, hkN]
        rw [hwk, hu_apply]
        by_cases hk : k ∈ Finset.Ico n N
        · simp only [hk, ↓reduceIte]; exact ⟨(hr_re k).1, (hr_im k).1⟩
        · simp only [hk, ↓reduceIte]; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    · refine (insert N (Finset.Ico n N)).finite_toSet.subset fun k hk ↦ ?_
      simp only [Finset.coe_insert, Finset.coe_Ico, Set.mem_insert_iff, Set.mem_Ico]
      by_cases hkN : k = N
      · exact Or.inl hkN
      · right
        have hwk : w k = u k := by simp [w, lp.single_apply, hkN]
        rw [Set.mem_ofPred_eq, hwk, hu_apply] at hk
        by_cases hmem : k ∈ Finset.Ico n N
        · exact Finset.mem_Ico.mp hmem
        · simp [hmem] at hk
    · have hmN : m ≠ N := (hm.trans hn_lt_N).ne
      simp [w, hu_apply, lp.single_apply, hmN, hm.not_ge]
  have hw_u_dist : ‖w - u‖ ≤ ε / 2 := by
    have hwu : w - u = lp.single (E := fun _ : ℕ ↦ ℂ) 2 N rem := add_sub_cancel_left _ _
    rw [hwu, lp.norm_single (by norm_num), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hqu]
    have hu_gt : 1 - δ < ‖u‖ := by
      have h1 : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
        calc ‖v‖ = ‖u - (u - v)‖ := by abel_nf
          _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
      linarith [hv.1]
    have hdiff_sq : 1 - ‖u‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
      have hu_le_one : ‖u‖ ≤ 1 := by nlinarith
      nlinarith
    calc Real.sqrt (1 - ‖u‖ ^ 2) ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
      _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
  refine ⟨w, hw_mem, ?_⟩
  rw [dist_comm, dist_eq_norm]
  calc ‖w - v‖ = ‖(w - u) + (u - v)‖ := by abel_nf
    _ ≤ ‖w - u‖ + ‖u - v‖ := norm_add_le _ _
    _ < ε / 2 + δ := add_lt_add_of_le_of_lt hw_u_dist hu_dist
    _ ≤ ε / 2 + ε / 2 := add_le_add_right hδ_le_half _
    _ = ε := add_halves ε

/-- Lemma `\label{dense}`: for every $n \in \mathbb{N}$, $Fin_1(\sqrt{\mathbb{Q}}) \cap X_n$ is
dense in $X_n = \{v \in \ell_2 : \|v\| = 1 \wedge \forall m < n,\, v(m) = 0\}$. -/
theorem dense_finOneSqrtRat_inter_tailSphere (n : ℕ) :
    Dense (Subtype.val ⁻¹' (FinOneSqrtRat ∩ tailSphere n) : Set (tailSphere n)) := by
  rw [dense_iff_closure_eq]
  ext ⟨v, hv⟩
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp
    (tailSphere_subset_closure_finOneSqrtRat_inter n hv) ε hε
  exact ⟨⟨w, hw.2⟩, hw, hdist⟩

end DenseFinOneSqrtRat

/-! ### 5. Very Orthonormal Sequences -/

section VeryOrthonormal

/-- Definition `\label{def-very}`: a sequence $(v_n)_{n \in \mathbb{N}}$ in $\ell_2$ is *very
orthonormal* if $v_n \in Fin_1(\sqrt{\mathbb{Q}})$ for all $n$, $\langle v_n, v_m\rangle = 0$
for all $m \neq n$, and $v_n(m) = 0$ for all $m < n$. -/
@[expose] def IsVeryOrthonormal (v : ℕ → L2) : Prop :=
  (∀ n : ℕ, v n ∈ FinOneSqrtRat) ∧
    (∀ m n : ℕ, m ≠ n → inner ℂ (v n) (v m) = 0) ∧
    (∀ n m : ℕ, m < n → v n m = 0)

/-- Definitional unfolding of `IsVeryOrthonormal`. -/
theorem isVeryOrthonormal_def (v : ℕ → L2) :
    IsVeryOrthonormal v =
      ((∀ n : ℕ, v n ∈ FinOneSqrtRat) ∧
        (∀ m n : ℕ, m ≠ n → inner ℂ (v n) (v m) = 0) ∧
        (∀ n m : ℕ, m < n → v n m = 0)) := rfl

/-- Characterization of `IsVeryOrthonormal`. -/
@[simp, grind =]
theorem isVeryOrthonormal_iff {v : ℕ → L2} :
    IsVeryOrthonormal v ↔
      (∀ n : ℕ, v n ∈ FinOneSqrtRat) ∧
        (∀ m n : ℕ, m ≠ n → inner ℂ (v n) (v m) = 0) ∧
        (∀ n m : ℕ, m < n → v n m = 0) := Iff.rfl

theorem IsVeryOrthonormal.mem_finOneSqrtRat {v : ℕ → L2} (hv : IsVeryOrthonormal v) (n : ℕ) :
    v n ∈ FinOneSqrtRat := hv.1 n

theorem IsVeryOrthonormal.inner_eq_zero {v : ℕ → L2} (hv : IsVeryOrthonormal v)
    {m n : ℕ} (hmn : m ≠ n) : inner ℂ (v n) (v m) = 0 := hv.2.1 m n hmn

theorem IsVeryOrthonormal.apply_eq_zero_of_lt {v : ℕ → L2} (hv : IsVeryOrthonormal v)
    {n m : ℕ} (hmn : m < n) : v n m = 0 := hv.2.2 n m hmn

theorem IsVeryOrthonormal.orthonormal {v : ℕ → L2} (hv : IsVeryOrthonormal v) :
    Orthonormal ℂ v :=
  ⟨fun n ↦ (hv.1 n).1, fun {m n} hmn ↦ hv.2.1 n m hmn.symm⟩

theorem IsVeryOrthonormal.mem_tailSphere {v : ℕ → L2} (hv : IsVeryOrthonormal v) (n : ℕ) :
    v n ∈ tailSphere n :=
  ⟨(hv.1 n).1, fun _ hm ↦ hv.2.2 n _ hm⟩

/-- The canonical coordinate basis of $\ell_2$ is very orthonormal. -/
theorem isVeryOrthonormal_single :
    IsVeryOrthonormal (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) := by
  refine ⟨single_mem_finOneSqrtRat, fun m n hmn ↦ ?_, fun n m hmn ↦ ?_⟩
  · rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn.symm, inner_zero_right]
  · simp [lp.single_apply, hmn.ne]

end VeryOrthonormal

/-! ### 6. Decay of Compact Operators on Orthonormal and Very Orthonormal Sequences -/

section CompactOperators

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_finset_vecs_norm_sq_eq_sum_inner {R : L2 →L[ℂ] L2}
    (hR : (R : L2 →ₗ[ℂ] L2).HasFiniteRange) :
    ∃ (d : ℕ) (w : Fin d → L2), ∀ x : L2, ‖R x‖ ^ 2 = ∑ i : Fin d, ‖inner ℂ (w i) x‖ ^ 2 := by
  let W : Submodule ℂ L2 := LinearMap.range (R : L2 →ₗ[ℂ] L2)
  have : FiniteDimensional ℂ W := .of_fg hR
  let b := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, fun i ↦ (ContinuousLinearMap.adjoint R) (b i : L2), fun x ↦ ?_⟩
  have hparseval := b.sum_sq_norm_inner_right ⟨R x, ⟨x, rfl⟩⟩
  have hcoe : ‖(⟨R x, ⟨x, rfl⟩⟩ : W)‖ ^ 2 = ‖R x‖ ^ 2 := rfl
  rw [← hcoe, ← hparseval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      inner ℂ (b i) (⟨R x, ⟨x, rfl⟩⟩ : W) =
        inner ℂ ((ContinuousLinearMap.adjoint R) (b i : L2)) x := by
    change inner ℂ (b i : L2) (R x) = inner ℂ ((ContinuousLinearMap.adjoint R) (b i : L2)) x
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hinner]

private lemma tendsto_norm_finiteRange_orthonormal {R : L2 →L[ℂ] L2}
    (hR : (R : L2 →ₗ[ℂ] L2).HasFiniteRange) {v : ℕ → L2} (hv : Orthonormal ℂ v) :
    Tendsto (fun n ↦ ‖R (v n)‖) atTop (𝓝 0) := by
  obtain ⟨d, w, hnorm_sq⟩ := exists_finset_vecs_norm_sq_eq_sum_inner hR
  have hlim_sq : Tendsto (fun n ↦ ‖R (v n)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    refine tendsto_finset_sum_zero Finset.univ fun i _ ↦ ?_
    have hsum := (hv.inner_products_summable (w i)).tendsto_atTop_zero
    refine Tendsto.congr (fun n ↦ ?_) hsum
    rw [norm_inner_symm]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlim_sq.sqrt

/-- Lemma `\label{compact_Conway}`: for any compact operator $K \in \mathcal{K}(\ell_2)$ and any
orthonormal sequence $(v_n)_{n \in \mathbb{N}}$ in $\ell_2$, $\lim_{n \to \infty} \|K(v_n)\| = 0$.
-/
theorem tendsto_norm_compact_orthonormal {K : L2 →L[ℂ] L2}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2)
    {v : ℕ → L2} (hv : Orthonormal ℂ v) :
    Tendsto (fun n ↦ ‖K (v n)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hRfin, hKR⟩ := ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le
    (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hK) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_norm_finiteRange_orthonormal hRfin hv) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hRn : ‖R (v n)‖ < ε / 2 := by simpa [Real.dist_eq] using hN n hn
  have hsplit : K (v n) = (K - R) (v n) + R (v n) := by
    rw [sub_apply, sub_add_cancel]
  calc ‖K (v n)‖ = ‖(K - R) (v n) + R (v n)‖ := by rw [hsplit]
    _ ≤ ‖(K - R) (v n)‖ + ‖R (v n)‖ := norm_add_le _ _
    _ ≤ ‖K - R‖ * ‖v n‖ + ‖R (v n)‖ := add_le_add_left ((K - R).le_opNorm _) _
    _ = ‖K - R‖ + ‖R (v n)‖ := by rw [hv.1 n, mul_one]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hKR hRn
    _ = ε := add_halves ε

private lemma tendsto_opNorm_compact_mul_tailProj {K : L2 →L[ℂ] L2}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) :
    Tendsto (fun m ↦ ‖K * tailProj m‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨R, hRfin, hKR⟩ := ContinuousLinearMap.exists_hasFiniteRange_norm_sub_le
    (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mp hK) hε3
  obtain ⟨d, w, hnorm_sq⟩ := exists_finset_vecs_norm_sq_eq_sum_inner hRfin
  let δ : ℝ := (ε / 3) / (d + 1 : ℝ)
  have hδ : 0 < δ := div_pos hε3 (by positivity)
  have hev : ∀ᶠ m in atTop, ∀ i : Fin d, ‖tailProj m (w i)‖ < δ := by
    rw [eventually_all]
    intro i
    filter_upwards [(tendsto_tailProj_norm_apply (w i)).eventually (Metric.ball_mem_nhds 0 hδ)]
      with m hm
    simpa [Real.dist_eq] using hm
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hR_op : ‖R * tailProj m‖ ≤ ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε3.le fun y ↦ ?_
    have hsq : ‖(R * tailProj m) y‖ ^ 2 ≤ ((ε / 3) * ‖y‖) ^ 2 := by
      change ‖R (tailProj m y)‖ ^ 2 ≤ ((ε / 3) * ‖y‖) ^ 2
      rw [hnorm_sq]
      calc
        ∑ i : Fin d, ‖inner ℂ (w i) (tailProj m y)‖ ^ 2
          = ∑ i : Fin d, ‖inner ℂ (tailProj m (w i)) y‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hsymm : inner ℂ (tailProj m (w i)) y = inner ℂ (w i) (tailProj m y) :=
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
                  (isStarProjection_tailProj m).isSelfAdjoint) (w i) y
              rw [hsymm]
        _ ≤ ∑ _i : Fin d, (δ * ‖y‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hcs : ‖inner ℂ (tailProj m (w i)) y‖ ≤ δ * ‖y‖ :=
                (norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_right (hM m hm i).le (norm_nonneg y))
              exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = (d : ℝ) * (δ * ‖y‖) ^ 2 := by simp
        _ ≤ ((d + 1 : ℝ) * δ * ‖y‖) ^ 2 := by
              have hd_le : (d : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
              calc (d : ℝ) * (δ * ‖y‖) ^ 2 ≤ (d + 1 : ℝ) ^ 2 * (δ * ‖y‖) ^ 2 :=
                    mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
                _ = ((d + 1 : ℝ) * δ * ‖y‖) ^ 2 := by ring
        _ = ((ε / 3) * ‖y‖) ^ 2 := by dsimp only [δ]; field_simp
    have hnonneg : 0 ≤ (ε / 3) * ‖y‖ := mul_nonneg hε3.le (norm_nonneg y)
    nlinarith [norm_nonneg ((R * tailProj m) y)]
  have h1 : ‖K - R‖ * ‖tailProj m‖ ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (isStarProjection_tailProj m).norm_le (norm_nonneg _)).trans
      ((mul_one _).trans_le hKR)
  calc ‖K * tailProj m‖ = ‖(K - R) * tailProj m + R * tailProj m‖ := by
        rw [sub_mul, sub_add_cancel]
    _ ≤ ‖(K - R) * tailProj m‖ + ‖R * tailProj m‖ := norm_add_le _ _
    _ ≤ ‖K - R‖ * ‖tailProj m‖ + ‖R * tailProj m‖ := add_le_add_left (norm_mul_le _ _) _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 hR_op
    _ < ε := by linarith

/-- Lemma `\label{compact-very}`: for every compact operator $K \in \mathcal{K}(\ell_2)$, there
exists $f_K : \mathbb{N} \to \mathbb{N}$ such that for every very orthonormal sequence
$(v_m)_{m \in \mathbb{N}}$, every $n \in \mathbb{N}$, and every $m \ge f_K(n)$,
$\|K(v_m)\| \le \frac{1}{n + 1}$. -/
theorem exists_modulus_compact_veryOrthonormal {K : L2 →L[ℂ] L2}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) :
    ∃ f_K : ℕ → ℕ, ∀ {v : ℕ → L2}, IsVeryOrthonormal v →
      ∀ n m : ℕ, f_K n ≤ m → ‖K (v m)‖ ≤ 1 / (n + 1 : ℝ) := by
  have hex : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ‖K * tailProj m‖ ≤ 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_opNorm_compact_mul_tailProj hK)
      (1 / (n + 1 : ℝ)) hpos
    refine ⟨M, fun m hm ↦ ?_⟩
    have hlt := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le
  choose f_K hf_K using hex
  refine ⟨f_K, fun {v} hv n m hm ↦ ?_⟩
  have htail : tailProj m (v m) = v m :=
    tailProj_apply_eq_self fun k hk ↦ hv.apply_eq_zero_of_lt hk
  have happ : (K * tailProj m) (v m) = K (v m) := by
    change K (tailProj m (v m)) = K (v m); rw [htail]
  calc ‖K (v m)‖ = ‖(K * tailProj m) (v m)‖ := congrArg Norm.norm happ.symm
    _ ≤ ‖K * tailProj m‖ * ‖v m‖ := (K * tailProj m).le_opNorm _
    _ = ‖K * tailProj m‖ := by rw [(hv.1 m).1, mul_one]
    _ ≤ 1 / (n + 1 : ℝ) := hf_K n m hm

end CompactOperators

/-! ### 7. Very Orthonormal Sequences Almost in the Range of Non-Compact Projections -/

section NoncompactProjections

private lemma exists_orthonormal_in_range_of_noncompact_proj (E : L2 →L[ℂ] L2)
    (hE : IsStarProjection E)
    (hE_nc : E ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) :
    ∃ e : ℕ → L2, Orthonormal ℂ e ∧ ∀ m : ℕ, E (e m) = e m := by
  have hclosed : IsClosed (E.range : Set L2) := by
    have heq : (E.range : Set L2) =
        ((ContinuousLinearMap.id ℂ L2 - E).ker : Set L2) := by
      ext x
      simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
      refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
      rintro ⟨y, rfl⟩
      exact (DFunLike.congr_fun hE.isIdempotentElem.eq y).symm
    rw [heq]
    exact (ContinuousLinearMap.id ℂ L2 - E).isClosed_ker
  have : CompleteSpace E.range := hclosed.completeSpace_coe
  have hE_eq : E = E.range.starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp hE).choose_spec
  have hnot_fin : ¬ FiniteDimensional ℂ E.range := by
    intro hfin
    have hfg : ((E : L2 →L[ℂ] L2) : L2 →ₗ[ℂ] L2).HasFiniteRange :=
      Module.Finite.iff_fg.mp hfin
    exact hE_nc (ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr hfg.isCompactOperator)
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ E.range
  have hinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    let _ : Fintype ι := Fintype.ofFinite ι
    exact hnot_fin b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let e : ℕ → L2 := fun m ↦ (b (emb m) : L2)
  refine ⟨e, ?_, fun m ↦ ?_⟩
  · have horth_sub : Orthonormal ℂ (fun m ↦ b (emb m)) := b.orthonormal.comp emb emb.injective
    exact E.range.subtypeₗᵢ.orthonormal_comp_iff.mp horth_sub
  · have hmem : e m ∈ E.range := (b (emb m)).2
    rw [hE_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hmem

private lemma exists_next_veryOrthonormal_proj_step {E : L2 →L[ℂ] L2}
    (hE : IsStarProjection E)
    (hE_nc : E ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2)
    (n : ℕ) (prev : Fin n → L2) (hprev_fin : ∀ i : Fin n, prev i ∈ FinOneSqrtRat) :
    ∃ w : L2, w ∈ FinOneSqrtRat ∧
      (∀ i : Fin n, inner ℂ w (prev i) = 0) ∧
      (∀ m < n, w m = 0) ∧
      1 - 1 / (n + 1 : ℝ) < ‖E w‖ := by
  classical
  have hsupp_fin : (⋃ i : Fin n, {m : ℕ | prev i m ≠ 0}).Finite :=
    Set.finite_iUnion fun i ↦ FinOneSqrtRat.finite_support (hprev_fin i)
  obtain ⟨K₀, hK₀⟩ := hsupp_fin.bddAbove
  let k : ℕ := max n (K₀ + 1)
  have hnk : n ≤ k := le_max_left _ _
  have hprev_zero : ∀ (i : Fin n) (m : ℕ), k ≤ m → prev i m = 0 := by
    intro i m hm
    by_contra hnz
    have hle : m ≤ K₀ := hK₀ (Set.mem_iUnion.mpr ⟨i, hnz⟩)
    have : K₀ + 1 ≤ k := le_max_right _ _
    omega
  obtain ⟨e, he_orth, he_range⟩ := exists_orthonormal_in_range_of_noncompact_proj E hE hE_nc
  have hEhk_cpt : E * headProj k ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
    rw [ContinuousLinearMap.mem_compactTwoSidedIdeal_iff]
    exact (hasFiniteRange_headProj k).isCompactOperator.mul_left E
  set ε : ℝ := 1 / (4 * (n + 1 : ℝ))
  have hε : 0 < ε := by positivity
  have hε_le_third : ε ≤ 1 / 3 := by
    dsimp only [ε]
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
    (tendsto_norm_compact_orthonormal hEhk_cpt he_orth) ε hε
  have hEhk_le : ‖E (headProj k (e M))‖ ≤ ε := by
    have hlt := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact hlt.le
  let t : L2 := tailProj k (e M)
  have hEt_ge : 1 - ε ≤ ‖E t‖ := by
    have hsplit : e M = E (headProj k (e M)) + E t := by
      conv_lhs => rw [← he_range M, ← headProj_add_tailProj k (e M), map_add]
    have h1 : (1 : ℝ) ≤ ‖E (headProj k (e M))‖ + ‖E t‖ := by
      calc (1 : ℝ) = ‖e M‖ := (he_orth.1 M).symm
        _ = ‖E (headProj k (e M)) + E t‖ := by rw [← hsplit]
        _ ≤ ‖E (headProj k (e M))‖ + ‖E t‖ := norm_add_le _ _
    linarith
  have ht_le_one : ‖t‖ ≤ 1 := by
    calc ‖t‖ ≤ ‖tailProj k‖ * ‖e M‖ := (tailProj k).le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul (isStarProjection_tailProj k).norm_le (he_orth.1 M).le
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have ht_ge : 1 - ε ≤ ‖t‖ := by
    calc 1 - ε ≤ ‖E t‖ := hEt_ge
      _ ≤ ‖E‖ * ‖t‖ := E.le_opNorm t
      _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hE.norm_le (norm_nonneg t)
      _ = ‖t‖ := one_mul _
  have ht_pos : 0 < ‖t‖ := by linarith
  let u : L2 := ((‖t‖⁻¹ : ℝ) : ℂ) • t
  have hu_mem : u ∈ tailSphere k := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
        inv_mul_cancel₀ ht_pos.ne']
    · simp only [u, t, lp.coeFn_smul, Pi.smul_apply, tailProj_apply, hj.not_ge, ↓reduceIte,
        smul_zero]
  have hu_t_dist : ‖u - t‖ ≤ ε := by
    have hdiff : u - t = (((‖t‖⁻¹ - 1 : ℝ)) : ℂ) • t := by
      simp only [u, sub_smul, one_smul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr ht_le_one)),
      sub_mul, inv_mul_cancel₀ ht_pos.ne', one_mul]
    linarith
  obtain ⟨w, hw_mem, hw_u⟩ := Metric.mem_closure_iff.mp
    (tailSphere_subset_closure_finOneSqrtRat_inter k hu_mem) ε hε
  rw [dist_comm, dist_eq_norm] at hw_u
  have hw_tail : ∀ j < k, w j = 0 := hw_mem.2.2
  refine ⟨w, hw_mem.1, fun i ↦ ?_, fun m hm ↦ hw_tail m (hm.trans_le hnk), ?_⟩
  · rw [lp.inner_eq_tsum]
    have hzero : ∀ m : ℕ, inner ℂ (w m) (prev i m) = 0 := fun m ↦ by
      by_cases hmk : m < k
      · simp [hw_tail m hmk]
      · simp [hprev_zero i m (not_lt.mp hmk)]
    simp_rw [hzero]; exact tsum_zero
  · have hwt : ‖w - t‖ ≤ 2 * ε := by
      calc ‖w - t‖ = ‖(w - u) + (u - t)‖ := by abel_nf
        _ ≤ ‖w - u‖ + ‖u - t‖ := norm_add_le _ _
        _ ≤ ε + ε := add_le_add hw_u.le hu_t_dist
        _ = 2 * ε := by ring
    have hEwt : ‖E w - E t‖ ≤ 2 * ε := by
      calc ‖E w - E t‖ = ‖E (w - t)‖ := by rw [map_sub]
        _ ≤ ‖E‖ * ‖w - t‖ := E.le_opNorm _
        _ ≤ 1 * (2 * ε) := mul_le_mul hE.norm_le hwt (norm_nonneg _) zero_le_one
        _ = 2 * ε := one_mul _
    have hEt_le : ‖E t‖ ≤ ‖E w‖ + ‖E w - E t‖ := by
      calc ‖E t‖ = ‖E w - (E w - E t)‖ := by abel_nf
        _ ≤ ‖E w‖ + ‖E w - E t‖ := norm_sub_le _ _
    have h4ε : 4 * ε = 1 / (n + 1 : ℝ) := by dsimp only [ε]; field_simp
    linarith

/-- Strict lower-bound variant of Lemma `\label{projection-very}`: if $E \in \mathcal{B}(\ell_2)$
is a non-compact projection, then there exists a very orthonormal sequence $(v_n)$ in $\ell_2$
such that $\|E(v_n)\| > 1 - \frac{1}{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem exists_veryOrthonormal_strict_of_noncompact_proj {E : L2 →L[ℂ] L2}
    (hE : IsStarProjection E)
    (hE_nc : E ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) :
    ∃ v : ℕ → L2, IsVeryOrthonormal v ∧
      ∀ n : ℕ, 1 - 1 / (n + 1 : ℝ) < ‖E (v n)‖ := by
  let P : (n : ℕ) → (Fin n → L2) → Prop := fun n f ↦
    (∀ i : Fin n, f i ∈ FinOneSqrtRat) ∧
    (∀ i j : Fin n, i ≠ j → inner ℂ (f j) (f i) = 0) ∧
    (∀ (i : Fin n) (m : ℕ), m < i.1 → f i m = 0) ∧
    (∀ i : Fin n, 1 - 1 / (i.1 + 1 : ℝ) < ‖E (f i)‖)
  have hstep : ∀ (n : ℕ) (f : Fin n → L2), P n f →
      ∃ w : L2, P (n + 1) (Fin.snoc f w) := by
    intro n f hf
    obtain ⟨w, hw_fin, hw_orth, hw_zero, hw_norm⟩ :=
      exists_next_veryOrthonormal_proj_step hE hE_nc n f hf.1
    refine ⟨w, fun i ↦ ?_, fun i j hij ↦ ?_, fun i m hm ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hw_fin
      · simpa using hf.1 j
    · revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij; exact False.elim (hij rfl)
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, ← inner_conj_symm, hw_orth j', map_zero]
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hw_orth i'
      · intro hij; simp only [Fin.snoc_castSucc]
        exact hf.2.1 i' j' fun h ↦ hij (by simp [h])
    · revert hm
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro hm; simp only [Fin.snoc_last] at hm ⊢; exact hw_zero m hm
      · intro hm; simp only [Fin.snoc_castSucc] at hm ⊢; exact hf.2.2.1 j m hm
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]; exact hw_norm
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hf.2.2.2 j
  have hbase : P 0 Fin.elim0 :=
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let build : (n : ℕ) → {f : Fin n → L2 // P n f} :=
    Nat.rec ⟨Fin.elim0, hbase⟩ fun n ih ↦
      ⟨Fin.snoc ih.1 (Classical.choose (hstep n ih.1 ih.2)),
       Classical.choose_spec (hstep n ih.1 ih.2)⟩
  have hbuild_mono : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (build n).1 (Fin.castLE hmn i) = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro _; rfl
    | @step d hml ih =>
        intro i
        have hcast : Fin.castLE (Nat.le_succ_of_le hml) i = (Fin.castLE hml i).castSucc :=
          Fin.ext rfl
        dsimp only [build]
        rw [hcast, Fin.snoc_castSucc]
        exact ih i
  let v : ℕ → L2 := fun n ↦ (build (n + 1)).1 (Fin.last n)
  have hv_eq : ∀ {k n : ℕ} (hkn : k < n), (build n).1 ⟨k, hkn⟩ = v k := by
    intro k n hkn
    have h := hbuild_mono hkn (Fin.last k)
    have hidx : Fin.castLE hkn (Fin.last k) = (⟨k, hkn⟩ : Fin n) := Fin.ext rfl
    rwa [hidx] at h
  refine ⟨v, ⟨fun n ↦ (build (n + 1)).2.1 (Fin.last n), fun m n hmn ↦ ?_, fun n m hmn ↦ ?_⟩,
    fun n ↦ ?_⟩
  · let N := max m n + 1
    have hmN : m < N := Nat.lt_succ_of_le (le_max_left m n)
    have hnN : n < N := Nat.lt_succ_of_le (le_max_right m n)
    rw [← hv_eq hmN, ← hv_eq hnN]
    exact (build N).2.2.1 ⟨m, hmN⟩ ⟨n, hnN⟩ (fun h ↦ hmn (Fin.mk.inj h))
  · simpa [v] using (build (n + 1)).2.2.2.1 (Fin.last n) m hmn
  · simpa [v] using (build (n + 1)).2.2.2.2 (Fin.last n)

/-- Lemma `\label{projection-very}`: if $E \in \mathcal{B}(\ell_2)$ is a non-compact projection,
then there exists a very orthonormal sequence $(v_n)_{n \in \mathbb{N}}$ in $\ell_2$ such that
$\|E(v_n)\| \ge 1 - \frac{1}{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem exists_veryOrthonormal_of_noncompact_proj {E : L2 →L[ℂ] L2}
    (hE : IsStarProjection E)
    (hE_nc : E ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) :
    ∃ v : ℕ → L2, IsVeryOrthonormal v ∧
      ∀ n : ℕ, 1 - 1 / (n + 1 : ℝ) ≤ ‖E (v n)‖ := by
  obtain ⟨v, hv, hlt⟩ := exists_veryOrthonormal_strict_of_noncompact_proj hE hE_nc
  exact ⟨v, hv, fun n ↦ (hlt n).le⟩

end NoncompactProjections

/-! ### 8. Inner-Product Estimates for Nearly Fixed Vectors -/

section ProjectionInnerEstimates

theorem norm_sq_eq_norm_proj_sq_add_norm_proj_sub_sq {P : L2 →L[ℂ] L2}
    (hP : IsStarProjection P) (v : L2) :
    ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖P v - v‖ ^ 2 := by
  have horth : inner ℂ (P v) (v - P v) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, map_sub]
    have hPPv : P (P v) = P v := DFunLike.congr_fun hP.isIdempotentElem.eq v
    rw [hPPv, sub_self, inner_zero_right]
  have hsplit : v = P v + (v - P v) := (add_sub_cancel (P v) v).symm
  have hpyth : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [@norm_add_sq ℂ, horth, RCLike.zero_re, mul_zero, add_zero]
  rwa [norm_sub_rev] at hpyth

/-- Lemma `\label{rachunki}` (part 1): if $P \in \mathcal{B}(\ell_2)$ is a projection and
$v \in \ell_2$ satisfies $\|v\| = 1$ and $\|P(v)\| > 99 / 100$, then $\|P(v) - v\| < 15 / 100$. -/
theorem norm_proj_sub_lt_of_gt {P : L2 →L[ℂ] L2} (hP : IsStarProjection P)
    {v : L2} (hv : ‖v‖ = 1) (hPv : (99 / 100 : ℝ) < ‖P v‖) :
    ‖P v - v‖ < 15 / 100 := by
  have hpyth := norm_sq_eq_norm_proj_sq_add_norm_proj_sub_sq hP v
  rw [hv, one_pow] at hpyth
  nlinarith [norm_nonneg (P v - v)]

/-- Lemma `\label{rachunki}` (part 2): if $P, Q \in \mathcal{B}(\ell_2)$ are projections and
$v \in \ell_2$ satisfies $\|v\| = 1$ and $\|P(v)\|, \|Q(v)\| > 99 / 100$, then
$|\langle P(v), Q(v) \rangle| > 1 / 2$. -/
theorem norm_inner_proj_gt_of_gt {P Q : L2 →L[ℂ] L2}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {v : L2} (hv : ‖v‖ = 1)
    (hPv : (99 / 100 : ℝ) < ‖P v‖) (hQv : (99 / 100 : ℝ) < ‖Q v‖) :
    (1 / 2 : ℝ) < ‖inner ℂ (P v) (Q v)‖ := by
  have hPv_sub : ‖P v - v‖ < 15 / 100 := norm_proj_sub_lt_of_gt hP hv hPv
  have hQv_sub : ‖Q v - v‖ < 15 / 100 := norm_proj_sub_lt_of_gt hQ hv hQv
  have hPv_le : ‖P v‖ ≤ 1 := by
    calc ‖P v‖ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
      _ ≤ 1 * 1 := mul_le_mul hP.norm_le hv.le (norm_nonneg v) zero_le_one
      _ = 1 := one_mul 1
  have hQv_le : ‖Q v‖ ≤ 1 := by
    calc ‖Q v‖ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm v
      _ ≤ 1 * 1 := mul_le_mul hQ.norm_le hv.le (norm_nonneg v) zero_le_one
      _ = 1 := one_mul 1
  have hid : inner ℂ v v =
      inner ℂ (P v) (Q v) - inner ℂ (P v - v) (Q v) - inner ℂ (P v) (Q v - v) +
        inner ℂ (P v - v) (Q v - v) := by
    simp only [inner_sub_left, inner_sub_right]; abel
  have h1 : (1 : ℝ) = ‖inner ℂ v v‖ := by
    rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have h2 : ‖inner ℂ v v‖ ≤
      ‖inner ℂ (P v) (Q v)‖ + ‖inner ℂ (P v - v) (Q v)‖ + ‖inner ℂ (P v) (Q v - v)‖ +
        ‖inner ℂ (P v - v) (Q v - v)‖ := by
    rw [hid]
    have h_a := norm_add_le
      (inner ℂ (P v) (Q v) - inner ℂ (P v - v) (Q v) - inner ℂ (P v) (Q v - v))
      (inner ℂ (P v - v) (Q v - v))
    have h_b := norm_sub_le
      (inner ℂ (P v) (Q v) - inner ℂ (P v - v) (Q v))
      (inner ℂ (P v) (Q v - v))
    have h_c := norm_sub_le
      (inner ℂ (P v) (Q v))
      (inner ℂ (P v - v) (Q v))
    linarith
  have hcs1 : ‖inner ℂ (P v - v) (Q v)‖ ≤ 15 / 100 :=
    (norm_inner_le_norm (P v - v) (Q v)).trans (by nlinarith [norm_nonneg (Q v)])
  have hcs2 : ‖inner ℂ (P v) (Q v - v)‖ ≤ 15 / 100 :=
    (norm_inner_le_norm (P v) (Q v - v)).trans (by nlinarith [norm_nonneg (P v)])
  have hcs3 : ‖inner ℂ (P v - v) (Q v - v)‖ ≤ (15 / 100) * (15 / 100) :=
    (norm_inner_le_norm (P v - v) (Q v - v)).trans
      (mul_le_mul hPv_sub.le hQv_sub.le (norm_nonneg (Q v - v)) (by norm_num))
  linarith

end ProjectionInnerEstimates

/-! ### 9. Lifting Star Projections from the Calkin Algebra (`[Farah, Lemma 3.1.13]`) -/

section CalkinProjectionLifting

local instance instCFCCLL2 : ContinuousFunctionalCalculus ℂ (L2 →L[ℂ] L2) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

local instance instCFCCCalkin :
    ContinuousFunctionalCalculus ℂ (ContinuousLinearMap.CalkinAlgebra ℂ L2) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

local instance instCFCRLL2 : ContinuousFunctionalCalculus ℝ (L2 →L[ℂ] L2) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance instCFCRCalkin :
    ContinuousFunctionalCalculus ℝ (ContinuousLinearMap.CalkinAlgebra ℂ L2) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- Projection lifting in the Calkin algebra (`[Farah, Lemma 3.1.13]`): every star projection
$p \in \mathcal{Q}(\ell_2)$ lifts along $\pi : \mathcal{B}(\ell_2) \to \mathcal{Q}(\ell_2)$ to a
star projection $P \in \mathcal{B}(\ell_2)$ with $\pi(P) = p$. -/
theorem exists_isStarProjection_calkinMk_eq
    {p : ContinuousLinearMap.CalkinAlgebra ℂ L2} (hp : IsStarProjection p) :
    ∃ P : L2 →L[ℂ] L2, IsStarProjection P ∧ ContinuousLinearMap.calkinMk ℂ L2 P = p := by
  have _ : IsScalarTower ℝ ℂ (ContinuousLinearMap.CalkinAlgebra ℂ L2) :=
    TwoSidedIdeal.Quotient.instIsScalarTowerRealComplex
      (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2)
  obtain ⟨b, hb, hπb, -⟩ := TwoSidedIdeal.Quotient.exists_isSelfAdjoint_lift_norm_eq
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ L2) hp.isSelfAdjoint
  have hmk_b : ContinuousLinearMap.calkinMk ℂ L2 b = p := by
    rw [ContinuousLinearMap.calkinMk_eq_quotientMk, ← TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
    exact hπb
  have hπb' : ContinuousLinearMap.calkinStarAlgHom L2 b = p := by
    rw [ContinuousLinearMap.calkinStarAlgHom_apply]; exact hmk_b
  let χ : ℝ → ℝ := (Set.Ioi (1 / 2 : ℝ)).indicator 1
  let P : L2 →L[ℂ] L2 := cfc χ b
  refine ⟨P, TauCeti.isStarProjection_cfc_indicator b (Set.Ioi (1 / 2 : ℝ)), ?_⟩
  have hspec_p : spectrum ℝ p ⊆ ({0, 1} : Set ℝ) :=
    (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hp).1
  have hnot_ess : (1 / 2 : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ b := by
    rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk b, hmk_b]
    intro hmem
    have hmem' : (algebraMap ℝ ℂ (1 / 2 : ℝ)) ∈ spectrum ℂ p := by
      convert hmem using 1; norm_num
    have hmem_R : (1 / 2 : ℝ) ∈ spectrum ℝ p := (spectrum.algebraMap_mem_iff ℂ).mp hmem'
    rcases hspec_p hmem_R with h0 | h1
    · norm_num at h0
    · norm_num at h1
  have hnot_acc_C : ¬ AccPt (1 / 2 : ℂ) (𝓟 (spectrum ℂ b)) := by
    by_cases hmem : (1 / 2 : ℂ) ∈ spectrum ℂ b
    · exact ((ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hb).mp
        ⟨hmem, hnot_ess⟩).2.1
    · intro hacc
      exact hmem ((spectrum.isClosed (𝕜 := ℂ) b).closure_eq ▸
        mem_closure_iff_clusterPt.mpr hacc.clusterPt)
  have hnot_acc_R : ¬ AccPt (1 / 2 : ℝ) (𝓟 (spectrum ℝ b)) := by
    intro hacc
    rw [accPt_iff_frequently] at hacc
    rw [accPt_iff_frequently] at hnot_acc_C
    refine hnot_acc_C ?_
    have hpre : {t : ℝ | t ≠ 1 / 2 ∧ t ∈ spectrum ℝ b} ⊆
        (fun t : ℝ ↦ (t : ℂ)) ⁻¹' {z : ℂ | z ≠ 1 / 2 ∧ z ∈ spectrum ℂ b} := by
      rintro t ⟨ht1, ht2⟩
      refine ⟨fun h ↦ ht1 (Complex.ofReal_injective (by simpa using h)), ?_⟩
      rw [spectrum.mem_iff] at ht2 ⊢
      dsimp only
      rwa [← Complex.coe_algebraMap, ← IsScalarTower.algebraMap_apply ℝ ℂ (L2 →L[ℂ] L2) t]
    have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 (1 / 2 : ℝ)) (𝓝 (1 / 2 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 / 2 : ℝ))
    exact hlim.frequently (hacc.mono hpre)
  have hcont_χ : ContinuousOn χ (spectrum ℝ b) := by
    intro x _
    rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | rfl | hgt
    · refine ContinuousAt.continuousWithinAt ?_
      have hev : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        have hnot : y ∉ Set.Ioi (1 / 2 : ℝ) := not_lt.mpr (le_of_lt hy)
        simp only [χ, Pi.zero_apply, Set.indicator_of_notMem hnot]
      exact continuousAt_const.congr hev.symm
    · rw [accPt_iff_frequently, not_frequently] at hnot_acc_R
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨r, hr, hU⟩ := Metric.eventually_nhds_iff.mp hnot_acc_R
      refine ⟨r, hr, fun y hy hy_dist ↦ ?_⟩
      have hy_eq : y = 1 / 2 := by
        by_contra hne; exact hU hy_dist ⟨hne, hy⟩
      subst hy_eq; simpa using hε
    · refine ContinuousAt.continuousWithinAt ?_
      have hev : χ =ᶠ[𝓝 x] 1 := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp only [χ, Pi.one_apply, Set.indicator_of_mem hy]
      exact continuousAt_const.congr hev.symm
  have hπ_cont : Continuous (ContinuousLinearMap.calkinStarAlgHom L2) := by
    refine AddMonoidHomClass.continuous_of_bound (ContinuousLinearMap.calkinStarAlgHom L2) 1
      fun T ↦ ?_
    rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.norm_calkinMk, one_mul]
    exact T.essentialNorm_le_opNorm
  rw [← ContinuousLinearMap.calkinStarAlgHom_apply]
  dsimp only [P]
  rw [(ContinuousLinearMap.calkinStarAlgHom L2).map_cfc χ b hcont_χ hπ_cont hb
    (hπb'.symm ▸ hp.isSelfAdjoint), hπb']
  conv_rhs => rw [← cfc_id' ℝ p hp.isSelfAdjoint]
  refine cfc_congr fun t ht ↦ ?_
  rcases hspec_p ht with h0 | h1
  · subst h0; simp [χ]
  · subst h1; simp [χ]; norm_num

end CalkinProjectionLifting

end Papers.arxiv_2412_11191

end
