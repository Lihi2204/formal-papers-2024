module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v1), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2411_14292.SU2ClebschGordan
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.RepresentationTheory.ClassicalGroups.SpecialUnitaryIntegration
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality

/-!
# SU(2) Schur-Weyl Trace-Moment Lower Bounds for Z- and T-Symmetry

Proves the unconditional representation-theoretic trace-moment inequalities on `U(2)` for all
`m : ℕ` underlying the dual SDP lower bounds $\Omega_{\mu_U}^{(m)} - t \Omega_{\mu_D}^{(m)}
\succeq 0$ (Z-symmetry) and $\Omega_{\mu_U}^{(m)} - t \Omega_{\mu_O}^{(m)} \succeq 0$
(T-symmetry) from `arXiv:2411.14292v1` (`PRA_v2.tex`,
Sections III–IV and Appendix), building on the symmetric-power representations and explicit
Clebsch–Gordan decomposition in `Papers.arxiv_2411_14292.SU2ClebschGordan`.

## Main declarations

* `zSymmetry_trace_moment_lower_bound`, `tSymmetry_trace_moment_lower_bound`.
* Re-exports `zLowerConst`, `zLowerConst_def`, `zLowerConst_pos`, `zLowerConst_inv_eq_sum`,
  `tLowerConst`, `tLowerConst_def`, `tLowerConst_pos`, `symRep`, `continuous_symRep`,
  `symRep_isUnitary`, `symRep_isIrreducible` from `SU2ClebschGordan`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_14292

open MeasureTheory Finset Real
open scoped ENNReal InnerProductSpace Matrix

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ
private abbrev O2 := Matrix.orthogonalGroup (Fin 2) ℝ
private abbrev eB (n : ℕ) := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
private abbrev ofRealMat (O : O2) : Mat2 := (O : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal

/-! ### 1. Exact `U(2)` Haar trace-moment formula via Schur orthogonality -/

section U2SchurFormula

private theorem continuous_piKronecker_trace {G : Type*} [TopologicalSpace G] (f : G → Mat2)
    (hf : Continuous f) (m : ℕ) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    Continuous (fun g : G ↦ (Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ f g)).trace) :=
  Continuous.matrix_trace (continuous_const.matrix_mul (continuous_matrix fun σ τ ↦ by
    simp only [Matrix.piKronecker_apply]
    exact continuous_finsetProd _ fun i _ ↦ hf.matrix_elem (σ i) (τ i)))

private theorem inner_sum_orth {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c : ι → ℂ) (f : ι → E) (w : ι → ℝ)
    (horth : ∀ i j, ⟪f i, f j⟫_ℂ = if i = j then (w i : ℂ) else 0) :
    ⟪∑ i : ι, c i • f i, ∑ i : ι, c i • f i⟫_ℂ = ∑ i : ι, (w i : ℂ) * ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, horth i i]; simp only [↓reduceIte]
    rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (c i)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, mul_comm]
  · intro j _ hji; rw [inner_smul_left, inner_smul_right, horth i j]; simp [hji.symm]
  · intro h; exact absurd (mem_univ i) h

private theorem integral_haarProb_su2_norm_sq_trace_eq (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ∫ V : SU2, ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ V.1)).trace‖ ^ 2 ∂TauCeti.haarProb SU2 =
    ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
        ‖blockAt m A r j.1 l.1‖ ^ 2 := by
  let ι := Σ r : Fin (m / 2 + 1), Fin (m - 2 * r.1 + 1) × Fin (m - 2 * r.1 + 1)
  let F : C(SU2, ℂ) := ⟨fun V ↦ star ((Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ V.1)).trace),
    (continuous_piKronecker_trace Subtype.val continuous_subtype_val m A).star⟩
  let toL2 := ContinuousMap.toLp (E := ℂ) 2 (TauCeti.haarProb SU2) ℂ
  have hFL2 : toL2 F = ∑ p : ι, blockAt m A p.1 p.2.1.1 p.2.2.1 •
      ContRepresentation.matrixCoeffLp (symRep (m - 2 * p.1.1)) (continuous_symRep _)
        (eB _ p.2.2) (eB _ p.2.1) := by
    have hF : F = ∑ p : ι, blockAt m A p.1 p.2.1.1 p.2.2.1 •
        ContRepresentation.matrixCoeff (symRep (m - 2 * p.1.1)) (continuous_symRep _)
          (eB _ p.2.2) (eB _ p.2.1) := by
      ext V; simp only [F, ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContRepresentation.matrixCoeff_apply]
      rw [star_trace_conjTranspose_mul_piKronecker_eq m A V.1, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [(Matrix.mem_specialUnitaryGroup_iff.mp V.2).2, star_one, one_pow, one_mul,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only
      rw [symRep_apply]
    conv_lhs => rw [hF, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul]; exact congrArg (_ • ·) (ContRepresentation.matrixCoeffLp_def _ _ _ _).symm
  have horth (p q : ι) :
      ⟪ContRepresentation.matrixCoeffLp (symRep (m - 2 * p.1.1)) (continuous_symRep _)
          (eB _ p.2.2) (eB _ p.2.1),
        ContRepresentation.matrixCoeffLp (symRep (m - 2 * q.1.1)) (continuous_symRep _)
          (eB _ q.2.2) (eB _ q.2.1)⟫_ℂ =
      if p = q then ((((m - 2 * p.1.1 + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
    rcases p with ⟨r, j, l⟩; rcases q with ⟨r', j', l'⟩
    by_cases hr : r = r'
    · subst hr
      rw [ContRepresentation.schur_orthogonality_basis (symRep (m - 2 * r.1)) (continuous_symRep _)
        (symRep_isUnitary _) (symRep_isIrreducible _) (eB _) j l j' l']
      by_cases hjl : j = j' ∧ l = l'
      · simp [hjl.1, hjl.2]
      · have hne : (⟨r, j, l⟩ : ι) ≠ ⟨r, j', l'⟩ := fun h ↦ hjl (by cases h; exact ⟨rfl, rfl⟩)
        simp only [hne, ↓reduceIte]; by_cases hj : j = j' <;> by_cases hl : l = l' <;> simp_all
    · have hne : (⟨r, j, l⟩ : ι) ≠ ⟨r', j', l'⟩ := fun h ↦ hr (congrArg Sigma.fst h)
      have hne_equiv : IsEmpty (ContRepresentation.Equiv (symRep (m - 2 * r.1))
          (symRep (m - 2 * r'.1))) := ⟨fun e ↦ hr (Fin.ext (by
        have h := e.toContinuousLinearEquiv.toLinearEquiv.finrank_eq
        simp only [finrank_euclideanSpace_fin] at h; omega))⟩
      simp only [hne, ↓reduceIte]
      exact ContRepresentation.schur_orthogonality (symRep (m - 2 * r.1)) (continuous_symRep _)
        (symRep (m - 2 * r'.1)) (continuous_symRep _) (symRep_isUnitary _)
        (symRep_isIrreducible _) (symRep_isIrreducible _) hne_equiv _ _ _ _
  have hL : ⟪toL2 F, toL2 F⟫_ℂ = ((∫ V : SU2,
      ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ V.1)).trace‖ ^ 2
      ∂TauCeti.haarProb SU2 : ℝ) : ℂ) := by
    rw [ContinuousMap.inner_toLp, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [F, ContinuousMap.coe_mk, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_star]
  have hR : ⟪toL2 F, toL2 F⟫_ℂ = ((∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
        ‖blockAt m A r j.1 l.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [hFL2, inner_sum_orth (w := fun p : ι ↦ ((m - 2 * p.1.1 + 1 : ℕ) : ℝ)⁻¹) _ _ horth,
      Fintype.sum_sigma]; push_cast
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  exact_mod_cast hL.symm.trans hR

private theorem integral_haarProb_u2_norm_sq_trace_eq (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    ∫ U : U2, ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ U.1)).trace‖ ^ 2 ∂TauCeti.haarProb U2 =
    ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1), ‖blockAt m A r j.1 l.1‖ ^ 2 := by
  let g : U2 → ℝ := fun U ↦ ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ U.1)).trace‖ ^ 2
  rw [TauCeti.integral_haarProb_unitaryGroup_eq_prod_circle_specialUnitaryGroup g
    (((continuous_piKronecker_trace Subtype.val continuous_subtype_val m A).norm).pow 2)]
  have hphase (z : Circle) (V : SU2) :
      g (TauCeti.circleMulSUHom 2 (z, V)) =
        ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ V.1)).trace‖ ^ 2 := by
    have hcoe : (TauCeti.circleMulSUHom 2 (z, V) : Mat2) = (z : ℂ) • V.1 := by
      rw [TauCeti.circleMulSUHom_apply, Submonoid.coe_mul, TauCeti.coe_scalarUnitary,
        TauCeti.coe_suToUHom, Algebra.smul_mul_assoc, one_mul]
    have hpi : Matrix.piKronecker (fun _ : Fin m ↦ (z : ℂ) • V.1) =
        ((z : ℂ) ^ m) • Matrix.piKronecker (fun _ : Fin m ↦ V.1) := by
      ext σ τ; simp [Matrix.piKronecker_apply, Finset.prod_mul_distrib]
    simp only [g, hcoe, hpi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow,
      Circle.norm_coe, one_pow, one_mul]
  simp_rw [hphase]
  rw [integral_const, probReal_univ, one_smul]
  exact integral_haarProb_su2_norm_sq_trace_eq m A

end U2SchurFormula

/-! ### 2. Character orthogonality and Z-symmetry trace-moment lower bound -/

section ZSymmetryBound

private theorem integral_haarProb_char_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (χ : G →* ℂ) (hχ_ne : ∃ g : G, χ g ≠ 1) : ∫ g : G, χ g ∂TauCeti.haarProb G = 0 := by
  obtain ⟨g₀, hg₀⟩ := hχ_ne
  have hinv := MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.haarProb G) (fun g ↦ χ g) g₀
  simp_rw [map_mul, integral_const_mul] at hinv
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hinv, sub_self] :
    (χ g₀ - 1) * ∫ g : G, χ g ∂TauCeti.haarProb G = 0)).resolve_left (sub_ne_zero.mpr hg₀)

private theorem integral_haarProb_norm_sq_char_sum {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (χ : ι → G →* ℂ) (hcont : ∀ i, Continuous (χ i)) (hnorm : ∀ i g, ‖χ i g‖ = 1)
    (hdist : ∀ i j, i ≠ j → ∃ g : G, χ i g ≠ χ j g) (c : ι → ℂ) :
    ∫ g : G, ‖∑ i : ι, c i * χ i g‖ ^ 2 ∂TauCeti.haarProb G = ∑ i : ι, ‖c i‖ ^ 2 := by
  let μ := TauCeti.haarProb G
  have hC : ((∫ g : G, ‖∑ i : ι, c i * χ i g‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((∑ i : ι, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpt (g : G) : ((‖∑ i : ι, c i * χ i g‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι, (c i * star (c j)) * (χ i g * star (χ j g)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_mul]; simp only [← Complex.star_def]; ring
    simp_rw [hpt]
    have hint (i j : ι) : Integrable (fun g : G ↦ (c i * star (c j)) * (χ i g * star (χ j g))) μ :=
      (continuous_const.mul ((hcont i).mul (hcont j).star)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_eq_single i]
    · have h1 (g : G) : χ i g * star (χ i g) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm i g]; norm_num
      simp_rw [h1, mul_one, integral_const, probReal_univ, one_smul, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    · intro j _ hji; rw [integral_const_mul]
      let ψ : G →* ℂ :=
        { toFun := fun g ↦ χ i g * star (χ j g)
          map_one' := by simp
          map_mul' := fun _ _ ↦ by simp [map_mul, star_mul']; ring }
      have hne : ∃ g : G, ψ g ≠ 1 := by
        obtain ⟨g, hg⟩ := hdist i j hji.symm; refine ⟨g, fun h1 ↦ hg ?_⟩
        change χ i g * star (χ j g) = 1 at h1
        have hjj : star (χ j g) * χ j g = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm j g]
          norm_num
        calc χ i g = (χ i g * star (χ j g)) * χ j g := by rw [mul_assoc, hjj, mul_one]
          _ = χ j g := by rw [h1, one_mul]
      change c i * star (c j) * ∫ g : G, ψ g ∂TauCeti.haarProb G = 0
      rw [integral_haarProb_char_eq_zero ψ hne, mul_zero]
    · intro h; exact absurd (mem_univ i) h
  exact_mod_cast hC

private theorem star_trace_monomial_action (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (M : Mat2)
    (jIdx : ℕ → ℕ → ℕ) (hj : ∀ n l, l < n + 1 → jIdx n l < n + 1)
    (c : Fin (m / 2 + 1) → ℂ) (χ : ℕ → ℂ)
    (hact : ∀ (r : Fin (m / 2 + 1)) (l : Fin (m - 2 * r.1 + 1)),
      ∃ μ : ℂ, symOp (m - 2 * r.1) M (eB _ l) = μ • eB _ ⟨jIdx (m - 2 * r.1) l.1, hj _ _ l.2⟩ ∧
        (star M.det) ^ r.1 * star μ = c r * χ (l.1 + r.1)) :
    star ((Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ M)).trace) =
      ∑ w : Fin (m + 1),
        (∑ r ∈ weightSpins m w, c r * blockAt m A r (jIdx (m - 2 * r.1) (w.1 - r.1)) (w.1 - r.1)) *
        χ w.1 := by
  rw [star_trace_conjTranspose_mul_piKronecker_eq m A M]
  have hterm (r : Fin (m / 2 + 1)) :
      (star M.det) ^ r.1 * ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1),
        blockAt m A r j.1 l.1 * ⟪symOp (m - 2 * r.1) M (eB _ l), eB _ j⟫_ℂ =
      ∑ l : Fin (m - 2 * r.1 + 1),
        c r * blockAt m A r (jIdx (m - 2 * r.1) l.1) l.1 * χ (l.1 + r.1) := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    let j₀ : Fin (m - 2 * r.1 + 1) := ⟨jIdx (m - 2 * r.1) l.1, hj _ _ l.2⟩
    obtain ⟨μ, hsym, hμ⟩ := hact r l
    change symOp (m - 2 * r.1) M (eB _ l) = μ • eB _ j₀ at hsym
    rw [Finset.sum_eq_single j₀]
    · rw [hsym, inner_smul_left, orthonormal_iff_ite.mp (eB _).orthonormal]
      simp only [↓reduceIte, mul_one, ← Complex.star_def]
      change (star M.det) ^ r.1 * (blockAt m A r (jIdx (m - 2 * r.1) l.1) l.1 * star μ) =
        c r * blockAt m A r (jIdx (m - 2 * r.1) l.1) l.1 * χ (l.1 + r.1)
      linear_combination blockAt m A r (jIdx (m - 2 * r.1) l.1) l.1 * hμ
    · intro j _ hne; rw [hsym, inner_smul_left, orthonormal_iff_ite.mp (eB _).orthonormal]
      simp [hne.symm]
    · intro h; exact absurd (mem_univ j₀) h
  simp_rw [hterm, Finset.sum_mul]
  have hrew (w : Fin (m + 1)) :
      ∑ r ∈ weightSpins m w, c r * blockAt m A r (jIdx (m - 2 * r.1) (w.1 - r.1)) (w.1 - r.1) *
        χ w.1 =
      ∑ r ∈ weightSpins m w, c r * blockAt m A r (jIdx (m - 2 * r.1) (w.1 - r.1)) (w.1 - r.1) *
        χ (w.1 - r.1 + r.1) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Nat.sub_add_cancel (mem_weightSpins_iff.mp hr).1]
  simp_rw [hrew]
  exact (sum_spin_weight_swap m fun r l ↦
    c r * blockAt m A r (jIdx (m - 2 * r.1) l) l * χ (l + r.1)).symm

private theorem star_trace_diagonal_eq (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (f : Fin 2 → ℂ) :
    star ((Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ Matrix.diagonal f)).trace) =
      ∑ w : Fin (m + 1),
        (∑ r ∈ weightSpins m w, blockAt m A r (w.1 - r.1) (w.1 - r.1)) *
        (star (f 0) ^ (m - w.1) * star (f 1) ^ w.1) := by
  simpa using star_trace_monomial_action m A (Matrix.diagonal f) (fun _ l ↦ l) (fun _ _ h ↦ h)
    (fun _ ↦ 1) (fun w ↦ star (f 0) ^ (m - w) * star (f 1) ^ w) fun r l ↦
    ⟨f 0 ^ (m - 2 * r.1 - l.1) * f 1 ^ l.1, symOp_diagonal_basis _ f l, by
      rw [Matrix.det_diagonal, Fin.prod_univ_two, star_mul', mul_pow, star_mul', star_pow,
        star_pow, one_mul]
      calc _ = (star (f 0) ^ (m - 2 * r.1 - l.1) * star (f 0) ^ r.1) *
            (star (f 1) ^ l.1 * star (f 1) ^ r.1) := by ring
        _ = _ := by
            rw [← pow_add, ← pow_add, show m - 2 * r.1 - l.1 + r.1 = m - (l.1 + r.1) by omega]⟩

/-- Exact representation-theoretic Z-symmetry trace-moment lower bound: for every `m : ℕ` and
every `A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ`, the `U(1)^2` diagonal trace second moment
is bounded above by `(zLowerConst m)⁻¹` times the full `U(2)` Haar trace second moment. -/
theorem zSymmetry_trace_moment_lower_bound (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    zLowerConst m *
        (∫ z : Fin 2 → Circle,
          ‖(Aᴴ * Matrix.piKronecker
              (fun _ : Fin m ↦ Matrix.diagonal (fun j ↦ (z j : ℂ)))).trace‖ ^ 2
          ∂TauCeti.haarProb (Fin 2 → Circle)) ≤
      ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ))).trace‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by
  let c (w : Fin (m + 1)) : ℂ := ∑ r ∈ weightSpins m w, blockAt m A r (w.1 - r.1) (w.1 - r.1)
  let χ (w : Fin (m + 1)) : (Fin 2 → Circle) →* ℂ :=
    { toFun := fun z ↦ star (z 0 : ℂ) ^ (m - w.1) * star (z 1 : ℂ) ^ w.1
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [star_mul', mul_pow]; ring }
  have hZ : ∫ z : Fin 2 → Circle, ‖(Aᴴ * Matrix.piKronecker
      (fun _ : Fin m ↦ Matrix.diagonal (fun j ↦ (z j : ℂ)))).trace‖ ^ 2
      ∂TauCeti.haarProb (Fin 2 → Circle) = ∑ w : Fin (m + 1), ‖c w‖ ^ 2 := by
    simp_rw [show ∀ z : Fin 2 → Circle, ‖(Aᴴ * Matrix.piKronecker
        (fun _ : Fin m ↦ Matrix.diagonal (fun j ↦ (z j : ℂ)))).trace‖ ^ 2 =
      ‖∑ w : Fin (m + 1), c w * χ w z‖ ^ 2 from fun z ↦ by
        rw [← norm_star, star_trace_diagonal_eq]; rfl]
    refine integral_haarProb_norm_sq_char_sum χ
      (fun _ ↦ (((continuous_subtype_val.comp (continuous_apply 0)).star.pow _).mul
        ((continuous_subtype_val.comp (continuous_apply 1)).star.pow _)))
      (fun _ _ ↦ by simp [χ]) (fun w₁ w₂ hne ↦ ?_) c
    let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
    let z₀ : Fin 2 → Circle := ![Circle.exp (-θ), Circle.exp θ]
    refine ⟨z₀, fun heq ↦ hne (exp_weight_injective m ?_)⟩
    have hval (w : Fin (m + 1)) : χ w z₀ =
        Complex.exp ((((m : ℝ) - 2 * (w.1 : ℝ)) * θ : ℝ) * Complex.I) := by
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, z₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Circle.coe_exp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp w.2)]; push_cast; ring
    rwa [hval w₁, hval w₂] at heq
  rw [hZ, integral_haarProb_u2_norm_sq_trace_eq]
  have htot : ∑ w : Fin (m + 1), ‖c w‖ ^ 2 ≤
      (zLowerConst m)⁻¹ * ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1), ‖blockAt m A r j.1 l.1‖ ^ 2 := by
    calc ∑ w : Fin (m + 1), ‖c w‖ ^ 2
        ≤ ∑ w : Fin (m + 1), (zLowerConst m)⁻¹ *
            ∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
              ‖blockAt m A r (w.1 - r.1) (w.1 - r.1)‖ ^ 2 := Finset.sum_le_sum fun w _ ↦
          weighted_sum_bound (weightSpins m w) (fun r ↦ ((m - 2 * r.1 + 1 : ℕ) : ℝ)) _
            (zLowerConst m)⁻¹ (fun _ _ ↦ by positivity) (by
              rw [zLowerConst_inv_eq_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by
                positivity)
      _ = (zLowerConst m)⁻¹ * ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (m - 2 * r.1 + 1), ‖blockAt m A r l.1 l.1‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_spin_weight_swap m (fun r l ↦
            ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * ‖blockAt m A r l l‖ ^ 2)]
          simp_rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            Finset.single_le_sum (f := fun l : Fin (m - 2 * r.1 + 1) ↦
              ‖blockAt m A r j.1 l.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j))
            (by positivity)) (inv_nonneg.mpr (le_of_lt (zLowerConst_pos m)))
  have hpos := zLowerConst_pos m
  calc zLowerConst m * ∑ w : Fin (m + 1), ‖c w‖ ^ 2
      ≤ zLowerConst m * ((zLowerConst m)⁻¹ * _) := mul_le_mul_of_nonneg_left htot (le_of_lt hpos)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]

end ZSymmetryBound

/-! ### 3. `O(2)` Haar decomposition and T-symmetry trace-moment lower bound -/

section TSymmetryBound

private def rotO2 (z : Circle) : O2 :=
  ⟨!![z.1.re, -z.1.im; z.1.im, z.1.re], Matrix.mem_unitaryGroup_iff'.mpr (by
    have hz : z.1.re * z.1.re + z.1.im * z.1.im = 1 := by
      have h := Complex.normSq_eq_norm_sq (z : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h; exact h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hz] <;> linarith)⟩

private def reflO2 : O2 :=
  ⟨!![(1 : ℝ), 0; 0, -1], Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

private theorem continuous_rotO2 : Continuous rotO2 := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  have hre : Continuous fun z : Circle ↦ z.1.re := Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Circle ↦ z.1.im := Complex.continuous_im.comp continuous_subtype_val
  fin_cases i <;> fin_cases j <;> [exact hre; exact him.neg; exact him; exact hre]

private theorem o2_eq_rot_or_refl_mul_rot (O : O2) :
    (∃ z : Circle, O = rotO2 z) ∨ (∃ z : Circle, O = reflO2 * rotO2 z) := by
  have hO := Matrix.mem_unitaryGroup_iff'.mp O.2
  have h00 : O.1 0 0 * O.1 0 0 + O.1 1 0 * O.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hO 0) 0
  have h01 : O.1 0 0 * O.1 0 1 + O.1 1 0 * O.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hO 0) 1
  have h11 : O.1 0 1 * O.1 0 1 + O.1 1 1 * O.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hO 1) 1
  let z : Circle := ⟨⟨O.1 0 0, O.1 1 0⟩, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    have hnorm : ‖(⟨O.1 0 0, O.1 1 0⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; exact h00
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm)⟩
  have hdet_sq : (O.1 0 0 * O.1 1 1 - O.1 1 0 * O.1 0 1) ^ 2 = 1 := by nlinarith [h00, h01, h11]
  rcases sq_eq_one_iff.mp hdet_sq with hpos | hneg
  · left; refine ⟨z, Subtype.ext ?_⟩; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · simp [rotO2, z]; linear_combination O.1 0 0 * h01 - O.1 1 0 * hpos - O.1 0 1 * h00
    · rfl
    · simp [rotO2, z]; linear_combination O.1 1 0 * h01 + O.1 0 0 * hpos - O.1 1 1 * h00
  · right; refine ⟨z⁻¹, Subtype.ext ?_⟩
    have hzi : ((z⁻¹ : Circle) : ℂ) = ⟨O.1 0 0, -O.1 1 0⟩ := by
      rw [Circle.coe_inv_eq_conj]; apply Complex.ext <;> simp [z]
    ext i j; fin_cases i <;> fin_cases j
    · simp [reflO2, rotO2, hzi]
    · simp [reflO2, rotO2, hzi]; linear_combination O.1 0 0 * h01 - O.1 1 0 * hneg - O.1 0 1 * h00
    · simp [reflO2, rotO2, hzi]
    · simp [reflO2, rotO2, hzi]; linear_combination O.1 1 0 * h01 + O.1 0 0 * hneg - O.1 1 1 * h00

private theorem integral_haarProb_o2_eq (f : O2 → ℝ) (hf : Continuous f) :
    ∫ O : O2, f O ∂TauCeti.haarProb O2 =
    (1 / 2 : ℝ) * (∫ z : Circle, f (rotO2 z) ∂TauCeti.haarProb Circle) +
    (1 / 2 : ℝ) * (∫ z : Circle, f (reflO2 * rotO2 z) ∂TauCeti.haarProb Circle) := by
  have hrot_mul (w z : Circle) : rotO2 w * rotO2 z = rotO2 (w * z) := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [rotO2, Complex.mul_re, Complex.mul_im] <;> ring
  have hrefl_sq : reflO2 * reflO2 = 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [reflO2]
  have hrot_refl (z : Circle) : rotO2 z * reflO2 = reflO2 * rotO2 z⁻¹ := by
    have hzi : ((z⁻¹ : Circle) : ℂ) = star (z : ℂ) := Circle.coe_inv_eq_conj z
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rotO2, reflO2, hzi]
  let μT := TauCeti.haarProb Circle
  let φ₁ : Circle → O2 := rotO2; let φ₂ : Circle → O2 := fun z ↦ reflO2 * rotO2 z
  have hφ₁ : Measurable φ₁ := continuous_rotO2.measurable
  have hφ₂ : Measurable φ₂ := (continuous_const.mul continuous_rotO2).measurable
  let μO : Measure O2 := (2⁻¹ : ℝ≥0∞) • μT.map φ₁ + (2⁻¹ : ℝ≥0∞) • μT.map φ₂
  have hrot_inv (w : Circle) : μO.map (rotO2 w * ·) = μO := by
    have hm : Measurable (rotO2 w * ·) := measurable_const_mul (rotO2 w)
    have h1 : (μT.map φ₁).map (rotO2 w * ·) = μT.map φ₁ := by
      rw [Measure.map_map hm hφ₁,
        show (rotO2 w * ·) ∘ φ₁ = φ₁ ∘ (w * ·) from funext fun z ↦ hrot_mul w z,
        ← Measure.map_map hφ₁ (measurable_const_mul w),
        Measure.IsMulLeftInvariant.map_mul_left_eq_self w]
    have h2 : (μT.map φ₂).map (rotO2 w * ·) = μT.map φ₂ := by
      rw [Measure.map_map hm hφ₂,
        show (rotO2 w * ·) ∘ φ₂ = φ₂ ∘ (w⁻¹ * ·) from funext fun z ↦ by
          change rotO2 w * (reflO2 * rotO2 z) = reflO2 * rotO2 (w⁻¹ * z)
          rw [← mul_assoc, hrot_refl, mul_assoc, hrot_mul],
        ← Measure.map_map hφ₂ (measurable_const_mul w⁻¹),
        Measure.IsMulLeftInvariant.map_mul_left_eq_self w⁻¹]
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, h1, h2]
  have hrefl_inv : μO.map (reflO2 * ·) = μO := by
    have hm : Measurable (reflO2 * ·) := measurable_const_mul reflO2
    have h1 : (μT.map φ₁).map (reflO2 * ·) = μT.map φ₂ := by rw [Measure.map_map hm hφ₁]; rfl
    have h2 : (μT.map φ₂).map (reflO2 * ·) = μT.map φ₁ := by
      rw [Measure.map_map hm hφ₂, show (reflO2 * ·) ∘ φ₂ = φ₁ from funext fun z ↦ by
        change reflO2 * (reflO2 * rotO2 z) = rotO2 z; rw [← mul_assoc, hrefl_sq, one_mul]]
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, h1, h2, add_comm]
  have hleft : μO.IsMulLeftInvariant := ⟨fun g ↦ by
    rcases o2_eq_rot_or_refl_mul_rot g with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact hrot_inv w
    · rw [show (reflO2 * rotO2 w * ·) = (reflO2 * ·) ∘ (rotO2 w * ·) from
          funext fun _ ↦ mul_assoc _ _ _,
        ← Measure.map_map (measurable_const_mul reflO2) (measurable_const_mul (rotO2 w)),
        hrot_inv w, hrefl_inv]⟩
  have heq : μO = TauCeti.haarProb O2 := Measure.isMulLeftInvariant_eq_of_measure_univ_eq μO _ (by
    simp only [μO, add_apply, smul_apply, smul_eq_mul, Measure.map_apply hφ₁ MeasurableSet.univ,
      Measure.map_apply hφ₂ MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one,
      ENNReal.inv_two_add_inv_two])
  have hfin1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • μT.map φ₁) :=
    ⟨by simp [Measure.map_apply hφ₁ MeasurableSet.univ]⟩
  have hfin2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • μT.map φ₂) :=
    ⟨by simp [Measure.map_apply hφ₂ MeasurableSet.univ]⟩
  rw [← heq, integral_add_measure
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_smul_measure, integral_smul_measure,
    integral_map hφ₁.aemeasurable hf.aestronglyMeasurable,
    integral_map hφ₂.aemeasurable hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div, φ₁, φ₂]; rfl

private def cayleyMat : Mat2 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), 1; Complex.I, -Complex.I]

private theorem cayleyMat_mem_u2 : cayleyMat ∈ U2 := by
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cayleyMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem cayleyMat_conj_rotO2 (z : Circle) :
    cayleyMatᴴ * ofRealMat (rotO2 z) * cayleyMat = Matrix.diagonal ![star (z : ℂ), (z : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cayleyMat, ofRealMat, rotO2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

private theorem cayleyMat_conj_reflO2 : cayleyMatᴴ * ofRealMat reflO2 * cayleyMat = pauliX := by
  rw [pauliX_def]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cayleyMat, ofRealMat, reflO2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem trace_conj_piKronecker (m : ℕ) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (K : U2) (M : Mat2) :
    (((Matrix.piKronecker (fun _ : Fin m ↦ K.1))ᴴ * A *
        Matrix.piKronecker (fun _ : Fin m ↦ K.1))ᴴ *
      Matrix.piKronecker (fun _ : Fin m ↦ K.1ᴴ * M * K.1)).trace =
      (Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ M)).trace := by
  have hK : K.1 * K.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp K.2
  have hP : Matrix.piKronecker (fun _ : Fin m ↦ K.1) *
      (Matrix.piKronecker (fun _ : Fin m ↦ K.1))ᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, hK, Matrix.piKronecker_one]
  rw [← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul, ← Matrix.piKronecker_conjTranspose]
  generalize Matrix.piKronecker (fun _ : Fin m ↦ K.1) = P at hP ⊢
  generalize Matrix.piKronecker (fun _ : Fin m ↦ M) = X
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h1 : Pᴴ * (Aᴴ * P) * (Pᴴ * X * P) = Pᴴ * (Aᴴ * X) * P := by
    calc _ = Pᴴ * (Aᴴ * (P * Pᴴ) * X) * P := by simp only [Matrix.mul_assoc]
      _ = Pᴴ * (Aᴴ * X) * P := by rw [hP, Matrix.mul_one]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]

private theorem star_trace_pauliX_diagonal_eq (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (z : Circle) :
    star ((Aᴴ * Matrix.piKronecker
        (fun _ : Fin m ↦ pauliX * Matrix.diagonal ![star (z : ℂ), (z : ℂ)])).trace) =
      ∑ w : Fin (m + 1),
        (∑ r ∈ weightSpins m w, (-1 : ℂ) ^ r.1 *
          blockAt m A r (m - 2 * r.1 - (w.1 - r.1)) (w.1 - r.1)) *
        ((z : ℂ) ^ (m - w.1) * star (z : ℂ) ^ w.1) := by
  let D : Mat2 := Matrix.diagonal ![star (z : ℂ), (z : ℂ)]
  have hzz : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have hdet : (pauliX * D).det = -1 := by
    rw [Matrix.det_mul, pauliX_def, Matrix.det_fin_two, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_sub, neg_mul, one_mul]
    rw [mul_comm (star (z : ℂ)), hzz]
  exact star_trace_monomial_action m A (pauliX * D) (fun n l ↦ n - l) (fun _ _ _ ↦ by omega)
    (fun r ↦ (-1 : ℂ) ^ r.1) (fun w ↦ (z : ℂ) ^ (m - w) * star (z : ℂ) ^ w) fun r l ↦
    ⟨star (z : ℂ) ^ (m - 2 * r.1 - l.1) * (z : ℂ) ^ l.1, by
      rw [symOp_mul, ContinuousLinearMap.comp_apply, symOp_diagonal_basis, map_smul,
        symOp_pauliX_basis]; rfl, by
      rw [hdet, star_neg, star_one]; congr 1
      calc star (star (z : ℂ) ^ (m - 2 * r.1 - l.1) * (z : ℂ) ^ l.1)
          = (z : ℂ) ^ (m - 2 * r.1 - l.1) * star (z : ℂ) ^ l.1 := by simp [star_mul', star_pow]
        _ = (z : ℂ) ^ (m - 2 * r.1 - l.1) * star (z : ℂ) ^ l.1 *
              ((z : ℂ) * star (z : ℂ)) ^ r.1 := by rw [hzz, one_pow, mul_one]
        _ = ((z : ℂ) ^ (m - 2 * r.1 - l.1) * (z : ℂ) ^ r.1) *
              (star (z : ℂ) ^ l.1 * star (z : ℂ) ^ r.1) := by rw [mul_pow]; ring
        _ = _ := by
            rw [← pow_add, ← pow_add, show m - 2 * r.1 - l.1 + r.1 = m - (l.1 + r.1) by omega]⟩

/-- Exact representation-theoretic T-symmetry trace-moment lower bound: for every `m : ℕ` and
every `A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ`, the `O(2)` trace second moment is bounded
above by `(tLowerConst m)⁻¹` times the full `U(2)` Haar trace second moment. -/
theorem tSymmetry_trace_moment_lower_bound (m : ℕ)
    (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    tLowerConst m *
        (∫ O : Matrix.orthogonalGroup (Fin 2) ℝ,
          ‖(Aᴴ * Matrix.piKronecker
              (fun _ : Fin m ↦ (O : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal)).trace‖ ^ 2
          ∂TauCeti.haarProb (Matrix.orthogonalGroup (Fin 2) ℝ)) ≤
      ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ (U : Matrix (Fin 2) (Fin 2) ℂ))).trace‖ ^ 2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by
  let K : U2 := ⟨cayleyMat, cayleyMat_mem_u2⟩
  let Km := Matrix.piKronecker (fun _ : Fin m ↦ cayleyMat)
  let A' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ := Kmᴴ * A * Km
  have hU_eq : ∫ U : U2, ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ U.1)).trace‖ ^ 2
        ∂TauCeti.haarProb U2 =
      ∫ U : U2, ‖(A'ᴴ * Matrix.piKronecker (fun _ : Fin m ↦ U.1)).trace‖ ^ 2
        ∂TauCeti.haarProb U2 := by
    let f : U2 → ℝ := fun U ↦ ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ U.1)).trace‖ ^ 2
    have hbi : ∫ U, f (K * (U * K⁻¹)) ∂TauCeti.haarProb _ = ∫ U, f U ∂TauCeti.haarProb _ := by
      rw [MeasureTheory.integral_mul_right_eq_self (fun U ↦ f (K * U)) K⁻¹,
        MeasureTheory.integral_mul_left_eq_self f K]
    rw [← hbi]; refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    have hconj : ((K * (U * K⁻¹) : U2) : Mat2) = cayleyMat * U.1 * cayleyMatᴴ := by
      simp only [Submonoid.coe_mul, Matrix.mul_assoc]; rfl
    have hK1 : cayleyMatᴴ * cayleyMat = 1 := Matrix.mem_unitaryGroup_iff'.mp cayleyMat_mem_u2
    have hcancel : cayleyMatᴴ * (cayleyMat * U.1 * cayleyMatᴴ) * cayleyMat = U.1 := by
      calc _ = (cayleyMatᴴ * cayleyMat) * U.1 * (cayleyMatᴴ * cayleyMat) := by
            simp only [Matrix.mul_assoc]
        _ = U.1 := by rw [hK1, Matrix.one_mul, Matrix.mul_one]
    dsimp only [f]; rw [hconj, ← trace_conj_piKronecker m A K (cayleyMat * U.1 * cayleyMatᴴ)]
    exact congrArg (fun M ↦ ‖(A'ᴴ * Matrix.piKronecker (fun _ : Fin m ↦ M)).trace‖ ^ 2) hcancel
  have hf_cont : Continuous fun O : O2 ↦
      ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ ofRealMat O)).trace‖ ^ 2 :=
    ((continuous_piKronecker_trace _ (continuous_matrix fun i j ↦
      Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem i j)) m A).norm).pow 2
  rw [integral_haarProb_o2_eq _ hf_cont, hU_eq, integral_haarProb_u2_norm_sq_trace_eq]
  let c₁ (w : Fin (m + 1)) : ℂ := ∑ r ∈ weightSpins m w, blockAt m A' r (w.1 - r.1) (w.1 - r.1)
  let c₂ (w : Fin (m + 1)) : ℂ := ∑ r ∈ weightSpins m w,
    (-1 : ℂ) ^ r.1 * blockAt m A' r (m - 2 * r.1 - (w.1 - r.1)) (w.1 - r.1)
  let χ (w : Fin (m + 1)) : Circle →* ℂ :=
    { toFun := fun z ↦ (z : ℂ) ^ (m - w.1) * star (z : ℂ) ^ w.1
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [star_mul', mul_pow]; ring }
  have hχ_cont (w : Fin (m + 1)) : Continuous (χ w) :=
    (continuous_subtype_val.pow _).mul (continuous_subtype_val.star.pow _)
  have hχ_eval (c : Fin (m + 1) → ℂ) :
      ∫ z : Circle, ‖∑ w : Fin (m + 1), c w * χ w z‖ ^ 2 ∂TauCeti.haarProb Circle =
        ∑ w : Fin (m + 1), ‖c w‖ ^ 2 := by
    refine integral_haarProb_norm_sq_char_sum χ hχ_cont (fun _ _ ↦ by simp [χ])
      (fun w₁ w₂ hne ↦ ?_) c
    let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
    refine ⟨Circle.exp θ, fun heq ↦ hne (exp_weight_injective m ?_)⟩
    have hval (w : Fin (m + 1)) : χ w (Circle.exp θ) =
        Complex.exp ((((m : ℝ) - 2 * (w.1 : ℝ)) * θ : ℝ) * Complex.I) := by
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_exp, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp w.2)]; push_cast; ring
    rwa [hval w₁, hval w₂] at heq
  have hI₁ : ∫ z : Circle,
      ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ ofRealMat (rotO2 z))).trace‖ ^ 2
      ∂TauCeti.haarProb Circle = ∑ w : Fin (m + 1), ‖c₁ w‖ ^ 2 := by
    rw [← hχ_eval c₁]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [← trace_conj_piKronecker m A K (ofRealMat (rotO2 z)), cayleyMat_conj_rotO2,
      ← norm_star, star_trace_diagonal_eq]; simp [c₁, χ, A', Km, K]
  have hI₂ : ∫ z : Circle,
      ‖(Aᴴ * Matrix.piKronecker (fun _ : Fin m ↦ ofRealMat (reflO2 * rotO2 z))).trace‖ ^ 2
      ∂TauCeti.haarProb Circle = ∑ w : Fin (m + 1), ‖c₂ w‖ ^ 2 := by
    rw [← hχ_eval c₂]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hmul : cayleyMatᴴ * ofRealMat (reflO2 * rotO2 z) * cayleyMat =
        pauliX * Matrix.diagonal ![star (z : ℂ), (z : ℂ)] := by
      have hK : cayleyMat * cayleyMatᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp cayleyMat_mem_u2
      have hmap : ofRealMat (reflO2 * rotO2 z) = ofRealMat reflO2 * ofRealMat (rotO2 z) := by
        ext i j; simp [ofRealMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmap]
      calc _ = (cayleyMatᴴ * ofRealMat reflO2 * cayleyMat) *
              (cayleyMatᴴ * ofRealMat (rotO2 z) * cayleyMat) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc cayleyMat cayleyMatᴴ, hK, Matrix.one_mul]
        _ = _ := by rw [cayleyMat_conj_reflO2, cayleyMat_conj_rotO2]
    dsimp only; rw [← trace_conj_piKronecker m A K (ofRealMat (reflO2 * rotO2 z)), hmul,
      ← norm_star, star_trace_pauliX_diagonal_eq]; rfl
  rw [hI₁, hI₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  let term (r : Fin (m / 2 + 1)) (l : ℕ) : ℝ := ‖blockAt m A' r l l‖ ^ 2 +
    if 2 * l = m - 2 * r.1 then 0 else ‖blockAt m A' r (m - 2 * r.1 - l) l‖ ^ 2
  have hw_bound (w : Fin (m + 1)) : (1 / 2 : ℝ) * ‖c₁ w‖ ^ 2 + (1 / 2 : ℝ) * ‖c₂ w‖ ^ 2 ≤
      (tLowerConst m)⁻¹ * ∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
        term r (w.1 - r.1) := by
    by_cases hw : 2 * w.1 = m
    · have hK : m = 2 * (m / 2) ∧ w.1 = m / 2 := by omega
      have hSw : weightSpins m w = univ := weightSpins_eq_univ_of_two_mul_eq m w hw
      let b (r : Fin (m / 2 + 1)) : ℂ := blockAt m A' r (w.1 - r.1) (w.1 - r.1)
      let SE := univ.filter (fun r : Fin (m / 2 + 1) ↦ Even r.1)
      let SO := univ.filter (fun r : Fin (m / 2 + 1) ↦ ¬ Even r.1)
      have hc1_eq : c₁ w = (∑ r ∈ SE, b r) + ∑ r ∈ SO, b r := by
        rw [Finset.sum_filter_add_sum_filter_not]; simp only [c₁, hSw, b]
      have hc2_eq : c₂ w = (∑ r ∈ SE, b r) - ∑ r ∈ SO, b r := by
        have h2 : c₂ w = ∑ r : Fin (m / 2 + 1), (-1 : ℂ) ^ r.1 * b r := by
          simp only [c₂, hSw, b]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show m - 2 * r.1 - (w.1 - r.1) = w.1 - r.1 by omega]
        rw [h2, ← Finset.sum_filter_add_sum_filter_not univ (fun r : Fin (m / 2 + 1) ↦ Even r.1),
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun _ hr ↦ by
            rw [Even.neg_one_pow (mem_filter.mp hr).2, one_mul]
        · exact Finset.sum_congr rfl fun _ hr ↦ by
            rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (mem_filter.mp hr).2), neg_one_mul]
      have hpara : (1 / 2 : ℝ) * ‖(∑ r ∈ SE, b r) + ∑ r ∈ SO, b r‖ ^ 2 +
          (1 / 2 : ℝ) * ‖(∑ r ∈ SE, b r) - ∑ r ∈ SO, b r‖ ^ 2 =
          ‖∑ r ∈ SE, b r‖ ^ 2 + ‖∑ r ∈ SO, b r‖ ^ 2 := by
        linarith [parallelogram_law_with_norm (𝕜 := ℝ) (∑ r ∈ SE, b r) (∑ r ∈ SO, b r)]
      rw [hc1_eq, hc2_eq, hpara]
      have hpar := sum_spin_dim_parity (m / 2)
      have hE := weighted_sum_bound SE (fun r ↦ ((m - 2 * r.1 + 1 : ℕ) : ℝ)) b (tLowerConst m)⁻¹
        (fun _ _ ↦ by positivity) (by
          rw [tLowerConst_def, inv_div, show ∑ r ∈ SE, ((m - 2 * r.1 + 1 : ℕ) : ℝ) =
            ∑ r ∈ SE, ((2 * (m / 2) - 2 * r.1 + 1 : ℕ) : ℝ) by rw [← hK.1], hpar.1])
      have hO := weighted_sum_bound SO (fun r ↦ ((m - 2 * r.1 + 1 : ℕ) : ℝ)) b (tLowerConst m)⁻¹
        (fun _ _ ↦ by positivity) (by
          rw [tLowerConst_def, inv_div, show ∑ r ∈ SO, ((m - 2 * r.1 + 1 : ℕ) : ℝ) =
            ∑ r ∈ SO, ((2 * (m / 2) - 2 * r.1 + 1 : ℕ) : ℝ) by rw [← hK.1], hpar.2]
          nlinarith [Nat.cast_nonneg (α := ℝ) (m / 2)])
      have hcomb : (∑ r ∈ SE, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * ‖b r‖ ^ 2) +
          (∑ r ∈ SO, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * ‖b r‖ ^ 2) =
          ∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * term r (w.1 - r.1) := by
        rw [Finset.sum_filter_add_sum_filter_not, hSw]
        exact Finset.sum_congr rfl fun r _ ↦ by
          simp [term, show 2 * (w.1 - r.1) = m - 2 * r.1 by omega, b]
      rw [← hcomb, mul_add]; linarith
    · have hhalf (g : Fin (m / 2 + 1) → ℂ) : (1 / 2 : ℝ) * ‖∑ r ∈ weightSpins m w, g r‖ ^ 2 ≤
          (tLowerConst m)⁻¹ * ∑ r ∈ weightSpins m w,
            ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * ‖g r‖ ^ 2 := by
        have h := weighted_sum_bound (weightSpins m w) (fun r ↦ ((m - 2 * r.1 + 1 : ℕ) : ℝ)) g
          (2 * (tLowerConst m)⁻¹) (fun _ _ ↦ by positivity)
          (by linarith [half_sum_spin_dim_le_tLowerConst_inv m w hw])
        linarith
      have h1' := hhalf (fun r ↦ blockAt m A' r (w.1 - r.1) (w.1 - r.1))
      have h2' := hhalf (fun r ↦ (-1 : ℂ) ^ r.1 *
        blockAt m A' r (m - 2 * r.1 - (w.1 - r.1)) (w.1 - r.1))
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h2'
      have hadd : ∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * term r (w.1 - r.1) =
          (∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
              ‖blockAt m A' r (w.1 - r.1) (w.1 - r.1)‖ ^ 2) +
          (∑ r ∈ weightSpins m w, ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
              ‖blockAt m A' r (m - 2 * r.1 - (w.1 - r.1)) (w.1 - r.1)‖ ^ 2) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r hr ↦ by
          have hne : 2 * (w.1 - r.1) ≠ m - 2 * r.1 := by
            have := mem_weightSpins_iff.mp hr; omega
          simp only [term, hne, ↓reduceIte, mul_add]
      rw [hadd, mul_add]; linarith
  have htot : ∑ w : Fin (m + 1), ((1 / 2 : ℝ) * ‖c₁ w‖ ^ 2 + (1 / 2 : ℝ) * ‖c₂ w‖ ^ 2) ≤
      (tLowerConst m)⁻¹ * ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (m - 2 * r.1 + 1), ∑ l : Fin (m - 2 * r.1 + 1), ‖blockAt m A' r j.1 l.1‖ ^ 2 := by
    calc ∑ w : Fin (m + 1), ((1 / 2 : ℝ) * ‖c₁ w‖ ^ 2 + (1 / 2 : ℝ) * ‖c₂ w‖ ^ 2)
        ≤ (tLowerConst m)⁻¹ * ∑ w : Fin (m + 1), ∑ r ∈ weightSpins m w,
            ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * term r (w.1 - r.1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ hw_bound w
      _ = (tLowerConst m)⁻¹ * ∑ r : Fin (m / 2 + 1), ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ *
            ∑ l : Fin (m - 2 * r.1 + 1), term r l.1 := by
          rw [sum_spin_weight_swap m (fun r l ↦ ((m - 2 * r.1 + 1 : ℕ) : ℝ)⁻¹ * term r l)]
          simp_rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left ?_ (by positivity))
            (inv_nonneg.mpr (le_of_lt (tLowerConst_pos m)))
          rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ ↦ ?_
          by_cases hmid : 2 * l.1 = m - 2 * r.1
          · simp only [term, hmid, ↓reduceIte, add_zero]
            exact Finset.single_le_sum (f := fun j : Fin (m - 2 * r.1 + 1) ↦
              ‖blockAt m A' r j.1 l.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ l)
          · simp only [term, hmid, ↓reduceIte]
            let j' : Fin (m - 2 * r.1 + 1) := ⟨m - 2 * r.1 - l.1, by omega⟩
            have hne : l ≠ j' := fun h ↦
              hmid (by have := congrArg Fin.val h; dsimp [j'] at this; omega)
            calc ‖blockAt m A' r l.1 l.1‖ ^ 2 + ‖blockAt m A' r j'.1 l.1‖ ^ 2
                = ∑ j ∈ ({l, j'} : Finset (Fin (m - 2 * r.1 + 1))),
                    ‖blockAt m A' r j.1 l.1‖ ^ 2 := by rw [Finset.sum_pair hne]
              _ ≤ ∑ j : Fin (m - 2 * r.1 + 1), ‖blockAt m A' r j.1 l.1‖ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hpos := tLowerConst_pos m
  calc tLowerConst m * ∑ w : Fin (m + 1), ((1 / 2 : ℝ) * ‖c₁ w‖ ^ 2 + (1 / 2 : ℝ) * ‖c₂ w‖ ^ 2)
      ≤ tLowerConst m * ((tLowerConst m)⁻¹ * _) := mul_le_mul_of_nonneg_left htot (le_of_lt hpos)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]

end TSymmetryBound

end Papers.arxiv_2411_14292
