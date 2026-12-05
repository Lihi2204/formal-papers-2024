module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.Lattice

/-!
# Analytic-Sobolev Function Spaces for Nonlocal Plate Models

This module defines the real-valued analytic-Sobolev Banach spaces
`BeamAngleSpace` ($H^{\rho,s}_\varphi$), `BeamSpace` ($H^{\rho,s}$), and
`BeamZeroMeanSpace` ($\widetilde{H}^{\rho,s}_0$) on $\mathbb{T}^\nu \times \mathbb{T}^d$,
together with continuous parameter inclusions and the orthogonal spatial-mean decomposition
(`arXiv:2401.02628v3`, Section 2).

## Main declarations

- `BeamAngleSpace`, `BeamAngleSpace.norm_sq_eq_tsum`,
  `BeamAngleSpace.norm_coeff_le`, `BeamAngleSpace.norm_le_of_tsum_le`
- `BeamSpace`, `BeamSpace.norm_sq_eq_tsum`,
  `BeamSpace.norm_coeff_le`, `BeamSpace.norm_le_of_tsum_le`
- `BeamZeroMeanSpace`, `BeamZeroMeanSpace.toBeamSpace`,
  `BeamZeroMeanSpace.norm_sq_eq_tsum`, `BeamZeroMeanSpace.norm_coeff_le`,
  `BeamZeroMeanSpace.norm_le_of_tsum_le`
- `inclusionAngle`, `inclusionSpace`, `inclusionZeroMean`,
  `norm_inclusionAngle_le`, `norm_inclusionSpace_le`,
  `norm_inclusionZeroMean_le`
- `angleLift`, `spatialMeanProj`, `spatialZeroMeanProj`,
  `angleLift_spatialMeanProj_add_spatialZeroMeanProj`,
  `norm_sq_eq_spatialMeanProj_add_spatialZeroMeanProj`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (lines 198–231): analytic-Sobolev spaces $H^{\rho,s}$ (`BeamSpace`),
  $H^{\rho,s}_\varphi$ (`BeamAngleSpace`), and the fiberwise zero-spatial-mean subspace
  $\widetilde{H}^{\rho,s}_0$ (`BeamZeroMeanSpace`), with orthogonal splitting
  $H^{\rho,s} = H^{\rho,s}_\varphi \oplus \widetilde{H}^{\rho,s}_0$ via projections
  $\Pi_0$ (`spatialMeanProj`) and $\Pi_0^\perp$ (`spatialZeroMeanProj`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open scoped ENNReal NNReal

section AnalyticSobolevSpaces

/-- Real-valued analytic-Sobolev space $H^{\rho,s}_\varphi(\mathbb{T}^\nu; \mathbb{R})$ on the
angle torus. -/
@[ext]
structure BeamAngleSpace (ν : ℕ) (ρ s : ℝ) where
  /-- Complex Fourier coefficients $(v_{0,k})_{k \in \mathbb{Z}^\nu}$. -/
  coeff : (Fin ν → ℤ) → ℂ
  /-- Reality condition $v_{0,-k} = \overline{v_{0,k}}$. -/
  conj_symm : ∀ k : Fin ν → ℤ, coeff (-k) = star (coeff k)
  /-- Square-summability of weighted coefficients $v_{0,k} e^{\rho |k|_1} \langle k \rangle^s$. -/
  mem_weighted_l2 :
    Memℓp (fun k ↦ coeff k * ((Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s : ℝ) : ℂ)) 2

namespace BeamAngleSpace

variable {ν : ℕ} {ρ s : ℝ}

/-- Zero element of `BeamAngleSpace`. -/
instance : Zero (BeamAngleSpace ν ρ s) where
  zero :=
    { coeff := 0
      conj_symm := fun k ↦ by simp
      mem_weighted_l2 := by
        convert zero_memℓp (α := Fin ν → ℤ) (E := fun _ ↦ ℂ) (p := 2)
        simp }

/-- Addition on `BeamAngleSpace`. -/
instance : Add (BeamAngleSpace ν ρ s) where
  add u v :=
    { coeff := u.coeff + v.coeff
      conj_symm := fun k ↦ by simp [u.conj_symm k, v.conj_symm k]
      mem_weighted_l2 := memℓp_weighted_add u.mem_weighted_l2 v.mem_weighted_l2 }

/-- Negation on `BeamAngleSpace`. -/
instance : Neg (BeamAngleSpace ν ρ s) where
  neg u :=
    { coeff := -u.coeff
      conj_symm := fun k ↦ by simp [u.conj_symm k]
      mem_weighted_l2 := memℓp_weighted_neg u.mem_weighted_l2 }

/-- Subtraction on `BeamAngleSpace`. -/
instance : Sub (BeamAngleSpace ν ρ s) where
  sub u v :=
    { coeff := u.coeff - v.coeff
      conj_symm := fun k ↦ by simp [u.conj_symm k, v.conj_symm k]
      mem_weighted_l2 := memℓp_weighted_sub u.mem_weighted_l2 v.mem_weighted_l2 }

/-- Natural-number scalar multiplication on `BeamAngleSpace`. -/
instance : SMul ℕ (BeamAngleSpace ν ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k ↦ by simp [u.conj_symm k]
      mem_weighted_l2 := by
        simpa [Nat.cast_smul_eq_nsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2 }

/-- Integer scalar multiplication on `BeamAngleSpace`. -/
instance : SMul ℤ (BeamAngleSpace ν ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k ↦ by simp [u.conj_symm k]
      mem_weighted_l2 := by
        simpa [Int.cast_smul_eq_zsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2 }

/-- Real scalar multiplication on `BeamAngleSpace`. -/
noncomputable instance : SMul ℝ (BeamAngleSpace ν ρ s) where
  smul r u :=
    { coeff := r • u.coeff
      conj_symm := fun k ↦ by simp [Complex.real_smul, u.conj_symm k]
      mem_weighted_l2 := memℓp_weighted_smul_real r u.mem_weighted_l2 }

@[simp, grind =] lemma coeff_zero (k : Fin ν → ℤ) : (0 : BeamAngleSpace ν ρ s).coeff k = 0 := rfl
@[simp, grind =] lemma coeff_add (u v : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl
@[simp, grind =] lemma coeff_neg (u : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (-u).coeff k = -u.coeff k := rfl
@[simp, grind =] lemma coeff_sub (u v : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl
@[simp, grind =] lemma coeff_smul (r : ℝ) (u : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (r • u).coeff k = (r : ℂ) * u.coeff k := by
  change (r • u.coeff) k = _; simp [Complex.real_smul]

@[simp]
lemma coeff_zero_im (u : BeamAngleSpace ν ρ s) : (u.coeff 0).im = 0 := by
  have h := u.conj_symm 0; rw [neg_zero, eq_comm] at h; exact Complex.conj_eq_iff_im.mp h

/-- Additive group structure on `BeamAngleSpace`. -/
instance : AddCommGroup (BeamAngleSpace ν ρ s) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ BeamAngleSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `BeamAngleSpace`. -/
noncomputable instance : Module ℝ (BeamAngleSpace ν ρ s) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BeamAngleSpace.ext)
    fun _ _ ↦ rfl

/-- Linear isometric embedding into weighted $\ell^2(\mathbb{Z}^\nu)$. -/
noncomputable def toLpHom : BeamAngleSpace ν ρ s →ₗ[ℝ] lp (fun _ : Fin ν → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ u.coeff k * (angleWeight ρ s k : ℂ), u.mem_weighted_l2⟩
  map_add' u v := by ext k; exact add_mul (u.coeff k) (v.coeff k) _
  map_smul' r u := by ext k; simp [Complex.real_smul, mul_assoc]

lemma injective_toLpHom :
    Function.Injective (toLpHom (ν := ν) (ρ := ρ) (s := s)) := by
  intro u v h; ext k
  have hk : u.coeff k * (angleWeight ρ s k : ℂ) = v.coeff k * (angleWeight ρ s k : ℂ) := by
    simpa [toLpHom] using congr_fun (congr_arg Subtype.val h) k
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (angleWeight_pos ρ s k).ne') hk

/-- Normed group structure on `BeamAngleSpace`. -/
noncomputable instance : NormedAddCommGroup (BeamAngleSpace ν ρ s) :=
  NormedAddCommGroup.induced (BeamAngleSpace ν ρ s) (lp (fun _ : Fin ν → ℤ ↦ ℂ) 2)
    (toLpHom (ν := ν) (ρ := ρ) (s := s)).toAddMonoidHom injective_toLpHom

/-- Normed $\mathbb{R}$-vector space structure on `BeamAngleSpace`. -/
noncomputable instance : NormedSpace ℝ (BeamAngleSpace ν ρ s) where
  norm_smul_le r u := by
    change ‖toLpHom (r • u)‖ ≤ ‖r‖ * ‖toLpHom u‖
    rw [map_smul, norm_smul]

/-- Completeness of `BeamAngleSpace`. -/
instance : CompleteSpace (BeamAngleSpace ν ρ s) := by
  have hiso : Isometry (toLpHom (ν := ν) (ρ := ρ) (s := s)) := fun _ _ ↦ rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  have hrange : Set.range (toLpHom (ν := ν) (ρ := ρ) (s := s)) =
      {f : lp (fun _ : Fin ν → ℤ ↦ ℂ) 2 |
        (∀ k, f (-k) = star (f k)) ∧ ∀ k ∈ (∅ : Set _), f k = 0} := by
    ext f
    simp only [Set.mem_range, Set.mem_empty_iff_false, IsEmpty.forall_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hf, _⟩ ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      refine ⟨fun k ↦ ?_, fun _ ↦ trivial⟩
      change u.coeff (-k) * (angleWeight ρ s (-k) : ℂ) =
        star (u.coeff k * (angleWeight ρ s k : ℂ))
      rw [u.conj_symm k, angleWeight_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
    · refine ⟨⟨fun k ↦ f k * (((angleWeight ρ s k)⁻¹ : ℝ) : ℂ), fun k ↦ ?_, ?_⟩, ?_⟩
      · change f (-k) * (((angleWeight ρ s (-k))⁻¹ : ℝ) : ℂ) =
          star (f k * (((angleWeight ρ s k)⁻¹ : ℝ) : ℂ))
        rw [hf k, angleWeight_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
      · have heq : (fun k ↦ f k * (((angleWeight ρ s k)⁻¹ : ℝ) : ℂ) * (angleWeight ρ s k : ℂ)) =
            (f : (Fin ν → ℤ) → ℂ) := by
          funext k
          have hne : angleWeight ρ s k ≠ 0 := (angleWeight_pos ρ s k).ne'
          rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
        change Memℓp (fun k ↦ f k * (((angleWeight ρ s k)⁻¹ : ℝ) : ℂ) *
          (angleWeight ρ s k : ℂ)) 2
        rw [heq]
        exact f.2
      · ext k
        have hne : angleWeight ρ s k ≠ 0 := (angleWeight_pos ρ s k).ne'
        change f k * (((angleWeight ρ s k)⁻¹ : ℝ) : ℂ) * (angleWeight ρ s k : ℂ) = f k
        rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
  rw [hrange]
  exact (isClosed_conjSymm_zeroLocus (fun k : Fin ν → ℤ ↦ -k) ∅).isComplete

/-- Summability of weighted squared Fourier coefficients on `BeamAngleSpace`. -/
theorem summable_norm_sq (u : BeamAngleSpace ν ρ s) :
    Summable fun k : Fin ν → ℤ ↦
      ‖u.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
  (weighted_lp_norm_sq_eq_tsum angleBracket_pos (toLpHom u) u.coeff fun _ ↦ rfl).1

/-- Squared norm formula $\|u\|_{\varphi,\rho,s}^2 = \sum_k |u_k|^2 e^{2\rho |k|_1} \langle k
\rangle^{2s}$. -/
theorem norm_sq_eq_tsum (u : BeamAngleSpace ν ρ s) :
    ‖u‖ ^ 2 = ∑' k : Fin ν → ℤ,
      ‖u.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
  (weighted_lp_norm_sq_eq_tsum angleBracket_pos (toLpHom u) u.coeff fun _ ↦ rfl).2

/-- Pointwise Fourier coefficient bound on `BeamAngleSpace`. -/
theorem norm_coeff_le (u : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    ‖u.coeff k‖ * (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLpHom u) k
  change ‖u.coeff k * (angleWeight ρ s k : ℂ)‖ ≤ ‖u‖ at h
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (angleWeight_pos ρ s k).le] at h

/-- Upper bound criterion for the norm on `BeamAngleSpace`. -/
theorem norm_le_of_tsum_le {u : BeamAngleSpace ν ρ s} {C : ℝ} (hC : 0 ≤ C)
    (h : (∑' k : Fin ν → ℤ,
      ‖u.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)) ≤
        C ^ 2) :
    ‖u‖ ≤ C := by
  rw [← sq_le_sq₀ (norm_nonneg u) hC, norm_sq_eq_tsum]; exact h

end BeamAngleSpace

/-- Real-valued spatiotemporal analytic-Sobolev space $H^{\rho,s}(\mathbb{T}^{\nu+d};
\mathbb{R})$. -/
@[ext]
structure BeamSpace (ν d : ℕ) (ρ s : ℝ) where
  /-- Complex Fourier coefficients $(v_{k,j})_{(k,j) \in \mathbb{Z}^\nu \times \mathbb{Z}^d}$. -/
  coeff : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ
  /-- Reality condition $v_{-k,-j} = \overline{v_{k,j}}$. -/
  conj_symm : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), coeff (-k, -j) = star (coeff (k, j))
  /-- Square-summability of weighted Fourier coefficients. -/
  mem_weighted_l2 : Memℓp (fun p ↦ coeff p *
    ((Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
      spatiotemporalBracket p.1 p.2 ^ s : ℝ) : ℂ)) 2

namespace BeamSpace

variable {ν d : ℕ} {ρ s : ℝ}

/-- Zero element of `BeamSpace`. -/
instance : Zero (BeamSpace ν d ρ s) where
  zero :=
    { coeff := 0
      conj_symm := fun _ _ ↦ by simp
      mem_weighted_l2 := by
        convert zero_memℓp (α := (Fin ν → ℤ) × (Fin d → ℤ)) (E := fun _ ↦ ℂ) (p := 2)
        simp }

/-- Addition on `BeamSpace`. -/
instance : Add (BeamSpace ν d ρ s) where
  add u v :=
    { coeff := u.coeff + v.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_add u.mem_weighted_l2 v.mem_weighted_l2 }

/-- Negation on `BeamSpace`. -/
instance : Neg (BeamSpace ν d ρ s) where
  neg u :=
    { coeff := -u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_neg u.mem_weighted_l2 }

/-- Subtraction on `BeamSpace`. -/
instance : Sub (BeamSpace ν d ρ s) where
  sub u v :=
    { coeff := u.coeff - v.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_sub u.mem_weighted_l2 v.mem_weighted_l2 }

/-- Natural-number scalar multiplication on `BeamSpace`. -/
instance : SMul ℕ (BeamSpace ν d ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := by
        simpa [Nat.cast_smul_eq_nsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2 }

/-- Integer scalar multiplication on `BeamSpace`. -/
instance : SMul ℤ (BeamSpace ν d ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := by
        simpa [Int.cast_smul_eq_zsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2 }

/-- Real scalar multiplication on `BeamSpace`. -/
noncomputable instance : SMul ℝ (BeamSpace ν d ρ s) where
  smul r u :=
    { coeff := r • u.coeff
      conj_symm := fun k j ↦ by simp [Complex.real_smul, u.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_smul_real r u.mem_weighted_l2 }

@[simp, grind =] lemma coeff_zero (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (0 : BeamSpace ν d ρ s).coeff p = 0 := rfl
@[simp, grind =] lemma coeff_add (u v : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (u + v).coeff p = u.coeff p + v.coeff p := rfl
@[simp, grind =] lemma coeff_neg (u : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (-u).coeff p = -u.coeff p := rfl
@[simp, grind =] lemma coeff_sub (u v : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (u - v).coeff p = u.coeff p - v.coeff p := rfl
@[simp, grind =] lemma coeff_smul (r : ℝ) (u : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (r • u).coeff p = (r : ℂ) * u.coeff p := by
  change (r • u.coeff) p = _; simp [Complex.real_smul]

@[simp]
lemma coeff_zero_im (u : BeamSpace ν d ρ s) : (u.coeff (0, 0)).im = 0 := by
  have h := u.conj_symm 0 0; rw [neg_zero, eq_comm] at h; exact Complex.conj_eq_iff_im.mp h

/-- Additive group structure on `BeamSpace`. -/
instance : AddCommGroup (BeamSpace ν d ρ s) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ BeamSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `BeamSpace`. -/
noncomputable instance : Module ℝ (BeamSpace ν d ρ s) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BeamSpace.ext)
    fun _ _ ↦ rfl

/-- Linear isometric embedding into weighted $\ell^2(\mathbb{Z}^\nu \times \mathbb{Z}^d)$. -/
noncomputable def toLpHom :
    BeamSpace ν d ρ s →ₗ[ℝ] lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 where
  toFun u := ⟨fun p ↦ u.coeff p * (spaceWeight ρ s p : ℂ), u.mem_weighted_l2⟩
  map_add' u v := by ext p; exact add_mul (u.coeff p) (v.coeff p) _
  map_smul' r u := by ext p; simp [Complex.real_smul, mul_assoc]

lemma injective_toLpHom :
    Function.Injective (toLpHom (ν := ν) (d := d) (ρ := ρ) (s := s)) := by
  intro u v h; ext p
  have hp : u.coeff p * (spaceWeight ρ s p : ℂ) = v.coeff p * (spaceWeight ρ s p : ℂ) := by
    simpa [toLpHom] using congr_fun (congr_arg Subtype.val h) p
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (spaceWeight_pos ρ s p).ne') hp

/-- Normed group structure on `BeamSpace`. -/
noncomputable instance : NormedAddCommGroup (BeamSpace ν d ρ s) :=
  NormedAddCommGroup.induced (BeamSpace ν d ρ s)
    (lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2)
    (toLpHom (ν := ν) (d := d) (ρ := ρ) (s := s)).toAddMonoidHom injective_toLpHom

/-- Normed $\mathbb{R}$-vector space structure on `BeamSpace`. -/
noncomputable instance : NormedSpace ℝ (BeamSpace ν d ρ s) where
  norm_smul_le r u := by
    change ‖toLpHom (r • u)‖ ≤ ‖r‖ * ‖toLpHom u‖
    rw [map_smul, norm_smul]

/-- Completeness of `BeamSpace`. -/
instance : CompleteSpace (BeamSpace ν d ρ s) := by
  have hiso : Isometry (toLpHom (ν := ν) (d := d) (ρ := ρ) (s := s)) := fun _ _ ↦ rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  have hrange : Set.range (toLpHom (ν := ν) (d := d) (ρ := ρ) (s := s)) =
      {f : lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 |
        (∀ p, f (-p) = star (f p)) ∧ ∀ p ∈ (∅ : Set _), f p = 0} := by
    ext f
    simp only [Set.mem_range, Set.mem_empty_iff_false, IsEmpty.forall_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hf, _⟩ ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      refine ⟨fun ⟨k, j⟩ ↦ ?_, fun _ ↦ trivial⟩
      change u.coeff (-k, -j) * (spaceWeight ρ s (-k, -j) : ℂ) =
        star (u.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ))
      have hneg : spaceWeight ρ s (-k, -j) = spaceWeight ρ s (k, j) := spaceWeight_neg ρ s (k, j)
      rw [u.conj_symm k j, hneg, star_mul', Complex.star_def, Complex.conj_ofReal]
    · refine ⟨⟨fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ), fun k j ↦ ?_, ?_⟩, ?_⟩
      · change f (-k, -j) * (((spaceWeight ρ s (-k, -j))⁻¹ : ℝ) : ℂ) =
          star (f (k, j) * (((spaceWeight ρ s (k, j))⁻¹ : ℝ) : ℂ))
        have hneg : spaceWeight ρ s (-k, -j) = spaceWeight ρ s (k, j) := spaceWeight_neg ρ s (k, j)
        have hf' : f (-k, -j) = star (f (k, j)) := hf (k, j)
        rw [hf', hneg, star_mul', Complex.star_def, Complex.conj_ofReal]
      · have heq : (fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) * (spaceWeight ρ s p : ℂ)) =
            (f : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) := by
          funext p
          have hne : spaceWeight ρ s p ≠ 0 := (spaceWeight_pos ρ s p).ne'
          rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
        change Memℓp (fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) *
          (spaceWeight ρ s p : ℂ)) 2
        rw [heq]
        exact f.2
      · ext p
        have hne : spaceWeight ρ s p ≠ 0 := (spaceWeight_pos ρ s p).ne'
        change f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) * (spaceWeight ρ s p : ℂ) = f p
        rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
  rw [hrange]
  exact (isClosed_conjSymm_zeroLocus (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ -p) ∅).isComplete

/-- Summability of weighted squared Fourier coefficients on `BeamSpace`. -/
theorem summable_norm_sq (u : BeamSpace ν d ρ s) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖u.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
  (weighted_lp_norm_sq_eq_tsum
    (A := fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ (intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)
    (B := fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ spatiotemporalBracket p.1 p.2)
    (fun p ↦ spatiotemporalBracket_pos p.1 p.2) (toLpHom u) u.coeff
    (fun _ ↦ rfl)).1

/-- Squared norm formula $\|u\|_{\rho,s}^2 = \sum_{k,j} |u_{k,j}|^2 e^{2\rho(|k|_1 + |j|_2)}
\langle k, j \rangle^{2s}$. -/
theorem norm_sq_eq_tsum (u : BeamSpace ν d ρ s) :
    ‖u‖ ^ 2 = ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖u.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
  (weighted_lp_norm_sq_eq_tsum
    (A := fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ (intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)
    (B := fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ spatiotemporalBracket p.1 p.2)
    (fun p ↦ spatiotemporalBracket_pos p.1 p.2) (toLpHom u) u.coeff
    (fun _ ↦ rfl)).2

/-- Pointwise Fourier coefficient bound on `BeamSpace`. -/
theorem norm_coeff_le (u : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    ‖u.coeff p‖ *
      (Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ s) ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (toLpHom u) p
  change ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖ ≤ ‖u‖ at h
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spaceWeight_pos ρ s p).le] at h

/-- Upper bound criterion for the norm on `BeamSpace`. -/
theorem norm_le_of_tsum_le {u : BeamSpace ν d ρ s} {C : ℝ} (hC : 0 ≤ C)
    (h : (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖u.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s)) ≤ C ^ 2) :
    ‖u‖ ≤ C := by
  rw [← sq_le_sq₀ (norm_nonneg u) hC, norm_sq_eq_tsum]; exact h

end BeamSpace

/-- Zero-spatial-mean analytic-Sobolev space $H^{\rho,s}_0(\mathbb{T}^{\nu+d}; \mathbb{R})$. -/
@[ext]
structure BeamZeroMeanSpace (ν d : ℕ) (ρ s : ℝ) where
  /-- Complex Fourier coefficients $(v_{k,j})$. -/
  coeff : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ
  /-- Reality condition $v_{-k,-j} = \overline{v_{k,j}}$. -/
  conj_symm : ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), coeff (-k, -j) = star (coeff (k, j))
  /-- Square-summability of weighted Fourier coefficients. -/
  mem_weighted_l2 : Memℓp (fun p ↦ coeff p *
    ((Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
      spatiotemporalBracket p.1 p.2 ^ s : ℝ) : ℂ)) 2
  /-- Zero spatial mean $v_{k,0} = 0$ for all $k \in \mathbb{Z}^\nu$. -/
  zero_spatial_mean : ∀ k : Fin ν → ℤ, coeff (k, 0) = 0

namespace BeamZeroMeanSpace

variable {ν d : ℕ} {ρ s : ℝ}

/-- Zero element of `BeamZeroMeanSpace`. -/
instance : Zero (BeamZeroMeanSpace ν d ρ s) where
  zero :=
    { coeff := 0
      conj_symm := fun _ _ ↦ by simp
      mem_weighted_l2 := by
        convert zero_memℓp (α := (Fin ν → ℤ) × (Fin d → ℤ)) (E := fun _ ↦ ℂ) (p := 2)
        simp
      zero_spatial_mean := fun _ ↦ rfl }

/-- Addition on `BeamZeroMeanSpace`. -/
instance : Add (BeamZeroMeanSpace ν d ρ s) where
  add u v :=
    { coeff := u.coeff + v.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_add u.mem_weighted_l2 v.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k, v.zero_spatial_mean k] }

/-- Negation on `BeamZeroMeanSpace`. -/
instance : Neg (BeamZeroMeanSpace ν d ρ s) where
  neg u :=
    { coeff := -u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_neg u.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k] }

/-- Subtraction on `BeamZeroMeanSpace`. -/
instance : Sub (BeamZeroMeanSpace ν d ρ s) where
  sub u v :=
    { coeff := u.coeff - v.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j, v.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_sub u.mem_weighted_l2 v.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k, v.zero_spatial_mean k] }

/-- Natural-number scalar multiplication on `BeamZeroMeanSpace`. -/
instance : SMul ℕ (BeamZeroMeanSpace ν d ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := by
        simpa [Nat.cast_smul_eq_nsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k] }

/-- Integer scalar multiplication on `BeamZeroMeanSpace`. -/
instance : SMul ℤ (BeamZeroMeanSpace ν d ρ s) where
  smul n u :=
    { coeff := n • u.coeff
      conj_symm := fun k j ↦ by simp [u.conj_symm k j]
      mem_weighted_l2 := by
        simpa [Int.cast_smul_eq_zsmul] using memℓp_weighted_smul_real (n : ℝ) u.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k] }

/-- Real scalar multiplication on `BeamZeroMeanSpace`. -/
noncomputable instance : SMul ℝ (BeamZeroMeanSpace ν d ρ s) where
  smul r u :=
    { coeff := r • u.coeff
      conj_symm := fun k j ↦ by simp [Complex.real_smul, u.conj_symm k j]
      mem_weighted_l2 := memℓp_weighted_smul_real r u.mem_weighted_l2
      zero_spatial_mean := fun k ↦ by simp [u.zero_spatial_mean k] }

@[simp, grind =] lemma coeff_zero (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (0 : BeamZeroMeanSpace ν d ρ s).coeff p = 0 := rfl
@[simp, grind =] lemma coeff_add (u v : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (u + v).coeff p = u.coeff p + v.coeff p := rfl
@[simp, grind =] lemma coeff_neg (u : BeamZeroMeanSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (-u).coeff p = -u.coeff p := rfl
@[simp, grind =] lemma coeff_sub (u v : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (u - v).coeff p = u.coeff p - v.coeff p := rfl
@[simp, grind =] lemma coeff_smul (r : ℝ) (u : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) : (r • u).coeff p = (r : ℂ) * u.coeff p := by
  change (r • u.coeff) p = _; simp [Complex.real_smul]
@[simp, grind =] lemma coeff_spatial_zero (v : BeamZeroMeanSpace ν d ρ s) (k : Fin ν → ℤ) :
    v.coeff (k, 0) = 0 := v.zero_spatial_mean k
/-- The `(0, 0)` Fourier coefficient of `BeamZeroMeanSpace` has zero imaginary part. -/
lemma coeff_zero_im (v : BeamZeroMeanSpace ν d ρ s) : (v.coeff (0, 0)).im = 0 := by simp

/-- Additive group structure on `BeamZeroMeanSpace`. -/
instance : AddCommGroup (BeamZeroMeanSpace ν d ρ s) :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ BeamZeroMeanSpace.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `BeamZeroMeanSpace`. -/
noncomputable instance : Module ℝ (BeamZeroMeanSpace ν d ρ s) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BeamZeroMeanSpace.ext)
    fun _ _ ↦ rfl

/-- Underlying linear map $H^{\rho,s}_0 \to H^{\rho,s}$. -/
noncomputable def toBeamLinear : BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamSpace ν d ρ s where
  toFun v := ⟨v.coeff, v.conj_symm, v.mem_weighted_l2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma injective_toBeamLinear :
    Function.Injective (toBeamLinear (ν := ν) (d := d) (ρ := ρ) (s := s)) := by
  intro u v h; ext p; exact congr_fun (congr_arg BeamSpace.coeff h) p

/-- Normed group structure on `BeamZeroMeanSpace`. -/
noncomputable instance : NormedAddCommGroup (BeamZeroMeanSpace ν d ρ s) :=
  NormedAddCommGroup.induced (BeamZeroMeanSpace ν d ρ s) (BeamSpace ν d ρ s)
    (toBeamLinear (ν := ν) (d := d) (ρ := ρ) (s := s)).toAddMonoidHom injective_toBeamLinear

/-- Normed $\mathbb{R}$-vector space structure on `BeamZeroMeanSpace`. -/
noncomputable instance : NormedSpace ℝ (BeamZeroMeanSpace ν d ρ s) where
  norm_smul_le r u := by
    change ‖toBeamLinear (r • u)‖ ≤ ‖r‖ * ‖toBeamLinear u‖
    rw [map_smul, norm_smul]

/-- Canonical linear isometric embedding $H^{\rho,s}_0 \hookrightarrow H^{\rho,s}$. -/
noncomputable def toBeamSpace : BeamZeroMeanSpace ν d ρ s →ₗᵢ[ℝ] BeamSpace ν d ρ s where
  toLinearMap := toBeamLinear
  norm_map' _ := rfl

@[simp, grind =]
lemma coeff_toBeamSpace (v : BeamZeroMeanSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (toBeamSpace v).coeff p = v.coeff p := rfl

/-- Completeness of `BeamZeroMeanSpace`. -/
instance : CompleteSpace (BeamZeroMeanSpace ν d ρ s) := by
  let compLp : BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 :=
    BeamSpace.toLpHom.comp toBeamLinear
  have hiso : Isometry compLp := fun _ _ ↦ rfl
  rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
  have hrange : Set.range compLp =
      {f : lp (fun _ : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ℂ) 2 |
        (∀ p, f (-p) = star (f p)) ∧
          ∀ p ∈ {q : (Fin ν → ℤ) × (Fin d → ℤ) | q.2 = 0}, f p = 0} := by
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq, compLp, LinearMap.comp_apply]
    refine ⟨?_, fun ⟨hf_conj, hf_zero⟩ ↦ ?_⟩
    · rintro ⟨v, rfl⟩
      refine ⟨fun ⟨k, j⟩ ↦ ?_, fun ⟨k, j⟩ hj ↦ ?_⟩
      · change v.coeff (-k, -j) * (spaceWeight ρ s (-k, -j) : ℂ) =
          star (v.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ))
        have hneg : spaceWeight ρ s (-k, -j) = spaceWeight ρ s (k, j) := spaceWeight_neg ρ s (k, j)
        rw [v.conj_symm k j, hneg, star_mul', Complex.star_def, Complex.conj_ofReal]
      · dsimp only at hj; subst hj; change v.coeff (k, 0) * _ = 0
        rw [v.zero_spatial_mean k, zero_mul]
    · refine ⟨⟨fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ), fun k j ↦ ?_, ?_, fun k ↦ ?_⟩, ?_⟩
      · change f (-k, -j) * (((spaceWeight ρ s (-k, -j))⁻¹ : ℝ) : ℂ) =
          star (f (k, j) * (((spaceWeight ρ s (k, j))⁻¹ : ℝ) : ℂ))
        have hneg : spaceWeight ρ s (-k, -j) = spaceWeight ρ s (k, j) := spaceWeight_neg ρ s (k, j)
        have hf' : f (-k, -j) = star (f (k, j)) := hf_conj (k, j)
        rw [hf', hneg, star_mul', Complex.star_def, Complex.conj_ofReal]
      · have heq : (fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) * (spaceWeight ρ s p : ℂ)) =
            (f : (Fin ν → ℤ) × (Fin d → ℤ) → ℂ) := by
          funext p
          have hne : spaceWeight ρ s p ≠ 0 := (spaceWeight_pos ρ s p).ne'
          rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
        change Memℓp (fun p ↦ f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) *
          (spaceWeight ρ s p : ℂ)) 2
        rw [heq]
        exact f.2
      · rw [hf_zero (k, 0) rfl, zero_mul]
      · ext p
        have hne : spaceWeight ρ s p ≠ 0 := (spaceWeight_pos ρ s p).ne'
        change f p * (((spaceWeight ρ s p)⁻¹ : ℝ) : ℂ) * (spaceWeight ρ s p : ℂ) = f p
        rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, mul_one]
  rw [hrange]
  exact (isClosed_conjSymm_zeroLocus (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ -p)
    {q | q.2 = 0}).isComplete

/-- Summability of weighted squared Fourier coefficients on `BeamZeroMeanSpace`. -/
theorem summable_norm_sq (v : BeamZeroMeanSpace ν d ρ s) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖v.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
  BeamSpace.summable_norm_sq (toBeamSpace v)

/-- Squared norm formula on `BeamZeroMeanSpace`. -/
theorem norm_sq_eq_tsum (v : BeamZeroMeanSpace ν d ρ s) :
    ‖v‖ ^ 2 = ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖v.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) := by
  rw [← toBeamSpace.norm_map v]; exact BeamSpace.norm_sq_eq_tsum (toBeamSpace v)

/-- Pointwise Fourier coefficient bound on `BeamZeroMeanSpace`. -/
theorem norm_coeff_le (v : BeamZeroMeanSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    ‖v.coeff p‖ *
      (Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ s) ≤ ‖v‖ := by
  rw [← toBeamSpace.norm_map v]; exact BeamSpace.norm_coeff_le (toBeamSpace v) p

/-- Upper bound criterion for the norm on `BeamZeroMeanSpace`. -/
theorem norm_le_of_tsum_le {v : BeamZeroMeanSpace ν d ρ s} {C : ℝ} (hC : 0 ≤ C)
    (h : (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖v.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s)) ≤ C ^ 2) :
    ‖v‖ ≤ C :=
  BeamSpace.norm_le_of_tsum_le (u := toBeamSpace v) hC h

end BeamZeroMeanSpace

/-! ### Inclusions and orthogonal spatial-mean decomposition -/

/-- Continuous linear inclusion $H^{\rho,s}_\varphi \hookrightarrow H^{\rho',s'}_\varphi$. -/
noncomputable def inclusionAngle {ν : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s) :
    BeamAngleSpace ν ρ s →L[ℝ] BeamAngleSpace ν ρ' s' :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦
        { coeff := v.coeff
          conj_symm := v.conj_symm
          mem_weighted_l2 := v.mem_weighted_l2.mono' fun k ↦ by
            simp only [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (angleWeight_pos _ _ k).le]
            exact mul_le_mul_of_nonneg_left (angleWeight_mono hρ hs k) (norm_nonneg _) }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      BeamAngleSpace ν ρ s →ₗ[ℝ] BeamAngleSpace ν ρ' s')
    1 fun v ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ by
        change ‖v.coeff k * (angleWeight ρ' s' k : ℂ)‖ ≤ ‖v.coeff k * (angleWeight ρ s k : ℂ)‖
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (angleWeight_pos _ _ k).le]
        exact mul_le_mul_of_nonneg_left (angleWeight_mono hρ hs k) (norm_nonneg _)

@[simp, grind =]
lemma coeff_inclusionAngle {ν : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (inclusionAngle hρ hs v).coeff k = v.coeff k := rfl

/-- `inclusionAngle` is norm-nonincreasing. -/
theorem norm_inclusionAngle_le {ν : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamAngleSpace ν ρ s) :
    ‖inclusionAngle hρ hs v‖ ≤ ‖v‖ :=
  lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ by
    change ‖(inclusionAngle hρ hs v).coeff k * (angleWeight ρ' s' k : ℂ)‖ ≤
      ‖v.coeff k * (angleWeight ρ s k : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (angleWeight_pos _ _ k).le,
      coeff_inclusionAngle]
    exact mul_le_mul_of_nonneg_left (angleWeight_mono hρ hs k) (norm_nonneg _)

/-- Continuous linear inclusion $H^{\rho,s} \hookrightarrow H^{\rho',s'}$. -/
noncomputable def inclusionSpace {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s) :
    BeamSpace ν d ρ s →L[ℝ] BeamSpace ν d ρ' s' :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦
        { coeff := v.coeff
          conj_symm := v.conj_symm
          mem_weighted_l2 := v.mem_weighted_l2.mono' fun p ↦ by
            simp only [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (spaceWeight_pos _ _ p).le]
            exact mul_le_mul_of_nonneg_left (spaceWeight_mono hρ hs p) (norm_nonneg _) }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      BeamSpace ν d ρ s →ₗ[ℝ] BeamSpace ν d ρ' s')
    1 fun v ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ by
        change ‖v.coeff p * (spaceWeight ρ' s' p : ℂ)‖ ≤ ‖v.coeff p * (spaceWeight ρ s p : ℂ)‖
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spaceWeight_pos _ _ p).le]
        exact mul_le_mul_of_nonneg_left (spaceWeight_mono hρ hs p) (norm_nonneg _)

@[simp, grind =]
lemma coeff_inclusionSpace {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (inclusionSpace hρ hs v).coeff p = v.coeff p := rfl

/-- `inclusionSpace` is norm-nonincreasing. -/
theorem norm_inclusionSpace_le {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamSpace ν d ρ s) :
    ‖inclusionSpace hρ hs v‖ ≤ ‖v‖ :=
  lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ by
    change ‖(inclusionSpace hρ hs v).coeff p * (spaceWeight ρ' s' p : ℂ)‖ ≤
      ‖v.coeff p * (spaceWeight ρ s p : ℂ)‖
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spaceWeight_pos _ _ p).le,
      coeff_inclusionSpace]
    exact mul_le_mul_of_nonneg_left (spaceWeight_mono hρ hs p) (norm_nonneg _)

/-- Continuous linear inclusion $H^{\rho,s}_0 \hookrightarrow H^{\rho',s'}_0$. -/
noncomputable def inclusionZeroMean {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ' s' :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦
        { coeff := v.coeff
          conj_symm := v.conj_symm
          mem_weighted_l2 := (inclusionSpace hρ hs v.toBeamSpace).mem_weighted_l2
          zero_spatial_mean := v.zero_spatial_mean }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ' s')
    1 fun v ↦ by
      rw [one_mul]
      exact norm_inclusionSpace_le hρ hs v.toBeamSpace

@[simp, grind =]
lemma coeff_inclusionZeroMean {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamZeroMeanSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (inclusionZeroMean hρ hs v).coeff p = v.coeff p := rfl

/-- `inclusionZeroMean` is norm-nonincreasing. -/
theorem norm_inclusionZeroMean_le {ν d : ℕ} {ρ ρ' s s' : ℝ} (hρ : ρ' ≤ ρ) (hs : s' ≤ s)
    (v : BeamZeroMeanSpace ν d ρ s) :
    ‖inclusionZeroMean hρ hs v‖ ≤ ‖v‖ :=
  norm_inclusionSpace_le hρ hs v.toBeamSpace

/-- Linear isometric embedding $H^{\rho,s}_\varphi \hookrightarrow H^{\rho,s}$ viewing an
angle-only function as spatially constant. -/
noncomputable def angleLift {ν d : ℕ} {ρ s : ℝ} :
    BeamAngleSpace ν ρ s →ₗᵢ[ℝ] BeamSpace ν d ρ s where
  toFun u₀ :=
    { coeff := fun p ↦ @ite ℂ (p.2 = 0) (Classical.propDecidable _) (u₀.coeff p.1) 0
      conj_symm := fun k j ↦ by
        dsimp only
        by_cases hj : j = 0
        · subst hj; simp [u₀.conj_symm k]
        · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj; simp [hj, hnj]
      mem_weighted_l2 := by
        apply memℓp_gen
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have hu := (u₀.mem_weighted_l2.summable hp).hasSum
        have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, (0 : Fin d → ℤ))) :=
          fun _ _ h ↦ (Prod.mk.inj h).1
        have hsum : HasSum (fun i : (Fin ν → ℤ) × (Fin d → ℤ) ↦
            ‖(@ite ℂ (i.2 = 0) (Classical.propDecidable _) (u₀.coeff i.1) 0) *
              (spaceWeight ρ s i : ℂ)‖ ^ (2 : ℝ≥0∞).toReal)
            (∑' k : Fin ν → ℤ, ‖u₀.coeff k * (angleWeight ρ s k : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) := by
          refine (hinj.hasSum_iff ?_).mp ?_
          · rintro ⟨k, j⟩ hkj
            have hj : j ≠ 0 := fun hj0 ↦ hkj ⟨k, by rw [hj0]⟩
            simp [hj]
          · convert hu using 1
            ext k
            dsimp only [Function.comp_apply]
            rw [ite_eq_left rfl, spaceWeight_zero_right (d := d), angleWeight_def]
        exact hsum.summable }
  map_add' u v := by
    ext ⟨k, j⟩
    change (@ite ℂ (j = 0) (Classical.propDecidable _) ((u + v).coeff k) 0) =
      (@ite ℂ (j = 0) (Classical.propDecidable _) (u.coeff k) 0) +
        (@ite ℂ (j = 0) (Classical.propDecidable _) (v.coeff k) 0)
    by_cases hj : j = 0 <;> simp [hj]
  map_smul' r u := by
    ext ⟨k, j⟩
    change (@ite ℂ (j = 0) (Classical.propDecidable _) ((r • u).coeff k) 0) =
      (r : ℂ) * (@ite ℂ (j = 0) (Classical.propDecidable _) (u.coeff k) 0)
    by_cases hj : j = 0 <;> simp [hj]
  norm_map' u₀ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [BeamSpace.norm_sq_eq_tsum, BeamAngleSpace.norm_sq_eq_tsum]
    have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, (0 : Fin d → ℤ))) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun k ↦ ?_; simp
    · rintro ⟨k, j⟩ hkj
      simp only [Function.mem_support, ne_eq] at hkj
      refine Set.mem_range.mpr ⟨k, ?_⟩
      have hj : j = 0 := by
        by_contra hne
        apply hkj
        change ‖@ite ℂ (j = 0) (Classical.propDecidable _) (u₀.coeff k) 0‖ ^ 2 * _ * _ = 0
        rw [ite_eq_right hne]
        simp
      exact Prod.ext rfl hj.symm

@[simp]
lemma coeff_angleLift_zero {ν d : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (angleLift (d := d) u₀).coeff (k, 0) = u₀.coeff k := by simp [angleLift]

lemma coeff_angleLift_of_ne_zero {ν d : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) :
    (angleLift u₀).coeff (k, j) = 0 := by simp [angleLift, hj]

/-- Orthogonal spatial-mean projector $\Pi_0 : H^{\rho,s} \to H^{\rho,s}_\varphi$. -/
noncomputable def spatialMeanProj {ν d : ℕ} {ρ s : ℝ} :
    BeamSpace ν d ρ s →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun k ↦ u.coeff (k, 0)
          conj_symm := fun k ↦ by simpa using u.conj_symm k 0
          mem_weighted_l2 := by
            apply memℓp_gen
            have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
            have hcomp : Summable fun k : Fin ν → ℤ ↦
                ‖u.coeff (k, 0) * (spaceWeight ρ s (k, 0) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal :=
              (u.mem_weighted_l2.summable hp).comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
            convert hcomp using 1; ext k; rw [spaceWeight_zero_right (d := d)] }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      BeamSpace ν d ρ s →ₗ[ℝ] BeamAngleSpace ν ρ s)
    1 fun u ↦ by
      rw [one_mul, ← (angleLift (d := d)).norm_map]
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦ ?_
      change ‖(@ite ℂ (j = 0) (Classical.propDecidable _) (u.coeff (k, 0)) 0) *
          (spaceWeight ρ s (k, j) : ℂ)‖ ≤
        ‖u.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ)‖
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ite_eq_right hj, zero_mul, norm_zero]; exact norm_nonneg _

@[simp, grind =]
lemma coeff_spatialMeanProj {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s) (k : Fin ν → ℤ) :
    (spatialMeanProj u).coeff k = u.coeff (k, 0) := rfl

/-- `spatialMeanProj` has operator norm at most $1$. -/
theorem norm_spatialMeanProj_le {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s) :
    ‖spatialMeanProj u‖ ≤ ‖u‖ := by
  rw [← (angleLift (d := d)).norm_map]
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦ ?_
  change ‖(angleLift (d := d) (spatialMeanProj u)).coeff (k, j) *
      (spaceWeight ρ s (k, j) : ℂ)‖ ≤
    ‖u.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ)‖
  by_cases hj : j = 0
  · subst hj; simp
  · rw [coeff_angleLift_of_ne_zero _ _ hj, zero_mul, norm_zero]
    exact norm_nonneg _

/-- Orthogonal spatial-zero-mean projector $\Pi_0^\perp : H^{\rho,s} \to H^{\rho,s}_0$. -/
noncomputable def spatialZeroMeanProj {ν d : ℕ} {ρ s : ℝ} :
    BeamSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun p ↦ @ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (u.coeff p)
          conj_symm := fun k j ↦ by
            dsimp only
            by_cases hj : j = 0
            · subst hj; simp
            · have hnj : -j ≠ 0 := neg_ne_zero.mpr hj; simp [hj, hnj, u.conj_symm k j]
          mem_weighted_l2 := u.mem_weighted_l2.mono' fun p ↦ by
            by_cases hp : p.2 = 0
            · rw [ite_eq_left hp, zero_mul, norm_zero]; exact norm_nonneg _
            · rw [ite_eq_right hp]
          zero_spatial_mean := fun k ↦ by simp }
       map_add' := fun u v ↦ by
         ext p
         change (@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 ((u + v).coeff p)) =
           (@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (u.coeff p)) +
             (@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (v.coeff p))
         by_cases hp : p.2 = 0 <;> simp [hp]
       map_smul' := fun r u ↦ by
         ext p
         change (@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 ((r • u).coeff p)) =
           (r : ℂ) * (@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (u.coeff p))
         by_cases hp : p.2 = 0 <;> simp [hp] } :
      BeamSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    1 fun u ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
      change ‖(@ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (u.coeff p)) *
        (spaceWeight ρ s p : ℂ)‖ ≤ ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
      by_cases hp : p.2 = 0
      · rw [ite_eq_left hp, zero_mul, norm_zero]; exact norm_nonneg _
      · rw [ite_eq_right hp]

lemma coeff_spatialZeroMeanProj {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (spatialZeroMeanProj u).coeff p =
      @ite ℂ (p.2 = 0) (Classical.propDecidable _) 0 (u.coeff p) := rfl

lemma coeff_spatialZeroMeanProj_of_ne_zero {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (k : Fin ν → ℤ) {j : Fin d → ℤ} (hj : j ≠ 0) :
    (spatialZeroMeanProj u).coeff (k, j) = u.coeff (k, j) := by
  simp [coeff_spatialZeroMeanProj, hj]

/-- `spatialZeroMeanProj` has operator norm at most $1$. -/
theorem norm_spatialZeroMeanProj_le {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s) :
    ‖spatialZeroMeanProj u‖ ≤ ‖u‖ := by
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
  change ‖(spatialZeroMeanProj u).coeff p * (spaceWeight ρ s p : ℂ)‖ ≤
    ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
  rw [coeff_spatialZeroMeanProj]
  by_cases hp : p.2 = 0
  · rw [ite_eq_left hp, zero_mul, norm_zero]; exact norm_nonneg _
  · rw [ite_eq_right hp]

@[simp]
lemma spatialMeanProj_angleLift {ν d : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s) :
    spatialMeanProj (angleLift (d := d) u₀) = u₀ := by ext k; simp

@[simp]
lemma spatialMeanProj_toBeamSpace {ν d : ℕ} {ρ s : ℝ} (v : BeamZeroMeanSpace ν d ρ s) :
    spatialMeanProj v.toBeamSpace = 0 := by ext k; simp [BeamAngleSpace.coeff_zero]

@[simp]
lemma spatialZeroMeanProj_toBeamSpace {ν d : ℕ} {ρ s : ℝ} (v : BeamZeroMeanSpace ν d ρ s) :
    spatialZeroMeanProj v.toBeamSpace = v := by
  ext ⟨k, j⟩
  by_cases hj : j = 0
  · subst hj; simp [coeff_spatialZeroMeanProj]
  · simp [coeff_spatialZeroMeanProj, hj]

/-- Orthogonal decomposition $u = \Pi_0 u + \Pi_0^\perp u$ in `BeamSpace`. -/
theorem angleLift_spatialMeanProj_add_spatialZeroMeanProj {ν d : ℕ} {ρ s : ℝ}
    (u : BeamSpace ν d ρ s) :
    angleLift (spatialMeanProj u) + (spatialZeroMeanProj u).toBeamSpace = u := by
  ext ⟨k, j⟩
  by_cases hj : j = 0
  · subst hj; simp [coeff_spatialZeroMeanProj]
  · simp [coeff_angleLift_of_ne_zero _ _ hj, coeff_spatialZeroMeanProj_of_ne_zero _ _ hj]

/-- Pythagorean norm identity $\|u\|_{\rho,s}^2 = \|\Pi_0 u\|_{\varphi,\rho,s}^2 +
\|\Pi_0^\perp u\|_{\rho,s}^2$. -/
theorem norm_sq_eq_spatialMeanProj_add_spatialZeroMeanProj {ν d : ℕ} {ρ s : ℝ}
    (u : BeamSpace ν d ρ s) :
    ‖u‖ ^ 2 = ‖spatialMeanProj u‖ ^ 2 + ‖spatialZeroMeanProj u‖ ^ 2 := by
  rw [← (angleLift (d := d)).norm_map (spatialMeanProj u),
    ← BeamZeroMeanSpace.toBeamSpace.norm_map (spatialZeroMeanProj u),
    BeamSpace.norm_sq_eq_tsum u, BeamSpace.norm_sq_eq_tsum (angleLift (spatialMeanProj u)),
    BeamSpace.norm_sq_eq_tsum (spatialZeroMeanProj u).toBeamSpace,
    ← Summable.tsum_add (BeamSpace.summable_norm_sq _) (BeamSpace.summable_norm_sq _)]
  refine tsum_congr fun ⟨k, j⟩ ↦ ?_
  by_cases hj : j = 0
  · subst hj; simp [coeff_spatialZeroMeanProj]
  · simp [coeff_angleLift_of_ne_zero _ _ hj, coeff_spatialZeroMeanProj_of_ne_zero _ _ hj]

end AnalyticSobolevSpaces

end Papers.arxiv_2401_02628
