module

public import Papers.arxiv_2408_01913.ConstructiveInverse
public import Papers.arxiv_2408_01913.Parameters

/-!
# Integrated Density of States Foundations: Transpose Gluing and Scale Inequalities

This module establishes the operator-transpose right-collar gluing machinery and multiscale
parameter inequalities needed for finite-volume and infinite-volume Hölder regularity of the
integrated density of states in `arXiv:2408.01913v1`:

1. **Operator transpose, right-collar elimination, and 3-zone outer-block row bound**:
   Defines the matrix-entry transpose `transposeOp` on `L2Op d`, deduces right-collar gluing and
   elimination (`rightGluingLOp`, `rightGluingKOp`, `right_gluing_T_comp_L_eq`,
   `right_collar_MN_exists`, `greenOp_comp_restrictOp_collar_eq`), and proves the 3-zone
   outer-block row estimate (`gluing_row_bounds_threeZone`) yielding full `R ^ (-α₁ + α₀)`
   off-patch decay using only `0`-Sobolev bounds on `greenOp (U l) T` together with lower-scale
   collar operators `(M_right, N_right)`.
2. **Scale selection and parameter inequalities**:
   Establishes scale selection `exists_ids_scale_of_lt` (`δ_{s+2}^{17 / (135 * μ)} ≤ η <
   δ_{s+1}^{17 / (135 * μ)}`) together with the uniform row-perturbation, resolvent-norm, and
   resonant-block counting inequalities (`ids_case3_row_bound`, `ids_green_zero_lt_half_inv_eta`,
   `ids_eigenvalue_count_bound`) across the full exponent range
   `μ ∈ [3400 * τ / (2 * α₁ + 3097 * τ), 1 / 2)`.

## Main declarations

- **Operator transpose and right-collar gluing**: `transposeOp`, `transposeOp_eq_ofKernel`,
  `transposeOp_comp`, `sobolevNorm_transposeOp`, `transposeOp_greenOp`, `rightGluingLOp`,
  `rightGluingKOp`, `right_gluing_T_comp_L_eq`, `right_collar_MN_exists`,
  `greenOp_comp_restrictOp_collar_eq`.
- **Three-zone outer-block row bound**: `threeZoneRowConst`, `gluing_row_bounds_threeZone`.
- **Scale selection and parameter inequalities**: `exists_ids_scale_of_lt`, `ids_case3_row_bound`,
  `ids_green_zero_lt_half_inv_eta`, `ids_eigenvalue_count_bound`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 1.1.2 (`\eqref{ids}`,
Theorem `\ref{tids}`, lines 304–327) and Section 7 (`\eqref{et}`, `\eqref{ets}`,
`\eqref{idsql}`, `\eqref{et-1}`, lines 2893–3025).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Operator Transpose, Right-Collar Elimination, and 3-Zone Row Bounds -/

section TransposeAndRightCollar

variable {d : ℕ}

private lemma conjVec_mem (u : L2Lattice d) : Memℓp (fun k : Fin d → ℤ ↦ star (u k)) 2 :=
  (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr <|
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2).congr fun k ↦ by
      rw [norm_star]

private def conjVec (u : L2Lattice d) : L2Lattice d := ⟨fun k ↦ star (u k), conjVec_mem u⟩

@[simp] private lemma conjVec_apply (u : L2Lattice d) (k : Fin d → ℤ) :
    conjVec u k = star (u k) := rfl

private lemma conjVec_add (u v : L2Lattice d) : conjVec (u + v) = conjVec u + conjVec v := by
  ext k; simp [star_add]

private lemma conjVec_smul (c : ℂ) (u : L2Lattice d) :
    conjVec (c • u) = star c • conjVec u := by
  ext k; simp [star_mul']

private lemma norm_conjVec (u : L2Lattice d) : ‖conjVec u‖ = ‖u‖ := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (conjVec u)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simp only [ENNReal.toReal_ofNat, conjVec_apply, norm_star] at h1 h2
  have hsq : ‖conjVec u‖ ^ (2 : ℝ) = ‖u‖ ^ (2 : ℝ) := h1.trans h2.symm
  calc ‖conjVec u‖ = (‖conjVec u‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    _ = (‖u‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by rw [hsq]
    _ = ‖u‖ := by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num

private lemma conjVec_deltaBasis (n : Fin d → ℤ) : conjVec (deltaBasis n) = deltaBasis n := by
  ext k; by_cases h : k = n <;> simp [deltaBasis_apply, h]

/-- The matrix-entry transpose `Aᵀ` of a bounded operator `A : L2Op d`, satisfying
`opEntry (transposeOp A) m n = opEntry A n m` for all `m, n : Fin d → ℤ`. -/
def transposeOp (A : L2Op d) : L2Op d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ conjVec (A.adjoint (conjVec u))
      map_add' := fun u v ↦ by rw [conjVec_add, map_add, conjVec_add]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, conjVec_smul, map_smul, star_star] }
    ‖A.adjoint‖ fun u ↦ by
      change ‖conjVec (A.adjoint (conjVec u))‖ ≤ ‖A.adjoint‖ * ‖u‖
      rw [norm_conjVec]
      exact (A.adjoint.le_opNorm (conjVec u)).trans_eq (by rw [norm_conjVec])

@[simp, grind =] theorem opEntry_transposeOp (A : L2Op d) (m n : Fin d → ℤ) :
    opEntry (transposeOp A) m n = opEntry A n m := by
  rw [opEntry_eq_apply, transposeOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    conjVec_deltaBasis, conjVec_apply, ← inner_deltaBasis_left,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.star_def,
    starRingEnd_self_apply, opEntry_def]

/-- When `sobolevNorm 0 A < ⊤`, `transposeOp A` agrees with `ofKernel (fun m n ↦ opEntry A n m)`. -/
theorem transposeOp_eq_ofKernel {A : L2Op d} (hA : sobolevNorm 0 A < ⊤) :
    transposeOp A = ofKernel fun m n ↦ opEntry A n m := by
  have hsup (k : Fin d → ℤ) :
      (⨆ l : Fin d → ℤ, (‖opEntry A l (k + l)‖₊ : ℝ≥0∞)) =
        ⨆ l' : Fin d → ℤ, (‖opEntry A (-k + l') l'‖₊ : ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun l ↦ ?_) (iSup_le fun l' ↦ ?_)
    · have := le_iSup (fun j ↦ (‖opEntry A (-k + j) j‖₊ : ℝ≥0∞)) (k + l)
      rwa [neg_add_cancel_left] at this
    · have := le_iSup (fun j ↦ (‖opEntry A j (k + j)‖₊ : ℝ≥0∞)) (-k + l')
      rwa [add_neg_cancel_left] at this
  have hlt : (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖opEntry A l (k + l)‖₊ : ℝ≥0∞)) < ⊤ := by
    simp_rw [hsup]
    have heq := (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦
      ⨆ l' : Fin d → ℤ, (‖opEntry A (k + l') l'‖₊ : ℝ≥0∞)
    simp only [Equiv.neg_apply] at heq
    rw [heq]
    simpa [sobolevNorm_def] using hA
  exact ext_opEntry fun m n ↦ by rw [opEntry_transposeOp, opEntry_ofKernel hlt]

@[simp] theorem transposeOp_transposeOp (A : L2Op d) : transposeOp (transposeOp A) = A :=
  ext_opEntry fun m n ↦ by simp

@[simp] theorem transposeOp_zero : transposeOp (0 : L2Op d) = 0 :=
  ext_opEntry fun m n ↦ by simp

@[simp] theorem transposeOp_one : transposeOp (1 : L2Op d) = 1 :=
  ext_opEntry fun m n ↦ by simp [opEntry_one, eq_comm]

@[simp] theorem transposeOp_add (A B : L2Op d) :
    transposeOp (A + B) = transposeOp A + transposeOp B :=
  ext_opEntry fun m n ↦ by simp

@[simp] theorem transposeOp_neg (A : L2Op d) : transposeOp (-A) = -transposeOp A :=
  ext_opEntry fun m n ↦ by simp

@[simp] theorem transposeOp_sub (A B : L2Op d) :
    transposeOp (A - B) = transposeOp A - transposeOp B :=
  ext_opEntry fun m n ↦ by simp

@[simp] theorem transposeOp_smul (c : ℂ) (A : L2Op d) :
    transposeOp (c • A) = c • transposeOp A :=
  ext_opEntry fun m n ↦ by simp

/-- Transpose reverses composition: `transposeOp (A ∘L B) = transposeOp B ∘L transposeOp A`. -/
theorem transposeOp_comp (A B : L2Op d) :
    transposeOp (A ∘L B) = transposeOp B ∘L transposeOp A :=
  ext_opEntry fun m n ↦ by
    rw [opEntry_transposeOp, opEntry_comp, opEntry_comp]
    exact tsum_congr fun k ↦ by rw [opEntry_transposeOp, opEntry_transposeOp, mul_comm]

/-- `sobolevNorm α (transposeOp A) = sobolevNorm α A` for all `α : ℝ` and `A : L2Op d`. -/
@[simp] theorem sobolevNorm_transposeOp (α : ℝ) (A : L2Op d) :
    sobolevNorm α (transposeOp A) = sobolevNorm α A := by
  rw [sobolevNorm_def, sobolevNorm_def, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, norm_neg, opEntry_transposeOp]
  congr 1
  refine le_antisymm (iSup_le fun l ↦ ?_) (iSup_le fun l' ↦ ?_)
  · have := le_iSup (fun j ↦ (‖opEntry A (k + j) j‖₊ : ℝ≥0∞)) (-k + l)
    rwa [add_neg_cancel_left] at this
  · have := le_iSup (fun j ↦ (‖opEntry A j (-k + j)‖₊ : ℝ≥0∞)) (k + l')
    rwa [neg_add_cancel_left] at this

theorem inBlockOp_transposeOp_iff {B C : Set (Fin d → ℤ)} {A : L2Op d} :
    InBlockOp B C (transposeOp A) ↔ InBlockOp C B A := by
  simp only [inBlockOp_iff_opEntry, opEntry_transposeOp]
  exact ⟨fun h m n hmn ↦ h n m hmn.symm, fun h m n hmn ↦ h n m hmn.symm⟩

@[simp] theorem transposeOp_restrictOp (S : Set (Fin d → ℤ)) :
    transposeOp (restrictOp S) = restrictOp S :=
  ext_opEntry fun m n ↦ by
    rw [opEntry_transposeOp, opEntry_restrictOp, opEntry_restrictOp]
    by_cases h : m = n
    · subst h; simp
    · by_cases hm : m ∈ S <;> by_cases hn : n ∈ S <;> simp [hm, hn, h, Ne.symm h]

@[simp] theorem transposeOp_restrictSub (A : L2Op d) (S : Set (Fin d → ℤ)) :
    transposeOp (restrictSub A S) = restrictSub (transposeOp A) S := by
  rw [restrictSub_def, restrictSub_def, transposeOp_comp, transposeOp_comp,
    transposeOp_restrictOp, ContinuousLinearMap.comp_assoc]

/-- Transpose of a convolution operator `hoppingOp φ` reverses the hopping profile `k ↦ φ (-k)`. -/
theorem transposeOp_hoppingOp (φ : (Fin d → ℤ) → ℂ) :
    transposeOp (hoppingOp φ) = hoppingOp (fun k ↦ φ (-k)) := by
  have hl1 : (∑' k : Fin d → ℤ, (‖φ (-k)‖₊ : ℝ≥0∞)) = ∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) :=
    (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ (‖φ k‖₊ : ℝ≥0∞)
  by_cases hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤
  · have hφ' : (∑' k : Fin d → ℤ, (‖φ (-k)‖₊ : ℝ≥0∞)) < ⊤ := by rwa [hl1]
    exact ext_opEntry fun m n ↦ by
      rw [opEntry_transposeOp, opEntry_hoppingOp hφ, opEntry_hoppingOp hφ', neg_sub]
  · have hφ' : ¬ (∑' k : Fin d → ℤ, (‖φ (-k)‖₊ : ℝ≥0∞)) < ⊤ := by rwa [hl1]
    rw [hoppingOp_def, hoppingOp_def]
    simp [hφ, hφ']

@[simp] theorem transposeOp_diagOp (f : (Fin d → ℤ) → ℂ) : transposeOp (diagOp f) = diagOp f := by
  by_cases hf : BddAbove (Set.range fun n ↦ ‖f n‖)
  · exact ext_opEntry fun m n ↦ by
      rw [opEntry_transposeOp, opEntry_diagOp hf, opEntry_diagOp hf]
      by_cases h : m = n
      · subst h; simp
      · simp [h, Ne.symm h]
  · rw [diagOp_def]; dsimp only; simp [hf]

/-- Transpose of `qpHamiltonian v ω φ ε z` replaces the hopping kernel `φ` with `k ↦ φ (-k)`. -/
theorem transposeOp_qpHamiltonian (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε z : ℂ) :
    transposeOp (qpHamiltonian v ω φ ε z) = qpHamiltonian v ω (fun k ↦ φ (-k)) ε z := by
  rw [qpHamiltonian_def, qpHamiltonian_def, transposeOp_add, transposeOp_smul,
    transposeOp_hoppingOp, transposeOp_diagOp]

/-- Transpose of `shiftedOp v ω φ ε z E` replaces the hopping kernel `φ` with `k ↦ φ (-k)`. -/
theorem transposeOp_shiftedOp (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε z E : ℂ) :
    transposeOp (shiftedOp v ω φ ε z E) = shiftedOp v ω (fun k ↦ φ (-k)) ε z E := by
  rw [shiftedOp_def, shiftedOp_def, transposeOp_sub, transposeOp_qpHamiltonian,
    transposeOp_smul, transposeOp_one]

@[simp] theorem isInvertibleOn_transposeOp_iff {Λ : Set (Fin d → ℤ)} {T : L2Op d} :
    IsInvertibleOn Λ (transposeOp T) ↔ IsInvertibleOn Λ T := by
  rw [isInvertibleOn_def, isInvertibleOn_def]
  refine ⟨fun ⟨G, hG, hL, hR⟩ ↦ ⟨transposeOp G, inBlockOp_transposeOp_iff.mpr hG, ?_, ?_⟩,
    fun ⟨G, hG, hL, hR⟩ ↦ ⟨transposeOp G, inBlockOp_transposeOp_iff.mpr hG, ?_, ?_⟩⟩
  · have := congrArg transposeOp hR
    rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_transposeOp,
      transposeOp_restrictOp] at this
  · have := congrArg transposeOp hL
    rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_transposeOp,
      transposeOp_restrictOp] at this
  · have := congrArg transposeOp hR
    rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_restrictOp] at this
  · have := congrArg transposeOp hL
    rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_restrictOp] at this

/-- Transpose commutes with finite-block Green's operators:
`transposeOp (greenOp Λ T) = greenOp Λ (transposeOp T)`. -/
theorem transposeOp_greenOp (Λ : Set (Fin d → ℤ)) (T : L2Op d) :
    transposeOp (greenOp Λ T) = greenOp Λ (transposeOp T) := by
  by_cases h : IsInvertibleOn Λ T
  · refine greenOp_unique (inBlockOp_transposeOp_iff.mpr (greenOp_inBlockOp Λ T)) ?_ ?_
    · rw [← transposeOp_restrictSub, ← transposeOp_comp, restrictSub_comp_greenOp h,
        transposeOp_restrictOp]
    · rw [← transposeOp_restrictSub, ← transposeOp_comp, greenOp_comp_restrictSub h,
        transposeOp_restrictOp]
  · have h' : ¬ IsInvertibleOn Λ (transposeOp T) := mt isInvertibleOn_transposeOp_iff.mp h
    rw [greenOp_def, greenOp_def]
    simp [h, h']

/-- Right-glued local Green's operator `L_right = transposeOp (gluingLOp G₁ U (transposeOp T))`. -/
def rightGluingLOp (G₁ : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (T : L2Op d) : L2Op d :=
  transposeOp (gluingLOp G₁ U (transposeOp T))

/-- Right-glued boundary hopping operator
`K_right = transposeOp (gluingKOp G₁ X U (fun k ↦ φ (-k)) ε (transposeOp T))`. -/
def rightGluingKOp (G₁ X : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) : L2Op d :=
  transposeOp (gluingKOp G₁ X U (fun k ↦ φ (-k)) ε (transposeOp T))

/-- `rightGluingLOp G₁ U T` lies in `InBlockOp X G₁` whenever `U l ⊆ X` for all `l ∈ G₁`. -/
theorem inBlockOp_rightGluingLOp {G₁ X : Finset (Fin d → ℤ)}
    {U : (Fin d → ℤ) → Finset (Fin d → ℤ)} (hUX : ∀ l ∈ G₁, U l ⊆ X) (T : L2Op d) :
    InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) (rightGluingLOp G₁ U T) :=
  inBlockOp_transposeOp_iff.mpr (inBlockOp_gluingLOp hUX (transposeOp T))

/-- `rightGluingKOp G₁ X U φ ε T` lies in `InBlockOp X G₁`. -/
theorem inBlockOp_rightGluingKOp (G₁ X : Finset (Fin d → ℤ))
    (U : (Fin d → ℤ) → Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) :
    InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) (rightGluingKOp G₁ X U φ ε T) :=
  inBlockOp_transposeOp_iff.mpr (inBlockOp_gluingKOp G₁ X U (fun k ↦ φ (-k)) ε (transposeOp T))

/-- Exact right-gluing identity for `T = shiftedOp v ω φ ε θ E`:
`restrictSub T X ∘L rightGluingLOp G₁ U T = restrictOp G₁ + rightGluingKOp G₁ X U φ ε T`. -/
theorem right_gluing_T_comp_L_eq {G₁ X : Finset (Fin d → ℤ)}
    {U : (Fin d → ℤ) → Finset (Fin d → ℤ)}
    (hGX : G₁ ⊆ X) (hlU : ∀ l ∈ G₁, l ∈ U l) (hUX : ∀ l ∈ G₁, U l ⊆ X)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ E : ℂ}
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖))
    (hinv : ∀ l ∈ G₁, IsInvertibleOn (U l : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ E)) :
    let T := shiftedOp v ω φ ε θ E
    restrictSub T (X : Set (Fin d → ℤ)) ∘L rightGluingLOp G₁ U T =
      restrictOp (G₁ : Set (Fin d → ℤ)) + rightGluingKOp G₁ X U φ ε T := by
  intro T
  have hinv' : ∀ l ∈ G₁, IsInvertibleOn (U l : Set (Fin d → ℤ))
      (shiftedOp v ω (fun k ↦ φ (-k)) ε θ E) := fun l hl ↦ by
    rw [← transposeOp_shiftedOp, isInvertibleOn_transposeOp_iff]
    exact hinv l hl
  have hgl := congrArg transposeOp (gluing_L_comp_T_eq hGX hlU hUX hv hinv')
  simp only [transposeOp_comp, transposeOp_restrictSub, ← transposeOp_shiftedOp,
    transposeOp_transposeOp, transposeOp_add, transposeOp_restrictOp] at hgl
  exact hgl

/-- **Right-collar elimination (`T_X ∘L M_right = R_{G₁} + N_right`)**: given `X = Z₀ ∪ G₁`
(`Disjoint Z₀ G₁`) and `K_right, L_right ∈ M_{G₁}^X` satisfying
`restrictSub T X ∘L L_right = restrictOp G₁ + K_right` and `sobolevNorm 0 K_right ≤ 1 / 2`,
applying `gluing_collar_MN_exists` to `transposeOp T` and transposing produces `M_right ∈ M_{G₁}^X`
and `N_right ∈ M_{G₁}^{Z₀}` satisfying `restrictSub T X ∘L M_right = restrictOp G₁ + N_right`
together with `0`- and `α`-Sobolev bounds. -/
theorem right_collar_MN_exists {X Z₀ G₁ : Finset (Fin d → ℤ)} (hX : X = Z₀ ∪ G₁)
    (hdisj : Disjoint Z₀ G₁) {T K_right L_right : L2Op d} {α₁ ζ_prev L_0 K_pos L_pos : ℝ}
    (hK_blk : InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) K_right)
    (hL_blk : InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) L_right)
    (hgl : restrictSub T (X : Set (Fin d → ℤ)) ∘L L_right =
      restrictOp (G₁ : Set (Fin d → ℤ)) + K_right)
    (hζp : 1 ≤ ζ_prev) (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    (hK0 : sobolevNorm 0 K_right ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_right ≤ ENNReal.ofReal L_0)
    (hKα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α K_right ≤ ENNReal.ofReal (ζ_prev ^ α * K_pos))
    (hLα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α L_right ≤ ENNReal.ofReal (ζ_prev ^ α * L_pos)) :
    let C_t := tameConst 2 α₁
    let C_s := neumannSeriesConst α₁
    ∃ M_right N_right : L2Op d,
      InBlockOp (X : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) M_right ∧
      InBlockOp (Z₀ : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) N_right ∧
      restrictSub T (X : Set (Fin d → ℤ)) ∘L M_right =
        restrictOp (G₁ : Set (Fin d → ℤ)) + N_right ∧
      sobolevNorm 0 N_right ≤ 2 * sobolevNorm 0 K_right ∧
      sobolevNorm 0 N_right ≤ 1 ∧
      sobolevNorm 0 M_right ≤ ENNReal.ofReal (2 * L_0) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α N_right ≤
          ENNReal.ofReal (C_t * ((5 + C_s) / 2) * ζ_prev ^ α * (1 + K_pos))) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α M_right ≤
          ENNReal.ofReal (C_t * (3 + C_s) * ζ_prev ^ α * (L_0 * (1 + K_pos) + L_pos))) := by
  intro C_t C_s
  have hgl_tr : transposeOp L_right ∘L restrictSub (transposeOp T) (X : Set (Fin d → ℤ)) =
      restrictOp (G₁ : Set (Fin d → ℤ)) + transposeOp K_right := by
    have := congrArg transposeOp hgl
    rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_add, transposeOp_restrictOp] at this
  obtain ⟨M_tr, N_tr, hM_blk, hN_blk, hMN, hN0_two, hN0_one, hM0, hNα, hMα⟩ :=
    gluing_collar_MN_exists hX hdisj (inBlockOp_transposeOp_iff.mpr hK_blk)
      (inBlockOp_transposeOp_iff.mpr hL_blk) hgl_tr hζp hL0_nn hKp_nn hLp_nn
      (by simpa using hK0) (by simpa using hL0)
      (fun α hα ↦ by simpa using hKα α hα) (fun α hα ↦ by simpa using hLα α hα)
  refine ⟨transposeOp M_tr, transposeOp N_tr, inBlockOp_transposeOp_iff.mpr hM_blk,
    inBlockOp_transposeOp_iff.mpr hN_blk, ?_, by simpa using hN0_two, by simpa using hN0_one,
    by simpa using hM0, fun α hα ↦ by simpa using hNα α hα, fun α hα ↦ by simpa using hMα α hα⟩
  have := congrArg transposeOp hMN
  rwa [transposeOp_comp, transposeOp_restrictSub, transposeOp_transposeOp, transposeOp_add,
    transposeOp_restrictOp] at this

/-- Right-collar Green's function decomposition: if `IsInvertibleOn X T`, `M_right ∈ M_{G₁}^X`, and
`restrictSub T X ∘L M_right = restrictOp G₁ + N_right`, then
`greenOp X T ∘L restrictOp G₁ = M_right - greenOp X T ∘L N_right`. -/
theorem greenOp_comp_restrictOp_collar_eq {X G₁ : Set (Fin d → ℤ)} {T M_right N_right : L2Op d}
    (hinv : IsInvertibleOn X T) (hM_blk : InBlockOp X G₁ M_right)
    (hMN : restrictSub T X ∘L M_right = restrictOp G₁ + N_right) :
    greenOp X T ∘L restrictOp G₁ = M_right - greenOp X T ∘L N_right := by
  have h1 : greenOp X T ∘L (restrictSub T X ∘L M_right) = M_right := by
    rw [← ContinuousLinearMap.comp_assoc, greenOp_comp_restrictSub hinv,
      inBlockOp_comp_restrictOp_left hM_blk]
  rw [hMN, ContinuousLinearMap.comp_add] at h1
  exact eq_sub_of_add_eq h1

/-! #### 3-Zone Outer-Block Row Bound -/

/-- Universal constant depending only on `(α₁, α₀)` for the 3-zone outer-block row estimate. -/
def threeZoneRowConst (α₁ α₀ : ℝ) : ℝ :=
  4 * tameConst 2 (α₁ + α₀) ^ 2 * (40 : ℝ) ^ max 0 (α₁ + α₀)

theorem threeZoneRowConst_def (α₁ α₀ : ℝ) :
    threeZoneRowConst α₁ α₀ =
      4 * tameConst 2 (α₁ + α₀) ^ 2 * (40 : ℝ) ^ max 0 (α₁ + α₀) := by rfl

/-- Positivity of `threeZoneRowConst α₁ α₀`. -/
theorem threeZoneRowConst_pos (α₁ α₀ : ℝ) : 0 < threeZoneRowConst α₁ α₀ := by
  rw [threeZoneRowConst_def]
  have := tameConst_pos (n := 2) (by omega) (α₁ + α₀)
  positivity

private lemma sobolevNorm_sub_block_le (β : ℝ) (M : L2Op d) (A B : Set (Fin d → ℤ)) :
    sobolevNorm β (restrictOp A ∘L M ∘L restrictOp B) ≤ sobolevNorm β M := by
  rw [sobolevNorm_def, sobolevNorm_def]
  refine tsum_le_tsum fun k ↦ mul_le_mul' (iSup_le fun l ↦ ?_) le_rfl
  rw [opEntry_restrictOp_comp]
  by_cases hk : k + l ∈ A
  · rw [Set.indicator_of_mem hk, opEntry_comp_restrictOp]
    by_cases hl : l ∈ B
    · rw [Set.indicator_of_mem hl]
      exact le_iSup (fun j ↦ (‖opEntry M (k + j) j‖₊ : ℝ≥0∞)) l
    · simp [hl]
  · simp [hk]

private lemma rpow_one_add_div_neg_le {R c s : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ c) (hs : 0 ≤ s) :
    (1 + R / c) ^ (-s) ≤ c ^ s * R ^ (-s) := by
  have hRc : 0 < R / c := by positivity
  have hle : R / c ≤ 1 + R / c := by linarith
  have h1 := Real.rpow_le_rpow hRc.le hle hs
  have hinv : (1 + R / c) ^ (-s) ≤ (R / c) ^ (-s) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hRc.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hRc s) h1
  refine hinv.trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
    Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), neg_neg, mul_comm]

/-- **Three-zone outer-block row bound**: for `l ∈ Z₀ ⊆ Z₁ ⊆ U l` with `U l = Z₀ ∪ G₁`, scale
`R ≥ 1`, `diam(U l) ≤ 4 * R`, `dist(Z₁, X \ U l) ≥ R / 4`, and `dist(Z₀, U l \ Z₁) ≥ R / 8`,
splitting `R_{U l} = R_{Z₁} + R_{U l \ Z₁}` and applying right-collar elimination on `G₁` bounds
`sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l)` with a full `R ^ (-α₁ + α₀)` decay factor
using only `sobolevNorm 0 (greenOp (U l) T) ≤ B_U0` and lower-scale norms `(M_0, M_α₁, N_α₁)`. -/
theorem gluing_row_bounds_threeZone {G X : Finset (Fin d → ℤ)}
    {U : (Fin d → ℤ) → Finset (Fin d → ℤ)} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {T : L2Op d}
    {Z₀ Z₁ G₁ : Finset (Fin d → ℤ)} {M_right N_right : L2Op d}
    {α₁ α₀ W_norm R B_U0 M_0 M_α₁ N_α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : α₀ < α₁) (hε : ‖ε‖ ≤ 1) (hW0 : 0 ≤ W_norm) (hR : 1 ≤ R)
    (hBU : 0 ≤ B_U0) (hM0_nn : 0 ≤ M_0) (hM1_nn : 0 ≤ M_α₁) (hN1_nn : 0 ≤ N_α₁)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {l : Fin d → ℤ} (hl : l ∈ G) (hlZ₀ : l ∈ Z₀)
    (hZ₀₁ : Z₀ ⊆ Z₁) (hZ₁U : Z₁ ⊆ U l) (hU_split : U l = Z₀ ∪ G₁)
    (hdiam : ∀ x ∈ U l, ∀ y ∈ U l, ‖x - y‖ ≤ 4 * R)
    (hdist₁ : ∀ m ∈ Z₁, ∀ n ∈ X \ U l, R / 4 ≤ ‖m - n‖)
    (hdist₀ : ∀ m ∈ Z₀, ∀ n ∈ U l \ Z₁, R / 8 ≤ ‖m - n‖)
    (hinvU : IsInvertibleOn (U l : Set (Fin d → ℤ)) T)
    (hg0 : sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal B_U0)
    (hM_blk : InBlockOp (U l : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) M_right)
    (hN_blk : InBlockOp (Z₀ : Set (Fin d → ℤ)) (G₁ : Set (Fin d → ℤ)) N_right)
    (hMN : restrictSub T (U l : Set (Fin d → ℤ)) ∘L M_right =
      restrictOp (G₁ : Set (Fin d → ℤ)) + N_right)
    (hM0 : sobolevNorm 0 M_right ≤ ENNReal.ofReal M_0)
    (hMα₁ : sobolevNorm α₁ M_right ≤ ENNReal.ofReal M_α₁)
    (hNα₁ : sobolevNorm α₁ N_right ≤ ENNReal.ofReal N_α₁) :
    sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l) ≤
      ENNReal.ofReal (threeZoneRowConst α₁ α₀ * W_norm * R ^ (-α₁ + α₀) *
        (B_U0 * (1 + N_α₁) + M_0 + M_α₁)) ∧
    sobolevNorm α₀ (rowRestrict (gluingLOp G U T) l) ≤
      ENNReal.ofReal ((1 + 4 * R) ^ α₀ * B_U0) := by
  set G_U := greenOp (U l : Set (Fin d → ℤ)) T
  set S_out : Set (Fin d → ℤ) := ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
  set S_ann : Set (Fin d → ℤ) := ((U l \ Z₁ : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
  have hε1 : (‖ε‖₊ : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr hε
  have hGU_van : ∀ m n, 4 * R < ‖m - n‖ → opEntry G_U m n = 0 := fun m n hmn ↦ by
    by_cases hm : m ∈ U l
    · by_cases hn : n ∈ U l
      · exact absurd hmn (not_lt.mpr (hdiam m hm n hn))
      · exact inBlockOp_iff_opEntry.mp (greenOp_inBlockOp _ T) m n
          (Or.inr (Finset.mem_coe.mp.mt hn))
    · exact inBlockOp_iff_opEntry.mp (greenOp_inBlockOp _ T) m n (Or.inl (Finset.mem_coe.mp.mt hm))
  have hGU_α₀ : sobolevNorm α₀ G_U ≤ ENNReal.ofReal ((1 + 4 * R) ^ α₀ * B_U0) := by
    have hsm := sobolevNorm_le_of_vanish_gt (α' := 0) (α := α₀) hα₀.le (by positivity) hGU_van
    rw [sub_zero] at hsm
    exact hsm.trans ((mul_le_mul' le_rfl hg0).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  have hL_row : sobolevNorm α₀ (rowRestrict (gluingLOp G U T) l) ≤
      ENNReal.ofReal ((1 + 4 * R) ^ α₀ * B_U0) := by
    rw [rowRestrict_gluingLOp_eq G U hl T]
    exact (sobolevNorm_rowRestrict_le α₀ G_U l).trans hGU_α₀
  refine ⟨?_, hL_row⟩
  -- Decompose `patchPerturbOp X (U l) φ ε T` into 3 pieces `Q₁ + (Q₂_M - Q₂_N)`
  let W₁ : L2Op d := restrictOp (Z₁ : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L restrictOp S_out
  let W₂ : L2Op d := restrictOp S_ann ∘L hoppingOp φ ∘L restrictOp S_out
  let N_mid : L2Op d := N_right ∘L restrictOp S_ann
  let Q₁ : L2Op d := ε • (G_U ∘L W₁)
  let Q₂_M : L2Op d := ε • (M_right ∘L W₂)
  let Q₂_N : L2Op d := ε • (G_U ∘L (N_mid ∘L W₂))
  have hRU_split : restrictOp (U l : Set (Fin d → ℤ)) =
      restrictOp (Z₁ : Set (Fin d → ℤ)) + restrictOp S_ann := by
    dsimp only [S_ann]
    rw [Finset.coe_sdiff, ← restrictOp_union_of_disjoint disjoint_sdiff_self_right,
      Set.union_sdiff_cancel (Finset.coe_subset.mpr hZ₁U)]
  have hS_ann_sub_G₁ : S_ann ⊆ (G₁ : Set (Fin d → ℤ)) := by
    intro x hx
    obtain ⟨hxU, hxZ₁⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
    rw [hU_split, Finset.mem_union] at hxU
    exact Finset.mem_coe.mpr (hxU.resolve_left fun h ↦ hxZ₁ (hZ₀₁ h))
  have hG₁_ann : restrictOp (G₁ : Set (Fin d → ℤ)) ∘L restrictOp S_ann = restrictOp S_ann :=
    restrictOp_comp_of_subset_right hS_ann_sub_G₁
  have hcollar : G_U ∘L restrictOp (G₁ : Set (Fin d → ℤ)) = M_right - G_U ∘L N_right :=
    greenOp_comp_restrictOp_collar_eq hinvU hM_blk hMN
  have hQ_eq : patchPerturbOp X (U l) φ ε T = Q₁ + (Q₂_M - Q₂_N) := by
    rw [patchPerturbOp_def]
    have h1 : G_U ∘L restrictOp (U l : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L restrictOp S_out =
        G_U ∘L W₁ + (M_right ∘L W₂ - G_U ∘L (N_mid ∘L W₂)) := by
      have hW_split : restrictOp (U l : Set (Fin d → ℤ)) ∘L (hoppingOp φ ∘L restrictOp S_out) =
          W₁ + W₂ := by
        rw [hRU_split, ContinuousLinearMap.add_comp]
      have hN_assoc : N_right ∘L W₂ = N_mid ∘L W₂ := by
        dsimp only [N_mid, W₂]
        rw [ContinuousLinearMap.comp_assoc N_right, ← ContinuousLinearMap.comp_assoc
          (restrictOp S_ann) (restrictOp S_ann), restrictOp_comp_self]
      rw [hW_split, ContinuousLinearMap.comp_add]
      congr 1
      calc G_U ∘L W₂ = (G_U ∘L restrictOp (G₁ : Set (Fin d → ℤ))) ∘L W₂ := by
            dsimp only [W₂]
            rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc
              (restrictOp (G₁ : Set (Fin d → ℤ))), hG₁_ann]
        _ = M_right ∘L W₂ - G_U ∘L (N_mid ∘L W₂) := by
            rw [hcollar, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hN_assoc]
    rw [h1, smul_add, smul_sub]
  -- Bounds on `W₁` (vanishing for `‖m - n‖ < R / 4`) and `W₂`
  have hW₁_van : ∀ m n, ‖m - n‖ < R / 4 → opEntry W₁ m n = 0 := fun m n hlt ↦ by
    dsimp only [W₁]; rw [opEntry_restrictOp_comp]
    by_cases hm : m ∈ (Z₁ : Set (Fin d → ℤ))
    · rw [Set.indicator_of_mem hm, opEntry_comp_restrictOp]
      by_cases hn : n ∈ S_out
      · exact absurd hlt (not_lt.mpr (hdist₁ m (Finset.mem_coe.mp hm) n (Finset.mem_coe.mp hn)))
      · simp [hn]
    · simp [hm]
  have hW₁_top : sobolevNorm (α₁ + α₀) W₁ ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_sub_block_le (α₁ + α₀) (hoppingOp φ) _ _).trans hW
  have hW₁_0 : sobolevNorm 0 W₁ ≤ ENNReal.ofReal ((1 + R / 4) ^ (-(α₁ + α₀)) * W_norm) := by
    have hsm := sobolevNorm_le_of_vanish_lt (α' := 0) (α := α₁ + α₀) (by linarith)
      (by positivity) hW₁_van
    rw [sub_zero] at hsm
    exact hsm.trans ((mul_le_mul' le_rfl hW₁_top).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm)
  have hW₁_α₀ : sobolevNorm α₀ W₁ ≤ ENNReal.ofReal ((1 + R / 4) ^ (-α₁) * W_norm) := by
    have hsm := sobolevNorm_le_of_vanish_lt (α' := α₀) (α := α₁ + α₀) (by linarith)
      (by positivity) hW₁_van
    rw [add_sub_cancel_right] at hsm
    exact hsm.trans ((mul_le_mul' le_rfl hW₁_top).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm)
  have hW₂_le (β : ℝ) (hβ : β ≤ α₁ + α₀) : sobolevNorm β W₂ ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_sub_block_le β (hoppingOp φ) _ _).trans ((sobolevNorm_mono hβ _).trans hW)
  set Ct := tameConst 2 (α₁ + α₀)
  have hCt_pos := tameConst_pos (n := 2) (by omega) (α₁ + α₀)
  have hCt1 : 1 ≤ Ct := one_le_tameConst (by omega) (α₁ + α₀)
  have ht_α₀ : tameConst 2 α₀ ≤ Ct := tameConst_mono_right 2 (by omega) (by linarith)
  have ht_α₁ : tameConst 2 α₁ ≤ Ct := tameConst_mono_right 2 (by omega) (by linarith)
  set C40 := (40 : ℝ) ^ max 0 (α₁ + α₀)
  have hC40 (b e : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 40) (he0 : 0 ≤ e) (he : e ≤ α₁ + α₀) :
      b ^ e ≤ C40 :=
    (Real.rpow_le_rpow hb0 hb he0).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (he.trans (le_max_right 0 _)))
  have hC40_mul (b e₁ e₂ : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 8) (he₁0 : 0 ≤ e₁)
      (he₁ : e₁ ≤ α₁ + α₀) (he₂ : e₂ ≤ α₁ + α₀) : b ^ e₁ * (5 : ℝ) ^ e₂ ≤ C40 := by
    have h1 : b ^ e₁ ≤ (8 : ℝ) ^ (α₁ + α₀) :=
      (Real.rpow_le_rpow hb0 hb he₁0).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) he₁)
    have h2 : (5 : ℝ) ^ e₂ ≤ (5 : ℝ) ^ (α₁ + α₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he₂
    calc b ^ e₁ * (5 : ℝ) ^ e₂ ≤ (8 : ℝ) ^ (α₁ + α₀) * (5 : ℝ) ^ (α₁ + α₀) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (40 : ℝ) ^ (α₁ + α₀) := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      _ ≤ C40 := hC40 40 (α₁ + α₀) (by norm_num) le_rfl (by linarith) le_rfl
  have h1_4R : (1 + 4 * R) ^ α₀ ≤ (5 : ℝ) ^ α₀ * R ^ α₀ := by
    calc (1 + 4 * R) ^ α₀ ≤ (5 * R) ^ α₀ := Real.rpow_le_rpow (by positivity) (by linarith) hα₀.le
      _ = (5 : ℝ) ^ α₀ * R ^ α₀ := Real.mul_rpow (by norm_num) (by linarith)
  -- Piece 1: `sobolevNorm α₀ (rowRestrict Q₁ l)`
  have hQ₁_bound : sobolevNorm α₀ (rowRestrict Q₁ l) ≤
      ENNReal.ofReal (2 * Ct * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0) := by
    calc sobolevNorm α₀ (rowRestrict Q₁ l)
        ≤ sobolevNorm α₀ Q₁ := sobolevNorm_rowRestrict_le α₀ Q₁ l
      _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α₀ (G_U ∘L W₁) := sobolevNorm_smul α₀ ε _
      _ ≤ 1 * (ENNReal.ofReal (tameConst 2 α₀) *
            (sobolevNorm 0 W₁ * sobolevNorm α₀ G_U + sobolevNorm 0 G_U * sobolevNorm α₀ W₁)) :=
          mul_le_mul' hε1 (sobolevNorm_comp_le hα₀.le G_U W₁)
      _ ≤ ENNReal.ofReal Ct *
            (ENNReal.ofReal ((1 + R / 4) ^ (-(α₁ + α₀)) * W_norm) *
                ENNReal.ofReal ((1 + 4 * R) ^ α₀ * B_U0) +
              ENNReal.ofReal B_U0 * ENNReal.ofReal ((1 + R / 4) ^ (-α₁) * W_norm)) := by
          rw [one_mul]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht_α₀)
            (add_le_add (mul_le_mul' hW₁_0 hGU_α₀) (mul_le_mul' hg0 hW₁_α₀))
      _ ≤ ENNReal.ofReal (2 * Ct * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hBU,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hCt_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 := rpow_one_add_div_neg_le hR (by norm_num : (1 : ℝ) ≤ 4)
            (by linarith : 0 ≤ α₁ + α₀)
          have hr2 := rpow_one_add_div_neg_le hR (by norm_num : (1 : ℝ) ≤ 4) (by linarith : 0 ≤ α₁)
          have hpow1 : (1 + R / 4) ^ (-(α₁ + α₀)) * (1 + 4 * R) ^ α₀ ≤ C40 * R ^ (-α₁ + α₀) := by
            calc (1 + R / 4) ^ (-(α₁ + α₀)) * (1 + 4 * R) ^ α₀
                ≤ ((4 : ℝ) ^ (α₁ + α₀) * R ^ (-(α₁ + α₀))) * ((5 : ℝ) ^ α₀ * R ^ α₀) :=
                  mul_le_mul hr1 h1_4R (by positivity) (by positivity)
              _ = ((4 : ℝ) ^ (α₁ + α₀) * (5 : ℝ) ^ α₀) * (R ^ (-(α₁ + α₀)) * R ^ α₀) := by ring
              _ ≤ C40 * R ^ (-α₁ + α₀) := by
                  rw [← Real.rpow_add (by linarith : 0 < R), show -(α₁ + α₀) + α₀ = -α₁ by ring]
                  exact mul_le_mul (hC40_mul 4 (α₁ + α₀) α₀ (by norm_num) (by norm_num)
                    (by linarith) le_rfl (by linarith))
                    (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
                    (by positivity) (by positivity)
          have hpow2 : (1 + R / 4) ^ (-α₁) ≤ C40 * R ^ (-α₁ + α₀) :=
            hr2.trans <| mul_le_mul
              (hC40 4 α₁ (by norm_num) (by norm_num) (by linarith) (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity) (by positivity)
          have hWB : 0 ≤ Ct * W_norm * B_U0 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hpow1 hWB, mul_le_mul_of_nonneg_left hpow2 hWB]
  -- Piece 2: `sobolevNorm α₀ (rowRestrict Q₂_M l)`
  have hQ₂M_bound : sobolevNorm α₀ (rowRestrict Q₂_M l) ≤
      ENNReal.ofReal (Ct * C40 * W_norm * R ^ (-α₁ + α₀) * (M_0 + M_α₁)) := by
    have hQ₂M_van : ∀ m n, ‖m - n‖ < R / 4 → opEntry (rowRestrict Q₂_M l) m n = 0 := by
      intro m n hlt; rw [opEntry_rowRestrict]
      by_cases hml : m = l
      · subst hml; simp only [↓reduceIte]; dsimp only [Q₂_M, W₂]
        rw [opEntry_smul, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
          opEntry_comp_restrictOp]
        by_cases hn : n ∈ S_out
        · exact absurd hlt (not_lt.mpr (hdist₁ m (hZ₀₁ hlZ₀) n (Finset.mem_coe.mp hn)))
        · simp [hn]
      · simp [hml]
    have hQ₂M_α₁ : sobolevNorm α₁ Q₂_M ≤ ENNReal.ofReal (Ct * W_norm * (M_0 + M_α₁)) := by
      calc sobolevNorm α₁ Q₂_M = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α₁ (M_right ∘L W₂) :=
            sobolevNorm_smul α₁ ε _
        _ ≤ 1 * (ENNReal.ofReal (tameConst 2 α₁) *
              (sobolevNorm 0 W₂ * sobolevNorm α₁ M_right +
                sobolevNorm 0 M_right * sobolevNorm α₁ W₂)) :=
            mul_le_mul' hε1 (sobolevNorm_comp_le (by linarith) M_right W₂)
        _ ≤ ENNReal.ofReal Ct * (ENNReal.ofReal W_norm * ENNReal.ofReal M_α₁ +
              ENNReal.ofReal M_0 * ENNReal.ofReal W_norm) := by
            rw [one_mul]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht_α₁)
              (add_le_add (mul_le_mul' (hW₂_le 0 (by linarith)) hMα₁)
                (mul_le_mul' hM0 (hW₂_le α₁ (by linarith))))
        _ = ENNReal.ofReal (Ct * W_norm * (M_0 + M_α₁)) := by
            rw [← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hM0_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul hCt_pos.le]; congr 1; ring
    have hsm := sobolevNorm_le_of_vanish_lt (α' := α₀) (α := α₁) hα₁.le (by positivity) hQ₂M_van
    calc sobolevNorm α₀ (rowRestrict Q₂_M l)
        ≤ ENNReal.ofReal ((1 + R / 4) ^ (-(α₁ - α₀))) * sobolevNorm α₁ Q₂_M :=
          hsm.trans (mul_le_mul' le_rfl (sobolevNorm_rowRestrict_le α₁ Q₂_M l))
      _ ≤ ENNReal.ofReal ((1 + R / 4) ^ (-(α₁ - α₀))) *
            ENNReal.ofReal (Ct * W_norm * (M_0 + M_α₁)) := mul_le_mul' le_rfl hQ₂M_α₁
      _ ≤ ENNReal.ofReal (Ct * C40 * W_norm * R ^ (-α₁ + α₀) * (M_0 + M_α₁)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
          have hr := rpow_one_add_div_neg_le hR (by norm_num : (1 : ℝ) ≤ 4)
            (by linarith : 0 ≤ α₁ - α₀)
          have hpow : (1 + R / 4) ^ (-(α₁ - α₀)) ≤ C40 * R ^ (-α₁ + α₀) := by
            rw [show -α₁ + α₀ = -(α₁ - α₀) by ring]
            exact hr.trans (mul_le_mul_of_nonneg_right
              (hC40 4 (α₁ - α₀) (by norm_num) (by norm_num) (by linarith) (by linarith))
              (by positivity))
          exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
  -- Piece 3: `sobolevNorm α₀ (rowRestrict Q₂_N l)` via smoothing on `N_mid ∈ M_{U \ Z₁}^{Z₀}`
  have hQ₂N_bound : sobolevNorm α₀ (rowRestrict Q₂_N l) ≤
      ENNReal.ofReal (3 * Ct ^ 2 * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0 * N_α₁) := by
    have hN_van : ∀ m n, ‖m - n‖ < R / 8 → opEntry N_mid m n = 0 := fun m n hlt ↦ by
      dsimp only [N_mid]; rw [opEntry_comp_restrictOp]
      by_cases hn : n ∈ S_ann
      · rw [Set.indicator_of_mem hn]
        by_cases hm : m ∈ Z₀
        · exact absurd hlt (not_lt.mpr (hdist₀ m hm n (Finset.mem_coe.mp hn)))
        · exact inBlockOp_iff_opEntry.mp hN_blk m n (Or.inl (Finset.mem_coe.mp.mt hm))
      · simp [hn]
    have hN_mid_top : sobolevNorm α₁ N_mid ≤ ENNReal.ofReal N_α₁ :=
      (sobolevNorm_sub_block_le α₁ N_right Set.univ S_ann).trans_eq'
        (by rw [restrictOp_univ, ContinuousLinearMap.id_comp]) |>.trans hNα₁
    have hN_0 : sobolevNorm 0 N_mid ≤ ENNReal.ofReal ((1 + R / 8) ^ (-α₁) * N_α₁) := by
      have hsm := sobolevNorm_le_of_vanish_lt (α' := 0) (α := α₁) (by linarith)
        (by positivity) hN_van
      rw [sub_zero] at hsm
      exact hsm.trans ((mul_le_mul' le_rfl hN_mid_top).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm)
    have hN_α₀ : sobolevNorm α₀ N_mid ≤ ENNReal.ofReal ((1 + R / 8) ^ (-(α₁ - α₀)) * N_α₁) :=
      (sobolevNorm_le_of_vanish_lt (α' := α₀) (α := α₁) hα₁.le (by positivity) hN_van).trans
        ((mul_le_mul' le_rfl hN_mid_top).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
    have hNW_0 : sobolevNorm 0 (N_mid ∘L W₂) ≤
        ENNReal.ofReal ((1 + R / 8) ^ (-α₁) * N_α₁ * W_norm) :=
      (sobolevNorm_zero_comp_le N_mid W₂).trans <|
        (mul_le_mul' hN_0 (hW₂_le 0 (by linarith))).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm
    have hNW_α₀ : sobolevNorm α₀ (N_mid ∘L W₂) ≤ ENNReal.ofReal
        (Ct * W_norm * ((1 + R / 8) ^ (-(α₁ - α₀)) + (1 + R / 8) ^ (-α₁)) * N_α₁) := by
      calc sobolevNorm α₀ (N_mid ∘L W₂)
          ≤ ENNReal.ofReal (tameConst 2 α₀) * (sobolevNorm 0 W₂ * sobolevNorm α₀ N_mid +
              sobolevNorm 0 N_mid * sobolevNorm α₀ W₂) := sobolevNorm_comp_le hα₀.le N_mid W₂
        _ ≤ ENNReal.ofReal Ct *
              (ENNReal.ofReal W_norm * ENNReal.ofReal ((1 + R / 8) ^ (-(α₁ - α₀)) * N_α₁) +
                ENNReal.ofReal ((1 + R / 8) ^ (-α₁) * N_α₁) * ENNReal.ofReal W_norm) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal ht_α₀)
              (add_le_add (mul_le_mul' (hW₂_le 0 (by linarith)) hN_α₀)
                (mul_le_mul' hN_0 (hW₂_le α₀ (by linarith))))
        _ = ENNReal.ofReal
              (Ct * W_norm * ((1 + R / 8) ^ (-(α₁ - α₀)) + (1 + R / 8) ^ (-α₁)) * N_α₁) := by
            rw [← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul hCt_pos.le]; congr 1; ring
    calc sobolevNorm α₀ (rowRestrict Q₂_N l)
        ≤ sobolevNorm α₀ Q₂_N := sobolevNorm_rowRestrict_le α₀ Q₂_N l
      _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm α₀ (G_U ∘L (N_mid ∘L W₂)) := sobolevNorm_smul α₀ ε _
      _ ≤ 1 * (ENNReal.ofReal (tameConst 2 α₀) *
            (sobolevNorm 0 (N_mid ∘L W₂) * sobolevNorm α₀ G_U +
              sobolevNorm 0 G_U * sobolevNorm α₀ (N_mid ∘L W₂))) :=
          mul_le_mul' hε1 (sobolevNorm_comp_le hα₀.le G_U _)
      _ ≤ ENNReal.ofReal Ct *
            (ENNReal.ofReal ((1 + R / 8) ^ (-α₁) * N_α₁ * W_norm) *
                ENNReal.ofReal ((1 + 4 * R) ^ α₀ * B_U0) +
              ENNReal.ofReal B_U0 * ENNReal.ofReal
                (Ct * W_norm * ((1 + R / 8) ^ (-(α₁ - α₀)) + (1 + R / 8) ^ (-α₁)) * N_α₁)) := by
          rw [one_mul]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal ht_α₀)
            (add_le_add (mul_le_mul' hNW_0 hGU_α₀) (mul_le_mul' hg0 hNW_α₀))
      _ ≤ ENNReal.ofReal (3 * Ct ^ 2 * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0 * N_α₁) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hBU,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCt_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 := rpow_one_add_div_neg_le hR (by norm_num : (1 : ℝ) ≤ 8) (by linarith : 0 ≤ α₁)
          have hr2 := rpow_one_add_div_neg_le hR (by norm_num : (1 : ℝ) ≤ 8)
            (by linarith : 0 ≤ α₁ - α₀)
          have hp1 : (1 + R / 8) ^ (-α₁) * (1 + 4 * R) ^ α₀ ≤ C40 * R ^ (-α₁ + α₀) := by
            calc (1 + R / 8) ^ (-α₁) * (1 + 4 * R) ^ α₀
                ≤ ((8 : ℝ) ^ α₁ * R ^ (-α₁)) * ((5 : ℝ) ^ α₀ * R ^ α₀) :=
                  mul_le_mul hr1 h1_4R (by positivity) (by positivity)
              _ = ((8 : ℝ) ^ α₁ * (5 : ℝ) ^ α₀) * (R ^ (-α₁) * R ^ α₀) := by ring
              _ ≤ C40 * R ^ (-α₁ + α₀) := by
                  rw [← Real.rpow_add (by linarith : 0 < R)]
                  exact mul_le_mul_of_nonneg_right
                    (hC40_mul 8 α₁ α₀ (by norm_num) le_rfl (by linarith) (by linarith)
                      (by linarith)) (by positivity)
          have hp2 : (1 + R / 8) ^ (-(α₁ - α₀)) ≤ C40 * R ^ (-α₁ + α₀) := by
            rw [show -α₁ + α₀ = -(α₁ - α₀) by ring]
            exact hr2.trans <| mul_le_mul_of_nonneg_right
              (hC40 8 (α₁ - α₀) (by norm_num) (by norm_num) (by linarith) (by linarith))
              (by positivity)
          have hp3 : (1 + R / 8) ^ (-α₁) ≤ C40 * R ^ (-α₁ + α₀) :=
            hr1.trans <| mul_le_mul
              (hC40 8 α₁ (by norm_num) (by norm_num) (by linarith) (by linarith))
              (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity) (by positivity)
          have hfac2 : 0 ≤ Ct ^ 2 * W_norm * B_U0 * N_α₁ := by positivity
          have hCt_le_sq : Ct ≤ Ct ^ 2 := by nlinarith
          have hterm1 : Ct * ((1 + R / 8) ^ (-α₁) * N_α₁ * W_norm * ((1 + 4 * R) ^ α₀ * B_U0)) ≤
              Ct ^ 2 * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0 * N_α₁ := by
            calc Ct * ((1 + R / 8) ^ (-α₁) * N_α₁ * W_norm * ((1 + 4 * R) ^ α₀ * B_U0))
                = Ct * (W_norm * B_U0 * N_α₁) * ((1 + R / 8) ^ (-α₁) * (1 + 4 * R) ^ α₀) := by ring
              _ ≤ Ct ^ 2 * (W_norm * B_U0 * N_α₁) * (C40 * R ^ (-α₁ + α₀)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hCt_le_sq (by positivity)) hp1
                    (by positivity) (by positivity)
              _ = Ct ^ 2 * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0 * N_α₁ := by ring
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp2 hp3) hfac2]
  -- Combine `Q₁ + (Q₂_M - Q₂_N)` on row `l`
  have hrow_split : rowRestrict (gluingKOp G X U φ ε T) l =
      rowRestrict Q₁ l + (rowRestrict Q₂_M l - rowRestrict Q₂_N l) := by
    rw [rowRestrict_gluingKOp_eq G X U φ ε T hl, hQ_eq, rowRestrict_def, rowRestrict_def,
      rowRestrict_def, rowRestrict_def, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub]
  rw [hrow_split]
  calc sobolevNorm α₀ (rowRestrict Q₁ l + (rowRestrict Q₂_M l - rowRestrict Q₂_N l))
      ≤ sobolevNorm α₀ (rowRestrict Q₁ l) +
          (sobolevNorm α₀ (rowRestrict Q₂_M l) + sobolevNorm α₀ (rowRestrict Q₂_N l)) := by
        refine (sobolevNorm_add_le α₀ _ _).trans (add_le_add le_rfl ?_); rw [sub_eq_add_neg]
        exact (sobolevNorm_add_le α₀ _ _).trans_eq (by rw [sobolevNorm_neg])
    _ ≤ ENNReal.ofReal (2 * Ct * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0) +
          (ENNReal.ofReal (Ct * C40 * W_norm * R ^ (-α₁ + α₀) * (M_0 + M_α₁)) +
            ENNReal.ofReal (3 * Ct ^ 2 * C40 * W_norm * R ^ (-α₁ + α₀) * B_U0 * N_α₁)) :=
        add_le_add hQ₁_bound (add_le_add hQ₂M_bound hQ₂N_bound)
    _ ≤ ENNReal.ofReal (threeZoneRowConst α₁ α₀ * W_norm * R ^ (-α₁ + α₀) *
          (B_U0 * (1 + N_α₁) + M_0 + M_α₁)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_; rw [threeZoneRowConst_def]
        have hCt_le_sq : Ct ≤ Ct ^ 2 := by nlinarith
        have hbase : 0 ≤ C40 * W_norm * R ^ (-α₁ + α₀) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hCt_le_sq (mul_nonneg hbase hBU),
          mul_le_mul_of_nonneg_right hCt_le_sq (mul_nonneg hbase (add_nonneg hM0_nn hM1_nn)),
          mul_nonneg (sq_nonneg Ct) (mul_nonneg hbase hBU),
          mul_nonneg (sq_nonneg Ct) (mul_nonneg hbase (add_nonneg hM0_nn hM1_nn))]

/-! ### 2. Scale Selection and Parameter Inequalities -/

/-- Scale selection: for `0 < η < δ_1 ^ (17 / (135 * μ))` under `δ_0 < γ` and `0 < μ`, there exists
`s : ℕ` with `δ_{s+2} ^ (17 / (135 * μ)) ≤ η < δ_{s+1} ^ (17 / (135 * μ))`. -/
theorem exists_ids_scale_of_lt {γ ε₀ μ η : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (hμ : 0 < μ)
    (hη_pos : 0 < η) (hη_lt : η < (deltaSeq γ ε₀ 1) ^ ((17 : ℝ) / (135 * μ))) :
    ∃ s : ℕ, (deltaSeq γ ε₀ (s + 2)) ^ ((17 : ℝ) / (135 * μ)) ≤ η ∧
      η < (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / (135 * μ)) := by
  classical
  let f : ℕ → ℝ := fun s ↦ (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / (135 * μ))
  have hexp_pos : 0 < (17 : ℝ) / (135 * μ) := by positivity
  have htend : Tendsto f atTop (𝓝 0) := by
    have h1 := (deltaSeq_tendsto_zero hγ hε₀ h0).comp (tendsto_add_atTop_nat 1)
    simpa [f, Real.zero_rpow hexp_pos.ne'] using h1.rpow_const (Or.inr hexp_pos.le)
  obtain ⟨S, hS⟩ := (htend.eventually (gt_mem_nhds hη_pos)).exists
  have hex : ∃ n : ℕ, f n ≤ η := ⟨S, hS.le⟩
  let n := Nat.find hex
  have hn_le : f n ≤ η := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hn0; rw [Nat.not_lt, Nat.le_zero] at hn0
    exact not_lt_of_ge (hn0 ▸ hn_le : f 0 ≤ η) hη_lt
  exact ⟨n - 1, by simpa only [f, show n - 1 + 2 = n + 1 by omega] using hn_le,
    not_le.mp (Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one))⟩

private lemma deltaSeq_eq_gamma_mul_succ_rpow {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    deltaSeq γ ε₀ s = γ ^ ((29 : ℝ) / 30) * (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 30) := by
  have hds := deltaSeq_pos hγ hε₀ s
  rw [deltaSeq_succ, Real.mul_rpow hγ.le (pow_nonneg (div_pos hds hγ).le 30),
    ← Real.rpow_natCast _ 30, ← Real.rpow_mul (div_pos hds hγ).le,
    show ((30 : ℕ) : ℝ) * ((1 : ℝ) / 30) = 1 by norm_num, Real.rpow_one,
    ← mul_assoc, ← Real.rpow_add hγ, show (29 : ℝ) / 30 + 1 / 30 = 1 by norm_num,
    Real.rpow_one, mul_div_cancel₀ _ hγ.ne']

private lemma rpow_le_rpow_of_le_one {x y z : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hyz : y ≤ z) :
    x ^ z ≤ x ^ y := by
  have h := Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hx0).mpr hx1) hyz
  rwa [Real.inv_rpow hx0.le, Real.inv_rpow hx0.le,
    inv_le_inv₀ (Real.rpow_pos_of_pos hx0 y) (Real.rpow_pos_of_pos hx0 z)] at h

private lemma rpow_anti_of_nonpos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  rw [show r = -(-r) by ring, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hr))

private lemma exists_deltaSeq_succ_lt_one {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ, deltaSeq γ ε₀ (s + 1) < 1 := by
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := 1) hτ hγ zero_lt_one le_rfl
    (by norm_num : (0 : ℝ) / (900 * τ) + (0 : ℝ) / (30 * τ) - 0 - 30 * 1 < 0)
  exact ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ by simpa using (h ε₀ hε₀ hle).2 s⟩

/-- Uniform outer-block row-perturbation bound across all scales `s : ℕ`, all
`μ ∈ [3400 * τ / (2 * α₁ + 3097 * τ), 1 / 2)`, and all `η ≥ δ_{s+2} ^ (17 / (135 * μ))`, bounding
both the `η`-independent right-collar sum and the `η ^ (μ - 1)`-weighted 3-zone row terms by
`1 / 8` (so their sum is at most `1 / 4`). -/
theorem ids_case3_row_bound {τ γ α₀ α₁ C : ℝ} (hτ : 0 < τ) (hα₀0 : 0 < α₀) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
          (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) ≤ 1 / 8 ∧
      ∀ μ η : ℝ, 3400 * τ / (2 * α₁ + 3097 * τ) ≤ μ → μ < 1 / 2 →
        (deltaSeq γ ε₀ (s + 2)) ^ ((17 : ℝ) / (135 * μ)) ≤ η →
        C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
            ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
            (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) * η ^ (μ - 1) ≤ 1 / 8 ∧
        C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
            ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
            (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
            (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) ≤ 1 / 8 := by
  let e_min : ℝ := -(2 * α₁ - 303 * τ) / (27000 * τ)
  let Mγ : ℝ := max 1 (γ ^ (-(2929 : ℝ) / 450))
  have hexp : (5 * (α₁ + 3 * α₀)) / (27000 * τ) + (3 * (-α₁ + α₀)) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (-(1 : ℝ) / 3) - 30 * e_min < 0 := by
    rw [show (5 * (α₁ + 3 * α₀)) / (27000 * τ) + (3 * (-α₁ + α₀)) / (900 * τ) +
        (0 : ℝ) / (30 * τ) - (-(1 : ℝ) / 3) - 30 * e_min =
        (-5 * α₁ + 21 * α₀ - 18 * τ) / (5400 * τ) by dsimp only [e_min]; field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε₁, hε₁, hd1⟩ := exists_deltaSeq_succ_lt_one hτ hγ
  obtain ⟨ε₂, hε₂, hmain⟩ := exists_delta_scale_ineq_succ (C := 8 * C * Mγ)
    hτ hγ (by dsimp only [Mγ]; positivity) (by linarith) hexp
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := hmain ε₀ hε₀ (hle.trans (min_le_right _ _))
  have hs := hall s; rw [Real.rpow_zero, mul_one] at hs
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1); have hds2 := deltaSeq_pos hγ hε₀ (s + 2)
  have hds1_lt1 : deltaSeq γ ε₀ (s + 1) < 1 := hd1 ε₀ hε₀ (hle.trans (min_le_left _ _)) s
  have hds2_lt1 : deltaSeq γ ε₀ (s + 2) < 1 := hd1 ε₀ hε₀ (hle.trans (min_le_left _ _)) (s + 1)
  have hNs_pos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 s
  have hNs1_pos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hN_rew : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) =
      (scaleN τ γ ε₀ s : ℝ) ^ (5 * (α₁ + 3 * α₀)) *
        (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (3 * (-α₁ + α₀)) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hNs_pos.le, ← Real.rpow_mul hNs1_pos.le]; norm_cast
  have hds_conv : (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) =
      γ ^ (-(2929 : ℝ) / 450) * (deltaSeq γ ε₀ (s + 1)) ^ (-(101 : ℝ) / 450) := by
    rw [deltaSeq_eq_gamma_mul_succ_rpow hγ hε₀ s, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hγ.le, ← Real.rpow_mul hds1.le]; norm_num
  have hbase_le : C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) * Mγ *
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) * (deltaSeq γ ε₀ (s + 2)) ^ e_min ≤ 1 / 8 := by
    rw [mul_assoc C, hN_rew]; linarith
  have hMγ_pos : 0 < Mγ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hN_nn : 0 ≤ C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) := by positivity
  have h1_le_emin : 1 ≤ (deltaSeq γ ε₀ (s + 2)) ^ e_min := by
    simpa using rpow_le_rpow_of_le_one hds2 hds2_lt1.le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ⟨?_, fun μ η hμ_lo hμ_hi hη_ge ↦ ?_⟩
  · have hδ_le : (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) ≤
        Mγ * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) * (deltaSeq γ ε₀ (s + 2)) ^ e_min := by
      rw [hds_conv]
      exact (mul_le_mul (le_max_right _ _) (rpow_le_rpow_of_le_one hds1 hds1_lt1.le (by norm_num))
        (by positivity) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) h1_le_emin)
    exact (mul_le_mul_of_nonneg_left hδ_le hN_nn).trans (by simpa only [mul_assoc] using hbase_le)
  · have hden_pos : 0 < 2 * α₁ + 3097 * τ := by linarith
    have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos (by positivity) hden_pos) hμ_lo
    have hμ_mul : 3400 * τ ≤ μ * (2 * α₁ + 3097 * τ) := (div_le_iff₀ hden_pos).mp hμ_lo
    have hη_pos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hds2 _) hη_ge
    have he_le : e_min ≤ (17 : ℝ) / (135 * μ) * (μ - 1) := by
      dsimp only [e_min]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show 17 * (μ - 1) * (27000 * τ) - -(2 * α₁ - 303 * τ) * (135 * μ) =
        135 * (μ * (2 * α₁ + 3097 * τ) - 3400 * τ) by ring]
    have hη_pow : η ^ (μ - 1) ≤ (deltaSeq γ ε₀ (s + 2)) ^ e_min :=
      ((rpow_anti_of_nonpos (Real.rpow_pos_of_pos hds2 _) hη_ge (by linarith)).trans_eq
        (Real.rpow_mul hds2.le _ _).symm).trans (rpow_le_rpow_of_le_one hds2 hds2_lt1.le he_le)
    have h1 : C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) * η ^ (μ - 1) ≤ 1 / 8 :=
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN_nn (le_max_left 1 _))
        (by positivity)) hη_pow (Real.rpow_pos_of_pos hη_pos _).le (by positivity)).trans hbase_le
    refine ⟨h1, ?_⟩
    have hδ_prod : (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) ≤
        Mγ * (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 3) := by
      rw [hds_conv, mul_assoc, ← Real.rpow_add hds1,
        show -(101 : ℝ) / 450 + -(1 : ℝ) / 15 = -131 / 450 by norm_num]
      exact mul_le_mul (le_max_right _ _)
        (rpow_le_rpow_of_le_one hds1 hds1_lt1.le (by norm_num)) (by positivity) (by positivity)
    exact (by ring : C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) =
      (C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (α₁ + 3 * α₀) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
        ((deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15))) * η ^ (μ - 1)).trans_le <|
      (mul_le_mul (mul_le_mul_of_nonneg_left hδ_prod hN_nn) hη_pow
        (Real.rpow_pos_of_pos hη_pos _).le (by positivity)).trans
        (by simpa only [mul_assoc] using hbase_le)

/-- Uniform `0`-Sobolev Green's function upper bound `< (1 / 2) * η⁻¹` whenever
`0 < η < δ_{s+1} ^ (17 / (135 * μ))` (`0 < μ`, `α₀ < τ`). -/
theorem ids_green_zero_lt_half_inv_eta {τ γ α₀ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ, ∀ μ η : ℝ,
      0 < μ → 0 < η → η < (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / (135 * μ)) →
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) * η ^ (μ - 1) <
        (1 / 2) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) * η ^ (μ - 1) ∧
      (1 / 2) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) * η ^ (μ - 1) < (1 / 2) * η⁻¹ := by
  have hexp : (0 : ℝ) / (900 * τ) + (5 * α₀) / (30 * τ) - 0 - 30 * ((1 : ℝ) / 180) < 0 := by
    rw [show (0 : ℝ) / (900 * τ) + (5 * α₀) / (30 * τ) - 0 - 30 * ((1 : ℝ) / 180) =
      (α₀ - τ) / (6 * τ) by field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε₁, hε₁, hd1⟩ := exists_deltaSeq_succ_lt_one hτ hγ
  obtain ⟨ε₂, hε₂, h⟩ := exists_delta_scale_ineq (C := 2 * C) hτ hγ (by positivity) le_rfl hexp
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ hε₀ hle s μ η hμ hη hη_lt ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ (hle.trans (min_le_right _ _))
  have hs := hall s; rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hds1_lt1 : deltaSeq γ ε₀ (s + 1) < 1 := hd1 ε₀ hε₀ (hle.trans (min_le_left _ _)) s
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hNrew :
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ = (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (5 * α₀) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hNpos.le]; norm_cast
  have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 180) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) /
        (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) := by
    rw [← Real.rpow_sub hds1]; congr 1; norm_num
  rw [hsplit, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds1 _), ← hNrew] at hs
  refine ⟨mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hη _), ?_⟩
  have hη_mu : η ^ μ < (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / 135) :=
    (Real.rpow_lt_rpow hη.le hη_lt hμ).trans_eq <| by
      rw [← Real.rpow_mul hds1.le]; congr 1; field_simp [hμ.ne']
  have hprod_lt : (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) * η ^ μ < 1 :=
    (mul_lt_mul_of_pos_left hη_mu (Real.rpow_pos_of_pos hds1 _)).trans <| by
      rw [← Real.rpow_add hds1, show -(13 : ℝ) / 180 + 17 / 135 = 29 / 540 by norm_num]
      exact Real.rpow_lt_one hds1.le hds1_lt1 (by norm_num)
  calc (1 / 2) * (deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) * η ^ (μ - 1)
      = ((deltaSeq γ ε₀ (s + 1)) ^ (-(13 : ℝ) / 180) * η ^ μ) * ((1 / 2) * η⁻¹) := by
        rw [Real.rpow_sub_one hη.ne' μ, div_eq_mul_inv]; ring
    _ < 1 * ((1 / 2) * η⁻¹) := mul_lt_mul_of_pos_right hprod_lt (by positivity)
    _ = (1 / 2) * η⁻¹ := one_mul _

/-- Uniform resonant-block counting inequality `C * (N_{s+1}^3)^d * η ^ (1/2 - μ/2) ≤
(1 / 2) * η ^ (1/2 - μ)` (and likewise with `(N_{s+1}^5)^d`) whenever
`0 < η < δ_{s+1} ^ (17 / (135 * μ))` and `d < τ`. -/
theorem ids_eigenvalue_count_bound {d : ℕ} {τ γ C : ℝ} (hd : (d : ℝ) < τ)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ, ∀ μ η : ℝ,
      0 < μ → 0 < η → η < (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / (135 * μ)) →
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ d * η ^ ((1 : ℝ) / 2 - μ / 2) ≤
        (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) ∧
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * η ^ ((1 : ℝ) / 2 - μ / 2) ≤
        (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hd
  have hexp : (0 : ℝ) / (900 * τ) + (5 * (d : ℝ)) / (30 * τ) - 0 - 30 * ((17 : ℝ) / 270) < 0 := by
    rw [show (0 : ℝ) / (900 * τ) + (5 * (d : ℝ)) / (30 * τ) - 0 - 30 * ((17 : ℝ) / 270) =
      (3 * (d : ℝ) - 34 * τ) / (18 * τ) by field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := 2 * C) hτ hγ (by positivity) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s μ η hμ hη hη_lt ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s; rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hN1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hN5 : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d = (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (5 * (d : ℝ)) :=
    by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hη_half : η ^ (μ / 2) ≤ (deltaSeq γ ε₀ (s + 1)) ^ ((17 : ℝ) / 270) :=
    (Real.rpow_le_rpow hη.le hη_lt.le (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul hds1.le]; congr 1; field_simp [hμ.ne']; ring
  have h5_half : C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * η ^ (μ / 2) ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hη_half
      (show 0 ≤ 2 * C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (5 * (d : ℝ)) by positivity)
    rw [← hN5] at hs hmul; linarith
  have h5 : C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * η ^ ((1 : ℝ) / 2 - μ / 2) ≤
      (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) := by
    rw [show (1 : ℝ) / 2 - μ / 2 = μ / 2 + (1 / 2 - μ) by ring, Real.rpow_add hη, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5_half (by positivity)
  have h3_le_5 : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ d ≤ ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d := by
    rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ hN1 (by omega)
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_le_5 hC.le)
    (by positivity)).trans h5, h5⟩

end TransposeAndRightCollar

end Papers.arxiv_2408_01913
