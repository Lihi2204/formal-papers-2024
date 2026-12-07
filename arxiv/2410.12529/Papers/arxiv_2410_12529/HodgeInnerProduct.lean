module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.HilbertCochain
public import Papers.arxiv_2410_12529.HodgeStar

/-!
# Hodge Inner Product, Positive-Definiteness, and the Entanglement Codifferential

This module formalizes the second half of Section 3.2 of *Hodge Theory for Entanglement
Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms, re-exporting
`Papers.arxiv_2410_12529.HilbertCochain` and `Papers.arxiv_2410_12529.HodgeStar`:

1. **Hodge inner product $\langle \omega, \eta \rangle$ and sesquilinearity**:
   vanishing of $\Omega^k(\rho)$ for $k > n$ (`instSubsingletonEntanglementFormOfGt`),
   `entanglementInner ψ k ω η`, outer support-restriction invariance
   (`entanglementInner_eq_trace_restrictOp`), and first-slot linear / second-slot conjugate-linear
   sesquilinearity (`entanglementInner_smul_smul`).
2. **Schmidt-basis expansion, flat entanglement spectrum, and positive-definiteness**:
   `entanglementInner_eq_sum_schmidt`, `HasFlatSpectrumAtDegree`,
   `entanglementInner_of_hasFlatSpectrumAtDegree`, conjugate symmetry `star_entanglementInner`,
   `entanglementInner_self_eq_sum_normSq`, `entanglementInner_self_re_nonneg`, and strict
   positive-definiteness `entanglementInner_self_eq_zero_iff`.
3. **Finite-dimensional Hilbert space structure and codifferential $\delta$**:
   `EntanglementHilbertForm ψ k`, `entanglementCodiff ψ k`, nilpotency
   `entanglementCodiff_comp_entanglementCodiff`, constants `codiffConst n k`, the explicit
   Hodge-star formula `entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar`, and
   `CoclosedFormSubmodule`, `CoexactFormSubmodule`, and `HarmonicFormSubmodule`.

## Main declarations

- `Papers.arxiv-2410.12529.instSubsingletonEntanglementFormOfGt`,
  `Papers.arxiv-2410.12529.entanglementInner`,
  `Papers.arxiv-2410.12529.entanglementInner_eq_trace_restrictOp`,
  `Papers.arxiv-2410.12529.entanglementInner_smul_smul`
- `Papers.arxiv-2410.12529.supportProj_pureDensityMatrix_of_ne_zero`,
  `Papers.arxiv-2410.12529.entanglementInner_eq_inv_normSq_mul_sum_schmidt`,
  `Papers.arxiv-2410.12529.entanglementInner_eq_sum_schmidt`,
  `Papers.arxiv-2410.12529.HasFlatSpectrumAtDegree`,
  `Papers.arxiv-2410.12529.entanglementInner_of_hasFlatSpectrumAtDegree`
- `Papers.arxiv-2410.12529.star_entanglementInner`,
  `Papers.arxiv-2410.12529.entanglementInner_self_eq_sum_normSq`,
  `Papers.arxiv-2410.12529.entanglementInner_self_re_nonneg`,
  `Papers.arxiv-2410.12529.entanglementInner_self_eq_zero_iff`
- `Papers.arxiv-2410.12529.EntanglementHilbertForm`,
  `Papers.arxiv-2410.12529.entanglementHilbertFormEquiv`,
  `Papers.arxiv-2410.12529.entanglementCodiff`, `Papers.arxiv-2410.12529.codiffConst`,
  `Papers.arxiv-2410.12529.entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar_succ`,
  `Papers.arxiv-2410.12529.entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar`,
  `Papers.arxiv-2410.12529.CoclosedFormSubmodule`, `Papers.arxiv-2410.12529.CoexactFormSubmodule`,
  `Papers.arxiv-2410.12529.HarmonicFormSubmodule`

## Source correspondence

Corresponds to `pra_v2.tex` Section 3.2:
- Equations (84)–(85): `entanglementInner`,
  `entanglementInner_of_le`, `entanglementInner_eq_trace_restrictOp`, `entanglementInner_smul_smul`.
- Equations (86)–(89):
  `entanglementInner_eq_inv_normSq_mul_sum_schmidt`, `entanglementInner_eq_sum_schmidt`,
  `HasFlatSpectrumAtDegree`, `entanglementInner_of_hasFlatSpectrumAtDegree`.
- Equation (91) and Hilbert space structure:
  `entanglementInner_self_eq_sum_normSq`, `star_entanglementInner`,
  `entanglementInner_self_re_nonneg`, `entanglementInner_self_eq_zero_iff`,
  `EntanglementHilbertForm`.
- Equations (92)–(95):
  `entanglementCodiff`, `entanglementInner_entanglementDiff_right`, `eq_entanglementCodiff_iff`,
  `entanglementCodiff_comp_entanglementCodiff`, `codiffConst`, `codiffConst_eq_max_div_max`,
  `entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar_succ`,
  `entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar`, `CoclosedFormSubmodule`,
  `CoexactFormSubmodule`, `HarmonicFormSubmodule`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2410_12529

/-! ### 1. Hodge Inner Product `entanglementInner` and Sesquilinearity -/
section EntanglementInner
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- For $k > n$, there are no size-$k$ subsets of $\{0, \ldots, n - 1\}$. -/
theorem isEmpty_finset_card_of_gt {k : ℕ} (hk : n < k) :
    IsEmpty {I : Finset (Fin n) // I.card = k} :=
  ⟨fun ⟨I, hI⟩ ↦ absurd (hI ▸ (by simpa using I.card_le_univ : I.card ≤ n)) (by omega)⟩
/-- For $k > n$, the entanglement $k$-form space $\Omega^k(\rho)$ is trivial (`Subsingleton`). -/
theorem instSubsingletonEntanglementFormOfGt (ρ : FullOp α) {k : ℕ} (hk : n < k) :
    Subsingleton (EntanglementForm ρ k) :=
  ⟨fun _ _ ↦ EntanglementForm.ext fun I ↦ (isEmpty_finset_card_of_gt hk).false I |>.elim⟩
/-- For $\rho = 0$, every entanglement $k$-form vanishes (`Subsingleton`). -/
theorem subsingleton_entanglementForm_zero (k : ℕ) :
    Subsingleton (EntanglementForm (0 : FullOp α) k) := by
  refine ⟨fun ω η ↦ EntanglementForm.ext fun I ↦ ?_⟩
  have hρ0 : reducedDensity (0 : FullOp α) I.1 = 0 := by
    ext x y; simp [reducedDensity_def, partialTraceTo_apply]
  have hs0 : supportProj (reducedDensity (0 : FullOp α) I.1) = 0 := by
    rw [hρ0, ← Matrix.mul_one (supportProj (0 : SubsysOp α I.1))]
    exact (supportProj_mul_eq_zero_iff PosSemidef.zero 1).mpr (Matrix.zero_mul 1)
  have hω : ω.1 I = 0 := by rw [← ω.2 I, restrictOp_def, hs0, Matrix.zero_mul, Matrix.zero_mul]
  have hη : η.1 I = 0 := by rw [← η.2 I, restrictOp_def, hs0, Matrix.zero_mul, Matrix.zero_mul]
  rw [hω, hη]
/-- The Hodge inner product $\langle \omega, \eta \rangle =
\mathrm{Tr}((\omega \wedge \ast \eta)|_{\rho})$ on entanglement $k$-forms associated to a pure
state $\ket{\psi}$ (linear in the first argument and conjugate-linear in the second argument). -/
def entanglementInner (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) : ℂ :=
  if hk : k ≤ n then
    ((entanglementWedge (pureDensityMatrix ψ) k (n - k) ω (hodgeStar ψ k η)).1
      ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩).trace
  else 0
theorem entanglementInner_def (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η = if hk : k ≤ n then
      ((entanglementWedge (pureDensityMatrix ψ) k (n - k) ω (hodgeStar ψ k η)).1
        ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩).trace else 0 := by rfl
/-- Evaluation of `entanglementInner` in the non-trivial degree range $k \le n$. -/
theorem entanglementInner_of_le (ψ : FullState α) {k : ℕ} (hk : k ≤ n)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η =
      ((entanglementWedge (pureDensityMatrix ψ) k (n - k) ω (hodgeStar ψ k η)).1
        ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩).trace := by
  rw [entanglementInner_def, dite_eq_left_of_eq_true (eq_true hk)]
/-- Vanishing of `entanglementInner` for degrees $k > n$. -/
theorem entanglementInner_of_gt (ψ : FullState α) {k : ℕ} (hk : n < k)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) : entanglementInner ψ k ω η = 0 := by
  rw [entanglementInner_def, dite_eq_right_of_eq_false (eq_false (by omega : ¬ k ≤ n))]
/-- Equivalence with the explicitly support-restricted trace formula
$\mathrm{Tr}((\omega \wedge \ast \eta)|_\rho)$, reflecting that every component of
`entanglementWedge` is already restricted to the support of $\rho$. -/
theorem entanglementInner_eq_trace_restrictOp (ψ : FullState α) {k : ℕ} (hk : k ≤ n)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η =
      (restrictOp (reducedDensity (pureDensityMatrix ψ) Finset.univ)
        ((entanglementWedge (pureDensityMatrix ψ) k (n - k) ω (hodgeStar ψ k η)).1
          ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩)).trace := by
  have hmem := (entanglementWedge (pureDensityMatrix ψ) k (n - k) ω (hodgeStar ψ k η)).2
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩
  rw [entanglementInner_of_le ψ hk ω η]; dsimp only at hmem; rw [hmem]
@[simp] theorem entanglementInner_zero_left (ψ : FullState α) (k : ℕ)
    (η : EntanglementForm (pureDensityMatrix ψ) k) : entanglementInner ψ k 0 η = 0 := by
  rw [entanglementInner_def]; split_ifs with hk <;> simp
@[simp] theorem entanglementInner_zero_right (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) : entanglementInner ψ k ω 0 = 0 := by
  rw [entanglementInner_def]; split_ifs with hk <;> simp
/-- Additivity of `entanglementInner` in its first argument. -/
theorem entanglementInner_add_left (ψ : FullState α) (k : ℕ)
    (ω₁ ω₂ η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k (ω₁ + ω₂) η =
      entanglementInner ψ k ω₁ η + entanglementInner ψ k ω₂ η := by
  rw [entanglementInner_def, entanglementInner_def, entanglementInner_def]; split_ifs with hk
  · rw [entanglementWedge_add_left, Submodule.coe_add, Pi.add_apply, trace_add]
  · simp
/-- Additivity of `entanglementInner` in its second argument. -/
theorem entanglementInner_add_right (ψ : FullState α) (k : ℕ)
    (ω η₁ η₂ : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω (η₁ + η₂) =
      entanglementInner ψ k ω η₁ + entanglementInner ψ k ω η₂ := by
  rw [entanglementInner_def, entanglementInner_def, entanglementInner_def]; split_ifs with hk
  · rw [hodgeStar_add, entanglementWedge_add_right, Submodule.coe_add, Pi.add_apply, trace_add]
  · simp
/-- First-slot linearity: $\langle c \omega, \eta \rangle = c \langle \omega, \eta \rangle$. -/
theorem entanglementInner_smul_left (ψ : FullState α) (k : ℕ) (c : ℂ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k (c • ω) η = c * entanglementInner ψ k ω η := by
  rw [entanglementInner_def, entanglementInner_def]; split_ifs with hk
  · rw [entanglementWedge_smul_left, SetLike.val_smul, Pi.smul_apply, trace_smul, smul_eq_mul]
  · simp
/-- Second-slot conjugate-linearity:
$\langle \omega, c \eta \rangle = \overline{c} \langle \omega, \eta \rangle$. -/
theorem entanglementInner_smul_right (ψ : FullState α) (k : ℕ) (c : ℂ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω (c • η) = star c * entanglementInner ψ k ω η := by
  rw [entanglementInner_def, entanglementInner_def]; split_ifs with hk
  · rw [hodgeStar_smul, entanglementWedge_smul_right, SetLike.val_smul, Pi.smul_apply, trace_smul,
      smul_eq_mul]
  · simp
/-- Joint sesquilinearity:
$\langle z \omega, w \eta \rangle = z \overline{w} \langle \omega, \eta \rangle$. -/
theorem entanglementInner_smul_smul (ψ : FullState α) (k : ℕ) (z w : ℂ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k (z • ω) (w • η) = z * star w * entanglementInner ψ k ω η := by
  rw [entanglementInner_smul_left, entanglementInner_smul_right, mul_assoc]
/-- Negation in the first argument of `entanglementInner`. -/
theorem entanglementInner_neg_left (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k (-ω) η = -entanglementInner ψ k ω η := by
  rw [← neg_one_smul ℂ ω, entanglementInner_smul_left, neg_one_mul]
/-- Negation in the second argument of `entanglementInner`. -/
theorem entanglementInner_neg_right (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω (-η) = -entanglementInner ψ k ω η := by
  rw [← neg_one_smul ℂ η, entanglementInner_smul_right, star_neg, star_one, neg_one_mul]
/-- Subtraction in the first argument of `entanglementInner`. -/
theorem entanglementInner_sub_left (ψ : FullState α) (k : ℕ)
    (ω₁ ω₂ η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k (ω₁ - ω₂) η =
      entanglementInner ψ k ω₁ η - entanglementInner ψ k ω₂ η := by
  rw [sub_eq_add_neg, entanglementInner_add_left, entanglementInner_neg_left, ← sub_eq_add_neg]
/-- Subtraction in the second argument of `entanglementInner`. -/
theorem entanglementInner_sub_right (ψ : FullState α) (k : ℕ)
    (ω η₁ η₂ : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω (η₁ - η₂) =
      entanglementInner ψ k ω η₁ - entanglementInner ψ k ω η₂ := by
  rw [sub_eq_add_neg, entanglementInner_add_right, entanglementInner_neg_right, ← sub_eq_add_neg]
end EntanglementInner

/-! ### 2. Schmidt-Basis Formula, Flat Entanglement Spectrum, and Positive-Definiteness -/
section SchmidtExpansionAndPosDef
/-- For any nonzero vector $\psi : m \to \mathbb{C}$, the support projection of the rank-one
operator $\ket{\psi}\bra{\psi}$ is $(\sum_x \|\psi(x)\|^2)^{-1} \ket{\psi}\bra{\psi}$. -/
theorem supportProj_pureDensityMatrix_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {ψ : m → ℂ} (hψ : ψ ≠ 0) :
    supportProj (pureDensityMatrix ψ) =
      (((∑ x : m, ‖ψ x‖ ^ 2 : ℝ) : ℂ))⁻¹ • pureDensityMatrix ψ := by
  let c : ℂ := ((∑ x : m, ‖ψ x‖ ^ 2 : ℝ) : ℂ)
  have hsum_pos : 0 < ∑ x : m, ‖ψ x‖ ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hψ
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hx₀) 2)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖ψ x‖) (Finset.mem_univ x₀))
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsum_pos)
  have hsum_c : ∑ x : m, ψ x * star (ψ x) = c := by
    have hterm (x : m) : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum]; rfl
  let P : Matrix m m ℂ := c⁻¹ • pureDensityMatrix ψ
  have h1 : (1 - P) * pureDensityMatrix ψ = 0 := by
    dsimp only [P]; rw [sub_mul, Matrix.one_mul, smul_mul_assoc, pureDensityMatrix_mul_self, hsum_c,
      inv_smul_smul₀ hc0, sub_self]
  have h2 : (1 - P) * supportProj (pureDensityMatrix ψ) = 0 :=
    (mul_supportProj_eq_zero_iff (posSemidef_pureDensityMatrix ψ) (1 - P)).mpr h1
  rw [sub_mul, Matrix.one_mul, sub_eq_zero] at h2
  rw [h2]; dsimp only [P]
  rw [smul_mul_assoc, mul_supportProj_of_posSemidef (posSemidef_pureDensityMatrix ψ)]

variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

omit [∀ i, DecidableEq (α i)] in
private lemma reducedDensity_pureDensityMatrix_univ (ψ : FullState α) :
    reducedDensity (pureDensityMatrix ψ) Finset.univ =
      pureDensityMatrix (fun u : SubsysIdx α Finset.univ ↦ ψ (fullIdxEquivSubsysUniv.symm u)) := by
  classical
  let z₀ : SubsysIdx α (Finset.univ : Finset (Fin n))ᶜ :=
    fun i ↦ (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim
  ext u v; rw [reducedDensity_def, partialTraceTo_apply]
  rw [Finset.sum_eq_single z₀]
  · have hsplit (w : SubsysIdx α Finset.univ) :
        (subsysSplit Finset.univ).symm (w, z₀) = fullIdxEquivSubsysUniv.symm w := by
      ext j; rw [subsysSplit_symm_apply, dite_eq_left_of_eq_true (eq_true (Finset.mem_univ j))]; rfl
    rw [hsplit u, hsplit v]; rfl
  · intro z _ hz
    exact (hz (funext fun i ↦ (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim)).elim
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

private lemma trace_restrictOp_reducedDensity_univ_of_ne_zero {ψ : FullState α} (hψ : ψ ≠ 0)
    (X : SubsysOp α Finset.univ) :
    (restrictOp (reducedDensity (pureDensityMatrix ψ) Finset.univ) X).trace =
      (((∑ x : FullIdx α, ‖ψ x‖ ^ 2 : ℝ) : ℂ))⁻¹ *
        (pureDensityMatrix
          (fun u : SubsysIdx α Finset.univ ↦ ψ (fullIdxEquivSubsysUniv.symm u)) * X).trace := by
  let ψu : SubsysState α Finset.univ := fun u ↦ ψ (fullIdxEquivSubsysUniv.symm u)
  have hψu : ψu ≠ 0 := by
    intro h0; apply hψ; ext x; simpa [ψu] using congrFun h0 (fullIdxEquivSubsysUniv x)
  have hnorm : ∑ u : SubsysIdx α Finset.univ, ‖ψu u‖ ^ 2 = ∑ x : FullIdx α, ‖ψ x‖ ^ 2 :=
    Equiv.sum_comp fullIdxEquivSubsysUniv.symm fun x ↦ ‖ψ x‖ ^ 2
  rw [reducedDensity_pureDensityMatrix_univ, restrictOp_def, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, supportProj_mul_self, supportProj_pureDensityMatrix_of_ne_zero hψu,
    hnorm, smul_mul_assoc, trace_smul, smul_eq_mul]

private lemma conjTranspose_supportIsometry_mul_eq (ψ : FullState α) (I : Finset (Fin n))
    (A : SubsysOp α I) (a b : SchmidtIdx ψ I) :
    ((Matrix.supportIsometry (pureReducedPosSemidef ψ I))ᴴ * A *
        Matrix.supportIsometry (pureReducedPosSemidef ψ I)) a b =
      schmidtMatrixElem ψ I A a b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, schmidtMatrixElem_def, schmidtLeftVec_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma transpose_hodgeStarComp (ψ : FullState α) (I : Finset (Fin n)) (C : SubsysOp α I) :
    (hodgeStarComp ψ I C)ᵀ =
      (shuffleSign I Iᶜ : ℂ) •
        ((schmidtCutIsometry ψ I)ᴴ * Cᴴ * schmidtCutIsometry ψ I) := by
  ext z₂ z₁
  simp only [hodgeStarComp_def, transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    map_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

omit [∀ i, DecidableEq (α i)] in
private lemma trace_pureDensityMatrix_univ_mul_wedgeTensor_compl (ψ : FullState α)
    (I : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α Iᶜ) :
    (pureDensityMatrix (fun u : SubsysIdx α Finset.univ ↦ ψ (fullIdxEquivSubsysUniv.symm u)) *
        wedgeTensor I Iᶜ Finset.univ A B).trace =
      (shuffleSign I Iᶜ : ℂ) *
        ((stateCutMatrix ψ I)ᴴ * A * stateCutMatrix ψ I * Bᵀ).trace := by
  let e : SubsysIdx α I × SubsysIdx α Iᶜ ≃ SubsysIdx α Finset.univ :=
    (subsysSplit I).symm.trans fullIdxEquivSubsysUniv
  have hU : I ∪ Iᶜ = Finset.univ := Finset.union_compl I
  have hI : I ⊆ Finset.univ := Finset.subset_univ I
  have hIc : Iᶜ ⊆ Finset.univ := Finset.subset_univ Iᶜ
  have hrest_left (p : SubsysIdx α I × SubsysIdx α Iᶜ) : restrictSubsys hI (e p) = p.1 := by
    ext i; rw [restrictSubsys_apply]; change (subsysSplit I).symm p i.1 = p.1 i
    rw [subsysSplit_symm_apply, dite_eq_left_of_eq_true (eq_true i.2)]
  have hrest_right (p : SubsysIdx α I × SubsysIdx α Iᶜ) : restrictSubsys hIc (e p) = p.2 := by
    ext i; rw [restrictSubsys_apply]; change (subsysSplit I).symm p i.1 = p.2 i
    rw [subsysSplit_symm_apply, dite_eq_right_of_eq_false (eq_false (Finset.mem_compl.mp i.2))]
  rw [Matrix.trace]; simp only [diag_apply, Matrix.mul_apply, pureDensityMatrix_apply]
  rw [← Equiv.sum_comp e]
  conv_lhs => arg 2; ext p₁; rw [← Equiv.sum_comp e]
  simp_rw [wedgeTensor_apply_of_union_eq_of_disjoint hU disjoint_compl_right hI hIc A B,
    hrest_left, hrest_right]
  have he_ψ (p : SubsysIdx α I × SubsysIdx α Iᶜ) :
      ψ (fullIdxEquivSubsysUniv.symm (e p)) = stateCutMatrix ψ I p.1 p.2 := by
    rw [stateCutMatrix_apply]; rfl
  simp_rw [he_ψ, Fintype.sum_prod_type]
  rw [Matrix.trace]; simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc (∑ x₁ : SubsysIdx α I, ∑ z₁ : SubsysIdx α Iᶜ,
          ∑ x₂ : SubsysIdx α I, ∑ z₂ : SubsysIdx α Iᶜ,
            stateCutMatrix ψ I x₁ z₁ * star (stateCutMatrix ψ I x₂ z₂) *
              ((shuffleSign I Iᶜ : ℂ) * A x₂ x₁ * B z₂ z₁))
      = ∑ z₁ : SubsysIdx α Iᶜ, ∑ x₁ : SubsysIdx α I,
          ∑ z₂ : SubsysIdx α Iᶜ, ∑ x₂ : SubsysIdx α I,
            stateCutMatrix ψ I x₁ z₁ * star (stateCutMatrix ψ I x₂ z₂) *
              ((shuffleSign I Iᶜ : ℂ) * A x₂ x₁ * B z₂ z₁) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z₁ : SubsysIdx α Iᶜ, ∑ z₂ : SubsysIdx α Iᶜ,
          ∑ x₁ : SubsysIdx α I, ∑ x₂ : SubsysIdx α I,
            stateCutMatrix ψ I x₁ z₁ * star (stateCutMatrix ψ I x₂ z₂) *
              ((shuffleSign I Iᶜ : ℂ) * A x₂ x₁ * B z₂ z₁) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ z₂ : SubsysIdx α Iᶜ, ∑ z₁ : SubsysIdx α Iᶜ,
          ∑ x₁ : SubsysIdx α I, ∑ x₂ : SubsysIdx α I,
            (shuffleSign I Iᶜ : ℂ) *
              (star (stateCutMatrix ψ I x₂ z₂) * A x₂ x₁ * stateCutMatrix ψ I x₁ z₁ * B z₂ z₁) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_pureDensityMatrix_univ_mul_wedgeTensor_hodgeStarComp (ψ : FullState α)
    (I : Finset (Fin n)) (A C : SubsysOp α I) :
    (pureDensityMatrix (fun u : SubsysIdx α Finset.univ ↦ ψ (fullIdxEquivSubsysUniv.symm u)) *
        wedgeTensor I Iᶜ Finset.univ A (hodgeStarComp ψ I C)).trace =
      ∑ a : SchmidtIdx ψ I, ∑ b : SchmidtIdx ψ I,
        (schmidtCoeff ψ I a : ℂ) * (schmidtCoeff ψ I b : ℂ) *
          schmidtMatrixElem ψ I A a b * star (schmidtMatrixElem ψ I C a b) := by
  let hρI := pureReducedPosSemidef ψ I
  let S := supportSqrt hρI
  let W := Matrix.supportIsometry hρI
  let D : Matrix (SchmidtIdx ψ I) (SchmidtIdx ψ I) ℂ :=
    Matrix.diagonal (fun a ↦ (schmidtCoeff ψ I a : ℂ))
  let MA := Wᴴ * A * W; let MC := Wᴴ * C * W
  rw [trace_pureDensityMatrix_univ_mul_wedgeTensor_compl, transpose_hodgeStarComp,
    Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_assoc, ← Int.cast_mul, shuffleSign_mul_self,
    Int.cast_one, one_mul]
  have hcyc1 :
      ((stateCutMatrix ψ I)ᴴ * A * stateCutMatrix ψ I *
          ((schmidtCutIsometry ψ I)ᴴ * Cᴴ * schmidtCutIsometry ψ I)).trace =
        (S * A * S * Cᴴ).trace := by
    have hMΦ : stateCutMatrix ψ I * (schmidtCutIsometry ψ I)ᴴ = S :=
      stateCutMatrix_mul_conjTranspose_schmidtCutIsometry ψ I
    have hΦM : schmidtCutIsometry ψ I * (stateCutMatrix ψ I)ᴴ = S := by
      have h := congrArg conjTranspose hMΦ
      simpa only [S, conjTranspose_mul, conjTranspose_conjTranspose, supportSqrt_conjTranspose]
        using h
    calc ((stateCutMatrix ψ I)ᴴ * A * stateCutMatrix ψ I *
            ((schmidtCutIsometry ψ I)ᴴ * Cᴴ * schmidtCutIsometry ψ I)).trace
        = (((stateCutMatrix ψ I)ᴴ * A * (stateCutMatrix ψ I * (schmidtCutIsometry ψ I)ᴴ) * Cᴴ) *
            schmidtCutIsometry ψ I).trace := by simp only [Matrix.mul_assoc]
      _ = (schmidtCutIsometry ψ I *
            ((stateCutMatrix ψ I)ᴴ * A * (stateCutMatrix ψ I * (schmidtCutIsometry ψ I)ᴴ) *
              Cᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = ((schmidtCutIsometry ψ I * (stateCutMatrix ψ I)ᴴ) * A *
            (stateCutMatrix ψ I * (schmidtCutIsometry ψ I)ᴴ) * Cᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (S * A * S * Cᴴ).trace := by rw [hMΦ, hΦM]
  rw [hcyc1]
  have hS_eq : S = W * D * Wᴴ := by dsimp only [S]; rw [supportSqrt_def]; rfl
  have hcyc2 : (S * A * S * Cᴴ).trace = (D * MA * D * MCᴴ).trace := by
    rw [hS_eq]
    calc ((W * D * Wᴴ) * A * (W * D * Wᴴ) * Cᴴ).trace
        = (W * (D * (Wᴴ * A * W) * D * Wᴴ * Cᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((D * (Wᴴ * A * W) * D * Wᴴ * Cᴴ) * W).trace := Matrix.trace_mul_comm _ _
      _ = (D * MA * D * MCᴴ).trace := by
          dsimp only [MA, MC]
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hcyc2, Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp only [D]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply]
  dsimp only [MA, MC, W]
  rw [conjTranspose_supportIsometry_mul_eq, conjTranspose_supportIsometry_mul_eq]; ring

/-- **General Schmidt-Basis Formula for `entanglementInner` on Nonzero Pure States**: for any
nonzero state vector $\psi \ne 0$ and degree $k \le n$,
$\langle \omega, \eta \rangle = (\sum_x \|\psi(x)\|^2)^{-1} \sum_{|I| = k} \sum_{a, b}
\lambda_a \lambda_b (\omega_I)_{a, b} \overline{(\eta_I)_{a, b}}$. -/
theorem entanglementInner_eq_inv_normSq_mul_sum_schmidt {ψ : FullState α} (hψ : ψ ≠ 0)
    {k : ℕ} (hk : k ≤ n) (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η =
      (((∑ x : FullIdx α, ‖ψ x‖ ^ 2 : ℝ) : ℂ))⁻¹ *
        ∑ I : {I : Finset (Fin n) // I.card = k},
          ∑ a : SchmidtIdx ψ I.1, ∑ b : SchmidtIdx ψ I.1,
            (schmidtCoeff ψ I.1 a : ℂ) * (schmidtCoeff ψ I.1 b : ℂ) *
              schmidtMatrixElem ψ I.1 (ω.1 I) a b *
              star (schmidtMatrixElem ψ I.1 (η.1 I) a b) := by
  rw [entanglementInner_of_le ψ hk ω η, entanglementWedge_coe,
    trace_restrictOp_reducedDensity_univ_of_ne_zero hψ]
  congr 1; rw [Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hIc : I.1ᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, I.2]
  have hsingle :
      (∑ J : {J : Finset (Fin n) // J.card = n - k},
        wedgeTensor I.1 J.1 Finset.univ (ω.1 I) ((hodgeStar ψ k η).1 J)) =
      wedgeTensor I.1 I.1ᶜ Finset.univ (ω.1 I) (hodgeStarComp ψ I.1 (η.1 I)) := by
    rw [Finset.sum_eq_single ⟨I.1ᶜ, hIc⟩]
    · rw [hodgeStar_coe_compl ψ η I.1 I.2 hIc]
    · intro J _ hne
      by_cases hD : Disjoint I.1 J.1
      · refine wedgeTensor_of_union_ne (fun hU ↦ hne (Subtype.ext ?_)) _ _
        ext j; simp only [Finset.mem_compl]
        refine ⟨fun hjJ hjI ↦ Finset.disjoint_left.mp hD hjI hjJ, fun hjI ↦ ?_⟩
        exact (Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ j)).resolve_left hjI
      · exact wedgeTensor_of_not_disjoint hD _ _
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hsingle, trace_pureDensityMatrix_univ_mul_wedgeTensor_hodgeStarComp]

/-- **Schmidt-Basis Expansion of the Hodge Inner Product**: for any normalized pure state
$\ket{\psi}$ and degree $k \le n$,
$\langle \omega, \eta \rangle = \sum_{|I| = k} \sum_{a, b = 1}^{S_I}
\lambda_a \lambda_b (\omega_I)_{a, b} \overline{(\eta_I)_{a, b}}$. -/
theorem entanglementInner_eq_sum_schmidt {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η =
      ∑ I : {I : Finset (Fin n) // I.card = k},
        ∑ a : SchmidtIdx ψ I.1, ∑ b : SchmidtIdx ψ I.1,
          (schmidtCoeff ψ I.1 a : ℂ) * (schmidtCoeff ψ I.1 b : ℂ) *
            schmidtMatrixElem ψ I.1 (ω.1 I) a b *
            star (schmidtMatrixElem ψ I.1 (η.1 I) a b) := by
  rw [entanglementInner_eq_inv_normSq_mul_sum_schmidt hψ.ne_zero hk ω η, hψ, Complex.ofReal_one,
    inv_one, one_mul]

/-- A pure state $\ket{\psi}$ has a *flat entanglement spectrum* with common Schmidt coefficient
$\lambda$ at form degree $k$ if every positive Schmidt coefficient across every size-$k$ cut $I$
equals $\lambda$. -/
def HasFlatSpectrumAtDegree (ψ : FullState α) (k : ℕ) (lam : ℝ) : Prop :=
  ∀ (I : {I : Finset (Fin n) // I.card = k}) (a : SchmidtIdx ψ I.1), schmidtCoeff ψ I.1 a = lam
theorem hasFlatSpectrumAtDegree_def (ψ : FullState α) (k : ℕ) (lam : ℝ) :
    HasFlatSpectrumAtDegree ψ k lam =
      (∀ (I : {I : Finset (Fin n) // I.card = k}) (a : SchmidtIdx ψ I.1),
        schmidtCoeff ψ I.1 a = lam) := by rfl
@[simp] theorem hasFlatSpectrumAtDegree_iff {ψ : FullState α} {k : ℕ} {lam : ℝ} :
    HasFlatSpectrumAtDegree ψ k lam ↔
      ∀ (I : {I : Finset (Fin n) // I.card = k}) (a : SchmidtIdx ψ I.1),
        schmidtCoeff ψ I.1 a = lam := by rfl

/-- **Flat Entanglement Spectrum Formula**: when $\ket{\psi}$ is normalized and has a flat
entanglement spectrum with Schmidt coefficient $\lambda$ at degree $k \le n$, the Hodge inner
product reduces to $\langle \omega, \eta \rangle = \lambda^2 \sum_{|I| = k}
\mathrm{Tr}(\omega_I \eta_I^\dagger)$. -/
theorem entanglementInner_of_hasFlatSpectrumAtDegree {ψ : FullState α}
    (hψ : IsNormalizedState ψ) {k : ℕ} (hk : k ≤ n) {lam : ℝ}
    (hflat : HasFlatSpectrumAtDegree ψ k lam)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω η =
      (lam : ℂ) ^ 2 * ∑ I : {I : Finset (Fin n) // I.card = k}, (ω.1 I * (η.1 I)ᴴ).trace := by
  rw [entanglementInner_eq_sum_schmidt hψ hk ω η, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [trace_mul_conjTranspose_eq_sum_schmidtMatrixElem ψ I.1
    (mem_subsysFormSubmodule_iff.mpr (ω.2 I)) (mem_subsysFormSubmodule_iff.mpr (η.2 I)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hflat I a, hflat I b, sq]; ring

/-- Conjugate symmetry of `entanglementInner` for arbitrary state vectors $\psi$ and degrees $k$:
$\overline{\langle \omega, \eta \rangle} = \langle \eta, \omega \rangle$. -/
theorem star_entanglementInner (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) :
    star (entanglementInner ψ k ω η) = entanglementInner ψ k η ω := by
  by_cases hk : k ≤ n
  · by_cases hψ : ψ = 0
    · subst hψ
      have hsub : Subsingleton (EntanglementForm (pureDensityMatrix (0 : FullState α)) k) := by
        rw [pureDensityMatrix_zero]; exact subsingleton_entanglementForm_zero k
      rw [hsub.elim ω 0, hsub.elim η 0, entanglementInner_zero_left, star_zero]
    · rw [entanglementInner_eq_inv_normSq_mul_sum_schmidt hψ hk ω η,
        entanglementInner_eq_inv_normSq_mul_sum_schmidt hψ hk η ω, star_mul, mul_comm, star_inv₀,
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      congr 1
      rw [star_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [star_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [star_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [star_mul, star_star]; simp only [Complex.star_def, Complex.conj_ofReal]; ring
  · have hgt : n < k := by omega
    rw [entanglementInner_of_gt ψ hgt ω η, entanglementInner_of_gt ψ hgt η ω, star_zero]

private lemma entanglementInner_self_eq_ofReal_of_ne_zero {ψ : FullState α} (hψ : ψ ≠ 0)
    {k : ℕ} (hk : k ≤ n) (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ k ω ω =
      (((∑ x : FullIdx α, ‖ψ x‖ ^ 2)⁻¹ *
        ∑ I : {I : Finset (Fin n) // I.card = k},
          ∑ a : SchmidtIdx ψ I.1, ∑ b : SchmidtIdx ψ I.1,
            schmidtCoeff ψ I.1 a * schmidtCoeff ψ I.1 b *
              ‖schmidtMatrixElem ψ I.1 (ω.1 I) a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [entanglementInner_eq_inv_normSq_mul_sum_schmidt hψ hk ω ω, Complex.ofReal_mul,
    Complex.ofReal_inv]
  congr 1
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hnorm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc ((schmidtCoeff ψ I.1 a : ℂ) * (schmidtCoeff ψ I.1 b : ℂ)), hnorm,
    Complex.ofReal_mul, Complex.ofReal_mul]

/-- **Positive-Definite Squared-Norm Formula**: for a normalized pure state $\ket{\psi}$ and
$k \le n$, $\langle \omega, \omega \rangle = \sum_{|I| = k} \sum_{a, b = 1}^{S_I}
\lambda_a \lambda_b |(\omega_I)_{a, b}|^2$. -/
theorem entanglementInner_self_eq_sum_normSq {ψ : FullState α} (hψ : IsNormalizedState ψ)
    {k : ℕ} (hk : k ≤ n) (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    (entanglementInner ψ k ω ω).re =
      ∑ I : {I : Finset (Fin n) // I.card = k},
        ∑ a : SchmidtIdx ψ I.1, ∑ b : SchmidtIdx ψ I.1,
          schmidtCoeff ψ I.1 a * schmidtCoeff ψ I.1 b *
            ‖schmidtMatrixElem ψ I.1 (ω.1 I) a b‖ ^ 2 := by
  rw [entanglementInner_self_eq_ofReal_of_ne_zero hψ.ne_zero hk ω, hψ, inv_one, one_mul,
    Complex.ofReal_re]

/-- Every self-inner-product $\langle \omega, \omega \rangle$ has zero imaginary part. -/
@[simp] theorem entanglementInner_self_im (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    (entanglementInner ψ k ω ω).im = 0 := by
  have h := congrArg Complex.im (star_entanglementInner ψ k ω ω)
  rw [Complex.star_def, Complex.conj_im] at h; linarith

/-- Nonnegativity $\mathrm{Re}\,\langle \omega, \omega \rangle \ge 0$ for all $\psi$, $k$, and
$\omega$. -/
theorem entanglementInner_self_re_nonneg (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    0 ≤ (entanglementInner ψ k ω ω).re := by
  by_cases hk : k ≤ n
  · by_cases hψ : ψ = 0
    · subst hψ
      have hsub : Subsingleton (EntanglementForm (pureDensityMatrix (0 : FullState α)) k) := by
        rw [pureDensityMatrix_zero]; exact subsingleton_entanglementForm_zero k
      rw [hsub.elim ω 0, entanglementInner_zero_left, Complex.zero_re]
    · rw [entanglementInner_self_eq_ofReal_of_ne_zero hψ hk ω, Complex.ofReal_re]
      refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun x _ ↦ sq_nonneg ‖ψ x‖)) ?_
      refine Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
      exact mul_nonneg (mul_nonneg (le_of_lt (schmidtCoeff_pos ψ I.1 a))
        (le_of_lt (schmidtCoeff_pos ψ I.1 b))) (sq_nonneg _)
  · have hgt : n < k := by omega
    rw [entanglementInner_of_gt ψ hgt ω ω, Complex.zero_re]

/-- **Strict Positive-Definiteness of the Hodge Inner Product**: for all $\psi$, $k$, and
$\omega \in \Omega^k(\ket{\psi}\bra{\psi})$,
$\langle \omega, \omega \rangle = 0 \iff \omega = 0$. -/
theorem entanglementInner_self_eq_zero_iff {ψ : FullState α} {k : ℕ}
    {ω : EntanglementForm (pureDensityMatrix ψ) k} :
    entanglementInner ψ k ω ω = 0 ↔ ω = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, entanglementInner_zero_left]⟩
  by_cases hk : k ≤ n
  · by_cases hψ : ψ = 0
    · subst hψ
      have hsub : Subsingleton (EntanglementForm (pureDensityMatrix (0 : FullState α)) k) := by
        rw [pureDensityMatrix_zero]; exact subsingleton_entanglementForm_zero k
      exact hsub.elim ω 0
    · rw [entanglementInner_self_eq_ofReal_of_ne_zero hψ hk ω, Complex.ofReal_eq_zero] at h0
      have hnorm_pos : 0 < ∑ x : FullIdx α, ‖ψ x‖ ^ 2 := by
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hψ
        exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hx₀) 2)
          (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖ψ x‖) (Finset.mem_univ x₀))
      have hsum0 :
          (∑ I : {I : Finset (Fin n) // I.card = k},
            ∑ a : SchmidtIdx ψ I.1, ∑ b : SchmidtIdx ψ I.1,
              schmidtCoeff ψ I.1 a * schmidtCoeff ψ I.1 b *
                ‖schmidtMatrixElem ψ I.1 (ω.1 I) a b‖ ^ 2) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (ne_of_gt hnorm_pos))
      have hI0 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (mul_nonneg (le_of_lt (schmidtCoeff_pos ψ I.1 a))
            (le_of_lt (schmidtCoeff_pos ψ I.1 b))) (sq_nonneg _)).mp hsum0
      apply EntanglementForm.ext; intro I
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (le_of_lt (schmidtCoeff_pos ψ I.1 a))
          (le_of_lt (schmidtCoeff_pos ψ I.1 b))) (sq_nonneg _)).mp (hI0 I (Finset.mem_univ I))
      ext x y; rw [← ω.2 I, restrictOp_eq_sum_schmidtMatrixElem]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
        mul_nonneg (mul_nonneg (le_of_lt (schmidtCoeff_pos ψ I.1 a))
          (le_of_lt (schmidtCoeff_pos ψ I.1 b'))) (sq_nonneg _)).mp (ha0 a (Finset.mem_univ a))
          b (Finset.mem_univ b)
      have hprod_pos : 0 < schmidtCoeff ψ I.1 a * schmidtCoeff ψ I.1 b :=
        mul_pos (schmidtCoeff_pos ψ I.1 a) (schmidtCoeff_pos ψ I.1 b)
      have hm0 : schmidtMatrixElem ψ I.1 (ω.1 I) a b = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb0).resolve_left (ne_of_gt hprod_pos)))
      rw [hm0, zero_mul, zero_mul]
  · have hgt : n < k := by omega
    exact (instSubsingletonEntanglementFormOfGt (pureDensityMatrix ψ) hgt).elim ω 0
end SchmidtExpansionAndPosDef

/-! ### 3. Finite-Dimensional Hilbert Space Wrapper and Codifferential $\delta$ -/
section HilbertWrapperAndCodiff
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- Type wrapper equipping the space $\Omega^k(\ket{\psi}\bra{\psi})$ of entanglement $k$-forms
with its canonical finite-dimensional complex Hilbert space structure `InnerProductSpace ℂ` via
`inner ℂ x y := entanglementInner ψ k y.toForm x.toForm` (conjugate-linear in `x` and linear in
`y`, matching Mathlib's `InnerProductSpace` convention). -/
@[ext]
structure EntanglementHilbertForm (ψ : FullState α) (k : ℕ) where
  /-- Wrap an entanglement $k$-form into `EntanglementHilbertForm ψ k`. -/
  ofForm ::
  /-- Underlying entanglement $k$-form in $\Omega^k(\ket{\psi}\bra{\psi})$. -/
  toForm : EntanglementForm (pureDensityMatrix ψ) k
/-- Zero entanglement $k$-form in `EntanglementHilbertForm ψ k`. -/
instance instZeroEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    Zero (EntanglementHilbertForm ψ k) := ⟨⟨0⟩⟩
/-- Componentwise addition on `EntanglementHilbertForm ψ k`. -/
instance instAddEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    Add (EntanglementHilbertForm ψ k) := ⟨fun x y ↦ ⟨x.toForm + y.toForm⟩⟩
/-- Negation on `EntanglementHilbertForm ψ k`. -/
instance instNegEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    Neg (EntanglementHilbertForm ψ k) := ⟨fun x ↦ ⟨-x.toForm⟩⟩
/-- Subtraction on `EntanglementHilbertForm ψ k`. -/
instance instSubEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    Sub (EntanglementHilbertForm ψ k) := ⟨fun x y ↦ ⟨x.toForm - y.toForm⟩⟩
/-- Natural-number scalar multiplication on `EntanglementHilbertForm ψ k`. -/
instance instSMulNatEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    SMul ℕ (EntanglementHilbertForm ψ k) := ⟨fun c x ↦ ⟨c • x.toForm⟩⟩
/-- Integer scalar multiplication on `EntanglementHilbertForm ψ k`. -/
instance instSMulIntEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    SMul ℤ (EntanglementHilbertForm ψ k) := ⟨fun c x ↦ ⟨c • x.toForm⟩⟩
/-- Complex scalar multiplication on `EntanglementHilbertForm ψ k`. -/
instance instSMulComplexEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    SMul ℂ (EntanglementHilbertForm ψ k) := ⟨fun c x ↦ ⟨c • x.toForm⟩⟩
@[simp] theorem EntanglementHilbertForm.toForm_zero (ψ : FullState α) (k : ℕ) :
    (0 : EntanglementHilbertForm ψ k).toForm = 0 := by rfl
@[simp] theorem EntanglementHilbertForm.toForm_add (ψ : FullState α) (k : ℕ)
    (x y : EntanglementHilbertForm ψ k) : (x + y).toForm = x.toForm + y.toForm := by rfl
@[simp] theorem EntanglementHilbertForm.toForm_neg (ψ : FullState α) (k : ℕ)
    (x : EntanglementHilbertForm ψ k) : (-x).toForm = -x.toForm := by rfl
@[simp] theorem EntanglementHilbertForm.toForm_sub (ψ : FullState α) (k : ℕ)
    (x y : EntanglementHilbertForm ψ k) : (x - y).toForm = x.toForm - y.toForm := by rfl
@[simp] theorem EntanglementHilbertForm.toForm_smul (ψ : FullState α) (k : ℕ) (c : ℂ)
    (x : EntanglementHilbertForm ψ k) : (c • x).toForm = c • x.toForm := by rfl
@[simp] theorem EntanglementHilbertForm.ofForm_zero (ψ : FullState α) (k : ℕ) :
    EntanglementHilbertForm.ofForm (0 : EntanglementForm (pureDensityMatrix ψ) k) = 0 := by rfl
@[simp] theorem EntanglementHilbertForm.ofForm_add (ψ : FullState α) (k : ℕ)
    (ω η : EntanglementForm (pureDensityMatrix ψ) k) : EntanglementHilbertForm.ofForm (ω + η) =
      EntanglementHilbertForm.ofForm ω + EntanglementHilbertForm.ofForm η := by rfl
@[simp] theorem EntanglementHilbertForm.ofForm_smul (ψ : FullState α) (k : ℕ) (c : ℂ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    EntanglementHilbertForm.ofForm (c • ω) = c • EntanglementHilbertForm.ofForm ω := by rfl
/-- Additive commutative group structure on `EntanglementHilbertForm ψ k`. -/
instance instAddCommGroupEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    AddCommGroup (EntanglementHilbertForm ψ k) :=
  Function.Injective.addCommGroup EntanglementHilbertForm.toForm
    (fun _ _ ↦ EntanglementHilbertForm.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Complex vector space structure on `EntanglementHilbertForm ψ k`. -/
instance instModuleComplexEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    Module ℂ (EntanglementHilbertForm ψ k) :=
  Function.Injective.module ℂ ⟨⟨EntanglementHilbertForm.toForm, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ EntanglementHilbertForm.ext) (fun _ _ ↦ rfl)
/-- Canonical $\mathbb{C}$-linear equivalence between $\Omega^k(\ket{\psi}\bra{\psi})$ and its
Hilbert-space wrapper `EntanglementHilbertForm ψ k`. -/
def entanglementHilbertFormEquiv (ψ : FullState α) (k : ℕ) :
    EntanglementForm (pureDensityMatrix ψ) k ≃ₗ[ℂ] EntanglementHilbertForm ψ k :=
  { toFun := EntanglementHilbertForm.ofForm, invFun := EntanglementHilbertForm.toForm,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem entanglementHilbertFormEquiv_apply (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementHilbertFormEquiv ψ k ω = EntanglementHilbertForm.ofForm ω := by rfl
@[simp, grind =] theorem entanglementHilbertFormEquiv_symm_apply (ψ : FullState α) (k : ℕ)
    (x : EntanglementHilbertForm ψ k) : (entanglementHilbertFormEquiv ψ k).symm x = x.toForm := by
  rfl
/-- Finite-dimensionality of `EntanglementHilbertForm ψ k` over $\mathbb{C}$. -/
instance instFiniteDimensionalEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    FiniteDimensional ℂ (EntanglementHilbertForm ψ k) :=
  Module.Finite.equiv (entanglementHilbertFormEquiv ψ k)
/-- `InnerProductSpace.Core ℂ` structure on `EntanglementHilbertForm ψ k` induced by the Hodge
inner product `entanglementInner`. -/
@[instance_reducible] def entanglementHilbertFormCore (ψ : FullState α) (k : ℕ) :
    InnerProductSpace.Core ℂ (EntanglementHilbertForm ψ k) where
  inner x y := entanglementInner ψ k y.toForm x.toForm
  conj_inner_symm x y := by rw [← RCLike.star_def, star_entanglementInner]
  re_inner_nonneg x := entanglementInner_self_re_nonneg ψ k x.toForm
  add_left x y z := entanglementInner_add_right ψ k z.toForm x.toForm y.toForm
  smul_left x y r := by
    rw [EntanglementHilbertForm.toForm_smul, entanglementInner_smul_right, RCLike.star_def]
  definite x hx := EntanglementHilbertForm.ext (entanglementInner_self_eq_zero_iff.mp hx)
/-- Normed additive commutative group structure on `EntanglementHilbertForm ψ k` induced by
`entanglementHilbertFormCore`. -/
instance instNormedAddCommGroupEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    NormedAddCommGroup (EntanglementHilbertForm ψ k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (entanglementHilbertFormCore ψ k)
/-- Complex inner product space structure on `EntanglementHilbertForm ψ k`. -/
instance instInnerProductSpaceEntanglementHilbertForm (ψ : FullState α) (k : ℕ) :
    InnerProductSpace ℂ (EntanglementHilbertForm ψ k) :=
  @InnerProductSpace.ofCore ℂ _ _ _ _ (entanglementHilbertFormCore ψ k).toCore
@[simp] theorem inner_entanglementHilbertForm (ψ : FullState α) (k : ℕ)
    (x y : EntanglementHilbertForm ψ k) :
    inner ℂ x y = entanglementInner ψ k y.toForm x.toForm := by rfl
/-- Squared Hilbert norm on `EntanglementHilbertForm ψ k`:
$\|x\|^2 = \mathrm{Re}\,\langle x, x \rangle$. -/
theorem norm_sq_entanglementHilbertForm (ψ : FullState α) (k : ℕ)
    (x : EntanglementHilbertForm ψ k) : ‖x‖ ^ 2 = (entanglementInner ψ k x.toForm x.toForm).re := by
  simpa only [inner_entanglementHilbertForm, RCLike.re_eq_complex_re] using
    (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
/-- The entanglement codifferential $\delta^k : \Omega^{k+1}(\ket{\psi}\bra{\psi}) \to
\Omega^k(\ket{\psi}\bra{\psi})$, defined as the Hilbert-space adjoint of the coboundary operator
$d^k : \Omega^k(\ket{\psi}\bra{\psi}) \to \Omega^{k+1}(\ket{\psi}\bra{\psi})$. -/
def entanglementCodiff (ψ : FullState α) (k : ℕ) :
    EntanglementForm (pureDensityMatrix ψ) (k + 1) →ₗ[ℂ]
      EntanglementForm (pureDensityMatrix ψ) k :=
  (entanglementHilbertFormEquiv ψ k).symm.toLinearMap.comp ((LinearMap.adjoint
    ((entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
      ((entanglementDiff (pureDensityMatrix ψ) k).comp
        (entanglementHilbertFormEquiv ψ k).symm.toLinearMap))).comp
    (entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap)
theorem entanglementCodiff_def (ψ : FullState α) (k : ℕ) : entanglementCodiff ψ k =
    (entanglementHilbertFormEquiv ψ k).symm.toLinearMap.comp ((LinearMap.adjoint
      ((entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
        ((entanglementDiff (pureDensityMatrix ψ) k).comp
          (entanglementHilbertFormEquiv ψ k).symm.toLinearMap))).comp
      (entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap) := by rfl
/-- **Defining Adjoint Property of the Entanglement Codifferential**:
$\langle \omega, d^k \eta \rangle = \langle \delta^k \omega, \eta \rangle$. -/
theorem entanglementInner_entanglementDiff_right (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1))
    (η : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementInner ψ (k + 1) ω (entanglementDiff (pureDensityMatrix ψ) k η) =
      entanglementInner ψ k (entanglementCodiff ψ k ω) η := by
  let dH := (entanglementHilbertFormEquiv ψ (k + 1)).toLinearMap.comp
    ((entanglementDiff (pureDensityMatrix ψ) k).comp
      (entanglementHilbertFormEquiv ψ k).symm.toLinearMap)
  simpa only [dH, entanglementCodiff_def, inner_entanglementHilbertForm, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, entanglementHilbertFormEquiv_apply,
    entanglementHilbertFormEquiv_symm_apply] using
    (LinearMap.adjoint_inner_right dH (entanglementHilbertFormEquiv ψ k η)
      (entanglementHilbertFormEquiv ψ (k + 1) ω)).symm
/-- Conjugate adjointness identity:
$\langle \eta, \delta^k \omega \rangle = \langle d^k \eta, \omega \rangle$. -/
theorem entanglementInner_entanglementCodiff_right (ψ : FullState α) (k : ℕ)
    (η : EntanglementForm (pureDensityMatrix ψ) k)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)) :
    entanglementInner ψ k η (entanglementCodiff ψ k ω) =
      entanglementInner ψ (k + 1) (entanglementDiff (pureDensityMatrix ψ) k η) ω := by
  rw [← star_entanglementInner, ← entanglementInner_entanglementDiff_right, star_entanglementInner]
/-- **Uniqueness of the Entanglement Codifferential**: a $\mathbb{C}$-linear map
$\delta : \Omega^{k+1}(\ket{\psi}\bra{\psi}) \to \Omega^k(\ket{\psi}\bra{\psi})$ equals
`entanglementCodiff ψ k` if and only if $\langle \delta \omega, \eta \rangle =
\langle \omega, d^k \eta \rangle$ for all $\omega$ and $\eta$. -/
theorem eq_entanglementCodiff_iff (ψ : FullState α) (k : ℕ)
    (δ : EntanglementForm (pureDensityMatrix ψ) (k + 1) →ₗ[ℂ]
      EntanglementForm (pureDensityMatrix ψ) k) :
    δ = entanglementCodiff ψ k ↔ ∀ (ω : EntanglementForm (pureDensityMatrix ψ) (k + 1))
        (η : EntanglementForm (pureDensityMatrix ψ) k), entanglementInner ψ k (δ ω) η =
          entanglementInner ψ (k + 1) ω (entanglementDiff (pureDensityMatrix ψ) k η) := by
  refine ⟨fun h ω η ↦ by rw [h, entanglementInner_entanglementDiff_right], fun h ↦ ?_⟩
  apply LinearMap.ext; intro ω
  have hdiff0 : entanglementInner ψ k (δ ω - entanglementCodiff ψ k ω)
      (δ ω - entanglementCodiff ψ k ω) = 0 := by
    rw [entanglementInner_sub_left, h ω, entanglementInner_entanglementDiff_right, sub_self]
  exact sub_eq_zero.mp (entanglementInner_self_eq_zero_iff.mp hdiff0)
/-- **Nilpotency of the Entanglement Codifferential ($\delta^k \circ \delta^{k+1} = 0$)**:
derived from $0 = \langle \omega, d^{k+1}(d^k \eta) \rangle =
\langle \delta^k(\delta^{k+1}\omega), \eta \rangle$. -/
theorem entanglementCodiff_comp_entanglementCodiff (ψ : FullState α) (k : ℕ) :
    (entanglementCodiff ψ k).comp (entanglementCodiff ψ (k + 1)) = 0 := by
  apply LinearMap.ext; intro ω
  change entanglementCodiff ψ k (entanglementCodiff ψ (k + 1) ω) = 0
  refine entanglementInner_self_eq_zero_iff.mp ?_
  rw [← entanglementInner_entanglementDiff_right, ← entanglementInner_entanglementDiff_right,
    entanglementDiff_entanglementDiff (posSemidef_pureDensityMatrix ψ),
    entanglementInner_zero_right]
@[simp] theorem entanglementCodiff_entanglementCodiff (ψ : FullState α) (k : ℕ)
    (ω : EntanglementForm (pureDensityMatrix ψ) (k + 2)) :
    entanglementCodiff ψ k (entanglementCodiff ψ (k + 1) ω) = 0 :=
  LinearMap.congr_fun (entanglementCodiff_comp_entanglementCodiff ψ k) ω

/-- The positive degree proportionality constant $c_{n, k}$ appearing in
$\delta = c_{n, k} (-1)^{n(k+1)} \ast d \ast$ on $\Omega^k(\rho)$. -/
def codiffConst (n k : ℕ) : ℝ :=
  if k = 1 then 1 / ((n - 1 : ℕ) : ℝ)
  else if k < n then ((k - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)
  else ((n - 1 : ℕ) : ℝ)
theorem codiffConst_def (n k : ℕ) : codiffConst n k =
    if k = 1 then 1 / ((n - 1 : ℕ) : ℝ)
    else if k < n then ((k - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) else ((n - 1 : ℕ) : ℝ) := by rfl
/-- At degree $k = 1$, $c_{n, 1} = 1 / (n - 1)$. -/
@[simp] theorem codiffConst_one (n : ℕ) : codiffConst n 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
  simp [codiffConst_def]
/-- For intermediate degrees $1 < k < n$, $c_{n, k} = (k - 1) / (n - k)$. -/
theorem codiffConst_of_gt_one_of_lt {k : ℕ} (hk1 : 1 < k) (hkn : k < n) :
    codiffConst n k = ((k - 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
  have hne : k ≠ 1 := by omega
  simp [codiffConst_def, hne, hkn]
/-- At top degree $k = n \ge 2$, $c_{n, n} = n - 1$. -/
theorem codiffConst_self (hn : 2 ≤ n) : codiffConst n n = ((n - 1 : ℕ) : ℝ) := by
  have hne : n ≠ 1 := by omega
  simp [codiffConst_def, hne]
/-- Unified ratio expression $c_{n, k} = \max(k - 1, 1) / \max(n - k, 1)$ for $2 \le n$ and
$1 \le k \le n$. -/
theorem codiffConst_eq_max_div_max (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    codiffConst n k = ((max (k - 1) 1 : ℕ) : ℝ) / ((max (n - k) 1 : ℕ) : ℝ) := by
  by_cases h1 : k = 1
  · subst h1; simp [codiffConst_one, Nat.max_eq_left (by omega : 1 ≤ n - 1)]
  · by_cases hlt : k < n
    · rw [codiffConst_of_gt_one_of_lt (by omega) hlt, Nat.max_eq_left (by omega : 1 ≤ k - 1),
        Nat.max_eq_left (by omega : 1 ≤ n - k)]
    · obtain rfl : k = n := by omega
      rw [codiffConst_self hn, Nat.max_eq_left (by omega : 1 ≤ k - 1), Nat.sub_self]; simp
/-- Strict positivity $c_{n, k} > 0$ for $2 \le n$ and $1 \le k \le n$. -/
theorem codiffConst_pos (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < codiffConst n k := by
  rw [codiffConst_eq_max_div_max hn hk1 hkn]
  exact div_pos (by exact_mod_cast (by omega : 0 < max (k - 1) 1))
    (by exact_mod_cast (by omega : 0 < max (n - k) 1))

private lemma neg_one_pow_codiff_sign {n m : ℕ} (hm : m < n) :
    ((-1 : ℂ) ^ (n * (m + 2))) * ((-1 : ℂ) ^ ((n - m) * m)) = (-1 : ℂ) ^ m := by
  set a := n - 1 - m
  have hexp : n * (m + 2) + (n - m) * m + m = 2 * (a * (m + 1) + 2 * m + 1) + m * (m + 1) := by
    rw [(by omega : n - m = a + 1), (by omega : n = a + m + 1)]; ring
  obtain ⟨r, hr⟩ : Even (n * (m + 2) + (n - m) * m + m) := by
    rw [hexp]; exact (even_two_mul _).add (Nat.even_mul_succ_self m)
  have hprod1 : ((-1 : ℂ) ^ (n * (m + 2) + (n - m) * m + m)) = 1 := by
    rw [hr, ← two_mul, pow_mul]; norm_num
  calc ((-1 : ℂ) ^ (n * (m + 2))) * ((-1 : ℂ) ^ ((n - m) * m))
      = ((-1 : ℂ) ^ (n * (m + 2) + (n - m) * m)) * (((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m)) := by
          rw [pow_add, ← pow_add (-1 : ℂ) m m, ← two_mul, pow_mul]; norm_num
    _ = ((-1 : ℂ) ^ (n * (m + 2) + (n - m) * m + m)) * ((-1 : ℂ) ^ m) := by
          rw [← mul_assoc, ← pow_add (-1 : ℂ) (n * (m + 2) + (n - m) * m) m]
    _ = (-1 : ℂ) ^ m := by rw [hprod1, one_mul]

/-- **Hodge-Star Formula for the Entanglement Codifferential at Degree $m + 1$**: for $2 \le n$,
$m < n$, and $\omega \in \Omega^{m+1}(\ket{\psi}\bra{\psi})$,
$\delta^m \omega = c_{n, m+1} (-1)^{n(m+2)} \ast d^{n-(m+1)} \ast \omega$. -/
theorem entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar_succ (hn : 2 ≤ n)
    (ψ : FullState α) {m : ℕ} (hm : m < n)
    (ω : EntanglementForm (pureDensityMatrix ψ) (m + 1)) :
    entanglementCodiff ψ m ω =
      ((codiffConst n (m + 1) : ℂ) * ((-1 : ℂ) ^ (n * (m + 2)))) •
        entanglementFormCast (pureDensityMatrix ψ) (by omega : n - (n - (m + 1) + 1) = m)
          (hodgeStar ψ (n - (m + 1) + 1)
            (entanglementDiff (pureDensityMatrix ψ) (n - (m + 1)) (hodgeStar ψ (m + 1) ω))) := by
  let ρ := pureDensityMatrix ψ; let q := n - (m + 1)
  let θ : EntanglementForm ρ (q + 1) := entanglementDiff ρ q (hodgeStar ψ (m + 1) ω)
  have hcast_deg : n - (q + 1) = m := by omega
  have hq1_eq : q + 1 = n - m := by omega
  let rhs : EntanglementForm ρ m :=
    ((codiffConst n (m + 1) : ℂ) * ((-1 : ℂ) ^ (n * (m + 2)))) •
      entanglementFormCast ρ hcast_deg (hodgeStar ψ (q + 1) θ)
  suffices hall : ∀ η : EntanglementForm ρ m,
      entanglementInner ψ m η rhs = entanglementInner ψ (m + 1) (entanglementDiff ρ m η) ω by
    have hdiff0 : entanglementInner ψ m (entanglementCodiff ψ m ω - rhs)
        (entanglementCodiff ψ m ω - rhs) = 0 := by
      rw [entanglementInner_sub_right, entanglementInner_entanglementCodiff_right, hall, sub_self]
    exact sub_eq_zero.mp (entanglementInner_self_eq_zero_iff.mp hdiff0)
  intro η
  have hm_le : m ≤ n := by omega
  have hm1_le : m + 1 ≤ n := by omega
  have hstar_rhs :
      hodgeStar ψ m (entanglementFormCast ρ hcast_deg (hodgeStar ψ (q + 1) θ)) =
        ((-1 : ℂ) ^ ((n - m) * m)) • entanglementFormCast ρ hq1_eq θ := by
    apply EntanglementForm.ext; rintro ⟨J, hJ⟩
    have hJc : Jᶜ.card = m := by
      rw [Finset.card_compl, Fintype.card_fin, hJ, Nat.sub_sub_self hm_le]
    have hJc' : Jᶜ.card = n - (q + 1) := hJc.trans hcast_deg.symm
    have hJ_q1 : J.card = q + 1 := hJ.trans hq1_eq.symm
    have hJ_nn : J.card = n - (n - (q + 1)) := by omega
    rw [SetLike.val_smul, Pi.smul_apply, entanglementFormCast_coe, hodgeStar_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hJc), entanglementFormCast_coe]; dsimp only
    have hstep (hp : Jᶜ.card = n - (q + 1)) :
        castSubsysOp (compl_compl J)
          (hodgeStarComp ψ Jᶜ ((hodgeStar ψ (q + 1) θ).1 ⟨Jᶜ, hp⟩)) =
        (hodgeStar ψ (n - (q + 1)) (hodgeStar ψ (q + 1) θ)).1 ⟨J, hJ_nn⟩ := by
      conv_rhs => rw [hodgeStar_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hJc')]
    rw [hstep, hodgeStar_hodgeStar_coe ψ θ J hJ_q1 hJ_nn]
    congr 1; rw [hq1_eq, Nat.sub_sub_self hm_le]
  have hscalar_star : star ((codiffConst n (m + 1) : ℂ) * ((-1 : ℂ) ^ (n * (m + 2)))) =
      (codiffConst n (m + 1) : ℂ) * ((-1 : ℂ) ^ (n * (m + 2))) := by simp [Complex.conj_ofReal]
  have hU_nm : (Finset.univ : Finset (Fin n)).card = m + (n - m) := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hU_q1 : (Finset.univ : Finset (Fin n)).card = m + (q + 1) := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hU_m1q : (Finset.univ : Finset (Fin n)).card = (m + 1) + q := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  dsimp only [rhs]
  rw [entanglementInner_smul_right, hscalar_star, entanglementInner_of_le ψ hm_le,
    entanglementInner_of_le ψ hm1_le, hstar_rhs, entanglementWedge_smul_right, SetLike.val_smul,
    Pi.smul_apply, trace_smul, smul_eq_mul, ← mul_assoc,
    mul_assoc (codiffConst n (m + 1) : ℂ), neg_one_pow_codiff_sign hm]
  have hw_cast :
      (entanglementWedge ρ m (n - m) η (entanglementFormCast ρ hq1_eq θ)).1 ⟨Finset.univ, hU_nm⟩ =
      (entanglementWedge ρ m (q + 1) η θ).1 ⟨Finset.univ, hU_q1⟩ :=
    entanglementWedge_cast_right ρ m hq1_eq η θ Finset.univ hU_nm hU_q1
  rw [hw_cast]
  have hshift := congrArg Matrix.trace
    (entanglementWedge_entanglementDiff_shift_coe (posSemidef_pureDensityMatrix ψ) m q η
      (hodgeStar ψ (m + 1) ω) Finset.univ hU_m1q hU_q1)
  simp only [trace_smul, smul_eq_mul] at hshift
  have hden_ne : ((max q 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : max q 1 ≠ 0)
  have hc_eq : (codiffConst n (m + 1) : ℂ) = ((max m 1 : ℕ) : ℂ) / ((max q 1 : ℕ) : ℂ) := by
    rw [codiffConst_eq_max_div_max hn (by omega) hm1_le, Nat.add_sub_cancel,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [hc_eq]
  let t₁ := ((entanglementWedge ρ m (q + 1) η θ).1 ⟨Finset.univ, hU_q1⟩).trace
  let t₂ := ((entanglementWedge ρ (m + 1) q (entanglementDiff ρ m η) (hodgeStar ψ (m + 1) ω)).1
    ⟨Finset.univ, hU_m1q⟩).trace
  calc (((max m 1 : ℕ) : ℂ) / ((max q 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m) * t₁
      = (((max q 1 : ℕ) : ℂ))⁻¹ * ((((max m 1 : ℕ) : ℂ) * (-1 : ℂ) ^ m) * t₁) := by ring
    _ = (((max q 1 : ℕ) : ℂ))⁻¹ * (((max q 1 : ℕ) : ℂ) * t₂) := by rw [← hshift]
    _ = t₂ := inv_mul_cancel_left₀ hden_ne t₂

/-- **Explicit Hodge-Star Formula for the Entanglement Codifferential
($\delta = c_{n, k} (-1)^{n(k+1)} \ast d \ast$)**: for $2 \le n$, $1 \le k \le n$, and
$\omega \in \Omega^k(\ket{\psi}\bra{\psi})$, applying `entanglementCodiff ψ (k - 1)` to $\omega$
equals $c_{n, k} (-1)^{n(k+1)} \ast d^{n-k} (\ast \omega)$. -/
theorem entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar (hn : 2 ≤ n)
    (ψ : FullState α) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ω : EntanglementForm (pureDensityMatrix ψ) k) :
    entanglementCodiff ψ (k - 1)
        (entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_add_cancel hk).symm ω) =
      ((codiffConst n k : ℂ) * ((-1 : ℂ) ^ (n * (k + 1)))) •
        entanglementFormCast (pureDensityMatrix ψ) (by omega : n - (n - k + 1) = k - 1)
          (hodgeStar ψ (n - k + 1)
            (entanglementDiff (pureDensityMatrix ψ) (n - k) (hodgeStar ψ k ω))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hm : m < n := by omega
  change entanglementCodiff ψ m
      (entanglementFormCast (pureDensityMatrix ψ) (Nat.sub_add_cancel hk).symm ω) =
    ((codiffConst n (m + 1) : ℂ) * ((-1 : ℂ) ^ (n * (m + 2)))) •
      entanglementFormCast (pureDensityMatrix ψ) (by omega : n - (n - (m + 1) + 1) = m)
        (hodgeStar ψ (n - (m + 1) + 1)
          (entanglementDiff (pureDensityMatrix ψ) (n - (m + 1)) (hodgeStar ψ (m + 1) ω)))
  rw [Subsingleton.elim (Nat.sub_add_cancel hk).symm (rfl : m + 1 = m + 1),
    entanglementFormCast_rfl]
  exact entanglementCodiff_eq_smul_hodgeStar_entanglementDiff_hodgeStar_succ hn ψ hm ω

/-- The submodule $\ker(\delta^{k-1}) \subseteq \Omega^k(\ket{\psi}\bra{\psi})$ of co-closed
entanglement $k$-forms (equal to $\top = \Omega^0(\ket{\psi}\bra{\psi})$ at $k = 0$ and
$\ker(\delta^{k-1})$ for $k \ge 1$). -/
def CoclosedFormSubmodule (ψ : FullState α) :
    ∀ k : ℕ, Submodule ℂ (EntanglementForm (pureDensityMatrix ψ) k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (entanglementCodiff ψ k)
theorem coclosedFormSubmodule_zero (ψ : FullState α) :
    CoclosedFormSubmodule ψ 0 = ⊤ := by rfl
theorem coclosedFormSubmodule_succ (ψ : FullState α) (k : ℕ) :
    CoclosedFormSubmodule ψ (k + 1) = LinearMap.ker (entanglementCodiff ψ k) := by rfl
@[simp] theorem mem_coclosedFormSubmodule_zero (ψ : FullState α)
    (ω : EntanglementForm (pureDensityMatrix ψ) 0) :
    ω ∈ CoclosedFormSubmodule ψ 0 := Submodule.mem_top
@[simp] theorem mem_coclosedFormSubmodule_succ_iff {ψ : FullState α} {k : ℕ}
    {ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)} :
    ω ∈ CoclosedFormSubmodule ψ (k + 1) ↔ entanglementCodiff ψ k ω = 0 := LinearMap.mem_ker
/-- The submodule $\mathrm{im}(\delta^k) \subseteq \Omega^k(\ket{\psi}\bra{\psi})$ of co-exact
entanglement $k$-forms. -/
def CoexactFormSubmodule (ψ : FullState α) (k : ℕ) :
    Submodule ℂ (EntanglementForm (pureDensityMatrix ψ) k) :=
  LinearMap.range (entanglementCodiff ψ k)
theorem coexactFormSubmodule_def (ψ : FullState α) (k : ℕ) :
    CoexactFormSubmodule ψ k = LinearMap.range (entanglementCodiff ψ k) := by rfl
theorem mem_coexactFormSubmodule_iff {ψ : FullState α} {k : ℕ}
    {ω : EntanglementForm (pureDensityMatrix ψ) k} :
    ω ∈ CoexactFormSubmodule ψ k ↔
      ∃ η : EntanglementForm (pureDensityMatrix ψ) (k + 1), entanglementCodiff ψ k η = ω :=
  LinearMap.mem_range
/-- Every co-exact entanglement $k$-form is co-closed
($\mathrm{im}(\delta^k) \subseteq \ker(\delta^{k-1})$). -/
theorem coexact_le_coclosed (ψ : FullState α) (k : ℕ) :
    CoexactFormSubmodule ψ k ≤ CoclosedFormSubmodule ψ k := by
  cases k with
  | zero => exact le_top
  | succ k => rintro _ ⟨η, rfl⟩; exact entanglementCodiff_entanglementCodiff ψ k η
/-- The submodule $\mathrm{Harm}^k(\ket{\psi}\bra{\psi}) = \ker(d^k) \cap \ker(\delta^{k-1})
\subseteq \Omega^k(\ket{\psi}\bra{\psi})$ of harmonic entanglement $k$-forms. -/
def HarmonicFormSubmodule (ψ : FullState α) (k : ℕ) :
    Submodule ℂ (EntanglementForm (pureDensityMatrix ψ) k) :=
  ClosedFormSubmodule (pureDensityMatrix ψ) k ⊓ CoclosedFormSubmodule ψ k
theorem harmonicFormSubmodule_def (ψ : FullState α) (k : ℕ) :
    HarmonicFormSubmodule ψ k =
      ClosedFormSubmodule (pureDensityMatrix ψ) k ⊓ CoclosedFormSubmodule ψ k := by rfl
@[simp] theorem mem_harmonicFormSubmodule_zero_iff {ψ : FullState α}
    {ω : EntanglementForm (pureDensityMatrix ψ) 0} :
    ω ∈ HarmonicFormSubmodule ψ 0 ↔ entanglementDiff (pureDensityMatrix ψ) 0 ω = 0 := by
  simp [harmonicFormSubmodule_def]
@[simp] theorem mem_harmonicFormSubmodule_succ_iff {ψ : FullState α} {k : ℕ}
    {ω : EntanglementForm (pureDensityMatrix ψ) (k + 1)} :
    ω ∈ HarmonicFormSubmodule ψ (k + 1) ↔
      entanglementDiff (pureDensityMatrix ψ) (k + 1) ω = 0 ∧ entanglementCodiff ψ k ω = 0 := by
  simp [harmonicFormSubmodule_def]
end HilbertWrapperAndCodiff
end Papers.arxiv_2410_12529
