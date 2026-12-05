module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v1),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Papers.arxiv_2410_03744.SecondaryValues
public import Mathlib.Analysis.Matrix.PosDef

import Papers.arxiv_2410_03744.CopolarAndGreedy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Missing Case of Theorem T2 (`λ ∈ W(D)`)

Formalization of the Section 5 discussion "Missing case of Theorem T2" in Petr Blaschke's
*Coval description of the boundary of a numerical range and the secondary values of a matrix*
(`arXiv:2410.03744v1`).

## Main declarations

- `Papers.arxiv_2410_03744.missing_case_T2_secondaryValue`: proof that when
  $\lambda = (c^* D c) / (c^* c) \in W(D)$ and $b = (\lambda I - D)c$, $\lambda$ is a secondary
  value of `blockUpperMatrix lam b D`.
- `Papers.arxiv_2410_03744.det_pedalMatrix_blockUpperMatrix`,
  `Papers.arxiv_2410_03744.posDef_adjugate`,
  `Papers.arxiv_2410_03744.posDef_pedalMatrix_iff_forall_numericalRange`,
  `Papers.arxiv_2410_03744.det_pedalMatrix_blockUpperMatrix_ne_iff`:
  block pedal-determinant identity, adjugate positivity, and numerical-range separation
  characterization for `(pedalMatrix p θ D).PosDef`.
- `Papers.arxiv_2410_03744.missing_case_T2_det_ne`: sharp repair showing that under the full
  setup $(c, \lambda, b)$ with $b \ne 0$ and strict separation $\forall w \in W(D),\, 0 < p(w)$,
  one obtains `IsSecondaryValue (blockUpperMatrix lam b D) lam`, `(pedalMatrix p θ D).PosDef`,
  $0 < \mathrm{Re}(b^* \mathrm{adj}(p(D)) b)$, and
  $\det(p(A)) \ne p(\lambda)\det(p(D))$.
- `Papers.arxiv_2410_03744.missing_case_T2_supportLine_disproof`: Case-1 counterexample on
  $\partial W(A)$ ($D = \mathrm{diag}(0, 1, 2)$, $c = (0, 1, 1)$, $\lambda = 3/2$,
  $(p, \theta) = (0, -\pi/2)$) satisfying every paper hypothesis while refuting $p(D) > 0$,
  $b^* \mathrm{adj}(p(D)) b \ne 0$, and $\det(p(A)) \ne p(\lambda)\det(p(D))$.

## Source correspondence

- `covalnumrange3rev.tex` §5 (`Missing case of Theorem T2`, L2071–2096).

## Formalization Notes

- In §5 (`covalnumrange3rev.tex:2088, 2094`, `arXiv:2410.03744v1`), the claim that $p(D)$ is
  positive definite at least for supporting lines of $\partial W(A)$ (and hence
  $b^* \mathrm{adj}(p(D)) b > 0$ and $\det(p(A)) \ne p(\lambda)\det(p(D))$) fails when
  $\partial W(D)$ meets the supporting line $p(w) = 0$. Witnessed in
  `missing_case_T2_supportLine_disproof` and repaired with strict separation
  $\forall w \in D.\mathrm{numericalRange},\, 0 < \mathrm{pedalCoord}\, p\, \theta\, w$ in
  `missing_case_T2_det_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix
open scoped ComplexOrder

private lemma star_dotProduct_mulVec_comm {m : Type*} [Fintype m] (M : Matrix m m ℂ)
    (u v : m → ℂ) :
    star (star (M *ᵥ u) ⬝ᵥ v) = star v ⬝ᵥ M *ᵥ u := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_self_ne_zero {m : Type*} [Fintype m] {c : m → ℂ} (hc : c ≠ 0) :
    star c ⬝ᵥ c ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hsum : star c ⬝ᵥ c = ((∑ j : m, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [hsum, Complex.ofReal_ne_zero]
  have hpos : 0 < ∑ j : m, ‖c j‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact hpos.ne'

/-- **Missing case of Theorem T2 (L2074–2086)**: when `c ≠ 0` witnesses `lam ∈ W(D)` via
`lam = (c^* D c) / (c^* c)` and `b = (lam I - D) c`, `lam` is a secondary value of
`blockUpperMatrix lam b D`. -/
theorem missing_case_T2_secondaryValue {m : Type*} [Fintype m] [DecidableEq m]
    {lam : ℂ} {b : m → ℂ} {D : Matrix m m ℂ} {c : m → ℂ}
    (hc : c ≠ 0) (hlam : lam = (star c ⬝ᵥ D *ᵥ c) / (star c ⬝ᵥ c))
    (hb : b = (lam • (1 : Matrix m m ℂ) - D) *ᵥ c) :
    IsSecondaryValue (blockUpperMatrix lam b D) lam := by
  let M : Matrix m m ℂ := lam • (1 : Matrix m m ℂ) - D
  have hMc : star c ⬝ᵥ M *ᵥ c = 0 := by
    dsimp only [M]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hlam, div_mul_cancel₀ _ (dotProduct_self_ne_zero hc), sub_self]
  have hMc' : star (M *ᵥ c) ⬝ᵥ c = 0 := by
    rw [← star_star (star (M *ᵥ c) ⬝ᵥ c), star_dotProduct_mulVec_comm, hMc, star_zero]
  rw [isSecondaryValue_eval_iff, eval_secondaryPoly_blockUpperMatrix, sub_self, zero_mul,
    add_zero, hb]
  change star (M *ᵥ c) ⬝ᵥ M.adjugate *ᵥ (M *ᵥ c) = 0
  rw [mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    hMc', mul_zero]

private lemma det_fromBlocks_fin_one {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℂ) (R : Matrix (Fin 1) m ℂ) (C : Matrix m (Fin 1) ℂ) (M : Matrix m m ℂ) :
    (Matrix.fromBlocks (!![c]) R C M).det = c * M.det - (R * M.adjugate * C) 0 0 := by
  let P : Polynomial ℂ :=
    (Matrix.fromBlocks (!![Polynomial.C c]) (R.map Polynomial.C) (C.map Polynomial.C)
      ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) + M.map Polynomial.C)).det
  let Q : Polynomial ℂ :=
    Polynomial.C c *
        ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) + M.map Polynomial.C).det -
      (R.map Polynomial.C *
        ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) +
          M.map Polynomial.C).adjugate *
        C.map Polynomial.C) 0 0
  have hP_eval (t : ℂ) :
      P.eval t = (Matrix.fromBlocks (!![c]) R C (t • (1 : Matrix m m ℂ) + M)).det := by
    let ev := Polynomial.evalRingHom t
    rw [← Polynomial.coe_evalRingHom]
    change ev P = _
    dsimp only [P]
    rw [RingHom.map_det ev]
    congr 1
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [ev, Fin.eq_zero i, Fin.eq_zero j]
    · simp [ev]
    · simp [ev]
    · by_cases hij : i = j <;> simp [ev, hij]
  have hQ_eval (t : ℂ) :
      Q.eval t = c * (t • (1 : Matrix m m ℂ) + M).det -
        (R * (t • (1 : Matrix m m ℂ) + M).adjugate * C) 0 0 := by
    let ev := Polynomial.evalRingHom t
    rw [← Polynomial.coe_evalRingHom]
    change ev Q = _
    dsimp only [Q]
    rw [map_sub, map_mul, RingHom.map_det ev]
    have hev_M : ev.mapMatrix ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) +
        M.map Polynomial.C) = t • (1 : Matrix m m ℂ) + M := by
      ext i j; by_cases hij : i = j <;> simp [ev, hij]
    have hadj_ev : ev ((R.map Polynomial.C *
        ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) +
          M.map Polynomial.C).adjugate *
        C.map Polynomial.C) 0 0) =
        (R * (t • (1 : Matrix m m ℂ) + M).adjugate * C) 0 0 := by
      change (ev.mapMatrix (R.map Polynomial.C *
          ((Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ)) +
            M.map Polynomial.C).adjugate *
          C.map Polynomial.C)) 0 0 = _
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul,
        ← RingHom.mapMatrix_apply, RingHom.map_adjugate, hev_M]
      have hR : (R.map Polynomial.C).map ⇑ev = R := by ext i j; simp [ev]
      have hC : (C.map Polynomial.C).map ⇑ev = C := by ext i j; simp [ev]
      rw [hR, hC]
    rw [hev_M, show ev (Polynomial.C c) = c by simp [ev], hadj_ev]
  have hPQ : P = Q := by
    by_contra hne
    let S : Finset ℂ := (-M).charpoly.roots.toFinset ∪ (P - Q).roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
    have ht_det : (t • (1 : Matrix m m ℂ) + M).det ≠ 0 := by
      intro hdet
      apply ht
      refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (-M).charpoly_monic.ne_zero).mpr ?_))
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      have hmat : scalar m t - (-M) = t • (1 : Matrix m m ℂ) + M := by
        ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]
      rwa [hmat]
    have ht_PQ : (P - Q).eval t ≠ 0 := fun h ↦ ht <| Finset.mem_union_right _ <|
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr h)
    have heq : P.eval t = Q.eval t := by
      rw [hP_eval t, hQ_eval t]
      let Mt := t • (1 : Matrix m m ℂ) + M
      have hMt_unit : IsUnit Mt := (Matrix.isUnit_iff_isUnit_det Mt).mpr ht_det.isUnit
      let _ : Invertible Mt := hMt_unit.invertible
      rw [Matrix.det_fromBlocks₂₂, Matrix.det_fin_one, Matrix.invOf_eq_nonsing_inv]
      change Mt.det * (c - (R * Mt⁻¹ * C) 0 0) = c * Mt.det - (R * Mt.adjugate * C) 0 0
      rw [mul_sub, mul_comm Mt.det c]
      congr 1
      have hadj : Mt.adjugate = Mt.det • Mt⁻¹ := by
        rw [Matrix.nonsing_inv_apply Mt ht_det.isUnit, smul_smul, IsUnit.mul_val_inv ht_det.isUnit,
          one_smul]
      rw [hadj, Matrix.mul_smul, Matrix.smul_mul]
      simp [Mt]
    exact ht_PQ (by rw [Polynomial.eval_sub, heq, sub_self])
  simpa [hP_eval 0, hQ_eval 0] using congrArg (Polynomial.eval 0) hPQ

/-- **Pedal determinant identity for `blockUpperMatrix` (L2092)**:
$\det(p(A)) = p(\lambda)\det(p(D)) - \frac{1}{4} b^* \mathrm{adj}(p(D)) b$. -/
theorem det_pedalMatrix_blockUpperMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (p θ : ℝ) (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) :
    (pedalMatrix p θ (blockUpperMatrix lam b D)).det =
      (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det -
        (1 / 4 : ℂ) * (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b) := by
  let α : ℂ := Complex.exp (Complex.I * (θ : ℂ)) / (2 * Complex.I)
  let β : ℂ := Complex.exp (-(Complex.I * (θ : ℂ))) / (2 * Complex.I)
  let R : Matrix (Fin 1) m ℂ := Matrix.of fun _ j ↦ star (b j)
  have hαβ : α * β = -(1 / 4 : ℂ) := by
    dsimp only [α, β]
    rw [div_mul_div_comm, ← Complex.exp_add,
      show Complex.I * (θ : ℂ) + -(Complex.I * (θ : ℂ)) = 0 by ring, Complex.exp_zero,
      show (2 * Complex.I) * (2 * Complex.I) = -4 by linear_combination 4 * Complex.I_sq]
    ring
  have hP : pedalMatrix p θ (blockUpperMatrix lam b D) =
      Matrix.fromBlocks (!![(pedalCoord p θ lam : ℂ)]) (β • R) ((-α) • Rᴴ)
        (pedalMatrix p θ D) := by
    rw [pedalMatrix_def]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Fin.eq_zero i, Fin.eq_zero j, ofReal_pedalCoord_eq, α, β]
    · simp [β, R]
    · simp [α, R]
    · by_cases hij : i = j <;> simp [pedalMatrix_def, hij, α, β]
  rw [hP, det_fromBlocks_fin_one]
  congr 1
  have hmat : ((β • R) * (pedalMatrix p θ D).adjugate * ((-α) • Rᴴ)) 0 0 =
      (1 / 4 : ℂ) * (R * (pedalMatrix p θ D).adjugate * Rᴴ) 0 0 := by
    have h1 : (β • R) * (pedalMatrix p θ D).adjugate * ((-α) • Rᴴ) =
        (1 / 4 : ℂ) • (R * (pedalMatrix p θ D).adjugate * Rᴴ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        show (-α) * β = (1 / 4 : ℂ) by linear_combination -hαβ]
    exact congrArg (fun X : Matrix (Fin 1) (Fin 1) ℂ ↦ X 0 0) h1
  rw [hmat]
  congr 1
  simp only [Matrix.mul_apply, R, conjTranspose_apply, Matrix.of_apply, star_star, dotProduct,
    mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The adjugate of a complex positive-definite matrix is positive definite. -/
theorem posDef_adjugate {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosDef) :
    M.adjugate.PosDef := by
  have hunit := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.nonsing_inv_apply M hunit, smul_smul, IsUnit.mul_val_inv hunit, one_smul]
  exact hadj ▸ hM.inv.smul hM.det_pos

private lemma missing_case_T2_det_ne_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {p θ : ℝ} {lam : ℂ} {b : m → ℂ} {D : Matrix m m ℂ}
    (hb : b ≠ 0) (hPD : (pedalMatrix p θ D).PosDef) :
    0 < (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b).re ∧
      (pedalMatrix p θ (blockUpperMatrix lam b D)).det ≠
        (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det := by
  have hpos : 0 < (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b).re :=
    (posDef_adjugate hPD).re_dotProduct_pos hb
  refine ⟨hpos, fun heq ↦ ?_⟩
  have hdet := det_pedalMatrix_blockUpperMatrix p θ lam b D
  rw [heq] at hdet
  have hzero : (1 / 4 : ℂ) * (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b) = 0 :=
    sub_eq_self.mp hdet.symm
  rcases mul_eq_zero.mp hzero with hquarter | hdot
  · norm_num at hquarter
  · rw [hdot, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- Positivity of `pedalMatrix p θ D` is equivalent to strict positivity of `pedalCoord p θ` on
`D.numericalRange`: $p(D) > 0 \iff \forall w \in W(D),\, p(w) > 0$. -/
theorem posDef_pedalMatrix_iff_forall_numericalRange {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (p θ : ℝ) (D : Matrix m m ℂ) :
    (pedalMatrix p θ D).PosDef ↔ ∀ w ∈ D.numericalRange, 0 < pedalCoord p θ w := by
  let M : Matrix m m ℂ := pedalMatrix p θ D
  have hM : M.IsHermitian := isHermitian_pedalMatrix p θ D
  rw [hM.posDef_iff_eigenvalues_pos]
  constructor
  · intro hpos w hw
    have hmem : (pedalCoord p θ w : ℂ) ∈ M.numericalRange := by
      rw [numericalRange_pedalMatrix]
      exact ⟨w, hw, rfl⟩
    rw [numericalRange_eq_Icc_of_isHermitian hM] at hmem
    obtain ⟨r, ⟨hr_lo, _⟩, hr_eq⟩ := hmem
    have hr : r = pedalCoord p θ w := Complex.ofReal_injective hr_eq
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min hM.eigenvalues
    have hinf : ⨅ i, hM.eigenvalues i = hM.eigenvalues i₀ :=
      le_antisymm (ciInf_le (Finite.bddBelow_range _) i₀) (le_ciInf hi₀)
    linarith [hpos i₀]
  · intro hpos i
    have hmem : (hM.eigenvalues i : ℂ) ∈ M.numericalRange := by
      rw [numericalRange_eq_Icc_of_isHermitian hM]
      exact ⟨hM.eigenvalues i, ⟨ciInf_le (Finite.bddBelow_range _) i,
        le_ciSup (Finite.bddAbove_range _) i⟩, rfl⟩
    rw [numericalRange_pedalMatrix] at hmem
    obtain ⟨w, hw, hw_eq⟩ := hmem
    rw [← Complex.ofReal_injective hw_eq]
    exact hpos w hw

/-- Sharp determinant-inequality equivalence for `blockUpperMatrix`:
$\det(p(A)) \ne p(\lambda)\det(p(D)) \iff b^* \mathrm{adj}(p(D)) b \ne 0$. -/
theorem det_pedalMatrix_blockUpperMatrix_ne_iff {m : Type*} [Fintype m] [DecidableEq m]
    (p θ : ℝ) (lam : ℂ) (b : m → ℂ) (D : Matrix m m ℂ) :
    (pedalMatrix p θ (blockUpperMatrix lam b D)).det ≠
        (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det ↔
      star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b ≠ 0 := by
  rw [det_pedalMatrix_blockUpperMatrix]
  constructor
  · intro hne hzero
    exact hne (by rw [hzero, mul_zero, sub_zero])
  · intro hne heq
    have hzero : (1 / 4 : ℂ) * (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b) = 0 :=
      sub_eq_self.mp heq
    rcases mul_eq_zero.mp hzero with hquarter | hdot
    · norm_num at hquarter
    · exact hne hdot

/-- **Missing case of Theorem T2 (L2074–2095, repaired with strict separation)**:
under the full paper setup with `c ≠ 0`, `lam = (c^* D c) / (c^* c)`, `b = (lam I - D) c ≠ 0`,
and strict separation `∀ w ∈ D.numericalRange, 0 < pedalCoord p θ w`, `lam` is a secondary value
of `blockUpperMatrix lam b D`, `pedalMatrix p θ D` is positive definite,
$0 < \mathrm{Re}(b^* \mathrm{adj}(p(D)) b)$, and $\det(p(A)) \ne p(\lambda)\det(p(D))$. -/
theorem missing_case_T2_det_ne {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p θ : ℝ} {lam : ℂ} {b c : m → ℂ} {D : Matrix m m ℂ}
    (hc : c ≠ 0) (hlam : lam = (star c ⬝ᵥ D *ᵥ c) / (star c ⬝ᵥ c))
    (hb : b = (lam • (1 : Matrix m m ℂ) - D) *ᵥ c)
    (hb_ne : b ≠ 0) (hsep : ∀ w ∈ D.numericalRange, 0 < pedalCoord p θ w) :
    IsSecondaryValue (blockUpperMatrix lam b D) lam ∧
      (pedalMatrix p θ D).PosDef ∧
      0 < (star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b).re ∧
      (pedalMatrix p θ (blockUpperMatrix lam b D)).det ≠
        (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det := by
  have hsec := missing_case_T2_secondaryValue hc hlam hb
  have hPD : (pedalMatrix p θ D).PosDef :=
    (posDef_pedalMatrix_iff_forall_numericalRange p θ D).mpr hsep
  have hdet := missing_case_T2_det_ne_of_posDef (lam := lam) hb_ne hPD
  exact ⟨hsec, hPD, hdet.1, hdet.2⟩

/-- **Case-1 erratum disproof for §5 "Missing case of Theorem T2" (L2088, L2094)**:
taking `D = diag(0, 1, 2)`, `c = (0, 1, 1)`, `lam = 3/2`, `b = (lam I - D) c = (0, 1/2, -1/2)`,
and the supporting line `(p, θ) = (0, -π/2)` tangent to `∂W(A)` at `0`, every setup hypothesis
and supporting-line condition holds simultaneously (`IsSecondaryValue A lam`, `p(A) ≥ 0`,
`det(p(A)) = 0`, `0 ∈ ∂W(A)`, `p(0) = 0`), while `p(D)` fails to be positive definite,
`b^* adj(p(D)) b = 0`, and `det(p(A)) = p(lam) det(p(D))`. -/
theorem missing_case_T2_supportLine_disproof :
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(0 : ℂ), 1, 2]
    let c : Fin 3 → ℂ := ![(0 : ℂ), 1, 1]
    let lam : ℂ := (3 / 2 : ℂ)
    let b : Fin 3 → ℂ := (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - D) *ᵥ c
    let A := blockUpperMatrix lam b D
    let p : ℝ := 0
    let θ : ℝ := -Real.pi / 2
    c ≠ 0 ∧
      lam = (star c ⬝ᵥ D *ᵥ c) / (star c ⬝ᵥ c) ∧
      b = (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) - D) *ᵥ c ∧
      b ≠ 0 ∧
      IsSecondaryValue A lam ∧
      (pedalMatrix p θ A).PosSemidef ∧
      (pedalMatrix p θ A).det = 0 ∧
      0 ∈ frontier A.numericalRange ∧
      pedalCoord p θ 0 = 0 ∧
      ¬ (pedalMatrix p θ D).PosDef ∧
      star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b = 0 ∧
      (pedalMatrix p θ A).det = (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det := by
  intro D c lam b A p θ
  have hc : c ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [c] at h1
  have hlam : lam = (star c ⬝ᵥ D *ᵥ c) / (star c ⬝ᵥ c) := by
    simp [dotProduct, mulVec, D, c, Fin.sum_univ_three]
    norm_num [lam]
  have hb0 : b 0 = 0 := by
    simp [b, lam, D, c, mulVec, dotProduct, Fin.sum_univ_three]
  have hb1 : b 1 = 1 / 2 := by
    simp [b, lam, D, c, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hb2 : b 2 = -(1 / 2) := by
    simp [b, lam, D, c, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hb_ne : b ≠ 0 := by
    intro h0
    rw [h0, Pi.zero_apply] at hb1
    norm_num at hb1
  have hsec : IsSecondaryValue A lam := missing_case_T2_secondaryValue hc hlam rfl
  have hcos : Real.cos θ = 0 := by
    rw [show θ = -(Real.pi / 2) by dsimp only [θ]; ring, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin θ = -1 := by
    rw [show θ = -(Real.pi / 2) by dsimp only [θ]; ring, Real.sin_neg, Real.sin_pi_div_two]
  have hcoord (z : ℂ) : pedalCoord p θ z = z.re := by
    rw [pedalCoord_def, hcos, hsin]
    simp [p]
  have hpedal_A : pedalMatrix p θ A = realPartMatrix A := by
    rw [pedalMatrix_eq_realPart_imagPart, hcos, hsin]
    simp [p]
  have hpedal_D : pedalMatrix p θ D = Matrix.diagonal ![(0 : ℂ), 1, 2] := by
    dsimp only [D]
    rw [pedalMatrix_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      match i with
      | 0 => simp [hcoord]
      | 1 => simp [hcoord]
      | 2 => simp [hcoord]
    · simp [hij]
  have hnotPD : ¬ (pedalMatrix p θ D).PosDef := by
    intro hPD
    have h0 : (0 : ℂ) < (pedalMatrix p θ D) 0 0 := hPD.diag_pos
    rw [hpedal_D] at h0
    simp at h0
  have hadj_b : star b ⬝ᵥ (pedalMatrix p θ D).adjugate *ᵥ b = 0 := by
    rw [hpedal_D, Matrix.adjugate_diagonal]
    have hp1 : (∏ x ∈ Finset.univ.erase (1 : Fin 3), ![(0 : ℂ), 1, 2] x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 0⟩) rfl
    have hp2 : (∏ x ∈ Finset.univ.erase (2 : Fin 3), ![(0 : ℂ), 1, 2] x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 0⟩) rfl
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, hb0, hp1, hp2]
  have hdet_D : (pedalMatrix p θ D).det = 0 := by
    rw [hpedal_D, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) rfl
  have hdet_A : (pedalMatrix p θ A).det = 0 := by
    rw [det_pedalMatrix_blockUpperMatrix, hdet_D, hadj_b]
    ring
  have hdet_eq : (pedalMatrix p θ A).det =
      (pedalCoord p θ lam : ℂ) * (pedalMatrix p θ D).det := by
    rw [hdet_A, hdet_D, mul_zero]
  have hPSD : (pedalMatrix p θ A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_pedalMatrix p θ A, fun x ↦ ?_⟩
    rw [hpedal_A, realPartMatrix_def]
    let u0 : ℂ := x (Sum.inl 0)
    let v1 : ℂ := x (Sum.inr 1)
    let v2 : ℂ := x (Sum.inr 2)
    have hstar_xA : star x ⬝ᵥ A *ᵥ x =
        (3 / 2 : ℂ) * (star u0 * u0) + (1 / 2 : ℂ) * (star u0 * v1) -
          (1 / 2 : ℂ) * (star u0 * v2) + star v1 * v1 + 2 * (star v2 * v2) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
        Pi.star_apply, A, blockUpperMatrix_inl_inl, blockUpperMatrix_inl_inr,
        blockUpperMatrix_inr_inl, blockUpperMatrix_inr_inr, D, Matrix.diagonal_apply, Fin.isValue,
        hb0, hb1, hb2, lam, u0, v1, v2]
      norm_num
      ring
    have hstar_xAH : star x ⬝ᵥ Aᴴ *ᵥ x =
        (3 / 2 : ℂ) * (star u0 * u0) + (1 / 2 : ℂ) * (star v1 * u0) -
          (1 / 2 : ℂ) * (star v2 * u0) + star v1 * v1 + 2 * (star v2 * v2) := by
      have hcomm : star x ⬝ᵥ Aᴴ *ᵥ x = star (star x ⬝ᵥ A *ᵥ x) := by
        simp only [dotProduct, mulVec, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
          star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm, hstar_xA]
      simp only [star_add, star_sub, star_mul', star_star, star_div₀]
      norm_num
      ring
    have hquad : star x ⬝ᵥ ((1 / 2 : ℂ) • (A + Aᴴ)) *ᵥ x =
        ((45 / 32 : ℝ) : ℂ) * (star u0 * u0) +
          star (v1 + (1 / 4 : ℂ) * u0) * (v1 + (1 / 4 : ℂ) * u0) +
          ((2 : ℝ) : ℂ) * (star (v2 - (1 / 8 : ℂ) * u0) * (v2 - (1 / 8 : ℂ) * u0)) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul,
        hstar_xA, hstar_xAH]
      simp only [star_add, star_sub, star_mul', star_div₀]
      norm_num
      ring
    rw [hquad]
    refine add_nonneg (add_nonneg ?_ (star_mul_self_nonneg _)) ?_
    · exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩) (star_mul_self_nonneg _)
    · exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩) (star_mul_self_nonneg _)
  have hge : ∀ w ∈ A.numericalRange, 0 ≤ pedalCoord p θ w :=
    (posSemidef_pedalMatrix_iff_forall_numericalRange p θ A).mp hPSD
  have h0_mem : (0 : ℂ) ∈ A.numericalRange := by
    have hdiag : A (Sum.inr 0) (Sum.inr 0) = 0 := by simp [A, D]
    exact hdiag ▸ Matrix.diag_mem_numericalRange A (Sum.inr 0)
  have h0_fr : (0 : ℂ) ∈ frontier A.numericalRange :=
    mem_frontier_numericalRange_of_supporting_line hge h0_mem (pedalCoord_zero p θ)
  exact ⟨hc, hlam, rfl, hb_ne, hsec, hPSD, hdet_A, h0_fr, pedalCoord_zero p θ,
    hnotPD, hadj_b, hdet_eq⟩

end Papers.arxiv_2410_03744
