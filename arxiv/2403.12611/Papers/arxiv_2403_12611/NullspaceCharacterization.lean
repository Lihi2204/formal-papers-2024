module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v1), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2403_12611.MoccaAndSense

import Mathlib.LinearAlgebra.Vandermonde

/-!
# MOCCA Nullspace Characterization and Support-Matrix Full-Rank Criteria

Characterization of the nullspace of the full-grid MOCCA calibration matrix $\mathbf{A}_N$ in
terms of bivariate Laurent polynomials and sufficient support conditions for full column rank of
the support-restricted Fourier-Vandermonde matrix $\mathbf{V}_{\mathbf{m}}$:

1. **Image support, Fourier-Vandermonde matrix, Laurent polynomials, and boundary degree**:
   nonzero image support $S_N(\mathbf{m}) \subseteq \Lambda_N$ (`imageSupport`), support-restricted
   Fourier matrix $\mathbf{V}_{\mathbf{m}} = (\omega_N^{-n \cdot \ell})_{n \in S_N(\mathbf{m}),
   \ell \in \Lambda_{2L-1}}$ (`supportFourierMatrix`) with full-column-rank injectivity
   characterization, bivariate Laurent polynomial evaluation $c(z_1, z_2)$ (`laurentEval2D`) linked
   to `coilSensitivity`, and the four-edge boundary nonvanishing condition for full Laurent degree
   $2L - 2$ (`hasFullLaurentDegree`).
2. **Bivariate Laurent convolution and nullspace cross-polynomial equations**: non-periodic
   two-dimensional coefficient convolution `convCoeff2D` into $\Lambda_{2L-1}$, exact multiplication
   of Laurent polynomials on $(\mathbb{C} \setminus \{0\})^2$, and the necessary and sufficient
   cross-polynomial relation $c^{(j)}(\mathbf{z}) \sum_{\ell \ne j} v^{(\ell)}(\mathbf{z}) =
   v^{(j)}(\mathbf{z}) \sum_{\ell \ne j} c^{(\ell)}(\mathbf{z})$ for nullspace vectors of
   $\mathbf{A}_N$ under full column rank of $\mathbf{V}_{\mathbf{m}}$
   (`laurentEval2D_mul_sum_eq_of_moccaMatrix_ker`,
   `moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq`).
3. **Sufficient support criteria for full rank of $\mathbf{V}_{\mathbf{m}}$**: nonvanishing of
   $m_n \ne 0$ on the centered subgrid $\Lambda_{2L-1}$ implies
   $\mathrm{rank}(\mathbf{V}_{\mathbf{m}}) = (2L - 1)^2$
   (`rank_supportFourierMatrix_of_acsSubgrid`), and if one index $n_0 \in \Lambda_{2L-1}$ vanishes
   while a coset-shifted index $n_0' = n_0 + (2L - 1)\nu \in \Lambda_N$ satisfies $m_{n_0'} \ne 0$,
   full column rank still holds (`rank_supportFourierMatrix_of_single_zero_coset`).

## Main declarations

- `Papers.«arxiv-2403.12611».imageSupport`,
  `Papers.«arxiv-2403.12611».supportFourierMatrix`,
  `Papers.«arxiv-2403.12611».rank_supportFourierMatrix_eq_iff_mulVec_injective`,
  `Papers.«arxiv-2403.12611».laurentEval2D`,
  `Papers.«arxiv-2403.12611».coilSensitivity_eq_laurentEval2D`,
  `Papers.«arxiv-2403.12611».hasFullLaurentDegree`,
  `Papers.«arxiv-2403.12611».hasFullLaurentDegree_iff_exists`,
  `Papers.«arxiv-2403.12611».ne_zero_of_hasFullLaurentDegree`.
- `Papers.«arxiv-2403.12611».convCoeff2D`,
  `Papers.«arxiv-2403.12611».laurentEval2D_mul_eq_convCoeff2D`,
  `Papers.«arxiv-2403.12611».laurentEval2D_mul_sum_eq_of_moccaMatrix_ker`,
  `Papers.«arxiv-2403.12611».moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq`.
- `Papers.«arxiv-2403.12611».finEquivGrid1D`,
  `Papers.«arxiv-2403.12611».rank_supportFourierMatrix_of_acsSubgrid`,
  `Papers.«arxiv-2403.12611».rank_supportFourierMatrix_of_single_zero_coset`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 4.1 (`\label{sec:ana1}`), equations (`\label{sm}`),
  (`\label{bound}`): `Papers.«arxiv-2403.12611».imageSupport`,
  `Papers.«arxiv-2403.12611».laurentEval2D`,
  `Papers.«arxiv-2403.12611».coilSensitivity_eq_laurentEval2D`,
  `Papers.«arxiv-2403.12611».hasFullLaurentDegree`.
- `Parallel-MRItrig_new.tex` Section 4.1, Lemma 4.1 (`\label{lemma1}`), equation (`\label{lau}`):
  `Papers.«arxiv-2403.12611».supportFourierMatrix`,
  `Papers.«arxiv-2403.12611».laurentEval2D_mul_sum_eq_of_moccaMatrix_ker`,
  `Papers.«arxiv-2403.12611».moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq`.
- `Parallel-MRItrig_new.tex` Section 4.1, Remark 4.3:
  `Papers.«arxiv-2403.12611».rank_supportFourierMatrix_of_acsSubgrid`,
  `Papers.«arxiv-2403.12611».rank_supportFourierMatrix_of_single_zero_coset`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2403_12611

/-! ### 1. Image Support, Support-Restricted Fourier Matrix, and Laurent Polynomials -/

section SupportAndLaurent

/-- Index set $S_N(\mathbf{m}) = \{n \in \Lambda_N : m_n \ne 0\}$ of nonzero pixels of a
discretized magnetization image $\mathbf{m}$ on `Grid2D N`. -/
noncomputable def imageSupport {N : ℕ} (m : Grid2D N → ℂ) : Finset (Grid2D N) :=
  by classical exact Finset.univ.filter fun n ↦ m n ≠ 0

lemma imageSupport_def {N : ℕ} (m : Grid2D N → ℂ) :
    imageSupport m = by classical exact Finset.univ.filter fun n ↦ m n ≠ 0 := by rfl

@[simp, grind =] lemma mem_imageSupport {N : ℕ} {m : Grid2D N → ℂ} {n : Grid2D N} :
    n ∈ imageSupport m ↔ m n ≠ 0 := by
  classical
  simp [imageSupport]

/-- Support-restricted Vandermonde-Fourier matrix
$\mathbf{V}_{\mathbf{m}} = (\omega_N^{-n \cdot \ell})$ indexed by
$n \in S_N(\mathbf{m})$ and $\ell \in \Lambda_{2L-1}$. -/
noncomputable def supportFourierMatrix {N : ℕ} (m : Grid2D N → ℂ) (L : ℕ) :
    Matrix ↥(imageSupport m) (Grid2D (2 * L - 1)) ℂ :=
  Matrix.of fun n l ↦ (dftOmega N) ^ (-((n.1.1 : ℤ) * (l.1 : ℤ) + (n.1.2 : ℤ) * (l.2 : ℤ)))

lemma supportFourierMatrix_def {N : ℕ} (m : Grid2D N → ℂ) (L : ℕ) :
    supportFourierMatrix m L = Matrix.of fun (n : ↥(imageSupport m)) (l : Grid2D (2 * L - 1)) ↦
      (dftOmega N) ^ (-((n.1.1 : ℤ) * (l.1 : ℤ) + (n.1.2 : ℤ) * (l.2 : ℤ))) := by rfl

@[simp, grind =] lemma supportFourierMatrix_apply {N : ℕ} (m : Grid2D N → ℂ) (L : ℕ)
    (n : ↥(imageSupport m)) (l : Grid2D (2 * L - 1)) :
    supportFourierMatrix m L n l =
      (dftOmega N) ^ (-((n.1.1 : ℤ) * (l.1 : ℤ) + (n.1.2 : ℤ) * (l.2 : ℤ))) := by rfl

/-- The support-restricted Fourier matrix `supportFourierMatrix m L` has full column rank
$(2L - 1)^2$ if and only if its matrix-vector multiplication map is injective. -/
theorem rank_supportFourierMatrix_eq_iff_mulVec_injective {N : ℕ} (m : Grid2D N → ℂ) (L : ℕ) :
    Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2 ↔
      Function.Injective (supportFourierMatrix m L).mulVec := by
  let f := (supportFourierMatrix m L).mulVecLin
  have hrn : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
      (2 * L - 1) ^ 2 := by
    have h := f.finrank_range_add_finrank_ker
    rwa [Module.finrank_fintype_fun_eq_card, card_grid2D] at h
  have hker : Module.finrank ℂ (LinearMap.ker f) = 0 ↔ Function.Injective f := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  change Module.finrank ℂ (LinearMap.range f) = (2 * L - 1) ^ 2 ↔
    Function.Injective (supportFourierMatrix m L).mulVec
  have hfun : (f : (Grid2D (2 * L - 1) → ℂ) → _) = (supportFourierMatrix m L).mulVec := rfl
  rw [← hfun, ← hker]
  omega

/-- Evaluation $c(z_1, z_2) = \sum_{r \in \Lambda_L} c_r z_1^{r_1} z_2^{r_2}$ of the bivariate
Laurent polynomial associated with coefficients $c$ on `Grid2D L`. -/
noncomputable def laurentEval2D {L : ℕ} (c : Grid2D L → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ r : Grid2D L, c r * z₁ ^ (r.1 : ℤ) * z₂ ^ (r.2 : ℤ)

lemma laurentEval2D_def {L : ℕ} (c : Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    laurentEval2D c z₁ z₂ = ∑ r : Grid2D L, c r * z₁ ^ (r.1 : ℤ) * z₂ ^ (r.2 : ℤ) := by rfl

@[simp, grind =] lemma laurentEval2D_zero (L : ℕ) (z₁ z₂ : ℂ) :
    laurentEval2D (0 : Grid2D L → ℂ) z₁ z₂ = 0 := by
  simp [laurentEval2D_def]

@[simp, grind =] lemma laurentEval2D_add {L : ℕ} (c d : Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    laurentEval2D (c + d) z₁ z₂ = laurentEval2D c z₁ z₂ + laurentEval2D d z₁ z₂ := by
  simp only [laurentEval2D_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp, grind =] lemma laurentEval2D_sub {L : ℕ} (c d : Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    laurentEval2D (c - d) z₁ z₂ = laurentEval2D c z₁ z₂ - laurentEval2D d z₁ z₂ := by
  simp only [laurentEval2D_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] lemma laurentEval2D_smul {L : ℕ} (μ : ℂ) (c : Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    laurentEval2D (μ • c) z₁ z₂ = μ * laurentEval2D c z₁ z₂ := by
  rw [laurentEval2D_def, laurentEval2D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma laurentEval2D_sum {ι : Type*} {L : ℕ} (s : Finset ι) (c : ι → Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    laurentEval2D (∑ i ∈ s, c i) z₁ z₂ = ∑ i ∈ s, laurentEval2D (c i) z₁ z₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, laurentEval2D_add, ih, Finset.sum_insert ha]

/-- Evaluating `coilSensitivity c` at pixel $n \in \Lambda_N$ coincides with evaluating the
bivariate Laurent polynomial `laurentEval2D c` at $(\omega_N^{-n_1}, \omega_N^{-n_2})$. -/
theorem coilSensitivity_eq_laurentEval2D {N L : ℕ} (c : Grid2D L → ℂ) (n : Grid2D N) :
    coilSensitivity (N := N) c n =
      laurentEval2D c ((dftOmega N) ^ (-(n.1 : ℤ))) ((dftOmega N) ^ (-(n.2 : ℤ))) := by
  rw [coilSensitivity_apply, laurentEval2D_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc, ← zpow_add₀ (dftOmega_ne_zero N)]
  ring_nf

/-- Boundary nonvanishing condition ensuring that a bivariate Laurent polynomial on `Grid2D L`
attains full degree $2L - 2$, i.e., has nonzero $\ell^1$-norm along each of the four boundary
edges of $\Lambda_L$. -/
def hasFullLaurentDegree {L : ℕ} (c : Grid2D L → ℂ) : Prop :=
  (∑ r : Grid2D L, if (r.1 : ℤ) = (L : ℤ) / 2 then ‖c r‖ else 0) > 0 ∧
    (∑ r : Grid2D L, if (r.1 : ℤ) = -((L : ℤ) / 2) then ‖c r‖ else 0) > 0 ∧
    (∑ r : Grid2D L, if (r.2 : ℤ) = (L : ℤ) / 2 then ‖c r‖ else 0) > 0 ∧
    (∑ r : Grid2D L, if (r.2 : ℤ) = -((L : ℤ) / 2) then ‖c r‖ else 0) > 0

lemma hasFullLaurentDegree_def {L : ℕ} (c : Grid2D L → ℂ) :
    hasFullLaurentDegree c =
      ((∑ r : Grid2D L, if (r.1 : ℤ) = (L : ℤ) / 2 then ‖c r‖ else 0) > 0 ∧
        (∑ r : Grid2D L, if (r.1 : ℤ) = -((L : ℤ) / 2) then ‖c r‖ else 0) > 0 ∧
        (∑ r : Grid2D L, if (r.2 : ℤ) = (L : ℤ) / 2 then ‖c r‖ else 0) > 0 ∧
        (∑ r : Grid2D L, if (r.2 : ℤ) = -((L : ℤ) / 2) then ‖c r‖ else 0) > 0) := by rfl

private lemma sum_ite_norm_pos_iff {L : ℕ} (c : Grid2D L → ℂ) (P : Grid2D L → Prop)
    [DecidablePred P] :
    (∑ r : Grid2D L, if P r then ‖c r‖ else 0) > 0 ↔ ∃ r : Grid2D L, P r ∧ c r ≠ 0 := by
  constructor
  · intro hpos
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    by_cases hP : P r
    · simp only [hP, ↓reduceIte, norm_ne_zero_iff] at hr
      exact ⟨r, hP, hr⟩
    · simp [hP] at hr
  · rintro ⟨r, hP, hcr⟩
    have hr_pos : 0 < (if P r then ‖c r‖ else 0) := by
      simp only [hP, ↓reduceIte, norm_pos_iff]
      exact hcr
    exact lt_of_lt_of_le hr_pos
      (Finset.single_le_sum (f := fun x : Grid2D L ↦ if P x then ‖c x‖ else 0)
        (fun x _ ↦ by by_cases hx : P x <;> simp [hx]) (Finset.mem_univ r))

/-- Existential characterization of `hasFullLaurentDegree`: each of the four boundary lines
$r_1 = \lfloor L/2 \rfloor$, $r_1 = -\lfloor L/2 \rfloor$, $r_2 = \lfloor L/2 \rfloor$, and
$r_2 = -\lfloor L/2 \rfloor$ in `Grid2D L` carries at least one nonzero coefficient of $c$. -/
@[simp, grind =] theorem hasFullLaurentDegree_iff_exists {L : ℕ} (c : Grid2D L → ℂ) :
    hasFullLaurentDegree c ↔
      (∃ r : Grid2D L, (r.1 : ℤ) = (L : ℤ) / 2 ∧ c r ≠ 0) ∧
        (∃ r : Grid2D L, (r.1 : ℤ) = -((L : ℤ) / 2) ∧ c r ≠ 0) ∧
        (∃ r : Grid2D L, (r.2 : ℤ) = (L : ℤ) / 2 ∧ c r ≠ 0) ∧
        (∃ r : Grid2D L, (r.2 : ℤ) = -((L : ℤ) / 2) ∧ c r ≠ 0) := by
  rw [hasFullLaurentDegree_def, sum_ite_norm_pos_iff, sum_ite_norm_pos_iff,
    sum_ite_norm_pos_iff, sum_ite_norm_pos_iff]

/-- Any coefficient array satisfying `hasFullLaurentDegree` is nonzero. -/
theorem ne_zero_of_hasFullLaurentDegree {L : ℕ} {c : Grid2D L → ℂ}
    (hc : hasFullLaurentDegree c) : c ≠ 0 := by
  obtain ⟨⟨r, _, hr⟩, -⟩ := (hasFullLaurentDegree_iff_exists c).mp hc
  intro hzero
  exact hr (by simp [hzero])

end SupportAndLaurent

/-! ### 2. Bivariate Laurent Convolution and Nullspace Cross-Polynomial Relation -/

section NullspaceCharacterization

/-- Non-periodic two-dimensional discrete convolution of coefficient arrays on `Grid2D L` into
`Grid2D (2 * L - 1)`, representing the coefficients of the product of two bivariate Laurent
polynomials supported on $\Lambda_L$. -/
noncomputable def convCoeff2D {L : ℕ} (a b : Grid2D L → ℂ) : Grid2D (2 * L - 1) → ℂ :=
  fun l ↦ ∑ p : Grid2D L × Grid2D L,
    if (p.1.1 : ℤ) + (p.2.1 : ℤ) = (l.1 : ℤ) ∧ (p.1.2 : ℤ) + (p.2.2 : ℤ) = (l.2 : ℤ)
    then a p.1 * b p.2 else 0

lemma convCoeff2D_def {L : ℕ} (a b : Grid2D L → ℂ) :
    convCoeff2D a b = fun l ↦ ∑ p : Grid2D L × Grid2D L,
      if (p.1.1 : ℤ) + (p.2.1 : ℤ) = (l.1 : ℤ) ∧ (p.1.2 : ℤ) + (p.2.2 : ℤ) = (l.2 : ℤ)
      then a p.1 * b p.2 else 0 := by rfl

@[simp, grind =] lemma convCoeff2D_apply {L : ℕ} (a b : Grid2D L → ℂ) (l : Grid2D (2 * L - 1)) :
    convCoeff2D a b l = ∑ p : Grid2D L × Grid2D L,
      if (p.1.1 : ℤ) + (p.2.1 : ℤ) = (l.1 : ℤ) ∧ (p.1.2 : ℤ) + (p.2.2 : ℤ) = (l.2 : ℤ)
      then a p.1 * b p.2 else 0 := by rfl

/-- For odd $L$ and nonzero $z_1, z_2 \in \mathbb{C}$, the product of two bivariate Laurent
polynomials on `Grid2D L` equals the Laurent polynomial on `Grid2D (2 * L - 1)` with convolved
coefficients `convCoeff2D a b`. -/
theorem laurentEval2D_mul_eq_convCoeff2D {L : ℕ} (hL : Odd L) (a b : Grid2D L → ℂ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    laurentEval2D a z₁ z₂ * laurentEval2D b z₁ z₂ = laurentEval2D (convCoeff2D a b) z₁ z₂ := by
  rw [laurentEval2D_def, laurentEval2D_def, laurentEval2D_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsum_mem : ∀ p : Grid2D L × Grid2D L,
      ((p.1.1 : ℤ) + (p.2.1 : ℤ), (p.1.2 : ℤ) + (p.2.2 : ℤ)) ∈ centeredGrid2D (2 * L - 1) := by
    intro p
    have hp1 : ((p.1.1 : ℤ), (p.1.2 : ℤ)) ∈ centeredGrid2D L :=
      mem_centeredGrid2D.mpr ⟨p.1.1.2, p.1.2.2⟩
    have hp2 : ((p.2.1 : ℤ), (p.2.2 : ℤ)) ∈ centeredGrid2D L :=
      mem_centeredGrid2D.mpr ⟨p.2.1.2, p.2.2.2⟩
    have h2L : L + L - 1 = 2 * L - 1 := by omega
    simpa [h2L] using add_mem_centeredGrid2D_of_odd hL hp1 hp2
  have hrhs : (∑ l : Grid2D (2 * L - 1), convCoeff2D a b l * z₁ ^ (l.1 : ℤ) * z₂ ^ (l.2 : ℤ)) =
      ∑ r₁ : Grid2D L, ∑ r₂ : Grid2D L, ∑ l : Grid2D (2 * L - 1),
        (if (r₁.1 : ℤ) + (r₂.1 : ℤ) = (l.1 : ℤ) ∧ (r₁.2 : ℤ) + (r₂.2 : ℤ) = (l.2 : ℤ)
          then a r₁ * b r₂ else 0) * z₁ ^ (l.1 : ℤ) * z₂ ^ (l.2 : ℤ) := by
    simp_rw [convCoeff2D_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type (α₁ := Grid2D L) (α₂ := Grid2D L)]
  rw [hrhs]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hmem := mem_centeredGrid2D.mp (hsum_mem (r₁, r₂))
  let lp : Grid2D (2 * L - 1) := (⟨(r₁.1 : ℤ) + (r₂.1 : ℤ), hmem.1⟩,
    ⟨(r₁.2 : ℤ) + (r₂.2 : ℤ), hmem.2⟩)
  have hiff : ∀ l : Grid2D (2 * L - 1),
      ((r₁.1 : ℤ) + (r₂.1 : ℤ) = (l.1 : ℤ) ∧ (r₁.2 : ℤ) + (r₂.2 : ℤ) = (l.2 : ℤ)) ↔
        l = lp := fun l ↦
    ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm),
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  simp_rw [hiff, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ lp]
  simp only [Finset.mem_univ, ↓reduceIte, lp, zpow_add₀ hz₁, zpow_add₀ hz₂]; ring

private lemma supportFourierMatrix_mulVec_apply {N L : ℕ} (m : Grid2D N → ℂ)
    (d : Grid2D (2 * L - 1) → ℂ) (n : ↥(imageSupport m)) :
    (supportFourierMatrix m L *ᵥ d) n =
      laurentEval2D d ((dftOmega N) ^ (-(n.1.1 : ℤ))) ((dftOmega N) ^ (-(n.1.2 : ℤ))) := by
  rw [Matrix.mulVec, dotProduct, laurentEval2D_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [supportFourierMatrix_apply, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc,
    ← zpow_add₀ (dftOmega_ne_zero N)]
  ring_nf

private lemma moccaMatrix_mulVec_uncurry_eq_zero_iff {N Nc L : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c v : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j)) :
    moccaMatrix N N L y *ᵥ Function.uncurry v = 0 ↔
      ∀ j : Fin Nc, ∀ n : Grid2D N,
        m n * (coilSensitivity (N := N) (c j) n *
            (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (v l) n) -
          coilSensitivity (N := N) (v j) n *
            (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (c l) n)) = 0 := by
  have hblock : ∀ j l : Fin Nc,
      dataBlockMatrix N N L (y j) *ᵥ v l =
        centeredDFT2D N *ᵥ (m * coilSensitivity (N := N) (c j) * coilSensitivity (N := N) (v l)) :=
    fun j l ↦ by rw [hy j, hs j, kSpaceData_def, dataBlockMatrix_centeredDFT2D_mulVec]
  have hrow : ∀ j : Fin Nc,
      (fun ν ↦ (moccaMatrix N N L y *ᵥ Function.uncurry v) (j, ν)) =
        centeredDFT2D N *ᵥ fun n ↦
          m n * (coilSensitivity (N := N) (c j) n *
              (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (v l) n) -
            coilSensitivity (N := N) (v j) n *
              (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (c l) n)) := by
    intro j
    funext ν
    rw [moccaMatrix_mulVec_apply]
    have hsum_dft : ∀ (s' : Finset (Fin Nc)) (f : Fin Nc → Grid2D N → ℂ),
        (∑ l ∈ s', (centeredDFT2D N *ᵥ f l) ν) =
          (centeredDFT2D N *ᵥ fun n ↦ ∑ l ∈ s', f l n) ν := by
      intro s' f
      classical
      induction s' using Finset.induction_on with
      | empty =>
        have hzero : (fun _ : Grid2D N ↦ (0 : ℂ)) = 0 := rfl
        simp [hzero]
      | insert a s' ha ih =>
        have hadd : (fun n ↦ f a n + ∑ l ∈ s', f l n) = f a + fun n ↦ ∑ l ∈ s', f l n := rfl
        simp only [Finset.sum_insert ha, ih, hadd, Matrix.mulVec_add, Pi.add_apply]
    have hterm : ∀ l : Fin Nc,
        (dataBlockMatrix N N L (y j) *ᵥ v l) ν - (dataBlockMatrix N N L (y l) *ᵥ v j) ν =
          (centeredDFT2D N *ᵥ fun n ↦
            m n * (coilSensitivity (N := N) (c j) n * coilSensitivity (N := N) (v l) n -
              coilSensitivity (N := N) (v j) n * coilSensitivity (N := N) (c l) n)) ν := by
      intro l
      change (dataBlockMatrix N N L (y j) *ᵥ v l - dataBlockMatrix N N L (y l) *ᵥ v j) ν = _
      rw [hblock j l, hblock l j, ← Matrix.mulVec_sub]
      congr 2
      funext n
      simp only [Pi.sub_apply, Pi.mul_apply]
      ring
    change (∑ l ∈ Finset.univ.erase j,
      ((dataBlockMatrix N N L (y j) *ᵥ v l) ν - (dataBlockMatrix N N L (y l) *ᵥ v j) ν)) = _
    simp_rw [hterm]
    rw [hsum_dft]
    congr 2
    funext n
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  constructor
  · intro hv j
    have hj : (fun ν ↦ (moccaMatrix N N L y *ᵥ Function.uncurry v) (j, ν)) = 0 :=
      funext fun ν ↦ congrFun hv (j, ν)
    rw [hrow j, centeredDFT2D_mulVec_eq_zero_iff] at hj
    exact fun n ↦ congrFun hj n
  · intro h
    funext ⟨j, ν⟩
    have hj : (fun n ↦ m n * (coilSensitivity (N := N) (c j) n *
          (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (v l) n) -
        coilSensitivity (N := N) (v j) n *
          (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (c l) n))) = 0 :=
      funext (h j)
    have hν := congrFun (hrow j) ν
    rw [hj, Matrix.mulVec_zero] at hν
    exact hν

/-- Every model parameter vector $c$ generating $s^{(j)} = \mathbf{W} c^{(j)}$ and
$y^{(j)} = \mathcal{F}(m \circ s^{(j)})$ lies in the nullspace of the full-grid MOCCA matrix
`moccaMatrix N N L y`, and any vector $v$ satisfying the cross-Laurent polynomial identity on
$(\mathbb{C} \setminus \{0\})^2$ likewise lies in the nullspace. -/
theorem moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq {N Nc L : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c v : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hlau : ∀ j : Fin Nc, ∀ {z₁ z₂ : ℂ}, z₁ ≠ 0 → z₂ ≠ 0 →
      laurentEval2D (c j) z₁ z₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (v l) z₁ z₂) =
        laurentEval2D (v j) z₁ z₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (c l) z₁ z₂)) :
    moccaMatrix N N L y *ᵥ Function.uncurry v = 0 := by
  rw [moccaMatrix_mulVec_uncurry_eq_zero_iff hs hy]
  intro j n
  simp_rw [coilSensitivity_eq_laurentEval2D]
  have hz₁ : (dftOmega N) ^ (-(n.1 : ℤ)) ≠ 0 := zpow_ne_zero _ (dftOmega_ne_zero N)
  have hz₂ : (dftOmega N) ^ (-(n.2 : ℤ)) ≠ 0 := zpow_ne_zero _ (dftOmega_ne_zero N)
  rw [hlau j hz₁ hz₂, sub_self, mul_zero]

/-- If the $k$-space data $y^{(j)} = \mathcal{F}(m \circ s^{(j)})$ with sensitivities
$s^{(j)} = \mathbf{W} c^{(j)}$ satisfy the full-rank support condition
$\mathrm{rank}(\mathbf{V}_{\mathbf{m}}) = (2L - 1)^2$ for odd $L$, then every vector $v$ in the
nullspace of `moccaMatrix N N L y` satisfies the bivariate Laurent polynomial cross-relation
$c^{(j)}(z_1, z_2) \sum_{\ell \ne j} v^{(\ell)}(z_1, z_2) =
v^{(j)}(z_1, z_2) \sum_{\ell \ne j} c^{(\ell)}(z_1, z_2)$ for all nonzero
$z_1, z_2 \in \mathbb{C}$. -/
theorem laurentEval2D_mul_sum_eq_of_moccaMatrix_ker {N Nc L : ℕ} [NeZero N] (hL : Odd L)
    {m : Grid2D N → ℂ} {c v : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hrank : Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2)
    (hv : moccaMatrix N N L y *ᵥ Function.uncurry v = 0)
    (j : Fin Nc) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    laurentEval2D (c j) z₁ z₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (v l) z₁ z₂) =
      laurentEval2D (v j) z₁ z₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (c l) z₁ z₂) := by
  have hinj := (rank_supportFourierMatrix_eq_iff_mulVec_injective m L).mp hrank
  have hgrid := (moccaMatrix_mulVec_uncurry_eq_zero_iff hs hy).mp hv j
  let vSum : Grid2D L → ℂ := ∑ l ∈ Finset.univ.erase j, v l
  let cSum : Grid2D L → ℂ := ∑ l ∈ Finset.univ.erase j, c l
  let diffCoeff : Grid2D (2 * L - 1) → ℂ := convCoeff2D (c j) vSum - convCoeff2D (v j) cSum
  have heval_diff : ∀ {w₁ w₂ : ℂ}, w₁ ≠ 0 → w₂ ≠ 0 →
      laurentEval2D diffCoeff w₁ w₂ =
        laurentEval2D (c j) w₁ w₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (v l) w₁ w₂) -
          laurentEval2D (v j) w₁ w₂ * (∑ l ∈ Finset.univ.erase j, laurentEval2D (c l) w₁ w₂) := by
    intro w₁ w₂ hw₁ hw₂
    rw [laurentEval2D_sub, ← laurentEval2D_mul_eq_convCoeff2D hL _ _ hw₁ hw₂,
      ← laurentEval2D_mul_eq_convCoeff2D hL _ _ hw₁ hw₂, laurentEval2D_sum, laurentEval2D_sum]
  have hmulVec_zero : supportFourierMatrix m L *ᵥ diffCoeff = 0 := by
    funext ⟨n, hn⟩
    have hmn : m n ≠ 0 := mem_imageSupport.mp hn
    have hprod := hgrid n
    have hzero : coilSensitivity (N := N) (c j) n *
          (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (v l) n) -
        coilSensitivity (N := N) (v j) n *
          (∑ l ∈ Finset.univ.erase j, coilSensitivity (N := N) (c l) n) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hmn
    simp_rw [coilSensitivity_eq_laurentEval2D] at hzero
    rw [supportFourierMatrix_mulVec_apply,
      heval_diff (zpow_ne_zero _ (dftOmega_ne_zero N)) (zpow_ne_zero _ (dftOmega_ne_zero N))]
    exact hzero
  have hdiff_zero : diffCoeff = 0 := hinj (hmulVec_zero.trans (Matrix.mulVec_zero _).symm)
  have hval := heval_diff hz₁ hz₂
  rw [hdiff_zero, laurentEval2D_zero] at hval
  exact sub_eq_zero.mp hval.symm

end NullspaceCharacterization

/-! ### 3. Sufficient ACS Support Conditions for Full Rank of $\mathbf{V}_{\mathbf{m}}$ -/

section SupportFullRank

/-- Order-preserving equivalence between `Fin M` and the centered one-dimensional integer grid
`Grid1D M` via $a \mapsto a - \lfloor M / 2 \rfloor$. -/
def finEquivGrid1D (M : ℕ) : Fin M ≃ Grid1D M where
  toFun a := ⟨(a.1 : ℤ) - (M : ℤ) / 2, by rw [mem_centeredGrid1D]; omega⟩
  invFun r := ⟨((r : ℤ) + (M : ℤ) / 2).toNat, by
    have hr := mem_centeredGrid1D.mp r.2
    omega⟩
  left_inv a := by ext; dsimp only; omega
  right_inv r := by apply Subtype.ext; dsimp only; have hr := mem_centeredGrid1D.mp r.2; omega

lemma finEquivGrid1D_def (M : ℕ) (a : Fin M) :
    finEquivGrid1D M a = ⟨(a.1 : ℤ) - (M : ℤ) / 2, by rw [mem_centeredGrid1D]; omega⟩ := by rfl

@[simp, grind =] lemma coe_finEquivGrid1D (M : ℕ) (a : Fin M) :
    ((finEquivGrid1D M a : Grid1D M) : ℤ) = (a.1 : ℤ) - (M : ℤ) / 2 := by rfl

private lemma int_eq_zero_of_mul_abs_lt (M k d : ℤ) (hM : 0 ≤ M) (hd : d = M * k)
    (hlt : |d| < M) : k = 0 := by
  by_contra hk0
  have hge : M ≤ |M * k| := by
    rw [abs_mul, abs_of_nonneg hM]
    exact le_mul_of_one_le_right hM (Int.one_le_abs hk0)
  linarith [hd ▸ hlt]

private lemma dftOmega_neg_finEquivGrid1D_injective {N M : ℕ} [NeZero N] (hMN : M ≤ N) :
    Function.Injective
      (fun j : Fin M ↦ (dftOmega N) ^ (-((finEquivGrid1D M j : Grid1D M) : ℤ))) := by
  intro j₁ j₂ hfj
  have hj₁ : j₁.1 < M := j₁.2
  have hj₂ : j₂.1 < M := j₂.2
  have hdiv : (dftOmega N) ^
      (((finEquivGrid1D M j₂ : Grid1D M) : ℤ) - ((finEquivGrid1D M j₁ : Grid1D M) : ℤ)) = 1 := by
    have hne : (dftOmega N) ^ (-((finEquivGrid1D M j₂ : Grid1D M) : ℤ)) ≠ 0 :=
      zpow_ne_zero _ (dftOmega_ne_zero N)
    rw [show ((finEquivGrid1D M j₂ : Grid1D M) : ℤ) - ((finEquivGrid1D M j₁ : Grid1D M) : ℤ) =
        -((finEquivGrid1D M j₁ : Grid1D M) : ℤ) - (-((finEquivGrid1D M j₂ : Grid1D M) : ℤ))
        by ring,
      zpow_sub₀ (dftOmega_ne_zero N), div_eq_one_iff_eq hne]
    exact hfj
  obtain ⟨k, hk⟩ := dftOmega_zpow_eq_one_iff.mp hdiv
  simp only [coe_finEquivGrid1D] at hk
  have hdiff_eq : (j₂.1 : ℤ) - (j₁.1 : ℤ) = (N : ℤ) * k := by omega
  have hk0 := int_eq_zero_of_mul_abs_lt (N : ℤ) k ((j₂.1 : ℤ) - (j₁.1 : ℤ))
    (Nat.cast_nonneg N) hdiff_eq (by rw [abs_lt]; omega)
  ext
  have hzero_diff : (j₂.1 : ℤ) - (j₁.1 : ℤ) = 0 := by rw [hdiff_eq, hk0, mul_zero]
  omega

private lemma eq_zero_of_dftOmega_sum_grid1D_eq_zero {N M : ℕ} [NeZero N] (hMN : M ≤ N)
    {w : Grid1D M → ℂ}
    (hw : ∀ n₁ : Grid1D M, ∑ l₁ : Grid1D M, (dftOmega N) ^ (-((n₁ : ℤ) * (l₁ : ℤ))) * w l₁ = 0) :
    w = 0 := by
  let f : Fin M → ℂ := fun j ↦ (dftOmega N) ^ (-((finEquivGrid1D M j : Grid1D M) : ℤ))
  have hf_inj : Function.Injective f := dftOmega_neg_finEquivGrid1D_injective hMN
  have hfv : ∀ j : Fin M, (∑ i : Fin M, f j ^ (i : ℕ) * w (finEquivGrid1D M i)) = 0 := by
    intro j
    let n₁ := finEquivGrid1D M j
    have hsum := hw n₁
    rw [← Equiv.sum_comp (finEquivGrid1D M)] at hsum
    have hfactor : (∑ i : Fin M,
          (dftOmega N) ^ (-((n₁ : ℤ) * ((finEquivGrid1D M i : Grid1D M) : ℤ))) *
            w (finEquivGrid1D M i)) =
        (dftOmega N) ^ ((n₁ : ℤ) * ((M : ℤ) / 2)) *
          ∑ i : Fin M, f j ^ (i : ℕ) * w (finEquivGrid1D M i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      dsimp only [f, n₁]
      rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (dftOmega_ne_zero N)]
      simp only [coe_finEquivGrid1D]
      congr 1
      ring
    rw [hfactor] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (zpow_ne_zero _ (dftOmega_ne_zero N))
  have hw_comp := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf_inj hfv
  funext l₁
  simpa using congrFun hw_comp ((finEquivGrid1D M).symm l₁)

/-- If $L$ is odd, $2L < N$, and the magnetization image $m$ is nonzero at every pixel of the
centered subgrid $\Lambda_{2L-1}$ (`acsSubgrid N (2 * L - 1)`), then the support-restricted Fourier
matrix `supportFourierMatrix m L` has full column rank $(2L - 1)^2$. -/
theorem rank_supportFourierMatrix_of_acsSubgrid {N L : ℕ} (hL : Odd L) (hLN : 2 * L < N)
    {m : Grid2D N → ℂ} (hm : ∀ n ∈ acsSubgrid N (2 * L - 1), m n ≠ 0) :
    Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2 := by
  have _hLpos : 1 ≤ L := hL.pos
  have hN : NeZero N := ⟨by omega⟩
  have hMN : 2 * L - 1 ≤ N := by omega
  rw [rank_supportFourierMatrix_eq_iff_mulVec_injective]
  intro u₁ u₂ hu
  have hdiff : supportFourierMatrix m L *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  suffices hzero : u₁ - u₂ = 0 by exact sub_eq_zero.mp hzero
  let u := u₁ - u₂
  have h2D : ∀ n₁ n₂ : Grid1D (2 * L - 1),
      (∑ l₁ : Grid1D (2 * L - 1), (dftOmega N) ^ (-((n₁ : ℤ) * (l₁ : ℤ))) *
        ∑ l₂ : Grid1D (2 * L - 1), (dftOmega N) ^ (-((n₂ : ℤ) * (l₂ : ℤ))) * u (l₁, l₂)) = 0 := by
    intro n₁ n₂
    let n : Grid2D N := castGrid2D hMN (n₁, n₂)
    have hn_acs : n ∈ acsSubgrid N (2 * L - 1) := castGrid2D_mem_acsSubgrid hMN (n₁, n₂)
    have hn_supp : n ∈ imageSupport m := mem_imageSupport.mpr (hm n hn_acs)
    have hrow : (supportFourierMatrix m L *ᵥ u) ⟨n, hn_supp⟩ = 0 :=
      congrFun hdiff ⟨n, hn_supp⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    simp only [supportFourierMatrix_apply, n, castGrid2D_fst, castGrid2D_snd, coe_castGrid1D]
    rw [neg_add, zpow_add₀ (dftOmega_ne_zero N), mul_assoc]
  have h1D : ∀ l₁ n₂ : Grid1D (2 * L - 1),
      (∑ l₂ : Grid1D (2 * L - 1), (dftOmega N) ^ (-((n₂ : ℤ) * (l₂ : ℤ))) * u (l₁, l₂)) = 0 := by
    intro l₁ n₂
    have hw := eq_zero_of_dftOmega_sum_grid1D_eq_zero hMN (fun n₁ ↦ h2D n₁ n₂)
    exact congrFun hw l₁
  funext ⟨l₁, l₂⟩
  have hw := eq_zero_of_dftOmega_sum_grid1D_eq_zero hMN (fun n₂ ↦ h1D l₁ n₂)
  exact congrFun hw l₂

private lemma dftOmega_neg_ne_of_shift {N M : ℕ} [NeZero N] (hMN : M ≤ N)
    {x₀ x : Grid1D M} {x' : Grid1D N} {k : ℤ}
    (hx' : (x' : ℤ) = (x₀ : ℤ) + (M : ℤ) * k) (hne : x ≠ x₀) :
    (dftOmega N) ^ (-(x' : ℤ)) ≠ (dftOmega N) ^ (-(x : ℤ)) := by
  intro heq
  have hne_z : (dftOmega N) ^ (-(x : ℤ)) ≠ 0 := zpow_ne_zero _ (dftOmega_ne_zero N)
  have hdiv : (dftOmega N) ^ ((x : ℤ) - (x' : ℤ)) = 1 := by
    rw [show (x : ℤ) - (x' : ℤ) = -(x' : ℤ) - (-(x : ℤ)) by ring,
      zpow_sub₀ (dftOmega_ne_zero N), div_eq_one_iff_eq hne_z]
    exact heq
  obtain ⟨q, hq⟩ := dftOmega_zpow_eq_one_iff.mp hdiv
  have hx_mem := mem_centeredGrid1D.mp (centeredGrid1D_mono hMN x.2)
  have hx'_mem := mem_centeredGrid1D.mp x'.2
  have hq0 := int_eq_zero_of_mul_abs_lt (N : ℤ) q ((x : ℤ) - (x' : ℤ))
    (Nat.cast_nonneg N) hq (by rw [abs_lt]; omega)
  have hxx' : (x : ℤ) = (x' : ℤ) := by rw [hq0, mul_zero] at hq; omega
  have hx0_mem := mem_centeredGrid1D.mp x₀.2
  have hx_memM := mem_centeredGrid1D.mp x.2
  have hk0 := int_eq_zero_of_mul_abs_lt (M : ℤ) k ((x : ℤ) - (x₀ : ℤ))
    (Nat.cast_nonneg M) (by omega) (by rw [abs_lt]; omega)
  exact hne (Subtype.ext (by rw [hk0, mul_zero, add_zero] at hx'; omega))

private lemma natDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ((Polynomial.X - Polynomial.C (f a)) *
          ∏ b ∈ s, (Polynomial.X - Polynomial.C (f b))).natDegree
      _ ≤ (Polynomial.X - Polynomial.C (f a)).natDegree +
            (∏ b ∈ s, (Polynomial.X - Polynomial.C (f b))).natDegree :=
          Polynomial.natDegree_mul_le
      _ = 1 + (∏ b ∈ s, (Polynomial.X - Polynomial.C (f b))).natDegree := by
          rw [Polynomial.natDegree_X_sub_C]
      _ ≤ s.card + 1 := by omega

private lemma eval_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))).eval z = ∏ a ∈ s, (z - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Finset.prod_insert ha]

private lemma injective_update_node {M : ℕ} {f : Fin M → ℂ} (hf : Function.Injective f)
    {a₀ : Fin M} {z : ℂ} (hz : ∀ a : Fin M, a ≠ a₀ → z ≠ f a) :
    Function.Injective (fun a ↦ if a = a₀ then z else f a) := by
  intro a₁ a₂ ha
  by_cases h1 : a₁ = a₀ <;> by_cases h2 : a₂ = a₀
  · rw [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at ha; exact False.elim (hz a₂ h2 ha)
  · simp only [h1, h2, ↓reduceIte] at ha; exact False.elim (hz a₁ h1 ha.symm)
  · simp only [h1, h2, ↓reduceIte] at ha; exact hf ha

/-- Remark 4.3 single-zero-coset criterion: if $L$ is odd, $2L < N$, $m_n \ne 0$ for every
$n \in \Lambda_{2L-1} \setminus \{n_0\}$, and some coset-shifted pixel
$n_0' = n_0 + (2L - 1)\nu \in \Lambda_N$ satisfies $m_{n_0'} \ne 0$, then
`supportFourierMatrix m L` still attains full column rank $(2L - 1)^2$. -/
theorem rank_supportFourierMatrix_of_single_zero_coset {N L : ℕ} (hL : Odd L) (hLN : 2 * L < N)
    {m : Grid2D N → ℂ} {n₀ n₀' : Grid2D N} (hn₀ : n₀ ∈ acsSubgrid N (2 * L - 1))
    {ν : ℤ × ℤ}
    (hn₀'₁ : (n₀'.1 : ℤ) = (n₀.1 : ℤ) + ((2 * L - 1 : ℕ) : ℤ) * ν.1)
    (hn₀'₂ : (n₀'.2 : ℤ) = (n₀.2 : ℤ) + ((2 * L - 1 : ℕ) : ℤ) * ν.2)
    (hm_sub : ∀ n ∈ acsSubgrid N (2 * L - 1), n ≠ n₀ → m n ≠ 0)
    (hm' : m n₀' ≠ 0) :
    Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2 := by
  have hLpos : 1 ≤ L := hL.pos
  have hN : NeZero N := ⟨by omega⟩
  let M : ℕ := 2 * L - 1
  have hMpos : 1 ≤ M := by omega
  have hMN : M ≤ N := by omega
  rw [rank_supportFourierMatrix_eq_iff_mulVec_injective]
  intro u₁ u₂ hu
  have hdiff : supportFourierMatrix m L *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  suffices hzero : u₁ - u₂ = 0 by exact sub_eq_zero.mp hzero
  let u := u₁ - u₂
  let e : Fin M ≃ Grid1D M := finEquivGrid1D M
  let ζ : Fin M → ℂ := fun a ↦ (dftOmega N) ^ (-((e a : Grid1D M) : ℤ))
  have hζ_inj : Function.Injective ζ := dftOmega_neg_finEquivGrid1D_injective hMN
  have hn₀_mem := mem_centeredGrid2D.mp (mem_acsSubgrid.mp hn₀)
  let a₀ : Fin M := e.symm ⟨(n₀.1 : ℤ), hn₀_mem.1⟩
  let b₀ : Fin M := e.symm ⟨(n₀.2 : ℤ), hn₀_mem.2⟩
  have ha₀ : (e a₀ : ℤ) = (n₀.1 : ℤ) := congrArg (fun x : Grid1D M ↦ (x : ℤ))
    (e.apply_symm_apply ⟨(n₀.1 : ℤ), hn₀_mem.1⟩)
  have hb₀ : (e b₀ : ℤ) = (n₀.2 : ℤ) := congrArg (fun x : Grid1D M ↦ (x : ℤ))
    (e.apply_symm_apply ⟨(n₀.2 : ℤ), hn₀_mem.2⟩)
  have hker_eval : ∀ {n : Grid2D N}, m n ≠ 0 →
      ∑ i : Fin M, ∑ j : Fin M,
        ((dftOmega N) ^ (-(n.1 : ℤ))) ^ i.1 * ((dftOmega N) ^ (-(n.2 : ℤ))) ^ j.1 *
          u (e i, e j) = 0 := by
    intro n hmn
    have hrow : (supportFourierMatrix m L *ᵥ u) ⟨n, mem_imageSupport.mpr hmn⟩ = 0 :=
      congrFun hdiff ⟨n, mem_imageSupport.mpr hmn⟩
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.prodCongr e e),
      Fintype.sum_prod_type] at hrow
    have hfac : (∑ i : Fin M, ∑ j : Fin M,
          supportFourierMatrix m L ⟨n, mem_imageSupport.mpr hmn⟩ (e i, e j) * u (e i, e j)) =
        (dftOmega N) ^ (((n.1 : ℤ) + (n.2 : ℤ)) * ((M : ℤ) / 2)) *
          ∑ i : Fin M, ∑ j : Fin M,
            ((dftOmega N) ^ (-(n.1 : ℤ))) ^ i.1 * ((dftOmega N) ^ (-(n.2 : ℤ))) ^ j.1 *
              u (e i, e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [supportFourierMatrix_apply, ← mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
        ← zpow_add₀ (dftOmega_ne_zero N), ← zpow_add₀ (dftOmega_ne_zero N)]
      simp only [coe_finEquivGrid1D, e, M]
      congr 1
      ring
    rw [Equiv.prodCongr_apply] at hrow
    dsimp only [Prod.map_apply] at hrow
    rw [hfac] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (zpow_ne_zero _ (dftOmega_ne_zero N))
  have hgrid_ne : ∀ a b : Fin M, (a, b) ≠ (a₀, b₀) →
      ∑ i : Fin M, ∑ j : Fin M, (ζ a) ^ i.1 * (ζ b) ^ j.1 * u (e i, e j) = 0 := by
    intro a b hab
    let n : Grid2D N := castGrid2D hMN (e a, e b)
    have hn_ne : n ≠ n₀ := by
      intro hEq
      apply hab
      have ha : (e a : ℤ) = (n₀.1 : ℤ) := by
        simpa [n] using congrArg (fun p : Grid2D N ↦ (p.1 : ℤ)) hEq
      have hb : (e b : ℤ) = (n₀.2 : ℤ) := by
        simpa [n] using congrArg (fun p : Grid2D N ↦ (p.2 : ℤ)) hEq
      exact Prod.ext (e.injective (Subtype.ext (ha.trans ha₀.symm)))
        (e.injective (Subtype.ext (hb.trans hb₀.symm)))
    have hmn : m n ≠ 0 := hm_sub n (castGrid2D_mem_acsSubgrid hMN (e a, e b)) hn_ne
    simpa [n, ζ] using hker_eval hmn
  have hslice_a : ∀ a : Fin M, a ≠ a₀ → ∀ j : Fin M,
      ∑ i : Fin M, (ζ a) ^ i.1 * u (e i, e j) = 0 := by
    intro a ha
    have hw : ∀ b : Fin M,
        ∑ j : Fin M, (ζ b) ^ j.1 * (∑ i : Fin M, (ζ a) ^ i.1 * u (e i, e j)) = 0 := fun b ↦ by
      have hne : (a, b) ≠ (a₀, b₀) := fun h ↦ ha (congrArg Prod.fst h)
      have h0 := hgrid_ne a b hne
      rw [Finset.sum_comm] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact fun j ↦ congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hζ_inj hw) j
  let Q₁ : ℂ[X] := ∏ a ∈ Finset.univ.erase a₀, (Polynomial.X - Polynomial.C (ζ a))
  have hQ₁_deg : Q₁.natDegree < M := by
    have hle := natDegree_prod_X_sub_C_le (Finset.univ.erase a₀) ζ
    have hcard : (Finset.univ.erase a₀).card = M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (hle.trans_eq hcard) (by omega)
  have hQ₁_sum : ∀ z : ℂ, ∑ i : Fin M, z ^ i.1 * Q₁.coeff i.1 = Q₁.eval z := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range' hQ₁_deg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hQ₁_eval : ∀ z : ℂ, Q₁.eval z = ∏ a ∈ Finset.univ.erase a₀, (z - ζ a) := fun z ↦
    eval_prod_X_sub_C (Finset.univ.erase a₀) ζ z
  let z₁' : ℂ := (dftOmega N) ^ (-(n₀'.1 : ℤ))
  let z₂' : ℂ := (dftOmega N) ^ (-(n₀'.2 : ℤ))
  have hz₁'_ne : ∀ a : Fin M, a ≠ a₀ → z₁' ≠ ζ a := fun a ha ↦
    dftOmega_neg_ne_of_shift hMN (x₀ := e a₀) (x := e a) (x' := n₀'.1) (k := ν.1)
      (by rw [ha₀]; exact hn₀'₁) (fun h ↦ ha (e.injective h))
  have hz₂'_ne : ∀ b : Fin M, b ≠ b₀ → z₂' ≠ ζ b := fun b hb ↦
    dftOmega_neg_ne_of_shift hMN (x₀ := e b₀) (x := e b) (x' := n₀'.2) (k := ν.2)
      (by rw [hb₀]; exact hn₀'₂) (fun h ↦ hb (e.injective h))
  have hQ₁_z₁' : Q₁.eval z₁' ≠ 0 := by
    rw [hQ₁_eval, Finset.prod_ne_zero_iff]
    exact fun a ha ↦ sub_ne_zero.mpr (hz₁'_ne a (Finset.ne_of_mem_erase ha))
  have hQ₁_a₀ : Q₁.eval (ζ a₀) ≠ 0 := by
    rw [hQ₁_eval, Finset.prod_ne_zero_iff]
    exact fun a ha ↦ sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase ha).symm (hζ_inj h)
  let c : Fin M → ℂ := fun j ↦ (∑ i : Fin M, z₁' ^ i.1 * u (e i, e j)) / Q₁.eval z₁'
  let f₁' : Fin M → ℂ := fun a ↦ if a = a₀ then z₁' else ζ a
  have hf₁'_inj : Function.Injective f₁' := injective_update_node hζ_inj hz₁'_ne
  have hu_eq : ∀ i j : Fin M, u (e i, e j) = c j * Q₁.coeff i.1 := by
    intro i j
    let w : Fin M → ℂ := fun k ↦ u (e k, e j) - c j * Q₁.coeff k.1
    have hw0 : ∀ a : Fin M, ∑ k : Fin M, (f₁' a) ^ k.1 * w k = 0 := by
      intro a
      have hmul : ∀ z : ℂ, (∑ k : Fin M, z ^ k.1 * (c j * Q₁.coeff k.1)) = c j * Q₁.eval z :=
        fun z ↦ by
          rw [← hQ₁_sum z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      by_cases ha : a = a₀
      · simp only [f₁', ha, ↓reduceIte, w, mul_sub, Finset.sum_sub_distrib, hmul z₁']
        dsimp only [c]
        rw [div_mul_cancel₀ _ hQ₁_z₁', sub_self]
      · simp only [f₁', ha, ↓reduceIte, w, mul_sub, Finset.sum_sub_distrib, hmul (ζ a)]
        have hQ₁_a : Q₁.eval (ζ a) = 0 := by
          rw [hQ₁_eval]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) (sub_self _)
        rw [hslice_a a ha j, hQ₁_a, mul_zero, sub_zero]
    exact sub_eq_zero.mp
      (congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf₁'_inj hw0) i)
  let f₂' : Fin M → ℂ := fun b ↦ if b = b₀ then z₂' else ζ b
  have hf₂'_inj : Function.Injective f₂' := injective_update_node hζ_inj hz₂'_ne
  have hfactor_eval : ∀ z₁ z₂ : ℂ,
      (∑ i : Fin M, ∑ j : Fin M, z₁ ^ i.1 * z₂ ^ j.1 * u (e i, e j)) =
        Q₁.eval z₁ * ∑ j : Fin M, z₂ ^ j.1 * c j := fun z₁ z₂ ↦ by
    rw [← hQ₁_sum z₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_eq i j]; ring
  have hc_sum : ∀ b : Fin M, ∑ j : Fin M, (f₂' b) ^ j.1 * c j = 0 := by
    intro b
    by_cases hb : b = b₀
    · simp only [f₂', hb, ↓reduceIte]
      have hk := hker_eval hm'
      change (∑ i : Fin M, ∑ j : Fin M, z₁' ^ i.1 * z₂' ^ j.1 * u (e i, e j)) = 0 at hk
      rw [hfactor_eval z₁' z₂'] at hk
      exact (mul_eq_zero.mp hk).resolve_left hQ₁_z₁'
    · simp only [f₂', hb, ↓reduceIte]
      have hk := hgrid_ne a₀ b fun h ↦ hb (congrArg Prod.snd h)
      rw [hfactor_eval (ζ a₀) (ζ b)] at hk
      exact (mul_eq_zero.mp hk).resolve_left hQ₁_a₀
  have hc_zero := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf₂'_inj hc_sum
  funext ⟨l₁, l₂⟩
  have hl : c (e.symm l₂) = 0 := congrFun hc_zero (e.symm l₂)
  calc u (l₁, l₂)
    _ = u (e (e.symm l₁), e (e.symm l₂)) := by simp [e]
    _ = c (e.symm l₂) * Q₁.coeff (e.symm l₁).1 := hu_eq (e.symm l₁) (e.symm l₂)
    _ = 0 := by rw [hl, zero_mul]

end SupportFullRank

end Papers.arxiv_2403_12611
