module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Andersen Ang, "Chordal-NMF
   with Riemannian Multiplicative Update", arXiv:2405.12823, https://arxiv.org/abs/2405.12823.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12823.EllipsoidHSubproblem
public import Papers.arxiv_2405_12823.TwistedSpectrahedronWSubproblem

/-!
# Concrete Chordal-NMF BCD Algorithm, Synthetic Cone Invariance, and Non-Vacuity Witnesses

This module wires together the column-wise $h$-subproblem Riemannian Multiplicative Update (RMU)
and the matrix-wise $W$-subproblem Euclidean Projected Gradient (EPG) update into the concrete
Block Coordinate Descent (BCD) algorithm (`alg:BCD`, Section 4.2), formalizes the $3 \times 3$ and
$3 \times 6$ synthetic dataset $\mathbf{M}^{\epsilon,\delta} =
\mathbf{W}_{\mathrm{true}}\mathbf{H}_{\mathrm{true}}^{\epsilon,\delta}$ of Section 4.2 proving
exact zero chordal objective and attenuation-$\delta$ invariance, records a compiling
counterexample to a minor typographical discrepancy in Appendix D Eq. `(M2:grad)`, and
instantiates joint non-vacuity witnesses for the main theorems.

## Main declarations

* `Papers.«arxiv-2405.12823».updateHMatrixRMU`, `Papers.«arxiv-2405.12823».chordalNMFIter`,
  `Papers.«arxiv-2405.12823».chordalNMFIter_isEntrywiseNonneg`: concrete Chordal-NMF BCD algorithm
  combining `rmuUpdateH` (column-wise) and `epgUpdateW` (matrix-wise), with global nonnegativity
  preservation (`alg:BCD`, Section 4.2).
* `Papers.«arxiv-2405.12823».syntheticWTrue`, `Papers.«arxiv-2405.12823».syntheticHTrue`,
  `Papers.«arxiv-2405.12823».syntheticM`: the $3 \times 3$ cone generator
  $\mathbf{W}_{\mathrm{true}}$ and $3 \times 6$ attenuated perturbation matrix
  $\mathbf{H}_{\mathrm{true}}^{\epsilon,\delta}$ of Section 4.2 (`main_final.tex`, lines
  1110–1135).
* `Papers.«arxiv-2405.12823».syntheticWTrue_mulVec_injective`,
  `Papers.«arxiv-2405.12823».chordalNMFObjective_synthetic_eq_zero`,
  `Papers.«arxiv-2405.12823».normalizeCols_syntheticM_indep_delta`: full column rank of
  $\mathbf{W}_{\mathrm{true}}$ ($\det \mathbf{W}_{\mathrm{true}} = 49/100$), zero Chordal-NMF
  objective at the ground truth, and invariance of column-normalized data rays under attenuation
  $\delta > 0$.
* `Papers.«arxiv-2405.12823».appendixD_M2_grad_factor_two_counterexample`: compiling genuine-carrier
  counterexample to the extra factor of $2$ in Appendix D Eq. `(M2:grad)`.
* `Papers.«arxiv-2405.12823».witness_ellipsoid_rmu_feasible`,
  `Papers.«arxiv-2405.12823».witness_twistedSpectrahedron_rmu_feasible`: joint non-vacuity
  witnesses for the ellipsoid $h$-RMU and twisted spectrahedron $W$-RMU theorems.

## Source correspondence

* Algorithm 1 (`alg:BCD`, `main_final.tex`, lines 204–229)
* Section 4.2 (`main_final.tex`, lines 1086–1155)
* Appendix D Eq. `(M2:grad)` (`main_final.tex`, lines 1637–1643)
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_12823

section ConcreteChordalNMFBCD

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Column-wise $t$-fold RMU update of $\mathbf{H} \in \mathbb{R}^{r \times n}$ over the ellipsoid
$\mathcal{E}_{\mathbf{W}^\top\mathbf{W}}^{r-1}$ in Algorithm 1 (`alg:BCD`, Section 4.2). -/
def updateHMatrixRMU (innerSteps : ℕ) (M : Matrix m n ℝ) (W : Matrix m r ℝ)
    (H : Matrix r n ℝ) : Matrix r n ℝ :=
  Matrix.of fun k j ↦
    (((rmuUpdateH W (WithLp.toLp 2 (M.col j)))^[innerSteps]
      (WithLp.toLp 2 (H.col j))).ofLp k)

omit [Fintype n] in
private theorem iterate_rmuUpdateH_nonneg (steps : ℕ) {W : Matrix m r ℝ}
    (hW : W.IsEntrywiseNonneg) {mCol : EuclideanSpace ℝ m} (hm : ∀ i, 0 ≤ mCol.ofLp i)
    {h : EuclideanSpace ℝ r} (hh : ∀ k, 0 ≤ h.ofLp k) :
    ∀ k, 0 ≤ (((rmuUpdateH W mCol)^[steps] h).ofLp k) := by
  induction steps generalizing h with
  | zero => exact hh
  | succ s ih =>
    simpa only [Function.iterate_succ_apply] using ih (rmuUpdateH_nonneg hW hm hh)

omit [Fintype n] in
/-- `updateHMatrixRMU` preserves entrywise nonnegativity for any number of inner RMU steps. -/
theorem updateHMatrixRMU_isEntrywiseNonneg (innerSteps : ℕ) {M : Matrix m n ℝ}
    (hM : M.IsEntrywiseNonneg) {W : Matrix m r ℝ} (hW : W.IsEntrywiseNonneg)
    {H : Matrix r n ℝ} (hH : H.IsEntrywiseNonneg) :
    (updateHMatrixRMU innerSteps M W H).IsEntrywiseNonneg := by
  intro k j
  simp only [updateHMatrixRMU, Matrix.of_apply]
  exact iterate_rmuUpdateH_nonneg innerSteps hW (fun i ↦ hM i j) (fun l ↦ hH l j) k

/-- Concrete Chordal-NMF BCD trajectory (`alg:BCD` as instantiated in Section 4.2, lines
1090–1096 and 1187): each outer iteration performs `innerSteps` column-wise ellipsoid RMU steps on
$\mathbf{H}$ followed by one matrix-wise EPG step with stepsize $\eta$ on $\mathbf{W}$. -/
def chordalNMFIter (innerSteps : ℕ) (η : ℝ) (M : Matrix m n ℝ)
    (W₀ : Matrix m r ℝ) (H₀ : Matrix r n ℝ) : ℕ → Matrix m r ℝ × Matrix r n ℝ :=
  bcdIter (updateHMatrixRMU innerSteps M) (fun W H ↦ epgUpdateW η M H W) W₀ H₀

/-- Global feasibility theorem for the concrete Chordal-NMF BCD algorithm (Section 1 contribution 2
and Algorithm 1): if $\mathbf{M} \ge \mathbf{0}$ and $(\mathbf{W}_0, \mathbf{H}_0) \ge \mathbf{0}$,
every iterate $(\mathbf{W}_k, \mathbf{H}_k)$ remains entrywise nonnegative. -/
theorem chordalNMFIter_isEntrywiseNonneg (innerSteps : ℕ) (η : ℝ) {M : Matrix m n ℝ}
    (hM : M.IsEntrywiseNonneg) {W₀ : Matrix m r ℝ} {H₀ : Matrix r n ℝ}
    (hW₀ : W₀.IsEntrywiseNonneg) (hH₀ : H₀.IsEntrywiseNonneg) (k : ℕ) :
    (chordalNMFIter innerSteps η M W₀ H₀ k).1.IsEntrywiseNonneg ∧
      (chordalNMFIter innerSteps η M W₀ H₀ k).2.IsEntrywiseNonneg :=
  bcdIter_isEntrywiseNonneg
    (fun _ _ hW hH ↦ updateHMatrixRMU_isEntrywiseNonneg innerSteps hM hW hH)
    (fun W H _ _ ↦ epgUpdateW_isEntrywiseNonneg η M H W)
    hW₀ hH₀ k

end ConcreteChordalNMFBCD

section SyntheticDataset

/-- Ground-truth $3 \times 3$ cone-generator matrix $\mathbf{W}_{\mathrm{true}}$ from Section 4.2
(`main_final.tex`, lines 1112–1120): diagonal entries $4/5 = 0.8$ and off-diagonal entries
$1/10 = 0.1$. -/
def syntheticWTrue : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(4 / 5 : ℝ), (1 / 10 : ℝ), (1 / 10 : ℝ);
     (1 / 10 : ℝ), (4 / 5 : ℝ), (1 / 10 : ℝ);
     (1 / 10 : ℝ), (1 / 10 : ℝ), (4 / 5 : ℝ)]

/-- Unattenuated base column weights $\mathbf{H}_{\mathrm{true}}^{\epsilon, 1} \in
\mathbb{R}^{3 \times 6}$ before applying $\delta$ to even-numbered columns (`main_final.tex`,
lines 1121–1129). -/
def syntheticHBase (ε : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  !![1 - ε, 1 - ε, ε,     ε,     ε,     ε;
     ε,     ε,     1 - ε, 1 - ε, ε,     ε;
     ε,     ε,     ε,     ε,     1 - ε, 1 - ε]

/-- Column attenuation weights $(1, \delta, 1, \delta, 1, \delta)$ in Section 4.2. -/
def syntheticAttenuation (δ : ℝ) : Fin 6 → ℝ
  | 0 => 1
  | 1 => δ
  | 2 => 1
  | 3 => δ
  | 4 => 1
  | 5 => δ

/-- Ground-truth $3 \times 6$ coefficient matrix $\mathbf{H}_{\mathrm{true}}^{\epsilon,\delta}$
from Section 4.2 (`main_final.tex`, lines 1121–1129). -/
def syntheticHTrue (ε δ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ syntheticAttenuation δ j * syntheticHBase ε i j

/-- Synthetic dataset $\mathbf{M}^{\epsilon,\delta} =
\mathbf{W}_{\mathrm{true}} \mathbf{H}_{\mathrm{true}}^{\epsilon,\delta}$ in Section 4.2. -/
def syntheticM (ε δ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  syntheticWTrue * syntheticHTrue ε δ

theorem syntheticWTrue_entrywisePos : EntrywisePos syntheticWTrue := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [syntheticWTrue]

/-- $\det(\mathbf{W}_{\mathrm{true}}) = 49/100 \ne 0$. -/
theorem det_syntheticWTrue : syntheticWTrue.det = (49 / 100 : ℝ) := by
  simp only [syntheticWTrue, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- $\mathbf{W}_{\mathrm{true}}$ has full column rank, so $\mathbf{W}_{\mathrm{true}}^\top
\mathbf{W}_{\mathrm{true}}$ is positive definite (`posDef_transpose_mul_self_of_injective`). -/
theorem syntheticWTrue_mulVec_injective : Function.Injective syntheticWTrue.mulVec := by
  intro x y hxy
  have hsub : syntheticWTrue *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdet : syntheticWTrue.det ≠ 0 := by
    rw [det_syntheticWTrue]
    norm_num
  have hxy0 : x - y = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hsub
  exact sub_eq_zero.mp hxy0

theorem syntheticWTrue_gram_posDef : (syntheticWTrueᵀ * syntheticWTrue).PosDef :=
  posDef_transpose_mul_self_of_injective syntheticWTrue_mulVec_injective

theorem syntheticHTrue_entrywisePos {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    EntrywisePos (syntheticHTrue ε δ) := by
  intro i j
  have hbase : 0 < syntheticHBase ε i j := by
    fin_cases i <;> fin_cases j <;> simpa [syntheticHBase] using by first | exact hε1 | exact hε0
  have hatt : 0 < syntheticAttenuation δ j := by
    fin_cases j <;> simp [syntheticAttenuation, hδ]
  exact mul_pos hatt hbase

theorem syntheticM_hasNonzeroCols {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    HasNonzeroCols (syntheticM ε δ) := by
  intro j hzero
  have hHpos := syntheticHTrue_entrywisePos hε0 hε1 hδ
  have hWpos := syntheticWTrue_entrywisePos
  have h0j : 0 < syntheticM ε δ 0 j := by
    simp only [syntheticM, Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hWpos 0 k) (hHpos k j)) Finset.univ_nonempty
  have hz0 : syntheticM ε δ 0 j = 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hzero
    simpa using this
  linarith

/-- At the exact cone factorization $(\mathbf{W}_{\mathrm{true}},
\mathbf{H}_{\mathrm{true}}^{\epsilon,\delta})$, the Chordal-NMF objective vanishes identically for
all $\epsilon \in (0, 1)$ and $\delta > 0$. -/
theorem chordalNMFObjective_synthetic_eq_zero {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) :
    chordalNMFObjective (syntheticM ε δ) syntheticWTrue (syntheticHTrue ε δ) = 0 := by
  have hnz := syntheticM_hasNonzeroCols hε0 hε1 hδ
  rw [chordalNMFObjective_def]
  simp only [syntheticM]
  have hsum : ∑ j : Fin 6,
      (1 - ⟪WithLp.toLp 2 ((syntheticWTrue * syntheticHTrue ε δ).col j),
            WithLp.toLp 2 ((syntheticWTrue * syntheticHTrue ε δ).col j)⟫ /
        (‖WithLp.toLp 2 ((syntheticWTrue * syntheticHTrue ε δ).col j)‖ *
          ‖WithLp.toLp 2 ((syntheticWTrue * syntheticHTrue ε δ).col j)‖)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnej : ‖WithLp.toLp 2 ((syntheticWTrue * syntheticHTrue ε δ).col j)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hnz j)
    rw [real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnej hnej), sub_self]
  rw [hsum, mul_zero]

/-- Mathematical formalization of Section 4.2's attenuation-invariance property (`main_final.tex`,
lines 1133–1135): normalizing the columns of $\mathbf{M}^{\epsilon,\delta}$ eliminates all
dependence on the attenuation factor $\delta > 0$, and the Chordal-NMF objective evaluated on any
candidate $(\mathbf{W}, \mathbf{H})$ is completely independent of $\delta > 0$. -/
theorem normalizeCols_syntheticM_indep_delta {ε δ : ℝ} (hδ : 0 < δ) :
    normalizeCols (syntheticM ε δ) = normalizeCols (syntheticM ε 1) := by
  ext i j
  have hd_pos : 0 < syntheticAttenuation δ j := by
    fin_cases j <;> simp [syntheticAttenuation, hδ]
  have hcol_eq : WithLp.toLp 2 ((syntheticM ε δ).col j) =
      syntheticAttenuation δ j • WithLp.toLp 2 ((syntheticM ε 1).col j) := by
    ext l
    simp only [syntheticM, syntheticHTrue, Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : syntheticAttenuation 1 j = 1 := by
      fin_cases j <;> simp [syntheticAttenuation]
    rw [h1]
    ring
  have hentry : syntheticM ε δ i j = syntheticAttenuation δ j * syntheticM ε 1 i j := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp i) hcol_eq
    simpa using this
  simp only [normalizeCols_apply, hcol_eq, hentry, norm_smul,
    Real.norm_of_nonneg (le_of_lt hd_pos)]
  exact mul_div_mul_left _ _ (ne_of_gt hd_pos)

theorem chordalNMFObjective_syntheticM_indep_delta {ε δ : ℝ} (hδ : 0 < δ)
    (W : Matrix (Fin 3) (Fin 3) ℝ) (H : Matrix (Fin 3) (Fin 6) ℝ) :
    chordalNMFObjective (syntheticM ε δ) W H = chordalNMFObjective (syntheticM ε 1) W H := by
  rw [chordalNMFObjective_def, chordalNMFObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd_pos : 0 < syntheticAttenuation δ j := by
    fin_cases j <;> simp [syntheticAttenuation, hδ]
  have hcol_eq : WithLp.toLp 2 ((syntheticM ε δ).col j) =
      syntheticAttenuation δ j • WithLp.toLp 2 ((syntheticM ε 1).col j) := by
    ext l
    simp only [syntheticM, syntheticHTrue, Matrix.col_apply, Matrix.mul_apply, Matrix.of_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : syntheticAttenuation 1 j = 1 := by
      fin_cases j <;> simp [syntheticAttenuation]
    rw [h1]
    ring
  rw [hcol_eq, real_inner_smul_left, norm_smul, Real.norm_of_nonneg (le_of_lt hd_pos)]
  have hc0 : syntheticAttenuation δ j ≠ 0 := ne_of_gt hd_pos
  congr 1
  calc
    syntheticAttenuation δ j *
        ⟪WithLp.toLp 2 ((syntheticM ε 1).col j), WithLp.toLp 2 ((W * H).col j)⟫ /
        (syntheticAttenuation δ j * ‖WithLp.toLp 2 ((syntheticM ε 1).col j)‖ *
          ‖WithLp.toLp 2 ((W * H).col j)‖)
      = (syntheticAttenuation δ j *
          ⟪WithLp.toLp 2 ((syntheticM ε 1).col j), WithLp.toLp 2 ((W * H).col j)⟫) /
        (syntheticAttenuation δ j *
          (‖WithLp.toLp 2 ((syntheticM ε 1).col j)‖ * ‖WithLp.toLp 2 ((W * H).col j)‖)) := by ring
    _ = ⟪WithLp.toLp 2 ((syntheticM ε 1).col j), WithLp.toLp 2 ((W * H).col j)⟫ /
        (‖WithLp.toLp 2 ((syntheticM ε 1).col j)‖ * ‖WithLp.toLp 2 ((W * H).col j)‖) :=
      mul_div_mul_left _ _ hc0

end SyntheticDataset

section ErrataCounterexamplesAndWitnesses

/-- Compiling genuine-carrier counterexample to the extra factor of $2$ in Appendix D Eq.
`(M2:grad)` (`main_final.tex`, lines 1638–1642): on $m = 2$, $r = 2$ with rank-1 PSD matrices
$\mathbf{A}_1 = \mathbf{e}_1\mathbf{e}_1^\top$, $\mathbf{A}_2 = \mathbf{e}_2\mathbf{e}_2^\top$,
reference point $\mathbf{Z} = \mathbf{I}_2 \in \mathcal{M}^{[2]}$, and nonzero tangent gradient
$\mathbf{G} = \begin{bsmallmatrix} 0 & 1 \\ 1 & 0 \end{bsmallmatrix} \in
T_{\mathbf{Z}}\mathcal{M}^{[2]}$ (where the normal-equation root is $\alpha_1^* = \alpha_2^* = 0$),
the printed equality $2\proj_{T_{\mathbf{Z}}\mathcal{M}^{[2]}}(\mathbf{G}) =
\mathbf{G} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2)$ fails while the
unscaled identity holds. -/
theorem appendixD_M2_grad_factor_two_counterexample :
    ∃ (A₁ A₂ Z G : Matrix (Fin 2) (Fin 2) ℝ) (α₁ α₂ : ℝ),
      A₁.PosSemidef ∧ A₂.PosSemidef ∧
      Z ∈ spectrahedra2 A₁ A₂ ∧
      ⟪Z * A₁, projSpectrahedra2 A₁ A₂ Z α₁ α₂ G⟫ = 0 ∧
      ⟪Z * A₂, projSpectrahedra2 A₁ A₂ Z α₁ α₂ G⟫ = 0 ∧
      (2 : ℝ) • projSpectrahedra2 A₁ A₂ Z α₁ α₂ G ≠
        G - (2 : ℝ) • (Z * (α₁ • A₁ + α₂ • A₂)) ∧
      projSpectrahedra2 A₁ A₂ Z α₁ α₂ G =
        G - (2 : ℝ) • (Z * (α₁ • A₁ + α₂ • A₂)) := by
  let e₁ : Fin 2 → ℝ := ![1, 0]
  let e₂ : Fin 2 → ℝ := ![0, 1]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec e₁ e₁
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec e₂ e₂
  let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  refine ⟨A₁, A₂, Z, G, 0, 0, posSemidef_vecMulVec_self e₁, posSemidef_vecMulVec_self e₂,
    ?_, ?_, ?_, ?_, rfl⟩
  · constructor
    · change ⟪Z, Z * A₁⟫ = 1
      simp [Z, A₁, e₁, Fin.sum_univ_two]
    · change ⟪Z, Z * A₂⟫ = 1
      simp [Z, A₂, e₂, Fin.sum_univ_two]
  · rw [projSpectrahedra2_def]
    simp [Z, A₁, G, e₁, Fin.sum_univ_two]
  · rw [projSpectrahedra2_def]
    simp [Z, A₂, G, e₂, Fin.sum_univ_two]
  · intro hbad
    have h01 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hbad
    rw [projSpectrahedra2_def] at h01
    simp [G] at h01

/-- Compiling genuine-carrier counterexample to the printed minus sign in Section 3.2's EPG
step (`main_final.tex`, line 965): for
$\mathbf{M} = \begin{bsmallmatrix} 1 \\ 0 \end{bsmallmatrix}$ (unit column),
$\mathbf{H} = \begin{bsmallmatrix} 1 \end{bsmallmatrix}$,
$\mathbf{W}_0 = \begin{bsmallmatrix} 1 \\ 1 \end{bsmallmatrix} > \mathbf{0}$, and
$\eta = \sqrt{2} > 0$, the printed descent formula
$[\mathbf{W}_0 - \eta \nabla F(\mathbf{W}_0)]_+$ strictly decreases the maximization objective
$F(\mathbf{W})$ in `(W-subproblem)`, whereas `epgUpdateW`
($[\mathbf{W}_0 + \eta \nabla F(\mathbf{W}_0)]_+$) strictly increases $F(\mathbf{W})$. -/
theorem section3_2_epg_sign_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ)
      (W₀ : Matrix (Fin 2) (Fin 1) ℝ) (η : ℝ),
      M.IsEntrywiseNonneg ∧ M ∈ Matrix.unitColNormSet (Fin 2) (Fin 1) ∧
      H.IsEntrywiseNonneg ∧ W₀.IsEntrywiseNonneg ∧ 0 < η ∧
      wSubproblemObjective M H (matPosPart (W₀ - η • wSubproblemGrad M H W₀)) <
        wSubproblemObjective M H W₀ ∧
      wSubproblemObjective M H W₀ <
        wSubproblemObjective M H (epgUpdateW η M H W₀) := by
  let M : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  let η : ℝ := Real.sqrt 2
  have hMnn : M.IsEntrywiseNonneg := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hMunit : M ∈ Matrix.unitColNormSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_unitColNormSet_iff_norm_col]
    intro j; fin_cases j
    rw [EuclideanSpace.norm_eq]
    simp [M, Fin.sum_univ_two]
  have hHnn : H.IsEntrywiseNonneg := by
    intro i j; fin_cases i; fin_cases j; simp [H]
  have hWnn : W₀.IsEntrywiseNonneg := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [W₀]
  have hη : 0 < η := Real.sqrt_pos.mpr (by norm_num)
  have hF0 : wSubproblemObjective M H W₀ = 1 / Real.sqrt 2 := by
    rw [wSubproblemObjective_eq_sum_ray]
    simp [EuclideanSpace.norm_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      M, H, W₀, Fin.sum_univ_two]
    norm_num
  have hgrad : wSubproblemGrad M H W₀ = !![1 / (2 * Real.sqrt 2); -(1 / (2 * Real.sqrt 2))] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wSubproblemGrad_def, wSubproblemGradTerm_def, M, H, W₀,
        Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num; ring
  have hdesc_mat : matPosPart (W₀ - η • wSubproblemGrad M H W₀) = !![(1 / 2 : ℝ); (3 / 2 : ℝ)] := by
    ext i j
    rw [hgrad]
    fin_cases i <;> fin_cases j <;>
      simp [W₀, η] <;> norm_num
  have hasc_mat : epgUpdateW η M H W₀ = !![(3 / 2 : ℝ); (1 / 2 : ℝ)] := by
    ext i j
    rw [epgUpdateW_def, hgrad]
    fin_cases i <;> fin_cases j <;>
      simp [W₀, η] <;> norm_num
  have hFdesc : wSubproblemObjective M H (matPosPart (W₀ - η • wSubproblemGrad M H W₀)) =
      (1 / 2 : ℝ) / Real.sqrt (5 / 2 : ℝ) := by
    rw [hdesc_mat, wSubproblemObjective_eq_sum_ray]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hnum : ⟪WithLp.toLp 2 (M.col 0),
        WithLp.toLp 2 (((!![(1 / 2 : ℝ); (3 / 2 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * H).col 0)⟫ =
        (1 / 2 : ℝ) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, M, H, Fin.sum_univ_two]
    have hden : ‖WithLp.toLp 2
        (((!![(1 / 2 : ℝ); (3 / 2 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * H).col 0)‖ =
        Real.sqrt (5 / 2 : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp only [H, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.col_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hnum, hden]
  have hFasc : wSubproblemObjective M H (epgUpdateW η M H W₀) =
      (3 / 2 : ℝ) / Real.sqrt (5 / 2 : ℝ) := by
    rw [hasc_mat, wSubproblemObjective_eq_sum_ray]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hnum : ⟪WithLp.toLp 2 (M.col 0),
        WithLp.toLp 2 (((!![(3 / 2 : ℝ); (1 / 2 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * H).col 0)⟫ =
        (3 / 2 : ℝ) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, M, H, Fin.sum_univ_two]
    have hden : ‖WithLp.toLp 2
        (((!![(3 / 2 : ℝ); (1 / 2 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * H).col 0)‖ =
        Real.sqrt (5 / 2 : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp only [H, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.col_apply, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hnum, hden]
  refine ⟨M, H, W₀, η, hMnn, hMunit, hHnn, hWnn, hη, ?_, ?_⟩
  · rw [hFdesc, hF0]
    have hs5 : 0 < Real.sqrt (5 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hs5 hη, one_mul]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
  · rw [hF0, hFasc]
    have hs5 : 0 < Real.sqrt (5 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hη hs5, one_mul]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 2 by norm_num)]

/-- Joint non-vacuity witness for Section 3.1 (`rmuUpdateH_nonneg`, `rmuUpdateH_mem_ellipsoid`,
`projEllipsoidTangent_mem`, and `hasDerivAt_retractEllipsoid_curve`) on the genuine $3 \times 3$
cone generator $\mathbf{W}_{\mathrm{true}}$ of Section 4.2. -/
theorem witness_ellipsoid_rmu_feasible :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (mCol : EuclideanSpace ℝ (Fin 3))
      (h₀ : EuclideanSpace ℝ (Fin 3)),
      EntrywisePos W ∧
      Function.Injective W.mulVec ∧
      ‖mCol‖ = 1 ∧
      (∀ i, 0 < mCol.ofLp i) ∧
      (∀ k, 0 < h₀.ofLp k) ∧
      (∀ k, 0 ≤ (rmuUpdateH W mCol h₀).ofLp k) ∧
      rmuUpdateH W mCol h₀ ∈ ellipsoidSet (Wᵀ * W) := by
  let W := syntheticWTrue
  let mPos : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 / 3, 2 / 3, 1 / 3]
  let h₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  refine ⟨W, mPos, h₀, syntheticWTrue_entrywisePos, syntheticWTrue_mulVec_injective,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp [mPos, Fin.sum_univ_three]
    norm_num
  · intro i
    fin_cases i <;> simp [mPos]
  · intro k
    fin_cases k <;> simp [h₀]
  · intro k
    refine rmuUpdateH_nonneg syntheticWTrue_entrywisePos.isEntrywiseNonneg (fun i ↦ ?_)
      (fun l ↦ ?_) k
    · fin_cases i <;> simp [mPos] <;> norm_num
    · fin_cases l <;> simp [h₀]
  · refine rmuUpdateH_mem_ellipsoid syntheticWTrue_mulVec_injective mPos h₀ ?_
    intro hz0
    have hz00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hz0
    have hAh_ne : WithLp.toLp 2 ((Wᵀ * W) *ᵥ h₀.ofLp) ≠ 0 := by
      intro h0
      have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
      simp [W, syntheticWTrue, h₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three] at h00
      norm_num at h00
    have hnorm_pos : 0 < ‖WithLp.toLp 2 ((Wᵀ * W) *ᵥ h₀.ofLp)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hAh_ne)
    have hneg0 : 0 < (riemannianGradPhiNeg W mPos).ofLp 0 := by
      rw [riemannianGradPhiNeg_def]
      simp [W, syntheticWTrue, mPos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    have hpos0 : 0 < (riemannianGradPhiPos W mPos h₀).ofLp 0 := by
      rw [riemannianGradPhiPos_def]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hAh0 : 0 < ((Wᵀ * W) *ᵥ h₀.ofLp) 0 := by
        simp [W, syntheticWTrue, h₀, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_three]
        norm_num
      have hinner_pos :
          0 < ⟪WithLp.toLp 2 ((Wᵀ * W) *ᵥ h₀.ofLp), WithLp.toLp 2 (Wᵀ *ᵥ mPos.ofLp)⟫ := by
        simp [PiLp.inner_apply, W, syntheticWTrue, h₀, mPos, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_three]
        norm_num
      exact mul_pos (div_pos hinner_pos hnorm_pos) hAh0
    have hrat_pos : 0 < rmuMultiplicativeRatio h₀.ofLp
        (riemannianGradPhiPos W mPos h₀).ofLp (riemannianGradPhiNeg W mPos).ofLp 0 := by
      rw [rmuMultiplicativeRatio_apply]
      have hh0 : 0 < h₀.ofLp 0 := by simp [h₀]
      exact div_pos (mul_pos hh0 hneg0) hpos0
    simp only [PiLp.zero_apply] at hz00
    linarith

/-- Joint non-vacuity witness for Lemma 5 (`rmuUpdateW1_isEntrywiseNonneg` and
`rmuUpdateW1_mem_twistedSpectrahedron`) on $3 \times 2$ nonnegative matrices with rank-1 PSD
$\mathbf{A}_1 = \mathbf{h}\mathbf{h}^\top$. -/
theorem witness_twistedSpectrahedron_rmu_feasible :
    ∃ (mCol : Fin 3 → ℝ) (hCol : Fin 2 → ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ),
      let B := Matrix.vecMulVec mCol hCol
      let A := Matrix.vecMulVec hCol hCol
      EntrywisePos B ∧
      EntrywisePos A ∧
      A.PosSemidef ∧
      EntrywisePos W₀ ∧
      (rmuUpdateW1 B A W₀).IsEntrywiseNonneg ∧
      rmuUpdateW1 B A W₀ ∈ twistedSpectrahedron A := by
  let mCol : Fin 3 → ℝ := ![2 / 3, 2 / 3, 1 / 3]
  let hCol : Fin 2 → ℝ := ![1, 2]
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 1, 1; 1, 1]
  let B := Matrix.vecMulVec mCol hCol
  let A := Matrix.vecMulVec hCol hCol
  have hBpos : EntrywisePos B := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B, mCol, hCol]
  have hApos : EntrywisePos A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, hCol]
  have hWpos : EntrywisePos W₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W₀]
  refine ⟨mCol, hCol, W₀, hBpos, hApos, posSemidef_vecMulVec_self hCol, hWpos,
    rmuUpdateW1_isEntrywiseNonneg hBpos.isEntrywiseNonneg hApos.isEntrywiseNonneg
      hWpos.isEntrywiseNonneg,
    rmuUpdateW1_mem_twistedSpectrahedron B A W₀ ?_⟩
  have hZA_pos : EntrywisePos (W₀ * A) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [W₀, A, hCol, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hZA_ne : W₀ * A ≠ 0 := by
    intro h0
    have h00 : (W₀ * A) 0 0 = 0 := by
      simpa using congr_arg (fun X : Matrix (Fin 3) (Fin 2) ℝ ↦ X 0 0) h0
    linarith [hZA_pos 0 0]
  have hnorm_pos : 0 < ‖W₀ * A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZA_ne)
  have hinner_pos : 0 < ⟪W₀ * A, B⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_pos (fun i _ ↦ Finset.sum_pos
      (fun j _ ↦ mul_pos (hZA_pos i j) (hBpos i j)) Finset.univ_nonempty) Finset.univ_nonempty
  have hgPos : EntrywisePos (riemannianGradW1Pos B A W₀) := by
    intro i j
    rw [riemannianGradW1Pos_def]
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (div_pos hinner_pos hnorm_pos) (hZA_pos i j)
  have hnum_pos : EntrywisePos
      (rmuMatrixRatio W₀ (riemannianGradW1Pos B A W₀) (riemannianGradW1Neg B)) := by
    intro i j
    rw [rmuMatrixRatio_apply, riemannianGradW1Neg_def]
    exact div_pos (mul_pos (hWpos i j) (hBpos i j)) (hgPos i j)
  have hnumA_pos : EntrywisePos
      (rmuMatrixRatio W₀ (riemannianGradW1Pos B A W₀) (riemannianGradW1Neg B) * A) := by
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hnum_pos i k) (hApos k j)) Finset.univ_nonempty
  change 0 < ⟪rmuMatrixRatio W₀ (riemannianGradW1Pos B A W₀) (riemannianGradW1Neg B),
    rmuMatrixRatio W₀ (riemannianGradW1Pos B A W₀) (riemannianGradW1Neg B) * A⟫
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_pos (fun i _ ↦ Finset.sum_pos
    (fun j _ ↦ mul_pos (hnum_pos i j) (hnumA_pos i j)) Finset.univ_nonempty) Finset.univ_nonempty

end ErrataCounterexamplesAndWitnesses

end Papers.arxiv_2405_12823
