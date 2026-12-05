module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Yingda Cheng, "Kraus is
   King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the
   Lindblad Master Equation", arXiv:2409.08898, https://arxiv.org/abs/2409.08898. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08898.IFScheme
public import Papers.arxiv_2409_08898.TruncatedSVDCP

/-!
# CPTP Low-Rank Integrating Factor Scheme and Alternative Truncation

Formalizes the low-rank integrating factor Runge-Kutta (IF-RK) scheme and its alternative
pre-truncation variant from `arXiv:2409.08898` (Subsections *CPTP Low Rank IF Scheme* and
*Alternative Truncation*).

## Main declarations

- `Papers.arxiv_2409_08898.LowRankFactor`, `Papers.arxiv_2409_08898.LowRankFactor.mat`,
  `Papers.arxiv_2409_08898.LowRankFactor.rankVal`,
  `Papers.arxiv_2409_08898.truncateBlockFactor`: Sigma-bundled low-rank factor
  $V \in \mathbb{C}^{n \times r}$ with outer product $V V^\dagger$ and SVD block truncation.
- `Papers.arxiv_2409_08898.lowRankIFStageCols`, `Papers.arxiv_2409_08898.lowRankIFStageFactor`,
  `Papers.arxiv_2409_08898.lowRankIFStageMat`, `Papers.arxiv_2409_08898.lowRankIFStepCols`,
  `Papers.arxiv_2409_08898.lowRankIFStepFactor`, `Papers.arxiv_2409_08898.lowRankIFStepMat`,
  `Papers.arxiv_2409_08898.lowRankIFCPTPStep`: stage column assembly, truncated Cholesky stage
  and step updates, and trace-normalized CPTP low-rank step.
- `Papers.arxiv_2409_08898.lowRankIFStepMat_posSemidef`,
  `Papers.arxiv_2409_08898.rank_lowRankIFStepMat_le`,
  `Papers.arxiv_2409_08898.lowRankIFStepMat_eq_kraus`,
  `Papers.arxiv_2409_08898.lowRankIFCPTPStep_isDensityMatrix`,
  `Papers.arxiv_2409_08898.lowRankIFStepMat_eq_ifRKStep_of_zero_tol`: positive semidefiniteness,
  rank bound $r \le r_{\max}$, Kraus representation, density-matrix preservation, and exact
  consistency with the full-rank IF-RK scheme at $\epsilon = 0$ and $r_{\max} \ge \mathrm{card}(n)$.
- `Papers.arxiv_2409_08898.altTruncLowRankIFStageFactor`,
  `Papers.arxiv_2409_08898.altTruncLowRankIFStepFactor`,
  `Papers.arxiv_2409_08898.altTruncLowRankIFStepMat`,
  `Papers.arxiv_2409_08898.altTruncLowRankIFCPTPStep`,
  `Papers.arxiv_2409_08898.altTruncLowRankIFStepMat_posSemidef`,
  `Papers.arxiv_2409_08898.rank_altTruncLowRankIFStepMat_le`,
  `Papers.arxiv_2409_08898.altTruncLowRankIFCPTPStep_isDensityMatrix`: alternative pre-truncation
  scheme on $\mathcal{O}(\sqrt{\Delta t})$ jump blocks and its CPTP / rank properties.

## Source correspondence

Compiled source `main.tex` (`arXiv:2409.08898`):
- Subsection *CPTP Low Rank IF Scheme* (lines 191–208): `LowRankFactor`, `lowRankIFStageFactor`,
  `lowRankIFStageCols_mul_conjTranspose`, `lowRankIFStepFactor`, `lowRankIFStepMat`,
  `lowRankIFCPTPStep`, `lowRankIFStepMat_posSemidef`, `rank_lowRankIFStepMat_le`,
  `lowRankIFStepMat_eq_kraus`, `lowRankIFCPTPStep_isDensityMatrix`, and
  `lowRankIFStepMat_eq_ifRKStep_of_zero_tol`.
- Subsection *Alternative Truncation* (lines 209–211): `truncateBlockFactor`,
  `altTruncLowRankIFStageFactor`, `altTruncLowRankIFStepFactor`, `altTruncLowRankIFStepMat`,
  `altTruncLowRankIFCPTPStep`, `altTruncLowRankIFStepMat_posSemidef`,
  `rank_altTruncLowRankIFStepMat_le`, and `altTruncLowRankIFCPTPStep_isDensityMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section LowRankFactorBundle

/-- A low-rank factor $V \in \mathbb{C}^{n \times r}$ bundled with its column count $r$. -/
abbrev LowRankFactor (n : Type*) := Σ r : ℕ, Matrix n (Fin r) ℂ

/-- Outer product $V V^\dagger \in \mathbb{C}^{n \times n}$ represented by a low-rank factor
$V \in \mathbb{C}^{n \times r}$. -/
def LowRankFactor.mat {n : Type*} (F : LowRankFactor n) : Matrix n n ℂ :=
  F.2 * F.2ᴴ

theorem LowRankFactor.mat_def {n : Type*} (F : LowRankFactor n) :
    F.mat = F.2 * F.2ᴴ := by
  unfold LowRankFactor.mat
  rfl

@[simp, grind =]
theorem LowRankFactor.mat_mk {n : Type*} (r : ℕ) (V : Matrix n (Fin r) ℂ) :
    LowRankFactor.mat ⟨r, V⟩ = V * Vᴴ := by
  unfold LowRankFactor.mat
  rfl

/-- Column count $r$ of a low-rank factor $V \in \mathbb{C}^{n \times r}$. -/
def LowRankFactor.rankVal {n : Type*} (F : LowRankFactor n) : ℕ :=
  F.1

theorem LowRankFactor.rankVal_def {n : Type*} (F : LowRankFactor n) :
    F.rankVal = F.1 := by
  unfold LowRankFactor.rankVal
  rfl

@[simp, grind =]
theorem LowRankFactor.rankVal_mk {n : Type*} (r : ℕ) (V : Matrix n (Fin r) ℂ) :
    LowRankFactor.rankVal ⟨r, V⟩ = r := by
  unfold LowRankFactor.rankVal
  rfl

/-- The outer product $V V^\dagger$ of any low-rank factor is positive semidefinite. -/
theorem LowRankFactor.mat_posSemidef {n : Type*} [Finite n] (F : LowRankFactor n) :
    F.mat.PosSemidef := by
  rw [LowRankFactor.mat_def]
  exact Matrix.posSemidef_self_mul_conjTranspose F.2

/-- The matrix rank of $V V^\dagger$ is at most the column count $r$ of $V$. -/
theorem LowRankFactor.rank_mat_le {n : Type*} [Fintype n] (F : LowRankFactor n) :
    F.mat.rank ≤ F.rankVal := by
  rw [LowRankFactor.mat_def, LowRankFactor.rankVal_def]
  exact (Matrix.rank_mul_le_left F.2 F.2ᴴ).trans
    (by simpa using Matrix.rank_le_card_width F.2)

/-- Truncated SVD low-rank factor of a rectangular block $B \in \mathbb{C}^{n \times k}$,
retaining the top $r = \min(r_\epsilon, r_{\max})$ singular modes of $B B^\dagger$. -/
def truncateBlockFactor {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (B : Matrix n (Fin k) ℂ) (ε : ℝ) (rmax : ℕ) : LowRankFactor n :=
  ⟨_, spsdLowRankFactor (Matrix.posSemidef_self_mul_conjTranspose B) ε rmax⟩

theorem truncateBlockFactor_mat {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (B : Matrix n (Fin k) ℂ) (ε : ℝ) (rmax : ℕ) :
    (truncateBlockFactor B ε rmax).mat =
      spsdTruncatedSVD (Matrix.posSemidef_self_mul_conjTranspose B) ε rmax := by
  rw [truncateBlockFactor, LowRankFactor.mat_mk, spsdLowRankFactor_mul_conjTranspose]

theorem truncateBlockFactor_rankVal_le {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (B : Matrix n (Fin k) ℂ) (ε : ℝ) (rmax : ℕ) :
    (truncateBlockFactor B ε rmax).rankVal ≤ rmax := by
  rw [truncateBlockFactor, LowRankFactor.rankVal_mk]
  exact svdTruncRank_le_rmax _ ε rmax

theorem truncateBlockFactor_mat_eq_of_zero_tol {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    (B : Matrix n (Fin k) ℂ) {rmax : ℕ} (hrmax : Fintype.card n ≤ rmax) :
    (truncateBlockFactor B 0 rmax).mat = B * Bᴴ := by
  rw [truncateBlockFactor_mat]
  exact spsdTruncatedSVD_eq_self_of_zero_tol _ hrmax

end LowRankFactorBundle

section Helpers

private theorem sum_fin_lt_eq_sum_filter {α : Type*} [AddCommMonoid α]
    {s : ℕ} (i : Fin s) (f : Fin s → α) :
    ∑ j : Fin i.1, f ⟨j.1, lt_trans j.2 i.2⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i), f j := by
  refine Finset.sum_bij (fun (j : Fin i.1) _ ↦ (⟨j.1, lt_trans j.2 i.2⟩ : Fin s)) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (Fin.mk.inj_iff.mp h)
  · intro k hk
    have hlt : k.1 < i.1 := (Finset.mem_filter.mp hk).2
    exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rfl

private theorem leading_block_mul_conjTranspose {n : Type*} [Fintype n] {r : ℕ}
    (U : Matrix n n ℂ) (V : Matrix n (Fin r) ℂ) :
    (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem scaled_jump_block_mul_conjTranspose {n : Type*} [Fintype n] {r : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (U L : Matrix n n ℂ) (V : Matrix n (Fin r) ℂ) :
    ((Real.sqrt c : ℂ) • (U * L * V)) * ((Real.sqrt c : ℂ) • (U * L * V))ᴴ =
      c • (U * jumpSuperop L (V * Vᴴ) * Uᴴ) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hc, ← IsScalarTower.algebraMap_smul ℂ c, Complex.coe_algebraMap,
    jumpSuperop_apply]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem rank_smul_le {n : Type*} [Fintype n] (c : ℝ) (M : Matrix n n ℂ) :
    (c • M).rank ≤ M.rank := by
  classical
  have heq : c • M = Matrix.diagonal (fun _ : n ↦ (c : ℂ)) * M := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact Matrix.rank_mul_le_right _ M

end Helpers

section LowRankIFScheme

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stage-$i$ low-rank factor $V^{(i)}$ of the CPTP low-rank integrating factor scheme,
defined recursively by concatenating $U(c_i \Delta t) V_0$ with the stage jump blocks
$\sqrt{\Delta t\, a_{ij}} U((c_i - c_j)\Delta t) L V^{(j)}$ for $j < i$ and applying the
truncated SVD `spsdLowRankFactor` with tolerance $\epsilon$ and rank cap $r_{\max}$. -/
def lowRankIFStageFactor (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) : LowRankFactor n :=
  let W := appendCols (U (T.nodes i * Δt) * V₀)
    (blockCols fun j : Fin i.1 ↦
      let j' : Fin s := ⟨j.1, lt_trans j.2 i.2⟩
      let Vj := lowRankIFStageFactor U L T Δt ε rmax j' V₀
      (Real.sqrt (Δt * T.matrix i j') : ℂ) • (U ((T.nodes i - T.nodes j') * Δt) * L * Vj.2))
  truncateBlockFactor W ε rmax
termination_by i.1
decreasing_by
  all_goals exact (‹Fin i.1›).isLt

/-- Tall-and-skinny column matrix $W^{(i)}$ assembled at stage $i$ of the CPTP low-rank IF
scheme before SVD truncation. -/
def lowRankIFStageCols (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n (Fin (r₀ + ∑ j : Fin i.1,
      (lowRankIFStageFactor U L T Δt ε rmax ⟨j.1, lt_trans j.2 i.2⟩ V₀).1)) ℂ :=
  appendCols (U (T.nodes i * Δt) * V₀)
    (blockCols fun j : Fin i.1 ↦
      let j' : Fin s := ⟨j.1, lt_trans j.2 i.2⟩
      let Vj := lowRankIFStageFactor U L T Δt ε rmax j' V₀
      (Real.sqrt (Δt * T.matrix i j') : ℂ) • (U ((T.nodes i - T.nodes j') * Δt) * L * Vj.2))

/-- Stage-$i$ low-rank density factor product $\rho^{(i)} = V^{(i)} (V^{(i)})^\dagger$. -/
def lowRankIFStageMat (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) : Matrix n n ℂ :=
  (lowRankIFStageFactor U L T Δt ε rmax i V₀).mat

theorem lowRankIFStageFactor_eq (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStageFactor U L T Δt ε rmax i V₀ =
      truncateBlockFactor (lowRankIFStageCols U L T Δt ε rmax i V₀) ε rmax := by
  conv_lhs => unfold lowRankIFStageFactor
  rfl

theorem lowRankIFStageMat_eq_spsdTruncatedSVD (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStageMat U L T Δt ε rmax i V₀ =
      spsdTruncatedSVD
        (Matrix.posSemidef_self_mul_conjTranspose
          (lowRankIFStageCols U L T Δt ε rmax i V₀)) ε rmax := by
  rw [lowRankIFStageMat, lowRankIFStageFactor_eq, truncateBlockFactor_mat]

/-- Outer-product identity for the stage-$i$ column matrix $W^{(i)}$ when $\Delta t \ge 0$ and
$a_{ij} \ge 0$: $W^{(i)} (W^{(i)})^\dagger$ equals one full-rank IF-RK stage applied to the
previous stage matrices $V^{(j)} (V^{(j)})^\dagger$. -/
theorem lowRankIFStageCols_mul_conjTranspose (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε : ℝ) (rmax : ℕ)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStageCols U L T Δt ε rmax i V₀ *
        (lowRankIFStageCols U L T Δt ε rmax i V₀)ᴴ =
      U (T.nodes i * Δt) * (V₀ * V₀ᴴ) * (U (T.nodes i * Δt))ᴴ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j < i),
          (Δt * T.matrix i j) •
            (U ((T.nodes i - T.nodes j) * Δt) *
              jumpSuperop L (lowRankIFStageMat U L T Δt ε rmax j V₀) *
              (U ((T.nodes i - T.nodes j) * Δt))ᴴ) := by
  have ha := ((isNonnegButcherTableau_def T).mp hT).1
  rw [lowRankIFStageCols, appendCols_mul_conjTranspose, blockCols_mul_conjTranspose,
    leading_block_mul_conjTranspose]
  congr 1
  have hterm :
      (∑ j : Fin i.1,
        let j' : Fin s := ⟨j.1, lt_trans j.2 i.2⟩
        let Vj := lowRankIFStageFactor U L T Δt ε rmax j' V₀
        ((Real.sqrt (Δt * T.matrix i j') : ℂ) •
            (U ((T.nodes i - T.nodes j') * Δt) * L * Vj.2)) *
          ((Real.sqrt (Δt * T.matrix i j') : ℂ) •
            (U ((T.nodes i - T.nodes j') * Δt) * L * Vj.2))ᴴ) =
      ∑ j : Fin i.1,
        let j' : Fin s := ⟨j.1, lt_trans j.2 i.2⟩
        (Δt * T.matrix i j') •
          (U ((T.nodes i - T.nodes j') * Δt) *
            jumpSuperop L (lowRankIFStageMat U L T Δt ε rmax j' V₀) *
            (U ((T.nodes i - T.nodes j') * Δt))ᴴ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [lowRankIFStageMat, LowRankFactor.mat_def]
    exact scaled_jump_block_mul_conjTranspose (mul_nonneg hΔt (ha i _)) _ _ _
  rw [hterm]
  exact sum_fin_lt_eq_sum_filter i fun j ↦
    (Δt * T.matrix i j) •
      (U ((T.nodes i - T.nodes j) * Δt) *
        jumpSuperop L (lowRankIFStageMat U L T Δt ε rmax j V₀) *
        (U ((T.nodes i - T.nodes j) * Δt))ᴴ)

/-- Full-step column matrix $W$ formed by horizontally concatenating $U(\Delta t) V_0$ and the
weighted stage jump blocks $\sqrt{b_i \Delta t} U((1 - c_i)\Delta t) L V^{(i)}$ for
$i = 0, \ldots, s - 1$. -/
def lowRankIFStepCols (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n (Fin (r₀ + ∑ i : Fin s,
      (lowRankIFStageFactor U L T Δt ε rmax i V₀).1)) ℂ :=
  appendCols (U Δt * V₀)
    (blockCols fun i : Fin s ↦
      let Vi := lowRankIFStageFactor U L T Δt ε rmax i V₀
      (Real.sqrt (T.weights i * Δt) : ℂ) • (U ((1 - T.nodes i) * Δt) * L * Vi.2))

/-- Outer-product identity for the full-step column matrix $W$ when $\Delta t \ge 0$ and
$b_i \ge 0$. -/
theorem lowRankIFStepCols_mul_conjTranspose (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStepCols U L T Δt ε rmax V₀ *
        (lowRankIFStepCols U L T Δt ε rmax V₀)ᴴ =
      U Δt * (V₀ * V₀ᴴ) * (U Δt)ᴴ +
        ∑ i : Fin s,
          (T.weights i * Δt) •
            (U ((1 - T.nodes i) * Δt) *
              jumpSuperop L (lowRankIFStageMat U L T Δt ε rmax i V₀) *
              (U ((1 - T.nodes i) * Δt))ᴴ) := by
  have hb := ((isNonnegButcherTableau_def T).mp hT).2
  rw [lowRankIFStepCols, appendCols_mul_conjTranspose, blockCols_mul_conjTranspose,
    leading_block_mul_conjTranspose]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [lowRankIFStageMat, LowRankFactor.mat_def]
  exact scaled_jump_block_mul_conjTranspose (mul_nonneg (hb i) hΔt) _ _ _

/-- Next-step low-rank factor $V_1$ obtained by truncated SVD of the step column matrix $W$. -/
def lowRankIFStepFactor (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) : LowRankFactor n :=
  truncateBlockFactor (lowRankIFStepCols U L T Δt ε rmax V₀) ε rmax

/-- Unnormalized low-rank IF step matrix
$V_1 V_1^\dagger = \mathcal{T}_{\epsilon, r_{\max}}[W W^\dagger]$. -/
def lowRankIFStepMat (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) : Matrix n n ℂ :=
  (lowRankIFStepFactor U L T Δt ε rmax V₀).mat

theorem lowRankIFStepMat_eq_spsdTruncatedSVD (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStepMat U L T Δt ε rmax V₀ =
      spsdTruncatedSVD
        (Matrix.posSemidef_self_mul_conjTranspose
          (lowRankIFStepCols U L T Δt ε rmax V₀)) ε rmax := by
  rw [lowRankIFStepMat, lowRankIFStepFactor, truncateBlockFactor_mat]

/-- Trace-normalized CPTP low-rank integrating factor update
$\rho_1 = (V_1 V_1^\dagger) / \mathrm{Re}\,\mathrm{Tr}(V_1 V_1^\dagger)$. -/
def lowRankIFCPTPStep (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) : Matrix n n ℂ :=
  traceNormalize (lowRankIFStepMat U L T Δt ε rmax V₀)

end LowRankIFScheme

section LowRankIFProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unnormalized low-rank IF output $V_1 V_1^\dagger$ is always positive semidefinite. -/
theorem lowRankIFStepMat_posSemidef (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (lowRankIFStepMat U L T Δt ε rmax V₀).PosSemidef :=
  (lowRankIFStepFactor U L T Δt ε rmax V₀).mat_posSemidef

/-- The column count of the low-rank factor $V_1$ is bounded by $r_{\max}$. -/
theorem rankVal_lowRankIFStepFactor_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (lowRankIFStepFactor U L T Δt ε rmax V₀).rankVal ≤ rmax :=
  truncateBlockFactor_rankVal_le _ ε rmax

/-- The matrix rank of the low-rank IF output $V_1 V_1^\dagger$ never exceeds $r_{\max}$. -/
theorem rank_lowRankIFStepMat_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (lowRankIFStepMat U L T Δt ε rmax V₀).rank ≤ rmax := by
  rw [lowRankIFStepMat_eq_spsdTruncatedSVD]
  exact rank_spsdTruncatedSVD_le_rmax _ ε rmax

/-- Kraus representation of the low-rank IF truncation step:
$V_1 V_1^\dagger = K_{\epsilon, r_{\max}} (W W^\dagger) K_{\epsilon, r_{\max}}^\dagger$,
realizing each truncation stage via the completely positive conjugation map `conjMap K`. -/
theorem lowRankIFStepMat_eq_kraus (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    let W := lowRankIFStepCols U L T Δt ε rmax V₀
    let K := spsdTruncKrausOp (Matrix.posSemidef_self_mul_conjTranspose W) ε rmax
    lowRankIFStepMat U L T Δt ε rmax V₀ = K * (W * Wᴴ) * Kᴴ := by
  dsimp only
  rw [lowRankIFStepMat_eq_spsdTruncatedSVD]
  exact spsdTruncatedSVD_eq_kraus _ ε rmax

/-- Complete positivity of the truncated SVD Kraus map $X \mapsto K X K^\dagger$ used in the
low-rank IF step. -/
theorem lowRankIFStepKraus_isCompletelyPositive (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    let W := lowRankIFStepCols U L T Δt ε rmax V₀
    let K := spsdTruncKrausOp (Matrix.posSemidef_self_mul_conjTranspose W) ε rmax
    Matrix.IsCompletelyPositive (conjMap K) :=
  spsdTruncatedSVD_krausMap_isCompletelyPositive _ ε rmax

/-- The trace-normalized low-rank IF update produces a valid unit-trace density matrix whenever
$\mathrm{Re}\,\mathrm{Tr}(V_1 V_1^\dagger) > 0$. -/
theorem lowRankIFCPTPStep_isDensityMatrix (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ)
    (htr : 0 < (lowRankIFStepMat U L T Δt ε rmax V₀).trace.re) :
    (lowRankIFCPTPStep U L T Δt ε rmax V₀).IsDensityMatrix :=
  traceNormalize_isDensityMatrix (lowRankIFStepMat_posSemidef U L T Δt ε rmax V₀) htr

/-- The trace-normalized low-rank IF density matrix has rank at most $r_{\max}$. -/
theorem rank_lowRankIFCPTPStep_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (lowRankIFCPTPStep U L T Δt ε rmax V₀).rank ≤ rmax := by
  rw [lowRankIFCPTPStep, traceNormalize_apply]
  exact (rank_smul_le _ _).trans (rank_lowRankIFStepMat_le U L T Δt ε rmax V₀)

/-- Exact stage consistency: at zero tolerance ($\epsilon = 0$) and $r_{\max} \ge \mathrm{card}(n)$,
each low-rank stage outer product $V^{(i)} (V^{(i)})^\dagger$ coincides with the full-rank
IF-RK stage $\rho^{(i)}$ started from $\rho_0 = V_0 V_0^\dagger$. -/
theorem lowRankIFStageMat_eq_ifRKStage_of_zero_tol (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {rmax : ℕ} (hrmax : Fintype.card n ≤ rmax)
    (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStageMat U L T Δt 0 rmax i V₀ =
      ifRKStage U (jumpSuperop L) T Δt i (V₀ * V₀ᴴ) := by
  induction hk : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    subst hk
    rw [lowRankIFStageMat_eq_spsdTruncatedSVD, spsdTruncatedSVD_eq_self_of_zero_tol _ hrmax,
      lowRankIFStageCols_mul_conjTranspose U L hT hΔt 0 rmax i V₀, ifRKStage_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
    rw [ih j.1 hjlt j rfl]

/-- Exact full-step consistency: at zero tolerance ($\epsilon = 0$) and
$r_{\max} \ge \mathrm{card}(n)$, the low-rank IF step matrix $V_1 V_1^\dagger$ equals the
full-rank IF-RK step applied to $\rho_0 = V_0 V_0^\dagger$. -/
theorem lowRankIFStepMat_eq_ifRKStep_of_zero_tol (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {rmax : ℕ} (hrmax : Fintype.card n ≤ rmax)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFStepMat U L T Δt 0 rmax V₀ =
      ifRKStep U (jumpSuperop L) T Δt (V₀ * V₀ᴴ) := by
  rw [lowRankIFStepMat_eq_spsdTruncatedSVD, spsdTruncatedSVD_eq_self_of_zero_tol _ hrmax,
    lowRankIFStepCols_mul_conjTranspose U L hT hΔt 0 rmax V₀, ifRKStep_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lowRankIFStageMat_eq_ifRKStage_of_zero_tol U L hT hΔt hrmax i V₀]

/-- Exact CPTP step consistency at $\epsilon = 0$ and $r_{\max} \ge \mathrm{card}(n)$. -/
theorem lowRankIFCPTPStep_eq_ifRKCPTPStep_of_zero_tol (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} {T : ButcherTableau s} (hT : IsNonnegButcherTableau T)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {rmax : ℕ} (hrmax : Fintype.card n ≤ rmax)
    {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    lowRankIFCPTPStep U L T Δt 0 rmax V₀ =
      ifRKCPTPStep U (jumpSuperop L) T Δt (V₀ * V₀ᴴ) := by
  rw [lowRankIFCPTPStep, ifRKCPTPStep_apply,
    lowRankIFStepMat_eq_ifRKStep_of_zero_tol U L hT hΔt hrmax V₀]

end LowRankIFProperties

section AlternativeTruncation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stage-$i$ low-rank factor of the alternative pre-truncation scheme (Subsection
*Alternative Truncation*), where each $\mathcal{O}(\sqrt{\Delta t})$ jump block
$\sqrt{\Delta t\, a_{ij}} U((c_i - c_j)\Delta t) L V^{(j)}$ is pre-truncated with tolerance
$\epsilon_{\mathrm{jump}}$ and rank cap $r_{\mathrm{jump}}$ before column concatenation and
outer truncation with $(\epsilon, r_{\max})$. -/
def altTruncLowRankIFStageFactor (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    LowRankFactor n :=
  let W := appendCols (U (T.nodes i * Δt) * V₀)
    (blockCols fun j : Fin i.1 ↦
      let j' : Fin s := ⟨j.1, lt_trans j.2 i.2⟩
      let Vj := altTruncLowRankIFStageFactor U L T Δt ε rmax ε_jump r_jump j' V₀
      let Bj := (Real.sqrt (Δt * T.matrix i j') : ℂ) •
        (U ((T.nodes i - T.nodes j') * Δt) * L * Vj.2)
      (truncateBlockFactor Bj ε_jump r_jump).2)
  truncateBlockFactor W ε rmax
termination_by i.1
decreasing_by
  all_goals exact (‹Fin i.1›).isLt

/-- Stage-$i$ low-rank density matrix $V^{(i)} (V^{(i)})^\dagger$ of the alternative
pre-truncation scheme. -/
def altTruncLowRankIFStageMat (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) (i : Fin s) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n n ℂ :=
  (altTruncLowRankIFStageFactor U L T Δt ε rmax ε_jump r_jump i V₀).mat

/-- Full-step column matrix $W$ of the alternative pre-truncation scheme, formed from
$U(\Delta t) V_0$ and the pre-truncated stage jump blocks. -/
def altTruncLowRankIFStepCols (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n (Fin (r₀ + ∑ i : Fin s,
      (truncateBlockFactor
        ((Real.sqrt (T.weights i * Δt) : ℂ) •
          (U ((1 - T.nodes i) * Δt) * L *
            (altTruncLowRankIFStageFactor U L T Δt ε rmax ε_jump r_jump i V₀).2))
        ε_jump r_jump).1)) ℂ :=
  appendCols (U Δt * V₀)
    (blockCols fun i : Fin s ↦
      let Vi := altTruncLowRankIFStageFactor U L T Δt ε rmax ε_jump r_jump i V₀
      let Bi := (Real.sqrt (T.weights i * Δt) : ℂ) • (U ((1 - T.nodes i) * Δt) * L * Vi.2)
      (truncateBlockFactor Bi ε_jump r_jump).2)

/-- Next-step low-rank factor $V_1$ of the alternative pre-truncation scheme. -/
def altTruncLowRankIFStepFactor (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    LowRankFactor n :=
  truncateBlockFactor (altTruncLowRankIFStepCols U L T Δt ε rmax ε_jump r_jump V₀) ε rmax

/-- Unnormalized output matrix $V_1 V_1^\dagger$ of the alternative pre-truncation scheme. -/
def altTruncLowRankIFStepMat (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n n ℂ :=
  (altTruncLowRankIFStepFactor U L T Δt ε rmax ε_jump r_jump V₀).mat

/-- Trace-normalized CPTP update of the alternative pre-truncation scheme. -/
def altTruncLowRankIFCPTPStep (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    Matrix n n ℂ :=
  traceNormalize (altTruncLowRankIFStepMat U L T Δt ε rmax ε_jump r_jump V₀)

/-- The unnormalized output $V_1 V_1^\dagger$ of the alternative pre-truncation scheme is
always positive semidefinite. -/
theorem altTruncLowRankIFStepMat_posSemidef (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (altTruncLowRankIFStepMat U L T Δt ε rmax ε_jump r_jump V₀).PosSemidef :=
  (altTruncLowRankIFStepFactor U L T Δt ε rmax ε_jump r_jump V₀).mat_posSemidef

/-- The column count of the alternative pre-truncation step factor $V_1$ is at most
$r_{\max}$. -/
theorem rankVal_altTruncLowRankIFStepFactor_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (altTruncLowRankIFStepFactor U L T Δt ε rmax ε_jump r_jump V₀).rankVal ≤ rmax :=
  truncateBlockFactor_rankVal_le _ ε rmax

/-- The matrix rank of the alternative pre-truncation step output $V_1 V_1^\dagger$ never
exceeds $r_{\max}$. -/
theorem rank_altTruncLowRankIFStepMat_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (altTruncLowRankIFStepMat U L T Δt ε rmax ε_jump r_jump V₀).rank ≤ rmax := by
  rw [altTruncLowRankIFStepMat, altTruncLowRankIFStepFactor, truncateBlockFactor_mat]
  exact rank_spsdTruncatedSVD_le_rmax _ ε rmax

/-- Kraus representation of the outer truncation step in the alternative pre-truncation
scheme. -/
theorem altTruncLowRankIFStepMat_eq_kraus (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    let W := altTruncLowRankIFStepCols U L T Δt ε rmax ε_jump r_jump V₀
    let K := spsdTruncKrausOp (Matrix.posSemidef_self_mul_conjTranspose W) ε rmax
    altTruncLowRankIFStepMat U L T Δt ε rmax ε_jump r_jump V₀ = K * (W * Wᴴ) * Kᴴ := by
  dsimp only
  rw [altTruncLowRankIFStepMat, altTruncLowRankIFStepFactor, truncateBlockFactor_mat]
  exact spsdTruncatedSVD_eq_kraus _ ε rmax

/-- The trace-normalized alternative pre-truncation step yields a valid unit-trace density
matrix whenever $\mathrm{Re}\,\mathrm{Tr}(V_1 V_1^\dagger) > 0$. -/
theorem altTruncLowRankIFCPTPStep_isDensityMatrix (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ)
    (htr : 0 < (altTruncLowRankIFStepMat U L T Δt ε rmax ε_jump r_jump V₀).trace.re) :
    (altTruncLowRankIFCPTPStep U L T Δt ε rmax ε_jump r_jump V₀).IsDensityMatrix :=
  traceNormalize_isDensityMatrix
    (altTruncLowRankIFStepMat_posSemidef U L T Δt ε rmax ε_jump r_jump V₀) htr

/-- The trace-normalized alternative pre-truncation density matrix has rank at most
$r_{\max}$. -/
theorem rank_altTruncLowRankIFCPTPStep_le (U : ℝ → Matrix n n ℂ) (L : Matrix n n ℂ)
    {s : ℕ} (T : ButcherTableau s) (Δt : ℝ) (ε : ℝ) (rmax : ℕ)
    (ε_jump : ℝ) (r_jump : ℕ) {r₀ : ℕ} (V₀ : Matrix n (Fin r₀) ℂ) :
    (altTruncLowRankIFCPTPStep U L T Δt ε rmax ε_jump r_jump V₀).rank ≤ rmax := by
  rw [altTruncLowRankIFCPTPStep, traceNormalize_apply]
  exact (rank_smul_le _ _).trans
    (rank_altTruncLowRankIFStepMat_le U L T Δt ε rmax ε_jump r_jump V₀)

end AlternativeTruncation

end Papers.arxiv_2409_08898
