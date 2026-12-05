module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Dunckley and Bryn Davies,
"Hierarchical band gaps in complex periodic systems", arXiv:2401.06689 (v1),
https://arxiv.org/abs/2401.06689. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Spectral.JacobiOperator.FloquetBloch
public import Mathlib.Data.List.Intervals
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable

/-!
# Problem Setting: Transfer Matrices and Floquet–Bloch Dispersion

This module formalizes the matrix-algebraic setup and discrete Floquet–Bloch problem setting of
Lucas Dunckley and Bryn Davies, *Hierarchical band gaps in complex periodic systems*,
`arXiv:2401.06689v1` (`hierarchical_ljd.tex`, Sections 1 and 2,
together with the range-product notation of equation (3.1)):

1. **Hyperbolic set $\mathcal{M}$ and symplectic transfer subset $\mathcal{T}$ (Section 1)**:
- the hyperbolic locus $\mathcal{M} = \{M \in \mathrm{SL}_2(\mathbb{R}) : |\mathrm{tr}(M)| > 2\}$
  (`hyperbolicSet`), the $\mathrm{GL}_2(\mathbb{R})$ similarity product trace formula $\mathrm{tr}(A
  B) = \alpha a + d / \alpha$ (`trace_mul_of_similar_diag`), and uncountable multiplicative
  non-closure of $\mathcal{M}$ (`uncountable_mem_hyperbolicSet_mul_not_mem`,
  `not_mulClosed_hyperbolicSet`);
- the inclusive range product $\Pi_k^l = \prod_{i=k}^l T(T_i)$ (`transferRangeProd`) of symplectic
  transfer matrices $T(t) = \begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix}$, its left/right splitting
  recurrences, unimodularity, and agreement with `Matrix.symplecticTransferProd` on $\{1, \dots,
  n\}$;
- the symplectic transfer subset $\mathcal{T} = \{T(t) \in \mathrm{SL}_2(\mathbb{R}) : |t| > 2\}$
  (`transferSubset`) and its strict inclusion $\mathcal{T} \subset \mathcal{M}$
  (`transferSubset_ssubset_hyperbolicSet`).
2. **Modulated difference equations and Floquet–Bloch dispersion (Section 2,
`\label{sec:problem}`)**:
- real and complex solutions of the canonical on-site modulated nearest-neighbor difference equation
  $g(i + 1) + g(i - 1) + V(i) g(i) = F(i, \omega) g(i)$ (`IsModulatedDiffSolution`,
  `IsComplexModulatedDiffSolution`), site transfer parameter $t_i(\omega) = V(i) - F(i, \omega)$
  (`siteParam`), and equivalence with the first-order state-vector recurrence $\mathbf{u}_{i+1} =
  -T_i \mathbf{u}_i$ (`isModulatedDiffSolution_iff_stateVec`,
  `isComplexModulatedDiffSolution_iff_stateVec`);
- unit-cell state propagation across $\{1, \dots, n\}$ (`unitStateVec_unitCell_propagation`,
  `unitStateVec_unitCell_propagation_complex`) and trace equality between the reverse-ordered
  monodromy matrix and the forward unit-cell transfer product `unitCellForwardProd`
  (`trace_unitMonodromy_eq_unitCellForwardProd`);
- Floquet–Bloch modes (`IsModulatedBlochMode`), the dispersion relation $2 \cos(n k) = (-1)^n
  \mathrm{tr}(\prod_{i=1}^n T_i)$ (`exists_isModulatedBlochMode_iff_dispersion`), Brillouin-zone and
  real-quasimomentum pass-band characterizations (`exists_brillouin_isModulatedBlochMode_iff`,
  `exists_real_isModulatedBlochMode_iff`), and stop-band exclusion of Bloch modes and bounded
  nonzero solutions (`not_exists_isModulatedBlochMode_iff_gt_two`,
  `eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band`,
  `eq_zero_of_isComplexModulatedDiffSolution_of_bdd_of_stop_band`).
3. **Hierarchical band gaps (Section 2, Definition 2.1)**:
- interval-indexed (`IsHierarchicalBandGap`) and general open-set-indexed
  (`IsHierarchicalBandGapOn`) hierarchical band gaps, their equivalence on open intervals $(a, b)$
  (`IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo`), high-frequency ray characterization
  on $(a, \infty)$ (`isHierarchicalBandGapOn_Ioi_iff`), and stop-band consequences for periodic
  modulated difference equations.

## Main declarations

- `Papers.«arxiv-2401.06689».hyperbolicSet`, `Papers.«arxiv-2401.06689».trace_mul_of_similar_diag`,
  `Papers.«arxiv-2401.06689».uncountable_mem_hyperbolicSet_mul_not_mem`,
  `Papers.«arxiv-2401.06689».not_mulClosed_hyperbolicSet`: hyperbolic locus $\mathcal{M}$ in
  $\mathrm{SL}_2(\mathbb{R})$ and multiplicative non-closure.
- `Papers.«arxiv-2401.06689».transferRangeProd`, `Papers.«arxiv-2401.06689».transferRangeProd_self`,
  `Papers.«arxiv-2401.06689».transferRangeProd_cons_left`,
  `Papers.«arxiv-2401.06689».transferRangeProd_snoc_right`,
  `Papers.«arxiv-2401.06689».det_transferRangeProd`,
  `Papers.«arxiv-2401.06689».transferRangeProd_one_eq_symplecticTransferProd`: range-indexed
  transfer matrix products $\Pi_k^l$.
- `Papers.«arxiv-2401.06689».transferSubset`,
  `Papers.«arxiv-2401.06689».transferSubset_subset_hyperbolicSet`,
  `Papers.«arxiv-2401.06689».transferSubset_ssubset_hyperbolicSet`: symplectic transfer subset
  $\mathcal{T} \subset \mathcal{M}$.
- `Papers.«arxiv-2401.06689».IsModulatedDiffSolution`,
  `Papers.«arxiv-2401.06689».IsComplexModulatedDiffSolution`, `Papers.«arxiv-2401.06689».siteParam`,
  `Papers.«arxiv-2401.06689».isModulatedDiffSolution_iff_stateVec`,
  `Papers.«arxiv-2401.06689».unitCellForwardProd`,
  `Papers.«arxiv-2401.06689».unitStateVec_unitCell_propagation`,
  `Papers.«arxiv-2401.06689».trace_unitMonodromy_eq_unitCellForwardProd`: modulated difference
  equation and unit-cell transfer propagation.
- `Papers.«arxiv-2401.06689».IsModulatedBlochMode`,
  `Papers.«arxiv-2401.06689».exists_isModulatedBlochMode_iff_dispersion`,
  `Papers.«arxiv-2401.06689».exists_brillouin_isModulatedBlochMode_iff`,
  `Papers.«arxiv-2401.06689».exists_real_isModulatedBlochMode_iff`,
  `Papers.«arxiv-2401.06689».not_exists_isModulatedBlochMode_iff_gt_two`,
  `Papers.«arxiv-2401.06689».eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band`: Floquet–Bloch
  dispersion and stop-band characterizations.
- `Papers.«arxiv-2401.06689».IsHierarchicalBandGap`,
  `Papers.«arxiv-2401.06689».IsHierarchicalBandGapOn`,
  `Papers.«arxiv-2401.06689».IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo`,
  `Papers.«arxiv-2401.06689».isHierarchicalBandGapOn_Ioi_iff`,
  `Papers.«arxiv-2401.06689».IsHierarchicalBandGapOn.isHierarchicalBandGap_of_Ioi`,
  `Papers.«arxiv-2401.06689».IsHierarchicalBandGapOn.not_exists_isModulatedBlochMode`,
  `Papers.«arxiv-2401.06689».IsHierarchicalBandGapOn.eq_zero_of_isModulatedDiffSolution_of_bdd`:
  hierarchical band gaps on open intervals, open sets, and high-frequency rays, and their stop-band
  consequences.

## Source correspondence

- Section 1, equations (1.1)–(1.3) (lines 62–76): `hyperbolicSet`, `trace_mul_of_similar_diag`,
  `uncountable_mem_hyperbolicSet_mul_not_mem`, `not_mulClosed_hyperbolicSet`.
- Section 1, equation (1.4) (lines 85–90): `transferSubset`,
  `symplecticTransferSL_mem_transferSubset_iff`, `transferSubset_subset_hyperbolicSet`,
  `transferSubset_ssubset_hyperbolicSet`.
- Section 3, equation `\label{eq:pf_1}` (lines 152–158): `transferRangeProd`,
  `transferRangeProd_self`, `transferRangeProd_cons_left`, `transferRangeProd_snoc_right`,
  `det_transferRangeProd`, `transferRangeProd_one_eq_symplecticTransferProd`.
- Section 2 (`\label{sec:problem}`), equations `\label{eq:difference}`, `\label{eq:system_1}`,
  `\label{eq:matrix_1}`, `\label{eq:unitcell}` (lines 97–120): `IsModulatedDiffSolution`,
  `IsComplexModulatedDiffSolution`, `siteParam`, `isModulatedDiffSolution_iff_stateVec`,
  `isComplexModulatedDiffSolution_iff_stateVec`, `unitCellForwardProd`,
  `unitStateVec_unitCell_propagation`, `trace_unitMonodromy_eq_unitCellForwardProd`.
- Section 2, equations `\label{eq:FB}` and `\label{dispersion}` (lines 121–133):
  `IsModulatedBlochMode`, `exists_isModulatedBlochMode_iff_dispersion`,
  `exists_brillouin_isModulatedBlochMode_iff`, `exists_real_isModulatedBlochMode_iff`,
  `not_exists_isModulatedBlochMode_iff_gt_two`,
  `eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band`,
  `eq_zero_of_isComplexModulatedDiffSolution_of_bdd_of_stop_band`.
- Section 2, Definition 2.1, equations `\label{eq:hierarchical_def}` and
  `\label{eq:hierarchical_def2}` (lines 134–143): `IsHierarchicalBandGap`,
  `IsHierarchicalBandGapOn`, `IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo`,
  `isHierarchicalBandGapOn_Ioi_iff`, `IsHierarchicalBandGapOn.isHierarchicalBandGap_of_Ioi`.
-/

public section

namespace Papers.arxiv_2401_06689

/-! ### 1. Hyperbolic Set $\mathcal{M}$, Range Products $\Pi_k^l$, and Subset $\mathcal{T}$ -/

/-- The hyperbolic set $\mathcal{M} = \{M \in \mathrm{SL}_2(\mathbb{R}) : |\mathrm{tr}(M)| > 2\}$
of real unimodular $2 \times 2$ matrices whose trace strictly exceeds $2$ in absolute value. -/
def hyperbolicSet : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  {M | 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|}

lemma hyperbolicSet_def :
    hyperbolicSet =
      {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace|} := by
  rfl

@[simp, grind =] lemma mem_hyperbolicSet_iff {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} :
    M ∈ hyperbolicSet ↔ 2 < |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rfl

/-- Membership in `hyperbolicSet` coincides with `Matrix.SpecialLinearGroup.IsHyperbolic`. -/
theorem mem_hyperbolicSet_iff_isHyperbolic (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    M ∈ hyperbolicSet ↔ M.IsHyperbolic := by
  rw [mem_hyperbolicSet_iff, Matrix.SpecialLinearGroup.isHyperbolic_iff]

/-- Similarity product trace formula: if $P \in \mathrm{GL}_2(\mathbb{R})$, $\alpha \ne 0$,
$P^{-1} A P = \mathrm{diag}(\alpha, 1 / \alpha)$, and
$P^{-1} B P = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, then
$\mathrm{tr}(A B) = \alpha a + d / \alpha$. -/
theorem trace_mul_of_similar_diag {P : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {α a b c d : ℝ} (hα : α ≠ 0)
    (hA : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * A * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![α, 1 / α])
    (hB : (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * B * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![a, b], ![c, d]]) :
    (A * B).trace = α * a + d / α := by
  let Pm : Matrix (Fin 2) (Fin 2) ℝ := P
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹
  have hPP : Pm * Pi = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hconj : Pi * (A * B) * Pm =
      Matrix.diagonal ![α, 1 / α] * Matrix.of ![![a, b], ![c, d]] := by
    calc Pi * (A * B) * Pm = Pi * A * (Pm * Pi) * B * Pm := by simp [hPP, Matrix.mul_assoc]
      _ = (Pi * A * Pm) * (Pi * B * Pm) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![α, 1 / α] * Matrix.of ![![a, b], ![c, d]] := by rw [hA, hB]
  have htr : (A * B).trace = α * a + (1 / α) * d := by
    rw [← Matrix.trace_conj_generalLinearGroup P (A * B), hconj, Matrix.trace_fin_two]
    simp [Matrix.diagonal_mul]
  apply mul_left_cancel₀ hα
  rw [htr, mul_add, mul_add, ← mul_assoc α (1 / α), one_div, mul_inv_cancel₀ hα, one_mul,
    mul_div_cancel₀ _ hα]

/-- Uncountable multiplicative non-closure of $\mathcal{M}$: for every $A \in \mathcal{M}$, the
subtype of matrices $B \in \mathcal{M}$ whose product $A B$ lies outside $\mathcal{M}$ is
uncountable. -/
theorem uncountable_mem_hyperbolicSet_mul_not_mem {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hA : A ∈ hyperbolicSet) :
    Uncountable
      {B : Matrix.SpecialLinearGroup (Fin 2) ℝ | B ∈ hyperbolicSet ∧ A * B ∉ hyperbolicSet} := by
  obtain ⟨α, P, hα, hAdiag⟩ :=
    ((mem_hyperbolicSet_iff_isHyperbolic A).mp hA).exists_gl2_conj_diagonal
  have hα0 : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα; linarith
  have habs_pos : 0 < |α| := by linarith
  have hAdiag' :
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) *
          (P : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![α, 1 / α] := by
    simpa only [one_div] using hAdiag
  let t : ℝ → ℝ := fun s ↦ if 0 < α then s else -s
  let C : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun s ↦ Matrix.symplecticTransferSL (t s)
  let B : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℝ := fun s ↦ (C s).conjRightGL P⁻¹
  let Pm : Matrix (Fin 2) (Fin 2) ℝ := P
  let Pi : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹
  have hPiPm : Pi * Pm = 1 := by simp [Pm, Pi, ← Matrix.coe_units_inv]
  have hB_conj (s : ℝ) :
      Pi * (B s : Matrix (Fin 2) (Fin 2) ℝ) * Pm = Matrix.of ![![0, -1], ![1, t s]] := by
    have hBs : (B s : Matrix (Fin 2) (Fin 2) ℝ) = Pm * (C s : Matrix (Fin 2) (Fin 2) ℝ) * Pi := by
      simp [B, Pm, Pi, ← Matrix.coe_units_inv]
    calc Pi * (B s : Matrix (Fin 2) (Fin 2) ℝ) * Pm
        = (Pi * Pm) * (C s : Matrix (Fin 2) (Fin 2) ℝ) * (Pi * Pm) := by
          rw [hBs]; simp only [Matrix.mul_assoc]
      _ = (C s : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hPiPm, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.of ![![0, -1], ![1, t s]] := by
          simp [C, Matrix.symplecticTransfer_def]
  have hB_inj : Function.Injective B := by
    intro s₁ s₂ hs
    have h11 : (Pi * (B s₁ : Matrix (Fin 2) (Fin 2) ℝ) * Pm) 1 1 =
        (Pi * (B s₂ : Matrix (Fin 2) (Fin 2) ℝ) * Pm) 1 1 := by rw [hs]
    rw [hB_conj s₁, hB_conj s₂] at h11
    simp only [t, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11
    split_ifs at h11 with hpos
    · exact h11
    · linarith
  have hB_mem {s : ℝ} (hs : s ∈ Set.Ioo (2 : ℝ) (2 * |α|)) :
      B s ∈ hyperbolicSet ∧ A * B s ∉ hyperbolicSet := by
    rcases hs with ⟨hs2, hs_upper⟩
    constructor
    · rw [mem_hyperbolicSet_iff_isHyperbolic]
      simp only [B, Matrix.SpecialLinearGroup.isHyperbolic_conjRightGL, C,
        Matrix.isHyperbolic_symplecticTransferSL_iff, t]
      split_ifs <;> simp [abs_of_pos (by linarith : 0 < s), hs2]
    · rw [mem_hyperbolicSet_iff, not_lt, Matrix.SpecialLinearGroup.coe_mul,
        trace_mul_of_similar_diag hα0 hAdiag' (hB_conj s)]
      have htr_eq : α * 0 + t s / α = s / |α| := by
        simp only [mul_zero, zero_add, t]
        by_cases hpos : 0 < α
        · simp [hpos, abs_of_pos hpos]
        · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα0
          simp only [hpos, ↓reduceIte, abs_of_neg hneg]; ring
      rw [htr_eq, abs_of_pos (div_pos (by linarith) habs_pos)]
      exact ((div_lt_iff₀ habs_pos).mpr hs_upper).le
  have hIoo_nc : ¬(Set.Ioo (2 : ℝ) (2 * |α|)).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]; linarith
  have hIoo_uncount : Uncountable (Set.Ioo (2 : ℝ) (2 * |α|)) :=
    not_countable_iff.mp (by rwa [Set.countable_coe_iff])
  let emb : Set.Ioo (2 : ℝ) (2 * |α|) →
      {B : Matrix.SpecialLinearGroup (Fin 2) ℝ | B ∈ hyperbolicSet ∧ A * B ∉ hyperbolicSet} :=
    fun x ↦ ⟨B x.1, hB_mem x.2⟩
  exact Function.Injective.uncountable (f := emb) fun x y hxy ↦
    Subtype.ext (hB_inj (congrArg Subtype.val hxy))

/-- The hyperbolic set $\mathcal{M}$ is not closed under matrix multiplication in
$\mathrm{SL}_2(\mathbb{R})$. -/
theorem not_mulClosed_hyperbolicSet :
    ∃ A ∈ hyperbolicSet, ∃ B ∈ hyperbolicSet, A * B ∉ hyperbolicSet := by
  let A : Matrix.SpecialLinearGroup (Fin 2) ℝ := Matrix.symplecticTransferSL 3
  have hA : A ∈ hyperbolicSet := by
    simp only [A, mem_hyperbolicSet_iff, Matrix.coe_symplecticTransferSL,
      Matrix.trace_symplecticTransfer]
    norm_num
  have hUnc := uncountable_mem_hyperbolicSet_mul_not_mem hA
  have hne : Nonempty
      {B : Matrix.SpecialLinearGroup (Fin 2) ℝ | B ∈ hyperbolicSet ∧ A * B ∉ hyperbolicSet} := by
    by_contra! hempty
    exact @not_countable _ hUnc inferInstance
  obtain ⟨⟨B, hB, hAB⟩⟩ := hne
  exact ⟨A, hA, B, hB, hAB⟩

/-- Inclusive range product $\Pi_k^l = \prod_{i=k}^l T(T_i)$ of symplectic transfer matrices
$T(T_i) = \begin{pmatrix} 0 & -1 \\ 1 & T_i \end{pmatrix}$ in ascending index order over
$k \le i \le l$ (equal to $I_2$ when $l < k$). -/
def transferRangeProd (T : ℕ → ℝ) (k l : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.Ico k (l + 1)).map (fun i ↦ Matrix.symplecticTransfer (T i))).prod

lemma transferRangeProd_def (T : ℕ → ℝ) (k l : ℕ) :
    transferRangeProd T k l =
      ((List.Ico k (l + 1)).map (fun i ↦ Matrix.symplecticTransfer (T i))).prod := by
  rfl

/-- Empty range product: when $l < k$, $\Pi_k^l = I_2$. -/
theorem transferRangeProd_of_lt (T : ℕ → ℝ) {k l : ℕ} (h : l < k) :
    transferRangeProd T k l = 1 := by
  rw [transferRangeProd_def, List.Ico.eq_nil_of_le (Nat.succ_le_of_lt h)]
  simp only [List.map_nil, List.prod_nil]

/-- Single-factor range product $\Pi_k^k = T(T_k)$. -/
@[simp, grind =] theorem transferRangeProd_self (T : ℕ → ℝ) (k : ℕ) :
    transferRangeProd T k k = Matrix.symplecticTransfer (T k) := by
  rw [transferRangeProd_def, List.Ico.succ_singleton, List.map_singleton, List.prod_singleton]

/-- Left-factor splitting $\Pi_k^l = T(T_k) \cdot \Pi_{k+1}^l$ whenever $k \le l$. -/
theorem transferRangeProd_cons_left (T : ℕ → ℝ) {k l : ℕ} (h : k ≤ l) :
    transferRangeProd T k l =
      Matrix.symplecticTransfer (T k) * transferRangeProd T (k + 1) l := by
  rw [transferRangeProd_def, transferRangeProd_def, List.Ico.eq_cons (Nat.lt_succ_of_le h),
    List.map_cons, List.prod_cons]

/-- Right-factor splitting $\Pi_k^{l+1} = \Pi_k^l \cdot T(T_{l+1})$ whenever $k \le l + 1$. -/
theorem transferRangeProd_snoc_right (T : ℕ → ℝ) {k l : ℕ} (h : k ≤ l + 1) :
    transferRangeProd T k (l + 1) =
      transferRangeProd T k l * Matrix.symplecticTransfer (T (l + 1)) := by
  have hIco : List.Ico k (l + 2) = List.Ico k (l + 1) ++ [l + 1] := List.Ico.succ_top h
  rw [transferRangeProd_def, transferRangeProd_def, hIco, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]

/-- Every inclusive range product $\Pi_k^l$ of symplectic transfer matrices has determinant $1$. -/
@[simp, grind =] theorem det_transferRangeProd (T : ℕ → ℝ) (k l : ℕ) :
    (transferRangeProd T k l).det = 1 := by
  rw [transferRangeProd_def]
  generalize List.Ico k (l + 1) = idxs
  induction idxs with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.det_one]
  | cons i rest ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul, Matrix.det_symplecticTransfer, one_mul, ih]

/-- Over the unit cell $\{1, \dots, n\}$, `transferRangeProd T 1 n` coincides with
`Matrix.symplecticTransferProd (fun i : Fin n ↦ T ((i : ℕ) + 1))`. -/
theorem transferRangeProd_one_eq_symplecticTransferProd (T : ℕ → ℝ) (n : ℕ) :
    transferRangeProd T 1 n =
      Matrix.symplecticTransferProd (fun i : Fin n ↦ T ((i : ℕ) + 1)) := by
  induction n with
  | zero => rw [transferRangeProd_of_lt T Nat.zero_lt_one, Matrix.symplecticTransferProd_zero]
  | succ m ih =>
    rw [transferRangeProd_snoc_right T (Nat.succ_le_succ (Nat.zero_le m)), ih,
      Matrix.symplecticTransferProd_snoc]
    rfl

/-- The symplectic transfer subset
$\mathcal{T} = \{T(t) \in \mathrm{SL}_2(\mathbb{R}) : |t| > 2\}$ of hyperbolic one-step transfer
matrices. -/
def transferSubset : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ) :=
  {M | ∃ t : ℝ, 2 < |t| ∧ M = Matrix.symplecticTransferSL t}

lemma transferSubset_def :
    transferSubset =
      {M : Matrix.SpecialLinearGroup (Fin 2) ℝ |
        ∃ t : ℝ, 2 < |t| ∧ M = Matrix.symplecticTransferSL t} := by
  rfl

@[simp, grind =] lemma mem_transferSubset_iff {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} :
    M ∈ transferSubset ↔ ∃ t : ℝ, 2 < |t| ∧ M = Matrix.symplecticTransferSL t := by
  rfl

/-- `Matrix.symplecticTransferSL t` belongs to $\mathcal{T}$ if and only if $2 < |t|$. -/
@[grind =] theorem symplecticTransferSL_mem_transferSubset_iff (t : ℝ) :
    Matrix.symplecticTransferSL t ∈ transferSubset ↔ 2 < |t| := by
  simp only [mem_transferSubset_iff, Matrix.symplecticTransferSL_inj, exists_eq_right']

/-- Every matrix in the symplectic transfer subset $\mathcal{T}$ belongs to the hyperbolic set
$\mathcal{M}$. -/
theorem transferSubset_subset_hyperbolicSet : transferSubset ⊆ hyperbolicSet := by
  rintro M ⟨t, ht, rfl⟩
  simp only [mem_hyperbolicSet_iff, Matrix.coe_symplecticTransferSL,
    Matrix.trace_symplecticTransfer]
  exact ht

/-- The symplectic transfer subset $\mathcal{T}$ is a strict subset of the hyperbolic set
$\mathcal{M}$. -/
theorem transferSubset_ssubset_hyperbolicSet : transferSubset ⊂ hyperbolicSet := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨transferSubset_subset_hyperbolicSet, fun heq ↦ ?_⟩
  let M : Matrix.SpecialLinearGroup (Fin 2) ℝ := Matrix.symplecticTransferNegSL 3
  have hM_hyp : M ∈ hyperbolicSet := by
    simp only [M, mem_hyperbolicSet_iff, Matrix.coe_symplecticTransferNegSL,
      Matrix.trace_symplecticTransferNeg]
    norm_num
  obtain ⟨t, -, ht⟩ := mem_transferSubset_iff.mp (heq ▸ hM_hyp)
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (Matrix.symplecticTransferSL t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by rw [ht]
  simp only [M, Matrix.coe_symplecticTransferNegSL, Matrix.symplecticTransferNeg_apply_zero_one,
    Matrix.coe_symplecticTransferSL, Matrix.symplecticTransfer_apply_zero_one] at h01
  norm_num at h01

/-! ### 2. Modulated Difference Equation and Floquet–Bloch Dispersion -/

/-- A real lattice sequence $g \colon \mathbb{Z} \to \mathbb{R}$ solves the on-site modulated
difference equation with potential $V \colon \mathbb{Z} \to \mathbb{R}$ and frequency modulation
$F \colon \mathbb{Z} \to \mathbb{R} \to \mathbb{R}$ at eigenvalue $\omega \in \mathbb{R}$ if
$g(i + 1) + g(i - 1) + V(i) g(i) = F(i, \omega) g(i)$ for all $i \in \mathbb{Z}$. -/
def IsModulatedDiffSolution (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, g (i + 1) + g (i - 1) + V i * g i = F i ω * g i

lemma isModulatedDiffSolution_def (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℝ) :
    IsModulatedDiffSolution V F ω g =
      ∀ i : ℤ, g (i + 1) + g (i - 1) + V i * g i = F i ω * g i := by
  rfl

@[simp, grind =] lemma isModulatedDiffSolution_iff (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ)
    (g : ℤ → ℝ) :
    IsModulatedDiffSolution V F ω g ↔
      ∀ i : ℤ, g (i + 1) + g (i - 1) + V i * g i = F i ω * g i := by
  rfl

/-- A complex lattice sequence $g \colon \mathbb{Z} \to \mathbb{C}$ solves the on-site modulated
difference equation with real potential $V$ and modulation $F$ at eigenvalue $\omega \in \mathbb{R}$
if $g(i + 1) + g(i - 1) + V(i) g(i) = F(i, \omega) g(i)$ for all $i \in \mathbb{Z}$. -/
def IsComplexModulatedDiffSolution (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℂ) : Prop :=
  ∀ i : ℤ, g (i + 1) + g (i - 1) + (V i : ℂ) * g i = (F i ω : ℂ) * g i

lemma isComplexModulatedDiffSolution_def (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℂ) :
    IsComplexModulatedDiffSolution V F ω g =
      ∀ i : ℤ, g (i + 1) + g (i - 1) + (V i : ℂ) * g i = (F i ω : ℂ) * g i := by
  rfl

@[simp, grind =] lemma isComplexModulatedDiffSolution_iff (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ)
    (g : ℤ → ℂ) :
    IsComplexModulatedDiffSolution V F ω g ↔
      ∀ i : ℤ, g (i + 1) + g (i - 1) + (V i : ℂ) * g i = (F i ω : ℂ) * g i := by
  rfl

/-- Every real solution of `IsModulatedDiffSolution V F ω` lifts via $\mathbb{R} \hookrightarrow
\mathbb{C}$ to a complex solution of `IsComplexModulatedDiffSolution V F ω`. -/
theorem IsModulatedDiffSolution.toComplex {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {g : ℤ → ℝ}
    (hg : IsModulatedDiffSolution V F ω g) :
    IsComplexModulatedDiffSolution V F ω (fun i ↦ (g i : ℂ)) := by
  rw [isComplexModulatedDiffSolution_iff]
  intro i
  exact_mod_cast hg i

/-- Real part of any complex solution of `IsComplexModulatedDiffSolution V F ω`. -/
theorem IsComplexModulatedDiffSolution.re {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {g : ℤ → ℂ}
    (hg : IsComplexModulatedDiffSolution V F ω g) :
    IsModulatedDiffSolution V F ω (fun i ↦ (g i).re) := by
  rw [isModulatedDiffSolution_iff]
  intro i
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re (hg i)

/-- Imaginary part of any complex solution of `IsComplexModulatedDiffSolution V F ω`. -/
theorem IsComplexModulatedDiffSolution.im {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {g : ℤ → ℂ}
    (hg : IsComplexModulatedDiffSolution V F ω g) :
    IsModulatedDiffSolution V F ω (fun i ↦ (g i).im) := by
  rw [isModulatedDiffSolution_iff]
  intro i
  simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] using congrArg Complex.im (hg i)

/-- Equivalence between `IsModulatedDiffSolution V F ω g` and the homogeneous unit-hopping
difference equation `JacobiOperator.IsUnitDiffSolution (fun i ↦ V i - F i ω) g`. -/
theorem isModulatedDiffSolution_iff_isUnitDiffSolution (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ)
    (g : ℤ → ℝ) :
    IsModulatedDiffSolution V F ω g ↔
      JacobiOperator.IsUnitDiffSolution (fun i ↦ V i - F i ω) g := by
  simp only [isModulatedDiffSolution_iff, JacobiOperator.isUnitDiffSolution_iff]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Equivalence between `IsComplexModulatedDiffSolution V F ω g` and
`JacobiOperator.IsComplexUnitDiffSolution (fun i ↦ V i - F i ω) g`. -/
theorem isComplexModulatedDiffSolution_iff_isComplexUnitDiffSolution (V : ℤ → ℝ)
    (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℂ) :
    IsComplexModulatedDiffSolution V F ω g ↔
      JacobiOperator.IsComplexUnitDiffSolution (fun i ↦ V i - F i ω) g := by
  simp only [isComplexModulatedDiffSolution_iff, JacobiOperator.isComplexUnitDiffSolution_iff,
    Complex.ofReal_sub]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Site transfer parameter $t_i(\omega) = V(i) - F(i, \omega)$ at lattice index $i \in \mathbb{Z}$
and frequency $\omega \in \mathbb{R}$. -/
def siteParam (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (i : ℤ) : ℝ :=
  V i - F i ω

lemma siteParam_def (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (i : ℤ) :
    siteParam V F ω i = V i - F i ω := by
  rfl

@[simp, grind =] lemma siteParam_apply (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (i : ℤ) :
    siteParam V F ω i = V i - F i ω := by
  rfl

/-- Periodicity of `siteParam V F ω` when $V$ and $i \mapsto F(i, \omega)$ share period $p$. -/
theorem periodic_siteParam {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {p : ℤ}
    (hV : Function.Periodic V p) (hF : Function.Periodic (fun i ↦ F i ω) p) :
    Function.Periodic (siteParam V F ω) p := fun i ↦ by
  simp only [siteParam_apply, hV i, hF i]

/-- First-order transfer-matrix reformulation for real solutions: `IsModulatedDiffSolution V F ω g`
holds if and only if $\mathbf{u}_{i+1} = -T(V(i) - F(i, \omega)) \mathbf{u}_i$ for all
$i \in \mathbb{Z}$, where $\mathbf{u}_i = (g(i - 1), g(i))^\top$. -/
theorem isModulatedDiffSolution_iff_stateVec (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (g : ℤ → ℝ) :
    IsModulatedDiffSolution V F ω g ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec g (i + 1) =
          (-Matrix.symplecticTransfer (siteParam V F ω i)).mulVec
            (JacobiOperator.unitStateVec g i) := by
  rw [isModulatedDiffSolution_iff_isUnitDiffSolution,
    JacobiOperator.isUnitDiffSolution_iff_symplecticTransfer]
  rfl

/-- First-order transfer-matrix reformulation for complex solutions:
`IsComplexModulatedDiffSolution V F ω g` holds if and only if
$\mathbf{u}_{i+1} = -T(V(i) - F(i, \omega)) \mathbf{u}_i$ for all $i \in \mathbb{Z}$. -/
theorem isComplexModulatedDiffSolution_iff_stateVec (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ)
    (g : ℤ → ℂ) :
    IsComplexModulatedDiffSolution V F ω g ↔
      ∀ i : ℤ,
        JacobiOperator.unitStateVec g (i + 1) =
          (-Matrix.symplecticTransfer (siteParam V F ω i : ℂ)).mulVec
            (JacobiOperator.unitStateVec g i) := by
  rw [isComplexModulatedDiffSolution_iff_isComplexUnitDiffSolution,
    JacobiOperator.isComplexUnitDiffSolution_iff_symplecticTransfer]
  rfl

/-- Forward-ordered unit-cell transfer product $\prod_{i=1}^n T(V(i) - F(i, \omega))$ across the
fundamental cell $\{1, \dots, n\}$. -/
def unitCellForwardProd (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.symplecticTransferProd (fun j : Fin n ↦ siteParam V F ω ((j : ℕ) + 1))

lemma unitCellForwardProd_def (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    unitCellForwardProd V F ω n =
      Matrix.symplecticTransferProd (fun j : Fin n ↦ siteParam V F ω ((j : ℕ) + 1)) := by
  rfl

@[simp, grind =] lemma unitCellForwardProd_zero (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) :
    unitCellForwardProd V F ω 0 = 1 := by
  rw [unitCellForwardProd_def, Matrix.symplecticTransferProd_zero]

/-- Every forward unit-cell transfer product has determinant $1$. -/
@[simp, grind =] theorem det_unitCellForwardProd (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    (unitCellForwardProd V F ω n).det = 1 := by
  rw [unitCellForwardProd_def, Matrix.det_symplecticTransferProd]

/-- `unitCellForwardProd` coincides with `JacobiOperator.unitForwardProd (siteParam V F ω)`. -/
theorem unitCellForwardProd_eq_unitForwardProd (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    unitCellForwardProd V F ω n = JacobiOperator.unitForwardProd (siteParam V F ω) n := by
  rw [unitCellForwardProd_def, JacobiOperator.unitForwardProd_def]

/-- `unitCellForwardProd` agrees with `transferRangeProd` over $\{1, \dots, n\}$. -/
theorem unitCellForwardProd_eq_transferRangeProd (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    unitCellForwardProd V F ω n = transferRangeProd (fun i : ℕ ↦ siteParam V F ω i) 1 n := by
  rw [unitCellForwardProd_def, transferRangeProd_one_eq_symplecticTransferProd]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Unit-cell state propagation for real solutions: across a cell of length $n$,
$\mathbf{u}_{n+1} = (-1)^n M_n(V - F(\cdot, \omega), 1) \mathbf{u}_1$. -/
theorem unitStateVec_unitCell_propagation {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {g : ℤ → ℝ}
    (hg : IsModulatedDiffSolution V F ω g) (n : ℕ) :
    JacobiOperator.unitStateVec g ((n : ℤ) + 1) =
      ((-1 : ℝ) ^ n • JacobiOperator.unitMonodromy (siteParam V F ω) 1 n).mulVec
        (JacobiOperator.unitStateVec g 1) := by
  have hg' : JacobiOperator.IsUnitDiffSolution (siteParam V F ω) g :=
    (isModulatedDiffSolution_iff_isUnitDiffSolution V F ω g).mp hg
  rw [add_comm (n : ℤ) 1]
  exact JacobiOperator.unitStateVec_add_nat_of_isUnitDiffSolution hg' 1 n

/-- Unit-cell state propagation for complex solutions across $\{1, \dots, n\}$. -/
theorem unitStateVec_unitCell_propagation_complex {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ}
    {g : ℤ → ℂ} (hg : IsComplexModulatedDiffSolution V F ω g) (n : ℕ) :
    JacobiOperator.unitStateVec g ((n : ℤ) + 1) =
      ((-1 : ℂ) ^ n •
        (JacobiOperator.unitMonodromy (siteParam V F ω) 1 n).map Complex.ofRealHom).mulVec
        (JacobiOperator.unitStateVec g 1) := by
  have hg' : JacobiOperator.IsComplexUnitDiffSolution (siteParam V F ω) g :=
    (isComplexModulatedDiffSolution_iff_isComplexUnitDiffSolution V F ω g).mp hg
  rw [add_comm (n : ℤ) 1]
  exact JacobiOperator.unitStateVec_add_nat_of_isComplexUnitDiffSolution hg' 1 n

/-- The reverse-ordered unit-cell monodromy matrix and the forward-ordered unit-cell transfer
product `unitCellForwardProd` have identical traces. -/
theorem trace_unitMonodromy_eq_unitCellForwardProd (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) :
    (JacobiOperator.unitMonodromy (siteParam V F ω) 1 n).trace =
      (unitCellForwardProd V F ω n).trace := by
  rw [unitCellForwardProd_eq_unitForwardProd]
  exact JacobiOperator.trace_unitMonodromy_one_eq_unitForwardProd (siteParam V F ω) n

/-- A sequence $g \colon \mathbb{Z} \to \mathbb{C}$ is a *Floquet–Bloch mode* for the modulated
difference equation at frequency $\omega$, period $n$, and quasimomentum $k \in \mathbb{R}$ if $g$
is a nonzero complex solution satisfying $g(i + n) = e^{\mathrm{i} n k} g(i)$ for all
$i \in \mathbb{Z}$. -/
def IsModulatedBlochMode (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) (k : ℝ)
    (g : ℤ → ℂ) : Prop :=
  IsComplexModulatedDiffSolution V F ω g ∧ (∃ i : ℤ, g i ≠ 0) ∧
    ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i

lemma isModulatedBlochMode_def (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ) (k : ℝ)
    (g : ℤ → ℂ) :
    IsModulatedBlochMode V F ω n k g =
      (IsComplexModulatedDiffSolution V F ω g ∧ (∃ i : ℤ, g i ≠ 0) ∧
        ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i) := by
  rfl

@[simp, grind =] lemma isModulatedBlochMode_iff (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ)
    (k : ℝ) (g : ℤ → ℂ) :
    IsModulatedBlochMode V F ω n k g ↔
      IsComplexModulatedDiffSolution V F ω g ∧ (∃ i : ℤ, g i ≠ 0) ∧
        ∀ i : ℤ, g (i + n) = Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * g i := by
  rfl

/-- Equivalence between `IsModulatedBlochMode V F ω n k g` and
`JacobiOperator.IsBlochMode (siteParam V F ω) n k g`. -/
theorem isModulatedBlochMode_iff_isBlochMode (V : ℤ → ℝ) (F : ℤ → ℝ → ℝ) (ω : ℝ) (n : ℕ)
    (k : ℝ) (g : ℤ → ℂ) :
    IsModulatedBlochMode V F ω n k g ↔ JacobiOperator.IsBlochMode (siteParam V F ω) n k g := by
  rw [isModulatedBlochMode_iff, JacobiOperator.isBlochMode_iff,
    isComplexModulatedDiffSolution_iff_isComplexUnitDiffSolution]
  rfl

/-- Every Floquet–Bloch mode satisfies the boundary condition
$\mathbf{u}_{n+1} = e^{\mathrm{i} n k} \mathbf{u}_1$ across the fundamental cell. -/
theorem IsModulatedBlochMode.unitStateVec_unitCell {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ}
    {k : ℝ} {g : ℤ → ℂ} (hg : IsModulatedBlochMode V F ω n k g) :
    JacobiOperator.unitStateVec g ((n : ℤ) + 1) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) • JacobiOperator.unitStateVec g 1 := by
  rcases hg with ⟨-, -, hqp⟩
  ext j; fin_cases j
  · simpa using hqp 0
  · simpa [add_comm (n : ℤ) 1] using hqp 1

/-- **Floquet–Bloch dispersion relation** for $n$-periodic modulated difference equations: when $V$
and $i \mapsto F(i, \omega)$ are $n$-periodic, a Floquet–Bloch mode at quasimomentum
$k \in \mathbb{R}$ exists if and only if
$2 \cos(n k) = (-1)^n \mathrm{tr}(\prod_{i=1}^n T(V(i) - F(i, \omega)))$. -/
theorem exists_isModulatedBlochMode_iff_dispersion {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ}
    (hV : Function.Periodic V (n : ℤ)) (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ))
    (k : ℝ) :
    (∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω n k g) ↔
      2 * Real.cos ((n : ℝ) * k) = (-1 : ℝ) ^ n * (unitCellForwardProd V F ω n).trace := by
  simp only [isModulatedBlochMode_iff_isBlochMode, unitCellForwardProd_eq_unitForwardProd]
  exact JacobiOperator.exists_isBlochMode_iff_dispersion (periodic_siteParam hV hF) k

/-- **Brillouin-zone pass-band characterization**: for $0 < n$ and $n$-periodic $V$ and
$i \mapsto F(i, \omega)$, a Floquet–Bloch mode exists for some quasimomentum
$k \in [-\pi / n, \pi / n)$ if and only if $|\mathrm{tr}(\prod_{i=1}^n T_i)| \le 2$. -/
theorem exists_brillouin_isModulatedBlochMode_iff {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ}
    (hn : 0 < n) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) :
    (∃ k ∈ Set.Ico (-Real.pi / (n : ℝ)) (Real.pi / (n : ℝ)),
      ∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω n k g) ↔
        |(unitCellForwardProd V F ω n).trace| ≤ 2 := by
  simp only [isModulatedBlochMode_iff_isBlochMode, unitCellForwardProd_eq_unitForwardProd]
  exact JacobiOperator.exists_brillouin_isBlochMode_iff_abs_trace_le_two hn
    (periodic_siteParam hV hF)

/-- **Real-quasimomentum pass-band characterization**: for $0 < n$ and $n$-periodic $V$ and
$i \mapsto F(i, \omega)$, a Floquet–Bloch mode exists for some $k \in \mathbb{R}$ if and only if
$|\mathrm{tr}(\prod_{i=1}^n T_i)| \le 2$. -/
theorem exists_real_isModulatedBlochMode_iff {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ}
    (hn : 0 < n) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) :
    (∃ k : ℝ, ∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω n k g) ↔
      |(unitCellForwardProd V F ω n).trace| ≤ 2 := by
  simp only [isModulatedBlochMode_iff_isBlochMode, unitCellForwardProd_eq_unitForwardProd]
  exact JacobiOperator.exists_real_isBlochMode_iff_abs_trace_le_two hn (periodic_siteParam hV hF)

/-- **Stop-band characterization**: for $0 < n$ and $n$-periodic $V$ and $i \mapsto F(i, \omega)$,
no Floquet–Bloch mode exists for any real quasimomentum $k \in \mathbb{R}$ if and only if
$2 < |\mathrm{tr}(\prod_{i=1}^n T_i)|$. -/
theorem not_exists_isModulatedBlochMode_iff_gt_two {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ}
    (hn : 0 < n) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) :
    (¬∃ k : ℝ, ∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω n k g) ↔
      2 < |(unitCellForwardProd V F ω n).trace| := by
  rw [exists_real_isModulatedBlochMode_iff hn hV hF, not_le]

/-- **Stop-band vanishing for bounded real solutions**: when $V$ and $i \mapsto F(i, \omega)$ are
$n$-periodic and $2 < |\mathrm{tr}(\prod_{i=1}^n T_i)|$, every bounded real solution $g$ of the
modulated difference equation vanishes identically on $\mathbb{Z}$. -/
theorem eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ}
    {ω : ℝ} {n : ℕ} (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ))
    (htr : 2 < |(unitCellForwardProd V F ω n).trace|) {g : ℤ → ℝ}
    (hg : IsModulatedDiffSolution V F ω g) (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 := by
  rw [unitCellForwardProd_eq_unitForwardProd] at htr
  exact JacobiOperator.eq_zero_of_isUnitDiffSolution_of_bdd_of_abs_trace_gt_two
    (periodic_siteParam hV hF) htr ((isModulatedDiffSolution_iff_isUnitDiffSolution V F ω g).mp hg)
    hbdd i

/-- **Stop-band vanishing for bounded complex solutions**: when $V$ and $i \mapsto F(i, \omega)$
are $n$-periodic and $2 < |\mathrm{tr}(\prod_{i=1}^n T_i)|$, every bounded complex solution $g$ of
the modulated difference equation vanishes identically on $\mathbb{Z}$. -/
theorem eq_zero_of_isComplexModulatedDiffSolution_of_bdd_of_stop_band {V : ℤ → ℝ}
    {F : ℤ → ℝ → ℝ} {ω : ℝ} {n : ℕ} (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ))
    (htr : 2 < |(unitCellForwardProd V F ω n).trace|) {g : ℤ → ℂ}
    (hg : IsComplexModulatedDiffSolution V F ω g) (hbdd : Bornology.IsBounded (Set.range g))
    (i : ℤ) :
    g i = 0 := by
  rw [unitCellForwardProd_eq_unitForwardProd] at htr
  exact JacobiOperator.eq_zero_of_isComplexUnitDiffSolution_of_bdd_of_abs_trace_gt_two
    (periodic_siteParam hV hF) htr
    ((isComplexModulatedDiffSolution_iff_isComplexUnitDiffSolution V F ω g).mp hg) hbdd i

/-! ### 3. Hierarchical Band Gaps -/

/-- Given $n \in \mathbb{N}$ and constituent parameter functions
$t_i \colon \mathbb{R} \to \mathbb{R}$ ($i \in \mathrm{Fin}\,n$), a nonempty open interval
$(a, b) \subset \mathbb{R}$ ($a < b$) is a *hierarchical band gap* if for every $\omega \in (a, b)$,
both $|\mathrm{tr}\,T(t_i(\omega))| > 2$ for all $i \in \mathrm{Fin}\,n$ and
$|\mathrm{tr}(\prod_{i=0}^{n-1} T(t_i(\omega)))| > 2$. -/
def IsHierarchicalBandGap {n : ℕ} (t : Fin n → ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ∀ ω ∈ Set.Ioo a b,
    (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
      2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace|

lemma isHierarchicalBandGap_def {n : ℕ} (t : Fin n → ℝ → ℝ) (a b : ℝ) :
    IsHierarchicalBandGap t a b =
      (a < b ∧ ∀ ω ∈ Set.Ioo a b,
        (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace|) := by
  rfl

@[simp, grind =] lemma isHierarchicalBandGap_iff {n : ℕ} (t : Fin n → ℝ → ℝ) (a b : ℝ) :
    IsHierarchicalBandGap t a b ↔
      a < b ∧ ∀ ω ∈ Set.Ioo a b,
        (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace| := by
  rfl

/-- Set-indexed formulation of a *hierarchical band gap*: a subset $I \subseteq \mathbb{R}$ is a
hierarchical band gap for $t \colon \mathrm{Fin}\,n \to \mathbb{R} \to \mathbb{R}$ if $I$ is open
and nonempty and every $\omega \in I$ satisfies both $|\mathrm{tr}\,T(t_i(\omega))| > 2$ for all $i$
and $|\mathrm{tr}(\prod_{i=0}^{n-1} T(t_i(\omega)))| > 2$. -/
def IsHierarchicalBandGapOn {n : ℕ} (t : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ ∀ ω ∈ I,
    (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
      2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace|

lemma isHierarchicalBandGapOn_def {n : ℕ} (t : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsHierarchicalBandGapOn t I =
      (IsOpen I ∧ I.Nonempty ∧ ∀ ω ∈ I,
        (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace|) := by
  rfl

@[simp, grind =] lemma isHierarchicalBandGapOn_iff {n : ℕ} (t : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsHierarchicalBandGapOn t I ↔
      IsOpen I ∧ I.Nonempty ∧ ∀ ω ∈ I,
        (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace| := by
  rfl

/-- Equivalence between `IsHierarchicalBandGap t a b` and `IsHierarchicalBandGapOn t (Set.Ioo a b)`
on bounded open intervals $(a, b) \subset \mathbb{R}$. -/
theorem IsHierarchicalBandGap.isHierarchicalBandGapOn_Ioo {n : ℕ} {t : Fin n → ℝ → ℝ}
    {a b : ℝ} :
    IsHierarchicalBandGap t a b ↔ IsHierarchicalBandGapOn t (Set.Ioo a b) := by
  rw [isHierarchicalBandGap_iff, isHierarchicalBandGapOn_iff]
  exact ⟨fun ⟨hab, hω⟩ ↦ ⟨isOpen_Ioo, Set.nonempty_Ioo.mpr hab, hω⟩,
    fun ⟨_, hne, hω⟩ ↦ ⟨Set.nonempty_Ioo.mp hne, hω⟩⟩

/-- Any nonempty open subinterval $(a, b) \subseteq I$ of a hierarchical band-gap region $I$ is a
hierarchical band gap in the sense of `IsHierarchicalBandGap`. -/
theorem IsHierarchicalBandGapOn.isHierarchicalBandGap_of_subset {n : ℕ} {t : Fin n → ℝ → ℝ}
    {I : Set ℝ} (hI : IsHierarchicalBandGapOn t I) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ I) :
    IsHierarchicalBandGap t a b :=
  ⟨hab, fun ω hω ↦ hI.2.2 ω (hsub hω)⟩

/-- High-frequency ray specialization: since $(a, \infty)$ is open and nonempty,
`IsHierarchicalBandGapOn t (Set.Ioi a)` holds if and only if every $\omega \in (a, \infty)$
satisfies the constituent and product hyperbolicity conditions. -/
@[grind =] theorem isHierarchicalBandGapOn_Ioi_iff {n : ℕ} {t : Fin n → ℝ → ℝ} {a : ℝ} :
    IsHierarchicalBandGapOn t (Set.Ioi a) ↔
      ∀ ω ∈ Set.Ioi a,
        (∀ i : Fin n, 2 < |(Matrix.symplecticTransfer (t i ω)).trace|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace| := by
  rw [isHierarchicalBandGapOn_iff]
  exact ⟨fun ⟨_, _, hω⟩ ↦ hω, fun hω ↦ ⟨isOpen_Ioi, Set.nonempty_Ioi, hω⟩⟩

/-- Every high-frequency hierarchical band gap $(a, \infty)$ induces a bounded hierarchical band
gap $(a, b)$ for every $b > a$. -/
theorem IsHierarchicalBandGapOn.isHierarchicalBandGap_of_Ioi {n : ℕ} {t : Fin n → ℝ → ℝ}
    {a b : ℝ} (hI : IsHierarchicalBandGapOn t (Set.Ioi a)) (hab : a < b) :
    IsHierarchicalBandGap t a b :=
  hI.isHierarchicalBandGap_of_subset hab Set.Ioo_subset_Ioi_self

/-- For an $n$-periodic modulated difference equation ($0 < n$), at every frequency $\omega$ in a
hierarchical band-gap set $I$ of the unit-cell site parameters, no Floquet–Bloch mode exists at any
real quasimomentum $k \in \mathbb{R}$. -/
theorem IsHierarchicalBandGapOn.not_exists_isModulatedBlochMode {V : ℤ → ℝ} {F : ℤ → ℝ → ℝ}
    {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : IsHierarchicalBandGapOn (fun j : Fin n ↦ fun ω ↦ siteParam V F ω ((j : ℕ) + 1)) I)
    {ω : ℝ} (hω : ω ∈ I) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) (k : ℝ) :
    ¬∃ g : ℤ → ℂ, IsModulatedBlochMode V F ω n k g := by
  have hno := (not_exists_isModulatedBlochMode_iff_gt_two hn hV hF).mpr (hI.2.2 ω hω).2
  exact fun hg ↦ hno ⟨k, hg⟩

/-- For an $n$-periodic modulated difference equation, at every frequency $\omega$ in a hierarchical
band-gap set $I$ of the unit-cell site parameters, every bounded real solution vanishes identically
on $\mathbb{Z}$. -/
theorem IsHierarchicalBandGapOn.eq_zero_of_isModulatedDiffSolution_of_bdd {V : ℤ → ℝ}
    {F : ℤ → ℝ → ℝ} {n : ℕ} {I : Set ℝ}
    (hI : IsHierarchicalBandGapOn (fun j : Fin n ↦ fun ω ↦ siteParam V F ω ((j : ℕ) + 1)) I)
    {ω : ℝ} (hω : ω ∈ I) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) {g : ℤ → ℝ}
    (hg : IsModulatedDiffSolution V F ω g) (hbdd : Bornology.IsBounded (Set.range g)) (i : ℤ) :
    g i = 0 :=
  eq_zero_of_isModulatedDiffSolution_of_bdd_of_stop_band hV hF (hI.2.2 ω hω).2 hg hbdd i

/-- For an $n$-periodic modulated difference equation, at every frequency $\omega$ in a hierarchical
band-gap set $I$ of the unit-cell site parameters, every bounded complex solution vanishes
identically on $\mathbb{Z}$. -/
theorem IsHierarchicalBandGapOn.eq_zero_of_isComplexModulatedDiffSolution_of_bdd {V : ℤ → ℝ}
    {F : ℤ → ℝ → ℝ} {n : ℕ} {I : Set ℝ}
    (hI : IsHierarchicalBandGapOn (fun j : Fin n ↦ fun ω ↦ siteParam V F ω ((j : ℕ) + 1)) I)
    {ω : ℝ} (hω : ω ∈ I) (hV : Function.Periodic V (n : ℤ))
    (hF : Function.Periodic (fun i ↦ F i ω) (n : ℤ)) {g : ℤ → ℂ}
    (hg : IsComplexModulatedDiffSolution V F ω g) (hbdd : Bornology.IsBounded (Set.range g))
    (i : ℤ) :
    g i = 0 :=
  eq_zero_of_isComplexModulatedDiffSolution_of_bdd_of_stop_band hV hF (hI.2.2 ω hω).2 hg hbdd i

/-- Scalar-parameter characterization of `IsHierarchicalBandGap`, simplifying
$|\mathrm{tr}\,T(t_i(\omega))| > 2$ to $|t_i(\omega)| > 2$. -/
theorem isHierarchicalBandGap_iff_abs_gt_two {n : ℕ} (t : Fin n → ℝ → ℝ) (a b : ℝ) :
    IsHierarchicalBandGap t a b ↔
      a < b ∧ ∀ ω ∈ Set.Ioo a b,
        (∀ i : Fin n, 2 < |t i ω|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace| := by
  simp only [isHierarchicalBandGap_iff, Matrix.trace_symplecticTransfer]

/-- Scalar-parameter characterization of `IsHierarchicalBandGapOn`, simplifying
$|\mathrm{tr}\,T(t_i(\omega))| > 2$ to $|t_i(\omega)| > 2$. -/
theorem isHierarchicalBandGapOn_iff_abs_gt_two {n : ℕ} (t : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsHierarchicalBandGapOn t I ↔
      IsOpen I ∧ I.Nonempty ∧ ∀ ω ∈ I,
        (∀ i : Fin n, 2 < |t i ω|) ∧
          2 < |(Matrix.symplecticTransferProd (fun i ↦ t i ω)).trace| := by
  simp only [isHierarchicalBandGapOn_iff, Matrix.trace_symplecticTransfer]

end Papers.arxiv_2401_06689
