module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Decoupling
   technology for systems of evolutionary equations", arXiv:2408.13553v1,
   https://arxiv.org/abs/2408.13553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AdditiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorDifference

/-!
# Multicomponent Decomposition-Composition Schemes for Evolutionary Systems

Formalization of Section 4 ("Multicomponent decomposition-composition schemes") of
P. N. Vabishchevich, *Decoupling technology for systems of evolutionary equations*
(`arXiv:2408.13553v1`):
1. Row/column operator splittings (`rowSplitOp`, `colSplitOp`), block-entry characterizations,
   and non-symmetry / non-positivity counterexample (`rowSplitOp_not_isSelfAdjoint`).
2. Similarity symmetrizations (`symmRowSplit A α = A^{1/2} R_α A^{1/2}`), continuous Cauchy
   equivalences (`continuousRowSplit_iff_symm`, `continuousColSplit_iff_symm`), and continuous
   energy stability (`continuousRowSplit_energy_le`, `continuousColSplit_energy_le`).
3. Componentwise splitting schemes (`theorem_6`), stability in `H_A` and `H_{A⁻¹}`
   (`rowComponentwiseSplitting_stability`, `colComponentwiseSplitting_stability`), and decoupled
   decrement realizations (`rowSplitDecrement_iff`, `colSplitDecrement_iff`).
4. Regularized additive schemes (`theorem_7`), additive-averaged equivalence
   (`additiveAveragedStep_iff`), stability (`rowRegularized_stability`,
   `colRegularized_stability`), parallel realization (`rowRegularizedStep_parallel_iff`), and
   `2p`-stage Fryazinov--Strang splitting (`fryazinovStrangOp`, `fryazinovStrang_stability`,
   `fryazinovStrangRowOp`, `fryazinovStrangColOp`, `fryazinovStrangRow_stability`,
   `fryazinovStrangCol_stability`).

## Formalization Notes: None.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap NumericalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2408_13553

private lemma clm_smulCommClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SMulCommClass ℝ (E →L[ℝ] E) (E →L[ℝ] E) :=
  ⟨fun r f g ↦ (Algebra.mul_smul_comm r f g).symm⟩

/-! ### Unit-Operator Decompositions, Row/Column Splittings, and Counterexample -/

section UnitDecompositions

variable {ι : Type*} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Additive representation `∑ α, R_α A = A` of a block operator by its row-splitting summands. -/
theorem sum_rowSplitOp_eq_self [Fintype ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    ∑ α : ι, rowSplitOp A α = A := sum_rowSplitOp_eq A

/-- Additive representation `∑ α, A R_α = A` of a block operator by its column-splitting
summands. -/
theorem sum_colSplitOp_eq_self [Fintype ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    ∑ α : ι, colSplitOp A α = A := sum_colSplitOp_eq A

/-- Block entry formula for row splitting: `blockEntry (rowSplitOp A α) i j` equals
`blockEntry A α j` (transported along `i = α`) when `i = α` and `0` otherwise. -/
@[simp, grind =]
theorem rowSplitOp_blockEntry [DecidableEq ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α i j : ι) :
    blockEntry (rowSplitOp A α) i j = if h : i = α then h ▸ blockEntry A α j else 0 := by
  ext v; split_ifs with hi
  · subst hi; simp only [blockEntry_apply, rowSplitOp_apply, PiLp.single_eq_same]
  · simp only [blockEntry_apply, rowSplitOp_apply, PiLp.single_eq_of_ne 2 hi, zero_apply]

/-- Block entry formula for column splitting: `blockEntry (colSplitOp A α) i j` equals
`blockEntry A i α` (transported along `j = α`) when `j = α` and `0` otherwise. -/
@[simp, grind =]
theorem colSplitOp_blockEntry [DecidableEq ι] (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α i j : ι) :
    blockEntry (colSplitOp A α) i j = if h : j = α then h ▸ blockEntry A i α else 0 := by
  ext v; split_ifs with hj
  · subst hj; simp only [blockEntry_apply, colSplitOp_apply, PiLp.single_eq_same]
  · simp only [blockEntry_apply, colSplitOp_apply, PiLp.single_eq_of_ne' 2 hj, map_zero,
      zero_apply]

/-- Block-matrix assembly form of `rowSplitOp A α`. -/
theorem rowSplitOp_eq_blockMatrixOp [Fintype ι] [DecidableEq ι]
    (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) : rowSplitOp A α =
      blockMatrixOp (fun i j ↦ if h : i = α then h ▸ blockEntry A α j else 0) := by
  rw [← blockMatrixOp_blockEntry (rowSplitOp A α)]; congr 1; funext i j
  exact rowSplitOp_blockEntry A α i j

/-- Block-matrix assembly form of `colSplitOp A α`. -/
theorem colSplitOp_eq_blockMatrixOp [Fintype ι] [DecidableEq ι]
    (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) : colSplitOp A α =
      blockMatrixOp (fun i j ↦ if h : j = α then h ▸ blockEntry A i α else 0) := by
  rw [← blockMatrixOp_blockEntry (colSplitOp A α)]; congr 1; funext i j
  exact colSplitOp_blockEntry A α i j

end UnitDecompositions

/-- On `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`, there exists a positive-definite operator `A` (`IsPosDefOp A`)
whose row-splitting summand `rowSplitOp A 0` is neither symmetric nor nonnegative. -/
theorem rowSplitOp_not_isSelfAdjoint :
    ∃ A : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      IsPosDefOp A ∧ ¬ (rowSplitOp A 0).IsSymmetric ∧ ¬ (0 ≤ rowSplitOp A 0) := by
  classical
  let H2 : Fin 2 → Type := fun _ ↦ ℝ
  let A : PiLp 2 H2 →L[ℝ] PiLp 2 H2 :=
    blockMatrixOp (fun i j ↦ if i = j then (2 : ℝ) • 1 else 1)
  have hA0 : ∀ x : PiLp 2 H2, (A x) 0 = 2 * x 0 + x 1 := fun x ↦ by simp [A, Fin.sum_univ_two]
  have hA1 : ∀ x : PiLp 2 H2, (A x) 1 = x 0 + 2 * x 1 := fun x ↦ by simp [A, Fin.sum_univ_two]
  have hinner : ∀ x y : PiLp 2 H2,
      ⟪A x, y⟫_ℝ = (2 * x 0 + x 1) * y 0 + (x 0 + 2 * x 1) * y 1 := fun x y ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, hA0, hA1, RCLike.inner_apply,
      conj_trivial, mul_comm]
  have hpos : IsPosDefOp A := by
    refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ; rw [hinner x y, real_inner_comm, hinner y x]; ring
    · have hquad : ⟪A x, x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by rw [hinner x x]; ring
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hzero; push Not at hzero; apply hx; ext i; fin_cases i
        · exact hzero.1
        · exact hzero.2
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
  have hnsym : ¬ (rowSplitOp A 0).IsSymmetric := by
    intro hsym
    have heq := hsym (PiLp.single 2 0 1) (PiLp.single 2 1 1)
    have hlhs : ⟪rowSplitOp A 0 (PiLp.single 2 0 1), PiLp.single 2 1 1⟫_ℝ = 0 := by
      simp [PiLp.inner_apply, hA0]
    have hrhs : ⟪PiLp.single 2 0 1, rowSplitOp A 0 (PiLp.single 2 1 1)⟫_ℝ = 1 := by simp [hA0]
    dsimp only [coe_coe] at heq; linarith
  exact ⟨A, hpos, hnsym, fun hnn ↦
    hnsym (ContinuousLinearMap.nonneg_iff_isPositive.mp hnn).isSymmetric⟩

/-! ### Symmetrization and Continuous Energy Estimates -/

section Symmetrization

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

section
variable [∀ i, CompleteSpace (H i)]

/-- Symmetrized component operator `A^{1/2} R_α A^{1/2}` associated with the coordinate orthogonal
projector `coordProjOp H α`. -/
def symmRowSplit (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) : PiLp 2 H →L[ℝ] PiLp 2 H :=
  symmSplitOp A (coordProjOp H α)

theorem symmRowSplit_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) :
    symmRowSplit A α = symmSplitOp A (coordProjOp H α) := rfl

theorem symmRowSplit_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) :
    symmRowSplit A α =
      @CFC.sqrt (PiLp 2 H →L[ℝ] PiLp 2 H) _ _ _ _ _
        ⟨fun r f g ↦ (Algebra.mul_smul_comm r f g).symm⟩ _ _ _ _ A ∘L
        coordProjOp H α ∘L
        @CFC.sqrt (PiLp 2 H →L[ℝ] PiLp 2 H) _ _ _ _ _
          ⟨fun r f g ↦ (Algebra.mul_smul_comm r f g).symm⟩ _ _ _ _ A := rfl

/-- Each symmetrized component operator `symmRowSplit A α` is nonnegative in the Loewner order. -/
theorem symmRowSplit_nonneg (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) : 0 ≤ symmRowSplit A α :=
  symmSplitOp_nonneg A (coordProjOp_nonneg H α)

/-- Each symmetrized component operator `symmRowSplit A α` is self-adjoint. -/
theorem symmRowSplit_isSelfAdjoint (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : ι) :
    IsSelfAdjoint (symmRowSplit A α) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (symmRowSplit_nonneg A α)).isSelfAdjoint

/-- For `0 ≤ A`, the symmetrized component operators sum to `A`. -/
theorem sum_symmRowSplit_eq {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : 0 ≤ A) :
    ∑ α : ι, symmRowSplit A α = A :=
  sum_symmSplitOp_eq hA (sum_coordProjOp_eq_one H)

end

private lemma continuousSplit_iff_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S Sinv : E →L[ℝ] E) (hleft : ∀ x, Sinv (S x) = x)
    (M N : ι → (E →L[ℝ] E)) (hinter : ∀ α x, S (M α x) = N α (S x))
    (u : ℝ → E) (t : ℝ) :
    HasDerivAt u (-∑ α : ι, M α (u t)) t ↔
      HasDerivAt (fun s ↦ S (u s)) (-∑ α : ι, N α (S (u t))) t := by
  constructor
  · intro hu
    refine ((S.hasFDerivAt (x := u t)).comp t hu).hasDerivAt.congr_deriv ?_
    simp only [comp_apply, toSpanSingleton_apply, one_smul, map_neg, map_sum, hinter]
  · intro hv
    have hcomp := ((Sinv.hasFDerivAt (x := S (u t))).comp t hv).hasDerivAt
    rw [show (⇑Sinv ∘ fun s ↦ S (u s)) = u from funext fun s ↦ hleft (u s)] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [comp_apply, toSpanSingleton_apply, one_smul, map_neg, map_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [← hinter α (u t), hleft]

/-- Equivalence between the continuous row-split evolution equation and its `A^{1/2}`-symmetrized
form under the change of variables `v(t) = A^{1/2} u(t)`. -/
theorem continuousRowSplit_iff_symm [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) (u : ℝ → PiLp 2 H) (t : ℝ) :
    HasDerivAt u (-∑ α : ι, rowSplitOp A α (u t)) t ↔
      HasDerivAt (fun s ↦ cfcSqrtEquiv hA.isStrictlyPositive (u s))
        (-∑ α : ι, symmRowSplit A α (cfcSqrtEquiv hA.isStrictlyPositive (u t))) t := by
  have := clm_smulCommClass (E := PiLp 2 H)
  refine continuousSplit_iff_aux (CFC.sqrt A) A.invSqrt
    (invSqrt_apply_cfcSqrt hA.isStrictlyPositive) (rowSplitOp A) (symmRowSplit A)
    (fun α x ↦ ?_) u t
  rw [rowSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
    cfcSqrt_comp_rowSplit hA.nonneg (coordProjOp H α)]

/-- Equivalence between the continuous column-split evolution equation and its
`A^{-1/2}`-symmetrized form under the change of variables `v(t) = A^{-1/2} u(t)`. -/
theorem continuousColSplit_iff_symm [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) (u : ℝ → PiLp 2 H) (t : ℝ) :
    HasDerivAt u (-∑ α : ι, colSplitOp A α (u t)) t ↔
      HasDerivAt (fun s ↦ A.invSqrt (u s))
        (-∑ α : ι, symmRowSplit A α (A.invSqrt (u t))) t := by
  refine continuousSplit_iff_aux A.invSqrt
    (cfcSqrtEquiv hA.isStrictlyPositive).toContinuousLinearMap
    (cfcSqrt_apply_invSqrt hA.isStrictlyPositive) (colSplitOp A) (symmRowSplit A)
    (fun α x ↦ ?_) u t
  rw [colSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
    invSqrt_comp_colSplit hA (coordProjOp H α)]

private lemma hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ → E} {v' : E} {s : ℝ} (hv : HasDerivAt v v' s) :
    HasDerivAt (fun x ↦ ‖v x‖ ^ 2) (2 * ⟪v s, v'⟫_ℝ) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hv ⊢; intro c hc
  set M : ℝ := 2 * ‖v s‖ + (1 + ‖v'‖) ^ 2 + 1
  have hM : 0 < M := by positivity
  have hball : ∀ᶠ x in nhds s, ‖x - s‖ ≤ c / (2 * M) := by
    rw [Metric.eventually_nhds_iff]
    exact ⟨c / (2 * M), by positivity, fun {x} hx ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact hx.le⟩
  filter_upwards [hv (div_pos hc (by positivity : 0 < 2 * M)), hv zero_lt_one, hball] with
    x hx1 hx2 hx3
  have hdx : ‖v x - v s‖ ≤ (1 + ‖v'‖) * ‖x - s‖ :=
    calc ‖v x - v s‖ = ‖(v x - v s - (x - s) • v') + (x - s) • v'‖ := by congr 1; abel
      _ ≤ ‖v x - v s - (x - s) • v'‖ + ‖(x - s) • v'‖ := norm_add_le _ _
      _ ≤ 1 * ‖x - s‖ + ‖x - s‖ * ‖v'‖ := by rw [norm_smul]; exact add_le_add hx2 le_rfl
      _ = (1 + ‖v'‖) * ‖x - s‖ := by ring
  have hleM1 : (1 + ‖v'‖) ^ 2 ≤ M := by linarith [sq_nonneg (1 + ‖v'‖), norm_nonneg (v s)]
  have hleM2 : 2 * ‖v s‖ ≤ M := by linarith [sq_nonneg (1 + ‖v'‖), norm_nonneg (v s)]
  have ht1 : ‖v x - v s‖ ^ 2 ≤ (c / 2) * ‖x - s‖ := by
    calc ‖v x - v s‖ ^ 2 ≤ ((1 + ‖v'‖) * ‖x - s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdx 2
      _ = ((1 + ‖v'‖) ^ 2 * ‖x - s‖) * ‖x - s‖ := by ring
      _ ≤ (M * (c / (2 * M))) * ‖x - s‖ := by gcongr
      _ = (c / 2) * ‖x - s‖ := by field_simp
  have ht2 : 2 * ‖v s‖ * ‖v x - v s - (x - s) • v'‖ ≤ (c / 2) * ‖x - s‖ := by
    calc 2 * ‖v s‖ * ‖v x - v s - (x - s) • v'‖
        ≤ 2 * ‖v s‖ * ((c / (2 * M)) * ‖x - s‖) := by gcongr
      _ = (2 * ‖v s‖ * (c / (2 * M))) * ‖x - s‖ := by ring
      _ ≤ (M * (c / (2 * M))) * ‖x - s‖ := by gcongr
      _ = (c / 2) * ‖x - s‖ := by field_simp
  rw [show ‖v x‖ ^ 2 - ‖v s‖ ^ 2 - (x - s) • (2 * ⟪v s, v'⟫_ℝ) =
      ⟪v x - v s, v x - v s⟫_ℝ + 2 * ⟪v s, v x - v s - (x - s) • v'⟫_ℝ by
    simp only [real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_right,
      smul_eq_mul, real_inner_comm (v x) (v s)]; ring, Real.norm_eq_abs]
  calc |⟪v x - v s, v x - v s⟫_ℝ + 2 * ⟪v s, v x - v s - (x - s) • v'⟫_ℝ|
      ≤ |⟪v x - v s, v x - v s⟫_ℝ| + |2 * ⟪v s, v x - v s - (x - s) • v'⟫_ℝ| := abs_add_le _ _
    _ = ‖v x - v s‖ ^ 2 + 2 * ‖⟪v s, v x - v s - (x - s) • v'⟫_ℝ‖ := by
        rw [real_inner_self_eq_norm_sq, abs_sq, abs_mul, abs_of_pos (by norm_num), Real.norm_eq_abs]
    _ ≤ ‖v x - v s‖ ^ 2 + 2 * (‖v s‖ * ‖v x - v s - (x - s) • v'‖) := by
        gcongr; exact norm_inner_le_norm _ _
    _ ≤ c * ‖x - s‖ := by linarith

private lemma nonpos_of_hasDerivAt_nonpos {φ : ℝ → ℝ} (φ' : ℝ → ℝ) {t : ℝ} (ht0 : 0 < t)
    (hcont : ContinuousOn φ (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ioc 0 t, HasDerivAt φ (φ' s) s)
    (hnonpos : ∀ s ∈ Set.Ioc 0 t, φ' s ≤ 0) : φ t ≤ φ 0 := by
  by_contra hlt; push Not at hlt
  set m : ℝ := (φ t - φ 0) / (2 * t)
  have hm : 0 < m := div_pos (sub_pos.mpr hlt) (by positivity)
  set ψ : ℝ → ℝ := fun s ↦ φ s - m * s
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht0.le⟩⟩
    (hcont.sub (continuous_const.mul continuous_id').continuousOn)
  have hs₀_ne : s₀ ≠ 0 := by
    rintro rfl
    have hle : ψ t ≤ ψ 0 := hs₀_max ⟨ht0.le, le_rfl⟩
    have hmt : m * t = (φ t - φ 0) / 2 := by dsimp only [m]; field_simp
    dsimp only [ψ] at hle; rw [mul_zero, sub_zero, hmt] at hle; linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne)
  have hs₀_ioc : s₀ ∈ Set.Ioc 0 t := ⟨hs₀_pos, hs₀_mem.2⟩
  have hε : 0 < (m - φ' s₀) / 2 := by linarith [hnonpos s₀ hs₀_ioc]
  have hev := (Asymptotics.isLittleO_iff.mp
    (hasDerivAt_iff_isLittleO.mp (hderiv s₀ hs₀_ioc)) hε).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioo 0 s₀))
  have hne : (nhdsWithin s₀ (Set.Ioo 0 s₀)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hs₀_pos.ne]; exact ⟨hs₀_pos.le, le_rfl⟩
  obtain ⟨x, hx_bound, hx_ioo⟩ := (hev.and self_mem_nhdsWithin).exists
  have hnorm : ‖x - s₀‖ = s₀ - x := by
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hx_ioo.2.le), neg_sub]
  rw [Real.norm_eq_abs, hnorm, smul_eq_mul, abs_le] at hx_bound
  have hψ : ψ x ≤ ψ s₀ := hs₀_max ⟨hx_ioo.1.le, hx_ioo.2.le.trans hs₀_mem.2⟩
  dsimp only [ψ] at hψ
  linarith [mul_pos hε (sub_pos.mpr hx_ioo.2)]

/-- Continuous energy estimate `‖v(t)‖ ≤ ‖v(0)‖` for the symmetrized Cauchy problem. -/
theorem continuousSymmSplit_energy_le [∀ i, CompleteSpace (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : 0 ≤ A) {T : ℝ} {v : ℝ → PiLp 2 H}
    (hcont : ContinuousOn v (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt v (-∑ α : ι, symmRowSplit A α (v t)) t) :
    ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ ‖v 0‖ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact le_rfl
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    refine nonpos_of_hasDerivAt_nonpos (fun s ↦ -(2 * ⟪A (v s), v s⟫_ℝ)) ht0
      ((continuous_norm.comp_continuousOn (hcont.mono (Set.Icc_subset_Icc_right ht.2))).pow 2)
      (fun s hs ↦ ?_) (fun s _ ↦ neg_nonpos.mpr (mul_nonneg zero_le_two
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA).inner_nonneg_left (v s))))
    have hvs := hderiv s ⟨hs.1, hs.2.trans ht.2⟩
    have hsum : -∑ α : ι, symmRowSplit A α (v s) = -A (v s) := by
      congr 1; rw [← sum_apply, sum_symmRowSplit_eq hA]
    rw [hsum] at hvs
    have hsq := hasDerivAt_norm_sq hvs
    rwa [show 2 * ⟪v s, -A (v s)⟫_ℝ = -(2 * ⟪A (v s), v s⟫_ℝ) by
      rw [inner_neg_right, real_inner_comm (v s) (A (v s))]; ring] at hsq

/-- Continuous energy estimate `‖u(t)‖_A ≤ ‖u(0)‖_A` in `H_A` for the row-split Cauchy
problem. -/
theorem continuousRowSplit_energy_le [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {T : ℝ} {u : ℝ → PiLp 2 H}
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt u (-∑ α : ι, rowSplitOp A α (u t)) t) :
    ∀ t ∈ Set.Icc 0 T, A.deformedNorm (u t) ≤ A.deformedNorm (u 0) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  intro t ht; rw [hA.deformedNorm_eq_norm_cfcSqrt, hA.deformedNorm_eq_norm_cfcSqrt]
  exact continuousSymmSplit_energy_le hA.nonneg ((CFC.sqrt A).continuous.comp_continuousOn hcont)
    (fun s hs ↦ (continuousRowSplit_iff_symm hA u s).mp (hderiv s hs)) t ht

/-- Continuous energy estimate `‖u(t)‖_{A⁻¹} ≤ ‖u(0)‖_{A⁻¹}` in `H_{A⁻¹}` for the column-split
Cauchy problem. -/
theorem continuousColSplit_energy_le [∀ i, FiniteDimensional ℝ (H i)]
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A) {T : ℝ} {u : ℝ → PiLp 2 H}
    (hcont : ContinuousOn u (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioc 0 T, HasDerivAt u (-∑ α : ι, colSplitOp A α (u t)) t) :
    ∀ t ∈ Set.Icc 0 T, hA.inv.deformedNorm (u t) ≤ hA.inv.deformedNorm (u 0) := by
  intro t ht; rw [hA.inv_deformedNorm_eq_norm_invSqrt, hA.inv_deformedNorm_eq_norm_invSqrt]
  exact continuousSymmSplit_energy_le hA.nonneg (A.invSqrt.continuous.comp_continuousOn hcont)
    (fun s hs ↦ (continuousColSplit_iff_symm hA u s).mp (hderiv s hs)) t ht

end Symmetrization

/-! ### Componentwise Splitting Schemes and Theorem 6 -/

section ComponentwiseSplitting

/-- **Theorem 6** (Unconditional stability of the componentwise splitting scheme): for nonnegative
operators `A_comp : Fin p → (E →L[ℝ] E)`, time step `0 < τ`, and weight `1 / 2 ≤ σ`, any
solution `w` of `IsComponentwiseSplittingScheme A_comp τ σ w` satisfies `‖w (n * p)‖ ≤ ‖w 0‖` for
all `n : ℕ`. -/
theorem theorem_6 {p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_comp : Fin p → (E →L[ℝ] E)) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ)
    (hA : ∀ α : Fin p, 0 ≤ A_comp α) {w : ℕ → E}
    (hw : IsComponentwiseSplittingScheme A_comp τ σ w) (n : ℕ) :
    ‖w (n * p)‖ ≤ ‖w 0‖ :=
  componentwiseSplitting_stability A_comp hτ hσ hA hw n

variable {p : ℕ} {H : Fin p → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Row-split componentwise operator-difference scheme across `p` sequential substeps per time
step `τ` with weight `σ`. -/
def IsRowComponentwiseSplittingScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop := IsComponentwiseSplittingScheme (rowSplitOp A) τ σ y

theorem isRowComponentwiseSplittingScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsRowComponentwiseSplittingScheme A τ σ y ↔
      IsComponentwiseSplittingScheme (rowSplitOp A) τ σ y := Iff.rfl

@[simp, grind =]
theorem isRowComponentwiseSplittingScheme_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsRowComponentwiseSplittingScheme A τ σ y ↔
      IsComponentwiseSplittingScheme (rowSplitOp A) τ σ y := Iff.rfl

/-- Column-split componentwise operator-difference scheme across `p` sequential substeps per time
step `τ` with weight `σ`. -/
def IsColComponentwiseSplittingScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop := IsComponentwiseSplittingScheme (colSplitOp A) τ σ y

theorem isColComponentwiseSplittingScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsColComponentwiseSplittingScheme A τ σ y ↔
      IsComponentwiseSplittingScheme (colSplitOp A) τ σ y := Iff.rfl

@[simp, grind =]
theorem isColComponentwiseSplittingScheme_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsColComponentwiseSplittingScheme A τ σ y ↔
      IsComponentwiseSplittingScheme (colSplitOp A) τ σ y := Iff.rfl

private lemma weightedStep_intertwine_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : E →L[ℝ] E) (hSinj : Function.Injective S)
    (M N : E →L[ℝ] E) (hinter : ∀ x, S (M x) = N (S x)) (τ σ : ℝ) (yPrev yNext : E) :
    IsWeightedTwoLevelStep 1 M τ σ yPrev yNext ↔
      IsWeightedTwoLevelStep 1 N τ σ (S yPrev) (S yNext) := by
  rw [isWeightedTwoLevelStep_iff, isWeightedTwoLevelStep_iff]
  have hmap : S (τ⁻¹ • (1 : E →L[ℝ] E) (yNext - yPrev) + M (σ • yNext + (1 - σ) • yPrev)) =
      τ⁻¹ • (1 : E →L[ℝ] E) (S yNext - S yPrev) + N (σ • S yNext + (1 - σ) • S yPrev) := by
    simp only [one_apply_eq_self, map_add, map_smul, map_sub, hinter]
  exact ⟨fun h ↦ by rw [← hmap, h, map_zero],
    fun h ↦ hSinj (hmap.trans (h.trans (map_zero S).symm))⟩

variable [∀ i, FiniteDimensional ℝ (H i)]

/-- Exact substep equivalence between a row-split componentwise substep and its
`A^{1/2}`-symmetrized counterpart. -/
theorem isRowComponentwiseStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    (α : Fin p) (τ σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 (rowSplitOp A α) τ σ yPrev yNext ↔
      IsWeightedTwoLevelStep 1 (symmRowSplit A α) τ σ
        (cfcSqrtEquiv hA.isStrictlyPositive yPrev) (cfcSqrtEquiv hA.isStrictlyPositive yNext) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  refine weightedStep_intertwine_iff (CFC.sqrt A) hA.cfcSqrt_isPosDefOp.injective
    (rowSplitOp A α) (symmRowSplit A α) (fun x ↦ ?_) τ σ yPrev yNext
  rw [rowSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
    cfcSqrt_comp_rowSplit hA.nonneg (coordProjOp H α)]

/-- Exact substep equivalence between a column-split componentwise substep and its
`A^{-1/2}`-symmetrized counterpart. -/
theorem isColComponentwiseStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    (α : Fin p) (τ σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 (colSplitOp A α) τ σ yPrev yNext ↔
      IsWeightedTwoLevelStep 1 (symmRowSplit A α) τ σ (A.invSqrt yPrev) (A.invSqrt yNext) := by
  refine weightedStep_intertwine_iff A.invSqrt hA.invSqrt_isPosDefOp.injective
    (colSplitOp A α) (symmRowSplit A α) (fun x ↦ ?_) τ σ yPrev yNext
  rw [colSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
    invSqrt_comp_colSplit hA (coordProjOp H α)]

/-- Unconditional stability of the row-split componentwise scheme in `H_A`: for `IsPosDefOp A`,
`0 < τ`, and `1 / 2 ≤ σ`, `‖y^{n}‖_A ≤ ‖y^0‖_A`. -/
theorem rowComponentwiseSplitting_stability {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ) {y : ℕ → PiLp 2 H}
    (hy : IsRowComponentwiseSplittingScheme A τ σ y) (n : ℕ) :
    A.deformedNorm (y (n * p)) ≤ A.deformedNorm (y 0) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  simpa only [← hA.deformedNorm_eq_norm_cfcSqrt] using
    componentwiseSplitting_stability (symmRowSplit A) hτ hσ (symmRowSplit_nonneg A)
      (w := fun m ↦ CFC.sqrt A (y m))
      (fun m α ↦ (isRowComponentwiseStep_iff hA α τ σ _ _).mp
        ((isRowComponentwiseSplittingScheme_iff A τ σ y).mp hy m α)) n

/-- Unconditional stability of the column-split componentwise scheme in `H_{A⁻¹}`: for
`hA : IsPosDefOp A`, `0 < τ`, and `1 / 2 ≤ σ`, `‖y^{n}‖_{A⁻¹} ≤ ‖y^0‖_{A⁻¹}`. -/
theorem colComponentwiseSplitting_stability {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 / 2 ≤ σ) {y : ℕ → PiLp 2 H}
    (hy : IsColComponentwiseSplittingScheme A τ σ y) (n : ℕ) :
    hA.inv.deformedNorm (y (n * p)) ≤ hA.inv.deformedNorm (y 0) := by
  simpa only [← hA.inv_deformedNorm_eq_norm_invSqrt] using
    componentwiseSplitting_stability (symmRowSplit A) hτ hσ (symmRowSplit_nonneg A)
      (w := fun m ↦ A.invSqrt (y m))
      (fun m α ↦ (isColComponentwiseStep_iff hA α τ σ _ _).mp
        ((isColComponentwiseSplittingScheme_iff A τ σ y).mp hy m α)) n

end ComponentwiseSplitting

/-! ### Componentwise Decrement Realizations -/

section DecrementRealizations

/-- Reformulation of a single weighted two-level step with `B = 1` in terms of the decrement
`z = yPrev - yNext`: `(1 + (σ * τ) • M) z = τ • M yPrev`. -/
theorem weightedTwoLevelStep_one_iff_decrement {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : E →L[ℝ] E) {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (yPrev yNext : E) :
    IsWeightedTwoLevelStep 1 M τ σ yPrev yNext ↔
      (1 + (σ * τ) • M) (yPrev - yNext) = τ • M yPrev := by
  rw [isWeightedTwoLevelStep_iff]
  have h1 : τ⁻¹ * (σ * τ) = σ := by field_simp
  have h2 : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ
  have hlhs : τ⁻¹ • (1 : E →L[ℝ] E) (yNext - yPrev) + M (σ • yNext + (1 - σ) • yPrev) =
      τ⁻¹ • (τ • M yPrev - (1 + (σ * τ) • M) (yPrev - yNext)) := by
    simp only [one_apply_eq_self, add_apply, smul_apply, map_sub, map_add, map_smul,
      smul_sub, smul_add, smul_smul, h1, h2]; module
  rw [hlhs, smul_eq_zero, or_iff_right (inv_ne_zero hτ), sub_eq_zero, eq_comm]

variable {p : ℕ} {H : Fin p → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Componentwise equivalence for the row-splitting decrement equation: solving
`(1 + (σ * τ) • rowSplitOp A α) z = τ • rowSplitOp A α yPrev` reduces to a single block-diagonal
equation for `z α` while setting `z β = 0` for all `β ≠ α`. -/
theorem rowSplitDecrement_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : Fin p)
    (τ σ : ℝ) (yPrev z : PiLp 2 H) :
    (1 + (σ * τ) • rowSplitOp A α) z = τ • rowSplitOp A α yPrev ↔
      (1 + (σ * τ) • blockEntry A α α) (z α) =
          τ • ∑ β : Fin p, blockEntry A α β (yPrev β) ∧
        ∀ β : Fin p, β ≠ α → z β = 0 := by
  have hsum_single : (∀ β : Fin p, β ≠ α → z β = 0) →
      ∑ β : Fin p, blockEntry A α β (z β) = blockEntry A α α (z α) := fun hβ ↦
    Finset.sum_eq_single α (fun β _ hne ↦ by rw [hβ β hne, map_zero])
      (fun ha ↦ absurd (Finset.mem_univ α) ha)
  constructor
  · intro h
    have hβ : ∀ β : Fin p, β ≠ α → z β = 0 := fun β hne ↦ by
      have h1 := congrArg (fun x : PiLp 2 H ↦ x β) h
      simpa only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        rowSplitOp_apply, PiLp.single_eq_of_ne 2 hne, smul_zero, add_zero] using h1
    refine ⟨?_, hβ⟩
    have hα := congrArg (fun x : PiLp 2 H ↦ x α) h
    simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      rowSplitOp_apply, PiLp.single_eq_same, apply_eq_sum_blockEntry] at hα ⊢
    rwa [hsum_single hβ] at hα
  · rintro ⟨hα, hβ⟩; ext γ; by_cases hγ : γ = α
    · subst hγ
      simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        rowSplitOp_apply, PiLp.single_eq_same, apply_eq_sum_blockEntry] at hα ⊢
      rwa [hsum_single hβ]
    · simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        rowSplitOp_apply, PiLp.single_eq_of_ne 2 hγ, smul_zero, add_zero, hβ γ hγ]

/-- Componentwise equivalence for the column-splitting decrement equation: solving
`(1 + (σ * τ) • colSplitOp A α) z = τ • colSplitOp A α yPrev` decouples into a block-diagonal
solve for `z α` followed by explicit evaluation of `z β` for `β ≠ α`. -/
theorem colSplitDecrement_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H) (α : Fin p)
    (τ σ : ℝ) (yPrev z : PiLp 2 H) :
    (1 + (σ * τ) • colSplitOp A α) z = τ • colSplitOp A α yPrev ↔
      (1 + (σ * τ) • blockEntry A α α) (z α) = τ • blockEntry A α α (yPrev α) ∧
        ∀ β : Fin p, β ≠ α → z β = τ • blockEntry A β α (yPrev α - σ • z α) := by
  constructor
  · intro h; refine ⟨?_, fun β _ ↦ ?_⟩
    · have hα := congrArg (fun x : PiLp 2 H ↦ x α) h
      simpa only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        colSplitOp_apply] using hα
    · have hβ := congrArg (fun x : PiLp 2 H ↦ x β) h
      simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        colSplitOp_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at hβ ⊢
      exact eq_sub_of_add_eq hβ
  · rintro ⟨hα, hβ⟩; ext γ; by_cases hγ : γ = α
    · subst hγ
      simpa only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        colSplitOp_apply] using hα
    · have h1 := hβ γ hγ
      simp only [add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
        colSplitOp_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm τ σ] at h1 ⊢
      exact add_eq_of_eq_sub h1

/-- Coordinate decoupling in the parallel row-regularized realization: since `(z α) β = 0` for
`β ≠ α`, the `β`-th block component of `yNext = yPrev - ∑ α, z α` depends solely on `(z β) β`. -/
theorem rowRegularizedStep_parallel_coord (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) (z : Fin p → PiLp 2 H)
    (hz : ∀ α : Fin p, (1 + (σ * τ) • rowSplitOp A α) (z α) = τ • rowSplitOp A α yPrev)
    (hnext : yNext = yPrev - ∑ α : Fin p, z α) (β : Fin p) :
    yNext β = yPrev β - (z β) β := by
  rw [hnext, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]; congr 1
  exact Finset.sum_eq_single β
    (fun α _ hne ↦ ((rowSplitDecrement_iff A α τ σ yPrev (z α)).mp (hz α)).2 β hne.symm)
    (fun hb ↦ absurd (Finset.mem_univ β) hb)

end DecrementRealizations

/-! ### Regularized Additive Schemes and Theorem 7 -/

section RegularizedAdditive

/-- **Theorem 7** (Unconditional stability of the regularized additive scheme): for `0 < p`,
`0 < τ`, `(p : ℝ) / 2 ≤ σ`, and nonnegative operators `A_comp : Fin p → (E →L[ℝ] E)` on a
finite-dimensional real Hilbert space `E`, any solution `w` of
`IsRegularizedAdditiveScheme A_comp τ σ w` satisfies `‖w n‖ ≤ ‖w 0‖` for all `n : ℕ`. -/
theorem theorem_7 {p : ℕ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A_comp : Fin p → (E →L[ℝ] E))
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ) (hA : ∀ α : Fin p, 0 ≤ A_comp α)
    {w : ℕ → E} (hw : IsRegularizedAdditiveScheme A_comp τ σ w) (n : ℕ) : ‖w n‖ ≤ ‖w 0‖ :=
  regularizedAdditive_stability hp A_comp hτ hσ hA hw n

/-- Additive-averaged characterization of a regularized additive step: `IsRegularizedAdditiveStep`
holds iff `wNext` is the arithmetic mean of the `p` auxiliary substeps
`regularizedAuxSubstep A_comp τ σ wPrev α`. -/
theorem additiveAveragedStep_iff {p : ℕ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A_comp : Fin p → (E →L[ℝ] E)) {τ : ℝ} (hτ : τ ≠ 0)
    (σ : ℝ) (wPrev wNext : E) : IsRegularizedAdditiveStep A_comp τ σ wPrev wNext ↔
      wNext = (p : ℝ)⁻¹ • ∑ α : Fin p, regularizedAuxSubstep A_comp τ σ wPrev α :=
  regularizedAdditiveStep_eq_average hp A_comp hτ σ wPrev wNext

variable {p : ℕ} {H : Fin p → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, FiniteDimensional ℝ (H i)]

private lemma regularized_stability_aux (hp : 0 < p)
    (M N : Fin p → (PiLp 2 H →L[ℝ] PiLp 2 H)) (hN : ∀ α : Fin p, 0 ≤ N α)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ) (S : PiLp 2 H →L[ℝ] PiLp 2 H)
    (hstep : ∀ u v, IsRegularizedAdditiveStep M τ σ u v →
      IsRegularizedAdditiveStep N τ σ (S u) (S v))
    {y : ℕ → PiLp 2 H} (hy : IsRegularizedAdditiveScheme M τ σ y) (n : ℕ) : ‖S (y n)‖ ≤ ‖S (y 0)‖ :=
  regularizedAdditive_stability hp N hτ hσ hN
    (fun m ↦ hstep (y m) (y (m + 1)) ((isRegularizedAdditiveScheme_def.mp hy) m)) n

/-- Unconditional stability of the row-regularized additive scheme in `H_A`: for `0 < p`,
`0 < τ`, `(p : ℝ) / 2 ≤ σ`, and `IsPosDefOp A`, `‖y^n‖_A ≤ ‖y^0‖_A`. -/
theorem rowRegularized_stability (hp : 0 < p) {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ) {y : ℕ → PiLp 2 H}
    (hy : IsRegularizedAdditiveScheme (rowSplitOp A) τ σ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  have hσ0 : 0 ≤ σ := by linarith [show (0 : ℝ) < p from Nat.cast_pos.mpr hp]
  have hrow : rowSplitOp A = fun α ↦ coordProjOp H α ∘L A := by ext α x i; rw [rowSplitOp_def]
  simpa only [← hA.deformedNorm_eq_norm_cfcSqrt] using
    regularized_stability_aux hp (rowSplitOp A) (symmRowSplit A) (symmRowSplit_nonneg A) hτ hσ
      (CFC.sqrt A) (fun u v huv ↦ (isRegularizedAdditiveStep_rowSplit_iff hA
        (coordProjOp_nonneg H) hτ.le hσ0 u v).mp (hrow ▸ huv)) hy n

/-- Unconditional stability of the column-regularized additive scheme in `H_{A⁻¹}`: for `0 < p`,
`0 < τ`, `(p : ℝ) / 2 ≤ σ`, and `hA : IsPosDefOp A`, `‖y^n‖_{A⁻¹} ≤ ‖y^0‖_{A⁻¹}`. -/
theorem colRegularized_stability (hp : 0 < p) {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : (p : ℝ) / 2 ≤ σ) {y : ℕ → PiLp 2 H}
    (hy : IsRegularizedAdditiveScheme (colSplitOp A) τ σ y) (n : ℕ) :
    hA.inv.deformedNorm (y n) ≤ hA.inv.deformedNorm (y 0) := by
  have hσ0 : 0 ≤ σ := by linarith [show (0 : ℝ) < p from Nat.cast_pos.mpr hp]
  have hcol : colSplitOp A = fun α ↦ A ∘L coordProjOp H α := by ext α x i; rw [colSplitOp_def]
  simpa only [← hA.inv_deformedNorm_eq_norm_invSqrt] using
    regularized_stability_aux hp (colSplitOp A) (symmRowSplit A) (symmRowSplit_nonneg A) hτ hσ
      A.invSqrt (fun u v huv ↦ (isRegularizedAdditiveStep_colSplit_iff hA
        (coordProjOp_nonneg H) hτ.le hσ0 u v).mp (hcol ▸ huv)) hy n

/-- Invertibility of the row-split regularized step operator `1 + c • rowSplitOp A α` when
`IsPosDefOp A` and `0 ≤ c`. -/
theorem isUnit_one_add_smul_rowSplit {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {c : ℝ} (hc : 0 ≤ c) (α : Fin p) : IsUnit (1 + c • rowSplitOp A α) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  set S : PiLp 2 H →L[ℝ] PiLp 2 H := CFC.sqrt A
  have hsymmPos : 0 ≤ c • symmRowSplit A α := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (symmRowSplit_nonneg A α)).smul_of_nonneg hc)
  have hinter : S ∘L (1 + c • rowSplitOp A α) = (1 + c • symmRowSplit A α) ∘L S := by
    ext x i
    have hcomp : S (rowSplitOp A α x) = symmRowSplit A α (S x) := by
      rw [rowSplitOp_def, symmRowSplit_def, ← comp_apply, ← comp_apply,
        cfcSqrt_comp_rowSplit hA.nonneg (coordProjOp H α)]
    simp only [comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, hcomp]
  obtain ⟨uS, huS⟩ := hA.cfcSqrt_isPosDefOp.isUnit
  obtain ⟨uM, huM⟩ := (isPosDefOp_one.add_nonneg hsymmPos).isUnit
  refine ⟨uS⁻¹ * uM * uS, ?_⟩; ext x i
  have h1 : S ((↑(uS⁻¹ * uM * uS) : PiLp 2 H →L[ℝ] PiLp 2 H) x) =
      (1 + c • symmRowSplit A α) (S x) := by
    dsimp only [S]; rw [← huS, ← comp_apply, ← mul_def, ← Units.val_mul]
    rw [show uS * (uS⁻¹ * uM * uS) = uM * uS by
      rw [← mul_assoc uS, ← mul_assoc uS, mul_inv_cancel, one_mul]]
    rw [Units.val_mul, mul_def, comp_apply, huM, huS]
  exact congrArg (fun v : PiLp 2 H ↦ v i)
    (hA.cfcSqrt_isPosDefOp.injective (h1.trans (DFunLike.congr_fun hinter x).symm))

/-- Parallel increment realization of the row-regularized scheme: a step from `yPrev` to `yNext`
holds iff `yNext = yPrev - ∑ α, z α` where each `z α` solves the independent problem
`(1 + (σ * τ) • rowSplitOp A α) (z α) = τ • rowSplitOp A α yPrev`. -/
theorem rowRegularizedStep_parallel_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ) (yPrev yNext : PiLp 2 H) :
    IsRegularizedAdditiveStep (rowSplitOp A) τ σ yPrev yNext ↔
      ∃ z : Fin p → PiLp 2 H,
        (∀ α : Fin p, (1 + (σ * τ) • rowSplitOp A α) (z α) = τ • rowSplitOp A α yPrev) ∧
          yNext = yPrev - ∑ α : Fin p, z α := by
  have hunit := isUnit_one_add_smul_rowSplit hA (mul_nonneg hσ hτ.le)
  have huniq : ∀ α : Fin p, ∀ v : PiLp 2 H,
      (1 + (σ * τ) • rowSplitOp A α) v = τ • rowSplitOp A α yPrev ↔
        v = τ • Ring.inverse (1 + (σ * τ) • rowSplitOp A α) (rowSplitOp A α yPrev) := by
    intro α v; obtain ⟨u, hu⟩ := hunit α
    have hmul : (1 + (σ * τ) • rowSplitOp A α)
        (τ • Ring.inverse (1 + (σ * τ) • rowSplitOp A α) (rowSplitOp A α yPrev)) =
        τ • rowSplitOp A α yPrev := by
      rw [map_smul, ← hu, Ring.inverse_unit u, ← comp_apply, ← mul_def, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_apply_eq_self]
    exact ⟨fun hv ↦ (isUnit_iff_bijective.mp ⟨u, hu⟩).injective (hv.trans hmul.symm),
      fun hv ↦ by rw [hv, hmul]⟩
  rw [isRegularizedAdditiveStep_iff]; constructor
  · intro hstep
    refine ⟨fun α ↦ τ • Ring.inverse (1 + (σ * τ) • rowSplitOp A α) (rowSplitOp A α yPrev),
      fun α ↦ (huniq α _).mpr rfl, ?_⟩
    have h1 := congrArg (τ • ·) hstep
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, Finset.smul_sum, smul_zero] at h1
    rw [sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h1), neg_add_eq_sub]
  · rintro ⟨z, hz, rfl⟩
    simp_rw [fun α ↦ (huniq α (z α)).mp (hz α), ← Finset.smul_sum, sub_sub_cancel_left,
      smul_neg, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, neg_add_cancel]

end RegularizedAdditive

/-! ### Fryazinov--Strang 2p-Stage Symmetrized Splitting -/

section FryazinovStrang

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `2p`-stage Fryazinov--Strang symmetrized splitting operators:
`A_k = (1 / 2) • symmSplitOp A (R k)` for `0 ≤ k < p` and
`A_k = (1 / 2) • symmSplitOp A (R (2p - 1 - k))` for `p ≤ k < 2p`. -/
def fryazinovStrangOp (A : E →L[ℝ] E) (R : Fin p → (E →L[ℝ] E))
    (k : Fin (2 * p)) : E →L[ℝ] E :=
  if hk : k.1 < p then (1 / 2 : ℝ) • symmSplitOp A (R ⟨k.1, hk⟩)
  else (1 / 2 : ℝ) • symmSplitOp A (R ⟨2 * p - 1 - k.1, by omega⟩)

theorem fryazinovStrangOp_def (A : E →L[ℝ] E) (R : Fin p → (E →L[ℝ] E)) (k : Fin (2 * p)) :
    fryazinovStrangOp A R k =
      if hk : k.1 < p then (1 / 2 : ℝ) • symmSplitOp A (R ⟨k.1, hk⟩)
      else (1 / 2 : ℝ) • symmSplitOp A (R ⟨2 * p - 1 - k.1, by omega⟩) := rfl

theorem fryazinovStrangOp_of_lt (A : E →L[ℝ] E) (R : Fin p → (E →L[ℝ] E))
    {k : Fin (2 * p)} (hk : k.1 < p) :
    fryazinovStrangOp A R k = (1 / 2 : ℝ) • symmSplitOp A (R ⟨k.1, hk⟩) :=
  dite_eq_left hk

theorem fryazinovStrangOp_of_ge (A : E →L[ℝ] E) (R : Fin p → (E →L[ℝ] E))
    {k : Fin (2 * p)} (hk : p ≤ k.1) :
    fryazinovStrangOp A R k = (1 / 2 : ℝ) • symmSplitOp A (R ⟨2 * p - 1 - k.1, by omega⟩) :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- Nonnegativity of every `2p`-stage Fryazinov--Strang operator summand when `∀ α, 0 ≤ R α`. -/
theorem fryazinovStrangOp_nonneg (A : E →L[ℝ] E) {R : Fin p → (E →L[ℝ] E)}
    (hR : ∀ α : Fin p, 0 ≤ R α) (k : Fin (2 * p)) : 0 ≤ fryazinovStrangOp A R k := by
  rw [fryazinovStrangOp_def]
  split_ifs <;> exact smul_nonneg (by norm_num) (symmSplitOp_nonneg A (hR _))

private def fryazinovEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨2 * p - 1 - j.1, by omega⟩
  invFun k := if hk : k.1 < p then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨2 * p - 1 - k.1, by omega⟩
  left_inv
    | Sum.inl i => by dsimp only; rw [dite_eq_left i.isLt]
    | Sum.inr j => by
      dsimp only; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
  right_inv k := by
    dsimp only; by_cases hk : k.1 < p
    · rw [dite_eq_left hk]
    · rw [dite_eq_right hk]; ext; dsimp only; omega

/-- Sum identity `∑ k, fryazinovStrangOp A R k = A` whenever `0 ≤ A` and `∑ α, R α = 1`. -/
theorem sum_fryazinovStrangOp_eq {A : E →L[ℝ] E} (hA : 0 ≤ A)
    {R : Fin p → (E →L[ℝ] E)} (hsum : ∑ α : Fin p, R α = 1) :
    ∑ k : Fin (2 * p), fryazinovStrangOp A R k = A := by
  rw [← (fryazinovEquiv p).sum_comp]
  simp only [Fintype.sum_sum_type, fryazinovEquiv, Equiv.coe_fn_mk]
  have hleft : ∀ i : Fin p, fryazinovStrangOp A R ⟨i.1, by omega⟩ =
      (1 / 2 : ℝ) • symmSplitOp A (R i) := fun i ↦ fryazinovStrangOp_of_lt A R i.isLt
  have hright : ∀ j : Fin p, fryazinovStrangOp A R ⟨2 * p - 1 - j.1, by omega⟩ =
      (1 / 2 : ℝ) • symmSplitOp A (R j) := fun j ↦ by
    rw [fryazinovStrangOp_of_ge A R (by dsimp only; omega),
      show (⟨2 * p - 1 - (2 * p - 1 - j.1), by omega⟩ : Fin p) = j by ext; dsimp only; omega]
  simp_rw [hleft, hright, ← Finset.smul_sum, sum_symmSplitOp_eq hA hsum, ← add_smul]; norm_num

/-- Unconditional stability of the `2p`-stage Fryazinov--Strang symmetrized componentwise
splitting scheme at `σ = 1 / 2`: `‖w (n * (2 * p))‖ ≤ ‖w 0‖` for all `n : ℕ`. -/
theorem fryazinovStrang_stability (A : E →L[ℝ] E) {R : Fin p → (E →L[ℝ] E)}
    (hR : ∀ α : Fin p, 0 ≤ R α) {τ : ℝ} (hτ : 0 < τ)
    {w : ℕ → E} (hw : IsComponentwiseSplittingScheme (fryazinovStrangOp A R) τ (1 / 2) w)
    (n : ℕ) : ‖w (n * (2 * p))‖ ≤ ‖w 0‖ :=
  componentwiseSplitting_stability (fryazinovStrangOp A R) hτ le_rfl
    (fryazinovStrangOp_nonneg A hR) hw n

section PhysicalFryazinovStrang

variable {H : Fin p → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Physical-space `2p`-stage Fryazinov--Strang row-splitting operators:
`A_k = (1 / 2) • rowSplitOp A α` in palindromic forward-backward order across `2p` stages. -/
def fryazinovStrangRowOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) (k : Fin (2 * p)) :
    PiLp 2 H →L[ℝ] PiLp 2 H :=
  if hk : k.1 < p then (1 / 2 : ℝ) • rowSplitOp A ⟨k.1, hk⟩
  else (1 / 2 : ℝ) • rowSplitOp A ⟨2 * p - 1 - k.1, by omega⟩

theorem fryazinovStrangRowOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (k : Fin (2 * p)) :
    fryazinovStrangRowOp A k =
      if hk : k.1 < p then (1 / 2 : ℝ) • rowSplitOp A ⟨k.1, hk⟩
      else (1 / 2 : ℝ) • rowSplitOp A ⟨2 * p - 1 - k.1, by omega⟩ := rfl

theorem fryazinovStrangRowOp_of_lt (A : PiLp 2 H →L[ℝ] PiLp 2 H)
    {k : Fin (2 * p)} (hk : k.1 < p) :
    fryazinovStrangRowOp A k = (1 / 2 : ℝ) • rowSplitOp A ⟨k.1, hk⟩ :=
  dite_eq_left hk

theorem fryazinovStrangRowOp_of_ge (A : PiLp 2 H →L[ℝ] PiLp 2 H)
    {k : Fin (2 * p)} (hk : p ≤ k.1) :
    fryazinovStrangRowOp A k = (1 / 2 : ℝ) • rowSplitOp A ⟨2 * p - 1 - k.1, by omega⟩ :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- Sum identity `∑ k, fryazinovStrangRowOp A k = A`. -/
theorem sum_fryazinovStrangRowOp_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    ∑ k : Fin (2 * p), fryazinovStrangRowOp A k = A := by
  rw [← (fryazinovEquiv p).sum_comp]
  simp only [Fintype.sum_sum_type, fryazinovEquiv, Equiv.coe_fn_mk]
  have hleft : ∀ i : Fin p, fryazinovStrangRowOp A ⟨i.1, by omega⟩ =
      (1 / 2 : ℝ) • rowSplitOp A i := fun i ↦ fryazinovStrangRowOp_of_lt A i.isLt
  have hright : ∀ j : Fin p, fryazinovStrangRowOp A ⟨2 * p - 1 - j.1, by omega⟩ =
      (1 / 2 : ℝ) • rowSplitOp A j := fun j ↦ by
    rw [fryazinovStrangRowOp_of_ge A (by dsimp only; omega),
      show (⟨2 * p - 1 - (2 * p - 1 - j.1), by omega⟩ : Fin p) = j by ext; dsimp only; omega]
  simp_rw [hleft, hright, ← Finset.smul_sum, sum_rowSplitOp_eq, ← add_smul]; norm_num

/-- Physical-space `2p`-stage Fryazinov--Strang column-splitting operators:
`A_k = (1 / 2) • colSplitOp A α` in palindromic forward-backward order across `2p` stages. -/
def fryazinovStrangColOp (A : PiLp 2 H →L[ℝ] PiLp 2 H) (k : Fin (2 * p)) :
    PiLp 2 H →L[ℝ] PiLp 2 H :=
  if hk : k.1 < p then (1 / 2 : ℝ) • colSplitOp A ⟨k.1, hk⟩
  else (1 / 2 : ℝ) • colSplitOp A ⟨2 * p - 1 - k.1, by omega⟩

theorem fryazinovStrangColOp_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (k : Fin (2 * p)) :
    fryazinovStrangColOp A k =
      if hk : k.1 < p then (1 / 2 : ℝ) • colSplitOp A ⟨k.1, hk⟩
      else (1 / 2 : ℝ) • colSplitOp A ⟨2 * p - 1 - k.1, by omega⟩ := rfl

theorem fryazinovStrangColOp_of_lt (A : PiLp 2 H →L[ℝ] PiLp 2 H)
    {k : Fin (2 * p)} (hk : k.1 < p) :
    fryazinovStrangColOp A k = (1 / 2 : ℝ) • colSplitOp A ⟨k.1, hk⟩ :=
  dite_eq_left hk

theorem fryazinovStrangColOp_of_ge (A : PiLp 2 H →L[ℝ] PiLp 2 H)
    {k : Fin (2 * p)} (hk : p ≤ k.1) :
    fryazinovStrangColOp A k = (1 / 2 : ℝ) • colSplitOp A ⟨2 * p - 1 - k.1, by omega⟩ :=
  dite_eq_right (Nat.not_lt.mpr hk)

/-- Sum identity `∑ k, fryazinovStrangColOp A k = A`. -/
theorem sum_fryazinovStrangColOp_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) :
    ∑ k : Fin (2 * p), fryazinovStrangColOp A k = A := by
  rw [← (fryazinovEquiv p).sum_comp]
  simp only [Fintype.sum_sum_type, fryazinovEquiv, Equiv.coe_fn_mk]
  have hleft : ∀ i : Fin p, fryazinovStrangColOp A ⟨i.1, by omega⟩ =
      (1 / 2 : ℝ) • colSplitOp A i := fun i ↦ fryazinovStrangColOp_of_lt A i.isLt
  have hright : ∀ j : Fin p, fryazinovStrangColOp A ⟨2 * p - 1 - j.1, by omega⟩ =
      (1 / 2 : ℝ) • colSplitOp A j := fun j ↦ by
    rw [fryazinovStrangColOp_of_ge A (by dsimp only; omega),
      show (⟨2 * p - 1 - (2 * p - 1 - j.1), by omega⟩ : Fin p) = j by ext; dsimp only; omega]
  simp_rw [hleft, hright, ← Finset.smul_sum, sum_colSplitOp_eq, ← add_smul]; norm_num

variable [∀ i, FiniteDimensional ℝ (H i)]

/-- Exact substep equivalence between the physical-space `2p`-stage Fryazinov--Strang
row-splitting substep and its `A^{1/2}`-symmetrized counterpart. -/
theorem isFryazinovStrangRowStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    (k : Fin (2 * p)) (τ σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 (fryazinovStrangRowOp A k) τ σ yPrev yNext ↔
      IsWeightedTwoLevelStep 1 (fryazinovStrangOp A (coordProjOp H) k) τ σ
        (cfcSqrtEquiv hA.isStrictlyPositive yPrev)
        (cfcSqrtEquiv hA.isStrictlyPositive yNext) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  refine weightedStep_intertwine_iff (CFC.sqrt A) hA.cfcSqrt_isPosDefOp.injective
    (fryazinovStrangRowOp A k) (fryazinovStrangOp A (coordProjOp H) k) (fun x ↦ ?_) τ σ yPrev yNext
  by_cases hk : k.1 < p
  · rw [fryazinovStrangRowOp_of_lt A hk, fryazinovStrangOp_of_lt A (coordProjOp H) hk,
      smul_apply, smul_apply, map_smul, rowSplitOp_def, symmSplitOp_def]
    congr 1; rw [← comp_apply, ← comp_apply, cfcSqrt_comp_rowSplit hA.nonneg (coordProjOp H _)]
    rfl
  · have hge : p ≤ k.1 := Nat.not_lt.mp hk
    rw [fryazinovStrangRowOp_of_ge A hge, fryazinovStrangOp_of_ge A (coordProjOp H) hge,
      smul_apply, smul_apply, map_smul, rowSplitOp_def, symmSplitOp_def]
    congr 1; rw [← comp_apply, ← comp_apply, cfcSqrt_comp_rowSplit hA.nonneg (coordProjOp H _)]
    rfl

/-- Exact substep equivalence between the physical-space `2p`-stage Fryazinov--Strang
column-splitting substep and its `A^{-1/2}`-symmetrized counterpart. -/
theorem isFryazinovStrangColStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    (k : Fin (2 * p)) (τ σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsWeightedTwoLevelStep 1 (fryazinovStrangColOp A k) τ σ yPrev yNext ↔
      IsWeightedTwoLevelStep 1 (fryazinovStrangOp A (coordProjOp H) k) τ σ
        (A.invSqrt yPrev) (A.invSqrt yNext) := by
  refine weightedStep_intertwine_iff A.invSqrt hA.invSqrt_isPosDefOp.injective
    (fryazinovStrangColOp A k) (fryazinovStrangOp A (coordProjOp H) k) (fun x ↦ ?_) τ σ yPrev yNext
  by_cases hk : k.1 < p
  · rw [fryazinovStrangColOp_of_lt A hk, fryazinovStrangOp_of_lt A (coordProjOp H) hk,
      smul_apply, smul_apply, map_smul, colSplitOp_def, symmSplitOp_def]
    congr 1; rw [← comp_apply, ← comp_apply, invSqrt_comp_colSplit hA (coordProjOp H _)]
    rfl
  · have hge : p ≤ k.1 := Nat.not_lt.mp hk
    rw [fryazinovStrangColOp_of_ge A hge, fryazinovStrangOp_of_ge A (coordProjOp H) hge,
      smul_apply, smul_apply, map_smul, colSplitOp_def, symmSplitOp_def]
    congr 1; rw [← comp_apply, ← comp_apply, invSqrt_comp_colSplit hA (coordProjOp H _)]
    rfl

/-- Unconditional `H_A`-energy stability of the physical-space `2p`-stage Fryazinov--Strang
row-splitting scheme at `σ = 1 / 2`: `‖y (n * (2 * p))‖_A ≤ ‖y 0‖_A`. -/
theorem fryazinovStrangRow_stability {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ : ℝ} (hτ : 0 < τ) {y : ℕ → PiLp 2 H}
    (hy : IsComponentwiseSplittingScheme (fryazinovStrangRowOp A) τ (1 / 2) y) (n : ℕ) :
    A.deformedNorm (y (n * (2 * p))) ≤ A.deformedNorm (y 0) := by
  have := clm_smulCommClass (E := PiLp 2 H)
  simpa only [← hA.deformedNorm_eq_norm_cfcSqrt] using
    fryazinovStrang_stability A (coordProjOp_nonneg H) hτ
      (w := fun m ↦ CFC.sqrt A (y m))
      (fun m k ↦ (isFryazinovStrangRowStep_iff hA k τ (1 / 2) _ _).mp (hy m k)) n

/-- Unconditional `H_{A⁻¹}`-energy stability of the physical-space `2p`-stage Fryazinov--Strang
column-splitting scheme at `σ = 1 / 2`: `‖y (n * (2 * p))‖_{A⁻¹} ≤ ‖y 0‖_{A⁻¹}`. -/
theorem fryazinovStrangCol_stability {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : IsPosDefOp A)
    {τ : ℝ} (hτ : 0 < τ) {y : ℕ → PiLp 2 H}
    (hy : IsComponentwiseSplittingScheme (fryazinovStrangColOp A) τ (1 / 2) y) (n : ℕ) :
    hA.inv.deformedNorm (y (n * (2 * p))) ≤ hA.inv.deformedNorm (y 0) := by
  simpa only [← hA.inv_deformedNorm_eq_norm_invSqrt] using
    fryazinovStrang_stability A (coordProjOp_nonneg H) hτ
      (w := fun m ↦ A.invSqrt (y m))
      (fun m k ↦ (isFryazinovStrangColStep_iff hA k τ (1 / 2) _ _).mp (hy m k)) n

end PhysicalFryazinovStrang

end FryazinovStrang

end Papers.arxiv_2408_13553
