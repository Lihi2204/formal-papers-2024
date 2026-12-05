module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler, "A Complete Set of Quadratic Constraints
for Repeated ReLU and Generalizations", arXiv:2407.06888 (v1), https://arxiv.org/abs/2407.06888.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2407_06888.Defs
import Papers.arxiv_2407_06888.CompleteQCs

/-!
# Stability, Copositivity Relaxations, and Sum QCs (`arXiv:2407.06888v1`)

Formalizes discrete-time LTI feedback stability, induced $\ell_2$ gain, copositivity relaxations,
and sum QC equivalences for Sahel Vahedi Noori, Bin Hu, Geir Dullerud, and Peter Seiler,
*"A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations"*
(`arXiv:2407.06888v1`), in `Papers.arxiv_2407_06888` under standard Lean axioms.

## Main declarations

- **Discrete-time LTI feedback interconnection & dissipation LMI**: `LtiSystem`,
  `IsWellPosedLti`, `IsClosedLoopTrajectory`, `existsUnique_closedLoopTrajectory`,
  `IsInternallyStable`, `HasL2GainBound`, `HasFiniteL2Gain`, `inducedL2Gain`,
  `inducedL2Gain_eq_top_iff`, `inducedL2Gain_lt_ofReal_iff`, `stabilityLMI` (with block-by-block
  characterization `stabilityLMI_eq_explicit_fromBlocks`),
  `lti_relu_internallyStable_and_inducedL2Gain_lt`, the nontrivial implicit-loop witness
  `exists_wellPosed_ltiSystem_and_strictLMI_witness`, and the unstable infinite-gain sanity witness
  `exists_wellPosed_ltiSystem_infinite_inducedL2Gain`.
- **Copositivity relaxations**: `relaxedQcSet2` ($\hat{\mathcal{M}}_2$),
  `relaxedCompleteQCSet` ($\hat{\mathcal{M}}_c$), and inclusions
  `relaxedQcSet2_subset_qcSet2`, `relaxedCompleteQCSet_subset_completeQCSet`,
  `qcSet1_subset_relaxedCompleteQCSet`, `relaxedQcSet2_subset_relaxedCompleteQCSet`, and
  `qcSet3_subset_relaxedCompleteQCSet`.
- **Combined QC families**: `qcSet12` ($\mathcal{M}_{12}$), `qcSet123`
  ($\mathcal{M}_{123}$), `relaxedQcSet12` ($\hat{\mathcal{M}}_{12}$), `relaxedQcSet123`
  ($\hat{\mathcal{M}}_{123}$), `qcSet12_eq_qcSet123`, and `relaxedQcSet12_eq_relaxedQcSet123`.

## Source correspondence

- Section 5.1: `LtiSystem`, `IsWellPosedLti`,
  `IsClosedLoopTrajectory`, `existsUnique_closedLoopTrajectory`, `IsInternallyStable`,
  `HasL2GainBound`, `HasFiniteL2Gain`, `inducedL2Gain`.
- Section 5.2, Theorem 6: `stabilityLMI`,
  `stabilityLMI_eq_explicit_fromBlocks`, `lti_relu_internallyStable_and_inducedL2Gain_lt`,
  `exists_wellPosed_ltiSystem_and_strictLMI_witness`.
- Section 5.3, Lemma 6: `relaxedQcSet2`,
  `relaxedCompleteQCSet`, `relaxedQcSet2_subset_qcSet2`,
  `relaxedCompleteQCSet_subset_completeQCSet`, `qcSet1_subset_relaxedCompleteQCSet`,
  `relaxedQcSet2_subset_relaxedCompleteQCSet`, `qcSet3_subset_relaxedCompleteQCSet`.
- Section 5.4, Theorem 7 & Footnote 2: `qcSet12`, `qcSet123`, `relaxedQcSet12`, `relaxedQcSet123`,
  `qcSet12_eq_qcSet123`, `relaxedQcSet12_eq_relaxedQcSet123`.
-/

namespace Papers.arxiv_2407_06888

open Matrix

public section

/-! ### Private Linear-Algebra and Quadratic-Form Helpers -/

private lemma sumElim_dotProduct_sumElim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct]

private lemma dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * B * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma dotProduct_self_eq_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ x = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma quadForm_le_entrySum_mul_dotProduct {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (E *ᵥ x) ≤ (∑ i : ι, ∑ j : ι, |E i j|) * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ (E *ᵥ x) = ∑ i : ι, ∑ j : ι, E i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : ι, ∑ j : ι, E i j * (x i * x j) ≤
      ∑ i : ι, ∑ j : ι, |E i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      have h0 : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (x i), sq_abs (x j)]
    calc E i j * (x i * x j) ≤ |E i j * (x i * x j)| := le_abs_self _
      _ = |E i j| * |x i * x j| := abs_mul _ _
      _ ≤ |E i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  have h3 : ∑ i : ι, ∑ j : ι, |E i j| * ((x i ^ 2 + x j ^ 2) / 2) ≤
      (∑ i : ι, ∑ j : ι, |E i j|) * (x ⬝ᵥ x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hxi : x i ^ 2 ≤ x ⬝ᵥ x := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
    have hxj : x j ^ 2 ≤ x ⬝ᵥ x := by
      rw [dotProduct, sq]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
    have hhalf : (x i ^ 2 + x j ^ 2) / 2 ≤ x ⬝ᵥ x := by linarith
    exact mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
  exact h1 ▸ h2.trans h3

private lemma exists_eps_pos_perturbed_posSemidef {ι : Type*} [Finite ι]
    {H E : Matrix ι ι ℝ} (hH : H.PosDef) (hE : E.IsSymm) {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ (H - ε • E).PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨b / 2, half_pos hb, half_lt_self hb, ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).sub (hE.smul _)
    · have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
  · let f : EuclideanSpace ℝ ι → ℝ := fun z ↦ z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)
    have hf_cont : Continuous f := by
      have hcoord : ∀ i : ι, Continuous fun z : EuclideanSpace ℝ ι ↦ z.ofLp i := fun i ↦
        (continuous_apply i).comp (EuclideanSpace.equiv ι ℝ).continuous
      have hsum : ∀ (s : Finset ι) (g : ι → EuclideanSpace ℝ ι → ℝ),
          (∀ i ∈ s, Continuous (g i)) → Continuous fun z ↦ ∑ i ∈ s, g i z := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s has ih =>
          have hg' : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
          have hmem : Continuous (g a) := hg a (Finset.mem_insert_self a s)
          have hadd : Continuous fun z ↦ g a z + ∑ i ∈ s, g i z := Continuous.add hmem (ih hg')
          simpa [Finset.sum_insert has] using hadd
      simp only [f, dotProduct, Matrix.mulVec]
      refine hsum Finset.univ _ fun i _ ↦ (hcoord i).mul ?_
      exact hsum Finset.univ _ fun j _ ↦ continuous_const.mul (hcoord j)
    have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
      isCompact_sphere 0 1
    obtain ⟨i₀⟩ := hNe
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
      refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
      simp
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      hsphere_comp.exists_isMinOn hsphere_ne hf_cont.continuousOn
    have hz₀_ne : z₀.ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖z₀‖ = 1 := by simpa using hz₀_mem
      have hz0 : z₀ = 0 := (EuclideanSpace.equiv ι ℝ).injective (by simpa using h0)
      simp [hz0] at hnorm
    set m : ℝ := f z₀
    have hm_pos : 0 < m := by
      simpa [f, m] using hH.dotProduct_mulVec_pos hz₀_ne
    have hH_lower : ∀ z : ι → ℝ, m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (H *ᵥ z) := by
      intro z
      by_cases hz : z = 0
      · subst hz
        simp
      · let zp : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm z
        have hzp_ne : zp ≠ 0 := by
          intro h0
          exact hz (by simpa [zp] using congrArg (EuclideanSpace.equiv ι ℝ) h0)
        have hnorm_pos : 0 < ‖zp‖ := norm_pos_iff.mpr hzp_ne
        let u : EuclideanSpace ℝ ι := (‖zp‖⁻¹) • zp
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmin : m ≤ f u := hz₀_min hu_mem
        have hu_val : f u = (‖zp‖ ^ 2)⁻¹ * (z ⬝ᵥ (H *ᵥ z)) := by
          have huf : u.ofLp = (‖zp‖⁻¹) • z := rfl
          simp only [f, huf, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        have hnorm_sq : ‖zp‖ ^ 2 = z ⬝ᵥ z := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp [zp, dotProduct, sq]
        rw [hu_val, hnorm_sq] at hmin
        have hzz_pos : 0 < z ⬝ᵥ z := hnorm_sq ▸ sq_pos_of_pos hnorm_pos
        have hmul := (le_inv_mul_iff₀ hzz_pos).mp hmin
        linarith
    let C : ℝ := (∑ i : ι, ∑ j : ι, |E i j|) + 1
    have hC_pos : 0 < C := by
      have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, |E i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hE_upper : ∀ z : ι → ℝ, z ⬝ᵥ (E *ᵥ z) ≤ C * (z ⬝ᵥ z) := fun z ↦ by
      have hle := quadForm_le_entrySum_mul_dotProduct E z
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      nlinarith
    let ε : ℝ := min (m / (2 * C)) (b / 2)
    have hε_pos : 0 < ε := lt_min (div_pos hm_pos (by positivity)) (half_pos hb)
    have hε_lt_b : ε < b := (min_le_right _ _).trans_lt (half_lt_self hb)
    have hε_le : ε ≤ m / C :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith))
    refine ⟨ε, hε_pos, hε_lt_b, ?_⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian).sub (hE.smul _)
    · have hsub : star z ⬝ᵥ ((H - ε • E) *ᵥ z) = z ⬝ᵥ (H *ᵥ z) - ε * (z ⬝ᵥ (E *ᵥ z)) := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hsub]
      have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hm1 := hH_lower z
      have hE1 := hE_upper z
      have hεC : ε * C ≤ m := (le_div_iff₀ hC_pos).mp hε_le
      nlinarith [mul_le_mul_of_nonneg_left hE1 hε_pos.le, mul_le_mul_of_nonneg_right hεC hzz]

/-! ### Section 5.1–5.2: Discrete-Time LTI Feedback Interconnection and Theorem 6 -/

/-- Nominal discrete-time linear time-invariant (LTI) system $G$ in feedback interconnection
$F_U(G, \Phi)$ with repeated ReLU $\Phi : \mathbb{R}^{n_v} \to \mathbb{R}^{n_v}$. -/
@[ext]
structure LtiSystem (nx nv nd ne : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Feedback input matrix $B_1 \in \mathbb{R}^{n_x \times n_v}$. -/
  B₁ : Matrix (Fin nx) (Fin nv) ℝ
  /-- Exogenous disturbance input matrix $B_2 \in \mathbb{R}^{n_x \times n_d}$. -/
  B₂ : Matrix (Fin nx) (Fin nd) ℝ
  /-- Feedback output matrix $C_1 \in \mathbb{R}^{n_v \times n_x}$. -/
  C₁ : Matrix (Fin nv) (Fin nx) ℝ
  /-- Direct feedthrough matrix $D_{11} \in \mathbb{R}^{n_v \times n_v}$. -/
  D₁₁ : Matrix (Fin nv) (Fin nv) ℝ
  /-- Disturbance-to-nonlinearity feedthrough $D_{12} \in \mathbb{R}^{n_v \times n_d}$. -/
  D₁₂ : Matrix (Fin nv) (Fin nd) ℝ
  /-- Performance output matrix $C_2 \in \mathbb{R}^{n_e \times n_x}$. -/
  C₂ : Matrix (Fin ne) (Fin nx) ℝ
  /-- Nonlinearity-to-performance feedthrough $D_{21} \in \mathbb{R}^{n_e \times n_v}$. -/
  D₂₁ : Matrix (Fin ne) (Fin nv) ℝ
  /-- Disturbance-to-performance feedthrough $D_{22} \in \mathbb{R}^{n_e \times n_d}$. -/
  D₂₂ : Matrix (Fin ne) (Fin nd) ℝ

/-- Well-posedness of the feedback interconnection $F_U(G, \Phi)$: for every state $x$ and input
$d$, the implicit algebraic loop $v = C_1 x + D_{11} \Phi(v) + D_{12} d$ admits a unique
solution $v \in \mathbb{R}^{n_v}$. -/
def IsWellPosedLti {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) : Prop :=
  ∀ (x : Fin nx → ℝ) (d : Fin nd → ℝ),
    ∃! v : Fin nv → ℝ, v = G.C₁ *ᵥ x + G.D₁₁ *ᵥ repeatedRelu nv v + G.D₁₂ *ᵥ d

/-- Definitional equation for `IsWellPosedLti`. -/
theorem isWellPosedLti_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    IsWellPosedLti G = ∀ (x : Fin nx → ℝ) (d : Fin nd → ℝ),
      ∃! v : Fin nv → ℝ, v = G.C₁ *ᵥ x + G.D₁₁ *ᵥ repeatedRelu nv v + G.D₁₂ *ᵥ d := by
  rfl

@[simp, grind =]
theorem isWellPosedLti_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} :
    IsWellPosedLti G ↔ ∀ (x : Fin nx → ℝ) (d : Fin nd → ℝ),
      ∃! v : Fin nv → ℝ, v = G.C₁ *ᵥ x + G.D₁₁ *ᵥ repeatedRelu nv v + G.D₁₂ *ᵥ d :=
  Iff.rfl

/-- Closed-loop trajectory condition for $F_U(G, \Phi)$ starting from $x(0) = x_0$ under
exogenous input $d : \mathbb{N} \to \mathbb{R}^{n_d}$. -/
def IsClosedLoopTrajectory {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (x₀ : Fin nx → ℝ) (d : ℕ → Fin nd → ℝ) (x : ℕ → Fin nx → ℝ)
    (v w : ℕ → Fin nv → ℝ) (e : ℕ → Fin ne → ℝ) : Prop :=
  x 0 = x₀ ∧
    ∀ k : ℕ,
      x (k + 1) = G.A *ᵥ x k + G.B₁ *ᵥ w k + G.B₂ *ᵥ d k ∧
      v k = G.C₁ *ᵥ x k + G.D₁₁ *ᵥ w k + G.D₁₂ *ᵥ d k ∧
      w k = repeatedRelu nv (v k) ∧
      e k = G.C₂ *ᵥ x k + G.D₂₁ *ᵥ w k + G.D₂₂ *ᵥ d k

/-- Definitional equation for `IsClosedLoopTrajectory`. -/
theorem isClosedLoopTrajectory_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (x₀ : Fin nx → ℝ) (d : ℕ → Fin nd → ℝ) (x : ℕ → Fin nx → ℝ)
    (v w : ℕ → Fin nv → ℝ) (e : ℕ → Fin ne → ℝ) :
    IsClosedLoopTrajectory G x₀ d x v w e =
      (x 0 = x₀ ∧
        ∀ k : ℕ,
          x (k + 1) = G.A *ᵥ x k + G.B₁ *ᵥ w k + G.B₂ *ᵥ d k ∧
          v k = G.C₁ *ᵥ x k + G.D₁₁ *ᵥ w k + G.D₁₂ *ᵥ d k ∧
          w k = repeatedRelu nv (v k) ∧
          e k = G.C₂ *ᵥ x k + G.D₂₁ *ᵥ w k + G.D₂₂ *ᵥ d k) := by
  rfl

@[simp, grind =]
theorem isClosedLoopTrajectory_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne}
    {x₀ : Fin nx → ℝ} {d : ℕ → Fin nd → ℝ} {x : ℕ → Fin nx → ℝ}
    {v w : ℕ → Fin nv → ℝ} {e : ℕ → Fin ne → ℝ} :
    IsClosedLoopTrajectory G x₀ d x v w e ↔
      (x 0 = x₀ ∧
        ∀ k : ℕ,
          x (k + 1) = G.A *ᵥ x k + G.B₁ *ᵥ w k + G.B₂ *ᵥ d k ∧
          v k = G.C₁ *ᵥ x k + G.D₁₁ *ᵥ w k + G.D₁₂ *ᵥ d k ∧
          w k = repeatedRelu nv (v k) ∧
          e k = G.C₂ *ᵥ x k + G.D₂₁ *ᵥ w k + G.D₂₂ *ᵥ d k) :=
  Iff.rfl

/-- Well-posedness implies existence and uniqueness of closed-loop trajectories $(x, v, w, e)$
for every initial state $x_0$ and input sequence $d$. -/
theorem existsUnique_closedLoopTrajectory {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne}
    (hwp : IsWellPosedLti G) (x₀ : Fin nx → ℝ) (d : ℕ → Fin nd → ℝ) :
    ∃! sol : (ℕ → Fin nx → ℝ) × (ℕ → Fin nv → ℝ) × (ℕ → Fin nv → ℝ) × (ℕ → Fin ne → ℝ),
      IsClosedLoopTrajectory G x₀ d sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 := by
  classical
  let vStep : (Fin nx → ℝ) → (Fin nd → ℝ) → (Fin nv → ℝ) :=
    fun xk dk ↦ Classical.choose (hwp xk dk).exists
  have hvStep : ∀ xk dk,
      vStep xk dk = G.C₁ *ᵥ xk + G.D₁₁ *ᵥ repeatedRelu nv (vStep xk dk) + G.D₁₂ *ᵥ dk :=
    fun xk dk ↦ Classical.choose_spec (hwp xk dk).exists
  let x : ℕ → Fin nx → ℝ :=
    Nat.rec x₀ (fun k xk ↦ G.A *ᵥ xk + G.B₁ *ᵥ repeatedRelu nv (vStep xk (d k)) + G.B₂ *ᵥ d k)
  let v : ℕ → Fin nv → ℝ := fun k ↦ vStep (x k) (d k)
  let w : ℕ → Fin nv → ℝ := fun k ↦ repeatedRelu nv (v k)
  let e : ℕ → Fin ne → ℝ := fun k ↦ G.C₂ *ᵥ x k + G.D₂₁ *ᵥ w k + G.D₂₂ *ᵥ d k
  refine ⟨(x, v, w, e), ?_, ?_⟩
  · refine isClosedLoopTrajectory_iff.mpr ⟨rfl, fun k ↦ ⟨rfl, ?_, rfl, rfl⟩⟩
    exact hvStep (x k) (d k)
  · rintro ⟨x', v', w', e'⟩ htraj
    rcases isClosedLoopTrajectory_iff.mp htraj with ⟨hx₀', hstep'⟩
    dsimp only at hx₀' hstep'
    have hx_eq : ∀ k : ℕ, x' k = x k ∧ v' k = v k ∧ w' k = w k ∧ e' k = e k := by
      intro k
      induction k with
      | zero =>
        rcases hstep' 0 with ⟨_, hv0, hw0, he0⟩
        have hx0_x : x 0 = x₀ := rfl
        have hv_uniq : v' 0 = v 0 := by
          refine (hwp (x 0) (d 0)).unique ?_ (hvStep (x 0) (d 0))
          rw [hx0_x, ← hx₀', ← hw0]
          exact hv0
        have hw_uniq : w' 0 = w 0 := by rw [hw0, hv_uniq]
        have he_uniq : e' 0 = e 0 := by rw [he0, hx₀', ← hx0_x, hw_uniq]
        exact ⟨hx₀', hv_uniq, hw_uniq, he_uniq⟩
      | succ k ih =>
        rcases ih with ⟨hxk, _, hwk, _⟩
        rcases hstep' k with ⟨hxk1, _, _, _⟩
        have hxk1_eq : x' (k + 1) = x (k + 1) := by
          rw [hxk1, hxk, hwk]
        rcases hstep' (k + 1) with ⟨_, hvk1, hwk1, hek1⟩
        have hv_uniq : v' (k + 1) = v (k + 1) := by
          refine (hwp (x (k + 1)) (d (k + 1))).unique ?_ (hvStep (x (k + 1)) (d (k + 1)))
          rw [← hxk1_eq, ← hwk1]
          exact hvk1
        have hw_uniq : w' (k + 1) = w (k + 1) := by rw [hwk1, hv_uniq]
        have he_uniq : e' (k + 1) = e (k + 1) := by rw [hek1, hxk1_eq, hw_uniq]
        exact ⟨hxk1_eq, hv_uniq, hw_uniq, he_uniq⟩
    ext k i
    · exact congrFun (hx_eq k).1 i
    · exact congrFun (hx_eq k).2.1 i
    · exact congrFun (hx_eq k).2.2.1 i
    · exact congrFun (hx_eq k).2.2.2 i

/-- Internal stability (global asymptotic stability of the zero equilibrium under zero external
input): Lyapunov stability and convergence $x(k) \to 0$ as $k \to \infty$ for all zero-input
trajectories. -/
def IsInternallyStable {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
      (e : ℕ → Fin ne → ℝ),
      IsClosedLoopTrajectory G x₀ 0 x v w e →
      ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm x₀‖ < δ →
      ∀ k : ℕ, ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ < ε) ∧
  (∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
      (e : ℕ → Fin ne → ℝ),
      IsClosedLoopTrajectory G x₀ 0 x v w e → Filter.Tendsto x Filter.atTop (nhds 0))

/-- Definitional equation for `IsInternallyStable`. -/
theorem isInternallyStable_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    IsInternallyStable G =
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
          (e : ℕ → Fin ne → ℝ),
          IsClosedLoopTrajectory G x₀ 0 x v w e →
          ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm x₀‖ < δ →
          ∀ k : ℕ, ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ < ε) ∧
      (∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
          (e : ℕ → Fin ne → ℝ),
          IsClosedLoopTrajectory G x₀ 0 x v w e → Filter.Tendsto x Filter.atTop (nhds 0))) := by
  rfl

@[simp, grind =]
theorem isInternallyStable_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} :
    IsInternallyStable G ↔
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
          (e : ℕ → Fin ne → ℝ),
          IsClosedLoopTrajectory G x₀ 0 x v w e →
          ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm x₀‖ < δ →
          ∀ k : ℕ, ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ < ε) ∧
      (∀ (x₀ : Fin nx → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
          (e : ℕ → Fin ne → ℝ),
          IsClosedLoopTrajectory G x₀ 0 x v w e → Filter.Tendsto x Filter.atTop (nhds 0))) :=
  Iff.rfl

/-- Admissible induced-$\ell_2$ gain bound $g \ge 0$ for the feedback interconnection
$F_U(G, \Phi)$: every input $d \in \ell_2^{n_d}$ starting from $x(0) = 0$ admits a closed-loop
trajectory with $e \in \ell_2^{n_e}$ and $\|e\|_2 \le g \|d\|_2$. -/
def HasL2GainBound {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) (g : ℝ) : Prop :=
  0 ≤ g ∧ ∀ d : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin nd)) 2,
    ∃ (e : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin ne)) 2) (x : ℕ → Fin nx → ℝ)
      (v w : ℕ → Fin nv → ℝ),
      IsClosedLoopTrajectory G 0 (fun k ↦ (d k).ofLp) x v w (fun k ↦ (e k).ofLp) ∧
        ‖e‖ ≤ g * ‖d‖

/-- Definitional equation for `HasL2GainBound`. -/
theorem hasL2GainBound_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) (g : ℝ) :
    HasL2GainBound G g =
      (0 ≤ g ∧ ∀ d : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin nd)) 2,
        ∃ (e : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin ne)) 2) (x : ℕ → Fin nx → ℝ)
          (v w : ℕ → Fin nv → ℝ),
          IsClosedLoopTrajectory G 0 (fun k ↦ (d k).ofLp) x v w (fun k ↦ (e k).ofLp) ∧
            ‖e‖ ≤ g * ‖d‖) := by
  rfl

@[simp, grind =]
theorem hasL2GainBound_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} {g : ℝ} :
    HasL2GainBound G g ↔
      0 ≤ g ∧ ∀ d : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin nd)) 2,
        ∃ (e : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin ne)) 2) (x : ℕ → Fin nx → ℝ)
          (v w : ℕ → Fin nv → ℝ),
          IsClosedLoopTrajectory G 0 (fun k ↦ (d k).ofLp) x v w (fun k ↦ (e k).ofLp) ∧
            ‖e‖ ≤ g * ‖d‖ :=
  Iff.rfl

theorem HasL2GainBound.nonneg {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} {g : ℝ}
    (hg : HasL2GainBound G g) : 0 ≤ g :=
  hg.1

/-- Existence of a finite induced-$\ell_2$ gain bound for $F_U(G, \Phi)$. -/
def HasFiniteL2Gain {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) : Prop :=
  ∃ g : ℝ, HasL2GainBound G g

/-- Definitional equation for `HasFiniteL2Gain`. -/
theorem hasFiniteL2Gain_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    HasFiniteL2Gain G = ∃ g : ℝ, HasL2GainBound G g := by
  rfl

@[simp, grind =]
theorem hasFiniteL2Gain_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} :
    HasFiniteL2Gain G ↔ ∃ g : ℝ, HasL2GainBound G g :=
  Iff.rfl

/-- Extended-real induced $\ell_2$ gain $\|F_U(G, \Phi)\|_{2 \to 2} \in [0, \infty]$ defined as the
infimum over all admissible gain bounds `HasL2GainBound G g` (taking value `⊤` when no finite
$\ell_2$-gain bound exists). -/
noncomputable def inducedL2Gain {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) : ENNReal :=
  ⨅ (g : ℝ) (_ : HasL2GainBound G g), ENNReal.ofReal g

/-- Definitional equation for `inducedL2Gain`. -/
theorem inducedL2Gain_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    inducedL2Gain G = ⨅ (g : ℝ) (_ : HasL2GainBound G g), ENNReal.ofReal g := by
  rfl

/-- `inducedL2Gain G` equals `⊤` if and only if $F_U(G, \Phi)$ has no finite $\ell_2$-gain bound. -/
@[simp]
theorem inducedL2Gain_eq_top_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} :
    inducedL2Gain G = ⊤ ↔ ¬ HasFiniteL2Gain G := by
  simp only [inducedL2Gain_def, iInf_eq_top, hasFiniteL2Gain_iff, not_exists]
  exact ⟨fun h g hg ↦ ENNReal.ofReal_ne_top (h g hg), fun h g hg ↦ absurd hg (h g)⟩

/-- For $\gamma > 0$, $\|F_U(G, \Phi)\|_{2 \to 2} < \gamma$ holds if and only if $F_U(G, \Phi)$
admits an $\ell_2$-gain bound $g < \gamma$. -/
theorem inducedL2Gain_lt_ofReal_iff {nx nv nd ne : ℕ} {G : LtiSystem nx nv nd ne} {γ : ℝ}
    (hγ : 0 < γ) :
    inducedL2Gain G < ENNReal.ofReal γ ↔ ∃ g : ℝ, HasL2GainBound G g ∧ g < γ := by
  simp only [inducedL2Gain_def, iInf_lt_iff, exists_prop]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ENNReal.ofReal_lt_ofReal_iff hγ

private def ltiStateLift {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    Matrix (Fin nx) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ :=
  Matrix.fromCols G.A (Matrix.fromCols G.B₁ G.B₂)

private def ltiPerfLift {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    Matrix (Fin ne) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ :=
  Matrix.fromCols G.C₂ (Matrix.fromCols G.D₂₁ G.D₂₂)

private def ltiQcLift {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne) :
    Matrix (Fin nv ⊕ Fin nv) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ :=
  Matrix.fromRows
    (Matrix.fromCols G.C₁ (Matrix.fromCols G.D₁₁ G.D₁₂))
    (Matrix.fromCols 0 (Matrix.fromCols 1 0))

/-- Stability and $\ell_2$-gain dissipation linear matrix inequality $LMI(P, M, \gamma^2)$ for the
feedback interconnection $F_U(G, \Phi)$. -/
def stabilityLMI {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq : ℝ) : Matrix (Fin nx ⊕ Fin nv ⊕ Fin nd) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ :=
  Matrix.fromBlocks
    (G.Aᵀ * P * G.A - P)
    (Matrix.fromCols (G.Aᵀ * P * G.B₁) (G.Aᵀ * P * G.B₂))
    (Matrix.fromRows (G.B₁ᵀ * P * G.A) (G.B₂ᵀ * P * G.A))
    (Matrix.fromBlocks (G.B₁ᵀ * P * G.B₁) (G.B₁ᵀ * P * G.B₂)
      (G.B₂ᵀ * P * G.B₁) (G.B₂ᵀ * P * G.B₂ - γSq • 1)) +
    Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ) *
      (Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ))ᵀ +
    Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
      (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)) *
      M *
      (Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
        (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)))ᵀ

/-- Definitional equation for `stabilityLMI`. -/
theorem stabilityLMI_def {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq : ℝ) :
    stabilityLMI G P M γSq =
      Matrix.fromBlocks
        (G.Aᵀ * P * G.A - P)
        (Matrix.fromCols (G.Aᵀ * P * G.B₁) (G.Aᵀ * P * G.B₂))
        (Matrix.fromRows (G.B₁ᵀ * P * G.A) (G.B₂ᵀ * P * G.A))
        (Matrix.fromBlocks (G.B₁ᵀ * P * G.B₁) (G.B₁ᵀ * P * G.B₂)
          (G.B₂ᵀ * P * G.B₁) (G.B₂ᵀ * P * G.B₂ - γSq • 1)) +
        Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ) *
          (Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ))ᵀ +
        Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
          (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)) *
          M *
          (Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
            (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)))ᵀ := by
  rfl

/-- Explicit block-by-block expansion of `stabilityLMI G P M γSq`. -/
theorem stabilityLMI_eq_explicit_fromBlocks {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq : ℝ) :
    stabilityLMI G P M γSq =
      Matrix.fromBlocks
        (G.Aᵀ * P * G.A - P + G.C₂ᵀ * G.C₂ + G.C₁ᵀ * M.toBlocks₁₁ * G.C₁)
        (Matrix.fromCols
          (G.Aᵀ * P * G.B₁ + G.C₂ᵀ * G.D₂₁ + G.C₁ᵀ * (M.toBlocks₁₁ * G.D₁₁ + M.toBlocks₁₂))
          (G.Aᵀ * P * G.B₂ + G.C₂ᵀ * G.D₂₂ + G.C₁ᵀ * M.toBlocks₁₁ * G.D₁₂))
        (Matrix.fromRows
          (G.B₁ᵀ * P * G.A + G.D₂₁ᵀ * G.C₂ + (G.D₁₁ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁) * G.C₁)
          (G.B₂ᵀ * P * G.A + G.D₂₂ᵀ * G.C₂ + G.D₁₂ᵀ * M.toBlocks₁₁ * G.C₁))
        (Matrix.fromBlocks
          (G.B₁ᵀ * P * G.B₁ + G.D₂₁ᵀ * G.D₂₁ +
            G.D₁₁ᵀ * (M.toBlocks₁₁ * G.D₁₁ + M.toBlocks₁₂) +
            (M.toBlocks₂₁ * G.D₁₁ + M.toBlocks₂₂))
          (G.B₁ᵀ * P * G.B₂ + G.D₂₁ᵀ * G.D₂₂ + (G.D₁₁ᵀ * M.toBlocks₁₁ + M.toBlocks₂₁) * G.D₁₂)
          (G.B₂ᵀ * P * G.B₁ + G.D₂₂ᵀ * G.D₂₁ + G.D₁₂ᵀ * (M.toBlocks₁₁ * G.D₁₁ + M.toBlocks₁₂))
          (G.B₂ᵀ * P * G.B₂ - γSq • 1 + G.D₂₂ᵀ * G.D₂₂ + G.D₁₂ᵀ * M.toBlocks₁₁ * G.D₁₂)) := by
  rw [stabilityLMI_def]
  have hL₂ : (Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ))ᵀ = ltiPerfLift G := by
    ext i b
    rcases b with j | j | j <;> simp [ltiPerfLift]
  have hL₃ : (Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
      (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)))ᵀ =
      ltiQcLift G := by
    ext a b
    rcases a with i | i <;> rcases b with j | j | j <;>
      simp [ltiQcLift, Matrix.one_apply, eq_comm]
  rw [hL₂, hL₃]
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul] <;>
    simp [ltiPerfLift, ltiQcLift, Matrix.mul_apply, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.one_apply, mul_ite, ite_mul, mul_add, Finset.sum_add_distrib]
  ring

private lemma stabilityLMI_eq_lifts {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq : ℝ) :
    stabilityLMI G P M γSq =
      (ltiStateLift G)ᵀ * P * ltiStateLift G -
        Matrix.fromBlocks P 0 0
          (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
            (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ))) +
        (ltiPerfLift G)ᵀ * ltiPerfLift G +
        (ltiQcLift G)ᵀ * M * ltiQcLift G := by
  have hL₂ : Matrix.fromRows G.C₂ᵀ (Matrix.fromRows G.D₂₁ᵀ G.D₂₂ᵀ) = (ltiPerfLift G)ᵀ := by
    ext a j
    rcases a with i | i | i <;> simp [ltiPerfLift]
  have hL₃ : Matrix.fromRows (Matrix.fromCols G.C₁ᵀ 0)
      (Matrix.fromRows (Matrix.fromCols G.D₁₁ᵀ 1) (Matrix.fromCols G.D₁₂ᵀ 0)) =
      (ltiQcLift G)ᵀ := by
    ext a b
    rcases a with i | i | i <;> rcases b with j | j <;>
      simp [ltiQcLift, Matrix.one_apply, eq_comm]
  rw [stabilityLMI_def, hL₂, hL₃, Matrix.transpose_transpose, Matrix.transpose_transpose]
  congr 2
  ext a b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp [ltiStateLift, Matrix.mul_apply, Matrix.mul_assoc, sub_eq_add_neg]

private lemma ltiStateLift_mulVec {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (x : Fin nx → ℝ) (w : Fin nv → ℝ) (d : Fin nd → ℝ) :
    ltiStateLift G *ᵥ Sum.elim x (Sum.elim w d) = G.A *ᵥ x + G.B₁ *ᵥ w + G.B₂ *ᵥ d := by
  rw [ltiStateLift, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, add_assoc]

private lemma ltiPerfLift_mulVec {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (x : Fin nx → ℝ) (w : Fin nv → ℝ) (d : Fin nd → ℝ) :
    ltiPerfLift G *ᵥ Sum.elim x (Sum.elim w d) = G.C₂ *ᵥ x + G.D₂₁ *ᵥ w + G.D₂₂ *ᵥ d := by
  rw [ltiPerfLift, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, add_assoc]

private lemma ltiQcLift_mulVec {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (x : Fin nx → ℝ) (w : Fin nv → ℝ) (d : Fin nd → ℝ) :
    ltiQcLift G *ᵥ Sum.elim x (Sum.elim w d) =
      Sum.elim (G.C₁ *ᵥ x + G.D₁₁ *ᵥ w + G.D₁₂ *ᵥ d) w := by
  rw [ltiQcLift, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim]
  simp [add_assoc]

theorem isSymm_stabilityLMI {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.IsSymm)
    {M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ} (hM : M.IsSymm) (γSq : ℝ) :
    (stabilityLMI G P M γSq).IsSymm := by
  rw [stabilityLMI_eq_lifts]
  have h1 : ((ltiStateLift G)ᵀ * P * ltiStateLift G).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  have h2 : (Matrix.fromBlocks P 0 0
      (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
        (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ)))).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, hP.eq,
      Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one]
  have h3 : ((ltiPerfLift G)ᵀ * ltiPerfLift G).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h4 : ((ltiQcLift G)ᵀ * M * ltiQcLift G).IsSymm := by
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.eq, Matrix.mul_assoc]
  exact ((h1.sub h2).add h3).add h4

theorem dotProduct_stabilityLMI_mulVec {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq : ℝ) (x : Fin nx → ℝ) (w : Fin nv → ℝ) (d : Fin nd → ℝ) :
    let x' := G.A *ᵥ x + G.B₁ *ᵥ w + G.B₂ *ᵥ d
    let v := G.C₁ *ᵥ x + G.D₁₁ *ᵥ w + G.D₁₂ *ᵥ d
    let e := G.C₂ *ᵥ x + G.D₂₁ *ᵥ w + G.D₂₂ *ᵥ d
    Sum.elim x (Sum.elim w d) ⬝ᵥ (stabilityLMI G P M γSq *ᵥ Sum.elim x (Sum.elim w d)) =
      x' ⬝ᵥ (P *ᵥ x') - x ⬝ᵥ (P *ᵥ x) - γSq * (d ⬝ᵥ d) + e ⬝ᵥ e +
        Sum.elim v w ⬝ᵥ (M *ᵥ Sum.elim v w) := by
  dsimp only
  rw [stabilityLMI_eq_lifts]
  conv_lhs =>
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    rw [dotProduct_transpose_mul_mul_mulVec, ltiStateLift_mulVec,
      dotProduct_transpose_mul_self_mulVec, ltiPerfLift_mulVec,
      dotProduct_transpose_mul_mul_mulVec, ltiQcLift_mulVec]
  have hdiag : Sum.elim x (Sum.elim w d) ⬝ᵥ
      (Matrix.fromBlocks P 0 0
        (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
          (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ))) *ᵥ
        Sum.elim x (Sum.elim w d)) =
      x ⬝ᵥ (P *ᵥ x) + γSq * (d ⬝ᵥ d) := by
    rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    have hbot : Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
        (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ)) *ᵥ
        Sum.elim w d =
        Sum.elim (0 : Fin nv → ℝ) ((γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ)) *ᵥ d) := by
      rw [Matrix.fromBlocks_mulVec]
      simp
    rw [hbot, sumElim_dotProduct_sumElim, dotProduct_zero, zero_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdiag]
  ring

private lemma stabilityLMI_perturbation_eq {nx nv nd ne : ℕ} (G : LtiSystem nx nv nd ne)
    (P : Matrix (Fin nx) (Fin nx) ℝ) (M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ)
    (γSq ε : ℝ) :
    -stabilityLMI G (P + ε • 1) M γSq - ε • 1 =
      -stabilityLMI G P M γSq -
        ε • ((ltiStateLift G)ᵀ * ltiStateLift G +
          Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin nv ⊕ Fin nd) (Fin nv ⊕ Fin nd) ℝ)) := by
  simp only [stabilityLMI_eq_lifts]
  have hsmul1 : (ltiStateLift G)ᵀ * (P + ε • 1) * ltiStateLift G =
      (ltiStateLift G)ᵀ * P * ltiStateLift G + ε • ((ltiStateLift G)ᵀ * ltiStateLift G) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hsmul2 : Matrix.fromBlocks (P + ε • 1) 0 0
      (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
        (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ))) =
      Matrix.fromBlocks P 0 0
        (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ) (0 : Matrix (Fin nv) (Fin nd) ℝ)
          (0 : Matrix (Fin nd) (Fin nv) ℝ) (γSq • (1 : Matrix (Fin nd) (Fin nd) ℝ))) +
        ε • Matrix.fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 0 0 := by
    ext a b
    rcases a with i | i | i <;> rcases b with j | j | j <;> simp [Matrix.one_apply]
  have h1 : (1 : Matrix (Fin nx ⊕ Fin nv ⊕ Fin nd) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ) =
      Matrix.fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 0 0 +
      Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin nv ⊕ Fin nd) (Fin nv ⊕ Fin nd) ℝ) := by
    ext a b
    rcases a with i | i | i <;> rcases b with j | j | j <;> simp [Matrix.one_apply]
  rw [hsmul1, hsmul2]
  ext i j
  have h1ij := congrFun (congrFun h1 i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul] at h1ij ⊢
  rw [h1ij]
  ring

/-- If the feedback interconnection $F_U(G, \Phi)$ is well-posed, $M \in \mathcal{M}_c$,
$\gamma > 0$, $P \succeq 0$, and $LMI(P, M, \gamma^2) \prec 0$, then $F_U(G, \Phi)$ is internally
stable, has finite induced-$\ell_2$ gain, and satisfies $\|F_U(G, \Phi)\|_{2 \to 2} < \gamma$. -/
theorem lti_relu_internallyStable_and_inducedL2Gain_lt {nx nv nd ne : ℕ}
    {G : LtiSystem nx nv nd ne} (hwp : IsWellPosedLti G)
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosSemidef)
    {M : Matrix (Fin nv ⊕ Fin nv) (Fin nv ⊕ Fin nv) ℝ} (hM : M ∈ completeQCSet nv)
    {γ : ℝ} (hγ : 0 < γ)
    (hLMI : (-stabilityLMI G P M (γ ^ 2)).PosDef) :
    IsInternallyStable G ∧ HasFiniteL2Gain G ∧ inducedL2Gain G < ENNReal.ofReal γ := by
  let E : Matrix (Fin nx ⊕ Fin nv ⊕ Fin nd) (Fin nx ⊕ Fin nv ⊕ Fin nd) ℝ :=
    (ltiStateLift G)ᵀ * ltiStateLift G +
      Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin nv ⊕ Fin nd) (Fin nv ⊕ Fin nd) ℝ)
  have hE_symm : E.IsSymm := by
    have h0 : ((ltiStateLift G)ᵀ * ltiStateLift G).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine h0.add ?_
    simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_one]
  obtain ⟨ε, hε_pos, _, hPert⟩ :=
    exists_eps_pos_perturbed_posSemidef hLMI hE_symm (sq_pos_of_pos hγ)
  rw [← stabilityLMI_perturbation_eq G P M (γ ^ 2) ε] at hPert
  let Pε : Matrix (Fin nx) (Fin nx) ℝ := P + ε • 1
  let V : (Fin nx → ℝ) → ℝ := fun y ↦ y ⬝ᵥ (Pε *ᵥ y)
  have hV_nonneg : ∀ y : Fin nx → ℝ, ε * (y ⬝ᵥ y) ≤ V y := fun y ↦ by
    have hPy : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by simpa using hP.dotProduct_mulVec_nonneg y
    have hVy : V y = y ⬝ᵥ (P *ᵥ y) + ε * (y ⬝ᵥ y) := by
      simp [V, Pε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    linarith
  have hQC : SatisfiesQC M (repeatedRelu nv) :=
    (relu_satisfiesQC_iff_mem_completeQCSet (mem_completeQCSet_iff.mp hM).1).mpr hM
  have hdiss : ∀ (d : ℕ → Fin nd → ℝ) (x : ℕ → Fin nx → ℝ) (v w : ℕ → Fin nv → ℝ)
      (e : ℕ → Fin ne → ℝ) (x₀ : Fin nx → ℝ),
      IsClosedLoopTrajectory G x₀ d x v w e →
      ∀ k : ℕ, V (x (k + 1)) - V (x k) + (e k ⬝ᵥ e k) ≤
        (γ ^ 2 - ε) * (d k ⬝ᵥ d k) - ε * (x k ⬝ᵥ x k) := by
    intro d x v w e x₀ htraj k
    rcases (isClosedLoopTrajectory_iff.mp htraj).2 k with ⟨hxk, hvk, hwk, hek⟩
    let z : Fin nx ⊕ Fin nv ⊕ Fin nd → ℝ := Sum.elim (x k) (Sum.elim (w k) (d k))
    have hpsd := hPert.dotProduct_mulVec_nonneg z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec] at hpsd
    have hdot := dotProduct_stabilityLMI_mulVec G Pε M (γ ^ 2) (x k) (w k) (d k)
    dsimp only at hdot
    rw [← hxk, ← hvk, ← hek] at hdot
    have hz_norm : ε * (z ⬝ᵥ z) =
        ε * (x k ⬝ᵥ x k) + ε * (w k ⬝ᵥ w k) + ε * (d k ⬝ᵥ d k) := by
      simp only [z, sumElim_dotProduct_sumElim]
      ring
    have hM_nonneg : 0 ≤ Sum.elim (v k) (w k) ⬝ᵥ (M *ᵥ Sum.elim (v k) (w k)) := by
      rw [hwk]
      exact hQC (v k)
    have hw_nonneg : 0 ≤ ε * (w k ⬝ᵥ w k) :=
      mul_nonneg hε_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hdot' : z ⬝ᵥ (stabilityLMI G (P + ε • 1) M (γ ^ 2) *ᵥ z) =
        V (x (k + 1)) - V (x k) - γ ^ 2 * (d k ⬝ᵥ d k) + (e k ⬝ᵥ e k) +
          Sum.elim (v k) (w k) ⬝ᵥ (M *ᵥ Sum.elim (v k) (w k)) := hdot
    have hd_sub : (γ ^ 2 - ε) * (d k ⬝ᵥ d k) = γ ^ 2 * (d k ⬝ᵥ d k) - ε * (d k ⬝ᵥ d k) :=
      sub_mul _ _ _
    linarith
  refine ⟨?_, ?_⟩
  · refine isInternallyStable_iff.mpr ⟨?_, ?_⟩
    · intro η hη
      let CV : ℝ := (∑ i : Fin nx, ∑ j : Fin nx, |Pε i j|) + 1
      have hCV_pos : 0 < CV := by
        have h0 : 0 ≤ ∑ i : Fin nx, ∑ j : Fin nx, |Pε i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      have hV_upper : ∀ y : Fin nx → ℝ, V y ≤ CV * (y ⬝ᵥ y) := fun y ↦ by
        have hle := quadForm_le_entrySum_mul_dotProduct Pε y
        have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        change y ⬝ᵥ (Pε *ᵥ y) ≤ CV * (y ⬝ᵥ y)
        nlinarith
      refine ⟨Real.sqrt (ε / CV) * η, mul_pos (Real.sqrt_pos.mpr (div_pos hε_pos hCV_pos)) hη,
        ?_⟩
      intro x₀ x v w e htraj hx₀ k
      have hV_dec : ∀ m : ℕ, V (x m) ≤ V x₀ := by
        intro m
        induction m with
        | zero => rw [(isClosedLoopTrajectory_iff.mp htraj).1]
        | succ m ih =>
          have hk := hdiss 0 x v w e x₀ htraj m
          have hee : 0 ≤ e m ⬝ᵥ e m := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          have hxx : 0 ≤ ε * (x m ⬝ᵥ x m) :=
            mul_nonneg hε_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          have hdd : (0 : ℕ → Fin nd → ℝ) m ⬝ᵥ (0 : ℕ → Fin nd → ℝ) m = 0 := by simp
          rw [hdd, mul_zero, zero_sub] at hk
          linarith
      have hV_k : ε * ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ ^ 2 ≤ V (x k) := by
        rw [← dotProduct_self_eq_norm_sq]
        exact hV_nonneg (x k)
      have hV_0 : V x₀ ≤ CV * ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm x₀‖ ^ 2 := by
        rw [← dotProduct_self_eq_norm_sq]
        exact hV_upper x₀
      have hx₀_sq : ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm x₀‖ ^ 2 <
          (Real.sqrt (ε / CV) * η) ^ 2 := by
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin nx) ℝ).symm x₀)]
      have hsq_eq : (Real.sqrt (ε / CV) * η) ^ 2 = (ε / CV) * η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos hε_pos hCV_pos).le]
      rw [hsq_eq] at hx₀_sq
      have hk_sq : ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ ^ 2 < η ^ 2 := by
        have h1 : ε * ‖(EuclideanSpace.equiv (Fin nx) ℝ).symm (x k)‖ ^ 2 <
            CV * ((ε / CV) * η ^ 2) := by
          nlinarith [hV_dec k]
        have h2 : CV * ((ε / CV) * η ^ 2) = ε * η ^ 2 := by field_simp [hCV_pos.ne']
        nlinarith
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin nx) ℝ).symm (x k))]
    · intro x₀ x v w e htraj
      have hsum_bound : ∀ T : ℕ, ∑ k ∈ Finset.range T, (x k ⬝ᵥ x k) ≤ V x₀ / ε := by
        intro T
        have hstep : ∀ k : ℕ, ε * (x k ⬝ᵥ x k) ≤ V (x k) - V (x (k + 1)) := by
          intro k
          have hk := hdiss 0 x v w e x₀ htraj k
          have hee : 0 ≤ e k ⬝ᵥ e k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          have hdd : (0 : ℕ → Fin nd → ℝ) k ⬝ᵥ (0 : ℕ → Fin nd → ℝ) k = 0 := by simp
          rw [hdd, mul_zero, zero_sub] at hk
          linarith
        have htele : ε * ∑ k ∈ Finset.range T, (x k ⬝ᵥ x k) ≤ V (x 0) - V (x T) := by
          rw [Finset.mul_sum]
          calc ∑ k ∈ Finset.range T, ε * (x k ⬝ᵥ x k)
              ≤ ∑ k ∈ Finset.range T, (V (x k) - V (x (k + 1))) :=
                Finset.sum_le_sum fun k _ ↦ hstep k
            _ = V (x 0) - V (x T) := by
                induction T with
                | zero => simp
                | succ T ih =>
                  rw [Finset.sum_range_succ]
                  linarith
        have hVxT : 0 ≤ V (x T) := by
          have h1 := hV_nonneg (x T)
          have h2 : 0 ≤ x T ⬝ᵥ x T := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          nlinarith
        rw [(isClosedLoopTrajectory_iff.mp htraj).1] at htele
        exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hsamm : Summable (fun k : ℕ ↦ x k ⬝ᵥ x k) :=
        summable_of_sum_range_le (fun k ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          hsum_bound
      have htend0 : Filter.Tendsto (fun k : ℕ ↦ x k ⬝ᵥ x k) Filter.atTop (nhds 0) :=
        hsamm.tendsto_atTop_zero
      rw [tendsto_pi_nhds]
      intro i
      have hsq_tend : Filter.Tendsto (fun k : ℕ ↦ (x k i) ^ 2) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
          (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
        rw [sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x k j)) (Finset.mem_univ i)
      have habs_tend : Filter.Tendsto (fun k : ℕ ↦ |x k i|) Filter.atTop (nhds 0) := by
        have hsqrt := hsq_tend.sqrt
        simpa [Real.sqrt_sq_eq_abs] using hsqrt
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [sub_zero] using habs_tend)
  · let γ₁ : ℝ := Real.sqrt (γ ^ 2 - ε)
    have hγ₁_nonneg : 0 ≤ γ₁ := Real.sqrt_nonneg _
    have hγ₁_lt : γ₁ < γ := (Real.sqrt_lt' hγ).mpr (by linarith)
    have hγ₁_sq : γ₁ ^ 2 = γ ^ 2 - ε := Real.sq_sqrt (by linarith)
    have hmem : HasL2GainBound G γ₁ := by
      refine ⟨hγ₁_nonneg, fun d ↦ ?_⟩
      obtain ⟨⟨x, v, w, eFun⟩, htraj, _⟩ :=
        existsUnique_closedLoopTrajectory hwp 0 (fun k ↦ (d k).ofLp)
      dsimp only at htraj
      let eSeq : ℕ → EuclideanSpace ℝ (Fin ne) := fun k ↦
        (EuclideanSpace.equiv (Fin ne) ℝ).symm (eFun k)
      have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
      have hp_pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hrange_bound : ∀ T : ℕ, ∑ k ∈ Finset.range T, ‖eSeq k‖ ^ (2 : ENNReal).toReal ≤
          (γ₁ * ‖d‖) ^ (2 : ENNReal).toReal := by
        intro T
        rw [hp2]
        simp_rw [Real.rpow_two]
        have hstep : ∀ k : ℕ, ‖eSeq k‖ ^ 2 ≤
            (γ ^ 2 - ε) * ‖d k‖ ^ 2 + (V (x k) - V (x (k + 1))) := by
          intro k
          have hk := hdiss (fun j ↦ (d j).ofLp) x v w eFun 0 htraj k
          have hee : ‖eSeq k‖ ^ 2 = eFun k ⬝ᵥ eFun k := by
            rw [← dotProduct_self_eq_norm_sq]
          have hdd : ‖d k‖ ^ 2 = (d k).ofLp ⬝ᵥ (d k).ofLp := by
            rw [EuclideanSpace.real_norm_sq_eq]
            simp [dotProduct, sq]
          have hxx : 0 ≤ x k ⬝ᵥ x k := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          rw [hee, hdd]
          nlinarith
        have hsum_le : ∑ k ∈ Finset.range T, ‖eSeq k‖ ^ 2 ≤
            (γ ^ 2 - ε) * ∑ k ∈ Finset.range T, ‖d k‖ ^ 2 + (V (x 0) - V (x T)) := by
          calc ∑ k ∈ Finset.range T, ‖eSeq k‖ ^ 2
              ≤ ∑ k ∈ Finset.range T,
                  ((γ ^ 2 - ε) * ‖d k‖ ^ 2 + (V (x k) - V (x (k + 1)))) :=
                Finset.sum_le_sum fun k _ ↦ hstep k
            _ = (∑ k ∈ Finset.range T, (γ ^ 2 - ε) * ‖d k‖ ^ 2) +
                  ∑ k ∈ Finset.range T, (V (x k) - V (x (k + 1))) := Finset.sum_add_distrib
            _ = (γ ^ 2 - ε) * ∑ k ∈ Finset.range T, ‖d k‖ ^ 2 + (V (x 0) - V (x T)) := by
                congr 1
                · rw [← Finset.mul_sum]
                · induction T with
                  | zero => simp
                  | succ T ih =>
                    rw [Finset.sum_range_succ]
                    linarith
        have hVx0 : V (x 0) = 0 := by
          rw [(isClosedLoopTrajectory_iff.mp htraj).1]
          simp [V]
        have hVxT : 0 ≤ V (x T) := by
          have h1 := hV_nonneg (x T)
          have h2 : 0 ≤ x T ⬝ᵥ x T := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          nlinarith
        have hd_le : ∑ k ∈ Finset.range T, ‖d k‖ ^ 2 ≤ ‖d‖ ^ 2 := by
          have hs := lp.sum_rpow_le_norm_rpow hp_pos d (Finset.range T)
          rw [hp2] at hs
          simpa [Real.rpow_two] using hs
        rw [hVx0, zero_sub] at hsum_le
        calc ∑ k ∈ Finset.range T, ‖eSeq k‖ ^ 2
            ≤ (γ ^ 2 - ε) * ∑ k ∈ Finset.range T, ‖d k‖ ^ 2 := by linarith
          _ ≤ (γ ^ 2 - ε) * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_left hd_le (by linarith)
          _ = (γ₁ * ‖d‖) ^ 2 := by rw [mul_pow, hγ₁_sq]
      have hs_bound : ∀ s : Finset ℕ, ∑ k ∈ s, ‖eSeq k‖ ^ (2 : ENNReal).toReal ≤
          (γ₁ * ‖d‖) ^ (2 : ENNReal).toReal := fun s ↦ by
        let T : ℕ := s.sup id + 1
        have hs_sub : s ⊆ Finset.range T := fun k hk ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub
          (fun _ _ _ ↦ by positivity)).trans (hrange_bound T)
      have he_mem : Memℓp eSeq 2 := memℓp_gen' hs_bound
      let e : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin ne)) 2 := ⟨eSeq, he_mem⟩
      refine ⟨e, x, v, w, ?_, ?_⟩
      · simpa [e, eSeq] using htraj
      · exact lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hγ₁_nonneg (norm_nonneg d)) hs_bound
    exact ⟨⟨γ₁, hmem⟩, (inducedL2Gain_lt_ofReal_iff hγ).mpr ⟨γ₁, hmem, hγ₁_lt⟩⟩

/-! ### Copositivity Relaxations -/

/-- Copositivity-relaxed QC set $\hat{\mathcal{M}}_2$ obtained by replacing $Q_2 \in COP^{2n}$
with `IsCopositiveRelaxed Q₂`. -/
def relaxedQcSet2 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
    IsCopositiveRelaxed Q₂ ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n }

/-- Definitional equation for `relaxedQcSet2`. -/
theorem relaxedQcSet2_def (n : ℕ) :
    relaxedQcSet2 n = { M | ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsCopositiveRelaxed Q₂ ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n } := by
  rfl

@[simp, grind =]
theorem mem_relaxedQcSet2_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ relaxedQcSet2 n ↔ ∃ Q₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsCopositiveRelaxed Q₂ ∧ M = (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n :=
  Iff.rfl

/-- Copositivity-relaxed complete QC set $\hat{\mathcal{M}}_c$ replacing copositivity of each
$M_D$ by `IsCopositiveRelaxed`. -/
def relaxedCompleteQCSet (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
    IsSignDiag D → IsCopositiveRelaxed (completeQCBlock M D) }

/-- Definitional equation for `relaxedCompleteQCSet`. -/
theorem relaxedCompleteQCSet_def (n : ℕ) :
    relaxedCompleteQCSet n = { M | M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → IsCopositiveRelaxed (completeQCBlock M D) } := by
  rfl

@[simp, grind =]
theorem mem_relaxedCompleteQCSet_iff {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ relaxedCompleteQCSet n ↔ M.IsSymm ∧ ∀ D : Matrix (Fin n) (Fin n) ℝ,
      IsSignDiag D → IsCopositiveRelaxed (completeQCBlock M D) :=
  Iff.rfl

/-- $\hat{\mathcal{M}}_2 \subseteq \mathcal{M}_2$. -/
theorem relaxedQcSet2_subset_qcSet2 (n : ℕ) : relaxedQcSet2 n ⊆ qcSet2 n := by
  rintro M hM
  rcases mem_relaxedQcSet2_iff.mp hM with ⟨Q₂, hQ₂, rfl⟩
  exact mem_qcSet2_iff.mpr ⟨Q₂, hQ₂.isSymm, hQ₂.isCopositive, rfl⟩

/-- $\hat{\mathcal{M}}_c \subseteq \mathcal{M}_c$. -/
theorem relaxedCompleteQCSet_subset_completeQCSet (n : ℕ) :
    relaxedCompleteQCSet n ⊆ completeQCSet n := by
  rintro M hM
  rcases mem_relaxedCompleteQCSet_iff.mp hM with ⟨hSymm, hRel⟩
  exact mem_completeQCSet_iff.mpr ⟨hSymm, fun D hD ↦ (hRel D hD).isCopositive⟩

/-- Every diagonal complementarity QC matrix in $\mathcal{M}_1$ belongs to the
copositivity-relaxed complete QC family $\hat{\mathcal{M}}_c$. -/
theorem qcSet1_subset_relaxedCompleteQCSet (n : ℕ) : qcSet1 n ⊆ relaxedCompleteQCSet n := by
  intro M₁ hM₁
  refine mem_relaxedCompleteQCSet_iff.mpr ⟨isSymm_of_mem_qcSet1 hM₁, fun D hD ↦ ?_⟩
  rw [completeQCBlock_mem_qcSet1_eq_zero hM₁ hD]
  exact isCopositiveRelaxed_of_nonneg_entries Matrix.isSymm_zero fun _ _ ↦ le_rfl

/-- Every copositivity-relaxed lifted QC matrix in $\hat{\mathcal{M}}_2$ belongs to
$\hat{\mathcal{M}}_c$. -/
theorem relaxedQcSet2_subset_relaxedCompleteQCSet (n : ℕ) :
    relaxedQcSet2 n ⊆ relaxedCompleteQCSet n := by
  intro M₂ hM₂
  refine mem_relaxedCompleteQCSet_iff.mpr
    ⟨isSymm_of_mem_qcSet2 (relaxedQcSet2_subset_qcSet2 n hM₂), fun D hD ↦ ?_⟩
  rcases mem_relaxedQcSet2_iff.mp hM₂ with ⟨Q₂, ⟨N, hN_symm, hN_nonneg, hPSD⟩, hEq⟩
  rw [completeQCBlock_mem_qcSet2_eq hEq D]
  let L : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
    Matrix.fromRows ((1 / 2 : ℝ) • (1 - D)) ((1 / 2 : ℝ) • (1 + D))
  have hL_nonneg : ∀ a : Fin n ⊕ Fin n, ∀ b : Fin n, 0 ≤ L a b := by
    rcases isSignDiag_iff.mp hD with ⟨s, hs, rfl⟩
    intro a b
    rcases a with i | i <;>
      simp only [L, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    · by_cases hij : i = b
      · subst hij; rcases hs i with h1 | h1 <;> simp [h1]
      · simp [hij]
    · by_cases hij : i = b
      · subst hij; rcases hs i with h1 | h1 <;> simp [h1]
      · simp [hij]
  refine ⟨Lᵀ * N * L, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hN_symm, Matrix.mul_assoc]
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (Finset.sum_nonneg fun l _ ↦ ?_) (hL_nonneg k j)
    exact mul_nonneg (hL_nonneg l i) (hN_nonneg l k)
  · have hsub : Lᵀ * Q₂ * L - Lᵀ * N * L = Lᴴ * (Q₂ - N) * L := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact hPSD.conjTranspose_mul_mul_same L

/-- Every Zames–Falb doubly hyperdominant QC matrix in $\mathcal{M}_3$ belongs to
$\hat{\mathcal{M}}_c$. -/
theorem qcSet3_subset_relaxedCompleteQCSet (n : ℕ) : qcSet3 n ⊆ relaxedCompleteQCSet n := by
  intro M₃ hM₃
  refine mem_relaxedCompleteQCSet_iff.mpr ⟨isSymm_of_mem_qcSet3 hM₃, fun D hD ↦ ?_⟩
  exact isCopositiveRelaxed_of_nonneg_entries
    (isSymm_completeQCBlock (isSymm_of_mem_qcSet3 hM₃) D)
    (completeQCBlock_mem_qcSet3_nonneg hM₃ hD)

/-! ### Section 5.4: Combined QC Families and Theorem 7 -/

/-- Sum QC family $\mathcal{M}_{12} := \mathcal{M}_1 + \mathcal{M}_2$. -/
def qcSet12 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, M = M₁ + M₂ }

/-- Definitional equation for `qcSet12`. -/
theorem qcSet12_def (n : ℕ) :
    qcSet12 n = { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, M = M₁ + M₂ } := by
  rfl

@[simp, grind =]
theorem mem_qcSet12_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ qcSet12 n ↔ ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, M = M₁ + M₂ :=
  Iff.rfl

/-- Sum QC family $\mathcal{M}_{123} := \mathcal{M}_1 + \mathcal{M}_2 + \mathcal{M}_3$. -/
def qcSet123 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ }

/-- Definitional equation for `qcSet123`. -/
theorem qcSet123_def (n : ℕ) :
    qcSet123 n =
      { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ } := by
  rfl

@[simp, grind =]
theorem mem_qcSet123_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ qcSet123 n ↔
      ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ qcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ :=
  Iff.rfl

/-- Copositivity-relaxed sum QC family $\hat{\mathcal{M}}_{12} := \mathcal{M}_1 +
\hat{\mathcal{M}}_2$. -/
def relaxedQcSet12 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, M = M₁ + M₂ }

/-- Definitional equation for `relaxedQcSet12`. -/
theorem relaxedQcSet12_def (n : ℕ) :
    relaxedQcSet12 n = { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, M = M₁ + M₂ } := by
  rfl

@[simp, grind =]
theorem mem_relaxedQcSet12_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ relaxedQcSet12 n ↔ ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, M = M₁ + M₂ :=
  Iff.rfl

/-- Copositivity-relaxed sum QC family $\hat{\mathcal{M}}_{123} := \mathcal{M}_1 +
\hat{\mathcal{M}}_2 + \mathcal{M}_3$. -/
def relaxedQcSet123 (n : ℕ) : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :=
  { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ }

/-- Definitional equation for `relaxedQcSet123`. -/
theorem relaxedQcSet123_def (n : ℕ) :
    relaxedQcSet123 n =
      { M | ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ } := by
  rfl

@[simp, grind =]
theorem mem_relaxedQcSet123_iff {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    M ∈ relaxedQcSet123 n ↔
      ∃ M₁ ∈ qcSet1 n, ∃ M₂ ∈ relaxedQcSet2 n, ∃ M₃ ∈ qcSet3 n, M = M₁ + M₂ + M₃ :=
  Iff.rfl

private lemma zero_mem_qcSet3 (n : ℕ) : (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ qcSet3 n :=
  mem_qcSet3_iff.mpr ⟨0, isDoublyHyperdominant_zero n, by simp⟩

private lemma dh_decomp_identity {n : ℕ} (Q₁ Q₃ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromBlocks 0 (Q₁ + Matrix.diagonal (Matrix.diag Q₃))
        (Q₁ + Matrix.diagonal (Matrix.diag Q₃))
        (-(2 : ℝ) • (Q₁ + Matrix.diagonal (Matrix.diag Q₃))) +
      (qcLiftMatrix n)ᵀ *
        Matrix.fromBlocks 0 (Matrix.diagonal (Matrix.diag Q₃) - Q₃)ᵀ
          (Matrix.diagonal (Matrix.diag Q₃) - Q₃) 0 *
        qcLiftMatrix n =
    Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) + Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Matrix.diag Q₃)
  let P : Matrix (Fin n) (Fin n) ℝ := D - Q₃
  change Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)) +
      (qcLiftMatrix n)ᵀ * Matrix.fromBlocks 0 Pᵀ P 0 * qcLiftMatrix n = _
  have hD : Dᵀ = D := (Matrix.isDiag_diagonal _).isSymm
  have hE2 : (qcLiftMatrix n)ᵀ * Matrix.fromBlocks 0 Pᵀ P 0 * qcLiftMatrix n =
      Matrix.fromBlocks 0 (-Pᵀ) (-P) (Pᵀ + P) := by
    rw [qcLiftMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
      Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [add_comm]
  rw [hE2, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp
  · have hD_ij : D j i = D i j := congrFun (congrFun hD i) j
    simp only [P, Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.sub_apply]
    rw [hD_ij]
    ring
  · simp [P]
  · have hD_ij : D j i = D i j := congrFun (congrFun hD i) j
    simp only [P, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hD_ij]
    ring

/-- Adding Zames–Falb multipliers $\mathcal{M}_3$ to $\mathcal{M}_1 + \mathcal{M}_2$ does not
enlarge the QC family: $\mathcal{M}_{12} = \mathcal{M}_{123}$. -/
theorem qcSet12_eq_qcSet123 (n : ℕ) : qcSet12 n = qcSet123 n := by
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rcases mem_qcSet12_iff.mp hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
    exact mem_qcSet123_iff.mpr ⟨M₁, hM₁, M₂, hM₂, 0, zero_mem_qcSet3 n, by simp⟩
  · rcases mem_qcSet123_iff.mp hM with ⟨M₁, hM₁, M₂, hM₂, M₃, hM₃, rfl⟩
    rcases mem_qcSet1_iff.mp hM₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases mem_qcSet2_iff.mp hM₂ with ⟨Q₂, hQ₂_symm, hQ₂_cop, rfl⟩
    rcases mem_qcSet3_iff.mp hM₃ with ⟨Q₃, hQ₃_dh, rfl⟩
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Matrix.diag Q₃)
    let P : Matrix (Fin n) (Fin n) ℝ := D - Q₃
    have hP_nonneg : ∀ i j : Fin n, 0 ≤ P i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [P, D]
      · simp [P, D, hij, hQ₃_dh.offDiag_nonpos hij]
    let QP : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 Pᵀ P 0
    have hQP_symm : QP.IsSymm := by
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.transpose_transpose]
    have hQP_nonneg : ∀ a b : Fin n ⊕ Fin n, 0 ≤ QP a b := by
      intro a b
      rcases a with i | i <;> rcases b with j | j <;> simp [QP, hP_nonneg]
    have hQP_cop : QP.IsCopositive := by
      intro x hx
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQP_nonneg i j) (hx j))
    refine mem_qcSet12_iff.mpr ⟨Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)),
      mem_qcSet1_iff.mpr ⟨Q₁ + D, hQ₁.add (Matrix.isDiag_diagonal _), rfl⟩,
      (qcLiftMatrix n)ᵀ * (Q₂ + QP) * qcLiftMatrix n,
      mem_qcSet2_iff.mpr ⟨Q₂ + QP, hQ₂_symm.add hQP_symm, fun x hx ↦ by
        rw [Matrix.add_mulVec, dotProduct_add]
        exact add_nonneg (hQ₂_cop x hx) (hQP_cop x hx), rfl⟩, ?_⟩
    have hadd : (qcLiftMatrix n)ᵀ * (Q₂ + QP) * qcLiftMatrix n =
        (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n + (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd]
    calc
      Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) +
          (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n +
          Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))
          = Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) +
              Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) +
              (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n := by abel
      _ = Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)) +
            (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n +
            (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n := by
          rw [← dh_decomp_identity Q₁ Q₃]
      _ = Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)) +
            ((qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n +
              (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n) := by abel

/-- The sum-cone equality $\hat{\mathcal{M}}_{12} = \hat{\mathcal{M}}_{123}$ also holds under the
semidefinite copositivity relaxation. -/
theorem relaxedQcSet12_eq_relaxedQcSet123 (n : ℕ) : relaxedQcSet12 n = relaxedQcSet123 n := by
  ext M
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · rcases mem_relaxedQcSet12_iff.mp hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩
    exact mem_relaxedQcSet123_iff.mpr ⟨M₁, hM₁, M₂, hM₂, 0, zero_mem_qcSet3 n, by simp⟩
  · rcases mem_relaxedQcSet123_iff.mp hM with ⟨M₁, hM₁, M₂, hM₂, M₃, hM₃, rfl⟩
    rcases mem_qcSet1_iff.mp hM₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases mem_relaxedQcSet2_iff.mp hM₂ with ⟨Q₂, ⟨N₂, hN₂_symm, hN₂_nonneg, hPSD⟩, rfl⟩
    rcases mem_qcSet3_iff.mp hM₃ with ⟨Q₃, hQ₃_dh, rfl⟩
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (Matrix.diag Q₃)
    let P : Matrix (Fin n) (Fin n) ℝ := D - Q₃
    have hP_nonneg : ∀ i j : Fin n, 0 ≤ P i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [P, D]
      · simp [P, D, hij, hQ₃_dh.offDiag_nonpos hij]
    let QP : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 Pᵀ P 0
    have hQP_symm : QP.IsSymm := by
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.transpose_transpose]
    have hQP_nonneg : ∀ a b : Fin n ⊕ Fin n, 0 ≤ QP a b := by
      intro a b
      rcases a with i | i <;> rcases b with j | j <;> simp [QP, hP_nonneg]
    have hQ₂'_rel : IsCopositiveRelaxed (Q₂ + QP) := by
      refine ⟨N₂ + QP, hN₂_symm.add hQP_symm,
        fun a b ↦ add_nonneg (hN₂_nonneg a b) (hQP_nonneg a b), ?_⟩
      simpa [add_sub_add_right_eq_sub] using hPSD
    refine mem_relaxedQcSet12_iff.mpr ⟨
      Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)),
      mem_qcSet1_iff.mpr ⟨Q₁ + D, hQ₁.add (Matrix.isDiag_diagonal _), rfl⟩,
      (qcLiftMatrix n)ᵀ * (Q₂ + QP) * qcLiftMatrix n,
      mem_relaxedQcSet2_iff.mpr ⟨Q₂ + QP, hQ₂'_rel, rfl⟩, ?_⟩
    have hadd : (qcLiftMatrix n)ᵀ * (Q₂ + QP) * qcLiftMatrix n =
        (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n + (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd]
    calc
      Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) +
          (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n +
          Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))
          = Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁) +
              Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ)) +
              (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n := by abel
      _ = Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)) +
            (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n +
            (qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n := by
          rw [← dh_decomp_identity Q₁ Q₃]
      _ = Matrix.fromBlocks 0 (Q₁ + D) (Q₁ + D) (-(2 : ℝ) • (Q₁ + D)) +
            ((qcLiftMatrix n)ᵀ * Q₂ * qcLiftMatrix n +
              (qcLiftMatrix n)ᵀ * QP * qcLiftMatrix n) := by abel

/-! ### Concrete Intended-Domain Witnesses -/

/-- Concrete nontrivial intended-domain witness for the LTI dissipation LMI: an implicit
($D_{11} \ne 0$) well-posed 2-state, 2-ReLU LTI interconnection $G$, $M \in \mathcal{M}_c \setminus
\mathcal{M}_1$, $\gamma = 2 > 0$, $P \succ 0$, and $LMI(P, M, \gamma^2) \prec 0$. -/
theorem exists_wellPosed_ltiSystem_and_strictLMI_witness :
    ∃ (G : LtiSystem 2 2 1 1) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (γ : ℝ),
      G.D₁₁ ≠ 0 ∧ IsWellPosedLti G ∧ M ∈ completeQCSet 2 ∧ M ∉ qcSet1 2 ∧
      0 < γ ∧ P.PosDef ∧ (-stabilityLMI G P M (γ ^ 2)).PosDef ∧
      IsInternallyStable G ∧ HasFiniteL2Gain G ∧ inducedL2Gain G < ENNReal.ofReal γ := by
  let G : LtiSystem 2 2 1 1 :=
    { A := ![![1 / 4, 1 / 8], ![0, 1 / 4]]
      B₁ := ![![1 / 8, 0], ![0, 1 / 8]]
      B₂ := ![![1 / 8], ![1 / 8]]
      C₁ := ![![1 / 8, 0], ![0, 1 / 8]]
      D₁₁ := ![![0, 0], ![1 / 8, 0]]
      D₁₂ := ![![1 / 8], ![0]]
      C₂ := ![![1 / 8, 1 / 8]]
      D₂₁ := ![![1 / 8, 1 / 8]]
      D₂₂ := ![![1 / 8]] }
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q₃ : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 4, -1 / 8], ![-1 / 8, 1 / 4]]
  let M₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 Q₁ Q₁ (-(2 : ℝ) • Q₁)
  let M₃ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := M₁ + M₃
  have hD₁₁ : G.D₁₁ ≠ 0 := by
    intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [G] at h10
  have hwp : IsWellPosedLti G := by
    intro x d
    let c₀ : ℝ := (G.C₁ *ᵥ x + G.D₁₂ *ᵥ d) 0
    let c₁ : ℝ := (G.C₁ *ᵥ x + G.D₁₂ *ᵥ d) 1
    let v₀ : Fin 2 → ℝ := ![c₀, c₁ + (1 / 8 : ℝ) * Real.relu c₀]
    refine ⟨v₀, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [v₀, c₀, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [v₀, c₀, c₁, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, repeatedRelu_apply]
    · intro v hv
      have h0 : v 0 = c₀ := by
        have hv0 := congrFun hv 0
        simpa [c₀, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
      have h1 : v 1 = c₁ + (1 / 8 : ℝ) * Real.relu c₀ := by
        have hv1 := congrFun hv 1
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, repeatedRelu_apply,
          G] at hv1 ⊢
        rw [h0] at hv1
        simpa [c₁, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv1
      ext i
      fin_cases i <;> [exact h0; exact h1]
  have hM₁_qc : M₁ ∈ qcSet1 2 := mem_qcSet1_iff.mpr ⟨Q₁, Matrix.isDiag_one, rfl⟩
  have hQ₃_dh : IsDoublyHyperdominant Q₃ := by
    refine isDoublyHyperdominant_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Q₃] at hij ⊢ <;> norm_num
    · fin_cases i <;> simp [Q₃, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [Q₃, Fin.sum_univ_two] <;> norm_num
  have hM₃_qc : M₃ ∈ qcSet3 2 := mem_qcSet3_iff.mpr ⟨Q₃, hQ₃_dh, rfl⟩
  have hM_symm : M.IsSymm := (isSymm_of_mem_qcSet1 hM₁_qc).add (isSymm_of_mem_qcSet3 hM₃_qc)
  have hM_qc : M ∈ completeQCSet 2 := by
    refine (relu_satisfiesQC_iff_mem_completeQCSet hM_symm).mp fun v ↦ ?_
    have h1 := relu_satisfiesQC_of_mem_qcSet1 hM₁_qc v
    have h3 := relu_satisfiesQCSet_qcSet3 2 M₃ hM₃_qc v
    have hadd : Sum.elim v (repeatedRelu 2 v) ⬝ᵥ (M *ᵥ Sum.elim v (repeatedRelu 2 v)) =
        Sum.elim v (repeatedRelu 2 v) ⬝ᵥ (M₁ *ᵥ Sum.elim v (repeatedRelu 2 v)) +
          Sum.elim v (repeatedRelu 2 v) ⬝ᵥ (M₃ *ᵥ Sum.elim v (repeatedRelu 2 v)) := by
      simp [M, Matrix.add_mulVec, dotProduct_add]
    rw [hadd]
    exact add_nonneg h1 h3
  have hM_not_qc1 : M ∉ qcSet1 2 := by
    intro h
    rcases mem_qcSet1_iff.mp h with ⟨Q, hQ, hEq⟩
    have hentry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inr 1)
    have hQ01 : Q 0 1 = 0 := hQ (by decide)
    dsimp only [M, M₁, M₃, Q₁] at hentry
    rw [Matrix.add_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, hQ01] at hentry
    have h101 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
    rw [h101, zero_add] at hentry
    norm_num [Q₃] at hentry
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    simp only [P, star_trivial, Matrix.one_mulVec, dotProduct]
    have hx_ex : ∃ i : Fin 2, x i ≠ 0 := by
      by_contra! hall
      exact hx (funext hall)
    rcases hx_ex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hLMI_symm : (-stabilityLMI G P M ((2 : ℝ) ^ 2)).IsSymm :=
    (isSymm_stabilityLMI G hP.isHermitian.eq hM_symm _).neg
  have hLMI_pd : (-stabilityLMI G P M ((2 : ℝ) ^ 2)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hLMI_symm) fun z hz ↦ ?_
    let x : Fin 2 → ℝ := z ∘ Sum.inl
    let w : Fin 2 → ℝ := z ∘ Sum.inr ∘ Sum.inl
    let d : Fin 1 → ℝ := z ∘ Sum.inr ∘ Sum.inr
    have hz_eq : z = Sum.elim x (Sum.elim w d) := by
      ext q; rcases q with i | i | i <;> rfl
    have hz_nonzero : x 0 ^ 2 + x 1 ^ 2 + w 0 ^ 2 + w 1 ^ 2 + d 0 ^ 2 > 0 := by
      by_contra! hle
      refine hz (hz_eq.trans ?_)
      ext q
      rcases q with i | i | i <;> fin_cases i <;>
        (simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Fin.zero_eta, Fin.mk_one];
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (w 0),
            sq_nonneg (w 1), sq_nonneg (d 0)])
    have hq := dotProduct_stabilityLMI_mulVec G P M ((2 : ℝ) ^ 2) x w d
    dsimp only at hq
    rw [star_trivial, hz_eq, Matrix.neg_mulVec, dotProduct_neg, hq]
    set x' := G.A *ᵥ x + G.B₁ *ᵥ w + G.B₂ *ᵥ d
    set v := G.C₁ *ᵥ x + G.D₁₁ *ᵥ w + G.D₁₂ *ᵥ d
    set e := G.C₂ *ᵥ x + G.D₂₁ *ᵥ w + G.D₂₂ *ᵥ d
    have hx'0 : x' 0 = (1 / 4) * x 0 + (1 / 8) * x 1 + (1 / 8) * w 0 + (1 / 8) * d 0 := by
      simp [x', G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hx'1 : x' 1 = (1 / 4) * x 1 + (1 / 8) * w 1 + (1 / 8) * d 0 := by
      simp [x', G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv0 : v 0 = (1 / 8) * x 0 + (1 / 8) * d 0 := by
      simp [v, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : v 1 = (1 / 8) * x 1 + (1 / 8) * w 0 := by
      simp [v, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have he0 : e 0 =
        (1 / 8) * x 0 + (1 / 8) * x 1 + (1 / 8) * w 0 + (1 / 8) * w 1 + (1 / 8) * d 0 := by
      simp [e, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hx'_sq : x' ⬝ᵥ (P *ᵥ x') = x' 0 ^ 2 + x' 1 ^ 2 := by
      simp [P, dotProduct, Fin.sum_univ_two, sq]
    have hx_sq : x ⬝ᵥ (P *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp [P, dotProduct, Fin.sum_univ_two, sq]
    have hd_sq : d ⬝ᵥ d = d 0 ^ 2 := by
      simp [dotProduct, sq]
    have he_sq : e ⬝ᵥ e = e 0 ^ 2 := by
      simp [dotProduct, sq]
    have hQ₃_symm : Q₃ᵀ = Q₃ := by
      ext a b; rw [Matrix.transpose_apply]; fin_cases a <;> fin_cases b <;> simp [Q₃]
    have hM_quad : Sum.elim v w ⬝ᵥ (M *ᵥ Sum.elim v w) =
        (5 / 2) * (v 0 * w 0 + v 1 * w 1) - (1 / 4) * (v 0 * w 1 + v 1 * w 0) -
          (5 / 2) * (w 0 ^ 2 + w 1 ^ 2) + (1 / 2) * (w 0 * w 1) := by
      rw [show M = M₁ + M₃ from rfl, Matrix.add_mulVec, dotProduct_add]
      dsimp only [M₁, M₃]
      rw [hQ₃_symm, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
        sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add,
        Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp [Q₁, Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hx'_sq, hx_sq, hd_sq, he_sq, hM_quad, hx'0, hx'1, hv0, hv1, he0]
    have h_ident :
        -((1 / 4 * x 0 + 1 / 8 * x 1 + 1 / 8 * w 0 + 1 / 8 * d 0) ^ 2 +
            (1 / 4 * x 1 + 1 / 8 * w 1 + 1 / 8 * d 0) ^ 2 -
          (x 0 ^ 2 + x 1 ^ 2) - (2 : ℝ) ^ 2 * d 0 ^ 2 +
          (1 / 8 * x 0 + 1 / 8 * x 1 + 1 / 8 * w 0 + 1 / 8 * w 1 + 1 / 8 * d 0) ^ 2 +
          (5 / 2 * ((1 / 8 * x 0 + 1 / 8 * d 0) * w 0 + (1 / 8 * x 1 + 1 / 8 * w 0) * w 1) -
            1 / 4 * ((1 / 8 * x 0 + 1 / 8 * d 0) * w 1 + (1 / 8 * x 1 + 1 / 8 * w 0) * w 0) -
            5 / 2 * (w 0 ^ 2 + w 1 ^ 2) + 1 / 2 * (w 0 * w 1))) =
        (1 / 8) * (x 0 ^ 2 + x 1 ^ 2 + w 0 ^ 2 + w 1 ^ 2 + d 0 ^ 2) +
          ((1 / 2) * x 0 ^ 2 + (29 / 64) * x 1 ^ 2 + (99 / 64) * w 0 ^ 2 +
            (109 / 64) * w 1 ^ 2 + (225 / 64) * d 0 ^ 2 +
            (3 / 64) * (x 0 - x 1) ^ 2 + (13 / 64) * (x 0 - w 0) ^ 2 +
            (3 / 64) * (x 0 - d 0) ^ 2 + (1 / 64) * (x 1 - w 0) ^ 2 +
            (1 / 16) * (x 1 - d 0) ^ 2 + (13 / 64) * (x 1 - w 1) ^ 2 +
            (3 / 16) * (w 0 - d 0) ^ 2 + (27 / 64) * (w 0 - w 1) ^ 2 +
            (1 / 64) * (w 1 - d 0) ^ 2) := by ring
    rw [h_ident]
    have hpos_rest : 0 ≤ (1 / 2) * x 0 ^ 2 + (29 / 64) * x 1 ^ 2 + (99 / 64) * w 0 ^ 2 +
        (109 / 64) * w 1 ^ 2 + (225 / 64) * d 0 ^ 2 +
        (3 / 64) * (x 0 - x 1) ^ 2 + (13 / 64) * (x 0 - w 0) ^ 2 +
        (3 / 64) * (x 0 - d 0) ^ 2 + (1 / 64) * (x 1 - w 0) ^ 2 +
        (1 / 16) * (x 1 - d 0) ^ 2 + (13 / 64) * (x 1 - w 1) ^ 2 +
        (3 / 16) * (w 0 - d 0) ^ 2 + (27 / 64) * (w 0 - w 1) ^ 2 +
        (1 / 64) * (w 1 - d 0) ^ 2 := by positivity
    linarith
  have hmain := lti_relu_internallyStable_and_inducedL2Gain_lt hwp hP.posSemidef hM_qc
    (by norm_num : (0 : ℝ) < 2) hLMI_pd
  exact ⟨G, P, M, 2, hD₁₁, hwp, hM_qc, hM_not_qc1, by norm_num, hP, hLMI_pd, hmain.1,
    hmain.2.1, hmain.2.2⟩

/-- Sanity witness confirming `inducedL2Gain` evaluates to `⊤` (rather than `0`) on a well-posed
unstable plant with no finite induced-$\ell_2$ gain. -/
theorem exists_wellPosed_ltiSystem_infinite_inducedL2Gain :
    ∃ G : LtiSystem 1 1 1 1,
      IsWellPosedLti G ∧ ¬ HasFiniteL2Gain G ∧ inducedL2Gain G = ⊤ := by
  let G : LtiSystem 1 1 1 1 :=
    { A := ![![2]]
      B₁ := 0
      B₂ := ![![1]]
      C₁ := 0
      D₁₁ := 0
      D₁₂ := 0
      C₂ := ![![1]]
      D₂₁ := 0
      D₂₂ := 0 }
  have hwp : IsWellPosedLti G := by
    intro x d
    refine ⟨0, ?_, fun v hv ↦ ?_⟩
    · simp [G]
    · simpa [G] using hv
  have hno : ¬ HasFiniteL2Gain G := by
    rintro ⟨g, _, hg⟩
    let dSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
      if k = 0 then EuclideanSpace.single 0 1 else 0
    have hd_mem : Memℓp dSeq 2 := by
      refine memℓp_gen ?_
      have h0 : ∀ k : ℕ, k ∉ ({0} : Finset ℕ) → ‖dSeq k‖ ^ (2 : ENNReal).toReal = 0 := by
        intro k hk
        have hkne : k ≠ 0 := by simpa using hk
        simp [dSeq, hkne]
      exact summable_of_ne_finset_zero h0
    let d : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin 1)) 2 := ⟨dSeq, hd_mem⟩
    obtain ⟨e, x, v, w, htraj, _⟩ := hg d
    rcases isClosedLoopTrajectory_iff.mp htraj with ⟨hx0, hstep⟩
    have hx_pow : ∀ k : ℕ, x (k + 1) 0 = (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        rcases hstep 0 with ⟨hx1, _, _, _⟩
        have h := congrFun hx1 0
        have hx00 : x 0 0 = 0 := congrFun hx0 0
        have hd0 : (d 0).ofLp 0 = 1 := by simp [d, dSeq]
        simpa [G, Matrix.mulVec, dotProduct, hx00, hd0] using h
      | succ k ih =>
        rcases hstep (k + 1) with ⟨hxk, _, _, _⟩
        have h := congrFun hxk 0
        have hdk : (d (k + 1)).ofLp 0 = 0 := by simp [d, dSeq]
        simp only [G, Matrix.zero_mulVec, add_zero, Pi.add_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, ih, hdk, mul_zero] at h
        linarith [pow_succ' (2 : ℝ) k]
    have he_pow : ∀ k : ℕ, 1 ≤ ‖e (k + 1)‖ := by
      intro k
      rcases hstep (k + 1) with ⟨_, _, _, hek⟩
      have hek0 : (e (k + 1)).ofLp 0 = (2 : ℝ) ^ k := by
        have h := congrFun hek 0
        simpa [G, Matrix.mulVec, dotProduct, hx_pow k] using h
      have hle : |(e (k + 1)).ofLp 0| ≤ ‖e (k + 1)‖ := by
        simpa using (PiLp.norm_apply_le (e (k + 1)) 0)
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) ≤ (2 : ℝ) ^ k := hpow
        _ ≤ |(2 : ℝ) ^ k| := le_abs_self _
        _ = |(e (k + 1)).ofLp 0| := by rw [hek0]
        _ ≤ ‖e (k + 1)‖ := hle
    have hsum : Summable (fun k : ℕ ↦ ‖e k‖ ^ (2 : ENNReal).toReal) :=
      e.2.summable (by norm_num)
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖e (k + 1)‖ ^ (2 : ENNReal).toReal)
        Filter.atTop (nhds 0) :=
      hsum.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hp2 : (2 : ENNReal).toReal = 2 := by norm_num
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ‖e (k + 1)‖ ^ (2 : ENNReal).toReal := fun k ↦ by
      rw [hp2, Real.rpow_two]
      nlinarith [he_pow k]
    have hlim : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge1)
    linarith
  exact ⟨G, hwp, hno, inducedL2Gain_eq_top_iff.mpr hno⟩

end

end Papers.arxiv_2407_06888
