module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v1),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12226.SpatialDiscretization
public import Papers.arxiv_2401_12226.PicardScheme
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Non-Commutativity Counterexample for Diagonally Factored `𝕄₂` and `𝕄₃`

Genuine-carrier counterexamples on `GridState 4` (`h = 1 > 0`, `D = 0`, `t_fin = 1`) proving that
pulling powers of the constant-coefficient derivative operator `fourthOrderConstAdvectionOp 1 1 4`
to the left of pointwise diagonal velocity multiplication `diagMulOp` violates operator equality
(`fourthOrderAdvectionOp_noncomm_diagMulOp`) and degenerates the second- and third-order diagonally
factored Picard iterations (`factoredDiagIter2`, `factoredDiagIter3`) to `Ω(Δt)` global error.

## Main declarations

* `Papers.arxiv_2401_12226.diagVel`, `Papers.arxiv_2401_12226.diagMulOp`,
  `Papers.arxiv_2401_12226.fourthOrderAdvectionOp_diagVel`: diagonal velocity embedding and
  factorization `Q_h^{4th}(diagVel v) = D_h^{4th} ∘ diagMulOp v`.
* `Papers.arxiv_2401_12226.factoredDiagM2`, `Papers.arxiv_2401_12226.factoredDiagM3`,
  `Papers.arxiv_2401_12226.factoredDiagOp2`, `Papers.arxiv_2401_12226.factoredDiagOp3`,
  `Papers.arxiv_2401_12226.factoredDiagIter2`,
  `Papers.arxiv_2401_12226.factoredDiagIter3`: diagonally factored operator-left expressions
  and recursive iterates.
* `Papers.arxiv_2401_12226.fourthOrderAdvectionOp_noncomm_diagMulOp`,
  `Papers.arxiv_2401_12226.counterexample_factoredDiagOp2_center`,
  `Papers.arxiv_2401_12226.counterexample_factoredDiagOp3_center`,
  `Papers.arxiv_2401_12226.factoredDiagOp2_not_second_order`,
  `Papers.arxiv_2401_12226.factoredDiagOp3_not_third_order`: non-commutativity witness and
  `Ω(Δt)` order-reduction refutations.

## Source correspondence

* Section 2.3 (`arXiv:2401.12226v1`, lines 679–680 and 698–703): literal operator-left displays
  for `𝕄₂` in `\label{pro_2nd}` and `𝕄₃` in `\label{pro_3rd}`, contrasted with the ordered
  backward-Duhamel proof `\label{3rd_order_appr_sigma}` (lines 748–756).
-/

namespace Papers.arxiv_2401_12226

public section

section NonCommutativityCounterexample

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : (A * B) x = A (B x) := rfl

private lemma clm_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (A : E →L[ℝ] E) (x : E) : (r • A) x = r • A x := rfl

/-- Diagonal embedding of a scalar grid field `v : GridState N` as a two-component velocity
field `(u^x_p, u^y_p) = (v_p, v_p)`. -/
noncomputable def diagVel {N : ℕ} (v : GridState N) : GridVelocity N :=
  WithLp.toLp 2 fun q ↦ v.ofLp q.1
theorem diagVel_def (N : ℕ) :
    diagVel (N := N) = fun v ↦ WithLp.toLp 2 fun q ↦ v.ofLp q.1 := by rfl
@[simp] theorem diagVel_apply_ofLp {N : ℕ} (v : GridState N) (p : GridIdx N) (k : Fin 2) :
    (diagVel v).ofLp (p, k) = v.ofLp p := by rfl

/-- Bounded linear pointwise (Hadamard) multiplication operator `c ↦ v ⊙ c` on `GridState N`. -/
noncomputable def diagMulOp {N : ℕ} (v : GridState N) : GridState N →L[ℝ] GridState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ WithLp.toLp 2 fun p ↦ v.ofLp p * c.ofLp p
      map_add' := fun c₁ c₂ ↦ by ext p; exact mul_add (v.ofLp p) (c₁.ofLp p) (c₂.ofLp p)
      map_smul' := fun r c ↦ by
        ext p; change v.ofLp p * (r * c.ofLp p) = r * (v.ofLp p * c.ofLp p); ring }
theorem diagMulOp_def {N : ℕ} (v c : GridState N) :
    diagMulOp v c = WithLp.toLp 2 fun p ↦ v.ofLp p * c.ofLp p := by rfl
@[simp] theorem diagMulOp_apply_ofLp {N : ℕ} (v c : GridState N) (p : GridIdx N) :
    (diagMulOp v c).ofLp p = v.ofLp p * c.ofLp p := by rfl

@[simp] theorem diagMulOp_zero (N : ℕ) : diagMulOp (0 : GridState N) = 0 := by
  ext c p; simp

theorem diagMulOp_smul {N : ℕ} (r : ℝ) (v : GridState N) :
    diagMulOp (r • v) = r • diagMulOp v := by
  ext c p; change (r * v.ofLp p) * c.ofLp p = r * (v.ofLp p * c.ofLp p); ring

private lemma gridVelExtendZeroX_diagVel_mul {N : ℕ} (v c : GridState N) (q : ℤ × ℤ) :
    gridVelExtendZeroX (diagVel v) q * gridExtendZero c q =
      gridExtendZero (diagMulOp v c) q := by
  rw [gridVelExtendZeroX_def, gridExtendZero_def]
  dsimp only; split_ifs <;> [rfl; ring]

private lemma gridVelExtendZeroY_diagVel_mul {N : ℕ} (v c : GridState N) (q : ℤ × ℤ) :
    gridVelExtendZeroY (diagVel v) q * gridExtendZero c q =
      gridExtendZero (diagMulOp v c) q := by
  rw [gridVelExtendZeroY_def, gridExtendZero_def]
  dsimp only; split_ifs <;> [rfl; ring]

/-- Exact factorization of `fourthOrderAdvectionOp h N (diagVel v)` into the constant-velocity
fourth-order advection operator composed with pointwise multiplication `diagMulOp v`. -/
theorem fourthOrderAdvectionOp_diagVel (h : ℝ) (N : ℕ) (v : GridState N) :
    fourthOrderAdvectionOp h N (diagVel v) =
      (fourthOrderConstAdvectionOp 1 h N).comp (diagMulOp v) := by
  ext c p
  simp only [ContinuousLinearMap.comp_apply, fourthOrderAdvectionOp_apply_ofLp,
    fourthOrderConstAdvectionOp_apply_ofLp]
  split_ifs with hb
  · rfl
  · simp only [fourthOrderVarAdvectionStencil_apply, fourthOrderAdvectionConstStencil_apply,
      mul_assoc, gridVelExtendZeroX_diagVel_mul, gridVelExtendZeroY_diagVel_mul]; ring

/-- Diagonally factored second-order matrix `𝕄₂` corresponding to the literal operator-left
notation of `arXiv:2401.12226v1` (lines 679–680) for a diagonal velocity `diagVel (u τ)`. -/
noncomputable def factoredDiagM2 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε a b : ℝ) : GridState N →L[ℝ] GridState N :=
  let L := fourthOrderLaplacianOp D h N
  let Dh := fourthOrderConstAdvectionOp 1 h N;
  -((1 / 2 : ℝ) * (b - a) ^ 2) • (L ^ 2) -
    (L * Dh) * diagMulOp (∫ s in a..b, ∫ σ in s..b, u (σ / ε)) -
    (Dh * L) * diagMulOp (∫ s in a..b, (b - s) • u (s / ε)) -
    (Dh ^ 2) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε)) (∫ σ in s..b, u (σ / ε)))

theorem factoredDiagM2_def (D h : ℝ) (N : ℕ) (u : ℝ → GridState N) (ε a b : ℝ) :
    factoredDiagM2 D h N u ε a b =
      (let L := fourthOrderLaplacianOp D h N
       let Dh := fourthOrderConstAdvectionOp 1 h N;
       -((1 / 2 : ℝ) * (b - a) ^ 2) • (L ^ 2) -
         (L * Dh) * diagMulOp (∫ s in a..b, ∫ σ in s..b, u (σ / ε)) -
         (Dh * L) * diagMulOp (∫ s in a..b, (b - s) • u (s / ε)) -
         (Dh ^ 2) * diagMulOp
           (∫ s in a..b, diagMulOp (u (s / ε)) (∫ σ in s..b, u (σ / ε)))) := by rfl

/-- Diagonally factored third-order matrix `𝕄₃` corresponding to the literal operator-left
notation of `arXiv:2401.12226v1` (lines 698–703) for a diagonal velocity `diagVel (u τ)`. -/
noncomputable def factoredDiagM3 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε a b : ℝ) : GridState N →L[ℝ] GridState N :=
  let L := fourthOrderLaplacianOp D h N
  let Dh := fourthOrderConstAdvectionOp 1 h N
  ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • (L ^ 3) +
    (L ^ 2 * Dh) * diagMulOp (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε)) +
    (L * Dh * L) * diagMulOp (∫ s in a..b, ∫ σ in s..b, (b - σ) • u (σ / ε)) +
    (L * Dh ^ 2) * diagMulOp (∫ s in a..b, ∫ σ in s..b,
      diagMulOp (u (σ / ε)) (∫ ρ in σ..b, u (ρ / ε))) +
    ((1 / 2 : ℝ) • (Dh * L ^ 2)) * diagMulOp (∫ s in a..b, (b - s) ^ 2 • u (s / ε)) +
    (Dh * L * Dh) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
      (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
    (Dh ^ 2 * L) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
      (∫ σ in s..b, (b - σ) • u (σ / ε))) +
    (Dh ^ 3) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
      (∫ σ in s..b, diagMulOp (u (σ / ε)) (∫ ρ in σ..b, u (ρ / ε))))

theorem factoredDiagM3_def (D h : ℝ) (N : ℕ) (u : ℝ → GridState N) (ε a b : ℝ) :
    factoredDiagM3 D h N u ε a b =
      let L := fourthOrderLaplacianOp D h N
      let Dh := fourthOrderConstAdvectionOp 1 h N
      ((1 / 2 : ℝ) * ∫ s in a..b, (b - s) ^ 2) • (L ^ 3) +
        (L ^ 2 * Dh) * diagMulOp (∫ s in a..b, ∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε)) +
        (L * Dh * L) * diagMulOp (∫ s in a..b, ∫ σ in s..b, (b - σ) • u (σ / ε)) +
        (L * Dh ^ 2) * diagMulOp (∫ s in a..b, ∫ σ in s..b,
          diagMulOp (u (σ / ε)) (∫ ρ in σ..b, u (ρ / ε))) +
        ((1 / 2 : ℝ) • (Dh * L ^ 2)) * diagMulOp (∫ s in a..b, (b - s) ^ 2 • u (s / ε)) +
        (Dh * L * Dh) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
          (∫ σ in s..b, ∫ ρ in σ..b, u (ρ / ε))) +
        (Dh ^ 2 * L) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
          (∫ σ in s..b, (b - σ) • u (σ / ε))) +
        (Dh ^ 3) * diagMulOp (∫ s in a..b, diagMulOp (u (s / ε))
          (∫ σ in s..b, diagMulOp (u (σ / ε)) (∫ ρ in σ..b, u (ρ / ε)))) := by rfl

/-- Step operator `𝒜²_{Δt} = 𝒜¹_{Δt} - factoredDiagM2` on `[n Δt, (n + 1) Δt]`. -/
noncomputable def factoredDiagOp2 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (n : ℕ) : GridState N →L[ℝ] GridState N :=
  schemeOp1 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
      (fun τ ↦ diagVel (u τ)) ε Δt n -
    factoredDiagM2 D h N u ε (n * Δt) ((n + 1) * Δt)
theorem factoredDiagOp2_def (D h : ℝ) (N : ℕ) (u : ℝ → GridState N) (ε Δt : ℝ) (n : ℕ) :
    factoredDiagOp2 D h N u ε Δt n =
      schemeOp1 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
          (fun τ ↦ diagVel (u τ)) ε Δt n -
        factoredDiagM2 D h N u ε (n * Δt) ((n + 1) * Δt) := by rfl
@[simp] theorem factoredDiagOp2_apply (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (n : ℕ) (c : GridState N) :
    factoredDiagOp2 D h N u ε Δt n c =
      schemeOp1 (fourthOrderLaplacianOp D h N) (fourthOrderAdvectionOp h N)
          (fun τ ↦ diagVel (u τ)) ε Δt n c -
        factoredDiagM2 D h N u ε (n * Δt) ((n + 1) * Δt) c := by rfl

/-- Step operator `𝒜³_{Δt} = factoredDiagOp2 - factoredDiagM3` on `[n Δt, (n + 1) Δt]`. -/
noncomputable def factoredDiagOp3 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (n : ℕ) : GridState N →L[ℝ] GridState N :=
  factoredDiagOp2 D h N u ε Δt n - factoredDiagM3 D h N u ε (n * Δt) ((n + 1) * Δt)
theorem factoredDiagOp3_def (D h : ℝ) (N : ℕ) (u : ℝ → GridState N) (ε Δt : ℝ) (n : ℕ) :
    factoredDiagOp3 D h N u ε Δt n =
      factoredDiagOp2 D h N u ε Δt n -
        factoredDiagM3 D h N u ε (n * Δt) ((n + 1) * Δt) := by rfl
@[simp] theorem factoredDiagOp3_apply (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (n : ℕ) (c : GridState N) :
    factoredDiagOp3 D h N u ε Δt n c =
      factoredDiagOp2 D h N u ε Δt n c -
        factoredDiagM3 D h N u ε (n * Δt) ((n + 1) * Δt) c := by rfl

/-- Recursive iterate sequence `c^{n+1} = (factoredDiagOp2)^{-1} c^n` on `GridState N`. -/
noncomputable def factoredDiagIter2 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) : ℕ → GridState N
  | 0 => c₀
  | n + 1 => Ring.inverse (factoredDiagOp2 D h N u ε Δt n)
      (factoredDiagIter2 D h N u ε Δt c₀ n)
@[simp] theorem factoredDiagIter2_zero (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) : factoredDiagIter2 D h N u ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem factoredDiagIter2_succ (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) (n : ℕ) :
    factoredDiagIter2 D h N u ε Δt c₀ (n + 1) =
      Ring.inverse (factoredDiagOp2 D h N u ε Δt n)
        (factoredDiagIter2 D h N u ε Δt c₀ n) := by rfl

/-- Recursive iterate sequence `c^{n+1} = (factoredDiagOp3)^{-1} c^n` on `GridState N`. -/
noncomputable def factoredDiagIter3 (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) : ℕ → GridState N
  | 0 => c₀
  | n + 1 => Ring.inverse (factoredDiagOp3 D h N u ε Δt n)
      (factoredDiagIter3 D h N u ε Δt c₀ n)
@[simp] theorem factoredDiagIter3_zero (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) : factoredDiagIter3 D h N u ε Δt c₀ 0 = c₀ := by rfl
@[simp] theorem factoredDiagIter3_succ (D h : ℝ) (N : ℕ) (u : ℝ → GridState N)
    (ε Δt : ℝ) (c₀ : GridState N) (n : ℕ) :
    factoredDiagIter3 D h N u ε Δt c₀ (n + 1) =
      Ring.inverse (factoredDiagOp3 D h N u ε Δt n)
        (factoredDiagIter3 D h N u ε Δt c₀ n) := by rfl

/-- Center interior index `p₀ = (2, 2)` on `GridIdx 4`. -/
def counterexampleCenterIdx : GridIdx 4 := (⟨2, by omega⟩, ⟨2, by omega⟩)
theorem counterexampleCenterIdx_def :
    counterexampleCenterIdx = (⟨2, by omega⟩, ⟨2, by omega⟩) := by rfl

/-- Unit concentration pulse concentrated at the center node `(2, 2)` of `GridState 4`. -/
noncomputable def counterexampleInitState : GridState 4 :=
  WithLp.toLp 2 fun p ↦ if p = counterexampleCenterIdx then 1 else 0
theorem counterexampleInitState_def :
    counterexampleInitState =
      WithLp.toLp 2 fun p ↦ if p = counterexampleCenterIdx then 1 else 0 := by rfl
@[simp] theorem counterexampleInitState_apply_ofLp (p : GridIdx 4) :
    counterexampleInitState.ofLp p = if p = counterexampleCenterIdx then 1 else 0 := by rfl

/-- Spatially varying velocity profile `v₀ = 12 e_{(2, 2)}` on `GridState 4`. -/
noncomputable def counterexampleVelState : GridState 4 :=
  (12 : ℝ) • counterexampleInitState
theorem counterexampleVelState_def :
    counterexampleVelState = (12 : ℝ) • counterexampleInitState := by rfl
@[simp] theorem counterexampleVelState_apply_ofLp (p : GridIdx 4) :
    counterexampleVelState.ofLp p = 12 * counterexampleInitState.ofLp p := by rfl

private lemma diagMulOp_initState (w : GridState 4) :
    diagMulOp counterexampleInitState w =
      w.ofLp counterexampleCenterIdx • counterexampleInitState := by
  ext p
  change counterexampleInitState.ofLp p * w.ofLp p =
    w.ofLp counterexampleCenterIdx * counterexampleInitState.ofLp p
  by_cases hp : p = counterexampleCenterIdx <;> [subst hp; skip] <;> simp [*]

private lemma diagMulOp_velState (w : GridState 4) :
    diagMulOp counterexampleVelState w =
      (12 * w.ofLp counterexampleCenterIdx) • counterexampleInitState := by
  rw [counterexampleVelState_def, diagMulOp_smul, clm_smul_apply, diagMulOp_initState, smul_smul]

private lemma diagMulOp_velState_self :
    diagMulOp counterexampleVelState counterexampleVelState =
      (144 : ℝ) • counterexampleInitState := by
  rw [diagMulOp_velState]; congr 1; simp; norm_num

private lemma gridExtendZero_initState (q : ℤ × ℤ) :
    gridExtendZero counterexampleInitState q = if q = (2, 2) then 1 else 0 := by
  rw [gridExtendZero_def]; dsimp only
  by_cases hq : 0 ≤ q.1 ∧ q.1 ≤ ((4 : ℕ) : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ ((4 : ℕ) : ℤ)
  · rw [dite_eq_left_of_eq_true (eq_true hq)]
    change (if (⟨q.1.toNat, _⟩, ⟨q.2.toNat, _⟩) = counterexampleCenterIdx then (1 : ℝ) else 0) =
      if q = (2, 2) then 1 else 0
    by_cases h2 : q = (2, 2)
    · subst h2; rfl
    · have hc : ((⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩) : GridIdx 4) ≠
          counterexampleCenterIdx := by
        intro heq; apply h2
        have h1 : q.1.toNat = 2 := congrArg (fun p : GridIdx 4 ↦ p.1.1) heq
        have h2' : q.2.toNat = 2 := congrArg (fun p : GridIdx 4 ↦ p.2.1) heq
        ext <;> omega
      simp only [hc, h2]
  · rw [dite_eq_right_of_eq_false (eq_false hq), eq_comm, ite_eq_right_iff]
    intro h2; exfalso; apply hq; rcases Prod.mk.inj h2 with ⟨h1, h2'⟩; omega

private def flipIdx4 (p : GridIdx 4) : GridIdx 4 :=
  (⟨4 - p.1.1, by omega⟩, ⟨4 - p.2.1, by omega⟩)

private noncomputable def flipState4 (c : GridState 4) : GridState 4 :=
  WithLp.toLp 2 fun p ↦ c.ofLp (flipIdx4 p)

private lemma gridExtendZero_flipState4 (c : GridState 4) (q : ℤ × ℤ) :
    gridExtendZero (flipState4 c) q = gridExtendZero c (4 - q.1, 4 - q.2) := by
  rw [gridExtendZero_def]; dsimp only
  by_cases hq : 0 ≤ q.1 ∧ q.1 ≤ ((4 : ℕ) : ℤ) ∧ 0 ≤ q.2 ∧ q.2 ≤ ((4 : ℕ) : ℤ)
  · have hflip : 0 ≤ 4 - q.1 ∧ 4 - q.1 ≤ ((4 : ℕ) : ℤ) ∧
        0 ≤ 4 - q.2 ∧ 4 - q.2 ≤ ((4 : ℕ) : ℤ) := by omega
    rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hflip)]
    change c.ofLp (⟨4 - q.1.toNat, _⟩, ⟨4 - q.2.toNat, _⟩) =
      c.ofLp (⟨(4 - q.1).toNat, _⟩, ⟨(4 - q.2).toNat, _⟩)
    refine congrArg (fun p : GridIdx 4 ↦ c.ofLp p) ?_; ext <;> dsimp <;> omega
  · have hflip : ¬ (0 ≤ 4 - q.1 ∧ 4 - q.1 ≤ ((4 : ℕ) : ℤ) ∧
        0 ≤ 4 - q.2 ∧ 4 - q.2 ≤ ((4 : ℕ) : ℤ)) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false hflip)]

private lemma flipState4_dh (c : GridState 4) :
    flipState4 (fourthOrderConstAdvectionOp 1 1 4 c) =
      -fourthOrderConstAdvectionOp 1 1 4 (flipState4 c) := by
  ext p
  change (fourthOrderConstAdvectionOp 1 1 4 c).ofLp (flipIdx4 p) =
    -(fourthOrderConstAdvectionOp 1 1 4 (flipState4 c)).ofLp p
  have hb_iff : IsBoundaryIdx (flipIdx4 p) ↔ IsBoundaryIdx p := by
    have h1 := p.1.2; have h2 := p.2.2; simp only [flipIdx4, isBoundaryIdx_iff]; omega
  simp only [fourthOrderConstAdvectionOp_apply_ofLp, hb_iff]
  split_ifs with hb
  · ring
  · dsimp only [flipIdx4]
    rw [Nat.cast_sub (by have := p.1.2; omega), Nat.cast_sub (by have := p.2.2; omega)]
    simp only [Nat.cast_ofNat, fourthOrderAdvectionConstStencil_apply, gridExtendZero_flipState4]
    set x : ℤ := (p.1.1 : ℤ); set y : ℤ := (p.2.1 : ℤ)
    rw [show 4 - x - 2 = 4 - (x + 2) by ring, show 4 - x - 1 = 4 - (x + 1) by ring,
      show 4 - x + 1 = 4 - (x - 1) by ring, show 4 - x + 2 = 4 - (x - 2) by ring,
      show 4 - y - 2 = 4 - (y + 2) by ring, show 4 - y - 1 = 4 - (y + 1) by ring,
      show 4 - y + 1 = 4 - (y - 1) by ring, show 4 - y + 2 = 4 - (y - 2) by ring]
    ring

private lemma flipState4_initState :
    flipState4 counterexampleInitState = counterexampleInitState := by
  ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  change (if flipIdx4 _ = counterexampleCenterIdx then (1 : ℝ) else 0) =
    if _ = counterexampleCenterIdx then 1 else 0
  have heq : flipIdx4 (⟨i, hi⟩, ⟨j, hj⟩) = counterexampleCenterIdx ↔
      ((⟨i, hi⟩, ⟨j, hj⟩) : GridIdx 4) = counterexampleCenterIdx := by
    simp only [flipIdx4, counterexampleCenterIdx_def, Prod.mk.injEq, Fin.mk.injEq]; omega
  simp only [heq]

private lemma ofLp_center_eq_zero_of_odd {c : GridState 4} (hc : flipState4 c = -c) :
    c.ofLp counterexampleCenterIdx = 0 := by
  have h1 : (flipState4 c).ofLp counterexampleCenterIdx = c.ofLp counterexampleCenterIdx := rfl
  have h2 : (flipState4 c).ofLp counterexampleCenterIdx = -c.ofLp counterexampleCenterIdx :=
    congrArg (fun v : GridState 4 ↦ v.ofLp counterexampleCenterIdx) hc
  linarith

private lemma dh_initState_center :
    (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState).ofLp
      counterexampleCenterIdx = 0 :=
  ofLp_center_eq_zero_of_odd (by rw [flipState4_dh, flipState4_initState])

private lemma dh3_initState_center :
    (fourthOrderConstAdvectionOp 1 1 4
      (fourthOrderConstAdvectionOp 1 1 4
        (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState))).ofLp
      counterexampleCenterIdx = 0 :=
  ofLp_center_eq_zero_of_odd (by
    rw [flipState4_dh, flipState4_dh, map_neg, neg_neg, flipState4_dh, flipState4_initState,
      map_neg, map_neg])

private lemma advection_velState_center (w : GridState 4) :
    (fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState) w).ofLp
      counterexampleCenterIdx = 0 := by
  rw [fourthOrderAdvectionOp_diagVel, ContinuousLinearMap.comp_apply, diagMulOp_velState, map_smul]
  change (12 * w.ofLp counterexampleCenterIdx) *
    (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState).ofLp
      counterexampleCenterIdx = 0
  rw [dh_initState_center, mul_zero]

private lemma dh2_initState_center :
    (fourthOrderConstAdvectionOp 1 1 4
      (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState)).ofLp
      counterexampleCenterIdx = -16 / 9 := by
  set Dh := fourthOrderConstAdvectionOp 1 1 4
  have hp0 : ¬ IsBoundaryIdx counterexampleCenterIdx := by
    simp [counterexampleCenterIdx_def, isBoundaryIdx_iff]
  rw [fourthOrderConstAdvectionOp_apply_ofLp, ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
  change fourthOrderAdvectionConstStencil 1 1 (gridExtendZero (Dh counterexampleInitState))
    (2, 2) = -16 / 9
  rw [fourthOrderAdvectionConstStencil_apply]; dsimp only
  have heval : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5),
      gridExtendZero (Dh counterexampleInitState) ((i : ℤ), (j : ℤ)) =
        (Dh counterexampleInitState).ofLp (⟨i, hi⟩, ⟨j, hj⟩) :=
    fun i j hi hj ↦ gridExtendZero_coe (Dh counterexampleInitState) (⟨i, hi⟩, ⟨j, hj⟩)
  rw [show ((2 : ℤ), (2 : ℤ) - 2) = (((2 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) by norm_num,
    heval 2 0 (by omega) (by omega),
    show ((2 : ℤ), (2 : ℤ) - 1) = (((2 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) by norm_num,
    heval 2 1 (by omega) (by omega),
    show ((2 : ℤ), (2 : ℤ) + 1) = (((2 : ℕ) : ℤ), ((3 : ℕ) : ℤ)) by norm_num,
    heval 2 3 (by omega) (by omega),
    show ((2 : ℤ), (2 : ℤ) + 2) = (((2 : ℕ) : ℤ), ((4 : ℕ) : ℤ)) by norm_num,
    heval 2 4 (by omega) (by omega),
    show ((2 : ℤ) - 2, (2 : ℤ)) = (((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) by norm_num,
    heval 0 2 (by omega) (by omega),
    show ((2 : ℤ) - 1, (2 : ℤ)) = (((1 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) by norm_num,
    heval 1 2 (by omega) (by omega),
    show ((2 : ℤ) + 1, (2 : ℤ)) = (((3 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) by norm_num,
    heval 3 2 (by omega) (by omega),
    show ((2 : ℤ) + 2, (2 : ℤ)) = (((4 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) by norm_num,
    heval 4 2 (by omega) (by omega)]
  simp only [Dh, fourthOrderConstAdvectionOp_apply_ofLp, isBoundaryIdx_iff,
    fourthOrderAdvectionConstStencil_apply, gridExtendZero_initState]
  norm_num

/-- Explicit operator non-commutativity on `GridState 4` (`h = 1 > 0`): the square of
`fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)` does not equal pulling
`(fourthOrderConstAdvectionOp 1 1 4)^2` left of pointwise velocity squaring. -/
theorem fourthOrderAdvectionOp_noncomm_diagMulOp :
    (fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)) ^ 2 ≠
      (fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
        diagMulOp (diagMulOp counterexampleVelState counterexampleVelState) := by
  intro heq
  have hval := congrArg
    (fun T : GridState 4 →L[ℝ] GridState 4 ↦
      (T counterexampleInitState).ofLp counterexampleCenterIdx) heq
  have hlhs : (((fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)) ^ 2)
      counterexampleInitState).ofLp counterexampleCenterIdx = 0 := by
    rw [sq, clm_mul_apply]; exact advection_velState_center _
  have hrhs : (((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
      diagMulOp (diagMulOp counterexampleVelState counterexampleVelState))
      counterexampleInitState).ofLp counterexampleCenterIdx = -256 := by
    rw [clm_mul_apply, diagMulOp_velState_self, diagMulOp_smul, clm_smul_apply,
      diagMulOp_initState]
    simp only [counterexampleInitState_apply_ofLp, reduceIte, one_smul, map_smul, sq,
      clm_mul_apply]
    change 144 * (fourthOrderConstAdvectionOp 1 1 4
      (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState)).ofLp
      counterexampleCenterIdx = -256
    rw [dh2_initState_center]; norm_num
  linarith

private lemma fourthOrderLaplacianOp_zero (h : ℝ) (N : ℕ) :
    fourthOrderLaplacianOp 0 h N = 0 := by
  ext c p; simp only [fourthOrderLaplacianOp_apply_ofLp, zero_apply]
  split_ifs <;> simp [fourthOrderLaplacianStencil_apply, secondOrderLaplacianStencil_apply]

/-- Exact affine-in-time Dyson trajectory on `GridState 4` (`D = 0`, `h = 1`) for the constant
velocity `diagVel counterexampleVelState` and center-node initial pulse. -/
theorem counterexample_oscillatorySol_eq (ε t : ℝ) :
    oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
      (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState t =
      counterexampleInitState +
        t • fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)
          counterexampleInitState := by
  set A := fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)
  have hA2 : A (A counterexampleInitState) = 0 := by
    have hAc0 : (A counterexampleInitState).ofLp counterexampleCenterIdx = 0 :=
      advection_velState_center counterexampleInitState
    change fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)
      (A counterexampleInitState) = 0
    rw [fourthOrderAdvectionOp_diagVel, ContinuousLinearMap.comp_apply, diagMulOp_velState, hAc0,
      mul_zero, zero_smul, map_zero]
  symm
  refine eq_oscillatorySol_of_hasDerivAt (fourthOrderLaplacianOp 0 1 4)
    (fourthOrderAdvectionOp 1 4) continuous_const ε counterexampleInitState
    (w := fun s ↦ counterexampleInitState + s • A counterexampleInitState)
    (by simp) (fun s ↦ ?_) t
  have hgen : oscillatoryGen (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
      (fun _ ↦ diagVel counterexampleVelState) ε s
      (counterexampleInitState + s • A counterexampleInitState) = A counterexampleInitState := by
    rw [oscillatoryGen_apply, fourthOrderLaplacianOp_zero, zero_apply,
      zero_add, map_add, map_smul, hA2, smul_zero, add_zero]
  rw [hgen]
  simpa using ((hasDerivAt_id s).smul_const (A counterexampleInitState)).const_add
    counterexampleInitState

private lemma counterexample_oscillatorySol_center (ε t : ℝ) :
    (oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
      (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState t).ofLp
      counterexampleCenterIdx = 1 := by
  rw [counterexample_oscillatorySol_eq]
  change counterexampleInitState.ofLp counterexampleCenterIdx +
    t * (fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)
      counterexampleInitState).ofLp counterexampleCenterIdx = 1
  rw [advection_velState_center]; simp

private lemma integral_sub_smul (a b : ℝ) (w : GridState 4) :
    (∫ s in a..b, (b - s) • w) = ((1 / 2 : ℝ) * (b - a) ^ 2) • w := by
  let F : ℝ → GridState 4 := fun s ↦ (-((1 / 2 : ℝ) * (b - s) ^ 2)) • w
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F ((b - s) • w) s := fun s _ ↦ by
    have hscalar : HasDerivAt (fun x ↦ -((1 / 2 : ℝ) * (b - x) ^ 2)) (b - s) s :=
      ((((hasDerivAt_const s b).sub (hasDerivAt_id s)).pow 2).const_mul
        (1 / 2 : ℝ)).neg.congr_deriv (by dsimp; ring)
    exact hscalar.smul_const w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).smul continuous_const).intervalIntegrable a b)]
  dsimp only [F]
  rw [sub_self, zero_pow two_ne_zero, mul_zero, neg_zero, zero_smul, zero_sub, neg_smul, neg_neg]

private lemma integral_half_sq_smul (a b : ℝ) (w : GridState 4) :
    (∫ s in a..b, ((1 / 2 : ℝ) * (b - s) ^ 2) • w) = ((1 / 6 : ℝ) * (b - a) ^ 3) • w := by
  let F : ℝ → GridState 4 := fun s ↦ (-((1 / 6 : ℝ) * (b - s) ^ 3)) • w
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt F (((1 / 2 : ℝ) * (b - s) ^ 2) • w) s :=
    fun s _ ↦ by
      have hscalar : HasDerivAt (fun x ↦ -((1 / 6 : ℝ) * (b - x) ^ 3))
          ((1 / 2 : ℝ) * (b - s) ^ 2) s :=
        ((((hasDerivAt_const s b).sub (hasDerivAt_id s)).pow 3).const_mul
          (1 / 6 : ℝ)).neg.congr_deriv (by dsimp; ring)
      exact hscalar.smul_const w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).smul
      continuous_const).intervalIntegrable a b)]
  dsimp only [F]
  rw [sub_self, zero_pow (by omega), mul_zero, neg_zero, zero_smul, zero_sub, neg_smul, neg_neg]

private lemma counterexample_factoredDiagOp2_eq (ε Δt : ℝ) (n : ℕ) :
    factoredDiagOp2 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n =
      1 - (Δt • fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState) -
        (72 * Δt ^ 2) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
          diagMulOp counterexampleInitState)) := by
  have hba : ((n : ℝ) + 1) * Δt - (n : ℝ) * Δt = Δt := by ring
  have hint2 : (∫ s in (n : ℝ) * Δt..((n : ℝ) + 1) * Δt,
      diagMulOp counterexampleVelState
        (∫ _ in s..((n : ℝ) + 1) * Δt, counterexampleVelState)) =
      (72 * Δt ^ 2) • counterexampleInitState := by
    have hcongr : (fun s ↦ diagMulOp counterexampleVelState
        (∫ _ in s..((n : ℝ) + 1) * Δt, counterexampleVelState)) =
        fun s ↦ (((n : ℝ) + 1) * Δt - s) • ((144 : ℝ) • counterexampleInitState) := by
      ext s; rw [intervalIntegral.integral_const, map_smul, diagMulOp_velState_self]
    rw [hcongr, integral_sub_smul, hba, smul_smul]; congr 1; ring
  rw [factoredDiagOp2_def, schemeOp1_def, picardInt1_def, factoredDiagM2_def]
  dsimp only
  rw [fourthOrderLaplacianOp_zero, intervalIntegral.integral_const, hba, map_smul, hint2,
    diagMulOp_smul]
  simp only [zero_pow two_ne_zero, smul_zero, zero_mul, mul_zero, sub_zero, zero_add,
    mul_smul_comm]
  abel

private lemma counterexample_factoredDiagM3_eq (ε Δt : ℝ) (n : ℕ) :
    factoredDiagM3 0 1 4 (fun _ ↦ counterexampleVelState) ε (n * Δt) ((n + 1) * Δt) =
      (288 * Δt ^ 3) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 3 *
        diagMulOp counterexampleInitState) := by
  have hba : ((n : ℝ) + 1) * Δt - (n : ℝ) * Δt = Δt := by ring
  have hv3 : diagMulOp counterexampleVelState ((144 : ℝ) • counterexampleInitState) =
      (1728 : ℝ) • counterexampleInitState := by
    rw [map_smul, diagMulOp_velState]; simp [smul_smul]; norm_num
  have hint3 : (∫ s in (n : ℝ) * Δt..((n : ℝ) + 1) * Δt,
      diagMulOp counterexampleVelState
        (∫ σ in s..((n : ℝ) + 1) * Δt, diagMulOp counterexampleVelState
          (∫ _ in σ..((n : ℝ) + 1) * Δt, counterexampleVelState))) =
      (288 * Δt ^ 3) • counterexampleInitState := by
    have hinner : ∀ s : ℝ, (∫ σ in s..((n : ℝ) + 1) * Δt, diagMulOp counterexampleVelState
        (∫ _ in σ..((n : ℝ) + 1) * Δt, counterexampleVelState)) =
        ((1 / 2 : ℝ) * (((n : ℝ) + 1) * Δt - s) ^ 2) •
          ((144 : ℝ) • counterexampleInitState) := fun s ↦ by
      have hc : (fun σ ↦ diagMulOp counterexampleVelState
          (∫ _ in σ..((n : ℝ) + 1) * Δt, counterexampleVelState)) =
          fun σ ↦ (((n : ℝ) + 1) * Δt - σ) • ((144 : ℝ) • counterexampleInitState) := by
        ext σ; rw [intervalIntegral.integral_const, map_smul, diagMulOp_velState_self]
      rw [hc, integral_sub_smul]
    have houter : (fun s ↦ diagMulOp counterexampleVelState
        (∫ σ in s..((n : ℝ) + 1) * Δt, diagMulOp counterexampleVelState
          (∫ _ in σ..((n : ℝ) + 1) * Δt, counterexampleVelState))) =
        fun s ↦ ((1 / 2 : ℝ) * (((n : ℝ) + 1) * Δt - s) ^ 2) •
          ((1728 : ℝ) • counterexampleInitState) := by
      ext s; rw [hinner s, map_smul, hv3]
    rw [houter, integral_half_sq_smul, hba, smul_smul]; congr 1; ring
  rw [factoredDiagM3_def]; dsimp only
  rw [fourthOrderLaplacianOp_zero, hint3, diagMulOp_smul]
  simp only [zero_pow two_ne_zero, zero_pow (by omega : 3 ≠ 0), smul_zero, zero_mul, mul_zero,
    zero_add, mul_smul_comm]

/-- Decoupled action `(1 - 128 Δt²) w_{p₀}` of `factoredDiagOp2` at the center node `p₀` on
`GridState 4` (`D = 0`, `h = 1`). -/
theorem counterexample_factoredDiagOp2_center (ε Δt : ℝ) (n : ℕ) (w : GridState 4) :
    (factoredDiagOp2 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n w).ofLp
      counterexampleCenterIdx = (1 - 128 * Δt ^ 2) * w.ofLp counterexampleCenterIdx := by
  rw [counterexample_factoredDiagOp2_eq]
  change w.ofLp counterexampleCenterIdx -
    (Δt * (fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState) w).ofLp
        counterexampleCenterIdx -
      (72 * Δt ^ 2) * (((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
        diagMulOp counterexampleInitState) w).ofLp counterexampleCenterIdx) =
    (1 - 128 * Δt ^ 2) * w.ofLp counterexampleCenterIdx
  have h2 : (((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
      diagMulOp counterexampleInitState) w).ofLp counterexampleCenterIdx =
      (-16 / 9 : ℝ) * w.ofLp counterexampleCenterIdx := by
    rw [clm_mul_apply, diagMulOp_initState, map_smul, sq, clm_mul_apply]
    change w.ofLp counterexampleCenterIdx *
      (fourthOrderConstAdvectionOp 1 1 4
        (fourthOrderConstAdvectionOp 1 1 4 counterexampleInitState)).ofLp
        counterexampleCenterIdx = (-16 / 9 : ℝ) * w.ofLp counterexampleCenterIdx
    rw [dh2_initState_center]; ring
  rw [advection_velState_center, h2]; ring

/-- Identical decoupled action `(1 - 128 Δt²) w_{p₀}` of `factoredDiagOp3` at `p₀` (the `O(Δt³)`
term vanishes identically at `p₀` by reflection anti-symmetry). -/
theorem counterexample_factoredDiagOp3_center (ε Δt : ℝ) (n : ℕ) (w : GridState 4) :
    (factoredDiagOp3 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n w).ofLp
      counterexampleCenterIdx = (1 - 128 * Δt ^ 2) * w.ofLp counterexampleCenterIdx := by
  rw [factoredDiagOp3_apply, counterexample_factoredDiagM3_eq]
  have h3 : (((288 * Δt ^ 3) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 3 *
      diagMulOp counterexampleInitState)) w).ofLp counterexampleCenterIdx = 0 := by
    rw [clm_smul_apply, clm_mul_apply, diagMulOp_initState, map_smul]
    change (288 * Δt ^ 3) * (w.ofLp counterexampleCenterIdx *
      (((fourthOrderConstAdvectionOp 1 1 4) ^ 3) counterexampleInitState).ofLp
        counterexampleCenterIdx) = 0
    have hp3 : (((fourthOrderConstAdvectionOp 1 1 4) ^ 3) counterexampleInitState).ofLp
        counterexampleCenterIdx = 0 := by
      simpa [pow_succ, pow_zero, clm_mul_apply] using dh3_initState_center
    rw [hp3]; ring
  change (factoredDiagOp2 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n w).ofLp
      counterexampleCenterIdx -
    (((288 * Δt ^ 3) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 3 *
      diagMulOp counterexampleInitState)) w).ofLp counterexampleCenterIdx =
    (1 - 128 * Δt ^ 2) * w.ofLp counterexampleCenterIdx
  rw [counterexample_factoredDiagOp2_center, h3, sub_zero]

private lemma counterexample_factoredDiag_isUnit :
    ∃ Δt₁ > 0, ∀ ε : ℝ, ∀ n : ℕ, ∀ Δt : ℝ, 0 < Δt → Δt < Δt₁ →
      IsUnit (factoredDiagOp2 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n) ∧
      IsUnit (factoredDiagOp3 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt n) := by
  set B₁ := fourthOrderAdvectionOp 1 4 (diagVel counterexampleVelState)
  set B₂ := (72 : ℝ) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
    diagMulOp counterexampleInitState)
  set B₃ := (288 : ℝ) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 3 *
    diagMulOp counterexampleInitState)
  set R := ‖B₁‖ + ‖B₂‖ + ‖B₃‖ + 1
  have hR : 1 ≤ R := by linarith [norm_nonneg B₁, norm_nonneg B₂, norm_nonneg B₃]
  have hR0 : 0 < R := by linarith
  refine ⟨1 / R, by positivity, fun ε n Δt hpos hlt ↦ ?_⟩
  have hΔt1 : Δt ≤ 1 := hlt.le.trans (div_le_one hR0 |>.mpr hR)
  have hmul : Δt * R < 1 := (lt_div_iff₀ hR0).mp hlt
  have h12 : ‖Δt • B₁ - (Δt ^ 2) • B₂‖ ≤ Δt * ‖B₁‖ + Δt * ‖B₂‖ :=
    calc ‖Δt • B₁ - (Δt ^ 2) • B₂‖ ≤ ‖Δt • B₁‖ + ‖(Δt ^ 2) • B₂‖ := norm_sub_le _ _
      _ = Δt * ‖B₁‖ + Δt ^ 2 * ‖B₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos.le,
            Real.norm_of_nonneg (sq_nonneg Δt)]
      _ ≤ Δt * ‖B₁‖ + Δt * ‖B₂‖ := by gcongr; nlinarith
  have hnorm2 : ‖Δt • B₁ - (Δt ^ 2) • B₂‖ < 1 :=
    (h12.trans (by dsimp only [R]; nlinarith [norm_nonneg B₃])).trans_lt hmul
  have hnorm3 : ‖Δt • B₁ - (Δt ^ 2) • B₂ + (Δt ^ 3) • B₃‖ < 1 := by
    refine ((norm_add_le _ _).trans ?_).trans_lt hmul
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le 3)]
    have h3 : Δt ^ 3 * ‖B₃‖ ≤ Δt * ‖B₃‖ := by gcongr; nlinarith
    dsimp only [R]; linarith
  constructor
  · rw [counterexample_factoredDiagOp2_eq, show (72 * Δt ^ 2) •
      ((fourthOrderConstAdvectionOp 1 1 4) ^ 2 * diagMulOp counterexampleInitState) =
      (Δt ^ 2) • B₂ by rw [smul_smul, mul_comm]]
    exact isUnit_one_sub_of_norm_lt_one hnorm2
  · rw [factoredDiagOp3_def, counterexample_factoredDiagOp2_eq,
      counterexample_factoredDiagM3_eq,
      show (72 * Δt ^ 2) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 2 *
        diagMulOp counterexampleInitState) = (Δt ^ 2) • B₂ by rw [smul_smul, mul_comm],
      show (288 * Δt ^ 3) • ((fourthOrderConstAdvectionOp 1 1 4) ^ 3 *
        diagMulOp counterexampleInitState) = (Δt ^ 3) • B₃ by rw [smul_smul, mul_comm], sub_sub]
    exact isUnit_one_sub_of_norm_lt_one hnorm3

private lemma bernoulli_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ n : ℕ, 1 + (n : ℝ) * r ≤ (1 + r) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hmul := mul_le_mul_of_nonneg_right (bernoulli_nonneg hr n) (show 0 ≤ 1 + r by linarith)
      have hexp : 1 + ((n : ℝ) + 1) * r ≤ (1 + (n : ℝ) * r) * (1 + r) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg r)]
      exact hexp.trans hmul

private lemma decoupled_iter_lower_bound
    (Op : ℕ → GridState 4 →L[ℝ] GridState 4) (iter : ℕ → GridState 4)
    {M : ℕ} (hM : 17 ≤ M) (h0 : iter 0 = counterexampleInitState)
    (hstep : ∀ n, iter (n + 1) = Ring.inverse (Op n) (iter n))
    (hunit : ∀ n, IsUnit (Op n))
    (hcenter : ∀ n w, (Op n w).ofLp counterexampleCenterIdx =
      (1 - 128 * ((1 : ℝ) / M) ^ 2) * w.ofLp counterexampleCenterIdx) (ε : ℝ) :
    128 * ((1 : ℝ) / M) ≤
      ‖oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
          (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1 - iter M‖ := by
  set Δt : ℝ := (1 : ℝ) / M
  set r : ℝ := 128 * Δt ^ 2
  have hM_real : (17 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hΔt_pos : 0 < Δt := by positivity
  have hΔt_le : Δt ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) hM_real
  have h1mr_pos : 0 < 1 - r := by
    have hsq : Δt ^ 2 ≤ (1 / 17 : ℝ) ^ 2 := pow_le_pow_left₀ hΔt_pos.le hΔt_le 2
    dsimp only [r]; linarith
  have hprod : ∀ k : ℕ, (1 - r) ^ k * (iter k).ofLp counterexampleCenterIdx = 1 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_mul, h0]; simp
    | succ k ih =>
        have happ : Op k (iter (k + 1)) = iter k := by
          rw [hstep k]
          exact congrArg (fun S : GridState 4 →L[ℝ] GridState 4 ↦ S (iter k))
            (Ring.mul_inverse_cancel (Op k) (hunit k))
        have hc := congrArg (fun v : GridState 4 ↦ v.ofLp counterexampleCenterIdx) happ
        rw [hcenter k (iter (k + 1))] at hc; rw [pow_succ, mul_assoc, hc, ih]
  have hpow_le : (1 - r) ^ M * (1 + r) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg h1mr_pos.le (by positivity))
      (by nlinarith [sq_nonneg r]) M).trans_eq (one_pow M)
  have hiter_ge : (1 + r) ^ M ≤ (iter M).ofLp counterexampleCenterIdx :=
    le_of_mul_le_mul_left (hpow_le.trans_eq (hprod M).symm) (pow_pos h1mr_pos M)
  have hbern : 1 + 128 * Δt ≤ (iter M).ofLp counterexampleCenterIdx := by
    refine (le_trans ?_ (bernoulli_nonneg (by positivity) M)).trans hiter_ge
    have hMr : (M : ℝ) * r = 128 * Δt := by dsimp only [r, Δt]; field_simp [hM_pos.ne']
    linarith
  set diff := oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
    (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1 - iter M
  have hdiff_center : diff.ofLp counterexampleCenterIdx ≤ -(128 * Δt) := by
    change (oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
        (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1).ofLp
        counterexampleCenterIdx - (iter M).ofLp counterexampleCenterIdx ≤ -(128 * Δt)
    rw [counterexample_oscillatorySol_center]; linarith
  have habs : 128 * Δt ≤ ‖diff.ofLp counterexampleCenterIdx‖ := by
    rw [Real.norm_eq_abs]; exact le_abs.mpr (Or.inr (by linarith))
  exact habs.trans (PiLp.norm_apply_le diff counterexampleCenterIdx)

private lemma not_superlinear_of_decoupled (ε : ℝ) (p : ℕ) (hp : 2 ≤ p)
    (Op : ℝ → ℕ → GridState 4 →L[ℝ] GridState 4) (iter : ℝ → ℕ → GridState 4)
    (h0 : ∀ Δt, iter Δt 0 = counterexampleInitState)
    (hstep : ∀ Δt n, iter Δt (n + 1) = Ring.inverse (Op Δt n) (iter Δt n))
    (hunit_ex : ∃ Δt₁ > 0, ∀ n Δt, 0 < Δt → Δt < Δt₁ → IsUnit (Op Δt n))
    (hcenter : ∀ Δt n w, (Op Δt n w).ofLp counterexampleCenterIdx =
      (1 - 128 * Δt ^ 2) * w.ofLp counterexampleCenterIdx) :
    ¬ ∃ Δt₀ > 0, ∃ K ≥ 0, ∀ M : ℕ, 0 < M → (1 : ℝ) / M < Δt₀ →
      ‖oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
          (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1 -
        iter ((1 : ℝ) / M) M‖ ≤ K * ((1 : ℝ) / M) ^ p := by
  rintro ⟨Δt₀, hΔt₀, K, hK, hconv⟩
  obtain ⟨Δt₁, hΔt₁, hunit⟩ := hunit_ex
  set B : ℝ := max 17 (max (1 / min Δt₀ Δt₁) (K / 128 + 1))
  obtain ⟨M, hMB⟩ := exists_nat_gt B
  have hB17 : (17 : ℝ) < M := (le_max_left _ _).trans_lt hMB
  have hM17 : 17 ≤ M := by exact_mod_cast hB17.le
  have hM_pos : 0 < M := by omega
  have hM_real : (0 : ℝ) < M := by positivity
  have hmin_pos : 0 < min Δt₀ Δt₁ := lt_min hΔt₀ hΔt₁
  have hM_gt_inv : 1 / min Δt₀ Δt₁ < M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hMB
  have hΔt_lt_min : (1 : ℝ) / M < min Δt₀ Δt₁ :=
    (div_lt_iff₀ hM_real).mpr ((div_lt_iff₀ hmin_pos).mp hM_gt_inv |>.trans_eq (mul_comm _ _))
  have hlow := decoupled_iter_lower_bound (Op ((1 : ℝ) / M)) (iter ((1 : ℝ) / M)) hM17
    (h0 _) (hstep _)
    (fun n ↦ hunit n ((1 : ℝ) / M) (by positivity) (hΔt_lt_min.trans_le (min_le_right _ _)))
    (hcenter _) ε
  have hdt_le1 : (1 : ℝ) / M ≤ 1 := div_le_one hM_real |>.mpr (by linarith)
  have hp_le2 : K * ((1 : ℝ) / M) ^ p ≤ K * ((1 : ℝ) / M) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hdt_le1 hp) hK
  have hle : 128 * ((1 : ℝ) / M) ≤ K * ((1 : ℝ) / M) ^ 2 :=
    hlow.trans ((hconv M hM_pos (hΔt_lt_min.trans_le (min_le_left _ _))).trans hp_le2)
  have hK_lt : K / 128 + 1 < M := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hMB
  have h1 : K * ((1 : ℝ) / M) < 128 := by rw [mul_one_div, div_lt_iff₀ hM_real]; linarith
  have hpos_dt : 0 < (1 : ℝ) / M := by positivity
  nlinarith

/-- Genuine-carrier refutation of `O(Δt²)` convergence for the diagonally factored second-order
scheme `factoredDiagIter2` on `GridState 4` (`h = 1 > 0`, `D = 0`, `t_fin = 1`), holding for
every oscillation parameter `ε : ℝ`. -/
theorem factoredDiagOp2_not_second_order (ε : ℝ) :
    ¬ ∃ Δt₀ > 0, ∃ K ≥ 0, ∀ M : ℕ, 0 < M → (1 : ℝ) / M < Δt₀ →
      ‖oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
          (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1 -
        factoredDiagIter2 0 1 4 (fun _ ↦ counterexampleVelState) ε ((1 : ℝ) / M)
          counterexampleInitState M‖ ≤ K * ((1 : ℝ) / M) ^ 2 := by
  obtain ⟨Δt₁, hΔt₁, hu⟩ := counterexample_factoredDiag_isUnit
  exact not_superlinear_of_decoupled ε 2 le_rfl
    (factoredDiagOp2 0 1 4 (fun _ ↦ counterexampleVelState) ε)
    (fun Δt ↦ factoredDiagIter2 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt
      counterexampleInitState)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) ⟨Δt₁, hΔt₁, fun n Δt hp hl ↦ (hu ε n Δt hp hl).1⟩
    (counterexample_factoredDiagOp2_center ε)

/-- Genuine-carrier refutation of `O(Δt³)` convergence for the diagonally factored third-order
scheme `factoredDiagIter3` on `GridState 4` (`h = 1 > 0`, `D = 0`, `t_fin = 1`), holding for
every oscillation parameter `ε : ℝ`. -/
theorem factoredDiagOp3_not_third_order (ε : ℝ) :
    ¬ ∃ Δt₀ > 0, ∃ K ≥ 0, ∀ M : ℕ, 0 < M → (1 : ℝ) / M < Δt₀ →
      ‖oscillatorySol (fourthOrderLaplacianOp 0 1 4) (fourthOrderAdvectionOp 1 4)
          (fun _ ↦ diagVel counterexampleVelState) ε counterexampleInitState 1 -
        factoredDiagIter3 0 1 4 (fun _ ↦ counterexampleVelState) ε ((1 : ℝ) / M)
          counterexampleInitState M‖ ≤ K * ((1 : ℝ) / M) ^ 3 := by
  obtain ⟨Δt₁, hΔt₁, hu⟩ := counterexample_factoredDiag_isUnit
  exact not_superlinear_of_decoupled ε 3 (by omega)
    (factoredDiagOp3 0 1 4 (fun _ ↦ counterexampleVelState) ε)
    (fun Δt ↦ factoredDiagIter3 0 1 4 (fun _ ↦ counterexampleVelState) ε Δt
      counterexampleInitState)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) ⟨Δt₁, hΔt₁, fun n Δt hp hl ↦ (hu ε n Δt hp hl).2⟩
    (counterexample_factoredDiagOp3_center ε)

end NonCommutativityCounterexample

end

end Papers.arxiv_2401_12226
