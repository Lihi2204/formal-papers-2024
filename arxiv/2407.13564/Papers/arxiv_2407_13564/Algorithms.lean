module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Defs

/-!
# Gradient-Push Operators, Recurrences, and Critical Stepsize $\alpha_{GP}$

Defines the gradient-push operators, both equivalent discrete-time recurrences, and the critical
stepsize threshold from Sections 1–2 of `Gradient_push_v33.tex`
(`arXiv:2407.13564v1`):

- Scaled block gradient operator `scaledBlockGrad`, fixed-point operator $T_\alpha$ (`gradPushOp`,
  Eq. `(1.21)`), push-sum weights `gpY`, perturbation operator $P_t$ (`pertOp`, Eq. `(1.5)`).
- Gradient-push sequences `gpW`, `gpZ`, `gpX` (Eq. `(1.3)`) and the literal `(1.2)` sequence
  `gpX12`, `gpW12`, `gpZ12`, together with the perturbed fixed-point identities `(1.4)`.
- **Definition 1** (`IsAdmissibleGPStepBound`, `alphaGP`, line 191): the supremum $\alpha_{GP}$ of
  constant stepsizes giving linear convergence to an $O(\alpha)$-neighborhood of $x_*$.

## Main declarations

- `Papers.arxiv_2407_13564.scaledBlockGrad`, `Papers.arxiv_2407_13564.gradPushOp`,
  `Papers.arxiv_2407_13564.gpY`, `Papers.arxiv_2407_13564.pertOp`
- `Papers.arxiv_2407_13564.gpW`, `Papers.arxiv_2407_13564.gpZ`,
  `Papers.arxiv_2407_13564.gpX`, `Papers.arxiv_2407_13564.gpX12`,
  `Papers.arxiv_2407_13564.gpW12`, `Papers.arxiv_2407_13564.gpZ12`
- `Papers.arxiv_2407_13564.IsAdmissibleGPStepBound`, `Papers.arxiv_2407_13564.alphaGP`,
  `Papers.arxiv_2407_13564.le_alphaGP_of_isAdmissible`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 1 (`\label{eq-1-2}`, Definition 1 at lines 191–192).
- Section 2.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section GradientPushOperators

variable {n d : ℕ}

/-- Scaled block gradient evaluation $\nabla F(w / (n \pi))$ whose $j$-th block is
$\nabla f_j(w_j / (n \pi_j))$. -/
noncomputable def scaledBlockGrad (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ g j (((n : ℝ) * π j)⁻¹ • w j)

/-- Definitional unfolding of `scaledBlockGrad`. -/
theorem scaledBlockGrad_def (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    scaledBlockGrad π g w = fun j ↦ g j (((n : ℝ) * π j)⁻¹ • w j) := rfl

/-- Coordinatewise evaluation of `scaledBlockGrad`. -/
@[simp, grind =]
theorem scaledBlockGrad_apply (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    scaledBlockGrad π g w j = g j (((n : ℝ) * π j)⁻¹ • w j) := rfl

/-- The weighted gradient-push fixed-point operator
$T_\alpha : (\mathbb{R}^d)^n \to (\mathbb{R}^d)^n$,
$(T_\alpha(w))_i = \sum_{j=1}^n W_{ij} \bigl(w_j - \alpha \nabla f_j(w_j / (n \pi_j))\bigr)$. -/
noncomputable def gradPushOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  mixOp W (w - α • scaledBlockGrad π g w)

/-- Definitional unfolding of `gradPushOp`. -/
theorem gradPushOp_def (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    gradPushOp W π g α w = mixOp W (w - α • scaledBlockGrad π g w) := rfl

/-- Coordinatewise evaluation of `gradPushOp`. -/
@[simp, grind =]
theorem gradPushOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    gradPushOp W π g α w i =
      ∑ j : Fin n, W i j • (w j - α • g j (((n : ℝ) * π j)⁻¹ • w j)) := rfl

/-- Scalar push-sum weights $y(t) \in \mathbb{R}^n$ initialized at $y(0) = \mathbf{1}_n$ and
updated by $y(t+1) = W y(t)$. -/
def gpY (W : Matrix (Fin n) (Fin n) ℝ) : ℕ → (Fin n → ℝ)
  | 0 => fun _ ↦ 1
  | t + 1 => W *ᵥ gpY W t

/-- Base case `gpY W 0 = fun _ ↦ 1`. -/
@[simp, grind =]
theorem gpY_zero (W : Matrix (Fin n) (Fin n) ℝ) : gpY W 0 = fun _ ↦ 1 := rfl

/-- Step equation `gpY W (t + 1) = W *ᵥ gpY W t`. -/
@[simp, grind =]
theorem gpY_succ (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    gpY W (t + 1) = W *ᵥ gpY W t := rfl

/-- Closed form `gpY W t = (W ^ t) *ᵥ (fun _ ↦ 1)`. -/
theorem gpY_eq_pow_mulVec (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    gpY W t = (W ^ t) *ᵥ (fun _ ↦ 1) := by
  induction t with
  | zero => simp [gpY_zero]
  | succ t ih =>
    rw [gpY_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- The push-sum perturbation operator $P_t : (\mathbb{R}^d)^n \to (\mathbb{R}^d)^n$,
$(P_t(w))_i = \sum_{j=1}^n W_{ij} \bigl(\nabla f_j(w_j / (n \pi_j))
  - \nabla f_j(w_j / y_j(t))\bigr)$. -/
noncomputable def pertOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  mixOp W (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j))

/-- Definitional unfolding of `pertOp`. -/
theorem pertOp_def (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    pertOp W π g t w =
      mixOp W (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)) := rfl

/-- Coordinatewise evaluation of `pertOp`. -/
@[simp, grind =]
theorem pertOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    pertOp W π g t w i =
      ∑ j : Fin n, W i j • (g j (((n : ℝ) * π j)⁻¹ • w j) - g j ((gpY W t j)⁻¹ • w j)) := rfl

end GradientPushOperators

section GradientPushIterates

variable {n d : ℕ}

/-- Gradient-push $w$-iterates:
$w_i(t+1) = \sum_{j=1}^n W_{ij} \bigl(w_j(t) - \alpha \nabla f_j(w_j(t) / y_j(t))\bigr)$
with initial point $w(0) = w_0$. -/
noncomputable def gpW (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => w₀
  | t + 1 =>
    mixOp W (fun j ↦ gpW W g α w₀ t j - α • g j ((gpY W t j)⁻¹ • gpW W g α w₀ t j))

/-- Base case `gpW W g α w₀ 0 = w₀`. -/
@[simp, grind =]
theorem gpW_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    gpW W g α w₀ 0 = w₀ := rfl

/-- Step equation for `gpW`. -/
@[simp, grind =]
theorem gpW_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpW W g α w₀ (t + 1) =
      mixOp W (fun j ↦ gpW W g α w₀ t j - α • g j ((gpY W t j)⁻¹ • gpW W g α w₀ t j)) := rfl

/-- Perturbed fixed-point identity $w(t+1) = T_\alpha(w(t)) + \alpha P_t(w(t))$ for `gpW`. -/
theorem gpW_succ_eq_gradPushOp_add_pertOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpW W g α w₀ (t + 1) =
      gradPushOp W π g α (gpW W g α w₀ t) + α • pertOp W π g t (gpW W g α w₀ t) := by
  refine funext fun i ↦ ?_
  simp only [gpW_succ, gradPushOp_apply, pertOp_apply, mixOp_apply, Pi.add_apply, Pi.smul_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_sub, smul_smul]
  rw [mul_comm α (W i j)]
  abel

/-- Normalized gradient-push iterates $z_i(t) = w_i(t) / y_i(t)$ associated with `gpW`. -/
noncomputable def gpZ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (gpY W t i)⁻¹ • gpW W g α w₀ t i

/-- Definitional unfolding of `gpZ`. -/
theorem gpZ_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpZ W g α w₀ t = fun i ↦ (gpY W t i)⁻¹ • gpW W g α w₀ t i := rfl

/-- Coordinatewise evaluation of `gpZ`. -/
@[simp, grind =]
theorem gpZ_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    gpZ W g α w₀ t i = (gpY W t i)⁻¹ • gpW W g α w₀ t i := rfl

/-- Primal gradient-push iterates $x_i(t) = w_i(t) - \alpha \nabla f_i(z_i(t))$ for `gpW`. -/
noncomputable def gpX (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ gpW W g α w₀ t i - α • g i (gpZ W g α w₀ t i)

/-- Definitional unfolding of `gpX`. -/
theorem gpX_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpX W g α w₀ t = fun i ↦ gpW W g α w₀ t i - α • g i (gpZ W g α w₀ t i) := rfl

/-- Coordinatewise evaluation of `gpX`. -/
@[simp, grind =]
theorem gpX_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    gpX W g α w₀ t i = gpW W g α w₀ t i - α • g i (gpZ W g α w₀ t i) := rfl

/-- Relation $w(t+1) = (W \otimes I_d) x(t)$ connecting `gpW` and `gpX`. -/
theorem gpW_succ_eq_mixOp_gpX (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpW W g α w₀ (t + 1) = mixOp W (gpX W g α w₀ t) := rfl

/-- Primal iterates $x_i(t)$ of the $x_0$-initialized gradient-push iteration starting from
initial data $x(0) = x_0$ and $y(0) = \mathbf{1}_n$:
$w(t+1) = (W \otimes I_d) x(t)$, $y(t+1) = W y(t)$, $z_i(t+1) = w_i(t+1) / y_i(t+1)$,
$x_i(t+1) = w_i(t+1) - \alpha \nabla f_i(z_i(t+1))$. -/
noncomputable def gpX12 (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => x₀
  | t + 1 =>
    let wNext := mixOp W (gpX12 W g α x₀ t)
    fun i ↦ wNext i - α • g i ((gpY W (t + 1) i)⁻¹ • wNext i)

/-- Base case `gpX12 W g α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gpX12_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    gpX12 W g α x₀ 0 = x₀ := rfl

/-- Mixed auxiliary iterates $w(t)$ of the $x_0$-initialized gradient-push iteration
(`w(0) = x₀` and $w(t+1) = (W \otimes I_d) x(t)$ for $t \ge 0$). -/
noncomputable def gpW12 (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d))
  | 0 => x₀
  | t + 1 => mixOp W (gpX12 W g α x₀ t)

/-- Base case `gpW12 W g α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gpW12_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    gpW12 W g α x₀ 0 = x₀ := rfl

/-- Step relation $w(t+1) = (W \otimes I_d) x(t)$ for `gpW12`. -/
@[simp, grind =]
theorem gpW12_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpW12 W g α x₀ (t + 1) = mixOp W (gpX12 W g α x₀ t) := rfl

/-- Normalized iterates $z_i(t) = w_i(t) / y_i(t)$ of the $x_0$-initialized gradient-push
iteration. -/
noncomputable def gpZ12 (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (gpY W t i)⁻¹ • gpW12 W g α x₀ t i

/-- Definitional unfolding of `gpZ12`. -/
theorem gpZ12_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpZ12 W g α x₀ t = fun i ↦ (gpY W t i)⁻¹ • gpW12 W g α x₀ t i := rfl

/-- Coordinatewise evaluation of `gpZ12`. -/
@[simp, grind =]
theorem gpZ12_apply (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    gpZ12 W g α x₀ t i = (gpY W t i)⁻¹ • gpW12 W g α x₀ t i := rfl

/-- Step equation for `gpX12` in terms of `gpW12` and `gpZ12`. -/
@[simp, grind =]
theorem gpX12_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin n) :
    gpX12 W g α x₀ (t + 1) i = gpW12 W g α x₀ (t + 1) i - α • g i (gpZ12 W g α x₀ (t + 1) i) :=
  rfl

/-- Perturbed fixed-point identity $w(t+2) = T_\alpha(w(t+1)) + \alpha P_{t+1}(w(t+1))$ for
`gpW12`. -/
theorem gpW12_succ_succ_eq_gradPushOp_add_pertOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gpW12 W g α x₀ (t + 2) =
      gradPushOp W π g α (gpW12 W g α x₀ (t + 1)) +
        α • pertOp W π g (t + 1) (gpW12 W g α x₀ (t + 1)) := by
  refine funext fun i ↦ ?_
  simp only [gpW12_succ, gpX12_succ, gpZ12_apply, gradPushOp_apply, pertOp_apply, mixOp_apply,
    Pi.add_apply, Pi.smul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_sub, smul_smul]
  rw [mul_comm α (W i j)]
  abel

end GradientPushIterates

section CriticalGPStepsize

variable {n d : ℕ}

/-- Admissibility predicate for gradient-push stepsize thresholds: `α₀ > 0` is admissible for
`(W, g, xStar)` if there exists a neighborhood constant `K₂ ≥ 0` (independent of `α` and `x₀`)
such that for every `α ∈ (0, α₀]` and initial state `x₀`, the `gpZ12` iterates converge linearly
to a `K₂ * α`-neighborhood of `xStar`. -/
def IsAdmissibleGPStepBound (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (α₀ : ℝ) : Prop :=
  0 < α₀ ∧ ∃ K₂ : ℝ, 0 ≤ K₂ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
        ∀ t : ℕ, ∀ k : Fin n, ‖gpZ12 W g α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α

/-- Definitional unfolding of `IsAdmissibleGPStepBound`. -/
theorem isAdmissibleGPStepBound_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (α₀ : ℝ) :
    IsAdmissibleGPStepBound W g xStar α₀ =
      (0 < α₀ ∧ ∃ K₂ : ℝ, 0 ≤ K₂ ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
          ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
            ∀ t : ℕ, ∀ k : Fin n,
              ‖gpZ12 W g α x₀ t k - xStar‖ ≤ K₁ * q ^ t + K₂ * α) := rfl

/-- Critical gradient-push stepsize threshold $\alpha_{GP}$: supremum of all admissible
stepsize bounds `α₀ > 0` for linear convergence of `{z_i(t)}` to an `O(α)`-neighborhood of
`xStar`. -/
noncomputable def alphaGP (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {α₀ : ℝ | IsAdmissibleGPStepBound W g xStar α₀}

/-- Definitional unfolding of `alphaGP`. -/
theorem alphaGP_def (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    alphaGP W g xStar = sSup {α₀ : ℝ | IsAdmissibleGPStepBound W g xStar α₀} := rfl

/-- Any admissible gradient-push stepsize bound `α₀` satisfies `α₀ ≤ alphaGP` provided the set of
admissible bounds is bounded above. -/
theorem le_alphaGP_of_isAdmissible {W : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {α₀ : ℝ}
    (hbdd : BddAbove {α : ℝ | IsAdmissibleGPStepBound W g xStar α})
    (hα₀ : IsAdmissibleGPStepBound W g xStar α₀) :
    α₀ ≤ alphaGP W g xStar :=
  le_csSup hbdd hα₀

end CriticalGPStepsize

end Papers.arxiv_2407_13564
