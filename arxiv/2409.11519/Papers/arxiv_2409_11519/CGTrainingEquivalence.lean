module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "On the generalization
   ability of coarse-grained molecular dynamics models for non-equilibrium processes",
   arXiv:2409.11519 (v1), https://arxiv.org/abs/2409.11519. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Papers.arxiv_2409_11519.LinearCG
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-Graining Map Equivalence and Strict Stochastic Weight Representation

Formalizes the information preorder $\phi \le \check{\phi}$, the equivalence relation on
coarse-grained (CG) mappings, observable pull-back, and the strict row-stochastic embedding
proposition from Appendix B of Lyu and Lei (`arXiv:2409.11519v1`).

## Main declarations

- `Papers.arxiv_2409_11519.CGLe`, `Papers.arxiv_2409_11519.CGEquiv`: the information
  preorder $\phi \le \check{\phi}$ ($\exists \mathbb{T},\ \phi = \mathbb{T} \circ \check{\phi}$)
  and induced equivalence relation on CG maps, with reflexivity, transitivity, equivalence, and
  observable factorization.
- `Papers.arxiv_2409_11519.augmentedWeight`: explicit affine rescaling and slack-column
  augmentation mapping any matrix $W \in \mathbb{R}^{N_m \times k}$ ($N_m \ge 1, k \ge 1$) to a
  strictly row-stochastic matrix $\check{W} \in \mathbb{R}^{N_m \times (k+1)}$ with
  $0 < \check{w}_{nj} < 1$ and $\sum_{j=1}^{k+1} \check{w}_{nj} = 1$.
- `Papers.arxiv_2409_11519.augmentedPosRecovery`,
  `Papers.arxiv_2409_11519.augmentedMomRecovery`: explicit $\mathbb{R}$-linear recovery
  operators $\mathbb{T}_Q$ and $\mathbb{T}_P$ reconstructing
  $\phi^Q_W(\mathbf{q}) = \mathbb{T}_Q(\phi^Q_{\check{W}}(\mathbf{q}))$ and
  $\phi^P_W(\mathbf{p}) = \mathbb{T}_P(\phi^P_{\check{W}}(\mathbf{p}))$.
- `Papers.arxiv_2409_11519.exists_strictStochastic_cgMap`: Appendix B Proposition showing that
  every linear CG map $\phi_W$ with $k$ variables embeds into a linear CG map $\phi_{\check{W}}$
  with $k + 1$ variables satisfying the strict stochastic constraints
  (`IsStrictStochasticWeight`) via linear transformations on both positions and momenta.

## Source correspondence

- `main.tex`, Section 2.2 (`sec:auxiliary_CG`, line 169) and
  Appendix B (`CG variable training`, Definition at lines 557–559 and Proposition
  `eq:app_W_constraint` at lines 562–599).
-/

public section

namespace Papers.arxiv_2409_11519

open Matrix
open scoped BigOperators

section PreorderAndEquivalence

/-- Information preorder $\phi \le \check{\phi}$ between two coarse-grained mappings on a phase
space $X$: there exists a map $\mathbb{T}$ such that $\phi(z) = \mathbb{T}(\check{\phi}(z))$
for all $z \in X$. -/
@[nolint defsWithUnderscore]
def CGLe {X Y Z : Type*} (φ : X → Y) (φ' : X → Z) : Prop :=
  ∃ T : Z → Y, ∀ x : X, φ x = T (φ' x)

theorem cgLe_iff {X Y Z : Type*} (φ : X → Y) (φ' : X → Z) :
    CGLe φ φ' ↔ ∃ T : Z → Y, ∀ x : X, φ x = T (φ' x) := by
  exact Iff.rfl

/-- Equivalence $\phi \sim \check{\phi}$ of two coarse-grained mappings, defined by mutual
recoverability $\phi \le \check{\phi}$ and $\check{\phi} \le \phi$. -/
@[nolint defsWithUnderscore]
def CGEquiv {X Y Z : Type*} (φ : X → Y) (φ' : X → Z) : Prop :=
  CGLe φ φ' ∧ CGLe φ' φ

theorem cgEquiv_iff {X Y Z : Type*} (φ : X → Y) (φ' : X → Z) :
    CGEquiv φ φ' ↔ CGLe φ φ' ∧ CGLe φ' φ := by
  exact Iff.rfl

/-- Reflexivity of the CG information preorder: $\phi \le \phi$. -/
theorem cgLe_refl {X Y : Type*} (φ : X → Y) : CGLe φ φ := by
  exact ⟨id, fun _ ↦ rfl⟩

/-- Transitivity of the CG information preorder: if $\phi_1 \le \phi_2$ and $\phi_2 \le \phi_3$,
then $\phi_1 \le \phi_3$. -/
theorem cgLe_trans {X Y Z W : Type*} {φ₁ : X → Y} {φ₂ : X → Z} {φ₃ : X → W}
    (h₁₂ : CGLe φ₁ φ₂) (h₂₃ : CGLe φ₂ φ₃) : CGLe φ₁ φ₃ := by
  obtain ⟨T₁₂, h1⟩ := h₁₂
  obtain ⟨T₂₃, h2⟩ := h₂₃
  exact ⟨T₁₂ ∘ T₂₃, fun x ↦ by rw [h1 x, h2 x]; rfl⟩

/-- `CGEquiv` is an equivalence relation on coarse-grained mappings with common codomain. -/
theorem cgEquiv_equivalence {X Y : Type*} : Equivalence (@CGEquiv X Y Y) where
  refl φ := ⟨cgLe_refl φ, cgLe_refl φ⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁₂ h₂₃ := ⟨cgLe_trans h₁₂.1 h₂₃.1, cgLe_trans h₂₃.2 h₁₂.2⟩

/-- Observable pull-back property: whenever $\phi \le \check{\phi}$, any observable $\mathcal{F}$
evaluated on $\phi(z)$ factors through $\check{\phi}(z)$ via $\mathcal{F} \circ \mathbb{T}$. -/
theorem cgLe_observable_factor {X Y Z Ω : Type*} {φ : X → Y} {φ' : X → Z}
    (h : CGLe φ φ') (F : Y → Ω) :
    ∃ F' : Z → Ω, ∀ x : X, F (φ x) = F' (φ' x) := by
  obtain ⟨T, hT⟩ := h
  exact ⟨F ∘ T, fun x ↦ congrArg F (hT x)⟩

end PreorderAndEquivalence

section StrictStochasticEmbedding

variable {N_m k d : ℕ}

/-- Strict lower shift $\tilde{w} = \min_{n, i} w_{ni} - 1$, strictly below every entry of
$W \in \mathbb{R}^{N_m \times k}$ when $N_m \ge 1$ and $k \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def weightLowerShift [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) : ℝ :=
  (Finset.univ.image fun p : Fin N_m × Fin k ↦ W p.1 p.2).min'
    (Finset.univ_nonempty.image _) - 1

theorem weightLowerShift_lt [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) (i : Fin k) :
    weightLowerShift W < W n i := by
  have hmem : W n i ∈ Finset.univ.image fun p : Fin N_m × Fin k ↦ W p.1 p.2 :=
    Finset.mem_image.mpr ⟨(n, i), Finset.mem_univ _, rfl⟩
  have hmin : (Finset.univ.image fun p : Fin N_m × Fin k ↦ W p.1 p.2).min'
      (Finset.univ_nonempty.image _) ≤ W n i :=
    Finset.min'_le _ _ hmem
  unfold weightLowerShift
  linarith

/-- Strict upper normalization $\bar{w} = \max_{n} \sum_{i=1}^{k} (w_{ni} - \tilde{w}) + 1$,
strictly greater than every shifted row sum and strictly positive. -/
@[nolint defsWithUnderscore]
noncomputable def weightUpperScale [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) : ℝ :=
  (Finset.univ.image fun n : Fin N_m ↦ ∑ i : Fin k, (W n i - weightLowerShift W)).max'
    (Finset.univ_nonempty.image _) + 1

theorem rowShiftedSum_pos [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) :
    0 < ∑ i : Fin k, (W n i - weightLowerShift W) :=
  Finset.sum_pos (fun i _ ↦ sub_pos.mpr (weightLowerShift_lt W n i)) Finset.univ_nonempty

theorem rowShiftedSum_lt_weightUpperScale [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) :
    (∑ i : Fin k, (W n i - weightLowerShift W)) < weightUpperScale W := by
  have hmem : (∑ i : Fin k, (W n i - weightLowerShift W)) ∈
      Finset.univ.image fun m : Fin N_m ↦ ∑ i : Fin k, (W m i - weightLowerShift W) :=
    Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩
  have hmax : (∑ i : Fin k, (W n i - weightLowerShift W)) ≤
      (Finset.univ.image fun m : Fin N_m ↦ ∑ i : Fin k, (W m i - weightLowerShift W)).max'
        (Finset.univ_nonempty.image _) :=
    Finset.le_max' _ _ hmem
  unfold weightUpperScale
  linarith

theorem weightUpperScale_pos [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    0 < weightUpperScale W := by
  obtain ⟨n⟩ := (inferInstance : Nonempty (Fin N_m))
  exact lt_trans (rowShiftedSum_pos W n) (rowShiftedSum_lt_weightUpperScale W n)

/-- Augmented weight matrix $\check{W} \in \mathbb{R}^{N_m \times (k+1)}$ constructed from
$W \in \mathbb{R}^{N_m \times k}$ via $\check{w}_{ni} = (w_{ni} - \tilde{w}) / \bar{w}$ for
$i \in \{1, \dots, k\}$ and $\check{w}_{n, k+1} = 1 - \sum_{i=1}^k \check{w}_{ni}$. -/
@[nolint defsWithUnderscore]
noncomputable def augmentedWeight [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) : Matrix (Fin N_m) (Fin (k + 1)) ℝ :=
  Matrix.of fun n j ↦
    Fin.lastCases
      (1 - ∑ i : Fin k, (W n i - weightLowerShift W) / weightUpperScale W)
      (fun i ↦ (W n i - weightLowerShift W) / weightUpperScale W)
      j

@[simp]
theorem augmentedWeight_castSucc [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) (i : Fin k) :
    augmentedWeight W n i.castSucc = (W n i - weightLowerShift W) / weightUpperScale W := by
  simp [augmentedWeight]

@[simp]
theorem augmentedWeight_last [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) :
    augmentedWeight W n (Fin.last k) =
      1 - ∑ i : Fin k, (W n i - weightLowerShift W) / weightUpperScale W := by
  simp [augmentedWeight]

/-- Every row of `augmentedWeight W` sums to $1$. -/
theorem augmentedWeight_row_sum [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) :
    ∑ j : Fin (k + 1), augmentedWeight W n j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [augmentedWeight_castSucc, augmentedWeight_last]
  ring

/-- `augmentedWeight W` satisfies the strict row-stochastic constraints $0 < \check{w}_{nj} < 1$
and $\sum_{j=1}^{k+1} \check{w}_{nj} = 1$ for all $n$ and $j$. -/
theorem augmentedWeight_strictStochastic [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    IsStrictStochasticWeight (augmentedWeight W) := by
  rw [isStrictStochasticWeight_iff]
  refine ⟨fun n j ↦ ?_, augmentedWeight_row_sum W⟩
  have hscale : 0 < weightUpperScale W := weightUpperScale_pos W
  have hsum_eq : (∑ i : Fin k, (W n i - weightLowerShift W) / weightUpperScale W) =
      (∑ i : Fin k, (W n i - weightLowerShift W)) / weightUpperScale W := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hsum_pos : 0 < ∑ i : Fin k, (W n i - weightLowerShift W) / weightUpperScale W := by
    rw [hsum_eq]
    exact div_pos (rowShiftedSum_pos W n) hscale
  have hsum_lt_one : (∑ i : Fin k, (W n i - weightLowerShift W) / weightUpperScale W) < 1 := by
    rw [hsum_eq, div_lt_one hscale]
    exact rowShiftedSum_lt_weightUpperScale W n
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [augmentedWeight_last]
    constructor <;> linarith
  · simp only [augmentedWeight_castSucc]
    have hpos : 0 < (W n i - weightLowerShift W) / weightUpperScale W :=
      div_pos (sub_pos.mpr (weightLowerShift_lt W n i)) hscale
    have hle : (W n i - weightLowerShift W) / weightUpperScale W ≤
        ∑ l : Fin k, (W n l - weightLowerShift W) / weightUpperScale W :=
      Finset.single_le_sum
        (fun l _ ↦ div_nonneg (sub_nonneg.mpr (le_of_lt (weightLowerShift_lt W n l)))
          (le_of_lt hscale))
        (Finset.mem_univ i)
    exact ⟨hpos, lt_of_le_of_lt hle hsum_lt_one⟩

/-- Affine reconstruction of the original entries $w_{ni} = \bar{w}\check{w}_{ni} + \tilde{w}$
from `augmentedWeight W`. -/
theorem weight_eq_affine_augmented [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (n : Fin N_m) (i : Fin k) :
    W n i = weightUpperScale W * augmentedWeight W n i.castSucc + weightLowerShift W := by
  have hne : weightUpperScale W ≠ 0 := ne_of_gt (weightUpperScale_pos W)
  simp only [augmentedWeight_castSucc]
  rw [mul_div_cancel₀ _ hne]
  ring

/-- Explicit $\mathbb{R}$-linear recovery map
$\mathbb{T}_Q : \mathbb{R}^{(k+1) \times d} \toₗ[\mathbb{R}] \mathbb{R}^{k \times d}$
reconstructing $\phi^Q_W(\mathbf{q})$ from $\phi^Q_{\check{W}}(\mathbf{q})$. -/
@[nolint defsWithUnderscore]
noncomputable def augmentedPosRecovery [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin d) ℝ where
  toFun Q' := Matrix.of fun i α ↦
    (weightUpperScale W * (∑ n : Fin N_m, augmentedWeight W n i.castSucc) * Q' i.castSucc α +
      weightLowerShift W * ∑ j : Fin (k + 1),
        (∑ n : Fin N_m, augmentedWeight W n j) * Q' j α) /
      (∑ n : Fin N_m, W n i)
  map_add' Q₁ Q₂ := by
    ext i α
    simp only [Matrix.of_apply, Matrix.add_apply]
    have hsum :
        (∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) * (Q₁ j α + Q₂ j α)) =
        (∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) * Q₁ j α) +
        (∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) * Q₂ j α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  map_smul' r Q' := by
    ext i α
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        (∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) * (r * Q' j α)) =
        r * ∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) * Q' j α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring

/-- Exact position recovery identity
$\mathbb{T}_Q(\phi^Q_{\check{W}}(\mathbf{q})) = \phi^Q_W(\mathbf{q})$. -/
theorem augmentedPosRecovery_apply [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (q : Matrix (Fin N_m) (Fin d) ℝ) :
    augmentedPosRecovery W (cgPosMap (augmentedWeight W) q) = cgPosMap W q := by
  have hcol' : HasNonzeroColSums (augmentedWeight W) :=
    HasNonzeroColSums.of_isStrictStochasticWeight (augmentedWeight_strictStochastic W)
  have hcol'' : ∀ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) ≠ 0 :=
    (hasNonzeroColSums_iff _).mp hcol'
  ext i α
  simp only [augmentedPosRecovery, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cgPosMap_apply]
  have hterm1 :
      (∑ n : Fin N_m, augmentedWeight W n i.castSucc) *
        ((∑ n : Fin N_m, augmentedWeight W n i.castSucc * q n α) /
          (∑ n : Fin N_m, augmentedWeight W n i.castSucc)) =
      ∑ n : Fin N_m, augmentedWeight W n i.castSucc * q n α :=
    mul_div_cancel₀ _ (hcol'' i.castSucc)
  have hterm2 :
      (∑ j : Fin (k + 1), (∑ n : Fin N_m, augmentedWeight W n j) *
        ((∑ n : Fin N_m, augmentedWeight W n j * q n α) /
          (∑ n : Fin N_m, augmentedWeight W n j))) =
      ∑ n : Fin N_m, q n α := by
    simpa only [cgPosMap_apply] using
      cgPosMap_com_conservation hcol' (augmentedWeight_row_sum W) q α
  rw [mul_assoc, hterm1, hterm2]
  have hnum :
      weightUpperScale W * (∑ n : Fin N_m, augmentedWeight W n i.castSucc * q n α) +
        weightLowerShift W * (∑ n : Fin N_m, q n α) =
      ∑ n : Fin N_m, W n i * q n α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [weight_eq_affine_augmented W n i]
    ring
  rw [hnum]

/-- Column-space linear operator for the coarse-grained momentum projection
$v \mapsto \phi^P_W(v)$ on $\mathbb{R}^{N_m}$. -/
@[nolint defsWithUnderscore]
noncomputable def cgMomColMap {m : ℕ} (W : Matrix (Fin N_m) (Fin m) ℝ) :
    (Fin N_m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun v j := ∑ i : Fin m, cgMassMatrix W j i *
    ((∑ n : Fin N_m, W n i * v n) / (∑ n : Fin N_m, W n i))
  map_add' u v := by
    ext j
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ n : Fin N_m, W n i * (u n + v n) =
        (∑ n : Fin N_m, W n i * u n) + (∑ n : Fin N_m, W n i * v n) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum]
    ring
  map_smul' r v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ n : Fin N_m, W n i * (r * v n) = r * ∑ n : Fin N_m, W n i * v n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum]
    ring

/-- Kernel inclusion $\ker(\phi^P_{\check{W}}) \subseteq \ker(\phi^P_W)$: if a momentum vector $v$
has zero CG momentum under $\check{W}$, then $v$ is orthogonal to every column of $\check{W}$
(hence to every column of $W$) and therefore has zero CG momentum under $W$. -/
theorem ker_cgMomColMap_augmented_le [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    LinearMap.ker (cgMomColMap (augmentedWeight W)) ≤ LinearMap.ker (cgMomColMap W) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  let W' := augmentedWeight W
  have hcol' : HasNonzeroColSums W' :=
    HasNonzeroColSums.of_isStrictStochasticWeight (augmentedWeight_strictStochastic W)
  have hcol'' : ∀ j : Fin (k + 1), (∑ n : Fin N_m, W' n j) ≠ 0 :=
    (hasNonzeroColSums_iff _).mp hcol'
  let c : Fin (k + 1) → ℝ := fun j ↦ ∑ n : Fin N_m, W' n j
  let u : Fin (k + 1) → ℝ := fun j ↦ (∑ n : Fin N_m, W' n j * v n) / c j
  have hcu : ∀ j : Fin (k + 1), c j * u j = ∑ n : Fin N_m, W' n j * v n := fun j ↦
    mul_div_cancel₀ _ (hcol'' j)
  have hMu : ∀ j : Fin (k + 1), ∑ l : Fin (k + 1), cgMassMatrix W' j l * u l = 0 := by
    intro j
    have hj := congrFun hv j
    simpa [cgMomColMap, W', c, u] using hj
  have hquad1 : ∑ n : Fin N_m, (∑ j : Fin (k + 1), W' n j * u j) ^ 2 = 0 := by
    have hid : ∑ n : Fin N_m, (∑ j : Fin (k + 1), W' n j * u j) ^ 2 =
        ∑ j : Fin (k + 1), u j * (∑ l : Fin (k + 1), cgMassMatrix W' j l * u l) := by
      simp only [cgMassMatrix_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hid]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hMu j, mul_zero]
  have hWu : ∀ n : Fin N_m, ∑ j : Fin (k + 1), W' n j * u j = 0 := by
    intro n
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hquad1 n
      (Finset.mem_univ n)
    exact sq_eq_zero_iff.mp hsq
  have hquad2 : ∑ j : Fin (k + 1), c j * u j ^ 2 = 0 := by
    have hid : ∑ j : Fin (k + 1), c j * u j ^ 2 =
        ∑ n : Fin N_m, v n * (∑ j : Fin (k + 1), W' n j * u j) := by
      have hterm : ∀ j : Fin (k + 1), c j * u j ^ 2 = (c j * u j) * u j := fun j ↦ by ring
      simp_rw [hterm, hcu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j n ↦ W' n j * v n * u j)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hid]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [hWu n, mul_zero]
  have hW'_strict : (∀ (n : Fin N_m) (j : Fin (k + 1)), 0 < W' n j ∧ W' n j < 1) ∧
      (∀ n : Fin N_m, (∑ j : Fin (k + 1), W' n j) = 1) :=
    (isStrictStochasticWeight_iff _).mp (augmentedWeight_strictStochastic W)
  have hu_zero : ∀ j : Fin (k + 1), u j = 0 := by
    intro j
    have hc_pos : 0 < c j :=
      Finset.sum_pos (fun n _ ↦ (hW'_strict.1 n j).1) Finset.univ_nonempty
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ mul_nonneg (le_of_lt (Finset.sum_pos
        (fun n _ ↦ (hW'_strict.1 n l).1) Finset.univ_nonempty))
        (sq_nonneg _))).mp hquad2 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hc0 | hu0
    · exact absurd hc0 (ne_of_gt hc_pos)
    · exact sq_eq_zero_iff.mp hu0
  have hW'v : ∀ j : Fin (k + 1), ∑ n : Fin N_m, W' n j * v n = 0 := by
    intro j
    rw [← hcu j, hu_zero j, mul_zero]
  ext r
  simp only [cgMomColMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hWiv : ∑ n : Fin N_m, W n i * v n = 0 := by
    have hdecomp : ∀ n : Fin N_m, W n i * v n =
        weightUpperScale W * (W' n i.castSucc * v n) +
          weightLowerShift W * ((∑ j : Fin (k + 1), W' n j) * v n) := by
      intro n
      rw [augmentedWeight_row_sum W n, one_mul, weight_eq_affine_augmented W n i]
      ring
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hW'v i.castSucc, mul_zero, zero_add]
    have hswap : ∑ n : Fin N_m, (∑ j : Fin (k + 1), W' n j) * v n =
        ∑ j : Fin (k + 1), ∑ n : Fin N_m, W' n j * v n := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    simp [hW'v]
  rw [hWiv, zero_div, mul_zero]

/-- Explicit $\mathbb{R}$-linear recovery map
$\mathbb{T}_P : \mathbb{R}^{(k+1) \times d} \toₗ[\mathbb{R}] \mathbb{R}^{k \times d}$
reconstructing $\phi^P_W(\mathbf{p})$ from $\phi^P_{\check{W}}(\mathbf{p})$. -/
@[nolint defsWithUnderscore]
noncomputable def augmentedMomRecovery [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin d) ℝ :=
  let L₁ := cgMomColMap W
  let L₂ := cgMomColMap (augmentedWeight W)
  let desc : ((Fin N_m → ℝ) ⧸ LinearMap.ker L₂) →ₗ[ℝ] (Fin k → ℝ) :=
    Submodule.liftQ (LinearMap.ker L₂) L₁ (ker_cgMomColMap_augmented_le W)
  let e : ((Fin N_m → ℝ) ⧸ LinearMap.ker L₂) ≃ₗ[ℝ] LinearMap.range L₂ :=
    L₂.quotKerEquivRange
  let C := Classical.choose (Submodule.exists_isCompl (LinearMap.range L₂))
  let hC : IsCompl (LinearMap.range L₂) C :=
    Classical.choose_spec (Submodule.exists_isCompl (LinearMap.range L₂))
  let proj : (Fin (k + 1) → ℝ) →ₗ[ℝ] LinearMap.range L₂ :=
    Submodule.projectionOnto (LinearMap.range L₂) C hC
  let Tcol : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    desc.comp (e.symm.toLinearMap.comp proj)
  { toFun := fun P' ↦ Matrix.of fun i α ↦ Tcol (fun j ↦ P' j α) i
    map_add' := fun P₁ P₂ ↦ by
      ext i α
      simp only [Matrix.of_apply, Matrix.add_apply]
      have hcol : (fun j ↦ P₁ j α + P₂ j α) = (fun j ↦ P₁ j α) + (fun j ↦ P₂ j α) := rfl
      rw [hcol, map_add, Pi.add_apply]
    map_smul' := fun r P' ↦ by
      ext i α
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hcol : (fun j ↦ r * P' j α) = r • (fun j ↦ P' j α) := rfl
      rw [hcol, map_smul, Pi.smul_apply, smul_eq_mul] }

/-- Exact momentum recovery identity
$\mathbb{T}_P(\phi^P_{\check{W}}(\mathbf{p})) = \phi^P_W(\mathbf{p})$. -/
theorem augmentedMomRecovery_apply [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) (p : Matrix (Fin N_m) (Fin d) ℝ) :
    augmentedMomRecovery W (cgMomMap (augmentedWeight W) p) = cgMomMap W p := by
  ext i α
  dsimp only [augmentedMomRecovery, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  set L₁ := cgMomColMap W
  set L₂ := cgMomColMap (augmentedWeight W)
  set v : Fin N_m → ℝ := fun n ↦ p n α
  have hcol : (fun j ↦ cgMomMap (augmentedWeight W) p j α) = L₂ v := by
    ext j
    simp only [L₂, v, cgMomColMap, LinearMap.coe_mk, AddHom.coe_mk, cgMomMap_apply]
  rw [hcol]
  set C := Classical.choose (Submodule.exists_isCompl (LinearMap.range L₂))
  have hC : IsCompl (LinearMap.range L₂) C :=
    Classical.choose_spec (Submodule.exists_isCompl (LinearMap.range L₂))
  have hmem : L₂ v ∈ LinearMap.range L₂ := ⟨v, rfl⟩
  have hproj : Submodule.projectionOnto (LinearMap.range L₂) C hC (L₂ v) = ⟨L₂ v, hmem⟩ :=
    Submodule.projectionOnto_apply_left hC ⟨L₂ v, hmem⟩
  dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [hproj]
  have he : L₂.quotKerEquivRange.symm ⟨L₂ v, hmem⟩ = Submodule.Quotient.mk v :=
    L₂.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk v)
  rw [he]
  dsimp only [Submodule.liftQ_apply]
  simp only [v, cgMomColMap, LinearMap.coe_mk, AddHom.coe_mk, cgMomMap_apply]

/-- Appendix B Proposition (`eq:app_W_constraint`): for any linear CG map $\phi_W$ defined by a
matrix $W \in \mathbb{R}^{N_m \times k}$ ($N_m \ge 1, k \ge 1$), there exists a strictly
row-stochastic matrix $\check{W} \in \mathbb{R}^{N_m \times (k+1)}$ satisfying
$0 < \check{w}_{nj} < 1$ and $\sum_{j=1}^{k+1} \check{w}_{nj} = 1$, together with linear recovery
maps $\mathbb{T}_Q, \mathbb{T}_P$ such that $\phi_W \le \phi_{\check{W}}$. -/
theorem exists_strictStochastic_cgMap [NeZero N_m] [NeZero k]
    (W : Matrix (Fin N_m) (Fin k) ℝ) :
    ∃ (W' : Matrix (Fin N_m) (Fin (k + 1)) ℝ)
      (TQ : Matrix (Fin (k + 1)) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin d) ℝ)
      (TP : Matrix (Fin (k + 1)) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin d) ℝ),
      IsStrictStochasticWeight W' ∧
      HasNonzeroColSums W' ∧
      (∀ q : Matrix (Fin N_m) (Fin d) ℝ, TQ (cgPosMap W' q) = cgPosMap W q) ∧
      (∀ p : Matrix (Fin N_m) (Fin d) ℝ, TP (cgMomMap W' p) = cgMomMap W p) ∧
      CGLe (fun qp : Matrix (Fin N_m) (Fin d) ℝ × Matrix (Fin N_m) (Fin d) ℝ ↦
        cgMap W qp.1 qp.2)
        (fun qp : Matrix (Fin N_m) (Fin d) ℝ × Matrix (Fin N_m) (Fin d) ℝ ↦
          cgMap W' qp.1 qp.2) := by
  refine ⟨augmentedWeight W, augmentedPosRecovery W, augmentedMomRecovery W,
    augmentedWeight_strictStochastic W,
    HasNonzeroColSums.of_isStrictStochasticWeight (augmentedWeight_strictStochastic W),
    augmentedPosRecovery_apply W,
    augmentedMomRecovery_apply W,
    ⟨fun z ↦ (augmentedPosRecovery W z.1, augmentedMomRecovery W z.2), fun z ↦ ?_⟩⟩
  simp only [cgMap_def, augmentedPosRecovery_apply W, augmentedMomRecovery_apply W]

end StrictStochasticEmbedding

section NonVacuity

/-- Concrete unconstrained weight matrix $W \in \mathbb{R}^{4 \times 2}$ with negative and
greater-than-one entries, illustrating the strict stochastic embedding into
$\check{W} \in \mathbb{R}^{4 \times 3}$. -/
@[nolint defsWithUnderscore]
noncomputable def exampleUnconstrainedWeight : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun n i ↦
    match n.val, i.val with
    | 0, 0 => -1
    | 0, 1 => 3
    | 1, 0 => 2
    | 1, 1 => -1 / 2
    | 2, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | _, 0 => 1
    | _, _ => 1 / 4

theorem exampleUnconstrainedWeight_embedding :
    IsStrictStochasticWeight (augmentedWeight exampleUnconstrainedWeight) ∧
      CGLe (fun qp : Matrix (Fin 4) (Fin 3) ℝ × Matrix (Fin 4) (Fin 3) ℝ ↦
          cgMap exampleUnconstrainedWeight qp.1 qp.2)
        (fun qp : Matrix (Fin 4) (Fin 3) ℝ × Matrix (Fin 4) (Fin 3) ℝ ↦
          cgMap (augmentedWeight exampleUnconstrainedWeight) qp.1 qp.2) := by
  refine ⟨augmentedWeight_strictStochastic exampleUnconstrainedWeight,
    ⟨fun z ↦ (augmentedPosRecovery exampleUnconstrainedWeight z.1,
      augmentedMomRecovery exampleUnconstrainedWeight z.2), fun z ↦ ?_⟩⟩
  simp only [cgMap_def, augmentedPosRecovery_apply exampleUnconstrainedWeight,
    augmentedMomRecovery_apply exampleUnconstrainedWeight]

end NonVacuity

end Papers.arxiv_2409_11519
