module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.GeneralizedSignStrata
public import Papers.arxiv_2401_08137.InvariantEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.TietzeExtension

/-!
# Planar Projection, Lipschitz Bounds, and Dynamical Embedding

This module develops the planar first-two-coordinate projection $h(x) = (x_1, x_2)$, its
$1$-Lipschitz bounds in both the supremum norm and the Euclidean $L^2$ norm, injectivity on
subsets whose pairwise differences lie in $\Lambda_\delta$, the induced planar homeomorphism and
conjugate discrete $\mathbb{Z}$-dynamical system on $h(M)$, and the ambient planar dynamical
embedding via the Tietze extension theorem, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.08137».firstTwoProj`, `Papers.«arxiv-2401.08137».firstTwoProjCLM`:
  projection $x \mapsto (x_0, x_1)$ from `Fin n → ℝ` to `Fin 2 → ℝ` (padded with `0` when
  $n < 2$) and its continuous linear map packaging.
- `Papers.«arxiv-2401.08137».norm_firstTwoProj_le`,
  `Papers.«arxiv-2401.08137».lipschitzWith_one_firstTwoProj`,
  `Papers.«arxiv-2401.08137».firstTwoProjEuclidean`,
  `Papers.«arxiv-2401.08137».lipschitzWith_one_firstTwoProjEuclidean`: $1$-Lipschitz bounds in
  both `Fin n → ℝ` ($L^\infty$) and `EuclideanSpace ℝ (Fin n)` ($L^2$).
- `Papers.«arxiv-2401.08137».injOn_firstTwoProj_of_sub_mem_lambdaSetWith`,
  `Papers.«arxiv-2401.08137».injOn_firstTwoProj_of_sub_mem_lambdaSet`: injectivity of
  `firstTwoProj` on subsets $M$ satisfying $x - y \in \Lambda_\delta$ for distinct $x, y \in M$.
- `Papers.«arxiv-2401.08137».planarSubsetHomeomorph`,
  `Papers.«arxiv-2401.08137».planarInducedHomeomorph`,
  `Papers.«arxiv-2401.08137».planarDynSystem`,
  `Papers.«arxiv-2401.08137».planar_int_dynamical_system`,
  `Papers.«arxiv-2401.08137».exists_continuous_dynamicalEmbedsIn_plane`: planar image
  homeomorphism, conjugate $\mathbb{Z}$-action on $h(M)$, and Tietze-extended global continuous
  planar `Dynamics.DynamicalEmbedsIn` embedding.

## Source correspondence

Corresponds to `main.tex` (Section 4.2, L1290–1368, and L956):
- `\label{main}` proof (L1292–1363): `firstTwoProj`,
  `injOn_firstTwoProj_of_sub_mem_lambdaSetWith`, `planarSubsetHomeomorph`,
  `planarInducedHomeomorph`, `isTopologicalConjugacy_planarSubsetHomeomorph`,
  `planar_int_dynamical_system`, `exists_continuous_dynamicalEmbedsIn_plane`.
- Remark 4.1 (L1365–1368) and Euclidean 2-norm remark (L956):
  `lipschitzWith_one_firstTwoProj`, `lipschitzWith_one_planarSubsetHomeomorph`,
  `firstTwoProjEuclidean`, `lipschitzWith_one_firstTwoProjEuclidean`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped NNReal

/-! ### First-two-coordinate projection and continuous linear map -/

section FirstTwoProjection

/-- Projection from `Fin n → ℝ` onto `Fin 2 → ℝ` selecting the first two coordinates (with zero
padding when `k.val ≥ n`, i.e. when `n < 2`). -/
def firstTwoProj {n : ℕ} (x : Fin n → ℝ) : Fin 2 → ℝ :=
  fun k ↦ if h : k.val < n then x ⟨k.val, h⟩ else 0

/-- Unapplied defining equality for `firstTwoProj`. -/
theorem firstTwoProj_def {n : ℕ} :
    firstTwoProj (n := n) = fun x k ↦ if h : k.val < n then x ⟨k.val, h⟩ else 0 := (rfl)

/-- Coordinate evaluation of `firstTwoProj`. -/
@[simp, grind =]
theorem firstTwoProj_apply {n : ℕ} (x : Fin n → ℝ) (k : Fin 2) :
    firstTwoProj x k = if h : k.val < n then x ⟨k.val, h⟩ else 0 := (rfl)

/-- First coordinate of `firstTwoProj` when `0 < n`. -/
theorem firstTwoProj_zero_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    firstTwoProj x 0 = x ⟨0, hn⟩ := by
  simp [hn]

/-- Second coordinate of `firstTwoProj` when `2 ≤ n`. -/
theorem firstTwoProj_one_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    firstTwoProj x 1 = x ⟨1, by omega⟩ := by
  have h1 : 1 < n := by omega
  simp [h1]

/-- Second coordinate of `firstTwoProj` vanishes when `n = 1`. -/
theorem firstTwoProj_one_of_eq_one {n : ℕ} (hn : n = 1) (x : Fin n → ℝ) :
    firstTwoProj x 1 = 0 := by
  subst hn
  simp

/-- For `2 ≤ n`, `firstTwoProj x` equals the explicit 2-vector `![x 0, x 1]`. -/
theorem firstTwoProj_eq_vec2 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    firstTwoProj x = ![x ⟨0, by omega⟩, x ⟨1, by omega⟩] := by
  ext k
  fin_cases k
  · exact firstTwoProj_zero_of_pos (by omega) x
  · exact firstTwoProj_one_of_two_le hn x

/-- `firstTwoProj` maps the zero vector to `0`. -/
@[simp]
theorem firstTwoProj_zero {n : ℕ} : firstTwoProj (0 : Fin n → ℝ) = 0 := by
  ext k
  simp

/-- Additivity of `firstTwoProj`. -/
theorem firstTwoProj_add {n : ℕ} (x y : Fin n → ℝ) :
    firstTwoProj (x + y) = firstTwoProj x + firstTwoProj y := by
  ext k
  simp only [firstTwoProj_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Negation equivariance of `firstTwoProj`. -/
theorem firstTwoProj_neg {n : ℕ} (x : Fin n → ℝ) :
    firstTwoProj (-x) = -firstTwoProj x := by
  ext k
  simp only [firstTwoProj_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Subtraction preservation for `firstTwoProj`. -/
theorem firstTwoProj_sub {n : ℕ} (x y : Fin n → ℝ) :
    firstTwoProj (x - y) = firstTwoProj x - firstTwoProj y := by
  ext k
  simp only [firstTwoProj_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- Scalar multiplication equivariance of `firstTwoProj`. -/
theorem firstTwoProj_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    firstTwoProj (c • x) = c • firstTwoProj x := by
  ext k
  simp only [firstTwoProj_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Continuity of `firstTwoProj : (Fin n → ℝ) → (Fin 2 → ℝ)`. -/
theorem continuous_firstTwoProj {n : ℕ} : Continuous (firstTwoProj (n := n)) := by
  refine continuous_pi fun k ↦ ?_
  simp only [firstTwoProj_apply]
  split_ifs with h
  · exact continuous_apply (⟨k.val, h⟩ : Fin n)
  · exact continuous_const

/-- Continuous linear map packaging of `firstTwoProj`. -/
def firstTwoProjCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun := firstTwoProj
  map_add' := firstTwoProj_add
  map_smul' := firstTwoProj_smul
  cont := continuous_firstTwoProj

/-- Coercion of `firstTwoProjCLM n` to a function is `firstTwoProj`. -/
@[simp, grind =]
theorem coe_firstTwoProjCLM (n : ℕ) : ⇑(firstTwoProjCLM n) = firstTwoProj := (rfl)

/-- Pointwise evaluation of `firstTwoProjCLM n`. -/
theorem firstTwoProjCLM_apply (n : ℕ) (x : Fin n → ℝ) :
    firstTwoProjCLM n x = firstTwoProj x := (rfl)

end FirstTwoProjection

/-! ### Lipschitz bounds in supremum and Euclidean norms -/

section LipschitzBounds

/-- Supremum-norm contraction bound `‖firstTwoProj x‖ ≤ ‖x‖` on `Fin n → ℝ`. -/
theorem norm_firstTwoProj_le {n : ℕ} (x : Fin n → ℝ) : ‖firstTwoProj x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k ↦ ?_
  rw [firstTwoProj_apply]
  split_ifs with h
  · exact norm_le_pi_norm x ⟨k.val, h⟩
  · simp

/-- Operator-norm bound `‖firstTwoProjCLM n‖ ≤ 1`. -/
theorem opNorm_firstTwoProjCLM_le (n : ℕ) : ‖firstTwoProjCLM n‖ ≤ 1 :=
  (firstTwoProjCLM n).opNorm_le_bound zero_le_one fun x ↦ by
    simpa [one_mul] using norm_firstTwoProj_le x

/-- `firstTwoProj` is `1`-Lipschitz with respect to the standard `L^∞` product metric on
`Fin n → ℝ` and `Fin 2 → ℝ`. -/
theorem lipschitzWith_one_firstTwoProj (n : ℕ) :
    LipschitzWith 1 (firstTwoProj (n := n)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← firstTwoProj_sub]
  exact norm_firstTwoProj_le (x - y)

/-- Restriction of `firstTwoProj` to any subset `s ⊆ Fin n → ℝ` is `1`-Lipschitz. -/
theorem lipschitzOnWith_one_firstTwoProj {n : ℕ} (s : Set (Fin n → ℝ)) :
    LipschitzOnWith 1 (firstTwoProj (n := n)) s :=
  (lipschitzWith_one_firstTwoProj n).lipschitzOnWith

/-- First-two-coordinate projection between Euclidean `L^2` spaces `EuclideanSpace ℝ (Fin n)`
and `EuclideanSpace ℝ (Fin 2)`. -/
def firstTwoProjEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (firstTwoProj (WithLp.ofLp x))

/-- Unapplied defining equality for `firstTwoProjEuclidean`. -/
theorem firstTwoProjEuclidean_def (n : ℕ) :
    firstTwoProjEuclidean n = fun x ↦ WithLp.toLp 2 (firstTwoProj (WithLp.ofLp x)) := (rfl)

/-- Underlying coordinate function of `firstTwoProjEuclidean`. -/
@[simp, grind =]
theorem ofLp_firstTwoProjEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.ofLp (firstTwoProjEuclidean n x) = firstTwoProj (WithLp.ofLp x) := (rfl)

/-- Coordinate evaluation of `firstTwoProjEuclidean`. -/
@[simp, grind =]
theorem firstTwoProjEuclidean_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (k : Fin 2) :
    firstTwoProjEuclidean n x k = if h : k.val < n then x ⟨k.val, h⟩ else 0 := (rfl)

/-- Subtraction preservation for `firstTwoProjEuclidean`. -/
theorem firstTwoProjEuclidean_sub (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    firstTwoProjEuclidean n (x - y) =
      firstTwoProjEuclidean n x - firstTwoProjEuclidean n y := by
  ext k
  simp only [PiLp.sub_apply, firstTwoProjEuclidean_apply]
  split_ifs <;> simp

/-- Squared Euclidean norm contraction `‖firstTwoProjEuclidean n x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem norm_firstTwoProjEuclidean_sq_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖firstTwoProjEuclidean n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsum : (∑ k : Fin 2, ‖firstTwoProjEuclidean n x k‖ ^ 2) ≤ ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [Fin.sum_univ_two]
    rcases n with _ | _ | m
    · simp [firstTwoProjEuclidean_apply]
    · have h0 : (0 : Fin 2).val < 1 := by decide
      have h1 : ¬ (1 : Fin 2).val < 1 := by decide
      simp only [firstTwoProjEuclidean_apply, h0, h1, ↓reduceDIte, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x i‖) (Finset.mem_univ (⟨0, h0⟩ : Fin 1))
    · have h0 : (0 : Fin 2).val < m + 2 := by change 0 < m + 2; omega
      have h1 : (1 : Fin 2).val < m + 2 := by change 1 < m + 2; omega
      simp only [firstTwoProjEuclidean_apply, h0, h1, ↓reduceDIte]
      have hne : (⟨0, h0⟩ : Fin (m + 2)) ≠ ⟨1, h1⟩ := by
        intro heq
        exact absurd (congrArg Fin.val heq) (by simp)
      exact Finset.add_le_sum (fun i _ ↦ sq_nonneg ‖x i‖)
        (Finset.mem_univ _) (Finset.mem_univ _) hne
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact hsum

/-- Euclidean `L^2` norm contraction `‖firstTwoProjEuclidean n x‖ ≤ ‖x‖`. -/
theorem norm_firstTwoProjEuclidean_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖firstTwoProjEuclidean n x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsq := norm_firstTwoProjEuclidean_sq_le n x
  rwa [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hsq

/-- `firstTwoProjEuclidean n` is `1`-Lipschitz with respect to the Euclidean `L^2` metric. -/
theorem lipschitzWith_one_firstTwoProjEuclidean (n : ℕ) :
    LipschitzWith 1 (firstTwoProjEuclidean n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← firstTwoProjEuclidean_sub]
  exact norm_firstTwoProjEuclidean_le n (x - y)

end LipschitzBounds

/-! ### Injectivity on pairwise `lambdaSetWith` subsets -/

section Injectivity

/-- No vector in `lambdaSetWith δ` can have vanishing first two coordinates. -/
theorem firstTwoProj_ne_zero_of_mem_lambdaSetWith {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {z : Fin n → ℝ} (hz : z ∈ lambdaSetWith δ) :
    firstTwoProj z ≠ 0 := by
  intro hproj
  have hn_pos : 0 < n := NeZero.pos n
  have hz0 : z (0 : Fin n) = 0 := by
    have h0 := congrFun hproj 0
    rw [firstTwoProj_zero_of_pos hn_pos, Pi.zero_apply] at h0
    exact h0
  by_cases hn2 : 2 ≤ n
  · have hz1 : z (ODE.cyclicNext (0 : Fin n)) = 0 := by
      have h1 := congrFun hproj 1
      rw [firstTwoProj_one_of_two_le hn2, Pi.zero_apply] at h1
      rwa [cyclicNext_zero hn2]
    exact adjacent_pair_ne_zero_of_mem_lambdaSetWith hz 0 (Prod.ext hz0 hz1)
  · have hn1 : n = 1 := by omega
    refine ne_zero_of_mem_lambdaSetWith hz ?_
    ext i
    have hi : i = (0 : Fin n) := Fin.ext (by have := i.isLt; omega)
    rw [hi, Pi.zero_apply]
    exact hz0

/-- Specialization of `firstTwoProj_ne_zero_of_mem_lambdaSetWith` to `lambdaSet`. -/
theorem firstTwoProj_ne_zero_of_mem_lambdaSet {n : ℕ} [NeZero n] {z : Fin n → ℝ}
    (hz : z ∈ lambdaSet) :
    firstTwoProj z ≠ 0 :=
  firstTwoProj_ne_zero_of_mem_lambdaSetWith (δ := feedbackSign)
    (by rwa [lambdaSetWith_feedbackSign])

/-- `firstTwoProj` is injective on any subset `M ⊆ Fin n → ℝ` whose distinct elements have
difference in `lambdaSetWith δ`. -/
theorem injOn_firstTwoProj_of_sub_mem_lambdaSetWith {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    Set.InjOn firstTwoProj M := by
  intro x hx y hy hxy
  by_contra hne
  have hsub : firstTwoProj (x - y) = 0 := by
    rw [firstTwoProj_sub, hxy, sub_self]
  exact firstTwoProj_ne_zero_of_mem_lambdaSetWith (hM x hx y hy hne) hsub

/-- Specialization of `injOn_firstTwoProj_of_sub_mem_lambdaSetWith` to `lambdaSet`. -/
theorem injOn_firstTwoProj_of_sub_mem_lambdaSet {n : ℕ} [NeZero n] {M : Set (Fin n → ℝ)}
    (hM : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSet) :
    Set.InjOn firstTwoProj M :=
  injOn_firstTwoProj_of_sub_mem_lambdaSetWith (δ := feedbackSign) fun x hx y hy hne ↦ by
    rw [lambdaSetWith_feedbackSign]
    exact hM x hx y hy hne

end Injectivity

/-! ### Planar homeomorphism, conjugate `ℤ`-dynamical system, and Tietze embedding -/

section PlanarDynamicalEmbedding

/-- The planar projection of a compact subset `M ⊆ Fin n → ℝ` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_image_firstTwoProj {n : ℕ} {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M) :
    IsCompact (firstTwoProj '' M) :=
  hM_comp.image continuous_firstTwoProj

/-- The planar projection of a compact subset `M ⊆ Fin n → ℝ` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_image_firstTwoProj {n : ℕ} {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M) :
    IsClosed (firstTwoProj '' M) :=
  (isCompact_image_firstTwoProj hM_comp).isClosed

/-- Homeomorphism `M ≃ₜ firstTwoProj '' M` induced by `firstTwoProj` on any compact subset
`M ⊆ Fin n → ℝ` whose pairwise differences lie in `lambdaSetWith δ`. -/
noncomputable def planarSubsetHomeomorph {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    M ≃ₜ firstTwoProj '' M :=
  compactInjOnHomeomorph hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam)

/-- Defining equality for `planarSubsetHomeomorph`. -/
theorem planarSubsetHomeomorph_def {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    planarSubsetHomeomorph hM_comp hM_lam =
      compactInjOnHomeomorph hM_comp continuous_firstTwoProj.continuousOn
        (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) := (rfl)

/-- Coercion of `planarSubsetHomeomorph` to `Fin 2 → ℝ` evaluates to `firstTwoProj`. -/
@[simp, grind =]
theorem coe_planarSubsetHomeomorph_apply {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) (x : M) :
    ((planarSubsetHomeomorph hM_comp hM_lam x : firstTwoProj '' M) : Fin 2 → ℝ) =
      firstTwoProj (x : Fin n → ℝ) :=
  coe_compactInjOnHomeomorph_apply hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) x

/-- Inverse evaluation of `planarSubsetHomeomorph` on `firstTwoProj x` for `x ∈ M`. -/
@[simp]
theorem planarSubsetHomeomorph_symm_apply {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ)
    {x : Fin n → ℝ} (hx : x ∈ M) :
    (planarSubsetHomeomorph hM_comp hM_lam).symm ⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ = ⟨x, hx⟩ :=
  compactInjOnHomeomorph_symm_apply hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) hx

/-- `planarSubsetHomeomorph` is `1`-Lipschitz between the subspace metrics on `M` and
`firstTwoProj '' M`. -/
theorem lipschitzWith_one_planarSubsetHomeomorph {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    {M : Set (Fin n → ℝ)} (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    LipschitzWith 1 ⇑(planarSubsetHomeomorph hM_comp hM_lam) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  change dist ((planarSubsetHomeomorph hM_comp hM_lam x : firstTwoProj '' M) : Fin 2 → ℝ)
      ((planarSubsetHomeomorph hM_comp hM_lam y : firstTwoProj '' M) : Fin 2 → ℝ) ≤
    (1 : ℝ≥0) * dist x.1 y.1
  rw [coe_planarSubsetHomeomorph_apply, coe_planarSubsetHomeomorph_apply]
  exact lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_one_firstTwoProj n) x.1 y.1

/-- Conjugate self-homeomorphism induced on `firstTwoProj '' M ⊆ Fin 2 → ℝ` by transporting
`invariantSetHomeomorph T hM_inv` across `planarSubsetHomeomorph`. -/
noncomputable def planarInducedHomeomorph {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    (firstTwoProj '' M) ≃ₜ (firstTwoProj '' M) :=
  inducedImageHomeomorph T hM_inv hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam)

/-- Defining equality for `planarInducedHomeomorph`. -/
theorem planarInducedHomeomorph_def {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    planarInducedHomeomorph T hM_inv hM_comp hM_lam =
      inducedImageHomeomorph T hM_inv hM_comp continuous_firstTwoProj.continuousOn
        (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) := (rfl)

/-- Pointwise evaluation of `planarInducedHomeomorph` on `firstTwoProj x` for `x ∈ M`. -/
@[simp]
theorem coe_planarInducedHomeomorph_apply {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ)
    {x : Fin n → ℝ} (hx : x ∈ M) :
    ((planarInducedHomeomorph T hM_inv hM_comp hM_lam
      ⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ : firstTwoProj '' M) : Fin 2 → ℝ) =
      firstTwoProj (T x) :=
  coe_inducedImageHomeomorph_apply T hM_inv hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) hx

/-- `planarSubsetHomeomorph` is a topological conjugacy from `T|_M` to
`planarInducedHomeomorph`. -/
theorem isTopologicalConjugacy_planarSubsetHomeomorph {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    (planarSubsetHomeomorph hM_comp hM_lam).IsTopologicalConjugacy
      ⇑(invariantSetHomeomorph T hM_inv)
      ⇑(planarInducedHomeomorph T hM_inv hM_comp hM_lam) :=
  isTopologicalConjugacy_compactInjOnHomeomorph T hM_inv hM_comp
    continuous_firstTwoProj.continuousOn (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam)

/-- `invariantSetHomeomorph T hM_inv` and `planarInducedHomeomorph` are topologically conjugate. -/
theorem isTopologicallyConjugate_planarInducedHomeomorph {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    Dynamics.IsTopologicallyConjugate ⇑(invariantSetHomeomorph T hM_inv)
      ⇑(planarInducedHomeomorph T hM_inv hM_comp hM_lam) :=
  isTopologicallyConjugate_invariantSetHomeomorph_inducedImageHomeomorph T hM_inv hM_comp
    continuous_firstTwoProj.continuousOn (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam)

/-- Integer-iterate equivariance of `planarInducedHomeomorph` on `firstTwoProj x` for `x ∈ M`. -/
theorem coe_planarInducedHomeomorph_zpow_apply {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ)
    (k : ℤ) {x : Fin n → ℝ} (hx : x ∈ M) :
    (((planarInducedHomeomorph T hM_inv hM_comp hM_lam ^ k)
      ⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ : firstTwoProj '' M) : Fin 2 → ℝ) =
      firstTwoProj ((T ^ k) x) :=
  coe_inducedImageHomeomorph_zpow_apply T hM_inv hM_comp continuous_firstTwoProj.continuousOn
    (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam) k hx

/-- Induced discrete `ℤ`-dynamical map `φ̃(k, y) = (planarInducedHomeomorph ... ^ k) y` on
`firstTwoProj '' M`. -/
noncomputable def planarDynSystem {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    ℤ → (firstTwoProj '' M) → (firstTwoProj '' M) :=
  homeomorphIntAction (planarInducedHomeomorph T hM_inv hM_comp hM_lam)

/-- Unapplied defining equality for `planarDynSystem`. -/
theorem planarDynSystem_def {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    planarDynSystem T hM_inv hM_comp hM_lam =
      homeomorphIntAction (planarInducedHomeomorph T hM_inv hM_comp hM_lam) := (rfl)

/-- Pointwise evaluation of `planarDynSystem`. -/
@[simp, grind =]
theorem planarDynSystem_apply {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ)
    (k : ℤ) (y : firstTwoProj '' M) :
    planarDynSystem T hM_inv hM_comp hM_lam k y =
      (planarInducedHomeomorph T hM_inv hM_comp hM_lam ^ k) y :=
  homeomorphIntAction_apply (planarInducedHomeomorph T hM_inv hM_comp hM_lam) k y

/-- Additive `ℤ`-action structure on `firstTwoProj '' M` induced by `planarInducedHomeomorph`. -/
@[instance_reducible]
noncomputable def planarIntAddAction {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    AddAction ℤ (firstTwoProj '' M) where
  vadd := homeomorphIntAction (planarInducedHomeomorph T hM_inv hM_comp hM_lam)
  zero_vadd := homeomorphIntAction_zero (planarInducedHomeomorph T hM_inv hM_comp hM_lam)
  add_vadd := homeomorphIntAction_add (planarInducedHomeomorph T hM_inv hM_comp hM_lam)

/-- Complete verification that `(firstTwoProj '' M, ℤ, φ̃)` forms a continuous discrete dynamical
system intertwining `T ^ k` via `firstTwoProj`: joint continuity (`IsContinuousAddAction`),
continuity at each `k : ℤ`, identity `(0 : ℤ) +ᵥ y = y`, additivity
`(k₁ + k₂) +ᵥ y = k₁ +ᵥ (k₂ +ᵥ y)`, and equivariance with `firstTwoProj ((T ^ k) x)`. -/
theorem planar_int_dynamical_system {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    let _ : AddAction ℤ (firstTwoProj '' M) :=
      planarIntAddAction T hM_inv hM_comp hM_lam
    IsContinuousAddAction ℤ (firstTwoProj '' M) ∧
      (∀ k : ℤ, Continuous fun y : firstTwoProj '' M ↦ k +ᵥ y) ∧
      (∀ y : firstTwoProj '' M, (0 : ℤ) +ᵥ y = y) ∧
      (∀ (k₁ k₂ : ℤ) (y : firstTwoProj '' M), (k₁ + k₂) +ᵥ y = k₁ +ᵥ (k₂ +ᵥ y)) ∧
      ∀ (k : ℤ) {x : Fin n → ℝ} (hx : x ∈ M),
        ((k +ᵥ (⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ : firstTwoProj '' M)).1 : Fin 2 → ℝ) =
          firstTwoProj ((T ^ k) x) := by
  let _ : AddAction ℤ (firstTwoProj '' M) := planarIntAddAction T hM_inv hM_comp hM_lam
  have hvadd : ∀ (k : ℤ) (y : firstTwoProj '' M),
      k +ᵥ y = (planarInducedHomeomorph T hM_inv hM_comp hM_lam ^ k) y := fun k y ↦
    homeomorphIntAction_apply (planarInducedHomeomorph T hM_inv hM_comp hM_lam) k y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isContinuousAddAction_iff]
    exact ⟨continuous_homeomorphIntAction (planarInducedHomeomorph T hM_inv hM_comp hM_lam)⟩
  · intro k
    simp_rw [hvadd k]
    exact (planarInducedHomeomorph T hM_inv hM_comp hM_lam ^ k).continuous
  · exact zero_vadd ℤ
  · exact add_vadd
  · intro k x hx
    rw [hvadd]
    exact coe_planarInducedHomeomorph_zpow_apply T hM_inv hM_comp hM_lam k hx

/-- Ambient planar dynamical embedding via Tietze extension: for any homeomorphism `T` of
`Fin n → ℝ` and compact `T`-invariant subset `M` whose pairwise differences lie in
`lambdaSetWith δ`, there exists a global continuous map `Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
intertwining `T` on `M` via `firstTwoProj` such that `T|_M` embeds dynamically into `Φ`. -/
theorem exists_continuous_dynamicalEmbedsIn_plane {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSetWith δ) :
    ∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Continuous Φ ∧
      (∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (T x)) ∧
      Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph T hM_inv) Φ := by
  let S : Set (Fin 2 → ℝ) := firstTwoProj '' M
  have hS_closed : IsClosed S := isClosed_image_firstTwoProj hM_comp
  have he : Topology.IsClosedEmbedding (Subtype.val : S → Fin 2 → ℝ) :=
    hS_closed.isClosedEmbedding_subtypeVal
  let fSub : S ≃ₜ S := planarInducedHomeomorph T hM_inv hM_comp hM_lam
  have hcoord : ∀ k : Fin 2, ∃ g : C(Fin 2 → ℝ, ℝ),
      ∀ y : S, g (y : Fin 2 → ℝ) = (fSub y : Fin 2 → ℝ) k := by
    intro k
    let fk : C(S, ℝ) :=
      ⟨fun y ↦ (fSub y : Fin 2 → ℝ) k,
        (continuous_apply k).comp (continuous_subtype_val.comp fSub.continuous)⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he fk
    exact ⟨g, fun y ↦ ContinuousMap.congr_fun hg y⟩
  choose g hg using hcoord
  let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z k ↦ g k z
  have hΦ_cont : Continuous Φ := continuous_pi fun k ↦ (g k).continuous
  have hΦ_eq : ∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (T x) := by
    intro x hx
    ext k
    change g k (⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩ : S).1 = firstTwoProj (T x) k
    rw [hg k ⟨firstTwoProj x, ⟨x, hx, rfl⟩⟩]
    exact congrFun (coe_planarInducedHomeomorph_apply T hM_inv hM_comp hM_lam hx) k
  refine ⟨Φ, hΦ_cont, hΦ_eq, ?_⟩
  exact dynamicalEmbedsIn_of_injOn_compact_invariant T hM_inv hM_comp
    continuous_firstTwoProj.continuousOn (injOn_firstTwoProj_of_sub_mem_lambdaSetWith hM_lam)
    fun x hx ↦ (hΦ_eq x hx).symm

/-- Specialization of `exists_continuous_dynamicalEmbedsIn_plane` to `lambdaSet`. -/
theorem exists_continuous_dynamicalEmbedsIn_plane_of_lambdaSet {n : ℕ} [NeZero n]
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M)
    (hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSet) :
    ∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      Continuous Φ ∧
      (∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (T x)) ∧
      Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph T hM_inv) Φ :=
  exists_continuous_dynamicalEmbedsIn_plane (δ := feedbackSign) T hM_inv hM_comp
    fun x hx y hy hne ↦ by
      rw [lambdaSetWith_feedbackSign]
      exact hM_lam x hx y hy hne

/-- Any map `Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)` intertwining `T` on `M` via `firstTwoProj` preserves
`firstTwoProj '' M` identically when `T '' M = M`. -/
theorem image_firstTwoProj_eq_of_intertwine {n : ℕ}
    (T : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {M : Set (Fin n → ℝ)} (hM_inv : ⇑T '' M = M)
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (T x)) :
    Φ '' (firstTwoProj '' M) = firstTwoProj '' M := by
  rw [Set.image_image, Set.image_congr hΦ, ← Set.image_image, hM_inv]

end PlanarDynamicalEmbedding

/-! ### Sharpness and `Fin 3` non-vacuity witnesses -/

section Witnesses

/-- `firstTwoProj` is not globally injective on `Fin 3 → ℝ`, confirming that the pairwise
`lambdaSetWith` hypothesis in `injOn_firstTwoProj_of_sub_mem_lambdaSetWith` is essential. -/
theorem not_injective_firstTwoProj_three :
    ¬ Function.Injective (firstTwoProj (n := 3)) := by
  intro hinj
  have heq : firstTwoProj (![0, 0, 1] : Fin 3 → ℝ) = firstTwoProj (0 : Fin 3 → ℝ) := by
    rw [firstTwoProj_eq_vec2 (by decide), firstTwoProj_zero]
    ext k
    fin_cases k <;> rfl
  have h := congrFun (hinj heq) 2
  norm_num at h

private def witnessVec3 : Fin 3 → ℝ := ![0, 1, 1]

private lemma witnessVec3_sub_neg_mem_lambdaSet :
    witnessVec3 - (-witnessVec3) ∈ lambdaSet (n := 3) := by
  rw [mem_lambdaSet_iff]
  intro i hi
  fin_cases i
  · change feedbackSign (0 : Fin 3) * feedbackSign (ODE.cyclicNext (0 : Fin 3)) *
        (witnessVec3 - -witnessVec3) (ODE.cyclicNext (0 : Fin 3)) *
        (witnessVec3 - -witnessVec3) (ODE.cyclicPrev (0 : Fin 3)) < 0
    have hnext : ODE.cyclicNext (0 : Fin 3) = 1 := by decide
    have hprev : ODE.cyclicPrev (0 : Fin 3) = 2 := by decide
    have hf1 : feedbackSign (1 : Fin 3) = 1 := feedbackSign_of_ne_zero (by decide)
    rw [hnext, hprev, feedbackSign_zero, hf1]
    norm_num [witnessVec3]
  · simp [witnessVec3] at hi
  · simp [witnessVec3] at hi

/-- Concrete non-vacuity witness on `Fin 3 → ℝ`: a nontrivial compact invariant period-`2` subset
`M = {![0, 1, 1], ![0, -1, -1]}` under negation `T(x) = -x` whose pairwise differences lie in
`lambdaSet \ nonZeroSet` and embed dynamically into `Fin 2 → ℝ`. -/
theorem exists_fin3_planar_embedding_witness :
    ∃ (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (M : Set (Fin 3 → ℝ)) (hM_inv : ⇑T '' M = M),
      M.Nontrivial ∧
      (∀ x ∈ M, T x ≠ x) ∧
      IsCompact M ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSet ∧ x - y ∉ nonZeroSet) ∧
      ∃ Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ),
        Continuous Φ ∧
        (∀ x ∈ M, Φ (firstTwoProj x) = firstTwoProj (T x)) ∧
        Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph T hM_inv) Φ := by
  let T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := Homeomorph.neg (Fin 3 → ℝ)
  let M : Set (Fin 3 → ℝ) := {witnessVec3, -witnessVec3}
  have hp_ne : witnessVec3 ≠ -witnessVec3 := by
    intro h
    have h1 : (1 : ℝ) = -1 := by simpa [witnessVec3] using congrFun h 1
    norm_num at h1
  have hT_apply : ∀ w : Fin 3 → ℝ, T w = -w := fun _ ↦ rfl
  have hM_inv : ⇑T '' M = M := by
    ext z
    simp only [M, hT_apply, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl (neg_neg witnessVec3)
    · rintro (rfl | rfl)
      · exact ⟨-witnessVec3, Or.inr rfl, neg_neg witnessVec3⟩
      · exact ⟨witnessVec3, Or.inl rfl, rfl⟩
  have hM_comp : IsCompact M :=
    (Set.finite_singleton (-witnessVec3) |>.insert witnessVec3).isCompact
  have hM_lam : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x - y ∈ lambdaSet ∧ x - y ∉ nonZeroSet := by
    intro x hx y hy hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨witnessVec3_sub_neg_mem_lambdaSet, fun hnz ↦ mem_nonZeroSet_iff.mp hnz 0 ?_⟩
      simp [witnessVec3]
    · refine ⟨?_, fun hnz ↦ mem_nonZeroSet_iff.mp hnz 0 ?_⟩
      · have heq : -witnessVec3 - witnessVec3 = -(witnessVec3 - -witnessVec3) := by abel
        rw [heq, ← lambdaSetWith_feedbackSign, mem_lambdaSetWith_neg_iff,
          lambdaSetWith_feedbackSign]
        exact witnessVec3_sub_neg_mem_lambdaSet
      · simp [witnessVec3]
    · exact absurd rfl hne
  refine ⟨T, M, hM_inv, ⟨witnessVec3, Or.inl rfl, -witnessVec3, Or.inr rfl, hp_ne⟩, ?_,
    hM_comp, hM_lam, ?_⟩
  · intro x hx heq
    rcases hx with rfl | rfl
    · exact hp_ne heq.symm
    · rw [hT_apply, neg_neg] at heq
      exact hp_ne heq
  · exact exists_continuous_dynamicalEmbedsIn_plane_of_lambdaSet T hM_inv hM_comp
      fun x hx y hy hne ↦ (hM_lam x hx y hy hne).1

end Witnesses

end Papers.arxiv_2401_08137
