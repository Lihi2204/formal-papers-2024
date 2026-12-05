module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07317.LimitOps
public import Papers.arxiv_2401_07317.FormsAndDeterminants
public import Papers.arxiv_2401_07317.IdempotentSpaces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Generalized Norms, Limit Ultrametric Spaces, and Ultrametric Balls

Formalizes Sections 2.2–2.3 (`lines 936–1240`, plus the Proposition at `line 931`) of
`main.tex` (`arXiv:2401.07317v1`) strictly inside
`namespace Papers.arxiv_2401_07317` under standard Lean axioms.

## Main declarations

* `phiNorm`, `phiNorm_eq_zero_iff`, `phiNorm_smul`, `phiNorm_vecPhiAdd_le`, `tendsto_phiNorm_norm`,
  `norm_vecBoxplus_le`.
* `boxDist`, `phiDist`, `phiDist_triangle_phiAdd`, `phiDist_triangle`, `tendsto_phiDist_boxDist`.
* `BoxplusSpace`, `toBoxplusSpace`, `ofBoxplusSpace`, `instMetricSpaceBoxplusSpace`,
  `instIsUltrametricDistBoxplusSpace`, `isUltrametricDist_boxplus_subspace`.
* `FConverges`, `nonzeroIndices`, `fConverges_coords`, `fConverges_iff_coords`.
* `maslovAbs`, `maslovBoxminus`, `maslovBoxDist`, `maslovBarDist`, `maslovToWithBot`,
  `MaslovBoxplusSpace`, `instMetricSpaceMaslovBoxplusSpace`,
  `instIsUltrametricDistMaslovBoxplusSpace`, `isUltrametricDist_maslov_subspace`.
* `IsIdempotentSymmSubspace.isIdempotentSymmConvex`, `absCoordMap`, `absLevels`, `diffIndices`,
  `boxDist_eq_max_sup'_diffIndices`, `mem_boxClosedBall_iff`, `geomBall`,
  `isClosed_boxClosedBall`, `isIdempotentSymmConvex_boxClosedBall`.
* `boxDist_eq_max_of_mem_boxSegment`, `multidec_of_union`, `multidec`,
  `boxDist_eq_of_eq_neg_mem_boxSegment`.

## Source correspondence

- `line 931`: `IsIdempotentSymmSubspace.isIdempotentSymmConvex`.
- `lines 936–961`: `phiNorm` and its basic properties, `tendsto_phiNorm_norm`, `norm_vecBoxplus_le`.
- `lines 964–996`: `boxDist`, `phiDist`, `tendsto_phiDist_boxDist`, `BoxplusSpace`,
  `isUltrametricDist_boxplus_subspace`.
- `lines 998–1006`: `FConverges`, `nonzeroIndices`, `fConverges_coords`.
- `lines 1007–1016`: `maslovBoxDist`, `maslovBarDist`, `MaslovBoxplusSpace`,
  `isUltrametricDist_maslov_subspace`.
- `lines 1018–1182`: `absCoordMap`, `absLevels`, `diffIndices`, `mem_boxClosedBall_iff`,
  `geomBall`, `isClosed_boxClosedBall`, `isIdempotentSymmConvex_boxClosedBall`.
- `lines 1188–1240`: `boxDist_eq_max_of_mem_boxSegment`, `multidec_of_union`, `multidec`,
  `boxDist_eq_of_eq_neg_mem_boxSegment`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_07317

/-! ### Generalized `φ_p`-norms and Chebyshev limit inequality -/

section GeneralizedNorm

/-- The `φ_p`-transported Euclidean norm `‖x‖_{φ_p} = φ_p⁻¹(‖φ_p(x)‖₂)` on `Fin n → ℝ`. -/
noncomputable def phiNorm (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  realOddRoot p ‖WithLp.toLp 2 (vecPhi p n x)‖

/-- Definitional unfolding of `phiNorm`. -/
theorem phiNorm_def (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p x = realOddRoot p ‖WithLp.toLp 2 (vecPhi p n x)‖ := rfl

theorem phiNorm_nonneg (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ phiNorm p x :=
  (realOddRoot_nonneg_iff p).mpr (norm_nonneg _)

/-- Squared identity `‖x‖_{φ_p} ^ 2 = φ_p⁻¹(∑ i, (x i ^ 2) ^ (2p + 1))`. -/
theorem phiNorm_sq_eq_phiFinsetSum (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p x ^ 2 = phiFinsetSum p Finset.univ (fun i ↦ x i ^ 2) := by
  rw [phiNorm_def, ← realOddRoot_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
      fun i _ ↦ sq_nonneg _), phiFinsetSum_def]
  refine congrArg (realOddRoot p) (Finset.sum_congr rfl fun i _ ↦ ?_)
  change ‖vecPhi p n x i‖ ^ 2 = realOddPow p (x i ^ 2)
  rw [vecPhi_apply, Real.norm_eq_abs, sq_abs, ← realOddPow_pow]

/-- Square-root formula `‖x‖_{φ_p} = √(φ_p⁻¹(∑ i, (x i ^ 2) ^ (2p + 1)))`. -/
theorem phiNorm_eq_sqrt_phiFinsetSum (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p x = Real.sqrt (phiFinsetSum p Finset.univ (fun i ↦ x i ^ 2)) := by
  rw [← phiNorm_sq_eq_phiFinsetSum, Real.sqrt_sq (phiNorm_nonneg p x)]

@[simp, grind =] theorem phiNorm_zero (p n : ℕ) : phiNorm p (0 : Fin n → ℝ) = 0 := by
  rw [phiNorm_eq_sqrt_phiFinsetSum]; simp [phiFinsetSum_def]

/-- Positive definiteness `‖x‖_{φ_p} = 0 ↔ x = 0`. -/
@[simp, grind =] theorem phiNorm_eq_zero_iff (p : ℕ) {n : ℕ} {x : Fin n → ℝ} :
    phiNorm p x = 0 ↔ x = 0 := by
  rw [phiNorm_def, realOddRoot_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext i; simp⟩
  have hi : (WithLp.toLp 2 (vecPhi p n x)) i = 0 := congrArg (fun v ↦ v i) h
  change realOddPow p (x i) = 0 at hi
  exact (realOddPow_eq_zero_iff p).mp hi

/-- Absolute homogeneity `‖α • x‖_{φ_p} = |α| * ‖x‖_{φ_p}`. -/
theorem phiNorm_smul (p : ℕ) {n : ℕ} (α : ℝ) (x : Fin n → ℝ) :
    phiNorm p (α • x) = |α| * phiNorm p x := by
  rw [phiNorm_def, phiNorm_def, vecPhi_smul_eq]
  change realOddRoot p ‖realOddPow p α • WithLp.toLp 2 (vecPhi p n x)‖ = _
  rw [norm_smul, Real.norm_eq_abs, realOddRoot_mul, abs_realOddPow, realOddRoot_realOddPow]

@[simp, grind =] theorem phiNorm_neg (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p (-x) = phiNorm p x := by simpa using phiNorm_smul p (-1) x

theorem phiNorm_abs (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p (fun i ↦ |x i|) = phiNorm p x := by
  simp only [phiNorm_eq_sqrt_phiFinsetSum, sq_abs]

/-- Transported triangle inequality `‖x ⊕_p y‖_{φ_p} ≤ ‖x‖_{φ_p} ⊕_p ‖y‖_{φ_p}`. -/
theorem phiNorm_vecPhiAdd_le (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiNorm p (vecPhiAdd p x y) ≤ phiAdd p (phiNorm p x) (phiNorm p y) := by
  rw [phiNorm_def, phiAdd_def, phiNorm_def, phiNorm_def, realOddPow_realOddRoot,
    realOddPow_realOddRoot, realOddRoot_le_realOddRoot_iff, vecPhi_add]
  exact norm_add_le (WithLp.toLp 2 (vecPhi p n x)) (WithLp.toLp 2 (vecPhi p n y))

private lemma pow_add_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {k : ℕ}, 1 ≤ k → a ^ k + b ^ k ≤ (a + b) ^ k
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_pow_le_add_pow ha hb (k := k + 1) (by omega)
    have h1 : (a + b) * (a ^ (k + 1) + b ^ (k + 1)) ≤ (a + b) ^ (k + 2) :=
      (mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)).trans_eq (by ring)
    have h2 : 0 ≤ b * a ^ (k + 1) := mul_nonneg hb (pow_nonneg ha _)
    have h3 : 0 ≤ a * b ^ (k + 1) := mul_nonneg ha (pow_nonneg hb _)
    have h4 : (a + b) * (a ^ (k + 1) + b ^ (k + 1)) =
        a ^ (k + 2) + b ^ (k + 2) + b * a ^ (k + 1) + a * b ^ (k + 1) := by ring
    linarith

/-- For nonnegative reals `a, b`, `phiAdd p a b ≤ a + b`. -/
theorem phiAdd_le_add_of_nonneg (p : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiAdd p a b ≤ a + b := by
  rw [phiAdd_def, ← realOddRoot_realOddPow p (a + b), realOddRoot_le_realOddRoot_iff]
  simpa only [realOddPow_def] using pow_add_pow_le_add_pow ha hb (by omega)

private lemma tendsto_realOddRoot_const_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ realOddRoot p c) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := (tendsto_const_nhds (x := c)).rpow hexp (Or.inl hc.ne')
  rw [Real.rpow_zero] at hrpow
  exact hrpow.congr fun p ↦ (realOddRoot_of_nonneg hc.le).symm

theorem norm_le_phiNorm (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ phiNorm p x := by
  refine (pi_norm_le_iff_of_nonneg (phiNorm_nonneg p x)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, ← realOddRoot_realOddPow p |x i|, phiNorm_def,
    realOddRoot_le_realOddRoot_iff, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq ((realOddPow_nonneg_iff p).mpr (abs_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(WithLp.toLp 2 (vecPhi p n x)) j‖)
    (Finset.mem_univ i)).trans_eq' (by
    change |vecPhi p n x i| ^ 2 = (realOddPow p |x i|) ^ 2
    rw [vecPhi_apply, abs_realOddPow])

theorem phiNorm_le_realOddRoot_mul_norm (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    phiNorm p x ≤ realOddRoot p (Real.sqrt n) * ‖x‖ := by
  rw [phiNorm_def, ← realOddRoot_realOddPow p ‖x‖, ← realOddRoot_mul,
    realOddRoot_le_realOddRoot_iff, EuclideanSpace.norm_eq,
    show Real.sqrt n * realOddPow p ‖x‖ = Real.sqrt ((n : ℝ) * (realOddPow p ‖x‖) ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq ((realOddPow_nonneg_iff p).mpr (norm_nonneg x))]]
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  change ‖vecPhi p n x i‖ ^ 2 ≤ realOddPow p ‖x‖ ^ 2
  rw [vecPhi_apply, Real.norm_eq_abs, abs_realOddPow]
  exact pow_le_pow_left₀ ((realOddPow_nonneg_iff p).mpr (abs_nonneg _))
    ((realOddPow_le_realOddPow_iff p).mpr
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)) 2

/-- Sequence convergence of `‖u_p‖_{φ_p}` to `‖u₀‖` whenever `u_p → u₀`. -/
theorem tendsto_phiNorm_of_tendsto {n : ℕ} {u : ℕ → Fin n → ℝ} {u₀ : Fin n → ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun p ↦ phiNorm p (u p)) atTop (𝓝 ‖u₀‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : u₀ = 0 := Subsingleton.elim u₀ 0
    have hn0 : ‖(0 : Fin 0 → ℝ)‖ = 0 := norm_zero
    rw [hzero, hn0]
    exact tendsto_const_nhds.congr fun p ↦ by rw [Subsingleton.elim (u p) 0, phiNorm_zero]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu.norm ?_
      (fun p ↦ norm_le_phiNorm p (u p)) (fun p ↦ phiNorm_le_realOddRoot_mul_norm p (u p))
    simpa only [one_mul] using
      (tendsto_realOddRoot_const_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mul hu.norm

/-- Convergence of the `φ_p`-norm `‖x‖_{φ_p}` to the Chebyshev norm `‖x‖`. -/
theorem tendsto_phiNorm_norm {n : ℕ} (x : Fin n → ℝ) :
    Tendsto (fun p ↦ phiNorm p x) atTop (𝓝 ‖x‖) := by
  have hlim := tendsto_phiFinsetSum_fsum Finset.univ (fun i ↦ x i ^ 2)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hbox : fsum Finset.univ (fun i ↦ x i ^ 2) = boxInner x x := by
    rw [boxInner_def]; exact fsum_congr fun i _ ↦ sq (x i)
  rw [hbox, sqrt_boxInner_self] at hsqrt
  exact hsqrt.congr fun p ↦ (phiNorm_eq_sqrt_phiFinsetSum p x).symm

/-- Ultrametric-type bound `‖x ⊞ y‖ ≤ max ‖x‖ ‖y‖` for the Chebyshev norm. -/
theorem norm_vecBoxplus_le {n : ℕ} (x y : Fin n → ℝ) :
    ‖vecBoxplus x y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, vecBoxplus_apply]
  exact ((abs_boxplus_le (x i) (y i)).trans_eq
    (boxplus_of_nonneg (abs_nonneg (x i)) (abs_nonneg (y i)))).trans
    (max_le_max (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i))

end GeneralizedNorm

/-! ### Limit ultrametric `boxDist`, `phiDist`, `BoxplusSpace`, and subspaces -/

section BoxplusMetric

/-- The limit ultrametric distance `d_⊞(x, y) = ‖x ⊟ y‖ = max_i |x_i ⊟ y_i|` on `Fin n → ℝ`. -/
noncomputable def boxDist {n : ℕ} (x y : Fin n → ℝ) : ℝ := ‖vecBoxminus x y‖

theorem boxDist_def {n : ℕ} (x y : Fin n → ℝ) : boxDist x y = ‖vecBoxminus x y‖ := rfl

theorem boxDist_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ boxDist x y := norm_nonneg _

@[simp, grind =] theorem boxDist_self {n : ℕ} (x : Fin n → ℝ) : boxDist x x = 0 := by
  rw [boxDist_def, show vecBoxminus x x = 0 from funext fun i ↦ by simp, norm_zero]

theorem boxDist_comm {n : ℕ} (x y : Fin n → ℝ) : boxDist x y = boxDist y x := by
  rw [boxDist_def, boxDist_def, show vecBoxminus y x = -vecBoxminus x y from funext fun i ↦ by
    rw [Pi.neg_apply, vecBoxminus_apply, vecBoxminus_apply, boxminus_def, boxminus_def,
      neg_boxplus, neg_neg, boxplus_comm], norm_neg]

@[simp, grind =] theorem boxDist_eq_zero_iff {n : ℕ} {x y : Fin n → ℝ} :
    boxDist x y = 0 ↔ x = y := by
  rw [boxDist_def, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ funext fun i ↦ by simp⟩
  exact boxminus_eq_zero_iff.mp (congrArg (fun v ↦ v i) h)

theorem abs_boxminus_le_boxDist {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    |boxminus (x i) (y i)| ≤ boxDist x y := by
  simpa [boxDist_def, Real.norm_eq_abs, vecBoxminus_apply] using
    norm_le_pi_norm (vecBoxminus x y) i

theorem boxDist_le_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    boxDist x y ≤ r ↔ ∀ i : Fin n, |boxminus (x i) (y i)| ≤ r := by
  simpa [boxDist_def, Real.norm_eq_abs, vecBoxminus_apply] using
    pi_norm_le_iff_of_nonneg (x := vecBoxminus x y) hr

theorem boxDist_lt_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    boxDist x y < r ↔ ∀ i : Fin n, |boxminus (x i) (y i)| < r := by
  simpa [boxDist_def, Real.norm_eq_abs, vecBoxminus_apply] using
    pi_norm_lt_iff (x := vecBoxminus x y) hr

theorem boxDist_eq_sup' {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    boxDist x y = (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ |boxminus (x i) (y i)|) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun i _ ↦ abs_boxminus_le_boxDist x y i)
  exact (boxDist_le_iff (le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun i ↦ |boxminus (x i) (y i)|) hne.choose_spec))).mpr
    fun i ↦ Finset.le_sup' (f := fun i ↦ |boxminus (x i) (y i)|) (Finset.mem_univ i)

/-- The `φ_p`-metric `d_{φ_p}(x, y) = ‖x ⊖_p y‖_{φ_p}` on `Fin n → ℝ`. -/
noncomputable def phiDist (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  phiNorm p (vecPhiSub p x y)

theorem phiDist_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    phiDist p x y = phiNorm p (vecPhiSub p x y) := rfl

theorem phiDist_nonneg (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ phiDist p x y :=
  phiNorm_nonneg p _

@[simp, grind =] theorem phiDist_self (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : phiDist p x x = 0 := by
  rw [phiDist_def, show vecPhiSub p x x = 0 from funext fun i ↦ by simp, phiNorm_zero]

theorem phiDist_comm (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : phiDist p x y = phiDist p y x := by
  rw [phiDist_def, phiDist_def, show vecPhiSub p y x = -vecPhiSub p x y from funext fun i ↦ by
    apply realOddPow_injective p
    simp only [Pi.neg_apply, vecPhiSub_apply, phiSub_eq, realOddPow_neg, realOddPow_realOddRoot]
    ring, phiNorm_neg]

@[simp, grind =] theorem phiDist_eq_zero_iff (p : ℕ) {n : ℕ} {x y : Fin n → ℝ} :
    phiDist p x y = 0 ↔ x = y := by
  rw [phiDist_def, phiNorm_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ funext fun i ↦ by simp⟩
  exact (phiSub_eq_zero_iff p).mp (congrArg (fun v ↦ v i) h)

/-- Transported triangle inequality `d_{φ_p}(x, y) ≤ d_{φ_p}(x, z) ⊕_p d_{φ_p}(z, y)`. -/
theorem phiDist_triangle_phiAdd (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiDist p x y ≤ phiAdd p (phiDist p x z) (phiDist p z y) := by
  rw [phiDist_def, phiDist_def, phiDist_def, show vecPhiSub p x y =
      vecPhiAdd p (vecPhiSub p x z) (vecPhiSub p z y) from funext fun i ↦ by
    apply realOddPow_injective p
    simp only [vecPhiSub_apply, vecPhiAdd_apply, realOddPow_phiAdd, phiSub_eq,
      realOddPow_realOddRoot]
    ring]
  exact phiNorm_vecPhiAdd_le p _ _

/-- Standard metric triangle inequality for `d_{φ_p}`. -/
theorem phiDist_triangle (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    phiDist p x y ≤ phiDist p x z + phiDist p z y :=
  (phiDist_triangle_phiAdd p x y z).trans
    (phiAdd_le_add_of_nonneg p (phiDist_nonneg p x z) (phiDist_nonneg p z y))

/-- Convergence of `d_{φ_p}(x, y)` to `d_⊞(x, y)` as `p → ∞`. -/
theorem tendsto_phiDist_boxDist {n : ℕ} (x y : Fin n → ℝ) :
    Tendsto (fun p ↦ phiDist p x y) atTop (𝓝 (boxDist x y)) :=
  tendsto_phiNorm_of_tendsto (tendsto_vecPhiSub_vecBoxminus x y)

private lemma phiAdd_between_max {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ phiAdd p a b ∧ phiAdd p a b ≤ realOddRoot p 2 * max a b := by
  constructor
  · rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), realOddRoot_le_realOddRoot_iff]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [(realOddPow_nonneg_iff p).mpr ha]
    · rw [max_eq_left hba]; linarith [(realOddPow_nonneg_iff p).mpr hb]
  · rw [phiAdd_def, ← realOddRoot_realOddPow p (max a b), ← realOddRoot_mul,
      realOddRoot_le_realOddRoot_iff]
    linarith [(realOddPow_le_realOddPow_iff p).mpr (le_max_left a b),
      (realOddPow_le_realOddPow_iff p).mpr (le_max_right a b)]

/-- Ultrametric inequality `d_⊞(x, y) ≤ max (d_⊞(x, z)) (d_⊞(z, y))` derived in the limit. -/
theorem boxDist_triangle_max {n : ℕ} (x y z : Fin n → ℝ) :
    boxDist x y ≤ max (boxDist x z) (boxDist z y) := by
  have hmax : Tendsto (fun p ↦ max (phiDist p x z) (phiDist p z y)) atTop
      (𝓝 (max (boxDist x z) (boxDist z y))) :=
    (tendsto_phiDist_boxDist x z).sup_nhds (tendsto_phiDist_boxDist z y)
  have hphi : Tendsto (fun p ↦ phiAdd p (phiDist p x z) (phiDist p z y)) atTop
      (𝓝 (max (boxDist x z) (boxDist z y))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax ?_
      (fun p ↦ (phiAdd_between_max (phiDist_nonneg p x z) (phiDist_nonneg p z y)).1)
      (fun p ↦ (phiAdd_between_max (phiDist_nonneg p x z) (phiDist_nonneg p z y)).2)
    simpa only [one_mul] using (tendsto_realOddRoot_const_one two_pos).mul hmax
  exact le_of_tendsto_of_tendsto (tendsto_phiDist_boxDist x y) hphi
    (Eventually.of_forall fun p ↦ phiDist_triangle_phiAdd p x y z)

theorem boxDist_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    boxDist x y ≤ boxDist x z + boxDist z y :=
  (boxDist_triangle_max x y z).trans
    (max_le (le_add_of_nonneg_right (boxDist_nonneg z y))
      (le_add_of_nonneg_left (boxDist_nonneg x z)))

/-- Collected ultrametric properties `(1)`–`(3)` for `boxDist` on `Fin n → ℝ`. -/
theorem boxDist_ultrametric_props {n : ℕ} (x y z : Fin n → ℝ) :
    boxDist x y = boxDist y x ∧ (boxDist x y = 0 ↔ x = y) ∧
      boxDist x y ≤ max (boxDist x z) (boxDist z y) :=
  ⟨boxDist_comm x y, boxDist_eq_zero_iff, boxDist_triangle_max x y z⟩

/-- Canonical wrapper around `Fin n → ℝ` endowed with the `d_⊞` ultrametric structure, kept
distinct from the Chebyshev norm metric space on `Fin n → ℝ`. -/
@[ext]
structure BoxplusSpace (n : ℕ) where
  ofFun ::
  /-- Underlying coordinate vector in `Fin n → ℝ`. -/
  toFun : Fin n → ℝ

/-- Equivalence identifying `Fin n → ℝ` with `BoxplusSpace n`. -/
def toBoxplusSpace {n : ℕ} : (Fin n → ℝ) ≃ BoxplusSpace n where
  toFun := BoxplusSpace.ofFun
  invFun := BoxplusSpace.toFun
  left_inv _ := rfl
  right_inv _ := rfl

theorem toBoxplusSpace_def {n : ℕ} (x : Fin n → ℝ) :
    toBoxplusSpace x = BoxplusSpace.ofFun x := rfl

@[simp, grind =] theorem toBoxplusSpace_apply {n : ℕ} (x : Fin n → ℝ) :
    (toBoxplusSpace x).toFun = x := rfl

/-- Inverse equivalence from `BoxplusSpace n` to `Fin n → ℝ`. -/
def ofBoxplusSpace {n : ℕ} : BoxplusSpace n ≃ (Fin n → ℝ) := toBoxplusSpace.symm

theorem ofBoxplusSpace_def {n : ℕ} : (ofBoxplusSpace : BoxplusSpace n ≃ (Fin n → ℝ)) =
    toBoxplusSpace.symm := rfl

@[simp, grind =] theorem ofBoxplusSpace_apply {n : ℕ} (x : BoxplusSpace n) :
    ofBoxplusSpace x = x.toFun := rfl

@[simp, grind =] theorem ofBoxplusSpace_toBoxplusSpace {n : ℕ} (x : Fin n → ℝ) :
    ofBoxplusSpace (toBoxplusSpace x) = x := rfl

@[simp, grind =] theorem toBoxplusSpace_toFun {n : ℕ} (x : BoxplusSpace n) :
    toBoxplusSpace x.toFun = x := rfl

theorem toBoxplusSpace_ofBoxplusSpace {n : ℕ} (x : BoxplusSpace n) :
    toBoxplusSpace (ofBoxplusSpace x) = x := rfl

noncomputable instance instMetricSpaceBoxplusSpace (n : ℕ) : MetricSpace (BoxplusSpace n) where
  dist x y := boxDist x.toFun y.toFun
  dist_self x := boxDist_self x.toFun
  dist_comm x y := boxDist_comm x.toFun y.toFun
  dist_triangle x y z := boxDist_triangle x.toFun z.toFun y.toFun
  eq_of_dist_eq_zero h := BoxplusSpace.ext (boxDist_eq_zero_iff.mp h)

@[simp, grind =] theorem boxplusSpace_dist_eq {n : ℕ} (x y : BoxplusSpace n) :
    dist x y = boxDist x.toFun y.toFun := rfl

instance instIsUltrametricDistBoxplusSpace (n : ℕ) : IsUltrametricDist (BoxplusSpace n) :=
  ⟨fun x y z ↦ boxDist_triangle_max x.toFun z.toFun y.toFun⟩

theorem mem_boxplusClosedBall_iff {n : ℕ} (x z : Fin n → ℝ) (α : ℝ) :
    toBoxplusSpace z ∈ Metric.closedBall (toBoxplusSpace x) α ↔ boxDist x z ≤ α := by
  rw [Metric.mem_closedBall, boxplusSpace_dist_eq, toBoxplusSpace_apply, toBoxplusSpace_apply,
    boxDist_comm]

theorem mem_boxplusBall_iff {n : ℕ} (x z : Fin n → ℝ) (r : ℝ) :
    toBoxplusSpace z ∈ Metric.ball (toBoxplusSpace x) r ↔ boxDist x z < r := by
  rw [Metric.mem_ball, boxplusSpace_dist_eq, toBoxplusSpace_apply, toBoxplusSpace_apply,
    boxDist_comm]

theorem mem_image_ofBoxplusSpace_closedBall {n : ℕ} (x z : Fin n → ℝ) (α : ℝ) :
    z ∈ ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α ↔ boxDist x z ≤ α :=
  ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by simpa [Metric.mem_closedBall, boxDist_comm] using hw,
    fun hz ↦ ⟨toBoxplusSpace z, (mem_boxplusClosedBall_iff x z α).mpr hz, rfl⟩⟩

theorem mem_image_ofBoxplusSpace_ball {n : ℕ} (x z : Fin n → ℝ) (r : ℝ) :
    z ∈ ofBoxplusSpace '' Metric.ball (toBoxplusSpace x) r ↔ boxDist x z < r :=
  ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by simpa [Metric.mem_ball, boxDist_comm] using hw,
    fun hz ↦ ⟨toBoxplusSpace z, (mem_boxplusBall_iff x z r).mpr hz, rfl⟩⟩

theorem IsIdempotentSymmSubspace.vecBoxminus_mem {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) {x y : Fin n → ℝ} (hx : x ∈ Y) (hy : y ∈ Y) :
    vecBoxminus x y ∈ Y := by
  have hneg : symmNeg ℝ y = -y := by
    rw [symmNeg_def, IdempotentSymmetricSpace.sneg_eq_neg_one_ssmul, real_bneg, real_bone,
      ← symmSmul_def, real_pi_ssmul, neg_one_smul]
  rw [vecBoxminus_eq_vecBoxplus_neg, ← real_pi_sadd, ← hneg]
  exact hY.sadd_mem hx (hY.sneg_mem hy)

/-- Every subset of `BoxplusSpace n` inherits the ultrametric structure. -/
theorem isUltrametricDist_boxplus_set {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsUltrametricDist (toBoxplusSpace '' S) := IsUltrametricDist.subtype _

/-- Any idempotent symmetric subspace `Y ⊆ Fin n → ℝ` is closed under `vecBoxminus` and forms
an ultrametric subspace of `BoxplusSpace n`. -/
theorem isUltrametricDist_boxplus_subspace {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) :
    IsUltrametricDist (toBoxplusSpace '' Y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, vecBoxminus x y ∈ Y) :=
  ⟨IsUltrametricDist.subtype _, fun _ hx _ hy ↦ hY.vecBoxminus_mem hx hy⟩

end BoxplusMetric

/-! ### `ϝ`-convergence and the Maslov ultrametric space -/

section ConvergenceAndMaslov

/-- A sequence `{u_k}` is `ϝ`-convergent to `x` if `toBoxplusSpace (u_k) → toBoxplusSpace x`. -/
def FConverges {n : ℕ} (u : ℕ → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  Tendsto (fun k ↦ toBoxplusSpace (u k)) atTop (𝓝 (toBoxplusSpace x))

theorem fConverges_def {n : ℕ} (u : ℕ → Fin n → ℝ) (x : Fin n → ℝ) :
    FConverges u x ↔ Tendsto (fun k ↦ toBoxplusSpace (u k)) atTop (𝓝 (toBoxplusSpace x)) :=
  Iff.rfl

@[simp, grind =] theorem fConverges_iff_tendsto_boxDist {n : ℕ} (u : ℕ → Fin n → ℝ)
    (x : Fin n → ℝ) : FConverges u x ↔ Tendsto (fun k ↦ boxDist (u k) x) atTop (𝓝 0) := by
  rw [fConverges_def, tendsto_iff_dist_tendsto_zero]; rfl

/-- Support index set `I(x) = {i : Fin n | x i ≠ 0}`. -/
noncomputable def nonzeroIndices {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ x i ≠ 0) (Classical.decPred _) Finset.univ

theorem nonzeroIndices_def {n : ℕ} (x : Fin n → ℝ) :
    nonzeroIndices x = @Finset.filter _ (fun i ↦ x i ≠ 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_nonzeroIndices {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ nonzeroIndices x ↔ x i ≠ 0 := by
  rw [nonzeroIndices_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Coordinatewise behavior of `ϝ`-convergence: nonzero coordinates stabilize in finite time and
zero coordinates converge to `0` in `ℝ`. -/
theorem fConverges_coords {n : ℕ} {u : ℕ → Fin n → ℝ} {x : Fin n → ℝ} (hu : FConverges u x) :
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i ∈ nonzeroIndices x, u k i = x i) ∧
      (∀ i ∉ nonzeroIndices x, Tendsto (fun k ↦ u k i) atTop (𝓝 0)) := by
  rw [fConverges_iff_tendsto_boxDist] at hu
  have hcoord : ∀ i ∈ nonzeroIndices x, ∀ᶠ k in atTop, u k i = x i := fun i hi ↦ by
    have hxi : 0 < |x i| := abs_pos.mpr (mem_nonzeroIndices.mp hi)
    refine (hu.eventually (gt_mem_nhds hxi)).mono fun k hk ↦ ?_
    by_contra hne
    have hge : |x i| ≤ boxDist (u k) x :=
      ((le_max_right |u k i| |x i|).trans_eq (abs_boxminus_eq_max_of_ne hne).symm).trans
        (abs_boxminus_le_boxDist (u k) x i)
    exact hk.not_ge hge
  refine ⟨eventually_atTop.mp ((Filter.eventually_all_finite
    (nonzeroIndices x).finite_toSet).mpr hcoord), fun i hi ↦ ?_⟩
  have hxi0 : x i = 0 := not_ne_iff.mp (by simpa [mem_nonzeroIndices] using hi)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  simpa [Real.norm_eq_abs, hxi0, boxminus_zero] using abs_boxminus_le_boxDist (u k) x i

/-- Full equivalence between `ϝ`-convergence and coordinatewise stabilization/convergence. -/
theorem fConverges_iff_coords {n : ℕ} (u : ℕ → Fin n → ℝ) (x : Fin n → ℝ) :
    FConverges u x ↔
      (∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i ∈ nonzeroIndices x, u k i = x i) ∧
        (∀ i ∉ nonzeroIndices x, Tendsto (fun k ↦ u k i) atTop (𝓝 0)) := by
  refine ⟨fConverges_coords, fun ⟨⟨k₀, hk₀⟩, hzero⟩ ↦ ?_⟩
  rw [fConverges_iff_tendsto_boxDist]
  simp_rw [boxDist_def]
  have hpi : Tendsto (fun k ↦ vecBoxminus (u k) x) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    by_cases hi : i ∈ nonzeroIndices x
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
      simp [vecBoxminus_apply, hk₀ k hk i hi]
    · have hxi0 : x i = 0 := not_ne_iff.mp (by simpa [mem_nonzeroIndices] using hi)
      exact (hzero i hi).congr fun k ↦ by simp [vecBoxminus_apply, hxi0]
  simpa only [norm_zero] using hpi.norm

/-- Maslov absolute value `|γ|_{𝕄̃} = ψ_ln(|ψ_exp(γ)|)`. -/
noncomputable def maslovAbs (γ : MaslovSymm) : MaslovSymm := psiLog |psiExp γ|

theorem maslovAbs_def (γ : MaslovSymm) : maslovAbs γ = psiLog |psiExp γ| := rfl

@[simp, grind =] theorem psiExp_maslovAbs (γ : MaslovSymm) :
    psiExp (maslovAbs γ) = |psiExp γ| := psiExp_psiLog _

/-- Maslov idempotent subtraction `z ⊟̃ w = ψ_ln(ψ_exp(z) ⊟ ψ_exp(w))`. -/
noncomputable def maslovBoxminus (z w : MaslovSymm) : MaslovSymm :=
  psiLog (boxminus (psiExp z) (psiExp w))

theorem maslovBoxminus_def (z w : MaslovSymm) :
    maslovBoxminus z w = psiLog (boxminus (psiExp z) (psiExp w)) := rfl

@[simp, grind =] theorem psiExp_maslovBoxminus (z w : MaslovSymm) :
    psiExp (maslovBoxminus z w) = boxminus (psiExp z) (psiExp w) := psiExp_psiLog _

theorem maslovBoxminus_eq_maslovBoxplus_negate (z w : MaslovSymm) :
    maslovBoxminus z w = maslovBoxplus z (maslovNegate w) := by
  rw [maslovBoxminus_def, boxminus_def, maslovBoxplus_def, maslovNegate_def, psiExp_psiLog]

/-- Maslov distance `d_{⊞̃}(z, w) = ⊞̃_{i} |z_i ⊟̃ w_i|_{𝕄̃}` valued in `𝕄̃` (inside `ℝ ∪ {-∞}`). -/
noncomputable def maslovBoxDist {n : ℕ} (z w : Fin n → MaslovSymm) : MaslovSymm :=
  maslovFsum Finset.univ (fun i ↦ maslovAbs (maslovBoxminus (z i) (w i)))

theorem maslovBoxDist_def {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBoxDist z w =
      maslovFsum Finset.univ (fun i ↦ maslovAbs (maslovBoxminus (z i) (w i))) := rfl

/-- Real-valued Maslov ultrametric `d̄_{⊞̃}(z, w) = ψ_exp(d_{⊞̃}(z, w))`. -/
noncomputable def maslovBarDist {n : ℕ} (z w : Fin n → MaslovSymm) : ℝ :=
  psiExp (maslovBoxDist z w)

theorem maslovBarDist_def {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBarDist z w = psiExp (maslovBoxDist z w) := rfl

/-- Projection of `MaslovSymm` elements onto `WithBot ℝ = ℝ ∪ {-∞}` (accurate on `InMaslovCone`). -/
noncomputable def maslovToWithBot (γ : MaslovSymm) : WithBot ℝ :=
  WithBot.recBotCoe ⊥ (fun w : ℂ ↦ (w.re : WithBot ℝ)) γ.1

theorem maslovToWithBot_def (γ : MaslovSymm) :
    maslovToWithBot γ = WithBot.recBotCoe ⊥ (fun w : ℂ ↦ (w.re : WithBot ℝ)) γ.1 := rfl

@[simp, grind =] theorem maslovToWithBot_zero : maslovToWithBot maslovZero = ⊥ := rfl

@[simp, grind =] theorem maslovToWithBot_pos (r : ℝ) :
    maslovToWithBot (maslovPos r) = (r : WithBot ℝ) := by
  rw [maslovToWithBot_def, maslovPos_coe, WithBot.recBotCoe_coe, Complex.ofReal_re]

/-- Exact identification `d̄_{⊞̃}(z, w) = d_⊞(ψ_exp ∘ z, ψ_exp ∘ w)`. -/
theorem maslovBarDist_eq_boxDist {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBarDist z w = boxDist (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (w i)) := by
  rw [maslovBarDist_def, maslovBoxDist_def, maslovFsum_def, psiExp_psiLog]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : vecBoxminus (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (w i)) = 0 :=
      Subsingleton.elim _ 0
    rw [boxDist_def, hv, norm_zero, Finset.univ_eq_empty, fsum_empty]
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [fsum_of_nonneg hne fun i _ ↦ by rw [psiExp_maslovAbs]; exact abs_nonneg _,
      boxDist_eq_sup' hn]
    exact congrArg (Finset.univ.sup' hne) (funext fun i ↦ by simp)

theorem maslovBoxDist_eq_psiLog_boxDist {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBoxDist z w = psiLog (boxDist (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (w i))) := by
  rw [← maslovBarDist_eq_boxDist, maslovBarDist_def, psiLog_psiExp]

theorem inMaslovCone_maslovBoxDist {n : ℕ} (z w : Fin n → MaslovSymm) :
    InMaslovCone (maslovBoxDist z w) :=
  (inMaslovCone_iff_nonneg _).mpr (by
    rw [← maslovBarDist_def, maslovBarDist_eq_boxDist]; exact boxDist_nonneg _ _)

@[simp, grind =] theorem maslovBoxDist_eq_maslovZero_iff {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBoxDist z w = maslovZero ↔ z = w := by
  rw [maslovBoxDist_eq_psiLog_boxDist]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hb : boxDist (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (w i)) = 0 := by
    have := congrArg psiExp h; simpa using this
  have hfn := congrArg (fun f ↦ f i) (boxDist_eq_zero_iff.mp hb)
  dsimp only at hfn
  rw [← psiLog_psiExp (z i), ← psiLog_psiExp (w i), hfn]

private lemma maslovToWithBot_le_iff_psiExp {a b : MaslovSymm}
    (ha : InMaslovCone a) (hb : InMaslovCone b) :
    maslovToWithBot a ≤ maslovToWithBot b ↔ psiExp a ≤ psiExp b := by
  rcases (inMaslovCone_def a).mp ha with rfl | ⟨r, rfl⟩ <;>
    rcases (inMaslovCone_def b).mp hb with rfl | ⟨s, rfl⟩
  · simp
  · simp [(Real.exp_pos s).le]
  · simp only [maslovToWithBot_pos, maslovToWithBot_zero, le_bot_iff, WithBot.coe_ne_bot,
      psiExp_maslovPos, psiExp_maslovZero, false_iff, not_le]
    exact Real.exp_pos r
  · simp [Real.exp_le_exp]

/-- Ultrametric inequality for the `ℝ ∪ {-∞}`-valued distance `maslovBoxDist`. -/
theorem maslovBoxDist_le_max {n : ℕ} (z t w : Fin n → MaslovSymm) :
    maslovToWithBot (maslovBoxDist z w) ≤
      max (maslovToWithBot (maslovBoxDist z t)) (maslovToWithBot (maslovBoxDist t w)) := by
  have hle := boxDist_triangle_max (fun i ↦ psiExp (z i)) (fun i ↦ psiExp (w i))
    (fun i ↦ psiExp (t i))
  simp only [← maslovBarDist_eq_boxDist, maslovBarDist_def] at hle
  rcases le_max_iff.mp hle with h | h
  · exact le_max_of_le_left ((maslovToWithBot_le_iff_psiExp
      (inMaslovCone_maslovBoxDist _ _) (inMaslovCone_maslovBoxDist _ _)).mpr h)
  · exact le_max_of_le_right ((maslovToWithBot_le_iff_psiExp
      (inMaslovCone_maslovBoxDist _ _) (inMaslovCone_maslovBoxDist _ _)).mpr h)

theorem maslovBarDist_nonneg {n : ℕ} (z w : Fin n → MaslovSymm) : 0 ≤ maslovBarDist z w := by
  rw [maslovBarDist_eq_boxDist]; exact boxDist_nonneg _ _

@[simp, grind =] theorem maslovBarDist_self {n : ℕ} (z : Fin n → MaslovSymm) :
    maslovBarDist z z = 0 := by rw [maslovBarDist_eq_boxDist, boxDist_self]

theorem maslovBarDist_comm {n : ℕ} (z w : Fin n → MaslovSymm) :
    maslovBarDist z w = maslovBarDist w z := by
  rw [maslovBarDist_eq_boxDist, maslovBarDist_eq_boxDist, boxDist_comm]

@[simp, grind =] theorem maslovBarDist_eq_zero_iff {n : ℕ} {z w : Fin n → MaslovSymm} :
    maslovBarDist z w = 0 ↔ z = w := by
  rw [maslovBarDist_eq_boxDist, boxDist_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi := congrArg (fun f ↦ f i) h; dsimp only at hi
  rw [← psiLog_psiExp (z i), ← psiLog_psiExp (w i), hi]

theorem maslovBarDist_triangle_max {n : ℕ} (z t w : Fin n → MaslovSymm) :
    maslovBarDist z w ≤ max (maslovBarDist z t) (maslovBarDist t w) := by
  simp only [maslovBarDist_eq_boxDist]; exact boxDist_triangle_max _ _ _

theorem maslovBarDist_triangle {n : ℕ} (z t w : Fin n → MaslovSymm) :
    maslovBarDist z w ≤ maslovBarDist z t + maslovBarDist t w := by
  simp only [maslovBarDist_eq_boxDist]; exact boxDist_triangle _ _ _

/-- Wrapper around `Fin n → MaslovSymm` carrying the `maslovBarDist` ultrametric space. -/
@[ext]
structure MaslovBoxplusSpace (n : ℕ) where
  ofFun ::
  /-- Underlying coordinate vector in `Fin n → MaslovSymm`. -/
  toFun : Fin n → MaslovSymm

/-- Equivalence identifying `Fin n → MaslovSymm` with `MaslovBoxplusSpace n`. -/
def toMaslovBoxplusSpace {n : ℕ} : (Fin n → MaslovSymm) ≃ MaslovBoxplusSpace n where
  toFun := MaslovBoxplusSpace.ofFun
  invFun := MaslovBoxplusSpace.toFun
  left_inv _ := rfl
  right_inv _ := rfl

theorem toMaslovBoxplusSpace_def {n : ℕ} (z : Fin n → MaslovSymm) :
    toMaslovBoxplusSpace z = MaslovBoxplusSpace.ofFun z := rfl

/-- Inverse equivalence from `MaslovBoxplusSpace n` to `Fin n → MaslovSymm`. -/
def ofMaslovBoxplusSpace {n : ℕ} : MaslovBoxplusSpace n ≃ (Fin n → MaslovSymm) :=
  toMaslovBoxplusSpace.symm

theorem ofMaslovBoxplusSpace_def {n : ℕ} :
    (ofMaslovBoxplusSpace : MaslovBoxplusSpace n ≃ (Fin n → MaslovSymm)) =
      toMaslovBoxplusSpace.symm := rfl

@[simp, grind =] theorem toMaslovBoxplusSpace_apply {n : ℕ} (z : Fin n → MaslovSymm) :
    (toMaslovBoxplusSpace z).toFun = z := rfl

@[simp, grind =] theorem ofMaslovBoxplusSpace_apply {n : ℕ} (z : MaslovBoxplusSpace n) :
    ofMaslovBoxplusSpace z = z.toFun := rfl

@[simp, grind =] theorem toMaslovBoxplusSpace_toFun {n : ℕ} (z : MaslovBoxplusSpace n) :
    toMaslovBoxplusSpace z.toFun = z := rfl

noncomputable instance instMetricSpaceMaslovBoxplusSpace (n : ℕ) :
    MetricSpace (MaslovBoxplusSpace n) where
  dist z w := maslovBarDist z.toFun w.toFun
  dist_self z := maslovBarDist_self z.toFun
  dist_comm z w := maslovBarDist_comm z.toFun w.toFun
  dist_triangle z w t := maslovBarDist_triangle z.toFun w.toFun t.toFun
  eq_of_dist_eq_zero h := MaslovBoxplusSpace.ext (maslovBarDist_eq_zero_iff.mp h)

@[simp, grind =] theorem maslovBoxplusSpace_dist_eq {n : ℕ} (z w : MaslovBoxplusSpace n) :
    dist z w = maslovBarDist z.toFun w.toFun := rfl

instance instIsUltrametricDistMaslovBoxplusSpace (n : ℕ) :
    IsUltrametricDist (MaslovBoxplusSpace n) :=
  ⟨fun z t w ↦ maslovBarDist_triangle_max z.toFun t.toFun w.toFun⟩

theorem IsIdempotentSymmSubspace.maslovBoxminus_mem {n : ℕ} {Z : Set (Fin n → MaslovSymm)}
    (hZ : IsIdempotentSymmSubspace (K := MaslovSymm) Z) {z w : Fin n → MaslovSymm}
    (hz : z ∈ Z) (hw : w ∈ Z) : (fun i ↦ maslovBoxminus (z i) (w i)) ∈ Z := by
  have heq : (fun i ↦ maslovBoxminus (z i) (w i)) = symmAdd MaslovSymm z (symmNeg MaslovSymm w) :=
    funext fun i ↦ by
      rw [pi_sadd_apply, maslov_badd, maslovBoxminus_eq_maslovBoxplus_negate]; rfl
  rw [heq]; exact hZ.sadd_mem hz (hZ.sneg_mem hw)

/-- Any idempotent symmetric subspace `Z ⊆ Fin n → MaslovSymm` is closed under
coordinatewise `maslovBoxminus` and inherits an ultrametric subspace structure. -/
theorem isUltrametricDist_maslov_subspace {n : ℕ} {Z : Set (Fin n → MaslovSymm)}
    (hZ : IsIdempotentSymmSubspace (K := MaslovSymm) Z) :
    IsUltrametricDist (toMaslovBoxplusSpace '' Z) ∧
      (∀ z ∈ Z, ∀ w ∈ Z, (fun i ↦ maslovBoxminus (z i) (w i)) ∈ Z) :=
  ⟨IsUltrametricDist.subtype _, fun _ hz _ hw ↦ hZ.maslovBoxminus_mem hz hw⟩

end ConvergenceAndMaslov

/-! ### Geometry of ultrametric balls and convexity bridge -/

section BallGeometry

/-- Every idempotent symmetric subspace of `Fin n → ℝ` is idempotent symmetric convex. -/
theorem IsIdempotentSymmSubspace.isIdempotentSymmConvex {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsIdempotentSymmSubspace (K := ℝ) Y) : IsIdempotentSymmConvex Y :=
  (IsIdempotentSymmConvex_def Y).mpr (isIdempotentSymmSubspace_boxplus_smul_Icc hY)

/-- Coordinatewise absolute-value map `A_x(i) = |x_i|`. -/
def absCoordMap {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := |x i|

theorem absCoordMap_def {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : absCoordMap x i = |x i| := rfl

/-- Strictly increasing list of distinct values `{|x_i| : i : Fin n}`. -/
noncomputable def absLevels {n : ℕ} (x : Fin n → ℝ) : List ℝ :=
  @Finset.sort _ (@Finset.image _ _ (Classical.decEq ℝ) (absCoordMap x) Finset.univ)
    (· ≤ ·) (Classical.decRel _) _ _ _

theorem absLevels_def {n : ℕ} (x : Fin n → ℝ) : absLevels x =
    @Finset.sort _ (@Finset.image _ _ (Classical.decEq ℝ) (absCoordMap x) Finset.univ)
      (· ≤ ·) (Classical.decRel _) _ _ _ := rfl

/-- Index set `L(x, y) = {i : Fin n | x i ≠ y i}` of coordinates where `x` and `y` differ. -/
noncomputable def diffIndices {n : ℕ} (x y : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun i ↦ x i ≠ y i) (Classical.decPred _) Finset.univ

theorem diffIndices_def {n : ℕ} (x y : Fin n → ℝ) :
    diffIndices x y = @Finset.filter _ (fun i ↦ x i ≠ y i) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_diffIndices {n : ℕ} {x y : Fin n → ℝ} {i : Fin n} :
    i ∈ diffIndices x y ↔ x i ≠ y i := by
  rw [diffIndices_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

theorem diffIndices_nonempty_of_ne {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    (diffIndices x y).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact hxy (funext fun i ↦ by_contra fun hne ↦
    Finset.notMem_empty i (hemp ▸ mem_diffIndices.mpr hne))

/-- Representation of `d_⊞(x, y)` for `x ≠ y` via `diffIndices x y`. -/
theorem boxDist_eq_max_sup'_diffIndices {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y) :
    let L := diffIndices x y
    let hL := diffIndices_nonempty_of_ne hxy
    boxDist x y = max (L.sup' hL (fun i ↦ |x i|)) (L.sup' hL (fun i ↦ |y i|)) := by
  intro L hL; have ⟨i₀, hi₀⟩ := hL
  rw [boxDist_eq_sup' i₀.pos]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le
    (Finset.sup'_le hL _ fun i hi ↦ ?_) (Finset.sup'_le hL _ fun i hi ↦ ?_))
  · by_cases hmem : i ∈ L
    · rw [abs_boxminus_eq_max_of_ne (mem_diffIndices.mp hmem)]
      exact max_le_max (Finset.le_sup' (fun j ↦ |x j|) hmem) (Finset.le_sup' (fun j ↦ |y j|) hmem)
    · have heq : x i = y i := not_ne_iff.mp (by simpa [L, mem_diffIndices] using hmem)
      rw [heq, boxminus_self, abs_zero]
      exact le_max_of_le_left ((abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |x j|) hi₀))
  · exact ((le_max_left |x i| |y i|).trans_eq
      (abs_boxminus_eq_max_of_ne (mem_diffIndices.mp hi)).symm).trans
      (Finset.le_sup' (fun j ↦ |boxminus (x j) (y j)|) (Finset.mem_univ i))
  · exact ((le_max_right |x i| |y i|).trans_eq
      (abs_boxminus_eq_max_of_ne (mem_diffIndices.mp hi)).symm).trans
      (Finset.le_sup' (fun j ↦ |boxminus (x j) (y j)|) (Finset.mem_univ i))

theorem boxDist_eq_sup'_left_of_ne {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y)
    (hle : (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |y i|) ≤
      (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |x i|)) :
    boxDist x y = (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |x i|) := by
  rw [boxDist_eq_max_sup'_diffIndices hxy, max_eq_left hle]

theorem boxDist_eq_sup'_right_of_ne {n : ℕ} {x y : Fin n → ℝ} (hxy : x ≠ y)
    (hle : (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |x i|) ≤
      (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |y i|)) :
    boxDist x y = (diffIndices x y).sup' (diffIndices_nonempty_of_ne hxy) (fun i ↦ |y i|) := by
  rw [boxDist_eq_max_sup'_diffIndices hxy, max_eq_right hle]

/-- Coordinatewise characterization of the closed ultrametric ball `B_⊞(x, α]` for `0 ≤ α`. -/
theorem mem_boxClosedBall_iff {n : ℕ} {x z : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    toBoxplusSpace z ∈ Metric.closedBall (toBoxplusSpace x) α ↔
      ∀ i : Fin n, (|x i| ≤ α → |z i| ≤ α) ∧ (α < |x i| → z i = x i) := by
  rw [mem_boxplusClosedBall_iff, boxDist_le_iff hα]
  refine ⟨fun h i ↦ ⟨fun hxi ↦ ?_, fun hxi ↦ ?_⟩, fun h i ↦ ?_⟩
  · by_cases heq : z i = x i
    · rwa [heq]
    · exact (le_max_right _ _).trans
        ((abs_boxminus_eq_max_of_ne (Ne.symm heq)).symm.trans_le (h i))
  · by_contra hne
    have hge : |x i| ≤ |boxminus (x i) (z i)| :=
      (le_max_left _ _).trans_eq (abs_boxminus_eq_max_of_ne (Ne.symm hne)).symm
    linarith [h i]
  · rcases le_or_gt |x i| α with hle | hlt
    · exact (abs_boxminus_le (x i) (z i)).trans (max_le hle ((h i).1 hle))
    · rw [(h i).2 hlt, boxminus_self, abs_zero]; exact hα

/-- Coordinatewise characterization of the open ultrametric ball `B_⊞(x, r)` for `0 < r`. -/
theorem mem_boxBall_iff {n : ℕ} {x z : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    toBoxplusSpace z ∈ Metric.ball (toBoxplusSpace x) r ↔
      ∀ i : Fin n, (|x i| < r → |z i| < r) ∧ (r ≤ |x i| → z i = x i) := by
  rw [mem_boxplusBall_iff, boxDist_lt_iff hr]
  refine ⟨fun h i ↦ ⟨fun hxi ↦ ?_, fun hxi ↦ ?_⟩, fun h i ↦ ?_⟩
  · by_cases heq : z i = x i
    · rwa [heq]
    · exact (le_max_right _ _).trans_lt
        ((abs_boxminus_eq_max_of_ne (Ne.symm heq)).symm.trans_lt (h i))
  · by_contra hne
    have hge : |x i| ≤ |boxminus (x i) (z i)| :=
      (le_max_left _ _).trans_eq (abs_boxminus_eq_max_of_ne (Ne.symm hne)).symm
    linarith [h i]
  · rcases lt_or_ge |x i| r with hlt | hge
    · exact (abs_boxminus_le (x i) (z i)).trans_lt (max_lt hlt ((h i).1 hlt))
    · rw [(h i).2 hge, boxminus_self, abs_zero]; exact hr

theorem sortedLT_absLevels {n : ℕ} (x : Fin n → ℝ) : (absLevels x).SortedLT := by
  classical
  rw [absLevels_def]
  convert Finset.sortedLT_sort (Finset.univ.image (absCoordMap x))

@[simp, grind =] theorem mem_absLevels_iff {n : ℕ} {x : Fin n → ℝ} {a : ℝ} :
    a ∈ absLevels x ↔ ∃ i : Fin n, |x i| = a := by
  classical
  rw [absLevels_def]
  convert (Finset.mem_sort (α := ℝ) (· ≤ ·)).trans Finset.mem_image using 1
  simp [absCoordMap_def]

theorem absLevels_nonneg {n : ℕ} {x : Fin n → ℝ} {a : ℝ} (ha : a ∈ absLevels x) : 0 ≤ a := by
  obtain ⟨i, rfl⟩ := mem_absLevels_iff.mp ha; exact abs_nonneg (x i)

theorem absLevels_length_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : 0 < (absLevels x).length := by
  classical
  rw [absLevels_def, show @Finset.sort _ (@Finset.image _ _ (Classical.decEq ℝ) (absCoordMap x)
      Finset.univ) (· ≤ ·) (Classical.decRel _) _ _ _ =
      (Finset.univ.image (absCoordMap x)).sort (· ≤ ·) by convert rfl,
    Finset.length_sort, Finset.card_pos]
  exact ⟨|x ⟨0, hn⟩|, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

theorem absLevels_zero_of_pos {n : ℕ} (hn : 0 < n) : absLevels (0 : Fin n → ℝ) = [0] := by
  classical
  have himg : Finset.univ.image (absCoordMap (0 : Fin n → ℝ)) = ({0} : Finset ℝ) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, absCoordMap_def, Pi.zero_apply,
      abs_zero, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, hn⟩, h.symm⟩⟩
  rw [absLevels_def, show @Finset.sort _ (@Finset.image _ _ (Classical.decEq ℝ)
      (absCoordMap (0 : Fin n → ℝ)) Finset.univ) (· ≤ ·) (Classical.decRel _) _ _ _ =
      (Finset.univ.image (absCoordMap (0 : Fin n → ℝ))).sort (· ≤ ·) by convert rfl,
    himg, Finset.sort_singleton]

private lemma absLevels_getElem_le {n : ℕ} {x : Fin n → ℝ} {a b : ℕ}
    (ha : a < (absLevels x).length) (hb : b < (absLevels x).length) (hab : a ≤ b) :
    (absLevels x)[a] ≤ (absLevels x)[b] :=
  (sortedLT_absLevels x).sortedLE.monotone_get (Fin.mk_le_mk.mpr hab)

theorem absLevels_last_eq_norm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (absLevels x)[(absLevels x).length - 1]'(Nat.sub_lt (absLevels_length_pos hn x) one_pos) =
      ‖x‖ := by
  have hlen := absLevels_length_pos hn x
  have hmem : (absLevels x)[(absLevels x).length - 1]'(Nat.sub_lt hlen one_pos) ∈ absLevels x :=
    List.getElem_mem _
  obtain ⟨i₀, hi₀⟩ := mem_absLevels_iff.mp hmem
  refine le_antisymm (hi₀ ▸ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i₀) ?_
  refine (pi_norm_le_iff_of_nonneg (absLevels_nonneg hmem)).mpr fun i ↦ ?_
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (mem_absLevels_iff.mpr ⟨i, rfl⟩)
  rw [Real.norm_eq_abs, ← hkeq]
  exact absLevels_getElem_le hk (Nat.sub_lt hlen one_pos) (Nat.le_sub_one_of_lt hk)

private lemma absLevels_getElem_le_or_ge {n : ℕ} {x : Fin n → ℝ} {j : ℕ}
    (hj : j + 1 < (absLevels x).length) {α : ℝ}
    (hα : α ∈ Set.Ico (absLevels x)[j] (absLevels x)[j + 1]) (k : Fin n) :
    (|x k| ≤ α ↔ absCoordMap x k ∈ Set.Icc 0 (absLevels x)[j]) ∧
      (α < |x k| ↔ absCoordMap x k ∈
        Set.Icc (absLevels x)[j + 1] ((absLevels x)[(absLevels x).length - 1]'(by omega))) := by
  obtain ⟨l, hl, hleq⟩ := List.mem_iff_getElem.mp (mem_absLevels_iff.mpr ⟨k, rfl⟩)
  have hlast_ge : |x k| ≤ (absLevels x)[(absLevels x).length - 1]'(by omega) := by
    rw [← hleq]; exact absLevels_getElem_le hl (by omega) (Nat.le_sub_one_of_lt hl)
  rw [absCoordMap_def]
  constructor
  · refine ⟨fun hkx ↦ ?_, fun ⟨_, hle_j⟩ ↦ hle_j.trans hα.1⟩
    rcases le_or_gt l j with hlj | hjl
    · exact ⟨abs_nonneg _, hleq ▸ absLevels_getElem_le hl (by omega) hlj⟩
    · have : (absLevels x)[j + 1] ≤ |x k| := hleq ▸ absLevels_getElem_le (by omega) hl (by omega)
      linarith [hα.2]
  · refine ⟨fun hkx ↦ ?_, fun ⟨hge_j1, _⟩ ↦ hα.2.trans_le hge_j1⟩
    rcases le_or_gt l j with hlj | hjl
    · have : |x k| ≤ (absLevels x)[j] := hleq ▸ absLevels_getElem_le hl (by omega) hlj
      linarith [hα.1]
    · exact ⟨hleq ▸ absLevels_getElem_le (by omega) hl (by omega), hlast_ge⟩

/-- Proposition `GeomBall` `(i)`: closed ultrametric ball centered at `0` equals the `‖·‖`-ball. -/
theorem boxClosedBall_zero {n : ℕ} (α : ℝ) :
    ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace (0 : Fin n → ℝ)) α =
      Metric.closedBall (0 : Fin n → ℝ) α := by
  ext z
  rw [mem_image_ofBoxplusSpace_closedBall, boxDist_def, Metric.mem_closedBall, dist_zero_right]
  have heq : vecBoxminus (0 : Fin n → ℝ) z = -z := funext fun i ↦ by simp
  rw [heq, norm_neg]

/-- Proposition `GeomBall` `(ii)`: for `α = 0` or `0 ≤ α < α₁`, `B_⊞(x, α] = {x}`. -/
theorem boxClosedBall_singleton_of_zero_or_lt_min {n : ℕ} (x : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsmall : α = 0 ∨ ∀ hL : 0 < (absLevels x).length, α < (absLevels x)[0]) :
    ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α = {x} := by
  ext z
  rw [Set.mem_singleton_iff, mem_image_ofBoxplusSpace_closedBall, ← mem_boxplusClosedBall_iff,
    mem_boxClosedBall_iff hα]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i ↦ by subst h; exact ⟨fun h1 ↦ h1, fun _ ↦ rfl⟩⟩
  rcases hsmall with rfl | hlt
  · rcases eq_or_ne (x i) 0 with hxi0 | hxine
    · rw [hxi0]; exact abs_eq_zero.mp (le_antisymm ((h i).1 (by simp [hxi0])) (abs_nonneg _))
    · exact (h i).2 (by simpa using abs_pos.mpr hxine)
  · have hL : 0 < (absLevels x).length := absLevels_length_pos i.pos x
    obtain ⟨l, hl, hleq⟩ := List.mem_iff_getElem.mp (mem_absLevels_iff.mpr ⟨i, rfl⟩)
    have hmin : (absLevels x)[0] ≤ |x i| := hleq ▸ absLevels_getElem_le hL hl (Nat.zero_le l)
    exact (h i).2 ((hlt hL).trans_le hmin)

/-- Proposition `GeomBall` `(iii)`: level-set decomposition of `B_⊞(x, α]` for
`α ∈ [α_j, α_{j+1})`. -/
theorem mem_boxClosedBall_of_mem_Ico_absLevels {n : ℕ} {x z : Fin n → ℝ} {j : ℕ} {α : ℝ}
    (hj : j + 1 < (absLevels x).length)
    (hα : α ∈ Set.Ico (absLevels x)[j] (absLevels x)[j + 1]) :
    toBoxplusSpace z ∈ Metric.closedBall (toBoxplusSpace x) α ↔
      (∀ k : Fin n, absCoordMap x k ∈ Set.Icc 0 (absLevels x)[j] → |z k| ≤ α) ∧
        (∀ k : Fin n, absCoordMap x k ∈
          Set.Icc (absLevels x)[j + 1] ((absLevels x)[(absLevels x).length - 1]'(by omega)) →
          z k = x k) := by
  have hα0 : 0 ≤ α := (absLevels_nonneg (List.getElem_mem (by omega))).trans hα.1
  rw [mem_boxClosedBall_iff hα0]
  refine ⟨fun h ↦ ⟨fun k hk ↦ (h k).1 ((absLevels_getElem_le_or_ge hj hα k).1.mpr hk),
      fun k hk ↦ (h k).2 ((absLevels_getElem_le_or_ge hj hα k).2.mpr hk)⟩,
    fun ⟨h1, h2⟩ k ↦ ⟨fun hk ↦ h1 k ((absLevels_getElem_le_or_ge hj hα k).1.mp hk),
      fun hk ↦ h2 k ((absLevels_getElem_le_or_ge hj hα k).2.mp hk)⟩⟩

/-- Proposition `GeomBall` `(iv)`: for `α ≥ ‖x‖`, `B_⊞(x, α]` equals the `‖·‖`-ball
`B_∞(0, α]`. -/
theorem boxClosedBall_eq_normClosedBall_of_norm_le {n : ℕ} (x : Fin n → ℝ) {α : ℝ}
    (hα : ‖x‖ ≤ α) :
    ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α =
      Metric.closedBall (0 : Fin n → ℝ) α := by
  have hα0 : 0 ≤ α := (norm_nonneg x).trans hα
  ext z
  rw [mem_image_ofBoxplusSpace_closedBall, Metric.mem_closedBall, dist_zero_right,
    ← mem_boxplusClosedBall_iff, mem_boxClosedBall_iff hα0, pi_norm_le_iff_of_nonneg hα0]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ⟨fun _ ↦ by simpa [Real.norm_eq_abs] using h i, fun hgt ↦ ?_⟩⟩
  · have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact (h i).1 (hxi.trans hα)
  · have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact absurd (hxi.trans hα) hgt.not_ge

/-- Full Proposition `GeomBall` characterizing `B_⊞(x, α]` along the sorted level list
`absLevels x` for `0 < n`. -/
theorem geomBall {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let L := absLevels x
    (x = 0 → ∀ α : ℝ, 0 ≤ α →
      ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α =
        Metric.closedBall (0 : Fin n → ℝ) α) ∧
    (∀ α : ℝ, (α = 0 ∨ α ∈ Set.Ico (0 : ℝ) (L[0]'(absLevels_length_pos hn x))) →
      ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α = {x}) ∧
    (∀ (j : ℕ) (hj : j + 1 < L.length) (α : ℝ), α ∈ Set.Ico L[j] L[j + 1] →
      ∀ z : Fin n → ℝ, toBoxplusSpace z ∈ Metric.closedBall (toBoxplusSpace x) α ↔
        (∀ k : Fin n, absCoordMap x k ∈ Set.Icc 0 L[j] → |z k| ≤ α) ∧
          (∀ k : Fin n, absCoordMap x k ∈ Set.Icc L[j + 1] (L[L.length - 1]'(by omega)) →
            z k = x k)) ∧
    (∀ α : ℝ, (L[L.length - 1]'(Nat.sub_lt (absLevels_length_pos hn x) one_pos)) ≤ α →
      ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α =
        Metric.closedBall (0 : Fin n → ℝ) α) := by
  intro L
  refine ⟨fun hx α _ ↦ by subst hx; exact boxClosedBall_zero α, fun α hα ↦ ?_,
    fun j hj α hα z ↦ mem_boxClosedBall_of_mem_Ico_absLevels hj hα, fun α hα ↦ ?_⟩
  · rcases hα with rfl | ⟨h0, hlt⟩
    · exact boxClosedBall_singleton_of_zero_or_lt_min x le_rfl (Or.inl rfl)
    · exact boxClosedBall_singleton_of_zero_or_lt_min x h0 (Or.inr fun _ ↦ hlt)
  · rw [absLevels_last_eq_norm hn x] at hα
    exact boxClosedBall_eq_normClosedBall_of_norm_le x hα

/-- Closedness of `B_⊞(x, α]` in the standard norm topology on `Fin n → ℝ`. -/
theorem isClosed_boxClosedBall {n : ℕ} (x : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsClosed (ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α) := by
  have heq : ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α =
      ⋂ i : Fin n, {z : Fin n → ℝ | (|x i| ≤ α → |z i| ≤ α) ∧ (α < |x i| → z i = x i)} := by
    ext z
    rw [mem_image_ofBoxplusSpace_closedBall, ← mem_boxplusClosedBall_iff, Set.mem_iInter]
    exact mem_boxClosedBall_iff hα
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  by_cases hle : |x i| ≤ α
  · have hs : {z : Fin n → ℝ | (|x i| ≤ α → |z i| ≤ α) ∧ (α < |x i| → z i = x i)} =
        (fun z : Fin n → ℝ ↦ |z i|) ⁻¹' Set.Iic α := by ext z; simp [hle, hle.not_gt]
    rw [hs]; exact isClosed_Iic.preimage (continuous_abs.comp (continuous_apply i))
  · have hlt : α < |x i| := lt_of_not_ge hle
    have hs : {z : Fin n → ℝ | (|x i| ≤ α → |z i| ≤ α) ∧ (α < |x i| → z i = x i)} =
        (fun z : Fin n → ℝ ↦ z i) ⁻¹' {x i} := by ext z; simp [hle, hlt]
    rw [hs]; exact isClosed_singleton.preimage (continuous_apply i)

/-- Every closed ultrametric ball `B_⊞(x, α]` (`0 ≤ α`) is idempotent symmetric convex. -/
theorem isIdempotentSymmConvex_boxClosedBall {n : ℕ} (x : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsIdempotentSymmConvex (ofBoxplusSpace '' Metric.closedBall (toBoxplusSpace x) α) := by
  rw [IsIdempotentSymmConvex_def]
  intro z₁ hz₁ z₂ hz₂ t ⟨ht0, ht1⟩
  rw [mem_image_ofBoxplusSpace_closedBall, ← mem_boxplusClosedBall_iff, mem_boxClosedBall_iff hα]
  rw [mem_image_ofBoxplusSpace_closedBall, ← mem_boxplusClosedBall_iff,
    mem_boxClosedBall_iff hα] at hz₁ hz₂
  intro i
  constructor
  · intro hle
    rw [vecBoxplus_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := (abs_boxplus_le (z₁ i) (t * z₂ i)).trans_eq
      (boxplus_of_nonneg (abs_nonneg _) (abs_nonneg _))
    have h2 : |t * z₂ i| ≤ α := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans ((hz₂ i).1 hle)
    exact h1.trans (max_le ((hz₁ i).1 hle) h2)
  · intro hlt
    rw [vecBoxplus_apply, Pi.smul_apply, smul_eq_mul, (hz₁ i).2 hlt, (hz₂ i).2 hlt]
    rcases ht1.eq_or_lt with rfl | ht_lt
    · simp
    · have hne : x i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; exact hα.not_gt hlt
      refine boxplus_of_abs_gt ?_
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_lt_of_lt_one_left (abs_pos.mpr hne) ht_lt

end BallGeometry

/-! ### Ultrametric properties on `Co^∞(x, y)` segments and multi-point paths -/

section SegmentMetric

private lemma boxplus4_smul_eq_self {t r s w a : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hmax : max (max t r) (max s w) = 1) :
    boxplus4 (t * a) (r * a) (s * a) (w * a) = a := by
  have hmul : boxplus4 (t * a) (r * a) (s * a) (w * a) = a * boxplus4 t r s w := by
    rw [boxplus4_def, boxplus4_def, mul_fsum]
    exact fsum_congr fun k _ ↦ by fin_cases k <;> simp [mul_comm]
  have h1 : boxplus4 t r s w = 1 := by
    rw [boxplus4_def, fsum_of_nonneg Finset.univ_nonempty fun k _ ↦ by
      fin_cases k <;> dsimp <;> assumption]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_) ?_
    · rw [← hmax]; fin_cases k
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    · rw [← hmax]; refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact Finset.le_sup' (![t, r, s, w]) (Finset.mem_univ (0 : Fin 4))
      · exact Finset.le_sup' (![t, r, s, w]) (Finset.mem_univ (1 : Fin 4))
      · exact Finset.le_sup' (![t, r, s, w]) (Finset.mem_univ (2 : Fin 4))
      · exact Finset.le_sup' (![t, r, s, w]) (Finset.mem_univ (3 : Fin 4))
  rw [hmul, h1, mul_one]

private lemma abs_boxplus4_smul_le_max {t r s w a b : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (hmax : max (max t r) (max s w) = 1) :
    |boxplus4 (t * a) (r * a) (s * b) (w * b)| ≤ max |a| |b| := by
  rw [boxplus4_def]
  refine (abs_fsum_le Finset.univ _).trans ?_
  rw [fsum_of_nonneg Finset.univ_nonempty fun _ _ ↦ abs_nonneg _]
  have h1 : t ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ w ≤ 1 := by
    have := hmax.le; simp only [max_le_iff] at this
    exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  fin_cases k
  · change |t * a| ≤ max |a| |b|
    rw [abs_mul, abs_of_nonneg ht]
    exact le_max_of_le_left (mul_le_of_le_one_left (abs_nonneg _) h1.1)
  · change |r * a| ≤ max |a| |b|
    rw [abs_mul, abs_of_nonneg hr]
    exact le_max_of_le_left (mul_le_of_le_one_left (abs_nonneg _) h1.2.1)
  · change |s * b| ≤ max |a| |b|
    rw [abs_mul, abs_of_nonneg hs]
    exact le_max_of_le_right (mul_le_of_le_one_left (abs_nonneg _) h1.2.2.1)
  · change |w * b| ≤ max |a| |b|
    rw [abs_mul, abs_of_nonneg hw]
    exact le_max_of_le_right (mul_le_of_le_one_left (abs_nonneg _) h1.2.2.2)

private lemma boxDist_le_of_mem_boxSegment {n : ℕ} {x y z : Fin n → ℝ}
    (hz : z ∈ boxSegment x y) : boxDist x z ≤ boxDist x y := by
  obtain ⟨t, r, s, w, ht, hr, hs, hw, hmax, rfl⟩ := hz
  refine (boxDist_le_iff (boxDist_nonneg x y)).mpr fun i ↦ ?_
  by_cases heq : x i = y i
  · have hzi : vecBoxplus4 (t • x) (r • x) (s • y) (w • y) i = x i := by
      rw [vecBoxplus4_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← heq]
      exact boxplus4_smul_eq_self ht hr hs hw hmax
    rw [hzi, boxminus_self, abs_zero]; exact boxDist_nonneg x y
  · have hle : |vecBoxplus4 (t • x) (r • x) (s • y) (w • y) i| ≤ max |x i| |y i| := by
      simpa only [vecBoxplus4_apply, Pi.smul_apply, smul_eq_mul] using
        abs_boxplus4_smul_le_max ht hr hs hw hmax (a := x i) (b := y i)
    have hbd : max |x i| |y i| ≤ boxDist x y := by
      rw [← abs_boxminus_eq_max_of_ne heq]; exact abs_boxminus_le_boxDist x y i
    exact (abs_boxminus_le _ _).trans ((max_le (le_max_left _ _) hle).trans hbd)

/-- Every point `z ∈ Co^∞(x, y)` satisfies `d_⊞(x, y) = max(d_⊞(x, z), d_⊞(z, y))`. -/
theorem boxDist_eq_max_of_mem_boxSegment {n : ℕ} {x y z : Fin n → ℝ} (hz : z ∈ boxSegment x y) :
    boxDist x y = max (boxDist x z) (boxDist z y) :=
  le_antisymm (boxDist_triangle_max x y z)
    (max_le (boxDist_le_of_mem_boxSegment hz) (by
      rw [boxDist_comm z y, boxDist_comm x y]
      exact boxDist_le_of_mem_boxSegment (boxSegment_comm x y ▸ hz)))

private lemma boxDist_le_sup'_chain {n : ℕ} :
    ∀ {m : ℕ} (x : Fin (m + 2) → Fin n → ℝ),
      boxDist (x 0) (x (Fin.last (m + 1))) ≤
        (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
          (fun i ↦ boxDist (x i.castSucc) (x i.succ))
  | 0, x => by
    have h0 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h0]
    exact Finset.le_sup' (fun i : Fin 1 ↦ boxDist (x i.castSucc) (x i.succ)) (Finset.mem_univ 0)
  | m + 1, x => by
    let y : Fin (m + 2) → Fin n → ℝ := fun i ↦ x i.castSucc
    have htri := boxDist_triangle_max (x 0) (x (Fin.last (m + 2))) (x (Fin.last (m + 1)).castSucc)
    refine htri.trans (max_le ?_ ?_)
    · refine (boxDist_le_sup'_chain y).trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      exact Finset.le_sup' (fun j : Fin (m + 2) ↦ boxDist (x j.castSucc) (x j.succ))
        (Finset.mem_univ i.castSucc)
    · have hlast : x (Fin.last (m + 2)) = x (Fin.last (m + 1)).succ := rfl
      rw [hlast]
      exact Finset.le_sup' (fun j : Fin (m + 2) ↦ boxDist (x j.castSucc) (x j.succ))
        (Finset.mem_univ (Fin.last (m + 1)))

/-- Multi-point ultrametric path decomposition needing only the union equality. -/
theorem multidec_of_union {m n : ℕ} (x : Fin (m + 2) → Fin n → ℝ)
    (hunion : boxSegment (x 0) (x (Fin.last (m + 1))) =
      ⋃ i : Fin (m + 1), boxSegment (x i.castSucc) (x i.succ)) :
    boxDist (x 0) (x (Fin.last (m + 1))) =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
        (fun i ↦ boxDist (x i.castSucc) (x i.succ)) := by
  refine le_antisymm (boxDist_le_sup'_chain x) (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  have hmemL : x i.castSucc ∈ boxSegment (x 0) (x (Fin.last (m + 1))) := by
    rw [hunion]; exact Set.mem_iUnion.mpr ⟨i, left_mem_boxSegment _ _⟩
  have hmemR : x i.succ ∈ boxSegment (x 0) (x (Fin.last (m + 1))) := by
    rw [hunion]; exact Set.mem_iUnion.mpr ⟨i, right_mem_boxSegment _ _⟩
  have hL : boxDist (x 0) (x i.castSucc) ≤ boxDist (x 0) (x (Fin.last (m + 1))) := by
    rw [boxDist_eq_max_of_mem_boxSegment hmemL]; exact le_max_left _ _
  have hR : boxDist (x 0) (x i.succ) ≤ boxDist (x 0) (x (Fin.last (m + 1))) := by
    rw [boxDist_eq_max_of_mem_boxSegment hmemR]; exact le_max_left _ _
  rw [boxDist_comm (x 0) (x i.castSucc)] at hL
  exact (boxDist_triangle_max (x i.castSucc) (x i.succ) (x 0)).trans (max_le hL hR)

/-- Proposition `multidec`: exact path-metric decomposition for multi-segment chains under
`(i) ∧ (ii)`. -/
theorem multidec {m n : ℕ} (x : Fin (m + 2) → Fin n → ℝ)
    (h : boxSegment (x 0) (x (Fin.last (m + 1))) =
        (⋃ i : Fin (m + 1), boxSegment (x i.castSucc) (x i.succ)) ∧
      ∀ i : Fin m,
        boxSegment (x i.castSucc.castSucc) (x i.succ.castSucc) ∩
          boxSegment (x i.succ.castSucc) (x i.succ.succ) = {x i.succ.castSucc}) :
    boxDist (x 0) (x (Fin.last (m + 1))) =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
        (fun i ↦ boxDist (x i.castSucc) (x i.succ)) :=
  multidec_of_union x h.1

/-- Non-degenerate antipodal midpoint property: if `x = -y` and `z ∈ Co^∞(x, y) \ {x, y}`,
then `d_⊞(x, y) = d_⊞(x, z) = d_⊞(z, y)`. -/
theorem boxDist_eq_of_eq_neg_mem_boxSegment {n : ℕ} {x y z : Fin n → ℝ}
    (hxy : x = -y) (hz : z ∈ boxSegment x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    boxDist x y = boxDist x z ∧ boxDist x y = boxDist z y := by
  have hy : y = -x := by rw [hxy, neg_neg]
  have hmax := boxDist_eq_max_of_mem_boxSegment hz
  have hle1 : boxDist x z ≤ boxDist x y := hmax ▸ le_max_left _ _
  have hle2 : boxDist z y ≤ boxDist x y := hmax ▸ le_max_right _ _
  obtain ⟨t, r, s, w, ht, hr, hs, hw, hmaxw, rfl⟩ := hz
  set c : ℝ := boxplus4 t r (-s) (-w)
  have hzc : vecBoxplus4 (t • x) (r • x) (s • y) (w • y) = c • x := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, vecBoxplus4_apply, boxplus4_def]
    dsimp only [c]; rw [boxplus4_def, mul_comm _ (x i), mul_fsum]
    refine fsum_congr fun k _ ↦ ?_
    fin_cases k <;> simp [hy, mul_comm]
  have hc_abs : |c| ≤ 1 := by
    dsimp only [c]; rw [boxplus4_def]
    refine (abs_fsum_le Finset.univ _).trans ?_
    rw [fsum_of_nonneg Finset.univ_nonempty fun _ _ ↦ abs_nonneg _]
    have h1 : t ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ w ≤ 1 := by
      have := hmaxw.le; simp only [max_le_iff] at this
      exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    fin_cases k <;> simp [abs_of_nonneg, ht, hr, hs, hw, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  have hc_lt : |c| < 1 := by
    refine lt_of_le_of_ne hc_abs fun heq ↦ ?_
    rcases (abs_eq zero_le_one).mp heq with hc1 | hc1
    · exact hzx (by rw [hzc, hc1, one_smul])
    · exact hzy (by rw [hzc, hc1, hy, neg_one_smul])
  have hx0 : x ≠ 0 := fun h0 ↦ hzx (by rw [hzc, h0, smul_zero])
  have hn : 0 < n := by
    by_contra hn0; exact hx0 (funext fun i ↦ absurd i.pos hn0)
  have hnorm : boxDist x y = ‖x‖ := by
    rw [boxDist_def, hy, show vecBoxminus x (-x) = x from funext fun i ↦ by
      rw [vecBoxminus_apply, boxminus_def, Pi.neg_apply, neg_neg, boxplus_self]]
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne_univ (fun i ↦ |x i|)
  have hxi₀_norm : |x i₀| = ‖x‖ := by
    refine le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i₀) ?_
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg (x i₀))).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, ← hi₀]
    exact Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ j)
  have hxi₀_pos : 0 < |x i₀| := hxi₀_norm.symm ▸ norm_pos_iff.mpr hx0
  have hzi₀_lt : |c * x i₀| < |x i₀| := by
    rw [abs_mul]; exact mul_lt_of_lt_one_left hxi₀_pos hc_lt
  have hne1 : x i₀ ≠ (c • x) i₀ := fun heq ↦ hzi₀_lt.ne (by
    have h := congrArg (fun u : ℝ ↦ |u|) heq.symm
    simpa [Pi.smul_apply, smul_eq_mul] using h)
  have hne2 : (c • x) i₀ ≠ y i₀ := fun heq ↦ hzi₀_lt.ne (by
    have h := congrArg (fun u : ℝ ↦ |u|) heq
    simpa [Pi.smul_apply, smul_eq_mul, hy] using h)
  have hge1 : boxDist x y ≤ boxDist x (c • x) := by
    rw [hnorm, ← hxi₀_norm]
    exact ((le_max_left |x i₀| |(c • x) i₀|).trans_eq
      (abs_boxminus_eq_max_of_ne hne1).symm).trans (abs_boxminus_le_boxDist x (c • x) i₀)
  have hge2 : boxDist x y ≤ boxDist (c • x) y := by
    rw [hnorm, ← hxi₀_norm]
    exact ((le_max_right |(c • x) i₀| |y i₀|).trans_eq
      (abs_boxminus_eq_max_of_ne hne2).symm |>.trans_eq' (by simp [hy])).trans
      (abs_boxminus_le_boxDist (c • x) y i₀)
  rw [← hzc] at hge1 hge2
  exact ⟨le_antisymm hge1 hle1, le_antisymm hge2 hle2⟩

end SegmentMetric

end Papers.arxiv_2401_07317
