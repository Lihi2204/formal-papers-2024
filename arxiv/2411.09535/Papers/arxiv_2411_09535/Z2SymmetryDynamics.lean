module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v1), https://arxiv.org/abs/2411.09535v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2411_09535.ActionPlayerSymmetries
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $\mathbb{Z}_2$-Symmetry and Symmetric–Antisymmetric Decomposition of Adaptive Dynamics

This module formalizes Section 4.1 (`main.tex:1264-1356`), Section 4.2.2 (`main.tex:1399-1461`),
and Section 4.2.4 (`main.tex:1618-1646`) of `arXiv:2411.09535v1` under standard Lean axioms,
together with shared smoothness, differentiability, and directional-gradient utilities:

* **Smoothness and differentiability**: openness of `openStrategyCube`, smoothness of
  `pressDysonDet`, differentiability of `payoffDet`, coordinate update `updateCoord`, and
  column-3 Laplace expansion `det_fin_four_col3`.
* **Section 4.1 ($\mathbb{Z}_2$-symmetry)**: Lemma 4.3 (`st: identical game`), Lemma 4.4
  (`st: lemma adding vector`), vector-field equivariance Eq. (4.3), repaired Theorem 4.2
  (`st:exchange`), and memory-1 Theorem 4.1.
* **Sections 4.2.4 & 4.2.2 (Symmetric–antisymmetric decomposition)**: Theorem 4.14
  (`st: decomposition memory N dynamics`), Lemma 4.6, Eq. (4.5), and Lemma 4.16.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Shared Smoothness, Differentiability, Coordinate-Derivative, and 4x4 Determinant Helpers -/

/-- The interior strategy cube $C_N = (0, 1)^{2^{2N}}$ is open in `StrategySpace N`. -/
theorem isOpen_openStrategyCube (N : ℕ) : IsOpen (openStrategyCube N) := by
  have heq : openStrategyCube N =
      ⋂ i : Fin (2 ^ (2 * N)), (fun p : StrategySpace N ↦ p.ofLp i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext p; simp [mem_openStrategyCube_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- `actionSwapStrategy` preserves membership in $C_N = (0, 1)^{2^{2N}}$. -/
theorem actionSwapStrategy_mem_openStrategyCube {N : ℕ} {p : StrategySpace N}
    (hp : p ∈ openStrategyCube N) : actionSwapStrategy p ∈ openStrategyCube N := by
  rw [mem_openStrategyCube_iff] at hp ⊢
  intro i; simp only [actionSwapStrategy_apply]
  have h := hp (Fin.rev i); exact ⟨by linarith, by linarith⟩

/-- The Press–Dyson determinant `pressDysonDet N v` is $C^\infty$ on strategy pairs. -/
theorem contDiff_pressDysonDet (N : ℕ) (v : StrategySpace N) :
    ContDiff ℝ (⊤ : ℕ∞) fun z : StrategySpace N × StrategySpace N ↦
      pressDysonDet N v z.1 z.2 := by
  have hentry : ∀ i j : Fin (2 ^ (2 * N)),
      ContDiff ℝ (⊤ : ℕ∞) fun z : StrategySpace N × StrategySpace N ↦
        pressDysonMatrix N z.1 z.2 v i j := by
    intro i j; simp only [pressDysonMatrix_apply]; split_ifs
    · exact contDiff_const
    · simp only [Matrix.sub_apply, Matrix.one_apply, transitionMatrix_apply]
      refine ContDiff.sub ?_ contDiff_const; split_ifs
      · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : StrategySpace N × StrategySpace N ↦ z.1.ofLp i :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
        have h2 : ContDiff ℝ (⊤ : ℕ∞)
            fun z : StrategySpace N × StrategySpace N ↦ z.2.ofLp (dualState N i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (dualState N i)).contDiff.comp contDiff_snd
        let d : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
        change ContDiff ℝ (⊤ : ℕ∞) fun z : StrategySpace N × StrategySpace N ↦
          quadrupleProb (z.1.ofLp i) (z.2.ofLp (dualState N i)) d
        by_cases hd0 : d = 0
        · simp only [hd0, quadrupleProb_zero]; exact h1.mul h2
        · by_cases hd1 : d = 1
          · simp only [hd1, quadrupleProb_one]; exact h1.mul (contDiff_const.sub h2)
          · by_cases hd2 : d = 2
            · simp only [hd2, quadrupleProb_two]; exact (contDiff_const.sub h1).mul h2
            · have hd3 : d = 3 := by
                apply Fin.ext
                have hlt : j.val % 4 < 4 := Nat.mod_lt _ (by decide)
                have hne0 : j.val % 4 ≠ 0 := fun h ↦ hd0 (Fin.ext h)
                have hne1 : j.val % 4 ≠ 1 := fun h ↦ hd1 (Fin.ext h)
                have hne2 : j.val % 4 ≠ 2 := fun h ↦ hd2 (Fin.ext h)
                change j.val % 4 = 3; omega
              simp only [hd3, quadrupleProb_three]
              exact (contDiff_const.sub h1).mul (contDiff_const.sub h2)
      · exact contDiff_const
  simp_rw [pressDysonDet_def, Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ ↦ hentry (σ i) i)

/-- Quotient differentiability helper for real-valued functions. -/
theorem differentiableAt_div_real {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c d : G → ℝ} {z : G} (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z)
    (hd0 : d z ≠ 0) : DifferentiableAt ℝ (fun w ↦ c w / d w) z := by
  simp_rw [div_eq_mul_inv]
  exact (hc.hasFDerivAt.mul
    ((hasDerivAt_inv hd0).comp_hasFDerivAt z hd.hasFDerivAt)).differentiableAt

/-- `payoffDet N f` is differentiable on pairs `(p, q)` with nonzero Press–Dyson denominator. -/
theorem differentiableAt_payoffDet_pair {N : ℕ} (f : StrategySpace N)
    {p q : StrategySpace N} (hdet : pressDysonDet N (onesVec N) p q ≠ 0) :
    DifferentiableAt ℝ (fun z : StrategySpace N × StrategySpace N ↦ payoffDet N f z.1 z.2)
      (p, q) := by
  simp_rw [payoffDet_def]
  exact differentiableAt_div_real
    ((contDiff_pressDysonDet N f).differentiable (by simp) (p, q))
    ((contDiff_pressDysonDet N (onesVec N)).differentiable (by simp) (p, q)) hdet

/-- `x ↦ payoffDet N f x q` is differentiable at `p` whenever the denominator is nonzero. -/
theorem differentiableAt_payoffDet_left {N : ℕ} (f : StrategySpace N)
    {p q : StrategySpace N} (hdet : pressDysonDet N (onesVec N) p q ≠ 0) :
    DifferentiableAt ℝ (fun x : StrategySpace N ↦ payoffDet N f x q) p := by
  have hcomp : (fun x : StrategySpace N ↦ payoffDet N f x q) =
      (fun z : StrategySpace N × StrategySpace N ↦ payoffDet N f z.1 z.2) ∘
        fun x : StrategySpace N ↦ (x, q) := rfl
  rw [hcomp]
  exact (differentiableAt_payoffDet_pair f hdet).comp p
    (differentiableAt_id.prodMk (differentiableAt_const q))

/-- Negating a real-valued function negates its gradient. -/
theorem gradient_neg_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → ℝ) (x : E) :
    gradient (fun y ↦ -g y) x = -gradient g x := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact (hasGradientAt_iff_hasFDerivAt.mpr
      (by rw [map_neg]; exact (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).neg)).gradient
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ -g y) x := fun h ↦ hg (by simpa using h.neg)
    rw [gradient_eq_zero_of_not_differentiableAt hg,
      gradient_eq_zero_of_not_differentiableAt hng, neg_zero]

/-- Replace coordinate `i` of a Euclidean vector `p` with `t`. -/
noncomputable def updateCoord {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update p.ofLp i t)

@[simp]
theorem updateCoord_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ)
    (j : Fin n) : (updateCoord p i t).ofLp j = if j = i then t else p.ofLp j := by
  dsimp [updateCoord]; rw [WithLp.ofLp_toLp, Function.update_apply]

/-- Updating coordinate `i` equals adding `(t - p i) • single i 1`. -/
theorem updateCoord_eq_add_single {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (t : ℝ) : updateCoord p i t = p + (t - p.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- Compute coordinate `i` of `gradient g p` from the 1D derivative along `updateCoord p i`. -/
theorem gradient_apply_of_hasDerivAt_update {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g p) (i : Fin n) {c : ℝ}
    (hc : HasDerivAt (fun t ↦ g (updateCoord p i t)) c (p.ofLp i)) :
    (gradient g p).ofLp i = c := by
  have hline : HasDerivAt (updateCoord p i) (EuclideanSpace.single i (1 : ℝ)) (p.ofLp i) := by
    have h1 : HasDerivAt (fun t ↦ p + (t - p.ofLp i) • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) (p.ofLp i) :=
      (((hasDerivAt_id (p.ofLp i)).sub_const (p.ofLp i)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add p
    rw [one_smul] at h1
    simpa only [← updateCoord_eq_add_single] using h1
  have hself : updateCoord p i (p.ofLp i) = p := by
    rw [updateCoord_eq_add_single, sub_self, zero_smul, add_zero]
  have hc' := (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).comp_hasDerivAt_of_eq
    (p.ofLp i) hline hself.symm
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul] at hc'
  exact hc'.unique hc

/-- 1D derivative of a linear fractional function `(a x + b) / (c x + d)`. -/
theorem hasDerivAt_linFrac (a b c d t : ℝ) (hd : c * t + d ≠ 0) :
    HasDerivAt (fun x ↦ (a * x + b) / (c * x + d)) ((a * d - b * c) / (c * t + d) ^ 2) t := by
  have h1 : HasDerivAt (fun x ↦ a * x + b) a t := by
    have h := ((hasDerivAt_id t).const_mul a).add_const b
    simpa [id_eq, mul_one] using h
  have h2 : HasDerivAt (fun x ↦ c * x + d) c t := by
    have h := ((hasDerivAt_id t).const_mul c).add_const d
    simpa [id_eq, mul_one] using h
  convert h1.div h2 hd using 1; ring

/-- 1D derivative of a cubic polynomial `a x^3 + b x^2 + c x + d`. -/
theorem hasDerivAt_poly3 (a b c d t : ℝ) :
    HasDerivAt (fun x ↦ a * x ^ 3 + b * x ^ 2 + c * x + d)
      (3 * a * t ^ 2 + 2 * b * t + c) t := by
  have h3 := ((hasDerivAt_id t).pow 3).const_mul a
  have h2 := ((hasDerivAt_id t).pow 2).const_mul b
  have h1 := (hasDerivAt_id t).const_mul c
  have hf : (fun x : ℝ ↦ a * x ^ 3 + b * x ^ 2 + c * x + d) =
      fun y ↦ (((fun u ↦ a * (id ^ 3) u) + fun u ↦ b * (id ^ 2) u) + fun u ↦ c * id u) y + d := by
    ext x; simp
  rw [hf]
  convert ((h3.add h2).add h1).add_const d using 1
  simp only [id_eq, Nat.cast_ofNat, mul_one]; ring

/-- Mean value increment bound `φ b - φ a ≤ C * (b - a)` from `φ' ≤ C` on `(a, b)`. -/
theorem sub_le_mul_of_hasDerivAt_le {φ φ' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, φ' t ≤ C) : φ b - φ a ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hbound c hc)

/-- Closed-form $3 \times 3$ determinant helper for Laplace expansion along column 3. -/
def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

theorem det3_def (a b c d e f g h i : ℝ) :
    det3 a b c d e f g h i =
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) := by rfl

/-- Column-3 cofactor expansion of a $4 \times 4$ real matrix determinant. -/
theorem det_fin_four_col3 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      -M 0 3 * det3 (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2) +
        M 1 3 * det3 (M 0 0) (M 0 1) (M 0 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2) -
        M 2 3 * det3 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 3 0) (M 3 1) (M 3 2) +
        M 3 3 * det3 (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, det3_def, Fin.succAbove]; ring

/-- Explicit evaluation of `dualState 1` on `Fin 4`: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`. -/
theorem dualState_one_apply (i : Fin 4) :
    dualState 1 i = ![0, 2, 1, 3] i := by
  have h1 := dualState_prependOldestRound (by decide : 1 ≤ 1) i ⟨0, by decide⟩
  have hz : dualState 0 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by ext; omega
  have hpre : prependOldestRound (by decide : 1 ≤ 1) i ⟨0, by decide⟩ = i := by
    ext; simp [val_prependOldestRound]
  have hpre2 : prependOldestRound (by decide : 1 ≤ 1) (swapCDDC i) ⟨0, by decide⟩ =
      swapCDDC i := by ext; simp [val_prependOldestRound]
  rw [hpre, hz, hpre2] at h1; rw [h1]; fin_cases i <;> simp

/-! ### Section 4.1: Lemmas 4.3 & 4.4 and Theorems 4.1 & 4.2 ($\mathbb{Z}_2$-Symmetry) -/

/-- Negating the column vector `v` negates `pressDysonDet`. -/
theorem pressDysonDet_neg (N : ℕ) (v p q : StrategySpace N) :
    pressDysonDet N (-v) p q = -pressDysonDet N v p q := by
  simpa using pressDysonDet_smul N (-1 : ℝ) v p q

/-- **Lemma 4.3(1) (`main.tex:1280, 1286`)**: negating the payoff vector negates `payoffDet`. -/
theorem payoffDet_neg_left (N : ℕ) (f p q : StrategySpace N) :
    payoffDet N (-f) p q = -payoffDet N f p q := by
  rw [payoffDet_def, payoffDet_def, pressDysonDet_neg, neg_div]

/-- **Lemma 4.3(1) (`main.tex:1280, 1286`)**: negating the payoff vector reverses
`adaptiveField`. -/
theorem adaptiveField_neg_left (N : ℕ) (f p : StrategySpace N) :
    adaptiveField N (-f) p = -adaptiveField N f p := by
  rw [adaptiveField_def, adaptiveField_def]
  simp_rw [payoffDet_neg_left]
  exact gradient_neg_real (fun x ↦ payoffDet N f x p) p

/-- **Lemma 4.3(1) (`\label{st: identical game}`, `main.tex:1280, 1286`)**: reversing both time
$t \mapsto -t$ and payoff sign $\mathbf{f} \mapsto -\mathbf{f}$ preserves trajectories. -/
theorem isTrajectoryOn_neg_time_iff {N : ℕ} (f : StrategySpace N) (I : Set ℝ)
    (γ : ℝ → StrategySpace N) :
    IsTrajectoryOn (adaptiveField N (-f)) {t | -t ∈ I} (fun t ↦ γ (-t)) ↔
      IsTrajectoryOn (adaptiveField N f) I γ := by
  have fwd : ∀ (g : StrategySpace N) (J : Set ℝ) (η : ℝ → StrategySpace N),
      IsTrajectoryOn (adaptiveField N g) J η →
        IsTrajectoryOn (adaptiveField N (-g)) {t | -t ∈ J} (fun t ↦ η (-t)) := by
    intro g J η hη; rw [isTrajectoryOn_iff] at hη ⊢; intro t ht; rw [adaptiveField_neg_left]
    have hcomp := (hη (-t) ht).scomp t (hasDerivAt_id t).neg
    rw [neg_one_smul] at hcomp; exact hcomp
  refine ⟨fun h ↦ ?_, fwd f I γ⟩
  simpa using fwd (-f) {s | -s ∈ I} (fun s ↦ γ (-s)) h

/-- Equivariance of the stationary distribution under exchanging $C$ and $D$:
$\nu(\varphi(\mathbf{p}), \varphi(\mathbf{q})) = J_N^8 \nu(\mathbf{p}, \mathbf{q})$
(`main.tex:1287-1288, 1344`). -/
theorem stationaryDist_actionSwapStrategy {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) :
    stationaryDist N (actionSwapStrategy p) (actionSwapStrategy q) =
      matVec (actionSwapMatrix N) (stationaryDist N p q) := by
  symm
  refine stationaryDist_unique hN (actionSwapStrategy_mem_openStrategyCube hp)
    (actionSwapStrategy_mem_openStrategyCube hq) ?_ ?_
  · rw [funext (matVec_apply _ _), transitionMatrix_actionSwapStrategy_eq_conj hN p q]
    have hfix := (orthogonal_vecMul_conj_fixed_iff (symmMatrix_mem_orthogonalGroup N 7)
      (transitionMatrix N p q) (stationaryDist N p q)).mpr (stationaryDist_vecMul hN hp hq)
    simpa [actionSwapMatrix_transpose] using hfix
  · simp_rw [matVec_apply, actionSwapMatrix_mulVec_apply]
    have hsum := sum_stationaryDist_eq_one hN hp hq
    rwa [← Equiv.sum_comp Fin.revPerm] at hsum

/-- **Lemma 4.3(2) (`\label{st: identical game}`, `main.tex:1281-1288`)**: exchanging $C$ and $D$
on strategies while reversing the payoff vector ($\mathbf{f} \mapsto J_N^8 \mathbf{f}$)
preserves `payoffDet` on $C_N$. -/
theorem payoffDet_actionSwapStrategy {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) (f : StrategySpace N) :
    payoffDet N (matVec (actionSwapMatrix N) f) (actionSwapStrategy p) (actionSwapStrategy q) =
      payoffDet N f p q := by
  rw [← expectedPayoff_eq_payoffDet hN (actionSwapStrategy_mem_openStrategyCube hp)
      (actionSwapStrategy_mem_openStrategyCube hq),
    ← expectedPayoff_eq_payoffDet hN hp hq, expectedPayoff_def, expectedPayoff_def,
    stationaryDist_actionSwapStrategy hN hp hq]
  exact inner_matVec_orthogonal (symmMatrix_mem_orthogonalGroup N 7) _ f

/-- Equivalent form of **Lemma 4.3(2)**: $A(\varphi(\mathbf{p}), \varphi(\mathbf{q}), \mathbf{f})
= A(\mathbf{p}, \mathbf{q}, J_N^8 \mathbf{f})$ on $C_N$. -/
theorem payoffDet_actionSwapStrategy_eq {N : ℕ} (hN : 1 ≤ N) {p q : StrategySpace N}
    (hp : p ∈ openStrategyCube N) (hq : q ∈ openStrategyCube N) (f : StrategySpace N) :
    payoffDet N f (actionSwapStrategy p) (actionSwapStrategy q) =
      payoffDet N (matVec (actionSwapMatrix N) f) p q := by
  have hinv : matVec (actionSwapMatrix N) (matVec (actionSwapMatrix N) f) = f := by ext i; simp
  simpa [hinv] using payoffDet_actionSwapStrategy hN hp hq (matVec (actionSwapMatrix N) f)

/-- **Lemma 4.4 (`\label{st: lemma adding vector}`, `main.tex:1303`)**: shifting the payoff
vector by $C\mathbf{1}_N$ adds $C$ to `payoffDet` when the denominator is nonzero. -/
theorem payoffDet_add_smul_ones {N : ℕ} (f : StrategySpace N) (C : ℝ) {p q : StrategySpace N}
    (hdet : pressDysonDet N (onesVec N) p q ≠ 0) :
    payoffDet N (f + C • onesVec N) p q = payoffDet N f p q + C := by
  rw [payoffDet_def, payoffDet_def, pressDysonDet_add, pressDysonDet_smul, add_div,
    mul_div_cancel_right₀ _ hdet]

/-- **Lemma 4.4 (`\label{st: lemma adding vector}`, `main.tex:1292-1311`)**: shifting the payoff
vector by $C\mathbf{1}_N$ leaves `adaptiveField` unchanged on $C_N$. -/
theorem adaptiveField_add_smul_ones {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N) (C : ℝ)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    adaptiveField N (f + C • onesVec N) p = adaptiveField N f p := by
  rw [adaptiveField_def, adaptiveField_def]
  have hev : (fun x ↦ payoffDet N (f + C • onesVec N) x p) =ᶠ[nhds p]
      (fun x ↦ payoffDet N f x p + C) := by
    filter_upwards [(isOpen_openStrategyCube N).mem_nhds hp] with x hx
    exact payoffDet_add_smul_ones f C (pressDysonDet_onesVec_ne_zero hN hx hp)
  rw [hev.gradient_eq]
  have hd := differentiableAt_payoffDet_left f (pressDysonDet_onesVec_ne_zero hN hp hp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).add_const C)).gradient

private noncomputable def actionSwapCLM (N : ℕ) : StrategySpace N →L[ℝ] StrategySpace N :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Fin.revPerm : Equiv.Perm (Fin (2 ^ (2 * N))))).toContinuousLinearEquiv.toContinuousLinearMap

private theorem actionSwapCLM_apply {N : ℕ} (v : StrategySpace N) :
    actionSwapCLM N v = matVec (actionSwapMatrix N) v := by
  ext i; simp [actionSwapCLM]

private theorem hasFDerivAt_actionSwapStrategy {N : ℕ} (p : StrategySpace N) :
    HasFDerivAt actionSwapStrategy (-actionSwapCLM N) p := by
  have hφ : actionSwapStrategy = fun x : StrategySpace N ↦ onesVec N - actionSwapCLM N x := by
    ext x i; simp [actionSwapCLM_apply]
  rw [hφ]
  have h1 := (hasFDerivAt_const (onesVec N) p).sub (actionSwapCLM N).hasFDerivAt
  convert h1 using 1; ext u; simp

private theorem hasGradientAt_comp_actionSwapStrategy {N : ℕ} {g : StrategySpace N → ℝ}
    {v p : StrategySpace N} (hg : HasGradientAt g v (actionSwapStrategy p)) :
    HasGradientAt (fun x ↦ g (actionSwapStrategy x)) (-matVec (actionSwapMatrix N) v) p := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp p (hasFDerivAt_actionSwapStrategy p)).congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    InnerProductSpace.toDual_apply_apply, actionSwapCLM_apply]
  have horth := inner_matVec_orthogonal (symmMatrix_mem_orthogonalGroup N 7) v
    (matVec (actionSwapMatrix N) u)
  have hinv : matVec (actionSwapMatrix N) (matVec (actionSwapMatrix N) u) = u := by ext i; simp
  rw [hinv] at horth; linarith

/-- **Vector-field $\mathbb{Z}_2$-equivariance (Eq. (4.3), `main.tex:1352`)**: for $N \ge 1$ and any
equal-gains matrix $U$, $F(\mathbf{1}_N - J_N^8 \mathbf{p}) = J_N^8 F(\mathbf{p})$ on $C_N$. -/
theorem adaptiveField_actionSwapStrategy {N : ℕ} (hN : 1 ≤ N) {U : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : HasEqualGains U) {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    adaptiveField N (payoffVec N U) (actionSwapStrategy p) =
      matVec (actionSwapMatrix N) (adaptiveField N (payoffVec N U) p) := by
  let f := payoffVec N U
  have hy := actionSwapStrategy_mem_openStrategyCube hp
  have hg : HasGradientAt (fun w ↦ payoffDet N f w (actionSwapStrategy p))
      (adaptiveField N f (actionSwapStrategy p)) (actionSwapStrategy p) := by
    rw [adaptiveField_def]
    exact (differentiableAt_payoffDet_left f (pressDysonDet_onesVec_ne_zero hN hy hy)).hasGradientAt
  have hcomp := hasGradientAt_comp_actionSwapStrategy hg
  have hev : (fun x ↦ payoffDet N f (actionSwapStrategy x) (actionSwapStrategy p)) =ᶠ[nhds p]
      (fun x ↦ payoffDet N (-f + (U 0 0 + U 1 1) • onesVec N) x p) := by
    filter_upwards [(isOpen_openStrategyCube N).mem_nhds hp] with x hx
    rw [payoffDet_actionSwapStrategy_eq hN hx hp f, neg_payoffVec_add_ones_eq_actionSwap hN hU]
  have hgrad_eq : gradient (fun x ↦ payoffDet N (-f + (U 0 0 + U 1 1) • onesVec N) x p) p =
      -matVec (actionSwapMatrix N) (adaptiveField N f (actionSwapStrategy p)) :=
    (hev.symm.gradient_eq).trans hcomp.gradient
  rw [← adaptiveField_def, adaptiveField_add_smul_ones hN (-f) _ hp,
    adaptiveField_neg_left] at hgrad_eq
  have hneg := congrArg (fun v ↦ matVec (actionSwapMatrix N) (-v)) hgrad_eq
  have hinv : ∀ u : StrategySpace N,
      matVec (actionSwapMatrix N) (matVec (actionSwapMatrix N) u) = u := fun u ↦ by ext i; simp
  simpa [hinv] using hneg.symm

/-- **Theorem 4.2 (`\label{st:exchange}`, `main.tex:1271-1274`, repaired sign in last slot)**:
for $N \ge 1$ and equal-gains $U$, if $\gamma$ is a trajectory in $C_N$ on $I$, then
$t \mapsto \mathbf{1}_N - J_N^8 \gamma(-t)$ is a trajectory on $\{t \mid -t \in I\}$. -/
theorem isTrajectoryOn_actionSwapStrategy_neg {N : ℕ} (hN : 1 ≤ N)
    {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : HasEqualGains U) {I : Set ℝ}
    {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (adaptiveField N (payoffVec N U)) I γ)
    (hc : ∀ t ∈ I, γ t ∈ openStrategyCube N) :
    IsTrajectoryOn (adaptiveField N (payoffVec N U)) {t | -t ∈ I}
      (fun t ↦ actionSwapStrategy (γ (-t))) := by
  rw [isTrajectoryOn_iff] at hγ ⊢; intro t ht
  have hneg : HasDerivAt (fun s ↦ γ (-s)) (-adaptiveField N (payoffVec N U) (γ (-t))) t := by
    have h1 := (hγ (-t) ht).scomp t (hasDerivAt_id t).neg
    rw [neg_one_smul] at h1; exact h1
  have hcomp := (hasFDerivAt_actionSwapStrategy (γ (-t))).comp_hasDerivAt t hneg
  rw [neg_apply, map_neg, neg_neg, actionSwapCLM_apply,
    ← adaptiveField_actionSwapStrategy hN hU (hc (-t) ht)] at hcomp
  exact hcomp

/-- **Theorem 4.2 for donation games (`main.tex:1271-1274`)**: specialization to
`donationStageMatrix b c`. -/
theorem isTrajectoryOn_actionSwapStrategy_neg_donation {N : ℕ} (hN : 1 ≤ N) (b c : ℝ)
    {I : Set ℝ} {γ : ℝ → StrategySpace N}
    (hγ : IsTrajectoryOn (adaptiveField N (payoffVec N (donationStageMatrix b c))) I γ)
    (hc : ∀ t ∈ I, γ t ∈ openStrategyCube N) :
    IsTrajectoryOn (adaptiveField N (payoffVec N (donationStageMatrix b c))) {t | -t ∈ I}
      (fun t ↦ actionSwapStrategy (γ (-t))) :=
  isTrajectoryOn_actionSwapStrategy_neg hN (hasEqualGains_donationStageMatrix b c) hγ hc

/-- **Theorem 4.1 (`main.tex:1266-1268`, repaired fourth component $1 - p_{CC}(-t)$)**: memory-1
$\mathbb{Z}_2$-symmetry $(1 - p_{DD}(-t), 1 - p_{DC}(-t), 1 - p_{CD}(-t), 1 - p_{CC}(-t))$. -/
theorem isTrajectoryOn_actionSwapStrategy_neg_mem1 (b c : ℝ) {I : Set ℝ}
    {γ : ℝ → StrategySpace 1}
    (hγ : IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c))) I γ)
    (hc : ∀ t ∈ I, γ t ∈ openStrategyCube 1) :
    IsTrajectoryOn (adaptiveField 1 (payoffVec 1 (donationStageMatrix b c))) {t | -t ∈ I}
      (fun t ↦ toStrategy
        ![1 - (γ (-t)).ofLp 3, 1 - (γ (-t)).ofLp 2,
          1 - (γ (-t)).ofLp 1, 1 - (γ (-t)).ofLp 0]) := by
  have hswap : ∀ p : StrategySpace 1, actionSwapStrategy p =
      toStrategy ![1 - p.ofLp 3, 1 - p.ofLp 2, 1 - p.ofLp 1, 1 - p.ofLp 0] := fun p ↦ by
    ext i; fin_cases i <;> simp
  simpa [hswap] using isTrajectoryOn_actionSwapStrategy_neg_donation (by decide) b c hγ hc

/-! ### Sections 4.2.4 & 4.2.2: Theorem 4.14, Lemma 4.6, Eq. (4.5), and Lemma 4.16 -/

/-- **Theorem 4.14(1) (general non-singular locus, `main.tex:1620-1630`)**: whenever the
Press–Dyson denominator at $(\mathbf{p}, \mathbf{p})$ is nonzero, $\dot{\mathbf{p}} =
\dot{\mathbf{p}}_a + \dot{\mathbf{p}}_s$. -/
theorem adaptiveField_eq_antisymm_add_symm_of_ne_zero {N : ℕ} (f : StrategySpace N)
    {p : StrategySpace N} (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    adaptiveField N f p = antisymmAdaptiveField N f p + symmAdaptiveField N f p := by
  rw [adaptiveField_def, antisymmAdaptiveField_def, symmAdaptiveField_def]
  have ha : DifferentiableAt ℝ (fun x ↦ antisymmPayoffDet N f x p) p := by
    simp_rw [antisymmPayoffDet_eq_payoffDet]; exact differentiableAt_payoffDet_left _ hdet
  have hs : DifferentiableAt ℝ (fun x ↦ symmPayoffDet N f x p) p := by
    simp_rw [symmPayoffDet_eq_payoffDet]; exact differentiableAt_payoffDet_left _ hdet
  have hsum : (fun x ↦ payoffDet N f x p) =
      fun x ↦ antisymmPayoffDet N f x p + symmPayoffDet N f x p := by
    ext x; rw [payoffDet_eq_symm_add_antisymm, add_comm]
  rw [hsum]
  have ha' := hasGradientAt_iff_hasFDerivAt.mp ha.hasGradientAt
  have hs' := hasGradientAt_iff_hasFDerivAt.mp hs.hasGradientAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by rw [map_add]; exact ha'.add hs')).gradient

/-- **Theorem 4.14(1) (`\label{st: decomposition memory N dynamics}`, `main.tex:1620-1630`)**:
on $C_N = (0, 1)^{2^{2N}}$ ($N \ge 1$), $\dot{\mathbf{p}} = \dot{\mathbf{p}}_a +
\dot{\mathbf{p}}_s$. -/
theorem adaptiveField_eq_antisymm_add_symm {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    adaptiveField N f p = antisymmAdaptiveField N f p + symmAdaptiveField N f p :=
  adaptiveField_eq_antisymm_add_symm_of_ne_zero f (pressDysonDet_onesVec_ne_zero hN hp hp)

/-- **Theorem 4.14(2) (general non-singular locus, `main.tex:1631`)**: $\dot{\mathbf{p}}_s$ is the
gradient of $\mathbf{p} \mapsto \frac{1}{2} A_s(\mathbf{p}, \mathbf{p})$. -/
theorem symmAdaptiveField_eq_gradient_diag_of_ne_zero {N : ℕ} (f : StrategySpace N)
    {p : StrategySpace N} (hdet : pressDysonDet N (onesVec N) p p ≠ 0) :
    symmAdaptiveField N f p = gradient (fun x ↦ (1 / 2 : ℝ) * symmPayoffDet N f x x) p := by
  rw [symmAdaptiveField_def]
  let fs : StrategySpace N := (1 / 2 : ℝ) • (f + matVec (playerSwapMatrix N) f)
  let G : StrategySpace N × StrategySpace N → ℝ := fun z ↦ symmPayoffDet N f z.1 z.2
  have hG_diff : DifferentiableAt ℝ G (p, p) := by
    have heq : G = fun z ↦ payoffDet N fs z.1 z.2 := by
      ext z; exact symmPayoffDet_eq_payoffDet N f z.1 z.2
    rw [heq]; exact differentiableAt_payoffDet_pair fs hdet
  let L := fderiv ℝ G (p, p)
  have hG : HasFDerivAt G L (p, p) := hG_diff.hasFDerivAt
  let P1 : StrategySpace N →L[ℝ] StrategySpace N × StrategySpace N :=
    ContinuousLinearMap.inl ℝ (StrategySpace N) (StrategySpace N)
  let P2 : StrategySpace N →L[ℝ] StrategySpace N × StrategySpace N :=
    ContinuousLinearMap.inr ℝ (StrategySpace N) (StrategySpace N)
  have h1 : HasFDerivAt (fun x : StrategySpace N ↦ (x, p)) P1 p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const p p)
  have h2 : HasFDerivAt (fun x : StrategySpace N ↦ (p, x)) P2 p :=
    (hasFDerivAt_const p p).prodMk (hasFDerivAt_id p)
  have hinl : HasFDerivAt (fun x ↦ G (x, p)) (L.comp P1) p :=
    HasFDerivAt.comp (f := fun x ↦ (x, p)) (g := G) p hG h1
  have hinr : HasFDerivAt (fun x ↦ G (p, x)) (L.comp P2) p :=
    HasFDerivAt.comp (f := fun x ↦ (p, x)) (g := G) p hG h2
  have hL_eq : L.comp P2 = L.comp P1 := by
    rw [show (fun x ↦ G (p, x)) = fun x ↦ G (x, p) from
      funext fun x ↦ symmPayoffDet_comm N f p x] at hinr
    exact hinr.unique hinl
  have hd : HasFDerivAt (fun x : StrategySpace N ↦ (x, x))
      ((ContinuousLinearMap.id ℝ (StrategySpace N)).prod
        (ContinuousLinearMap.id ℝ (StrategySpace N))) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_id p)
  have hdiag : HasFDerivAt (fun x ↦ G (x, x))
      (L.comp ((ContinuousLinearMap.id ℝ (StrategySpace N)).prod
        (ContinuousLinearMap.id ℝ (StrategySpace N)))) p :=
    HasFDerivAt.comp (f := fun x ↦ (x, x)) (g := G) p hG hd
  have hhalf : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * G (x, x)) (L.comp P1) p := by
    have hcm := hdiag.const_mul (1 / 2 : ℝ)
    refine hcm.congr_fderiv ?_
    ext u
    have hprod : ((ContinuousLinearMap.id ℝ (StrategySpace N)).prod
        (ContinuousLinearMap.id ℝ (StrategySpace N))) u = P1 u + P2 u := by
      simp [P1, P2]
    have hlu : L (P2 u) = L (P1 u) := DFunLike.congr_fun hL_eq u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hprod, map_add, hlu]
    ring
  exact (hasFDerivAt_iff_hasGradientAt.mp hinl).gradient.trans
    (hasFDerivAt_iff_hasGradientAt.mp hhalf).gradient.symm

/-- **Theorem 4.14(2) (`\label{st: decomposition memory N dynamics}`, `main.tex:1631`)**: on
$C_N = (0, 1)^{2^{2N}}$ ($N \ge 1$), $\dot{\mathbf{p}}_s = \nabla (\frac{1}{2} A_s(\mathbf{p},
\mathbf{p}))$. -/
theorem symmAdaptiveField_eq_gradient_diag {N : ℕ} (hN : 1 ≤ N) (f : StrategySpace N)
    {p : StrategySpace N} (hp : p ∈ openStrategyCube N) :
    symmAdaptiveField N f p = gradient (fun x ↦ (1 / 2 : ℝ) * symmPayoffDet N f x x) p :=
  symmAdaptiveField_eq_gradient_diag_of_ne_zero f (pressDysonDet_onesVec_ne_zero hN hp hp)

/-- **Lemma 4.6 (`main.tex:1444-1461`)**: memory-1 decomposition $\dot{\mathbf{p}} =
\dot{\mathbf{p}}_a + \dot{\mathbf{p}}_s$ and gradient structure of $\dot{\mathbf{p}}_s$ on
$C_1 = (0, 1)^4$. -/
theorem adaptiveField_one_decomp_and_gradient (f : StrategySpace 1) {p : StrategySpace 1}
    (hp : p ∈ openStrategyCube 1) :
    adaptiveField 1 f p = antisymmAdaptiveField 1 f p + symmAdaptiveField 1 f p ∧
      symmAdaptiveField 1 f p = gradient (fun x ↦ (1 / 2 : ℝ) * symmPayoffDet 1 f x x) p :=
  ⟨adaptiveField_eq_antisymm_add_symm (by decide) f hp,
    symmAdaptiveField_eq_gradient_diag (by decide) f hp⟩

/-- **Eq. (4.5) (`\label{eq: Asym}`, `main.tex:1410-1440`)**: $4 \times 4$ Press–Dyson determinant
representations of $A_s(\mathbf{p}, \mathbf{q})$ and $A_a(\mathbf{p}, \mathbf{q})$ in memory 1. -/
theorem symm_and_antisymmPayoffDet_one_eq_pressDyson4x4 (f p q : StrategySpace 1) :
    symmPayoffDet 1 f p q =
        (pressDysonMatrix1 p q
          (toStrategy ![f.ofLp 0, (f.ofLp 1 + f.ofLp 2) / 2,
            (f.ofLp 1 + f.ofLp 2) / 2, f.ofLp 3])).det /
        (pressDysonMatrix1 p q (onesVec 1)).det ∧
      antisymmPayoffDet 1 f p q =
        (pressDysonMatrix1 p q
          (toStrategy ![0, (f.ofLp 1 - f.ofLp 2) / 2,
            (f.ofLp 2 - f.ofLp 1) / 2, 0])).det /
        (pressDysonMatrix1 p q (onesVec 1)).det := by
  constructor
  · have hv : (1 / 2 : ℝ) • (f + matVec (playerSwapMatrix 1) f) =
        toStrategy ![f.ofLp 0, (f.ofLp 1 + f.ofLp 2) / 2,
          (f.ofLp 1 + f.ofLp 2) / 2, f.ofLp 3] := by
      ext i
      rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, matVec_apply,
        playerSwapMatrix_mulVec_apply, dualState_one_apply, toStrategy_apply]
      fin_cases i <;> simp <;> ring
    rw [symmPayoffDet_eq_payoffDet, hv, payoffDet_one_eq_pressDyson4x4]
  · have hv : (1 / 2 : ℝ) • (f - matVec (playerSwapMatrix 1) f) =
        toStrategy ![0, (f.ofLp 1 - f.ofLp 2) / 2,
          (f.ofLp 2 - f.ofLp 1) / 2, 0] := by
      ext i
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, matVec_apply,
        playerSwapMatrix_mulVec_apply, dualState_one_apply, toStrategy_apply]
      fin_cases i <;> simp <;> ring
    rw [antisymmPayoffDet_eq_payoffDet, hv, payoffDet_one_eq_pressDyson4x4]

/-- Parameter-independent memory-$N$ basis vector for $\mathbf{f}_N + J_N^2 \mathbf{f}_N$ in the
donation game (`main.tex:1640-1645`). -/
noncomputable def donationSymmVec (N : ℕ) : StrategySpace N :=
  toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N,
    (if roundPair N i k = 0 then (2 : ℝ) else if roundPair N i k = 3 then 0 else 1)

theorem donationSymmVec_def (N : ℕ) :
    donationSymmVec N = toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N,
      (if roundPair N i k = 0 then (2 : ℝ) else if roundPair N i k = 3 then 0 else 1) := by rfl

/-- Parameter-independent memory-$N$ basis vector for $\mathbf{f}_N - J_N^2 \mathbf{f}_N$ in the
donation game (`main.tex:1640-1645`). -/
noncomputable def donationAntisymmVec (N : ℕ) : StrategySpace N :=
  toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N,
    (if roundPair N i k = 1 then (1 : ℝ) else if roundPair N i k = 2 then -1 else 0)

theorem donationAntisymmVec_def (N : ℕ) :
    donationAntisymmVec N = toStrategy fun i ↦ (1 / (N : ℝ)) * ∑ k : Fin N,
      (if roundPair N i k = 1 then (1 : ℝ) else if roundPair N i k = 2 then -1 else 0) := by rfl

private theorem roundPair_dualState (N : ℕ) (i : Fin (2 ^ (2 * N))) (k : Fin N) :
    roundPair N (dualState N i) k = swapCDDC (roundPair N i k) := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    have h4 : ∀ m : ℕ, 4 ^ m = 2 ^ (2 * m) := fun m ↦ by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by rw [Nat.mul_add, pow_add]; ring
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
    · have h0 : ∀ j : Fin (2 ^ (2 * (n + 1))),
          roundPair (n + 1) j 0 = (splitOldestRound n j).1 := fun j ↦ by
        ext; rw [val_roundPair, splitOldestRound_fst_val]
        simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, h4]
        have : 0 < 2 ^ (2 * n) := by positivity
        have hj : j.val < 4 * 2 ^ (2 * n) := by rw [← hpow]; exact j.isLt
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by linarith))
      rw [h0, h0, dualState_succ, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst]
    · have hs : ∀ j : Fin (2 ^ (2 * (n + 1))),
          roundPair (n + 1) j m.succ = roundPair n (splitOldestRound n j).2 m := fun j ↦ by
        ext; rw [val_roundPair, val_roundPair, splitOldestRound_snd_val]
        rw [show n + 1 - 1 - m.succ.val = n - 1 - m.val by
          have := m.isLt; simp only [Fin.val_succ]; omega, h4]
        let B := 2 ^ (2 * (n - 1 - m.val))
        obtain ⟨K, hK⟩ : 4 * B ∣ 2 ^ (2 * n) := by
          rw [show 4 * B = 2 ^ (2 * (n - 1 - m.val + 1)) by
            dsimp [B]; rw [Nat.mul_add, pow_add]; ring]
          exact Nat.pow_dvd_pow 2 (by have := m.isLt; omega)
        have hj_eq : j.val = (j.val % 2 ^ (2 * n)) + ((j.val / 2 ^ (2 * n)) * K * 4) * B := by
          have := Nat.div_add_mod j.val (2 ^ (2 * n))
          have : 2 ^ (2 * n) * (j.val / 2 ^ (2 * n)) =
              ((j.val / 2 ^ (2 * n)) * K * 4) * B := by rw [hK]; ring
          linarith
        conv_lhs => rw [hj_eq]
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      rw [hs, hs, ← ih]; congr 1
      rw [dualState_succ, Equiv.trans_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_snd]

/-- **Lemma 4.16 (explicit formulas, `main.tex:1640-1645`)**: in the memory-$N$ donation game,
$\mathbf{f}_N + J_N^2 \mathbf{f}_N = (b - c) \mathbf{v}_N$ and
$\mathbf{f}_N - J_N^2 \mathbf{f}_N = -(b + c) \mathbf{w}_N$. -/
theorem donation_payoffVec_playerSwap_eq (N : ℕ) (b c : ℝ) :
    payoffVec N (donationStageMatrix b c) +
        matVec (playerSwapMatrix N) (payoffVec N (donationStageMatrix b c)) =
      (b - c) • donationSymmVec N ∧
    payoffVec N (donationStageMatrix b c) -
        matVec (playerSwapMatrix N) (payoffVec N (donationStageMatrix b c)) =
      -(b + c) • donationAntisymmVec N := by
  constructor
  · ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matVec_apply,
      playerSwapMatrix_mulVec_apply, payoffVec_apply, donationSymmVec_def, toStrategy_apply]
    rw [← mul_add, ← mul_assoc, mul_comm (b - c) (1 / (N : ℝ)), mul_assoc]
    congr 1; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [roundPair_dualState]; rcases h : roundPair N i k with ⟨d, hd⟩
    interval_cases d <;> simp <;> ring
  · ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, matVec_apply,
      playerSwapMatrix_mulVec_apply, payoffVec_apply, donationAntisymmVec_def, toStrategy_apply]
    rw [← mul_sub, ← mul_assoc, mul_comm (-(b + c)) (1 / (N : ℝ)), mul_assoc]
    congr 1; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [roundPair_dualState]; rcases h : roundPair N i k with ⟨d, hd⟩
    interval_cases d
    · simp only [Fin.zero_eta, swapCDDC_zero, stageRoundPayoff_zero, sub_self, Fin.reduceEq,
        ↓reduceIte, mul_zero]
    · simp only [Fin.mk_one, swapCDDC_one, stageRoundPayoff_one, stageRoundPayoff_two,
        donationStageMatrix_def, Matrix.of_apply, ↓reduceIte, mul_one]; ring
    · simp only [Fin.reduceFinMk, swapCDDC_two, stageRoundPayoff_two, stageRoundPayoff_one,
        donationStageMatrix_def, Matrix.of_apply, Fin.reduceEq, ↓reduceIte, mul_neg, mul_one]; ring
    · simp only [Fin.reduceFinMk, swapCDDC_three, stageRoundPayoff_three, sub_self, Fin.reduceEq,
        ↓reduceIte, mul_zero]

/-- **Lemma 4.16 (`main.tex:1640-1645`)**: for $N \ge 1$, $\mathbf{f}_N + J_N^2 \mathbf{f}_N$ is
proportional to $b - c$ and $\mathbf{f}_N - J_N^2 \mathbf{f}_N$ is proportional to $-(b + c)$,
with explicit nonzero basis vectors. -/
theorem donation_payoffVec_playerSwap {N : ℕ} (hN : 1 ≤ N) :
    (∃ v : StrategySpace N, v ≠ 0 ∧ ∀ b c : ℝ,
      payoffVec N (donationStageMatrix b c) +
        matVec (playerSwapMatrix N) (payoffVec N (donationStageMatrix b c)) = (b - c) • v) ∧
    (∃ w : StrategySpace N, w ≠ 0 ∧ ∀ b c : ℝ,
      payoffVec N (donationStageMatrix b c) -
        matVec (playerSwapMatrix N) (payoffVec N (donationStageMatrix b c)) = -(b + c) • w) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨donationSymmVec N, ?_, fun b c ↦ (donation_payoffVec_playerSwap_eq N b c).1⟩,
    ⟨donationAntisymmVec N, ?_, fun b c ↦ (donation_payoffVec_playerSwap_eq N b c).2⟩⟩
  · intro h0
    have hval := congrArg (fun x : StrategySpace N ↦ x.ofLp 0) h0
    have hrp : ∀ k : Fin N, roundPair N 0 k = 0 := fun k ↦ by ext; simp
    simp only [donationSymmVec_def, toStrategy_apply, hrp, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, PiLp.zero_apply] at hval
    field_simp [hN0] at hval; norm_num at hval
  · intro h0
    have hlt : 1 < 2 ^ (2 * N) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    let i₁ : Fin (2 ^ (2 * N)) := ⟨1, hlt⟩
    have hval := congrArg (fun x : StrategySpace N ↦ x.ofLp i₁) h0
    have hlast : roundPair N i₁ ⟨N - 1, by omega⟩ = 1 := by ext; simp [i₁, val_roundPair]
    have hprev : ∀ k : Fin N, k ≠ ⟨N - 1, by omega⟩ → roundPair N i₁ k = 0 := fun k hk ↦ by
      ext
      have hklt : k.val < N - 1 := by
        have hkne : k.val ≠ N - 1 := fun h ↦ hk (Fin.ext h)
        have := k.isLt; omega
      have hpow : 4 ≤ 4 ^ (N - 1 - k.val) :=
        (by norm_num : 4 = 4 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      simp only [i₁, val_roundPair, Fin.val_zero]
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide) hpow), Nat.zero_mod]
    simp only [donationAntisymmVec_def, toStrategy_apply, PiLp.zero_apply] at hval
    rw [Finset.sum_eq_single ⟨N - 1, by omega⟩] at hval
    · simp only [hlast, ↓reduceIte, mul_one, one_div] at hval
      exact absurd hval (by simp [hN0])
    · intro k _ hk; rw [hprev k hk]; norm_num
    · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2411_09535
