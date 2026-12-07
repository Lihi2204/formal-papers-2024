module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, E. A. Sánchez Pérez, S. Sanjuan,
   "Eccentric $p-$summing Lipschitz operators and integral inequalities on metric spaces and
   graphs", arXiv:2410.21082, https://arxiv.org/abs/2410.21082. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2410_21082.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Ordering of Sequence Proximities, Elementary Molecules, and $k$-Norming Sets

Formalization of Remark `rem1` and Section 2 of R. Arnau, E. A. Sánchez Pérez, and S. Sanjuan,
*Eccentric $p$-summing Lipschitz operators and integral inequalities on metric spaces and graphs*,
`arXiv:2410.21082v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_21082.PointedLipUnitBall`: the closed unit ball $B_{M^\#}$ of $1$-Lipschitz
  real functions vanishing at a basepoint $z \in M$.
* `Papers.arxiv_2410_21082.sSup_abs_distDiffFunc_sub`: the distance-difference functionals
  $\{f_y : y \in M\}$ are norming on elementary molecules $\delta_{x_1} - \delta_{x_2}$.
* `Papers.arxiv_2410_21082.sSup_abs_moleculeEval_distDiffFunc_fourPoint` and
  `Papers.arxiv_2410_21082.sSup_abs_moleculeEval_pointedLipUnitBall_fourPoint`: the $4$-point
  discrete metric counterexample showing that $\{f_y : y \in M\}$ need not be norming on general
  molecules in the Arens–Eells space.
* `Papers.arxiv_2410_21082.seqEccClose_mono`,
  `Papers.arxiv_2410_21082.seqEccClose_le_seqWeakClose`,
  `Papers.arxiv_2410_21082.seqWeakClose_le_seqAbsClose`, and their infinite-sequence counterparts
  `infSeqEccClose_mono`, `infSeqEccClose_le_infSeqWeakClose`, `infSeqWeakClose_le_infSeqAbsClose`:
  the fundamental ordering $D^S_{p,cc} \le D^T_{p,cc} \le D_{p,wc} \le D_{p,ac}$.
* `Papers.arxiv_2410_21082.IsKNormingDiffFuncs` and
  `Papers.arxiv_2410_21082.seqWeakClose_le_mul_seqEccClose`: when $\{f_y : y \in S\}$ is
  $k$-norming on finite molecules, $D_{p,wc} \le k \, D^S_{p,cc}$ for all $1 \le p$.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2410_21082

section PointedLipBall

/-- The closed unit ball $B_{M^\#}$ of the pointed Lipschitz dual $\mathrm{Lip}_0(M)$ with
basepoint $z \in M$, consisting of $1$-Lipschitz real functions vanishing at $z$. -/
@[expose]
def PointedLipUnitBall (M : Type*) [PseudoMetricSpace M] (z : M) : Type _ :=
  {f : M → ℝ // LipschitzWith 1 f ∧ f z = 0}

variable {M : Type*} [PseudoMetricSpace M]

/-- The pointed distance-difference functional $f_y(x) = d(x, y) - d(y, z)$ viewed as an element
of `PointedLipUnitBall M z`. -/
@[expose]
def distDiffBallElement (z y : M) : PointedLipUnitBall M z :=
  ⟨distDiffFunc z y, lipschitzWith_distDiffFunc z y, distDiffFunc_base z y⟩

@[simp]
lemma distDiffBallElement_coe (z y : M) :
    (distDiffBallElement z y).1 = distDiffFunc z y := rfl

/-- The functionals $\{f_y : y \in M\} \subseteq B_{M^\#}$ are norming on elementary molecules
$\delta_{x_1} - \delta_{x_2}$, recovering the pseudodistance $d(x_1, x_2)$. -/
theorem sSup_abs_distDiffFunc_sub (z x₁ x₂ : M) :
    sSup (Set.range fun y : M ↦ |distDiffFunc z y x₁ - distDiffFunc z y x₂|) = dist x₁ x₂ := by
  have hsub : ∀ y : M, distDiffFunc z y x₁ - distDiffFunc z y x₂ = dist x₁ y - dist x₂ y := by
    intro y
    simp [distDiffFunc_def]
  have hrange :
      (Set.range fun y : M ↦ |distDiffFunc z y x₁ - distDiffFunc z y x₂|) =
        Set.range fun y : (Set.univ : Set M) ↦ |dist x₁ y.1 - dist x₂ y.1| := by
    ext r
    simp only [Set.mem_range, hsub, Subtype.exists, Set.mem_univ, exists_true_left]
  rw [hrange, ← eccentricDist_def, eccentricDist_univ]

/-- Pairing of a finitely supported $0$-chain (molecule) $\gamma \in \mathbb{R}^{(M)}$ with a real
function $f : M \to \mathbb{R}$, given by $\langle \gamma, f \rangle = \sum_{x} \gamma(x) f(x)$. -/
@[expose]
def moleculeEval {α : Type*} (γ : α →₀ ℝ) (f : α → ℝ) : ℝ :=
  γ.sum fun x c ↦ c * f x

lemma moleculeEval_def {α : Type*} (γ : α →₀ ℝ) (f : α → ℝ) :
    moleculeEval γ f = γ.sum fun x c ↦ c * f x := rfl

end PointedLipBall

section DiscreteFourPointCounterexample

/-- The discrete distance function on `Fin 4`, taking value $0$ on the diagonal and $1$ on
distinct points. -/
@[expose]
def discreteDistFin4 (a b : Fin 4) : ℝ :=
  if a = b then 0 else 1

/-- The discrete metric space structure on `Fin 4` with distance `discreteDistFin4`. -/
@[expose, instance_reducible]
def discreteMetricSpaceFin4 : MetricSpace (Fin 4) where
  dist := discreteDistFin4
  dist_self a := by simp [discreteDistFin4]
  dist_comm a b := by simp [discreteDistFin4, eq_comm]
  dist_triangle a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [discreteDistFin4]
  eq_of_dist_eq_zero {a b} h := by
    simp only [discreteDistFin4, ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not] at h
    exact h

/-- Local discrete metric space instance on `Fin 4`. -/
local instance instDiscreteMetricSpaceFin4 : MetricSpace (Fin 4) := discreteMetricSpaceFin4

private lemma discreteFin4_dist_eq (a b : Fin 4) : dist a b = if a = b then 0 else 1 := rfl

/-- The balanced molecule
$\gamma = \frac{1}{2}(\delta_0 - \delta_1) + \frac{1}{2}(\delta_2 - \delta_3)$ on `Fin 4`. -/
@[expose]
noncomputable def balancedFourPointMolecule : Fin 4 →₀ ℝ :=
  (1 / 2 : ℝ) • (Finsupp.single 0 1 - Finsupp.single 1 1) +
    (1 / 2 : ℝ) • (Finsupp.single 2 1 - Finsupp.single 3 1)

@[simp]
theorem moleculeEval_balancedFourPointMolecule (f : Fin 4 → ℝ) :
    moleculeEval balancedFourPointMolecule f =
      (1 / 2 : ℝ) * (f 0 - f 1) + (1 / 2 : ℝ) * (f 2 - f 3) := by
  rw [moleculeEval_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fin.sum_univ_four]
  simp only [balancedFourPointMolecule, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
    Finsupp.single_apply, smul_eq_mul]
  norm_num
  ring

/-- For every point $y \in \{0, 1, 2, 3\}$ and any basepoint $z$, pairing the balanced molecule
$\gamma = \frac{1}{2}(\delta_0 - \delta_1) + \frac{1}{2}(\delta_2 - \delta_3)$ with $f_y$ gives
$|\langle \gamma, f_y \rangle| = 1/2$. -/
theorem abs_moleculeEval_balancedFourPoint_distDiffFunc (z y : Fin 4) :
    |moleculeEval balancedFourPointMolecule (distDiffFunc z y)| = 1 / 2 := by
  rw [moleculeEval_balancedFourPointMolecule]
  simp only [distDiffFunc_def, sub_sub_sub_cancel_right, discreteFin4_dist_eq]
  fin_cases y <;> norm_num

/-- On the $4$-point discrete metric space, the supremum of $|\langle \gamma, f_y \rangle|$ over
all distance-difference functionals $f_y$ ($y \in \{0, 1, 2, 3\}$) is $1/2$. -/
theorem sSup_abs_moleculeEval_distDiffFunc_fourPoint (z : Fin 4) :
    sSup (Set.range fun y : Fin 4 ↦
      |moleculeEval balancedFourPointMolecule (distDiffFunc z y)|) = 1 / 2 := by
  have hrange :
      (Set.range fun y : Fin 4 ↦
        |moleculeEval balancedFourPointMolecule (distDiffFunc z y)|) = {1 / 2} := by
    ext r
    simp only [Set.mem_range, abs_moleculeEval_balancedFourPoint_distDiffFunc z, exists_const,
      Set.mem_singleton_iff, eq_comm]
  rw [hrange, csSup_singleton]

private lemma abs_moleculeEval_balancedFourPoint_le_one {z : Fin 4}
    (f : PointedLipUnitBall (Fin 4) z) :
    |moleculeEval balancedFourPointMolecule f.1| ≤ 1 := by
  rw [moleculeEval_balancedFourPointMolecule]
  have hf := lipschitzWith_iff_dist_le_mul.mp f.2.1
  have h01 : |f.1 0 - f.1 1| ≤ 1 := by
    simpa [Real.dist_eq, discreteFin4_dist_eq] using hf 0 1
  have h23 : |f.1 2 - f.1 3| ≤ 1 := by
    simpa [Real.dist_eq, discreteFin4_dist_eq] using hf 2 3
  calc
    |(1 / 2 : ℝ) * (f.1 0 - f.1 1) + (1 / 2 : ℝ) * (f.1 2 - f.1 3)|
        ≤ |(1 / 2 : ℝ) * (f.1 0 - f.1 1)| + |(1 / 2 : ℝ) * (f.1 2 - f.1 3)| :=
          abs_add_le _ _
    _ = (1 / 2 : ℝ) * |f.1 0 - f.1 1| + (1 / 2 : ℝ) * |f.1 2 - f.1 3| := by
          simp [abs_mul]
    _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith
    _ = 1 := by norm_num

private noncomputable def fourPointWitnessFun (z : Fin 4) : Fin 4 → ℝ :=
  if z = 1 ∨ z = 3 then
    fun i ↦ if i = 0 ∨ i = 2 then 1 else 0
  else
    fun i ↦ if i = 0 ∨ i = 2 then 0 else -1

private lemma fourPointWitnessFun_lipschitz (z : Fin 4) :
    LipschitzWith 1 (fourPointWitnessFun z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, discreteFin4_dist_eq, fourPointWitnessFun]
  fin_cases z <;> fin_cases a <;> fin_cases b <;> norm_num

private lemma fourPointWitnessFun_base (z : Fin 4) : fourPointWitnessFun z z = 0 := by
  simp only [fourPointWitnessFun]
  fin_cases z <;> norm_num

private lemma abs_moleculeEval_fourPointWitnessFun (z : Fin 4) :
    |moleculeEval balancedFourPointMolecule (fourPointWitnessFun z)| = 1 := by
  rw [moleculeEval_balancedFourPointMolecule]
  simp only [fourPointWitnessFun]
  fin_cases z <;> norm_num

/-- On the $4$-point discrete metric space, the Arens–Eells dual norm of the balanced molecule
$\gamma = \frac{1}{2}(\delta_0 - \delta_1) + \frac{1}{2}(\delta_2 - \delta_3)$ equals $1$ for
every choice of basepoint $z \in \{0, 1, 2, 3\}$, strictly exceeding the supremum $1/2$ over
$\{f_y : y \in \{0, 1, 2, 3\}\}$. -/
theorem sSup_abs_moleculeEval_pointedLipUnitBall_fourPoint (z : Fin 4) :
    sSup (Set.range fun f : PointedLipUnitBall (Fin 4) z ↦
      |moleculeEval balancedFourPointMolecule f.1|) = 1 := by
  have hbdd :
      BddAbove (Set.range fun f : PointedLipUnitBall (Fin 4) z ↦
        |moleculeEval balancedFourPointMolecule f.1|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact abs_moleculeEval_balancedFourPoint_le_one f
  let fwit : PointedLipUnitBall (Fin 4) z :=
    ⟨fourPointWitnessFun z, fourPointWitnessFun_lipschitz z, fourPointWitnessFun_base z⟩
  have hne :
      (Set.range fun f : PointedLipUnitBall (Fin 4) z ↦
        |moleculeEval balancedFourPointMolecule f.1|).Nonempty :=
    ⟨_, ⟨fwit, rfl⟩⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨f, rfl⟩
    exact abs_moleculeEval_balancedFourPoint_le_one f
  · calc
      (1 : ℝ) = |moleculeEval balancedFourPointMolecule fwit.1| :=
        (abs_moleculeEval_fourPointWitnessFun z).symm
      _ ≤ sSup (Set.range fun f : PointedLipUnitBall (Fin 4) z ↦
            |moleculeEval balancedFourPointMolecule f.1|) :=
          le_csSup hbdd ⟨fwit, rfl⟩

end DiscreteFourPointCounterexample

section ProximityOrdering

variable {M : Type*} [PseudoMetricSpace M]

/-- Monotonicity of finite-sequence $S$-relative $p$-eccentric proximity with respect to $S$:
if $\emptyset \ne S \subseteq T$, then $D^S_{p,cc}(x^1, x^2) \le D^T_{p,cc}(x^1, x^2)$. -/
theorem seqEccClose_mono {p : ℝ} (hp : 0 < p) {S T : Set M} (hS : S.Nonempty) (hST : S ⊆ T)
    {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqEccClose p S x₁ x₂ ≤ seqEccClose p T x₁ x₂ := by
  have : Nonempty S := hS.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact le_csSup (bddAbove_seqEccClose hp T x₁ x₂) ⟨⟨y.1, hST y.2⟩, rfl⟩

/-- For any nonempty subset $S \subseteq M$ and $p > 0$, finite-sequence $S$-relative
$p$-eccentric proximity is bounded by $p$-weak proximity:
$D^S_{p,cc}(x^1, x^2) \le D_{p,wc}(x^1, x^2)$. -/
theorem seqEccClose_le_seqWeakClose {p : ℝ} (hp : 0 < p) {S : Set M} (hS : S.Nonempty)
    {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqEccClose p S x₁ x₂ ≤ seqWeakClose p x₁ x₂ := by
  have : Nonempty S := hS.to_subtype
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  let fy : {f : M → ℝ // LipschitzWith 1 f} :=
    ⟨distDiffFunc y.1 y.1, lipschitzWith_distDiffFunc y.1 y.1⟩
  have hfy : ∀ i : Fin n, fy.1 (x₁ i) - fy.1 (x₂ i) = dist (x₁ i) y.1 - dist (x₂ i) y.1 := by
    intro i
    simp [fy, distDiffFunc_def]
  calc
    (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)
        = (∑ i, |fy.1 (x₁ i) - fy.1 (x₂ i)| ^ p) ^ (1 / p) := by simp_rw [hfy]
    _ ≤ seqWeakClose p x₁ x₂ := le_csSup (bddAbove_seqWeakClose hp x₁ x₂) ⟨fy, rfl⟩

/-- For any $p > 0$, finite-sequence $p$-weak proximity is bounded by $p$-absolute proximity:
$D_{p,wc}(x^1, x^2) \le D_{p,ac}(x^1, x^2)$. -/
theorem seqWeakClose_le_seqAbsClose {p : ℝ} (hp : 0 < p) {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqWeakClose p x₁ x₂ ≤ seqAbsClose p x₁ x₂ := by
  let f₀ : {f : M → ℝ // LipschitzWith 1 f} :=
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one⟩
  have hne :
      (Set.range fun f : {f : M → ℝ // LipschitzWith 1 f} ↦
        (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)).Nonempty :=
    ⟨_, ⟨f₀, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, rfl⟩
  have hf := lipschitzWith_iff_dist_le_mul.mp f.2
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
    (one_div_nonneg.mpr hp.le)
  refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  simpa [Real.dist_eq] using hf (x₁ i) (x₂ i)

/-- Monotonicity of infinite-sequence $S$-relative $p$-eccentric proximity with respect to $S$:
if $S \subseteq T$, then $D^S_{p,cc}(x^1, x^2) \le D^T_{p,cc}(x^1, x^2)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem infSeqEccClose_mono (p : ℝ) {S T : Set M} (hST : S ⊆ T) (x₁ x₂ : ℕ → M) :
    infSeqEccClose p S x₁ x₂ ≤ infSeqEccClose p T x₁ x₂ :=
  iSup_le fun y ↦ le_iSup_of_le ⟨y.1, hST y.2⟩ le_rfl

/-- For any $S \subseteq M$ and $p \in \mathbb{R}$, infinite-sequence $S$-relative $p$-eccentric
proximity is bounded by $p$-weak proximity in $\mathbb{R}_{\ge 0}^\infty$:
$D^S_{p,cc}(x^1, x^2) \le D_{p,wc}(x^1, x^2)$. -/
theorem infSeqEccClose_le_infSeqWeakClose (p : ℝ) (S : Set M) (x₁ x₂ : ℕ → M) :
    infSeqEccClose p S x₁ x₂ ≤ infSeqWeakClose p x₁ x₂ := by
  refine iSup_le fun y ↦ ?_
  let fy : {f : M → ℝ // LipschitzWith 1 f} :=
    ⟨distDiffFunc y.1 y.1, lipschitzWith_distDiffFunc y.1 y.1⟩
  have hfy : ∀ i : ℕ, fy.1 (x₁ i) - fy.1 (x₂ i) = dist (x₁ i) y.1 - dist (x₂ i) y.1 := by
    intro i
    simp [fy, distDiffFunc_def]
  calc
    (∑' i : ℕ, ENNReal.ofReal |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ p) ^ (1 / p)
        = (∑' i : ℕ, ENNReal.ofReal |fy.1 (x₁ i) - fy.1 (x₂ i)| ^ p) ^ (1 / p) := by
          simp_rw [hfy]
    _ ≤ infSeqWeakClose p x₁ x₂ := le_iSup_of_le fy (by exact le_rfl)

/-- For any $p > 0$, infinite-sequence $p$-weak proximity is bounded by $p$-absolute proximity
in $\mathbb{R}_{\ge 0}^\infty$: $D_{p,wc}(x^1, x^2) \le D_{p,ac}(x^1, x^2)$. -/
theorem infSeqWeakClose_le_infSeqAbsClose {p : ℝ} (hp : 0 < p) (x₁ x₂ : ℕ → M) :
    infSeqWeakClose p x₁ x₂ ≤ infSeqAbsClose p x₁ x₂ := by
  refine iSup_le fun f ↦ ?_
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
  refine tsum_le_tsum fun i ↦ ?_
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
  have hf := lipschitzWith_iff_dist_le_mul.mp f.2
  simpa [Real.dist_eq] using hf (x₁ i) (x₂ i)

end ProximityOrdering

section KNorming

/-- The family $\{f_y : y \in S\} \subseteq B_{M^\#}$ (with basepoint $z \in M$) is $k$-norming
if $k > 0$ and for every finite molecule $\sum_{i=1}^n \lambda_i (\delta_{x^1_i} - \delta_{x^2_i})$,
its supremum pairing over $B_{M^\#}$ is at most $k$ times its supremum pairing over
$\{f_y : y \in S\}$. -/
@[expose]
def IsKNormingDiffFuncs {M : Type*} [PseudoMetricSpace M] (z : M) (S : Set M) (k : ℝ) : Prop :=
  0 < k ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M) (lam : Fin n → ℝ),
    sSup (Set.range fun f : PointedLipUnitBall M z ↦
        |∑ i, lam i * (f.1 (x₁ i) - f.1 (x₂ i))|) ≤
      k * sSup (Set.range fun y : S ↦
        |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|)

variable {M : Type*} [PseudoMetricSpace M]

lemma isKNormingDiffFuncs_iff (z : M) (S : Set M) (k : ℝ) :
    IsKNormingDiffFuncs z S k ↔
      0 < k ∧ ∀ (n : ℕ) (x₁ x₂ : Fin n → M) (lam : Fin n → ℝ),
        sSup (Set.range fun f : PointedLipUnitBall M z ↦
            |∑ i, lam i * (f.1 (x₁ i) - f.1 (x₂ i))|) ≤
          k * sSup (Set.range fun y : S ↦
            |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|) :=
  Iff.rfl

private lemma bddAbove_molecule_ball (z : M) {n : ℕ} (x₁ x₂ : Fin n → M) (lam : Fin n → ℝ) :
    BddAbove (Set.range fun f : PointedLipUnitBall M z ↦
      |∑ i, lam i * (f.1 (x₁ i) - f.1 (x₂ i))|) := by
  refine ⟨∑ i, |lam i| * dist (x₁ i) (x₂ i), ?_⟩
  rintro _ ⟨f, rfl⟩
  have hf := lipschitzWith_iff_dist_le_mul.mp f.2.1
  calc
    |∑ i, lam i * (f.1 (x₁ i) - f.1 (x₂ i))|
        ≤ ∑ i, |lam i * (f.1 (x₁ i) - f.1 (x₂ i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |lam i| * |f.1 (x₁ i) - f.1 (x₂ i)| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |lam i| * dist (x₁ i) (x₂ i) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.dist_eq] using hf (x₁ i) (x₂ i)

private lemma lp_norm_le_mul_seqEccClose_of_one {z : M} {S : Set M} (hS : S.Nonempty)
    {k : ℝ} (hk : IsKNormingDiffFuncs z S k) {n : ℕ} (x₁ x₂ : Fin n → M)
    (f : PointedLipUnitBall M z) :
    (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
      k * seqEccClose 1 S x₁ x₂ := by
  let Δ : Fin n → ℝ := fun i ↦ f.1 (x₁ i) - f.1 (x₂ i)
  let lam : Fin n → ℝ := fun i ↦ if 0 ≤ Δ i then 1 else -1
  have hlam_abs : ∀ i, |lam i| = 1 := by
    intro i
    dsimp [lam]
    split_ifs <;> norm_num
  have hlam_mul : ∀ i, lam i * Δ i = |Δ i| := by
    intro i
    dsimp [lam]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsum_eq :
      (∑ i, |Δ i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) = |∑ i, lam i * Δ i| := by
    simp only [Real.rpow_one, div_one, hlam_mul]
    exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
  have hsup_le :
      sSup (Set.range fun y : S ↦
          |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|) ≤
        seqEccClose 1 S x₁ x₂ := by
    have : Nonempty S := hS.to_subtype
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have hdiff : ∀ i : Fin n,
        distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i) =
          dist (x₁ i) y.1 - dist (x₂ i) y.1 := by
      intro i
      simp [distDiffFunc_def]
    calc
      |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|
          ≤ ∑ i, |lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| := by
            simp_rw [abs_mul, hlam_abs, one_mul, hdiff]
      _ = (∑ i, |dist (x₁ i) y.1 - dist (x₂ i) y.1| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
            simp
      _ ≤ seqEccClose 1 S x₁ x₂ :=
            le_csSup (bddAbove_seqEccClose zero_lt_one S x₁ x₂) ⟨y, rfl⟩
  calc
    (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ (1 : ℝ)) ^ (1 / (1 : ℝ))
        = |∑ i, lam i * Δ i| := hsum_eq
    _ ≤ sSup (Set.range fun g : PointedLipUnitBall M z ↦
          |∑ i, lam i * (g.1 (x₁ i) - g.1 (x₂ i))|) :=
          le_csSup (bddAbove_molecule_ball z x₁ x₂ lam) ⟨f, rfl⟩
    _ ≤ k * sSup (Set.range fun y : S ↦
          |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|) :=
          hk.2 n x₁ x₂ lam
    _ ≤ k * seqEccClose 1 S x₁ x₂ :=
          mul_le_mul_of_nonneg_left hsup_le hk.1.le

private lemma lp_norm_le_mul_seqEccClose_of_gt_one {z : M} {S : Set M} (hS : S.Nonempty)
    {p k : ℝ} (hp1 : 1 < p) (hk : IsKNormingDiffFuncs z S k) {n : ℕ} (x₁ x₂ : Fin n → M)
    (f : PointedLipUnitBall M z) :
    (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p) ≤ k * seqEccClose p S x₁ x₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let Δ : Fin n → ℝ := fun i ↦ f.1 (x₁ i) - f.1 (x₂ i)
  let Sp : ℝ := ∑ i, |Δ i| ^ p
  let A : ℝ := Sp ^ (1 / p)
  have hA_nonneg : 0 ≤ A :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  rcases hA_nonneg.eq_or_lt with hA0 | hA
  · calc
      (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p) = A := rfl
      _ = 0 := hA0.symm
      _ ≤ k * seqEccClose p S x₁ x₂ :=
          mul_nonneg hk.1.le (seqEccClose_nonneg hp0 hS x₁ x₂)
  · have hSp : 0 < Sp := by
      by_contra hle
      have hSp0 : Sp = 0 := le_antisymm (not_lt.mp hle)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      have hA_zero : A = 0 := by
        dsimp [A]
        rw [hSp0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
      exact hA.ne' hA_zero
    let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    let lam : Fin n → ℝ := fun i ↦ (if 0 ≤ Δ i then 1 else -1) * (|Δ i| / A) ^ (p - 1)
    have hlam_abs : ∀ i, |lam i| = (|Δ i| / A) ^ (p - 1) := by
      intro i
      dsimp [lam]
      have hsign : |if 0 ≤ Δ i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [abs_mul, hsign, one_mul,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA.le) _)]
    have hAp : A ^ p = Sp := by
      dsimp [A]
      rw [← Real.rpow_mul hSp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hlam_q : ∑ i, |lam i| ^ q = 1 := by
      have hterm : ∀ i : Fin n, |lam i| ^ q = |Δ i| ^ p / Sp := by
        intro i
        rw [hlam_abs, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hA.le),
          hpq.sub_one_mul_conj, Real.div_rpow (abs_nonneg _) hA.le, hAp]
      simp_rw [hterm]
      rw [← Finset.sum_div]
      exact div_self hSp.ne'
    have hlam_mul : ∑ i, lam i * Δ i = A := by
      have hterm : ∀ i : Fin n, lam i * Δ i = |Δ i| ^ p / A ^ (p - 1) := by
        intro i
        have hs : (if 0 ≤ Δ i then (1 : ℝ) else -1) * Δ i = |Δ i| := by
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
        have hmul : lam i * Δ i = |Δ i| * (|Δ i| / A) ^ (p - 1) := by
          dsimp [lam]
          rw [mul_comm _ ((|Δ i| / A) ^ (p - 1)), mul_assoc, hs, mul_comm]
        rw [hmul, Real.div_rpow (abs_nonneg _) hA.le, ← mul_div_assoc]
        congr 1
        rcases (abs_nonneg (Δ i)).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow hp0.ne']
        · calc
            |Δ i| * |Δ i| ^ (p - 1) = |Δ i| ^ (1 : ℝ) * |Δ i| ^ (p - 1) := by
              rw [Real.rpow_one]
            _ = |Δ i| ^ (1 + (p - 1)) := (Real.rpow_add hpos _ _).symm
            _ = |Δ i| ^ p := by ring_nf
      simp_rw [hterm]
      rw [← Finset.sum_div]
      change Sp / A ^ (p - 1) = A
      have hAp1_ne : A ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
      have hSp_split : Sp = A * A ^ (p - 1) := by
        rw [← hAp]
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add hA, Real.rpow_one]
      rw [hSp_split, mul_div_cancel_right₀ _ hAp1_ne]
    have hsup_le :
        sSup (Set.range fun y : S ↦
            |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|) ≤
          seqEccClose p S x₁ x₂ := by
      have : Nonempty S := hS.to_subtype
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      let u : Fin n → ℝ := fun i ↦ |dist (x₁ i) y.1 - dist (x₂ i) y.1|
      have hdiff : ∀ i : Fin n,
          |lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))| =
            u i * |lam i| := by
        intro i
        simp only [distDiffFunc_def, sub_sub_sub_cancel_right, abs_mul, u, mul_comm]
      have hholder :
          ∑ i, u i * |lam i| ≤
            (∑ i, |u i| ^ p) ^ (1 / p) * (∑ i, |(|lam i|)| ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq Finset.univ u (fun i ↦ |lam i|) hpq
      have hholder' :
          ∑ i, u i * |lam i| ≤ (∑ i, u i ^ p) ^ (1 / p) := by
        have hu_abs : ∀ i : Fin n, |u i| = u i := fun i ↦ abs_of_nonneg (abs_nonneg _)
        have hlam_abs' : ∀ i : Fin n, |(|lam i|)| = |lam i| :=
          fun i ↦ abs_of_nonneg (abs_nonneg _)
        simp_rw [hu_abs, hlam_abs', hlam_q, Real.one_rpow, mul_one] at hholder
        exact hholder
      calc
        |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|
            ≤ ∑ i, |lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, u i * |lam i| := by simp_rw [hdiff]
        _ ≤ (∑ i, u i ^ p) ^ (1 / p) := hholder'
        _ ≤ seqEccClose p S x₁ x₂ :=
              le_csSup (bddAbove_seqEccClose hp0 S x₁ x₂) ⟨y, rfl⟩
    calc
      (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)
          = A := rfl
      _ = |∑ i, lam i * Δ i| := by rw [hlam_mul, abs_of_pos hA]
      _ ≤ sSup (Set.range fun g : PointedLipUnitBall M z ↦
            |∑ i, lam i * (g.1 (x₁ i) - g.1 (x₂ i))|) :=
            le_csSup (bddAbove_molecule_ball z x₁ x₂ lam) ⟨f, rfl⟩
      _ ≤ k * sSup (Set.range fun y : S ↦
            |∑ i, lam i * (distDiffFunc z y.1 (x₁ i) - distDiffFunc z y.1 (x₂ i))|) :=
            hk.2 n x₁ x₂ lam
      _ ≤ k * seqEccClose p S x₁ x₂ :=
            mul_le_mul_of_nonneg_left hsup_le hk.1.le

/-- If $\{f_y : y \in S\} \subseteq B_{M^\#}$ is $k$-norming on finite molecules and
$S \ne \emptyset$, then $D_{p,wc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n) \le
k \, D^S_{p,cc}((x^1_i)_{i=1}^n, (x^2_i)_{i=1}^n)$ for all $1 \le p$. -/
theorem seqWeakClose_le_mul_seqEccClose {z : M} {S : Set M} (hS : S.Nonempty)
    {p k : ℝ} (hp : 1 ≤ p) (hk : IsKNormingDiffFuncs z S k)
    {n : ℕ} (x₁ x₂ : Fin n → M) :
    seqWeakClose p x₁ x₂ ≤ k * seqEccClose p S x₁ x₂ := by
  let f₀ : {f : M → ℝ // LipschitzWith 1 f} :=
    ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one⟩
  have hne :
      (Set.range fun f : {f : M → ℝ // LipschitzWith 1 f} ↦
        (∑ i, |f.1 (x₁ i) - f.1 (x₂ i)| ^ p) ^ (1 / p)).Nonempty :=
    ⟨_, ⟨f₀, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨g, rfl⟩
  let f : PointedLipUnitBall M z :=
    ⟨fun x ↦ g.1 x - g.1 z,
      by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
          lipschitzWith_iff_dist_le_mul.mp g.2 a b,
      sub_self _⟩
  have hfg : ∀ i : Fin n, g.1 (x₁ i) - g.1 (x₂ i) = f.1 (x₁ i) - f.1 (x₂ i) := by
    intro i
    simp [f]
  simp_rw [hfg]
  rcases hp.eq_or_lt with rfl | hp1
  · exact lp_norm_le_mul_seqEccClose_of_one hS hk x₁ x₂ f
  · exact lp_norm_le_mul_seqEccClose_of_gt_one hS hp1 hk x₁ x₂ f

end KNorming

end Papers.arxiv_2410_21082
