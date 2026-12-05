module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.PolyLeakyReLUSmooth

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rank-One Factorization Identities and Partial Gradients for Polynomial Leaky ReLU

Rank-one forward propagation scaling identities (`ffNCF_rankOne`) and layerwise partial
gradient formulas (`grad_ffNCF_last_mat`, `grad_ffNCF_hidden_mat`, `grad_reducedNCF_ofLp`)
for polynomial Leaky ReLU networks ($p \ge 2$) in Akshay Kumar and Jarvis Haupt, *"Early
Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations"*,
`arXiv:2403.08121v1` (2025), verified under standard Lean axioms.

## Main declarations

- Rank-one factorization & scales: `HasRankOneFactorization`, `vecPow`, `nextVec`, `gammaBar`,
  `lowerScale`, `upperScale`, `totalScale`, `hiddenColGradFactor`.
- Rank-one forward & gradient identities: `midScale_eq_totalScale`,
  `sigma_mul_a_of_factorization`, `iterate_sigma_mul_gammaBar`, `ffHiddenAct_rankOne`,
  `ffNCF_rankOne`, `grad_reducedNCF_ofLp`, `grad_ffNCF_last_mat`, `grad_ffNCF_hidden_mat`.

## Source correspondence

- Rank-one forward propagation and layerwise gradient computations for Theorem 4
  (`main.tex`, lines 1600–1760): `ffNCF_rankOne`,
  `grad_ffNCF_last_mat`, `grad_ffNCF_hidden_mat`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma hasDerivAt_comp_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {γ : ℝ → E} {v : E} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (γ t₀)) (hγ : HasDerivAt γ v t₀) :
    HasDerivAt (fun t ↦ f (γ t)) ⟪gradient f (γ t₀), v⟫_ℝ t₀ :=
  ((hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp_hasDerivAt t₀ hγ).congr_deriv
    (by simp)

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private noncomputable def maskLayer {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W : FFWeights dims) : FFWeights dims :=
  FFWeights.ofMat fun k ↦ Matrix.of fun r c ↦ if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0

private lemma maskLayer_mat_apply {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ k : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W : FFWeights dims)
    (r : Fin (dims k.succ)) (c : Fin (dims k.castSucc)) :
    (maskLayer l₀ P W).mat k r c = if k = l₀ ∧ P r.1 c.1 then W.mat k r c else 0 := by
  rw [maskLayer, FFWeights.mat_ofMat, Matrix.of_apply]

private lemma inner_maskLayer {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (W₁ W₂ : FFWeights dims) :
    ⟪W₁, maskLayer l₀ P W₂⟫_ℝ =
      ∑ r, ∑ c, if P r.1 c.1 then W₁.mat l₀ r c * W₂.mat l₀ r c else 0 := by
  rw [FFWeights.inner_eq, Finset.sum_eq_single l₀ (fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦
      Finset.sum_eq_zero fun c _ ↦ by rw [maskLayer_mat_apply]; simp [hk])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [maskLayer_mat_apply]; by_cases hp : P r.1 c.1 <;> simp [hp]

/-! ### 1. Rank-One Factorization Carriers and Forward Scaling -/

/-- Valid rank-one positive-homogeneity regime: either $\alpha = 1$ (no sign constraints) or
hidden rank-one factors $\mathbf{a}_l \ge \mathbf{0}$ and $\mathbf{b}_{l+1} \ge \mathbf{0}$. -/
def HasRankOneFactorization {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))) : Prop :=
  α = 1 ∨ ((∀ l : Fin (m + 1), VecNonneg (a l)) ∧ (∀ l : Fin m, VecNonneg (b l.succ)))

theorem hasRankOneFactorization_iff {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))) :
    HasRankOneFactorization α a b ↔
      α = 1 ∨ ((∀ l : Fin (m + 1), VecNonneg (a l)) ∧ (∀ l : Fin m, VecNonneg (b l.succ))) := by
  rfl

/-- Coordinatewise $q$-th power $\mathbf{v}^{\odot q}$ on `EuclideanSpace`. -/
noncomputable def vecPow {d : ℕ} (q : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  vecMap (fun z ↦ z ^ q) v

theorem vecPow_def {d : ℕ} (q : ℕ) :
    vecPow (d := d) q = vecMap (fun z ↦ z ^ q) := by rfl

@[simp]
theorem vecPow_ofLp {d : ℕ} (q : ℕ) (v : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (vecPow q v).ofLp r = (v.ofLp r) ^ q := by rw [vecPow_def, vecMap_ofLp]

/-- Outgoing vector coupled with `a l`: `b (l + 1)` for hidden layers and `wBar` at the top
layer. -/
noncomputable def nextVec {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (dims l.castSucc.succ)) :=
  l.lastCases (motive := fun l' ↦ EuclideanSpace ℝ (Fin (dims l'.castSucc.succ)))
    wBar (fun k : Fin m ↦ b k.succ)

@[simp]
theorem nextVec_last {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    nextVec b wBar (Fin.last m) = wBar := by
  rw [nextVec]; exact Fin.lastCases_last

@[simp]
theorem nextVec_castSucc {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (k : Fin m) :
    nextVec b wBar k.castSucc = b k.succ := by
  rw [nextVec]; exact Fin.lastCases_castSucc k

/-- Coupling scalar $\bar\gamma_l = \langle \mathrm{nextVec}_l, \mathbf{a}_l^{\odot p} \rangle$
between consecutive rank-one layers. -/
noncomputable def gammaBar (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) : ℝ :=
  ⟪nextVec b wBar l, vecPow p (a l)⟫_ℝ

theorem gammaBar_def (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) :
    gammaBar p a b wBar l = ⟪nextVec b wBar l, vecPow p (a l)⟫_ℝ := by rfl

/-- Cumulative lower-layer scaling factor accumulated before layer `l`. -/
noncomputable def lowerScale (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) : Fin (m + 1) → ℝ :=
  Fin.induction 1 fun k prev ↦ (prev * gammaBar p a b wBar k.castSucc) ^ p

@[simp]
theorem lowerScale_zero (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    lowerScale p a b wBar 0 = 1 := by
  rw [lowerScale]; exact Fin.induction_zero _ _

@[simp]
theorem lowerScale_succ (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (k : Fin m) :
    lowerScale p a b wBar k.succ =
      (lowerScale p a b wBar k.castSucc * gammaBar p a b wBar k.castSucc) ^ p := by
  rw [lowerScale]; exact Fin.induction_succ _ _ k

/-- Cumulative upper-layer scaling factor from layers strictly above `l`. -/
noncomputable def upperScale (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ l < j),
    (gammaBar p a b wBar j) ^ (p ^ (m - j.1))

theorem upperScale_last {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    upperScale p a b wBar (Fin.last m) = 1 := by
  simp only [upperScale]; exact Finset.prod_eq_one fun j hj ↦
    (not_le_of_gt (by simpa using hj) (Fin.le_last j)).elim

theorem upperScale_castSucc {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (k : Fin m) :
    upperScale p a b wBar k.castSucc =
      upperScale p a b wBar k.succ * (gammaBar p a b wBar k.succ) ^ (p ^ (m - (k.succ).1)) := by
  rw [upperScale, upperScale, show Finset.univ.filter (fun j : Fin (m + 1) ↦ k.castSucc < j) =
      insert k.succ (Finset.univ.filter (fun j : Fin (m + 1) ↦ k.succ < j)) by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega, Finset.prod_insert (by simp), mul_comm]

/-- Total rank-one scalar prefactor multiplying `reducedNCF` in `ffNCF_rankOne`. -/
noncomputable def totalScale (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) : ℝ :=
  lowerScale p a b wBar (Fin.last m) * gammaBar p a b wBar (Fin.last m)

theorem totalScale_def (p : ℕ) {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) :
    totalScale p a b wBar =
      lowerScale p a b wBar (Fin.last m) * gammaBar p a b wBar (Fin.last m) := by rfl

/-- Telescoping invariance: the split product `upperScale l * (lowerScale l * gammaBar l)^(p^(m-l))`
equals `totalScale` at every layer `l`. -/
theorem midScale_eq_totalScale {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (p : ℕ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ))) (l : Fin (m + 1)) :
    upperScale p a b wBar l *
      (lowerScale p a b wBar l * gammaBar p a b wBar l) ^ (p ^ (m - l.1)) =
      totalScale p a b wBar := by
  suffices ∀ k : Fin (m + 1), upperScale p a b wBar k *
      (lowerScale p a b wBar k * gammaBar p a b wBar k) ^ (p ^ (m - k.1)) =
      upperScale p a b wBar 0 * (gammaBar p a b wBar 0) ^ (p ^ m) from
    (this l).trans (this (Fin.last m)).symm |>.trans (by simp [upperScale_last, totalScale])
  refine Fin.induction (by simp [lowerScale_zero]) fun k ih ↦ ?_
  rw [← ih, upperScale_castSucc, lowerScale_succ,
    show m - k.castSucc.1 = (m - (k.succ).1) + 1 by
      simp only [Fin.val_castSucc, Fin.val_succ]; have := k.2; omega,
    mul_pow, ← pow_mul, ← pow_succ']; ring

/-- Entrywise scaling of `polyLeakyReLU α p ((a l)_r * s)` under `HasRankOneFactorization`. -/
theorem sigma_mul_a_of_factorization {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} {α : ℝ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (hfac : HasRankOneFactorization α a b) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ))
    (s : ℝ) :
    polyLeakyReLU α p ((a l).ofLp r * s) = ((a l).ofLp r) ^ p * polyLeakyReLU α p s :=
  hfac.elim (fun h ↦ h ▸ polyLeakyReLU_one_mul p _ s)
    fun h ↦ polyLeakyReLU_smul_pos α p (vecNonneg_iff.mp (h.1 l) r) s

private lemma deriv_sigma_mul_a_of_factorization {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {α : ℝ} {p : ℕ} (hp : 2 ≤ p)
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    (hfac : HasRankOneFactorization α a b) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ))
    (s : ℝ) : deriv (polyLeakyReLU α p) ((a l).ofLp r * s) =
      ((a l).ofLp r) ^ (p - 1) * deriv (polyLeakyReLU α p) s :=
  hfac.elim (fun h ↦ h ▸ deriv_polyLeakyReLU_one_mul p _ s)
    fun h ↦ deriv_polyLeakyReLU_mul_nonneg α hp (vecNonneg_iff.mp (h.1 l) r) s

private lemma gammaBar_castSucc_nonneg {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (ha : ∀ l : Fin (m + 1), VecNonneg (a l)) (hb : ∀ l : Fin m, VecNonneg (b l.succ))
    (k : Fin m) : 0 ≤ gammaBar p a b wBar k.castSucc := by
  simp only [gammaBar, nextVec_castSucc, vecPow_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vecMap_ofLp]
  exact Finset.sum_nonneg fun r _ ↦ by
    simpa using mul_nonneg (pow_nonneg (vecNonneg_iff.mp (ha k.castSucc) r) p)
      (vecNonneg_iff.mp (hb k) r)

/-- Pull `gammaBar p a b wBar l` outside `(polyLeakyReLU α p)^[q]`. -/
theorem iterate_sigma_mul_gammaBar {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} {α : ℝ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hfac : HasRankOneFactorization α a b) (l : Fin (m + 1)) (q : ℕ)
    (hq : l = Fin.last m → q = 0) (s : ℝ) :
    (polyLeakyReLU α p)^[q] (gammaBar p a b wBar l * s) =
      (gammaBar p a b wBar l) ^ (p ^ q) * (polyLeakyReLU α p)^[q] s := by
  suffices hcast : ∀ (k : Fin m) (q' : ℕ),
      (polyLeakyReLU α p)^[q'] (gammaBar p a b wBar k.castSucc * s) =
        (gammaBar p a b wBar k.castSucc) ^ (p ^ q') * (polyLeakyReLU α p)^[q'] s from
    l.lastCases (fun hlast ↦ by rw [hlast rfl]; simp) (fun k _ ↦ hcast k q) hq
  intro k q'; rcases hfac with rfl | ⟨ha, hb⟩
  · induction q' with
    | zero => simp
    | succ q' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        polyLeakyReLU_one_mul p _ _, ← pow_mul, pow_succ]
  · have hg := gammaBar_castSucc_nonneg (p := p) wBar ha hb k
    induction q' with
    | zero => simp
    | succ q' ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        polyLeakyReLU_smul_pos α p (pow_nonneg hg _) _, ← pow_mul, pow_succ]

/-- Explicit hidden-layer activation vector on `rankOneWeights a b wBar`. -/
theorem ffHiddenAct_rankOne {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} {α : ℝ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hfac : HasRankOneFactorization α a b) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin (m + 1),
    ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) x l.castSucc.succ =
      (lowerScale p a b wBar l * (polyLeakyReLU α p)^[l.1 + 1] ⟪b 0, x⟫_ℝ) • vecPow p (a l) := by
  refine Fin.induction ?_ fun k ih ↦ ?_
  · rw [ffHiddenAct_succ, rankOneWeights_mat_castSucc]
    let x0 : ES (dims (0 : Fin (m + 1)).castSucc.castSucc) := x
    rw [show ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) x
      (0 : Fin (m + 1)).castSucc.castSucc = x0 from ffHiddenAct_zero _ _ x, matVec_vecOuter]
    ext r; simp only [vecMap_ofLp, PiLp.smul_apply, smul_eq_mul, lowerScale_zero,
      Fin.val_zero, zero_add, Function.iterate_one, vecPow_ofLp]
    change polyLeakyReLU α p (⟪b 0, x0⟫_ℝ * (a 0).ofLp r) =
      1 * polyLeakyReLU α p ⟪b 0, x0⟫_ℝ * (a 0).ofLp r ^ p
    rw [mul_comm ⟪b 0, x0⟫_ℝ _, sigma_mul_a_of_factorization hfac 0 r]; ring
  · rw [ffHiddenAct_succ, rankOneWeights_mat_castSucc,
      show ffHiddenAct (polyLeakyReLU α p) (rankOneWeights a b wBar) x k.succ.castSucc.castSucc =
        _ from ih, matVec_vecOuter, real_inner_smul_right,
      show ⟪b k.succ, vecPow p (a k.castSucc)⟫_ℝ = gammaBar p a b wBar k.castSucc by
        simp [gammaBar, nextVec_castSucc]]
    ext r; let iterVal := (polyLeakyReLU α p)^[k.1 + 1] ⟪b 0, x⟫_ℝ
    let sc := lowerScale p a b wBar k.castSucc * gammaBar p a b wBar k.castSucc
    rw [show lowerScale p a b wBar k.succ = sc ^ p by simp [lowerScale_succ, sc],
      show (polyLeakyReLU α p)^[(k.succ).1 + 1] ⟪b 0, x⟫_ℝ = polyLeakyReLU α p iterVal by
        simp [Function.iterate_succ_apply', iterVal]]
    simp only [vecMap_ofLp, PiLp.smul_apply, smul_eq_mul, vecPow_ofLp]
    change polyLeakyReLU α p ((lowerScale p a b wBar k.castSucc * iterVal *
        gammaBar p a b wBar k.castSucc) * (a k.succ).ofLp r) = _
    rw [show (lowerScale p a b wBar k.castSucc * iterVal * gammaBar p a b wBar k.castSucc) *
        (a k.succ).ofLp r = (a k.succ).ofLp r * (sc * iterVal) by simp [sc]; ring,
      sigma_mul_a_of_factorization hfac k.succ r]
    have hsc : polyLeakyReLU α p (sc * iterVal) = sc ^ p * polyLeakyReLU α p iterVal :=
      hfac.elim (fun h ↦ h ▸ polyLeakyReLU_one_mul p sc iterVal) fun ⟨ha, hb⟩ ↦ by
        have hls_nn : ∀ j : Fin (m + 1), 0 ≤ lowerScale p a b wBar j :=
          Fin.induction (by simp [lowerScale_zero]) fun j ihj ↦ by
            simpa [lowerScale_succ] using pow_nonneg (mul_nonneg ihj
              (gammaBar_castSucc_nonneg (p := p) wBar ha hb j)) p
        exact polyLeakyReLU_smul_pos α p
          (mul_nonneg (hls_nn k.castSucc) (gammaBar_castSucc_nonneg wBar ha hb k)) iterVal
    rw [hsc]; ring

private lemma ffNet_eq_upperScale_of_agree_above {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ)}
    {b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc)}
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (hfac : HasRankOneFactorization α a b) (W : FFWeights dims) (x : ES (dims 0)) :
    ∀ (d : ℕ) (l : Fin (m + 1)), m - l.1 = d →
      (∀ k : Fin (m + 2), l.castSucc < k → W.mat k = (rankOneWeights a b wBar).mat k) →
      ffNet (polyLeakyReLU α p) W x = upperScale p a b wBar l * (polyLeakyReLU α p)^[m - l.1]
          ⟪nextVec b wBar l, ffHiddenAct (polyLeakyReLU α p) W x l.castSucc.succ⟫_ℝ := by
  intro d; induction d with
  | zero =>
    intro l hd habove; have hl : l = Fin.last m := Fin.ext (by have := l.2; simp; omega); subst hl
    rw [ffNet_eq_dotProduct _ hOut, upperScale_last, Fin.val_last, Nat.sub_self,
      Function.iterate_zero, id_eq, one_mul, habove (Fin.last (m + 1)) (by simp [Fin.lt_def]),
      rankOneWeights_mat_last]
    change (∑ c, wBar.ofLp c * (ffHiddenAct (polyLeakyReLU α p) W x
      (Fin.last m).castSucc.succ).ofLp c) = ⟪nextVec b wBar (Fin.last m),
        ffHiddenAct (polyLeakyReLU α p) W x (Fin.last m).castSucc.succ⟫_ℝ
    simp [nextVec_last, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  | succ d ih =>
    intro l hd habove
    refine l.lastCases (motive := fun l' ↦ m - l'.1 = d + 1 →
        (∀ k : Fin (m + 2), l'.castSucc < k → W.mat k = (rankOneWeights a b wBar).mat k) →
        ffNet (polyLeakyReLU α p) W x = upperScale p a b wBar l' * (polyLeakyReLU α p)^[m - l'.1]
            ⟪nextVec b wBar l', ffHiddenAct (polyLeakyReLU α p) W x l'.castSucc.succ⟫_ℝ)
      (fun h0 ↦ by simp at h0) (fun k hk hab ↦ ?_) hd habove
    have hk_sub : m - (k.succ).1 = d := by
      simp only [Fin.val_castSucc] at hk; simp only [Fin.val_succ]; omega
    rw [ih k.succ hk_sub fun k' hk' ↦ hab k' (lt_trans (by simp [Fin.lt_def]) hk')]
    let v := ffHiddenAct (polyLeakyReLU α p) W x k.castSucc.castSucc.succ
    have hstep : ffHiddenAct (polyLeakyReLU α p) W x k.succ.castSucc.succ =
        polyLeakyReLU α p ⟪b k.succ, v⟫_ℝ • vecPow p (a k.succ) := by
      rw [ffHiddenAct_succ, hab k.succ.castSucc (by simp [Fin.lt_def]), rankOneWeights_mat_castSucc,
        show ffHiddenAct (polyLeakyReLU α p) W x k.succ.castSucc.castSucc = v from rfl,
        matVec_vecOuter]; ext r; simp only [vecMap_ofLp, PiLp.smul_apply, smul_eq_mul, vecPow_ofLp]
      rw [mul_comm ⟪b k.succ, v⟫_ℝ _, sigma_mul_a_of_factorization hfac k.succ r, mul_comm]
    rw [hstep, real_inner_smul_right, mul_comm (polyLeakyReLU α p ⟪b k.succ, v⟫_ℝ) _]
    change upperScale p a b wBar k.succ * (polyLeakyReLU α p)^[m - (k.succ).1]
        (gammaBar p a b wBar k.succ * polyLeakyReLU α p ⟪b k.succ, v⟫_ℝ) = _
    rw [iterate_sigma_mul_gammaBar wBar hfac k.succ (m - (k.succ).1)
        (fun hlast ↦ by rw [hlast]; simp),
      show m - k.castSucc.1 = (m - (k.succ).1) + 1 by
        simp only [Fin.val_castSucc, Fin.val_succ]; have := k.2; omega,
      Function.iterate_succ_apply, nextVec_castSucc, ← mul_assoc, ← upperScale_castSucc]

/-- Factorization `ffNCF (polyLeakyReLU α p) X y (rankOneWeights a b wBar) =
totalScale * reducedNCF (b 0)`. -/
theorem ffNCF_rankOne {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ}
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hfac : HasRankOneFactorization α a b) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n)) :
    ffNCF (polyLeakyReLU α p) X y (rankOneWeights a b wBar) =
      totalScale p a b wBar * reducedNCF (polyLeakyReLU α p) (m + 1) X y (b 0) := by
  let b0 : ES (dims 0) := b 0
  change ffNCF (polyLeakyReLU α p) X y (rankOneWeights a b wBar) =
    totalScale p a b wBar * reducedNCF (polyLeakyReLU α p) (m + 1) X y b0
  rw [ffNCF_apply, reducedNCF_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ffNet_eq_upperScale_of_agree_above hOut wBar hfac _ (X i) 0 (Fin.last m) (by simp)
    (fun _ _ ↦ rfl), upperScale_last, Fin.val_last, Nat.sub_self, Function.iterate_zero, id_eq,
    one_mul, ffHiddenAct_rankOne wBar hfac (X i) (Fin.last m), real_inner_smul_right, Fin.val_last,
    show ⟪nextVec b wBar (Fin.last m), vecPow p (a (Fin.last m))⟫_ℝ =
      gammaBar p a b wBar (Fin.last m) from rfl]
  change y.ofLp i * (lowerScale p a b wBar (Fin.last m) *
      (polyLeakyReLU α p)^[m + 1] ⟪b0, X i⟫_ℝ * gammaBar p a b wBar (Fin.last m)) = _
  rw [real_inner_comm b0 (X i)]; simp only [totalScale]; ring

/-! ### 2. Rank-One Partial Gradients -/

private noncomputable def singleEntryNat {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (rVal cVal : ℕ) : FFWeights dims :=
  maskLayer l₀ (fun r c ↦ r = rVal ∧ c = cVal) (FFWeights.ofMat fun _ ↦ Matrix.of fun _ _ ↦ 1)

private lemma grad_mat_eq_of_hasDerivAt {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {f : FFWeights dims → ℝ} {W : FFWeights dims} (hf : DifferentiableAt ℝ f W)
    (l₀ : Fin (m + 2)) (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (W + t • singleEntryNat l₀ r₀.1 c₀.1)) d 0) :
    (gradient f W).mat l₀ r₀ c₀ = d := by
  let E : FFWeights dims := singleEntryNat l₀ r₀.1 c₀.1
  have hlhs : HasDerivAt (fun t : ℝ ↦ f (W + t • E)) ⟪gradient f W, E⟫_ℝ 0 := by
    simpa using hasDerivAt_comp_eq_inner_gradient (by simpa using hf)
      ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const E :
        HasDerivAt (fun t : ℝ ↦ t • E) E 0).const_add W)
  rw [← hlhs.unique hd]; dsimp only [E]; rw [singleEntryNat, inner_maskLayer,
    Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [show r.1 ≠ r₀.1 from fun h ↦ hr (Fin.ext h)]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [show c.1 ≠ c₀.1 from fun h ↦ hc (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
  change (gradient f W).mat l₀ r₀ c₀ = if r₀.1 = r₀.1 ∧ c₀.1 = c₀.1 then
    (gradient f W).mat l₀ r₀ c₀ * (FFWeights.ofMat fun _ ↦ Matrix.of fun _ _ ↦ 1).mat l₀ r₀ c₀
    else 0
  split_ifs with h
  · rw [FFWeights.mat_ofMat, Matrix.of_apply, mul_one]
  · exact (h ⟨rfl, rfl⟩).elim

/-- Coordinate formula for `gradient (reducedNCF (polyLeakyReLU α p) numIter X y) u`. -/
theorem grad_reducedNCF_ofLp {d n : ℕ} (α : ℝ) {p : ℕ} (hp : 2 ≤ p) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin d)) (c₀ : Fin d) :
    (gradient (reducedNCF (polyLeakyReLU α p) numIter X y) u).ofLp c₀ = ∑ i : Fin n,
        y.ofLp i * deriv ((polyLeakyReLU α p)^[numIter]) ⟪X i, u⟫_ℝ * (X i).ofLp c₀ := by
  let g := reducedNCF (polyLeakyReLU α p) numIter X y
  let ec : ES d := WithLp.toLp 2 fun c ↦ if c = c₀ then (1 : ℝ) else 0
  have hlhs : HasDerivAt (fun t : ℝ ↦ g (u + t • ec)) ⟪gradient g u, ec⟫_ℝ 0 := by
    have hgd := (contDiff_reducedNCF_polyLeakyReLU α hp numIter X y).differentiable one_ne_zero u
    simpa using hasDerivAt_comp_eq_inner_gradient (by simpa using hgd)
      ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ec :
        HasDerivAt (fun t : ℝ ↦ t • ec) ec 0).const_add u)
  have hrhs : HasDerivAt (fun t : ℝ ↦ g (u + t • ec))
      (∑ i : Fin n, y.ofLp i * deriv ((polyLeakyReLU α p)^[numIter]) ⟪X i, u⟫_ℝ * (X i).ofLp c₀)
      0 := by
    have hdiff := (contDiff_iterate_polyLeakyReLU α hp numIter).differentiable one_ne_zero
    rw [show (fun t : ℝ ↦ g (u + t • ec)) = fun t ↦ ∑ i, y.ofLp i *
        (polyLeakyReLU α p)^[numIter] (⟪X i, u⟫_ℝ + t * (X i).ofLp c₀) by
      ext t; simp [g, reducedNCF_apply, inner_add_right, real_inner_smul_right,
        show ∀ i, ⟪X i, ec⟫_ℝ = (X i).ofLp c₀ from fun i ↦ by
          simp [ec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]]]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ ⟪X i, u⟫_ℝ + t * (X i).ofLp c₀) ((X i).ofLp c₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((X i).ofLp c₀)).const_add ⟪X i, u⟫_ℝ
    simpa [mul_assoc] using ((hdiff _).hasDerivAt.comp (0 : ℝ) hlin).const_mul (y.ofLp i)
  rw [← (show ⟪gradient g u, ec⟫_ℝ = (gradient g u).ofLp c₀ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single c₀
      (fun c _ hc ↦ by simp [ec, hc]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [ec])]
  exact hlhs.unique hrhs

private lemma ffHiddenAct_perturb_le {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (l₀ : Fin L) (rVal cVal : ℕ) (t : ℝ) (x : ES (dims 0)) :
    ∀ k : Fin (L + 1), k.1 ≤ l₀.1 →
      ffHiddenAct σ (W + t • singleEntryNat l₀ rVal cVal) x k = ffHiddenAct σ W x k := by
  refine Fin.induction (fun _ ↦ by simp) fun k ih hle ↦ ?_; simp only [Fin.val_succ] at hle
  rw [ffHiddenAct_succ, ffHiddenAct_succ, ih (by simp only [Fin.val_castSucc]; omega)]
  congr 2; rw [mat_add, mat_smul]; ext r c
  rw [Matrix.add_apply, Matrix.smul_apply, singleEntryNat, maskLayer_mat_apply]
  simp [show k ≠ l₀ from fun h ↦ by have := congrArg Fin.val h; omega]

/-- Top-layer matrix gradient formula at a rank-one point `rankOneWeights a b wBar`. -/
theorem grad_ffNCF_last_mat {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ} (hp : 2 ≤ p)
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hfac : HasRankOneFactorization α a b)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (r₀ : Fin (dims (Fin.last (m + 1)).succ)) (c₀ : Fin (dims (Fin.last (m + 1)).castSucc)) :
    (gradient (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar)).mat
        (Fin.last (m + 1)) r₀ c₀ =
      (lowerScale p a b wBar (Fin.last m) *
        reducedNCF (polyLeakyReLU α p) (m + 1) X y (b 0)) * ((a (Fin.last m)).ofLp c₀) ^ p := by
  let W₀ := rankOneWeights a b wBar; let b0 : ES (dims 0) := b 0
  refine grad_mat_eq_of_hasDerivAt
    ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero W₀)
    (Fin.last (m + 1)) r₀ c₀ ?_
  have hr0_val : r₀.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq r₀.2 hOut)
  let slope := (lowerScale p a b wBar (Fin.last m) *
    reducedNCF (polyLeakyReLU α p) (m + 1) X y b0) * ((a (Fin.last m)).ofLp c₀) ^ p
  rw [show (fun t : ℝ ↦ ffNCF (polyLeakyReLU α p) X y
      (W₀ + t • singleEntryNat (Fin.last (m + 1)) r₀.1 c₀.1)) = fun t ↦
      ffNCF (polyLeakyReLU α p) X y W₀ + t * slope by
    ext t; simp only [slope, reducedNCF_apply, ffNCF_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ffNet_eq_dotProduct _ hOut, ffNet_eq_dotProduct _ hOut, ffHiddenAct_perturb_le _ W₀
      (Fin.last (m + 1)) r₀.1 c₀.1 t (X i) (Fin.last (m + 1)).castSucc (by simp)]
    have hact := congrArg (fun v ↦ v.ofLp c₀)
      (ffHiddenAct_rankOne (p := p) wBar hfac (X i) (Fin.last m))
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.val_last, vecPow_ofLp] at hact
    have hact' : (ffHiddenAct (polyLeakyReLU α p) W₀ (X i) (Fin.last (m + 1)).castSucc).ofLp c₀ =
        lowerScale p a b wBar (Fin.last m) * (polyLeakyReLU α p)^[m + 1] ⟪X i, b0⟫_ℝ *
          ((a (Fin.last m)).ofLp c₀) ^ p := by
      change (ffHiddenAct (polyLeakyReLU α p) W₀ (X i) (Fin.last m).castSucc.succ).ofLp c₀ = _
      rwa [← real_inner_comm (X i) (b 0)]
    have hrow : ∀ c, (W₀ + t • singleEntryNat (Fin.last (m + 1)) r₀.1 c₀.1).mat
        (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c =
        W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c + if c = c₀ then t else 0 := fun c ↦ by
      rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, singleEntryNat,
        maskLayer_mat_apply, FFWeights.mat_ofMat, Matrix.of_apply]
      by_cases hc : c = c₀
      · simp [hr0_val, hc]
      · simp [hr0_val, hc, show c.1 ≠ c₀.1 from fun h ↦ hc (Fin.ext h)]
    simp_rw [hrow, add_mul, Finset.sum_add_distrib]
    have hsing : (∑ x, (if x = c₀ then t else 0) *
        (ffHiddenAct (polyLeakyReLU α p) W₀ (X i) (Fin.last (m + 1)).castSucc).ofLp x) =
        t * (ffHiddenAct (polyLeakyReLU α p) W₀ (X i) (Fin.last (m + 1)).castSucc).ofLp c₀ := by
      simp
    rw [hsing, hact']; ring]
  exact (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const slope :
    HasDerivAt (fun t : ℝ ↦ t * slope) slope 0).const_add _

/-- Column-indexed gradient prefactor at hidden layer `l` of a rank-one configuration. -/
noncomputable def hiddenColGradFactor {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ) (p : ℕ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (l : Fin (m + 1)) (c₀ : Fin (dims l.castSucc.castSucc)) : ℝ :=
  let σ := polyLeakyReLU α p; let W₀ := rankOneWeights a b wBar
  ∑ i : Fin n, y.ofLp i * upperScale p a b wBar l *
    deriv (σ^[m - l.1]) (gammaBar p a b wBar l *
      σ ⟪b l, ffHiddenAct σ W₀ (X i) l.castSucc.castSucc⟫_ℝ) *
    deriv σ ⟪b l, ffHiddenAct σ W₀ (X i) l.castSucc.castSucc⟫_ℝ *
    (ffHiddenAct σ W₀ (X i) l.castSucc.castSucc).ofLp c₀

theorem hiddenColGradFactor_def {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ) (p : ℕ)
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (l : Fin (m + 1)) (c₀ : Fin (dims l.castSucc.castSucc)) :
    hiddenColGradFactor α p a b wBar X y l c₀ =
      ∑ i : Fin n, y.ofLp i * upperScale p a b wBar l *
        deriv ((polyLeakyReLU α p)^[m - l.1]) (gammaBar p a b wBar l *
          polyLeakyReLU α p ⟪b l, ffHiddenAct (polyLeakyReLU α p)
            (rankOneWeights a b wBar) (X i) l.castSucc.castSucc⟫_ℝ) *
        deriv (polyLeakyReLU α p) ⟪b l, ffHiddenAct (polyLeakyReLU α p)
          (rankOneWeights a b wBar) (X i) l.castSucc.castSucc⟫_ℝ *
        (ffHiddenAct (polyLeakyReLU α p)
          (rankOneWeights a b wBar) (X i) l.castSucc.castSucc).ofLp c₀ := by rfl

/-- Hidden-layer matrix gradient formula at a rank-one point `rankOneWeights a b wBar`. -/
theorem grad_ffNCF_hidden_mat {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) {α : ℝ} {p : ℕ} (hp : 2 ≤ p)
    {a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))}
    {b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc))}
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (hfac : HasRankOneFactorization α a b)
    (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (l : Fin (m + 1)) (r₀ : Fin (dims l.castSucc.succ)) (c₀ : Fin (dims l.castSucc.castSucc)) :
    (gradient (ffNCF (polyLeakyReLU α p) X y) (rankOneWeights a b wBar)).mat l.castSucc r₀ c₀ =
      ((nextVec b wBar l).ofLp r₀ * ((a l).ofLp r₀) ^ (p - 1)) *
        hiddenColGradFactor α p a b wBar X y l c₀ := by
  let W₀ := rankOneWeights a b wBar; let σ := polyLeakyReLU α p
  let u : Fin n → ES (dims l.castSucc.castSucc) :=
    fun i ↦ ffHiddenAct σ W₀ (X i) l.castSucc.castSucc
  refine grad_mat_eq_of_hasDerivAt
    ((contDiff_ffNCF_polyLeakyReLU α hp X y).differentiable one_ne_zero W₀) l.castSucc r₀ c₀ ?_
  rw [show (fun t : ℝ ↦ ffNCF σ X y (W₀ + t • singleEntryNat l.castSucc r₀.1 c₀.1)) =
      fun t ↦ ∑ i, y.ofLp i * (upperScale p a b wBar l *
        σ^[m - l.1] (∑ r, (nextVec b wBar l).ofLp r *
          σ ((a l).ofLp r * ⟪b l, u i⟫_ℝ + if r = r₀ then t * (u i).ofLp c₀ else 0))) by
    ext t; simp only [ffNCF_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [ffNet_eq_upperScale_of_agree_above hOut wBar hfac _ (X i) (m - l.1) l rfl
      (fun k hk ↦ by rw [mat_add, mat_smul]; ext r c; rw [Matrix.add_apply, Matrix.smul_apply,
        singleEntryNat, maskLayer_mat_apply]; simp [ne_of_gt hk, W₀])]
    congr 2; rw [ffHiddenAct_succ, ffHiddenAct_perturb_le σ W₀ l.castSucc r₀.1 c₀.1 t (X i)
      l.castSucc.castSucc (by simp), EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [vecMap_ofLp, matVec_ofLp, Matrix.mulVec, dotProduct, star_trivial]
    have hpre : (∑ c, (W₀ + t • singleEntryNat l.castSucc r₀.1 c₀.1).mat l.castSucc r c *
        (ffHiddenAct σ W₀ (X i) l.castSucc.castSucc).ofLp c) =
        (a l).ofLp r * ⟪b l, u i⟫_ℝ + if r = r₀ then t * (u i).ofLp c₀ else 0 := by
      have hrow : ∀ c, (W₀ + t • singleEntryNat l.castSucc r₀.1 c₀.1).mat l.castSucc r c =
          (a l).ofLp r * (b l).ofLp c + if r = r₀ ∧ c = c₀ then t else 0 := fun c ↦ by
        rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply,
          rankOneWeights_mat_castSucc, vecOuter_apply, singleEntryNat, maskLayer_mat_apply,
          FFWeights.mat_ofMat, Matrix.of_apply, smul_eq_mul]
        by_cases hrc : r = r₀ ∧ c = c₀
        · rcases hrc with ⟨rfl, rfl⟩; simp
        · simp [hrc, show ¬ (r.1 = r₀.1 ∧ c.1 = c₀.1) from fun h ↦ hrc ⟨Fin.ext h.1, Fin.ext h.2⟩]
      simp_rw [hrow, add_mul, Finset.sum_add_distrib]; congr 1
      · simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, mul_assoc,
          mul_comm]
      · by_cases hr : r = r₀ <;> simp [hr, u]
    rw [hpre]; change _ * _ = _ * σ _; ring]
  rw [hiddenColGradFactor, Finset.mul_sum]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hσ_diff := (contDiff_polyLeakyReLU_of_two_le α hp).differentiable one_ne_zero
  have hiter_diff := (contDiff_iterate_polyLeakyReLU α hp (m - l.1)).differentiable one_ne_zero
  have hsum_d0 : HasDerivAt
      (fun t : ℝ ↦ ∑ r, (nextVec b wBar l).ofLp r *
        σ ((a l).ofLp r * ⟪b l, u i⟫_ℝ + if r = r₀ then t * (u i).ofLp c₀ else 0))
      (∑ r : Fin (dims l.castSucc.succ), if r = r₀ then
        (nextVec b wBar l).ofLp r * (deriv σ ((a l).ofLp r * ⟪b l, u i⟫_ℝ) * (u i).ofLp c₀)
      else 0) 0 := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ ↦ (a l).ofLp r * ⟪b l, u i⟫_ℝ + t * (u i).ofLp c₀)
          ((u i).ofLp c₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((u i).ofLp c₀)).const_add
          ((a l).ofLp r * ⟪b l, u i⟫_ℝ)
      exact (((hσ_diff _).hasDerivAt.comp (0 : ℝ) hlin).const_mul _).congr_deriv
        (by simp [zero_mul, add_zero, σ])
    · simp only [hr, ↓reduceIte, add_zero]; exact hasDerivAt_const 0 _
  have hsum_d : HasDerivAt
      (fun t : ℝ ↦ ∑ r, (nextVec b wBar l).ofLp r *
        σ ((a l).ofLp r * ⟪b l, u i⟫_ℝ + if r = r₀ then t * (u i).ofLp c₀ else 0))
      ((nextVec b wBar l).ofLp r₀ *
        (deriv σ ((a l).ofLp r₀ * ⟪b l, u i⟫_ℝ) * (u i).ofLp c₀)) 0 :=
    hsum_d0.congr_deriv (by simp [Finset.sum_ite_eq'])
  have houter := (hiter_diff _).hasDerivAt.comp (0 : ℝ) hsum_d
  rw [show (∑ r, (nextVec b wBar l).ofLp r *
      σ ((a l).ofLp r * ⟪b l, u i⟫_ℝ + if r = r₀ then (0 : ℝ) * (u i).ofLp c₀ else 0)) =
      gammaBar p a b wBar l * σ ⟪b l, u i⟫_ℝ by
    simp only [zero_mul, ite_self, add_zero, σ, sigma_mul_a_of_factorization hfac l]
    simp only [gammaBar, vecPow_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      vecMap_ofLp, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring] at houter
  refine ((houter.const_mul (upperScale p a b wBar l)).const_mul (y.ofLp i)).congr_deriv ?_
  change _ * _ =
    _ * (y.ofLp i * upperScale p a b wBar l * _ * deriv σ ⟪b l, u i⟫_ℝ * (u i).ofLp c₀)
  simp only [σ]; rw [deriv_sigma_mul_a_of_factorization hp hfac l r₀]; ring

end Papers.arxiv_2403_08121
