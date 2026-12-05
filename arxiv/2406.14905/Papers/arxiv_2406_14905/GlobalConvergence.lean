module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14905.LineSearch

/-!
# Global Convergence of `DS-SP` and Outer Clarke Substationarity Algorithm

Formalization of Section 4 of Maleknia and Soleimani-damaneh (`arXiv:2406.14905`):
Algorithm 3 (`DS-SP`) for computing a $(\delta, \mathcal{S}_\varepsilon(x))$-substationary point,
finiteness of the serious-step index set $\mathcal{K}$ (Lemma 4.2), finite termination of `DS-SP`
(Theorem 4.3), the general cluster-point theorem for $(\delta_\nu, \mathcal{S}_{\varepsilon_\nu})$-
substationary sequences (Remark 4.1), and Algorithm 4 with existence and Clarke substationarity
of all accumulation points (Theorem 4.4).

## Main declarations

- `dsspSeriousSteps`, `IsDsspSequence`, `dsspPoints`, `dsspSets`, `isDsspSequence_dsspPoints`:
  Algorithm 3 (`DS-SP`) execution sequences, working-set invariants, objective monotonicity, and
  canonical realization via `lbls` and `fes`.
- `finite_dsspSeriousSteps`: Lemma 4.2 — if `DS-SP` does not terminate under `StandingAssumption`,
  the serious-step set $\mathcal{K} = \{k : t_k > 0\}$ is finite.
- `dssp_terminates`, `dssp`, `dssp_spec`: Theorem 4.3 — under `StandingAssumption`, `DS-SP`
  terminates in finitely many iterations at a $(\delta, \mathcal{S}_\varepsilon(x))$-substationary
  point with nonincreasing objectives.
- `isClarkeSubstationary_of_tendsto_isDeltaSubstationary`,
  `isClarkeSubstationary_of_mapClusterPt_isDeltaSubstationary`: Remark 4.1 — every accumulation
  point of a sequence of $(\delta_\nu, \mathcal{S}_{\varepsilon_\nu})$-substationary points with
  $\varepsilon_\nu, \delta_\nu \to 0^+$ is Clarke substationary.
- `IsAlg4Sequence`, `alg4Seq`, `alg4Sets`, `isAlg4Sequence_alg4Seq`, `alg4_terminates_of_pos`,
  `alg4_exists_clusterPt`, `alg4_clusterPt_isClarkeSubstationary`, `alg4Seq_exists_clusterPt`,
  `alg4Seq_clusterPt_isClarkeSubstationary`: Algorithm 4 and Theorem 4.4.

## Source correspondence

Anchored to `Paper4.tex` (`arXiv:2406.14905`): Section 4
(`\label{Sec4}`, lines 417–659), including `\eqref{Index-set}`, Algorithm 3,
Lemma 4.2, Theorem 4.3, Algorithm 4,
Theorem 4.4, and Remark 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology InnerProductSpace

variable {n p : ℕ}

/-! ### Algorithm 3 (`DS-SP`) Execution Sequences and Invariants -/

/-- Serious-step index set $\mathcal{K} = \{k \in \mathbb{N} : t_k > 0\}$ of Algorithm 3 (`DS-SP`).
-/
def dsspSeriousSteps (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (β tBar r t0 : ℝ) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    Set ℕ :=
  {k | 0 < (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1}

/-- Definitional unfolding of `dsspSeriousSteps`. -/
theorem dsspSeriousSteps_def (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (β tBar r t0 : ℝ) (τ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    dsspSeriousSteps f β tBar r t0 τ x S =
      {k | 0 < (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1} := by rfl

/-- Membership characterization for `dsspSeriousSteps`. -/
@[simp, grind =] theorem mem_dsspSeriousSteps_iff {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {β tBar r t0 : ℝ} {τ : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} {k : ℕ} :
    k ∈ dsspSeriousSteps f β tBar r t0 τ x S ↔
      0 < (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 := Iff.rfl

/-- Execution-sequence specification for Algorithm 3 (`DS-SP`): starts at $x_0$ with singleton
Clarke subgradient working sets $\mathcal{S}^0_{\varepsilon, i}(x_0) = \{\xi_{0, i}\}$, applies
`LBLS` whenever $\|\xi^*_k\| > \delta$ (taking a serious step and resetting working sets when
$t_k > 0$, or keeping $x_{k+1} = x_k$ and enriching $\mathcal{S}^k_{\varepsilon, i}$ with a
subgradient $\xi \in \partial_\varepsilon f_i(x_k)$ satisfying $\langle \xi, d_k \rangle \ge
-c \|\xi^*_k\|$ for $i \in \tilde{\mathcal{I}}_k$ when $t_k = 0$), and stays stationary once
$\|\xi^*_k\| \le \delta$. -/
def IsDsspSequence (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  x 0 = x0 ∧
    (∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) x0, S 0 i = {ξ}) ∧
    (∀ k,
      let ξStar := minNormSubgrad (S k)
      let res := lbls f (x k) ξStar β tBar r t0 τ
      (δ < ‖ξStar‖ →
        (0 < res.1 →
          x (k + 1) = x k + res.1 • normalizedSearchDir ξStar ∧
            ∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) (x (k + 1)), S (k + 1) i = {ξ}) ∧
        (res.1 = 0 →
          x (k + 1) = x k ∧
            ∀ i,
              (i ∈ res.2 →
                ∃ ξ ∈ goldsteinOpenSubdiff (f i) ε (x k),
                  -c * ‖ξStar‖ ≤ ⟪ξ, normalizedSearchDir ξStar⟫_ℝ ∧
                    S (k + 1) i = insert ξ (S k i)) ∧
              (i ∉ res.2 → S (k + 1) i = S k i))) ∧
      (‖ξStar‖ ≤ δ → x (k + 1) = x k ∧ S (k + 1) = S k))

/-- Definitional unfolding of `IsDsspSequence`. -/
theorem isDsspSequence_def (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    IsDsspSequence f x0 ε δ β tBar r t0 τ c x S =
      (x 0 = x0 ∧
        (∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) x0, S 0 i = {ξ}) ∧
        (∀ k,
          let ξStar := minNormSubgrad (S k)
          let res := lbls f (x k) ξStar β tBar r t0 τ
          (δ < ‖ξStar‖ →
            (0 < res.1 →
              x (k + 1) = x k + res.1 • normalizedSearchDir ξStar ∧
                ∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) (x (k + 1)), S (k + 1) i = {ξ}) ∧
            (res.1 = 0 →
              x (k + 1) = x k ∧
                ∀ i,
                  (i ∈ res.2 →
                    ∃ ξ ∈ goldsteinOpenSubdiff (f i) ε (x k),
                      -c * ‖ξStar‖ ≤ ⟪ξ, normalizedSearchDir ξStar⟫_ℝ ∧
                        S (k + 1) i = insert ξ (S k i)) ∧
                  (i ∉ res.2 → S (k + 1) i = S k i))) ∧
          (‖ξStar‖ ≤ δ → x (k + 1) = x k ∧ S (k + 1) = S k))) := by rfl

/-- Logical characterization of `IsDsspSequence`. -/
@[simp, grind =] theorem isDsspSequence_iff {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} :
    IsDsspSequence f x0 ε δ β tBar r t0 τ c x S ↔
      x 0 = x0 ∧
        (∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) x0, S 0 i = {ξ}) ∧
        (∀ k,
          let ξStar := minNormSubgrad (S k)
          let res := lbls f (x k) ξStar β tBar r t0 τ
          (δ < ‖ξStar‖ →
            (0 < res.1 →
              x (k + 1) = x k + res.1 • normalizedSearchDir ξStar ∧
                ∀ i, ∃ ξ ∈ clarkeGradSubdiff (f i) (x (k + 1)), S (k + 1) i = {ξ}) ∧
            (res.1 = 0 →
              x (k + 1) = x k ∧
                ∀ i,
                  (i ∈ res.2 →
                    ∃ ξ ∈ goldsteinOpenSubdiff (f i) ε (x k),
                      -c * ‖ξStar‖ ≤ ⟪ξ, normalizedSearchDir ξStar⟫_ℝ ∧
                        S (k + 1) i = insert ξ (S k i)) ∧
                  (i ∉ res.2 → S (k + 1) i = S k i))) ∧
          (‖ξStar‖ ≤ δ → x (k + 1) = x k ∧ S (k + 1) = S k)) := Iff.rfl

/-- Working-set invariants along any `IsDsspSequence`: at every iteration $k$ and objective $i$,
$\mathcal{S}^k_{\varepsilon, i}(x_k)$ is nonempty and contained in $\partial_\varepsilon f_i(x_k)$.
-/
theorem dssp_workingSet_invariants {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hε : 0 < ε) (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S) (k : ℕ) (i : Fin p) :
    (S k i).Nonempty ∧
      (S k i : Set (EuclideanSpace ℝ (Fin n))) ⊆ goldsteinOpenSubdiff (f i) ε (x k) := by
  induction k with
  | zero =>
    obtain ⟨ξ, hξ, hS0⟩ := hseq.2.1 i
    rw [hseq.1, hS0]
    refine ⟨Finset.singleton_nonempty ξ, ?_⟩
    simpa using clarkeGradSubdiff_subset_goldsteinOpenSubdiff (f i) hε x0 hξ
  | succ k ih =>
    have hstep := hseq.2.2 k
    dsimp only at hstep
    rcases lt_or_ge δ ‖minNormSubgrad (S k)‖ with hgt | hle
    · rcases lbls_dichotomy f (x k) (minNormSubgrad (S k)) β hr0 hr1 htBar htau with
        hpos | hzero
      · obtain ⟨_, hS1⟩ := (hstep.1 hgt).1 hpos.1
        obtain ⟨ξ, hξ, hSi⟩ := hS1 i
        rw [hSi]
        refine ⟨Finset.singleton_nonempty ξ, ?_⟩
        simpa using clarkeGradSubdiff_subset_goldsteinOpenSubdiff (f i) hε (x (k + 1)) hξ
      · obtain ⟨hx1, hS1⟩ := (hstep.1 hgt).2 hzero.1
        rw [hx1]
        by_cases hi : i ∈ (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).2
        · obtain ⟨ξ, hξ, _, hSi⟩ := (hS1 i).1 hi
          rw [hSi, Finset.coe_insert]
          exact ⟨Finset.insert_nonempty ξ (S k i), Set.insert_subset hξ ih.2⟩
        · rw [(hS1 i).2 hi]
          exact ih
    · obtain ⟨hx1, hS1⟩ := hstep.2 hle
      rw [hx1, hS1]
      exact ih

/-- Every objective value $f_i(x_k)$ is nonincreasing along any `IsDsspSequence`. -/
theorem dssp_obj_succ_le {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hβ : 0 ≤ β) (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S) (k : ℕ) (i : Fin p) :
    f i (x (k + 1)) ≤ f i (x k) := by
  have hstep := hseq.2.2 k
  dsimp only at hstep
  rcases lt_or_ge δ ‖minNormSubgrad (S k)‖ with hgt | hle
  · rcases lbls_dichotomy f (x k) (minNormSubgrad (S k)) β hr0 hr1 htBar htau with
      hpos | hzero
    · obtain ⟨hx1, _⟩ := (hstep.1 hgt).1 hpos.1
      rw [hx1]
      have hsuff := (suffDecrease_iff.1 hpos.2.2.2.1) i
      have hprod : 0 ≤ β * (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 *
          ‖minNormSubgrad (S k)‖ :=
        mul_nonneg (mul_nonneg hβ hpos.1.le) (norm_nonneg _)
      linarith
    · obtain ⟨hx1, _⟩ := (hstep.1 hgt).2 hzero.1
      rw [hx1]
  · obtain ⟨hx1, _⟩ := hstep.2 hle
    rw [hx1]

/-- Objective monotonicity along `IsDsspSequence`: $f_i(x_k) \le f_i(x_0)$ for all $k$ and $i$. -/
theorem dssp_obj_le_init {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hβ : 0 ≤ β) (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar) (htau : tBar ≤ r ^ τ * t0)
    (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S) (k : ℕ) (i : Fin p) :
    f i (x k) ≤ f i x0 := by
  induction k with
  | zero => rw [hseq.1]
  | succ k ih => exact (dssp_obj_succ_le hβ hr0 hr1 htBar htau hseq k i).trans ih

/-- At any serious step $k \in \mathcal{K}$ with $\|\xi^*_k\| > \delta$, every objective drops by
at least $\beta \bar t \delta$. -/
theorem dssp_obj_decrease_of_mem_seriousSteps {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hδ : 0 < δ) (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar)
    (htau : tBar ≤ r ^ τ * t0) (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S)
    {k : ℕ} (hgt : δ < ‖minNormSubgrad (S k)‖)
    (hk : k ∈ dsspSeriousSteps f β tBar r t0 τ x S) (i : Fin p) :
    f i (x (k + 1)) - f i (x k) ≤ -β * tBar * δ := by
  have hpos : 0 < (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 :=
    mem_dsspSeriousSteps_iff.1 hk
  have himp := lbls_pos_imp hr0 hr1 htBar htau hpos
  have hstep := hseq.2.2 k
  dsimp only at hstep
  obtain ⟨hx1, _⟩ := (hstep.1 hgt).1 hpos
  rw [hx1]
  have hsuff := (suffDecrease_iff.1 himp.2.2.1) i
  have hmul : β * tBar * δ ≤
      β * (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 * ‖minNormSubgrad (S k)‖ := by
    have h1 : β * tBar ≤ β * (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 :=
      mul_le_mul_of_nonneg_left himp.1 hβ.le
    exact mul_le_mul h1 hgt.le hδ.le (mul_nonneg hβ.le hpos.le)
  linarith

/-! ### Canonical Realization of `DS-SP` via `lbls` and `fes` -/

private noncomputable def chooseClarkeGrad (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite _ (clarkeGradSubdiff g y).Nonempty (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma chooseClarkeGrad_mem {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyLipschitz g) (y : EuclideanSpace ℝ (Fin n)) :
    chooseClarkeGrad g y ∈ clarkeGradSubdiff g y := by
  have hne := (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hg y).nonempty_clarkeGradSubdiff
  rw [chooseClarkeGrad]; split_ifs; exact Classical.choose_spec _

private noncomputable def dsspState (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c η : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × (Fin p → Finset (EuclideanSpace ℝ (Fin n)))
  | 0 => (x0, fun i ↦ {chooseClarkeGrad (f i) x0})
  | k + 1 =>
    let st := dsspState f x0 ε δ β tBar r t0 τ c η k
    let ξStar := minNormSubgrad st.2
    @ite _ (δ < ‖ξStar‖) (Classical.propDecidable _)
      (let res := lbls f st.1 ξStar β tBar r t0 τ
       @ite _ (0 < res.1) (Classical.propDecidable _)
         (let xNext := st.1 + res.1 • normalizedSearchDir ξStar
          (xNext, fun i ↦ {chooseClarkeGrad (f i) xNext}))
         (st.1, fun i ↦ if i ∈ res.2 then
           insert (fes (f i) st.1 ξStar ε β tBar c η) (st.2 i) else st.2 i))
      st

/-- Canonical iterate sequence $x_k$ generated by `DS-SP` using `lbls` and `fes`. -/
noncomputable def dsspPoints (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c η : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (dsspState f x0 ε δ β tBar r t0 τ c η k).1

/-- Canonical working-set sequence $\mathcal{S}^k_{\varepsilon, i}(x_k)$ generated by `DS-SP`
using `lbls` and `fes`. -/
noncomputable def dsspSets (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c η : ℝ) (k : ℕ) :
    Fin p → Finset (EuclideanSpace ℝ (Fin n)) :=
  (dsspState f x0 ε δ β tBar r t0 τ c η k).2

/-- The canonical `(dsspPoints, dsspSets)` sequence satisfies `IsDsspSequence` whenever every
objective is weakly upper semismooth and the `LBLS`/`FES` parameters are valid. -/
theorem isDsspSequence_dsspPoints {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, IsWeaklyUpperSemismooth (f i)) (x0 : EuclideanSpace ℝ (Fin n))
    {ε δ β tBar : ℝ} (r t0 : ℝ) (τ : ℕ) {c η : ℝ} (hδ : 0 < δ) (htBar0 : 0 < tBar)
    (htBarε : tBar < ε) (hβc : β < c) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsDsspSequence f x0 ε δ β tBar r t0 τ c
      (dsspPoints f x0 ε δ β tBar r t0 τ c η) (dsspSets f x0 ε δ β tBar r t0 τ c η) := by
  refine ⟨rfl, fun i ↦ ⟨chooseClarkeGrad (f i) x0, chooseClarkeGrad_mem (hf i).locallyLipschitz x0,
    rfl⟩, fun k ↦ ?_⟩
  dsimp only [dsspPoints, dsspSets]
  set st := dsspState f x0 ε δ β tBar r t0 τ c η k
  set ξStar := minNormSubgrad st.2
  set res := lbls f st.1 ξStar β tBar r t0 τ
  refine ⟨fun hgt ↦ ⟨fun hpos ↦ ?_, fun hzero ↦ ?_⟩, fun hle ↦ ?_⟩
  · have hst : dsspState f x0 ε δ β tBar r t0 τ c η (k + 1) =
        (st.1 + res.1 • normalizedSearchDir ξStar,
          fun i ↦ {chooseClarkeGrad (f i) (st.1 + res.1 • normalizedSearchDir ξStar)}) := by
      simp [dsspState, st, ξStar, res, hgt, hpos]
    rw [hst]
    exact ⟨rfl, fun i ↦ ⟨chooseClarkeGrad (f i) _,
      chooseClarkeGrad_mem (hf i).locallyLipschitz _, rfl⟩⟩
  · have hnotpos : ¬ (0 < res.1) := by linarith
    have hst : dsspState f x0 ε δ β tBar r t0 τ c η (k + 1) =
        (st.1, fun i ↦ if i ∈ res.2 then
          insert (fes (f i) st.1 ξStar ε β tBar c η) (st.2 i) else st.2 i) := by
      simp [dsspState, st, ξStar, res, hgt, hnotpos]
    rw [hst]
    have hξStar_ne : ξStar ≠ 0 := norm_pos_iff.1 (hδ.trans hgt)
    refine ⟨rfl, fun i ↦ ⟨fun hi ↦ ?_, fun hni ↦ by simp [hni]⟩⟩
    obtain ⟨hmem, hcrit⟩ :=
      fes_spec_of_mem_lbls (hf i) hξStar_ne htBar0 htBarε hβc hη hi
    refine ⟨fes (f i) st.1 ξStar ε β tBar c η, hmem, hcrit, ?_⟩
    simp [hi]
  · have hnotgt : ¬ (δ < ‖ξStar‖) := not_lt.2 hle
    have hst : dsspState f x0 ε δ β tBar r t0 τ c η (k + 1) = st := by
      simp [dsspState, st, ξStar, hnotgt]
    rw [hst]
    exact ⟨rfl, rfl⟩

/-! ### Lemma 4.2 and Theorem 4.3: Finite Termination of `DS-SP` -/

/-- **Lemma 4.2**: Under `StandingAssumption f x0`, if Algorithm 3 (`DS-SP`) does not terminate
($\|\xi^*_k\| > \delta$ for all $k$), then the serious-step index set
$\mathcal{K} = \{k : t_k > 0\}$ is finite. -/
theorem finite_dsspSeriousSteps {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hδ : 0 < δ) (hβ : 0 < β) (hr0 : 0 < r) (hr1 : r ≤ 1) (htBar : 0 < tBar)
    (htau : tBar ≤ r ^ τ * t0) (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S)
    (hnonterm : ∀ k, δ < ‖minNormSubgrad (S k)‖) :
    (dsspSeriousSteps f β tBar r t0 τ x S).Finite := by
  classical
  obtain ⟨j, xStar, hmin⟩ := hA.exists_global_min
  set K := dsspSeriousSteps f β tBar r t0 τ x S
  have hdec : ∀ k : ℕ,
      f j (x k) ≤ f j x0 - (((Finset.range k).filter (· ∈ K)).card : ℝ) * (β * tBar * δ) := by
    intro k
    induction k with
    | zero => simp [hseq.1]
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hk : k ∈ K
      · rw [ite_eq_left_iff.2 fun h ↦ (h hk).elim, Finset.card_insert_of_notMem (by simp)]
        have hdrop :=
          dssp_obj_decrease_of_mem_seriousSteps hδ hβ hr0 hr1 htBar htau hseq (hnonterm k) hk j
        push_cast
        linarith
      · rw [ite_eq_right_iff.2 fun h ↦ (hk h).elim]
        have hstep := dssp_obj_succ_le hβ.le hr0 hr1 htBar htau hseq k j
        linarith
  by_contra hnotfin
  have hinf : K.Infinite := Set.not_finite.1 hnotfin
  have hstep_pos : 0 < β * tBar * δ := mul_pos (mul_pos hβ htBar) hδ
  obtain ⟨M, hM⟩ := exists_nat_gt ((f j x0 - f j xStar) / (β * tBar * δ))
  obtain ⟨T, hTK, hTcard⟩ := hinf.exists_subset_card_eq M
  let N : ℕ := T.sup id + 1
  have hT_sub : T ⊆ (Finset.range N).filter (· ∈ K) := fun q hq ↦ by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hTK hq⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)
  have hcard_ge : (M : ℝ) ≤ (((Finset.range N).filter (· ∈ K)).card : ℝ) := by
    exact_mod_cast (hTcard ▸ Finset.card_le_card hT_sub)
  have h1 := hmin (x N)
  have h2 := hdec N
  have h3 : f j x0 - f j xStar < (M : ℝ) * (β * tBar * δ) := (div_lt_iff₀ hstep_pos).1 hM
  nlinarith

/-- **Theorem 4.3**: Under `StandingAssumption f x0`, every `IsDsspSequence` terminates after
finitely many iterations at a $(\delta, \mathcal{S}_\varepsilon(x_k))$-substationary point. -/
theorem dssp_terminates {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hδ : 0 < δ) (hβ : 0 < β) (htBar0 : 0 < tBar) (htBarε : tBar < ε)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (htau : tBar ≤ r ^ τ * t0) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hseq : IsDsspSequence f x0 ε δ β tBar r t0 τ c x S) :
    ∃ k : ℕ, IsDeltaSubstationary f ε δ (x k) (S k) := by
  have hp : 0 < p := hA.pos_objectives
  have hε : 0 < ε := htBar0.trans htBarε
  have hlip : ∀ i, LocallyLipschitz (f i) := fun i ↦
    ((standingAssumption_iff.1 hA).1 i).locallyLipschitz
  by_contra hno
  have hnonterm : ∀ k, δ < ‖minNormSubgrad (S k)‖ := fun k ↦ by
    refine lt_of_not_ge fun hle ↦ hno ⟨k, ?_⟩
    rw [isDeltaSubstationary_iff_norm_minNormSubgrad_le hp]
    exact ⟨hε, hδ,
      fun i ↦ (dssp_workingSet_invariants hε hr0 hr1 htBar0 htau hseq k i).1,
      fun i ↦ (dssp_workingSet_invariants hε hr0 hr1 htBar0 htau hseq k i).2, hle⟩
  have hK_fin : (dsspSeriousSteps f β tBar r t0 τ x S).Finite :=
    finite_dsspSeriousSteps hA hδ hβ hr0 hr1 htBar0 htau hseq hnonterm
  let k0 : ℕ :=
    @dite _ (dsspSeriousSteps f β tBar r t0 τ x S).Nonempty (Classical.propDecidable _)
      (fun hne ↦ hK_fin.toFinset.max' (hK_fin.toFinset_nonempty.2 hne) + 1)
      (fun _ ↦ 0)
  have ht_zero : ∀ k ≥ k0, (lbls f (x k) (minNormSubgrad (S k)) β tBar r t0 τ).1 = 0 := by
    intro k hk
    have hk_not : k ∉ dsspSeriousSteps f β tBar r t0 τ x S := by
      intro hmem
      have hne : (dsspSeriousSteps f β tBar r t0 τ x S).Nonempty := ⟨k, hmem⟩
      have hk0_eq : k0 = hK_fin.toFinset.max' (hK_fin.toFinset_nonempty.2 hne) + 1 := by
        simp [k0, hne]
      have hle := Finset.le_max' hK_fin.toFinset k (hK_fin.mem_toFinset.2 hmem)
      omega
    have hnonneg := lbls_fst_nonneg f (x k) (minNormSubgrad (S k)) β hr0 hr1 htBar0 htau
    exact le_antisymm (not_lt.1 (mt mem_dsspSeriousSteps_iff.2 hk_not)) hnonneg
  let xBar : EuclideanSpace ℝ (Fin n) := x k0
  have hx_eq : ∀ m : ℕ, x (k0 + m) = xBar := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep := hseq.2.2 (k0 + m)
      dsimp only at hstep
      rw [show k0 + (m + 1) = (k0 + m) + 1 by omega,
        ((hstep.1 (hnonterm (k0 + m))).2 (ht_zero (k0 + m) (by omega))).1, ih]
  obtain ⟨C, hC_bound⟩ := (isCompact_goldsteinSubdiffHull hlip ε xBar).isBounded.subset_closedBall 0
  let CBar : ℝ := max C δ
  have hCBar_pos : 0 < CBar := lt_of_lt_of_le hδ (le_max_right C δ)
  have hδ_le_CBar : δ ≤ CBar := le_max_right C δ
  have hnorm_le_CBar : ∀ ξ ∈ goldsteinSubdiffHull f ε xBar, ‖ξ‖ ≤ CBar := fun ξ hξ ↦ by
    have h1 : ‖ξ‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC_bound hξ
    exact h1.trans (le_max_left C δ)
  let α : ℝ := 1 - (1 - c) ^ 2 * δ ^ 2 / (4 * CBar ^ 2)
  have hα_pos : 0 < α := by
    have hdenom : 0 < 4 * CBar ^ 2 := by positivity
    have hnum : (1 - c) ^ 2 * δ ^ 2 < 4 * CBar ^ 2 := by
      have h1 : (1 - c) ^ 2 ≤ 1 := by nlinarith
      have h2 : δ ^ 2 ≤ CBar ^ 2 := pow_le_pow_left₀ hδ.le hδ_le_CBar 2
      nlinarith
    have hfrac : (1 - c) ^ 2 * δ ^ 2 / (4 * CBar ^ 2) < 1 := (div_lt_one hdenom).2 hnum
    dsimp only [α]; linarith
  have hα_lt_one : α < 1 := by
    have hfrac : 0 < (1 - c) ^ 2 * δ ^ 2 / (4 * CBar ^ 2) := by
      have : 0 < 1 - c := sub_pos.2 hc1
      positivity
    dsimp only [α]; linarith
  have hcontract : ∀ m : ℕ,
      ‖minNormSubgrad (S (k0 + (m + 1)))‖ ^ 2 ≤ α * ‖minNormSubgrad (S (k0 + m))‖ ^ 2 := by
    intro m
    set k := k0 + m
    set ξStar := minNormSubgrad (S k)
    have hξStar_gt : δ < ‖ξStar‖ := hnonterm k
    have hξStar_ne : ξStar ≠ 0 := norm_pos_iff.1 (hδ.trans hξStar_gt)
    have hzero_k : (lbls f (x k) ξStar β tBar r t0 τ).1 = 0 := ht_zero k (by omega)
    have himp := lbls_eq_zero_imp hr0 hr1 htBar0 htau hzero_k
    obtain ⟨iK, hiK⟩ := himp.1
    have hstep := hseq.2.2 k
    dsimp only at hstep
    obtain ⟨_, hS1⟩ := (hstep.1 hξStar_gt).2 hzero_k
    obtain ⟨ξNew, hξNew_mem, hcrit, hSiK⟩ := (hS1 iK).1 hiK
    have hinner_le : ⟪ξNew, ξStar⟫_ℝ ≤ c * ‖ξStar‖ ^ 2 :=
      (neg_mul_norm_le_inner_normalizedSearchDir_iff hξStar_ne).1 hcrit
    have hS_sub : ∀ i, S k i ⊆ S (k + 1) i := fun i ↦ by
      by_cases hi : i ∈ (lbls f (x k) ξStar β tBar r t0 τ).2
      · obtain ⟨g, _, _, hSi⟩ := (hS1 i).1 hi
        rw [hSi]; exact Finset.subset_insert g (S k i)
      · rw [(hS1 i).2 hi]
    have hinv_k := dssp_workingSet_invariants hε hr0 hr1 htBar0 htau hseq k
    have hinv_k1 := dssp_workingSet_invariants hε hr0 hr1 htBar0 htau hseq (k + 1)
    have hξStar_mem_k : ξStar ∈ approxHull (S k) := minNormSubgrad_mem hp (fun i ↦ (hinv_k i).1)
    have happrox_sub : approxHull (S k) ⊆ approxHull (S (k + 1)) := by
      rw [approxHull_def, approxHull_def]
      exact convexHull_mono (iUnion_mono fun i ↦ Finset.coe_subset.2 (hS_sub i))
    have hξStar_mem_k1 : ξStar ∈ approxHull (S (k + 1)) := happrox_sub hξStar_mem_k
    have hξNew_mem_k1 : ξNew ∈ approxHull (S (k + 1)) :=
      mem_approxHull_of_mem (hSiK ▸ Finset.mem_insert_self ξNew (S k iK))
    have hξNew_norm : ‖ξNew‖ ≤ CBar := by
      refine hnorm_le_CBar ξNew ?_
      rw [← hx_eq m]
      exact goldsteinOpenSubdiff_subset_goldsteinSubdiffHull f ε (x k) iK hξNew_mem
    have hξStar_norm : ‖ξStar‖ ≤ CBar := by
      refine hnorm_le_CBar ξStar ?_
      rw [← hx_eq m]
      have hsub := approxHull_subset_convexHull_goldsteinOpenSubdiff fun i ↦ (hinv_k i).2
      rw [← goldsteinSubdiffHull_def] at hsub
      exact hsub hξStar_mem_k
    have hdiff_norm : ‖ξNew - ξStar‖ ≤ 2 * CBar :=
      (norm_sub_le ξNew ξStar).trans (by linarith)
    let tStar : ℝ := (1 - c) * ‖ξStar‖ ^ 2 / (4 * CBar ^ 2)
    have htStar_pos : 0 < tStar := by
      have : 0 < 1 - c := sub_pos.2 hc1
      have : 0 < ‖ξStar‖ := hδ.trans hξStar_gt
      positivity
    have htStar_lt_one : tStar < 1 := by
      have hdenom : 0 < 4 * CBar ^ 2 := by positivity
      have h1 : 1 - c ≤ 1 := by linarith
      have h2 : ‖ξStar‖ ^ 2 ≤ CBar ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξStar_norm 2
      have hnum : (1 - c) * ‖ξStar‖ ^ 2 < 4 * CBar ^ 2 := by nlinarith
      exact (div_lt_one hdenom).2 hnum
    have hcomb_mem : tStar • ξNew + (1 - tStar) • ξStar ∈ approxHull (S (k + 1)) :=
      (convex_approxHull (S (k + 1))) hξNew_mem_k1 hξStar_mem_k1 htStar_pos.le
        (sub_nonneg.2 htStar_lt_one.le) (by ring)
    have hnorm_sq_le : ‖minNormSubgrad (S (k + 1))‖ ^ 2 ≤
        ‖tStar • ξNew + (1 - tStar) • ξStar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_minNormSubgrad_le hp (fun i ↦ (hinv_k1 i).1) hcomb_mem) 2
    have hcomb_eq : tStar • ξNew + (1 - tStar) • ξStar = ξStar + tStar • (ξNew - ξStar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hexpand : ‖ξStar + tStar • (ξNew - ξStar)‖ ^ 2 =
        tStar ^ 2 * ‖ξNew - ξStar‖ ^ 2 + 2 * tStar * (⟪ξNew, ξStar⟫_ℝ - ‖ξStar‖ ^ 2) +
          ‖ξStar‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg htStar_pos.le, inner_smul_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm ξStar ξNew]
      ring
    have hdiff_sq : ‖ξNew - ξStar‖ ^ 2 ≤ 4 * CBar ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2
      nlinarith
    have hphi_le : ‖minNormSubgrad (S (k + 1))‖ ^ 2 ≤
        4 * tStar ^ 2 * CBar ^ 2 + (1 - 2 * tStar * (1 - c)) * ‖ξStar‖ ^ 2 := by
      rw [hcomb_eq, hexpand] at hnorm_sq_le
      have h1 : tStar ^ 2 * ‖ξNew - ξStar‖ ^ 2 ≤ 4 * tStar ^ 2 * CBar ^ 2 := by nlinarith
      have h2 : 2 * tStar * (⟪ξNew, ξStar⟫_ℝ - ‖ξStar‖ ^ 2) ≤
          2 * tStar * (c * ‖ξStar‖ ^ 2 - ‖ξStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hphi_eq : 4 * tStar ^ 2 * CBar ^ 2 + (1 - 2 * tStar * (1 - c)) * ‖ξStar‖ ^ 2 =
        (1 - (1 - c) ^ 2 * ‖ξStar‖ ^ 2 / (4 * CBar ^ 2)) * ‖ξStar‖ ^ 2 := by
      dsimp only [tStar]
      have hne : (4 * CBar ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hα_bound : 1 - (1 - c) ^ 2 * ‖ξStar‖ ^ 2 / (4 * CBar ^ 2) ≤ α := by
      dsimp only [α]
      have hsq : δ ^ 2 ≤ ‖ξStar‖ ^ 2 := pow_le_pow_left₀ hδ.le hξStar_gt.le 2
      have hdiv : (1 - c) ^ 2 * δ ^ 2 / (4 * CBar ^ 2) ≤
          (1 - c) ^ 2 * ‖ξStar‖ ^ 2 / (4 * CBar ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)
      linarith
    have hfinal : (1 - (1 - c) ^ 2 * ‖ξStar‖ ^ 2 / (4 * CBar ^ 2)) * ‖ξStar‖ ^ 2 ≤
        α * ‖ξStar‖ ^ 2 := mul_le_mul_of_nonneg_right hα_bound (sq_nonneg _)
    rw [show k0 + (m + 1) = k + 1 by omega]
    exact hphi_le.trans (hphi_eq.le.trans hfinal)
  have hgeom : ∀ m : ℕ,
      ‖minNormSubgrad (S (k0 + m))‖ ^ 2 ≤ α ^ m * ‖minNormSubgrad (S k0)‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖minNormSubgrad (S (k0 + (m + 1)))‖ ^ 2
          ≤ α * ‖minNormSubgrad (S (k0 + m))‖ ^ 2 := hcontract m
        _ ≤ α * (α ^ m * ‖minNormSubgrad (S k0)‖ ^ 2) := mul_le_mul_of_nonneg_left ih hα_pos.le
        _ = α ^ (m + 1) * ‖minNormSubgrad (S k0)‖ ^ 2 := by rw [pow_succ']; ring
  have htend : Tendsto (fun m : ℕ ↦ α ^ m * ‖minNormSubgrad (S k0)‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt_one).mul_const
      (‖minNormSubgrad (S k0)‖ ^ 2)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  have hgt_sq : δ ^ 2 < ‖minNormSubgrad (S (k0 + m))‖ ^ 2 :=
    pow_lt_pow_left₀ (hnonterm (k0 + m)) hδ.le (by norm_num)
  linarith [hgeom m]

/-- Concrete `DS-SP` operator returning the first terminating iterate `(x_k, S^k)` along the
canonical `(dsspPoints, dsspSets)` execution. -/
noncomputable def dssp (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c η : ℝ) :
    EuclideanSpace ℝ (Fin n) × (Fin p → Finset (EuclideanSpace ℝ (Fin n))) :=
  @dite _ (∃ k : ℕ, IsDeltaSubstationary f ε δ
      (dsspPoints f x0 ε δ β tBar r t0 τ c η k) (dsspSets f x0 ε δ β tBar r t0 τ c η k))
    (Classical.propDecidable _)
    (fun h ↦
      let kStar := @Nat.find _ (fun _ ↦ Classical.propDecidable _) h
      (dsspPoints f x0 ε δ β tBar r t0 τ c η kStar, dsspSets f x0 ε δ β tBar r t0 τ c η kStar))
    (fun _ ↦ (x0, dsspSets f x0 ε δ β tBar r t0 τ c η 0))

/-- Definitional unfolding of `dssp`. -/
theorem dssp_def (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ β tBar r t0 : ℝ) (τ : ℕ) (c η : ℝ) :
    dssp f x0 ε δ β tBar r t0 τ c η =
      @dite _ (∃ k : ℕ, IsDeltaSubstationary f ε δ
          (dsspPoints f x0 ε δ β tBar r t0 τ c η k) (dsspSets f x0 ε δ β tBar r t0 τ c η k))
        (Classical.propDecidable _)
        (fun h ↦
          let kStar := @Nat.find _ (fun _ ↦ Classical.propDecidable _) h
          (dsspPoints f x0 ε δ β tBar r t0 τ c η kStar,
            dsspSets f x0 ε δ β tBar r t0 τ c η kStar))
        (fun _ ↦ (x0, dsspSets f x0 ε δ β tBar r t0 τ c η 0)) := by rfl

/-- Specification of `dssp`: under `StandingAssumption f x0` and valid parameters, `dssp` outputs
a $(\delta, \mathcal{S}_\varepsilon(x_{\mathrm{out}}))$-substationary point satisfying
$f_i(x_{\mathrm{out}}) \le f_i(x_0)$ for all $i$. -/
theorem dssp_spec {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ β tBar r t0 : ℝ} {τ : ℕ} {c η : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (htBar0 : 0 < tBar)
    (htBarε : tBar < ε) (hr0 : 0 < r) (hr1 : r ≤ 1) (htau : tBar ≤ r ^ τ * t0)
    (hβc : β < c) (hc1 : c < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsDeltaSubstationary f ε δ
        (dssp f x0 ε δ β tBar r t0 τ c η).1 (dssp f x0 ε δ β tBar r t0 τ c η).2 ∧
      ∀ i, f i (dssp f x0 ε δ β tBar r t0 τ c η).1 ≤ f i x0 := by
  have hseq :=
    isDsspSequence_dsspPoints (standingAssumption_iff.1 hA).1 x0 r t0 τ hδ htBar0 htBarε hβc hη
  have hex :=
    dssp_terminates hA hδ hβ htBar0 htBarε hr0 hr1 htau (hβ.trans hβc).le hc1 hseq
  simp only [dssp_def, hex, ↓reduceDIte]
  exact ⟨@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex,
    fun i ↦ dssp_obj_le_init hβ.le hr0 hr1 htBar0 htau hseq _ i⟩

/-! ### Remark 4.1, Algorithm 4, and Theorem 4.4 -/

private lemma tendsto_finset_sum_univ {α : Type*} [Fintype α] {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {u : α → ℕ → E} {a : α → E}
    (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i : α, u i k) atTop (𝓝 (∑ i : α, a i)) := by
  classical
  have hgen : ∀ s : Finset α, Tendsto (fun k ↦ ∑ i ∈ s, u i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert j t hj ih =>
      simpa [Finset.sum_insert hj] using (hu j).add ih
  exact hgen Finset.univ

/-- Subsequence limit theorem: if $x_m \to x^*$, $\varepsilon_m \to 0$, $\delta_m \to 0$, and each
$x_m$ is $(\delta_m, \mathcal{S}_{\varepsilon_m}(x_m))$-substationary, then $x^*$ is Clarke
substationary. -/
theorem isClarkeSubstationary_of_tendsto_isDeltaSubstationary
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hp : 0 < p) (hf : ∀ i, LocallyLipschitz (f i))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {εSeq δSeq : ℕ → ℝ}
    {SSeq : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq atTop (𝓝 xStar)) (hε : Tendsto εSeq atTop (𝓝 0))
    (hδ : Tendsto δSeq atTop (𝓝 0))
    (hsub : ∀ m, IsDeltaSubstationary f (εSeq m) (δSeq m) (xSeq m) (SSeq m)) :
    IsClarkeSubstationary f xStar := by
  have hε_pos : ∀ m, 0 < εSeq m := fun m ↦ (isDeltaSubstationary_iff.1 (hsub m)).1
  have hex_rep : ∀ m : ℕ, ∃ (w : Fin p → ℝ) (g : Fin p → EuclideanSpace ℝ (Fin n)),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ i, g i ∈ goldsteinOpenSubdiff (f i) (εSeq m) (xSeq m)) ∧
        ‖∑ i, w i • g i‖ ≤ δSeq m := fun m ↦ by
    have hm := isDeltaSubstationary_iff.1 (hsub m)
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hm.2.2.2.2
    have hξ_gold : ξ ∈ convexHull ℝ (⋃ i : Fin p, goldsteinOpenSubdiff (f i) (εSeq m) (xSeq m)) :=
      approxHull_subset_convexHull_goldsteinOpenSubdiff hm.2.2.2.1 hξ_mem
    obtain ⟨w, g, hw, hsum, hg, hcomb⟩ := (mem_convexHull_iUnion_of_convex hp
      (fun i ↦ convex_goldsteinOpenSubdiff (f i) (εSeq m) (xSeq m))
      (fun i ↦ nonempty_goldsteinOpenSubdiff (hf i) (hε_pos m) (xSeq m))).1 hξ_gold
    exact ⟨w, g, hw, hsum, hg, hcomb.symm ▸ hξ_norm⟩
  choose wSeq gSeq hw_nonneg hw_sum hg_mem hcomb_norm using hex_rep
  have hev_xy : ∀ᶠ m in atTop, xSeq m ∈ Metric.ball xStar 1 ∧ εSeq m ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [hx.eventually (Metric.ball_mem_nhds xStar one_pos),
      hε.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with m hxm hεm
    refine ⟨hxm, hε_pos m, ?_⟩
    simpa [Real.dist_eq, abs_of_pos (hε_pos m)] using Metric.mem_ball.1 hεm
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hev_xy
  choose Bi hBi_nonneg hBi_bound using
    fun i : Fin p ↦ exists_norm_bound_goldsteinOpenSubdiff_nhds (hf i) xStar
  let B : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ Bi
  let K : Set ((Fin p → ℝ) × (Fin p → EuclideanSpace ℝ (Fin n))) :=
    (Set.univ.pi fun _ : Fin p ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin p ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B)
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ B)
  have hmem_K : ∀ k : ℕ, (wSeq (k + M0), gSeq (k + M0)) ∈ K := fun k ↦ by
    refine ⟨fun i _ ↦ ⟨hw_nonneg (k + M0) i, ?_⟩, fun i _ ↦ ?_⟩
    · have hle : wSeq (k + M0) i ≤ ∑ j : Fin p, wSeq (k + M0) j :=
        Finset.single_le_sum (fun j _ ↦ hw_nonneg (k + M0) j) (Finset.mem_univ i)
      linarith [hw_sum (k + M0)]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hxy := hM0 (k + M0) (Nat.le_add_left M0 k)
      have h1 := hBi_bound i _ hxy.1 _ hxy.2 _ (hg_mem (k + M0) i)
      exact h1.trans (Finset.le_sup' Bi (Finset.mem_univ i))
  obtain ⟨⟨wStar, gStar⟩, _, φ, hφ_mono, hwg_tend⟩ := hK_comp.tendsto_subseq hmem_K
  let ψ : ℕ → ℕ := fun k ↦ φ k + M0
  have hψ_tend : Tendsto ψ atTop atTop :=
    (tendsto_add_atTop_nat M0).comp hφ_mono.tendsto_atTop
  have hw_tend : ∀ i, Tendsto (fun k ↦ wSeq (ψ k) i) atTop (𝓝 (wStar i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hwg_tend)
  have hg_tend : ∀ i, Tendsto (fun k ↦ gSeq (ψ k) i) atTop (𝓝 (gStar i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hwg_tend)
  have hwStar_nonneg : ∀ i, 0 ≤ wStar i := fun i ↦
    ge_of_tendsto (hw_tend i) (Eventually.of_forall fun k ↦ hw_nonneg (ψ k) i)
  have hwStar_sum : ∑ i, wStar i = 1 := by
    have hsum_tend : Tendsto (fun k ↦ ∑ i : Fin p, wSeq (ψ k) i) atTop (𝓝 (∑ i, wStar i)) :=
      tendsto_finset_sum_univ hw_tend
    exact tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr fun k ↦ (hw_sum (ψ k)).symm)
  have hgStar_mem : ∀ i, gStar i ∈ clarkeGradSubdiff (f i) xStar := fun i ↦
    mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff (hf i) (hx.comp hψ_tend)
      (hε.comp hψ_tend) (Eventually.of_forall fun k ↦ hε_pos (ψ k))
      (Eventually.of_forall fun k ↦ hg_mem (ψ k) i) (hg_tend i)
  have hcomb_tend : Tendsto (fun k ↦ ∑ i : Fin p, wSeq (ψ k) i • gSeq (ψ k) i) atTop
      (𝓝 (∑ i, wStar i • gStar i)) :=
    tendsto_finset_sum_univ fun i ↦ (hw_tend i).smul (hg_tend i)
  have hcomb_zero : Tendsto (fun k ↦ ∑ i : Fin p, wSeq (ψ k) i • gSeq (ψ k) i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hcomb_norm (ψ k)) (hδ.comp hψ_tend)
  have hzero : ∑ i, wStar i • gStar i = 0 := tendsto_nhds_unique hcomb_tend hcomb_zero
  exact (isClarkeSubstationary_iff_exists_weights hp hf).2
    ⟨wStar, gStar, hwStar_nonneg, hwStar_sum, hgStar_mem, hzero⟩

/-- **Remark 4.1**: Every accumulation point $x^*$ of any sequence $\{x_\nu\}$ for which each
$x_{\nu+1}$ is $(\delta_\nu, \mathcal{S}_{\varepsilon_\nu}(x_{\nu+1}))$-substationary with
$\varepsilon_\nu, \delta_\nu \to 0^+$ is Clarke substationary. -/
theorem isClarkeSubstationary_of_mapClusterPt_isDeltaSubstationary
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} (hp : 0 < p) (hf : ∀ i, LocallyLipschitz (f i))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {ε δ : ℕ → ℝ}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsub : ∀ ν, IsDeltaSubstationary f (ε ν) (δ ν) (x (ν + 1)) (S ν))
    (hclust : MapClusterPt xStar atTop x) :
    IsClarkeSubstationary f xStar := by
  have hex : ∀ m prev : ℕ, ∃ k > prev, dist (x k) xStar < 1 / ((m : ℝ) + 1) := fun m prev ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
      one_div_pos.2 (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have hfr := mapClusterPt_iff_frequently.1 hclust (Metric.ball xStar (1 / ((m : ℝ) + 1)))
      (Metric.ball_mem_nhds xStar hpos)
    obtain ⟨k, hk_ball, hk_gt⟩ := (hfr.and_eventually (eventually_gt_atTop prev)).exists
    exact ⟨k, hk_gt, Metric.mem_ball.1 hk_ball⟩
  choose nxt hnxt_gt hnxt_dist using hex
  let φ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun j acc ↦ nxt j acc) m
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ hnxt_gt m (φ m)
  have hx_tend : Tendsto (fun m ↦ x (φ (m + 1))) atTop (𝓝 xStar) :=
    tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hnxt_dist m (φ m)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ge : ∀ m, 1 ≤ φ (m + 1) := fun m ↦ Nat.succ_le_of_lt (hφ_mono (Nat.succ_pos m))
  let ψ : ℕ → ℕ := fun m ↦ φ (m + 1) - 1
  have hψ_succ : ∀ m, ψ m + 1 = φ (m + 1) := fun m ↦ Nat.sub_add_cancel (hφ_ge m)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦ by
    have hlt : φ (m + 1) < φ (m + 1 + 1) := hφ_mono (show m + 1 < m + 1 + 1 by omega)
    have h1 := hφ_ge m
    have h2 := hφ_ge (m + 1)
    dsimp only [ψ]; omega
  have hx_shift : Tendsto (fun m ↦ x (ψ m + 1)) atTop (𝓝 xStar) :=
    hx_tend.congr fun m ↦ by rw [hψ_succ m]
  exact isClarkeSubstationary_of_tendsto_isDeltaSubstationary hp hf hx_shift
    (hε.comp hψ_mono.tendsto_atTop) (hδ.comp hψ_mono.tendsto_atTop) (fun m ↦ hsub (ψ m))

/-- Execution-sequence specification for Algorithm 4 with $\rho = 0$: starts at $x_0$ and at each
outer iteration $\nu$ produces a $(\delta_\nu, \mathcal{S}_{\varepsilon_\nu}(x_{\nu+1}))$-
substationary iterate $x_{\nu+1}$ with nonincreasing objective values $f_i(x_{\nu+1}) \le
f_i(x_\nu)$. -/
def IsAlg4Sequence (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  x 0 = x0 ∧
    ∀ ν, IsDeltaSubstationary f (ε ν) (δ ν) (x (ν + 1)) (S ν) ∧
      ∀ i, f i (x (ν + 1)) ≤ f i (x ν)

/-- Definitional unfolding of `IsAlg4Sequence`. -/
theorem isAlg4Sequence_def (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))) :
    IsAlg4Sequence f x0 ε δ x S =
      (x 0 = x0 ∧
        ∀ ν, IsDeltaSubstationary f (ε ν) (δ ν) (x (ν + 1)) (S ν) ∧
          ∀ i, f i (x (ν + 1)) ≤ f i (x ν)) := by rfl

/-- Logical characterization of `IsAlg4Sequence`. -/
@[simp, grind =] theorem isAlg4Sequence_iff {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} :
    IsAlg4Sequence f x0 ε δ x S ↔
      x 0 = x0 ∧
        ∀ ν, IsDeltaSubstationary f (ε ν) (δ ν) (x (ν + 1)) (S ν) ∧
          ∀ i, f i (x (ν + 1)) ≤ f i (x ν) := Iff.rfl

/-- Objective monotonicity along Algorithm 4: $f_i(x_\nu) \le f_i(x_0)$ for all $\nu$ and $i$. -/
theorem alg4_obj_le_init {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε δ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlg4Sequence f x0 ε δ x S) (ν : ℕ) (i : Fin p) :
    f i (x ν) ≤ f i x0 := by
  induction ν with
  | zero => rw [hseq.1]
  | succ ν ih => exact ((hseq.2 ν).2 i).trans ih

/-- Finite stopping of Algorithm 4 when $\rho > 0$ and $\varepsilon_\nu, \delta_\nu \to 0$. -/
theorem alg4_terminates_of_pos {ε δ : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ ν : ℕ, δ ν < ρ ∧ ε ν < ρ :=
  ((hδ.eventually (gt_mem_nhds hρ)).and (hε.eventually (gt_mem_nhds hρ))).exists

/-- **Theorem 4.4 (Existence of accumulation points)**: Under `StandingAssumption f x0`, any
Algorithm 4 sequence $\{x_\nu\}$ stays in the compact sublevel set $\mathrm{lev}_{f_j(x_0)}(f_j)$
and therefore admits at least one accumulation point $x^*$. -/
theorem alg4_exists_clusterPt {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlg4Sequence f x0 ε δ x S) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), MapClusterPt xStar atTop x := by
  obtain ⟨j, hcomp⟩ := hA.exists_isCompact_sublevelSet
  have hmem : ∀ ν, x ν ∈ sublevelSet (f j) (f j x0) := fun ν ↦
    mem_sublevelSet_iff.2 (alg4_obj_le_init hseq ν j)
  obtain ⟨xStar, _, φ, hφ_mono, hx_tend⟩ := hcomp.tendsto_subseq hmem
  exact ⟨xStar, MapClusterPt.of_comp hφ_mono.tendsto_atTop hx_tend.mapClusterPt⟩

/-- **Theorem 4.4**: Under `StandingAssumption f x0`, if $\rho = 0$ in Algorithm 4 with
$\varepsilon_\nu, \delta_\nu \to 0^+$, then every accumulation point $x^*$ of the generated
sequence $\{x_\nu\}$ is Clarke substationary. -/
theorem alg4_clusterPt_isClarkeSubstationary {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {S : ℕ → Fin p → Finset (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hseq : IsAlg4Sequence f x0 ε δ x S) (hclust : MapClusterPt xStar atTop x) :
    IsClarkeSubstationary f xStar :=
  isClarkeSubstationary_of_mapClusterPt_isDeltaSubstationary hA.pos_objectives
    (fun i ↦ ((standingAssumption_iff.1 hA).1 i).locallyLipschitz) hε hδ
    (fun ν ↦ (hseq.2 ν).1) hclust

/-! ### Concrete Algorithm 4 Recursion Calling `dssp` -/

/-- Concrete outer iterate sequence $x_\nu$ of Algorithm 4 obtained by iterating `dssp`. -/
noncomputable def alg4Seq (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ tBar r t0 : ℕ → ℝ) (τ : ℕ → ℕ) (β c η : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | ν + 1 =>
    (dssp f (alg4Seq f x0 ε δ tBar r t0 τ β c η ν)
      (ε ν) (δ ν) β (tBar ν) (r ν) (t0 ν) (τ ν) c η).1

/-- Working-set sequence $\mathcal{S}^{k_\nu}_{\varepsilon_\nu}(x_{\nu+1})$ returned by each
`dssp` call inside Algorithm 4. -/
noncomputable def alg4Sets (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ tBar r t0 : ℕ → ℝ) (τ : ℕ → ℕ) (β c η : ℝ) (ν : ℕ) :
    Fin p → Finset (EuclideanSpace ℝ (Fin n)) :=
  (dssp f (alg4Seq f x0 ε δ tBar r t0 τ β c η ν)
    (ε ν) (δ ν) β (tBar ν) (r ν) (t0 ν) (τ ν) c η).2

/-- Initial iterate of `alg4Seq`. -/
@[simp] theorem alg4Seq_zero (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ tBar r t0 : ℕ → ℝ) (τ : ℕ → ℕ) (β c η : ℝ) :
    alg4Seq f x0 ε δ tBar r t0 τ β c η 0 = x0 := by rfl

/-- Outer recurrence of `alg4Seq`. -/
theorem alg4Seq_succ (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (ε δ tBar r t0 : ℕ → ℝ) (τ : ℕ → ℕ) (β c η : ℝ) (ν : ℕ) :
    alg4Seq f x0 ε δ tBar r t0 τ β c η (ν + 1) =
      (dssp f (alg4Seq f x0 ε δ tBar r t0 τ β c η ν)
        (ε ν) (δ ν) β (tBar ν) (r ν) (t0 ν) (τ ν) c η).1 := by rfl

/-- The concrete `(alg4Seq, alg4Sets)` iteration satisfies `IsAlg4Sequence` under
`StandingAssumption f x0` and valid parameter schedules. -/
theorem isAlg4Sequence_alg4Seq {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ tBar r t0 : ℕ → ℝ} {τ : ℕ → ℕ} {β c η : ℝ}
    (hδ : ∀ ν, 0 < δ ν) (hβ : 0 < β) (htBar0 : ∀ ν, 0 < tBar ν) (htBarε : ∀ ν, tBar ν < ε ν)
    (hr0 : ∀ ν, 0 < r ν) (hr1 : ∀ ν, r ν ≤ 1) (htau : ∀ ν, tBar ν ≤ (r ν) ^ (τ ν) * t0 ν)
    (hβc : β < c) (hc1 : c < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsAlg4Sequence f x0 ε δ
      (alg4Seq f x0 ε δ tBar r t0 τ β c η) (alg4Sets f x0 ε δ tBar r t0 τ β c η) := by
  have hstep_all : ∀ ν : ℕ,
      StandingAssumption f (alg4Seq f x0 ε δ tBar r t0 τ β c η ν) ∧
        IsDeltaSubstationary f (ε ν) (δ ν)
          (alg4Seq f x0 ε δ tBar r t0 τ β c η (ν + 1))
          (alg4Sets f x0 ε δ tBar r t0 τ β c η ν) ∧
        ∀ i, f i (alg4Seq f x0 ε δ tBar r t0 τ β c η (ν + 1)) ≤
          f i (alg4Seq f x0 ε δ tBar r t0 τ β c η ν) := by
    intro ν
    induction ν with
    | zero =>
      have hspec := dssp_spec hA (hδ 0) hβ (htBar0 0) (htBarε 0) (hr0 0) (hr1 0) (htau 0)
        hβc hc1 hη
      exact ⟨hA, hspec.1, hspec.2⟩
    | succ ν ih =>
      have hA_next : StandingAssumption f (alg4Seq f x0 ε δ tBar r t0 τ β c η (ν + 1)) :=
        ih.1.of_le ih.2.2
      have hspec := dssp_spec hA_next (hδ (ν + 1)) hβ (htBar0 (ν + 1)) (htBarε (ν + 1))
        (hr0 (ν + 1)) (hr1 (ν + 1)) (htau (ν + 1)) hβc hc1 hη
      exact ⟨hA_next, hspec.1, hspec.2⟩
  exact ⟨rfl, fun ν ↦ (hstep_all ν).2⟩

/-- Concrete Theorem 4.4 (existence): `alg4Seq` admits at least one accumulation point. -/
theorem alg4Seq_exists_clusterPt {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ tBar r t0 : ℕ → ℝ} {τ : ℕ → ℕ} {β c η : ℝ}
    (hδ : ∀ ν, 0 < δ ν) (hβ : 0 < β) (htBar0 : ∀ ν, 0 < tBar ν) (htBarε : ∀ ν, tBar ν < ε ν)
    (hr0 : ∀ ν, 0 < r ν) (hr1 : ∀ ν, r ν ≤ 1) (htau : ∀ ν, tBar ν ≤ (r ν) ^ (τ ν) * t0 ν)
    (hβc : β < c) (hc1 : c < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (alg4Seq f x0 ε δ tBar r t0 τ β c η) :=
  alg4_exists_clusterPt hA
    (isAlg4Sequence_alg4Seq hA hδ hβ htBar0 htBarε hr0 hr1 htau hβc hc1 hη)

/-- Concrete Theorem 4.4 (stationarity): every accumulation point of `alg4Seq` is Clarke
substationary. -/
theorem alg4Seq_clusterPt_isClarkeSubstationary {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0)
    {ε δ tBar r t0 : ℕ → ℝ} {τ : ℕ → ℕ} {β c η : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hδ : ∀ ν, 0 < δ ν) (hβ : 0 < β) (htBar0 : ∀ ν, 0 < tBar ν) (htBarε : ∀ ν, tBar ν < ε ν)
    (hr0 : ∀ ν, 0 < r ν) (hr1 : ∀ ν, r ν ≤ 1) (htau : ∀ ν, tBar ν ≤ (r ν) ^ (τ ν) * t0 ν)
    (hβc : β < c) (hc1 : c < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hδ_tend : Tendsto δ atTop (𝓝 0))
    (hclust : MapClusterPt xStar atTop (alg4Seq f x0 ε δ tBar r t0 τ β c η)) :
    IsClarkeSubstationary f xStar :=
  alg4_clusterPt_isClarkeSubstationary hA hε_tend hδ_tend
    (isAlg4Sequence_alg4Seq hA hδ hβ htBar0 htBarε hr0 hr1 htau hβc hc1 hη) hclust

end Papers.arxiv_2406_14905
