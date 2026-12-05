module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Bagdasaryan, Antonios Kalampakas,
   Mansoor Saburov, "The Price of Cognition and Replicator Equations in Parallel Neural
   Networks", arXiv:2406.06726 (v1), https://arxiv.org/abs/2406.06726. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06726.Defs
public import Papers.arxiv_2406_06726.LyapunovStability
public import Papers.arxiv_2406_06726.PriceOfCognition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Dynamical Theorem and Concrete Network Instantiation

Complete proof of Theorem A (`DynamicsofWOF`) of Bagdasaryan, Kalampakas, and Saburov,
*The Price of Cognition and Replicator Equations in Parallel Neural Networks*
(`arXiv:2406.06726v1`), together with an explicit non-vacuity instantiation on a non-uniform
two-link quadratic neural network.

## Main declarations

- `fixedPoints_replicatorStep`: Theorem A$(i)$, characterizing the fixed-point set
  $\mathbf{Fix}(\mathcal{R}) = \bigcup_{\emptyset \neq \alpha \subseteq \mathbf{I}_m}
  \{\mathbf{p}_\alpha\}$.
- `nashEquilibria_replicatorStep`, `unique_isReplicatorNashEquilibrium`: Theorem A$(ii)$,
  proving that the neurotransmitters-synapses optimum $\mathbf{p}$ is the unique Nash
  equilibrium of $\mathcal{R}$.
- `not_isStableFixedPoint_faceDistribution`, `isStableFixedPoint_target`,
  `isAttractingFixedPoint_target`, `isAsymptoticallyStableFixedPoint_target`,
  `unique_isStableFixedPoint`: Theorem A$(iii)$, proving that every boundary face fixed point
  $\mathbf{p}_\alpha$ ($\alpha \neq \mathbf{I}_m$) is unstable while $\mathbf{p}$ is
  asymptotically stable and is the unique stable fixed point in $\mathbb{S}^{m-1}$.
- `interior_orbit_tendsto_target`: Theorem A$(iv)$, convergence of every interior orbit to
  $\mathbf{p}$.
- `theorem_A_dynamics_of_wof`: unified statement of Theorem A combining parts $(i)$–$(iv)$.
- `concrete_quadratic_neural_network_witness`: explicit verification that all hypotheses of
  Theorem A, Proposition 3, Proposition 5, and Proposition 6 are jointly satisfied on a
  non-uniform two-link network with $\ell(z) = z^2 + z$ and $\mathbf{p} = (1/3, 2/3)$.

## Source correspondence

- Section 3, Theorem A (`DynamicsofWOF`, lines 357–365) and Subsection 3.3 (lines 533–605):
  `fixedPoints_replicatorStep`, `nashEquilibria_replicatorStep`,
  `not_isStableFixedPoint_faceDistribution`, `isStableFixedPoint_target`,
  `isAttractingFixedPoint_target`, `isAsymptoticallyStableFixedPoint_target`,
  `unique_isStableFixedPoint`, `interior_orbit_tendsto_target`, `theorem_A_dynamics_of_wof`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06726

open scoped BigOperators
open Filter Topology

private lemma exists_notMem_of_ne_univ {m : ℕ} {α : Finset (Fin m)} (hα : α ≠ Finset.univ) :
    ∃ k : Fin m, k ∉ α := by
  by_contra hall
  push Not at hall
  apply hα
  ext k
  simp [hall k]

/-! ### Theorem A(i): Fixed-Point Set of the Replicator Operator -/

/-- Theorem A$(i)$: for $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$, the fixed points of
$\mathcal{R}$ on $\mathbb{S}^{m-1}$ are precisely the face equilibrium distributions
$\mathbf{p}_\alpha$ for nonempty $\alpha \subseteq \mathbf{I}_m$. -/
theorem fixedPoints_replicatorStep {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) :
    {x ∈ simplexSet m | replicatorStep ℓ p ε x = x} =
      faceDistribution p '' {α : Finset (Fin m) | α.Nonempty} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hx, hfix⟩ ↦ ?_, ?_⟩
  · obtain ⟨α, hα, h_eq⟩ :=
      (replicatorStep_eq_iff_exists_faceDistribution hp hℓ hε_neg hx).mp hfix
    exact ⟨α, hα, h_eq.symm⟩
  · rintro ⟨α, hα, rfl⟩
    have hx := faceDistribution_mem_simplexSet hp hα
    exact ⟨hx, (replicatorStep_eq_iff_exists_faceDistribution hp hℓ hε_neg hx).mpr
      ⟨α, hα, rfl⟩⟩

/-! ### Theorem A(ii): Uniqueness of the Nash Equilibrium -/

private noncomputable def vertexDist {m : ℕ} (k : Fin m) : Fin m → ℝ := by
  classical
  exact fun i ↦ if i = k then 1 else 0

private lemma vertexDist_mem_simplexSet {m : ℕ} (k : Fin m) :
    vertexDist k ∈ simplexSet m := by
  classical
  rw [mem_simplexSet_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hik : i = k <;> simp [vertexDist, hik]
  · simp [vertexDist]

private lemma sum_vertexDist_mul {m : ℕ} (k : Fin m) (f : Fin m → ℝ) :
    ∑ i, vertexDist k i * f i = f k := by
  classical
  simp [vertexDist]

/-- Theorem A$(ii)$: for $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$, the unique
neurotransmitters-synapses optimum $\mathbf{p}$ is the unique Nash equilibrium of $\mathcal{R}$. -/
theorem nashEquilibria_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) :
    IsReplicatorNashEquilibrium ℓ p ε x ↔ x = p := by
  obtain ⟨_, hmono, _, hzero⟩ := isSynapticDamageFnOn_iff.mp hℓ
  rw [isReplicatorNashEquilibrium_iff]
  refine ⟨fun ⟨hx, hne⟩ ↦ ?_, ?_⟩
  · set α : Finset (Fin m) := supportFinset x
    have hα : α.Nonempty := supportFinset_nonempty_of_mem_simplexSet hx
    have hsupp_univ : α = Finset.univ := by
      by_contra hne_univ
      obtain ⟨k, hkα⟩ := exists_notMem_of_ne_univ hne_univ
      have hxk0 : x k = 0 := by
        simpa [α, mem_supportFinset_iff] using hkα
      have htest := hne (vertexDist k) (vertexDist_mem_simplexSet k)
      rw [sum_vertexDist_mul, hxk0, zero_div, hzero, mul_zero] at htest
      have hsum_pos : 0 < ∑ i, x i * ℓ (x i / p i) := by
        have hrew : ∑ i, x i * ℓ (x i / p i) = ∑ i ∈ α, x i * ℓ (x i / p i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ α) fun i _ hiα ↦ ?_
          have hxi0 : x i = 0 := by
            simpa [α, mem_supportFinset_iff] using hiα
          simp [hxi0]
        rw [hrew]
        refine Finset.sum_pos (fun i hi ↦ ?_) hα
        have hxi_pos : 0 < x i := by
          rw [pos_iff_mem_supportFinset_of_mem_simplexSet hx]
          exact hi
        have hpi_pos : 0 < p i := (mem_simplexInterior_iff.mp hp).1 i
        have hdiv_pos : 0 < x i / p i := div_pos hxi_pos hpi_pos
        have hℓ_pos : 0 < ℓ (x i / p i) := by
          rw [← hzero]
          exact hmono (Set.left_mem_Icc.mpr (maxInvWeight_pos hp).le)
            (div_weight_mem_Icc hp hx i) hdiv_pos
        exact mul_pos hxi_pos hℓ_pos
      have hrhs_neg : ∑ i, x i * (ε * ℓ (x i / p i)) < 0 := by
        have hfac : ∑ i, x i * (ε * ℓ (x i / p i)) = ε * ∑ i, x i * ℓ (x i / p i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac]
        exact mul_neg_of_neg_of_pos hε_neg hsum_pos
      linarith
    have hx_int : x ∈ simplexInterior m :=
      (mem_simplexInterior_iff_supportFinset_eq_univ hx).mpr hsupp_univ
    set S : ℝ := ∑ i, x i * ℓ (x i / p i)
    have hS_le : ∀ k : Fin m, S ≤ ℓ (x k / p k) := by
      intro k
      have htest := hne (vertexDist k) (vertexDist_mem_simplexSet k)
      rw [sum_vertexDist_mul] at htest
      have hfac : ∑ i, x i * (ε * ℓ (x i / p i)) = ε * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac] at htest
      nlinarith
    have hdiff_zero : ∑ k, x k * (ℓ (x k / p k) - S) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (mem_simplexSet_iff.mp hx).2, one_mul,
        sub_self]
    have hdamage_eq : ∀ k : Fin m, ℓ (x k / p k) = S := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        mul_nonneg ((mem_simplexSet_iff.mp hx).1 k) (sub_nonneg.mpr (hS_le k)))).mp hdiff_zero
      intro k
      have hk := hall k (Finset.mem_univ k)
      have hxk_ne : x k ≠ 0 := ((mem_simplexInterior_iff.mp hx_int).1 k).ne'
      have hsub : ℓ (x k / p k) - S = 0 := (mul_eq_zero.mp hk).resolve_left hxk_ne
      linarith
    have hratio_eq : ∀ j k : Fin m, x j / p j = x k / p k := by
      intro j k
      exact hmono.injOn (div_weight_mem_Icc hp hx j) (div_weight_mem_Icc hp hx k)
        ((hdamage_eq j).trans (hdamage_eq k).symm)
    obtain ⟨k₀⟩ := (inferInstance : Nonempty (Fin m))
    set c : ℝ := x k₀ / p k₀
    have hx_coord : ∀ j, x j = c * p j := by
      intro j
      have hpj : p j ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 j).ne'
      exact (div_eq_iff hpj).mp (hratio_eq j k₀)
    have hc1 : c = 1 := by
      have hsum_x : ∑ j, x j = 1 := (mem_simplexSet_iff.mp hx).2
      have hsum_p : ∑ j, p j = 1 := (mem_simplexInterior_iff.mp hp).2
      simp_rw [hx_coord] at hsum_x
      rw [← Finset.mul_sum, hsum_p, mul_one] at hsum_x
      exact hsum_x
    ext j
    rw [hx_coord j, hc1, one_mul]
  · intro hxp
    rw [hxp]
    refine ⟨simplexInterior_subset_simplexSet m hp, fun y hy ↦ ?_⟩
    have hterm : ∀ z ∈ simplexSet m, ∑ i, z i * (ε * ℓ (p i / p i)) = ε * ℓ 1 := by
      intro z hz
      have h1 : ∀ i, z i * (ε * ℓ (p i / p i)) = z i * (ε * ℓ 1) := by
        intro i
        have hpi : p i ≠ 0 := ((mem_simplexInterior_iff.mp hp).1 i).ne'
        rw [div_self hpi]
      simp_rw [h1]
      rw [← Finset.sum_mul, (mem_simplexSet_iff.mp hz).2, one_mul]
    rw [hterm y hy, hterm p (simplexInterior_subset_simplexSet m hp)]

/-- Unique existence of the Nash equilibrium of $\mathcal{R}$ (Theorem A$(ii)$). -/
theorem unique_isReplicatorNashEquilibrium {m : ℕ} [NeZero m] (p : Fin m → ℝ) {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) :
    ∃! x, IsReplicatorNashEquilibrium ℓ p ε x :=
  ⟨p, (nashEquilibria_replicatorStep hp hℓ hε_neg).mpr rfl,
    fun _ hx ↦ (nashEquilibria_replicatorStep hp hℓ hε_neg).mp hx⟩

/-! ### Theorem A(iii): Instability of Boundary Faces and Asymptotic Stability of $\mathbf{p}$ -/

/-- Boundary face fixed points $\mathbf{p}_\alpha$ ($\alpha \neq \mathbf{I}_m$) are unstable
for $\mathcal{R}$ (Theorem A$(iii)$, first half). -/
theorem not_isStableFixedPoint_faceDistribution {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    {α : Finset (Fin m)} (hα : α.Nonempty) (hα_ne : α ≠ Finset.univ) :
    ¬ IsStableFixedPoint (replicatorStep ℓ p ε) (faceDistribution p α) := by
  intro hstab
  rw [isStableFixedPoint_iff] at hstab
  obtain ⟨_, _, hU⟩ := hstab
  obtain ⟨j₀, hj₀α⟩ := exists_notMem_of_ne_univ hα_ne
  have hface_j₀ : faceDistribution p α j₀ = 0 := faceDistribution_apply_of_notMem p hj₀α
  have hpj₀ : 0 < p j₀ := (mem_simplexInterior_iff.mp hp).1 j₀
  set U : Set (Fin m → ℝ) := {z | z j₀ < p j₀ / 2}
  have hU_nhds : U ∈ nhds (faceDistribution p α) := by
    refine IsOpen.mem_nhds (isOpen_lt (continuous_apply j₀) continuous_const) ?_
    rw [Set.mem_ofPred_eq, hface_j₀]
    linarith
  obtain ⟨V, hV_nhds, hV_orbit⟩ := hU U hU_nhds
  set seg : ℝ → Fin m → ℝ := fun t ↦ (1 - t) • faceDistribution p α + t • p
  have hseg_cont : Continuous seg := by
    unfold seg
    fun_prop
  have hseg_zero : seg 0 = faceDistribution p α := by
    simp [seg]
  have hpre : seg ⁻¹' V ∈ nhds (0 : ℝ) := by
    rw [← hseg_zero] at hV_nhds
    exact hseg_cont.continuousAt.preimage_mem_nhds hV_nhds
  rw [Metric.nhds_basis_ball.mem_iff] at hpre
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hpre
  set t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hxt_V : seg t ∈ V := hδ_sub ht_ball
  have hxt_int : seg t ∈ simplexInterior m := by
    rw [mem_simplexInterior_iff]
    have hface_mem := faceDistribution_mem_simplexSet hp hα
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (1 - t) * faceDistribution p α i :=
        mul_nonneg (by linarith) ((mem_simplexSet_iff.mp hface_mem).1 i)
      have h2 : 0 < t * p i := mul_pos ht_pos ((mem_simplexInterior_iff.mp hp).1 i)
      linarith
    · simp only [seg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (mem_simplexSet_iff.mp hface_mem).2, (mem_simplexInterior_iff.mp hp).2]
      ring
  have horb_tendsto : Tendsto (replicatorOrbit ℓ p ε (seg t)) atTop (nhds p) :=
    replicatorOrbit_tendsto_simplexInterior hp hℓ hε_neg hε_mu hxt_int
  have hj₀_tendsto : Tendsto (fun n ↦ replicatorOrbit ℓ p ε (seg t) n j₀) atTop (nhds (p j₀)) :=
    (continuous_apply j₀).continuousAt.tendsto.comp horb_tendsto
  have hev : ∀ᶠ n in atTop, p j₀ / 2 < replicatorOrbit ℓ p ε (seg t) n j₀ :=
    hj₀_tendsto.eventually (Ioi_mem_nhds (half_lt_self hpj₀))
  obtain ⟨n, hn⟩ := hev.exists
  have hn_mem := hV_orbit (seg t) ⟨hxt_V, simplexInterior_subset_simplexSet m hxt_int⟩ n
  have hnU : replicatorOrbit ℓ p ε (seg t) n j₀ < p j₀ / 2 := by
    rw [replicatorOrbit_def]
    exact hn_mem.1
  linarith

private lemma maxRatio_replicatorStep_le {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexSet m) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i) ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i := by
  obtain ⟨_, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (fun i ↦ x i / p i) Finset.univ_nonempty
  have ht_sup : x t / p t = Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i :=
    le_antisymm (Finset.le_sup' (fun i ↦ x i / p i) (Finset.mem_univ t))
      (Finset.sup'_le Finset.univ_nonempty (fun i ↦ x i / p i) fun i _ ↦ ht i (Finset.mem_univ i))
  have ht_sup' : replicatorStep ℓ p ε x t / p t =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i :=
    (maxRatio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu hx t).mpr ht_sup
  rw [← ht_sup', ← ht_sup, replicatorStep_apply]
  have hsum_nonneg : 0 ≤ ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i) := by
    have hrew : ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i) =
        ∑ i, x i * (ℓ (x t / p t) - ℓ (x i / p i)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (mem_simplexSet_iff.mp hx).2, one_mul]
    rw [hrew]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ((mem_simplexSet_iff.mp hx).1 i) ?_
    exact sub_nonneg.mpr (hmono.monotoneOn (div_weight_mem_Icc hp hx i)
      (div_weight_mem_Icc hp hx t) (ht i (Finset.mem_univ i)))
  have hfac : 1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i)) ≤ 1 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hε_neg.le hsum_nonneg]
  have hdiv_eq : x t * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) / p t =
      (x t / p t) * (1 + ε * (ℓ (x t / p t) - ∑ i, x i * ℓ (x i / p i))) := by ring
  rw [hdiv_eq]
  exact mul_le_of_le_one_right (div_weight_mem_Icc hp hx t).1 hfac

private lemma minRatio_le_replicatorStep {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexSet m) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i) ≤
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i := by
  obtain ⟨_, hmono, _, _⟩ := isSynapticDamageFnOn_iff.mp hℓ
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i ↦ x i / p i) Finset.univ_nonempty
  have hk_inf : x k / p k = Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i :=
    le_antisymm
      (Finset.le_inf' Finset.univ_nonempty (fun i ↦ x i / p i) fun i _ ↦ hk i (Finset.mem_univ i))
      (Finset.inf'_le (fun i ↦ x i / p i) (Finset.mem_univ k))
  have hk_inf' : replicatorStep ℓ p ε x k / p k =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ replicatorStep ℓ p ε x i / p i :=
    (minRatio_eq_iff_replicatorStep hp hℓ hε_neg hε_mu hx k).mpr hk_inf
  rw [← hk_inf', ← hk_inf, replicatorStep_apply]
  have hsum_nonpos : ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i) ≤ 0 := by
    have hrew : ∑ i, x i * ℓ (x i / p i) - ℓ (x k / p k) =
        ∑ i, x i * (ℓ (x i / p i) - ℓ (x k / p k)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (mem_simplexSet_iff.mp hx).2, one_mul]
    have hnonneg : 0 ≤ ∑ i, x i * (ℓ (x i / p i) - ℓ (x k / p k)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ((mem_simplexSet_iff.mp hx).1 i)
        (sub_nonneg.mpr (hmono.monotoneOn (div_weight_mem_Icc hp hx k)
          (div_weight_mem_Icc hp hx i) (hk i (Finset.mem_univ i))))
    linarith
  have hfac : 1 ≤ 1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i)) := by
    linarith [mul_nonneg_of_nonpos_of_nonpos hε_neg.le hsum_nonpos]
  have hdiv_eq : x k * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) / p k =
      (x k / p k) * (1 + ε * (ℓ (x k / p k) - ∑ i, x i * ℓ (x i / p i))) := by ring
  rw [hdiv_eq]
  exact le_mul_of_one_le_right (div_weight_mem_Icc hp hx k).1 hfac

private lemma ratio_spread_replicatorOrbit_le {m : ℕ} [NeZero m] {p x : Fin m → ℝ} {ℓ : ℝ → ℝ}
    {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε)
    (hx : x ∈ simplexSet m) (n : ℕ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) -
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) -
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicatorOrbit_succ]
    have hnS := replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hx n
    have hmax := maxRatio_replicatorStep_le hp hℓ hε_neg hε_mu hnS
    have hmin := minRatio_le_replicatorStep hp hℓ hε_neg hε_mu hnS
    linarith

private lemma continuous_l1Dist_right {m : ℕ} (p : Fin m → ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ l1Dist x p) := by
  have heq : (fun x : Fin m → ℝ ↦ l1Dist x p) = fun x ↦ ∑ k, |x k - p k| := by
    ext x
    exact l1Dist_def x p
  rw [heq]
  fun_prop

private lemma norm_sub_le_l1Dist {m : ℕ} (x y : Fin m → ℝ) : ‖x - y‖ ≤ l1Dist x y := by
  rw [l1Dist_def, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k - y k))]
  intro k
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ k)

/-- Stability of the neurotransmitters-synapses optimum $\mathbf{p}$ under $\mathcal{R}$
(Theorem A$(iii)$, second half). -/
theorem isStableFixedPoint_target {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    IsStableFixedPoint (replicatorStep ℓ p ε) p := by
  have hpS := simplexInterior_subset_simplexSet m hp
  have hpfix : replicatorStep ℓ p ε p = p :=
    (replicatorStep_eq_iff_exists_faceDistribution hp hℓ hε_neg hpS).mpr
      ⟨Finset.univ, Finset.univ_nonempty, (faceDistribution_univ hpS).symm⟩
  rw [isStableFixedPoint_iff]
  simp_rw [← replicatorOrbit_def]
  refine ⟨hpS, hpfix, fun U hU ↦ ?_⟩
  rw [Metric.nhds_basis_ball.mem_iff] at hU
  obtain ⟨R, hR_pos, hR_sub⟩ := hU
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmin_pos : 0 < minWeight p := minWeight_pos hp
  set r : ℝ := (minWeight p * R) / (m : ℝ)
  have hr_pos : 0 < r := div_pos (mul_pos hmin_pos hR_pos) hm_pos
  refine ⟨{x | l1Dist x p < r}, ?_, ?_⟩
  · refine IsOpen.mem_nhds (isOpen_lt (continuous_l1Dist_right p) continuous_const) ?_
    rw [Set.mem_ofPred_eq, l1Dist_def]
    simpa using hr_pos
  · intro x ⟨hxV, hxS⟩ n
    rw [Set.mem_ofPred_eq] at hxV
    have horb_mem := replicatorOrbit_mem_simplexSet hp hℓ hε_neg hε_mu hxS n
    refine ⟨hR_sub ?_, horb_mem⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hlow := (l1Dist_sandwich hxS hp).1
    have hhigh := (l1Dist_sandwich horb_mem hp).2
    have hspread := ratio_spread_replicatorOrbit_le hp hℓ hε_neg hε_mu hxS n
    have hnorm := norm_sub_le_l1Dist (replicatorOrbit ℓ p ε x n) p
    have h1 : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) -
        (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i) < R / (m : ℝ) := by
      have hmul : minWeight p *
          ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i / p i) -
            (Finset.univ.inf' Finset.univ_nonempty fun i ↦ x i / p i)) <
          minWeight p * (R / (m : ℝ)) := by
        have hr_eq : r = minWeight p * (R / (m : ℝ)) := by
          dsimp [r]
          ring
        linarith
      exact lt_of_mul_lt_mul_left hmul hmin_pos.le
    have h2 : (m : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) -
          (Finset.univ.inf' Finset.univ_nonempty fun i ↦
            replicatorOrbit ℓ p ε x n i / p i)) < R := by
      have hmul : (m : ℝ) *
          ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ replicatorOrbit ℓ p ε x n i / p i) -
            (Finset.univ.inf' Finset.univ_nonempty fun i ↦
              replicatorOrbit ℓ p ε x n i / p i)) < (m : ℝ) * (R / (m : ℝ)) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hspread h1) hm_pos
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at hmul
    linarith

/-- The neurotransmitters-synapses optimum $\mathbf{p}$ is an attracting fixed point of
$\mathcal{R}$ on $\mathbb{S}^{m-1}$. -/
theorem isAttractingFixedPoint_target {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    IsAttractingFixedPoint (replicatorStep ℓ p ε) p := by
  have hpS := simplexInterior_subset_simplexSet m hp
  have hpfix : replicatorStep ℓ p ε p = p :=
    (replicatorStep_eq_iff_exists_faceDistribution hp hℓ hε_neg hpS).mpr
      ⟨Finset.univ, Finset.univ_nonempty, (faceDistribution_univ hpS).symm⟩
  rw [isAttractingFixedPoint_iff]
  simp_rw [← replicatorOrbit_def]
  refine ⟨hpS, hpfix, {x : Fin m → ℝ | ∀ i, 0 < x i}, ?_, ?_⟩
  · have hopen : IsOpen {x : Fin m → ℝ | ∀ i, 0 < x i} := by
      have heq : {x : Fin m → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin m, {x : Fin m → ℝ | 0 < x i} := by
        ext x
        simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
    exact hopen.mem_nhds ((mem_simplexInterior_iff.mp hp).1)
  · intro x ⟨hx_pos, hxS⟩
    have hx_int : x ∈ simplexInterior m :=
      mem_simplexInterior_iff.mpr ⟨hx_pos, (mem_simplexSet_iff.mp hxS).2⟩
    exact replicatorOrbit_tendsto_simplexInterior hp hℓ hε_neg hε_mu hx_int

/-- The neurotransmitters-synapses optimum $\mathbf{p}$ is asymptotically stable under
$\mathcal{R}$. -/
theorem isAsymptoticallyStableFixedPoint_target {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {ℓ : ℝ → ℝ} {ε : ℝ} (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    IsAsymptoticallyStableFixedPoint (replicatorStep ℓ p ε) p := by
  rw [isAsymptoticallyStableFixedPoint_iff]
  exact ⟨isStableFixedPoint_target hp hℓ hε_neg hε_mu,
    isAttractingFixedPoint_target hp hℓ hε_neg hε_mu⟩

/-- Theorem A$(iii)$: for $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$, $\mathbf{p}$ is the
unique stable fixed point of $\mathcal{R}$ on $\mathbb{S}^{m-1}$. -/
theorem unique_isStableFixedPoint {m : ℕ} [NeZero m] {p y : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    IsStableFixedPoint (replicatorStep ℓ p ε) y ↔ y = p := by
  refine ⟨fun hstab ↦ ?_, ?_⟩
  · obtain ⟨hyS, hyfix, _⟩ := isStableFixedPoint_iff.mp hstab
    obtain ⟨α, hα, rfl⟩ :=
      (replicatorStep_eq_iff_exists_faceDistribution hp hℓ hε_neg hyS).mp hyfix
    by_cases hα_univ : α = Finset.univ
    · rw [hα_univ, faceDistribution_univ (simplexInterior_subset_simplexSet m hp)]
    · exact False.elim
        (not_isStableFixedPoint_faceDistribution hp hℓ hε_neg hε_mu hα hα_univ hstab)
  · rintro rfl
    exact isStableFixedPoint_target hp hℓ hε_neg hε_mu

/-! ### Theorem A(iv) and Unified Theorem A (`DynamicsofWOF`) -/

/-- Theorem A$(iv)$: for $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$, every interior orbit
converges to the unique neurotransmitters-synapses optimum $\mathbf{p}$. -/
theorem interior_orbit_tendsto_target {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    ∀ x ∈ simplexInterior m, Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds p) :=
  fun _ hx ↦ replicatorOrbit_tendsto_simplexInterior hp hℓ hε_neg hε_mu hx

/-- Unified Theorem A (`DynamicsofWOF`): for $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$:
$(i)$ $\mathbf{Fix}(\mathcal{R}) = \bigcup_{\emptyset \neq \alpha \subseteq \mathbf{I}_m}
\{\mathbf{p}_\alpha\}$;
$(ii)$ $\mathbf{p}$ is the unique Nash equilibrium;
$(iii)$ $\mathbf{p}$ is the unique stable (and asymptotically stable) fixed point;
$(iv)$ every interior orbit converges to $\mathbf{p}$. -/
theorem theorem_A_dynamics_of_wof {m : ℕ} [NeZero m] {p : Fin m → ℝ} {ℓ : ℝ → ℝ} {ε : ℝ}
    (hp : p ∈ simplexInterior m)
    (hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ)
    (hε_neg : ε < 0) (hε_mu : -(maxMarginalDamage ℓ p)⁻¹ < ε) :
    ({x ∈ simplexSet m | replicatorStep ℓ p ε x = x} =
        faceDistribution p '' {α : Finset (Fin m) | α.Nonempty}) ∧
      (∀ x, IsReplicatorNashEquilibrium ℓ p ε x ↔ x = p) ∧
      (IsAsymptoticallyStableFixedPoint (replicatorStep ℓ p ε) p ∧
        ∀ y, IsStableFixedPoint (replicatorStep ℓ p ε) y ↔ y = p) ∧
      (∀ x ∈ simplexInterior m, Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds p)) :=
  ⟨fixedPoints_replicatorStep hp hℓ hε_neg,
    fun _ ↦ nashEquilibria_replicatorStep hp hℓ hε_neg,
    ⟨isAsymptoticallyStableFixedPoint_target hp hℓ hε_neg hε_mu,
      fun _ ↦ unique_isStableFixedPoint hp hℓ hε_neg hε_mu⟩,
    interior_orbit_tendsto_target hp hℓ hε_neg hε_mu⟩

/-! ### Concrete Intended-Domain Non-Vacuity Instantiation -/

private noncomputable def quadTarget : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private def quadDamage : ℝ → ℝ := fun z ↦ z ^ 2 + z

private lemma quadTarget_mem_simplexInterior : quadTarget ∈ simplexInterior 2 := by
  rw [mem_simplexInterior_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [quadTarget]
  · simp [Fin.sum_univ_two, quadTarget]
    norm_num

private lemma minWeight_quadTarget : minWeight quadTarget = 1 / 3 := by
  apply le_antisymm
  · have hle := minWeight_le quadTarget 0
    simpa [quadTarget] using hle
  · rw [minWeight_def, Finset.le_inf'_iff]
    intro i _
    fin_cases i
    · simp [quadTarget]
    · simp [quadTarget]; norm_num

private lemma maxInvWeight_quadTarget : maxInvWeight quadTarget = 3 := by
  rw [maxInvWeight_def, minWeight_quadTarget]
  norm_num

private lemma quadDamage_isSynapticDamageFnOn :
    IsSynapticDamageFnOn (Set.Ici 0) quadDamage := by
  rw [isSynapticDamageFnOn_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [quadDamage]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    have hid : a * (x ^ 2 + x) + b * (y ^ 2 + y) -
        ((a * x + b * y) ^ 2 + (a * x + b * y)) =
        a * b * (x - y) ^ 2 + (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hid
    linarith
  · intro x hx y hy hxy
    dsimp [quadDamage]
    rw [Set.mem_Ici] at hx hy
    nlinarith
  · have hcont : ContDiff ℝ 1 quadDamage := by
      unfold quadDamage
      exact (contDiff_id.pow 2).add contDiff_id
    exact hcont.contDiffOn
  · simp [quadDamage]

private lemma derivProductDamage_quadDamage (z : ℝ) :
    derivProductDamage quadDamage z = 3 * z ^ 2 + 2 * z := by
  rw [derivProductDamage_def]
  have heq : (fun t : ℝ ↦ t * quadDamage t) = fun t : ℝ ↦ t ^ 3 + t ^ 2 := by
    ext t
    dsimp [quadDamage]
    ring
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t ^ 2) (3 * z ^ 2 + 2 * z) z := by
    convert ((hasDerivAt_pow 3 z).add (hasDerivAt_pow 2 z)) using 1
    ring
  exact hd.deriv

private lemma maxMarginalDamage_quadDamage :
    maxMarginalDamage quadDamage quadTarget = 33 := by
  rw [maxMarginalDamage_def, maxInvWeight_quadTarget]
  apply le_antisymm
  · refine csSup_le ⟨derivProductDamage quadDamage 0, Set.mem_image_of_mem _ (by norm_num)⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [derivProductDamage_quadDamage]
    rw [Set.mem_Icc] at hz
    nlinarith
  · refine le_csSup ?_ ⟨3, by norm_num, ?_⟩
    · refine ⟨33, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [derivProductDamage_quadDamage]
      rw [Set.mem_Icc] at hz
      nlinarith
    · rw [derivProductDamage_quadDamage]
      norm_num

/-- Non-vacuity instantiation on a non-uniform two-link network ($\mathbf{p} = (1/3, 2/3)$) with
strictly convex nonlinear synaptic damage $\ell(z) = z^2 + z$ and step size $\varepsilon = -1/100$:
all hypotheses of Theorem A, Proposition 3, Proposition 5, and Proposition 6 hold jointly,
$\mathbf{PoC}(\mathbf{\Phi}_2) = 1$, and every interior orbit converges to $(1/3, 2/3)$. -/
theorem concrete_quadratic_neural_network_witness :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let ℓ : ℝ → ℝ := fun z ↦ z ^ 2 + z
    let ε : ℝ := -(1 / 100)
    p ∈ simplexInterior 2 ∧
      IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight p)) ℓ ∧
      ε ∈ Set.Ioo (-(maxMarginalDamage ℓ p)⁻¹) 0 ∩ Set.Ioo (-1) 0 ∧
      priceOfCognition (scaledDamageNetwork ℓ p) = 1 ∧
      (∀ k : Fin 2,
        IsDecreasingLyapunovFnOn (replicatorStep ℓ p ε) (simplexInterior 2)
          (lyapunovRatioDiff p k)) ∧
      (∀ x ∈ simplexInterior 2, Tendsto (replicatorOrbit ℓ p ε x) atTop (nhds p)) := by
  dsimp only
  have hp : quadTarget ∈ simplexInterior 2 := quadTarget_mem_simplexInterior
  have hℓ : IsSynapticDamageFnOn (Set.Icc 0 (maxInvWeight quadTarget)) quadDamage :=
    quadDamage_isSynapticDamageFnOn.mono_Icc
  have hmu : maxMarginalDamage quadDamage quadTarget = 33 := maxMarginalDamage_quadDamage
  have hε_neg : -(1 / 100 : ℝ) < 0 := by norm_num
  have hε_mu : -(maxMarginalDamage quadDamage quadTarget)⁻¹ < -(1 / 100 : ℝ) := by
    rw [hmu]
    have hinv : (100 : ℝ)⁻¹ < (33 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 33)).mpr (by norm_num)
    linarith [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
  have hε_mem : -(1 / 100 : ℝ) ∈
      Set.Ioo (-(maxMarginalDamage quadDamage quadTarget)⁻¹) 0 ∩ Set.Ioo (-1) 0 := by
    rw [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨hε_mu, hε_neg⟩, ⟨by norm_num, hε_neg⟩⟩
  refine ⟨hp, hℓ, hε_mem,
    priceOfCognition_scaledDamageNetwork hp quadDamage_isSynapticDamageFnOn,
    fun k ↦ lyapunovRatioDiff_isDecreasingLyapunovFnOn hp hℓ hε_neg hε_mu k,
    interior_orbit_tendsto_target hp hℓ hε_neg hε_mu⟩

end Papers.arxiv_2406_06726
