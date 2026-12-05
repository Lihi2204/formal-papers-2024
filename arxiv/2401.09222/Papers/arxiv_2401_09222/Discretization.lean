module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2401_09222.Defs

/-!
# Time Discretization, Spatial Relaxation, and Mesh Complexity for LTVE

Formalizes the numerical scheme, error decomposition, spatial relaxation hierarchies, and
algorithmic complexity bounds of Tsai and Leung, *Local Trajectory Variation Exponent (LTVE) for
Visualizing Dynamical Systems* (`arXiv:2401.09222`, Sections 3.3–3.5):

- **Time-discretization error decomposition**: triangle-inequality bounds separating continuous
  trajectory discretization error $d(\Psi_i, \Psi_{i,\Delta})$ from discrete metric approximation
  error $|d(\Psi_{1,\Delta}, \Psi_{2,\Delta}) - d_\Delta(\Psi_{1,\Delta}, \Psi_{2,\Delta})|$,
  together with the global supremum bound over $\Phi \times \Phi$.
- **Spatial relaxation schemes**: unit-sphere intersection collapse
  $\mathcal{N} \cap \mathcal{B}^\Omega_\delta(\mathbf{x}) =
  \{\pm \mathbf{e}_j\} \cap \mathcal{B}^\Omega_\delta(\mathbf{x})$ (and likewise for
  $\mathcal{N}'$ when $n \ne 1$), monotonicity of box-neighborhood relaxed LTV `boxRltv` and
  `rltveOf`, and exact/upper-bound stencil cardinalities $2n$, $3^n$, and $3^n + n 3^n$.
- **Algorithm 1 & mesh storage/time complexity**: rectangular domain membership for uniform
  Cartesian mesh nodes $\mathbf{x}_{\mathbf{m}} = \mathbf{x}_0 + \delta \mathbf{m}$, per-axis
  and total mesh node counts, metric query operation counts, and sliding-plane vs. naive
  trajectory storage inequality.

## Source correspondence

- `content.tex`:
  Section 3.3 (`content.tex:184-235`, Definitions 3.3–3.5), Section 3.4 (`content.tex:236-256`,
  Algorithm 1), and Section 3.5 (`content.tex:257-266`).
-/

public section

open Set

namespace Papers.arxiv_2401_09222

/-! ### 1. Time-Discretization Error Decomposition -/

section TimeDiscretizationError

variable {Φ : Type*} {d : Φ → Φ → ℝ}

/-- Triangle-inequality bound relating continuous trajectory distance to discrete trajectory
distance (`content.tex:191`). -/
theorem dist_le_discrete_add (hd : IsTrajectoryMetric d) (Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ : Φ) :
    d Ψ₁ Ψ₂ ≤ d Ψ₁ Ψ₁Δ + d Ψ₁Δ Ψ₂Δ + d Ψ₂ Ψ₂Δ := by
  have h1 : d Ψ₁ Ψ₂ ≤ d Ψ₁ Ψ₁Δ + d Ψ₁Δ Ψ₂ := hd.triangle Ψ₁ Ψ₁Δ Ψ₂
  have h2 : d Ψ₁Δ Ψ₂ ≤ d Ψ₁Δ Ψ₂Δ + d Ψ₂Δ Ψ₂ := hd.triangle Ψ₁Δ Ψ₂Δ Ψ₂
  rw [hd.symm Ψ₂Δ Ψ₂] at h2
  linarith

/-- Reverse triangle-inequality bound comparing discrete trajectory distance against continuous
trajectory distance (`content.tex:195`). -/
theorem discrete_dist_le_add (hd : IsTrajectoryMetric d) (Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ : Φ) :
    d Ψ₁Δ Ψ₂Δ ≤ d Ψ₁ Ψ₁Δ + d Ψ₁ Ψ₂ + d Ψ₂ Ψ₂Δ := by
  have h1 : d Ψ₁Δ Ψ₂Δ ≤ d Ψ₁Δ Ψ₁ + d Ψ₁ Ψ₂Δ := hd.triangle Ψ₁Δ Ψ₁ Ψ₂Δ
  have h2 : d Ψ₁ Ψ₂Δ ≤ d Ψ₁ Ψ₂ + d Ψ₂ Ψ₂Δ := hd.triangle Ψ₁ Ψ₂ Ψ₂Δ
  rw [hd.symm Ψ₁Δ Ψ₁] at h1
  linarith

/-- Pointwise trajectory-discretization perturbation bound
$|d(\Psi_1, \Psi_2) - d(\Psi_{1,\Delta}, \Psi_{2,\Delta})| \le
d(\Psi_1, \Psi_{1,\Delta}) + d(\Psi_2, \Psi_{2,\Delta})$ (`content.tex:197`). -/
theorem abs_dist_sub_discrete_le (hd : IsTrajectoryMetric d) (Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ : Φ) :
    |d Ψ₁ Ψ₂ - d Ψ₁Δ Ψ₂Δ| ≤ d Ψ₁ Ψ₁Δ + d Ψ₂ Ψ₂Δ := by
  have h1 := dist_le_discrete_add hd Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ
  have h2 := discrete_dist_le_add hd Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two-part error decomposition separating trajectory approximation error from discrete metric
approximation error (`content.tex:198-201`). -/
theorem abs_dist_sub_approxDiscrete_le (hd : IsTrajectoryMetric d) (dΔ : Φ → Φ → ℝ)
    (Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ : Φ) :
    |d Ψ₁ Ψ₂ - dΔ Ψ₁Δ Ψ₂Δ| ≤ d Ψ₁ Ψ₁Δ + d Ψ₂ Ψ₂Δ + |d Ψ₁Δ Ψ₂Δ - dΔ Ψ₁Δ Ψ₂Δ| := by
  calc |d Ψ₁ Ψ₂ - dΔ Ψ₁Δ Ψ₂Δ|
    _ ≤ |d Ψ₁ Ψ₂ - d Ψ₁Δ Ψ₂Δ| + |d Ψ₁Δ Ψ₂Δ - dΔ Ψ₁Δ Ψ₂Δ| :=
        abs_sub_le (d Ψ₁ Ψ₂) (d Ψ₁Δ Ψ₂Δ) (dΔ Ψ₁Δ Ψ₂Δ)
    _ ≤ d Ψ₁ Ψ₁Δ + d Ψ₂ Ψ₂Δ + |d Ψ₁Δ Ψ₂Δ - dΔ Ψ₁Δ Ψ₂Δ| := by
        gcongr
        exact abs_dist_sub_discrete_le hd Ψ₁ Ψ₂ Ψ₁Δ Ψ₂Δ

/-- Global supremum error bound over all trajectory pairs in $\Phi \times \Phi$
(`content.tex:202-205`). -/
theorem iSup_dist_error_le [Nonempty Φ] (hd : IsTrajectoryMetric d) (dΔ : Φ → Φ → ℝ)
    (disc : Φ → Φ)
    (hdisc : BddAbove (Set.range fun Ψ : Φ ↦ d Ψ (disc Ψ)))
    (hmet : BddAbove (Set.range fun p : Φ × Φ ↦
      |d (disc p.1) (disc p.2) - dΔ (disc p.1) (disc p.2)|)) :
    (⨆ p : Φ × Φ, |d p.1 p.2 - dΔ (disc p.1) (disc p.2)|) ≤
      2 * (⨆ Ψ : Φ, d Ψ (disc Ψ)) +
        ⨆ p : Φ × Φ, |d (disc p.1) (disc p.2) - dΔ (disc p.1) (disc p.2)| := by
  refine ciSup_le fun p ↦ ?_
  calc |d p.1 p.2 - dΔ (disc p.1) (disc p.2)|
    _ ≤ d p.1 (disc p.1) + d p.2 (disc p.2) +
          |d (disc p.1) (disc p.2) - dΔ (disc p.1) (disc p.2)| :=
        abs_dist_sub_approxDiscrete_le hd dΔ p.1 p.2 (disc p.1) (disc p.2)
    _ ≤ (⨆ Ψ : Φ, d Ψ (disc Ψ)) + (⨆ Ψ : Φ, d Ψ (disc Ψ)) +
          ⨆ q : Φ × Φ, |d (disc q.1) (disc q.2) - dΔ (disc q.1) (disc q.2)| := by
        gcongr
        · exact le_ciSup hdisc p.1
        · exact le_ciSup hdisc p.2
        · exact le_ciSup hmet p
    _ = 2 * (⨆ Ψ : Φ, d Ψ (disc Ψ)) +
          ⨆ q : Φ × Φ, |d (disc q.1) (disc q.2) - dΔ (disc q.1) (disc q.2)| := by ring

end TimeDiscretizationError

/-! ### 2. Spatial Relaxation Stencil Hierarchy and Unit-Sphere Collapse -/

section SpatialRelaxation

/-- Coordinate evaluation helper for `EuclideanSpace.single`. -/
private theorem single_apply {n : ℕ} (i : Fin n) (a : ℝ) (j : Fin n) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 :=
  PiLp.single_apply 2 ℝ i a j

/-- Every vector in `firstOrderStencil n` lies on the unit sphere `Metric.sphere 0 1`. -/
theorem firstOrderStencil_subset_sphere (n : ℕ) :
    firstOrderStencil n ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  intro u hu
  rw [mem_firstOrderStencil_iff] at hu
  rcases hu with ⟨j, s, hs, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul]
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  rw [hsingle, mul_one, Real.norm_eq_abs]
  rcases hs with rfl | rfl <;> norm_num

/-- Every first-order stencil vector belongs to `secondOrderStencil n \ {0}`. -/
theorem firstOrderStencil_subset_secondOrderStencil_diff_zero (n : ℕ) :
    firstOrderStencil n ⊆ secondOrderStencil n \ {0} := by
  intro u hu
  rw [mem_firstOrderStencil_iff] at hu
  rcases hu with ⟨j, s, hs, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [mem_secondOrderStencil_iff]
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp only [PiLp.smul_apply, smul_eq_mul, single_apply, ↓reduceIte, mul_one]
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · simp only [PiLp.smul_apply, smul_eq_mul, single_apply, hkj, ↓reduceIte, mul_zero]
      exact Or.inr (Or.inl trivial)
  · rw [Set.mem_singleton_iff]
    intro hzero
    have hj := congrFun (congrArg WithLp.ofLp hzero) j
    simp only [PiLp.smul_apply, smul_eq_mul, single_apply, ↓reduceIte, mul_one,
      PiLp.zero_apply] at hj
    rcases hs with rfl | rfl <;> norm_num at hj

/-- Any vector in `secondOrderStencil n` with at least one non-negative coordinate belongs to
`thirdOrderStencil n`. -/
theorem mem_thirdOrderStencil_of_secondOrderStencil {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ secondOrderStencil n)
    (hnonneg : ∃ i : Fin n, 0 ≤ w i) :
    w ∈ thirdOrderStencil n := by
  rw [mem_secondOrderStencil_iff] at hw
  rcases hnonneg with ⟨i, hi⟩
  rw [mem_thirdOrderStencil_iff]
  refine ⟨⟨w - EuclideanSpace.single i 1, i, ?_, ?_⟩, ?_⟩
  · rw [mem_secondOrderStencil_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [PiLp.sub_apply, single_apply, ↓reduceIte]
      rcases hw j with h1 | h0 | h1
      · linarith
      · left; linarith
      · right; left; linarith
    · simp only [PiLp.sub_apply, single_apply, hji, ↓reduceIte, sub_zero]
      exact hw j
  · exact (sub_add_cancel w (EuclideanSpace.single i 1)).symm
  · rintro ⟨k, hk⟩
    have hk_val := congrFun (congrArg WithLp.ofLp hk) k
    simp only [PiLp.smul_apply, smul_eq_mul, single_apply, ↓reduceIte, mul_one] at hk_val
    rcases hw k with h1 | h0 | h1 <;> linarith

/-- Every vector in `secondOrderStencil n \ {0}` having at least one non-negative coordinate lies
in `thirdOrderStencil n \ {0}` (`content.tex:227`). -/
theorem secondOrderStencil_diff_zero_subset_thirdOrderStencil_diff_zero (n : ℕ) :
    {w ∈ secondOrderStencil n \ {0} | ∃ i : Fin n, 0 ≤ w i} ⊆ thirdOrderStencil n \ {0} := by
  rintro w ⟨⟨hw, hne⟩, hnonneg⟩
  exact ⟨mem_thirdOrderStencil_of_secondOrderStencil hw hnonneg, hne⟩

/-- The all-`(-1)` lattice vector lies in `secondOrderStencil n \ thirdOrderStencil n` because
literal `thirdOrderStencil n` (`content.tex:227`) shifts `secondOrderStencil n` only by `+e_i`. -/
theorem allNegOne_mem_secondOrderStencil_sdiff_thirdOrderStencil (n : ℕ) :
    WithLp.toLp 2 (fun _ : Fin n ↦ (-1 : ℝ)) ∈ secondOrderStencil n \ thirdOrderStencil n := by
  refine ⟨?_, ?_⟩
  · rw [mem_secondOrderStencil_iff]
    intro j
    exact Or.inl rfl
  · intro hw3
    rw [mem_thirdOrderStencil_iff] at hw3
    rcases hw3 with ⟨⟨u, i, hu2, hsum⟩, _⟩
    rw [mem_secondOrderStencil_iff] at hu2
    have hi := congrFun (congrArg WithLp.ofLp hsum) i
    simp only [PiLp.add_apply, single_apply, ↓reduceIte] at hi
    rcases hu2 i with h | h | h <;> linarith

/-- When `n ≠ 1`, every first-order stencil vector lies in `thirdOrderStencil n \ {0}`. -/
theorem firstOrderStencil_subset_thirdOrderStencil_diff_zero {n : ℕ} (hn : n ≠ 1) :
    firstOrderStencil n ⊆ thirdOrderStencil n \ {0} := by
  intro u hu
  have h2 := firstOrderStencil_subset_secondOrderStencil_diff_zero n hu
  rw [mem_firstOrderStencil_iff] at hu
  rcases hu with ⟨j, s, hs, rfl⟩
  have hn0 : n ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
  have hn2 : 2 ≤ n := by omega
  let i : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hij : i ≠ j := by
    intro h_eq
    have hval : (j.1 + 1) % n = j.1 := congrArg Fin.val h_eq
    have hlt := j.isLt
    by_cases hstep : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hstep] at hval
      omega
    · have htop : j.1 + 1 = n := by omega
      rw [htop, Nat.mod_self] at hval
      omega
  refine secondOrderStencil_diff_zero_subset_thirdOrderStencil_diff_zero n ⟨h2, ⟨i, ?_⟩⟩
  simp [i, hij]

/-- Helper: any vector in `EuclideanSpace ℝ (Fin n)` with unit Euclidean norm whose coordinates
lie in `{-1, 0, 1, 2}` belongs to `firstOrderStencil n`. -/
private theorem mem_firstOrderStencil_of_norm_one_coords {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hnorm : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hcoord : ∀ j : Fin n, u j = -1 ∨ u j = 0 ∨ u j = 1 ∨ u j = 2) :
    u ∈ firstOrderStencil n := by
  rw [Metric.mem_sphere, dist_zero_right] at hnorm
  have hsq : ∑ j : Fin n, (u j) ^ 2 = 1 := by
    have hL2 := EuclideanSpace.norm_sq_eq u
    rw [hnorm, one_pow] at hL2
    simpa [Real.norm_eq_abs, sq_abs] using hL2.symm
  have hterm_ge : ∀ j : Fin n, u j ≠ 0 → 1 ≤ (u j) ^ 2 := by
    intro j hj
    rcases hcoord j with h | h | h | h
    · rw [h]; norm_num
    · exact absurd h hj
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hex : ∃ j₀ : Fin n, u j₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ j : Fin n, (u j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hnone j]
    linarith
  rcases hex with ⟨j₀, hj₀⟩
  have hother : ∀ j : Fin n, j ≠ j₀ → u j = 0 := by
    intro j hj
    by_contra hjn0
    have hpair : (u j₀) ^ 2 + (u j) ^ 2 ≤ ∑ k : Fin n, (u k) ^ 2 := by
      have hsub : ({j₀, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (u k)
      rwa [Finset.sum_pair hj.symm] at hsum
    have h1 := hterm_ge j₀ hj₀
    have h2 := hterm_ge j hjn0
    linarith
  have hj₀_sq : (u j₀) ^ 2 = 1 := by
    have hsingle : ∑ k : Fin n, (u k) ^ 2 = (u j₀) ^ 2 :=
      Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hother k hk])
        (fun hmem ↦ absurd (Finset.mem_univ j₀) hmem)
    linarith
  have hs : u j₀ = 1 ∨ u j₀ = -1 := sq_eq_one_iff.mp hj₀_sq
  rw [mem_firstOrderStencil_iff]
  refine ⟨j₀, u j₀, hs, ?_⟩
  ext k
  by_cases hkj : k = j₀
  · subst hkj
    simp
  · simp [hkj, hother k hkj]

/-- Intersecting the second-order stencil $\mathcal{N}$ with the unit sphere collapses to the
first-order stencil (`content.tex:218-220`). -/
theorem secondOrderStencil_inter_sphere_eq (n : ℕ) :
    secondOrderStencil n ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      firstOrderStencil n := by
  apply Set.Subset.antisymm
  · rintro u ⟨hu2, hsphere⟩
    rw [mem_secondOrderStencil_iff] at hu2
    exact mem_firstOrderStencil_of_norm_one_coords hsphere fun j ↦ by
      rcases hu2 j with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · intro u hu
    exact ⟨(firstOrderStencil_subset_secondOrderStencil_diff_zero n hu).1,
      firstOrderStencil_subset_sphere n hu⟩

/-- Intersecting the third-order stencil $\mathcal{N}'$ with the unit sphere always lies inside
the first-order stencil. -/
theorem thirdOrderStencil_inter_sphere_subset_firstOrderStencil (n : ℕ) :
    thirdOrderStencil n ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      firstOrderStencil n := by
  rintro v ⟨hv3, hsphere⟩
  rw [mem_thirdOrderStencil_iff] at hv3
  rcases hv3 with ⟨⟨u, i, hu2, rfl⟩, _⟩
  rw [mem_secondOrderStencil_iff] at hu2
  refine mem_firstOrderStencil_of_norm_one_coords hsphere fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [PiLp.add_apply, single_apply, ↓reduceIte]
    rcases hu2 j with h | h | h
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  · simp only [PiLp.add_apply, single_apply, hji, ↓reduceIte, add_zero]
    rcases hu2 j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- When `n ≠ 1`, intersecting the third-order stencil $\mathcal{N}'$ with the unit sphere
collapses to the first-order stencil (`content.tex:227-229`). -/
theorem thirdOrderStencil_inter_sphere_eq {n : ℕ} (hn : n ≠ 1) :
    thirdOrderStencil n ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =
      firstOrderStencil n := by
  apply Set.Subset.antisymm (thirdOrderStencil_inter_sphere_subset_firstOrderStencil n)
  intro u hu
  exact ⟨(firstOrderStencil_subset_thirdOrderStencil_diff_zero hn hu).1,
    firstOrderStencil_subset_sphere n hu⟩

/-- Helper rewriting `S ∩ sphereNeighborhood Ω δ x` in terms of `S ∩ Metric.sphere 0 1`. -/
private theorem stencil_inter_sphereNeighborhood {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    S ∩ sphereNeighborhood Ω δ x =
      (S ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∩ {u | x + δ • u ∈ Ω} := by
  ext u
  simp only [Set.mem_inter_iff, mem_sphereNeighborhood_iff, Metric.mem_sphere, dist_zero_right,
    Set.mem_ofPred_eq, and_assoc]

/-- Literal second-order relaxed LTV coincides with first-order relaxed LTV because diagonal
lattice directions have Euclidean norm strictly greater than `1`. -/
theorem rltv2_eq_rltv1 {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rltv2 d Γ Ω δ x = rltv1 d Γ Ω δ x := by
  rw [rltv2_def, rltv1_def, stencil_inter_sphereNeighborhood, stencil_inter_sphereNeighborhood,
    secondOrderStencil_inter_sphere_eq, Set.inter_eq_left.mpr (firstOrderStencil_subset_sphere n)]

/-- When `n ≠ 1`, literal third-order relaxed LTV coincides with first-order relaxed LTV. -/
theorem rltv3_eq_rltv1 {n : ℕ} (hn : n ≠ 1) {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rltv3 d Γ Ω δ x = rltv1 d Γ Ω δ x := by
  rw [rltv3_def, rltv1_def, stencil_inter_sphereNeighborhood, stencil_inter_sphereNeighborhood,
    thirdOrderStencil_inter_sphere_eq hn, Set.inter_eq_left.mpr (firstOrderStencil_subset_sphere n)]

/-- First-order relaxed LTV is bounded above by full unit-sphere `ltv`. -/
theorem rltv1_le_ltv {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hne : (firstOrderStencil n ∩ sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x)) :
    rltv1 d Γ Ω δ x ≤ ltv d Γ Ω δ x := by
  rw [rltv1_def, ltv_def]
  exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono Set.inter_subset_right)

/-- Box-neighborhood relaxed LTV `boxRltv` is monotone with respect to stencil inclusion. -/
theorem boxRltv_mono_stencil {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))} (hS : S₁ ⊆ S₂) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hne : (S₁ ∩ {u | x + δ • u ∈ Ω}).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' {u ∈ S₂ | x + δ • u ∈ Ω})) :
    boxRltv d Γ Ω S₁ δ x ≤ boxRltv d Γ Ω S₂ δ x := by
  rw [boxRltv_def, boxRltv_def]
  have hsub : {u ∈ S₁ | x + δ • u ∈ Ω} ⊆ {u ∈ S₂ | x + δ • u ∈ Ω} := fun u hu ↦
    ⟨hS hu.1, hu.2⟩
  exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

/-- Monotonicity of `rltveOf` in the relaxed LTV argument when `0 < δ` and `0 < R₁ ≤ R₂`. -/
theorem rltveOf_mono {R₁ R₂ δ T : ℝ} (hδ : 0 < δ) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    rltveOf R₁ δ T ≤ rltveOf R₂ δ T := by
  rw [rltveOf_def, rltveOf_def]
  have hpos : 0 < (1 / δ) * R₁ := mul_pos (one_div_pos.mpr hδ) hR₁
  have hmul : (1 / δ) * R₁ ≤ (1 / δ) * R₂ :=
    mul_le_mul_of_nonneg_left hR (one_div_nonneg.mpr hδ.le)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hmul) (one_div_nonneg.mpr (abs_nonneg T))

/-- In every dimension `n`, literal third-order relaxed LTV is bounded above by first-order
relaxed LTV. -/
theorem rltv3_le_rltv1 {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hne : (thirdOrderStencil n ∩ sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
      (firstOrderStencil n ∩ sphereNeighborhood Ω δ x))) :
    rltv3 d Γ Ω δ x ≤ rltv1 d Γ Ω δ x := by
  rw [rltv3_def, rltv1_def]
  have hsub : thirdOrderStencil n ∩ sphereNeighborhood Ω δ x ⊆
      firstOrderStencil n ∩ sphereNeighborhood Ω δ x := by
    rw [stencil_inter_sphereNeighborhood, stencil_inter_sphereNeighborhood,
      Set.inter_eq_left.mpr (firstOrderStencil_subset_sphere n)]
    exact Set.inter_subset_inter_left _ (thirdOrderStencil_inter_sphere_subset_firstOrderStencil n)
  exact csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub)

/-- First-order relaxed LTVE is bounded above by the full unit-sphere `ltve` (`content.tex:232`). -/
theorem rltveOf_rltv1_le_ltve {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {δ T : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n))
    (hpos : 0 < rltv1 d Γ Ω δ x)
    (hne : (firstOrderStencil n ∩ sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x)) :
    rltveOf (rltv1 d Γ Ω δ x) δ T ≤ ltve d Γ Ω δ T x := by
  rw [ltve_def d Γ Ω δ T x]
  exact rltveOf_mono hδ hpos (rltv1_le_ltv d Γ Ω δ x hne hbdd)

/-- Box-neighborhood second-order relaxed LTV dominates box-neighborhood first-order relaxed LTV
(`content.tex:211-221`). -/
theorem boxRltv_firstOrder_le_secondOrder {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hne : (firstOrderStencil n ∩ {u | x + δ • u ∈ Ω}).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
      {u ∈ secondOrderStencil n | x + δ • u ∈ Ω})) :
    boxRltv d Γ Ω (firstOrderStencil n) δ x ≤ boxRltv d Γ Ω (secondOrderStencil n) δ x :=
  boxRltv_mono_stencil d Γ Ω
    (fun _ hu ↦ (firstOrderStencil_subset_secondOrderStencil_diff_zero n hu).1)
    δ x hne hbdd

/-- When `n ≠ 1`, box-neighborhood third-order relaxed LTV dominates box-neighborhood first-order
relaxed LTV (`content.tex:211-230`). -/
theorem boxRltv_firstOrder_le_thirdOrder {n : ℕ} (hn : n ≠ 1) {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hne : (firstOrderStencil n ∩ {u | x + δ • u ∈ Ω}).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
      {u ∈ thirdOrderStencil n | x + δ • u ∈ Ω})) :
    boxRltv d Γ Ω (firstOrderStencil n) δ x ≤ boxRltv d Γ Ω (thirdOrderStencil n) δ x :=
  boxRltv_mono_stencil d Γ Ω
    (fun _ hu ↦ (firstOrderStencil_subset_thirdOrderStencil_diff_zero hn hu).1)
    δ x hne hbdd

/-- When the domain `Ω` is locally symmetric along coordinate perturbations around `x`
(e.g. `Metric.closedBall x δ ⊆ Ω`), `rltv1` coincides with the paired coordinate maximum formula
`\max_{e_j \in B^\Omega_\delta(x)} \max(d(\Gamma(x+\delta e_j), \Gamma(x)),
d(\Gamma(x-\delta e_j), \Gamma(x)))` of `content.tex:213`. -/
theorem rltv1_eq_paired_of_symm {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ j : Fin n,
      x + δ • EuclideanSpace.single j 1 ∈ Ω ↔ x - δ • EuclideanSpace.single j 1 ∈ Ω) :
    rltv1 d Γ Ω δ x =
      sSup ((fun j : Fin n ↦
        max (d (Γ (x + δ • EuclideanSpace.single j 1)) (Γ x))
            (d (Γ (x - δ • EuclideanSpace.single j 1)) (Γ x))) ''
        {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x}) := by
  rw [rltv1_def]
  have hsingle_norm : ∀ j : Fin n, ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    intro j
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  by_cases hemp : {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x} = ∅
  · have hemp1 : firstOrderStencil n ∩ sphereNeighborhood Ω δ x = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_firstOrderStencil_iff, mem_sphereNeighborhood_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨j, s, hs, rfl⟩ _ hmem
      have hj_empty : EuclideanSpace.single j (1 : ℝ) ∉ sphereNeighborhood Ω δ x := by
        intro hjmem
        have : j ∈ {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x} := hjmem
        rw [hemp] at this
        exact this
      rw [mem_sphereNeighborhood_iff, not_and] at hj_empty
      have hpos : x + δ • EuclideanSpace.single j 1 ∈ Ω → False :=
        fun h ↦ hj_empty (hsingle_norm j) h
      rcases hs with rfl | rfl
      · exact hpos (by simpa using hmem)
      · have hneg : x - δ • EuclideanSpace.single j 1 ∈ Ω := by
          simpa [sub_eq_add_neg, smul_neg] using hmem
        exact hpos ((hsymm j).mpr hneg)
    rw [hemp, hemp1, Set.image_empty, Set.image_empty]
  · have hne_j : {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x}.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hemp
    have hne_u : (firstOrderStencil n ∩ sphereNeighborhood Ω δ x).Nonempty := by
      obtain ⟨j, hj⟩ := hne_j
      refine ⟨EuclideanSpace.single j 1, ?_, hj⟩
      exact ⟨j, 1, Or.inl rfl, (one_smul _ _).symm⟩
    have hfin1 : (firstOrderStencil n ∩ sphereNeighborhood Ω δ x).Finite := by
      let f : Fin n × Bool → EuclideanSpace ℝ (Fin n) := fun p ↦
        (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 1
      refine ((Set.finite_univ.image f)).subset ?_
      intro u hu
      rcases hu.1 with ⟨j, s, hs, rfl⟩
      refine ⟨(j, decide (s = 1)), Set.mem_univ _, ?_⟩
      rcases hs with rfl | rfl
      · simp [f]
      · norm_num [f]
    have hfin2 : ({j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x}).Finite :=
      Set.toFinite _
    have hbdd1 : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
        (firstOrderStencil n ∩ sphereNeighborhood Ω δ x)) :=
      (hfin1.image _).bddAbove
    have hbdd2 : BddAbove ((fun j : Fin n ↦
        max (d (Γ (x + δ • EuclideanSpace.single j 1)) (Γ x))
            (d (Γ (x - δ • EuclideanSpace.single j 1)) (Γ x))) ''
        {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x}) :=
      (hfin2.image _).bddAbove
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_u.image _) ?_
      rintro _ ⟨u, ⟨⟨j, s, hs, rfl⟩, hu_sph⟩, rfl⟩
      have hmem_j : j ∈ {j : Fin n | EuclideanSpace.single j 1 ∈ sphereNeighborhood Ω δ x} := by
        rw [mem_ofPred_eq, mem_sphereNeighborhood_iff]
        refine ⟨hsingle_norm j, ?_⟩
        rw [mem_sphereNeighborhood_iff] at hu_sph
        rcases hs with rfl | rfl
        · simpa using hu_sph.2
        · have hneg : x - δ • EuclideanSpace.single j 1 ∈ Ω := by
            simpa [sub_eq_add_neg, smul_neg] using hu_sph.2
          exact (hsymm j).mpr hneg
      refine le_trans ?_ (le_csSup hbdd2 ⟨j, hmem_j, rfl⟩)
      rcases hs with rfl | rfl
      · simp
      · simp [sub_eq_add_neg, smul_neg]
    · refine csSup_le (hne_j.image _) ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [mem_ofPred_eq, mem_sphereNeighborhood_iff] at hj
      have hj_pos : EuclideanSpace.single j (1 : ℝ) ∈
          firstOrderStencil n ∩ sphereNeighborhood Ω δ x := by
        refine ⟨⟨j, 1, Or.inl rfl, (one_smul _ _).symm⟩, ?_⟩
        exact (mem_sphereNeighborhood_iff _ _ _ _).mpr hj
      have hj_neg : (-1 : ℝ) • EuclideanSpace.single j 1 ∈
          firstOrderStencil n ∩ sphereNeighborhood Ω δ x := by
        refine ⟨⟨j, -1, Or.inr rfl, rfl⟩, ?_⟩
        rw [mem_sphereNeighborhood_iff]
        refine ⟨?_, ?_⟩
        · rw [norm_smul, norm_neg, norm_one, one_mul, hsingle_norm]
        · simpa [sub_eq_add_neg, smul_neg] using (hsymm j).mp hj.2
      refine max_le ?_ ?_
      · simpa using le_csSup hbdd1 ⟨EuclideanSpace.single j 1, hj_pos, rfl⟩
      · simpa [sub_eq_add_neg, smul_neg] using
          le_csSup hbdd1 ⟨(-1 : ℝ) • EuclideanSpace.single j 1, hj_neg, rfl⟩

end SpatialRelaxation

/-! ### 3. Stencil Cardinalities -/

section StencilCardinalities

/-- Exact cardinality of the first-order stencil: `|(firstOrderStencil n)| = 2 * n`. -/
theorem ncard_firstOrderStencil (n : ℕ) : (firstOrderStencil n).ncard = 2 * n := by
  let f : Fin n × Bool → EuclideanSpace ℝ (Fin n) := fun p ↦
    (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single p.1 1
  have hf_img : f '' Set.univ = firstOrderStencil n := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_firstOrderStencil_iff, f]
    constructor
    · rintro ⟨⟨j, b⟩, rfl⟩
      refine ⟨j, if b then 1 else -1, ?_, rfl⟩
      cases b <;> simp
    · rintro ⟨j, s, hs, rfl⟩
      refine ⟨(j, decide (s = 1)), ?_⟩
      rcases hs with rfl | rfl
      · simp
      · norm_num
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h_eq
    have hj₁ := congrFun (congrArg WithLp.ofLp h_eq) j₁
    simp only [f, PiLp.smul_apply, smul_eq_mul, single_apply, ↓reduceIte, mul_one] at hj₁
    have hjj : j₁ = j₂ := by
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at hj₁
      cases b₁ <;> norm_num at hj₁
    subst hjj
    simp only [↓reduceIte, mul_one] at hj₁
    have hbb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> norm_num at hj₁ <;> rfl
    simp [hbb]
  rw [← hf_img, Set.ncard_image_of_injective Set.univ hf_inj, Set.ncard_univ, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Exact cardinality of the second-order stencil: `|(secondOrderStencil n)| = 3 ^ n`. -/
theorem ncard_secondOrderStencil (n : ℕ) : (secondOrderStencil n).ncard = 3 ^ n := by
  let g : (Fin n → Fin 3) → EuclideanSpace ℝ (Fin n) := fun c ↦
    WithLp.toLp 2 fun j : Fin n ↦ (c j : ℝ) - 1
  have hg_img : g '' Set.univ = secondOrderStencil n := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and, mem_secondOrderStencil_iff, g]
    constructor
    · rintro ⟨c, rfl⟩ j
      match hcj : c j with
      | 0 => simp [hcj]
      | 1 => simp [hcj]
      | 2 => simp [hcj]; norm_num
    · intro hu
      let c : Fin n → Fin 3 := fun j ↦
        if u j = -1 then 0 else if u j = 0 then 1 else 2
      refine ⟨c, ?_⟩
      ext j
      simp only [c]
      rcases hu j with h1 | h0 | h1
      · simp [h1]
      · simp [h0]
      · simp [h1]; norm_num
  have hg_inj : Function.Injective g := by
    intro c₁ c₂ h_eq
    ext j
    have hj := congrFun (congrArg WithLp.ofLp h_eq) j
    simp only [g] at hj
    have hcast : (c₁ j : ℝ) = (c₂ j : ℝ) := by linarith
    exact Nat.cast_injective hcast
  rw [← hg_img, Set.ncard_image_of_injective Set.univ hg_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Cardinality upper bound for the third-order stencil:
`|(thirdOrderStencil n)| ≤ 3 ^ n + n * 3 ^ n`. -/
theorem ncard_thirdOrderStencil_le (n : ℕ) :
    (thirdOrderStencil n).ncard ≤ 3 ^ n + n * 3 ^ n := by
  let S2 := secondOrderStencil n
  have hS2_card : S2.ncard = 3 ^ n := ncard_secondOrderStencil n
  have hS2_fin : S2.Finite := Set.finite_of_ncard_ne_zero (by rw [hS2_card]; positivity)
  have : Finite S2 := hS2_fin
  let h : S2 × Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦
    p.1.1 + EuclideanSpace.single p.2 1
  have hsub : thirdOrderStencil n ⊆ h '' Set.univ := by
    intro v hv
    rw [mem_thirdOrderStencil_iff] at hv
    rcases hv with ⟨⟨u, i, hu, rfl⟩, _⟩
    exact ⟨(⟨u, hu⟩, i), Set.mem_univ _, rfl⟩
  have h_le_img : (thirdOrderStencil n).ncard ≤ (h '' Set.univ).ncard :=
    Set.ncard_le_ncard hsub
  have himg_le : (h '' Set.univ).ncard ≤ (Set.univ : Set (S2 × Fin n)).ncard :=
    Set.ncard_image_le
  rw [Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq, hS2_card,
    Nat.card_eq_fintype_card, Fintype.card_fin] at himg_le
  calc (thirdOrderStencil n).ncard
    _ ≤ 3 ^ n * n := h_le_img.trans himg_le
    _ = n * 3 ^ n := Nat.mul_comm _ _
    _ ≤ 3 ^ n + n * 3 ^ n := Nat.le_add_left _ _

end StencilCardinalities

/-! ### 4. Algorithm 1 Mesh Membership and Storage / Time Complexity -/

section MeshComplexity

/-- A uniform Cartesian mesh node $\mathbf{x}_{\mathbf{m}} = \mathbf{x}_0 + \delta \mathbf{m}$
belongs to the rectangular domain `[lo, hi]` if and only if each integer coordinate `m j` is at
most `(hi j - lo j) / δ` (`content.tex:237-245`). -/
theorem uniformMeshPoint_mem_rectangularDomain_iff {n : ℕ} (lo hi : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (m : Fin n → ℕ) :
    uniformMeshPoint lo δ m ∈ rectangularDomain lo hi ↔
      ∀ j : Fin n, (m j : ℝ) ≤ (hi j - lo j) / δ := by
  rw [mem_rectangularDomain_iff]
  refine forall_congr' fun j ↦ ?_
  rw [uniformMeshPoint_apply, Set.mem_Icc]
  constructor
  · rintro ⟨_, hhi⟩
    rw [le_div_iff₀ hδ]
    linarith [mul_comm δ (m j : ℝ)]
  · intro hm
    refine ⟨le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _)), ?_⟩
    rw [le_div_iff₀ hδ] at hm
    linarith [mul_comm δ (m j : ℝ)]

/-- Number of uniform mesh grid points along axis `j` in `[lo j, hi j]` with spacing `δ`. -/
@[expose] noncomputable def meshAxisCount {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (j : Fin n) : ℕ :=
  Nat.floor ((hi j - lo j) / δ) + 1

/-- Definitional formula for `meshAxisCount`. -/
theorem meshAxisCount_def {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (j : Fin n) :
    meshAxisCount lo hi δ j = Nat.floor ((hi j - lo j) / δ) + 1 :=
  rfl

/-- Total number of uniform Cartesian mesh nodes across all `n` coordinate axes. -/
@[expose] noncomputable def meshNodeCount {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) : ℕ :=
  ∏ j : Fin n, meshAxisCount lo hi δ j

/-- Definitional formula for `meshNodeCount`. -/
theorem meshNodeCount_def {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) :
    meshNodeCount lo hi δ = ∏ j : Fin n, meshAxisCount lo hi δ j :=
  rfl

/-- On a non-empty rectangular domain (`lo ≤ hi`) with positive mesh spacing `0 < δ`, a multi-index
`m : Fin n → ℕ` lands inside `rectangularDomain lo hi` if and only if each coordinate `m j` is
strictly below `meshAxisCount lo hi δ j`. -/
theorem uniformMeshPoint_mem_rectangularDomain_iff_lt_axisCount {n : ℕ} (lo hi : Fin n → ℝ)
    (hlo : ∀ j : Fin n, lo j ≤ hi j) {δ : ℝ} (hδ : 0 < δ) (m : Fin n → ℕ) :
    uniformMeshPoint lo δ m ∈ rectangularDomain lo hi ↔
      ∀ j : Fin n, m j < meshAxisCount lo hi δ j := by
  rw [uniformMeshPoint_mem_rectangularDomain_iff lo hi hδ m]
  refine forall_congr' fun j ↦ ?_
  have hnonneg : 0 ≤ (hi j - lo j) / δ := div_nonneg (sub_nonneg.mpr (hlo j)) hδ.le
  rw [← Nat.le_floor_iff hnonneg, meshAxisCount_def, Nat.lt_succ_iff]

/-- Exact cardinality of the set of uniform Cartesian mesh multi-indices inside a non-empty
rectangular domain `[lo, hi]`: `|{m | x_m ∈ [lo, hi]}| = meshNodeCount lo hi δ`. -/
theorem ncard_meshIndices_eq_meshNodeCount {n : ℕ} (lo hi : Fin n → ℝ)
    (hlo : ∀ j : Fin n, lo j ≤ hi j) {δ : ℝ} (hδ : 0 < δ) :
    {m : Fin n → ℕ | uniformMeshPoint lo δ m ∈ rectangularDomain lo hi}.ncard =
      meshNodeCount lo hi δ := by
  let box : Set (Fin n → ℕ) := {m | ∀ j : Fin n, m j < meshAxisCount lo hi δ j}
  have heq : {m : Fin n → ℕ | uniformMeshPoint lo δ m ∈ rectangularDomain lo hi} = box := by
    ext m
    exact uniformMeshPoint_mem_rectangularDomain_iff_lt_axisCount lo hi hlo hδ m
  let emb : (∀ j : Fin n, Fin (meshAxisCount lo hi δ j)) → (Fin n → ℕ) :=
    fun f j ↦ (f j).1
  have hemb_img : emb '' Set.univ = box := by
    ext m
    simp only [Set.mem_image, Set.mem_univ, true_and, box, Set.mem_ofPred_eq, emb]
    constructor
    · rintro ⟨f, rfl⟩ j
      exact (f j).isLt
    · intro hm
      refine ⟨fun j ↦ ⟨m j, hm j⟩, ?_⟩
      ext j
      rfl
  have hemb_inj : Function.Injective emb := by
    intro f₁ f₂ h_eq
    ext j
    exact congrFun h_eq j
  rw [heq, ← hemb_img, Set.ncard_image_of_injective Set.univ hemb_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_pi, meshNodeCount_def]
  simp only [Fintype.card_fin]

/-- Total metric-query operation count for Algorithm 1 on a uniform mesh with stencil degree
`deg` and single-query cost `td` (`content.tex:263`). -/
@[expose] noncomputable def metricQueryOps {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (deg td : ℕ) : ℕ :=
  meshNodeCount lo hi δ * deg * td

/-- Definitional formula for `metricQueryOps`. -/
theorem metricQueryOps_def {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (deg td : ℕ) :
    metricQueryOps lo hi δ deg td = meshNodeCount lo hi δ * deg * td :=
  rfl

/-- Naive trajectory and RLTVE field storage requirement $O(|\Omega|\delta^{-n}(k + 1))$
(`content.tex:265`). -/
@[expose] noncomputable def naiveTrajectoryStorage {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (k : ℕ) :
    ℕ :=
  meshNodeCount lo hi δ * (k + 1)

/-- Definitional formula for `naiveTrajectoryStorage`. -/
theorem naiveTrajectoryStorage_def {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (k : ℕ) :
    naiveTrajectoryStorage lo hi δ k = meshNodeCount lo hi δ * (k + 1) :=
  rfl

/-- Two-layer sliding-plane storage requirement along axis `jStar`:
$2 \cdot (\prod_{j \ne j^*} N_j) \cdot (k + 1)$ (`content.tex:265`). -/
@[expose] noncomputable def slidingPlaneStorage {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (k : ℕ)
    (jStar : Fin n) : ℕ :=
  2 * (∏ j ∈ Finset.univ.erase jStar, meshAxisCount lo hi δ j) * (k + 1)

/-- Definitional formula for `slidingPlaneStorage`. -/
theorem slidingPlaneStorage_def {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ) (k : ℕ)
    (jStar : Fin n) :
    slidingPlaneStorage lo hi δ k jStar =
      2 * (∏ j ∈ Finset.univ.erase jStar, meshAxisCount lo hi δ j) * (k + 1) :=
  rfl

/-- Whenever the chosen sweeping axis `jStar` has at least `2` grid points, sliding-plane
storage does not exceed naive full-domain trajectory storage (`content.tex:265`). -/
theorem slidingPlaneStorage_le_naiveTrajectoryStorage {n : ℕ} (lo hi : Fin n → ℝ) (δ : ℝ)
    (k : ℕ) (jStar : Fin n) (haxis : 2 ≤ meshAxisCount lo hi δ jStar) :
    slidingPlaneStorage lo hi δ k jStar ≤ naiveTrajectoryStorage lo hi δ k := by
  rw [slidingPlaneStorage_def, naiveTrajectoryStorage_def, meshNodeCount_def,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ meshAxisCount lo hi δ j) (Finset.mem_univ jStar)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ haxis)

end MeshComplexity

end Papers.arxiv_2401_09222
