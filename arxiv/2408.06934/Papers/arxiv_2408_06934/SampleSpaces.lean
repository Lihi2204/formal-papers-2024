module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Carlos Cabrelli, Ursula
   Molter, "Periodic Source Detection in Discrete Dynamical Systems via space-time sampling",
   arXiv:2408.06934, https://arxiv.org/abs/2408.06934, DOI:
   https://doi.org/10.1016/j.exmath.2025.125730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Sample Spaces and Asymptotic Bessel Synthesis for Periodic Source Detection

This module formalizes the Banach spaces of space-time sample matrices and their closed
periodic-limit subspaces for discrete dynamical systems with periodic forcing:

- `BoundedRowMatrix`: the Banach space $\mathcal{B}(\ell^2, \ell^\infty)$ of doubly infinite
  complex matrices whose rows lie in $\ell^2(J)$ with uniformly bounded $\ell^2$-norms.
- `boundedRowMatrixEquivCLM`: the canonical isometric linear isomorphism between
  $\mathcal{B}(\ell^2, \ell^\infty)$ and the space of bounded linear operators
  $\ell^2(J) \to_L \ell^\infty(\mathbb{N})$.
- `periodicLimitSubspace`: the closed linear subspace $\mathcal{M}_N \subseteq
  \mathcal{B}(\ell^2, \ell^\infty)$ of matrices whose residue subsequences along arithmetic
  progressions $N k + s$ converge in $\ell^2(J)$.
- `isClosed_periodicLimitSubspace`: closedness (and hence completeness) of $\mathcal{M}_N$.
- `limitSynthesisOp` and `tendsto_limitSynthesisOp_coord`: well-definedness and boundedness of
  the asymptotic Bessel synthesis operator $Q : \mathcal{M}_N \to_L \mathcal{H}^N$.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2408_06934

/-! ### The Banach space $\mathcal{B}(\ell^2, \ell^\infty)$ -/

/-- The Banach space $\mathcal{B}(\ell^2, \ell^\infty)$ of complex matrices indexed by
$\mathbb{N} \times J$ whose rows belong to $\ell^2(J)$ with uniformly bounded $\ell^2$-norms. -/
abbrev BoundedRowMatrix (J : Type*) :=
  lp (fun _ : ℕ ↦ lp (fun _ : J ↦ ℂ) 2) ∞

/-- Each row of an element of `BoundedRowMatrix J` has $\ell^2$-norm bounded by the matrix norm. -/
theorem boundedRowMatrix_row_norm_le {J : Type*} (D : BoundedRowMatrix J) (n : ℕ) :
    ‖D n‖ ≤ ‖D‖ :=
  lp.norm_apply_le_norm (by simp) D n

/-- Each entry of an element of `BoundedRowMatrix J` has norm bounded by the matrix norm. -/
theorem boundedRowMatrix_entry_norm_le {J : Type*} (D : BoundedRowMatrix J) (n : ℕ) (j : J) :
    ‖D n j‖ ≤ ‖D‖ :=
  (lp.norm_apply_le_norm (by simp) (D n) j).trans (boundedRowMatrix_row_norm_le D n)

/-- If every row of `D : BoundedRowMatrix J` has $\ell^2$-norm at most `C ≥ 0`, then
`‖D‖ ≤ C`. -/
theorem boundedRowMatrix_norm_le {J : Type*} {D : BoundedRowMatrix J} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ‖D n‖ ≤ C) : ‖D‖ ≤ C :=
  lp.norm_le_of_forall_le hC h

/-- Extensionality for `BoundedRowMatrix J` in terms of matrix entries. -/
theorem boundedRowMatrix_ext {J : Type*} {D₁ D₂ : BoundedRowMatrix J}
    (h : ∀ (n : ℕ) (j : J), D₁ n j = D₂ n j) : D₁ = D₂ := by
  ext n j
  exact h n j

private lemma holderConjugate_two_real : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
  rw [Real.holderConjugate_iff]
  norm_num

/-- The entrywise product of any row `D n` with `c ∈ ℓ²(J)` is summable. -/
theorem boundedRowMatrix_row_mul_summable {J : Type*} (D : BoundedRowMatrix J)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) : Summable (fun j : J ↦ D n j * c j) := by
  have h := lp.summable_mul holderConjugate_two_real (D n) c
  simp_rw [← norm_mul] at h
  exact h.of_norm

/-- Cauchy–Schwarz bound for the pairing of row `D n` with `c ∈ ℓ²(J)`. -/
theorem boundedRowMatrix_row_mul_norm_le {J : Type*} (D : BoundedRowMatrix J)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) :
    ‖∑' j : J, D n j * c j‖ ≤ ‖D‖ * ‖c‖ := by
  calc
    ‖∑' j : J, D n j * c j‖ ≤ ∑' j : J, ‖D n j * c j‖ :=
      norm_tsum_le_tsum_norm (boundedRowMatrix_row_mul_summable D c n).norm
    _ = ∑' j : J, ‖D n j‖ * ‖c j‖ := by simp_rw [norm_mul]
    _ ≤ ‖D n‖ * ‖c‖ := lp.tsum_mul_le_mul_norm' holderConjugate_two_real (D n) c
    _ ≤ ‖D‖ * ‖c‖ := by gcongr; exact boundedRowMatrix_row_norm_le D n

/-- Action of a bounded-row matrix `D : BoundedRowMatrix J` as a bounded linear operator
`lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞`. -/
noncomputable def boundedRowMatrixToCLM {J : Type*} (D : BoundedRowMatrix J) :
    lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun n : ℕ ↦ ∑' j : J, D n j * c j, memℓp_infty ⟨‖D‖ * ‖c‖, by
        rintro _ ⟨n, rfl⟩
        exact boundedRowMatrix_row_mul_norm_le D c n⟩⟩
      map_add' := fun c₁ c₂ ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (boundedRowMatrix_row_mul_summable D c₁ n).tsum_add
          (boundedRowMatrix_row_mul_summable D c₂ n)
      map_smul' := fun a c ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun j : J ↦ D n j * (a * c j)) = fun j : J ↦ a * (D n j * c j) := by
          ext j; ring
        rw [hmul, tsum_mul_left] }
    ‖D‖ fun c ↦ lp.norm_le_of_forall_le (by positivity) fun n ↦
      boundedRowMatrix_row_mul_norm_le D c n

@[simp, grind =]
theorem boundedRowMatrixToCLM_apply_apply {J : Type*} (D : BoundedRowMatrix J)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) :
    boundedRowMatrixToCLM D c n = ∑' j : J, D n j * c j :=
  rfl

theorem norm_boundedRowMatrixToCLM_le {J : Type*} (D : BoundedRowMatrix J) :
    ‖boundedRowMatrixToCLM D‖ ≤ ‖D‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg D) _

private lemma norm_riesz_row_le {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) (n : ℕ) :
    ‖star ((InnerProductSpace.toDual ℂ (lp (fun _ : J ↦ ℂ) 2)).symm
      ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp T))‖ ≤ ‖T‖ := by
  rw [norm_star, LinearIsometryEquiv.norm_map]
  calc
    ‖(lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp T‖
      ≤ ‖lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T‖ := by
      gcongr
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp) f n
    _ = ‖T‖ := one_mul _

/-- Matrix representation in `BoundedRowMatrix J` of a bounded linear operator
`lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞` obtained via Riesz representation on each
coordinate row. -/
noncomputable def clmToBoundedRowMatrix {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) : BoundedRowMatrix J :=
  ⟨fun n : ℕ ↦ star ((InnerProductSpace.toDual ℂ (lp (fun _ : J ↦ ℂ) 2)).symm
      ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp T)),
    memℓp_infty ⟨‖T‖, by rintro _ ⟨n, rfl⟩; exact norm_riesz_row_le T n⟩⟩

theorem norm_clmToBoundedRowMatrix_le {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) :
    ‖clmToBoundedRowMatrix T‖ ≤ ‖T‖ :=
  boundedRowMatrix_norm_le (norm_nonneg T) (norm_riesz_row_le T)

theorem clmToBoundedRowMatrix_apply {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) :
    ∑' j : J, clmToBoundedRowMatrix T n j * c j = T c n := by
  let u := (InnerProductSpace.toDual ℂ (lp (fun _ : J ↦ ℂ) 2)).symm
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp T)
  have hinner : (∑' j : J, starRingEnd ℂ (u j) * c j) = ⟪u, c⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  calc
    ∑' j : J, clmToBoundedRowMatrix T n j * c j
      = ∑' j : J, starRingEnd ℂ (u j) * c j := rfl
    _ = ⟪u, c⟫_ℂ := hinner
    _ = ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) ∞ n).comp T) c :=
      InnerProductSpace.toDual_symm_apply
    _ = T c n := rfl

@[simp]
theorem clmToBoundedRowMatrix_boundedRowMatrixToCLM {J : Type*} (D : BoundedRowMatrix J) :
    clmToBoundedRowMatrix (boundedRowMatrixToCLM D) = D := by
  classical
  ext n j
  let e : lp (fun _ : J ↦ ℂ) 2 := lp.single (E := fun _ : J ↦ ℂ) 2 j (1 : ℂ)
  have h1 := clmToBoundedRowMatrix_apply (boundedRowMatrixToCLM D) e n
  rw [boundedRowMatrixToCLM_apply_apply] at h1
  have hsum (E : BoundedRowMatrix J) : (∑' k : J, E n k * e k) = E n j := by
    rw [tsum_eq_single j]
    · simp [e, lp.single_apply]
    · intro k hk
      simp [e, lp.single_apply, hk]
  simpa only [hsum] using h1

@[simp]
theorem boundedRowMatrixToCLM_clmToBoundedRowMatrix {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) :
    boundedRowMatrixToCLM (clmToBoundedRowMatrix T) = T := by
  ext c n
  rw [boundedRowMatrixToCLM_apply_apply]
  exact clmToBoundedRowMatrix_apply T c n

/-- Isometric linear equivalence between `BoundedRowMatrix J` ($\mathcal{B}(\ell^2, \ell^\infty)$)
and the space of bounded linear operators `lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞`. -/
noncomputable def boundedRowMatrixEquivCLM (J : Type*) :
    BoundedRowMatrix J ≃ₗᵢ[ℂ] (lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞) where
  toFun := boundedRowMatrixToCLM
  invFun := clmToBoundedRowMatrix
  left_inv := clmToBoundedRowMatrix_boundedRowMatrixToCLM
  right_inv := boundedRowMatrixToCLM_clmToBoundedRowMatrix
  map_add' D₁ D₂ := by
    ext c n
    simp only [boundedRowMatrixToCLM_apply_apply, lp.coeFn_add, Pi.add_apply, add_apply, add_mul]
    exact (boundedRowMatrix_row_mul_summable D₁ c n).tsum_add
      (boundedRowMatrix_row_mul_summable D₂ c n)
  map_smul' a D := by
    ext c n
    simp only [boundedRowMatrixToCLM_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      smul_apply, RingHom.id_apply]
    have hmul : (fun j : J ↦ a * D n j * c j) = fun j : J ↦ a * (D n j * c j) := by
      ext j; ring
    rw [hmul, tsum_mul_left]
  norm_map' D := by
    refine le_antisymm (norm_boundedRowMatrixToCLM_le D) ?_
    calc
      ‖D‖ = ‖clmToBoundedRowMatrix (boundedRowMatrixToCLM D)‖ := by
        rw [clmToBoundedRowMatrix_boundedRowMatrixToCLM]
      _ ≤ ‖boundedRowMatrixToCLM D‖ :=
        norm_clmToBoundedRowMatrix_le (boundedRowMatrixToCLM D)

@[simp, grind =]
theorem boundedRowMatrixEquivCLM_apply {J : Type*} (D : BoundedRowMatrix J)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) :
    boundedRowMatrixEquivCLM J D c n = ∑' j : J, D n j * c j :=
  rfl

theorem boundedRowMatrixEquivCLM_symm_apply_apply {J : Type*}
    (T : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) ∞)
    (c : lp (fun _ : J ↦ ℂ) 2) (n : ℕ) :
    ∑' j : J, (boundedRowMatrixEquivCLM J).symm T n j * c j = T c n :=
  clmToBoundedRowMatrix_apply T c n

/-! ### The periodic-limit subspace $\mathcal{M}_N$ -/

/-- The closed linear subspace $\mathcal{M}_N \subseteq \mathcal{B}(\ell^2, \ell^\infty)$ of
bounded-row matrices whose rows along every residue progression $k \mapsto N k + s$ converge in
$\ell^2(J)$. -/
def periodicLimitSubspace (N : ℕ) (J : Type*) :
    Submodule ℂ (BoundedRowMatrix J) where
  carrier := {D : BoundedRowMatrix J | ∀ s : Fin N, ∃ t : lp (fun _ : J ↦ ℂ) 2,
    Filter.Tendsto (fun k : ℕ ↦ D (N * k + s.1)) Filter.atTop (nhds t)}
  zero_mem' s := ⟨0, tendsto_const_nhds⟩
  add_mem' {D₁ D₂} h₁ h₂ s := by
    obtain ⟨t₁, ht₁⟩ := h₁ s
    obtain ⟨t₂, ht₂⟩ := h₂ s
    exact ⟨t₁ + t₂, ht₁.add ht₂⟩
  smul_mem' c {D} h s := by
    obtain ⟨t, ht⟩ := h s
    exact ⟨c • t, ht.const_smul c⟩

@[simp, grind =]
theorem mem_periodicLimitSubspace_iff {N : ℕ} {J : Type*} (D : BoundedRowMatrix J) :
    D ∈ periodicLimitSubspace N J ↔
      ∀ s : Fin N, ∃ t : lp (fun _ : J ↦ ℂ) 2,
        Filter.Tendsto (fun k : ℕ ↦ D (N * k + s.1)) Filter.atTop (nhds t) :=
  Iff.rfl

/-- The unique $\ell^2(J)$-limit of the $s$-th residue row subsequence $k \mapsto D(N k + s)$ for
`D : periodicLimitSubspace N J`. -/
noncomputable def residueLimit {N : ℕ} {J : Type*}
    (D : periodicLimitSubspace N J) (s : Fin N) : lp (fun _ : J ↦ ℂ) 2 :=
  (D.2 s).choose

theorem tendsto_residueLimit {N : ℕ} {J : Type*}
    (D : periodicLimitSubspace N J) (s : Fin N) :
    Filter.Tendsto (fun k : ℕ ↦ D.1 (N * k + s.1)) Filter.atTop (nhds (residueLimit D s)) :=
  (D.2 s).choose_spec

theorem residueLimit_unique {N : ℕ} {J : Type*}
    (D : periodicLimitSubspace N J) (s : Fin N) {t : lp (fun _ : J ↦ ℂ) 2}
    (ht : Filter.Tendsto (fun k : ℕ ↦ D.1 (N * k + s.1)) Filter.atTop (nhds t)) :
    residueLimit D s = t :=
  tendsto_nhds_unique (tendsto_residueLimit D s) ht

theorem norm_residueLimit_le {N : ℕ} {J : Type*}
    (D : periodicLimitSubspace N J) (s : Fin N) :
    ‖residueLimit D s‖ ≤ ‖D‖ :=
  le_of_tendsto_of_tendsto (tendsto_residueLimit D s).norm tendsto_const_nhds
    (Eventually.of_forall fun k ↦ boundedRowMatrix_row_norm_le D.1 (N * k + s.1))

@[simp]
theorem residueLimit_zero {N : ℕ} {J : Type*} (s : Fin N) :
    residueLimit (0 : periodicLimitSubspace N J) s = 0 :=
  residueLimit_unique (0 : periodicLimitSubspace N J) s tendsto_const_nhds

@[simp]
theorem residueLimit_add {N : ℕ} {J : Type*}
    (D₁ D₂ : periodicLimitSubspace N J) (s : Fin N) :
    residueLimit (D₁ + D₂) s = residueLimit D₁ s + residueLimit D₂ s :=
  residueLimit_unique (D₁ + D₂) s ((tendsto_residueLimit D₁ s).add (tendsto_residueLimit D₂ s))

@[simp]
theorem residueLimit_smul {N : ℕ} {J : Type*}
    (c : ℂ) (D : periodicLimitSubspace N J) (s : Fin N) :
    residueLimit (c • D) s = c • residueLimit D s :=
  residueLimit_unique (c • D) s ((tendsto_residueLimit D s).const_smul c)

/-! ### Closedness and completeness of $\mathcal{M}_N$ -/

private lemma cauchySeq_residueLimit_of_tendsto {N : ℕ} {J : Type*}
    {u : ℕ → BoundedRowMatrix J} (hu : ∀ n : ℕ, u n ∈ periodicLimitSubspace N J)
    {D : BoundedRowMatrix J} (hlim : Filter.Tendsto u Filter.atTop (nhds D)) (s : Fin N) :
    CauchySeq (fun n : ℕ ↦ residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨I, hI⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 3) hε3
  refine ⟨I, fun m hm n hn ↦ ?_⟩
  let tm := residueLimit (⟨u m, hu m⟩ : periodicLimitSubspace N J) s
  let tn := residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s
  obtain ⟨Km, hKm⟩ := Metric.tendsto_atTop.mp
    (tendsto_residueLimit (⟨u m, hu m⟩ : periodicLimitSubspace N J) s) (ε / 3) hε3
  obtain ⟨Kn, hKn⟩ := Metric.tendsto_atTop.mp
    (tendsto_residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s) (ε / 3) hε3
  let k := max Km Kn
  have h1 : dist tm (u m (N * k + s.1)) < ε / 3 := by
    rw [dist_comm]
    exact hKm k (le_max_left _ _)
  have h2 : dist (u m (N * k + s.1)) (u n (N * k + s.1)) < ε / 3 := by
    rw [dist_eq_norm]
    change ‖(u m - u n) (N * k + s.1)‖ < ε / 3
    exact (boundedRowMatrix_row_norm_le (u m - u n) (N * k + s.1)).trans_lt
      (by simpa [dist_eq_norm] using hI m hm n hn)
  have h3 : dist (u n (N * k + s.1)) tn < ε / 3 := hKn k (le_max_right _ _)
  calc
    dist tm tn ≤ dist tm (u m (N * k + s.1)) + dist (u m (N * k + s.1)) tn :=
      dist_triangle _ _ _
    _ ≤ dist tm (u m (N * k + s.1)) +
          (dist (u m (N * k + s.1)) (u n (N * k + s.1)) + dist (u n (N * k + s.1)) tn) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma tendsto_row_of_tendsto_residueLimit {N : ℕ} {J : Type*}
    {u : ℕ → BoundedRowMatrix J} (hu : ∀ n : ℕ, u n ∈ periodicLimitSubspace N J)
    {D : BoundedRowMatrix J} (hlim : Filter.Tendsto u Filter.atTop (nhds D)) (s : Fin N)
    {t : lp (fun _ : J ↦ ℂ) 2}
    (ht : Filter.Tendsto
      (fun n : ℕ ↦ residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s)
      Filter.atTop (nhds t)) :
    Filter.Tendsto (fun k : ℕ ↦ D (N * k + s.1)) Filter.atTop (nhds t) := by
  rw [Metric.tendsto_atTop] at hlim ht ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N₁, hN₁⟩ := hlim (ε / 3) hε3
  obtain ⟨N₂, hN₂⟩ := ht (ε / 3) hε3
  let n := max N₁ N₂
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
    (tendsto_residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s) (ε / 3) hε3
  refine ⟨K, fun k hk ↦ ?_⟩
  let tn := residueLimit (⟨u n, hu n⟩ : periodicLimitSubspace N J) s
  have h1 : dist (D (N * k + s.1)) (u n (N * k + s.1)) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    change ‖(u n - D) (N * k + s.1)‖ < ε / 3
    exact (boundedRowMatrix_row_norm_le (u n - D) (N * k + s.1)).trans_lt
      (by simpa [dist_eq_norm] using hN₁ n (le_max_left _ _))
  have h2 : dist (u n (N * k + s.1)) tn < ε / 3 := hK k hk
  have h3 : dist tn t < ε / 3 := hN₂ n (le_max_right _ _)
  calc
    dist (D (N * k + s.1)) t
      ≤ dist (D (N * k + s.1)) (u n (N * k + s.1)) + dist (u n (N * k + s.1)) t :=
        dist_triangle _ _ _
    _ ≤ dist (D (N * k + s.1)) (u n (N * k + s.1)) +
          (dist (u n (N * k + s.1)) tn + dist tn t) := by
        gcongr
        exact dist_triangle _ _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- The periodic-limit subspace $\mathcal{M}_N$ is closed in $\mathcal{B}(\ell^2, \ell^\infty)$. -/
theorem isClosed_periodicLimitSubspace (N : ℕ) (J : Type*) :
    IsClosed (periodicLimitSubspace N J : Set (BoundedRowMatrix J)) := by
  refine IsSeqClosed.isClosed fun u D hu hlim ↦ ?_
  intro s
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_residueLimit_of_tendsto hu hlim s)
  exact ⟨t, tendsto_row_of_tendsto_residueLimit hu hlim s ht⟩

/-- As a closed subspace of the Banach space $\mathcal{B}(\ell^2, \ell^\infty)$,
`periodicLimitSubspace N J` is complete. -/
instance instCompleteSpacePeriodicLimitSubspace (N : ℕ) (J : Type*) :
    CompleteSpace (periodicLimitSubspace N J) :=
  (isClosed_periodicLimitSubspace N J).completeSpace_coe

/-! ### Bessel synthesis and the asymptotic operator on $\mathcal{M}_N$ -/

private lemma besselSynthesis_finset_norm_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f : J → H} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x : H, Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : lp (fun _ : J ↦ ℂ) 2) (F : Finset J) :
    ‖∑ j ∈ F, c j • f j‖ ≤ Real.sqrt B * ‖c‖ := by
  set y : H := ∑ j ∈ F, c j • f j
  by_cases hy : y = 0
  · simp only [hy, norm_zero]
    positivity
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hinner : ⟪y, y⟫_ℂ = ∑ j ∈ F, starRingEnd ℂ (c j) * ⟪f j, y⟫_ℂ := by
    simp only [y, sum_inner, inner_smul_left]
  have hsq : ‖y‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ * ‖⟪f j, y⟫_ℂ‖ := by
    have hnorm_inner : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K]
    calc
      ‖y‖ ^ 2 = ‖⟪y, y⟫_ℂ‖ := hnorm_inner.symm
      _ ≤ ∑ j ∈ F, ‖starRingEnd ℂ (c j) * ⟪f j, y⟫_ℂ‖ := by
        rw [hinner]
        exact norm_sum_le _ _
      _ = ∑ j ∈ F, ‖c j‖ * ‖⟪f j, y⟫_ℂ‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, RingHomIsometric.norm_map]
  have hcs : ∑ j ∈ F, ‖c j‖ * ‖⟪f j, y⟫_ℂ‖ ≤
      Real.sqrt (∑ j ∈ F, ‖c j‖ ^ 2) * Real.sqrt (∑ j ∈ F, ‖⟪f j, y⟫_ℂ‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt F (fun j ↦ ‖c j‖) (fun j ↦ ‖⟪f j, y⟫_ℂ‖)
  have hc_le : ∑ j ∈ F, ‖c j‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c F
    simpa only [h2, Real.rpow_two] using h
  have hf_le : ∑ j ∈ F, ‖⟪f j, y⟫_ℂ‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
    ((hf y).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans (hf y).2
  have hprod : ‖y‖ ^ 2 ≤ ‖c‖ * (Real.sqrt B * ‖y‖) := by
    calc
      ‖y‖ ^ 2 ≤ Real.sqrt (∑ j ∈ F, ‖c j‖ ^ 2) * Real.sqrt (∑ j ∈ F, ‖⟪f j, y⟫_ℂ‖ ^ 2) :=
        hsq.trans hcs
      _ ≤ Real.sqrt (‖c‖ ^ 2) * Real.sqrt (B * ‖y‖ ^ 2) := by
        gcongr
      _ = ‖c‖ * (Real.sqrt B * ‖y‖) := by
        rw [Real.sqrt_sq (norm_nonneg c), Real.sqrt_mul hB.le, Real.sqrt_sq (norm_nonneg y)]
  have hprod' : ‖y‖ * ‖y‖ ≤ (Real.sqrt B * ‖c‖) * ‖y‖ := by
    calc
      ‖y‖ * ‖y‖ = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ ≤ ‖c‖ * (Real.sqrt B * ‖y‖) := hprod
      _ = (Real.sqrt B * ‖c‖) * ‖y‖ := by ring
  exact le_of_mul_le_mul_right hprod' hy_pos

private lemma exists_lpRestrictFinset {J : Type*} (c : lp (fun _ : J ↦ ℂ) 2) (F : Finset J) :
    ∃ cF : lp (fun _ : J ↦ ℂ) 2,
      (∀ j ∈ F, cF j = c j) ∧ ‖cF‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := by
  classical
  let cF : lp (fun _ : J ↦ ℂ) 2 := ∑ j ∈ F, lp.single (E := fun _ : J ↦ ℂ) 2 j (c j)
  have hval (j : J) : cF j = if j ∈ F then c j else 0 := by
    change (∑ i ∈ F, lp.single (E := fun _ : J ↦ ℂ) 2 i (c i)) j = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.single_apply, Pi.single_apply]
    by_cases hj : j ∈ F
    · simp [hj]
    · simp [hj]
  refine ⟨cF, fun j hj ↦ by simp [hval j, hj], ?_⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) cF
  rw [h2] at hnorm
  simp only [Real.rpow_two] at hnorm
  rw [hnorm, tsum_eq_sum (s := F) fun j hj ↦ by simp [hval j, hj]]
  exact (Finset.sum_congr rfl fun j hj ↦ by simp [hval j, hj]).le

/-- Unconditional summability of the Bessel synthesis series `∑' j, c j • f j` for `c ∈ ℓ²(J)`. -/
theorem besselSynthesis_summable {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : J → H} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x : H, Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : lp (fun _ : J ↦ ℂ) 2) :
    Summable (fun j : J ↦ c j • f j) := by
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
  intro ε hε
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hc_sum : Summable (fun j : J ↦ ‖c j‖ ^ 2) := by
    have h := (lp.memℓp c).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [h2, Real.rpow_two] using h
  let δ : ℝ := ε / (Real.sqrt B + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨F₀, hF₀⟩ := cauchySeq_finset_iff_vanishing_norm.mp
    (summable_iff_cauchySeq_finset.mp hc_sum) (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨F₀, fun F hF ↦ ?_⟩
  obtain ⟨cF, hcF_eq, hcF_norm⟩ := exists_lpRestrictFinset c F
  have hsum_eq : ∑ j ∈ F, c j • f j = ∑ j ∈ F, cF j • f j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hcF_eq j hj]
  have hnorm_cF : ‖cF‖ ≤ δ := by
    have hsq : ‖cF‖ ^ 2 ≤ δ ^ 2 := by
      calc
        ‖cF‖ ^ 2 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := hcF_norm
        _ = ‖∑ j ∈ F, ‖c j‖ ^ 2‖ :=
          (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        _ ≤ δ ^ 2 := (hF₀ F hF).le
    nlinarith [norm_nonneg cF]
  calc
    ‖∑ j ∈ F, c j • f j‖ = ‖∑ j ∈ F, cF j • f j‖ := by rw [hsum_eq]
    _ ≤ Real.sqrt B * ‖cF‖ :=
      besselSynthesis_finset_norm_le hB hf cF F
    _ ≤ Real.sqrt B * δ := by gcongr
    _ < (Real.sqrt B + 1) * δ := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Boundedness of the Bessel synthesis operator `c ↦ ∑' j, c j • f j` from `ℓ²(J)` to `H`. -/
theorem besselSynthesis_norm_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : J → H} {B : ℝ} (hB : 0 < B)
    (hf : ∀ x : H, Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : lp (fun _ : J ↦ ℂ) 2) :
    ‖∑' j : J, c j • f j‖ ≤ Real.sqrt B * ‖c‖ := by
  exact le_of_tendsto_of_tendsto (besselSynthesis_summable hB hf c).hasSum.norm tendsto_const_nhds
    (Eventually.of_forall fun F ↦ besselSynthesis_finset_norm_le hB hf c F)

/-- The continuous linear synthesis operator `ℓ²(J) →L[ℂ] H` associated with a Bessel family
`f : J → H`. -/
noncomputable def besselSynthesisCLM {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : J → H)
    (hf : ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    lp (fun _ : J ↦ ℂ) 2 →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' j : J, c j • f j
      map_add' := fun c₁ c₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (besselSynthesis_summable hf.choose_spec.1 hf.choose_spec.2 c₁).tsum_add
          (besselSynthesis_summable hf.choose_spec.1 hf.choose_spec.2 c₂)
      map_smul' := fun a c ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
        exact (besselSynthesis_summable hf.choose_spec.1 hf.choose_spec.2 c).tsum_const_smul a }
    (Real.sqrt hf.choose) (besselSynthesis_norm_le hf.choose_spec.1 hf.choose_spec.2)

@[simp, grind =]
theorem besselSynthesisCLM_apply {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : J → H)
    (hf : ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : lp (fun _ : J ↦ ℂ) 2) :
    besselSynthesisCLM f hf c = ∑' j : J, c j • f j :=
  rfl

theorem norm_besselSynthesisCLM_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : J → H)
    (hf : ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪f j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪f j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ‖besselSynthesisCLM f hf‖ ≤ Real.sqrt hf.choose :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The asymptotic Bessel synthesis operator $Q : \mathcal{M}_N \to_L \mathcal{H}^N$ sending
`D : periodicLimitSubspace N J` to `(s ↦ ∑' j, (lim_{k → ∞} D(N k + s))_j • g s j)`. -/
noncomputable def limitSynthesisOp {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : ℕ) (g : Fin N → J → H)
    (hg : ∀ s : Fin N, ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪g s j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g s j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    periodicLimitSubspace N J →L[ℂ] PiLp 2 (fun _ : Fin N ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ WithLp.toLp 2 fun s : Fin N ↦
        besselSynthesisCLM (g s) (hg s) (residueLimit D s)
      map_add' := fun D₁ D₂ ↦ by
        ext s
        simp only [PiLp.add_apply, residueLimit_add, map_add]
      map_smul' := fun c D ↦ by
        ext s
        simp only [PiLp.smul_apply, residueLimit_smul, map_smul, RingHom.id_apply] }
    (Real.sqrt (∑ s : Fin N, (hg s).choose)) fun D ↦ by
      change ‖WithLp.toLp 2 (fun s : Fin N ↦
        besselSynthesisCLM (g s) (hg s) (residueLimit D s))‖ ≤
        Real.sqrt (∑ s : Fin N, (hg s).choose) * ‖D‖
      have hsum_nonneg : 0 ≤ ∑ s : Fin N, (hg s).choose :=
        Finset.sum_nonneg fun s _ ↦ (hg s).choose_spec.1.le
      have hsq : ‖WithLp.toLp 2 (fun s : Fin N ↦
          besselSynthesisCLM (g s) (hg s) (residueLimit D s))‖ ^ 2 ≤
          (∑ s : Fin N, (hg s).choose) * ‖D‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hcomp : ‖besselSynthesisCLM (g s) (hg s) (residueLimit D s)‖ ≤
            Real.sqrt (hg s).choose * ‖D‖ := by
          calc
            ‖besselSynthesisCLM (g s) (hg s) (residueLimit D s)‖
              ≤ ‖besselSynthesisCLM (g s) (hg s)‖ * ‖residueLimit D s‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ Real.sqrt (hg s).choose * ‖D‖ := by
              gcongr
              · exact norm_besselSynthesisCLM_le (g s) (hg s)
              · exact norm_residueLimit_le D s
        calc
          ‖besselSynthesisCLM (g s) (hg s) (residueLimit D s)‖ ^ 2
            ≤ (Real.sqrt (hg s).choose * ‖D‖) ^ 2 := by gcongr
          _ = (hg s).choose * ‖D‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hg s).choose_spec.1.le]
      have hsq' : ‖WithLp.toLp 2 (fun s : Fin N ↦
          besselSynthesisCLM (g s) (hg s) (residueLimit D s))‖ ^ 2 ≤
          (Real.sqrt (∑ s : Fin N, (hg s).choose) * ‖D‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nonneg]
        exact hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun s : Fin N ↦
          besselSynthesisCLM (g s) (hg s) (residueLimit D s))),
        mul_nonneg (Real.sqrt_nonneg (∑ s : Fin N, (hg s).choose)) (norm_nonneg D)]

@[simp, grind =]
theorem limitSynthesisOp_apply {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : ℕ) (g : Fin N → J → H)
    (hg : ∀ s : Fin N, ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪g s j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g s j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (D : periodicLimitSubspace N J) (s : Fin N) :
    limitSynthesisOp N g hg D s = ∑' j : J, residueLimit D s j • g s j :=
  rfl

theorem norm_limitSynthesisOp_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : ℕ) (g : Fin N → J → H)
    (hg : ∀ s : Fin N, ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪g s j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g s j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ‖limitSynthesisOp N g hg‖ ≤ Real.sqrt (∑ s : Fin N, (hg s).choose) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- For every `D : periodicLimitSubspace N J` and `s : Fin N`, the $s$-th coordinate of
`limitSynthesisOp N g hg D` is the limit as `k → ∞` of `∑' j, D(N k + s)_j • g s j`. -/
theorem tendsto_limitSynthesisOp_coord {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : ℕ) (g : Fin N → J → H)
    (hg : ∀ s : Fin N, ∃ B : ℝ, 0 < B ∧ ∀ x : H,
      Summable (fun j ↦ ‖⟪g s j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g s j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (D : periodicLimitSubspace N J) (s : Fin N) :
    Filter.Tendsto (fun k : ℕ ↦ ∑' j : J, D.1 (N * k + s.1) j • g s j) Filter.atTop
      (nhds (limitSynthesisOp N g hg D s)) :=
  ((besselSynthesisCLM (g s) (hg s)).continuous.tendsto (residueLimit D s)).comp
    (tendsto_residueLimit D s)

end Papers.arxiv_2408_06934
