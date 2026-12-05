module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.BasicNotations
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Singular Sequences, Elimination Lemma, and Two-Colored Diagram Rules

This module formalizes Sections 3.2 and 3.3 of Xiang Yu and
Shuqiang Zhu, *Two Colored Diagrams for Central Configurations of the Planar Five-vortex Problem*
(`arXiv:2411.09715`):

* **Definition 3.3** (Singular sequence, lines 321–334) and the sequential compactness extraction
  theorem showing every unbounded sequence of complex normalized central configurations admits a
  singular subsequence.
* **Lemma 3.4** (`\label{Eliminationtheory}`, Albouy–Kaloshin elimination lemma, lines 337–341):
  for any closed algebraic subset $\mathcal{X} \subseteq \mathbb{C}^m$ and polynomial
  $f : \mathbb{C}^m \to \mathbb{C}$, the image $f(\mathcal{X}) \subseteq \mathbb{C}$ is either
  finite or cofinite (dominating), proved from Chevalley's theorem and Hilbert's Nullstellensatz.
* Asymptotic comparison relations $\sim$, $\prec$, $\preceq$, $\approx$ (line 355), scale parameter
  $\epsilon_n = \|\mathcal{Z}^{(n)}\|^{-1/2} \to 0$, and the combinatorial carrier
  `TwoColoredDiagram N`.
* Convergence dichotomies (`asympApprox_invEpsSq_iff_lim_ne_zero`, `eq_zLim`, `eq_wLim`,
  `isZClose_iff_zLim_eq`, `not_isZClose_iff_asympApprox_zDiff`) and combinatorial diagram
  predicates (`TwoColoredDiagram`, `SingularSequence.diagram`, `IsZClose`, `IsMaximalZStroke`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open Filter Topology PrimeSpectrum
open scoped BigOperators ComplexConjugate Polynomial

/-- Pointwise limit of a finite sum of complex sequences along `atTop`. -/
theorem tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℂ} {v : ι → ℂ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (nhds (v i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (nhds (∑ i ∈ s, v i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add (ih (Finset.forall_of_forall_cons hg))

/-! ### Component vectors of $(\mathcal{Z}, \mathcal{W}) \in \mathbb{C}^{2\mathfrak{N}}$ -/

/-- Strictly ordered index pairs $\{(j, k) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N : j < k\}$. -/
abbrev UpperPair (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 < p.2}

/-- Index type for the $\mathfrak{N} = N(N+1)/2$ components of $\mathcal{Z}$ (and $\mathcal{W}$):
`Sum.inl n` indexes $z_n$ and `Sum.inr ⟨(j, k), h⟩` indexes $Z_{jk}$ ($j < k$). -/
abbrev ExtendedIndex (N : ℕ) : Type :=
  Fin N ⊕ UpperPair N

/-- Vector $\mathcal{Z} \in \mathbb{C}^{\mathfrak{N}}$ associated to `Q : ExtendedConfig N`. -/
def ExtendedConfig.vecZ {N : ℕ} (Q : ExtendedConfig N) : ExtendedIndex N → ℂ
  | Sum.inl n => Q.z n
  | Sum.inr p => Q.Z p.1.1 p.1.2

/-- Vector $\mathcal{W} \in \mathbb{C}^{\mathfrak{N}}$ associated to `Q : ExtendedConfig N`. -/
def ExtendedConfig.vecW {N : ℕ} (Q : ExtendedConfig N) : ExtendedIndex N → ℂ
  | Sum.inl n => Q.w n
  | Sum.inr p => Q.W p.1.1 p.1.2

@[simp]
theorem ExtendedConfig.vecZ_inl {N : ℕ} (Q : ExtendedConfig N) (n : Fin N) :
    Q.vecZ (Sum.inl n) = Q.z n := rfl

@[simp]
theorem ExtendedConfig.vecZ_inr {N : ℕ} (Q : ExtendedConfig N) (p : UpperPair N) :
    Q.vecZ (Sum.inr p) = Q.Z p.1.1 p.1.2 := rfl

@[simp]
theorem ExtendedConfig.vecW_inl {N : ℕ} (Q : ExtendedConfig N) (n : Fin N) :
    Q.vecW (Sum.inl n) = Q.w n := rfl

@[simp]
theorem ExtendedConfig.vecW_inr {N : ℕ} (Q : ExtendedConfig N) (p : UpperPair N) :
    Q.vecW (Sum.inr p) = Q.W p.1.1 p.1.2 := rfl

@[simp]
theorem ExtendedConfig.swapZW_vecZ {N : ℕ} (Q : ExtendedConfig N) :
    Q.swapZW.vecZ = Q.vecW := by
  ext idx; cases idx <;> rfl

@[simp]
theorem ExtendedConfig.swapZW_vecW {N : ℕ} (Q : ExtendedConfig N) :
    Q.swapZW.vecW = Q.vecZ := by
  ext idx; cases idx <;> rfl

/-- The `Pi` sup-norm of `Q.vecZ` agrees identically with `Q.normZ`. -/
theorem ExtendedConfig.norm_vecZ_eq_normZ {N : ℕ} (Q : ExtendedConfig N) :
    ‖Q.vecZ‖ = Q.normZ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg Q.normZ_nonneg]
    rintro (n | ⟨⟨j, k⟩, hjk⟩)
    · exact Q.norm_z_le_normZ n
    · exact Q.norm_Z_le_normZ_of_lt hjk
  · exact Q.normZ_le_of_forall (norm_nonneg Q.vecZ)
      (fun n ↦ norm_le_pi_norm Q.vecZ (Sum.inl n))
      (fun j k hjk ↦ norm_le_pi_norm Q.vecZ (Sum.inr ⟨(j, k), hjk⟩))

/-- The `Pi` sup-norm of `Q.vecW` agrees identically with `Q.normW`. -/
theorem ExtendedConfig.norm_vecW_eq_normW {N : ℕ} (Q : ExtendedConfig N) :
    ‖Q.vecW‖ = Q.normW := by
  rw [← Q.swapZW_vecZ, Q.swapZW.norm_vecZ_eq_normZ]; rfl

/-- When $N \ge 1$, some index in `ExtendedIndex N` achieves `‖Q.vecZ idx‖ = Q.normZ`. -/
theorem ExtendedConfig.exists_maxIdxZ {N : ℕ} [NeZero N] (Q : ExtendedConfig N) :
    ∃ idx : ExtendedIndex N, ‖Q.vecZ idx‖ = Q.normZ := by
  have hne : (Finset.univ : Finset (ExtendedIndex N)).Nonempty :=
    ⟨Sum.inl ⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  obtain ⟨idx, _, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖Q.vecZ i‖)
  refine ⟨idx, ?_⟩
  rw [← Q.norm_vecZ_eq_normZ]
  apply le_antisymm (norm_le_pi_norm Q.vecZ idx)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (Q.vecZ idx))]
  intro i
  rw [← hmax]
  exact Finset.le_sup' (fun j ↦ ‖Q.vecZ j‖) (Finset.mem_univ i)

/-! ### Definition 3.3: Singular sequences and sequential extraction (Section 3.2) -/

/-- **Definition 3.3** (Singular sequence, lines 321–334): A sequence $\mathcal{Q}^{(n)}$ of
solutions of System (6) with normalization $\|\mathcal{Z}^{(n)}\| = \|\mathcal{W}^{(n)}\| \to
\infty$, fixed maximal component indices for $\mathcal{Z}^{(n)}$ and $\mathcal{W}^{(n)}$, and
convergent unit-rescaled vectors $\mathcal{Z}^{(n)} / \|\mathcal{Z}^{(n)}\| \to \mathcal{Z}^*$ and
$\mathcal{W}^{(n)} / \|\mathcal{W}^{(n)}\| \to \mathcal{W}^*$. -/
structure SingularSequence {N : ℕ} (Γ : Fin N → ℝ) (Λ : ℂ) where
  /-- Underlying sequence $\mathcal{Q}^{(n)}$ of extended configurations. -/
  seq : ℕ → ExtendedConfig N
  /-- Every term solves System (6) with $\|\mathcal{Z}^{(n)}\| = \|\mathcal{W}^{(n)}\|$. -/
  isMaxNorm : ∀ n : ℕ, IsMaxNormComplexCC Γ Λ (seq n)
  /-- Strictly positive norm $\|\mathcal{Z}^{(n)}\| > 0$ at every step. -/
  normZ_pos : ∀ n : ℕ, 0 < (seq n).normZ
  /-- Divergence $\|\mathcal{Z}^{(n)}\| \to +\infty$. -/
  tendsto_normZ : Tendsto (fun n ↦ (seq n).normZ) atTop atTop
  /-- Fixed maximal component index of $\mathcal{Z}^{(n)}$. -/
  maxIdxZ : ExtendedIndex N
  /-- Attainment of $\|\mathcal{Z}^{(n)}\|$ at `maxIdxZ`. -/
  norm_maxIdxZ : ∀ n : ℕ, ‖(seq n).vecZ maxIdxZ‖ = (seq n).normZ
  /-- Limit unit vector $\mathcal{Z}^* = \lim \mathcal{Z}^{(n)} / \|\mathcal{Z}^{(n)}\|$. -/
  limZ : ExtendedIndex N → ℂ
  /-- Convergence of $\mathcal{Z}^{(n)} / \|\mathcal{Z}^{(n)}\|$ to `limZ`. -/
  tendsto_unitZ : Tendsto (fun n ↦ ((seq n).normZ)⁻¹ • (seq n).vecZ) atTop (nhds limZ)
  /-- Fixed maximal component index of $\mathcal{W}^{(n)}$. -/
  maxIdxW : ExtendedIndex N
  /-- Attainment of $\|\mathcal{W}^{(n)}\|$ at `maxIdxW`. -/
  norm_maxIdxW : ∀ n : ℕ, ‖(seq n).vecW maxIdxW‖ = (seq n).normW
  /-- Limit unit vector $\mathcal{W}^* = \lim \mathcal{W}^{(n)} / \|\mathcal{W}^{(n)}\|$. -/
  limW : ExtendedIndex N → ℂ
  /-- Convergence of $\mathcal{W}^{(n)} / \|\mathcal{W}^{(n)}\|$ to `limW`. -/
  tendsto_unitW : Tendsto (fun n ↦ ((seq n).normW)⁻¹ • (seq n).vecW) atTop (nhds limW)

/-- Every term of a singular sequence solves `IsExtendedSolution Γ Λ`. -/
theorem SingularSequence.sol {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : IsExtendedSolution Γ Λ (S.seq n) :=
  (S.isMaxNorm n).1

/-- Equality $\|\mathcal{Z}^{(n)}\| = \|\mathcal{W}^{(n)}\|$ along a singular sequence. -/
theorem SingularSequence.normZ_eq_normW {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : (S.seq n).normZ = (S.seq n).normW :=
  (S.isMaxNorm n).2

/-- Strictly positive norm $\|\mathcal{W}^{(n)}\| > 0$ at every step. -/
theorem SingularSequence.normW_pos {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : 0 < (S.seq n).normW :=
  S.normZ_eq_normW n ▸ S.normZ_pos n

/-- Passing to any strictly increasing subsequence preserves `SingularSequence` with the same
limits `limZ` and `limW`. -/
def SingularSequence.subseq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SingularSequence Γ Λ where
  seq n := S.seq (φ n)
  isMaxNorm n := S.isMaxNorm (φ n)
  normZ_pos n := S.normZ_pos (φ n)
  tendsto_normZ := S.tendsto_normZ.comp hφ.tendsto_atTop
  maxIdxZ := S.maxIdxZ
  norm_maxIdxZ n := S.norm_maxIdxZ (φ n)
  limZ := S.limZ
  tendsto_unitZ := S.tendsto_unitZ.comp hφ.tendsto_atTop
  maxIdxW := S.maxIdxW
  norm_maxIdxW n := S.norm_maxIdxW (φ n)
  limW := S.limW
  tendsto_unitW := S.tendsto_unitW.comp hφ.tendsto_atTop

/-- Symmetry of singular sequences under switching $z \leftrightarrow w$ and
$\Lambda \leftrightarrow \overline{\Lambda}$ (Section 3.3, line 411). -/
def SingularSequence.swapZW {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : SingularSequence Γ (conj Λ) where
  seq n := (S.seq n).swapZW
  isMaxNorm n := ⟨(S.sol n).swapZW, (S.normZ_eq_normW n).symm⟩
  normZ_pos n := S.normW_pos n
  tendsto_normZ := by
    have heq : (fun n ↦ ((S.seq n).swapZW).normZ) = fun n ↦ (S.seq n).normZ :=
      funext fun n ↦ (S.normZ_eq_normW n).symm
    rw [heq]; exact S.tendsto_normZ
  maxIdxZ := S.maxIdxW
  norm_maxIdxZ n := by simpa using S.norm_maxIdxW n
  limZ := S.limW
  tendsto_unitZ := by simpa using S.tendsto_unitW
  maxIdxW := S.maxIdxZ
  norm_maxIdxW n := by simpa using S.norm_maxIdxZ n
  limW := S.limZ
  tendsto_unitW := by simpa using S.tendsto_unitZ

/-- Unit-norm property $\|`limZ`\| = 1$ at `maxIdxZ`: `‖S.limZ S.maxIdxZ‖ = 1`. -/
theorem SingularSequence.norm_limZ_maxIdxZ {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : ‖S.limZ S.maxIdxZ‖ = 1 := by
  have hproj : Tendsto (fun n ↦ ‖(((S.seq n).normZ)⁻¹ • (S.seq n).vecZ) S.maxIdxZ‖)
      atTop (nhds ‖S.limZ S.maxIdxZ‖) :=
    ((continuous_apply S.maxIdxZ).tendsto S.limZ).comp S.tendsto_unitZ |>.norm
  have hconst : (fun n ↦ ‖(((S.seq n).normZ)⁻¹ • (S.seq n).vecZ) S.maxIdxZ‖) = fun _ ↦ (1 : ℝ) := by
    ext n
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (S.normZ_pos n), S.norm_maxIdxZ n, inv_mul_cancel₀ (S.normZ_pos n).ne']
  rw [hconst] at hproj
  exact tendsto_nhds_unique hproj tendsto_const_nhds

/-- Unit-norm property `‖S.limW S.maxIdxW‖ = 1`. -/
theorem SingularSequence.norm_limW_maxIdxW {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : ‖S.limW S.maxIdxW‖ = 1 :=
  S.swapZW.norm_limZ_maxIdxZ

/-- Helper: from any infinite subset of `ℕ`, construct a strictly increasing enumeration `ℕ → ℕ`. -/
private theorem exists_strictMono_of_infinite {s : Set ℕ} (hs : s.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ s := by
  choose nxt hnxt_mem hnxt_gt using fun m : ℕ ↦ hs.exists_gt m
  let n₀ := Classical.choose hs.nonempty
  have hn₀ : n₀ ∈ s := Classical.choose_spec hs.nonempty
  let φ : ℕ → ℕ := fun k ↦ Nat.rec n₀ (fun _ prev ↦ nxt prev) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hn₀
  | succ j => exact hnxt_mem (φ j)

/-- **Singular sequence extraction theorem** (Section 3.2, lines 321–334): Every sequence
$\mathcal{Q}^{(n)}$ of max-norm complex normalized central configurations ($N \ge 2$) whose
$\mathcal{Z}^{(n)}$-norms are unbounded admits a strictly increasing subsequence that forms a
`SingularSequence Γ Λ`. -/
theorem exists_singularSequence_of_unbounded {N : ℕ} (hN : 2 ≤ N) {Γ : Fin N → ℝ} {Λ : ℂ}
    (Q : ℕ → ExtendedConfig N)
    (hSol : ∀ n, IsMaxNormComplexCC Γ Λ (Q n))
    (hUnb : ∀ M : ℝ, ∃ n : ℕ, M < (Q n).normZ) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ Nonempty (SingularSequence Γ Λ) ∧
      ∃ S : SingularSequence Γ Λ, S.seq = Q ∘ φ := by
  have : NeZero N := ⟨by omega⟩
  -- Step 0: extract φ₀ with (Q (φ₀ n)).normZ → +∞
  have hstep0 : ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ Tendsto (fun n ↦ (Q (φ₀ n)).normZ) atTop atTop := by
    have hex' : ∀ k m : ℕ, ∃ n : ℕ, m < n ∧ (k : ℝ) < (Q n).normZ := by
      intro k m
      have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      let M := max (k : ℝ) ((Finset.range (m + 1)).sup' hne fun i ↦ (Q i).normZ)
      obtain ⟨n, hn⟩ := hUnb M
      refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
      by_contra hle
      have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hbound : (Q n).normZ ≤ M :=
        le_trans (Finset.le_sup' (fun i ↦ (Q i).normZ) hmem) (le_max_right _ _)
      linarith
    choose nxt hnxt_gt hnxt_val using hex'
    let φ₀ : ℕ → ℕ := fun k ↦
      Nat.rec (Classical.choose (hUnb 0)) (fun j prev ↦ nxt (j + 1) prev) k
    have hmono : StrictMono φ₀ := strictMono_nat_of_lt_succ fun k ↦ hnxt_gt (k + 1) (φ₀ k)
    refine ⟨φ₀, hmono, tendsto_atTop.mpr fun B ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt B
    refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
    cases k with
    | zero => omega
    | succ j =>
      have hj : (K : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ j + 1)
      exact le_of_lt (lt_trans hK (lt_of_le_of_lt hj (hnxt_val (j + 1) (φ₀ j))))
  obtain ⟨φ₀, hφ₀, htend0⟩ := hstep0
  -- Step 1: fix maximal component of Z via pigeonhole on finite `ExtendedIndex N`
  let Q₀ := fun n ↦ Q (φ₀ n)
  choose idxZ_fn hidxZ_fn using fun n ↦ (Q₀ n).exists_maxIdxZ
  obtain ⟨idxZ, hinf1⟩ := Finite.exists_infinite_fiber idxZ_fn
  obtain ⟨φ₁, hφ₁, hmem1⟩ := exists_strictMono_of_infinite (Set.infinite_coe_iff.mp hinf1)
  -- Step 2: extract convergent subsequence of unit Z-vectors on compact unit sphere
  let Q₁ := fun n ↦ Q₀ (φ₁ n)
  let uZ : ℕ → ExtendedIndex N → ℂ := fun n ↦ ((Q₁ n).normZ)⁻¹ • (Q₁ n).vecZ
  have huZ_mem : ∀ n, uZ n ∈ Metric.sphere (0 : ExtendedIndex N → ℂ) 1 := by
    intro n
    have hpos : 0 < (Q₁ n).normZ := (hSol (φ₀ (φ₁ n))).1.normZ_pos hN
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      (Q₁ n).norm_vecZ_eq_normZ, inv_mul_cancel₀ hpos.ne']
  obtain ⟨limZ, _, φ₂, hφ₂, hconvZ⟩ :=
    (isCompact_sphere (0 : ExtendedIndex N → ℂ) 1).tendsto_subseq huZ_mem
  -- Step 3: fix maximal component of W via pigeonhole
  let Q₂ := fun n ↦ Q₁ (φ₂ n)
  choose idxW_fn hidxW_fn using fun n ↦ ((Q₂ n).swapZW).exists_maxIdxZ
  obtain ⟨idxW, hinf3⟩ := Finite.exists_infinite_fiber idxW_fn
  obtain ⟨φ₃, hφ₃, hmem3⟩ := exists_strictMono_of_infinite (Set.infinite_coe_iff.mp hinf3)
  -- Step 4: extract convergent subsequence of unit W-vectors on compact unit sphere
  let Q₃ := fun n ↦ Q₂ (φ₃ n)
  let uW : ℕ → ExtendedIndex N → ℂ := fun n ↦ ((Q₃ n).normW)⁻¹ • (Q₃ n).vecW
  have huW_mem : ∀ n, uW n ∈ Metric.sphere (0 : ExtendedIndex N → ℂ) 1 := by
    intro n
    have hpos : 0 < (Q₃ n).normW := (hSol (φ₀ (φ₁ (φ₂ (φ₃ n))))).1.normW_pos hN
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      (Q₃ n).norm_vecW_eq_normW, inv_mul_cancel₀ hpos.ne']
  obtain ⟨limW, _, φ₄, hφ₄, hconvW⟩ :=
    (isCompact_sphere (0 : ExtendedIndex N → ℂ) 1).tendsto_subseq huW_mem
  let φ := φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)))
  let S : SingularSequence Γ Λ := {
    seq := Q ∘ φ
    isMaxNorm := fun n ↦ hSol (φ n)
    normZ_pos := fun n ↦ (hSol (φ n)).1.normZ_pos hN
    tendsto_normZ := htend0.comp (hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))).tendsto_atTop
    maxIdxZ := idxZ
    norm_maxIdxZ := fun n ↦ by
      have hm : idxZ_fn (φ₁ (φ₂ (φ₃ (φ₄ n)))) = idxZ := hmem1 (φ₂ (φ₃ (φ₄ n)))
      simpa [Q₀, φ, hm] using hidxZ_fn (φ₁ (φ₂ (φ₃ (φ₄ n))))
    limZ := limZ
    tendsto_unitZ := hconvZ.comp (hφ₃.comp hφ₄).tendsto_atTop
    maxIdxW := idxW
    norm_maxIdxW := fun n ↦ by
      have hm : idxW_fn (φ₃ (φ₄ n)) = idxW := hmem3 (φ₄ n)
      simpa [Q₂, Q₁, Q₀, φ, hm] using hidxW_fn (φ₃ (φ₄ n))
    limW := limW
    tendsto_unitW := hconvW
  }
  exact ⟨φ, hφ, ⟨S⟩, S, rfl⟩

/-! ### Lemma 3.4: Albouy–Kaloshin Elimination Lemma -/

/-- A subset $\mathcal{X} \subseteq \mathbb{C}^m$ is a closed algebraic subset if it is the common
zero locus of a family (equivalently, an ideal) of complex polynomials in $m$ variables. -/
def IsClosedAlgebraicSet {m : ℕ} (X : Set (Fin m → ℂ)) : Prop :=
  ∃ I : Ideal (MvPolynomial (Fin m) ℂ), X = MvPolynomial.zeroLocus ℂ I

/-- Characterization of `IsClosedAlgebraicSet` by an arbitrary polynomial family
$S \subseteq \mathbb{C}[x_1, \dots, x_m]$. -/
theorem isClosedAlgebraicSet_iff_exists_set {m : ℕ} (X : Set (Fin m → ℂ)) :
    IsClosedAlgebraicSet X ↔
      ∃ S : Set (MvPolynomial (Fin m) ℂ), X = {x | ∀ p ∈ S, MvPolynomial.aeval x p = 0} := by
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨Ideal.span S, (MvPolynomial.zeroLocus_span S).symm⟩

/-- A polynomial $f : \mathbb{C}^m \to \mathbb{C}$ is *dominating* on $\mathcal{X} \subseteq
\mathbb{C}^m$ if its image $f(\mathcal{X})$ is the complement of a finite subset of $\mathbb{C}$
(Lemma 3.4, line 340). -/
def IsDominatingPolynomial {m : ℕ} (X : Set (Fin m → ℂ)) (f : MvPolynomial (Fin m) ℂ) : Prop :=
  ((fun x ↦ MvPolynomial.aeval x f) '' X)ᶜ.Finite

/-- Point embedding $c \mapsto \langle X - c \rangle$ from $K$ into $\mathrm{Spec}(K[X])$. -/
private def polyPointSpec {K : Type*} [Field K] (c : K) : PrimeSpectrum K[X] :=
  ⟨Ideal.span {Polynomial.X - Polynomial.C c},
    Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero c) |>.mpr
      (Polynomial.irreducible_X_sub_C c).prime⟩

/-- Membership in `polyPointSpec c`: $g \in \langle X - c \rangle \iff g(c) = 0$. -/
private theorem mem_polyPointSpec_iff {K : Type*} [Field K] (c : K) (g : K[X]) :
    g ∈ (polyPointSpec c).asIdeal ↔ g.eval c = 0 := by
  simp only [polyPointSpec, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

/-- Every constructible subset of $\mathrm{Spec}(K[X])$ pulls back along `polyPointSpec` to a
subset of $K$ that is either finite or cofinite. -/
private theorem finite_or_cofinite_preimage_polyPointSpec {K : Type*} [Field K]
    {Y : Set (PrimeSpectrum K[X])} (hY : Topology.IsConstructible Y) :
    (polyPointSpec ⁻¹' Y).Finite ∨ (polyPointSpec ⁻¹' Y)ᶜ.Finite := by
  induction hY using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUopen _ =>
    obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).mp hUopen.isClosed_compl
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal S).principal
    by_cases hg0 : g = 0
    · left
      have hUempty : polyPointSpec ⁻¹' U = ∅ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hcU
        have hc_not : polyPointSpec c ∉ Uᶜ := fun h ↦ h hcU
        rw [hS, PrimeSpectrum.mem_zeroLocus] at hc_not
        apply hc_not
        intro p hp
        have hp' : p ∈ Ideal.span ({0} : Set K[X]) := by simpa [hg, hg0] using hp
        rw [Ideal.mem_span_singleton, zero_dvd_iff] at hp'
        subst hp'
        exact Ideal.zero_mem _
      rw [hUempty]
      exact Set.finite_empty
    · right
      rw [← Set.preimage_compl, hS]
      refine g.roots.finite_toSet.subset fun c hc ↦ ?_
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus] at hc
      have hmem : g ∈ (polyPointSpec c).asIdeal :=
        hc (hg ▸ Ideal.subset_span (Set.mem_singleton g))
      rw [mem_polyPointSpec_iff] at hmem
      simpa [Polynomial.mem_roots hg0] using hmem
  | union s _ t _ ihs iht =>
    rw [Set.preimage_union]
    rcases ihs with hfs | hcs
    · rcases iht with hft | hct
      · exact Or.inl (hfs.union hft)
      · right
        rw [Set.compl_union]
        exact hct.subset Set.inter_subset_right
    · right
      rw [Set.compl_union]
      exact hcs.subset Set.inter_subset_left
  | compl s _ ihs =>
    rw [Set.preimage_compl, compl_compl]
    exact ihs.symm

/-- **Lemma 3.4** (`\label{Eliminationtheory}`, Albouy–Kaloshin [1], lines 337–341):
Let $\mathcal{X}$ be a closed algebraic subset of $\mathbb{C}^m$ and $f : \mathbb{C}^m \to
\mathbb{C}$ be a polynomial. Either the image $f(\mathcal{X}) \subseteq \mathbb{C}$ is a finite
set, or it is the complement of a finite set (`IsDominatingPolynomial X f`). -/
theorem elimination_theory_lemma {m : ℕ} {X : Set (Fin m → ℂ)}
    (hX : IsClosedAlgebraicSet X) (f : MvPolynomial (Fin m) ℂ) :
    ((fun x ↦ MvPolynomial.aeval x f) '' X).Finite ∨ IsDominatingPolynomial X f := by
  rcases hX with ⟨I, rfl⟩
  let φ : ℂ[X] →+* MvPolynomial (Fin m) ℂ := (Polynomial.aeval f).toRingHom
  have hcomp : φ.comp Polynomial.C = algebraMap ℂ (MvPolynomial (Fin m) ℂ) := by
    ext c; simp [φ]
  have hf_fp : φ.FinitePresentation := by
    refine RingHom.FinitePresentation.of_comp_finiteType Polynomial.C ?_ ?_
    · rw [hcomp, RingHom.finitePresentation_algebraMap]
      infer_instance
    · exact RingHom.FiniteType.of_finitePresentation
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let V : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ)) := PrimeSpectrum.zeroLocus (I : Set _)
  have hV_const : Topology.IsConstructible V := by
    have hopen : IsOpen Vᶜ := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
    have hretro : IsRetrocompact Vᶜ := fun _ _ _ ↦
      TopologicalSpace.NoetherianSpace.isCompact _
    exact (hretro.isConstructible hopen).of_compl
  have himg_const : Topology.IsConstructible (PrimeSpectrum.comap φ '' V) :=
    PrimeSpectrum.isConstructible_comap_image hf_fp hV_const
  have heq_set : ((fun x ↦ MvPolynomial.aeval x f) '' MvPolynomial.zeroLocus ℂ I) =
      polyPointSpec ⁻¹' (PrimeSpectrum.comap φ '' V) := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨MvPolynomial.pointToPoint (k := ℂ) x, ?_, ?_⟩
      · exact MvPolynomial.pointToPoint_zeroLocus_le I ⟨x, hx, rfl⟩
      · ext g
        rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_polyPointSpec_iff]
        change φ g ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ _
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        have heval : MvPolynomial.aeval x (φ g) = g.eval (MvPolynomial.aeval x f) := by
          change MvPolynomial.aeval x (Polynomial.aeval f g) = g.eval (MvPolynomial.aeval x f)
          induction g using Polynomial.induction_on' with
          | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
          | monomial n a => simp [Polynomial.eval_monomial]
        rw [heval]
    · rintro ⟨𝔭, h𝔭V, hcomap⟩
      obtain ⟨𝔪, h𝔪_max, h𝔭_le⟩ := Ideal.exists_le_maximal 𝔭.asIdeal 𝔭.isPrime.ne_top
      obtain ⟨x, rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ h𝔪_max
      refine ⟨x, ?_, ?_⟩
      · intro p hp
        have hp𝔪 : p ∈ MvPolynomial.vanishingIdeal ℂ {x} := h𝔭_le (h𝔭V hp)
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp hp𝔪
      · have hXc : Polynomial.X - Polynomial.C c ∈ (PrimeSpectrum.comap φ 𝔭).asIdeal := by
          rw [hcomap, mem_polyPointSpec_iff]
          simp
        have hf_mem : f - MvPolynomial.C c ∈ MvPolynomial.vanishingIdeal ℂ {x} := by
          have hφXc : φ (Polynomial.X - Polynomial.C c) = f - MvPolynomial.C c := by
            simp [φ]
          exact h𝔭_le (hφXc ▸ hXc)
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, map_sub, MvPolynomial.aeval_C,
          sub_eq_zero] at hf_mem
        exact hf_mem
  unfold IsDominatingPolynomial
  rw [heq_set]
  exact finite_or_cofinite_preimage_polyPointSpec himg_const

/-! ### Section 3.3: Asymptotic relations and the Two-Colored Diagram -/

/-- Asymptotic equivalence $a \sim b$: $a_n / b_n \to 1$ as $n \to \infty$ (Section 3.3, line 355).
-/
def AsympSim (a b : ℕ → ℂ) : Prop :=
  Tendsto (fun n ↦ a n / b n) atTop (nhds 1)

/-- Strict asymptotic dominance $a \prec b$: $a_n / b_n \to 0$ as $n \to \infty$ (line 355). -/
def AsympPrec (a b : ℕ → ℂ) : Prop :=
  Tendsto (fun n ↦ a n / b n) atTop (nhds 0)

/-- Asymptotic boundedness $a \preceq b$: $\|a_n\| \le C \|b_n\|$ eventually (equivalently, for
non-vanishing $b$, $a_n / b_n$ is bounded; line 355). -/
def AsympPrecEq (a b : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖a n‖ ≤ C * ‖b n‖

/-- Same asymptotic order $a \approx b$: $a \preceq b$ and $b \preceq a$ (line 355). -/
def AsympApprox (a b : ℕ → ℂ) : Prop :=
  AsympPrecEq a b ∧ AsympPrecEq b a

theorem AsympSim_def (a b : ℕ → ℂ) :
    AsympSim a b ↔ Tendsto (fun n ↦ a n / b n) atTop (nhds 1) := Iff.rfl

theorem AsympPrec_def (a b : ℕ → ℂ) :
    AsympPrec a b ↔ Tendsto (fun n ↦ a n / b n) atTop (nhds 0) := Iff.rfl

theorem AsympPrecEq_def (a b : ℕ → ℂ) :
    AsympPrecEq a b ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖a n‖ ≤ C * ‖b n‖ := Iff.rfl

theorem AsympApprox_def (a b : ℕ → ℂ) :
    AsympApprox a b ↔ AsympPrecEq a b ∧ AsympPrecEq b a := Iff.rfl

/-- For everywhere nonzero $b$, `AsympPrecEq a b` is equivalent to uniform boundedness of
$n \mapsto \|a_n / b_n\|$ across all $n \in \mathbb{N}$. -/
theorem asympPrecEq_iff_bdd_div {a b : ℕ → ℂ} (hb : ∀ n, b n ≠ 0) :
    AsympPrecEq a b ↔ ∃ C : ℝ, ∀ n : ℕ, ‖a n / b n‖ ≤ C := by
  constructor
  · rintro ⟨C, _, hC⟩
    rw [eventually_atTop] at hC
    obtain ⟨N₀, hN₀⟩ := hC
    let M : ℝ := max C ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun k ↦ ‖a k / b k‖)
    refine ⟨M, fun n ↦ ?_⟩
    by_cases hn : N₀ ≤ n
    · have hbn : 0 < ‖b n‖ := norm_pos_iff.mpr (hb n)
      rw [norm_div, div_le_iff₀ hbn]
      exact le_trans (hN₀ n hn) (mul_le_mul_of_nonneg_right (le_max_left _ _) hbn.le)
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (fun k ↦ ‖a k / b k‖) hmem) (le_max_right _ _)
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, Eventually.of_forall fun n ↦ ?_⟩
    have hbn : 0 < ‖b n‖ := norm_pos_iff.mpr (hb n)
    have h1 : ‖a n‖ / ‖b n‖ ≤ max C 0 := by
      rw [← norm_div]; exact le_trans (hC n) (le_max_left _ _)
    rwa [div_le_iff₀ hbn] at h1

/-- Scale sequence $\epsilon_n^{-2} = \|\mathcal{Z}^{(n)}\|$ (as a complex sequence) of a singular
sequence (line 357). -/
def SingularSequence.invEpsSq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : ℂ :=
  ((S.seq n).normZ : ℂ)

/-- Reciprocal scale sequence $\epsilon_n^2 = \|\mathcal{Z}^{(n)}\|^{-1}$ of a singular sequence
(line 357). -/
def SingularSequence.epsSq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : ℂ :=
  (((S.seq n).normZ)⁻¹ : ℝ)

/-- Constant unit sequence $1$ in $\mathbb{C}$. -/
def constOneSeq : ℕ → ℂ := fun _ ↦ 1

@[simp]
theorem constOneSeq_apply (n : ℕ) : constOneSeq n = 1 := rfl

theorem SingularSequence.invEpsSq_apply {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : S.invEpsSq n = ((S.seq n).normZ : ℂ) := rfl

theorem SingularSequence.epsSq_apply {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : S.epsSq n = (((S.seq n).normZ)⁻¹ : ℝ) := rfl

theorem SingularSequence.invEpsSq_ne_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : S.invEpsSq n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (S.normZ_pos n).ne'

theorem SingularSequence.epsSq_ne_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : S.epsSq n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (S.normZ_pos n).ne')

@[simp]
theorem SingularSequence.norm_invEpsSq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : ‖S.invEpsSq n‖ = (S.seq n).normZ :=
  Complex.norm_of_nonneg (S.normZ_pos n).le

@[simp]
theorem SingularSequence.norm_epsSq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (n : ℕ) : ‖S.epsSq n‖ = ((S.seq n).normZ)⁻¹ :=
  Complex.norm_of_nonneg (inv_nonneg.mpr (S.normZ_pos n).le)

theorem SingularSequence.tendsto_epsSq_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : Tendsto (fun n ↦ (S.seq n).normZ⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp S.tendsto_normZ

/-! ### Convergence dichotomy for coordinates and reciprocal differences -/

/-- Normalized $z_k$-limit $z_k^* = \lim_{n \to \infty} \epsilon_n^2 z_k^{(n)}$. -/
def SingularSequence.zLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) : ℂ :=
  S.limZ (Sum.inl k)

theorem SingularSequence.zLim_apply {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) : S.zLim k = S.limZ (Sum.inl k) := rfl

/-- Normalized $w_k$-limit $w_k^* = \lim_{n \to \infty} \epsilon_n^2 w_k^{(n)}$. -/
def SingularSequence.wLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) : ℂ :=
  S.limW (Sum.inl k)

theorem SingularSequence.wLim_apply {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) : S.wLim k = S.limW (Sum.inl k) := rfl

/-- Normalized $Z_{jk}$-limit $Z_{jk}^* = \lim_{n \to \infty} \epsilon_n^2 Z_{jk}^{(n)}$ for all
$j, k : \mathrm{Fin}\,N$ (skew-symmetric, vanishing on the diagonal). -/
def SingularSequence.ZLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) : ℂ :=
  if hlt : j < k then S.limZ (Sum.inr ⟨(j, k), hlt⟩)
  else if hgt : k < j then -S.limZ (Sum.inr ⟨(k, j), hgt⟩)
  else 0

/-- Normalized $W_{jk}$-limit $W_{jk}^* = \lim_{n \to \infty} \epsilon_n^2 W_{jk}^{(n)}$. -/
def SingularSequence.WLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) : ℂ :=
  S.swapZW.ZLim j k

theorem SingularSequence.ZLim_skew {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) : S.ZLim j k = -S.ZLim k j := by
  unfold SingularSequence.ZLim
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hnot : ¬ k < j := lt_asymm hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ j < k := lt_asymm hgt
    simp [hgt, hnot]

theorem SingularSequence.tendsto_scaled_z {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    Tendsto (fun n ↦ (S.seq n).z k / S.invEpsSq n) atTop (nhds (S.zLim k)) := by
  have h := ((continuous_apply (Sum.inl k)).tendsto S.limZ).comp S.tendsto_unitZ
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, Pi.smul_apply, ExtendedConfig.vecZ_inl,
    SingularSequence.invEpsSq]
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

theorem SingularSequence.tendsto_scaled_w {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    Tendsto (fun n ↦ (S.seq n).w k / S.invEpsSq n) atTop (nhds (S.wLim k)) := by
  have h := S.swapZW.tendsto_scaled_z k
  refine h.congr fun n ↦ ?_
  change (S.seq n).w k / ((S.seq n).normW : ℂ) = (S.seq n).w k / ((S.seq n).normZ : ℂ)
  rw [S.normZ_eq_normW n]

theorem SingularSequence.tendsto_scaled_Z {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    Tendsto (fun n ↦ (S.seq n).Z j k / S.invEpsSq n) atTop (nhds (S.ZLim j k)) := by
  unfold SingularSequence.ZLim
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte]
    have h := ((continuous_apply (Sum.inr ⟨(j, k), hlt⟩)).tendsto S.limZ).comp S.tendsto_unitZ
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, Pi.smul_apply, ExtendedConfig.vecZ_inr,
      SingularSequence.invEpsSq]
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  · simp only [lt_irrefl, ↓reduceDIte]
    have h0 : ∀ n, (S.seq n).Z j j / S.invEpsSq n = 0 := fun n ↦ by
      rw [CharZero.eq_neg_self_iff.mp ((S.sol n).skew_Z j j), zero_div]
    simp_rw [h0]; exact tendsto_const_nhds
  · have hnot : ¬ j < k := lt_asymm hgt
    simp only [hnot, hgt, ↓reduceDIte]
    have h := (((continuous_apply (Sum.inr ⟨(k, j), hgt⟩)).tendsto S.limZ).comp S.tendsto_unitZ).neg
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, Pi.smul_apply, ExtendedConfig.vecZ_inr,
      SingularSequence.invEpsSq]
    rw [Complex.real_smul, Complex.ofReal_inv, (S.sol n).skew_Z j k]
    ring

theorem SingularSequence.tendsto_scaled_W {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    Tendsto (fun n ↦ (S.seq n).W j k / S.invEpsSq n) atTop (nhds (S.WLim j k)) := by
  have h := S.swapZW.tendsto_scaled_Z j k
  refine h.congr fun n ↦ ?_
  change (S.seq n).W j k / ((S.seq n).normW : ℂ) = (S.seq n).W j k / ((S.seq n).normZ : ℂ)
  rw [S.normZ_eq_normW n]

/-- Dichotomy for any sequence $f_n$ such that $f_n / \epsilon_n^{-2} \to L$:
$f \approx \epsilon^{-2} \iff L \neq 0$, and $f \prec \epsilon^{-2} \iff L = 0$. -/
theorem SingularSequence.asympApprox_invEpsSq_iff_lim_ne_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {f : ℕ → ℂ} {L : ℂ}
    (hlim : Tendsto (fun n ↦ f n / S.invEpsSq n) atTop (nhds L)) :
    AsympApprox f S.invEpsSq ↔ L ≠ 0 := by
  constructor
  · rintro ⟨_, C, _, hC⟩ hL0
    subst hL0
    have hnorm0 : Tendsto (fun n ↦ ‖f n / S.invEpsSq n‖) atTop (nhds 0) := by
      simpa using hlim.norm
    have hev : ∀ᶠ n in atTop, ‖f n / S.invEpsSq n‖ < (C + 1)⁻¹ :=
      hnorm0.eventually (gt_mem_nhds (inv_pos.mpr (by linarith [ ‹0 ≤ C› ])))
    obtain ⟨n, hn1, hn2⟩ := (hC.and hev).exists
    have hpos : 0 < (S.seq n).normZ := S.normZ_pos n
    rw [S.norm_invEpsSq n] at hn1
    rw [norm_div, S.norm_invEpsSq n, div_lt_iff₀ hpos] at hn2
    have hle : (S.seq n).normZ ≤ C * (C + 1)⁻¹ * (S.seq n).normZ := by
      calc (S.seq n).normZ ≤ C * ‖f n‖ := hn1
        _ ≤ C * ((C + 1)⁻¹ * (S.seq n).normZ) :=
          mul_le_mul_of_nonneg_left hn2.le ‹0 ≤ C›
        _ = C * (C + 1)⁻¹ * (S.seq n).normZ := by ring
    have hlt1 : C * (C + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by linarith), one_mul]; linarith
    nlinarith
  · intro hL
    have hnorm : Tendsto (fun n ↦ ‖f n / S.invEpsSq n‖) atTop (nhds ‖L‖) := hlim.norm
    have hpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
    constructor
    · refine ⟨‖L‖ + 1, by positivity, ?_⟩
      filter_upwards [hnorm.eventually (gt_mem_nhds (by linarith : ‖L‖ < ‖L‖ + 1))] with n hn
      rw [norm_div, S.norm_invEpsSq n, div_lt_iff₀ (S.normZ_pos n)] at hn
      rw [S.norm_invEpsSq n]; exact hn.le
    · refine ⟨(‖L‖ / 2)⁻¹, by positivity, ?_⟩
      filter_upwards [hnorm.eventually (lt_mem_nhds (half_lt_self hpos))] with n hn
      rw [norm_div, S.norm_invEpsSq n, lt_div_iff₀ (S.normZ_pos n)] at hn
      rw [S.norm_invEpsSq n]
      have hhalf : 0 < ‖L‖ / 2 := half_pos hpos
      exact (le_inv_mul_iff₀ hhalf).mpr (mul_comm (‖L‖ / 2) _ ▸ hn.le)

theorem SingularSequence.asympPrec_invEpsSq_iff_lim_eq_zero {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {f : ℕ → ℂ} {L : ℂ}
    (hlim : Tendsto (fun n ↦ f n / S.invEpsSq n) atTop (nhds L)) :
    AsympPrec f S.invEpsSq ↔ L = 0 :=
  ⟨fun h ↦ tendsto_nhds_unique hlim h, fun h ↦ by rwa [h] at hlim⟩

/-- Limiting linear system $\Lambda z_k^* = \sum_{j \neq k} \Gamma_j Z_{jk}^*$ obtained by dividing
System (6) by $\epsilon_n^{-2}$ and passing to the limit $n \to \infty$. -/
theorem SingularSequence.eq_zLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    Λ * S.zLim k = ∑ j ∈ Finset.univ.erase k, (Γ j : ℂ) * S.ZLim j k := by
  have h1 : Tendsto (fun n ↦ Λ * ((S.seq n).z k / S.invEpsSq n)) atTop (nhds (Λ * S.zLim k)) :=
    (S.tendsto_scaled_z k).const_mul Λ
  have h2 : Tendsto (fun n ↦ ∑ j ∈ Finset.univ.erase k,
        (Γ j : ℂ) * ((S.seq n).Z j k / S.invEpsSq n))
      atTop (nhds (∑ j ∈ Finset.univ.erase k, (Γ j : ℂ) * S.ZLim j k)) :=
    tendsto_finset_sum_complex _ fun j _ ↦ (S.tendsto_scaled_Z j k).const_mul (Γ j : ℂ)
  have heq : (fun n ↦ Λ * ((S.seq n).z k / S.invEpsSq n)) =
      fun n ↦ ∑ j ∈ Finset.univ.erase k, (Γ j : ℂ) * ((S.seq n).Z j k / S.invEpsSq n) := by
    ext n
    rw [mul_div_assoc', (S.sol n).eq_z k, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc (Γ j : ℂ) _ _
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem SingularSequence.eq_wLim {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    conj Λ * S.wLim k = ∑ j ∈ Finset.univ.erase k, (Γ j : ℂ) * S.WLim j k :=
  S.swapZW.eq_zLim k

/-! ### Combinatorial carrier `TwoColoredDiagram N` and `SingularSequence.diagram` -/

/-- Combinatorial carrier for a two-colored diagram on `N` vertices (Section 3.3, lines 357–370):
symmetric irreflexive $z$-strokes and $w$-strokes together with $z$-circles and $w$-circles. -/
@[ext]
structure TwoColoredDiagram (N : ℕ) where
  /-- Boolean adjacency of $z$-strokes. -/
  zStroke : Fin N → Fin N → Bool
  /-- Boolean adjacency of $w$-strokes. -/
  wStroke : Fin N → Fin N → Bool
  /-- $z$-circled vertices. -/
  zCircle : Fin N → Bool
  /-- $w$-circled vertices. -/
  wCircle : Fin N → Bool
  /-- Symmetry of `zStroke`. -/
  zStroke_symm : ∀ j k, zStroke j k = zStroke k j
  /-- Irreflexivity of `zStroke`. -/
  zStroke_irrefl : ∀ j, zStroke j j = false
  /-- Symmetry of `wStroke`. -/
  wStroke_symm : ∀ j k, wStroke j k = wStroke k j
  /-- Irreflexivity of `wStroke`. -/
  wStroke_irrefl : ∀ j, wStroke j j = false
  deriving DecidableEq

/-- Switching $z$-color and $w$-color on a `TwoColoredDiagram` (line 411). -/
def TwoColoredDiagram.swapZW {N : ℕ} (D : TwoColoredDiagram N) : TwoColoredDiagram N where
  zStroke := D.wStroke
  wStroke := D.zStroke
  zCircle := D.wCircle
  wCircle := D.zCircle
  zStroke_symm := D.wStroke_symm
  zStroke_irrefl := D.wStroke_irrefl
  wStroke_symm := D.zStroke_symm
  wStroke_irrefl := D.zStroke_irrefl

/-- Boolean predicate testing whether `(j, k)` has a $z$-stroke or a $w$-stroke (Section 3.3,
lines 367–370 & Figure 1). -/
def TwoColoredDiagram.hasEdge {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) : Bool :=
  D.zStroke j k || D.wStroke j k

/-- Pure $z$-edge predicate (`zStroke` without `wStroke`, Section 3.3, lines 367–368). -/
def TwoColoredDiagram.isZEdge {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) : Bool :=
  D.zStroke j k && !D.wStroke j k

/-- Pure $w$-edge predicate (`wStroke` without `zStroke`, Section 3.3, lines 367–368). -/
def TwoColoredDiagram.isWEdge {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) : Bool :=
  D.wStroke j k && !D.zStroke j k

/-- Bicolored $zw$-edge predicate (both `zStroke` and `wStroke`, Section 3.3, lines 368–370). -/
def TwoColoredDiagram.isZWEdge {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) : Bool :=
  D.zStroke j k && D.wStroke j k

/-- A subset $I \subseteq \mathrm{Fin}\,N$ is an *isolated component of the $z$-diagram* if there
is no $z$-stroke between $I$ and $I^c$ (Section 3.3, line 385). -/
def TwoColoredDiagram.IsIsolatedZComponent {N : ℕ} (D : TwoColoredDiagram N)
    (I : Finset (Fin N)) : Prop :=
  ∀ j ∈ I, ∀ k, k ∉ I → D.zStroke j k = false

/-- A subset $I \subseteq \mathrm{Fin}\,N$ is an *isolated component of the $w$-diagram* if there
is no $w$-stroke between $I$ and $I^c$ (Section 3.3, line 386). -/
def TwoColoredDiagram.IsIsolatedWComponent {N : ℕ} (D : TwoColoredDiagram N)
    (I : Finset (Fin N)) : Prop :=
  D.swapZW.IsIsolatedZComponent I

/-- The two-colored diagram canonically associated to a `SingularSequence` (Section 3.3,
lines 357–362): vertex $k$ is $z$-circled iff $z_k \approx \epsilon^{-2}$ ($z_k^* \neq 0$), and
$(j, k)$ has a $z$-stroke iff $Z_{jk} \approx \epsilon^{-2}$ ($Z_{jk}^* \neq 0$), and similarly for
$w$. -/
def SingularSequence.diagram {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : TwoColoredDiagram N where
  zStroke j k := decide (S.ZLim j k ≠ 0)
  wStroke j k := decide (S.WLim j k ≠ 0)
  zCircle k := decide (S.zLim k ≠ 0)
  wCircle k := decide (S.wLim k ≠ 0)
  zStroke_symm j k := by simp [S.ZLim_skew j k]
  zStroke_irrefl j := by simp [SingularSequence.ZLim]
  wStroke_symm j k := by
    have h := S.swapZW.ZLim_skew j k
    change S.WLim j k = -S.WLim k j at h
    simp [h]
  wStroke_irrefl j := by simp [SingularSequence.WLim, SingularSequence.ZLim]

@[simp]
theorem SingularSequence.diagram_zStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    S.diagram.zStroke j k = decide (S.ZLim j k ≠ 0) := rfl

@[simp]
theorem SingularSequence.diagram_wStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    S.diagram.wStroke j k = decide (S.WLim j k ≠ 0) := rfl

@[simp]
theorem SingularSequence.diagram_zCircle {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    S.diagram.zCircle k = decide (S.zLim k ≠ 0) := rfl

@[simp]
theorem SingularSequence.diagram_wCircle {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    S.diagram.wCircle k = decide (S.wLim k ≠ 0) := rfl

@[simp]
theorem SingularSequence.swapZW_diagram {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) : S.swapZW.diagram = S.diagram.swapZW := by
  ext <;> rfl

/-- Exact asymptotic characterization of $z$-circles on `S.diagram` (line 358). -/
theorem SingularSequence.zCircle_iff_asympApprox {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    S.diagram.zCircle k = true ↔ AsympApprox (fun n ↦ (S.seq n).z k) S.invEpsSq := by
  simp only [SingularSequence.diagram, decide_eq_true_eq]
  exact (S.asympApprox_invEpsSq_iff_lim_ne_zero (S.tendsto_scaled_z k)).symm

/-- Exact asymptotic characterization of $z$-strokes on `S.diagram` (line 359). -/
theorem SingularSequence.zStroke_iff_asympApprox {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    S.diagram.zStroke j k = true ↔ AsympApprox (fun n ↦ (S.seq n).Z j k) S.invEpsSq := by
  simp only [SingularSequence.diagram, decide_eq_true_eq]
  exact (S.asympApprox_invEpsSq_iff_lim_ne_zero (S.tendsto_scaled_Z j k)).symm

/-- Exact asymptotic characterization of $w$-circles on `S.diagram` (line 361). -/
theorem SingularSequence.wCircle_iff_asympApprox {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k : Fin N) :
    S.diagram.wCircle k = true ↔ AsympApprox (fun n ↦ (S.seq n).w k) S.invEpsSq := by
  have h := S.swapZW.zCircle_iff_asympApprox k
  have heq : S.swapZW.invEpsSq = S.invEpsSq :=
    funext fun n ↦ congrArg Complex.ofReal (S.normZ_eq_normW n).symm
  rwa [heq] at h

/-- Exact asymptotic characterization of $w$-strokes on `S.diagram` (line 361). -/
theorem SingularSequence.wStroke_iff_asympApprox {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (j k : Fin N) :
    S.diagram.wStroke j k = true ↔ AsympApprox (fun n ↦ (S.seq n).W j k) S.invEpsSq := by
  have h := S.swapZW.zStroke_iff_asympApprox j k
  have heq : S.swapZW.invEpsSq = S.invEpsSq :=
    funext fun n ↦ congrArg Complex.ofReal (S.normZ_eq_normW n).symm
  rwa [heq] at h

/-- Vertices $k$ and $l$ are *$z$-close* along `S` if $z_{kl} \prec \epsilon^{-2}$
(Section 3.3, line 383). -/
def SingularSequence.IsZClose {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) : Prop :=
  AsympPrec (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq

/-- Vertices $k$ and $l$ are *$w$-close* along `S` if $w_{kl} \prec \epsilon^{-2}$ (line 386). -/
def SingularSequence.IsWClose {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) : Prop :=
  AsympPrec (fun n ↦ (S.seq n).wDiff k l) S.invEpsSq

/-- Pair $(k, l)$ is a *maximal $z$-stroke* if it is a $z$-stroke and $z_{kl} \approx \epsilon^{-2}$
(Section 3.3, line 384). -/
def SingularSequence.IsMaximalZStroke {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) : Prop :=
  S.diagram.zStroke k l = true ∧ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq

/-- Pair $(k, l)$ is a *maximal $z$-edge* if it is a $z$-edge and $z_{kl} \approx \epsilon^{-2}$
(Proposition 3.5, line 399). -/
def SingularSequence.IsMaximalZEdge {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) : Prop :=
  S.diagram.isZEdge k l = true ∧ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq

/-- Limit characterization of `IsZClose`: $k$ and $l$ are $z$-close iff $z_k^* = z_l^*$. -/
theorem SingularSequence.isZClose_iff_zLim_eq {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) :
    S.IsZClose k l ↔ S.zLim k = S.zLim l := by
  have hlim : Tendsto (fun n ↦ (S.seq n).zDiff k l / S.invEpsSq n)
      atTop (nhds (S.zLim l - S.zLim k)) := by
    simpa [ExtendedConfig.zDiff_apply, sub_div] using
      (S.tendsto_scaled_z l).sub (S.tendsto_scaled_z k)
  rw [SingularSequence.IsZClose, S.asympPrec_invEpsSq_iff_lim_eq_zero hlim, sub_eq_zero, eq_comm]

theorem SingularSequence.not_isZClose_iff_asympApprox_zDiff {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) :
    ¬ S.IsZClose k l ↔ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq := by
  have hlim : Tendsto (fun n ↦ (S.seq n).zDiff k l / S.invEpsSq n)
      atTop (nhds (S.zLim l - S.zLim k)) := by
    simpa [ExtendedConfig.zDiff_apply, sub_div] using
      (S.tendsto_scaled_z l).sub (S.tendsto_scaled_z k)
  rw [S.isZClose_iff_zLim_eq, S.asympApprox_invEpsSq_iff_lim_ne_zero hlim, sub_ne_zero, ne_comm]

@[simp]
theorem TwoColoredDiagram.hasEdge_apply {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) :
    D.hasEdge j k = (D.zStroke j k || D.wStroke j k) := rfl

@[simp]
theorem TwoColoredDiagram.isZEdge_apply {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) :
    D.isZEdge j k = (D.zStroke j k && !D.wStroke j k) := rfl

@[simp]
theorem TwoColoredDiagram.isWEdge_apply {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) :
    D.isWEdge j k = (D.wStroke j k && !D.zStroke j k) := rfl

@[simp]
theorem TwoColoredDiagram.isZWEdge_apply {N : ℕ} (D : TwoColoredDiagram N) (j k : Fin N) :
    D.isZWEdge j k = (D.zStroke j k && D.wStroke j k) := rfl

theorem SingularSequence.ZLim_of_lt {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) {j k : Fin N} (hjk : j < k) :
    S.ZLim j k = S.limZ (Sum.inr ⟨(j, k), hjk⟩) := by
  simp [SingularSequence.ZLim, hjk]

theorem SingularSequence.isZClose_def {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) :
    S.IsZClose k l ↔ AsympPrec (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq := Iff.rfl

theorem SingularSequence.isMaximalZStroke_def {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) :
    S.IsMaximalZStroke k l ↔
      S.diagram.zStroke k l = true ∧ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq :=
  Iff.rfl

theorem SingularSequence.isMaximalZEdge_def {N : ℕ} {Γ : Fin N → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (k l : Fin N) :
    S.IsMaximalZEdge k l ↔
      S.diagram.isZEdge k l = true ∧ AsympApprox (fun n ↦ (S.seq n).zDiff k l) S.invEpsSq :=
  Iff.rfl

end Papers.arxiv_2411_09715
