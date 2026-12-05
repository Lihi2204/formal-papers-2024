module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushal Chakrabarti, Mayank Baranwal,
   "Distributed Optimization via Energy Conservation Laws in Dilated Coordinates",
   arXiv:2409.19279, https://arxiv.org/abs/2409.19279. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2409_19279.Defs

/-!
# Rate-Preserving Double-Loop Discretization

Formalization of Section 5 of Kushal Chakrabarti and
Mayank Baranwal, *Distributed Optimization via Energy Conservation Laws in Dilated Coordinates*
(`arXiv:2409.19279`):

1. **Finite-step polynomial consensus (`\eqref{eq:finite-consensus-loop}`,
   `\eqref{eq:finite-consensus-projector}`)**: `nonzeroLaplacianEigs`, `finiteConsensusLoop`,
   positivity of every nonzero Laplacian eigenvalue, communication-round bound `s_L - 1 ≤ m - 1`,
   agentwise neighbor-sum update formula, and exact equality `finiteConsensusLoop P Z =
   consensusProj Z`.
2. **Nesterov momentum sequence (`\main.tex:747, 774-776, 872, 883`)**: `nesterovTheta` with
   `1 ≤ nesterovTheta k`, `nesterovTheta (k + 1) ^ 2 - nesterovTheta (k + 1) = nesterovTheta k ^ 2`,
   and `((k : ℝ) + 2) / 2 ≤ nesterovTheta k`.
3. **Double-loop algorithm and Theorem 3 (`\label{thm:double-loop-rate}`,
   `\eqref{eq:double-loop-objective-rate}`)**: `doubleLoopX`, `doubleLoopY`, exact consensus
   invariance `doubleLoopX_eq_constAgent`, smooth convex descent lemma for the averaged objective
   $\phi(x) = m^{-1}\sum_{i=1}^m f_i(x)$, Lyapunov monotonicity, and the $\mathcal{O}(k^{-2})$
   aggregate objective convergence rate `double_loop_convergence_rate`.

## Main declarations

- `Papers.arxiv_2409_19279.nonzeroLaplacianEigs`: sorted list $0 < \rho_2 < \cdots <
  \rho_{s_{\mathcal{L}}}$ of distinct nonzero eigenvalues of $\mathcal{L}$.
- `Papers.arxiv_2409_19279.finiteConsensusLoop`,
  `Papers.arxiv_2409_19279.finiteConsensusLoop_eq_consensusProj`: finite-step inner consensus
  loop (`\eqref{eq:finite-consensus-loop}`) and exact projection identity
  (`\eqref{eq:finite-consensus-projector}`).
- `Papers.arxiv_2409_19279.nesterovTheta`: Nesterov acceleration sequence $\theta_{k+1}$.
- `Papers.arxiv_2409_19279.doubleLoopX`, `Papers.arxiv_2409_19279.doubleLoopY`,
  `Papers.arxiv_2409_19279.doubleLoopX_eq_constAgent`,
  `Papers.arxiv_2409_19279.double_loop_convergence_rate`: double-loop algorithm sequences,
  exact consensus invariance, and Theorem 3.

## Source correspondence

- Section 5: `\eqref{eq:finite-consensus-loop}`,
  `\eqref{eq:finite-consensus-projector}`, double-loop algorithm box (`\main.tex:750-787`),
  and Theorem 3 (`\label{thm:double-loop-rate}`, `\eqref{eq:double-loop-objective-rate}`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_19279

open Matrix
open scoped InnerProductSpace

public section

/-! ### 1. Distinct Nonzero Eigenvalues and Finite-Step Polynomial Consensus -/

section FiniteConsensus

variable {m d : ℕ} [NeZero m]

/-- Sorted list $0 < \rho_2 < \cdots < \rho_{s_{\mathcal{L}}}$ of distinct nonzero eigenvalues of
the weighted graph Laplacian $\mathcal{L}$. -/
noncomputable def nonzeroLaplacianEigs (P : DistributedOptProblem m d) : List ℝ :=
  ((Finset.univ.image P.graph.isHermitian_laplacian.eigenvalues).erase 0).sort (· ≤ ·)

theorem nonzeroLaplacianEigs_def (P : DistributedOptProblem m d) :
    nonzeroLaplacianEigs P =
      ((Finset.univ.image P.graph.isHermitian_laplacian.eigenvalues).erase 0).sort (· ≤ ·) := by
  unfold nonzeroLaplacianEigs
  rfl

theorem mem_nonzeroLaplacianEigs_iff (P : DistributedOptProblem m d) (ρ : ℝ) :
    ρ ∈ nonzeroLaplacianEigs P ↔
      ρ ≠ 0 ∧ ∃ j : Fin m, P.graph.isHermitian_laplacian.eigenvalues j = ρ := by
  simp [nonzeroLaplacianEigs_def, Finset.mem_sort, Finset.mem_erase]

theorem nonzeroLaplacianEigs_nodup (P : DistributedOptProblem m d) :
    (nonzeroLaplacianEigs P).Nodup :=
  Finset.sort_nodup _ _

theorem nonzeroLaplacianEigs_pairwise_le (P : DistributedOptProblem m d) :
    (nonzeroLaplacianEigs P).Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _

/-- Every eigenvalue $\rho_\ell$ ($\ell = 2, \ldots, s_{\mathcal{L}}$) in `nonzeroLaplacianEigs P`
is strictly positive. -/
theorem pos_of_mem_nonzeroLaplacianEigs (P : DistributedOptProblem m d) {ρ : ℝ}
    (hρ : ρ ∈ nonzeroLaplacianEigs P) : 0 < ρ := by
  obtain ⟨hne, j, hj⟩ := (mem_nonzeroLaplacianEigs_iff P ρ).mp hρ
  let hH := P.graph.isHermitian_laplacian
  let b := hH.eigenvectorBasis
  have hquad := P.graph.dotProduct_laplacian_mulVec_nonneg (b j).ofLp
  rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul] at hquad
  have hnorm : (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
    have h1 : ⟪b j, b j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    exact h1
  rw [hnorm, mul_one] at hquad
  exact lt_of_le_of_ne (hj ▸ hquad) hne.symm

/-- The number of inner consensus communication rounds satisfies $s_{\mathcal{L}} - 1 \le m - 1$. -/
theorem nonzeroLaplacianEigs_length_le (P : DistributedOptProblem m d) :
    (nonzeroLaplacianEigs P).length ≤ m - 1 := by
  let hH := P.graph.isHermitian_laplacian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  let S : Finset ℝ := Finset.univ.image ev
  have hzero_mem : (0 : ℝ) ∈ S := by
    let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
    have hones_ne : ones ≠ 0 := by
      intro h0
      have h00 := congr_arg
        (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) h0
      simp [ones] at h00
    have hex_j : ∃ j : Fin m, b.repr ones j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hones_ne
      rw [← b.sum_repr ones]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    obtain ⟨j, hj⟩ := hex_j
    have horth : (1 : Fin m → ℝ) ⬝ᵥ (P.graph.laplacian *ᵥ (b j).ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, P.graph.vecMul_one_laplacian, zero_dotProduct]
    rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, mul_eq_zero] at horth
    have hdot_ne : (1 : Fin m → ℝ) ⬝ᵥ (b j).ofLp ≠ 0 := by
      have hrepr : b.repr ones j = ∑ i : Fin m, (b j).ofLp i := by
        simp [b.repr_apply_apply, PiLp.inner_apply, ones]
      simpa [dotProduct, hrepr] using hj
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    exact horth.resolve_right hdot_ne
  have herase_lt : (S.erase 0).card < S.card := Finset.card_erase_lt_of_mem hzero_mem
  have himg_le : S.card ≤ m := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := ev))
  have hlen : (nonzeroLaplacianEigs P).length = (S.erase 0).card := Finset.length_sort _
  omega

/-- Single inner consensus step $W \mapsto (I_{md} - \rho^{-1} (\mathcal{L} \otimes I_d)) W$. -/
noncomputable def consensusStep (P : DistributedOptProblem m d) (ρ : ℝ) (W : AgentVec m d) :
    AgentVec m d :=
  W - ρ⁻¹ • kronId P.graph.laplacian W

theorem consensusStep_def (P : DistributedOptProblem m d) (ρ : ℝ) (W : AgentVec m d) :
    consensusStep P ρ W = W - ρ⁻¹ • kronId P.graph.laplacian W := by
  unfold consensusStep
  rfl

/-- Agentwise neighbor-sum update rule for the inner consensus step (step 2 of the double-loop
algorithm box, `\main.tex:757-766`):
$g_i^{[\ell-1]} = g_i^{[\ell-2]} - \rho_\ell^{-1} \sum_{j \in \mathcal{N}_i} a_{ij}
(g_i^{[\ell-2]} - g_j^{[\ell-2]})$. -/
theorem consensusStep_apply_eq_neighborSum (P : DistributedOptProblem m d)
    [DecidableRel P.graph.graph.Adj] (ρ : ℝ) (W : AgentVec m d) (i : Fin m) :
    consensusStep P ρ W i =
      W i - ρ⁻¹ • ∑ j ∈ P.graph.graph.neighborFinset i, P.graph.weight i j • (W i - W j) := by
  rw [consensusStep_def]
  ext r
  have hrow := P.graph.laplacian_mulVec_apply (fun j : Fin m ↦ W j r) i
  have hmv : (P.graph.laplacian *ᵥ fun j : Fin m ↦ W j r) i =
      ∑ j : Fin m, P.graph.laplacian i j * W j r := rfl
  rw [hmv] at hrow
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, kronId_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  rw [hrow, Finset.mul_sum]

/-- Inner finite-step polynomial consensus loop (`\eqref{eq:finite-consensus-loop}`):
applies $\prod_{\ell=2}^{s_{\mathcal{L}}} (I_{md} - \rho_\ell^{-1} \tilde{\mathcal{L}})$
sequentially across the distinct nonzero eigenvalues $\rho_\ell$ of $\mathcal{L}$. -/
noncomputable def finiteConsensusLoop (P : DistributedOptProblem m d) (Z : AgentVec m d) :
    AgentVec m d :=
  (nonzeroLaplacianEigs P).foldl (fun W ρ ↦ consensusStep P ρ W) Z

theorem finiteConsensusLoop_def (P : DistributedOptProblem m d) (Z : AgentVec m d) :
    finiteConsensusLoop P Z =
      (nonzeroLaplacianEigs P).foldl (fun W ρ ↦ consensusStep P ρ W) Z := by
  unfold finiteConsensusLoop
  rfl

private theorem consensusStep_zero (P : DistributedOptProblem m d) (ρ : ℝ) :
    consensusStep P ρ 0 = 0 := by
  simp [consensusStep_def]

private theorem consensusStep_add (P : DistributedOptProblem m d) (ρ : ℝ)
    (W₁ W₂ : AgentVec m d) :
    consensusStep P ρ (W₁ + W₂) = consensusStep P ρ W₁ + consensusStep P ρ W₂ := by
  simp only [consensusStep_def, map_add, smul_add]
  abel

private theorem consensusStep_smul (P : DistributedOptProblem m d) (ρ c : ℝ) (W : AgentVec m d) :
    consensusStep P ρ (c • W) = c • consensusStep P ρ W := by
  simp only [consensusStep_def, map_smul, smul_sub, smul_comm ρ⁻¹ c]

private theorem consensusStep_comm (P : DistributedOptProblem m d) (ρ₁ ρ₂ : ℝ)
    (W : AgentVec m d) :
    consensusStep P ρ₁ (consensusStep P ρ₂ W) = consensusStep P ρ₂ (consensusStep P ρ₁ W) := by
  simp only [consensusStep_def, map_sub, map_smul, smul_sub, smul_comm ρ₁⁻¹ ρ₂⁻¹]
  abel

private theorem foldl_consensusStep_zero (P : DistributedOptProblem m d) :
    ∀ L : List ℝ, L.foldl (fun W ρ ↦ consensusStep P ρ W) 0 = 0
  | [] => rfl
  | ρ :: L => by
      simp only [List.foldl_cons, consensusStep_zero]
      exact foldl_consensusStep_zero P L

private theorem foldl_consensusStep_add (P : DistributedOptProblem m d) :
    ∀ (L : List ℝ) (W₁ W₂ : AgentVec m d),
      L.foldl (fun W ρ ↦ consensusStep P ρ W) (W₁ + W₂) =
        L.foldl (fun W ρ ↦ consensusStep P ρ W) W₁ +
          L.foldl (fun W ρ ↦ consensusStep P ρ W) W₂
  | [], _, _ => rfl
  | ρ :: L, W₁, W₂ => by
      simp only [List.foldl_cons, consensusStep_add]
      exact foldl_consensusStep_add P L _ _

private theorem foldl_consensusStep_smul (P : DistributedOptProblem m d) :
    ∀ (L : List ℝ) (c : ℝ) (W : AgentVec m d),
      L.foldl (fun W ρ ↦ consensusStep P ρ W) (c • W) =
        c • L.foldl (fun W ρ ↦ consensusStep P ρ W) W
  | [], _, _ => rfl
  | ρ :: L, c, W => by
      simp only [List.foldl_cons, consensusStep_smul]
      exact foldl_consensusStep_smul P L c _

private theorem foldl_consensusStep_sum (P : DistributedOptProblem m d) (L : List ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → AgentVec m d) :
    L.foldl (fun W ρ ↦ consensusStep P ρ W) (∑ k ∈ s, f k) =
      ∑ k ∈ s, L.foldl (fun W ρ ↦ consensusStep P ρ W) (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [foldl_consensusStep_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, foldl_consensusStep_add, ih]

private theorem foldl_consensusStep_eq_zero_of_mem (P : DistributedOptProblem m d) {ρ : ℝ}
    {W : AgentVec m d} (hW : consensusStep P ρ W = 0) :
    ∀ {L : List ℝ}, ρ ∈ L → L.foldl (fun W' ρ' ↦ consensusStep P ρ' W') W = 0
  | [], hmem => absurd hmem List.not_mem_nil
  | a :: L, hmem => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [hW]
        exact foldl_consensusStep_zero P L
      · refine foldl_consensusStep_eq_zero_of_mem P ?_ hmem'
        rw [consensusStep_comm, hW, consensusStep_zero]

omit [NeZero m] in
private theorem consensusProj_zero : consensusProj (m := m) (d := d) 0 = 0 := by
  ext i r
  simp [consensusProj_apply, agentAvg_def]

omit [NeZero m] in
private theorem consensusProj_add (W₁ W₂ : AgentVec m d) :
    consensusProj (W₁ + W₂) = consensusProj W₁ + consensusProj W₂ := by
  ext i r
  simp [consensusProj_apply, agentAvg_def, Finset.sum_add_distrib, smul_add]

omit [NeZero m] in
private theorem consensusProj_smul (c : ℝ) (W : AgentVec m d) :
    consensusProj (c • W) = c • consensusProj W := by
  ext i r
  simp only [consensusProj_apply, agentAvg_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  simp_rw [mul_left_comm]

omit [NeZero m] in
private theorem consensusProj_sum {ι : Type*} (s : Finset ι) (f : ι → AgentVec m d) :
    consensusProj (∑ k ∈ s, f k) = ∑ k ∈ s, consensusProj (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [consensusProj_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, consensusProj_add, ih]

private noncomputable def eigenModeVec (P : DistributedOptProblem m d) (j : Fin m) (r : Fin d) :
    AgentVec m d :=
  WithLp.toLp 2 fun i : Fin m ↦
    WithLp.toLp 2 fun s : Fin d ↦
      if s = r then (P.graph.isHermitian_laplacian.eigenvectorBasis j).ofLp i else 0

private theorem kronId_laplacian_eigenModeVec (P : DistributedOptProblem m d) (j : Fin m)
    (r : Fin d) :
    kronId P.graph.laplacian (eigenModeVec P j r) =
      P.graph.isHermitian_laplacian.eigenvalues j • eigenModeVec P j r := by
  let hH := P.graph.isHermitian_laplacian
  ext i s
  simp only [kronId_apply, eigenModeVec, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  by_cases hs : s = r
  · subst hs
    simp only [↓reduceIte]
    have hmul := congr_fun (hH.mulVec_eigenvectorBasis j) i
    have hmv : (P.graph.laplacian *ᵥ (hH.eigenvectorBasis j).ofLp) i =
        ∑ k : Fin m, P.graph.laplacian i k * (hH.eigenvectorBasis j).ofLp k := rfl
    rw [hmv, Pi.smul_apply, smul_eq_mul] at hmul
    exact hmul
  · simp [hs]

private theorem finiteConsensusLoop_eigenModeVec_eq_consensusProj
    (P : DistributedOptProblem m d) (j : Fin m) (r : Fin d) :
    finiteConsensusLoop P (eigenModeVec P j r) = consensusProj (eigenModeVec P j r) := by
  let hH := P.graph.isHermitian_laplacian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  by_cases hev : ev j = 0
  · have heig0 : P.graph.isHermitian_laplacian.eigenvalues j = 0 := hev
    have hlap0 : kronId P.graph.laplacian (eigenModeVec P j r) = 0 := by
      rw [kronId_laplacian_eigenModeVec, heig0, zero_smul]
    have hloop : ∀ L : List ℝ,
        L.foldl (fun W ρ ↦ consensusStep P ρ W) (eigenModeVec P j r) =
          eigenModeVec P j r := by
      intro L
      induction L with
      | nil => rfl
      | cons ρ L ih =>
          simp only [List.foldl_cons, consensusStep_def, hlap0, smul_zero, sub_zero]
          exact ih
    have hquad : (b j).ofLp ⬝ᵥ (P.graph.laplacian *ᵥ (b j).ofLp) = 0 := by
      rw [hH.mulVec_eigenvectorBasis j, show hH.eigenvalues j = 0 from hev, zero_smul,
        dotProduct_zero]
    have hconst :=
      (P.graph.laplacian_quad_eq_zero_iff_const P.graph_connected (b j).ofLp).mp hquad
    let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
    let cvec : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun s : Fin d ↦ if s = r then (b j).ofLp i₀ else 0
    have hmode_const : eigenModeVec P j r = constAgent cvec := by
      ext i s
      simp only [eigenModeVec, constAgent_apply, cvec]
      split_ifs with hs
      · exact hconst i i₀
      · rfl
    rw [finiteConsensusLoop_def, hloop, hmode_const, consensusProj_constAgent]
  · have heig_ne : P.graph.isHermitian_laplacian.eigenvalues j ≠ 0 := hev
    have hmem : ev j ∈ nonzeroLaplacianEigs P :=
      (mem_nonzeroLaplacianEigs_iff P (ev j)).mpr ⟨hev, j, rfl⟩
    have hstep0 : consensusStep P (ev j) (eigenModeVec P j r) = 0 := by
      rw [consensusStep_def, kronId_laplacian_eigenModeVec, smul_smul, inv_mul_cancel₀ heig_ne,
        one_smul, sub_self]
    have horth : (1 : Fin m → ℝ) ⬝ᵥ (P.graph.laplacian *ᵥ (b j).ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, P.graph.vecMul_one_laplacian, zero_dotProduct]
    rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, mul_eq_zero] at horth
    have hsum0 : ∑ k : Fin m, (b j).ofLp k = 0 := by
      simpa [dotProduct] using horth.resolve_left hev
    have hproj0 : consensusProj (eigenModeVec P j r) = 0 := by
      ext i s
      simp only [consensusProj_apply, agentAvg_def, eigenModeVec, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
      split_ifs with hs
      · rw [hsum0, mul_zero]
      · simp
    rw [finiteConsensusLoop_def, foldl_consensusStep_eq_zero_of_mem P hstep0 hmem, hproj0]

/-- Exact finite-step consensus projection identity (`\eqref{eq:finite-consensus-projector}`):
for every $Z \in \mathbb{R}^{md}$, `finiteConsensusLoop P Z = consensusProj Z`. -/
theorem finiteConsensusLoop_eq_consensusProj (P : DistributedOptProblem m d) (Z : AgentVec m d) :
    finiteConsensusLoop P Z = consensusProj Z := by
  let hH := P.graph.isHermitian_laplacian
  let b := hH.eigenvectorBasis
  let coordVec : Fin d → EuclideanSpace ℝ (Fin m) :=
    fun r ↦ WithLp.toLp 2 fun i : Fin m ↦ Z i r
  have hdecomp : Z = ∑ r : Fin d, ∑ j : Fin m, b.repr (coordVec r) j • eigenModeVec P j r := by
    ext i s
    have hrepr : ∑ j : Fin m, (b.repr (coordVec s)).ofLp j * (b j).ofLp i = Z i s := by
      have hvec := congr_arg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (b.sum_repr (coordVec s))
      simpa [coordVec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hvec
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      eigenModeVec]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m,
        (∑ r : Fin d, (b.repr (coordVec r)).ofLp j * if s = r then (b j).ofLp i else 0) =
          (b.repr (coordVec s)).ofLp j * (b j).ofLp i := by
      intro j
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
      · intro r _ hrs
        simp [Ne.symm hrs]
      · intro hs_mem
        exact absurd (Finset.mem_univ s) hs_mem
    exact (Finset.sum_congr rfl fun j _ ↦ hinner j).trans hrepr |>.symm
  conv_lhs => rw [hdecomp, finiteConsensusLoop_def]
  conv_rhs => rw [hdecomp]
  simp only [foldl_consensusStep_sum, foldl_consensusStep_smul, consensusProj_sum,
    consensusProj_smul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← finiteConsensusLoop_def, finiteConsensusLoop_eigenModeVec_eq_consensusProj]

end FiniteConsensus

/-! ### 2. Nesterov Acceleration Momentum Sequence -/

section NesterovMomentum

/-- Nesterov momentum sequence $\theta_{k+1}$ (`\main.tex:747, 774-776`), indexed from $0$ so
that `nesterovTheta 0` represents $\theta_1 = 1$ and
$\theta_{k+1} = \frac{1 + \sqrt{1 + 4\theta_k^2}}{2}$. -/
noncomputable def nesterovTheta : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * nesterovTheta k ^ 2)) / 2

@[simp]
theorem nesterovTheta_zero : nesterovTheta 0 = 1 := by
  unfold nesterovTheta
  rfl

theorem nesterovTheta_succ (k : ℕ) :
    nesterovTheta (k + 1) = (1 + Real.sqrt (1 + 4 * nesterovTheta k ^ 2)) / 2 := by
  rw [nesterovTheta]

/-- Lower bound $1 \le \theta_{k+1}$ for all $k \ge 0$. -/
theorem one_le_nesterovTheta : ∀ k : ℕ, 1 ≤ nesterovTheta k
  | 0 => by
      rw [nesterovTheta_zero]
  | k + 1 => by
      have ih := one_le_nesterovTheta k
      have hsq : 1 ≤ nesterovTheta k ^ 2 := by nlinarith
      have hrad : (1 : ℝ) ≤ Real.sqrt (1 + 4 * nesterovTheta k ^ 2) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 4 * nesterovTheta k ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rw [nesterovTheta_succ]
      linarith

theorem nesterovTheta_pos (k : ℕ) : 0 < nesterovTheta k :=
  lt_of_lt_of_le zero_lt_one (one_le_nesterovTheta k)

/-- Fundamental quadratic identity $\theta_{k+1}^2 - \theta_{k+1} = \theta_k^2$
(`\main.tex:872`). -/
theorem nesterovTheta_sq_sub (k : ℕ) :
    nesterovTheta (k + 1) ^ 2 - nesterovTheta (k + 1) = nesterovTheta k ^ 2 := by
  have hnonneg : 0 ≤ 1 + 4 * nesterovTheta k ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + 4 * nesterovTheta k ^ 2) ^ 2 = 1 + 4 * nesterovTheta k ^ 2 :=
    Real.sq_sqrt hnonneg
  rw [nesterovTheta_succ]
  linear_combination (1 / 4 : ℝ) * hsqrt

/-- Linear lower growth $\theta_{k+1} \ge \frac{k + 2}{2}$ (equivalently $\theta_n \ge
\frac{n + 1}{2}$ for $n \ge 1$, `\main.tex:883`). -/
theorem half_add_two_le_nesterovTheta : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ nesterovTheta k
  | 0 => by
      rw [nesterovTheta_zero]
      norm_num
  | k + 1 => by
      have ih := half_add_two_le_nesterovTheta k
      have hnonneg : (0 : ℝ) ≤ ((k : ℝ) + 2) / 2 := by positivity
      have hsq_le : (((k : ℝ) + 2) / 2) ^ 2 ≤ nesterovTheta k ^ 2 :=
        pow_le_pow_left₀ hnonneg ih 2
      have hquad := nesterovTheta_sq_sub k
      have hpos_shift : (0 : ℝ) ≤ nesterovTheta (k + 1) - 1 / 2 := by
        linarith [one_le_nesterovTheta (k + 1)]
      have hsq_shift : (((k : ℝ) + 2) / 2) ^ 2 ≤ (nesterovTheta (k + 1) - 1 / 2) ^ 2 := by
        nlinarith
      have hshift_le : ((k : ℝ) + 2) / 2 ≤ nesterovTheta (k + 1) - 1 / 2 := by
        nlinarith
      push_cast
      linarith

end NesterovMomentum

/-! ### 3. Double-Loop Algorithm and Theorem 3 -/

section DoubleLoopAlgorithm

variable {m d : ℕ} [NeZero m]

private noncomputable def doubleLoopState (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) :
    ℕ → AgentVec m d × AgentVec m d
  | 0 =>
      let X0 := finiteConsensusLoop P Xi0
      (X0, X0)
  | 1 =>
      let Y1 := finiteConsensusLoop P Xi0
      let X1 := Y1 - P.L_f⁻¹ • finiteConsensusLoop P (gradient (aggObj P.f) Y1)
      (X1, Y1)
  | n + 2 =>
      let prev := doubleLoopState P Xi0 (n + 1)
      let prev2 := doubleLoopState P Xi0 n
      let Xk := prev.1
      let Xkm1 := prev2.1
      let beta := (nesterovTheta n - 1) / nesterovTheta (n + 1)
      let Ykp1 := Xk + beta • (Xk - Xkm1)
      let Xkp1 := Ykp1 - P.L_f⁻¹ • finiteConsensusLoop P (gradient (aggObj P.f) Ykp1)
      (Xkp1, Ykp1)

/-- Primal iterate sequence $\{X^k\}_{k \ge 0}$ generated by the double-loop algorithm
(`\main.tex:743-786`). -/
noncomputable def doubleLoopX (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) (k : ℕ) :
    AgentVec m d :=
  (doubleLoopState P Xi0 k).1

/-- Extrapolated sequence $\{Y^k\}_{k \ge 0}$ generated by the double-loop algorithm,
initialized at $Y^1 = \mathsf{J} \Xi^0$ (`\main.tex:746, 779-784`). -/
noncomputable def doubleLoopY (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) (k : ℕ) :
    AgentVec m d :=
  (doubleLoopState P Xi0 k).2

theorem doubleLoopX_zero (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) :
    doubleLoopX P Xi0 0 = finiteConsensusLoop P Xi0 := by
  unfold doubleLoopX doubleLoopState
  rfl

theorem doubleLoopY_one (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) :
    doubleLoopY P Xi0 1 = finiteConsensusLoop P Xi0 := by
  unfold doubleLoopY doubleLoopState
  rfl

theorem doubleLoopX_succ (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) (k : ℕ) :
    doubleLoopX P Xi0 (k + 1) =
      doubleLoopY P Xi0 (k + 1) -
        P.L_f⁻¹ • finiteConsensusLoop P (gradient (aggObj P.f) (doubleLoopY P Xi0 (k + 1))) := by
  cases k <;> unfold doubleLoopX doubleLoopY <;> rw [doubleLoopState]

theorem doubleLoopY_succ_succ (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) (n : ℕ) :
    doubleLoopY P Xi0 (n + 2) =
      doubleLoopX P Xi0 (n + 1) +
        ((nesterovTheta n - 1) / nesterovTheta (n + 1)) •
          (doubleLoopX P Xi0 (n + 1) - doubleLoopX P Xi0 n) := by
  unfold doubleLoopY doubleLoopX
  rw [doubleLoopState]

private noncomputable def avgObj (P : DistributedOptProblem m d) (z : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ((m : ℝ)⁻¹) * sumObj P.f z

private theorem avgObj_differentiable (P : DistributedOptProblem m d) :
    Differentiable ℝ (avgObj P) :=
  P.sumObj_differentiable.const_mul ((m : ℝ)⁻¹)

private theorem avgObj_convex (P : DistributedOptProblem m d) :
    ConvexOn ℝ Set.univ (avgObj P) :=
  P.sumObj_convex.smul (inv_nonneg.mpr (Nat.cast_nonneg m))

private theorem gradient_avgObj_eq (P : DistributedOptProblem m d)
    (z : EuclideanSpace ℝ (Fin d)) :
    gradient (avgObj P) z = ((m : ℝ)⁻¹) • ∑ i : Fin m, gradient (P.f i) z := by
  rw [← gradient_sumObj_eq P.f_differentiable]
  have hhas : HasGradientAt (avgObj P) (((m : ℝ)⁻¹) • gradient (sumObj P.f) z) z := by
    rw [hasGradientAt_iff_tendsto]
    have hf := (P.sumObj_differentiable z).hasGradientAt.hasFDerivAt.const_smul ((m : ℝ)⁻¹)
    rw [hasFDerivAt_iff_tendsto] at hf
    convert hf using 2 with w
    simp [avgObj, smul_eq_mul, inner_smul_left]
  exact hhas.gradient

private theorem consensusProj_gradient_aggObj_constAgent (P : DistributedOptProblem m d)
    (y : EuclideanSpace ℝ (Fin d)) :
    consensusProj (gradient (aggObj P.f) (constAgent y)) = constAgent (gradient (avgObj P) y) := by
  rw [consensusProj_def]
  congr 1
  rw [agentAvg_def, gradient_avgObj_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_aggObj_apply P.f_differentiable, constAgent_apply]

private theorem avgObj_xStar_le (P : DistributedOptProblem m d) (z : EuclideanSpace ℝ (Fin d)) :
    avgObj P P.xStar ≤ avgObj P z :=
  mul_le_mul_of_nonneg_left (P.isMinOn_sumObj trivial) (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Smooth convex descent lemma for the averaged objective $\phi(z) = m^{-1} \sum_{i=1}^m f_i(z)$
with step $p(y) = y - L_f^{-1} \nabla \phi(y)$ (`\main.tex:857-865`):
$\phi(z) - \phi(p(y)) \ge \frac{L_f}{2} \|p(y) - y\|^2 + L_f \langle y - z, p(y) - y \rangle$. -/
private theorem avgObj_smooth_convex_descent (P : DistributedOptProblem m d)
    (y z : EuclideanSpace ℝ (Fin d)) :
    (P.L_f / 2) * ‖(y - P.L_f⁻¹ • gradient (avgObj P) y) - y‖ ^ 2 +
        P.L_f * ⟪y - z, (y - P.L_f⁻¹ • gradient (avgObj P) y) - y⟫_ℝ ≤
      avgObj P z - avgObj P (y - P.L_f⁻¹ • gradient (avgObj P) y) := by
  set py := y - P.L_f⁻¹ • gradient (avgObj P) y
  have hconv := bregmanDiv_nonneg_of_convexOn (avgObj_convex P)
    (fun w ↦ avgObj_differentiable P w) z y
  have hsmooth := bregmanDiv_le_half_mul_norm_sq (fun w ↦ avgObj_differentiable P w)
    P.avg_sumObj_smooth py y
  rw [bregmanDiv_def] at hconv hsmooth
  have hgrad : gradient (avgObj P) y = (-P.L_f) • (py - y) := by
    have hdiff : py - y = (-P.L_f⁻¹) • gradient (avgObj P) y := by
      simp only [py, neg_smul]
      abel
    rw [hdiff, smul_smul, neg_mul_neg, mul_inv_cancel₀ P.L_f_pos.ne', one_smul]
  have hsplit : z - y = -(y - z) := (neg_sub y z).symm
  have hinner_diff : ⟪gradient (avgObj P) y, z - y⟫_ℝ - ⟪gradient (avgObj P) y, py - y⟫_ℝ =
      P.L_f * ⟪y - z, py - y⟫_ℝ + P.L_f * ‖py - y‖ ^ 2 := by
    rw [hsplit, hgrad, inner_smul_left, inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm (py - y) (y - z)]
    simp only [conj_trivial]
    ring
  linarith

private noncomputable def reducedState (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x0, x0)
  | 1 =>
      let x1 := x0 - P.L_f⁻¹ • gradient (avgObj P) x0
      (x1, x0)
  | n + 2 =>
      let prev := reducedState P x0 (n + 1)
      let prev2 := reducedState P x0 n
      let xk := prev.1
      let xkm1 := prev2.1
      let beta := (nesterovTheta n - 1) / nesterovTheta (n + 1)
      let ykp1 := xk + beta • (xk - xkm1)
      let xkp1 := ykp1 - P.L_f⁻¹ • gradient (avgObj P) ykp1
      (xkp1, ykp1)

private noncomputable def reducedX (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (reducedState P x0 k).1

private noncomputable def reducedY (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (reducedState P x0 k).2

private theorem reducedX_zero (P : DistributedOptProblem m d) (x0 : EuclideanSpace ℝ (Fin d)) :
    reducedX P x0 0 = x0 :=
  rfl

private theorem reducedY_one (P : DistributedOptProblem m d) (x0 : EuclideanSpace ℝ (Fin d)) :
    reducedY P x0 1 = x0 :=
  rfl

private theorem reducedX_succ (P : DistributedOptProblem m d) (x0 : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    reducedX P x0 (k + 1) =
      reducedY P x0 (k + 1) - P.L_f⁻¹ • gradient (avgObj P) (reducedY P x0 (k + 1)) := by
  cases k <;> rfl

private theorem reducedY_succ_succ (P : DistributedOptProblem m d) (x0 : EuclideanSpace ℝ (Fin d))
    (n : ℕ) :
    reducedY P x0 (n + 2) =
      reducedX P x0 (n + 1) +
        ((nesterovTheta n - 1) / nesterovTheta (n + 1)) •
          (reducedX P x0 (n + 1) - reducedX P x0 n) :=
  rfl

private theorem doubleLoopState_eq_constAgent (P : DistributedOptProblem m d)
    (Xi0 : AgentVec m d) :
    ∀ k : ℕ,
      doubleLoopState P Xi0 k =
        (constAgent (reducedX P (agentAvg Xi0) k), constAgent (reducedY P (agentAvg Xi0) k))
  | 0 => by
      have h0 : finiteConsensusLoop P Xi0 = constAgent (agentAvg Xi0) := by
        rw [finiteConsensusLoop_eq_consensusProj, consensusProj_def]
      simp [doubleLoopState, reducedX, reducedY, reducedState, h0]
  | 1 => by
      have h0 : finiteConsensusLoop P Xi0 = constAgent (agentAvg Xi0) := by
        rw [finiteConsensusLoop_eq_consensusProj, consensusProj_def]
      have hg : finiteConsensusLoop P (gradient (aggObj P.f) (constAgent (agentAvg Xi0))) =
          constAgent (gradient (avgObj P) (agentAvg Xi0)) := by
        rw [finiteConsensusLoop_eq_consensusProj, consensusProj_gradient_aggObj_constAgent]
      simp only [doubleLoopState, reducedX, reducedY, reducedState, h0, hg, constAgent_smul,
        constAgent_sub]
  | n + 2 => by
      have ih1 := doubleLoopState_eq_constAgent P Xi0 (n + 1)
      have ih0 := doubleLoopState_eq_constAgent P Xi0 n
      have hX1 :
          (doubleLoopState P Xi0 (n + 1)).1 = constAgent (reducedX P (agentAvg Xi0) (n + 1)) :=
        congr_arg Prod.fst ih1
      have hX0 : (doubleLoopState P Xi0 n).1 = constAgent (reducedX P (agentAvg Xi0) n) :=
        congr_arg Prod.fst ih0
      have hy : (doubleLoopState P Xi0 (n + 1)).1 +
          ((nesterovTheta n - 1) / nesterovTheta (n + 1)) •
            ((doubleLoopState P Xi0 (n + 1)).1 - (doubleLoopState P Xi0 n).1) =
          constAgent (reducedY P (agentAvg Xi0) (n + 2)) := by
        rw [hX1, hX0, reducedY_succ_succ, ← constAgent_sub, ← constAgent_smul, ← constAgent_add]
      have hg : finiteConsensusLoop P
          (gradient (aggObj P.f) (constAgent (reducedY P (agentAvg Xi0) (n + 2)))) =
          constAgent (gradient (avgObj P) (reducedY P (agentAvg Xi0) (n + 2))) := by
        rw [finiteConsensusLoop_eq_consensusProj, consensusProj_gradient_aggObj_constAgent]
      simp only [doubleLoopState, reducedX, reducedY]
      rw [hy, hg, ← constAgent_smul, ← constAgent_sub]
      rfl

/-- Exact consensus invariance of the double-loop algorithm:
for every $k \ge 0$, $X^k = \mathbf{1}_m \otimes x^k$ with $x^0 = m^{-1} \sum_{i=1}^m \xi_i^0$. -/
theorem doubleLoopX_eq_constAgent (P : DistributedOptProblem m d) (Xi0 : AgentVec m d) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin d),
      x 0 = agentAvg Xi0 ∧ ∀ k : ℕ, doubleLoopX P Xi0 k = constAgent (x k) :=
  ⟨reducedX P (agentAvg Xi0), rfl,
    fun k ↦ congr_arg Prod.fst (doubleLoopState_eq_constAgent P Xi0 k)⟩

private theorem reduced_lyapunov_base (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    let x1 := reducedX P x0 1
    let v1 := avgObj P x1 - avgObj P P.xStar
    let u1 := nesterovTheta 0 • x1 - (nesterovTheta 0 - 1) • x0 - P.xStar
    (2 / P.L_f) * v1 + ‖u1‖ ^ 2 ≤ ‖x0 - P.xStar‖ ^ 2 := by
  intro x1 v1 u1
  have hx1_eq : x1 = x0 - P.L_f⁻¹ • gradient (avgObj P) x0 := rfl
  have hdesc := avgObj_smooth_convex_descent P x0 P.xStar
  rw [← hx1_eq] at hdesc
  have hu1_eq : u1 = x1 - P.xStar := by
    simp only [u1, nesterovTheta_zero, one_smul, sub_self, zero_smul, sub_zero]
  have hnorm_id : ‖x1 - x0‖ ^ 2 + 2 * ⟪x0 - P.xStar, x1 - x0⟫_ℝ =
      ‖x1 - P.xStar‖ ^ 2 - ‖x0 - P.xStar‖ ^ 2 := by
    have hvec : x1 - P.xStar = (x0 - P.xStar) + (x1 - x0) := by abel
    rw [hvec, norm_add_sq_real]
    ring
  have hscaled := mul_le_mul_of_nonneg_left hdesc
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.L_f_pos.le)
  have hcancel : (2 / P.L_f) * ((P.L_f / 2) * ‖x1 - x0‖ ^ 2 + P.L_f * ⟪x0 - P.xStar, x1 - x0⟫_ℝ) =
      ‖x1 - x0‖ ^ 2 + 2 * ⟪x0 - P.xStar, x1 - x0⟫_ℝ := by
    field_simp [P.L_f_pos.ne']
  rw [hcancel, hnorm_id, ← hu1_eq] at hscaled
  linarith

private theorem reduced_lyapunov_step (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    let xk := reducedX P x0 (n + 1)
    let xkm1 := reducedX P x0 n
    let xkp1 := reducedX P x0 (n + 2)
    let vk := avgObj P xk - avgObj P P.xStar
    let vkp1 := avgObj P xkp1 - avgObj P P.xStar
    let uk := nesterovTheta n • xk - (nesterovTheta n - 1) • xkm1 - P.xStar
    let ukp1 := nesterovTheta (n + 1) • xkp1 - (nesterovTheta (n + 1) - 1) • xk - P.xStar
    (2 * nesterovTheta (n + 1) ^ 2 / P.L_f) * vkp1 + ‖ukp1‖ ^ 2 ≤
      (2 * nesterovTheta n ^ 2 / P.L_f) * vk + ‖uk‖ ^ 2 := by
  intro xk xkm1 xkp1 vk vkp1 uk ukp1
  set ykp1 := reducedY P x0 (n + 2)
  set dkp1 := xkp1 - ykp1
  set t1 := nesterovTheta n
  set t2 := nesterovTheta (n + 1)
  have ht2_pos : 0 < t2 := nesterovTheta_pos (n + 1)
  have ht2_ge1 : 1 ≤ t2 := one_le_nesterovTheta (n + 1)
  have ht_rel : t2 ^ 2 - t2 = t1 ^ 2 := nesterovTheta_sq_sub n
  have hy_eq : ykp1 = xk + ((t1 - 1) / t2) • (xk - xkm1) := reducedY_succ_succ P x0 n
  have hxkp1_eq : xkp1 = ykp1 - P.L_f⁻¹ • gradient (avgObj P) ykp1 := reducedX_succ P x0 (n + 1)
  have hu_rel1 : t2 • ykp1 - (t2 - 1) • xk - P.xStar = uk := by
    have hmul : t2 • ykp1 = t2 • xk + (t1 - 1) • (xk - xkm1) := by
      rw [hy_eq, smul_add, smul_smul, mul_div_cancel₀ _ ht2_pos.ne']
    rw [hmul]
    dsimp only [uk]
    module
  have hu_rel2 : ukp1 = uk + t2 • dkp1 := by
    rw [← hu_rel1]
    dsimp only [ukp1, dkp1]
    rw [smul_sub]
    abel
  have hdesc1 := avgObj_smooth_convex_descent P ykp1 P.xStar
  have hdesc2 := avgObj_smooth_convex_descent P ykp1 xk
  rw [← hxkp1_eq] at hdesc1 hdesc2
  have hw1 := mul_le_mul_of_nonneg_left hdesc1 ht2_pos.le
  have hw2 := mul_le_mul_of_nonneg_left hdesc2 (mul_nonneg ht2_pos.le (sub_nonneg.mpr ht2_ge1))
  have hcomb := add_le_add hw1 hw2
  have hlhs_alg :
      t2 * ((P.L_f / 2) * ‖dkp1‖ ^ 2 + P.L_f * ⟪ykp1 - P.xStar, dkp1⟫_ℝ) +
        t2 * (t2 - 1) * ((P.L_f / 2) * ‖dkp1‖ ^ 2 + P.L_f * ⟪ykp1 - xk, dkp1⟫_ℝ) =
      (P.L_f / 2) * (t2 ^ 2 * ‖dkp1‖ ^ 2 + 2 * ⟪uk, t2 • dkp1⟫_ℝ) := by
    have hinner_comb :
        t2 * ⟪ykp1 - P.xStar, dkp1⟫_ℝ + t2 * (t2 - 1) * ⟪ykp1 - xk, dkp1⟫_ℝ =
          ⟪uk, t2 • dkp1⟫_ℝ := by
      have hvec :
          t2 • (ykp1 - P.xStar) + (t2 * (t2 - 1)) • (ykp1 - xk) = t2 • uk := by
        rw [← hu_rel1]
        module
      calc
        t2 * ⟪ykp1 - P.xStar, dkp1⟫_ℝ + t2 * (t2 - 1) * ⟪ykp1 - xk, dkp1⟫_ℝ
          = ⟪t2 • (ykp1 - P.xStar) + (t2 * (t2 - 1)) • (ykp1 - xk), dkp1⟫_ℝ := by
              rw [inner_add_left, inner_smul_left, inner_smul_left]
              simp only [conj_trivial]
        _ = ⟪t2 • uk, dkp1⟫_ℝ := by rw [hvec]
        _ = ⟪uk, t2 • dkp1⟫_ℝ := by
              rw [inner_smul_left, inner_smul_right]
              simp only [conj_trivial]
    calc
      t2 * ((P.L_f / 2) * ‖dkp1‖ ^ 2 + P.L_f * ⟪ykp1 - P.xStar, dkp1⟫_ℝ) +
          t2 * (t2 - 1) * ((P.L_f / 2) * ‖dkp1‖ ^ 2 + P.L_f * ⟪ykp1 - xk, dkp1⟫_ℝ)
        = (P.L_f / 2) * (t2 ^ 2 * ‖dkp1‖ ^ 2 +
            2 * (t2 * ⟪ykp1 - P.xStar, dkp1⟫_ℝ + t2 * (t2 - 1) * ⟪ykp1 - xk, dkp1⟫_ℝ)) := by
            ring
      _ = (P.L_f / 2) * (t2 ^ 2 * ‖dkp1‖ ^ 2 + 2 * ⟪uk, t2 • dkp1⟫_ℝ) := by
            rw [hinner_comb]
  have hrhs_alg :
      t2 * (avgObj P P.xStar - avgObj P xkp1) +
        t2 * (t2 - 1) * (avgObj P xk - avgObj P xkp1) =
      t1 ^ 2 * vk - t2 ^ 2 * vkp1 := by
    dsimp only [vk, vkp1]
    linear_combination (avgObj P xk - avgObj P P.xStar) * ht_rel
  rw [hlhs_alg, hrhs_alg] at hcomb
  have hscaled := mul_le_mul_of_nonneg_left hcomb
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) P.L_f_pos.le)
  have hcancel_lhs :
      (2 / P.L_f) * ((P.L_f / 2) * (t2 ^ 2 * ‖xkp1 - ykp1‖ ^ 2 + 2 * ⟪uk, t2 • (xkp1 - ykp1)⟫_ℝ)) =
        t2 ^ 2 * ‖xkp1 - ykp1‖ ^ 2 + 2 * ⟪uk, t2 • (xkp1 - ykp1)⟫_ℝ := by
    field_simp [P.L_f_pos.ne']
  have hcancel_rhs :
      (2 / P.L_f) * (t1 ^ 2 * vk - t2 ^ 2 * vkp1) =
        (2 * t1 ^ 2 / P.L_f) * vk - (2 * t2 ^ 2 / P.L_f) * vkp1 := by
    ring
  rw [hcancel_lhs, hcancel_rhs] at hscaled
  have hnorm_u : t2 ^ 2 * ‖xkp1 - ykp1‖ ^ 2 + 2 * ⟪uk, t2 • (xkp1 - ykp1)⟫_ℝ =
      ‖ukp1‖ ^ 2 - ‖uk‖ ^ 2 := by
    have hdk : t2 • (xkp1 - ykp1) = t2 • dkp1 := rfl
    rw [hdk, hu_rel2, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht2_pos.le]
    ring
  rw [hnorm_u] at hscaled
  linarith

private theorem reduced_lyapunov_bound (P : DistributedOptProblem m d)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ∀ n : ℕ,
      let xk := reducedX P x0 (n + 1)
      let xkm1 := reducedX P x0 n
      let vk := avgObj P xk - avgObj P P.xStar
      let uk := nesterovTheta n • xk - (nesterovTheta n - 1) • xkm1 - P.xStar
      (2 * nesterovTheta n ^ 2 / P.L_f) * vk + ‖uk‖ ^ 2 ≤ ‖x0 - P.xStar‖ ^ 2
  | 0 => by
      simpa [nesterovTheta_zero] using reduced_lyapunov_base P x0
  | n + 1 =>
      (reduced_lyapunov_step P x0 n).trans (reduced_lyapunov_bound P x0 n)

/-- **Theorem 3** (`\label{thm:double-loop-rate}`, `\eqref{eq:double-loop-objective-rate}`):
under Assumptions 1--3 (`DistributedOptProblem`), for every outer iteration $k \ge 1$, the
double-loop algorithm satisfies
$\left|\sum_{i=1}^m f_i(x_i^k) - f_\star\right| \le \frac{2 m L_f \|x^0 - x_\star\|^2}{(k + 1)^2}$
with $x^0 = \bar{\xi}^0$. -/
theorem double_loop_convergence_rate (P : DistributedOptProblem m d) (Xi0 : AgentVec m d)
    {k : ℕ} (hk : 1 ≤ k) :
    |aggObj P.f (doubleLoopX P Xi0 k) - P.fStar| ≤
      2 * (m : ℝ) * P.L_f * ‖agentAvg Xi0 - P.xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set x0 := agentAvg Xi0
  set xn1 := reducedX P x0 (n + 1)
  set vn1 := avgObj P xn1 - avgObj P P.xStar
  have hlyap := reduced_lyapunov_bound P x0 n
  dsimp only at hlyap
  have hvn1_nonneg : 0 ≤ vn1 := sub_nonneg.mpr (avgObj_xStar_le P xn1)
  have hlyap_v : (2 * nesterovTheta n ^ 2 / P.L_f) * vn1 ≤ ‖x0 - P.xStar‖ ^ 2 := by
    linarith [sq_nonneg ‖nesterovTheta n • xn1 - (nesterovTheta n - 1) • reducedX P x0 n - P.xStar‖]
  have htheta_lb : (((n + 1 : ℕ) : ℝ) + 1) / 2 ≤ nesterovTheta n := by
    have h := half_add_two_le_nesterovTheta n
    push_cast at h ⊢
    linarith
  have hhalf_nonneg : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
  have htheta_sq : ((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 ≤ nesterovTheta n ^ 2 :=
    pow_le_pow_left₀ hhalf_nonneg htheta_lb 2
  have hcoeff_le :
      2 * ((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 / P.L_f ≤ 2 * nesterovTheta n ^ 2 / P.L_f :=
    div_le_div_of_nonneg_right (by linarith) P.L_f_pos.le
  have hrate_avg :
      (2 * ((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 / P.L_f) * vn1 ≤ ‖x0 - P.xStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hcoeff_le hvn1_nonneg).trans hlyap_v
  have hk1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hvn1_le : vn1 ≤ 2 * P.L_f * ‖x0 - P.xStar‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hk1_pos)]
    have hrew : (2 * ((((n + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 / P.L_f) * vn1 =
        (vn1 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) / (2 * P.L_f) := by ring
    rw [hrew, div_le_iff₀ (mul_pos (by norm_num) P.L_f_pos)] at hrate_avg
    linarith
  have hX_eq : doubleLoopX P Xi0 (n + 1) = constAgent xn1 :=
    congr_arg Prod.fst (doubleLoopState_eq_constAgent P Xi0 (n + 1))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hgap_eq : aggObj P.f (doubleLoopX P Xi0 (n + 1)) - P.fStar = (m : ℝ) * vn1 := by
    rw [hX_eq, aggObj_constAgent]
    dsimp only [vn1, avgObj]
    change sumObj P.f xn1 - sumObj P.f P.xStar =
      (m : ℝ) * ((m : ℝ)⁻¹ * sumObj P.f xn1 - (m : ℝ)⁻¹ * sumObj P.f P.xStar)
    field_simp [hm_ne]
  have hgap_nonneg : 0 ≤ aggObj P.f (doubleLoopX P Xi0 (n + 1)) - P.fStar := by
    rw [hgap_eq]
    exact mul_nonneg (Nat.cast_nonneg m) hvn1_nonneg
  rw [abs_of_nonneg hgap_nonneg, hgap_eq]
  calc
    (m : ℝ) * vn1 ≤ (m : ℝ) * (2 * P.L_f * ‖x0 - P.xStar‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hvn1_le (Nat.cast_nonneg m)
    _ = 2 * (m : ℝ) * P.L_f * ‖x0 - P.xStar‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by ring

end DoubleLoopAlgorithm

end

end Papers.arxiv_2409_19279
