module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher L. Baldwin, "Sub-ballistic
   operator growth in spin chains with heavy-tailed random fields", arXiv:2409.17242 (v1),
   https://arxiv.org/abs/2409.17242, DOI: https://doi.org/10.1103/PhysRevB.111.184204. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17242.ConservedSpin
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local Lieb–Robinson Inequality at Strong Fields and Obstacle-Chain Iteration

This module formalizes Section III.A (Eqs. (34)–(41), Figs. 2–3) of Baldwin
(`arXiv:2409.17242v1`). Integrating the Duhamel formula for
$\overline{H}(s) = \overline{H}_{\mathrm{fix}, j}(s) + \overline{H}_{\mathrm{osc}, j}(s)$ by parts
and applying the Jacobi identity isolates a factor $1 / |h_j|$ together with the double commutator
$\overline{H}_B^{ac}$ and $\overline{H}$ supported on $[j - 2, j + 2]$. Inserting support
projectors and invoking the no-spreading property under $\overline{H}_{\mathrm{fix}, j}$ yields
the local obstacle inequalities (Eqs. (39)–(40)), whose iteration across $n$ spaced obstacle blocks
establishes the factorial and exponential bounds (Eqs. (41a)–(41b)).

## Main declarations

- `Papers.«arxiv-2409.17242».DisorderedSpinChain.blockCommOp`: commutator
  $[\overline{H}_B^{ac}(s), \overline{H}(s)]$, supported on $[j - 2, j + 2]$ with norm
  $\le 16 J^2$ (Eq. (36)).
- `Papers.«arxiv-2409.17242».hasDerivAt_superProp_comp_right`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.hasDerivAt_fixedHamiltonian_interaction_picture`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformed_superProp_duhamel_eq`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformed_superProp_ibp_eq`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.projSuperop_transformed_superProp_ibp_eq`:
  interaction-picture differential equation, Duhamel integral formula, integration by parts,
  Jacobi identity, and projector insertions (Eqs. (31)–(38)).
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.couplingConstant`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight_obstacle_le_split`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight_obstacle_le`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight_obstacle_le_of_lt`:
  local obstacle inequalities (Eqs. (39)–(40)).
- `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight_le_factorial_of_obstacles`,
  `Papers.«arxiv-2409.17242».DisorderedSpinChain.transformedWeight_le_exp_of_obstacles`:
  obstacle-chain factorial and exponential Lieb–Robinson bounds (Eqs. (41a)–(41b)).

## Source correspondence

- `main.tex` (`arXiv:2409.17242v1`, Sec. III.A):
  - Eqs. (31)–(38): `hasDerivAt_fixedHamiltonian_interaction_picture`,
    `transformed_superProp_duhamel_eq`, `transformed_superProp_ibp_eq`, `blockCommOp`,
    `norm_blockCommOp_le`, `projSuperop_transformed_superProp_ibp_eq`.
  - Eqs. (39)–(40): `transformedWeight_obstacle_le_split`, `couplingConstant`,
    `transformedWeight_obstacle_le`.
  - Eqs. (41a)–(41b), Figs. 2–3: `transformedWeight_le_factorial_of_obstacles`,
    `transformedWeight_le_exp_of_obstacles`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace
open PaperLib.QuantumInformation MeasureTheory intervalIntegral

namespace Papers.arxiv_2409_17242

section PropagatorHelpers

/-- Chain rule for the right time argument of `superProp H t r (X r)`. -/
lemma hasDerivAt_superProp_comp_right {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hsa : ∀ u, (H u).adjoint = H u) (t r : ℝ)
    {X : ℝ → SpinChainOp N d} {X' : SpinChainOp N d} (hX : HasDerivAt X X' r) :
    HasDerivAt (fun u ↦ superProp H t u (X u))
      (superProp H t r (X' - liouvillian H r (X r))) r := by
  set V := backwardSchrodingerProp H
  have hV : HasDerivAt V ((Complex.I • H r) * V r) r := hasDerivAt_backwardSchrodingerProp hH r
  have hVa : HasDerivAt (fun u ↦ (V u).adjoint) (-(Complex.I • ((V r).adjoint * H r))) r :=
    (hasDerivAt_adjoint hV).congr_deriv (adjoint_I_smul_mul (hsa r))
  have hmid : HasDerivAt (fun u ↦ ((V u).adjoint * X u) * V u)
      (((-(Complex.I • ((V r).adjoint * H r))) * X r + (V r).adjoint * X') * V r +
        ((V r).adjoint * X r) * ((Complex.I • H r) * V r)) r :=
    (hVa.mul hX).mul hV
  have hfull := (hmid.const_mul (V t)).mul_const (V t).adjoint
  have heq : (fun u ↦ V t * (((V u).adjoint * X u) * V u) * (V t).adjoint) =
      fun u ↦ superProp H t u (X u) := by
    funext u
    simp only [superProp_def, V, mul_assoc]
  rw [heq] at hfull
  refine hfull.congr_deriv ?_
  have hmid_eq :
      ((-(Complex.I • ((V r).adjoint * H r))) * X r + (V r).adjoint * X') * V r +
        ((V r).adjoint * X r) * ((Complex.I • H r) * V r) =
      (V r).adjoint * ((X' - liouvillian H r (X r)) * V r) := by
    rw [liouvillian_apply, add_mul, sub_mul, mul_sub,
      neg_mul, neg_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      sub_mul, mul_sub, smul_sub]
    simp only [mul_assoc]
    abel
  calc V t * (((-(Complex.I • ((V r).adjoint * H r))) * X r + (V r).adjoint * X') * V r +
          ((V r).adjoint * X r) * ((Complex.I • H r) * V r)) * (V t).adjoint
      = V t * ((V r).adjoint * ((X' - liouvillian H r (X r)) * V r)) * (V t).adjoint := by
          rw [hmid_eq]
    _ = superProp H t r (X' - liouvillian H r (X r)) := by
          simp only [superProp_def, V, mul_assoc]

private lemma intervalIntegral_finset_sum_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = (∑ i ∈ s, ∫ x in a..b, f i x) ∧
      IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, intervalIntegral.integral_zero]
    exact ⟨trivial, (continuous_const : Continuous (fun _ : ℝ ↦ (0 : E))).intervalIntegrable a b⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hsum, hfs⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact ⟨by rw [intervalIntegral.integral_add hfi hfs, hsum], hfi.add hfs⟩

private lemma intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x :=
  (intervalIntegral_finset_sum_aux s f a b hf).1

private lemma continuous_superProp_comp_right {N d : ℕ} {H : ℝ → SpinChainOp N d}
    (hH : Continuous H) (t : ℝ) {X : ℝ → SpinChainOp N d} (hX : Continuous X) :
    Continuous (fun u ↦ superProp H t u (X u)) := by
  have hV := continuous_backwardSchrodingerProp hH
  have hVa := continuous_adjoint_op hV
  have heq : (fun u ↦ superProp H t u (X u)) = fun u ↦
      backwardSchrodingerProp H t * (backwardSchrodingerProp H u).adjoint * X u *
        backwardSchrodingerProp H u * (backwardSchrodingerProp H t).adjoint := by
    funext u; exact superProp_def H t u (X u)
  rw [heq]
  exact continuous_mul_op
    (continuous_mul_op (continuous_mul_op (continuous_mul_op continuous_const hVa) hX) hV)
    continuous_const

private lemma continuous_liouvillian_comp {N d : ℕ} {H X : ℝ → SpinChainOp N d}
    (hH : Continuous H) (hX : Continuous X) :
    Continuous (fun u ↦ liouvillian H u (X u)) := by
  change Continuous (fun u ↦ Complex.I • (H u * X u - X u * H u))
  exact continuous_const_smul_op Complex.I
    (continuous_sub_op (continuous_mul_op hH hX) (continuous_mul_op hX hH))

private lemma superProp_finset_sum {N d : ℕ} {ι : Type*} (s : Finset ι)
    (H : ℝ → SpinChainOp N d) (t r : ℝ) (f : ι → SpinChainOp N d) :
    superProp H t r (∑ p ∈ s, f p) = ∑ p ∈ s, superProp H t r (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [superProp_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, superProp_add, ih, Finset.sum_insert ha]

private lemma card_offDiag_fin {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hunion : Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2) ∪
      Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2) = Finset.univ := by
    ext p; simp [ne_or_eq]
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2))
      (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2
  have hpart : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card = d * d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card = d := by
    have hbij : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 = p.2)).card =
        (Finset.univ : Finset (Fin d)).card :=
      Finset.card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a, a))
        (fun p _ ↦ Finset.mem_univ p.1) (fun a _ ↦ by simp)
        (fun p hp ↦ Prod.ext rfl (Finset.mem_filter.1 hp).2) (fun _ _ ↦ rfl)
    simpa using hbij
  rw [hdiag] at hpart
  have hmul : d * (d - 1) + d = d * d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    rw [Nat.succ_eq_add_one]; simp only [Nat.add_sub_cancel]; ring
  have hcard : (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)).card = d * (d - 1) := by
    omega
  rw [hcard, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]

end PropagatorHelpers

namespace DisorderedSpinChain

section BlockCommutator

/-- Commutator $[\overline{H}_B^{ac}(s), \overline{H}(s)]$ entering the Jacobi identity step. -/
def blockCommOp {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) : SpinChainOp N d :=
  ⁅C.blockTerm j hj0 hjN a c s, C.transformedHamiltonian s⁆

/-- Definitional expansion of `blockCommOp`. -/
lemma blockCommOp_def {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    C.blockCommOp j hj0 hjN a c s = ⁅C.blockTerm j hj0 hjN a c s, C.transformedHamiltonian s⁆ := by
  rfl

private lemma continuous_blockCommOp {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) :
    Continuous (C.blockCommOp j hj0 hjN a c) := by
  have heq : C.blockCommOp j hj0 hjN a c = fun s ↦
      C.blockTerm j hj0 hjN a c s * C.transformedHamiltonian s -
        C.transformedHamiltonian s * C.blockTerm j hj0 hjN a c s := by
    funext s; exact Ring.lie_def _ _
  rw [heq]
  exact continuous_sub_op
    (continuous_mul_op (C.continuous_blockTerm j hj0 hjN a c) C.continuous_transformedHamiltonian)
    (continuous_mul_op C.continuous_transformedHamiltonian (C.continuous_blockTerm j hj0 hjN a c))

private lemma blockCommOp_eq_sum_filter {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    C.blockCommOp j hj0 hjN a c s =
      ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦
          (j : ℤ) - 2 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ (j : ℤ) + 1),
        ⁅C.blockTerm j hj0 hjN a c s, C.toNearestNeighborChain.transformedBond m s s⁆ := by
  let B := C.blockTerm j hj0 hjN a c s
  let T : Fin (N - 1) → SpinChainOp N d := fun m ↦ C.toNearestNeighborChain.transformedBond m s s
  let I : Finset (Fin (N - 1)) := Finset.univ.filter
    (fun m : Fin (N - 1) ↦ (j : ℤ) - 2 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ (j : ℤ) + 1)
  have hsum_all : C.blockCommOp j hj0 hjN a c s = ∑ m : Fin (N - 1), ⁅B, T m⁆ := by
    rw [blockCommOp_def, C.transformedHamiltonian_def s]
    change B * (∑ m, T m) - (∑ m, T m) * B = ∑ m, (B * T m - T m * B)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsplit : ∑ m : Fin (N - 1), ⁅B, T m⁆ =
      (∑ m ∈ I, ⁅B, T m⁆) +
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦
          ¬ ((j : ℤ) - 2 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ (j : ℤ) + 1)), ⁅B, T m⁆ := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ]
  have hvanish : ∀ m ∈ Finset.univ.filter (fun m : Fin (N - 1) ↦
      ¬ ((j : ℤ) - 2 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ (j : ℤ) + 1)), ⁅B, T m⁆ = 0 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hdisj : Disjoint
        ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N))
        ({⟨m.1, by omega⟩, ⟨m.1 + 1, by omega⟩} : Finset (Fin N)) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi₁ hi₂
      omega
    exact (C.isSupportedOn_blockTerm j hj0 hjN a c s).lie_eq_zero_of_disjoint hdisj
      (C.toNearestNeighborChain.isSupportedOn_transformedBond m s s)
  rw [hsum_all, hsplit, Finset.sum_eq_zero hvanish, add_zero]

/-- Support of `C.blockCommOp j hj0 hjN a c s` on $\{i \in \mathrm{Fin}\,N \mid j - 2 \le i \le
j + 2\}$. -/
lemma isSupportedOn_blockCommOp {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    IsSupportedOn (Finset.univ.filter (fun i : Fin N ↦ (j : ℤ) - 2 ≤ i.1 ∧ (i : ℤ) ≤ (j : ℤ) + 2))
      (C.blockCommOp j hj0 hjN a c s) := by
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun i : Fin N ↦ (j : ℤ) - 2 ≤ i.1 ∧ (i : ℤ) ≤ (j : ℤ) + 2)
  rw [C.blockCommOp_eq_sum_filter j hj0 hjN a c s]
  refine IsSupportedOn.finset_sum _ _ fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hB : IsSupportedOn S (C.blockTerm j hj0 hjN a c s) := by
    refine (C.isSupportedOn_blockTerm j hj0 hjN a c s).mono fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> omega
  have hT : IsSupportedOn S (C.toNearestNeighborChain.transformedBond m s s) := by
    refine (C.toNearestNeighborChain.isSupportedOn_transformedBond m s s).mono fun i hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> omega
  exact hB.lie hT

/-- Operator-norm bound $\lVert [\overline{H}_B^{ac}(s), \overline{H}(s)] \rVert \le 16 J^2$. -/
theorem norm_blockCommOp_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (a c : Fin d) (s : ℝ) :
    ‖C.blockCommOp j hj0 hjN a c s‖ ≤ 16 * C.J ^ 2 := by
  let I : Finset (Fin (N - 1)) := Finset.univ.filter
    (fun m : Fin (N - 1) ↦ (j : ℤ) - 2 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) ≤ (j : ℤ) + 1)
  have hcard_le : I.card ≤ 4 := by
    have hinj : ∀ m₁ ∈ I, ∀ m₂ ∈ I, (m₁.1 : ℤ) = (m₂.1 : ℤ) → m₁ = m₂ :=
      fun _ _ _ _ h ↦ Fin.ext (by omega)
    have hsub : I.image (fun m : Fin (N - 1) ↦ (m.1 : ℤ)) ⊆
        Finset.Icc ((j : ℤ) - 2) ((j : ℤ) + 1) := by
      intro z hz; rw [Finset.mem_image] at hz
      obtain ⟨m, hm, rfl⟩ := hz
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Finset.mem_Icc.2 hm
    rw [← Finset.card_image_of_injOn (fun m₁ hm₁ m₂ hm₂ h ↦ hinj m₁ hm₁ m₂ hm₂ h)]
    have hcard_icc : (Finset.Icc ((j : ℤ) - 2) ((j : ℤ) + 1)).card = 4 := by
      rw [Int.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans_eq hcard_icc
  have hterm : ∀ m ∈ I,
      ‖⁅C.blockTerm j hj0 hjN a c s, C.toNearestNeighborChain.transformedBond m s s⁆‖ ≤
        4 * C.J ^ 2 := by
    intro m _
    let B := C.blockTerm j hj0 hjN a c s
    let T := C.toNearestNeighborChain.transformedBond m s s
    have hB : ‖B‖ ≤ 2 * C.J := C.norm_blockTerm_le j hj0 hjN a c s
    have hT : ‖T‖ ≤ C.J := by
      simpa [toNearestNeighborChain_J] using C.toNearestNeighborChain.norm_transformedBond_le m s s
    have hJ := C.hJ
    calc ‖⁅B, T⁆‖
        = ‖B * T - T * B‖ := by rw [Ring.lie_def]
      _ ≤ ‖B * T‖ + ‖T * B‖ := norm_sub_le _ _
      _ ≤ ‖B‖ * ‖T‖ + ‖T‖ * ‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖B‖ * ‖T‖ := by ring
      _ ≤ 2 * (2 * C.J) * C.J := by gcongr
      _ = 4 * C.J ^ 2 := by ring
  rw [C.blockCommOp_eq_sum_filter j hj0 hjN a c s]
  have hJ2 : 0 ≤ 4 * C.J ^ 2 := by have := C.hJ; positivity
  calc ‖∑ m ∈ I, ⁅C.blockTerm j hj0 hjN a c s, C.toNearestNeighborChain.transformedBond m s s⁆‖
      ≤ ∑ m ∈ I, ‖⁅C.blockTerm j hj0 hjN a c s, C.toNearestNeighborChain.transformedBond m s s⁆‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ I, 4 * C.J ^ 2 := Finset.sum_le_sum hterm
    _ = (I.card : ℝ) * (4 * C.J ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (4 * C.J ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hJ2
    _ = 16 * C.J ^ 2 := by ring

end BlockCommutator

section IntegrationByParts

private def oscFreq {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N) (a c : Fin d) : ℝ :=
  C.field j * (localEigval (C.hlocal_sa j) a - localEigval (C.hlocal_sa j) c)

private lemma oscFreq_ne_zero {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hhj : C.field j ≠ 0) {a c : Fin d} (hac : a ≠ c) : C.oscFreq j a c ≠ 0 := by
  have hgap := C.hlocal_gap j a c hac
  have hdiff : localEigval (C.hlocal_sa j) a - localEigval (C.hlocal_sa j) c ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hgap; linarith [C.hΔ]
  exact mul_ne_zero hhj hdiff

private lemma continuous_osc_integrand {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) {A_x : SpinChainOp N d} (a c : Fin d) (t : ℝ) :
    Continuous (fun r : ℝ ↦
      Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ)) •
        superProp (C.fixedHamiltonian j hj0 hjN) t r
          (liouvillian (C.blockTerm j hj0 hjN a c) r
            (superProp C.transformedHamiltonian r 0 A_x))) := by
  have hAbar := continuous_superProp_left C.continuous_transformedHamiltonian 0 A_x
  have hL := continuous_liouvillian_comp (C.continuous_blockTerm j hj0 hjN a c) hAbar
  have hF := continuous_superProp_comp_right (C.continuous_fixedHamiltonian j hj0 hjN) t hL
  have hexp : Continuous (fun r : ℝ ↦
      Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ))) :=
    (continuous_const.mul Complex.continuous_ofReal).cexp
  exact hexp.smul hF

private lemma hasDerivAt_superProp_liouvillian_blockTerm {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) {A_x : SpinChainOp N d}
    (a c : Fin d) (t r : ℝ) :
    HasDerivAt
      (fun u ↦ superProp (C.fixedHamiltonian j hj0 hjN) t u
        (liouvillian (C.blockTerm j hj0 hjN a c) u
          (superProp C.transformedHamiltonian u 0 A_x)))
      (superProp (C.fixedHamiltonian j hj0 hjN) t r
        (liouvillian (C.oscHamiltonian j hj0 hjN) r
            (liouvillian (C.blockTerm j hj0 hjN a c) r
              (superProp C.transformedHamiltonian r 0 A_x)) +
          liouvillian (C.blockTermDeriv j hj0 hjN a c) r
            (superProp C.transformedHamiltonian r 0 A_x) -
          ⁅C.blockCommOp j hj0 hjN a c r,
            superProp C.transformedHamiltonian r 0 A_x⁆)) r := by
  let H₀ := C.fixedHamiltonian j hj0 hjN
  let W := C.oscHamiltonian j hj0 hjN
  let Hbar := C.transformedHamiltonian
  let Bp := C.blockTerm j hj0 hjN a c
  let B'p := C.blockTermDeriv j hj0 hjN a c
  let Abar : ℝ → SpinChainOp N d := fun u ↦ superProp Hbar u 0 A_x
  have hAbar_deriv : HasDerivAt Abar (liouvillian Hbar r (Abar r)) r :=
    hasDerivAt_superProp_left C.continuous_transformedHamiltonian
      C.adjoint_transformedHamiltonian r 0 A_x
  have hX_deriv := hasDerivAt_liouvillian_op (C.hasDerivAt_blockTerm j hj0 hjN a c r) hAbar_deriv
  refine (hasDerivAt_superProp_comp_right (C.continuous_fixedHamiltonian j hj0 hjN)
    (C.adjoint_fixedHamiltonian j hj0 hjN) t r hX_deriv).congr_deriv ?_
  congr 1
  have hL_split : liouvillian Hbar r (liouvillian Bp r (Abar r)) =
      liouvillian H₀ r (liouvillian Bp r (Abar r)) +
        liouvillian W r (liouvillian Bp r (Abar r)) := by
    have hfn : Hbar r = H₀ r + W r := C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN r
    rw [show liouvillian Hbar r (liouvillian Bp r (Abar r)) =
      liouvillian (fun u ↦ H₀ u + W u) r (liouvillian Bp r (Abar r)) by
        simp [liouvillian_apply, hfn]]
    exact liouvillian_add_hamiltonian H₀ W r (liouvillian Bp r (Abar r))
  have hjacobi :
      liouvillian Bp r (liouvillian Hbar r (Abar r)) -
        liouvillian Hbar r (liouvillian Bp r (Abar r)) =
        -⁅C.blockCommOp j hj0 hjN a c r, Abar r⁆ := by
    simp only [liouvillian_apply]
    exact liouvillian_comm_eq_commutator (Bp r) (Hbar r) (Abar r)
  have hBp' : Complex.I • (B'p r * Abar r - Abar r * B'p r) = liouvillian B'p r (Abar r) :=
    (liouvillian_apply B'p r (Abar r)).symm
  rw [hBp']
  calc liouvillian B'p r (Abar r) + liouvillian Bp r (liouvillian Hbar r (Abar r)) -
        liouvillian H₀ r (liouvillian Bp r (Abar r))
      = liouvillian B'p r (Abar r) +
          (liouvillian Bp r (liouvillian Hbar r (Abar r)) -
            liouvillian Hbar r (liouvillian Bp r (Abar r))) +
          (liouvillian Hbar r (liouvillian Bp r (Abar r)) -
            liouvillian H₀ r (liouvillian Bp r (Abar r))) := by abel
    _ = liouvillian B'p r (Abar r) + (-⁅C.blockCommOp j hj0 hjN a c r, Abar r⁆) +
          liouvillian W r (liouvillian Bp r (Abar r)) := by
        rw [hjacobi, hL_split, add_sub_cancel_left]
    _ = liouvillian W r (liouvillian Bp r (Abar r)) + liouvillian B'p r (Abar r) -
          ⁅C.blockCommOp j hj0 hjN a c r, Abar r⁆ := by abel

private lemma intervalIntegral_cexp_ibp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {X Y : ℝ → E} (hX : Continuous X) (hY : Continuous Y)
    (hXY : ∀ r, HasDerivAt X (Y r) r) (hX0 : X 0 = 0) {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    (∫ r in 0..t, Complex.exp (c * (r : ℂ)) • X r) =
      (c⁻¹ * Complex.exp (c * (t : ℂ))) • X t -
        c⁻¹ • ∫ r in 0..t, Complex.exp (c * (r : ℂ)) • Y r := by
  let e : ℝ → ℂ := fun r ↦ c⁻¹ * Complex.exp (c * (r : ℂ))
  have he_deriv : ∀ r : ℝ, HasDerivAt e (Complex.exp (c * (r : ℂ))) r := by
    intro r
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul c
    have hexp := ((Complex.hasDerivAt_exp (c * (r : ℂ))).comp r hlin).const_mul c⁻¹
    refine hexp.congr_deriv ?_
    rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hprod_deriv : ∀ r : ℝ, HasDerivAt (fun u ↦ e u • X u)
      (Complex.exp (c * (r : ℂ)) • X r + e r • Y r) r :=
    fun r ↦ ((he_deriv r).smul (hXY r)).congr_deriv (add_comm _ _)
  have hexp_cont : Continuous (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) :=
    (continuous_const.mul Complex.continuous_ofReal).cexp
  have he_cont : Continuous e := continuous_const.mul hexp_cont
  have hint_1 : IntervalIntegrable (fun r ↦ Complex.exp (c * (r : ℂ)) • X r) volume 0 t :=
    (hexp_cont.smul hX).intervalIntegrable 0 t
  have hint_2 : IntervalIntegrable (fun r ↦ e r • Y r) volume 0 t :=
    (he_cont.smul hY).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hprod_deriv r) (hint_1.add hint_2)
  rw [intervalIntegral.integral_add hint_1 hint_2, hX0, smul_zero, sub_zero] at hftc
  have hint_pull : ∫ r in 0..t, e r • Y r =
      c⁻¹ • ∫ r in 0..t, Complex.exp (c * (r : ℂ)) • Y r := by
    have heq : (fun r : ℝ ↦ e r • Y r) = fun r : ℝ ↦
        c⁻¹ • (Complex.exp (c * (r : ℂ)) • Y r) := by
      funext r; dsimp only [e]; rw [smul_smul]
    rw [heq, intervalIntegral.integral_smul]
  have hgoal := eq_sub_of_add_eq hftc
  rwa [hint_pull] at hgoal

private lemma transformed_superProp_ibp_pair_eq {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0)
    {x : Fin N} (hxj : (x : ℤ) ≤ (j : ℤ) - 2) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) (a c : Fin d) (hac : a ≠ c) (t : ℝ) :
    ∫ r in 0..t,
        Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ)) •
          superProp (C.fixedHamiltonian j hj0 hjN) t r
            (liouvillian (C.blockTerm j hj0 hjN a c) r
              (superProp C.transformedHamiltonian r 0 A_x)) =
      ((Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (t : ℂ))) •
        liouvillian (C.blockTerm j hj0 hjN a c) t
          (superProp C.transformedHamiltonian t 0 A_x) -
      (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹ •
        ∫ r in 0..t,
          Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ)) •
            superProp (C.fixedHamiltonian j hj0 hjN) t r
              (liouvillian (C.oscHamiltonian j hj0 hjN) r
                  (liouvillian (C.blockTerm j hj0 hjN a c) r
                    (superProp C.transformedHamiltonian r 0 A_x)) +
                liouvillian (C.blockTermDeriv j hj0 hjN a c) r
                  (superProp C.transformedHamiltonian r 0 A_x) -
                ⁅C.blockCommOp j hj0 hjN a c r,
                  superProp C.transformedHamiltonian r 0 A_x⁆) := by
  have hH₀_cont := C.continuous_fixedHamiltonian j hj0 hjN
  have hH₀_sa := C.adjoint_fixedHamiltonian j hj0 hjN
  have hHbar_cont := C.continuous_transformedHamiltonian
  have hHbar_sa := C.adjoint_transformedHamiltonian
  have hAbar_cont := continuous_superProp_left hHbar_cont 0 A_x
  have hX_cont := continuous_liouvillian_comp (C.continuous_blockTerm j hj0 hjN a c) hAbar_cont
  have hY_cont : Continuous (fun r ↦
      liouvillian (C.oscHamiltonian j hj0 hjN) r
          (liouvillian (C.blockTerm j hj0 hjN a c) r
            (superProp C.transformedHamiltonian r 0 A_x)) +
        liouvillian (C.blockTermDeriv j hj0 hjN a c) r
          (superProp C.transformedHamiltonian r 0 A_x) -
        ⁅C.blockCommOp j hj0 hjN a c r,
          superProp C.transformedHamiltonian r 0 A_x⁆) := by
    have h1 := continuous_liouvillian_comp (C.continuous_oscHamiltonian j hj0 hjN) hX_cont
    have h2 := continuous_liouvillian_comp (C.continuous_blockTermDeriv j hj0 hjN a c) hAbar_cont
    have h3 : Continuous (fun r ↦ ⁅C.blockCommOp j hj0 hjN a c r,
        superProp C.transformedHamiltonian r 0 A_x⁆) := by
      have hC := C.continuous_blockCommOp j hj0 hjN a c
      change Continuous (fun r ↦ C.blockCommOp j hj0 hjN a c r *
          superProp C.transformedHamiltonian r 0 A_x -
        superProp C.transformedHamiltonian r 0 A_x * C.blockCommOp j hj0 hjN a c r)
      exact continuous_sub_op (continuous_mul_op hC hAbar_cont) (continuous_mul_op hAbar_cont hC)
    exact continuous_sub_op (continuous_add_op h1 h2) h3
  have hX0 : superProp (C.fixedHamiltonian j hj0 hjN) t 0
      (liouvillian (C.blockTerm j hj0 hjN a c) 0
        (superProp C.transformedHamiltonian 0 0 A_x)) = 0 := by
    have hA0 : superProp C.transformedHamiltonian 0 0 A_x = A_x :=
      superProp_self hHbar_cont hHbar_sa 0 A_x
    have hdisj : Disjoint ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) {x} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hlie0 : ⁅C.blockTerm j hj0 hjN a c 0, A_x⁆ = 0 :=
      (C.isSupportedOn_blockTerm j hj0 hjN a c 0).lie_eq_zero_of_disjoint hdisj hAx
    have hL0 : liouvillian (C.blockTerm j hj0 hjN a c) 0
        (superProp C.transformedHamiltonian 0 0 A_x) = 0 := by
      rw [hA0, liouvillian_apply]
      change Complex.I • ⁅C.blockTerm j hj0 hjN a c 0, A_x⁆ = 0
      rw [hlie0, smul_zero]
    rw [hL0, ← zero_smul ℂ (0 : SpinChainOp N d), superProp_smul]
    simp only [zero_smul]
  have hc_ne : Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (C.oscFreq_ne_zero j hhj hac))
  have hibp := intervalIntegral_cexp_ibp
    (continuous_superProp_comp_right hH₀_cont t hX_cont)
    (continuous_superProp_comp_right hH₀_cont t hY_cont)
    (fun r ↦ C.hasDerivAt_superProp_liouvillian_blockTerm j hj0 hjN a c t r)
    hX0 hc_ne t
  have hself : superProp (C.fixedHamiltonian j hj0 hjN) t t
      (liouvillian (C.blockTerm j hj0 hjN a c) t
        (superProp C.transformedHamiltonian t 0 A_x)) =
      liouvillian (C.blockTerm j hj0 hjN a c) t
        (superProp C.transformedHamiltonian t 0 A_x) :=
    superProp_self hH₀_cont hH₀_sa t _
  simpa only [mul_assoc, hself] using hibp

/-- Differential interaction-picture equation with respect to
$\overline{\mathcal{U}}_{\mathrm{fix}}$ (Sec. III.A, Eq. (31)):
$\partial_t \bigl(\overline{\mathcal{U}}_{\mathrm{fix}, j}(0, t)(\overline{A}_x(t))\bigr) =
\overline{\mathcal{U}}_{\mathrm{fix}, j}(0, t)\bigl(\overline{\mathcal{L}}_{\mathrm{osc}, j}(t)
(\overline{A}_x(t))\bigr)$. -/
theorem hasDerivAt_fixedHamiltonian_interaction_picture {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (A_x : SpinChainOp N d) (t : ℝ) :
    HasDerivAt
      (fun u ↦ superProp (C.fixedHamiltonian j hj0 hjN) 0 u
        (superProp C.transformedHamiltonian u 0 A_x))
      (superProp (C.fixedHamiltonian j hj0 hjN) 0 t
        (liouvillian (C.oscHamiltonian j hj0 hjN) t
          (superProp C.transformedHamiltonian t 0 A_x))) t := by
  have hAbar : HasDerivAt (fun u ↦ superProp C.transformedHamiltonian u 0 A_x)
      (liouvillian C.transformedHamiltonian t (superProp C.transformedHamiltonian t 0 A_x)) t :=
    hasDerivAt_superProp_left C.continuous_transformedHamiltonian
      C.adjoint_transformedHamiltonian t 0 A_x
  refine (hasDerivAt_superProp_comp_right (C.continuous_fixedHamiltonian j hj0 hjN)
    (C.adjoint_fixedHamiltonian j hj0 hjN) 0 t hAbar).congr_deriv ?_
  congr 1
  have hfn : C.transformedHamiltonian t =
      C.fixedHamiltonian j hj0 hjN t + C.oscHamiltonian j hj0 hjN t :=
    C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN t
  rw [show liouvillian C.transformedHamiltonian t (superProp C.transformedHamiltonian t 0 A_x) =
      liouvillian (fun u ↦ C.fixedHamiltonian j hj0 hjN u + C.oscHamiltonian j hj0 hjN u) t
        (superProp C.transformedHamiltonian t 0 A_x) by simp [liouvillian_apply, hfn],
    liouvillian_add_hamiltonian, add_sub_cancel_left]

/-- Integral interaction-picture Duhamel equation around site $j$ (Sec. III.A, Eq. (32)):
$\overline{A}_x(t) = \overline{\mathcal{U}}_{\mathrm{fix}, j}(t, 0)(A_x) +
\int_0^t \overline{\mathcal{U}}_{\mathrm{fix}, j}(t, r)
(\overline{\mathcal{L}}_{\mathrm{osc}, j}(r)(\overline{A}_x(r)))\,dr$. -/
theorem transformed_superProp_duhamel_eq {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (A_x : SpinChainOp N d) (t : ℝ) :
    superProp C.transformedHamiltonian t 0 A_x =
      superProp (C.fixedHamiltonian j hj0 hjN) t 0 A_x +
        ∫ r in 0..t, superProp (C.fixedHamiltonian j hj0 hjN) t r
          (liouvillian (C.oscHamiltonian j hj0 hjN) r
            (superProp C.transformedHamiltonian r 0 A_x)) := by
  have hHbar_eq : (fun r ↦ C.fixedHamiltonian j hj0 hjN r + C.oscHamiltonian j hj0 hjN r) =
      C.transformedHamiltonian :=
    funext fun r ↦ (C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN r).symm
  have hduhamel := superProp_duhamel (C.continuous_fixedHamiltonian j hj0 hjN)
    (C.adjoint_fixedHamiltonian j hj0 hjN) (C.continuous_oscHamiltonian j hj0 hjN)
    (C.adjoint_oscHamiltonian j hj0 hjN) t 0 A_x
  rwa [hHbar_eq] at hduhamel

/-- Integration by parts and Jacobi identity on the Duhamel expansion of $\overline{H}$ around
site $j$. -/
theorem transformed_superProp_ibp_eq {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0) {x : Fin N}
    (hxj : (x : ℤ) ≤ (j : ℤ) - 2) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) (t : ℝ) :
    superProp C.transformedHamiltonian t 0 A_x -
        superProp (C.fixedHamiltonian j hj0 hjN) t 0 A_x =
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        ((Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ))⁻¹ *
          Complex.exp (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) * (t : ℂ))) •
          liouvillian (C.blockTerm j hj0 hjN p.1 p.2) t
            (superProp C.transformedHamiltonian t 0 A_x)) -
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
          localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ))⁻¹ •
          ∫ r in 0..t,
            Complex.exp (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
              localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) * (r : ℂ)) •
              superProp (C.fixedHamiltonian j hj0 hjN) t r
                (liouvillian (C.oscHamiltonian j hj0 hjN) r
                    (liouvillian (C.blockTerm j hj0 hjN p.1 p.2) r
                      (superProp C.transformedHamiltonian r 0 A_x)) +
                  liouvillian (C.blockTermDeriv j hj0 hjN p.1 p.2) r
                    (superProp C.transformedHamiltonian r 0 A_x) -
                  ⁅C.blockCommOp j hj0 hjN p.1 p.2 r,
                    superProp C.transformedHamiltonian r 0 A_x⁆) := by
  have hHbar_eq : (fun r ↦ C.fixedHamiltonian j hj0 hjN r + C.oscHamiltonian j hj0 hjN r) =
      C.transformedHamiltonian :=
    funext fun r ↦ (C.transformedHamiltonian_eq_fixed_add_osc j hj0 hjN r).symm
  have hduhamel := superProp_duhamel (C.continuous_fixedHamiltonian j hj0 hjN)
    (C.adjoint_fixedHamiltonian j hj0 hjN) (C.continuous_oscHamiltonian j hj0 hjN)
    (C.adjoint_oscHamiltonian j hj0 hjN) t 0 A_x
  rw [hHbar_eq] at hduhamel
  have hsub : superProp C.transformedHamiltonian t 0 A_x -
      superProp (C.fixedHamiltonian j hj0 hjN) t 0 A_x =
      ∫ r in 0..t, superProp (C.fixedHamiltonian j hj0 hjN) t r
        (liouvillian (C.oscHamiltonian j hj0 hjN) r
          (superProp C.transformedHamiltonian r 0 A_x)) := by
    rw [hduhamel, add_sub_cancel_left]
  let offDiag := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
  have hsum_expand : ∀ r,
      superProp (C.fixedHamiltonian j hj0 hjN) t r
        (liouvillian (C.oscHamiltonian j hj0 hjN) r
          (superProp C.transformedHamiltonian r 0 A_x)) =
        ∑ p ∈ offDiag,
          Complex.exp (Complex.I * ((C.oscFreq j p.1 p.2 : ℝ) : ℂ) * (r : ℂ)) •
            superProp (C.fixedHamiltonian j hj0 hjN) t r
              (liouvillian (C.blockTerm j hj0 hjN p.1 p.2) r
                (superProp C.transformedHamiltonian r 0 A_x)) := by
    intro r
    rw [C.liouvillian_oscHamiltonian_eq_sum j hj0 hjN r _, superProp_finset_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [superProp_smul]; rfl
  rw [hsub, intervalIntegral.integral_congr (fun r _ ↦ hsum_expand r),
    intervalIntegral_finset_sum offDiag _ 0 t
      (fun p _ ↦ (C.continuous_osc_integrand j hj0 hjN p.1 p.2 t).intervalIntegrable 0 t),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact C.transformed_superProp_ibp_pair_eq j hj0 hjN hhj hxj hAx p.1 p.2
    (Finset.mem_filter.1 hp).2 t

/-- Projected integration-by-parts identity with $\mathcal{P}_{\ge k + 2}$ and
$\mathcal{P}_{\ge k + 1}$ inserted whenever $k \le j - 3$ and $x \le j - 2$. -/
theorem projSuperop_transformed_superProp_ibp_eq {N d : ℕ} (C : DisorderedSpinChain N d)
    (j : Fin N) (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0)
    {x : Fin N} (hxj : (x : ℤ) ≤ (j : ℤ) - 2) {k : ℤ} (hkj : k ≤ (j : ℤ) - 3)
    {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) (t : ℝ) :
    projSuperop (geSites N ((j : ℤ) + 1)) (superProp C.transformedHamiltonian t 0 A_x) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        ((Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ))⁻¹ *
          Complex.exp (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
            localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) * (t : ℂ))) •
          projSuperop (geSites N ((j : ℤ) + 1))
            (liouvillian (C.blockTerm j hj0 hjN p.1 p.2) t
              (projSuperop (geSites N (k + 2))
                (superProp C.transformedHamiltonian t 0 A_x)))) -
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2),
        (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
          localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ))⁻¹ •
          ∫ r in 0..t,
            Complex.exp (Complex.I * ((C.field j * (localEigval (C.hlocal_sa j) p.1 -
              localEigval (C.hlocal_sa j) p.2) : ℝ) : ℂ) * (r : ℂ)) •
              projSuperop (geSites N ((j : ℤ) + 1))
                (superProp (C.fixedHamiltonian j hj0 hjN) t r
                  (liouvillian (C.oscHamiltonian j hj0 hjN) r
                      (liouvillian (C.blockTerm j hj0 hjN p.1 p.2) r
                        (projSuperop (geSites N (k + 1))
                          (superProp C.transformedHamiltonian r 0 A_x))) +
                    liouvillian (C.blockTermDeriv j hj0 hjN p.1 p.2) r
                      (projSuperop (geSites N (k + 1))
                        (superProp C.transformedHamiltonian r 0 A_x)) -
                    ⁅C.blockCommOp j hj0 hjN p.1 p.2 r,
                      projSuperop (geSites N (k + 1))
                        (superProp C.transformedHamiltonian r 0 A_x)⁆)) := by
  have hibp := congrArg (projCLM (geSites N ((j : ℤ) + 1)))
    (C.transformed_superProp_ibp_eq j hj0 hjN hhj hxj hAx t)
  have hfix0 : projSuperop (geSites N ((j : ℤ) + 1))
      (superProp (C.fixedHamiltonian j hj0 hjN) t 0 A_x) = 0 :=
    C.projSuperop_superProp_fixedHamiltonian_site_eq_zero (by omega) hj0 hjN t 0 hAx
  rw [projCLM_apply, projSuperop_sub, hfix0, sub_zero] at hibp
  rw [hibp, map_sub, map_sum, map_sum]
  have hsub_block_k2 :
      ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) ⊆ geSites N (k + 2) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi
    rw [mem_geSites]; omega
  have hsub_block_k1 :
      ({⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjN⟩} : Finset (Fin N)) ⊆ geSites N (k + 1) :=
    hsub_block_k2.trans (geSites_mono (by omega))
  have hsub_comm_k1 :
      Finset.univ.filter (fun i : Fin N ↦ (j : ℤ) - 2 ≤ i.1 ∧ (i : ℤ) ≤ (j : ℤ) + 2) ⊆
        geSites N (k + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_geSites]; omega
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, projCLM_apply,
      liouvillian_projSuperop_of_subset hsub_block_k2
        (C.isSupportedOn_blockTerm j hj0 hjN p.1 p.2 t)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul]; congr 1
    let Abar : ℝ → SpinChainOp N d := fun r ↦ superProp C.transformedHamiltonian r 0 A_x
    have hAbar_cont := continuous_superProp_left C.continuous_transformedHamiltonian 0 A_x
    let F : ℝ → SpinChainOp N d := fun r ↦
      Complex.exp (Complex.I * ((C.oscFreq j p.1 p.2 : ℝ) : ℂ) * (r : ℂ)) •
        superProp (C.fixedHamiltonian j hj0 hjN) t r
          (liouvillian (C.oscHamiltonian j hj0 hjN) r
              (liouvillian (C.blockTerm j hj0 hjN p.1 p.2) r (Abar r)) +
            liouvillian (C.blockTermDeriv j hj0 hjN p.1 p.2) r (Abar r) -
            ⁅C.blockCommOp j hj0 hjN p.1 p.2 r, Abar r⁆)
    have hF_cont : Continuous F := by
      have hexp : Continuous (fun r : ℝ ↦
          Complex.exp (Complex.I * ((C.oscFreq j p.1 p.2 : ℝ) : ℂ) * (r : ℂ))) :=
        (continuous_const.mul Complex.continuous_ofReal).cexp
      have h1 := continuous_liouvillian_comp (C.continuous_oscHamiltonian j hj0 hjN)
        (continuous_liouvillian_comp (C.continuous_blockTerm j hj0 hjN p.1 p.2) hAbar_cont)
      have h2 := continuous_liouvillian_comp
        (C.continuous_blockTermDeriv j hj0 hjN p.1 p.2) hAbar_cont
      have h3 : Continuous (fun r ↦ ⁅C.blockCommOp j hj0 hjN p.1 p.2 r, Abar r⁆) := by
        have hC := C.continuous_blockCommOp j hj0 hjN p.1 p.2
        change Continuous (fun r ↦ C.blockCommOp j hj0 hjN p.1 p.2 r * Abar r -
          Abar r * C.blockCommOp j hj0 hjN p.1 p.2 r)
        exact continuous_sub_op (continuous_mul_op hC hAbar_cont) (continuous_mul_op hAbar_cont hC)
      exact hexp.smul (continuous_superProp_comp_right (C.continuous_fixedHamiltonian j hj0 hjN)
        t (continuous_sub_op (continuous_add_op h1 h2) h3))
    change (projCLM (geSites N ((j : ℤ) + 1))) (∫ r in 0..t, F r) = _
    rw [← (projCLM (geSites N ((j : ℤ) + 1))).intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [F]
    rw [map_smul, projCLM_apply,
      liouvillian_projSuperop_of_subset hsub_block_k1
        (C.isSupportedOn_blockTerm j hj0 hjN p.1 p.2 r),
      liouvillian_projSuperop_of_subset hsub_block_k1
        (C.isSupportedOn_blockTermDeriv j hj0 hjN p.1 p.2 r),
      lie_projSuperop_of_subset hsub_comm_k1
        (C.isSupportedOn_blockCommOp j hj0 hjN p.1 p.2 r)]
    rfl

end IntegrationByParts

section SharperLocalInequalities

/-- Effective obstacle coupling constant
$K := 8 d (d - 1) J \bigl[\zeta + 2 h_0 b + 4 (d^2 - d + 3) J\bigr] / \Delta$. -/
def couplingConstant {N d : ℕ} (C : DisorderedSpinChain N d) (h₀ : ℝ) : ℝ :=
  8 * (d : ℝ) * ((d : ℝ) - 1) * C.J *
    (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * C.J) / C.Δ

/-- Definitional expansion of `couplingConstant`. -/
lemma couplingConstant_def {N d : ℕ} (C : DisorderedSpinChain N d) (h₀ : ℝ) :
    C.couplingConstant h₀ =
      8 * (d : ℝ) * ((d : ℝ) - 1) * C.J *
        (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * C.J) / C.Δ := by
  rfl

/-- Nonnegativity of `C.couplingConstant h₀` whenever `0 ≤ h₀` (including `d = 0, 1`). -/
lemma couplingConstant_nonneg {N d : ℕ} (C : DisorderedSpinChain N d) {h₀ : ℝ}
    (hh0 : 0 ≤ h₀) : 0 ≤ C.couplingConstant h₀ := by
  rw [couplingConstant_def]
  have hdd : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
  have hquad : 0 ≤ (d : ℝ) ^ 2 - (d : ℝ) + 3 := by
    have : (d : ℝ) ^ 2 - (d : ℝ) + 3 = (d : ℝ) * ((d : ℝ) - 1) + 3 := by ring
    linarith
  have hJ := C.hJ; have hζ := C.hζ; have hb := C.hb; have hΔ := C.hΔ
  have hmul : 0 ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J := by
    rw [show 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J = 8 * ((d : ℝ) * ((d : ℝ) - 1)) * C.J by ring]
    positivity
  have hmid : 0 ≤ C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 3) * C.J := by positivity
  exact div_nonneg (mul_nonneg hmul hmid) hΔ.le

private lemma norm_exp_oscFreq (N d : ℕ) (C : DisorderedSpinChain N d) (j : Fin N)
    (a c : Fin d) (r : ℝ) :
    ‖Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ))‖ = 1 := by
  have heq : Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ) =
      (((C.oscFreq j a c * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma norm_inv_oscFreq_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hhj : C.field j ≠ 0) {a c : Fin d} (hac : a ≠ c) :
    ‖(Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹‖ ≤ (|C.field j| * C.Δ)⁻¹ := by
  have hfh_pos : 0 < |C.field j| := abs_pos.2 hhj
  have hgap := C.hlocal_gap j a c hac
  rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  change |C.field j * (localEigval (C.hlocal_sa j) a - localEigval (C.hlocal_sa j) c)|⁻¹ ≤ _
  rw [abs_mul]
  exact inv_anti₀ (mul_pos hfh_pos C.hΔ) (mul_le_mul_of_nonneg_left hgap hfh_pos.le)

private lemma norm_obstacle_pair_bound {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0) {h₀ : ℝ}
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀)
    {k : ℤ} {A_x : SpinChainOp N d} (a c : Fin d) (hac : a ≠ c) {t : ℝ} (ht : 0 ≤ t) :
    ‖((Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹ *
        Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (t : ℂ))) •
        projSuperop (geSites N ((j : ℤ) + 1))
          (liouvillian (C.blockTerm j hj0 hjN a c) t
            (projSuperop (geSites N (k + 2))
              (superProp C.transformedHamiltonian t 0 A_x)))‖ ≤
      8 * C.J / (|C.field j| * C.Δ) * C.transformedWeight A_x (k + 2) t ∧
    ‖(Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹ •
        ∫ r in 0..t,
          Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ)) •
            projSuperop (geSites N ((j : ℤ) + 1))
              (superProp (C.fixedHamiltonian j hj0 hjN) t r
                (liouvillian (C.oscHamiltonian j hj0 hjN) r
                    (liouvillian (C.blockTerm j hj0 hjN a c) r
                      (projSuperop (geSites N (k + 1))
                        (superProp C.transformedHamiltonian r 0 A_x))) +
                  liouvillian (C.blockTermDeriv j hj0 hjN a c) r
                    (projSuperop (geSites N (k + 1))
                      (superProp C.transformedHamiltonian r 0 A_x)) -
                  ⁅C.blockCommOp j hj0 hjN a c r,
                    projSuperop (geSites N (k + 1))
                      (superProp C.transformedHamiltonian r 0 A_x)⁆))‖ ≤
      (8 * C.J / (|C.field j| * C.Δ)) *
        (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
          ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
  have hd_ge1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Fin.elim0 a
    · exact hd
  have hh0 : 0 ≤ h₀ := le_trans (abs_nonneg _) hhL
  have hJ := C.hJ; have hΔ := C.hΔ; have hζ := C.hζ; have hb := C.hb
  have hfh_nn := abs_nonneg (C.field j)
  have hinv := C.norm_inv_oscFreq_le j hhj hac
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_mul, norm_exp_oscFreq N d C j a c t, mul_one]
    have hB := C.norm_blockTerm_le j hj0 hjN a c t
    have hwt_eq : ‖projSuperop (geSites N (k + 2))
        (superProp C.transformedHamiltonian t 0 A_x)‖ = C.transformedWeight A_x (k + 2) t :=
      (C.transformedWeight_def A_x (k + 2) t).symm
    have hwt_nn := C.transformedWeight_nonneg A_x (k + 2) t
    have hnorm_le :
        ‖projSuperop (geSites N ((j : ℤ) + 1))
          (liouvillian (C.blockTerm j hj0 hjN a c) t
            (projSuperop (geSites N (k + 2))
              (superProp C.transformedHamiltonian t 0 A_x)))‖ ≤
          8 * C.J * C.transformedWeight A_x (k + 2) t := by
      calc _ ≤ 2 * ‖liouvillian (C.blockTerm j hj0 hjN a c) t
            (projSuperop (geSites N (k + 2))
              (superProp C.transformedHamiltonian t 0 A_x))‖ := norm_projSuperop_le _ _
        _ ≤ 2 * (2 * ‖C.blockTerm j hj0 hjN a c t‖ *
            ‖projSuperop (geSites N (k + 2))
              (superProp C.transformedHamiltonian t 0 A_x)‖) := by
            gcongr; exact norm_liouvillian_apply_le _ _ _
        _ ≤ 2 * (2 * (2 * C.J) * C.transformedWeight A_x (k + 2) t) := by
            rw [hwt_eq]; gcongr
        _ = 8 * C.J * C.transformedWeight A_x (k + 2) t := by ring
    calc ‖(Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹‖ *
          ‖projSuperop (geSites N ((j : ℤ) + 1))
            (liouvillian (C.blockTerm j hj0 hjN a c) t
              (projSuperop (geSites N (k + 2))
                (superProp C.transformedHamiltonian t 0 A_x)))‖
        ≤ (|C.field j| * C.Δ)⁻¹ * (8 * C.J * C.transformedWeight A_x (k + 2) t) :=
          mul_le_mul hinv hnorm_le (norm_nonneg _) (by positivity)
      _ = 8 * C.J / (|C.field j| * C.Δ) * C.transformedWeight A_x (k + 2) t := by ring
  · let Pk1 : ℝ → SpinChainOp N d := fun r ↦
      projSuperop (geSites N (k + 1)) (superProp C.transformedHamiltonian r 0 A_x)
    let Z : ℝ → SpinChainOp N d := fun r ↦
      liouvillian (C.oscHamiltonian j hj0 hjN) r
          (liouvillian (C.blockTerm j hj0 hjN a c) r (Pk1 r)) +
        liouvillian (C.blockTermDeriv j hj0 hjN a c) r (Pk1 r) -
        ⁅C.blockCommOp j hj0 hjN a c r, Pk1 r⁆
    let G : ℝ → SpinChainOp N d := fun r ↦
      Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ)) •
        projSuperop (geSites N ((j : ℤ) + 1))
          (superProp (C.fixedHamiltonian j hj0 hjN) t r (Z r))
    have hPk1_cont : Continuous Pk1 := (projCLM (geSites N (k + 1))).continuous.comp
      (continuous_superProp_left C.continuous_transformedHamiltonian 0 A_x)
    have hZ_cont : Continuous Z := by
      have h1 := continuous_liouvillian_comp (C.continuous_oscHamiltonian j hj0 hjN)
        (continuous_liouvillian_comp (C.continuous_blockTerm j hj0 hjN a c) hPk1_cont)
      have h2 := continuous_liouvillian_comp
        (C.continuous_blockTermDeriv j hj0 hjN a c) hPk1_cont
      have h3 : Continuous (fun r ↦ ⁅C.blockCommOp j hj0 hjN a c r, Pk1 r⁆) := by
        have hC := C.continuous_blockCommOp j hj0 hjN a c
        change Continuous (fun r ↦ C.blockCommOp j hj0 hjN a c r * Pk1 r -
          Pk1 r * C.blockCommOp j hj0 hjN a c r)
        exact continuous_sub_op (continuous_mul_op hC hPk1_cont) (continuous_mul_op hPk1_cont hC)
      exact continuous_sub_op (continuous_add_op h1 h2) h3
    have hG_cont : Continuous G := by
      have hexp : Continuous (fun r : ℝ ↦
          Complex.exp (Complex.I * ((C.oscFreq j a c : ℝ) : ℂ) * (r : ℂ))) :=
        (continuous_const.mul Complex.continuous_ofReal).cexp
      exact hexp.smul ((projCLM (geSites N ((j : ℤ) + 1))).continuous.comp
        (continuous_superProp_comp_right (C.continuous_fixedHamiltonian j hj0 hjN) t hZ_cont))
    let K_coeff : ℝ := 8 * C.J * (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J)
    have hdd : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge1
      nlinarith
    have hG_bound : ∀ r ∈ Set.Icc 0 t,
        ‖G r‖ ≤ K_coeff * C.transformedWeight A_x (k + 1) r := by
      intro r _
      dsimp only [G]
      rw [norm_smul, norm_exp_oscFreq N d C j a c r, one_mul]
      have h1 : ‖liouvillian (C.oscHamiltonian j hj0 hjN) r
          (liouvillian (C.blockTerm j hj0 hjN a c) r (Pk1 r))‖ ≤
          16 * (d : ℝ) * ((d : ℝ) - 1) * C.J ^ 2 * ‖Pk1 r‖ := by
        have hosc := C.norm_oscHamiltonian_le j hj0 hjN r
        have hB := C.norm_blockTerm_le j hj0 hjN a c r
        have hpos : 0 ≤ 2 * (2 * (d : ℝ) * ((d : ℝ) - 1) * C.J) := by
          rw [show 2 * (2 * (d : ℝ) * ((d : ℝ) - 1) * C.J) =
            4 * ((d : ℝ) * ((d : ℝ) - 1)) * C.J by ring]
          positivity
        calc _ ≤ 2 * ‖C.oscHamiltonian j hj0 hjN r‖ *
              ‖liouvillian (C.blockTerm j hj0 hjN a c) r (Pk1 r)‖ :=
              norm_liouvillian_apply_le _ _ _
          _ ≤ 2 * (2 * (d : ℝ) * ((d : ℝ) - 1) * C.J) *
              (2 * ‖C.blockTerm j hj0 hjN a c r‖ * ‖Pk1 r‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hosc zero_le_two)
                (norm_liouvillian_apply_le _ _ _) (norm_nonneg _) hpos
          _ ≤ 2 * (2 * (d : ℝ) * ((d : ℝ) - 1) * C.J) * (2 * (2 * C.J) * ‖Pk1 r‖) :=
              mul_le_mul_of_nonneg_left (by gcongr) hpos
          _ = 16 * (d : ℝ) * ((d : ℝ) - 1) * C.J ^ 2 * ‖Pk1 r‖ := by ring
      have h2 : ‖liouvillian (C.blockTermDeriv j hj0 hjN a c) r (Pk1 r)‖ ≤
          (4 * C.ζ * C.J + 8 * h₀ * C.b * C.J) * ‖Pk1 r‖ := by
        have hBd := C.norm_blockTermDeriv_le j hj0 hjN hhL hhR a c r
        calc _ ≤ 2 * ‖C.blockTermDeriv j hj0 hjN a c r‖ * ‖Pk1 r‖ :=
              norm_liouvillian_apply_le _ _ _
          _ ≤ 2 * (2 * C.ζ * C.J + 4 * h₀ * C.b * C.J) * ‖Pk1 r‖ := by gcongr
          _ = (4 * C.ζ * C.J + 8 * h₀ * C.b * C.J) * ‖Pk1 r‖ := by ring
      have h3 : ‖⁅C.blockCommOp j hj0 hjN a c r, Pk1 r⁆‖ ≤ 32 * C.J ^ 2 * ‖Pk1 r‖ := by
        let B := C.blockCommOp j hj0 hjN a c r
        have hBC : ‖B‖ ≤ 16 * C.J ^ 2 := C.norm_blockCommOp_le j hj0 hjN a c r
        calc ‖⁅B, Pk1 r⁆‖
            = ‖B * Pk1 r - Pk1 r * B‖ := by rw [Ring.lie_def]
          _ ≤ ‖B * Pk1 r‖ + ‖Pk1 r * B‖ := norm_sub_le _ _
          _ ≤ ‖B‖ * ‖Pk1 r‖ + ‖Pk1 r‖ * ‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖B‖ * ‖Pk1 r‖ := by ring
          _ ≤ 2 * (16 * C.J ^ 2) * ‖Pk1 r‖ := by gcongr
          _ = 32 * C.J ^ 2 * ‖Pk1 r‖ := by ring
      have hZ : ‖Z r‖ ≤ (K_coeff / 2) * ‖Pk1 r‖ := by
        have htri : ‖Z r‖ ≤
            ‖liouvillian (C.oscHamiltonian j hj0 hjN) r
              (liouvillian (C.blockTerm j hj0 hjN a c) r (Pk1 r))‖ +
            ‖liouvillian (C.blockTermDeriv j hj0 hjN a c) r (Pk1 r)‖ +
            ‖⁅C.blockCommOp j hj0 hjN a c r, Pk1 r⁆‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        exact htri.trans
          ((add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp only [K_coeff]; ring))
      have hwt : ‖Pk1 r‖ = C.transformedWeight A_x (k + 1) r :=
        (C.transformedWeight_def A_x (k + 1) r).symm
      calc ‖projSuperop (geSites N ((j : ℤ) + 1))
            (superProp (C.fixedHamiltonian j hj0 hjN) t r (Z r))‖
          ≤ 2 * ‖superProp (C.fixedHamiltonian j hj0 hjN) t r (Z r)‖ :=
            norm_projSuperop_le _ _
        _ = 2 * ‖Z r‖ := by
            rw [norm_superProp (C.continuous_fixedHamiltonian j hj0 hjN)
              (C.adjoint_fixedHamiltonian j hj0 hjN) t r (Z r)]
        _ ≤ 2 * ((K_coeff / 2) * ‖Pk1 r‖) := by gcongr
        _ = K_coeff * C.transformedWeight A_x (k + 1) r := by rw [hwt]; ring
    have hint_K : IntervalIntegrable
        (fun r ↦ K_coeff * C.transformedWeight A_x (k + 1) r) volume 0 t :=
      (continuous_const.mul (C.continuous_transformedWeight A_x (k + 1))).intervalIntegrable 0 t
    have hint_G : ‖∫ r in 0..t, G r‖ ≤ K_coeff * ∫ r in 0..t, C.transformedWeight A_x (k + 1) r :=
      calc ‖∫ r in 0..t, G r‖
          ≤ ∫ r in 0..t, ‖G r‖ := norm_integral_le_integral_norm ht
        _ ≤ ∫ r in 0..t, K_coeff * C.transformedWeight A_x (k + 1) r :=
            integral_mono_on ht (hG_cont.intervalIntegrable 0 t).norm hint_K hG_bound
        _ = K_coeff * ∫ r in 0..t, C.transformedWeight A_x (k + 1) r := by
            simpa only [smul_eq_mul] using intervalIntegral.integral_const_mul K_coeff
              (fun r ↦ C.transformedWeight A_x (k + 1) r)
    rw [norm_smul]
    change ‖(Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹‖ * ‖∫ r in 0..t, G r‖ ≤ _
    calc ‖(Complex.I * ((C.oscFreq j a c : ℝ) : ℂ))⁻¹‖ * ‖∫ r in 0..t, G r‖
        ≤ (|C.field j| * C.Δ)⁻¹ * (K_coeff * ∫ r in 0..t, C.transformedWeight A_x (k + 1) r) :=
          mul_le_mul hinv hint_G (norm_nonneg _) (by positivity)
      _ = (8 * C.J / (|C.field j| * C.Δ)) *
            (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
              ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
          dsimp only [K_coeff]; ring

/-- Sharper local Lieb–Robinson inequality splitting boundary and integral terms with
$\lvert h_j \rvert$ denominator. -/
theorem transformedWeight_obstacle_le_split {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0) {h₀ : ℝ}
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀)
    {x : Fin N} {k : ℤ} (hx : (x : ℤ) ≤ k + 1) (hkj : k ≤ (j : ℤ) - 3)
    {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {t : ℝ} (ht : 0 ≤ t) :
    C.transformedWeight A_x ((j : ℤ) + 1) t ≤
      (8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ)) *
        (C.transformedWeight A_x (k + 2) t +
          (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
            ∫ u in 0..t, C.transformedWeight A_x (k + 1) u) := by
  have hibp := C.projSuperop_transformed_superProp_ibp_eq j hj0 hjN hhj (by omega) hkj hAx t
  rw [C.transformedWeight_def A_x ((j : ℤ) + 1) t, hibp]
  let offDiag := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
  by_cases hd1 : d ≤ 1
  · have hemp : offDiag = ∅ := by
      ext p
      simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      have hp1 := p.1.isLt; have hp2 := p.2.isLt; ext; omega
    have hd01 : (d : ℝ) * ((d : ℝ) - 1) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd1 with rfl | rfl <;> norm_num
    have hcoeff0 : 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ) = 0 := by
      rw [show 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J = 8 * ((d : ℝ) * ((d : ℝ) - 1)) * C.J by ring,
        hd01]; simp
    simp only [show Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2) = offDiag from rfl,
      hemp, Finset.sum_empty, sub_self, norm_zero, hcoeff0, zero_mul, le_refl]
  · have hd_ge1 : 1 ≤ d := by omega
    let bdTerm := 8 * C.J / (|C.field j| * C.Δ) * C.transformedWeight A_x (k + 2) t
    let intTerm := (8 * C.J / (|C.field j| * C.Δ)) *
      (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
        ∫ u in 0..t, C.transformedWeight A_x (k + 1) u
    have hsum1 : ‖∑ p ∈ offDiag, _‖ ≤ (offDiag.card : ℝ) * bdTerm :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦
        (C.norm_obstacle_pair_bound j hj0 hjN hhj hhL hhR p.1 p.2
          (Finset.mem_filter.1 hp).2 ht).1).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    have hsum2 : ‖∑ p ∈ offDiag, _‖ ≤ (offDiag.card : ℝ) * intTerm :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦
        (C.norm_obstacle_pair_bound j hj0 hjN hhj hhL hhR p.1 p.2
          (Finset.mem_filter.1 hp).2 ht).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (offDiag.card : ℝ) * bdTerm + (offDiag.card : ℝ) * intTerm := add_le_add hsum1 hsum2
      _ = (d : ℝ) * ((d : ℝ) - 1) * (bdTerm + intTerm) := by
          rw [card_offDiag_fin hd_ge1]; ring
      _ = (8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ)) *
            (C.transformedWeight A_x (k + 2) t +
              (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
                ∫ u in 0..t, C.transformedWeight A_x (k + 1) u) := by
          dsimp only [bdTerm, intTerm]; ring

/-- Combined local obstacle inequality with $\lvert h_j \rvert$ denominator. -/
theorem transformedWeight_obstacle_le {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) (hhj : C.field j ≠ 0) {h₀ : ℝ}
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀)
    {x : Fin N} {k : ℤ} (hx : (x : ℤ) ≤ k + 1) (hkj : k ≤ (j : ℤ) - 3)
    {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {t : ℝ} (ht : 0 ≤ t) :
    C.transformedWeight A_x ((j : ℤ) + 1) t ≤
      (C.couplingConstant h₀ / |C.field j|) * ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
  have hsplit := C.transformedWeight_obstacle_le_split j hj0 hjN hhj hhL hhR hx hkj hAx ht
  let j₁ : Fin N := ⟨(k + 1).toNat, by omega⟩
  have hj₁_eq : (j₁ : ℤ) = k + 1 := by dsimp only [j₁]; omega
  have hconv : C.transformedWeight A_x (k + 2) t ≤
      4 * C.J * ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
    have hstep := C.transformedWeight_succ_le_integral (x := x) (j := j₁) hAx (k := k + 1)
      (by omega) (Fin.mk_le_mk.2 (by omega)) (by dsimp only [j₁]; omega) ht
    rwa [hj₁_eq, show k + 1 + 1 = k + 2 by ring] at hstep
  have hdd : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
  have hcoeff : 0 ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ) := by
    have hJ := C.hJ; have hΔ := C.hΔ; have hfh := abs_nonneg (C.field j)
    rw [show 8 * (d : ℝ) * ((d : ℝ) - 1) * C.J = 8 * ((d : ℝ) * ((d : ℝ) - 1)) * C.J by ring]
    positivity
  calc C.transformedWeight A_x ((j : ℤ) + 1) t
      ≤ (8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ)) *
          (C.transformedWeight A_x (k + 2) t +
            (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
              ∫ u in 0..t, C.transformedWeight A_x (k + 1) u) := hsplit
    _ ≤ (8 * (d : ℝ) * ((d : ℝ) - 1) * C.J / (|C.field j| * C.Δ)) *
          ((4 * C.J * ∫ u in 0..t, C.transformedWeight A_x (k + 1) u) +
            (C.ζ + 2 * h₀ * C.b + 4 * ((d : ℝ) ^ 2 - (d : ℝ) + 2) * C.J) *
              ∫ u in 0..t, C.transformedWeight A_x (k + 1) u) :=
        mul_le_mul_of_nonneg_left (add_le_add hconv le_rfl) hcoeff
    _ = (C.couplingConstant h₀ / |C.field j|) *
          ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
        rw [couplingConstant_def]
        set I := ∫ u in 0..t, C.transformedWeight A_x (k + 1) u
        ring

/-- Local obstacle inequality using a strict lower bound `0 < M < |C.field j|`. -/
theorem transformedWeight_obstacle_le_of_lt {N d : ℕ} (C : DisorderedSpinChain N d) (j : Fin N)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < N) {h₀ M : ℝ} (hM : 0 < M)
    (hhL : |C.field ⟨j.1 - 1, by omega⟩| ≤ h₀) (hhC : M < |C.field j|)
    (hhR : |C.field ⟨j.1 + 1, hjN⟩| ≤ h₀) {x : Fin N} {k : ℤ} (hx : (x : ℤ) ≤ k + 1)
    (hkj : k ≤ (j : ℤ) - 3) {A_x : SpinChainOp N d}
    (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x) {t : ℝ} (ht : 0 ≤ t) :
    C.transformedWeight A_x ((j : ℤ) + 1) t ≤
      (C.couplingConstant h₀ / M) * ∫ u in 0..t, C.transformedWeight A_x (k + 1) u := by
  have hhj : C.field j ≠ 0 := abs_pos.1 (hM.trans hhC)
  have hh0 : 0 ≤ h₀ := le_trans (abs_nonneg _) hhL
  have hobs := C.transformedWeight_obstacle_le j hj0 hjN hhj hhL hhR hx hkj hAx ht
  have hint_nn : 0 ≤ ∫ u in 0..t, C.transformedWeight A_x (k + 1) u :=
    intervalIntegral.integral_nonneg ht fun u _ ↦ C.transformedWeight_nonneg A_x (k + 1) u
  have hK_nn : 0 ≤ C.couplingConstant h₀ := C.couplingConstant_nonneg hh0
  have hdiv : C.couplingConstant h₀ / |C.field j| ≤ C.couplingConstant h₀ / M :=
    div_le_div_of_nonneg_left hK_nn hM hhC.le
  exact hobs.trans (mul_le_mul_of_nonneg_right hdiv hint_nn)

end SharperLocalInequalities

section ObstacleChainIteration

/-- Nested integral iteration across $n$ spaced obstacle blocks between $x$ and $y$, yielding the
factorial Lieb–Robinson bound. -/
theorem transformedWeight_le_factorial_of_obstacles {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {h₀ M : ℝ} (hM : 0 < M) (n : ℕ) (centers : Fin n → Fin N)
    (hfirst : ∀ i : Fin n, (x : ℤ) + 2 ≤ (centers i : ℤ))
    (hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      (centers ⟨i, by omega⟩ : ℤ) + 3 ≤ (centers ⟨i + 1, hi⟩ : ℤ))
    (hlast : ∀ i : Fin n, (centers i : ℤ) + 1 ≤ (y : ℤ))
    (hhL : ∀ i : Fin n, |C.field ⟨(centers i).1 - 1, by
      have := hfirst i; have := (centers i).isLt; omega⟩| ≤ h₀)
    (hhC : ∀ i : Fin n, M < |C.field (centers i)|)
    (hhR : ∀ i : Fin n, |C.field ⟨(centers i).1 + 1, by
      have := hlast i; have := y.isLt; omega⟩| ≤ h₀)
    {t : ℝ} (ht : 0 ≤ t) :
    C.transformedWeight A_x y t ≤
      4 * ‖A_x‖ * (C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hle := C.transformedWeight_le A_x y t
    linarith [norm_nonneg A_x]
  · have hh0 : 0 ≤ h₀ := le_trans (abs_nonneg _) (hhL ⟨0, hn⟩)
    let g : ℕ → ℝ → ℝ := fun r s ↦
      if r = 0 then C.transformedWeight A_x x s
      else if hr : r - 1 < n then C.transformedWeight A_x ((centers ⟨r - 1, hr⟩ : ℤ) + 1) s
      else 0
    have hcont : ∀ r ≤ n, Continuous (g r) := by
      intro r hr
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simpa only [g, ↓reduceIte] using C.continuous_transformedWeight A_x x
      · have hr1 : r - 1 < n := by omega
        have heq : g r = C.transformedWeight A_x ((centers ⟨r - 1, hr1⟩ : ℤ) + 1) := by
          funext s; simp only [g, Nat.ne_of_gt hr0, ↓reduceIte, hr1, ↓reduceDIte]
        rw [heq]; exact C.continuous_transformedWeight A_x _
    have h0 : ∀ s ∈ Set.Icc 0 t, g 0 s ≤ 2 * ‖A_x‖ := fun s _ ↦ by
      simpa only [g, ↓reduceIte] using C.transformedWeight_le A_x x s
    have hstep_g : ∀ r < n, ∀ s ∈ Set.Icc 0 t,
        g (r + 1) s ≤ (C.couplingConstant h₀ / M) * ∫ u in 0..s, g r u := by
      intro r hr s hs
      have hgr1 : g (r + 1) s = C.transformedWeight A_x ((centers ⟨r, hr⟩ : ℤ) + 1) s := by
        simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          hr, ↓reduceDIte]
      rw [hgr1]
      have hj0 : 0 < (centers ⟨r, hr⟩).1 := by have := hfirst ⟨r, hr⟩; omega
      have hjN : (centers ⟨r, hr⟩).1 + 1 < N := by
        have := hlast ⟨r, hr⟩; have := y.isLt; omega
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have hgr0 : g 0 = C.transformedWeight A_x (((x : ℤ) - 1) + 1) := by
          funext u; simp only [g, ↓reduceIte, sub_add_cancel]
        rw [hgr0]
        exact C.transformedWeight_obstacle_le_of_lt (centers ⟨0, hr⟩) hj0 hjN hM (hhL ⟨0, hr⟩)
          (hhC ⟨0, hr⟩) (hhR ⟨0, hr⟩) (k := (x : ℤ) - 1) (by omega)
          (by have := hfirst ⟨0, hr⟩; omega) hAx hs.1
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr0)
        have hm : m < n := by omega
        have hgr_eq : g (m + 1) = C.transformedWeight A_x ((centers ⟨m, hm⟩ : ℤ) + 1) := by
          funext u
          simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hm, ↓reduceDIte]
        rw [hgr_eq]
        exact C.transformedWeight_obstacle_le_of_lt (centers ⟨m + 1, hr⟩) hj0 hjN hM
          (hhL ⟨m + 1, hr⟩) (hhC ⟨m + 1, hr⟩) (hhR ⟨m + 1, hr⟩) (k := (centers ⟨m, hm⟩ : ℤ))
          (by have := hfirst ⟨m, hm⟩; omega) (by have := hstep m hr; omega) hAx hs.1
    have hnest := nested_integral_factorial_bound g
      (div_nonneg (C.couplingConstant_nonneg hh0) hM.le) ht hcont h0 hstep_g
    have hn1 : n - 1 < n := by omega
    have hgn : g n t = C.transformedWeight A_x ((centers ⟨n - 1, hn1⟩ : ℤ) + 1) t := by
      simp only [g, Nat.ne_of_gt hn, ↓reduceIte, hn1, ↓reduceDIte]
    rw [hgn] at hnest
    calc C.transformedWeight A_x y t
        ≤ 2 * C.transformedWeight A_x ((centers ⟨n - 1, hn1⟩ : ℤ) + 1) t :=
          C.transformedWeight_le_two_mul_of_le A_x (hlast ⟨n - 1, hn1⟩) t
      _ ≤ 2 * (2 * ‖A_x‖ * (C.couplingConstant h₀ / M * t) ^ n / Nat.factorial n) := by gcongr
      _ = 4 * ‖A_x‖ * (C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n := by
          rw [show C.couplingConstant h₀ / M * t = C.couplingConstant h₀ * t / M by ring]; ring

/-- Exponential Lieb–Robinson bound obtained from $n$ spaced obstacle blocks between $x$ and $y$:
$f_x(y, t) \le 4 \lVert A_x \rVert \exp(e K t / M - n)$. -/
theorem transformedWeight_le_exp_of_obstacles {N d : ℕ} (C : DisorderedSpinChain N d)
    {x y : Fin N} {A_x : SpinChainOp N d} (hAx : IsSupportedOn ({x} : Finset (Fin N)) A_x)
    {h₀ M : ℝ} (hM : 0 < M) (hh0 : 0 ≤ h₀) (n : ℕ) (centers : Fin n → Fin N)
    (hfirst : ∀ i : Fin n, (x : ℤ) + 2 ≤ (centers i : ℤ))
    (hstep : ∀ i : ℕ, (hi : i + 1 < n) →
      (centers ⟨i, by omega⟩ : ℤ) + 3 ≤ (centers ⟨i + 1, hi⟩ : ℤ))
    (hlast : ∀ i : Fin n, (centers i : ℤ) + 1 ≤ (y : ℤ))
    (hhL : ∀ i : Fin n, |C.field ⟨(centers i).1 - 1, by
      have := hfirst i; have := (centers i).isLt; omega⟩| ≤ h₀)
    (hhC : ∀ i : Fin n, M < |C.field (centers i)|)
    (hhR : ∀ i : Fin n, |C.field ⟨(centers i).1 + 1, by
      have := hlast i; have := y.isLt; omega⟩| ≤ h₀)
    {t : ℝ} (ht : 0 ≤ t) :
    C.transformedWeight A_x y t ≤
      4 * ‖A_x‖ * Real.exp (Real.exp 1 * C.couplingConstant h₀ * t / M - n) := by
  have hfac := C.transformedWeight_le_factorial_of_obstacles hAx hM n centers hfirst hstep hlast
    hhL hhC hhR ht
  have hu_nn : 0 ≤ C.couplingConstant h₀ * t / M :=
    div_nonneg (mul_nonneg (C.couplingConstant_nonneg hh0) ht) hM.le
  have hexp := pow_div_factorial_le_exp_mul_sub hu_nn n
  calc C.transformedWeight A_x y t
      ≤ 4 * ‖A_x‖ * (C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n := hfac
    _ = 4 * ‖A_x‖ * ((C.couplingConstant h₀ * t / M) ^ n / Nat.factorial n) := by ring
    _ ≤ 4 * ‖A_x‖ * Real.exp (Real.exp 1 * (C.couplingConstant h₀ * t / M) - n) := by gcongr
    _ = 4 * ‖A_x‖ * Real.exp (Real.exp 1 * C.couplingConstant h₀ * t / M - n) := by
        rw [show Real.exp 1 * (C.couplingConstant h₀ * t / M) =
          Real.exp 1 * C.couplingConstant h₀ * t / M by ring]

end ObstacleChainIteration

end DisorderedSpinChain

end Papers.arxiv_2409_17242
