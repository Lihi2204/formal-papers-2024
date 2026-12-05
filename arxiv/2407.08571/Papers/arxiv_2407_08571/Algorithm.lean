module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oesterling, Claudio Mayrink Verdun,
   Carol Xuan Long, Alexander Glynn, Lucas Monteiro Paes, Sajani Vithana, Martina Cardone,
   Flavio P. Calmon, "Multi-Group Proportional Representation in Retrieval", arXiv:2407.08571
   (NeurIPS 2024 camera-ready), https://arxiv.org/abs/2407.08571. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.CuttingPlane.Kelley
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2407_08571.Computation
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# The MOPR Algorithm: MIP/LP Relaxations, Subgradient Cuts, and Convergence

Formalizes Section 4 (`5.algorithm.tex`) and Appendix D (`appendixB.tex`, excluding RKHS in
`RKHS.lean`) of Alex Oesterling, Claudio Mayrink Verdun, Carol Xuan Long, Alexander Glynn,
Lucas Monteiro Paes, Sajani Vithana, Martina Cardone, and Flavio P. Calmon, *Multi-Group
Proportional Representation in Retrieval* (`arXiv:2407.08571`, NeurIPS 2024 camera-ready):

- Signed gap `mprSignedGap` (`g(a, c)` in `appendixB.tex:22`), convex supremum constraint
  `mprConstraintObj` (`G(a)` in `appendixB.tex:16`), integer feasible set `ipFeasibleSet`
  (Equation (9)), LP relaxation polytope `lpPolytope`, and exact relaxed set
  `exactLpFeasibleSet` (`Optimization.kelleyExactSet`).
- Compactness and convexity of `lpPolytope`, LP upper bound (`lp_relaxation_upper_bound`),
  integral LP exactness (`isMaxOn_ip_of_integral_lp_maximizer`), base top-`k` optimality
  (`appendixB.tex:7-11`, `exists_topK_maximizes_ip_base`), and closed-form QP constraint
  equivalence (Appendix D.1, `appendixB.tex:91-97`, `mprConstraintObj_linearClass_eq_fullSVD_iff`).
- Convexity and Lipschitz continuity of `mprConstraintObj` (`convexOn_mprConstraintObj`,
  `abs_mprConstraintObj_sub_le`, `continuous_mprConstraintObj`).
- Repaired Proposition 5 (`mprSubgrad` including the `1 / k` factor and retrieval-item evaluation,
  subgradient inequality `mprConstraintObj_add_dotProduct_mprSubgrad_le`, and membership
  `mprSubgrad_mem_subdifferential` in `TauCeti.subdifferential`).
- Cutting-plane convergence via `PaperLib.Optimization.CuttingPlane.Kelley`: both direct
  `IsKelleySeq` instantiation for continuous selectors and unconditional bounded-subgradient
  convergence (`exists_mopr_kelley_convergence_of_bounded_subgrad`) without continuity of `arg sup`.

## Formalization notes and index convention

- Proposition 5 (`appendixB.tex:27-44`): omits the `1 / k` scaling factor in
  `g^* = sign(g(a^*, c^*)) * c` (and mixes up retrieval vs. curated item counts `n`/`m` and
  `0 / 0` division at `g(a^*, c^*) = 0`). The repaired subgradient
  `(Real.sign (mprSignedGap k xR xC cStar aStar) / k) * cStar (xR i)` belongs to `∂G(aStar)`
  everywhere (`Errata.lean`).
- Source Equation (9) (`5.algorithm.tex:6`) and the base IP (`appendixB.tex:9`) write
  `\sum_{i=1}^k a_i = k`; following `appendixB.tex:50` (`\sum_{i=1}^n a_i = k`), `ipFeasibleSet`
  and `lpPolytope` sum over all `i : Fin n`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory PaperLib.Optimization Set Topology
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2407_08571

/-! ### 1. MPR Constraint Objective, Integer Program, LP Relaxation, and QP Equivalence -/

section Formulation

variable {α : Type*} {n m : ℕ}

/-- Signed representation discrepancy `g(a, c) = (1/k) ∑ a_i c(xR_i) - (1/m) ∑ c(xC_j)` for a
weight vector `a : Fin n → ℝ` (`appendixB.tex:22`). -/
def mprSignedGap (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (c : α → ℝ)
    (a : Fin n → ℝ) : ℝ :=
  (1 / (k : ℝ)) * (∑ i : Fin n, a i * c (xR i)) - (1 / (m : ℝ)) * (∑ j : Fin m, c (xC j))

lemma mprSignedGap_def (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (c : α → ℝ)
    (a : Fin n → ℝ) :
    mprSignedGap k xR xC c a =
      (1 / (k : ℝ)) * (∑ i : Fin n, a i * c (xR i)) -
        (1 / (m : ℝ)) * (∑ j : Fin m, c (xC j)) := rfl

/-- Exact match between `mprSignedGap` and the dot product with `tildeVec a k m`. -/
theorem mprSignedGap_eq_sum_mul_tildeVec (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (c : α → ℝ)
    (a : Fin n → ℝ) :
    mprSignedGap k xR xC c a =
      ∑ i : Fin (n + m), c (concatItems xR xC i) * tildeVec a k m i := by
  rw [Fin.sum_univ_add, mprSignedGap_def]
  have h1 : (∑ i : Fin n, c (concatItems xR xC (Fin.castAdd m i)) *
      tildeVec a k m (Fin.castAdd m i)) = (1 / (k : ℝ)) * ∑ i : Fin n, a i * c (xR i) := by
    simp only [concatItems_castAdd, tildeVec_castAdd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : (∑ j : Fin m, c (concatItems xR xC (Fin.natAdd n j)) *
      tildeVec a k m (Fin.natAdd n j)) = -((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)) := by
    simp only [concatItems_natAdd, tildeVec_natAdd, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
    ring
  rw [h1, h2, sub_eq_add_neg]

/-- On an indicator vector `subsetIndicator R` with `R.card = k`, `mprSignedGap` coincides with
the difference of empirical expectations. -/
theorem mprSignedGap_subsetIndicator_eq_sub {k : ℕ} {R : Finset (Fin n)} (hR : R.card = k)
    (xR : Fin n → α) (xC : Fin m → α) (c : α → ℝ) :
    mprSignedGap k xR xC c (subsetIndicator R) =
      ProbabilityTheory.empiricalExpectation (fun i : ↥R ↦ xR i.1) c -
        ProbabilityTheory.empiricalExpectation xC c := by
  rw [mprSignedGap_eq_sum_mul_tildeVec, sum_mul_tildeVec_eq_sub hR]

/-- Convex MPR constraint function `G(a) = sup_{c ∈ C} |g(a, c)|` (`appendixB.tex:16`). -/
def mprConstraintObj (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (a : Fin n → ℝ) : ℝ :=
  sSup ((fun c ↦ |mprSignedGap k xR xC c a|) '' C)

lemma mprConstraintObj_def (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (a : Fin n → ℝ) :
    mprConstraintObj C k xR xC a = sSup ((fun c ↦ |mprSignedGap k xR xC c a|) '' C) := rfl

/-- `mprConstraintObj` is unconditionally nonnegative. -/
theorem mprConstraintObj_nonneg (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (a : Fin n → ℝ) : 0 ≤ mprConstraintObj C k xR xC a :=
  Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ abs_nonneg _

/-- On an indicator vector `subsetIndicator R` with `R.card = k`, `mprConstraintObj` equals
`empiricalMpr`. -/
theorem mprConstraintObj_subsetIndicator_eq_empiricalMpr (C : Set (α → ℝ)) {k : ℕ}
    {R : Finset (Fin n)} (hR : R.card = k) (xR : Fin n → α) (xC : Fin m → α) :
    mprConstraintObj C k xR xC (subsetIndicator R) =
      empiricalMpr C (fun i : ↥R ↦ xR i.1) xC := by
  rw [mprConstraintObj_def, empiricalMpr_eq_sup_abs_dotProduct hR]
  congr 1
  ext y
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  rw [mprSignedGap_eq_sum_mul_tildeVec]

/-- Integer-program feasible set (Equation (9)): binary vectors `a ∈ {0, 1}^n`
summing to `k` and satisfying `G(a) ≤ ρ`. -/
def ipFeasibleSet (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) :
    Set (Fin n → ℝ) :=
  {a | (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (k : ℝ) ∧ mprConstraintObj C k xR xC a ≤ ρ}

lemma ipFeasibleSet_def (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) :
    ipFeasibleSet C k xR xC ρ =
      {a | (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (k : ℝ) ∧ mprConstraintObj C k xR xC a ≤ ρ} :=
  rfl

@[simp]
theorem mem_ipFeasibleSet_iff (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (ρ : ℝ) (a : Fin n → ℝ) :
    a ∈ ipFeasibleSet C k xR xC ρ ↔
      (∀ i, a i = 0 ∨ a i = 1) ∧ ∑ i, a i = (k : ℝ) ∧ mprConstraintObj C k xR xC a ≤ ρ :=
  Iff.rfl

/-- Subset indicators of size `k` are feasible for `ipFeasibleSet` iff `empiricalMpr ≤ ρ`. -/
theorem subsetIndicator_mem_ipFeasibleSet_iff (C : Set (α → ℝ)) {k : ℕ} {R : Finset (Fin n)}
    (hR : R.card = k) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) :
    subsetIndicator R ∈ ipFeasibleSet C k xR xC ρ ↔
      empiricalMpr C (fun i : ↥R ↦ xR i.1) xC ≤ ρ := by
  have hbin : ∀ i : Fin n, subsetIndicator R i = 0 ∨ subsetIndicator R i = 1 := fun i ↦ by
    by_cases hi : i ∈ R <;> simp [hi]
  have hsum : ∑ i : Fin n, subsetIndicator R i = (k : ℝ) := by
    simp [subsetIndicator_apply, hR]
  rw [mem_ipFeasibleSet_iff, mprConstraintObj_subsetIndicator_eq_empiricalMpr C hR]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hbin, hsum, h⟩⟩

/-- LP relaxation polytope `P = {a ∈ [0, 1]^n | ∑ a_i = k}` (`appendixB.tex:50`). -/
def lpPolytope (n k : ℕ) : Set (Fin n → ℝ) :=
  {a | (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, a i = (k : ℝ)}

lemma lpPolytope_def (n k : ℕ) :
    lpPolytope n k = {a | (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, a i = (k : ℝ)} := rfl

@[simp]
theorem mem_lpPolytope_iff (n k : ℕ) (a : Fin n → ℝ) :
    a ∈ lpPolytope n k ↔ (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, a i = (k : ℝ) :=
  Iff.rfl

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  refine s.induction_on (by simpa using continuous_const) ?_
  intro i s' hi ih
  convert continuous_add.comp ((hf i).prodMk ih) using 1
  ext x
  simp [Finset.sum_insert hi]

/-- Compactness of `lpPolytope n k` (`appendixB.tex:50`). -/
theorem isCompact_lpPolytope (n k : ℕ) : IsCompact (lpPolytope n k) := by
  let cube : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hcube : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_sum : Continuous (fun a : Fin n → ℝ ↦ ∑ i, a i) :=
    continuous_finset_sum_real Finset.univ (fun i (a : Fin n → ℝ) ↦ a i) fun i ↦
      continuous_apply i
  have hclosed : IsClosed {a : Fin n → ℝ | ∑ i, a i = (k : ℝ)} :=
    isClosed_eq hcont_sum continuous_const
  have heq : lpPolytope n k = cube ∩ {a : Fin n → ℝ | ∑ i, a i = (k : ℝ)} := by
    ext a
    simp only [lpPolytope_def, Set.mem_ofPred_eq, Set.mem_inter_iff, cube, Set.mem_pi,
      Set.mem_univ, forall_true_left]
  rw [heq]
  exact hcube.inter_right hclosed

/-- Convexity of `lpPolytope n k`. -/
theorem convex_lpPolytope (n k : ℕ) : Convex ℝ (lpPolytope n k) := by
  intro a ha b hb u v hu hv huv
  refine ⟨fun i ↦ convex_Icc (0 : ℝ) 1 (ha.1 i) (hb.1 i) hu hv huv, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ha.2, hb.2]
  calc u * (k : ℝ) + v * (k : ℝ) = (u + v) * (k : ℝ) := by ring
    _ = (k : ℝ) := by rw [huv, one_mul]

/-- Exact LP-relaxed feasible set `{a ∈ lpPolytope n k | G(a) - ρ ≤ 0}`, realized canonically as
`Optimization.kelleyExactSet`. -/
def exactLpFeasibleSet (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) :
    Set (Fin n → ℝ) :=
  kelleyExactSet (lpPolytope n k) (fun _ : Unit ↦ fun a ↦ mprConstraintObj C k xR xC a - ρ)

lemma exactLpFeasibleSet_def (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (ρ : ℝ) :
    exactLpFeasibleSet C k xR xC ρ =
      kelleyExactSet (lpPolytope n k) (fun _ : Unit ↦ fun a ↦ mprConstraintObj C k xR xC a - ρ) :=
  rfl

@[simp]
theorem mem_exactLpFeasibleSet_iff (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (ρ : ℝ) (a : Fin n → ℝ) :
    a ∈ exactLpFeasibleSet C k xR xC ρ ↔
      a ∈ lpPolytope n k ∧ mprConstraintObj C k xR xC a ≤ ρ := by
  simp [exactLpFeasibleSet_def, kelleyExactSet_def]

/-- Every IP-feasible binary vector belongs to the relaxed LP feasible set. -/
theorem ipFeasibleSet_subset_exactLpFeasibleSet (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α)
    (xC : Fin m → α) (ρ : ℝ) :
    ipFeasibleSet C k xR xC ρ ⊆ exactLpFeasibleSet C k xR xC ρ := by
  intro a ha
  refine (mem_exactLpFeasibleSet_iff C k xR xC ρ a).mpr ⟨⟨fun i ↦ ?_, ha.2.1⟩, ha.2.2⟩
  rcases ha.1 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The LP relaxation provides an upper bound on the integer program (`appendixB.tex:55`). -/
theorem lp_relaxation_upper_bound (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (ρ : ℝ) (s : Fin n → ℝ) (hne : (ipFeasibleSet C k xR xC ρ).Nonempty) :
    sSup ((fun a ↦ ∑ i, a i * s i) '' ipFeasibleSet C k xR xC ρ) ≤
      sSup ((fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ) := by
  refine csSup_le_csSup ⟨∑ i : Fin n, |s i|, ?_⟩ (hne.image _)
    (Set.image_mono (ipFeasibleSet_subset_exactLpFeasibleSet C k xR xC ρ))
  rintro _ ⟨a, ha, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha0 : 0 ≤ a i := ((mem_exactLpFeasibleSet_iff C k xR xC ρ a).mp ha).1.1 i |>.1
  have ha1 : a i ≤ 1 := ((mem_exactLpFeasibleSet_iff C k xR xC ρ a).mp ha).1.1 i |>.2
  calc a i * s i ≤ a i * |s i| := mul_le_mul_of_nonneg_left (le_abs_self _) ha0
    _ ≤ 1 * |s i| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    _ = |s i| := one_mul _

/-- Integral LP exactness (`appendixB.tex:55`): if an LP maximizer `aStar` has binary entries
`{0, 1}`, then it is IP-feasible and maximizes the IP objective. -/
theorem isMaxOn_ip_of_integral_lp_maximizer (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α)
    (xC : Fin m → α) (ρ : ℝ) (s : Fin n → ℝ) {aStar : Fin n → ℝ}
    (haStar_lp : aStar ∈ exactLpFeasibleSet C k xR xC ρ)
    (haStar_max : IsMaxOn (fun a ↦ ∑ i, a i * s i) (exactLpFeasibleSet C k xR xC ρ) aStar)
    (haStar_bin : ∀ i, aStar i = 0 ∨ aStar i = 1) :
    aStar ∈ ipFeasibleSet C k xR xC ρ ∧
      IsMaxOn (fun a ↦ ∑ i, a i * s i) (ipFeasibleSet C k xR xC ρ) aStar := by
  have haStar_m : aStar ∈ lpPolytope n k ∧ mprConstraintObj C k xR xC aStar ≤ ρ :=
    (mem_exactLpFeasibleSet_iff C k xR xC ρ aStar).mp haStar_lp
  refine ⟨⟨haStar_bin, haStar_m.1.2, haStar_m.2⟩, fun a ha ↦ ?_⟩
  exact haStar_max (ipFeasibleSet_subset_exactLpFeasibleSet C k xR xC ρ ha)

/-- Base problem optimality (Appendix D, `appendixB.tex:7-11`): for any `k ≤ n`
and query similarities `s : Fin n → ℝ`, there exists a top-`k` index set `R` (`R.card = k` with
`∀ i ∈ R, ∀ j ∉ R, s j ≤ s i`) whose indicator maximizes `a ↦ ∑ i, a i * s i` over the entire
LP polytope `lpPolytope n k` (and hence over `{a ∈ {0, 1}^n | ∑ a_i = k}`). -/
theorem exists_topK_maximizes_ip_base {k : ℕ} (hk : k ≤ n) (s : Fin n → ℝ) :
    ∃ R : Finset (Fin n), R.card = k ∧ (∀ i ∈ R, ∀ j ∉ R, s j ≤ s i) ∧
      IsMaxOn (fun a ↦ ∑ i, a i * s i) (lpPolytope n k) (subsetIndicator R) := by
  classical
  have hex : ∃ R : Finset (Fin n), R.card = k ∧ ∀ i ∈ R, ∀ j ∉ R, s j ≤ s i := by
    induction k with
    | zero => exact ⟨∅, Finset.card_empty, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | succ r ih =>
      obtain ⟨R, hRcard, hRtop⟩ := ih (Nat.le_of_succ_le hk)
      have hrem : (Finset.univ \ R).Nonempty := by
        rw [← Finset.card_pos]
        have hsub := Finset.card_sdiff_add_card_inter Finset.univ R
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hRcard] at hsub
        omega
      obtain ⟨iStar, hiStar_mem, hiStar_max⟩ := Finset.exists_max_image (Finset.univ \ R) s hrem
      have hiStar_notMem : iStar ∉ R := (Finset.mem_sdiff.mp hiStar_mem).2
      refine ⟨insert iStar R, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hiStar_notMem, hRcard]
      · intro i hi j hj
        have hj_rem : j ∈ Finset.univ \ R :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjR ↦ hj (Finset.mem_insert_of_mem hjR)⟩
        rcases Finset.mem_insert.mp hi with rfl | hiR
        · exact hiStar_max j hj_rem
        · exact hRtop i hiR j fun hjR ↦ hj (Finset.mem_insert_of_mem hjR)
  obtain ⟨R, hRcard, hRtop⟩ := hex
  refine ⟨R, hRcard, hRtop, fun a ha ↦ ?_⟩
  have hind_sum : ∑ i : Fin n, subsetIndicator R i * s i = ∑ i ∈ R, s i := by
    simp [subsetIndicator_apply, ite_mul, Finset.sum_ite_mem]
  rw [Set.mem_ofPred_eq] at ha
  change ∑ i : Fin n, a i * s i ≤ ∑ i : Fin n, subsetIndicator R i * s i
  rw [hind_sum]
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · rw [Finset.card_empty] at hRcard
    subst hRcard
    have ha0 : ∀ i, a i = 0 := fun i ↦ by
      have hle : a i ≤ ∑ j, a j :=
        Finset.single_le_sum (fun j _ ↦ (ha.1 j).1) (Finset.mem_univ i)
      rw [ha.2, Nat.cast_zero] at hle
      exact le_antisymm hle (ha.1 i).1
    simp [ha0]
  · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image R s hRne
    let θ : ℝ := s i₀
    have hsplit : ∑ i ∈ R, s i - ∑ i : Fin n, a i * s i =
        ∑ i ∈ R, (1 - a i) * s i - ∑ i ∈ Finset.univ \ R, a i * s i := by
      have hU : ∑ i : Fin n, a i * s i =
          ∑ i ∈ R, a i * s i + ∑ i ∈ Finset.univ \ R, a i * s i := by
        rw [← Finset.sum_sdiff (Finset.subset_univ R) (f := fun i ↦ a i * s i), add_comm]
      rw [hU]
      have hRsub : ∑ i ∈ R, s i - ∑ i ∈ R, a i * s i = ∑ i ∈ R, (1 - a i) * s i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hbal : ∑ i ∈ R, (1 - a i) = ∑ i ∈ Finset.univ \ R, a i := by
      have hU : ∑ i : Fin n, a i = ∑ i ∈ R, a i + ∑ i ∈ Finset.univ \ R, a i := by
        rw [← Finset.sum_sdiff (Finset.subset_univ R) (f := a), add_comm]
      have hR1 : ∑ i ∈ R, (1 - a i) = (k : ℝ) - ∑ i ∈ R, a i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hRcard, mul_one]
      linarith [ha.2]
    have h1 : θ * ∑ i ∈ R, (1 - a i) ≤ ∑ i ∈ R, (1 - a i) * s i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h01 : 0 ≤ 1 - a i := sub_nonneg.mpr (ha.1 i).2
      simpa only [mul_comm θ] using mul_le_mul_of_nonneg_left (hi₀_min i hi) h01
    have h2 : ∑ i ∈ Finset.univ \ R, a i * s i ≤ θ * ∑ i ∈ Finset.univ \ R, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_not : i ∉ R := (Finset.mem_sdiff.mp hi).2
      have hsi : s i ≤ θ := hRtop i₀ hi₀_mem i hi_not
      simpa only [mul_comm θ] using mul_le_mul_of_nonneg_left hsi (ha.1 i).1
    have hθbal : θ * ∑ i ∈ R, (1 - a i) = θ * ∑ i ∈ Finset.univ \ R, a i := congrArg (θ * ·) hbal
    linarith

/-- Closed-form QP equivalence (Appendix D.1, `appendixB.tex:91-97`): for binary
`subsetIndicator R` with `R.card = k`, the normalized-linear MPR constraint `G(a) ≤ ρ` is
equivalent to the second-order cone constraint `√(mk/(m+k)) * ‖U_lᵀ \tilde{a}‖_2 ≤ ρ`. -/
theorem mprConstraintObj_linearClass_eq_fullSVD_iff {k l : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hl_pos : 1 ≤ l) (hl : l ≤ n + m) {R : Finset (Fin n)} (hR : R.card = k)
    (xR : Fin n → (Fin l → ℝ)) (xC : Fin m → (Fin l → ℝ))
    {F : Matrix.FullSVD (n + m) l}
    (hF : F.IsFullSVD (Matrix.of (concatItems xR xC)))
    (hrank : (Matrix.of (concatItems xR xC)).rank = l) (ρ : ℝ) :
    let U_l : Matrix (Fin (n + m)) (Fin l) ℝ := F.U.submatrix id (Fin.castLE hl)
    let C' := normalizedClass (linearClass l) (concatItems xR xC)
      (((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ)))
    mprConstraintObj C' k xR xC (subsetIndicator R) ≤ ρ ↔
      √(((m : ℝ) * (k : ℝ)) / ((m : ℝ) + (k : ℝ))) *
        √(∑ j : Fin l, (U_l.transpose.mulVec (tildeVec (subsetIndicator R) k m)) j ^ 2) ≤ ρ := by
  intro U_l C'
  rw [mprConstraintObj_subsetIndicator_eq_empiricalMpr C' hR,
    empiricalMpr_normalizedLinearClass_eq_fullSVD hk hm hl_pos hl hR xR xC hF hrank]

end Formulation

/-! ### 2. Convexity, Lipschitz Continuity, and Repaired Subgradient Cut (Proposition 5) -/

section Subgradient

variable {α : Type*} {n m : ℕ}

private lemma bddAbove_abs_mprSignedGap {C : Set (α → ℝ)} (k : ℕ)
    (xR : Fin n → α) (xC : Fin m → α) {M : ℝ}
    (hMR : ∀ c ∈ C, ∀ i, |c (xR i)| ≤ M) (hMC : ∀ c ∈ C, ∀ j, |c (xC j)| ≤ M)
    (a : Fin n → ℝ) :
    BddAbove ((fun c ↦ |mprSignedGap k xR xC c a|) '' C) := by
  refine ⟨(1 / (k : ℝ)) * (∑ i : Fin n, |a i| * M) + (1 / (m : ℝ)) * (m * M), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  dsimp only
  rw [mprSignedGap_def]
  have h1 : |(1 / (k : ℝ)) * ∑ i : Fin n, a i * c (xR i)| ≤
      (1 / (k : ℝ)) * ∑ i : Fin n, |a i| * M := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg k))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (one_div_nonneg.mpr (Nat.cast_nonneg k))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hMR c hc i) (abs_nonneg _)
  have h2 : |(1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)| ≤ (1 / (m : ℝ)) * (m * M) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m))]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (one_div_nonneg.mpr (Nat.cast_nonneg m))
    calc ∑ j : Fin m, |c (xC j)| ≤ ∑ _j : Fin m, M := Finset.sum_le_sum fun j _ ↦ hMC c hc j
      _ = m * M := by simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- `mprConstraintObj` is convex on `Set.univ` whenever `|g(a, c)|` is bounded above over `C`
at every `a : Fin n → ℝ`. -/
theorem convexOn_mprConstraintObj (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    (hbdd : ∀ a : Fin n → ℝ, BddAbove ((fun c ↦ |mprSignedGap k xR xC c a|) '' C)) :
    ConvexOn ℝ Set.univ (mprConstraintObj C k xR xC) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [mprConstraintObj_def]
  refine csSup_le (hCne.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  dsimp only
  have hlin : mprSignedGap k xR xC c (u • a + v • b) =
      u * mprSignedGap k xR xC c a + v * mprSignedGap k xR xC c b := by
    simp only [mprSignedGap_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin n, (u * a i + v * b i) * c (xR i) =
        u * ∑ i : Fin n, a i * c (xR i) + v * ∑ i : Fin n, b i * c (xR i) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsum]
    have hC : u * ((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)) +
        v * ((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)) = (1 / (m : ℝ)) * ∑ j : Fin m, c (xC j) := by
      calc u * ((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)) +
            v * ((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j))
          = (u + v) * ((1 / (m : ℝ)) * ∑ j : Fin m, c (xC j)) := by ring
        _ = (1 / (m : ℝ)) * ∑ j : Fin m, c (xC j) := by rw [huv, one_mul]
    linarith
  rw [hlin]
  have htri : |u * mprSignedGap k xR xC c a + v * mprSignedGap k xR xC c b| ≤
      |u * mprSignedGap k xR xC c a| + |v * mprSignedGap k xR xC c b| := abs_add_le _ _
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at htri
  have hGa : |mprSignedGap k xR xC c a| ≤ mprConstraintObj C k xR xC a :=
    le_csSup (hbdd a) ⟨c, hc, rfl⟩
  have hGb : |mprSignedGap k xR xC c b| ≤ mprConstraintObj C k xR xC b :=
    le_csSup (hbdd b) ⟨c, hc, rfl⟩
  exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hGa hu)
    (mul_le_mul_of_nonneg_left hGb hv))

/-- Lipschitz estimate for `mprConstraintObj` when evaluations over `C` are bounded by `M ≥ 0`. -/
theorem abs_mprConstraintObj_sub_le (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    {M : ℝ} (hM : 0 ≤ M) (hMR : ∀ c ∈ C, ∀ i, |c (xR i)| ≤ M)
    (hMC : ∀ c ∈ C, ∀ j, |c (xC j)| ≤ M) (a b : Fin n → ℝ) :
    |mprConstraintObj C k xR xC a - mprConstraintObj C k xR xC b| ≤
      (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i| := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp only [mprConstraintObj_def, Set.image_empty, Real.sSup_empty, sub_self, abs_zero]
    exact mul_nonneg (div_nonneg hM (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hlip : ∀ c ∈ C, |(|mprSignedGap k xR xC c a| - |mprSignedGap k xR xC c b|)| ≤
      (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i| := fun c hc ↦ by
    have hdiff : mprSignedGap k xR xC c a - mprSignedGap k xR xC c b =
        (1 / (k : ℝ)) * ∑ i : Fin n, (a i - b i) * c (xR i) := by
      simp only [mprSignedGap_def]
      calc (1 / (k : ℝ)) * ∑ i : Fin n, a i * c (xR i) - (1 / (m : ℝ)) * ∑ j : Fin m, c (xC j) -
            ((1 / (k : ℝ)) * ∑ i : Fin n, b i * c (xR i) -
              (1 / (m : ℝ)) * ∑ j : Fin m, c (xC j))
          = (1 / (k : ℝ)) * (∑ i : Fin n, a i * c (xR i) - ∑ i : Fin n, b i * c (xR i)) := by
            ring
        _ = (1 / (k : ℝ)) * ∑ i : Fin n, (a i - b i) * c (xR i) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hle : |mprSignedGap k xR xC c a - mprSignedGap k xR xC c b| ≤
        (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i| := by
      rw [hdiff, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg k))]
      calc (1 / (k : ℝ)) * |∑ i : Fin n, (a i - b i) * c (xR i)|
          ≤ (1 / (k : ℝ)) * ∑ i : Fin n, |(a i - b i) * c (xR i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr (Nat.cast_nonneg k))
        _ ≤ (1 / (k : ℝ)) * ∑ i : Fin n, |a i - b i| * M := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (one_div_nonneg.mpr (Nat.cast_nonneg k))
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hMR c hc i) (abs_nonneg _)
        _ = (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i| := by
            rw [← Finset.sum_mul, div_eq_mul_one_div]; ring
    exact (abs_abs_sub_abs_le _ _).trans hle
  let B : ℝ := (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i|
  have hba := bddAbove_abs_mprSignedGap k xR xC hMR hMC a
  have hbb := bddAbove_abs_mprSignedGap k xR xC hMR hMC b
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add.mpr (csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_)
    rintro _ ⟨c, hc, rfl⟩
    have h1 := (le_abs_self _).trans (hlip c hc)
    have h2 : |mprSignedGap k xR xC c b| ≤ mprConstraintObj C k xR xC b :=
      le_csSup hbb ⟨c, hc, rfl⟩
    linarith
  · refine sub_le_iff_le_add.mpr (csSup_le (Set.Nonempty.image _ ⟨c₀, hc₀⟩) ?_)
    rintro _ ⟨c, hc, rfl⟩
    have h1 := (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hlip c hc))
    have h2 : |mprSignedGap k xR xC c a| ≤ mprConstraintObj C k xR xC a :=
      le_csSup hba ⟨c, hc, rfl⟩
    linarith

/-- Continuity of `mprConstraintObj` on `Fin n → ℝ` when evaluations over `C` are bounded. -/
theorem continuous_mprConstraintObj (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α)
    {M : ℝ} (hM : 0 ≤ M) (hMR : ∀ c ∈ C, ∀ i, |c (xR i)| ≤ M)
    (hMC : ∀ c ∈ C, ∀ j, |c (xC j)| ≤ M) :
    Continuous (mprConstraintObj C k xR xC) := by
  refine continuous_iff_continuousAt.mpr fun b ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont_sum : Continuous (fun a : Fin n → ℝ ↦ ∑ i : Fin n, |a i - b i|) :=
    continuous_finset_sum_real Finset.univ (fun i (a : Fin n → ℝ) ↦ |a i - b i|) fun i ↦
      ((continuous_apply i).sub continuous_const).abs
  have hsum : Tendsto (fun a : Fin n → ℝ ↦ ∑ i : Fin n, |a i - b i|) (𝓝 b) (𝓝 0) := by
    simpa using hcont_sum.tendsto b
  have hzero : Tendsto (fun a : Fin n → ℝ ↦ (M / (k : ℝ)) * ∑ i : Fin n, |a i - b i|)
      (𝓝 b) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hsum
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hzero
  simpa only [Real.norm_eq_abs] using abs_mprConstraintObj_sub_le C k xR xC hM hMR hMC a b

/-- Repaired subgradient vector `g* = (sign(g(a*, c*)) / k) * c*(xR)` (Proposition 5,
repairing the omitted `1 / k` factor and `0 / 0` case at `g(a*, c*) = 0`). -/
def mprSubgrad (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (cStar : α → ℝ)
    (aStar : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (Real.sign (mprSignedGap k xR xC cStar aStar) / (k : ℝ)) * cStar (xR i)

lemma mprSubgrad_def (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (cStar : α → ℝ)
    (aStar : Fin n → ℝ) :
    mprSubgrad k xR xC cStar aStar =
      fun i ↦ (Real.sign (mprSignedGap k xR xC cStar aStar) / (k : ℝ)) * cStar (xR i) := rfl

/-- Repaired Proposition 5 (Appendix D, `appendixB.tex:27-44`):
whenever `cStar ∈ C` attains `G(aStar) = |g(aStar, cStar)|` and `|g(a, c)|` is bounded above
over `C`, `mprSubgrad` satisfies the global subgradient inequality
`G(aStar) + g*ᵀ (a - aStar) ≤ G(a)` for all `a : Fin n → ℝ`. -/
theorem mprConstraintObj_add_dotProduct_mprSubgrad_le (C : Set (α → ℝ)) (k : ℕ)
    (xR : Fin n → α) (xC : Fin m → α) {cStar : α → ℝ} (hcStar : cStar ∈ C) {aStar : Fin n → ℝ}
    (hatt : mprConstraintObj C k xR xC aStar = |mprSignedGap k xR xC cStar aStar|)
    (a : Fin n → ℝ) (hbdd_a : BddAbove ((fun c ↦ |mprSignedGap k xR xC c a|) '' C)) :
    mprConstraintObj C k xR xC aStar +
        dotProduct (mprSubgrad k xR xC cStar aStar) (a - aStar) ≤
      mprConstraintObj C k xR xC a := by
  let g0 : ℝ := mprSignedGap k xR xC cStar aStar
  have hdiff : dotProduct (fun i ↦ (1 / (k : ℝ)) * cStar (xR i)) (a - aStar) =
      mprSignedGap k xR xC cStar a - g0 := by
    simp only [dotProduct, Pi.sub_apply, mprSignedGap_def, g0]
    calc ∑ i : Fin n, (1 / (k : ℝ)) * cStar (xR i) * (a i - aStar i)
        = (1 / (k : ℝ)) * ∑ i : Fin n, (a i * cStar (xR i) - aStar i * cStar (xR i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 / (k : ℝ)) * ∑ i : Fin n, a i * cStar (xR i) -
            (1 / (k : ℝ)) * ∑ i : Fin n, aStar i * cStar (xR i) := by
          rw [Finset.sum_sub_distrib, mul_sub]
      _ = _ := by ring
  have hdot : dotProduct (mprSubgrad k xR xC cStar aStar) (a - aStar) =
      Real.sign g0 * (mprSignedGap k xR xC cStar a - g0) := by
    rw [← hdiff]
    simp only [dotProduct, mprSubgrad_def, g0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hatt, hdot]
  have hle_Ga : |mprSignedGap k xR xC cStar a| ≤ mprConstraintObj C k xR xC a :=
    le_csSup hbdd_a ⟨cStar, hcStar, rfl⟩
  change |g0| + Real.sign g0 * (mprSignedGap k xR xC cStar a - g0) ≤ mprConstraintObj C k xR xC a
  obtain hn | h0 | hp := lt_trichotomy g0 0
  · rw [abs_of_neg hn, Real.sign_of_neg hn]
    have hneg : -mprSignedGap k xR xC cStar a ≤ |mprSignedGap k xR xC cStar a| := neg_le_abs _
    linarith
  · rw [h0, abs_zero, Real.sign_zero, zero_mul, add_zero]
    exact mprConstraintObj_nonneg C k xR xC a
  · rw [abs_of_pos hp, Real.sign_of_pos hp]
    have hpos : mprSignedGap k xR xC cStar a ≤ |mprSignedGap k xR xC cStar a| := le_abs_self _
    linarith

/-- Membership of `mprSubgrad` in `TauCeti.subdifferential` with respect to `dotProductBilin`. -/
theorem mprSubgrad_mem_subdifferential (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α)
    (xC : Fin m → α) {cStar : α → ℝ} (hcStar : cStar ∈ C) {aStar : Fin n → ℝ}
    (hatt : mprConstraintObj C k xR xC aStar = |mprSignedGap k xR xC cStar aStar|)
    (hbdd : ∀ a : Fin n → ℝ, BddAbove ((fun c ↦ |mprSignedGap k xR xC c a|) '' C)) :
    mprSubgrad k xR xC cStar aStar ∈
      TauCeti.subdifferential (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (fun a ↦ (mprConstraintObj C k xR xC a : EReal)) aStar := by
  refine (TauCeti.mem_subdifferential_coe_iff
    (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (mprConstraintObj C k xR xC)).mpr fun a ↦ ?_
  have hcomm : (dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (a - aStar) (mprSubgrad k xR xC cStar aStar) =
      dotProduct (mprSubgrad k xR xC cStar aStar) (a - aStar) := by
    simp [dotProductBilin_apply_apply, dotProduct_comm]
  rw [hcomm]
  exact mprConstraintObj_add_dotProduct_mprSubgrad_le C k xR xC hcStar hatt a (hbdd a)

end Subgradient

/-! ### 3. Cutting-Plane Convergence via `Optimization.Kelley` (`appendixB.tex:46-52`) -/

section KelleyConvergence

variable {α : Type*} {n m : ℕ}

/-- Continuous linear functional `a ↦ dotProduct v a` on `Fin n → ℝ`. -/
def dotProductCLM (n : ℕ) (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((dotProductBilin ℝ ℝ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ).flip v)

@[simp]
theorem dotProductCLM_apply (n : ℕ) (v a : Fin n → ℝ) :
    dotProductCLM n v a = dotProduct v a := by
  simp [dotProductCLM, dotProduct_comm]

/-- First-order cutting-plane family `Optimization.affineSubgradCut` for the MOPR constraint
`a ↦ G(a) - ρ` with subgradient selector `subg : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def mprKelleyCut (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ)
    (subg : (Fin n → ℝ) → (Fin n → ℝ)) :
    (Fin n → ℝ) → Unit → (Fin n → ℝ) → ℝ :=
  affineSubgradCut (fun _ : Unit ↦ fun a ↦ mprConstraintObj C k xR xC a - ρ)
    (fun _ z ↦ dotProductCLM n (subg z))

lemma mprKelleyCut_def (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ)
    (subg : (Fin n → ℝ) → (Fin n → ℝ)) :
    mprKelleyCut C k xR xC ρ subg =
      affineSubgradCut (fun _ : Unit ↦ fun a ↦ mprConstraintObj C k xR xC a - ρ)
        (fun _ z ↦ dotProductCLM n (subg z)) := rfl

@[simp]
theorem mprKelleyCut_apply (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ)
    (subg : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) (u : Unit) (a : Fin n → ℝ) :
    mprKelleyCut C k xR xC ρ subg z u a =
      (mprConstraintObj C k xR xC z - ρ) + dotProduct (subg z) (a - z) := by
  rw [mprKelleyCut_def]
  unfold affineSubgradCut
  simp [dotProductCLM_apply]

/-- Validity of `mprKelleyCut` as an `Optimization.IsKelleyCutFamily` on `lpPolytope n k`. -/
theorem isKelleyCutFamily_mprKelleyCut (C : Set (α → ℝ)) (k : ℕ) (xR : Fin n → α)
    (xC : Fin m → α) (ρ : ℝ) (subg : (Fin n → ℝ) → (Fin n → ℝ))
    (hsub : ∀ z, ∀ a ∈ lpPolytope n k,
      mprConstraintObj C k xR xC z + dotProduct (subg z) (a - z) ≤
        mprConstraintObj C k xR xC a) :
    IsKelleyCutFamily (lpPolytope n k) (fun _ : Unit ↦ fun a ↦ mprConstraintObj C k xR xC a - ρ)
      (mprKelleyCut C k xR xC ρ subg) := by
  refine isKelleyCutFamily_affineSubgradCut fun z a ha _ ↦ ?_
  simp only [dotProductCLM_apply]
  linarith [hsub z a ha]

/-- Direct Kelley cutting-plane convergence (`PaperLib.Optimization.CuttingPlane.Kelley`)
when the subgradient selector `subg` is continuous on `lpPolytope n k`: produces an `IsKelleySeq`
whose utility values converge to the exact LP optimum and whose MPR violation vanishes. -/
theorem exists_mopr_kelley_convergence_of_continuous_subgrad (C : Set (α → ℝ)) (k : ℕ)
    (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) (s : Fin n → ℝ)
    (hcontG : Continuous (mprConstraintObj C k xR xC))
    (hne : (exactLpFeasibleSet C k xR xC ρ).Nonempty)
    (subg : (Fin n → ℝ) → (Fin n → ℝ))
    (hsub : ∀ z, ∀ a ∈ lpPolytope n k,
      mprConstraintObj C k xR xC z + dotProduct (subg z) (a - z) ≤
        mprConstraintObj C k xR xC a)
    (hcont_subg : ContinuousOn subg (lpPolytope n k)) :
    ∃ aSeq : ℕ → Fin n → ℝ,
      IsKelleySeq (lpPolytope n k) (fun a ↦ -∑ i, a i * s i)
        (mprKelleyCut C k xR xC ρ subg) (kelleyCutSeq ∅ aSeq) aSeq ∧
      Tendsto (fun t ↦ ∑ i, aSeq t i * s i) atTop
        (𝓝 (sSup ((fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ))) ∧
      Tendsto (fun t ↦ max 0 (mprConstraintObj C k xR xC (aSeq t) - ρ)) atTop (𝓝 0) := by
  let K := lpPolytope n k
  let f : (Fin n → ℝ) → ℝ := fun a ↦ -∑ i, a i * s i
  let g : Unit → (Fin n → ℝ) → ℝ := fun _ a ↦ mprConstraintObj C k xR xC a - ρ
  let cut := mprKelleyCut C k xR xC ρ subg
  have hK : IsCompact K := isCompact_lpPolytope n k
  have hf_cont : Continuous f :=
    (continuous_finset_sum_real Finset.univ (fun i (a : Fin n → ℝ) ↦ a i * s i) fun i ↦
      (continuous_apply i).mul continuous_const).neg
  have hCut : IsKelleyCutFamily K g cut := isKelleyCutFamily_mprKelleyCut C k xR xC ρ subg hsub
  have hs_clm : ContinuousOn (fun z ↦ dotProductCLM n (subg z)) K := by
    let lin : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ dotProductCLM n v
          map_add' := fun u v ↦ by ext a; simp [add_dotProduct]
          map_smul' := fun r v ↦ by ext a; simp [smul_dotProduct] }
    exact lin.continuous.continuousOn.comp hcont_subg fun _ _ ↦ Set.mem_univ _
  have hJoint : ∀ u : Unit, ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ cut p.1 u p.2)
      (K ×ˢ K) := fun _ ↦
    continuousOn_prod_affineSubgradCut (hcontG.sub continuous_const).continuousOn hs_clm
  obtain ⟨aSeq, hSeq⟩ := exists_isKelleySeq_kelleyCutSeq hK hf_cont.continuousOn hne hCut
    (fun z u ↦ continuousOn_affineSubgradCut K g (fun _ z ↦ dotProductCLM n (subg z)) z u) ∅
  have hObj := hSeq.tendsto_obj_sInf hK hf_cont.continuousOn hCut hJoint
  have hViol := hSeq.tendsto_posPart_violation_zero hK hCut hJoint ()
  have hSInf : -sInf (f '' exactLpFeasibleSet C k xR xC ρ) =
      sSup ((fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ) := by
    have heq : (fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ =
        -(f '' exactLpFeasibleSet C k xR xC ρ) := by
      ext y
      simp only [Set.mem_image, Set.mem_neg, f]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by simp⟩
      · rintro ⟨a, ha, ha_eq⟩
        exact ⟨a, ha, by linarith⟩
    rw [heq, Real.sSup_neg]
  refine ⟨aSeq, hSeq, ?_, hViol⟩
  have hObj' : Tendsto (fun t ↦ ∑ i, aSeq t i * s i) atTop
      (𝓝 (-sInf (f '' exactLpFeasibleSet C k xR xC ρ))) := by
    rw [exactLpFeasibleSet_def]
    simpa [f, K, g] using hObj.neg
  rwa [hSInf] at hObj'

/-- Unconditional cutting-plane convergence for MOPR (`appendixB.tex:50`) with arbitrary
(possibly discontinuous) bounded subgradient selectors `subg`: along the Kelley sequence on the
compact polytope `lpPolytope n k`, the utility `∑ a_t i * s i` converges to the exact LP optimum
and the constraint violation `max 0 (G(a_t) - ρ)` converges to `0`. -/
theorem exists_mopr_kelley_convergence_of_bounded_subgrad (C : Set (α → ℝ)) (k : ℕ)
    (xR : Fin n → α) (xC : Fin m → α) (ρ : ℝ) (s : Fin n → ℝ)
    (hcontG : Continuous (mprConstraintObj C k xR xC))
    (hne : (exactLpFeasibleSet C k xR xC ρ).Nonempty)
    (subg : (Fin n → ℝ) → (Fin n → ℝ))
    (hsub : ∀ z, ∀ a ∈ lpPolytope n k,
      mprConstraintObj C k xR xC z + dotProduct (subg z) (a - z) ≤
        mprConstraintObj C k xR xC a)
    {B : ℝ} (hbdd : ∀ z ∈ lpPolytope n k, ∀ i, |subg z i| ≤ B) :
    ∃ aSeq : ℕ → Fin n → ℝ,
      IsKelleySeq (lpPolytope n k) (fun a ↦ -∑ i, a i * s i)
        (mprKelleyCut C k xR xC ρ subg) (kelleyCutSeq ∅ aSeq) aSeq ∧
      Tendsto (fun t ↦ ∑ i, aSeq t i * s i) atTop
        (𝓝 (sSup ((fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ))) ∧
      Tendsto (fun t ↦ max 0 (mprConstraintObj C k xR xC (aSeq t) - ρ)) atTop (𝓝 0) := by
  let K := lpPolytope n k
  let f : (Fin n → ℝ) → ℝ := fun a ↦ -∑ i, a i * s i
  let g : Unit → (Fin n → ℝ) → ℝ := fun _ a ↦ mprConstraintObj C k xR xC a - ρ
  let cut := mprKelleyCut C k xR xC ρ subg
  have hK : IsCompact K := isCompact_lpPolytope n k
  have hf_cont : Continuous f :=
    (continuous_finset_sum_real Finset.univ (fun i (a : Fin n → ℝ) ↦ a i * s i) fun i ↦
      (continuous_apply i).mul continuous_const).neg
  have hCut : IsKelleyCutFamily K g cut := isKelleyCutFamily_mprKelleyCut C k xR xC ρ subg hsub
  obtain ⟨aSeq, hSeq⟩ := exists_isKelleySeq_kelleyCutSeq hK hf_cont.continuousOn hne hCut
    (fun z u ↦ continuousOn_affineSubgradCut K g (fun _ z ↦ dotProductCLM n (subg z)) z u) ∅
  have hK_closed : IsClosed K := hK.isClosed
  have hcluster_exact : ∀ {φ : ℕ → ℕ} {aStar : Fin n → ℝ}, StrictMono φ →
      Tendsto (fun j ↦ aSeq (φ j)) atTop (𝓝 aStar) →
      aStar ∈ exactLpFeasibleSet C k xR xC ρ := by
    intro φ aStar hφ hLim
    have haStar_K : aStar ∈ K :=
      hK_closed.mem_of_tendsto hLim (Eventually.of_forall fun j ↦ hSeq.mem_domain (φ j))
    refine (mem_exactLpFeasibleSet_iff C k xR xC ρ aStar).mpr ⟨haStar_K, ?_⟩
    have hCutLe : ∀ j, g () (aSeq (φ j)) +
        dotProduct (subg (aSeq (φ j))) (aSeq (φ (j + 1)) - aSeq (φ j)) ≤ 0 := fun j ↦ by
      have hmem := (hSeq.mem_relaxed (φ (j + 1))).2 (aSeq (φ j))
        (hSeq.mem_cuts_of_lt (hφ (Nat.lt_succ_self j))) ()
      simpa [cut, mprKelleyCut_apply] using hmem
    have hG_lim : Tendsto (fun j ↦ g () (aSeq (φ j))) atTop (𝓝 (g () aStar)) :=
      ((hcontG.sub continuous_const).tendsto aStar).comp hLim
    have hDiff_zero : Tendsto (fun j ↦ ∑ i : Fin n, |aSeq (φ (j + 1)) i - aSeq (φ j) i|)
        atTop (𝓝 0) := by
      have hdiff_vec : Tendsto (fun j ↦ aSeq (φ (j + 1)) - aSeq (φ j)) atTop (𝓝 0) := by
        have ht := (hLim.comp (tendsto_add_atTop_nat 1)).sub hLim
        simpa only [Function.comp_apply, sub_self] using ht
      have hsum_norm : Continuous (fun v : Fin n → ℝ ↦ ∑ i : Fin n, |v i|) :=
        continuous_finset_sum_real Finset.univ (fun i (v : Fin n → ℝ) ↦ |v i|) fun i ↦
          (continuous_apply i).abs
      have ht := (hsum_norm.tendsto 0).comp hdiff_vec
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] at ht
      exact ht.congr fun j ↦ by simp
    have hDot_zero : Tendsto
        (fun j ↦ dotProduct (subg (aSeq (φ j))) (aSeq (φ (j + 1)) - aSeq (φ j)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ ?_)
        (by simpa using (tendsto_const_nhds (x := B)).mul hDiff_zero)
      rw [Real.norm_eq_abs, dotProduct]
      calc |∑ i : Fin n, subg (aSeq (φ j)) i * (aSeq (φ (j + 1)) - aSeq (φ j)) i|
          ≤ ∑ i : Fin n, |subg (aSeq (φ j)) i * (aSeq (φ (j + 1)) - aSeq (φ j)) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |subg (aSeq (φ j)) i| * |aSeq (φ (j + 1)) i - aSeq (φ j) i| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, Pi.sub_apply]
        _ ≤ ∑ i : Fin n, B * |aSeq (φ (j + 1)) i - aSeq (φ j) i| :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hbdd _ (hSeq.mem_domain (φ j)) i) (abs_nonneg _)
        _ = B * ∑ i : Fin n, |aSeq (φ (j + 1)) i - aSeq (φ j) i| := by
            rw [← Finset.mul_sum]
    have hSum_lim : Tendsto (fun j ↦ g () (aSeq (φ j)) +
        dotProduct (subg (aSeq (φ j))) (aSeq (φ (j + 1)) - aSeq (φ j)))
        atTop (𝓝 (g () aStar + 0)) := hG_lim.add hDot_zero
    have hg_le : g () aStar ≤ 0 := by
      simpa only [add_zero] using le_of_tendsto hSum_lim (Eventually.of_forall hCutLe)
    exact sub_nonpos.mp hg_le
  obtain ⟨aStar, _, φ, hφ, hLim⟩ := hK.tendsto_subseq hSeq.mem_domain
  have haStar_exact := hcluster_exact hφ hLim
  have haStar_min : IsMinOn f (exactLpFeasibleSet C k xR xC ρ) aStar := by
    intro y hy
    have hf_lim : Tendsto (fun j ↦ f (aSeq (φ j))) atTop (𝓝 (f aStar)) :=
      (hf_cont.tendsto aStar).comp hLim
    exact le_of_tendsto hf_lim (Eventually.of_forall fun j ↦ hSeq.obj_le_of_mem_exact hCut (φ j) hy)
  have hf_eq : f aStar = sInf (f '' exactLpFeasibleSet C k xR xC ρ) :=
    le_antisymm (le_csInf ⟨f aStar, aStar, haStar_exact, rfl⟩ fun _ ⟨y, hy, hEq⟩ ↦
        hEq ▸ haStar_min hy)
      (csInf_le (hSeq.bddBelow_image_exact hCut) ⟨aStar, haStar_exact, rfl⟩)
  have hObj : Tendsto (fun t ↦ f (aSeq t)) atTop (𝓝 (sInf (f '' exactLpFeasibleSet C k xR xC ρ))) :=
    (tendsto_iff_tendsto_subseq_of_monotone hSeq.monotone_obj hφ.tendsto_atTop).mpr
      (hf_eq ▸ (hf_cont.tendsto aStar).comp hLim)
  have hSInf : -sInf (f '' exactLpFeasibleSet C k xR xC ρ) =
      sSup ((fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ) := by
    have heq : (fun a ↦ ∑ i, a i * s i) '' exactLpFeasibleSet C k xR xC ρ =
        -(f '' exactLpFeasibleSet C k xR xC ρ) := by
      ext y
      simp only [Set.mem_image, Set.mem_neg, f]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, by simp⟩
      · rintro ⟨a, ha, ha_eq⟩
        exact ⟨a, ha, by linarith⟩
    rw [heq, Real.sSup_neg]
  have hViol : Tendsto (fun t ↦ max 0 (g () (aSeq t))) atTop (𝓝 0) := by
    have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    let ySeq : ℕ → ↥K := fun t ↦ ⟨aSeq t, hSeq.mem_domain t⟩
    let exactSub : Set ↥K := {z : ↥K | z.1 ∈ exactLpFeasibleSet C k xR xC ρ}
    have hNhdsSet : Tendsto ySeq atTop (𝓝ˢ exactSub) := by
      refine isCompact_univ.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall fun _ ↦ trivial)
        ?_
      intro z _ hzClust
      obtain ⟨ψ, hψ, hLimSub⟩ := hzClust.tendsto_subseq
      exact hcluster_exact hψ ((continuous_subtype_val.tendsto z).comp hLimSub)
    let viol : ↥K → ℝ := fun z ↦ max 0 (g () z.1)
    have hContViol : Continuous viol :=
      continuous_const.max ((hcontG.sub continuous_const).comp continuous_subtype_val)
    refine tendsto_def.mpr fun U hU ↦ tendsto_def.mp hNhdsSet (viol ⁻¹' U) ?_
    refine mem_nhdsSet_iff_forall.mpr fun z hz ↦ ?_
    have hzZero : viol z = 0 := by
      have hg0 : g () z.1 ≤ 0 :=
        sub_nonpos.mpr ((mem_exactLpFeasibleSet_iff C k xR xC ρ z.1).mp hz).2
      exact max_eq_left hg0
    exact hContViol.tendsto z (hzZero.symm ▸ hU)
  refine ⟨aSeq, hSeq, ?_, hViol⟩
  have hObj' : Tendsto (fun t ↦ ∑ i, aSeq t i * s i) atTop
      (𝓝 (-sInf (f '' exactLpFeasibleSet C k xR xC ρ))) := by
    simpa [f] using hObj.neg
  rwa [hSInf] at hObj'

end KelleyConvergence

/-! ### 4. Intended-Domain Non-Vacuity Witness for MOPR -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2) × Bool` for MOPR (`ipFeasibleSet`,
`lpPolytope`, `exactLpFeasibleSet`, `mprSubgrad`, `TauCeti.subdifferential`, and `mprKelleyCut`). -/
theorem exists_intendedDomain_mopr_witness :
    let wEmb : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, 0]
    let wStat : EuclideanSpace ℝ (Fin 2) × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
    let xR : Fin 2 → EuclideanSpace ℝ (Fin 2) × Bool := ![(wEmb 1, true), (wEmb 0, false)]
    let xC : Fin 2 → EuclideanSpace ℝ (Fin 2) × Bool := ![(wEmb 1, true), (wEmb 0, false)]
    let C : Set (EuclideanSpace ℝ (Fin 2) × Bool → ℝ) := {wStat}
    let aStar : Fin 2 → ℝ := ![1, 0]
    aStar ∈ lpPolytope 2 1 ∧
      aStar ∉ ipFeasibleSet C 1 xR xC (1 / 2) ∧
      ![0, 1] ∈ ipFeasibleSet C 1 xR xC 1 ∧
      ![(1 / 2 : ℝ), (1 / 2 : ℝ)] ∈ exactLpFeasibleSet C 1 xR xC 0 ∧
      mprSubgrad 1 xR xC wStat aStar ∈
        TauCeti.subdifferential (dotProductBilin ℝ ℝ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
          (fun a ↦ (mprConstraintObj C 1 xR xC a : EReal)) aStar ∧
      IsKelleyCutFamily (lpPolytope 2 1) (fun _ : Unit ↦ fun a ↦ mprConstraintObj C 1 xR xC a)
        (mprKelleyCut C 1 xR xC 0 (fun a ↦ mprSubgrad 1 xR xC wStat a)) := by
  intro wEmb wStat xR xC C aStar
  have hSigned : ∀ a : Fin 2 → ℝ, mprSignedGap 1 xR xC wStat a = a 0 - a 1 := fun a ↦ by
    simp [mprSignedGap_def, Fin.sum_univ_two, xR, xC, wStat]
    ring
  have hObj : ∀ a : Fin 2 → ℝ, mprConstraintObj C 1 xR xC a = |a 0 - a 1| := fun a ↦ by
    simp [mprConstraintObj_def, C, hSigned]
  have haStar_poly : aStar ∈ lpPolytope 2 1 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [aStar], by simp [Fin.sum_univ_two, aStar]⟩
  have haStar_notIp : aStar ∉ ipFeasibleSet C 1 xR xC (1 / 2) := by
    intro h
    have hle := h.2.2
    rw [hObj] at hle
    norm_num [aStar] at hle
  have h01_ip : ![(0 : ℝ), 1] ∈ ipFeasibleSet C 1 xR xC 1 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_two], ?_⟩
    rw [hObj]
    norm_num
  have hhalf_lp : ![(1 / 2 : ℝ), (1 / 2 : ℝ)] ∈ exactLpFeasibleSet C 1 xR xC 0 := by
    refine (mem_exactLpFeasibleSet_iff C 1 xR xC 0 _).mpr ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · rw [hObj]; norm_num
  have hSubg : mprSubgrad 1 xR xC wStat aStar ∈
      TauCeti.subdifferential (dotProductBilin ℝ ℝ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
        (fun a ↦ (mprConstraintObj C 1 xR xC a : EReal)) aStar := by
    refine mprSubgrad_mem_subdifferential C 1 xR xC (Set.mem_singleton wStat)
      (by simp [mprConstraintObj_def, C]) fun a ↦ ⟨|mprSignedGap 1 xR xC wStat a|, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [Set.mem_singleton_iff.mp hc]
  have hCut : IsKelleyCutFamily (lpPolytope 2 1)
      (fun _ : Unit ↦ fun a ↦ mprConstraintObj C 1 xR xC a)
      (mprKelleyCut C 1 xR xC 0 (fun a ↦ mprSubgrad 1 xR xC wStat a)) := by
    have hCut0 := isKelleyCutFamily_mprKelleyCut C 1 xR xC 0
      (fun a ↦ mprSubgrad 1 xR xC wStat a) fun z a _ ↦
        mprConstraintObj_add_dotProduct_mprSubgrad_le C 1 xR xC
          (Set.mem_singleton wStat) (by simp [mprConstraintObj_def, C]) a
          ⟨|mprSignedGap 1 xR xC wStat a|, by
            rintro _ ⟨c, hc, rfl⟩
            rw [Set.mem_singleton_iff.mp hc]⟩
    simpa only [sub_zero] using hCut0
  exact ⟨haStar_poly, haStar_notIp, h01_ip, hhalf_lp, hSubg, hCut⟩

end Witness

end Papers.arxiv_2407_08571
