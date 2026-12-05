module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, Emmanuel Moulay,
   Patrick Coirault, and Jérôme Le Ny, "An ADMM-Based Approach to Quadratically-Regularized
   Distributed Optimal Transport on Graphs", arXiv:2410.05509 (IEEE.tex, 2025-07-06),
   https://arxiv.org/abs/2410.05509. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2410_05509.DistributedADMM

/-!
# Convergence of Distributed ADMM for Quadratically-Regularized Optimal Transport

This module formalizes the main convergence theorem (`Theorem \ref{Theorem}`), uncapacitated
convergence (`Remark III.2`), stopping residual convergence (`\eqref{error}`), general convex
consensus extension (`Remark III.3`, `\eqref{consensus}`), and a concrete strongly-connected
digraph witness for Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, and Jérôme Le Ny,
*"An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs"*,
`arXiv:2410.05509` (`IEEE.tex`, 2025-07-06), Section III-B (Step 3) and Section IV.

## Main declarations

- **Main convergence theorem (`Theorem \ref{Theorem}`, items (i)–(iii))**:
  `Papers.arxiv_2410_05509.distributedOTADMM_tendsto_obj`,
  `Papers.arxiv_2410_05509.exists_subseq_tendsto_distributedOTADMM`,
  `Papers.arxiv_2410_05509.distributedOTADMM_subseq_consensus_optimal`,
  `Papers.arxiv_2410_05509.distributedOTADMM_tendsto_primal_of_pos`,
  `Papers.arxiv_2410_05509.distributedOTADMM_tendsto_consensus_of_pos`,
  `Papers.arxiv_2410_05509.main_distributedOTADMM_convergence`.
- **Uncapacitated convergence, stopping error, and general consensus (`Remarks III.2–III.3`)**:
  `Papers.arxiv_2410_05509.distributedOTADMM_tendsto_primal_uncap_of_pos`,
  `Papers.arxiv_2410_05509.tendsto_admmStoppingError_of_pos`,
  `Papers.arxiv_2410_05509.distributedConsensusADMM_convergence`.
- **Non-vacuity witness on a strongly connected directed 2-cycle**:
  `Papers.arxiv_2410_05509.exists_fin2_stronglyConnected_distributedOTADMM_witness`.

## Source correspondence

- `IEEE.tex` Section III-B, `Theorem \ref{Theorem}` and Step 3 (lines 601–612, 848–886):
  `distributedOTADMM_tendsto_obj`, `exists_subseq_tendsto_distributedOTADMM`,
  `distributedOTADMM_subseq_consensus_optimal`, `distributedOTADMM_tendsto_primal_of_pos`,
  `distributedOTADMM_tendsto_consensus_of_pos`, `main_distributedOTADMM_convergence`.
- `IEEE.tex` Remark III.2 (lines 888–895): `distributedOTADMM_tendsto_primal_uncap_of_pos`.
- `IEEE.tex` Remark III.3 and `\eqref{consensus}` (lines 159–162, 897–900):
  `distributedConsensusADMM_convergence`.
- `IEEE.tex` Eq. `\eqref{error}` (line 567): `tendsto_admmStoppingError_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_05509

/-! ### 1. Main Convergence Theorem (`Theorem \ref{Theorem}`) -/

section MainConvergence

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma convexOn_regDecentralizedObj_otBlockOne {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [regDecentralizedObj_def, localArcCost_def, ofOTBlockOne_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hlin : (if e.1.1 = i then c e * (a * x.ofLp (i, e) + b * y.ofLp (i, e)) else 0) =
      a * (if e.1.1 = i then c e * x.ofLp (i, e) else 0) +
        b * (if e.1.1 = i then c e * y.ofLp (i, e) else 0) := by
    split_ifs <;> ring
  have hsq : 0 ≤ a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by positivity
  have hab_id : a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
      (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 =
      a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
    calc a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
          (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2
        = (a + b) * (a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2) -
            (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by ring
  nlinarith [hγ, hlin, hsq, hab_id]

private lemma strongConvexOn_regDecentralizedObj_otBlockOne {D : Digraph V} [DecidableRel D.Adj]
    (c : GraphArc D → ℝ) {γ : ℝ} (x y : OTBlockOne D) (θ : ℝ) :
    regDecentralizedObj D c γ (ofOTBlockOne ((1 - θ) • x + θ • y)) ≤
      (1 - θ) * regDecentralizedObj D c γ (ofOTBlockOne x) +
        θ * regDecentralizedObj D c γ (ofOTBlockOne y) -
        (γ / 2) * θ * (1 - θ) * ‖x - y‖ ^ 2 := by
  have hnorm_sq : ‖x - y‖ ^ 2 =
      ∑ i : V, ∑ e : GraphArc D, (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  rw [hnorm_sq]
  simp only [regDecentralizedObj_def, localArcCost_def, ofOTBlockOne_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hlin : (if e.1.1 = i then c e * ((1 - θ) * x.ofLp (i, e) + θ * y.ofLp (i, e)) else 0) =
      (1 - θ) * (if e.1.1 = i then c e * x.ofLp (i, e) else 0) +
        θ * (if e.1.1 = i then c e * y.ofLp (i, e) else 0) := by
    split_ifs <;> ring
  have hquad : (1 - θ) * ((γ / 2) * (x.ofLp (i, e)) ^ 2) +
      θ * ((γ / 2) * (y.ofLp (i, e)) ^ 2) -
      (γ / 2) * ((1 - θ) * x.ofLp (i, e) + θ * y.ofLp (i, e)) ^ 2 =
      (γ / 2) * θ * (1 - θ) * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by ring
  linarith

private lemma feasibility_of_otCoupling_eq {D : Digraph V} [DecidableRel D.Adj]
    {ρ0 ρInf : V → ℝ} {y₁ : OTBlockOne D} {y₂ : OTBlockTwo D}
    (heq : otCouplingB₁ D y₁ + otCouplingB₂ D y₂ = otCouplingRhs D ρ0 ρInf) :
    (∀ i : V, negDiv D (ofOTBlockOne y₁ i) i = netDemand ρ0 ρInf i) ∧
      (∀ i j : V, D.Adj i j → ofOTBlockOne y₁ i = ofOTBlockOne y₁ j) := by
  refine ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩
  · have hi := congrFun (congrArg WithLp.ofLp heq) (Sum.inl i)
    simp only [PiLp.add_apply, otCouplingB₁_apply_inl, otCouplingB₂_apply_inl,
      otCouplingRhs_apply_inl, add_zero] at hi
    exact hi
  · by_cases hij_eq : i = j
    · subst hij_eq; rfl
    · let eV := Fintype.equivFin V
      have hne_fin : eV i ≠ eV j := fun h ↦ hij_eq (eV.injective h)
      rcases lt_or_gt_of_ne hne_fin with hlt | hgt
      · let p : UndirArc D := ⟨(i, j), hlt, Or.inl hadj⟩
        ext e
        have h1 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inl (p, e)))
        have h2 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inr (p, e)))
        simp only [PiLp.add_apply, otCouplingB₁_apply_inr_inl, otCouplingB₁_apply_inr_inr,
          otCouplingB₂_apply_inr_inl, otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inr,
          p] at h1 h2
        change ofOTBlockOne y₁ i e + -y₂.ofLp (p, e) = 0 at h1
        change ofOTBlockOne y₁ j e + -y₂.ofLp (p, e) = 0 at h2
        linarith
      · let p : UndirArc D := ⟨(j, i), hgt, Or.inr hadj⟩
        ext e
        have h1 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inl (p, e)))
        have h2 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr (Sum.inr (p, e)))
        simp only [PiLp.add_apply, otCouplingB₁_apply_inr_inl, otCouplingB₁_apply_inr_inr,
          otCouplingB₂_apply_inr_inl, otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inr,
          p] at h1 h2
        change ofOTBlockOne y₁ j e + -y₂.ofLp (p, e) = 0 at h1
        change ofOTBlockOne y₁ i e + -y₂.ofLp (p, e) = 0 at h2
        linarith

private lemma isRegDecentralizedOTOptimal_of_twoBlockOptimal {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ : ℝ}
    {x₁Star : OTBlockOne D} {x₂Star : OTBlockTwo D}
    (hOpt : IsTwoBlockOptimal
      {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
      Set.univ
      (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
      (fun _ : OTBlockTwo D ↦ 0)
      (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
      x₁Star x₂Star) :
    IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ (ofOTBlockOne x₁Star) := by
  obtain ⟨⟨hx₁, _, hcoup⟩, hmin⟩ := hOpt
  obtain ⟨hdiv, hadj⟩ := feasibility_of_otCoupling_eq hcoup
  refine ⟨⟨hx₁, hdiv, hadj⟩, fun π hπ ↦ ?_⟩
  let y₁ : OTBlockOne D := toOTBlockOne π
  let y₂ : OTBlockTwo D := WithLp.toLp 2 fun pe : UndirArc D × GraphArc D ↦ π pe.1.1.1 pe.2
  have hy_coup : otCouplingB₁ D y₁ + otCouplingB₂ D y₂ = otCouplingRhs D ρ0 ρInf := by
    ext r
    rcases r with i | (pe | pe)
    · simp [y₁, hπ.2.1 i]
    · simp [y₁, y₂]
    · have hadj_pe : π pe.1.1.1 = π pe.1.1.2 := by
        rcases pe.1.2.2 with h12 | h21
        · exact hπ.2.2 pe.1.1.1 pe.1.1.2 h12
        · exact (hπ.2.2 pe.1.1.2 pe.1.1.1 h21).symm
      simp [y₁, y₂, hadj_pe]
  have hle := hmin y₁ y₂ ⟨hπ.1, trivial, hy_coup⟩
  simpa [y₁] using hle

private lemma isRegDecentralizedOTOptimalUncap_of_twoBlockOptimal
    {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {γ : ℝ}
    {x₁Star : OTBlockOne D} {x₂Star : OTBlockTwo D}
    (hOpt : IsTwoBlockOptimal
      {x : OTBlockOne D | ∀ i : V, InNonnegBox (ofOTBlockOne x i)}
      Set.univ
      (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x))
      (fun _ : OTBlockTwo D ↦ 0)
      (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
      x₁Star x₂Star) :
    IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ (ofOTBlockOne x₁Star) := by
  obtain ⟨⟨hx₁, _, hcoup⟩, hmin⟩ := hOpt
  obtain ⟨hdiv, hadj⟩ := feasibility_of_otCoupling_eq hcoup
  refine ⟨⟨hx₁, hdiv, hadj⟩, fun π hπ ↦ ?_⟩
  let y₁ : OTBlockOne D := toOTBlockOne π
  let y₂ : OTBlockTwo D := WithLp.toLp 2 fun pe : UndirArc D × GraphArc D ↦ π pe.1.1.1 pe.2
  have hy_coup : otCouplingB₁ D y₁ + otCouplingB₂ D y₂ = otCouplingRhs D ρ0 ρInf := by
    ext r
    rcases r with i | (pe | pe)
    · simp [y₁, hπ.2.1 i]
    · simp [y₁, y₂]
    · have hadj_pe : π pe.1.1.1 = π pe.1.1.2 := by
        rcases pe.1.2.2 with h12 | h21
        · exact hπ.2.2 pe.1.1.1 pe.1.1.2 h12
        · exact (hπ.2.2 pe.1.1.2 pe.1.1.1 h21).symm
      simp [y₁, y₂, hadj_pe]
  have hle := hmin y₁ y₂ ⟨hπ.1, trivial, hy_coup⟩
  simpa [y₁] using hle

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι)
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f k i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_piLp {ι : Type*} [Finite ι] {x : ℕ → PiLp 2 (fun _ : ι ↦ ℝ)}
    {y : PiLp 2 (fun _ : ι ↦ ℝ)}
    (h : ∀ i : ι, Tendsto (fun l ↦ (x l).ofLp i) atTop (𝓝 (y.ofLp i))) :
    Tendsto x atTop (𝓝 y) := by
  let _ := Fintype.ofFinite ι
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun l ↦ ‖x l - y‖ ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ : ι, (0 : ℝ) := by simp
    have hsum : Tendsto (fun l ↦ ∑ i : ι, ‖(x l).ofLp i - y.ofLp i‖ ^ 2) atTop (𝓝 0) := by
      rw [h0]
      refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
      have hi : Tendsto (fun l ↦ ‖(x l).ofLp i - y.ofLp i‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (h i)
      simpa using hi.pow 2
    refine hsum.congr fun l ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp [PiLp.sub_apply]
  have h1 : Tendsto (fun l ↦ Real.sqrt (‖x l - y‖ ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  refine h1.congr fun l ↦ Real.sqrt_sq (norm_nonneg _)

private lemma ot_twoBlock_z_eq_midpoint {D : Digraph V} [DecidableRel D.Adj]
    {Ω₁ : Set (OTBlockOne D)} {g₁ : OTBlockOne D → ℝ} {ρ0 ρInf : V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {π : ℕ → V → GraphArc D → ℝ} {z : ℕ → OTBlockTwo D} {lam : ℕ → OTDualSpace D}
    (hSeq2 : IsTwoBlockADMMSeq Ω₁ Set.univ g₁ (fun _ : OTBlockTwo D ↦ 0)
      (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
      (fun k ↦ toOTBlockOne (π k)) z lam)
    (k : ℕ) (pe : UndirArc D × GraphArc D) :
    (z (k + 2)).ofLp pe = (1 / 2 : ℝ) * (π (k + 2) pe.1.1.1 pe.2 + π (k + 2) pe.1.1.2 pe.2) := by
  classical
  have hstat : ∀ m : ℕ,
      (lam m).ofLp (Sum.inr (Sum.inl pe)) + (lam m).ofLp (Sum.inr (Sum.inr pe)) =
        δ * (2 * (z (m + 1)).ofLp pe -
          (π (m + 1) pe.1.1.1 pe.2 + π (m + 1) pe.1.1.2 pe.2)) := by
    intro m
    let A : ℝ := (lam m).ofLp (Sum.inr (Sum.inl pe)) + (lam m).ofLp (Sum.inr (Sum.inr pe))
    let B : ℝ := 2 * (z (m + 1)).ofLp pe -
      (π (m + 1) pe.1.1.1 pe.2 + π (m + 1) pe.1.1.2 pe.2)
    have hquad : ∀ t : ℝ, 0 ≤ (-A + δ * B) * t + δ * t ^ 2 := by
      intro t
      let vt : OTBlockTwo D := WithLp.toLp 2 fun pe' ↦
        if pe' = pe then (z (m + 1)).ofLp pe + t else (z (m + 1)).ofLp pe'
      have hmin := (hSeq2 m).2.2.2.1 vt trivial
      simp only [twoBlockAugLagrangian_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
        PiLp.add_apply, PiLp.sub_apply, otCouplingB₁_apply_inl, otCouplingB₁_apply_inr_inl,
        otCouplingB₁_apply_inr_inr, otCouplingB₂_apply_inl, otCouplingB₂_apply_inr_inl,
        otCouplingB₂_apply_inr_inr, otCouplingRhs_apply_inl, otCouplingRhs_apply_inr,
        toOTBlockOne_apply, vt] at hmin
      have hsum1 : (∑ x : UndirArc D × GraphArc D,
          (lam m).ofLp (Sum.inr (Sum.inl x)) *
            (π (m + 1) x.1.1.1 x.2 +
              -(if x = pe then (z (m + 1)).ofLp pe + t else (z (m + 1)).ofLp x))) -
          (∑ x : UndirArc D × GraphArc D,
            (lam m).ofLp (Sum.inr (Sum.inl x)) *
              (π (m + 1) x.1.1.1 x.2 + -(z (m + 1)).ofLp x)) =
          -((lam m).ofLp (Sum.inr (Sum.inl pe)) * t) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single pe]
        · simp; ring
        · intro x _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ pe))
      have hsum2 : (∑ x : UndirArc D × GraphArc D,
          (lam m).ofLp (Sum.inr (Sum.inr x)) *
            (π (m + 1) x.1.1.2 x.2 +
              -(if x = pe then (z (m + 1)).ofLp pe + t else (z (m + 1)).ofLp x))) -
          (∑ x : UndirArc D × GraphArc D,
            (lam m).ofLp (Sum.inr (Sum.inr x)) *
              (π (m + 1) x.1.1.2 x.2 + -(z (m + 1)).ofLp x)) =
          -((lam m).ofLp (Sum.inr (Sum.inr pe)) * t) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single pe]
        · simp; ring
        · intro x _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ pe))
      have hsq1 : (∑ x : UndirArc D × GraphArc D,
          (π (m + 1) x.1.1.1 x.2 +
            -(if x = pe then (z (m + 1)).ofLp pe + t else (z (m + 1)).ofLp x)) ^ 2) -
          (∑ x : UndirArc D × GraphArc D,
            (π (m + 1) x.1.1.1 x.2 + -(z (m + 1)).ofLp x) ^ 2) =
          2 * t * ((z (m + 1)).ofLp pe - π (m + 1) pe.1.1.1 pe.2) + t ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single pe]
        · simp; ring
        · intro x _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ pe))
      have hsq2 : (∑ x : UndirArc D × GraphArc D,
          (π (m + 1) x.1.1.2 x.2 +
            -(if x = pe then (z (m + 1)).ofLp pe + t else (z (m + 1)).ofLp x)) ^ 2) -
          (∑ x : UndirArc D × GraphArc D,
            (π (m + 1) x.1.1.2 x.2 + -(z (m + 1)).ofLp x) ^ 2) =
          2 * t * ((z (m + 1)).ofLp pe - π (m + 1) pe.1.1.2 pe.2) + t ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single pe]
        · simp; ring
        · intro x _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ pe))
      have hsub := sub_nonneg.mpr hmin
      simp only [sub_zero, mul_comm _ ((lam m).ofLp _)] at hsub
      have hring : (-A + δ * B) * t + δ * t ^ 2 =
          (-((lam m).ofLp (Sum.inr (Sum.inl pe)) * t)) +
            (-((lam m).ofLp (Sum.inr (Sum.inr pe)) * t)) +
            (δ / 2) * ((2 * t * ((z (m + 1)).ofLp pe - π (m + 1) pe.1.1.1 pe.2) + t ^ 2) +
              (2 * t * ((z (m + 1)).ofLp pe - π (m + 1) pe.1.1.2 pe.2) + t ^ 2)) := by
        dsimp only [A, B]; ring
      rw [hring, ← hsum1, ← hsum2, ← hsq1, ← hsq2]
      linear_combination hsub
    have hcoeff : -A + δ * B = 0 := by
      let c := -A + δ * B
      have h1 := hquad (-c / (2 * δ))
      have hsq_le : c ^ 2 ≤ 0 := by
        have h2 : (-A + δ * B) * (-c / (2 * δ)) + δ * (-c / (2 * δ)) ^ 2 = -(c ^ 2 / (4 * δ)) := by
          dsimp only [c]; field_simp [hδ.ne']; ring
        rw [h2] at h1
        have h3 : 0 ≤ -(c ^ 2) := by
          have := mul_nonneg h1 (by positivity : 0 ≤ 4 * δ)
          have h4 : -(c ^ 2 / (4 * δ)) * (4 * δ) = -(c ^ 2) := by field_simp [hδ.ne']
          linarith
        linarith
      have hzero : c = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg c))
      exact hzero
    dsimp only [A, B] at hcoeff
    linarith
  have hlam_sum : (lam (k + 1)).ofLp (Sum.inr (Sum.inl pe)) +
      (lam (k + 1)).ofLp (Sum.inr (Sum.inr pe)) = 0 := by
    have h1 := congrFun (congrArg WithLp.ofLp (hSeq2 k).2.2.2.2) (Sum.inr (Sum.inl pe))
    have h2 := congrFun (congrArg WithLp.ofLp (hSeq2 k).2.2.2.2) (Sum.inr (Sum.inr pe))
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      otCouplingB₁_apply_inr_inl, otCouplingB₁_apply_inr_inr,
      otCouplingB₂_apply_inr_inl, otCouplingB₂_apply_inr_inr,
      otCouplingRhs_apply_inr, toOTBlockOne_apply] at h1 h2
    have h0 := hstat k
    linarith
  have h1 := hstat (k + 1)
  rw [hlam_sum] at h1
  have hzero : 2 * (z (k + 2)).ofLp pe -
      (π (k + 2) pe.1.1.1 pe.2 + π (k + 2) pe.1.1.2 pe.2) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left hδ.ne'
  linarith

/-- **Theorem 1(i)** (`Theorem \ref{Theorem}` item (i), `IEEE.tex` lines 605–606):
For $\gamma \ge 0$, $\delta > 0$, finite capacity $\boldsymbol{\pi}^c$, and feasibility
(`Assumption 1`), the distributed ADMM objective sequence
$\sum_{i \in V} \left(f_i(\boldsymbol{\pi}_k^i) + \frac{\gamma}{2}\|\boldsymbol{\pi}_k^i\|^2\right)$
converges to $\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$. -/
theorem distributedOTADMM_tendsto_obj {D : Digraph V} [DecidableRel D.Adj] [Std.Irrefl D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    Tendsto (fun k ↦ regDecentralizedObj D c γ (π k)) atTop
      (𝓝 (regWasserstein1 D c ρ0 ρInf πCap γ)) := by
  obtain ⟨πStar, hOptStar, hW1⟩ := exists_isRegDecentralizedOTOptimal c γ hFeas
  obtain ⟨x₁Star, x₂Star, lamStar, hSP⟩ := exists_ot_saddlePoint c hγ hFeas
  obtain ⟨z, lam, _, _, hSeq2⟩ := toTwoBlockADMMSeq_of_isDistributedOTADMMSeq hδ hSeq
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inCapBox πCap (hx i) (hy i) ha hb hab
  have hg₁_le : ConvexOn ℝ Ω₁ (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x)) :=
    ⟨hΩ₁_conv, fun x _ y _ a b ha hb hab ↦
      (convexOn_regDecentralizedObj_otBlockOne c hγ).2 trivial trivial ha hb hab⟩
  have hobj := tendsto_twoBlockADMM_obj hg₁_le
    (convexOn_const (0 : ℝ) convex_univ) hδ hSP hSeq2
  have hOptSP : IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ (ofOTBlockOne x₁Star) :=
    isRegDecentralizedOTOptimal_of_twoBlockOptimal hSP.isTwoBlockOptimal
  have hval_eq : regDecentralizedObj D c γ (ofOTBlockOne x₁Star) =
      regWasserstein1 D c ρ0 ρInf πCap γ := by
    rw [← hW1]
    exact le_antisymm (hOptSP.2 πStar hOptStar.1) (hOptStar.2 (ofOTBlockOne x₁Star) hOptSP.1)
  simpa [ofOTBlockOne_toOTBlockOne, hval_eq] using hobj

/-- Existence of a convergent primal subsequence $(\boldsymbol{\pi}_{\varphi(l)})_{l \ge 0}$
under finite capacity constraints (`Theorem \ref{Theorem}` item (ii) existence). -/
theorem exists_subseq_tendsto_distributedOTADMM {D : Digraph V} [DecidableRel D.Adj]
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ δ : ℝ}
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    ∃ (πBar : V → GraphArc D → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun l ↦ π (φ l)) atTop (𝓝 πBar) := by
  let K : Set (V → GraphArc D → ℝ) :=
    Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun e : GraphArc D ↦ Icc 0 (πCap e)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k : ℕ, π (k + 1) ∈ K := fun k i _ e _ ↦ ⟨((hSeq.2.2.2 k).1 i e).1,
    ((hSeq.2.2.2 k).1 i e).2⟩
  obtain ⟨πBar, _, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq hmem
  refine ⟨πBar, fun l ↦ ψ l + 1, fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1, hψ_lim⟩

/-- **Theorem 1(ii)** (`Theorem \ref{Theorem}` item (ii), `IEEE.tex` lines 608–609, 856–880):
When $\gamma = 0$ and the digraph $G$ is strongly connected, every limit point
$(\boldsymbol{\pi}_\ast^i)_{i \in V}$ of the sequence $(\boldsymbol{\pi}_k^i)_{k \ge 0}$ is a
minimizer of `\eqref{R.D.OT}` at $\gamma = 0$, and all nodes reach consensus:
$\boldsymbol{\pi}_\ast^i = \boldsymbol{\pi}_\ast$ for all $i \in V$, where
$\boldsymbol{\pi}_\ast$ is an optimal solution to the graph $1$-Wasserstein minimum-cost flow
problem `\eqref{min-cost-flow}`. -/
theorem distributedOTADMM_subseq_consensus_optimal {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩)
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap 0 δ π α s)
    {πBar : V → GraphArc D → ℝ} {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hlim : Tendsto (fun l ↦ π (u l)) atTop (𝓝 πBar)) :
    ∃ πStar : GraphArc D → ℝ,
      (∀ i : V, πBar i = πStar) ∧
        IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap 0 πBar ∧
        IsMinCostFlowOptimal D c ρ0 ρInf πCap πStar := by
  classical
  obtain ⟨x₁Star, x₂Star, lamStar, hSP⟩ := exists_ot_saddlePoint c le_rfl hFeas
  obtain ⟨z, lam, _, hs_rel, hSeq2⟩ := toTwoBlockADMMSeq_of_isDistributedOTADMMSeq hδ hSeq
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inCapBox πCap (hx i) (hy i) ha hb hab
  have hg₁_le : ConvexOn ℝ Ω₁ (fun x : OTBlockOne D ↦ regDecentralizedObj D c 0 (ofOTBlockOne x)) :=
    ⟨hΩ₁_conv, fun x _ y _ a b ha hb hab ↦
      (convexOn_regDecentralizedObj_otBlockOne c le_rfl).2 trivial trivial ha hb hab⟩
  obtain ⟨lamOpt, _, hlam_lim⟩ := exists_tendsto_twoBlockADMM_dual
    hg₁_le (convexOn_const (0 : ℝ) convex_univ) hδ hSP hSeq2
  have hs_lim : ∀ (i : V) (e : GraphArc D),
      Tendsto (fun k ↦ s k i e) atTop
        (𝓝 (δ⁻¹ * ((∑ p : UndirArc D, if p.1.1 = i then lamOpt.ofLp (Sum.inr (Sum.inl (p, e)))
            else 0) +
          (∑ p : UndirArc D, if p.1.2 = i then lamOpt.ofLp (Sum.inr (Sum.inr (p, e)))
            else 0)))) := by
    intro i e
    have hcomp : ∀ (r : V ⊕ ((UndirArc D × GraphArc D) ⊕ (UndirArc D × GraphArc D))),
        Tendsto (fun k ↦ (lam k).ofLp r) atTop (𝓝 (lamOpt.ofLp r)) := fun r ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) r).tendsto lamOpt).comp hlam_lim
    have hsum1 : Tendsto (fun k ↦
        ∑ p : UndirArc D, if p.1.1 = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0)
        atTop (𝓝 (∑ p : UndirArc D,
          if p.1.1 = i then lamOpt.ofLp (Sum.inr (Sum.inl (p, e))) else 0)) :=
      tendsto_sum_finset Finset.univ fun p _ ↦ by
        split_ifs
        · exact hcomp _
        · exact tendsto_const_nhds
    have hsum2 : Tendsto (fun k ↦
        ∑ p : UndirArc D, if p.1.2 = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)
        atTop (𝓝 (∑ p : UndirArc D,
          if p.1.2 = i then lamOpt.ofLp (Sum.inr (Sum.inr (p, e))) else 0)) :=
      tendsto_sum_finset Finset.univ fun p _ ↦ by
        split_ifs
        · exact hcomp _
        · exact tendsto_const_nhds
    have hmul : Tendsto (fun k ↦ δ⁻¹ * (δ * s k i e)) atTop
        (𝓝 (δ⁻¹ * ((∑ p : UndirArc D, if p.1.1 = i then lamOpt.ofLp (Sum.inr (Sum.inl (p, e)))
            else 0) +
          (∑ p : UndirArc D, if p.1.2 = i then lamOpt.ofLp (Sum.inr (Sum.inr (p, e)))
            else 0)))) :=
      ((hsum1.add hsum2).congr fun k ↦ (hs_rel k i e).symm).const_mul δ⁻¹
    refine hmul.congr fun k ↦ ?_
    field_simp [hδ.ne']
  have hlap_zero : ∀ e : GraphArc D,
      D.toSimpleGraphInclusive.lapMatrix ℝ *ᵥ (fun i : V ↦ πBar i e) = 0 := by
    intro e
    ext i
    simp only [Pi.zero_apply]
    rw [lapMatrix_toSimpleGraphInclusive_mulVec_apply]
    let w : ℕ → ℕ := fun l ↦ u l - 1
    have hw : Tendsto w atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hu (b + 1)
        exact ⟨N, fun l hl ↦ Nat.le_sub_of_add_le (hN l hl)⟩
    have h1 : ∀ᶠ l in atTop, 1 ≤ u l := hu.eventually_ge_atTop 1
    have hpi_w : Tendsto (fun l ↦ π (w l + 1)) atTop (𝓝 πBar) :=
      hlim.congr' (h1.mono fun l hl ↦ by simp [w, Nat.sub_add_cancel hl])
    have hs_diff : Tendsto (fun l ↦ s (w l + 1) i e - s (w l) i e) atTop (𝓝 0) := by
      simpa [sub_self] using
        (((tendsto_add_atTop_iff_nat 1).mpr (hs_lim i e)).comp hw).sub ((hs_lim i e).comp hw)
    have hnb_lim : Tendsto (fun l ↦
        (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (w l + 1) i e - π (w l + 1) j e)) atTop
        (𝓝 ((1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (πBar i e - πBar j e))) := by
      refine (tendsto_sum_finset (undirNeighbors D i) fun j _ ↦ ?_).const_mul (1 / 2 : ℝ)
      have hi_l : Tendsto (fun l ↦ π (w l + 1) i e) atTop (𝓝 (πBar i e)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpi_w i) e
      have hj_l : Tendsto (fun l ↦ π (w l + 1) j e) atTop (𝓝 (πBar j e)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hpi_w j) e
      exact hi_l.sub hj_l
    have hnb_eq : ∀ l : ℕ, s (w l + 1) i e - s (w l) i e =
        (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (π (w l + 1) i e - π (w l + 1) j e) := fun l ↦ by
      linarith [(hSeq.2.2.2 (w l)).2.2.2 i e]
    have hhalf_zero : (1 / 2 : ℝ) * ∑ j ∈ undirNeighbors D i, (πBar i e - πBar j e) = 0 :=
      tendsto_nhds_unique (hnb_lim.congr fun l ↦ (hnb_eq l).symm) hs_diff
    linear_combination (2 : ℝ) * hhalf_zero
  have hcons : ∀ (i j : V) (e : GraphArc D), πBar i e = πBar j e := fun i j e ↦
    (lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff D hSC (fun v : V ↦ πBar v e)).mp
      (hlap_zero e) i j
  have hbar_opt : IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap 0 πBar := by
    let x₁Bar : OTBlockOne D := toOTBlockOne πBar
    let x₂Bar : OTBlockTwo D := WithLp.toLp 2 fun pe : UndirArc D × GraphArc D ↦
      (1 / 2 : ℝ) * (πBar pe.1.1.1 pe.2 + πBar pe.1.1.2 pe.2)
    have hx₁_lim : Tendsto (fun l ↦ toOTBlockOne (π (u l))) atTop (𝓝 x₁Bar) :=
      tendsto_piLp fun ie ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim ie.1) ie.2
    have hx₂_lim : Tendsto (fun l ↦ z (u l)) atTop (𝓝 x₂Bar) := by
      refine tendsto_piLp fun pe ↦ ?_
      have h1_l : Tendsto (fun l ↦ π (u l) pe.1.1.1 pe.2) atTop (𝓝 (πBar pe.1.1.1 pe.2)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim pe.1.1.1) pe.2
      have h2_l : Tendsto (fun l ↦ π (u l) pe.1.1.2 pe.2) atTop (𝓝 (πBar pe.1.1.2 pe.2)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim pe.1.1.2) pe.2
      have hmid_lim : Tendsto
          (fun l ↦ (1 / 2 : ℝ) * (π (u l) pe.1.1.1 pe.2 + π (u l) pe.1.1.2 pe.2))
          atTop (𝓝 (x₂Bar.ofLp pe)) :=
        (h1_l.add h2_l).const_mul (1 / 2 : ℝ)
      have hev_z : ∀ᶠ l in atTop,
          (1 / 2 : ℝ) * (π (u l) pe.1.1.1 pe.2 + π (u l) pe.1.1.2 pe.2) = (z (u l)).ofLp pe := by
        refine (hu.eventually_ge_atTop 2).mono fun l hl ↦ ?_
        have hsub : (u l - 2) + 2 = u l := Nat.sub_add_cancel hl
        simpa [hsub] using (ot_twoBlock_z_eq_midpoint hδ hSeq2 (u l - 2) pe).symm
      exact hmid_lim.congr' hev_z
    have hΩ₁_closed : IsClosed Ω₁ := by
      have heq : Ω₁ =
          {x : OTBlockOne D | ∀ p : (V × GraphArc D) × Bool,
            if p.2 then 0 ≤ x.ofLp p.1 else x.ofLp p.1 ≤ πCap p.1.2} := by
        ext x
        simp only [Ω₁, Set.mem_ofPred_eq, inCapBox_iff, ofOTBlockOne_apply, Prod.forall,
          Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun h i e ↦ ⟨(h i e).2, (h i e).1⟩, fun h i e ↦ ⟨(h i e).2, (h i e).1⟩⟩
      rw [heq, Set.ofPred_forall]
      refine isClosed_iInter fun p ↦ ?_
      cases p.2
      · exact isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.1) continuous_const
      · exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) p.1)
    have hcont₁ : Continuous (fun x : OTBlockOne D ↦ regDecentralizedObj D c 0 (ofOTBlockOne x)) :=
      (continuous_regDecentralizedObj D c 0).comp (continuous_pi fun i ↦ continuous_pi fun e ↦
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, e))
    have h2opt := isTwoBlockOptimal_of_tendsto_subseq
      hg₁_le (convexOn_const (0 : ℝ) convex_univ)
      hΩ₁_closed isClosed_univ (hcont₁.continuousOn : ContinuousOn _ Ω₁).lowerSemicontinuousOn
      continuousOn_const.lowerSemicontinuousOn
      hδ hSP hSeq2 hu (hx₁_lim.prodMk_nhds hx₂_lim)
    simpa [x₁Bar] using isRegDecentralizedOTOptimal_of_twoBlockOptimal h2opt
  obtain ⟨πStar, hπStar_feas, hbar_const⟩ :=
    (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mp hbar_opt.1
  refine ⟨πStar, hbar_const, hbar_opt, hπStar_feas, fun π' hπ' ↦ ?_⟩
  have hle := hbar_opt.2 (fun _ : V ↦ π')
    ((mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mpr ⟨π', hπ', fun _ ↦ rfl⟩)
  simp only [regDecentralizedObj_def, zero_div, zero_mul, add_zero, hbar_const,
    sum_localArcCost_eq_totalTransportCost] at hle
  exact hle

/-- **Theorem 1(iii)** (`Theorem \ref{Theorem}` item (iii), `IEEE.tex` lines 610–611, 881–885):
When $\gamma > 0$, the solution set reduces to a unique minimizer $\boldsymbol{\pi}^\ast$, and
the distributed ADMM primal sequence $(\boldsymbol{\pi}_k^i)_{k \ge 0}$ converges to
$\boldsymbol{\pi}^{\ast, i}$ as $k \to \infty$. -/
theorem distributedOTADMM_tendsto_primal_of_pos {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    ∃ πOpt : V → GraphArc D → ℝ,
      IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ πOpt ∧
        Tendsto π atTop (𝓝 πOpt) ∧
        (∀ π' : V → GraphArc D → ℝ,
          IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ π' → π' = πOpt) := by
  obtain ⟨x₁Star, x₂Star, lamStar, hSP⟩ := exists_ot_saddlePoint c hγ.le hFeas
  obtain ⟨z, lam, _, _, hSeq2⟩ := toTwoBlockADMMSeq_of_isDistributedOTADMMSeq hδ hSeq
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inCapBox πCap (hx i) (hy i) ha hb hab
  have hx₁_lim : Tendsto (fun k ↦ toOTBlockOne (π k)) atTop (𝓝 x₁Star) :=
    tendsto_twoBlockADMM_x₁_of_strongConvex hΩ₁_conv (convexOn_const (0 : ℝ) convex_univ)
      hδ hγ (fun x _ y _ θ _ _ ↦ strongConvexOn_regDecentralizedObj_otBlockOne c x y θ) hSP hSeq2
  have hOpt : IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ (ofOTBlockOne x₁Star) :=
    isRegDecentralizedOTOptimal_of_twoBlockOptimal hSP.isTwoBlockOptimal
  refine ⟨ofOTBlockOne x₁Star, hOpt, ?_, fun π' hπ' ↦
    subsingleton_isRegDecentralizedOTOptimal hγ hπ' hOpt⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro e
  exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, e)).tendsto x₁Star).comp hx₁_lim

/-- Consensus specialization of Theorem 1(iii) on a strongly connected digraph ($G$ strongly
connected, $\gamma > 0$): there exists a unique global regularized flow $\boldsymbol{\pi}^\ast$
such that $\boldsymbol{\pi}_k^i \to \boldsymbol{\pi}^\ast$ for every node $i \in V$. -/
theorem distributedOTADMM_tendsto_consensus_of_pos {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩)
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    ∃ πStar : GraphArc D → ℝ,
      Tendsto π atTop (𝓝 (fun _ : V ↦ πStar)) ∧
        IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ (fun _ : V ↦ πStar) := by
  obtain ⟨πOpt, hOpt, hlim, _⟩ := distributedOTADMM_tendsto_primal_of_pos hγ hδ hFeas hSeq
  obtain ⟨πStar, _, hconst⟩ :=
    (mem_decentralizedOTFeasible_iff_of_isStronglyConnected hSC).mp hOpt.1
  have heq : πOpt = fun _ : V ↦ πStar := funext hconst
  rw [heq] at hlim hOpt
  exact ⟨πStar, hlim, hOpt⟩

/-- **Theorem 1** (`Theorem \ref{Theorem}`, `IEEE.tex` lines 601–612):
Complete bundled statement of the main convergence theorem of Mokhtari–Moulay–Coirault–Le Ny
for the distributed ADMM scheme `\eqref{iterate1}`–`\eqref{iterate3}` on a strongly connected
loopless digraph under `Assumption 1`:
- **(i)** For all $\gamma \ge 0$, the objective sequence converges to
  $\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$.
- **(ii)** When $\gamma = 0$, the sequence admits convergent subsequences and every limit point
  is an optimal consensus solution $\boldsymbol{\pi}_\ast^i = \boldsymbol{\pi}_\ast$ solving
  `\eqref{R.D.OT}` (and `\eqref{min-cost-flow}`).
- **(iii)** When $\gamma > 0$, the minimizer is unique and $\boldsymbol{\pi}_k^i$ converges to
  the unique global consensus solution $\boldsymbol{\pi}^\ast$ for all $i \in V$. -/
theorem main_distributedOTADMM_convergence {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] (hSC : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩)
    {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    Tendsto (fun k ↦ regDecentralizedObj D c γ (π k)) atTop
        (𝓝 (regWasserstein1 D c ρ0 ρInf πCap γ)) ∧
      (γ = 0 →
        (∃ (πBar : V → GraphArc D → ℝ) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun l ↦ π (φ l)) atTop (𝓝 πBar)) ∧
        (∀ (πBar : V → GraphArc D → ℝ) (u : ℕ → ℕ),
          Tendsto u atTop atTop → Tendsto (fun l ↦ π (u l)) atTop (𝓝 πBar) →
          ∃ πStar : GraphArc D → ℝ,
            (∀ i : V, πBar i = πStar) ∧
            IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap 0 πBar ∧
            IsMinCostFlowOptimal D c ρ0 ρInf πCap πStar)) ∧
      (0 < γ →
        ∃ πStar : GraphArc D → ℝ,
          Tendsto π atTop (𝓝 (fun _ : V ↦ πStar)) ∧
          IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ (fun _ : V ↦ πStar) ∧
          (∀ π' : V → GraphArc D → ℝ,
            IsRegDecentralizedOTOptimal D c ρ0 ρInf πCap γ π' → π' = fun _ : V ↦ πStar)) := by
  refine ⟨distributedOTADMM_tendsto_obj hγ hδ hFeas hSeq, ?_, ?_⟩
  · rintro rfl
    exact ⟨exists_subseq_tendsto_distributedOTADMM hSeq, fun πBar u hu hlim ↦
      distributedOTADMM_subseq_consensus_optimal hSC hδ hFeas hSeq hu hlim⟩
  · intro hγ_pos
    obtain ⟨πStar, hlim, hOpt⟩ :=
      distributedOTADMM_tendsto_consensus_of_pos hSC hγ_pos hδ hFeas hSeq
    exact ⟨πStar, hlim, hOpt, fun π' hπ' ↦
      subsingleton_isRegDecentralizedOTOptimal hγ_pos hπ' hOpt⟩

end MainConvergence

/-! ### 2. Uncapacitated Convergence, Stopping Error, and Consensus Extension -/

section RemarksAndStoppingError

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Remark III.2** (`IEEE.tex` lines 888–895):
When $\gamma > 0$ and $c \ge 0$, the capacity vector $\boldsymbol{\pi}^c$ may be $+\infty$
(uncapacitated nonnegativity box $\boldsymbol{\pi}^i \ge \boldsymbol{0}$), and the uncapacitated
distributed ADMM iterates converge to the unique optimal solution. -/
theorem distributedOTADMM_tendsto_primal_uncap_of_pos {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ}
    {γ δ : ℝ} (hc : ∀ e : GraphArc D, 0 ≤ c e) (hγ : 0 < γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasibleUncap D ρ0 ρInf).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeqUncap D c ρ0 ρInf γ δ π α s) :
    ∃ πOpt : V → GraphArc D → ℝ,
      IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ πOpt ∧
        Tendsto π atTop (𝓝 πOpt) ∧
        (∀ π' : V → GraphArc D → ℝ,
          IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ π' → π' = πOpt) := by
  obtain ⟨x₁Star, x₂Star, lamStar, hSP⟩ := exists_ot_saddlePoint_uncap hc hγ hFeas
  obtain ⟨z, lam, _, _, hSeq2⟩ := toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap hδ hSeq
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InNonnegBox (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inNonnegBox (hx i) (hy i) ha hb hab
  have hx₁_lim : Tendsto (fun k ↦ toOTBlockOne (π k)) atTop (𝓝 x₁Star) :=
    tendsto_twoBlockADMM_x₁_of_strongConvex hΩ₁_conv (convexOn_const (0 : ℝ) convex_univ)
      hδ hγ (fun x _ y _ θ _ _ ↦ strongConvexOn_regDecentralizedObj_otBlockOne c x y θ) hSP hSeq2
  have hOpt : IsRegDecentralizedOTOptimalUncap D c ρ0 ρInf γ (ofOTBlockOne x₁Star) :=
    isRegDecentralizedOTOptimalUncap_of_twoBlockOptimal hSP.isTwoBlockOptimal
  refine ⟨ofOTBlockOne x₁Star, hOpt, ?_, fun π' hπ' ↦
    subsingleton_isRegDecentralizedOTOptimalUncap hγ hπ' hOpt⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro e
  exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, e)).tendsto x₁Star).comp hx₁_lim

/-- Asymptotic vanishing of the centralized stopping residual $\mathsf{Error}_k \to 0$
(Eq. `\eqref{error}`, `IEEE.tex` line 567) when $\gamma > 0$. -/
theorem tendsto_admmStoppingError_of_pos {D : Digraph V} [DecidableRel D.Adj]
    [Std.Irrefl D.Adj] {c : GraphArc D → ℝ} {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ}
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty)
    {π : ℕ → V → GraphArc D → ℝ} {α : ℕ → V → ℝ} {s : ℕ → V → GraphArc D → ℝ}
    (hSeq : IsDistributedOTADMMSeq D c ρ0 ρInf πCap γ δ π α s) :
    Tendsto (admmStoppingError D π s α) atTop (𝓝 0) := by
  classical
  obtain ⟨x₁Star, x₂Star, lamStar, hSP⟩ := exists_ot_saddlePoint c hγ.le hFeas
  obtain ⟨z, lam, hα_rel, hs_rel, hSeq2⟩ := toTwoBlockADMMSeq_of_isDistributedOTADMMSeq hδ hSeq
  obtain ⟨πOpt, _, hπ_lim, _⟩ := distributedOTADMM_tendsto_primal_of_pos hγ hδ hFeas hSeq
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inCapBox πCap (hx i) (hy i) ha hb hab
  have hg₁_le : ConvexOn ℝ Ω₁ (fun x : OTBlockOne D ↦ regDecentralizedObj D c γ (ofOTBlockOne x)) :=
    ⟨hΩ₁_conv, fun x _ y _ a b ha hb hab ↦
      (convexOn_regDecentralizedObj_otBlockOne c hγ.le).2 trivial trivial ha hb hab⟩
  obtain ⟨lamOpt, _, hlam_lim⟩ := exists_tendsto_twoBlockADMM_dual
    hg₁_le (convexOn_const (0 : ℝ) convex_univ) hδ hSP hSeq2
  have hcomp_lam : ∀ r : V ⊕ ((UndirArc D × GraphArc D) ⊕ (UndirArc D × GraphArc D)),
      Tendsto (fun k ↦ (lam k).ofLp r) atTop (𝓝 (lamOpt.ofLp r)) := fun r ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) r).tendsto lamOpt).comp hlam_lim
  have hα_lim : ∀ i : V, Tendsto (fun k ↦ α k i) atTop (𝓝 (δ⁻¹ * lamOpt.ofLp (Sum.inl i))) := by
    intro i
    have h1 := (hcomp_lam (Sum.inl i)).const_mul δ⁻¹
    refine h1.congr fun k ↦ ?_
    rw [hα_rel k i]
    field_simp [hδ.ne']
  have hs_lim : ∀ (i : V) (e : GraphArc D),
      Tendsto (fun k ↦ s k i e) atTop
        (𝓝 (δ⁻¹ * ((∑ p : UndirArc D, if p.1.1 = i then lamOpt.ofLp (Sum.inr (Sum.inl (p, e)))
            else 0) +
          (∑ p : UndirArc D, if p.1.2 = i then lamOpt.ofLp (Sum.inr (Sum.inr (p, e)))
            else 0)))) := by
    intro i e
    have hsum1 : Tendsto (fun k ↦
        ∑ p : UndirArc D, if p.1.1 = i then (lam k).ofLp (Sum.inr (Sum.inl (p, e))) else 0)
        atTop (𝓝 (∑ p : UndirArc D,
          if p.1.1 = i then lamOpt.ofLp (Sum.inr (Sum.inl (p, e))) else 0)) :=
      tendsto_sum_finset Finset.univ fun p _ ↦ by
        split_ifs
        · exact hcomp_lam _
        · exact tendsto_const_nhds
    have hsum2 : Tendsto (fun k ↦
        ∑ p : UndirArc D, if p.1.2 = i then (lam k).ofLp (Sum.inr (Sum.inr (p, e))) else 0)
        atTop (𝓝 (∑ p : UndirArc D,
          if p.1.2 = i then lamOpt.ofLp (Sum.inr (Sum.inr (p, e))) else 0)) :=
      tendsto_sum_finset Finset.univ fun p _ ↦ by
        split_ifs
        · exact hcomp_lam _
        · exact tendsto_const_nhds
    have hmul := ((hsum1.add hsum2).congr fun k ↦ (hs_rel k i e).symm).const_mul δ⁻¹
    refine hmul.congr fun k ↦ ?_
    field_simp [hδ.ne']
  have hzero_sum : (∑ _ : V, ((0 : ℝ) + 0 + 0)) = 0 := by simp
  rw [← hzero_sum]
  refine tendsto_sum_finset Finset.univ fun i _ ↦ Tendsto.add (Tendsto.add ?_ ?_) ?_
  · have hsum_s : Tendsto (fun k ↦ ∑ e : GraphArc D, (s (k + 1) i e - s k i e) ^ 2)
        atTop (𝓝 (∑ _ : GraphArc D, (0 : ℝ))) :=
      tendsto_sum_finset Finset.univ fun e _ ↦ by
        have hd : Tendsto (fun k ↦ s (k + 1) i e - s k i e) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr (hs_lim i e)).sub (hs_lim i e)
        simpa using hd.pow 2
    simp only [Finset.sum_const_zero] at hsum_s
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum_s
  · have hsum_pi : Tendsto (fun k ↦ ∑ e : GraphArc D, (π (k + 1) i e - π k i e) ^ 2)
        atTop (𝓝 (∑ _ : GraphArc D, (0 : ℝ))) :=
      tendsto_sum_finset Finset.univ fun e _ ↦ by
        have hpi_ie : Tendsto (fun k ↦ π k i e) atTop (𝓝 (πOpt i e)) :=
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hπ_lim i) e
        have hd : Tendsto (fun k ↦ π (k + 1) i e - π k i e) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr hpi_ie).sub hpi_ie
        simpa using hd.pow 2
    simp only [Finset.sum_const_zero] at hsum_pi
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsum_pi
  · have hd_α : Tendsto (fun k ↦ α (k + 1) i - α k i) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_add_atTop_iff_nat 1).mpr (hα_lim i)).sub (hα_lim i)
    simpa using hd_α.abs

/-- **Remark III.3** (`IEEE.tex` lines 897–900, `\eqref{consensus}` lines 159–162):
Extension of the distributed ADMM convergence result to general convex local objective functions
$f_i : \mathbb{R}^{|\mathcal{A}|} \to \mathbb{R}$ ($i \in V$) in the consensus problem
$\min_{\boldsymbol{0} \le \boldsymbol{\pi}^i \le \boldsymbol{\pi}^c,\;
\mathrm{div}(\boldsymbol{\pi}^i)_i = \rho_i,\; \boldsymbol{\pi}^i = \boldsymbol{\pi}^j}
\sum_{i \in V} \left(f_i(\boldsymbol{\pi}^i) + \frac{\gamma}{2}\|\boldsymbol{\pi}^i\|^2\right)$
via two-block ADMM on `(OTBlockOne D, OTBlockTwo D, OTDualSpace D)`. -/
theorem distributedConsensusADMM_convergence {D : Digraph V} [DecidableRel D.Adj]
    (f : V → (GraphArc D → ℝ) → ℝ) (hf : ∀ i : V, ConvexOn ℝ Set.univ (f i))
    {ρ0 ρInf : V → ℝ} {πCap : GraphArc D → ℝ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    {x₁Star : OTBlockOne D} {x₂Star : OTBlockTwo D} {lamStar : OTDualSpace D}
    {x₁ : ℕ → OTBlockOne D} {x₂ : ℕ → OTBlockTwo D} {lam : ℕ → OTDualSpace D}
    (hSP : IsTwoBlockSaddlePoint
      {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
      Set.univ
      (fun x : OTBlockOne D ↦ ∑ i : V, (f i (ofOTBlockOne x i) + (γ / 2) * ∑ e : GraphArc D,
        (ofOTBlockOne x i e) ^ 2))
      (fun _ : OTBlockTwo D ↦ 0)
      (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf)
      x₁Star x₂Star lamStar)
    (hSeq : IsTwoBlockADMMSeq
      {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
      Set.univ
      (fun x : OTBlockOne D ↦ ∑ i : V, (f i (ofOTBlockOne x i) + (γ / 2) * ∑ e : GraphArc D,
        (ofOTBlockOne x i e) ^ 2))
      (fun _ : OTBlockTwo D ↦ 0)
      (otCouplingB₁ D) (otCouplingB₂ D) (otCouplingRhs D ρ0 ρInf) δ
      x₁ x₂ lam) :
    Tendsto (fun k ↦ ∑ i : V, (f i (ofOTBlockOne (x₁ k) i) +
        (γ / 2) * ∑ e : GraphArc D, (ofOTBlockOne (x₁ k) i e) ^ 2)) atTop
      (𝓝 (∑ i : V, (f i (ofOTBlockOne x₁Star i) +
        (γ / 2) * ∑ e : GraphArc D, (ofOTBlockOne x₁Star i e) ^ 2))) ∧
      (0 < γ → Tendsto x₁ atTop (𝓝 x₁Star)) := by
  let Ω₁ : Set (OTBlockOne D) := {x : OTBlockOne D | ∀ i : V, InCapBox πCap (ofOTBlockOne x i)}
  have hΩ₁_conv : Convex ℝ Ω₁ := fun x hx y hy a b ha hb hab i ↦
    convex_inCapBox πCap (hx i) (hy i) ha hb hab
  have hg₁ : ConvexOn ℝ Ω₁
      (fun x : OTBlockOne D ↦ ∑ i : V, (f i (ofOTBlockOne x i) + (γ / 2) * ∑ e : GraphArc D,
        (ofOTBlockOne x i e) ^ 2)) := by
    refine ⟨hΩ₁_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have harg : ofOTBlockOne (a • x + b • y) i = a • ofOTBlockOne x i + b • ofOTBlockOne y i := by
      ext e
      simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.smul_apply]
    have hfi : f i (ofOTBlockOne (a • x + b • y) i) ≤
        a * f i (ofOTBlockOne x i) + b * f i (ofOTBlockOne y i) := by
      rw [harg]
      simpa only [smul_eq_mul] using
        (hf i).2 (mem_univ (ofOTBlockOne x i)) (mem_univ (ofOTBlockOne y i)) ha hb hab
    have hquad_le : ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne (a • x + b • y) i e) ^ 2 ≤
        a * ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne x i e) ^ 2 +
          b * ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne y i e) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : 0 ≤ a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by positivity
      have hid : a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
          (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 =
          a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
        calc a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2 -
              (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2
            = (a + b) * (a * (x.ofLp (i, e)) ^ 2 + b * (y.ofLp (i, e)) ^ 2) -
                (a * x.ofLp (i, e) + b * y.ofLp (i, e)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by ring
      nlinarith [hγ, hsq, hid]
    linarith
  refine ⟨?_, fun hγ_pos ↦ ?_⟩
  · simpa using tendsto_twoBlockADMM_obj hg₁ (convexOn_const (0 : ℝ) convex_univ) hδ hSP hSeq
  · refine tendsto_twoBlockADMM_x₁_of_strongConvex hΩ₁_conv
      (convexOn_const (0 : ℝ) convex_univ) hδ hγ_pos (fun x _ y _ θ hθ0 hθ1 ↦ ?_) hSP hSeq
    have hnorm_sq : ‖x - y‖ ^ 2 =
        ∑ i : V, ∑ e : GraphArc D, (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    rw [hnorm_sq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have harg : ofOTBlockOne ((1 - θ) • x + θ • y) i =
        (1 - θ) • ofOTBlockOne x i + θ • ofOTBlockOne y i := by
      ext e
      simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.add_apply, Pi.smul_apply]
    have hfi : f i (ofOTBlockOne ((1 - θ) • x + θ • y) i) ≤
        (1 - θ) * f i (ofOTBlockOne x i) + θ * f i (ofOTBlockOne y i) := by
      rw [harg]
      simpa only [smul_eq_mul] using
        (hf i).2 (mem_univ (ofOTBlockOne x i)) (mem_univ (ofOTBlockOne y i))
          (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    have hquad_eq : (1 - θ) * ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne x i e) ^ 2 +
        θ * ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne y i e) ^ 2 -
        ∑ e : GraphArc D, (γ / 2) * (ofOTBlockOne ((1 - θ) • x + θ • y) i e) ^ 2 =
        ∑ e : GraphArc D, (γ / 2) * θ * (1 - θ) * (x.ofLp (i, e) - y.ofLp (i, e)) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [ofOTBlockOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith

end RemarksAndStoppingError

/-! ### 3. Concrete Non-Degenerate Strongly Connected Witness -/

section ConcreteWitness

/-- Non-vacuity witness on a genuine non-degenerate strongly connected directed graph:
on the $2$-node directed cycle $V = \mathrm{Fin}\, 2$ ($0 \to 1$ and $1 \to 0$) with unit arc
cost $\boldsymbol{c} = \boldsymbol{1}$, source distribution $\boldsymbol{\rho}^0 = (1, 0)$,
target distribution $\boldsymbol{\rho}^\infty = (0, 1)$, capacity
$\boldsymbol{\pi}^c = \boldsymbol{1}$, $\gamma = 1$, and $\delta = 1$:
1. The digraph is loopless and strongly connected (`Quiver.IsStronglyConnected`).
2. `Assumption 1` (`minCostFlowFeasible`) holds with the unit flow along $0 \to 1$.
3. There exists a distributed ADMM iterate sequence
   $(\boldsymbol{\pi}_k, \alpha_k, \boldsymbol{s}_k)$ whose objective converges to
   $\mathcal{W}_1^1(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$
   and whose iterates converge to the unique consensus optimal flow $\boldsymbol{\pi}^\ast$
   sending unit mass on arc $0 \to 1$ and zero mass on arc $1 \to 0$. -/
theorem exists_fin2_stronglyConnected_distributedOTADMM_witness :
    let D : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
    let c : GraphArc D → ℝ := fun _ ↦ 1
    let ρ0 : Fin 2 → ℝ := ![1, 0]
    let ρInf : Fin 2 → ℝ := ![0, 1]
    let πCap : GraphArc D → ℝ := fun _ ↦ 1
    Std.Irrefl D.Adj ∧
      @Quiver.IsStronglyConnected (Fin 2) ⟨D.AdjHom⟩ ∧
      IsProbDist ρ0 ∧ IsProbDist ρInf ∧
      (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty ∧
      ∃ (π : ℕ → Fin 2 → GraphArc D → ℝ) (α : ℕ → Fin 2 → ℝ) (s : ℕ → Fin 2 → GraphArc D → ℝ),
        IsDistributedOTADMMSeq D c ρ0 ρInf πCap 1 1 π α s ∧
        Tendsto (fun k ↦ regDecentralizedObj D c 1 (π k)) atTop
          (𝓝 (regWasserstein1 D c ρ0 ρInf πCap 1)) ∧
        Tendsto (admmStoppingError D π s α) atTop (𝓝 0) ∧
        ∃ πStar : GraphArc D → ℝ,
          Tendsto π atTop (𝓝 (fun _ : Fin 2 ↦ πStar)) ∧
          (∀ e : GraphArc D, πStar e = if e.1.1 = 0 then 1 else 0) := by
  let D : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let c : GraphArc D → ℝ := fun _ ↦ 1
  let ρ0 : Fin 2 → ℝ := ![1, 0]
  let ρInf : Fin 2 → ℝ := ![0, 1]
  let πCap : GraphArc D → ℝ := fun _ ↦ 1
  have hirr : Std.Irrefl D.Adj := ⟨fun _ h ↦ h rfl⟩
  have hSC : @Quiver.IsStronglyConnected (Fin 2) ⟨D.AdjHom⟩ := by
    rw [Digraph.isStronglyConnected_iff]
    intro v w
    by_cases hvw : v = w
    · subst hvw; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hvw
  have hρ0 : IsProbDist ρ0 := ⟨by intro i; fin_cases i <;> simp [ρ0], by simp [ρ0]⟩
  have hρInf : IsProbDist ρInf := ⟨by intro i; fin_cases i <;> simp [ρInf], by simp [ρInf]⟩
  have h01 : (⟨(0, 1), by decide⟩ : GraphArc D) ≠ ⟨(1, 0), by decide⟩ := by decide
  have huniv : (Finset.univ : Finset (GraphArc D)) =
      {⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    dsimp only [D] at hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  let πStar : GraphArc D → ℝ := fun e ↦ if e.1.1 = 0 then 1 else 0
  have hπStar_feas : πStar ∈ minCostFlowFeasible D ρ0 ρInf πCap := by
    refine ⟨fun e ↦ ⟨by dsimp only [πStar]; split_ifs <;> norm_num,
      by dsimp only [πStar, πCap]; split_ifs <;> norm_num⟩, fun i ↦ ?_⟩
    fin_cases i
    · simp [negDiv_def, πStar, ρ0, ρInf, huniv, h01]
    · simp [negDiv_def, πStar, ρ0, ρInf, huniv, h01]
  have hFeas : (minCostFlowFeasible D ρ0 ρInf πCap).Nonempty := ⟨πStar, hπStar_feas⟩
  obtain ⟨π, α, s, hSeq⟩ := exists_isDistributedOTADMMSeq c 1 1 hFeas
  obtain ⟨πOpt, hlim, hOpt⟩ :=
    distributedOTADMM_tendsto_consensus_of_pos hSC zero_lt_one zero_lt_one hFeas hSeq
  have hOpt_unique : πOpt = πStar := by
    have h_any_feas : ∀ π' ∈ minCostFlowFeasible D ρ0 ρInf πCap, π' = πStar := by
      intro π' hπ'
      have h0 := hπ'.2 0
      simp only [negDiv_def, netDemand_def, ρ0, ρInf, huniv, Finset.sum_pair h01] at h0
      simp only [Matrix.cons_val_zero, sub_zero, ↓reduceIte, one_ne_zero, add_zero, zero_add] at h0
      have hb0 := (hπ'.1 ⟨(0, 1), by decide⟩).2
      have hb1 := (hπ'.1 ⟨(1, 0), by decide⟩).1
      dsimp only [πCap] at hb0
      ext ⟨⟨a, b⟩, hab⟩
      dsimp only [D] at hab
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · dsimp only [πStar]; simp; linarith
      · dsimp only [πStar]; simp; linarith
      · exact False.elim (hab rfl)
    obtain ⟨π₀, hπ₀, hconst⟩ :=
      (mem_decentralizedOTFeasible_iff_of_isStronglyConnected (π := fun _ : Fin 2 ↦ πOpt) hSC).mp
        hOpt.1
    have h1 : πOpt = π₀ := hconst 0
    have h2 : π₀ = πStar := h_any_feas π₀ hπ₀
    exact h1.trans h2
  rw [hOpt_unique] at hlim
  exact ⟨hirr, hSC, hρ0, hρInf, hFeas, π, α, s, hSeq,
    distributedOTADMM_tendsto_obj zero_le_one zero_lt_one hFeas hSeq,
    tendsto_admmStoppingError_of_pos zero_lt_one zero_lt_one hFeas hSeq,
    πStar, hlim, fun _ ↦ rfl⟩

end ConcreteWitness

end Papers.arxiv_2410_05509
