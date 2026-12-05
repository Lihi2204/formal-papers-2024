module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2408_03713.DeltaTriviality
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Real.Sqrt

/-!
# Quadratic Energy Decay and Countable Counterexamples

Formalization of the finite-graph quadratic Lyapunov / supermartingale inequalities, explicit
bi-infinite integer-path counterexamples to the unconditioned countable energy statements, and
repaired `ℓ²`-summable energy decay and vanishing step differences for countable pair and group
interactions.

## Main declarations

- **Finite-graph quadratic energies**: `finitePairEnergy`, `finiteGroupEnergy`,
  `finiteGroupEnergy_eq_sup_inf_indicator`, `finitePairEnergy_sub_step_ge`,
  `finiteGroupEnergy_sub_step_ge`.
- **Bi-infinite integer path counterexamples**: `mixedHKTrajectory_intPathGraph_alt`,
  `not_summable_norm_sub_succ_intPathGraph_alt`, `not_exists_real_lyapunov_intPathGraph_alt`.
- **Repaired countable energy decay and vanishing increments**: `countablePairEnergy_step`,
  `countablePairEnergy_lyapunov`, `tendsto_mixedHKTrajectory_sub_succ_pair`, `groupEdgeEnergy`,
  `countableGroupEnergy_step`, `countableGroupEnergy_lyapunov`,
  `tendsto_mixedHKTrajectory_sub_succ_group`.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), lines 193–201: finite-graph quadratic energies `Z_p`
  and `Z_g` and one-step dissipation lower bounds.
- `main.tex` (`arXiv:2408.03713v1`), lines 208–222: countable energy
  monotonicity and vanishing increments `x_i(t) - x_i(t + 1) → 0`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2408_03713

/-! ### 1. Finite-graph quadratic energies and one-step dissipation -/

section FiniteGraphEnergies

variable {E : Type*} [NormedAddCommGroup E]

/-- Pair-interaction quadratic energy `Z_p(x) = ∑ i, ∑ j, ‖x i - x j‖ ^ 2` on `Fin n`. -/
def finitePairEnergy {n : ℕ} (x : Fin n → E) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2

/-- Explicit formula for `finitePairEnergy`. -/
theorem finitePairEnergy_def {n : ℕ} (x : Fin n → E) :
    finitePairEnergy x = ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by rfl

/-- Pointwise evaluation of `finitePairEnergy`. -/
@[simp, grind =]
theorem finitePairEnergy_apply {n : ℕ} (x : Fin n → E) :
    finitePairEnergy x = ∑ i : Fin n, ∑ j : Fin n, ‖x i - x j‖ ^ 2 := by rfl

/-- Group-interaction thresholded energy `Z_g(G, ε, x)` on `Fin n`. -/
noncomputable def finiteGroupEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ)
    (x : Fin n → E) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    by classical exact if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else ε ^ 2

/-- Explicit formula for `finiteGroupEnergy`. -/
theorem finiteGroupEnergy_def {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (x : Fin n → E) :
    finiteGroupEnergy G ε x = ∑ i : Fin n, ∑ j : Fin n,
      by classical exact if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else ε ^ 2 := by rfl

/-- Pointwise evaluation of `finiteGroupEnergy`. -/
@[simp, grind =]
theorem finiteGroupEnergy_apply {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (x : Fin n → E) :
    finiteGroupEnergy G ε x = ∑ i : Fin n, ∑ j : Fin n,
      by classical exact if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else ε ^ 2 := by rfl

/-- Equivalent `max`/`min` indicator form of `finiteGroupEnergy`:
`∑ i, ∑ j, max (min (‖x i - x j‖ ^ 2) (ε ^ 2)) (if G.Adj i j then 0 else ε ^ 2)`. -/
theorem finiteGroupEnergy_eq_sup_inf_indicator {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ)
    (x : Fin n → E) :
    finiteGroupEnergy G ε x = ∑ i : Fin n, ∑ j : Fin n,
      max (min (‖x i - x j‖ ^ 2) (ε ^ 2))
        (by classical exact if G.Adj i j then 0 else ε ^ 2) := by
  classical
  rw [finiteGroupEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j
  · simp only [h, ↓reduceIte]
    exact (max_eq_left (le_min (sq_nonneg _) (sq_nonneg _))).symm
  · simp only [h, ↓reduceIte]
    exact (max_eq_right (min_le_right _ _)).symm

private theorem finitePairEnergy_eq_two_mul_card_mul_sum_norm_sq_sub [InnerProductSpace ℝ E]
    {n : ℕ} (x : Fin n → E) :
    finitePairEnergy x = 2 * (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 - 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
  rw [finitePairEnergy_apply]
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ _ : Fin n, ∑ j : Fin n, ‖x j‖ ^ 2 = (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i : Fin n, ∑ _ : Fin n, ‖x i‖ ^ 2 = (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * ⟪x i, x j⟫ = 2 * ‖∑ i : Fin n, x i‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  rw [h1, h2, h3]; ring

private theorem pair_two_point_energy_bound [InnerProductSpace ℝ E] {u v : E} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) :
    ‖u - ((1 - μ) • u + μ • v)‖ ^ 2 + ‖v - (μ • u + (1 - μ) • v)‖ ^ 2 ≤
      ‖u‖ ^ 2 + ‖v‖ ^ 2 - (‖(1 - μ) • u + μ • v‖ ^ 2 + ‖μ • u + (1 - μ) • v‖ ^ 2) := by
  have hd1 : u - ((1 - μ) • u + μ • v) = μ • (u - v) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hd2 : v - (μ • u + (1 - μ) • v) = (-μ) • (u - v) := by
    rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
  rw [hd1, hd2, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg hμ0, Real.norm_of_nonpos (by linarith : -μ ≤ 0)]
  simp only [norm_smul, Real.norm_of_nonneg hμ0, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - μ),
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm v u]
  have huv : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪v, u⟫ + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [neg_neg]
  have hid : ‖u‖ ^ 2 + ‖v‖ ^ 2 -
      (((1 - μ) * ‖u‖) ^ 2 + 2 * (μ * ((1 - μ) * ⟪v, u⟫)) + (μ * ‖v‖) ^ 2 +
        ((μ * ‖u‖) ^ 2 + 2 * ((1 - μ) * (μ * ⟪v, u⟫)) + ((1 - μ) * ‖v‖) ^ 2)) -
      ((μ * ‖u - v‖) ^ 2 + (μ * ‖u - v‖) ^ 2) =
      2 * μ * (1 - 2 * μ) * ‖u - v‖ ^ 2 := by
    simp only [mul_pow, huv]; ring
  have hnonneg : 0 ≤ 2 * μ * (1 - 2 * μ) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ0) (by linarith)) (sq_nonneg _)
  linarith

private noncomputable def pairPartner {V : Type*}
    (G U : SimpleGraph V) (ε : ℝ) (x : V → E) (i : V) : V := by
  classical
  exact if h : ∃ j, G.Adj i j ∧ U.Adj i j ∧ ‖x i - x j‖ ≤ ε then Classical.choose h else i

private theorem pairPartner_involutive {V : Type*}
    {G U : SimpleGraph V} (hU : IsEdgeMatching U) (ε : ℝ) (x : V → E) (i : V) :
    pairPartner G U ε x (pairPartner G U ε x i) = i := by
  classical
  dsimp [pairPartner]
  by_cases hi : ∃ j, G.Adj i j ∧ U.Adj i j ∧ ‖x i - x j‖ ≤ ε
  · simp only [hi, ↓reduceDIte]
    set j := Classical.choose hi
    have hij : G.Adj i j ∧ U.Adj i j ∧ ‖x i - x j‖ ≤ ε := Classical.choose_spec hi
    split_ifs with hj'
    · have hjk : G.Adj j (Classical.choose hj') ∧ U.Adj j (Classical.choose hj') ∧
          ‖x j - x (Classical.choose hj')‖ ≤ ε := Classical.choose_spec hj'
      exact isEdgeMatching_iff.mp hU hjk.2.1 hij.2.1.symm
    · exact False.elim (hj' ⟨i, hij.1.symm, hij.2.1.symm, by rw [norm_sub_rev]; exact hij.2.2⟩)
  · simp only [hi, ↓reduceDIte]

private theorem pairPartner_sum_and_energy {V : Type*}
    [InnerProductSpace ℝ E] {G : SimpleGraph V} [G.LocallyFinite] {U : SimpleGraph V}
    (hU : IsEdgeMatching U) (ε : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {x : V → E} (hα_eq : ∀ i j, G.Adj i j → U.Adj i j → ‖x i - x j‖ ≤ ε → α i = α j)
    (c : E) (i : V) :
    mixedHKStep G (U ⊓ G) ε α x i + mixedHKStep G (U ⊓ G) ε α x (pairPartner G U ε x i) =
        x i + x (pairPartner G U ε x i) ∧
      ‖x i - mixedHKStep G (U ⊓ G) ε α x i‖ ^ 2 +
          ‖x (pairPartner G U ε x i) -
            mixedHKStep G (U ⊓ G) ε α x (pairPartner G U ε x i)‖ ^ 2 ≤
        ‖x i - c‖ ^ 2 + ‖x (pairPartner G U ε x i) - c‖ ^ 2 -
          (‖mixedHKStep G (U ⊓ G) ε α x i - c‖ ^ 2 +
            ‖mixedHKStep G (U ⊓ G) ε α x (pairPartner G U ε x i) - c‖ ^ 2) := by
  classical
  dsimp only [pairPartner]
  by_cases hi : ∃ j, G.Adj i j ∧ U.Adj i j ∧ ‖x i - x j‖ ≤ ε
  · simp only [hi, ↓reduceDIte]
    set j := Classical.choose hi
    have hij : G.Adj i j ∧ U.Adj i j ∧ ‖x i - x j‖ ≤ ε := Classical.choose_spec hi
    have hji : G.Adj j i ∧ U.Adj j i ∧ ‖x j - x i‖ ≤ ε :=
      ⟨hij.1.symm, hij.2.1.symm, by rw [norm_sub_rev]; exact hij.2.2⟩
    have hαij : α i = α j := hα_eq i j hij.1 hij.2.1 hij.2.2
    set μ : ℝ := (1 - α i) / 2
    have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith [(hα i).2]
    have hμ1 : μ ≤ 1 / 2 := by dsimp [μ]; linarith [(hα i).1]
    have hxi' : mixedHKStep G (U ⊓ G) ε α x i = (1 - μ) • x i + μ • x j := by
      rw [mixedHKStep_pair_of_adj hU hij.1 hij.2.1 hij.2.2, sub_smul, one_smul, smul_sub]
      dsimp [μ]; abel
    have hxj' : mixedHKStep G (U ⊓ G) ε α x j = μ • x i + (1 - μ) • x j := by
      rw [mixedHKStep_pair_of_adj hU hji.1 hji.2.1 hji.2.2, ← hαij, sub_smul, one_smul, smul_sub]
      dsimp [μ]; abel
    refine ⟨?_, ?_⟩
    · rw [hxi', hxj']
      calc (1 - μ) • x i + μ • x j + (μ • x i + (1 - μ) • x j)
          = ((1 - μ) + μ) • x i + (μ + (1 - μ)) • x j := by
            rw [add_smul, add_smul]; abel
        _ = x i + x j := by norm_num
    · have huc : mixedHKStep G (U ⊓ G) ε α x i - c = (1 - μ) • (x i - c) + μ • (x j - c) := by
        have hc : c = (1 - μ) • c + μ • c := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [hxi', smul_sub, smul_sub]; nth_rw 1 [hc]; abel
      have hvc : mixedHKStep G (U ⊓ G) ε α x j - c = μ • (x i - c) + (1 - μ) • (x j - c) := by
        have hc : c = μ • c + (1 - μ) • c := by
          rw [← add_smul, add_sub_cancel, one_smul]
        rw [hxj', smul_sub, smul_sub]; nth_rw 1 [hc]; abel
      have hdiff1 : x i - mixedHKStep G (U ⊓ G) ε α x i =
          (x i - c) - ((1 - μ) • (x i - c) + μ • (x j - c)) := by rw [← huc]; abel
      have hdiff2 : x j - mixedHKStep G (U ⊓ G) ε α x j =
          (x j - c) - (μ • (x i - c) + (1 - μ) • (x j - c)) := by rw [← hvc]; abel
      rw [hdiff1, hdiff2, huc, hvc]
      exact pair_two_point_energy_bound hμ0 hμ1
  · simp only [hi, ↓reduceDIte]
    have hfix : mixedHKStep G (U ⊓ G) ε α x i = x i :=
      mixedHKStep_apply_of_forall_not_adj fun j ⟨hG, hUG, hdist⟩ ↦
        hi ⟨j, hG, hUG.1, hdist⟩
    rw [hfix, sub_self, norm_zero]
    norm_num

private theorem pair_finset_closed_bound {V : Type*}
    [InnerProductSpace ℝ E] {G : SimpleGraph V} [G.LocallyFinite] {U : SimpleGraph V}
    (hU : IsEdgeMatching U) (ε : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {x : V → E} (hα_eq : ∀ i j, G.Adj i j → U.Adj i j → ‖x i - x j‖ ≤ ε → α i = α j)
    (c : E) (s : Finset V) (hs : ∀ i ∈ s, pairPartner G U ε x i ∈ s) :
    let x' := mixedHKStep G (U ⊓ G) ε α x
    ∑ i ∈ s, x' i = ∑ i ∈ s, x i ∧
      ∑ i ∈ s, ‖x i - x' i‖ ^ 2 ≤ ∑ i ∈ s, ‖x i - c‖ ^ 2 - ∑ i ∈ s, ‖x' i - c‖ ^ 2 := by
  intro x'
  let σ := pairPartner G U ε x
  have hσ_inv : ∀ i, σ (σ i) = i := pairPartner_involutive hU ε x
  have hsum_vec : ∀ f : V → E, ∑ i ∈ s, f (σ i) = ∑ i ∈ s, f i := fun f ↦
    Finset.sum_bij (fun i _ ↦ σ i) hs (fun a _ b _ h ↦ by simpa [hσ_inv] using congr_arg σ h)
      (fun b hb ↦ ⟨σ b, hs b hb, hσ_inv b⟩) (fun _ _ ↦ rfl)
  have hsum_real : ∀ f : V → ℝ, ∑ i ∈ s, f (σ i) = ∑ i ∈ s, f i := fun f ↦
    Finset.sum_bij (fun i _ ↦ σ i) hs (fun a _ b _ h ↦ by simpa [hσ_inv] using congr_arg σ h)
      (fun b hb ↦ ⟨σ b, hs b hb, hσ_inv b⟩) (fun _ _ ↦ rfl)
  refine ⟨?_, ?_⟩
  · have h2 : ∑ i ∈ s, (x' i + x' (σ i)) = ∑ i ∈ s, (x i + x (σ i)) :=
      Finset.sum_congr rfl fun i _ ↦ (pairPartner_sum_and_energy hU ε hα hα_eq c i).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_vec x', hsum_vec x] at h2
    have h2' : (2 : ℝ) • ∑ i ∈ s, x' i = (2 : ℝ) • ∑ i ∈ s, x i := by
      rw [two_smul ℝ, two_smul ℝ]; exact h2
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2'
  · have h2 := Finset.sum_le_sum fun i (_ : i ∈ s) ↦
      (pairPartner_sum_and_energy hU ε hα hα_eq c i).2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hsum_real (fun i ↦ ‖x i - x' i‖ ^ 2),
      hsum_real (fun i ↦ ‖x i - c‖ ^ 2), hsum_real (fun i ↦ ‖x' i - c‖ ^ 2)] at h2
    linarith

/-- Finite-graph pair-interaction quadratic energy dissipation: when `U` is an edge matching,
`α i ∈ [0, 1]`, and active interacting pairs share equal rates, one step
`x' = mixedHKStep G (U ⊓ G) ε α x` satisfies
`4 * ∑ i, ‖x i - x' i‖ ^ 2 ≤ finitePairEnergy x - finitePairEnergy x'`. -/
theorem finitePairEnergy_sub_step_ge [InnerProductSpace ℝ E] {n : ℕ}
    (G : SimpleGraph (Fin n)) [G.LocallyFinite] (U : SimpleGraph (Fin n))
    (hU : IsEdgeMatching U) (ε : ℝ) {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → E} (hα_eq : ∀ i j, G.Adj i j → U.Adj i j → ‖x i - x j‖ ≤ ε → α i = α j) :
    let x' := mixedHKStep G (U ⊓ G) ε α x
    4 * ∑ i : Fin n, ‖x i - x' i‖ ^ 2 ≤ finitePairEnergy x - finitePairEnergy x' := by
  intro x'
  obtain ⟨hmean, hnorm⟩ := pair_finset_closed_bound hU ε hα hα_eq (0 : E) Finset.univ
    (fun i _ ↦ Finset.mem_univ _)
  simp only [sub_zero] at hnorm
  rw [finitePairEnergy_eq_two_mul_card_mul_sum_norm_sq_sub x,
    finitePairEnergy_eq_two_mul_card_mul_sum_norm_sq_sub x', hmean]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hfix : ∀ i : Fin n, x' i = x i := fun i ↦
      mixedHKStep_apply_of_forall_not_adj fun j ⟨hG, _, _⟩ ↦ by
        have hne := G.ne_of_adj hG; omega
    simp [hfix]
  · have hn2 : (4 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * n)
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ‖x i - x' i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith

/-- Thresholded social-edge quadratic energy contribution `groupEdgeEnergy G ε x (i, j)`. -/
noncomputable def groupEdgeEnergy {V : Type*} (G : SimpleGraph V)
    (ε : ℝ) (x : V → E) (p : V × V) : ℝ := by
  classical
  exact if G.Adj p.1 p.2 then min (‖x p.1 - x p.2‖ ^ 2) (ε ^ 2) else 0

/-- Explicit formula for `groupEdgeEnergy`. -/
theorem groupEdgeEnergy_def {V : Type*} (G : SimpleGraph V)
    (ε : ℝ) (x : V → E) (p : V × V) :
    groupEdgeEnergy G ε x p = by
      classical
      exact if G.Adj p.1 p.2 then min (‖x p.1 - x p.2‖ ^ 2) (ε ^ 2) else 0 := by rfl

/-- Pointwise evaluation of `groupEdgeEnergy`. -/
@[simp, grind =]
theorem groupEdgeEnergy_apply {V : Type*} (G : SimpleGraph V)
    (ε : ℝ) (x : V → E) (p : V × V) :
    groupEdgeEnergy G ε x p = by
      classical
      exact if G.Adj p.1 p.2 then min (‖x p.1 - x p.2‖ ^ 2) (ε ^ 2) else 0 := by rfl

private theorem groupEdgeEnergy_nonneg {V : Type*} (G : SimpleGraph V)
    (ε : ℝ) (x : V → E) (p : V × V) : 0 ≤ groupEdgeEnergy G ε x p := by
  classical
  rw [groupEdgeEnergy_apply]
  split_ifs
  · exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact le_rfl

private noncomputable def activeGroupNeighbors {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ) (x : V → E) (i : V) : Finset V := by
  classical
  exact (hkUpdateNeighbors G G ε x i).erase i

private theorem mem_activeGroupNeighbors {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {ε : ℝ} {x : V → E} {i j : V} :
    j ∈ activeGroupNeighbors G ε x i ↔ G.Adj i j ∧ ‖x i - x j‖ ≤ ε := by
  classical
  rw [activeGroupNeighbors, Finset.mem_erase, mem_hkUpdateNeighbors_group, hkProfileGraph_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨(G.ne_of_adj h.1).symm, Or.inr h⟩⟩

private theorem card_hkUpdateNeighbors_group_eq {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ) (x : V → E) (i : V) :
    (hkUpdateNeighbors G G ε x i).card = (activeGroupNeighbors G ε x i).card + 1 := by
  classical
  exact (Finset.card_erase_add_one (self_mem_hkUpdateNeighbors G G ε x i)).symm

private theorem group_step_sum_diff {V : Type*}
    [InnerProductSpace ℝ E] (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (x : V → E) (i : V) :
    let x' := mixedHKStep G G ε α x
    let d : ℝ := ((activeGroupNeighbors G ε x i).card : ℝ)
    ((4 * (d + 1)) * ‖x i - x' i‖ ^ 2 ≤
      4 * ∑ j ∈ activeGroupNeighbors G ε x i, ⟪x i - x j, x i - x' i⟫) ∧
      (d * ‖x i - x' i‖ ^ 2 ≤
        ∑ j ∈ activeGroupNeighbors G ε x i, groupEdgeEnergy G ε x (i, j)) := by
  classical
  intro x' d
  set A := activeGroupNeighbors G ε x i
  have hsub : x i - x' i = ((1 - α i) / (d + 1)) • ∑ j ∈ A, (x i - x j) := by
    have h0 := mixedHKStep_sub_self_apply G G ε α x i
    rw [card_hkUpdateNeighbors_group_eq, Nat.cast_add, Nat.cast_one] at h0
    have hsum : ∑ k ∈ hkUpdateNeighbors G G ε x i, (x k - x i) = -∑ j ∈ A, (x i - x j) := by
      rw [← Finset.add_sum_erase _ _ (self_mem_hkUpdateNeighbors G G ε x i), sub_self, zero_add,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    have h1 : x i - x' i = -(x' i - x i) := by abel
    rw [h1, h0, hsum, smul_neg, neg_neg]
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  have hd1_pos : 0 < d + 1 := by linarith
  have h1m_nonneg : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i).2
  have h1m_le : 1 - α i ≤ 1 := by linarith [(hα i).1]
  refine ⟨?_, ?_⟩
  · by_cases hα1 : α i = 1
    · have hfix : x i - x' i = 0 := by rw [hsub, hα1, sub_self, zero_div, zero_smul]
      simp [hfix]
    · have h1m_pos : 0 < 1 - α i :=
        lt_of_le_of_ne h1m_nonneg (sub_ne_zero.mpr (Ne.symm hα1)).symm
      have hsum_eq : ∑ j ∈ A, (x i - x j) = ((d + 1) / (1 - α i)) • (x i - x' i) := by
        rw [hsub, smul_smul, div_mul_div_cancel₀ h1m_pos.ne', div_self hd1_pos.ne', one_smul]
      rw [← sum_inner, hsum_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hdiv_ge : d + 1 ≤ (d + 1) / (1 - α i) :=
        (le_div_iff₀ h1m_pos).mpr (mul_le_of_le_one_right hd1_pos.le h1m_le)
      nlinarith [sq_nonneg ‖x i - x' i‖]
  · have hcs_real : ∀ s : Finset V,
        (∑ j ∈ s, ‖x i - x j‖) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖x i - x j‖ ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
          Nat.cast_add, Nat.cast_one]
        have hcross : ∀ j ∈ s, 2 * ‖x i - x a‖ * ‖x i - x j‖ ≤
            ‖x i - x a‖ ^ 2 + ‖x i - x j‖ ^ 2 := fun j _ ↦ by
          nlinarith [sq_nonneg (‖x i - x a‖ - ‖x i - x j‖)]
        have hsum_cross : 2 * ‖x i - x a‖ * ∑ j ∈ s, ‖x i - x j‖ ≤
            (s.card : ℝ) * ‖x i - x a‖ ^ 2 + ∑ j ∈ s, ‖x i - x j‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ j ∈ s, 2 * ‖x i - x a‖ * ‖x i - x j‖
              ≤ ∑ j ∈ s, (‖x i - x a‖ ^ 2 + ‖x i - x j‖ ^ 2) :=
                Finset.sum_le_sum hcross
            _ = (s.card : ℝ) * ‖x i - x a‖ ^ 2 + ∑ j ∈ s, ‖x i - x j‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        nlinarith
    have hcs : ‖∑ j ∈ A, (x i - x j)‖ ^ 2 ≤ d * ∑ j ∈ A, ‖x i - x j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hcs_real A)
    have hcoeff : d * (((1 - α i) / (d + 1)) ^ 2 * d) ≤ 1 := by
      have hsq : (1 - α i) ^ 2 ≤ 1 := by nlinarith
      have hd_le : d ^ 2 ≤ (d + 1) ^ 2 := by nlinarith
      have hdiv_le : ((1 - α i) / (d + 1)) ^ 2 ≤ 1 / (d + 1) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
      have hmul : d * (((1 - α i) / (d + 1)) ^ 2 * d) ≤ d ^ 2 / (d + 1) ^ 2 := by
        calc d * (((1 - α i) / (d + 1)) ^ 2 * d)
            ≤ d * ((1 / (d + 1) ^ 2) * d) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv_le hd_nonneg) hd_nonneg
          _ = d ^ 2 / (d + 1) ^ 2 := by ring
      exact hmul.trans ((div_le_one (sq_pos_of_pos hd1_pos)).mpr hd_le)
    have hsum_eq : ∑ j ∈ A, groupEdgeEnergy G ε x (i, j) = ∑ j ∈ A, ‖x i - x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hG, hdist⟩ := mem_activeGroupNeighbors.mp hj
      rw [groupEdgeEnergy_apply]
      dsimp only
      simp only [hG, ↓reduceIte]
      exact min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
    have hsum_nonneg : 0 ≤ ∑ j ∈ A, ‖x i - x j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc d * ‖x i - x' i‖ ^ 2
        = d * (((1 - α i) / (d + 1)) ^ 2 * ‖∑ j ∈ A, (x i - x j)‖ ^ 2) := by
          rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg h1m_nonneg hd1_pos.le), mul_pow]
      _ ≤ d * (((1 - α i) / (d + 1)) ^ 2 * (d * ∑ j ∈ A, ‖x i - x j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) hd_nonneg
      _ = (d * (((1 - α i) / (d + 1)) ^ 2 * d)) * ∑ j ∈ A, ‖x i - x j‖ ^ 2 := by ring
      _ ≤ 1 * ∑ j ∈ A, ‖x i - x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
      _ = ∑ j ∈ A, groupEdgeEnergy G ε x (i, j) := by rw [one_mul, hsum_eq]

private theorem groupEdgeEnergy_sub_step_lower {V : Type*}
    [InnerProductSpace ℝ E] (G : SimpleGraph V) [G.LocallyFinite] (ε : ℝ)
    (α : V → ℝ) (x : V → E) (i j : V) :
    let x' := mixedHKStep G G ε α x
    (j ∈ activeGroupNeighbors G ε x i →
      2 * ⟪x i - x j, (x i - x' i) - (x j - x' j)⟫ - ‖(x i - x' i) - (x j - x' j)‖ ^ 2 ≤
        groupEdgeEnergy G ε x (i, j) - groupEdgeEnergy G ε x' (i, j)) ∧
    (j ∉ activeGroupNeighbors G ε x i →
      0 ≤ groupEdgeEnergy G ε x (i, j) - groupEdgeEnergy G ε x' (i, j)) := by
  classical
  intro x'
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨hG, hdist⟩ := mem_activeGroupNeighbors.mp hj
    have h1 : groupEdgeEnergy G ε x (i, j) = ‖x i - x j‖ ^ 2 := by
      rw [groupEdgeEnergy_apply]
      dsimp only
      simp only [hG, ↓reduceIte]
      exact min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
    have h2 : groupEdgeEnergy G ε x' (i, j) ≤ ‖x' i - x' j‖ ^ 2 := by
      rw [groupEdgeEnergy_apply]
      dsimp only
      simp only [hG, ↓reduceIte]
      exact min_le_left _ _
    have h3 : ‖x' i - x' j‖ ^ 2 =
        ‖x i - x j‖ ^ 2 - 2 * ⟪x i - x j, (x i - x' i) - (x j - x' j)⟫ +
          ‖(x i - x' i) - (x j - x' j)‖ ^ 2 := by
      have heq : x' i - x' j = (x i - x j) - ((x i - x' i) - (x j - x' j)) := by abel
      rw [heq, norm_sub_sq_real]
    linarith
  · rw [groupEdgeEnergy_apply, groupEdgeEnergy_apply]
    by_cases hG : G.Adj i j
    · simp only [hG, ↓reduceIte]
      have hgt : ε < ‖x i - x j‖ := by
        by_contra hle; push Not at hle
        exact hj (mem_activeGroupNeighbors.mpr ⟨hG, hle⟩)
      by_cases hε0 : 0 ≤ ε
      · have hmin : min (‖x i - x j‖ ^ 2) (ε ^ 2) = ε ^ 2 :=
          min_eq_right (pow_le_pow_left₀ hε0 hgt.le 2)
        rw [hmin]; linarith [min_le_right (‖x' i - x' j‖ ^ 2) (ε ^ 2)]
      · have hfix : ∀ k : V, x' k = x k := fun k ↦
          mixedHKStep_apply_of_forall_not_adj fun l ⟨_, _, hkl⟩ ↦
            hε0 ((norm_nonneg _).trans hkl)
        rw [hfix i, hfix j, sub_self]
    · simp [hG]

end FiniteGraphEnergies

/-! ### 2. Bi-infinite integer path counterexamples to unconditioned countable energy -/

section CountableCounterexample

private theorem neg_one_zpow_sub_one (i : ℤ) : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ i) := by
  rw [zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private theorem neg_one_zpow_add_one (i : ℤ) : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private theorem abs_neg_one_zpow (i : ℤ) : |(-1 : ℝ) ^ i| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private theorem mixedHKStep_intPathGraph_alt_step (c : ℝ) (hc : |c| ≤ 1) :
    mixedHKStep intPathGraph intPathGraph 2 (fun _ : ℤ ↦ (0 : ℝ))
      (fun i : ℤ ↦ c * (-1 : ℝ) ^ i) =
    fun i : ℤ ↦ ((-1 / 3 : ℝ) * c) * (-1 : ℝ) ^ i := by
  ext i
  have hN : hkUpdateNeighbors intPathGraph intPathGraph 2
      (fun k : ℤ ↦ c * (-1 : ℝ) ^ k) i = {i - 1, i, i + 1} := by
    ext j
    rw [mem_hkUpdateNeighbors_group, hkProfileGraph_adj, ← closedSocialNeighbors_intPathGraph i,
      mem_closedSocialNeighbors]
    refine ⟨fun h ↦ h.imp_right fun h' ↦ h'.1, fun h ↦ h.imp_right fun h' ↦ ⟨h', ?_⟩⟩
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have habs : |(-1 : ℝ) ^ i - (-1 : ℝ) ^ j| ≤ 2 := by
      calc |(-1 : ℝ) ^ i - (-1 : ℝ) ^ j| ≤ |(-1 : ℝ) ^ i| + |(-1 : ℝ) ^ j| := abs_sub _ _
        _ = 2 := by rw [abs_neg_one_zpow, abs_neg_one_zpow]; norm_num
    nlinarith [abs_nonneg ((-1 : ℝ) ^ i - (-1 : ℝ) ^ j)]
  have hne1 : i - 1 ∉ ({i, i + 1} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne2 : i ∉ ({i + 1} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  rw [mixedHKStep_apply, hN, Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
    Finset.card_singleton, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
    neg_one_zpow_sub_one, neg_one_zpow_add_one]
  push_cast; simp only [smul_eq_mul]; ring

/-- Closed-form evolution on `intPathGraph` for `x₀(i) = (-1 : ℝ) ^ i` at threshold `ε = 2`
with zero stubbornness: `x t i = (-1 / 3) ^ t * (-1) ^ i`. -/
theorem mixedHKTrajectory_intPathGraph_alt (t : ℕ) (i : ℤ) :
    mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
      (fun k : ℤ ↦ (-1 : ℝ) ^ k) t i = (-1 / 3 : ℝ) ^ t * (-1 : ℝ) ^ i := by
  have htraj : ∀ t : ℕ, mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2
      (fun _ _ ↦ (0 : ℝ)) (fun k : ℤ ↦ (-1 : ℝ) ^ k) t =
      fun k : ℤ ↦ (-1 / 3 : ℝ) ^ t * (-1 : ℝ) ^ k := fun t ↦ by
    induction t with
    | zero => ext k; simp
    | succ t ih =>
      have hc : |(-1 / 3 : ℝ) ^ t| ≤ 1 := by
        rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [mixedHKTrajectory_succ, ih, mixedHKStep_intPathGraph_alt_step _ hc]
      ext k; rw [pow_succ', mul_assoc]
  exact congr_fun (htraj t) i

/-- Along the alternating trajectory on `intPathGraph`, the squared step norm
`‖x t i - x (t + 1) i‖ ^ 2 = (16 / 9) * (1 / 9) ^ t` is strictly positive and independent of
`i : ℤ`, hence never summable over `ℤ`. -/
theorem not_summable_norm_sub_succ_intPathGraph_alt (t : ℕ) :
    ¬ Summable (fun i : ℤ ↦
      ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) t i -
      mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) (t + 1) i‖ ^ 2) := by
  have hconst : (fun i : ℤ ↦
      ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) t i -
      mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) (t + 1) i‖ ^ 2) =
      fun _ : ℤ ↦ (16 / 9 : ℝ) * (1 / 9 : ℝ) ^ t := by
    ext i
    rw [mixedHKTrajectory_intPathGraph_alt t i, mixedHKTrajectory_intPathGraph_alt (t + 1) i,
      Real.norm_eq_abs, sq_abs]
    have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    have hdiff : (-1 / 3 : ℝ) ^ t * (-1 : ℝ) ^ i - (-1 / 3 : ℝ) ^ (t + 1) * (-1 : ℝ) ^ i =
        (4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ t * (-1 : ℝ) ^ i := by rw [pow_succ']; ring
    rw [hdiff, mul_pow, mul_pow, hsq, mul_one, ← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  rw [hconst, summable_const_iff]
  exact mul_ne_zero (by norm_num) (pow_ne_zero t (by norm_num))

/-- Counterexample to the unconditioned countable Lyapunov lemma: on `intPathGraph` with
`x₀(i) = (-1) ^ i` and `ε = 2`, there is no finite real sequence `Z : ℕ → ℝ` dominating
`Z (t + 1) + 4 * ∑ i ∈ s, ‖x t i - x (t + 1) i‖ ^ 2` across all finite subsets `s : Finset ℤ`. -/
theorem not_exists_real_lyapunov_intPathGraph_alt :
    ¬ ∃ Z : ℕ → ℝ, (∀ t, 0 ≤ Z t) ∧ ∀ (t : ℕ) (s : Finset ℤ),
      Z (t + 1) + 4 * ∑ i ∈ s,
        ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
          (fun k : ℤ ↦ (-1 : ℝ) ^ k) t i -
        mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
          (fun k : ℤ ↦ (-1 : ℝ) ^ k) (t + 1) i‖ ^ 2 ≤ Z t := by
  rintro ⟨Z, hZ0, hZ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Z 0 / (64 / 9))
  have hbound : ∑ i ∈ Finset.Ico (0 : ℤ) N,
      ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) 0 i -
      mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
        (fun k : ℤ ↦ (-1 : ℝ) ^ k) 1 i‖ ^ 2 = (N : ℝ) * (16 / 9 : ℝ) := by
    have hterm : ∀ i ∈ Finset.Ico (0 : ℤ) N,
        ‖mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
          (fun k : ℤ ↦ (-1 : ℝ) ^ k) 0 i -
        mixedHKTrajectory intPathGraph (fun _ ↦ intPathGraph) 2 (fun _ _ ↦ (0 : ℝ))
          (fun k : ℤ ↦ (-1 : ℝ) ^ k) 1 i‖ ^ 2 = 16 / 9 := fun i _ ↦ by
      rw [mixedHKTrajectory_intPathGraph_alt 0 i, mixedHKTrajectory_intPathGraph_alt 1 i,
        Real.norm_eq_abs, sq_abs]
      have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      have hdiff : (-1 / 3 : ℝ) ^ 0 * (-1 : ℝ) ^ i - (-1 / 3 : ℝ) ^ 1 * (-1 : ℝ) ^ i =
          (4 / 3 : ℝ) * (-1 : ℝ) ^ i := by ring
      rw [hdiff, mul_pow, hsq]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
      nsmul_eq_mul]
  have h0 := hZ 0 (Finset.Ico (0 : ℤ) N)
  rw [hbound] at h0
  have hZ1 := hZ0 1
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 64 / 9)] at hN
  linarith

end CountableCounterexample

/-! ### 3. Repaired countable `ℓ²` energy decay and vanishing increments -/

section CountableEnergyDecay

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Repaired one-step pair-interaction `ℓ²` energy inequality on any locally finite graph `G`:
if `Summable (fun i ↦ ‖x i - c‖ ^ 2)` for some center `c : E`, `U` is an edge matching,
`α i ∈ [0, 1]`, and active pairs share equal rates, then `x' = mixedHKStep G (U ⊓ G) ε α x`
preserves `ℓ²`-summability around `c` and satisfies
`4 * ∑' i, ‖x i - x' i‖ ^ 2 ≤ 4 * ∑' i, ‖x i - c‖ ^ 2 - 4 * ∑' i, ‖x' i - c‖ ^ 2`. -/
theorem countablePairEnergy_step {G : SimpleGraph V} [G.LocallyFinite] {U : SimpleGraph V}
    (hU : IsEdgeMatching U) (ε : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {x : V → E} (hα_eq : ∀ i j, G.Adj i j → U.Adj i j → ‖x i - x j‖ ≤ ε → α i = α j)
    {c : E} (hc : Summable (fun i : V ↦ ‖x i - c‖ ^ 2)) :
    let x' := mixedHKStep G (U ⊓ G) ε α x
    Summable (fun i : V ↦ ‖x' i - c‖ ^ 2) ∧
      Summable (fun i : V ↦ ‖x i - x' i‖ ^ 2) ∧
      4 * ∑' i : V, ‖x i - x' i‖ ^ 2 ≤
        4 * ∑' i : V, ‖x i - c‖ ^ 2 - 4 * ∑' i : V, ‖x' i - c‖ ^ 2 := by
  classical
  intro x'
  let σ := pairPartner G U ε x
  have hσ_inv : ∀ i, σ (σ i) = i := pairPartner_involutive hU ε x
  have hbox : ∀ F : Finset V,
      ∑ i ∈ F, ‖x i - x' i‖ ^ 2 ≤
        (∑' i : V, ‖x i - c‖ ^ 2) - ∑ i ∈ F, ‖x' i - c‖ ^ 2 := by
    intro F
    let s := F ∪ F.image σ
    have hs_closed : ∀ i ∈ s, σ i ∈ s := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiF | hiIm
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem σ hiF))
      · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hiIm
        rw [hσ_inv]
        exact Finset.mem_union.mpr (Or.inl haF)
    have hFs : F ⊆ s := Finset.subset_union_left
    have h1 := (pair_finset_closed_bound hU ε hα hα_eq c s hs_closed).2
    have h2 : ∑ i ∈ F, ‖x i - x' i‖ ^ 2 ≤ ∑ i ∈ s, ‖x i - x' i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hFs fun _ _ _ ↦ sq_nonneg _
    have h3 : ∑ i ∈ F, ‖x' i - c‖ ^ 2 ≤ ∑ i ∈ s, ‖x' i - c‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hFs fun _ _ _ ↦ sq_nonneg _
    have h4 : ∑ i ∈ s, ‖x i - c‖ ^ 2 ≤ ∑' i : V, ‖x i - c‖ ^ 2 :=
      hc.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    linarith
  have hsum_x' : Summable (fun i : V ↦ ‖x' i - c‖ ^ 2) :=
    summable_of_sum_le (c := ∑' i : V, ‖x i - c‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ by
      have h1 := hbox F
      have h2 : 0 ≤ ∑ i ∈ F, ‖x i - x' i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  have hsum_diff : Summable (fun i : V ↦ ‖x i - x' i‖ ^ 2) :=
    summable_of_sum_le (c := ∑' i : V, ‖x i - c‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ by
      have h1 := hbox F
      have h2 : 0 ≤ ∑ i ∈ F, ‖x' i - c‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  refine ⟨hsum_x', hsum_diff, ?_⟩
  have htsum : ∑' i : V, ‖x i - x' i‖ ^ 2 ≤
      (∑' i : V, ‖x i - c‖ ^ 2) - ∑' i : V, ‖x' i - c‖ ^ 2 := by
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_diff.hasSum (η / 2) (half_pos hη)
    obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hsum_x'.hasSum (η / 2) (half_pos hη)
    let F := F₁ ∪ F₂
    have hF₁' : (∑' i : V, ‖x i - x' i‖ ^ 2) - η / 2 < ∑ i ∈ F, ‖x i - x' i‖ ^ 2 := by
      have hd := abs_sub_lt_iff.mp (hF₁ F₁ Finset.Subset.rfl)
      have hsub : ∑ i ∈ F₁, ‖x i - x' i‖ ^ 2 ≤ ∑ i ∈ F, ‖x i - x' i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ sq_nonneg _
      linarith [hd.2]
    have hF₂' : (∑' i : V, ‖x' i - c‖ ^ 2) - η / 2 < ∑ i ∈ F, ‖x' i - c‖ ^ 2 := by
      have hd := abs_sub_lt_iff.mp (hF₂ F₂ Finset.Subset.rfl)
      have hsub : ∑ i ∈ F₂, ‖x' i - c‖ ^ 2 ≤ ∑ i ∈ F, ‖x' i - c‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ sq_nonneg _
      linarith [hd.2]
    linarith [hbox F]
  linarith

/-- Nonnegative `ℓ²` Lyapunov sequence `Z(t) = 4 * ∑' i, ‖x t i - c‖ ^ 2` along a pair-interaction
`mixedHKTrajectory` on any locally finite graph `G`. -/
theorem countablePairEnergy_lyapunov {G : SimpleGraph V} [G.LocallyFinite]
    {U : ℕ → SimpleGraph V} (hU : ∀ t, IsEdgeMatching (U t)) (ε : ℝ)
    {α : ℕ → V → ℝ} (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hα_eq : ∀ t i j, G.Adj i j → (U t).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t j‖ ≤ ε → α t i = α t j)
    {c : E} (hc : Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2)) :
    let x := mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀
    let Z : ℕ → ℝ := fun t ↦ 4 * ∑' i : V, ‖x t i - c‖ ^ 2
    (∀ t, Summable (fun i : V ↦ ‖x t i - c‖ ^ 2)) ∧
      (∀ t, Summable (fun i : V ↦ ‖x t i - x (t + 1) i‖ ^ 2)) ∧
      (∀ t, 0 ≤ Z t) ∧
      (∀ t, Z (t + 1) + 4 * ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤ Z t) := by
  intro x Z
  have hsum : ∀ t, Summable (fun i : V ↦ ‖x t i - c‖ ^ 2) := fun t ↦ by
    induction t with
    | zero => simpa [x] using hc
    | succ t ih =>
      rw [show x (t + 1) = mixedHKStep G (U t ⊓ G) ε (α t) (x t) from
        mixedHKTrajectory_succ G (fun t ↦ U t ⊓ G) ε α x₀ t]
      exact (countablePairEnergy_step (hU t) ε (hα t) (hα_eq t) ih).1
  refine ⟨hsum, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show x (t + 1) = mixedHKStep G (U t ⊓ G) ε (α t) (x t) from
      mixedHKTrajectory_succ G (fun t ↦ U t ⊓ G) ε α x₀ t]
    exact (countablePairEnergy_step (hU t) ε (hα t) (hα_eq t) (hsum t)).2.1
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ sq_nonneg _)
  · dsimp only [Z]
    rw [show x (t + 1) = mixedHKStep G (U t ⊓ G) ε (α t) (x t) from
      mixedHKTrajectory_succ G (fun t ↦ U t ⊓ G) ε α x₀ t]
    linarith [(countablePairEnergy_step (hU t) ε (hα t) (hα_eq t) (hsum t)).2.2]

omit [InnerProductSpace ℝ E] in
private theorem summable_and_tendsto_zero_of_lyapunov
    (x : ℕ → V → E) (Z : ℕ → ℝ) (hZ0 : ∀ t, 0 ≤ Z t)
    (hstep : ∀ t, Z (t + 1) + 4 * ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤ Z t)
    (hsum_step : ∀ t, Summable (fun i : V ↦ ‖x t i - x (t + 1) i‖ ^ 2)) :
    Summable (fun t : ℕ ↦ ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2) ∧
      ∀ i : V, Filter.Tendsto (fun t : ℕ ↦ x t i - x (t + 1) i) Filter.atTop (nhds 0) := by
  have hsum_t : Summable (fun t : ℕ ↦ ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2) := by
    refine summable_of_sum_le (c := Z 0 / 4)
      (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun F ↦ ?_
    obtain ⟨N, hN⟩ := F.exists_nat_subset_range
    have htele : ∀ n : ℕ, 4 * ∑ t ∈ Finset.range n, ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤
        Z 0 - Z n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hstep n]
    have hleN : ∑ t ∈ F, ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤
        ∑ t ∈ Finset.range N, ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
    linarith [htele N, hZ0 N]
  refine ⟨hsum_t, fun i ↦ ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tendsto : Filter.Tendsto (fun t : ℕ ↦ ‖x t i - x (t + 1) i‖ ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_t.tendsto_atTop_zero
      (fun _ ↦ sq_nonneg _) (fun t ↦ (hsum_step t).le_tsum i fun _ _ ↦ sq_nonneg _)
  have habs : Filter.Tendsto (fun t : ℕ ↦ |‖x t i - x (t + 1) i‖|) Filter.atTop (nhds 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq_tendsto.sqrt
  simpa [abs_of_nonneg (norm_nonneg _)] using habs

/-- Repaired Lemma `\label{Differences}` for pair interaction: when `x₀` is `ℓ²`-summable around
some `c : E` and active pairs share equal rates, `∑' i, ‖x t i - x (t + 1) i‖ ^ 2` is summable in
`t : ℕ` and `x t i - x (t + 1) i → 0` as `t → ∞` for every `i : V`. -/
theorem tendsto_mixedHKTrajectory_sub_succ_pair {G : SimpleGraph V} [G.LocallyFinite]
    {U : ℕ → SimpleGraph V} (hU : ∀ t, IsEdgeMatching (U t)) (ε : ℝ)
    {α : ℕ → V → ℝ} (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hα_eq : ∀ t i j, G.Adj i j → (U t).Adj i j →
      ‖mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t i -
        mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀ t j‖ ≤ ε → α t i = α t j)
    {c : E} (hc : Summable (fun i : V ↦ ‖x₀ i - c‖ ^ 2)) :
    let x := mixedHKTrajectory G (fun t ↦ U t ⊓ G) ε α x₀
    Summable (fun t : ℕ ↦ ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2) ∧
      ∀ i : V, Filter.Tendsto (fun t : ℕ ↦ x t i - x (t + 1) i) Filter.atTop (nhds 0) := by
  intro x
  obtain ⟨_, hsum_step, hZ0, hstep⟩ := countablePairEnergy_lyapunov hU ε hα hα_eq hc
  exact summable_and_tendsto_zero_of_lyapunov x _ hZ0 hstep hsum_step

private theorem countableGroup_box_bound [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (ε : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (x : V → E) (S : Finset V) :
    let x' := mixedHKStep G G ε α x
    let A := activeGroupNeighbors G ε x
    let S₁ := S ∪ S.biUnion A
    let T := S₁ ∪ S₁.biUnion A
    let U := T ∪ T.biUnion A
    4 * ∑ i ∈ S₁, ‖x i - x' i‖ ^ 2 -
        8 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p ≤
      ∑ p ∈ T ×ˢ T, (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) := by
  intro x' A S₁ T U
  let δ : V → E := fun i ↦ x i - x' i
  have hsymm : ∀ i j : V, j ∈ A i ↔ i ∈ A j := fun i j ↦ by
    simp only [A, mem_activeGroupNeighbors, G.adj_comm, norm_sub_rev]
  have hS_S₁ : S ⊆ S₁ := Finset.subset_union_left
  have hS₁_T : S₁ ⊆ T := Finset.subset_union_left
  have hT_U : T ⊆ U := Finset.subset_union_left
  have hA_sub : ∀ i ∈ S₁, A i ⊆ T := fun i hi j hj ↦
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))
  have hA_sub_U : ∀ i ∈ T, A i ⊆ U := fun i hi j hj ↦
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩))
  have hboundary_out : ∀ {i j : V}, i ∈ T \ S₁ → j ∈ A i → (i, j) ∉ S ×ˢ S := fun hi _ hp ↦
    (Finset.mem_sdiff.mp hi).2 (hS_S₁ (Finset.mem_product.mp hp).1)
  let E_T : Finset (V × V) := (T ×ˢ T).filter (fun p ↦ p.2 ∈ A p.1)
  have hET_symm : ∀ p ∈ E_T, (p.2, p.1) ∈ E_T := by
    intro p hp
    simp only [E_T, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (hsymm p.1 p.2).mp hp.2⟩
  have hdiff_sdiff : 0 ≤ ∑ p ∈ (T ×ˢ T) \ E_T,
      (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    obtain ⟨hpT, hpnot⟩ := Finset.mem_sdiff.mp hp
    simp only [E_T, Finset.mem_filter] at hpnot
    exact (groupEdgeEnergy_sub_step_lower G ε α x p.1 p.2).2 fun hA ↦ hpnot ⟨hpT, hA⟩
  have hdiff_ET : ∑ p ∈ E_T, (2 * ⟪x p.1 - x p.2, δ p.1 - δ p.2⟫ - ‖δ p.1 - δ p.2‖ ^ 2) ≤
      ∑ p ∈ E_T, (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) :=
    Finset.sum_le_sum fun p hp ↦
      (groupEdgeEnergy_sub_step_lower G ε α x p.1 p.2).1 (Finset.mem_filter.mp hp).2
  have hinner_ET : ∑ p ∈ E_T, 2 * ⟪x p.1 - x p.2, δ p.1 - δ p.2⟫ =
      4 * ∑ p ∈ E_T, ⟪x p.1 - x p.2, δ p.1⟫ := by
    have hswap : ∑ p ∈ E_T, ⟪x p.1 - x p.2, δ p.2⟫ =
        - ∑ p ∈ E_T, ⟪x p.1 - x p.2, δ p.1⟫ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) hET_symm
        (fun p _ q _ h ↦ by cases p; cases q; cases h; rfl)
        (fun q hq ↦ ⟨(q.2, q.1), hET_symm q hq, rfl⟩)
        (fun p _ ↦ ?_)
      have hneg : x p.2 - x p.1 = -(x p.1 - x p.2) := by abel
      dsimp only; rw [hneg, inner_neg_left]; ring
    simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
    ring
  have hET_sigma : ∀ (f : V × V → ℝ),
      ∑ p ∈ E_T, f p = ∑ i ∈ T, ∑ j ∈ T ∩ A i, f (i, j) := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
  have hT_split : ∀ (g : V → ℝ), ∑ i ∈ T, g i = ∑ i ∈ S₁, g i + ∑ i ∈ T \ S₁, g i := fun g ↦ by
    rw [← Finset.sum_sdiff hS₁_T, add_comm]
  have hinner_S₁ : 4 * ∑ i ∈ S₁, (((A i).card : ℝ) + 1) * ‖δ i‖ ^ 2 ≤
      4 * ∑ i ∈ S₁, ∑ j ∈ T ∩ A i, ⟪x i - x j, δ i⟫ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.inter_eq_right.mpr (hA_sub i hi)]
    dsimp only [δ, A, x']
    simpa only [mul_assoc] using (group_step_sum_diff G ε hα x i).1
  have hdiag_bdry : ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, ‖δ i‖ ^ 2 ≤
      ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
    calc ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, ‖δ i‖ ^ 2
        ≤ ∑ i ∈ T \ S₁, ((A i).card : ℝ) * ‖δ i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (sq_nonneg _)
      _ ≤ ∑ i ∈ T \ S₁, ∑ j ∈ A i, groupEdgeEnergy G ε x (i, j) :=
          Finset.sum_le_sum fun i _ ↦ (group_step_sum_diff G ε hα x i).2
      _ = ∑ p ∈ (T \ S₁).sigma A, groupEdgeEnergy G ε x (p.1, p.2) :=
          (Finset.sum_sigma (T \ S₁) A (fun p ↦ groupEdgeEnergy G ε x (p.1, p.2))).symm
      _ = ∑ q ∈ ((T \ S₁).sigma A).image (fun p ↦ (p.1, p.2)), groupEdgeEnergy G ε x q :=
          (Finset.sum_image fun a _ b _ h ↦ by cases a; cases b; cases h; rfl).symm
      _ ≤ ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun p _ _ ↦ groupEdgeEnergy_nonneg G ε x p)
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨hi, hjA⟩ := Finset.mem_sigma.mp hp
          have hiT : p.1 ∈ T := (Finset.mem_sdiff.mp hi).1
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_product.mpr ⟨hT_U hiT, hA_sub_U p.1 hiT hjA⟩, hboundary_out hi hjA⟩
  have hbdry_sum : ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, (groupEdgeEnergy G ε x (i, j) + ‖δ i‖ ^ 2) ≤
      2 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
    have ha : ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, groupEdgeEnergy G ε x (i, j) ≤
        ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
      calc ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, groupEdgeEnergy G ε x (i, j)
          = ∑ p ∈ (T \ S₁).sigma (fun i ↦ T ∩ A i), groupEdgeEnergy G ε x (p.1, p.2) :=
              (Finset.sum_sigma (T \ S₁) (fun i ↦ T ∩ A i)
                (fun p ↦ groupEdgeEnergy G ε x (p.1, p.2))).symm
        _ = ∑ q ∈ ((T \ S₁).sigma (fun i ↦ T ∩ A i)).image (fun p ↦ (p.1, p.2)),
              groupEdgeEnergy G ε x q :=
              (Finset.sum_image fun a _ b _ h ↦ by cases a; cases b; cases h; rfl).symm
        _ ≤ ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun p _ _ ↦ groupEdgeEnergy_nonneg G ε x p)
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hjT, hjA⟩ := Finset.mem_inter.mp hj
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_product.mpr ⟨hT_U (Finset.mem_sdiff.mp hi).1, hT_U hjT⟩,
                  hboundary_out hi hjA⟩
    simp_rw [Finset.sum_add_distrib]; linarith
  have hinner_bdry : - 4 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p ≤
      4 * ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, ⟪x i - x j, δ i⟫ := by
    have h1 : ∀ i ∈ T \ S₁,
        - 2 * ∑ j ∈ T ∩ A i, (groupEdgeEnergy G ε x (i, j) + ‖δ i‖ ^ 2) ≤
          4 * ∑ j ∈ T ∩ A i, ⟪x i - x j, δ i⟫ := by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hG, hdist⟩ := mem_activeGroupNeighbors.mp (Finset.mem_inter.mp hj).2
      have hge : groupEdgeEnergy G ε x (i, j) = ‖x i - x j‖ ^ 2 := by
        rw [groupEdgeEnergy_apply]
        dsimp only
        simp only [hG, ↓reduceIte]
        exact min_eq_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
      rw [hge]
      have hcs : -(‖x i - x j‖ * ‖δ i‖) ≤ ⟪x i - x j, δ i⟫ :=
        neg_le_of_abs_le (abs_real_inner_le_norm (x i - x j) (δ i))
      nlinarith [hcs, sq_nonneg (‖x i - x j‖ - ‖δ i‖)]
    have h3 : - 2 * ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, (groupEdgeEnergy G ε x (i, j) + ‖δ i‖ ^ 2) ≤
        4 * ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, ⟪x i - x j, δ i⟫ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum h1
    linarith
  have hnorm_ET : ∑ p ∈ E_T, ‖δ p.1 - δ p.2‖ ^ 2 ≤
      4 * ∑ i ∈ S₁, ((A i).card : ℝ) * ‖δ i‖ ^ 2 +
        4 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
    have hpair : ∀ p : V × V, ‖δ p.1 - δ p.2‖ ^ 2 ≤ 2 * ‖δ p.1‖ ^ 2 + 2 * ‖δ p.2‖ ^ 2 := fun p ↦ by
      have h0 : 0 ≤ ‖δ p.1 + δ p.2‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real]
      rw [norm_add_sq_real] at h0
      linarith
    have hswap2 : ∑ p ∈ E_T, ‖δ p.2‖ ^ 2 = ∑ p ∈ E_T, ‖δ p.1‖ ^ 2 :=
      Finset.sum_bij (fun p _ ↦ (p.2, p.1)) hET_symm
        (fun p _ q _ h ↦ by cases p; cases q; cases h; rfl)
        (fun q hq ↦ ⟨(q.2, q.1), hET_symm q hq, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdiag_S₁ : ∑ i ∈ S₁, ∑ j ∈ T ∩ A i, ‖δ i‖ ^ 2 =
        ∑ i ∈ S₁, ((A i).card : ℝ) * ‖δ i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.inter_eq_right.mpr (hA_sub i hi), Finset.sum_const, nsmul_eq_mul]
    calc ∑ p ∈ E_T, ‖δ p.1 - δ p.2‖ ^ 2
        ≤ ∑ p ∈ E_T, (2 * ‖δ p.1‖ ^ 2 + 2 * ‖δ p.2‖ ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hpair p
      _ = 4 * ∑ p ∈ E_T, ‖δ p.1‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap2]; ring
      _ = 4 * (∑ i ∈ S₁, ∑ j ∈ T ∩ A i, ‖δ i‖ ^ 2 +
            ∑ i ∈ T \ S₁, ∑ j ∈ T ∩ A i, ‖δ i‖ ^ 2) := by
          rw [hET_sigma (fun p ↦ ‖δ p.1‖ ^ 2), hT_split]
      _ ≤ 4 * ∑ i ∈ S₁, ((A i).card : ℝ) * ‖δ i‖ ^ 2 +
            4 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p := by
          rw [hdiag_S₁]; linarith
  have htotal : ∑ p ∈ T ×ˢ T, (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) =
      ∑ p ∈ E_T, (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) +
        ∑ p ∈ (T ×ˢ T) \ E_T, (groupEdgeEnergy G ε x p - groupEdgeEnergy G ε x' p) := by
    rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
  simp_rw [Finset.sum_sub_distrib] at hdiff_ET htotal hdiff_sdiff ⊢
  rw [hinner_ET, hET_sigma (fun p ↦ ⟪x p.1 - x p.2, δ p.1⟫), hT_split, mul_add] at hdiff_ET
  dsimp only at hdiff_ET
  have hgoal : 4 * ∑ i ∈ S₁, ‖δ i‖ ^ 2 =
      4 * ∑ i ∈ S₁, (((A i).card : ℝ) + 1) * ‖δ i‖ ^ 2 -
        4 * ∑ i ∈ S₁, ((A i).card : ℝ) * ‖δ i‖ ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Repaired one-step group-interaction quadratic energy inequality on any locally finite graph
`G`: when `Summable (groupEdgeEnergy G ε x)` and `∀ i, α i ∈ [0, 1]`, one step
`x' = mixedHKStep G G ε α x` preserves summability of `groupEdgeEnergy`, gives
`Summable (fun i ↦ ‖x i - x' i‖ ^ 2)`, and satisfies
`4 * ∑' i, ‖x i - x' i‖ ^ 2 ≤ ∑' p, groupEdgeEnergy G ε x p - ∑' p, groupEdgeEnergy G ε x' p`. -/
theorem countableGroupEnergy_step {G : SimpleGraph V} [G.LocallyFinite] (ε : ℝ)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) {x : V → E}
    (hx : Summable (groupEdgeEnergy G ε x)) :
    let x' := mixedHKStep G G ε α x
    Summable (groupEdgeEnergy G ε x') ∧
      Summable (fun i : V ↦ ‖x i - x' i‖ ^ 2) ∧
      4 * ∑' i : V, ‖x i - x' i‖ ^ 2 ≤
        ∑' p : V × V, groupEdgeEnergy G ε x p - ∑' p : V × V, groupEdgeEnergy G ε x' p := by
  classical
  intro x'
  let A := activeGroupNeighbors G ε x
  let Z0 : ℝ := ∑' p : V × V, groupEdgeEnergy G ε x p
  have hZ0_nonneg : 0 ≤ Z0 := tsum_nonneg fun p ↦ groupEdgeEnergy_nonneg G ε x p
  have hsum_x' : Summable (groupEdgeEnergy G ε x') := by
    refine summable_of_sum_le (c := 9 * Z0) (fun p ↦ groupEdgeEnergy_nonneg G ε x' p) fun F ↦ ?_
    let S : Finset V := F.image Prod.fst ∪ F.image Prod.snd
    let S₁ := S ∪ S.biUnion A
    let T := S₁ ∪ S₁.biUnion A
    let U := T ∪ T.biUnion A
    have hFT : F ⊆ T ×ˢ T := by
      intro p hp
      have h1 : p.1 ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem Prod.fst hp))
      have h2 : p.2 ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem Prod.snd hp))
      have hST : S ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
      exact Finset.mem_product.mpr ⟨hST h1, hST h2⟩
    have hbox := countableGroup_box_bound (G := G) ε hα x S
    dsimp only at hbox
    rw [Finset.sum_sub_distrib] at hbox
    have h1 : ∑ p ∈ F, groupEdgeEnergy G ε x' p ≤ ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε x' p :=
      Finset.sum_le_sum_of_subset_of_nonneg hFT fun p _ _ ↦ groupEdgeEnergy_nonneg G ε x' p
    have h2 : ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε x p ≤ Z0 :=
      hx.sum_le_tsum (T ×ˢ T) fun p _ ↦ groupEdgeEnergy_nonneg G ε x p
    have h3 : ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p ≤ Z0 :=
      hx.sum_le_tsum _ fun p _ ↦ groupEdgeEnergy_nonneg G ε x p
    have h4 : 0 ≤ 4 * ∑ i ∈ S₁, ‖x i - x' i‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hsum_diff : Summable (fun i : V ↦ ‖x i - x' i‖ ^ 2) := by
    refine summable_of_sum_le (c := Z0) (fun _ ↦ sq_nonneg _) fun S ↦ ?_
    calc ∑ i ∈ S, ‖x i - x' i‖ ^ 2
        ≤ ∑ i ∈ S, ∑ j ∈ A i, groupEdgeEnergy G ε x (i, j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases (A i).eq_empty_or_nonempty with hemp | hne
          · have hN : hkUpdateNeighbors G G ε x i = {i} := by
              ext j
              simp only [mem_hkUpdateNeighbors_group, hkProfileGraph_adj, Finset.mem_singleton]
              refine ⟨fun h ↦ h.elim id fun h' ↦ ?_, fun h ↦ Or.inl h⟩
              have hj : j ∈ A i := mem_activeGroupNeighbors.mpr h'
              rw [hemp] at hj; exact False.elim (Finset.notMem_empty j hj)
            dsimp [x']
            rw [mixedHKStep_apply_of_hkUpdateNeighbors_eq_singleton hN, sub_self, norm_zero, sq,
              mul_zero]
            exact Finset.sum_nonneg fun _ _ ↦ groupEdgeEnergy_nonneg _ _ _ _
          · have hd1 : (1 : ℝ) ≤ ((A i).card : ℝ) :=
              Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
            have hstep_i := group_step_sum_diff G ε hα x i
            dsimp only at hstep_i
            have hle : ((A i).card : ℝ) * ‖x i - x' i‖ ^ 2 ≤
                ∑ j ∈ A i, groupEdgeEnergy G ε x (i, j) := hstep_i.2
            nlinarith [sq_nonneg ‖x i - x' i‖]
      _ = ∑ p ∈ S.sigma A, groupEdgeEnergy G ε x (p.1, p.2) :=
          (Finset.sum_sigma S A (fun p ↦ groupEdgeEnergy G ε x (p.1, p.2))).symm
      _ = ∑ q ∈ (S.sigma A).image (fun p ↦ (p.1, p.2)), groupEdgeEnergy G ε x q :=
          (Finset.sum_image fun a _ b _ h ↦ by cases a; cases b; cases h; rfl).symm
      _ ≤ Z0 := hx.sum_le_tsum _ fun q _ ↦ groupEdgeEnergy_nonneg G ε x q
  refine ⟨hsum_x', hsum_diff, ?_⟩
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  dsimp only [x']
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_diff.hasSum (η / 16) (by linarith)
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hx.hasSum (η / 32) (by linarith)
  obtain ⟨F₃, hF₃⟩ := Metric.tendsto_atTop.mp hsum_x'.hasSum (η / 32) (by linarith)
  let F₂₃ := F₂ ∪ F₃
  let S : Finset V := F₁ ∪ F₂₃.image Prod.fst ∪ F₂₃.image Prod.snd
  let S₁ := S ∪ S.biUnion A
  let T := S₁ ∪ S₁.biUnion A
  let U := T ∪ T.biUnion A
  have hF₁_S₁ : F₁ ⊆ S₁ :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hF₂₃_SS : F₂₃ ⊆ S ×ˢ S := by
    intro p hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image_of_mem Prod.fst hp))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem Prod.snd hp))
  have hF₂_SS : F₂ ⊆ S ×ˢ S := Finset.subset_union_left.trans hF₂₃_SS
  have hF₃_TT : F₃ ⊆ T ×ˢ T :=
    (Finset.subset_union_right.trans hF₂₃_SS).trans
      (Finset.product_subset_product
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_left.trans Finset.subset_union_left))
  have hbox : 4 * ∑ i ∈ S₁, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 -
      8 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p ≤
    ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε x p -
      ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p := by
    have h0 := countableGroup_box_bound (G := G) ε hα x S
    dsimp only at h0
    rw [Finset.sum_sub_distrib] at h0
    convert h0 using 2
  have h1 : 4 * ∑' i : V, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 - η / 4 <
      4 * ∑ i ∈ S₁, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 := by
    have hd := abs_sub_lt_iff.mp (hF₁ F₁ Finset.Subset.rfl)
    have hsub : ∑ i ∈ F₁, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 ≤
        ∑ i ∈ S₁, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hF₁_S₁ fun _ _ _ ↦ sq_nonneg _
    linarith [hd.2]
  have htail : ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p < η / 32 := by
    have hd := abs_sub_lt_iff.mp (hF₂ F₂ Finset.Subset.rfl)
    have hsub : ∑ p ∈ F₂, groupEdgeEnergy G ε x p ≤ ∑ p ∈ S ×ˢ S, groupEdgeEnergy G ε x p :=
      Finset.sum_le_sum_of_subset_of_nonneg hF₂_SS fun p _ _ ↦ groupEdgeEnergy_nonneg G ε x p
    have hle : ∑ p ∈ S ×ˢ S, groupEdgeEnergy G ε x p +
        ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p ≤ Z0 := by
      rw [add_comm, Finset.sum_sdiff (Finset.product_subset_product
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
      exact hx.sum_le_tsum (U ×ˢ U) fun p _ ↦ groupEdgeEnergy_nonneg G ε x p
    linarith [hd.2]
  have h3' : ∑' p : V × V, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p - η / 32 <
      ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p := by
    have hd := abs_sub_lt_iff.mp (hF₃ F₃ Finset.Subset.rfl)
    have hsub : ∑ p ∈ F₃, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p ≤
        ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p :=
      Finset.sum_le_sum_of_subset_of_nonneg hF₃_TT fun p _ _ ↦ groupEdgeEnergy_nonneg G ε _ p
    linarith [hd.2]
  calc 4 * ∑' i : V, ‖x i - mixedHKStep G G ε α x i‖ ^ 2
      < 4 * ∑ i ∈ S₁, ‖x i - mixedHKStep G G ε α x i‖ ^ 2 + η / 4 := by linarith [h1]
    _ ≤ (∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε x p -
          ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p) +
          8 * ∑ p ∈ (U ×ˢ U) \ (S ×ˢ S), groupEdgeEnergy G ε x p + η / 4 := by linarith [hbox]
    _ < (∑' p : V × V, groupEdgeEnergy G ε x p -
          ∑' p : V × V, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p) +
          η / 32 + 8 * (η / 32) + η / 4 := by
        have h2' : ∑ p ∈ T ×ˢ T, groupEdgeEnergy G ε x p ≤
            ∑' p : V × V, groupEdgeEnergy G ε x p :=
          hx.sum_le_tsum (T ×ˢ T) fun p _ ↦ groupEdgeEnergy_nonneg G ε x p
        linarith [htail, h2', h3']
    _ < ∑' p : V × V, groupEdgeEnergy G ε x p -
          ∑' p : V × V, groupEdgeEnergy G ε (mixedHKStep G G ε α x) p + η := by linarith

/-- Finite-graph group-interaction quadratic energy dissipation: for `G : SimpleGraph (Fin n)` and
`∀ i, α i ∈ [0, 1]`, one step `x' = mixedHKStep G G ε α x` satisfies
`4 * ∑ i, ‖x i - x' i‖ ^ 2 ≤ finiteGroupEnergy G ε x - finiteGroupEnergy G ε x'`. -/
theorem finiteGroupEnergy_sub_step_ge {n : ℕ} (G : SimpleGraph (Fin n))
    [G.LocallyFinite] (ε : ℝ) {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → E) :
    let x' := mixedHKStep G G ε α x
    4 * ∑ i : Fin n, ‖x i - x' i‖ ^ 2 ≤ finiteGroupEnergy G ε x - finiteGroupEnergy G ε x' := by
  classical
  intro x'
  obtain ⟨-, -, hstep⟩ := countableGroupEnergy_step (E := E) (G := G) ε hα
    (hasSum_fintype _).summable
  rw [tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
    at hstep
  have hrewrite : finiteGroupEnergy G ε x - finiteGroupEnergy G ε x' =
      ∑ i : Fin n, ∑ j : Fin n,
        groupEdgeEnergy G ε x (i, j) - ∑ i : Fin n, ∑ j : Fin n, groupEdgeEnergy G ε x' (i, j) := by
    rw [finiteGroupEnergy_apply, finiteGroupEnergy_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [groupEdgeEnergy_apply, groupEdgeEnergy_apply]
    by_cases hG : G.Adj i j <;> simp [hG]
  linarith

/-- Nonnegative quadratic energy Lyapunov sequence `Z(t) = ∑' p, groupEdgeEnergy G ε (x t) p`
along a group-interaction `mixedHKTrajectory` on any locally finite graph `G`. -/
theorem countableGroupEnergy_lyapunov {G : SimpleGraph V} [G.LocallyFinite] (ε : ℝ)
    {α : ℕ → V → ℝ} (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hx₀ : Summable (groupEdgeEnergy G ε x₀)) :
    let x := mixedHKTrajectory G (fun _ ↦ G) ε α x₀
    let Z : ℕ → ℝ := fun t ↦ ∑' p : V × V, groupEdgeEnergy G ε (x t) p
    (∀ t, Summable (groupEdgeEnergy G ε (x t))) ∧
      (∀ t, Summable (fun i : V ↦ ‖x t i - x (t + 1) i‖ ^ 2)) ∧
      (∀ t, 0 ≤ Z t) ∧
      (∀ t, Z (t + 1) + 4 * ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤ Z t) := by
  intro x Z
  have hsum : ∀ t, Summable (groupEdgeEnergy G ε (x t)) := fun t ↦ by
    induction t with
    | zero => simpa [x] using hx₀
    | succ t ih =>
      rw [show x (t + 1) = mixedHKStep G G ε (α t) (x t) from
        mixedHKTrajectory_succ G (fun _ ↦ G) ε α x₀ t]
      exact (countableGroupEnergy_step ε (hα t) ih).1
  refine ⟨hsum, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [show x (t + 1) = mixedHKStep G G ε (α t) (x t) from
      mixedHKTrajectory_succ G (fun _ ↦ G) ε α x₀ t]
    exact (countableGroupEnergy_step ε (hα t) (hsum t)).2.1
  · exact tsum_nonneg fun p ↦ groupEdgeEnergy_nonneg G ε (x t) p
  · dsimp only [Z]
    rw [show x (t + 1) = mixedHKStep G G ε (α t) (x t) from
      mixedHKTrajectory_succ G (fun _ ↦ G) ε α x₀ t]
    linarith [(countableGroupEnergy_step ε (hα t) (hsum t)).2.2]

/-- Repaired Lemma `\label{Differences}` for group interaction: when `groupEdgeEnergy G ε x₀` is
summable over `V × V` and `∀ t i, α t i ∈ [0, 1]`, `∑' i, ‖x t i - x (t + 1) i‖ ^ 2` is summable in
`t : ℕ` and `x t i - x (t + 1) i → 0` as `t → ∞` for every `i : V`. -/
theorem tendsto_mixedHKTrajectory_sub_succ_group {G : SimpleGraph V} [G.LocallyFinite] (ε : ℝ)
    {α : ℕ → V → ℝ} (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1) {x₀ : V → E}
    (hx₀ : Summable (groupEdgeEnergy G ε x₀)) :
    let x := mixedHKTrajectory G (fun _ ↦ G) ε α x₀
    Summable (fun t : ℕ ↦ ∑' i : V, ‖x t i - x (t + 1) i‖ ^ 2) ∧
      ∀ i : V, Filter.Tendsto (fun t : ℕ ↦ x t i - x (t + 1) i) Filter.atTop (nhds 0) := by
  intro x
  obtain ⟨_, hsum_step, hZ0, hstep⟩ := countableGroupEnergy_lyapunov ε hα hx₀
  exact summable_and_tendsto_zero_of_lyapunov x _ hZ0 hstep hsum_step

end CountableEnergyDecay

end Papers.arxiv_2408_03713
