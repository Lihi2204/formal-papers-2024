module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.Discretizations1D
public import Papers.arxiv_2402_03314.QuadraticBubbles1D

/-!
# Upwinding Petrov–Galerkin Bubble Discretization

Formalization of Section 4.3 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».spls_iff_pgModel`: continuous SPLS reduction to `b(v, u) = (f, v)`.
* `Papers.«arxiv-2402.03314».pgBubblePart`, `Papers.«arxiv-2402.03314».pgBasis`,
  `Papers.«arxiv-2402.03314».finrank_pgTestSpace`,
  `Papers.«arxiv-2402.03314».pgTestSpace_le_p2TestSpace`, and
  `Papers.«arxiv-2402.03314».pgLiftEquiv`: bubble test-space splitting `v_h = w_h + B_h`,
  dimension `n - 1`, inclusion `V_h ≤ C^0-P^2`, and linear isomorphism `M_h ≃ₗ[ℝ] V_h` scaling
  `|·|` by `√(19 / 3)` (`\label{eq:vhwh}`).
* `Papers.«arxiv-2402.03314».cdBilin_pgExpand`,
  `Papers.«arxiv-2402.03314».pgDiscretization_iff_reformulated`,
  `Papers.«arxiv-2402.03314».pgLoadVec`,
  `Papers.«arxiv-2402.03314».pgDiscretization_iff_linearSystem`, and
  `Papers.«arxiv-2402.03314».existsUnique_pgDiscretization`: artificial diffusion `2h / 3`,
  variational reformulation on `M_h`, repaired tridiagonal system, and unique solvability.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Upwinding Petrov–Galerkin (`\label{PG4model}`, `\label{PG4model-h}`, `\label{eq:upBh}`,
  `\label{eq:upBph}`, `\label{eq:bPG}`, `\label{PG4model-hR}`, `\label{eq:vhwh}`,
  `\label{1d-PG-ls}`, `L858–970`): `spls_iff_pgModel`, `pgBubblePart`, `sum_smul_pgTestBasisVec`,
  `convectionInner_p1_pgBubblePart`, `dirichletInner_p1_pgBubblePart_eq_zero`, `cdBilin_pgExpand`,
  `dirichletSeminorm_pgExpand_sq`, `pgLiftEquiv`, `pgDiscretization_iff_reformulated`,
  `pgLoadVec`, `pgDiscretization_iff_linearSystem`, `existsUnique_pgDiscretization`.

## Formalization notes

* `\label{1d-PG-ls}` (`L960–962`): the stiffness factor `(ε / h + 2h / 3)` contains an extra factor
  of `h`; since `(u'_h, φ'_j) = h⁻¹ (S U)_j`, `\eqref{PG4model-hR}` yields `(ε / h + 2 / 3) S + C`
  (`pgDiscretization_iff_linearSystem`; counterexample in `Papers/arxiv-2402.03314/Errata.lean`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

/-! ### Private Measure-Theory and Nodal Helpers -/

private lemma cell_Ioo_subset_unit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Ioo (meshNode n j.1) (meshNode n (j.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := j.1) (by omega)).1 hx.1,
    lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := j.1 + 1) (by omega)).2⟩

private lemma intervalIntegrable_l2_mul (f g : L2Unit) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h : Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [RCLike.inner_apply, mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f g
  exact h

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_congr_ae_cell {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {f g : ℝ → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) → f x = g x) :
    ∫ x in meshNode n k.1..meshNode n (k.1 + 1), f x =
      ∫ x in meshNode n k.1..meshNode n (k.1 + 1), g x := by
  have hle : meshNode n k.1 ≤ meshNode n (k.1 + 1) := meshNode_mono n (Nat.le_succ k.1)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n k.1) (meshNode n (k.1 + 1))), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hxk
  exact hx (cell_Ioo_subset_unit hn k hxk) hxk

private lemma coeFn_sum_smul_l2Unit {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → L2Unit) :
    ((∑ i ∈ s, c i • g i : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i ∈ s, c i * g i x := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [ih, Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i),
      Lp.coeFn_smul (c a) (g a)] with x hih hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]

private lemma nodalPad_zero_vec (n k : ℕ) : nodalPad n 0 k = 0 := by
  rw [nodalPad_def]; split_ifs <;> rfl

private lemma nodalPad_add_vec (n : ℕ) (α β : Fin (n - 1) → ℝ) (k : ℕ) :
    nodalPad n (α + β) k = nodalPad n α k + nodalPad n β k := by
  rw [nodalPad_def, nodalPad_def, nodalPad_def]; split_ifs <;> simp

private lemma nodalPad_smul_vec (n : ℕ) (r : ℝ) (β : Fin (n - 1) → ℝ) (k : ℕ) :
    nodalPad n (r • β) k = r * nodalPad n β k := by
  rw [nodalPad_def, nodalPad_def]; split_ifs <;> simp

/-! ### Section 4.3: Upwinding Petrov–Galerkin Discretization (`\label{ssec:PGbubbles}`) -/

/-- Continuous SPLS reduction to the Petrov–Galerkin problem `\eqref{PG4model}` (`L861–866`):
for `ε > 0`, `(w, u)` solves `\eqref{SPLS4model2}` iff `w = 0` and `u` solves `b(v, u) = (f, v)`. -/
theorem spls_iff_pgModel {ε : ℝ} (hε : 0 < ε) (f : L2Unit) (w u : H10Unit) :
    ((∀ v : H10Unit, dirichletInner w v + cdBilin ε v u = rhsFunctional f v) ∧
      (∀ q : H10Unit, cdBilin ε w q = 0)) ↔
      w = 0 ∧ ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v := by
  constructor
  · rintro ⟨h1, h2⟩
    have hw0 : w = 0 := by
      have hself := h2 w
      rw [cdBilin_self] at hself
      have hds0 : dirichletSeminorm w ^ 2 = 0 := by nlinarith [sq_nonneg (dirichletSeminorm w)]
      have hnorm := norm_sq_le_two_mul_dirichletSeminorm_sq w
      change ‖(w : H1Unit)‖ ^ 2 ≤ 2 * dirichletSeminorm w ^ 2 at hnorm
      exact Subtype.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg (w : H1Unit)]))
    exact ⟨hw0, fun v ↦ by simpa [hw0] using h1 v⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨fun v ↦ by simpa using hu v, fun q ↦ by simp⟩

/-- Bubble part `B_h = ∑_{i=0}^{n-1} (β_{i+1} - β_i) B_i` of a PG test function (`L896`). -/
def pgBubblePart (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) : H10Unit :=
  ∑ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i

theorem pgBubblePart_def (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) :
    pgBubblePart n hn β =
      ∑ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i := by
  rfl

@[simp]
theorem pgBubblePart_zero (n : ℕ) (hn : 1 ≤ n) : pgBubblePart n hn 0 = 0 := by
  simp [pgBubblePart_def, nodalPad_zero_vec]

/-- Additivity of `pgBubblePart` in the coefficient vector. -/
theorem pgBubblePart_add (n : ℕ) (hn : 1 ≤ n) (α β : Fin (n - 1) → ℝ) :
    pgBubblePart n hn (α + β) = pgBubblePart n hn α + pgBubblePart n hn β := by
  rw [pgBubblePart_def, pgBubblePart_def, pgBubblePart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodalPad_add_vec, nodalPad_add_vec, ← add_smul]
  congr 1; ring

/-- Homogeneity of `pgBubblePart` under scalar multiplication. -/
theorem pgBubblePart_smul (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (β : Fin (n - 1) → ℝ) :
    pgBubblePart n hn (r • β) = r • pgBubblePart n hn β := by
  rw [pgBubblePart_def, pgBubblePart_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodalPad_smul_vec, nodalPad_smul_vec, ← mul_sub, ← mul_smul]

/-- Telescoping decomposition `∑_{j=1}^{n-1} β_j (φ_j + B_j - B_{j+1}) = w_h + B_h` (`L892–900`). -/
theorem sum_smul_pgTestBasisVec (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) :
    ∑ j : Fin (n - 1), β j • pgTestBasisVec n hn j =
      p1Expand n hn β + pgBubblePart n hn β := by
  have hsplit : ∀ j : Fin (n - 1),
      β j • pgTestBasisVec n hn j =
        β j • hatH10 n hn j +
          (β j • bubbleH10 n hn ⟨j.1, by omega⟩ - β j • bubbleH10 n hn ⟨j.1 + 1, by omega⟩) :=
    fun j ↦ by rw [pgTestBasisVec_def, smul_sub, smul_add, add_sub_assoc]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← p1Expand_def]
  congr 1
  rw [Finset.sum_sub_distrib, pgBubblePart_def]
  have hsub : ∀ i : Fin n,
      (nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i =
        nodalPad n β (i.1 + 1) • bubbleH10 n hn i - nodalPad n β i.1 • bubbleH10 n hn i := fun i ↦
    sub_smul _ _ _
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib]
  rcases eq_or_lt_of_le hn with rfl | _
  · simp
  · have hn_eq : n = (n - 1) + 1 := by omega
    let g1 : ℕ → H10Unit := fun k ↦
      if hk : k < n then nodalPad n β (k + 1) • bubbleH10 n hn ⟨k, hk⟩ else 0
    let g2 : ℕ → H10Unit := fun k ↦
      if hk : k < n then nodalPad n β k • bubbleH10 n hn ⟨k, hk⟩ else 0
    have hs1 : (∑ i : Fin n, nodalPad n β (i.1 + 1) • bubbleH10 n hn i) =
        ∑ j : Fin (n - 1), β j • bubbleH10 n hn ⟨j.1, by omega⟩ := by
      have hl : (∑ i : Fin n, nodalPad n β (i.1 + 1) • bubbleH10 n hn i) =
          ∑ k ∈ Finset.range n, g1 k := by
        rw [← Fin.sum_univ_eq_sum_range g1]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [g1, i.2]
      have hm : (∑ j : Fin (n - 1), β j • bubbleH10 n hn ⟨j.1, by omega⟩) =
          ∑ k ∈ Finset.range (n - 1), g1 k := by
        rw [← Fin.sum_univ_eq_sum_range g1]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [g1, show j.1 < n by omega, nodalPad_interior]
      have hlast : g1 (n - 1) = 0 := by
        simp [g1, show n - 1 < n by omega, show n - 1 + 1 = n by omega, nodalPad_self_index hn]
      rw [hl, hm]
      conv_lhs => rw [hn_eq, Finset.sum_range_succ, hlast, add_zero]
    have hs2 : (∑ i : Fin n, nodalPad n β i.1 • bubbleH10 n hn i) =
        ∑ j : Fin (n - 1), β j • bubbleH10 n hn ⟨j.1 + 1, by omega⟩ := by
      have hl : (∑ i : Fin n, nodalPad n β i.1 • bubbleH10 n hn i) =
          ∑ k ∈ Finset.range n, g2 k := by
        rw [← Fin.sum_univ_eq_sum_range g2]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [g2, i.2]
      have hm : (∑ j : Fin (n - 1), β j • bubbleH10 n hn ⟨j.1 + 1, by omega⟩) =
          ∑ k ∈ Finset.range (n - 1), g2 (k + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g2 (k + 1))]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [g2, show j.1 + 1 < n by omega, nodalPad_interior]
      have hfirst : g2 0 = 0 := by
        simp [g2, show 0 < n by omega, nodalPad_zero_index]
      rw [hl, hm]
      conv_lhs => rw [hn_eq, Finset.sum_range_succ', hfirst, add_zero]
    rw [hs1, hs2]

/-- Orthogonality `(u'_h, B'_i) = 0` for `u_h ∈ M_h` (`\label{eq:upBph}`, `L926`). -/
theorem dirichletInner_p1_bubbleH10_eq_zero {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) (i : Fin n) :
    dirichletInner u_h (bubbleH10 n hn i) = 0 := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_h with ⟨c, rfl⟩
  rw [dirichletInner_symm, dirichletInner_p1Expand_right]
  refine Finset.sum_eq_zero fun k _ ↦ by simp

/-- Orthogonality `(u'_h, B'_h) = 0` for `u_h ∈ M_h` (`\label{eq:upBph}`, `L929`). -/
theorem dirichletInner_p1_pgBubblePart_eq_zero {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) (β : Fin (n - 1) → ℝ) :
    dirichletInner u_h (pgBubblePart n hn β) = 0 := by
  rw [pgBubblePart_def, dirichletInner_sum_right]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [dirichletInner_smul_right, dirichletInner_p1_bubbleH10_eq_zero hu_h i, mul_zero]

/-- Artificial diffusion from bubble testing: `(u'_h, B_h) = (2h / 3) a₀(u_h, w_h)`
(`\label{eq:upBh}`, `L916–921`). -/
theorem convectionInner_p1_pgBubblePart {n : ℕ} {hn : 1 ≤ n} {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) (β : Fin (n - 1) → ℝ) :
    convectionInner u_h (pgBubblePart n hn β) =
      (2 * meshStep n / 3) * dirichletInner u_h (p1Expand n hn β) := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_h with ⟨α, rfl⟩
  rw [pgBubblePart_def, convectionInner_sum_right]
  have hterm : ∀ i : Fin n,
      convectionInner (p1Expand n hn α)
          ((nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i) =
        (2 * meshStep n / 3) *
          (p1CellSlope n β i *
            (contRep (p1Expand n hn α) (meshNodeIcc n hn (i.1 + 1) (by omega)) -
              contRep (p1Expand n hn α) (meshNodeIcc n hn i.1 (by omega)))) := fun i ↦ by
    rw [convectionInner_smul_right, convectionInner_eq_integral]
    have hint_prod := intervalIntegrable_l2_mul
      (TauCeti.W1p.gradient (p1Expand n hn α : H1Unit))
      (TauCeti.W1p.value (bubbleH10 n hn i : H1Unit))
    rw [intervalIntegral_zero_one_eq_sum_cells hint_prod n hn]
    have hcell : ∀ k : Fin n,
        ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
          TauCeti.W1p.gradient (p1Expand n hn α : H1Unit) x *
            TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x =
          p1CellSlope n α k *
            ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
              TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x := fun k ↦ by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_congr_ae_cell hn k ?_
      filter_upwards [gradient_p1Expand_ae n hn α] with x hx hxk
      rw [hx k hxk]
    simp_rw [hcell, integral_bubbleH10_cell]
    have hsum_i : (∑ k : Fin n,
        p1CellSlope n α k * (if i = k then 2 * meshStep n / 3 else 0)) =
        p1CellSlope n α i * (2 * meshStep n / 3) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum_i, contRep_p1Expand_meshNode n hn α (by omega),
      contRep_p1Expand_meshNode n hn α (by omega), p1CellSlope_def, p1CellSlope_def, meshStep_def]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  simp_rw [hterm, ← Finset.mul_sum, ← dirichletInner_p1Expand_right]

/-- PG bilinear form identity `b(w_h + B_h, u_h) = (ε + 2h / 3) a₀(u_h, w_h) + (u'_h, w_h)`
(`\label{eq:bPG}`, `L932–934`). -/
theorem cdBilin_pgExpand {n : ℕ} {hn : 1 ≤ n} (ε : ℝ) {u_h : H10Unit}
    (hu_h : u_h ∈ p1TrialSpace n hn) (β : Fin (n - 1) → ℝ) :
    cdBilin ε (p1Expand n hn β + pgBubblePart n hn β) u_h =
      (ε + 2 * meshStep n / 3) * dirichletInner u_h (p1Expand n hn β) +
        convectionInner u_h (p1Expand n hn β) := by
  rw [cdBilin_apply, dirichletInner_add_right, convectionInner_add_right,
    dirichletInner_p1_pgBubblePart_eq_zero hu_h β, add_zero,
    convectionInner_p1_pgBubblePart hu_h β]
  ring

/-- `H¹₀` norm scaling `|w_h + B_h|² = (19 / 3) |w_h|²` (`\label{eq:vhwh}`, `L945–958`). -/
theorem dirichletSeminorm_pgExpand_sq (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) :
    dirichletSeminorm (p1Expand n hn β + pgBubblePart n hn β) ^ 2 =
      (19 / 3 : ℝ) * dirichletSeminorm (p1Expand n hn β) ^ 2 := by
  have hw_mem : p1Expand n hn β ∈ p1TrialSpace n hn := p1Expand_mem n hn β
  have hB : dirichletInner (pgBubblePart n hn β) (pgBubblePart n hn β) =
      (16 / 3 : ℝ) * dirichletSeminorm (p1Expand n hn β) ^ 2 := by
    rw [pgBubblePart_def, dirichletInner_sum_left]
    have hterm : ∀ i : Fin n,
        dirichletInner ((nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i)
            (∑ j : Fin n, (nodalPad n β (j.1 + 1) - nodalPad n β j.1) • bubbleH10 n hn j) =
          (16 / 3 : ℝ) *
            (p1CellSlope n β i *
              (contRep (p1Expand n hn β) (meshNodeIcc n hn (i.1 + 1) (by omega)) -
                contRep (p1Expand n hn β) (meshNodeIcc n hn i.1 (by omega)))) := fun i ↦ by
      rw [dirichletInner_smul_left, dirichletInner_sum_right]
      have hjterm : ∀ j : Fin n,
          dirichletInner (bubbleH10 n hn i)
              ((nodalPad n β (j.1 + 1) - nodalPad n β j.1) • bubbleH10 n hn j) =
            if i = j then
              (nodalPad n β (i.1 + 1) - nodalPad n β i.1) * (16 / (3 * meshStep n))
            else 0 := fun j ↦ by
        rw [dirichletInner_smul_right, dirichletInner_bubbleH10]
        split_ifs with hij
        · subst hij; ring
        · rw [mul_zero]
      simp_rw [hjterm]
      rw [Finset.sum_ite_eq, ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ i) h,
        contRep_p1Expand_meshNode n hn β (by omega), contRep_p1Expand_meshNode n hn β (by omega),
        p1CellSlope_def, meshStep_def]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    simp_rw [hterm, ← Finset.mul_sum, ← dirichletInner_p1Expand_right, dirichletInner_self_eq_sq]
  rw [← dirichletInner_self_eq_sq, dirichletInner_add_left, dirichletInner_add_right,
    dirichletInner_add_right, dirichletInner_p1_pgBubblePart_eq_zero hw_mem β,
    dirichletInner_symm (pgBubblePart n hn β) (p1Expand n hn β),
    dirichletInner_p1_pgBubblePart_eq_zero hw_mem β,
    dirichletInner_self_eq_sq, hB]
  ring

/-- Every `v_h ∈ pgTestSpace n hn` is of the form `p1Expand n hn β + pgBubblePart n hn β`. -/
theorem mem_pgTestSpace_iff_exists_pgExpand {n : ℕ} {hn : 1 ≤ n} {v_h : H10Unit} :
    v_h ∈ pgTestSpace n hn ↔
      ∃ β : Fin (n - 1) → ℝ, v_h = p1Expand n hn β + pgBubblePart n hn β := by
  constructor
  · intro hv
    rw [pgTestSpace_def, Finsupp.mem_span_range_iff_exists_finsupp] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨fun j ↦ c j, ?_⟩
    rw [← sum_smul_pgTestBasisVec]
    simp [Finsupp.sum_fintype]
  · rintro ⟨β, rfl⟩
    rw [← sum_smul_pgTestBasisVec, pgTestSpace_def]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Uniqueness of nodal representation for `p1Expand n hn β + pgBubblePart n hn β`. -/
theorem contRep_pgExpand_interior (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    contRep (p1Expand n hn β + pgBubblePart n hn β) (meshNodeIcc n hn (j.1 + 1) (by omega)) =
      β j := by
  rw [contRep_add_apply, contRep_p1Expand_interior, pgBubblePart_def]
  have hb0 : ∀ s : Finset (Fin n),
      contRep (∑ i ∈ s, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) • bubbleH10 n hn i)
        (meshNodeIcc n hn (j.1 + 1) (by omega)) = 0 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, contRep_add_apply, contRep_smul_apply,
        contRep_bubbleH10_meshNode, mul_zero, zero_add, ih]
  rw [hb0 Finset.univ, add_zero]

/-- Linear independence of the upwinding PG test basis `{φ_j + B_j - B_{j+1}}` (`L874–876`). -/
theorem linearIndependent_pgTestBasisVec (n : ℕ) (hn : 1 ≤ n) :
    LinearIndependent ℝ (pgTestBasisVec n hn) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ j
  rw [sum_smul_pgTestBasisVec] at hβ
  have h0 := congrArg (fun v ↦ contRep v (meshNodeIcc n hn (j.1 + 1) (by omega))) hβ
  rw [contRep_pgExpand_interior, contRep_zero_apply] at h0
  exact h0

/-- The upwinding Petrov–Galerkin basis of `pgTestSpace n hn` (`L874–876`). -/
def pgBasis (n : ℕ) (hn : 1 ≤ n) : Module.Basis (Fin (n - 1)) ℝ (pgTestSpace n hn) :=
  (Module.Basis.span (linearIndependent_pgTestBasisVec n hn)).map
    (LinearEquiv.ofEq _ _ (pgTestSpace_def n hn).symm)

theorem pgBasis_def (n : ℕ) (hn : 1 ≤ n) :
    pgBasis n hn = (Module.Basis.span (linearIndependent_pgTestBasisVec n hn)).map
      (LinearEquiv.ofEq _ _ (pgTestSpace_def n hn).symm) := by
  rfl

@[simp]
theorem pgBasis_coe (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    (pgBasis n hn j : H10Unit) = pgTestBasisVec n hn j := by
  simp [pgBasis, Module.Basis.span_apply]

/-- Dimension formula `dim V_h = n - 1` (`L876`). -/
theorem finrank_pgTestSpace (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (pgTestSpace n hn) = n - 1 := by
  rw [Module.finrank_eq_card_basis (pgBasis n hn), Fintype.card_fin]

/-- Inclusion `V_h ⊆ C^0-P^2` (`L876`). -/
theorem pgTestSpace_le_p2TestSpace (n : ℕ) (hn : 1 ≤ n) :
    pgTestSpace n hn ≤ p2TestSpace n hn := by
  rw [pgTestSpace_def, p2TestSpace_def, p1TrialSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [pgTestBasisVec_def]
  have h1 : hatH10 n hn j ∈ Submodule.span ℝ (Set.range (hatH10 n hn)) :=
    Submodule.subset_span ⟨j, rfl⟩
  have h2 : bubbleH10 n hn ⟨j.1, by omega⟩ ∈ Submodule.span ℝ (Set.range (bubbleH10 n hn)) :=
    Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩
  have h3 : bubbleH10 n hn ⟨j.1 + 1, by omega⟩ ∈
      Submodule.span ℝ (Set.range (bubbleH10 n hn)) :=
    Submodule.subset_span ⟨⟨j.1 + 1, by omega⟩, rfl⟩
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))
    (Submodule.mem_sup_right h3)

/-- Canonical linear isomorphism `M_h ≃ₗ[ℝ] V_h` sending `w_h = ∑ β_j φ_j` to
`w_h + B_h = ∑ β_j (φ_j + B_j - B_{j+1})` (`L876`, `L892–900`, `L957`). -/
def pgLiftEquiv (n : ℕ) (hn : 1 ≤ n) : p1TrialSpace n hn ≃ₗ[ℝ] pgTestSpace n hn :=
  (p1Basis n hn).equiv (pgBasis n hn) (Equiv.refl (Fin (n - 1)))

theorem pgLiftEquiv_def (n : ℕ) (hn : 1 ≤ n) :
    pgLiftEquiv n hn = (p1Basis n hn).equiv (pgBasis n hn) (Equiv.refl (Fin (n - 1))) := by
  rfl

@[simp]
theorem pgLiftEquiv_apply (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    pgLiftEquiv n hn (p1Basis n hn j) = pgBasis n hn j := by
  rw [pgLiftEquiv_def, Module.Basis.equiv_apply]; rfl

@[simp]
theorem pgLiftEquiv_p1Expand (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) :
    (pgLiftEquiv n hn ⟨p1Expand n hn β, p1Expand_mem n hn β⟩ : H10Unit) =
      p1Expand n hn β + pgBubblePart n hn β := by
  have h1 : (⟨p1Expand n hn β, p1Expand_mem n hn β⟩ : p1TrialSpace n hn) =
      ∑ j : Fin (n - 1), β j • p1Basis n hn j := by
    apply Subtype.ext; simp [p1Expand_def]
  have h2 : (pgLiftEquiv n hn).toLinearMap (∑ j : Fin (n - 1), β j • p1Basis n hn j) =
      ∑ j : Fin (n - 1), β j • pgBasis n hn j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearEquiv.coe_coe, map_smul, pgLiftEquiv_apply]
  have h3 := congrArg Subtype.val h2
  change ((pgLiftEquiv n hn (∑ j : Fin (n - 1), β j • p1Basis n hn j) : pgTestSpace n hn) :
      H10Unit) = ((∑ j : Fin (n - 1), β j • pgBasis n hn j : pgTestSpace n hn) : H10Unit) at h3
  rw [← h1] at h3
  rw [h3]
  simp [pgBasis_coe, sum_smul_pgTestBasisVec]

/-- Scaling of the `H¹₀(0, 1)` seminorm under `pgLiftEquiv`:
`|pgLiftEquiv w_h| = √(19 / 3) |w_h|` (`\label{eq:vhwh}`, `L957`). -/
theorem dirichletSeminorm_pgLiftEquiv (n : ℕ) (hn : 1 ≤ n) (w_h : p1TrialSpace n hn) :
    dirichletSeminorm (pgLiftEquiv n hn w_h : H10Unit) =
      Real.sqrt (19 / 3) * dirichletSeminorm (w_h : H10Unit) := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 w_h.2 with ⟨β, hβ⟩
  rw [show w_h = ⟨p1Expand n hn β, p1Expand_mem n hn β⟩ from Subtype.ext hβ, pgLiftEquiv_p1Expand]
  have hsq : dirichletSeminorm (p1Expand n hn β + pgBubblePart n hn β) ^ 2 =
      (Real.sqrt (19 / 3) * dirichletSeminorm (p1Expand n hn β)) ^ 2 := by
    rw [dirichletSeminorm_pgExpand_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hrhs : 0 ≤ Real.sqrt (19 / 3) * dirichletSeminorm (p1Expand n hn β) :=
    mul_nonneg (Real.sqrt_nonneg _) (dirichletSeminorm_nonneg _)
  nlinarith [dirichletSeminorm_nonneg (p1Expand n hn β + pgBubblePart n hn β)]

/-- Bilinear evaluation on `pgLiftEquiv w_h` (`\label{eq:bPG}`, `L932–934`). -/
theorem cdBilin_pgLiftEquiv (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (w_h : p1TrialSpace n hn)
    {u_h : H10Unit} (hu_h : u_h ∈ p1TrialSpace n hn) :
    cdBilin ε (pgLiftEquiv n hn w_h : H10Unit) u_h =
      (ε + 2 * meshStep n / 3) * dirichletInner u_h (w_h : H10Unit) +
        convectionInner u_h (w_h : H10Unit) := by
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 w_h.2 with ⟨β, hβ⟩
  rw [show w_h = ⟨p1Expand n hn β, p1Expand_mem n hn β⟩ from Subtype.ext hβ,
    pgLiftEquiv_p1Expand, cdBilin_pgExpand ε hu_h β]

private lemma value_pgBubblePart_ae (n : ℕ) (hn : 1 ≤ n) (β : Fin (n - 1) → ℝ) :
    TauCeti.W1p.value (pgBubblePart n hn β : H1Unit)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ meshStep n * TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
        TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x := by
  have hsum_pg : TauCeti.W1p.value (pgBubblePart n hn β : H1Unit) =
      ∑ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) •
        TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) := by
    rw [pgBubblePart_def]
    simp_rw [← TauCeti.W1p0.valueL_apply]
    rw [map_sum]; simp [map_smul]
  have hcoe_pg : (TauCeti.W1p.value (pgBubblePart n hn β : H1Unit) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) * bubbleFun n i.1 x := by
    rw [hsum_pg]
    filter_upwards [coeFn_sum_smul_l2Unit Finset.univ
        (fun i : Fin n ↦ nodalPad n β (i.1 + 1) - nodalPad n β i.1)
        (fun i : Fin n ↦ TauCeti.W1p.value (bubbleH10 n hn i : H1Unit)),
      ae_all_iff.2 fun i : Fin n ↦ value_bubbleH10_ae n hn i] with x hx hvals
    rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hvals i]
  have hcoe_B : (TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ ∑ i : Fin n, bubbleFun n i.1 x := by
    filter_upwards [value_bubbleSumH10_ae hn,
      ae_all_iff.2 fun i : Fin n ↦ value_bubbleH10_ae n hn i] with x hx hvals
    rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hvals i]
  have hnodes : ({x : ℝ | ∃ k : Fin (n + 1), x = meshNode n k.1} : Set ℝ)ᶜ ∈
      ae (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [mem_ae_iff, compl_compl, show {x : ℝ | ∃ k : Fin (n + 1), x = meshNode n k.1} =
      Set.range (fun k : Fin (n + 1) ↦ meshNode n k.1) by ext x; simp [eq_comm]]
    exact (Set.finite_range _).measure_zero _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hcoe_pg, hcoe_B,
    gradient_p1Expand_ae n hn β, hnodes] with x hx hpg hB hgrad hnotnode
  rw [hpg, hB]
  have hx_cell : ∃ k : Fin n, x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) := by
    have hnot : ∀ k : ℕ, k ≤ n → x ≠ meshNode n k := fun k hk heq ↦
      hnotnode ⟨⟨k, Nat.lt_succ_of_le hk⟩, heq⟩
    have hfind : ∃ k : ℕ, k ≤ n ∧ x < meshNode n k :=
      ⟨n, le_rfl, by simpa [meshNode_self hn] using hx.2⟩
    let k₀ := Nat.find hfind
    have hk₀ : k₀ ≤ n ∧ x < meshNode n k₀ := Nat.find_spec hfind
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; rw [show k₀ = 0 by omega, meshNode_zero] at hk₀; linarith [hx.1, hk₀.2]
    refine ⟨⟨k₀ - 1, by omega⟩, ?_, by simpa [show k₀ - 1 + 1 = k₀ by omega] using hk₀.2⟩
    have hle : meshNode n (k₀ - 1) ≤ x := not_lt.1 fun hlt ↦
      Nat.find_min hfind (by omega) ⟨by omega, hlt⟩
    exact lt_of_le_of_ne hle (Ne.symm (hnot (k₀ - 1) (by omega)))
  rcases hx_cell with ⟨k, hxk⟩
  rw [hgrad k hxk, p1CellSlope_def, meshStep_def]
  have hB1 : ∀ i : Fin n, (nodalPad n β (i.1 + 1) - nodalPad n β i.1) * bubbleFun n i.1 x =
      if i = k then (nodalPad n β (k.1 + 1) - nodalPad n β k.1) *
        genericBubble (meshNode n k.1) (meshNode n (k.1 + 1)) x else 0 := fun i ↦ by
    rw [bubbleFun_eq_on_cell hn i k hxk]; split_ifs with hik <;> simp [hik]
  have hB2 : ∀ i : Fin n, bubbleFun n i.1 x =
      if i = k then genericBubble (meshNode n k.1) (meshNode n (k.1 + 1)) x else 0 := fun i ↦ by
    rw [bubbleFun_eq_on_cell hn i k hxk]
    split_ifs with hik
    · subst hik; rfl
    · rfl
  simp_rw [hB1, hB2, Finset.sum_ite_eq', ite_eq_left_iff.2 fun h ↦ absurd (Finset.mem_univ k) h]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- Identity `(f, B_h) = h (f, w'_h ∑ B_i)` (`L937`). -/
theorem rhsFunctional_pgBubblePart (n : ℕ) (hn : 1 ≤ n) (f : L2Unit)
    (β : Fin (n - 1) → ℝ) :
    rhsFunctional f (pgBubblePart n hn β) =
      meshStep n * ∫ x in (0 : ℝ)..1,
        f x * TauCeti.W1p.gradient (p1Expand n hn β : H1Unit) x *
          TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x := by
  rw [rhsFunctional_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_ae_Ioo ?_
  filter_upwards [value_pgBubblePart_ae n hn β] with x hx
  rw [hx]; ring

/-- Variational reformulation `\eqref{PG4model-h}` ↔ `\eqref{PG4model-hR}` on `M_h` (`L939–942`). -/
theorem pgDiscretization_iff_reformulated (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (f : L2Unit)
    {u_h : H10Unit} (hu_h : u_h ∈ p1TrialSpace n hn) :
    (∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) ↔
      ∀ w_h ∈ p1TrialSpace n hn,
        (ε + 2 * meshStep n / 3) * dirichletInner u_h w_h + convectionInner u_h w_h =
          rhsFunctional f w_h +
            meshStep n * ∫ x in (0 : ℝ)..1,
              f x * TauCeti.W1p.gradient (w_h : H1Unit) x *
                TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x := by
  constructor
  · intro h w_h hw_h
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hw_h with ⟨β, rfl⟩
    have hstep := h _ (mem_pgTestSpace_iff_exists_pgExpand.2 ⟨β, rfl⟩)
    rwa [cdBilin_pgExpand ε hu_h β, map_add, rhsFunctional_pgBubblePart] at hstep
  · intro h v_h hv_h
    rcases mem_pgTestSpace_iff_exists_pgExpand.1 hv_h with ⟨β, rfl⟩
    have hstep := h (p1Expand n hn β) (p1Expand_mem n hn β)
    rwa [cdBilin_pgExpand ε hu_h β, map_add, rhsFunctional_pgBubblePart]

/-! ### Repaired PG Linear System (`\label{1d-PG-ls}`) and Unique Solvability -/

/-- Repaired PG load vector `F_{PG}` (`\label{1d-PG-ls}`, `L965–967`):
`(F_{PG})_j = (f, φ_{j+1}) + (f, B_j - B_{j+1})`. -/
def pgLoadVec (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) : Fin (n - 1) → ℝ :=
  fun j ↦ rhsFunctional f (hatH10 n hn j) +
    rhsFunctional f (bubbleH10 n hn ⟨j.1, by omega⟩ - bubbleH10 n hn ⟨j.1 + 1, by omega⟩)

theorem pgLoadVec_def (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) :
    pgLoadVec n hn f = fun j ↦ rhsFunctional f (hatH10 n hn j) +
      rhsFunctional f (bubbleH10 n hn ⟨j.1, by omega⟩ - bubbleH10 n hn ⟨j.1 + 1, by omega⟩) := by
  rfl

@[simp]
theorem pgLoadVec_apply (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) (j : Fin (n - 1)) :
    pgLoadVec n hn f j = rhsFunctional f (hatH10 n hn j) +
      rhsFunctional f (bubbleH10 n hn ⟨j.1, by omega⟩ - bubbleH10 n hn ⟨j.1 + 1, by omega⟩) := by
  rfl

/-- **Repaired `\label{1d-PG-ls}`** (`L959–968`): `\eqref{PG4model-h}` for
`u_h = ∑ U_j φ_j` is equivalent to `((ε / h + 2 / 3) S + C) U = F_{PG}` (note `2 / 3`,
correcting the extra factor `h` in `\eqref{1d-PG-ls}`). -/
theorem pgDiscretization_iff_linearSystem (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (f : L2Unit)
    (U : Fin (n - 1) → ℝ) :
    (∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h (p1Expand n hn U) = rhsFunctional f v_h) ↔
      ((ε / meshStep n + 2 / 3) • Matrix.poissonTridiag (n - 1) +
        convectionMatrix (n - 1)) *ᵥ U = pgLoadVec n hn f := by
  have hspan : (∀ v_h ∈ pgTestSpace n hn,
      cdBilin ε v_h (p1Expand n hn U) = rhsFunctional f v_h) ↔
      ∀ j : Fin (n - 1),
        cdBilin ε (pgTestBasisVec n hn j) (p1Expand n hn U) =
          rhsFunctional f (pgTestBasisVec n hn j) := by
    constructor
    · intro h j; rw [pgTestSpace_def] at h; exact h _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro h v_h hv_h
      rw [pgTestSpace_def] at hv_h
      induction hv_h using Submodule.span_induction with
      | mem x hx => rcases hx with ⟨j, rfl⟩; exact h j
      | zero => simp
      | add x y _ _ hx hy => simp [map_add, hx, hy]
      | smul a x _ hx => simp [map_smul, hx]
  rw [hspan, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hp1 : p1Expand n hn (Pi.single j (1 : ℝ)) = hatH10 n hn j := by
    rw [p1Expand_def]; simp [Pi.single_apply, ite_smul]
  have hsingle : pgTestBasisVec n hn j =
      p1Expand n hn (Pi.single j (1 : ℝ)) + pgBubblePart n hn (Pi.single j (1 : ℝ)) := by
    rw [← sum_smul_pgTestBasisVec]; simp [Pi.single_apply, ite_smul]
  have hbasis_lhs : cdBilin ε (pgTestBasisVec n hn j) (p1Expand n hn U) =
      (((ε / meshStep n + 2 / 3) • Matrix.poissonTridiag (n - 1) +
        convectionMatrix (n - 1)) *ᵥ U) j := by
    rw [hsingle, cdBilin_pgExpand ε (p1Expand_mem n hn U) (Pi.single j (1 : ℝ)), hp1,
      dirichletInner_p1Expand_hatH10, convectionInner_p1Expand_hatH10]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
    field_simp
  have hbasis_rhs : rhsFunctional f (pgTestBasisVec n hn j) = pgLoadVec n hn f j := by
    rw [pgTestBasisVec_def, add_sub_assoc, map_add, pgLoadVec_apply]
  rw [hbasis_lhs, hbasis_rhs]

/-- Unique solvability of the repaired PG linear system `\eqref{1d-PG-ls}` whenever
`0 < ε + 2h / 3` (in particular for all `ε ≥ 0`). -/
theorem existsUnique_pgLinearSystem (n : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε + 2 * meshStep n / 3) (f : L2Unit) :
    ∃! U : Fin (n - 1) → ℝ,
      ((ε / meshStep n + 2 / 3) • Matrix.poissonTridiag (n - 1) +
        convectionMatrix (n - 1)) *ᵥ U = pgLoadVec n hn f := by
  have hh_pos : 0 < meshStep n := meshStep_pos hn
  have hα : 0 < ε / meshStep n + 2 / 3 := by
    have hh : meshStep n ≠ 0 := hh_pos.ne'
    rw [show ε / meshStep n + 2 / 3 = (ε + 2 * meshStep n / 3) / meshStep n by field_simp]
    exact div_pos hε hh_pos
  exact (mulVec_smul_poissonTridiag_add_convectionMatrix_bijective hα).existsUnique
    (pgLoadVec n hn f)

/-- **Unique solvability of upwinding Petrov–Galerkin `\eqref{PG4model-h}`** (`L883–885`) whenever
`0 < ε + 2h / 3` (in particular for all `ε ≥ 0`). -/
theorem existsUnique_pgDiscretization (n : ℕ) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε + 2 * meshStep n / 3) (f : L2Unit) :
    ∃! u_h : H10Unit, u_h ∈ p1TrialSpace n hn ∧
      ∀ v_h ∈ pgTestSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h := by
  rcases existsUnique_pgLinearSystem n hn hε f with ⟨U, hU, hU_uniq⟩
  refine ⟨p1Expand n hn U, ⟨p1Expand_mem n hn U,
    (pgDiscretization_iff_linearSystem n hn ε f U).2 hU⟩, ?_⟩
  rintro u_h ⟨hu_mem, hu_sol⟩
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_mem with ⟨V, rfl⟩
  rw [pgDiscretization_iff_linearSystem] at hu_sol
  rw [hU_uniq V hu_sol]

end Papers.arxiv_2402_03314

end
