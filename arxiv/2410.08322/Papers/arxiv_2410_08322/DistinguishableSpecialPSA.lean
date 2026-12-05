module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2410_08322.QCDecoupling

/-!
# Product-State Approximations for Distinguishable Particles on Special Graphs

Formalizes Theorem 10 (`thm:special_distinguish_psa`, regular and star graphs), Custom Theorem 10
(`sec:spin_star`, star graph with constant `18`), and the Appendix B.3 Theorem
(`sec:Special case: complete bipartite graphs`, complete bipartite graphs) of `arXiv:2410.08322v1`,
proved under standard Lean axioms.

## Main declarations

- `distinguishablePairDist`, `distinguishableEdgeDist`, `distinguishableEdgeAvg`: two-site
  trace-norm distance on vertex pairs, unordered edges, and graph edge averages, with dart-average
  handshake identity `distinguishableEdgeAvg_eq_dart_avg`.
- `distinguishable_psa_bipartite_right`, `distinguishable_psa_bipartite`: bipartite conditioning
  lemma bounding the edge-averaged distance on `completeBipartiteGraph A B` by
  `6 * (d^2 * log d / |B|)^(1/3)` (and `8 * ...`).
- `distinguishable_psa_regular_eight`, `distinguishable_psa_regular`: Theorem 10 part 1 (`c`-regular
  graphs, `≤ 12 * (d^2 * log d / c)^(1/3)`).
- `distinguishable_psa_star_eighteen`, `distinguishable_psa_star`,
  `distinguishable_psa_simpleGraph_starGraph`: Custom Theorem 10 (`≤ 18 * ...`) and Theorem 10
  part 2 (`≤ 22 * (d^2 * log d / (N - 1))^(1/3)`) on star graphs.
- `distinguishable_psa_complete_bipartite_max`, `distinguishable_psa_complete_bipartite`:
  Appendix B.3 Theorem (`≤ 22 * (d^2 * log d / |V|)^(1/3)`) on complete bipartite graphs.

## Source correspondence

- `FermionicDeFinetti.tex`, Section 4 (`thm:special_distinguish_psa`, lines 602–613), Appendix B.1
  (`sec:spin_star`, Custom Theorem 10, lines 1115–1195), and Appendix B.3
  (`sec:Special case: complete bipartite graphs`, lines 1382–1460) in `arXiv:2410.08322v1`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Two-Site Pair Distance, Edge Distance, and Graph Edge Average -/

section EdgeAverageDistance
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- Two-site trace-norm distance `‖ρ^{i, j} - σ^{i, j}‖₁` between multipartite operators `ρ, σ` on
distinct sites `i ≠ j`, equal to `0` on the diagonal `i = j`. -/
def distinguishablePairDist (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) : ℝ :=
  if hij : i ≠ j then Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm σ i j hij) else 0

/-- Definitional expansion of `distinguishablePairDist`. -/
theorem distinguishablePairDist_def (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    distinguishablePairDist ρ σ i j =
      if hij : i ≠ j then Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm σ i j hij)
      else 0 := by
  rw [distinguishablePairDist]

/-- Evaluation of `distinguishablePairDist` on distinct sites `i ≠ j`. -/
theorem distinguishablePairDist_of_ne (ρ σ : Matrix (V → S) (V → S) ℂ) {i j : V} (hij : i ≠ j) :
    distinguishablePairDist ρ σ i j =
      Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm σ i j hij) := by
  simp [distinguishablePairDist_def, hij]

/-- `distinguishablePairDist` vanishes on identical sites `i = j`. -/
@[simp] theorem distinguishablePairDist_self (ρ σ : Matrix (V → S) (V → S) ℂ) (i : V) :
    distinguishablePairDist ρ σ i i = 0 := by
  simp [distinguishablePairDist_def]

/-- `distinguishablePairDist` vanishes when comparing a state to itself. -/
@[simp] theorem distinguishablePairDist_same (ρ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    distinguishablePairDist ρ ρ i j = 0 := by
  rw [distinguishablePairDist_def]
  split_ifs with hij
  · rw [sub_self, Matrix.schattenNorm_zero zero_lt_one]
  · rfl

/-- Symmetry of `distinguishablePairDist` in the two states `ρ` and `σ`. -/
theorem distinguishablePairDist_comm (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    distinguishablePairDist ρ σ i j = distinguishablePairDist σ ρ i j := by
  rw [distinguishablePairDist_def, distinguishablePairDist_def]
  split_ifs with hij
  · exact schattenNorm_one_sub_comm _ _
  · rfl

/-- Symmetry of `distinguishablePairDist` under swapping site indices `i` and `j`. -/
theorem distinguishablePairDist_symm (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    distinguishablePairDist ρ σ i j = distinguishablePairDist ρ σ j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [distinguishablePairDist_of_ne ρ σ hij, distinguishablePairDist_of_ne ρ σ (Ne.symm hij),
      ← twoSiteRdm_sub, ← twoSiteRdm_sub, twoSiteRdm_swap (ρ - σ) i j hij]

/-- Nonnegativity of `distinguishablePairDist`. -/
theorem distinguishablePairDist_nonneg (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    0 ≤ distinguishablePairDist ρ σ i j := by
  rw [distinguishablePairDist_def]
  split_ifs
  · exact Matrix.schattenNorm_nonneg 1 _
  · exact le_rfl

/-- For any two density matrices `ρ, σ`, `distinguishablePairDist ρ σ i j ≤ 2`. -/
theorem distinguishablePairDist_le_two {ρ σ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (i j : V) :
    distinguishablePairDist ρ σ i j ≤ 2 := by
  rw [distinguishablePairDist_def]
  split_ifs with hij
  · exact schattenNorm_one_sub_le_two_of_isDensityMatrix
      (twoSiteRdm_isDensityMatrix hρ i j hij) (twoSiteRdm_isDensityMatrix hσ i j hij)
  · norm_num

/-- Unordered-edge two-site trace-norm distance lifted to `Sym2 V`. -/
def distinguishableEdgeDist (ρ σ : Matrix (V → S) (V → S) ℂ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨distinguishablePairDist ρ σ, distinguishablePairDist_symm ρ σ⟩ e

/-- Definitional expansion of `distinguishableEdgeDist`. -/
theorem distinguishableEdgeDist_def (ρ σ : Matrix (V → S) (V → S) ℂ) (e : Sym2 V) :
    distinguishableEdgeDist ρ σ e =
      Sym2.lift ⟨distinguishablePairDist ρ σ, distinguishablePairDist_symm ρ σ⟩ e := by
  rw [distinguishableEdgeDist]

/-- Evaluation of `distinguishableEdgeDist` on an unordered pair `s(i, j)`. -/
@[simp] theorem distinguishableEdgeDist_mk (ρ σ : Matrix (V → S) (V → S) ℂ) (i j : V) :
    distinguishableEdgeDist ρ σ s(i, j) = distinguishablePairDist ρ σ i j := by
  rw [distinguishableEdgeDist_def]; rfl

/-- `distinguishableEdgeDist` vanishes when comparing a state to itself. -/
@[simp] theorem distinguishableEdgeDist_same (ρ : Matrix (V → S) (V → S) ℂ) (e : Sym2 V) :
    distinguishableEdgeDist ρ ρ e = 0 := by
  induction e using Sym2.ind with | _ u v => exact distinguishablePairDist_same ρ u v

/-- Nonnegativity of `distinguishableEdgeDist`. -/
theorem distinguishableEdgeDist_nonneg (ρ σ : Matrix (V → S) (V → S) ℂ) (e : Sym2 V) :
    0 ≤ distinguishableEdgeDist ρ σ e := by
  induction e using Sym2.ind with | _ u v => exact distinguishablePairDist_nonneg ρ σ u v

/-- For any two density matrices `ρ, σ`, `distinguishableEdgeDist ρ σ e ≤ 2`. -/
theorem distinguishableEdgeDist_le_two {ρ σ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (e : Sym2 V) :
    distinguishableEdgeDist ρ σ e ≤ 2 := by
  induction e using Sym2.ind with | _ u v => exact distinguishablePairDist_le_two hρ hσ u v

/-- Uniform edge-averaged two-site trace-norm distance `𝔼_{(i, j) ∼ E} ‖ρ^{i, j} - σ^{i, j}‖₁`
over the edge set of a simple graph `G : SimpleGraph V`. -/
def distinguishableEdgeAvg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ σ : Matrix (V → S) (V → S) ℂ) : ℝ :=
  (G.edgeFinset.card : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, distinguishableEdgeDist ρ σ e

/-- Definitional expansion of `distinguishableEdgeAvg`. -/
theorem distinguishableEdgeAvg_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ σ : Matrix (V → S) (V → S) ℂ) :
    distinguishableEdgeAvg G ρ σ =
      (G.edgeFinset.card : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, distinguishableEdgeDist ρ σ e := by
  rw [distinguishableEdgeAvg]

/-- Congruence of `distinguishableEdgeAvg` across equal simple graphs with possibly distinct
`DecidableRel` instances. -/
theorem distinguishableEdgeAvg_congr_graph {G₁ G₂ : SimpleGraph V}
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj] (hG : G₁ = G₂)
    (ρ σ : Matrix (V → S) (V → S) ℂ) :
    distinguishableEdgeAvg G₁ ρ σ = distinguishableEdgeAvg G₂ ρ σ := by
  subst hG
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- `distinguishableEdgeAvg` vanishes when comparing a state to itself. -/
@[simp] theorem distinguishableEdgeAvg_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Matrix (V → S) (V → S) ℂ) :
    distinguishableEdgeAvg G ρ ρ = 0 := by
  simp [distinguishableEdgeAvg_def]

/-- Nonnegativity of `distinguishableEdgeAvg`. -/
theorem distinguishableEdgeAvg_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ σ : Matrix (V → S) (V → S) ℂ) :
    0 ≤ distinguishableEdgeAvg G ρ σ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ distinguishableEdgeDist_nonneg ρ σ e)

/-- For any two density matrices `ρ, σ`, `distinguishableEdgeAvg G ρ σ ≤ 2`. -/
theorem distinguishableEdgeAvg_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ σ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    distinguishableEdgeAvg G ρ σ ≤ 2 := by
  rw [distinguishableEdgeAvg_def]
  rcases eq_or_ne G.edgeFinset.card 0 with h0 | hne
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, mul_zero]; norm_num
  · have hpos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    calc (G.edgeFinset.card : ℝ)⁻¹ * ∑ e ∈ G.edgeFinset, distinguishableEdgeDist ρ σ e
        ≤ (G.edgeFinset.card : ℝ)⁻¹ * ∑ _e ∈ G.edgeFinset, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun e _ ↦ distinguishableEdgeDist_le_two hρ hσ e) (by positivity)
      _ = 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hpos.ne']

/-- Handshake identity expressing `distinguishableEdgeAvg` as the uniform average over all directed
edges (darts) `(i, j)` with `j ∈ G.neighborFinset i`. -/
theorem distinguishableEdgeAvg_eq_dart_avg (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ σ : Matrix (V → S) (V → S) ℂ) :
    distinguishableEdgeAvg G ρ σ =
      (2 * (G.edgeFinset.card : ℝ))⁻¹ *
        ∑ i : V, ∑ j ∈ G.neighborFinset i, distinguishablePairDist ρ σ i j := by
  have hprod :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, distinguishablePairDist ρ σ i j) =
        ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2,
          distinguishablePairDist ρ σ q.1 q.2 := by
    let g : V × V → ℝ := fun q ↦ if G.Adj q.1 q.2 then distinguishablePairDist ρ σ q.1 q.2 else 0
    have h1 : (∑ i : V, ∑ j ∈ G.neighborFinset i, distinguishablePairDist ρ σ i j) =
        ∑ i : V, ∑ j : V, g (i, j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
          ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
    rw [h1, ← Finset.sum_product (Finset.univ : Finset V) (Finset.univ : Finset V) g,
      Finset.sum_filter]
  have htwo :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, distinguishablePairDist ρ σ i j) =
        2 * ∑ e ∈ G.edgeFinset, distinguishableEdgeDist ρ σ e := by
    rw [hprod,
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : V × V ↦ s(q.1, q.2)) (t := G.edgeFinset)
        (fun q hq ↦ by simpa [SimpleGraph.mem_edgeFinset] using (Finset.mem_filter.mp hq).2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hfib : ((Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2).filter
          (fun q ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨fun h ↦ h.2, fun h ↦
          ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm], h⟩⟩
      rw [hfib, Finset.sum_pair (fun h ↦ G.ne_of_adj huv (Prod.mk.inj h).1),
        distinguishablePairDist_symm ρ σ v u, distinguishableEdgeDist_mk, two_mul]
  rw [distinguishableEdgeAvg_def, htwo, mul_inv_rev]; ring

end EdgeAverageDistance

/-! ### 2. Concavity, Averaging, and Real Tradeoff Balancing Helpers -/

section BalancingHelpers

private lemma sum_mul_sqrt_le_sqrt_sum {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) (hf_nn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i ∈ s, w i * f i) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * Real.sqrt (f i))
  have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (f i)) =
      ∑ i ∈ s, w i * Real.sqrt (f i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i hi)]
  have hW : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw_nn i hi)
  have hF : ∑ i ∈ s, (Real.sqrt (w i) * Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, w i * f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_pow, Real.sq_sqrt (hw_nn i hi), Real.sq_sqrt (hf_nn i hi)]
  rw [hL, hW, hF] at hcs
  have hF_nn : 0 ≤ ∑ i ∈ s, w i * f i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hf_nn i hi)
  exact hcs.trans (mul_le_of_le_one_left hF_nn hw_sum)

private lemma exists_mem_le_of_sum_mul_le {ι : Type*} (s : Finset ι) {w g : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) {U : ℝ}
    (hU : ∑ i ∈ s, w i * g i ≤ U) :
    ∃ i ∈ s, g i ≤ U := by
  by_contra h
  push Not at h
  have hlt : U < ∑ i ∈ s, w i * g i := by
    have hgt : ∑ i ∈ s, w i * U < ∑ i ∈ s, w i * g i := by
      refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi).le (hw_nn i hi)) ?_
      have hpos : ∃ i ∈ s, 0 < w i := by
        by_contra h0
        push Not at h0
        have heq0 : ∑ i ∈ s, w i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (h0 i hi) (hw_nn i hi)
        linarith
      obtain ⟨i₀, hi₀, hw₀⟩ := hpos
      exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (h i₀ hi₀) hw₀⟩
    rwa [← Finset.sum_mul, hw_sum, one_mul] at hgt
  linarith

private lemma le_mul_rpow_one_third_of_pow_three_le {B_val C_const Z : ℝ}
    (hC : 0 ≤ C_const) (hZ : 0 ≤ Z) (hle : B_val ^ 3 ≤ C_const ^ 3 * Z) :
    B_val ≤ C_const * Z ^ ((1 : ℝ) / 3) := by
  have hR_nn : 0 ≤ C_const * Z ^ ((1 : ℝ) / 3) := mul_nonneg hC (Real.rpow_nonneg hZ _)
  by_contra hlt
  push Not at hlt
  have hgt : (C_const * Z ^ ((1 : ℝ) / 3)) ^ 3 < B_val ^ 3 :=
    pow_lt_pow_left₀ hlt hR_nn (by decide : 3 ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast (Z ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hZ,
    show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hgt
  linarith

private lemma sum_range_cast_real (k : ℕ) :
    ∑ k' ∈ Finset.range k, (k' : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma isSeparableState_self_of_card_le_one {V S : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype S] (hcard : Fintype.card S ≤ 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsSeparableState ρ := by
  classical
  let v₀ : V := Classical.arbitrary V
  have : Nonempty S := ⟨hρ.nonempty.some v₀⟩
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
  let s₀ : S := Classical.arbitrary S
  let σ_site : V → Matrix S S ℂ := fun _ ↦ 1
  have hdm_one : (1 : Matrix S S ℂ).IsDensityMatrix := by
    have hunivS : (Finset.univ : Finset S) = {s₀} := by
      ext x; simp [Subsingleton.elim x s₀]
    exact Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.one, by simp [Matrix.trace, hunivS]⟩
  have hprod : IsProductState (1 : Matrix (V → S) (V → S) ℂ) :=
    ⟨σ_site, fun _ ↦ hdm_one, Matrix.piKronecker_one.symm⟩
  have : Subsingleton (V → S) := inferInstance
  let f₀ : V → S := fun _ ↦ s₀
  have huniv : (Finset.univ : Finset (V → S)) = {f₀} := by
    ext g; simp [Subsingleton.elim g f₀]
  have hρ_eq : ρ = 1 := by
    ext g₁ g₂
    rw [Subsingleton.elim g₁ f₀, Subsingleton.elim g₂ f₀]
    have htr : ρ f₀ f₀ = 1 := by simpa [Matrix.trace, huniv] using hρ.trace
    simp [htr]
  exact hρ_eq ▸ hprod.isSeparableState

private lemma exists_separable_of_swor_tradeoff {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {M_supp : ℕ} {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β) (hαM : 1 ≤ α * (M_supp : ℝ))
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ M_supp →
      ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
        distinguishableEdgeAvg G ρ σ ≤ α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ)) :
    ∃ (σ : Matrix (V → S) (V → S) ℂ) (B_val : ℝ),
      IsSeparableState σ ∧ 0 ≤ B_val ∧ distinguishableEdgeAvg G ρ σ ≤ B_val ∧
      B_val ^ 3 = (27 / 4 : ℝ) * α * β ^ 2 := by
  let q : ℝ := β / (2 * α)
  have hq_pos : 0 < q := by positivity
  let x : ℝ := q ^ ((2 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hq_pos _
  have hsqrt_x : Real.sqrt x = q ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le,
      show (2 : ℝ) / 3 * (1 / 2) = 1 / 3 by norm_num]
  have hx_mul : x * Real.sqrt x = q := by
    rw [hsqrt_x, ← Real.rpow_add hq_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hβ_div : β / Real.sqrt x = 2 * α * x := by
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    rw [div_eq_iff hsqrt_ne]
    calc β = 2 * α * q := by dsimp only [q]; field_simp [hα_pos.ne']
      _ = 2 * α * (x * Real.sqrt x) := by rw [hx_mul]
      _ = 2 * α * x * Real.sqrt x := by ring
  let B_val : ℝ := 3 * α * x
  have hB_nn : 0 ≤ B_val := by positivity
  have hB_cube : B_val ^ 3 = (27 / 4 : ℝ) * α * β ^ 2 := by
    have hx3 : x ^ 3 = q ^ 2 := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hq_pos.le,
        show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc B_val ^ 3 = 27 * α ^ 3 * x ^ 3 := by dsimp only [B_val]; ring
      _ = 27 * α ^ 3 * (β / (2 * α)) ^ 2 := by rw [hx3]
      _ = (27 / 4 : ℝ) * α * β ^ 2 := by field_simp [hα_pos.ne']; ring
  let k : ℕ := Nat.floor x + 1
  have hk1 : 1 ≤ k := by omega
  by_cases hkM : k ≤ M_supp
  · obtain ⟨σ, hσ, hle⟩ := hstep k hk1 hkM
    have hkm1 : (k : ℝ) - 1 ≤ x := by
      have : (k : ℝ) - 1 = (Nat.floor x : ℝ) := by dsimp only [k]; push_cast; ring
      rw [this]; exact Nat.floor_le hx_pos.le
    have hxk : x ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      dsimp only [k]; push_cast; exact hlt.le
    have hdiv_le : β / Real.sqrt (k : ℝ) ≤ β / Real.sqrt x :=
      div_le_div_of_nonneg_left hβ_pos.le (Real.sqrt_pos.mpr hx_pos) (Real.sqrt_le_sqrt hxk)
    refine ⟨σ, B_val, hσ, hB_nn, hle.trans ?_, hB_cube⟩
    calc α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ)
        ≤ α * x + β / Real.sqrt x :=
          add_le_add (mul_le_mul_of_nonneg_left hkm1 hα_pos.le) hdiv_le
      _ = B_val := by rw [hβ_div]; dsimp only [B_val]; ring
  · have hMx : (M_supp : ℝ) ≤ x := by
      have hle_fl : M_supp ≤ Nat.floor x := by omega
      exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hx_pos.le)
    have h1_le : 1 ≤ α * x :=
      hαM.trans (mul_le_mul_of_nonneg_left hMx hα_pos.le)
    let σ₀ : Matrix (V → S) (V → S) ℂ :=
      Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
    have hσ₀_sep : IsSeparableState σ₀ :=
      IsProductState.isSeparableState
        ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
          fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
    refine ⟨σ₀, B_val, hσ₀_sep, hB_nn, ?_, hB_cube⟩
    have hle2 := distinguishableEdgeAvg_le_two G hρ hσ₀_sep.isDensityMatrix
    dsimp only [B_val]
    linarith

end BalancingHelpers

/-! ### 3. Bipartite Conditioning Lemma, Star Graphs, and Complete Bipartite Graphs -/

section BipartiteAndStar

private lemma distinguishableEdgeAvg_completeBipartiteGraph_eq {V S : Type*}
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {A B : Finset V} (hdisj : Disjoint A B) (ρ σ : Matrix (V → S) (V → S) ℂ) :
    distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ =
      ((A.card : ℝ) * (B.card : ℝ))⁻¹ *
        ∑ a ∈ A, ∑ b ∈ B, distinguishablePairDist ρ σ a b := by
  have himg : (A ×ˢ B).image (fun p : V × V ↦ s(p.1, p.2)) =
      (completeBipartiteGraph A B).edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj_iff_of_disjoint hdisj, Sym2.eq_iff]
      exact ⟨by rintro ⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          [exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨hb, ha⟩],
        by rintro (⟨hu, hv⟩ | ⟨hu, hv⟩) <;>
          [exact ⟨u, v, ⟨hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩;
           exact ⟨v, u, ⟨hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩]⟩
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) ↑(A ×ˢ B) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₂.2 (Finset.disjoint_left.mp hdisj h₁.1)
  rw [distinguishableEdgeAvg_def, completeBipartiteGraph_edgeFinset_card hdisj, Nat.cast_mul,
    ← himg, Finset.sum_image hinj, Finset.sum_product]
  rfl

/-- Symmetry of `completeBipartiteGraph` under swapping disjoint parts `A` and `B`. -/
theorem completeBipartiteGraph_symm_of_disjoint {V : Type*} {A B : Finset V}
    (hdisj : Disjoint A B) :
    completeBipartiteGraph A B = completeBipartiteGraph B A := by
  ext u v
  rw [completeBipartiteGraph_adj_iff_of_disjoint hdisj,
    completeBipartiteGraph_adj_iff_of_disjoint hdisj.symm, or_comm]

/-- **Bipartite conditioning lemma (sharp constant `6`)**: for any disjoint nonempty vertex subsets
`A, B : Finset V` and density matrix `ρ`, conditioning on random subsets of `B` yields a globally
separable state `σ` with edge-averaged distance at most `6 * (d^2 * log d / |B|)^(1/3)` on
`completeBipartiteGraph A B`. -/
theorem distinguishable_psa_bipartite_right {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤
        6 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (B.card : ℝ)) ^
          ((1 : ℝ) / 3) := by
  let a₀ : V := hA.choose
  have : Nonempty V := ⟨a₀⟩
  have : Nonempty S := ⟨hρ.nonempty.some a₀⟩
  by_cases hcard : Fintype.card S ≤ 1
  · refine ⟨ρ, isSeparableState_self_of_card_le_one hcard hρ, ?_⟩
    rw [distinguishableEdgeAvg_same]
    have hZ : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (B.card : ℝ) :=
      div_nonneg (mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))) (Nat.cast_nonneg _)
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ _)
  have hd2 : 2 ≤ Fintype.card S := by omega
  let d : ℝ := Fintype.card S
  have hd_ge2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd2
  have hlog_pos : 0 < Real.log d := Real.log_pos (by linarith)
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  obtain ⟨R, M, _, _, hM, hOneSided, _⟩ := exists_icPOVM_distortion S
  let K : ℝ := 3 * Real.sqrt (d * (d + 1))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let α : ℝ := 1 / (B.card : ℝ)
  let β : ℝ := K * Real.sqrt (2 * Real.log d)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαM : 1 ≤ α * (B.card : ℝ) := by
    dsimp only [α]; rw [one_div_mul_cancel hB_pos.ne']
  let π : V → ℝ := fun v ↦ if v ∈ A then (A.card : ℝ)⁻¹ else 0
  let μ : V → ℝ := fun v ↦ if v ∈ B then (B.card : ℝ)⁻¹ else 0
  have hπ_nn : ∀ v, 0 ≤ π v := fun v ↦ by dsimp only [π]; split_ifs <;> positivity
  have hπ_sum : ∑ v : V, π v = 1 := by
    dsimp only [π]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ A) = A by ext; simp,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hA_pos.ne']
  have hμ_nn : ∀ v, 0 ≤ μ v := fun v ↦ by dsimp only [μ]; split_ifs <;> positivity
  have hμ_sum : ∑ v : V, μ v = 1 := by
    dsimp only [μ]
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ B) = B by ext; simp,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hB_pos.ne']
  have hsupp : suppCard μ = B.card := by
    rw [suppCard_eq_card_filter]
    congr 1; ext v
    simp [μ, inv_ne_zero hB_pos.ne']
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ B.card →
      ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
        distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤
          α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
    intro k hk1 hkB
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_supp : k ≤ suppCard μ := hsupp ▸ hkB
    let errC : Finset V → ℝ := fun C ↦
      distinguishableEdgeAvg (completeBipartiteGraph A B) ρ (sepApproxState M ρ C)
    let γC : Finset V → ℝ := fun C ↦
      ∑ a : V, ∑ b ∈ Finset.univ.erase a, π a * μ b * qcInfoGain M ρ a b C
    have hγ_nn : ∀ C, 0 ≤ γC C := fun C ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hπ_nn a) (hμ_nn b)) (qcInfoGain_nonneg hM hρ a b C)
    have hper_t : ∀ k' ∈ Finset.range k, ∀ t : Fin k' → V,
        sworProb μ k' t * errC (Finset.univ.image t) ≤
          sworProb μ k' t *
            (2 * (k' : ℝ) / (B.card : ℝ) + K * Real.sqrt (2 * γC (Finset.univ.image t))) := by
      intro k' _ t
      by_cases hsw0 : sworProb μ k' t = 0
      · simp [hsw0]
      refine mul_le_mul_of_nonneg_left ?_ (sworProb_nonneg hμ_nn hμ_sum k' t)
      have htrB : ∀ r : Fin k', t r ∈ B := fun r ↦ by
        by_contra hr
        have hμ0 : μ (t r) = 0 := by simp [μ, hr]
        exact hsw0 (sworProb_eq_zero_of_apply_eq_zero hμ0)
      set C := Finset.univ.image t
      have hCB : C ⊆ B := Finset.image_subset_iff.mpr fun r _ ↦ htrB r
      have hC_card : (C.card : ℝ) ≤ (k' : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans_eq (by simp))
      dsimp only [errC]
      rw [distinguishableEdgeAvg_completeBipartiteGraph_eq hdisj]
      have hpair_le :
          ((A.card : ℝ) * (B.card : ℝ))⁻¹ *
              ∑ a ∈ A, ∑ b ∈ B, distinguishablePairDist ρ (sepApproxState M ρ C) a b ≤
            ((A.card : ℝ)⁻¹ * ∑ _a ∈ A, (1 : ℝ)) *
              ((B.card : ℝ)⁻¹ * ∑ b ∈ B, if b ∈ C then (2 : ℝ) else 0) +
              K * ∑ p ∈ A ×ˢ B,
                ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹) * Real.sqrt (2 * qcInfoGain M ρ p.1 p.2 C) := by
        have hpt : ∀ a ∈ A, ∀ b ∈ B,
            distinguishablePairDist ρ (sepApproxState M ρ C) a b ≤
              (if b ∈ C then (2 : ℝ) else 0) + K * Real.sqrt (2 * qcInfoGain M ρ a b C) := by
          intro a ha b hb
          have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
          have haC : a ∉ C := fun haC ↦ Finset.disjoint_left.mp hdisj ha (hCB haC)
          rw [distinguishablePairDist_of_ne _ _ hab]
          have h1 := schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_qcInfoGain
            hM hρ hOneSided C hab
          have hite : (if a ∈ C ∨ b ∈ C then (2 : ℝ) else 0) = if b ∈ C then 2 else 0 := by
            simp [haC]
          rw [hite] at h1
          exact h1
        calc ((A.card : ℝ) * (B.card : ℝ))⁻¹ *
                ∑ a ∈ A, ∑ b ∈ B, distinguishablePairDist ρ (sepApproxState M ρ C) a b
            ≤ ((A.card : ℝ) * (B.card : ℝ))⁻¹ *
                ∑ a ∈ A, ∑ b ∈ B,
                  ((if b ∈ C then (2 : ℝ) else 0) + K * Real.sqrt (2 * qcInfoGain M ρ a b C)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hpt a ha b hb)
                (by positivity)
          _ = _ := by
              simp_rw [Finset.sum_add_distrib]
              rw [mul_add, mul_inv_rev]
              congr 1
              · rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
                ring
              · rw [← Finset.sum_product', Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hbnd :
          ((A.card : ℝ)⁻¹ * ∑ _a ∈ A, (1 : ℝ)) *
              ((B.card : ℝ)⁻¹ * ∑ b ∈ B, if b ∈ C then (2 : ℝ) else 0) ≤
            2 * (k' : ℝ) / (B.card : ℝ) := by
        have hA1 : (A.card : ℝ)⁻¹ * ∑ _a ∈ A, (1 : ℝ) = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hA_pos.ne']
        have hBC : (∑ b ∈ B, if b ∈ C then (2 : ℝ) else 0) = 2 * (C.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hCB,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [hA1, one_mul, hBC,
          show (B.card : ℝ)⁻¹ * (2 * (C.card : ℝ)) = 2 * (C.card : ℝ) / (B.card : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hB_pos.le
      have hcorr :
          ∑ p ∈ A ×ˢ B,
              ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹) * Real.sqrt (2 * qcInfoGain M ρ p.1 p.2 C) ≤
            Real.sqrt (2 * γC C) := by
        have hwAB_sum : ∑ _p ∈ A ×ˢ B, ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹) ≤ 1 := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
          field_simp [hA_pos.ne', hB_pos.ne']; exact le_rfl
        refine (sum_mul_sqrt_le_sqrt_sum (A ×ˢ B) (fun _ _ ↦ by positivity) hwAB_sum
          fun p _ ↦ mul_nonneg zero_le_two (qcInfoGain_nonneg hM hρ p.1 p.2 C)).trans ?_
        refine Real.sqrt_le_sqrt ?_
        have hsub_γ :
            ∑ p ∈ A ×ˢ B, ((A.card : ℝ)⁻¹ * (B.card : ℝ)⁻¹) * (2 * qcInfoGain M ρ p.1 p.2 C) =
              2 * ∑ a ∈ A, ∑ b ∈ B, π a * μ b * qcInfoGain M ρ a b C := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          simp only [π, μ, ha, hb, ↓reduceIte]; ring
        rw [hsub_γ]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        refine (Finset.sum_le_univ_sum_of_nonneg fun a ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (mul_nonneg (hπ_nn a) (hμ_nn b)) (qcInfoGain_nonneg hM hρ a b C)).trans ?_
        refine Finset.sum_le_sum fun a _ ↦ ?_
        by_cases ha : a ∈ A
        · refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb ↦ Finset.mem_erase.mpr
              ⟨fun hba ↦ Finset.disjoint_left.mp hdisj ha (hba ▸ hb), Finset.mem_univ b⟩)
            fun b _ _ ↦ mul_nonneg (mul_nonneg (hπ_nn a) (hμ_nn b))
              (qcInfoGain_nonneg hM hρ a b C)
        · simp [π, ha]
      exact hpair_le.trans (add_le_add hbnd (mul_le_mul_of_nonneg_left hcorr hK_pos.le))
    have havg_all :
        (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
            sworProb μ k' t * errC (Finset.univ.image t) ≤
          α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
      have hper_k' : ∀ k' ∈ Finset.range k,
          ∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t) ≤
            2 * (k' : ℝ) / (B.card : ℝ) +
              K * Real.sqrt (2 * ∑ t : Fin k' → V,
                sworProb μ k' t * γC (Finset.univ.image t)) := by
        intro k' hk'
        have hk'_le : k' ≤ suppCard μ :=
          Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk') hk_supp)
        have hsw1 := sum_sworProb_eq_one hμ_nn hμ_sum hk'_le
        calc ∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t)
            ≤ ∑ t : Fin k' → V, sworProb μ k' t *
                (2 * (k' : ℝ) / (B.card : ℝ) + K * Real.sqrt (2 * γC (Finset.univ.image t))) :=
              Finset.sum_le_sum fun t _ ↦ hper_t k' hk' t
          _ = 2 * (k' : ℝ) / (B.card : ℝ) +
                K * ∑ t : Fin k' → V,
                  sworProb μ k' t * Real.sqrt (2 * γC (Finset.univ.image t)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsw1, one_mul,
                Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 2 * (k' : ℝ) / (B.card : ℝ) +
                K * Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t)) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
              refine (sum_mul_sqrt_le_sqrt_sum Finset.univ
                (fun t _ ↦ sworProb_nonneg hμ_nn hμ_sum k' t) hsw1.le
                fun t _ ↦ mul_nonneg zero_le_two (hγ_nn _)).trans_eq ?_
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hbnd_avg :
          (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, 2 * (k' : ℝ) / (B.card : ℝ) =
            α * ((k : ℝ) - 1) := by
        have hpull : (∑ k' ∈ Finset.range k, 2 * (k' : ℝ) / (B.card : ℝ)) =
            (2 / (B.card : ℝ)) * ∑ k' ∈ Finset.range k, (k' : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, sum_range_cast_real]
        dsimp only [α]; field_simp [hk_pos.ne', hB_pos.ne']
      have hcorr_avg :
          (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
              K * Real.sqrt (2 * ∑ t : Fin k' → V,
                sworProb μ k' t * γC (Finset.univ.image t)) ≤
            β / Real.sqrt (k : ℝ) := by
        have hpull :
            (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
                K * Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t)) =
              K * ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t)) := by
          rw [one_div, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hwk_sum : ∑ _k' ∈ Finset.range k, (k : ℝ)⁻¹ ≤ 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
        have hdec := qc_decoupling_expectation_le_log hk1 hπ_nn hμ_nn hμ_sum hk_supp hM hρ
        rw [hπ_sum, one_mul] at hdec
        rw [hpull]
        calc K * ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t))
            ≤ K * Real.sqrt (∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                (2 * ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))) :=
              mul_le_mul_of_nonneg_left (sum_mul_sqrt_le_sqrt_sum (Finset.range k)
                (fun _ _ ↦ by positivity) hwk_sum fun k' _ ↦ mul_nonneg zero_le_two
                  (Finset.sum_nonneg fun t _ ↦
                    mul_nonneg (sworProb_nonneg hμ_nn hμ_sum k' t) (hγ_nn _))) hK_pos.le
          _ ≤ K * Real.sqrt (2 * (Real.log d / (k : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK_pos.le
              have heq : (∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                    (2 * ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))) =
                  2 * ((1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
                    sworProb μ k' t * γC (Finset.univ.image t)) := by
                rw [one_div, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [heq]; exact mul_le_mul_of_nonneg_left hdec zero_le_two
          _ = β / Real.sqrt (k : ℝ) := by
              rw [show 2 * (Real.log d / (k : ℝ)) = (2 * Real.log d) / (k : ℝ) by ring,
                Real.sqrt_div (by positivity)]
              dsimp only [β]; ring
      calc (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
              sworProb μ k' t * errC (Finset.univ.image t)
          ≤ (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
              (2 * (k' : ℝ) / (B.card : ℝ) +
                K * Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k') (by positivity)
        _ = (1 / (k : ℝ)) * (∑ k' ∈ Finset.range k, 2 * (k' : ℝ) / (B.card : ℝ)) +
              (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
                K * Real.sqrt (2 * ∑ t : Fin k' → V,
                  sworProb μ k' t * γC (Finset.univ.image t)) := by
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
            rw [hbnd_avg]; exact add_le_add le_rfl hcorr_avg
    have hwk_eq : ∑ _k' ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have havg_rw :
        ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
            (∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t)) ≤
          α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
      rwa [← Finset.mul_sum, ← one_div]
    obtain ⟨k'₀, hk'₀, hle_k'₀⟩ :=
      exists_mem_le_of_sum_mul_le (Finset.range k) (fun _ _ ↦ by positivity) hwk_eq havg_rw
    have hk'₀_supp : k'₀ ≤ suppCard μ :=
      Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk'₀) hk_supp)
    obtain ⟨t₀, _, hle_t₀⟩ :=
      exists_mem_le_of_sum_mul_le Finset.univ
        (fun t _ ↦ sworProb_nonneg hμ_nn hμ_sum k'₀ t)
        (sum_sworProb_eq_one hμ_nn hμ_sum hk'₀_supp) hle_k'₀
    exact ⟨sepApproxState M ρ (Finset.univ.image t₀),
      sepApproxState_isSeparableState hM hρ _, hle_t₀⟩
  obtain ⟨σ, B_val, hσ, _, hle_B, hB_cube⟩ :=
    exists_separable_of_swor_tradeoff (completeBipartiteGraph A B) hρ hα_pos hβ_pos hαM hstep
  refine ⟨σ, hσ, hle_B.trans ?_⟩
  let Z : ℝ := d ^ 2 * Real.log d / (B.card : ℝ)
  have hZ_nn : 0 ≤ Z := by positivity
  refine le_mul_rpow_one_third_of_pow_three_le (by norm_num) hZ_nn ?_
  have hK_sq : K ^ 2 ≤ (27 / 2 : ℝ) * d ^ 2 := by
    dsimp only [K]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hβ_sq : β ^ 2 ≤ 27 * d ^ 2 * Real.log d := by
    dsimp only [β]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  rw [hB_cube]
  calc (27 / 4 : ℝ) * α * β ^ 2
      ≤ (27 / 4 : ℝ) * α * (27 * d ^ 2 * Real.log d) :=
        mul_le_mul_of_nonneg_left hβ_sq (by positivity)
    _ = (729 / 4 : ℝ) * Z := by dsimp only [α, Z]; ring
    _ ≤ 6 ^ 3 * Z := mul_le_mul_of_nonneg_right (by norm_num) hZ_nn

/-- Bipartite conditioning bound with constant `8`. -/
theorem distinguishable_psa_bipartite {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤
        8 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (B.card : ℝ)) ^
          ((1 : ℝ) / 3) := by
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_bipartite_right hdisj hA hB hρ
  refine ⟨σ, hσ, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)⟩
  have : Nonempty S := ⟨hρ.nonempty.some hA.choose⟩
  exact Real.rpow_nonneg
    (div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))) (Nat.cast_nonneg _)) _

/-- **Custom Theorem 10 (`sec:spin_star`, constant `18`)**: on the star graph `starGraph N`
(`2 ≤ N`), for any multipartite density matrix `ρ`, there exists a globally separable state `σ`
such that `distinguishableEdgeAvg (starGraph N) ρ σ ≤ 18 * (d^2 * log d / (N - 1))^(1/3)`. -/
theorem distinguishable_psa_star_eighteen {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hN : 2 ≤ N) {ρ : Matrix (Fin N → S) (Fin N → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (Fin N → S) (Fin N → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (starGraph N) ρ σ ≤
        18 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((N : ℝ) - 1)) ^
          ((1 : ℝ) / 3) := by
  let _ : NeZero N := ⟨by omega⟩
  let A : Finset (Fin N) := {0}
  let B : Finset (Fin N) := Finset.univ.erase 0
  have hdisj : Disjoint A B := by simp [A, B]
  have hA : A.Nonempty := Finset.singleton_nonempty 0
  have hB_card : B.card = N - 1 := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hgraph : starGraph N = completeBipartiteGraph A B := by
    ext u v
    simp only [starGraph_adj_iff, completeBipartiteGraph_adj_iff_of_disjoint hdisj, A, B,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.val_eq_zero_iff]
    tauto
  have hB_real : (B.card : ℝ) = (N : ℝ) - 1 := by
    rw [hB_card, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_bipartite_right hdisj hA hB hρ
  have : Nonempty S := ⟨hρ.nonempty.some 0⟩
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hZ_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((N : ℝ) - 1) :=
    div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))) (by linarith)
  refine ⟨σ, hσ, ?_⟩
  rw [distinguishableEdgeAvg_congr_graph hgraph]
  rw [hB_real] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hZ_nn _))

/-- **Theorem 10 part 2 (`thm:special_distinguish_psa`, star graph)**: on `starGraph N` (`2 ≤ N`),
for any multipartite density matrix `ρ`, there exists a globally separable state `σ` such that
`distinguishableEdgeAvg (starGraph N) ρ σ ≤ 22 * (d^2 * log d / (N - 1))^(1/3)`. -/
theorem distinguishable_psa_star {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hN : 2 ≤ N) {ρ : Matrix (Fin N → S) (Fin N → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (Fin N → S) (Fin N → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (starGraph N) ρ σ ≤
        22 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((N : ℝ) - 1)) ^
          ((1 : ℝ) / 3) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_star_eighteen hN hρ
  have : Nonempty S := ⟨hρ.nonempty.some 0⟩
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hZ_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((N : ℝ) - 1) :=
    div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))) (by linarith)
  exact ⟨σ, hσ, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hZ_nn _))⟩

/-- Polymorphic star-graph product-state approximation on `SimpleGraph.starGraph r` (`2 ≤ |V|`). -/
theorem distinguishable_psa_simpleGraph_starGraph {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (r : V) (hV : 2 ≤ Fintype.card V)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (SimpleGraph.starGraph r) ρ σ ≤
        18 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) /
          ((Fintype.card V : ℝ) - 1)) ^ ((1 : ℝ) / 3) := by
  let A : Finset V := {r}
  let B : Finset V := Finset.univ.erase r
  have hdisj : Disjoint A B := by simp [A, B]
  have hA : A.Nonempty := Finset.singleton_nonempty r
  have hB_card : B.card = Fintype.card V - 1 := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hgraph : SimpleGraph.starGraph r = completeBipartiteGraph A B := by
    ext u v
    simp only [SimpleGraph.starGraph_adj, completeBipartiteGraph_adj_iff_of_disjoint hdisj,
      A, B, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hur : u = r
    · rw [hur]
      by_cases hvr : v = r
      · simp [hvr]
      · simp [hvr, Ne.symm hvr]
    · by_cases hvr : v = r
      · rw [hvr]; simp [hur]
      · simp [hur, hvr]
  have hB_real : (B.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [hB_card, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_bipartite_right hdisj hA hB hρ
  have : Nonempty S := ⟨hρ.nonempty.some r⟩
  have hV_real : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hZ_nn :
      0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((Fintype.card V : ℝ) - 1) :=
    div_nonneg (mul_nonneg (sq_nonneg _)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))) (by linarith)
  refine ⟨σ, hσ, ?_⟩
  rw [distinguishableEdgeAvg_congr_graph hgraph]
  rw [hB_real] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hZ_nn _))

/-- Sharper complete-bipartite bound conditioning on the larger side `max |A| |B|`. -/
theorem distinguishable_psa_complete_bipartite_max {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤
        6 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) /
          ((max A.card B.card : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
  rcases le_total A.card B.card with hab | hba
  · rw [max_eq_right hab]
    exact distinguishable_psa_bipartite_right hdisj hA hB hρ
  · rw [max_eq_left hba]
    obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_bipartite_right hdisj.symm hB hA hρ
    refine ⟨σ, hσ, ?_⟩
    rwa [distinguishableEdgeAvg_congr_graph (completeBipartiteGraph_symm_of_disjoint hdisj)]

/-- **Appendix B.3 Theorem (`sec:Special case: complete bipartite graphs`)**: for any partition
`V = A ∪ B` into disjoint vertex subsets `A, B` and any density matrix `ρ`, there exists a globally
separable state `σ` such that on `completeBipartiteGraph A B`,
`distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤ 22 * (d^2 * log d / |V|)^(1/3)`. -/
theorem distinguishable_psa_complete_bipartite {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] {A B : Finset V} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg (completeBipartiteGraph A B) ρ σ ≤
        22 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) /
          (Fintype.card V : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hlog_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) := by
    rcases eq_or_ne (Fintype.card S) 0 with hs0 | hs_ne
    · simp [hs0]
    · exact mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hs_ne))
  have hZ_nn :
      0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (Fintype.card V : ℝ) :=
    div_nonneg hlog_nn (Nat.cast_nonneg _)
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_complete_bipartite_max hdisj hA hB hρ
      refine ⟨σ, hσ, hle.trans ?_⟩
      have hAc : 0 < A.card := Finset.card_pos.mpr hA
      have hBc : 0 < B.card := Finset.card_pos.mpr hB
      have hV_eq : Fintype.card V = A.card + B.card := by
        rw [← Finset.card_univ, ← hcov, Finset.card_union_of_disjoint hdisj]
      have hmax_ge : Fintype.card V ≤ 2 * max A.card B.card := by omega
      have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
      have hmax_pos : (0 : ℝ) < ((max A.card B.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_le :
          (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) /
              ((max A.card B.card : ℕ) : ℝ) ≤
            2 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (Fintype.card V : ℝ)) := by
        have hcast : (Fintype.card V : ℝ) ≤ 2 * ((max A.card B.card : ℕ) : ℝ) := by
          exact_mod_cast hmax_ge
        rw [mul_div_assoc', div_le_div_iff₀ hmax_pos hV_pos]
        nlinarith
      let Z : ℝ := (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (Fintype.card V : ℝ)
      let W : ℝ :=
        (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / ((max A.card B.card : ℕ) : ℝ)
      have hW_nn : 0 ≤ W := div_nonneg hlog_nn hmax_pos.le
      refine le_mul_rpow_one_third_of_pow_three_le (by norm_num) hZ_nn ?_
      calc (6 * W ^ ((1 : ℝ) / 3)) ^ 3
          = 216 * W := by
              rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hW_nn,
                show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
              norm_num
        _ ≤ 216 * (2 * Z) := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ ≤ 22 ^ 3 * Z := by nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have : Nonempty S := ⟨hρ.nonempty.some hA.choose⟩
      let σ₀ : Matrix (V → S) (V → S) ℂ :=
        Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
      have hσ₀ : IsSeparableState σ₀ :=
        IsProductState.isSeparableState
          ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
            fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
      refine ⟨σ₀, hσ₀, ?_⟩
      have hedge0 : (completeBipartiteGraph A B).edgeFinset.card = 0 := by
        rw [completeBipartiteGraph_edgeFinset_card hdisj, hB, Finset.card_empty, mul_zero]
      rw [distinguishableEdgeAvg_def, hedge0, Nat.cast_zero, inv_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ_nn _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    have hedge0 : (completeBipartiteGraph A B).edgeFinset.card = 0 := by
      rw [completeBipartiteGraph_edgeFinset_card hdisj, hA, Finset.card_empty, zero_mul]
    by_cases hV : IsEmpty V
    · let σ_site : V → Matrix S S ℂ := fun v ↦ IsEmpty.elim hV v
      have hsep : IsSeparableState (Matrix.piKronecker σ_site) :=
        IsProductState.isSeparableState ⟨σ_site, fun v ↦ IsEmpty.elim hV v, rfl⟩
      refine ⟨Matrix.piKronecker σ_site, hsep, ?_⟩
      rw [distinguishableEdgeAvg_def, hedge0, Nat.cast_zero, inv_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ_nn _)
    · rw [not_isEmpty_iff] at hV
      obtain ⟨v₀⟩ := hV
      have : Nonempty S := ⟨hρ.nonempty.some v₀⟩
      let σ₀ : Matrix (V → S) (V → S) ℂ :=
        Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
      have hσ₀ : IsSeparableState σ₀ :=
        IsProductState.isSeparableState
          ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
            fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
      refine ⟨σ₀, hσ₀, ?_⟩
      rw [distinguishableEdgeAvg_def, hedge0, Nat.cast_zero, inv_zero, zero_mul]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ_nn _)

end BipartiteAndStar

/-! ### 4. Regular Graphs (Theorem 10 Part 1) -/

section RegularGraphs

/-- Sharper constant-`8` product-state approximation for `c`-regular graphs. -/
theorem distinguishable_psa_regular_eight {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} (hreg : G.IsRegularOfDegree c)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg G ρ σ ≤
        8 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (c : ℝ)) ^
          ((1 : ℝ) / 3) := by
  have hlog_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) := by
    rcases eq_or_ne (Fintype.card S) 0 with hs0 | hs_ne
    · simp [hs0]
    · exact mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hs_ne))
  have hZ_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (c : ℝ) :=
    div_nonneg hlog_nn (Nat.cast_nonneg _)
  by_cases hV : IsEmpty V
  · let σ_site : V → Matrix S S ℂ := fun v ↦ IsEmpty.elim hV v
    have hsep : IsSeparableState (Matrix.piKronecker σ_site) :=
      IsProductState.isSeparableState ⟨σ_site, fun v ↦ IsEmpty.elim hV v, rfl⟩
    refine ⟨Matrix.piKronecker σ_site, hsep, ?_⟩
    have hempty : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [distinguishableEdgeAvg_def, hempty, Finset.card_empty, Nat.cast_zero, inv_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ_nn _)
  rw [not_isEmpty_iff] at hV
  obtain ⟨v₀⟩ := hV
  have : Nonempty V := ⟨v₀⟩
  have : Nonempty S := ⟨hρ.nonempty.some v₀⟩
  by_cases hcard : Fintype.card S ≤ 1
  · refine ⟨ρ, isSeparableState_self_of_card_le_one hcard hρ, ?_⟩
    rw [distinguishableEdgeAvg_same]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hZ_nn _)
  have h2E : 2 * G.edgeFinset.card = Fintype.card V * c := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa using Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hreg i
  rcases eq_or_ne c 0 with rfl | hc_ne
  · let σ₀ : Matrix (V → S) (V → S) ℂ :=
      Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
    have hσ₀ : IsSeparableState σ₀ :=
      IsProductState.isSeparableState
        ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
          fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
    have hedge0 : G.edgeFinset.card = 0 := by omega
    refine ⟨σ₀, hσ₀, ?_⟩
    rw [distinguishableEdgeAvg_def, hedge0, Nat.cast_zero, inv_zero, zero_mul, div_zero,
      Real.zero_rpow (by positivity), mul_zero]
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc_ne
  have hd2 : 2 ≤ Fintype.card S := by omega
  let N := Fintype.card V
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
  let d : ℝ := Fintype.card S
  have hd_ge2 : (2 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hd2
  have hlog_pos : 0 < Real.log d := Real.log_pos (by linarith)
  have h2ER : 2 * (G.edgeFinset.card : ℝ) = (N : ℝ) * (c : ℝ) := by exact_mod_cast h2E
  obtain ⟨R, M, _, _, hM, hOneSided, _⟩ := exists_icPOVM_distortion S
  let K : ℝ := 3 * Real.sqrt (d * (d + 1))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let α : ℝ := 2 / (N : ℝ)
  let β : ℝ := K * Real.sqrt (2 * (N : ℝ) * Real.log d / (c : ℝ))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαM : 1 ≤ α * (N : ℝ) := by
    dsimp only [α]; rw [div_mul_cancel₀ _ hN_pos.ne']; norm_num
  let μ : V → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hμ_nn : ∀ v, 0 ≤ μ v := fun _ ↦ by positivity
  have hμ_sum : ∑ v : V, μ v = 1 := by
    dsimp only [μ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  have hsupp : suppCard μ = N := by
    rw [suppCard_eq_card_filter]
    have hall : Finset.univ.filter (fun v : V ↦ μ v ≠ 0) = Finset.univ := by
      ext v; simp [μ, inv_ne_zero hN_pos.ne']
    rw [hall, Finset.card_univ]
  let darts : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hdarts_sum : ∀ f : V → V → ℝ,
      (∑ i : V, ∑ j ∈ G.neighborFinset i, f i j) = ∑ p ∈ darts, f p.1 p.2 := fun f ↦ by
    let g : V × V → ℝ := fun p ↦ if G.Adj p.1 p.2 then f p.1 p.2 else 0
    have h1 : (∑ i : V, ∑ j ∈ G.neighborFinset i, f i j) = ∑ i : V, ∑ j : V, g (i, j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
          ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
    rw [h1, ← Finset.sum_product (Finset.univ : Finset V) (Finset.univ : Finset V) g,
      Finset.sum_filter]
  have hdarts_card : (darts.card : ℝ) = (N : ℝ) * (c : ℝ) := by
    have h1 := hdarts_sum fun _ _ ↦ (1 : ℝ)
    have h2 : (∑ i : V, ∑ _j ∈ G.neighborFinset i, (1 : ℝ)) = (N : ℝ) * (c : ℝ) := by
      have hcongr : (∑ i : V, ∑ _j ∈ G.neighborFinset i, (1 : ℝ)) = ∑ _i : V, (c : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg i,
            nsmul_eq_mul, mul_one]
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2] at h1
    simpa using h1.symm
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
        distinguishableEdgeAvg G ρ σ ≤ α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
    intro k hk1 hkN
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_supp : k ≤ suppCard μ := hsupp ▸ hkN
    let errC : Finset V → ℝ := fun C ↦ distinguishableEdgeAvg G ρ (sepApproxState M ρ C)
    let γC : Finset V → ℝ := fun C ↦
      ∑ a : V, ∑ b ∈ Finset.univ.erase a, μ a * μ b * qcInfoGain M ρ a b C
    have hγ_nn : ∀ C, 0 ≤ γC C := fun C ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hμ_nn a) (hμ_nn b)) (qcInfoGain_nonneg hM hρ a b C)
    have hper_C : ∀ (k' : ℕ) (t : Fin k' → V),
        errC (Finset.univ.image t) ≤
          4 * (k' : ℝ) / (N : ℝ) +
            K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * γC (Finset.univ.image t)) := by
      intro k' t
      set C := Finset.univ.image t
      have hC_card : (C.card : ℝ) ≤ (k' : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans_eq (by simp))
      dsimp only [errC]
      rw [distinguishableEdgeAvg_eq_dart_avg, h2ER]
      have hpt : ∀ i : V, ∀ j ∈ G.neighborFinset i,
          distinguishablePairDist ρ (sepApproxState M ρ C) i j ≤
            ((if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0)) +
              K * Real.sqrt (2 * qcInfoGain M ρ i j C) := by
        intro i j hj
        have hadj : G.Adj i j := by simpa [SimpleGraph.mem_neighborFinset] using hj
        have hij : i ≠ j := G.ne_of_adj hadj
        rw [distinguishablePairDist_of_ne _ _ hij]
        have h1 :=
          schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_qcInfoGain hM hρ hOneSided C hij
        have hpen : (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0) ≤
            (if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0) := by
          by_cases hi : i ∈ C <;> by_cases hj' : j ∈ C <;> simp [hi, hj']
        linarith
      have hbnd :
          ((N : ℝ) * (c : ℝ))⁻¹ *
              ∑ i : V, ∑ j ∈ G.neighborFinset i,
                ((if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0)) ≤
            4 * (k' : ℝ) / (N : ℝ) := by
        have hsum_i :
            (∑ i : V, ∑ _j ∈ G.neighborFinset i, (if i ∈ C then (2 : ℝ) else 0)) =
              2 * (c : ℝ) * (C.card : ℝ) := by
          have hcongr :
              (∑ i : V, ∑ _j ∈ G.neighborFinset i, (if i ∈ C then (2 : ℝ) else 0)) =
                ∑ i : V, (c : ℝ) * (if i ∈ C then (2 : ℝ) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul]
          rw [hcongr, ← Finset.mul_sum, ← Finset.sum_filter,
            show Finset.univ.filter (· ∈ C) = C by ext; simp,
            Finset.sum_const, nsmul_eq_mul]
          ring
        have hsum_j :
            (∑ i : V, ∑ j ∈ G.neighborFinset i, (if j ∈ C then (2 : ℝ) else 0)) =
              2 * (c : ℝ) * (C.card : ℝ) := by
          have hswap :
              (∑ i : V, ∑ j ∈ G.neighborFinset i, (if j ∈ C then (2 : ℝ) else 0)) =
                ∑ j : V, ∑ _i ∈ G.neighborFinset j, (if j ∈ C then (2 : ℝ) else 0) := by
            simp_rw [show ∀ u : V, G.neighborFinset u = Finset.univ.filter (G.Adj u) from fun u ↦ by
              ext w; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : G.Adj i j
            · simp [hij, G.adj_symm hij]
            · have hji : ¬G.Adj j i := fun h ↦ hij (G.adj_symm h)
              simp [hij, hji]
          rw [hswap, hsum_i]
        simp_rw [Finset.sum_add_distrib]
        rw [hsum_i, hsum_j]
        have heq :
            ((N : ℝ) * (c : ℝ))⁻¹ * (2 * (c : ℝ) * (C.card : ℝ) + 2 * (c : ℝ) * (C.card : ℝ)) =
              4 * (C.card : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne', hc_pos.ne']; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      have hcorr :
          ((N : ℝ) * (c : ℝ))⁻¹ *
              ∑ i : V, ∑ j ∈ G.neighborFinset i, K * Real.sqrt (2 * qcInfoGain M ρ i j C) ≤
            K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * γC C) := by
        rw [hdarts_sum]
        have hpull :
            ((N : ℝ) * (c : ℝ))⁻¹ * ∑ p ∈ darts, K * Real.sqrt (2 * qcInfoGain M ρ p.1 p.2 C) =
              K * ∑ p ∈ darts,
                ((N : ℝ) * (c : ℝ))⁻¹ * Real.sqrt (2 * qcInfoGain M ρ p.1 p.2 C) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hw_darts : ∑ _p ∈ darts, ((N : ℝ) * (c : ℝ))⁻¹ ≤ 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hdarts_card, mul_inv_cancel₀ (by positivity)]
        rw [hpull]
        refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
        refine (sum_mul_sqrt_le_sqrt_sum darts (fun _ _ ↦ by positivity) hw_darts
          fun p _ ↦ mul_nonneg zero_le_two (qcInfoGain_nonneg hM hρ p.1 p.2 C)).trans ?_
        refine Real.sqrt_le_sqrt ?_
        have hback :
            (∑ p ∈ darts, ((N : ℝ) * (c : ℝ))⁻¹ * (2 * qcInfoGain M ρ p.1 p.2 C)) =
              2 * ((N : ℝ) * (c : ℝ))⁻¹ *
                ∑ i : V, ∑ j ∈ G.neighborFinset i, qcInfoGain M ρ i j C := by
          rw [← hdarts_sum (fun i j ↦ ((N : ℝ) * (c : ℝ))⁻¹ * (2 * qcInfoGain M ρ i j C)),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hback]
        have hle_erase :
            (∑ i : V, ∑ j ∈ G.neighborFinset i, qcInfoGain M ρ i j C) ≤
              ∑ i : V, ∑ j ∈ Finset.univ.erase i, qcInfoGain M ρ i j C :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ by
              have hadj : G.Adj i j := by simpa [SimpleGraph.mem_neighborFinset] using hj
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ j⟩)
            fun j _ _ ↦ qcInfoGain_nonneg hM hρ i j C
        calc 2 * ((N : ℝ) * (c : ℝ))⁻¹ *
                ∑ i : V, ∑ j ∈ G.neighborFinset i, qcInfoGain M ρ i j C
            ≤ 2 * ((N : ℝ) * (c : ℝ))⁻¹ *
                ∑ i : V, ∑ j ∈ Finset.univ.erase i, qcInfoGain M ρ i j C :=
              mul_le_mul_of_nonneg_left hle_erase (by positivity)
          _ = 2 * ((N : ℝ) / (c : ℝ)) * γC C := by
              dsimp only [γC, μ]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              field_simp [hN_pos.ne', hc_pos.ne']
      calc ((N : ℝ) * (c : ℝ))⁻¹ *
              ∑ i : V, ∑ j ∈ G.neighborFinset i,
                distinguishablePairDist ρ (sepApproxState M ρ C) i j
          ≤ ((N : ℝ) * (c : ℝ))⁻¹ *
              ∑ i : V, ∑ j ∈ G.neighborFinset i,
                (((if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0)) +
                  K * Real.sqrt (2 * qcInfoGain M ρ i j C)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (hpt i)) (by positivity)
        _ = ((N : ℝ) * (c : ℝ))⁻¹ *
              (∑ i : V, ∑ j ∈ G.neighborFinset i,
                ((if i ∈ C then (2 : ℝ) else 0) + (if j ∈ C then (2 : ℝ) else 0))) +
              ((N : ℝ) * (c : ℝ))⁻¹ *
                ∑ i : V, ∑ j ∈ G.neighborFinset i, K * Real.sqrt (2 * qcInfoGain M ρ i j C) := by
            simp_rw [Finset.sum_add_distrib]; rw [mul_add]
        _ ≤ 4 * (k' : ℝ) / (N : ℝ) + K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * γC C) :=
            add_le_add hbnd hcorr
    have havg_all :
        (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
            sworProb μ k' t * errC (Finset.univ.image t) ≤
          α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
      have hper_k' : ∀ k' ∈ Finset.range k,
          ∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t) ≤
            4 * (k' : ℝ) / (N : ℝ) +
              K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) := by
        intro k' hk'
        have hk'_le : k' ≤ suppCard μ :=
          Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk') hk_supp)
        have hsw1 := sum_sworProb_eq_one hμ_nn hμ_sum hk'_le
        calc ∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t)
            ≤ ∑ t : Fin k' → V, sworProb μ k' t *
                (4 * (k' : ℝ) / (N : ℝ) +
                  K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * γC (Finset.univ.image t))) :=
              Finset.sum_le_sum fun t _ ↦
                mul_le_mul_of_nonneg_left (hper_C k' t) (sworProb_nonneg hμ_nn hμ_sum k' t)
          _ = 4 * (k' : ℝ) / (N : ℝ) +
                K * ∑ t : Fin k' → V, sworProb μ k' t *
                  Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * γC (Finset.univ.image t)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsw1, one_mul,
                Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 4 * (k' : ℝ) / (N : ℝ) +
                K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
              refine (sum_mul_sqrt_le_sqrt_sum Finset.univ
                (fun t _ ↦ sworProb_nonneg hμ_nn hμ_sum k' t) hsw1.le
                fun t _ ↦ mul_nonneg (by positivity) (hγ_nn _)).trans_eq ?_
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hbnd_avg :
          (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, 4 * (k' : ℝ) / (N : ℝ) = α * ((k : ℝ) - 1) := by
        have hpull : (∑ k' ∈ Finset.range k, 4 * (k' : ℝ) / (N : ℝ)) =
            (4 / (N : ℝ)) * ∑ k' ∈ Finset.range k, (k' : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, sum_range_cast_real]
        dsimp only [α]; field_simp [hk_pos.ne', hN_pos.ne']; ring
      have hcorr_avg :
          (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
              K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) ≤
            β / Real.sqrt (k : ℝ) := by
        have hpull :
            (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
                K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) =
              K * ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) := by
          rw [one_div, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hwk_sum : ∑ _k' ∈ Finset.range k, (k : ℝ)⁻¹ ≤ 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
        have hdec := qc_decoupling_expectation_le_log hk1 hμ_nn hμ_nn hμ_sum hk_supp hM hρ
        rw [hμ_sum, one_mul] at hdec
        rw [hpull]
        calc K * ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))
            ≤ K * Real.sqrt (∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))) :=
              mul_le_mul_of_nonneg_left (sum_mul_sqrt_le_sqrt_sum (Finset.range k)
                (fun _ _ ↦ by positivity) hwk_sum fun k' _ ↦ mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun t _ ↦
                    mul_nonneg (sworProb_nonneg hμ_nn hμ_sum k' t) (hγ_nn _))) hK_pos.le
          _ ≤ K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) * (Real.log d / (k : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK_pos.le
              have heq : (∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
                    (2 * ((N : ℝ) / (c : ℝ)) *
                      ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))) =
                  2 * ((N : ℝ) / (c : ℝ)) *
                    ((1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
                      sworProb μ k' t * γC (Finset.univ.image t)) := by
                rw [one_div, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [heq]; exact mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = β / Real.sqrt (k : ℝ) := by
              rw [show 2 * ((N : ℝ) / (c : ℝ)) * (Real.log d / (k : ℝ)) =
                  (2 * (N : ℝ) * Real.log d / (c : ℝ)) / (k : ℝ) by ring,
                Real.sqrt_div (by positivity)]
              dsimp only [β]; ring
      calc (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
              sworProb μ k' t * errC (Finset.univ.image t)
          ≤ (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
              (4 * (k' : ℝ) / (N : ℝ) +
                K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k') (by positivity)
        _ = (1 / (k : ℝ)) * (∑ k' ∈ Finset.range k, 4 * (k' : ℝ) / (N : ℝ)) +
              (1 / (k : ℝ)) * ∑ k' ∈ Finset.range k,
                K * Real.sqrt (2 * ((N : ℝ) / (c : ℝ)) *
                  ∑ t : Fin k' → V, sworProb μ k' t * γC (Finset.univ.image t)) := by
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
            rw [hbnd_avg]; exact add_le_add le_rfl hcorr_avg
    have hwk_eq : ∑ _k' ∈ Finset.range k, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
    have havg_rw :
        ∑ k' ∈ Finset.range k, (k : ℝ)⁻¹ *
            (∑ t : Fin k' → V, sworProb μ k' t * errC (Finset.univ.image t)) ≤
          α * ((k : ℝ) - 1) + β / Real.sqrt (k : ℝ) := by
      rwa [← Finset.mul_sum, ← one_div]
    obtain ⟨k'₀, hk'₀, hle_k'₀⟩ :=
      exists_mem_le_of_sum_mul_le (Finset.range k) (fun _ _ ↦ by positivity) hwk_eq havg_rw
    have hk'₀_supp : k'₀ ≤ suppCard μ :=
      Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk'₀) hk_supp)
    obtain ⟨t₀, _, hle_t₀⟩ :=
      exists_mem_le_of_sum_mul_le Finset.univ
        (fun t _ ↦ sworProb_nonneg hμ_nn hμ_sum k'₀ t)
        (sum_sworProb_eq_one hμ_nn hμ_sum hk'₀_supp) hle_k'₀
    exact ⟨sepApproxState M ρ (Finset.univ.image t₀),
      sepApproxState_isSeparableState hM hρ _, hle_t₀⟩
  obtain ⟨σ, B_val, hσ, _, hle_B, hB_cube⟩ :=
    exists_separable_of_swor_tradeoff G hρ hα_pos hβ_pos hαM hstep
  refine ⟨σ, hσ, hle_B.trans ?_⟩
  let Z : ℝ := d ^ 2 * Real.log d / (c : ℝ)
  refine le_mul_rpow_one_third_of_pow_three_le (by norm_num) hZ_nn ?_
  have hK_sq : K ^ 2 ≤ (27 / 2 : ℝ) * d ^ 2 := by
    dsimp only [K]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hβ_sq : β ^ 2 ≤ 27 * d ^ 2 * (N : ℝ) * Real.log d / (c : ℝ) := by
    dsimp only [β]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc K ^ 2 * (2 * (N : ℝ) * Real.log d / (c : ℝ))
        ≤ ((27 / 2 : ℝ) * d ^ 2) * (2 * (N : ℝ) * Real.log d / (c : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_sq (by positivity)
      _ = 27 * d ^ 2 * (N : ℝ) * Real.log d / (c : ℝ) := by ring
  rw [hB_cube]
  calc (27 / 4 : ℝ) * α * β ^ 2
      ≤ (27 / 4 : ℝ) * α * (27 * d ^ 2 * (N : ℝ) * Real.log d / (c : ℝ)) :=
        mul_le_mul_of_nonneg_left hβ_sq (by positivity)
    _ = (729 / 2 : ℝ) * Z := by dsimp only [α, Z]; field_simp [hN_pos.ne', hc_pos.ne']; ring
    _ ≤ 8 ^ 3 * Z := mul_le_mul_of_nonneg_right (by norm_num) hZ_nn

/-- **Theorem 10 part 1 (`thm:special_distinguish_psa`, `c`-regular graphs)**: for any `c`-regular
simple graph `G : SimpleGraph V` and multipartite density matrix `ρ`, there exists a globally
separable state `σ` such that
`distinguishableEdgeAvg G ρ σ ≤ 12 * (d^2 * log d / c)^(1/3)`. -/
theorem distinguishable_psa_regular {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} (hreg : G.IsRegularOfDegree c)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg G ρ σ ≤
        12 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (c : ℝ)) ^
          ((1 : ℝ) / 3) := by
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_regular_eight G hreg hρ
  have hlog_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) := by
    rcases eq_or_ne (Fintype.card S) 0 with hs0 | hs_ne
    · simp [hs0]
    · exact mul_nonneg (sq_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hs_ne))
  have hZ_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) / (c : ℝ) :=
    div_nonneg hlog_nn (Nat.cast_nonneg _)
  exact ⟨σ, hσ, hle.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hZ_nn _))⟩

end RegularGraphs

end Papers.arxiv_2410_08322
